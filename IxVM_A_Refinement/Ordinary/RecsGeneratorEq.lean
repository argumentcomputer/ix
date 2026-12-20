import IxVM_A_Refinement.Ordinary.RecsBridgeDischarge

/-! # Circuit-to-generator equality theorems for Stage 4 (`RecsGeneratorEq`)

Bridges the circuit-level recursor verification (`KernelCheck::canonical_rules_at_pos`,
`KernelCheck::rule_lam_doms`, `KernelCheck::compare_rules`, `KernelCheck::populate_rules`,
`KernelCheck::build_all_minors`, `KernelModeled::check_generated_recs`) to `IxCK`'s
`ClassGen` (`classCtorOf`, `classesCtors`, `classGenRecTy`, `classGenRule`, `classRecTysOk`,
`classRecsRulesOk`) up to `Expr.resetMeta`, discharging the remaining Stage 4 hypotheses of
`RecsBridgeDischarge` and `OrdinaryFamilyStep.hstage4`:

1. **Section 1**: `classMinorSlot_ok`, `classCtorOf_oracle_ok`, `classCtorsOf_oracle_ok`,
   and `classesCtors_oracle_ok` (discharging `hctors` of `OrdinaryFamilyStep.hstage4`).
2. **Section 2**: Pure `ClassGen` telescope & `Expr.resetMeta` lemmas —
   `closeLams_stripLams`, `closeTelescope_stripPis`, `stripLams_resetMeta_eq`,
   `stripPis_resetMeta_eq`, `liftLooseBVars_resetMeta`, `classGenRule_stripLams_pw`,
   `classGenRecTy_stripPis_prefix`, `classGenRule_prefix_eq_recTy`, and
   `classRecsRulesOk_of_genRules`.
3. **Section 3**: Circuit-level `TmExact` specifications for `KernelSubst::expr_lift`
   (`expr_lift_tmExact`), `KernelCheck::rule_lam_doms` (`rule_lam_doms_exact_spec`),
   `KernelCheck::compare_rules` (`compare_rules_exact_spec`),
   `KernelCheck::populate_rules` (`populate_rules_spec`), and
   `KernelCheck::canonical_rules_at_pos` (`ScopedCanonicalGenFacts` /
   `extract_scoped_canonical_gen_facts`).
4. **Section 4**: Circuit-to-generator `Expr.resetMeta` equality theorems —
   `recTy_eq_of_canonical_struct_eq`, `recRule_resetMeta_of_compare_rules`, and
   the unified Stage 4 discharge `stage4_recs_of_canonical`.
-/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx
  kexprEnum kexprListEnum)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model Ix.Kernel.Inductives.Gate
open Declared (Member Eliminator FieldRow)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 120000

/-! ## Section 1: `classMinorSlot`, `classCtorOf`, `classCtorsOf`, and `classesCtors` -/

/-- Discharges `classMinorSlot` when slot `s` is the unique minor slot for `(c, C)`. -/
theorem classMinorSlot_ok {rd : ClassRead .anon} {c s : Nat} {C : Key .anon}
    {ihs : List (Nat × Nat)}
    (hsLt : s < rd.slots.length)
    (hAt : rd.slots[s]? = some (.minor c C ihs))
    (huniq : ∀ s' c' C' ihs', rd.slots[s']? = some (.minor c' C' ihs') →
      c' = c → C' = C → s' = s) :
    classMinorSlot (m := CheckM .anon) rd c C = .ok (s, ihs) := by
  let f : Nat → Option (Nat × List (Nat × Nat)) := fun idx =>
    match (rd.slots[idx]? : Option (ClassSlot .anon)) with
    | some (.minor c' C' ihs') => if c' == c && C' == C then some (idx, ihs') else none
    | _ => none
  have hf_eq : ∀ idx, f idx = if idx = s then some (s, ihs) else none := by
    intro idx
    dsimp only [f]
    by_cases h : idx = s
    · subst h
      rw [hAt]
      simp
    · rw [ite_eq_right h]
      cases hget : rd.slots[idx]? with
      | none => rfl
      | some sl =>
        cases sl with
        | motive _ => rfl
        | minor c' C' ihs' =>
          by_cases hm : (c' == c && C' == C) = true
          · simp only [Bool.and_eq_true, beq_iff_eq] at hm
            exact absurd (huniq idx c' C' ihs' hget hm.1 hm.2) h
          · simp [hm]
  have hfilter : (List.range rd.slots.length).filterMap f = [(s, ihs)] := by
    have hgo : ∀ (n : Nat),
        (List.range n).filterMap f = if s < n then [(s, ihs)] else [] := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.filterMap_append, ih, List.filterMap_cons, List.filterMap_nil]
        rw [hf_eq n]
        by_cases hlt : s < n
        · have hne : n ≠ s := by omega
          simp [hlt, hne, Nat.lt_succ_of_lt hlt]
        · by_cases heq : n = s
          · subst heq
            simp
          · have hnot : ¬ s < n + 1 := by omega
            simp [hlt, heq, hnot]
    rw [hgo rd.slots.length, ite_eq_left hsLt]
  unfold classMinorSlot
  dsimp only
  generalize hhits : List.filterMap _ _ = hits
  have heq : hits = [(s, ihs)] := by
    rw [← hhits, ← hfilter]
    congr 1
    funext idx
    dsimp only [f]
    cases rd.slots[idx]? with
    | none => rfl
    | some sl => cases sl <;> rfl
  rw [heq]
  rfl

/-- Discharges `classCtorOf` over `oracleOps T` for a single constructor `cA` of class `c`. -/
theorem classCtorOf_oracle_ok {T : OracleTables}
    {env : Env .anon} {p : BlockShape .anon} {formerTys : List (Expr .anon)}
    {rd : ClassRead .anon} {Ms : List (TargetMajor .anon)} {c : Nat}
    {cA : ConstantVal .anon × Nat} {e0 : NestCtorNf .anon} {s : Nat}
    {ihs : List (Nat × Nat)} {fvs : List (Expr .anon)} {body0 : Expr .anon}
    {ks : List ClassField} {tyD : Expr .anon}
    (hhead : ((Ms.getD c default).nfs.filter (·.ctor == cA.1.name)).head? = some e0)
    (hsLt : s < rd.slots.length)
    (hAt : rd.slots[s]? = some (.minor c cA.1.name ihs))
    (huniq : ∀ s' c' C' ihs', rd.slots[s']? = some (.minor c' C' ihs') →
      c' = c → C' = cA.1.name → s' = s)
    (hopen : openPisAtFvars cA.2 e0.ty (p.nP + p.k) = some (fvs, body0))
    (hkLen : fvs.length = ks.length)
    (hfields : ∀ (j : Nat) (f : Expr .anon) (k : ClassField),
      fvs[j]? = some f → ks[j]? = some k →
      let w := f.fvarTypeD
      (w.nestOcc p.memberNames 0 0 = false ∧ ihs.filter (·.1 == j) = [] ∧ k = .ordinary) ∨
      (∃ t, w.nestOcc p.memberNames 0 0 = true ∧ ihs.filter (·.1 == j) = [(j, t)] ∧
        k = .recursive t w.piBinders.1.length))
    (hagree : ∀ (j : Nat) (t tele : Nat), ks[j]? = some (.recursive t tele) →
      ∃ teleB leaf,
        (fvs.getD j default).fvarTypeD.stripPis tele = some (teleB, leaf) ∧
        classLeafAt (Ms.getD t default) leaf = true ∧
        ∀ e ∈ (Ms.getD c default).nfs.filter (·.ctor == cA.1.name),
          ∃ f, ((targetPiDomsWith fvs e.ty).getD [])[j]? = some f ∧
            targetK53 (oracleOps T) env p formerTys (Ms.getD t default) teleB leaf f = .ok true)
    (htyD : instPisWith (Ms.getD c default).ds (targetCtorAt (Ms.getD c default) cA.1) = some tyD) :
    classCtorOf (oracleOps T) env p formerTys rd Ms c cA =
      .ok ⟨cA.1, cA.2, ks, tyD, e0.ty⟩ := by
  have hslot := classMinorSlot_ok hsLt hAt huniq
  have hcf := classFieldsOf_ok (p := p) (ctor := cA.1.name) (ihs := ihs) 0 fvs ks hkLen
    (fun j f k hf hk => by simpa using hfields j f k hf hk)
  have hca := classFieldsAgree_oracle_ok (T := T) (env := env) (p := p) (formerTys := formerTys)
    (Ms := Ms) (fvs := fvs) (ctor := cA.1.name)
    (E := (Ms.getD c default).nfs.filter (·.ctor == cA.1.name)) 0 ks
    (fun j t tele hj => by simpa using hagree j t tele hj)
  unfold classCtorOf
  simp only [hhead, unwrapOr, hslot, hopen, hcf, hca, htyD, bind, Except.bind, pure, Except.pure]

/-- Discharges `classCtorsOf` over `oracleOps T` for all constructors of class `c`. -/
theorem classCtorsOf_oracle_ok {T : OracleTables}
    {env : Env .anon} {p : BlockShape .anon} {formerTys : List (Expr .anon)}
    {rd : ClassRead .anon} {Ms : List (TargetMajor .anon)} {c : Nat} :
    ∀ {cs : List (ConstantVal .anon × Nat)} {xs : List (ClassCtor .anon)},
      cs.length = xs.length →
      (∀ (j : Nat) (cA : ConstantVal .anon × Nat) (x : ClassCtor .anon),
        cs[j]? = some cA → xs[j]? = some x →
        classCtorOf (oracleOps T) env p formerTys rd Ms c cA = .ok x) →
      classCtorsOf (oracleOps T) env p formerTys rd Ms c cs = .ok xs
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | cA :: cs, x :: xs, hlen, hall => by
    have h0 := hall 0 cA x rfl rfl
    have htail := classCtorsOf_oracle_ok (by simpa using hlen)
      (fun j cA' x' hc hx => hall (j + 1) cA' x' (by simpa using hc) (by simpa using hx))
    unfold classCtorsOf
    simp only [h0, htail, bind, Except.bind, pure, Except.pure]

/-- Discharges `classesCtors` over `oracleOps T` (discharging `hctors` of
`OrdinaryFamilyStep.hstage4` and `BridgeRecs.checkBlockRec_of_scopedRecSlots`). -/
theorem classesCtors_oracle_ok {T : OracleTables}
    {env : Env .anon} {p : BlockShape .anon} {formerTys : List (Expr .anon)}
    {rd : ClassRead .anon} {Ms : List (TargetMajor .anon)} :
    ∀ (c : Nat) {Ms' : List (TargetMajor .anon)} {ctors : List (List (ClassCtor .anon))},
      Ms'.length = ctors.length →
      (∀ (j : Nat) (M : TargetMajor .anon) (xs : List (ClassCtor .anon)),
        Ms'[j]? = some M → ctors[j]? = some xs →
        M.ctors.length = xs.length ∧
        ∀ (k : Nat) (cA : ConstantVal .anon × Nat) (x : ClassCtor .anon),
          M.ctors[k]? = some cA → xs[k]? = some x →
          classCtorOf (oracleOps T) env p formerTys rd Ms (c + j) cA = .ok x) →
      classesCtors (oracleOps T) env p formerTys rd Ms c Ms' = .ok ctors
  | _, [], [], _, _ => rfl
  | _, _ :: _, [], hlen, _ => by simp at hlen
  | _, [], _ :: _, hlen, _ => by simp at hlen
  | c, M :: rest, xs :: xss, hlen, hall => by
    obtain ⟨hlen0, hct0⟩ := hall 0 M xs rfl rfl
    have h0 := classCtorsOf_oracle_ok hlen0 (fun k cA x hc hx => by
      simpa using hct0 k cA x hc hx)
    have htail := classesCtors_oracle_ok (c + 1) (by simpa using hlen)
      (fun j M' xs' hM hxs => by
        have := hall (j + 1) M' xs' (by simpa using hM) (by simpa using hxs)
        rwa [show c + (j + 1) = c + 1 + j by omega] at this)
    unfold classesCtors
    simp only [h0, htail, bind, Except.bind, pure, Except.pure]

/-! ## Section 2: Pure `ClassGen` telescope, `stripLams`/`stripPis`, and `resetMeta` lemmas -/

private theorem abstract1_stripLams (id : Nat) :
    ∀ (n k : Nat) (e : Expr .anon) (bs : List (Expr .anon × BinderMeta)) (body : Expr .anon),
      e.stripLams n = some (bs, body) →
      (e.abstract1 id k).stripLams n =
        some (bs.mapIdx (fun j b => (b.1.abstract1 id (k + j), b.2)), body.abstract1 id (k + n))
  | 0, k, e, bs, body, h => by
    simp only [Expr.stripLams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Expr.stripLams]
  | n + 1, k, .lam t b m, bs, body, h => by
    simp only [Expr.stripLams, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', body'⟩, hst, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have ih := abstract1_stripLams id n (k + 1) b bs' body' hst
    simp only [Expr.abstract1, Expr.stripLams, ih, Option.map_some, List.mapIdx_cons,
      Nat.add_zero, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, true_and]
    refine ⟨?_, by rw [show k + 1 + n = k + (n + 1) by omega]⟩
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_mapIdx, Nat.add_assoc, Nat.add_comm 1 j]
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .forallE _ _ _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h => by
    simp [Expr.stripLams] at h

private theorem abstract1_stripPis (id : Nat) :
    ∀ (n k : Nat) (e : Expr .anon) (bs : List (Expr .anon × BinderMeta)) (body : Expr .anon),
      e.stripPis n = some (bs, body) →
      (e.abstract1 id k).stripPis n =
        some (bs.mapIdx (fun j b => (b.1.abstract1 id (k + j), b.2)), body.abstract1 id (k + n))
  | 0, k, e, bs, body, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Expr.stripPis]
  | n + 1, k, .forallE t b m, bs, body, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', body'⟩, hst, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have ih := abstract1_stripPis id n (k + 1) b bs' body' hst
    simp only [Expr.abstract1, Expr.stripPis, ih, Option.map_some, List.mapIdx_cons,
      Nat.add_zero, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, true_and]
    refine ⟨?_, by rw [show k + 1 + n = k + (n + 1) by omega]⟩
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_mapIdx, Nat.add_assoc, Nat.add_comm 1 j]
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _ _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h => by
    simp [Expr.stripPis] at h

/-- Stripping `bs.length` leading lambdas from `closeLams bs i body` always succeeds and
preserves every binder's metadata. -/
theorem closeLams_stripLams :
    ∀ (bs : List (Expr .anon × BinderMeta)) (i : Nat) (body : Expr .anon),
      ∃ rbs rbody,
        (closeLams bs i body).stripLams bs.length = some (rbs, rbody) ∧
        rbs.length = bs.length ∧
        rbs.map Prod.snd = bs.map Prod.snd
  | [], _, body => ⟨[], body, rfl, rfl, rfl⟩
  | (dom, bm) :: bs, i, body => by
    obtain ⟨rbs', rbody', hst, hlen, hsnd⟩ := closeLams_stripLams bs (i + 1) body
    have habs := abstract1_stripLams i bs.length 0 (closeLams bs (i + 1) body) rbs' rbody' hst
    refine ⟨(dom, bm) :: rbs'.mapIdx (fun j b => (b.1.abstract1 i j, b.2)),
      rbody'.abstract1 i bs.length, ?_, by simp [hlen], ?_⟩
    · simp only [closeLams, List.length_cons, Expr.stripLams]
      simpa using habs
    · simp only [List.map_cons, ← hsnd]
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp

/-- Stripping `bs.length` leading Pis from `closeTelescope bs i body` always succeeds and
preserves every binder's metadata. -/
theorem closeTelescope_stripPis :
    ∀ (bs : List (Expr .anon × BinderMeta)) (i : Nat) (body : Expr .anon),
      ∃ pbs pbody,
        (closeTelescope bs i body).stripPis bs.length = some (pbs, pbody) ∧
        pbs.length = bs.length ∧
        pbs.map Prod.snd = bs.map Prod.snd
  | [], _, body => ⟨[], body, rfl, rfl, rfl⟩
  | (dom, bm) :: bs, i, body => by
    obtain ⟨pbs', pbody', hst, hlen, hsnd⟩ := closeTelescope_stripPis bs (i + 1) body
    have habs := abstract1_stripPis i bs.length 0 (closeTelescope bs (i + 1) body) pbs' pbody' hst
    refine ⟨(dom, bm) :: pbs'.mapIdx (fun j b => (b.1.abstract1 i j, b.2)),
      pbody'.abstract1 i bs.length, ?_, by simp [hlen], ?_⟩
    · simp only [closeTelescope, List.length_cons, Expr.stripPis]
      simpa using habs
    · simp only [List.map_cons, ← hsnd]
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp

/-- Stripping the first `bs₁.length` lambdas from `closeLams (bs₁ ++ bs₂) i body` yields the exact
same binder list (domains AND metadata) as stripping `bs₁.length` Pis from
`closeTelescope (bs₁ ++ bs₃) i body'`. -/
theorem closeLams_closeTelescope_prefix_eq :
    ∀ (bs₁ bs₂ bs₃ : List (Expr .anon × BinderMeta)) (i : Nat) (body₁ body₂ : Expr .anon),
      ∃ pbs rbody pbody,
        (closeLams (bs₁ ++ bs₂) i body₁).stripLams bs₁.length = some (pbs, rbody) ∧
        (closeTelescope (bs₁ ++ bs₃) i body₂).stripPis bs₁.length = some (pbs, pbody) ∧
        pbs.length = bs₁.length ∧
        pbs.map Prod.snd = bs₁.map Prod.snd
  | [], _, _, _, body₁, body₂ => ⟨[], _, _, rfl, rfl, rfl, rfl⟩
  | (dom, bm) :: bs₁, bs₂, bs₃, i, body₁, body₂ => by
    obtain ⟨pbs', rbody', pbody', hL, hP, hlen, hsnd⟩ :=
      closeLams_closeTelescope_prefix_eq bs₁ bs₂ bs₃ (i + 1) body₁ body₂
    have hL' := abstract1_stripLams i bs₁.length 0 _ pbs' rbody' hL
    have hP' := abstract1_stripPis i bs₁.length 0 _ pbs' pbody' hP
    refine ⟨(dom, bm) :: pbs'.mapIdx (fun j b => (b.1.abstract1 i j, b.2)),
      rbody'.abstract1 i bs₁.length, pbody'.abstract1 i bs₁.length, ?_, ?_, by simp [hlen], ?_⟩
    · simp only [List.cons_append, closeLams, List.length_cons, Expr.stripLams]
      simpa using hL'
    · simp only [List.cons_append, closeTelescope, List.length_cons, Expr.stripPis]
      simpa using hP'
    · simp only [List.map_cons, ← hsnd]
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp

/-- Splitting `stripLams (m + n)` into `stripLams m` followed by `stripLams n`. -/
theorem stripLams_add :
    ∀ (m n : Nat) {e : Expr .anon} {bs₁ bs₂ : List (Expr .anon × BinderMeta)} {mid body : Expr .anon},
      e.stripLams m = some (bs₁, mid) →
      mid.stripLams n = some (bs₂, body) →
      e.stripLams (m + n) = some (bs₁ ++ bs₂, body)
  | 0, n, e, bs₁, bs₂, mid, body, h1, h2 => by
    simp only [Expr.stripLams, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa using h2
  | m + 1, n, .lam t b bm, bs₁, bs₂, mid, body, h1, h2 => by
    simp only [Expr.stripLams, Option.map_eq_some_iff] at h1
    obtain ⟨⟨bs₁', mid'⟩, hst1, heq⟩ := h1
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have ih := stripLams_add m n hst1 h2
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp [Expr.stripLams, ih]
  | _ + 1, _, .bvar _, _, _, _, _, h1, _ | _ + 1, _, .fvar _ _, _, _, _, _, h1, _
  | _ + 1, _, .sort _, _, _, _, _, h1, _ | _ + 1, _, .const _ _, _, _, _, _, h1, _
  | _ + 1, _, .app _ _, _, _, _, _, h1, _ | _ + 1, _, .forallE _ _ _, _, _, _, _, h1, _
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, h1, _ | _ + 1, _, .lit _, _, _, _, _, h1, _
  | _ + 1, _, .proj _ _ _, _, _, _, _, h1, _ => by simp [Expr.stripLams] at h1

/-- Two expressions with `n` leading lambdas whose domains and remaining bodies agree up to
`Expr.resetMeta` are themselves equal up to `Expr.resetMeta`. -/
theorem stripLams_resetMeta_eq :
    ∀ (n : Nat) {e₁ e₂ : Expr .anon} {bs₁ bs₂ : List (Expr .anon × BinderMeta)} {b₁ b₂ : Expr .anon},
      e₁.stripLams n = some (bs₁, b₁) →
      e₂.stripLams n = some (bs₂, b₂) →
      bs₁.map (fun b => b.1.resetMeta) = bs₂.map (fun b => b.1.resetMeta) →
      b₁.resetMeta = b₂.resetMeta →
      e₁.resetMeta = e₂.resetMeta
  | 0, e₁, e₂, bs₁, bs₂, b₁, b₂, h1, h2, _, hb => by
    simp only [Expr.stripLams, Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨_, rfl⟩ := h1
    obtain ⟨_, rfl⟩ := h2
    exact hb
  | n + 1, .lam t₁ body₁ _, .lam t₂ body₂ _, bs₁, bs₂, b₁, b₂, h1, h2, hdoms, hb => by
    simp only [Expr.stripLams, Option.map_eq_some_iff] at h1 h2
    obtain ⟨⟨bs₁', b₁'⟩, hst1, heq1⟩ := h1
    obtain ⟨⟨bs₂', b₂'⟩, hst2, heq2⟩ := h2
    simp only [Prod.mk.injEq] at heq1 heq2
    obtain ⟨rfl, rfl⟩ := heq1
    obtain ⟨rfl, rfl⟩ := heq2
    simp only [List.map_cons, List.cons.injEq] at hdoms
    have ih := stripLams_resetMeta_eq n hst1 hst2 hdoms.2 hb
    simp [Expr.resetMeta, hdoms.1, ih]
  | _ + 1, .bvar _, _, _, _, _, _, h1, _, _, _ | _ + 1, .fvar _ _, _, _, _, _, _, h1, _, _, _
  | _ + 1, .sort _, _, _, _, _, _, h1, _, _, _ | _ + 1, .const _ _, _, _, _, _, _, h1, _, _, _
  | _ + 1, .app _ _, _, _, _, _, _, h1, _, _, _ | _ + 1, .forallE _ _ _, _, _, _, _, _, h1, _, _, _
  | _ + 1, .letE _ _ _ _, _, _, _, _, _, h1, _, _, _ | _ + 1, .lit _, _, _, _, _, _, h1, _, _, _
  | _ + 1, .proj _ _ _, _, _, _, _, _, h1, _, _, _ => by simp [Expr.stripLams] at h1
  | _ + 1, .lam _ _ _, .bvar _, _, _, _, _, _, h2, _, _ | _ + 1, .lam _ _ _, .fvar _ _, _, _, _, _, _, h2, _, _
  | _ + 1, .lam _ _ _, .sort _, _, _, _, _, _, h2, _, _ | _ + 1, .lam _ _ _, .const _ _, _, _, _, _, _, h2, _, _
  | _ + 1, .lam _ _ _, .app _ _, _, _, _, _, _, h2, _, _ | _ + 1, .lam _ _ _, .forallE _ _ _, _, _, _, _, _, h2, _, _
  | _ + 1, .lam _ _ _, .letE _ _ _ _, _, _, _, _, _, h2, _, _ | _ + 1, .lam _ _ _, .lit _, _, _, _, _, _, h2, _, _
  | _ + 1, .lam _ _ _, .proj _ _ _, _, _, _, _, _, h2, _, _ => by simp [Expr.stripLams] at h2

/-- If `e₁.resetMeta = e₂.resetMeta` and both strip `n` Pis, then their Pi domains and remaining
bodies agree up to `Expr.resetMeta`. -/
theorem stripPis_resetMeta_eq :
    ∀ (n : Nat) {e₁ e₂ : Expr .anon} {bs₁ bs₂ : List (Expr .anon × BinderMeta)} {b₁ b₂ : Expr .anon},
      e₁.resetMeta = e₂.resetMeta →
      e₁.stripPis n = some (bs₁, b₁) →
      e₂.stripPis n = some (bs₂, b₂) →
      bs₁.map (fun b => b.1.resetMeta) = bs₂.map (fun b => b.1.resetMeta) ∧
      b₁.resetMeta = b₂.resetMeta
  | 0, e₁, e₂, bs₁, bs₂, b₁, b₂, hrm, h1, h2 => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨rfl, hrm⟩
  | n + 1, .forallE t₁ body₁ _, .forallE t₂ body₂ _, bs₁, bs₂, b₁, b₂, hrm, h1, h2 => by
    simp only [Expr.resetMeta, Expr.forallE.injEq] at hrm
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h1 h2
    obtain ⟨⟨bs₁', b₁'⟩, hst1, heq1⟩ := h1
    obtain ⟨⟨bs₂', b₂'⟩, hst2, heq2⟩ := h2
    simp only [Prod.mk.injEq] at heq1 heq2
    obtain ⟨rfl, rfl⟩ := heq1
    obtain ⟨rfl, rfl⟩ := heq2
    obtain ⟨hd, hb⟩ := stripPis_resetMeta_eq n hrm.2.1 hst1 hst2
    exact ⟨by simp [hrm.1, hd], hb⟩
  | _ + 1, .bvar _, _, _, _, _, _, _, h1, _ | _ + 1, .fvar _ _, _, _, _, _, _, _, h1, _
  | _ + 1, .sort _, _, _, _, _, _, _, h1, _ | _ + 1, .const _ _, _, _, _, _, _, _, h1, _
  | _ + 1, .app _ _, _, _, _, _, _, _, h1, _ | _ + 1, .lam _ _ _, _, _, _, _, _, _, h1, _
  | _ + 1, .letE _ _ _ _, _, _, _, _, _, _, h1, _ | _ + 1, .lit _, _, _, _, _, _, _, h1, _
  | _ + 1, .proj _ _ _, _, _, _, _, _, _, h1, _ => by simp [Expr.stripPis] at h1
  | _ + 1, .forallE _ _ _, .bvar _, _, _, _, _, _, _, h2 | _ + 1, .forallE _ _ _, .fvar _ _, _, _, _, _, _, _, h2
  | _ + 1, .forallE _ _ _, .sort _, _, _, _, _, _, _, h2 | _ + 1, .forallE _ _ _, .const _ _, _, _, _, _, _, _, h2
  | _ + 1, .forallE _ _ _, .app _ _, _, _, _, _, _, _, h2 | _ + 1, .forallE _ _ _, .lam _ _ _, _, _, _, _, _, _, h2
  | _ + 1, .forallE _ _ _, .letE _ _ _ _, _, _, _, _, _, _, h2 | _ + 1, .forallE _ _ _, .lit _, _, _, _, _, _, _, h2
  | _ + 1, .forallE _ _ _, .proj _ _ _, _, _, _, _, _, _, h2 => by simp [Expr.stripPis] at h2

/-- `Expr.resetMeta` commutes with `Expr.liftLooseBVars`. -/
theorem liftLooseBVars_resetMeta (s : Nat) :
    ∀ (e : Expr .anon) (c : Nat),
      (e.liftLooseBVars s c).resetMeta = e.resetMeta.liftLooseBVars s c
  | .bvar i, c => by simp only [Expr.liftLooseBVars, Expr.resetMeta]; split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp [Expr.liftLooseBVars, Expr.resetMeta, liftLooseBVars_resetMeta s f c,
      liftLooseBVars_resetMeta s a c]
  | .lam t b _, c => by
    simp [Expr.liftLooseBVars, Expr.resetMeta, liftLooseBVars_resetMeta s t c,
      liftLooseBVars_resetMeta s b (c + 1)]
  | .forallE t b _, c => by
    simp [Expr.liftLooseBVars, Expr.resetMeta, liftLooseBVars_resetMeta s t c,
      liftLooseBVars_resetMeta s b (c + 1)]
  | .letE t v b _, c => by
    simp [Expr.liftLooseBVars, Expr.resetMeta, liftLooseBVars_resetMeta s t c,
      liftLooseBVars_resetMeta s v c, liftLooseBVars_resetMeta s b (c + 1)]
  | .proj _ _ e, c => by
    simp [Expr.liftLooseBVars, Expr.resetMeta, liftLooseBVars_resetMeta s e c]

private theorem openPisAtFvars_len :
    ∀ (n : Nat) {e : Expr .anon} {d : Nat} {fvs : List (Expr .anon)} {rest : Expr .anon},
      openPisAtFvars n e d = some (fvs, rest) → fvs.length = n
  | 0, _, _, _, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; rfl
  | n + 1, .forallE _ b _, d, fvs, rest, h => by
    simp only [openPisAtFvars] at h
    cases hrec : openPisAtFvars n (b.instantiate1 (.fvar d _)) (d + 1) with
    | none => rw [hrec] at h; cases h
    | some p =>
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact congrArg Nat.succ (openPisAtFvars_len n hrec)
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [openPisAtFvars] at h

/-- Unpacking `classGenRule g recOf rlvls c x = some gen` into its `closeLams` form. -/
private theorem classGenRule_unpack {g : ClassGen .anon} {recOf : Nat → Option (Key .anon)}
    {rlvls : List Level} {c : Nat} {x : ClassCtor .anon} {gen : Expr .anon}
    (hgen : classGenRule g recOf rlvls c x = some gen) :
    ∃ (s : Nat) (fvs : List (Expr .anon)) (ihs : List (Expr .anon)),
      fvs.length = x.nF ∧
      gen = closeLams (g.pre ++ fvs.map g.binder) 0 (Expr.mkAppN (g.slotVar s) (fvs ++ ihs)) := by
  unfold classGenRule at hgen
  simp only [bind, Option.bind_eq_some_iff, pure] at hgen
  obtain ⟨⟨s, _⟩, _, ⟨fvs, _⟩, hopen, ws, _, ihs, _, heq⟩ := hgen
  exact ⟨s, fvs, ihs, openPisAtFvars_len x.nF hopen, (Option.some.inj heq).symm⟩

/-- Unpacking `classGenRecTy g c = some gty` into its `closeTelescope` form. -/
private theorem classGenRecTy_unpack {g : ClassGen .anon} {c : Nat} {gty : Expr .anon}
    (hty : classGenRecTy g c = some gty) :
    ∃ (ifs : List (Expr .anon)) (maj : Expr .anon),
      gty = closeTelescope (g.pre ++ ifs.map g.binder ++ [(maj, g.bm)]) 0
        (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (g.pre.length + ifs.length) maj])) := by
  unfold classGenRecTy at hty
  simp only [bind, Option.bind_eq_some_iff, pure] at hty
  obtain ⟨⟨ifs, maj⟩, _, heq⟩ := hty
  exact ⟨ifs, maj, (Option.some.inj heq).symm⟩

/-- Every generated rule `classGenRule g recOf rlvls c x = some gen` (with `g.pre` of length
`g.nP + g.slots.length` carrying `g.bm`) unconditionally strips `g.nP + g.slots.length + x.nF`
leading lambdas, every one of which carries `pw = Level.zeronessOf g.elim`. -/
theorem classGenRule_stripLams_pw {g : ClassGen .anon} {recOf : Nat → Option (Key .anon)}
    {rlvls : List Level} {c : Nat} {x : ClassCtor .anon} {gen : Expr .anon}
    (hpreLen : g.pre.length = g.nP + g.slots.length)
    (hpreBm : ∀ b ∈ g.pre, b.2 = g.bm)
    (hgen : classGenRule g recOf rlvls c x = some gen) :
    ∃ rbs rbody,
      gen.stripLams (g.nP + g.slots.length + x.nF) = some (rbs, rbody) ∧
      rbs.length = g.nP + g.slots.length + x.nF ∧
      rbs.all (fun b => b.2.pw == Level.zeronessOf g.elim) = true := by
  obtain ⟨s, fvs, ihs, hfpLen, rfl⟩ := classGenRule_unpack hgen
  have htot : (g.pre ++ fvs.map g.binder).length = g.nP + g.slots.length + x.nF := by
    simp [hpreLen, hfpLen]
  obtain ⟨rbs, rbody, hst, hlen, hsnd⟩ :=
    closeLams_stripLams (g.pre ++ fvs.map g.binder) 0
      (Expr.mkAppN (g.slotVar s) (fvs ++ ihs))
  rw [htot] at hst hlen
  refine ⟨rbs, rbody, hst, hlen, ?_⟩
  rw [List.all_eq_true]
  intro b hb
  have hmemSnd : b.2 ∈ (g.pre ++ fvs.map g.binder).map Prod.snd := by
    rw [← hsnd]; exact List.mem_map_of_mem hb
  obtain ⟨b₀, hb₀, hbEq⟩ := List.mem_map.mp hmemSnd
  rw [← hbEq]
  rcases List.mem_append.mp hb₀ with h1 | h2
  · rw [hpreBm b₀ h1]; exact beq_self_eq_true _
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; exact beq_self_eq_true _

/-- The first `g.nP + g.slots.length` lambda binders of `classGenRule g recOf rlvls c x` are
literally identical (domains and metadata) to the first `g.nP + g.slots.length` Pi binders of
`classGenRecTy g c`. -/
theorem classGenRule_prefix_eq_recTy {g : ClassGen .anon} {recOf : Nat → Option (Key .anon)}
    {rlvls : List Level} {c : Nat} {x : ClassCtor .anon} {gty gen : Expr .anon}
    (hpreLen : g.pre.length = g.nP + g.slots.length)
    (hty : classGenRecTy g c = some gty)
    (hgen : classGenRule g recOf rlvls c x = some gen) :
    ∃ pbs rbody pbody,
      gen.stripLams (g.nP + g.slots.length) = some (pbs, rbody) ∧
      gty.stripPis (g.nP + g.slots.length) = some (pbs, pbody) ∧
      pbs.length = g.nP + g.slots.length := by
  obtain ⟨ifs, maj, rfl⟩ := classGenRecTy_unpack hty
  obtain ⟨s, fvs, ihs, _, rfl⟩ := classGenRule_unpack hgen
  obtain ⟨pbs, rbody, pbody, hL, hP, hlen, _⟩ :=
    closeLams_closeTelescope_prefix_eq g.pre (fvs.map g.binder)
      (ifs.map g.binder ++ [(maj, g.bm)]) 0
      (Expr.mkAppN (g.slotVar s) (fvs ++ ihs))
      (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (g.pre.length + ifs.length) maj]))
  rw [List.append_assoc]
  rw [hpreLen] at hL hP hlen ⊢
  exact ⟨pbs, rbody, pbody, hL, hP, hlen⟩

/-- Discharges `classRecsRulesOk` over `oracleOps T`, automatically supplying `stripLams` and
binder-datum (`pw == Level.zeronessOf g.elim`) from `classGenRule_stripLams_pw`. -/
theorem classRecsRulesOk_of_genRules {T : OracleTables} (hT : OracleSound T)
    {feT feR : FEnv .anon} {g : ClassGen .anon} {recOf : Nat → Option (Key .anon)}
    {cvGs : List (ConstantVal .anon)} {recCls : List Nat} {rhssList : List (List (Expr .anon))}
    (hpreLen : g.pre.length = g.nP + g.slots.length)
    (hpreBm : ∀ b ∈ g.pre, b.2 = g.bm)
    (h1 : cvGs.length = recCls.length)
    (h2 : cvGs.length = rhssList.length)
    (hall : ∀ (j : Nat) (cvG : ConstantVal .anon) (c : Nat) (gens : List (Expr .anon)),
      cvGs[j]? = some cvG → recCls[j]? = some c → rhssList[j]? = some gens →
      (g.ctors.getD c []).length = gens.length ∧
      ∀ (k : Nat) (x : ClassCtor .anon) (gen : Expr .anon),
        (g.ctors.getD c [])[k]? = some x → gens[k]? = some gen →
        classGenRule g recOf (cvG.levelParams.map .param) c x = some gen ∧
        let n := g.nP + g.slots.length + x.nF
        gen.looseBVarsBounded 0 = true ∧
        gen.hasFvar = false ∧
        gen.allLevelParamsDefined cvG.levelParams = true ∧
        gen.constsResolveF feR = true ∧
        (∃ fvs rest, openLamsAtFvars n gen 0 = some (fvs, rest) ∧
          (∃ ty, rulesJ.infer feR.env n rest ty) ∧
          (∀ ty, rulesJ.infer feR.env n rest ty →
            n = 0 ∨
            match rest.lamPw with
            | some pwI => Level.zeronessOf g.elim = pwI
            | none =>
              typeSortPW (fun _ => none) ty = some (Level.zeronessOf g.elim) ∨
              ((∃ tt, rulesJ.infer feR.env n ty tt) ∧
                ∀ tt, rulesJ.infer feR.env n ty tt →
                  (∃ v, rulesJ.sort feR.env n tt v) ∧
                  ∀ v, rulesJ.sort feR.env n tt v → Level.zeronessOf v = Level.zeronessOf g.elim))) ∧
        (∀ rbs rbody, gen.stripLams n = some (rbs, rbody) →
          rbs.all (fun b => b.1.constsResolveF feT) = true)) :
    classRecsRulesOk (oracleOps T) .plain feT feR g recOf (Level.zeronessOf g.elim) cvGs recCls =
      .ok ((cvGs.zip (recCls.zip rhssList)).map fun (cvG, c, gens) =>
        (cvG, g.cls.getD c default, gens)) := by
  refine classRecsRulesOk_oracle_ok hT h1 h2 fun j cvG c gens hcv hc hgens => ?_
  obtain ⟨hlen, hrules⟩ := hall j cvG c gens hcv hc hgens
  refine ⟨hlen, fun k x gen hx hgen => ?_⟩
  obtain ⟨hgr, hlb, hnfv, hlps, hresR, hopen, hdomRes⟩ := hrules k x gen hx hgen
  obtain ⟨rbs, rbody, hstrip, _, hpw⟩ := classGenRule_stripLams_pw hpreLen hpreBm hgr
  exact ⟨hgr, hlb, hnfv, hlps, hresR, hopen, rbs, rbody, hstrip, hdomRes rbs rbody hstrip, hpw⟩

/-! ## Section 3: Circuit-level `TmExact` specs for `expr_lift`, `rule_lam_doms`, `compare_rules`,
`populate_rules`, and `canonical_rules_at_pos` -/

private theorem tmExact_depth_le {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {k k' : Nat} {E : KExpr} {p : SV}
    (hk : k ≤ k') (hE : Decl.TmExact κ 0 Γ h k E p) : Decl.TmExact κ 0 Γ h k' E p := by
  induction hE generalizing k' with
  | bvarLocal cell hsm hlt => exact .bvarLocal cell hsm (Nat.lt_of_lt_of_le hlt hk)
  | bvarFree _ _ _ hd => omega
  | sort cell hℓ => exact .sort cell hℓ
  | const cell ha hls => exact .const cell ha hls
  | litNat cell hl hne => exact .litNat cell hl hne
  | litStr cell hb hs => exact .litStr cell hb hs
  | app cell _ _ ihf iha => exact .app cell (ihf hk) (iha hk)
  | lam cell _ _ hℓ iht ihb => exact .lam cell (iht hk) (ihb (Nat.add_le_add_right hk 1)) hℓ
  | forallE cell _ _ hℓ iht ihb => exact .forallE cell (iht hk) (ihb (Nat.add_le_add_right hk 1)) hℓ
  | letE cell _ _ _ iht ihv ihb => exact .letE cell (iht hk) (ihv hk) (ihb (Nat.add_le_add_right hk 1))
  | proj cell ha _ ihe => exact .proj cell ha (ihe hk)

private theorem liftLooseBVars_comm (s₁ s₂ : Nat) :
    ∀ (e : KExpr) (c₁ c₂ : Nat), c₁ ≤ c₂ →
      (e.liftLooseBVars s₁ c₁).liftLooseBVars s₂ (c₂ + s₁) =
        (e.liftLooseBVars s₂ c₂).liftLooseBVars s₁ c₁
  | .bvar i, c₁, c₂, hle => by
    simp only [Expr.liftLooseBVars]
    by_cases h1 : c₁ ≤ i
    · by_cases h2 : c₂ ≤ i
      · simp only [ite_eq_left h1, ite_eq_left h2, Expr.liftLooseBVars,
          ite_eq_left (by omega : c₂ + s₁ ≤ i + s₁), ite_eq_left (by omega : c₁ ≤ i + s₂)]
        congr 1; omega
      · simp only [ite_eq_left h1, ite_eq_right h2, Expr.liftLooseBVars,
          ite_eq_right (by omega : ¬ c₂ + s₁ ≤ i + s₁)]
    · have h2 : ¬ c₂ ≤ i := by omega
      have h3 : ¬ c₂ + s₁ ≤ i := by omega
      simp only [ite_eq_right h1, ite_eq_right h2, Expr.liftLooseBVars, ite_eq_right h3]
  | .fvar _ _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, c₁, c₂, hle => by
    simp [Expr.liftLooseBVars, liftLooseBVars_comm s₁ s₂ f c₁ c₂ hle,
      liftLooseBVars_comm s₁ s₂ a c₁ c₂ hle]
  | .lam t b _, c₁, c₂, hle => by
    have h1 := liftLooseBVars_comm s₁ s₂ t c₁ c₂ hle
    have h2 := liftLooseBVars_comm s₁ s₂ b (c₁ + 1) (c₂ + 1) (by omega)
    rw [show c₂ + 1 + s₁ = c₂ + s₁ + 1 by omega] at h2
    simp [Expr.liftLooseBVars, h1, h2]
  | .forallE t b _, c₁, c₂, hle => by
    have h1 := liftLooseBVars_comm s₁ s₂ t c₁ c₂ hle
    have h2 := liftLooseBVars_comm s₁ s₂ b (c₁ + 1) (c₂ + 1) (by omega)
    rw [show c₂ + 1 + s₁ = c₂ + s₁ + 1 by omega] at h2
    simp [Expr.liftLooseBVars, h1, h2]
  | .letE t v b _, c₁, c₂, hle => by
    have h1 := liftLooseBVars_comm s₁ s₂ t c₁ c₂ hle
    have h2 := liftLooseBVars_comm s₁ s₂ v c₁ c₂ hle
    have h3 := liftLooseBVars_comm s₁ s₂ b (c₁ + 1) (c₂ + 1) (by omega)
    rw [show c₂ + 1 + s₁ = c₂ + s₁ + 1 by omega] at h3
    simp [Expr.liftLooseBVars, h1, h2, h3]
  | .proj _ _ e, c₁, c₂, hle => by
    simp [Expr.liftLooseBVars, liftLooseBVars_comm s₁ s₂ e c₁ c₂ hle]

private theorem liftLooseBVars_instantiate1Lift (v : KExpr) (shift cut : Nat) :
    ∀ (e : KExpr) (j : Nat),
      (e.instantiate1Lift v j).liftLooseBVars shift (cut + j) =
        (e.liftLooseBVars shift (cut + j + 1)).instantiate1Lift (v.liftLooseBVars shift cut) j
  | .bvar i, j => by
    simp only [Expr.instantiate1Lift, Expr.liftLooseBVars]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ cut + i + 1 ≤ i := by omega
      simp only [↓reduceIte, hnot, Expr.instantiate1Lift]
      exact liftLooseBVars_comm i shift v 0 cut (Nat.zero_le _)
    · by_cases hgt : j < i
      · by_cases hcut : cut + j + 1 ≤ i
        · have hge : cut + j ≤ i - 1 := by omega
          have hne : i + shift ≠ j := by omega
          have hgt' : j < i + shift := by omega
          simp only [ite_eq_right hij, ite_eq_left hgt, Expr.liftLooseBVars, ite_eq_left hge,
            ite_eq_left hcut, Expr.instantiate1Lift, ite_eq_right hne, ite_eq_left hgt']
          congr 1; omega
        · have hnge : ¬ cut + j ≤ i - 1 := by omega
          simp only [ite_eq_right hij, ite_eq_left hgt, Expr.liftLooseBVars, ite_eq_right hnge,
            ite_eq_right hcut, Expr.instantiate1Lift]
      · have hncut : ¬ cut + j + 1 ≤ i := by omega
        have hncut2 : ¬ cut + j ≤ i := by omega
        simp only [ite_eq_right hij, ite_eq_right hgt, Expr.liftLooseBVars, ite_eq_right hncut2,
          ite_eq_right hncut, Expr.instantiate1Lift]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, j => by
    simp [Expr.instantiate1Lift, Expr.liftLooseBVars,
      liftLooseBVars_instantiate1Lift v shift cut f j,
      liftLooseBVars_instantiate1Lift v shift cut a j]
  | .lam t b _, j => by
    have h1 := liftLooseBVars_instantiate1Lift v shift cut t j
    have h2 := liftLooseBVars_instantiate1Lift v shift cut b (j + 1)
    rw [show cut + (j + 1) = cut + j + 1 by omega] at h2
    simp [Expr.instantiate1Lift, Expr.liftLooseBVars, h1, h2]
  | .forallE t b _, j => by
    have h1 := liftLooseBVars_instantiate1Lift v shift cut t j
    have h2 := liftLooseBVars_instantiate1Lift v shift cut b (j + 1)
    rw [show cut + (j + 1) = cut + j + 1 by omega] at h2
    simp [Expr.instantiate1Lift, Expr.liftLooseBVars, h1, h2]
  | .letE t val b _, j => by
    have h1 := liftLooseBVars_instantiate1Lift v shift cut t j
    have h2 := liftLooseBVars_instantiate1Lift v shift cut val j
    have h3 := liftLooseBVars_instantiate1Lift v shift cut b (j + 1)
    rw [show cut + (j + 1) = cut + j + 1 by omega] at h3
    simp [Expr.instantiate1Lift, Expr.liftLooseBVars, h1, h2, h3]
  | .proj _ _ e, j => by
    simp [Expr.instantiate1Lift, Expr.liftLooseBVars,
      liftLooseBVars_instantiate1Lift v shift cut e j]

private theorem liftLooseBVars_eq_of_idxAll {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {h : Heap F} {b shift : Nat} {k m cut : Nat} {E : KExpr} {p : SV}
    (hE : Decl.TmExact κ 0 Γ h k E p)
    (idx : Core.Specs.Subst.IdxAll h (fun m' i => ZMod.val i < b + m') m p)
    (hbc : b ≤ cut) :
    E.liftLooseBVars shift (cut + m) = E := by
  induction hE generalizing m with
  | bvarLocal cell _ _ =>
    cases idx with
    | bvar cell' hlt =>
      rw [cell] at cell'
      injection cell' with hval
      injection hval with _ _ hargs
      injection hargs with hi
      injection hi with hiEq
      subst hiEq
      simp only [Expr.liftLooseBVars]
      rw [ite_eq_right (by omega)]
    | _ => rw [cell] at *; simp_all
  | bvarFree _ _ _ hd => omega
  | sort _ _ => rfl
  | const _ _ _ => rfl
  | litNat _ _ _ => rfl
  | litStr _ _ _ => rfl
  | app cell _ _ ihf iha =>
    cases idx with
    | app cell' idxf idxa =>
      rw [cell] at cell'
      injection cell' with hval
      injection hval with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      simp only [Expr.liftLooseBVars, ihf idxf, iha idxa]
    | _ => rw [cell] at *; simp_all
  | lam cell _ _ _ iht ihb =>
    cases idx with
    | lam cell' idxt idxb =>
      rw [cell] at cell'
      injection cell' with hval
      injection hval with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, _⟩ := hargs
      have h1 := iht idxt
      have h2 := ihb idxb
      rw [show cut + (m + 1) = cut + m + 1 by omega] at h2
      simp only [Expr.liftLooseBVars, h1, h2]
    | _ => rw [cell] at *; simp_all
  | forallE cell _ _ _ iht ihb =>
    cases idx with
    | forallE cell' idxt idxb =>
      rw [cell] at cell'
      injection cell' with hval
      injection hval with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, _⟩ := hargs
      have h1 := iht idxt
      have h2 := ihb idxb
      rw [show cut + (m + 1) = cut + m + 1 by omega] at h2
      simp only [Expr.liftLooseBVars, h1, h2]
    | _ => rw [cell] at *; simp_all
  | letE cell _ _ _ _ ihv ihb =>
    cases idx with
    | letE cell' _ idxv idxb =>
      rw [cell] at cell'
      injection cell' with hval
      injection hval with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      have h2 := ihv idxv
      have h3 := ihb idxb
      rw [show cut + (m + 1) = cut + m + 1 by omega] at h3
      change (Expr.instantiate1Lift _ _ 0).liftLooseBVars shift (cut + m) = _
      rw [← Nat.add_zero (cut + m), liftLooseBVars_instantiate1Lift, Nat.add_zero, h2, h3]
    | _ => rw [cell] at *; simp_all
  | proj cell _ _ ihe =>
    cases idx with
    | proj cell' idxe =>
      rw [cell] at cell'
      injection cell' with hval
      injection hval with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨_, _, rfl⟩ := hargs
      simp only [Expr.liftLooseBVars, ihe idxe]
    | _ => rw [cell] at *; simp_all

private theorem tmExact_store_bvar {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {k i : Nat} (hlt : i < k) (hsmall : i < 9223372036854775808) :
    Decl.TmExact κ 0 Γ (h ++ [.construct kexprEnum "BVar" [.field (i : F)]]) k (.bvar i)
      (.ptr (.enum kexprEnum) h.length) := by
  have hmod : i < Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; omega
  have hv : ZMod.val (i : F) = i := ZMod.val_natCast_of_lt hmod
  have hcell : (h ++ [.construct kexprEnum "BVar" [.field (i : F)]])[h.length]? =
      some (.construct kexprEnum "BVar" [.field (i : F)]) := by simp
  simpa [hv] using Decl.TmExact.bvarLocal (κ := κ) (d := 0) (Γ := Γ) hcell (by omega) (by omega)

private theorem tmExact_store_app {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {k : Nat} {F' A : KExpr} {pf pa : SV}
    (hf : Decl.TmExact κ 0 Γ h k F' pf) (ha : Decl.TmExact κ 0 Γ h k A pa) :
    Decl.TmExact κ 0 Γ (h ++ [.construct kexprEnum "App" [pf, pa]]) k (.app F' A)
      (.ptr (.enum kexprEnum) h.length) :=
  .app (by simp) (hf.mono (Heap.Extends.snoc _ _)) (ha.mono (Heap.Extends.snoc _ _))

private theorem tmExact_store_lam {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {k : Nat} {T B : KExpr} {ℓ : KLevel} {pt pb pℓ : SV}
    (ht : Decl.TmExact κ 0 Γ h k T pt) (hb : Decl.TmExact κ 0 Γ h (k + 1) B pb)
    (hℓ : RepKLevel h ℓ pℓ) :
    Decl.TmExact κ 0 Γ (h ++ [.construct kexprEnum "Lam" [pt, pb, pℓ]]) k (.lam T B (Core.bmeta ℓ))
      (.ptr (.enum kexprEnum) h.length) :=
  .lam (by simp) (ht.mono (Heap.Extends.snoc _ _)) (hb.mono (Heap.Extends.snoc _ _))
    (hℓ.mono (Heap.Extends.snoc _ _))

private theorem tmExact_store_forallE {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {k : Nat} {T B : KExpr} {ℓ : KLevel} {pt pb pℓ : SV}
    (ht : Decl.TmExact κ 0 Γ h k T pt) (hb : Decl.TmExact κ 0 Γ h (k + 1) B pb)
    (hℓ : RepKLevel h ℓ pℓ) :
    Decl.TmExact κ 0 Γ (h ++ [.construct kexprEnum "Forall" [pt, pb, pℓ]]) k
      (.forallE T B (Core.bmeta ℓ)) (.ptr (.enum kexprEnum) h.length) :=
  .forallE (by simp) (ht.mono (Heap.Extends.snoc _ _)) (hb.mono (Heap.Extends.snoc _ _))
    (hℓ.mono (Heap.Extends.snoc _ _))

private theorem tmExact_store_letE {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {k : Nat} {T V B : KExpr} {pt pv pb : SV}
    (ht : Decl.TmExact κ 0 Γ h k T pt) (hv : Decl.TmExact κ 0 Γ h k V pv)
    (hb : Decl.TmExact κ 0 Γ h (k + 1) B pb) :
    Decl.TmExact κ 0 Γ (h ++ [.construct kexprEnum "Let" [pt, pv, pb]]) k (Core.instShift V 0 B)
      (.ptr (.enum kexprEnum) h.length) :=
  .letE (by simp) (ht.mono (Heap.Extends.snoc _ _)) (hv.mono (Heap.Extends.snoc _ _))
    (hb.mono (Heap.Extends.snoc _ _))

private theorem tmExact_store_proj {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {k : Nat} {a : ByteAddr} {i : F} {E : KExpr} {pa pe : SV}
    [Core.Resolved (κ (ixAddr a))] [Core.ProjPermitted κ (ixAddr a)]
    (ha : AddressRef h a pa) (he : Decl.TmExact κ 0 Γ h k E pe) :
    Decl.TmExact κ 0 Γ (h ++ [.construct kexprEnum "Proj" [pa, .field i, pe]]) k
      (.proj (κ (ixAddr a)) (ZMod.val i) E) (.ptr (.enum kexprEnum) h.length) :=
  .proj (by simp) (Bytes.repAddressRef_heapMono₂ addrTy (Heap.Extends.snoc _ _) ha)
    (he.mono (Heap.Extends.snoc _ _))

private theorem val_natCast_lt_gold {n : Nat} (hn : n < 18446744069414584321) :
    ZMod.val (n : F) = n :=
  ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)

private theorem ltf_zero {a b : Nat} {h h' : Heap F} {cs : List (Call F)}
    (ha : a < 18446744069414584321) (hb : b < 18446744069414584321)
    (ev : ObsFn Obs.W "UInt32::less_than_fields" [.field (a : F), .field (b : F)] h (.field 0) h' cs) :
    h' = h ∧ b ≤ a ∧ b < 4294967296 := by
  obtain ⟨x, y, hx, hy, _, hyLt, hres, hh⟩ := Core.SubstAux.ltf ev
  injection hx with hx; injection hy with hy; subst hx hy
  have h1 : ZMod.val (a : F) = a := val_natCast_lt_gold ha
  have h2 : ZMod.val (b : F) = b := val_natCast_lt_gold hb
  rw [h1, h2] at hres
  rw [h2] at hyLt
  refine ⟨hh, ?_, hyLt⟩
  by_contra hlt
  have hlt' : a < b := by omega
  rw [ite_eq_left hlt'] at hres
  exact absurd (Value.field.inj hres) (by decide)

private theorem ltf_one {a b : Nat} {h h' : Heap F} {cs : List (Call F)}
    (ha : a < 18446744069414584321) (hb : b < 18446744069414584321)
    (ev : ObsFn Obs.W "UInt32::less_than_fields" [.field (a : F), .field (b : F)] h (.field 1) h' cs) :
    h' = h ∧ a < b ∧ b < 4294967296 := by
  obtain ⟨x, y, hx, hy, _, hyLt, hres, hh⟩ := Core.SubstAux.ltf ev
  injection hx with hx; injection hy with hy; subst hx hy
  have h1 : ZMod.val (a : F) = a := val_natCast_lt_gold ha
  have h2 : ZMod.val (b : F) = b := val_natCast_lt_gold hb
  rw [h1, h2] at hres
  rw [h2] at hyLt
  refine ⟨hh, ?_, hyLt⟩
  by_contra hge
  rw [ite_eq_right hge] at hres
  exact absurd (Value.field.inj hres) (by decide)

private theorem ltf_heap {a b r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "UInt32::less_than_fields" [a, b] h r h' cs) : h' = h :=
  (Core.SubstAux.ltf ev).choose_spec.choose_spec.2.2.2.2.2

private theorem expr_lift_tmExact_aux {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ (fname : String) (args : List SV) (h : Heap F) (r : SV) (h' : Heap F) (cs : List (Call F)),
      ObsFn Obs.W fname args h r h' cs →
      Bounded cs →
      (fname = "KernelSubst::expr_lift" →
        ∀ (pe : SV) (shift cut k : Nat) (E : KExpr),
          args = [pe, .field (shift : F), .field (cut : F)] →
          shift < 4611686018427387904 →
          cut < 4294967296 →
          Decl.TmExact κ 0 Γ h k E pe →
          Decl.TmExact κ 0 Γ h' (k + shift) (E.liftLooseBVars shift cut) r) ∧
      (fname = "KernelSubst::expr_lift_let" →
        ∀ (pt pv pb : SV) (shift cut k : Nat) (T V B : KExpr),
          args = [pt, pv, pb, .field (shift : F), .field (cut : F)] →
          shift < 4611686018427387904 →
          cut + 1 < 4294967296 →
          Decl.TmExact κ 0 Γ h k T pt →
          Decl.TmExact κ 0 Γ h k V pv →
          Decl.TmExact κ 0 Γ h (k + 1) B pb →
          Decl.TmExact κ 0 Γ h' (k + shift) ((Core.instShift V 0 B).liftLooseBVars shift cut) r) :=
  ObsFn.strong_induction (world := Obs.W)
    (fun fname args h r h' cs =>
      Bounded cs →
      (fname = "KernelSubst::expr_lift" →
        ∀ (pe : SV) (shift cut k : Nat) (E : KExpr),
          args = [pe, .field (shift : F), .field (cut : F)] →
          shift < 4611686018427387904 →
          cut < 4294967296 →
          Decl.TmExact κ 0 Γ h k E pe →
          Decl.TmExact κ 0 Γ h' (k + shift) (E.liftLooseBVars shift cut) r) ∧
      (fname = "KernelSubst::expr_lift_let" →
        ∀ (pt pv pb : SV) (shift cut k : Nat) (T V B : KExpr),
          args = [pt, pv, pb, .field (shift : F), .field (cut : F)] →
          shift < 4611686018427387904 →
          cut + 1 < 4294967296 →
          Decl.TmExact κ 0 Γ h k T pt →
          Decl.TmExact κ 0 Γ h k V pv →
          Decl.TmExact κ 0 Γ h (k + 1) B pb →
          Decl.TmExact κ 0 Γ h' (k + shift) ((Core.instShift V 0 B).liftLooseBVars shift cut) r))
    (fun fname args h r h' cs ev ih bd => by
      constructor
      · intro hfn pe shift cut k E hargs hsh hcut hE
        subst hfn hargs
        match Obs.«KernelSubst::expr_lift».obs ev with
        | .n0 (hv14 := hzero) (he16 := hr) (he17 := hh) .. =>
          subst hr hh
          have hs0 : shift = 0 := by
            have hv := congrArg ZMod.val (Value.field.inj hzero)
            rw [val_natCast_lt_gold (by omega), ZMod.val_zero] at hv
            exact hv
          subst hs0
          simpa [Expr.liftLooseBVars_zero] using hE
        | .other_n0 _ _ cs34 _ cs57 _ e1 e2 hr hh hc =>
          subst hr hh hc
          have bd1 : Bounded cs34 := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          obtain ⟨rfl, hlbr⟩ := Core.SubstAux.gall κ .expr_lbr _ _ _ _ _ e1 r rfl bd1
          obtain ⟨b, rfl, hbLe, _, hidx, _, _⟩ := hlbr 0 Γ k E hE.toTm
          have hbLt : b < 18446744069414584321 := by unfold Core.Specs.Subst.idxBound at hbLe; omega
          obtain ⟨rfl, hbc, _⟩ := ltf_zero (by omega) hbLt e2
          have hliftEq : E.liftLooseBVars shift cut = E := by
            simpa using liftLooseBVars_eq_of_idxAll (shift := shift) hE hidx hbc
          rw [hliftEq]
          exact tmExact_depth_le (Nat.le_add_right k shift) hE
        | .other_n1_BVar _ _ cs34 _ cs57 _ _ _ e1 e2 ld hr hh op hc =>
          subst hr hh hc
          have bd1 : Bounded cs34 := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          obtain ⟨rfl, hlbr⟩ := Core.SubstAux.gall κ .expr_lbr _ _ _ _ _ e1 pe rfl bd1
          obtain ⟨b, rfl, hbLe, _, hidx, hmin, _⟩ := hlbr 0 Γ k E hE.toTm
          have hbLt : b < 18446744069414584321 := by unfold Core.Specs.Subst.idxBound at hbLe; omega
          obtain ⟨rfl, hcb, hb32⟩ := ltf_one (by omega) hbLt e2
          cases hE with
          | @bvarLocal _ _ i cell hsm hilt =>
            simp [loadValue, cell] at ld
            subst ld
            have hiLtB : ZMod.val i < b := by
              cases hidx with
              | bvar cell' hlt =>
                rw [cell] at cell'
                injection cell' with hval; injection hval with _ _ hargs
                injection hargs with hiEq; injection hiEq with hi; subst hi
                simpa using hlt
              | _ => rw [cell] at *; simp_all
            have hge : cut ≤ ZMod.val i := by
              by_contra hlt
              exact hmin cut hcb (.bvar cell (by omega))
            have hadd : evalBinOp .add (.field i : SV) (.field (shift : F)) =
                .ok (.field ((ZMod.val i + shift : Nat) : F) : SV) := by
              simp [evalBinOp, Nat.cast_add]
            have hvEq := Except.ok.inj (op.symm.trans hadd)
            subst hvEq
            simp only [Expr.liftLooseBVars, ite_eq_left hge]
            exact tmExact_store_bvar (by omega) (by omega)
          | bvarFree _ _ _ hd => omega
          | sort cell _ | const cell _ _ | litNat cell _ _ | litStr cell _ _
          | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _ | proj cell _ _ =>
            simp [loadValue, cell] at ld
        | .other_n1_App _ _ cs34 _ cs57 xf xa _ _ _ csf _ csa _ e1 e2 ld hr hh ef ea hc =>
          subst hr hh hc
          have bd1 : Bounded cs34 := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          obtain ⟨rfl, _⟩ := Core.SubstAux.gall κ .expr_lbr _ _ _ _ _ e1 pe rfl bd1
          have hh2 := ltf_heap e2
          subst hh2
          obtain ⟨F', A, rfl, hf, ha⟩ := hE.app_of_load ld
          have bdf : Bounded csf := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          have bda : Bounded csa := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          have rf := (ih _ _ _ _ _ _ (by simp; omega) ef bdf).1 rfl xf shift cut k F' rfl hsh hcut hf
          have ra := (ih _ _ _ _ _ _ (by simp; omega) ea bda).1 rfl xa shift cut k A rfl hsh hcut
            (ha.mono ef.heap_extends)
          exact tmExact_store_app (rf.mono ea.heap_extends) ra
        | .other_n1_Lam _ _ cs34 _ cs57 xty xbody xbl _ _ _ cst _ csb _ _ e1 e2 ld hr hh ety op ebody hc =>
          subst hr hh hc
          have bd1 : Bounded cs34 := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          obtain ⟨rfl, hlbr⟩ := Core.SubstAux.gall κ .expr_lbr _ _ _ _ _ e1 pe rfl bd1
          obtain ⟨b, rfl, hbLe, _, _, _, _⟩ := hlbr 0 Γ k E hE.toTm
          have hbLt : b < 18446744069414584321 := by unfold Core.Specs.Subst.idxBound at hbLe; omega
          obtain ⟨rfl, hcb, hb32⟩ := ltf_one (by omega) hbLt e2
          have hcut1 : cut + 1 < 4294967296 := by omega
          obtain ⟨T, B, ℓ, rfl, ht, hb, hℓ⟩ := hE.lam_of_load ld
          rw [Decl.evalBinOp_add_one cut op] at ebody
          have bdt : Bounded cst := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          have bdb : Bounded csb := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          have rt := (ih _ _ _ _ _ _ (by simp; omega) ety bdt).1 rfl xty shift cut k T rfl hsh hcut ht
          have rb := (ih _ _ _ _ _ _ (by simp; omega) ebody bdb).1 rfl xbody shift (cut + 1) (k + 1) B rfl
            hsh hcut1 (hb.mono ety.heap_extends)
          rw [show k + 1 + shift = k + shift + 1 by omega] at rb
          exact tmExact_store_lam (rt.mono ebody.heap_extends) rb
            (hℓ.mono (ety.heap_extends.trans ebody.heap_extends))
        | .other_n1_Forall _ _ cs34 _ cs57 xty xbody xbl _ _ _ cst _ csb _ _ e1 e2 ld hr hh ety op ebody hc =>
          subst hr hh hc
          have bd1 : Bounded cs34 := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          obtain ⟨rfl, hlbr⟩ := Core.SubstAux.gall κ .expr_lbr _ _ _ _ _ e1 pe rfl bd1
          obtain ⟨b, rfl, hbLe, _, _, _, _⟩ := hlbr 0 Γ k E hE.toTm
          have hbLt : b < 18446744069414584321 := by unfold Core.Specs.Subst.idxBound at hbLe; omega
          obtain ⟨rfl, hcb, hb32⟩ := ltf_one (by omega) hbLt e2
          have hcut1 : cut + 1 < 4294967296 := by omega
          obtain ⟨T, B, ℓ, rfl, ht, hb, hℓ⟩ := hE.forallE_of_load ld
          rw [Decl.evalBinOp_add_one cut op] at ebody
          have bdt : Bounded cst := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          have bdb : Bounded csb := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          have rt := (ih _ _ _ _ _ _ (by simp; omega) ety bdt).1 rfl xty shift cut k T rfl hsh hcut ht
          have rb := (ih _ _ _ _ _ _ (by simp; omega) ebody bdb).1 rfl xbody shift (cut + 1) (k + 1) B rfl
            hsh hcut1 (hb.mono ety.heap_extends)
          rw [show k + 1 + shift = k + shift + 1 by omega] at rb
          exact tmExact_store_forallE (rt.mono ebody.heap_extends) rb
            (hℓ.mono (ety.heap_extends.trans ebody.heap_extends))
        | .other_n1_Let _ _ cs34 _ cs57 xty xval xbody csl _ e1 e2 ld elet hc =>
          subst hc
          have bd1 : Bounded cs34 := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          obtain ⟨rfl, hlbr⟩ := Core.SubstAux.gall κ .expr_lbr _ _ _ _ _ e1 pe rfl bd1
          obtain ⟨b, rfl, hbLe, _, _, _, _⟩ := hlbr 0 Γ k E hE.toTm
          have hbLt : b < 18446744069414584321 := by unfold Core.Specs.Subst.idxBound at hbLe; omega
          obtain ⟨rfl, hcb, hb32⟩ := ltf_one (by omega) hbLt e2
          have hcut1 : cut + 1 < 4294967296 := by omega
          obtain ⟨T, V, B, rfl, ht, hv, hb⟩ := hE.letE_of_load ld
          have bdl : Bounded csl := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          exact (ih _ _ _ _ _ _ (by simp; omega) elet bdl).2 rfl xty xval xbody shift cut k T V B
            rfl hsh hcut1 ht hv hb
        | .other_n1_Proj _ _ cs34 _ cs57 xtidx xfidx xe1 _ _ cse _ e1 e2 ld hr hh ee1 hc =>
          subst hr hh hc
          have bd1 : Bounded cs34 := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          obtain ⟨rfl, _⟩ := Core.SubstAux.gall κ .expr_lbr _ _ _ _ _ e1 pe rfl bd1
          have hh2 := ltf_heap e2
          subst hh2
          cases hE with
          | @proj _ _ _ ep _ _ _ _ _ cell ha he1 =>
            simp [loadValue, cell] at ld
            obtain ⟨rfl, rfl, rfl⟩ := ld
            have bde : Bounded cse := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
            have re1 := (ih _ _ _ _ _ _ (by simp; omega) ee1 bde).1 rfl ep shift cut k _ rfl
              hsh hcut he1
            exact tmExact_store_proj (Bytes.repAddressRef_heapMono₂ addrTy ee1.heap_extends ha) re1
          | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _
          | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
          | litNat cell _ _ | litStr cell _ _ =>
            simp [loadValue, cell] at ld
        | .other_n1_other _ _ cs34 _ cs57 _ _ e1 e2 ld hnb hna hnl hnf hnlet hnp hr hh hc =>
          subst hr hh hc
          have bd1 : Bounded cs34 := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          obtain ⟨rfl, _⟩ := Core.SubstAux.gall κ .expr_lbr _ _ _ _ _ e1 r rfl bd1
          have hh2 := ltf_heap e2
          subst hh2
          cases hE with
          | bvarLocal cell _ _ => simp [loadValue, cell] at ld; exact absurd ld.symm (hnb _ rfl)
          | bvarFree _ _ _ hd => omega
          | app cell _ _ => simp [loadValue, cell] at ld; exact absurd ld.symm (hna _ rfl)
          | lam cell _ _ _ => simp [loadValue, cell] at ld; exact absurd ld.symm (hnl _ rfl)
          | forallE cell _ _ _ => simp [loadValue, cell] at ld; exact absurd ld.symm (hnf _ rfl)
          | letE cell _ _ _ => simp [loadValue, cell] at ld; exact absurd ld.symm (hnlet _ rfl)
          | proj cell _ _ => simp [loadValue, cell] at ld; exact absurd ld.symm (hnp _ rfl)
          | sort cell hℓ => exact .sort cell hℓ
          | const cell ha hls => exact .const cell ha hls
          | litNat cell hl hne => exact .litNat cell hl hne
          | litStr cell hb hs => exact .litStr cell hb hs
      · intro hfn pt pv pb shift cut k T V B hargs hsh hcut hT hV hB
        subst hfn hargs
        match Obs.«KernelSubst::expr_lift_let».obs ev with
        | .run _ _ _ _ cs21 _ cs57 _ cs93 _ hr hh e1 e2 op e3 hc =>
          subst hr hh hc
          rw [Decl.evalBinOp_add_one cut op] at e3
          have bd1 : Bounded cs21 := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          have bd2 : Bounded cs57 := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          have bd3 : Bounded cs93 := RomBound.bounded_mono bd (fun _ hx => by simp [hx])
          have r1 := (ih _ _ _ _ _ _ (by simp) e1 bd1).1 rfl pt shift cut k T rfl hsh (by omega) hT
          have r2 := (ih _ _ _ _ _ _ (by simp; omega) e2 bd2).1 rfl pv shift cut k V rfl hsh (by omega)
            (hV.mono e1.heap_extends)
          have r3 := (ih _ _ _ _ _ _ (by simp; omega) e3 bd3).1 rfl pb shift (cut + 1) (k + 1) B rfl
            hsh hcut (hB.mono (e1.heap_extends.trans e2.heap_extends))
          rw [show k + 1 + shift = k + shift + 1 by omega] at r3
          have hcomm := liftLooseBVars_instantiate1Lift V shift cut B 0
          simp only [Nat.add_zero] at hcomm
          change Decl.TmExact κ 0 Γ _ (k + shift) ((B.instantiate1Lift V 0).liftLooseBVars shift cut) _
          rw [hcomm]
          exact tmExact_store_letE ((r1.mono e2.heap_extends).mono e3.heap_extends)
            (r2.mono e3.heap_extends) r3)

/-- `KernelSubst::expr_lift` on a `TmExact` expression at `d = 0` computes `Expr.liftLooseBVars`. -/
theorem expr_lift_tmExact {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {pe r : SV} {h h' : Heap F} {cs : List (Call F)} {shift cut k : Nat} {E : KExpr}
    (bd : Bounded cs)
    (hsh : shift < 4611686018427387904)
    (hcut : cut < 4294967296)
    (hE : Decl.TmExact κ 0 Γ h k E pe)
    (ev : ObsFn Obs.W "KernelSubst::expr_lift" [pe, .field (shift : F), .field (cut : F)] h r h' cs) :
    Decl.TmExact κ 0 Γ h' (k + shift) (E.liftLooseBVars shift cut) r :=
  (expr_lift_tmExact_aux _ _ _ _ _ _ ev bd).1 rfl pe shift cut k E rfl hsh hcut hE

/-- `KernelCheck::rule_lam_doms` on `TmExact` expressions `L` and `P` strips `n` leading lambdas
from `L` and `n` leading Pis from `P`, certifying literal domain equality (`lbs.map Prod.fst =
pbs.map Prod.fst`), elimination-level binder datum (`b.2.pw = Level.zeronessOf ℓ_elim`), and
`TmExact` on the returned remaining lambda body. -/
theorem rule_lam_doms_exact_spec {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} :
    ∀ (n : Nat) {k : Nat} {L P : KExpr} {ℓ_elim : KLevel} {pl pp pelim r : SV}
      {h h' : Heap F} {cs : List (Call F)},
      n < 549755813888 →
      Decl.TmExact κ d Γ h k L pl →
      Decl.TmExact κ d Γ h k P pp →
      RepKLevel h ℓ_elim pelim →
      ObsFn Obs.W "KernelCheck::rule_lam_doms" [pl, pp, .field (n : F), pelim] h r h' cs →
      Heap.Extends h h' ∧
      ∃ lbs lbody pbs pbody,
        L.stripLams n = some (lbs, lbody) ∧
        P.stripPis n = some (pbs, pbody) ∧
        lbs.length = n ∧
        pbs.length = n ∧
        lbs.map Prod.fst = pbs.map Prod.fst ∧
        (∀ b ∈ lbs, b.2.pw = Level.zeronessOf ℓ_elim) ∧
        Decl.TmExact κ d Γ h' (k + n) lbody r
  | 0, k, L, P, _, pl, pp, pelim, r, h, h', cs, _, hL, _, _, ev => by
    match Obs.«KernelCheck::rule_lam_doms».obs ev with
    | .n0 _ hr hh _ =>
      subst hr hh
      exact ⟨Heap.Extends.refl _, [], L, [], P, rfl, rfl, rfl, rfl, rfl,
        (fun _ h => nomatch h), by simpa using hL⟩
    | .other _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne .. =>
      exact absurd rfl hne
  | m + 1, k, L, P, ℓ_elim, pl, pp, pelim, r, h, h', cs, hlt, hL, hP, hℓ, ev => by
    match Obs.«KernelCheck::rule_lam_doms».obs ev with
    | .n0 hv .. =>
      exact absurd hv (Decl.succ_field_ne_zero hlt)
    | .other xdl xbl xll v68 m71 cs79 xdp xbp w124 v151 m154 cs162 cs191 v196
        _ ldL evPw hv68 ldP evEq hv151 opSub evRec _ =>
      subst hv68 hv151
      obtain ⟨Tl, Bl, ℓl, rfl, hTl, hBl, hℓl⟩ := hL.lam_of_load ldL
      have hpw : Level.zeronessOf ℓl = Level.zeronessOf ℓ_elim :=
        Decl.pw_eq_one hℓl hℓ evPw
      have ext1 : Heap.Extends h m71 := evPw.heap_extends
      obtain ⟨Tp, Bp, ℓp, rfl, hTp, hBp, _⟩ := (hP.mono ext1).forallE_of_load ldP
      have hdomEq : Tl = Tp := Decl.kexpr_struct_eq_one (hTl.mono ext1) hTp evEq
      have ext2 : Heap.Extends m71 m154 := evEq.heap_extends
      rw [Decl.evalBinOp_sub_succ m opSub] at evRec
      obtain ⟨extRec, lbs, lbody, pbs, pbody, hstL, hstP, hlenL, hlenP, hdoms, hpws, hbody⟩ :=
        rule_lam_doms_exact_spec m (by omega)
          (hBl.mono (ext1.trans ext2)) (hBp.mono ext2) (hℓ.mono (ext1.trans ext2)) evRec
      refine ⟨ext1.trans (ext2.trans extRec),
        (Tl, Core.bmeta ℓl) :: lbs, lbody, (Tp, Core.bmeta ℓp) :: pbs, pbody,
        by simp [Expr.stripLams, hstL], by simp [Expr.stripPis, hstP],
        by simp [hlenL], by simp [hlenP], by simp [hdomEq, hdoms], ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hmem
        · exact hpw
        · exact hpws b hmem
      · rw [show k + (m + 1) = k + 1 + m by omega]
        exact hbody

/-- Representation of a stored `KRecRule::Mk(cidx, nf, rhs)` with `TmExact` on its `rhs`. -/
def StoredRecRuleRep (κ : _root_.Address → KKey) (Γ : Nat → KExpr) (h : Heap F)
    (r : Nat × Nat × KExpr) (v : SV) : Prop :=
  ∃ rhsV,
    v = .construct "KernelTypes::KRecRule" "Mk" [.field (r.1 : F), .field (r.2.1 : F), rhsV] ∧
    Decl.TmExact κ 0 Γ h 0 r.2.2 rhsV

theorem StoredRecRuleRep.mono {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {h h' : Heap F} {r : Nat × Nat × KExpr} {v : SV}
    (ext : Heap.Extends h h') (hr : StoredRecRuleRep κ Γ h r v) :
    StoredRecRuleRep κ Γ h' r v := by
  obtain ⟨rhsV, hv, htm⟩ := hr
  exact ⟨rhsV, hv, htm.mono ext⟩

/-- Per-rule structural certificate extracted from `KernelCheck::compare_rules` for a stored rule
`(cidx, nf, dRhs)` against the recursor type `dTy` and canonical body `cBody`. -/
def CompareRuleCert (np nmot nmin moff pos nc : Nat) (ℓ_elim : KLevel)
    (dTy : KExpr) (rule : Nat × Nat × KExpr) (cBody : KExpr) : Prop :=
  let (cidx, nf, dRhs) := rule
  let rP := np + nmot + nmin
  let minor := moff + pos
  cidx = pos ∧
  cidx < nc ∧
  ∃ preLbs afterPre prePbs tyAfterPre mbs mdom mcod mbm fLbs fPbs fPbody,
    dRhs.stripLams rP = some (preLbs, afterPre) ∧
    dTy.stripPis rP = some (prePbs, tyAfterPre) ∧
    preLbs.map Prod.fst = prePbs.map Prod.fst ∧
    (∀ b ∈ preLbs, b.2.pw = Level.zeronessOf ℓ_elim) ∧
    dTy.stripPis (np + nmot + minor) = some (mbs, .forallE mdom mcod mbm) ∧
    afterPre.stripLams nf = some (fLbs, cBody) ∧
    (mdom.liftLooseBVars (nmin - minor) 0).stripPis nf = some (fPbs, fPbody) ∧
    fLbs.map Prod.fst = fPbs.map Prod.fst ∧
    (∀ b ∈ fLbs, b.2.pw = Level.zeronessOf ℓ_elim)

/-- `KernelCheck::compare_rules` on a `RepList` of stored `KRecRule`s and a `RepList` of canonical
rule bodies certifies `CompareRuleCert` for every rule in lockstep. -/
theorem compare_rules_exact_spec {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {np nmot nmin nc moff : Nat} {block idx elim ty : SV}
    {ℓ_elim : KLevel} {dTy : KExpr}
    (hbound : np + nmot + nmin < 549755813888)
    (hnc : nc < 4294967296) :
    ∀ (rules : List (Nat × Nat × KExpr)) (cbodies : List KExpr) (pos : Nat)
      {stored canonical r : SV} {h h' : Heap F} {cs : List (Call F)},
      Bounded cs →
      pos + rules.length < 4294967296 →
      (∀ rl ∈ rules, rl.1 < 4294967296 ∧ rl.2.1 < 549755813888) →
      (∀ j < rules.length, moff + pos + j ≤ nmin) →
      RepList Obs.Names.«Lists::Node<KernelTypes::KRecRule>» (StoredRecRuleRep κ Γ) h rules stored →
      RepList kexprListEnum (fun h' c v => ∃ k, Decl.TmExact κ 0 Γ h' k c v)
        h cbodies canonical →
      RepKLevel h ℓ_elim elim →
      Decl.TmExact κ 0 Γ h 0 dTy ty →
      ObsFn Obs.W "KernelCheck::compare_rules"
        [stored, canonical, .field (np : F), .field (nmot : F), .field (nmin : F),
          block, idx, .field (nc : F), .field (pos : F), elim, ty, .field (moff : F)]
        h r h' cs →
      rules.length = cbodies.length ∧
      ∀ (j : Nat) (rl : Nat × Nat × KExpr) (cBody : KExpr),
        rules[j]? = some rl → cbodies[j]? = some cBody →
        CompareRuleCert np nmot nmin moff (pos + j) nc ℓ_elim dTy rl cBody
  | [], cbodies, pos, stored, canonical, r, h, h', cs, _, _, _, _, hrepR, hrepC, _, _, ev => by
    match Obs.«KernelCheck::compare_rules».obs ev with
    | .Nil ldS ldC .. =>
      cases cbodies with
      | nil => exact ⟨rfl, fun _ _ _ h1 => by simp at h1⟩
      | cons _ _ => exact absurd (Lib.rep_nil_of_load hrepC ldC) (by simp)
    | .Cons_Nil (ld12 := ldS) .. | .Cons_Cons (ld12 := ldS) .. =>
      obtain ⟨_, _, hnil, _⟩ := Lib.rep_cons_of_load hrepR ldS
      cases hnil
  | rl :: restR, cbodies, pos, stored, canonical, r, h, h', cs, bd, hposLt, hrlBnd, hmoffLe,
      hrepR, hrepC, hℓ, hTy, ev => by
    match Obs.«KernelCheck::compare_rules».obs ev with
    | .Nil ldS .. => cases Lib.rep_nil_of_load hrepR ldS
    | .Cons_Nil (heq_ztrdtals := h01) .. =>
      exact absurd (Value.field.inj h01) (by decide)
    | .Cons_Cons x_rest x_cidx x_nf x_rhs v112 m115 cs123 m150 p157 cs163
        w214 w215 w216 w217 w218 w219 x_c_nf w220 x_cbody x_crest v332 x340 v359 v377
        m378 cs388 m424 p431 cs437 v441 x455 x_mdom w477 w478 v494 m495 cs505
        v509 v540 m541 cs551 v597 m600 cs608 cs637 v648
        ldS hcidxPos evLt hv112 evCprj ldCprj hnfEq ldCan op1 op2 opMin evPre
        op3 op4 evPeel ldMdom opSub evLift evFld evEq hv597 opInc evTail hcalls =>
      subst hv112 hv597
      obtain ⟨headV, tailV, hconsS, hheadR, htailR⟩ := Lib.rep_cons_of_load hrepR ldS
      injection hconsS with hheadEq htailEq
      subst hheadEq htailEq
      obtain ⟨rhsV, hrlShape, hRhsTm⟩ := hheadR
      injection hrlShape with _ _ hrlArgs
      simp only [List.cons.injEq, and_true] at hrlArgs
      obtain ⟨rfl, rfl, rfl⟩ := hrlArgs
      have ext150 : Heap.Extends h m150 := evLt.heap_extends.trans evCprj.heap_extends
      have hrepC150 := repList_heapMono₂ kexprListEnum
        (fun {_ _} _ _ ext ⟨k, htm⟩ => ⟨k, htm.mono ext⟩) ext150 hrepC
      cases cbodies with
      | nil =>
        obtain ⟨_, _, hnil, _⟩ := Lib.rep_cons_of_load hrepC150 ldCan
        cases hnil
      | cons cBody restC =>
        obtain ⟨cbV, crestV, hconsC, ⟨kC, hCBodyTm⟩, htailC⟩ :=
          Lib.rep_cons_of_load hrepC150 ldCan
        injection hconsC with hcbEq hcrEq
        subst hcbEq hcrEq
        have hrl0Bnd := hrlBnd rl List.mem_cons_self
        have hcidxEq : rl.1 = pos :=
          Decl.nat_eq_of_field_eq_bounded (by omega) (by omega) hcidxPos
        have hcidxLtNc : rl.1 < nc := (ltf_one (by omega) (by omega) evLt).2.1
        have hmoff0 : moff + pos ≤ nmin := by simpa using hmoffLe 0 (by simp)
        -- Evaluate arithmetic ops
        have hop1 := Decl.evalBinOp_add_nat np nmot op1
        rw [hop1] at op2
        have hop2 := Decl.evalBinOp_add_nat (np + nmot) nmin op2
        rw [hop2] at evPre
        have hopMin := Decl.evalBinOp_add_nat moff pos opMin
        have hop3 := Decl.evalBinOp_add_nat np nmot op3
        rw [hop3, hopMin] at op4
        have hop4 := Decl.evalBinOp_add_nat (np + nmot) (moff + pos) op4
        rw [hop4] at evPeel
        rw [hopMin] at opSub
        have hopSub := Decl.evalBinOp_sub_nat hmoff0 opSub
        rw [hopSub] at evLift
        -- 1. `rule_lam_doms` on prefix (`rP = np + nmot + nmin`)
        obtain ⟨extPre, preLbs, afterPre, prePbs, tyAfterPre, hstPreL, hstPreP, _, _, hpreDoms,
          hprePws, hAfterPreTm⟩ :=
          rule_lam_doms_exact_spec (np + nmot + nmin) hbound (hRhsTm.mono ext150)
            (hTy.mono ext150) (hℓ.mono ext150) evPre
        -- 2. `peel_n_foralls` at `np + nmot + (moff + pos)`
        obtain ⟨hEqPeel, mbs, mbody, hstM, _, hMbodyTm⟩ :=
          Decl.peel_n_foralls_exact_spec (np + nmot + (moff + pos)) (by omega)
            (hTy.mono (ext150.trans extPre)) evPeel
        subst hEqPeel
        rw [Nat.zero_add] at hMbodyTm
        obtain ⟨mdom, mcod, ℓm, rfl, hMdomTm, _, _⟩ := hMbodyTm.forallE_of_load ldMdom
        -- 3. `expr_lift` on `mdom` by `nmin - (moff + pos)` at cutoff `0`
        have bdLift : Bounded cs505 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
        have hLiftTm := expr_lift_tmExact (shift := nmin - (moff + pos)) (cut := 0)
          bdLift (by omega) (by decide) hMdomTm (by simpa using evLift)
        have hLiftDepth : np + nmot + (moff + pos) + (nmin - (moff + pos)) = np + nmot + nmin := by omega
        rw [hLiftDepth] at hLiftTm
        -- 4. `rule_lam_doms` on fields (`nf = rl.2.1`)
        have extLift : Heap.Extends m424 m495 := evLift.heap_extends
        obtain ⟨extFld, fLbs, storedBody, fPbs, fPbody, hstFL, hstFP, _, _, hfDoms, hfPws, hStoredBodyTm⟩ :=
          rule_lam_doms_exact_spec rl.2.1 hrl0Bnd.2 (by simpa using hAfterPreTm.mono extLift)
            hLiftTm (hℓ.mono (ext150.trans (extPre.trans extLift))) evFld
        -- 5. `kexpr_struct_eq` on `storedBody` and `cBody` at their max depth
        have ext541 : Heap.Extends m150 m541 := extPre.trans (extLift.trans extFld)
        have hBodyEq : storedBody = cBody :=
          Decl.kexpr_struct_eq_one
            (tmExact_depth_le (Nat.le_max_left _ kC) hStoredBodyTm)
            (tmExact_depth_le (Nat.le_max_right (np + nmot + nmin + rl.2.1) kC)
              (hCBodyTm.mono ext541))
            evEq
        subst hBodyEq
        -- 6. Recurse on tail
        have ext600 : Heap.Extends h m600 :=
          ext150.trans (ext541.trans evEq.heap_extends)
        have ext150_600 : Heap.Extends m150 m600 := ext541.trans evEq.heap_extends
        rw [Decl.evalBinOp_add_one pos opInc] at evTail
        have bdTail : Bounded cs637 := RomBound.bounded_mono bd (fun _ hx => by rw [hcalls]; simp [hx])
        obtain ⟨hlenTail, htailCert⟩ :=
          compare_rules_exact_spec hbound hnc restR restC (pos + 1) bdTail (by simp at hposLt; omega)
            (fun x hx => hrlBnd x (List.mem_cons_of_mem _ hx))
            (fun j hj => by
              have h0 := hmoffLe (j + 1) (by simp; omega)
              omega)
            (repList_heapMono₂ _ (fun {_ _} _ _ ext hr => hr.mono ext) ext600 htailR)
            (repList_heapMono₂ kexprListEnum (fun {_ _} _ _ ext ⟨k, htm⟩ => ⟨k, htm.mono ext⟩)
              ext150_600 htailC)
            (hℓ.mono ext600) (hTy.mono ext600) evTail
        refine ⟨by simp [hlenTail], fun j rl' cBody' hrl' hcb' => ?_⟩
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hrl' hcb'
          subst rl'; subst cBody'
          simpa only [Nat.add_zero] using
            show CompareRuleCert np nmot nmin moff pos nc ℓ_elim dTy rl storedBody from
              ⟨hcidxEq, hcidxLtNc, preLbs, afterPre, prePbs, tyAfterPre, mbs, mdom, mcod,
                Core.bmeta ℓm, fLbs, fPbs, fPbody, hstPreL, hstPreP, hpreDoms, hprePws, hstM,
                hstFL, hstFP, hfDoms, hfPws⟩
        | succ j =>
          have hrec := htailCert j rl' cBody' (by simpa using hrl') (by simpa using hcb')
          rwa [show pos + (j + 1) = pos + 1 + j by omega]

/-- Per-element output specification of `KernelCheck::populate_rules`: when every constructor
lookup returns `Ctor`, `populate_rules` produces a `RepList` of length `rem` (where `cidx + rem = nc`)
whose `j`-th element was produced by `KernelCheck::build_rule_rhs` at `minor_index = moff + cidx + j`. -/
theorem populate_rules_spec {rc block idx np nm nn occUs lvls flat family own isAux specParams elim : SV}
    {nc moff : Nat} (hnc : nc < 72057594037927936) :
    ∀ (rem cidx : Nat), cidx + rem = nc →
      ∀ {bodies : SV} {h h' : Heap F} {cs : List (Call F)},
        (∀ cidx' p m csC v, cidx ≤ cidx' → cidx' < nc →
          ObsFn Obs.W "Ingress::get_ci_cprj" [block, idx, .field (cidx' : F)] m p h' csC →
          loadValue h' p = .ok v → True) →
        ObsFn Obs.W "KernelCheck::populate_rules"
          [rc, .field (nc : F), .field (moff : F), block, idx, np, nm, nn, occUs, lvls, flat,
            family, own, isAux, specParams, .field (cidx : F), elim]
          h bodies h' cs →
        (∃ bvs : List SV,
          RepList kexprListEnum (fun _ x y => x = y) h' bvs bodies ∧
          bvs.length ≤ rem ∧
          ∀ (j : Nat) (bv : SV), bvs[j]? = some bv →
            ∃ ctorTy cnp m1 m2 csR,
              Heap.Extends h m1 ∧
              Heap.Extends m2 h' ∧
              ObsFn Obs.W "KernelCheck::build_rule_rhs"
                [rc, ctorTy, .field ((moff + (cidx + j) : Nat) : F), np, nm, nn, cnp, occUs,
                  lvls, flat, family, own, isAux, specParams, elim]
                m1 bv m2 csR)
  | 0, cidx, hsum, bodies, h, h', cs, _, ev => by
    match Obs.«KernelCheck::populate_rules».obs ev with
    | .n0 _ hr hh _ =>
      subst hr hh
      exact ⟨[], .nil (by simp), Nat.le_refl _, fun _ _ hget => by simp at hget⟩
    | .other_Ctor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ op hne ..
    | .other_other _ _ _ _ _ op hne .. =>
      have hzero : evalBinOp .sub (.field (nc : F) : SV) (.field (cidx : F)) = .ok (.field 0) := by
        have : cidx = nc := by omega
        subst this; simp [evalBinOp]
      exact absurd (Except.ok.inj (op.symm.trans hzero)) hne
  | rem + 1, cidx, hsum, bodies, h, h', cs, _, ev => by
    match Obs.«KernelCheck::populate_rules».obs ev with
    | .n0 op .. =>
      have := binop_sub_eq_zero_nat (by omega) (by omega) op
      omega
    | .other_other _ _ _ _ _ _ _ evCprj _ _ hr hh _ =>
      subst hr hh
      exact ⟨[], .nil (by simp), Nat.zero_le _, fun _ _ hget => by simp at hget⟩
    | .other_Ctor _ m38 p45 cs51 w94 x_ctor_ty w95 w96 w97 x_np w98 w99 v140 v158 m159 cs169
        v301 m310 cs318 v336 _ _ evCprj _ opMin evRhs hr hh opInc evTail _ =>
      subst hr hh
      rw [Decl.evalBinOp_add_nat moff cidx opMin] at evRhs
      rw [Decl.evalBinOp_add_one cidx opInc] at evTail
      obtain ⟨bvs, hrepTail, hlenTail, htail⟩ :=
        populate_rules_spec hnc rem (cidx + 1) (by omega) (fun _ _ _ _ _ _ _ _ _ => trivial) evTail
      have hsnoc : Heap.Extends m310
          (m310 ++ [.construct Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» "Cons" [v158, v301]]) :=
        Heap.Extends.snoc _ _
      refine ⟨v158 :: bvs,
        .cons (by simp) rfl
          (repList_heapMono₂ kexprListEnum (fun {_ _} _ _ _ hEq => hEq) hsnoc hrepTail),
        by simp; omega, fun j bv hj => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst bv
        exact ⟨x_ctor_ty, x_np, m38, m159, cs169, evCprj.heap_extends,
          evTail.heap_extends.trans hsnoc, by simpa only [Nat.add_zero] using evRhs⟩
      | succ j =>
        obtain ⟨ctorTy, cnp, m1, m2, csR, ext1, ext2, evR⟩ := htail j bv (by simpa using hj)
        refine ⟨ctorTy, cnp, m1, m2, csR,
          (evCprj.heap_extends.trans evRhs.heap_extends).trans ext1, ext2.trans hsnoc, ?_⟩
        rwa [show cidx + (j + 1) = cidx + 1 + j by omega]

/-- Enhanced call-tracked canonical generator extraction from `KernelCheck::canonical_rules_at_pos`,
preserving `build_rec_type`, the `kexpr_struct_eq` / `wrap_rel` check on `canonical_ty` vs `ty`,
`build_all_minors`, `ctors_before_pos`, `populate_rules`, and `compare_rules`. -/
def ScopedCanonicalGenFacts (calls : List (Call F))
    (rc flat slot nc block idx np nm nn lvls family own rules ty pty pnl pni elim off : SV)
    (h h' : Heap F) : Prop :=
  ∃ h₀ h₁ h₂ h₃ canonTy minors bodies moff,
    Heap.Extends h h₀ ∧
    (∃ csB, (∀ cl ∈ csB, cl ∈ calls) ∧
      ObsFn Obs.W "KernelCheck::build_rec_type"
        [rc, pty, pnl, np, pni, elim, off, flat, own, slot] h₀ canonTy h₁ csB) ∧
    ((∃ mEq csEq, (∀ cl ∈ csEq, cl ∈ calls) ∧
        ObsFn Obs.W "KernelCheck::kexpr_struct_eq" [canonTy, ty] h₁ (.field 1) mEq csEq ∧
        Heap.Extends mEq h₂) ∨
     (∃ mW1 mW2 csW, Heap.Extends h₁ mW1 ∧ (∀ cl ∈ csW, cl ∈ calls) ∧
        ObsFn Obs.W "KernelCheck::wrap_rel" [rc, .field 1, canonTy, ty] mW1 (.field 1) mW2 csW ∧
        Heap.Extends mW2 h₂)) ∧
    (∃ motLen mB mM csM,
      Heap.Extends h₂ mB ∧
      (∀ cl ∈ csM, cl ∈ calls) ∧
      ObsFn Obs.W "KernelCheck::build_all_minors" [rc, flat, own, np, motLen, np, elim] mB minors mM csM ∧
      Heap.Extends mM h₃) ∧
    (∃ occUs isAux specParams mP csP,
      (∀ cl ∈ csP, cl ∈ calls) ∧
      ObsFn Obs.W "KernelCheck::populate_rules"
        [rc, nc, moff, block, idx, np, nm, nn, occUs, lvls, flat, family, own, isAux, specParams,
          .field 0, elim]
        h₃ bodies mP csP ∧
      ∃ r csC,
        (∀ cl ∈ csC, cl ∈ calls) ∧
        ObsFn Obs.W "KernelCheck::compare_rules"
          [rules, bodies, np, nm, nn, block, idx, nc, .field 0, elim, ty, moff] mP r h' csC)

theorem ScopedCanonicalGenFacts.toScopedCanonicalRulesFacts {calls : List (Call F)}
    {rc flat slot nc block idx np nm nn lvls family own rules ty pty pnl pni elim off : SV}
    {h h' : Heap F}
    (hs : ScopedCanonicalGenFacts calls rc flat slot nc block idx np nm nn lvls family own rules
      ty pty pnl pni elim off h h') :
    ScopedCanonicalRulesFacts calls rc flat nc block idx np nm nn lvls family own rules ty elim h h' := by
  obtain ⟨h₀, h₁, h₂, h₃, canonTy, minors, bodies, moff, ext0, ⟨_, _, evB⟩, htyBranch,
    ⟨motLen, mB, mM, csM, ext2B, hsubM, evM, extM3⟩,
    ⟨occUs, isAux, specParams, mP, csP, hsubP, evP, rC, csC, hsubC, evC⟩⟩ := hs
  have ext12 : Heap.Extends h₁ h₂ := by
    rcases htyBranch with ⟨mEq, _, _, evEq, extEq⟩ | ⟨mW1, mW2, _, ext1W, _, evW, extW⟩
    · exact evEq.heap_extends.trans extEq
    · exact ext1W.trans (evW.heap_extends.trans extW)
  exact ⟨mB, h₃, mP, minors, bodies,
    ext0.trans (evB.heap_extends.trans (ext12.trans ext2B)),
    ⟨motLen, mM, csM, hsubM, evM, extM3⟩,
    ⟨moff, occUs, isAux, specParams, csP, hsubP, evP⟩,
    ⟨moff, rC, csC, hsubC, evC⟩, evC.heap_extends⟩

theorem extract_scoped_canonical_gen_facts {calls : List (Call F)}
    {rc flat slot nc block idx np nm nn lvls family own rules ty pty pnl pni elim off form out : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (seen : ObsFn Obs.W "KernelCheck::canonical_rules_at_pos"
      [rc, flat, slot, nc, block, idx, np, nm, nn, lvls, family, own, rules, ty, pty, pnl, pni,
        elim, off, form] h out h' cs) :
    ScopedCanonicalGenFacts calls rc flat slot nc block idx np nm nn lvls family own rules
      ty pty pnl pni elim off h h' := by
  match Obs.«KernelCheck::canonical_rules_at_pos».obs seen with
  | .run (v59 := canonTyV) (m60 := typed) (m_uszksxrg := formed) (ev15 := select) (ev72 := build)
      (sg_xtajopni := branch) (ev236 := length) (ev271 := minors) (ev258 := count)
      (ev397 := offset) (ev434 := populate) (ev_fswvniux := compare) (he_uupfqxod := stop)
      (hc671 := hcalls) .. =>
    subst stop
    have htyBranch :
        (∃ mEq csEq, (∀ cl ∈ csEq, cl ∈ calls) ∧
          ObsFn Obs.W "KernelCheck::kexpr_struct_eq" [canonTyV, ty] typed (.field 1) mEq csEq ∧
          Heap.Extends mEq formed) ∨
        (∃ mW1 mW2 csW, Heap.Extends typed mW1 ∧ (∀ cl ∈ csW, cl ∈ calls) ∧
          ObsFn Obs.W "KernelCheck::wrap_rel" [rc, .field 1, canonTyV, ty] mW1 (.field 1) mW2 csW ∧
          Heap.Extends mW2 formed) := by
      cases branch with
      | n1_n1 _ _ evk _ _ hh hcb =>
        left
        exact ⟨_, _, fun cl hcl => hsub cl (by rw [hcalls, hcb]; simp [hcl]), evk,
          hh ▸ Heap.Extends.refl _⟩
      | n1_other_n1 _ _ _ _ evk _ evw _ hh hcb =>
        left
        exact ⟨_, _, fun cl hcl => hsub cl (by rw [hcalls, hcb]; simp [hcl]), evk,
          by rw [hh]; exact evw.heap_extends⟩
      | n1_other_other _ _ _ _ _ evk _ evw _ _ _ hh hcb =>
        left
        exact ⟨_, _, fun cl hcl => hsub cl (by rw [hcalls, hcb]; simp [hcl]), evk,
          by rw [hh]; exact evw.heap_extends⟩
      | other _ _ _ _ _ _ _ _ _ _ _ _ _ evk _ evrg _ evw heqw _ eviz _ _ hh hcb =>
        right
        rw [heqw] at evw
        exact ⟨_, _, _, evk.heap_extends.trans evrg.heap_extends,
          fun cl hcl => hsub cl (by rw [hcalls, hcb]; simp [hcl]), evw,
          by rw [hh]; exact eviz.heap_extends⟩
    exact ⟨_, _, _, _, _, _, _, _, select.heap_extends,
      ⟨_, fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), build⟩,
      htyBranch,
      ⟨_, _, _, _, length.heap_extends, fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]),
        minors, count.heap_extends.trans offset.heap_extends⟩,
      ⟨_, _, _, _, _, fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), populate,
        _, _, fun cl hcl => hsub cl (by rw [hcalls]; simp [hcl]), compare⟩⟩

/-! ## Section 4: Circuit-to-generator `Expr.resetMeta` equality and Stage 4 assembly -/

/-- When `KernelCheck::canonical_rules_at_pos` takes the `kexpr_struct_eq(canonTy, ty) = 1` branch,
the canonical reconstructed recursor type `canonTy` and the stored recursor type `dTy` are
syntactically equal on `TmExact`; hence any `ClassGen` recursor type `gTy` agreeing with `canonTy`
up to `Expr.resetMeta` agrees with `dTy` up to `Expr.resetMeta`. -/
theorem recTy_eq_of_canonical_struct_eq {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {canonTyV tyV : SV} {h mEq : Heap F} {csEq : List (Call F)}
    {canonTy dTy gTy : KExpr}
    (hCan : Decl.TmExact κ 0 Γ h 0 canonTy canonTyV)
    (hD : Decl.TmExact κ 0 Γ h 0 dTy tyV)
    (evEq : ObsFn Obs.W "KernelCheck::kexpr_struct_eq" [canonTyV, tyV] h (.field 1) mEq csEq)
    (hGen : gTy.resetMeta = canonTy.resetMeta) :
    canonTy = dTy ∧ gTy.resetMeta = dTy.resetMeta := by
  have heq : canonTy = dTy := Decl.kexpr_struct_eq_one hCan hD evEq
  exact ⟨heq, heq ▸ hGen⟩

/-- **Circuit-to-generator rule equality up to `Expr.resetMeta`**:
From `CompareRuleCert` (extracted from `KernelCheck::compare_rules`) for a stored rule
`(cidx, nf, dRhs)` against `dTy` and canonical body `cBody`, together with:
1. `gTy.resetMeta = dTy.resetMeta` (type equality up to `resetMeta`),
2. `gRhs` stripping `rP = np + nmot + nmin` prefix lambdas whose domains match `gTy`'s first `rP`
   Pi domains up to `resetMeta`,
3. `gRhs` stripping `nf` further field lambdas whose domains match `gMdom.liftLooseBVars (nmin - (moff + pos)) 0`'s
   first `nf` Pi domains up to `resetMeta` (where `gMdom` is `gTy`'s `(np + nmot + moff + pos)`-th Pi domain),
4. `gBody.resetMeta = cBody.resetMeta` (rule body equality up to `resetMeta`),
proves unconditionally that `gRhs.resetMeta = dRhs.resetMeta`! -/
theorem recRule_resetMeta_of_compare_rules
    {np nmot nmin moff pos nc nf cidx : Nat} {ℓ_elim : KLevel}
    {gTy dTy gRhs dRhs cBody : KExpr}
    (hcert : CompareRuleCert np nmot nmin moff pos nc ℓ_elim dTy (cidx, nf, dRhs) cBody)
    (htyRm : gTy.resetMeta = dTy.resetMeta)
    (hgPre : ∃ gPreLbs gAfterPre gPrePbs gTyAfterPre,
      gRhs.stripLams (np + nmot + nmin) = some (gPreLbs, gAfterPre) ∧
      gTy.stripPis (np + nmot + nmin) = some (gPrePbs, gTyAfterPre) ∧
      gPreLbs.map (fun b => b.1.resetMeta) = gPrePbs.map (fun b => b.1.resetMeta) ∧
      ∃ gMbs gMdom gMcod gMbm gFLbs gFPbs gFPbody gBody,
        gTy.stripPis (np + nmot + (moff + pos)) = some (gMbs, .forallE gMdom gMcod gMbm) ∧
        gAfterPre.stripLams nf = some (gFLbs, gBody) ∧
        (gMdom.liftLooseBVars (nmin - (moff + pos)) 0).stripPis nf = some (gFPbs, gFPbody) ∧
        gFLbs.map (fun b => b.1.resetMeta) = gFPbs.map (fun b => b.1.resetMeta) ∧
        gBody.resetMeta = cBody.resetMeta) :
    gRhs.resetMeta = dRhs.resetMeta := by
  obtain ⟨_, _, preLbs, afterPre, prePbs, tyAfterPre, mbs, mdom, mcod, mbm, fLbs, fPbs, fPbody,
    hstPreL, hstPreP, hpreDoms, _, hstM, hstFL, hstFP, hfDoms, _⟩ := hcert
  obtain ⟨gPreLbs, gAfterPre, gPrePbs, gTyAfterPre, hgStPreL, hgStPreP, hgPreDoms,
    gMbs, gMdom, gMcod, gMbm, gFLbs, gFPbs, gFPbody, gBody,
    hgStM, hgStFL, hgStFP, hgFDoms, hgBodyRm⟩ := hgPre
  -- 1. Prefix Pi domains of `gTy` and `dTy` agree up to `resetMeta`
  have hprePbsRm : gPrePbs.map (fun b => b.1.resetMeta) = prePbs.map (fun b => b.1.resetMeta) :=
    (stripPis_resetMeta_eq (np + nmot + nmin) htyRm hgStPreP hstPreP).1
  have hpreLbsRm : gPreLbs.map (fun b => b.1.resetMeta) = preLbs.map (fun b => b.1.resetMeta) := by
    rw [hgPreDoms, hprePbsRm]
    have hcongr : preLbs.map (fun b => b.1.resetMeta) = prePbs.map (fun b => b.1.resetMeta) := by
      have h1 := congrArg (List.map Expr.resetMeta) hpreDoms
      simpa only [List.map_map, Function.comp_def] using h1
    exact hcongr.symm
  -- 2. Minor premise domains `gMdom` and `mdom` agree up to `resetMeta`
  have hminorRm : gMdom.resetMeta = mdom.resetMeta := by
    have hbod := (stripPis_resetMeta_eq (np + nmot + (moff + pos)) htyRm hgStM hstM).2
    simp only [Expr.resetMeta, Expr.forallE.injEq] at hbod
    exact hbod.1
  have hliftRm : (gMdom.liftLooseBVars (nmin - (moff + pos)) 0).resetMeta =
      (mdom.liftLooseBVars (nmin - (moff + pos)) 0).resetMeta := by
    rw [liftLooseBVars_resetMeta, liftLooseBVars_resetMeta, hminorRm]
  -- 3. Field Pi domains and lambda domains agree up to `resetMeta`
  have hfPbsRm : gFPbs.map (fun b => b.1.resetMeta) = fPbs.map (fun b => b.1.resetMeta) :=
    (stripPis_resetMeta_eq nf hliftRm hgStFP hstFP).1
  have hfLbsRm : gFLbs.map (fun b => b.1.resetMeta) = fLbs.map (fun b => b.1.resetMeta) := by
    rw [hgFDoms, hfPbsRm]
    have hcongr : fLbs.map (fun b => b.1.resetMeta) = fPbs.map (fun b => b.1.resetMeta) := by
      have h1 := congrArg (List.map Expr.resetMeta) hfDoms
      simpa only [List.map_map, Function.comp_def] using h1
    exact hcongr.symm
  -- 4. Combine prefix + field lambdas via `stripLams_add` and conclude via `stripLams_resetMeta_eq`
  have hgTot : gRhs.stripLams (np + nmot + nmin + nf) = some (gPreLbs ++ gFLbs, gBody) :=
    stripLams_add (np + nmot + nmin) nf hgStPreL hgStFL
  have hdTot : dRhs.stripLams (np + nmot + nmin + nf) = some (preLbs ++ fLbs, cBody) :=
    stripLams_add (np + nmot + nmin) nf hstPreL hstFL
  exact stripLams_resetMeta_eq (np + nmot + nmin + nf) hgTot hdTot
    (by simp [hpreLbsRm, hfLbsRm]) hgBodyRm

/-- Specialization of `recRule_resetMeta_of_compare_rules` to `IxCK`'s `ClassGen`
(`classGenRecTy g c = some gTy` and `classGenRule g recOf rlvls c x = some gRhs`),
automatically discharging the prefix domain agreement via `classGenRule_prefix_eq_recTy`! -/
theorem classGenRule_resetMeta_of_compare_rules
    {g : ClassGen .anon} {recOf : Nat → Option (Key .anon)} {rlvls : List Level}
    {c np nmot nmin moff pos nc cidx : Nat} {x : ClassCtor .anon} {ℓ_elim : KLevel}
    {gTy dTy gRhs dRhs cBody : KExpr}
    (hpreLen : g.pre.length = g.nP + g.slots.length)
    (hrP : g.nP + g.slots.length = np + nmot + nmin)
    (hgenTy : classGenRecTy g c = some gTy)
    (hgenRule : classGenRule g recOf rlvls c x = some gRhs)
    (hcert : CompareRuleCert np nmot nmin moff pos nc ℓ_elim dTy (cidx, x.nF, dRhs) cBody)
    (htyRm : gTy.resetMeta = dTy.resetMeta)
    (hfields : ∀ gPreLbs gAfterPre,
      gRhs.stripLams (np + nmot + nmin) = some (gPreLbs, gAfterPre) →
      ∃ gMbs gMdom gMcod gMbm gFLbs gFPbs gFPbody gBody,
        gTy.stripPis (np + nmot + (moff + pos)) = some (gMbs, .forallE gMdom gMcod gMbm) ∧
        gAfterPre.stripLams x.nF = some (gFLbs, gBody) ∧
        (gMdom.liftLooseBVars (nmin - (moff + pos)) 0).stripPis x.nF = some (gFPbs, gFPbody) ∧
        gFLbs.map (fun b => b.1.resetMeta) = gFPbs.map (fun b => b.1.resetMeta) ∧
        gBody.resetMeta = cBody.resetMeta) :
    gRhs.resetMeta = dRhs.resetMeta := by
  obtain ⟨pbs, gAfterPre, gTyAfterPre, hgStL, hgStP, _⟩ :=
    classGenRule_prefix_eq_recTy hpreLen hgenTy hgenRule
  rw [hrP] at hgStL hgStP
  exact recRule_resetMeta_of_compare_rules hcert htyRm
    ⟨pbs, gAfterPre, pbs, gTyAfterPre, hgStL, hgStP, rfl, hfields pbs gAfterPre hgStL⟩

/-- **Unified Stage 4 assembly theorem**: discharges `classesNfs`, `classesCtors`, `hminors`,
`classFormerTy`, `prefixBinders`, `classRecTysOk`, `classRecsRulesOk`, `checkBlockRec`, and
`checkStoredRecs` simultaneously from `ScopedRecSlotFacts`, `ScopedMajorFacts`, and
`CompareRuleCert` (`KernelCheck::compare_rules`) + `kexpr_struct_eq` (`canonical_rules_at_pos`). -/
theorem stage4_recs_of_canonical {T : OracleTables} (hT : OracleSound T)
    {c : ScopedCtx} {calls : List (Call F)} {t : RoleTable} {envIx : Ixon.Env}
    {a b : ByteAddr} {ptrBlk : SV}
    {rc block recBlock originals flat own family count np bnl off : SV}
    {hStart hEnd : Heap F}
    {p : BlockParts .anon} {nested : Bool}
    {params : List (Expr .anon)} {tbl : List (NestCtorNf .anon)}
    {rd : ClassRead .anon} {Ms : List (TargetMajor .anon)}
    {data : List Member} {es : List Eliminator} {nl delta : Nat}
    {cvTas : List (ConstantVal .anon)} {tyAs : List (Expr .anon)}
    {formerTysC : List (Expr .anon)} {slotBs : List (Expr .anon × BinderMeta)}
    {rhssList : List (List (Expr .anon))}
    (hread : Declared.ReadsBlock calls t envIx a b ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hnoLet : blockHasLet p.toBlockShape = false)
    (hmembers : p.toBlockShape.members = data.map Member.shape)
    (hrecsLen : p.toBlockShape.recs.length = es.length)
    (htyAsLen : p.toBlockShape.recs.length = tyAs.length)
    (hrecClsLen : p.toBlockShape.recs.length = rd.recCls.length)
    (hrhssLen : p.toBlockShape.recs.length = rhssList.length)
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
    (hparamsLen : params.length = p.toBlockShape.nP)
    -- 1. `classesNfs`
    (hnfsHyps : ∀ M ∈ Ms, ∀ e ∈ tbl, M.ctors.any (·.1.name == e.ctor) = true →
      Level.isEquivList M.lvls e.lvls = some true →
      ∀ (j : Nat) (x y : Expr .anon), M.ds[j]? = some x → e.ds[j]? = some y →
        x.bvarB = 0 → y.bvarB = 0 → x.fvarB ≤ M.pfvs.length → y.fvarB ≤ M.pfvs.length →
        let absM := targetAbs p.toBlockShape.memberNames (p.toBlockShape.lps.map .param)
          (targetHoles (cvTas.map (·.type)) M.pfvs.length)
        let x' := absM (targetCanonParams M.pfvs x)
        let y' := absM (targetCanonParams M.pfvs y)
        x' ≠ y' →
          (∃ ta, rulesJ.infer c.env (M.pfvs.length + (cvTas.map (·.type)).length) x' ta) ∧
          (∃ tb, rulesJ.infer c.env (M.pfvs.length + (cvTas.map (·.type)).length) y' tb))
    -- 2. `classesCtors`, `hminors`, `classFormerTy`, `prefixBinders`
    (hctorsBuild : ∀ Ms' : List (TargetMajor .anon),
      classesNfs (oracleOps T) c.env p.toBlockShape (cvTas.map (·.type)) tbl Ms = .ok Ms' →
      Ms'.length = Ms.length →
      ∃ ctors : List (List (ClassCtor .anon)),
        Ms'.length = ctors.length ∧
        (∀ (j : Nat) (M : TargetMajor .anon) (xs : List (ClassCtor .anon)),
          Ms'[j]? = some M → ctors[j]? = some xs →
          M.ctors.length = xs.length ∧
          ∀ (k : Nat) (cA : ConstantVal .anon × Nat) (x : ClassCtor .anon),
            M.ctors[k]? = some cA → xs[k]? = some x →
            classCtorOf (oracleOps T) c.env p.toBlockShape (cvTas.map (·.type)) rd Ms' j cA = .ok x) ∧
        (rd.slots.filter ClassSlot.isMinor).length = (Ms'.map (·.ctors.length)).sum ∧
        Ms'.length = formerTysC.length ∧
        (∀ (j : Nat) (M : TargetMajor .anon) (ty : Expr .anon),
          Ms'[j]? = some M → formerTysC[j]? = some ty →
          match M.member with
          | some idx => ty = (cvTas.getD idx default).type
          | none => ∃ cv caps, c.env.find? M.ind = some (.indInfo cv caps) ∧
              ty = cv.type.instantiateLevelParams cv.levelParams M.lvls) ∧
        let g₀ : ClassGen .anon := ⟨p.toBlockShape.nP, params, Ms', formerTysC, rd.slots, ctors,
          structElimLevel p.toBlockShape.elim p.toBlockShape.large, []⟩
        let pre := g₀.params.map g₀.binder ++ slotBs
        let g : ClassGen .anon := { g₀ with pre := pre }
        g₀.slots.length = slotBs.length ∧
        (∀ (s : Nat) (sb : Expr .anon × BinderMeta),
          s < g₀.slots.length → slotBs[s]? = some sb →
          match g₀.slots.getD s default with
          | .motive _ =>
            let cls := ((List.range s).filter fun s' => !ClassSlot.isMinor (g₀.slots.getD s' default)).length
            ∃ mty, g₀.motiveTy cls (g₀.nP + s) = some mty ∧ sb = (mty, g₀.bm)
          | .minor cls C _ =>
            ∃ x mty, (g₀.ctors.getD cls []).find? (·.cv.name == C) = some x ∧
              g₀.minorTy cls x (g₀.nP + s) = some mty ∧ sb = (mty, g₀.bm)) ∧
        -- 3. `classStreamRecs` + `classRecTysOk`
        (∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon) (cls : Nat),
          p.toBlockShape.recs[j]? = some rcS → tyAs[j]? = some tyA → rd.recCls[j]? = some cls →
          rcS.tgt = (g.cls.getD cls default).member.getD p.toBlockShape.k ∧
          rcS.rP = g.nP + g.slots.length ∧
          rcS.mI = rcS.rP + (g.cls.getD cls default).nIdx ∧
          classGenRecTy g cls = some tyA ∧
          ∃ (slotAddr : ByteAddr),
            rcS.cvR.levelParams.length < 4294967296 ∧
            c.env.find? rcS.cvR.name = none ∧
            reservedBasisNames.contains rcS.cvR.name = false ∧
            rcS.cvR.name.isProjFnShape = false ∧
            rcS.cvR.type.looseBVarsBounded 0 = true ∧
            rcS.cvR.type.hasFvar = false ∧
            rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
            T.ann c.env 0 rcS.cvR.type = some tyA ∧
            tyA.looseBVarsBounded 0 = true ∧
            tyA.hasFvar = false ∧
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
                ∃ Γ, Decl.TmExact c.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty) ∧
        -- 4. `classRecsRulesOk`
        let cvGs := (p.toBlockShape.recs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA }
        let feR := classFeR p.toBlockShape Ms' cvGs rd.recCls (mkFEnv c.env)
        let recOf := classRecOf rd.recCls cvGs
        let pw := Level.zeronessOf g.elim
        (∀ (j : Nat) (cvG : ConstantVal .anon) (cls : Nat) (gens : List (Expr .anon)),
          cvGs[j]? = some cvG → rd.recCls[j]? = some cls → rhssList[j]? = some gens →
          (g.ctors.getD cls []).length = gens.length ∧
          ∀ (k : Nat) (x : ClassCtor .anon) (gen : Expr .anon),
            (g.ctors.getD cls [])[k]? = some x → gens[k]? = some gen →
            classGenRule g recOf (cvG.levelParams.map .param) cls x = some gen ∧
            let n := g.nP + g.slots.length + x.nF
            gen.looseBVarsBounded 0 = true ∧
            gen.hasFvar = false ∧
            gen.allLevelParamsDefined cvG.levelParams = true ∧
            gen.constsResolveF feR = true ∧
            (∃ fvs rest, openLamsAtFvars n gen 0 = some (fvs, rest) ∧
              (∃ ty, rulesJ.infer feR.env n rest ty) ∧
              (∀ ty, rulesJ.infer feR.env n rest ty →
                n = 0 ∨
                match rest.lamPw with
                | some pwI => pw = pwI
                | none =>
                  typeSortPW (fun _ => none) ty = some pw ∨
                  ((∃ tt, rulesJ.infer feR.env n ty tt) ∧
                    ∀ tt, rulesJ.infer feR.env n ty tt →
                      (∃ v, rulesJ.sort feR.env n tt v) ∧
                      ∀ v, rulesJ.sort feR.env n tt v → Level.zeronessOf v = pw))) ∧
            (∀ rbs rbody, gen.stripLams n = some (rbs, rbody) →
              rbs.all (fun b => b.1.constsResolveF (mkFEnv c.env)) = true)) ∧
        -- 5. Major firing + stored recursors (`checkStoredRecs` via `CompareRuleCert`)
        let out := (cvGs.zip (rd.recCls.zip rhssList)).map fun (cvG, cls, gens) =>
          (cvG, g.cls.getD cls default, gens)
        (∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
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
                pins.length = entry.2.1.nPc)) ∧
        (∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
          out[j]? = some entry → entry.2.1.member.isSome = true →
          ∀ ct ∈ entry.2.1.ctors, ∀ TKey cv caps, c.env.find? TKey = some (.indInfo cv caps) →
            caps.ruleK = false) ∧
        (∀ (j : Nat) (e : Eliminator)
          (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
          es[j]? = some e → out[j]? = some entry →
          e.key = entry.1.name ∧
          e.params = entry.1.levelParams ∧
          e.rules.length = entry.2.2.length ∧
          e.rules.length = entry.2.1.ctors.length ∧
          (∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
            e.rules[k]? = some r → entry.2.1.ctors[k]? = some ct → r.ctor = ct.1.name ∧ r.nfields = ct.2) ∧
          ∃ sh,
            storedRecShape p.toBlockShape rd j entry.2.1 = some sh ∧
            sh.rules.length = entry.2.2.length ∧
            letFree entry.1.type = true ∧
            entry.1.type.hasFvar = false ∧
            entry.1.type.allLevelParamsDefined entry.1.levelParams = true ∧
            entry.1.type.resetMeta = e.type.resetMeta ∧
            HasLeanBinders (sh.typePos entry.1.type) .plain entry.1.type ∧
            ∀ (k : Nat) (r : Nat × Nat) (gr dr : Expr .anon),
              sh.rules[k]? = some r → entry.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
              ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
                letFree gr = true ∧
                gr.hasFvar = false ∧
                gr.allLevelParamsDefined entry.1.levelParams = true ∧
                gr.resetMeta = dr.resetMeta ∧
                HasLeanBinders (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr ∧
                let ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel entry.1.type)
                  (sh.typePos entry.1.type) .plain entry.1.type
                let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gr)
                  (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr
                let rP := sh.nP + sh.slots.length
                cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) [])) :
    ∃ (Ms' : List (TargetMajor .anon)) (ctors : List (List (ClassCtor .anon)))
      (pre : List (Expr .anon × BinderMeta)) (cvGs : List (ConstantVal .anon))
      (out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
      classesNfs (oracleOps T) c.env p.toBlockShape (cvTas.map (·.type)) tbl Ms = .ok Ms' ∧
      classesCtors (oracleOps T) c.env p.toBlockShape (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors ∧
      (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum ∧
      Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv c.env) cvTas) = .ok formerTysC ∧
      (⟨p.toBlockShape.nP, params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.toBlockShape.elim p.toBlockShape.large, []⟩ : ClassGen .anon).prefixBinders =
        some pre ∧
      classRecTysOk (oracleOps T) (mkFEnv c.env)
        ⟨p.toBlockShape.nP, params, Ms', formerTysC, rd.slots, ctors,
          structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
        p.toBlockShape.k p.toBlockShape.recs
        ((p.toBlockShape.recs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA })
        rd.recCls = .ok cvGs ∧
      classRecsRulesOk (oracleOps T) .plain (mkFEnv c.env)
        (classFeR p.toBlockShape Ms' cvGs rd.recCls (mkFEnv c.env))
        ⟨p.toBlockShape.nP, params, Ms', formerTysC, rd.slots, ctors,
          structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
        (classRecOf rd.recCls cvGs)
        (Level.zeronessOf (structElimLevel p.toBlockShape.elim p.toBlockShape.large))
        cvGs rd.recCls = .ok out ∧
      checkBlockRec (oracleOps T) c.env p nested params tbl rd Ms (Declared.block data es) cvTas = .ok out ∧
      checkStoredRecs (m := CheckM .anon) c.env.find? p.toBlockShape rd (Declared.block data es) out = .ok out := by
  obtain ⟨Ms', hnfs, hMsLen, _⟩ := classesNfs_oracle_exists hT hnfsHyps
  obtain ⟨ctors, hctorsLen, hctorsAt, hminorsMs, hformLen, hformAt,
    hslotLen, hslotAt, hrecTySlots, hruleSlots, hmajSlots, hnoK, hstoredSlots⟩ :=
    hctorsBuild Ms' hnfs hMsLen
  have hctors : classesCtors (oracleOps T) c.env p.toBlockShape (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors :=
    classesCtors_oracle_ok 0 hctorsLen (fun j M xs hM hxs => by simpa using hctorsAt j M xs hM hxs)
  have hminors : (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum :=
    hminors_of_classesCtors hctors hminorsMs
  have hformers : Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv c.env) cvTas) = .ok formerTysC :=
    classFormerTys_ok hformLen hformAt
  set g₀ : ClassGen .anon := ⟨p.toBlockShape.nP, params, Ms', formerTysC, rd.slots, ctors,
    structElimLevel p.toBlockShape.elim p.toBlockShape.large, []⟩
  set pre := g₀.params.map g₀.binder ++ slotBs
  set g : ClassGen .anon := { g₀ with pre := pre }
  have hpre : g₀.prefixBinders = some pre := prefixBinders_ok hslotLen hslotAt
  have hpreLen : g.pre.length = g.nP + g.slots.length := by
    simp only [g, pre, g₀, List.length_append, List.length_map, hparamsLen, ← hslotLen]
  have hpreBm : ∀ b ∈ g.pre, b.2 = g.bm := by
    intro b hb
    rcases List.mem_append.mp hb with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    · obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp h2
      have hsLt : s < g₀.slots.length := by
        have := (List.getElem?_eq_some_iff.mp hs).1
        omega
      have h0 := hslotAt s b hsLt hs
      cases hget : g₀.slots.getD s default with
      | motive _ =>
        rw [hget] at h0
        obtain ⟨_, _, rfl⟩ := h0; rfl
      | minor _ _ _ =>
        rw [hget] at h0
        obtain ⟨_, _, _, _, rfl⟩ := h0; rfl
  set cvGs := (p.toBlockShape.recs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA }
  have hrecTys : classRecTysOk (oracleOps T) (mkFEnv c.env) g p.toBlockShape.k
      p.toBlockShape.recs cvGs rd.recCls = .ok cvGs := by
    refine classRecTysOk_of_scopedRecSlots
      (block := block) (recBlock := recBlock) (originals := originals) (flat := flat)
      (own := own) (family := family) (count := count) (np := np) (bnl := bnl) (off := off)
      (hEnd := hEnd) hT htyAsLen hrecClsLen hstore hthm har hrc hef hlf hgood ?_
    intro j rcS tyA cls hrcS htyA hcls
    obtain ⟨htgt, hrP, hmI, hgenTy, slotAddr, hrnl, hfresh, hres, hnproj,
      _, _, _, _, hlbA, hnfvA, hresA, hsortA, hslotF, hslotRep⟩ :=
      hrecTySlots j rcS tyA cls hrcS htyA hcls
    have hrcPerm : rcS.cvR.levelParams.Perm (List.range rcS.cvR.levelParams.length) := by
      rw [hrecParams rcS (List.mem_of_getElem? hrcS)]
      exact recLps_perm_range_br (delta == 1) nl
    exact ⟨htgt, hrP, hmI, hgenTy, slotAddr, rcS.cvR.levelParams.length, hrnl, hrcPerm, hfresh, hres, hnproj,
      hlbA, hnfvA, hresA, hsortA, hslotF, hslotRep⟩
  have hcvGsLen : cvGs.length = p.toBlockShape.recs.length := by simp [cvGs, htyAsLen]
  set out := (cvGs.zip (rd.recCls.zip rhssList)).map fun (cvG, cls, gens) =>
    (cvG, g.cls.getD cls default, gens)
  have hrules : classRecsRulesOk (oracleOps T) .plain (mkFEnv c.env)
      (classFeR p.toBlockShape Ms' cvGs rd.recCls (mkFEnv c.env)) g
      (classRecOf rd.recCls cvGs) (Level.zeronessOf g.elim) cvGs rd.recCls = .ok out :=
    classRecsRulesOk_of_genRules hT hpreLen hpreBm (hcvGsLen.trans hrecClsLen)
      (hcvGsLen.trans hrhssLen) hruleSlots
  have hstreamSlots : ∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon),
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
            ∃ Γ, Decl.TmExact c.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty := by
    intro j rcS tyA hrcS htyA
    have hjLt : j < rd.recCls.length := by
      have := (List.getElem?_eq_some_iff.mp hrcS).1; omega
    obtain ⟨_, _, _, _, slotAddr, hrnl, hfresh, hres, hnproj,
      hlbR, hnfvR, hlpsDefR, hann, _, _, hresA, hsortA, hslotF, hslotRep⟩ :=
      hrecTySlots j rcS tyA (rd.recCls[j]'hjLt) hrcS htyA (List.getElem?_eq_getElem hjLt)
    exact ⟨slotAddr, hrnl, hfresh, hres, hnproj, hlbR, hnfvR, hlpsDefR, hann,
      hresA, hsortA, hslotF, hslotRep⟩
  have hblkRec : checkBlockRec (oracleOps T) c.env p nested params tbl rd Ms
      (Declared.block data es) cvTas = .ok out :=
    checkBlockRec_of_scopedRecSlots hT hread helim hmembers hrecsLen htyAsLen hlps hlarge
      helimParam hdelta hrecParams hunres hown hnd hlargeRes hstore hthm har hrc hef hlf hgood hstreamSlots
      hnfs hctors hminors hformers hpre hrecTys hrules hmajSlots
  have houtLen : es.length = out.length := by
    simp only [out, List.length_map, List.length_zip, hcvGsLen, hrecsLen, ← hrecClsLen, ← hrhssLen]
    omega
  have hstored : checkStoredRecs (m := CheckM .anon) c.env.find? p.toBlockShape rd
      (Declared.block data es) out = .ok out :=
    checkStoredRecs_of_scopedRecSlots_letFree hread helim hnoLet houtLen hnoK hstoredSlots
  exact ⟨Ms', ctors, pre, cvGs, out, hnfs, hctors, hminors, hformers, hpre, hrecTys, hrules,
    hblkRec, hstored⟩

#guard_kernel_axioms IxVM_A.Ordinary.classMinorSlot_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classCtorOf_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classCtorsOf_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classesCtors_oracle_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.closeLams_stripLams [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.closeTelescope_stripPis [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.closeLams_closeTelescope_prefix_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stripLams_add [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stripLams_resetMeta_eq [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stripPis_resetMeta_eq [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.liftLooseBVars_resetMeta [propext]
#guard_kernel_axioms IxVM_A.Ordinary.classGenRule_stripLams_pw [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classGenRule_prefix_eq_recTy [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classRecsRulesOk_of_genRules [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.expr_lift_tmExact [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.rule_lam_doms_exact_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.StoredRecRuleRep.mono [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.compare_rules_exact_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.populate_rules_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ScopedCanonicalGenFacts.toScopedCanonicalRulesFacts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_scoped_canonical_gen_facts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.recTy_eq_of_canonical_struct_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.recRule_resetMeta_of_compare_rules [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classGenRule_resetMeta_of_compare_rules [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage4_recs_of_canonical [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
