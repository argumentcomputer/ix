import IxVM_A_Refinement.Decl.UniformFold
import IxVM_A_Refinement.Decl.UniformTwin
import IxVM_A_Refinement.Decl.DeclInvM
import IxVM_A_Refinement.Decl.PrefixInv

/-! # `UniformEtaExtra` and `AuxRootSynced` preservation across uniform kernel steps

Shared invariant module for `UniformEnvInv` (`OrdinaryComposed.lean`) and `OrdinaryGlueSmall.lean`:

1. **List-append decomposition of `BlockRouteJ` (`blockRouteJ_decomp`)**: every accepted uniform
   inductive route prepends a duplicate-free list `new` of constants fresh in `env`, each named
   either by an entry of `block` or by an auxiliary projection-table key `.aux k .projTable`.
2. **`UniformEtaExtra env`**: carries constructor `levelParams.Nodup`, `etaClosed`, and the
   zero-field constructor `stripPis` shape clause, together with preservation across `DeclBasisRun`,
   `BlockRouteJ`, `DeclRunJ`, `DeclsRunJ`, and `DeclRecTwinRunJ`.
3. **`Decl.AuxRootSynced` preservation**: proves `Decl.AuxRootSynced` is preserved across
   `DeclBasisRun`, `BlockRouteJ`, `DeclRunJ`, `DeclsRunJ`, and `DeclRecTwinRunJ`. -/

namespace IxVM_A.Ordinary

open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 120000

/-! ## Section 1: List-append decomposition of `BlockRouteJ` -/

private theorem find?_none_of_append_none {added : List (ConstantInfo .anon)} {env : Env .anon}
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

private theorem consBlockInds_added_names (p₁ : BlockShape .anon) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal .anon)) (i : Nat),
      ∃ added : List (ConstantInfo .anon),
        (∀ env : Env .anon, consBlockInds p₁ isRec cvTas i env = ⟨added ++ env.consts⟩) ∧
        added.map (·.name) = (cvTas.map (·.name)).reverse ∧
        ∀ ci ∈ added, ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps
  | [], _ => ⟨[], fun _ => rfl, rfl, fun _ h => nomatch h⟩
  | cv :: rest, i => by
    obtain ⟨added, heq, hnames, hmem⟩ := consBlockInds_added_names p₁ isRec rest (i + 1)
    refine ⟨added ++ [.indInfo cv (blockCapsAt p₁ i isRec)], fun env => ?_, ?_, ?_⟩
    · simp only [consBlockInds, heq, List.append_assoc, List.singleton_append]
    · simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_cons, hnames]
      rfl
    · intro ci hci
      rcases List.mem_append.mp hci with h1 | h2
      · obtain ⟨cv', hcv', caps, rfl⟩ := hmem ci h1
        exact ⟨cv', List.mem_cons_of_mem _ hcv', caps, rfl⟩
      · rw [List.mem_singleton] at h2
        exact ⟨cv, List.mem_cons_self, _, h2⟩

private theorem consSumCtors_added_names (nP : Nat) :
    ∀ (cs : List (ConstantVal .anon × Nat)),
      ∃ added : List (ConstantInfo .anon),
        (∀ env : Env .anon, consSumCtors nP cs env = ⟨added ++ env.consts⟩) ∧
        added.map (·.name) = (cs.map (·.1.name)).reverse ∧
        ∀ ci ∈ added, ∃ c ∈ cs, ci = .ctorInfo c.1 nP c.2
  | [] => ⟨[], fun _ => rfl, rfl, fun _ h => nomatch h⟩
  | c :: rest => by
    obtain ⟨added, heq, hnames, hmem⟩ := consSumCtors_added_names nP rest
    refine ⟨added ++ [.ctorInfo c.1 nP c.2], fun env => ?_, ?_, ?_⟩
    · simp only [consSumCtors, heq, List.append_assoc, List.singleton_append]
    · simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_cons, hnames]
      rfl
    · intro ci hci
      rcases List.mem_append.mp hci with h1 | h2
      · obtain ⟨c', hc', rfl⟩ := hmem ci h1
        exact ⟨c', List.mem_cons_of_mem _ hc', rfl⟩
      · rw [List.mem_singleton] at h2
        exact ⟨c, List.mem_cons_self, h2⟩

private theorem consBlockCtors_added_names (nP : Nat) :
    ∀ (css : List (List (ConstantVal .anon × Nat))),
      ∃ added : List (ConstantInfo .anon),
        (∀ env : Env .anon, consBlockCtors nP css env = ⟨added ++ env.consts⟩) ∧
        added.map (·.name) = ((css.map (·.map (·.1.name))).flatten).reverse ∧
        ∀ ci ∈ added, ∃ cs ∈ css, ∃ c ∈ cs, ci = .ctorInfo c.1 nP c.2
  | [] => ⟨[], fun _ => rfl, rfl, fun _ h => nomatch h⟩
  | cs :: rest => by
    obtain ⟨a1, heq1, hnames1, hmem1⟩ := consSumCtors_added_names nP cs
    obtain ⟨a2, heq2, hnames2, hmem2⟩ := consBlockCtors_added_names nP rest
    refine ⟨a2 ++ a1, fun env => ?_, ?_, ?_⟩
    · simp only [consBlockCtors, heq1, heq2, List.append_assoc]
    · simp only [List.map_append, hnames1, hnames2, List.map_cons, List.flatten_cons,
        List.reverse_append]
    · intro ci hci
      rcases List.mem_append.mp hci with h2 | h1
      · obtain ⟨cs', hcs', c, hc, rfl⟩ := hmem2 ci h2
        exact ⟨cs', List.mem_cons_of_mem _ hcs', c, hc, rfl⟩
      · obtain ⟨c, hc, rfl⟩ := hmem1 ci h1
        exact ⟨cs, List.mem_cons_self, c, hc, rfl⟩

private theorem consBlockRecsT_added_names (find? : Key .anon → Option (ConstantInfo .anon))
    (res : Expr .anon → Bool) (q : BlockShape .anon) :
    ∀ (m : Nat) (out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
      ∃ added : List (ConstantInfo .anon),
        (∀ env : Env .anon, consBlockRecsT find? res q m out env = ⟨added ++ env.consts⟩) ∧
        added.map (·.name) = (out.map (·.1.name)).reverse ∧
        ∀ ci ∈ added, ∃ o ∈ out, ∃ mI rP rules, ci = .recInfo o.1 mI rP rules
  | _, [] => ⟨[], fun _ => rfl, rfl, fun _ h => nomatch h⟩
  | m, o :: rest => by
    obtain ⟨added, heq, hnames, hmem⟩ := consBlockRecsT_added_names find? res q (m + 1) rest
    refine ⟨added ++ [.recInfo o.1 (q.majorIdxAt m) (q.rulePrefixAt m)
      (tgtStoredRules find? res o.1 (q.majorIdxAt m) (q.rulePrefixAt m) o.2.1 o.2.2)],
      fun env => ?_, ?_, ?_⟩
    · simp only [consBlockRecsT, heq, List.append_assoc, List.singleton_append]
    · simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_cons, hnames]
      rfl
    · intro ci hci
      rcases List.mem_append.mp hci with h1 | h2
      · obtain ⟨o', ho', mI, rP, rules, rfl⟩ := hmem ci h1
        exact ⟨o', List.mem_cons_of_mem _ ho', mI, rP, rules, rfl⟩
      · rw [List.mem_singleton] at h2
        exact ⟨o, List.mem_cons_self, _, _, _, h2⟩

private theorem checkBlockTables_added_nodup {q : BlockShape .anon} :
    ∀ {l : List (MemberShape .anon × List (ConstantVal .anon × Nat) × List (List Level) × Level)}
      {Y Z : Env .anon},
      checkBlockTables (m := CheckM .anon) q l Y = .ok Z →
      ∃ added : List (ConstantInfo .anon),
        Z = ⟨added ++ Y.consts⟩ ∧
        (added.map (·.name)).Nodup ∧
        (∀ ci ∈ added, Y.find? ci.name = none) ∧
        ∀ ci ∈ added, ∃ e ∈ l, (∃ tbl, ci = .projInfo tbl) ∧ ci.name = projTableName e.1.cvT.name
  | [], Y, Z, h => by
    simp only [checkBlockTables, pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases Y
    exact ⟨[], rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | (ms, ctorsA, sortss, s) :: rest, Y, Z, h => by
    unfold checkBlockTables at h
    obtain ⟨Y', hY', hrest⟩ := exceptBind_ok h
    obtain ⟨added, rfl, hnd, hfr, hmem⟩ := checkBlockTables_added_nodup hrest
    split at hY'
    · rename_i cA sorts
      split at hY'
      · obtain ⟨bodies, -, -, -, hfrY, rfl⟩ := checkStructProjTable_inv hY'
        let tbl : ProjTable .anon :=
          ⟨ms.cvT.name, q.lps, q.nP, cA.1.name, cA.2, s, bodies,
            structProjGuards cA.1.type q.nP cA.2 sorts, 1⟩
        refine ⟨added ++ [.projInfo tbl],
          by simp only [List.append_assoc, List.singleton_append]; rfl, ?_, ?_, ?_⟩
        · rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, fun k hk k' hk' heq => ?_⟩
          rw [List.mem_singleton] at hk'
          subst hk'
          subst heq
          obtain ⟨ci, hci, hcin⟩ := List.mem_map.mp hk
          have hfrci := hfr ci hci
          rw [hcin] at hfrci
          have hne := (find?_none_of_append_none (added := [.projInfo tbl]) (env := Y) hfrci).1
            (.projInfo tbl) List.mem_cons_self
          exact hne rfl
        · intro ci hci
          rcases List.mem_append.mp hci with h1 | h2
          · exact (find?_none_of_append_none (added := [.projInfo tbl]) (env := Y) (hfr ci h1)).2
          · rw [List.mem_singleton] at h2
            subst h2
            exact hfrY
        · intro ci hci
          rcases List.mem_append.mp hci with h1 | h2
          · obtain ⟨e, he, htbl, hname⟩ := hmem ci h1
            exact ⟨e, List.mem_cons_of_mem _ he, htbl, hname⟩
          · rw [List.mem_singleton] at h2
            subst h2
            exact ⟨_, List.mem_cons_self, ⟨tbl, rfl⟩, rfl⟩
      · obtain rfl := Except.ok.inj hY'
        refine ⟨added, rfl, hnd, hfr, fun ci hci => ?_⟩
        obtain ⟨e, he, htbl, hname⟩ := hmem ci hci
        exact ⟨e, List.mem_cons_of_mem _ he, htbl, hname⟩
    · obtain rfl := Except.ok.inj hY'
      refine ⟨added, rfl, hnd, hfr, fun ci hci => ?_⟩
      obtain ⟨e, he, htbl, hname⟩ := hmem ci hci
      exact ⟨e, List.mem_cons_of_mem _ he, htbl, hname⟩

private theorem targetRecPins_nodup {p : BlockShape .anon} {block : List (ConstantInfo .anon)}
    (h : targetRecPins (m := CheckM .anon) p block = .ok ()) :
    (p.recs.map (·.cvR.name)).Nodup := by
  unfold targetRecPins at h
  repeat' first
    | (exfalso; exact structThrow_ne_ok h)
    | (obtain ⟨_, _, h⟩ := exceptBind_ok h)
    | (split at h)
    | (simp only at h)
  · assumption

private theorem classRecTyOk_name {ops : CheckerOps .anon (CheckM .anon)} {fe : FEnv .anon}
    {g : ClassGen .anon} {k : Nat} {rc : RecShape .anon} {cvRi cvG : ConstantVal .anon} {c : Nat}
    (h : classRecTyOk ops fe g k rc cvRi c = .ok cvG) :
    cvG.name = rc.cvR.name := by
  unfold classRecTyOk at h
  by_cases h1 : (rc.tgt == (g.cls.getD c default).member.getD k) = true
  case neg => rw [ite_eq_right h1] at h; exact nomatch h
  simp only [ite_eq_left h1] at h
  by_cases h2 : (rc.rP == g.nP + g.slots.length &&
      rc.mI == rc.rP + (g.cls.getD c default).nIdx) = true
  case neg => rw [ite_eq_right h2] at h; exact nomatch h
  simp only [ite_eq_left h2] at h
  obtain ⟨gty, -, h⟩ := exceptBind_ok h
  obtain ⟨cvG', hcg, h⟩ := exceptBind_ok h
  obtain ⟨b, -, h⟩ := exceptBind_ok h
  obtain ⟨hname, -, -⟩ := classConstOk_freshAt hcg
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
  · simp only [↓reduceIte] at h
    obtain rfl := Except.ok.inj h
    rw [hname]

private theorem classRecTysOk_names {ops : CheckerOps .anon (CheckM .anon)} {fe : FEnv .anon}
    {g : ClassGen .anon} {k : Nat} :
    ∀ {recs : List (RecShape .anon)} {cvRis : List (ConstantVal .anon)} {cls : List Nat}
      {cvGs : List (ConstantVal .anon)},
      classRecTysOk ops fe g k recs cvRis cls = .ok cvGs →
      cvGs.map (·.name) = recs.map (·.cvR.name)
  | [], [], [], _, h => by
    unfold classRecTysOk at h
    obtain rfl := Except.ok.inj h
    rfl
  | rc :: recs, cvRi :: cvRis, c :: cls, cvGs, h => by
    unfold classRecTysOk at h
    obtain ⟨cvG, h1, h⟩ := exceptBind_ok h
    obtain ⟨rest, h2, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h
    simp only [List.map_cons, classRecTyOk_name h1, classRecTysOk_names h2]
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h
  | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => nomatch h

private theorem classRecsRulesOk_names {ops : CheckerOps .anon (CheckM .anon)}
    {wk : StructWalkers .anon} {feT feR : FEnv .anon} {g : ClassGen .anon}
    {recOf : Nat → Option (Key .anon)} {pw : PropWhen} :
    ∀ {cvGs : List (ConstantVal .anon)} {cls : List Nat}
      {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))},
      classRecsRulesOk ops wk feT feR g recOf pw cvGs cls = .ok out →
      out.map (·.1.name) = cvGs.map (·.name)
  | [], [], _, h => by
    unfold classRecsRulesOk at h
    obtain rfl := Except.ok.inj h
    rfl
  | cvG :: cvGs, c :: cls, out, h => by
    unfold classRecsRulesOk at h
    obtain ⟨_, -, h⟩ := exceptBind_ok h
    obtain ⟨rest, h2, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h
    simp only [List.map_cons, classRecsRulesOk_names h2]
  | [], _ :: _, _, h | _ :: _, [], _, h => nomatch h

private theorem checkBlockRec_names_nodup {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {p : BlockParts .anon} {nested : Bool} {params : List (Expr .anon)}
    {tbl : List (NestCtorNf .anon)} {rd : ClassRead .anon} {Ms : List (TargetMajor .anon)}
    {block : List (ConstantInfo .anon)} {cvTas : List (ConstantVal .anon)}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (h : checkBlockRec ops env p nested params tbl rd Ms block cvTas = .ok out) :
    (out.map (·.1.name)).Nodup := by
  unfold checkBlockRec at h
  obtain ⟨out₀, hg, h⟩ := exceptBind_ok h
  obtain ⟨_, -, h⟩ := exceptBind_ok h
  obtain rfl := Except.ok.inj h
  unfold genRecCheck at hg
  simp only [ShadowOps.ofOps] at hg
  repeat' first
    | (exfalso; exact structThrow_ne_ok hg)
    | (obtain ⟨_, _, hg⟩ := exceptBind_ok hg)
    | (split at hg)
    | (simp only at hg)
  obtain rfl := Except.ok.inj hg
  rw [classRecsRulesOk_names (by assumption), classRecTysOk_names (by assumption)]
  exact targetRecPins_nodup (by assumption)

private theorem nodup_append_of_disj {l₁ l₂ : List (ConstantInfo .anon)}
    (h1 : (l₁.map (·.name)).Nodup) (h2 : (l₂.map (·.name)).Nodup)
    (hdisj : ∀ ci ∈ l₁, ∀ cj ∈ l₂, ci.name ≠ cj.name) :
    ((l₁ ++ l₂).map (·.name)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨h1, h2, fun k hk1 k' hk2 heq => ?_⟩
  subst heq
  obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hk1
  obtain ⟨cj, hcj, hEq⟩ := List.mem_map.mp hk2
  exact hdisj ci hci cj hcj hEq.symm

/-- **List-append decomposition of `BlockRouteJ`**: every accepted uniform inductive route
`BlockRouteJ rulesJ env block nP env₂` prepends a duplicate-free list `new` of constants that are
all fresh in `env`, each named either by an entry of `block` or by an auxiliary projection-table
key `.aux k .projTable`. -/
theorem blockRouteJ_decomp {env env₂ : Env .anon} {block : List (ConstantInfo .anon)} {nP : Nat}
    (hroute : BlockRouteJ rulesJ env block nP env₂) :
    ∃ new : List (ConstantInfo .anon),
      env₂ = ⟨new ++ env.consts⟩ ∧
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      (∀ ci ∈ new, (∃ ci₀ ∈ block, ci.name = ci₀.name) ∨ ∃ k s, ci.name = .aux k s) := by
  obtain ⟨p₀, hp, hctorsNd, hmemsNd, ops, _, _, _, _, _, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes,
    rd, Ms, kinds, nfs, pos, st, isorts, out, out', hInd, hpc, hCtors, _, _, _, _, _, _, hRec, hSt,
    _, hTbl, _⟩ := hroute
  subst hpc
  obtain ⟨rfl, ⟨s0, ss, hp₁⟩, hnT, hfT⟩ := blockIndsRunJ_freshAt hInd
  have hmembers : (p₀.complete p₁).members = p₀.members := by rw [hp₁]; rfl
  obtain ⟨hnC, hfC⟩ := blockCtorsRunJ_freshAt hCtors
  have hfR := checkBlockRec_freshAt hRec
  have hndR_out := checkBlockRec_names_nodup hRec
  have hnR := storedRecsRun_name_mem hSt
  obtain ⟨_, _, _, _, _, _, hnR', _⟩ := hSt.inv
  obtain ⟨AI, hAI, hAIn, hAIm⟩ := consBlockInds_added_names p₁ isRec cvTas 0
  obtain ⟨AC, hAC, hACn, hACm⟩ := consBlockCtors_added_names (p₀.complete p₁).nP ctorsAs
  obtain ⟨AR, hAR, hARn, hARm⟩ := consBlockRecsT_added_names
    (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)).find?
    (·.constsResolve (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)))
    (p₀.complete p₁).toBlockShape 0 out'
  rw [hAR, hAC, hAI env] at hTbl
  obtain ⟨AT, rfl, hATnd, hATfr, hATm⟩ := checkBlockTables_added_nodup hTbl
  have hAInd : (AI.map (·.name)).Nodup := by
    rw [hAIn, List.nodup_reverse, hnT]
    exact hmemsNd
  have hACnd : (AC.map (·.name)).Nodup := by
    rw [hACn, List.nodup_reverse]
    have hmap : ctorsAs.map (·.map (·.1.name)) =
        ((p₀.complete p₁).members.zip cvTas).map (fun mc => mc.1.ctors.map (·.1.name)) := by
      have h1 := congrArg (List.map (List.map Prod.fst)) hnC
      simpa [List.map_map, Function.comp_def] using h1
    rw [hmap]
    have hlen_zip : cvTas.length = (p₀.complete p₁).members.length := by
      have h1 := congrArg List.length hnT
      simp only [List.length_map] at h1
      rw [hmembers]; exact h1
    have hzip : (((p₀.complete p₁).members.zip cvTas).map (fun mc => mc.1.ctors.map (·.1.name))).flatten =
        p₀.allCtors.map (·.1.name) := by
      have hfst : ((p₀.complete p₁).members.zip cvTas).map Prod.fst = p₀.members := by
        rw [List.map_fst_zip (by omega), hmembers]
      calc (((p₀.complete p₁).members.zip cvTas).map (fun mc => mc.1.ctors.map (·.1.name))).flatten
          = ((((p₀.complete p₁).members.zip cvTas).map Prod.fst).map (fun m => m.ctors.map (·.1.name))).flatten := by
            simp [List.map_map, Function.comp_def]
        _ = (p₀.members.map (fun m => m.ctors.map (·.1.name))).flatten := by rw [hfst]
        _ = p₀.allCtors.map (·.1.name) := by
            simp [BlockShape.allCtors, List.map_flatten, List.map_map, Function.comp_def]
    rw [hzip]
    exact hctorsNd
  have hARnd : (AR.map (·.name)).Nodup := by
    rw [hARn, List.nodup_reverse, hnR']
    exact hndR_out
  have hAC_fr_env₁ : ∀ ci ∈ AC, (⟨AI ++ env.consts⟩ : Env .anon).find? ci.name = none := by
    intro ci hci
    obtain ⟨cs, hcs, x, hx, rfl⟩ := hACm ci hci
    have := (hfC cs hcs x hx).1
    rwa [hAI env] at this
  have hAR_fr_envC : ∀ ci ∈ AR, (⟨AC ++ AI ++ env.consts⟩ : Env .anon).find? ci.name = none := by
    intro ci hci
    obtain ⟨o, ho, _, _, _, rfl⟩ := hARm ci hci
    have hoo : o.1.name ∈ out.map (·.1.name) := by
      rw [← hnR']; exact List.mem_map_of_mem ho
    obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hoo
    have := (hfR g hg).1
    rw [hAC, hAI env, ← List.append_assoc] at this
    simpa [ConstantInfo.name, ConstantInfo.toConstantVal, hgn] using this
  have hACAI_nd : ((AC ++ AI).map (·.name)).Nodup :=
    nodup_append_of_disj hACnd hAInd fun ci hci cj hcj =>
      (find?_none_of_append_none (hAC_fr_env₁ ci hci)).1 cj hcj |>.symm
  have hARACAI_nd : ((AR ++ (AC ++ AI)).map (·.name)).Nodup :=
    nodup_append_of_disj hARnd hACAI_nd fun ci hci cj hcj => by
      have hfr : (⟨(AC ++ AI) ++ env.consts⟩ : Env .anon).find? ci.name = none := by
        simpa [List.append_assoc] using hAR_fr_envC ci hci
      exact (find?_none_of_append_none hfr).1 cj hcj |>.symm
  have hAll_nd : ((AT ++ (AR ++ (AC ++ AI))).map (·.name)).Nodup :=
    nodup_append_of_disj hATnd hARACAI_nd fun ci hci cj hcj => by
      have hfr := hATfr ci hci
      have hfr' : (⟨(AR ++ (AC ++ AI)) ++ env.consts⟩ : Env .anon).find? ci.name = none := by
        simpa [List.append_assoc] using hfr
      exact (find?_none_of_append_none hfr').1 cj hcj |>.symm
  refine ⟨AT ++ (AR ++ (AC ++ AI)), by simp only [List.append_assoc], hAll_nd, ?_, ?_⟩
  · intro ci hci
    rcases List.mem_append.mp hci with hT | h1
    · have hfr := hATfr ci hT
      have hfr' : (⟨(AR ++ (AC ++ AI)) ++ env.consts⟩ : Env .anon).find? ci.name = none := by
        simpa [List.append_assoc] using hfr
      exact (find?_none_of_append_none hfr').2
    rcases List.mem_append.mp h1 with hR | h2
    · exact (find?_none_of_append_none (added := AC ++ AI) (env := env) (by simpa [List.append_assoc] using hAR_fr_envC ci hR)).2
    rcases List.mem_append.mp h2 with hC | hI
    · exact (find?_none_of_append_none (hAC_fr_env₁ ci hC)).2
    · obtain ⟨cv, hcv, _, rfl⟩ := hAIm ci hI
      exact (hfT cv hcv).1
  · intro ci hci
    rcases List.mem_append.mp hci with hT | h1
    · obtain ⟨e, _, _, hname⟩ := hATm ci hT
      exact Or.inr ⟨e.1.cvT.name, .projTable, hname⟩
    rcases List.mem_append.mp h1 with hR | h2
    · obtain ⟨o, ho, _, _, _, rfl⟩ := hARm ci hR
      obtain ⟨c₀, hc₀, hn₀⟩ := hnR o ho
      exact Or.inl ⟨c₀, hc₀, hn₀.symm⟩
    rcases List.mem_append.mp h2 with hC | hI
    · obtain ⟨cs, hcs, x, hx, rfl⟩ := hACm ci hC
      have hxn : (x.1.name, x.2) ∈ cs.map (fun cA => (cA.1.name, cA.2)) :=
        List.mem_map_of_mem hx
      have hcsm : cs.map (fun cA => (cA.1.name, cA.2)) ∈
          ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2))) := List.mem_map_of_mem hcs
      rw [hnC] at hcsm
      obtain ⟨mc, hmc, hmce⟩ := List.mem_map.mp hcsm
      rw [← hmce] at hxn
      obtain ⟨c', hc', hc'e⟩ := List.mem_map.mp hxn
      have hms : mc.1 ∈ p₀.members := by
        have := (List.of_mem_zip hmc).1; rwa [hmembers] at this
      obtain ⟨c₀, hc₀, hc₀n⟩ := blockParts?_ctor_mem hp mc.1 hms c' hc'
      exact Or.inl ⟨c₀, hc₀, (congrArg Prod.fst hc'e).symm.trans hc₀n.symm⟩
    · obtain ⟨cv, hcv, _, rfl⟩ := hAIm ci hI
      have hn : cv.name ∈ p₀.members.map (·.cvT.name) := by
        rw [← hnT]; exact List.mem_map_of_mem hcv
      obtain ⟨ms, hms, hmn⟩ := List.mem_map.mp hn
      obtain ⟨caps₀, hm₀⟩ := blockParts?_member_mem hp ms hms
      exact Or.inl ⟨.indInfo ms.cvT caps₀, hm₀, hmn.symm⟩

/-! ## Section 2: `UniformEtaExtra` invariant & preservation -/

/-- Auxiliary environment invariant closing the residual inputs of `EtaStable`:
1. Every stored constructor has `levelParams.Nodup`.
2. Every η-capable stored inductive already has its η-constructor stored (`etaClosed`).
3. Every η-capable stored inductive has its η-constructor concluding in
   `Expr.mkAppN (.const T (cvc.levelParams.map .param)) (structPsAt nF nP)`. -/
structure UniformEtaExtra (env : Env .anon) : Prop where
  ctorLpsNodup : ∀ kc cvc nP nF,
    env.find? kc = some (.ctorInfo cvc nP nF) → cvc.levelParams.Nodup
  etaClosed : ∀ T kc cvT caps,
    env.find? T = some (.indInfo cvT caps) → caps.eta = true → caps.etaCtor = some kc →
    (env.find? kc).isSome = true
  etaCtorShape : ∀ T kc cvT cvc caps nP nF,
    env.find? T = some (.indInfo cvT caps) → caps.eta = true →
    caps.etaCtor = some kc → env.find? kc = some (.ctorInfo cvc nP nF) →
    ∃ cbs, cvc.type.stripPis (nP + nF) = some (cbs,
      Expr.mkAppN (.const T (cvc.levelParams.map .param)) (Ix.Kernel.structPsAt nF nP))

theorem UniformEtaExtra.empty : UniformEtaExtra Env.empty where
  ctorLpsNodup _ _ _ _ h := nomatch h
  etaClosed _ _ _ _ h _ _ := nomatch h
  etaCtorShape _ _ _ _ _ _ _ h _ _ _ := nomatch h

/-- Model-free `Decl.EtaStable` directly from `UniformEtaExtra` (requires no set-theoretic model). -/
theorem UniformEtaExtra.etaStable {env : Env .anon} (hex : UniformEtaExtra env) :
    Decl.EtaStable env := by
  intro T kc cvT cvc caps nP nF hT heta hctor hkc env' hext d us args ty hlen hcl hinf
  obtain ⟨cbs, hstrip⟩ := hex.etaCtorShape T kc cvT cvc caps nP nF hT heta hctor hkc
  exact Decl.etaType_of_closed_stored (hext.find hkc) (hex.ctorLpsNodup kc cvc nP nF hkc)
    hstrip hlen hcl hinf

private theorem nodup_of_levelParam_nodup :
    ∀ {l : List LevelParam}, LevelParam.nodup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [LevelParam.nodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_of_levelParam_nodup h.2⟩
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at hc
    exact nomatch hc

/-- Preservation across prepending fresh non-inductive, non-constructor constants (covers
`.defnDecl`, `.thmDecl`, `.opaqueDecl`, `.axiomDecl`, and `DeclRecTwinRunJ`). -/
theorem UniformEtaExtra.of_fresh_nonIndCtor {env : Env .anon}
    {added : List (ConstantInfo .anon)} (hex : UniformEtaExtra env)
    (hfr : ∀ ci ∈ added, env.find? ci.name = none)
    (hkind : ∀ ci ∈ added,
      (∀ cv caps, ci ≠ .indInfo cv caps) ∧ (∀ cv nP nF, ci ≠ .ctorInfo cv nP nF)) :
    UniformEtaExtra ⟨added ++ env.consts⟩ := by
  have hfind_old : ∀ k ci, env.find? k = some ci →
      (⟨added ++ env.consts⟩ : Env .anon).find? k = some ci := by
    intro k ci hf
    unfold Env.find?
    rw [List.find?_append]
    have hnone : added.find? (·.name == k) = none := by
      rw [List.find?_eq_none]
      intro x hx heq
      have h1 := hfr x hx
      rw [beq_iff_eq.mp heq, hf] at h1
      exact nomatch h1
    rw [hnone]
    exact hf
  have hind_inv : ∀ T cvT caps,
      (⟨added ++ env.consts⟩ : Env .anon).find? T = some (.indInfo cvT caps) →
      env.find? T = some (.indInfo cvT caps) := by
    intro T cvT caps hf
    unfold Env.find? at hf
    rw [List.find?_append] at hf
    cases ha : added.find? (·.name == T) with
    | some ci =>
      rw [ha] at hf
      obtain rfl := Option.some.inj hf
      exact absurd rfl ((hkind _ (List.mem_of_find?_eq_some ha)).1 cvT caps)
    | none => rw [ha] at hf; exact hf
  have hctor_inv : ∀ kc cvc nP nF,
      (⟨added ++ env.consts⟩ : Env .anon).find? kc = some (.ctorInfo cvc nP nF) →
      env.find? kc = some (.ctorInfo cvc nP nF) := by
    intro kc cvc nP nF hf
    unfold Env.find? at hf
    rw [List.find?_append] at hf
    cases ha : added.find? (·.name == kc) with
    | some ci =>
      rw [ha] at hf
      obtain rfl := Option.some.inj hf
      exact absurd rfl ((hkind _ (List.mem_of_find?_eq_some ha)).2 cvc nP nF)
    | none => rw [ha] at hf; exact hf
  refine ⟨?_, ?_, ?_⟩
  · intro kc cvc nP nF hf
    exact hex.ctorLpsNodup kc cvc nP nF (hctor_inv kc cvc nP nF hf)
  · intro T kc cvT caps hT heta hctor
    have hT' := hind_inv T cvT caps hT
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hex.etaClosed T kc cvT caps hT' heta hctor)
    rw [hfind_old kc ci hci]; rfl
  · intro T kc cvT cvc caps nP nF hT heta hctor hkc
    exact hex.etaCtorShape T kc cvT cvc caps nP nF
      (hind_inv T cvT caps hT) heta hctor (hctor_inv kc cvc nP nF hkc)

/-- Preservation across model-free (and general) twin recursor steps `DeclRecTwinRunJ`. -/
theorem UniformEtaExtra.of_declRecTwinRunJ {env env₂ : Env .anon}
    {block : List (ConstantInfo .anon)}
    (hex : UniformEtaExtra env) (h : DeclRecTwinRunJ rulesJ env block env₂) :
    UniformEtaExtra env₂ := by
  obtain ⟨ws, f, _, _, rfl, _, hfr, _, _⟩ := h
  have hkind : ∀ ci ∈ twinRecs ws ++ twinModels ws,
      (∀ cv caps, ci ≠ .indInfo cv caps) ∧ (∀ cv nP nF, ci ≠ .ctorInfo cv nP nF) := by
    intro ci hci
    rcases List.mem_append.mp hci with hR | hM
    · unfold twinRecs at hR
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hR
      exact ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
    · unfold twinModels at hM
      obtain ⟨w, _, hw⟩ := List.mem_filterMap.mp hM
      unfold TwinRecPart.modelInfo? at hw
      cases hm : w.model? with
      | none => rw [hm] at hw; exact nomatch hw
      | some triple =>
        rcases triple with ⟨cvm, mval, hint⟩
        rw [hm] at hw
        obtain rfl := Option.some.inj hw
        exact ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  have hstep := hex.of_fresh_nonIndCtor hfr hkind
  simpa [List.append_assoc] using hstep

private theorem basisInstallRun_eq_append :
    ∀ {env env₂ : Env .anon} {ds : List (ConstantInfo .anon)},
      BasisInstallRun env ds env₂ →
      env₂ = ⟨ds.reverse ++ env.consts⟩ ∧
      ∀ ci ∈ ds, env.find? ci.name = none
  | env, env₂, [], h => by
    subst h; exact ⟨rfl, fun _ h => nomatch h⟩
  | env, env₂, ci :: rest, ⟨hfr, hrest⟩ => by
    obtain ⟨rfl, hfr'⟩ := basisInstallRun_eq_append hrest
    refine ⟨by simp [List.reverse_cons, List.append_assoc], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Option.isNone_iff_eq_none.mp hfr
    · exact Ix.Kernel.Semantics.find?_none_of_cons (hfr' x hx)

/-- Preservation across `DeclBasisRun` for all six pinned `BasisKind`s. -/
theorem UniformEtaExtra.of_declBasisRun {env env₂ : Env .anon} {kind : BasisKind}
    (hex : UniformEtaExtra env) (h : DeclBasisRun env kind env₂) :
    UniformEtaExtra env₂ := by
  obtain ⟨_, hrun⟩ := h
  obtain ⟨rfl, hfr⟩ := basisInstallRun_eq_append hrun
  have hfind_old : ∀ k ci, env.find? k = some ci →
      (⟨kind.declsA.reverse ++ env.consts⟩ : Env .anon).find? k = some ci := by
    intro k ci hf
    unfold Env.find?
    rw [List.find?_append]
    have hnone : kind.declsA.reverse.find? (·.name == k) = none := by
      rw [List.find?_eq_none]
      intro x hx heq
      have h1 := hfr x (List.mem_reverse.mp hx)
      rw [beq_iff_eq.mp heq, hf] at h1
      exact nomatch h1
    rw [hnone]
    exact hf
  have hcases : ∀ {k ci},
      (⟨kind.declsA.reverse ++ env.consts⟩ : Env .anon).find? k = some ci →
      (ci ∈ kind.declsA ∧ ci.name = k) ∨ env.find? k = some ci := by
    intro k ci hf
    unfold Env.find? at hf
    rw [List.find?_append] at hf
    cases ha : kind.declsA.reverse.find? (·.name == k) with
    | some x =>
      rw [ha] at hf
      obtain rfl := Option.some.inj hf
      have hbeq : (x.name == k) = true := List.find?_some (p := fun y : ConstantInfo .anon => y.name == k) ha
      exact Or.inl ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some ha), beq_iff_eq.mp hbeq⟩
    | none => rw [ha] at hf; exact Or.inr hf
  refine ⟨?_, ?_, ?_⟩
  · intro kc cvc nP nF hf
    rcases hcases hf with ⟨hmem, _⟩ | hold
    · cases kind with
      | eqK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3
        · exact nomatch h1
        · obtain ⟨rfl, _, _⟩ := ConstantInfo.ctorInfo.inj h2; decide
        · exact nomatch h3
      | natK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3 | h4
        · exact nomatch h1
        · obtain ⟨rfl, _, _⟩ := ConstantInfo.ctorInfo.inj h2; decide
        · obtain ⟨rfl, _, _⟩ := ConstantInfo.ctorInfo.inj h3; decide
        · exact nomatch h4
      | punitK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3
        · exact nomatch h1
        · obtain ⟨rfl, _, _⟩ := ConstantInfo.ctorInfo.inj h2; decide
        · exact nomatch h3
      | emptyK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2
        · exact nomatch h1
        · exact nomatch h2
      | falseK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2
        · exact nomatch h1
        · exact nomatch h2
      | quotK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3 | h4 | h5
        · exact nomatch h1
        · obtain ⟨rfl, _, _⟩ := ConstantInfo.ctorInfo.inj h2; decide
        · exact nomatch h3
        · exact nomatch h4
        · exact nomatch h5
    · exact hex.ctorLpsNodup kc cvc nP nF hold
  · intro T kc cvT caps hT heta hctor
    rcases hcases hT with ⟨hmem, _⟩ | hold
    · cases kind with
      | eqK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3
        · obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj h1; exact nomatch heta
        · exact nomatch h2
        · exact nomatch h3
      | natK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3 | h4
        · obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj h1; exact nomatch heta
        · exact nomatch h2
        · exact nomatch h3
        · exact nomatch h4
      | punitK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3
        · obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj h1
          obtain rfl : kc = punitUnitName := (Option.some.inj hctor).symm
          unfold Env.find?
          rw [List.find?_append]
          have hmemU : punitUnitA ∈ (BasisKind.punitK.declsA (md := .anon)).reverse := by
            simp [BasisKind.declsA]
          have hfindU :
              ((BasisKind.punitK.declsA (md := .anon)).reverse.find?
                (·.name == punitUnitName)).isSome = true := by
            rw [List.find?_isSome]
            exact ⟨punitUnitA, hmemU, by decide⟩
          cases hfU : (BasisKind.punitK.declsA (md := .anon)).reverse.find?
              (·.name == punitUnitName) with
          | some _ => rfl
          | none => rw [hfU] at hfindU; exact nomatch hfindU
        · exact nomatch h2
        · exact nomatch h3
      | emptyK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2
        · obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj h1; exact nomatch heta
        · exact nomatch h2
      | falseK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2
        · obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj h1; exact nomatch heta
        · exact nomatch h2
      | quotK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3 | h4 | h5
        · obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj h1; exact nomatch heta
        · exact nomatch h2
        · exact nomatch h3
        · exact nomatch h4
        · exact nomatch h5
    · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hex.etaClosed T kc cvT caps hold heta hctor)
      rw [hfind_old kc ci hci]; rfl
  · intro T kc cvT cvc caps nP nF hT heta hctor hkc
    rcases hcases hT with ⟨hmemT, hnameT⟩ | holdT
    · cases kind with
      | eqK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmemT
        rcases hmemT with h1 | h2 | h3
        · obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj h1; exact nomatch heta
        · exact nomatch h2
        · exact nomatch h3
      | natK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmemT
        rcases hmemT with h1 | h2 | h3 | h4
        · obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj h1; exact nomatch heta
        · exact nomatch h2
        · exact nomatch h3
        · exact nomatch h4
      | punitK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmemT
        rcases hmemT with h1 | h2 | h3
        · obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj h1
          obtain rfl : kc = punitUnitName := (Option.some.inj hctor).symm
          have hTname : T = punitName := hnameT.symm
          subst hTname
          rcases hcases hkc with ⟨hmemC, _⟩ | holdC
          · simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmemC
            rcases hmemC with h1' | h2' | h3'
            · exact nomatch h1'
            · obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj h2'
              exact ⟨[], rfl⟩
            · exact nomatch h3'
          · have hfrU : env.find? punitUnitName = none :=
              hfr punitUnitA (by simp [BasisKind.declsA])
            rw [hfrU] at holdC
            exact nomatch holdC
        · exact nomatch h2
        · exact nomatch h3
      | emptyK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmemT
        rcases hmemT with h1 | h2
        · obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj h1; exact nomatch heta
        · exact nomatch h2
      | falseK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmemT
        rcases hmemT with h1 | h2
        · obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj h1; exact nomatch heta
        · exact nomatch h2
      | quotK =>
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmemT
        rcases hmemT with h1 | h2 | h3 | h4 | h5
        · obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj h1; exact nomatch heta
        · exact nomatch h2
        · exact nomatch h3
        · exact nomatch h4
        · exact nomatch h5
    · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hex.etaClosed T kc cvT caps holdT heta hctor)
      rcases hcases hkc with ⟨hmemC, hnameC⟩ | holdC
      · have hfrC := hfr (.ctorInfo cvc nP nF) hmemC
        rw [hnameC, hci] at hfrC
        exact nomatch hfrC
      · exact hex.etaCtorShape T kc cvT cvc caps nP nF holdT heta hctor holdC

private theorem declCtorRunJ_lpsNodup {J : Judgements .anon} {env₀ env : Env .anon}
    {T : Key .anon} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {cvC : ConstantVal .anon} {nF : Nat}
    {cvTa cvCa : ConstantVal .anon} {sorts : List Level}
    (h : DeclCtorRunJ J env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts) :
    cvCa.levelParams.Nodup := by
  obtain ⟨⟨_, ⟨_, _, _, hnd, _⟩, rfl⟩, _⟩ := h
  exact nodup_of_levelParam_nodup hnd

private theorem declCtorRunJ_name_lps {J : Judgements .anon} {env₀ env : Env .anon}
    {T : Key .anon} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {cvC : ConstantVal .anon} {nF : Nat}
    {cvTa cvCa : ConstantVal .anon} {sorts : List Level}
    (h : DeclCtorRunJ J env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts) :
    cvCa.name = cvC.name ∧ cvCa.levelParams = cvC.levelParams := by
  obtain ⟨⟨_, _, rfl⟩, _⟩ := h
  exact ⟨rfl, rfl⟩

private theorem declCtorRunJ_zeroIdx_shape {J : Judgements .anon} {env₀ env : Env .anon}
    {T : Key .anon} {lps : List LevelParam} {nP : Nat} {resSort : Level}
    {isProp large : Bool} {cvC : ConstantVal .anon} {nF : Nat}
    {cvTa cvCa : ConstantVal .anon} {sorts : List Level}
    (hlpsEq : cvC.levelParams = lps)
    (h : DeclCtorRunJ J env₀ env T lps nP 0 resSort isProp large cvC nF cvTa cvCa sorts) :
    ∃ cbs, cvCa.type.stripPis (nP + nF) = some (cbs,
      Expr.mkAppN (.const T (cvCa.levelParams.map .param)) (Ix.Kernel.structPsAt nF nP)) := by
  have hlpsCa : cvCa.levelParams = lps := (declCtorRunJ_name_lps h).2.trans hlpsEq
  obtain ⟨_, ⟨cbs, cbody, hstrip, hres⟩, _⟩ := h
  simp only [Ix.Kernel.structCtorResidOk, Bool.and_eq_true, beq_iff_eq] at hres
  obtain ⟨es, hes, hesl⟩ := Ix.Kernel.residual_shape hres.1.1 hres.2 hres.1.2
  have hesNil : es = [] := List.eq_nil_of_length_eq_zero hesl
  subst hesNil
  rw [List.append_nil] at hes
  rw [← hlpsCa] at hes
  rw [hes] at hstrip
  exact ⟨cbs, hstrip⟩

/-- Preservation across uniform family steps `BlockRouteJ`. -/
theorem UniformEtaExtra.of_blockRouteJ {env env₂ : Env .anon}
    {block : List (ConstantInfo .anon)} {nP : Nat}
    (hex : UniformEtaExtra env) (hroute : BlockRouteJ rulesJ env block nP env₂) :
    UniformEtaExtra env₂ := by
  have hdecomp := blockRouteJ_decomp hroute
  obtain ⟨p₀, hp, hctorsNd, hmemsNd, ops, _, _, _, _, _, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes,
    rd, Ms, kinds, nfs, pos, st, isorts, out, out', hInd, hpc, hCtors, _, _, _, _, _, _, hRec, hSt,
    _, hTbl, _⟩ := hroute
  subst hpc
  have hshapeOk := blockShape?_inv (blockParts?_inv hp)
  obtain ⟨rfl, ⟨s0, ss, hp₁⟩, hnT, hfT⟩ := blockIndsRunJ_freshAt hInd
  have hmembers : (p₀.complete p₁).members = p₀.members := by rw [hp₁]; rfl
  have hp₁_members : p₁.members = p₀.members := by rw [hp₁]; rfl
  have hp₁_lps : (p₀.complete p₁).lps = p₀.lps := by rw [hp₁]; rfl
  obtain ⟨hnC, hfC⟩ := blockCtorsRunJ_freshAt hCtors
  obtain ⟨AI, hAI, hAIn, hAIm⟩ := consBlockInds_added_names p₁ isRec cvTas 0
  obtain ⟨AC, hAC, hACn, hACm⟩ := consBlockCtors_added_names (p₀.complete p₁).nP ctorsAs
  obtain ⟨AR, hAR, hARn, hARm⟩ := consBlockRecsT_added_names
    (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)).find?
    (·.constsResolve (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)))
    (p₀.complete p₁).toBlockShape 0 out'
  rw [hAR, hAC, hAI env] at hTbl
  obtain ⟨AT, rfl, _, hATfr, hATm⟩ := checkBlockTables_added_nodup hTbl
  have hfind_env : ∀ k ci, env.find? k = some ci →
      (⟨AT ++ (AR ++ (AC ++ (AI ++ env.consts)))⟩ : Env .anon).find? k = some ci := by
    intro k ci hf
    obtain ⟨new, heqNew, _, hfrNew, _⟩ := hdecomp
    have hsame : new = AT ++ (AR ++ (AC ++ AI)) := by
      have h1 : (⟨AT ++ (AR ++ (AC ++ (AI ++ env.consts)))⟩ : Env .anon).consts =
          (⟨new ++ env.consts⟩ : Env .anon).consts := congrArg Env.consts heqNew
      have h2 : (AT ++ (AR ++ (AC ++ AI))) ++ env.consts = new ++ env.consts := by
        simpa [List.append_assoc] using h1
      exact (List.append_cancel_right h2).symm
    have hfrAll : ∀ x ∈ AT ++ (AR ++ (AC ++ AI)), env.find? x.name = none := hsame ▸ hfrNew
    have hnone : (AT ++ (AR ++ (AC ++ AI))).find? (·.name == k) = none := by
      rw [List.find?_eq_none]
      intro x hx heq
      have h1 := hfrAll x hx
      rw [beq_iff_eq.mp heq, hf] at h1
      exact nomatch h1
    have hrew : AT ++ (AR ++ (AC ++ (AI ++ env.consts))) =
        (AT ++ (AR ++ (AC ++ AI))) ++ env.consts := by simp [List.append_assoc]
    unfold Env.find?
    rw [hrew, List.find?_append, hnone]
    exact hf
  have hind_cases : ∀ T cvT caps,
      (⟨AT ++ (AR ++ (AC ++ (AI ++ env.consts)))⟩ : Env .anon).find? T = some (.indInfo cvT caps) →
      (∃ i, ∃ hi : i < cvTas.length, cvTas[i]'hi = cvT ∧ caps = blockCapsAt p₁ i isRec ∧ cvT.name = T) ∨
      env.find? T = some (.indInfo cvT caps) := by
    intro T cvT caps hf
    have hrew : AT ++ (AR ++ (AC ++ (AI ++ env.consts))) =
        (AT ++ (AR ++ (AC ++ AI))) ++ env.consts := by simp [List.append_assoc]
    unfold Env.find? at hf
    rw [hrew, List.find?_append] at hf
    cases ha : (AT ++ (AR ++ (AC ++ AI))).find? (·.name == T) with
    | none => rw [ha] at hf; exact Or.inr hf
    | some ci =>
      rw [ha] at hf
      obtain rfl := Option.some.inj hf
      have hmem := List.mem_of_find?_eq_some ha
      have hbeq : (ConstantInfo.name (.indInfo cvT caps) == T) = true :=
        List.find?_some (p := fun y : ConstantInfo .anon => y.name == T) ha
      have hname : cvT.name = T := beq_iff_eq.mp hbeq
      rcases List.mem_append.mp hmem with hT | h1
      · obtain ⟨_, _, ⟨tbl, hEq⟩, _⟩ := hATm _ hT; exact nomatch hEq
      rcases List.mem_append.mp h1 with hR | h2
      · obtain ⟨_, _, _, _, _, hEq⟩ := hARm _ hR; exact nomatch hEq
      rcases List.mem_append.mp h2 with hC | hI
      · obtain ⟨_, _, _, _, hEq⟩ := hACm _ hC; exact nomatch hEq
      · obtain ⟨added', heq', hidx⟩ :=
          (by
            suffices ∀ (cvs : List (ConstantVal .anon)) (base : Nat),
              ∃ ad : List (ConstantInfo .anon),
                (∀ e : Env .anon, consBlockInds p₁ isRec cvs base e = ⟨ad ++ e.consts⟩) ∧
                ∀ x ∈ ad, ∃ j, ∃ hj : j < cvs.length,
                  x = .indInfo (cvs[j]'hj) (blockCapsAt p₁ (base + j) isRec) from
              this cvTas 0
            intro cvs
            induction cvs with
            | nil => intro base; exact ⟨[], fun _ => rfl, fun _ h => nomatch h⟩
            | cons cv rest ih =>
              intro base
              obtain ⟨ad, had, hmem'⟩ := ih (base + 1)
              refine ⟨ad ++ [.indInfo cv (blockCapsAt p₁ base isRec)],
                fun e => by simp [consBlockInds, had, List.append_assoc], fun x hx => ?_⟩
              rcases List.mem_append.mp hx with h1 | h2
              · obtain ⟨j, hj, rfl⟩ := hmem' x h1
                exact ⟨j + 1, Nat.succ_lt_succ hj, by simp [Nat.add_assoc, Nat.add_comm 1 j]⟩
              · rw [List.mem_singleton] at h2
                exact ⟨0, Nat.zero_lt_succ _, by simpa using h2⟩)
        have hAIeq : AI = added' := by
          have h1 := congrArg Env.consts ((hAI env).symm.trans (heq' env))
          exact List.append_cancel_right h1
        rw [hAIeq] at hI
        obtain ⟨j, hj, hEq⟩ := hidx _ hI
        obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj hEq
        exact Or.inl ⟨j, hj, rfl, by simp, hname⟩
  have hctor_cases : ∀ kc cvc nP' nF',
      (⟨AT ++ (AR ++ (AC ++ (AI ++ env.consts)))⟩ : Env .anon).find? kc = some (.ctorInfo cvc nP' nF') →
      (∃ (i : Nat) (cs : List (ConstantVal .anon × Nat)),
        ctorsAs[i]? = some cs ∧ (cvc, nF') ∈ cs ∧ nP' = (p₀.complete p₁).nP ∧ cvc.name = kc) ∨
      env.find? kc = some (.ctorInfo cvc nP' nF') := by
    intro kc cvc nP' nF' hf
    have hrew : AT ++ (AR ++ (AC ++ (AI ++ env.consts))) =
        (AT ++ (AR ++ (AC ++ AI))) ++ env.consts := by simp [List.append_assoc]
    unfold Env.find? at hf
    rw [hrew, List.find?_append] at hf
    cases ha : (AT ++ (AR ++ (AC ++ AI))).find? (·.name == kc) with
    | none => rw [ha] at hf; exact Or.inr hf
    | some ci =>
      rw [ha] at hf
      obtain rfl := Option.some.inj hf
      have hmem := List.mem_of_find?_eq_some ha
      have hbeq : (ConstantInfo.name (.ctorInfo cvc nP' nF') == kc) = true :=
        List.find?_some (p := fun y : ConstantInfo .anon => y.name == kc) ha
      have hname : cvc.name = kc := beq_iff_eq.mp hbeq
      rcases List.mem_append.mp hmem with hT | h1
      · obtain ⟨_, _, ⟨tbl, hEq⟩, _⟩ := hATm _ hT; exact nomatch hEq
      rcases List.mem_append.mp h1 with hR | h2
      · obtain ⟨_, _, _, _, _, hEq⟩ := hARm _ hR; exact nomatch hEq
      rcases List.mem_append.mp h2 with hC | hI
      · obtain ⟨cs, hcs, x, hx, hEq⟩ := hACm _ hC
        obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hEq
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hcs
        exact Or.inl ⟨i, cs, hi, hx, rfl, hname⟩
      · obtain ⟨_, _, _, hEq⟩ := hAIm _ hI; exact nomatch hEq
  have hctors_len : ctorsAs.length = ((p₀.complete p₁).members.zip cvTas).length := hCtors.1
  have hcvTas_len : cvTas.length = p₀.members.length := by
    have h1 := congrArg List.length hnT; simpa using h1
  have hzip_len : ((p₀.complete p₁).members.zip cvTas).length = p₀.members.length := by
    rw [List.length_zip, hmembers, hcvTas_len, Nat.min_self]
  refine ⟨?_, ?_, ?_⟩
  · intro kc cvc nP' nF' hf
    rcases hctor_cases kc cvc nP' nF' hf with ⟨i, cs, hcs, hmem, _, _⟩ | hold
    · have hi : i < ((p₀.complete p₁).members.zip cvTas).length := by
        rw [← hctors_len]; exact (List.getElem?_eq_some_iff.mp hcs).1
      obtain ⟨cs', sortss, hcs', _, hrun⟩ := hCtors.2.2 i _ (List.getElem?_eq_getElem hi)
      obtain rfl : cs' = cs := Option.some.inj (hcs'.symm.trans hcs)
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
      have hjl : j < ((p₀.complete p₁).members.zip cvTas)[i].1.ctors.length := by
        rw [← hrun.1]; exact (List.getElem?_eq_some_iff.mp hj).1
      obtain ⟨_, sorts, _, hsum⟩ := hrun.2.2 j _ (cvc, nF') (List.getElem?_eq_getElem hjl) hj
      exact declCtorRunJ_lpsNodup hsum
    · exact hex.ctorLpsNodup kc cvc nP' nF' hold
  · intro T kc cvT caps hT heta hctor
    rcases hind_cases T cvT caps hT with ⟨i, hi, rfl, rfl, hTname⟩ | hold
    · have hiM : i < p₁.members.length := by rw [hp₁_members, ← hcvTas_len]; exact hi
      have hgetD : p₁.members.getD i default = p₁.members[i]'hiM := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiM]
      unfold blockCapsAt at heta hctor
      rw [hgetD] at heta hctor
      cases hcs : (p₁.members[i]'hiM).ctors with
      | nil => rw [hcs] at heta; simp at heta
      | cons c rest =>
        cases rest with
        | cons _ _ => rw [hcs] at heta; simp at heta
        | nil =>
          rw [hcs] at hctor
          dsimp only at hctor
          obtain rfl := Option.some.inj hctor
          have hiZ : i < ((p₀.complete p₁).members.zip cvTas).length := by
            rw [hzip_len, ← hcvTas_len]; exact hi
          obtain ⟨csA, sortss, hcsA, _, hrun⟩ := hCtors.2.2 i _ (List.getElem?_eq_getElem hiZ)
          have hmsEq : ((p₀.complete p₁).members.zip cvTas)[i].1 = p₁.members[i]'hiM := by
            simp only [List.getElem_zip]
            have h2 : (p₀.complete p₁).members = p₁.members := hmembers.trans hp₁_members.symm
            cases h2; rfl
          have hc0 : ((p₀.complete p₁).members.zip cvTas)[i].1.ctors[0]? = some c := by
            rw [hmsEq, hcs]; rfl
          have h0lt : 0 < csA.length := by rw [hrun.1, hmsEq, hcs]; exact Nat.zero_lt_succ 0
          let cA := csA[0]'h0lt
          have hcA0 : csA[0]? = some cA := List.getElem?_eq_getElem h0lt
          obtain ⟨_, _, _, hsum⟩ := hrun.2.2 0 c cA hc0 hcA0
          have hcAname : cA.1.name = c.1.name := (declCtorRunJ_name_lps hsum).1
          have hcAmem : cA ∈ csA := List.mem_of_getElem? hcA0
          have hcsAmem : csA ∈ ctorsAs := List.mem_of_getElem? hcsA
          have hciAC : cA.1.name ∈ AC.map (·.name) := by
            rw [hACn, List.mem_reverse, List.mem_flatten]
            exact ⟨csA.map (·.1.name), List.mem_map_of_mem hcsAmem, List.mem_map_of_mem hcAmem⟩
          obtain ⟨ci, hci, hcin⟩ := List.mem_map.mp hciAC
          have hmemAll : ci ∈ AT ++ (AR ++ (AC ++ (AI ++ env.consts))) :=
            List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hci))
          unfold Env.find?
          rw [List.find?_isSome]
          exact ⟨ci, hmemAll, beq_iff_eq.mpr (hcin.trans hcAname)⟩
    · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hex.etaClosed T kc cvT caps hold heta hctor)
      rw [hfind_env kc ci hci]; rfl
  · intro T kc cvT cvc caps nP' nF' hT heta hctor hkc
    rcases hind_cases T cvT caps hT with ⟨i, hi, rfl, rfl, hTname⟩ | holdT
    · have hiM : i < p₁.members.length := by rw [hp₁_members, ← hcvTas_len]; exact hi
      have hgetD : p₁.members.getD i default = p₁.members[i]'hiM := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiM]
      unfold blockCapsAt at heta hctor
      rw [hgetD] at heta hctor
      cases hcs : (p₁.members[i]'hiM).ctors with
      | nil => rw [hcs] at heta; simp at heta
      | cons c rest =>
        cases rest with
        | cons _ _ => rw [hcs] at heta; simp at heta
        | nil =>
          rw [hcs] at heta hctor
          dsimp only at heta hctor
          obtain rfl := Option.some.inj hctor
          have hnIdx0 : (p₁.members[i]'hiM).nIdx = 0 := by
            simp only [Bool.and_eq_true, beq_iff_eq] at heta
            exact heta.1.1
          rcases hctor_cases c.1.name cvc nP' nF' hkc with ⟨j, cs, hcsJ, hmemJ, rfl, hcvcName⟩ | holdC
          · have hjZ : j < ((p₀.complete p₁).members.zip cvTas).length := by
              rw [← hctors_len]; exact (List.getElem?_eq_some_iff.mp hcsJ).1
            obtain ⟨csJ', sortssJ, hcsJ', _, hrunJ⟩ := hCtors.2.2 j _ (List.getElem?_eq_getElem hjZ)
            obtain rfl : csJ' = cs := Option.some.inj (hcsJ'.symm.trans hcsJ)
            obtain ⟨idx, hidx⟩ := List.getElem?_of_mem hmemJ
            have hidxL : idx < ((p₀.complete p₁).members.zip cvTas)[j].1.ctors.length := by
              rw [← hrunJ.1]; exact (List.getElem?_eq_some_iff.mp hidx).1
            obtain ⟨hnFeq, sortsJ, _, hsumJ⟩ := hrunJ.2.2 idx _ (cvc, nF') (List.getElem?_eq_getElem hidxL) hidx
            have hcJname : (((p₀.complete p₁).members.zip cvTas)[j].1.ctors[idx]'hidxL).1.name = c.1.name :=
              (declCtorRunJ_name_lps hsumJ).1.symm.trans hcvcName
            have hgetElem_p₁ : ∀ (k : Nat) (hk0 : k < p₀.members.length) (hk1 : k < p₁.members.length),
                p₀.members[k]'hk0 = p₁.members[k]'hk1 := by
              intro k hk0 hk1
              exact Option.some.inj (by
                rw [← List.getElem?_eq_getElem hk0, ← List.getElem?_eq_getElem hk1, hp₁_members])
            have hgetElem_zip : ∀ (k : Nat) (hk0 : k < p₀.members.length)
                (hkz : k < ((p₀.complete p₁).members.zip cvTas).length),
                (((p₀.complete p₁).members.zip cvTas)[k]'hkz).1 = p₀.members[k]'hk0 := by
              intro k hk0 hkz
              simp only [List.getElem_zip]
              exact Option.some.inj (by
                rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem hk0, hmembers])
            have hji : j = i := by
              by_contra hne
              have hiP : i < p₀.members.length := by omega
              have hjP : j < p₀.members.length := by omega
              have hmemI : c.1.name ∈ (p₀.members[i]'hiP).ctors.map (·.1.name) := by
                rw [hgetElem_p₁ i hiP hiM, hcs]; simp
              have hmemJ' : c.1.name ∈ (p₀.members[j]'hjP).ctors.map (·.1.name) := by
                rw [← hcJname]
                refine List.mem_map.mpr ⟨_, ?_, rfl⟩
                rw [← hgetElem_zip j hjP hjZ]; exact List.getElem_mem hidxL
              have hflat : (p₀.members.map (fun m => m.ctors.map (·.1.name))).flatten.Nodup := by
                have : (p₀.members.map (fun m => m.ctors.map (·.1.name))).flatten =
                    p₀.allCtors.map (·.1.name) := by
                  simp [BlockShape.allCtors, List.map_flatten, List.map_map, Function.comp_def]
                rw [this]; exact hctorsNd
              have hdisj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hflat).2
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · have h := hdisj j i (by simpa using hjP) (by simpa using hiP) hlt
                exact h (by simpa using hmemJ') (by simpa using hmemI)
              · have h := hdisj i j (by simpa using hiP) (by simpa using hjP) hgt
                exact h (by simpa using hmemI) (by simpa using hmemJ')
            subst hji
            have hjP : j < p₀.members.length := by omega
            have hmsEq : ((p₀.complete p₁).members.zip cvTas)[j].1 = p₁.members[j]'hiM :=
              (hgetElem_zip j hjP hjZ).trans (hgetElem_p₁ j hjP hiM)
            have hTms : (p₁.members[j]'hiM).cvT.name = T := by
              have h1 := congrArg (fun l => l[j]?) hnT
              simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
                List.getElem?_eq_getElem hjP] at h1
              have h2 : (p₀.members[j]'hjP).cvT.name = (p₁.members[j]'hiM).cvT.name :=
                congrArg (fun m => m.cvT.name) (hgetElem_p₁ j hjP hiM)
              have h3 : cvTas[j].name = (p₀.members[j]'hjP).cvT.name := Option.some.inj h1
              rw [← h2, ← h3]
              exact hTname
            have hcLps : (((p₀.complete p₁).members.zip cvTas)[j].1.ctors[idx]'hidxL).1.levelParams =
                (p₀.complete p₁).lps := by
              have hmemAll : ((p₀.complete p₁).members.zip cvTas)[j].1.ctors[idx]'hidxL ∈
                  p₀.toBlockShape.allCtors := by
                unfold BlockShape.allCtors
                rw [List.mem_flatten]
                exact ⟨(p₀.members[j]'hjP).ctors,
                  List.mem_map_of_mem (List.getElem_mem hjP),
                  by rw [← hgetElem_zip j hjP hjZ]; exact List.getElem_mem hidxL⟩
              exact (hshapeOk.2.2.2.2.2.1 _ hmemAll).1.trans hp₁_lps.symm
            have hTzip : (((p₀.complete p₁).members.zip cvTas)[j].1).cvT.name = T := by
              rw [hmsEq, hTms]
            have hnIdxZip : (((p₀.complete p₁).members.zip cvTas)[j].1).nIdx = 0 := by
              rw [hmsEq, hnIdx0]
            have hnF : (((p₀.complete p₁).members.zip cvTas)[j].1.ctors[idx]'hidxL).2 = nF' :=
              hnFeq.symm
            rw [hTzip, hnIdxZip, hnF] at hsumJ
            exact declCtorRunJ_zeroIdx_shape hcLps hsumJ
          · have hiZ : i < ((p₀.complete p₁).members.zip cvTas).length := by
              rw [hzip_len, ← hcvTas_len]; exact hi
            obtain ⟨csA, _, hcsA, _, hrun⟩ := hCtors.2.2 i _ (List.getElem?_eq_getElem hiZ)
            have hmsEq : ((p₀.complete p₁).members.zip cvTas)[i].1 = p₁.members[i]'hiM := by
              simp only [List.getElem_zip]
              have h2 : (p₀.complete p₁).members = p₁.members := hmembers.trans hp₁_members.symm
              cases h2; rfl
            have hc0 : ((p₀.complete p₁).members.zip cvTas)[i].1.ctors[0]? = some c := by
              rw [hmsEq, hcs]; rfl
            have h0lt : 0 < csA.length := by rw [hrun.1, hmsEq, hcs]; exact Nat.zero_lt_succ 0
            let cA := csA[0]'h0lt
            have hcA0 : csA[0]? = some cA := List.getElem?_eq_getElem h0lt
            obtain ⟨_, _, _, hsum⟩ := hrun.2.2 0 c cA hc0 hcA0
            have hcAname : cA.1.name = c.1.name := (declCtorRunJ_name_lps hsum).1
            have hfr1 := (hfC csA (List.mem_of_getElem? hcsA) cA (List.mem_of_getElem? hcA0)).1
            rw [hcAname] at hfr1
            have hfr0 := find?_none_consBlockIndsAt hfr1
            rw [hfr0] at holdC
            exact nomatch holdC
    · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hex.etaClosed T kc cvT caps holdT heta hctor)
      rcases hctor_cases kc cvc nP' nF' hkc with ⟨i, cs, hcs, hmem, _, hname⟩ | holdC
      · have hfr1 := (hfC cs (List.mem_of_getElem? hcs) (cvc, nF') hmem).1
        rw [hname] at hfr1
        have hfr0 := find?_none_consBlockIndsAt hfr1
        rw [hfr0] at hci
        exact nomatch hci
      · exact hex.etaCtorShape T kc cvT cvc caps nP' nF' holdT heta hctor holdC

/-- Preservation across plain declaration steps `DeclRunJ rulesJ (BlockRouteJ rulesJ env)`. -/
theorem UniformEtaExtra.of_declRunJ {env env₂ : Env .anon} {d : Declaration .anon}
    (hex : UniformEtaExtra env) (h : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂) :
    UniformEtaExtra env₂ := by
  cases d with
  | defnDecl cv val hint =>
    obtain ⟨type', val', hcv, _, rfl, _, _⟩ := h
    have hfr : env.find? cv.name = none := Option.isNone_iff_eq_none.mp hcv.1
    exact hex.of_fresh_nonIndCtor (added := [.defnInfo { cv with type := type' } val' hint])
      (fun ci hci => by rw [List.mem_singleton] at hci; subst hci; exact hfr)
      (fun ci hci => by
        rw [List.mem_singleton] at hci; subst hci
        exact ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩)
  | thmDecl cv val =>
    obtain ⟨type', val', hcv, _, _, rfl⟩ := h
    have hfr : env.find? cv.name = none := Option.isNone_iff_eq_none.mp hcv.1
    exact hex.of_fresh_nonIndCtor (added := [.thmInfo { cv with type := type' } (rulesJ.thmValue val val')])
      (fun ci hci => by rw [List.mem_singleton] at hci; subst hci; exact hfr)
      (fun ci hci => by
        rw [List.mem_singleton] at hci; subst hci
        exact ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩)
  | opaqueDecl cv val =>
    obtain ⟨type', _, hcv, _, rfl⟩ := h
    have hfr : env.find? cv.name = none := Option.isNone_iff_eq_none.mp hcv.1
    exact hex.of_fresh_nonIndCtor (added := [.axiomInfo { cv with type := type' }])
      (fun ci hci => by rw [List.mem_singleton] at hci; subst hci; exact hfr)
      (fun ci hci => by
        rw [List.mem_singleton] at hci; subst hci
        exact ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩)
  | axiomDecl cv =>
    rcases h with ⟨_, rfl⟩ | ⟨type', hcv, hbranch⟩
    · exact hex
    · rcases hbranch with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · have hfr : env.find? cv.name = none := Option.isNone_iff_eq_none.mp hcv.1
        exact hex.of_fresh_nonIndCtor (added := [.axiomInfo { cv with type := type' }])
          (fun ci hci => by rw [List.mem_singleton] at hci; subst hci; exact hfr)
          (fun ci hci => by
            rw [List.mem_singleton] at hci; subst hci
            exact ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩)
      · exact hex
  | basisDecl kind => exact hex.of_declBasisRun h
  | indDecl block nP =>
    simp only [DeclRunJ] at h
    cases hpin : basisPinHit block with
    | some kind => rw [hpin] at h; exact hex.of_declBasisRun h
    | none => rw [hpin] at h; exact hex.of_blockRouteJ h
  | quotDecl k _ =>
    cases k with
    | type => exact hex.of_declBasisRun h
    | ctor | lift | ind | sound => subst h; exact hex

/-- Preservation across multi-declaration folds `DeclsRunJ rulesJ (BlockRouteJ rulesJ)`. -/
theorem UniformEtaExtra.of_declsRunJ {env env₂ : Env .anon} {ds : List (Declaration .anon)}
    (hex : UniformEtaExtra env) (h : DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds env₂) :
    UniformEtaExtra env₂ := by
  induction h with
  | nil => exact hex
  | cons h1 _ ih => exact ih (hex.of_declRunJ h1)

/-! ## Section 3: `Decl.AuxRootSynced` preservation across uniform kernel steps -/

private theorem isBaseKey_of_nonAuxKey' {k : Key .anon} (h : Decl.NonAuxKey k) :
    Decl.isBaseKey k = true := by
  cases k with
  | id _ => rfl
  | role _ => rfl
  | aux b s => exact absurd rfl (h b s)

private theorem isBaseKey_of_declNonAux_axiom' {cv : ConstantVal .anon}
    (hna : Decl.DeclNonAux (.axiomDecl cv)) : Decl.isBaseKey cv.name = true := by
  by_cases hskip : cv.name = Ix.Kernel.quotSoundName ∨ IxVM.Consistency.inertKey cv.name = true
  · rcases hskip with heq | hinert
    · rw [heq]; rfl
    · cases hname : cv.name with
      | role _ => rfl
      | id _ => rw [hname] at hinert; exact nomatch hinert
      | aux _ _ => rw [hname] at hinert; exact nomatch hinert
  · have hmem : ConstantInfo.axiomInfo cv ∈ IxVM.Consistency.installs (.axiomDecl cv) := by
      simp [IxVM.Consistency.installs, hskip]
    exact isBaseKey_of_nonAuxKey' (hna.1 (.axiomInfo cv) hmem).1

/-- `Decl.AuxRootSynced` is preserved across `DeclBasisRun` for every pinned basis kind. -/
theorem auxRootSynced_of_declBasisRun {env env₂ : Env .anon} {kind : BasisKind}
    (haux : Decl.AuxRootSynced env) (h : DeclBasisRun env kind env₂) :
    Decl.AuxRootSynced env₂ := by
  obtain ⟨_, hrun⟩ := h
  obtain ⟨rfl, _⟩ := basisInstallRun_eq_append hrun
  refine haux.of_prepend fun ci hci => ?_
  have hna : Decl.NonAuxKey ci.name :=
    (Decl.basisDeclsA_nonAux kind ci (List.mem_reverse.mp hci)).1
  rw [Decl.base_of_isBaseKey (isBaseKey_of_nonAuxKey' hna)]
  exact Decl.env_find?_isSome_of_mem_prefix hci

/-- `Decl.AuxRootSynced` is preserved across uniform inductive block routes `BlockRouteJ`. -/
theorem auxRootSynced_of_blockRouteJ {env env₂ : Env .anon}
    {block : List (ConstantInfo .anon)} {nP : Nat}
    (haux : Decl.AuxRootSynced env)
    (hnames : ∀ ci ∈ block, Decl.NonAuxKey ci.name)
    (hroute : BlockRouteJ rulesJ env block nP env₂) :
    Decl.AuxRootSynced env₂ := by
  obtain ⟨p₀, hp, _, _, _, _, _, _, _, _, isRec, _, cvTas, p₁, p, ctorsAs, sortsss, _, _, _, _, _, _, _, _, _,
    out, out', hInd, hpc, hCtors, _, _, _, _, _, _, _, hSt, _, hTbl, _⟩ := hroute
  subst hpc
  obtain ⟨rfl, ⟨_, _, hp₁⟩, hnT, _⟩ := blockIndsRunJ_freshAt hInd
  have hmembers : (p₀.complete p₁).members = p₀.members := by rw [hp₁]; rfl
  obtain ⟨hnC, _⟩ := blockCtorsRunJ_freshAt hCtors
  have hnR := storedRecsRun_name_mem hSt
  obtain ⟨AI, hAI, hAIn, hAIm⟩ := consBlockInds_added_names p₁ isRec cvTas 0
  obtain ⟨AC, hAC, _, hACm⟩ := consBlockCtors_added_names (p₀.complete p₁).nP ctorsAs
  obtain ⟨AR, hAR, _, hARm⟩ := consBlockRecsT_added_names
    (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)).find?
    (·.constsResolve (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)))
    (p₀.complete p₁).toBlockShape 0 out'
  rw [hAR, hAC, hAI env] at hTbl
  obtain ⟨AT, rfl, _, _, hATm⟩ := checkBlockTables_added_nodup hTbl
  have hrew : AT ++ (AR ++ (AC ++ (AI ++ env.consts))) =
      (AT ++ (AR ++ (AC ++ AI))) ++ env.consts := by simp [List.append_assoc]
  rw [hrew]
  refine haux.of_prepend fun ci hci => ?_
  rcases List.mem_append.mp hci with hT | h1
  · obtain ⟨e, he, _, hname⟩ := hATm ci hT
    have hms : e.1 ∈ p₀.members := by
      have := (List.of_mem_zip he).1
      rwa [hmembers] at this
    obtain ⟨caps₀, hm₀⟩ := blockParts?_member_mem hp e.1 hms
    have hnaT : Decl.NonAuxKey e.1.cvT.name := hnames (.indInfo e.1.cvT caps₀) hm₀
    have hbase : ci.name.base = e.1.cvT.name := by
      rw [hname]
      show e.1.cvT.name.base = e.1.cvT.name
      exact Decl.base_of_isBaseKey (isBaseKey_of_nonAuxKey' hnaT)
    have hmemAI : e.1.cvT.name ∈ AI.map (·.name) := by
      rw [hAIn, List.mem_reverse, hnT]
      exact List.mem_map_of_mem hms
    obtain ⟨ciT, hciT, hciTname⟩ := List.mem_map.mp hmemAI
    rw [hbase, ← hciTname]
    exact Decl.env_find?_isSome_of_mem_prefix
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hciT)))
  · have hna : Decl.NonAuxKey ci.name := by
      rcases List.mem_append.mp h1 with hR | h2
      · obtain ⟨o, ho, _, _, _, rfl⟩ := hARm ci hR
        obtain ⟨c₀, hc₀, hn₀⟩ := hnR o ho
        change Decl.NonAuxKey o.1.name
        rw [← hn₀]
        exact hnames c₀ hc₀
      rcases List.mem_append.mp h2 with hC | hI
      · obtain ⟨cs, hcs, x, hx, rfl⟩ := hACm ci hC
        have hxn : (x.1.name, x.2) ∈ cs.map (fun cA => (cA.1.name, cA.2)) :=
          List.mem_map_of_mem hx
        have hcsm : cs.map (fun cA => (cA.1.name, cA.2)) ∈
            ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2))) := List.mem_map_of_mem hcs
        rw [hnC] at hcsm
        obtain ⟨mc, hmc, hmce⟩ := List.mem_map.mp hcsm
        rw [← hmce] at hxn
        obtain ⟨c', hc', hc'e⟩ := List.mem_map.mp hxn
        have hms : mc.1 ∈ p₀.members := by
          have := (List.of_mem_zip hmc).1; rwa [hmembers] at this
        obtain ⟨c₀, hc₀, hc₀n⟩ := blockParts?_ctor_mem hp mc.1 hms c' hc'
        have hxeq : c'.1.name = x.1.name := congrArg Prod.fst hc'e
        change Decl.NonAuxKey x.1.name
        rw [← hxeq, ← hc₀n]
        exact hnames c₀ hc₀
      · obtain ⟨cv, hcv, _, rfl⟩ := hAIm ci hI
        have hn : cv.name ∈ p₀.members.map (·.cvT.name) := by
          rw [← hnT]; exact List.mem_map_of_mem hcv
        obtain ⟨ms, hms, hmn⟩ := List.mem_map.mp hn
        obtain ⟨caps₀, hm₀⟩ := blockParts?_member_mem hp ms hms
        change Decl.NonAuxKey cv.name
        rw [← hmn]
        exact hnames (.indInfo ms.cvT caps₀) hm₀
    rw [Decl.base_of_isBaseKey (isBaseKey_of_nonAuxKey' hna)]
    exact Decl.env_find?_isSome_of_mem_prefix hci

/-- `Decl.AuxRootSynced` is preserved across plain declaration steps
`DeclRunJ rulesJ (BlockRouteJ rulesJ env)`. -/
theorem auxRootSynced_of_declRunJ {env env₂ : Env .anon} {d : Declaration .anon}
    (haux : Decl.AuxRootSynced env) (hna : Decl.DeclNonAux d)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂) :
    Decl.AuxRootSynced env₂ := by
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨type', value', _, -, rfl, -, -⟩ := hrun
    have hb : Decl.isBaseKey cv.name = true :=
      isBaseKey_of_nonAuxKey' (hna.1 (.defnInfo cv value hint) (List.mem_singleton.mpr rfl)).1
    exact haux.cons_of_root_stored (Or.inl (Decl.base_of_isBaseKey hb))
  | thmDecl cv value =>
    obtain ⟨type', value', _, -, -, rfl⟩ := hrun
    have hb : Decl.isBaseKey cv.name = true :=
      isBaseKey_of_nonAuxKey' (hna.1 (.thmInfo cv value) (List.mem_singleton.mpr rfl)).1
    exact haux.cons_of_root_stored (Or.inl (Decl.base_of_isBaseKey hb))
  | opaqueDecl cv value =>
    obtain ⟨type', value', _, -, rfl⟩ := hrun
    have hb : Decl.isBaseKey cv.name = true :=
      isBaseKey_of_nonAuxKey' (hna.1 (.axiomInfo cv) (List.mem_singleton.mpr rfl)).1
    exact haux.cons_of_root_stored (Or.inl (Decl.base_of_isBaseKey hb))
  | axiomDecl cv =>
    rcases hrun with ⟨_, rfl⟩ | ⟨type', _, hbranch⟩
    · exact haux
    · rcases hbranch with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · have hb : Decl.isBaseKey cv.name = true := isBaseKey_of_declNonAux_axiom' hna
        exact haux.cons_of_root_stored (Or.inl (Decl.base_of_isBaseKey hb))
      · exact haux
  | basisDecl kind => exact auxRootSynced_of_declBasisRun haux hrun
  | indDecl block nP =>
    simp only [DeclRunJ] at hrun
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at hrun
      exact auxRootSynced_of_declBasisRun haux hrun
    | none =>
      rw [hpin] at hrun
      have hnames : ∀ ci ∈ block, Decl.NonAuxKey ci.name := fun ci hci =>
        (hna.1 ci (by simp [IxVM.Consistency.installs, hpin, hci])).1
      exact auxRootSynced_of_blockRouteJ haux hnames hrun
  | quotDecl k _ =>
    cases k with
    | type => exact auxRootSynced_of_declBasisRun haux hrun
    | ctor | lift | ind | sound => subst hrun; exact haux

/-- `Decl.AuxRootSynced` is preserved across multi-declaration folds
`DeclsRunJ rulesJ (BlockRouteJ rulesJ)`. -/
theorem auxRootSynced_of_declsRunJ {env env₂ : Env .anon} {ds : List (Declaration .anon)}
    (haux : Decl.AuxRootSynced env) (hna : ∀ d ∈ ds, Decl.DeclNonAux d)
    (hrun : DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds env₂) :
    Decl.AuxRootSynced env₂ := by
  induction hrun with
  | nil => exact haux
  | cons h1 _ ih =>
    exact ih (auxRootSynced_of_declRunJ haux (hna _ List.mem_cons_self) h1)
      (fun d hd => hna d (List.mem_cons_of_mem _ hd))

/-- `Decl.AuxRootSynced` is preserved across twin recursor steps `DeclRecTwinRunJ`. -/
theorem auxRootSynced_of_declRecTwinRunJ {env env₂ : Env .anon}
    {block : List (ConstantInfo .anon)}
    (haux : Decl.AuxRootSynced env)
    (hnames : ∀ ci ∈ block, Decl.NonAuxKey ci.name)
    (h : DeclRecTwinRunJ rulesJ env block env₂) :
    Decl.AuxRootSynced env₂ := by
  obtain ⟨ws, f, _, hblk, rfl, _, _, _, hws⟩ := h
  have hrew : twinRecs ws ++ (twinModels ws ++ env.consts) =
      (twinRecs ws ++ twinModels ws) ++ env.consts := by simp [List.append_assoc]
  rw [hrew]
  refine haux.of_prepend fun ci hci => ?_
  rcases List.mem_append.mp hci with hR | hM
  · unfold twinRecs at hR
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hR
    obtain ⟨_, _, hcvEq⟩ := (hws w hw).1
    have hcvName : w.cvW'.name = w.cvW.name := by rw [hcvEq]
    have hmemBlk : ConstantInfo.recInfo w.cvW w.mI w.rP w.rulesW ∈ block := by
      rw [hblk]; exact List.mem_map_of_mem hw
    have hna : Decl.NonAuxKey w.cvW'.name := by
      rw [hcvName]; exact hnames _ hmemBlk
    change (Env.find? ⟨(twinRecs ws ++ twinModels ws) ++ env.consts⟩ w.cvW'.name.base).isSome = true
    rw [Decl.base_of_isBaseKey (isBaseKey_of_nonAuxKey' hna)]
    exact Decl.env_find?_isSome_of_mem_prefix (List.mem_append_left _ (List.mem_map_of_mem hw))
  · unfold twinModels at hM
    obtain ⟨w, hw, hwm⟩ := List.mem_filterMap.mp hM
    unfold TwinRecPart.modelInfo? at hwm
    cases hm : w.model? with
    | none => rw [hm] at hwm; exact nomatch hwm
    | some triple =>
      rcases triple with ⟨cvm, mval, hint⟩
      rw [hm] at hwm
      obtain rfl := Option.some.inj hwm
      obtain ⟨_, _, hcvEq⟩ := (hws w hw).1
      have hcvName : w.cvW'.name = w.cvW.name := by rw [hcvEq]
      have hmemBlk : ConstantInfo.recInfo w.cvW w.mI w.rP w.rulesW ∈ block := by
        rw [hblk]; exact List.mem_map_of_mem hw
      have hna : Decl.NonAuxKey w.cvW.name := hnames _ hmemBlk
      have hbase : (Ix.Kernel.auxKey w.cvW.name .model).base = w.cvW'.name := by
        show w.cvW.name.base = w.cvW'.name
        rw [Decl.base_of_isBaseKey (isBaseKey_of_nonAuxKey' hna), hcvName]
      change (Env.find? ⟨(twinRecs ws ++ twinModels ws) ++ env.consts⟩
        (Ix.Kernel.auxKey w.cvW.name .model).base).isSome = true
      rw [hbase]
      exact Decl.env_find?_isSome_of_mem_prefix (List.mem_append_left _ (List.mem_map_of_mem hw))

#guard_kernel_axioms IxVM_A.Ordinary.blockRouteJ_decomp [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.UniformEtaExtra.empty [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.UniformEtaExtra.etaStable [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.UniformEtaExtra.of_declRecTwinRunJ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.UniformEtaExtra.of_declBasisRun [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.UniformEtaExtra.of_blockRouteJ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.UniformEtaExtra.of_declRunJ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.UniformEtaExtra.of_declsRunJ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxRootSynced_of_declBasisRun [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxRootSynced_of_blockRouteJ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxRootSynced_of_declRunJ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxRootSynced_of_declsRunJ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxRootSynced_of_declRecTwinRunJ [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
