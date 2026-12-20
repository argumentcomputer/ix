module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJStored

@[expose] public section

/-!
# The uniform installer's projection tables

Two store facts about the uniform installer's route (`BlockRouteJ`), stated in the shape a
declaration step's new constants must satisfy:

* every former it stores with the η capability has a projection table covering its `etaFields`
  slots (`blockRoute_etaTowers_new`): η is a one-constructor index-free member's
  (`blockCapsAt`), and the tables' stage stores that member's table at its constructor's field
  count;
* every table it stores is the generator's for the member's stored constructor
  (`blockRoute_tableBodies_new`): the bodies are `structProjBodies` and the guards
  `structProjGuards` at the constructor's type and its field sorts, one per field.
-/

namespace Ix.Kernel.Model

open Ix.Kernel.Semantics
open Ix.Kernel (Env Key Expr Level ConstantInfo ConstantVal CheckerOps CheckM BlockShape
  BlockParts MemberShape ProjTable EnvExt projTableName exceptBind_ok)

variable {md : Mode}

/-! ## The stages' field sorts, at any operations -/

section Sorts

variable {ops : CheckerOps md (CheckM md)}

theorem checkStructFieldSortsI_len_any {env : Env md} {isProp large : Bool} {s : Level}
    {nP : Nat} {fvs idxArgs : List (Expr md)} :
    ∀ {j : Nat} {sorts : List Level},
      Ix.Kernel.checkStructFieldSortsI ops env isProp large s nP fvs idxArgs j = .ok sorts →
      sorts.length = j
  | 0, sorts, h => by
    simp only [Ix.Kernel.checkStructFieldSortsI, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl
  | j + 1, sorts, h => by
    unfold Ix.Kernel.checkStructFieldSortsI at h
    obtain ⟨fv, -, h⟩ := exceptBind_ok h
    obtain ⟨ty, -, h⟩ := exceptBind_ok h
    obtain ⟨u, -, h⟩ := exceptBind_ok h
    suffices hs : ∃ rest, Ix.Kernel.checkStructFieldSortsI ops env isProp large s nP fvs
        idxArgs j = .ok rest ∧ sorts = rest ++ [u] by
      obtain ⟨rest, hrest, rfl⟩ := hs
      simp [checkStructFieldSortsI_len_any hrest]
    by_cases hnp : (!isProp) = true
    · rw [if_pos hnp] at h
      obtain ⟨b, -, h⟩ := exceptBind_ok h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact nomatch h
      | true =>
        rw [if_pos rfl] at h
        simp only [pure, Except.pure, bind, Except.bind] at h
        obtain ⟨rest, hrest, h⟩ := exceptBind_ok h
        simp only [Except.ok.injEq] at h
        exact ⟨rest, hrest, h.symm⟩
    · rw [if_neg hnp] at h
      by_cases hl : large = true
      · rw [if_pos hl] at h
        by_cases hz : (Ix.Kernel.Level.isZero u || idxArgs.contains fv) = true
        · rw [if_pos hz] at h
          simp only [pure, Except.pure, bind, Except.bind] at h
          obtain ⟨rest, hrest, h⟩ := exceptBind_ok h
          simp only [Except.ok.injEq] at h
          exact ⟨rest, hrest, h.symm⟩
        · rw [if_neg hz] at h
          exact nomatch h
      · rw [if_neg hl] at h
        simp only [pure, Except.pure, bind, Except.bind] at h
        obtain ⟨rest, hrest, h⟩ := exceptBind_ok h
        simp only [Except.ok.injEq] at h
        exact ⟨rest, hrest, h.symm⟩

theorem checkDeclCtor_sorts_len {env₀ env : Env md} {T : Key md}
    {lps : List Ix.Kernel.LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvC cvTa cvCa : ConstantVal md} {nF : Nat} {sorts : List Level}
    (h : Ix.Kernel.checkDeclCtor ops env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa
      = .ok (cvCa, sorts)) :
    sorts.length = nF := by
  unfold Ix.Kernel.checkDeclCtor at h
  obtain ⟨cvCa', -, h⟩ := exceptBind_ok h
  obtain ⟨q, -, h⟩ := exceptBind_ok h
  obtain ⟨cbs, cbody⟩ := q
  try simp only at h
  by_cases hc : Ix.Kernel.structCtorResidOk T lps nP nF nIdx cbody = true
  case neg => rw [if_neg hc] at h; exact nomatch h
  rw [if_pos hc] at h
  obtain ⟨cq, -, h⟩ := exceptBind_ok h
  obtain ⟨fvsP, crest⟩ := cq
  obtain ⟨tq, -, h⟩ := exceptBind_ok h
  obtain ⟨tfvs, trest⟩ := tq
  try simp only at h
  obtain ⟨u, -, h⟩ := exceptBind_ok h
  obtain ⟨xq, -, h⟩ := exceptBind_ok h
  obtain ⟨xFvs, xrest⟩ := xq
  try simp only at h
  by_cases h2 : (xrest.getAppFn == Expr.const T (lps.map .param) &&
      xrest.getAppArgs.take nP == fvsP && xrest.getAppArgs.length == nP + nIdx) = true
  case neg => rw [if_neg h2] at h; exact nomatch h
  rw [if_pos h2] at h
  by_cases h3 : (xFvs.all fun x => Expr.constsResolve env₀ x.fvarTypeD) = true
  case neg => rw [if_neg h3] at h; exact nomatch h
  rw [if_pos h3] at h
  by_cases h4 : ((xrest.getAppArgs.drop nP).all fun e => Expr.constsResolve env₀ e) = true
  case neg => rw [if_neg h4] at h; exact nomatch h
  rw [if_pos h4] at h
  obtain ⟨sorts', hs, h⟩ := exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact checkStructFieldSortsI_len_any hs

theorem checkDeclCtors_sorts_len {env₀ env : Env md} {T : Key md}
    {lps : List Ix.Kernel.LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvTa : ConstantVal md} :
    ∀ {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)},
      Ix.Kernel.checkDeclCtors ops env₀ env T lps nP nIdx resSort isProp large cvTa cs
        = .ok (ctorsA, sortss) →
      ctorsA.length = sortss.length ∧
      ∀ (k : Nat) (cA : ConstantVal md × Nat) (sorts : List Level), ctorsA[k]? = some cA →
        sortss[k]? = some sorts → sorts.length = cA.2
  | [], ctorsA, sortss, h => by
    simp only [Ix.Kernel.checkDeclCtors, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ _ hk => nomatch hk⟩
  | c :: cs, ctorsA, sortss, h => by
    unfold Ix.Kernel.checkDeclCtors at h
    obtain ⟨⟨cvCa, sorts⟩, hc, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨⟨rest, srest⟩, hrest, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlen, hall⟩ := checkDeclCtors_sorts_len hrest
    refine ⟨by simp [hlen], ?_⟩
    intro k cA sorts' hk hs
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hs
      subst hk hs
      exact checkDeclCtor_sorts_len hc
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk hs
      exact hall k cA sorts' hk hs

theorem checkBlockCtors_sorts_len {env₀ env : Env md} {q : BlockShape md} :
    ∀ {l : List (MemberShape md × ConstantVal md)} {ctorsAs : List (List (ConstantVal md × Nat))}
      {sortsss : List (List (List Level))},
      Ix.Kernel.checkBlockCtors ops env₀ env q l = .ok (ctorsAs, sortsss) →
      ctorsAs.length = sortsss.length ∧
      ∀ (i : Nat) (ctorsA : List (ConstantVal md × Nat)) (sortss : List (List Level)),
        ctorsAs[i]? = some ctorsA → sortsss[i]? = some sortss →
        ctorsA.length = sortss.length ∧
        ∀ (k : Nat) (cA : ConstantVal md × Nat) (sorts : List Level), ctorsA[k]? = some cA →
          sortss[k]? = some sorts → sorts.length = cA.2
  | [], ctorsAs, sortsss, h => by
    simp only [Ix.Kernel.checkBlockCtors, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ _ hi => nomatch hi⟩
  | (ms, cvTa) :: rest, ctorsAs, sortsss, h => by
    unfold Ix.Kernel.checkBlockCtors at h
    obtain ⟨⟨ctorsA, sortss⟩, hc, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨⟨restC, restS⟩, hrest, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlen, hall⟩ := checkBlockCtors_sorts_len hrest
    refine ⟨by simp [hlen], ?_⟩
    intro i A S hA hS
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hA hS
      subst hA hS
      exact checkDeclCtors_sorts_len hc
    | succ i =>
      simp only [List.getElem?_cons_succ] at hA hS
      exact hall i A S hA hS

theorem blockCtorsRunJ_sorts_len {J : Judgements md} {env₀ env : Env md} {q : BlockShape md}
    {l : List (MemberShape md × ConstantVal md)} {ctorsAs : List (List (ConstantVal md × Nat))}
    {sortsss : List (List (List Level))}
    (h : BlockCtorsRunJ J env₀ env q l ctorsAs sortsss) :
    ctorsAs.length = sortsss.length ∧
    ∀ (i : Nat) (ctorsA : List (ConstantVal md × Nat)) (sortss : List (List Level)),
      ctorsAs[i]? = some ctorsA → sortsss[i]? = some sortss →
      ctorsA.length = sortss.length ∧
      ∀ (k : Nat) (cA : ConstantVal md × Nat) (sorts : List Level), ctorsA[k]? = some cA →
        sortss[k]? = some sorts → sorts.length = cA.2 := by
  obtain ⟨hlenC, hlenS, hall⟩ := h
  refine ⟨hlenC.trans hlenS.symm, fun i A S hA hS => ?_⟩
  have hil : i < l.length := by rw [← hlenC]; exact (List.getElem?_eq_some_iff.mp hA).1
  obtain ⟨A', S', hA', hS', hcs⟩ := hall i l[i] (List.getElem?_eq_getElem hil)
  obtain rfl : A = A' := Option.some.inj (hA.symm.trans hA')
  obtain rfl : S = S' := Option.some.inj (hS.symm.trans hS')
  obtain ⟨hlc, hls, hallc⟩ := hcs
  refine ⟨hlc.trans hls.symm, fun k cA sorts hk hs => ?_⟩
  have hkl : k < l[i].1.ctors.length := by rw [← hlc]; exact (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨hnF, sorts', hs', hrun⟩ := hallc k l[i].1.ctors[k] cA (List.getElem?_eq_getElem hkl) hk
  obtain rfl : sorts = sorts' := Option.some.inj (hs.symm.trans hs')
  obtain ⟨-, -, fvsP, crest, tfvs, trest, xFvs, idxArgs, -, -, -, -, -, -, -, hsorts⟩ := hrun
  rw [hnF]
  exact hsorts.1

/-- The formers' stage (`BlockIndsRunJ`) records one result sort per former. -/
theorem blockIndsRunJ_memberSorts_len {J : Judgements md} {env env₁ : Env md} {p : BlockParts md}
    {isRec : Bool} {cvTas : List (ConstantVal md)} {p₁ : BlockShape md}
    (h : BlockIndsRunJ J env p isRec env₁ cvTas p₁) :
    p₁.memberSorts.length = cvTas.length := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, -, -, -, -, rfl, rfl, -⟩ := h
  simp

/-- The formers' stage records one result sort per former. -/
theorem checkBlockInds_memberSorts_len {env env₁ : Env md} {p : BlockParts md} {isRec : Bool}
    {cvTas : List (ConstantVal md)} {p₁ : BlockShape md}
    (h : Ix.Kernel.checkBlockInds ops env p isRec = .ok (env₁, cvTas, p₁)) :
    p₁.memberSorts.length = cvTas.length := by
  unfold Ix.Kernel.checkBlockInds at h
  split at h
  · exact nomatch h
  · obtain ⟨⟨cvTa0, s0⟩, -, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨cvs, -, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨u, -, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    simp

end Sorts

/-! ## The tables' stage -/

/-- **The table the tables' stage stores for an entry**: at a one-constructor index-free
member, the member's table at its constructor, with the generator's bodies and guards. -/
def BlockTableOf (q : BlockShape md)
    (e : MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)
    (tbl : ProjTable md) : Prop :=
  ∃ cA sorts, e.2.1 = [cA] ∧ e.2.2.1 = [sorts] ∧ e.1.nIdx = 0 ∧
    tbl.structName = e.1.cvT.name ∧ tbl.ctor = cA.1.name ∧ tbl.numParams = q.nP ∧
    tbl.numFields = cA.2 ∧
    Ix.Kernel.structProjBodies e.1.cvT.name q.nP cA.2 cA.1.type = some tbl.bodies ∧
    tbl.guards = Ix.Kernel.structProjGuards cA.1.type q.nP cA.2 sorts

/-- The tables' stage keeps every lookup: each table it adds is at a free name. -/
theorem checkBlockTables_find_keep {q : BlockShape md} :
    ∀ {l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)}
      {X X₂ : Env md}, Ix.Kernel.checkBlockTables (m := CheckM md) q l X = .ok X₂ →
      ∀ {k : Key md} {x : ConstantInfo md}, X.find? k = some x → X₂.find? k = some x
  | [], X, X₂, h => by
    simp only [Ix.Kernel.checkBlockTables, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact id
  | (ms, ctorsA, sortss, s) :: rest, X, X₂, h => by
    unfold Ix.Kernel.checkBlockTables at h
    obtain ⟨X', hX', h⟩ := exceptBind_ok h
    intro hx
    refine checkBlockTables_find_keep h ?_
    split at hX'
    · split at hX'
      · obtain ⟨bodies, -, -, -, hfresh, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hX'
        exact Ix.Kernel.Env.find?_cons_of_fresh hfresh hx
      · obtain rfl := Except.ok.inj hX'
        exact hx
    · obtain rfl := Except.ok.inj hX'
      exact hx

/-- **The tables' stage stores only its members' tables.** -/
theorem checkBlockTables_projSat {q : BlockShape md} :
    ∀ {l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)}
      {X X₂ : Env md}, Ix.Kernel.checkBlockTables (m := CheckM md) q l X = .ok X₂ →
      StoresNew X X₂ (fun x => ∀ tbl, x = .projInfo tbl → ∃ e ∈ l, BlockTableOf q e tbl)
  | [], X, X₂, h => by
    simp only [Ix.Kernel.checkBlockTables, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ StoresNew.refl X _
  | (ms, ctorsA, sortss, s) :: rest, X, X₂, h => by
    unfold Ix.Kernel.checkBlockTables at h
    obtain ⟨X', hX', h⟩ := exceptBind_ok h
    have hrest := checkBlockTables_projSat h
    have hrest' : StoresNew X' X₂ (fun x => ∀ tbl, x = .projInfo tbl →
        ∃ e ∈ (ms, ctorsA, sortss, s) :: rest, BlockTableOf q e tbl) := by
      intro n x hf
      rcases hrest n x hf with h1 | h1
      · exact .inl h1
      · exact .inr fun tbl htbl => by
          obtain ⟨e, he, hT⟩ := h1 tbl htbl
          exact ⟨e, List.mem_cons_of_mem _ he, hT⟩
    refine StoresNew.trans ?_ hrest'
    split at hX'
    · rename_i cA sorts
      split at hX'
      · rename_i hI
        obtain ⟨bodies, hb, -, -, -, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hX'
        refine StoresNew.cons fun tbl htbl => ?_
        obtain rfl := ConstantInfo.projInfo.inj htbl
        exact ⟨_, List.mem_cons_self, cA, sorts, rfl, rfl, by simpa using hI, rfl, rfl, rfl,
          rfl, hb, rfl⟩
      · obtain rfl := Except.ok.inj hX'
        exact StoresNew.refl _ _
    · obtain rfl := Except.ok.inj hX'
      exact StoresNew.refl _ _

/-- **A one-constructor index-free member's table is stored** at its constructor's field
count. -/
theorem checkBlockTables_found_at {q : BlockShape md} :
    ∀ {l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)}
      {X X₂ : Env md}, Ix.Kernel.checkBlockTables (m := CheckM md) q l X = .ok X₂ →
      ∀ {ms : MemberShape md} {cA : ConstantVal md × Nat} {sorts : List Level} {s : Level},
        (ms, [cA], [sorts], s) ∈ l → ms.nIdx = 0 →
        ∃ tbl, X₂.find? (projTableName ms.cvT.name) = some (.projInfo tbl) ∧
          tbl.numFields = cA.2
  | [], _, _, _, _, _, _, _, he, _ => nomatch he
  | (ms', ctorsA, sortss, s') :: rest, X, X₂, h, ms, cA, sorts, s, he, hI => by
    unfold Ix.Kernel.checkBlockTables at h
    obtain ⟨X', hX', h⟩ := exceptBind_ok h
    rcases List.mem_cons.mp he with he | he
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      simp only [hI, beq_self_eq_true, ↓reduceIte] at hX'
      obtain ⟨bodies, -, -, -, -, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hX'
      exact ⟨_, checkBlockTables_find_keep h (Ix.Kernel.Env.find?_cons_self _ _), rfl⟩
    · exact checkBlockTables_found_at h he hI

/-! ## The route -/

/-- **The uniform route's η families have their towers**: every former it stores with the η
capability has a table covering its `etaFields` slots. -/
theorem blockRoute_etaTowers_new {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hB : BlockRouteJ J env block nP env₂) :
    ∀ T cvT caps, env₂.find? T = some (.indInfo cvT caps) → env.find? T = none →
      caps.eta = true → Ix.Kernel.towerSlotsAll env₂ T caps.etaFields = true := by
  obtain ⟨p₀, -, -, -, ops, -, -, -, -, -, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes,
    rd, Ms, kinds, nfs, pos, st, isorts, out, out', hInd, hp, hCtors, -, -, -, -, -, -, -, -, -,
    hTbl, -⟩ := hB
  subst hp
  simp only [Ix.Kernel.BlockParts.complete] at hTbl hCtors
  have hmsl := blockIndsRunJ_memberSorts_len hInd
  obtain ⟨rfl, ⟨s0, ss, hp₁⟩, hnT, -⟩ := blockIndsRunJ_freshAt hInd
  have hlenCv : cvTas.length = p₁.members.length := by
    have := congrArg List.length hnT
    simp only [List.length_map] at this
    rw [this, hp₁]; rfl
  obtain ⟨hnames₀, -⟩ := blockCtorsRunJ_freshAt hCtors
  obtain ⟨hlenS, hsorts⟩ := blockCtorsRunJ_sorts_len hCtors
  have hnames : ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2)))
      = p₁.members.map (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
    have hz : (p₁.members.zip cvTas).map Prod.fst = p₁.members :=
      List.map_fst_zip (Nat.le_of_eq hlenCv.symm)
    calc _ = ((p₁.members.zip cvTas).map Prod.fst).map
            (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
          rw [hnames₀, List.map_map]; rfl
      _ = _ := by rw [hz]
  intro T cvT caps hf hn he
  -- the family is one of the formers
  have hf₃ := checkBlockTables_newSat (Q := fun x => ∀ cv caps, x ≠ .indInfo cv caps)
    (fun _ _ _ heq => nomatch heq) hTbl T _ hf
  obtain ⟨AR, hAR, hARm⟩ := consBlockRecsT_added
    (Ix.Kernel.consBlockCtors p₁.nP ctorsAs (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env)).find?
    (·.constsResolve
      (Ix.Kernel.consBlockCtors p₁.nP ctorsAs (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env)))
    p₁ 0 out'
  have hf₂ : (Ix.Kernel.consBlockCtors p₁.nP ctorsAs
      (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env)).find? T = some (.indInfo cvT caps) := by
    rcases hf₃ with hf₃ | hf₃
    · rw [hAR] at hf₃
      rcases newSat_append (E := Ix.Kernel.consBlockCtors p₁.nP ctorsAs
          (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env))
          (Q := fun x => ∀ cv caps, x ≠ .indInfo cv caps) (fun c hc cv caps heq => by
            obtain ⟨_, -, _, _, _, rfl⟩ := hARm c hc
            exact nomatch heq) T _ hf₃ with h1 | h1
      · exact h1
      · exact absurd rfl (h1 cvT caps)
    · exact absurd rfl (hf₃ cvT caps)
  have hf₁ := consBlockCtors_find?_indInfo hf₂
  obtain ⟨j, hj, hjn, hcaps⟩ : ∃ j, cvTas[j]? = some cvT ∧ cvT.name = T ∧
      caps = Ix.Kernel.blockCapsAt p₁ (0 + j) isRec := by
    rcases Ix.Kernel.find?_consBlockInds_indInfo hf₁ with h1 | hf₀
    · exact h1
    · rw [hf₀] at hn; exact nomatch hn
  subst hcaps
  rw [Nat.zero_add] at he ⊢
  have hjl : j < p₁.members.length := by
    rw [← hlenCv]; exact (List.getElem?_eq_some_iff.mp hj).1
  have hgetD : p₁.members.getD j default = p₁.members[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
  have hj' : (ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2))))[j]?
      = some (p₁.members[j].ctors.map (fun c => (c.1.name, c.2))) := by
    rw [hnames, List.getElem?_map, List.getElem?_eq_getElem hjl]; rfl
  rw [List.getElem?_map] at hj'
  obtain ⟨ctorsA, hcA, hcAeq⟩ := Option.map_eq_some_iff.mp hj'
  have hTn : T = p₁.members[j].cvT.name := by
    have h1 : (cvTas.map (·.name))[j]? = some T := by
      rw [List.getElem?_map, hj]; simp [hjn]
    rw [hnT, List.getElem?_map] at h1
    have h2 : p₀.members = p₁.members := by rw [hp₁]; rfl
    rw [h2, List.getElem?_eq_getElem hjl] at h1
    exact (Option.some.inj h1).symm
  match hcs : p₁.members[j].ctors with
  | [c] =>
    rw [hcs] at hcAeq
    match ctorsA, hcAeq with
    | [cA], hcAeq =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
        and_true] at hcAeq
      have hI : p₁.members[j].nIdx = 0 := by
        rw [Ix.Kernel.blockCapsAt, hgetD, hcs] at he
        simp only [Bool.and_eq_true, beq_iff_eq] at he
        exact he.1.1
      have hF : (Ix.Kernel.blockCapsAt p₁ j isRec).etaFields = c.2 := by
        rw [Ix.Kernel.blockCapsAt, hgetD, hcs]
      have hjS : j < sortsss.length := by
        rw [← hlenS]; exact (List.getElem?_eq_some_iff.mp hcA).1
      obtain ⟨hl1, -⟩ := hsorts j [cA] sortsss[j] hcA (List.getElem?_eq_getElem hjS)
      obtain ⟨sorts, hss⟩ : ∃ sorts, sortsss[j] = [sorts] := by
        match hS : sortsss[j], hl1 with
        | [sorts], _ => exact ⟨sorts, rfl⟩
        | [], h => simp at h
        | _ :: _ :: _, h => simp at h
      have hjM : j < p₁.memberSorts.length := by rw [hmsl, hlenCv]; exact hjl
      have hmem : (p₁.members[j], [cA], [sorts], p₁.memberSorts[j]) ∈
          p₁.members.zip (ctorsAs.zip (sortsss.zip p₁.memberSorts)) := by
        apply List.mem_of_getElem?
        rw [List.getElem?_zip_eq_some]
        refine ⟨List.getElem?_eq_getElem hjl, ?_⟩
        rw [List.getElem?_zip_eq_some]
        refine ⟨hcA, ?_⟩
        rw [List.getElem?_zip_eq_some]
        exact ⟨by rw [List.getElem?_eq_getElem hjS, hss], List.getElem?_eq_getElem hjM⟩
      obtain ⟨tbl, htf, htn⟩ := checkBlockTables_found_at hTbl hmem hI
      rw [hF, hTn]
      unfold Ix.Kernel.towerSlotsAll Ix.Kernel.Env.findProj?
      rw [htf]
      simp only [List.all_eq_true, List.mem_range]
      intro i hi
      have hi' : i < tbl.numFields := by rw [htn, hcAeq.2]; exact hi
      simp [hi']
    | [], hcAeq => simp at hcAeq
    | _ :: _ :: _, hcAeq => simp at hcAeq
  | [] => rw [Ix.Kernel.blockCapsAt, hgetD, hcs] at he; exact nomatch he
  | _ :: _ :: _ => rw [Ix.Kernel.blockCapsAt, hgetD, hcs] at he; exact nomatch he

/-- **The uniform route's tables are the generator's**: every table it stores is at its member's
stored constructor, with `structProjBodies` at that constructor's type and `structProjGuards` at
its type and field sorts, one per field. -/
theorem blockRoute_tableBodies_new {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hB : BlockRouteJ J env block nP env₂) :
    ∀ n tbl, env₂.find? n = some (.projInfo tbl) → env.find? n = none →
      ∃ cvC, env₂.find? tbl.ctor = some (.ctorInfo cvC tbl.numParams tbl.numFields) ∧
        Ix.Kernel.structProjBodies tbl.structName tbl.numParams tbl.numFields cvC.type
          = some tbl.bodies ∧
        ∃ sorts : List Level, sorts.length = tbl.numFields ∧
          tbl.guards = Ix.Kernel.structProjGuards cvC.type tbl.numParams tbl.numFields sorts := by
  obtain ⟨p₀, -, hndC, -, ops, -, -, -, -, -, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx,
    holes, rd, Ms, kinds, nfs, pos, st, isorts, out, out', hInd, hp, hCtors, -, -, -, -, -, -,
    hRec, hSt, -, hTbl, -⟩ := hB
  subst hp
  simp only [Ix.Kernel.BlockParts.complete] at hTbl hCtors
  obtain ⟨rfl, ⟨s0, ss, hp₁⟩, hnT, -⟩ := blockIndsRunJ_freshAt hInd
  have hlenCv : cvTas.length = p₁.members.length := by
    have := congrArg List.length hnT
    simp only [List.length_map] at this
    rw [this, hp₁]; rfl
  obtain ⟨hnames₀, -⟩ := blockCtorsRunJ_freshAt hCtors
  obtain ⟨-, hsorts⟩ := blockCtorsRunJ_sorts_len hCtors
  have hnames : ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2)))
      = p₁.members.map (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
    have hz : (p₁.members.zip cvTas).map Prod.fst = p₁.members :=
      List.map_fst_zip (Nat.le_of_eq hlenCv.symm)
    calc _ = ((p₁.members.zip cvTas).map Prod.fst).map
            (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
          rw [hnames₀, List.map_map]; rfl
      _ = _ := by rw [hz]
  have hndAll : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup := by
    have hmap : ctorsAs.map (·.map (·.1.name))
        = p₁.members.map (fun ms => ms.ctors.map (·.1.name)) := by
      have := congrArg (List.map (List.map Prod.fst)) hnames
      simpa [List.map_map, Function.comp_def] using this
    have hall : p₁.allCtors = p₀.allCtors := by
      rw [hp₁]; rfl
    rw [hmap]
    have : p₁.allCtors.map (·.1.name)
        = (p₁.members.map (fun ms => ms.ctors.map (·.1.name))).flatten := by
      rw [Ix.Kernel.BlockShape.allCtors, List.map_flatten, List.map_map]
      rfl
    rw [← this, hall]
    exact hndC
  have hfR := checkBlockRec_freshAt hRec
  obtain ⟨-, -, -, -, -, -, hnamesR, -⟩ := hSt.inv
  have hX₃ := EnvExt.consBlockRecsT_base
    (find? := (Ix.Kernel.consBlockCtors p₁.nP ctorsAs
      (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env)).find?)
    (res := (·.constsResolve (Ix.Kernel.consBlockCtors p₁.nP ctorsAs
      (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env)))) (q := p₁) (m := 0) (out := out')
    (EnvExt.refl _)
    (by
      intro o' ho'
      have hmem : o'.1.name ∈ out.map (·.1.name) := by
        rw [← hnamesR]; exact List.mem_map.mpr ⟨o', ho', rfl⟩
      obtain ⟨o, ho, hno⟩ := List.mem_map.mp hmem
      rw [← hno]
      exact hfR o ho)
  intro n tbl hf hn
  rcases checkBlockTables_projSat hTbl n _ hf with hf₃ | hT
  · exfalso
    obtain ⟨AI, hAI, hAIm⟩ := consBlockInds_added p₁ isRec cvTas 0
    obtain ⟨AC, hAC, hACm⟩ := consBlockCtors_added p₁.nP ctorsAs
    obtain ⟨AR, hAR, hARm⟩ := consBlockRecsT_added
      (Ix.Kernel.consBlockCtors p₁.nP ctorsAs (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env)).find?
      (·.constsResolve
        (Ix.Kernel.consBlockCtors p₁.nP ctorsAs (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env)))
      p₁ 0 out'
    rw [hAR, hAC, hAI] at hf₃
    simp only [← List.append_assoc] at hf₃
    rcases newSat_append (E := env) (Q := fun c => ∀ t, c ≠ .projInfo t) (fun c hc t heq => by
        rcases List.mem_append.mp hc with hc | hc
        · rcases List.mem_append.mp hc with hc | hc
          · obtain ⟨_, -, _, _, _, rfl⟩ := hARm c hc; exact nomatch heq
          · obtain ⟨_, -, _, -, rfl⟩ := hACm c hc; exact nomatch heq
        · obtain ⟨_, -, _, rfl⟩ := hAIm c hc; exact nomatch heq) n _ hf₃ with h1 | h1
    · rw [h1] at hn; exact nomatch hn
    · exact h1 tbl rfl
  · obtain ⟨⟨ms, ctorsA, sortss, s⟩, he, cA, sorts, h1, h2, -, hsn, hct, hnp, hnf, hb, hg⟩ :=
      hT tbl rfl
    simp only at h1 h2 hsn hb
    subst h1 h2
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    simp only [List.getElem?_zip_eq_some] at hi
    obtain ⟨-, hA, hS, -⟩ := hi
    have hcA₂ := consBlockCtors_find?_mem (nP := p₁.nP) (env := Ix.Kernel.consBlockInds p₁ isRec
      cvTas 0 env) hndAll (List.mem_of_getElem? hA) (List.mem_cons_self (a := cA))
    have hcA₄ := checkBlockTables_find_keep hTbl (hX₃.find hcA₂)
    refine ⟨cA.1, ?_, ?_, sorts, ?_, ?_⟩
    · rw [hct, hnp, hnf]; exact hcA₄
    · rw [hsn, hnp, hnf]; exact hb
    · rw [hnf]; exact (hsorts i [cA] [sorts] hA hS).2 0 cA sorts rfl rfl
    · rw [hg, hnp, hnf]

end Ix.Kernel.Model
