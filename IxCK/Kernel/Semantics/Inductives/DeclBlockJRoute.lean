module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJ
public import IxCK.Kernel.Semantics.Inductives.DeclBlockEta
public import IxCK.Kernel.Semantics.Inductives.DeclRecTwinExtJ
public import IxCK.Kernel.Verify.Inductives.StructWF
public import IxCK.Kernel.Verify.Inductives.StoredRecsInv
public import IxCK.Kernel.Verify.Inductives.BlockWF
public import IxCK.Kernel.Verify.Inductives.DirectInv
public import IxCK.Kernel.Verify.EnvBound

set_option linter.unusedSimpArgs false

@[expose] public section

/-!
# The uniform installer's route over a package: the η-families and the extension

Two facts about the uniform installer's record (`DeclBlockRunJ`) that read only the executed
stages' freshness tests and cons shapes, so they hold at every package and every operation
record:

* the run keeps the η-families closed (`declBlockRunJ_etaClosed`, the package form of
  `declBlockRun_etaClosed`);
* the run extends the environment (`declBlockRunJ_envExt`): every former, constructor and
  recursor it conses is fresh before the block and has no projection-table shape, and every
  table it adds is one of its own members'.

Both are first stated for the record and then for the route (`BlockRouteJ`).
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env Expr Key Level ConstantVal ConstantInfo CheckerOps CheckM BlockShape
  BlockParts MemberShape TargetMajor ClassGen ClassRead RecShape FEnv IndCaps EnvExt
  EtaFamiliesClosed ExtEta projTableName exceptBind_ok structThrow_ne_ok)

variable {md : Mode}

/-! ## The stages' freshness, at any operations -/

section Inv

variable {ops : CheckerOps md (CheckM md)}

theorem checkConstantVal_freshAt {env : Env md} {cv cvA : ConstantVal md}
    (h : Ix.Kernel.checkConstantVal ops env cv = .ok cvA) :
    cvA.name = cv.name ∧ env.find? cv.name = none ∧ cv.name.isProjFnShape = false := by
  unfold Ix.Kernel.checkConstantVal at h
  by_cases hdup : (env.find? cv.name).isSome = true
  · rw [if_pos hdup] at h; exact nomatch h
  simp only [if_neg hdup, pure_bind] at h
  have hnone : env.find? cv.name = none := by
    cases hf : env.find? cv.name with
    | none => rfl
    | some _ => rw [hf] at hdup; exact absurd rfl hdup
  by_cases hres : Ix.Kernel.reservedBasisNames.contains cv.name = true
  · rw [if_pos hres] at h; exact nomatch h
  simp only [if_neg hres, pure_bind] at h
  by_cases hpsh : cv.name.isProjFnShape = true
  · rw [if_pos hpsh] at h; exact nomatch h
  simp only [if_neg hpsh, pure_bind] at h
  by_cases hnd : Ix.Kernel.LevelParam.nodup cv.levelParams = true
  case neg => rw [if_neg hnd] at h; exact nomatch h
  simp only [if_pos hnd, pure_bind] at h
  by_cases hlb : cv.type.looseBVarsBounded 0 = true
  case neg => rw [if_neg hlb] at h; exact nomatch h
  simp only [if_pos hlb, pure_bind] at h
  by_cases hfv : cv.type.hasFvar = true
  · rw [if_pos hfv] at h; exact nomatch h
  simp only [if_neg hfv, pure_bind] at h
  obtain ⟨type', -, h⟩ := exceptBind_ok h
  by_cases hlp : (cv.type.allLevelParamsDefined cv.levelParams &&
      type'.allLevelParamsDefined cv.levelParams) = true
  case neg => rw [if_neg hlp] at h; exact nomatch h
  simp only [if_pos hlp, pure_bind] at h
  by_cases hcr : type'.constsResolve env = true
  case neg => rw [if_neg hcr] at h; exact nomatch h
  simp only [if_pos hcr, pure_bind] at h
  obtain ⟨stype, -, h⟩ := exceptBind_ok h
  obtain ⟨u, -, h⟩ := exceptBind_ok h
  obtain rfl := Except.ok.inj h
  exact ⟨rfl, hnone, Bool.eq_false_iff.mpr hpsh⟩

theorem checkSumTele_freshAt {env : Env md} {cv cvTa₀ cvTa : ConstantVal md} {n : Nat} {s : Level}
    (h0 : cvTa₀.name = cv.name ∧ env.find? cv.name = none ∧ cv.name.isProjFnShape = false)
    (h : Ix.Kernel.checkSumTele ops env cv n cvTa₀ = .ok (cvTa, s)) :
    cvTa.name = cv.name ∧ env.find? cv.name = none ∧ cv.name.isProjFnShape = false := by
  unfold Ix.Kernel.checkSumTele at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact h0
  · obtain ⟨⟨bs, s'⟩, -, h⟩ := exceptBind_ok h
    obtain ⟨cvTa', hc, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have := checkConstantVal_freshAt hc
    exact this

theorem checkBlockTele_freshAt {env : Env md} {nP : Nat} {ms : MemberShape md}
    {cvTa : ConstantVal md} {s : Level}
    (h : Ix.Kernel.checkBlockTele ops env nP ms = .ok (cvTa, s)) :
    cvTa.name = ms.cvT.name ∧ env.find? ms.cvT.name = none ∧
      ms.cvT.name.isProjFnShape = false := by
  unfold Ix.Kernel.checkBlockTele at h
  obtain ⟨cvTa₀, hc₀, h⟩ := exceptBind_ok h
  obtain ⟨⟨cvTa', s'⟩, htele, h⟩ := exceptBind_ok h
  try simp only at h
  obtain ⟨⟨bs, tbody⟩, -, h⟩ := exceptBind_ok h
  try simp only at h
  by_cases hc : (tbody == Expr.sort s') = true
  · rw [if_pos hc] at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact checkSumTele_freshAt (checkConstantVal_freshAt hc₀) htele
  · rw [if_neg hc] at h
    exact nomatch h

theorem checkBlockTeles_freshAt {env : Env md} {nP : Nat} :
    ∀ {mss : List (MemberShape md)} {cvs : List (ConstantVal md × Level)},
      Ix.Kernel.checkBlockTeles ops env nP mss = .ok cvs →
      cvs.map (·.1.name) = mss.map (·.cvT.name) ∧
      ∀ q ∈ cvs, env.find? q.1.name = none ∧ q.1.name.isProjFnShape = false
  | [], cvs, h => by
    simp only [Ix.Kernel.checkBlockTeles, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun q hq => nomatch hq⟩
  | ms :: rest, cvs, h => by
    unfold Ix.Kernel.checkBlockTeles at h
    obtain ⟨q, hq, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨qs, hqs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hn, hf, hs⟩ := checkBlockTele_freshAt hq
    obtain ⟨hns, hall⟩ := checkBlockTeles_freshAt hqs
    refine ⟨by simp only [List.map_cons, hn, hns], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hn]; exact ⟨hf, hs⟩
    · exact hall x hx

/-- **The formers' stage (`BlockIndsRunJ`)**: the formers consed onto the store, the record
completed with the result sorts, every former named for its member and fresh, with no
projection-table shape. -/
theorem blockIndsRunJ_freshAt {J : Judgements md} {env env₁ : Env md} {p : BlockParts md}
    {isRec : Bool} {cvTas : List (ConstantVal md)} {p₁ : BlockShape md}
    (h : BlockIndsRunJ J env p isRec env₁ cvTas p₁) :
    env₁ = Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env ∧
    (∃ s0 ss, p₁ = p.toBlockShape.withSorts s0 ss) ∧
    cvTas.map (·.name) = p.members.map (·.cvT.name) ∧
    ∀ cv ∈ cvTas, env.find? cv.name = none ∧ cv.name.isProjFnShape = false := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, hm, hq, hcvs, -, rfl, rfl, rfl⟩ := h
  have htele : ∀ {ms : MemberShape md} {cvTa : ConstantVal md} {s : Level},
      BlockTeleRunJ J env p.nP ms cvTa s →
      cvTa.name = ms.cvT.name ∧ env.find? ms.cvT.name = none ∧
        ms.cvT.name.isProjFnShape = false := by
    intro ms cvTa s ht
    obtain ⟨cvT, -, hn, -, hccv, -⟩ := ht
    obtain ⟨hfr, -, hpsh, -, -, -, _, _, _, -, -, -, -, -, rfl⟩ := hccv.inv
    exact ⟨hn, by rwa [← hn], by rwa [← hn]⟩
  obtain ⟨hn0, hf0, hs0⟩ := htele hq
  obtain ⟨hlen, hall⟩ := hcvs
  refine ⟨rfl, ⟨_, _, rfl⟩, ?_, ?_⟩
  · rw [hm]
    simp only [List.map_cons, List.map_map, hn0, List.cons.injEq, true_and]
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    simp only [List.length_map] at h₁ h₂
    obtain ⟨q, hq', hrun⟩ := hall i rest[i] (List.getElem?_eq_getElem h₂)
    obtain rfl : cvs[i] = q := Option.some.inj ((List.getElem?_eq_getElem h₁).symm.trans hq')
    simp only [List.getElem_map, Function.comp_apply]
    exact (htele hrun).1
  · intro cv hcv
    rcases List.mem_cons.mp hcv with rfl | hcv
    · rw [hn0]; exact ⟨hf0, hs0⟩
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hcv
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hq'
      have hil : i < rest.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨q', hq'', hrun⟩ := hall i rest[i] (List.getElem?_eq_getElem hil)
      obtain rfl : q = q' := Option.some.inj (hi.symm.trans hq'')
      obtain ⟨hn, hf, hs⟩ := htele hrun
      rw [hn]; exact ⟨hf, hs⟩

/-- **The formers' stage**: the formers consed onto the store, the record completed with the
result sorts, every former named for its member and fresh, with no projection-table shape. -/
theorem checkBlockInds_freshAt {env env₁ : Env md} {p : BlockParts md} {isRec : Bool}
    {cvTas : List (ConstantVal md)} {p₁ : BlockShape md}
    (h : Ix.Kernel.checkBlockInds ops env p isRec = .ok (env₁, cvTas, p₁)) :
    env₁ = Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env ∧
    (∃ s0 ss, p₁ = p.toBlockShape.withSorts s0 ss) ∧
    cvTas.map (·.name) = p.members.map (·.cvT.name) ∧
    ∀ cv ∈ cvTas, env.find? cv.name = none ∧ cv.name.isProjFnShape = false := by
  unfold Ix.Kernel.checkBlockInds at h
  split at h
  · exact nomatch h
  · rename_i ms0 rest hm
    obtain ⟨⟨cvTa0, s0⟩, hq, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨cvs, hcvs, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨u, -, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨hn0, hf0, hs0⟩ := checkBlockTele_freshAt hq
    obtain ⟨hns, hall⟩ := checkBlockTeles_freshAt hcvs
    refine ⟨rfl, ⟨_, _, rfl⟩, ?_, ?_⟩
    · rw [hm]
      simp only [List.map_cons, List.map_map, hn0]
      rw [← hns]; rfl
    · intro cv hcv
      rcases List.mem_cons.mp hcv with rfl | hcv
      · rw [hn0]; exact ⟨hf0, hs0⟩
      · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hcv
        exact hall q hq'

theorem checkDeclCtor_freshAt {env₀ env : Env md} {T : Key md} {lps : List Ix.Kernel.LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvC cvTa cvCa : ConstantVal md}
    {nF : Nat} {sorts : List Level}
    (h : Ix.Kernel.checkDeclCtor ops env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa
      = .ok (cvCa, sorts)) :
    cvCa.name = cvC.name ∧ env.find? cvC.name = none ∧ cvC.name.isProjFnShape = false := by
  unfold Ix.Kernel.checkDeclCtor at h
  obtain ⟨cvCa', hccv, h⟩ := exceptBind_ok h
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
  obtain ⟨sorts', -, h⟩ := exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact checkConstantVal_freshAt hccv

theorem checkDeclCtors_freshAt {env₀ env : Env md} {T : Key md} {lps : List Ix.Kernel.LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvTa : ConstantVal md} :
    ∀ {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)},
      Ix.Kernel.checkDeclCtors ops env₀ env T lps nP nIdx resSort isProp large cvTa cs
        = .ok (ctorsA, sortss) →
      ctorsA.map (fun cA => (cA.1.name, cA.2)) = cs.map (fun c => (c.1.name, c.2)) ∧
      ∀ cA ∈ ctorsA, env.find? cA.1.name = none ∧ cA.1.name.isProjFnShape = false
  | [], ctorsA, sortss, h => by
    simp only [Ix.Kernel.checkDeclCtors, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ hc => nomatch hc⟩
  | c :: cs, ctorsA, sortss, h => by
    unfold Ix.Kernel.checkDeclCtors at h
    obtain ⟨⟨cvCa, sorts⟩, hc, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨⟨rest, srest⟩, hrest, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hn, hf, hs⟩ := checkDeclCtor_freshAt hc
    obtain ⟨hns, hall⟩ := checkDeclCtors_freshAt hrest
    refine ⟨by simp only [List.map_cons, hn, hns], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only; rw [hn]; exact ⟨hf, hs⟩
    · exact hall x hx

theorem declCtorRunJ_freshAt {J : Judgements md} {env₀ env : Env md} {T : Key md}
    {lps : List Ix.Kernel.LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvC cvTa cvCa : ConstantVal md} {nF : Nat} {sorts : List Level}
    (h : DeclCtorRunJ J env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts) :
    cvCa.name = cvC.name ∧ env.find? cvC.name = none ∧ cvC.name.isProjFnShape = false := by
  obtain ⟨hfr, -, hpsh, -, -, -, _, _, _, -, -, -, -, -, rfl⟩ := h.1.inv
  exact ⟨rfl, hfr, hpsh⟩

theorem declCtorsRunJ_freshAt {J : Judgements md} {env₀ env : Env md} {T : Key md}
    {lps : List Ix.Kernel.LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvTa : ConstantVal md} {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)}
    (h : DeclCtorsRunJ J env₀ env T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss) :
    ctorsA.map (fun cA => (cA.1.name, cA.2)) = cs.map (fun c => (c.1.name, c.2)) ∧
    ∀ cA ∈ ctorsA, env.find? cA.1.name = none ∧ cA.1.name.isProjFnShape = false := by
  obtain ⟨hlen, -, hall⟩ := h
  constructor
  · refine List.ext_getElem (by simp [hlen]) fun j h₁ h₂ => ?_
    simp only [List.length_map] at h₁ h₂
    obtain ⟨hnF, sorts, -, hrun⟩ := hall j cs[j] ctorsA[j]
      (List.getElem?_eq_getElem h₂) (List.getElem?_eq_getElem h₁)
    obtain ⟨hn, -, -⟩ := declCtorRunJ_freshAt hrun
    simp only [List.getElem_map, hn, hnF]
  · intro cA hcA
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
    have hjl : j < cs.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨-, sorts, -, hrun⟩ := hall j cs[j] cA (List.getElem?_eq_getElem hjl) hj
    obtain ⟨hn, hf, hs⟩ := declCtorRunJ_freshAt hrun
    rw [hn]; exact ⟨hf, hs⟩

/-- **The constructors' stage (`BlockCtorsRunJ`)**: every member's constructors stored under
the declared names and field counts, each fresh at the formers' environment, with no
projection-table shape. -/
theorem blockCtorsRunJ_freshAt {J : Judgements md} {env₀ env : Env md} {q : BlockShape md}
    {l : List (MemberShape md × ConstantVal md)} {ctorsAs : List (List (ConstantVal md × Nat))}
    {sortsss : List (List (List Level))}
    (h : BlockCtorsRunJ J env₀ env q l ctorsAs sortsss) :
    ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2)))
      = l.map (fun mc => mc.1.ctors.map (fun c => (c.1.name, c.2))) ∧
    ∀ ctorsA ∈ ctorsAs, ∀ cA ∈ ctorsA,
      env.find? cA.1.name = none ∧ cA.1.name.isProjFnShape = false := by
  obtain ⟨hlen, -, hall⟩ := h
  constructor
  · refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    simp only [List.length_map] at h₁ h₂
    obtain ⟨ctorsA, sortss, hcA, -, hrun⟩ := hall i l[i] (List.getElem?_eq_getElem h₂)
    obtain rfl : ctorsAs[i] = ctorsA :=
      Option.some.inj ((List.getElem?_eq_getElem h₁).symm.trans hcA)
    simp only [List.getElem_map]
    exact (declCtorsRunJ_freshAt hrun).1
  · intro A hA
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hA
    have hil : i < l.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨ctorsA, sortss, hcA, -, hrun⟩ := hall i l[i] (List.getElem?_eq_getElem hil)
    obtain rfl : A = ctorsA := Option.some.inj (hi.symm.trans hcA)
    exact (declCtorsRunJ_freshAt hrun).2

/-- **The constructors' stage**: every member's constructors stored under the declared names
and field counts, each fresh at the formers' environment, with no projection-table shape. -/
theorem checkBlockCtors_freshAt {env₀ env : Env md} {q : BlockShape md} :
    ∀ {l : List (MemberShape md × ConstantVal md)} {ctorsAs : List (List (ConstantVal md × Nat))}
      {sortsss : List (List (List Level))},
      Ix.Kernel.checkBlockCtors ops env₀ env q l = .ok (ctorsAs, sortsss) →
      ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2)))
        = l.map (fun mc => mc.1.ctors.map (fun c => (c.1.name, c.2))) ∧
      ∀ ctorsA ∈ ctorsAs, ∀ cA ∈ ctorsA,
        env.find? cA.1.name = none ∧ cA.1.name.isProjFnShape = false
  | [], ctorsAs, sortsss, h => by
    simp only [Ix.Kernel.checkBlockCtors, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ h => nomatch h⟩
  | (ms, cvTa) :: rest, ctorsAs, sortsss, h => by
    unfold Ix.Kernel.checkBlockCtors at h
    obtain ⟨⟨ctorsA, sortss⟩, hc, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨⟨restC, restS⟩, hrest, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hn, hall⟩ := checkDeclCtors_freshAt hc
    obtain ⟨hns, hall'⟩ := checkBlockCtors_freshAt hrest
    refine ⟨by simp only [List.map_cons, hn, hns], ?_⟩
    intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · exact hall
    · exact hall' A hA

theorem classConstOk_freshAt {fe : FEnv md} {cv cv' : ConstantVal md}
    (h : Ix.Kernel.classConstOk ops fe cv = .ok cv') :
    cv' = cv ∧ fe.find? cv.name = none ∧ cv.name.isProjFnShape = false := by
  unfold Ix.Kernel.classConstOk at h
  by_cases h1 : (fe.find? cv.name).isSome = true
  · rw [if_pos h1] at h; exact nomatch h
  simp only [if_neg h1, pure_bind] at h
  have hnone : fe.find? cv.name = none := by
    cases hf : fe.find? cv.name with
    | none => rfl
    | some _ => rw [hf] at h1; exact absurd rfl h1
  by_cases h2 : Ix.Kernel.reservedBasisNames.contains cv.name = true
  · rw [if_pos h2] at h; exact nomatch h
  simp only [if_neg h2, pure_bind] at h
  by_cases h3 : cv.name.isProjFnShape = true
  · rw [if_pos h3] at h; exact nomatch h
  simp only [if_neg h3, pure_bind] at h
  by_cases h4 : Ix.Kernel.LevelParam.nodup cv.levelParams = true
  case neg => rw [if_neg h4] at h; exact nomatch h
  simp only [if_pos h4, pure_bind] at h
  by_cases h5 : cv.type.looseBVarsBounded 0 = true
  case neg => rw [if_neg h5] at h; exact nomatch h
  simp only [if_pos h5, pure_bind] at h
  by_cases h6 : cv.type.hasFvar = true
  · rw [if_pos h6] at h; exact nomatch h
  simp only [if_neg h6, pure_bind] at h
  by_cases h7 : cv.type.allLevelParamsDefined cv.levelParams = true
  case neg => rw [if_neg h7] at h; exact nomatch h
  simp only [if_pos h7, pure_bind] at h
  by_cases h8 : cv.type.constsResolveF fe = true
  case neg => rw [if_neg h8] at h; exact nomatch h
  simp only [if_pos h8, pure_bind] at h
  obtain ⟨stype, -, h⟩ := exceptBind_ok h
  obtain ⟨u, -, h⟩ := exceptBind_ok h
  obtain rfl := Except.ok.inj h
  exact ⟨rfl, hnone, Bool.eq_false_iff.mpr h3⟩

theorem classRecTyOk_freshAt {fe : FEnv md} {g : ClassGen md} {k : Nat} {rc : RecShape md}
    {cvRi cvG : ConstantVal md} {c : Nat}
    (h : Ix.Kernel.classRecTyOk ops fe g k rc cvRi c = .ok cvG) :
    fe.find? cvG.name = none ∧ cvG.name.isProjFnShape = false := by
  unfold Ix.Kernel.classRecTyOk at h
  by_cases h1 : (rc.tgt == (g.cls.getD c default).member.getD k) = true
  case neg => rw [if_neg h1] at h; exact nomatch h
  simp only [if_pos h1, pure_bind] at h
  by_cases h2 : (rc.rP == g.nP + g.slots.length &&
      rc.mI == rc.rP + (g.cls.getD c default).nIdx) = true
  case neg => rw [if_neg h2] at h; exact nomatch h
  simp only [if_pos h2, pure_bind] at h
  obtain ⟨gty, -, h⟩ := exceptBind_ok h
  obtain ⟨cvG', hcg, h⟩ := exceptBind_ok h
  obtain ⟨b, -, h⟩ := exceptBind_ok h
  obtain ⟨rfl, hf, hs⟩ := classConstOk_freshAt hcg
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
  · simp only [↓reduceIte, pure_bind] at h
    obtain rfl := Except.ok.inj h
    exact ⟨hf, hs⟩

theorem classRecTysOk_freshAt {fe : FEnv md} {g : ClassGen md} {k : Nat} :
    ∀ {rcs : List (RecShape md)} {cvs : List (ConstantVal md)} {cs : List Nat}
      {out : List (ConstantVal md)},
      Ix.Kernel.classRecTysOk ops fe g k rcs cvs cs = .ok out →
      ∀ cv ∈ out, fe.find? cv.name = none ∧ cv.name.isProjFnShape = false
  | rc :: rcs, cvRi :: cvs, c :: cs, out, h => by
    unfold Ix.Kernel.classRecTysOk at h
    obtain ⟨x, hx, h⟩ := exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h
    intro cv hcv
    rcases List.mem_cons.mp hcv with rfl | hcv
    · exact classRecTyOk_freshAt hx
    · exact classRecTysOk_freshAt hxs cv hcv
  | [], [], [], out, h => by
    unfold Ix.Kernel.classRecTysOk at h
    obtain rfl := Except.ok.inj h
    intro cv hcv; exact nomatch hcv
  | [], [], _ :: _, _, h => nomatch h
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, h => nomatch h

theorem classRecsRulesOk_memAt {w : Ix.Kernel.StructWalkers md} {feT feR : FEnv md}
    {g : ClassGen md} {recOf : Nat → Option (Key md)} {pw : Ix.Kernel.PropWhen} :
    ∀ {cvs : List (ConstantVal md)} {cs : List Nat}
      {out : List (ConstantVal md × TargetMajor md × List (Expr md))},
      Ix.Kernel.classRecsRulesOk ops w feT feR g recOf pw cvs cs = .ok out →
      ∀ o ∈ out, o.1 ∈ cvs
  | cvG :: cvs, c :: cs, out, h => by
    unfold Ix.Kernel.classRecsRulesOk at h
    obtain ⟨rhss, -, h⟩ := exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (classRecsRulesOk_memAt hxs o ho)
  | [], [], out, h => by
    unfold Ix.Kernel.classRecsRulesOk at h
    obtain rfl := Except.ok.inj h
    intro o ho; exact nomatch ho
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h

theorem genRec_fresh_of {fe : FEnv md} {g : ClassGen md} {k : Nat} {rcs : List (RecShape md)}
    {cvs cvGs : List (ConstantVal md)} {cs cs' : List Nat} {w : Ix.Kernel.StructWalkers md}
    {feT feR : FEnv md} {g' : ClassGen md} {recOf : Nat → Option (Key md)}
    {pw : Ix.Kernel.PropWhen} {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hT : Ix.Kernel.classRecTysOk ops fe g k rcs cvs cs = .ok cvGs)
    (hR : Ix.Kernel.classRecsRulesOk ops w feT feR g' recOf pw cvGs cs' = .ok out) :
    ∀ o ∈ out, fe.find? o.1.name = none ∧ o.1.name.isProjFnShape = false :=
  fun o ho => classRecTysOk_freshAt hT o.1 (classRecsRulesOk_memAt hR o ho)

/-- **The generated recursor stage**: every generated recursor is fresh at the constructors'
environment, with no projection-table shape. -/
theorem genRecCheck_freshAt {fe : FEnv md} {p : BlockShape md} {nestedBit : Bool}
    {params : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {cvTas : List (ConstantVal md)} {block : List (ConstantInfo md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : Ix.Kernel.genRecCheck (Ix.Kernel.ShadowOps.ofOps ops) fe p nestedBit params tbl rd Ms
      cvTas block = .ok out) :
    ∀ o ∈ out, fe.find? o.1.name = none ∧ o.1.name.isProjFnShape = false := by
  unfold Ix.Kernel.genRecCheck at h
  simp only [Ix.Kernel.ShadowOps.ofOps] at h
  repeat' (first
    | (exfalso; exact structThrow_ne_ok h)
    | (exfalso; exact structThrow_ne_ok (by simpa [bind, Except.bind] using h))
    | (obtain ⟨_, _, h⟩ := exceptBind_ok h)
    | (split at h)
    | (simp only at h))
  obtain rfl := Except.ok.inj h
  apply genRec_fresh_of <;> assumption

theorem checkBlockRec_freshAt {env : Env md} {p : BlockParts md} {nested : Bool}
    {params : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {block : List (ConstantInfo md)} {cvTas : List (ConstantVal md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : Ix.Kernel.checkBlockRec ops env p nested params tbl rd Ms block cvTas = .ok out) :
    ∀ o ∈ out, env.find? o.1.name = none ∧ o.1.name.isProjFnShape = false := by
  unfold Ix.Kernel.checkBlockRec at h
  obtain ⟨out₀, hg, h⟩ := exceptBind_ok h
  obtain ⟨_, -, h⟩ := exceptBind_ok h
  obtain rfl := Except.ok.inj h
  intro o ho
  have := genRecCheck_freshAt hg o ho
  rwa [Ix.Kernel.mkFEnv_find?] at this

end Inv

/-! ## Absent names, pulled back through the conses -/

theorem find?_none_of_cons {env : Env md} {c : ConstantInfo md} {n : Key md}
    (h : (⟨c :: env.consts⟩ : Env md).find? n = none) : env.find? n = none := by
  rw [Ix.Kernel.Env.find?_cons] at h
  split at h
  · exact nomatch h
  · exact h

theorem find?_none_consBlockIndsAt {p₁ : BlockShape md} {isRec : Bool} {n : Key md} :
    ∀ {cvTas : List (ConstantVal md)} {i : Nat} {env : Env md},
      (Ix.Kernel.consBlockInds p₁ isRec cvTas i env).find? n = none → env.find? n = none
  | [], _, _, h => h
  | _ :: _, _, _, h => find?_none_of_cons (find?_none_consBlockIndsAt h)

theorem find?_none_consSumCtorsAt {nP : Nat} {n : Key md} :
    ∀ {cs : List (ConstantVal md × Nat)} {env : Env md},
      (Ix.Kernel.consSumCtors nP cs env).find? n = none → env.find? n = none
  | [], _, h => h
  | _ :: _, _, h => find?_none_of_cons (find?_none_consSumCtorsAt h)

theorem find?_none_consBlockCtorsAt {nP : Nat} {n : Key md} :
    ∀ {css : List (List (ConstantVal md × Nat))} {env : Env md},
      (Ix.Kernel.consBlockCtors nP css env).find? n = none → env.find? n = none
  | [], _, h => h
  | _ :: _, _, h => find?_none_consSumCtorsAt (find?_none_consBlockCtorsAt h)

/-! ## Extensions by fresh conses -/

/-- A cons fresh before the base extends any extension of it, unless it names a table of a
structure the base stores. -/
theorem EnvExt.cons_base {env X : Env md} {c : ConstantInfo md} (hX : EnvExt env X)
    (hfresh : env.find? c.name = none)
    (hnt : ∀ {T : Key md} {cv : ConstantVal md} {caps : IndCaps md},
      env.find? T = some (.indInfo cv caps) → c.name ≠ projTableName T) :
    EnvExt env ⟨c :: X.consts⟩ where
  find := fun {k} {c'} h => by
    have hne : c.name ≠ k := fun e => by
      rw [e, h] at hfresh
      exact nomatch hfresh
    rw [Ix.Kernel.Env.find?_cons, if_neg hne]
    exact hX.find h
  tables := fun {T} {cv} {caps} h => by
    rw [Ix.Kernel.Env.find?_cons, if_neg (hnt h)]
    exact hX.tables h

theorem EnvExt.consBlockInds_base {env : Env md} {p₁ : BlockShape md} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal md)} {i : Nat} {X : Env md}, EnvExt env X →
      (∀ cv ∈ cvTas, env.find? cv.name = none ∧ cv.name.isProjFnShape = false) →
      EnvExt env (Ix.Kernel.consBlockInds p₁ isRec cvTas i X)
  | [], _, _, hX, _ => hX
  | cv :: rest, i, X, hX, hf => by
    simp only [Ix.Kernel.consBlockInds]
    exact EnvExt.consBlockInds_base
      (EnvExt.cons_base (c := .indInfo cv (Ix.Kernel.blockCapsAt p₁ i isRec)) hX
        (hf cv List.mem_cons_self).1
        (fun _ => ne_projTableName_of_shape (hf cv List.mem_cons_self).2 _))
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))

theorem EnvExt.consSumCtors_base {env : Env md} {nP : Nat} :
    ∀ {cs : List (ConstantVal md × Nat)} {X : Env md}, EnvExt env X →
      (∀ c ∈ cs, env.find? c.1.name = none ∧ c.1.name.isProjFnShape = false) →
      EnvExt env (Ix.Kernel.consSumCtors nP cs X)
  | [], _, hX, _ => hX
  | c :: rest, X, hX, hf => by
    simp only [Ix.Kernel.consSumCtors]
    exact EnvExt.consSumCtors_base
      (EnvExt.cons_base (c := .ctorInfo c.1 nP c.2) hX (hf c List.mem_cons_self).1
        (fun _ => ne_projTableName_of_shape (hf c List.mem_cons_self).2 _))
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))

theorem EnvExt.consBlockCtors_base {env : Env md} {nP : Nat} :
    ∀ {css : List (List (ConstantVal md × Nat))} {X : Env md}, EnvExt env X →
      (∀ cs ∈ css, ∀ c ∈ cs, env.find? c.1.name = none ∧ c.1.name.isProjFnShape = false) →
      EnvExt env (Ix.Kernel.consBlockCtors nP css X)
  | [], _, hX, _ => hX
  | cs :: rest, X, hX, hf => by
    simp only [Ix.Kernel.consBlockCtors]
    exact EnvExt.consBlockCtors_base (EnvExt.consSumCtors_base hX (hf cs List.mem_cons_self))
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))

theorem EnvExt.consBlockRecsT_base {env : Env md} {find? : Key md → Option (ConstantInfo md)}
    {res : Expr md → Bool} {q : BlockShape md} :
    ∀ {m : Nat} {out : List (ConstantVal md × TargetMajor md × List (Expr md))} {X : Env md},
      EnvExt env X →
      (∀ o ∈ out, env.find? o.1.name = none ∧ o.1.name.isProjFnShape = false) →
      EnvExt env (Ix.Kernel.consBlockRecsT find? res q m out X)
  | _, [], _, hX, _ => hX
  | m, (cv, M, rhss) :: rest, X, hX, hf => by
    simp only [Ix.Kernel.consBlockRecsT]
    exact EnvExt.consBlockRecsT_base
      (EnvExt.cons_base (c := .recInfo cv (q.majorIdxAt m) (q.rulePrefixAt m)
          (Ix.Kernel.tgtStoredRules find? res cv (q.majorIdxAt m) (q.rulePrefixAt m) M rhss)) hX
        (hf _ List.mem_cons_self).1
        (fun _ => ne_projTableName_of_shape (hf _ List.mem_cons_self).2 _))
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))

/-- The tables' stage extends, over an extension, when every structure it tables is not stored
before the block. -/
theorem checkBlockTables_envExt_base {env : Env md} {q : BlockShape md} :
    ∀ {l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)}
      {X X₂ : Env md}, EnvExt env X →
      (∀ e ∈ l, env.find? e.1.cvT.name = none) →
      Ix.Kernel.checkBlockTables (m := CheckM md) q l X = .ok X₂ → EnvExt env X₂
  | [], X, X₂, hX, _, h => by
    simp only [Ix.Kernel.checkBlockTables, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hX
  | (ms, ctorsA, sortss, s) :: rest, X, X₂, hX, hf, h => by
    unfold Ix.Kernel.checkBlockTables at h
    obtain ⟨X', hX', h⟩ := exceptBind_ok h
    have hT : env.find? ms.cvT.name = none := hf _ List.mem_cons_self
    have hX'' : EnvExt env X' := by
      split at hX'
      · split at hX'
        · obtain ⟨bodies, -, -, -, hfresh, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hX'
          refine EnvExt.cons_over hX hfresh ?_
          intro T cv caps hfT e
          have e₁ : projTableName ms.cvT.name = projTableName T := e
          have e' : ms.cvT.name = T := (Ix.Kernel.Key.aux.inj e₁).1
          rw [e', hfT] at hT
          exact nomatch hT
        · obtain rfl := Except.ok.inj hX'; exact hX
      · obtain rfl := Except.ok.inj hX'; exact hX
    exact checkBlockTables_envExt_base hX'' (fun e he => hf e (List.mem_cons_of_mem _ he)) h

/-! ## The record and the route -/

/-- **The uniform installer's record extends the environment**, over a package. -/
theorem declBlockRunJ_envExt {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : DeclBlockRunJ J env block p₀ env₂) : EnvExt env env₂ := by
  obtain ⟨-, -, ops, -, _, -, _, _, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms, kinds,
    nfs, pos, st, isorts, out, out', hInd, hp, hCtors, -, -, -, -, -, -, hRec, hSt, -, hTbl,
    -⟩ := h
  subst hp
  obtain ⟨rfl, ⟨s0, ss, hp₁⟩, hnT, hfT⟩ := blockIndsRunJ_freshAt hInd
  have hX₁ : EnvExt env (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env) :=
    EnvExt.consBlockInds_base (EnvExt.refl env) hfT
  obtain ⟨-, hfC⟩ := blockCtorsRunJ_freshAt hCtors
  have hX₂ := EnvExt.consBlockCtors_base (nP := p₁.nP) hX₁
    (fun cs hcs c hc => ⟨find?_none_consBlockIndsAt (hfC cs hcs c hc).1, (hfC cs hcs c hc).2⟩)
  have hfR := checkBlockRec_freshAt hRec
  obtain ⟨-, -, -, -, -, -, hnames, -⟩ := hSt.inv
  have hX₃ := EnvExt.consBlockRecsT_base (find? := (Ix.Kernel.consBlockCtors p₁.nP ctorsAs
      (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env)).find?)
    (res := (·.constsResolve (Ix.Kernel.consBlockCtors p₁.nP ctorsAs
      (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env)))) (q := p₁) (m := 0) (out := out') hX₂
    (by
      intro o' ho'
      have hmem : o'.1.name ∈ out.map (·.1.name) := by
        rw [← hnames]; exact List.mem_map.mpr ⟨o', ho', rfl⟩
      obtain ⟨o, ho, hno⟩ := List.mem_map.mp hmem
      rw [← hno]
      exact ⟨find?_none_consBlockIndsAt (find?_none_consBlockCtorsAt (hfR o ho).1),
        (hfR o ho).2⟩)
  refine checkBlockTables_envExt_base hX₃ ?_ hTbl
  intro e he
  have hms : e.1 ∈ p₁.members := (List.of_mem_zip he).1
  have hm₀ : e.1.cvT.name ∈ cvTas.map (·.name) := by
    rw [hnT]
    exact List.mem_map.mpr ⟨e.1, by subst hp₁; exact hms, rfl⟩
  obtain ⟨cv, hcv, hn⟩ := List.mem_map.mp hm₀
  rw [← hn]
  exact (hfT cv hcv).1

section Eta

open Ix.Kernel (consBlockInds consBlockCtors blockCapsAt)

/-- **The uniform installer's record keeps the η-families closed**, over a package. -/
theorem declBlockRunJ_etaClosed {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {p₀ : BlockParts md} (hE : EtaFamiliesClosed env)
    (h : DeclBlockRunJ J env block p₀ env₂) : EtaFamiliesClosed env₂ := by
  obtain ⟨hndC, -, ops, -, _, -, _, _, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms,
    kinds, nfs, pos, st, isorts, rs, rs', hInd, hp, hCtors, -, -, -, -, -, -, hRec, hSt, -,
    hTbl, -⟩ := h
  subst hp
  obtain ⟨rfl, ⟨s0, ss, hp₁⟩, hnT, hfT₀⟩ := blockIndsRunJ_freshAt hInd
  have hlenCv : cvTas.length = p₁.members.length := by
    have := congrArg List.length hnT
    simp only [List.length_map] at this
    rw [this, hp₁]; rfl
  have hfT : ∀ cv ∈ cvTas, env.find? cv.name = none := fun cv hcv => (hfT₀ cv hcv).1
  obtain ⟨hnames₀, hfC₀⟩ := blockCtorsRunJ_freshAt hCtors
  have hfC : ∀ A ∈ ctorsAs, ∀ cA ∈ A,
      (consBlockInds p₁ isRec cvTas 0 env).find? cA.1.name = none :=
    fun A hA cA hcA => (hfC₀ A hA cA hcA).1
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
  have hEC : EtaFamiliesClosed (consBlockCtors p₁.nP ctorsAs
      (consBlockInds p₁ isRec cvTas 0 env)) := by
    intro T cvT caps hf he hr
    have hf₁ := consBlockCtors_find?_indInfo hf
    rcases Ix.Kernel.find?_consBlockInds_indInfo hf₁ with ⟨j, hj, -, hcaps⟩ | hf₀
    · subst hcaps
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
      match hcs : p₁.members[j].ctors with
      | [c] =>
        rw [hcs] at hcAeq
        match ctorsA, hcAeq with
        | [cA], hcAeq =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
            and_true] at hcAeq
          refine ⟨c.1.name, cA.1, by rw [blockCapsAt, hgetD, hcs], ?_⟩
          rw [blockCapsAt, hgetD, hcs]
          show (consBlockCtors p₁.nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)).find? c.1.name
            = some (.ctorInfo cA.1 p₁.nP c.2)
          rw [← hcAeq.1, ← hcAeq.2]
          exact consBlockCtors_find?_mem hndAll (List.mem_of_getElem? hcA) List.mem_cons_self
        | [], hcAeq => simp at hcAeq
        | _ :: _ :: _, hcAeq => simp at hcAeq
      | [] => rw [blockCapsAt, hgetD, hcs] at he; exact nomatch he
      | _ :: _ :: _ => rw [blockCapsAt, hgetD, hcs] at he; exact nomatch he
    · obtain ⟨C, cvC, hC, hfC₀⟩ := hE T cvT caps hf₀ he hr
      refine ⟨C, cvC, hC, ?_⟩
      have hf₁C : (consBlockInds p₁ isRec cvTas 0 env).find? C
          = some (.ctorInfo cvC caps.etaParams caps.etaFields) := by
        rw [consBlockInds_find?_of_ne]
        · exact hfC₀
        · intro cv hcv hh
          have := hfT cv hcv
          rw [hh, hfC₀] at this
          exact nomatch this
      rw [consBlockCtors_find?_of_ne]
      · exact hf₁C
      · intro A hA hmem
        obtain ⟨cA, hcA, hn⟩ := List.mem_map.mp hmem
        have := hfC A hA cA hcA
        rw [hn, hf₁C] at this
        exact nomatch this
  have hfresh : ∀ o ∈ rs,
      (consBlockCtors p₁.nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)).find? o.1.name
        = none := fun o ho => (checkBlockRec_freshAt hRec o ho).1
  obtain ⟨-, -, -, -, -, -, hnames', -⟩ := hSt.inv
  refine checkBlockTables_etaClosed ?_ hTbl
  refine EtaFamiliesClosed.keep hEC (consBlockRecsT_extEta (ExtEta.refl _) fun r hr => ?_)
  obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hr
  have hmem : o'.1.name ∈ rs.map (·.1.name) := by
    rw [← hnames']; exact List.mem_map.mpr ⟨o', ho', rfl⟩
  obtain ⟨o, ho, hno⟩ := List.mem_map.mp hmem
  rw [← hno]
  exact hfresh o ho

/-- **The uniform installer's route keeps the η-families closed**, over a package. -/
theorem blockRouteJ_etaClosed {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hE : EtaFamiliesClosed env)
    (h : BlockRouteJ J env block nP env₂) : EtaFamiliesClosed env₂ := by
  obtain ⟨_, -, hR⟩ := h
  exact declBlockRunJ_etaClosed hE hR

end Eta

/-- **The uniform installer's route extends the environment**, over a package. -/
theorem blockRouteJ_envExt {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (h : BlockRouteJ J env block nP env₂) :
    EnvExt env env₂ := by
  obtain ⟨_, -, hR⟩ := h
  exact declBlockRunJ_envExt hR

/-! ## Another package -/

/-- **The record over a package whose relations include the first's.** -/
theorem DeclBlockRunJ.mono {J₁ J₂ : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (hannot : ∀ env d e e', J₁.annot env d e e' → J₂.annot env d e e')
    (hinfer : ∀ env d e t, J₁.infer env d e t → J₂.infer env d e t)
    (hdefeq : ∀ env d a b, J₁.defeq env d a b → J₂.defeq env d a b)
    (hsort : ∀ env d t u, J₁.sort env d t u → J₂.sort env d t u)
    (hwhnf : ∀ env d e w, J₁.whnf env d e w → J₂.whnf env d e w)
    (h : DeclBlockRunJ J₁ env block p₀ env₂) : DeclBlockRunJ J₂ env block p₀ env₂ := by
  obtain ⟨hnd₁, hnd₂, ops, hJ, eqLvl, heqLvl, rootFuel, seedFuel, isRec, env₁, cvTas, p₁, p, ctorsAs,
    sortsss, ctx, holes, rd, Ms, kinds, nfs, pos, st, isorts, out, out', hInd, hp, hCtors, rest⟩ := h
  exact ⟨hnd₁, hnd₂, ops, hJ.mono hannot hinfer hdefeq hsort hwhnf, eqLvl, heqLvl, rootFuel,
    seedFuel, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms, kinds, nfs, pos, st,
    isorts, out, out', hInd.mono hannot hinfer hdefeq hsort, hp,
    hCtors.mono hannot hinfer hdefeq hsort, rest⟩

/-- **The route over a package whose relations include the first's.** -/
theorem BlockRouteJ.mono {J₁ J₂ : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat}
    (hannot : ∀ env d e e', J₁.annot env d e e' → J₂.annot env d e e')
    (hinfer : ∀ env d e t, J₁.infer env d e t → J₂.infer env d e t)
    (hdefeq : ∀ env d a b, J₁.defeq env d a b → J₂.defeq env d a b)
    (hsort : ∀ env d t u, J₁.sort env d t u → J₂.sort env d t u)
    (hwhnf : ∀ env d e w, J₁.whnf env d e w → J₂.whnf env d e w)
    (h : BlockRouteJ J₁ env block nP env₂) : BlockRouteJ J₂ env block nP env₂ := by
  obtain ⟨p₀, hp, hR⟩ := h
  exact ⟨p₀, hp, hR.mono hannot hinfer hdefeq hsort hwhnf⟩

end Ix.Kernel.Semantics
