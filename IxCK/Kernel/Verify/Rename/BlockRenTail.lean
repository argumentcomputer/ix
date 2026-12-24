module

public import IxCK.Kernel.Verify.Rename.BlockBase

@[expose] public section

/-!
# The renaming walk through the uniform installer: the tail (`BlockRenTail`)

The tail stages of `checkBlockTail` (`IxCK/Kernel/Inductives/BlockTail.lean`)
at a renamed block over related environments: the stream recursor checks
(`streamRecsCheck`, Gate G1/G6), the checked recursors consed with their stored
rules (`consBlockRecsT`), the projection tables (`checkBlockTables`), and the
nesting bit (`blockNestedBit`).
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}
variable {L : Env md → Env md' → Prop} [LinkPush P f L]
variable {ops : (CheckerOps md) (CheckM md)} {ops' : (CheckerOps md') (CheckM md')}

namespace RenTail

/-! ## Key-free readers of the shape -/

theorem recKExpected_map (p : BlockShape md) (auxCount : Nat) (member? : Option Nat) :
    recKExpected (p.mapKeys f) auxCount member? = recKExpected p auxCount member? := by
  cases member? with
  | none => rfl
  | some n =>
    cases n with
    | succ n => rfl
    | zero =>
      simp only [recKExpected, BlockShape.mapKeys_k, BlockShape.mapKeys_isProp]
      rcases p with ⟨members, recs, nP, elim, resSort, large, isProp⟩
      rcases members with _ | ⟨⟨cvT, nIdx, ctors⟩, _ | ⟨m₂, rest⟩⟩
      · rfl
      · rcases ctors with _ | ⟨⟨c, nF⟩, _ | ⟨c₂, cs⟩⟩ <;> rfl
      · rfl

/-! ## `forIn` over a renamed list -/

theorem forIn_map_sim {α α' : Type} (g : α → α') (F : α → PUnit → CheckM md (ForInStep PUnit))
    (F' : α' → PUnit → CheckM md' (ForInStep PUnit))
    (h : ∀ a, SimV (F a PUnit.unit) (F' (g a) PUnit.unit)) :
    ∀ l : List α, SimV (forIn l PUnit.unit F) (forIn (l.map g) PUnit.unit F')
  | [] => by
    rw [List.map_nil, List.forIn_nil, List.forIn_nil]
    exact SimV.pureT _
  | a :: l => by
    rw [List.map_cons, List.forIn_cons, List.forIn_cons]
    refine SimE.bind (h a) (fun s _ => ?_)
    cases s with
    | done b => exact SimV.pureT b
    | yield b => exact forIn_map_sim g F F' h l

/-! ## The stream recursor checks -/

theorem streamRulesShape_sim (hf : InjOn f P) (recName : Key md) (recName' : Key md') :
    ∀ (rs : List (RecRule md)) (cs : List (ConstantVal md × Nat)), (∀ r ∈ rs, r.Good P) →
      CtorsGood P cs →
      SimV (streamRulesShape (m := CheckM md) recName rs cs)
        (streamRulesShape (m := CheckM md') recName' (rs.map (RecRule.mapKeys f)) (ctorsMap f cs))
  | [], [], _, _ => SimV.pureT ()
  | r :: rs, c :: cs, hr, hc => by
    have hr0 := hr r List.mem_cons_self
    have hc' := ctorsGood_cons.mp hc
    simp only [List.map_cons, ctorsMap_cons, streamRulesShape]
    have hb : ((r.mapKeys f).ctor == (c.1.mapKeys f).name && (r.mapKeys f).nfields == c.2) =
        (r.ctor == c.1.name && r.nfields == c.2) := by
      show (r.ctor.map f == c.1.name.map f && r.nfields == c.2) = _
      rw [Key.map_beq hf hr0.1 hc'.1.1]
    rw [hb]
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
    exact streamRulesShape_sim hf recName recName' rs cs
      (fun r' h => hr r' (List.mem_cons_of_mem _ h)) hc'.2
  | [], _ :: _, _, _ => SimE.throw'
  | _ :: _, [], _, _ => SimE.throw'

theorem streamRecKCheck_sim (p : BlockShape md) (auxCount : Nat) (rc : RecShape md)
    (M : TargetMajor md) :
    SimV (streamRecKCheck (m := CheckM md) p auxCount rc M)
      (streamRecKCheck (m := CheckM md') (p.mapKeys f) auxCount (rc.mapKeys f) (M.mapKeys f)) := by
  unfold streamRecKCheck
  simp only [recKExpected_map, TargetMajor.mapKeys_member, RecShape.mapKeys_rules]
  refine SimE.bind (forIn_map_sim (RecRule.mapKeys f) _ _ (fun rl => ?_) rc.rules)
    (fun _ _ => SimV.pureT ())
  exact SimE.ite Iff.rfl (fun _ => SimE.throw_bind) (fun _ => SimV.pureT _)

theorem streamRuleBinds_sim (recName : Key md) (recName' : Key md') (rP : Nat) (r : RecRule md) :
    SimV (streamRuleBinds (m := CheckM md) recName rP r)
      (streamRuleBinds (m := CheckM md') recName' rP (r.mapKeys f)) := by
  unfold streamRuleBinds
  have hb : ((r.mapKeys f).rhs.stripLams (rP + (r.mapKeys f).nfields)).isSome =
      (r.rhs.stripLams (rP + r.nfields)).isSome := by
    show ((r.rhs.mapKeys f).stripLams (rP + r.nfields)).isSome = _
    rw [Expr.stripLams_mapKeys, Option.isSome_map]
  rw [hb]
  exact SimE.ite Iff.rfl (fun _ => SimV.pureT ()) (fun _ => SimE.throw')

theorem streamRuleAgree_sim (hops : OpsSim P f L ops ops') {e : Env md} {e' : Env md'}
    (hE : EnvRelG P f L e e') (recName ctorName : Key md) (recName' ctorName' : Key md')
    (lps : List LevelParam) {s g : Expr md} (hs : s.Good P) (hg : g.Good P) :
    SimV (streamRuleAgree ops (mkFEnv e) recName ctorName lps s g)
      (streamRuleAgree ops' (mkFEnv e') recName' ctorName' lps (s.mapKeys f) (g.mapKeys f)) := by
  unfold streamRuleAgree
  simp only [mkFEnv_env, constsResolveF_eq, exprEqGeran_map hE.inj hs hg,
    Expr.looseBVarsBounded_mapKeys, Expr.hasFvar_mapKeys, Expr.allLevelParamsDefined_mapKeys]
  refine SimE.ite Iff.rfl (fun _ => SimV.pureT ()) (fun _ => ?_)
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.bind (hops.annotate hE 0 s hs) (fun sA hsA => ?_)
  simp only [Expr.allLevelParamsDefined_mapKeys, constsResolve_ren hE hsA]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.bind (hops.inferType hE 0 sA hsA) (fun st hst => ?_)
  refine SimE.bind (hops.inferType hE 0 g hg) (fun gt hgt => ?_)
  refine SimE.bind (hops.isDefEq hE 0 st gt hst hgt) (fun b _ => ?_)
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.bind (hops.isDefEq hE 0 sA g hsA hg) (fun b' _ => ?_)
  exact SimE.ite Iff.rfl (fun _ => SimV.pureT ()) (fun _ => SimE.throw')

theorem streamRulesCheck_sim (hops : OpsSim P f L ops ops') {e : Env md} {e' : Env md'}
    (hE : EnvRelG P f L e e') (recName : Key md) (recName' : Key md') (lps : List LevelParam)
    (rP : Nat) :
    ∀ (rs : List (RecRule md)) (gs : List (Expr md)), (∀ r ∈ rs, r.Good P) → Expr.GoodList P gs →
      SimV (streamRulesCheck ops (mkFEnv e) recName lps rP rs gs)
        (streamRulesCheck ops' (mkFEnv e') recName' lps rP (rs.map (RecRule.mapKeys f))
          (gs.map (Expr.mapKeys f)))
  | r :: rs, g :: gs, hr, hg => by
    simp only [Expr.goodList_cons] at hg
    have hr0 := hr r List.mem_cons_self
    simp only [List.map_cons, streamRulesCheck]
    refine SimE.bind (streamRuleBinds_sim recName recName' rP r) (fun _ _ => ?_)
    refine SimE.bind (streamRuleAgree_sim hops hE recName r.ctor recName' _ lps hr0.2.2 hg.1)
      (fun _ _ => ?_)
    exact streamRulesCheck_sim hops hE recName recName' lps rP rs gs
      (fun r' h => hr r' (List.mem_cons_of_mem _ h)) hg.2
  | [], [], _, _ => SimV.pureT ()
  | [], _ :: _, _, _ => SimE.throw'
  | _ :: _, [], _, _ => SimE.throw'

theorem streamRecCheck_sim (hops : OpsSim P f L ops ops') {e : Env md} {e' : Env md'}
    (hE : EnvRelG P f L e e') (p : BlockShape md) (auxCount : Nat) {rc : RecShape md}
    (hrc : rc.Good P) {g : ConstantVal md × TargetMajor md × List (Expr md)}
    (hg : g.1.Good P ∧ g.2.1.Good P ∧ Expr.GoodList P g.2.2) :
    SimV (streamRecCheck ops (mkFEnv e) p auxCount rc g)
      (streamRecCheck ops' (mkFEnv e') (p.mapKeys f) auxCount (rc.mapKeys f)
        (g.1.mapKeys f, g.2.1.mapKeys f, g.2.2.map (Expr.mapKeys f))) := by
  unfold streamRecCheck
  refine SimE.bind (streamRulesShape_sim hE.inj rc.cvR.name (rc.mapKeys f).cvR.name rc.rules
    g.2.1.ctors hrc.2 hg.2.1.2.2.1) (fun _ _ => ?_)
  refine SimE.bind (streamRecKCheck_sim p auxCount rc g.2.1) (fun _ _ => ?_)
  exact streamRulesCheck_sim hops hE g.1.name (g.1.name.map f) g.1.levelParams rc.rP rc.rules
    g.2.2 hrc.2 hg.2.2

/-! ## The stored rules -/

theorem map_lowerBVars_mapKeys (l : List (Expr md)) (n c : Nat) :
    (l.map (Expr.mapKeys f)).map (Expr.lowerBVars n c) =
      (l.map (Expr.lowerBVars n c)).map (Expr.mapKeys f) := by
  simp [List.map_map, Function.comp_def, Expr.mapKeys_lowerBVars]

theorem map_liftLooseBVars_mapKeys (l : List (Expr md)) (n c : Nat) :
    (l.map (Expr.mapKeys f)).map (Expr.liftLooseBVars n c) =
      (l.map (Expr.liftLooseBVars n c)).map (Expr.mapKeys f) := by
  simp [List.map_map, Function.comp_def, Expr.mapKeys_liftLooseBVars]

theorem goodList_map_lowerBVars {l : List (Expr md)} (h : Expr.GoodList P l) (n c : Nat) :
    Expr.GoodList P (l.map (Expr.lowerBVars n c)) := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (h y hy).lowerBVars n c

theorem goodList_map_liftLooseBVars {l : List (Expr md)} (h : Expr.GoodList P l) (n c : Nat) :
    Expr.GoodList P (l.map (Expr.liftLooseBVars n c)) := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (h y hy).liftLooseBVars n c

/-- The guard on a nested rule's instantiations, at renamed pins. -/
theorem pins_all_map {envS : Env md} {envS' : Env md'} (hES : EnvRelG P f L envS envS')
    {pins : List (Expr md)} (hp : Expr.GoodList P pins) (rP : Nat) (lps : List LevelParam) :
    (pins.map (Expr.mapKeys f)).all (fun p => !p.hasFvar && p.looseBVarsBounded rP &&
        p.constsResolve envS' && p.allLevelParamsDefined lps) =
      pins.all (fun p => !p.hasFvar && p.looseBVarsBounded rP && p.constsResolve envS &&
        p.allLevelParamsDefined lps) := by
  rw [List.all_map]
  exact List.all_congr_mem' fun p hpm => by
    simp only [Function.comp, Expr.hasFvar_mapKeys, Expr.looseBVarsBounded_mapKeys,
      constsResolve_ren hES (hp p hpm), Expr.allLevelParamsDefined_mapKeys]

theorem nestedRuleSyn_map {env : Env md} {env' : Env md'} (hE : EnvRelG P f L env env')
    (lps : List LevelParam) {tyA : Expr md} (hty : tyA.Good P) (mI rP cnP : Nat) :
    nestedRuleSyn (·.constsResolve env') lps (tyA.mapKeys f) mI rP cnP =
      (nestedRuleSyn (·.constsResolve env) lps tyA mI rP cnP).map
        (fun s => (s.1, s.2.map (Expr.mapKeys f))) := by
  have hf := hE.inj
  unfold nestedRuleSyn
  rw [Expr.stripPis_mapKeys]
  by_cases hc : rP ≤ mI
  · rw [if_pos hc, if_pos hc]
    cases hs : tyA.stripPis mI with
    | none => rfl
    | some q =>
      obtain ⟨bs, b⟩ := q
      obtain ⟨_, hb⟩ := Expr.stripPis_good hty hs
      cases b with
      | forallE dom body bm =>
        simp only [Expr.Good] at hb
        have hdom := hb.1
        simp only [Option.map_some, Expr.mapTele, Expr.mapKeys]
        rw [← Expr.mapKeys_getAppFn]
        cases hg : dom.getAppFn with
        | const D lvls =>
          have hargs := hdom.getAppArgs
          simp only [Expr.mapKeys, Expr.getAppArgs_mapKeys, List.length_map, ← List.map_take,
            ← List.map_drop, map_lowerBVars_mapKeys, map_liftLooseBVars_mapKeys]
          have hpins := goodList_map_lowerBVars (hargs.take cnP) (mI - rP) 0
          rw [list_beq_mapKeys hf (hargs.take cnP) (goodList_map_liftLooseBVars hpins (mI - rP) 0),
            Expr.map_mapKeys_beq_bvars, pins_all_map hE hpins rP lps]
          split <;> rfl
        | _ => rfl
      | _ => rfl
  · rw [if_neg hc, if_neg hc]
    rfl

theorem nestedRuleSyn_good {resolves : Expr md → Bool} {lps : List LevelParam} {tyA : Expr md}
    (hty : tyA.Good P) {mI rP cnP : Nat} {s : List Level × List (Expr md)}
    (h : nestedRuleSyn resolves lps tyA mI rP cnP = some s) : Expr.GoodList P s.2 := by
  unfold nestedRuleSyn at h
  split at h
  · split at h
    · next bs dom body bm hs =>
      obtain ⟨_, hb⟩ := Expr.stripPis_good hty hs
      simp only [Expr.Good] at hb
      split at h
      · dsimp only at h
        split at h
        · cases h
          exact goodList_map_lowerBVars (hb.1.getAppArgs.take cnP) _ 0
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

theorem auxRuleFireR_map {env : Env md} {env' : Env md'} (hE : EnvRelG P f L env env')
    {cv : ConstantVal md} (hcv : cv.Good P) (mI rP nPc : Nat) :
    auxRuleFireR (·.constsResolve env') (cv.mapKeys f) mI rP nPc =
      (auxRuleFireR (·.constsResolve env) cv mI rP nPc).mapKeys f := by
  unfold auxRuleFireR
  rw [ConstantVal.mapKeys_levelParams, ConstantVal.mapKeys_type, nestedRuleSyn_map hE _ hcv.2]
  cases nestedRuleSyn (·.constsResolve env) cv.levelParams cv.type mI rP nPc with
  | none => rfl
  | some s =>
    obtain ⟨lvls, pins⟩ := s
    rfl

theorem auxRuleFireR_good {resolves : Expr md → Bool} {cv : ConstantVal md} (hcv : cv.Good P)
    (mI rP nPc : Nat) : (auxRuleFireR resolves cv mI rP nPc).Good P := by
  unfold auxRuleFireR
  cases h : nestedRuleSyn resolves cv.levelParams cv.type mI rP nPc with
  | none => trivial
  | some s =>
    obtain ⟨lvls, pins⟩ := s
    exact nestedRuleSyn_good hcv.2 h

theorem tgtStoredRules_map {env : Env md} {env' : Env md'} (hE : EnvRelG P f L env env')
    {cv : ConstantVal md} (hcv : cv.Good P) (mI rP : Nat) {M : TargetMajor md} (hM : M.Good P)
    {rhss : List (Expr md)} (hr : Expr.GoodList P rhss) :
    tgtStoredRules env'.find? (·.constsResolve env') (cv.mapKeys f) mI rP (M.mapKeys f)
        (rhss.map (Expr.mapKeys f)) =
      (tgtStoredRules env.find? (·.constsResolve env) cv mI rP M rhss).map (RecRule.mapKeys f) := by
  unfold tgtStoredRules
  simp only [ConstantVal.mapKeys_name, ConstantVal.mapKeys_type, TargetMajor.mapKeys_nPc,
    TargetMajor.mapKeys_ctors, TargetMajor.mapKeys_member, ctorsMap]
  rw [sumRules_ren hE hcv.1 M.nPc mI rP cv.type M.ctors rhss hM.2.2.1 hr]
  cases M.member with
  | some _ => rfl
  | none =>
    simp only [List.map_map, auxRuleFireR_map hE hcv]
    rfl

theorem tgtStoredRules_good {find? : Key md → Option (ConstantInfo md)}
    {resolves : Expr md → Bool} {cv : ConstantVal md} (hcv : cv.Good P) (mI rP : Nat)
    {M : TargetMajor md} (hM : M.Good P) {rhss : List (Expr md)} (hr : Expr.GoodList P rhss) :
    ∀ r ∈ tgtStoredRules find? resolves cv mI rP M rhss, r.Good P := by
  have h := sumRules_good (find? := find?) (recName := cv.name) M.nPc mI rP cv.type M.ctors rhss
    hM.2.2.1 hr
  unfold tgtStoredRules
  dsimp only
  cases M.member with
  | some _ => exact h
  | none =>
    intro r hr'
    simp only [List.mem_map] at hr'
    obtain ⟨rl, hrl, rfl⟩ := hr'
    exact ⟨(h rl hrl).1, auxRuleFireR_good hcv mI rP M.nPc, (h rl hrl).2.2⟩

end RenTail

/-! ## Deliverables -/

/-- **The nesting bit at a renamed block** is the original's. -/
theorem blockNestedBit_map (p : BlockShape md) (kinds : List (List (List NestFieldKind))) :
    blockNestedBit (p.mapKeys f) kinds = blockNestedBit p kinds := by
  unfold blockNestedBit
  rw [BlockShape.mapKeys_k, BlockShape.mapKeys_recs, List.any_map]
  rfl

/-- **The stream recursor checks at a renamed block** (Gate G1/G6, `#645`). -/
theorem streamRecsCheck_sim (hops : OpsSim P f L ops ops') {e : Env md} {e' : Env md'}
    (hE : EnvRelG P f L e e') {p : BlockShape md} (_hp : p.Good P) (n : Nat)
    {rcs : List (RecShape md)} (hrcs : ∀ rc ∈ rcs, rc.Good P)
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))} (hout : RecOutGood P out) :
    SimV (streamRecsCheck ops (mkFEnv e) p n rcs out)
      (streamRecsCheck ops' (mkFEnv e') (p.mapKeys f) n (rcs.map (RecShape.mapKeys f))
        (recOutMap f out)) := by
  induction rcs generalizing out with
  | nil =>
    cases out with
    | nil => exact SimV.pureT ()
    | cons g gs => exact SimE.throw'
  | cons rc rcs ih =>
    cases out with
    | nil => exact SimE.throw'
    | cons g gs =>
      have hg := hout g List.mem_cons_self
      have hgs : RecOutGood P gs := fun x hx => hout x (List.mem_cons_of_mem _ hx)
      rw [show recOutMap f (g :: gs) =
        (g.1.mapKeys f, g.2.1.mapKeys f, g.2.2.map (Expr.mapKeys f)) :: recOutMap f gs from rfl]
      simp only [List.map_cons, streamRecsCheck]
      refine SimE.bind (RenTail.streamRecCheck_sim hops hE p n (hrcs rc List.mem_cons_self) hg)
        (fun _ _ => ?_)
      exact ih (fun rc' h => hrcs rc' (List.mem_cons_of_mem _ h)) hgs

/-- **The checked recursors consed with their stored rules, at a renamed block.** -/
theorem consBlockRecsT_rel {env : Env md} {env' : Env md'} (hE : EnvRelG P f L env env')
    {p : BlockShape md} (_hp : p.Good P) :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))), RecOutGood P out →
      ∀ {e₀ : Env md} {e₀' : Env md'}, EnvRelG P f L e₀ e₀' →
        EnvRelG P f L (consBlockRecsT env.find? (·.constsResolve env) p m out e₀)
          (consBlockRecsT env'.find? (·.constsResolve env') (p.mapKeys f) m (recOutMap f out) e₀')
  | _, [], _, _, _, h₀ => h₀
  | m, (cv, M, rhss) :: rest, hout, e₀, e₀', h₀ => by
    have hx := hout (cv, M, rhss) List.mem_cons_self
    have hrest : RecOutGood P rest := fun x hx' => hout x (List.mem_cons_of_mem _ hx')
    rw [show recOutMap f ((cv, M, rhss) :: rest) =
      (cv.mapKeys f, M.mapKeys f, rhss.map (Expr.mapKeys f)) :: recOutMap f rest from rfl]
    simp only [consBlockRecsT, BlockShape.mapKeys_majorIdxAt, BlockShape.mapKeys_rulePrefixAt,
      RenTail.tgtStoredRules_map hE hx.1 _ _ hx.2.1 hx.2.2]
    exact consBlockRecsT_rel hE _hp (m + 1) rest hrest
      (h₀.push (c := .recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
        (tgtStoredRules env.find? (·.constsResolve env) cv (p.majorIdxAt m) (p.rulePrefixAt m) M
          rhss))
        ⟨hx.1, RenTail.tgtStoredRules_good hx.1 _ _ hx.2.1 hx.2.2⟩)

/-- **The projection tables at a renamed block.** -/
theorem checkBlockTables_sim {p : BlockShape md} (hp : p.Good P) :
    ∀ (l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))),
      (∀ x ∈ l, x.1.Good P ∧ CtorsGood P x.2.1) →
      ∀ {env : Env md} {env' : Env md'}, EnvRelG P f L env env' →
        SimR (EnvRelG P f L) (checkBlockTables (m := CheckM md) p l env)
          (checkBlockTables (m := CheckM md') (p.mapKeys f)
            (l.map fun x => (x.1.mapKeys f, ctorsMap f x.2.1, x.2.2)) env')
  | [], _, _, _, hE => SimR.pure' hE
  | (ms, ctorsA, sortss) :: rest, hl, env, env', hE => by
    have hx := hl _ List.mem_cons_self
    have hms : ms.Good P := hx.1
    have hcs : CtorsGood P ctorsA := hx.2
    have hk : ∀ {e₁ : Env md} {e₁' : Env md'}, EnvRelG P f L e₁ e₁' →
        SimR (EnvRelG P f L) (checkBlockTables (m := CheckM md) p rest e₁)
          (checkBlockTables (m := CheckM md') (p.mapKeys f)
            (rest.map fun x => (x.1.mapKeys f, ctorsMap f x.2.1, x.2.2)) e₁') :=
      fun h₁ => checkBlockTables_sim hp rest (fun x h => hl x (List.mem_cons_of_mem _ h)) h₁
    simp only [List.map_cons, checkBlockTables]
    rcases ctorsA with _ | ⟨cA, _ | ⟨cB, cs⟩⟩ <;> rcases sortss with _ | ⟨sorts, _ | ⟨s₂, ss⟩⟩ <;>
      first
      | exact SimR.bind (SimR.pure' hE) (fun _ _ h₁ => hk h₁)
      | skip
    have hcA : cA.1.Good P := (ctorsGood_cons.mp hcs).1
    simp only [ctorsMap_cons, ctorsMap_nil, MemberShape.mapKeys_nIdx, MemberShape.mapKeys_cvT,
      ConstantVal.mapKeys_name, ConstantVal.mapKeys_type, BlockShape.mapKeys_lps,
      BlockShape.mapKeys_nP, BlockShape.mapKeys_resSort, structProjGuards_map]
    refine SimR.bind (R₁ := EnvRelG P f L) ?_ (fun _ _ h₁ => hk h₁)
    refine SimR.ite Iff.rfl (fun _ => ?_) (fun _ => SimR.pure' hE)
    exact checkStructProjTable_sim hE hms.1.1 hcA.1 p.lps p.nP cA.2 p.resSort _ 1 hcA

end Ix.Kernel
