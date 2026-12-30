module

public import IxCK.Kernel.Verify.Cached.KnotExt
public import IxCK.Kernel.Verify.Cached.KnotExt.EnvClosed
public import IxCK.Kernel.Verify.Cached.BlockExt.Inds
public import IxCK.Kernel.Verify.Cached.BlockExt.CtorsPos
public import IxCK.Kernel.Verify.Cached.BlockExt.RecTail
public import IxCK.Kernel.Cached.Installed

public section

/-!
# Capstone closed-extension transport for `checkBlockS` and `annotDeclStep`

Ties together `coreKnotI_ext` (`KnotExt`), `EnvClosed`, `BlockExt/Inds`,
`BlockExt/CtorsPos`, and `BlockExt/RecTail` into:

* `blockInputsClosed` and `blockStrLitSafe`: O(|block|) executable worker-side
  guards ensuring raw input expressions resolve at their first annotation stage
  and string-literal support is invariant across former/constructor installs;
* `NoOrphanProjAux`: zero-cost inductive invariant maintained across every
  `annotDeclStep` and `InstallRun` from `Env.empty`, discharging all universal
  `projTableName` / `projFnName` side conditions at commit time;
* `checkBlockS_ext_closed`: unconditional closed-extension transport for
  `checkBlockS`;
* `annotDeclStep_ind_of_ext`: commit-time Phase-A transport transferring a
  worker-verified `checkBlockS` run directly to
  `annotDeclStep mode ev (pos, fe₂, pend) (.indDecl block nP) s`.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-! ## Section 1: Executable worker guards and `NoOrphanProjAux` -/

section Guards

/-- Structural resolution check for a recursor motive parameter argument `e`
before `targetCanonParams params`: every `.fvar i _` has `i < nP` (so
`targetCanonParams params` replaces it with `params[i]`, ignoring its raw
annotation) and every constant, projection structure, and literal resolves
under `f`. -/
@[expose] def constsResolveMotiveBy (f : Key md → Bool) (nP : Nat) : Expr md → Bool
  | .bvar _ | .sort _ => true
  | .lit (.natVal _) => f natName && f natZeroName && f natSuccName
  | .lit (.strVal _) =>
    f natName && f natZeroName && f natSuccName &&
    f stringName && f stringOfListName &&
    f listName && f listNilName && f listConsName &&
    f charName && f charOfNatName
  | .const nm _ => f nm
  | .fvar i _ => decide (i < nP)
  | .app a b => constsResolveMotiveBy f nP a && constsResolveMotiveBy f nP b
  | .lam t b _ | .forallE t b _ =>
    constsResolveMotiveBy f nP t && constsResolveMotiveBy f nP b
  | .letE t v b _ =>
    constsResolveMotiveBy f nP t && constsResolveMotiveBy f nP v &&
    constsResolveMotiveBy f nP b
  | .proj sn _ s => f sn && constsResolveMotiveBy f nP s

/-- Executable O(|block|) syntactic check that a recognised inductive block's
raw input expressions resolve at the stage where `checkBlockS` first annotates
them:
* every type former resolves in `fe`;
* every constructor resolves in `fe ∪ formers`;
* every recursor motive parameter argument (from `classRead` at `fe`) has
  `constsResolveMotiveBy (fe ∪ formers) p₀.nP`;
* every recursor type resolves in `fe ∪ formers ∪ ctors`;
* every recursor rule RHS resolves in `fe ∪ formers ∪ ctors ∪ recs`. -/
@[expose] def blockInputsClosed (fe : FEnv md) (p₀ : BlockParts md) : Bool :=
  let has0 (n : Key md) : Bool := (fe.find? n).isSome
  let has1 (n : Key md) : Bool := has0 n || p₀.memberNames.contains n
  let ctorNames := p₀.allCtors.map (·.1.name)
  let has2 (n : Key md) : Bool := has1 n || ctorNames.contains n
  let recNames := p₀.recs.map (·.cvR.name)
  let hasR (n : Key md) : Bool := has2 n || recNames.contains n
  p₀.members.all (fun ms => ms.cvT.type.constsResolveBy has0) &&
  p₀.allCtors.all (fun c => c.1.type.constsResolveBy has1) &&
  (match classRead p₀.nP (classNPcOf p₀.toBlockShape fe) p₀.recs with
   | some rd => rd.classes.all fun k => k.ds.all fun d =>
       constsResolveMotiveBy has1 p₀.nP d
   | none => true) &&
  p₀.recs.all (fun rc =>
    rc.cvR.type.constsResolveBy has2 &&
    rc.rules.all (fun rl => rl.rhs.constsResolveBy hasR))

/-- Executable guard ensuring `strLitSupportedF` is invariant across the
block's former and constructor installs: either string literals are already
supported in `fe` (O(1) fast path), or none of the block's former/constructor
names touches `strLitKeyList`. -/
@[expose] def blockStrLitSafe (fe : FEnv md) (p₀ : BlockParts md) : Bool :=
  strLitSupportedF fe ||
  (p₀.memberNames.all (fun n => !strLitKeyList.contains n) &&
   p₀.allCtors.all (fun c => !strLitKeyList.contains c.1.name))

/-- Every stored projection table or projection function in `fe` belongs to a
key already present in `fe` (equivalently: no fresh key `k` has an orphan
`projTableName k` or `projFnName k j`). Maintained automatically along every
`InstallRun` from `Env.empty` with zero runtime cost. -/
def NoOrphanProjAux (fe : FEnv md) : Prop :=
  ∀ k, fe.find? k = none →
    fe.find? (projTableName k) = none ∧ ∀ j, fe.find? (projFnName k j) = none

private theorem constsResolveFP_targetCanonParams_of_motiveBy
    {fe : FEnv md} {f : Key md → Bool} {params : List (Expr md)}
    (hf : ∀ k, f k = true → (fe.find? k).isSome = true)
    (hp : ∀ x ∈ params, constsResolveFP fe x = true) :
    ∀ {e : Expr md}, constsResolveMotiveBy f params.length e = true →
      constsResolveFP fe (targetCanonParams params e) = true := by
  intro e he
  unfold targetCanonParams
  rw [Expr.replaceFVarsMemo_eq]
  induction e with
  | bvar _ | sort _ => rfl
  | lit l =>
    cases l with
    | natVal _ =>
      simp only [constsResolveMotiveBy, Bool.and_eq_true] at he
      simp only [Expr.replaceFVars, constsResolveFP, Bool.and_eq_true]
      exact ⟨⟨hf _ he.1.1, hf _ he.1.2⟩, hf _ he.2⟩
    | strVal _ =>
      simp only [constsResolveMotiveBy, Bool.and_eq_true] at he
      simp only [Expr.replaceFVars, constsResolveFP, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hf _ he.1.1.1.1.1.1.1.1.1, hf _ he.1.1.1.1.1.1.1.1.2⟩,
        hf _ he.1.1.1.1.1.1.1.2⟩, hf _ he.1.1.1.1.1.1.2⟩,
        hf _ he.1.1.1.1.1.2⟩, hf _ he.1.1.1.1.2⟩,
        hf _ he.1.1.1.2⟩, hf _ he.1.1.2⟩,
        hf _ he.1.2⟩, hf _ he.2⟩
  | const nm _ =>
    simp only [constsResolveMotiveBy] at he
    simp only [Expr.replaceFVars, constsResolveFP_const]
    exact hf nm he
  | fvar i ty =>
    simp only [constsResolveMotiveBy, decide_eq_true_eq] at he
    simp only [Expr.replaceFVars, if_pos he]
    have hget : params[i]? = some params[i] := List.getElem?_eq_getElem he
    rw [hget]
    exact hp _ (List.getElem_mem he)
  | app a b iha ihb =>
    simp only [constsResolveMotiveBy, Bool.and_eq_true] at he
    simp only [Expr.replaceFVars, constsResolveFP_app, Bool.and_eq_true]
    exact ⟨iha he.1, ihb he.2⟩
  | lam t b _ iht ihb =>
    simp only [constsResolveMotiveBy, Bool.and_eq_true] at he
    simp only [Expr.replaceFVars, constsResolveFP_lam, Bool.and_eq_true]
    exact ⟨iht he.1, ihb he.2⟩
  | forallE t b _ iht ihb =>
    simp only [constsResolveMotiveBy, Bool.and_eq_true] at he
    simp only [Expr.replaceFVars, constsResolveFP_forallE, Bool.and_eq_true]
    exact ⟨iht he.1, ihb he.2⟩
  | letE t v b _ iht ihv ihb =>
    simp only [constsResolveMotiveBy, Bool.and_eq_true] at he
    simp only [Expr.replaceFVars, constsResolveFP_letE, Bool.and_eq_true]
    exact ⟨⟨iht he.1.1, ihv he.1.2⟩, ihb he.2⟩
  | proj sn _ s ihs =>
    simp only [constsResolveMotiveBy, Bool.and_eq_true] at he
    simp only [Expr.replaceFVars, constsResolveFP_proj, Bool.and_eq_true]
    exact ⟨hf sn he.1, ihs he.2⟩

private theorem constsResolveFP_of_resolveBy {fe : FEnv md} {f : Key md → Bool}
    (hf : ∀ k, f k = true → (fe.find? k).isSome = true) {e : Expr md}
    (he : e.constsResolveBy f = true) :
    constsResolveFP fe e = true := by
  rw [← constsResolveBy_find?_eq_FP]
  exact constsResolveBy_mono hf he

end Guards

/-! ## Section 2: Private extraction lemmas for `checkBlockS` -/

section BlockExtract

private theorem cm_bind_ok {α β : Type} {x : CheckCM md α} {k : α → CheckCM md β}
    {s s' : CState md} {b : β} (h : (x >>= k) s = .ok (b, s')) :
    ∃ a s₁, x s = .ok (a, s₁) ∧ k a s₁ = .ok (b, s') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; exact nomatch h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

private theorem cm_pure_ok {α : Type} {a b : α} {s s' : CState md}
    (h : (pure a : CheckCM md α) s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

private theorem cm_throw_ne_ok {α : Type} {e : CheckError md} {s : CState md} {r : α × CState md}
    (h : (throw e : CheckCM md α) s = .ok r) : False := by
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at h

private theorem cm_throw_bind_ne_ok {α β : Type} {e : CheckError md} {k : α → CheckCM md β}
    {s : CState md} {r : β × CState md}
    (h : (throw e >>= k : CheckCM md β) s = .ok r) : False := by
  obtain ⟨_, _, ht, _⟩ := cm_bind_ok h
  exact cm_throw_ne_ok ht

private theorem cm_unwrapOr_ok {α : Type} {o : Option α} {e : CheckError md}
    {s s' : CState md} {a : α} (h : (unwrapOr o e : CheckCM md α) s = .ok (a, s')) :
    o = some a ∧ s = s' := by
  unfold unwrapOr at h
  cases ho : o with
  | none => rw [ho] at h; exact False.elim (cm_throw_ne_ok h)
  | some v =>
    rw [ho] at h
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h
    exact ⟨rfl, rfl⟩

private theorem cm_if_throw_ok {α : Type} {c : Prop} [Decidable c]
    {e : CheckError md} {k₁ : Unit → CheckCM md α} {k₂ : CheckCM md α}
    {s s' : CState md} {a : α}
    (h : (if c then throw e >>= k₁ else k₂) s = .ok (a, s')) :
    ¬c ∧ k₂ s = .ok (a, s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact False.elim (cm_throw_bind_ne_ok h)
  · simp only [hc, ↓reduceIte] at h
    exact ⟨hc, h⟩

private theorem cm_unless_throw_ok {α : Type} {c : Prop} [Decidable c]
    {e : CheckError md} {k₁ : Unit → CheckCM md α} {k₂ : CheckCM md α}
    {s s' : CState md} {a : α}
    (h : (if c then k₂ else throw e >>= k₁) s = .ok (a, s')) :
    c ∧ k₂ s = .ok (a, s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h
    exact False.elim (cm_throw_bind_ne_ok h)

private theorem flushC_ok_eq {s s' : CState md} {u : Unit}
    (h : (flushC : CheckCM md Unit) s = .ok (u, s')) : s' = s.flushed := by
  simp only [flushC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

private theorem stateClosed_flushed_any (fe : FEnv md) (s : CState md) :
    StateClosed fe s.flushed where
  constTyAt _ _ h := by simp [CState.flushed] at h
  constValAt _ _ h := by simp [CState.flushed] at h
  ruleRhsAt _ _ h := by simp [CState.flushed] at h
  ruleBodyAt _ _ h := by simp [CState.flushed] at h
  whnfCoreC _ _ h := by simp [CState.flushed] at h
  whnfCoreCheapC _ _ h := by simp [CState.flushed] at h
  whnfC _ _ h := by simp [CState.flushed] at h
  inferC _ _ h := by simp [CState.flushed] at h
  inferIOC _ _ h := by simp [CState.flushed] at h
  annotC _ _ h := by simp [CState.flushed] at h
  instC _ _ h := by simp [CState.flushed] at h

private theorem find?_pushAll_eq_of_not_in {fe : FEnv md} (hb : IdxBounded fe)
    {L : List (ConstantInfo md)} {k : Key md} (h : ∀ ci ∈ L, ci.name ≠ k) :
    (FEnv.pushAll L fe).find? k = fe.find? k := by
  rw [FEnv.find?_pushAll_of_bounded hb L k]
  cases hl : L.reverse.find? (fun ci => ci.name == k) with
  | none => rfl
  | some ci =>
    have hmem := List.mem_reverse.mp (List.mem_of_find?_eq_some hl)
    have hbeq := List.find?_some (p := fun (ci : ConstantInfo md) => ci.name == k) hl
    exact absurd (eq_of_beq hbeq) (h ci hmem)

private theorem find?_pushAll_mem_isSome' {fe : FEnv md} (hb : IdxBounded fe)
    {L : List (ConstantInfo md)} {k : Key md} (h : k ∈ L.map (·.name)) :
    ((FEnv.pushAll L fe).find? k).isSome = true := by
  rw [FEnv.find?_pushAll_of_bounded hb L k]
  cases hl : L.reverse.find? (fun ci => ci.name == k) with
  | some _ => rfl
  | none =>
    obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp h
    have hfalse := List.find?_eq_none.mp hl ci (List.mem_reverse.mpr hci)
    simp at hfalse

private theorem find?_name_pushAll {fe : FEnv md} (hb : IdxBounded fe)
    (hName : ∀ k ci, fe.find? k = some ci → ci.name = k)
    (L : List (ConstantInfo md)) :
    ∀ k ci, (FEnv.pushAll L fe).find? k = some ci → ci.name = k := by
  intro k ci hf
  rw [FEnv.find?_pushAll_of_bounded hb L k] at hf
  cases hl : L.reverse.find? (fun c => c.name == k) with
  | some c =>
    rw [hl] at hf
    simp only [Option.some.injEq] at hf
    subst hf
    have hbeq := List.find?_some (p := fun (c : ConstantInfo md) => c.name == k) hl
    exact eq_of_beq hbeq
  | none =>
    rw [hl] at hf
    exact hName k ci hf

private theorem isProjFnShape_false_ne_projTable {k T : Key md}
    (h : k.isProjFnShape = false) : k ≠ projTableName T := by
  intro heq; subst heq; simp [projTableName, auxKey, Key.isProjFnShape] at h

private theorem isProjFnShape_false_ne_projFn {k T : Key md} {j : Nat}
    (h : k.isProjFnShape = false) : k ≠ projFnName T j := by
  intro heq; subst heq; simp [projFnName, auxKey, Key.isProjFnShape] at h

private theorem checkConstantValF_name_guards {ops : (CheckerOps md) (CheckCM md)}
    {fe : FEnv md} {cv cvA : ConstantVal md} {s s' : CState md}
    (h : checkConstantValF ops fe cv s = .ok (cvA, s')) :
    cvA.name = cv.name ∧
    fe.find? cv.name = none ∧
    reservedBasisNames.contains cv.name = false ∧
    cv.name.isProjFnShape = false ∧
    constsResolveFP fe cvA.type = true := by
  unfold checkConstantValF at h
  obtain ⟨h1, h⟩ := cm_if_throw_ok h
  obtain ⟨h2, h⟩ := cm_if_throw_ok h
  obtain ⟨h3, h⟩ := cm_if_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_if_throw_ok h
  obtain ⟨ty, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨hcr, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨rfl, rfl⟩ := cm_pure_ok h
  refine ⟨rfl, Option.not_isSome_iff_eq_none.mp h1, Bool.eq_false_iff.mpr h2,
    Bool.eq_false_iff.mpr h3, ?_⟩
  rw [← constsResolveF_eq_FP]
  exact hcr

private theorem checkBlockTeleF_name_guards {ops : (CheckerOps md) (CheckCM md)}
    {fe : FEnv md} {nP : Nat} {ms : MemberShape md} {cvTa : ConstantVal md}
    {lvl : Level} {s s' : CState md}
    (h : checkBlockTeleF ops fe nP ms s = .ok ((cvTa, lvl), s')) :
    cvTa.name = ms.cvT.name ∧
    reservedBasisNames.contains cvTa.name = false ∧
    cvTa.name.isProjFnShape = false := by
  unfold checkBlockTeleF at h
  obtain ⟨cvTa0, _, hcv, h⟩ := cm_bind_ok h
  obtain ⟨hnm0, _, hres0, hproj0, _⟩ := checkConstantValF_name_guards hcv
  obtain ⟨⟨cvTa1, s1⟩, _, hsum, h⟩ := cm_bind_ok h
  have hnm1 : cvTa1.name = ms.cvT.name := by
    unfold checkSumTeleF at hsum
    generalize Expr.stripPis (nP + ms.nIdx) cvTa0.type = sp at hsum
    cases sp with
    | none =>
      obtain ⟨⟨bs, s'⟩, _, _, hsum⟩ := cm_bind_ok hsum
      dsimp only at hsum
      obtain ⟨cvTa', _, hcv', hsum⟩ := cm_bind_ok hsum
      obtain ⟨hnm', _, _, _, _⟩ := checkConstantValF_name_guards hcv'
      obtain ⟨hEq, _⟩ := cm_pure_ok hsum
      obtain ⟨rfl, _⟩ := hEq
      exact hnm'
    | some p =>
      rcases p with ⟨_, e⟩
      cases e with
      | sort _ =>
        obtain ⟨hEq, _⟩ := cm_pure_ok hsum
        obtain ⟨rfl, _⟩ := hEq
        exact hnm0
      | _ =>
        obtain ⟨⟨bs, s'⟩, _, _, hsum⟩ := cm_bind_ok hsum
        dsimp only at hsum
        obtain ⟨cvTa', _, hcv', hsum⟩ := cm_bind_ok hsum
        obtain ⟨hnm', _, _, _, _⟩ := checkConstantValF_name_guards hcv'
        obtain ⟨hEq, _⟩ := cm_pure_ok hsum
        obtain ⟨rfl, _⟩ := hEq
        exact hnm'
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  dsimp only at h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨hEq, _⟩ := cm_pure_ok h
  obtain ⟨rfl, rfl⟩ := hEq
  rw [hnm1]
  exact ⟨rfl, hres0, hproj0⟩

private theorem checkBlockTelesF_name_guards {ops : (CheckerOps md) (CheckCM md)}
    {fe : FEnv md} {nP : Nat} :
    ∀ {mss : List (MemberShape md)} {cvs : List (ConstantVal md × Level)} {s s' : CState md},
      checkBlockTelesF ops fe nP mss s = .ok (cvs, s') →
      (cvs.map (·.1.name) = mss.map (·.cvT.name)) ∧
      (∀ q ∈ cvs, reservedBasisNames.contains q.1.name = false ∧ q.1.name.isProjFnShape = false)
  | [], cvs, _, _, h => by
    unfold checkBlockTelesF at h
    obtain ⟨rfl, _⟩ := cm_pure_ok h
    exact ⟨rfl, (fun _ hm => nomatch hm)⟩
  | ms :: rest, cvs, _, _, h => by
    unfold checkBlockTelesF at h
    obtain ⟨r, _, hr, h⟩ := cm_bind_ok h
    obtain ⟨hnm, hres, hproj⟩ := checkBlockTeleF_name_guards hr
    obtain ⟨rs, _, hrs, h⟩ := cm_bind_ok h
    obtain ⟨hrestNm, hrestG⟩ := checkBlockTelesF_name_guards hrs
    obtain ⟨rfl, _⟩ := cm_pure_ok h
    refine ⟨by simp [hnm, hrestNm], fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨hres, hproj⟩
    · exact hrestG q hq'

private theorem indInfosOf_map_name (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat),
      (indInfosOf p₁ isRec cvTas i).map (·.name) = cvTas.map (·.name)
  | [], _ => rfl
  | cv :: rest, i => by
    show cv.name :: (indInfosOf p₁ isRec rest (i + 1)).map (·.name) = cv.name :: rest.map (·.name)
    rw [indInfosOf_map_name p₁ isRec rest (i + 1)]

private theorem checkBlockIndsF_extract {ops : (CheckerOps md) (CheckCM md)}
    {fe fe₁ : FEnv md} {p₀ : BlockParts md} {isRec : Bool}
    {cvTas : List (ConstantVal md)} {p₁ : BlockShape md} {s s' : CState md}
    (h : checkBlockIndsF ops fe p₀ isRec s = .ok ((fe₁, cvTas, p₁), s')) :
    fe₁ = FEnv.pushAll (indInfosOf p₁ isRec cvTas 0) fe ∧
    p₁.members = p₀.members ∧
    p₁.recs = p₀.recs ∧
    p₁.nP = p₀.nP ∧
    p₁.memberNames = p₀.memberNames ∧
    p₁.allCtors = p₀.allCtors ∧
    cvTas.map (·.name) = p₀.memberNames ∧
    (indInfosOf p₁ isRec cvTas 0).map (·.name) = p₀.memberNames ∧
    (∀ cv ∈ cvTas, reservedBasisNames.contains cv.name = false ∧ cv.name.isProjFnShape = false) := by
  unfold checkBlockIndsF at h
  have hcases : p₀.members = [] ∨ ∃ ms0 rest, p₀.members = ms0 :: rest := by
    cases p₀.members with
    | nil => exact Or.inl rfl
    | cons ms0 rest => exact Or.inr ⟨ms0, rest, rfl⟩
  rcases hcases with hm | ⟨ms0, rest, hm⟩
  · rw [hm] at h; exact False.elim (cm_throw_ne_ok h)
  · rw [hm] at h
    obtain ⟨⟨cvTa0, s0⟩, _, h0, h⟩ := cm_bind_ok h
    obtain ⟨hnm0, hres0, hproj0⟩ := checkBlockTeleF_name_guards h0
    dsimp only at h
    obtain ⟨cvs, _, h1, h⟩ := cm_bind_ok h
    obtain ⟨hrestNm, hrestG⟩ := checkBlockTelesF_name_guards h1
    obtain ⟨_, _, _, h⟩ := cm_bind_ok h
    obtain ⟨hEq, _⟩ := cm_pure_ok h
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    have hcvNm : (cvTa0 :: cvs.map (·.1)).map (·.name) = p₀.memberNames := by
      unfold BlockShape.memberNames
      rw [hm]
      simp only [List.map_cons, hnm0, List.map_map, Function.comp_def]
      exact congrArg (ms0.cvT.name :: ·) hrestNm
    refine ⟨consBlockIndsF_eq_pushAll _ _ _ _ _, rfl, rfl, rfl, rfl, rfl,
      hcvNm, (indInfosOf_map_name _ _ _ _).trans hcvNm, fun cv hcv => ?_⟩
    rcases List.mem_cons.mp hcv with rfl | hcv'
    · exact ⟨hres0, hproj0⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hcv'
      exact hrestG q hq

private theorem checkBlockCtorF_name_guards {ops : (CheckerOps md) (CheckCM md)}
    {w : StructWalkers md} {fe₀ fe₁ : FEnv md} {p : BlockShape md} {ms : MemberShape md}
    {cvTa cvC cvCa : ConstantVal md} {nF : Nat} {sorts : List Level} {sub : Bool}
    {s s' : CState md}
    (h : checkBlockCtorF ops w fe₀ fe₁ p ms cvTa cvC nF s = .ok ((cvCa, sorts, sub), s')) :
    cvCa.name = cvC.name ∧
    reservedBasisNames.contains cvCa.name = false ∧
    cvCa.name.isProjFnShape = false := by
  unfold checkBlockCtorF at h
  obtain ⟨cvCa', _, hcv, h⟩ := cm_bind_ok h
  obtain ⟨hnm, _, hres, hproj, _⟩ := checkConstantValF_name_guards hcv
  obtain ⟨⟨_, _⟩, _, _, h⟩ := cm_bind_ok h
  dsimp only at h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨⟨_, _⟩, _, _, h⟩ := cm_bind_ok h
  dsimp only at h
  obtain ⟨hEq, _⟩ := cm_pure_ok h
  obtain ⟨rfl, rfl, rfl⟩ := hEq
  rw [hnm]
  exact ⟨rfl, hres, hproj⟩

private theorem sumCtorInfosOf_map_name (nP : Nat) :
    ∀ cs : List (ConstantVal md × Nat), (sumCtorInfosOf nP cs).map (·.name) = cs.map (·.1.name)
  | [] => rfl
  | c :: rest => by
    show c.1.name :: (sumCtorInfosOf nP rest).map (·.name) = c.1.name :: rest.map (·.1.name)
    rw [sumCtorInfosOf_map_name nP rest]

private theorem blockCtorInfosOf_map_name (nP : Nat) :
    ∀ css : List (List (ConstantVal md × Nat)),
      (blockCtorInfosOf nP css).map (·.name) = css.flatten.map (·.1.name)
  | [] => rfl
  | cs :: rest => by
    simp only [blockCtorInfosOf, List.map_append, List.flatten_cons, sumCtorInfosOf_map_name,
      blockCtorInfosOf_map_name nP rest]

private theorem checkBlockMemberCtorsF_extract {ops : (CheckerOps md) (CheckCM md)}
    {w : StructWalkers md} {fe₀ fe₁ : FEnv md} {p : BlockShape md} {ms : MemberShape md}
    {cvTa : ConstantVal md} :
    ∀ {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)} {sub : Bool}
      {s s' : CState md},
      checkBlockMemberCtorsF ops w fe₀ fe₁ p ms cvTa cs s = .ok ((ctorsA, sortss, sub), s') →
      ctorsA.map (·.1.name) = cs.map (·.1.name) ∧
      (∀ c ∈ ctorsA, reservedBasisNames.contains c.1.name = false ∧ c.1.name.isProjFnShape = false)
  | [], ctorsA, _, _, _, _, h => by
    unfold checkBlockMemberCtorsF at h
    obtain ⟨hEq, _⟩ := cm_pure_ok h
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    exact ⟨rfl, (fun _ hm => nomatch hm)⟩
  | c :: cs, ctorsA, _, _, _, _, h => by
    unfold checkBlockMemberCtorsF at h
    obtain ⟨⟨cvCa, _, _⟩, _, h1, h⟩ := cm_bind_ok h
    obtain ⟨hnm1, hres1, hproj1⟩ := checkBlockCtorF_name_guards h1
    dsimp only at h
    obtain ⟨⟨rest, _, _⟩, _, h2, h⟩ := cm_bind_ok h
    obtain ⟨hrestNm, hrestG⟩ := checkBlockMemberCtorsF_extract h2
    dsimp only at h
    obtain ⟨hEq, _⟩ := cm_pure_ok h
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    refine ⟨by simp [hnm1, hrestNm], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hres1, hproj1⟩
    · exact hrestG x hx'

private theorem checkBlockCtorsF_extract {ops : (CheckerOps md) (CheckCM md)}
    {w : StructWalkers md} {fe₀ fe₁ : FEnv md} {p : BlockShape md} :
    ∀ {xs : List (MemberShape md × ConstantVal md)}
      {ctorsAs : List (List (ConstantVal md × Nat))} {sortsss : List (List (List Level))}
      {sub : Bool} {s s' : CState md},
      checkBlockCtorsF ops w fe₀ fe₁ p xs s = .ok ((ctorsAs, sortsss, sub), s') →
      ctorsAs.flatten.map (·.1.name) = (xs.map (·.1.ctors)).flatten.map (·.1.name) ∧
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
        reservedBasisNames.contains c.1.name = false ∧ c.1.name.isProjFnShape = false)
  | [], ctorsAs, _, _, _, _, h => by
    unfold checkBlockCtorsF at h
    obtain ⟨hEq, _⟩ := cm_pure_ok h
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    exact ⟨rfl, (fun _ hm => nomatch hm)⟩
  | (ms, cvTa) :: rest, ctorsAs, _, _, _, _, h => by
    unfold checkBlockCtorsF at h
    obtain ⟨⟨ctorsA, _, _⟩, _, h1, h⟩ := cm_bind_ok h
    obtain ⟨hnm1, hG1⟩ := checkBlockMemberCtorsF_extract h1
    dsimp only at h
    obtain ⟨⟨restC, _, _⟩, _, h2, h⟩ := cm_bind_ok h
    obtain ⟨hrestNm, hrestG⟩ := checkBlockCtorsF_extract h2
    dsimp only at h
    obtain ⟨hEq, _⟩ := cm_pure_ok h
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    refine ⟨by simp [hnm1, hrestNm], fun cs hcs => ?_⟩
    rcases List.mem_cons.mp hcs with rfl | hcs'
    · exact hG1
    · exact hrestG cs hcs'

private theorem openPisAtFvars_length :
    ∀ {n : Nat} {e : Expr md} {i : Nat} {fvs : List (Expr md)} {body : Expr md},
      openPisAtFvars n e i = some (fvs, body) → fvs.length = n
  | 0, _, _, fvs, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; rfl
  | n + 1, .forallE dom b _, i, fvs, body, h => by
    simp only [openPisAtFvars] at h
    cases hop : openPisAtFvars n (b.instantiate1 (.fvar i dom)) (i + 1) with
    | none => rw [hop] at h; exact nomatch h
    | some p =>
      rw [hop] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp [openPisAtFvars_length hop]
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [openPisAtFvars] at h

private theorem blockNestCtx_params_length {p : BlockShape md} {cvTas : List (ConstantVal md)}
    {find? : Key md → Option (ConstantInfo md)} {ctx : NestCtx md} {holes : List (Expr md)}
    {s s' : CState md}
    (h : blockNestCtx (m := CheckCM md) p cvTas find? s = .ok ((ctx, holes), s')) :
    ctx.params.length = p.nP := by
  unfold blockNestCtx at h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨pq, _, hpqRun, h⟩ := cm_bind_ok h
  obtain ⟨hpq, _⟩ := cm_unwrapOr_ok hpqRun
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨hEq, _⟩ := cm_pure_ok h
  obtain ⟨rfl, _⟩ := hEq
  exact openPisAtFvars_length hpq

private theorem checkBlockClasses_rd_eq {ops : (CheckerOps md) (CheckCM md)}
    {fe₁ : FEnv md} {env₁ : Env md} {p : BlockShape md} {params : List (Expr md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {auxList : List (AuxClassEntry md)} {s s' : CState md}
    (h : checkBlockClasses ops fe₁ env₁ p params ctorsAs s = .ok ((rd, Ms, auxList), s')) :
    classRead p.nP (classNPcOf p fe₁) p.recs = some rd := by
  unfold checkBlockClasses at h
  obtain ⟨rd', _, hrdRun, h⟩ := cm_bind_ok h
  obtain ⟨hrd, _⟩ := cm_unwrapOr_ok hrdRun
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨hEq, _⟩ := cm_pure_ok h
  obtain ⟨rfl, _, _⟩ := hEq
  exact hrd

private theorem classRecTyOk_name_guards {ops : (CheckerOps md) (CheckCM md)}
    {fe : FEnv md} {g : ClassGen md} {k c : Nat} {rc : RecShape md}
    {cvRi cvG : ConstantVal md} {s s' : CState md}
    (h : classRecTyOk ops fe g k rc cvRi c s = .ok (cvG, s')) :
    cvG.name = rc.cvR.name ∧ cvG.name.isProjFnShape = false := by
  unfold classRecTyOk at h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨cvG', _, hcv, h⟩ := cm_bind_ok h
  obtain ⟨hnm, _, _, hproj, _⟩ := checkConstantValF_name_guards hcv
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨rfl, _⟩ := cm_pure_ok h
  exact ⟨hnm, hnm ▸ hproj⟩

private theorem classRecTysOk_extract {ops : (CheckerOps md) (CheckCM md)}
    {fe : FEnv md} {g : ClassGen md} {k : Nat} :
    ∀ {rcs : List (RecShape md)} {cvRis cvGs : List (ConstantVal md)} {cs : List Nat}
      {s s' : CState md},
      classRecTysOk ops fe g k rcs cvRis cs s = .ok (cvGs, s') →
      cvGs.map (·.name) = rcs.map (·.cvR.name) ∧
      cvGs.length = cs.length ∧
      (∀ cv ∈ cvGs, cv.name.isProjFnShape = false)
  | [], [], cvGs, [], _, _, h => by
    unfold classRecTysOk at h
    obtain ⟨rfl, _⟩ := cm_pure_ok h
    exact ⟨rfl, rfl, (fun _ hm => nomatch hm)⟩
  | rc :: rcs, cvRi :: cvRis, cvGs, c :: cs, _, _, h => by
    unfold classRecTysOk at h
    obtain ⟨x, _, hx, h⟩ := cm_bind_ok h
    obtain ⟨hnm, hproj⟩ := classRecTyOk_name_guards hx
    obtain ⟨xs, _, hxs, h⟩ := cm_bind_ok h
    obtain ⟨hrestNm, hrestLen, hrestP⟩ := classRecTysOk_extract hxs
    obtain ⟨rfl, _⟩ := cm_pure_ok h
    refine ⟨by simp [hnm, hrestNm], by simp [hrestLen], fun cv hcv => ?_⟩
    rcases List.mem_cons.mp hcv with rfl | hcv'
    · exact hproj
    · exact hrestP cv hcv'
  | [], _ :: _, _, _, _, _, h | [], [], _, _ :: _, _, _, h
  | _ :: _, [], _, _, _, _, h | _ :: _, _ :: _, _, [], _, _, h => by
    unfold classRecTysOk at h
    exact False.elim (cm_throw_ne_ok h)

private theorem classRecsRulesOk_extract {ops : (CheckerOps md) (CheckCM md)}
    {w : StructWalkers md} {feT feR : FEnv md} {g : ClassGen md}
    {recOf : Nat → Option (Key md)} {pw : PropWhen} :
    ∀ {cvGs : List (ConstantVal md)} {cs : List Nat}
      {out : List (ConstantVal md × TargetMajor md × List (Expr md))} {s s' : CState md},
      cvGs.length = cs.length →
      classRecsRulesOk ops w feT feR g recOf pw cvGs cs s = .ok (out, s') →
      out.map (·.1.name) = cvGs.map (·.name)
  | [], [], out, _, _, _, h => by
    unfold classRecsRulesOk at h
    obtain ⟨rfl, _⟩ := cm_pure_ok h; rfl
  | cvG :: cvs, c :: cs, out, _, _, hlen, h => by
    unfold classRecsRulesOk at h
    obtain ⟨_, _, _, h⟩ := cm_bind_ok h
    obtain ⟨xs, _, hxs, h⟩ := cm_bind_ok h
    obtain ⟨rfl, _⟩ := cm_pure_ok h
    simp [classRecsRulesOk_extract (Nat.succ.inj hlen) hxs]
  | [], _ :: _, _, _, _, hlen, _ | _ :: _, [], _, _, _, hlen, _ => by
    simp at hlen

private theorem genRecCheck_out_names {so : ShadowOps md (CheckCM md)}
    {fe : FEnv md} {p : BlockShape md} {nestedBit sub : Bool}
    {params : List (Expr md)} {tbl : List (NestCtorNf md)}
    {rd : ClassRead md} {Ms : List (TargetMajor md)} {auxList : List (AuxClassEntry md)}
    {cvTas : List (ConstantVal md)} {block : List (ConstantInfo md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    {feR : FEnv md} {cvRis : List (ConstantVal md)} {s s' : CState md}
    (h : genRecCheck so fe p nestedBit sub params tbl rd Ms auxList cvTas block s =
      .ok ((out, feR, cvRis), s')) :
    out.map (·.1.name) = p.recs.map (·.cvR.name) ∧
    (∀ x ∈ out, x.1.name.isProjFnShape = false) := by
  unfold genRecCheck at h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  by_cases hc : (p.large == !blockElimOnlyAtZero p auxList.length (nestedBit || !auxList.isEmpty) sub) = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨_, _, _, h⟩ := cm_bind_ok h
    obtain ⟨_, _, _, h⟩ := cm_bind_ok h
    obtain ⟨_, h⟩ := cm_unless_throw_ok h
    obtain ⟨_, _, _, h⟩ := cm_bind_ok h
    obtain ⟨_, _, _, h⟩ := cm_bind_ok h
    obtain ⟨cvGs, _, hcvGs, h⟩ := cm_bind_ok h
    obtain ⟨hcvNm, hcvLen, hcvProj⟩ := classRecTysOk_extract hcvGs
    obtain ⟨_, _, _, h⟩ := cm_bind_ok h
    obtain ⟨out', _, hout, h⟩ := cm_bind_ok h
    have houtNm := classRecsRulesOk_extract hcvLen hout
    obtain ⟨_, _, _, h⟩ := cm_bind_ok h
    obtain ⟨hEq, _⟩ := cm_pure_ok h
    obtain ⟨rfl, _, _⟩ := hEq
    refine ⟨houtNm.trans hcvNm, fun x hx => ?_⟩
    have hmem : x.1.name ∈ cvGs.map (·.name) := by
      rw [← houtNm]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨cv, hcv, hcn⟩ := List.mem_map.mp hmem
    rw [← hcn]
    exact hcvProj cv hcv
  · simp only [hc] at h
    cases hlg : p.large with
    | true => rw [hlg] at h; exact False.elim (cm_throw_bind_ne_ok h)
    | false => rw [hlg] at h; exact False.elim (cm_throw_bind_ne_ok h)

private theorem blockRecInfosT_map_name_eq (find? : Key md → Option (ConstantInfo md))
    (res : Expr md → Bool) (p : BlockShape md) :
    ∀ (i : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))),
      (blockRecInfosT find? res p i out).map (·.name) = out.map (·.1.name)
  | _, [] => rfl
  | i, x :: rest => by
    show x.1.name :: (blockRecInfosT find? res p (i + 1) rest).map (·.name) =
      x.1.name :: rest.map (·.1.name)
    rw [blockRecInfosT_map_name_eq find? res p (i + 1) rest]

private theorem checkStructProjTableF_extract {w : StructWalkers md}
    {T C : Key md} {lps : List LevelParam} {nP nF : Nat} {resSort : Level}
    {guards : List Level} {off : Nat} {cvCa : ConstantVal md} {fe fe' : FEnv md}
    {s s' : CState md}
    (h : checkStructProjTableF (m := CheckCM md) w T C lps nP nF resSort guards off cvCa fe s =
      .ok (fe', s')) :
    ∃ tbl : ProjTable md, fe' = fe.push (.projInfo tbl) ∧ tbl.structName = T := by
  unfold checkStructProjTableF at h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨rfl, _⟩ := cm_pure_ok h
  exact ⟨_, rfl, rfl⟩

private theorem checkBlockTablesF_extract {w : StructWalkers md} {p : BlockShape md} :
    ∀ {xs : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
      {fe fe' : FEnv md} {s s' : CState md},
      checkBlockTablesF (m := CheckCM md) w p xs fe s = .ok (fe', s') →
      ∃ L_tbl : List (ConstantInfo md),
        fe' = FEnv.pushAll L_tbl fe ∧
        ∀ c ∈ L_tbl, ∃ tbl, c = .projInfo tbl ∧ tbl.structName ∈ xs.map (·.1.cvT.name)
  | [], fe, fe', _, _, h => by
    unfold checkBlockTablesF at h
    obtain ⟨rfl, _⟩ := cm_pure_ok h
    exact ⟨[], rfl, (fun _ hm => nomatch hm)⟩
  | (ms, ctorsA, sortss) :: rest, fe, fe', _, _, h => by
    unfold checkBlockTablesF at h
    obtain ⟨fe1, _, h1, h⟩ := cm_bind_ok h
    have hstep : ∃ L1 : List (ConstantInfo md), fe1 = FEnv.pushAll L1 fe ∧
        ∀ c ∈ L1, ∃ tbl, c = .projInfo tbl ∧ tbl.structName = ms.cvT.name := by
      rcases ctorsA with _ | ⟨cA, _ | _⟩ <;> rcases sortss with _ | ⟨sorts, _ | _⟩
      all_goals try (obtain ⟨rfl, _⟩ := cm_pure_ok h1; exact ⟨[], rfl, fun _ hm => nomatch hm⟩)
      dsimp only at h1
      by_cases hz : (ms.nIdx == 0) = true
      · simp only [hz, ↓reduceIte] at h1
        obtain ⟨tbl, rfl, hsn⟩ := checkStructProjTableF_extract h1
        refine ⟨[.projInfo tbl], rfl, fun c hc => ?_⟩
        simp only [List.mem_singleton] at hc
        exact ⟨tbl, hc, hsn⟩
      · simp only [hz] at h1
        obtain ⟨rfl, _⟩ := cm_pure_ok h1
        exact ⟨[], rfl, fun _ hm => nomatch hm⟩
    obtain ⟨L1, rfl, hL1⟩ := hstep
    obtain ⟨L2, rfl, hL2⟩ := checkBlockTablesF_extract h
    refine ⟨L1 ++ L2, by rw [pushAll_append], fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc1 | hc2
    · obtain ⟨tbl, rfl, hsn⟩ := hL1 c hc1
      exact ⟨tbl, rfl, by simp [hsn]⟩
    · obtain ⟨tbl, rfl, hsn⟩ := hL2 c hc2
      exact ⟨tbl, rfl, List.mem_cons_of_mem _ hsn⟩

private theorem map_fst_zip_eq {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by simp [map_fst_zip_eq (Nat.succ.inj h)]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

private theorem checkBlockPassS_extract {mode : CheckMode} {fe : FEnv md}
    {p₀ : BlockParts md} {isRec : Bool} {q₁ : BlockPass md (FEnv md)} {s s' : CState md}
    (h : checkBlockPassS mode fe p₀ isRec s = .ok (q₁, s')) :
    let L_inds := indInfosOf q₁.p.toBlockShape isRec q₁.cvTas 0
    let L_ctors := blockCtorInfosOf q₁.p.nP q₁.ctorsAs
    q₁.env₁ = FEnv.pushAll L_inds fe ∧
    q₁.p.members = p₀.members ∧
    q₁.p.recs = p₀.recs ∧
    q₁.p.nP = p₀.nP ∧
    q₁.p.memberNames = p₀.memberNames ∧
    q₁.p.allCtors = p₀.allCtors ∧
    L_inds.map (·.name) = p₀.memberNames ∧
    L_ctors.map (·.name) = p₀.allCtors.map (·.1.name) ∧
    (∀ c ∈ L_inds, reservedBasisNames.contains c.name = false ∧ c.name.isProjFnShape = false) ∧
    (∀ c ∈ L_ctors, reservedBasisNames.contains c.name = false ∧ c.name.isProjFnShape = false) ∧
    q₁.params.length = p₀.nP ∧
    classRead q₁.p.nP (classNPcOf q₁.p.toBlockShape q₁.env₁) q₁.p.recs = some q₁.rd := by
  unfold checkBlockPassS at h
  obtain ⟨⟨fe₁, cvTas, p₁⟩, _, hinds, h⟩ := cm_bind_ok h
  obtain ⟨hfe₁, hmem, hrecs, hnP, hmems, hall, hcvNm, hLindsNm, hcvG⟩ :=
    checkBlockIndsF_extract hinds
  dsimp only at h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨⟨ctorsAs, sortsss, singleCtorSub⟩, _, hctors, h⟩ := cm_bind_ok h
  obtain ⟨hctorsFlat, hctorsG⟩ := checkBlockCtorsF_extract hctors
  dsimp only at h
  obtain ⟨⟨ctx, holes⟩, _, hctx, h⟩ := cm_bind_ok h
  have hplen := blockNestCtx_params_length hctx
  dsimp only at h
  obtain ⟨⟨rd, Ms, auxList⟩, _, hcls, h⟩ := cm_bind_ok h
  have hrd := checkBlockClasses_rd_eq hcls
  dsimp only at h
  obtain ⟨⟨kinds, nfs, pos⟩, _, _, h⟩ := cm_bind_ok h
  dsimp only at h
  obtain ⟨st, _, _, h⟩ := cm_bind_ok h
  obtain ⟨rfl, _⟩ := cm_pure_ok h
  have hlenEq : p₁.members.length = cvTas.length := by
    have h1 := congrArg List.length hcvNm
    simp only [List.length_map, BlockShape.memberNames] at h1
    rw [hmem]; exact h1.symm
  have hzipFst : (p₁.members.zip cvTas).map Prod.fst = p₁.members := map_fst_zip_eq hlenEq
  have hLctorsNm : (blockCtorInfosOf (p₀.complete p₁).nP ctorsAs).map (·.name) =
      p₀.allCtors.map (·.1.name) := by
    have hctorsFlat' : ctorsAs.flatten.map (·.1.name) =
        ((p₁.members.zip cvTas).map (·.1.ctors)).flatten.map (·.1.name) := hctorsFlat
    show (blockCtorInfosOf p₁.nP ctorsAs).map (·.name) = p₀.allCtors.map (·.1.name)
    rw [blockCtorInfosOf_map_name, hctorsFlat']
    have hmap : ((p₁.members.zip cvTas).map (fun x => x.1.ctors)) = p₁.members.map (·.ctors) := by
      calc ((p₁.members.zip cvTas).map (fun x => x.1.ctors))
        _ = ((p₁.members.zip cvTas).map Prod.fst).map (·.ctors) := by rw [List.map_map]; rfl
        _ = p₁.members.map (·.ctors) := by rw [hzipFst]
    rw [hmap]
    exact congrArg (List.map (·.1.name)) hall
  refine ⟨hfe₁, hmem, hrecs, hnP, hmems, hall, hLindsNm, hLctorsNm, ?_, ?_, ?_, hrd⟩
  · intro c hc
    obtain ⟨cv, hcv, _, rfl⟩ := indInfosOf_mem hc
    exact hcvG cv hcv
  · intro c hc
    obtain ⟨cs, hcs, x, hx, rfl⟩ := blockCtorInfosOf_mem hc
    exact hctorsG cs hcs x hx
  · dsimp only [BlockParts.complete] at hplen
    rw [hplen, hnP]

private theorem nodup_reverse_of_nodup {α : Type} :
    ∀ {l : List α}, l.Nodup → l.reverse.Nodup
  | [], _ => List.Pairwise.nil
  | _ :: _, List.Pairwise.cons h1 h2 => by
    rw [List.reverse_cons]
    refine List.pairwise_append.mpr ⟨nodup_reverse_of_nodup h2, by simp, fun x hx y hy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    exact fun heq => h1 _ (List.mem_reverse.mp hx) heq.symm

private theorem checkBlockTailC_extract {mode : CheckMode} {block : List (ConstantInfo md)}
    {fe₀ fe' : FEnv md} {q₁ : BlockPass md (FEnv md)} {L_inds : List (ConstantInfo md)}
    {s s' : CState md}
    (hInds : q₁.env₁ = FEnv.pushAll L_inds fe₀)
    (h : checkBlockTailC mode block fe₀ q₁ s = .ok (fe', s')) :
    let L_ctors := blockCtorInfosOf q₁.p.nP q₁.ctorsAs
    ∃ recInfos L_tbl : List (ConstantInfo md),
      fe' = FEnv.pushAll (L_inds ++ L_ctors ++ recInfos ++ L_tbl) fe₀ ∧
      recInfos.map (·.name) = q₁.p.recs.map (·.cvR.name) ∧
      (∀ c ∈ recInfos, c.name.isProjFnShape = false) ∧
      ((L_inds ++ L_ctors ++ recInfos).map (·.name)).Nodup ∧
      (∀ c ∈ L_tbl, ∃ tbl, c = .projInfo tbl ∧ tbl.structName ∈ q₁.p.memberNames) := by
  unfold checkBlockTailC at h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨⟨out, feR, cvRis⟩, _, hgen, h⟩ := cm_bind_ok h
  obtain ⟨houtNm, houtProj⟩ := genRecCheck_out_names hgen
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨hfresh, h⟩ := cm_unless_throw_ok h
  obtain ⟨fe'', _, htbls, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨rfl, _⟩ := cm_pure_ok h
  let L_ctors := blockCtorInfosOf q₁.p.nP q₁.ctorsAs
  let fe₂ := consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁
  let recInfos := blockRecInfosT fe₂.find? (structWalkersC.resolve fe₂) q₁.p.toBlockShape 0 out
  have hfe₃ : FEnv.pushAll recInfos fe₂ = FEnv.pushAll (L_inds ++ L_ctors ++ recInfos) fe₀ := by
    simp only [fe₂, consBlockCtorsF_eq_pushAll, hInds, pushAll_append, L_ctors]
  have hRecNm : recInfos.map (·.name) = q₁.p.recs.map (·.cvR.name) :=
    (blockRecInfosT_map_name_eq _ _ _ 0 out).trans houtNm
  have hRecProj : ∀ c ∈ recInfos, c.name.isProjFnShape = false := by
    intro c hc
    have hmem : c.name ∈ out.map (·.1.name) := by
      rw [← blockRecInfosT_map_name_eq fe₂.find? (structWalkersC.resolve fe₂) q₁.p.toBlockShape 0 out]
      exact List.mem_map.mpr ⟨c, hc, rfl⟩
    obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hmem
    rw [← hxn]
    exact houtProj x hx
  have hNodup : ((L_inds ++ L_ctors ++ recInfos).map (·.name)).Nodup := by
    unfold newNamesFreshC at hfresh
    rw [hfe₃, newConstsC_pushAll] at hfresh
    simp only [Bool.and_eq_true, indShapeKeysNodup_empty, decide_eq_true_eq] at hfresh
    have hrev := hfresh.1
    rw [List.map_reverse] at hrev
    simpa using nodup_reverse_of_nodup hrev
  obtain ⟨L_tbl, hfe'Eq, hLtbl⟩ := checkBlockTablesF_extract htbls
  refine ⟨recInfos, L_tbl, ?_, hRecNm, hRecProj, hNodup, ?_⟩
  · rw [hfe'Eq, hfe₃, ← pushAll_append]
  · intro c hc
    obtain ⟨tbl, rfl, hsn⟩ := hLtbl c hc
    refine ⟨tbl, rfl, ?_⟩
    obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp hsn
    exact List.mem_map.mpr ⟨x.1, (List.of_mem_zip hx).1, hxeq⟩

end BlockExtract

/-! ## Section 3: Zero-cost `NoOrphanProjAux` invariance along `InstallRun` -/

section NoOrphanProjAuxInv

theorem NoOrphanProjAux.empty : NoOrphanProjAux (mkFEnv (Env.empty (md := md))) := by
  intro k _
  exact ⟨by rw [mkFEnv_find?]; rfl, fun j => by rw [mkFEnv_find?]; rfl⟩

theorem NoOrphanProjAux.of_find?_eq {fe₁ fe₂ : FEnv md}
    (hfe : fe₁.find? = fe₂.find?) (h : NoOrphanProjAux fe₁) :
    NoOrphanProjAux fe₂ := by
  intro k hk
  rw [← hfe] at hk ⊢
  exact h k hk

theorem NoOrphanProjAux.push_nonProj {fe : FEnv md} (hb : IdxBounded fe)
    (h : NoOrphanProjAux fe) {ci : ConstantInfo md}
    (hnp : ci.name.isProjFnShape = false) :
    NoOrphanProjAux (fe.push ci) := by
  intro k hk
  rw [FEnv.find?_push_of_bounded hb] at hk ⊢
  by_cases hck : ci.name = k
  · simp [hck] at hk
  · have hbeq : (ci.name == k) = false := beq_false_of_ne hck
    rw [hbeq] at hk
    have hpt : (ci.name == projTableName k) = false :=
      beq_false_of_ne (isProjFnShape_false_ne_projTable hnp)
    obtain ⟨h1, h2⟩ := h k hk
    refine ⟨by rw [hpt]; exact h1, fun j => ?_⟩
    rw [FEnv.find?_push_of_bounded hb,
      beq_false_of_ne (isProjFnShape_false_ne_projFn hnp)]
    exact h2 j

private theorem NoOrphanProjAux.pushAll_of_safe {fe : FEnv md} (hb : IdxBounded fe)
    (h : NoOrphanProjAux fe) {L : List (ConstantInfo md)}
    (hsafe : ∀ c ∈ L, c.name.isProjFnShape = false ∨
      ∃ T, c.name = projTableName T ∧ T ∈ L.map (·.name)) :
    NoOrphanProjAux (FEnv.pushAll L fe) := by
  intro k hk
  have hnotL : ∀ c ∈ L, c.name ≠ k := by
    intro c hc hck
    have his := find?_pushAll_mem_isSome' hb (L := L) (List.mem_map.mpr ⟨c, hc, hck⟩)
    rw [hk] at his; exact nomatch his
  have hfeK : fe.find? k = none := by
    rw [find?_pushAll_eq_of_not_in hb hnotL] at hk
    exact hk
  obtain ⟨h1, h2⟩ := h k hfeK
  have hnotPT : ∀ c ∈ L, c.name ≠ projTableName k := by
    intro c hc hpt
    rcases hsafe c hc with hnp | ⟨T, hT, hTmem⟩
    · exact isProjFnShape_false_ne_projTable hnp hpt
    · rw [hT] at hpt
      have hTeq : T = k := by
        unfold projTableName auxKey at hpt
        injection hpt
      subst hTeq
      obtain ⟨c', hc', hc'n⟩ := List.mem_map.mp hTmem
      exact hnotL c' hc' hc'n
  have hnotPF : ∀ j, ∀ c ∈ L, c.name ≠ projFnName k j := by
    intro j c hc hpf
    rcases hsafe c hc with hnp | ⟨T, hT, _⟩
    · exact isProjFnShape_false_ne_projFn hnp hpf
    · rw [hT] at hpf
      unfold projTableName projFnName auxKey at hpf
      injection hpf with _ h2'
      exact nomatch h2'
  exact ⟨by rw [find?_pushAll_eq_of_not_in hb hnotPT]; exact h1,
    fun j => by rw [find?_pushAll_eq_of_not_in hb (hnotPF j)]; exact h2 j⟩

private theorem basisKind_declsA_nonProj (kind : BasisKind) :
    ∀ c ∈ kind.declsA (md := md), c.name.isProjFnShape = false := by
  cases kind with
  | eqK =>
    intro c hc
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> rfl
  | natK =>
    intro c hc
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> rfl
  | emptyK =>
    intro c hc
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl
  | punitK =>
    intro c hc
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> rfl
  | falseK =>
    intro c hc
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl
  | quotK =>
    intro c hc
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem foldlM_installBasisDeclF_eq :
    ∀ (cs : List (ConstantInfo md)) (fe fe' : FEnv md) (s s' : CState md),
      cs.foldlM (installBasisDeclF (m := CheckCM md)) fe s = .ok (fe', s') →
      fe' = FEnv.pushAll cs fe
  | [], fe, fe', _, _, h => by
    simp only [List.foldlM_nil] at h
    exact (cm_pure_ok h).1
  | c :: cs, fe, fe', _, _, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨fe1, _, h1, hrest⟩ := cm_bind_ok h
    have hfe1 : fe1 = fe.push c := by
      unfold installBasisDeclF at h1
      obtain ⟨_, h1⟩ := cm_unless_throw_ok h1
      exact (cm_pure_ok h1).1
    subst hfe1
    exact foldlM_installBasisDeclF_eq cs (fe.push c) fe' _ _ hrest

private theorem checkBasisDeclC_noOrphan {fe fe' : FEnv md} (hb : IdxBounded fe)
    (h : NoOrphanProjAux fe) {kind : BasisKind} {s s' : CState md}
    (hrun : checkBasisDeclC fe kind s = .ok (fe', s')) :
    NoOrphanProjAux fe' := by
  unfold checkBasisDeclC at hrun
  have hfold : kind.declsA.foldlM (installBasisDeclF (m := CheckCM md)) fe s = .ok (fe', s') := by
    by_cases hq : kind = .quotK
    · rw [if_pos hq] at hrun
      obtain ⟨_, hrun⟩ := cm_unless_throw_ok hrun
      exact hrun
    · rw [if_neg hq] at hrun
      exact hrun
  rw [foldlM_installBasisDeclF_eq _ _ _ _ _ hfold]
  exact h.pushAll_of_safe hb (fun c hc => Or.inl (basisKind_declsA_nonProj kind c hc))

private theorem checkConstantValC_nonProj {mode : CheckMode} {fe : FEnv md}
    {cv cvA : ConstantVal md} {jty : Expr md} {s s' : CState md}
    (h : checkConstantValC mode fe cv s = .ok ((cvA, jty), s')) :
    cvA.name.isProjFnShape = false := by
  unfold checkConstantValC at h
  obtain ⟨_, h⟩ := cm_if_throw_ok h
  obtain ⟨_, h⟩ := cm_if_throw_ok h
  obtain ⟨hnp, h⟩ := cm_if_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_if_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨hEq, _⟩ := cm_pure_ok h
  obtain ⟨rfl, _⟩ := hEq
  exact Bool.eq_false_iff.mpr hnp

private theorem annotConstantValC_nonProj {mode : CheckMode} {fe : FEnv md}
    {cv cvA : ConstantVal md} {jty : Expr md} {s s' : CState md}
    (h : annotConstantValC mode fe cv s = .ok ((cvA, jty), s')) :
    cvA.name.isProjFnShape = false := by
  unfold annotConstantValC at h
  obtain ⟨_, h⟩ := cm_if_throw_ok h
  obtain ⟨_, h⟩ := cm_if_throw_ok h
  obtain ⟨hnp, h⟩ := cm_if_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_if_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨hEq, _⟩ := cm_pure_ok h
  obtain ⟨rfl, _⟩ := hEq
  exact Bool.eq_false_iff.mpr hnp

private theorem checkDefnValC_eq_push {mode : CheckMode} {fe fe' : FEnv md}
    {cvA : ConstantVal md} {jty value : Expr md} {hint : ReducibilityHint}
    {s s' : CState md}
    (h : checkDefnValC mode fe cvA jty value hint s = .ok (fe', s')) :
    ∃ vE, fe' = fe.push (.defnInfo cvA vE hint) := by
  unfold checkDefnValC at h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_if_throw_ok h
  obtain ⟨jv, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨rfl, _⟩ := cm_pure_ok h
  exact ⟨jv, rfl⟩

private theorem checkThmValC_eq_push {mode : CheckMode} {fe fe' : FEnv md}
    {cvA : ConstantVal md} {jty value : Expr md} {s s' : CState md}
    (h : checkThmValC mode fe cvA jty value s = .ok (fe', s')) :
    fe' = fe.push (.thmInfo cvA value) := by
  unfold checkThmValC at h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_if_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  exact (cm_pure_ok h).1

private theorem checkOpaqueValC_eq_push {mode : CheckMode} {fe fe' : FEnv md}
    {cvA : ConstantVal md} {jty value : Expr md} {s s' : CState md}
    (h : checkOpaqueValC mode fe cvA jty value s = .ok (fe', s')) :
    fe' = fe.push (.axiomInfo cvA) := by
  unfold checkOpaqueValC at h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_if_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, _, _, h⟩ := cm_bind_ok h
  obtain ⟨_, h⟩ := cm_unless_throw_ok h
  exact (cm_pure_ok h).1

theorem NoOrphanProjAux.checkBlockS {mode : CheckMode} {fe fe' : FEnv md}
    (hb : IdxBounded fe) (h : NoOrphanProjAux fe)
    {block : List (ConstantInfo md)} {p₀ : BlockParts md} {s s' : CState md}
    (hrun : checkBlockS mode fe block p₀ s = .ok (fe', s')) :
    NoOrphanProjAux fe' := by
  unfold Ix.Kernel.Cached.checkBlockS at hrun
  obtain ⟨_, hrun⟩ := cm_unless_throw_ok hrun
  obtain ⟨_, hrun⟩ := cm_unless_throw_ok hrun
  obtain ⟨_, _, _, hrun⟩ := cm_bind_ok hrun
  obtain ⟨q₁, _, hpass, htail⟩ := cm_bind_ok hrun
  obtain ⟨hInds, _, _, _, hMemEq, _, hLindsNm, _, hLindsG, hLctorsG, _, _⟩ :=
    checkBlockPassS_extract hpass
  obtain ⟨recInfos, L_tbl, hfe'Eq, _, hRecProj, _, hLtbl⟩ :=
    checkBlockTailC_extract hInds htail
  rw [hfe'Eq]
  refine h.pushAll_of_safe hb fun c hc => ?_
  rcases List.mem_append.mp hc with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact Or.inl (hLindsG c h1).2
      · exact Or.inl (hLctorsG c h2).2
    · exact Or.inl (hRecProj c h3)
  · obtain ⟨tbl, rfl, hsn⟩ := hLtbl c h4
    refine Or.inr ⟨tbl.structName, rfl, ?_⟩
    rw [hMemEq, ← hLindsNm] at hsn
    obtain ⟨c₀, hc₀, hc₀n⟩ := List.mem_map.mp hsn
    exact List.mem_map.mpr ⟨c₀, List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hc₀)), hc₀n⟩

private theorem checkDeclC_noOrphan {mode : CheckMode} {ev : Evidences md}
    {fe fe' : FEnv md} (hb : IdxBounded fe) (h : NoOrphanProjAux fe)
    {pd : Declaration md} {s s' : CState md}
    (hrun : checkDeclC mode ev fe pd s = .ok (fe', s')) :
    NoOrphanProjAux fe' := by
  unfold checkDeclC at hrun
  cases pd with
  | defnDecl cv value hint =>
    dsimp only at hrun
    obtain ⟨_, hrun⟩ := cm_if_throw_ok hrun
    obtain ⟨⟨cvA, jty⟩, _, hcv, hrun⟩ := cm_bind_ok hrun
    have hnp := checkConstantValC_nonProj hcv
    dsimp only at hrun
    by_cases hnat : (natOpNames.contains cvA.name || natDivModNames.contains cvA.name) = true
    · simp only [hnat, ↓reduceIte] at hrun
      obtain ⟨fe2, _, hdef, hrun⟩ := cm_bind_ok hrun
      obtain ⟨vE, rfl⟩ := checkDefnValC_eq_push hdef
      have hafterOp : ∃ s₁, (if natDivModNames.contains cvA.name = true then
          checkDivModEvidenceF (sharedOpsC mode fe) ev fe (fe.push (.defnInfo cvA vE hint)) cvA.name >>=
            fun _ => pure (fe.push (.defnInfo cvA vE hint))
        else pure (fe.push (.defnInfo cvA vE hint))) s₁ = .ok (fe', s') := by
        by_cases hop : natOpNames.contains cvA.name = true
        · simp only [hop, ↓reduceIte] at hrun
          obtain ⟨_, hrun⟩ := cm_unless_throw_ok hrun
          obtain ⟨_, hrun⟩ := cm_unless_throw_ok hrun
          cases hfd : (fe.push (.defnInfo cvA vE hint)).find? cvA.name with
          | none => rw [hfd] at hrun; exact False.elim (cm_throw_bind_ne_ok hrun)
          | some ci =>
            rw [hfd] at hrun
            cases ci with
            | defnInfo _ _ _ =>
              dsimp only at hrun
              obtain ⟨_, _, _, hrun⟩ := cm_bind_ok hrun
              obtain ⟨_, hrun⟩ := cm_unless_throw_ok hrun
              exact ⟨_, hrun⟩
            | _ => exact False.elim (cm_throw_bind_ne_ok hrun)
        · simp only [hop] at hrun
          exact ⟨_, hrun⟩
      obtain ⟨_, hr⟩ := hafterOp
      have hfe' : fe' = fe.push (.defnInfo cvA vE hint) := by
        by_cases hdm : natDivModNames.contains cvA.name = true
        · simp only [hdm, ↓reduceIte] at hr
          obtain ⟨_, _, _, hr⟩ := cm_bind_ok hr
          exact (cm_pure_ok hr).1
        · simp only [hdm] at hr
          exact (cm_pure_ok hr).1
      rw [hfe']
      exact h.push_nonProj hb hnp
    · simp only [hnat] at hrun
      obtain ⟨vE, rfl⟩ := checkDefnValC_eq_push hrun
      exact h.push_nonProj hb hnp
  | thmDecl cv value =>
    dsimp only at hrun
    obtain ⟨_, hrun⟩ := cm_if_throw_ok hrun
    obtain ⟨⟨cvA, jty⟩, _, hcv, hrun⟩ := cm_bind_ok hrun
    have hnp := checkConstantValC_nonProj hcv
    dsimp only at hrun
    rw [checkThmValC_eq_push hrun]
    exact h.push_nonProj hb hnp
  | opaqueDecl cv value =>
    dsimp only at hrun
    split at hrun
    · split at hrun
      · split at hrun
        · exact False.elim (cm_throw_ne_ok hrun)
        · split at hrun
          · exact False.elim (cm_throw_ne_ok hrun)
          · split at hrun
            · exact False.elim (cm_throw_ne_ok hrun)
            · split at hrun
              · exact False.elim (cm_throw_ne_ok hrun)
              · obtain ⟨_, _, _, hrun⟩ := cm_bind_ok hrun
                obtain ⟨rfl, _⟩ := cm_pure_ok hrun
                exact h
      · exact False.elim (cm_throw_ne_ok hrun)
    · split at hrun
      · exact False.elim (cm_throw_ne_ok hrun)
      · obtain ⟨⟨cvA, jty⟩, _, hcv, hrun⟩ := cm_bind_ok hrun
        have hnp := checkConstantValC_nonProj hcv
        dsimp only at hrun
        rw [checkOpaqueValC_eq_push hrun]
        exact h.push_nonProj hb hnp
  | axiomDecl cv =>
    dsimp only at hrun
    split at hrun
    · split at hrun
      · obtain ⟨rfl, _⟩ := cm_pure_ok hrun; exact h
      · exact False.elim (cm_throw_ne_ok hrun)
    · split at hrun
      · split at hrun
        · split at hrun
          · exact False.elim (cm_throw_ne_ok hrun)
          · split at hrun
            · obtain ⟨_, _, _, hrun⟩ := cm_bind_ok hrun
              obtain ⟨rfl, _⟩ := cm_pure_ok hrun; exact h
            · split at hrun
              · exact False.elim (cm_throw_ne_ok hrun)
              · split at hrun
                · exact False.elim (cm_throw_ne_ok hrun)
                · split at hrun
                  · exact False.elim (cm_throw_ne_ok hrun)
                  · split at hrun
                    · exact False.elim (cm_throw_ne_ok hrun)
                    · obtain ⟨rfl, _⟩ := cm_pure_ok hrun; exact h
        · exact False.elim (cm_throw_ne_ok hrun)
      · split at hrun
        · exact False.elim (cm_throw_ne_ok hrun)
        · obtain ⟨⟨cvA, _⟩, _, hcv, hrun⟩ := cm_bind_ok hrun
          have hnp := checkConstantValC_nonProj hcv
          dsimp only at hrun
          split at hrun
          · obtain ⟨rfl, _⟩ := cm_pure_ok hrun
            exact h.push_nonProj hb hnp
          · split at hrun
            · exact False.elim (cm_throw_ne_ok hrun)
            · split at hrun
              · obtain ⟨rfl, _⟩ := cm_pure_ok hrun; exact h
              · exact False.elim (cm_throw_ne_ok hrun)
  | basisDecl kind => exact checkBasisDeclC_noOrphan hb h hrun
  | indDecl block nP =>
    dsimp only at hrun
    obtain ⟨_, _, _, hrun⟩ := cm_bind_ok hrun
    cases hbp : basisPinHit block with
    | some kind =>
      rw [hbp] at hrun
      exact checkBasisDeclC_noOrphan hb h hrun
    | none =>
      rw [hbp] at hrun
      dsimp only at hrun
      by_cases hpar : indParamsOk nP block = true
      · simp only [hpar, ↓reduceIte] at hrun
        cases hparts : blockParts? nP block with
        | some p =>
          rw [hparts] at hrun
          exact h.checkBlockS hb hrun
        | none =>
          rw [hparts] at hrun
          unfold checkShapelessS at hrun
          obtain ⟨_, _, _, hrun⟩ := cm_bind_ok hrun
          obtain ⟨_, _, _, hrun⟩ := cm_bind_ok hrun
          exact False.elim (cm_throw_ne_ok hrun)
      · simp only [hpar] at hrun
        exact False.elim (cm_throw_ne_ok hrun)
  | quotDecl k cv =>
    dsimp only at hrun
    split at hrun
    · split at hrun
      · exact checkBasisDeclC_noOrphan hb h hrun
      · obtain ⟨rfl, _⟩ := cm_pure_ok hrun; exact h
    · exact False.elim (cm_throw_ne_ok hrun)

theorem NoOrphanProjAux.annotStepC {mode : CheckMode} {ev : Evidences md} {i : Nat}
    {fe fe' : FEnv md} {pend pend' : Array (PendingCheck md)} {pd : Declaration md}
    {s s' : CState md} (hb : IdxBounded fe) (h : NoOrphanProjAux fe)
    (hstep : annotStepC mode ev i fe pend pd s = .ok ((fe', pend'), s')) :
    NoOrphanProjAux fe' := by
  have hord : ∀ {pd'}, (do pure (← checkDeclStepC mode ev fe pd', pend) :
      (CheckCM md) (FEnv md × Array (PendingCheck md))) s = .ok ((fe', pend'), s') →
      NoOrphanProjAux fe' := by
    intro pd' hr
    obtain ⟨fe1, _, h1, hr⟩ := cm_bind_ok hr
    obtain ⟨hEq, _⟩ := cm_pure_ok hr
    obtain ⟨rfl, _⟩ := hEq
    unfold checkDeclStepC at h1
    obtain ⟨_, _, _, h2⟩ := cm_bind_ok h1
    exact checkDeclC_noOrphan hb h h2
  unfold Ix.Kernel.Cached.annotStepC at hstep
  cases pd with
  | defnDecl cv value hint =>
    dsimp only at hstep
    split at hstep
    · exact hord hstep
    · obtain ⟨r, _, hval, hstep⟩ := cm_bind_ok hstep
      unfold annotValueC at hval
      obtain ⟨_, _, _, hval⟩ := cm_bind_ok hval
      obtain ⟨⟨cvA, jty⟩, _, hcv, hval⟩ := cm_bind_ok hval
      have hnp := annotConstantValC_nonProj hcv
      obtain ⟨_, _, _, hval⟩ := cm_bind_ok hval
      obtain ⟨rfl, _⟩ := cm_pure_ok hval
      obtain ⟨hEq, _⟩ := cm_pure_ok hstep
      obtain ⟨rfl, _⟩ := hEq
      exact h.push_nonProj hb hnp
  | thmDecl cv value =>
    dsimp only at hstep
    obtain ⟨_, _, _, hstep⟩ := cm_bind_ok hstep
    obtain ⟨⟨cvA, jty⟩, _, hcv, hstep⟩ := cm_bind_ok hstep
    have hnp := annotConstantValC_nonProj hcv
    obtain ⟨hEq, _⟩ := cm_pure_ok hstep
    obtain ⟨rfl, _⟩ := hEq
    exact h.push_nonProj hb hnp
  | opaqueDecl cv value =>
    dsimp only at hstep
    split at hstep
    · exact hord hstep
    · obtain ⟨r, _, hval, hstep⟩ := cm_bind_ok hstep
      unfold annotValueC at hval
      obtain ⟨_, _, _, hval⟩ := cm_bind_ok hval
      obtain ⟨⟨cvA, jty⟩, _, hcv, hval⟩ := cm_bind_ok hval
      have hnp := annotConstantValC_nonProj hcv
      obtain ⟨_, _, _, hval⟩ := cm_bind_ok hval
      obtain ⟨rfl, _⟩ := cm_pure_ok hval
      obtain ⟨hEq, _⟩ := cm_pure_ok hstep
      obtain ⟨rfl, _⟩ := hEq
      exact h.push_nonProj hb hnp
  | axiomDecl _ | basisDecl _ | indDecl _ _ | quotDecl _ _ => exact hord hstep

theorem NoOrphanProjAux.annotDeclStep {mode : CheckMode} {ev : Evidences md}
    {p q : Nat × FEnv md × Array (PendingCheck md)} {pd : Declaration md}
    {s s' : CState md} (hb : IdxBounded p.2.1) (h : NoOrphanProjAux p.2.1)
    (hstep : annotDeclStep mode ev p pd s = .ok (q, s')) :
    NoOrphanProjAux q.2.1 := by
  obtain ⟨fe', pend', rfl, hstepC⟩ := annotDeclStep_ok hstep
  exact h.annotStepC hb hstepC

private theorem pushAll_mkFEnv_eq :
    ∀ (cs : List (ConstantInfo md)) (f : FEnv md),
      f = mkFEnv f.env → FEnv.pushAll cs f = mkFEnv (FEnv.pushAll cs f).env
  | [], _, hf => hf
  | c :: cs, f, hf => pushAll_mkFEnv_eq cs (f.push c) (mkFEnv_push_eq hf c)

/-- Every accepting `InstallRun` starting from a canonical `EnvClosedInv` and
`NoOrphanProjAux` environment preserves `NoOrphanProjAux`. -/
theorem NoOrphanProjAux.installRun {mode : CheckMode} {ev : Evidences md}
    {ds : List (Declaration md)}
    {p q : Nat × FEnv md × Array (PendingCheck md)} {s s' : CState md}
    (hcanon : p.2.1 = mkFEnv p.2.1.env)
    (hInv : EnvClosedInv p.2.1)
    (hNoOrphan : NoOrphanProjAux p.2.1)
    (hRun : InstallRun mode ev ds p s q s') :
    NoOrphanProjAux q.2.1 := by
  induction hRun with
  | nil _ _ => exact hNoOrphan
  | @cons pd ds p p₁ q s s₁ s' hstep rest ih =>
    have hb : IdxBounded p.2.1 := hcanon ▸ IdxBounded.of_mkFEnv p.2.1.env
    obtain ⟨fe', pend', rfl, hstepC⟩ := annotDeclStep_ok hstep
    obtain ⟨L, hfe', _, hInv', _⟩ :=
      annotStepC_envClosedInv mode ev p.1 hcanon hInv p.2.2 pd s (fe', pend') s₁ hstepC
    dsimp only at hfe' hInv'
    have hcanon' : fe' = mkFEnv fe'.env := by
      rw [hfe']
      exact pushAll_mkFEnv_eq L p.2.1 hcanon
    exact ih hcanon' hInv' (hNoOrphan.annotStepC hb hstepC)

/-- Every environment produced by an accepting `InstallRun` from
`mkFEnv Env.empty` automatically satisfies `NoOrphanProjAux`. -/
theorem NoOrphanProjAux.installRun_empty {mode : CheckMode} {ev : Evidences md}
    {ds : List (Declaration md)} {pos₀ : Nat} {pend₀ : Array (PendingCheck md)}
    {q : Nat × FEnv md × Array (PendingCheck md)} {s s' : CState md}
    (hRun : InstallRun mode ev ds (pos₀, mkFEnv Env.empty, pend₀) s q s') :
    NoOrphanProjAux q.2.1 :=
  NoOrphanProjAux.installRun rfl EnvClosedInv.empty NoOrphanProjAux.empty hRun

end NoOrphanProjAuxInv

/-! ## Section 4: Capstone theorems (`checkBlockS_ext_closed`, `annotDeclStep_ind_of_ext`) -/

section Capstones

private theorem noOrphan_proj_eq {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hNoOrphan₂ : NoOrphanProjAux fe₂)
    {k : Key md} (hFresh₂ : fe₂.find? k = none) :
    fe₂.find? (projTableName k) = fe₁.find? (projTableName k) ∧
    ∀ j, fe₂.find? (projFnName k j) = fe₁.find? (projFnName k j) := by
  obtain ⟨hpt2, hpf2⟩ := hNoOrphan₂ k hFresh₂
  have hpt1 : fe₁.find? (projTableName k) = none := by
    cases h1 : fe₁.find? (projTableName k) with
    | none => rfl
    | some ci => rw [hExt.ext _ _ h1] at hpt2; exact nomatch hpt2
  refine ⟨by rw [hpt2, hpt1], fun j => ?_⟩
  have hpf2j := hpf2 j
  have hpf1j : fe₁.find? (projFnName k j) = none := by
    cases h1 : fe₁.find? (projFnName k j) with
    | none => rfl
    | some ci => rw [hExt.ext _ _ h1] at hpf2j; exact nomatch hpf2j
  rw [hpf2j, hpf1j]

private theorem strLit_pushAll_of_safe {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hb₁ : IdxBounded fe₁) (hb₂ : IdxBounded fe₂)
    {L : List (ConstantInfo md)}
    (hFresh₁ : ∀ c ∈ L, fe₁.find? c.name = none)
    (hFresh₂ : ∀ c ∈ L, fe₂.find? c.name = none)
    (hSafe : strLitSupportedF fe₁ = true ∨ ∀ c ∈ L, c.name ∉ (strLitKeyList (md := md))) :
    strLitSupportedF (FEnv.pushAll L fe₂) = strLitSupportedF (FEnv.pushAll L fe₁) := by
  rcases hSafe with hTrue | hDisj
  · have hExt1 : ∀ k ci, fe₁.find? k = some ci → (FEnv.pushAll L fe₁).find? k = some ci :=
      FEnv.find?_pushAll_extends hb₁ hFresh₁
    have hExt2 : ∀ k ci, fe₁.find? k = some ci → (FEnv.pushAll L fe₂).find? k = some ci :=
      fun k ci hf => FEnv.find?_pushAll_extends hb₂ hFresh₂ k ci (hExt.ext k ci hf)
    have h1 := strLitSupportedF_eq_of_true hExt1 hTrue
    have h2 := strLitSupportedF_eq_of_true hExt2 hTrue
    rw [h1, h2]
  · exact strLitSupportedF_pushAll_of_disjoint hExt hb₁ hb₂ hDisj

private theorem mem_blockCtorInfosOf {nP : Nat} :
    ∀ {css : List (List (ConstantVal md × Nat))} {cs : List (ConstantVal md × Nat)}
      {c : ConstantVal md × Nat},
      cs ∈ css → c ∈ cs → ConstantInfo.ctorInfo c.1 nP c.2 ∈ blockCtorInfosOf nP css
  | [], _, _, hcs, _ => nomatch hcs
  | xs :: rest, cs, c, hcs, hc => by
    rcases List.mem_cons.mp hcs with rfl | hrest
    · refine List.mem_append_left _ ?_
      clear hcs
      induction cs with
      | nil => exact nomatch hc
      | cons y ys ih =>
        rcases List.mem_cons.mp hc with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hy)
    · exact List.mem_append_right _ (mem_blockCtorInfosOf hrest hc)

/-- **Unconditional `checkBlockS` closed-extension transport**:
instantiates `coreKnotI_ext`, `BlockExt/Inds`, `BlockExt/CtorsPos`, and
`BlockExt/RecTail` to transport any accepted worker run of `checkBlockS` on
`fe₁` to any closed extension `fe₂`, requiring only O(|block|) worker input
guards (`blockInputsClosed`, `blockStrLitSafe`), zero-cost `NoOrphanProjAux fe₂`,
and O(|added|) commit-time freshness on `newConstsC fe₁ fe₁'`. -/
theorem checkBlockS_ext_closed {mode : CheckMode} {fe₁ fe₂ fe₁' : FEnv md}
    (hExt : ClosedExt fe₁ fe₂)
    (hb₁ : IdxBounded fe₁) (hb₂ : IdxBounded fe₂)
    (hName₁ : ∀ k ci, fe₁.find? k = some ci → ci.name = k)
    (hNoOrphan₂ : NoOrphanProjAux fe₂)
    {block : List (ConstantInfo md)} {p₀ : BlockParts md} {s s' : CState md}
    (hInputs : blockInputsClosed fe₁ p₀ = true)
    (hStrLit : blockStrLitSafe fe₁ p₀ = true)
    (hFresh₂ : ∀ c ∈ newConstsC fe₁ fe₁', fe₂.find? c.name = none)
    (hrun : checkBlockS mode fe₁ block p₀ s = .ok (fe₁', s')) :
    checkBlockS mode fe₂ block p₀ s =
      .ok (FEnv.pushAll (newConstsC fe₁ fe₁').reverse fe₂, s') ∧
    fe₁' = FEnv.pushAll (newConstsC fe₁ fe₁').reverse fe₁ ∧
    newConstsC fe₁ fe₁' =
      newConstsC fe₂ (FEnv.pushAll (newConstsC fe₁ fe₁').reverse fe₂) ∧
    StateClosed fe₁' s' ∧
    IdxBounded fe₁' ∧
    IdxBounded (FEnv.pushAll (newConstsC fe₁ fe₁').reverse fe₂) := by
  -- Unpack worker guards from `blockInputsClosed` and `blockStrLitSafe`
  unfold blockInputsClosed at hInputs
  simp only [Bool.and_eq_true] at hInputs
  obtain ⟨⟨⟨hInFormers, hInCtors⟩, hInMots⟩, hInRecs⟩ := hInputs
  have hFormersAll := List.all_eq_true.mp hInFormers
  have hCtorsAll := List.all_eq_true.mp hInCtors
  have hRecsAll := List.all_eq_true.mp hInRecs
  unfold blockStrLitSafe at hStrLit
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hStrLit
  -- Pre-extract the exact `q₁` and `checkBlockTailC` from `hrun`
  have hUnpack : ∃ q₀ s₀,
      checkBlockPassS mode fe₁ p₀ (blockRawRec p₀) s.flushed = .ok (q₀, s₀) ∧
      checkBlockTailC mode block fe₁ q₀ s₀ = .ok (fe₁', s') := by
    have hr := hrun
    unfold checkBlockS at hr
    obtain ⟨_, hr⟩ := cm_unless_throw_ok hr
    obtain ⟨_, hr⟩ := cm_unless_throw_ok hr
    obtain ⟨_, sfl, hfl, hr⟩ := cm_bind_ok hr
    rw [flushC_ok_eq hfl] at hr
    obtain ⟨q₀, s₀, hp, ht⟩ := cm_bind_ok hr
    exact ⟨q₀, s₀, hp, ht⟩
  obtain ⟨q₀, s₀, hpass₀, htail₀⟩ := hUnpack
  -- Delegate to `RecTail.checkBlockS_ext`
  have hMain := checkBlockS_ext (mode := mode) (fe₀₁ := fe₁) (fe₀₂ := fe₂)
    (fun h => coreKnotI_ext h checkFuel) hb₁ hb₂ (fun q₁ s₁ hpass₁ => by
      -- Determinism of `CheckCM`: `(q₁, s₁) = (q₀, s₀)`
      have hqEq : q₁ = q₀ ∧ s₁ = s₀ := by
        rw [hpass₀] at hpass₁
        exact Prod.mk.inj (Except.ok.inj hpass₁.symm)
      obtain ⟨rfl, rfl⟩ := hqEq
      -- Extract pushed lists, name equalities, non-proj, and Nodup
      obtain ⟨hInds1, hMemEq, hRecsEq, hnPEq, hMemNamesEq, hAllCtorsEq,
        hLindsNm, hLctorsNm, hLindsG, hLctorsG, hParamsLen, hRdEq⟩ :=
        checkBlockPassS_extract hpass₁
      obtain ⟨recInfos, L_tbl, hfe₁'All, hRecNm, hRecProj, hNodup123, _⟩ :=
        checkBlockTailC_extract hInds1 htail₀
      let L_inds := indInfosOf q₁.p.toBlockShape (blockRawRec p₀) q₁.cvTas 0
      let L_ctors := blockCtorInfosOf q₁.p.nP q₁.ctorsAs
      let fe₁₂ := FEnv.pushAll L_inds fe₂
      let fe₂₁ := consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁
      let fe₂₂ := consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂
      -- Freshness in `fe₂` for every constant in `L_inds ++ L_ctors ++ recInfos ++ L_tbl`
      have hFreshAll₂ : ∀ c ∈ L_inds ++ L_ctors ++ recInfos ++ L_tbl, fe₂.find? c.name = none := by
        intro c hc
        apply hFresh₂ c
        rw [hfe₁'All, newConstsC_pushAll]
        exact List.mem_reverse.mpr hc
      have hFreshInds₂ : ∀ c ∈ L_inds, fe₂.find? c.name = none :=
        fun c hc => hFreshAll₂ c (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc)))
      have hFreshCtors₂ : ∀ c ∈ L_ctors, fe₂.find? c.name = none :=
        fun c hc => hFreshAll₂ c (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))
      have hFreshRecs₂ : ∀ c ∈ recInfos, fe₂.find? c.name = none :=
        fun c hc => hFreshAll₂ c (List.mem_append_left _ (List.mem_append_right _ hc))
      have hFreshInds₁ : ∀ c ∈ L_inds, fe₁.find? c.name = none := by
        intro c hc
        cases hf : fe₁.find? c.name with
        | none => rfl
        | some cj =>
          have h2 := hFreshInds₂ c hc
          rw [hExt.ext _ _ hf] at h2
          exact nomatch h2
      -- Disjointness from `hNodup123`
      have hDisj12 : ∀ a ∈ L_inds, ∀ b ∈ L_ctors, a.name ≠ b.name := by
        have hnd : (L_inds.map (·.name) ++ L_ctors.map (·.name)).Nodup := by
          have h123 : ((L_inds ++ L_ctors).map (·.name) ++ recInfos.map (·.name)).Nodup := by
            simpa [List.map_append] using hNodup123
          simpa [List.map_append] using (List.nodup_append.mp h123).1
        intro a ha b hb heq
        exact (List.nodup_append.mp hnd).2.2 a.name (List.mem_map.mpr ⟨a, ha, rfl⟩)
          b.name (List.mem_map.mpr ⟨b, hb, rfl⟩) heq
      have hDisj12_3 : ∀ a ∈ L_inds ++ L_ctors, ∀ b ∈ recInfos, a.name ≠ b.name := by
        have h123 : ((L_inds ++ L_ctors).map (·.name) ++ recInfos.map (·.name)).Nodup := by
          simpa [List.map_append] using hNodup123
        intro a ha b hb heq
        exact (List.nodup_append.mp h123).2.2 a.name (List.mem_map.mpr ⟨a, ha, rfl⟩)
          b.name (List.mem_map.mpr ⟨b, hb, rfl⟩) heq
      -- Former-stage freshness & resolution for `checkBlockIndsF_ext`
      have hMemFresh₂ : ∀ ms ∈ p₀.members, fe₂.find? ms.cvT.name = none := by
        intro ms hms
        have hmem : ms.cvT.name ∈ L_inds.map (·.name) := by
          rw [hLindsNm]; exact List.mem_map.mpr ⟨ms, hms, rfl⟩
        obtain ⟨c, hc, hcn⟩ := List.mem_map.mp hmem
        rw [← hcn]; exact hFreshInds₂ c hc
      have hMemTys : ∀ ms ∈ p₀.members, constsResolveFP fe₁ ms.cvT.type = true := by
        intro ms hms
        rw [← constsResolveBy_find?_eq_FP]
        exact hFormersAll ms hms
      -- Stage 1 (`checkBlockIndsF_ext`) + `ClosedExt.consBlockIndsF`
      have hCvFresh₂ : ∀ cv ∈ q₁.cvTas, fe₂.find? cv.name = none := by
        intro cv hcv
        have hmem : cv.name ∈ L_inds.map (·.name) := by
          rw [indInfosOf_map_name]; exact List.mem_map.mpr ⟨cv, hcv, rfl⟩
        obtain ⟨c, hc, hcn⟩ := List.mem_map.mp hmem
        rw [← hcn]; exact hFreshInds₂ c hc
      have hCvUnres : ∀ cv ∈ q₁.cvTas, reservedBasisNames.contains cv.name = false := by
        intro cv hcv
        have hmem : cv.name ∈ L_inds.map (·.name) := by
          rw [indInfosOf_map_name]; exact List.mem_map.mpr ⟨cv, hcv, rfl⟩
        obtain ⟨c, hc, hcn⟩ := List.mem_map.mp hmem
        rw [← hcn]; exact (hLindsG c hc).1
      -- Extract `checkBlockIndsF` from `hpass₁` to obtain `∀ cv ∈ q₁.cvTas, constsResolveFP fe₁ cv.type = true`
      have hIndsStep : ∀ s₁',
          checkBlockIndsF (blockOpsC mode fe₁) fe₁ p₀ (blockRawRec p₀) s.flushed =
            .ok ((q₁.env₁, q₁.cvTas, q₁.p.toBlockShape), s₁') →
          newConstsWFC fe₁ q₁.env₁ = true →
          checkBlockIndsF (blockOpsC mode fe₂) fe₂ p₀ (blockRawRec p₀) s.flushed =
            .ok ((fe₁₂, q₁.cvTas, q₁.p.toBlockShape), s₁') ∧
          newConstsWFC fe₂ fe₁₂ = true ∧
          (∀ cv ∈ q₁.cvTas, constsResolveFP fe₁ cv.type = true) := by
        intro s₁' hinds₁ hwf₁
        have hops := blockOpsC_ext (mode := mode) (coreKnotI_ext hExt checkFuel)
        have hindExt := checkBlockIndsF_ext hExt hops (isRec := blockRawRec p₀) hMemFresh₂ hMemTys
          (stateClosed_flushed_any fe₁ s)
        obtain ⟨_, hinds₂, _, hcvProps, _⟩ := hindExt.2 q₁.env₁ q₁.cvTas q₁.p.toBlockShape s₁' hinds₁
        rw [consBlockIndsF_eq_pushAll] at hinds₂
        have hmono1 : ∀ k ci, q₁.env₁.find? k = some ci → fe₁₂.find? k = some ci := by
          rw [hInds1]
          intro k ci hf
          rw [FEnv.find?_pushAll_of_bounded hb₁ L_inds k] at hf
          rw [FEnv.find?_pushAll_of_bounded hb₂ L_inds k]
          cases hl : L_inds.reverse.find? (fun c => c.name == k) with
          | some c => rw [hl] at hf; exact hf
          | none => rw [hl] at hf; exact hExt.ext k ci hf
        have hwf₂ : newConstsWFC fe₂ fe₁₂ = true := by
          rw [hInds1] at hwf₁
          exact newConstsWFC_pushAll_mono (by rw [← hInds1]; exact hmono1) hwf₁
        exact ⟨hinds₂, hwf₂, fun cv hcv => (hcvProps cv hcv).2⟩
      -- Get `hCvTys0 : ∀ cv ∈ q₁.cvTas, constsResolveFP fe₁ cv.type = true`
      have hCvTys0 : ∀ cv ∈ q₁.cvTas, constsResolveFP fe₁ cv.type = true := by
        have hp := hpass₁
        unfold checkBlockPassS at hp
        obtain ⟨⟨fe11, cvTas1, p1⟩, s1', hinds1, hp⟩ := cm_bind_ok hp
        dsimp only at hp
        obtain ⟨hwf1, hp⟩ := cm_unless_throw_ok hp
        obtain ⟨_, _, _, hp⟩ := cm_bind_ok hp
        obtain ⟨⟨_, _, _⟩, _, _, hp⟩ := cm_bind_ok hp
        dsimp only at hp
        obtain ⟨⟨_, _⟩, _, _, hp⟩ := cm_bind_ok hp
        dsimp only at hp
        obtain ⟨⟨_, _, _⟩, _, _, hp⟩ := cm_bind_ok hp
        dsimp only at hp
        obtain ⟨⟨_, _, _⟩, _, _, hp⟩ := cm_bind_ok hp
        dsimp only at hp
        obtain ⟨_, _, _, hp⟩ := cm_bind_ok hp
        obtain ⟨hq, _⟩ := cm_pure_ok hp
        subst hq
        exact (hIndsStep s1' hinds1 hwf1).2.2
      have hStrLit1 : strLitSupportedF (consBlockIndsF q₁.p.toBlockShape (blockRawRec p₀) q₁.cvTas 0 fe₂) =
          strLitSupportedF (consBlockIndsF q₁.p.toBlockShape (blockRawRec p₀) q₁.cvTas 0 fe₁) := by
        rw [consBlockIndsF_eq_pushAll, consBlockIndsF_eq_pushAll]
        refine strLit_pushAll_of_safe hExt hb₁ hb₂ hFreshInds₁ hFreshInds₂ ?_
        rcases hStrLit with hTrue | ⟨hmDisj, _⟩
        · exact Or.inl hTrue
        · refine Or.inr fun c hc hmem => ?_
          have hcm : c.name ∈ p₀.memberNames := by
            rw [← hLindsNm]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
          have hall := List.all_eq_true.mp hmDisj c.name hcm
          simp at hall
          exact hall hmem
      obtain ⟨hExt₁', hb₁₁', hb₁₂'⟩ := ClosedExt.consBlockIndsF hExt hb₁ hb₂
        q₁.p.toBlockShape (blockRawRec p₀) q₁.cvTas hCvFresh₂ hCvUnres hCvTys0 hStrLit1
        (fun cv hcv => (noOrphan_proj_eq hExt hNoOrphan₂ (hCvFresh₂ cv hcv)).1)
        (fun cv hcv => (noOrphan_proj_eq hExt hNoOrphan₂ (hCvFresh₂ cv hcv)).2)
      have hExt₁ : ClosedExt q₁.env₁ fe₁₂ := by
        rw [hInds1]; simpa [consBlockIndsF_eq_pushAll, L_inds, fe₁₂] using hExt₁'
      have hb₁₁ : IdxBounded q₁.env₁ := by
        rw [hInds1]; simpa [consBlockIndsF_eq_pushAll, L_inds] using hb₁₁'
      have hb₁₂ : IdxBounded fe₁₂ := by
        simpa [consBlockIndsF_eq_pushAll, L_inds, fe₁₂] using hb₁₂'
      have hExt01 : ∀ k ci, fe₁.find? k = some ci → q₁.env₁.find? k = some ci := by
        rw [hInds1]; exact FEnv.find?_pushAll_extends hb₁ hFreshInds₁
      have hName₁₁ : ∀ k ci, q₁.env₁.find? k = some ci → ci.name = k := by
        rw [hInds1]; exact find?_name_pushAll hb₁ hName₁ L_inds
      have hCvTys1 : ∀ cv ∈ q₁.cvTas, constsResolveFP q₁.env₁ cv.type = true :=
        fun cv hcv => constsResolveFP_mono hExt01 (hCvTys0 cv hcv)
      have hHas1 : ∀ k, ((fe₁.find? k).isSome || p₀.memberNames.contains k) = true →
          (q₁.env₁.find? k).isSome = true := by
        intro k hk
        simp only [Bool.or_eq_true] at hk
        rcases hk with h0 | h1
        · cases hf : fe₁.find? k with
          | none => rw [hf] at h0; exact nomatch h0
          | some ci => rw [hExt01 k ci hf]; rfl
        · rw [hInds1]
          exact find?_pushAll_mem_isSome' hb₁ (by rw [hLindsNm]; simpa using h1)
      have hCtorsFresh12 : ∀ c ∈ q₁.p.allCtors, fe₁₂.find? c.1.name = none := by
        intro c hc
        rw [hAllCtorsEq] at hc
        have hmem : c.1.name ∈ L_ctors.map (·.name) := by
          rw [hLctorsNm]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
        obtain ⟨ci, hci, hcin⟩ := List.mem_map.mp hmem
        rw [← hcin]
        rw [find?_pushAll_eq_of_not_in hb₂ (fun a ha => hDisj12 a ha ci hci)]
        exact hFreshCtors₂ ci hci
      have hCtorsRes1 : ∀ c ∈ q₁.p.allCtors, constsResolveFP q₁.env₁ c.1.type = true := by
        intro c hc
        rw [hAllCtorsEq] at hc
        exact constsResolveFP_of_resolveBy hHas1 (hCtorsAll c hc)
      -- Establish `hMotRes` from `blockInputsClosed`
      have hClassNPcEq : classNPcOf q₁.p.toBlockShape q₁.env₁ = classNPcOf p₀.toBlockShape fe₁ := by
        funext I
        unfold classNPcOf
        rw [hMemNamesEq, hnPEq]
        by_cases hm : p₀.memberNames.contains I = true
        · rw [if_pos hm, if_pos hm]
        · rw [if_neg hm, if_neg hm, hInds1]
          have hnotL : ∀ c ∈ L_inds, c.name ≠ I := by
            intro c hc heq
            have hmem : I ∈ p₀.memberNames := by
              rw [← hLindsNm]; exact List.mem_map.mpr ⟨c, hc, heq⟩
            exact hm (List.contains_iff_mem.mpr hmem)
          rw [find?_pushAll_eq_of_not_in hb₁ hnotL]
      have hRdEq0 : classRead p₀.nP (classNPcOf p₀.toBlockShape fe₁) p₀.recs = some q₁.rd := by
        rw [← hnPEq, ← hRecsEq, ← hClassNPcEq]; exact hRdEq
      have hParamsCl : ∀ x ∈ q₁.params, constsResolveFP q₁.env₁ x = true := by
        have hp := hpass₁
        unfold checkBlockPassS at hp
        obtain ⟨⟨_, cvTas1, _⟩, _, _, hp⟩ := cm_bind_ok hp
        dsimp only at hp
        obtain ⟨_, hp⟩ := cm_unless_throw_ok hp
        obtain ⟨_, _, _, hp⟩ := cm_bind_ok hp
        obtain ⟨⟨_, _, _⟩, _, _, hp⟩ := cm_bind_ok hp
        dsimp only at hp
        obtain ⟨⟨ctx, holes⟩, _, hctx, hp⟩ := cm_bind_ok hp
        dsimp only at hp
        obtain ⟨⟨_, _, _⟩, _, _, hp⟩ := cm_bind_ok hp
        dsimp only at hp
        obtain ⟨⟨_, _, _⟩, _, _, hp⟩ := cm_bind_ok hp
        dsimp only at hp
        obtain ⟨_, _, _, hp⟩ := cm_bind_ok hp
        obtain ⟨hq, _⟩ := cm_pure_ok hp
        subst hq
        exact (blockNestCtx_ext hExt₁ hCvTys1 hctx).2.2.2.2.2.2.2.1
      have hMotRes : ∀ k ∈ q₁.rd.classes, ∀ d ∈ (classKeyCanon q₁.params k).ds,
          constsResolveFP q₁.env₁ d = true := by
        rw [hRdEq0] at hInMots
        have hMotsAll := List.all_eq_true.mp hInMots
        intro k hk d hd
        unfold classKeyCanon at hd
        obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
        have hd₀Ok := List.all_eq_true.mp (hMotsAll k hk) d₀ hd₀
        rw [← hParamsLen] at hd₀Ok
        exact constsResolveFP_targetCanonParams_of_motiveBy hHas1 hParamsCl hd₀Ok
      -- Stage 2: `CtorsPos.checkBlockPassS_ext`
      obtain ⟨hpass₂, hClosed, hs₁⟩ := checkBlockPassS_ext hExt hpass₁
        (fun s1' hi hw => let ⟨h1, h2, _⟩ := hIndsStep s1' hi hw; ⟨h1, h2⟩)
        hExt₁ (coreKnotI_ext hExt₁ checkFuel) hName₁₁ hCvTys1 hCtorsFresh12 hCtorsRes1 hMotRes
      -- Stage 3 prep: `ClosedExt fe₂₁ fe₂₂` via `ClosedExt.consBlockCtorsF`
      have hCtorsAsFresh12 : ∀ cs ∈ q₁.ctorsAs, ∀ c ∈ cs, fe₁₂.find? c.1.name = none := by
        intro cs hcs c hc
        have hnm := hClosed.ctorsNames cs hcs c hc
        obtain ⟨c₀, hc₀, hc₀n⟩ := List.mem_map.mp hnm
        rw [← hc₀n]; exact hCtorsFresh12 c₀ hc₀
      have hCtorsAsFresh2 : ∀ cs ∈ q₁.ctorsAs, ∀ c ∈ cs, fe₂.find? c.1.name = none :=
        fun cs hcs c hc => hFreshCtors₂ (.ctorInfo c.1 q₁.p.nP c.2) (mem_blockCtorInfosOf hcs hc)
      have hCtorsAsUnres : ∀ cs ∈ q₁.ctorsAs, ∀ c ∈ cs,
          reservedBasisNames.contains c.1.name = false :=
        fun cs hcs c hc => (hLctorsG _ (mem_blockCtorInfosOf hcs hc)).1
      have hFreshCtors11 : ∀ c ∈ L_ctors, q₁.env₁.find? c.name = none := by
        intro c hc
        obtain ⟨cs, hcs, x, hx, rfl⟩ := blockCtorInfosOf_mem hc
        show q₁.env₁.find? x.1.name = none
        cases hf : q₁.env₁.find? x.1.name with
        | none => rfl
        | some cj =>
          have h2 := hExt₁.ext _ _ hf
          rw [hCtorsAsFresh12 cs hcs x hx] at h2
          exact nomatch h2
      have hFreshCtors12L : ∀ c ∈ L_ctors, fe₁₂.find? c.name = none := by
        intro c hc
        obtain ⟨cs, hcs, x, hx, rfl⟩ := blockCtorInfosOf_mem hc
        exact hCtorsAsFresh12 cs hcs x hx
      have hStrLit2 : strLitSupportedF fe₂₂ = strLitSupportedF fe₂₁ := by
        show strLitSupportedF (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂) =
          strLitSupportedF (consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁)
        rw [consBlockCtorsF_eq_pushAll, consBlockCtorsF_eq_pushAll]
        refine strLit_pushAll_of_safe hExt₁ hb₁₁ hb₁₂ hFreshCtors11 hFreshCtors12L ?_
        rcases hStrLit with hTrue | ⟨_, hcDisj⟩
        · exact Or.inl (strLitSupportedF_mono hExt01 hTrue)
        · refine Or.inr fun c hc hmem => ?_
          have hcm : c.name ∈ p₀.allCtors.map (·.1.name) := by
            rw [← hLctorsNm]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
          obtain ⟨c₀, hc₀, hc₀n⟩ := List.mem_map.mp hcm
          have hall := List.all_eq_true.mp hcDisj c₀ hc₀
          rw [hc₀n] at hall
          simp at hall
          exact hall hmem
      have hProjEq1 : ∀ {k : Key md}, fe₂.find? k = none →
          fe₁₂.find? (projTableName k) = q₁.env₁.find? (projTableName k) ∧
          ∀ j, fe₁₂.find? (projFnName k j) = q₁.env₁.find? (projFnName k j) := by
        intro k hk
        obtain ⟨hpt, hpf⟩ := noOrphan_proj_eq hExt hNoOrphan₂ hk
        have hnotPT : ∀ a ∈ L_inds, a.name ≠ projTableName k :=
          fun a ha => isProjFnShape_false_ne_projTable (hLindsG a ha).2
        have hnotPF : ∀ j, ∀ a ∈ L_inds, a.name ≠ projFnName k j :=
          fun j a ha => isProjFnShape_false_ne_projFn (hLindsG a ha).2
        refine ⟨?_, fun j => ?_⟩
        · rw [hInds1, find?_pushAll_eq_of_not_in hb₂ hnotPT,
            find?_pushAll_eq_of_not_in hb₁ hnotPT]
          exact hpt
        · rw [hInds1, find?_pushAll_eq_of_not_in hb₂ (hnotPF j),
            find?_pushAll_eq_of_not_in hb₁ (hnotPF j)]
          exact hpf j
      obtain ⟨hExt₂, _, _⟩ := ClosedExt.consBlockCtorsF hExt₁ hb₁₁ hb₁₂ q₁.p.nP q₁.ctorsAs
        hCtorsAsFresh12 hCtorsAsUnres hClosed.ctorsAs hStrLit2
        (fun cs hcs c hc => (hProjEq1 (hCtorsAsFresh2 cs hcs c hc)).1)
        (fun cs hcs c hc => (hProjEq1 (hCtorsAsFresh2 cs hcs c hc)).2)
      -- Recursor freshness, projTable/projFn, and input resolution for `checkBlockTailC_ext`
      have hRecFresh2 : ∀ rc ∈ q₁.p.recs, fe₂.find? rc.cvR.name = none := by
        intro rc hrc
        have hmem : rc.cvR.name ∈ recInfos.map (·.name) := by
          rw [hRecNm]; exact List.mem_map.mpr ⟨rc, hrc, rfl⟩
        obtain ⟨c, hc, hcn⟩ := List.mem_map.mp hmem
        rw [← hcn]; exact hFreshRecs₂ c hc
      have hRecsFresh22 : ∀ rc ∈ q₁.p.recs, fe₂₂.find? rc.cvR.name = none := by
        intro rc hrc
        have hmem : rc.cvR.name ∈ recInfos.map (·.name) := by
          rw [hRecNm]; exact List.mem_map.mpr ⟨rc, hrc, rfl⟩
        obtain ⟨c, hc, hcn⟩ := List.mem_map.mp hmem
        show (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂).find? rc.cvR.name = none
        rw [consBlockCtorsF_eq_pushAll, ← pushAll_append, ← hcn]
        rw [find?_pushAll_eq_of_not_in hb₂ (fun a ha => hDisj12_3 a ha c hc)]
        exact hFreshRecs₂ c hc
      have hProjEq2 : ∀ {k : Key md}, fe₂.find? k = none →
          fe₂₂.find? (projTableName k) = fe₂₁.find? (projTableName k) ∧
          ∀ j, fe₂₂.find? (projFnName k j) = fe₂₁.find? (projFnName k j) := by
        intro k hk
        obtain ⟨hpt, hpf⟩ := noOrphan_proj_eq hExt hNoOrphan₂ hk
        have hL12NonProj : ∀ a ∈ L_inds ++ L_ctors, a.name.isProjFnShape = false := by
          intro a ha
          rcases List.mem_append.mp ha with h1 | h2
          · exact (hLindsG a h1).2
          · exact (hLctorsG a h2).2
        have hnotPT : ∀ a ∈ L_inds ++ L_ctors, a.name ≠ projTableName k :=
          fun a ha => isProjFnShape_false_ne_projTable (hL12NonProj a ha)
        have hnotPF : ∀ j, ∀ a ∈ L_inds ++ L_ctors, a.name ≠ projFnName k j :=
          fun j a ha => isProjFnShape_false_ne_projFn (hL12NonProj a ha)
        have hfe21All : fe₂₁ = FEnv.pushAll (L_inds ++ L_ctors) fe₁ := by
          show consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁ = _
          rw [consBlockCtorsF_eq_pushAll, hInds1, ← pushAll_append]
        have hfe22All : fe₂₂ = FEnv.pushAll (L_inds ++ L_ctors) fe₂ := by
          show consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂ = _
          rw [consBlockCtorsF_eq_pushAll, ← pushAll_append]
        refine ⟨?_, fun j => ?_⟩
        · rw [hfe22All, hfe21All, find?_pushAll_eq_of_not_in hb₂ hnotPT,
            find?_pushAll_eq_of_not_in hb₁ hnotPT]
          exact hpt
        · rw [hfe22All, hfe21All, find?_pushAll_eq_of_not_in hb₂ (hnotPF j),
            find?_pushAll_eq_of_not_in hb₁ (hnotPF j)]
          exact hpf j
      have hExt12 : ∀ k ci, q₁.env₁.find? k = some ci → fe₂₁.find? k = some ci := by
        show ∀ k ci, q₁.env₁.find? k = some ci → (consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁).find? k = some ci
        rw [consBlockCtorsF_eq_pushAll]
        exact FEnv.find?_pushAll_extends hb₁₁ hFreshCtors11
      have hHas2 : ∀ k, (((fe₁.find? k).isSome || p₀.memberNames.contains k) ||
          (p₀.allCtors.map (·.1.name)).contains k) = true →
          (fe₂₁.find? k).isSome = true := by
        intro k hk
        simp only [Bool.or_eq_true] at hk
        rcases hk with h1 | h2
        · have his1 := hHas1 k (by simp only [Bool.or_eq_true]; exact h1)
          cases hf : q₁.env₁.find? k with
          | none => rw [hf] at his1; exact nomatch his1
          | some ci => rw [hExt12 k ci hf]; rfl
        · show ((consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁).find? k).isSome = true
          rw [consBlockCtorsF_eq_pushAll]
          exact find?_pushAll_mem_isSome' hb₁₁ (by rw [hLctorsNm]; simpa using h2)
      have hRecsTyRes : ∀ rc ∈ q₁.p.recs, constsResolveFP fe₂₁ rc.cvR.type = true := by
        intro rc hrc
        rw [hRecsEq] at hrc
        have hrcOk := hRecsAll rc hrc
        simp only [Bool.and_eq_true] at hrcOk
        exact constsResolveFP_of_resolveBy hHas2 hrcOk.1
      have hRecsRuleRes : ∀ rc ∈ q₁.p.recs, ∀ rl ∈ rc.rules,
          ∀ feR : FEnv md,
            (∀ k ci, fe₂₁.find? k = some ci → feR.find? k = some ci) →
            (∀ rc' ∈ q₁.p.recs, (feR.find? rc'.cvR.name).isSome = true) →
            constsResolveFP feR rl.rhs = true := by
        intro rc hrc rl hrl feR hExt2R hRecsInR
        rw [hRecsEq] at hrc
        have hrcOk := hRecsAll rc hrc
        simp only [Bool.and_eq_true] at hrcOk
        have hrlOk := List.all_eq_true.mp hrcOk.2 rl hrl
        refine constsResolveFP_of_resolveBy (fun k hk => ?_) hrlOk
        simp only [Bool.or_eq_true] at hk
        rcases hk with h2 | hR
        · have his2 := hHas2 k (by simp only [Bool.or_eq_true]; exact h2)
          cases hf : fe₂₁.find? k with
          | none => rw [hf] at his2; exact nomatch his2
          | some ci => rw [hExt2R k ci hf]; rfl
        · have hmem : k ∈ p₀.recs.map (·.cvR.name) := List.contains_iff_mem.mp hR
          obtain ⟨rc', hrc', rfl⟩ := List.mem_map.mp hmem
          rw [← hRecsEq] at hrc'
          exact hRecsInR rc' hrc'
      -- Assemble all 17 fields of `hPass`
      exact ⟨L_inds, fe₁₂, hInds1, rfl, hFreshInds₂, hpass₂, hExt₁, hs₁, hExt₂,
        hClosed.members, hClosed.cvTas, hCtorsAsFresh12,
        fun M hM => let ⟨h1, h2, h3, _, h5⟩ := hClosed.cls M hM; ⟨h1, h2, h3, h5⟩,
        hClosed.tbl,
        hRecsFresh22,
        fun rc hrc => (hProjEq2 (hRecFresh2 rc hrc)).1,
        fun rc hrc => (hProjEq2 (hRecFresh2 rc hrc)).2,
        hRecsTyRes, hRecsRuleRes⟩) hrun
  obtain ⟨L_all, hfe₁'Eq, hrun₂, hNewEq, hs', _, hb'₁, hb'₂⟩ := hMain
  have hLallEq : L_all = (newConstsC fe₁ fe₁').reverse := by
    rw [hfe₁'Eq, newConstsC_pushAll, List.reverse_reverse]
  subst hLallEq
  exact ⟨hrun₂, hfe₁'Eq, hNewEq, hs', hb'₁, hb'₂⟩

/-- **Commit-time Phase-A inductive-block transport (`annotDeclStep_ind_of_ext`)**:
transfers a worker-verified `checkBlockS` run on snapshot `fe₁` directly to
`annotDeclStep mode ev (pos, fe₂, pend) (.indDecl block nP) s` on any closed
extension `fe₂` (for non-basis recognised blocks). -/
theorem annotDeclStep_ind_of_ext {mode : CheckMode} {ev : Evidences md}
    {pos : Nat} {pend : Array (PendingCheck md)}
    {fe₁ fe₂ fe₁' : FEnv md} {block : List (ConstantInfo md)} {nP : Nat}
    {p₀ : BlockParts md} {s s' : CState md}
    (hExt : ClosedExt fe₁ fe₂)
    (hb₁ : IdxBounded fe₁) (hb₂ : IdxBounded fe₂)
    (hName₁ : ∀ k ci, fe₁.find? k = some ci → ci.name = k)
    (hNoOrphan₂ : NoOrphanProjAux fe₂)
    (hAnchor : (Declaration.indDecl block nP).anchorMismatch? = none)
    (hShape : indShapeOk fe₁.find? block = true)
    (hBasis : basisPinHit block = none)
    (hParams : indParamsOk nP block = true)
    (hParts : blockParts? nP block = some p₀)
    (hInputs : blockInputsClosed fe₁ p₀ = true)
    (hStrLit : blockStrLitSafe fe₁ p₀ = true)
    (hFresh₂ : ∀ c ∈ newConstsC fe₁ fe₁', fe₂.find? c.name = none)
    (hCtorFresh₂ : ∀ c ∈ indCtorNames block, fe₂.find? c = none)
    (hrun : checkBlockS mode fe₁ block p₀ s.reset = .ok (fe₁', s')) :
    annotDeclStep mode ev (pos, fe₂, pend) (.indDecl block nP) s =
      .ok ((pos + 1, FEnv.pushAll (newConstsC fe₁ fe₁').reverse fe₂, pend), s') := by
  have hBlock₂ := (checkBlockS_ext_closed hExt hb₁ hb₂ hName₁ hNoOrphan₂
    hInputs hStrLit hFresh₂ hrun).1
  have hShape₂ := (checkIndShape_ext hExt hShape hCtorFresh₂ (s := s.reset)).2
  have hStep : checkDeclStepC mode ev fe₂ (.indDecl block nP) s =
      .ok (FEnv.pushAll (newConstsC fe₁ fe₁').reverse fe₂, s') := by
    unfold checkDeclStepC
    have hReset : (resetC : CheckCM md Unit) s = .ok ((), s.reset) := rfl
    simp only [bind, StateT.bind, Except.bind, hReset]
    unfold checkDeclC
    simp only [bind, StateT.bind, Except.bind, hShape₂, hBasis, hParams, hParts, ↓reduceIte]
    exact hBlock₂
  unfold annotDeclStep annotStepC
  rw [hAnchor]
  dsimp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  rw [hStep]

end Capstones

end Ix.Kernel.Cached
