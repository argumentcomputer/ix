module

public import IxCK.Kernel.Inductives.BlockRec
public import IxCK.Kernel.Inductives.ClassRead
public import IxCK.Kernel.Inductives.CheckF0
public import IxCK.Kernel.Inductives.Scope
public import IxCK.Kernel.Inductives.NativeInstallF

@[expose] public section

/-!
# Recursor major resolution, K.53′ agreement, and nested rule firing (`RecCheck`)

Ported from `con-leche` `7efab4142:ConLeche/Kernel/Inductives/RecCheck.lean`
for IxCK's `Mode`-indexed `Key md`, `LevelParam`, `FEnv md`, and `StructWalkers md`:
* Zero new `@[csimp]` attributes (`targetAbsMemo` with proved `targetAbsMemo_eq`).
* Gate G1: `tgtStoredRules` forces `k := false` on auxiliary recursors (`M.member = none`)
  even when the container inductive is a K-target like `Eq`.
* Mode-polymorphic (`Key md`, zero `.str` name assumptions; Gate G7 handles exact
  recursor-count & motive-order validation).
-/

set_option linter.unusedSimpArgs false

namespace Ix.Kernel

/-- Shadow operations passed into `genRecCheck` so pure (`Env`) and cached
(`FEnv`) callers share the exact same recursor generator and checker. -/
structure ShadowOps (md : Mode) (m : Type → Type) where
  opsAt : FEnv md → (CheckerOps md) m
  opsRuleR : FEnv md → (CheckerOps md) m
  flush : m Unit
  walkers : StructWalkers md

def ShadowOps.ofOps {m : Type → Type} [Pure m] (ops : (CheckerOps md) m) : ShadowOps md m :=
  ⟨fun _ => ops, fun _ => ops, Pure.pure (), .plain⟩

/-! ## Member abstraction `targetAbs` (with memoized DAG helper, zero `@[csimp]`) -/

def targetAbs (names : List (Key md)) (lvls : List Level) (holes : List (Expr md)) :
    Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty
  | .sort u => .sort u
  | .lit l => .lit l
  | e@(.const n us) =>
    if us == lvls then
      match names.findIdx? (· == n) with
      | some t => holes.getD t e
      | none => e
    else e
  | .app a b => .app (targetAbs names lvls holes a) (targetAbs names lvls holes b)
  | .lam ty body bm => .lam (targetAbs names lvls holes ty) (targetAbs names lvls holes body) bm
  | .forallE ty body bm =>
    .forallE (targetAbs names lvls holes ty) (targetAbs names lvls holes body) bm
  | .letE ty v body lm =>
    .letE (targetAbs names lvls holes ty) (targetAbs names lvls holes v)
      (targetAbs names lvls holes body) lm
  | .proj s i sub => .proj s i (targetAbs names lvls holes sub)

def targetAbsGo (names : List (Key md)) (lvls : List Level) (holes : List (Expr md))
    (memo : Std.HashMap (Expr md) (Expr md)) : Expr md → Expr md × Std.HashMap (Expr md) (Expr md)
  | e@(.bvar _) | e@(.sort _) | e@(.lit _) | e@(.fvar _ _) => (e, memo)
  | e@(.const n us) =>
    if us == lvls then
      match names.findIdx? (· == n) with
      | some t => (holes.getD t e, memo)
      | none => (e, memo)
    else (e, memo)
  | e =>
    match memo[e]? with
    | some r => (r, memo)
    | none =>
      let (r, memo) : Expr md × Std.HashMap (Expr md) (Expr md) :=
        match e with
        | .app a b =>
          let (a', memo) := targetAbsGo names lvls holes memo a
          let (b', memo) := targetAbsGo names lvls holes memo b
          (.app a' b', memo)
        | .lam ty body bm =>
          let (t, memo) := targetAbsGo names lvls holes memo ty
          let (b, memo) := targetAbsGo names lvls holes memo body
          (.lam t b bm, memo)
        | .forallE ty body bm =>
          let (t, memo) := targetAbsGo names lvls holes memo ty
          let (b, memo) := targetAbsGo names lvls holes memo body
          (.forallE t b bm, memo)
        | .letE ty v body lm =>
          let (t, memo) := targetAbsGo names lvls holes memo ty
          let (v', memo) := targetAbsGo names lvls holes memo v
          let (b, memo) := targetAbsGo names lvls holes memo body
          (.letE t v' b lm, memo)
        | .proj s i sub =>
          let (u, memo) := targetAbsGo names lvls holes memo sub
          (.proj s i u, memo)
        | e => (e, memo)
      (r, memo.insert e r)

def TargetAbsMemoInv (names : List (Key md)) (lvls : List Level) (holes : List (Expr md))
    (memo : Std.HashMap (Expr md) (Expr md)) : Prop :=
  ∀ k v, memo[k]? = some v → v = targetAbs names lvls holes k

theorem TargetAbsMemoInv.insert {names : List (Key md)} {lvls : List Level} {holes : List (Expr md)}
    {memo : Std.HashMap (Expr md) (Expr md)}
    (hm : TargetAbsMemoInv names lvls holes memo) {e r : Expr md}
    (heq : r = targetAbs names lvls holes e) :
    TargetAbsMemoInv names lvls holes (memo.insert e r) := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq; cases hk; rw [← eq_of_beq hbeq]; exact heq
  · exact hm k v hk

theorem targetAbsGo_spec {names : List (Key md)} {lvls : List Level} {holes : List (Expr md)} :
    ∀ (e : Expr md) {memo : Std.HashMap (Expr md) (Expr md)},
      TargetAbsMemoInv names lvls holes memo →
      (targetAbsGo names lvls holes memo e).1 = targetAbs names lvls holes e ∧
        TargetAbsMemoInv names lvls holes (targetAbsGo names lvls holes memo e).2 := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ | fvar _ _ => intro memo hm; exact ⟨rfl, hm⟩
  | const n us =>
    intro memo hm; simp only [targetAbsGo, targetAbs]
    split
    · split <;> exact ⟨rfl, hm⟩
    · exact ⟨rfl, hm⟩
  | app a b iha ihb =>
    intro memo hm; rw [targetAbsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iha hm; obtain ⟨h3, h4⟩ := ihb h2
      exact ⟨by simp [targetAbs, h1, h3], h4.insert (by simp [targetAbs, h1, h3])⟩
  | lam ty body _ iht ihb =>
    intro memo hm; rw [targetAbsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihb h2
      exact ⟨by simp [targetAbs, h1, h3], h4.insert (by simp [targetAbs, h1, h3])⟩
  | forallE ty body _ iht ihb =>
    intro memo hm; rw [targetAbsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihb h2
      exact ⟨by simp [targetAbs, h1, h3], h4.insert (by simp [targetAbs, h1, h3])⟩
  | letE ty v body _ iht ihv ihb =>
    intro memo hm; rw [targetAbsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihv h2; obtain ⟨h5, h6⟩ := ihb h4
      exact ⟨by simp [targetAbs, h1, h3, h5], h6.insert (by simp [targetAbs, h1, h3, h5])⟩
  | proj s i sub ih =>
    intro memo hm; rw [targetAbsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := ih hm
      exact ⟨by simp [targetAbs, h1], h2.insert (by simp [targetAbs, h1])⟩

def targetAbsMemo (names : List (Key md)) (lvls : List Level) (holes : List (Expr md))
    (e : Expr md) : Expr md :=
  (targetAbsGo names lvls holes {} e).1

theorem targetAbsMemo_eq (names : List (Key md)) (lvls : List Level) (holes : List (Expr md))
    (e : Expr md) : targetAbsMemo names lvls holes e = targetAbs names lvls holes e :=
  (targetAbsGo_spec e (fun _ _ h => by simp at h)).1

/-- Holes of a rule frame of width `base`: member `t` is `.fvar (base + t)` at its former type. -/
def targetHoles (formerTys : List (Expr md)) (base : Nat) : List (Expr md) :=
  (List.range formerTys.length).map fun t => .fvar (base + t) (formerTys.getD t default)

/-- Replace parameter fvars `0..|params|-1` with canonical `params`. -/
def targetCanonParams (params : List (Expr md)) (e : Expr md) : Expr md :=
  e.replaceFVarsMemo fun i => if i < params.length then params[i]? else none

/-! ## TargetMajor and outside container resolution -/

/-- A resolved recursor class (either a block member `some t` or an outside
container inductive `none`). -/
structure TargetMajor (md : Mode) where
  ind : Key md
  lvls : List Level
  ds : List (Expr md)
  nPc : Nat
  nIdx : Nat
  ctors : List (ConstantVal md × Nat)
  member : Option Nat
  pfvs : List (Expr md)
  nfs : List (NestCtorNf md) := []
  deriving Inhabited

/-- Constructors and parameter count of stored inductive `I` via `IndCaps`. -/
def targetCtorsOf (fe : FEnv md) (I : Key md) : Option (Nat × List (ConstantVal md × Nat)) :=
  match fe.find? I with
  | some (.indInfo _ caps) =>
    match caps.ctors.mapM fun n => (fe.find? n).bind (nestCtorEntry I) with
    | none => none
    | some cs =>
      match cs with
      | [] => some (caps.nparams, [])
      | (_, nPc, _) :: _ => some (nPc, cs.map fun c => (c.1, c.2.2))
  | _ => none

section Checks

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

/-- Check level-list equivalence (`Level.isEquiv` pairwise via `liftFueled`). -/
def targetLevelsEquiv : List Level → List Level → m Bool
  | [], [] => pure true
  | u :: us, v :: vs => do
    if ← liftFueled "level comparison" (Level.isEquiv u v) then
      targetLevelsEquiv us vs
    else pure false
  | _, _ => pure false

/-- Compare two parameter lists componentwise by `isDefEq` at `dep` with members abstracted. -/
def targetParamsDefEq (ops : (CheckerOps md) m) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (dep : Nat) : List (Expr md) → List (Expr md) → m Bool
  | [], [] => pure true
  | x :: xs, y :: ys => do
    let holes := targetHoles formerTys dep
    let ax := targetAbsMemo p.memberNames (p.lps.map .param) holes x
    let ay := targetAbsMemo p.memberNames (p.lps.map .param) holes y
    if ← ops.isDefEq env (dep + p.k) ax ay then
      targetParamsDefEq ops env p formerTys dep xs ys
    else pure false
  | _, _ => pure false

/-- Class-parameter match: levels equivalent and parameters defeq with members abstracted. -/
def targetClassMatch (ops : (CheckerOps md) m) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (pfvs : List (Expr md)) (lvls₁ : List Level)
    (ds₁ : List (Expr md)) (lvls₂ : List Level) (ds₂ : List (Expr md)) : m Bool := do
  if ← targetLevelsEquiv lvls₁ lvls₂ then
    targetParamsDefEq ops env p formerTys pfvs.length ds₁ (ds₂.map (targetCanonParams pfvs))
  else pure false

/-- All table entries matching class `(lvls, ds)` for its constructors `ctors`. -/
def targetMajorNfs (ops : (CheckerOps md) m) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (pfvs : List (Expr md)) (lvls : List Level)
    (ds : List (Expr md)) (ctors : List (ConstantVal md × Nat)) :
    List (NestCtorNf md) → m (List (NestCtorNf md))
  | [] => pure []
  | e :: es => do
    let hit ← if ctors.any (·.1.name == e.ctor) then
        targetClassMatch ops env p formerTys pfvs lvls ds e.lvls e.ds
      else pure false
    let rest ← targetMajorNfs ops env p formerTys pfvs lvls ds ctors es
    pure (if hit then e :: rest else rest)

/-- Check outside container former instantiation: level arity, syntactic params, sort. -/
def targetOutsideInst (fe : FEnv md) (I : Key md) (us : List Level) (ds : List (Expr md)) :
    m (Nat × Level) := do
  let cvI ← unwrapOr (match fe.find? I with
      | some (.indInfo cv _) => some cv
      | _ => none)
    (.invalid "target rec: major inductive vanished")
  unless us.length = cvI.levelParams.length do
    throw (.invalid "target rec: incorrect number of universe levels on outside major")
  unless (cvI.type.stripPis ds.length).isSome do
    throw (.invalid "target rec: outside major does not bind its parameters")
  let ty ← unwrapOr (instPisWith ds (cvI.type.instantiateLevelParams cvI.levelParams us))
    (.invalid "target rec: outside major parameter instantiation failed")
  let s ← unwrapOr (match ty.piBinders.2 with | .sort s => some s | _ => none)
    (.invalid "target rec: outside major does not end in a sort")
  pure (ty.piBinders.1.length, s)

/-- Resolve one class major (`mty`) as either a block member (`some t`) or an
outside stored container inductive (`none`). -/
def targetMajorOf (fe : FEnv md) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs fvs : List (Expr md))
    (mty : Expr md) : m (TargetMajor md) := do
  let args := mty.getAppArgs
  match mty.getAppFn with
  | .const I us =>
    match p.memberNames.findIdx? (· == I) with
    | some t => do
      let ms ← unwrapOr p.members[t]? (.internal "target rec: member")
      let ctorsA ← unwrapOr ctorsAs[t]? (.internal "target rec: member constructors")
      unless us == p.lps.map .param && args.take p.nP == fvs.take p.nP do
        throw (.invalid "target rec: the recursor's major premise is not the member at its \
          parameters and its index binders")
      pure { ind := I, lvls := us, ds := fvs.take p.nP, nPc := p.nP, nIdx := ms.nIdx,
             ctors := ctorsA, member := some t, pfvs := pfvs }
    | none => do
      if I == quotName then
        throw (.invalid "target rec: the recursor's major is Quot, which is no inductive")
      let some (nPc, ctors) := targetCtorsOf fe I
        | throw (.invalid "target rec: the recursor's major is not a stored inductive")
      let ds := args.take nPc
      unless ds.length == nPc && ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) do
        throw (.invalid "target rec: the major's parameters mention more than the \
          recursor's parameters")
      unless ds.any (fun x => x.nestOccMemo p.memberNames 0 0) do
        throw (.invalid "target rec: the recursor's major is an outside inductive at an \
          instantiation that is no auxiliary type of the block")
      let (nIdx, sI) ← targetOutsideInst fe I us ds
      unless ← liftFueled "level comparison" (Level.isEquiv sI p.resSort) do
        throw (.invalid "target rec: the recursor's major lives in another universe than \
          the block")
      pure { ind := I, lvls := us, ds := ds, nPc := nPc, nIdx := nIdx, ctors := ctors,
             member := none, pfvs := pfvs }
  | _ => throw (.invalid "target rec: the recursor's major premise is not an inductive's \
      application")

def targetPinTys (ops : (CheckerOps md) m) (env : Env md) (d : Nat) : List (Expr md) → m Unit
  | [] => pure ()
  | x :: xs => do
    let _ ← ops.inferType env d x
    targetPinTys ops env d xs

/-- Type-check an outside major's parameters and full instantiation at depth `rP`. -/
def targetMajorPins (ops : (CheckerOps md) m) (env : Env md) (rP : Nat)
    (M : TargetMajor md) : m Unit :=
  if M.member.isNone then do
    targetPinTys ops env rP M.ds
    let _ ← ops.inferType env rP (Expr.mkAppN (.const M.ind M.lvls) M.ds)
    pure ()
  else pure ()

/-- Recursor record pins (level parameters, unreserved names, pairwise distinct
recursor names, constructor grouping matching block order).
Mode-polymorphic: exact recursor count & motive-order validation runs via
Gate G3 & Gate G7 in `checkBlockClasses` / `genRecCheck`. -/
def targetRecPins (p : BlockShape md) (block : List (ConstantInfo md)) : m Unit := do
  unless blockRecLpsOk p do
    throw (.invalid "target rec: the recursor's level parameters are not the generated ones")
  unless blockRecNamesUnreserved p do
    throw (.invalid "target rec: a recursor is named for a pinned basis constant, a literal \
      guard's slot or a certified Nat operation")
  unless (p.recs.map (·.cvR.name)).Nodup do
    throw (.invalid "target rec: two recursors of the block share a name")
  match blockSplit block with
  | some (cvTs, cs, rs) =>
    unless cvTs.length == p.k && rs.length == p.recs.length &&
        p.allCtors.map (·.1.name) == cs.map (·.1.name) do
      throw (.invalid "target rec: the recursor record is not the generated recursor \
        (constructor grouping)")
  | none => throw (.invalid "target rec: the block does not split")

/-- A constructor's type at its major's levels. -/
def targetCtorAt (M : TargetMajor md) (c : ConstantVal md) : Expr md :=
  match M.member with
  | some _ => c.type
  | none => c.type.instantiateLevelParams c.levelParams M.lvls

/-- K.53′ node agreement check on one recorded field `f`. -/
def targetK53 (ops : (CheckerOps md) m) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (Mc : TargetMajor md)
    (tele : List (Expr md × BinderMeta)) (majDom f : Expr md) : m Bool :=
  match f.stripPis tele.length with
  | none => pure false
  | some (teleW, leafW) =>
    if teleW.map (fun b => (b.1.eraseFvarTypes, b.2)) !=
        tele.map (fun b => (b.1.eraseFvarTypes, b.2)) then pure false
    else
      match leafW.getAppFn, majDom.getAppFn with
      | .const I' us', .const I _ =>
        if I' == I && leafW.getAppArgs.length == majDom.getAppArgs.length &&
            (leafW.getAppArgs.drop Mc.nPc).map Expr.eraseFvarTypes
              == (majDom.getAppArgs.drop Mc.nPc).map Expr.eraseFvarTypes &&
            (Expr.mkAppN (.const I' us') (leafW.getAppArgs.take Mc.nPc)).nestOccMemo
              p.memberNames 0 0 then
          targetClassMatch ops env p formerTys Mc.pfvs Mc.lvls Mc.ds us'
            (leafW.getAppArgs.take Mc.nPc)
        else pure false
      | _, _ => pure false

end Checks

/-- Domains of the first `|xs|` `∀` binders instantiated at earlier `xs`. -/
def targetPiDomsWith : List (Expr md) → Expr md → Option (List (Expr md))
  | [], _ => some []
  | x :: xs, .forallE d b _ => (d :: ·) <$> targetPiDomsWith xs (b.instantiate1 x)
  | _ :: _, _ => none

/-! ## Nested rule firing synthesis and stored recursor helpers -/

/-- Extract `(lvls, pins)` syntactically from an auxiliary recursor's major domain,
matching `EnvWF`'s `.nested` well-formedness clause verbatim. -/
def nestedRuleSyn (resolves : Expr md → Bool) (lps : List LevelParam) (tyA : Expr md)
    (mI rP cnP : Nat) : Option (List Level × List (Expr md)) :=
  if rP ≤ mI then
    match tyA.stripPis mI with
    | some (_, .forallE dom _ _) =>
      match dom.getAppFn with
      | .const _D lvls =>
        let args := dom.getAppArgs
        let k := mI - rP
        let pins := (args.take cnP).map (Expr.lowerBVars k 0)
        if args.length = cnP + k ∧
            args.take cnP == pins.map (Expr.liftLooseBVars k 0) ∧
            args.drop cnP ==
              (List.range k).map (fun i => Expr.bvar (k - 1 - i)) ∧
            pins.all (fun p => !p.hasFvar && p.looseBVarsBounded rP &&
              resolves p && p.allLevelParamsDefined lps) ∧
            lvls.all (fun l => l.allParamsDefined lps) then
          some (lvls, pins)
        else none
      | _ => none
    | _ => none
  else none

/-- Firing mode of a rule at an outside major. -/
def auxRuleFireR (resolves : Expr md → Bool) (cv : ConstantVal md) (mI rP nPc : Nat) :
    RecRuleFire md :=
  match nestedRuleSyn resolves cv.levelParams cv.type mI rP nPc with
  | some (lvls, pins) => .nested lvls pins
  | none => .inert

/-- Stored rules of one checked recursor at its major.
**Gate G1**: forces `k := false` on auxiliary recursors (`M.member = none`),
matching Lean `v4.34.1` even when the container is a K-target like `Eq`. -/
def tgtStoredRules (find? : Key md → Option (ConstantInfo md)) (resolves : Expr md → Bool)
    (cv : ConstantVal md) (mI rP : Nat) (M : TargetMajor md) (rhss : List (Expr md)) :
    List (RecRule md) :=
  let rules := sumRules find? cv.name M.nPc mI rP cv.type M.ctors rhss
  match M.member with
  | none => rules.map fun rl => { rl with fire := auxRuleFireR resolves cv mI rP M.nPc, k := false }
  | some _ => rules

/-- Whether any field kind is nested or any recursor eliminates an outside container. -/
def blockNestedBit (p : BlockShape md) (kinds : List (List (List NestFieldKind))) : Bool :=
  !nestKindsFlat kinds || p.recs.any (fun rc => !(rc.tgt < p.k))

/-- Cons bare (rule-less) recursors onto an `Env` (for `#645` bare-rec rule checking). -/
def consBlockRecsBare (p : BlockShape md) : Nat → List (ConstantVal md × Nat) → Env md → Env md
  | _, [], env => env
  | m, (cvRa, _nIdx) :: rest, env =>
    consBlockRecsBare p (m + 1) rest
      ⟨.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) [] :: env.consts⟩

/-- Cons bare (rule-less) recursors onto an `FEnv`. -/
def consBlockRecsBareF (p : BlockShape md) : Nat → List (ConstantVal md × Nat) → FEnv md → FEnv md
  | _, [], fe => fe
  | m, (cvRa, _nIdx) :: rest, fe =>
    consBlockRecsBareF p (m + 1) rest
      (fe.push (.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) []))

/-- Cons checked recursors with their stored rules onto an `Env`. -/
def consBlockRecsT (find? : Key md → Option (ConstantInfo md)) (resolves : Expr md → Bool)
    (p : BlockShape md) :
    Nat → List (ConstantVal md × TargetMajor md × List (Expr md)) → Env md → Env md
  | _, [], env => env
  | m, (cv, M, rhss) :: rest, env =>
    consBlockRecsT find? resolves p (m + 1) rest
      ⟨.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
        (tgtStoredRules find? resolves cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss) :: env.consts⟩

/-- Cons checked recursors with their stored rules onto an `FEnv`. -/
def consBlockRecsTF (find? : Key md → Option (ConstantInfo md)) (resolves : Expr md → Bool)
    (p : BlockShape md) :
    Nat → List (ConstantVal md × TargetMajor md × List (Expr md)) → FEnv md → FEnv md
  | _, [], fe => fe
  | m, (cv, M, rhss) :: rest, fe =>
    consBlockRecsTF find? resolves p (m + 1) rest
      (fe.push (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
        (tgtStoredRules find? resolves cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss)))

end Ix.Kernel
