module

public import IxCK.Kernel.Checker
public import IxCK.Kernel.Checker.EvidencePure

@[expose] public section

/-!
# `Msg`-erased (`Except Unit`) pure kernel wrapper

Instantiates the monad-polymorphic pure kernel at `SilentM := Except Unit` so
that `IxCC` strips `CheckError` / `Msg` / `String` payloads, replaces
`Roles.evidenceLocal` (`Std.HashSet` + `Expr.hashW`) with the pure `KeyTrie`
walk `evidenceLocalTrie`, uses O(k) `Expr.getAppArgsFast`, and optionally skips
`annotPwPi` / `annotPwLam` when `preAnnotated = true` (validated by `inferBody`).

Soundness and equivalence theorems live in `IxCK/Kernel/Verify/Silent.lean` and
`IxCK/Kernel/Verify/Cached/SilentRef.lean`.
-/

namespace Ix.Kernel

/-- Error-erased monad (`error () | ok val`), phantom-indexed by `md` so
`MonadExcept (CheckError md) (SilentM md)` determines its `outParam` cleanly
with zero `CheckError`/`Msg`/`String` payloads and zero `Except` collisions. -/
inductive SilentM (_md : Mode) (α : Type) : Type where
  | error (u : Unit) : SilentM _md α
  | ok (val : α) : SilentM _md α
  deriving DecidableEq, Repr

namespace SilentM

@[inline] def pure {md : Mode} {α : Type} (a : α) : SilentM md α := .ok a

@[inline] def bind {md : Mode} {α β : Type} :
    SilentM md α → (α → SilentM md β) → SilentM md β
  | .error u, _ => .error u
  | .ok a, f => f a

@[inline] def toExcept {md : Mode} {α : Type} : SilentM md α → Except Unit α
  | .error u => .error u
  | .ok a => .ok a

end SilentM

@[reducible] instance instMonadSilent {md : Mode} : Monad (SilentM md) where
  pure := SilentM.pure
  bind := SilentM.bind

instance instLawfulMonadSilent {md : Mode} : LawfulMonad (SilentM md) :=
  LawfulMonad.mk'
    (id_map := fun x => by cases x <;> rfl)
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := fun x _ _ => by cases x <;> rfl)

/-- Drop the error payload of `CheckM md` into `SilentM md`. -/
@[inline] def toSilent {md : Mode} {α : Type} : CheckM md α → SilentM md α
  | .ok a => .ok a
  | .error _ => .error ()

/-- `MonadExcept (CheckError md) (SilentM md)` discarding all diagnostic payloads. -/
@[reducible] instance instMonadExceptSilent {md : Mode} :
    MonadExcept (CheckError md) (SilentM md) where
  throw _ := .error ()
  tryCatch x h :=
    match x with
    | .ok a => .ok a
    | .error () => h (.internal [])

@[simp] theorem SilentM.pure_eq {md : Mode} {α : Type} (a : α) :
    (Pure.pure a : SilentM md α) = .ok a := rfl

@[simp] theorem SilentM.pure_def {md : Mode} {α : Type} (a : α) :
    SilentM.pure (md := md) a = .ok a := rfl

@[simp] theorem SilentM.map_ok {md : Mode} {α β : Type} (f : α → β) (a : α) :
    (f <$> (.ok a : SilentM md α)) = .ok (f a) := rfl

@[simp] theorem SilentM.map_error {md : Mode} {α β : Type} (f : α → β) (u : Unit) :
    (f <$> (.error u : SilentM md α)) = .error u := rfl

@[simp] theorem SilentM.seqRight_ok {md : Mode} {α β : Type} (a : α) (y : SilentM md β) :
    ((.ok a : SilentM md α) *> y) = y := rfl

@[simp] theorem SilentM.seqRight_error {md : Mode} {α β : Type} (u : Unit) (y : SilentM md β) :
    ((.error u : SilentM md α) *> y) = .error u := rfl

@[simp] theorem SilentM.bind_eq {md : Mode} {α β : Type} (x : SilentM md α)
    (f : α → SilentM md β) :
    (x >>= f) = SilentM.bind x f := rfl

@[simp] theorem SilentM.bind_ok {md : Mode} {α β : Type} (a : α) (f : α → SilentM md β) :
    SilentM.bind (.ok a : SilentM md α) f = f a := rfl

@[simp] theorem SilentM.bind_error {md : Mode} {α β : Type} (u : Unit) (f : α → SilentM md β) :
    SilentM.bind (.error u : SilentM md α) f = .error u := rfl

@[simp] theorem SilentM.ok_bind {md : Mode} {α β : Type} (a : α) (f : α → SilentM md β) :
    ((.ok a : SilentM md α) >>= f) = f a := rfl

@[simp] theorem SilentM.error_bind {md : Mode} {α β : Type} (u : Unit) (f : α → SilentM md β) :
    ((.error u : SilentM md α) >>= f) = .error u := rfl

@[simp] theorem SilentM.throw_eq {md : Mode} {α : Type} (e : CheckError md) :
    (throw e : SilentM md α) = .error () := rfl

/-! ## Silent core knot with optional `preAnnotated` binder skip -/

/-- Silent `annotateBody` parameterized by `preAnnotated : Bool`:
* when `preAnnotated = false`, behaves identically to `annotateBody` (computing
  missing binder `pw` data via `annotPwPi`/`annotPwLam`);
* when `preAnnotated = true`, trusts caller-supplied binder `pw` data (including
  `.never`) and skips `annotPwPi`/`annotPwLam` on 100% of `.forallE`/`.lam` binders
  while still checking/reducing `letE`, checking/normalizing `proj`, checking
  literal support and `fvar` scoping (and `inferBody` still validates every `pw`).
Also uses O(k) `Expr.getAppArgsFast` in the `.proj` arm. -/
def annotateBodySilent (preAnnotated : Bool) (r : (CoreFns md) (SilentM md)) (env : Env md) :
    Nat → Expr md → SilentM md (Expr md) :=
  fun depth e =>
    match e with
    | .bvar i => pure (.bvar i)
    | .fvar idx ty =>
      if idx < depth then pure (.fvar idx ty)
      else .error ()
    | .sort u => pure (.sort u)
    | .const n us => pure (.const n us)
    | .lit (.natVal n) =>
      if natLitSupported env then pure (.lit (.natVal n))
      else .error ()
    | .lit (.strVal s) =>
      if strLitSupported env then pure (.lit (.strVal s))
      else .error ()
    | .app f a => do
      let f' ← r.annotate depth f
      let a' ← r.annotate depth a
      pure (.app f' a')
    | .forallE ty body mb => do
      let ty' ← r.annotate depth ty
      let body' ← r.annotate (depth + 1) (body.instantiate1 (.fvar depth ty'))
      let pw ←
        if preAnnotated || pwWritten mb.pw then pure mb.pw
        else annotPwPi r env (depth + 1) body'
      pure (.forallE ty' (body'.abstract1 depth) { mb with pw })
    | .lam ty body mb => do
      let ty' ← r.annotate depth ty
      let body' ← r.annotate (depth + 1) (body.instantiate1 (.fvar depth ty'))
      let pw ←
        if preAnnotated || pwWritten mb.pw then pure mb.pw
        else annotPwLam r env (depth + 1) body'
      pure (.lam ty' (body'.abstract1 depth) { mb with pw })
    | .letE ty v b _ => do
      let ty' ← r.annotate depth ty
      let _ ← ensureSort r env depth (← r.infer depth ty')
      let v' ← r.annotate depth v
      let tv ← r.infer depth v'
      unless ← r.defeq depth tv ty' do .error ()
      r.annotate depth (b.instantiate1 v)
    | .proj sn i pe => do
      let e' ← r.annotate depth pe
      let te ← r.whnf depth (← r.inferIO depth e')
      match te.getAppFn with
      | .const T _ =>
        match env.findProj? T i with
        | some entry => do
          unless T = sn do .error ()
          unless te.getAppArgsFast.length = entry.numParams do .error ()
          pure (.proj T i e')
        | none => .error ()
      | _ => .error ()

/-- Pure core knot instantiated at `SilentM` (`Except Unit`), with `preAnnotated`
controlling whether `annotate` skips `annotPwPi`/`annotPwLam`. -/
def coreKnotSilent (mode : CheckMode) (env : Env md) (preAnnotated : Bool) :
    Nat → (CoreFns md) (SilentM md)
  | 0 =>
    { whnfCore := fun _ _ _ => .error ()
      whnf := fun _ _ => .error ()
      infer := fun _ _ => .error ()
      defeq := fun _ _ _ => .error ()
      annotate := fun _ _ => .error ()
      inferIO := fun _ _ => .error () }
  | fuel + 1 =>
    { whnfCore := fun c d e =>
        whnfCoreBody mode (coreKnotSilent mode env false fuel) env c d e
      whnf := fun d e =>
        whnfBody (coreKnotSilent mode env false fuel) env d e
      infer := fun d e =>
        inferBody mode (coreKnotSilent mode env false fuel) env d e
      defeq := fun d a b =>
        defeqBody mode (coreKnotSilent mode env false fuel) env d a b
      annotate := fun d e =>
        annotateBodySilent preAnnotated (coreKnotSilent mode env preAnnotated fuel) env d e
      inferIO := fun d e =>
        if mode.betaGate then
          inferBodyIO mode
            (CoreFns.ioView (coreKnotSilent mode env false fuel)) env d e
        else
          inferBody mode (coreKnotSilent mode env false fuel) env d e }

/-- Silent head normalization without delta (fueled); `cheap` is the
official kernel's `cheap_proj` (`whnfCoreBody`), off by default. -/
def whnfCoreSilent (mode : CheckMode) (env : Env md) (fuel depth : Nat) (e : Expr md)
    (cheap : Bool := false) : SilentM md (Expr md) :=
  (coreKnotSilent mode env false fuel).whnfCore cheap depth e

/-- Silent full reduction loop (fueled). -/
def whnfSilent (mode : CheckMode) (env : Env md) (fuel depth : Nat) (e : Expr md) :
    SilentM md (Expr md) :=
  (coreKnotSilent mode env false fuel).whnf depth e

/-- Silent full-grade type inference (fueled). -/
def inferTypeSilent (mode : CheckMode) (env : Env md) (fuel depth : Nat) (e : Expr md) :
    SilentM md (Expr md) :=
  (coreKnotSilent mode env false fuel).infer depth e

/-- Silent definitional equality (fueled). -/
def isDefEqSilent (mode : CheckMode) (env : Env md) (fuel depth : Nat) (a b : Expr md) :
    SilentM md Bool :=
  (coreKnotSilent mode env false fuel).defeq depth a b

/-- Silent annotation pass (fueled, with optional `preAnnotated` skip). -/
def annotateSilent (mode : CheckMode) (env : Env md) (preAnnotated : Bool)
    (fuel depth : Nat) (e : Expr md) : SilentM md (Expr md) :=
  (coreKnotSilent mode env preAnnotated fuel).annotate depth e

/-- Silent `ensureSort` (fueled). -/
def ensureSortSilent (mode : CheckMode) (env : Env md) (fuel depth : Nat) (e : Expr md) :
    SilentM md Level :=
  ensureSort (coreKnotSilent mode env false fuel) env depth e

/-- Silent `CheckerOps` instantiation at `SilentM md` (`Except Unit`). -/
def fueledOpsSilent (mode : CheckMode) (F : Nat) (preAnnotated : Bool := false) :
    (CheckerOps md) (SilentM md) where
  annotate env d e := (coreKnotSilent mode env preAnnotated F).annotate d e
  inferType env d e := (coreKnotSilent mode env preAnnotated F).infer d e
  isDefEq env d a b := (coreKnotSilent mode env preAnnotated F).defeq d a b
  ensureSort env d e := ensureSort (coreKnotSilent mode env preAnnotated F) env d e
  whnf env d e := (coreKnotSilent mode env preAnnotated F).whnf d e
  leqLevel u s :=
    match Level.leq u s with
    | some b => pure b
    | none => .error ()
  orElse x k :=
    match x with
    | .ok true => pure ()
    | _ => k none

/-! ## Zero-`Msg`, `HashSet`-free declaration checking in `SilentM` -/

/-- Install one pinned basis declaration in `SilentM md` (zero `Msg` allocation). -/
def installBasisDeclSilent (env : Env md) (ci : ConstantInfo md) : SilentM md (Env md) := do
  unless (env.find? ci.name).isNone do .error ()
  pure ⟨ci :: env.consts⟩

/-- Install a pinned basis block in `SilentM md`. -/
def checkBasisDeclSilent (env : Env md) (kind : BasisKind) : SilentM md (Env md) := do
  if kind = .quotK then
    unless env.find? eqName = some eqA do .error ()
  kind.declsA.foldlM installBasisDeclSilent env

/-- Silent `checkConstantVal`: skips `unresolvedConstsError` extra traversals and `Msg` literals. -/
def checkConstantValSilent (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (cv : ConstantVal md) : SilentM md (ConstantVal md) := do
  if (env.find? cv.name).isSome then .error ()
  if reservedBasisNames.contains cv.name then .error ()
  if cv.name.isProjFnShape then .error ()
  unless LevelParam.nodup cv.levelParams do .error ()
  unless cv.type.looseBVarsBounded 0 do .error ()
  if cv.type.hasFvar then .error ()
  let type ← ops.annotate env 0 cv.type
  unless cv.type.allLevelParamsDefined cv.levelParams &&
      type.allLevelParamsDefined cv.levelParams do .error ()
  unless type.constsResolve env do .error ()
  let stype ← ops.inferType env 0 type
  let _u ← ops.ensureSort env 0 stype
  pure { cv with type := type }

/-- Silent `checkDefnVal`: zero `Msg` literals, zero `unresolvedConstsError`. -/
def checkDefnValSilent (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) (hint : ReducibilityHint) : SilentM md (Env md) := do
  unless value.looseBVarsBounded 0 do .error ()
  if value.hasFvar then .error ()
  let jv ← ops.annotate env 0 value
  unless value.allLevelParamsDefined cv.levelParams &&
      jv.allLevelParamsDefined cv.levelParams do .error ()
  unless jv.constsResolve env do .error ()
  let vtype ← ops.inferType env 0 jv
  unless ← ops.isDefEq env 0 vtype cv.type do .error ()
  pure ⟨.defnInfo cv jv hint :: env.consts⟩

/-- Silent `checkThmVal`: when `storeAnnot = false` stores raw `value` (matching
`checkDeclsPure` / `AcceptsRef`); when `storeAnnot = true` stores annotated `jv`
(matching `rulesJ.thmValue`). -/
def checkThmValSilent (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) (storeAnnot : Bool := false) : SilentM md (Env md) := do
  let stype ← ops.inferType env 0 cv.type
  let u ← ops.ensureSort env 0 stype
  match Level.isEquiv u .zero with
  | some true => pure ()
  | _ => .error ()
  unless value.looseBVarsBounded 0 do .error ()
  if value.hasFvar then .error ()
  let jv ← ops.annotate env 0 value
  unless value.allLevelParamsDefined cv.levelParams &&
      jv.allLevelParamsDefined cv.levelParams do .error ()
  unless jv.constsResolve env do .error ()
  let vtype ← ops.inferType env 0 jv
  unless ← ops.isDefEq env 0 vtype cv.type do .error ()
  pure ⟨.thmInfo cv (if storeAnnot then jv else value) :: env.consts⟩

/-- Silent `checkOpaqueVal`: zero `Msg` literals, zero `unresolvedConstsError`. -/
def checkOpaqueValSilent (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) : SilentM md (Env md) := do
  unless value.looseBVarsBounded 0 do .error ()
  if value.hasFvar then .error ()
  let jv ← ops.annotate env 0 value
  unless value.allLevelParamsDefined cv.levelParams &&
      jv.allLevelParamsDefined cv.levelParams do .error ()
  unless jv.constsResolve env do .error ()
  let vtype ← ops.inferType env 0 jv
  unless ← ops.isDefEq env 0 vtype cv.type do .error ()
  pure ⟨.axiomInfo cv :: env.consts⟩

/-- Silent `checkDivModEvidence`: replaces `Roles.evidenceLocal` (`Std.HashSet` +
`Expr.hashW`) with pure `KeyTrie`-backed `evidenceLocalTrie`. -/
def checkDivModEvidenceSilent (ops : (CheckerOps md) (SilentM md)) (ev : Evidences md)
    (env env2 : Env md) (c : Key md) : SilentM md Unit := do
  if divModEnvGuard env2 c then
    match env2.find? c with
    | some (.defnInfo _ value' _) =>
      match evidenceProofs ev c with
      | some proofs =>
        if divModCertsGuard proofs env c value' && evidenceLocalTrie env.find? c value' proofs then
          ops.orElse (checkDivModCerts ops env c value' (divModCertStmts c) proofs) fun _ =>
            .error ()
        else .error ()
      | none => .error ()
    | _ => .error ()
  else .error ()

/-- Core silent declaration checker parameterized by:
* `ops`: operations for `defnDecl`/`thmDecl`/`opaqueDecl`/`axiomDecl` declarations;
* `opsInd`: operations for `.indDecl` routes (`checkNative` / `checkModeled`);
* `storeAnnotThm`: whether `.thmDecl` stores annotated `jv` (`true` for `rulesJ`)
  or raw `value` (`false` for `checkDeclsPure` / `AcceptsRef`). -/
def checkDeclSilentWith (mode : CheckMode) (ops opsInd : (CheckerOps md) (SilentM md))
    (storeAnnotThm : Bool) (ev : Evidences md) (env : Env md)
    (d : Declaration md) : SilentM md (Env md) := do
  match d with
  | .defnDecl cv value hint => do
    if cv.name.isCompilerTrust then .error ()
    let cv ← checkConstantValSilent ops env cv
    let env2 ← checkDefnValSilent ops env cv value hint
    if natOpNames.contains cv.name then
      unless evidenceDefeqOk ev cv.name do .error ()
      unless natOpGuard env2 cv.name &&
          (natOpDeps cv.name).all (natOpStoredOk env2) do .error ()
      match env2.find? cv.name with
      | some (.defnInfo _ value' _) =>
        let ok ← certifyNatEqs ops env
          ((natOpEquations 0 cv.name).map fun eq =>
            (Expr.substConst0 cv.name value' eq.1,
             Expr.substConst0 cv.name value' eq.2))
        unless ok do .error ()
      | _ => .error ()
    if natDivModNames.contains cv.name then
      checkDivModEvidenceSilent ops ev env env2 cv.name
    pure env2
  | .thmDecl cv value => do
    if cv.name.isCompilerTrust then .error ()
    let cv ← checkConstantValSilent ops env cv
    checkThmValSilent ops env cv value storeAnnotThm
  | .opaqueDecl cv value =>
    if cv.name.isCompilerTrustOpaque then
      if (anchorMismatch? cv).isNone then
        if (env.find? cv.name).isSome then .error ()
        else if !value.looseBVarsBounded 0 then .error ()
        else if value.hasFvar then .error ()
        else if !value.allLevelParamsDefined cv.levelParams then .error ()
        else do
          let _ ← checkConstantValSilent ops env cv
          pure env
      else .error ()
    else if cv.name.isCompilerTrustAxiom then .error ()
    else do
      let cv ← checkConstantValSilent ops env cv
      checkOpaqueValSilent ops env cv value
  | .axiomDecl cv =>
    if cv.name = quotSoundName then
      if ConstantInfo.canonEq (.axiomInfo cv) (quotBasis.getD 4 (.axiomInfo default)) then
        pure env
      else .error ()
    else if cv.name.isCompilerTrustAxiom then
      if (anchorMismatch? cv).isNone then
        if (env.find? cv.name).isSome then .error ()
        else if cv.name.isTrustCompiler then do
          let _ ← checkConstantValSilent ops env cv
          pure env
        else if !LevelParam.nodup cv.levelParams then .error ()
        else if !cv.type.looseBVarsBounded 0 then .error ()
        else if cv.type.hasFvar then .error ()
        else if !cv.type.allLevelParamsDefined cv.levelParams then .error ()
        else pure env
      else .error ()
    else if cv.name.isCompilerTrustOpaque then .error ()
    else do
      let cvA ← checkConstantValSilent ops env cv
      if stdAxiomOk env cvA then
        pure ⟨.axiomInfo cvA :: env.consts⟩
      else if cvA.name = propextName ∨ cvA.name = choiceName then .error ()
      else if cvA.name = sorryAxName then pure env
      else .error ()
  | .basisDecl kind => checkBasisDeclSilent env kind
  | .indDecl block nP => do
    unless indShapeOk env.find? block do .error ()
    match basisPinHit block with
    | some kind => checkBasisDeclSilent env kind
    | none =>
      if indParamsOk nP block then
        match nativeParts? nP block with
        | some p => checkNative opsInd env p
        | none => checkModeled mode opsInd env block
      else .error ()
  | .quotDecl k cv =>
    if quotPinHit k cv then
      match k with
      | .type => checkBasisDeclSilent env .quotK
      | _ => pure env
    else .error ()

/-- Check one declaration in `SilentM md` (`preAnnotated = false`), refining
`checkDecl mode (fueledOps mode F) ev env d` directly (`AcceptsRef`). -/
def checkDeclSilent (mode : CheckMode) (F : Nat) (ev : Evidences md)
    (env : Env md) (d : Declaration md) : SilentM md (Env md) :=
  let ops := fueledOpsSilent mode F false
  checkDeclSilentWith mode ops ops false ev env d

/-- Check declarations starting from `env₀` in `SilentM md`. -/
def checkDeclsSilentFrom (mode : CheckMode) (F : Nat) (ev : Evidences md)
    (env₀ : Env md) (ds : List (Declaration md)) : SilentM md (Env md) :=
  ds.foldlM (checkDeclSilent mode F ev) env₀

/-- Check declarations from `Env.empty` in `SilentM md` (`Except Unit (Env md)`). -/
def checkDeclsSilent (mode : CheckMode) (F : Nat) (ev : Evidences md)
    (ds : List (Declaration md)) : SilentM md (Env md) :=
  checkDeclsSilentFrom mode F ev Env.empty ds

/-- Check one declaration in `SilentM md` with caller-controlled `preAnnotated` flag
(skipping `annotPwPi`/`annotPwLam` when `preAnnotated = true`, validated by `inferBody`),
storing annotated theorem values for `rulesJ` soundness (`foldRulesRoutes`). -/
def checkDeclSilentPre (mode : CheckMode) (F : Nat) (ev : Evidences md)
    (env : Env md) (dp : Declaration md × Bool) : SilentM md (Env md) :=
  let ops := fueledOpsSilent mode F dp.2
  let opsInd := fueledOpsSilent mode F false
  checkDeclSilentWith mode ops opsInd true ev env dp.1

/-- Check declarations with per-declaration `preAnnotated` flags starting from `env₀`. -/
def checkDeclsSilentPreFrom (mode : CheckMode) (F : Nat) (ev : Evidences md)
    (env₀ : Env md) (ds : List (Declaration md × Bool)) : SilentM md (Env md) :=
  ds.foldlM (checkDeclSilentPre mode F ev) env₀

/-- Check declarations with per-declaration `preAnnotated` flags from `Env.empty`. -/
def checkDeclsSilentPre (mode : CheckMode) (F : Nat) (ev : Evidences md)
    (ds : List (Declaration md × Bool)) : SilentM md (Env md) :=
  checkDeclsSilentPreFrom mode F ev Env.empty ds

/-- Convenience wrapper applying one uniform `preAnnotated` flag to all declarations. -/
def checkDeclsSilentAllPre (mode : CheckMode) (F : Nat) (preAnnotated : Bool)
    (ev : Evidences md) (ds : List (Declaration md)) : SilentM md (Env md) :=
  checkDeclsSilentPre mode F ev (ds.map (·, preAnnotated))

end Ix.Kernel
