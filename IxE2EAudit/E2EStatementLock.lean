import Lean
import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.ClosureManifest
import IxE2EAudit.Core

set_option autoImplicit false

/-! # Deep `MetaM` Kernel-`Expr` End-to-End Theorem Statement Auditor (`IxE2EAudit.E2EStatementLock`)

Mechanically inspects the full kernel `Expr.forallE` telescopes of registered `.release`
capstone theorems to prevent silent statement weakening, vacuous hypotheses, unpinned keys,
ghost binders, banned assumptions, missing non-vacuity witnesses, non-standard axioms, or
specification-body drift:

1. **Deep Premise & Telescope Normalization (`normalizePremise`):**
   Recursively strips metadata, unwraps `optParam`/`autoParam`, zeta-reduces `letE`
   (scanning dropped types/values for banned symbols before reduction!), beta-reduces, and
   delta-unfolds `abbrev`s, `Ix.Cert.*` / `IxCC.Argument.*` / `IxE2EAudit.*` `Prop` aliases,
   and any transparent `Prop` definition hiding a `∀`/`letE` telescope — with explicit
   cycle guard (`NameSet`) and fuel cap.
2. **Direct & Transitive Banned-Symbol Scanning (`scanBanned`):**
   Scans every binder domain, `letE` binding, conclusion, and transitive `constDeps` closure
   for `hardBannedSymbols` (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
   `ChildKnowledgeAfter`, ...) and `releaseBannedSymbols` (`V7KnowledgeSound128`,
   `DeployedTiling2MidHops`, `FrontendLinkGate.ok`, `OracleGateExtract`,
   `ValidTreeCallsLogged`, `ValidTreeOracleConsistent`, `AcceptedAggrTree`, ...).
3. **Closed `Sort u` Data Whitelist + 1-to-1 Bijection (`isAllowedDataType`):**
   Classifies every binder as a `Sort u` carrier (at most one when enabled), whitelisted
   typeclass, `Prop` hypothesis, or concrete data parameter from a closed whitelist; enforces
   exact 1-to-1 bijection `dataFVars == seenInputs ∪ outSet` and verifies every output fvar
   is referenced in the conclusion.
4. **Strict Verifier Equation (`checkStrictVerifyEq`) + Pinned-Key Closure:**
   Enforces `Eq (pol.verifyFn ...) rhs` for the exact `pol.returnShape` (`Bool.true`,
   `Except.ok out`, `Except.ok ⟨o1, o2⟩`, or `Option.some out`), verifying every pinned arg
   is closed (`!hasFVar`) and `isDefEq` to `allowedConsts`, every non-pinned arg is a
   distinct input data fvar, and every `pinnedBodyConsts` constant is reachable from `verifyFn`.
5. **Non-Vacuous Conclusion & Companion `requireNonVac` Witness Verification:**
   Rejects `False`, `True`, top-level `Not`, and `∨ False` / `False ∨` conclusions; verifies
   `pol.requireNonVac` is a compiled `.thmInfo` using strictly `[propext, Classical.choice,
   Quot.sound]` with zero `False` premises, zero banned symbols, targeting `pol.verifyFn`
   (and for `.positiveAccept`, literally proving `∃ ..., verifyFn ... = .ok ...` / `= true`
   with matching pinned args!).
6. **Exact Axiom Audit & `ClosureManifest.sha256Hex` Spec-Hash Pinning:**
   Uses `Ix.Kernel.Audit.collectCached` (shared cache) and `Ix.Kernel.Audit.ClosureManifest`
   to enforce strictly `[propext, Classical.choice, Quot.sound]` and exact SHA-256 kernel-AST
   digests on specification definitions and verifiers.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Audit.E2ELock

open Lean Meta Elab Command

/-! ## Section 1: Helpers & Spec-Hash Computation -/

/-- Prefixes of transparent `Prop` definitions eagerly unfolded during premise normalization. -/
private def eagerPropUnfoldPrefixes : Array String := #[
  "Ix.Cert.",
  "IxCC.Argument.",
  "IxE2EAudit."
]

private def hasEagerPropPrefix (c : Name) : Bool :=
  let s := c.toString
  eagerPropUnfoldPrefixes.any (s.startsWith ·)

/-- Compute the canonical `ClosureManifest.sha256Hex` digest of a declaration's kernel AST
(including all constructors if it is an inductive type, matching `IxCK.Kernel.Audit.StatementLock`). -/
def computeDeclSpecSha256 (env : Environment) (declName : Name) : Except String String := do
  let some ci := env.find? declName
    | throw s!"missing declaration `{declName}`"
  let mut combined := ← Ix.Kernel.Audit.ClosureManifest.constBytes ci
  if let .inductInfo iv := ci then
    for ctorName in iv.ctors do
      let some cci := env.find? ctorName
        | throw s!"missing constructor `{ctorName}` of `{declName}`"
      combined := combined.append (← Ix.Kernel.Audit.ClosureManifest.constBytes cci)
  return Ix.Kernel.Audit.ClosureManifest.sha256Hex combined

/-- Compute the set of constants reachable from `root` via `ClosureManifest.constDeps`
(type + definition value + inductive constructors/recursor rules, never theorem proofs). -/
def definitionalReachable (env : Environment) (root : Name) (maxNodes : Nat := 100000) :
    Std.HashSet Name := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  let mut steps : Nat := 0
  while !stack.isEmpty && steps < maxNodes do
    steps := steps + 1
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    if let some ci := env.find? n then
      for d in Ix.Kernel.Audit.ClosureManifest.constDeps ci do
        if !visited.contains d then
          stack := stack.push d
  return visited

/-! ## Section 2: Direct & Transitive Banned-Symbol Scanning -/

/-- Collect all distinct constant names occurring directly inside `e`. -/
private def directExprConsts (e : Expr) : Array Name :=
  e.getUsedConstants

/-- Should transitive banned-symbol scanning recurse into the definition body of `n`?
We always check whether `n` itself is banned first; we skip recursing into huge standard
library internals (`Init.*`, `Std.*`, `Lean.*`) once we know `n` itself is not banned. -/
private def shouldTraverseBannedDeps (n : Name) : Bool :=
  let s := n.toString
  !(s.startsWith "Init." || s.startsWith "Std." || s.startsWith "Lean." ||
    s == "Eq" || s == "And" || s == "Or" || s == "Not" || s == "Exists" ||
    s == "False" || s == "True" || s == "Nat" || s == "Bool" || s == "List" ||
    s == "Array" || s == "Option" || s == "ByteArray" || s == "String" ||
    s == "Except" || s == "Prod" || s == "Sigma" || s == "Nonempty")

/-- Result of scanning an `Expr` and its transitive `constDeps` for banned symbols,
with explicit fail-closed `truncated` flag when `maxNodes` is hit (`P1-3`). -/
structure BannedScanResult where
  hardHits : Array (Name × String) := #[]
  relHits : Array (Name × String) := #[]
  truncated : Bool := false
  deriving Repr, Inhabited

/-- Scan `e` directly AND transitively through `ClosureManifest.constDeps` for any symbol
in `hardBannedSymbols` or `releaseBannedSymbols ++ extraBanned`.
Sets `truncated := true` if the BFS queue exceeds `maxNodes` (zero silent truncation, `P1-3`). -/
def scanBannedInExpr (env : Environment) (extraBanned : Array Name) (e : Expr)
    (maxNodes : Nat := 100000) : BannedScanResult := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut hardHits : Array (Name × String) := #[]
  let mut relHits : Array (Name × String) := #[]
  let mut seenHard : Std.HashSet Name := {}
  let mut seenRel : Std.HashSet Name := {}
  let mut queue : Array (Name × String) := #[]
  for c in directExprConsts e do
    if !visited.contains c then
      visited := visited.insert c
      queue := queue.push (c, c.toString)
  let mut idx : Nat := 0
  while idx < queue.size && idx < maxNodes do
    let (cur, path) := queue[idx]!
    idx := idx + 1
    if isHardBannedName cur then
      if !seenHard.contains cur then
        seenHard := seenHard.insert cur
        hardHits := hardHits.push (cur, path)
    else if isReleaseBannedName extraBanned cur then
      if !seenRel.contains cur then
        seenRel := seenRel.insert cur
        relHits := relHits.push (cur, path)
    if shouldTraverseBannedDeps cur then
      if let some ci := env.find? cur then
        for dep in Ix.Kernel.Audit.ClosureManifest.constDeps ci do
          if !visited.contains dep then
            visited := visited.insert dep
            queue := queue.push (dep, s!"{path} -> {dep}")
  return { hardHits, relHits, truncated := idx < queue.size }

/-! ## Section 3: Deep Premise & Telescope Normalization -/

/-- State tracking any banned symbols or budget exhaustion discovered during normalization. -/
private structure NormAcc where
  hardHits : Array (Name × String) := #[]
  relHits : Array (Name × String) := #[]
  truncated : Bool := false

/-- Result of normalizing a premise or conclusion expression. -/
structure NormResult where
  expr : Expr
  hardHits : Array (Name × String) := #[]
  relHits : Array (Name × String) := #[]
  truncated : Bool := false

private def recordExprBanned (env : Environment) (extraBanned : Array Name)
    (e : Expr) (acc : NormAcc) : NormAcc :=
  let res := scanBannedInExpr env extraBanned e
  { hardHits := acc.hardHits ++ res.hardHits
    relHits := acc.relHits ++ res.relHits
    truncated := acc.truncated || res.truncated }

/-- Recursively unfold `mdata`, `optParam`, `autoParam`, `letE`, head-beta redexes,
`abbrev`s, `Ix.Cert.*`/`IxCC.Argument.*`/`IxE2EAudit.*` `Prop` wrappers (when
`unfoldEagerPrefixes := true`), and (when `exposeTelescope := true`) any transparent
`Prop` definition whose unfolding exposes a `∀`/`letE`/`optParam`/`autoParam` telescope.

Stops before unfolding any constant in `stopConsts` or any banned symbol, so banned
symbols are ALWAYS preserved and caught by name! Sets `acc.truncated := true` if `fuel == 0`
(zero silent truncation, `P1-3`). -/
private partial def normalizePremiseCore
    (extraBanned : Array Name) (stopConsts : NameSet)
    (exposeTelescope : Bool) (unfoldEagerPrefixes : Bool)
    (seen : NameSet) (fuel : Nat) (e : Expr) : StateT NormAcc MetaM Expr := do
  if fuel == 0 then
    modify fun acc => { acc with truncated := true }
    return e
  let e := e.consumeMData
  -- Unwrap `optParam α default` and `autoParam α tacName`, scanning the dropped argument first.
  if e.isAppOfArity ``optParam 2 || e.isAppOfArity ``autoParam 2 then
    let env ← getEnv
    let dropped := e.appArg!
    modify (recordExprBanned env extraBanned dropped)
    return ← normalizePremiseCore extraBanned stopConsts exposeTelescope unfoldEagerPrefixes
      seen (fuel - 1) e.appFn!.appArg!
  -- Zeta-reduce `letE`, scanning both type and value for banned symbols before instantiating!
  match e with
  | .letE _ ty val body _ =>
    let env ← getEnv
    modify (recordExprBanned env extraBanned ty)
    modify (recordExprBanned env extraBanned val)
    return ← normalizePremiseCore extraBanned stopConsts exposeTelescope unfoldEagerPrefixes
      seen (fuel - 1) (body.instantiate1 val)
  | _ => pure ()
  if e.isHeadBetaTarget then
    return ← normalizePremiseCore extraBanned stopConsts exposeTelescope unfoldEagerPrefixes
      seen (fuel - 1) e.headBeta
  if let some c := e.getAppFn.constName? then
    if !seen.contains c && !stopConsts.contains c && !isAnyBannedName extraBanned c then
      let env ← getEnv
      if let some (.defnInfo info) := env.find? c then
        let isPropE ← try isProp e catch _ => pure false
        let eager := info.hints.isAbbrev || (unfoldEagerPrefixes && isPropE && hasEagerPropPrefix c)
        if eager then
          if let some unfolded ← unfoldDefinition? e then
            return ← normalizePremiseCore extraBanned stopConsts exposeTelescope unfoldEagerPrefixes
              (seen.insert c) (fuel - 1) unfolded
        else if exposeTelescope && isPropE then
          if let some unfolded ← unfoldDefinition? e then
            let u := unfolded.consumeMData
            let u := if u.isHeadBetaTarget then u.headBeta else u
            if u.isForall || u.isLet ||
               u.isAppOfArity ``optParam 2 || u.isAppOfArity ``autoParam 2 then
              return ← normalizePremiseCore extraBanned stopConsts exposeTelescope unfoldEagerPrefixes
                (seen.insert c) (fuel - 1) u
  return e

/-- Normalize a binder domain or sub-expression (unfolding `optParam`, `autoParam`, `letE`,
`abbrev`s, and optionally `Ix.Cert.*`/`IxCC.Argument.*`/`IxE2EAudit.*` `Prop` definitions).
Reports fail-closed `truncated := true` if fuel or `scanBannedInExpr` node budget is hit. -/
def normalizePremise (extraBanned : Array Name) (stopConsts : NameSet)
    (e : Expr) (exposeTelescope : Bool := false)
    (unfoldEagerPrefixes : Bool := true) (fuel : Nat := 128) :
    MetaM NormResult := do
  let (e', acc) ← (normalizePremiseCore extraBanned stopConsts exposeTelescope
    unfoldEagerPrefixes {} fuel e).run {}
  return { expr := e', hardHits := acc.hardHits, relHits := acc.relHits, truncated := acc.truncated }

/-! ## Section 4: Closed `Sort u` Concrete Data-Type Whitelist -/

/-- Explicitly forbidden container/wrapper types that can smuggle hidden proofs or
empty/uninhabited carriers into data binders. -/
private def forbiddenDataTypeHeads : Array Name := #[
  ``Subtype, ``Sigma, ``PSigma, ``PEmpty, ``Empty, ``PLift, ``ULift,
  ``Nonempty, ``PProd, ``Squash, ``False, ``True
]

/-- Check whether `dom` lies strictly within the closed concrete data-type whitelist of `pol`.
Allows recursive `Option`, `List`, `Array`, and `Prod` containers over whitelisted concrete
data types, and (only when `pol.allowPureDataArrows = true`) non-dependent pure arrows
`A → B` between allowed data types. -/
partial def isAllowedDataType (pol : PremisePolicy) (stopConsts : NameSet)
    (dataFVars : FVarIdSet) (dom : Expr) (fuel : Nat := 32) : MetaM Bool := do
  if fuel == 0 then return false
  let domRes ← normalizePremise pol.bannedSubexpr stopConsts dom false
  if domRes.truncated then return false
  let dom := domRes.expr
  match dom with
  | .sort _ | .fvar _ | .mvar _ | .bvar _ | .lit _ | .lam _ _ _ _ => return false
  | .forallE _ a b _ =>
    if !pol.allowPureDataArrows || b.hasLooseBVars then
      return false
    return (← isAllowedDataType pol stopConsts dataFVars a (fuel - 1)) &&
           (← isAllowedDataType pol stopConsts dataFVars b (fuel - 1))
  | _ =>
    let some head := dom.getAppFn.constName? | return false
    if forbiddenDataTypeHeads.contains head then
      return false
    let args := dom.getAppArgs
    if head == ``Option || head == ``List || head == ``Array || head == ``Prod then
      return ← args.allM fun a => isAllowedDataType pol stopConsts dataFVars a (fuel - 1)
    unless pol.allowedDataTypes.contains head do
      return false
    -- Verify every argument of an indexed/parameterized whitelisted data type (e.g., `Env md`,
    -- `Checked statement artifact limits`): type arguments must themselves be allowed data
    -- types, and value indices must be closed or already-whitelisted data fvars.
    args.allM fun a => do
      let aRes ← normalizePremise pol.bannedSubexpr stopConsts a false
      if aRes.truncated then return false
      let a' := aRes.expr
      let aIsType ← try isType a' catch _ => pure false
      if aIsType then
        isAllowedDataType pol stopConsts dataFVars a' (fuel - 1)
      else
        match a' with
        | .fvar fid => return dataFVars.contains fid
        | _ => return !a'.hasFVar

/-! ## Section 5: Strict Verifier Equation Check (`checkStrictVerifyEq`) -/

private inductive VerifyEqResult where
  | notVerifyEq
  | matched (seenInputs : FVarIdSet) (outFVars : Array FVarId) (mustUseOutFVars : Array FVarId)
  | invalid (issue : AuditIssue)

/-- Check that `rhs` matches `pol.returnShape` and extract its disjoint output data fvars
`(allOutFVars, mustUseInConclusionFVars)`. For `.ioExceptOkProdDone`, the `EST.Out.ok`
final state token `rw'` is verified to have type `ST.Internal.Void IO.RealWorld` so ONLY
the `IO` world state token is exempt from appearing in the conclusion while all payload
outputs (`out`, `artifact`, `bytes`) MUST appear in the conclusion. -/
private def matchVerifyRhs (pol : PremisePolicy) (rhs : Expr)
    (dataFVars seenInputs : FVarIdSet) : MetaM (Except AuditIssue (Array FVarId × Array FVarId)) := do
  match pol.returnShape with
  | .boolTrue =>
    unless rhs.isConstOf ``Bool.true do
      return .error { kind := .invalidVerifyEq
                      message := s!"RHS of `{pol.verifyFn}` must be `Bool.true`, got `{rhs}`" }
    return .ok (#[], #[])
  | .exceptOk =>
    unless rhs.isAppOfArity ``Except.ok 3 do
      return .error { kind := .invalidVerifyEq
                      message := s!"RHS of `{pol.verifyFn}` must be `Except.ok <outFVar>`, got `{rhs}`" }
    let outArg := rhs.appArg!.consumeMData
    let .fvar outId := outArg
      | return .error { kind := .invalidVerifyEq
                        message := s!"`Except.ok` argument must be an output fvar, got `{outArg}`" }
    unless dataFVars.contains outId do
      return .error { kind := .dataBijectionMismatch
                      message := s!"output of `{pol.verifyFn}` is not a whitelisted data binder" }
    if seenInputs.contains outId then
      return .error { kind := .dataBijectionMismatch
                      message := s!"output fvar of `{pol.verifyFn}` aliases an input fvar" }
    return .ok (#[outId], #[outId])
  | .exceptOkSigma2 =>
    unless rhs.isAppOfArity ``Except.ok 3 do
      return .error { kind := .invalidVerifyEq
                      message := s!"RHS of `{pol.verifyFn}` must be `Except.ok ⟨o1, o2⟩`, got `{rhs}`" }
    let pair := rhs.appArg!.consumeMData
    unless pair.isAppOfArity ``Sigma.mk 4 do
      return .error { kind := .invalidVerifyEq
                      message := s!"`Except.ok` argument must be `Sigma.mk o1 o2`, got `{pair}`" }
    let o1 := pair.appFn!.appArg!.consumeMData
    let o2 := pair.appArg!.consumeMData
    let .fvar id1 := o1
      | return .error { kind := .invalidVerifyEq
                        message := s!"first `Sigma.mk` output must be a data fvar, got `{o1}`" }
    let .fvar id2 := o2
      | return .error { kind := .invalidVerifyEq
                        message := s!"second `Sigma.mk` output must be a data fvar, got `{o2}`" }
    if id1 == id2 then
      return .error { kind := .dataBijectionMismatch
                      message := s!"duplicate output fvar inside `Except.ok ⟨o1, o2⟩`" }
    unless dataFVars.contains id1 && dataFVars.contains id2 do
      return .error { kind := .dataBijectionMismatch
                      message := s!"output of `{pol.verifyFn}` inside `Sigma.mk` is not a whitelisted data binder" }
    if seenInputs.contains id1 || seenInputs.contains id2 then
      return .error { kind := .dataBijectionMismatch
                      message := s!"output fvar of `{pol.verifyFn}` aliases an input fvar" }
    return .ok (#[id1, id2], #[id1, id2])
  | .optionSome =>
    unless rhs.isAppOfArity ``Option.some 2 do
      return .error { kind := .invalidVerifyEq
                      message := s!"RHS of `{pol.verifyFn}` must be `Option.some <outFVar>`, got `{rhs}`" }
    let outArg := rhs.appArg!.consumeMData
    let .fvar outId := outArg
      | return .error { kind := .invalidVerifyEq
                        message := s!"`Option.some` argument must be an output fvar, got `{outArg}`" }
    unless dataFVars.contains outId do
      return .error { kind := .dataBijectionMismatch
                      message := s!"output of `{pol.verifyFn}` is not a whitelisted data binder" }
    if seenInputs.contains outId then
      return .error { kind := .dataBijectionMismatch
                      message := s!"output fvar of `{pol.verifyFn}` aliases an input fvar" }
    return .ok (#[outId], #[outId])
  | .ioExceptOkProdDone =>
    unless rhs.isAppOfArity ``EST.Out.ok 5 do
      return .error { kind := .invalidVerifyEq
                      message := s!"RHS of `{pol.verifyFn}` must be `EST.Out.ok (.ok (out, .done art bytes)) rw'`, got `{rhs}`" }
    let estArgs := rhs.getAppArgs
    let excExpr := estArgs[3]!.consumeMData
    let rwExpr := estArgs[4]!.consumeMData
    unless excExpr.isAppOfArity ``Except.ok 3 do
      return .error { kind := .invalidVerifyEq
                      message := s!"`EST.Out.ok` payload must be `Except.ok (out, .done art bytes)`, got `{excExpr}`" }
    let prodExpr := excExpr.appArg!.consumeMData
    unless prodExpr.isAppOfArity ``Prod.mk 4 do
      return .error { kind := .invalidVerifyEq
                      message := s!"`Except.ok` payload must be `Prod.mk out (.done art bytes)`, got `{prodExpr}`" }
    let o1Expr := prodExpr.appFn!.appArg!.consumeMData
    let doneExpr := prodExpr.appArg!.consumeMData
    unless doneExpr.isAppOfArity `Ix.CompileM.Finalization.done 2 do
      return .error { kind := .invalidVerifyEq
                      message := s!"second `Prod.mk` field must be `Ix.CompileM.Finalization.done art bytes`, got `{doneExpr}`" }
    let o2Expr := doneExpr.appFn!.appArg!.consumeMData
    let o3Expr := doneExpr.appArg!.consumeMData
    let .fvar id1 := o1Expr
      | return .error { kind := .invalidVerifyEq
                        message := s!"`Prod.mk` first output must be a data fvar, got `{o1Expr}`" }
    let .fvar id2 := o2Expr
      | return .error { kind := .invalidVerifyEq
                        message := s!"`Finalization.done` first output must be a data fvar, got `{o2Expr}`" }
    let .fvar id3 := o3Expr
      | return .error { kind := .invalidVerifyEq
                        message := s!"`Finalization.done` second output must be a data fvar, got `{o3Expr}`" }
    let .fvar idRw := rwExpr
      | return .error { kind := .invalidVerifyEq
                        message := s!"`EST.Out.ok` world token must be a data fvar, got `{rwExpr}`" }
    let allIds := #[id1, id2, id3, idRw]
    let mut uniq : FVarIdSet := {}
    for fid in allIds do
      if uniq.contains fid then
        return .error { kind := .dataBijectionMismatch
                        message := s!"duplicate output fvar inside `EST.Out.ok (.ok (out, .done art bytes)) rw'`" }
      uniq := uniq.insert fid
      unless dataFVars.contains fid do
        return .error { kind := .dataBijectionMismatch
                        message := s!"output of `{pol.verifyFn}` is not a whitelisted data binder" }
      if seenInputs.contains fid then
        return .error { kind := .dataBijectionMismatch
                        message := s!"output fvar of `{pol.verifyFn}` aliases an input fvar" }
    -- Strictly verify `idRw` has type `ST.Internal.Void IO.RealWorld`.
    let rwDecl ← idRw.getDecl
    let expectedRwTy ← mkAppM ``ST.Internal.Void #[Expr.const ``IO.RealWorld []]
    unless ← isDefEq rwDecl.type expectedRwTy do
      return .error { kind := .invalidVerifyEq
                      message := s!"`EST.Out.ok` state token `{rwDecl.userName}` must have type `ST.Internal.Void IO.RealWorld`, got `{← ppExpr rwDecl.type}`" }
    return .ok (allIds, #[id1, id2, id3])

/-- Check whether `h` is a strict verifier acceptance equation `pol.verifyFn ... = rhs`
with closed `isDefEq`-pinned key/config slots and distinct input/output data fvars. -/
private def checkStrictVerifyEq (pol : PremisePolicy) (stopConsts : NameSet)
    (h : Expr) (dataFVars : FVarIdSet) : MetaM VerifyEqResult := do
  unless h.isAppOfArity ``Eq 3 do
    return .notVerifyEq
  let lhsRes ← normalizePremise pol.bannedSubexpr stopConsts h.appFn!.appArg! false
  let rhsRes ← normalizePremise pol.bannedSubexpr stopConsts h.appArg! false
  if lhsRes.truncated || rhsRes.truncated then
    return .invalid {
      kind := .budgetExceeded
      symbol? := some pol.verifyFn
      message := s!"normalization fuel/node budget exceeded while checking `{pol.verifyFn}` acceptance equation"
    }
  let lhs := lhsRes.expr
  let rhs := rhsRes.expr
  -- Catch inverted/obfuscated forms like `(verifyFn ... == .error ...) = true`.
  if !lhs.getAppFn.isConstOf pol.verifyFn then
    if lhs.find? (fun s => s.isConstOf pol.verifyFn) |>.isSome then
      return .invalid {
        kind := .invalidVerifyEq
        symbol? := some pol.verifyFn
        message := s!"`{pol.verifyFn}` appears nested inside non-head LHS `{← ppExpr lhs}` (must be direct head application)"
      }
    return .notVerifyEq
  let args := lhs.getAppArgs
  -- Ensure every declared pinned argument index is actually within `args.size`.
  for pin in pol.pinnedArgs do
    unless pin.argIndex < args.size do
      return .invalid {
        kind := .unpinnedVerifyArg
        symbol? := some pol.verifyFn
        message := s!"pinned arg index {pin.argIndex} out of bounds for `{pol.verifyFn}` ({args.size} args)"
      }
  let mut seenInputs : FVarIdSet := {}
  for i in [0:args.size] do
    let aRaw := args[i]!
    let aRes ← normalizePremise pol.bannedSubexpr stopConsts aRaw false
    if aRes.truncated then
      return .invalid {
        kind := .budgetExceeded
        symbol? := some pol.verifyFn
        message := s!"normalization fuel/node budget exceeded on arg {i} of `{pol.verifyFn}`"
      }
    let a := aRes.expr
    if let some pin := pol.pinnedArgs.find? (·.argIndex == i) then
      if a.hasFVar then
        return .invalid {
          kind := .unpinnedVerifyArg
          symbol? := some pol.verifyFn
          message := s!"pinned arg {i} of `{pol.verifyFn}` must be closed (no polymorphic/quantified fvar), got `{← ppExpr a}`"
        }
      let okPin ← pin.allowedConsts.anyM fun pk => do
        try
          let pkExpr ← mkConstWithFreshMVarLevels pk
          isDefEq a pkExpr
        catch _ =>
          pure false
      unless okPin do
        let allowedStr := ", ".intercalate (pin.allowedConsts.toList.map toString)
        return .invalid {
          kind := .unpinnedVerifyArg
          symbol? := some pol.verifyFn
          message := s!"pinned arg {i} of `{pol.verifyFn}` (`{← ppExpr a}`) is not definitionally equal to any of [{allowedStr}]"
        }
    else
      let .fvar fid := a
        | return .invalid {
            kind := .invalidVerifyEq
            symbol? := some pol.verifyFn
            message := s!"non-pinned arg {i} of `{pol.verifyFn}` must be an input data fvar, got `{← ppExpr a}`"
          }
      unless dataFVars.contains fid do
        return .invalid {
          kind := .dataBijectionMismatch
          symbol? := some pol.verifyFn
          message := s!"arg {i} of `{pol.verifyFn}` is not a whitelisted data binder"
        }
      if seenInputs.contains fid then
        return .invalid {
          kind := .dataBijectionMismatch
          symbol? := some pol.verifyFn
          message := s!"duplicate input fvar at arg {i} of `{pol.verifyFn}`"
        }
      seenInputs := seenInputs.insert fid
  match ← matchVerifyRhs pol rhs dataFVars seenInputs with
  | .error iss => return .invalid iss
  | .ok (outFVars, mustUseOutFVars) => return .matched seenInputs outFVars mustUseOutFVars

/-! ## Section 6: Conjunction-Conclusion Bypass Lock (`P0-2`), Anchor Binding & Non-Vacuity (`P1-3`) -/

/-- Check whether `e` is a literal zero (`0 : Nat` or `OfNat.ofNat ... 0`). -/
private def isNatZeroLit (e : Expr) : Bool :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal 0) => true
  | .const ``Nat.zero _ => true
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.appFn!.appArg!.consumeMData with
      | .lit (.natVal 0) => true
      | _ => false
    else false

/-- Structural/index Prop expressions allowed as implication premises inside conclusions ONLY
when they reference at least one bound variable (blocking ground contradictions like `0 = 1 → P`
and vacuous bounds like `n < 0 → P`). Recognizes both un-unfolded heads (`Eq`, `Ne`, `LT.lt`,
`LE.le`, `GT.gt`, `GE.ge`, `Membership.mem`, `Nat.lt`, `Nat.le`) and kernel `.proj` projections
(`LT.1`, `LE.1`, `Membership.1`). -/
private def isStructuralConclGuardExpr (e : Expr) : Bool :=
  if !e.hasFVar then
    false
  else
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    match fn with
    | .const head _ =>
      if head == ``LT.lt || head == ``Nat.lt then
        !(args.size >= 2 && isNatZeroLit args.back!)
      else
        head == ``Eq || head == ``Ne || head == ``Membership.mem ||
        head == ``LE.le || head == ``GT.gt || head == ``GE.ge || head == ``Nat.le
    | .proj s _ _ =>
      if s == ``LT then
        !(args.size >= 2 && isNatZeroLit args.back!)
      else
        s == ``LE || s == ``Membership
    | _ => false

/-- True iff `e` is a vacuous empty/false proposition or type (`False`, `Empty`, `PEmpty`). -/
private def isVacuousDomain (e : Expr) : Bool :=
  e.isConstOf ``False || e.isConstOf ``Empty || e.isConstOf ``PEmpty

/-- True iff `e` contains any free variable in `fvs`. -/
private def exprHasAnyFVar (fvs : FVarIdSet) (e : Expr) : Bool :=
  (e.find? fun s =>
    match s with
    | .fvar fid => fvs.contains fid
    | _ => false).isSome

/-- Check whether `∀ (W : Type u), body` is an explicitly structured closed SetTheory model
quantifier `∀ (W : Type u) [Ix.Kernel.SetTheory W], ...`. -/
private def isClosedSetTheoryQuant (pol : PremisePolicy) (stopConsts : NameSet)
    (n : Name) (dom' body : Expr) (bi : BinderInfo) : MetaM Bool := do
  unless pol.allowTypeCarrier && pol.allowedInsts.contains `Ix.Kernel.SetTheory do
    return false
  withLocalDecl n bi dom' fun x => do
    let bRes ← normalizePremise pol.bannedSubexpr stopConsts (body.instantiate1 x) false false
    if bRes.truncated then return false
    match bRes.expr with
    | .forallE _ instDom _ .instImplicit =>
      let iRes ← normalizePremise pol.bannedSubexpr stopConsts instDom false false
      if iRes.truncated then return false
      return iRes.expr.getAppFn.isConstOf `Ix.Kernel.SetTheory
    | _ => return false

/-- Peek one unfolding step on a transparent `Prop` definition inside a conclusion to detect
sneaky vacuous wrappers (`def Sneaky := False → P`, `def SneakyTrue := True`,
`def SneakyOrFalse := P ∨ False`) without unfolding legitimate specification predicates. -/
private def unfoldVacuousWrapper? (pol : PremisePolicy) (stopConsts : NameSet)
    (e : Expr) : MetaM (Option Expr) := do
  let some c := e.getAppFn.constName? | return none
  if stopConsts.contains c || isAnyBannedName pol.bannedSubexpr c then return none
  let env ← getEnv
  let some (.defnInfo _) := env.find? c | return none
  let isPropE ← try isProp e catch _ => pure false
  unless isPropE do return none
  let some u ← unfoldDefinition? e | return none
  let u := u.consumeMData
  let u := if u.isHeadBetaTarget then u.headBeta else u
  if u.isConstOf ``False || u.isConstOf ``True || u.isAppOf ``Not then
    return some u
  if u.isAppOfArity ``Or 2 &&
     (u.appArg!.consumeMData.isConstOf ``False || u.appFn!.appArg!.consumeMData.isConstOf ``False) then
    return some u
  if let .forallE _ dom _ _ := u then
    let dRes ← normalizePremise pol.bannedSubexpr stopConsts dom false false
    if dRes.truncated || isVacuousDomain dRes.expr ||
       !dRes.hardHits.isEmpty || !dRes.relHits.isEmpty then
      return some u
  return none

/-- Recursively audit `concl` across `And`, `Or`, `Exists`, `letE`, and `.forallE` (`P0-2`),
preventing conjunction-conclusion telescope bypasses (`BasicHeaderFact c ∧ (False → FullSoundness)`
or smuggling `Type*` carriers / unwhitelisted `Prop` premises inside `concl`). -/
private partial def checkConclusionExpr (pol : PremisePolicy) (stopConsts : NameSet)
    (outerDataFVars : FVarIdSet) (e : Expr)
    (isRootConcl : Bool := true) (atTopConjunct : Bool := true) (fuel : Nat := 128) :
    MetaM (Array AuditIssue) := do
  if fuel == 0 then
    return #[{ kind := .budgetExceeded, message := "conclusion inspection exceeded fuel limit" }]
  let mut issues : Array AuditIssue := #[]
  let nRes ← normalizePremise pol.bannedSubexpr stopConsts e false false
  if nRes.truncated then
    issues := issues.push { kind := .budgetExceeded, message := "normalization fuel/node budget exceeded inside conclusion" }
  for (sym, path) in nRes.hardHits ++ nRes.relHits do
    issues := issues.push {
      kind := .bannedSymbol
      symbol? := some sym
      message := s!"banned symbol `{sym}` inside conclusion ({path})"
    }
  let mut c := nRes.expr
  if let some u ← unfoldVacuousWrapper? pol stopConsts c then
    c := u
  if c.isConstOf ``False then
    return issues.push { kind := .vacuousConclusion, message := "conclusion conjunct is `False`" }
  if c.isConstOf ``True then
    return issues.push { kind := .vacuousConclusion, message := "conclusion conjunct is trivially `True`" }
  if c.isAppOf ``Not then
    if isRootConcl then
      return issues.push { kind := .vacuousConclusion, message := s!"top-level negated conclusion `{← ppExpr c}`" }
    let innerRes ← normalizePremise pol.bannedSubexpr stopConsts c.appArg! false false
    if innerRes.truncated then
      issues := issues.push { kind := .budgetExceeded, message := "normalization budget exceeded inside negated conclusion conjunct" }
    if innerRes.expr.isConstOf ``False || innerRes.expr.isConstOf ``True then
      return issues.push { kind := .vacuousConclusion, message := s!"conclusion conjunct is trivially `{← ppExpr c}`" }
  if isRootConcl && c.isAppOf ``Ne then
    return issues.push { kind := .vacuousConclusion, message := s!"top-level negated conclusion `{← ppExpr c}`" }
  if c.isAppOfArity ``And 2 then
    let lIss ← checkConclusionExpr pol stopConsts outerDataFVars c.appFn!.appArg! false atTopConjunct (fuel - 1)
    let rIss ← checkConclusionExpr pol stopConsts outerDataFVars c.appArg! false atTopConjunct (fuel - 1)
    return issues ++ lIss ++ rIss
  if c.isAppOfArity ``Or 2 then
    let l := c.appFn!.appArg!.consumeMData
    let r := c.appArg!.consumeMData
    if l.isConstOf ``False || r.isConstOf ``False then
      issues := issues.push {
        kind := .vacuousConclusion
        message := "conclusion contains vacuous `∨ False` / `False ∨` disjunct"
      }
    let lIss ← checkConclusionExpr pol stopConsts outerDataFVars l false false (fuel - 1)
    let rIss ← checkConclusionExpr pol stopConsts outerDataFVars r false false (fuel - 1)
    return issues ++ lIss ++ rIss
  if c.isAppOfArity ``Exists 2 then
    let lam := c.appArg!.consumeMData
    if let .lam n ty body bi := lam then
      let tyRes ← normalizePremise pol.bannedSubexpr stopConsts ty false false
      if tyRes.truncated then
        issues := issues.push { kind := .budgetExceeded, message := s!"normalization exceeded budget on existential `{n}`" }
      if isVacuousDomain tyRes.expr then
        issues := issues.push { kind := .vacuousConclusion, message := s!"existential witness `{n}` has vacuous domain `{← ppExpr tyRes.expr}`" }
      let bIss ← withLocalDecl n bi tyRes.expr fun x =>
        checkConclusionExpr pol stopConsts outerDataFVars (body.instantiate1 x) false false (fuel - 1)
      return issues ++ bIss
    return issues
  match c with
  | .forallE n dom body bi =>
    if atTopConjunct && !pol.allowDisconnectedConclForalls && !outerDataFVars.isEmpty &&
       !exprHasAnyFVar outerDataFVars c then
      issues := issues.push {
        kind := .unanchoredConclusion
        message := s!"disconnected universally quantified conclusion conjunct `{← ppExpr c}` references zero outer telescope variables"
      }
    let domRes ← normalizePremise pol.bannedSubexpr stopConsts dom false false
    if domRes.truncated then
      issues := issues.push { kind := .budgetExceeded, message := s!"normalization exceeded budget on conclusion binder `{n}`" }
    for (sym, path) in domRes.hardHits ++ domRes.relHits do
      issues := issues.push {
        kind := .bannedSymbol
        symbol? := some sym
        message := s!"banned symbol `{sym}` in conclusion binder `{n}` ({path})"
      }
    let dom' := domRes.expr
    if dom'.isSort && !dom'.isProp then
      let isSetTh ← isClosedSetTheoryQuant pol stopConsts n dom' body bi
      if !isSetTh && !(pol.allowTypeCarrier && pol.allowConclDomainCarriers) then
        issues := issues.push {
          kind := .forbiddenTypeCarrier
          message := s!"conclusion introduces forbidden `Sort/Type` carrier binder `{n} : {← ppExpr dom'}`"
        }
    else if bi == .instImplicit then
      let head := dom'.getAppFn.constName?.getD .anonymous
      unless pol.allowedInsts.contains head do
        issues := issues.push {
          kind := .unwhitelistedTypeclass
          symbol? := some head
          message := s!"conclusion introduces unwhitelisted typeclass binder `[{n} : {← ppExpr dom'}]` (head `{head}`)"
        }
    else if ← isProp dom' then
      if isVacuousDomain dom' then
        issues := issues.push {
          kind := .vacuousConclusion
          message := s!"conclusion contains vacuous `{← ppExpr dom'}` implication premise `{n}`"
        }
      else
        let head := dom'.getAppFn.constName?.getD (if dom'.isForall then `Forall else .anonymous)
        let allowedStructural := isStructuralConclGuardExpr dom'
        let allowedExplicit := pol.allowedHyps.contains head || pol.allowedConclHyps.contains head
        unless allowedStructural || allowedExplicit do
          let domStr := (← ppExpr dom').pretty 160
          issues := issues.push {
            kind := .unwhitelistedPropHyp
            symbol? := some head
            message := s!"conclusion contains unwhitelisted Prop premise `{n} : {domStr}` (head `{head}`)"
          }
    else if isVacuousDomain dom' then
      issues := issues.push {
        kind := .vacuousConclusion
        message := s!"conclusion universally quantifies over empty domain `{n} : {← ppExpr dom'}`"
      }
    let bodyIss ← withLocalDecl n bi dom' fun x =>
      checkConclusionExpr pol stopConsts outerDataFVars (body.instantiate1 x) false false (fuel - 1)
    return issues ++ bodyIss
  | _ =>
    let hasFalseDisjunct := c.find? fun s =>
      s.isAppOfArity ``Or 2 &&
        (s.appArg!.consumeMData.isConstOf ``False || s.appFn!.appArg!.consumeMData.isConstOf ``False)
    if hasFalseDisjunct.isSome then
      issues := issues.push {
        kind := .vacuousConclusion
        message := "conclusion contains vacuous `∨ False` / `False ∨` disjunct"
      }
    return issues

/-- Check whether `concl` is non-vacuous and free of conjunction-conclusion telescope bypasses
(`P0-2`). Returns all discovered issues (empty iff clean). -/
private def checkConclusionNonVacuous (pol : PremisePolicy) (stopConsts : NameSet)
    (outerDataFVars : FVarIdSet) (concl : Expr) : MetaM (Array AuditIssue) :=
  checkConclusionExpr pol stopConsts outerDataFVars concl true true 128

/-- Search `e` for an occurrence of `anchor` bound to `anchoredFVars` (outer telescope fvars
or existential/let binders whose defining witness/body references `anchoredFVars`), refusing
to count occurrences inside disconnected inner universal quantifications (`P0-2`). -/
private partial def findAnchoredConst (pol : PremisePolicy) (stopConsts : NameSet)
    (anchoredFVars : FVarIdSet) (anchor : Name) (e : Expr) (fuel : Nat := 128) : MetaM Bool := do
  if fuel == 0 then return false
  let nRes ← normalizePremise pol.bannedSubexpr stopConsts e false false
  let c := nRes.expr
  if c.isAppOfArity ``And 2 then
    if ← findAnchoredConst pol stopConsts anchoredFVars anchor c.appFn!.appArg! (fuel - 1) then
      return true
    return ← findAnchoredConst pol stopConsts anchoredFVars anchor c.appArg! (fuel - 1)
  if c.isAppOfArity ``Or 2 then
    if ← findAnchoredConst pol stopConsts anchoredFVars anchor c.appFn!.appArg! (fuel - 1) then
      return true
    return ← findAnchoredConst pol stopConsts anchoredFVars anchor c.appArg! (fuel - 1)
  if c.isAppOfArity ``Exists 2 then
    if let .lam n ty body bi := c.appArg!.consumeMData then
      let tyRes ← normalizePremise pol.bannedSubexpr stopConsts ty false false
      let ty' := tyRes.expr
      if ty'.getUsedConstants.contains anchor && exprHasAnyFVar anchoredFVars ty' then
        return true
      return ← withLocalDecl n bi ty' fun x => do
        let b := body.instantiate1 x
        let anchored' := if exprHasAnyFVar anchoredFVars ty' || exprHasAnyFVar anchoredFVars b
          then anchoredFVars.insert x.fvarId! else anchoredFVars
        findAnchoredConst pol stopConsts anchored' anchor b (fuel - 1)
    return false
  match c with
  | .forallE n dom body bi =>
    -- A disconnected universal conjunct with zero outer telescope fvars NEVER satisfies an anchor!
    unless exprHasAnyFVar anchoredFVars c do
      return false
    let domRes ← normalizePremise pol.bannedSubexpr stopConsts dom false false
    let dom' := domRes.expr
    if dom'.getUsedConstants.contains anchor && exprHasAnyFVar anchoredFVars dom' then
      return true
    return ← withLocalDecl n bi dom' fun x =>
      findAnchoredConst pol stopConsts anchoredFVars anchor (body.instantiate1 x) (fuel - 1)
  | _ =>
    if c.getUsedConstants.contains anchor && exprHasAnyFVar anchoredFVars c then
      return true
    return false

/-- Verify every `pol.requiredAnchors` constant appears in `concl` bound to outer telescope
variables (`P0-2`), never solely inside disconnected free inner universally quantified props. -/
private def checkRequiredAnchors (pol : PremisePolicy) (stopConsts : NameSet)
    (outerDataFVars : FVarIdSet) (concl : Expr) : MetaM (Array AuditIssue) := do
  let mut issues : Array AuditIssue := #[]
  for anchor in pol.requiredAnchors do
    unless ← findAnchoredConst pol stopConsts outerDataFVars anchor concl do
      issues := issues.push {
        kind := .unanchoredConclusion
        symbol? := some anchor
        message := s!"required anchor `{anchor}` does not appear bound to outer telescope variables in conclusion"
      }
  return issues

/-- Check whether `e` is a genuine positive acceptance equation `pol.verifyFn ... = rhs`
matching `pol.returnShape` (and optionally enforcing `pol.pinnedArgs`). -/
private def checkAcceptanceEqAtom (pol : PremisePolicy) (stopConsts : NameSet)
    (e : Expr) (enforcePins : Bool) : MetaM (Option String) := do
  unless e.isAppOfArity ``Eq 3 do
    return some s!"non-vacuity witness body is not an equality `verifyFn ... = ...`, got `{← ppExpr e}`"
  let lhsRes ← normalizePremise pol.bannedSubexpr stopConsts e.appFn!.appArg! false
  let rhsRes ← normalizePremise pol.bannedSubexpr stopConsts e.appArg! false
  if lhsRes.truncated || rhsRes.truncated then
    return some "normalization fuel/node budget exceeded in non-vacuity witness"
  let lhs := lhsRes.expr
  let rhs := rhsRes.expr
  unless lhs.getAppFn.isConstOf pol.verifyFn do
    return some s!"non-vacuity witness LHS head is not `{pol.verifyFn}`, got `{← ppExpr lhs}`"
  if enforcePins then
    let args := lhs.getAppArgs
    for pin in pol.pinnedArgs do
      unless pin.argIndex < args.size do
        return some s!"non-vacuity witness pinned arg {pin.argIndex} out of bounds"
      let aRes ← normalizePremise pol.bannedSubexpr stopConsts args[pin.argIndex]! false
      if aRes.truncated then
        return some s!"normalization budget exceeded on non-vacuity witness pinned arg {pin.argIndex}"
      let a := aRes.expr
      if a.hasFVar then
        return some s!"non-vacuity witness pinned arg {pin.argIndex} is not closed: `{← ppExpr a}`"
      let okPin ← pin.allowedConsts.anyM fun pk => do
        try isDefEq a (← mkConstWithFreshMVarLevels pk) catch _ => pure false
      unless okPin do
        return some s!"non-vacuity witness pinned arg {pin.argIndex} disagrees with pinnedKeyConsts"
  let rhsOk := match pol.returnShape with
    | .boolTrue => rhs.isConstOf ``Bool.true
    | .exceptOk => rhs.isAppOfArity ``Except.ok 3
    | .exceptOkSigma2 => rhs.isAppOfArity ``Except.ok 3 && rhs.appArg!.consumeMData.isAppOfArity ``Sigma.mk 4
    | .optionSome => rhs.isAppOfArity ``Option.some 2
    | .ioExceptOkProdDone =>
      rhs.isAppOfArity ``EST.Out.ok 5 &&
        let exc := rhs.getAppArgs[3]!.consumeMData
        exc.isAppOfArity ``Except.ok 3 &&
          let pr := exc.appArg!.consumeMData
          pr.isAppOfArity ``Prod.mk 4 &&
            pr.appArg!.consumeMData.isAppOfArity `Ix.CompileM.Finalization.done 2
  unless rhsOk do
    return some s!"non-vacuity witness RHS `{← ppExpr rhs}` does not match accepting `{repr pol.returnShape}` (rejects negative-only `false`/`error`/`none` witnesses)"
  return none

/-- Verify a `positiveAccept` non-vacuity witness body after unpacking top-level existentials. -/
private partial def checkPositiveAcceptBody (pol : PremisePolicy) (stopConsts : NameSet)
    (e : Expr) (fuel : Nat := 32) : MetaM (Option String) := do
  if fuel == 0 then return some "exceeded existential unfolding depth in positive-accept witness"
  let eRes ← normalizePremise pol.bannedSubexpr stopConsts e true
  if eRes.truncated then return some "normalization budget exceeded in positive-accept witness"
  let e := eRes.expr
  -- Reject any `∀` Prop premise inside the witness (blocks `False → ∃ ...`).
  match e with
  | .forallE n dom body bi =>
    let domRes ← normalizePremise pol.bannedSubexpr stopConsts dom false
    if domRes.truncated then return some "normalization budget exceeded in positive-accept witness binder"
    let dom' := domRes.expr
    if ← isProp dom' then
      return some s!"positive-accept non-vacuity witness carries Prop premise `{n} : {← ppExpr dom'}`"
    return ← withLocalDecl n bi dom' fun x =>
      checkPositiveAcceptBody pol stopConsts (body.instantiate1 x) (fuel - 1)
  | _ => pure ()
  -- Unpack existential `Exists fun x => body`
  if e.isAppOfArity ``Exists 2 then
    let lam := e.appArg!.consumeMData
    if let .lam n ty body bi := lam then
      return ← withLocalDecl n bi ty fun x =>
        checkPositiveAcceptBody pol stopConsts (body.instantiate1 x) (fuel - 1)
    else
      return some s!"non-lambda `Exists` predicate in positive-accept witness: `{← ppExpr e}`"
  -- Allow `And` conjunctions where at least one conjunct is the exact verify acceptance equation.
  if e.isAppOfArity ``And 2 then
    let l ← checkPositiveAcceptBody pol stopConsts e.appFn!.appArg! (fuel - 1)
    if l.isNone then return none
    let r ← checkPositiveAcceptBody pol stopConsts e.appArg! (fuel - 1)
    if r.isNone then return none
    return l
  checkAcceptanceEqAtom pol stopConsts e true

/-- Search a companion non-vacuity witness conclusion (unpacking `Exists` and `And`) for a
genuine positive acceptance equation matching `pol.verifyFn` and `pol.returnShape` (`P1-3`).
Rejects negative-only witnesses (`verifyFn ... = false`, `≠ .ok _`, `= .error _`, `= none`). -/
private partial def checkCompanionAcceptConcl (pol : PremisePolicy) (stopConsts : NameSet)
    (e : Expr) (fuel : Nat := 32) : MetaM (Option String) := do
  if fuel == 0 then return some "exceeded unfolding depth in companion witness conclusion"
  let eRes ← normalizePremise pol.bannedSubexpr stopConsts e false false
  if eRes.truncated then return some "normalization budget exceeded in companion witness conclusion"
  let c := eRes.expr
  if c.isConstOf ``True || c.isConstOf ``False then
    return some s!"companion non-vacuity witness has trivial conclusion `{← ppExpr c}`"
  if c.isAppOf ``Not then
    return some s!"companion non-vacuity witness has negative-only conclusion `{← ppExpr c}` (must exhibit an accepted input)"
  if c.isAppOfArity ``Exists 2 then
    let lam := c.appArg!.consumeMData
    if let .lam n ty body bi := lam then
      return ← withLocalDecl n bi ty fun x =>
        checkCompanionAcceptConcl pol stopConsts (body.instantiate1 x) (fuel - 1)
    else
      return some s!"non-lambda `Exists` predicate in companion witness: `{← ppExpr c}`"
  if c.isAppOfArity ``And 2 then
    let l ← checkCompanionAcceptConcl pol stopConsts c.appFn!.appArg! (fuel - 1)
    if l.isNone then return none
    let r ← checkCompanionAcceptConcl pol stopConsts c.appArg! (fuel - 1)
    if r.isNone then return none
    return l
  checkAcceptanceEqAtom pol stopConsts c false

/-- Verify a `companionTheorem` non-vacuity witness (`P1-3` hardened):
- Zero `False` premises;
- Zero implication premises mentioning `pol.verifyFn` (rejects `verifyFn ... = .ok b → ...`);
- Genuine positive acceptance conclusion (`verifyFn ... = .ok _`, `= true`, `= some _`, or
  `∃ ..., verifyFn ... = .ok _ ∧ ...`), rejecting negative-only `verifyFn ... = false` / `≠ .ok _`. -/
private partial def checkCompanionNonVacType (pol : PremisePolicy) (stopConsts : NameSet)
    (e : Expr) (fuel : Nat := 32) : MetaM (Option String) := do
  if fuel == 0 then return some "exceeded unfolding depth in companion non-vacuity witness"
  let eRes ← normalizePremise pol.bannedSubexpr stopConsts e true
  if eRes.truncated then return some "normalization budget exceeded in companion non-vacuity witness"
  let e := eRes.expr
  match e with
  | .forallE n dom body bi =>
    let domRes ← normalizePremise pol.bannedSubexpr stopConsts dom false
    if domRes.truncated then return some "normalization budget exceeded in companion witness binder"
    let dom' := domRes.expr
    if isVacuousDomain dom' then
      return some s!"companion non-vacuity witness has vacuous `{← ppExpr dom'}` premise `{n}`"
    if ← isProp dom' then
      if dom.getUsedConstants.contains pol.verifyFn || dom'.getUsedConstants.contains pol.verifyFn then
        return some s!"companion non-vacuity witness has conditional implication premise `{n}` mentioning `{pol.verifyFn}` (must exhibit a positive accepted input, not `verifyFn ... = .ok _ → ...`)"
    return ← withLocalDecl n bi dom' fun x =>
      checkCompanionNonVacType pol stopConsts (body.instantiate1 x) (fuel - 1)
  | concl =>
    checkCompanionAcceptConcl pol stopConsts concl (fuel - 1)

/-- Minimal structural check for `.pendingPositiveWitness`: ensures no `False` premise and
non-trivial conclusion while the policy explicitly discloses that a concrete positive
accepting input witness is not yet constructed in-kernel. -/
private partial def checkPendingNonVacType (pol : PremisePolicy) (stopConsts : NameSet)
    (e : Expr) (fuel : Nat := 32) : MetaM (Option String) := do
  if fuel == 0 then return some "exceeded unfolding depth in pending non-vacuity witness"
  let eRes ← normalizePremise pol.bannedSubexpr stopConsts e true
  if eRes.truncated then return some "normalization budget exceeded in pending non-vacuity witness"
  let e := eRes.expr
  match e with
  | .forallE n dom body bi =>
    let domRes ← normalizePremise pol.bannedSubexpr stopConsts dom false
    if domRes.truncated then return some "normalization budget exceeded in pending witness binder"
    let dom' := domRes.expr
    if isVacuousDomain dom' then
      return some s!"pending non-vacuity witness has vacuous `{← ppExpr dom'}` premise `{n}`"
    return ← withLocalDecl n bi dom' fun x =>
      checkPendingNonVacType pol stopConsts (body.instantiate1 x) (fuel - 1)
  | concl =>
    let cRes ← normalizePremise pol.bannedSubexpr stopConsts concl false
    if cRes.truncated then return some "normalization budget exceeded in pending witness conclusion"
    if cRes.expr.isConstOf ``True || cRes.expr.isConstOf ``False then
      return some s!"pending non-vacuity witness has trivial conclusion `{← ppExpr cRes.expr}`"
    return none

/-- Audit the companion non-vacuity witness `pol.requireNonVac` (existence, `.thmInfo`,
standard axioms, zero banned symbols, and witness type shape). -/
private def checkNonVacWitness (pol : PremisePolicy) (stopConsts : NameSet)
    (axCache : Ix.Kernel.Audit.Cache) :
    MetaM (Array AuditIssue × Option String × Ix.Kernel.Audit.Cache) := do
  let env ← getEnv
  let mut issues : Array AuditIssue := #[]
  let mut cache := axCache
  let pendingNote? : Option String := match pol.nonVacKind with
    | .pendingPositiveWitness reason => some reason
    | _ => none
  if pol.requireNonVac == .anonymous then
    return (#[{ kind := .missingNonVacWitness
                message := s!"policy `{pol.id}` does not declare a companion `requireNonVac` witness" }], pendingNote?, cache)
  let some ci := env.find? pol.requireNonVac
    | return (#[{ kind := .missingNonVacWitness
                  symbol? := some pol.requireNonVac
                  message := s!"missing companion non-vacuity witness `{pol.requireNonVac}`" }], pendingNote?, cache)
  let .thmInfo info := ci
    | return (#[{ kind := .invalidNonVacWitness
                  symbol? := some pol.requireNonVac
                  message := s!"companion non-vacuity witness `{pol.requireNonVac}` is not a theorem" }], pendingNote?, cache)
  -- Check axioms of the companion non-vacuity witness.
  match Ix.Kernel.Audit.collectCached env pol.requireNonVac cache with
  | .error e =>
    issues := issues.push {
      kind := .nonStandardAxiom
      symbol? := some pol.requireNonVac
      message := s!"axiom audit failed on non-vacuity witness `{pol.requireNonVac}`: {e}"
    }
  | .ok (st, cache') =>
    cache := cache'
    let extraAx := st.axioms.filter (!Ix.Kernel.Audit.logicalAxioms.contains ·)
    if !extraAx.isEmpty then
      issues := issues.push {
        kind := .nonStandardAxiom
        symbol? := some pol.requireNonVac
        message := s!"non-vacuity witness `{pol.requireNonVac}` depends on non-standard axioms: {extraAx}"
      }
    if !st.origins.isEmpty then
      issues := issues.push {
        kind := .bannedSymbol
        symbol? := some ``sorryAx
        message := s!"non-vacuity witness `{pol.requireNonVac}` reaches `sorryAx` via {st.origins}"
      }
    for n in st.names do
      if isHardBannedName n then
        issues := issues.push {
          kind := .bannedSymbol
          symbol? := some n
          message := s!"non-vacuity witness `{pol.requireNonVac}` proof closure references hard-banned `{n}`"
        }
  -- Check banned symbols in witness type (fail-closed on budget truncation!).
  let scanRes := scanBannedInExpr env pol.bannedSubexpr info.type
  if scanRes.truncated then
    issues := issues.push {
      kind := .budgetExceeded
      symbol? := some pol.requireNonVac
      message := s!"banned-symbol scan hit maxNodes on non-vacuity witness `{pol.requireNonVac}`"
    }
  for (sym, path) in scanRes.hardHits ++ scanRes.relHits do
    issues := issues.push {
      kind := .bannedSymbol
      symbol? := some sym
      message := s!"non-vacuity witness `{pol.requireNonVac}` type references banned symbol `{sym}` ({path})"
    }
  -- Check witness type shape.
  match pol.nonVacKind with
  | .positiveAccept =>
    if let some err ← checkPositiveAcceptBody pol stopConsts info.type then
      issues := issues.push {
        kind := .invalidNonVacWitness
        symbol? := some pol.requireNonVac
        message := s!"{pol.requireNonVac}: {err}"
      }
  | .companionTheorem =>
    unless info.type.getUsedConstants.contains pol.verifyFn do
      issues := issues.push {
        kind := .invalidNonVacWitness
        symbol? := some pol.requireNonVac
        message := s!"companion non-vacuity witness `{pol.requireNonVac}` does not reference verifier `{pol.verifyFn}`"
      }
    if let some err ← checkCompanionNonVacType pol stopConsts info.type then
      issues := issues.push {
        kind := .invalidNonVacWitness
        symbol? := some pol.requireNonVac
        message := s!"{pol.requireNonVac}: {err}"
      }
  | .pendingPositiveWitness reason =>
    if reason.trimAscii.isEmpty then
      issues := issues.push {
        kind := .invalidNonVacWitness
        symbol? := some pol.requireNonVac
        message := s!"pendingPositiveWitness on `{pol.id}` must provide a non-empty reason"
      }
    unless info.type.getUsedConstants.contains pol.verifyFn do
      issues := issues.push {
        kind := .invalidNonVacWitness
        symbol? := some pol.requireNonVac
        message := s!"pending non-vacuity witness `{pol.requireNonVac}` does not reference verifier `{pol.verifyFn}`"
      }
    if let some err ← checkPendingNonVacType pol stopConsts info.type then
      issues := issues.push {
        kind := .invalidNonVacWitness
        symbol? := some pol.requireNonVac
        message := s!"{pol.requireNonVac}: {err}"
      }
  return (issues, pendingNote?, cache)

/-! ## Section 7: Full Telescope Walk & Core Auditor Engine -/

private structure WalkState where
  carrierCount : Nat := 0
  dataFVars : FVarIdSet := {}
  extraDataBinders : Array (Name × String) := #[]
  extraPropHyps : Array (Name × String) := #[]
  verMatch : Option (FVarIdSet × Array FVarId × Array FVarId) := none
  hardBannedHits : Array (Name × String) := #[]
  releaseBannedHits : Array (Name × String) := #[]
  issues : Array AuditIssue := #[]

private def recordScan (label : String) (res : BannedScanResult) (st : WalkState) : WalkState :=
  let st' := { st with
    hardBannedHits := st.hardBannedHits ++ res.hardHits
    releaseBannedHits := st.releaseBannedHits ++ res.relHits }
  if res.truncated then
    { st' with issues := st'.issues.push {
        kind := .budgetExceeded
        message := s!"banned-symbol scan hit maxNodes while auditing {label}" } }
  else st'

private def recordNorm (label : String) (res : NormResult) (st : WalkState) : WalkState :=
  let st' := { st with
    hardBannedHits := st.hardBannedHits ++ res.hardHits
    releaseBannedHits := st.releaseBannedHits ++ res.relHits }
  if res.truncated then
    { st' with issues := st'.issues.push {
        kind := .budgetExceeded
        message := s!"normalization fuel/node budget exceeded while auditing {label}" } }
  else st'

private partial def walkTelescope (pol : PremisePolicy) (stopConsts : NameSet)
    (ty : Expr) (fuel : Nat := 256) : StateT WalkState MetaM Expr := do
  if fuel == 0 then
    modify fun st => { st with
      issues := st.issues.push { kind := .budgetExceeded, message := "telescope unfolding exceeded fuel" } }
    return ty
  let tyRes ← normalizePremise pol.bannedSubexpr stopConsts ty true
  modify (recordNorm "telescope head" tyRes)
  match tyRes.expr with
  | .forallE n dom body bi =>
    let env ← getEnv
    -- Scan raw `dom` BEFORE unfolding so banned definitions are always caught by name!
    modify (recordScan s!"binder `{n}` (raw)" (scanBannedInExpr env pol.bannedSubexpr dom))
    let domRes ← normalizePremise pol.bannedSubexpr stopConsts dom false
    modify (recordNorm s!"binder `{n}`" domRes)
    let dom' := domRes.expr
    modify (recordScan s!"binder `{n}` (normalized)" (scanBannedInExpr env pol.bannedSubexpr dom'))
    withLocalDecl n bi dom' fun x => do
      let fid := x.fvarId!
      if dom'.isSort && !dom'.isProp then
        modify fun st => { st with carrierCount := st.carrierCount + 1 }
      else if bi == .instImplicit then
        let head := dom'.getAppFn.constName?.getD .anonymous
        unless pol.allowedInsts.contains head do
          let domStr := (← ppExpr dom').pretty 120
          modify fun st => { st with
            issues := st.issues.push {
              kind := .unwhitelistedTypeclass
              symbol? := some head
              message := s!"unwhitelisted typeclass binder `[{n} : {domStr}]` (head `{head}`)"
            } }
      else if ← isProp dom' then
        let dataFVars := (← get).dataFVars
        match ← checkStrictVerifyEq pol stopConsts dom' dataFVars with
        | .matched seenInputs outFVars mustUseOutFVars =>
          let st ← get
          if st.verMatch.isSome then
            modify fun s => { s with
              issues := s.issues.push {
                kind := .duplicateVerifyEq
                symbol? := some pol.verifyFn
                message := s!"duplicate strict `{pol.verifyFn}` acceptance equation `{n}`"
              } }
          else
            modify fun s => { s with verMatch := some (seenInputs, outFVars, mustUseOutFVars) }
        | .invalid iss =>
          modify fun s => { s with issues := s.issues.push iss }
        | .notVerifyEq =>
          let head := dom'.getAppFn.constName?.getD (if dom'.isForall then `Forall else .anonymous)
          unless pol.allowedHyps.contains head do
            let domStr := (← ppExpr dom').pretty 160
            modify fun s => { s with
              extraPropHyps := s.extraPropHyps.push (head, s!"{n} : {domStr}") }
      else
        let dataFVars := (← get).dataFVars
        if ← isAllowedDataType pol stopConsts dataFVars dom' then
          modify fun s => { s with dataFVars := s.dataFVars.insert fid }
        else
          let domStr := (← ppExpr dom').pretty 140
          modify fun s => { s with
            extraDataBinders := s.extraDataBinders.push (n, domStr) }
      walkTelescope pol stopConsts (body.instantiate1 x) (fuel - 1)
  | concl =>
    let env ← getEnv
    modify (recordScan "conclusion" (scanBannedInExpr env pol.bannedSubexpr concl))
    -- Audit conclusion inside the active local context (`P0-2` bypass lock + anchor binding)!
    let outerDataFVars := (← get).dataFVars
    let conclIssues ← checkConclusionNonVacuous pol stopConsts outerDataFVars concl
    let anchorIssues ← checkRequiredAnchors pol stopConsts outerDataFVars concl
    modify fun s => { s with issues := s.issues ++ conclIssues ++ anchorIssues }
    return concl

/-- Build the `NameSet` of constants that `normalizePremise` must NOT unfold. -/
private def buildStopConsts (pol : PremisePolicy) : NameSet := Id.run do
  let mut s : NameSet := {}
  s := s.insert pol.verifyFn
  for c in #[``Eq, ``Ne, ``Membership.mem, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge] do
    s := s.insert c
  for c in pol.allowedDataTypes do s := s.insert c
  for c in pol.allowedInsts do s := s.insert c
  for c in pol.allowedHyps do s := s.insert c
  for c in pol.allowedConclHyps do s := s.insert c
  for c in pol.requiredAnchors do s := s.insert c
  for p in pol.pinnedArgs do
    for c in p.allowedConsts do s := s.insert c
  for c in globalBannedSymbols ++ pol.bannedSubexpr do s := s.insert c
  return s

/-- Audit a theorem's `Expr` directly (used both for real declarations and programmatic
synthetic-`Expr` negative controls such as injected `sorryAx`/`Lean.ofReduceBool`). -/
def auditExprWithPolicy (mode : AuditMode) (pol : PremisePolicy) (thmType : Expr)
    (thmAxioms : Array Name) (proofClosureNames : Array Name) (sorryOrigins : Array Name)
    (axCache : Ix.Kernel.Audit.Cache) (checkNonVacAndPins : Bool := true) :
    MetaM (CapstoneAuditReport × Ix.Kernel.Audit.Cache) := do
  let env ← getEnv
  let stopConsts := buildStopConsts pol
  let (concl, wst) ← (walkTelescope pol stopConsts thmType).run {}
  let mut issues := wst.issues
  let mut ratchetNotes : Array String := #[]
  let mut cache := axCache

  -- 1. Hard-banned symbols (NEVER waived in any mode!).
  let mut seenHard : Std.HashSet Name := {}
  for (sym, path) in wst.hardBannedHits do
    if !seenHard.contains sym then
      seenHard := seenHard.insert sym
      issues := issues.push {
        kind := .bannedSymbol
        symbol? := some sym
        message := s!"hard-banned symbol `{sym}` in statement ({path})"
      }
  if !sorryOrigins.isEmpty then
    issues := issues.push {
      kind := .bannedSymbol
      symbol? := some ``sorryAx
      message := s!"proof reaches `sorryAx` directly from {sorryOrigins}"
    }
  for n in proofClosureNames do
    if isHardBannedName n && !seenHard.contains n then
      seenHard := seenHard.insert n
      issues := issues.push {
        kind := .bannedSymbol
        symbol? := some n
        message := s!"hard-banned symbol `{n}` in transitive proof closure"
      }

  -- 2. Standard axiom check (strictly `⊆ [propext, Classical.choice, Quot.sound]`).
  let extraAxioms := thmAxioms.filter (!Ix.Kernel.Audit.logicalAxioms.contains ·)
  if !extraAxioms.isEmpty then
    issues := issues.push {
      kind := .nonStandardAxiom
      symbol? := extraAxioms[0]?
      message := s!"non-standard axioms beyond [propext, Classical.choice, Quot.sound]: {extraAxioms}"
    }

  -- 3. Strict verifier equation + 1-to-1 bijection `dataFVars == seenInputs ∪ outSet` + output use.
  let mut seenInputCount : Nat := 0
  let mut outputCount : Nat := 0
  let mut uncoveredDataCount : Nat := 0
  match wst.verMatch with
  | none =>
    unless issues.any (fun i => i.kind == .invalidVerifyEq || i.kind == .unpinnedVerifyArg) do
      issues := issues.push {
        kind := .missingVerifyEq
        symbol? := some pol.verifyFn
        message := s!"missing strict `{pol.verifyFn}` acceptance premise"
      }
  | some (seenInputs, outFVars, mustUseOutFVars) =>
    seenInputCount := seenInputs.size
    outputCount := outFVars.size
    let mut covered := seenInputs
    for o in outFVars do
      covered := covered.insert o
    for fid in wst.dataFVars.toList do
      unless covered.contains fid do
        uncoveredDataCount := uncoveredDataCount + 1
    for o in mustUseOutFVars do
      unless concl.containsFVar o do
        issues := issues.push {
          kind := .unusedOutputInConclusion
          symbol? := some pol.verifyFn
          message := s!"verified output fvar of `{pol.verifyFn}` is unused in conclusion"
        }

  -- 4. Pinned constants reachable in `verifyFn`'s definitional closure.
  if checkNonVacAndPins && !pol.pinnedBodyConsts.isEmpty then
    let reach := definitionalReachable env pol.verifyFn
    for pc in pol.pinnedBodyConsts do
      unless reach.contains pc do
        issues := issues.push {
          kind := .missingPinnedBodyConst
          symbol? := some pc
          message := s!"pinned constant `{pc}` is not referenced in definitional closure of `{pol.verifyFn}`"
        }

  -- 5. Conclusion non-vacuity, conjunction-conclusion bypass lock (`P0-2`), and anchor binding
  --    are checked inside `walkTelescope` while all outer local fvars are still in scope!

  -- 6. Companion `requireNonVac` witness & `ClosureManifest.sha256Hex` spec pins.
  let mut specPinsChecked : Nat := 0
  let mut nonVacPendingNote? : Option String := none
  if checkNonVacAndPins then
    let (nvIssues, pendingNote?, cache') ← checkNonVacWitness pol stopConsts cache
    cache := cache'
    nonVacPendingNote? := pendingNote?
    issues := issues ++ nvIssues
    for pin in pol.specHashPins do
      specPinsChecked := specPinsChecked + 1
      match computeDeclSpecSha256 env pin.declName with
      | .error e =>
        issues := issues.push {
          kind := .specHashMismatch
          symbol? := some pin.declName
          message := s!"spec hash pin failed on `{pin.declName}`: {e}"
        }
      | .ok actual =>
        if actual != pin.expectedSha256 then
          issues := issues.push {
            kind := .specHashMismatch
            symbol? := some pin.declName
            message := s!"spec SHA-256 mismatch for `{pin.declName}`: got {actual}, expected {pin.expectedSha256}"
          }

  -- 7. Apply phase ratchet (`strictProved` vs `baselineRatchet` under `baseline` vs `strictRelease`).
  let useRatchet := match mode, pol.phase with
    | .baseline, .baselineRatchet .. => true
    | _, _ => false

  let (expPendingSyms, expExtraData, expExtraProps, allowExtraCarriers, ratchetNote) :=
    match pol.phase with
    | .baselineRatchet ps ed ep ac note => (ps, ed, ep, ac, note)
    | _ => (#[], 0, #[], false, "")

  -- 7a. Type carrier count.
  if !pol.allowTypeCarrier && wst.carrierCount > 0 then
    issues := issues.push {
      kind := .forbiddenTypeCarrier
      message := s!"theorem introduces {wst.carrierCount} `Sort/Type` carrier binder(s), but `allowTypeCarrier = false`"
    }
  else if pol.allowTypeCarrier && wst.carrierCount > 1 then
    if useRatchet && allowExtraCarriers then
      ratchetNotes := ratchetNotes.push s!"baseline carrier binders: {wst.carrierCount} (ratcheted for Wave 5B.2)"
    else
      issues := issues.push {
        kind := .multipleTypeCarriers
        message := s!"theorem introduces {wst.carrierCount} `Sort/Type` carrier binders (at most 1 allowed)"
      }

  -- 7b. Release-banned symbols.
  let mut seenRel : Std.HashSet Name := {}
  let mut trackedRel : Array Name := #[]
  for (sym, path) in wst.releaseBannedHits do
    if !seenRel.contains sym then
      seenRel := seenRel.insert sym
      if useRatchet && expPendingSyms.contains sym then
        trackedRel := trackedRel.push sym
      else
        issues := issues.push {
          kind := .bannedSymbol
          symbol? := some sym
          message := s!"release-banned symbol `{sym}` in statement ({path})"
        }
  if !trackedRel.isEmpty then
    ratchetNotes := ratchetNotes.push
      s!"baseline tracked release-banned symbol(s) awaiting Wave 5B.2 closure: {trackedRel}"

  -- 7c. Extra (unwhitelisted or uncovered) data binders.
  let totalExtraData := wst.extraDataBinders.size + uncoveredDataCount
  if totalExtraData > 0 then
    if useRatchet && totalExtraData ≤ expExtraData then
      ratchetNotes := ratchetNotes.push
        s!"baseline extra/uncovered data binders: {totalExtraData}/{expExtraData} (unwhitelisted={wst.extraDataBinders.size}, uncovered={uncoveredDataCount})"
    else
      if !wst.extraDataBinders.isEmpty then
        for (bn, bty) in wst.extraDataBinders do
          issues := issues.push {
            kind := .forbiddenDataBinder
            symbol? := some bn
            message := s!"forbidden/unwhitelisted data binder `{bn} : {bty}`"
          }
      if uncoveredDataCount > 0 then
        issues := issues.push {
          kind := .dataBijectionMismatch
          symbol? := some pol.verifyFn
          message := s!"data-binder bijection failed: {uncoveredDataCount} whitelisted data binder(s) not covered by `{pol.verifyFn}` inputs ∪ outputs (data={wst.dataFVars.size}, in={seenInputCount}, out={outputCount})"
        }

  -- 7d. Extra (unwhitelisted) Prop hypotheses.
  let mut trackedProps : Array Name := #[]
  for (head, desc) in wst.extraPropHyps do
    if useRatchet && expExtraProps.contains head then
      trackedProps := trackedProps.push head
    else
      issues := issues.push {
        kind := .unwhitelistedPropHyp
        symbol? := some head
        message := s!"unwhitelisted Prop premise `{desc}` (head `{head}`)"
      }
  if !trackedProps.isEmpty then
    ratchetNotes := ratchetNotes.push
      s!"baseline tracked Prop hypotheses ({trackedProps.size}): {trackedProps}"
  if useRatchet && !ratchetNote.isEmpty then
    ratchetNotes := ratchetNotes.push ratchetNote

  let status : CapstoneStatus :=
    if !issues.isEmpty then .failed
    else if useRatchet then .passedBaselineRatchet
    else .passedStrict

  return ({
    id := pol.id
    thmName := pol.thmName
    verifyFn := pol.verifyFn
    status
    dataBinderCount := wst.dataFVars.size + wst.extraDataBinders.size
    seenInputCount
    outputCount
    axioms := thmAxioms.qsort Name.lt
    specPinsChecked
    nonVacWitness := pol.requireNonVac
    nonVacPendingNote?
    ratchetNotes
    issues
  }, cache)

/-- Audit one registered `PremisePolicy` against the current `MetaM` environment. -/
def auditCapstone (mode : AuditMode) (pol : PremisePolicy)
    (axCache : Ix.Kernel.Audit.Cache := {}) :
    MetaM (CapstoneAuditReport × Ix.Kernel.Audit.Cache) := do
  -- Planned future Wave 5B.2 / Wave 5D `IxNN` slots.
  if let .plannedSlot wave note := pol.phase then
    let st : CapstoneStatus := match mode with
      | .baseline => .planned
      | .strictRelease => .failed
    let iss : Array AuditIssue := match mode with
      | .baseline => #[]
      | .strictRelease => #[{
          kind := .plannedSlotUnimplemented
          symbol? := some pol.thmName
          message := s!"planned {wave} capstone `{pol.thmName}` not yet implemented ({note})"
        }]
    return ({
      id := pol.id
      thmName := pol.thmName
      verifyFn := pol.verifyFn
      status := st
      ratchetNotes := #[s!"planned for {wave}: {note}"]
      issues := iss
    }, axCache)

  let env ← getEnv
  let some ci := env.find? pol.thmName
    | return ({
        id := pol.id
        thmName := pol.thmName
        verifyFn := pol.verifyFn
        status := .failed
        issues := #[{
          kind := .missingTheorem
          symbol? := some pol.thmName
          message := s!"missing registered capstone theorem `{pol.thmName}`"
        }]
      }, axCache)
  let .thmInfo info := ci
    | return ({
        id := pol.id
        thmName := pol.thmName
        verifyFn := pol.verifyFn
        status := .failed
        issues := #[{
          kind := .notATheorem
          symbol? := some pol.thmName
          message := s!"registered capstone `{pol.thmName}` is not a `.thmInfo`"
        }]
      }, axCache)
  let (axList, proofNames, sorryOrigins, cache) ←
    match Ix.Kernel.Audit.collectCached env pol.thmName axCache with
    | .ok (st, cache') => pure (st.axioms, st.names, st.origins, cache')
    | .error e =>
      return ({
        id := pol.id
        thmName := pol.thmName
        verifyFn := pol.verifyFn
        status := .failed
        issues := #[{
          kind := .nonStandardAxiom
          symbol? := some pol.thmName
          message := s!"axiom collection error on `{pol.thmName}`: {e}"
        }]
      }, axCache)
  auditExprWithPolicy mode pol info.type axList proofNames sorryOrigins cache true

/-- Audit a full array of policies, sharing a single `Ix.Kernel.Audit.Cache` for speed. -/
def auditPolicies (mode : AuditMode) (policies : Array PremisePolicy) :
    MetaM SuiteSummary := do
  let mut cache : Ix.Kernel.Audit.Cache := {}
  let mut reports : Array CapstoneAuditReport := Array.mkEmpty policies.size
  for pol in policies do
    let (rep, cache') ← auditCapstone mode pol cache
    cache := cache'
    reports := reports.push rep
  return { mode, reports }

/-- Command-level entry point for compile-time `#guard` / `run_cmd` enforcement inside Lean
modules: throws an elaboration error if `pol` fails under `mode`. -/
def checkCapstoneCmd (mode : AuditMode) (pol : PremisePolicy) : CommandElabM Unit :=
  liftTermElabM do
    let (rep, _) ← auditCapstone mode pol
    unless rep.ok do
      throwError m!"E2EStatementLock [{pol.id}] FAILED:\n{rep.render true}"

/-- Execute a `MetaM` computation against an imported `Environment` inside `IO`. -/
def runMetaInEnv {α : Type} (env : Environment) (action : MetaM α) : IO α := do
  let ctx : Core.Context := {
    fileName := "<e2e-statement-lock>"
    fileMap := default
    maxHeartbeats := 0
  }
  let (res, _) ← (action.run' {} {}).toIO ctx { env }
  return res

end Ix.Audit.E2ELock
