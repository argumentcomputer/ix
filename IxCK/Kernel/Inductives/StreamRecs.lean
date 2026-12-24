module

public import IxCK.Kernel.Inductives.GenRec

@[expose] public section

/-!
# Stream recursors against generated ones (`StreamRecs` — Gate G1, G6 & `#645`)

Combines:
* **Upstream `#645`** (`4b413316a:ConLeche/Kernel/Inductives/StreamRecs.lean:35-42, 162-188`):
  checks every stream recursor record and every rule RHS in the **rule-less bare
  environment `consBlockRecsBare`** (`feR`), so no ι-step of the block's own
  recursors can fire during comparison — blocking circular self-referential rules
  such as `MColor` (`fun m r b => Color.rec m r b Color.r`).
* **Gate G1 & `StreamRecs.lean:206-295` (`streamKCheck`)**:
  pins rule count, constructor name, field count, and `k` flag on every stream
  recursor rule (with auxiliary recursor `k = false`).
* **Gate G6**:
  checks stream recursor types (already defeq-checked in `genRecCheck`) and rules
  against the generated ones in `feR` (syntactic fast-path modulo `resetMeta` +
  Géran `Level.isEquiv`, plus bare-environment `ruleAgree` closing `MColor`).
-/

namespace Ix.Kernel

section Checks

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

/-- Check every rule of a stream recursor has the exact constructor name and
field count of its class's constructors in order (Gate G1). -/
def streamRulesShape (recName : Key md) :
    List (RecRule md) → List (ConstantVal md × Nat) → m Unit
  | [], [] => pure ()
  | r :: rs, c :: cs => do
    unless r.ctor == c.1.name && r.nfields == c.2 do
      throw (.invalid msg!"the recursor {recName}'s rule for {r.ctor} does not match the \
        generated constructor {c.1.name} ({c.2} fields)")
    streamRulesShape recName rs cs
  | _, _ =>
    throw (.invalid msg!"the recursor {recName} carries the wrong number of rules")

/-- Check that a stream rule binds `rP + r.nfields` syntactic lambdas (`ruleBinds`). -/
def streamRuleBinds (recName : Key md) (rP : Nat) (r : RecRule md) : m Unit := do
  unless (r.rhs.stripLams (rP + r.nfields)).isSome do
    throw (.invalid msg!"the recursor {recName}'s rule for {r.ctor} does not bind \
      {rP + r.nfields} arguments")

/-- Check a single stream rule RHS `s` against generated RHS `g` in the **rule-less**
bare environment `feR` (`#645` bare-rec guard blocking `MColor`). -/
def streamRuleAgree (ops : (CheckerOps md) m) (feR : FEnv md) (recName ctorName : Key md)
    (lps : List LevelParam) (s g : Expr md) : m Unit := do
  -- Fast path: syntactically identical modulo binder metadata and Géran level equivalence
  if exprEqGeran s g then
    pure ()
  else do
    unless s.looseBVarsBounded 0 && !s.hasFvar do
      throw (.invalid msg!"the recursor {recName}'s rule for {ctorName} is not closed")
    unless s.allLevelParamsDefined lps do
      throw (.invalid msg!"undeclared universe parameter in rule {ctorName} of {recName}")
    let sA ← ops.annotate feR.env 0 s
    unless sA.allLevelParamsDefined lps do
      throw (.invalid msg!"undeclared universe parameter in annotated rule {ctorName} of {recName}")
    unless sA.constsResolveF feR do
      throw (unresolvedConstsError msg!"rule {ctorName} of {recName}" sA)
    let st ← ops.inferType feR.env 0 sA
    let gt ← ops.inferType feR.env 0 g
    unless ← ops.isDefEq feR.env 0 st gt do
      throw (.invalid msg!"the type of rule {ctorName} of {recName} does not match the generated one")
    -- Runs in rule-less `feR` (`consBlockRecsBare`): no ι-step of the block's own recursors!
    unless ← ops.isDefEq feR.env 0 sA g do
      throw (.invalid msg!"rule {ctorName} of {recName} is not definitionally equal to the \
        generated rule in the bare recursor environment (#645)")

/-- Check all rules of one stream recursor against the generated RHS list in `feR`. -/
def streamRulesCheck (ops : (CheckerOps md) m) (feR : FEnv md) (recName : Key md)
    (lps : List LevelParam) (rP : Nat) : List (RecRule md) → List (Expr md) → m Unit
  | r :: rs, g :: gs => do
    streamRuleBinds recName rP r
    streamRuleAgree ops feR recName r.ctor lps r.rhs g
    streamRulesCheck ops feR recName lps rP rs gs
  | [], [] => pure ()
  | _, _ => throw (.internal msg!"recursor {recName}: rule list length mismatch")

/-- Check one stream recursor's K-like flags against Lean's exact `recKExpected`
(Gate G1 + `StreamRecs.lean:206-295`). On auxiliary recursors `expectedK = false`. -/
def streamRecKCheck (p : BlockShape md) (auxCount : Nat) (rc : RecShape md)
    (M : TargetMajor md) : m Unit := do
  let expectedK := recKExpected p auxCount M.member
  for rl in rc.rules do
    -- On a stream whose rules carry K flag, reject any rule claiming `k = true`
    -- when `expectedK = false` (e.g. auxiliary recursor over `Eq` or non-K block).
    if rl.k && !expectedK then
      throw (.invalid msg!"recursor {rc.cvR.name}'s rule for {rl.ctor} declares k := true, \
        but the generated recursor is not K-like")

/-- Check one stream recursor against its generated twin in the bare environment `feR`. -/
def streamRecCheck (ops : (CheckerOps md) m) (feR : FEnv md) (p : BlockShape md)
    (auxCount : Nat) (rc : RecShape md)
    (g : ConstantVal md × TargetMajor md × List (Expr md)) : m Unit := do
  streamRulesShape rc.cvR.name rc.rules g.2.1.ctors
  streamRecKCheck p auxCount rc g.2.1
  streamRulesCheck ops feR g.1.name g.1.levelParams rc.rP rc.rules g.2.2

/-- **Gate G6 + `#645` + `streamKCheck`**: validate every stream recursor record
against the generated family in the rule-less bare recursor environment `feR`. -/
def streamRecsCheck (ops : (CheckerOps md) m) (feR : FEnv md) (p : BlockShape md)
    (auxCount : Nat) :
    List (RecShape md) → List (ConstantVal md × TargetMajor md × List (Expr md)) → m Unit
  | rc :: rcs, g :: gs => do
    streamRecCheck ops feR p auxCount rc g
    streamRecsCheck ops feR p auxCount rcs gs
  | [], [] => pure ()
  | _, _ => throw (.internal "stored recursors: generated family length mismatch")

end Checks

end Ix.Kernel
