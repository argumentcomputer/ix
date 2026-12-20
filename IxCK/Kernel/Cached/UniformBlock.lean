module

public import IxCK.Kernel.CheckDecl
public import IxCK.Kernel.Cached.StateC
public import IxCK.Kernel.Inductives.BlockInstallF

@[expose] public section

/-! # Uniform inductive installation through the host index

The index is advanced at each installation stage. The generated recursors use the
constructors' index, then the provisional index of rule-less recursors inside
`genRecCheck`. Only the checked rules are pushed onto the permanent index.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

variable {md : Mode}
variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

def checkBlockPassF (ops : CheckerOps md m) (fe : FEnv md) (p₀ : BlockParts md) (isRec : Bool)
    (leq : Level → Level → m Bool := ops.leqLevel) :
    m (BlockPass md (FEnv md)) := do
  let (fe₁, cvTas, p₁) ← checkBlockIndsF ops fe p₀ isRec
  let pC := p₀.complete p₁
  let fields := { ops with leqLevel := leq }
  let (ctorsAs, sortsss) ← checkBlockCtorsF fields fe₁ fe₁ pC.toBlockShape (pC.members.zip cvTas)
  let (ctx, holes) ← blockNestCtx pC.toBlockShape cvTas fe₁.find?
  let (rd, Ms) ← checkBlockClasses ops fe₁ fe₁.env pC.toBlockShape ctx.params ctorsAs
  let (root, phs) ← blockNestCtx pC.toBlockShape cvTas fe₁.find?
  nestUniform root ctorsAs
  let (outs, pos) ← nestRoot ops fe₁.env root phs ctorsAs {}
  checkAbsCtorSortsAll fields fe₁.env root ctorsAs outs
  let kinds := outs.map (·.map (·.1))
  let nfs := outs.map (·.map (·.2))
  let st ← nestSeeds ops fe₁.env ctx (classSeeds ctx holes Ms) pos
  pure ⟨fe₁, cvTas, pC, ctorsAs, sortsss, kinds, nfs, ctx.params, rd, Ms, st.ctorNfs⟩

/-- Compute the entire batch before the first push. Capturing the index in a lookup
closure across a push would force a copy of its bucket array. -/
def pushBlockRecs (fe : FEnv md) (p : BlockShape md)
    (rs : List (ConstantVal md × TargetMajor md × List (Expr md))) : FEnv md :=
  let added := consBlockRecsT fe.find? (Expr.constsResolveF fe) p 0 rs Env.empty
  FEnv.pushAll added.consts.reverse fe

def checkBlockTailF (ops : CheckerOps md m) (block : List (ConstantInfo md))
    (q : BlockPass md (FEnv md)) : m (FEnv md) := do
  let p := q.p
  let _ ← checkBlockIdxSortsF ops q.env₁ p.toBlockShape (p.members.zip q.cvTas)
  let fe₂ := consBlockCtorsF p.nP q.ctorsAs q.env₁
  let out ← genRecCheck (.ofOps ops) fe₂ p.toBlockShape (blockNestedBit p.toBlockShape q.kinds)
    q.params q.tbl.toList q.rd q.cls q.cvTas block
  checkTgtRulesFire fe₂.find? (Expr.constsResolveF fe₂) p.toBlockShape 0 out
  let out' ← checkStoredRecs fe₂.find? p.toBlockShape q.rd block out
  checkTgtRulesFire fe₂.find? (Expr.constsResolveF fe₂) p.toBlockShape 0 out'
  let fe₃ := pushBlockRecs fe₂ p.toBlockShape out'
  checkBlockTablesF .plain p.toBlockShape
    (p.members.zip (q.ctorsAs.zip (q.sortsss.zip p.memberSorts))) fe₃

def forgetBlockIndex (q : BlockPass md (FEnv md)) : BlockPass md (Env md) :=
  ⟨q.env₁.env, q.cvTas, q.p, q.ctorsAs, q.sortsss, q.kinds, q.nfs, q.params, q.rd, q.cls, q.tbl⟩

def checkBlockF (recs? : Option (BlockRecords md)) (ops : CheckerOps md m) (fe : FEnv md)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md)
    (leq : Level → Level → m Bool := ops.leqLevel) : m (FEnv md) := do
  unless (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup do
    throw (.invalid "direct rec: duplicate constructor")
  let gate := leanGate (m := m) recs?
  gate.declared block p₀
  let isRec := blockRawRec p₀
  gate.rawRec block p₀ isRec
  let q ← checkBlockPassF ops fe p₀ isRec leq
  let raw := forgetBlockIndex q
  gate.pass ops block raw
  let fe' ← checkBlockTailF ops block q
  gate.installed ops block raw fe'.env
  pure fe'

/-- The inductive arm of `checkDeclU`, including the anchor and basis checks. -/
def checkIndDeclUF (ops : CheckerOps md m) (fe : FEnv md)
    (block : List (ConstantInfo md)) (nP : Nat) (recs? : Option (BlockRecords md))
    (leq : Level → Level → m Bool := ops.leqLevel) : m (FEnv md) := do
  if let some k := (Declaration.indDecl block nP).anchorMismatch? then
    throw (.notImplemented msg!"role specification mismatch ({k})")
  checkIndShape fe.find? block
  match basisPinHit block with
  | some kind =>
    if kind = .quotK then
      unless fe.find? eqName = some eqA do
        throw (.notImplemented "quotient basis requires the pinned Eq basis")
    kind.declsA.foldlM installBasisDeclF fe
  | none =>
    if indParamsOk nP block then
      match blockParts? nP block with
      | some p => checkBlockF recs? ops fe block p leq
      | none =>
        let _ ← checkShapeless ops fe.env block
        pure fe
    else throw (.invalid "number of parameters mismatch")

/-- Field universe bounds, for both declared and abstracted constructor domains.
The comparison has its own work budget at each call. -/
def checkFieldLevel (core : CoreConfig) (u v : Level) : CheckM md Bool :=
  (isLeqLM u v ({ core } : CState md)).map Prod.fst

/-- Scan the newest declarations, then use the installed index as soon as
the shared tail is reached. A separately constructed list need not share a
tail. Comparing head names first avoids a structural list comparison for
each new declaration. The full equality check also covers duplicate names. -/
def findPrefix? (fe : FEnv md) (key : Key md) : List (ConstantInfo md) → Option (ConstantInfo md)
  | [] => none
  | ci :: cs =>
    let xs := ci :: cs
    if fe.env.consts.head?.map (·.name) == some ci.name &&
        @decide (xs = fe.env.consts) (withPtrEqDecEq xs fe.env.consts (fun _ => inferInstance)) then
      fe.find? key
    else if ci.name == key then some ci else findPrefix? fe key cs

def indexedView (fe : FEnv md) (env : Env md) : IndexedCore.Env md :=
  let lookup := fun key => findPrefix? fe key env.consts
  ⟨lookup, fun T i =>
    match lookup (projTableName T) with
    | some (.projInfo tbl) => if i < tbl.numFields then some (tbl.entry i) else none
    | _ => none⟩

def indexedFns (mode : CheckMode) (fe : FEnv md) (env : Env md) : CoreFns md (CheckM md) :=
  IndexedCore.coreKnot mode (indexedView fe env) id checkFuel

def indexedOps (mode : CheckMode) (fe : FEnv md) : CheckerOps md (CheckM md) :=
  { pureOps mode with
    annotate := fun env => (indexedFns mode fe env).annotate
    inferType := fun env => (indexedFns mode fe env).infer
    isDefEq := fun env => (indexedFns mode fe env).defeq
    ensureSort := fun env => ensureSort (indexedFns mode fe env) env
    whnf := fun env => (indexedFns mode fe env).whnf }

/-- The field checks use the host's level budget. The other operations use the
reference kernel at its standard fuel. No memo crosses an environment transition. -/
@[specialize mode md] def checkIndDeclUFC (mode : CheckMode) (fe : FEnv md)
    (block : List (ConstantInfo md)) (nP : Nat) (recs? : Option (BlockRecords md)) :
    CheckCM md (FEnv md) :=
  fun s =>
    let fresh := s.reset
    (checkIndDeclUF (indexedOps mode fe) fe block nP recs? (checkFieldLevel fresh.core)).map
      fun fe' => (fe', fresh)

end Ix.Kernel.Cached
