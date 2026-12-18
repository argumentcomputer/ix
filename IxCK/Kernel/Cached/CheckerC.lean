module

public import IxCK.Kernel.Inductives.NativeInstallF
public import IxCK.Kernel.DeclCheck
public import IxCK.Kernel.Cached.CoreC

@[expose] public section

/-!
# The cached declaration driver

The declaration checker *above* `CheckerOps` is shared verbatim with
the generic one: only the core is replaced.  What lives here is the
thin per-declaration phase-driver layer at `CheckCM`, plus the
entry-point record over the cached core.

What the layer is *for*: the per-declaration phase driver that the
parsed-declaration driver (`IxCK/Kernel/Cached/ParsedC.lean`) and its bridges
consume — at a `CheckMode` (the trusted twin `ParsedT`/`CoreT` retired
2026-09-06, the configuration record that briefly stood in for the mode
retired at task #185; see `ParsedC.lean`'s header).  The `Expr`-typed
shared fold `checkDeclsShared` went at task #172 with the interned
checker it existed to compare against.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-! ### The direct installers' walkers (task #214) -/

/-- `Expr.instPisAtLift` at the memoised substitution. -/
def instPisAtLiftC : List (Expr md) → Expr md → Option (Expr md)
  | [], e => some e
  | a :: as, .forallE _ body _ => instPisAtLiftC as (Expr.instantiate1LiftC body a)
  | _ :: _, _ => none

/-- `structProjBodiesGo` at the memoised substitution. -/
def structProjBodiesGoC (T : Key md) : Nat → Nat → Expr md → Option (List (Expr md))
  | 0, _, _ => some []
  | k + 1, i, .forallE fdom body _ =>
    (structProjBodiesGoC T k (i + 1) (Expr.instantiate1LiftC body (structProjArgP T i))).map
      (fdom :: ·)
  | _ + 1, _, _ => none

/-- `structProjBodies` at the memoised substitution
(`structProjBodiesC_eq`). -/
def structProjBodiesC (T : Key md) (nP nF : Nat) (cty : Expr md) : Option (Array (Expr md)) :=
  match instPisAtLiftC (structProjPs nP) cty with
  | some r => (structProjBodiesGoC T nF 0 r).map List.toArray
  | none => none

/-- **The cached driver's walkers**: the memoised constant-resolution
gate (`constsResolveFC`, verified at `constsResolveFC_spec`) and the
memoised projection-body builder; equal to `StructWalkers.plain`
(`structWalkersC_eq_plain`). -/
def structWalkersC : StructWalkers md := ⟨constsResolveFC, structProjBodiesC⟩

variable (mode : CheckMode)

/-! ## The entry-point record over the cached core

`opE`/`opB`/`opS` used to convert their `Expr` arguments in and their
results out.  Since task #172 B3a there is one expression type, so they
pass their arguments through — measured at −3.5 % / −3.8 % instructions
on `init-prelude` / `app-lam`, which is where that batch's win came
from. -/

/-- Shared-state unary entry point: run the cached knot. -/
def opE (fe : FEnv md) (pick : CoreFnsI md → Nat → Expr md → (CheckCM md) (Expr md))
    (d : Nat) (e : Expr md) : (CheckCM md) (Expr md) := do
  pick (coreKnotI mode fe checkFuel) d e

/-- Shared-state definitional-equality entry point. -/
def opB (fe : FEnv md) (d : Nat) (a b : Expr md) : (CheckCM md) Bool :=
  (coreKnotI mode fe checkFuel).defeq d a b

/-- Shared-state sort-ensuring entry point. -/
def opS (fe : FEnv md) (d : Nat) (e : Expr md) : (CheckCM md) Level :=
  ensureSortI (coreKnotI mode fe checkFuel) d e

/-- The per-declaration shared operations at a fixed environment
index. -/
def sharedOpsC (fe : FEnv md) : (CheckerOps md) (CheckCM md) where
  annotate _ d e := opE mode fe (·.annotate) d e
  inferType _ d e := opE mode fe (·.infer) d e
  isDefEq _ d a b := opB mode fe d a b
  ensureSort _ d e := opS mode fe d e
  whnf _ d e := opE mode fe (·.whnf) d e
  leqLevel u s := isLeqLM u s
  -- the executable's instantiation delivers the attempt's outcome to
  -- the continuation (the decline message names what each pin variant
  -- failed on); after an error the state is the PRE-attempt one — the
  -- memo entries the failed attempt wrote are discarded with it
  orElse x k := fun s => match x s with
    | .ok (true, s') => .ok ((), s')
    | .ok (false, s') => k none s'
    | .error e => k (some e) s

/-! ## Thin phase drivers (one `CState` per declaration)

Each mirrors its `IxCK/Kernel/Checker.lean` counterpart clause by
clause; the differences are exactly: `flushC` at environment
transitions, `FEnv.push` maintaining the index, and *every*
environment lookup routed through the index (task #63). -/

/-- One non-recursor member (mirrors `checkIndMember`). -/
def checkIndMemberS (blockNames : List (Key md)) (caps : IndCaps md)
    (fe : FEnv md) (ci : ConstantInfo md) : (CheckCM md) (FEnv md) := do
  flushC
  let cvA ← checkMemberValF (sharedOpsC mode fe) blockNames fe ci.toConstantVal
  match ci with
  | .indInfo _ _ => pure (fe.push (.indInfo cvA caps))
  | .ctorInfo _ nP nF => pure (fe.push (.ctorInfo cvA nP nF))
  | _ => throw (.invalid msg!"non-inductive member {cvA.name} in block")

/-- Phase 0 of the recursor group (mirrors `provisionRecs`). -/
def provisionRecsS (blockNames : List (Key md)) :
    (FEnv md) → List (ConstantInfo md) →
    (CheckCM md) (FEnv md × List (ConstantVal md × Nat × Nat × List (RecRule md)))
  | feAcc, [] => pure (feAcc, [])
  | feAcc, ci :: rest =>
    match ci with
    | .recInfo _ mI rP rules => do
      flushC
      let cvA ← checkMemberValF (sharedOpsC mode feAcc) blockNames feAcc
        ci.toConstantVal
      let (feSelf, others) ← provisionRecsS blockNames
        (feAcc.push (.recInfo cvA mI rP [])) rest
      pure (feSelf, (cvA, mI, rP, rules) :: others)
    | _ => throw (.notImplemented "recursor before other block members")

/-- The recursor group (mirrors `checkIndRecs`).  All iota-rule checks
run at `envSelf` — one flush entering the phase, none inside the fold
(the fold's accumulator environments are never passed to the
operations).  The ruled recursors are installed on the `env₂` snapshot
of the index. -/
def checkIndRecsS (blockNames : List (Key md)) (fe₂ : FEnv md)
    (recs : List (ConstantInfo md)) : (CheckCM md) (FEnv md) := do
  if recs.isEmpty then
    pure fe₂
  else do
    let f : Key md → Key md := fun n =>
      if blockNames.contains n then auxKey n .model else n
    unless fe₂.find? eqName = some eqA do
      throw (.notImplemented "modeled recursor requires the pinned Eq basis")
    let (feSelf, checked) ← provisionRecsS mode blockNames fe₂ recs
    flushC
    checked.foldlM (fun (acc : FEnv md) c => do
        let rules' ← checkIotaRulesF mode (sharedOpsC mode feSelf) fe₂ feSelf
          f c.1.name c.1.levelParams c.1.type c.2.1 c.2.2.1 0 c.2.2.2
        pure (acc.push (.recInfo c.1 c.2.1 c.2.2.1 rules')))
      fe₂

/-- The public projection function for field `i` (mirrors
`checkProjFn`; the single-environment stages are the generic ones). -/
def checkProjFnS (fe : FEnv md) (T ctorName : Key md) (lps : List LevelParam)
    (nP nF i : Nat) : (CheckCM md) (FEnv md) := do
  let (cvj, mcv) ← checkProjLookupsF (m := CheckCM md) fe T ctorName lps
    nP nF i
  let pty ← checkProjTyF (m := CheckCM md) fe T ctorName lps mcv.type nP nF
  checkProjShape (m := CheckCM md) pty cvj.type nP nF cvj.levelParams
  unless i < nF do
    throw (.invalid "projection index out of range")
  let rhsA ← checkProjRuleF (sharedOpsC mode fe) fe pty cvj lps nP nF i
  checkProjIotaF mode (sharedOpsC mode fe) fe T ctorName lps cvj nP nF i
  pure (fe.push (.recInfo ⟨projFnName T i, lps, pty⟩ nP nP
    [projFnRule fe.find? T ctorName pty nP nF i rhsA]))

/-- One projection-function install step (mirrors `installProjFnStep`;
the artifact lookup goes through the index). -/
def installProjFnStepS (T ctorName : Key md) (lps : List LevelParam)
    (nP nF : Nat) (fe : FEnv md) (i : Nat) : (CheckCM md) (FEnv md) := do
  if (fe.find? (projModelName T i)).isSome then do
    flushC
    checkProjFnS mode fe T ctorName lps nP nF i
  else pure fe

/-- `checkNativePass` through the index (task #268): one flush per
environment transition. -/
def checkNativePassS (fe : FEnv md) (p₀ : NativeParts md) (isRec : Bool) :
    (CheckCM md) ((NativePass md) (FEnv md) × Bool) := do
  let (fe₁, cvTa, p₁) ← checkSumIndF (sharedOpsC mode fe) fe p₀.toInductiveShape
    (fun p₁ => nativeCapsAt p₁ isRec)
  let pC := p₀.complete p₁
  flushC
  let (ctorsA, sortss) ← checkSumCtorsF (sharedOpsC mode fe₁) fe₁ fe₁ pC.cvT.name
    pC.cvT.levelParams pC.nP pC.nIdx pC.resSort pC.isProp pC.large cvTa pC.ctors
  let kinds ← classifyFixKinds (m := CheckCM md) pC.cvT.name pC.cvT.levelParams pC.nP pC.nIdx
    ctorsA
  let p := pC.withKinds kinds
  pure (⟨fe₁, cvTa, p, ctorsA, sortss⟩, nativeCaps p == nativeCapsAt p₁ isRec)

/-- `checkNativeTail` through the index: one flush entering the
recursor's environment. -/
def checkNativeTailS (fe : FEnv md) (q : (NativePass md) (FEnv md)) : (CheckCM md) (FEnv md) := do
  let p := q.p
  if p.large && !p.resSort.isNeverZero && decide (2 ≤ p.ctors.length) then
    throw (.invalid "direct rec: large eliminator on a multi-constructor inductive \
      whose sort may be Prop")
  let tq ← unwrapOr (openPisAtFvars (p.nP + p.nIdx) q.cvTa.type 0)
    (.internal "direct rec: type former telescope")
  let _isorts ← checkStructFieldSortsIF (sharedOpsC mode q.env₁) q.env₁ true false p.resSort
    p.nP (tq.1.drop p.nP) [] p.nIdx
  unless nativeFieldsOkF structWalkersC fe p.cvT.name p.cvT.levelParams p.nP p.nIdx q.ctorsA
      p.kinds do
    throw (.internal "direct rec: field kinds")
  unless nativeRulesOk p.cvR.name (p.cvR.levelParams.map .param) .never p.nP p.ctors.length
      q.ctorsA p.kinds p.rhss p.cvR.type do
    throw (.invalid "direct rec: recursor rules are not the generated ones")
  let fe₂ := consSumCtorsF p.nP q.ctorsA q.env₁
  flushC
  let (cvRa, rhss) ← checkNativeRecF (sharedOpsC mode fe₂) structWalkersC fe₂ p q.cvTa q.ctorsA
  unless q.ctorsA.all (fun c => Expr.recRulePlain cvRa.type p.majorIdx p.rulePrefix p.nP
      c.1.levelParams) do
    throw (.notImplemented "direct rec: the recursor's major premise is not canonical")
  -- the projection table at a structure-like block (task #210 Part A)
  checkNativeTableF (m := CheckCM md) structWalkersC p q.ctorsA q.sortss (fe₂.push (.recInfo cvRa
    p.majorIdx p.rulePrefix (sumRules fe₂.find? cvRa.name p.nP p.majorIdx p.rulePrefix
      cvRa.type q.ctorsA rhss)))

/-- `checkNative` through the index (task #188): the pass at the
syntactic `is_rec` reading, again at the classified verdict where the
reading overshot (task #268), and the install after it. -/
def checkNativeS (fe : FEnv md) (p₀ : NativeParts md) : (CheckCM md) (FEnv md) := do
  unless (p₀.ctors.map (·.1.name)).Nodup do
    throw (.invalid "direct rec: duplicate constructor")
  flushC
  let (q, settled) ← checkNativePassS mode fe p₀ (nativeRawRec p₀)
  if settled then checkNativeTailS mode fe q
  else do
    flushC
    let (q', settled') ← checkNativePassS mode fe p₀ (nativeIsRec q.p.kinds)
    unless settled' do
      throw (.internal "direct rec: the capability record did not settle")
    checkNativeTailS mode fe q'

/-- The modeled inductive block (mirrors `checkModeled`), returning
the extended index. -/
def checkIndDeclSF (fe : FEnv md) (block : List (ConstantInfo md)) :
    (CheckCM md) (FEnv md) := do
  let recs := block.filter (fun ci => match ci with
    | .recInfo _ _ _ _ => true | _ => false)
  let nonrecs := block.filter (fun ci => match ci with
    | .recInfo _ _ _ _ => false | _ => true)
  -- the tag pass, not the derived structural equality on the members'
  -- types (`IxCK/Kernel/Env.lean`): the STATEMENT is unchanged, the
  -- decision is `recsFormSuffix`
  unless @decide _ (blockRecSuffixDec block) do
    throw (.notImplemented "recursor before other block members")
  let blockNames := block.map (·.name)
  match block.filter (fun ci => match ci with
      | .indInfo _ _ => true | _ => false),
    block.filter (fun ci => match ci with
      | .ctorInfo _ _ _ => true | _ => false) with
  | [.indInfo cvT _], [.ctorInfo cvC nP nF] =>
    let caps ← pure (indBlockCapsF mode fe cvT cvC nP nF)
    let fe₂ ← nonrecs.foldlM (checkIndMemberS mode blockNames caps) fe
    let fe₃ ← checkIndRecsS mode blockNames fe₂ recs
    unless ctorResidualOkF mode fe₃ cvT.name cvC.name cvT.levelParams nP nF
        caps.eta do
      throw (.notImplemented "modeled structure: eta constructor residual")
    unless (List.range nF).all
        (fun j => (fe₃.find? (projFnName cvT.name j)).isNone) do
      throw (.invalid "projection name family taken")
    if ctorTargetsFam cvC.type cvT.name cvT.levelParams nP nF then
      (List.range nF).foldlM
        (installProjFnStepS mode cvT.name cvC.name cvT.levelParams nP nF)
        fe₃
    else pure fe₃
  | _, _ => do
    let fe₂ ← nonrecs.foldlM (checkIndMemberS mode blockNames {}) fe
    checkIndRecsS mode blockNames fe₂ recs

/-! ## The uniform inductive installer through the index

`checkBlock` (`IxCK/Kernel/Inductives/BlockTail.lean`) at the cached core:
each stage's operations are the cached ones at the index of the environment
the stage checks in, with one flush at each environment transition.

Two kinds of cheap runtime guards make the stages' simulation of the pure
installer unconditional (`IxCK/Kernel/Verify/Cached/BlockRunC.lean`):

* every operation checks that its argument is scoped at its depth
  (`Expr.wscopedBC`, one memoised walk of the argument's free-variable part)
  before entering the cached core (`blockOpsC`);
* the formers' and the constructors' environments (where operations run)
  and the final one are checked well formed on the constants the block added
  (`newConstsWFC`, one pass over the new constants), and the block's new
  names are checked pairwise distinct and fresh (`newNamesFreshC`). -/

/-- The decline of an operation whose argument is not scoped at its depth. -/
def blockScopeErr : CheckError md :=
  .internal "uniform install: an operation's argument is not scoped at its depth"

/-- The uniform installer's operations at one index: the shared entry points,
each behind the scope guard of its arguments. -/
def blockOpsC (fe : FEnv md) : (CheckerOps md) (CheckCM md) where
  annotate _ d e :=
    if Expr.wscopedBC d e then opE mode fe (·.annotate) d e else throw blockScopeErr
  inferType _ d e :=
    if Expr.wscopedBC d e then opE mode fe (·.infer) d e else throw blockScopeErr
  isDefEq _ d a b :=
    if Expr.wscopedBC d a && Expr.wscopedBC d b then opB mode fe d a b
    else throw blockScopeErr
  ensureSort _ d e :=
    if Expr.wscopedBC d e then opS mode fe d e else throw blockScopeErr
  whnf _ d e :=
    if Expr.wscopedBC d e then opE mode fe (·.whnf) d e else throw blockScopeErr
  leqLevel u s := isLeqLM u s
  orElse x k := (sharedOpsC mode fe).orElse x k

/-- The recursor stage's operations (`ShadowOps`): the guarded operations at
whichever index the stage hands over, the cache flush, and the memoised
walkers. -/
def blockShadowC : ShadowOps md (CheckCM md) :=
  ⟨fun fe => blockOpsC mode fe, fun fe => blockOpsC mode fe, flushC, structWalkersC⟩

/-- A stored expression's syntactic well-formedness at an index (`ConstWF`'s
per-expression clause): closed, its universe parameters declared, its
constants resolving, its loose bound variables below `k`. -/
def exprWFC (fe : FEnv md) (lps : List LevelParam) (k : Nat) (e : Expr md) : Bool :=
  !e.hasFvar && Expr.allLevelParamsDefinedC lps e && constsResolveFC fe e &&
    e.looseBVarsBounded k

/-- A nested rule's stored instantiations and the recursor type's major premise
(`ConstWF`'s nested-rule clause). -/
def nestedFireWFC (fe : FEnv md) (cv : ConstantVal md) (mI rP : Nat) (lvls : List Level)
    (pins : List (Expr md)) : Bool :=
  decide (rP ≤ mI) && lvls.all (·.allParamsDefined cv.levelParams) &&
    pins.all (exprWFC fe cv.levelParams rP) &&
    match cv.type.stripPis mI with
    | some (_, .forallE dom _ _) =>
      (match dom.getAppFn with
       | .const _ us => us == lvls
       | _ => false) &&
      dom.getAppArgs == pins.map (Expr.liftLooseBVars (mI - rP) 0) ++
        (List.range (mI - rP)).map (fun i => Expr.bvar (mI - rP - 1 - i))
    | _ => false

/-- One stored constant's syntactic well-formedness at an index (the decision
of `ConstWF`). -/
def constWFC (fe : FEnv md) (c : ConstantInfo md) : Bool :=
  exprWFC fe c.toConstantVal.levelParams 0 c.toConstantVal.type &&
  match c with
  | .defnInfo cv v _ => exprWFC fe cv.levelParams 0 v
  | .recInfo cv mI rP rules => rules.all fun r =>
    exprWFC fe cv.levelParams 0 r.rhs &&
    match r.fire with
    | .nested lvls pins => nestedFireWFC fe cv mI rP lvls pins
    | _ => true
  | .projInfo tbl => tbl.bodies.size == tbl.numFields &&
    tbl.bodies.all (exprWFC fe tbl.levelParams (tbl.numParams + 1))
  | .indInfo cv caps =>
    (!caps.unitlike || (cv.type.stripPis caps.unitParams).isSome) &&
    (!caps.eta || (cv.type.stripPis caps.etaParams).isSome)
  | _ => true

/-- The constants `fe'` holds above `fe` (by the installation counter). -/
def newConstsC (fe fe' : FEnv md) : List (ConstantInfo md) :=
  fe'.env.consts.take (fe'.visibleBelow - fe.visibleBelow)

/-- Every constant `fe'` holds above `fe` is well formed at `fe'`. -/
def newConstsWFC (fe fe' : FEnv md) : Bool :=
  (newConstsC fe fe').all (constWFC fe')

/-- The names of the constants `fe'` holds above `fe` are pairwise distinct and
none is found at `fe`. -/
def newNamesFreshC (fe fe' : FEnv md) : Bool :=
  let ns := (newConstsC fe fe').map (·.name)
  indShapeKeysNodup {} ns && ns.all (fun n => (fe.find? n).isNone)

/-- The decline of a block whose installed constants are not well formed or
not freshly named. -/
def blockWFErr : CheckError md :=
  .internal "uniform install: an installed constant is not well formed or not fresh"

/-- `checkBlockPassF` through the index: the formers at the pre-block index,
everything after them at the formers' index `fe₁`. -/
def checkBlockPassS (fe : FEnv md) (p₀ : BlockParts md) (isRec : Bool) :
    (CheckCM md) (BlockPass md (FEnv md)) := do
  let (fe₁, cvTas, p₁) ← checkBlockIndsF (blockOpsC mode fe) fe p₀ isRec
  unless newConstsWFC fe fe₁ do throw blockWFErr
  let pC := p₀.complete p₁
  flushC
  let ops₁ := blockOpsC mode fe₁
  let (ctorsAs, sortsss, singleCtorSub) ← checkBlockCtorsF ops₁ structWalkersC fe fe₁
    pC.toBlockShape (pC.members.zip cvTas)
  let (ctx, holes) ← blockNestCtx pC.toBlockShape cvTas fe₁.find?
  let (rd, Ms, auxList) ← checkBlockClasses ops₁ fe₁ fe₁.env pC.toBlockShape ctx.params ctorsAs
  let (kinds, nfs, pos) ← checkBlockPositivity ops₁ fe₁.env fe₁.find? pC cvTas ctorsAs
  let st ← nestSeeds ops₁ fe₁.env ctx (classSeeds ctx holes Ms) pos
  pure ⟨fe₁, cvTas, pC, ctorsAs, sortsss, singleCtorSub, kinds, nfs, ctx.params, rd, Ms, auxList,
    st.ctorNfs⟩

/-- `checkBlockTailS` through the index (`fe` is the pre-block index): the
index sorts at the formers' index, the generated recursors at the
constructors' index and the bare recursor index, the stream's recursors at
the bare one, then the installs. -/
def checkBlockTailC (block : List (ConstantInfo md)) (fe : FEnv md)
    (q : BlockPass md (FEnv md)) : (CheckCM md) (FEnv md) := do
  let p := q.p
  let _isorts ← checkBlockIdxSortsF (blockOpsC mode q.env₁) q.env₁ p.toBlockShape
    (p.members.zip q.cvTas)
  let fe₂ := consBlockCtorsF p.nP q.ctorsAs q.env₁
  unless newConstsWFC q.env₁ fe₂ do throw blockWFErr
  flushC
  let (out, feR, _cvRis) ← genRecCheck (blockShadowC mode) fe₂ p.toBlockShape
    (blockNestedBit p.toBlockShape q.kinds) q.singleCtorSub q.params q.tbl.toList
    q.rd q.cls q.auxList q.cvTas block
  streamRecsCheck (blockOpsC mode feR) feR p.toBlockShape q.auxList.length p.recs out
  flushC
  let recInfos := blockRecInfosT fe₂.find? (structWalkersC.resolve fe₂) p.toBlockShape 0 out
  let fe₃ := FEnv.pushAll recInfos fe₂
  unless newNamesFreshC fe fe₃ do throw blockWFErr
  let fe' ← checkBlockTablesF structWalkersC p.toBlockShape
    (p.members.zip (q.ctorsAs.zip q.sortsss)) fe₃
  unless newConstsWFC fe₂ fe' do throw blockWFErr
  pure fe'

/-- `checkBlockF` through the index: the name guards, the pass, and the tail. -/
def checkBlockS (fe : FEnv md) (block : List (ConstantInfo md)) (p₀ : BlockParts md) :
    (CheckCM md) (FEnv md) := do
  unless (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup do
    throw (.invalid "direct rec: duplicate constructor")
  unless !p₀.memberNames.contains boolTrueName && !p₀.memberNames.contains boolFalseName do
    throw (.invalid "direct rec: a family at a Bool constructor's name")
  flushC
  let q ← checkBlockPassS mode fe p₀ (blockRawRec p₀)
  checkBlockTailC mode block fe q

/-- `checkShapeless` through the index: the formers checked as constants,
then the decline. -/
def checkShapelessS (fe : FEnv md) (block : List (ConstantInfo md)) : (CheckCM md) (FEnv md) := do
  flushC
  block.foldlM (fun (_ : Unit) ci => match ci with
    | .indInfo cv _ => do
      let _ ← checkConstantValF (sharedOpsC mode fe) fe cv
      pure ()
    | _ => pure ()) ()
  throw (.notImplemented msg!"inductive block {(block.head?.map (·.name)).getD default}: \
    shape not recognised")

end Ix.Kernel.Cached
