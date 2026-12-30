module

public import IxCK.Kernel.Inductives.NativeInstallF
public import IxCK.Kernel.DeclCheck
public import IxCK.Kernel.Cached.CoreC
import all Std.Data.HashMap.Basic
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.Raw
import all Std.Data.DHashMap.Internal.AssocList.Basic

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
@[specialize mode md] def opE (fe : FEnv md) (pick : CoreFnsI md → Nat → Expr md → (CheckCM md) (Expr md))
    (d : Nat) (e : Expr md) : (CheckCM md) (Expr md) := do
  pick (coreKnotI mode fe checkFuel) d e

/-- Shared-state definitional-equality entry point. -/
@[specialize mode md] def opB (fe : FEnv md) (d : Nat) (a b : Expr md) : (CheckCM md) Bool :=
  (coreKnotI mode fe checkFuel).defeq d a b

/-- Shared-state sort-ensuring entry point. -/
@[specialize mode md] def opS (fe : FEnv md) (d : Nat) (e : Expr md) : (CheckCM md) Level :=
  ensureSortI (coreKnotI mode fe checkFuel) d e

/-- The per-declaration shared operations at a fixed environment
index. -/
@[specialize mode md] def sharedOpsC (fe : FEnv md) : (CheckerOps md) (CheckCM md) where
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
@[specialize mode md] def blockOpsC (fe : FEnv md) : (CheckerOps md) (CheckCM md) where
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
@[specialize mode md] def blockShadowC : ShadowOps md (CheckCM md) :=
  ⟨fun fe => blockOpsC mode fe, fun fe => blockOpsC mode fe, flushC, structWalkersC⟩

/-- A stored expression's syntactic well-formedness at an index (`ConstWF`'s
per-expression clause): closed, its universe parameters declared, its
constants resolving, its loose bound variables below `k`. -/
@[specialize md] def exprWFC (fe : FEnv md) (lps : List LevelParam) (k : Nat) (e : Expr md) : Bool :=
  !e.hasFvar && Expr.allLevelParamsDefinedC lps e && constsResolveFC fe e &&
    e.looseBVarsBounded k

/-- A nested rule's stored instantiations and the recursor type's major premise
(`ConstWF`'s nested-rule clause). -/
@[specialize md] def nestedFireWFC (fe : FEnv md) (cv : ConstantVal md) (mI rP : Nat) (lvls : List Level)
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
@[specialize md] def constWFC (fe : FEnv md) (c : ConstantInfo md) : Bool :=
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
@[specialize md] def newConstsC (fe fe' : FEnv md) : List (ConstantInfo md) :=
  fe'.env.consts.take (fe'.visibleBelow - fe.visibleBelow)

/-- Every constant `fe'` holds above `fe` is well formed at `fe'`. -/
@[specialize md] def newConstsWFC (fe fe' : FEnv md) : Bool :=
  (newConstsC fe fe').all (constWFC fe')

/-- The names of the constants `fe'` holds above `fe` are pairwise distinct and
none is found at `fe`. -/
@[specialize md] def newNamesFreshC (fe fe' : FEnv md) : Bool :=
  let ns := (newConstsC fe fe').map (·.name)
  indShapeKeysNodup {} ns && ns.all (fun n => (fe.find? n).isNone)

/-- The decline of a block whose installed constants are not well formed or
not freshly named. -/
def blockWFErr : CheckError md :=
  .internal "uniform install: an installed constant is not well formed or not fresh"

/-- `checkBlockPassF` through the index: the formers at the pre-block index,
everything after them at the formers' index `fe₁`. -/
@[specialize mode md] def checkBlockPassS (fe : FEnv md) (p₀ : BlockParts md) (isRec : Bool) :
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
@[specialize mode md] def checkBlockTailC (block : List (ConstantInfo md)) (fe : FEnv md)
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
@[specialize mode md] def checkBlockS (fe : FEnv md) (block : List (ConstantInfo md)) (p₀ : BlockParts md) :
    (CheckCM md) (FEnv md) := do
  unless (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup do
    throw (.invalid "direct rec: duplicate constructor")
  unless !p₀.memberNames.contains boolTrueName && !p₀.memberNames.contains boolFalseName do
    throw (.invalid "direct rec: a family at a Bool constructor's name")
  flushC
  let q ← checkBlockPassS mode fe p₀ (blockRawRec p₀)
  checkBlockTailC mode block fe q

/-! ### RC-linear `checkBlockS` (`@[csimp] checkBlockS_eq_fast`)

Eliminates all four full `fe.idx` HashMap copies per inductive block
(`fe → fe₁`, `fe₁ → fe₂`, `fe₂ → feR`, `feR → fe₃`) by borrowing `FEnv` across
read-only stages (`@&`), replacing old-`FEnv` references with saved `visibleBelow`
counters, and overwriting the bare recursor entries in `feR.idx` in place when
the map does not resize (true for >99.8% of blocks). Returns the bit-identical
`FEnv` and `Except` outcome as `checkBlockS`. -/

/-- `newConstsC` taking only the saved `visibleBelow` counter (so the prior
`FEnv` is not kept alive across `FEnv.push`). -/
@[inline, specialize md] def newConstsCAt (vis : Nat) (fe' : FEnv md) : List (ConstantInfo md) :=
  fe'.env.consts.take (fe'.visibleBelow - vis)

/-- `newConstsWFC` taking only the saved `visibleBelow` counter. -/
@[inline, specialize md] def newConstsWFCAt (vis : Nat) (fe' : FEnv md) : Bool :=
  (newConstsCAt vis fe').all (constWFC fe')

/-- Stage 0 of `checkBlockSFast`: check formers with `fe` borrowed (`@&`),
dropping `blockOpsC mode fe` before `consBlockIndsF` mutates `fe.idx` in place. -/
@[noinline, specialize mode md] def checkBlockIndsCore (fe : @& FEnv md)
    (p : BlockParts md) : (CheckCM md) (List (ConstantVal md) × BlockShape md) :=
  match p.members with
  | [] => throw (.internal "block: no type former")
  | ms0 :: rest => do
    let ops := blockOpsC mode fe
    let (cvTa0, s0) ← checkBlockTeleF ops fe p.nP ms0
    let cvs ← checkBlockTelesF ops fe p.nP rest
    checkBlockAgreeF ops fe p.nP cvTa0 s0 cvs
    let p₁ := p.toBlockShape.withSort s0
    pure (cvTa0 :: cvs.map (·.1), p₁)

/-- Stage 1 of `checkBlockSFast`: check constructors, classes, positivity, nesting,
and index sorts with `fe₁` borrowed (`@&`), dropping `ops₁` and `fe₁.restrictTo`
before `consBlockCtorsF` mutates `fe₁.idx` in place. -/
@[noinline, specialize mode md] def checkBlockStage1 (vis₀ : Nat) (fe₁ : @& FEnv md)
    (pC : BlockParts md) (cvTas : List (ConstantVal md)) :
    (CheckCM md) (List (List (ConstantVal md × Nat)) × List (List (List Level)) × Bool ×
      List (List (List NestFieldKind)) × List (Expr md) × Array (NestCtorNf md) ×
      ClassRead md × List (TargetMajor md) × List (AuxClassEntry md)) := do
  let ops₁ := blockOpsC mode fe₁
  let (ctorsAs, sortsss, singleCtorSub) ← checkBlockCtorsF ops₁ structWalkersC
    (fe₁.restrictTo vis₀) fe₁ pC.toBlockShape (pC.members.zip cvTas)
  let (ctx, holes) ← blockNestCtx pC.toBlockShape cvTas fe₁.find?
  let (rd, Ms, auxList) ← checkBlockClasses ops₁ fe₁ fe₁.env pC.toBlockShape ctx.params ctorsAs
  let (kinds, _nfs, pos) ← checkBlockPositivity ops₁ fe₁.env fe₁.find? pC cvTas ctorsAs
  let st ← nestSeeds ops₁ fe₁.env ctx (classSeeds ctx holes Ms) pos
  let _isorts ← checkBlockIdxSortsF ops₁ fe₁ pC.toBlockShape (pC.members.zip cvTas)
  pure (ctorsAs, sortsss, singleCtorSub, kinds, ctx.params, st.ctorNfs, rd, Ms, auxList)

/-- Pre-`feR` half of `genRecCheck` with `fe` borrowed (`@&`) so `fe₂.idx`
remains RC-unique when bare recursors are pushed. -/
@[noinline, specialize mode md] def genRecCheckPre (fe : @& FEnv md) (p : BlockShape md)
    (nestedBit singleCtorSub : Bool) (params : List (Expr md)) (tbl : List (NestCtorNf md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (auxList : List (AuxClassEntry md))
    (cvTas : List (ConstantVal md)) (block : List (ConstantInfo md)) :
    (CheckCM md) (ClassGen md × List (ConstantVal md) × Level) := do
  targetRecPins p block
  let ops := blockOpsC mode fe
  let cvRis ← classStreamRecs ops fe p.recs
  unless 0 < p.k do
    throw (.invalid "generated recursor: the block declares no family")
  let elimZero := blockElimOnlyAtZero p auxList.length (nestedBit || !auxList.isEmpty)
    singleCtorSub
  unless p.large == !elimZero do
    if p.large then
      throw (.invalid "generated recursor: large eliminator on a block whose sort may be Prop \
        (official: elim_only_at_universe_zero)")
    else
      throw (.invalid "generated recursor: Prop-only eliminator on a block requiring large \
        elimination (Gate G5)")
  let formerTys := cvTas.map (·.type)
  let Ms' ← classesNfs ops fe.env p formerTys tbl Ms
  let ctors ← classesCtors ops fe.env p params auxList formerTys rd Ms' 0 Ms'
  unless (rd.slots.filter ClassSlot.isMinor).length == (ctors.map List.length).sum do
    throw (.invalid "generated recursor: the recursors' prefix has a minor premise for no \
      constructor of a class")
  let formerTysC ← Ms'.mapM (classFormerTy fe cvTas)
  let elim := structElimLevel p.elim p.large
  let g0 : ClassGen md := ⟨p.nP, params, Ms', formerTysC, rd.slots, ctors, elim, []⟩
  let pre ← unwrapOr g0.prefixBinders (.internal "generated recursor: recursor prefix")
  let g := { g0 with pre := pre }
  let cvGs ← classRecTysOk ops fe g p.k p.recs cvRis rd.recCls
  pure (g, cvGs, elim)

/-- Bare recursor records built by `consBlockRecsBareF`. -/
def bareRecInfos (p : BlockShape md) : Nat → List (ConstantVal md × Nat) → List (ConstantInfo md)
  | _, [] => []
  | m, (cvRa, _) :: rest =>
    .recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) [] :: bareRecInfos p (m + 1) rest

/-- Insert `cis` with consecutive counters starting at `vis` into `idx`. -/
@[specialize md] def pushAllIdx (cis : List (ConstantInfo md)) (vis : Nat)
    (idx : Std.HashMap (Key md) (Nat × ConstantInfo md)) :
    Std.HashMap (Key md) (Nat × ConstantInfo md) :=
  match cis with
  | [] => idx
  | ci :: rest => pushAllIdx rest (vis + 1) (idx.insert ci.name (vis, ci))

/-- Guard checking that bare recursors can be pushed in place onto `fe₂.idx`
and overwritten in place with the ruled recursors without resizing or duplicating
any bucket array. -/
@[noinline, specialize md] def canReuseRecIdx
    (idx : @& Std.HashMap (Key md) (Nat × ConstantInfo md))
    (bare : List (ConstantInfo md)) : Bool :=
  bare.all (fun c => !idx.contains c.name) &&
  indShapeKeysNodup {} (bare.map (·.name)) &&
  decide (((idx.inner.inner.size + bare.length) * 4) / 3 ≤ idx.inner.inner.buckets.size)

theorem frozenOK_none {md : Mode}
    {idx : Std.HashMap (Key md) (Nat × ConstantInfo md)} :
    FrozenOK md idx none := by
  cases md <;> trivial

/-- Overwrite `feR`'s bare recursors in place with `recInfos` without allocating
a new bucket array. -/
@[inline] def reuseRecFEnv (feR : FEnv md) (env₂ : Env md) (vis₂ : Nat)
    (recInfos : List (ConstantInfo md)) : FEnv md :=
  match feR with
  | ⟨_, idxR, _, none, _, _⟩ =>
    ⟨⟨recInfos.reverse ++ env₂.consts⟩, pushAllIdx recInfos vis₂ idxR,
     vis₂ + recInfos.length, none, none, frozenOK_none⟩
  | ⟨_, idxR, _, some ovR', _, _⟩ =>
    ⟨⟨recInfos.reverse ++ env₂.consts⟩, idxR,
     vis₂ + recInfos.length, some (pushAllIdx recInfos vis₂ ovR'), none, frozenOK_none⟩

/-- Guard checking whether bare recursors can be pushed in place onto `fe`
and overwritten in place with the ruled recursors without resizing or
duplicating any bucket array (works for both flat `fe.idx` and overlay `ov`). -/
@[noinline, specialize md] def canReuseRecIdxFe
    (fe : @& FEnv md) (bare : List (ConstantInfo md)) : Bool :=
  fe.frozen.isNone &&
  match fe.overlay with
  | none => canReuseRecIdx fe.idx bare
  | some ov =>
    canReuseRecIdx ov bare && bare.all (fun c => (fe.find? c.name).isNone)

/-- Post-`feR` recursor rule checking and stream recursor validation with `feR`
borrowed (`@&`), dropping `blockOpsC mode feR` and `fe₂View` before `feR.idx`
(or `feR.overlay`) is overwritten in place with `recInfos`. -/
@[noinline, specialize mode md] def genRecRulesAndStream (feR : @& FEnv md)
    (env₂ : Env md) (vis₀ vis₂ : Nat) (pC : BlockParts md)
    (g : ClassGen md) (cvGs : List (ConstantVal md)) (recCls : List Nat)
    (elim : Level) (auxLen : Nat) :
    (CheckCM md) (List (ConstantInfo md)) := do
  let fe₂View : FEnv md := { feR with env := env₂, visibleBelow := vis₂ }
  flushC
  let out ← classRecsRulesOk (blockOpsC mode feR) structWalkersC fe₂View feR g
    (classRecOf recCls cvGs) (Level.zeronessOf elim) cvGs recCls
  flushC
  streamRecsCheck (blockOpsC mode feR) feR pC.toBlockShape auxLen pC.recs out
  flushC
  let recInfos := blockRecInfosT fe₂View.find? (structWalkersC.resolve fe₂View) pC.toBlockShape 0 out
  unless recInfos.all (fun r => ((feR.restrictTo vis₀).find? r.name).isNone) do
    throw blockWFErr
  pure recInfos

/-- RC-linear execution twin of `checkBlockS`, swapped in via `@[csimp]`. -/
@[specialize mode md] def checkBlockSFast (fe : FEnv md) (block : List (ConstantInfo md))
    (p₀ : BlockParts md) : (CheckCM md) (FEnv md) := do
  unless (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup do
    throw (.invalid "direct rec: duplicate constructor")
  unless !p₀.memberNames.contains boolTrueName && !p₀.memberNames.contains boolFalseName do
    throw (.invalid "direct rec: a family at a Bool constructor's name")
  flushC
  let isRec := blockRawRec p₀
  let vis₀ := fe.visibleBelow
  let (cvTas, p₁) ← checkBlockIndsCore mode fe p₀
  let fe₁ := consBlockIndsF p₁ isRec cvTas 0 fe
  unless newConstsWFCAt vis₀ fe₁ do throw blockWFErr
  let pC := p₀.complete p₁
  flushC
  let (ctorsAs, sortsss, singleCtorSub, kinds, params, ctorNfs, rd, Ms, auxList) ←
    checkBlockStage1 mode vis₀ fe₁ pC cvTas
  let vis₁ := fe₁.visibleBelow
  let fe₂ := consBlockCtorsF pC.nP ctorsAs fe₁
  unless newConstsWFCAt vis₁ fe₂ do throw blockWFErr
  flushC
  let (g, cvGs, elim) ← genRecCheckPre mode fe₂ pC.toBlockShape
    (blockNestedBit pC.toBlockShape kinds) singleCtorSub params ctorNfs.toList
    rd Ms auxList cvTas block
  let bareSpecs := (cvGs.zip rd.recCls).map fun (cv, c) => (cv, (g.cls.getD c default).nIdx)
  let bare := bareRecInfos pC.toBlockShape 0 bareSpecs
  let vis₂ := fe₂.visibleBelow
  let fe₃ ←
    if canReuseRecIdxFe fe₂ bare then do
      let env₂ := fe₂.env
      let feR := FEnv.pushAll bare fe₂
      let recInfos ← genRecRulesAndStream mode feR env₂ vis₀ vis₂ pC g cvGs rd.recCls elim auxList.length
      let fe₃ := reuseRecFEnv feR env₂ vis₂ recInfos
      pure fe₃
    else do
      let feR := FEnv.pushAll bare fe₂
      flushC
      let out ← classRecsRulesOk (blockOpsC mode feR) structWalkersC fe₂ feR g
        (classRecOf rd.recCls cvGs) (Level.zeronessOf elim) cvGs rd.recCls
      flushC
      streamRecsCheck (blockOpsC mode feR) feR pC.toBlockShape auxList.length pC.recs out
      flushC
      let recInfos := blockRecInfosT fe₂.find? (structWalkersC.resolve fe₂) pC.toBlockShape 0 out
      unless recInfos.all (fun r => ((fe₂.restrictTo vis₀).find? r.name).isNone) do
        throw blockWFErr
      pure (FEnv.pushAll recInfos fe₂)
  unless indShapeKeysNodup {} ((newConstsCAt vis₀ fe₃).map (·.name)) do
    throw blockWFErr
  let fe' ← checkBlockTablesF structWalkersC pC.toBlockShape
    (pC.members.zip (ctorsAs.zip sortsss)) fe₃
  unless newConstsWFCAt vis₂ fe' do throw blockWFErr
  pure fe'

private theorem constsResolveFP_congr {fe₁ fe₂ : FEnv md} (h : fe₁.find? = fe₂.find?) :
    ∀ e : Expr md, constsResolveFP fe₁ e = constsResolveFP fe₂ e
  | .bvar .. | .sort .. => rfl
  | .lit (.natVal _) .. => by simp [constsResolveFP, h]
  | .lit (.strVal _) .. => by simp [constsResolveFP, h]
  | .const .. => by simp [constsResolveFP, h]
  | .fvar _ ty .. => constsResolveFP_congr h ty
  | .app f a .. => by
    simp only [constsResolveFP, constsResolveFP_congr h f, constsResolveFP_congr h a]
  | .lam ty b _ .. => by
    simp only [constsResolveFP, constsResolveFP_congr h ty, constsResolveFP_congr h b]
  | .forallE ty b _ .. => by
    simp only [constsResolveFP, constsResolveFP_congr h ty, constsResolveFP_congr h b]
  | .letE ty v b .. => by
    simp only [constsResolveFP, constsResolveFP_congr h ty, constsResolveFP_congr h v,
      constsResolveFP_congr h b]
  | .proj _ _ sub .. => by
    simp only [constsResolveFP, h, constsResolveFP_congr h sub]

private theorem constsResolveFC_congr_find? {fe₁ fe₂ : FEnv md} (h : fe₁.find? = fe₂.find?)
    (e : Expr md) : constsResolveFC fe₁ e = constsResolveFC fe₂ e := by
  unfold constsResolveFC
  rw [Expr.resBool_eq, Expr.resBool_eq]
  exact constsResolveFP_congr h e

private theorem find?_restrictTo_push {fe : FEnv md} {ci : ConstantInfo md} {vis : Nat}
    (hvis : vis ≤ fe.visibleBelow) (hfr : (fe.restrictTo vis).find? ci.name = none) :
    ((fe.push ci).restrictTo vis).find? = (fe.restrictTo vis).find? := by
  funext n
  rw [FEnv.find?_eq_mergedIdxGet?, FEnv.find?_eq_mergedIdxGet?]
  change (match (fe.push ci).mergedIdxGet? n with
    | some (c, cj) => if c < vis then some cj else none
    | none => none) =
    match fe.mergedIdxGet? n with
    | some (c, cj) => if c < vis then some cj else none
    | none => none
  rw [FEnv.mergedIdxGet?_push]
  by_cases heq : ci.name = n
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte]
    have hlt : ¬(fe.visibleBelow < vis) := Nat.not_lt.mpr hvis
    simp only [hlt, ↓reduceIte]
    rw [FEnv.find?_eq_mergedIdxGet?] at hfr
    exact hfr.symm
  · have hne : (ci.name == n) = false := beq_false_of_ne heq
    simp only [hne, Bool.false_eq_true, ↓reduceIte]

private theorem find?_restrictTo_none_of_find?_none {fe : FEnv md} {vis : Nat} {n : Key md}
    (hvis : vis ≤ fe.visibleBelow) (h : fe.find? n = none) :
    (fe.restrictTo vis).find? n = none := by
  rw [FEnv.find?_eq_mergedIdxGet?] at h ⊢
  change (match fe.mergedIdxGet? n with
    | some (c, ci) => if c < vis then some ci else none
    | none => none) = none
  cases hm : fe.mergedIdxGet? n with
  | none => rfl
  | some p =>
    rw [hm] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hge
      have hge' : ¬(p.1 < vis) := fun hlt => hge (Nat.lt_of_lt_of_le hlt hvis)
      simp [hge']

private theorem checkCM_bind_ok {α β : Type} {x : CheckCM md α} {k : α → CheckCM md β}
    {s s' : CState md} {b : β} (h : (x >>= k) s = .ok (b, s')) :
    ∃ a s₁, x s = .ok (a, s₁) ∧ k a s₁ = .ok (b, s') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

private theorem checkCM_bind_eq {α β : Type} {x y : CheckCM md α} {f g : α → CheckCM md β}
    {s : CState md} (hxy : x s = y s)
    (hfg : ∀ a s₁, y s = .ok (a, s₁) → f a s₁ = g a s₁) :
    (x >>= f) s = (y >>= g) s := by
  simp only [bind, StateT.bind, Except.bind]
  rw [hxy]
  cases hy : y s with
  | error e => rfl
  | ok p => exact hfg p.1 p.2 hy

private theorem checkCM_bind_assoc {α β γ : Type} (x : CheckCM md α) (f : α → CheckCM md β)
    (g : β → CheckCM md γ) (s : CState md) :
    ((x >>= f) >>= g) s = (x >>= fun a => f a >>= g) s := by
  simp only [bind, StateT.bind, Except.bind]
  cases x s <;> rfl

private theorem checkCM_throw_bind_ne_ok {α β : Type} {e : CheckError md}
    {k : α → CheckCM md β} {s s' : CState md} {b : β}
    (h : (throw e >>= k) s = .ok (b, s')) : False := by
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, StateT.bind, Except.bind] at h

private theorem checkCM_throw_bind_eq {α β : Type} (e : CheckError md)
    (f g : α → CheckCM md β) (s : CState md) :
    (throw e >>= f) s = (throw e >>= g) s := by
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, StateT.bind, Except.bind]

private theorem checkCM_if_throw_ok {α : Type} {c : Prop} [Decidable c]
    {e : CheckError md} {k : Unit → CheckCM md α} {s s' : CState md} {a : α}
    (h : (if c then throw e >>= k else k ()) s = .ok (a, s')) :
    ¬c ∧ k () s = .ok (a, s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact False.elim (checkCM_throw_bind_ne_ok h)
  · simp only [hc, ↓reduceIte] at h
    exact ⟨hc, h⟩

private theorem checkCM_unless_throw_ok {α : Type} {c : Prop} [Decidable c]
    {e : CheckError md} {k : Unit → CheckCM md α} {s s' : CState md} {a : α}
    (h : (if c then k () else throw e >>= k) s = .ok (a, s')) :
    c ∧ k () s = .ok (a, s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h
    exact False.elim (checkCM_throw_bind_ne_ok h)

private theorem checkCM_if_eq {α : Type} {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂]
    {t₁ t₂ e₁ e₂ : CheckCM md α} {s : CState md}
    (hc : c₁ ↔ c₂) (ht : c₁ → t₁ s = t₂ s) (he : ¬c₁ → e₁ s = e₂ s) :
    (if c₁ then t₁ else e₁) s = (if c₂ then t₂ else e₂) s := by
  by_cases h : c₁
  · have h2 : c₂ := hc.mp h; simp only [h, h2, ↓reduceIte]; exact ht h
  · have h2 : ¬c₂ := fun x => h (hc.mpr x); simp only [h, h2, ↓reduceIte]; exact he h

private theorem checkCM_if_bind_assoc {α β : Type} (c : Prop) [Decidable c]
    (x y : CheckCM md α) (f : α → CheckCM md β) (s : CState md) :
    ((if c then x else y) >>= f) s = (if c then x >>= f else y >>= f) s := by
  by_cases h : c <;> simp [h]

private theorem checkConstantValF_fresh {ops : (CheckerOps md) (CheckCM md)}
    {fe : FEnv md} {cv cvA : ConstantVal md} {s s' : CState md}
    (h : checkConstantValF ops fe cv s = .ok (cvA, s')) :
    cvA.name = cv.name ∧ fe.find? cv.name = none := by
  unfold checkConstantValF at h
  have ⟨h1, h⟩ := checkCM_if_throw_ok h
  have hnone : fe.find? cv.name = none := Option.not_isSome_iff_eq_none.mp (by simpa using h1)
  have ⟨_, h⟩ := checkCM_if_throw_ok h
  have ⟨_, h⟩ := checkCM_if_throw_ok h
  have ⟨_, h⟩ := checkCM_unless_throw_ok h
  have ⟨_, h⟩ := checkCM_unless_throw_ok h
  have ⟨_, h⟩ := checkCM_if_throw_ok h
  obtain ⟨_, _, _, h⟩ := checkCM_bind_ok h
  have ⟨_, h⟩ := checkCM_unless_throw_ok h
  have ⟨_, h⟩ := checkCM_unless_throw_ok h
  obtain ⟨_, _, _, h⟩ := checkCM_bind_ok h
  obtain ⟨_, _, _, h⟩ := checkCM_bind_ok h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  exact ⟨rfl, hnone⟩

private theorem checkSumTeleF_fresh {ops : (CheckerOps md) (CheckCM md)}
    {fe : FEnv md} {cv cvTa₀ cvTa : ConstantVal md} {n : Nat} {u : Level} {s s' : CState md}
    (h0 : fe.find? cvTa₀.name = none)
    (h : checkSumTeleF ops fe cv n cvTa₀ s = .ok ((cvTa, u), s')) :
    fe.find? cvTa.name = none := by
  unfold checkSumTeleF at h
  cases hsp : cvTa₀.type.stripPis n with
  | none =>
    rw [hsp] at h; dsimp only at h
    obtain ⟨pw, s₁, _, h⟩ := checkCM_bind_ok h
    obtain ⟨cvA, s₂, hc, h⟩ := checkCM_bind_ok h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hnm, hfr⟩ := checkConstantValF_fresh hc
    rw [← h.1.1, hnm]; exact hfr
  | some p =>
    rcases p with ⟨bs, body⟩
    rw [hsp] at h
    cases body with
    | sort u' =>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1.1]; exact h0
    | _ =>
      dsimp only at h
      obtain ⟨pw, s₁, _, h⟩ := checkCM_bind_ok h
      obtain ⟨cvA, s₂, hc, h⟩ := checkCM_bind_ok h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hnm, hfr⟩ := checkConstantValF_fresh hc
      rw [← h.1.1, hnm]; exact hfr

private theorem checkBlockTeleF_fresh {ops : (CheckerOps md) (CheckCM md)}
    {fe : FEnv md} {nP : Nat} {ms : MemberShape md} {cvTa : ConstantVal md} {u : Level}
    {s s' : CState md}
    (h : checkBlockTeleF ops fe nP ms s = .ok ((cvTa, u), s')) :
    fe.find? cvTa.name = none := by
  unfold checkBlockTeleF at h
  obtain ⟨cvTa₀, s₁, hc, h⟩ := checkCM_bind_ok h
  obtain ⟨hnm, hfr⟩ := checkConstantValF_fresh hc
  obtain ⟨⟨cvT, u'⟩, s₂, ht, h⟩ := checkCM_bind_ok h
  have hfr1 := checkSumTeleF_fresh (by rw [hnm]; exact hfr) ht
  obtain ⟨_, s₃, _, h⟩ := checkCM_bind_ok h
  have ⟨_, h⟩ := checkCM_unless_throw_ok h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1.1]; exact hfr1

private theorem checkBlockTelesF_fresh {ops : (CheckerOps md) (CheckCM md)}
    {fe : FEnv md} {nP : Nat} :
    ∀ {mss : List (MemberShape md)} {res : List (ConstantVal md × Level)} {s s' : CState md},
      checkBlockTelesF ops fe nP mss s = .ok (res, s') →
      ∀ x ∈ res, fe.find? x.1.name = none
  | [], res, _, _, h => by
    unfold checkBlockTelesF at h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; intro _ hm; exact nomatch hm
  | ms :: rest, res, s, s', h => by
    unfold checkBlockTelesF at h
    obtain ⟨r, s₁, hr, h⟩ := checkCM_bind_ok h
    obtain ⟨rs, s₂, hrs, h⟩ := checkCM_bind_ok h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact checkBlockTeleF_fresh hr
    · exact checkBlockTelesF_fresh hrs x hx'

private theorem consBlockIndsF_props (p₁ : BlockShape md) (isRec : Bool) (vis : Nat) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) (fe : FEnv md),
      vis ≤ fe.visibleBelow →
      (∀ cv ∈ cvTas, (fe.restrictTo vis).find? cv.name = none) →
      vis ≤ (consBlockIndsF p₁ isRec cvTas i fe).visibleBelow ∧
      ((consBlockIndsF p₁ isRec cvTas i fe).restrictTo vis).find? = (fe.restrictTo vis).find? ∧
      (consBlockIndsF p₁ isRec cvTas i fe).visibleBelow = fe.visibleBelow + cvTas.length ∧
      ∃ added : List (ConstantInfo md),
        added.length = cvTas.length ∧
        (consBlockIndsF p₁ isRec cvTas i fe).env.consts = added ++ fe.env.consts ∧
        (∀ ci ∈ added, (fe.restrictTo vis).find? ci.name = none)
  | [], _, fe, hvis, _ => ⟨hvis, rfl, by simp [consBlockIndsF], [], rfl, rfl, fun _ h => nomatch h⟩
  | cvTa :: rest, i, fe, hvis, hfr => by
    unfold consBlockIndsF
    have hfr0 : (fe.restrictTo vis).find? cvTa.name = none := hfr cvTa List.mem_cons_self
    let ci0 : ConstantInfo md := .indInfo cvTa (blockCapsAt p₁ i isRec)
    have hci0 : ci0.name = cvTa.name := rfl
    have hfind1 : ((fe.push ci0).restrictTo vis).find? = (fe.restrictTo vis).find? :=
      find?_restrictTo_push hvis (by rw [hci0]; exact hfr0)
    have hvis1 : vis ≤ (fe.push ci0).visibleBelow := Nat.le_succ_of_le hvis
    have hfrRest : ∀ cv ∈ rest, ((fe.push ci0).restrictTo vis).find? cv.name = none := by
      intro cv hcv; rw [hfind1]; exact hfr cv (List.mem_cons_of_mem _ hcv)
    obtain ⟨hvis', hfind', hvb', added, hlen, hconsts, hadded⟩ :=
      consBlockIndsF_props p₁ isRec vis rest (i + 1) (fe.push ci0) hvis1 hfrRest
    refine ⟨hvis', hfind'.trans hfind1, ?_, added ++ [ci0], ?_, ?_, ?_⟩
    · rw [hvb']; simp only [FEnv.push, List.length_cons]; omega
    · simp [hlen]
    · rw [hconsts]; simp only [FEnv.push, List.append_assoc, List.singleton_append]
    · intro ci hci
      rcases List.mem_append.mp hci with h1 | h2
      · rw [← hfind1]; exact hadded ci h1
      · simp only [List.mem_singleton] at h2; subst h2; rw [hci0]; exact hfr0

private theorem checkBlockIndsF_props {ops : (CheckerOps md) (CheckCM md)}
    {fe fe₁ : FEnv md} {p : BlockParts md} {isRec : Bool}
    {cvTas : List (ConstantVal md)} {p₁ : BlockShape md} {s s' : CState md}
    (h : checkBlockIndsF ops fe p isRec s = .ok ((fe₁, cvTas, p₁), s')) :
    fe.visibleBelow ≤ fe₁.visibleBelow ∧
    (fe₁.restrictTo fe.visibleBelow).find? = fe.find? ∧
    ∃ added : List (ConstantInfo md),
      added.length = fe₁.visibleBelow - fe.visibleBelow ∧
      fe₁.env.consts = added ++ fe.env.consts ∧
      (∀ ci ∈ added, fe.find? ci.name = none) := by
  unfold checkBlockIndsF at h
  cases hm : p.members with
  | nil => rw [hm] at h; exact nomatch h
  | cons ms0 rest =>
    rw [hm] at h
    obtain ⟨⟨cvTa0, s0⟩, s₁, h0, h⟩ := checkCM_bind_ok h
    obtain ⟨cvs, s₂, h1, h⟩ := checkCM_bind_ok h
    obtain ⟨_, s₃, _, h⟩ := checkCM_bind_ok h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    have hfrAll : ∀ cv ∈ cvTa0 :: cvs.map Prod.fst, (fe.restrictTo fe.visibleBelow).find? cv.name = none := by
      intro cv hcv
      show fe.find? cv.name = none
      rcases List.mem_cons.mp hcv with rfl | hcv'
      · exact checkBlockTeleF_fresh h0
      · rcases List.mem_map.mp hcv' with ⟨x, hx, rfl⟩
        exact checkBlockTelesF_fresh h1 x hx
    obtain ⟨hvis, hfind, hvb, added, hlen, hconsts, hadded⟩ :=
      consBlockIndsF_props (p.toBlockShape.withSort s0) isRec fe.visibleBelow
        (cvTa0 :: cvs.map Prod.fst) 0 fe (Nat.le_refl _) hfrAll
    exact ⟨hvis, hfind, added, by rw [hlen, hvb]; omega, hconsts, hadded⟩

private theorem checkBlockCtorF_congr_fe0 {ops : (CheckerOps md) (CheckCM md)}
    {fe₀ fe₀' fe₁ : FEnv md} (hfind : fe₀'.find? = fe₀.find?)
    (p : BlockShape md) (ms : MemberShape md) (cvTa cvC : ConstantVal md) (nF : Nat) :
    checkBlockCtorF ops structWalkersC fe₀' fe₁ p ms cvTa cvC nF =
    checkBlockCtorF ops structWalkersC fe₀ fe₁ p ms cvTa cvC nF := by
  unfold checkBlockCtorF structWalkersC
  have hres : (fun e => constsResolveFC fe₀' e) = (fun e => constsResolveFC fe₀ e) := by
    funext e; exact constsResolveFC_congr_find? hfind e
  simp only [hres]

private theorem checkBlockMemberCtorsF_congr_fe0 {ops : (CheckerOps md) (CheckCM md)}
    {fe₀ fe₀' fe₁ : FEnv md} (hfind : fe₀'.find? = fe₀.find?)
    (p : BlockShape md) (ms : MemberShape md) (cvTa : ConstantVal md) :
    ∀ cs,
      checkBlockMemberCtorsF ops structWalkersC fe₀' fe₁ p ms cvTa cs =
      checkBlockMemberCtorsF ops structWalkersC fe₀ fe₁ p ms cvTa cs
  | [] => rfl
  | c :: cs => by
    unfold checkBlockMemberCtorsF
    rw [checkBlockCtorF_congr_fe0 hfind, checkBlockMemberCtorsF_congr_fe0 hfind]

private theorem checkBlockCtorsF_congr_fe0 {ops : (CheckerOps md) (CheckCM md)}
    {fe₀ fe₀' fe₁ : FEnv md} (hfind : fe₀'.find? = fe₀.find?) (p : BlockShape md) :
    ∀ xs,
      checkBlockCtorsF ops structWalkersC fe₀' fe₁ p xs =
      checkBlockCtorsF ops structWalkersC fe₀ fe₁ p xs
  | [] => rfl
  | (ms, cvTa) :: rest => by
    unfold checkBlockCtorsF
    rw [checkBlockMemberCtorsF_congr_fe0 hfind, checkBlockCtorsF_congr_fe0 hfind]

private theorem checkBlockCtorF_fresh {ops : (CheckerOps md) (CheckCM md)}
    {fe₀ fe₁ : FEnv md} {p : BlockShape md} {ms : MemberShape md}
    {cvTa cvC cvCa : ConstantVal md} {nF : Nat} {sorts : List Level} {sub : Bool}
    {s s' : CState md}
    (h : checkBlockCtorF ops structWalkersC fe₀ fe₁ p ms cvTa cvC nF s = .ok ((cvCa, sorts, sub), s')) :
    fe₁.find? cvCa.name = none := by
  unfold checkBlockCtorF at h
  obtain ⟨cvA, s₁, hc, h⟩ := checkCM_bind_ok h
  obtain ⟨hnm, hfr⟩ := checkConstantValF_fresh hc
  obtain ⟨_, _, _, h⟩ := checkCM_bind_ok h
  have ⟨_, h⟩ := checkCM_unless_throw_ok h
  obtain ⟨_, _, _, h⟩ := checkCM_bind_ok h
  obtain ⟨_, _, _, h⟩ := checkCM_bind_ok h
  obtain ⟨_, _, _, h⟩ := checkCM_bind_ok h
  obtain ⟨_, _, _, h⟩ := checkCM_bind_ok h
  have ⟨_, h⟩ := checkCM_unless_throw_ok h
  have ⟨_, h⟩ := checkCM_unless_throw_ok h
  have ⟨_, h⟩ := checkCM_unless_throw_ok h
  obtain ⟨_, _, _, h⟩ := checkCM_bind_ok h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1.1, hnm]; exact hfr

private theorem checkBlockMemberCtorsF_fresh {ops : (CheckerOps md) (CheckCM md)}
    {fe₀ fe₁ : FEnv md} {p : BlockShape md} {ms : MemberShape md} {cvTa : ConstantVal md} :
    ∀ {cs : List (ConstantVal md × Nat)} {ctorsA : List (ConstantVal md × Nat)}
      {sortss : List (List Level)} {sub : Bool} {s s' : CState md},
      checkBlockMemberCtorsF ops structWalkersC fe₀ fe₁ p ms cvTa cs s =
        .ok ((ctorsA, sortss, sub), s') →
      ∀ c ∈ ctorsA, fe₁.find? c.1.name = none
  | [], _, _, _, _, _, h => by
    unfold checkBlockMemberCtorsF at h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1.1]; intro _ hm; exact nomatch hm
  | c :: cs, _, _, _, s, s', h => by
    unfold checkBlockMemberCtorsF at h
    obtain ⟨⟨cvCa, sorts, sub1⟩, s₁, h1, h⟩ := checkCM_bind_ok h
    obtain ⟨⟨rest, srest, subRest⟩, s₂, h2, h⟩ := checkCM_bind_ok h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1.1]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact checkBlockCtorF_fresh h1
    · exact checkBlockMemberCtorsF_fresh h2 x hx'

private theorem checkBlockCtorsF_fresh {ops : (CheckerOps md) (CheckCM md)}
    {fe₀ fe₁ : FEnv md} {p : BlockShape md} :
    ∀ {xs : List (MemberShape md × ConstantVal md)}
      {ctorsAs : List (List (ConstantVal md × Nat))}
      {sortsss : List (List (List Level))} {sub : Bool} {s s' : CState md},
      checkBlockCtorsF ops structWalkersC fe₀ fe₁ p xs s = .ok ((ctorsAs, sortsss, sub), s') →
      ∀ cs ∈ ctorsAs, ∀ c ∈ cs, fe₁.find? c.1.name = none
  | [], _, _, _, _, _, h => by
    unfold checkBlockCtorsF at h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1.1]; intro _ hm; exact nomatch hm
  | (ms, cvTa) :: rest, _, _, _, s, s', h => by
    unfold checkBlockCtorsF at h
    obtain ⟨⟨ctorsA, sortss, sub1⟩, s₁, h1, h⟩ := checkCM_bind_ok h
    obtain ⟨⟨restC, restS, restSub⟩, s₂, h2, h⟩ := checkCM_bind_ok h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1.1]
    intro cs hcs
    rcases List.mem_cons.mp hcs with rfl | hcs'
    · exact checkBlockMemberCtorsF_fresh h1
    · exact checkBlockCtorsF_fresh h2 cs hcs'

private theorem consSumCtorsF_props (nP vis : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)) (fe : FEnv md),
      vis ≤ fe.visibleBelow →
      (∀ c ∈ cs, (fe.restrictTo vis).find? c.1.name = none) →
      vis ≤ (consSumCtorsF nP cs fe).visibleBelow ∧
      ((consSumCtorsF nP cs fe).restrictTo vis).find? = (fe.restrictTo vis).find? ∧
      (consSumCtorsF nP cs fe).visibleBelow = fe.visibleBelow + cs.length ∧
      ∃ added : List (ConstantInfo md),
        added.length = cs.length ∧
        (consSumCtorsF nP cs fe).env.consts = added ++ fe.env.consts ∧
        (∀ ci ∈ added, (fe.restrictTo vis).find? ci.name = none)
  | [], fe, hvis, _ => ⟨hvis, rfl, by simp [consSumCtorsF], [], rfl, rfl, fun _ h => nomatch h⟩
  | c :: cs, fe, hvis, hfr => by
    unfold consSumCtorsF
    have hfr0 : (fe.restrictTo vis).find? c.1.name = none := hfr c List.mem_cons_self
    let ci0 : ConstantInfo md := .ctorInfo c.1 nP c.2
    have hci0 : ci0.name = c.1.name := rfl
    have hfind1 : ((fe.push ci0).restrictTo vis).find? = (fe.restrictTo vis).find? :=
      find?_restrictTo_push hvis (by rw [hci0]; exact hfr0)
    have hvis1 : vis ≤ (fe.push ci0).visibleBelow := Nat.le_succ_of_le hvis
    have hfrRest : ∀ x ∈ cs, ((fe.push ci0).restrictTo vis).find? x.1.name = none := by
      intro x hx; rw [hfind1]; exact hfr x (List.mem_cons_of_mem _ hx)
    obtain ⟨hvis', hfind', hvb', added, hlen, hconsts, hadded⟩ :=
      consSumCtorsF_props nP vis cs (fe.push ci0) hvis1 hfrRest
    refine ⟨hvis', hfind'.trans hfind1, ?_, added ++ [ci0], ?_, ?_, ?_⟩
    · rw [hvb']; simp only [FEnv.push, List.length_cons]; omega
    · simp [hlen]
    · rw [hconsts]; simp only [FEnv.push, List.append_assoc, List.singleton_append]
    · intro ci hci
      rcases List.mem_append.mp hci with h1 | h2
      · rw [← hfind1]; exact hadded ci h1
      · simp only [List.mem_singleton] at h2; subst h2; rw [hci0]; exact hfr0

private theorem consBlockCtorsF_props (nP vis : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) (fe : FEnv md),
      vis ≤ fe.visibleBelow →
      (∀ cs ∈ css, ∀ c ∈ cs, (fe.restrictTo vis).find? c.1.name = none) →
      vis ≤ (consBlockCtorsF nP css fe).visibleBelow ∧
      ((consBlockCtorsF nP css fe).restrictTo vis).find? = (fe.restrictTo vis).find? ∧
      ∃ added : List (ConstantInfo md),
        (consBlockCtorsF nP css fe).visibleBelow = fe.visibleBelow + added.length ∧
        (consBlockCtorsF nP css fe).env.consts = added ++ fe.env.consts ∧
        (∀ ci ∈ added, (fe.restrictTo vis).find? ci.name = none)
  | [], fe, hvis, _ => ⟨hvis, rfl, [], by simp [consBlockCtorsF], rfl, fun _ h => nomatch h⟩
  | cs :: rest, fe, hvis, hfr => by
    unfold consBlockCtorsF
    obtain ⟨hvis1, hfind1, hvb1, added1, hlen1, hconsts1, hadded1⟩ :=
      consSumCtorsF_props nP vis cs fe hvis (hfr cs List.mem_cons_self)
    have hfrRest : ∀ ds ∈ rest, ∀ c ∈ ds,
        ((consSumCtorsF nP cs fe).restrictTo vis).find? c.1.name = none := by
      intro ds hds c hc; rw [hfind1]; exact hfr ds (List.mem_cons_of_mem _ hds) c hc
    obtain ⟨hvis2, hfind2, added2, hvb2, hconsts2, hadded2⟩ :=
      consBlockCtorsF_props nP vis rest (consSumCtorsF nP cs fe) hvis1 hfrRest
    refine ⟨hvis2, hfind2.trans hfind1, added2 ++ added1, ?_, ?_, ?_⟩
    · simp only [List.length_append]; omega
    · rw [hconsts2, hconsts1, List.append_assoc]
    · intro ci hci
      rcases List.mem_append.mp hci with h1 | h2
      · rw [← hfind1]; exact hadded2 ci h1
      · exact hadded1 ci h2

private theorem pushAll_props :
    ∀ (cis : List (ConstantInfo md)) (fe : FEnv md),
      (FEnv.pushAll cis fe).visibleBelow = fe.visibleBelow + cis.length ∧
      (FEnv.pushAll cis fe).env.consts = cis.reverse ++ fe.env.consts
  | [], fe => ⟨by simp [FEnv.pushAll], rfl⟩
  | ci :: rest, fe => by
    unfold FEnv.pushAll
    obtain ⟨hvb, hconsts⟩ := pushAll_props rest (fe.push ci)
    refine ⟨?_, ?_⟩
    · rw [hvb]; simp only [FEnv.push, List.length_cons]; omega
    · rw [hconsts]; simp only [FEnv.push, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem pushAll_eq_mk_none :
    ∀ (cis : List (ConstantInfo md)) (fe : FEnv md), fe.overlay = none → fe.frozen = none →
      FEnv.pushAll cis fe =
        ⟨⟨cis.reverse ++ fe.env.consts⟩, pushAllIdx cis fe.visibleBelow fe.idx,
         fe.visibleBelow + cis.length, none, none, frozenOK_none⟩
  | [], fe, hov, hfroz => by
    cases fe with | mk env idx vis ov froz hf => cases env; cases hov; cases hfroz; simp [FEnv.pushAll, pushAllIdx]
  | ci :: rest, fe, hov, _ => by
    unfold FEnv.pushAll pushAllIdx
    have hov' : (fe.push ci).overlay = none := by simp [FEnv.push, hov]
    have hfroz' : (fe.push ci).frozen = none := rfl
    rw [pushAll_eq_mk_none rest (fe.push ci) hov' hfroz']
    simp only [FEnv.push, hov, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons]
    congr 1; omega

private theorem pushAll_eq_mk_some :
    ∀ (cis : List (ConstantInfo md)) (fe : FEnv md)
      (ov : Std.HashMap (Key md) (Nat × ConstantInfo md)), fe.overlay = some ov → fe.frozen = none →
      FEnv.pushAll cis fe =
        ⟨⟨cis.reverse ++ fe.env.consts⟩, fe.idx,
         fe.visibleBelow + cis.length, some (pushAllIdx cis fe.visibleBelow ov), none, frozenOK_none⟩
  | [], fe, ov, hov, hfroz => by
    cases fe with | mk env idx vis ov' froz hf => cases env; cases hov; cases hfroz; simp [FEnv.pushAll, pushAllIdx]
  | ci :: rest, fe, ov, hov, _ => by
    unfold FEnv.pushAll pushAllIdx
    have hov' : (fe.push ci).overlay = some (ov.insert ci.name (fe.visibleBelow, ci)) := by
      simp [FEnv.push, hov]
    have hfroz' : (fe.push ci).frozen = none := rfl
    rw [pushAll_eq_mk_some rest (fe.push ci) _ hov' hfroz']
    simp only [FEnv.push, hov, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons]
    congr 1; omega

private theorem consBlockRecsBareF_eq_pushAll (p : BlockShape md) :
    ∀ (m : Nat) (xs : List (ConstantVal md × Nat)) (fe : FEnv md),
      consBlockRecsBareF p m xs fe = FEnv.pushAll (bareRecInfos p m xs) fe
  | _, [], _ => rfl
  | m, (cvRa, _) :: rest, fe => by
    unfold consBlockRecsBareF bareRecInfos FEnv.pushAll
    exact consBlockRecsBareF_eq_pushAll p (m + 1) rest _

private theorem find?_restrictTo_pushAll {vis : Nat} :
    ∀ (cis : List (ConstantInfo md)) (fe : FEnv md),
      vis ≤ fe.visibleBelow →
      (∀ ci ∈ cis, (fe.restrictTo vis).find? ci.name = none) →
      ((FEnv.pushAll cis fe).restrictTo vis).find? = (fe.restrictTo vis).find?
  | [], _, _, _ => rfl
  | ci :: rest, fe, hvis, hfr => by
    unfold FEnv.pushAll
    have h1 := find?_restrictTo_push hvis (hfr ci List.mem_cons_self)
    have hfrRest : ∀ c ∈ rest, ((fe.push ci).restrictTo vis).find? c.name = none := by
      intro c hc; rw [h1]; exact hfr c (List.mem_cons_of_mem _ hc)
    exact (find?_restrictTo_pushAll rest (fe.push ci) (Nat.le_succ_of_le hvis) hfrRest).trans h1

private theorem find?_none_of_contains_false {fe : FEnv md} {k : Key md}
    (hov : fe.overlay = none) (h : fe.idx.contains k = false) : fe.find? k = none := by
  unfold FEnv.find?
  rw [hov]
  cases hget : fe.idx[k]? with
  | none => rfl
  | some v =>
    have hmem : k ∈ fe.idx := Std.HashMap.getElem?_eq_some_iff.mp hget |>.1
    have ht : fe.idx.contains k = true := Std.HashMap.contains_iff_mem.mpr hmem
    rw [h] at ht; cases ht

private theorem restrictTo_find?_self (fe : FEnv md) :
    (fe.restrictTo fe.visibleBelow).find? = fe.find? := rfl

private theorem classRuleOk_congr_feT {feT₁ feT₂ feR : FEnv md}
    (h : feT₁.find? = feT₂.find?) (ops : CheckerOps md (CheckCM md))
    (cvR : ConstantVal md) (pw : PropWhen) (n : Nat) (gen : Expr md) (s : CState md) :
    classRuleOk ops structWalkersC feT₁ feR cvR pw n gen s =
      classRuleOk ops structWalkersC feT₂ feR cvR pw n gen s := by
  unfold classRuleOk
  refine checkCM_if_eq Iff.rfl (fun _ => ?_) (fun _ => checkCM_throw_bind_eq _ _ _ _)
  refine checkCM_bind_eq rfl fun genA s₁ _ => ?_
  refine checkCM_if_eq Iff.rfl (fun _ => ?_) (fun _ => checkCM_throw_bind_eq _ _ _ _)
  refine checkCM_if_eq Iff.rfl (fun _ => ?_) (fun _ => checkCM_throw_bind_eq _ _ _ _)
  refine checkCM_bind_eq rfl fun _ s₂ _ => ?_
  refine checkCM_bind_eq rfl fun ⟨rbs, _⟩ s₃ _ => ?_
  have hRes : rbs.all (fun b => structWalkersC.resolve feT₁ b.1) =
      rbs.all (fun b => structWalkersC.resolve feT₂ b.1) := by
    congr 1; funext b; exact constsResolveFC_congr_find? h b.1
  refine checkCM_if_eq (by rw [hRes]) (fun _ => rfl) (fun _ => checkCM_throw_bind_eq _ _ _ _)

private theorem classRulesOk_congr_feT {feT₁ feT₂ feR : FEnv md}
    (h : feT₁.find? = feT₂.find?) (ops : CheckerOps md (CheckCM md))
    (g : ClassGen md) (recOf : Nat → Option (Key md)) (cvR : ConstantVal md)
    (pw : PropWhen) (c : Nat) :
    ∀ (xs : List (ClassCtor md)) (s : CState md),
      classRulesOk ops structWalkersC feT₁ feR g recOf cvR pw c xs s =
        classRulesOk ops structWalkersC feT₂ feR g recOf cvR pw c xs s
  | [], _ => rfl
  | x :: xs, s => by
    unfold classRulesOk
    refine checkCM_bind_eq rfl fun gen s₁ _ => ?_
    refine checkCM_bind_eq (classRuleOk_congr_feT h ops cvR pw _ gen s₁) fun r s₂ _ => ?_
    exact checkCM_bind_eq (classRulesOk_congr_feT h ops g recOf cvR pw c xs s₂) fun _ _ _ => rfl

private theorem classRecsRulesOk_congr_feT {feT₁ feT₂ feR : FEnv md}
    (h : feT₁.find? = feT₂.find?) (ops : CheckerOps md (CheckCM md))
    (g : ClassGen md) (recOf : Nat → Option (Key md)) (pw : PropWhen) :
    ∀ (cvs : List (ConstantVal md)) (cs : List Nat) (s : CState md),
      classRecsRulesOk ops structWalkersC feT₁ feR g recOf pw cvs cs s =
        classRecsRulesOk ops structWalkersC feT₂ feR g recOf pw cvs cs s
  | cvG :: cvs, c :: cs, s => by
    unfold classRecsRulesOk
    refine checkCM_bind_eq (classRulesOk_congr_feT h ops g recOf cvG pw c _ s) fun _ s₁ _ => ?_
    exact checkCM_bind_eq (classRecsRulesOk_congr_feT h ops g recOf pw cvs cs s₁) fun _ _ _ => rfl
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

private theorem classRecsRulesOk_names (ops : CheckerOps md (CheckCM md))
    (w : StructWalkers md) (feT feR : FEnv md)
    (g : ClassGen md) (recOf : Nat → Option (Key md)) (pw : PropWhen) :
    ∀ (cvs : List (ConstantVal md)) (cs : List Nat) {s s' : CState md}
      {out : List (ConstantVal md × TargetMajor md × List (Expr md))},
      classRecsRulesOk ops w feT feR g recOf pw cvs cs s = .ok (out, s') →
      out.map (·.1.name) = (cvs.zip cs).map (·.1.name)
  | [], _, _, _, _, h => by
    simp [classRecsRulesOk, pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, _⟩ := h; rfl
  | _ :: _, [], _, _, _, h => by
    simp [classRecsRulesOk, pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, _⟩ := h; rfl
  | cvG :: cvs, c :: cs, s, s', out, h => by
    unfold classRecsRulesOk at h
    obtain ⟨rhss, s₁, _, h⟩ := checkCM_bind_ok h
    obtain ⟨xs, s₂, hxs, h⟩ := checkCM_bind_ok h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    simp [classRecsRulesOk_names ops w feT feR g recOf pw cvs cs hxs]

private theorem bareRecInfos_names (p : BlockShape md) :
    ∀ (m : Nat) (xs : List (ConstantVal md × Nat)),
      (bareRecInfos p m xs).map (·.name) = xs.map (·.1.name)
  | _, [] => rfl
  | m, (cv, _) :: rest => by
    unfold bareRecInfos
    simp only [List.map_cons, ConstantInfo.name, ConstantInfo.toConstantVal]
    exact congrArg (cv.name :: ·) (bareRecInfos_names p (m + 1) rest)

private theorem blockRecInfosT_names (find? : Key md → Option (ConstantInfo md))
    (resolves : Expr md → Bool) (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))),
      (blockRecInfosT find? resolves p m out).map (·.name) = out.map (·.1.name)
  | _, [] => rfl
  | m, (cv, M, rhss) :: rest => by
    unfold blockRecInfosT
    simp only [List.map_cons, ConstantInfo.name, ConstantInfo.toConstantVal]
    exact congrArg (cv.name :: ·) (blockRecInfosT_names find? resolves p (m + 1) rest)

private theorem checkCM_pure_bind {α β : Type} (a : α) (f : α → CheckCM md β) (s : CState md) :
    (pure a >>= f) s = f a s := rfl

private theorem checkBlockIndsCore_eq (mode : CheckMode) (fe : FEnv md)
    (p : BlockParts md) (isRec : Bool) :
    ((checkBlockIndsCore mode fe p >>= fun (cvTas, p₁) =>
      pure (consBlockIndsF p₁ isRec cvTas 0 fe, cvTas, p₁)) : CheckCM md _) =
      checkBlockIndsF (blockOpsC mode fe) fe p isRec := by
  funext s
  unfold checkBlockIndsCore checkBlockIndsF
  cases p.members with
  | nil => rfl
  | cons ms0 rest =>
    rw [checkCM_bind_assoc]
    refine checkCM_bind_eq rfl fun ⟨cvTa0, s0⟩ s₁ _ => ?_
    rw [checkCM_bind_assoc]
    refine checkCM_bind_eq rfl fun cvs s₂ _ => ?_
    rw [checkCM_bind_assoc]
    refine checkCM_bind_eq rfl fun _ s₃ _ => ?_
    rfl

section HashMapOverwrite
open Std.DHashMap.Internal

variable {α : Type} {β : Type} [BEq α] [LawfulBEq α] [Hashable α]

omit [Hashable α] in
private theorem assocList_replace_cons_self (k : α) (v₁ v₂ : β) (l : AssocList α (fun _ => β)) :
    AssocList.replace k v₂ (AssocList.cons k v₁ l) = AssocList.cons k v₂ l := by
  simp [AssocList.replace]

omit [Hashable α] in
private theorem assocList_replace_cons_ne {k₁ k₂ : α} (hne : k₁ ≠ k₂) (v₁ v₂ : β)
    (l : AssocList α (fun _ => β)) :
    AssocList.replace k₁ v₂ (AssocList.cons k₂ v₁ l) =
      AssocList.cons k₂ v₁ (AssocList.replace k₁ v₂ l) := by
  have hbeq : (k₂ == k₁) = false := beq_false_of_ne hne.symm
  simp [AssocList.replace, hbeq]

omit [Hashable α] in
private theorem assocList_contains_cons_ne {k₁ k₂ : α} (hne : k₁ ≠ k₂) (v : β)
    (l : AssocList α (fun _ => β)) :
    AssocList.contains k₁ (AssocList.cons k₂ v l) = AssocList.contains k₁ l := by
  have hbeq : (k₂ == k₁) = false := beq_false_of_ne hne.symm
  simp [AssocList.contains, hbeq]

omit [Hashable α] in
private theorem assocList_contains_replace (k₁ k₂ : α) (v : β) (l : AssocList α (fun _ => β)) :
    AssocList.contains k₁ (AssocList.replace k₂ v l) = AssocList.contains k₁ l := by
  induction l with
  | nil => rfl
  | cons a b rest ih =>
    by_cases h : (a == k₂) = true
    · have ha : a = k₂ := eq_of_beq h
      subst ha
      simp [AssocList.replace, AssocList.contains]
    · have hf : (a == k₂) = false := Bool.eq_false_iff.mpr h
      simp [AssocList.replace, hf, AssocList.contains]

private theorem nb_mono {a b : Nat} (h : a ≤ b) :
    numBucketsForCapacity a ≤ numBucketsForCapacity b := by
  unfold numBucketsForCapacity
  omega

private theorem mkIdx_eq {n₁ n₂ : Nat} {h₁ : 0 < n₁} {h₂ : 0 < n₂} (hn : n₁ = n₂) (u : UInt64) :
    (mkIdx n₁ h₁ u).1.toNat = (mkIdx n₂ h₂ u).1.toNat := by
  subst hn; rfl

private theorem uget_eq_get {γ : Type} (a : Array γ) (i : USize) (h : i.toNat < a.size) :
    a[i]'h = a[i.toNat]'h := rfl

private def raw0_contains (m : Raw₀ α (fun _ => β)) (k : α) : Bool :=
  AssocList.contains k
    (m.1.buckets[(mkIdx m.1.buckets.size m.2 (hash k)).1.toNat]'(mkIdx m.1.buckets.size m.2 (hash k)).2)

omit [LawfulBEq α] in
private theorem raw0_insert_absent (m : Raw₀ α (fun _ => β)) (k : α) (v : β)
    (habs : raw0_contains m k = false)
    (hcap : numBucketsForCapacity (m.1.size + 1) ≤ m.1.buckets.size) :
    (m.insert k v).1 =
      { size := m.1.size + 1
        buckets := m.1.buckets.set (mkIdx m.1.buckets.size m.2 (hash k)).1.toNat
          (AssocList.cons k v
            (m.1.buckets[(mkIdx m.1.buckets.size m.2 (hash k)).1.toNat]'(mkIdx m.1.buckets.size m.2 (hash k)).2))
          (mkIdx m.1.buckets.size m.2 (hash k)).2 } := by
  rcases m with ⟨⟨sz, bkts⟩, hm⟩
  unfold raw0_contains at habs
  dsimp only [Raw₀.insert, Raw₀.expandIfNecessary, Array.uset] at habs ⊢
  simp only [uget_eq_get, habs, Bool.false_eq_true, ↓reduceIte, Array.size_set, hcap]

omit [LawfulBEq α] in
private theorem raw0_insert_present (m : Raw₀ α (fun _ => β)) (k : α) (v : β)
    (hpres : raw0_contains m k = true) :
    (m.insert k v).1 =
      { size := m.1.size
        buckets := m.1.buckets.set (mkIdx m.1.buckets.size m.2 (hash k)).1.toNat
          (AssocList.replace k v
            (m.1.buckets[(mkIdx m.1.buckets.size m.2 (hash k)).1.toNat]'(mkIdx m.1.buckets.size m.2 (hash k)).2))
          (mkIdx m.1.buckets.size m.2 (hash k)).2 } := by
  rcases m with ⟨⟨sz, bkts⟩, hm⟩
  unfold raw0_contains at hpres
  dsimp only [Raw₀.insert, Array.uset] at hpres ⊢
  simp only [uget_eq_get, hpres, ↓reduceIte, Array.set_set]

private theorem raw0_contains_insert_absent {m : Raw₀ α (fun _ => β)} {k₁ k₂ : α} {v : β}
    (habs : raw0_contains m k₂ = false)
    (hcap : numBucketsForCapacity (m.1.size + 1) ≤ m.1.buckets.size) :
    raw0_contains (m.insert k₂ v) k₁ = (if k₁ == k₂ then true else raw0_contains m k₁) := by
  have h1 := raw0_insert_absent m k₂ v habs hcap
  unfold raw0_contains
  rcases hm : m.insert k₂ v with ⟨r, hr⟩
  rw [hm] at h1
  dsimp only at h1 ⊢
  subst h1
  dsimp only
  have hsz : (m.1.buckets.set (mkIdx m.1.buckets.size m.2 (hash k₂)).1.toNat
      (AssocList.cons k₂ v (m.1.buckets[(mkIdx m.1.buckets.size m.2 (hash k₂)).1.toNat]'(mkIdx m.1.buckets.size m.2 (hash k₂)).2))
      (mkIdx m.1.buckets.size m.2 (hash k₂)).2).size = m.1.buckets.size := by simp
  have hidx := mkIdx_eq (h₁ := hr) (h₂ := m.2) hsz (hash k₁)
  simp only [hidx]
  by_cases hkeq : k₁ = k₂
  · subst hkeq
    simp [Array.getElem_set_self]
  · have hbeq : (k₁ == k₂) = false := beq_false_of_ne hkeq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hib : (mkIdx m.1.buckets.size m.2 (hash k₁)).1.toNat =
        (mkIdx m.1.buckets.size m.2 (hash k₂)).1.toNat
    · simp only [hib, Array.getElem_set_self, assocList_contains_cons_ne hkeq]
    · simp only [Array.getElem_set, Ne.symm hib, ↓reduceIte]

private theorem raw0_contains_insert_present {m : Raw₀ α (fun _ => β)} {k₁ k₂ : α} {v : β}
    (hpres : raw0_contains m k₂ = true) :
    raw0_contains (m.insert k₂ v) k₁ = raw0_contains m k₁ := by
  have h1 := raw0_insert_present m k₂ v hpres
  unfold raw0_contains
  rcases hm : m.insert k₂ v with ⟨r, hr⟩
  rw [hm] at h1
  dsimp only at h1 ⊢
  subst h1
  dsimp only
  have hsz : (m.1.buckets.set (mkIdx m.1.buckets.size m.2 (hash k₂)).1.toNat
      (AssocList.replace k₂ v (m.1.buckets[(mkIdx m.1.buckets.size m.2 (hash k₂)).1.toNat]'(mkIdx m.1.buckets.size m.2 (hash k₂)).2))
      (mkIdx m.1.buckets.size m.2 (hash k₂)).2).size = m.1.buckets.size := by simp
  have hidx := mkIdx_eq (h₁ := hr) (h₂ := m.2) hsz (hash k₁)
  simp only [hidx]
  by_cases hib : (mkIdx m.1.buckets.size m.2 (hash k₁)).1.toNat =
      (mkIdx m.1.buckets.size m.2 (hash k₂)).1.toNat
  · simp only [hib, Array.getElem_set_self, assocList_contains_replace]
  · simp only [Array.getElem_set, Ne.symm hib, ↓reduceIte]

private theorem raw0_insert_self_replace (m : Raw₀ α (fun _ => β)) (k : α) (v₁ v₂ : β)
    (habs : raw0_contains m k = false)
    (hcap : numBucketsForCapacity (m.1.size + 1) ≤ m.1.buckets.size) :
    (m.insert k v₁).insert k v₂ = m.insert k v₂ := by
  have h1 := raw0_insert_absent m k v₁ habs hcap
  have h2 := raw0_insert_absent m k v₂ habs hcap
  have hpres : raw0_contains (m.insert k v₁) k = true := by
    rw [raw0_contains_insert_absent habs hcap]; simp
  have h3 := raw0_insert_present (m.insert k v₁) k v₂ hpres
  apply Subtype.ext
  rw [h3, h2]
  rcases hm1 : m.insert k v₁ with ⟨r1, hr1⟩
  rw [hm1] at h1
  dsimp only at h1 ⊢
  subst h1
  dsimp only
  have hsz : (m.1.buckets.set (mkIdx m.1.buckets.size m.2 (hash k)).1.toNat
      (AssocList.cons k v₁ (m.1.buckets[(mkIdx m.1.buckets.size m.2 (hash k)).1.toNat]'(mkIdx m.1.buckets.size m.2 (hash k)).2))
      (mkIdx m.1.buckets.size m.2 (hash k)).2).size = m.1.buckets.size := by simp
  have hidx := mkIdx_eq (h₁ := hr1) (h₂ := m.2) hsz (hash k)
  simp only [hidx, Array.getElem_set_self, assocList_replace_cons_self, Array.set_set]

private theorem raw0_replace_comm (m : Raw₀ α (fun _ => β)) (k₁ k₂ : α) (v₂ w₁ : β)
    (hne : k₁ ≠ k₂)
    (h1 : raw0_contains m k₁ = true)
    (h2 : raw0_contains m k₂ = false)
    (hcap : numBucketsForCapacity (m.1.size + 1) ≤ m.1.buckets.size) :
    (m.insert k₂ v₂).insert k₁ w₁ = (m.insert k₁ w₁).insert k₂ v₂ := by
  have ha1 := raw0_insert_absent m k₂ v₂ h2 hcap
  have hp1 := raw0_insert_present m k₁ w₁ h1
  have h1' : raw0_contains (m.insert k₂ v₂) k₁ = true := by
    rw [raw0_contains_insert_absent h2 hcap, beq_false_of_ne hne]; exact h1
  have h2' : raw0_contains (m.insert k₁ w₁) k₂ = false := by
    rw [raw0_contains_insert_present h1]; exact h2
  have hcap' : numBucketsForCapacity ((m.insert k₁ w₁).1.size + 1) ≤ (m.insert k₁ w₁).1.buckets.size := by
    rw [hp1]; simpa using hcap
  have hl := raw0_insert_present (m.insert k₂ v₂) k₁ w₁ h1'
  have hr := raw0_insert_absent (m.insert k₁ w₁) k₂ v₂ h2' hcap'
  apply Subtype.ext
  rw [hl, hr]
  rcases hmA : m.insert k₂ v₂ with ⟨rA, hrA⟩
  rcases hmP : m.insert k₁ w₁ with ⟨rP, hrP⟩
  rw [hmA] at ha1; rw [hmP] at hp1
  dsimp only at ha1 hp1 ⊢
  subst ha1; subst hp1
  dsimp only
  have hszA : (m.1.buckets.set (mkIdx m.1.buckets.size m.2 (hash k₂)).1.toNat
      (AssocList.cons k₂ v₂ (m.1.buckets[(mkIdx m.1.buckets.size m.2 (hash k₂)).1.toNat]'(mkIdx m.1.buckets.size m.2 (hash k₂)).2))
      (mkIdx m.1.buckets.size m.2 (hash k₂)).2).size = m.1.buckets.size := by simp
  have hszP : (m.1.buckets.set (mkIdx m.1.buckets.size m.2 (hash k₁)).1.toNat
      (AssocList.replace k₁ w₁ (m.1.buckets[(mkIdx m.1.buckets.size m.2 (hash k₁)).1.toNat]'(mkIdx m.1.buckets.size m.2 (hash k₁)).2))
      (mkIdx m.1.buckets.size m.2 (hash k₁)).2).size = m.1.buckets.size := by simp
  have hidxA := mkIdx_eq (h₁ := hrA) (h₂ := m.2) hszA (hash k₁)
  have hidxP := mkIdx_eq (h₁ := hrP) (h₂ := m.2) hszP (hash k₂)
  simp only [hidxA, hidxP]
  by_cases hib : (mkIdx m.1.buckets.size m.2 (hash k₁)).1.toNat =
      (mkIdx m.1.buckets.size m.2 (hash k₂)).1.toNat
  · simp only [hib, Array.getElem_set_self, assocList_replace_cons_ne hne, Array.set_set]
  · simp only [Array.getElem_set, Ne.symm hib, hib, ↓reduceIte]
    congr 1
    exact Array.set_comm _ _ (Ne.symm hib)

private def raw0_insertList (m : Raw₀ α (fun _ => β)) : List (α × β) → Raw₀ α (fun _ => β)
  | [] => m
  | (k, v) :: rest => raw0_insertList (m.insert k v) rest

private theorem raw0_insertList_replace_comm (k₁ : α) (w₁ : β) :
    ∀ (xs : List (α × β)) (m : Raw₀ α (fun _ => β)),
      k₁ ∉ xs.map Prod.fst →
      (xs.map Prod.fst).Nodup →
      (∀ p ∈ xs, raw0_contains m p.1 = false) →
      raw0_contains m k₁ = true →
      numBucketsForCapacity (m.1.size + xs.length) ≤ m.1.buckets.size →
      (raw0_insertList m xs).insert k₁ w₁ = raw0_insertList (m.insert k₁ w₁) xs
  | [], _, _, _, _, _, _ => rfl
  | (k, v) :: rest, m, hnin, hnd, habs, h1, hcap => by
    rw [List.map_cons, List.mem_cons, not_or] at hnin
    rw [List.map_cons, List.nodup_cons] at hnd
    have hk : raw0_contains m k = false := habs (k, v) List.mem_cons_self
    have hcap1 : numBucketsForCapacity (m.1.size + 1) ≤ m.1.buckets.size :=
      Nat.le_trans (nb_mono (by simp)) hcap
    have h1' : raw0_contains (m.insert k v) k₁ = true := by
      rw [raw0_contains_insert_absent hk hcap1, beq_false_of_ne hnin.1]; exact h1
    have hsz : (m.insert k v).1.size = m.1.size + 1 := by
      rw [raw0_insert_absent m k v hk hcap1]
    have hbkts : (m.insert k v).1.buckets.size = m.1.buckets.size := by
      rw [raw0_insert_absent m k v hk hcap1]; simp
    have hcapRest : numBucketsForCapacity ((m.insert k v).1.size + rest.length) ≤ (m.insert k v).1.buckets.size := by
      rw [hsz, hbkts]; simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hcap
    have habsRest : ∀ p ∈ rest, raw0_contains (m.insert k v) p.1 = false := by
      intro p hp
      rw [raw0_contains_insert_absent hk hcap1]
      have hne : p.1 ≠ k := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [beq_false_of_ne hne]; exact habs p (List.mem_cons_of_mem _ hp)
    dsimp only [raw0_insertList]
    rw [raw0_insertList_replace_comm k₁ w₁ rest (m.insert k v) hnin.2 hnd.2 habsRest h1' hcapRest]
    rw [raw0_replace_comm m k₁ k v w₁ hnin.1 h1 hk hcap1]

private theorem raw0_overwrite_list :
    ∀ (bare real : List (α × β)) (m : Raw₀ α (fun _ => β)),
      bare.map Prod.fst = real.map Prod.fst →
      (bare.map Prod.fst).Nodup →
      (∀ p ∈ bare, raw0_contains m p.1 = false) →
      numBucketsForCapacity (m.1.size + bare.length) ≤ m.1.buckets.size →
      raw0_insertList (raw0_insertList m bare) real = raw0_insertList m real
  | [], [], _, _, _, _, _ => rfl
  | (k, v) :: bare, (k', w) :: real, m, hkeys, hnd, habs, hcap => by
    simp only [List.map_cons, List.cons.injEq] at hkeys
    obtain ⟨rfl, hkeysRest⟩ := hkeys
    rw [List.map_cons, List.nodup_cons] at hnd
    have hk : raw0_contains m k = false := habs (k, v) List.mem_cons_self
    have hcap1 : numBucketsForCapacity (m.1.size + 1) ≤ m.1.buckets.size :=
      Nat.le_trans (nb_mono (by simp)) hcap
    have h1' : raw0_contains (m.insert k v) k = true := by
      rw [raw0_contains_insert_absent hk hcap1]; simp
    have hszV : (m.insert k v).1.size = m.1.size + 1 := by rw [raw0_insert_absent m k v hk hcap1]
    have hbktsV : (m.insert k v).1.buckets.size = m.1.buckets.size := by
      rw [raw0_insert_absent m k v hk hcap1]; simp
    have hcapRestV : numBucketsForCapacity ((m.insert k v).1.size + bare.length) ≤ (m.insert k v).1.buckets.size := by
      rw [hszV, hbktsV]; simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hcap
    have habsRestV : ∀ p ∈ bare, raw0_contains (m.insert k v) p.1 = false := by
      intro p hp
      rw [raw0_contains_insert_absent hk hcap1]
      have hne : p.1 ≠ k := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [beq_false_of_ne hne]; exact habs p (List.mem_cons_of_mem _ hp)
    dsimp only [raw0_insertList]
    rw [raw0_insertList_replace_comm k w bare (m.insert k v) hnd.1 hnd.2 habsRestV h1' hcapRestV]
    rw [raw0_insert_self_replace m k v w hk hcap1]
    have hszW : (m.insert k w).1.size = m.1.size + 1 := by rw [raw0_insert_absent m k w hk hcap1]
    have hbktsW : (m.insert k w).1.buckets.size = m.1.buckets.size := by
      rw [raw0_insert_absent m k w hk hcap1]; simp
    have hcapRestW : numBucketsForCapacity ((m.insert k w).1.size + bare.length) ≤ (m.insert k w).1.buckets.size := by
      rw [hszW, hbktsW]; simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hcap
    have habsRestW : ∀ p ∈ bare, raw0_contains (m.insert k w) p.1 = false := by
      intro p hp
      rw [raw0_contains_insert_absent hk hcap1]
      have hne : p.1 ≠ k := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [beq_false_of_ne hne]; exact habs p (List.mem_cons_of_mem _ hp)
    exact raw0_overwrite_list bare real (m.insert k w) hkeysRest hnd.2 habsRestW hcapRestW

private def zipVis (cis : List (ConstantInfo md)) (vis : Nat) :
    List (Key md × (Nat × ConstantInfo md)) :=
  match cis with
  | [] => []
  | ci :: rest => (ci.name, (vis, ci)) :: zipVis rest (vis + 1)

private theorem zipVis_map_fst :
    ∀ (cis : List (ConstantInfo md)) (vis : Nat),
      (zipVis cis vis).map Prod.fst = cis.map (·.name)
  | [], _ => rfl
  | _ :: rest, vis => by simp [zipVis, zipVis_map_fst rest (vis + 1)]

private theorem zipVis_length :
    ∀ (cis : List (ConstantInfo md)) (vis : Nat), (zipVis cis vis).length = cis.length
  | [], _ => rfl
  | _ :: rest, vis => by simp [zipVis, zipVis_length rest (vis + 1)]

private theorem pushAllIdx_inner_eq :
    ∀ (cis : List (ConstantInfo md)) (vis : Nat)
      (idx : Std.HashMap (Key md) (Nat × ConstantInfo md)),
      (pushAllIdx cis vis idx).inner.inner =
        (raw0_insertList ⟨idx.inner.inner, idx.inner.wf.size_buckets_pos⟩ (zipVis cis vis)).1
  | [], _, _ => rfl
  | ci :: rest, vis, idx => by
    unfold pushAllIdx zipVis raw0_insertList
    exact pushAllIdx_inner_eq rest (vis + 1) (idx.insert ci.name (vis, ci))

private theorem hashMap_contains_eq_raw0
    (idx : Std.HashMap (Key md) (Nat × ConstantInfo md)) (k : Key md) :
    idx.contains k = raw0_contains ⟨idx.inner.inner, idx.inner.wf.size_buckets_pos⟩ k := by
  rfl

private theorem hashMap_overwrite_pushAll
    (bare real : List (ConstantInfo md)) (vis : Nat)
    (idx : Std.HashMap (Key md) (Nat × ConstantInfo md))
    (hkeys : bare.map (·.name) = real.map (·.name))
    (hnd : (bare.map (·.name)).Nodup)
    (habs : ∀ ci ∈ bare, idx.contains ci.name = false)
    (hcap : numBucketsForCapacity (idx.inner.inner.size + bare.length) ≤
      idx.inner.inner.buckets.size) :
    pushAllIdx real vis (pushAllIdx bare vis idx) = pushAllIdx real vis idx := by
  have hraw : (pushAllIdx real vis (pushAllIdx bare vis idx)).inner.inner =
      (pushAllIdx real vis idx).inner.inner := by
    have hbareInner :
        (⟨(pushAllIdx bare vis idx).inner.inner, (pushAllIdx bare vis idx).inner.wf.size_buckets_pos⟩ :
          Raw₀ (Key md) (fun _ => Nat × ConstantInfo md)) =
        raw0_insertList ⟨idx.inner.inner, idx.inner.wf.size_buckets_pos⟩ (zipVis bare vis) :=
      Subtype.ext (pushAllIdx_inner_eq bare vis idx)
    rw [pushAllIdx_inner_eq real vis (pushAllIdx bare vis idx), pushAllIdx_inner_eq real vis idx,
      hbareInner]
    have h1 := raw0_overwrite_list (zipVis bare vis) (zipVis real vis)
      ⟨idx.inner.inner, idx.inner.wf.size_buckets_pos⟩
      (by rw [zipVis_map_fst, zipVis_map_fst, hkeys])
      (by rw [zipVis_map_fst]; exact hnd)
      (by
        intro p hp
        have hmem : p.1 ∈ (zipVis bare vis).map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
        rw [zipVis_map_fst] at hmem
        rcases List.mem_map.mp hmem with ⟨ci, hci, hciName⟩
        rw [← hciName, ← hashMap_contains_eq_raw0]
        exact habs ci hci)
      (by rw [zipVis_length]; exact hcap)
    exact congrArg Subtype.val h1
  cases hL : pushAllIdx real vis (pushAllIdx bare vis idx) with
  | mk dL =>
    cases hR : pushAllIdx real vis idx with
    | mk dR =>
      cases dL with
      | mk rL wL =>
        cases dR with
        | mk rR wR =>
          rw [hL, hR] at hraw
          dsimp only at hraw
          subst hraw
          rfl

end HashMapOverwrite

/-- `@[csimp]` proof: `checkBlockSFast` produces the exact same `Except` /
`FEnv` / `CState` result as `checkBlockS` on every input. -/
@[csimp] theorem checkBlockS_eq_fast : @checkBlockS = @checkBlockSFast := by
  funext mode md fe block p₀ s
  unfold checkBlockS checkBlockSFast
  refine checkCM_if_eq Iff.rfl (fun _ => ?_) (fun _ => checkCM_throw_bind_eq _ _ _ _)
  refine checkCM_if_eq Iff.rfl (fun _ => ?_) (fun _ => checkCM_throw_bind_eq _ _ _ _)
  refine checkCM_bind_eq rfl fun _ sF _ => ?_
  unfold checkBlockPassS
  rw [checkCM_bind_assoc]
  rw [← checkBlockIndsCore_eq mode fe p₀ (blockRawRec p₀)]
  rw [checkCM_bind_assoc]
  refine checkCM_bind_eq rfl fun ⟨cvTas, p₁⟩ s₁ hc0 => ?_
  have hi : checkBlockIndsF (blockOpsC mode fe) fe p₀ (blockRawRec p₀) sF =
      .ok ((consBlockIndsF p₁ (blockRawRec p₀) cvTas 0 fe, cvTas, p₁), s₁) := by
    rw [← checkBlockIndsCore_eq]
    simp only [bind, StateT.bind, Except.bind, hc0, pure, StateT.pure, Except.pure]
  let fe₁ := consBlockIndsF p₁ (blockRawRec p₀) cvTas 0 fe
  obtain ⟨hvis01, hfind01, added1, hlen1, hconsts1, hadded1⟩ := checkBlockIndsF_props hi
  rw [checkCM_pure_bind, checkCM_if_bind_assoc]
  have hwf1 : newConstsWFC fe fe₁ = newConstsWFCAt fe.visibleBelow fe₁ := rfl
  refine checkCM_if_eq (by rw [hwf1]) (fun _ => ?_) (fun _ => by
    rw [checkCM_bind_assoc]; exact checkCM_throw_bind_eq _ _ _ _)
  rw [checkCM_bind_assoc]
  refine checkCM_bind_eq rfl fun _ sF1 _ => ?_
  unfold checkBlockStage1
  rw [checkCM_bind_assoc, checkCM_bind_assoc]
  refine checkCM_bind_eq (by rw [checkBlockCtorsF_congr_fe0 hfind01]) fun ⟨ctorsAs, sortsss, singleCtorSub⟩ s₂ hc => ?_
  have hCtorsFr0 : ∀ cs ∈ ctorsAs, ∀ c ∈ cs,
      (fe₁.restrictTo fe.visibleBelow).find? c.1.name = none := by
    intro cs hcs c hcm
    exact find?_restrictTo_none_of_find?_none hvis01
      (checkBlockCtorsF_fresh hc cs hcs c hcm)
  rw [checkCM_bind_assoc, checkCM_bind_assoc]
  refine checkCM_bind_eq rfl fun ⟨ctx, holes⟩ s₃ _ => ?_
  rw [checkCM_bind_assoc, checkCM_bind_assoc]
  refine checkCM_bind_eq rfl fun ⟨rd, Ms, auxList⟩ s₄ _ => ?_
  rw [checkCM_bind_assoc, checkCM_bind_assoc]
  refine checkCM_bind_eq rfl fun ⟨kinds, nfs, pos⟩ s₅ _ => ?_
  rw [checkCM_bind_assoc, checkCM_bind_assoc]
  refine checkCM_bind_eq rfl fun st s₆ _ => ?_
  rw [checkCM_pure_bind]
  unfold checkBlockTailC
  dsimp only
  rw [checkCM_bind_assoc]
  refine checkCM_bind_eq rfl fun _ s₇ _ => ?_
  rw [checkCM_pure_bind]
  let fe₂ := consBlockCtorsF (p₀.complete p₁).nP ctorsAs fe₁
  have hwf2 : newConstsWFC fe₁ fe₂ = newConstsWFCAt fe₁.visibleBelow fe₂ := rfl
  refine checkCM_if_eq (by rw [hwf2]) (fun _ => ?_) (fun _ => checkCM_throw_bind_eq _ _ _ _)
  refine checkCM_bind_eq rfl fun _ sF2 _ => ?_
  unfold genRecCheck genRecCheckPre
  dsimp only [blockShadowC]
  rw [checkCM_bind_assoc, checkCM_bind_assoc]
  refine checkCM_bind_eq rfl fun _ sG1 _ => ?_
  rw [checkCM_bind_assoc, checkCM_bind_assoc]
  refine checkCM_bind_eq rfl fun cvRis sG2 _ => ?_
  rw [checkCM_if_bind_assoc, checkCM_if_bind_assoc]
  refine checkCM_if_eq Iff.rfl (fun _ => ?_) (fun _ => by
    rw [checkCM_bind_assoc, checkCM_bind_assoc]; exact checkCM_throw_bind_eq _ _ _ _)
  rw [checkCM_if_bind_assoc, checkCM_if_bind_assoc]
  refine checkCM_if_eq Iff.rfl (fun _ => ?_) (fun _ => by
    rw [checkCM_if_bind_assoc, checkCM_if_bind_assoc]
    split <;> (rw [checkCM_bind_assoc, checkCM_bind_assoc]; exact checkCM_throw_bind_eq _ _ _ _))
  rw [checkCM_bind_assoc, checkCM_bind_assoc]
  refine checkCM_bind_eq rfl fun Ms' sG3 _ => ?_
  rw [checkCM_bind_assoc, checkCM_bind_assoc]
  refine checkCM_bind_eq rfl fun ctors sG4 _ => ?_
  rw [checkCM_if_bind_assoc, checkCM_if_bind_assoc]
  refine checkCM_if_eq Iff.rfl (fun _ => ?_) (fun _ => by
    rw [checkCM_bind_assoc, checkCM_bind_assoc]; exact checkCM_throw_bind_eq _ _ _ _)
  rw [checkCM_bind_assoc, checkCM_bind_assoc]
  refine checkCM_bind_eq rfl fun formerTysC sG5 _ => ?_
  rw [checkCM_bind_assoc, checkCM_bind_assoc]
  refine checkCM_bind_eq rfl fun pre sG6 _ => ?_
  rw [checkCM_bind_assoc, checkCM_bind_assoc]
  refine checkCM_bind_eq rfl fun cvGs sG7 _ => ?_
  rw [checkCM_pure_bind]
  let pB := (p₀.complete p₁).toBlockShape
  let elim := structElimLevel pB.elim pB.large
  let g : ClassGen md := ⟨pB.nP, ctx.params, Ms', formerTysC, rd.slots, ctors, elim, pre⟩
  let bareSpecs := (cvGs.zip rd.recCls).map fun (cv, c) => (cv, (Ms'.getD c default).nIdx)
  let bare := bareRecInfos pB 0 bareSpecs
  have hFeR : classFeR pB Ms' cvGs rd.recCls fe₂ = FEnv.pushAll bare fe₂ := by
    unfold classFeR
    exact consBlockRecsBareF_eq_pushAll pB 0 bareSpecs fe₂
  dsimp only
  rw [hFeR]
  let feR := FEnv.pushAll bare fe₂
  obtain ⟨hvis02, hfind02, added2, hvb2, hconsts2, hadded2⟩ :=
    consBlockCtorsF_props (p₀.complete p₁).nP fe.visibleBelow ctorsAs fe₁ hvis01 hCtorsFr0
  have hFind2 : (fe₂.restrictTo fe.visibleBelow).find? = fe.find? := hfind02.trans hfind01
  -- Common tail comparison once `out` and `recInfos` are matched on both sides.
  have finishEq : ∀ (out : List (ConstantVal md × TargetMajor md × List (Expr md)))
      (sF3 : CState md),
      let recInfos := blockRecInfosT fe₂.find? (structWalkersC.resolve fe₂) pB 0 out
      let fe₃ := FEnv.pushAll recInfos fe₂
      ((if newNamesFreshC fe fe₃ = true then do
          let fe' ← checkBlockTablesF structWalkersC pB ((p₀.complete p₁).members.zip (ctorsAs.zip sortsss)) fe₃
          if newConstsWFC fe₂ fe' = true then pure fe' else do throw blockWFErr; pure fe'
        else do
          throw blockWFErr
          let fe' ← checkBlockTablesF structWalkersC pB ((p₀.complete p₁).members.zip (ctorsAs.zip sortsss)) fe₃
          if newConstsWFC fe₂ fe' = true then pure fe' else do throw blockWFErr; pure fe') : CheckCM md (FEnv md)) sF3 =
      ((if recInfos.all (fun r => ((fe₂.restrictTo fe.visibleBelow).find? r.name).isNone) = true then
          if indShapeKeysNodup {} ((newConstsCAt fe.visibleBelow fe₃).map (·.name)) = true then do
            let fe' ← checkBlockTablesF structWalkersC pB ((p₀.complete p₁).members.zip (ctorsAs.zip sortsss)) fe₃
            if newConstsWFCAt fe₂.visibleBelow fe' = true then pure fe' else do throw blockWFErr; pure fe'
          else do
            throw blockWFErr
            let fe' ← checkBlockTablesF structWalkersC pB ((p₀.complete p₁).members.zip (ctorsAs.zip sortsss)) fe₃
            if newConstsWFCAt fe₂.visibleBelow fe' = true then pure fe' else do throw blockWFErr; pure fe'
        else throw blockWFErr) : CheckCM md (FEnv md)) sF3 := by
    intro out sF3
    dsimp only
    let recInfos := blockRecInfosT fe₂.find? (structWalkersC.resolve fe₂) pB 0 out
    let fe₃ := FEnv.pushAll recInfos fe₂
    obtain ⟨hvb3, hconsts3⟩ := pushAll_props recInfos fe₂
    have hNew3 : newConstsC fe fe₃ = recInfos.reverse ++ added2 ++ added1 := by
      unfold newConstsC
      have hTakeLen : fe₃.visibleBelow - fe.visibleBelow =
          (recInfos.reverse ++ added2 ++ added1).length := by
        simp only [List.length_append, List.length_reverse]
        rw [hvb3, hvb2]; dsimp only [fe₁] at *; omega
      have hConstsAll : fe₃.env.consts =
          (recInfos.reverse ++ added2 ++ added1) ++ fe.env.consts := by
        rw [hconsts3, hconsts2, hconsts1]; simp only [List.append_assoc]
      rw [hTakeLen, hConstsAll, List.take_left]
    have hRecsEq : recInfos.all (fun r => ((fe₂.restrictTo fe.visibleBelow).find? r.name).isNone) =
        ((newConstsC fe fe₃).map (·.name)).all (fun n => (fe.find? n).isNone) := by
      rw [hNew3, hFind2]
      have hA2 : (added2.map ConstantInfo.name).all (fun n => (fe.find? n).isNone) = true := by
        rw [List.all_eq_true]
        intro n hn
        rcases List.mem_map.mp hn with ⟨ci, hci, rfl⟩
        have := hadded2 ci hci
        rw [hfind01] at this
        simp [this]
      have hA1 : (added1.map ConstantInfo.name).all (fun n => (fe.find? n).isNone) = true := by
        rw [List.all_eq_true]
        intro n hn
        rcases List.mem_map.mp hn with ⟨ci, hci, rfl⟩
        simp [hadded1 ci hci]
      simp only [List.map_append, List.all_append, hA2, hA1, Bool.and_true, List.map_reverse,
        List.all_reverse, List.all_map, Function.comp_def]
    by_cases hrf : recInfos.all (fun r => ((fe₂.restrictTo fe.visibleBelow).find? r.name).isNone) = true
    · have hNnf : newNamesFreshC fe fe₃ =
          indShapeKeysNodup {} ((newConstsCAt fe.visibleBelow fe₃).map (·.name)) := by
        unfold newNamesFreshC newConstsCAt
        dsimp only
        rw [← hRecsEq, hrf, Bool.and_true]
        rfl
      dsimp only [recInfos, fe₃] at hrf hNnf
      simp only [hrf, ↓reduceIte]
      refine checkCM_if_eq (by rw [hNnf]) (fun _ => ?_) (fun _ => checkCM_throw_bind_eq _ _ _ _)
      refine checkCM_bind_eq rfl fun fe' sT _ => ?_
      have hwf3 : newConstsWFC fe₂ fe' = newConstsWFCAt fe₂.visibleBelow fe' := rfl
      refine checkCM_if_eq (by rw [hwf3]) (fun _ => rfl) (fun _ => checkCM_throw_bind_eq _ _ _ _)
    · have hrfF : recInfos.all (fun r => ((fe₂.restrictTo fe.visibleBelow).find? r.name).isNone) = false :=
        Bool.eq_false_iff.mpr hrf
      have hNnfF : newNamesFreshC fe fe₃ = false := by
        unfold newNamesFreshC
        dsimp only
        rw [← hRecsEq, hrfF, Bool.and_false]
      dsimp only [recInfos, fe₃] at hrfF hNnfF
      simp only [hrfF, hNnfF, Bool.false_eq_true, ↓reduceIte]
      rfl
  split
  · rename_i hReuse
    change canReuseRecIdxFe fe₂ bare = true at hReuse
    have hFroz : fe₂.frozen = none := by
      unfold canReuseRecIdxFe at hReuse
      simp only [Bool.and_eq_true] at hReuse
      exact Option.isNone_iff_eq_none.mp hReuse.1
    have hFindNone : ∀ ci ∈ bare, fe₂.find? ci.name = none := by
      unfold canReuseRecIdxFe at hReuse
      simp only [Bool.and_eq_true] at hReuse
      have hReuse' := hReuse.2
      cases hov : fe₂.overlay with
      | none =>
        rw [hov] at hReuse'
        unfold canReuseRecIdx at hReuse'
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hReuse'
        intro ci hci
        exact find?_none_of_contains_false hov (hReuse'.1.1 ci hci)
      | some ov =>
        rw [hov] at hReuse'
        simp only [Bool.and_eq_true, List.all_eq_true] at hReuse'
        intro ci hci
        exact Option.isNone_iff_eq_none.mp (hReuse'.2 ci hci)
    have hFe₂ViewFind : ({ feR with env := fe₂.env, visibleBelow := fe₂.visibleBelow } : FEnv md).find? = fe₂.find? := by
      have h1 : ({ feR with env := fe₂.env, visibleBelow := fe₂.visibleBelow } : FEnv md).find? =
          (feR.restrictTo fe₂.visibleBelow).find? := rfl
      rw [h1]
      refine (find?_restrictTo_pushAll bare fe₂ (Nat.le_refl _) ?_).trans (restrictTo_find?_self fe₂)
      intro ci hci
      rw [restrictTo_find?_self]
      exact hFindNone ci hci
    have hFeRVis0 : (feR.restrictTo fe.visibleBelow).find? = (fe₂.restrictTo fe.visibleBelow).find? := by
      refine find?_restrictTo_pushAll bare fe₂ hvis02 ?_
      intro ci hci
      exact hFindNone ci hci |> find?_restrictTo_none_of_find?_none hvis02
    unfold genRecRulesAndStream
    rw [checkCM_bind_assoc, checkCM_bind_assoc]
    refine checkCM_bind_eq rfl fun _ sR0 _ => ?_
    rw [checkCM_bind_assoc, checkCM_bind_assoc]
    refine checkCM_bind_eq (classRecsRulesOk_congr_feT hFe₂ViewFind.symm (blockOpsC mode feR) g
      (classRecOf rd.recCls cvGs) (Level.zeronessOf elim) cvGs rd.recCls sR0) fun out sR1 hOut => ?_
    rw [checkCM_bind_assoc, checkCM_bind_assoc]
    refine checkCM_bind_eq rfl fun _ sR2 _ => ?_
    rw [checkCM_pure_bind, checkCM_bind_assoc]
    refine checkCM_bind_eq rfl fun _ sR3 _ => ?_
    rw [checkCM_bind_assoc]
    refine checkCM_bind_eq rfl fun _ sR4 _ => ?_
    have hRecInfosEq :
        blockRecInfosT ({ feR with env := fe₂.env, visibleBelow := fe₂.visibleBelow } : FEnv md).find?
          (structWalkersC.resolve { feR with env := fe₂.env, visibleBelow := fe₂.visibleBelow }) pB 0 out =
        blockRecInfosT fe₂.find? (structWalkersC.resolve fe₂) pB 0 out := by
      have hRes : structWalkersC.resolve { feR with env := fe₂.env, visibleBelow := fe₂.visibleBelow } =
          structWalkersC.resolve fe₂ := funext (constsResolveFC_congr_find? hFe₂ViewFind)
      rw [hFe₂ViewFind, hRes]
    let recInfos := blockRecInfosT fe₂.find? (structWalkersC.resolve fe₂) pB 0 out
    have hNamesEq : bare.map (·.name) = recInfos.map (·.name) := by
      have hOut2 : classRecsRulesOk (blockOpsC mode feR) structWalkersC fe₂ feR g
          (classRecOf rd.recCls cvGs) (Level.zeronessOf elim) cvGs rd.recCls sR0 = .ok (out, sR1) := by
        rw [classRecsRulesOk_congr_feT hFe₂ViewFind.symm]; exact hOut
      have hOutNames := classRecsRulesOk_names (blockOpsC mode feR) structWalkersC fe₂ feR g
        (classRecOf rd.recCls cvGs) (Level.zeronessOf elim) cvGs rd.recCls hOut2
      have hBareNames : bare.map (·.name) = (cvGs.zip rd.recCls).map (·.1.name) := by
        rw [bareRecInfos_names]; simp [bareSpecs, List.map_map, Function.comp_def]
      have hRecNames : recInfos.map (·.name) = out.map (·.1.name) :=
        blockRecInfosT_names fe₂.find? (structWalkersC.resolve fe₂) pB 0 out
      rw [hBareNames, hRecNames, hOutNames]
    have hFe3Eq :
        reuseRecFEnv feR fe₂.env fe₂.visibleBelow recInfos =
        FEnv.pushAll recInfos fe₂ := by
      unfold canReuseRecIdxFe at hReuse
      simp only [Bool.and_eq_true] at hReuse
      have hReuse' := hReuse.2
      cases hov : fe₂.overlay with
      | none =>
        rw [hov] at hReuse'
        unfold canReuseRecIdx at hReuse'
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hReuse'
        obtain ⟨⟨hAbs, hNodupB⟩, hCap⟩ := hReuse'
        have hNodup : (bare.map (·.name)).Nodup :=
          of_decide_eq_true (indShapeKeysNodup_empty (bare.map (·.name)) ▸ hNodupB)
        have hFeREq : feR = ⟨⟨bare.reverse ++ fe₂.env.consts⟩,
            pushAllIdx bare fe₂.visibleBelow fe₂.idx,
            fe₂.visibleBelow + bare.length, none, none, frozenOK_none⟩ :=
          pushAll_eq_mk_none bare fe₂ hov hFroz
        rw [hFeREq]
        unfold reuseRecFEnv
        dsimp only
        rw [pushAll_eq_mk_none recInfos fe₂ hov hFroz]
        congr 1
        exact hashMap_overwrite_pushAll bare recInfos fe₂.visibleBelow fe₂.idx hNamesEq hNodup hAbs hCap
      | some ov =>
        rw [hov] at hReuse'
        simp only [Bool.and_eq_true] at hReuse'
        have hCR := hReuse'.1
        unfold canReuseRecIdx at hCR
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hCR
        obtain ⟨⟨hAbs, hNodupB⟩, hCap⟩ := hCR
        have hNodup : (bare.map (·.name)).Nodup :=
          of_decide_eq_true (indShapeKeysNodup_empty (bare.map (·.name)) ▸ hNodupB)
        have hFeREq : feR = ⟨⟨bare.reverse ++ fe₂.env.consts⟩,
            fe₂.idx, fe₂.visibleBelow + bare.length,
            some (pushAllIdx bare fe₂.visibleBelow ov), none, frozenOK_none⟩ :=
          pushAll_eq_mk_some bare fe₂ ov hov hFroz
        rw [hFeREq]
        unfold reuseRecFEnv
        dsimp only
        rw [pushAll_eq_mk_some recInfos fe₂ ov hov hFroz]
        congr 1
        exact congrArg some (hashMap_overwrite_pushAll bare recInfos fe₂.visibleBelow ov hNamesEq hNodup hAbs hCap)
    rw [checkCM_if_bind_assoc]
    dsimp only [pB, fe₂, fe₁, feR, bare, bareSpecs] at hRecInfosEq hFeRVis0 hFe3Eq ⊢
    rw [hRecInfosEq, hFeRVis0]
    by_cases hrf : recInfos.all (fun r => ((fe₂.restrictTo fe.visibleBelow).find? r.name).isNone) = true
    · have hrf' := hrf
      dsimp only [recInfos, fe₂, fe₁, pB] at hrf'
      simp only [hrf', ↓reduceIte]
      rw [checkCM_pure_bind, checkCM_pure_bind]
      rw [hFe3Eq]
      have hFin := finishEq out sR4
      dsimp only [recInfos] at hrf
      simp only [hrf, ↓reduceIte] at hFin
      exact hFin
    · have hrfF : recInfos.all (fun r => ((fe₂.restrictTo fe.visibleBelow).find? r.name).isNone) = false :=
        Bool.eq_false_iff.mpr hrf
      have hrfF' := hrfF
      dsimp only [recInfos, fe₂, fe₁, pB] at hrfF'
      simp only [hrfF', Bool.false_eq_true, ↓reduceIte]
      have hFin := finishEq out sR4
      dsimp only [recInfos] at hrfF
      simp only [hrfF, Bool.false_eq_true, ↓reduceIte] at hFin
      exact hFin
  · rw [checkCM_bind_assoc]
    refine checkCM_bind_eq rfl fun _ sR0 _ => ?_
    rw [checkCM_bind_assoc]
    refine checkCM_bind_eq rfl fun out sR1 _ => ?_
    rw [checkCM_bind_assoc]
    refine checkCM_bind_eq rfl fun _ sR2 _ => ?_
    rw [checkCM_pure_bind]
    refine checkCM_bind_eq rfl fun _ sR3 _ => ?_
    refine checkCM_bind_eq rfl fun _ sR4 _ => ?_
    let recInfos := blockRecInfosT fe₂.find? (structWalkersC.resolve fe₂) pB 0 out
    by_cases hrf : recInfos.all (fun r => ((fe₂.restrictTo fe.visibleBelow).find? r.name).isNone) = true
    · have hrf' := hrf
      dsimp only [recInfos, fe₂, fe₁, pB] at hrf'
      simp only [hrf', ↓reduceIte]
      rw [checkCM_pure_bind]
      have hFin := finishEq out sR4
      dsimp only [recInfos] at hrf
      simp only [hrf, ↓reduceIte] at hFin
      exact hFin
    · have hrfF : recInfos.all (fun r => ((fe₂.restrictTo fe.visibleBelow).find? r.name).isNone) = false :=
        Bool.eq_false_iff.mpr hrf
      have hrfF' := hrfF
      dsimp only [recInfos, fe₂, fe₁, pB] at hrfF'
      simp only [hrfF', Bool.false_eq_true, ↓reduceIte]
      have hFin := finishEq out sR4
      dsimp only [recInfos] at hrfF
      simp only [hrfF, Bool.false_eq_true, ↓reduceIte] at hFin
      exact hFin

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
