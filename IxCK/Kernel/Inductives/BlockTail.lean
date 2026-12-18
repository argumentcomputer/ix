module

public import IxCK.Kernel.Inductives.BlockInstall
public import IxCK.Kernel.Inductives.BlockInstallF
public import IxCK.Kernel.Inductives.StreamRecs

@[expose] public section

/-!
# The uniform inductive installer's pass and tail (`BlockTail`)

Entry points `checkBlock` (pure `Env`) and `checkBlockF` (indexed `FEnv`):
1. Distinctness of member and constructor names + `Bool` constructor name guard.
2. **Pass (`checkBlockPass`)**: formers at raw syntactic `is_rec` (`blockRawRec`,
   R31 item 2), constructors storing declared annotated types + computing Gate G5
   `singleCtorSubsingleton`, class reading + Gate G3/G7 Lean auxiliary list
   matching (`checkBlockClasses`), positivity (`checkBlockPositivity`: Gate G2
   raw pre-zeta + annotated `nestUniform` + `nestRoot` + sorts), and outside
   class seeds (`nestSeeds`).
3. **Tail (`checkBlockTail`)**: index sorts (`checkBlockIdxSorts`), cons
   constructors, generated recursors with Gate G4/G5 (`genRecCheck`), stream
   recursor rule & K-flag checks in the rule-less bare environment `feR`
   (`streamRecsCheck`: Gate G1/G6 + `#645` blocking `MColor`), cons checked
   recursors (`consBlockRecsT`), and projection tables (`checkBlockTables`).
-/

namespace Ix.Kernel

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

/-- Output of the pass over formers, constructors, classes, and positivity. -/
structure BlockPass (md : Mode) (E : Type) where
  env₁ : E
  cvTas : List (ConstantVal md)
  p : BlockParts md
  ctorsAs : List (List (ConstantVal md × Nat))
  sortsss : List (List (List Level))
  singleCtorSub : Bool
  kinds : List (List (List NestFieldKind))
  nfs : List (List (Expr md))
  params : List (Expr md)
  rd : ClassRead md
  cls : List (TargetMajor md)
  auxList : List (AuxClassEntry md)
  tbl : Array (NestCtorNf md)

/-! ## Pure `Env` installer -/

def checkBlockPass (ops : (CheckerOps md) m) (env : Env md) (p₀ : BlockParts md) (isRec : Bool) :
    m (BlockPass md (Env md)) := do
  let (env₁, cvTas, p₁) ← checkBlockInds ops env p₀ isRec
  let pC := p₀.complete p₁
  let (ctorsAs, sortsss, singleCtorSub) ← checkBlockCtors ops env env₁ pC.toBlockShape
    (pC.members.zip cvTas)
  let (ctx, holes) ← blockNestCtx pC.toBlockShape cvTas env₁.find?
  -- Gate G3 + G7: read motive classes & verify against Lean's exact `A_L`
  let (rd, Ms, auxList) ← checkBlockClasses ops (mkFEnv env₁) env₁ pC.toBlockShape ctx.params ctorsAs
  -- Gate G2 (raw pre-zeta + annotated) + positivity walk across root and outside classes
  let (kinds, nfs, pos) ← checkBlockPositivity ops env₁ env₁.find? pC cvTas ctorsAs
  let st ← nestSeeds ops env₁ ctx (classSeeds ctx holes Ms) pos
  pure ⟨env₁, cvTas, pC, ctorsAs, sortsss, singleCtorSub, kinds, nfs, ctx.params, rd, Ms, auxList,
    st.ctorNfs⟩

def checkBlockRec (ops : (CheckerOps md) m) (env : Env md) (p : BlockParts md) (nested : Bool)
    (singleCtorSub : Bool) (params : List (Expr md)) (tbl : List (NestCtorNf md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (auxList : List (AuxClassEntry md))
    (block : List (ConstantInfo md)) (cvTas : List (ConstantVal md)) :
    m (List (ConstantVal md × TargetMajor md × List (Expr md)) × FEnv md × List (ConstantVal md)) :=
  genRecCheck (ShadowOps.ofOps ops) (mkFEnv env) p.toBlockShape nested singleCtorSub params tbl
    rd Ms auxList cvTas block

def checkBlockTables (p : BlockShape md) :
    List (MemberShape md × List (ConstantVal md × Nat) × List (List Level)) →
      Env md → m (Env md)
  | [], env => pure env
  | (ms, ctorsA, sortss) :: rest, env => do
    let env' ←
      (match ctorsA, sortss with
       | [cA], [sorts] =>
         if ms.nIdx == 0 then
           checkStructProjTable ms.cvT.name cA.1.name p.lps p.nP cA.2 p.resSort
             (structProjGuards cA.1.type p.nP cA.2 sorts) 1 cA.1 env
         else pure env
       | _, _ => pure env)
    checkBlockTables p rest env'

def checkBlockTail (ops : (CheckerOps md) m) (block : List (ConstantInfo md))
    (q : BlockPass md (Env md)) : m (Env md) := do
  let p := q.p
  let _isorts ← checkBlockIdxSorts ops q.env₁ p.toBlockShape (p.members.zip q.cvTas)
  let env₂ := consBlockCtors p.nP q.ctorsAs q.env₁
  let (out, feR, _cvRis) ← checkBlockRec ops env₂ p (blockNestedBit p.toBlockShape q.kinds)
    q.singleCtorSub q.params q.tbl.toList q.rd q.cls q.auxList block q.cvTas
  -- Gate G1 + G6 + #645: compare stream recursors & rules in rule-less bare `feR`
  streamRecsCheck ops feR p.toBlockShape q.auxList.length p.recs out
  let env₃ := consBlockRecsT env₂.find? (·.constsResolve env₂) p.toBlockShape 0 out env₂
  checkBlockTables p.toBlockShape
    (p.members.zip (q.ctorsAs.zip q.sortsss)) env₃

/-- Pure entry point: check and install an inductive block uniformly at any `k`. -/
def checkBlock (ops : (CheckerOps md) m) (env : Env md) (block : List (ConstantInfo md))
    (p₀ : BlockParts md) : m (Env md) := do
  unless (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup do
    throw (.invalid "direct rec: duplicate constructor")
  unless !p₀.memberNames.contains boolTrueName && !p₀.memberNames.contains boolFalseName do
    throw (.invalid "direct rec: a family at a Bool constructor's name")
  let q ← checkBlockPass ops env p₀ (blockRawRec p₀)
  checkBlockTail ops block q

/-! ## Indexed `FEnv` installer (for `DeclCheck` and cached host driver) -/

def checkBlockPassF (ops : (CheckerOps md) m) (w : StructWalkers md)
    (fe : FEnv md) (p₀ : BlockParts md) (isRec : Bool) :
    m (BlockPass md (FEnv md)) := do
  let (fe₁, cvTas, p₁) ← checkBlockIndsF ops fe p₀ isRec
  let pC := p₀.complete p₁
  let (ctorsAs, sortsss, singleCtorSub) ← checkBlockCtorsF ops w fe fe₁ pC.toBlockShape
    (pC.members.zip cvTas)
  let (ctx, holes) ← blockNestCtx pC.toBlockShape cvTas fe₁.find?
  let (rd, Ms, auxList) ← checkBlockClasses ops fe₁ fe₁.env pC.toBlockShape ctx.params ctorsAs
  let (kinds, nfs, pos) ← checkBlockPositivity ops fe₁.env fe₁.find? pC cvTas ctorsAs
  let st ← nestSeeds ops fe₁.env ctx (classSeeds ctx holes Ms) pos
  pure ⟨fe₁, cvTas, pC, ctorsAs, sortsss, singleCtorSub, kinds, nfs, ctx.params, rd, Ms, auxList,
    st.ctorNfs⟩

/-- Build every checked recursor record before pushing so `fe₂` stays RC-unique. -/
def blockRecInfosT (find? : Key md → Option (ConstantInfo md)) (resolves : Expr md → Bool)
    (p : BlockShape md) :
    Nat → List (ConstantVal md × TargetMajor md × List (Expr md)) → List (ConstantInfo md)
  | _, [] => []
  | m, (cv, M, rhss) :: rest =>
    .recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
      (tgtStoredRules find? resolves cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss)
      :: blockRecInfosT find? resolves p (m + 1) rest

def checkBlockTailS (so : ShadowOps md m) (block : List (ConstantInfo md))
    (q : BlockPass md (FEnv md)) : m (FEnv md) := do
  let p := q.p
  let _isorts ← checkBlockIdxSortsF (so.opsAt q.env₁) q.env₁ p.toBlockShape (p.members.zip q.cvTas)
  let fe₂ := consBlockCtorsF p.nP q.ctorsAs q.env₁
  so.flush
  let (out, feR, _cvRis) ← genRecCheck so fe₂ p.toBlockShape
    (blockNestedBit p.toBlockShape q.kinds) q.singleCtorSub q.params q.tbl.toList
    q.rd q.cls q.auxList q.cvTas block
  streamRecsCheck (so.opsRuleR feR) feR p.toBlockShape q.auxList.length p.recs out
  so.flush
  let recInfos := blockRecInfosT fe₂.find? (so.walkers.resolve fe₂) p.toBlockShape 0 out
  let fe₃ := FEnv.pushAll recInfos fe₂
  checkBlockTablesF so.walkers p.toBlockShape
    (p.members.zip (q.ctorsAs.zip q.sortsss)) fe₃

def checkBlockF (ops : (CheckerOps md) m) (fe : FEnv md) (block : List (ConstantInfo md))
    (p₀ : BlockParts md) : m (FEnv md) := do
  unless (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup do
    throw (.invalid "direct rec: duplicate constructor")
  unless !p₀.memberNames.contains boolTrueName && !p₀.memberNames.contains boolFalseName do
    throw (.invalid "direct rec: a family at a Bool constructor's name")
  let q ← checkBlockPassF ops StructWalkers.plain fe p₀ (blockRawRec p₀)
  checkBlockTailS (ShadowOps.ofOps ops) block q

end Ix.Kernel
