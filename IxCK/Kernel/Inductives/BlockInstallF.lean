module

public import IxCK.Kernel.Inductives.SumInstallF
public import IxCK.Kernel.Inductives.BlockInstall

@[expose] public section

/-!
# The uniform inductive install, through the index (`BlockInstallF`)

`FEnv`-threaded mirrors of every stage in `BlockInstall.lean`, used by
`DeclCheck` and the cached host driver (`Cached/CheckerC.lean`).
Zero `@[csimp]`s: `consBlockRecsTFUnique` builds all records before pushing via
`FEnv.pushAll` directly so the `FEnv` bucket array stays RC-unique.
-/

namespace Ix.Kernel

section Mirrors

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

/-! ## Stage 1: the formers -/

def checkBlockTeleF (ops : (CheckerOps md) m) (fe : FEnv md) (nP : Nat) (ms : MemberShape md) :
    m (ConstantVal md × Level) := do
  let cvTa₀ ← checkConstantValF ops fe ms.cvT
  let (cvTa, s) ← checkSumTeleF ops fe ms.cvT (nP + ms.nIdx) cvTa₀
  let (_, tbody) ← unwrapOr (cvTa.type.stripPis (nP + ms.nIdx))
    (.internal "direct rec: type former telescope")
  unless tbody == Expr.sort s do
    throw (.internal "direct rec: type former result sort")
  pure (cvTa, s)

def checkBlockTelesF (ops : (CheckerOps md) m) (fe : FEnv md) (nP : Nat) :
    List (MemberShape md) → m (List (ConstantVal md × Level))
  | [] => pure []
  | ms :: rest => do
    let r ← checkBlockTeleF ops fe nP ms
    let rs ← checkBlockTelesF ops fe nP rest
    pure (r :: rs)

def checkBlockDomsAtF (ops : (CheckerOps md) m) (fe : FEnv md) (off : Nat)
    (fvs doms : List (Expr md)) : Nat → m Unit
  | 0 => pure ()
  | j + 1 => do
    let a ← unwrapOr fvs[j]? (.internal "block: domain index")
    let b ← unwrapOr doms[j]? (.internal "block: domain index")
    unless ← ops.isDefEq fe.env (off + j) a.fvarTypeD b do
      throw (.invalid "parameters of all inductive datatypes must match")
    checkBlockDomsAtF ops fe off fvs doms j

def checkBlockAgreeF (ops : (CheckerOps md) m) (fe : FEnv md) (nP : Nat)
    (cvTa0 : ConstantVal md) (s0 : Level) :
    List (ConstantVal md × Level) → m Unit
  | [] => pure ()
  | (cvTa, s) :: rest => do
    let tq0 ← unwrapOr (openPisAtFvars nP cvTa0.type 0)
      (.internal "block: type former telescope")
    let tq ← unwrapOr (openPisAtFvars nP cvTa.type 0)
      (.invalid "parameters of all inductive datatypes must match")
    unless tq.1.length == tq0.1.length do
      throw (.invalid "parameters of all inductive datatypes must match")
    checkBlockDomsAtF ops fe 0 tq.1 (tq0.1.map Expr.fvarTypeD) nP
    unless ← liftFueled "level comparison" (Level.isEquiv s s0) do
      throw (.invalid "mutually inductive types must live in the same universe")
    checkBlockAgreeF ops fe nP cvTa0 s0 rest

def consBlockIndsF (p₁ : BlockShape md) (isRec : Bool) :
    List (ConstantVal md) → Nat → FEnv md → FEnv md
  | [], _, fe => fe
  | cvTa :: rest, i, fe =>
    consBlockIndsF p₁ isRec rest (i + 1) (fe.push (.indInfo cvTa (blockCapsAt p₁ i isRec)))

def checkBlockIndsF (ops : (CheckerOps md) m) (fe : FEnv md) (p : BlockParts md) (isRec : Bool) :
    m (FEnv md × List (ConstantVal md) × BlockShape md) :=
  match p.members with
  | [] => throw (.internal "block: no type former")
  | ms0 :: rest => do
    let (cvTa0, s0) ← checkBlockTeleF ops fe p.nP ms0
    let cvs ← checkBlockTelesF ops fe p.nP rest
    checkBlockAgreeF ops fe p.nP cvTa0 s0 cvs
    let p₁ := p.toBlockShape.withSort s0
    let cvTas := cvTa0 :: cvs.map (·.1)
    pure (consBlockIndsF p₁ isRec cvTas 0 fe, cvTas, p₁)

/-! ## Stage 1b: the constructors -/

def checkBlockFieldSortsF (ops : (CheckerOps md) m) (fe : FEnv md) (isProp : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) : Nat → m (List Level × Bool)
  | 0 => pure ([], true)
  | j + 1 => do
    let fv ← unwrapOr fvs[j]? (.internal "direct rec: field index")
    let ty ← ops.inferType fe.env (nP + j) fv.fvarTypeD
    let u ← ops.ensureSort fe.env (nP + j) ty
    if !isProp then
      unless ← ops.leqLevel u s do
        throw (.invalid "direct rec: field universe too large")
    let subHere := Level.isZero u || idxArgs.contains fv
    let (rest, restSub) ← checkBlockFieldSortsF ops fe isProp s nP fvs idxArgs j
    pure (rest ++ [u], restSub && subHere)

def checkBlockCtorF (ops : (CheckerOps md) m) (w : StructWalkers md)
    (fe₀ fe₁ : FEnv md) (p : BlockShape md)
    (ms : MemberShape md) (cvTa : ConstantVal md) (cvC : ConstantVal md) (nF : Nat) :
    m (ConstantVal md × List Level × Bool) := do
  let cvCa ← checkConstantValF ops fe₁ cvC
  let (_, cbody) ← unwrapOr (cvCa.type.stripPis (p.nP + nF))
    (.invalid "direct rec: constructor telescope")
  unless structCtorResidOk ms.cvT.name p.lps p.nP nF ms.nIdx cbody do
    throw (.invalid "direct rec: invalid constructor return type")
  let cq ← unwrapOr (openPisAtFvars p.nP cvCa.type 0)
    (.internal "direct rec: constructor telescope")
  let tq ← unwrapOr (openPisAtFvars p.nP cvTa.type 0)
    (.internal "direct rec: type former telescope")
  checkStructDomsAtF ops fe₁ 0 cq.1 (tq.1.map Expr.fvarTypeD) p.nP
  let xq ← unwrapOr (openPisAtFvars nF cq.2 p.nP)
    (.internal "direct rec: constructor field telescope")
  unless xq.2.getAppFn == Expr.const ms.cvT.name (p.lps.map .param) &&
      xq.2.getAppArgs.take p.nP == cq.1 && xq.2.getAppArgs.length == p.nP + ms.nIdx do
    throw (.internal "direct rec: opened constructor residual")
  unless xq.1.all fun x => w.resolve fe₁ x.fvarTypeD do
    throw (.invalid "direct rec: field domain after the block")
  let idxArgs := xq.2.getAppArgs.drop p.nP
  unless idxArgs.all (fun e => w.resolve fe₀ e && e.memberFree p.memberNames) do
    throw (.invalid "direct rec: index expression mentions the block")
  let (sorts, ctorSub) ← checkBlockFieldSortsF ops fe₁ p.isProp p.resSort p.nP xq.1 idxArgs nF
  pure (cvCa, sorts, ctorSub)

def checkBlockMemberCtorsF (ops : (CheckerOps md) m) (w : StructWalkers md)
    (fe₀ fe₁ : FEnv md) (p : BlockShape md) (ms : MemberShape md) (cvTa : ConstantVal md) :
    List (ConstantVal md × Nat) →
      m (List (ConstantVal md × Nat) × List (List Level) × Bool)
  | [] => pure ([], [], true)
  | c :: cs => do
    let (cvCa, sorts, sub) ← checkBlockCtorF ops w fe₀ fe₁ p ms cvTa c.1 c.2
    let (rest, srest, subRest) ← checkBlockMemberCtorsF ops w fe₀ fe₁ p ms cvTa cs
    pure ((cvCa, c.2) :: rest, sorts :: srest, sub && subRest)

def checkBlockCtorsF (ops : (CheckerOps md) m) (w : StructWalkers md)
    (fe₀ fe₁ : FEnv md) (p : BlockShape md) :
    List (MemberShape md × ConstantVal md) →
      m (List (List (ConstantVal md × Nat)) × List (List (List Level)) × Bool)
  | [] => pure ([], [], true)
  | (ms, cvTa) :: rest => do
    let (ctorsA, sortss, sub) ← checkBlockMemberCtorsF ops w fe₀ fe₁ p ms cvTa ms.ctors
    let (restC, restS, restSub) ← checkBlockCtorsF ops w fe₀ fe₁ p rest
    pure (ctorsA :: restC, sortss :: restS, sub && restSub)

/-! ## Stage 2: the tail -/

def checkBlockIdxSortsF (ops : (CheckerOps md) m) (fe₁ : FEnv md) (p : BlockShape md) :
    List (MemberShape md × ConstantVal md) → m (List (List Level))
  | [] => pure []
  | (ms, cvTa) :: rest => do
    let tq ← unwrapOr (openPisAtFvars (p.nP + ms.nIdx) cvTa.type 0)
      (.internal "direct rec: type former telescope")
    let isorts ← checkStructFieldSortsIF ops fe₁ true false p.resSort p.nP (tq.1.drop p.nP) []
      ms.nIdx
    let rest ← checkBlockIdxSortsF ops fe₁ p rest
    pure (isorts :: rest)

def consBlockCtorsF (nP : Nat) : List (List (ConstantVal md × Nat)) → FEnv md → FEnv md
  | [], fe => fe
  | ctorsA :: rest, fe => consBlockCtorsF nP rest (consSumCtorsF nP ctorsA fe)

def FEnv.pushAll : List (ConstantInfo md) → FEnv md → FEnv md
  | [], fe => fe
  | ci :: rest, fe => FEnv.pushAll rest (fe.push ci)

def checkBlockTablesF (w : StructWalkers md) (p : BlockShape md) :
    List (MemberShape md × List (ConstantVal md × Nat) × List (List Level)) →
      FEnv md → m (FEnv md)
  | [], fe => pure fe
  | (ms, ctorsA, sortss) :: rest, fe => do
    let fe' ←
      (match ctorsA, sortss with
       | [cA], [sorts] =>
         if ms.nIdx == 0 then
           checkStructProjTableF w ms.cvT.name cA.1.name p.lps p.nP cA.2 p.resSort
             (structProjGuards cA.1.type p.nP cA.2 sorts) 1 cA.1 fe
         else pure fe
       | _, _ => pure fe)
    checkBlockTablesF w p rest fe'

end Mirrors

end Ix.Kernel
