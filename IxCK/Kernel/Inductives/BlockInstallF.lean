module

public import IxCK.Kernel.Inductives.SumInstallF
public import IxCK.Kernel.Inductives.BlockInstall

@[expose] public section

/-!
# The uniform inductive install, through the index

The uniform installer's stages (`IxCK/Kernel/Inductives/BlockInstall.lean`)
over an `FEnv`: the `F` twin of every stage at every `k`.  Each stage
differs from the pure one only in how the environment is read
(`Expr.constsResolveF fe` or `w.resolve fe` for `Expr.constsResolve env`,
`fe.push` for the `consts` cons, `checkConstantValF` for
`checkConstantVal`) and in nothing else, so the agreements stay
positional.
-/

namespace Ix.Kernel

variable {md : Mode}

section Mirrors

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

/-! ## Stage 1: the formers -/

/-- `checkBlockTele` through the index. -/
def checkBlockTeleF (ops : CheckerOps md m) (fe : (FEnv md)) (nP : Nat) (ms : (MemberShape md)) :
    m ((ConstantVal md) × Level) := do
  let cvTa₀ ← checkConstantValF ops fe ms.cvT
  let (cvTa, s) ← checkSumTeleF ops fe ms.cvT (nP + ms.nIdx) cvTa₀
  let (_, tbody) ← unwrapOr (cvTa.type.stripPis (nP + ms.nIdx))
    (.internal "direct sum: type former telescope")
  unless tbody == Expr.sort s do
    throw (.internal "direct sum: type former result sort")
  pure (cvTa, s)

/-- `checkBlockTeles` through the index. -/
def checkBlockTelesF (ops : CheckerOps md m) (fe : (FEnv md)) (nP : Nat) :
    List (MemberShape md) → m (List ((ConstantVal md) × Level))
  | [] => pure []
  | ms :: rest => do
    let r ← checkBlockTeleF ops fe nP ms
    let rs ← checkBlockTelesF ops fe nP rest
    pure (r :: rs)

/-- `checkBlockDomsAt` through the index. -/
def checkBlockDomsAtF (ops : CheckerOps md m) (fe : (FEnv md)) (off : Nat)
    (fvs doms : List (Expr md)) : Nat → m Unit
  | 0 => pure ()
  | j + 1 => do
    let a ← unwrapOr fvs[j]? (.internal "block: domain index")
    let b ← unwrapOr doms[j]? (.internal "block: domain index")
    unless ← ops.isDefEq fe.env (off + j) a.fvarTypeD b do
      throw (.invalid "parameters of all inductive datatypes must match")
    checkBlockDomsAtF ops fe off fvs doms j

/-- `checkBlockAgree` through the index. -/
def checkBlockAgreeF (ops : CheckerOps md m) (fe : (FEnv md)) (nP : Nat)
    (cvTa0 : (ConstantVal md)) (s0 : Level) :
    List ((ConstantVal md) × Level) → m Unit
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
    -- each member's projection table is installed at its own sort, and the
    -- kernel branches on whether that sort is `Prop`; `Level.isEquiv` is not
    -- known to be transitive, so `s`'s verdict is required to be `s0`'s
    unless (Level.isEquiv s .zero == some true) == (Level.isEquiv s0 .zero == some true) do
      throw (.notImplemented "block: two equivalent result sorts not both decided to be, \
        or not to be, `Prop`")
    checkBlockAgreeF ops fe nP cvTa0 s0 rest

/-- `consBlockInds` through the index. -/
def consBlockIndsF (p₁ : (BlockShape md)) (isRec : Bool) :
    List (ConstantVal md) → Nat → (FEnv md) → (FEnv md)
  | [], _, fe => fe
  | cvTa :: rest, i, fe =>
    consBlockIndsF p₁ isRec rest (i + 1) (fe.push (.indInfo cvTa (blockCapsAt p₁ i isRec)))

/-- `checkBlockInds` through the index. -/
def checkBlockIndsF (ops : CheckerOps md m) (fe : (FEnv md)) (p : (BlockParts md)) (isRec : Bool) :
    m ((FEnv md) × List (ConstantVal md) × (BlockShape md)) :=
  match p.members with
  | [] => throw (.internal "block: no type former")
  | ms0 :: rest => do
    let (cvTa0, s0) ← checkBlockTeleF ops fe p.nP ms0
    let cvs ← checkBlockTelesF ops fe p.nP rest
    checkBlockAgreeF ops fe p.nP cvTa0 s0 cvs
    let p₁ := p.toBlockShape.withSorts s0 (s0 :: cvs.map (·.2))
    let cvTas := cvTa0 :: cvs.map (·.1)
    pure (consBlockIndsF p₁ isRec cvTas 0 fe, cvTas, p₁)

/-! ## Stage 1b: the constructors -/

/-- `checkDeclCtor` through the index. -/
def checkDeclCtorF (ops : CheckerOps md m) (fe₀ fe : (FEnv md)) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvC : ConstantVal md) (nF : Nat) (cvTa : ConstantVal md) : m (ConstantVal md × List Level) := do
  let cvCa ← checkConstantValF ops fe cvC
  let (_, cbody) ← unwrapOr (cvCa.type.stripPis (nP + nF))
    (.notImplemented "direct sum: constructor telescope")
  unless structCtorResidOk T lps nP nF nIdx cbody do
    throw (.invalid "direct sum: invalid constructor return type")
  let cq ← unwrapOr (openPisAtFvarsF nP cvCa.type 0)
    (.notImplemented "direct sum: constructor telescope")
  let tq ← unwrapOr (openPisAtFvarsF nP cvTa.type 0)
    (.notImplemented "direct sum: type former telescope")
  checkStructDomsAtFA ops fe 0 cq.1.toArray (tq.1.map Expr.fvarTypeD).toArray nP
  let xq ← unwrapOr (openPisAtFvarsF nF cq.2 nP)
    (.notImplemented "direct sum: constructor field telescope")
  unless xq.2.getAppFn == Expr.const T (lps.map .param) &&
      xq.2.getAppArgs.take nP == cq.1 && xq.2.getAppArgs.length == nP + nIdx do
    throw (.notImplemented "direct sum: opened constructor residual")
  unless xq.1.all fun x => x.fvarTypeD.constsResolveF fe₀ do
    throw (.notImplemented "direct sum: field domain after the block")
  unless (xq.2.getAppArgs.drop nP).all fun e => e.constsResolveF fe₀ do
    throw (.invalid "direct sum: index expression mentions the block")
  let sorts ← checkStructFieldSortsIFA ops fe isProp large resSort nP xq.1.toArray
    (xq.2.getAppArgs.drop nP) nF
  pure (cvCa, sorts)

/-- `checkDeclCtors` through the index. -/
def checkDeclCtorsF (ops : CheckerOps md m) (fe₀ fe : (FEnv md)) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvTa : ConstantVal md) :
    List (ConstantVal md × Nat) → m (List (ConstantVal md × Nat) × List (List Level))
  | [] => pure ([], [])
  | c :: cs => do
    let (cvCa, sorts) ← checkDeclCtorF ops fe₀ fe T lps nP nIdx resSort isProp large c.1 c.2
      cvTa
    let (rest, srest) ← checkDeclCtorsF ops fe₀ fe T lps nP nIdx resSort isProp large cvTa cs
    pure ((cvCa, c.2) :: rest, sorts :: srest)

/-- `checkBlockCtors` through the index. -/
def checkBlockCtorsF (ops : CheckerOps md m) (fe₀ fe : (FEnv md)) (p : (BlockShape md)) :
    List ((MemberShape md) × (ConstantVal md)) →
      m (List (List ((ConstantVal md) × Nat)) × List (List (List Level)))
  | [] => pure ([], [])
  | (ms, cvTa) :: rest => do
    let (ctorsA, sortss) ← checkDeclCtorsF ops fe₀ fe ms.cvT.name p.lps p.nP ms.nIdx
      p.resSort p.isProp p.large cvTa ms.ctors
    let (restC, restS) ← checkBlockCtorsF ops fe₀ fe p rest
    pure (ctorsA :: restC, sortss :: restS)

/-! ## Stage 2: the tail -/

/-- `checkBlockIdxSorts` through the index. -/
def checkBlockIdxSortsF (ops : CheckerOps md m) (fe₁ : (FEnv md)) (p : (BlockShape md)) :
    List ((MemberShape md) × (ConstantVal md)) → m (List (List Level))
  | [] => pure []
  | (ms, cvTa) :: rest => do
    let tq ← unwrapOr (openPisAtFvars (p.nP + ms.nIdx) cvTa.type 0)
      (.internal "direct rec: type former telescope")
    let isorts ← checkStructFieldSortsIF ops fe₁ true false p.resSort p.nP (tq.1.drop p.nP) []
      ms.nIdx
    let rest ← checkBlockIdxSortsF ops fe₁ p rest
    pure (isorts :: rest)

/-- `consBlockCtors` through the index. -/
def consBlockCtorsF (nP : Nat) : List (List ((ConstantVal md) × Nat)) → (FEnv md) → (FEnv md)
  | [], fe => fe
  | ctorsA :: rest, fe => consBlockCtorsF nP rest (consSumCtorsF nP ctorsA fe)

/-- `consBlockRecs` through the index. -/
def consBlockRecsF (find? : Key md → Option (ConstantInfo md)) (p : (BlockShape md)) (nP : Nat) :
    Nat → List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)) → (FEnv md) → (FEnv md)
  | _, [], fe => fe
  | m, (cvRa, rhss, _nIdx, ctorsA) :: rest, fe =>
    consBlockRecsF find? p nP (m + 1) rest
      (fe.push (.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m)
        (sumRules find? cvRa.name nP (p.majorIdxAt m) (p.rulePrefixAt m) cvRa.type ctorsA rhss)))

/-- The records `consBlockRecsF` pushes, in push order. -/
def blockRecInfosF (find? : Key md → Option (ConstantInfo md)) (p : (BlockShape md)) (nP : Nat) :
    Nat → List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)) → List (ConstantInfo md)
  | _, [] => []
  | m, (cvRa, rhss, _nIdx, ctorsA) :: rest =>
    .recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m)
        (sumRules find? cvRa.name nP (p.majorIdxAt m) (p.rulePrefixAt m) cvRa.type ctorsA rhss)
      :: blockRecInfosF find? p nP (m + 1) rest

/-- Push a list of records, head first. -/
def FEnv.pushAll : List (ConstantInfo md) → (FEnv md) → (FEnv md)
  | [], fe => fe
  | ci :: rest, fe => FEnv.pushAll rest (fe.push ci)

/-- **`consBlockRecsF`, every record built before the first push**.
A driver may hand `consBlockRecsF` a `find?` that is a closure
over the very `FEnv` it pushes onto (`fe₂.find?`);
threaded through the recursion, that closure holds the index at RC 2
across the first `FEnv.push`, which then copies the whole bucket array
— one full index copy per inductive block.  Here every record is read
first, the closure dies, and the pushes run on a unique index.  Same
value (`consBlockRecsF_eq_fast`, `@[csimp]`): `find?` is a parameter,
not the accumulated environment, so reading it early changes nothing. -/
def consBlockRecsFFast (find? : Key md → Option (ConstantInfo md)) (p : (BlockShape md)) (nP : Nat)
    (m : Nat) (rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)))
    (fe : (FEnv md)) : (FEnv md) :=
  FEnv.pushAll (blockRecInfosF find? p nP m rs) fe

@[csimp] theorem consBlockRecsF_eq_fast : @consBlockRecsF = @consBlockRecsFFast := by
  funext md find? p nP m rs fe
  induction rs generalizing m fe with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨cvRa, rhss, nIdx, ctorsA⟩ := r
    simp only [consBlockRecsF, consBlockRecsFFast, blockRecInfosF, FEnv.pushAll]
    exact ih (m + 1) _

/-! ## The recursor stage -/

/-- `consBlockRecsBare` through the index. -/
def consBlockRecsBareF (p : (BlockShape md)) : Nat → List ((ConstantVal md) × Nat) → (FEnv md) → (FEnv md)
  | _, [], fe => fe
  | m, (cvRa, _nIdx) :: rest, fe =>
    consBlockRecsBareF p (m + 1) rest
      (fe.push (.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) []))

/-!
The recursor stage has NO `F` twin here: it is written once over the
index (`genRecCheck`, `GenRec.lean`, run by `checkBlockRec` with its rule
guard `checkTgtRulesFire`);
`consBlockRecsBareF` is the environment
holding the rule-less recursors its rules are inferred at.
-/

/-! ## The tables and the install -/

/-- `checkBlockTables` through the index. -/
def checkBlockTablesF (w : (StructWalkers md)) (p : (BlockShape md)) :
    List ((MemberShape md) × List ((ConstantVal md) × Nat) × List (List Level) × Level) →
      (FEnv md) → m (FEnv md)
  | [], fe => pure fe
  | (ms, ctorsA, sortss, s) :: rest, fe => do
    let fe' ←
      (match ctorsA, sortss with
       | [cA], [sorts] =>
         if ms.nIdx == 0 then
           checkStructProjTableF w ms.cvT.name cA.1.name p.lps p.nP cA.2 s
             (structProjGuards cA.1.type p.nP cA.2 sorts) 1 cA.1 fe
         else pure fe
       | _, _ => pure fe)
    checkBlockTablesF w p rest fe'

end Mirrors

end Ix.Kernel
