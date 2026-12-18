module

public import IxCK.Kernel.Inductives.SumInstall
public import IxCK.Kernel.Inductives.BlockRec
public import IxCK.Kernel.Inductives.Positivity

@[expose] public section

/-!
# The uniform inductive install, at `k` members (`BlockInstall`)

ONE installer over `BlockParts` (`IxCK/Kernel/Inductives/BlockParts.lean`), in
Lean `v4.34.1`'s order (`declare_inductive_types`, `check_constructors`,
`declare_recursors`):

1. **Stage 1 (formers):** check every member's type former (`checkBlockTele`,
   with R31 item 3 syntactic parameter guard enforced in `BlockParts`), check
   pairwise parameter-domain & universe agreement (`checkBlockAgree`), and cons
   all `k` formers with `blockCapsAt` at official's raw syntactic `is_rec`
   (`blockRawRec`, R31 item 2).
2. **Stage 1b (constructors):** check every constructor of every member at the
   environment holding all `k` formers (`checkBlockCtors`), storing declared
   annotated constructors (NO `normCtorVal` mutation), checking field sorts
   against `resSort` when `!isProp`, verifying index arguments are pre-block &
   member-free (D13 §1.3), and tracking `singleCtorSubsingleton` across every
   possibly-zero block (Gate G5: `Foo.big` / `Foo.atProp`).
3. **Stage 1c (positivity):** run Gate G2 `nestUniform` on **raw pre-zeta**
   declared constructors FIRST (blocking `uh_let_erase_type`,
   `uh_let_erase_value`, `restrict_a27`), then on annotated constructors, then
   `nestRoot` and `checkAbsCtorSortsAll`.
4. **Stage 2 (tail):** index sorts (`checkBlockIdxSorts`), cons constructors
   (`consBlockCtors`), generated + stream recursor checks (`BlockTail.lean`),
   and projection tables (`checkBlockTables`).
-/

namespace Ix.Kernel

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

/-! ## The capability record, per member -/

/-- **The capability record of member `mi`** (R31 item 2: `is_non_rec_structure`
gated on official's raw syntactic `isRec = blockRawRec`, including `unitlike`).
Populates `all`, `nparams`, and `ctors` so downstream nested blocks can read
this member as a container without scanning `env.consts`. -/
def blockCapsAt (p : BlockShape md) (mi : Nat) (isRec : Bool) : IndCaps md :=
  match (p.members.getD mi default).ctors, (p.members.getD mi default).nIdx with
  | [c], nIdx =>
    { eta := nIdx == 0 && !p.isProp && !isRec
      etaCtor := some c.1.name
      etaParams := p.nP
      etaFields := c.2
      unitlike := nIdx == 0 && c.2 == 0 && !isRec
      unitParams := p.nP
      ruleK := p.k == 1 && c.2 == 0 && p.isProp
      sortZ := Level.zeronessOf p.resSort
      all := p.memberNames
      nparams := p.nP
      ctors := [c.1.name] }
  | cs, _ => { all := p.memberNames, nparams := p.nP, ctors := cs.map (·.1.name) }

/-- Does some binder domain of the SYNTACTIC `∀`-telescope of `e` mention one
of `names`? No reduction: stops at the first non-`∀`, matching official
`inductive.cpp:308`. -/
def Expr.piDomsMentionAny (names : List (Key md)) : Expr md → Bool
  | .forallE ty b _ => ty.mentionsAnyConstMemo names || b.piDomsMentionAny names
  | _ => false

/-- **Official's raw syntactic `is_rec`** (`inductive.cpp:308`, R31 item 2):
does some member of the block occur in some syntactic `∀`-binder domain
(parameters included) of some declared constructor of some member? -/
def blockRawRec (p : BlockParts md) : Bool :=
  p.members.any fun ms => ms.ctors.any fun c => c.1.type.piDomsMentionAny p.memberNames

/-! ## Stage 1: the formers -/

/-- One member's type former: constant check, official telescope loop, and
result sort. -/
def checkBlockTele (ops : (CheckerOps md) m) (env : Env md) (nP : Nat) (ms : MemberShape md) :
    m (ConstantVal md × Level) := do
  let cvTa₀ ← checkConstantVal ops env ms.cvT
  let (cvTa, s) ← checkSumTele ops env ms.cvT (nP + ms.nIdx) cvTa₀
  let (_, tbody) ← unwrapOr (cvTa.type.stripPis (nP + ms.nIdx))
    (.internal "direct rec: type former telescope")
  unless tbody == Expr.sort s do
    throw (.internal "direct rec: type former result sort")
  pure (cvTa, s)

/-- All members' type formers, in block order. -/
def checkBlockTeles (ops : (CheckerOps md) m) (env : Env md) (nP : Nat) :
    List (MemberShape md) → m (List (ConstantVal md × Level))
  | [] => pure []
  | ms :: rest => do
    let r ← checkBlockTele ops env nP ms
    let rs ← checkBlockTeles ops env nP rest
    pure (r :: rs)

/-- Parameter-domain agreement across mutual members (REJECT on mismatch,
matching `check_inductive_types`). -/
def checkBlockDomsAt (ops : (CheckerOps md) m) (env : Env md) (off : Nat)
    (fvs doms : List (Expr md)) : Nat → m Unit
  | 0 => pure ()
  | j + 1 => do
    let a ← unwrapOr fvs[j]? (.internal "block: domain index")
    let b ← unwrapOr doms[j]? (.internal "block: domain index")
    unless ← ops.isDefEq env (off + j) a.fvarTypeD b do
      throw (.invalid "parameters of all inductive datatypes must match")
    checkBlockDomsAt ops env off fvs doms j

/-- Pairwise parameter-domain & result-sort agreement across mutual members. -/
def checkBlockAgree (ops : (CheckerOps md) m) (env : Env md) (nP : Nat)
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
    checkBlockDomsAt ops env 0 tq.1 (tq0.1.map Expr.fvarTypeD) nP
    unless ← liftFueled "level comparison" (Level.isEquiv s s0) do
      throw (.invalid "mutually inductive types must live in the same universe")
    checkBlockAgree ops env nP cvTa0 s0 rest

/-- Cons all `k` checked formers in block order (member 0 deepest). -/
def consBlockInds (p₁ : BlockShape md) (isRec : Bool) :
    List (ConstantVal md) → Nat → Env md → Env md
  | [], _, env => env
  | cvTa :: rest, i, env =>
    consBlockInds p₁ isRec rest (i + 1) ⟨.indInfo cvTa (blockCapsAt p₁ i isRec) :: env.consts⟩

/-- **Stage 1**: check, agree, and cons all `k` type formers. -/
def checkBlockInds (ops : (CheckerOps md) m) (env : Env md) (p : BlockParts md) (isRec : Bool) :
    m (Env md × List (ConstantVal md) × BlockShape md) :=
  match p.members with
  | [] => throw (.internal "block: no type former")
  | ms0 :: rest => do
    let (cvTa0, s0) ← checkBlockTele ops env p.nP ms0
    let cvs ← checkBlockTeles ops env p.nP rest
    checkBlockAgree ops env p.nP cvTa0 s0 cvs
    let p₁ := p.toBlockShape.withSort s0
    let cvTas := cvTa0 :: cvs.map (·.1)
    pure (consBlockInds p₁ isRec cvTas 0 env, cvTas, p₁)

/-! ## Stage 1b: the constructors -/

/-- Infer every field's sort, enforcing `u ≤ s` when `!isProp`, and compute the
exact Lean `v4.34.1` per-field subsingleton verdict (`Level.isZero u ||
idxArgs.contains fv`) needed by Gate G5 whenever `!resSort.isNeverZero`. -/
def checkBlockFieldSorts (ops : (CheckerOps md) m) (env : Env md) (isProp : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) : Nat → m (List Level × Bool)
  | 0 => pure ([], true)
  | j + 1 => do
    let fv ← unwrapOr fvs[j]? (.internal "direct rec: field index")
    let ty ← ops.inferType env (nP + j) fv.fvarTypeD
    let u ← ops.ensureSort env (nP + j) ty
    if !isProp then
      unless ← ops.leqLevel u s do
        throw (.invalid "direct rec: field universe too large")
    let subHere := Level.isZero u || idxArgs.contains fv
    let (rest, restSub) ← checkBlockFieldSorts ops env isProp s nP fvs idxArgs j
    pure (rest ++ [u], restSub && subHere)

/-- Check one constructor of member `ms` at `env₁` (holding all `k` formers),
storing the annotated declared constructor verbatim (no `normCtorVal`).
Index arguments must resolve in pre-block `env₀` and be member-free (D13 §1.3).
Returns `(cvCa, fieldSorts, ctorSubsingleton)`. -/
def checkBlockCtor (ops : (CheckerOps md) m) (env₀ env₁ : Env md) (p : BlockShape md)
    (ms : MemberShape md) (cvTa : ConstantVal md) (cvC : ConstantVal md) (nF : Nat) :
    m (ConstantVal md × List Level × Bool) := do
  let cvCa ← checkConstantVal ops env₁ cvC
  let (_, cbody) ← unwrapOr (cvCa.type.stripPis (p.nP + nF))
    (.invalid "direct rec: constructor telescope")
  unless structCtorResidOk ms.cvT.name p.lps p.nP nF ms.nIdx cbody do
    throw (.invalid "direct rec: invalid constructor return type")
  let cq ← unwrapOr (openPisAtFvars p.nP cvCa.type 0)
    (.internal "direct rec: constructor telescope")
  let tq ← unwrapOr (openPisAtFvars p.nP cvTa.type 0)
    (.internal "direct rec: type former telescope")
  checkStructDomsAt ops env₁ 0 cq.1 (tq.1.map Expr.fvarTypeD) p.nP
  let xq ← unwrapOr (openPisAtFvars nF cq.2 p.nP)
    (.internal "direct rec: constructor field telescope")
  unless xq.2.getAppFn == Expr.const ms.cvT.name (p.lps.map .param) &&
      xq.2.getAppArgs.take p.nP == cq.1 && xq.2.getAppArgs.length == p.nP + ms.nIdx do
    throw (.internal "direct rec: opened constructor residual")
  unless xq.1.all fun x => x.fvarTypeD.constsResolve env₁ do
    throw (.invalid "direct rec: field domain after the block")
  let idxArgs := xq.2.getAppArgs.drop p.nP
  unless idxArgs.all (fun e => e.constsResolve env₀ && e.memberFree p.memberNames) do
    throw (.invalid "direct rec: index expression mentions the block")
  let (sorts, ctorSub) ← checkBlockFieldSorts ops env₁ p.isProp p.resSort p.nP xq.1 idxArgs nF
  pure (cvCa, sorts, ctorSub)

/-- Check all constructors of one member. -/
def checkBlockMemberCtors (ops : (CheckerOps md) m) (env₀ env₁ : Env md) (p : BlockShape md)
    (ms : MemberShape md) (cvTa : ConstantVal md) :
    List (ConstantVal md × Nat) →
      m (List (ConstantVal md × Nat) × List (List Level) × Bool)
  | [] => pure ([], [], true)
  | c :: cs => do
    let (cvCa, sorts, sub) ← checkBlockCtor ops env₀ env₁ p ms cvTa c.1 c.2
    let (rest, srest, subRest) ← checkBlockMemberCtors ops env₀ env₁ p ms cvTa cs
    pure ((cvCa, c.2) :: rest, sorts :: srest, sub && subRest)

/-- Check all constructors of every member in block order.
Returns `(ctorsAs, sortsss, allCtorsSubsingleton)` (used by Gate G5 when
`p.k + auxCount == 1 && p.numCtors == 1`). -/
def checkBlockCtors (ops : (CheckerOps md) m) (env₀ env₁ : Env md) (p : BlockShape md) :
    List (MemberShape md × ConstantVal md) →
      m (List (List (ConstantVal md × Nat)) × List (List (List Level)) × Bool)
  | [] => pure ([], [], true)
  | (ms, cvTa) :: rest => do
    let (ctorsA, sortss, sub) ← checkBlockMemberCtors ops env₀ env₁ p ms cvTa ms.ctors
    let (restC, restS, restSub) ← checkBlockCtors ops env₀ env₁ p rest
    pure (ctorsA :: restC, sortss :: restS, sub && restSub)

/-! ## Positivity: Gate G2 (raw pre-zeta + annotated) + `nestRoot` + sorts -/

/-- Check universe bounds and level-parameter scoping on the root frame's
normalised constructors at the holes' context. -/
def checkAbsCtorSorts (ops : (CheckerOps md) m) (env : Env md) (ctx : NestCtx md) :
    List (ConstantVal md × Nat) → List (List NestFieldKind × Expr md) → m Unit
  | c :: cs, o :: os => do
    unless o.2.allLevelParamsDefined ctx.lps do
      throw (.internal "direct rec: a positivity normal form outside the block's level \
        parameters")
    let xq ← unwrapOr (openPisAtFvars c.2 o.2 (ctx.hiAt 0))
      (.internal "direct rec: abstracted constructor fields")
    let _ ← checkStructFieldSortsI ops env (Level.isEquiv ctx.sort .zero == some true) false
      ctx.sort (ctx.hiAt 0) xq.1 [] c.2
    checkAbsCtorSorts ops env ctx cs os
  | _, _ => pure ()

def checkAbsCtorSortsAll (ops : (CheckerOps md) m) (env : Env md) (ctx : NestCtx md) :
    List (List (ConstantVal md × Nat)) → List (List (List NestFieldKind × Expr md)) → m Unit
  | cs :: css, os :: oss => do
    checkAbsCtorSorts ops env ctx cs os
    checkAbsCtorSortsAll ops env ctx css oss
  | _, _ => pure ()

/-- Build the positivity walk's context and root holes from the checked formers. -/
def blockNestCtx (p : BlockShape md) (cvTas : List (ConstantVal md))
    (find? : Key md → Option (ConstantInfo md)) :
    m (NestCtx md × List (Expr md)) := do
  let cvTa0 ← unwrapOr cvTas.head? (.internal "direct rec: no type former")
  let pq ← unwrapOr (openPisAtFvars p.nP cvTa0.type 0)
    (.internal "direct rec: type former telescope")
  let ctx := p.nestCtx pq.1 find?
  let holes ← unwrapOr (nestHoles ctx) (.internal "direct rec: a member is not a stored former")
  pure (ctx, holes)

/-- **Block positivity**:
1. **Gate G2 (pre-zeta)**: runs `nestUniform` on the **RAW declared**
   constructors (`p.members.map (·.ctors)`) BEFORE any ζ-inlining, blocking
   `uh_let_erase_type`, `uh_let_erase_value`, and `restrict_a27`.
2. Runs `nestUniform` on the annotated stored constructors `ctorsAs`.
3. Walks the root frame (`nestRoot`) on `ctorsAs` and checks abstracted field
   sorts (`checkAbsCtorSortsAll`). -/
def checkBlockPositivity (ops : (CheckerOps md) m) (env₁ : Env md)
    (find? : Key md → Option (ConstantInfo md)) (p : BlockParts md)
    (cvTas : List (ConstantVal md)) (ctorsAs : List (List (ConstantVal md × Nat))) :
    m (List (List (List NestFieldKind)) × List (List (Expr md)) × NestState md) := do
  let (ctx, holes) ← blockNestCtx p.toBlockShape cvTas find?
  -- Gate G2: official's `check_uniform_ind_occs` on RAW pre-zeta constructors first!
  nestUniform ctx (p.members.map (·.ctors))
  -- Also on annotated constructors for the root-frame positivity invariant
  nestUniform ctx ctorsAs
  let (outs, st) ← nestRoot ops env₁ ctx holes ctorsAs {}
  checkAbsCtorSortsAll ops env₁ ctx ctorsAs outs
  pure (outs.map (·.map (·.1)), outs.map (·.map (·.2)), st)

/-! ## Stage 2: the tail helpers -/

/-- Infer every member's index binder sorts (for the model's index-tuple universe). -/
def checkBlockIdxSorts (ops : (CheckerOps md) m) (env₁ : Env md) (p : BlockShape md) :
    List (MemberShape md × ConstantVal md) → m (List (List Level))
  | [] => pure []
  | (ms, cvTa) :: rest => do
    let tq ← unwrapOr (openPisAtFvars (p.nP + ms.nIdx) cvTa.type 0)
      (.internal "direct rec: type former telescope")
    let isorts ← checkStructFieldSortsI ops env₁ true false p.resSort p.nP (tq.1.drop p.nP) []
      ms.nIdx
    let rest ← checkBlockIdxSorts ops env₁ p rest
    pure (isorts :: rest)

/-- Cons every member's constructors in block order. -/
def consBlockCtors (nP : Nat) : List (List (ConstantVal md × Nat)) → Env md → Env md
  | [], env => env
  | ctorsA :: rest, env => consBlockCtors nP rest (consSumCtors nP ctorsA env)

/-- Open parameters at `0 ..< nP` and indices at `rP ..< rP + nIdx`. -/
def openPisParamsIdx (nP nIdx rP : Nat) (ty : Expr md) : Option (List (Expr md) × Expr md) :=
  match openPisAtFvars nP ty 0 with
  | none => none
  | some (pfvs, body) =>
    match openPisAtFvars nIdx body rP with
    | none => none
    | some (ifvs, rest) => some (pfvs ++ ifvs, rest)

end Ix.Kernel
