module

public import IxCK.Kernel.Inductives.SumInstall
public import IxCK.Kernel.Inductives.SumParts
public import IxCK.Kernel.Inductives.BlockRec

@[expose] public section

/-!
# The uniform inductive install, at k members

ONE installer over `BlockParts` (`IxCK/Kernel/Inductives/BlockParts.lean`),
in official's order (`declare_inductive_types`, `check_constructors`,
`declare_recursors`, `inductive.cpp`):

0. the members' and the constructors' names are distinct;
1. **PASS**: every member's type former — the constant check,
   official's telescope loop (`checkSumTele`), the result sort — and,
   from member 1 on, official's two agreements (the parameter domains
   are definitionally member 0's; the result sorts are equivalent);
   THEN all k formers are consed at once (nothing of a constructor is
   looked at before every former is in the environment), the
   constructors are checked per member at THAT environment, the classes
   the stream's recursor family eliminates are read off its raw recursor
   types and checked (`checkBlockClasses`), and the ONE positivity
   function walks every class from the empty frame stack — the members'
   constructors as the root frame, then every outside class
   (`checkBlockPass`, `BlockTail.lean`);
2. **TAIL**: the index binders' sorts, the
   constructors consed, the recursor stage, and the projection table at
   every structure-like member.

The recursor stage (`BlockTail.lean`) GENERATES the recursors
(`genRecCheck`, `GenRec.lean`) at every `k`: the stream's recursor
types are compared with the generated ones, the stream's rules are
never read.
-/

-- the `simp only` sets below are written for robustness against the
-- normal forms of the two sides, and several entries fire on one side only
set_option linter.unusedSimpArgs false

namespace Ix.Kernel

variable {md : Mode}

variable {m : Type -> Type} [Monad m] [MonadExcept (CheckError md) m]

/-! ## The capability record, per member -/

/-- **The capability record of member `m`**: official's
`is_non_rec_structure` (`inductive.cpp:28`, v4.34.0) is
`ncnstrs == 1 && nindices == 0 && !is_rec` with `is_rec` read over ALL
constructors of ALL members, so η and unit-likeness are the MEMBER's
data at the BLOCK's recursion verdict; rule K is official's
`is_K_target`, which requires `m_ind_types.size() == 1` — a one-member
block.  BOTH η (`try_eta_struct_core`, `type_checker.cpp:896`) and
unit-η (`is_def_eq_unit_like`, `type_checker.cpp:1162`) are gated on
`is_non_rec_structure`, so both carry `!isRec` (unit-η at a member of a
recursive block would accept more than Lean).  At a FIELDLESS constructor
of a non-recursive block the record claims BOTH unit-likeness and η, as
Lean's gate does: the recursor's major-premise rescue (`Core.lean`, its η
arm at a fieldless constructor) keys on η.  (Granting η at a recursive
structure-like is sound in the model but not in practice: at a reflexive
`W1 α = sup (a : α) (f : Nat → W1 α)` `isDefEq` spins through
η-expansion; Lean's `!is_rec` is load-bearing.)

The record also carries Lean's `inductive_val.all`, `nparams` and
`cnstrs` (`IndCaps.all`, `nparams`, `ctors`), which nested positivity
reads at a container of a later block. -/
def blockCapsAt (p : (BlockShape md)) (mi : Nat) (isRec : Bool) : (IndCaps md) :=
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

/-- Does some binder domain of the SYNTACTIC `∀`-telescope of `e`
mention one of `names`?  No reduction: the walk stops at the first
non-`∀`, as official's `while (is_pi(t))` loop does. -/
def Expr.piDomsMentionAny (names : List (Key md)) : (Expr md) → Bool
  | .forallE ty b _ => ty.mentionsAnyConst names || b.piDomsMentionAny names
  | _ => false

/-- **Official's `is_rec`** (`inductive.cpp:308`, v4.34.1, stored by
`declare_inductive_types` into every member's `inductive_val`): does
SOME member of the block occur in SOME binder domain of the syntactic
`∀`-telescope of SOME DECLARED constructor type of SOME member?  A
`find` on the raw domain — no `whnf`, so a domain `Const Nat T` whose
reduct is block-free still counts (reading the verdict off the
positivity walk's normalised kinds instead would accept more than
Lean).  Known before any
constructor is checked, so the formers are installed at it once.  The
parameter domains count too. A lambda in such a domain can bind
the arguments of a uniform occurrence (`inductive.cpp:144-160`). -/
def blockRawRec (p : (BlockParts md)) : Bool :=
  p.members.any fun ms => ms.ctors.any fun c => c.1.type.piDomsMentionAny p.memberNames

/-! ## Stage 1: the formers -/

/-- One member's type former: the constant check, official's telescope
loop and the result sort — without the environment cons,
which at k members happens only once every former has been checked. -/
def checkBlockTele (ops : CheckerOps md m) (env : (Env md)) (nP : Nat) (ms : (MemberShape md)) :
    m ((ConstantVal md) × Level) := do
  let cvTa₀ ← checkConstantVal ops env ms.cvT
  let (cvTa, s) ← checkSumTele ops env ms.cvT (nP + ms.nIdx) cvTa₀
  let (_, tbody) ← unwrapOr (cvTa.type.stripPis (nP + ms.nIdx))
    (.internal "direct sum: type former telescope")
  unless tbody == Expr.sort s do
    throw (.internal "direct sum: type former result sort")
  pure (cvTa, s)

/-- The members' type formers, in block order. -/
def checkBlockTeles (ops : CheckerOps md m) (env : (Env md)) (nP : Nat) :
    List (MemberShape md) → m (List ((ConstantVal md) × Level))
  | [] => pure []
  | ms :: rest => do
    let r ← checkBlockTele ops env nP ms
    let rs ← checkBlockTeles ops env nP rest
    pure (r :: rs)

/-- **The parameter-domain agreement's own comparison**
(`checkStructDomsAt` with official's verdict): between MEMBERS a
domain mismatch is a REJECT — official's `check_inductive_types` fails
with "parameters of all inductive datatypes must match" — where the
shared helper, written for the constructor stage's parameter pins,
declines.  Walks from the last binder to the first, as it does. -/
def checkBlockDomsAt (ops : CheckerOps md m) (env : (Env md)) (off : Nat)
    (fvs doms : List (Expr md)) : Nat → m Unit
  | 0 => pure ()
  | j + 1 => do
    let a ← unwrapOr fvs[j]? (.internal "block: domain index")
    let b ← unwrapOr doms[j]? (.internal "block: domain index")
    unless ← ops.isDefEq env (off + j) a.fvarTypeD b do
      throw (.invalid "parameters of all inductive datatypes must match")
    checkBlockDomsAt ops env off fvs doms j

/-- **Official's two agreements between the members**
(`check_inductive_types`, `inductive.cpp`): every member's parameter
domains are DEFINITIONALLY member 0's, and every member's result sort
is equivalent to member 0's.  Both are REJECTS with official's
messages.  A one-member block reaches this with an empty list and is
not touched. -/
def checkBlockAgree (ops : CheckerOps md m) (env : (Env md)) (nP : Nat)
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
    checkBlockDomsAt ops env 0 tq.1 (tq0.1.map Expr.fvarTypeD) nP
    unless ← liftFueled "level comparison" (Level.isEquiv s s0) do
      throw (.invalid "mutually inductive types must live in the same universe")
    -- each member's projection table is installed at its own sort, and the
    -- kernel branches on whether that sort is `Prop`; `Level.isEquiv` is not
    -- known to be transitive, so `s`'s verdict is required to be `s0`'s
    unless (Level.isEquiv s .zero == some true) == (Level.isEquiv s0 .zero == some true) do
      throw (.notImplemented "block: two equivalent result sorts not both decided to be, \
        or not to be, `Prop`")
    checkBlockAgree ops env nP cvTa0 s0 rest

/-- The members' formers consed, in block order (member 0 deepest),
each with ITS capability record at the block's `is_rec` verdict. -/
def consBlockInds (p₁ : (BlockShape md)) (isRec : Bool) :
    List (ConstantVal md) → Nat → (Env md) → (Env md)
  | [], _, env => env
  | cvTa :: rest, i, env =>
    consBlockInds p₁ isRec rest (i + 1) ⟨.indInfo cvTa (blockCapsAt p₁ i isRec) :: env.consts⟩

/-- **Stage 1**: the k type formers, checked, agreed and consed —
official's `declare_inductive_types`, which puts every former in the
environment before any constructor is looked at. -/
def checkBlockInds (ops : CheckerOps md m) (env : (Env md)) (p : (BlockParts md)) (isRec : Bool) :
    m ((Env md) × List (ConstantVal md) × (BlockShape md)) :=
  match p.members with
  | [] => throw (.internal "block: no type former")
  | ms0 :: rest => do
    let (cvTa0, s0) ← checkBlockTele ops env p.nP ms0
    let cvs ← checkBlockTeles ops env p.nP rest
    checkBlockAgree ops env p.nP cvTa0 s0 cvs
    let p₁ := p.toBlockShape.withSorts s0 (s0 :: cvs.map (·.2))
    let cvTas := cvTa0 :: cvs.map (·.1)
    pure (consBlockInds p₁ isRec cvTas 0 env, cvTas, p₁)

/-! ## Stage 1b: the constructors -/

/-- One constructor's type, stored AS DECLARED: the ordinary constant
check, the annotated result shape (the family at the parameters followed
by `nIdx` index expressions), the parameter pins against the type
former's opened telescope, the resolution of the field domains at `env₀`,
and the per-field universe bound (`env₀` is the environment the field
domains must resolve in, `env` the one holding the type former).  Returns
the annotated constructor and its fields' sorts (the projection table's
guard levels at a structure-like member are computed from them).

It is `checkSumCtor` without the field-domain normalisation
(`normCtorVal`): positivity is the walk's (`checkBlockPositivity`), which
reduces the stored constructor itself, so the stored type is the
declared one. -/
def checkDeclCtor (ops : CheckerOps md m) (env₀ env : (Env md)) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvC : ConstantVal md) (nF : Nat) (cvTa : ConstantVal md) : m (ConstantVal md × List Level) := do
  let cvCa ← checkConstantVal ops env cvC
  let (_, cbody) ← unwrapOr (cvCa.type.stripPis (nP + nF))
    (.notImplemented "direct sum: constructor telescope")
  -- Lean's `is_valid_ind_app` on the constructor's result ("invalid
  -- return type", `check_constructors`): the head must be the block at
  -- its own level parameters, applied to exactly the parameters and
  -- `nIdx` further arguments
  unless structCtorResidOk T lps nP nF nIdx cbody do
    throw (.invalid "direct sum: invalid constructor return type")
  let cq ← unwrapOr (openPisAtFvars nP cvCa.type 0)
    (.notImplemented "direct sum: constructor telescope")
  let tq ← unwrapOr (openPisAtFvars nP cvTa.type 0)
    (.notImplemented "direct sum: type former telescope")
  checkStructDomsAt ops env 0 cq.1 (tq.1.map Expr.fvarTypeD) nP
  let xq ← unwrapOr (openPisAtFvars nF cq.2 nP)
    (.notImplemented "direct sum: constructor field telescope")
  -- the opened residual is the family at the opened parameter
  -- variables followed by the index expressions
  unless xq.2.getAppFn == Expr.const T (lps.map .param) &&
      xq.2.getAppArgs.take nP == cq.1 && xq.2.getAppArgs.length == nP + nIdx do
    throw (.notImplemented "direct sum: opened constructor residual")
  unless xq.1.all fun x => x.fvarTypeD.constsResolve env₀ do
    throw (.notImplemented "direct sum: field domain after the block")
  -- the index expressions never mention the block (Lean's
  -- `is_valid_ind_app`: no inductive occurrence in an index argument)
  unless (xq.2.getAppArgs.drop nP).all fun e => e.constsResolve env₀ do
    throw (.invalid "direct sum: index expression mentions the block")
  let sorts ← checkStructFieldSortsI ops env isProp large resSort nP xq.1
    (xq.2.getAppArgs.drop nP) nF
  pure (cvCa, sorts)

/-- `checkDeclCtor` at every constructor of a member, at the environment
holding the type formers; returns the annotated constructors with their
field counts, and beside them the constructors' field sorts. -/
def checkDeclCtors (ops : CheckerOps md m) (env₀ env : (Env md)) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvTa : ConstantVal md) :
    List (ConstantVal md × Nat) → m (List (ConstantVal md × Nat) × List (List Level))
  | [] => pure ([], [])
  | c :: cs => do
    let (cvCa, sorts) ← checkDeclCtor ops env₀ env T lps nP nIdx resSort isProp large c.1 c.2
      cvTa
    let (rest, srest) ← checkDeclCtors ops env₀ env T lps nP nIdx resSort isProp large cvTa cs
    pure ((cvCa, c.2) :: rest, sorts :: srest)

/-- **The block's positivity context** at the canonical parameter
variables `fvsP` (the head former's opened telescope) and an
environment's lookup: the members, their level parameters, the shared
parameter count, the members' index counts and the block's sort. -/
def BlockShape.nestCtx (p : (BlockShape md)) (fvsP : List (Expr md))
    (find? : Key md → Option (ConstantInfo md)) : (NestCtx md) :=
  ⟨p.memberNames, p.lps, p.nP, p.nIdxs, fvsP, p.resSort, find?⟩

/-- The constructors of every member, at the environment holding ALL
the formers (the resolution guard pointed at that same environment, as
the one-member stage does), each stored as declared. -/
def checkBlockCtors (ops : CheckerOps md m) (env₀ env : (Env md)) (p : (BlockShape md)) :
    List ((MemberShape md) × (ConstantVal md)) →
      m (List (List ((ConstantVal md) × Nat)) × List (List (List Level)))
  | [] => pure ([], [])
  | (ms, cvTa) :: rest => do
    let (ctorsA, sortss) ← checkDeclCtors ops env₀ env ms.cvT.name p.lps p.nP ms.nIdx
      p.resSort p.isProp p.large cvTa ms.ctors
    let (restC, restS) ← checkBlockCtors ops env₀ env p rest
    pure (ctorsA :: restC, sortss :: restS)

/-! ## Positivity: the ONE function, on the stored constructors

There is ONE positivity function, and the model's monotonicity is
proved by inversion of its run.  The install runs `nestPos` on the
STORED constructors as the walk's ROOT frame (`nestRoot`,
`Kernel/Inductives/Positivity.lean`): the members abstracted to holes at
the canonical parameter variables, each constructor TYPED there (the
typing the monotonicity proof reads at every hole value — a frame types
its constructors), walked, recorded.  Before the walk, the stored
uniform-occurrence check (`nestUniform`: every member occurrence is
`T.{lps} p⃗`); after it, the fields' universes at the holes
(`checkAbsCtorSorts`).  The walk's kinds are the
model's; the capability record's `is_rec` is official's syntactic one
(`blockRawRec`), not read off them. -/

/-- **The fields' universes at the holes** (the sort half of the
root): the fields of every constructor's positivity NORMAL FORM `tyN`
(the root frame's output) have their universes bounded by the family's
at the holes' context (at a `Type`-valued family) — the model's hole
operator reads every field in the family's universe at every tuple of
the tuple space, which no stored reading reaches; the row reads the
normal form, not the declared type: the model's fields with holes ARE
the normal form's readings.  Beside it, an internal scoping assertion on
`tyN`: its level parameters are the block's (whnf unfolds at the use
site's levels, so it never fires; the model's readings of `tyN` are
level-congruent through it). -/
def checkAbsCtorSorts (ops : CheckerOps md m) (env : (Env md)) (ctx : (NestCtx md)) :
    List ((ConstantVal md) × Nat) → List (List NestFieldKind × (Expr md)) → m Unit
  | c :: cs, o :: os => do
    unless o.2.allLevelParamsDefined ctx.lps do
      throw (.internal "direct rec: a positivity normal form outside the block's level \
        parameters")
    let xq ← unwrapOr (openPisAtFvars c.2 o.2 (ctx.hiAt 0))
      (.internal "direct rec: abstracted constructor fields")
    let _ ← checkStructFieldSortsI ops env (Level.isEquiv ctx.sort .zero == some true) false
      ctx.sort (ctx.hiAt 0) xq.1 [] c.2
    checkAbsCtorSorts ops env ctx cs os
  | [], [] => pure ()
  | _, _ => throw (.internal "direct rec: constructors and positivity normal forms differ in length")

/-- `checkAbsCtorSorts` on every member's constructors. -/
def checkAbsCtorSortsAll (ops : CheckerOps md m) (env : (Env md)) (ctx : (NestCtx md)) :
    List (List ((ConstantVal md) × Nat)) → List (List (List NestFieldKind × (Expr md))) → m Unit
  | cs :: css, os :: oss => do
    checkAbsCtorSorts ops env ctx cs os
    checkAbsCtorSortsAll ops env ctx css oss
  | [], [] => pure ()
  | _, _ => throw (.internal "direct rec: members and positivity normal forms differ in length")

/-- **The walk's context** of a block: the canonical parameter variables
are the first former's opened telescope, `find?` the
environment's lookup (the pure `Env`'s or the index's), with the
members' holes (`nestHoles`).  Built by the positivity check and by the
pass for the classes and their walk (`checkBlockPass`), from the same
inputs. -/
def blockNestCtx (p : (BlockShape md)) (cvTas : List (ConstantVal md))
    (find? : Key md → Option (ConstantInfo md)) :
    m ((NestCtx md) × List (Expr md)) := do
  let cvTa0 ← unwrapOr cvTas.head? (.internal "direct rec: no type former")
  let pq ← unwrapOr (openPisAtFvars p.nP cvTa0.type 0)
    (.internal "direct rec: type former telescope")
  let ctx := p.nestCtx pq.1 find?
  let holes ← unwrapOr (nestHoles ctx) (.internal "direct rec: a member is not a stored former")
  pure (ctx, holes)

/-- **The block's positivity, on its stored constructors** (see the
section docstring), at the walk's context (`blockNestCtx`): the stored
uniform-occurrence check, the root frame, the fields' universes.
Returns the walk's field kinds, its normal forms (member-abstracted, at the
walk's context; OUTPUT only: nothing is stored from them) and its state —
the cache and the recorded constructor normal forms, which the walk of the
other classes continues (`checkBlockPass`, `BlockTail.lean`); the walk's
verdict is the install's. -/
def checkBlockPositivity (ops : CheckerOps md m) (env₁ : (Env md)) (find? : Key md → Option (ConstantInfo md))
    (p : (BlockParts md)) (cvTas : List (ConstantVal md))
    (ctorsAs : List (List ((ConstantVal md) × Nat))) :
    m (List (List (List NestFieldKind)) × List (List (Expr md)) × (NestState md)) := do
  let (ctx, holes) ← blockNestCtx p.toBlockShape cvTas find?
  nestUniform ctx ctorsAs
  -- the root frame on the STORED (declared) constructors; their normal forms are output only
  let (outs, st) ← nestRoot ops env₁ ctx holes ctorsAs {}
  checkAbsCtorSortsAll ops env₁ ctx ctorsAs outs
  pure (outs.map (·.map (·.1)), outs.map (·.map (·.2)), st)

/-- Parameterized `checkBlockPositivity` using `eqLvl` and `rootFuel`. -/
def checkBlockPositivityAt (eqLvl : Level → Level → m Bool) (rootFuel : Expr md → Nat)
    (ops : CheckerOps md m) (env₁ : (Env md)) (find? : Key md → Option (ConstantInfo md))
    (p : (BlockParts md)) (cvTas : List (ConstantVal md))
    (ctorsAs : List (List ((ConstantVal md) × Nat))) :
    m (List (List (List NestFieldKind)) × List (List (Expr md)) × (NestState md)) := do
  let (ctx, holes) ← blockNestCtx p.toBlockShape cvTas find?
  nestUniform ctx ctorsAs
  let (outs, st) ← nestRootAt eqLvl rootFuel ops env₁ ctx holes ctorsAs {}
  checkAbsCtorSortsAll ops env₁ ctx ctorsAs outs
  pure (outs.map (·.map (·.1)), outs.map (·.map (·.2)), st)

theorem checkBlockPositivity_eq_at (ops : CheckerOps md m) (env₁ : Env md)
    (find? : Key md → Option (ConstantInfo md)) (p : BlockParts md)
    (cvTas : List (ConstantVal md)) (ctorsAs : List (List (ConstantVal md × Nat))) :
    checkBlockPositivity ops env₁ find? p cvTas ctorsAs =
      checkBlockPositivityAt defaultEqLvl whnfWalkFuel ops env₁ find? p cvTas ctorsAs := by
  simp only [checkBlockPositivity, checkBlockPositivityAt, nestRoot_eq_at]

/-! ## Stage 2: the tail -/

/-- Every member's INDEX binders' universes, exposed for the model's
index-tuple universe: the member's telescope opened at variables, each
index domain's sort inferred (no bound is checked — the sorts are
read, not compared). -/
def checkBlockIdxSorts (ops : CheckerOps md m) (env₁ : (Env md)) (p : (BlockShape md)) :
    List ((MemberShape md) × (ConstantVal md)) → m (List (List Level))
  | [] => pure []
  | (ms, cvTa) :: rest => do
    let tq ← unwrapOr (openPisAtFvars (p.nP + ms.nIdx) cvTa.type 0)
      (.internal "direct rec: type former telescope")
    let isorts ← checkStructFieldSortsI ops env₁ true false p.resSort p.nP (tq.1.drop p.nP) []
      ms.nIdx
    let rest ← checkBlockIdxSorts ops env₁ p rest
    pure (isorts :: rest)

/-- The members' constructors consed, member by member, in block
order. -/
def consBlockCtors (nP : Nat) : List (List ((ConstantVal md) × Nat)) → (Env md) → (Env md)
  | [], env => env
  | ctorsA :: rest, env => consBlockCtors nP rest (consSumCtors nP ctorsA env)

/-- The members' recursors consed with their rules, in block order.
`find?` is the environment holding the block's constructors (the
recursors' own records are not read by `recRuleBits`). -/
def consBlockRecs (find? : Key md → Option (ConstantInfo md)) (p : (BlockShape md)) (nP : Nat) :
    Nat → List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)) → (Env md) → (Env md)
  | _, [], env => env
  | m, (cvRa, rhss, _nIdx, ctorsA) :: rest, env =>
    consBlockRecs find? p nP (m + 1) rest
      ⟨.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m)
        (sumRules find? cvRa.name nP (p.majorIdxAt m) (p.rulePrefixAt m) cvRa.type ctorsA rhss)
        :: env.consts⟩

/-! ### The recursor stage as CHECKING

`IxCK/Kernel/Inductives/BlockRec.lean` holds the generated pieces
and the primitive-recursion abstraction; here are the three stages
that consume them — the pins, the types, the rules — and the
reject-only conformance check after them. -/

/-- The `k` RULE-LESS recursors, consed in block order: the
environment a rule's right-hand side is annotated, resolved and typed
at (official's `declare_recursors` puts every recursor of the block in
the environment before any rule is looked at). -/
def consBlockRecsBare (p : (BlockShape md)) : Nat → List ((ConstantVal md) × Nat) → (Env md) → (Env md)
  | _, [], env => env
  | m, (cvRa, _nIdx) :: rest, env =>
    consBlockRecsBare p (m + 1) rest
      ⟨.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) [] :: env.consts⟩

/-- **The member's parameter-and-index telescope, opened at the
RECURSOR's own binder numbering**.

The parameters take fvars `0 … nP-1` — the recursor's own first `nP`
binders — and the INDEX telescope takes `rP … rP+nIdx-1`, which is
where the recursor binds its indices.  Without that offset the two
telescopes are not comparable at all: an index domain that mentions an
earlier index names fvar `nP+i` on the member's side and fvar `rP+i`
on the recursor's, so a binder-by-binder `isDefEq` would fail on every
family whose indices depend on one another. -/
def openPisParamsIdx (nP nIdx rP : Nat) (ty : (Expr md)) : Option (List (Expr md) × (Expr md)) :=
  match openPisAtFvars nP ty 0 with
  | none => none
  | some (pfvs, body) =>
    match openPisAtFvars nIdx body rP with
    | none => none
    | some (ifvs, rest) => some (pfvs ++ ifvs, rest)

end Ix.Kernel
