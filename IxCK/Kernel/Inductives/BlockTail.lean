module

public import IxCK.Kernel.Inductives.GenRec
public import IxCK.Kernel.Inductives.LeanRecEq
public import IxCK.Kernel.Inductives.Gate.Syntax

@[expose] public section

/-!
# The inductive installer's pass and tail

`checkBlockGated` (the installer, at given call points; its entry with every
Lean-faithfulness check is `checkBlock`, `BlockGateLean.lean`):
the pass (the formers and the constructors, `BlockInstall.lean`; the
classes the stream's recursor family eliminates, `checkBlockClasses`;
the positivity check walking every class), and the stages after it: the index sorts,
the constructors consed, the recursor stage —
the generated recursors (`genRecCheck`, `GenRec.lean`), every generated
rule required to fire (`checkTgtRulesFire`)
— the stored recursors checked against the generated ones (`checkStoredRecs`: up to
Lean's type-annotation consumption, `LeanRecEq.lean`, and, in a block whose declared terms carry
a `let`, with every stored `let` the declared one, `checkStoredLets`), every rule of the family
to be consed required to fire, that family consed,
and the projection tables.  Its own module because the check is
written over the index (`FEnv`), whose operations sit above the pure
checker's stages.

## The Lean-faithfulness checks' call points

`checkBlockGated` takes a `BlockGate`: the checks that tie the installer's
verdict to Lean's own inductive admission (`inductive.cpp`) beyond what the
model needs, each called where its inputs are in hand.  They only reject
(a check returns or throws), so a run that passes a gate is a run of the
installer, and the model's theorems hold at every gate.  The one gate the
entries run is `leanGate` (`BlockGateLean.lean`); no entry takes a gate
from its caller.

`BlockGate.declared` and `BlockGate.rawRec` see the recogniser's record
`p₀`, whose result sort is a placeholder when a former is not declared as a
syntactic telescope ending in a sort: a check of the sort or of `isProp`
belongs at `BlockGate.pass`, on `BlockPass.p`.

* `BlockGate.declared`, before the formers' stage, on the stream's records
  as declared: Lean's uniform-occurrence check (`check_uniform_ind_occs`)
  and the syntactic parameter reading (`get_params`).
* `BlockGate.rawRec`, where the formers' capability records are set: the
  installer's syntactic `is_rec` (`blockRawRec`), to be confirmed against
  Lean's (`is_rec`, `is_non_rec_structure`).
* `BlockGate.pass`, after the pass (the formers' result sort read through
  `whnf`, the constructors checked and stored as declared, the classes
  read, the positivity walk run), before anything else is consed: Lean's
  auxiliary list (`elim_nested_inductive`), one recursor per class, the
  recursive-field targets (`replace_all_nested`, `is_valid_ind_app`: the
  AUXILIARY-REWRITTEN constructors are reduced, with the auxiliary keys as
  stuck constants, at `BlockPass.env₁` through the operations handed in),
  the elimination level and rule K (`elim_only_at_universe_zero`,
  `is_K_target`: the result sort is `BlockPass.p`'s, the fields' sorts
  `BlockPass.sortsss`), the record pins, and the member-freeness scan of the
  member constructors' walked normal forms (`BlockPass.nfs`).
* `BlockGate.installed`, after the tail: the installed formers'
  capabilities.  The recursors are compared with Lean's in the tail itself
  (`checkStoredRecs`), since what is installed is the stored recursor and the
  model's theorems rest on that comparison at every gate.
-/

namespace Ix.Kernel

variable {md : Mode}

variable {m : Type -> Type} [Monad m] [MonadExcept (CheckError md) m]

/-- **What one pass over the formers, the constructors and the classes
yields**. -/
structure BlockPass (md : Mode) (E : Type) where
  /-- the environment holding all k formers, at the record the pass ran at -/
  env₁ : E
  /-- the annotated formers, in block order -/
  cvTas : List (ConstantVal md)
  /-- the completed record: the sort read -/
  p : (BlockParts md)
  /-- the annotated constructors, per member, AS DECLARED -/
  ctorsAs : List (List ((ConstantVal md) × Nat))
  /-- the fields' sorts, per member, per constructor -/
  sortsss : List (List (List Level))
  /-- the positivity function's field kinds, per member, per constructor -/
  kinds : List (List (List NestFieldKind))
  /-- the positivity function's normal forms, per member, per constructor
  (member-abstracted at the walk's context) -/
  nfs : List (List (Expr md))
  /-- the block's canonical parameter variables (the walk's, the classes') -/
  params : List (Expr md)
  /-- [UNVERIFIED] the pre-pass's reading of the stream's recursor types -/
  rd : (ClassRead md)
  /-- the classes the stream's recursor family eliminates, each checked as a
  major -/
  cls : List (TargetMajor md)
  /-- the positivity check's TABLE: every walked node's constructors,
  normalised and read back (`NestCtorNf`); installer-local, never stored -/
  tbl : Array (NestCtorNf md)

/-- **One pass over the formers, the constructors and the classes** at
the block's `is_rec` verdict (`blockRawRec`, known before any constructor
is looked at, as official's `declare_inductive_types` stores it): the
formers, the constructors, the classes (`checkBlockClasses`: read off the
stream's raw recursor types, each checked as a major), and the positivity
check as ONE walk: every class from the empty frame stack, the members
first (the ROOT frame, `checkBlockPositivity`, with its own lines), then
every outside class (`nestSeeds`: a cache hit, or its frame walked). -/
def checkBlockPass (ops : CheckerOps md m) (env : (Env md)) (p₀ : (BlockParts md)) (isRec : Bool) :
    m (BlockPass md (Env md)) := do
  let (env₁, cvTas, p₁) ← checkBlockInds ops env p₀ isRec
  let pC := p₀.complete p₁
  let (ctorsAs, sortsss) ← checkBlockCtors ops env₁ env₁ pC.toBlockShape
    (pC.members.zip cvTas)
  let (ctx, holes) ← blockNestCtx pC.toBlockShape cvTas env₁.find?
  -- the classes
  let (rd, Ms) ← checkBlockClasses ops (mkFEnv env₁) env₁ pC.toBlockShape ctx.params ctorsAs
  -- positivity: every class from the empty stack, the members (the root frame) first
  let (kinds, nfs, pos) ← checkBlockPositivity ops env₁ env₁.find? pC cvTas ctorsAs
  let st ← nestSeeds ops env₁ ctx (classSeeds ctx holes Ms) pos
  pure ⟨env₁, cvTas, pC, ctorsAs, sortsss, kinds, nfs, ctx.params, rd, Ms, st.ctorNfs⟩

/-- **Every generated rule fires**: each recursor's rules, built at its
position `i` as the install conses them (`tgtStoredRules` at `find?` and
`resolves`, the recursor's major index and rule prefix), have a firing
mode other than `.inert`.  An inert rule never reduces, so a recursor
holding one would not compute on that constructor; the check declines
the block instead. -/
def checkTgtRulesFire (find? : Key md → Option (ConstantInfo md)) (resolves : (Expr md) → Bool)
    (p : (BlockShape md)) : Nat → List ((ConstantVal md) × (TargetMajor md) × List (Expr md)) →
      m Unit
  | _, [] => pure ()
  | i, (cv, M, rhss) :: rest => do
    unless (tgtStoredRules find? resolves cv (p.majorIdxAt i) (p.rulePrefixAt i) M rhss).all
        (·.fire != .inert) do
      throw (.notImplemented msg!"generated recursor {cv.name}: a generated recursor rule \
        does not fire")
    checkTgtRulesFire find? resolves p (i + 1) rest

/-- **The installer's recursor stage**: the
GENERATED recursor stage `genRecCheck` (`GenRec.lean`) at the
constructors' environment `env`, on the stream's own recursor family
(the raw `block`: the pins read it), the pass's classes and table, and
the elimination guard's container bit `nested` (`blockNestedBit`), then
the guard that every generated rule, as the install stores it
(`consBlockRecsT` at `env`), fires (`checkTgtRulesFire`).
Returns every generated recursor with its class and its generated rules
(`tgtRs` is the install's recursor-list format of it).  The pure
operations run it at every index (`ShadowOps.ofOps`). -/
def checkBlockRec (ops : CheckerOps md m) (env : (Env md)) (p : (BlockParts md)) (nested : Bool)
    (params : List (Expr md)) (tbl : List (NestCtorNf md)) (rd : (ClassRead md)) (Ms : List (TargetMajor md))
    (block : List (ConstantInfo md)) (cvTas : List (ConstantVal md)) :
    m (List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) := do
  let out ← genRecCheck (ShadowOps.ofOps ops) (mkFEnv env) p.toBlockShape nested params tbl rd Ms
    cvTas block
  checkTgtRulesFire env.find? (·.constsResolve env) p.toBlockShape 0 out
  pure out

/-- Does `e` contain a `let`? -/
def gateHasLet : Expr md → Bool
  | .letE .. => true
  | .app f a => gateHasLet f || gateHasLet a
  | .lam t b _ | .forallE t b _ => gateHasLet t || gateHasLet b
  | .proj _ _ e => gateHasLet e
  | .fvar _ t => gateHasLet t
  | .bvar _ | .sort _ | .const _ _ | .lit _ => false

/-- The block's declared formers or constructors carry a `let` (the scan `gatePass` makes). -/
def blockHasLet (p : BlockShape md) : Bool :=
  p.members.any (fun ms => gateHasLet ms.cvT.type) || p.allCtors.any (fun c => gateHasLet c.1.type)

/-- The domains of the first `n` binders of a syntactic telescope of `∀`s or `λ`s, and what
follows them. -/
def teleDoms : Nat → Expr md → Option (List (Expr md) × Expr md)
  | 0, e => some ([], e)
  | n + 1, .forallE t b _ => (teleDoms n b).map fun (ts, e) => (t :: ts, e)
  | n + 1, .lam t b _ => (teleDoms n b).map fun (ts, e) => (t :: ts, e)
  | _ + 1, _ => none

/-- Some number of consumed layers of the declared domain `t`, its loose bound variables from
`c` on lifted by `amount`, is the stored domain `d` (`eqUpToLevels`), at a budget of layers. -/
def storedLetDomAddr (find? : Key md → Option (ConstantInfo md)) (amount c : Nat) (d : Expr md) :
    Nat → Expr md → Bool
  | 0, _ => false
  | fuel + 1, t =>
    if Inductives.Gate.eqUpToLevels (t.liftLooseBVars amount c) d == some true then true
    else if Semantics.leanWrapperHead t then
      match Semantics.consumeLeanOnce find? t with
      | some a => storedLetDomAddr find? amount c d fuel a
      | none => false
    else false

/-- Some consumption of the declared domain `D` (Lean's full one in Source mode; any number of
layers in the address modes, as `leanDom`), its loose bound variables from `c` on lifted by
`amount`, is the stored domain `d` (`eqUpToLevels`). `false` when undecided. -/
def storedLetDomOk (find? : Key md → Option (ConstantInfo md)) (amount c : Nat) (D d : Expr md) :
    Bool :=
  if Semantics.sourceConsumption md then
    match Semantics.consumeLeanAll find? D with
    | some (a, _) => Inductives.Gate.eqUpToLevels (a.liftLooseBVars amount c) d == some true
    | none => false
  else storedLetDomAddr find? amount c d (Semantics.exprSize D + 1) D

/-- A stored domain where Lean's recursor holds a parameter's or a field's domain: when it or
the declared domain `D` carries a `let`, it is `D` as Lean consumes it (`storedLetDomOk`). -/
def storedLetDom (find? : Key md → Option (ConstantInfo md)) (amount c : Nat) (D d : Expr md) :
    Bool :=
  if gateHasLet d || gateHasLet D then storedLetDomOk find? amount c D d else true

/-- The field domains of declared constructor `C` (after the block's `nP` parameters). -/
def declaredFields (p : BlockShape md) (C : Key md) : Option (List (Expr md)) := do
  let (cv, nF) ← p.allCtors.find? (·.1.name == C)
  let (_, body) ← cv.type.stripPis p.nP
  let (ds, _) ← teleDoms nF body
  pure ds

/-- A stored minor premise's type at prefix slot `s`, for constructor `C` with inductive
hypotheses `ihs`: its fields' domains are Lean's (`storedLetDom`, lifted past the `s` slots
before it); its hypotheses and its conclusion carry no `let`. -/
def storedLetMinor (find? : Key md → Option (ConstantInfo md)) (p : BlockShape md) (s : Nat)
    (C : Key md) (nIh : Nat) (d : Expr md) : Bool :=
  match declaredFields p C with
  | none => false
  | some Ds =>
    match teleDoms (Ds.length + nIh) d with
    | none => false
    | some (ds, concl) =>
      (List.range Ds.length).all (fun f =>
        storedLetDom find? s f (Ds.getD f (.sort .zero)) (ds.getD f (.sort .zero))) &&
      !((ds.drop Ds.length).any gateHasLet) && !gateHasLet concl

/-- The stored domains of a recursor's prefix (its type's or a rule's): the parameters' are
Lean's, read off the first former's type; a minor premise's is checked by `storedLetMinor`; a
motive's carries no `let`. -/
def storedLetPrefix (find? : Key md → Option (ConstantInfo md)) (p : BlockShape md)
    (rd : ClassRead md) (ds : List (Expr md)) : Bool :=
  match p.members.head?.bind (fun ms => ms.cvT.type.stripPis p.nP) with
  | none => false
  | some (Ps, _) =>
    (List.range p.nP).all (fun j =>
      storedLetDom find? 0 0 ((Ps.getD j (.sort .zero, default)).1) (ds.getD j (.sort .zero))) &&
    (List.range rd.slots.length).all fun s =>
      let d := ds.getD (p.nP + s) (.sort .zero)
      match (rd.slots[s]? : Option (ClassSlot md)) with
      | some (.minor _ C ihs) => storedLetMinor find? p s C ihs.length d
      | _ => !gateHasLet d

/-- **Every stored `let` is the declared one**, in a block whose declared terms carry a `let`:
Lean's recursors keep the `let`s of the declared parameter domains (the first former's) and
field domains (the constructors'), consumed at the head as Lean consumes them. The stored
recursor's parameter and field domains, in its type and in its rules (`rulesS`, in the order of
the class's constructors `ctors`), are those domains when either side carries a `let`; nowhere
else does a stored `let` occur. `false` when this fails or is undecided. -/
def checkStoredLets (find? : Key md → Option (ConstantInfo md)) (p : BlockShape md)
    (rd : ClassRead md) (ctors : List (ConstantVal md × Nat))
    (ty : Expr md) (rhss : List (Expr md)) : Bool :=
  let rP := p.nP + rd.slots.length
  (match teleDoms rP ty with
   | some (ds, rest) => storedLetPrefix find? p rd ds && !gateHasLet rest
   | none => false) &&
  (ctors.zip rhss).all fun ((cv, nF), rhs) =>
    match teleDoms (rP + nF) rhs, declaredFields p cv.name with
    | some (ds, body), some Ds =>
      Ds.length == nF &&
      storedLetPrefix find? p rd (ds.take rP) &&
      (List.range nF).all (fun f =>
        storedLetDom find? rd.slots.length f (Ds.getD f (.sort .zero))
          (ds.getD (rP + f) (.sort .zero))) &&
      !gateHasLet body
    | _, _ => false

/-- **The walk's shape of recursor `i`** (`LeanRecShape`), whose class major is `M`: the block's
parameter count; per prefix slot, a motive or a minor premise with its inductive hypotheses
(the pre-pass's reading `rd`); per rule, in `M`'s constructor order, the slot of the minor
premise of the recursor's class (`rd.recCls`) at that constructor, and its field count.
`none` when a constructor has no minor premise in the prefix. -/
def storedRecShape (p : BlockShape md) (rd : ClassRead md) (i : Nat) (M : TargetMajor md) :
    Option Semantics.LeanRecShape := do
  let c := rd.recCls.getD i 0
  let slots := rd.slots.map fun
    | .motive _ => none
    | .minor _ _ ihs => some ihs.length
  let rules ← M.ctors.mapM fun (cv, nF) => do
    let s ← (List.range rd.slots.length).find? fun s =>
      match (rd.slots[s]? : Option (ClassSlot md)) with
      | some (.minor c' C _) => c' == c && C == cv.name
      | _ => false
    pure (s, nF)
  pure ({ nP := p.nP, slots, rules } : Semantics.LeanRecShape)

/-- **An auxiliary recursor's nested reading**, constants unchecked: `nestedRuleSyn` of the type
`ty` at recursor `i`'s major index and rule prefix, the major's parameter count `nPc` and level
parameters `lps`. The installed rules of an auxiliary recursor fire as its type reads
(`auxRuleFireR`); two types reading alike here read alike under every constant test. -/
def auxMajorRead (p : BlockShape md) (i nPc : Nat) (lps : List LevelParam) (ty : Expr md) :
    Option (List Level × List (Expr md)) :=
  Expr.nestedRuleSyn (fun _ => true) lps ty (p.majorIdxAt i) (p.rulePrefixAt i) nPc

/-- **The K shape** of the recursor at rule prefix `rP` whose major is `M`: at a member major,
every constructor whose rule is stored with K (`recRuleKOf`) sits under the parameters, one
motive and one minor premise (`rP = M.nPc + 2`). Rules at an outside major are stored without
K (`tgtStoredRules`), so an outside major passes. -/
def kShapeOk (find? : Key md → Option (ConstantInfo md)) (rP : Nat) (M : TargetMajor md) : Bool :=
  M.member.isNone || M.ctors.all fun c => !recRuleKOf find? c.1.name || rP == M.nPc + 2

/-- **One stored recursor against the generated one**: `stored` is recursor `i` as the block
carries it, `gen` the generated recursor at the same position with its class major `M`, `lets`
whether the block's declared terms carry a `let`. The name, the level parameters, the rule
count, constructor keys and field counts must agree with the generated ones. Every rule the install
stores with K must sit under one motive and one minor premise (`kShapeOk`); then `leanRecEq`,
the stored recursor up to Lean's annotation consumption, at a member major and at an outside
major alike
(the minor premises are shared by every recursor of the block, and Lean builds all of them from
the same consumed locals). At an outside major the built type must read as the generated one at
the major premise (`auxMajorRead`), so the installed rules fire as the generated ones. With `lets`, stored `let`s are compared by their ζ-reducts, and each
must be the declared one (`checkStoredLets`). The result is the generated entry with the built
type and right-hand sides (the stored terms, let-free, with the generated binders' zero-ness
data). -/
def checkStoredRec (find? : Key md → Option (ConstantInfo md)) (p : BlockShape md)
    (rd : ClassRead md) (lets : Bool) (i : Nat) (stored : ConstantVal md × Nat × Nat × List (RecRule md))
    (gen : ConstantVal md × TargetMajor md × List (Expr md)) :
    m (ConstantVal md × TargetMajor md × List (Expr md)) := do
  let (cvS, _, _, rulesS) := stored
  let (cvG, M, rhssG) := gen
  unless cvS.name == cvG.name && cvS.levelParams == cvG.levelParams do
    throw (.invalid "recursor: the stored recursor's name or level parameters are not the \
      generated one's")
  unless rulesS.length == rhssG.length && rulesS.length == M.ctors.length &&
      (rulesS.zip M.ctors).all (fun (r, c) => r.ctor == c.1.name && r.nfields == c.2) do
    throw (.invalid "recursor: the stored recursor's rule count, constructor key or field count is not \
      the generated one")
  unless kShapeOk find? (p.rulePrefixAt i) M do
    throw (.invalid "recursor: a rule stored with K is not under exactly one motive and one \
      minor premise after the parameters")
  let dRhss := rulesS.map (·.rhs)
  let some sh := storedRecShape p rd i M
    | throw (.notImplemented "recursor: a rule's constructor has no minor premise")
  match Semantics.leanRecEq find? cvG.levelParams { sh with lets } cvG.type rhssG cvS.type dRhss with
  | .ok (ty, rhss) =>
    if M.member.isNone then
      unless auxMajorRead p i M.nPc cvG.levelParams ty ==
          auxMajorRead p i M.nPc cvG.levelParams cvG.type do
        throw (.notImplemented "recursor: an auxiliary recursor's major premise is not read as \
          the generated one's")
    if lets then
      unless M.member.isSome && checkStoredLets find? p rd M.ctors cvS.type dRhss do
        throw (.notImplemented "recursor: a stored `let` is not shown to be the declared one")
    pure ({ cvG with type := ty }, M, rhss)
  | .error .differ => throw (.invalid "recursor: the stored recursor is not Lean's for the \
      generated one")
  | .error .undecided => throw (.notImplemented "recursor: comparison of the stored recursor \
      undecided (a level comparison, a level parameter, or the budget)")
  | .error .shape => throw (.notImplemented "recursor: a type-annotation wrapper Lean consumes \
      is not stored as the identity")

/-- `checkStoredRec` at every position, from position `i`. -/
def checkStoredRecsFrom (find? : Key md → Option (ConstantInfo md)) (p : BlockShape md)
    (rd : ClassRead md) (lets : Bool) : Nat → List (ConstantVal md × Nat × Nat × List (RecRule md)) →
      List ((ConstantVal md) × (TargetMajor md) × List (Expr md)) →
      m (List ((ConstantVal md) × (TargetMajor md) × List (Expr md)))
  | _, [], [] => pure []
  | i, s :: ss, g :: gs => do
    let x ← checkStoredRec find? p rd lets i s g
    let xs ← checkStoredRecsFrom find? p rd lets (i + 1) ss gs
    pure (x :: xs)
  | _, _, _ => throw (.invalid "recursor: the block does not carry the generated number of \
      recursors")

/-- **The stored recursors, checked against the generated family `out`**, position by position
(`checkStoredRec`): `blockSplit block`'s recursors, at the walk's environment lookup `find?`, the
block's shape `p` and the pre-pass's reading `rd`, with the block's `let` scan (`blockHasLet`)
made once.  Returns the family the install conses. -/
def checkStoredRecs (find? : Key md → Option (ConstantInfo md)) (p : BlockShape md)
    (rd : ClassRead md) (block : List (ConstantInfo md))
    (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) :
    m (List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) := do
  let some (_, _, rs) := blockSplit block
    | throw (.invalid "recursor: the block does not split")
  checkStoredRecsFrom find? p rd (blockHasLet p) 0 rs out

/-- **The checked family consed, at its majors**: each
recursor with its rules at ITS major (`tgtStoredRules`: the major's
parameter count and constructors; `.nested` at an outside major).  At
member majors it is `consBlockRecs`.
`resolves` is the constructors' environment's resolution test (the
`.nested` pins' guard). -/
def consBlockRecsT (find? : Key md → Option (ConstantInfo md)) (resolves : (Expr md) → Bool)
    (p : (BlockShape md)) : Nat → List ((ConstantVal md) × (TargetMajor md) × List (Expr md)) → (Env md) → (Env md)
  | _, [], env => env
  | m, (cv, M, rhss) :: rest, env =>
    consBlockRecsT find? resolves p (m + 1) rest
      ⟨.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
        (tgtStoredRules find? resolves cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss)
        :: env.consts⟩

/-- **The projection table at every STRUCTURE-LIKE member** (one
constructor, no index): the member's table at the tagged tower's
projection offset `1`, at the member's OWN result sort `s` (the sort its
installed former's telescope ends in, which may differ from member 0's up to
`Level.isEquiv`); nothing at any other member. -/
def checkBlockTables (p : (BlockShape md)) :
    List ((MemberShape md) × List ((ConstantVal md) × Nat) × List (List Level) × Level) →
      (Env md) → m (Env md)
  | [], env => pure env
  | (ms, ctorsA, sortss, s) :: rest, env => do
    let env' ←
      (match ctorsA, sortss with
       | [cA], [sorts] =>
         if ms.nIdx == 0 then
           checkStructProjTable ms.cvT.name cA.1.name p.lps p.nP cA.2 s
             (structProjGuards cA.1.type p.nP cA.2 sorts) 1 cA.1 env
         else pure env
       | _, _ => pure env)
    checkBlockTables p rest env'

/-- **The install after the pass**: the
index binders' sorts, the constructors consed,
the recursor stage, the stored recursors checked against the generated ones
(`checkStoredRecs`), every rule of the checked family required to fire at the type it is
consed with (`checkTgtRulesFire`), that family consed at its majors, and the
projection tables. -/
def checkBlockTail (ops : CheckerOps md m) (block : List (ConstantInfo md))
    (q : BlockPass md (Env md)) : m (Env md) := do
  let p := q.p
  let _isorts ← checkBlockIdxSorts ops q.env₁ p.toBlockShape (p.members.zip q.cvTas)
  let env₂ := consBlockCtors p.nP q.ctorsAs q.env₁
  let out ← checkBlockRec ops env₂ p (blockNestedBit p.toBlockShape q.kinds) q.params
    q.tbl.toList q.rd q.cls block q.cvTas
  let out' ← checkStoredRecs env₂.find? p.toBlockShape q.rd block out
  checkTgtRulesFire env₂.find? (·.constsResolve env₂) p.toBlockShape 0 out'
  let env₃ := consBlockRecsT env₂.find? (·.constsResolve env₂) p.toBlockShape 0 out' env₂
  checkBlockTables p.toBlockShape
    (p.members.zip (q.ctorsAs.zip (q.sortsss.zip p.memberSorts))) env₃

/-- **The call points of the Lean-faithfulness checks** (see the module
docstring): each receives what is in hand where it runs, and either
returns or throws. -/
structure BlockGate (md : Mode) (m : Type → Type) where
  /-- before the formers' stage, on the stream's records as declared (the
  record's `resSort`/`isProp` are not yet read) -/
  declared : List (ConstantInfo md) → BlockParts md → m Unit
  /-- where the formers' capability records are set: the declared records
  and the installer's `is_rec` verdict (`blockRawRec`) the formers are
  installed at (the record's `resSort`/`isProp` are not yet read) -/
  rawRec : List (ConstantInfo md) → BlockParts md → Bool → m Unit
  /-- after the pass, before the tail: the checker's operations (for the
  reduction of the auxiliary-rewritten constructors), the stream's records
  and the pass -/
  pass : CheckerOps md m → List (ConstantInfo md) → BlockPass md (Env md) → m Unit
  /-- after the tail: the checker's operations, the stream's records, the
  pass and the environment holding the installed block -/
  installed : CheckerOps md m → List (ConstantInfo md) → BlockPass md (Env md) → Env md → m Unit

/-- Check and install an inductive block at the call points `gate`: the
distinct names, the pass over the formers, the constructors and the classes
at official's `is_rec` (`blockRawRec`), and the install after it.  The
statement the model's theorems are about; the executed entry is `checkBlock`,
which fixes `gate` to `leanGate`. -/
def checkBlockGated (gate : BlockGate md m) (ops : CheckerOps md m) (env : (Env md))
    (block : List (ConstantInfo md)) (p₀ : (BlockParts md)) : m (Env md) := do
  unless (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup do
    throw (.invalid "direct rec: duplicate constructor")
  gate.declared block p₀
  let isRec := blockRawRec p₀
  gate.rawRec block p₀ isRec
  let q ← checkBlockPass ops env p₀ isRec
  gate.pass ops block q
  let env' ← checkBlockTail ops block q
  gate.installed ops block q env'
  pure env'

end Ix.Kernel
