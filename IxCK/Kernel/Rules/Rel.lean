module

public import IxCK.Kernel.CoreDefs
public import IxCK.Kernel.Verify.Level

@[expose] public section

/-!
# The rules tier: a relational description of the core checker and IxVM extensions

The moves the `.verified` core checker makes — extended in Ix with additional
semantically sound rules used by IxVM's consistency development (equality
reflection `Red.eqProof` for constant applications and `DefEq.eqProof` for
closed terms, closed level instantiation
`DefEq.instClosed`, closed well-typed transitivity `DefEq.transClosed`, and the
`PiRed` lifting relation) — as mutually inductive
relations over the checker's own `Expr`, indexed by the environment and
the opening depth `d` (an `fvar` carries its type, so there is no context
list; a binder opens with `.fvar d ty` at depth `d + 1`, exactly as the
checker does). Because of these IxVM extensions, a derivation in `Rules` is
proved sound in the set model (`IxCK/Kernel/Model/Rules/*`), not evidence that
the executable checker or Lean's kernel accepts the term:

* `Red env d e e'` — one relation for `whnfCore` and the `whnf` loop: β
  (gated and certified), ι with the stuck-major rescues, the projection
  rule, literal acceleration, δ, the two literal expansions, the
  congruences the bodies recurse through (`appFn`, `projArg`), and Ix's
  equality-reflection rule (`eqProof`). In that rule a constant application
  may be open. Every free variable of the proof must occur in the application,
  and the proof must have no loose bound variables. `refl`
  and `trans` are constructors: a reduction is a denotation identity,
  so chaining costs nothing semantically, and the checker's loops and
  the major's preparation are chains.
* `DefEq env d a b` — definitional equality.  **No unrestricted `trans`**
  (ruling 1): every non-leaf checker rule carries a further `DefEq` premise
  modelling the recursive structure of `isDefEq` — `redL` is "reduce the left
  side, then the continuation is definitionally equal", and with `Red` holding
  δ and the literal steps it is every continuation of the lazy-delta loop at
  once.  `symm` is a constructor; the right-hand variants of the one-sided
  rules are derived (`IxCK/Kernel/Rules/Derived.lean`).  Ix adds three closed
  IxVM-only rules — `eqProof` (equality reflection), `instClosed`, and
  `transClosed` (transitivity restricted to a closed middle term obtained by
  `PiRed` from a closed well-typed term, preserving the reading/grading
  invariant that unrestricted `trans` would violate).
* `Infer env g d e t` — type inference at a grade `g` (`Grade.full` for
  the front door, `Grade.io` for the infer-only lane).  The grade
  propagates to the recursive premises as `CoreFns.ioView` does; the
  io application rule at a `.never` binder has no argument certificate
  (`appSkip`), and the io λ rule runs no domain-sort check (the
  `g = .full →` premises).
* `Certs env d lic T args` — `iotaCerts`: the telescope certificate of a
  spine, licensed (`lic = true`, the ι and projection slots) or not (the
  rescues' synthetic spines).
* `DefEqList env d as bs` — `defEqList`, pairwise.
* `EtaProjCerts …` — `structEtaProjCerts`, the per-field telescope
  certificates of a projection-function family.

**Premise discipline.**  Each rule's premises are the certificates the
`.verified` checker runs at the cited site — the sub-runs (`Infer`,
`DefEq`, `Red`, the list walks) and the Boolean guards that determine
the *shape* of the conclusion (the stored data read, the arity tests,
the level checks).  Pure dispatch guards that only select a branch and
contribute nothing to the conclusion's shape or to soundness are not
premises (the `a == b` fast path, `quickPair`, `notProofFast`,
`isCtorApp`), so the relation is a superset of the run relation, and
every rule is sound on its own.  No mode index: the relation describes
the `.verified` checker (`betaGate = verifiedChecks = true`), so the
β gate reads `mb.pw.isNever` outright and every telescope walk the
fire paths run is licensed.

**Level premises are semantic.**  Where the checker runs its fixed-fuel
level test (`Level.isEquiv`/`isEquivList … = some true`, which answers
`none` on deep levels it cannot decide in `defaultFuel` steps), the rule
asks for what the soundness proof reads off that test: equality of the
levels' values under every assignment (`Level.eval`, `Level.EvalEqList`),
or a value of `0`.  The bridge derives each from the checker's test
(`Level.isEquiv_sound`, `Level.isEquivList_sound`), so the relation stays
a superset of the run, and a producer that decides levels another way
(a complete procedure) can supply the premise directly.  The tower
guard (`ProjEntry.fireOk`, read by `Red.proj`, and through
`andRescueSlots` by `Red.rescueAnd`; `Infer.proj`'s own guard is the same
test) is `FireSem`: its positive test is semantic, and its one remaining
fueled test, the stored entry's `Level.isEquiv entry.structSort .zero =
some true`, sits in negative position, so a producer only assumes it;
its other case is the entry's O5 bound.

Scoping (`WScoped`, `looseBVarsBounded`, `LeavesBounded`, `CtxOk`) and
readability (`denoteMeta … = some _`) are NOT part of the inductive;
they are premises of the semantic soundness theorems
(`IxCK/Kernel/Model/Rules/*`), whose motives conclude the reduct's and the
inferred type's frame and reading (`Model/Rules/Motive.lean`).

Every checker rule's docstring cites its checker site in
`IxCK/Kernel/Core.lean` (`Core.lean:N` below); the additional IxVM-extension
rules (`Red.eqProof`, `DefEq.eqProof`, `DefEq.instClosed`, `DefEq.transClosed`,
and `PiRed`, among others) have no checker site and exist for IxVM's
soundness/consistency chain rather than the executable checker. For checker
rules, `Core.lean` is the source of truth; a premise that reads wrong against
the cited body is a bug.

The bridge `run ⇒ derivation` is `IxCK/Kernel/Verify/Rules/*`; the
soundness `derivation ⇒ P currency` is `IxCK/Kernel/Model/Rules/*`.  This
module and its siblings under `IxCK/Kernel/Rules/` import the checker's
*definitions* (`Kernel/CoreDefs`: the fuel-free, monad-free helpers
the rules name) and never the bodies, the fueled entry points or the
knot — `tests/layering.sh`'s rules clause is the fence.
-/

namespace Ix.Kernel.Rules

/-- The inference grade: `full` is the declaration front door
(`inferBody`, official's `infer_type_core(e, infer_only = false)`),
`io` the infer-only lane (`inferBodyIO`). -/
inductive Grade where
  | full
  | io
  deriving DecidableEq, Repr

/-- **A tower entry's `Prop` guard, read semantically** (`ProjEntry.fireOk`,
`CoreDefs.lean:1044`, with its positive test semantic): if the stored
structure sort passes the checker's zero test, the field's guard level at
the use's levels is zero under every assignment.  The negative-position
test is the stored entry's; its other case is the entry's O5 bound
(`TowerO5`). -/
def FireSem (entry : ProjEntry md) (us : List Level) : Prop :=
  Level.isEquiv entry.structSort .zero = some true →
    ∀ φ, Level.eval φ (Level.subst entry.levelParams us entry.fieldSort) = 0

/-- **`andRescueSlots`, with each slot's guard read semantically**
(`CoreDefs.lean:1056-1066`): the two tower entries of `And` are stored,
name the rule's constructor at the major's parameter count, and pass
`FireSem` at the levels `ust`. -/
def AndRescueSlotsSem (env : Env md) (ctor : Key md) (nP : Nat) (ust : List Level) : Prop :=
  ∀ j, j < 2 → ∃ e : ProjEntry md, env.findProj? andName j = some e ∧
    e.ctor = ctor ∧ e.numParams = nP ∧ e.numFields = 2 ∧ FireSem e ust

/-- The fourteen binary `Nat` operations `reduceNat` accelerates
(`Core.lean:180-183`; official `reduce_nat`, `type_checker.cpp:639-668`):
the six structural ones and the eight pin-certified WF ones. -/
def natBinOpNames : List (Key md) :=
  [natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName] ++
    natDivModNames

/-! ## `Nat` offsets

IxVM reads a `Nat` term as an offset `base + k` through literals, `Nat.succ` and
`Nat.add _ (lit m)`, and keeps `Nat.add b (lit k)` stuck rather than unfolding
`Nat.add`. The rules `Red.natAddSucc`, `Red.natAddZero` and `DefEq.natOffset`
describe those moves; the definitions below are what they read. -/

/-- **The stored `Nat.add`, as the offset rules read it**: a level-monomorphic
definition of type `Nat → Nat → Nat` whose outer binder's datum is `never` (its
codomain `Nat → Nat` is never a proposition). The rules read the first argument's
membership in `Nat` off that binder. -/
def natAddTyOk : Option (ConstantInfo md) → Bool
  | some (.defnInfo cv _ _) =>
    cv.levelParams.isEmpty &&
    (match cv.type with
     | .forallE d₁ (.forallE d₂ c _) mb =>
       d₁ == .const natName [] && d₂ == .const natName [] && c == .const natName [] &&
         mb.pw.isNever
     | _ => false)
  | _ => false

/-- `b + k` as the offset moves write it: `b` itself at `k = 0`, else
`Nat.add b (lit k)`. -/
def natAddLit (b : Expr md) (k : Nat) : Expr md :=
  if k = 0 then b else .app (.app (.const natAddName []) b) (.lit (.natVal k))

/-- One offset step over `x`, whose own offset is `o`: `(bₓ, kₓ + n)` when `x` has
the offset `(bₓ, kₓ)`, else `(x, n)`. -/
def natOffsetStep (x : Expr md) (o : Option (Expr md × Nat)) (n : Nat) : Expr md × Nat :=
  match o with
  | some (b, k) => (b, k + n)
  | none => (x, n)

/-- **The `Nat` offset of a term**, a split `(base, k)` read syntactically: a literal
`n` is `(lit 0, n)`; `Nat.succ x` is one step of `1` over `x`, and
`Nat.add x (lit m)` one step of `m` (`natOffsetStep`). Any other term has none.
The heads' level lists are not read. -/
def natOffsetOf : Expr md → Option (Expr md × Nat)
  | .lit (.natVal n) => some (.lit (.natVal 0), n)
  | .app (.const c _) x =>
    if c = natSuccName then some (natOffsetStep x (natOffsetOf x) 1) else none
  | .app (.app (.const c _) x) (.lit (.natVal m)) =>
    if c = natAddName then some (natOffsetStep x (natOffsetOf x) m) else none
  | _ => none

/-- **Whether `natOffsetOf`'s split passes through a `Nat.add` application**: along
`Nat.succ` steps to a `Nat.add _ (lit m)` step. Only such a split reads `Nat.add`. -/
def natOffsetAdd : Expr md → Bool
  | .app (.const c _) x => if c = natSuccName then natOffsetAdd x else false
  | .app (.app (.const c _) _) (.lit (.natVal _)) => if c = natAddName then true else false
  | _ => false

/-- A sort or a `∀`: the subjects no rule rewrites. -/
def isSortOrPi : Expr md → Bool
  | .sort _ | .forallE .. => true
  | _ => false

mutual

/-- **Reduction**: the head steps of `whnfCore` and the `whnf` loop,
chained. -/
inductive Red (env : Env md) : Nat → Expr md → Expr md → Prop where
  /-- Every `pure e` exit: the value clauses of `whnfCoreBody`
  (`Core.lean:970-975`), the stuck fallbacks (`:1003`, `:1033-1035`),
  an uncertified redex (`:1001`), `iotaRec = none` (`:1003`), the
  loop's fixpoint (`whnfStep`'s `pure e₁`, `:1088`). -/
  | refl {d : Nat} {e : Expr md} : Red env d e e
  /-- The recursive `whnfCore` continuations after β/ι/proj
  (`Core.lean:990`, `:997`, `:1002`, `:1033`), the `whnf` loop
  (`whnfLoop`, `:1091-1095`), and the major's preparation chain
  (`prepareMajor`, `:785-807`). -/
  | trans {d : Nat} {e₁ e₂ e₃ : Expr md} :
      Red env d e₁ e₂ → Red env d e₂ e₃ → Red env d e₁ e₃
  /-- Head normalisation inside an application (`whnfCoreBody`'s
  `.app` clause, `Core.lean:976-977`: `whnfCore f` before the redex
  tests). -/
  | appFn {d : Nat} {f f' a : Expr md} :
      Red env d f f' → Red env d (.app f a) (.app f' a)
  /-- Reduction of a projection's scrutinee (`whnfCoreBody`'s `.proj`
  clause, `Core.lean:1004-1006`: `whnf pe`). -/
  | projArg {d : Nat} {sn : Key md} {i : Nat} {e e' : Expr md} :
      Red env d e e' → Red env d (.proj sn i e) (.proj sn i e')
  /-- **Reduction of an application's argument.** Not a move of the checker,
  whose head steps never enter an argument; IxVM's stuck forms keep reduced
  arguments (the stuck `Nat.add x (lit k)` keeps `x` head-normalized). -/
  | appArg {d : Nat} {f a a' : Expr md} :
      Red env d a a' → Red env d (.app f a) (.app f a')
  /-- **β at a fired gate** (`Core.lean:989-990`, `betaGateFires` at
  `.verified`): a λ whose validated annotation datum is `.never`
  reduces with no certificate — the graph-regime licence
  (`WellDenotedV_beta_gate`, `Model/Steps/Gate.lean`). -/
  | betaGate {d : Nat} {ty body a : Expr md} {mb : BinderMeta} :
      mb.pw.isNever = true →
      Red env d (.app (.lam ty body mb) a) (body.instantiate1 a)
  /-- **β, certified** (`Core.lean:996-998`): the argument's io-grade
  type is definitionally equal to the domain. -/
  | beta {d : Nat} {ty body a ta : Expr md} {mb : BinderMeta} :
      Infer env .io d a ta → DefEq env d ta ty →
      Red env d (.app (.lam ty body mb) a) (body.instantiate1 a)
  /-- **δ** (`whnfStep`, `Core.lean:1079-1089`; also every lazy-delta
  continuation of `defeqStep`, `:1537-1577`): one definition unfolded
  at the head.  A theorem never unfolds (`unfoldDefinition`). -/
  | delta {d : Nat} {e e' : Expr md} :
      unfoldDefinition env e = some e' → Red env d e e'
  /-- **A theorem unfolds** (IxVM unfolds theorems in lazy δ and
  at ι majors, the checker does not): a stored theorem constant becomes its
  stored value at the use's levels. The rule carries the theorem's own check,
  at the theorem's level parameters and in the empty context: the value is
  closed and has the theorem's type at this environment, and that type is a
  proposition at every assignment. Read at the assignment the use's levels
  induce, value and constant are then the one proof (proof irrelevance).

  The check is stated at the theorem's own levels because a derivation is not
  closed under level instantiation (a binder's datum is the zero-ness of a level,
  which instantiation can change). It is the check the theorem's declaration
  ran, carried from the environment that declaration was checked in to this one
  by `Transport.weaken` (`Rules/Transport.lean`). The rest of a spine unfolds by
  `appFn`. -/
  | deltaThm {d : Nat} {n : Key md} {us : List Level} {cv : ConstantVal md}
      {value vt s : Expr md} {u : Level} :
      env.find? n = some (.thmInfo cv value) →
      us.length = cv.levelParams.length →
      value.hasFvar = false → value.looseBVarsBounded 0 = true →
      Infer env .full 0 value vt →
      DefEq env 0 vt cv.type →
      Infer env .full 0 cv.type s →
      Red env 0 s (.sort u) → (∀ φ : LevelParam → Nat, Level.eval φ u = 0) →
      Red env d (.const n us) (value.instantiateLevelParams cv.levelParams us)
  /-- **An equation's proof rewrites its left side** (equality reflection): a
  constant application `a` reduces to `b` given a proof
  `p` of `@Eq.{u} T a b` at this environment (its leaves among `a`'s), the
  typings of `a` and `b` at `T`, and `T`'s sort at `u`. Sound because `Eq`
  denotes equality (`eq_law`). IxVM's native results reduce through the role
  equations' evidence, instantiated at the arguments. The constant head keeps a
  sort or a `∀` reducing only to itself. -/
  | eqProof {d : Nat} {a b p T ta tb sT : Expr md} {c : Key md} {ua : List Level}
      {u v : Level} {ci : ConstantInfo md} :
      a.getAppFn = .const c ua →
      env.find? eqName = some ci →
      Infer env .full d p (.app (.app (.app (.const eqName [u]) T) a) b) →
      p.wscopedB d = true → p.looseBVarsBounded 0 = true →
      (∀ l ∈ p.fvarLeaves, l ∈ a.fvarLeaves) →
      Infer env .full d a ta → DefEq env d ta T →
      Infer env .full d b tb → DefEq env d tb T →
      Infer env .full d T sT → Red env d sT (.sort v) →
      (∀ φ : LevelParam → Nat, Level.eval φ v = Level.eval φ u) →
      Red env d a b
  /-- **Closed conversion between reduced forms**: closed terms `a'` and `b'`
  that type at the full grade in the empty context, reduce to `a` and `b`
  (with `a` neither a sort nor a `∀`), and are definitionally equal, let `a`
  reduce to `b` at any depth. -/
  | defEqClosed {d : Nat} {a a' b b' ta tb : Expr md} :
      isSortOrPi a = false →
      a.hasFvar = false → a.looseBVarsBounded 0 = true →
      b.hasFvar = false → b.looseBVarsBounded 0 = true →
      a'.hasFvar = false → a'.looseBVarsBounded 0 = true →
      b'.hasFvar = false → b'.looseBVarsBounded 0 = true →
      Infer env .full 0 a' ta → Red env 0 a' a →
      Infer env .full 0 b' tb → Red env 0 b' b →
      DefEq env 0 a' b' →
      Red env d a b
  /-- A `Nat`-literal major converts to constructor form, one layer
  (`litMajorToCtor`'s `litToCtorIfNat` arm, `Core.lean:739`). -/
  | natLit {d : Nat} {n : Nat} :
      natLitSupported env = true →
      Red env d (.lit (.natVal n)) (natLitToConstructor n)
  /-- **`Nat.zero` as the literal `0`**, `natLit`'s converse at `0`: IxVM's stuck
  `Nat` operations keep an argument they read as a literal in literal form. -/
  | natZeroLit {d : Nat} :
      natLitSupported env = true →
      Red env d (.const natZeroName []) (.lit (.natVal 0))
  /-- A `String` literal expands to its constructor form
  (`litMajorToCtor`, `Core.lean:736-738`; `projLitToCtor`, `:752-754`;
  `defeqStep`'s string arms, `:1610-1617` — one rule for the three
  sites; the sites that re-reduce chain a `Red` after it). -/
  | strLit {d : Nat} {s : String} :
      strLitSupported env = true →
      Red env d (.lit (.strVal s)) (strLitToConstructor s)
  /-- A `String` constructor form (`String.ofList` of a `Char.ofNat` list) folds back
  to its `String` literal (`strLit`'s converse). -/
  | strLitFold {d : Nat} {s : String} :
      strLitSupported env = true →
      Red env d (strLitToConstructor s) (.lit (.strVal s))
  /-- **`Nat.succ` packing** (`reduceNat`, `Core.lean:171-178`): the
  argument reduces to a literal reading. -/
  | natSucc {d : Nat} {a w : Expr md} {n : Nat} :
      natLitSupported env = true →
      Red env d a w → rawNatLit? w = some n →
      Red env d (.app (.const natSuccName []) a) (.lit (.natVal (n + 1)))
  /-- **`Nat.pred` acceleration**: a stored `Nat.pred` on an argument that reduces
  to a literal reading `n` folds to `n - 1`. -/
  | natPred {d : Nat} {a w : Expr md} {n : Nat} :
      natOpStored env natPredName = true →
      Red env d a w → rawNatLit? w = some n →
      Red env d (.app (.const natPredName []) a) (.lit (.natVal (n - 1)))
  /-- **Binary `Nat` acceleration** (`reduceNat`, `Core.lean:181-201`):
  a stored operation on two arguments that reduce to literal readings
  folds to `natOpResult`. -/
  | natOp {d : Nat} {c : Key md} {a wa b wb r : Expr md} {n₁ n₂ : Nat} :
      c ∈ natBinOpNames → natOpStored env c = true →
      Red env d a wa → rawNatLit? wa = some n₁ →
      Red env d b wb → rawNatLit? wb = some n₂ →
      natOpResult c n₁ n₂ = some r →
      Red env d (.app (.app (.const c []) a) b) r
  /-- **An offset's successor step**: `Nat.add b (lit (k + 1))` is the successor
  of `b + k` (`natAddLit`). IxVM rewrites a recursor's major this way, before and
  after head-normalizing it, so that ι meets `Nat.succ`. The head's level list
  is not read. -/
  | natAddSucc {d : Nat} {us : List Level} {b : Expr md} {k : Nat} :
      natLitSupported env = true → natAddTyOk (env.find? natAddName) = true →
      Red env d (.app (.app (.const natAddName us) b) (.lit (.natVal (k + 1))))
        (.app (.const natSuccName []) (natAddLit b k))
  /-- **Adding zero**: `Nat.add b a`, with `a` reducing to a zero reading, is
  `b`. IxVM's stuck `Nat.add` form at a zero offset. The head's level list is
  not read. -/
  | natAddZero {d : Nat} {us : List Level} {b a w : Expr md} :
      natLitSupported env = true → natAddTyOk (env.find? natAddName) = true →
      Red env d a w → rawNatLit? w = some 0 →
      Red env d (.app (.app (.const natAddName us) b) a) b
  /-- **The structural projection** `proj_i (ctor p⃗ x⃗) ↦ x_i`
  (`whnfCoreBody`'s `.proj` clause, `Core.lean:1013-1030`), driven by
  the projection table, fired under the entry's guard, and certified
  by the constructor spine's licensed telescope certificate
  (`projCertAt` at `.verified` = `projCert`, `:940-965`). -/
  | proj {d : Nat} {sn : Key md} {i : Nat} {e : Expr md} {entry : ProjEntry md}
      {us : List Level} {cvC : ConstantVal md} {nP nF : Nat} :
      env.findProj? sn i = some entry →
      e.getAppFn = .const entry.ctor us →
      i < entry.numFields →
      e.getAppArgs.length = entry.numParams + entry.numFields →
      us.length = entry.levelParams.length →
      FireSem entry us →
      env.find? entry.ctor = some (.ctorInfo cvC nP nF) →
      Certs env d true (cvC.type.instantiateLevelParams cvC.levelParams us)
        e.getAppArgs →
      Red env d (.proj sn i e) (e.getAppArgs.getD (entry.numParams + i) (.bvar 0))
  /-- **ι** (`iotaRec`, `Core.lean:809-938`): a stored recursor
  applied to exactly its telescope, whose prepared major (the `Red`
  premise: `prepareMajor`'s whnf / literal / rescue chain) is a
  constructor application with a firing rule.  The level comparands,
  the parameter comparison, the two licensed telescope certificates
  and the index comparison are the checker's, in its order. -/
  | iota {d : Nat} {e : Expr md} {c : Key md} {us : List Level} {cv : ConstantVal md}
      {mI rP : Nat} {rules : List (RecRule md)} {major : Expr md} {cj : Key md}
      {usj : List Level} {cvj : ConstantVal md} {cnP cnF : Nat} {rl : RecRule md}
      {residual : Expr md} :
      e.getAppFn = .const c us →
      env.find? c = some (.recInfo cv mI rP rules) →
      e.getAppArgs.length = mI + 1 →
      us.length = cv.levelParams.length →
      Red env d (e.getAppArgs.getD mI (.bvar 0)) major →
      major.getAppFn = .const cj usj →
      env.find? cj = some (.ctorInfo cvj cnP cnF) →
      rules.find? (fun r' => r'.ctor == cj) = some rl →
      major.getAppArgs.length = rl.ctorParams + rl.nfields →
      rl.fire ≠ .inert →
      (∀ φ, Level.EvalEqList φ usj
        (recFireComparands rl cv.levelParams us cvj.levelParams
          e.getAppArgs rP).1) →
      (rl.compareParams = true →
        DefEqList env d (major.getAppArgs.take rl.ctorParams)
          (recFireComparands rl cv.levelParams us cvj.levelParams
            e.getAppArgs rP).2) →
      Certs env d true (cv.type.instantiateLevelParams cv.levelParams us)
        (e.getAppArgs.take mI ++ [major]) →
      Certs env d true (cvj.type.instantiateLevelParams cvj.levelParams usj)
        major.getAppArgs →
      (mI ≠ rP →
        piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj)
          major.getAppArgs = some residual) →
      (mI ≠ rP →
        DefEqList env d (residual.getAppArgs.drop rl.ctorParams)
          ((e.getAppArgs.take mI).drop rP)) →
      Red env d e
        (Expr.mkAppN (rl.rhs.instantiateLevelParams cv.levelParams us)
          (e.getAppArgs.take rP ++ major.getAppArgs.drop rl.ctorParams))
  /-- **The K rescue** (`majorToCtor`'s K branch, `Core.lean:570-620`;
  official `to_cnstr_when_K`): at a K-flagged single-rule recursor the
  parameters-only constructor application is fabricated from the
  major's io-inferred, head-normalised type, scope-guarded, certified
  against the constructor's telescope, type-checked against the major's
  type, and equated to the major by proof irrelevance (the last `DefEq`
  premise: the bridge builds it from `proofIrrel`'s two arms). -/
  | rescueK {d : Nat} {major tm tmaj fab tf : Expr md} {recName : Key md}
      {cv : ConstantVal md} {mI rP : Nat} {rl : RecRule md} {cvj : ConstantVal md}
      {cnP cnF : Nat} {T : Key md} {tus ust : List Level} {cvT : ConstantVal md}
      {caps : IndCaps md} :
      env.find? recName = some (.recInfo cv mI rP [rl]) →
      rl.k = true →
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
      (cvj.type.piResult).getAppFn = .const T tus →
      env.find? T = some (.indInfo cvT caps) →
      Infer env .io d major tm → Red env d tm tmaj →
      tmaj.getAppFn = .const T ust →
      cvj.levelParams.length = ust.length →
      cnP ≤ tmaj.getAppArgs.length →
      fab = Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP) →
      fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
      fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
      Certs env d false (cvj.type.instantiateLevelParams cvj.levelParams ust)
        (tmaj.getAppArgs.take cnP) →
      Infer env .io d fab tf → DefEq env d tmaj tf →
      DefEq env d fab major →
      Red env d major fab
  /-- **The structure-η rescue** (`majorToCtor`'s η branch,
  `Core.lean:621-672`; official `to_cnstr_when_structure`): at an
  η-flagged single-rule recursor whose major's type is a never-`Prop`
  instance of the structure, the constructor of the major's
  projections is fabricated, scope-guarded, certified against the
  constructor's telescope, and equated to the major by the structure-η
  certificate (or, at a field-less structure, by proof irrelevance —
  either way the last `DefEq` premise).  At a projection-function
  family the per-field telescope certificates are a premise of their
  own, as in `DefEq.structEta`: the rescue's η certificate runs
  `structEtaProjCerts` there (`structEtaCertWith`, `Core.lean:412-417`),
  and the fabrication READS only through those slots' storage. -/
  | rescueEta {d : Nat} {major tm tmaj fab : Expr md} {recName : Key md}
      {cv : ConstantVal md} {mI rP : Nat} {rl : RecRule md} {cvj : ConstantVal md}
      {cnP cnF : Nat} {T : Key md} {tus ust : List Level} {cvT : ConstantVal md}
      {caps : IndCaps md} :
      env.find? recName = some (.recInfo cv mI rP [rl]) →
      rl.eta = true →
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
      (cvj.type.piResult).getAppFn = .const T tus →
      env.find? T = some (.indInfo cvT caps) →
      Infer env .io d major tm → Red env d tm tmaj →
      tmaj.getAppFn = .const T ust →
      tmaj.getAppArgs.length = caps.etaParams →
      ust.length = cvT.levelParams.length →
      capsNeverZero cvT.levelParams ust caps = true →
      fab = Expr.mkAppN (.const rl.ctor ust)
        (etaFabArgsE env T ust tmaj.getAppArgs major caps.etaFields) →
      fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
      fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
      Certs env d false (cvj.type.instantiateLevelParams cvj.levelParams ust)
        (etaFabArgsE env T ust tmaj.getAppArgs major caps.etaFields) →
      (towerSlotsAll env T caps.etaFields = false →
        EtaProjCerts env d T ust tmaj.getAppArgs major cvT.levelParams
          (List.range caps.etaFields)) →
      DefEq env d fab major →
      Red env d major fab
  /-- **The `And` rescue** (`majorToCtor`'s `And` branch,
  `Core.lean:673-732`; `And` only, by ruling): `And.intro a b
  (.proj And 0 h) (.proj And 1 h)` is fabricated for a stuck proof
  `h`, certified the K branch's way. -/
  | rescueAnd {d : Nat} {major tm tmaj fab tf : Expr md} {recName : Key md}
      {cv : ConstantVal md} {mI rP : Nat} {rl : RecRule md} {cvj : ConstantVal md}
      {cnP cnF : Nat} {tus ust : List Level} {cvT : ConstantVal md}
      {caps : IndCaps md} :
      env.find? recName = some (.recInfo cv mI rP [rl]) →
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
      (cvj.type.piResult).getAppFn = .const andName tus →
      env.find? andName = some (.indInfo cvT caps) →
      Infer env .io d major tm → Red env d tm tmaj →
      tmaj.getAppFn = .const andName ust →
      tmaj.getAppArgs.length = cnP →
      cvj.levelParams.length = ust.length →
      AndRescueSlotsSem env rl.ctor cnP ust →
      fab = Expr.mkAppN (.const rl.ctor ust)
        (tmaj.getAppArgs ++ [.proj andName 0 major, .proj andName 1 major]) →
      fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
      fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
      Certs env d false (cvj.type.instantiateLevelParams cvj.levelParams ust)
        (tmaj.getAppArgs ++ [.proj andName 0 major, .proj andName 1 major]) →
      Infer env .io d fab tf → DefEq env d tmaj tf →
      DefEq env d fab major →
      Red env d major fab

/-- **Definitional equality**: the verdict `true` of `isDefEq`, extended in Ix
with three closed IxVM rules (`eqProof`, `instClosed`, `transClosed`).

**There is no unrestricted `trans` rule, deliberately, and none can be added**
(task #309, the experiment recorded in DESIGN.md).  The relation is
not an equivalence on terms: it is the checker's verdict, and the
checker only ever compares terms that are well-formed *together* — a
fact the rules never state, because well-formedness (scoping, the
readability of annotations, the grading of the reading) is semantic
and may not enter this inductive.  Every rule respects one syntactic
discipline instead: **the subject of each `DefEq` premise is either a
subterm of the conclusion or is produced by an existence-form `Red` /
`Infer` premise** (a reduct, an inferred type), so the soundness proof
(`IxCK/Kernel/Model/Rules/Sound.lean`) always has the premise's terms in
hand.  `trans` is the unique rule that would break it: its middle
term comes from nowhere, and with it two rules that are each sound
alone meet — `fvar` compares free variables by index only (their
annotations are not compared, as the checker does not), while
`proofFast` *reads* an annotation to decide "definitely a proof" —
and derive `DefEq env d (.fvar i ty) (.fvar i' ty')` for every
`i`, `i'`, which no model satisfies.  The recursive-structure rules
(`redL`, `natSucc`, `eta`, `structUnit`) are therefore not a
proof-engineering convenience but what keeps the relation sound; the
one chaining that is sound, "reduce, then continue", is `redL`, and
its right-hand and δ variants are derived in `Derived.lean`. -/
inductive DefEq (env : Env md) : Nat → Expr md → Expr md → Prop where
  /-- The syntactic fast paths (`defeqStep`, `Core.lean:1463`, `:1472`),
  the literal leaf (`:1582`), a same-index `fvar` pair is `fvar`
  below. -/
  | refl {d : Nat} {a : Expr md} : DefEq env d a a
  /-- Symmetry.  Not a checker move: the constructor from which every
  right-hand-side variant of a one-sided rule is derived. -/
  | symm {d : Nat} {a b : Expr md} : DefEq env d a b → DefEq env d b a
  /-- **Reduce the left side, then continue** — the recursive-structure
  rule (ruling 1).  Covers `whnfCore` of both sides (`Core.lean:1466-1467`,
  with `symm`), literal acceleration (`:1517-1529`), every lazy-delta
  continuation (`:1537-1577`), and the string-literal expansion. -/
  | redL {d : Nat} {a a' b : Expr md} :
      Red env d a a' → DefEq env d a' b → DefEq env d a b
  /-- Two sorts (`Core.lean:1581`) at levels equal under every assignment
  (the checker's `Level.isEquiv u v = some true`, read by
  `Level.isEquiv_sound`). -/
  | sort {d : Nat} {u v : Level} :
      (∀ φ, Level.eval φ u = Level.eval φ v) → DefEq env d (.sort u) (.sort v)
  /-- Two free variables of the same index (`Core.lean:1618-1620`).  The
  annotations are NOT compared, as the checker does not compare them:
  at a well-formed call `CtxOk` pins every opened variable's
  annotation, so the reading ignores them.  This is one half of why
  the relation has no `trans` (see the inductive's docstring). -/
  | fvar {d i : Nat} {ty₁ ty₂ : Expr md} :
      DefEq env d (.fvar i ty₁) (.fvar i ty₂)
  /-- Two constants of the same name at levels pointwise equal under every
  assignment (`Core.lean:1621-1626`; the checker's
  `Level.isEquivList us us' = some true`, read by `Level.isEquivList_sound`). -/
  | const {d : Nat} {n : Key md} {us us' : List Level} :
      (∀ φ, Level.EvalEqList φ us us') →
      DefEq env d (.const n us) (.const n us')
  /-- The packed zero against `Nat.zero` (`Core.lean:1586-1591`; no
  support guard is read there). -/
  | natZero {d : Nat} : DefEq env d (.lit (.natVal 0)) (.const natZeroName [])
  /-- A packed successor against `Nat.succ x`: unpack one layer and
  continue (`Core.lean:1592-1597`). -/
  | natSucc {d : Nat} {k : Nat} {x : Expr md} :
      DefEq env d (.lit (.natVal k)) x →
      DefEq env d (.lit (.natVal (k + 1))) (.app (.const natSuccName []) x)
  /-- **Equal offsets** (`natOffsetOf`): both sides split as `base + k` at the
  same `k`, and the bases are definitionally equal. IxVM's offset test in
  conversion. A base is a subterm of its side, or the closed literal `0`. The
  stored `Nat.add` is read only when a split passes through it (`natOffsetAdd`). -/
  | natOffset {d : Nat} {a b ba bb : Expr md} {k : Nat} :
      natLitSupported env = true →
      (natOffsetAdd a = true ∨ natOffsetAdd b = true →
        natAddTyOk (env.find? natAddName) = true) →
      natOffsetOf a = some (ba, k) → natOffsetOf b = some (bb, k) →
      DefEq env d ba bb → DefEq env d a b
  /-- ∀-congruence (`Core.lean:1627-1643`): domains, then bodies opened
  with the RIGHT domain, then the annotation agreement. -/
  | forallE {d : Nat} {ty₁ body₁ ty₂ body₂ : Expr md} {m₁ m₂ : BinderMeta} :
      DefEq env d ty₁ ty₂ →
      DefEq env (d + 1) (body₁.instantiate1 (.fvar d ty₂))
        (body₂.instantiate1 (.fvar d ty₂)) →
      m₁.pw = m₂.pw →
      DefEq env d (.forallE ty₁ body₁ m₁) (.forallE ty₂ body₂ m₂)
  /-- λ-congruence (`Core.lean:1644-1651`), as for ∀. -/
  | lam {d : Nat} {ty₁ body₁ ty₂ body₂ : Expr md} {m₁ m₂ : BinderMeta} :
      DefEq env d ty₁ ty₂ →
      DefEq env (d + 1) (body₁.instantiate1 (.fvar d ty₂))
        (body₂.instantiate1 (.fvar d ty₂)) →
      m₁.pw = m₂.pw →
      DefEq env d (.lam ty₁ body₁ m₁) (.lam ty₂ body₂ m₂)
  /-- Per-node application congruence.  The checker's spine-wise
  congruence (`Core.lean:1652-1678`) and the same-head short-circuit
  (`defeqSpine`, `:1426-1458`) are derived from it
  (`DefEq.spine`, `DefEq.constSpine`). -/
  | app {d : Nat} {f₁ a₁ f₂ a₂ : Expr md} :
      DefEq env d f₁ f₂ → DefEq env d a₁ a₂ →
      DefEq env d (.app f₁ a₁) (.app f₂ a₂)
  /-- Projection congruence at the same table slot (`Core.lean:1679-1689`). -/
  | proj {d : Nat} {s : Key md} {i : Nat} {e₁ e₂ : Expr md} :
      DefEq env d e₁ e₂ → DefEq env d (.proj s i e₁) (.proj s i e₂)
  /-- **η** (`etaCert`, `Core.lean:508-534`, at the one-sided λ arm
  `:1690-1692`): `b`'s io-inferred type head-normalises to a ∀ whose
  domain is definitionally equal to the λ's, the body is pointwise
  `b` applied and the annotations agree. -/
  | eta {d : Nat} {ty₁ body₁ b tb ty₂ B : Expr md} {m₁ m₂ : BinderMeta} :
      Infer env .io d b tb → Red env d tb (.forallE ty₂ B m₂) →
      DefEq env d ty₂ ty₁ →
      DefEq env (d + 1) (body₁.instantiate1 (.fvar d ty₁))
        (.app b (.fvar d ty₁)) →
      m₁.pw = m₂.pw →
      DefEq env d (.lam ty₁ body₁ m₁) b
  /-- **The `isProofFast` yes-arm** (`propIrrel`, `Core.lean:331-332`):
  both heads' validated data say "a proposition at every valuation" —
  the squash-regime licence (`prf_of_isProofFast`). -/
  | proofFast {d : Nat} {a b : Expr md} :
      isProofFast env.find? a = true → isProofFast env.find? b = true →
      DefEq env d a b
  /-- **Proof irrelevance** (`propIrrel`'s slow arm, `Core.lean:338-356`,
  and `proofIrrel`'s `Prop` arm, `:295-325`): both sides' io-inferred
  types have sort `Prop`.  The two types are never compared — the
  model licenses that (every proof is the point). -/
  | proofIrrel {d : Nat} {a ta tta b tb ttb : Expr md} {u v : Level} :
      Infer env .io d a ta → Infer env .io d ta tta →
      Red env d tta (.sort u) → (∀ φ, Level.eval φ u = 0) →
      Infer env .io d b tb → Infer env .io d tb ttb →
      Red env d ttb (.sort v) → (∀ φ, Level.eval φ v = 0) →
      DefEq env d a b
  /-- **Unit-likeness** (`proofIrrel`'s first arm, `Core.lean:287-294`):
  both sides' io-inferred types head-normalise to the basis unit type. -/
  | unitLike {d : Nat} {a ta wta b tb wtb : Expr md} :
      Infer env .io d a ta → Red env d ta wta → isUnitLikeTy env wta = true →
      Infer env .io d b tb → Red env d tb wtb → isUnitLikeTy env wtb = true →
      DefEq env d a b
  /-- **Structure η** (`structEtaCert` → `structEtaCertWith`,
  `Core.lean:379-458`, `:460-476`; the same certificate serves the
  η rescue at the type it already computed): `a` is a fully applied
  constructor of an η-capable stored structure, `b`'s io-inferred type
  head-normalises to that structure at agreeing levels, the type
  application is certified against the former's telescope, the
  per-field telescopes of a projection-function family are certified,
  the parameters agree pairwise, and every field is the corresponding
  projection of `b`. -/
  | structEta {d : Nat} {a b tb wtb : Expr md} {c : Key md} {us : List Level}
      {cvc : ConstantVal md} {cnP cnF : Nat} {T : Key md} {us' : List Level}
      {cvT : ConstantVal md} {caps : IndCaps md} :
      Infer env .io d b tb → Red env d tb wtb →
      a.getAppFn = .const c us →
      env.find? c = some (.ctorInfo cvc cnP cnF) →
      a.getAppArgs.length = cnP + cnF →
      wtb.getAppFn = .const T us' →
      env.find? T = some (.indInfo cvT caps) →
      caps.eta = true → caps.etaCtor = some c →
      reservedBasisNames.contains T = false →
      reservedBasisNames.contains c = false →
      wtb.getAppArgs.length = caps.etaParams →
      us'.length = cvT.levelParams.length →
      cvc.levelParams = cvT.levelParams →
      (towerSlotsAll env T caps.etaFields ||
        recSlotsAll env T caps.etaFields) = true →
      (∀ φ, Level.EvalEqList φ us us') →
      Certs env d false (cvT.type.instantiateLevelParams cvT.levelParams us')
        wtb.getAppArgs →
      (towerSlotsAll env T caps.etaFields = false →
        EtaProjCerts env d T us' wtb.getAppArgs b cvT.levelParams
          (List.range caps.etaFields)) →
      DefEqList env d (a.getAppArgs.take caps.etaParams) wtb.getAppArgs →
      DefEqList env d (a.getAppArgs.drop caps.etaParams)
        (etaProjs env T us' wtb.getAppArgs b caps.etaFields) →
      DefEq env d a b
  /-- **Unit-like structure** (`structUnitCert`, `Core.lean:478-506`):
  both sides inhabit the same stored unit-like family — `a`'s
  io-inferred type head-normalises to it, `b`'s type is definitionally
  equal, and the type application is certified against the family's
  telescope. -/
  | structUnit {d : Nat} {a ta wta b tb wtb : Expr md} {T : Key md}
      {us' : List Level} {cvT : ConstantVal md} {caps : IndCaps md} :
      Infer env .io d a ta → Red env d ta wta →
      wta.getAppFn = .const T us' →
      env.find? T = some (.indInfo cvT caps) →
      caps.unitlike = true →
      reservedBasisNames.contains T = false →
      wta.getAppArgs.length = caps.unitParams →
      us'.length = cvT.levelParams.length →
      Infer env .io d b tb → Red env d tb wtb →
      DefEq env d wta wtb →
      Certs env d false (cvT.type.instantiateLevelParams cvT.levelParams us')
        wta.getAppArgs →
      DefEq env d a b
  /-- **Proof irrelevance at a compared type** (IxVM's proof-irrelevance test):
  `a`'s io-inferred type has a sort that is `Prop` at every assignment, and `b`'s
  io-inferred type is definitionally equal to `a`'s. Unlike `proofIrrel`, one
  sort is inferred and the two types are compared. -/
  | proofIrrelTy {d : Nat} {a ta tta b tb : Expr md} {u : Level} :
      Infer env .io d a ta → Infer env .io d ta tta →
      Red env d tta (.sort u) → (∀ φ, Level.eval φ u = 0) →
      Infer env .io d b tb → DefEq env d ta tb →
      DefEq env d a b
  /-- **Unit-likeness at a compared type** (IxVM's unit-like test): `a`'s
  io-inferred type head-normalises to a unit-like family at its parameter count,
  with the family's telescope certified against the parameters (licensed: a
  `.never` slot skips), and `b`'s io-inferred type is definitionally equal to `a`'s.
  The family is a stored one, or the basis `PUnit` (`isUnitLikeTy`). Unlike
  `structUnit`, the types are compared before normalisation. -/
  | unitLikeTy {d : Nat} {a ta wta b tb : Expr md} {T : Key md} {us : List Level}
      {cvT : ConstantVal md} {caps : IndCaps md} :
      Infer env .io d a ta → Red env d ta wta →
      wta.getAppFn = .const T us →
      env.find? T = some (.indInfo cvT caps) →
      caps.unitlike = true →
      wta.getAppArgs.length = caps.unitParams →
      Certs env d true (cvT.type.instantiateLevelParams cvT.levelParams us)
        wta.getAppArgs →
      (reservedBasisNames.contains T = false ∨ isUnitLikeTy env wta = true) →
      Infer env .io d b tb → DefEq env d ta tb →
      DefEq env d a b
  /-- **Structure η at a compared type** (IxVM's structure-η test), at a structure
  whose fields are projection-table entries: `a` is a fully applied constructor of an
  η-capable stored structure with at least one field; `a`'s io-inferred type reduces to
  the structure at `a`'s levels and parameters, which the structure's telescope
  certifies (licensed: a `.never` slot skips); `b`'s io-inferred type is definitionally
  equal to `a`'s; and each `.proj` of `b` is definitionally equal to the corresponding
  field of `a`. Unlike `structEta`, the two types are compared and the parameters are
  `a`'s own. -/
  | structEtaTy {d : Nat} {a b ta tb : Expr md} {c : Key md} {us : List Level}
      {cvc : ConstantVal md} {cnP cnF : Nat} {T : Key md} {cvT : ConstantVal md}
      {caps : IndCaps md} :
      a.getAppFn = .const c us →
      env.find? c = some (.ctorInfo cvc cnP cnF) →
      a.getAppArgs.length = cnP + cnF →
      env.find? T = some (.indInfo cvT caps) →
      caps.eta = true → caps.etaCtor = some c →
      0 < cnF → towerSlotsAll env T cnF = true →
      Infer env .io d a ta →
      Red env d ta (Expr.mkAppN (.const T us) (a.getAppArgs.take cnP)) →
      Certs env d true (cvT.type.instantiateLevelParams cvT.levelParams us)
        (a.getAppArgs.take cnP) →
      Infer env .io d b tb → DefEq env d tb ta →
      DefEqList env d ((List.range cnF).map fun i => .proj T i b) (a.getAppArgs.drop cnP) →
      DefEq env d b a
  /-- **Closed equality reflection**: closed terms `a` and `b` are definitionally
  equal at any depth given a closed proof `p` of `@Eq.{u} T a b` in the empty
  context, typings of `a` and `b` at `T`, and `T`'s sort at `u`. -/
  | eqProof {d : Nat} {a b p T ta tb sT : Expr md} {u v : Level} {ci : ConstantInfo md} :
      env.find? eqName = some ci →
      a.hasFvar = false → a.looseBVarsBounded 0 = true →
      b.hasFvar = false → b.looseBVarsBounded 0 = true →
      p.hasFvar = false → p.looseBVarsBounded 0 = true →
      Infer env .full 0 p (.app (.app (.app (.const eqName [u]) T) a) b) →
      Infer env .full 0 a ta → DefEq env 0 ta T →
      Infer env .full 0 b tb → DefEq env 0 tb T →
      Infer env .full 0 T sT → Red env 0 sT (.sort v) →
      (∀ φ : LevelParam → Nat, Level.eval φ v = Level.eval φ u) →
      DefEq env d a b
  /-- **Closed level instantiation of a conversion**: closed terms `a` and `b`
  whose level parameters lie in `ks` and that are definitionally equal at depth
  `0` stay definitionally equal at any depth when `ks` are instantiated to `us`. -/
  | instClosed {d : Nat} {ks : List LevelParam} {us : List Level} {a b : Expr md} :
      us.length = ks.length →
      a.allLevelParamsDefined ks = true → b.allLevelParamsDefined ks = true →
      a.hasFvar = false → a.looseBVarsBounded 0 = true →
      b.hasFvar = false → b.looseBVarsBounded 0 = true →
      DefEq env 0 a b →
      DefEq env d (a.instantiateLevelParams ks us) (b.instantiateLevelParams ks us)
  /-- **Closed well-typed transitivity**: when the middle term `b` is closed and
  obtained by `PiRed` from a closed well-typed term `b'` in the empty context,
  `b` reads and is graded in every model, so `DefEq env d a b` and `DefEq env d b c`
  compose to `DefEq env d a c`. -/
  | transClosed {d : Nat} {a b b' c tb : Expr md} :
      b.hasFvar = false → b.looseBVarsBounded 0 = true →
      b'.hasFvar = false → b'.looseBVarsBounded 0 = true →
      Infer env .full 0 b' tb → PiRed env 0 b' b →
      DefEq env d a b → DefEq env d b c →
      DefEq env d a c

/-- **Reduction lifted under `∀` binders**: preserves reading, grading, and denotation
in every model without altering `Red.rigid`. -/
inductive PiRed (env : Env md) : Nat → Expr md → Expr md → Prop where
  | ofRed {d : Nat} {e e' : Expr md} : Red env d e e' → PiRed env d e e'
  | app {d : Nat} {f f' a a' : Expr md} :
      PiRed env d f f' → PiRed env d a a' → PiRed env d (.app f a) (.app f' a')
  | forallE {d : Nat} {A A' B B' : Expr md} {mb : BinderMeta} :
      B'.wscopedB d = true →
      PiRed env d A A' →
      PiRed env (d + 1) (B.instantiate1 (.fvar d A)) (B'.instantiate1 (.fvar d A)) →
      PiRed env d (.forallE A B mb) (.forallE A' B' mb)
  | lam {d : Nat} {A A' B B' : Expr md} {mb : BinderMeta} :
      B'.wscopedB d = true →
      PiRed env d A A' →
      PiRed env (d + 1) (B.instantiate1 (.fvar d A)) (B'.instantiate1 (.fvar d A)) →
      PiRed env d (.lam A B mb) (.lam A' B' mb)

/-- **Type inference** at a grade. -/
inductive Infer (env : Env md) : Grade → Nat → Expr md → Expr md → Prop where
  /-- `Core.lean:1114` / `:1294`. -/
  | sort {g : Grade} {d : Nat} {u : Level} :
      Infer env g d (.sort u) (.sort (.succ u))
  /-- `Core.lean:1115-1123` / `:1295-1297`: an opened variable's stored
  type, at the leaf scope check. -/
  | fvar {g : Grade} {d idx : Nat} {ty : Expr md} :
      idx < d → Infer env g d (.fvar idx ty) ty
  /-- `Core.lean:1125-1136` / `:1298-1309`: a stored constant that is
  not a projection table, at the right level arity. -/
  | const {g : Grade} {d : Nat} {n : Key md} {us : List Level}
      {ci : ConstantInfo md} :
      env.find? n = some ci → ci.isTowerEntry = false →
      us.length = ci.toConstantVal.levelParams.length →
      Infer env g d (.const n us)
        (ci.toConstantVal.type.instantiateLevelParams
          ci.toConstantVal.levelParams us)
  /-- `Core.lean:1137-1139` / `:1310-1312`. -/
  | natLit {g : Grade} {d n : Nat} :
      natLitSupported env = true →
      Infer env g d (.lit (.natVal n)) (.const natName [])
  /-- `Core.lean:1140-1146` / `:1313-1316`. -/
  | strLit {g : Grade} {d : Nat} {s : String} :
      strLitSupported env = true →
      Infer env g d (.lit (.strVal s)) (.const stringName [])
  /-- **∀-formation** (`Core.lean:1147-1163` / `:1317-1326`): the domain's
  type reduces to a sort, the opened body's type reduces to a sort, and
  the node's datum is the codomain sort's zero-ness (validated at
  `.verified`). -/
  | forallE {g : Grade} {d : Nat} {ty body s bs : Expr md} {u v : Level}
      {mb : BinderMeta} :
      Infer env g d ty s → Red env d s (.sort u) →
      Infer env g (d + 1) (body.instantiate1 (.fvar d ty)) bs →
      Red env (d + 1) bs (.sort v) →
      Level.zeronessOf v = mb.pw →
      Infer env g d (.forallE ty body mb) (.sort (.imax u v))
  /-- **λ** (`Core.lean:1164-1214` / `:1327-1348`).  At the full grade the
  domain's type reduces to a sort (`g = .full →`: official's
  `infer_lambda` skips it at `infer_only`, and so does the io body);
  the opened body is inferred at the grade; the codomain datum is
  validated once per λ-chain — at an inner λ by datum equality with
  the neighbour, at the innermost binder by the io-grade sort
  computation on the body type (`body.lamPw = none →`).  The `s u btt
  v` witnesses are junk where their premise is vacuous. -/
  | lam {g : Grade} {d : Nat} {ty body s bt btt : Expr md} {u v : Level}
      {mb : BinderMeta} :
      (g = .full → Infer env .full d ty s) →
      (g = .full → Red env d s (.sort u)) →
      Infer env g (d + 1) (body.instantiate1 (.fvar d ty)) bt →
      (∀ pwI, body.lamPw = some pwI → mb.pw = pwI) →
      (body.lamPw = none → Infer env .io (d + 1) bt btt) →
      (body.lamPw = none → Red env (d + 1) btt (.sort v)) →
      (body.lamPw = none → Level.zeronessOf v = mb.pw) →
      Infer env g d (.lam ty body mb) (.forallE ty (bt.abstract1 d) mb)
  /-- **λ with syntactic body-type sort datum**: when the innermost λ's inferred
  body type `bt` directly exposes its sort's zero-ness datum via `typeSortPW`,
  validating `mb.pw` against it replaces the `inferIO bt + whnf` sort walk. -/
  | lamPW {g : Grade} {d : Nat} {ty body s bt : Expr md} {u : Level}
      {mb : BinderMeta} :
      (g = .full → Infer env .full d ty s) →
      (g = .full → Red env d s (.sort u)) →
      Infer env g (d + 1) (body.instantiate1 (.fvar d ty)) bt →
      body.lamPw = none →
      typeSortPW env.find? bt = some mb.pw →
      Infer env g d (.lam ty body mb) (.forallE ty (bt.abstract1 d) mb)
  /-- **Application, certified** (`Core.lean:1215-1227`; the io body at
  a possibly-zero datum, `:1367-1370`): the head's type reduces to a
  ∀, and the argument's type at the grade is definitionally equal to
  the domain. -/
  | app {g : Grade} {d : Nat} {f a tf ty body ta : Expr md} {mt : BinderMeta} :
      Infer env g d f tf → Red env d tf (.forallE ty body mt) →
      Infer env g d a ta → DefEq env d ta ty →
      Infer env g d (.app f a) (body.instantiate1 a)
  /-- **THE io SITE** (`Core.lean:1349-1372`): at the io grade, a ∀ whose
  validated datum is `.never` needs no argument certificate — the
  graph-regime licence (`io_domain_transfer`, `Model/IOLicense.lean`). -/
  | appSkip {d : Nat} {f a tf ty body : Expr md} {mt : BinderMeta} :
      Infer env .io d f tf → Red env d tf (.forallE ty body mt) →
      mt.pw.isNever = true →
      Infer env .io d (.app f a) (body.instantiate1 a)
  /-- **Projection** (`Core.lean:1228-1289` / `:1373-1409`): the
  scrutinee's type reduces to an application of the node's own
  structure with a table entry at the right arities, the `Prop`
  restriction holds, and the type is the entry's body at the spine
  and the subject. -/
  | proj {g : Grade} {d : Nat} {sn : Key md} {i : Nat} {pe tpe te : Expr md}
      {us : List Level} {entry : ProjEntry md} :
      Infer env g d pe tpe → Red env d tpe te →
      te.getAppFn = .const sn us →
      env.findProj? sn i = some entry →
      te.getAppArgs.length = entry.numParams →
      us.length = entry.levelParams.length →
      FireSem entry us →
      Infer env g d (.proj sn i pe) (entry.typeAt us te.getAppArgs pe)

/-- **The telescope certificate** (`iotaCerts`, `Core.lean:230-244`):
each argument's io-grade type is definitionally equal to its binder
domain, the domains instantiated along the spine; at a licensed walk a
`.never` slot is skipped (the ι-slot licence, `Model/Steps/IotaGate.lean`). -/
inductive Certs (env : Env md) : Nat → Bool → Expr md → List (Expr md) → Prop where
  | nil {d : Nat} {lic : Bool} {T : Expr md} : Certs env d lic T []
  | skip {d : Nat} {lic : Bool} {ty body arg : Expr md} {mb : BinderMeta}
      {rest : List (Expr md)} :
      lic = true → mb.pw.isNever = true →
      Certs env d lic (body.instantiate1 arg) rest →
      Certs env d lic (.forallE ty body mb) (arg :: rest)
  | cert {d : Nat} {lic : Bool} {ty body arg ta : Expr md} {mb : BinderMeta}
      {rest : List (Expr md)} :
      Infer env .io d arg ta → DefEq env d ta ty →
      Certs env d lic (body.instantiate1 arg) rest →
      Certs env d lic (.forallE ty body mb) (arg :: rest)

/-- **Pairwise definitional equality** (`defEqList`, `Core.lean:246-252`). -/
inductive DefEqList (env : Env md) : Nat → List (Expr md) → List (Expr md) → Prop where
  | nil {d : Nat} : DefEqList env d [] []
  | cons {d : Nat} {a b : Expr md} {as bs : List (Expr md)} :
      DefEq env d a b → DefEqList env d as bs →
      DefEqList env d (a :: as) (b :: bs)

/-- **The per-field telescope certificates of a structure-η
certification at a projection-function family**
(`structEtaProjCerts`, `Core.lean:358-377`). -/
inductive EtaProjCerts (env : Env md) :
    Nat → Key md → List Level → List (Expr md) → Expr md → List LevelParam → List Nat → Prop
    where
  | nil {d : Nat} {T : Key md} {us' : List Level} {targs : List (Expr md)} {b : Expr md}
      {lpsT : List LevelParam} :
      EtaProjCerts env d T us' targs b lpsT []
  | cons {d : Nat} {T : Key md} {us' : List Level} {targs : List (Expr md)} {b : Expr md}
      {lpsT : List LevelParam} {i : Nat} {rest : List Nat} {cvp : ConstantVal md}
      {mI rP : Nat} {rules : List (RecRule md)} :
      env.find? (projFnName T i) = some (.recInfo cvp mI rP rules) →
      cvp.levelParams = lpsT →
      (cvp.type.stripPis (targs.length + 1)).isSome = true →
      Certs env d false (cvp.type.instantiateLevelParams cvp.levelParams us')
        (targs ++ [b]) →
      EtaProjCerts env d T us' targs b lpsT rest →
      EtaProjCerts env d T us' targs b lpsT (i :: rest)

end

end Ix.Kernel.Rules
