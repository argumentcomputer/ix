module

public import IxCK.Kernel.Expr

@[expose] public section

/-!
# Declarations and the global environment

Input declarations mirror `Lean.Declaration` (only the kinds the checker
supports so far are present; more are added feature by feature).

The environment is, for now, a simple association list of checked constants.
This is the *verified* reference representation; a faster indexed structure
can replace it later, with a proof that it refines this one.
-/

namespace Ix.Kernel

/-- **The checker's mode setting** — two values since the R core's
retirement (2026-09-05), validated once at startup and threaded as
configuration, never re-read at runtime (the `structsEnabled`
discipline).

* `.verified` (the default, `--verified`): the verified lane.  The
  surface the **graded** set-theoretic
  model proves — `no_proof_of_Empty_cached`
  (`IxCK/Kernel/Verify/Cached/MainC.lean`) is its letter over the driver
  this binary runs.  The seven TT-lane checks are off;
  the β-certificate gate is on — at a
  λ-binder whose **validated** annotation is `.never` the per-redex
  argument certificate is skipped (`betaTest`,
  `IxCK/Kernel/Core.lean`) — and the io-graded knot slot skips the
  per-argument application certificate under the same licence.  Every
  other certificate family runs unconditionally.
* `.trusted` (`--trusted`): the unverified lane — the same checker
  with the work that exists **for certification only** omitted.
  What must not be dropped is everything believed necessary for
  *soundness* (which is different from "necessary for our soundness
  proof to go through"), so the lane is never optimized on its own:
  it is the real mode with certain steps omitted (DESIGN.md, "MODE
  RENAME").  Since 2026-09-06 it is literally that: the one cached
  driver (`IxCK/Kernel/Cached/ParsedC.lean`) at `.trusted`, where
  `verifiedChecks` and `certs` are `false` — so what it omits is
  exactly what those two functions gate in `IxCK/Kernel/Cached/CoreC.lean`
  (DESIGN.md, "CORET RETIRED").

**The mode is the cores' only parameter** (2026-09-06).
The configuration record that stood between the mode and the
shipped cores is gone: every field it
carried is a function on `CheckMode` below (`ttChecks`,
`verifiedChecks`, `betaGate`, `ioGate`, `certs`), each a `match` on
the two constructors, so each read reduces by `rfl` at either mode —
the record's `rfl`-eliminability argument, at the enum itself.

The two values are spelled `--verified` and `--trusted` on the command
line, and they say what the modes are FOR rather than which artefact
proves them. -/
inductive CheckMode where
  | verified
  | trusted
  deriving DecidableEq, Repr, Inhabited

/-- Are the seven TT-lane checks enabled?  The one accessor the kernel
branches on — **constantly `false`**, since the
declarative verification lane and its `.ttModel` mode were retired
together.  The gated call sites are kept, statically unreachable, so
that the checks themselves survive as reviewed code and the accessor
stays the single place a future lane would turn them back on. -/
def CheckMode.ttChecks : CheckMode → Bool
  | _ => false

/-- Are the *verified* mode's extra checks enabled — the checks the
model lane wants and the trusted lane must not run, because they are
needed for the soundness *proof* rather than for soundness?  The
second accessor the kernel branches on
(the λ-rule's codomain-sort check, `inferBody`'s `.lam`
clause).  This is deliberately **not** `ttChecks`: the λ codomain sort
is a premise of the set lane's annotation pass (`IxCK/Kernel/Model`), so it
must run at `.verified`; and it is a check the reference kernel's
`infer_lambda` does not run, so it must not run at `.trusted`. -/
def CheckMode.verifiedChecks : CheckMode → Bool
  | .trusted => false
  | _ => true

/-- Is the **β-certificate gate** on?  The third accessor
the kernel branches on: at a λ-binder whose validated annotation datum
is `.never` the per-redex argument certificate is skipped (`betaTest`,
`IxCK/Kernel/Core.lean`).

Two disciplines ride on this accessor being a *mode* accessor rather
than a second knot:

* **the establishment/consumption asymmetry fence** — the gate reads a
  *validated* annotation (only meaningful where
  `verifiedChecks = true`) and
  wraps the **test** only, so no certificate a possibly-zero datum
  needs is ever skipped;
* **the dead-branch collapse** — at `betaGate = false` the gated test
  is definitionally the ungated one (`betaTest_of_gate_off`), which is
  what keeps the trusted lane's proofs one rewrite away from their
  pre-gate form.

Since the R core's retirement the gate is on at the *only* verified
mode, so `betaGate` and `verifiedChecks` now agree except at
`.trusted`.
They stay two accessors because they gate different checks and the
kernel reads them at different sites. -/
def CheckMode.betaGate : CheckMode → Bool
  | .verified => true
  | _ => false

/-- Is the **io-grade knot slot** the io body?
Read once per knot level by the cached knot (`coreKnotI`,
`IxCK/Kernel/Cached/CoreC.lean`) to select what the internal inference call
sites run: the io body, whose application clause skips the
per-argument certificate at a `.never` binder under the graph-regime
licence (`IxCK/Kernel/Model/IOLicense.lean`) — official's `infer_only`.
**`true` at both modes** since the licence ruling of 2026-09-06 (the
trusted mode is defined as the verified one minus certification-only
work, and the io grade is a *licence*, not a certificate; the retired
trusted configuration record had it `true` too).  It is its own
function, and not `betaGate`, so that an attribution probe can flip
one without the other; the
mode-parametric spec knot (`coreKnot`, `IxCK/Kernel/Core.lean`)
selects its io slot on `betaGate`, the P tier's own bit, so the two
agree exactly at `.verified` — the one instance the simulation tower
is stated at (`memoEI_inferIO_sim`, `IxCK/Kernel/Verify/Cached/KnotC.lean`).
Spelled with a wildcard so it is the literal `true` at a *variable*
mode too. -/
def CheckMode.ioGate : CheckMode → Bool
  | _ => true

/-- **The certificate families** (the skip list; the twin's
retirement, 2026-09-06): the work the checker does *only* so the
soundness proof can consume it, and that the reference kernel does not
do — the β-redex argument certificate (`whnfAppI`/`betaPeelI`, through
`betaSkip`), the io-grade application argument certificate
(`inferSpineIOI`, through `ioSkip`), the recursor/constructor telescope
certificates and the canonical-index comparison of ι (`iotaRecI`), the
plain-rule parameter re-comparison, the type-former and per-projection
telescope certificates of structure η and unit-like conversion
(`structEtaCertWithI`, `structUnitCertI`), and the K/η rescue's
synthetic-spine and proof-irrelevance certificates (`majorToCtorI`).
Read through `IxCK/Kernel/Cached/CoreC.lean`'s `certAtI`/`certUnlessI` and
the two skip predicates below; `true` runs them, `false` (the trusted
mode) skips them outright.

**Why a second function beside `verifiedChecks`**, when the two agree
at both constructors.  Both are certification-only work; they differ
in what the proof towers need of them.  `verifiedChecks` gates checks
the P tier's *premises* rest on (the λ-codomain sort, the annotation
validations), so the mode-parametric spec (`IxCK/Kernel/Core.lean`)
reads it at the same sites the cached core does.  The certificate
families have **no switch in the spec** — no proved instance ever
omits them — so the cached core's reads of `certs` are what the
simulation tower (`IxCK/Kernel/Verify/Cached/*`) must see through: it is
stated under `hμ : mode.verifiedChecks = true`, and
`certs_of_verifiedChecks` (`IxCK/Kernel/Verify/BetaGate.lean`) turns every
read into the literal `true` there.  The `.trusted` instance of the
cached-vs-spec simulation is false, deliberately: the trusted core
skips what the spec runs. -/
def CheckMode.certs : CheckMode → Bool
  | .verified => true
  | .trusted => false

/-- **The β site's read** (`whnfAppI`/`betaPeelI`): skip the per-redex
argument certificate wholesale when the certificate families are off,
else exactly when the β gate is on and the (validated) annotation
datum is `.never`.  At `.verified` it is the datum (`pw.isNever`, the
same predicate as the spec's `betaGateFires .verified pw`); at
`.trusted` the literal `true` — the β certificate is a certificate
family, skipped outright, so the licence is moot there. -/
@[inline] def CheckMode.betaSkip (mode : CheckMode) (pw : PropWhen) : Bool :=
  !mode.certs || (mode.betaGate && pw.isNever)

/-- **The io site's read** (`inferSpineIOI`): skip the per-argument
application certificate at a `.never` binder (the graph-regime
licence, `IxCK/Kernel/Model/IOLicense.lean`), or wholesale when the
certificate families are off.  At `.verified` it is `pw.isNever` — the
licence reads the datum and nothing else, as the licence ruling of
2026-09-06 has it — and at `.trusted` it is `true`. -/
@[inline] def CheckMode.ioSkip (mode : CheckMode) (pw : PropWhen) : Bool :=
  !mode.certs || pw.isNever

/-- Data common to all constants: name, universe parameters, type. -/
structure ConstantVal (md : Mode) where
  name : Key md
  levelParams : List LevelParam
  type : Expr md
  deriving DecidableEq, Repr, Inhabited

/-- How a stored recursor rule may fire (install-computed; parse
placeholder `.inert`).

* `.plain` — a canonical rule (`Expr.recRulePlain`): the constructor's
  parameters are the recursor's leading arguments and its levels link
  to the recursor's by name.
* `.nested lvls pins` — a certified nested-auxiliary rule: the
  constructor's levels and parameters are *fixed instantiations*, read
  at install off the recursor type's major-premise domain — `lvls`
  are levels over the recursor's level parameters, `pins` expressions
  in the recursor's `rulePrefix`-binder telescope context (index
  premises between the prefix and the major are supported: the shape
  certification lowers the stored instantiations out of the
  `majorIdx`-binder context after checking that no index variable
  occurs in them).  At fire time the constructor's levels and
  parameters are checked against these, instantiated at the recursor's
  actual level and leading-argument spine.
* `.inert` — never fires; a *matched* inert rule is a positive
  decline in `iotaRec` (an uncertified nested auxiliary rule).

**Why the fire compares parameters, levels and indices at all** (the
official kernel's `inductive_reduce_rec` and lean4lean fire by
constructor name plus `nfields` and compare nothing — typing justifies
it).  Our soundness argument for a fire is the stored rule law
(`RecRuleLaw`) at the recursor's own parameters, and the P lane has no
typing derivation in hand: the redex is only `WellDenotedV`, and since the
ι-slot licence (2026-09-05) the major slot of a data-motive recursor is
not even inferred, so nothing but these comparisons relates the
constructor's `p⃗'`/`idx'` to the recursor's `p⃗`/`idx`.  Moving them
into a licence was investigated (2026-09-06, `_tmp/iota-uniform/`):
for *indices* it is refuted at the squash regime (`Acc.rec.{1}` on a
cross-index `Acc.intro`: the licensed major's membership in `{pt}`
carries no information, so the uniform fire's law is false); for
*parameters* on the modeled route it needs parameter-independence of
the `_model` constructor values — a set-level fact about model bodies
with no Lean-typed spelling, which the public-interface-only ruling
forbids.  Only the tuple-tower route could fire uniformly (its values
ignore parameters by construction); a route-keyed uniform fire is the
option once that route owns recursive and multi-constructor families.
Stake: ≤ 0.8 % of init-full instructions. -/
inductive RecRuleFire (md : Mode) where
  | inert
  | plain
  | nested (lvls : List Level) (pins : List (Expr md))
  deriving DecidableEq, Repr, Inhabited

/-- One iota rule of a recursor: applying the recursor (with its
parameters, motives and minors) to a `ctor`-headed major premise reduces
to `rhs` applied to the parameters, motives, minors and the constructor's
`nfields` fields.  `ctorParams` (the constructor's parameter count) and
`fire` (the canonical/nested/inert firing mode), the two rescue
bits `k`/`eta` and the parameter-comparison bit `paramsBlind` are
*computed at install* from the stored constructor, its inductive's
capabilities, the recursor type and the installing route — input rules
carry the parse placeholders `0`/`.inert`/`false`; reduction reads only
the installed values, never re-deriving them per fire. -/
structure RecRule (md : Mode) where
  ctor : Key md
  nfields : Nat
  /-- The constructor's parameter count (install-computed; parse
  placeholder `0`). -/
  ctorParams : Nat
  /-- The firing mode (install-computed, parse placeholder `.inert`):
  `.plain` for canonical rules (`Expr.recRulePlain`), `.nested` for
  certified nested-auxiliary rules, `.inert` otherwise. -/
  fire : RecRuleFire md
  rhs : Expr md
  /-- **The K bit** (install-computed, parse placeholder `false`;
  official `recursor_val::is_k`): this rule is its recursor's only
  one, its constructor has no fields, and that constructor's
  inductive is stored with the K capability — the standing condition
  of `majorToCtor`'s K rescue, decided once at the block's install
  instead of at every recursor application. -/
  k : Bool := false
  /-- **The η-rescue bit** (install-computed, parse placeholder
  `false`): this rule is its recursor's only one, its constructor is
  the η constructor of a stored η-capable inductive, and the recursor
  is not itself a projection function (whose rescue would loop) — the
  standing condition of `majorToCtor`'s structure-η rescue. -/
  eta : Bool := false
  /-- **The parameter-comparison bit** (install-computed, parse
  placeholder `false`): the ι step fires this rule without comparing
  the recursor's parameter arguments with the constructor's.  The
  fixpoint route and the pinned basis blocks set it, because their rule
  laws hold at any pair of fitting parameter spines; the modeled route
  and the projection functions do not, because their laws read the
  comparison.  The official kernel compares nothing here
  (`inductive_reduce_rec`), so a set bit is a step towards it. -/
  paramsBlind : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Whether the ι step compares this rule's parameter comparands.  A
`.plain` rule marked `paramsBlind` fires without them; a `.nested`
rule's comparands are its stored pins and are compared at every
route. -/
def RecRule.compareParams (rl : RecRule md) : Bool :=
  match rl.fire with
  | .plain => !rl.paramsBlind
  | _ => true

theorem RecRule.compareParams_plain {rl : RecRule md} (hf : rl.fire = .plain)
    (hb : rl.paramsBlind = false) : rl.compareParams = true := by
  unfold RecRule.compareParams; rw [hf, hb]; rfl

theorem RecRule.compareParams_nested {rl : RecRule md} {lvls : List Level}
    {pins : List (Expr md)} (hf : rl.fire = .nested lvls pins) :
    rl.compareParams = true := by
  unfold RecRule.compareParams; rw [hf]

/-- Reducibility hint of a definition, mirroring Lean's
`ReducibilityHints`: `abbrev` unfolds first, `opaque` last, `regular`
definitions compare by their definitional height.  The hints steer only
the *order* of lazy delta unfolding in `isDefEq` — never whether two
terms are definitionally equal — so the model and all soundness proofs
are independent of them. -/
inductive ReducibilityHint where
  | «opaque»
  | «abbrev»
  | regular (height : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace ReducibilityHint

/-- `h₁.lt h₂`: `h₁` is strictly less eager to unfold than `h₂` (the
lazy delta step unfolds the greater side to bring the two closer;
`opaque < regular h < abbrev`, regular heights compare by `<`). -/
def lt : ReducibilityHint → ReducibilityHint → Bool
  | _, .opaque => false
  | .abbrev, _ => false
  | .opaque, _ => true
  | _, .abbrev => true
  | .regular h₁, .regular h₂ => h₁ < h₂

/-- Both hints are `regular` at the *same* height — the only situation
in which the reference kernels (nanoda `try_eq_const_app`, the official
kernel) attempt the same-head congruence short-circuit instead of
unfolding.  Deliberately NOT generalized to other equal hints: proof
authors rely on `abbrev` definitions unfolding eagerly, and trying
spine defeq first on `abbrev`-headed applications risks reduction bombs
(spines that are only equal after reduction, retried at every
congruence level). -/
def sameRegular : ReducibilityHint → ReducibilityHint → Bool
  | .regular h₁, .regular h₂ => h₁ == h₂
  | _, _ => false

end ReducibilityHint

/-- The trusted basis inductives (hand-written set models; a modelled
block's `_model` family is built over these). -/
inductive BasisKind where
  | eqK | natK | punitK | emptyK | falseK | quotK
  deriving DecidableEq, Repr, Inhabited


/-- Definitional capabilities of a stored inductive type, recorded at
install: structural eta for its (single-constructor) values, unit-like
collapse (all inhabitants definitionally equal), and rule K for its
recursor.  The pinned basis blocks carry pinned capabilities; modeled
blocks earn them from checked `_model` theorems. -/
structure IndCaps (md : Mode) where
  eta : Bool := false
  /-- The single constructor the eta law reconstructs through (meaningful
  only when `eta`; `none` at a block with another number of
  constructors). -/
  etaCtor : Option (Key md) := none
  /-- Its parameter count (meaningful only when `eta`). -/
  etaParams : Nat := 0
  /-- Its field count (meaningful only when `eta`). -/
  etaFields : Nat := 0
  unitlike : Bool := false
  /-- The parameter count of the unit-like family (meaningful only
  when `unitlike`). -/
  unitParams : Nat := 0
  ruleK : Bool := false
  /-- **The family's result-sort zero-ness datum** (install-computed
  from the stored type: `piResultZ`; the default `ifAllZero []` reads
  "zero at every valuation", which no rescue passes).  The structure-η
  rescue fires only where the official kernel's `is_never_zero` holds
  of the *instantiated* result sort, and this datum decides that at a
  use by one level substitution (`capsNeverZero`) instead of a walk
  down the family's type at every rescue. -/
  sortZ : PropWhen := .ifAllZero []
  /-- **The block's members** (official's `all`): the formers installed
  together with this one, in block order, itself included. Read by nested
  positivity alone — a container frame's restart abstracts only group-mates
  listed here, so an accepted frame's holes are members of ONE recorded block
  (a pinned basis type records `[T]`; `Quot` keeps `[]`). -/
  all : List (Key md) := []
  /-- **The family's parameter count** (official's `inductive_val.nparams`):
  the block's declared parameter count, recorded at install (uniform:
  `BlockShape.nP`; basis: the pin's). Read by nested positivity alone. -/
  nparams : Nat := 0
  /-- **The family's constructors, in declaration order** (official's
  `inductive_val.cnstrs`): recorded at install (uniform: the member's
  constructors; basis: the pin's). Read by nested positivity alone so a
  container's constructors are looked up by key, never by scanning `env.consts`.
  `Quot` records `[]` (it is no container). -/
  ctors : List (Key md) := []
  deriving DecidableEq, Repr, Inhabited

/-- **One structure's projection table**:
everything the checker's `.proj` rules consume about a structure `T`,
stored once at the structure's install as ONE constant (keyed on the
structure: `projTableName structName`; see `Env.findProj?`).

A table is installed by the direct simple-structure install alone.
The `.proj T i` node is first-class — typed by `bodies[i]`, the
field's result-type **body** `F_i[p⃗ ↦ bvars, f_j ↦ .proj T j (bvar
0)]`, scoped at `numParams + 1` (the parameters and the subject are
loose `bvar`s, the subject at `bvar 0`, the earlier fields already
spelled as projections of the subject), instantiated at a use by ONE
`instantiateList` along the subject type's arguments and the subject
(`ProjEntry.typeAt`); reduced by the generic structural rule `proj_i
(ctor p⃗ x⃗) ↦ x_i`, guarded at possibly-Prop instances by the stored
`guards[i]`/`structSort` levels.  The bodies are taken from the
annotated constructor type by substitution alone (`structProjBodies`)
— no annotate, no infer, no pins: a slot with no legal instantiation
simply fails the guard at every use.

**Uniform table invariant**: the
modeled route installs no table at all — a family without a table IS
a modeled one, and `findProj? = none` already says so at every
`.proj` site.  So *every* stored table carries bodies, types its
nodes and fires its rule, and the projection typing and iota laws
hold uniformly over every entry of every stored table. -/
structure ProjTable (md : Mode) where
  structName : Key md
  /-- the parent type former's level parameters -/
  levelParams : List LevelParam
  /-- the parent's parameter count -/
  numParams : Nat
  /-- the single constructor (the structural rule's head) -/
  ctor : Key md
  /-- its field count -/
  numFields : Nat
  /-- the parent's result sort -/
  structSort : Level
  /-- per field, the projection's result-type body (see above) -/
  bodies : Array (Expr md)
  /-- per field, **the projection's `Prop` guard level**: the
  projected field's sort joined with the sorts of the earlier fields
  that a later field's type uses — exactly the sorts the official
  `infer_proj` requires to be `Prop` when projecting from a
  propositional structure (`structProjGuards`); the
  infer branch checks it at every use of a `Prop`-declared
  structure. -/
  guards : List Level
  /-- **The projection offset**: the position of
  field `0` in the carrier's pair chain — `0` at a bare tuple tower
  (the direct structure route's carrier, `mkTower fs`), `1` at the
  TAGGED tower of the fixpoint route (`inj 0 (mkTower (fs ++ [pt]))`,
  the tag in front), so that the model reads `.proj T i` as
  `projS (i + off)`.  Syntactic to the kernel: the typing, iota and
  eta rules never look at it. -/
  off : Nat
  deriving DecidableEq, Repr, Inhabited

/-- **One projection-table entry** — the per-field VIEW of a
`ProjTable` (`ProjTable.entry`), what `Env.findProj? T i` returns:
the table's data at field `idx`.  `body` is `bodies[idx]` and
`fieldSort` is `guards[idx]`. -/
structure ProjEntry (md : Mode) where
  structName : Key md
  idx : Nat
  levelParams : List LevelParam
  numParams : Nat
  ctor : Key md
  numFields : Nat
  /-- the projection's result-type body, scoped at `numParams + 1`
  (see `ProjTable.bodies`) -/
  body : Expr md
  /-- the projection's `Prop` guard level (see `ProjTable.guards`) -/
  fieldSort : Level
  structSort : Level
  /-- the table's projection offset (see `ProjTable.off`) -/
  off : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The per-field view of a table at field `i` (meaningful for `i <
numFields`). -/
def ProjTable.entry (tbl : ProjTable md) (i : Nat) : ProjEntry md :=
  ⟨tbl.structName, i, tbl.levelParams, tbl.numParams, tbl.ctor, tbl.numFields,
    tbl.bodies.getD i default, tbl.guards.getD i .zero, tbl.structSort, tbl.off⟩

/-- Information stored about an accepted constant. -/
inductive ConstantInfo (md : Mode) where
  | axiomInfo (val : ConstantVal md)
  | defnInfo (val : ConstantVal md) (value : Expr md) (hint : ReducibilityHint)
  | thmInfo (val : ConstantVal md) (value : Expr md)
  /-- An inductive type former (whnf-stuck) with its capabilities. -/
  | indInfo (val : ConstantVal md) (caps : IndCaps md)
  /-- A basis constructor (whnf-stuck; the iota target). -/
  | ctorInfo (val : ConstantVal md) (numParams numFields : Nat)
  /-- A basis recursor with its iota rules.  Only the two sums the
  firing path reads are stored: `majorIdx` (= numParams + numMotives +
  numMinors + numIndices, the major premise's argument position) and
  `rulePrefix` (= numParams + numMotives + numMinors, the length of the
  argument prefix a rule's rhs is applied to).  The individual counts
  are consumed at install time only and are not stored. -/
  | recInfo (val : ConstantVal md) (majorIdx rulePrefix : Nat)
      (rules : List (RecRule md))
  /-- A structure's projection table (see `ProjTable`), stored under
  the reserved name `projTableName tbl.structName` so lookups,
  freshness and environment extension are uniform with constants.  Its
  `toConstantVal` carries the closed dummy type `Sort 1` (the table is
  not a term: no `.const` names it, `inferTypeCore` rejects one), so
  the environment well-formedness and model machinery cover the
  constant uniformly; the bodies' own well-formedness is `EnvWF`'s
  table clause. -/
  | projInfo (tbl : ProjTable md)
  deriving DecidableEq, Repr, Inhabited

/-- **Which of the four quotient constants a `#QUOT` record declares**:
the `kind` field of the export record, decoded.  The
order is the pinned block's (`quotBasis`): `Quot`, `Quot.mk`,
`Quot.lift`, `Quot.ind`. -/
inductive QuotKind where
  | type | ctor | lift | ind
  /-- `Quot.sound`, which the export writes as an ordinary axiom record
  beside the four `#QUOT` ones: not a `kind` the decoder ever reads, but
  a slot of the pinned block, and the kind `preparePrelude` gives that
  record when it is not the pinned one. -/
  | sound
  deriving DecidableEq, Repr, Inhabited

/-- The quotient constant's position in the pinned block
(`BasisKind.quotK.decls`). -/
def QuotKind.slot : QuotKind → Nat
  | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3 | .sound => 4

/-- A declaration presented to the checker. -/
inductive Declaration (md : Mode) where
  | axiomDecl (val : ConstantVal md)
  | defnDecl (val : ConstantVal md) (value : Expr md) (hint : ReducibilityHint)
  | thmDecl (val : ConstantVal md) (value : Expr md)
  /-- An `opaque` declaration: exactly a theorem check without the
  is-a-proposition requirement — the value is checked against the
  type as a realizability witness and then discarded (stored as an
  `axiomInfo`): the constant is never delta-unfolded, as the official
  kernel's `is_delta` never unfolds an opaque.  (A theorem is the
  same here — stored by its statement, never unfolded — where
  official still unfolds theorems until
  https://github.com/leanprover/lean4/pull/14896.) -/
  | opaqueDecl (val : ConstantVal md) (value : Expr md)
  /-- **The fold's own record for "install the pinned basis block"**.
  No frontend function produces one: the decoder emits
  the file's records, `preparePrelude` reorders them, and it is
  `checkDecl`'s `.indDecl` arm that RECOGNISES a block as one of the
  five pinned ones (`basisPinHit`, up to `ConstantInfo.canon`) and its
  `.quotDecl` arm that recognises the quotient package, both of which
  install through this kind.  It stays a constructor of `Declaration`
  because the install and every proof about it are written over the
  kind. -/
  | basisDecl (kind : BasisKind)
  /-- An inductive block: type formers, constructors and recursors,
  with **the parameter count the stream DECLARES**.
  Installed by a direct route, or — the modeled route — opaquely
  after checking each member against its `_model` counterpart.

  The count is official's own declaration shape: `add_inductive`
  takes `Declaration.inductDecl lparams nparams types` with ONE
  `nparams` for the whole block (the replay reads it off an inductive
  record's `numParams` field, `Lean4Checker/Replay.lean`), checks
  every former and every constructor against it and generates the
  recursor with it.  It is checked here by `indParamsOk` and used as
  the block's parameter count by both routes — formerly the
  count was read OFF the constructors, which agrees on every valid
  stream and cannot see a declaration that lies. -/
  | indDecl (block : List (ConstantInfo md)) (numParams : Nat)
  /-- **A quotient declaration record, as the file declares it** (task
  #293).  `lean4export` writes the quotient package as four records —
  one per constant, each tagged with its `kind` — and the decoder emits
  one `quotDecl` per record: the constant the file declares and the
  slot it declares it at, and nothing else.  It mirrors official's
  `Declaration.quotDecl`, which is likewise the record's own kind and
  not a basis decision.

  What reaches the FOLD under this constructor is a quotient record
  that is **not** the pinned package: `preparePrelude`
  (`IxCK/Kernel/Frontend/Prepare.lean`) retags a record matching its pin
  to `basisDecl .quotK`, so `checkDecl`'s arm here is the mismatch —
  a positively detected unsupported feature, the decline the parser
  used to issue. -/
  | quotDecl (kind : QuotKind) (val : ConstantVal md)
  deriving DecidableEq, Repr, Inhabited

namespace Declaration

/-- The name of a non-basis declaration (none at a basis block or an
inductive block, which install several). -/
def name : Declaration md → Option (Key md)
  | .axiomDecl v | .defnDecl v _ _ | .thmDecl v _ | .opaqueDecl v _ => some v.name
  | .quotDecl _ v => some v.name
  | .basisDecl _ | .indDecl _ _ => none

end Declaration

/-- **The length of a syntactic Π-telescope ending in a SORT**:
`some n` when the expression is `n` Π binders with a `.sort`
residual, `none` when the residual is anything else — a constant that
only *unfolds* to a telescope, say.  A spine walk: one
child per step, never a tree.

The distinction is what makes `indParamsOk` one-sided.  Official's
telescope loop (`check_inductive_types`, `inductive.cpp`) reduces the
residual to weak head normal form before every binder; at a `.sort`
residual that reduction is the identity and no further binder can
appear, so `n` is exactly the number of binders official counts. -/
def Expr.piSortTeleLen? : Expr md → Option Nat
  | .forallE _ body _ => (Expr.piSortTeleLen? body).map (· + 1)
  | .sort _ => some 0
  | _ => none

/-- **The stream's declared parameter count, checked as official
checks it**.  Official trusts the count the declaration
carries and checks the block AGAINST it, in two places:

* `check_inductive_types` peels `nparams` Π binders off every type
  former, reducing to weak head normal form before each, and throws
  *"number of parameters mismatch in inductive datatype declaration"*
  when the telescope runs out first;
* the replay compares every exported constructor record with the one
  the kernel GENERATES, whose `numParams` field is `nparams`, so a
  constructor record declaring a different count is *"Invalid
  constructor"* (`checkPostponedConstructors`).

Both halves are below, and both are ONE-SIDED on purpose: `false`
means official rejects, never merely that this checker cannot see
why.  A former whose declared type is a Π-telescope ending in a sort
and shorter than `nP` is one official cannot peel `nP` binders off
(`Expr.piSortTeleLen?`); a former with any other residual may still
unfold to a longer telescope and is left to the install stages, which
peel it with `whnf` exactly as official does (`whnfTelescope`).

The exported `numIndices` is deliberately NOT checked: nothing ever
compares an inductive record against the generated `InductiveVal`
(only constructors and recursors are postponed and compared), so a
declared index count is not input official reads, and checking it
would reject blocks official accepts. -/
def indParamsOk (nP : Nat) (block : List (ConstantInfo md)) : Bool :=
  block.all fun ci => match ci with
    | .indInfo cvT _ =>
      match cvT.type.piSortTeleLen? with
      | some n => decide (nP ≤ n)
      | none => true
    | .ctorInfo _ nPc _ => nPc == nP
    | _ => true

/-- The public projection-*function* name for field `i` of structure
`T` — the modeled path's degenerate-recursor projection functions
(`checkProjFn`; a `Nat` component keeps it out of the way of exported
identifiers; installs are duplicate-checked regardless). No table entry
lives under this name: the direct install's
table is one constant per structure, `projTableName`. -/
def projFnName (T : Key md) (i : Nat) : Key md := auxKey T (.projFn i)

/-- The reserved name of structure `T`'s projection table:
one constant per structure, a `Nat` component keeping it out of
the way of exported identifiers (the front door rejects the shape,
`Key.isProjFnShape`), distinct from every `projFnName` name. -/
def projTableName (T : Key md) : Key md := auxKey T .projTable

namespace ConstantInfo

def toConstantVal : ConstantInfo md → ConstantVal md
  | .axiomInfo v | .defnInfo v _ _ | .thmInfo v _ => v
  | .indInfo v _ | .ctorInfo v _ _ | .recInfo v _ _ _ => v
  | .projInfo tbl => ⟨projTableName tbl.structName, tbl.levelParams, .sort (.succ .zero)⟩

def name (c : ConstantInfo md) : Key md := c.toConstantVal.name

/-- A projection table: a table, not a term — no
`.const` node names it (`inferTypeCore` rejects one), so the model
owes it no leaf. -/
def isTowerEntry : ConstantInfo md → Bool
  | .projInfo _ => true
  | _ => false

def type (c : ConstantInfo md) : Expr md := c.toConstantVal.type

/-- Is this constant record an `.axiomInfo`? -/
def isAxiomInfo : ConstantInfo md → Bool
  | .axiomInfo _ => true
  | _ => false

/-- Extract the `ConstantVal` of an `.axiomInfo` entry, or `none` for other kinds. -/
def axiomVal? : ConstantInfo md → Option (ConstantVal md)
  | .axiomInfo cv => some cv
  | _ => none

end ConstantInfo

namespace Declaration

/-- Is this declaration an `.axiomDecl`? (Distinct from `.opaqueDecl`, which carries a value.) -/
def isAxiomDecl : Declaration md → Bool
  | .axiomDecl _ => true
  | _ => false

/-- Extract the `ConstantVal` of an `.axiomDecl`, or `none` for other declaration kinds
(in particular `none` for `.opaqueDecl`). -/
def axiomVal? : Declaration md → Option (ConstantVal md)
  | .axiomDecl cv => some cv
  | _ => none

/-- **The names a declaration record declares**: the hoist's name index
and `preparePrelude`'s lookup of the stream's own copy of a prelude
declaration read it (`IxCK/Kernel/Frontend/{NatOpGround,Prepare}.lean`).
A quotient record declares the one constant it carries — the other
three constants of the pinned block are other records' — and a
`basisDecl`, which no frontend function produces (it is the fold's own
record for "install the pinned block"), declares the pin's. -/
def names : Declaration md → List (Key md)
  | .axiomDecl cv | .defnDecl cv .. | .thmDecl cv .. | .opaqueDecl cv .. => [cv.name]
  | .quotDecl _ cv => [cv.name]
  | .indDecl block _ => block.map (·.name)
  | .basisDecl _ => []

end Declaration

/-- The global environment: the list of constants accepted so far, newest
first.  Names are unique (the checker rejects duplicates), so the order is
irrelevant for lookup. -/
structure Env (md : Mode) where
  consts : List (ConstantInfo md)
  deriving Repr, Inhabited

namespace Env

/-- The empty environment; the starting point of every checker run. -/
def empty : Env md := ⟨[]⟩

def find? (env : Env md) (n : Key md) : Option (ConstantInfo md) :=
  env.consts.find? (·.name == n)

/-- Look up the projection-table entry for field `i` of `T`: the
structure's table (`projTableName T`), viewed at field `i`
(`none` beyond the table's field count). -/
def findProj? (env : Env md) (T : Key md) (i : Nat) : Option (ProjEntry md) :=
  match env.find? (projTableName T) with
  | some (.projInfo tbl) => if i < tbl.numFields then some (tbl.entry i) else none
  | _ => none

end Env

/-! ## The block's recursor suffix, decided on the tags

`checkModeled` (and its cached mirror) asks that a block's recursors
form a SUFFIX of it, and it asks it as an equation between the block
and its own stable partition — `block = nonrecs ++ recs`.  The
statement is the one the fold consumes (`Semantics.DeclIndRun`'s first
conjunct), so it stays; what changes here is the *decision*.  The
derived `DecidableEq (List ConstantInfo)` compares every member's TYPE
structurally, with no pointer shortcut and no memo, so a block whose
constructor carries a DAG-shared tower is compared as a tree —
`tests/e2e/tower_mutual.ndjson` and `tests/e2e/tower_nested.ndjson`
exhaust memory on it.  The equation is decidable on the constructor
TAGS alone, in one pass and without looking at an expression at all,
and a `Decidable` instance is a subsingleton, so substituting this one
leaves every proof about the guard untouched. -/

/-- Is this member a recursor record? -/
def ConstantInfo.isRecInfo : ConstantInfo md → Bool
  | .recInfo _ _ _ _ => true
  | _ => false

/-- Do the recursors form a suffix of the block?  The tag pass. -/
def recsFormSuffix : List (ConstantInfo md) → Bool
  | [] => true
  | ci :: rest =>
    if ci.isRecInfo then rest.all ConstantInfo.isRecInfo
    else recsFormSuffix rest

/-- The block filters, in terms of the tag. -/
theorem recsFilterNeg : (fun ci : (ConstantInfo md) => match ci with
    | .recInfo _ _ _ _ => false | _ => true) = fun ci => !ci.isRecInfo := by
  funext ci; cases ci <;> rfl

@[inherit_doc recsFilterNeg]
theorem recsFilterPos : (fun ci : (ConstantInfo md) => match ci with
    | .recInfo _ _ _ _ => true | _ => false) = ConstantInfo.isRecInfo := by
  funext ci; cases ci <;> rfl

/-- **The tag pass decides the partition equation**, on the tag. -/
theorem recsFormSuffix_iff' : ∀ block : List (ConstantInfo md),
    recsFormSuffix block = true ↔
      block = block.filter (fun ci => !ci.isRecInfo)
        ++ block.filter ConstantInfo.isRecInfo := by
  intro block
  induction block with
  | nil => simp [recsFormSuffix]
  | cons ci rest ih =>
    by_cases hci : ci.isRecInfo = true
    · rw [recsFormSuffix, if_pos hci,
        List.filter_cons_of_neg (by simp [hci]),
        List.filter_cons_of_pos hci]
      constructor
      · intro hall
        have hnil : rest.filter (fun x => !x.isRecInfo) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          simp [List.all_eq_true.mp hall x hx]
        rw [hnil, List.nil_append, List.cons.injEq]
        refine ⟨rfl, ?_⟩
        exact (List.filter_eq_self.mpr
          (fun x hx => List.all_eq_true.mp hall x hx)).symm
      · intro heq
        rcases hp : rest.filter (fun x => !x.isRecInfo) with _ | ⟨y, ys⟩
        · refine List.all_eq_true.mpr fun x hx => ?_
          have := (List.filter_eq_nil_iff.mp hp) x hx
          simpa using this
        · rw [hp, List.cons_append, List.cons.injEq] at heq
          have hy : y ∈ rest.filter (fun x => !x.isRecInfo) := by rw [hp]; simp
          have hy' : (!y.isRecInfo) = true := (List.mem_filter.mp hy).2
          rw [← heq.1] at hy'
          simp [hci] at hy'
    · rw [recsFormSuffix, if_neg hci,
        List.filter_cons_of_pos (by simp [hci]),
        List.filter_cons_of_neg (by simp [hci]),
        List.cons_append, List.cons.injEq]
      simp [ih]

@[inherit_doc recsFormSuffix_iff']
theorem recsFormSuffix_iff (block : List (ConstantInfo md)) :
    recsFormSuffix block = true ↔
      block = block.filter (fun ci => match ci with
          | .recInfo _ _ _ _ => false | _ => true)
        ++ block.filter (fun ci => match ci with
          | .recInfo _ _ _ _ => true | _ => false) := by
  rw [recsFilterNeg, recsFilterPos]
  exact recsFormSuffix_iff' block

/-- The substituted decision (`recsFormSuffix_iff`). -/
instance blockRecSuffixDec (block : List (ConstantInfo md)) :
    Decidable (block = block.filter (fun ci => match ci with
        | .recInfo _ _ _ _ => false | _ => true)
      ++ block.filter (fun ci => match ci with
        | .recInfo _ _ _ _ => true | _ => false)) :=
  decidable_of_iff _ (recsFormSuffix_iff block)

end Ix.Kernel
