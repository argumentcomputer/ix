import IxCK.Kernel
import IxCK.Ixon.Types
import IxCK.Kernel.Admission.Theorems
import IxCK.Kernel.Admission.TierTheorems
import IxCK.Kernel.Admission.Reference
import IxCK.Kernel.Admission.UserAxioms
import IxCK.Kernel.Admission.UserAxioms.Model
import IxCK.Kernel.Verify.Cached.PolicyC
import IxCK.Kernel.Verify.Cached.PerBlock
import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.Imports
import IxCK.Kernel.Audit.Runtime

/-! # The required roots and their frozen boundaries

This module is the certified gate's manifest. Its public roots are the
verified checker `Ix.Kernel.Cached.checkDecls` behind the Ixon reader: the
certified entry `Ix.Kernel.Admission.checkBytes` (and its prelude-parametric
form `checkBytesWith`, and `checkConstants`/`checkConstantsWith` over decoded
records), and the public theorems of `Ix.Kernel.Admission.Theorems` (model
existence, no proof of `False` at its role key, authentication of the records
and of the role table's binding section, fidelity, resources), all at every
content hash `hash` and every role table. The rulings `runtimeRulings` and
`elaborationImports` apply to them.

It fails elaboration when

* a public root is missing or its exact axiom set differs from the standard
  logical axioms (`propext`, `Classical.choice`, `Quot.sound`);
* an executable entry point depends on any axiom beyond those three, which
  enter it only through the erased proof components it carries (the model
  extension of each accepted declaration); Lean's compiler separately
  guarantees that no axiom sits in a computational position, since the
  entry points compile;
* the import closure of `Ix.Kernel` leaves the allowlisted module prefixes,
  or the elaboration-time closure below the ruled `meta import`s leaves
  `elaborationImports.allowed`;
* the compiled code of the public operations reaches an `@[extern]`,
  `implemented_by`, `unsafe`, or `csimp` replacement, or a `partial`
  definition, outside Lean's own runtime modules, unless `runtimeRulings`
  names it;
* the statement of a public theorem changes, since the expected `#check`
  output is frozen below.

Expected values were measured before being frozen, and every change to a
frozen value is a deliberate update whose cause is stated where it is made.
The closures, as frozen below: the fold `Ix.Kernel.Cached.checkDecls`
reaches 3701 compiled functions with 67 inherited externs, with 17
computed-field overrides of `Level`, `Expr` and `Key` and 25 proved
csimp rewrites; the Ixon reader (`readRecords` with `Admission.readStream`) reaches
2361, adding `Name`'s computed-field overrides (21 in total) and the codec's
TagN writer twin; the entry (the four `publicOperations`) reaches 6900 with
113 inherited externs, 21 computed-field overrides and 28 proved csimp rewrites,
adding the byte stage (`preflight`, `uniqueKeys`,
`authenticate`, `decodeRecords`), the binding section's admission
(`admitBinding`, `RoleTable.ofBytes`, `RoleTable.check`), the committed
default table and prelude, and the codec's two TagN twins. The tiered
entries (`checkBytesTiered`, `checkConstantsTiered`: the logical check, then
the typing tier) are frozen apart: 7010 compiled functions (the entry's closure
and the tier's functions), with 21 computed-field overrides, 28 proved csimp
rewrites, and nothing new to rule; the closures above do not reach the
tier. The checks that admit user axioms (`userAxiomOperations`: the fold, the
entries and the tiered entries under `AxiomPolicy.allowUser`, whose accepts are
conditional on the user axioms they list) are frozen apart too: 6723 compiled
functions, 112 inherited externs, under the same rulings; the certified
closures above do not reach them, and their theorems (`userAxiomRoots`) are
guarded and their statements frozen below. Indexing the shape guard's former membership and constructor uniqueness
(`indShapeOkFast`, `indShapeKeysNodup`) adds 14 compiled functions net to each
checker closure and one proved csimp, `indShapeOk_eq_indShapeOkFast`; the reader,
externs, unsafe declarations and computed-field counts are unchanged.
The `.indDecl` shape guard (every inductive block's
declared former and constructor types resolve against the environment and
the block's formers, and its constructor names are fresh, distinct from the
formers and pairwise distinct, before the pinned-block recognition and the
route dispatch, so the modeled route refuses what Lean's `add_inductive`
refuses) moved the fold from 3333, the entry from 5739 and the tiered
entries from 5843, 44 functions each: `checkIndShape` at the fold's two
drivers' monads, `indShapeOk`, `indShapeHas`, `indFormerNames`,
`indCtorNames`, `Expr.constsResolveBy` with its memoized walk
(`constsResolveByGo`, `constsResolveByFast` and the proved `@[csimp]`
substitution, one more csimp and one more ruled csimp: a tree walk does not
finish on a DAG-shared field type), `indShapeError` (with `firstDupKey` and
its message sites' closed terms) and the code generator's specialisations,
lambdas and boxed forms of them (`List.all`, `List.filterMap`,
`List.findSome?`, the `Nodup` decision); the reader is unchanged, and the
externs, `implemented_by`, `unsafe` constants and `partial` definitions are
unchanged. The mutual modeller's reading of Lean's own recursive fields (a
field whose member occurrence a reducible alias
hides is recursive, read off Lean's minor premises) moved the reader from 2138,
the entry from 5783 and the tiered entries from 5887, 12 functions in and 3
out: `minorIH?`, `noBVarsIn`, `replacePiDomAt` with its arity-reduced form, the
code generator's specialisations of `List.all`, `List.findSome?` and
`List.mapTR` at `minorIH?` and three closed terms of `classifyCtor`'s new
messages in; three closed terms of `classifyCtor`'s and `memberApp?`'s out,
and `genMutual`'s specialisations renumbered; no extern, `unsafe` constant,
csimp, `partial` definition or ruling moved. The rest-only hoist and the decided
units check (`Cached.checkDecls` ends with `checkUnits`, no
unit holding a basis record or out of shape, none past the front declaring a
prelude role, and no two units declaring a common base) moved the fold from 3377 and the entry and the
tiered entries from 5792 and 5896, 119, 117 and 117 functions in: `checkUnits`,
`checkUnitsGo`, `unitsOf`, `unitsGo`, `unitBases`, `Declaration.isGenerated`,
`Declaration.isBasis`, `Key.isAux`, `Key.base`, `Key.isPreludeRole` over
`preludeShape`, `preludeSize`, `unitSplit`, `genBases`, `closerBases`, `unitShapeOk`, `unitShapeMsg`, the hash map's operations at `Key` the check uses, the code
generator's specialisations, lambdas and boxed forms of them, and the closed
terms of the check's two messages; the reader is unchanged, and no extern,
`unsafe` constant, csimp, `partial` definition or ruling moved. The prelude's shape
check (`preludeFor` checks that the prelude it reads names the pinned
`preludeShape`) moved the entry and the tiered entries from 5909 and 6013, 12 functions
in each: `preludeRead`, `checkPreludeShape` and their closed terms and
specialisations; the fold and the reader are unchanged. The hoist guard (the
ground hoist leaves the rest as it is when it would split a lowering of
several declarations, `splitsUnit`) moved them from 5921 and 6025, 4 functions in
each; the fold and the reader are unchanged. The in-model generator's totality (the prerequisite of the generator's parametricity proof: its nine `partial` definitions are total, the memoized DAG walks `specFamGo`, `specAllGo`, `substParams` and `congrChain` by well-founded recursion on the term or the position, the syntactic inferer `betaHead`/`inferTy` at a fuel, `inferFuel`, whose end is a named failure) moved the reader from 2147, the entry from 5925 and the tiered entries from 6029, 15 functions each: 27 in (`betaHeadF`, `betaHeadE`, `inferTyF`, `sortOfF`, `sortOf`, `mapMemo.go` with its arity-reduced form, the lambdas `specFamGo` and `specAllGo` hand to `mapMemo` with their boxed forms, `readCtors`'s `List.mapM` loop, and 15 closed terms of the inferer, `betaHeadE` and the fuel-out message), 12 out (`betaHead`, `inferTy.sortOf`, `specFamGoList`, `specAllGoList`, `readCtors`'s `List.mapTR` loop with its closed term, and `inferTy`'s 6 closed terms), and the hash map's specialisations at `specFamGo` and `specAllGo` renumbered (12). The `partial` ruling (`partialModules`, the in-model generator's) is gone: the closures reach no `partial` definition, and one reached anywhere now fails the audit. The externs, `implemented_by`, `unsafe` constants and csimps are unchanged. Retiring the compiler-trust roles (`IxCK.Kernel.PinGen.Defs`: the certified theory
is Lean with its three standard axioms) moved the fold from 3434, the reader
from 2150, the entry from 5861 and the tiered entries from 5965: the five
compiler-trust roles left `Role` (its case tables shrink, which the reader's
role decoding reaches) and their checks left the fold (the trust pins and
their environment predicates, the reduce operations' identity certificate);
the externs, `implemented_by`, `unsafe` constants, csimps, `partial`
definitions and rulings are unchanged. Testing non-recursive fields after the auxiliary rewrite in the in-model
generator (`readCtors`: a
non-recursive field is tested after the auxiliary rewrite, as Lean tests
positivity after whnf) moved the reader from 2154 and the entry from 5865
(the tiered entries from 5969): four code-generator specialisations inside
`genNested` (two `List.forIn'.loop` and two `List.mapTR.loop` lambda
specialisations, each with its boxed form) are gone; the externs, `unsafe`
constants, csimps, `partial` definitions and rulings are unchanged. The
reader's and its tables' conversion to Lean `module`s
(`IxCK.Kernel.Ref`, `Ingress.Records`, `Ixon.RoleTable`, `Ixon.Reader`,
`Ixon.RoleData`, `Ixon.Prelude`; no code changed) moved the reader from 2140
and the entry from 5837 (the tiered entries from 5919); the externs,
`implemented_by`, `unsafe` constants, csimps, `partial` definitions and
rulings are unchanged. Two code-generator effects of the module system: a
module compiles its own specialisations where a non-module reused one an
import had cached (`HashMap.insert` specialised at
`Lean.Elab.Tactic.Do.…parseInvariantMap` and at `Frontend.hoistTargets`,
`List.elem` at `reduceNat`, …), so the reader's 82 such specialisations
became 95 of its own, renumbered (the entry's 68 became 94); and the derived
`BEq Address`, which `IxCK.Address.Core` does not expose, is now called
(`instBEqAddress.beq`) instead of inlined, as is `Std.Format.defWidth` in the
entry. The
failure display (a failure's terms and binders at `.meta` and `.source`,
`Ix.Kernel.FailureDisplay`, a subsingleton on a message's prose part) moved
the fold from 3404 to 3434 and the entry from 5807 to 5837 (the tiered
entries likewise); the reader is
unchanged: the display operations (`Msg.withTermsImpl`, the `@[csimp]`
substitute of `Msg.withTerms`, one more ruled csimp in both, and
`Msg.mapDisplay`, `CheckError.mapDisplay`, `CheckError.underChain`,
`CheckError.chainFrames`, with their arity-reduced forms and lambdas, 12),
the empty display's closed object, the handlers `withChain` inlines into
`inferBodyIOI` and `annotateBodyI` (3 lambdas), and the message sites'
closed terms, each prose part now holding the empty display (14 more, after
the code generator's renumbering; `ensureSortI` lost its arity-reduced
form). The
display annotations (a binder's and a let's Lean name, a subsingleton field,
`BinderMeta.display`/`LetMeta.display`) moved them from 3399, 2134 and 5799
(the tiered entries from 5878):
the shared anonymous annotations' closed objects (`BinderDisplay.anon`, the
fold, the reader and the entry; `LetDisplay.anon`, the reader and the entry;
`instInhabitedBinderDisplay.default._closed_0`, all three), the let
metadata's equality now a function of its own (`instDecidableEqLetMeta.decEq`,
all three: a second field, compared by the subsingleton's constant decision),
the shared `leanAlways` metadata kept for an anonymous binder only
(`BinderMeta.shareAlwaysImpl` and a closed term, the fold and the entry: one
more ruled csimp there, `BinderMeta.shareAlways_eq_impl`), and in the reader
and the entry two lambdas the code generator split out of the in-model
generator's `genNested` specialisation. The validation
of the four install anchors (`Bool.rec`, `And`, `And.intro`, `And.rec`;
`Declaration.anchorMismatch?` in `Cached.annotDeclStep`)
moved the fold from 3352 to 3399 and the entry from 5788 to 5799: the guard
(`anchorMismatch?`, `Declaration.anchorMismatch?` with its `findSome?`
specialisation, `installAnchorPin?` and a closed term, six closed terms of the
step's message), 11 in both, and in the fold the four specification types
(`boolRecSpecTy`, `andSpecTy`, `andIntroSpecTy`, `andRecSpecTy`) with 29 closed
terms and three closed terms they share with the literal support's
specifications, which the entry reached already. The
structured errors (`CheckError md`: a message is prose and keys, `Msg md`, and
the checker never spells a key) moved them from 3446 and 5570, and the
fold's and the entry's inherited externs from 92 and 115; the reader is
unchanged:
* the fold: 130 fewer functions and 36 more closed terms. Key rendering
  (`Key.toName`, `Mode.idName`, `Derived.spell`, `Role.leanName`'s 121 closed
  terms, `Name.toString` and `Name`'s three computed-field overrides, which
  the fold no longer reaches: unsafe 24 to 21, ruled computed_field 20 to
  17), the `Repr` of terms two messages printed (`reprStr`, `Std.Format`),
  and the 25 string and printing externs they used (`String.append`,
  `String.extract`, `ByteArray.get!`, `UInt8` shifts, `USize.repr`, ...)
  went; a fixed message is now a one-part list (`[.text s]`), two more
  closed objects per message site;
* the entry: 39 fewer functions and 257 more closed terms. The reader still
  spells keys in its own `ReadError` messages and the in-model generator's,
  so the key rendering stays reachable there; the term printing and two
  string externs (`String.Internal.foldl`, `String.Internal.isEmpty`) went,
  and every message site of the fold adds its two closed objects.
The per-step memo reset, shared binder metadata, fixed-width TagN fast paths,
and task-parallel phase B moved them from 3439, 2127 and
5552, and the fold's and the entry's inherited externs from 90 and 113 to 92
and 115:
* The memo state reset at every step of the fold: 7
  fewer in the fold and the entry. The converted-constant cache
  (`recordCConst`, `storedTyIdxM`, `storedValIdxM`) and its map's
  specialisations went; `resetC` and the empty state's closed terms came in;
  the level memos' map specialisations are now named after `isEquivLM` (the
  uncalled `simplifyLM` had named them).
* Shared binder metadata: 2 more in the fold (`BinderMeta.leanAlways`
  and its closed datum), 3 in the reader (`BinderMeta.leanNever` and two
  closed terms), 5 in the entry.
* TagN without `Nat` powers: 4 more in the reader (`putTagNFast`,
  `putTagN0`, `putTagN2`, `putTagN4`: the projection-record serializer's
  writer), 8 in the entry (the reader's `getTagNFast`, `getTagN0/2/4` too).
  The codec's two `@[csimp]` replacements (`putTagN_eq_fast`,
  `getTagN_eq_fast`) are ruled (`runtimeRulings`): the reader's ruled csimps
  go from 7 to 8 and the entry's from 21 to 23, and the references they
  replace are still reached, from the twins' fallback for a width other
  than 0, 2 and 4 (csimp 0 to 1 and 4 to 6).
* Phase B of the fold on pure tasks: 12 more in the fold and the entry
  (`checkPendingTasks`, `chunksOf`, `awaitInOrder`, their auxiliaries and the
  task closure), among them the two new inherited externs, `Init`'s
  `Task.spawn` (`lean_task_spawn`) and `Task.get` (`lean_task_get_own`). As
  Lean functions they are `⟨fn ()⟩` and its field, so every theorem reads
  the sequential walk (`checkPendingTasks_eq`); what execution adds is
  Lean's runtime running a pure closure on another thread, the same
  runtime every compiled closure already trusts. No `unsafe`,
  `implemented_by`, `csimp` or `partial` constant came with them.
Address keys (an `.anon` input key is the address its references use) moved
them from 3412, 2030 and 5578, and their inherited externs from 82, 79 and
111 to 90, 89 and 113, all `Init`'s: the fold compares and hashes addresses
(`ByteArray.decEq`, `ByteArray.get!`, `ByteArray.size`) and prints them in
its messages as twelve hexadecimal digits (`UInt8` shifts and masks,
`String.extract`, `String.Pos.next`); the reader keys a block member whose
projection record the input omits by that record's address under the entry's
hash, so it serializes the record (`ByteArray.push`, `copySlice`,
`emptyWithCapacity`, `UInt64.toUInt8`, `UInt8` shifts and `lor`,
`String.utf8ByteSize`); the hexadecimal key spelling (`keyName` and its
table) and the recursors' spelled keys left. The
mode index (the kernel's types take a `Mode`) moved them from 3364, 2066 and
5566: the pinned names and the basis declarations are generic in the mode, so
their closed terms are hoisted where they are used rather than where they are
defined (closed terms and specialisations renumbered), and `Key.id`'s
override left the fold, which never builds an input key (`Inhabited (Key md)`
is a role key). The
walk change (it visits the source `f` of every arity-reduced `f._redArg` it
reaches, `reducedAritySource?`) moved them from 3303, 2025 and 5474: the code
generator calls `f._redArg` directly, and `f` is where an `unsafe`,
`implemented_by`, `csimp` or `partial` status is recorded. No extern,
`unsafe`, `csimp` or `partial` constant came in with them.
`LetMeta` (a `letE` keeps its Ixon let contract) moved them from 3274, 2021
and 5447: the let contract's equality and hash (`Ixon.LetContract`,
`Ixon.LetKind`) and its `Repr` for the terms printed in messages. Typed keys
moved the counts from 3350, 2018 and 5656: `Key` became an
inductive with a cached hash, whose three constructor overrides
(`Key.{id,role,aux}._override`) the rulings admit with `Key`; a role key is
now `.role r`, so the closed name terms that spelled the role and derived
names went (121 in `evidenceDepKeys`, 121 in the reader's `bindingsOf`, one
to three per pinned-name constant and per derived-name helper), and the
rendering that prints keys in messages came in (`Key.toName`, with
`Role.leanName`'s 121 closed terms and `Derived.spell`'s 19), with `Key`'s,
`Role`'s and `Derived`'s derived instances; the rest are the compiler's
specialisations renumbered. Primitives by specification
moved the counts from 3086, 1886 and 5224 with
120 externs: the fold gained the specification set (`IxCK/Kernel/Roles.lean`)
and the evidence checks with their closure condition (`evidenceLocal`), the
reader the role bindings and the evidence resolution (`bindingsOf`,
`evidenceOf`), and the entry the binding section's decoder and
well-formedness check; the retired Nat-operation pin decoder took its string
scanning with it. The content hash is the entry's parameter, so no
hasher is in the closure. The byte stage reads and re-encodes Ixon v4's TagN integers
(`Ixon.getTagN`, `getTagNWide`, `getTagN0Values`, `putTagN`, `tagNHeader`,
`tagNEnd1..6`), and no other integer code. The committed default table and
prelude are hex strings decoded at first use (`bytesOfHex`). The eight
string-scanning externs the retired Nat-operation pin decoder brought in
(`String.decodeChar`, `String.Pos.next`, `UInt32.decLe`, `String.toUTF8` and
`String.Pos.Raw.{extract, next, get, atEnd}`) are no longer reached, nor is
`String.Slice.Pattern.Internal.memcmpStr`, which the retired pin table's
derived-shape check reached through `String.startsWith`: nine, 120 to 111
(the list is `Ix.Kernel.Admission.Audit`'s). No `unsafe`, `partial`,
`implemented_by` or csimp outside the rulings is reached. -/

open Lean

namespace Ix.Kernel.Audit

/-- The public theorems (`docs/kernel.md`, "The theorems"): model
existence, no proof of `False`, authentication (of the records and of the role
table's binding section) and resources for the kernel entry, at every hash,
at every role table and prelude, and the two con-leche-derived theorems they
rest on (`model_exists`, `no_False_theorem_accepted`). -/
def publicRoots : Array Lean.Name :=
  #[``Ix.Kernel.Admission.checkBytes_has_model, ``Ix.Kernel.Admission.checkBytesWith_has_model,
    ``Ix.Kernel.Admission.checkConstants_has_model,
    ``Ix.Kernel.Admission.checkConstantsWith_has_model,
    ``Ix.Kernel.Admission.checkBytes_has_model_values,
    ``Ix.Kernel.Admission.checkBytesWith_has_model_values,
    ``Ix.Kernel.Admission.checkBytes_no_proof_of_False,
    ``Ix.Kernel.Admission.checkBytesWith_no_proof_of_False,
    ``Ix.Kernel.Admission.checkBytes_no_False_theorem,
    ``Ix.Kernel.Admission.checkBytesWith_no_False_theorem,
    ``Ix.Kernel.Admission.checkBytesWith_no_False_reference,
    ``Ix.Kernel.Admission.checkBytes_authentic, ``Ix.Kernel.Admission.checkBytesWith_authentic,
    ``Ix.Kernel.Admission.checkBytes_binding, ``Ix.Kernel.Admission.checkBytesWith_binding,
    ``Ix.Kernel.Admission.checkConstantsAt_has_model,
    ``Ix.Kernel.Admission.checkBytes_resources, ``Ix.Kernel.Admission.checkBytesWith_resources,
    ``Ix.Kernel.model_exists, ``Ix.Kernel.no_False_theorem_accepted]

/-- Fidelity and the facts it is built from: the reading of accepted bytes,
key uniqueness and authentication, the binding section's admission and
canonical decoding, the record-by-record reading of the reader, per-record
installation, and the keys the reader gives a reference and a member: the
address it is keyed by, or its role (`Ctx.keyAt_eq_ok`,
`Ctx.memberKey_of_unbound`). -/
def fidelityRoots : Array Lean.Name :=
  #[``Ix.Kernel.Admission.checkBytes_reading, ``Ix.Kernel.Admission.checkBytesWith_reading,
    ``Ix.Kernel.Admission.checkConstantsWith_installed, ``Ix.Kernel.Admission.Installed.skels,
    ``Ix.Kernel.Admission.Installed.singleton, ``Ix.Kernel.Admission.checkBytesWith_eq,
    ``Ix.Kernel.Admission.checkBytes_with, ``Ix.Kernel.Admission.checkConstants_with,
    ``Ix.Kernel.Reader.readRecords_spec, ``Ix.Kernel.Reader.readRecords_nodup,
    ``Ix.Kernel.Admission.uniqueKeys_ok_iff, ``Ix.Kernel.Admission.authenticate_ok_iff,
    ``Ix.Kernel.Admission.admitBinding_ok_iff, ``Ix.Kernel.RoleTable.ofBytes_eq_some_iff,
    ``Ix.Kernel.RoleTable.ofBytes_toBytes, ``Ix.Kernel.Admission.readStream_spec,
    ``Ix.Kernel.Reader.readRecord_singleton,
    ``Ix.Kernel.Reader.StreamRead.singleton, ``Ix.Kernel.Reader.Ctx.keyAt_eq_ok,
    ``Ix.Kernel.Reader.Ctx.memberKey_of_unbound,
    ``Ix.Kernel.Cached.checkDecls_installs, ``Ix.Kernel.Cached.checkDecls_model_defn_values,
    ``Ix.Kernel.Cached.checkDecls_consts, ``Ix.Kernel.Admission.Installed.consts,
    ``Ix.Kernel.Admission.checkBytesWith_consts, ``Ix.Kernel.Admission.checkBytes_consts]

/-- The executable entry whose runtime closure is audited: the certified entry
`Ix.Kernel.Admission.checkBytes`, which runs the verified fold behind the Ixon
reader, and that entry over explicit tables and over decoded records. -/
def publicOperations : Array Lean.Name :=
  #[``Ix.Kernel.Admission.checkBytes, ``Ix.Kernel.Admission.checkBytesWith,
    ``Ix.Kernel.Admission.checkConstantsWith, ``Ix.Kernel.Admission.checkConstants]

/-- The verified fold, the kernel of the entry. -/
def kernelOperations : Array Lean.Name := #[``Ix.Kernel.Cached.checkDecls]

/-- The Ixon reader of the entry. -/
def readerOperations : Array Lean.Name :=
  #[``Ix.Kernel.Reader.readRecords, ``Ix.Kernel.Admission.readStream]

/-- The tiered entries (the typing tier, `IxCK/Kernel/Admission/Tier.lean`): the
logical check, then the tier fold. Their closure is frozen apart, so the
logical entry's is unchanged. -/
def tierOperations : Array Lean.Name :=
  #[``Ix.Kernel.Admission.checkBytesTiered, ``Ix.Kernel.Admission.checkConstantsTiered]

/-- The typing tier's theorems (`IxCK/Kernel/Verify/Tier.lean`) and the tiered
entries' (`IxCK/Kernel/Admission/TierTheorems.lean`). -/
def tierRoots : Array Lean.Name :=
  #[``Ix.Kernel.Tier.checkTierC_typed, ``Ix.Kernel.Tier.checkDecls_closed,
    ``Ix.Kernel.Tier.checkDecls_checkTierC, ``Ix.Kernel.Admission.checkConstantsTiered_ok,
    ``Ix.Kernel.Admission.checkBytesTieredUsing_ok, ``Ix.Kernel.Admission.checkBytesTiered_ok,
    ``Ix.Kernel.Admission.checkBytesTiered_has_model, ``Ix.Kernel.Admission.checkBytesTiered_typed]

/-- The checks that admit user axioms (`Ix.Kernel.Cached.AxiomPolicy.allowUser`,
`IxCK/Kernel/Cached/Policy.lean`): the bytes, decoded-records and tiered
user-axiom entries, the policy-parameterised entries they are the environments
of, and the fold and the step a host's record-by-record driver runs. An accept
is conditional on the user axioms the entry lists. Their closure is frozen
apart, so the certified entries' closures are unchanged. -/
def userAxiomOperations : Array Lean.Name :=
  #[``Ix.Kernel.Admission.checkBytesWithUserAxioms, ``Ix.Kernel.Admission.checkConstantsWithUserAxioms,
    ``Ix.Kernel.Admission.checkBytesTieredUsingWithUserAxioms,
    ``Ix.Kernel.Admission.checkConstantsTieredWithUserAxioms,
    ``Ix.Kernel.Admission.checkBytesUnder, ``Ix.Kernel.Admission.checkConstantsUnder,
    ``Ix.Kernel.Admission.checkBytesTieredUsingUnder, ``Ix.Kernel.Admission.checkConstantsTieredUnder,
    ``Ix.Kernel.Cached.checkDeclsWithUserAxioms, ``Ix.Kernel.Cached.annotDeclStepWithUserAxioms]

/-- The theorems of the checks that admit user axioms: at `strict` the
policy-parameterised fold and entries are the certified ones; without user
axioms (T1) every policy's accept is the certified accept, and conversely the
certified fold accepts no user axiom (`checkDecls_iff_userAxioms`); hence the
model, and no proof of `False`, for such an accept. -/
def userAxiomRoots : Array Lean.Name :=
  #[``Ix.Kernel.Cached.checkDeclsUnder_strict, ``Ix.Kernel.Cached.checkDeclsUnder_eq_checkDecls,
    ``Ix.Kernel.Cached.checkDeclsWithUserAxioms_eq_checkDecls,
    ``Ix.Kernel.Cached.checkDecls_userAxioms_nil, ``Ix.Kernel.Cached.checkDecls_iff_userAxioms,
    ``Ix.Kernel.Cached.checkDeclsWithUserAxioms_sound,
    ``Ix.Kernel.Cached.no_proof_of_False_cached_userAxioms, ``Ix.Kernel.model_exists_of_no_user_axioms,
    ``Ix.Kernel.Admission.checkConstantsUnder_strict,
    ``Ix.Kernel.Admission.checkConstantsUnder_strict_of_nil,
    ``Ix.Kernel.Admission.checkConstantsWithUserAxioms_ok_iff,
    ``Ix.Kernel.Admission.checkBytesUnder_strict, ``Ix.Kernel.Admission.checkBytesUnder_strict_of_nil,
    ``Ix.Kernel.Admission.checkBytesWithUserAxioms_ok_iff,
    ``Ix.Kernel.Admission.checkBytesUnder_has_model_of_nil,
    ``Ix.Kernel.Admission.checkConstantsTieredUnder_strict,
    ``Ix.Kernel.Admission.checkConstantsTieredUnder_strict_of_nil,
    ``Ix.Kernel.Admission.checkBytesTieredUsingUnder_strict,
    ``Ix.Kernel.Admission.checkBytesTieredUsingUnder_strict_of_nil,
    ``Ix.Kernel.Admission.checkBytesTieredUsingWithUserAxioms_ok_iff]

/-- The certified entry's module, whose import closure is audited. -/
def publicModules : Array Lean.Name := #[`IxCK.Kernel.Admission]

/-- Module prefixes the kernel-side modules may use: Lean core (`Init` and
`Std`, which ships with the toolchain), the kernel `Ix.Kernel` (the checker
and Ix's Ixon boundary beside it), the pure address key and the pure Ixon
types. It fences the Ixon reader, the record store, the projection writer
and the pure Ixon types (below), and is the base of `importAllowlist`. `Std`
is admitted for its maps and their lemmas, which the kernel uses;
`Classical.choice` reaching kernel definitions through it is accepted, and
the axiom guards below record where. No `Lean` or `Batteries` module,
nothing else under `Ix`, and no `Blake3`, `LSpec`, `Cli`, or `lean4lean`
module may enter; `Lean` enters `Ix.Kernel` only at elaboration time
(`elaborationImports`). -/
def kernelImportAllowlist : Array Lean.Name :=
  #[`Init, `Std, `IxCK.Kernel, `IxCK.Address.Core, `IxCK.Ixon.Types]

/-- The modules under `Ix.Kernel` that the kernel-side modules may not use:
the certified entry, which runs the kernel and the byte stage beside it, and
the audits. -/
def kernelImportDenylist : Array Lean.Name := #[`IxCK.Kernel.Admission, `IxCK.Kernel.Audit]

/-- Module prefixes the certified import closure may use: the kernel-side
list (`kernelImportAllowlist`), plus exactly the modules of the entry's byte
stage, as the import closure of `Ix.Kernel.Admission` has them.
Each is pure Lean core and is audited on its own terms elsewhere:
* `Ix.Ixon.Codec`, `Ix.Ixon.Wire`, `Ix.Ixon.WireCheck`,
  `Ix.Ixon.Bounded.Constant`, `Ix.Ixon.Bounded.Universe`, `Ix.Ixon.Canonical`:
  the canonical per-record decoder and its readers (`Ixon.Audit`, whose
  `dataImports` is `Init` and these);
* `Ix.Kernel.Admission`: the certified entry, and `Ix.Kernel.Admission.Bytes`,
  the batch limits (`preflight`) and the decoding loop (`decodeRecords`)
  (`Ix.Kernel.Admission.Audit`).
Nothing else under `Ix.Ixon` (in particular no projection hashing,
`Ix.Address.Pure`, block order or proof module: `importDenylist` carves the
entry's theorem and audit modules out of `Ix.Kernel.Admission`) and still no
`Lean` outside the ruled elaboration-time edges. -/
def importAllowlist : Array Lean.Name :=
  kernelImportAllowlist ++ #[`IxCK.Ixon.Codec, `IxCK.Ixon.Wire, `IxCK.Ixon.WireCheck,
    `IxCK.Ixon.Bounded.Constant, `IxCK.Ixon.Bounded.Universe, `IxCK.Ixon.Canonical, `IxCK.Kernel.Admission]

/-- The modules under `importAllowlist`'s prefixes that the certified import
closure may not use: the entry's theorems and audit. -/
def importDenylist : Array Lean.Name :=
  #[`IxCK.Kernel.Admission.Theorems, `IxCK.Kernel.Admission.Bytes.Theorems, `IxCK.Kernel.Admission.Audit,
    `IxCK.Kernel.Admission.UserAxioms, `IxCK.Kernel.Audit]

/-- The proofs of the public theorems may additionally use the Ixon codec's
proof modules (`Ix.Ixon.Verify`, `Ix.Ixon.Bounded.Size`, with their Lean
proof tooling) and the theorem module itself. -/
def proofImportAllowlist : Array Lean.Name :=
  importAllowlist ++ #[`IxCK.Ixon.Bounded.Size, `IxCK.Ixon.Verify, `IxCK.Kernel.Admission.Theorems, `Lean]

/-- The kernel's elaboration-time imports:
`IxCK/Kernel/BasisGen.lean` (`public meta import Lean`) splices the
annotated basis and pins. Below these edges only Lean core, `Lean`, and
`Ix.Kernel` may appear. Upstream's pin generators and JSON pin dumps
(`PinGen*.lean`, `NatOpPins.lean`) are not carried here: the operations'
evidence comes with the role table, and the default table's from Ixon
(`IxCK/Kernel/Ixon/RoleData.lean`). -/
def elaborationImports : ElaborationImports where
  importers := #[`IxCK.Kernel.BasisGen]
  allowed := #[`Init, `Std, `Lean, `IxCK.Kernel]

/-- Modules whose execution replacements are inherited Lean runtime. -/
def runtimeAllowlist : Array Lean.Name := #[`Init, `Std]

/-- The ruled exceptions to the runtime audit (`docs/kernel.md`, "Trust
surface"). Each names exactly what it admits:
* the `@[computed_field]` overrides of the kernel's `Level` (`hashData`),
  `Expr` (`data`), `Name` (`hashData`) and `Key` (`hashData`);
* project `@[csimp]` replacements in `Ix.Kernel`, each only with a theorem
  on the standard axioms;
* the Ixon codec's two `@[csimp]` replacements (`IxCK/Ixon/Codec.lean`):
  `getTagN_eq_fast` and `putTagN_eq_fast`, the TagN reader and writer at a
  fixed flag width with their powers folded, again each only with a
  theorem on the standard axioms;
* `withPtrEq`, `withPtrAddr`, their `unsafe` implementations, and
  the pointer reads under them; and `isExclusiveUnsafe`, the reference-count
  read behind `withExclusive` (all `Init`, so already inherited);
* `Ix.Kernel.withExclusive`, `implemented_by` `Ix.Kernel.withExclusiveUnsafe`,
  whose type carries the obligation `k true = k false`;
* elaboration-time `meta` code in `BasisGen`
  (`unsafe evalTerm` wrappers paired by `implemented_by`), which compiled
  non-`meta` code cannot call.

No `partial` definition is admitted (the in-model generator's were, until
its walks became total).

No substitution is admitted on an assumption (`assumed` is empty): the
kernel's closures take their content hash as a parameter. -/
def runtimeRulings : RuntimeRulings where
  computedFieldTypes := #[`Ix.Kernel.Level, `Ix.Kernel.Expr, `Ix.Kernel.Name, `Ix.Kernel.Key]
  csimpModules := #[`IxCK.Kernel, `IxCK.Ixon.Codec]
  primitives := #[``withPtrEq, ``withPtrEqUnsafe, ``withPtrEqDecEq, ``withPtrAddr,
    ``withPtrAddrUnsafe, ``ptrEq, ``ptrAddrUnsafe, ``isExclusiveUnsafe]
  implementations := #[(`Ix.Kernel.withExclusive, `Ix.Kernel.withExclusiveUnsafe)]
  elaborationModules := #[`IxCK.Kernel.BasisGen]

/-- Assumed execution substitutions for authenticated root entries: **empty**
(`#[]`). With the `Ix 0.6` `64 B` `B2M16` cutover, `Address.admissionHash`
(`Ix/Address/Admission.lean`) executes pure Lean `Address.b2m16Pure` directly
with zero `@[implemented_by]` substitutions and zero foreign code. -/
def assumedSubstitutions : Array AssumedSubstitution := #[]

end Ix.Kernel.Audit

/-! ## The certified entry: the verified fold behind the Ixon reader

### Axiom boundaries

Every public, fidelity and executable root depends on exactly the three
standard axioms. The list guards below and `publicRoots`/`fidelityRoots`
name the same roots, so a missing root fails here. -/

run_cmd do
  let env ← Lean.getEnv
  for root in Ix.Kernel.Audit.publicRoots ++ Ix.Kernel.Audit.fidelityRoots ++
      Ix.Kernel.Audit.publicOperations ++ Ix.Kernel.Audit.kernelOperations ++
      Ix.Kernel.Audit.readerOperations do
    unless env.contains root do throwError m!"required root is missing: {root}"

#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesWith_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstants_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsWith_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_has_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesWith_has_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesWith_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_no_False_theorem [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesWith_no_False_theorem [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesWith_no_False_reference [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_resources [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesWith_resources [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_binding [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesWith_binding [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsAt_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.admitBinding_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.RoleTable.ofBytes_eq_some_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.RoleTable.ofBytes_toBytes [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.readStream_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.model_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.no_False_theorem_accepted [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_reading [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesWith_reading [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsWith_installed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.Installed.skels [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.Installed.singleton [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesWith_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_with [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstants_with [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Reader.readRecords_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Reader.readRecords_nodup [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.uniqueKeys_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.authenticate_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_authentic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesWith_authentic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Reader.readRecord_singleton [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Reader.StreamRead.singleton [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Reader.Ctx.keyAt_eq_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Reader.Ctx.memberKey_of_unbound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDecls_installs [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDecls_model_defn_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesWith [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsWith [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstants [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDecls [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Reader.readRecords [propext, Classical.choice, Quot.sound]

/-! ### The typing tier

The tier's guarantee, the fence and the tiered entries' theorems stand on the
same three axioms, and so do the tiered entries. -/

run_cmd do
  let env ← Lean.getEnv
  for root in Ix.Kernel.Audit.tierRoots ++ Ix.Kernel.Audit.tierOperations do
    unless env.contains root do throwError m!"required root is missing: {root}"

#guard_kernel_axioms Ix.Kernel.Tier.checkTierC_typed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Tier.checkDecls_closed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Tier.checkDecls_checkTierC [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsTiered_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesTieredUsing_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesTiered_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesTiered_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesTiered_typed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Tier.checkTierC [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesTiered [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsTiered [propext, Classical.choice, Quot.sound]

/-! ### The reference level

The executed fold refines the pure fold (`checkDecls_refines_ref`), at the
certified entry too (`Admission.checkBytes_refines_ref`); the pure checker is
monotone in its fuel and a reference accept determines its environment; and
per-block admission accepts exactly what the deferred fold accepts
(`checkDecls_ok_iff_PB`). A reference accept has a strong model, one
witness of the fold's invariant whose public model satisfies the value
clauses (`AcceptsRef.strongModel`, `AcceptsRef.model_values`), and so do
the executed fold and the certified entry. -/

#guard_kernel_axioms Ix.Kernel.checkDecl_mono [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsFrom_deterministic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.AcceptsRef.unique [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDecls_refines_ref [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_refines_ref [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDecls_ok_iff_PB [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.AcceptsRef.strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.AcceptsRef.model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.AcceptsRef.no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.StrongModel.rec_rhs [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDecls_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_model_values [propext, Classical.choice, Quot.sound]

/-! ### Checks that admit user axioms

The fold and the entries under an axiom policy (`AxiomPolicy`,
`IxCK/Kernel/Cached/Policy.lean`, `IxCK/Kernel/Admission/UserAxioms.lean`) and
their theorems (`IxCK/Kernel/Verify/Cached/PolicyC.lean`,
`IxCK/Kernel/Admission/UserAxioms{,/Model}.lean`) stand on the same three
axioms. `UserAxioms.lean` is a `module`, so that the host's compiled code can
use T1 (`checkBytesUnder_strict_of_nil` and its tiered form) to make the
certified entry's receipt from an accept that lists no user axiom; it is
denied to the certified import closure like the other theorem modules
(`importDenylist`, which also covers `UserAxioms.Model`). Their statements are
frozen below; their runtime closure is frozen with the others. -/

run_cmd do
  let env ← Lean.getEnv
  for root in Ix.Kernel.Audit.userAxiomRoots ++ Ix.Kernel.Audit.userAxiomOperations do
    unless env.contains root do throwError m!"required root is missing: {root}"

#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsUnder_strict [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsUnder_eq_checkDecls [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsWithUserAxioms_eq_checkDecls [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDecls_userAxioms_nil [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDecls_iff_userAxioms [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsWithUserAxioms_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.no_proof_of_False_cached_userAxioms [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.model_exists_of_no_user_axioms [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsUnder_strict [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsUnder_strict_of_nil [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsWithUserAxioms_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesUnder_strict [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesUnder_strict_of_nil [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesWithUserAxioms_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesUnder_has_model_of_nil [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsTieredUnder_strict [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsTieredUnder_strict_of_nil [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesTieredUsingUnder_strict [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesTieredUsingUnder_strict_of_nil [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesTieredUsingWithUserAxioms_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesWithUserAxioms [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsWithUserAxioms [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesTieredUsingWithUserAxioms [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsTieredWithUserAxioms [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesUnder [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsUnder [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesTieredUsingUnder [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkConstantsTieredUnder [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsWithUserAxioms [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.annotDeclStepWithUserAxioms [propext, Classical.choice, Quot.sound]

/-! ### Import and runtime closures

The entry's import closure stays inside `importAllowlist`, below the ruled
elaboration-time edges inside `elaborationImports.allowed`; the theorems'
closure inside `proofImportAllowlist`. The runtime closures are frozen with
the rulings they use: the fold (`checkDecls`, 3701 compiled functions) reaches
the kernel's computed-field overrides of `Level`, `Expr` and `Key` (17) and 25
proved project csimp rewrites; the reader (`readRecords`, `readStream`, 2361
compiled functions) reaches 21 computed-field overrides (adding `Name`'s) and 8
proved csimp rewrites (including the codec's TagN writer twin) and the prelude
check (`State.keepsPrelude`: the state's keys and the decidable equality of its
entries); the entry (`publicOperations`, 6900 compiled functions) and the tiered
entries (`tierOperations`, 7010 compiled functions) reach 21 computed-field
overrides and 28 proved csimp rewrites, adding the byte stage, the binding
section's admission, the committed default table and prelude and the codec's
TagN reader twin. -/

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith Ix.Kernel.Audit.publicModules Ix.Kernel.Audit.importAllowlist Ix.Kernel.Audit.elaborationImports Ix.Kernel.Audit.importDenylist

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith #[`IxCK.Kernel.Admission.Theorems] Ix.Kernel.Audit.proofImportAllowlist Ix.Kernel.Audit.elaborationImports

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith #[`IxCK.Kernel.Admission.UserAxioms] Ix.Kernel.Audit.proofImportAllowlist Ix.Kernel.Audit.elaborationImports

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith #[`IxCK.Kernel.Admission.UserAxioms.Model] Ix.Kernel.Audit.proofImportAllowlist Ix.Kernel.Audit.elaborationImports
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `IxCK.Kernel.Admission.UserAxioms.Model Ix.Kernel.Audit.importDenylist

-- The entry's byte stage is admitted; projection hashing, block order, the
-- codec proofs and `kernelImportAllowlist` are not widened.
#guard Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `IxCK.Ixon.Canonical Ix.Kernel.Audit.importDenylist
#guard Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `IxCK.Kernel.Admission Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `Ix.Ixon.Projection Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `Ix.Ixon.BlockOrder Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `IxCK.Ixon.Verify Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `IxCK.Kernel.Admission.Theorems Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `IxCK.Kernel.Admission.Bytes.Theorems Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `IxCK.Kernel.Admission.Audit Ix.Kernel.Audit.importDenylist
#guard Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `IxCK.Kernel.Admission.Bytes Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `Ix.Address.Pure Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `Lean.Data.Json Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.kernelImportAllowlist `IxCK.Ixon.Canonical Ix.Kernel.Audit.kernelImportDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.kernelImportAllowlist `IxCK.Kernel.Admission Ix.Kernel.Audit.kernelImportDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.kernelImportAllowlist `IxCK.Kernel.Admission.Bytes Ix.Kernel.Audit.kernelImportDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.kernelImportAllowlist `IxCK.Kernel.Audit.Roots Ix.Kernel.Audit.kernelImportDenylist
#guard Ix.Kernel.Audit.allowed Ix.Kernel.Audit.kernelImportAllowlist `IxCK.Kernel.Ixon.Reader Ix.Kernel.Audit.kernelImportDenylist

-- Matching `sorryAx` against its type at install (`installAnchorPin?`, specification
-- version 3) adds three: `sorryAxSpecTy` and its two closed terms. Externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Expanding the specification set from 59 to 103 roles adds 168 compiled
-- specification functions/closed terms and retires four, all in Roles.
-- The measured closure grows from 3499 to 3663; execution trust is unchanged.
-- Auditing `@[csimp]` replacements whose target was inlined into its caller
-- when scanning `val.getUsedConstants` records `Ix.Kernel.Cached.withChain_eq_impl`
-- (`@[inline] def withChainImpl`) in `Ix.Kernel.Cached` (23 -> 24 for raw kernel
-- entries, and 26 -> 27 in the public and tiered artifact entries below).
-- The indexed shape guard adds 14 compiled functions net and its proved
-- indShapeOk_eq_indShapeOkFast replacement. All other census fields are unchanged.
-- The decisions' `of_decide_eq_*` dependencies (`Role.deps` of `Nat.decEq`,
-- `Nat.decLe`, `Int.decEq`, `Int.decLe` and `String.decEq`) add 7 compiled functions
-- to this closure and to each entry closure below; execution trust is unchanged.
-- Specification version 5 (the compiler-trust roles: three inert axioms and two anchors)
-- adds 7 compiled functions: their specification terms, which `Role.spec` reaches. Execution
-- trust is unchanged.
-- The canonical rule's level link and the declines of rules that would not fire
-- (the nested shape, the native route's and the projection function's canonical major)
-- add 17 compiled functions to this closure and to each entry closure below.
-- Modes in records: the kernel's binder and let metadata carry the mode types, the reader
-- writes the default modes and keeps a let's nonDep, and the record decoder reads the section
-- nodes' modes, let headers, definition assertions and constructor field modes and checks
-- `Constant.modesCanonical`. From 3708 compiled functions to 3689; externs unchanged.
-- Transitive logical-body `scanLogical` walk in `Runtime.lean` catches 3 multi-hop inlined ruled `@[csimp]`s (26 -> 29).
-- Hardened `Runtime.lean` (`._at_` specialization resolution + target enqueueing) additionally surfaces all inlined ruled `@[computed_field]` `_override`s (`17 -> 29`) and `withExclusiveUnsafe` (`implemented_by 1`), with zero unruled findings.
-- Kernel hardening (memoised level walks, `Expr.hashW`, `Level.beqPtr`,
-- `Level.hasParamData`, `Level.isZero`, budgeted `Level.leqCoreB` / `FoldConfig`,
-- and the depth-limited byte/record reader) updates counts (refreshed in reconciliation).
-- Saturating Géran bounds (`Geran.sizeBoundAt`, `Geran.nzCondCountAt`, `Geran.withinBudget`)
-- add 1 compiled function net (`4746 -> 4747`); externs, unsafe, csimp and rulings unchanged.
-- Mode specialization (`@[specialize md]`), fast `Address`/`Key` equality (`addrBeqFast`,
-- `Key.beqPtr`, `Key.decEqFast`), and proved `CoreC`/`Installed` `@[csimp]` fast paths
-- (`coreKnotI_eq_fast`, `checkPending_eq_fast`, `checkPendingTasks_eq_fast`) update counts
-- with zero unruled findings.
-- Adding `IndCaps.{all, nparams, ctors}` adds 21 compiled functions; externs, unsafe, csimp and rulings unchanged.
-- Host cutover to the uniform checked inductive installer (`checkBlockS`/`checkShapelessS` on
-- `Cached.CheckerC` replacing the legacy native/modeled routes) updates counts (`5726 -> 6761`),
-- adds 1 inherited stdlib csimp (`10 -> 11`), and drops 3 ruled csimps (`44 -> 41`); externs,
-- `implemented_by`, `unsafe`, and `computed_field` counts are unchanged.
-- Combining cheap projections / official `is_def_eq_core` staging with the uniform checked
-- inductive installer updates compiled-function counts (`6754 -> 6800`) and retires 1 ruled csimp
-- (`defeqLoopI_eq_defeqLoopFast`: `41 -> 40`); externs, `implemented_by`, `unsafe`, and
-- `computed_field` counts are unchanged.
-- Mode specialization (`@[specialize mode md]` in `CheckerC`/`Reader`), RC-linear inductive
-- block install (`checkBlockS_eq_fast`), empty-level/atom short-circuits in `StateC`/`CoreC`,
-- and task-parallel `literalEdges_eq_fast` update counts with zero new externs or unruled findings.
/-- info: runtime closure of [Ix.Kernel.Cached.checkDecls]: 6366 compiled functions; inherited externs 81, implemented_by 0, unsafe 60, csimp 8; ruled computed_field 31, ctorIdx 19, implemented_by 1, csimp 40 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith Ix.Kernel.Audit.kernelOperations Ix.Kernel.Audit.runtimeAllowlist Ix.Kernel.Audit.runtimeRulings

-- Keeping the fallback's recursors off the input's blocks (`fallbackIndexed`, `indexedRecords`)
-- adds four compiled functions to each closure that reaches `contextOf`. Measured before
-- refreezing; externs, implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Declining an inductive read whose declarations repeat a name (`lowerInductive` over
-- `lowerInductiveDecls`) adds 15: the guard (`lowerInductive` and three closed terms of its
-- message), `firstRepeatedKey`, its step, a closed term, the fold and the hash set's
-- `contains` and `insertIfNew` specialised at them, `flatMapTR.go` at `lowerInductive`, and
-- `Declaration.names` with `ConstantInfo.name` (each with an arity-reduced form; the entry's
-- checker already reaches them). Measured against a walk that stops at the guard; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Leaving out of the index an input recursor filed under a block only the fallback supplies
-- (`inputIndexed`, in `indexedRecords`) adds 32: the predicate with its closures, and the
-- derived equality of `Ixon.Constant` and of the types it holds, which compares such a record
-- with the fallback's. Measured before refreezing; externs, implemented_by, unsafe, csimp and
-- all ruling counts are unchanged.
-- The expanded role/key metadata adds 76 compiled functions from Key.
-- Externs, replacements, unsafe declarations and all rulings are unchanged.
-- Specification version 5 adds 12 from Key (the five roles' cases of the role metadata).
-- Lifting the parameters of a nested occurrence's index arguments in the in-model generator
-- (`genNested`'s `fieldIdxAt` and `ctorIdxAt`) adds 2 compiled functions. Externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Reflexive fields, members behind definitions and erasing fields in the in-model generator
-- (`fieldKind`, `fieldNorm`, `substMembers`, `ihBinder`) and the reader's K check on a nested
-- block add 21 compiled functions. Externs, implemented_by, unsafe, csimp and all ruling
-- counts are unchanged.
-- Modes in records: the kernel's binder and let metadata carry the mode types, the reader
-- writes the default modes and keeps a let's nonDep, and the record decoder reads the section
-- nodes' modes, let headers, definition assertions and constructor field modes and checks
-- `Constant.modesCanonical`. From 2382 compiled functions to 2377; externs unchanged.
-- The reader's canonical natural-literal check (`Reader.canonicalNatural` in `ECx.natAt`)
-- takes it to 2383 functions and 90 inherited externs.
-- Indexing and lowering twin recursor records (`RecIndex.twins`, `readRecursor`, `lowerTwin`,
-- and `readRecord`'s twin `.recr` and `.muts` arms) add 24 compiled functions. Externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Transitive logical-body `scanLogical` walk in `Runtime.lean` catches 3 multi-hop inlined ruled `@[csimp]`s (8 -> 11).
-- Hardened `Runtime.lean` (`._at_` specialization resolution + target enqueueing) additionally surfaces all inlined ruled `@[computed_field]` `_override`s (`21 -> 29`) and `withExclusiveUnsafe` (`implemented_by 1`), with zero unruled findings.
-- Kernel hardening (`Level.hasParamData`, memoised level/expr helpers, and reader/codec updates) updates counts (refreshed in reconciliation).
-- Divide-and-conquer literal reading (`Reader.naturalOfList`) and saturating Géran bounds
-- move this closure from 2694 to 2698 compiled functions and add the inherited extern `Nat.shiftLeft`.
-- Direct-`ByteArray` `Nat` decoding and literal-blob memoization (`canonicalNatural_eq_fast`,
-- `natural_eq_fast`, `convExpr_eq_fast`, `MemberReader.mk'_eq_fast`, `readRecord_eq_fast`,
-- `readRecords_eq_fast`; IX-39) add 49 compiled functions (3 inherited csimps, 6 ruled csimps:
-- `14 -> 20`), with zero new externs and zero unruled findings.
-- DefAsserts extension byte (`getDefAssertsExt`, `DefAsserts.ofCodes?`) adds 2 compiled functions
-- (2747 -> 2749); externs, implemented_by, unsafe, csimp, and ruled counts unchanged.
-- Fast `Address`/`Key` equality (`addrBeqFast`, `Key.beqPtr`, `Key.decEqFast`) and
-- stream-reader interning (`InternCache`, `readRecordsBare_eq_fast`) update counts
-- with zero unruled findings.
-- Adding `IndCaps.{all, nparams, ctors}` adds 9 compiled functions; externs, unsafe, csimp and rulings unchanged.
-- Mode specialization (`@[specialize md]`) and task-parallel `literalEdges_eq_fast`
-- update counts with zero new externs or unruled findings.
/-- info: runtime closure of [Ix.Kernel.Reader.readRecords,
 Ix.Kernel.Admission.readStream]: 3226 compiled functions; inherited externs 89, implemented_by 0, unsafe 68, csimp 7; ruled computed_field 31, ctorIdx 24, implemented_by 1, csimp 23 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith Ix.Kernel.Audit.readerOperations Ix.Kernel.Audit.runtimeAllowlist Ix.Kernel.Audit.runtimeRulings

-- The committed fallback recursor guard adds seven compiled
-- functions to each entry closure. Measured before refreezing; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Declining an inductive read whose declarations repeat a name adds 11: the reader's 15 but
-- for `Declaration.names` and `ConstantInfo.name` (with their arity-reduced forms), which the
-- checker reaches already. Measured against a walk that stops at the guard; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Leaving out of the index an input recursor filed under a block only the fallback supplies
-- adds the reader's 32. Measured before refreezing; every other count is unchanged.
-- Specification version 3 adds four more: `iffFamily`, `nonemptyFamily`,
-- `sorryAxSpecTy` and its two closed terms enter; `Role.spec._closed_1` leaves.
-- The combined closure is measured; execution allowances are unchanged.
-- The 103-role specification and evidence add 811 compiled functions:
-- 495 from Roles, 208 from Key and 108 from RoleData; eight old functions
-- leave. Exact extern/unsafe/replacement/partial entry sets are unchanged.
-- Specification version 5 (the compiler-trust roles) adds 49 compiled functions, from
-- Roles, Key and RoleData. Execution-trust entries are unchanged.
-- The Ixon v5 binder-data section (its parser and the local canonical check the reader runs on
-- every record) adds 38 compiled functions, 9 of them to the stream reader. Execution-trust
-- entries are unchanged.
-- Lifting the parameters of a nested occurrence's index arguments in the in-model generator
-- (`genNested`'s `fieldIdxAt` and `ctorIdxAt`) adds 2 compiled functions. Externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Reflexive fields, members behind definitions and erasing fields in the in-model generator
-- (`fieldKind`, `fieldNorm`, `substMembers`, `ihBinder`) and the reader's K check on a nested
-- block add 21 compiled functions. Externs, implemented_by, unsafe, csimp and all ruling
-- counts are unchanged.
-- Modes in records: the kernel's binder and let metadata carry the mode types, the reader
-- writes the default modes and keeps a let's nonDep, and the record decoder reads the section
-- nodes' modes, let headers, definition assertions and constructor field modes and checks
-- `Constant.modesCanonical`. From 6987 compiled functions and 113 inherited externs to 7006 and 114.
-- The reader's canonical natural-literal check (`Reader.canonicalNatural` in `ECx.natAt`) adds 5.
-- Indexing and lowering twin recursor records (`RecIndex.twins`, `readRecursor`, `lowerTwin`)
-- add 24 compiled functions. Externs, implemented_by, unsafe, csimp and all ruling counts are
-- unchanged.
-- Transitive logical-body `scanLogical` walk in `Runtime.lean` catches 3 multi-hop inlined ruled `@[csimp]`s (29 -> 32).
-- Hardened `Runtime.lean` (`._at_` specialization resolution + target enqueueing) additionally surfaces all inlined ruled `@[computed_field]` `_override`s (`21 -> 29`) and `withExclusiveUnsafe` (`implemented_by 1`), with zero unruled findings.
-- Kernel hardening (depth scanner, memoised level/expr walks, `Level.hasParamData`,
-- `Level.isZero`, and raisable `Limits.levelBudget` / `Level.leqCoreB`) updates counts (refreshed in reconciliation).
-- Divide-and-conquer literal reading (`Reader.naturalOfList`) and saturating Géran bounds
-- add 4 compiled functions to this closure, the tiered one and the user-axiom one; other counts unchanged.
-- Tail-recursive `getTagN0ValuesFast` (`getTagN0Values_eq_fast` `@[csimp]`) adds 1 compiled function
-- and 1 ruled csimp (`42 -> 43`) to this closure, the tiered one, and the user-axiom one.
-- Direct-`ByteArray` `Nat` decoding and literal-blob memoization (`Reader.lean` `@[csimp]`s; IX-39)
-- add 31 compiled functions, 1 inherited csimp (`8 -> 9`), and 6 ruled csimps (`43 -> 49`) to this
-- closure, the tiered one, and the user-axiom one, with zero new externs and zero unruled findings.
-- DefAsserts extension byte (`putDefAssertsExt`/`getDefAssertsExt`/`DefAsserts.ofCodes?`)
-- adds 6 compiled functions to this closure, the tiered one, and the user-axiom one; other counts unchanged.
-- Mode specialization, fast `Address`/`Key` equality, stream-reader interning, and proved
-- `CoreC`/`Installed` `@[csimp]` fast paths update counts to this closure, the tiered one,
-- and the user-axiom one, with zero unruled findings.
-- Adding `IndCaps.{all, nparams, ctors}` adds 21 compiled functions to this closure, the tiered one, and the user-axiom one; other counts unchanged.
-- Host cutover to the uniform checked inductive installer (`checkBlockS`/`checkShapelessS`)
-- updates counts (`+1069` compiled functions, `+1` inherited stdlib csimp, `-1` ruled csimp)
-- across this closure, the tiered one, and the user-axiom one; externs, `implemented_by`,
-- `unsafe`, and `computed_field` counts are unchanged.
-- Combining cheap projections / official `is_def_eq_core` staging with the uniform checked
-- inductive installer updates compiled-function counts (`11254 -> 11313`) and retires 1 ruled csimp
-- (`54 -> 53`); externs, `implemented_by`, `unsafe`, and `computed_field` counts are unchanged.
-- Mode specialization (`CheckerC`/`Reader`), RC-linear `checkBlockS_eq_fast`, `StateC`/`CoreC`
-- short-circuits, and `literalEdges_eq_fast` update counts across this closure, the tiered one,
-- and the user-axiom one, with zero new externs and zero unruled findings.
/-- info: runtime closure of [Ix.Kernel.Admission.checkBytes,
 Ix.Kernel.Admission.checkBytesWith,
 Ix.Kernel.Admission.checkConstantsWith,
 Ix.Kernel.Admission.checkConstants]: 12329 compiled functions; inherited externs 121, implemented_by 0, unsafe 81, csimp 12; ruled computed_field 31, ctorIdx 37, implemented_by 1, csimp 53 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith Ix.Kernel.Audit.publicOperations Ix.Kernel.Audit.runtimeAllowlist Ix.Kernel.Audit.runtimeRulings

-- The tiered entries (the typing tier): the logical entry's
-- closure (5799, the four `publicOperations`) and 79 functions more: the
-- partition, the fence's test, the tier reader (`readTierRecord`, over the
-- reader's own member reader) and the tier fold (`checkTierC`, over the logical
-- fold's cached functions). No new extern, `unsafe` constant, csimp, `partial`
-- definition or ruling. Display annotations moved it from 5878 by the
-- entry's change (8 more, one more ruled csimp), and its failure display from
-- 5886: the entry's 30 and the closed terms of three of the tier's own message
-- sites (`Tier.blockShape`), each prose part holding the empty display (one
-- more ruled csimp). The reader's conversion to modules moved it from 5919 by
-- the entry's change (28 more; see the module docstring). The tier fold's
-- unsafe stage moved it from 5947, 15 functions in and 5 out, nothing new
-- to rule: the fold's split by kind (`blockC`, `opaqueC` with three closed
-- terms of its duplicate message, `sortC`, `axiomC`) and the staging
-- (`TierDecl.stage`, `indexed`, each with its arity-reduced form, `staged` and
-- its three `List.filter` specialisations); out went `checkDeclC`'s five
-- closed terms (the unsafe stage's "not implemented" decline). The tiered
-- Ixon entry's routing of unsafe records moved it from 5957, 14 in and 2
-- out: the partition's safety (`tierSafety?` and two closed terms; its
-- `Tier.Safety` test, `Tier.Safety.ctorIdx` and `instDecidableEqSafety`) and
-- the tier reader's unsafe opaque and axiom branches (`readTierRecord`: five
-- more closed terms, two lambdas with their boxed forms in for one out).
-- Testing non-recursive fields after the auxiliary rewrite in the in-model generator moved it from 5969 by the
-- entry's change (4 out; see the module docstring). Retiring the compiler-trust roles moved it from 5965 by the
-- entry's change (122 out; see the module docstring). The `.indDecl` shape
-- guard moved it from 5843 by the entry's change (44 in, one more csimp; see the module
-- docstring). The mutual modeller's reading of Lean's recursive fields moved it
-- from 5887 by the entry's change (9 more; see the module docstring). The
-- admission chain's conversion to modules (`Search`,
-- `Egress/Projection`, `Admission/Bytes`, `Admission`, `Admission/Tier`,
-- headers only) moved it from 6044, codegen only, as the reader's conversion
-- did: the partition's `HashSet` `insert` and `contains` are
-- specialised in the module (`Raw₀.insertIfNew`, `expand`, `expand.go`,
-- `AssocList.foldlM`, `AssocList.contains`, `Raw₀.contains` and the loop at
-- `partitionTier`), 7 in and 1 out (the loop's former specialisation), and
-- `wordC`, now public (an exposed body may not name a private declaration),
-- is the same 4 functions under its public name. Externs 113,
-- implemented_by 0, unsafe 26 and csimp 7 are unchanged.
-- Declining an inductive read whose declarations repeat a name moved it from 6099 by the
-- entry's change (11 in, the same functions; measured against a walk that stops at the guard).
-- Leaving out of the index an input recursor filed under a block only the fallback supplies
-- moved it from 6110 by the entry's change (32 in, the same functions).
-- Specification version 3 adds the entry's four more functions, measured
-- with the fallback-record guard. Execution allowances are unchanged.
-- The tiered closure has the same 811 additions and eight removals as the
-- logical entry above, with exactly the same execution-trust entries.
-- Specification version 5 adds the logical entry's 49.
-- Lifting the parameters of a nested occurrence's index arguments in the in-model generator
-- (`genNested`'s `fieldIdxAt` and `ctorIdxAt`) adds 2 compiled functions. Externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Reflexive fields, members behind definitions and erasing fields in the in-model generator
-- (`fieldKind`, `fieldNorm`, `substMembers`, `ihBinder`) and the reader's K check on a nested
-- block add 21 compiled functions. Externs, implemented_by, unsafe, csimp and all ruling
-- counts are unchanged.
-- Modes in records: the kernel's binder and let metadata carry the mode types, the reader
-- writes the default modes and keeps a let's nonDep, and the record decoder reads the section
-- nodes' modes, let headers, definition assertions and constructor field modes and checks
-- `Constant.modesCanonical`. From 7097 compiled functions and 113 inherited externs to 7116 and 114.
-- The reader's canonical natural-literal check (`Reader.canonicalNatural` in `ECx.natAt`) adds 5.
-- Indexing and lowering twin recursor records (`RecIndex.twins`, `readRecursor`, `lowerTwin`)
-- add 24 compiled functions. Externs, implemented_by, unsafe, csimp and all ruling counts are
-- unchanged.
-- Transitive logical-body `scanLogical` walk in `Runtime.lean` catches 3 multi-hop inlined ruled `@[csimp]`s (29 -> 32).
-- Hardened `Runtime.lean` (`._at_` specialization resolution + target enqueueing) additionally surfaces all inlined ruled `@[computed_field]` `_override`s (`21 -> 29`) and `withExclusiveUnsafe` (`implemented_by 1`), with zero unruled findings.
-- Kernel hardening (depth scanner, memoised level/expr walks, `Level.hasParamData`,
-- `Level.isZero`, and raisable `Limits.levelBudget` / `Level.leqCoreB`) updates counts (refreshed in reconciliation).
-- Direct-`ByteArray` `Nat` decoding and literal-blob memoization (`Reader.lean` `@[csimp]`s; IX-39)
-- add 31 compiled functions, 1 inherited csimp (`8 -> 9`), and 6 ruled csimps (`43 -> 49`).
-- DefAsserts extension byte adds 6 compiled functions (8491 -> 8497); other counts unchanged.
-- Mode specialization, fast `Address`/`Key` equality, stream-reader interning, and proved
-- `CoreC`/`Installed` `@[csimp]` fast paths update counts with zero unruled findings.
-- Adding `IndCaps.{all, nparams, ctors}` adds 21 compiled functions; other counts unchanged.
-- Host cutover to the uniform checked inductive installer (`10633 -> 11702`, inherited csimp
-- `14 -> 15`, ruled csimp `55 -> 54`); externs, `implemented_by`, `unsafe`, and `computed_field`
-- counts are unchanged.
-- Combining cheap projections / official `is_def_eq_core` staging with the uniform checked
-- inductive installer updates compiled-function counts (`11695 -> 11763`) and retires 1 ruled csimp
-- (`54 -> 53`); externs, `implemented_by`, `unsafe`, and `computed_field` counts are unchanged.
-- Mode specialization (`CheckerC`/`Reader`), RC-linear `checkBlockS_eq_fast`, `StateC`/`CoreC`
-- short-circuits, and `literalEdges_eq_fast` update counts with zero new externs or unruled findings.
/-- info: runtime closure of [Ix.Kernel.Admission.checkBytesTiered,
 Ix.Kernel.Admission.checkConstantsTiered]: 12779 compiled functions; inherited externs 121, implemented_by 0, unsafe 82, csimp 12; ruled computed_field 31, ctorIdx 38, implemented_by 1, csimp 53 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith Ix.Kernel.Audit.tierOperations Ix.Kernel.Audit.runtimeAllowlist Ix.Kernel.Audit.runtimeRulings

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith #[`IxCK.Kernel.Admission.Tier] Ix.Kernel.Audit.importAllowlist Ix.Kernel.Audit.elaborationImports Ix.Kernel.Audit.importDenylist

-- The checks that admit user axioms (`userAxiomOperations`, `AxiomPolicy.allowUser`): the
-- logical and tiered entries' closures with the fold under a policy (`Cached.checkDeclsUnder`,
-- the axiom arm `checkAxiomDeclC` with the user arm's refusal of an axiom role's
-- specification, `axiomRolePins`, `axiomRoleSpecHit?`), the table's admission under the
-- policy (`admitAxiomPolicy`) and the listed user axioms (`preparedUserAxioms`). Frozen apart:
-- the certified closures above do not reach them. Measured at 6723 compiled functions, fewer
-- than the tiered entries' 7010 because none of these reaches the committed default table and
-- prelude (each takes its prelude or table as an argument); inherited externs 112, and the
-- same rulings admit it with the same unsafe, csimp and ruled counts.
-- Specification version 5 (the compiler-trust roles) moved it from 6683 by 49.
-- The Ixon v5 binder-data section (its parser and local canonical check) moved it by 38.
-- Lifting the parameters of a nested occurrence's index arguments in the in-model generator
-- (`genNested`'s `fieldIdxAt` and `ctorIdxAt`) adds 2 compiled functions. Externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Reflexive fields, members behind definitions and erasing fields in the in-model generator
-- (`fieldKind`, `fieldNorm`, `substMembers`, `ihBinder`) and the reader's K check on a nested
-- block add 21 compiled functions. Externs, implemented_by, unsafe, csimp and all ruling
-- counts are unchanged.
-- Modes in records: the kernel's binder and let metadata carry the mode types, the reader
-- writes the default modes and keeps a let's nonDep, and the record decoder reads the section
-- nodes' modes, let headers, definition assertions and constructor field modes and checks
-- `Constant.modesCanonical`. From 6810 compiled functions and 112 inherited externs to 6829 and 113.
-- The reader's canonical natural-literal check (`Reader.canonicalNatural` in `ECx.natAt`) adds 5.
-- Indexing and lowering twin recursor records (`RecIndex.twins`, `readRecursor`, `lowerTwin`)
-- add 24 compiled functions. Externs, implemented_by, unsafe, csimp and all ruling counts are
-- unchanged.
-- Transitive logical-body `scanLogical` walk in `Runtime.lean` catches 3 multi-hop inlined ruled `@[csimp]`s (29 -> 32).
-- Hardened `Runtime.lean` (`._at_` specialization resolution + target enqueueing) additionally surfaces all inlined ruled `@[computed_field]` `_override`s (`21 -> 29`) and `withExclusiveUnsafe` (`implemented_by 1`), with zero unruled findings.
-- Kernel hardening (depth scanner, memoised level/expr walks, `Level.hasParamData`,
-- `Level.isZero`, and raisable `Limits.levelBudget` / `Level.leqCoreB`) updates counts (refreshed in reconciliation).
-- Direct-`ByteArray` `Nat` decoding and literal-blob memoization (`Reader.lean` `@[csimp]`s; IX-39)
-- add 31 compiled functions, 1 inherited csimp (`8 -> 9`), and 6 ruled csimps (`43 -> 49`).
-- DefAsserts extension byte adds 6 compiled functions (8222 -> 8228); other counts unchanged.
-- Mode specialization, fast `Address`/`Key` equality, stream-reader interning, and proved
-- `CoreC`/`Installed` `@[csimp]` fast paths update counts with zero unruled findings.
-- Adding `IndCaps.{all, nparams, ctors}` adds 21 compiled functions; other counts unchanged.
-- Host cutover to the uniform checked inductive installer (`9660 -> 10729`, inherited csimp
-- `12 -> 13`, ruled csimp `55 -> 54`); externs, `implemented_by`, `unsafe`, and `computed_field`
-- counts are unchanged.
-- Combining cheap projections / official `is_def_eq_core` staging with the uniform checked
-- inductive installer updates compiled-function counts (`10722 -> 10777`) and retires 1 ruled csimp
-- (`54 -> 53`); externs, `implemented_by`, `unsafe`, and `computed_field` counts are unchanged.
-- Mode specialization (`CheckerC`/`Reader`), RC-linear `checkBlockS_eq_fast`, `StateC`/`CoreC`
-- short-circuits, and `literalEdges_eq_fast` update counts with zero new externs or unruled findings.
/-- info: runtime closure of [Ix.Kernel.Admission.checkBytesWithUserAxioms,
 Ix.Kernel.Admission.checkConstantsWithUserAxioms,
 Ix.Kernel.Admission.checkBytesTieredUsingWithUserAxioms,
 Ix.Kernel.Admission.checkConstantsTieredWithUserAxioms,
 Ix.Kernel.Admission.checkBytesUnder,
 Ix.Kernel.Admission.checkConstantsUnder,
 Ix.Kernel.Admission.checkBytesTieredUsingUnder,
 Ix.Kernel.Admission.checkConstantsTieredUnder,
 Ix.Kernel.Cached.checkDeclsWithUserAxioms,
 Ix.Kernel.Cached.annotDeclStepWithUserAxioms]: 10988 compiled functions; inherited externs 120, implemented_by 0, unsafe 82, csimp 10; ruled computed_field 31, ctorIdx 38, implemented_by 1, csimp 53 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith Ix.Kernel.Audit.userAxiomOperations Ix.Kernel.Audit.runtimeAllowlist Ix.Kernel.Audit.runtimeRulings

-- Without the rulings the entry's closure fails: they are what admits it.
/-- error: project-level execution replacements reached from [Ix.Kernel.Cached.checkDecls] -/
#guard_msgs (substring := true) in
run_cmd Ix.Kernel.Audit.checkRuntime Ix.Kernel.Audit.kernelOperations Ix.Kernel.Audit.runtimeAllowlist

/-! ### Frozen statements -/

/-- info: Ix.Kernel.Admission.checkBytes_has_model : ∀ (V : Type u_1) [inst : Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
  {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
  {blobs : Ix.Kernel.Ingress.Blobs} {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
  {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    Nonempty (Ix.Kernel.Model V env) -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_has_model

/-- info: Ix.Kernel.Admission.checkBytesWith_has_model : ∀ (V : Type u_1) [inst : Ix.Kernel.SetTheory V]
  {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {pre : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon} {limits : Ix.Kernel.Admission.Limits}
  {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env →
    Nonempty (Ix.Kernel.Model V env) -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesWith_has_model

/-- info: Ix.Kernel.Admission.checkBytes_has_model_values : ∀ (V : Type u_1) [inst : Ix.Kernel.SetTheory V]
  {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits}
  {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    ∃ M,
      ∀ (cv : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon) (value : Ix.Kernel.Expr Ix.Kernel.Mode.anon)
        (hint' : Ix.Kernel.ReducibilityHint),
        Ix.Kernel.ConstantInfo.defnInfo cv value hint' ∈ env.consts →
          ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
            Ix.Kernel.Denotes M.cval env φ ρ value (M.cval cv.name φ) -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_has_model_values

/-- info: Ix.Kernel.Admission.checkBytes_no_proof_of_False : ∀ (V : Type u_1) [Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
  {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
  {blobs : Ix.Kernel.Ingress.Blobs} {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
  {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    ∀ (ci : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon),
      ci ∈ env.consts → ci.toConstantVal.type = Ix.Kernel.Expr.const (Ix.Kernel.roleKey Ix.Kernel.Role.false) [] → False -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_no_proof_of_False

/-- info: Ix.Kernel.Admission.checkBytesWith_no_False_theorem : ∀ (V : Type u_1) [Ix.Kernel.SetTheory V]
  {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {pre : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon} {limits : Ix.Kernel.Admission.Limits}
  {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env →
    ∀ {t : Ix.Kernel.RoleTable},
      Ix.Kernel.Admission.admitBinding hash binding = Except.ok t →
        ∀ {constants : List (Address × Ixon.Constant)},
          Ix.Kernel.Admission.RecordsRead limits records constants →
            ∀ {owner : Address} {c : Ixon.Constant} {d : Ixon.Definition},
              (owner, c) ∈ constants →
                c.info = Ixon.ConstantInfo.defn d →
                  d.kind = Ix.DefKind.thm →
                    (Ix.Kernel.Reader.definitionReader
                              (Ix.Kernel.Admission.streamContext hash t pre constants blobs hint) owner c d).read
                          d.typ =
                        Except.ok (Ix.Kernel.Expr.const (Ix.Kernel.roleKey Ix.Kernel.Role.false) []) →
                      False -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesWith_no_False_theorem

/-- info: @Ix.Kernel.Admission.checkBytes_reading : ∀ {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    ∃ t pre,
      Ix.Kernel.Admission.admitBinding hash binding = Except.ok t ∧
        Ix.Kernel.Reader.preludeFor t = Except.ok pre ∧
          Ix.Kernel.Admission.WithinBatch limits records blobs ∧
            Ix.Kernel.Admission.UniqueKeys records blobs ∧
              Ix.Kernel.Admission.Authentic hash records blobs ∧
                ∃ constants,
                  Ix.Kernel.Admission.BindingAdmitted hash binding t ∧
                    Ix.Kernel.Admission.RecordsRead limits records constants ∧
                      Ix.Kernel.Admission.Hashed hash constants ∧
                        Ix.Kernel.Admission.Installed hash t pre constants blobs hint env -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_reading

/-- info: @Ix.Kernel.Admission.checkBytes_authentic : ∀ {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    Ix.Kernel.Admission.Authentic hash records blobs ∧ hash binding.bytes = binding.address -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_authentic

/-- info: @Ix.Kernel.Admission.checkBytesWith_reading : ∀ {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {pre : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon} {limits : Ix.Kernel.Admission.Limits}
  {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env →
    Ix.Kernel.Admission.WithinBatch limits records blobs ∧
      Ix.Kernel.Admission.UniqueKeys records blobs ∧
        Ix.Kernel.Admission.Authentic hash records blobs ∧
          ∃ t constants,
            Ix.Kernel.Admission.BindingAdmitted hash binding t ∧
              Ix.Kernel.Admission.RecordsRead limits records constants ∧
                Ix.Kernel.Admission.Hashed hash constants ∧
                  Ix.Kernel.Admission.Installed hash t pre constants blobs hint env -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesWith_reading

/-- info: Ix.Kernel.Admission.uniqueKeys_ok_iff : ∀ (records : Ix.Kernel.Admission.Records)
  (blobs : Ix.Kernel.Ingress.Blobs),
  Ix.Kernel.Admission.uniqueKeys records blobs = Except.ok () ↔ Ix.Kernel.Admission.UniqueKeys records blobs -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.uniqueKeys_ok_iff

/-- info: Ix.Kernel.Admission.authenticate_ok_iff : ∀ (hash : ByteArray → Address) (records : Ix.Kernel.Admission.Records)
  (blobs : Ix.Kernel.Ingress.Blobs),
  Ix.Kernel.Admission.authenticate hash records blobs = Except.ok () ↔ Ix.Kernel.Admission.Authentic hash records blobs -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.authenticate_ok_iff

-- What authentication states, for the bytes and for the decoded records.
/-- info: def Ix.Kernel.Admission.Authentic : (ByteArray → Address) →
  Ix.Kernel.Admission.Records → Ix.Kernel.Ingress.Blobs → Prop :=
fun hash records blobs =>
  (∀ (entry : Address × ByteArray), entry ∈ records → entry.fst = hash entry.snd) ∧
    ∀ (entry : Address × ByteArray), entry ∈ blobs → entry.fst = hash entry.snd -/
#guard_msgs (whitespace := lax) in
#print Ix.Kernel.Admission.Authentic

/-- info: def Ix.Kernel.Admission.Hashed : (ByteArray → Address) → Ix.Kernel.Ingress.Constants → Prop :=
fun hash constants =>
  ∀ (entry : Address × Ixon.Constant), entry ∈ constants → entry.fst = hash (Ixon.serConstant entry.snd) -/
#guard_msgs (whitespace := lax) in
#print Ix.Kernel.Admission.Hashed

/-- info: @Ix.Kernel.Reader.readRecords_nodup : ∀ {md : Ix.Kernel.Mode} {cx : Ix.Kernel.Reader.Ctx md}
  {st st' : Ix.Kernel.Reader.State md} {records : Array (Address × Ixon.Constant)}
  {out : Array (Ix.Kernel.Reader.CDecl md)},
  Ix.Kernel.Reader.readRecords cx st records = Except.ok (st', out) → (List.map Prod.fst records.toList).Nodup -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Reader.readRecords_nodup

/-- info: @Ix.Kernel.Admission.Installed.singleton : ∀ {hash : ByteArray → Address} {t : Ix.Kernel.RoleTable}
  {pre : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon} {constants : List (Address × Ixon.Constant)}
  {blobs : Ix.Kernel.Ingress.Blobs} {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
  {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.Installed hash t pre constants blobs hint env →
    ∀ {owner : Address} {c : Ixon.Constant},
      (owner, c) ∈ constants →
        Ix.Kernel.Reader.isSingleton c.info = true →
          ∃ st decl ev ds cfg,
            Ix.Kernel.Reader.SingletonRead (Ix.Kernel.Admission.streamContext hash t pre constants blobs hint) st owner
                c decl ∧
              decl ∈ ds ∧
                Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds cfg = Except.ok env ∧
                  ∀ (s : Ix.Kernel.Cached.InstallSkel Ix.Kernel.Mode.anon),
                    Ix.Kernel.Cached.declSkel decl = some s → ∃ ci, ci ∈ env.consts ∧ Ix.Kernel.Cached.ciSkel ci = s -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.Installed.singleton

/-- info: @Ix.Kernel.Admission.checkBytes_resources : ∀ {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    ∃ constants,
      Ix.Kernel.Admission.RecordsRead limits records constants ∧
        Ix.Kernel.Admission.resourceUnits constants ≤
          2 * limits.maxTotalBytes + limits.maxRecords * limits.maxRecordUnivNodes -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_resources

/-- info: @Ix.Kernel.Admission.checkBytes_binding : ∀ {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    ∃ t, Ix.Kernel.Admission.BindingAdmitted hash binding t -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_binding

/-- info: Ix.Kernel.Admission.admitBinding_ok_iff : ∀ (hash : ByteArray → Address) (b : Ix.Kernel.Admission.Binding)
  (t : Ix.Kernel.RoleTable),
  Ix.Kernel.Admission.admitBinding hash b = Except.ok t ↔ Ix.Kernel.Admission.BindingAdmitted hash b t -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.admitBinding_ok_iff

/-- info: structure Ix.Kernel.Admission.BindingAdmitted (hash : ByteArray → Address) (b : Ix.Kernel.Admission.Binding)
  (t : Ix.Kernel.RoleTable) : Prop
number of parameters: 3
fields:
  Ix.Kernel.Admission.BindingAdmitted.authentic : hash b.bytes = b.address
  Ix.Kernel.Admission.BindingAdmitted.canonical : t.wireWF = true ∧ t.toBytes = b.bytes
  Ix.Kernel.Admission.BindingAdmitted.wellFormed : t.check = Except.ok ()
constructor:
  Ix.Kernel.Admission.BindingAdmitted.mk {hash : ByteArray → Address} {b : Ix.Kernel.Admission.Binding}
    {t : Ix.Kernel.RoleTable} (authentic : hash b.bytes = b.address) (canonical : t.wireWF = true ∧ t.toBytes = b.bytes)
    (wellFormed : t.check = Except.ok ()) : Ix.Kernel.Admission.BindingAdmitted hash b t -/
#guard_msgs (whitespace := lax) in
#print Ix.Kernel.Admission.BindingAdmitted

/-- info: Ix.Kernel.RoleTable.ofBytes_eq_some_iff : ∀ (bytes : ByteArray) (t : Ix.Kernel.RoleTable),
  Ix.Kernel.RoleTable.ofBytes bytes = some t ↔ t.wireWF = true ∧ t.toBytes = bytes -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.RoleTable.ofBytes_eq_some_iff

/-- info: @Ix.Kernel.Reader.Ctx.keyAt_eq_ok : ∀ {md : Ix.Kernel.Mode} {cx : Ix.Kernel.Reader.Ctx md} {a : Address}
  {k : Ix.Kernel.Reader.CName md}, cx.keyAt a = Except.ok k ↔ Ix.Kernel.Reader.keyOfAddress cx.store cx.roles a = some k -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Reader.Ctx.keyAt_eq_ok

/-- info: @Ix.Kernel.Reader.Ctx.memberKey_of_unbound : ∀ {md : Ix.Kernel.Mode} {cx : Ix.Kernel.Reader.Ctx md}
  {r : Ix.Kernel.ConstRef Address} {a : Address} {k : Ix.Kernel.Reader.CName md},
  cx.roles.names[r]? = none →
    cx.keys.address[r]? = some a →
      cx.memberKey r = Except.ok k →
        Ix.Kernel.Reader.resolve cx.store a = some r ∧ ∃ i, md.addressId? a = some i ∧ k = Ix.Kernel.Key.id i -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Reader.Ctx.memberKey_of_unbound

/-- info: @Ix.Kernel.model_exists : ∀ {md : Ix.Kernel.Mode} (V : Type u_1) [inst : Ix.Kernel.SetTheory V]
  (ev : Ix.Kernel.Evidences md) (ds : Array (Ix.Kernel.Declaration md)) (env : Ix.Kernel.Env md),
  Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds = Except.ok env → Nonempty (Ix.Kernel.Model V env) -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.model_exists

/-! ### Frozen statements: the checks that admit user axioms

The entries' signatures, the bytes and tiered Ixon entries at `strict`, T1 at
the fold and at the bytes and tiered entries, the converse, and the model
without user axioms. -/

/-- info: @Ix.Kernel.Admission.checkBytesWithUserAxioms : (ByteArray → Address) →
  Ix.Kernel.Admission.Binding →
    Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon →
      Ix.Kernel.Admission.Limits →
        Ix.Kernel.Admission.Records →
          Ix.Kernel.Ingress.Blobs →
            (optParam (Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint) fun x => none) →
              Except Ix.Kernel.Admission.Error (Ix.Kernel.Env Ix.Kernel.Mode.anon) -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesWithUserAxioms

/-- info: @Ix.Kernel.Admission.checkConstantsWithUserAxioms : (ByteArray → Address) →
  Ix.Kernel.RoleTable →
    Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon →
      List (Address × Ixon.Constant) →
        Ix.Kernel.Ingress.Blobs →
          (optParam (Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint) fun x => none) →
            Except Ix.Kernel.Admission.Error (Ix.Kernel.Env Ix.Kernel.Mode.anon) -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkConstantsWithUserAxioms

/-- info: @Ix.Kernel.Admission.checkBytesTieredUsingWithUserAxioms : (Ix.Kernel.RoleTable →
    Except String (Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon)) →
  (ByteArray → Address) →
    Ix.Kernel.Admission.Binding →
      Ix.Kernel.Admission.Limits →
        Ix.Kernel.Admission.Records →
          Ix.Kernel.Ingress.Blobs →
            (optParam (Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint) fun x => none) →
              Except Ix.Kernel.Admission.TierError
                (Ix.Kernel.Env Ix.Kernel.Mode.anon × List (Ix.Kernel.Tier.TierConst Ix.Kernel.Mode.anon)) -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesTieredUsingWithUserAxioms

/-- info: @Ix.Kernel.Admission.checkBytesUnder : Ix.Kernel.Cached.AxiomPolicy →
  (ByteArray → Address) →
    Ix.Kernel.Admission.Binding →
      Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon →
        Ix.Kernel.Admission.Limits →
          Ix.Kernel.Admission.Records →
            Ix.Kernel.Ingress.Blobs →
              (optParam (Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint) fun x => none) →
                Except Ix.Kernel.Admission.Error
                  (Ix.Kernel.Env Ix.Kernel.Mode.anon × List (Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon)) -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesUnder

/-- info: Ix.Kernel.Admission.admitAxiomPolicy : Ix.Kernel.Cached.AxiomPolicy →
  Ix.Kernel.RoleTable → Except Ix.Kernel.Admission.Error Unit -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.admitAxiomPolicy

/-- info: Ix.Kernel.Cached.checkDeclsUnder_eq_checkDecls : ∀ (mode : Ix.Kernel.CheckMode) {md : Ix.Kernel.Mode}
  (policy : Ix.Kernel.Cached.AxiomPolicy) (ev : Ix.Kernel.Evidences md) (ds : Array (Ix.Kernel.Declaration md)),
  Ix.Kernel.userAxiomsOfDecls ds.toList = [] →
    Ix.Kernel.Cached.checkDeclsUnder mode policy ev ds = Ix.Kernel.Cached.checkDecls mode ev ds -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Cached.checkDeclsUnder_eq_checkDecls

/-- info: @Ix.Kernel.Cached.checkDecls_iff_userAxioms : ∀ {md : Ix.Kernel.Mode} {ev : Ix.Kernel.Evidences md}
  (mode : Ix.Kernel.CheckMode) (ds : Array (Ix.Kernel.Declaration md)) (env : Ix.Kernel.Env md),
  Ix.Kernel.Cached.checkDecls mode ev ds = Except.ok env ↔
    Ix.Kernel.Cached.checkDeclsWithUserAxioms mode ev ds = Except.ok env ∧ Ix.Kernel.userAxiomsOfDecls ds.toList = [] -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Cached.checkDecls_iff_userAxioms

/-- info: Ix.Kernel.Admission.checkBytesUnder_strict : ∀ (hash : ByteArray → Address) (binding : Ix.Kernel.Admission.Binding)
  (pre : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon) (limits : Ix.Kernel.Admission.Limits)
  (records : Ix.Kernel.Admission.Records) (blobs : Ix.Kernel.Ingress.Blobs)
  (hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint),
  Prod.fst <$>
      Ix.Kernel.Admission.checkBytesUnder Ix.Kernel.Cached.AxiomPolicy.strict hash binding pre limits records blobs
        hint =
    Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesUnder_strict

/-- info: @Ix.Kernel.Admission.checkBytesUnder_strict_of_nil : ∀ {policy : Ix.Kernel.Cached.AxiomPolicy}
  {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {pre : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon} {limits : Ix.Kernel.Admission.Limits}
  {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytesUnder policy hash binding pre limits records blobs hint = Except.ok (env, []) →
    Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesUnder_strict_of_nil

/-- info: Ix.Kernel.Admission.checkBytesTieredUsingUnder_strict : ∀
  (prelude : Ix.Kernel.RoleTable → Except String (Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon))
  (hash : ByteArray → Address) (binding : Ix.Kernel.Admission.Binding) (limits : Ix.Kernel.Admission.Limits)
  (records : Ix.Kernel.Admission.Records) (blobs : Ix.Kernel.Ingress.Blobs)
  (hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint),
  Prod.fst <$>
      Ix.Kernel.Admission.checkBytesTieredUsingUnder Ix.Kernel.Cached.AxiomPolicy.strict prelude hash binding limits
        records blobs hint =
    Ix.Kernel.Admission.checkBytesTieredUsing prelude hash binding limits records blobs hint -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesTieredUsingUnder_strict

/-- info: @Ix.Kernel.Admission.checkBytesTieredUsingUnder_strict_of_nil : ∀ {policy : Ix.Kernel.Cached.AxiomPolicy}
  {prelude : Ix.Kernel.RoleTable → Except String (Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon)}
  {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits}
  {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
  {r : Ix.Kernel.Env Ix.Kernel.Mode.anon × List (Ix.Kernel.Tier.TierConst Ix.Kernel.Mode.anon)},
  Ix.Kernel.Admission.checkBytesTieredUsingUnder policy prelude hash binding limits records blobs hint =
      Except.ok (r, []) →
    Ix.Kernel.Admission.checkBytesTieredUsing prelude hash binding limits records blobs hint = Except.ok r -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesTieredUsingUnder_strict_of_nil

/-- info: @Ix.Kernel.model_exists_of_no_user_axioms : ∀ {md : Ix.Kernel.Mode} (V : Type u_1)
  [inst : Ix.Kernel.SetTheory V] (ev : Ix.Kernel.Evidences md) (ds : Array (Ix.Kernel.Declaration md))
  (env : Ix.Kernel.Env md),
  Ix.Kernel.Cached.checkDeclsWithUserAxioms Ix.Kernel.CheckMode.verified ev ds = Except.ok env →
    Ix.Kernel.userAxiomsOfDecls ds.toList = [] → Nonempty (Ix.Kernel.Model V env) -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.model_exists_of_no_user_axioms

/-! ## The kernel-side modules and the import allowlists

The `Ix.Kernel` umbrella (the kernel-side boundary, including the committed
pin table and prelude, which read records through the canonical decoder)
stays inside `importAllowlist`; the Ixon reader, the record store, the
projection writer, bounded search outcomes and the pure Ixon types stay
inside `kernelImportAllowlist`. The allowlists admit `Std` and `Ix.Kernel`,
and `Lean` only below the ruled elaboration-time imports. -/

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith #[`IxCK.Kernel] Ix.Kernel.Audit.importAllowlist Ix.Kernel.Audit.elaborationImports Ix.Kernel.Audit.importDenylist

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith #[`IxCK.Kernel.Ixon.Reader, `IxCK.Kernel.Ixon.ReaderSpec,
  `IxCK.Kernel.Ingress.Records, `IxCK.Kernel.Egress.Projection, `IxCK.Kernel.Search, `IxCK.Kernel.Ref,
  `IxCK.Ixon.Types] Ix.Kernel.Audit.kernelImportAllowlist Ix.Kernel.Audit.elaborationImports Ix.Kernel.Audit.kernelImportDenylist

-- `Std` is admitted; the compiler frontend and third-party libraries are not.
#guard Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `Std.Data.TreeMap Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `Lean.Elab.Command Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `Batteries.Data.RBMap Ix.Kernel.Audit.importDenylist
-- `Ix.Kernel` is admitted; `Lean` only below the ruled elaboration-time imports.
#guard Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `IxCK.Kernel.Core Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `Lean.Elab.Term Ix.Kernel.Audit.importDenylist
#guard Ix.Kernel.Audit.allowed Ix.Kernel.Audit.elaborationImports.allowed `Lean.Elab.Term
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.elaborationImports.importers `IxCK.Kernel.Core
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.elaborationImports.allowed `Ix.Tc
