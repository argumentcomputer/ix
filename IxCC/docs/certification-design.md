# Certification: grounding IxCC in Ixon and IxCK

Written 2026-11-09; reworked 2026-11-10 around the goal of
[end-to-end certification](end-to-end.md) for the x86 and Aiur back ends,
grounded in Ixon and the certified kernel IxCK, and on 2026-11-10 again
around the owner's architecture, in which kernel acceptance and the image's
faithfulness are premises discharged by other proofs; and on 2026-11-11
around what the certified IxVM work's typing claims actually conclude: the
first premise is now the existence of a model, with laws, of the closure of
the target and the table's theorems, not acceptance of an artifact
([the restatement](#the-restatement-of-2026-11-11)). **Status:** the spine
below (SP-0 to SP-2, SP-A, SP-N) is **planned**; its adequacy core is
research-grade. SP-A's typing-transport question is answered: the model gives
no typing for subterms, so typing derivations become part of the second
premise. CD1 is partly done and its remaining clauses become the faithfulness
premise; CD2 is planned, off the critical path for grounding; CD3 is
planned, demoted to a separate product; CD4 *is* the spine's adequacy work.
The [roadmap](roadmap.md#plan) schedules the items; the
[compile boundary](compile-boundary.md) records what the current theorems
cover.

## What is proved today

`Recheck.sound` ([`Recheck/Proof/Soundness.lean`](../IxCC/Recheck/Proof/Soundness.lean))
and its relatives (`Recheck.RcReplay.sound`, `Recheck.compileHints_sound`, the
`CompileClaim.verify*_sound` family, `verifyRing0Sip_sound`) say: if the linked
object returns `w` on a root and `Nat` arguments, then either the checked
source program `a.src` evaluates under SrcEval to a value whose view is `w`,
or that source *goes wrong* (`Front.GoesWrong`: it gets stuck, traps, or
returns a value the root's view rejects); a source that does not go wrong
gives an object that does not; a diverging source gives an object that
diverges or fails for a resource. At claim roots the root-shape corollaries
(`verifyBytes_{immortal,zeroRc}_rootShape`,
[`Recheck/Proof/RootShape.lean`](../IxCC/Recheck/Proof/RootShape.lean)) narrow
the view case to a result off the root's declared shape.

The chain from the bytes to the object's result, link by link:

| Link | Content | State | Under the plan |
| --- | --- | --- | --- |
| Claim bytes | `CompileClaim` encodes and decodes exactly | Proved (round trip). Binds the environment root, the role table's address (absent for an unbound environment), target, policy, arity and object hash only: not the certificate, the sidecar, the typing flag or `Recheck.Config` | SP-0: the claim also binds the image digest |
| IxCC's reading | `.ixe` bytes to IxCC's environment (`V3.decodeAnonymousEnv`), pure BLAKE3 authentication, canonicity evidence | Proved that it ran; IxCC's own framing of both envelopes, the role binding authenticated and decoded, pins from its role table ([byte contract](byte-contract.md)) | SP-0: pure BLAKE3 for every address; off the trusted path once faithfulness is a premise |
| IxCK's reading | the same bytes to IxCK's records and declarations | Proved by IxCK (`checkBytesWith_reading`, [`IxCK/Kernel/Admission/Theorems.lean`](../../IxCK/Kernel/Admission/Theorems.lean)); needs a role binding | the reading the premises are about |
| The two readings agree | IxCC and IxCK decode the same constants under the same keys | **Absent.** They share the constant decoder and the role vocabulary (`Ix.Kernel.Role`), not the framing or the reading into declarations | Not needed: premise (ii), or one reading by construction (SP-N) |
| Kernel acceptance ⇒ strong model | `checkDecls_sound`, `checkBytes_strongModel` | Proved by IxCK. **Not a premise of any IxCC theorem** | Premise (i), restated: a model with the laws of the closure of the target and the table's theorems, discharged by an IxVM `checkEnv` claim on those seeds or by a native run on that closure |
| The target names a kernel constant | `c.target` and IxCK's key agree | **Absent.** IxCC keys block members by projection addresses computed with the native BLAKE3 extern ([`Src/Ingress.lean`](../IxCC/Src/Ingress.lean)) | SP-0 (pure hashing, the claim binds the target) and premise (ii) |
| The certified kernel's acceptance at ingress | `KernelFront.accept` in `Recheck.ingress` ([`Src/KernelFront/Accept.lean`](../IxCC/Src/KernelFront/Accept.lean)), on every byte-level path (there is no unchecked mode) | **Stated in every byte-level theorem** (`Recheck.ingress_parts`, `verifyBytes_*_sound`, `verifyBytesRing0Sip_sound`): the kernel's tiered entry accepted exactly the envelope's binding section, records and blobs, with the envelope's own reducibility hints (`accept_spec`; the hints are advice about unfolding order, read from the artifact by producer and verifier alike: every theorem of the entry holds for every hint function, so no guarantee depends on their being right, but the kernel may decline on fuel under one set of hints and accept under another, so a verdict is about the artifact as stored, hints included; the hints are not covered by the artifact's name or a compile claim, so two holders of one claim may see one decline where the other accepts, never a different acceptance; [kernel front end](kernel-front-end-design.md#acceptance)), so IxCK's theorems give the reading's fidelity, a model and the strong model of the whole logical environment under the artifact's table and prelude. Not premise (i) as restated (the closure of the seeds under the default table and committed prelude) | Premise (i) by the closure run (KF-4); IxCC's erased type checker, which it replaced, is off every path and is deleted |
| Ingress | environment to Src program (`Src.Ingress.readConsts`, the pins of the kernel's admitted table), read against the kernel's reading (`KernelFront.Reading.build`: keys, addresses, headers) | Proved that it ran; the terms the annotator walks are checked to correspond to IxCK's (`Reading.corr`) when it runs; no proved correspondence lemma | Premise (ii) |
| Unfolding table | each entry valid in the kernel's model | Syntactic checks and the axiom closure proved (`checkAxiomClosure_sound`, [`Src/Table/Check.lean`](../IxCC/Src/Table/Check.lean)); **no semantic lemma** | SP-0's lemmas; the statements in premise (ii) |
| Relevance annotation | positions tagged irrelevant are types or proofs, and conversely | Structural soundness (`check_sound`, [`Src/Relevance/Proof/Sound.lean`](../IxCC/Src/Relevance/Proof/Sound.lean)); since 2026-11-13 the checks' other facts as propositions (L1, [`Src/Relevance/Proof/Canonical.lean`](../IxCC/Src/Relevance/Proof/Canonical.lean)): tier C at every reached instance (`check_soundC`: C0-C5 and C7, C3 with the dispatch pairing, `elimShape_recr_minors`, and an eliminator over a constructor field written erased only at a saturated spine) and what `checkCanonical` decides (`checkCanonical_sound`: canonical records, header agreement, the special heads' reads, the forwarding clause, no `csimp` redirect to an eliminator over a field written erased, canonical tags, and since a later landing of 2026-11-13 the structure the kernel ensures: density, rule `j` for constructor `j`, universe-argument counts, constructor records, F3's field count, `Fin.mk`'s proof field, and since the twelfth route's landing a record for the rule-0 constructor of a reached subsingleton eliminator), with a parameter or field written erased irrelevant or dropped at every instance (`param_erased_irr`, `field_erased_dropped`, `arg_erased_irr`) and a special head's parameter written erased below its arity (`erased_lt_arity`, since the eleventh route's landing); since a later landing of 2026-11-13 also that an accepted program's evaluation never yields the irrelevance marker at a position that is read (P1, [`Src/Relevance/Proof/P1/Main.lean`](../IxCC/Src/Relevance/Proof/P1/Main.lean), [below](#erased-positions-the-routes-found-and-what-closes-each)), **with the run's sort events agreeing (`SortAgree`) as a hypothesis that nothing proves**; the annotator is the kernel's (Stage A), each class proved to be the kernel core's answer at its position (`KernelFront.Ctx.classify*_proof`, `_of_runs`), not yet composed into the kernel's typing judgements. A λ's condition is asked once per run of λs, of the run's innermost body (since 2026-11-13), on the Π rule (the sort of `Π x : A, B` is `imax` of the two sorts, zero exactly when `B`'s is), which is not proved in IxCC; tested equal to the former per-λ definition on every committed closure and adversarial runs, not proved equal ([kernel front end](kernel-front-end-design.md#the-annotation)). Not proved either: that the output is independent of the order of the annotator's kernel calls (their memo carries answers between calls, and the kernel's fuel can decide an answer) | Premise (ii), against the kernel's typing, both directions; the Π-rule fact on the model's side (the later progress proof) |
| Lazification | by-name modes only (`Lazify.run_modeEq`, [`Src/Proof/Lazify.lean`](../IxCC/Src/Proof/Lazify.lean)) | Syntactic; meaning preservation not proved | Premise (ii); by-name slots are handled inside SP-1's relation |
| SrcEval and the kernel's model | adequacy | **Absent.** [`Models/KernelBridge`](../../Models/KernelBridge/README.md) is conditional, covers one real root and cannot reach recursion | SP-A, SP-1 |
| `GoesWrong` | the escape clause | Unbounded; a dishonest certificate can choose it; the view case is narrowed at claim roots. Where the run's sort events agree (`Front.RunSortAgree`, not proved), narrowed to being stuck, trapping, or a value with no marker at a read position that the view rejects (`sound_live_closed`, since 2026-11-13) | SP-1's progress |
| Src to typed x86 | erasure, the middle end, Fir, Own, Cfg, Lir, selection, allocation, layout | **Proved**, standard axioms | Done |
| Encoder, streams, ELF | E1 per form; E2 and `ELF.check_sound` | **Proved** | Done |
| Machine, loader | the byte machine is the processor; the loader maps what `ELFRead` parses | **Assumed** ([trust ledger](trusted-extern-ledger.md)) | XB-2 for the machine; the loader stays assumed |
| Driver | the caller that loads the object and calls its exports (the standalone executable's shell; the native suites' test shell), with symbol targets checked in the written file | **Proved** for numeric state machines' executables: their generic shell realises the session model (`X86.Exe.Process.shell_sound`, with `machine_exe_sound` and `Rc.machine_exe_sound` composing it with the per-call theorems), from three platform specifications (`Process.Loaded`, `Process.Syscall`, `Process.Step`, the last promising nothing where the byte machine does not say what the processor does), a memory fault or divide error ending the process, and the environment they describe (no tracer, no inherited seccomp filter or supervisor, no outside writer, one thread). **Assumed** for `--exe`'s shell and the native suites' test shell; `X86.Driver.Ok` is satisfiable (`driver_exists`); the C driver is gone (X1); a caller with two call sites is modelled (`X86.LinkedAt`, `Recheck.sound_at`) and a non-faulting model run writes only the model's mapping (`X86.ByteAgree`) | the platform's specifications: verified models of the Linux kernel and the x86-64 processor; `--exe`'s shell: byte executables (X3) |
| Readback | the observation names a value | Proved at the machine level; no statement in the model | SP-0's lemma |

The Own link of the middle-end row is proved for any placement of reference
counts that the ownership checker `Own.Plain.checkOwned` accepts
(`checkOwned_refines`, with reclamation `checkOwned_reclaims`), and the plain-RC
verifier admits exactly those, within a work budget: certificate admission and
the program gate run the checker (`Own.Plain.Certificate.admit`,
`Cfg.Rc.checkProgram`), and `Recheck.RcReplay.sound` keeps its statement, its
Cfg activation layer now stated over the checker's typing context. The
canonical placement, the only one the producer writes today, is one such map
(`checkPlainMap_checkOwned`), so nothing admitted before is refused within the
budget (`admit_of_checkPlainMap`, `checkScopedProgram_owned`), and
`checked_program_refines` and `checked_program_reclaims` are re-derived with
unchanged statements ([data and roots, DR1](data-and-roots-design.md#the-ownership-checker)).

Two open items keep the names that code comments use:
- **S6**: nothing relates `a.src` semantically to the ingested program. What
  is proved about the front end is that it ran and how (the rows from IxCC's
  reading to lazification). The faithfulness premise (SP-0) and adequacy
  (SP-1) below close it.
- **S8**: nothing relates SrcEval to the meaning of the Lean definition in
  the kernel's model. SP-A and SP-1 close it for the first fragment.

Three facts follow, each a reason for the plan's order.

- **The escape is the certificate's.** No theorem says that any check
  excludes `GoesWrong`, and a dishonest certificate can make SrcEval stuck or
  make it return a value the view rejects. A reviewer's probe did the second
  before `checkCanonical` ran on every program. Until 2026-11-12 an honest
  certificate could too: a kernel-accepted artifact whose casesOn-shaped
  definition writes `0` on a minor made SrcEval return an irrelevant value,
  and the object a wrong constructor, under the kernel annotator's own
  annotation; `checkCanonical` now refuses it (the invariant in [compiler
  design](compiler-design.md#relevance-and-erasure), "What a caller drops,
  the callee never reads"). `ixcc` itself never runs SrcEval: the object
  returns, and an `--exe` executable prints, whatever the object computes, and
  nothing in either distinguishes a source that goes wrong. So "the object returned
  `true`" tells a consumer nothing unless `¬GoesWrong` is known some other
  way, today only by running SrcEval to completion (`sound_of_eval`).
- **Typing comes from the certified kernel, and is not yet premise (i).** Since
  the switch to the kernel front end, ingress on every byte-level path runs
  IxCK's acceptance of the whole artifact, so a bogus equation theorem
  (one `checkEqn` passes, since it checks the theorem's type and axiom
  closure, not its proof) is declined at ingress, and the byte-level theorems
  state the acceptance. IxCC's erased type checker, about 12,700 lines with no
  soundness theorem, is deleted (the switch's step 4). The acceptance is of the artifact's
  whole logical environment under its own table and prelude, which is more
  than and different from premise (i) ([kernel front
  end](kernel-front-end-design.md#acceptance)).
- **One allowlisted kind of entry contradicts IxCK's model.** SrcEval
  evaluates an `opaqueByValue` opaque through its stored value
  ([`Src/Semantics.lean`](../IxCC/Src/Semantics.lean), allowlist in
  [`Src/Pinned.lean`](../IxCC/Src/Pinned.lean)); IxCK's model records no
  value equation for opaques
  ([`IxCK/Kernel/Ixon/Values.lean`](../../IxCK/Kernel/Ixon/Values.lean)).

### Erased positions: the routes found, and what closes each

A program may write a parameter or a constructor field erased (`0`). IxCC then drops the argument
(the annotator's `KernelFront.erasedAt`, C2) or the field (`checkCanonical` on the constructor's
record), and is right only if the run behaviour that receives the position never reads it (the
invariant in [compiler design](compiler-design.md#relevance-and-erasure)). Twelve routes have been
found by which a hand-made artifact compiled to an object returning a wrong value while SrcEval
returned the irrelevance marker (the tenth writes no position erased: a type at a data position,
below; the twelfth needs a recursor only the kernel refuses). Each was closed by a check that
`Recheck.run` runs. Since 2026-11-13 what each check decides is a proposition proved from its
acceptance (L1, `Relevance.Proof.check_soundC` and `checkCanonical_sound`, last column), and
relevance preservation (P1, below) derives from those facts that an accepted program's evaluation
never yields the marker at a position that is read, under one hypothesis that nothing proves: the
run's sort events agree (`SortAgree`). Under that hypothesis each of the twelve is now also covered
by the theorem, as is any other route by which an accepted program's evaluation yields the marker
where a value is read; the theorem rests on the checks' facts, so it covers the routes with their
checks, not in place of them.

| # | Route | Reproduced | Refused by | The check's fact (L1) |
| --- | --- | --- | --- | --- |
| 1 | a definition's own value with fewer λs than its erased parameters | 2026-11-12, below the kernel | `headerAgreement` | `Canonical.bodies` (`HeaderOk`) |
| 2 | a `csimp` redirect to a target that reads the parameter | 2026-11-12, below the kernel | the `csimp` refusal (`headerAgreement`) | `Canonical.csimp` |
| 3 | a `case` entry whose type writes a minor erased | 2026-11-12, **through the certified kernel** | `readsErased?` | `Canonical.reads` (`ReadsOk`) |
| 4 | a recursor whose type writes a minor erased | 2026-11-12, below the kernel | `readsErased?` | `Canonical.reads` |
| 5 | an η-short minor over a constructor field written erased | 2026-11-12, below the kernel | C3 (`Check.minorBinders`) | `TermC.app` (`ElimC`, `MinorC`) |
| 6 | `Quot.mk` with its element erased | 2026-11-12, below the kernel | `readsErased?` | `Canonical.reads` |
| 7 | the minor for a constructor of a mutual block's second inductive, at that inductive's recursor: C3 paired minor `j` with rule `j`, and such a recursor takes the minors of every constructor of the block, so C3 checked the wrong minors there and its own not at all | 2026-11-13, below the kernel | C3 with each rule paired with the minor it dispatches (`Check.ruleDispatch`) | `ElimC` with `elimShape_recr_minors` |
| 8 | an η-short minor over a constructor field written erased, supplied to an eliminator that is not at a saturated spine: the eliminator partially applied (passed on, `let`-bound, the argument of a β-redex, the value of a definition) or bare, its minors arriving later at a variable head, where C3 does not see them | 2026-11-13, below the kernel and **through the certified kernel** (see below); a mutual block's second recursor too | C3: an eliminator with a rule for a constructor that writes a field erased (`Check.erasedMinors`) only heads a saturated spine (`Check.partialElim`, at a shorter spine in `knownHead` and on a bare constant, `bareHead`) | `ElimC`'s shorter-spine clause, `TermC.const` |
| 9 | the same minor passed to a `csimp` subject whose redirect targets a `case` key (a target the table admits; a raw recursor it does not): the subject is no eliminator to C3 and the redirect is no walked term | 2026-11-13, below the kernel | `checkCanonical`: no `csimp` redirect targets such an eliminator (`Check.Canonical.redirectsErased?`) | `Canonical.redirects` |
| 10 | a sort or a Π at a data position (no position written erased; [below](#erased-positions-the-routes-found-and-what-closes-each)) | 2026-11-13, below the kernel | C7 (`Check.sortRule`) | `TermC` (no case for a sort or a Π) |
| 11 | `Quot.lift` over-applied, its stored type writing a Π past its sixth erased: `Quot.lift` fires to its function's result, which receives the marker for that argument; `readsErased?` compared the positions written erased with those the head reads, not with its arity | 2026-11-13, below the kernel | `readsErased?`: a position at or past a special head's arity is read (`Check.Canonical.readsAt`, `headArityOf`) | `Canonical.reads` with `erased_lt_arity` |
| 12 | a subsingleton eliminator whose rule-0 constructor has no constructor record: a `Prop` inductive with large elimination over a field that is neither a proof nor an index, which only the kernel refuses; the table derives a subsingleton kind taking that field for a proof, F3 binds the marker for it, and with no record neither C3 nor S4 reads the field, so a field written erased reached a relevant minor binder | 2026-11-13, below the kernel | `checkCanonical`: a reached subsingleton eliminator's (a raw recursor's, a `case` key's) rule-0 constructor has a constructor record (`subRecordErrs`); with the record C3 refuses the minor | `Canonical.subRecords` |

Also refused, where the source was stuck or a later stage refused: `Quot.lift`'s function, the
pinned `Nat.succ`'s field and a primitive's parameter (`readsErased?`, `okPrim`); and a recursive
field written erased, which a recursor's rule passes as the major of an induction hypothesis
(SrcEval is stuck there). Under a single inductive that was refused before 2026-11-13 by C3's
η-short clause at the hypothesis call (whose minors are the rule's own variables) and now also by
name by the forwarding clause (`Check.Canonical.forwardsErased?`: a rule uses a field written
erased only as that field's argument to the minor it dispatches; its fact is `Canonical.forwards`,
`ForwardOk`, stated on the rule term as stored). Where the hypothesis is another
member's recursor (`mutual A2 | a1 (0 b : B2); B2 | …`) only the forwarding clause refuses it:
before it no check did, and only erasure's decline of a rule that calls a sibling recursor (a
capability gap) kept that program from an object. A nested block (stored as a mutual block with
auxiliary types) is refused on the same checks; its honest programs do not compile today
([roadmap](roadmap.md)).

"Below the kernel": an honest program is ingested and the mark written in its Src program, as a
kernel that sees no mode accepts it. Today's certified kernel refuses those artifacts because its
conversion compares binder contracts (and its modeller of mutual blocks refuses a field written
erased at the constructor), which ends with the Ixon format change that moves modes out of the
term bytes.

Routes 8 and 9 were found by writing P1's statement, and closed by one landing; before it, the
planned P1 was false for programs every check accepted (their evaluation returns the marker at a
root of data type). Run before the check (accepted, object constructor 0) and after it (refused
by name): the eliminator partially applied by a β-redex and by a `let`, an η-reduced definition
(through the kernel), a mutual block's second recursor, at a recursor and at a `case` entry, and
the `csimp` redirect to a `case` key; the bare eliminator only after (the program built for it
before was refused for an unrelated reason) (`tests-recheck`'s `ErasedPartial`). Read and not
run: an `eqn` body, a runtime key walked like a definition's value; a constructor, projection or
closure carrying the eliminator, which only a walked term can have built; an over-applied spine,
which is saturated, so C3 applies.

Route 8 also differs from the others in where it stood before its check. Like route 3 it passes
the certified kernel today: the kernel accepts a constructor field written erased in a single
inductive, and the partial application is well typed. `Recheck.run` accepted it, with a
certificate whose only departure from the kernel annotator's output is the constructor's record
set to the canonical one (the field dropped), and its object returned constructor 0 where the
program means constructor 1. What refused it on the byte path (`check-cert` and the claim
verifiers) was Stage A, which requires the certificate's annotation to equal the kernel
annotator's, and only because that annotator's constructor record keeps a field written erased
while its parameter classes drop it; `checkCanonical` calls that record non-canonical, so no
program with a constructor field written erased can be produced today (an open capability item in
the [roadmap](roadmap.md)). Making the annotator canonical there before this check would have
opened route 8 on the byte path.

**A type at a data position: another class, refused by C7 (2026-11-13).** No position is written
erased in `def main : E := Sort 0`: the marker comes from a type evaluated where a value is read
(SrcEval's rule E2 gives the marker for a sort or a Π, and erasure turns a relevant one into □
without declining). The program is ill typed and the kernel refuses it, but `Recheck.sound` does
not assume the kernel's acceptance (its premises are the checks `Recheck.run` runs), so the
program is within its scope. Below the kernel it passed every relevance check and `Recheck.run`,
and its object returned constructor 0 while SrcEval returned the marker; the theorem held through
its escape (the source goes wrong), which is what P1 is to exclude (found by engineer RN in writing
P1's statement). C7 (`Check.sortRule`, in the term walk and at a spine's head) now refuses a sort
or a Π at a relevant position of a reached runtime term, and its fact is that `TermC` has no case
for one. No committed closure holds one: at every reached instance of the 59 closures that load,
over the 300,359 positions the walk visits, none ([ci](ci.md)). `tests-recheck`'s `Shape` plants
`Sort 0`, `E → E` and a spine headed by `Sort 0`, each refused by C7 alone.

**A position at or past a special head's arity: route 11 (2026-11-13).** A special head fires once
its arity of arguments has arrived, and an argument past the arity is applied to the value it fires
to. `Quot.lift` reads only its function and its quotient, and its stored type is not checked on the
recheck path (ingress takes it from the bytes; `Recheck.run` runs no kernel), so below the kernel
a `Quot.lift` whose type has a seventh Π written erased passed every check: `main := Quot.lift E
(Eq E) (E → E) g h (Quot.mk E (Eq E) c₁) c₂`, with `g := λ e y. y` and the seventh argument dropped
as the type asks, means `c₂`; `Recheck.run` accepted it, its object returned `c₀` and SrcEval the
marker (found by engineer PB in stating P1's E7 case at a position written erased, where the
function value must ignore the argument). `readsAt` now reads every position at or past the head's
arity (`headArityOf`, equal to SrcEval's `Program.headArity`, `headArityOf_eq`), and L1's
`erased_lt_arity` gives P1 the fact it uses: a special head's parameter written erased lies below
its arity. The other heads, read before and now asserted in `tests-recheck`'s `ErasedArity`: a
constructor and `Quot.mk` fire to a constructor value, on which SrcEval is stuck when applied
(harmless, now refused); a recursor, a primitive and a word operation read every argument (refused
already); a `case` key reads from `np + 1` on (its motive written erased is accepted and runs; its
major and a position past its arity are refused). No committed closure changes verdict ([ci](ci.md)).

**A subsingleton eliminator's rule-0 constructor without a record: route 12 (2026-11-13).** F3
(subsingleton ι) binds rule 0's fields without a constructor value: from index slots, and the
marker for a field the table's derivation takes for a proof (`deriveRecKind`: a field that is not
exactly an index). Lean's large-elimination criterion makes such a field a proof wherever the
recursor eliminates into a relevant motive, but that criterion is the kernel's, and the recheck
path runs no kernel. Below the kernel, `T : Prop | mk (0 h 0 g : E)` with the large recursor
`T.rec.{u}` the kernel generates for `T : Type` passed every check: `main := T.rec.{1} (λ _. E)
(λ h g. h) (mk c₁ c₂)` means `c₁`; the major is a proof, so `mk` is unreached and has no
constructor record, so C3 compares the minor with no fields and S4 the sources with none, and the
forwarding clause exempts the fields written erased; `Recheck.run` accepted it, its object returned
`c₀` and SrcEval the marker (engineer PF's reading of P1's F3 case, run by engineer PJ, run
PJ-f3e). `checkCanonical` now refuses a reached subsingleton eliminator (a raw recursor's, a `case`
key's, whose F5 binds the same fields) whose rule-0 constructor has no constructor record
(`subRecordErrs`, L1's `Canonical.subRecords`): with the record, the existing checks decide the
fields (C3 refuses the minor that binds a dropped field relevantly; S4 refuses a kept field not
read from an index). The kernel-faithful recursor of that `Prop` (motive into `Prop`) is refused
already, wherever it is reached: C5 refuses a relevant reference to it, and made a root, C6 or C1
refuses its rule (its minors are proofs). `tests-recheck`'s `Shape` asserts all of this, the
behaviour before the clause on the recheck path without `checkCanonical`, and the P1 twin plants Form B (`tests-p1-twin`). No committed closure is
refused by the new clause ([ci](ci.md)).

**Structure the kernel ensures, now decided by `checkCanonical` (2026-11-13).** Relevance
preservation reads six facts about the program's structure that no relevance check decided. Each
is now a `checkCanonical` clause with its own message and a field of `Canonical`, so P1 rests on
the relevance checks and its sort hypothesis, not on erasure's success:

| Fact (`Canonical` field) | What it decides | Ensured until now by |
| --- | --- | --- |
| `rules` (`rulesShape?`) | rule `j` of a reached eliminator's recursor (a raw recursor's, a `case` key's) is for constructor `j` of its inductive and binds as many fields as it has | erasure only (`ruleAlt`), and only where it erased an ordinary eliminator (`r⋆`, a `case` entry's dispatch): not a subsingleton recursor's rule |
| `univs` (`univsOk`) | no constant SrcEval may evaluate has more universe arguments than its declaration has universe parameters (so `Agree.inst` relates SrcEval's levels to the checked profile) | erasure only (`erase-univs`), at the spines it erased |
| `dense` | no constant and no table entry at or above the program's size (the closure walk skips one; SrcEval would run it unchecked) | ingress (the program is dense by construction) and, for table entries, the table certificate's identifier check |
| `ctorRecords` | every reached constructor has a constructor record (without one every field reads as kept) | the annotator, S1 at a constructor spine's head, and erasure (`erase-record`) where it built one |
| `subsingletonFields` (`subsingletonSrcs?`) | F3's field sources are as many as the fields of the rule's constructor | the table's derivation (`deriveRecKind`, `recKindOfCert`); not plantable through `Recheck.run` |
| `finProof` | where a word entry is reached, the pinned `Fin.mk` drops its proof field at the empty profile (F6w builds a word's tower with the marker there) | erasure only (`wordUnboxAtB`), where it erased a word operation |
| `subRecords` (since route 12, above) | at a reached subsingleton eliminator (a raw recursor's, a `case` key's), rule 0's constructor has a constructor record, so C3 and S4 decide the fields F3 and F5 bind without a constructor value | the kernel only (its large-elimination criterion); nothing on the recheck path |

`univs` is deliberately decided at the positions relevant at some profile, not at every position:
an argument or a `let` irrelevant at every profile (a type, a proof), a λ's domain, a Π and a
`let`'s type are never evaluated, so a count there matters neither to SrcEval nor to erasure, and
the walk does not look into the proofs and types only the kernel checks. No committed closure is
refused by any of the six (the verdicts are unchanged, [ci](ci.md)); `tests-recheck`'s `Shape`
plants a violation of each, refused by that check alone (`finProof` with `Fin.mk`'s proof field
given a non-proposition type and the canonical record for it; `subsingletonFields` at
`Src.Recheck.annotation`, since the table certificate's derivation rules it out on `Recheck.run`).
The seventh, `subRecords`, came later with route 12 and is planted the same way (above).
One structural fact stays a hypothesis of P1: one constructor per inductive and index, which
`Erase.Proof.erase_progWF` (`ProgWF.ctorIn`) discharges under `Recheck.run`'s acceptance, since
`Recheck.run` erases the program SrcEval runs.

The table records routes found by testing, one at a time. That there is no other is now a theorem
under one hypothesis: relevance preservation (P1, below) says that an accepted program's evaluation
never yields the marker at a position that is read, provided the run's sort events agree
(`SortAgree`), which typing should give and which is tested on every registered run
(`tests-p1-twin`), not proved. A route through a run whose sort events disagree is not excluded by
any theorem. Its premises are propositions (L1, above), and two things its proof had to handle
were known before it: inside a recursor rule's body a dropped field's slot holds the marker under a
λ whose class is relevant, so the invariant on environments is per recursor activation, not per
binder class; and IxCC checks of a stored rule only that it is for its constructor (`rules`), not
that its body has the kernel's generated shape, so the proof could use only that and what the
forwarding clause decides of the rule as stored.

**P1's definitions are in the library (2026-11-13).** The definitions its proof is written
against, as approved, are
[`Src/Relevance/Proof/P1/Defs.lean`](../IxCC/Src/Relevance/Proof/P1/Defs.lean) and, for the
narrowing of `Recheck.sound`'s escape,
[`Recheck/Proof/LiveDefs.lean`](../IxCC/Recheck/Proof/LiveDefs.lean). Hypotheses: L1's facts on
the program SrcEval runs (`Facts`), one constructor per inductive and index (`ShapeOk`), and
`SortAgree`: at every call a run makes (`Call`, one `Step` per call site of SrcEval, `Reach`), a
marker from a position irrelevant by sort, never one written erased, meets a receiver that ignores
it. Invariants by provenance (`Live`, `LiveSlot`, `EnvOk` with a slot shielded where a rule passes
a dropped field to the minor that ignores it, `Whole`, `MinorsIgnore`), each call's precondition
and result (`Pre`, `Post`) and what it reads (`Reads`); `Front.GoesWrongLive` is `Recheck.sound`'s
escape with a `Live` result. P1's statements (`preserve`, `pre_step`, `reads_live`, `run_live`)
are proved on them (below), as is `live_not_irr` (a marker is never `Live`). One definition changed
with the proof (the lead's approval): `Reads` at a recursor and at a `case` key asks that the
selected major be `Live` only where the recursor's kind at the call's levels is ordinary
(`(p.table.recKindOf r).map (·.atLevels ls) = some .ordinary`, the premise of the steps
`Step.recMajor` and `Step.caseMajor`). A subsingleton or empty kind forces no major, and as first
stated the clause asked of a forcing the run never makes, which `SortAgree` does not constrain, so
`reads_live` was not provable there. The twin's executable `Reads` changed to match.

Reading the statements against SrcEval case by case before the proof (engineer PA) found them false
in five places, all where a call whose precondition holds starts from values no run makes: P1
quantifies over any such call. Three are closed in the definitions: a special head is the one δ
makes for its constant (a recursor with a table entry, fired as a recursor, ran rules no check
reads), a constructor value holds a marker at a field written erased only with its constructor's
field count (F2 binds a rule's fields by the value's count, and with fewer the forwarded field is no
longer shielded), and a `Quot.mk` value holds a marker element only from a `Quot.mk` that reads it.
Two are closed by checks, since they are facts of the program: where a word entry is reached the
pinned `Fin.mk` is a constructor of two fields (F6w builds two; `Canonical.finProof`), and at every
reached instance of a `case` key its minors, and of `Quot.lift` its function, are relevant
(`Check.Canonical.appliedAt`, `Canonical.minorsRead`: F5 and F8 force those and apply them, and a
marker there, irrelevant by its sort, was returned or applied). No committed closure is refused by
either check ([ci](ci.md)).

**Two parts of P1's proof are in the library (2026-11-13).** On P1's definitions,
[`Src/Relevance/Proof/P1/Prefix.lean`](../IxCC/Src/Relevance/Proof/P1/Prefix.lean) proves the two cases
in which E7 passes the marker to the value of a spine's prefix and P1's core must know that value
ignores it: `eval_shielded_prefix` (a spine headed by a variable whose slot ignores the next
argument, the field written erased a rule body passes to the minor it dispatches, evaluates to a
value that ignores it and is no partial application) and `eval_erased_prefix` (under `Facts` and
`Frame`, at a position written erased: through δ at a constant head, by the run body's header, a
special head's partial application below its arity, or a constructor value applying is stuck on;
through β at a λ head, by C0). [`Recheck/Proof/FrontAccepted.lean`](../IxCC/Recheck/Proof/FrontAccepted.lean)
proves what `Recheck.run`'s acceptance gives the narrowing of its escape: `front_accepted` (both
relevance checks accepted the installed program, and SrcEval runs that program's Lazify image) and
`shapeOk_of_run` (one constructor per inductive and index, from erasure's success on the program
SrcEval runs). E7's proof (below) uses the two prefix lemmas, and the narrowing below the two facts
of acceptance.

**L1's facts hold on the program SrcEval runs (2026-11-13).** The relevance checks run on the
installed program `p₀`, while SrcEval runs its Lazify image `p`, which differs from `p₀` only in the
modes of application nodes (`Program.ModeEq p₀ p`). [`Src/Relevance/Proof/P1/Facts.lean`](../IxCC/Src/Relevance/Proof/P1/Facts.lean)
proves `facts_modeEq`: from `check p₀ ann = .ok ch` and `checkCanonical p₀ ann ch = []`, P1's
hypothesis `Facts p ann ch` holds. It rests on
[`Src/Relevance/Proof/ModeEq.lean`](../IxCC/Src/Relevance/Proof/ModeEq.lean): `check_modeEq`
(`check p₀ ann = check p ann`, with no other hypothesis) and `canonical_modeEq` (`Canonical p₀ ann
ch → Canonical p ann ch`, proved field by field). `checkCanonical` itself is not shown equal on the
two programs, and that equality is false for some such pairs. Its `dense` clause iterates the maps
(`NatMap.toList`), and an iteration also lists a value stored at a zero-child's root. No lookup reads
such a value, and `Program.ModeEq` does not constrain it. No program built by ingress has one. Each
function the checks apply to the program gives the same answer on the two programs, or a term equal
up to modes, when its arguments are equal up to modes. For the rules C0–C7 and S1–S2 this is
`term_me`; for the tags it is `checkTermBinders_me`; for the classifier it is `whnfType_me`,
`applyPis_me` and `classifyTelescope_me`. Only one comparison in the checks reads modes: `applyPis`'s
loop test `whnfType p 4 ty == ty`. The two programs disagree on it only when a four-step reduction
returns its input up to modes, which happens when a definition's unfolding cycles. In that case
neither side ever reaches a sort or a Π, and both return `none`. `tests-relevance` plants such a
cycle (`IxCCTests.Src.Relevance.ModeFlip`: `H := λ y. H y`, with `H`'s value, the root's, or both
flipped). On each flip the loop test disagrees, and `applyPis`, the classifier, `checkTermBinders`,
`check` and `checkCanonical` agree.

**The narrowing of `Recheck.sound`'s escape is proved under P1's root (2026-11-13).**
[`Recheck/Proof/Live.lean`](../IxCC/Recheck/Proof/Live.lean) proves `Front.goesWrong_live` and
`sound_live`, engineer PB's proofs. They take P1's root, `run_live`, as a hypothesis: `hrl :
RunLiveStmt`, the root's statement as a proposition, in
[`Src/Relevance/Proof/P1/RunLive.lean`](../IxCC/Src/Relevance/Proof/P1/RunLive.lean). Suppose
`Recheck.run` accepts and the run's sort events agree (`Front.RunSortAgree`). Then the source goes
wrong (`Front.GoesWrong`) only by being stuck, by trapping, or by returning a `Live` value that the
view rejects (`Front.GoesWrongLive`); it never goes wrong because of a marker. `sound_live` is
`Recheck.sound` with that narrower escape. The proofs use L1's facts on the Lazify image
(`facts_modeEq`), `front_accepted`, `shapeOk_of_run` and `run_live` itself, through `hrl`.
`run_live` is now proved (below), and
[`Recheck/Proof/LiveClosed.lean`](../IxCC/Recheck/Proof/LiveClosed.lean) gives it to both:
`Front.goesWrong_live_closed` and `sound_live_closed` are the same statements without `hrl`. What
they assume is `Recheck.run`'s acceptance and `Front.RunSortAgree`, which nothing proves. So where
the run's sort events agree, `Recheck.sound`'s escape is narrowed: the source goes wrong only by
being stuck, by trapping, or by returning a value with no marker at a read position (`Live`) that
the view rejects. Where they do not, no theorem narrows it: the escape is `Front.GoesWrong`, as in
`Recheck.sound`.

**P1's core as one induction over 25 cases, all proved (2026-11-13).**
[`Src/Relevance/Proof/P1/Cases.lean`](../IxCC/Src/Relevance/Proof/P1/Cases.lean) proves `preserve`
and `pre_step`, as approved, from a hypothesis `Cases`: one statement per evaluator case (E1–E8,
δ, `headValue`, A1–A3, `applyAll`, F1–F8 with F6w, `force`, `forceAll`), each a named proposition
with one signature (L1's facts, the structure, the call's precondition and sort events, and the
statement at every call its evaluation makes). The induction is well founded on SrcEval's own
termination measure, which every `Step` decreases
([`Measure.lean`](../IxCC/Src/Relevance/Proof/P1/Measure.lean)). All 25 are proved. In
`Cases.lean`: E2 at a sort and at a Π, where C7 leaves no precondition; E3 at both
literals; F4. F2, an ordinary recursor fired
([`Recr.lean`](../IxCC/Src/Relevance/Proof/P1/Recr.lean): a field its constructor writes erased
holds the marker under a rule λ whose class may be relevant, and is shielded there, passed only to
the minor the rule dispatches, which ignores it), and in the same module F3, a subsingleton
recursor fired, the same with rule 0 and no major forced (the field slots are the recursor's index
arguments or the marker, rule 0's constructor record from `Canonical.subRecords`, the slot count
from `Canonical.subsingletonFields`). F5, a `case` key fired
([`CaseKey.lean`](../IxCC/Src/Relevance/Proof/P1/CaseKey.lean)): the minor is read at the key's
instance (`Canonical.minorsRead`), so it forces to a `Live`, `Whole` value, and the fields fit it
one by one (`allFit_chain`): a field that is no marker is `Live`, a marker not written erased meets
a value that ignores it by `SortCoherent`, and a marker written erased meets an irrelevant binder of
the minor, by the constructor's record (the major's at an ordinary kind, `Canonical.subRecords` at
a subsingleton one). E7, an application
([`App.lean`](../IxCC/Src/Relevance/Proof/P1/App.lean)): the function's value is `Live`; a marker
argument meets a value that ignores it (`eval_erased_prefix` at a position written erased,
`SortCoherent` otherwise), a shielded argument a chain of closures that ignores it
(`eval_shielded_prefix`), and at an eliminator's partial application the new position is covered by
C3 at the saturated spine (`unroll`: the value of a spine's prefix that is not `Whole` is the
eliminator's partial application holding one slot per argument). The constructor
values ([`Ctor.lean`](../IxCC/Src/Relevance/Proof/P1/Ctor.lean)): E6, a projection's field `Live`
where it is read (a marker there would be at a field written erased, which C3 refuses at the
projection); F1, a constructor's fields, each `Live` unless a marker at a position the constructor
ignores, where the field is dropped at the value's levels; F7, `Quot.mk`'s element; F8,
`Quot.lift`'s function, which `checkCanonical` decides is read, and its element. δ and what it
makes ([`Delta.lean`](../IxCC/Src/Relevance/Proof/P1/Delta.lean)): E8, a constant's instance
handled; δ itself, stuck out of the program, at a reached instance a run body with tier C, a
`csimp` target that is no eliminator over a field written erased, every special head the one
`specialHead?` gives the constant; `headValue`; F6, a primitive, which ignores no argument; F6w, a
word operation, whose result's one marker is the proof field the pinned `Fin.mk` drops. The cases
that move values without reading them
([`Plumbing.lean`](../IxCC/Src/Relevance/Proof/P1/Plumbing.lean)): E1, E4, E5, A1–A3, `applyAll`,
`force`, `forceAll`. [`Basic.lean`](../IxCC/Src/Relevance/Proof/P1/Basic.lean) holds the
lemmas the cases share; those the later modules mark for it are still in their modules. F3
as stated was false where a reached subsingleton recursor's rule-0 constructor has no constructor
record, reproduced by a run (a `Prop` inductive with large elimination over a non-proof field,
built below the kernel, which only the kernel refuses), and by reading F5 likewise at a `case` key
over such a recursor; it was also a wrong-value route on the recheck path, the twelfth
([above](#erased-positions-the-routes-found-and-what-closes-each)). `checkCanonical` now refuses it
(`Canonical.subRecords`: such a constructor has a record), so F3's and F5's statements are
unchanged and their proofs read the record.

**P1 is proved (2026-11-13).**
[`Src/Relevance/Proof/P1/Main.lean`](../IxCC/Src/Relevance/Proof/P1/Main.lean) collects the 25 cases
(`cases_all : Cases p ann ch`) and proves P1's approved statements with no `Cases` hypothesis:
`preserve` (every call a run makes whose precondition holds has its `Post`), `pre_step` (the
precondition propagates along every step but the evaluation of a variable its spine shields),
`reads_live` (what such a call reads is `Live`: an applied function, a projection's structure and
field, a selected major at an ordinary kind, a lifted quotient) and `run_live : RunLiveStmt` (`Src.run` on a root and literal inputs returns a `Live` value). Their
hypotheses, as the statements have them: `Facts` (L1's facts on the program SrcEval runs, which
`facts_modeEq` gives under both relevance checks' acceptance), `ShapeOk` (one constructor per
inductive and index, which `shapeOk_of_run` gives under `Recheck.run`'s acceptance) and `SortAgree`
(`RunSortAgree` at the root): at every call the run makes, a marker from a position irrelevant by
sort meets a receiver that ignores it. Typing should give `SortAgree`; nothing proves it, and
`tests-p1-twin` tests it on every registered run (below). Each public theorem of the proof's
modules is fenced exactly (`IxCCTests/Fences/Erase.lean`, `IxCCTests/Fences/P1.lean`) and depends
on no axiom beyond `propext`, `Classical.choice` and `Quot.sound` (so no `sorry` and no
`native_decide`). With `run_live` the narrowing above holds without `hrl` (`sound_live_closed`).
Not established: `SortAgree`; SrcEval's adequacy to the kernel's model and the mode theorems,
which are other work.

**P1 tested by running it (`tests-p1-twin`, 2026-11-13; engineers RN, RO, PD).** The definitions above are
made executable clause by clause (`IxCCTests/Recheck/P1Twin/Exec.lean`: exact where decidable, `Live`
cut at a stated depth) and run in a twin of SrcEval that checks the sort events of `SortAgree`, on
every registered run (the 12 corpus manifests, `phase1-boundary` without the 23 cases whose exponent
or shift argument exceeds 2^32 − 1, at which compiled `Nat.pow` aborts) and on the erased-position
test parts' programs, with a mutant pass at sampled calls: a mutant `Pre` accepts and `SortAgree`
allows that fails `Post`, a child's `Pre` or `Reads` would contradict `preserve`, `pre_step` or
`reads_live`. The pass found the reproductions of the five statements repaired above and one more
state of the first kind (a special head of another kind fired for a reached constant, closed by the
same repair); after the repairs it finds none. `SortAgree` is tested on the registered runs there, not
proved; and the pass mutates values, never declarations, records or table entries, so a state that
only an adversarial program has is tested only where a plant builds it ([CI](ci.md)).

## Target statements

Notation: `kenv` is IxCK's environment read from the claim's bytes under the
bound role binding with pure BLAKE3; `kc` is IxCK's key for the claim's target;
`enc w` is the kernel term for an observation (a `Nat` literal, or the `j`-th
constructor of the result type).

| Form | Statement | Verdict |
| --- | --- | --- |
| Reduction | the object returns `w` ⇒ `kc ns` reduces or converts to `enc w` | **Not achievable** for the fragment that matters: IxCK never unfolds theorems, so well-founded recursion has no reduction to a value, and structural recursion would need SrcEval's equation rewriting simulated by `brecOn` reductions. This was the bridge's approach |
| Denotation with escape | ⇒ in every model with the laws `⟦kc ns⟧ = ⟦enc w⟧`, or the source goes wrong | Adds the kernel but keeps the certificate's escape; not useful to an evaluation-axiom consumer |
| **Grounded** | as above without the escape, for programs passing a checked fragment condition, quantified over every model (the public `Model`) with the laws of [the law table](#the-law-table) of the kernel's reading of the closure of the seeds, under the two premises below (existence; faithfulness and typing). Split into *soundness* (a returned value reads back as the denotation) and *progress* (no stuck, no trap) | **The target** |
| Evaluation axiom | soundness for a closed, level-free `Bool` term `e`, plus a binding of `e` to a compiled root | What IxVM needs to discharge `ax : e = true` |

A form over every model of the public structure *without* laws is false in
general (δ and ι do not hold there); the nearest achievable is models with
the laws. A form for roots using `opaqueByValue` or recorded interpretations
is false over all models with the laws (no law gives an opaque a value); the
nearest is models restricted to the interpretation.

## The architecture: premises discharged by proofs

IxCC does not have to establish by its own proofs that it reads the same
program as the kernel, or that the program is well typed. The owner's
architecture makes both *premises about content addresses*, discharged by
other proofs and composed by aggregation of claims about the same addresses:

> "If both accept the same bytes, and we can use a certified IxVM to create a
> certificate of typing, then presumably we could enforce that IxCC only runs
> over inputs accepted by IxCK via an IxVM proof (provided the IxVM <-> IxCK
> certification is solid)." (The owner, 2026-11-10; IxCK is IxCK's former
> name. The plan is written on this basis, to be confirmed as DC-3 in the
> [roadmap](roadmap.md#decisions-to-confirm).)

IxCC's top-level statements are about the *seeds* `S` of a checked source
program `P` (an image with digest `D`) for target `c`: `c` and every theorem
`P`'s unfolding table names. Let `E` be the kernel's reading of the closure
of `S` under a role table (the kernel's reader, its prelude, and the records
reachable from `S`). The statements take two hypotheses:
1. **Existence.** `E` has a model with the laws of [the law
   table](#the-law-table) in every set theory.
2. **Faithfulness and typing.** `P` satisfies the faithfulness clauses with
   respect to `E`: it is the installed and lazified program read from the
   records its seeds reach (below), a theorem's proof read only where an
   equation theorem's closure reaches it (any other theorem is read by its
   statement, `Src.Program.byStatement`: its type, not its proof; nothing
   about such a proof's content is used or claimed by IxCC, and its validity
   is the kernel's acceptance of the whole artifact), each Src term it reads
   corresponding node for node to the kernel reader's term (`let`s kept)
   whose annotation `E` stores; its `eqn` and
   `csimp` entries name theorems of `E` with the right statements; its
   relevance annotation is the one the kernel's typing judgement gives (every
   position tagged irrelevant is a type or a proof at its profile, and every
   proof position is tagged irrelevant); its pinned identities are the
   table's ([CD1](#cd1-the-front-end-theorem) lists the clauses). And every
   value, rule right-hand side and equation SrcEval runs has a typing
   derivation in `E` in the kernel's rules (`Infer`, `DefEq`, `Red`,
   [`IxCK/Kernel/Rules/Rel.lean`](../../IxCK/Kernel/Rules/Rel.lean)).

What `P` is read from (since 2026-11-12): ingress reads the records its seeds
reach, the seeds being every root the sidecar names, the constants the role
table binds to the identities IxCC pins, the resource context's addresses, and
the equation theorems the unfolding table may examine, whose closures it reads
with their proofs; any other theorem it reaches is read by its statement. Those
seeds can reach records outside the closure of `S` (another root's, a pin's), as
they could when ingress read every record; the clauses concern the constants
of `P` that `S` reaches. Premise (i) covers `E`, proofs included (the kernel
checks them); premise (ii) covers what `P` reads. A proof read by statement is
examined by neither through IxCC: its validity is the kernel's acceptance of the
whole artifact, and premise (i)'s where its theorem is in the closure of `S`.

The table's checks rest on one property of that reading: **everything a proof
seed reaches is read with proofs** (an `eqn`, `csimp` or `word` theorem's proof
closure holds no theorem read by its statement). `Table.checkEqn`, `checkCsimp`
and `checkWord` refuse a theorem read by its statement, and the axiom-closure walk refuses one
at every step, so the walk's guarantee (`checkAxiomClosure_sound`) is about
proofs that were read. But `checkAxiomClosure`'s shortcut (every axiom of `P`
standard, so no walk) looks only at the theorem it is asked about, not at what
its proof reaches, and since `P` holds only what was read, an axiom used only
inside an unread proof is not among `P`'s axioms. The shortcut is sound for a
theorem read with its proof because of the property above, which is an
invariant of `Src.Ingress.reach` (a record reached with proofs pushes every
reference with proofs, and a record read by statement first is read again with
proofs when a proof seed reaches it) that is **tested, not proved**
(`tests-recheck`, `Reach.proofs` and `Reach.reread`). The kernel's acceptance
also declines non-standard axioms anywhere in the artifact. Proving it would
mean stating `reach`'s result as the least set closed under its edges, with the
read-with-proofs set closed under every reference: a loop invariant of the
worklist (`reach` is an imperative `while` over hash maps, so first a
functional restatement or a fuel-indexed recursion, then lemmas on
`Std.HashMap` insert/lookup and on `edges`), on the order of a few days'
proof work; or replacing the shortcut by the walk, which costs a walk of each
table theorem's proof closure on every compile and every verification.

IxCC's obligations are then two theorems, kept apart because their
consumers differ: **soundness** (if SrcEval returns `v` for `c` on literal
inputs, `c` applied to them denotes what `v` reads back as, in every model of
`E` with the laws), which needs premise (ii) only; and **progress** (on
fragment-checked programs SrcEval is never stuck and never traps), which also
needs premise (i). The evaluator route's discharge of `ax : e = true` uses
soundness; the x86 claim uses both; removing `GoesWrong` is progress.

A consumer discharges existence with an IxVM `checkEnv` claim whose leaves are
`S`, and faithfulness and typing with the kernel circuit's lowering claim for
`(S, D)`, which has the kernel's reading and the types and checks the image
clause by clause; or natively (SP-N below). Composition is by aggregation of
claims about the same addresses, the mechanism IxVM already has for
conditional claims. IxCC embeds no proof verifier. That an accepted IxVM claim
gives a model is the IxVM workstream's consistency theorem, an external
dependency of this plan.

### The restatement of 2026-11-11

Until 2026-11-11 the first premise read "IxCK accepts the environment with
root `H` under role table `ρ`", discharged by an IxVM typing proof paired with
the compile claim on `(H, ρ)`. What the certified IxVM work (pull request #678
and its follow-up branches; none of it in this repository) states shows that
shape is wrong on four counts:

- **The conclusion is a model, not an acceptance.** For an accepted `check` or
  `checkEnv` claim in its default context (the kernel's default role table,
  validated; no user axioms; no assumed leaves), the statement is: the run
  exhibits a BLAKE3 collision, or the *claimed environment* has a model in
  every set theory. Neither of the kernel's entries is mentioned. Other role
  tables, user axioms and evaluation claims are outside it.
- **The subject is the closure of the claim's seeds, not an artifact.** The
  claimed environment is the kernel's reading, under the default table and
  behind the committed prelude, of the closure of the seeds in the records the
  run loaded (references, the certified operations' ground and literal
  edges, recursors), without the auxiliary constants of the kernel's
  inductive models. A seed that is `unsafe` or `partial` is refused, so a
  `checkEnv` claim over the whole of an `ix compile` artifact, which always
  holds `partial` definitions, is refused; its leaves must be safe constants.
  Records are named by their addresses, so the claimed reading is a function
  of the seeds and the table, whatever file the records came from (up to the
  order of the closure and unauthenticated reducibility hints, which do not
  change meaning: they can change the kernel's work, and through its fuel turn
  an acceptance into a decline, never into another acceptance).
- **The table theorems must be seeds.** An equation or `csimp` theorem is not
  in its function's closure. A model of the target's closure alone need not
  make it true, and two claims give two unrelated models, so the claim must
  be one `checkEnv` claim whose leaves include the target and every table
  theorem.
- **The role table differs.** The statement covers the default table, which
  binds every role; `ix compile` writes a table per artifact binding exactly
  the roles whose constants the artifact holds. By reading, for an artifact
  this repository's `ix` compiles at the committed toolchain, each such table
  binds a role to the address the same compiler gives the role's constant,
  which is the address the default table binds, so it is a restriction of the
  default table; that is not proved, and is checkable per artifact by
  decoding both tables. The bridge is a lemma beside the kernel's reader: the
  reading of a closure is the same under the default table and under a
  restriction of it, when the closure holds no constant of a role the
  restriction leaves unbound (which `ix compile`'s role selection ensures).
  Planned; not stated on either side.

What the IxVM statement still lacks for IxCC, as read on 2026-11-11:

- **It is a reduction, not yet a theorem.** The consistency theorem takes
  eight per-layer obligations (from the circuit's soundness to the assembly)
  as hypotheses; none is discharged in the trees read.
- **It does not fix values.** The claimed environment is related to the
  reader's declarations by name, level parameters and (annotated) type only;
  a definition may be stored as some other kind, or with some other value. A
  model's δ law is then about whatever value is stored, and the statement does
  not exclude `def P : Prop := False; theorem bad : P` being read with `P` an
  axiom. IxCC needs every stored definition to be the record's definition (its
  annotated value), and every recursor's rules the record's.
- **It exposes no typing.** The conclusion is the model alone; the derivations
  the proof builds per declaration (its judgement package over the kernel's
  rules) are not in it, and a model gives no typing for subterms. Typing is
  therefore part of premise (ii) here.

### The law table

What each SrcEval rule, and each kind of unfolding-table entry, needs of a
model, which law supplies it, and the law's state in the certified IxVM work
on 2026-11-11 (this repository's public `Model` has `mem`, `false_empty` and
`eq_equality` only; its internal `EnvModelM` carries all of the laws for an
accepted environment). *Typing* means the step also needs an argument's
denotation to lie in its domain, which only premise (ii)'s derivations give.
**Blocks** marks what the first grounded fragment cannot do without.

| Rule or entry | Fact about the model | Law | State there | Typing | First fragment |
| --- | --- | --- | --- | --- | --- |
| E1 `var`, by-name slots | a variable denotes its slot's value; a suspended term its denotation in its own environment | none: how `Denotes` reads variables and binders | in every model | no | yes |
| E2 `sort`, `pi` → `irr` | none (a type is never applied: applying `irr` is stuck) | none | — | no | yes |
| E3 literals | a `Nat` literal denotes its constructor form | none: `Denotes` reads literals so | in every model | no | yes |
| E4 `lam` → closure | a λ denotes its graph on the domain (the proof point in regime 0) | none: β and function η hold by the reading | in every model | — | yes |
| E5 `let` | the reader's term, `let`s kept, denotes what its stored annotation (the `let`s substituted) denotes | none: a substitution lemma for `Denotes` and "the annotation pass preserves denotation" | stated on neither side | no | **blocks** (Lean elaborates `let` and `have`) |
| E6 `proj` | the `i`-th projection of a constructor application is its `i`-th field | the projection of a constructor | to build | yes | **blocks** (instance methods, structures with proof fields) |
| E7 `app`, strict, by name, `irr` | application is graph application; by-name and strict agree (no effects) | none | in every model | yes (β needs the argument in the domain) | yes |
| E8 δ, a definition | a stored definition denotes its value, at the levels its use induces | δ (`defn_value`) | a field, proved, on a follow-up branch (not on the pull request's head) | no | **blocks** until the claim fixes values |
| E8, level instantiation | a constant depends on the level assignment only through its own parameters | level-parameter irrelevance | a theorem of the internal-backed model, not public | no | **blocks** (every level assignment) |
| E8, `prim` entry; F6 | the operation on literals denotes the literal of its value, for all literals (no `pow` cap) | the `Nat` accelerations | to build | no | **blocks**, unless derived from δ, ι and the role specifications (2–4k lines on IxCC's side) |
| E8, `word` entry; F6w (stage W1; the landed families refuse a word entry, `noWord`; the word family admits it, step W) | a pinned word operation on words in range denotes the tower (or literal) of `WordOp.eval`'s result | none: derived from the operation's stored equation theorem, which the entry names (`mem`, `eq_equality`), `nat_accel` on the `Nat` formula, and the width's stored bridge from `UIntN.ofNat` to the tower; holds for whatever the pins name, since the theorems say what the constants compute | derived (step W): `wordAccel_of_eqns`; the result tower's arguments fit the constructors' stored types by `graded` on the stored bridge (`tow_fits`), and a value read as a word is related only to the bridge's tower whatever its parameter slots (`tower_canon`: `proj_law`'s η, δ and `mem` of `BitVec.toFin`, `graded` on `Fin.mk`'s type for the proof field); every stored shape read is decided by the word check (`wordB`) | no | yes, in the word family (`rootSound_678AGpW_of_check`) |
| E8, `eqn f thm` | `⟦f xs⟧ = ⟦rhs xs⟧` for arguments in the binders' domains | none: derived from `mem` of the stored theorem and of `Eq`, and `eq_equality` (an inhabited `@Eq A a b` forces `a`, `b` into the domains, since a graph read off its domain is empty, and then equal) | `mem`, `eq_equality` fields everywhere; the derivation is IxCC's lemma | yes (the arguments) | yes, with the theorem a seed |
| E8, `csimp f g thm` | `⟦@f⟧ = ⟦@g⟧` | as `eqn` | as `eqn` | no | yes, with the theorem a seed |
| E8, `case` entry; F5 | `T.casesOn` on a constructor is the selected minor on its fields | δ (`casesOn`'s value) and ι | δ and ι fields, proved | yes | yes |
| E8, `opaqueByValue` | an opaque denotes its stored value | none, by design | — | — | excluded |
| E8, theorem, axiom, other opaque, `unsafe`, `partial` | none: stuck | — | — | — | excluded by the fragment check (progress) |
| A1 β on a closure | graph application on the domain; SrcEval's `propWhen` gate agrees with the binder's regime | none | in every model | yes | yes |
| A2 partial applications; A3 stuck | none | — | — | — | yes |
| F1 constructors; `Nat.zero`, `Nat.succ` to literals | a constructor is its constant; `Nat.succ (lit n)` and `lit (n+1)` denote alike | none: the literal reading | in every model | no | yes |
| F2 ordinary ι, `Nat` literal majors | every stored rule computes as Lean's; a constructor value built at one assignment is the constructor's image at the levels the recursor's major domain names | ι (`iota_rule`); for the image, level-parameter irrelevance (`cval_params`) where the constructor has no level parameters, restricted canonicity (`ctor_canon`) where it has some or the family has parameters | ι and `cval_params` fields, proved, on the same follow-up branch since 2026-11-11; `ctor_canon` not scheduled | yes | yes (at field-less recursors without parameters, `Bool.rec`, proved since G3's part D, `flatIota`, from `iota_rule` and `cval_params` alone on every measured closure; since G3's part E also at the other recursors without parameters whose rule bodies name no constant, `T16.rec`: the model side, `noParamsIota`, from `iota_rule` alone, the image moved by `cval_params` alone on every measured closure, the rule body's sites typed through the direct route's soundness, which takes the laws whole; recursion and parameterised families wait for part D's next step) |
| F3 subsingleton ι without the major | the major denotes the proof point, which is the constructor application, with indices equal | ι, proof irrelevance and the `Eq` derivation above | as ι | yes | yes (`Decidable` does not need it; `Eq.rec` casts do: at `Eq.rec` proved since G3's part C, `eqRec_iota`, from `iota_rule` and the model's fields `mem` and `eq_equality`) |
| F4 empty recursors trap | soundness: none (a trap returns no value, and the relation relates returned values only; G3 admits the class `empty`, `False.rec`); progress: no member of an empty type | progress: `false_empty`-like emptiness of the inductive's denotation, from ι and `mem` | — | soundness no; progress yes | yes for soundness (since G3); progress only beyond |
| F7 `Quot.mk`; F8 `Quot.lift` | `Quot.lift f h (Quot.mk a) = f a` | ι (the quotient's rules are stored as recursor rules) | as ι | yes | later fragment |
| E9 strings | — | — | — | — | later fragment |
| `lazy` entries | none: they change evaluation modes only (`Lazify.run_modeEq`) | — | — | — | yes |
| `inline` hints | none: no semantic effect | — | — | — | yes |
| `recKind` (ordinary, subsingleton, empty) | the kind is right at the profile | a faithfulness clause, decided with typing | — | yes | yes |
| relevance (`irr` at concrete levels) | an `irr` position is a type or a proof there, and conversely | a faithfulness clause; level irrelevance | — | yes | yes |
| (all rules) typing | every derivation of the kernel's rules is sound in every model with the laws | `infer_sound` and `defeq_sound` restated over the public model (they need δ, ι, the projections, structure and unit-like η and the `Nat` rows) | stated over the internal invariant only | — | **blocks** |

The blocking rows for the first fragment are therefore: values fixed by the
IxVM claim (or the native route), typing in premise (ii) with the rules'
soundness over the public model, `let` (ζ), the projection of a constructor,
the `Nat` operations, and public level irrelevance. Quotients, strings and the
data primitives block only later fragments. SP-0 states the laws in Lean as
an explicit structure of hypotheses about a model, named as on the IxVM side
where a law exists there, so that the statements elaborate here before any of
that work lands.

**What this removes from IxCC's obligations.**
- A soundness theorem for IxCC's erased type checker. It stopped being part of
  any guarantee, and the checker is deleted: the kernel front end's acceptance
  and annotator took over its uses (the relevance annotation, the early
  refusal of ill-typed input) and it is not kept as a filter
  ([roadmap](roadmap.md#decisions-to-confirm), DC-4).
- A proof that IxCC's decoder and IxCK's reader agree. Either the party that
  holds the kernel's reading checks the image against it (the lowering claim),
  so IxCC's own decoder is not on the trusted path; or IxCC's ingress is
  rebuilt on IxCK's reader, so there is one reading by construction. The
  second needs IxCC to import IxCK's reader
  ([`IxCK/Kernel/Ixon/Reader.lean`](../../IxCK/Kernel/Ixon/Reader.lean), which
  imports IxCK's frontend, role-table and record modules), widening a
  dependency the [trust ledger](trusted-extern-ledger.md) records as the
  codec's 11 modules, and rewriting ingress over IxCK's terms, which regroup
  blocks, rewrite projections and model nested inductives with auxiliary
  blocks. Which one applies to which route is an [open
  decision](roadmap.md#open-decisions).
- The relevance clause as a theorem about IxCC's own classifier. It becomes a
  check against the kernel's typing judgement, which the party holding the
  types decides. `checkCanonical` and the byte-level re-derivation of the
  annotation stay as IxCC's own early refusals, untrusted.

**What it does not remove.** Soundness and progress of SrcEval for the
kernel's models. Existence says the environment has a model, and typing says
its terms are well typed; neither says that SrcEval computes the denotation.
They are what those proofs consume.

## The spine's work

In dependency order. Sizes are estimates, by comparison with erasure's
simulation over the same evaluator (10.1k lines,
[`Lam/Erase/Proof`](../IxCC/Lam/Erase/Proof)), the bridge's `Nat`-only
simulation (1.9k), IxCK's reader (1.3k) and IxCC's ingress (0.3k).

### SP-0. Same bytes and the conditional statement

**Planned; engineering, with small lemmas.** IxCC must consume exactly the
bytes the IxVM proof is about and state what it guarantees about them.

- **The same bytes.** IxCC reads role-bound (version-5) environments, which
  IxVM's claims are about and this repository's `ix compile` writes
  (implemented: [`Ixon/V3/Env.lean`](../IxCC/Ixon/V3/Env.lean), the
  [byte contract](byte-contract.md)); an unbound envelope is refused at
  ingress.
- **The same hash.** Every address in the statement is the same mathematical
  function as in IxVM's claims: pure BLAKE3 (`Address.blake3Pure`) on the whole
  verifier path, including block-member projection addresses (implemented:
  every address IxCC computes is pure BLAKE3, [byte
  contract](byte-contract.md), and no IxCC module imports the Blake3
  package's Rust backend). The byte-level theorems' former non-standard
  axiom, a `native_decide` proof inside the Blake3 package's hasher, is gone
  with it.
- **The same identities.** Pinned identities come from the role table, as
  IxVM's do (implemented: from the table the kernel admitted,
  `KernelFront.pinsOfTable`, through the mapping in
  [`Src/Pinned.lean`](../IxCC/Src/Pinned.lean)).
- **The claim binds what composition needs.** The target and the image digest
  `D`, which together determine the seeds `S` (the target and the theorems
  `D`'s table names); the environment root `H` and the role table `ρ` stay as
  what IxCC read (today the claim binds the root, the role table, the target,
  the policy, the arity and the object hash; the image digest waits for the
  image). The verifier checks that `D` is the digest of the checked source
  program it compiled. A consumer pairs the claim with an IxVM `checkEnv`
  claim whose leaves are `S`, in the default context, and with the check that
  `ρ` is a restriction of that claim's table.
- **The conditional statement.** The laws as an explicit structure of
  hypotheses about a model (named as on the IxVM side where a law exists
  there); the faithfulness and typing predicate defined in Lean, with a
  structural map from IxCK's reader terms (`let`s kept) to `Src.Term` as its
  specification (nested inductives excluded); soundness and progress as
  separate propositions; the [x86](end-to-end.md#x86-the-proved-pipeline)
  and [evaluator](end-to-end.md#aiur-form-i-the-fixed-evaluator-circuit-first)
  statements, composed from today's object theorem, the two premises and
  soundness and progress taken as explicit hypotheses, which SP-1 discharges.
- **The small lemmas**, in every model with the laws:
  - `eqn f thm` and `csimp f g thm`: from `mem` (the stored theorem, and
    `Eq`) and `eq_equality`, which are fields of the public model already: an
    inhabited `@Eq A a b` forces `a` and `b` into their domains (a graph read
    off its domain is empty) and then equal; so `⟦f xs⟧ = ⟦rhs⟧` for
    arguments in the binders' domains and `⟦@f⟧ = ⟦@g⟧`; stated once, for
    IxCC and for an evaluation-axiom discharge path alike;
  - `case T`: δ on `T.casesOn` and ι on its recursor;
  - the fifteen `Nat` primitives (fourteen binary operations and `pred`,
    [`Src/Prim.lean`](../IxCC/Src/Prim.lean)): from the `Nat` accelerations
    law if the kernel side adds it, stated on all literals (the kernel's
    reduction table `natOpResult`,
    [`IxCK/Kernel/CoreDefs.lean`](../../IxCK/Kernel/CoreDefs.lean), declines
    `pow` above an exponent of `2^24`, a limit of reduction, not of meaning);
    otherwise derived by induction from δ, ι and the role specifications'
    equations, which the role table's admission checks;
  - recursor kinds: proof irrelevance, ι and emptiness;
  - `let`: a substitution lemma for `Denotes` and "the annotation pass
    preserves denotation", relating the reader's term to the stored one;
  - readback: an observation's tag is the constructor index, so it names a
    model value; `opaqueByValue` and recorded interpretations are excluded.

*Size [estimate]:* 6–13k lines: the envelope, hashing, pins and claim
binding 1.5–3.5k; the faithfulness predicate and term map 1–2k; the
statements and composition 0.5–1k; the lemmas 3.5–7k. *Calendar:* 2–4
months. *Exit:* the conditional statements fenced for the immortal and
zero-RC policies with adequacy as their one remaining hypothesis; the lemmas
fenced; the byte-level fences show the three standard axioms only; the K1
fixtures regenerated as role-bound environments verify under the new claim
format.

### SP-A. Typing transport, then an adequacy spike

**Planned (research).** *The typing-transport question, answered
2026-11-11.* A model, with all its laws, says nothing about the subterms of
a stored value: `Denotes` reads an application as graph application whatever
the argument, and a graph applied off its domain is empty. β at a local λ, a
closure passed as an argument, an equation used at its arguments and ι at a
major all need the argument's denotation in the domain, which only typing
gives. Existence (premise (i)) does not carry it: the IxVM statement concludes
the model alone, and the derivations its proof builds per declaration are not
in its conclusion. So typing is part of premise (ii): every value, rule
right-hand side and equation SrcEval runs has a derivation in the kernel's
rules, and the fundamental lemma reaches subterms by inverting it. Two kernel
facts are then needed, both planned on the kernel side and neither in this
repository: the derivations' soundness (`infer_sound`, `defeq_sound`) stated
over the public model with its laws (today over the internal carrier and
`RulesInputs`, which a public model does not supply); and, on the IxVM route,
the derivations themselves exposed with the claim (its records over the
rules) or proved by the lowering claim. On the native route they come from the
kernel's own runs (the run-to-derivation lemmas the bridge package proves).

The spike: soundness on `fib` from `bench-k1`, then on
`decide (fib 10 = 55)`, so that the `Decidable` case is tested early, end to
end. Denotational, not by reduction; over every model with the laws; the
environment from IxCK's reading of the fixture bytes; partial correctness
*with* progress; a hand-built correspondence for the few constants involved;
the typing derivations from the kernel's runs. *Exit:* the spike's theorem
fenced or a stop report naming what failed (dependent types, level-exact
relevance, by-name positions, subsingleton elimination without the major).
*Size:* 1–3 months [estimate]. Runs in parallel with SP-0 and the evaluator
interface.

### SP-1. Adequacy and progress on the first fragment

**In progress (since 2026-11-11; [the grounding library](#the-grounding-library-sp-1-in-progress)).** CD4's relation and progress, discharging SP-0's
hypotheses:
- a relation between SrcEval values and model elements, indexed by the
  kernel types the derivations give: literals to literals, constructors to
  constructor applications, closures and partial applications to functions on
  related arguments of the domain, `irr` to the denotation of its kept term
  (a proof denotes the proof point); environments slot by slot; step-indexed
  by SrcEval's clock;
- the fundamental lemma by induction on SrcEval's clocked definition, each
  rule discharged by SP-0's lemmas and the laws, with domain membership at
  each β, ι and equation from the derivations of premise (ii);
- progress: related terms never get stuck or trap. Traps are unreachable (the
  major of an empty eliminator would denote a member of ∅, and premise (i)
  gives a model). Stuckness needs the fragment condition, checked on `a.src`:
  no relevant axiom, theorem or non-allowlisted opaque; no string major; and
  the faithfulness premise's relevance clause in both directions;
- the grounded statements for `verifyBytes` (immortal and zero-RC) and for
  the evaluator route, conditional only on the two premises.

**Why a semantic relation, not a simulation by reduction.** The other way is
to simulate SrcEval by the kernel's reduction relation (`Red`) and conclude
by `red_sound`. The certified IxVM work's rules now have the moves that route
lacked here (an equation's proof rewriting its left side, a theorem
unfolding, reduction under an argument), so recursion through equations is no
longer out of reach. What remains against it: every certified β and every
equation rewrite carries a typing derivation of the *runtime* term (the
argument, the instance of the equation), which is a substitution instance
built during evaluation, so the simulation needs subject reduction for the
kernel's rules, which Lean's type theory lacks syntactically under
definitional proof irrelevance; and SrcEval never builds the proofs it skips,
while `Red` on `Decidable.isTrue h` needs `h`'s typing. The semantic relation
needs typing only for the stored terms (by inversion of their derivations),
relates skipped positions to their denotations without building them, and
uses the laws directly. *Size [estimate]:* the semantic relation 14–30k lines
in all (the relation and fundamental lemma 10–20k, by comparison with
erasure's simulation over the same evaluator, 10.1k, and the bridge's
`Nat`-only simulation, 1.9k; the uses of derivations at opened subterms 2–5k;
progress 2–5k); the simulation by `Red` 12–20k plus subject reduction, which
is research of unknown size. *Calendar:* 6–12 months after SP-A. *Exit:* both
[first-fragment tests](#the-first-grounded-fragment), fenced with the
standard axioms.

### The grounding library (SP-1 in progress)

**In progress since 2026-11-11; landed so far: the fundamental lemma from a
check (G1a), the generic `case` lemma and the root theorem, with `fib` and
`decide (fib 10 = 55)` as its instances (G1b), and the direct route (G2a), which
discharges the typing hypothesis on both instances: `fibRoot` and `decideRoot`
have no typing hypothesis; then the direct route widened and the `case` shape
made tolerant of a recursor's level-parameter names (G2b), the direct route's
cost fixed (G3, its first step), recursors admitted into the checked set by
class, with a recursor head in the relation and the fundamental lemma (G3, parts
A and B), the class of the built-in `Eq.rec` admitted with F3's meaning
proved (G3, part C), the class of field-less recursors without parameters,
`flat` (`Bool.rec`), admitted with F2's meaning there proved (G3, part D, first
step), and the class of the other recursors without parameters, `noParams`
(`T16.rec`, whose last rule applies its minor premise to its field), admitted
with F2's meaning there proved where the rule bodies name no constant (G3, part
E; the classes admitted so far are `empty`, `False.rec`, which traps, `eqRec`,
`flat` and `noParams`); then a second family of root theorems that names no
canonicity law (G3, after part E: `rootSound_noCanon` and its corollaries, below).**
The library `IxCCGrounding`
(`IxCC/IxCCGrounding/`, a Lake library of IxCC's package beside the production
library, built and run by the required check `ixcc-grounding`) is the real
development the adequacy spike (SP-A) recommended. It is the one library that
imports the kernel's model (`IxCK.Kernel.Denotes`, the statement half, in
`IxCCGrounding.Laws`); `check-build-graph` refuses an import of it, or of the
model, from the production library or from any program of the shared build.

**The canonicity-free family (since 2026-11-12).** On a program, reading and annotation where the
check (`groundCheck`) and `noCanonB` hold, agreement of SrcEval with the kernel's model rests on five
laws, all five derived from fields of #678's public `Model`, and on no canonicity law:
`allP_of_check_noCanon`, `const_of_check_noCanon`, `rootSound_noCanon`, `fibRoot_noCanon`,
`decideRoot_noCanon` conclude word for word what `allP_of_check`, `const_of_check`, `rootSound`,
`fibRoot`, `decideRoot` do (pinned by `example`s in the fence), over `LawsNoCanon` in place of `Laws`
and with the decided fact `NoCanon` (`noCanonB`). `noCanonB` holds on 32 of the 34 corpus closures
the check accepts; the two that do not qualify, `phase1-decline/erase` and `OS16-plain`, each have
one `case` entry over a family with a level parameter (its recursor's rules do not compare
parameters; the family is used at one level tuple throughout, so level agreement would admit
them). The landed family is unchanged in text and meaning.

**Over #678's fields themselves.** `Laws678` holds verbatim copies of the five fields of #678's
public `Model` the family uses (`defn_value`, `iota_rule` with its graded conjunct, `proj_law`,
`lit_ops`, `cval_params`) and of the definitions behind them, from `jcb/ixvmc-int` at `d4c079de2`
(`IxCK/Kernel/Denotes.lean`, the line range of each recorded in `IxCCGrounding/Laws.lean`); they are
to be compared again at the ingest and then replaced by #678's own. `lawsNoCanon_of_678`
(`IxCCGrounding/Adapt678.lean`) derives `LawsNoCanon` from them at a reading where every `Nat` role
the reading stores is stored as a definition (`LitDefs`, decided by `litDefsB`: one lookup per role;
a role not stored needs nothing, since no term naming it denotes). `allP_of_check_678`,
`const_of_check_678` (with `litDefsB`), `rootSound_678`, `fibRoot_678` and `decideRoot_678` (with
`LitDefs`) conclude word for word what the landed theorems do, over `Laws678` (pinned by `example`s in
the fence). So the family's theorems assume only statements that #678's model is to prove; their
truth still rests on that proof, which this library does not check. `litDefsB` holds on all 50
corpus closures that load, so on all 32 that pass the check and `noCanonB` (every role a closure
stores is a definition without level parameters; all fifteen are stored in one closure only,
`phase1-boundary/boundary`); in `tests-grounding` it is asserted on the 34 accepted closures by name,
with two controls (a role stored as an axiom refused; a role not stored accepted). Before proving,
the adapters' content was tested in the kernel of each accepted closure's reading: the projection of
a constructor application at every structure with a projection table that a checked set reaches
(90 instances, 322 checks: each field equal to the projection, a field plus one refused), and each of
the fifteen roles at 13 pairs of literals (4,160 checks: `eval2`'s result equal, the result plus one
or the other `Bool` refused; `eval2` equal to the Lean function #678 names at all 2,080 pairs).

| `LawsNoCanon` field | #678's public `Model` (`jcb/ixvmc-int` at `d4c079de2`) |
| --- | --- |
| `defn_value` (δ) | its field `defn_value`, the same statement (`Laws678.defnValue`) |
| `iota_rule` (`IotaLawG`) | its field `iota_rule`, less the graded conjunct (`IotaLaw678.toG`) |
| `cval_params` | its field `cval_params`, the same statement (`Laws678.cvalParams`) |
| `proj_ctor` | its field `proj_law`, at the constructor's own level parameters, its `Prop` guard discharged by our premise that the structure's sort is not zero (`projCtor_of_projLaw`; no other law) |
| `nat_accel` | its field `lit_ops`, **under the checked premise `LitDefs`** (`natAccel_of_litOps`; `PrimOp.eval2` is the Lean function #678's tables name at each of the fifteen roles) |

`ctor_canon` is read at exactly three places: `caseFires_of_shape` (every `case` entry),
`ctorImage_canon` and `ctorFields_canon` (a `flat` or `noParams` rule over a constructor with level
parameters). `NoCanon` excludes all three: every `case` entry's recursor stores rules that do not
compare parameters (`RecRule.compareParams`) over constructors without level parameters
(`CaseNoCanon`), and every `flat` or `noParams` recursor's constructors have none (`RecNoLevels`).
At such a `case`, #678's guarded ι law fires at the constructor's own parameters and its `SpineOk`
conclusion puts the fields in the rule's field domains at the `case`'s parameters (the rule's field
λs are in the graph regime; a graph that is a member of a product has the product's domain,
`lamR_dom_of_mem`, proved from the set theory's definitions): `caseIotaG`, `caseFires_of_blind`, over
`DefnValue`, `IotaLawG`, `CvalParams` only. To share the proofs, every lemma that reads no canonicity
takes `LawsCore` (the five laws other than canonicity, ι in the landed form; `lawsCore_of_laws`,
`LawsNoCanon.core`), and `FundHyps` reads canonicity only through its field `canon` (the law, or no
constructor with level parameters at a `flat` or `noParams` recursor). `noCanonB` is one pass over
`Sl` with lookups in the reading's index (`KTab.of`): 0.27 ms on `tags125`, the largest accepted
closure (compiled, in `tests-grounding`, the median of nine evaluations; a single one measured 11 ms
when it landed; 128 ms interpreted before the index), and `litDefsB` 0.52 ms there.

**`case` entries over level-polymorphic families (step A, since 2026-11-13).** `rootSound_678A`
(`IxCCGrounding/RootInst.lean`) concludes word for word what `rootSound_678` does (pinned in the
fence), with `NoCanonA` for `NoCanon` (a `case` entry's rules must still not compare parameters,
but its family may have level parameters; decided by `noCanonAB`), the shapes the check reads
(`CaseFactsRead`, which gives `CaseFacts`), and a **verified instance set** `Inst` of (constant,
concrete levels): the root in it at no level, closed under every constant SrcEval may evaluate in a
run term or a recursor rule body of one of its instances (`InstClosed`, over `evalConsts`), and
uniform (`InstUniform`: at every instance of a `case` entry, every instance of a constructor of the
entry's family is at the entry's `indLevels`). `instWalk` computes it from the roots and is not
trusted; `instCheckB` verifies it (`instFacts_of_check`); `rootSound_678A_of_check` takes the
Boolean checks. Why a restriction and not a law: at such an entry the major is a constructor value
built at some assignment `ψ`, and #678's ι reads the constructor at the `case`'s levels. The two
coincide by `cval_params` exactly when they agree on the constructor's level parameters
(`majorAt_of_agree`, the interface `MajorAt` that either evaluator needs), and none of the five
fields says when they do; a law doing without agreement would have to move the parameters too,
which is canonicity. Agreement is a fact about the run, so the proof carries it there: `HeadAt.ctor`
and `HeadAt.cases` record `Ok c ls` (`HeadAt` now takes `Ok` as a parameter), `RelV.con` records
`lpsOf c = [] ∨ Ok c ls`, and the fundamental lemma runs at `Ok := OkIn p ann Inst`; F5 at such an
entry is `caseFires_of_agree` (over `DefnValue`, `IotaLawG`, `CvalParams`). The landed root theorems
keep their text and their axiom sets; the internal statements that changed are listed in
[`ci.md`](ci.md)'s change record.

*Where a `let` goes.* The walk and `InstClosed` read `evalConsts`, which since step C reads a `let`'s
value wherever the `let` is relevant, dead or not, and its body: a superset of what `Runs.const`
asks `Ok` of (nothing is asked of a dead `let`'s value), so the walk and the verified closure read
every position SrcEval evaluates, and stay fail-closed. Until step C the walk read no `let` and the
exclusion was `groundCheck`'s `valueCorr`; `tests-grounding` now shows the other side: a constructor
at a disagreeing level as the value of a dead `let` in `OS16-plain`'s root is accepted by every
conjunct of the check and refused by `instCheckB`.

*What the restriction refuses.* Not every kernel-typed program passes it, by reasoning (not tested
on a real program): the kernel's typing makes a `case` and the constructor values that reach it
agree on the family's levels, but uniformity asks every constructor instance of a family to agree
with every `case` instance over it, so a well-typed program that uses `List` at two level
instantiations in unrelated places is refused. What is established: on the corpus every closure
passes it (50 of 50 that load, the walk reading `let`s since step C), so the family holds on all
the check accepts (34 of 34 before step C, `erase` and `OS16-plain` added; 37 of 37 since); the kernel refuses to
type a constructor at a disagreeing level in every one of the 34 constructor instances tried at
the corpus's 19 such `case` entries, and its ι never fires there; a level change planted in one
value (reading and program alike) leaves the check true and makes `instCheckB` false. So the check
is a restriction on programs, narrower than typing; a flow-sensitive form (agreement only between
a `case` and the constructors that can reach it) would remove the difference and is not done.
Cost: `instCheckB` is quadratic in the instance count (list membership; every constructor instance
against every `case` instance): 0.9 ms compiled on `tags125` (41 instances), 170 ms interpreted on
`phase1-decline/strings` (138 instances); an index is open ([roadmap](roadmap.md)).

**No typing hypothesis: the refused sites from #678's `graded` field (since 2026-11-13).**
`rootSound_678G` and `rootSound_678G_of_check` (`IxCCGrounding/Graded.lean`) conclude word for word
what `rootSound_678A` does, with **no typing hypothesis**: `SitesOkRes` (typing at the sites the
syntactic direct route refuses) is discharged from a sixth field of #678's model, `graded`
(`GradedLaw`, copied verbatim from `jcb/ixvmc-int` at `d4c079de2`, `IxCK/Kernel/Denotes.lean:504-511`;
#678's `model_exists` returns a model with it, `Model/Iota.lean:1354`), taken as a hypothesis beside
`Laws678`, and a decided fact, `HeadRegimeRes` (`headRegimeResB`). `graded` says every stored type and
definition value has a graded reading: at every application node, under every binder at every member
of its domain, the function lies in some product `piR r A B` whose domain holds the argument.
Walked down the sites SrcEval evaluates (`graded_sites`; an `eqn` body through its stored theorem's
type, `runPair_graded`), that is `SiteOk` less `r ≠ 0`. `r = 0` would make the function the proof
point, which lies in no positive-regime product; `HeadRegimeRes` gives such a product (`head_pos`):
at each refused site the function is a spine `k.{us} a₁ … aₙ` over a stored constant, and **the
binder data (`BinderMeta.pw`) of the first `n + 1` `∀`s of `k`'s stored type, as written**, do not
hold at the head's assignment (`Level.substFn φ lps us`; decided by reading each datum, substituted
at the head's levels with `Level.substPW`, at every profile of the enclosing constant's level
parameters, `pwAt`). When binder data move into the record format at the #678 ingest, this check
reads them from there. *Why not relax `SiteOk` at regime 0 instead*: applying a closure in regime 0,
the fundamental lemma reads the body at the argument, which `Denotes.lam` gives only for arguments in
the λ's own domain, and a regime-0 product (`{pt}`-valued) carries no domain to supply it; the gap
is closed on the head. Measured on the 34 accepted closures: `headRegimeResB` holds on all 34 (the
only refused site is `OS02-plain`'s, where the kernel types the site in the graph regime). The
syntactic reading is narrower than the direct route at 322 accepted sites (as landed: constant
heads only, the stored type as written, so a bound-variable head, a λ head, and a head whose type
is a `∀` only after δ, e.g. `DecidableEq Nat`, are not read; the "70 sites" first reported were
counted by a probe that also read a bound-variable head's context type as written), which is why
it is used at the refused sites only and the direct route keeps the rest; 1b (below) reads all of
them. Not covered: recursor rule bodies'
sites (`RecSites`), which `graded` does not speak of (a rule is neither a stored type nor a value)
and which stay with the check. In `tests-grounding`: `headRegimeResB` on the 34 by name;
`OS02-plain`'s refused site accepted, refused once its head's binder datum is made a proposition,
and refused once it reads a level parameter the constant does not have.

**Every run-term site typed from `graded` (step 1b, since 2026-11-13).** `rootSound_678AG` and
`rootSound_678AG_of_check` (`IxCCGrounding/GradedHead.lean`) conclude word for word what
`rootSound_678A` does (pinned in the fence), over the same six fields as `rootSound_678G`, with the
decided fact `HeadRegime` (`headRegimeSB`) for `HeadRegimeRes`, and **without the direct route at
run-term sites**: `SitesOk` at every site SrcEval may evaluate in a run term comes from `graded` and
`defn_value` (`sitesOk_of_headRegime`), not from `sitesOk_of_res`; they compose through
`rootSound_678AS` (`rootSound_678A` with `SitesOk` for `SitesOkRes`). What types a site now: its
function is a spine whose head is read (`SpineRead`) as a constant (its stored type at its levels),
a bound variable (its context type; binder data are level-only, so no lifting), or a λ (its own
datum, then, applied, its body's spine, the outer arguments lifted past it); a type is read
(`TyRead`) one `∀` per argument and one more for the site. Where it is not a `∀`, an application of a
stored definition **unfolds by δ** (`defn_value`) **and β** (its λs consumed; each argument lies in
its λ's domain by `graded` at the type's own application nodes, a graph-regime λ having the domain of
any product it lies in, `piR_dom_unique`: `beta_peel`), and an application of a type variable that
stands for one of the site's arguments reads that argument the same way, at the site's assignment
(the shape `(λ b. K motive m₁ m₂ b) x y`, with `K`'s type ending in `motive t`, eight sites of the
corpus). **η-short** (`TyRead.deltaShort`, since GR21): an application of a stored definition with
no level parameter whose value has `j` λs, fewer than its arguments (an η-reduced abbreviation,
`M := StateT Nat Id` applied to `α`), unfolds at the `j` λs it has, and the reading continues on the
body applied to the arguments left, lifted past the `j` λs (`den_lift`), at the same chain of level
instantiations; `graded` at the type's own nodes carries over to the new spine
(`gradedBy_mkAppN_swap`). The decision takes it only where δ as before fails for want of λs, so every
reading it made before is unchanged. Every datum read, each `∀`'s and each consumed λ's, is read through the chain of level
instantiations down to the enclosing constant's parameters (`pwChain`) and must not hold, **at the
constant's `Ok` profiles**: read at every profile, 2,124 of the 16,404 run-term sites of the 50
loaded closures (765 of the accepted ones) would be refused, universe-polymorphic code read at
`u = 0`, where the annotation classifies the constant as a proof or a type and SrcEval never runs it.
**The decision is per maximal spine** (`headRegimeSB`): a site's data are a prefix of the longest
site's on its spine (the reading is monotone, `spineRead_prefix`), every evaluated site lies on a
listed spine at the same profiles (`spinesPs_cover`), and `headRegimeS_of_check` gives the per-site
`HeadRegime`, so the decision is linear in the run terms times the `Ok` profiles. The per-site
reading (`headRegimeGB`, with its own soundness `headRegime_of_check`) re-reads each site's head from
the start, quadratic in a spine's length; it is kept as the reference the suite compares with
(compiled, `tests-grounding`, one run: `fields254` 0.8 ms per spine against 11.3 ms per site,
`tags125` 9.7 against 13.2). Both decisions read the enclosing constant's level parameters once per
constant (`headRegimeSB1`, `headRegimeGB1`; since step Ap 1a's `headRegimeResB` too, `headRegimeResB1`,
where it made no measurable difference, its cost being the direct route's walk): read once per datum checked, as first written, an `lpsOf`
that searches the reading (the suite's does, `Env.find?` over 3,545 to 4,645 constants on the
`for`-loop, `strings` and `diag` closures) dominated the check, which is what made it 2 to 6.5 times
the direct route's cost on the closures with `let`s (not the `let`s: `sum-loop` 82 ms, 74.5 of them in
831 datum checks; 21.7 ms once hoisted, of which 14.6 the one `lpsOf` per constant and most of the rest
`runPairsB`; the spines, readings and checks themselves about 1 ms). Measured before proving (GR16's
probes, with the kernel as oracle): the reading decides 16,392 of the 16,404 sites, every site of
the 34 then accepted; at each of the 447 sites it decides and 1a or the direct route does not, the
kernel's typing core infers the function's type, reduces it to a `∀` whose domain is the argument's
type, and the datum does not hold there. **At the sites under a `let`** (after step C; `GR-3n-p1`):
of the site-profile instances at the `Ok` profiles that 1a's reading as written refuses there
(`natural` 74, `scalar` 12, `phase2-closures/closures` 6, `prime-count` 2, `panic` 2, `strings` 2,
`diag` 30), 1b refuses none but 4 of `diag`'s (projection heads), and the kernel types the site in the
graph regime at all 124 others. So the family without a typing hypothesis holds on all 37 closures
the check accepts (`natural` included, where `headRegimeResB` is false). In `tests-grounding`:
`headRegimeSB` true on the 37 by name and false on exactly `diag` (refused by the check; until the
η-short step also on `phase2-closures/closures`, whose family is unchanged: the check refuses it at
`caseRec` and `caseShape`), equal to `headRegimeGB` on all 50 and on every planted control; on `natural`,
`headRegimeResB` false and `headRegimeSB` true; the 436 sites of the 37 (322 of the 34 accepted
before step C) that 1a's reading as written refuses at some `Ok` profile, all decided; `OS02-plain`'s
direct-refused site decided; 107 planted controls refused (the one definition unfolded at sites, `#7e081ef3d58e`, with its
first `∀` datum made a proposition, its unfolding made endless, its first λ datum made a proposition:
75, on the 25 closures with a δ site, each changing the definition's stored value, 72 attributed (the
unplanted reading true per spine and per site) and the 3 on `diag` reported as not attributable,
since `diag` is refused unplanted for its projection heads (until GA they were counted as passes); a
constant with a bound-variable head, its λ domains' `∀` data made propositions: 32, 31 attributed and
`diag`'s reported likewise; for an `eqn` entry the plant goes into its equation theorem's type, where
its run term is read, and each plant is attributed: the unplanted reading true per spine and per site,
the planted run term differing from the unplanted one; at `closures` the plant into the stored value
of the `eqn` entry c139 changed nothing the decision reads, and was refused only while the η-short
spines made `headRegimeSB` false). **The η-short step, measured and controlled**
(`IxCCTests/Grounding/EtaShort.lean`, in the same pass; `GR21-p1`, `GR21-s2`): against the landed
reader, frozen in the test tree at `27006d16b`, on all 8,305 spines of the 51 closures, the 8,293 it
read are read identically and exactly 10 more are read, all at `phase2-closures/closures` c38, whose
context types meet the one η-short definition of the corpus (`#d706c4869d04`: no level parameter in
its stored record, a value with no λ applied to one argument), and accepted, so `headRegimeSB` holds on
`closures`; refused, each planted on `closures` (every one of the ten spines and the closure, each
plant attributed: the ten spines and the closure accepted unplanted, every spine read otherwise
planted): the
definition's value made `Type` (the unfolding is not a `∀`), made the definition itself (the unfolding
never ends: fuel), the applied definition's first λ datum made a proposition; and in synthetic
readings, a value with one λ applied to three arguments reads its datum and then exactly what the
definition it applies reads (two arguments spliced), that datum made a proposition is refused, a
definition with a level parameter is refused (the completeness limit below), and a value with more λs
than arguments takes δ as landed, with the landed answer. *Completeness limits* (each refused, fail
closed): a type headed by a bound variable that stands for no argument of the site; a definition
**with level parameters** applied to more arguments than its value has λs (none in the corpus: the 10
sites of `phase2-closures/closures`, which the kernel types, meet only a level-free definition, and are
read since the η-short step). The arguments spliced are terms at the caller's chain of level
instantiations and the body is at the definition's; parameters are numbered, so the definition's own
would capture the arguments', and reading both at one chain would need `cval_params`, which
`tyRead_pos` does not take. To lift it: instantiate the body's level parameters by the definition's
levels `vs` before splicing and read at the caller's chain; `den_inst_exact_cv`
(`IxCCGrounding/Subst.lean`, over `CvalParams`) gives the denotation (the kernel model has the same
crossing for its own reading function, `denoteMeta_instLevels`, `IxCK/Kernel/Model/Levels.lean`); a
`GradedBy` analogue (`gradedBy_inst`) would be new, none was found; and `CvalParams` would be a
hypothesis of a new theorem beside `tyRead_pos`, whose text stays. Projection heads
(2 in `diag`); a β-redex inside a type; more than `headFuel` (16) δ, bound-variable and λ steps on a
spine; a constant with more than `maxDirectParams` (8) level parameters. *Not covered*: recursor
rule bodies' sites (`RecSites`, inside the check's `recShape` conjunct, which every root theorem
consumes) stay with the direct route, as do the five-field families; `Direct/*` stays in the tree
for them, and `Direct/Check.lean` hosts the helpers 1a and 1b read (`KTab`, `pwAt`, `okProfiles`,
`runPairsB`, `maxDirectParams`).

| Theorems | #678's fields they assume |
| --- | --- |
| `rootSound_678`, `fibRoot_678`, `decideRoot_678`, `allP_of_check_678`, `const_of_check_678`, `rootSound_678A`, `rootSound_678A_of_check` | five (`Laws678`: `defn_value`, `iota_rule`, `proj_law`, `lit_ops`, `cval_params`), and `SitesOkRes` as a hypothesis (discharged by the direct route where it refuses nothing) |
| `rootSound_678AS` | five (`Laws678`), and `SitesOk` (every run-term site) as a hypothesis |
| `rootSound_678G`, `rootSound_678G_of_check` | six: `Laws678` and `graded` (`GradedLaw`, `d4c079de2`, `IxCK/Kernel/Denotes.lean:504-511`); no typing hypothesis; the direct route at the run-term sites it accepts |
| `rootSound_678AG`, `rootSound_678AG_of_check` | six: `Laws678` and `graded`; no typing hypothesis; no direct route at run-term sites (`RecSites` still decided by it inside the check) |
| `rootSound_678AGp_of_check` | six: `Laws678` and `graded`, every check read on `selEnv` (step Ap, below); `autoParam`/`optParam` binders in an `eqn` function's type admitted, which needs `graded`, so the five-field families and 1a's keep refusing those `eqn` entries |
| `rootSound_678ASW`, `rootSound_678AGW`, `rootSound_678AGW_of_check`, `rootSound_678AGpW_of_check` | six: `Laws678` and `graded`, as `rootSound_678AGp_of_check`; the word family (step W, below): the check `groundCheckW` has the decided word conjunct `word` for `noWord`, so fixed-width word entries are admitted (`graded` and `proj_law` also type the word towers) |
| `rootSound_678ASWP`, `rootSound_678AGWP`, `rootSound_678AGWP_of_check`, `rootSound_678AGpWP_of_check` | six: `Laws678` and `graded`, as the word family; the Pc family (step Pc, below): the check `groundCheckWP` has `caseRecP` and `caseShapeP` for `caseRec` and `caseShape` (a `case` entry of kind `subsingleton` in the PUnit shape admitted), and the decided instance condition `pcInstB` (no instance at which such an entry is a proposition) is one more hypothesis |

**A `let` in a run term (step C, since 2026-11-13).** The kernel stores a run term's ζ-reduct: its
annotation pass substitutes every `let` away, and **neither `Denotes` reads a `let`** (ours,
`IxCK/Kernel/Denotes.lean`, has no `letE` rule; #678's says so at `d4c079de2`,
`IxCK/Kernel/Denotes.lean:635`: a stored term has no `let`). So a `let` in a Src run term corresponds
to the stored term through a substitution `σ` from Src variables to kernel terms (`TermCorrS`,
`IxCCGrounding/Syntax.lean`; decided by `corrSB`, which `valueCorr` and `eqnCorr` now evaluate at
`σ = []` in place of `termCorrB`): a λ-bound variable stands for its kernel variable; a **live**
`let`'s variable for its value's copy `v'` (the kernel term the variable first meets in the stored
term, `zcopy`), which must occur in the stored term with no binder between (through applications
and projections, `SubAt0`), the value corresponding to `v'` and the body to the stored term with
the variable standing for `v'`; a **dead** `let`'s variable (one that meets no kernel term) stands
for nothing (`none`). `Runs` and the environment relation carry `σ` (`RelEnv φ ρ σ ρk`: a slot whose
variable stands for `e` is related to `e`'s denotation, a dead `let`'s slot to nothing), and the
fundamental lemma has three `let` cases: relevant (the value runs against its copy, which denotes
because the stored term does and no binder is between), irrelevant (SrcEval binds `irr`, related to
the copy's denotation), and dead. **Why a dead `let` costs nothing**: adequacy speaks only of
returned values. A dead `let`'s value is never run by the proof and nothing is asked of it (no
correspondence, no site, no denotation): if SrcEval's evaluation of it is stuck or diverges, the run
returns nothing and there is nothing to prove; if it returns, the value is bound to a slot that no
variable of the stored term reads. On the corpus all 7 dead `let`s are irrelevant, so SrcEval binds
the placeholder and evaluates none of them (correcting an earlier note that said SrcEval evaluates
them). The instance walk is not relaxed by this: `evalConsts` (and so `instWalk`, `InstClosed`,
`instCheckB`, `okClosedB`) reads a `let`'s value wherever the `let` is relevant, dead or not, so the
restriction stays fail-closed. The landed root theorems keep their text and axiom sets (the fence
re-asserts them); their meaning widens only for programs with `let`s, through `groundCheck`,
`evalSites` and `evalConsts`, and `corrSB_of_termCorrB` proves that a let-free closed run term the
old correspondence accepted is still accepted. **Refused**: a *deep* `let`, whose variable meets
its copy only under a binder (there the copy denotes only for members of the binder's domain, which
may be empty), and string literals (step S). What that costs on the corpus: of the 67 constants the
let-free correspondence refused, `corrSB []` accepts 61; 3 are string literals (`strings` c262,
`panic` c363, c322; numbered at today's loads) and 3 hold a deep `let` (`arity` c597, `closures` c272 and c19), of two shapes:
the closure a function returns (`λx. let y := …x…; λz. …y…z`: c597, c272) and the minor premises of
a `match` (`let r := f n; match … with | … => …r…`: c19). `arity` is refused at `valueCorr` by c597,
which one of its 25 roots reaches; `closures` is also refused for other reasons. **The direct route
is not extended through a `let`**: it refuses every site `evalSites` lists under one
(`termRefused`'s `let` case, `evalSitesP`; 405 of the 1,103 sites of `panic`'s `withPanic`), so for a program with
`let`s those sites are in `SitesOkRes`, a hypothesis of the families that take it, or must be
accepted by `headRegimeResB` in 1a's family without a typing hypothesis (`rootSound_678G`). That
family has a gap, which 1b's (`rootSound_678AG`, above) closes: at the sites under a `let` in the family closures `headRegimeResB` refuses 96 of
5,437 site-profile instances (`natural` 74, `scalar` 12, `closures` 6, `prime-count` 2, `panic` 2;
measured before step C, `GR-3k-oA`), each one with a constant head whose stored type is a `∀` only
after unfolding a definition (the `DecidableEq Bool` instance among them); 1b (a head's type read
through δ and β) decides all 96 after the merge, the kernel typing each in the graph regime. So with step C alone `fields254` and `machines` pass every family;
`natural` passes `groundCheck` and the families that take `SitesOkRes` as a hypothesis, and not
`rootSound_678G_of_check`; with 1b it passes `rootSound_678AG_of_check`. `groundCheck` accepts 37 of the 50 closures (`fields254`,
`machines`, `natural` added); per closure, see **The corpus after step C** below. In
`tests-grounding`: the 61 constants by closure, and the 6 refused by name with the reason; the
false conjuncts of the eleven closures still refused that hold them; the three newly accepted
closures among the accepted ones (`noCanonB`, `noCanonAB`, `instCheckB`, `litDefsB` true;
`headRegimeResB` true on 36 of the 37, false on `natural`); on `fib`'s root, a live `let` around
its value and a dead one before it accepted (SrcEval still reads back `55`), the live one's value
not its copy refused at `valueCorr` alone, a `let` used only under a λ refused at `valueCorr` alone
(deep); on `OS16-plain`, a constructor at a disagreeing level as a dead `let`'s value accepted by
every conjunct of the check and refused by `instCheckB`.

**The corpus after step C** (`GR-3m-cA2`, `cB2`, at the merge of `a387aa3b8`: the library's own
check, `instWalk`/`instCheckB`, `noCanonB`, `noCanonAB`, `litDefsB`, `headRegimeResB` and
`sitesDirectB` on each of the 50 closures that load, all non-declined roots at once). The 14 that
hold a `let` in a run term of their checked set; "678" is `groundCheck ∧ noCanonB ∧ litDefsB`,
"678A" adds the instance set, "678G" adds `headRegimeResB` (no typing hypothesis), "678AG" adds 1b's
`headRegimeSB` instead (no typing hypothesis, every run-term site typed from `graded`); "sites" are those
the direct route refuses (all of them under a `let` but `strings`' 4 and `diag`'s 16), which are
`SitesOkRes` for the Laws, 678 and 678A families:

| Closure | `corrSB []` (of the constants the let-free check refused) | False conjuncts | Families | `headRegimeResB` refused instances (sites) |
| --- | --- | --- | --- | --- |
| phase1-boundary/fields254 | 1 of 1 | — | Laws, 678, 678A, 678G, 678AG | 0 (13) |
| phase1-machines/machines | 3 of 3 | — | Laws, 678, 678A, 678G, 678AG | 0 (724) |
| phase1-machines/natural | 4 of 4 | — | Laws, 678, 678A, 678AG | 74 (1,191) |
| bench-k1/sum-loop | 3 of 3 | `eqnShape` | — | 0 (95) |
| bench-k1/collatz | 3 of 3 | `eqnShape` | — | 0 (96) |
| bench-k1/prime-count | 3 of 3 | `eqnShape` | — | 2 (129) |
| phase1-scalar/scalar | 12 of 12 | `eqnShape` | — | 12 (1,260) |
| phase1-decline/loops | 4 of 4 | `eqnShape` | — | 0 (213) |
| phase1-resource/resource | 4 of 4 | `caseRec`, `eqnShape`, `caseShape` | — | 0 (214) |
| phase1-decline/strings | 7 of 8 (c262: a string literal) | `noWord`, `caseRec`, `proj`, `valueCorr`, `caseShape`, `caseProg` | — | 10 (388) |
| phase1-decline/panic | 2 of 4 (c363, c322: string literals) | `noWord`, `proj`, `valueCorr` | — | 2 (405) |
| phase2-closures/closures | 4 of 6 (c272, c19: deep `let`s) | `caseRec`, `eqnCorr`, `valueCorr`, `caseShape` | — | 6 (201) |
| phase2-arity/arity | 0 of 1 (c597: a deep `let`) | `valueCorr` | — | 0 (8) |
| src-diag/diag | 11 of 11 | `declOk`, `recShape`, `notOpaque`, `proj`, `caseShape`, `caseProg` | — | 38 (588) |

The other 36 hold no `let` and keep their verdicts: 34 accepted (every family; `erase` and
`OS16-plain` not "678", which needs `noCanonB`), `admit` (`stored`) and `sparse` (`declOk`) refused.
Totals over the 50: `groundCheck` 37 (34 before step C), "678" 35, "678A" 37, "678G" 36 (`natural`
out), "678AG" 37 (1b; `GR-3n-p1`, at the merge of step C, which reproduces the other four totals),
"678AGp" 42 (step Ap, below: every check read on `selEnv`; `GR-3n-p3`), 43 since step E0 (below:
`resource`; `GR19-p6`, every other verdict unchanged); since step C's closure-capture case (below)
`arity` in every family: `groundCheck` 38, "678" 36, "678A" 38, "678G" 37, "678AG" 38, "678AGp" 44
(`GR19-p7`, every other verdict unchanged); the witness shape (below) moves no closure between
families (`GR20-y2`). `okClosedB` and `instCheckB` with the walk reading `let`s: true on all 50; the
instance sets grow where `let`s are (`sum-loop` 3 → 62, `machines` 47 → 72, `natural` 62 → 72,
`diag` 128 → 289). The five `for`-loop closures are then refused at `eqnShape` alone (step Ap).

**`autoParam` binders in an `eqn` function's type (step Ap, since 2026-11-13).** `eqnShape` asks an
`eqn` function's stored type to be `∀ Ds, R` over its equation theorem's own binder domains. The
`for`-loop function `Std.Legacy.Range.forIn'.loop` has a binder `autoParam.{0} (j ≤ …) stx` where its
equation theorem binds the bare `j ≤ …`, so `eqnShape` is false on the six closures with a `for` loop
(`sum-loop`, `collatz`, `prime-count`, `scalar`, `resource`, `loops`), at that binder only. The two
domains denote alike by δ at `autoParam` (its value `λ α stx. α`, both data `never`) and β twice,
each argument in its λ's domain by `graded` at the function type's own node (`beta_peel`, 1b): **so
the agreement needs `graded`**. Without its memberships the function's domain can be empty (a
graph-regime λ applied off its domain gives `∅`) while the equation body's λ ranges over the
selected argument, and the `eqn` lemma's equality fails. Ap therefore belongs to the family over six
fields only; the five-field families and 1a's keep refusing those six `eqn` entries (their check
reads the stored reading, where `eqnShape` is false). **Transport, not a new shape**
(`IxCCGrounding/SelRetype.lean`): no landed definition changes (`EqnShape`, `RunPair`,
`GroundFacts`, `groundCheck` keep text and meaning). The check reads `selEnv`, the reading with each
`eqn` function's stored type replaced by `∀ Ds, R` where the two agree binder by binder up to
**selector domains** (`SelDom`: equal, or `D.{vs} b₀ … b_{k-1}` with `D` a stored definition whose
value is `λ x₀ … x_{k-1}. x_j`, every λ's datum `never`, and `b_j` the theorem's domain; `autoParam`
and `optParam` are such, with `j = 0`; no role pin), decided by `selTeleB`. A model of the reading with
`defn_value` and `graded` is a model of `selEnv` with the same `cval` (`model_selRetype`: a retyped
constant's `mem` by `selTele_den`), the same denotations (`denotes_selRetype`: a retyping keeps names,
level parameters and projection tables), #678's five fields (`laws678_selRetype`) and `graded`
(`gradedLaw_selRetype`), so 1b's root theorem on `selEnv` gives the conclusion for the reading:
`rootSound_678AGp_of_check`, every check on `selEnv`, `rootSound_678A`'s conclusion (pinned). The
check's new reading of `eqnShape` is `eqnShape` on `selEnv`. **One approved statement was false as
written**: `selEnv` first retyped every constant of a target's name, the agreement having been checked
against the first such constant's type only (`find?` reads the first), so `selRetype_selEnv` failed
on a reading with two constants of one name; repaired by retyping a constant only if the agreement
holds of its own type (`selEnv_unrepaired_refuted` checks the counterexample, `selEnv_repaired_ok` the
repair, on a two-constant reading). Measured before proving (GR16's `Ap.lean`): of the 78 `eqn`
entries of the 50 closures the strict shape fails at exactly the six, and the kernel finds the two
domains definitionally equal at all six. In `tests-grounding`: `selEnv` retypes exactly the six
`for`-loop functions and moves only their `eqnShape` (false to true), nothing on the other 44
closures; on each of the six, three planted controls are refused (the selector's value made
`λ α s. α → α`, its first λ's datum made a proposition, the selected argument made `Nat`); the family
over six fields on `selEnv` holds on 42 closures: the 37 the check accepts and `sum-loop`,
`collatz`, `prime-count`, `scalar`, `loops` (`resource` then still refused at `caseRec`, `caseShape`;
admitted since step E0, below: 43).

**A `case` entry whose recursor is of kind `empty` (step E0, since 2026-11-13).** SrcEval fires a
`case` head by its recursor's kind, and at kind `empty` it traps (F4 at `.cases`, as at a raw
recursor of class `empty`): a run that reaches such an entry returns no value, so the fundamental
lemma never asks F5 there and no shape need be read. The check's `caseRec` admits the kind `empty`
beside `ordinary` (its arity condition unchanged), and `caseShape` and `caseProg` hold at such an
entry without reading a shape (the corpus's one, `Empty.casesOn`, has no constructor, so its shape
fails `CaseStored`'s `0 < nM`). `Faith.caseRec` says "ordinary or empty"; `CaseFacts`,
`CaseFactsRead` and `FundHyps.cases` (F5's meaning) are asked only at entries of kind `ordinary`, and
the fundamental lemma's F5 case discharges `empty` by the trap. No root theorem's text or axiom set
changes (fence unchanged, 312); the definitions they read (`groundCheck`, `Faith`, `CaseFacts`,
`CaseFactsRead`) are satisfied by more programs, so each root theorem holds of more programs with
its conclusion unchanged. **Of a run that traps, adequacy says nothing**: every root theorem assumes
that SrcEval returns a value (`run p k root xs = .ok v`), and its conclusion is about the value read
back; a trap is SrcEval's `.trap`, which the object reports as failure status 4 (`Recheck.sound`'s
part, not grounding's). Measured: the one such entry on the corpus is `Empty.casesOn` in
`phase1-resource/resource` (root `Resource.trapEmpty`, `nomatch` on `Empty`); on both of the
manifest's arguments every level from SrcEval to ByteEval traps and the native test executable exits
with status 4 (`GR19-t1`); the six-field family on `selEnv` holds on 43 of the 50 (`resource` added,
every other closure's verdicts unchanged; `GR19-p6`). In `tests-grounding`
(`IxCCTests/Grounding/CaseEmpty.lean`): the entry is `resource`'s only one of kind `empty`, its
recursor stores no rule, `caseRec`, `caseShape` and `caseProg` hold at it; the check's false
conjuncts are `eqnShape` alone on the reading and none on `selEnv`; at the root every decided
hypothesis of `rootSound_678AGp_of_check` holds (with the root as `instCheckB`'s seed) and SrcEval
traps on `0` and `7`; three controls on the entry are refused (its recursor's kind made `ordinary`:
`caseShape`; made `subsingleton`: `caseRec`, `caseShape`; the stored `casesOn` given the type
`Sort 0`: `caseRec`).

**The closure-capture shape of a deep `let` (step C's `letClo`, since 2026-11-13).** A `let` whose
body is a λ and whose copy (in the `let`'s context, as `zcopy` lowers it) occurs, lifted past the
λ, in the λ's body with no binder between: `λa. let k := a * a; λb. k + b` (`arity`'s `main11`,
`closures`' `storedApply`). SrcEval evaluates the value at the `let` (it is strict) and returns a
closure; the copy need not denote in the `let`'s context, since the λ's domain may be empty, so
the value cannot be related there. **The closure relation is weakened where nothing can be said**:
`RelV.clo` relates a closure's environment only at the members of its λ's domain (its premise
`RelEnv φ ρ σ ρk` became `∀ XA x, Denotes … ρk A XA → x ∈ˢ XA → RelEnv φ ρ σ ρk`); its one reader,
`apply_clo`, applies the closure to a member, and every other producer has the environment
unconditionally. At the `let`, for each member `x`, the value runs at `push x ρk` against the lifted
copy (the fundamental lemma's own hypothesis on the value's `Runs`, `relEnv_liftAll`), and `den_lift`
brings its denotation back to `ρk`. `Runs` and `TermCorrS` gain a constructor each (`letClo`: the
value corresponds, and runs where the `let` is relevant, in the λ's context against the lifted copy;
the λ with the variable standing for the copy); `corrSB` tries the shape only after the live case
fails (`cloShapeB`); `evalSites` and the walks that mirror it (`evalSitesP`, `allSites`, 1b's
`evalSitesPs` and `spinesPs`) list the value's sites in the λ's context at the lifted copy
(`cloSite?`). No root theorem's text or axiom set changes; two lemmas are new (`cloShapeB_lam`,
`cloSite?_spec`; fence 314). **What `SitesOkRes` now asks on a program of this shape**: typing at
the value's sites inside the λ, where the kernel typed them (the direct route refuses every site under
a `let`, so they join the refused ones); on every program the check accepted before, the new branch
of `evalSites` never fires (it needs a copy not at depth 0, which `corrSB` refused), so `SitesOk` and
`SitesOkRes` are unchanged there. Measured: 1a's and 1b's readings decide every new site of the
corpus (`arity` c597: 8 sites, 2 spines; `closures` c272: 20 sites, 6 spines; none refused, the kernel
typing each in the graph regime; `GR19-c1`), so `arity` joins every family (`groundCheck` 38, "678"
36, "678A" 38, "678G" 37, "678AG" 38, "678AGp" 44; every other closure's verdicts unchanged, and
`closures`' root `storedApply` passes every decided hypothesis of `rootSound_678AGp_of_check`;
`GR19-p7`); `closures` stays out (`caseRec`, `caseShape` at `PUnit.casesOn`; `eqnCorr` at c19, the
minor-premise shape; 1b's η-short sites). In `tests-grounding` (`IxCCTests/Grounding/LetClo.lean`):
on `arity` exactly `main11` is accepted by the closure case and refused by the live case alone,
every conjunct and 1a's and 1b's decisions hold, every decided hypothesis of
`rootSound_678AGp_of_check` holds at the root and SrcEval reads back `13` on `(3, 4)`; on `closures`
exactly one constant is accepted by the closure case, one run pair is still refused (c19), the false
conjuncts are `caseRec`, `eqnCorr`, `caseShape`, and at `storedApply` every decided hypothesis holds
and SrcEval reads back the manifest's four values. One recorded expectation flipped
(`IxCCTests/Grounding/Zeta.lean`): the plant `let x := v; λ _. x` against the stored `λ _. v` on
`fib`'s root, recorded as refused at `valueCorr` alone (deep), is this shape and is now accepted,
every conjunct true, the live case alone (`corrSBLive`) still refusing it; three plants stay refused
at `valueCorr` alone: the copy under a second binder, a body that is not a λ, a copy that is not
the value.

**The value relation takes the program (since 2026-11-13; a refactor with no change of meaning).**
`HeadAt`, `RelV`, `RelSlot`, `RelEnv`, `RelSlots` and `RelVs` take the program SrcEval runs as a
parameter, which no constructor reads yet. A special head's meaning is the program's: `.cases c`
names its constant, and the word head `.word w op` of stage W1 names none (its operation's meaning is
the stored theorem of a table entry, `word w op thm`), so the word case relates a word head through
the table. Statements that mention the relations changed text by the parameter only (`CaseFires`,
`enum_arg`, `const_of_check`, `const_of_check_of_sitesOk`, `const_of_check_noCanon`,
`const_of_check_678` and the fence's `example`s that pin them); no root theorem's text and no axiom
set changes.

**The minor-premise shape of a deep `let` (the witness shape, since 2026-11-13).** A `let` whose copy
is not at depth 0 and not of the closure-capture shape, reached from the `let`'s kernel term through
applications, projections and λs whose domains are closed level-free constants: a `match`'s minor
premises `λ (_ : Unit). … x …` (`src-words`' `let x := a.toUInt8; …; match op with …`, two per
function) and `λ (_ : Nat) (_ : Nat). … x …` (`closures`' `coreKnot`). The copy need not denote in the
`let`'s context (a λ's domain may be empty), but **where every domain on the path has a witness** (a
stored constant whose stored type is exactly that domain, a member of its denotation by the model's
`mem`), every environment of the `let`'s context extends to one of the λs' context that agrees with
it past them (`ctxExt_of_wits`); there the value runs against the copy lifted past the λs (the
fundamental lemma's own hypothesis on the value's `Runs`, `relEnv_liftN`), and `den_lift` brings the
denotation back, so the variable's slot is related unconditionally, as a live `let`'s. **No change to
`RelV` or `RelEnv`.** `TermCorrS` and `Runs` gain a constructor each (`letWit`: the path the search
finds, `witSite?`, its specification `UnderLams`; the value corresponding, and running where the
`let` is relevant, in the λs' context against the lifted copy; `Runs.letWit`'s witness premise is
that every environment satisfying the `let`'s context extends, so `Runs` names no stored constant);
`corrSB` tries the shape only after the live case and the closure-capture case fail (their shapes
decide which case applies, so nothing accepted or refused before changes); `evalSites` and its mirrors
(`evalSitesP`, `allSites`, `evalSitesPs`, `spinesPs`) list the value's sites in the λs' context at the
lifted copy. **`groundCheck` gains a conjunct, `letWit` (26)**: on each run pair, every domain on the
path of a `let` of this shape (`witDoms`) is exactly the stored type of a stored level-free
constructor or definition (`witnessB`); `GroundFacts` gains the field `wits`, and `runs_of_corr` one
hypothesis, threaded down its induction. Wherever the check held before, `letWit` holds: `witDoms`
collects domains only at `let`s of this shape, which `corrSB` refused. No root theorem's text or
axiom set changes; nine lemmas are new (fence 323). **What `SitesOkRes` now asks on a program of this
shape**: typing at the value's sites in the λs' context, where the kernel typed them (the direct route
refuses every site under a `let`); on every program the check accepted before, the new branch never
fires, so `SitesOk` and `SitesOkRes` are unchanged there; 1a's and 1b's families decide the new sites
themselves. Measured (`GR20-y2`, 52 closures with `src-words`): 1a and 1b decide every new site
(`closures` c19: 1 site, 1 spine; `src-words`: 8 and 8; none refused); no closure changes family
(totals unchanged); `closures` loses `eqnCorr` (still `caseRec`, `caseShape` at `PUnit.casesOn`, and 1b's
η-short sites), its root `knot` passes every decided hypothesis of `rootSound_678AGp_of_check`;
`src-words` loses `valueCorr` and is refused by `noWord` alone, on the closure and at each of its four
roots. In `tests-grounding` (`IxCCTests/Grounding/LetWit.lean`, and in the 1b part's pass over the
51): `letWit` true on all 52, nothing accepted with step C refused, the witness case alone accepting
exactly `closures` c19 and `src-words` c619, c229, c803, c520; at `knot` SrcEval reads back the
manifest's five values; on `fib`'s root the shape at depths 1 and 2 accepted (SrcEval `55`), a
non-constant domain (`Nat → Nat`) and a copy under a `∀` refused at `valueCorr` alone, a closed
constant domain with no stored constant of its type refused at `letWit` alone, and the live and
closure-capture plants never reach the witness case; on `src-words` the witness `Unit.unit` with its
stored type replaced by its domain's unfolding (`PUnit.{1}`) refused at `letWit` alone. Recorded
expectations moved: `closures`' refused run pairs (c19 → none) and false conjuncts (`eqnCorr`
gone, in `LetClo` and `Zeta`); `Zeta`'s `closures` row (5 accepted, c19 refused as deep → 6, none)
and total (55 → 56).

**The word case (step W, since 2026-11-13).** A word entry `c ↦ word w op thm` (stage W1) makes `c`
a special head of SrcEval (F6w: the arguments forced, each read as a word below its width's size,
`asWord?`, or at `ofNat` as a literal; the result the tower `mkWord?` builds of `WordOp.eval`'s
number, or at `toNat` the literal). Its meaning is the stored theorem the entry names: `∀ x y : Nat,
op (ofNat x) (ofNat y) = ofNat' (F x y)` (`Table.wordEqnType`; one binder for a unary operation, at
`toNat` the `Nat` formula itself, at `ofNat` the reducing bridge `ofNat x = ofBitVec (ofFin W
(Fin.mk S (x % S) h))` under `h : Nat.le (Nat.succ (x % S)) S`). **Proved, from the laws the
six-field family already assumes and nothing else** (`Laws678` and `graded`; no new law, no stored
theorem beyond the entries' own): the model fact `wordAccel_of_eqns` (at words below the size, the
operation's set applied to the bridge's towers of its arguments is the bridge's tower of
`WordOp.eval`'s word, or the literal: `mem` of the stored theorem at literals and `eq_of_inhabited`,
the formula by `nat_accel` (`form_den`) and equal to `WordOp.eval`'s number (`spec_val`), the towers
by the bridge at the operation's width and its result's (`ofNat_tow`; the bridge's binder inhabited
by `Nat.le.refl` and `step`, `natLe_mem`)); the result tower related to the bridge's (`relV_mkWord`:
its arguments fit the constructors' stored types by `graded` on the stored bridge, `tow_fits`); a
value read as a word related only to the bridge's tower of its number, whatever its parameter slots
and proof field (`tower_canon`: run terms build towers whose parameters are arbitrary terms; at each
level structure η (`proj_law`) rebuilds the image at the family's own parameter, `BitVec`'s field typed
through the stored projection function `BitVec.toFin` (δ and `mem`), `Fin`'s fields read back by the
projection law and its proof field the proof point because `LT.lt` ends in `Sort 0` (`graded` on
`Fin.mk`'s type)); F6w's meaning `WordFires` from them (`wordFires_of_facts`), a field of the
fundamental lemma's hypotheses, whose word cases (`head_tele`, `head_mem`, F6w in `fire_step`, E8 in
`evalConst_step`) read it through a new head `HeadAt.word` (the table names the constant). **The
plumbing**: `FaithWith` and `GroundFactsWith` take a word clause (field `words`, where `noWord` was);
`Faith` and `GroundFacts` take `NoWord`, so every landed family means what it meant;
`FundHyps.faith` is taken at the clause `True`, the word entries' facts reaching the lemma through
the field `words`. The consumers of the AGp chain have word-generic versions (`rootSound_coreW`,
`fundHyps_of_instW`, `runs_of_sitesInW`, `caseFires_of_agreeW`, `caseFires_of_instW`, `enum_argW`)
and versions over every conjunct of the check but `noWord` (`CheckSans`: `groundFactsW_of_sans`,
`caseFactsRead_of_sans`, `runPair_mem_of_sans`, `headRegimeS_of_sans`); each landed statement keeps
its text and axiom set as a wrapper. **The check `groundCheckW`** is `checkParts` with `noWord`
replaced by the decided conjunct `word` (`wordB`, sound: `wordFacts_of_check`), fail-closed: per
width (decided once), the program's tower pins with their keys, the bridge theorem of the width's
`ofNat` entry with exactly `bridgeK`'s statement over the role key of `Nat.mod`, `Nat.le` and its two
constructors exactly, the tower's stored shapes (`BitVec`, `Fin` never propositions with projection
tables of the tower's constructors, the constructors closed and level-free with graph-regime binders,
`LT.lt` four graph-regime binders ending in `Sort 0`, `BitVec.toFin` the projection function), and
the tower's constructors in the closure (they are runtime references no run term names, so the
closure is taken with them: `wordClosure`); per entry, the head stored with a binder per argument,
the `Eq` basis, both widths' facts, and the theorem's stored statement exactly `wordStmtK` (binder data
read off the stored term, every comparison `decide` of an equality); an entry whose operation is a
decision (no formula) is refused. **`rootSound_678AGpW_of_check`**: `rootSound_678AGp_of_check`'s
statement with `groundCheckW` for `groundCheck` (pinned in the fence). **Adequacy has no boundary at
`2^63`** or at any width's size: the model fact holds at every word below its width's size (`asWord?`
reads no other), whatever the width; the boundary at `2^63` is the object's, whose word representation
returns no value at or above it (a resource failure, never a wrong value), and the source evaluator
never builds a tower out of range (`WordOp.eval_word_lt`). **Measured** (`GX-s2`, `tests-grounding`,
`IxCCTests/Grounding/Words.lean` and the 1b part's pass over the 51): the word family holds on 45, the
44 of the six-field family and `grounding/words` (30 word entries), whose six-field verdict is
unchanged (refused by `noWord` alone); on `grounding/words` every decided hypothesis holds on the
closure with its six runtime references and at each of its seven roots, and on `src-words` (68 word
entries) on the closure with its one and at each of its four roots, so **`src-words` is in the proved
fragment**; twelve planted controls on `grounding/words` (at `UInt64.add`) are each refused by `word`
alone: `ofFin`'s first binder datum a proposition, `Fin`'s projection table removed, `LT.lt`'s result
`Sort 1`, `BitVec.toFin`'s projection field 1, `Fin.mk` out of the closure, the bridge's `x % size`
replaced by `5`, `Nat.le.step`'s result `Nat.le #2 #1`, the theorem's `Nat.mod` made `Nat.div`, its
sides swapped, the head with no binder, the entry relabelled `neg` (the wrong arity) and `decLt` (a
decision). **Not established**: the decisions (`decEq`, `decLt`, `decLe`) are not primitives in stage
W1 and have no model fact; `USize` is not a width; the landed families still refuse every word entry.

**`PUnit.casesOn` at its ordinary instances (step Pc, since 2026-11-13; `IxCCGrounding/PcRoot.lean`).**
A `case` entry whose recursor is of kind `subsingleton w srcs` (`PUnit.rec`: `w = allZero [1]`, a
proposition exactly when the family's level is 0) is refused by every family landed before: the
conjunct `caseRec` admits the kinds `ordinary` and `empty` only, and the shape check asks the family to
be never a proposition (`CaseWF.indSort`, `NeverProp`). SrcEval fires such an entry by its kind at the
instance's levels: where `w` fails, as an `ordinary` entry (F5: the major forced, the rule selected by
its constructor); where `w` holds, by the subsingleton branch (the minor selected without forcing the
major). **The Pc family** is one family on top of the word family: its check `groundCheckWP` is
`checkPartsW` with `caseRec` replaced by `caseRecP` (`caseRecPB`: the landed conjunct at `ordinary` and
`empty` entries; at a `subsingleton`-kind entry the PUnit shape, `punitShapeB`) and `caseShape` by
`caseShapeP` (`caseShapePB`: the landed shape check, without the sort clause at a `subsingleton`-kind
entry); the landed `caseProg` stays (it already reads the shape at every entry not of kind `empty`).
Beside the check, a decided **instance condition** `pcInstB p Inst`: at every instance `(c, ls)` of
the verified instance set whose `case` recursor is of kind `subsingleton w _`, `w.holds ls = false`.
So the proposition instance is refused by the check and never proved; at every instance the theorem
speaks of, the kind is `ordinary`, and F5's meaning there is the canonicity-free route's
(`caseFires_of_agreeWK`: ι at the constructor's own parameters, level agreement from `InstUniform`),
which reads no sort clause. No new law, no new axiom. **The PUnit shape is a restriction, not a
premise of the proof.** `punitShapeB` asks: no field source; no parameter (declaration and shape); no
index; one constructor without fields; `w` exactly the zero condition of the family's stored final sort
substituted at the shape's `indLevels` (compared through `pwNamed`, which reads a Src condition over
positions as the kernel's canonical set of parameter names, `none` when a position is out of range, so
`==` with `Level.zeronessOf` is agreement at every assignment); and each constructor of the family in
the closure annotated `proof` exactly at its stored sort's zero condition. The proof reads none of these
clauses (only that the kind is `ordinary`, `empty`, or `subsingleton` with no field source,
`KindsP`): soundness comes from `pcInstB` and the canonicity-free route, and the clauses keep the
admitted fragment to the shape measured and understood (`PUnit.casesOn`), narrower than what the proof
covers. A family whose zero condition is constantly true (a `True`-like family, kind `allZero []`)
would pass the shape clauses; every instance of it is refused by `pcInstB` (`w` holds at every level),
which is sound, since F5 is asked only at instances. **The plumbing** (as step W's, every landed
statement keeping its text): `CaseWFWith`/`CaseStoredWith` take the sort clause as a parameter
(`CaseWF`, `CaseStored` are abbreviations at `NeverProp`; `caseStoredB` is `caseStoredWithB` at
`neverPropB`); `FaithWithK`/`GroundFactsWithK` take the kinds a `case` entry's recursor may have
(`FaithWith`, `GroundFactsWith` are abbreviations at `ordinary` or `empty`); `FundHypsK` beside
`FundHyps` reads the kind per `Ok` instance (`kindAt`) and asks F5's meaning where an instance is
`ordinary`, with `FundHyps.toK`; the fundamental lemma is proved over `FundHypsK` (`allPK` and its
eight companions) and the landed nine are wrappers through `toK`; the consumers of the chain have
generic versions (`caseIotaGWith`, `caseFires_of_agreeWK`, `runs_of_sitesInWK`, `enum_argWK`,
`rootSound_coreWK`) and versions over every conjunct but `noWord`, `caseRec` and `caseShape`
(`CheckSansK`: `groundFactsWK_of_sansK`, `runPair_mem_of_sansK`, `headRegimeS_of_sansK`).
**`rootSound_678AGpWP_of_check`**: `rootSound_678AGpW_of_check`'s statement with `groundCheckWP` for
`groundCheckW` and one more hypothesis, `pcInstB p Inst = true`; the conclusion word for word (pinned
in the fence). `groundCheck`, `groundCheckW`, the six-field family and the word family are unchanged.
**Measured** (`GR22-s3`, `tests-grounding`, `IxCCTests/Grounding/Pc.lean`): on the 52 closures (the 51
and `src-words`) the word family holds on 46 (45 of the 51) and the Pc family on 47: the same and
`phase2-closures/closures`, whose one `subsingleton`-kind entry (c214, `PUnit.casesOn`, recursor c71
of kind `subsingleton (allZero [1]) []`) is refused by the landed `caseRec` and `caseShape` and passes
`caseRecP` (every PUnit clause) and `caseShapeP`; per root of `closures`, the word family at `knot`,
`composeClosure`, `polyRec`, `storedApply` (c268, c116, c46, c207) as before, the Pc family at those and
at `stateLoop` and `stateLoopSE` (c39, c140, whose only instance of c214 is at `[1, 1]`, where the kind
is `ordinary`). **Controls on `closures`**, each with the unplanted input accepted by the same decision
and the plant shown to change the datum it reads: the instance at level 0 (root c46's instance set with
`(c214, [0, 0])` added and walked closed: `pcInstB` alone false, every other decided hypothesis true;
at c39, c140, c207 the same plant also fails `instCheckB`, by uniformity against `PUnit.unit`'s
instance at `[1]`, recorded); a field (the kind's field sources `[proof]`: `caseRecP` alone, clause
`srcs`); an index (the recursor's declaration with one index: `caseRecP`, clause `ni` and the arity, and
the landed `caseProg`, which already requires `ni = 0` at every `case` entry, so an index cannot be
isolated to one conjunct); the constructor's class made `rel` (`caseRecP` alone, clause `class`); `w`
made `allZero [0]` (`caseRecP` alone, clause `w`); `w` made always (`caseRecP` and `pcInstB`). The
corpus's one other `subsingleton`-kind entry, `strings` c823, is `Eq`-like (two parameters, one index,
a family in `Prop`, one constructor without fields and without a class): refused by the PUnit clauses
`np`, `ni`, `class`; `strings` stays out, false at `[caseRecP, proj, valueCorr, caseShapeP, caseProg]`
(the word family: `[caseRec, proj, valueCorr, caseShape, caseProg]`). **Not done.** (i) *The
proposition instance* (an instance at which `w` holds, SrcEval's subsingleton branch) is refused by the
check (`pcInstB`). It is provable with no new assumption: there the major and the constructor's value
are both the proof point (`mem_univ_zero`, `IxCK/Kernel/SetTheory/Basic.lean`, with `Model.mem`), and
ι (`IotaLaw`, `IotaLawG`, `IotaRule678`) has no sort premise; about three days, in both F5 routes.
(ii) *SrcEval's branch for a subsingleton recursor at a proposition instance has no counterpart among
the kernel's reduction rules for `PUnit.{0}`*: the K rescue (`Red.rescueK`) needs a family whose type
ends in a sort that is syntactically zero, and the η rescue needs `capsNeverZero`; so that branch is
justified by the model only. (iii) Every other `subsingleton`-kind entry stays refused: fields,
indices (`Eq`-like), and `Acc`-like families.

**What is proved, fenced on `propext`, `Classical.choice` and `Quot.sound` or
fewer (`IxCCGrounding/Fence.lean`, 450 exact assertions):**

- *Soundness at a root* (`rootSound`, in `IxCCGrounding.Root`). For every
  program, kernel reading `env`, key map, level parameters, certificate
  annotation and finite set `Sl` of constants with the checked facts
  (`GroundFacts`, `CaseFacts`, `RootFacts`); every set theory and every model of
  `env` with the laws; assuming typing at the application sites the direct
  route (below) refuses (`SitesOkRes`): if SrcEval runs the root on
  first-order arguments to a value whose readback names a kernel term at the
  result type (`FoObs`, its tag checked by `ResultTag`), then, at every level
  assignment, the root applied to the arguments' terms denotes what that term
  denotes. Its instances: `fibRoot` (a root `Nat → Nat`: `fib n` denotes the
  literal SrcEval reads back) and `decideRoot` (a root `Bool` read back as
  constructor `1` denotes the kernel's `Bool.true`).
- *The fundamental lemma from the check* (`allP_of_check`, and its clause for
  constants, `const_of_check`): under the check and `SitesOkRes`, each of SrcEval's
  eight mutual functions returns values related to what their kernel
  counterparts denote, at every clock. F5's meaning at each `case` constant is no
  longer a hypothesis (`caseFires_of_check`).
- *The generic `case` lemma.* Model side (`caseIota`): at a `case` constant whose
  stored `casesOn`, recursor, rules and constructors have the checked shape,
  `casesOn` applied to arguments that fit its type, the last at a graph-regime
  site, with the major the image of constructor `j` at the `case`'s parameters and
  levels applied to as many fields as the constructor has, is minor `j` applied
  to the fields, along a graph-regime chain. By δ on `casesOn`, ι on the
  recursor, β through the rule's right-hand side and through the wrapper
  `casesOn` hands the recursor. SrcEval side (`caseFires_of_shape`): F5's
  meaning, from `caseIota`, the relation and canonicity. The recursor's stored
  type and rules are compared at the levels `casesOn`'s body calls it at
  (`CaseRec`), so a recursor that names its level parameters apart from
  `casesOn`'s (the kernel's reading does so for universe-polymorphic families
  such as `ForInStep` and `List`) has the shape; ι is stated at any
  instantiation, and the recursor's membership in its instantiated type follows
  from `mem` by `den_inst_exact`. The shape as first landed, the recursor sharing
  `casesOn`'s parameters (`CaseStoredNamed`), implies this one
  (`caseStored_of_named`), so every theorem taking the shape is at least as
  strong as before.
- *The equation lemma* (`eqn_den`): a function whose equation theorem is stored
  with the checked shape denotes its equation body. It uses `mem` and
  `eq_equality` only.
- *The run terms run* (`runs_of_sites`, `fundHyps_of`), and *the checks are
  sound* (`groundFacts_of_check`, `caseFacts_of_check`, `rootFacts_of_check`,
  `foArgs_of_check`, `resultTag_of_check`, `boolListed_of_check`).
- *Recursors in the checked set* (G3, parts A and B). SrcEval fires a recursor
  head by its kind at the levels it runs it at: F2 (`ordinary`: force the major
  premise, select the rule by its constructor), F3 (`subsingleton`: the rule's
  fields from index slots, the major not forced), F4 (`empty`: trap). The check
  classifies each recursor of `Sl` on the bytes (`recClassB`): `empty` (no rules,
  kind `empty`), `eqRec` (the built-in `Eq.rec`, with its counts and the kind
  "subsingleton at every level"), `flat` (since part D: kind `ordinary`, no
  parameter, no index, its inductive stored as never a proposition, every rule
  without fields and its body a variable), `noParams` (since part E: the rest of
  those without parameters) and `ordinary` (kind `ordinary` without indices,
  its inductive stored as never a proposition, with parameters);
  anything else is refused. `declOk`
  admits a recursor only in a class of `admittedClasses`, a constant of the
  library that grows as each class's case of the fundamental lemma is proved
  (today `empty`, `eqRec`, `flat` and `noParams`); admitting more only makes the check accept more
  (`groundCheckWith_mono`), and with no class admitted the check is the landed
  one (`declOkB_nil`). A new conjunct, `recShape`, asks every recursor of `Sl` to
  have the checked shape (`RecStored`, `recStored_of_check`): stored as a
  recursor with the Src declaration's counts and level parameters, with the
  same rules (constructor keys, field counts, right-hand sides corresponding node
  for node), and with a stored type that has a binder for every argument SrcEval
  takes; and, at `Eq.rec`, `Eq.refl` and `Eq.rec` stored as F3 there reads them
  (`EqReflBasis`; `EqRecBasis`, since part C: `Eq.rec`'s counts, its type and its
  one rule's constructor and right-hand side compared structurally with the
  expected terms); at a `flat` recursor (since part D), its rules'
  telescopes, the program side and its rules' constructors (`RecTele`,
  `RecProg`, `RecCtorsRaw`, below); and at a `noParams` recursor (since part E)
  those three and its rules' fields, its rule bodies and its rule bodies' sites
  (`RecFields`, `RecBodies`, `RecSites`, below). These facts, with `EqBasis` where `Eq.rec` is, are
  `RecFacts`, which replaces the landed clause of `Faith` that `Sl` holds no
  recursor (`NoRecr`); the landed clause implies the new one
  (`recFacts_of_noRecr`), and so do the facts as parts A and B landed them
  (every recursor of `Sl` of class `empty`, with the checked shape:
  `recFacts_of_emptyOnly`), as part C landed them (every recursor of class
  `empty` or `eqRec`, with the checked shape and the `Eq` bases:
  `recFacts_of_eqRecOnly`) and as part D's first step landed them (every
  recursor of class `empty`, `eqRec` or `flat`, with the facts then asked:
  `recFacts_of_flatOnly`), so every theorem taking `GroundFacts` implies its
  landed statements (`rootSound_noRecr`, `fibRoot_noRecr`, `decideRoot_noRecr`,
  and `rootSound`, `fibRoot`, `decideRoot`, `allP_of_check`, `const_of_check`
  as parts A to D stated them; their texts are unchanged, as are `groundCheck`'s
  signature and its conjuncts: 25 at the tip part E lands on, `noWord` added by the fixed-width words, part E adding none). `RecFacts`, `Faith` and `GroundFacts` are
  in `IxCCGrounding.Facts`, after the decided direct route, so that a recursor
  fact may read it (part E moved them there from `IxCCGrounding.Syntax`, with
  `eqnData?` the other way, in a commit of its own that changed no statement). The
  relation's special heads include recursors (`HeadAt.recr`): a recursor's
  partial applications are related as a constructor's are, its stored telescope
  long enough by the arity fact, and at an `empty` recursor `fire` traps, so a
  run through it returns no value and the fundamental lemma has nothing to show
  (`fire_step`).
- *F3 at `Eq.rec`* (G3, part C; `IxCCGrounding.EqRec`). Model side
  (`eqRec_iota`): `Eq.rec` at its own level parameters, applied to six sets that
  fit its stored type, is the fourth, the minor premise. The major premise lies
  in `@Eq α a b`, so `a` and `b` denote the same set and the major is the proof
  point (`eq_of_inhabited_pt`); `Eq.refl`'s set lies in its stored type, read in
  regime `0`, so it is the proof point too (`eqRefl_pt`), and the major is
  `Eq.refl`'s image at the recursor's own parameters with the index equal to the
  parameter; ι at the one rule gives its right-hand side at the first four
  arguments, and β through it (its λ-domains the type's) gives the minor. No
  regime is read, so no typing of the saturating site is needed. SrcEval side
  (`fire_step`): F3 takes rule `0` with no fields at every level (the class's
  kind condition), and its right-hand side, which corresponds to `eqRecRhs`,
  peeled of four λs is the variable of the minor's slot (`peelLams_eqRecRhs`),
  which is forced: its value is related to the minor's set. It uses
  `Laws.iota_rule` (at `Eq.rec`'s rule, a family that is a proposition: at the
  recursor's own parameters, with the index equal to the parameter, which is
  what the rule computes; no canonicity step, so neither restricted law) and
  two fields of the kernel's model, `Model.mem` (of `Eq` and `Eq.refl`) and
  `Model.eq_equality`, assumptions inherited from any `Model`, not laws of ours
  (the hypothesis table below). In the kernel's own set model in this
  repository all three hold at `Eq.rec`: its interpretation returns the minor
  premise (`eqRecRaTower_app₆`, `IxCK/Kernel/Model/BasisEq.lean`), its rule's
  law is proved (`eqRecLaw`, there), and a member of `eqv a b` identifies `a`
  with `b` and is the proof point (`eqRec_major_collapse`, there); and the
  kernel, on `tak`'s reading, reduces `@Eq.rec Nat 3 (fun _ _ => Nat) 7 3
  (Eq.refl 3)` to `7` and not `8`, types `Eq.refl 3` at `3 = 3` and not
  `3 = 4`, and types `Eq.refl` and `Eq.rec` at exactly `eqReflType` and
  `eqRecType` (probe `GR-3e-k2`, not in the suite).
- *F2 at flat recursors* (G3, part D, first step; `IxCCGrounding.RecFlat`).
  Model side (`flatIota`): a recursor stored with major index and rule prefix
  `mI` (no index), its rules' λ-domains its type's, applied at its own level
  parameters to `mI + 1` sets that fit its stored type, where the major's set is
  the image of rule `j`'s constructor (no parameter, no field, a codomain
  without arguments) at the levels the major domain names, is the set of the
  argument rule `j`'s body, a variable, names: ι at rule `j` (no field, no
  parameter, so its premises on the major's parameters and the constructor's
  indices are about empty lists), then β through the rule's λs (their domains
  the type's; no regime is read). The relation gives the major's set as the
  constructor's image at the assignment the constructor value was built at; where
  the constructor has no level parameters (every measured case: `Bool.true`,
  `Bool.false`) that image is one set at every assignment (`ctorImage_noLevels`,
  by `Laws.cval_params`), so no canonicity is used (`flatIota_noLevels` states
  this case over the two laws it uses, `IotaLaw` and `CvalParams`, not `Laws`,
  and the fundamental lemma takes it there); where it has some, the image
  is moved to the major domain's levels by the restricted `Laws.ctor_canon` at
  the inductive, never a proposition by the class (`ctorImage_canon`; no
  measured flat recursor needs it). SrcEval side (`fire_step`): F2 forces the
  major; a literal major is excluded (only the pinned `Nat` has one, and its
  recursor has a rule with a field, so it is not flat: the program side's `Nat`
  row); a constructor value is of the recursor's inductive, field-less with no
  parameter (the program side and the class), and its rule (by its declared
  index, the program side) has the body `.var i` (the class), which SrcEval
  evaluates as the forced slot `i` of the first `mI` arguments reversed, related
  to the argument β gives. Laws: `iota_rule` and `cval_params`, both proved on
  the side that owes them; `ctor_canon` only at a flat recursor whose
  constructor has level parameters. Tested against the kernel before the proof:
  at every measured flat recursor (`Bool.rec`, in seven closures) and at the
  enumeration recursors of `tags16` and `tags17` (a rule with a field included),
  `Nat.rec` and `List.rec`, each rule at its constructor reduces to its minor
  premise (applied to the fields) and not to another minor's, the application
  typed (probes `GR-3f-q1`, `q3`, `k1`, not in the suite).
- *F2 at recursors without parameters whose rule bodies run* (G3, part E;
  `IxCCGrounding.RecRun`, the case `fire_noParams` of the fundamental lemma).
  The class `noParams`: kind `ordinary`, no parameter, no index, the inductive
  stored as never a proposition, not flat (a rule with fields, or a body that is
  not a variable). SrcEval's F2 forces the major, selects the rule by its
  constructor and **evaluates the rule's body** (peeled of the prefix's and the
  fields' λs) in the slots of the arguments before the major and the fields;
  the fundamental lemma relates that evaluation to the body's denotation through
  `eval`'s induction hypothesis, which asks the body to run (`Runs`). Model side
  (`noParamsIota`): given the major's set as rule `j`'s constructor image at the
  levels the major domain names, applied to fields that fit the constructor's
  type there, ι at rule `j` and β through the rule's λs (the prefix's domains
  the type's, `RecTele`; the fields' the constructor's field types lifted past
  the prefix, `RecFields`) give the recursor applied to the arguments as the
  body's set with the prefix and the fields bound, in an environment that
  satisfies the λs' domains; it takes ι alone (`IotaLaw`). The constructor
  value's image and fields are moved from the assignment and environment it was
  built at to the recursor's: where the constructor has no level parameters
  (every measured case) by level-parameter irrelevance alone
  (`ctorFields_noLevels`), where it has some by the restricted canonicity at the
  inductive (`ctorFields_canon`; no measured closure reaches it); the
  constructor's type closed and covered by its level parameters (`RecFields`)
  is what lets them move. A literal major (at the pinned `Nat`) is `Nat.zero`
  or `Nat.succ` applied to the literal below, as the generic `case` lemma reads
  it. SrcEval side: the body runs (`runs_of_corr` on the whole right-hand
  side, then `runs_peel`): it corresponds to the stored body (`RecStored`), the
  stored rule is closed and denotes (by ι), it names no constant (`RecBodies`),
  and its application sites are typed (`ruleSites_ok`). Two points where this
  differs from the flat class, each sound for the reason given:
  1. *Where the sites are typed.* A recursor whose motive lands in `Sort u`
     stores "a proposition where `u = 0`" on every binder, the major
     premise's and its minor premises' field binders included (a binder datum
     says when the *function* is a proof). So at `u = 0` a rule body's site
     `mⱼ f` is in regime `0`, and the kernel's typing core agrees: at each of
     the 21 accepted rule-body sites measured, its datum holds at the excluded
     profile. `fire` has no `Ok` for the recursor, but it is reached only
     through a graph-regime site at the major premise (`LastSiteOk`), and
     `last_regime` turns that into "the major premise's binder datum does not
     hold at `φ`". So the check walks each rule with the direct route at exactly
     the profiles where that datum does not hold (`RecSites`, `recProfiles`),
     and `φ`'s profile is one of them.
  2. *At which levels the body is read.* `fire` knows no length for the levels
     `ls` SrcEval carries (`HeadAt.recr` gives `LvAt` only), so `profileOf ls`
     need not be a profile of the recursor's level count. The proof reads the
     body at `ls` cut or padded to that count, which `φ` agrees with; nothing
     SrcEval decides in the body changes, because its relevance annotations
     name only level variables below the count (`relsBelow`, in `RecBodies`;
     its universes are below it already, by `TermCorr`), so the sites SrcEval
     may evaluate are the same at both (`evalSites_congr`).
  Laws: the model-side theorem `noParamsIota` names `IotaLaw` alone,
  `ctorFields_noLevels` `cval_params` alone (through `fits_inst`, which reads no
  other law), `ctorFields_canon` the restricted canonicity (no measured case).
  The SrcEval-side case `fire_noParams` names `Laws` whole: the rule body's
  sites are typed through the direct route's soundness (`termRefused_sound`),
  which takes `Laws` and `NatBasis` because its conversion may use δ, ι, the
  projection law and the `Nat` accelerations; on the measured rule bodies
  (`mⱼ f…`, variables applied to variables) the walk performs no reduction, so
  only typing by the context's domains, the binder data's regime and syntactic
  conversion run. (A version of `termRefused_sound` for the no-reduction
  fragment that names fewer laws would mean restating the walk's soundness for
  a smaller walk: more than the hundred lines it would be worth, so it is not
  done.) So, unlike the flat class, this step does not rest on two laws alone.
  Recursion is not admitted: a rule body that names a constant (`Nat.rec`'s
  `succ` rule calls `Nat.rec`) is refused by `RecBodies`, since the constant
  would have to be at an instance the fundamental lemma's `Ok` admits, which
  nothing decides for rule bodies; a `Nat.rec` closure is now refused at
  `recShape` rather than at `declOk`. Tested against the kernel before the
  proof: ι with minor premises that use their fields at every rule of
  `T16.rec`, `T17.rec` and `T125.rec` (the expected value, not the value plus
  one, typed; 474 instances) and of `Nat.rec` (8), and at `diag`'s
  four-constructor recursor, whose last rule has four fields of different types
  (`Bool`, `Nat`, `Int` and a proof of `0 < n`, given as a kernel free variable
  of that type): each rule's value, not the value plus one, not another rule's,
  typed (63 instances; probes `GR-3g-q1` to `q4`, `k3b`, not in the suite).
- *The direct route* (`IxCCGrounding.Direct.*`, G2a). A Boolean check run on
  the bytes beside `groundCheck`, `sitesDirectB` (not one of its conjuncts, so
  the landed negative controls stay exact; since G3's part E `groundCheck` also
  runs the same walk on the rule bodies of `noParams` recursors, inside
  `recShape`, where a refused site refuses the closure: no typing hypothesis is
  kept for a rule body), decides that the application sites
  SrcEval may evaluate are typed, reading types off stored and context types
  and comparing them by a small conversion: equality up to what the denotation
  does not read (levels by `Level.simplify`, the collapse of `imax a a` to `a`
  and max-plus forms, binder data at the profiles, a literal against its
  constructor form), β through a λ-telescope with each argument checked, δ, the
  projection of a constructor at a structure stored as never a proposition, ι
  at a recursor of an inductive without indices whose major premise reduces to
  a constructor or a literal (the recursor's arguments up to the major fit its
  type, the constructor's arguments fit its own, the major's parameters are the
  recursor's), and a `Nat` primitive on arguments that reduce to literals; a
  string literal is typed through its constructor form (`Denotes`' `strLit`
  rule). It looks constants up in a hash table of the kernel's reading built
  once per closure (`KTab`; a lookup in it is `Env.find?`, `KTab.get_of`).
  Its soundness (`direct_sound`, `spine_sound`, `termRefused_sound`,
  `directFacts_of_check`) uses five laws and rules of `Denotes`: `defn_value`
  (δ), `cval_params` (through `den_inst` and `den_inst_exact`, wherever a stored
  type or value is read at the levels of a use), `proj_ctor` in its restricted
  form (the projection step asks that the structure be never a proposition),
  `iota_rule` (ι) and `nat_accel` (the primitives); not `ctor_canon`. The last
  two entered with the widening (G2b): before it the direct route used neither,
  so the set of laws its soundness rests on grew. Of the five, `proj_ctor` and
  `nat_accel` are derived from #678's fields `proj_law` and `lit_ops` (the latter
  under the checked premise `LitDefs`), which #678 is to prove (the table below).
- *Typing only where the direct route refuses* (`SitesOkRes`, implied by
  `SitesOk`): `allP_of_check`, `const_of_check` and `rootSound` take it, their
  landed forms over `SitesOk` kept as corollaries (`…_of_sitesOk`); where the
  check refuses no site (`DirectFacts`, from `sitesDirectB` by
  `directFacts_of_check`) it holds outright (`sitesOkRes_of_direct`). **`fibRoot`
  and `decideRoot` take `DirectFacts` and have no typing hypothesis**: besides
  the laws, the run and the root's denotation they speak about, their
  hypotheses are facts the checks decide on the bytes (`GroundFacts`,
  `CaseFacts`, `RootFacts`, `DirectFacts`, and for `decideRoot` `BoolListed`
  and `ResultTag`). On both subjects `sitesDirectB` is true
  (`tests-grounding`). The suite also asks the kernel's own typing core, at
  every site-profile instance the check accepts (68 on `fib`, 101 on
  `decide`), whether the site is typed in the graph regime: it agrees at every
  one; and at each of the 11 and 17 pairs of an accepted site and a profile at
  which the kernel's binder datum is a proposition, the check refuses the site.
  It does the same on three closures of the corpus that exercise the widening:
  `tags16` (ι, `Nat` arithmetic on literals, `imax u u`: all 200 sites accepted,
  the kernel agreeing at all 214 instances), `panic` (25 string literals: all
  762 sites accepted, the kernel agreeing at all 959 instances) and
  `OS16-plain` (every conjunct of `groundCheck` true, a `List.casesOn` whose
  recursor names its level parameters apart).

**Its hypotheses, each with who discharges it.** This is how far the landed
theorem is from the grounded statement of the [spine](end-to-end.md#the-shared-spine).

| Hypothesis | What it says | Who discharges it | Scheduled |
| --- | --- | --- | --- |
| `Laws.defn_value` | δ: a stored definition denotes what its value denotes | the IxVM side: the field `Model.defn_value` (`jcb/ixvmc-std-model`, proved) | done there; becomes a field here when their `Denotes.lean` lands on `main` |
| `Laws.iota_rule` | ι: every stored recursor rule computes, its right-hand side denoting (their `IotaLaw`, copied verbatim) | the IxVM side: `Model.iota_rule`, proved | as δ; consumed by the generic `case` lemma, since G2b by the direct route's ι step, and since G3's part C by F3 at `Eq.rec` (`eqRec_iota`: at a family that is a proposition, at the recursor's own parameters and with the index equal to the parameter, which the kernel's own model proves for `Eq.rec`, `eqRecLaw`), and since G3's part D by F2 at field-less recursors without parameters (`flatIota`: `Bool.rec`, a family never a proposition, at the recursor's own parameters; the kernel's own model proves the rule law for canonical rules, `iotaRulePlain`, `IxCK/Kernel/Model/IotaRulePlain.lean`), and since part E by F2 at the other recursors without parameters whose rule bodies name no constant (`noParamsIota`: `T16.rec`, `T17.rec`, `T125.rec`, families never propositions, at the recursor's own parameters, a rule with a field; tested in the kernel with minor premises that use their fields, and at a rule with four fields of different types) |
| `Laws.cval_params` | a constant depends on the level assignment only through its own parameters | the IxVM side: `Model.cval_params` | as δ; consumed wherever a stored type or value is read at a use's levels (`den_inst`), and since G3's part D at a flat recursor's constructor without level parameters, whose image is then one set at every assignment (`ctorImage_noLevels`: every measured flat recursor), and since part E at a `noParams` recursor's constructor without level parameters, whose image and fields' fit then move to the recursor's assignment with no other law (`ctorFields_noLevels`: every measured `noParams` recursor) |
| `Laws.proj_ctor` | the projection of a constructor, in value form (`ProjCtor`), **at a structure that is not a proposition** (its stored sort nonzero at the constructor's assignment). In a proof-irrelevant set model the image is then the field tuple, read at position `i + off` | the IxVM side: #678's field `proj_law` (`ProjLaw`, `jcb/ixvmc-int` at `d4c079de2`), from which `projCtor_of_projLaw` derives it (since 2026-11-12; no other law) | a field there, to be proved there; copied here (`Laws678`) until the ingest. Supplied at each use by `Faith.projSort` (the `proj` conjunct) |
| `Laws.nat_accel` | the fifteen `Nat` operations on all literals, `Bool` results included (`NatAccel`) | the IxVM side: #678's field `lit_ops` (`NatLitLaw`, at `d4c079de2`), from which `natAccel_of_litOps` derives it at a reading where every `Nat` role stored is a definition (`LitDefs`, decided by `litDefsB`, true on every closure that loads) (since 2026-11-12) | a field there, to be proved there; copied here (`Laws678`) until the ingest; consumed by the fundamental lemma's primitives and, since G2b, by the direct route's `Nat` step |
| `Laws.ctor_canon` | constructor canonicity across parameters and levels (`CtorCanon`), **at a family that is not a proposition at either level instantiation**: a constructor image built at other parameters and levels that lies in the family at these is the image at these, its fields fitting there. In a proof-irrelevant set model the image is then a tagged field tuple, which lies in the family at other parameters only if its fields lie in their types there | not scheduled by anyone: the IxVM side (who estimate it at 1–2k lines from the recursor's membership law and ι) or IxCC from that law; asked 2026-11-11 | consumed by the generic `case` lemma for a constructor-valued major; supplied there by `CaseWF.indSort` (the `caseShape` conjunct). Since G3's part D also by F2 at a flat recursor whose rule's constructor has level parameters (`ctorImage_canon`; supplied by the class, whose inductive is never a proposition, and `RecCtorsRaw`), and since part E likewise at a `noParams` recursor (`ctorFields_canon`); no measured closure has either, so on every closure the check accepts F2's model side rests on ι and `cval_params` alone (its SrcEval side at a `noParams` recursor names `Laws` whole, through the direct route's soundness). Measured over the 17 recursors of class `flat` or `ordinary` in the checked sets of the 50 closures that load (per closure; `GR-3f-q1`, `q3`, `q5`): 14 have no parameter and no constructor with level parameters; `List.rec` (in `src-diag/diag` and `phase2-closures/sparse`) and `sparse`'s `Option`-like recursor have both, and F2 there (part D's next step, none of them accepted yet) will need canonicity |
| `Model.mem` (an assumption inherited from the kernel's model, not a law of ours) | every stored constant is a member of what its stored type denotes, at every level assignment | none here: a field of every `Model`; the kernel's model has it from its invariant's `mem_type` (`Model.ofEnvModelM`, `IxCK/Kernel/Model/Denotes.lean`) | done (a `Model` field); consumed by the `eqn` lemma since G1 and, since G3's part C, by F3 at `Eq.rec` (at `Eq` and `Eq.refl`) |
| `Model.eq_equality` (an assumption inherited from the kernel's model, not a law of ours) | `@Eq.{u} A a b` denotes `eqv a b`, the truth value of `a = b`, for `a`, `b` in `A` | none here: a field of every `Model`; the kernel installs `Eq` from its own pins and its model proves the field from its invariant's `eq_law` (there) | done (a `Model` field); consumed by the `eqn` lemma since G1 and, since G3's part C, by F3 at `Eq.rec` (`eq_of_inhabited_pt`: a member of an equation's proposition makes its sides equal and is the proof point) |
| `groundCheck … = true` | every decidable fact of the closure: `GroundFacts` (the faithfulness clauses, the fragment, the recursors of `Sl` in admitted classes with the checked shape (`RecFacts`, conjuncts `declOk` and `recShape`), the `Nat` and `Eq` bases, each `eqn` entry's shape, the correspondence and closedness of every term SrcEval runs, `Ok`'s closure) and `CaseFacts` (each `case` entry's shape, conjuncts `caseShape` and `caseProg`) | IxCC: the check, run on the closure's bytes | done: true on the `fib` and `decide (fib 10 = 55)` closures (`tests-grounding`, in `ixcc-grounding`), with negative controls that each falsify exactly one conjunct; on `tak` (whose one recursor is `Eq.rec`) true since G3's part C (refused at `declOk` alone with only the class `empty` admitted), with six controls that each make exactly `recShape` false: `Eq.rec`'s rule, its type's arity, `Eq.refl`'s type; for `EqRecBasis` alone (`RecStored` still true) `Eq.rec`'s rule made `λ α a motive refl. a` in the reading and the program alike and its major premise's domain made `@Eq α b a`; and its level-parameter list reversed (refused by `RecStored`, whose rule correspondence reads the levels; `EqRecBasis` does not read the list); on `strictAndOr` (whose one recursor is `Bool.rec`, class `flat`) true since G3's part D (refused at `declOk` alone with the classes of part C), with controls on `Sl` cut to `Bool.rec` and `Bool`'s constructors (the closure's `Bool.casesOn` reads the same stored recursor, so on the whole `Sl` they also falsify `caseShape`): a rule's λ-domain changed in the reading and the program alike (exactly `recShape`, by `RecTele` alone), its two rules swapped alike (exactly `recShape`, by `RecProg` alone), its major premise's domain at one more level (exactly `recShape`, by `RecCtorsRaw` alone), and a rule's body made `0` alike (no longer `flat`; since part E of class `noParams` and **admitted**: the mutation is consistent between the reading and the program, ι in the mutated reading gives the literal SrcEval returns, and the theorems are relative to the environment as stored; refused at `declOk` as parts C and D landed it), and made the constant `Bool.true` alike (exactly `recShape`, by `RecBodies` alone); on `tags16` (whose recursor `T16.rec` is of class `noParams`) true since part E (refused at `declOk` alone with the classes of part D's first step), with four controls on `Sl` cut to the recursor and the constructors, each exactly `recShape`: the field-carrying constructor's stored field type made `Nat → Nat` (`RecFields` alone), that rule's body made `Bool.true` (`RecBodies` alone), made `m₁₅ m₁₅` (`RecSites` alone: the direct route refuses the site) and the major premise's binder datum given a level parameter the recursor does not have (`RecSites` alone) |
| `RootFacts` | the root is in `Sl`, `Ok` at no levels, stored without level parameters at the first-order type `args → res`, its enumerations stored | IxCC: `rootCheck`, run on the closure | done on both closures |
| `FoArgs` | the arguments are literals, or an enumeration's listed constructor | IxCC: `foArgsB` | done on both closures, with a control |
| `ResultTag` | the observed tag names one constructor: every member of `Sl` reading back with that tag whose kernel entry is a field-less constructor has the named constructor's key | IxCC: `resultTagB`, run after the run on the observed result | done on both closures; rejects programs, see below |
| `BoolListed` (`decideRoot` only) | the pinned `Bool`'s listed constructor `1` is the pinned `Bool.true` | IxCC: `boolListedB` | done on `decide`, with a control |
| `sitesDirectB … = true` (`DirectFacts`; `fibRoot`, `decideRoot`) | the direct route refuses no application site SrcEval may evaluate in a run term of `Sl` | IxCC: the check, run on the closure's bytes beside `groundCheck` | done: true on both closures (`tests-grounding`), with two controls that make it false and leave `groundCheck` true, and the kernel as an oracle at every site it accepts; on `tags16` true (with a control that gives `Bool.rec`'s `true` rule the `false` rule's right-hand side and makes it false), on `panic` true since G3's cost fix (a control on `String.ofList`'s type refuses the string literals) |
| `SitesOkRes` (`allP_of_check`, `const_of_check`, `rootSound`) | typing, in the one form it is consumed (an application site in the graph regime with its argument in the domain), at the sites the direct route refuses only | IxCC | empty on both subjects and on every measured closure the check accepts but one (`OS02-plain`, accepted since G3's part C admitted `Eq.rec`: one site, below, where its root theorem keeps this hypothesis). Elsewhere on the corpus (below) the direct route refuses 21 sites in three closures (since G3's cost fix; 22 in four, `tags125` aside, after G2b): 10 conversions that need reduction inside an argument applied to variables, and 11 projections out of a bound variable in recursion compiled through `brecOn`, which need a typing derivation or a model fact the laws do not state ("What the direct route cannot do", below); the kernel types every one |

**Two laws as first landed were false, and the instance theorems said nothing.**
As first landed, `ctor_canon` was stated for every constructor and `proj_ctor`
for every structure. Both are false in a proof-irrelevant set model, where every
proof is the one point `pt`. `ctor_canon`: `Exists.intro (fun _ => True) 1 pt`
is `pt`, fits at its own parameters and lies in the inhabited
`Exists (fun w => w = 0)`, so the law concluded that `pt` proves `1 = 0`; and in
the kernel's own set model (`IxCK/Kernel/SetTheory/Derive/Quot.lean`) `Quot.mk`
built at level `0` is `pt`, which is also a class of `quotSet 1 {ptTag} R`, so
the law concluded `pt ∈ {ptTag}`. `proj_ctor`: at a `Prop` structure with a data
field, such as `Nonempty` (the kernel installs its projection table), the image
is `pt`, every component of `pt` is `pt`, and the law concluded that every value
of the field's type is `pt`. Both grounding subjects' environments hold
`Quot.mk`, so in the kernel's set model `Laws` had no instance for them: `fibRoot`
and `decideRoot` as first landed said nothing there, not only the general
theorems. What is assumed now are the restricted forms in the table above: the
family or structure is not a proposition at the assignments involved, which the
check supplies from a decided fact (`NeverProp`: its stored sort's zero-ness datum
is `never`).

**Not yet shown: that `Laws` has a model.** Nobody has yet shown that `Laws`, in
its restricted form, has a model for any environment. Three fields are proved on
the side that owes them (`defn_value`, `iota_rule`, `cval_params`), two are
derived from fields #678's `Model` states (`proj_law`, `lit_ops`, the latter under
the checked premise `LitDefs`; `IxCCGrounding.Adapt678`), and the restricted
`ctor_canon` is not scheduled by anyone. Until that side's theorem lands, every theorem of this
library is conditional on a hypothesis whose consistency rests on the arguments
written beside each law in `IxCCGrounding/Laws.lean` (and beside each use).

**Why each checked fact is there**, each the counterexample without it:

- *`CaseWF.indSort` (in `caseShape`) and `Faith.projSort` (in `proj`)*: the
  `case`'s inductive, and a projected structure whose constructor is in `Sl` and
  has fields, are stored with a sort that is never zero. Without them the
  generic `case` lemma and the projection case would need `ctor_canon` and
  `proj_ctor` at propositions, where both are false (above).

- *The constructor's field count in `caseIota`* (`Fs.length = cs.nF`, supplied by
  the relation): at `And.casesOn` with a motive into `Type`, the major proof point
  is also `And.intro` applied to its two parameters alone, so with no fields the
  lemma would conclude that `casesOn` returns the minor itself, while ι gives the
  minor applied to two proof points.
- *`CaseWF`, part of `caseShape`*: the shape's induction-hypothesis binders and
  recursive fields are free data, so without `recFields`/`ihs` (each hypothesis is
  the motive at a recursive field, whose domain is the inductive at the `case`'s
  parameters) the wrapper's β at a hypothesis has no justification; without
  `codom` a minor premise's codomain could mention an earlier minor, which
  `casesOn`'s wrapper reads as `casesOn`'s minor and the recursor's premise as a
  wrapper; without `regime` a field binder of a minor could be read in the
  proposition regime while the saturating site is not, and the minor would not
  apply to its fields along a graph-regime chain; without `ctorRaw` (the
  constructor's stored type closed, its level parameters covering it, as many as
  `indLevels`, its codomain the inductive at its own parameters) a constructor
  value built at another assignment and environment could not be moved to the
  `case`'s, where canonicity applies.
- *`FoArgs`, an enumeration argument the listed constructor*: an argument
  constructor outside `Sl` has an unconstrained key. With a second constant
  declared as `Bool`'s constructor `0` and keyed to `Bool.true`, SrcEval runs
  `not` on it to `true` (it selects by the declaration), the kernel to `false`.
- *`ResultTag` over the kernel's reading*: readback names a constructor by its
  declared index and gives tag `0` to a constant not declared as a constructor;
  with the pin `Bool.true` naming such a constant, `Nat.beq 1 1` reads back as
  tag `0`, `false`, where the kernel denotes `true`. A parameterised field-less
  constructor at the same index (`Option.none`) is likewise a different set.
- *`BoolListed`*: nothing else ties the pinned `Bool`'s constructor `1` to the
  kernel's `Bool.true`.
- *The arity fact in `RecStored`* (the recursor's stored type has a `∀` for each
  of the `np + nmot + nmin + ni + 1` arguments SrcEval takes before it fires):
  extending a partial application by one argument at a graph-regime site
  (`apply_pap`) places the argument in the domain of the next binder of the
  head's stored type, so the remaining type must be a `∀` while the head is not
  saturated (`head_tele`). For the other special heads the check already decides
  it (`ctor`, `caseRec`, `prim`); without it for recursors, a recursor whose
  stored type has fewer binders than SrcEval's arity would have partial
  applications the relation cannot extend, and the fundamental lemma's
  application case would not go through. Measured on the 49 closures that loaded (on the reading before the ingress change of 2026-11-12),
  every recursor of every program that has the rest of the shape (1,657 of 1,781)
  has the arity fact too, and so do all 39 recursors of the checked sets
  (`GR-3d-a5`, `GR-3d-a6`).
- *The kind's condition in the class `eqRec`*: SrcEval takes F3 at a
  `subsingleton when` recursor only where `when` holds at its levels, and F2
  elsewhere; the class asks `when` to be "always", so at `Eq.rec` F3 is the only
  rule SrcEval applies. Measured: the table gives exactly that kind at `Eq.rec`
  in all 49 closures that loaded then (`GR-3d-a5`, `GR-3d-a6`).
- *`EqRecBasis`* (in `recShape`, where a recursor of `Sl` is of class `eqRec`):
  `Eq.rec` is stored with major index `5` and rule prefix `4`, its type exactly
  `eqRecType`, its one rule at `Eq.refl` with right-hand side exactly `eqRecRhs`
  (`λ α a motive refl. refl`). ι reads two things the class and `RecStored` do
  not fix. The stored type: ι reads the major premise's domain off it, and the
  proof needs that domain to be `@Eq α a b` (so that a member makes `a` and `b`
  equal and is `Eq.refl`'s image) and the first four domains to be what β
  through the rule's λs needs. The rule's right-hand side: ι returns it applied
  to the first four arguments; with the stored rule `λ α a motive refl. a` it
  returns `a`, not the minor premise, and nothing ties a right-hand side that
  merely corresponds to the program's rule to the minor (the suite's control
  changes both alike: `RecStored` holds and only `EqRecBasis` refuses it). Not
  read, so not checked: the level-parameter list (the proof reads `Eq.rec` at
  its own parameters, where instantiating them is the identity in any order)
  and the rule's field count (ι takes the constructor's, from `EqReflBasis`).
  Measured: true on every closure whose `Sl` holds `Eq.rec` (see the corpus
  paragraph below); the stored `Eq.rec` is the same term in all 49 closures that loaded then
  (`GR-3d-q2` to `q4`).
- *The class `flat`* (decided by `recClassB`): no parameter, every rule without
  fields and its body, peeled of the motives' and minor premises' λs, a
  variable. SrcEval's F2 evaluates the selected rule's body; where it is a
  variable, the value is a forced argument slot, related by the fundamental
  lemma's induction hypothesis on `force`, so the rule body needs no typing of
  its own. A rule with a field has a body that applies a minor premise to the
  field (`T16.c15 (m : Nat)`'s rule in `tags16`), an application site whose
  typing the relation needs: such recursors are of class `noParams` (part E),
  where the facts below make the body run.
- *`RecTele`* (in `recShape`, at a `flat` or `noParams` recursor): every stored rule is a
  λ-telescope of the prefix and its fields whose first `rP` domains are the
  stored type's first `rP` domains. ι returns the rule's right-hand side applied
  to the arguments before the major; β through its λs needs each argument in the
  λ's domain, which `Fits` gives only against the type's binders. A rule
  `λ (motive : D → Sort u) (m₀ : Nat) …` against a type whose second binder is
  `motive false` would apply β at sets outside the λ's domain, where the graph
  gives `∅`. The binder data are not read (β holds in regime `0` too). Measured
  on the 16 recursors of class `ordinary` or `flat` measured in the checked sets (186 rules; `GR-3f-q5` for `sparse`), and, with
  the data, on the 204 rules of the 39 recursors measured in part C
  (`GR-3f-q1`, `q3`; `GR-3d-q3`, `q4`).
- *`RecProg`* (in `recShape`, at a `flat` or `noParams` recursor; as `CaseProg` for a `case`
  entry): every constructor of `Sl` declared of the recursor's inductive has the
  recursor's parameter count, and the Src rule at its declared index is its own,
  with its field count; at the pinned `Nat` the rules are `Nat.zero`'s and
  `Nat.succ`'s. F2 selects the rule by the major's declared index, ι the stored
  rule by its constructor's key; `RecStored` matches the Src rules with the
  stored ones by position only, so with `Bool.rec`'s two rules swapped in the
  program and the reading alike SrcEval would return `true`'s minor premise at
  `false`. The `Nat` row is what excludes a literal major from the flat class,
  and what names the rules a literal major selects at a `noParams` recursor.
  Measured true on all 16 (and wherever `recShape` holds at a flat recursor: on every closure the check accepts).
- *`RecCtorsRaw`* (in `recShape`, at a `flat` or `noParams` recursor; as the `case` shape's
  `CaseWF.ctorRaw`): the major premise's domain is the declared inductive at
  some levels `ls` applied to the recursor's parameters; every rule's
  constructor has the recursor's parameter count and as many level parameters
  as `ls`, and its type ends in the inductive at its own level parameters with
  no index. ι names the constructor at `ls` and asks its codomain to carry no
  index; the relation gives the major's set as the image at the assignment it
  was built at. Where the constructor has no level parameters (and so `ls` is
  empty) that image is the one at `ls` with no law beyond `cval_params`; where it
  has some, canonicity moves it there and reads the codomain's head. Without the
  level count the constructor could not be read at `ls` at all; without the
  codomain conditions ι's index premise and canonicity's family premise fail.
  The constructor's type closed and covered by its level parameters (part of
  `CaseWF.ctorRaw`) is not part of it: it is read only where a constructor has
  fields, and `RecFields` checks it there (part E). Measured true on all 16.
- *The class `noParams`* (decided by `recClassB`, part E): kind `ordinary`, no
  parameter, no index, the inductive never a proposition, not flat. The
  parameter count matters because ι names the constructor at the major domain's
  parameters and the relation gives the constructor value at its own: with
  parameters, canonicity has to move them (part D's next step); without, there
  is nothing to move.
- *`RecFields`* (in `recShape`, at a `noParams` recursor; the approved
  field-domains fact, its rule half): with `ls` the levels the major domain
  names, every rule's constructor is stored with no parameter and the rule's
  field count, its type closed and covered by its level parameters, and at `ls`
  a telescope of that many field binders; the rule's λ-domains after the prefix
  are those binders lifted past the prefix. β through the rule at the fields
  needs each field in its λ's domain; the relation gives the fields as fitting
  the constructor's type at the assignment and environment the value was built
  at, and the type being closed and covered moves that fit to the recursor's
  assignment. A rule `λ motive m₀ … (f : Bool). m₁₅ f` over a constructor whose
  field is a `Nat` would apply β at a set outside the λ's domain. Not the
  minor premise's field binders (the approved fact's other half): the direct
  route checks each site of a rule body against the minor premise's own binder;
  measured true anyway, on all 166 rules of the six recursors without
  parameters in the 50 checked sets (`GR-3g-q1` to `q4`).
- *`RecBodies`* (in `recShape`, at a `noParams` recursor): every Src rule's body
  (peeled of the λs SrcEval peels) names no constant, its relevance annotations
  name only the recursor's level variables, and every stored rule is closed.
  The body runs (`Runs`): a constant in it would have to be at an instance the
  fundamental lemma's `Ok` admits, which nothing decides for rule bodies
  (recursion, `Nat.rec`'s `succ` rule, is refused here); the closed stored rule
  is what makes its denotation, which ι gives at one environment, a denotation
  at every environment; the annotations below the level count are what lets the
  body be read at `ls` cut or padded (point 2 above). Measured: the annotations
  and closedness on all 166 rules; constants in two (`Nat.rec`'s `succ` rule, in
  `strings` and `diag`).
- *`RecSites`* (in `recShape`, at a `noParams` recursor): the major premise's
  binder datum names only the recursor's level parameters, and at every profile
  where it does not hold the direct route refuses no application site of any
  rule (point 1 above). Without it a rule body's site could be untyped, and the
  body would not run. The walk is fuel-bounded (`directFuel`); a fuel
  exhaustion refuses a site (`dInfer`, `dCheck` and head reduction give no
  answer at fuel `0`, and a spine's sites from the first unanswered one on are
  refused), never accepts one. Measured: of the 21 sites in the rules of the
  six recursors without parameters, none refused at those profiles, 13 refused
  at every profile (`GR-3g-q1` to `q4`).

**The class of inductives the `case` shape covers.** `caseShape` is designed to
hold for a `case` constant over an ordinary recursor of an inductive with
parameters, no indices, and recursive fields that are the inductive itself at
the `case`'s parameters (`Nat`, `List`, binary trees, enumerations and
structures); measured, it holds for every `case` constant of the two committed
closures (`Nat.casesOn` among them). It fails, by
design, for indexed families (`Eq`, `Vector`: the shape has no indices), for
nested occurrences (a field `List T` inside `T`) and for recursive fields behind
a function type (a field `Nat → T`, whose induction hypothesis is not the motive
at the field). Such a program fails the check; nothing unsound is admitted.
Widening is G4.
Since the laws' restriction (2026-11-11) it also fails, and the projection case
too (`proj`), for a family whose stored sort can be zero at some assignment:
`PUnit`, a `Prop` structure (`And.casesOn` into `Type`), anything
universe-polymorphic down to `Prop`. Measured on the 20 corpus closures that load
(the nine `bench-k1` ones, `grounding/decide`, five of `phase1-scalar` and five of
`phase1-boundary`): no `case` entry and no structure of a closure's `Sl` is newly
refused; over whole program tables 3 to 7 `case` entries per closure that passed
`caseShape` before now fail it.
Since the recursor is compared at the levels `casesOn`'s body calls it at (G2b),
the shape no longer fails where the kernel's reading names the recursor's level
parameters apart from `casesOn`'s. Measured on the 47 closures other than
`tags125` (`GR-2b-cA` to `cD`): of the 107 `case` entries of the closures' `Sl`,
102 have the shape (85 as landed); over the whole program tables, 905 of 1,699
(339 as landed). At every entry that has it, the kernel's definitional
equality agrees that `casesOn` on each constructor (all arguments free
variables of their stored types) is that constructor's minor premise applied to
its fields, and, where the entry has two or more minor premises, not another one.

**What `ResultTag` rejects on the committed closures.** Both closures' `Sl`
hold `PUnit.unit` (index `0`, no parameters, no fields) beside `Bool.false`, and
`decide`'s also `Eq.refl` (index `0`, two parameters, no fields), so `ResultTag`
fails at tag `0`, at exactly those constants (`tests-grounding` asserts them by
key, on both closures: `PUnit.unit` on `fib`, `PUnit.unit` and `Eq.refl` on
`decide`; until GA this paragraph named `PUnit.unit` alone): on these closures every `Bool` root that returns
`false` is rejected (for instance `decide (fib 10 = 56)`), and every root whose
result type is an enumeration other than `Bool` and that returns its
constructor `0`. Roots returning `true` (tag `1`) and every `Nat` root pass.
Removing it needs a fact the relation does not give: that the value a root of
result type `D` returns is a constructor of `D`.

No model law can simply replace `ResultTag`. The natural one, that distinct
inductive families denote disjoint sets, is false in the kernel's own set model,
which tags a constructor value by its index only
(`IxCK/Kernel/SetModel/TaggedSum.lean`: `inj i a` is the pair of the numeral `i`
and the fields), so `Bool.false` and every other family's field-less
constructor `0` denote the same set.

**The direct route's bounds and cost.** The check runs each run term once
against the set of profiles of its constant's level parameters at which it is
evaluated, so it refuses every site of a constant with more than 8 level
parameters (256 profiles). Measured on the corpus (below; on the reading before ingress read
only what the seeds reach, not re-measured since), the most level
parameters of a constant in a checked set `Sl` is 4 (the `for`-loop closures,
`scalar`, `resource`) and of any constant of a closure's reading 7, so the bound
refuses nothing there. It walks each maximal application spine once. The fuel
(64) bounds depth only: the nesting of checks, each nested argument costing two
levels (its check and its type's inference; three before G2b, when a list
literal of `src-diag/diag` nested deeper than that was refused), so 31 nested
`Nat.succ`s are typed and 32 are not (`tests-grounding`), and the number of
head-reduction steps taken one after another (a δ, ι, primitive or projection
step, or β through a whole λ-telescope: one level each). Width is free: a
spine's arguments and a telescope's (the arguments fitted against a
`∀`-telescope, as ι and the projection of a constructor ask, and β through a
λ-telescope) are each checked at the same fuel. So the fuel does not bound the
total work, which grows with the width of what is checked and with the paths a
failing conversion tries. It compares levels by syntactic equality, or, for
levels of at most 32 nodes, by syntactic equality after `Level.simplify` and the
collapse of every `imax a a` to `a` (equal at every assignment), or by their max-plus
forms (a constant and parameter offsets, each at most the other), never by the
kernel's `Level.isEquiv`, which is exponential on a known family; the max-plus
comparison is there because syntactic equality after `Level.simplify` alone
refused 24 of the 208 sites of `sum-loop` (`imax (u+1) (u+1)` against `u+1`,
and `max` in the other order), the collapse because without it a matcher's
motive sort `imax (imax 0 u) u` against `Sort u` refused 8 sites in three
closures. On fourteen level pairs the comparison never equates two levels
`Level.isEquiv` finds different; it misses `imax (imax u v) v` against
`imax u v`. The largest level in any closure's reading is 18 nodes, so the
32-node bound refuses nothing measured. On a hostile family (chains of `imax`,
and of `max`, over 16 parameters, 31 nodes, each compared with a copy with two
parameters swapped) the comparison answers in 85 µs and 107 µs, an `imax a a`
whose sides are 15-node chains collapses in 179 µs, and over 24 parameters (47
nodes) it declines in 7 µs (interpreted, not compiled; `GR-2b-fU`). There is no
memo of repeated reduction or conversion, so beyond these bounds the check's
cost on a hostile closure is not otherwise bounded; a conversion that fails is
the expensive case, since it tries every path before refusing. Interpreted, on
the corpus, `sitesDirectB` takes at most 1.24 s (`strings`, where it is false;
`scalar` 0.84 s, where it is true), except on `tags125`, the matcher of a
125-constructor inductive: 48.7 s, the measured worst case (on the reading
since ingress reads only what the seeds reach, 2026-11-12: at most 1.06 s,
`strings`, and 37.4 s on `tags125`, `GR-3g-cA2`, other sessions' jobs running). There (counted by an
instrumented copy of the checker) the work is dominated by the reductions of
`T125.ctorIdx c` that its wildcard alternatives' proofs need, each a β-telescope
over `T125.casesOn`'s 127 binders, a fit of 127 arguments at ι on `T125.rec` and
a β-telescope through the rule: 252 ι steps (31,020 fitted arguments, 123 on
average), 159,441 β-steps, 213,388 checks, the same small checks repeated (one
head reduction's input recurs 181,536 times) since nothing is memoized.
Compiled, `sitesDirectB` is not measured apart from the suite (1.26 to 1.39 s,
which loads `tags16` and `panic` but not `tags125`).

**The direct route's cost, profiled and fixed (G3).** The widening (G2b) made the
check much slower on some closures: `sitesDirectB` on `tags125` took 624 s (3.9 s
before it), on `tags16` 5.5 s (0.38 s), both interpreted, and `tests-grounding`
5.1 to 5.4 s compiled (0.26 s before it loaded three corpus closures). A profile
(a copy of the checker that counts its calls, its verdicts checked equal to the
library's) found two causes, and the ι step's argument prefix was neither: on
`tags125` that prefix is checked 2,462 times in all (9,848 arguments, mostly
`Bool.rec`'s four), against a million checks. (1) Every constant lookup walked
the kernel's reading as a list (`Env.find?`): 1.12 million lookups on
`tags125`'s reading of 1,054 constants, about 265 µs each interpreted, half of
the time on both closures. (2) Fitting arguments against a `∀`-telescope, and β
through a λ-telescope, cost one fuel level per argument, so the arguments of
`tags125`'s 125-constructor recursor (127 of them) could not be fitted within
the fuel: `T125.ctorIdx c` did not reduce, and the 247 sites that need it (each
wildcard alternative of the matcher gets a proof that a bit of a mask indexed by
the constructor is clear) were refused, each only after the conversion had tried
every other path (about 8,500 checks per site). Now constants are looked up in a
hash table of the reading built once per closure, and a telescope's width costs
no fuel. Measured (interpreted, the build box): `sitesDirectB` on `tags125`
48.7 s, refusing none of its 418 sites, the kernel agreeing at all 432
instances; on `tags16` 0.56 s; `tests-grounding` 1.36 to 1.39 s compiled
(100 to 105 MB; the time is not broken down). The suite also no longer computes
the refused sites for an assertion's failure message when the assertion holds.

**The direct route on the corpus.** Measured on the 50 committed closures that
load, on the reading since ingress reads only the records its seeds reach
(2026-11-12; `GR-3g-o3`, `o4`): the families `bench-k1`, `grounding`,
`phase1-scalar`, `phase1-boundary`, `phase1-resource`, `phase1-decline`,
`phase1-abi`, `phase2-closures`, `phase1-machines` and `phase2-arity`, the
fourteen `ownership` closures and `src-diag/diag`; five do not load:
`typeFormerPolymorphism` and `src-sortpoly`, whose annotation is refused,
`fields255` and `tags126`, whose roots reach a record past the decoder's depth
budget, and `src-diag/sorry`, which the kernel declines (`fields254`, which
replaced `fields50` with that change, loads), each with `Sl` built as
`tests-grounding` builds it. Of 16,404 application sites (21,778 site-profile
instances) the direct route discharges 16,383 (21,737) and refuses 21. The
kernel's typing core types every instance the route accepts in the graph regime
(21,737 of 21,737), and each of the 2,423 pairs of an accepted site and a
profile where the kernel's binder datum is a proposition is refused at that
profile (on the reading before the change, on the 49 closures then measured:
14,990 sites, 20,363 instances, 14,969 and 20,322 discharged, 2,289 pairs;
`GR-3c-cA` to `cE`); at each of the 21 sites it still refuses the kernel types
the site too (measured on the earlier reading), so each refusal is an
incompleteness of the direct route, none a site the kernel rejects. It refuses
no site on 47 of the 50, among them 33 of the 34 that `groundCheck` accepts
(all 24 it accepted before G3's part C; `strictAndOr` and `boundary`, accepted
since part D, and `tags16`, `tags17` and `tags125`, since part E, among them),
so on every measured closure the check accepts but `OS02-plain` the root
theorems need no typing hypothesis (on `OS02-plain` they keep it at one site).
Against the route as widened (G2b), position by position on the earlier
reading: 248 sites gained (247 in `tags125`, one in `panic`), none lost. The
fiftieth closure, `phase2-closures/sparse` (registered with the lazy table rows
of sparse `casesOn` helpers, 2026-11-12), loads, and the direct route refuses
none of its sites; merging that change left every verdict on the other 49
unchanged (`GR-3f-cA2`, `cB2` against `GR-3f-cA`, `cB`). What the widening (G2b)
cleared, by the step that clears each site (the classes measured before it):
recursor ι in a type (120: `Bool.rec` into `Prop` in 19 closures, for instance
`Bool.noConfusionType` at two different constructors, and other recursors in
`strings` and `diag`); `Nat` arithmetic on literals in a proof's type (78 of 79:
the matchers on numerals of `tags16` and `tags17`, and `strings`, `panic`,
`diag`); the level `imax u u` (8) and the fuel (6), above; and 28 string
literals (`panic`, `strings`). Since a telescope's width costs no fuel (G3), it also clears the
247 sites of `tags125` (the matcher of a 125-constructor inductive, a spine of
127 sites, and its wildcard alternatives' proofs, which need ι at the
inductive's recursor) and the `Char` validity proof of `panic`. The 21 left, all
in closures `groundCheck` refuses but one (`OS02-plain`, accepted since G3's part C): 10 conversions that need reduction inside an
argument applied to variables (`x + 1` against `Nat.succ x` in `OS02-plain`, a
list's length against a literal in `strings` and `diag`), and 11 projections
out of a bound variable (`diag`) (`GR-3c-cA` to `cE`; as widened, `GR-2b-fA` to
`fE`).

**What the direct route cannot do.** On the corpus, every site the direct route
refuses is cleared by δ and ι inside an argument (laws `Laws` already has;
inferred from where the kernel's own conversion goes, not yet run through a
checker that makes it), **except eleven sites in one closure**
(`src-diag/diag`): projections out of a bound variable in recursion compiled
through `brecOn` (the projections of its `below` tuple). Those need either a
typing derivation or a model fact the laws do not state: that the projection of
a member of a structure's denotation lies in the field's type (or that every
member is its constructor's image, from which that follows). This shape is how
Lean compiles structural recursion, so it is not a corner of one closure: it
will meet the widening as soon as recursors enter the checked set.

**What the fragment does not yet cover.** `groundCheck` is false on 13 of the 50
closures that load since step C (2026-11-13, `GR-3m-cA2`, `cB2`: `fields254`, `machines` and
`natural` added); before it, on 16 of the 50
closures that load (measured after ingress was changed to read only the records
its seeds reach, 2026-11-12, `GR-3g-cA2`, `cB2`; the same 16 on the reading
before that change, `GR-3g-cA`, `cB`, where `fields49` stood for `fields254`;
19 before G3's part E admitted the recursors without parameters whose rule
bodies name no constant, which made `tags16`, `tags17` and `tags125` pass; 20
before part D admitted the field-less ones, which made `strictAndOr` and
`boundary` pass; 25 before part C admitted `Eq.rec`, which made `tak`,
`even-odd`, `sfib`, `phase1-abi` and `OS02-plain` pass; 26 of 48 before the
renaming-tolerant `case` shape: `erase` and `OS16-plain` passed then); the gaps,
ordered by how many closures each blocks (a closure can have several):

1. *An `eqn` entry whose function has an `autoParam` binder its equation theorem
   does not* (`eqnShape`, step Ap), 6 closures: every `for` loop
   (`Std.Legacy.Range.forIn'.loop`); the only false conjunct on five (`sum-loop`,
   `collatz`, `prime-count`, `scalar`, `loops`). Before step C a `let` in a run
   term (`valueCorr`, `eqnCorr`) was refused too, in 14 closures (the `for` loops'
   bodies, values such as `Scalar.powMod`'s); since, a *deep* `let` or a *string
   literal* is (`valueCorr`, `eqnCorr`), 4 closures: the deep `let`s of `arity`
   (its only false conjunct) and `closures`, the string literals of `strings` and
   `panic`; since step C's closure-capture case, 3 closures: the minor-premise
   `let` of `closures` (c19), the string literals (`arity` admitted); since the
   witness shape, 2 closures: the string literals (`closures` c19 admitted).
2. *A `case` entry outside the shape* (`caseShape`), 4 closures (12 before the
   renaming-tolerant shape): `Empty.casesOn` (no minor premise) and families
   that can be propositions or are indexed; no longer the `casesOn` of a
   universe-polymorphic family whose recursor names its level parameters apart
   (`ForInStep` in every `for` loop, `List`).
3. *A recursor in `Sl` that is not admitted* (`declOk`), 2 closures, the only
   obstacle on `sparse`, *or whose rule bodies recurse* (`recShape`, by
   `RecBodies`), 1 (`diag`). Admitted are `empty`, `False.rec` (G3's parts A
   and B), `eqRec`, the built-in `Eq.rec` run by `Eq.ndrec` (part C), `flat`,
   `Bool.rec` (part D), and `noParams`, the other recursors without parameters,
   whose rule bodies must name no constant (part E). `List.rec` (in `diag`, from
   structural recursion compiled through `brecOn`, and in `sparse`) and
   `sparse`'s `Option`-like recursor have parameters (class `ordinary`), and
   constructors with level parameters, so F2 there will rest on canonicity;
   `Nat.rec` (in `diag`) is of class `noParams`, but its `succ` rule calls
   `Nat.rec` (recursion, which part E does not admit). With every class admitted
   the check would accept 35 closures (`sparse` added). On the reading before
   the ingress change `strings` held `Nat.rec` in its checked set too (refused
   at `declOk` as part D landed it, at `recShape` after part E); on the reading
   since, its checked set does not reach `Nat.rec` (the one constant of it whose
   value names `Nat.rec` is a `case` entry, which F5 runs without its value;
   which run term named it before is not measured), so `recShape` is no longer
   among its false conjuncts. Its verdict is unchanged.
4. Fewer: a projection out of a `Prop` structure (`And`; `proj`, 3: `strings`,
   `panic`, `diag`); a `case` entry over `Empty`, an indexed `Eq` or `PUnit`
   (`caseRec`, 3: `resource`, `strings`, `closures`); an indexed family's
   `case` entry (`Eq`, `Nat.le`; `caseProg`, 2: `strings`, `diag`); an unsafe
   definition the kernel's reading does not hold (`stored`, 1: `admit`); an
   opaque definition (`notOpaque`, 1: `diag`).

Since `ix compile` adds the word equations by default (2026-11-13), `panic` and `strings` carry
word entries (`panic`: `UInt32.ofNat`, `UInt32.toNat`, `UInt8.ofNat`; `strings`: `UInt32.lor`,
`UInt32.ofNat`, `UInt32.shiftLeft`, `UInt8.land`, `UInt8.ofNat`, `UInt8.toUInt32`), so the
check's `noWord` conjunct refuses them as well, beside the conjuncts above. Both were refused
before, so the 34 accepted closures do not change. Their word entries' reference bodies are no longer run terms, so their site counts
fall: `panic` from 762 to 698 (`UInt32.toNat`'s and `UInt8.ofNat`'s bodies, 7 sites each, and
`BitVec.ofNat`, `BitVec.toNat`, `Fin.Internal.ofNat`, reached only through them, 50), all accepted
before and after; `strings` from 1,279 to 1,041, its 4 refused sites unchanged.

The most level parameters of a constant in any closure's `Sl` is 4, in any
closure's reading 7; the largest level, 18 nodes (measured before ingress
read only what the seeds reach; not re-measured since).

`Ok` is the certificate's own datum: the annotation's class of each constant
(`ConstRel.result`, the zero condition of the sort of its stored type, as the
kernel annotator computes it). Its correctness is not a hypothesis; the check
decides its closure (every constant at a position SrcEval may evaluate, in a run
term of an `Ok` instance, is at an `Ok` instance), which a complete annotation
gives.

**Still between the landed theorem and the grounded statement:**

- typing at the sites the direct route refuses (`SitesOkRes`; empty on the two
  subjects and on every measured closure the check accepts but `OS02-plain`, one site; on the corpus it
  still refuses 21 sites in three closures) and the laws,
  not yet shown to have a model;
- `ResultTag`'s rejections above;
- the fragment: deep `let`s (a `let` whose variable meets its copy only under a binder; step C
  admits the others, since its closure-capture case a `let` whose body is a λ holding the copy
  directly, and since the witness shape a copy under λs over closed constant domains each with a
  stored witness: refused remain a path through a `∀`, a non-constant or witness-less domain, a
  closure-capture `let` whose value is not its copy), recursors fired directly outside the admitted classes
  (today all but `False.rec`'s, `Eq.rec`'s, the field-less ones without
  parameters, `Bool.rec`'s, and the other ones without parameters whose rule
  bodies name no constant, `T16.rec`'s: so no recursion, no parameters), `Quot`, `csimp`, strings, and `case` constants
  outside the class above are excluded by the check (G3, G4);
- progress (G5), which also consumes premise (i);
- the statement is over any program and kernel reading that pass the check; that
  the reading is the kernel's reading of the closure of the seeds (premise (i)'s
  subject) is the native route's and the IxVM claim's (SP-N, SP-0).

### SP-2. Widening

**Planned.** The fragment grows with the phases: `Quot` (F7, F8), nested
inductives, strings (E9), the data primitives of Phase 3 (one meaning lemma
each, stated at the SrcEval level so that the x86 heap and an evaluator's
write-once memory can both rest on it), plain-RC constructor-tree results, and
other roots than index 0. Each new SrcEval rule is a new version of the
[evaluator contract](evaluator-interface.md) and a new adequacy case.

### SP-N. Native discharge of the premises

**Planned, optional; its front end in progress.** For a consumer of x86
claims without an IxVM proof:
existence by running IxCK natively (its typing core's running time on hostile
input then matters to that verifier,
[hardening design](hardening-design.md#external-dependencies)), and
faithfulness and typing either by IxCC's verifier-side ingress rebuilt on
IxCK's reader, so that there is one reading by construction (the earlier
default of an [open decision](roadmap.md#open-decisions)), or by a native
check of the clauses against IxCK's reading (the working default now,
awaiting the owner's confirmation), with the typing derivations read off the
kernel's runs. Designed, and built beside the default front end, as the
[kernel front end](kernel-front-end-design.md): IxCK's tiered entry accepts
the whole artifact, IxCC's reading is checked against IxCK's, and the
relevance annotation comes from IxCK's inference; since the switch it is the only
front end (the owner's decision of 2026-11-11), and the erased type checker's
code is deleted (its step 4). IxCK's blow-up on chains of `let`,
fixed in the kernel package on this branch in parallel, has landed; the
native verifier the switch produces still inherits the kernel's exponential
time on some universe-level comparisons (coNP-hard for levels with `imax`),
until the kernel's call budget in that comparison lands.

**Which entry discharges existence natively.** The tiered entry's acceptance
of the artifact gives a model of the artifact's whole logical environment,
under the artifact's table and behind the artifact's own prelude: more than
premise (i) needs, and a different reading from the IxVM claim's (the default
table, the committed prelude, the closure of `S`). Two ways to close the gap:
- *Restriction:* the closure of `S` is closed under references, so a model of
  the whole restricts to one of the closure (a restriction of models exists
  in the certified IxVM work, not here); then the two lemmas that the reading
  is the same under the default table and under the artifact's, and behind the
  committed prelude and the artifact's (when its prelude records are the
  committed ones), and a strengthening lemma for the derivations (a
  derivation in the larger environment that mentions only the closure's
  constants is one in the closure). About 2–4k lines, three lemmas over the
  reader and the rules.
- *The logical entry on the closure* (decided 2026-11-11, DO-37): compute the closure of `S` in
  the artifact's records under the same table as the IxVM claim (reference,
  certified-operation ground and recursor edges), order it, and run the
  kernel's logical entry with the committed prelude on exactly those records.
  It has no `partial` record (the tier's fence: no logical record names a
  tier constant, so a safe target's closure holds none). One more kernel run,
  over a subset of what the tiered entry already checks (at most about 1.7 s
  on the largest closures measured), and the closure walk (about 0.3–0.6k
  lines, ported, since IxCC may not import the root package's walk). Then
  both routes discharge one statement, and the derivations come from the same
  run.

*Size [estimate]:* 2–6k lines (an ingress correspondence for the first
fragment, 3–6k, is the upper bound if ingress is rebuilt).

## The first grounded fragment

The union of what the K1 programs need and what an evaluation axiom over
first-order data needs:
- closed `Bool` terms with all levels concrete, and roots with `Nat`
  parameters (level-monomorphic, root index 0, immortal and zero-RC
  policies);
- results: `Nat`, `Bool`, field-less enumerations;
- first-order inductive data without indices, including `Decidable` and
  structures with proof fields (the proofs pass as `irr`);
- `Nat` literals and the fifteen primitives;
- recursion through `eqn` entries (structural and well-founded) and
  structural recursors; `csimp` replacements; `match` through `case` entries;
  numerals and instance methods through δ and projections;
- closures as arguments (SrcEval has closures natively; on x86 they must be
  removed by inlining or, after Phase 2, by P8);
- excluded: `Quot`, strings, arrays, `opaqueByValue`, recorded
  interpretations, nested inductives, closures stored in data;
- the environment: the kernel's reading of the closure of the target and the
  table's theorems, under the default role table (or a restriction of it,
  with the bridging lemma).

`Decidable` is in the first fragment because every `native_decide` axiom has
the shape `Decidable.decide inst = true`, and ι on `Decidable.isTrue h` needs a
typing certificate for the proof `h` in a reduction-based account; a
semantic relation, in which a skipped proof relates to its denotation (the
proof point) without being built, does not.

What the first fragment needs from outside IxCC, by [the law
table](#the-law-table): the IxVM claim fixing values and its eight
obligations proved (IxVM route); the laws δ and ι (done there), the
projection of a constructor, the `Nat` operations on literals (or IxCC
derives them) and public level irrelevance; the rules' soundness over the
public model; "the annotation pass preserves denotation". None of it is in
this repository.

**Exit tests** (default, to confirm, [roadmap](roadmap.md#open-decisions)):
1. *Evaluator form:* `decide (fib 20 = 6765)`, with the environment derived
   from claim bytes, through SrcEval on its image, grounded;
2. *x86 form:* the compile claim of the K1 `fib` root, with the grounded x86
   statement, and then every K1 root.

## What is not achievable as posed

- The reduction form, for well-founded recursion: IxCK does not unfold
  theorems. The nearest is the grounded denotational form.
- Any statement over every model of the public structure without laws. The
  nearest is models with the laws.
- The first premise as "IxCK accepts the environment with root `H` under the
  artifact's table `ρ`", discharged by an IxVM claim paired on `(H, ρ)`: the
  IxVM claim concludes neither acceptance nor anything about `H`, refuses a
  `checkEnv` over an artifact holding `partial` records, and covers the
  default table only. The nearest is the restated premise (existence for the
  closure of the seeds), with the table restriction lemma.
- Soundness from existence alone, without typing: a model gives no typing
  for subterms. The nearest is typing as part of premise (ii).
- Roots using `opaqueByValue` or recorded interpretations, without
  restricting models. The nearest is a statement relative to the
  interpretation.
- Termination or completeness for any compiler with 63-bit `Nat` and clocks.
- Stage L as grounding: it relates the object to a host Lean function through
  the identification of that function with its Ixon image; it does not speak
  of IxCK's model of the bytes, and it does not apply to a claim whose subject
  is a term inside an environment ([CD3](#cd3-stage-l-a-proof-producing-translator)).

## The earlier items, corrected

The 2026-11-09 plan had four items. Their places now:

| Item | Then | Now |
| --- | --- | --- |
| CD1 | Five syntactic checker lemmas, first | Becomes the faithfulness premise, discharged by whoever holds the kernel's reading (SP-0 defines it). Clause 1 is in effect in `verifyBytes_*_sound` and clause 4 is proved; clause 2's semantic content is SP-0's table lemmas; clause 3 is checked against the kernel's typing judgement, in both directions; clause 5 comes from the role table |
| CD2 | Shape typing, before CD3 and CD4 | Off the critical path for grounding (SP-1's progress replaces it there). Kept for Ring-0 and IxOS confinement without semantics, and as the typing a per-program Aiur lowering needs |
| CD3 | Stage L, first | Demoted: a separate product for the bignum library and the IxOS monitor's `step`; does not ground anything in IxCK |
| CD4 | Stage K, a research spike | The spine's adequacy core: SP-A, then SP-1, over models with the laws, with existence, faithfulness and typing as premises, soundness and progress in the target |

## CD1. The front-end theorem

**Status:** partly done; the rest becomes the faithfulness premise (table
above). The statement as first planned, for an ingested program `P`, a table `T` and an
annotation `A` that `Recheck.front` accepts with result `a.src`:
1. `a.src` is `Lazify.run (install P T A)` with every check passed (in effect
   part of `verifyBytes_*_sound`, which exposes the decode, ingress, table,
   annotation and lazification steps);
2. each `eqn f thm` entry names a theorem of `P` whose statement is
   `∀ xs, f xs = rhs` with `rhs` the installed body, and each `csimp f g thm`
   one whose statement is `@f = @g`, every one with a standard-axiom closure
   (the closure part is proved: `checkAxiomClosure_sound`);
3. every position tagged irrelevant at a profile has a type that is a sort or
   a proposition at that profile (and, for progress, conversely: every proof
   position is tagged irrelevant);
4. `Lazify` changes only evaluation modes (proved: `Src.Lazify.run_modeEq`);
5. the pinned identities (`known`, `prim` entries) name the pinned constants.

As the *faithfulness premise*, the five clauses are what another program (the
IxVM kernel circuit, checking an image, or a native check against IxCK's
reading) runs on a closure and an image:
clauses 1, 4 and 5 are syntactic; clause 2 is syntactic once the theorem is
known to be accepted; clause 3 needs typing and is stated against the kernel's
typing judgement ("the position's type infers to `Sort 0` at the profile, or
the position is itself a type"), so the kernel circuit can decide it with its
own inference ([evaluator interface](evaluator-interface.md#faithfulness)).
Since 2026-11-11 premise (ii) adds a sixth clause, **typing**: each value, rule
right-hand side and equation the evaluator runs has a derivation in the
kernel's rules in the environment of premise (i). The kernel circuit holds
those derivations as it checks the closure; the native route reads them off
the kernel's runs. IxCC's obligation is to define the clauses precisely (SP-0)
and to prove that they imply what soundness and progress consume (SP-1), not
to prove its own checkers sound.

## CD2. Source safety: a checked shape typing

**Status: planned.**

**Motivation.** Removing `GoesWrong` for arbitrary accepted programs, not
just translated ones; making Ring-0 confinement unconditional on
source safety; rejecting hostile certificates that make the source stuck.

**Design.** A checked, erased *shape* typing on Src: shapes for □, `Nat`,
strings, each inductive with its constructors' field shapes per universe
profile, and functions by arity, checked by a proved checker over `a.src`
with the root's readback type as the result shape. The checker is decided
on Src, not implied by kernel type checking: kernel acceptance implies no
decidable shape system. An untrusted
annotator proposes the shapes.

**Proof obligation.** Progress and preservation for SrcEval on well-shaped
programs: a well-shaped root on well-shaped inputs returns a value of its
shape, traps, or times out; it never gets stuck, and the view always reads
the result back. Composed with `Recheck.sound`, this yields a corollary
without the stuck and view-mismatch cases. Two causes remain:
- a trap (`False.rec`), which only CD3 or CD4 exclude, since reaching it
  requires a proof of `False`;
- the stuck rule for bounded constructions of
  [DR2](data-and-roots-design.md#dr2-fixed-width-integers-and-int), whose
  erased proof shapes cannot see.

**Done for the roots of every path.** The view half is proved: at a root
that `checkImmortalRoot` accepts, the view reads back every result of the
shape the root's declared type describes (`Recheck.ResultShape`: a `Nat`, a
pinned `Bool` constructor, or a constructor of the result enumeration;
`Recheck.Front.view_resultShape`), so the view-mismatch case is SrcEval
returning a result off that shape. Erasure registers a row for every
constructor a root's result can hold (`Lam.Erase.resultCtors`), which the
pinned-`Bool` route needs (`Recheck.Front.boolRows`) and discovery needs for a
root compiled alone. The view also accepts some results off the shape (it
relabels a constructor of another type by its table tag), so the guarantees
are restated with the shape view, which accepts exactly the results of the
shape (`Recheck.Front.shapeView_none_iff`, `Recheck.ShapeClaim`). At a root
that `checkPlainRcRoot` accepts, the plain-RC view reads every constructor
tree of the root's declared first-order type (`Recheck.TreeShape`,
`Recheck.RcReplay.Front.view_plainShape`); there the converse and the heap
readback of the shape are not proved. Preservation, even for these result
types, is not proved and is not within reach without this design: canonical forms for an enumeration is the
easy last step, but showing that the result has the root's type needs a typing
relation for Src values, a soundness theorem for `Tc.checkEnv` giving it for
the ingested declarations, CD1 clauses 2 and 3 to carry it to `a.src`, and
subject reduction for every SrcEval step (δ through table entries, β,
recursor and `casesOn` rules, projections, primitives, `Quot`, and casts,
which SrcEval runs as identities).

**Trusted base.** No change.

**Dependencies.** CD1 (canonical relevance lets shapes treat irrelevant
positions as □).

**Size [estimate].** 5–7k lines, by comparison with the relevance checker
and its soundness proofs (2k lines together), which decide a similar per-node
property over the same terms.

**Exit.** A `GoesWrong`-free corollary of `Recheck.sound` and of the Ring-0
admission theorem for shape-checked programs, applied to every K1 root and
every compiled corpus root.

## CD3. Stage L: a proof-producing translator

**Status: planned** (prototype, when a consumer needs it), **research** (at
the scale of IxCK). Demoted from first place (to confirm,
[roadmap](roadmap.md#decisions-to-confirm)).

**Design.** Following the CakeML translator, a tool that takes a Lean
constant `f` and the compiled program `P` containing its Ixon image, and
produces a Lean theorem: for all inputs `xs`, SrcEval of `P`'s root on the
encodings of `xs` returns the encoding of `f xs` at some clock. It works
from `f`'s equation lemmas and functional induction, evaluating SrcEval
symbolically. The link between the Lean constant and its Ixon image comes
from ix's certified Lean-to-Ixon compiler (`Ix.Cert.CompileCorrect`; see the
root [README](../../README.md)), or is checked per constant.

**What it gives.** Composed with `Recheck.sound`: if the object returns `w`,
then `w` reads back as `f xs`; for a total `f`, `GoesWrong` is excluded for
that program. This is "the object computes this Lean function", which is what
the bignum library's layer 3 and the IxOS monitor's `step` want.

**What it does not give.** Grounding in IxCK: its statement is about the host
function, reached through the identification of `f` with its Ixon image, not
about IxCK's model of the claim's bytes, and it does not apply to a claim whose
subject is a term `e` inside an environment, which is what an evaluation axiom
is. So it is not on the spine.

**Fit.** First order and monomorphic first (K1, the
[bignum library](bignum-design.md#proof-obligation), state-machine roots);
higher-order and polymorphic functions after P8.

**Dependencies.** The front-end facts of SP-0 (or their syntactic
CD1 forms); ix's compile certificate for the identification of constants.

**Size [estimate].** Not estimated; a K1 prototype would give the first figure.

**Exit.** Prototype: `fib`, `gcd` and `ackermann` from K1 with end-to-end
corollaries "the object's result is `f xs`", fenced. Then the bignum
library's closure.

## CD4. Stage K: semantic adequacy

**Status: research**, leading. CD4 is SP-A followed by SP-1 above, with these
corrections to the 2026-11-09 statement (the third and fourth of 2026-11-11):
- **Models with laws.** The statement quantifies over every model of the
  public structure with the laws of [the law table](#the-law-table); the
  public model of `model_exists` on this branch validates no definitional
  unfolding and cannot carry δ through a body.
- **Existence, faithfulness and typing as premises.** The environment is the
  kernel's reading of the closure of the seeds; that it has a model is
  premise (i), discharged by an IxVM claim or a native IxCK run; typing is in
  premise (ii); IxCC's erased type checker (deleted) supplied nothing.
- **Soundness and progress apart.** "Adequacy is not progress" is true of an
  untyped relation, not of the typed one this route needs: on the fragment,
  related terms neither get stuck nor trap, so the grounded statement has no
  escape; but only progress needs premise (i), and only the x86 claim needs
  progress.
- **Not over the internal invariant.** Stating it over `EnvModelM` or
  `RulesInputs` would tie it to the kernel's proof internals and exclude the
  model an IxVM claim gives, which is a public `Model`.

**What IxCK supplies here, and what the certified IxVM work adds.** Checked,
not assumed: `EnvModelM`'s fields cover δ for definitions, stored constants
inhabiting their types (theorems included), ι, projections and η, literals,
the structural `Nat` recurrences and the well-founded operations' guarded
clauses, and the `Eq` law
([`IxCK/Kernel/Model/Annot/EnvModelM.lean`](../../IxCK/Kernel/Model/Annot/EnvModelM.lean));
`RulesInputs` is built from it (`RulesInputs.ofSem`,
[`IxCK/Kernel/Model/Capstone.lean`](../../IxCK/Kernel/Model/Capstone.lean)).
The public `Model` here has `mem`, `false_empty` and `eq_equality`; the
certified IxVM work makes δ and ι public fields (proved there) and plans the
rest. Missing for the first fragment, as the law table marks: the projection
of a constructor and the `Nat` operations on literals as public laws (or
IxCC's derivations), public level irrelevance, the rules' soundness over the
public model, "the annotation pass preserves denotation", an opaque value law
(none, by design); and, if IxCK runs on the claim path, a typing core whose
work is bounded on hostile input (the chains of `let` that made it
exponential are fixed, and so are the level walks on shared levels; the
level comparison, coNP-hard for levels with `imax`, remains,
[hardening design](hardening-design.md#external-dependencies)).

**The hard points.** Dependent types (SrcEval drops type arguments the model
needs), level-exact relevance (`propWhen` at concrete levels), by-name slots,
and subsingleton elimination without the major (F3, which also fires
`Acc.rec`, so nothing guarantees that SrcEval terminates; fine for partial
correctness). Lean's type theory has no syntactic subject reduction under
definitional proof irrelevance with subsingleton elimination, so the relation
must be semantic.

## `Models/KernelBridge`: not the route

[`Models/KernelBridge`](../../Models/KernelBridge/README.md) proves a
conditional simulation of SrcEval into kernel reduction under a user-supplied
relation. Its approach cannot reach recursion (kernel reduction is weak-head,
so a recursive constant reduces only to its `brecOn` or `WellFounded.fix`
form) and relates every argument, type arguments included, so it cannot pass
what Lean elaborates (numerals through `OfNat`, instance methods, `match`
through `casesOn` with motives). CD4's denotational relation replaces it.
The package stays, with its gate, as a record of the approach until SP-1
lands; its layer that reads a literal's denotation off a reduction may be
reused for literals; then the package and its gate are removed (default, to
confirm, [roadmap](roadmap.md#open-decisions)).

## What each extension adds

| Extension | Spine (contract, image, adequacy) | CD2 (shapes) | CD3 (translator) | Aiur evaluator route |
| --- | --- | --- | --- | --- |
| P8 closures ([design](closures-design.md)) | nothing: P8 is below SrcEval | function shapes by arity | higher-order functions | nothing: the evaluator has closures natively |
| Heap completion, RC, reuse | nothing (below SrcEval): general cell layouts change the runtime's procedures and heap invariant (`Rt.Rc.Gen`, [DR1](data-and-roots-design.md#dr1-heap-completion)) under the object theorem, whose statement stays; reuse of a unique cell in place keeps that invariant (`inPlace_ready`, [DR1](data-and-roots-design.md#in-place-reuse)), proved but emitted by no pass yet | — | — | nothing |
| Fixed-width integers, arrays, strings | new primitives: a new contract version, new image entries, one meaning lemma each at the SrcEval level | shapes for words and arrays; the bounded-construction rule remains | the primitives' meanings are their Lean bodies | the same meaning lemmas, implemented over write-once memory |
| Interpreted opaques (`mixHash`, `getNumBits`) | excluded from the grounded statement; statements relative to the interpretation, kept separate from evaluation through a stored value | — | the theorem holds only if `f`'s result is proved independent of the opaque | refused for discharging axioms |
| Bignums ([design](bignum-design.md)) | nothing above SrcEval (`Nat` is exact there) | — | the library closure (its layer 3) | shares the `Nat` specification with the evaluator's in-circuit `Nat` |
| Structured roots and the byte ABI | readback at the new types; the image's root interface | the root's shape | encoders and decoders are ordinary compiled code | readback to an Ixon expression |
| State-machine effects | per step | per step | `step` computes Lean's `step` | per step |

## The flagship targets

- **The certified kernel through IxCC.** The useful end statement is "if the
  object accepts the environment bytes, then IxCK's `checkDecls` accepts
  them", after which IxCK's soundness gives a model. Through the spine this
  needs a reflection step from models to the Lean function, for which no
  design exists; through CD3 the statement is direct, and the open question is
  whether the translator scales to IxCK's 1.3k–1.9k definitions (1,264 `def`
  and `abbrev` lines in the import closure of `IxCK.Kernel.Cached.Installed`,
  1,868 with admission and the Ixon reader) and the parts of `Init` and `Std`
  they use. The opaque constants in its closure
  ([DR5](data-and-roots-design.md#dr5-library-structures-and-opaque-constants))
  count against both unless IxCK removes them.
- **The IxOS monitor.** Confinement without the source-safety premise needs
  either progress for the monitor's fragment (SP-1's, once the fragment covers
  the monitor's data) or CD2; CD3 on the monitor's `step` makes its behaviour
  the Lean function's.

## Resources are not in the kernel's model

The spine grounds *meaning*: IxCK's model reads no usage, ownership or
locality contract, so no statement in it can say that a linear binding is
consumed once, that a unique value is unaliased or that a local value does not
escape. Resource soundness is therefore a separate, operational theorem about
an instrumented source evaluator, with IxCC's ownership checker as the
soundness basis for what the native compiler does with ownership (the owner's
decisions of 2026-11-14). It is planned in the [resource soundness
design](resource-soundness-design.md) and is not part of the end-to-end
statements.
