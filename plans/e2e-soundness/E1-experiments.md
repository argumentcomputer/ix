# E1: experiments on `sb/e2e-soundness` (`29e4825e0`)

Tree `/home/sam/repos/ix.e2e-soundness`. Nothing existing was edited; new files only (list at the end).
Every lake run went through `/home/sam/repos/ix-pr694-audit/capped-run.sh`. No keys, proofs or circuits.

## How the runs are made

No test executable was added (no lakefile change). Each experiment is a standalone `.lean` file under
`IxCCAiur/tests/`, elaborated with `#eval` by `lake -d IxCCAiur env lean`. The IxCCAiur package requires the
root package, so one file can import both the producer (`Ix.IxVM.ClaimHarness`) and the shipped verifier
(`IxCCAiur.IxVM.PureVerify`). The interpreter cannot link `Blake3.Rust`'s externs, which the producer's
`Address.blake3` uses, so the producer-side files load them as shared libraries:

```
B=.lake/packages/Blake3/.lake/build/lib
capped-run.sh lake -d IxCCAiur env lean --load-dynlib=$B/libBlake3_Blake3.so \
  --load-dynlib=$B/libBlake3_Blake3Rust.so IxCCAiur/tests/<File>.lean
```

`KernelDrivers.lean` needs no FFI: `capped-run.sh lake -d IxCCAiur env lean IxCCAiur/tests/KernelDrivers.lean`.

Scratch wrappers used (not in the repository): `runlean.sh` is the command above; `watchrun.sh <out> <file>`
runs it under `capped-run.sh` and kills `lean` if its CPU time stops advancing for 90 s, then writes `exit N`.
Progress lines are written as they happen to the file named by `$E1_LOG`, because `#eval` output only
appears when the command ends.

## Item 1: real producer output through native `IxCCAiur.IxVM.verify` (executed)

File `IxCCAiur/tests/ParamsOfEnv.lean`. It declares the subjects in namespace `E1Subjects`:

- `PTree` (`node : Nat → List PTree → PTree`) and `PTree.root`;
- `ATree` (Array-nested) and `ATree.root`;
- mutual `PEv`/`POd`, with mutual `PEv.toNat`/`POd.toNat`;
- `structure S where n : Nat; xs : List S`, `S.getN s := s.n`, and `theorem S.n_mk : (S.mk n xs).n = n := rfl`;
- a non-recursive mutual pair, `structure MA (a : Nat) (b : Bool)` and `inductive MB | x : MA → MB | y : Nat → MB`,
  with `MB.val`, `MA.getA` and `MA.a_mk` (`rfl`);
- `boolUser`, `ordUser`, `ordCmp` (users of `Bool` and `Ordering`);
- `structure Pt (x y : Nat)` and `Pt.sum`.

The file then runs the shipped producer:

1. `IxVM.ClaimHarness.loadSharedIxonEnv`: `compileCertified`, the default role binding, and `Model.attach`.
2. `buildClaimWitness` for each claim.
3. Each `IOBuffer` channel is mapped to the `VerifyParams` fields (0 claim, 1 trees, 2 consts, 3 hints, 4 blobs,
   6 roles, 7 advice). The public input is the 8-word claim digest.
4. `IxCCAiur.IxVM.verify` runs on those fields.

On a reject, it reports the stage where the claim stops (`stageReport`). With `E1_DRIVERS=1` it also runs, on
every self-contained claim, both kernel drivers on the same shipped kernel input and compares their final
environments. That comparison is item 4 on real stores.

Commands:

```
E1_DRIVERS=1 E1_LOG=item1.log watchrun.sh item1.out IxCCAiur/tests/ParamsOfEnv.lean
E1_SUBJECTS=none E1_LOG=diag2.log watchrun.sh diag2.out IxCCAiur/tests/ParamsOfEnv.lean   # CheckEnv rows only
```

The producer ran in 130 s (`loadSharedIxonEnv` under the interpreter). It produced 4381 constants, 123 model
payloads and 141 model records. Validator 3 (validated binding) was used throughout; `E1_VALIDATOR=assumed` was
not run.

| claim | verdict | verify ms | consts / advice |
|---|---|---|---|
| Check PTree | accept | 374 | 4302 / 119 |
| Check PTree.root | accept | 389 | 4305 / 119 |
| Check ATree | accept | 704 | 4309 / 119 |
| Check ATree.root | accept | 774 | 4312 / 119 |
| Check PEv | accept | 160 | 4298 / 119 |
| Check POd | accept | 156 | 4298 / 119 |
| Check PEv.toNat | accept | 269 | 4309 / 119 |
| Check POd.toNat | accept | 274 | 4309 / 119 |
| Check S | accept | 386 | 4302 / 119 |
| Check S.n | accept | 942 | 4303 / 119 |
| Check S.xs | accept | 874 | 4303 / 119 |
| Check S.getN | accept | 865 | 4304 / 119 |
| Check S.n_mk (`rfl`) | accept | 867 | 4304 / 119 |
| Check MA | accept | 157 | 4300 / 119 |
| Check MA.a | accept | 283 | 4301 / 119 |
| Check MB | accept | 163 | 4300 / 119 |
| Check MB.val | accept | 299 | 4304 / 119 |
| Check MA.getA | accept | 286 | 4302 / 119 |
| Check MA.a_mk (`rfl`) | accept | 284 | 4302 / 119 |
| Check boolUser | accept | 94 | 4272 / 118 |
| Check ordUser | accept | 75 | 4273 / 118 |
| Check ordCmp | accept | 717 | 4274 / 118 |
| Check Pt | accept | 58 | 4274 / 119 |
| Check Pt.sum | accept | 109 | 4277 / 119 |
| CheckEnv, all 24 subjects owned, no assumptions | accept | 8451 (8389, 8480 in reruns) | 4438 / 123 |
| CheckEnv shard, the 24 named subjects owned, frontier assumed | **REJECT** | 324 | 4438 / 123 |
| CheckEnv shard, the named subjects plus their inductive blocks owned, frontier assumed | accept | 1664 | 4438 / 123 |

In every claim `digestOk=true`: the witness's claim bytes hash to the public input.

**Item 4 on real stores.** `E1_DRIVERS=1` covered all 25 self-contained claims above. On every one,
`runCertifiedKernelTrie` and `runInterleavedWith` give the same verdict and final environments with identical
keys and identical `ConstantInfo` values: 0 keys only in one, 0 differing. `hasNat` also agrees, and it is false
for exactly `PEv` and `POd`. Kernel times range from 4 to 600 ms per claim for each driver. On the all-subjects
CheckEnv, the trie driver took 3797 ms and the interleaved driver 2086 ms, over 310 keys. The compositional
shard claims run `runInterleavedWith` only, so there was nothing to compare on them.

**Honest rejection: a shard that owns a mutual block's projections without the block.** The first shard claim
owns the 24 named subjects, which include `PEv` and `POd` (the `iPrj`s of the two-inductive block) but not the
block itself. The block is in the frontier, so it is assumed.

The claim fails in `runInterleavedWith`'s planning pass. A copy of `planInterleavedLoop` in the test file
(`diagInterleaved`), which reports instead of returning `none`, stops at:

`plan: buildOwnedDeclsAt none at owned order[22] E1Subjects.POd (iPrj 1)`

with 141 of the 221 order entries assumed. `buildOwnedDeclsAt` (`ClaimVerify.lean:6601-6613`) returns `none`
for an owned projection whose block is assumed and not `blockPromotedToOwned`. Promotion
(`hasOwnedIndProj`/`hasOwnedStandaloneRec`, `:6411-6450`) applies only to native blocks with exactly one
inductive. That is why the `PTree`, `ATree` and `S` projections passed while `POd` failed. `PEv`/`POd` is the
first two-inductive block in order.

This is a claim-shape restriction, not a soundness issue: the verifier refuses rather than accepting. It is
consistent with production, where `Ix/Shard/Environment.lean` `ownedConstsPer` always assigns a whole
check-schedule block, projections included, to one shard. Adding the blocks of the owned `iPrj`/`cPrj`s to the
owned set makes the shard claim accept, in 1664 ms. The harness API `shardCheckEnvClaimTrees` accepts the
partial owned set without complaint; only the verifier refuses it.

**Finding (producer, interpreter): `loadSharedIxonEnv` hangs on a well-founded definition.** In earlier runs,
the subjects included `PTree.size`:

```
def PTree.size : PTree → Nat
  | .node _ ts => 1 + (ts.attach.map fun ⟨t, _⟩ => t.size).sum
```

This is well-founded recursion. With it present in the Lean environment, `loadSharedIxonEnv` stops making
progress after about 5:20 of CPU time, with every thread in `futex_do_wait`. This happened even when
`PTree.size` was not a compile root. It reproduced in 3 runs, and in a bisection probe where only the
`PTree.size` group stalled.

Each single-subject compile of `boolUser`, `PTree`, `ATree`, `PEv`, `S` and `MA` finished in 120-130 s. Removing
`PTree.size` from the file let the run complete. It is not known whether a compiled `ix` binary shows the same
hang; this was only seen under `lean --run`/`#eval`. Bisection files: scratch `probe3.lean`/`probe4.lean`, not
kept in the repository.

## Item 3: advice mutations (executed)

Same file, `E1_MUTATIONS=1`. The modeled blocks are `PTree`, `ATree`, `PEv`/`POd`, `S` and `MA`/`MB` (`MA`/`MB`
is modeled because it has two inductives). The test regenerates the model report with
`IxVM.Model.generateReport` on a model-free copy of the environment, so it has each block's `Payload` layout.

Each mutation then:

1. edits the payload (`env.models[block] := layout'.ser`, with any new model records added to `modelRecords`),
   or edits the witness's records (`VerifyParams.consts`);
2. rebuilds the witness with the producer;
3. runs native `verify`.

On an accept, the test compares the final kernel environment with the honest one, constant by constant.

Commands:

```
E1_MUTATIONS=1 E1_LOG=mut2.log watchrun.sh mut2.out IxCCAiur/tests/ParamsOfEnv.lean
E1_PROJ=1      E1_LOG=proj.log watchrun.sh proj.out IxCCAiur/tests/ParamsOfEnv.lean
```

The producer took 129-130 s. Each claim took 50-900 ms.

**Cases.** Each case is a block and a claim:

| block | claim |
|---|---|
| PTree | PTree.root |
| ATree | ATree.root |
| PEv | PEv.toNat |
| S | S.n_mk (`rfl`) |
| S | S.n |
| S | S.getN |
| MA | MB.val |
| MA | MA.a_mk (`rfl`) |

All 8 honest claims accept, and each final environment is identical to itself when compared.

**Mutations that were rejected.** Every case rejected every mutation below except the projModels swap:

| mutation (exact input) | where it stops |
|---|---|
| drop the payload (`models.erase block`) | `prepare: none` |
| empty payload (`ByteArray.empty`) | `prepare: none` |
| `typeModels[0] := Nat`'s address (a non-advice record) | `prepare: none` |
| `typeModels[0] :=` the block's own `iPrj` | `prepare: none` |
| `ctorModels[0] :=` the claim's target address | `prepare: none` |
| swap `ctorModels[0],[1]` (only `PEv`, `MA` have two) | `planDeclsFinalFrom none` / `prepare: none` |
| swap `iotas[0],[1]` | `planDeclsFinalFrom none` (`PTree`, `ATree`, `PEv`), `prepare: none` (`S`, `MA`) |
| swap `typeModels[0],[1]` (`PEv`, `MA`) | `planDeclsFinalFrom none` / `prepare: none` |
| swap `typeModels[0]` with `ctorModels[0]` | `planDeclsFinalFrom none` / `prepare: none` |
| `projModels[0]` model retyped `D → C` to `D → D`, value unchanged | kernel rejects that definition |
| `recBlock :=` another modeled block's `recBlock` | `prepare: none` |
| payload truncated to its first 32 bytes | `prepare: none` |

In the retype mutation, the iota record is re-addressed to the new model, and both records are added to the
advice list. The kernel rejects the retyped model definition: for example decl 25/31 on `PTree`, and decl
17/51 on `PEv`.

**Accepted mutation: the projection models in swapped order.** Every case with two projection models
accepts the payload with `projModels[0]` and `projModels[1]` exchanged: `PTree`, `ATree`, `S` (3 claims) and
`MA` (2 claims).

In each case the final environment has the same 4 keys with their contents exchanged:

- `defn T._model.proj_0` holds field 1's model, and `defn T._model.proj_1` holds field 0's;
- `thm T._model.proj_0.iota` and `thm …proj_1.iota` are exchanged the same way.

Example from `E1_PROJ`, the `S.n` claim, with `#ab50df3020f7` = the block of both `S` and `PTree`, which are
α-equivalent:

```
honest:  [thm #ab50….proj_1.iota, defn #ab50….proj_1, thm #ab50….proj_0.iota, defn #ab50….proj_0]
swapped: [thm #ab50….proj_0.iota, defn #ab50….proj_0, thm #ab50….proj_1.iota, defn #ab50….proj_1]
diff: keys 47/47, only honest 0, only mutated 0, differ 4 [those four]
```

No user-named constant differs. Neither environment holds a projection function (`projFn i`) or a projection
table. The swapped environment remains internally consistent: `proj_0` is a well-typed model of field 1, and
its iota theorem is true of it.

The danger would be a checker that read `T._model.proj_i` as field `i`'s model. That happens at
`checkProjFn`/`installProjFnStep` (`IxCK/Kernel/Inductives/Modeled.lean:573-596, 720-725`), which checks
`checkProjIota`'s `rhsC == bvar (nF-1-i)` and would refuse this input. That install did not run on any of these
claims: no `projFn` key is present even in the honest run.

So, by execution, this is an accepted non-canonical advice whose effect is confined to derived model keys. By
reading, it cannot change a user constant's meaning while projection functions are installed only through
`checkProjFn`. It is still a case of advice not bound to its position. `insertProjModelPairsAux`
(`ClaimVerify.lean:3343`) assigns keys by position and nothing checks that position against the payload's
content, and any consumer that reads `T._model.proj_i` without `checkProjIota` would be exposed. Not escalated as
a soundness finding.

**Native structure with model advice (`Pt`, single non-nested inductive).** The producer attaches a payload for
`Pt` too (`Pt has payload: true`). With the claim `Check Pt.sum`, all four inputs below accept, and each final
environment is identical to the honest one (38/38 keys, 0 differing):

- the honest payload;
- `Pt`'s payload dropped;
- `S`'s payload placed under `Pt`'s block;
- `S`'s layout with `typeModels := [Pt block]`.

This matches `loadModelAdviceStore` ignoring channel 7 for a block with `blockIsModeled = some false`
(`ClaimVerify.lean:2959-2975`).

**Omitted assumed records (shard claim).** The shard claim is the 24 subjects plus their blocks, with the
frontier assumed. It has 30 assumption leaves. The test removed each leaf's record from `consts` in turn:

- 28 of them **reject**. Removing an `iPrj` (`Nat`, `List`, `Bool`, `Eq`, `Array`, `Ordering`) or `Bool.true`
  stops the claim at `prepare: none`. Removing a definition (`rfl`, `ite`, `instAddNat`, `PEv.brecOn`, …) stops
  it in `runInterleavedWith`.
- 2 **accept**: `E1Subjects.S.mk` and `E1Subjects.MA.mk`. Both are `cPrj`s of blocks the claim owns, and in both
  cases the final environment is identical to the honest one (260/260 keys, 0 differing).

A constructor projection's address is `mutCtorProjAddr(block, i, cidx)`, so the verifier can recompute it from
the owned block without the record. Meaning is unchanged; not a finding.

## Items 9-11: con-leche candidates (executed, except where noted)

File `IxCCAiur/tests/ConLecheCases.lean`. Each case puts forged constants into a copy of the elaborated
environment, without checking: `Ix.LeanExport.environment` over the original constants plus the forged ones.
This test file cannot import `Lean.Environment`'s private scope, so it cannot insert into the existing map.

For each case, the producer `loadSharedIxonEnv` compiles the subjects. Each `Check` claim then reports:

- native `IxCCAiur.IxVM.verify`;
- the shipped trie kernel `runCertifiedKernelTrie`, run on the verifier's prepared declarations;
- the IxCK reference fold `Ix.Kernel.Cached.checkDecls .verified`, on the same declarations.

Limitation: on modeled blocks the reference fold refuses even the honest control. Its unit check ("not
implemented yet: units: a generated record of the unit at position 2 declares …") does not accept the
verifier's prepared declaration list. It is a valid second opinion only on native blocks.

Commands, each one run separately (each producer call is about 2 min):

```
E1_CL_CASES=foo,n                       E1_LOG=cl1.log timeout 900 watchrun.sh cl1.out IxCCAiur/tests/ConLecheCases.lean
E1_CL_CASES=color,mcolor                E1_LOG=cl2.log timeout 900 watchrun.sh cl2.out …
E1_CL_CASES=mcolor E1_CL_LOOP_ONLY=1    E1_LOG=cl3.log timeout 600 watchrun.sh cl3.out …
E1_CL_CASES=mutredex,recpos             E1_LOG=cl4.log timeout 900 watchrun.sh cl4.out …
```

**Upstream fixtures could not be fed directly.** `Ix.LeanExport.importFile` refuses `corner_rule_selfref.ndjson`
with `:35: expression: index 100 out of sequence, expected 22`. The forger appends records out of
sequence, and the reader is strict. Every case below is therefore reconstructed by hand from the fixture's
description in upstream `tests/e2e-expected.txt`. For how many of upstream's fixtures load at all, see C9.

### Item 9: large eliminator from `inductive Foo (α : Sort u) : Sort u | mk : α → Foo α`

Lean's elaborator refuses the declaration ("Invalid universe polymorphic resulting type … may be `Prop`").
The kernel's `addDecl` accepts it as a kernel `inductDecl`, and generates
`Foo.rec.{u} : ∀ {α : Sort u} {motive : Foo α → Prop}, (∀ a, motive (Foo.mk a)) → ∀ t, motive t`, which only
eliminates into `Prop`.

The test forges `Foo.rec.{v,u}` with `motive : Foo α → Sort v`, rules unchanged apart from the motive binder.
Lean's kernel then accepts two uses, because it trusts the stored recursor:

- `Foo.big.{u} (α : Sort u) (x : Foo α) : Nat := Foo.rec.{1,u} (fun _ => Nat) (fun _ => 0) x`;
- `Foo.atProp (p : Prop) (x : Foo p) : Bool := Foo.rec.{1,0} (fun _ => Bool) (fun _ => true) x`.

| claim | IxVM-C verify | trie kernel | reference fold |
|---|---|---|---|
| Check Foo, Lean's recursor (control) | ACCEPT | ok | ok |
| Check Foo, **forged large recursor** | **ACCEPT** (61 ms) | ok | ok |
| Check Foo.big (uses it at `u`) | ACCEPT | ok | ok |
| Check Foo.atProp (uses it at `u = 0`) | ACCEPT | ok | ok |

**Confirmed: IxCK accepts the block with the large recursor**, and also accepts it with the small one. Which
eliminator the block gets is read off the stream's recursor. By reading:

- `isProp := Level.isZero s` is false for `s = u`;
- so `checkStructFieldSortsI` (`SumInstall.lean:123-138`) only checks each field's universe `≤ u`;
- the only guard is the two-or-more-constructor one (`NativeInstall.lean:589`).

**No wrong consequence found, and by argument none exists:**

- At `u = 0`, every field's sort is `≤ 0`, so every field is a proof. That is exactly Lean's
  subsingleton-elimination condition for a one-constructor `Prop`, so `Foo.rec.{v,0}` is an eliminator Lean
  itself would grant to the `Prop`-specialised copy of `Foo`.
- At `u ≥ 1`, `Foo α` is not a proposition, and there is no restriction.

The per-field universe check makes the large eliminator sound at every instance. So it accepts more than Lean,
a "sound superset" as upstream calls it, and nothing proved inconsistent. `Foo.atProp` only rebuilds `Bool`
from a proof and cannot inspect the proof.

### Item 10: self-referential recursor rules

The rules are forged so that each field-free rule's right-hand side is `rec <prefix> C`. For `Color`, for
example: `fun motive r b => E1CL.Color.rec.{u} motive r b E1CL.Color.r`.

| case | result |
|---|---|
| native `Color` (`r \| b`), Lean's rules: control | ACCEPT |
| native `Color`, forged rules | **producer refuses** (`compileReport: recursor check failed: the recursor at member 0 … is not a published recursor of the family of E1CL.Color`); the verifier is not reached |
| modeled `MColor`/`MOther` (2 inductives), Lean's rules: control | ACCEPT (139 ms) |
| modeled `MColor`/`MOther`, **forged rules**: `Check MColor` | **ACCEPT** (158 ms); trie kernel ok |
| modeled, forged rules: `Check MColor.rec` | **ACCEPT** (157 ms) |
| modeled, forged rules: `Check MColor.loop` | **no answer**: the producer finished (127 s) and built the witness; `verify` then ran single-threaded at 100 % CPU with constant RSS (2.9 GB) for about 6.5 min until `timeout 600` killed it |

`MColor.loop : MColor.rec (motive_1 := fun _ => Type) (motive_2 := fun _ => Type) MColor MColor (fun _ _ => MColor) MColor.r := MColor.r`
is added to Lean without checking, because Lean's own check would ι-loop.

**Finding (confirmed by execution): on the modeled route, native `verify` accepts a block whose recursor rules
are self-referential**, as R26 row D predicted by reading. The forged rules are
`fun motive_1 motive_2 r b o => MColor.rec motive_1 motive_2 r b o MColor.r` (and `… MColor.b`). Lean's
replay, and upstream since #645, reject such a block.

The installed rule unfolds to itself. `verify` on the definition whose type ι-reduces at that rule runs without
answering in constant memory. That is the behaviour upstream recorded before #645 (exit 124, timeout). It was
not measured whether the kernel's fuel would eventually stop it with a reject, but it gave no answer in
6.5 min.

On the native route the producer refuses the forged recursor before any claim is built. So this run did not
exercise the native verifier's `nativeRulesOk` (`NativeInstall.lean:606-609`, which compares the stored rules
with the generated ones). By reading, it rejects them.

### Item 11: recursor types equal to the generated ones only up to definitional equality

- **Native, `N` (`z | s : N → N`):** the forged `N.rec` has motive `N → (fun x : Type u => x) (Sort u)`. The
  **producer refuses it** with the same `recursor check failed … is not a published recursor of the family`
  error, so the verifier is not reached.
- **Modeled, `MutA`/`MutB`** (reconstruction of `mutual_rec_motive_redex`): `MutB.rec`'s own motive `motive_2`
  gets the codomain `(fun x : Sort (u+1) => x) (Sort u)`.
  - The control (Lean's recursors) is ACCEPTED.
  - The forged block is also **ACCEPTED**: `Check MutA` in 193 ms and `Check MutB.rec` in 191 ms, with the trie
    kernel ok.
  - This is likely the defeq-permissive acceptance that R26 row G predicted. However, the run did not record the
    claim addresses, so it is not yet confirmed that the forged type reached the Ixon rather than a regenerated
    one. The file now prints `@address` per claim (not yet executed). **Rerun `E1_CL_CASES=mutredex` and compare
    the addresses before treating this as a finding.**
- **Nested `TL | leaf | node : List TL → List (List TL) → TL`** (reconstructions of `corner_recpos_perm_names` and
  `corner_recpos_split_copy`):
  - The control is ACCEPTED (1219 ms).
  - `rec_1`/`rec_2` renamed into each other: **the producer refuses** ("the input recursor E1CL.TL.rec_1 is not
    filed at its family's block and the motive its name gives it").
  - An extra `rec_3`: **the producer refuses** ("the compile block of E1CL.TL.rec_2 is not exactly its family's …
    recursors").
  - In both cases the verifier is not reached.
- `corner_recpos_merge_defeq` was not reconstructed.

## Item 4: the two kernel drivers on the fixture stores (executed)

File `IxCCAiur/tests/KernelDrivers.lean`. For every self-contained claim of `IxCCAiur.IxVM.Fixtures` that is
named at top level (the stores are `private`; the file reads them with `Environment.evalConst` under their
`_private.IxCCAiur.IxVM.Fixtures.0.…` names, nothing exposed), it builds the claim with the fixture helpers,
gets the shipped kernel input from `prepareCheckStore` / `prepareCheckEnvStore` / `prepareEvalStore`, and runs
on that one input both `runCertifiedKernelTrie preOk ev ds` and
`runInterleavedWith (validatorAllowsNativePrims v) rt blake3PureWords st` (assumed set empty). It compares
verdicts, `seedsStored` under each, and the final `Env`s key by key (`ConstantInfo` has `DecidableEq`), and
`FinalEnv.hasNat`.

Command: `capped-run.sh lake -d IxCCAiur env lean IxCCAiur/tests/KernelDrivers.lean` (wall 1.7 s).

| store / claim | verify | trie driver | interleaved driver | input | final envs |
|---|---|---|---|---|---|
| Check id | 1 | ok, seeds ok | ok, seeds ok | preOk false, 1 decl | equal (1 key) |
| Check sharedId | 1 | ok | ok | preOk false, 1 decl | equal (1) |
| Check aliasId | 1 | ok | ok | preOk false, 2 decls | equal (2) |
| Check False iPrj / rPrj / block | 1 | ok | ok | preOk true, 1 decl | equal (2) |
| Check separated False rec | 1 | ok | ok | preOk true, 1 decl | equal (2) |
| Check forged False (negative) | 0 | reject | reject | preOk true, 2 decls | n/a |
| CheckEnv tree | 1 | ok | ok | 2 decls | equal (2) |
| CheckEnv unowned dep | 1 | ok | ok | 2 decls | equal (2) |
| CheckEnv missing dep (negative) | 0 | no kernel input (prepare `none`) | — | — | — |
| Eval alias→id | 1 | ok | ok | 2 decls | equal (2) |
| Eval id→alias (negative) | 0 | ok | ok | 2 decls | equal (2); rejected by `checkEvalEnvPair` |
| Check unbox | 1 | ok | ok | 2 decls | equal (5) |
| Check box block | 1 | ok | ok | preOk true | equal (4) |
| Check PUnit cPrj (role table) | 1 | ok | ok | preOk true | equal (3) |
| Eval beta | 1 | ok | ok | 2 decls | equal (2) |
| Eval in→in (negative) | 0 | ok | ok | 1 decl | equal (1); rejected by `checkEvalEnvPair` |
| Check unattached rec (negative) | 0 | no kernel input | — | — | — |
| Check id, validator 4 | 1 | ok | ok | 1 decl | equal (1) |

**Result: no difference** in verdict, seeds, final keys, declarations or `hasNat` on any of the 20 fixture
claims. Caveat: these stores are tiny (1-5 constants, no Nat literals, no modeled block, no assumptions); the
fixtures under `#guard let …` (inline stores) were not included. The producer-built stores of item 1 are a
better test of R18 R2. There, the two drivers were also compared, on 25 claims over about 4300 constants, and
again showed no difference. See "Item 4 on real stores" under item 1.

## Item 2: IxVM-A in execution mode (skipped: cost over the 15-minute rule; checked by reading and `--no-build`)

The harness runs IxVM-A through the Rust host `ixvm-proof test <artifact> <case file>`
(`Tests/Ix/IxVM/Harness.lean`: `programHost` runs `cargo build --release --locked -p ixvm --bin ixvm-proof
--features parallel`; `programArtifact` exports the IxVM-A `.aiur` through `formal-codegen`). In this worktree:

- there is **no `target/` directory** at all, so the host is a cold Cargo release build of the `ixvm` crate
  graph (`Cargo.lock` has 510 packages);
- `lake build formal-codegen --no-build` reports `ix/ix_rs` (the Rust FFI static library, also built by Cargo
  into `target/ix-ffi/<tag>`) out of date, so exporting the artifact also needs a cold Cargo build plus a
  relink;
- the cached IxVM-A artifacts in `~/.ix/cache/aiur/` date from Nov 6 and key on the exporter binary, so they
  are stale for this HEAD.

Estimated cost: two cold Cargo release builds (`ix_rs`, `ixvm-proof`), 20-40 min of the machine, plus the
artifact export (unmeasured). Not run, per the 15-minute rule. No other checkout's `target/` was reused
(the only one with ix crates is `ix.sb-ixcc-merge`, which is off limits). Consequently every result below is
**IxVM-C only** (native `IxCCAiur.IxVM.verify`); no agreement/disagreement table with IxVM-A exists. Note
(R18 M7, by reading): with `IX_IXVM_HARNESS_BACKEND=ixvm-c` the harness would run the **pinned** compiled
artifact, not this tree's `verify`, so it would be stale too; native `verify` is the IxVM-C side throughout.

## Item 7: host scans (skipped: no usable `ix` or `.ixe`)

`.lake/build/bin/ix` exists but is from Dec 13; `lake build ix --no-build` reports `Ix.Cli.FormalAggregate` and
`ix/ix_rs` out of date (HEAD `29e4825e0` is Dec 17). Rebuilding needs the cold Cargo build of `ix_rs_net`
(no `target/`), then compiling Init or Init+Std to an `.ixe` (`ix compile`). Estimated well over 15 min
(Cargo cold 15-30 min; an Init+Std compile is minutes to tens of minutes on top). No `.ixe` for this tree was
found in the repository root or the audit directory (no tree walk was done). Scans (a)-(g) were not run.

## Status of every item (written at handoff, abbreviated)

| # | status | verdict |
|---|---|---|
| 1 | done | all 24 `Check` claims and the all-subjects `CheckEnv` accept; one honest reject (shard owning a mutual block's `iPrj`s without the block), which accepts once the blocks are owned; producer hang with `PTree.size` (well-founded recursion) under the interpreter |
| 2 | not started (skipped) | cost of cold Cargo builds, over the 15-minute rule |
| 3 | done | every mutation rejected except two. (a) A swap of `projModels[0]`/`[1]`: accepted, and only the derived `T._model.proj_i` keys are permuted. (b) Omitting an owned block's `cPrj` assumption leaf: accepted with an identical final environment. Not escalated |
| 4 | done | no driver difference on 20 fixture claims plus 25 real claims |
| 5 | not started | `Regressions.lean` written; dry elaboration is clean; never run |
| 6 | not started | `Regressions.lean` `runLoose` written; never run |
| 7 | not started (skipped) | no current `ix` binary or `.ixe` |
| 8 | not started | `ParamsOfEnv.lean` `E1_TIMING=1` written; never run |
| 9 | done | IxCK and native verify ACCEPT the large `Foo.rec.{v,u}` on `Sort u`; argued sound instance-wise, no wrong consequence |
| 10 | done | **modeled route ACCEPTS self-referential rules** (`MColor`), and `Check MColor.loop` loops without an answer (6.5 min, constant memory); native route: the producer refuses |
| 11 | partial | modeled `MutB.rec` with a defeq motive: ACCEPT (addresses not yet checked; rerun needed); native `N` and `TL` permutation/copy: producer refuses; `merge_defeq` not done |
| 12 | partial | static reading only. `annotateFinal` (CF:2400, 2437) reads a written annotation to skip its own derivation. As the coordinator corrected, `proofFastPairFinal` (CF:1033, 1802-1808) decides proof irrelevance from annotations, and its `.no` disables the irrelevance check. The binder-split counter (`ParamsOfEnv.lean` `E1_BINDERS=1`) is written but not run. No counting copy of the core was built (estimate: hours of work to copy `CoreFinal` and its driver chain with counters) |
| C1-C8 | not started | — |
| C9 | not started | `FixtureImport.lean` written; never run or elaborated. Known: `corner_rule_selfref.ndjson` is refused by `Ix.LeanExport` (index out of sequence) |

## Files added (all untracked, under `/home/sam/repos/ix.e2e-soundness/IxCCAiur/tests/`)

| file | builds | tests |
|---|---|---|
| `KernelDrivers.lean` | yes (run) | item 4 on the fixture stores |
| `ParamsOfEnv.lean` | yes (last dry elaboration clean before the `E1_BINDERS` addition; that addition is not elaborated) | items 1, 3, 8, 12 binder split; `E1_DRIVERS` / `E1_MUTATIONS` / `E1_PROJ` / `E1_TIMING` / `E1_BINDERS` |
| `Regressions.lean` | dry elaboration clean before the `runLoose` producer extension; that extension is not elaborated | items 5, 6 |
| `ConLecheCases.lean` | yes (run; the last edit, which adds `@address` to the rows, is not elaborated) | items 9-11 |
| `FixtureImport.lean` | not elaborated | C9 |

No lakefile change. No existing file modified. Every lean process is dead; no `flock` holds `.heavy.lock`.

```
$ git -C /home/sam/repos/ix.e2e-soundness status --short
?? IxCCAiur/IxCCAiur/IxVM/ModeledProjFixture.lean   (pre-existing, not mine)
?? IxCCAiur/IxCCAiur/IxVM/RouteAgree.lean           (pre-existing, not mine)
?? IxCCAiur/tests/ConLecheCases.lean
?? IxCCAiur/tests/FixtureImport.lean
?? IxCCAiur/tests/KernelDrivers.lean
?? IxCCAiur/tests/ParamsOfEnv.lean
?? IxCCAiur/tests/Regressions.lean
```
