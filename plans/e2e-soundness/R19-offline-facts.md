# R19: offline facts (W7): inventory, classification, routes

Tree: `/home/sam/repos/ix.e2e-soundness` at `29e4825e0`. Read-only review. Nothing was built or run.
Line numbers refer to that tree.

## 0. Summary

- I found 21 distinct fact groups on shipped accept-path capstones. 6 are class (a), 13 are (b),
  and 2 are (c). A third (c) fact, `hRunTrans`, is reclassified below.
- **`hRunTrans` is not a hypothesis about prover input.** It says that the fixed `Src` program
  computed from the pinned closure gives the same result as the Lean function
  `IxCCAiur.IxVM.verify` on every input. The theorem is about the program, not about a run. The
  verifier never executes it, so it can never be checked per run. It is provable: the
  proof-producing translator (`IxCC/IxCCTranslate/Gen.lean`, `ixcc_sat`) already proves it in CI.
  The proof is generated in a temporary workdir and reduces the fact to one Boolean,
  `IxccAll.manifest.agrees fr.levels.src = true`, which CI then evaluates natively. No module in
  the tree contains that proof, and no capstone cites it. AP03 can become a release path once the
  generated proof is part of the build.
- No closed fact about the IxVM-C artifact can currently be proved by kernel evaluation. The
  checks on the keys alone take seconds natively (`BatchVerifier.lean:245-247`), so they can
  move into the executed verifier. The facts that tie the compile pipeline to the key do not fit
  any route available today. The pipeline is a 2436-function, 9.5 MB program with a 21.6 MB
  package, 317 circuits, about 30-60 min of native time and 20-40 GB. The only route to a kernel
  theorem is per-function and per-circuit certificates, routes (ii) and (v).
- No capstone in the inventory has all of its premises instantiated together at the shipped
  artifacts.

## 1. Inventory

Codes: **a** = a closed fact about constants in the tree. **b** = a fact that mentions an
artifact outside the tree, bound by a digest. **c** = a fact that quantifies over prover input
or over runs.

Main capstone **K1** is
`StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked`
(`IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/StreamDriverFixedE2E.lean:1029`), plus its
two-run sibling at `:1474`. It is used on AP03 and AP04, and is
cited for them in `Ix/Cli/ClaimPolicy.lean:468-482`. `ShippedLinkGateSound.shipped_link_gate_single_run` and
`_two_run` (`ShippedLinkGateSound.lean:230,297`) restate K1 with one Boolean, `hOk`, and keep
`hFront`, `hLink`, `hb`, `hex`, `hk`, `hBind` and `hRunTrans`.

The second family, **K2**, is the per-chip 1-hop extraction capstones cited for AP19
(`CompiledIxVMOuterExtract.lean:2914-3616`). Its hypotheses sit in section `variable` blocks at
`:2916-2984` and `:3280-3283`, which breaks AGENTS §2 ("nothing hidden in section
`variable`s"). K2 takes the same chain as K1, with two differences. `hDepthCap` and `hHfuel`
(`:2953-2959`) stay open: they are not discharged by `decide` at the pinned dimensions as in K1.
K2 also adds outer-key and aggregation-key facts.

| # | Fact (where stated) | Used by | Evaluated today by | Size of the computation | Class |
|---|---|---|---|---|---|
| F1 | `hFrontDrv`: `frontCertified bytes … = .ok fr` (K1 `:1036`) | K1, K2, CompiledDriverBridge, IxVMCert, ConcreteArtifactWitness (34 files) | `ShippedLinkGate.front` in native `check-ixvm-fir` (`Scripts/CheckIxvmFir.lean:72`, ci.yml:2027) | Certified front half on `pureVerify.ixe` (closure_blake3 `c544b4…`, produced by `ix-compile` in CI) | b |
| F2 | `hLinkDrv`: `linkTypedWithEnv … profileRows = .ok l` (K1 `:1040`) | same | `ShippedLinkGate.link` (native) | Full link: 2436 inlined functions, fused, const-folded, stream-eliminated | b |
| F3 | `hStrict`: `evaluateCertifiedCutoverChecks … .strictOk` (K1 `:1044`) | same | gate check "hStrict" (`ShippedLinkGate.lean:167,212`) | Linear in the linked program | b |
| F4 | `hLinked`: `checkLinked l` (K1 `:1054`) | K1, K2 | gate (native), plus `rfl` on 31 emitted bodies in `Scripts/CheckIxvmFir.lean.in` (kernel) | 31 bindings, scalar guard over all FIR functions | b |
| F5 | `hb hex hk hsys hdec hroot hpin hT` (K1 `:1060-1078`) | K1, K2 (`hbV … hpinV`) | gate checks (`ShippedLinkGate.lean:226-237`) | Per-chip build and key generation over 317 circuits; `hpin` hashes the 21,641,798-byte package; `hT` builds the fixed traces | b |
| F6 | `hCount hExpand hPtrSlope hPtrSlack hRom` (2436, 5, 1, 54, 47119570808340480; K1 `:1079-1085`) | K1 | gate | Projections of F2 and F5; `hFuel` and `hFold` hold by `ShippedLinkGate.link` | b |
| F7 | `hBind`: `checkTranslatorBinding fr.levels … = true` (K1 `:1047`) | all of the above | `ixvm-translate-check-all` (`IxCC/IxCCTranslate/Tools/box/CheckAll.lean.in:36-38`, native) via `Scripts/VerifyIxvmTranslateClosure.sh` (ci.yml:2029) | 7 constructor checks on `fr` | b |
| F8 | `hRunTrans` (K1 `:1049`; 34 files) | all of the above | Reduced by a kernel-checked generated proof (`Root.lean.in`: `IxccAll.verify_run`; `RootUse.lean.in:125`: `verify_run_of_agrees`) to F8′ | Whole-closure translator proof; CI kernel-checks it with `-DmaxHeartbeats=40000000` and 12 Data parts | c-shaped, provable; see §2 |
| F8′ | `IxccAll.manifest.agrees fr.levels.src = true` (`RootUse.lean.in:211,314`) | the `_instantiated` capstones in the temporary workdir | `ixvm-translate-check-all` (native) | Comparison of the manifest with `src`; `p.size` constants (count not in tree, see E1) | b |
| F9 | Key checks on the IxVM-C key: `hkey hbase hplain hfixed hbl hqn hqpow` (K1 `:1065-1069,1085`) | K1, K2, AP04 (where `checkFixed` is skipped, O-4) | gate, and also `checkFixed` at verify time on AP03 (`BatchVerifier.lean:360`) | "Seconds" per key (`BatchVerifier.lean:245-247`) | b |
| F10 | `keyChecksPinnedImported` as a hypothesis (in 30 files; for example `MultiStarkAggrPcd`, `CompiledIxVMAggrE2E`, `FrontendTiling2E2E`); in K1 and K2 it is a *conclusion* | aggregate and PCD capstones (AP13-AP17) | `checkFixed` at verify time; `formal-keys` | Key checks plus the fixed root recomputed from the fixed traces (`CertiFriP3/KeyChecks.lean:197-208`): an LDE and a Merkle hash | b |
| F11 | `outerKeyCheck false "compact"/"balanced" vkBytes fixed` (`Ix/Cert/MultiStark/OuterCompact.lean:1115`; consumed inside the conclusion of `verifyEp1CompactPinned_sound_bits_124_ep1`, `OuterCompiledPinnedSound.lean:306-320`, as `∀ fixed, outerKeyCheck … → …`) | AP34, AP35; AP19 through `checkOuter` | `ep1-pinned-keys` (`Scripts/CheckEp1PinnedKeys.lean`, ci.yml:1706-1711, nightly.yml:283-288) | Derive the outer key in Lean from the recursion spec, then the one-shard key checks and the fixed root over `outerTables` | a (key and traces are functions of tree constants; the pinned digest is a Lean literal) |
| F12 | `LO : OuterLink recursionSource … keyO sysO TO`, `hret`, `hsysO hckO hwO hrootO hkcO` (`CompiledIxVMOuterExtract.lean:2979-2984`) | K2 | `formal-keys`, `ep1-pinned-keys` | Compile and key-generate the recursion program | a |
| F13 | `InnerAggrKeyBound progA kA` (`CompiledIxVMOuterExtract.lean:836`) with `hprog : aggregateProgramWithIxvmKeyPure vkV = .ok progA` | K2, LadderExtractE2E | `formal-keys --with-aggr-c` (ci.yml:1964) | Build the aggregation program around the IxVM-C key, then compile, key-generate and run `keyChecksPinnedImported` | b (embeds `vkV` from F5); a for the handwritten `MultiStark.aggregateProgram` variants (`:3097`) |
| F14 | `checkChildKey vkA 18 = true` (`FixedChildBridge.lean:267`, `FixedDynamicBridge.lean:85,167,218,376`) | fixed aggregation, AP17 | `check-ixvm-child-keys` on `formal-keys --export` (ci.yml:1957-1967) | `keyOk`, the per-circuit row-weight mirror ("costly", parallelised per circuit) and bounds | b |
| F15 | `linkA : DigestLink …` (`CompiledPcd.lean:118,216,414,494`; `CompiledIxVMFixedAggrRootedE2E.lean:75`) | PCD and fixed aggregation | nothing evaluates it directly; reducible by `programLink_formalKey_of_checks` (`Ix/Cert/ProgramBridge/RootFacts.lean:198`) to executed equations | Compile and key-generate the aggregation program | a |
| F16 | `ShippedHopsBindPins kA hops pins` (`CompiledIxVMOuterExtract.lean:893`) | 4-hop and 8-hop extraction (AP20) | `check-tiling2-links`, `wide-hop-pins`, `CheckTiling2Keys` (CI) | BLAKE3 of each hop key compared with pins in `tools/ep1-tiling2/outer-meta.json`, plus claim-spec templates | b |
| F17 | IxVM-A: `L : IxVMLink key sys T idx`, `hdec hkey hbase hplain hfix hks hT hroot hbl hqn hqpow` (`Ix/Cert/IxVMBridge/EndToEnd.lean:42-52`) | AP01, AP02, AP05 (no theorem joins acceptance to the claim, P-1) | `formal-keys`, `CheckFormalKeys`; reducible to executed equations on `IxVM_A.source` by `ixvmLink_formalKey_of_checks` (`Audit.lean:150-167`) | Compile and key-generate IxVM-A | a |
| F18 | Route D: `verify pins exe bin thm eqs … = some out` (`IxCC/IxCCCorrect/Ep1Bridge/Shipped.lean:212`) | AP34, AP35 | `lake env lean --run IxCC/tools/VerifyRouteD.lean`, i.e. the Lean **interpreter** (from `Scripts/VerifyEp1Elf.lean`) | Decode an ELF plus a binary closure plus a theorem closure up to 128 MiB (`VerifyRouteD.lean:22-24`), then `KernelFront.accept` | b |
| F19 | CertiFRI numeric side conditions at shipped parameters: `hClock`, `groupedCallDepth`, `checkStaticHfuelParametric`, 124/123-bit arithmetic | K1, K2 | kernel `decide` (`CompiledDriverBridge.lean:3580-3602`; `StreamDriverFixedE2E.lean:1103-1104`); K2's `hDepthCap` and `hHfuel` remain open | Nat literals | a |
| F20 | `c23 : CertifiedBindings23Cert` plus `hBindFids` (22 proof-carrying binding entries; `CertifiedBindings23.lean:944`) | non-`checkLinked` capstones, for example `compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e` (`CompiledIxVMOuterExtract.lean:2321`, cited in `NonVacuityWitnesses.lean:606`), and the CompiledDriverBridge family | **nothing** evaluates it on the shipped link | Per-binding simulation proofs about the shipped link | b, and unevaluated |
| F21 | `hDLTrace : ∀ s, sem.DynamicLinkValid s → accepts …` (`CompiledIxVMOuterExtract.lean:3156,3187`) | catalog extraction variants | nothing | Quantifies over every dynamic-link statement | **c** |
| F22 | `hWf : WellFounded sem.Dep` and `hStep` (`CompiledIxVMOuterExtract.lean:3092-3093,3123`) | catalog and aggregate variants | nothing | Quantifies over the aggregation semantics; D4 class P-3 to P-6 | **c** |

Counted as fact groups: **a** = F11, F12, F15, F17, F19, plus the handwritten-aggregation half of
F13 (6). **b** = F1-F7, F8′, F9, F10, F13 (IxVM-C half), F14, F16, F18, F20, with F1-F6 tracked
as one pipeline group (13). **c** = F21, F22 (2), plus F8 as the c-shaped but provable case.

## 2. `hRunTrans`, settled

The statement (K1 `:1049-1053`, and identical in all 34 files):

`∀ (p : VerifyParams) d0…d7, ∃ k, Src.run fr.levels.src k manifestRoot [encVerifyParams transCIds p, .lit d0, …, .lit d7] = .ok (.lit (IxCCAiur.IxVM.verify p d0 … d7))`

- **What it says.** The `Src` program that the front half extracts from the pinned closure
  computes `IxCCAiur.IxVM.verify` on every input. It also terminates, which is what `∃ k` says.
  The only free objects are `fr`, `manifestRoot` and `transCIds`, and they are fixed by the
  artifact. `p` and `d` range over all inputs, so this is functional correctness of a fixed
  program. It is not an assumption about the run being verified.
- **What uses it.** `cd3RootAgreement_of_*_translator` (`CompiledDriverBridge.lean:340,502,796`)
  and `certifiedIxVMLinkedBelow_of_certifiedCutover` (`:228`) consume it. Those yield
  `CD3RootAgreement` (`IxVMCertChain.lean:1548`), the step that turns "the circuit accepted" into
  "`IxVM.verify … = 1`".
- **Executed code does not enforce it.** No verifier path runs `Src.run`, and checking it per run
  is impossible anyway because it quantifies over all inputs.
- **It is provable, and is proved in CI.** `Scripts/VerifyIxvmTranslateClosure.sh` (ci.yml:2029)
  does the following:
  1. dumps the whole closure;
  2. runs `ixcc_sat` over it;
  3. kernel-checks `IxccAll.verify_run` (`IxCC/IxCCTranslate/Tools/box/Root.lean.in`, fenced to
     the three standard axioms);
  4. kernel-checks `verify_run_of_agrees` (`RootUse.lean.in:125-131`), which proves `hRunTrans`
     exactly, with `manifestRoot := IxccAll.manifest.root` and `transCIds := pureVerifyCIds`;
  5. kernel-checks the `IxccAll.*_instantiated` capstones (`RootUse.lean.in:195-431`), which
     replace `hRunTrans` with `hag : IxccAll.manifest.agrees fr.levels.src = true`.

  `cmp` (ci.yml:2033) ties the translated closure to the closure the gate checked.
- **What remains.**
  1. All of this lives in `$tmp/translate`. The generated `Data*.lean`, `All.lean` and
     `RootUse.lean` are never committed or built by lake. No tree capstone and no CLI citation
     names an `_instantiated` theorem.
  2. `hag` (F8′) is evaluated natively.
  3. In the tree, the translator has been applied only to a 57-constant `Level` slice
     (`IxCCAiur/IxCCAiur/Translate/Slice/*`).

  The fix is to make the generated modules a lake build target, or commit them, and cite the
  `_instantiated` capstones. `hRunTrans` then becomes F8′, which belongs to the (b) group F1-F7.

## 3. Routes per group

Two constraints decide most of this.

- **Kernel cost.** Lean's kernel accelerates only `Nat` literal operations. A `ByteArray` or
  `Array` constant is an explicit term, so the 21.6 MB package as a term would be tens of
  millions of nodes. No large evaluation in the tree has the shape of these facts. The largest
  kernel work in CI is *proof checking*: the whole-closure translator `All.lean` at 40M
  heartbeats, plus KernelReplay. Evaluation in the kernel is limited to Nat literals
  (`shipped_ixvm_c_driver_opt_ok`) and `rfl` on 31 FIR bodies (`CheckIxvmFir.lean.in`). Even a
  toy one-circuit key needs a hand-split proof of `Pinned.keyOk`
  (`CompressWrapMultiHopE2E.lean:7946-`); plain `decide` does not do it.
- **What running code can give.** Running code never yields a kernel theorem. Routes (iii) and
  (iv) turn an O-hypothesis into an executed hypothesis on the accept path. AGENTS §2 allows
  this ("the shipped binary evaluates that exact fact on the same path"). A fact checked once
  offline by CI stays an observed run.

| Group | (i) kernel `decide`/`rfl` | (ii) certificate + small kernel checker | (iii) at verify time | (iv) certified ELF + digest | (v) split | Recommendation and what stays assumed |
|---|---|---|---|---|---|---|
| **G1: IxVM-C compile chain** F1-F7, F8′, F20 | Infeasible: 30-60 min native and 20-40 GB, with byte terms of 9.5 to 21.6 MB | Feasible only per function: a recheck certificate per FIR or lowered function plus `KeyGraphSem` per circuit (2436 functions, 317 circuits). Precedent: the translator kernel-checks the whole closure per function. Checker shape: for each function, the committed data `fun_i` is checked against the committed `src_i` by the existing `Recheck` and simulation lemmas; for each circuit, key node `c_j` is checked against `lower(fun…)` | Infeasible (a full compile on every verify) | Plausible if IxCC can compile `ShippedLinkGate.ok` (Lean `HashMap`, `Task`, about 1 h). It removes trust in the Lean compiler but stays a CI observation (experiment E6) | Required in order to use (ii) | **Short term: no feasible route to a theorem.** Collapse everything into one named, digest-bound assumption, `ShippedIxvmCLinked (closure c544b4…) (package 26fee7…) (vk 01c2e0…)`: an existential over `fr`, `l`, `pc`, `ex` and `key` with all Booleans true, evaluated by the native gate. Retire F20 (the `c23` capstones) from citations, because nothing evaluates it. **Long term:** (v)+(ii). Even then, the closure's link to the Lean source (`ix-compile`) stays assumed unless the `Src` program is restated as a committed constant (§4) |
| **G2: `hRunTrans`** F8 | n/a (quantifies over inputs) | **Already exists** (`ixcc_sat`) | n/a | n/a | done per function | Build the generated proof with lake and cite the `_instantiated` capstones. What stays assumed is F8′ only, inside G1 |
| **G3: key-only checks** F9, F10, F14, F11, and `hkcO`/`hrootO` in F12 | Infeasible for the fixed-root part, which hashes the LDE of the fixed traces (size unmeasured, experiment E5). The structural part may be feasible per circuit with key data in Nat chunks (E3) | Weak: the checker would have to redo the same work | **Feasible**: "seconds" per key (`BatchVerifier.lean:245-247`); host verifier only, no circuit change. AP03 already runs `checkFixed`; AP04, AP05 and AP16 skip it (O-4). For EP1, the ELF already runs the key phase (`readKeyRaw32`, `keyCheck32`) but not `outerKeyCheck`'s fixed root, which needs the fixed traces, either regenerated from `outerTables` or embedded | the same check compiled into the certified EP1 ELF | per circuit | **(iii).** Run `checkFixed` or `outerKeyCheck` inside the verified function the capstone names, on every route; ban the cache on release paths (L5). On the EP1 path, compute it inside `verifyEp1*Pinned` so that only the x86 model is trusted. Assumed: the Lean compiler on `ix verify` paths (none on the ELF path) |
| **G4: program-to-key links** F12 (`LO`), F13, F15, F17 | Infeasible: whole-program key generation | (v)+(ii) as in G1, but smaller programs | Probably too slow per verify; key-generation time for IxVM-A and aggregation is unmeasured (E4) | as in G1 | per circuit | Short term: named, digest-bound assumptions per program (`ixvm-a`, `aggregation`, `aggregation-c`, the recursion outer keys), evaluated by `formal-keys`/`CheckFormalKeys`. These are functions of tree constants (except F13-IxVM-C), so they are the best (v) candidates |
| **G5: tiling2 hop pins** F16 | Feasible for the digest-only conjunct if hop keys were tree constants; the template conjuncts are small | n/a | Per-hop key derivation is too slow | n/a | per hop | Named assumption evaluated by the `check-tiling2-*` gates; P-7 (free FRI schedule) remains a circuit finding, not W7 |
| **G6: Route D** F18 | Infeasible: an IxCK kernel run over a closure of up to 128 MiB inside the Lean kernel | it is already a verified checker | Feasible **once per installed ELF**: run `verify` as compiled code (not `lean --run`) | A certified Route D executable removes trust in the Lean interpreter | n/a | Run once per release or installation by a shipped binary, with the ELF digest recorded. Assumed: the Lean compiler for that one run. Also missing: no Lean theorem composes `Ep1Bridge.verify_sound` with `verifyEp1*Pinned_sound_*`; the composition is prose (D4 AP34) |
| **G7: numeric** F19 | **Done** (`decide`) | n/a | n/a | n/a | n/a | Discharge K2's `hDepthCap` and `hHfuel` the way K1 does (`StreamDriverFixedE2E.lean:1103-1104`) |
| **G8: (c) facts** F21, F22 | n/a | n/a | n/a | n/a | n/a | Not offline facts. Remove them by construction or move them to P; they are D4 P-3 to P-6 |

### Facts with no feasible route to a closed kernel theorem today

- G1 (F1-F7, F8′, F20): the IxVM-C compile and link chain, including package equality and key
  pins.
- G4: the program-to-key links for IxVM-A, aggregation and recursion.
- G6: Route D.

Each needs either a named digest-bound assumption, or the per-function and per-circuit
certificate project (v)+(ii), whose feasibility is unmeasured. G3 has a feasible route, (iii).
G2 is already proved and only needs wiring into the build.

## 4. Escapes (`native_decide`, `ofReduceBool`, `trustCompiler`, `implemented_by`, `@[extern]`)

- **`native_decide`** appears only in tests and fixtures (`IxCCTests/Scripts/CheckToolsTests.lean`,
  `Tests/Ix/Kernel/TutorialDefs.lean:1249-1255`,
  `Tests/Ix/IxVM/SyntheticRegressionsDefs.lean:280`) and in docstrings (`Ix/Address.lean:19,29`,
  `Ix/Cert/Audit.lean:63`). None is on a proof path.
  - The dependency `Blake3` uses `by native_decide` as the default argument of
    `finalizeWithLength`.
  - `Ix/Address.lean` avoids it by passing `Address.digestLen_lt_wordBound` explicitly.
  - Any new hashing call that relies on that default argument would bring the auxiliary axiom in.
- **`Lean.ofReduceBool`, `reduceBool`, `trustCompiler`.** Every hit (160+) is **data**: role
  tables and the verified kernel's refusal of compiler-trust roles (`Ix/IxVM/Refinement/Claim.lean:262-268`,
  `IxVM_A/IxVM_A/CompiledCert.lean:445`, `IxVM_A_Refinement/Endpoint/ClosureAudit.lean:66`) or
  trust-surface tests. None is an escape used by a proof.
- **`implemented_by` on trusted paths.**
  - `Address.admissionHash` uses the Rust BLAKE3 (`Ix/Address/Admission.lean:23`; owner-approved,
    M5).
  - `withExclusiveUnsafe` (`IxCK/Kernel/Exclusive.lean:107`).
  - `sharedImpl` (`Aiur/Aiur/Modules/Frontend.lean:113`).
  - The gates that discharge W7 facts use `IxCC.Ixon.Address.blake3Pure`, which is pure.
  - `BatchVerifier.fixedRecord` uses the Rust `Address.blake3` only for cache keys. That matters
    only when the cache is on (L5).
- **`@[extern]`** is confined to `Ix/Cli/*`, `Ix/Prover/*` and `Ix/Ixon.lean` (FFI). The
  natively compiled gates (`check-ixvm-fir`, `ep1-pinned-keys`, `check-ixvm-child-keys`) rest on
  the Lean compiler and runtime, plus `ix_rs` where linked (`IxCCAiur/lakefile.toml:132-135`).
  This is M9: these gates are not in the TCB table.
- **Axiom gates.**
  - Per-file `#guard_msgs in #print axioms` fences cover K1 (19 in `StreamDriverFixedE2E.lean`)
    and `ShippedLinkGateSound`.
  - `OuterCompiledPinnedSound` has 9.
  - `Ep1Bridge.verify_sound` is fenced in `IxCC/IxCCCorrect/Fence.lean:1446`.
  - `ixvm_two_run_soundness_end_to_end` is fenced in `Ix/Cert/IxVMBridge/Audit.lean:36`.
  - `Scripts/CheckNonVacuityWitnesses.lean` checks fences only for `NonVacuityWitnesses.lean`.
  - `Scripts/CheckClaimTheorems.lean` checks the existence of citations and the binder index, not
    axioms.
  - The generated `IxccAll.*` fences exist only in the temporary workdir.

## 5. Non-vacuity

No capstone in the inventory is instantiated with all of its hypotheses at the shipped
artifacts.

- **K1, K2, the ShippedLinkGateSound pair, and the CompiledDriverBridge, IxVMCert,
  ConcreteArtifactWitness, CompiledIxVMAggrE2E and FixedAggr families.**
  - `NonVacuityWitnesses.lean` proves only literal and pin parity
    (`nonempty_livePinParity_*:288`), negative controls (`:588`) and a toy key (`:324`).
  - It "covers" capstones through `let _ := @Thm` (`:306-310`, `:342-348`, `:597-603`), the
    pattern AGENTS §2 forbids.
  - The `_instantiated` theorems remove only `hRunTrans` and still take `hag`, `hFrontDrv`, and
    so on.
- **`ixvm_two_run_soundness_end_to_end` (IxVM-A).** Nothing builds `IxVMLink` for the pinned key.
- **`verifyEp1*Pinned_sound_bits_124_ep1`.** No accepted frame is exhibited, and
  `∃ fixed, outerKeyCheck …` is established only by native `ep1-pinned-keys`.
- **`Ep1Bridge.verify_sound`.** It is instantiated only by an interpreted run.
- **Catalog and aggregate extraction variants (F21, F22).** Their premises quantify over runs,
  so there is no instantiation.

For G1-G4, non-vacuity has the same obstacle as the facts themselves. Once those facts become
named assumptions, a witness can be "assumption ⇒ every premise", proved by the existing
`hyps_of_ok` (`ShippedLinkGateSound.lean:140`). D4 B.3's `native_decide` design would be
non-vacuity by fiat, so it is not available.

## 6. Cheapest experiments

- **E1.** Read the `N constants` line that `ixvm-translate-check-all` prints in the last CI log of
  ci.yml:2029, plus `wc -l` of `$WORKDIR/src/IxCCTranslate/Closure/Data*.lean`. This gives the
  size of F8′ and of the proof to commit.
- **E2.** In that workdir, state `src0 :=` the dumped program and try
  `IxccAll.manifest.agrees src0 = true := by decide`. This tells whether F8′ is kernel-feasible
  when the front is not part of the statement.
- **E3.** `ep1-pinned-keys --out DIR` writes `stark-compact.key.bin` and `.fixed.bin`. Record their
  `wc -c`. Then embed one median circuit of the ixvm-c key as Nat chunks and time `decide` on its
  structural `keyOk` parts.
- **E4.** Time `formal-keys` per program (ixvm-a, aggregation, aggregation-c) to judge route (iii)
  for G4.
- **E5.** Measure the size of the ixvm-c fixed traces (`sourceBytes`, `ShippedLinkGate.lean:93`) to
  judge the fixed-root work in the kernel or in the ELF.
- **E6.** `ixcc compile` on the closure of `ShippedLinkGate.ok`, to test route (iv) for G1.
- **E7.** Kernel-check one per-function recheck certificate and one per-circuit `KeyGraphSem` for
  median sizes, then extrapolate to 2436 functions and 317 circuits for (v)+(ii).
