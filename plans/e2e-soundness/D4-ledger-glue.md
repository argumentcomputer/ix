# D4: accept-path ledger, ledger gate, and CLI glue

Tree: `/home/sam/repos/ix.e2e-soundness` at `05f10abcd`. All file:line references are to that tree unless marked `eb96327d4`.

Hypothesis classes:
- **E**: evaluated by code that runs on this path.
- **C**: a cryptographic or machine-model assumption.
- **P**: an assumption about prover-controlled input that nothing checks.
- **O**: evaluated only offline or in CI.
- **G**: discharged only by unverified glue.

Each P, O and G entry has an ID and a one-line fix in section 1.3.

---

## 1. Current state

### 1.1 Shared verdict machinery

Every `ix verify` path runs through the following.

- **Verifier selection.** `BatchVerifier.select` (`Ix/Cli/BatchVerifier.lean:115-118`) chooses the verifier mode:
  - `.lean` is the default;
  - `.rust` is chosen under `--rust-verifier`.
- **`BatchVerifier.check`** (`:158-192`). In `.lean` mode it requires three verifiers to accept:
  - the installed Lean Ref (`ixVerifyOnce`);
  - Rust;
  - `PureStarkVerifier`.

  In `.rust` mode it runs Rust only.
- **`checkFixed`** (`:360-374`) and **`checkOuter`** (`:509-573`) return early when the mode is not `.lean` (`:513-517`).
- **`checkProduction`** (`:211-226`) serves `--ixvm-vk` and `--aggr-vk`. It runs the pure production verifier plus the Lean Ref. It does not run Rust or `checkFixed`.
- **The Lean checks are IO.Refs.** They are installed at startup by `BatchVerifierLean.install` (`Ix/Cli/BatchVerifierLean.lean`), and nothing proves the installed function is the one the theorems name. This is **G-1**.
- **Key-check cache.** Under `IX_KEY_CHECK_CACHE`, key checks can be satisfied from the cache (`BatchVerifier.lean:244-341`).
  - `KeyCheckRecord` holds check, mode, profile, key digest and input digest.
  - It holds no build identity, binary digest or MAC.
  - Pinned and full outer checks share one record (`outerRecord`).
- **`ClaimPolicy.admit`** (`Ix/Cli/ClaimPolicy.lean:804-846`) runs in this order:
  1. `TableAdmission.standing`;
  2. `refusal` (`:305-338`);
  3. `checkPinnedLiteralRoles` (`:758-795`), only when `bindingDischarged && !literalClass && binding != default && !customBinding` (`:836-841`), and the function also returns early at `:760`;
  4. `statement` (`:690-737`).
- **Theorem names.** `theoremApplies` (`:677-685`) holds only for check or checkEnv, on the `.direct` route, with a binding proof and no axioms, assumptions or literal class. Every other route prints `theorem: none`. The names themselves are hand-written strings in `theoremLine` (`:437-666`).

### 1.2 Accept-path inventory

Notation:
- **cdecc** = `CliAcceptanceEvent.cli_direct_accept_headline_event` (`IxCCAiur/.../EndToEnd/CliAcceptanceEvent.lean`).
- **SDF** = `StreamDriverFixedE2E`; **CIA** = `CompiledIxVMAggrE2E`.
- **Hcomp** is the hypothesis set of `SDF.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` (`StreamDriverFixedE2E.lean:1029-1116`):
  - O: `hFrontDrv`, `hLinkDrv`, `hStrict`, `hBind`, `hLinked`, `hb`, `hex`, `hk`, `hpin`, `hT`, `hroot`, `hCount`, `hExpand`, `hFuel`, `hPtrSlope`, `hPtrSlack`, `hRom`;
  - O, possibly P: `hRunTrans`;
  - E: `hkey`, `hbase`, `hplain`, `hbl`, `hqn`, `hqpow`;
  - C: `hΩ`, `hl`.
- **Hcli** is the hypothesis set of cdecc:
  - E: `hdec`, `hsys`;
  - O: `hkc` (`keyChecksPinnedImported`);
  - G→C: `hvk` (`decodeKey vk = some key`; the CLI checks only the digest, so this rests on collision resistance plus the pin);
  - C: `hl`;
  - conclusion side: `hnot`.

| ID | Path (flags) | Verdict chain | CLI `theorem:` | Strongest instantiable today | P / O / G | Unverified checks whose omission gives a wrong accept |
|---|---|---|---|---|---|---|
| AP01 | `ix verify` IxVM-A `.ixa`, check/checkEnv, `--binding-proof`, Lean mode | `VerifyCmd.runVerifyCore:209` → `FormalAiur.verify:3074` → `verifyWith:2683` → `verifyWrapper:2030` → `BatchVerifier.check:158` + `checkFixed:360` → `ClaimPolicy.admit:804` | `IxVM.Refinement.Endpoint.circuitComposed` (`TableValid.lean:750`, `ComposedResidual.lean:367`) | `acceptedAtRoot_of_ixVerifyOnce` (event only). `circuitComposed` is about circuit runs, so nothing joins acceptance to the claim. | G-1, G-2, G-3, O-1, P-1 | binding-proof verify; `admit`; `expected` empty without `--ixe` (`verifyWith`) |
| AP02 | AP01 without `--binding-proof` (pinned default binding auto-verified) | AP01 + `verifyPinnedDefaultBinding:2642` (`IX_DEFAULT_BINDING_PROOF`, digest-pinned) | none | as AP01 | G-1, G-2, G-3, O-1, G-4 | default-binding digest check |
| AP03 | compiled IxVM-C `.ixa`, authoritative pin, Lean mode | `verify:3074` (compiled `.ixa` branch: `checkLoadedProgramIdentity`, `checkCompiledIxvmIdentity`, `.compiledDirect true`) → `verifyWith` → `check` + `checkFixed` → `admit` | none | cdecc ∘ SDF `…single_run…pinned_of_checkLinked` with Hcli ∪ Hcomp | G-1, G-2, G-3, O-2 (Hcomp O-set), O-3 (`hRunTrans`), G-5 (`IX_IXVM_COMPILED_PIN*` at `FormalAiur.lean:1032-1058`), G-6 (key cache) | pin resolution; identity checks; cache hit |
| AP04 | compiled + `--ixvm-vk` (pure-Lean production) | `loadCompiledIxvmVkWithPin:2898` → `verifyWrapperPure:2047` → `checkProduction:211` → `admit` | none | as AP03, but `hkc`/`hk` are never evaluated at runtime (`checkFixed` is skipped) | G-1, G-3, O-2, O-3, O-4 | `FormalKeys.check` digest; `StarkKey.validateV6` |
| AP05 | IxVM-A + `--ixvm-vk` | `loadPinnedVk:2086` → `verifyWrapperPure` → `checkProduction` | none | as AP01 | G-1, G-3, O-4 | as AP04 |
| AP06 | any direct + `--rust-verifier` | `select:115` (`.rust`) → `check` (Rust only); `checkFixed` skipped | none | none: no theorem is about the Rust verifier | G-7 | the entire Lean verifier is skipped |
| AP07 | direct + `--dev-keys` / `--allow-uncertified` | `.compiledDirect false`; `devKeysForIxvm:1013` | none | none: the keys are unpinned | G-8 | none; it is not a release path |
| AP08 | direct + `--qrom64` | `check` → `checkBatchQrom64` (`BatchVerifier.lean:144-150, 182-184`) | prints the `ixVmC2p23_…stdQro64_uncond` text as a notice, but `theorem: none` | `ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond` (fixed-trace and oracle assumptions) | G-1, O-2, P-2 (fixed columns unconstrained, finding M7) | log-degree caps |
| AP09 | AP01/AP03 + `--ixe`/`--ixes` | `verifyWith`: `shardsCover` + `prepareShards` → `expected` non-empty; `assumptionsDischarged := !expected.isEmpty && shard.isNone` | none | as AP03, plus nothing about coverage | G-9 (coverage glue) | `shardsCover`; `prepareShards`; name→address resolution |
| AP10 | `--dynamic-claim` | `verifyDynamicInputs:87-154` → `admitDynamicBytes` (`ClaimPolicy:850-1265`) → `validateExternalVkBytes` (Lean + Rust) | none | none | G-10 | external VK validation; dynamic refusal |
| AP11 | `--elab-proof` paired | `verifyPairedElabProof:180-207` (+ `admit` at 206) → `reportPairedElab:301` | none | none: no ElabClaim end-to-end theorem | G-11 | the `outputAddr` link (`:194-201`) |
| AP12 | standalone ElabClaim | `verifyStandaloneElabInputs:158-176` | none | none | G-11 | as AP11 |
| AP13 | `--aggregate` dynamic `.ixa`, no `--ixe` | `FormalAggregate.verify:1462` → note at 1477-1479 → prelim `admit:1515` → `verifyAggrRaw:622` → `check` + `checkFixed` | none | CIA sharded capstone (`:10694`/`:10763`) with `ChildKnowledgeAfter` (C), `WellFounded Dep` (P), and P-3/P-4/P-5 hidden in the event | P-3, P-4, P-5, P-6, G-1, G-12 (root ↔ constant set) | none: the root names no set |
| AP14 | `--aggregate --ixe` | `expectedClaimForVerify:1433` (canonical tree over `claimableConsts`) + audit note | none | as AP13 | P-3…P-6, G-12, G-13 (name-based native classification, `ClaimContext.lean:46-118`) | `claimableConsts`; `classifyNativeEvalAxioms` |
| AP15 | `--aggregate --ixe --ixes` | `expectedFromManifest` with `defaultStructuralAbove = 0` (`Aggr/Parameters.lean:27`) + `auditAggregateConstantsWith` | none | as AP13 | P-3…P-6, G-12, G-13, G-14 (manifest ↔ structural root via `joinStructural`, `Aggr/Host.lean:130-131`) | manifest parse; structural recompute |
| AP16 | `--aggregate --aggr-vk` | `verifyAggrRaw` → `checkProduction` | none | as AP13 | as AP13 + O-4 | as AP04 |
| AP17 | `--aggregate` fixed mode | `fixedIxvmVkEnabled:1471-1491` (`IX_AGGR_FIXED_IXVM_VK`) → `verifyAggrRaw` | none | SDF fixed-aggregation capstones (`:276-608`) | G-15 (env var), P-3…P-6 | env-var key substitution |
| AP18 | `--aggregate --ixc` (catalog) | `CatalogAggregate.verifyCatalog:283` → `catalogRoot:110` | none | `aggregated_root_catalog_sound` (CI-required name) | G-16 (member/catalog parse), P-3…P-6 | catalog membership |
| AP19 | IXSTARK6 1-hop compact | `FormalAggregate.verifyShrunkRawProofWith:1267` → expected inner VK = `blake3(aggr.key)` and claim = `blake3(stmtBytes)` (1296-1297) → Rust verify → `OuterInputs.parse` → `validateOuterInputs:1233` → `checkPayload` → `checkOuter:509` | none | SDF outer capstones (`:276-608`) + `outerVerify_sound` (124-bit notice; finding L10) | G-1, G-17 (expected inner-VK/claim derivation), O-5 (`outerKeyCheck`), G-6 | `validateOuterInputs`; `checkPayload` |
| AP20 | 4-hop tiling2 compact | AP19 + bundled pins from `IX_TILING2_OUTER_DIR` (digest-checked) + `outerClaimOkTiling2CheckedAdapter` | none | SDF tiling2 capstones (`:1802-2190`) | as AP19 + P-7 (free FRI schedule for hops 1-3, in-circuit; finding M1) | tiling2 pin JSON parse (`StarkShrinker.lean:384-460`) |
| AP21 | 2-hop wide | requires `--dev-keys`; `pinnedWideEntry:295` | none | none | G-8 | it is not a release path |
| AP22 | zk variants of AP19/AP20 | `aiurEnvelopeIsZk:83`; `outerZkNotice` | none | the zk capstone, if one exists (none is named in `theoremLine`) | as AP19 + O-6 (no zk capstone named) | — |
| AP23 | AP19-22 + `--rust-verifier` | `checkOuter` returns at 513-517 | none | none | G-7 | every Lean outer claim and key check |
| AP24 | `l3-verifier` / `AiurCompression` legacy | `runVerifyCore` legacy branch | none | none | G-18 | everything |
| AP25 | `ix catalog verify` | `CatalogCmd.runVerify:142` → `rsCatalogVerifyFFI` (Rust) | none | none | G-19 | everything; the verdict is Rust's |
| AP26 | `ix margin verify --root` | `MarginCmd.runMarginVerify:325`: Merkle check against an unverified root, exit 0 | none | `MarginProof.verify` lemma, if any | G-20 | root authenticity; the `--const` name is unauthenticated |
| AP27 | `ix margin verify --proof` | `verifyCheckEnvBackingProof:111` → AP13 / AP19 / AP03 with no `--ixe` | none | as AP13 / AP19 / AP03 | as those + G-12 | coverage |
| AP28 | `ixck` whole | `CheckLeanCmd.checkWholeWithCoverage:617` → `HostAdmission.certify` → `Checked` | none (prints a receipt) | `HostAdmission.Checked.no_empty_type`; `Ix.Kernel.model_exists` (E: `accepted`) | none on the certified branch; G-21 on the conditional (user-axiom) branch | — |
| AP29 | `ixck --consts` / `--max` | `runExit:741-749` → 0 when `!wholeRequested` and the targets are accept/typed/inert (`:668`) | none | none: per-record verdicts are uncertified | G-22 | the exit code itself (finding L2) |
| AP30 | `ixcc verify-exe`, mode 0x01/0x02 | `Cli.verifyPlan:2133` → `verifyExeBytesCertified` (`:2232`) → `replayRouteCert` (`Exe/Cert.lean:501-585`): `checkSeedClosure`, `checkCanonicalRelevance`, replay, `DefAsserts`, claim fields | none | `IxCCCorrect.shipped_of_verifyExeBytesCertified` (`CliCompile.lean:137`); E: `h`, `hkind`. The `.bytes` exe kind is uncovered. | O-7 (`hkind = .plain`; bytes kind) | — |
| AP31 | verify-exe mode 0x03, scalar shape | `verifyPlan:2137-2148` → `verifyCellsExeBytesGrounded` (`CellsGrounded.lean:391-491`) | none | `cellsGrounded_shipped_sound` (`CellsGroundedSound.lean:1054`); E: `h`, `hscalar`, `hroleSome` | P-8 (the claim's `policy`, default-table restriction, N5 modes and `DefAsserts` are unchecked; section C6) | — |
| AP32 | verify-exe mode 0x03, `certOkT` shape | as AP31; label "grounded, trap-allowing" (`Cli.lean:2180-2185`) | none | `cellsGrounded_shipped_sound_shapeT` (`:1086`); P: `hnoTrap` | P-9 (`hnoTrap`; removed by `eb96327d4`), P-8 | — |
| AP33 | verify-exe `--nat-cells` on a non-0x03 file, implicit level | `verifyPlan:2195-2227`: replay only, exit 0 | none | none | G-23 (finding L8) | the exit code |
| AP34 | EP1 ELF, compact / balanced | `Scripts/VerifyEp1Elf.lean:260-412` (Route D `tools/VerifyRouteD.lean` applies `Ep1Bridge.verify_sound`) → `Scripts/Ep1/Accept.lean:59` (exit 0 ∧ stdout = `#1\n`) | printed in prose (`:411-418`) | `Ep1Bridge.verify_sound` ∘ `verifyEp1CompactPinned_sound_bits_124_ep1`: E (inside the ELF) `verifyEp1CompactPinned bs = true`; O-5 `outerKeyCheck`; C (oracle) | O-5, G-24 (inner aggregation VK + claim digest bound only by `MakeEp1Frame*`; finding H1), G-25 (the `Accept.lean` wrapper) | `MakeEp1Frame` inner-VK and expected-claim checks |
| AP35 | EP1 ELF, tiling2 compact / balanced | as AP34 with `Ep1Tiling2Theorem.lean` | prose | `verifyEp1Tiling2*Pinned_sound_bits_124_ep1` | O-5, G-24, G-25, P-7 | as AP34 |
| AP36 | `ix compile` (produces the artifact that claims are about) | `CompileCmd.lean:297-337` → `CompileM.compileAndFinalize` (`CompileCertified.lean:416`) → `finalize` → `validateFinalized` → `strip` → `serEnv` → `writeAtomic` | none | `CompileCorrect.checked` (`CompileCorrect.lean:404`), with its premises unevaluated | G-26 (written bytes are `finalize∘strip`, not `compileReport`; quotient check, `artifactCheck`, `roleEvidenceCheck` and the failure check are not run) | everything in `finalize` |

### 1.3 P, O and G entries, each with a one-line fix

| ID | What | Fix |
|---|---|---|
| G-1 | IO.Ref install of the Lean checks (`BatchVerifierLean.install`) | Replace the Refs with a constant `Installed` structure (`Ix/Cli/Installed.lean`) and prove `Installed.verifyOnce = ixVerifyOnce := rfl`. |
| G-2 | `theoremLine` strings are hand-written; `circuitComposed` is cited for acceptance | Generate the line from the ledger (B.5); cite cdecc-based path theorems only. |
| G-3 | `hvk`: the CLI checks the key digest, not `decodeKey vk = some key` | Evaluate `decodeKey` on the loaded bytes and compare to the pinned `key` constant: `decide` at build, `==` at runtime. |
| G-4 | default binding comes from `IX_DEFAULT_BINDING_PROOF` | Embed the pinned default binding proof digest in the binary (`Ix.BuildId`); refuse when the env var is set outside `ix dev`. |
| G-5 | `IX_IXVM_COMPILED_PIN`/`_PIN_DIGEST` override the compiled-in pin | Remove from release `ix verify` (C3). |
| G-6 | `IX_KEY_CHECK_CACHE` satisfies key checks from a file with no build identity | Release verify ignores the cache; pinned keys rely on the O-proof `keyChecksPinnedImported` (C3). |
| G-7 | `--rust-verifier` skips every Lean check | Move under `ix dev verify` (C5). |
| G-8 | `--dev-keys` (also bare on the frontend path, `FormalAiur.lean:3221-3371`, finding L3) | Move under `ix dev` (C3). |
| G-9 | shard coverage (`shardsCover`/`prepareShards`) is unverified | Pure `coverage` function with spec (C2). |
| G-10 | dynamic-claim admission and external VK validation | Pure `admitDynamicPure` + `validateV6` only (drop the Rust validator from the verdict) (C1). |
| G-11 | ElabClaim routes have no end-to-end theorem | Mark them `theorem: none` and non-release in the ledger, or write the theorem (out of scope). |
| G-12 | aggregate root ↔ constant set | Make `--ixe` mandatory unless `--root-only` (C2). |
| G-13 | native-eval axioms are classified by name | Classify by statement shape and list them in the claim (C2). |
| G-14 | structural root (`joinStructural`, `defaultStructuralAbove = 0`) | Host-side pure recompute + theorem; no circuit change (C2). |
| G-15 | `IX_AGGR_FIXED_IXVM_VK` | Remove; the fixed VK comes from `FormalKeys` only (C3). |
| G-16 | catalog membership parse | Pure `catalogPlan` with spec; out of scope beyond a ledger entry. |
| G-17 | `expectedInnerVk`/`expectedClaim` derivation in `verifyShrunkRawProofWith:1296-1297` | Move into `Ix/Cert/OuterExpected.lean` as a pure function; feed it to the `checkOuter` theorem's statement. |
| G-18 | legacy l3 / AiurCompression | Delete from release verify. |
| G-19 | `ix catalog verify` is Rust-only | Label `theorem: none`, non-release, or reimplement in Lean. |
| G-20 | `margin verify` against an unverified root exits 0 | Exit with a distinct code (6, "unauthenticated root") unless `--proof` is given. |
| G-21 | `ixck` conditional entry with user axioms | Already exit 5; ledger entry only. |
| G-22 | `ixck --consts/--max` exits 0 | Exit 4 (`exitPartial`) on selected runs (C4). |
| G-23 | verify-exe replay-only exits 0 at an implicit level | Refuse unless `--replay-only` is explicit (C4). |
| G-24 | EP1 ELF does not bind the inner VK or the claim | Bind both inside the verified ELF function (re-pin; section 3). |
| G-25 | `Accept.lean` turns the ELF's output into a verdict | Keep it, with its predicate stated once and used both in the Route D theorem and in the wrapper (`ep1Accepts : UInt32 → ByteArray → Bool`, with `ep1Accepts_iff`). |
| G-26 | `ix compile` writes bytes the theorem is not about | C7. |
| P-1 | IxVM-A direct: nothing joins acceptance to a circuit run | Write `ixvmA_direct_accept_headline` (as cdecc for IxVM-A) or mark the route `theorem: none`. |
| P-2 | `--qrom64` full-cap fixed columns are unconstrained (M7) | Stay disclosed; ledger class P until in-circuit. |
| P-3 | `PartitionChannelConsistent` (`PartitionGlue.lean:14948`; used at `CIA:2732, 3277`) | Evaluate in-circuit (circuit change) or host-side from `--ixe` (C2). |
| P-4 | `PartitionCanonicalPreAnnot` (contains `addrModelLookup st.modelKeys addr = none`) | As P-3. |
| P-5 | `TopoShardOrdered`, hidden as a positive conjunct of `PcdCompiledLeafShardedTopoFails` (`CIA:3834`) | Lift it into an explicit binder; evaluate it host-side from `--ixes`. |
| P-6 | `WellFounded Dep` | Derive it from the topological order checked in P-5. |
| P-7 | hops 1-3 FRI schedule is free in-circuit (M1) | Circuit change (D-other); ledger P until then. |
| P-8 | mode 0x03 does not check claim `policy`, `tableRestrictsDefault`, N5 modes or `DefAsserts` | C6. |
| P-9 | `hnoTrap` on the `certOkT` shape | Merge `eb96327d4` (C6). |
| O-1 | `circuitComposed` premises (circuit facts) | Ledger O with CI job id. |
| O-2 | Hcomp O-set (`checkLinked`, `fixedTraceOk`, pins, constants) | Keep as O; non-vacuity term evaluates them with `decide`/`native_decide` in one CI module (B.3). |
| O-3 | `hRunTrans` (`Src.run` agrees with `IxCCAiur.IxVM.verify` for all params) | Find a discharge (`CD3RootAgreement`?) or reclassify as P; open question Q1. |
| O-4 | the `--ixvm-vk`/`--aggr-vk` paths never run `checkFixed` | Accept O via `keyChecksPinnedImported` for pinned digests; refuse non-pinned digests. |
| O-5 | `outerKeyCheck false "compact" vkBytes fixed = true` (evaluated by `lake exe ep1-pinned-keys`) | Make it a CI-checked `native_decide` theorem in `Ix/Ledger/NonVacuity/Ep1.lean`. |
| O-6 | no zk outer capstone in the ledger | Name one or mark zk `theorem: none`. |
| O-7 | `.bytes` exe kind is outside `shipped_of_verifyExeBytesCertified` | Refuse bytes-kind under `--grounded`, or extend the theorem. |

---

## 2. Target statements

### 2.1 Path theorem shape

One theorem per release path, in `Ix/Ledger/Paths/<ID>.lean`:

```lean
-- AP03: compiled direct, pinned, Lean mode
theorem ap03_accept_sound
    (argv : Cli.Args) (store : Store) (claim : Ix.Claim) (proof : ByteArray)
    (hacc : Ix.Cli.Verdict.directCompiled Installed.default argv store = .accept claim proof)
    -- (C) only:
    (hΩ : OmegaUniverses) (hl : OracleAgreesKeyedBlake3 l) :
    prob (fun r l => DirectCompiledAccepts r l claim proof ∧ ¬ UserClaim claim) ≤ ε124
```

`Verdict.directCompiled` is a new pure `Except Refusal (Claim × ByteArray)` function. The IO shell only reads files and prints. Each (E) hypothesis of Hcli and Hcomp becomes a field of the verdict's success witness. Each (O) hypothesis becomes a closed theorem in `Ix/Ledger/Offline.lean`, applied inside the proof, not taken as a binder.

### 2.2 Pure verdict layer

`Ix/Cli/Verdict.lean` is new, about 600 lines of definitions:

```lean
structure Installed where
  verifyOnce : ByteArray → ByteArray → ByteArray → Bool
  outerAcceptsStrict : … ; outerKeyChecksPinnedVk : … ; …
def Installed.default : Installed := { verifyOnce := ixVerifyOnce, … }
theorem Installed.default_verifyOnce : Installed.default.verifyOnce = ixVerifyOnce := rfl

inductive Refusal | policy (r : ClaimPolicy.Refusal) | verify (s : String) | coverage (c : CoverageError) …
def Verdict.directCompiled (I : Installed) (a : Args) (s : Store) : Except Refusal (Claim × ByteArray)
def Verdict.aggregate      (I : Installed) (a : Args) (s : Store) (m : Manifest) : Except Refusal (Claim × CoverageReport)
def Verdict.shrunk         (I : Installed) (a : Args) (s : Store) : Except Refusal Claim
```

The IO functions (`FormalAiur.verify` and the rest) become: read → `Verdict.*` → print. Rust stays a second, non-authoritative check whose rejection still refuses, so it can only remove accepts.

### 2.3 ClaimPolicy (C1)

```lean
structure AdmitCtx where
  spec : Address; binding : Address; bindingProofVerified : Bool
  literalClass : Bool; axioms : Option AssumptionTree; assumptions : Option AssumptionTree
  route : Route; customBindingAllowed : Bool
def Admitted (pol : Policy) (c : Claim) (x : AdmitCtx) : Prop :=
  x.spec = SpecDigest.pinned ∧ kindAllowed pol.route c ∧
  (x.binding = defaultBinding ∨
    (x.bindingProofVerified ∧ ∃ t, admitBinding Address.admissionHash x.binding = .ok t ∧
       PinnedRolesAdmitted t .committed ∧ PinnedRolesAdmitted t .trustAnchors ∧
       (x.binding ≠ defaultBinding → x.customBindingAllowed))) ∧
  AxiomsListed c x ∧ AssumptionsListed c x
def admitPure (pol : Policy) (c : Claim) (x : AdmitCtx) : Except Refusal Statement
theorem admitPure_sound : admitPure pol c x = .ok st → Admitted pol c x ∧ st = statementOf pol c x
theorem admitPure_complete : Admitted pol c x → ∃ st, admitPure pol c x = .ok st
```

The `:760` early return is removed. `--allow-custom-binding` relaxes only "binding = default". The pinned committed roles and trust-anchor roles are always checked. The literal class gets its own `PinnedRolesAdmitted t .literal` conjunct.

### 2.4 Coverage (C2)

```lean
structure CoverageReport where covered : Array Address; excluded : Array (Address × ExclReason); root : Address
def coverage (env : Ixon.Env) (m : Option Manifest) (structuralAbove : Nat) : Except CoverageError CoverageReport
theorem coverage_root (h : coverage env m k = .ok r) :
  r.root = checkEnvRoot (canonicalOrStructural m k r.covered) ∧
  (∀ a ∈ claimableSet env, a ∈ r.covered ∨ ∃ why, (a, why) ∈ r.excluded) ∧
  (∀ a why, (a, why) ∈ r.excluded → ExclReason.Valid env a why)
```

`ExclReason` has exactly these cases: `boundRole`, `nativeEval (stmt-shape witness)`, `unsafe`, `partial`. `Valid` is decidable.

The native-eval classifier uses statement shape instead of names:

```lean
def isNativeEvalAxiom (env : Ixon.Env) (a : Address) : Bool  -- type ≡ @Eq Bool (const d) true, d a def in env
theorem isNativeEvalAxiom_spec : isNativeEvalAxiom env a = true → ∃ d, axiomType env a = some (eqBoolTrue (.const d)) ∧ isDef env d
```

Native-eval axioms are listed in the claim's assumption tree under a `nativeEval` tag, not dropped. Dropping them is what makes name forgery (G-13) dangerous.

### 2.5 Exit codes (C4)

```lean
def runExit' (report) (whole) … : UInt32  -- selected ⇒ exitPartial unless all records hold HostAdmission.Checked receipts
theorem runExit'_zero : runExit' r w h d = 0 → w = true ∧ r.artifactAdmission.isSome ∧ r.conditionalOn = []
def verifyExitCode (o : Options) (outcome) : UInt32
theorem verifyExitCode_zero : verifyExitCode o out = 0 → out.level ≠ .replayOnly ∨ o.replayOnlyExplicit
```

### 2.6 Mode 0x03 claim side (C6)

```lean
def checkCellsClaimSide (inp : Recheck.Input) (claim : CompileClaim) (cert : CellsGroundedCert)
    (art : CellsArtifact) (limits) : Except Err (ClosureAccepted inp claim.target cert.base.table limits)
-- = checkSeedClosure + checkCanonicalRelevance + policy == route policy + cells DefAsserts (or refuse if any asserts)
theorem cellsGrounded_shipped_sound' … (h : verifyCellsExeBytesGrounded' exe … = .ok vg) (hroleSome …) :
  <existing conclusion> ∧ ClosureAccepted … ∧ WrittenHonoured vg.art …
```

### 2.7 Compile (C7)

```lean
def finalizedExtends (ixe art : Ixon.Env) (t : RoleTable) : Bool
  -- every const of ixe at the same address with the same bytes; named map agrees on sub; art.roleBinding table = t
theorem compileCorrect_transfer (hc : CompileCorrect) (hfe : finalizedExtends ixe art t = true) … :
  Published art sub ∧ IxonCommutesCovering art sub t envQ
def compileWritten (env roots) : IO (Except String (ByteArray × CompileReceipt))
  -- compileChecked + checkSourceCollapsedBundledAt + failures + roleEvidenceCheck + finalize + finalizedExtends + serEnv
theorem compileWritten_sound : compileWritten … = ok (bytes, rc) → Ixon.deEnv bytes = .ok art ∧ <conclusion of CompileCorrect.checked for art>
```

---

## 3. Executed-code changes, with re-pin flags

| Change | File(s) | Circuit / VK / EP1 ELF re-pin? |
|---|---|---|
| `Installed` structure replaces the Refs (G-1) | `Ix/Cli/BatchVerifier*.lean`, new `Ix/Cli/Installed.lean` | No. |
| `Verdict.*` pure layer; the IO shell only prints | `Ix/Cli/Verdict.lean`, `FormalAiur`, `FormalAggregate`, `VerifyCmd` | No. |
| `admitPure` with the early return removed (C1) | `ClaimPolicy.lean:758-846` | No. Behavior: custom-binding claims with uncommitted pinned roles are now refused. |
| `coverage`; `--ixe` mandatory for CheckEnv unless `--root-only` (C2) | `FormalAggregate.lean:1433-1557`, `FormalAiur.verifyWith` | No. Behavior: bare `--aggregate` CheckEnv verify now refuses. |
| Native-eval classification by statement | `Ix/ClaimContext.lean:46-118`, `crates/ixon/src/proof.rs` mirror, `IxVM/ClaimHarness.lean:481-667` | Possibly. The classifier feeds the prover's claim and witness scope. If the assumption tree's contents are checked in-circuit against the env, the IxVM program is unchanged but claims for envs with native axioms change digest. If the circuit also re-derives the native set (not found in `Ix/IxVM*`), the IxVM VK changes. Open question Q2. |
| Structural root: **no** change to `joinStructural`/`defaultStructuralAbove` | — | Changing either would change the aggregation program, which means re-pinning the aggregation VK, the fixed VKs, the tiling2 outer pins and the EP1 inner key. Avoided by doing host-side recompute only. |
| Env vars removed from release verify (C3) | `FormalAiur.lean:1013, 1032-1058, 1471-1491, 3176-3206`; `BatchVerifier.lean:244-341` | No. |
| `ix dev verify` subcommand for `--rust-verifier` / `--dev-keys` / `--allow-uncertified` / 2-hop wide (C3, C5) | `VerifyCmd.lean`, new `Ix/Cli/DevVerifyCmd.lean` | No. |
| Exit codes (C4) | `CheckLeanCmd.lean:741-749`; `IxCC/IxCC/Cli.lean:2195-2227` | No. |
| Mode 0x03 claim side (C6) | `IxCC/IxCC/Exe/Cert/CellsGrounded.lean:391-491` | No circuit change. EP1 ELFs are compiled `--rc on --opt --embed-cert`, which is mode 0x01/0x02, so ELF bytes are unchanged. Existing 0x03 fixtures may be refused if their env has asserts or a non-default table. |
| `compileWritten` (C7) | `Ix/Cli/CompileCmd.lean:297-337`, `Ix/CompileCertified.lean:416-505` | No circuit change. `.ixe` bytes are unchanged when the checks pass (same `finalize` output). Compile time rises by the quotient-check cost (Q4). |
| **EP1 ELF binds the inner aggregation VK digest and the claim digest (G-24, H1)** | `Ix/Cert/MultiStark/OuterCompiled*.lean` (`verifyEp1*Pinned` gains two pinned 32-byte constants checked against frame fields), `Scripts/Ep1/Ep1*Theorem.lean`, `Scripts/VerifyEp1Elf.lean:45-110` pins, `Scripts/Ep1/elf-digests.txt` | **YES.** The ELF bytes change for all four profiles, and with them the Route D pins (`target`, `envRoot`, `thmDigest`, `spec`) and `elf-digests.txt`. The claim digest is per statement, so the ELF cannot pin it as a constant. The frame instead carries `claimDigest`, and the ELF prints `#1 <claimDigest>\n`. The theorem's conclusion names `claimDigest = blake3 stmtBytes ∧ innerVk = pinnedInner`, and `Accept.lean` compares the printed digest with the user's `--expected-claim-digest`. No STARK circuit or VK changes. |

---

## 4. Proof plan

### 4.1 Part B: ledger gate

#### B.1 Ledger file

`Ix/Ledger/Paths.lean` holds Lean data, so names are elaborated and checked: a rename breaks the build.

```lean
structure Hyp where
  id : String            -- "AP03.hRunTrans"
  binder : Name          -- binder name in the capstone, or `event.<k>` for hidden conjuncts
  cls : HypClass         -- .E fn lemma | .C assumptionId | .O ciTheorem | .P | .G
  fingerprint : String   -- 16-hex of the normalized type (B.2)
  fix : String           -- required unless cls ∈ {E, C, O}
structure PathEntry where
  id : String; cmd : String; flags : List String
  release : Bool
  verdictFn : Name       -- e.g. `Ix.Cli.Verdict.directCompiled`
  theorem? : Option Name -- the path theorem; none ⇒ CLI prints `theorem: none`
  capstones : List Name  -- composed capstones (locked)
  hyps : List Hyp
  carveouts : List String  -- disjuncts weakening the conclusion (e.g. ClaimBytesSelfContained)
  scope : String         -- ClaimPolicy scope text
def ledger : List PathEntry := [ … AP01 … AP36 … ]
```

There is one entry per AP row in section 1.2, about 36 entries and about 900 lines. A JSON mirror, `docs/accept-ledger.json`, is generated for reviewers and the Rust side.

#### B.2 Checker: `Scripts/CheckLedger.lean`

The checker extends `Scripts/CheckClaimTheorems.lean`, reusing its environment loading and `theoremReference?`.

For each `capstone ∈ entry.capstones ∪ {theorem?}`:
1. `forallTelescope` over the type. Each binder whose type is a `Prop`, or an instance of a Prop-valued class, is a hypothesis. Other binders are parameters.
2. **Conclusion unfolding rule (hidden hypotheses).** Unfold the conclusion's head with `whnfR`, through `@[reducible]`/`def` constants, when all of the following hold:
   - (a) the constant is a `def` whose type ends in `Prop` (or `ℝ≥0∞` for probability), and
   - (b) its module is under `Ix.`, `IxCC`, `IxCCAiur` or `CertiFRI`, and
   - (c) it does not carry `@[ledger_opaque]`.

   Repeat until the head is a logical connective, `prob`, or an opaque constant.
3. **Decompose:**
   - `A → B` in the conclusion makes `A` a hypothesis, then recurse on `B`;
   - `∀ x, B` introduces a parameter;
   - `A ∧ B` splits the conclusion;
   - `A ∨ B` records `B` as a carve-out, ordered by the source.
4. **Event rule.** For `prob (fun r l => E r l) ≤ ε`, unfold `E` by rule 2 and flatten the `∧`-spine:
   - each conjunct `¬ C` is a conclusion;
   - each positive conjunct `H` is a hidden hypothesis, `event.<k>`;
   - an `∀ …, X → Y` conjunct is a hidden hypothesis.

   This catches `TopoShardOrdered` in `PcdCompiledLeafShardedTopoFails` (`CIA:3834`).
5. **Structure rule.** A hypothesis whose type is a structure with Prop fields (for example `ClosureAccepted`, `CellsGroundedWitness`) is expanded field by field, so that new fields show up.
6. **Fingerprint.** Normalize with `instantiateMVars`, erase `mdata` and binder names, and replace free variables by de Bruijn levels. Then print with `pp.all`, `pp.fullNames` and `pp.universes`, and take a BLAKE3 prefix. A toolchain bump changes fingerprints; `--bless` rewrites them, and the diff is reviewed.
7. **Locks.** For every `@[ledger_opaque]` constant and every capstone, the checker compares a lock fingerprint of the full statement (type, plus the body for opaque defs) against `Ix/Ledger/Locks.lean`. This replaces the role of `scripts/check-locks.sh`, which today scans only `Audit128/*.lean` (L20). The consumed CertiFRI theorems are listed in `Ix/Ledger/External.lean`:
   - every `CertiFRI.*` constant reachable from the capstones' proofs (`CollectAxioms`-style closure, stopping at the CertiFRI namespace);
   - each one's statement lock.
8. **Failure conditions:**
   - extracted hypotheses ≠ ledger (set difference, by fingerprint);
   - any `release` entry with a `P` or `G` hypothesis;
   - an `E` entry whose lemma `fn_ok_imp_h` does not exist or whose type does not match `verdictFn = .ok _ → H`;
   - an `O` entry whose CI theorem is missing or has the wrong type;
   - a lock drift;
   - a ledger path whose `verdictFn` is unreachable from `Ix.Cli.*Cmd` (a call-graph walk over `Expr.getUsedConstants` from the command `run` functions; it detects verdict code that is not wired in).

#### B.3 Non-vacuity

`Ix/Ledger/NonVacuity/<ID>.lean` holds one module per release path:

```lean
theorem ap03_nonvacuous (hΩ : OmegaUniverses) (hl : …) :
  ∃ claim proof, Verdict.directCompiled Installed.default fixtureArgs fixtureStore = .accept claim proof ∧
    prob (…) ≤ ε124 :=
  ⟨_, _, by native_decide, ap03_accept_sound _ _ _ _ (by native_decide) hΩ hl⟩
```

- The fixtures are the shipped artifacts: the pinned VKs and one honest proof per path, stored under `tests/ledger-fixtures/<ID>/` and digest-pinned.
- (E) is discharged by evaluating the same `Verdict.*` function the binary calls.
- A fence (`#guard_axioms ap03_nonvacuous ⊆ {propext, Quot.sound, Classical.choice, Lean.ofReduceBool}`) shows that only (C) remain as binders.
- `native_decide` is acceptable here because the theorem asserts non-vacuity, not soundness.
- (O) theorems are proved once in `Ix/Ledger/Offline.lean` (O-2, O-5), by `decide` where cheap and `native_decide` otherwise.
- Extend the existing `Scripts/CheckNonVacuityWitnesses.lean`; I have not read that file.

#### B.4 Generation (M2, M5–M9, L6, L10, L11, L19)

`lake exe ledger-gen [--check]` regenerates the marked regions of:
- `docs/claims.md`: one row per path, with theorem, (C) list and carve-outs;
- the TCB table in `docs/security.md`: the union of G and E-by-FFI entries, Rust BLAKE3 included;
- `docs/claim-binders.md`, replacing the current generator.

The binary prints `theorem:` and scope from `Ledger.lookup pathId` at runtime (`ClaimPolicy.theoremLine` and `statement` read the ledger). `BatchVerifier.outerLeanNotice`, which states 124-bit (finding L10), reads the bit level from the entry. CI runs `ledger-gen --check`.

#### B.5 Size and CI cost

| Item | Lines |
|---|---|
| Checker (extraction 350, event/structure rules 200, locks/external 150, reachability 120, CLI/bless 100) | ~920 |
| Ledger data + locks | ~1,300 |
| Generator | ~300 |
| Path theorems (about 12 release paths × 40-120) | ~900 |
| Non-vacuity modules | ~400 |

CI cost:
- The checker imports the capstone modules, which are already built by CI. Loading `.olean`s takes about 2-4 minutes; extraction takes seconds.
- Non-vacuity runs one compiled verifier per release fixture via `native_decide`, about the cost of one `ix verify` each. Run it as a separate job.

### 4.2 Part C, with reused lemmas

| Item | Reused lemmas | Hard part | Lines |
|---|---|---|---|
| G-1 Installed | `ixVerifyOnce_eq` | none | 80 |
| C1 `admitPure` | `TableAdmission.standing` spec, `admitBinding` spec | Stating `PinnedRolesAdmitted` so that it matches `admitPinnedRoles`. `refusal` is already pure (`:305-338`), so this is mostly moving code. | 350 |
| C2 coverage | `aggrDerivation_sound`, `AssumptionTree.canonical` specs, `shardsCover` | `coverage_root` for the structural mode: induction over the manifest tree against `joinStructural` | 600 |
| C2 native classification | — | Rust mirror parity (differential test) | 120 |
| C3 env vars | — | — | 150 (deletion-heavy) |
| C4 exits | — | — | 60 |
| C5 `ix dev` | — | — | 120 |
| C6 0x03 | `checkSeedClosure` result type `ClosureAccepted` (`Closure.lean:430-456`), `verifyCellsExeBytesGrounded_parts` (`CellsGrounded.lean:495+`), `Recheck.DefAsserts.check_writtenHonoured_spec` (`DefAssertsNoRc.lean:57`) | A cells-route `DefAsserts` checker. `checkRcWithReading` takes `RcArtifact`; the cells artifact has `admittedOwn`/`lowered`, which differ. Fallback: refuse when the closure has any `Definition.asserts`. | 250 (fallback 80) |
| C7 compile | `CompileCorrect.checked` (`CompileCorrect.lean:404`), `compileChecked_ok`, `artifactCheck_sound` | `compileCorrect_transfer` over `finalize`, which runs in IO and compiles certificates. Prove the pure `finalizedExtends` post-check and transfer; `--anon`'s `strip` needs an address-only variant of `Published` | 700 |
| G-24 EP1 binding | `Ep1Bridge.verify_sound`, the `verifyEp1*Pinned_sound_bits_124_ep1` proofs | Extending the four ELF verifier functions and theorems while keeping them inside Route D's `--stdin` model | 300 + re-pin |
| Path theorems | cdecc, SDF/CIA capstones | Composing cdecc's event with the SDF conclusion (the oracle, `prob` measure and claim-byte packing must match). P-1 (IxVM-A) has no theorem to compose. | 900 |

**Total: about 7,800 lines.** That is about 6-8 engineer-weeks: 2 for the ledger and checker, 3 for C1/C2/C7, 1 for C6 and the EP1 re-pin, and 1-2 for path theorems and non-vacuity.

### 4.3 C6 analysis: what mode 0x03 lacks compared with 0x01/0x02

`replayRouteCert` (`Exe/Cert.lean:501-585`) runs `checkSeedClosure` → `checkCanonicalRelevance` → replay → `DefAsserts.check*WithReading` → `check*ClaimFields` (and a `zeroRc` policy check). `verifyCellsExeBytesGrounded` (`CellsGrounded.lean:391-491`) runs `ingressHints` → env-root and roleTable equality → `NatLib.prepare` → `replayCellsGrounded` → `writeChecked` + `checkTrailer` → arity and elfHash → shape → `groundCheck` → `groundNatEntries` + NatLib gates.

| 0x01/0x02 check | What it guarantees | Subsumed on 0x03? |
|---|---|---|
| `checkSeedClosure` (`Closure.lean:458`): the seeds `{target} ∪ tableTheoremAddrs` accepted by pure `Admission.checkBytes` under the committed `defaultBinding` and `preludeFor` | (i) the target and table theorems have a model under the **default** roles; (ii) `tableRestrictsDefault` (the input's table restricts the default); (iii) N5 `checkClosureModes` | (i) Partly. `Admits` in `cellsGrounded_shipped_sound` gives `HasModel` under the env's **own** binding (`ingressHints`, `natLib_prepare_acc`), and `groundCheck`/`groundNatEntries` check the theorems they use. (ii) **No.** A custom role table is accepted, printed only as an address, with no "non-default table" flag. (iii) **No.** Modes are not certified on 0x03. |
| `checkCanonicalRelevance` | The relevance annotation is the canonical one, so the cert is unique per program | No, but this is not a soundness issue: `groundCheck` takes the annotation as input and the theorem is unconditional. It affects canonicity and malleability only. |
| `DefAsserts.check*WithReading` | Written contracts (`Definition.asserts`: `@[no_rc]`, in-place and others) are honoured by the compiled code (`check_writtenHonoured_spec`) | **No.** The 0x03 theorem's conclusion has no `WrittenHonoured` conjunct. A user who wrote asserts gets "grounded" with them unchecked. |
| `check*ClaimFields` (`CompileClaim.verifyProgram`) | Every claim field matches the replayed artifact, policy included | Partly. 0x03 checks `abiArity`, `elfHash`, `env` and `roleTable`. **`claim.policy` is not compared** with the counted-cells route, yet `cellsGroundedClaim` copies it into the public `Claim` (`CellsGroundedSound.lean:313-328`). |

Design: add `checkCellsClaimSide` (section 2.6) right after `replayCellsGrounded`. It calls:
- `CompileClaim.checkSeedClosure lib.input claim.target cert.base.table limits`, since `CellsCert.base : Recheck.Cert` carries `table`;
- `Recheck.checkCanonicalRelevance`;
- `claim.policy == .plainRc` (or whichever route policy the counted-cells builder writes);
- the cells `DefAsserts` check, or the refusal fallback.

Add the results as witness fields, and add the `ClosureAccepted` and `WrittenHonoured` conjuncts to `cellsGrounded_shipped_sound`.

**Merging `eb96327d4` with `05f10abcd`:**
- `eb96327d4` is not an ancestor of HEAD. Its parent is `ed26ff03c`, and there are 12 commits between it and `05f10abcd`.
- It touches `CellsGrounded.lean`, `PipelineT`, `CellsEndToEnd`, `CellsGroundedSound`, `CellsShipped`, `Fence`, `NatEntryRoot`, `LetTyped`, `NoTrapL`, `release-0.5-claim.md`, `trusted-externs.json` and `ci-coverage.json`.
- `05f10abcd` touches `IxCC/IxCC/Cli.lean`, `release-0.5-claim.md`, `trusted-externs.json` and `ep1-bridge.md` on the IxCC side.
- **Textual conflicts:** only `release-0.5-claim.md` and `trusted-externs.json` (regenerate the latter).
- **Semantic conflict, which git will not flag:**
  - `05f10abcd`'s new label at `Cli.lean:2180-2185` ("grounded, trap-allowing … no trap-freedom proof") becomes false after the merge, because the `certOkT` branch now runs `trapFreeKernel` + `groundShapeCheckSrcATB` + `groundNatEntriesT` (`checkCellsRootAndTrapFree`, `eb96327d4:CellsGrounded.lean:386-412`).
  - The merge must delete that branch, along with the `isScalarShape?` plumbing in `compileCellsCertifiedCore` (`Cli.lean:2000-2097`) and in compile-side `compilePlan` (`:2572-2597`), or reword it to name which shape certificate was used.
  - The ledger entry changes: AP32 merges into AP31, `hscalar` and `hnoTrap` disappear, and P-9 closes.
  - `checkCellsClaimSide` should go in after this merge, since both edit the same `verifyCellsExeBytesGrounded` body and `_parts` proof.

---

## 5. Order of work

Each step leaves the tree building.

1. **Ledger skeleton + checker in report-only mode.**
   - `Ix/Ledger/Paths.lean` lists AP01-AP36 with today's classes (P and G allowed), plus `Scripts/CheckLedger.lean`.
   - CI runs it, failing only on drift. This freezes today's state.
2. **Locks.** Add `Ix/Ledger/Locks.lean` and `External.lean` (CertiFRI). Retire the `check-locks.sh` scope gap.
3. **`Installed` (G-1)**, with rfl theorems.
4. **Exit codes (C4)**, `--rust-verifier`/`--dev-keys`/2-hop wide moved to `ix dev` (C3, C5), and env-var removal (C3). These are independent small PRs.
5. **`admitPure` (C1).** Switch `admit`, `admitDynamicBytes` and the `MarginCmd` callers.
6. **Merge `eb96327d4`**, fix the Cli label, then **`checkCellsClaimSide` (C6)**.
7. **`coverage` + mandatory `--ixe` + native classification (C2).** Switch `FormalAiur.verifyWith`, `FormalAggregate.expectedClaimForVerify`, `MarginCmd.verifyCheckEnvBackingProof` and `CatalogAggregate`.
8. **`Verdict.*` pure layer + path theorems** for AP03, AP19, AP20, AP28, AP30 and AP31, with B.3 non-vacuity for each.
9. **`compileWritten` (C7).**
10. **EP1 binding (G-24)**, with the re-pin of the four ELFs and the Route D pins.
11. **Flip the checker to enforcing:** `release` paths may not contain P or G. Generate docs and CLI strings (B.4).

---

## 6. Adversarial negative-control fixtures

These go under `tests/ledger-negative/`. Each is run by `Tests/LedgerNegative.lean` (a `lake test` target) against the pure `Verdict.*`/`admitPure`/`coverage` functions, and one end-to-end per CLI in `scripts/cli-negative.sh`. Every fixture asserts a **refusal**.

| Fixture | Targets |
|---|---|
| A custom binding with an uncommitted pinned role, under `--allow-custom-binding` | C1 (the `:760` early return) |
| A literal-class claim whose literal roles differ from the committed ones | C1 |
| An env with user axiom `foo._native.native_decide.ax : True → False`-shaped (named as native, not of `Eq Bool _ true` form) | G-13 |
| A CheckEnv proof verified without `--ixe` | G-12 (refuse unless `--root-only`) |
| Two `--ixes` manifests with equal sets and different shard shapes; check the printed covered set and root agree with `coverage` | G-14 |
| A manifest omitting one claimable constant | `coverage_root` |
| `IX_IXVM_COMPILED_PIN=<other>` / `IX_AGGR_FIXED_IXVM_VK=<other>` set in release verify | C3 |
| A forged `IX_KEY_CHECK_CACHE` record for a wrong key | G-6 |
| `--rust-verifier` on `ix verify` | C5 (usage error) |
| `ixck --consts X` on an artifact that passes X only | C4 (exit 4) |
| `verify-exe --nat-cells` on a mode 0x01 file without `--replay-only` | C4 |
| A mode 0x03 file whose claim `policy` ≠ route | C6 |
| A mode 0x03 file over an env with a non-default role table | C6 |
| A mode 0x03 file whose env carries a `Definition.asserts` the code violates | C6 |
| A mode 0x03 `certOkT` program that traps | `eb96327d4` |
| An EP1 frame with a valid outer proof over a different inner aggregation key, and one with the right key but a different claim digest, both fed to the ELF directly (no `MakeEp1Frame`) | G-24 |
| A `compile` input where `finalize` would alter a closure record (injected via a test backend) | C7 `finalizedExtends` |
| A ledger with one hypothesis deleted; a capstone with a new hidden event conjunct; a CertiFRI statement edit | checker self-test (`Scripts/CheckLedger.lean --self-test`) |

---

## 7. Open questions and risks

- **Q1 `hRunTrans`.** "∀ params, `Src.run` agrees with `IxCCAiur.IxVM.verify`" has no discharge I could find on the CLI path. If CD3RootAgreement covers only the pinned params, it is O; otherwise it is P, and AP03 cannot be a release path.
- **Q2 Native-axiom classification.** Does the IxVM circuit accept unlisted native-eval axioms, or only those in the assumption tree? This decides whether C2's classifier change re-pins the IxVM VK. `Ix/IxVM*` does not contain the name predicate; `ClaimHarness` feeds it to the witness scope only.
- **Q3 P-3, P-4 and P-5** (partition advice). A host-side check from `--ixe`/`--ixes` discharges them only if the capstone's hypotheses are about the manifest the host sees. Otherwise they need circuit constraints, which means re-pinning the aggregation, fixed, tiling2 and EP1 inner keys.
- **Q4 C7 cost.** `checkSourceCollapsedBundledAt` on Mathlib-sized closures may cost more RAM and time than the compile itself. It may need a `--no-certify` mode that writes an artifact flagged uncertified, which ClaimPolicy then refuses.
- **Q5 P-1.** The IxVM-A direct route is the only one the CLI names a theorem for, and that theorem (`circuitComposed`) is about circuit runs, not acceptance. Either write the cdecc analogue or drop the citation. Dropping it leaves `theoremApplies` true on no route at all.
- **Risk 1 (largest): the extraction rule's completeness.** The unfold-and-decompose rules (B.2 steps 2-5) must find every hidden hypothesis, including ones under `Iff`, `Exists` in negative position, set-builder events, and section `variable`s (the CIA sharded capstones use them). An opaque predicate that hides a hypothesis passes the gate silently. Mitigation:
  - every `@[ledger_opaque]` needs a body lock and review;
  - a self-test suite of seeded hidden hypotheses;
  - the reachability check, so that verdict code not covered by any ledger path fails.
- **Risk 2: fingerprint churn.** Toolchain bumps and pretty-printer changes cause mass re-blessing. Keep `--bless` diffs reviewable by printing the old and new statements.
- **Risk 3: the composition gap.** cdecc's event and the SDF conclusions may use different claim-byte packings or oracle models. Composing them may need an extra bridge lemma not costed above.
- **Risk 4: the EP1 re-pin** invalidates every external Route D pin and published ELF digest. Coordinate it with the next release.
