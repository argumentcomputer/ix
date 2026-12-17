# D3: Circuit hardening, batched for one key rotation

Tree: `ix.e2e-soundness` @ `05f10abcd` (C1 = `1f109ec44`). CertiFRI @ `784c2b8`.
Paths are relative to the tree root unless marked `CF:`.

## 0. Summary

| Item | Change kind | Keys/pins touched | Doable here end to end |
|---|---|---|---|
| 1 M1 canonical FRI schedule | circuit (PcsMultiArity, FixedHop hops 2-4) + Lean mirror/refinement + bridge | tiling2 hop pins [1],[2], 6 terminal `.vk`, 6 `lean-tiling2-v1` shrinker lines, OuterTiling2CompiledPinned digests, VerifyEp1Elf tiling2 Route D pins, tiling2 ELF digests | No: circuit + proof yes, rotation no |
| 2a keygen refusal of natively flagged ixvm keys | Ix CLI + Lean def/spec | none (shipped keys are native-false) | Yes |
| 2b native-vs-generic differential gate | Lean check + CI step + fixtures | none | Yes |
| 2c `check-ixvm-child-keys --fixed-a` in CI | CI | none, unless it fails (see risk R4) | Yes, apart from a red result |
| 3 L17 unconditional `assert_not_block_ref` | circuit (IxVM-A) + proof | ixvm-a, aggregation-a, IxVM_A refinement closure manifests | No: circuit + proof yes, rotation no |
| 4 linkA gate for aggregation-c | Lean exe + CI | none | Yes (the gate's verdict needs a CI run) |
| 5 native-only checks | no circuit change; theorem retarget + docs | none | Yes |
| 6 rotation | owner, off-machine | everything above + the C1 debt (ixvm-c, ixvm-c-pin, `ixvm-c.pin.json`, aggregation-c, fri-security fixture, closure manifests) | No |

Group (a), regenerable here in well under 30 min: **empty.** Every worktree on this machine is cold: there is no `.lake/build` in the root, `IxVM_A`, or `ix.e2e-soundness`, and no `target/release`. Every key derivation needs a release Rust build (Lean/Rust key parity through `key-parity`) plus a root `lake build` that includes Mathlib, and the brief forbids network for the Mathlib cache. That bootstrap alone exceeds 30 min. Details in §3.6.

## 1. Current state (file:line @ 05f10abcd)

### Item 1 (M1)
- `MultiStark/MultiStark/Modules/PcsMultiArity.lean`
  - `extract_log_arities` (~259-273) checks only `0 < la ≤ mla` per round and returns `(arities, sum)`.
  - `collect_heights_desc` / `insert_height_desc` (~503-525) already compute `distinct_hs`, the strictly descending distinct `ld+lb` over the active circuits.
  - `pcs_fri_verify` (~1049-1149) uses `log_gmax = total_red + lb + lfp`, `log_gmax < 33`, `heights_fit`.
  - Nothing ties `arities` to `distinct_hs`, so the prover chooses the schedule.
- `MultiStark/MultiStark/Modules/StarkVerifierOuterHop.lean:3778-3893`
  - `verify_shard` admits `is_inner` (mla=1) or `is_outer` (lb=4, lfp=8, mla=3); asserted at 3831.
  - It calls `Pcs::pcs_fri_verify` at 3887.
  - The docstring at 17-19 is stale (R3-4).
- Scope: the multi-arity branch exists only in `StarkShrinkNarrow.recursionSource` and therefore only in `FixedHopKey.program`, which is hops 2-4 of the `lean-tiling2-v1` ladder.
  - Hop 1 (`MultiStark.compressWrapProgram`, `Program.lean`) uses `Source.pcs` with mla=1.
  - The 1-hop `compiled-trace-v1` verifier also uses mla=1.
  - At mla=1 the schedule is forced (all ones; the sum is pinned by `heights_fit`).
- Rust: `crates/stark-shrinker/src/compact_codec.rs` (05f10abcd) enforces `canonical_log_arities` on the compact terminal only. `CF: multi-stark/src/p3_adapter/fri_batching.rs` (~425-470) checks only `1..=max_log_arity` per round.
- Lean spec: `CF: CertiFri/Schedule.lean` (`logArityForRound`, `foldScheduleFrom`, `foldSchedule`, `foldScheduleFrom_spec`) and `CF: CertiFri/MultiArity.lean` (`distinctLogHeights`, `scheduleOfShape`, `shapeOkMultiArity` requires `o.logArity == arities[i]`).
- Proof side:
  - `IxCCAiur/IxCCAiur/Compression/Refine/Outer/StarkShrinkNarrow{,CompressWrap,FixedHop}Refines.lean` refine the hops to `Refine.Lenient.verifyMultiStarkProofPureF` / `verifyShardWithFloorF`, accepting any la ∈ {1,2,3}.
  - The bridge to CertiFRI (`Compression/WireBridge/PcsBridge.lean`, `ShapeChecks.lean`: `foldScheduleOk := maxLogArity == 1 && …`, `schedule_eq_scheduleOfShape`) exists only for mla=1, lfp=0.
  - No multi-hop composition instance exists at the pinned keys (docs/security.md §3 items 4 and 6).

### Item 2 (L13/L14)
- Native predicate: `Ix/Cert/MultiStark/AdmissionSpec.lean:1966` `circuitHasUnsegmentedRomPull`, using the BoolAnalysis at 542-1840.
  - `PinnedVerifier.lean:690` `keyHasUnsegmentedRom`.
  - `keyOk` at 569 rejects forbidden MEMSEG but not unsegmented ROM.
- Baked heuristic: `MultiStark/MultiStark/FixedIxvmKey.lean:313-352` `circuitHasUnsegmentedRom` (syntactic) feeds `HAS_UNSEG_ROM` (~945). It is consumed by `Modules/FixedIxvmKey.lean:597-605` `assert_unsegmented_rom_shards_ok_fixed` (called at 940 and 1059). MultiStark cannot import `Ix.Cert` (its lakefile depends only on aiur and Blake3).
- Keygen path: `Ix/Cli/FormalAiur.lean:~1566` `checkFixedIxvmMemseg` runs first in `fixedIxvmAggregationArtifactPath` (~1576). It checks MEMSEG only.
- Theorem-side policy: `IxCCAiur/.../WireBridge/FixedChildPolicy.lean` `keyChecks` already demands `!keyHasUnsegmentedRom k`, so the theorems are sound. The gap is that keygen does not refuse a key the theorems cannot cover.
- Generic detector: `MultiStark/MultiStark/Modules/StarkVerifier.lean:2309-3004, 3480-3604`, refined by `IxCCAiur/.../Refine/StarkVerifier/BoundsBatch.lean` `circuit_unseg_rom_lks_loop_refines` → `CompressWrapPure.circuitUnsegRomLksLoop` (~1252-1630). It is stricter than native: it flags IxVM-A (`crates/ix-prover/src/aggregate.rs:1376-1408`).
- CI: `.github/workflows/ci.yml` job `ixcc-aiur` (1893-2035) runs `check-ixvm-child-keys --fixed` for ixvm-c/aggregation-c only. `--fixed-a` (`Scripts/CheckIxvmChildKeys.lean:596-605`) runs nowhere.

### Item 3 (L17)
- `IxVM_A/IxVM_A/Source/KernelClaim.lean:473-499` `env_walk_refs`:
  `match addr_set_member(a, asm) { 1 => { () }, _ => { assert_not_block_ref(a) } };`
  The function `assert_not_block_ref` itself is at 288-299.
- `Ix/Cert/Aggr/IxVMAConditionalShardBridge.lean:161-175` `NoBlockAssumedRef` is a hypothesis.
  - Used in `IxVMAAggregateSpec.lean:374,402,405`, `IxVMABridge.lean:98,115,143,158` and `Audit.lean:610,676,716`.
  - Disclosed in `Ix/Cli/ClaimPolicy.lean:615` and `Tests/Ix/ClaimPolicy.lean:180`.
  - Used in `IxVM_A_Refinement/Endpoint/ConditionalShards.lean` at 3040, 3296, 3412, 3464, 3614, 3647, 3695 and 3713.
- `CondTopRecsClosed` is at `ConditionalShards.lean:546`. Its third disjunct is a bare `b ∈ asms`, and hNoBlk is consumed only in the `hasm` branch of `topWalkCore_of_closedPartition` (~3296).

### Item 4 (L15)
- `IxCCAiur/.../Refine/EndToEnd/CompiledIxVMFixedAggrE2E.lean:186` takes `linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA` as a hypothesis. Nothing constructs it for the shipped aggregation-c.
- Constructor: `Ix/Cert/ProgramBridge/RootFacts.lean:216` `programLink_unit_of_checks` (widths `[8,8]` gives a `DigestLink`). The precedent instance is `Ix/Cert/ProgramBridge/MultiStarkPrograms.lean:74` `aggrLink_formalKey_of_checks` for the dynamic aggregation program, with the runnable side in `Tests/Ix/RootChecks.lean` (`root-checks aggregation`).
- Enables: `Aiur/Aiur/Trace/Export.lean:383-411` `exportSafetyOk` and the `check_enables` run in CI `formal-build-export` already cover the aggregation-c ixa. The missing piece is the Lean construction and the agreement of keys.

### Item 5
- A10-1, quotient-domain bound: not in any circuit. CertiFRI already proves soundness without it: `CF: CertiFriP3/VerifyBytesPinnedWeak.lean` and `CF: Proofs/CertiFriProofs/P3/VerifyBytesPinnedWeak.lean:121` `verifyBytesPinnedWeak_soundness_v6_569_final`, plus keyed variants at 159-281.
- C2-2, zeta for inactive circuits: the circuit forces ph=0 for inactive circuits, so it is implied.
- A10-4, codec values other than 1/2: Rust decoder only.
- R3-5, binding order: documentation only.

## 2. Target statements

```lean
-- Item 1, pure mirror (Refine.Lenient), shared by the Aiur function and the bridge
def foldScheduleNat (hs : List Nat) (lfh mla : Nat) : List Nat :=
  CertiFri.foldSchedule hs lfh mla               -- reuse; no new definition if importable

def canonicalScheduleOk (logDegrees : List Nat) (lb lfp mla : Nat) (arities : List Nat) : Bool :=
  arities == CertiFri.foldSchedule (distinctDesc (logDegrees.map (· + lb))) (lb + lfp) mla

-- Aiur parity, the new obligation in StarkShrinkNarrowRefines
theorem fold_schedule_refines (hs : NatList) (lfh mla : Nat) :
    evalFn "PcsMultiArity::fold_schedule" [hs, lfh, mla] = .ok (toNatList (CertiFri.foldSchedule hs.toList lfh mla))

-- Generalises ShapeChecks.schedule_eq_scheduleOfShape (mla = 1, lfp = 0) to the outer profile
theorem schedule_eq_scheduleOfShape_multi {p : FriParams} {shape : Shape} {o : Opening}
    (hd : treeDepthOk p shape o = true) (hc : canonicalScheduleOk (logDegreesOf shape) p.logBlowup
      p.logFinalPolyLen p.maxLogArity (extractStepArities o) = true)
    (hm : p.maxLogArity ≤ 3) (hlfh : p.logFinalHeight = p.logBlowup + p.logFinalPolyLen) :
    CertiFri.Stark.scheduleOfShape p shape = extractStepArities o

-- Item 2a (Ix/Cert/Aggr/FixedIxvmKey.lean)
def fixedIxvmKeyAdmissible (kb : ByteArray) : Bool :=
  match decodeKey kb with
  | some k => keyOk k && !keyHasUnsegmentedRom k
  | none => false
theorem fixedIxvmKeyAdmissible_spec {kb} (h : fixedIxvmKeyAdmissible kb = true) :
    ∃ k, decodeKey kb = some k ∧ keyOk k = true ∧ keyHasUnsegmentedRom k = false

-- Item 2b (WireBridge/BatchRows-style, IxCCAiur)
def mirrorKeyHasUnsegmentedRom (k : Key) : Bool :=
  k.circuits.any fun kc => CompressWrapPure.circuitUnsegRomLksLoop (keyCircuitToSysCircuit kc) ≠ 0
def keyUnsegRomMirrorOk (k : Key) : Bool :=
  !keyHasUnsegmentedRom k || mirrorKeyHasUnsegmentedRom k          -- native ⇒ generic

-- Item 3 (ConditionalShards.lean:546, third disjunct)
--   (NotBlockIn calls b ∧ ∃ r' ∈ recs, …) ∨ CoveredAt t lim b ∨ (b ∈ asms ∧ Claim.NotBlockIn calls b)
-- and NoBlockAssumedRef is deleted from ShardedComposedSpec, CircuitShardedComposed,
-- shardedModelConclusion_of_shardedComposedSpec and all callers listed in §1.

-- Item 4 (new, IxCCAiur/.../EndToEnd/FixedAggrLink.lean)
theorem fixedAggrCLink_of_checks {groups id cert ex key sys}
    (hb : buildExportedOf aggrCSource "MultiStark::ix_aggr" groups = .ok ⟨id, cert⟩)
    (hex : aggrCSource.exportExecution ["MultiStark::ix_aggr"] = .ok ex)
    (hk : formalKeyOfCertOf cert ex aggrCEntryIndex = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex)) aggrCEntryIndex = true)
    (hpin : blake3 key.toBytes = pinnedAggregationCVk) :
    let T := fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[fixedRoot sys T] ∧
      Nonempty (DigestLink aggrCSource "MultiStark::ix_aggr" key sys T aggrCEntryIndex)
-- `aggrCSource := aggregateSourceWithIxvmKeyFromDigest <pinned ixvm-c vk>`, built with
-- fixedIxvmFunctionGroups; proof is `programLink_unit_of_checks hb hex hk hsys hchk` plus the pin.
```

## 3. Executed-code changes

| # | File(s) | Change | Circuit | VK | EP1 ELF |
|---|---|---|---|---|---|
| 1a | `Modules/PcsMultiArity.lean` | new `fold_schedule(distinct_hs, lfh, mla)` mirroring `foldScheduleFrom` with fuel `head(distinct_hs) - lfh`; in `pcs_fri_verify`, `assert_eq!(list_eq(arities, fold_schedule(distinct_hs, log_final_height, mla)), 1)` after `collect_heights_desc` | FixedHop (hops 2-4) | hop2, hop3, six hop-4 terminals | tiling2-compact, tiling2-balanced (Route D pins + digests) |
| 1b | `Refine/Lenient` mirror + `StarkShrinkNarrow*Refines.lean` | add `canonicalScheduleOk` to `verifyShardWithFloorF` on the outer branch; extend `pcs_fri_verify_narrow_refinesF` | none | none | none |
| 1c | `StarkVerifierOuterHop.lean:17-19` | fix docstring | none | none | none |
| 1d | `CF: fri_batching.rs` | upstream: reject non-canonical `log_arities` (needs a CertiFRI rev bump) | none (Rust native verifier) | none | none |
| 2a | `Ix/Cert/Aggr/FixedIxvmKey.lean`, `Ix/Cli/FormalAiur.lean:~1566` | `checkFixedIxvmMemseg` becomes `checkFixedIxvmKeyAdmissible` (throws unless `fixedIxvmKeyAdmissible`), still first in `fixedIxvmAggregationArtifactPath` and before cache or override | none | none (ixvm-c and ixvm-a are both native-false) | none |
| 2b | `WireBridge/UnsegRomMirror.lean` (new), `Tests/Ix/RootChecks.lean` (`root-checks unseg-rom <key>…`) | evaluate `keyUnsegRomMirrorOk` on shipped ixvm-c and ixvm-a and on fixtures | none | none | none |
| 2c | `ci.yml` `ixcc-aiur` | add `check-ixvm-child-keys --fixed-a …ixvm-a.rust.key.bin …aggregation-a.rust.key.bin` after the `--fixed` step, plus `formal-keys --with-aggr-a` export | none | none | none |
| 3 | `IxVM_A/Source/KernelClaim.lean:490ish` | replace the `match` with `assert_not_block_ref(a);` | IxVM-A | ixvm-a, aggregation-a (embeds ixvm-a digest) | none |
| 4 | `FixedAggrLink.lean` (new), `root-checks aggregation-c`, `ci.yml` `formal-build-export` | build aggregation-c via `buildExportedOf`, compare `formalKeyOfCertOf` bytes with the pinned Rust key, evaluate `rootChecksOfB [8,8]` | none | none | none |
| 5 | `docs/security.md`, the WireBridge target | state A10-1 as covered by `verifyBytesPinnedWeak_*`, and retarget the hop/aggregation bridge conclusion to `Profile.verifyBytesPinnedWeak` where it currently names `verifyBytesPinned`; record C2-2/A10-4/R3-5 | none | none | none |

Item 5 decision: add **no** check to `StarkVerifier.lean`. A change there would rotate recursion, aggregation, aggregation-a, aggregation-c, hop 1 and the six 1-hop shrinker keys, plus all four ELFs, for a bound that CertiFRI already shows is unnecessary.

### 3.6 Key rotation: every pin, the command that regenerates it, and its cost

These estimates come from the CI timeouts, `docs/quickstart.md`, the action script and the job comments. "Bootstrap" means a cold `lake build ix formal-keys key-parity root-checks ep1-pinned-keys` plus `cargo build --release` of ix-prover and the examples. That exceeds 30 min on 24 cores, and it needs network for the Mathlib cache.

| Pin set | Triggered by | Regenerate with | Wall (warm / cold here) | Peak RAM | Group |
|---|---|---|---|---|---|
| `ixvm-c` and `ixvm-c-pin` lines, `tools/ixvm-c.pin.json`, `Tests/Fixtures/fri-security/ixvm-c-2p23.json` | C1 (already owed) | `ensure-ixvm-c` action on a cache miss (`ix-compile` → `ixcc-aiur --preset ixvm --certified-build …`), then `lake env lean --run Scripts/CheckFormalKeys.lean --update` with `IX_IXVM_COMPILED_ARTIFACT` | ~30-60 min warm ("tens of minutes" for the artifact alone) / 3 h cold (CI `ixcc-aiur` ~177 min) | likely 20-40 GB (21.6 MB package, 317 circuits); not measured | b |
| `aggregation-c` | C1 (embeds the ixvm-c VK) | `formal-keys --export … --ixvm-c $ART --with-aggr-c` inside `CheckFormalKeys --update` | minutes after ixvm-c | unknown, under 30 GB plausible | b (depends on ixvm-c) |
| IxCCAiur closure manifests (`ixvm-c`, `compiled-ixvm-e2e`, probably `pipeline`) | C1 | build with `IXVM_C_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/ixvm-c-closure-manifest.txt` (and the analogues), then copy the digest into `pinnedDigest` | part of the IxCCAiur build (~3 h cold) | IxCCAiur build | b |
| `ixvm-a`, `aggregation-a` | item 3 | `lake exe formal-keys --with-aggr-a` via `CheckFormalKeys --update` (ixvm-a from `IxVM_A.functionGroups`; aggregation-a in Rust) | ~10-20 min warm / hours cold | ~10-20 GB (est.) | b here; a on a warm tree |
| IxVM_A refinement manifests (circuit-composed; check release-05, statement) | item 3 | rebuild the manifest modules with their `*_WRITE` env | `ixvm-refinement` job (≤120 min) | Lean build | b |
| tiling2 `hop_pins[1..2]`, 6 `outer-*.vk`, `manifest.json`, `outer-meta.json`, 6 `shrinker … 4 lean-tiling2-v1` lines | item 1 | `Scripts/BuildEp1Tiling2Bundle.sh --root-dir <export_root out> --update-pins` (needs `cargo run --release -p ix-prover --example export_root` from a one-trace-shard aggregation-c root proof, then proves hops 1-3 with 2^24-row layouts; CPU default) | hours | likely over 30 GB per hop proof; and **python3 is absent on this machine**, which `build_hop_input` needs | b |
| `Ix/Cert/MultiStark/OuterTiling2CompiledPinned.lean` six `pinnedTiling2*VkDigest` | item 1 | copy from the new `manifest.json` | — | — | b (follows bundle) |
| `Scripts/VerifyEp1Elf.lean` tiling2 Route D pins (`target`/`envRoot`/`thmDigest`/`spec`), `Scripts/Ep1/elf-digests.txt` tiling2 lines | item 1 | `lake exe ep1-pinned-keys`, `lean --run Scripts/VerifyEp1Elf.lean --profile tiling2-{compact,balanced} --derive-pins`, then `--check-digest` | ~50 min per ELF (nightly job comment), 180-min timeout | unknown | b |
| hop_pins[0], 1-hop shrinkers, `verifier`, `aggregation`, compact/balanced ELFs | nothing (no StarkVerifier change) | — | — | — | unchanged |
| Items 2a/2b/2c/4/5 | — | none | — | — | no key change |

Landing without local regeneration:
1. Each circuit change gets its own commit, containing the circuit together with the proof that must build against it: C-L17 (item 3) and C-M1 (item 1). Pin files are never edited by hand.
2. The gates stay red and are never skipped:
   - `Scripts/CheckFormalKeys.lean` (formal-build-export), `key-parity pins`, `root-checks shrinker-pins`, `ep1-pinned-keys`;
   - `CheckFormalKeys --check-tiling2`, VerifyEp1Elf `--check-digest` (nightly);
   - ensure-ixvm-c's BLAKE3-vs-pin step, which is already red since C1 if PureVerify feeds the package;
   - closure-manifest module builds.
   Each commit message lists which gates it turns red and why.
3. The owner rotates in one go off this machine, in this order:
   - (i) In a CI run (or on a ≥64 GB box), run `lake env lean --run Scripts/CheckFormalKeys.lean --update` with ensure-ixvm-c's artifact. This rotates ixvm-c, ixvm-c-pin, aggregation-c, ixvm-a and aggregation-a; the update is written only after key-parity agrees.
   - (ii) On the same box with python3, run `cargo run --release -p ix-prover --example export_root …` then `bash Scripts/BuildEp1Tiling2Bundle.sh --root-dir <dir> --update-pins`. This must run after (i), because the tiling2 root comes from an aggregation-c proof.
   - (iii) Run `ep1-pinned-keys` and `VerifyEp1Elf.lean --derive-pins` for both tiling2 profiles, update `OuterTiling2CompiledPinned.lean` and `elf-digests.txt`, then rebuild with `--check-digest`.
   - (iv) Regenerate the closure manifests with their `*_WRITE` env vars.
   - (v) Commit all of it as one "rotate pins" commit that references C1, C-L17 and C-M1.
   There is no `workflow_dispatch` rotation job. Option: add a manual `rotate-pins` job that runs (i) and uploads the files (pin-file artifacts only, no auto-commit).

Not completable end to end in this session: item 1 (M1) and item 3 (L17), which need the rotation, and the C1 rotation already owed. Item 4's gate can be written here, but whether it passes is known only after a CI run.

## 4. Proof plan and size

| Piece | Where | Size |
|---|---|---|
| `fold_schedule` Aiur refinement to `CertiFri.foldScheduleFrom` (fuel induction, pending-pop case) | `StarkShrinkNarrowRefines.lean` + Lenient | 400-700 lines |
| Lenient mirror gets `canonicalScheduleOk`; re-close the FixedHop/CW refinement chains | Refine/Outer | 150-300 |
| Multi-arity WireBridge: `canonicalScheduleOk` in place of `foldScheduleOk`, `schedule_eq_scheduleOfShape_multi` (mla ≤ 3, lfp = 8), `PcsRun`/`claimsShapeOk` multi-arity analogues via `verifyClaimsFromTensorMultiArity` | WireBridge (45k-line dir; PcsRun/PcsTranscript assume binary steps) | 3-6k lines; research-grade; **not required for the circuit commit**, so track it separately |
| 2a spec | Ix/Cert/Aggr | ~20 |
| 2b mirror def + `decide`-free CI evaluation | IxCCAiur WireBridge | ~80 (+ fixtures) |
| 2b universal lemma native ⇒ generic | BoolAnalysis vs `circuitUnsegRomLksLoop` | 3-5k; defer; document that shape-17 safety rests on ClaimPolicy |
| L17: new disjunct, the `hasm` branch closes like branch 1 from `hload` + no-collision; remove `NoBlockAssumedRef` from ~25 sites; env_walk_refs refinement (~958-1136, ~1601-1651) gains the unconditional call | IxVM_A_Refinement + Ix/Cert/Aggr | 150-300 edits |
| Item 4 theorem | new file | ~40 (all runtime evidence in the exe) |
| Item 5 retarget | WireBridge conclusion → `verifyBytesPinnedWeak` (CertiFRI already proves it) | 50-150 |

Effort: about 1.5 engineer-weeks for everything except the multi-arity WireBridge, which is 3-5 weeks more. Rotation: one owner session of roughly half a day on CI and GPU/big-RAM hardware.

## 5. Order of work

1. K0 (no keys; land now): 2a, 2b, 2c, the item-4 gate, item-5 docs and retarget, the 1c docstring. Run 2c and 4 in CI first, because they may turn up real failures (R4, R2).
2. C-L17: circuit + proof + ClaimPolicy text and test (the `NoBlockAssumedRef` line goes). Gates red: ixvm-a, aggregation-a, refinement manifests.
3. C-M1: PcsMultiArity + Lenient + refinement. Gates red: tiling2 set. Separately, the upstream CertiFRI `fri_batching.rs` PR and a rev bump (a Rust-only change, no key change, provided the honest prover is already canonical, which `compact_codec` evidence suggests).
4. Owner rotation R (§3.6 steps i-v), one commit.
5. Afterwards: the multi-arity WireBridge, then a multi-hop composition instance at the pinned keys.

## 6. Adversarial tests

- M1:
  - Aiur execution test of `FixedHop::verify_root` on a hop proof re-folded with a non-canonical schedule (e.g. `[3,3,1]` swapped to `[1,3,3]` at an equal sum). It must fail at the new assert, while the old circuit accepts it.
  - Unit test: `fold_schedule` against `CertiFri.foldSchedule` over all `hs ⊆ [lfh+1..32]`, mla ∈ {1,2,3} (exhaustive `#eval`).
  - Rust: the `fri_batching` reject test.
- 2a: a synthetic ixvm key with one ROM pull whose multiplicity is unbounded or not proven bool. Keygen (`fixedIxvmAggregationArtifactPath`) must throw before cache lookup and before `IX_*` override.
- 2b:
  - Fixtures: native-true keys from AdmissionSpec cases (prepMainArg, forbidden memseg, empty args, non-bool channel, unbounded multiplicity, romRowSendSum > 2^24). The mirror must also flag each one.
  - A native-false shipped ixvm-c must not be flagged by the mirror, or must be documented as stricter (ixvm-a is flagged; that is expected).
- 3: an IxVM-A witness where an assumed address in `asm` points to a Muts block. The claim must be rejected; today it is accepted when `walk_covered = 0`. Include the `walk_covered ≠ 0` skip path as a negative control.
- 4: flip one byte of the aggregation-c ixa fixed table. `root-checks aggregation-c` must fail on the digest; also flip a root-check width.
- Rotation: `FlipPinDigest`-style negatives already exist for ixvm-c. Add the same for the tiling2 manifest.

## 7. Open questions and risks

- **R1 (biggest):** the M1 rotation needs hop proving at 2^24 rows from a fresh aggregation-c root on hardware not available here, and python3. Until the owner runs it, the M1 circuit commit leaves every tiling2 gate and ELF red. Until the multi-arity WireBridge exists, the in-circuit check closes M1 against the Lenient mirror only, not against CertiFRI `scheduleOfShape`.
- R2: the Lean `formalKeyOfCertOf` key for aggregation-c may not be byte-identical to the Rust `system.key`. aggregation-c is built through `prepareWithKey`/`exportPlanParallelFromInlined`, not `buildExportedOf`. If they differ, item 4 needs a parity bridge rather than a simple check.
- R3: does C1 actually change the ixvm-c package? It should, since PureVerify is in `IxCCAiur.IxVM.verify`'s closure. If so, ensure-ixvm-c and every job depending on it are already red on this branch.
- R4: `--fixed-a` may fail `fixedWeightsCover`/`fixedRomWidthsOk` on aggregation-a. That would be a real finding and might force an aggregation-a template fix (an extra rotation, inside the same batch).
- R5: L17 completeness. Dead sharing entries from the Ixon compiler could reference unshipped constants, and the unconditional load would then reject honest claims. `witness_scope`'s bfs_closure should prevent it; verify on the Init+Std corpus before rotating.
- R6: RAM estimates for the ixvm-c compile and the hop proofs are unmeasured. Do not try them under the 30 GB cgroup.
- Q: should the hop-1 key-derivation script (absent, per docs/security.md §3 item 6) be added in the same rotation, so that hop_pins[0] can be reproduced?
