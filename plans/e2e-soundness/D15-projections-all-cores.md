# D15: cheap projections across all kernel cores

Read-only review. Nothing was built or run except `git show`, `git diff`, `grep` and small
Python scripts that read JSON and manifests. Tags: [read] file:line, [measured] command,
[estimate] judgement.

Bases for line numbers:
- IxCK and IxCCAiur: `/home/sam/repos/forks/ix-e2e-soundness` at `f92ec802`. The branch is
  `e2e-soundness-upstream`, not `sb/e2e-soundness` [measured: `git branch --show-current`].
- Lean: `git -C ~/repos/clones/lean/lean4 show v4.34.1:src/kernel/type_checker.cpp`, cited as
  TC. The tag commit is `5045d005`, the same Lean commit the closure manifests name. The
  directory `plans/e2e-soundness/lean-v4.34.1-kernel/` that the brief and PLAN.md:1013 point
  to does not exist in this tree [measured: `find`].
- Upstream: `git -C ~/repos/clones/lean/con-leche show <sha>`.
- Host port: `git -C ~/repos/forks/ix diff` (uncommitted, on `ed26ff03`).
- CF = `IxCK/Kernel/Checker/CoreFinal.lean`, CFa = `IxCK/Kernel/Checker/CoreFast.lean`,
  VCF = `IxCK/Kernel/Verify/CoreFinal.lean`, VCFa = `IxCK/Kernel/Verify/CoreFast.lean`.

## Recommendation (question 1) and sizes

**One design for every core: Lean's mode, threaded through head normalisation.** This is
upstream's semantics. Head normalisation takes a `cheap : Bool`. In cheap mode the
scrutinee of a projection is normalised by head normalisation itself, with no δ. The cheap
mode runs on entry to definitional equality, after every lazy-δ unfolding and after
literal restarts. Add `tryUnfoldProjApp`, and a `lazyDeltaProjReduction` that shares one
lazy-δ decision with the main loop. Then run full head normalisation and restart. Proof
irrelevance stays after the cheap head normalisation, which is Lean v4.34.1's order.

In the circuit cores the "second memo" is not a table. CoreFinal has no explicit memo.
Aiur memoises each call by all of its arguments, so the flag is one more input column. The
cost is one extra row for each term that is normalised in both modes [read CF:15-19,
R27:297; estimate].

If measurement shows those duplicate rows slow IxVM-C, change all cores together. At the
cheap call sites, pass `cheap := hasProj e`; the circuit already memoises this bit as
`ExprMeta.hasLetProj` (`Checker/SubstFast.lean:51-106`). The soundness proofs quantify over
the flag, so the routing needs no new proof. With it, a term that contains no projection
makes the same calls as today. It departs from Lean only in cost, and only when ι exposes a
projection taken from the field of a fully reduced major [estimate].

**D11 section 3 should not be built as written.** Its head-only classification misses the
input that motivated the change (section 1b).

Sizes [estimate unless marked]:

| Part | Executed lines | Proof lines |
| :--- | ---: | ---: |
| Host (`Core`, `Cached/CoreC`, `Silent`, …), already ported, uncommitted | in 42 files, +4383/−3170 combined [measured: `git diff --stat`] | (same diff) |
| `CoreFinal.lean` | +200 to 300 | — |
| `CoreFast.lean` (bit-for-bit twin of `CoreFinal`) | +200 to 300 | — |
| `CoreHelpers.lean` (head-is-projection test, shared lazy-δ decision) | +40 to 80 | — |
| `Verify/CoreFast.lean` (soundness into `Rules`) | — | +700 to 1200 |
| `Verify/CoreFinal.lean` (equality with `CoreFast`) | — | +400 to 700 |
| `Verify/CoreFastThmBlind.lean` | — | +60 to 120 |
| `Verify/FinalCheck.lean` f55/f60 controls | — | 100 to 200 touched |
| IxCCAiur statements and schedule | +10 | 20 to 60 touched |
| Budget constants (section 4) | about 10 | about 5 |

The circuit total is about 0.5k executed lines and 1.3 to 2.3k proof lines, plus one
rotation of the IxVM-C pins.

---

## 1. One design or two

### What Lean v4.34.1 does [read]

- `is_def_eq_core` (TC:1171-1253) proceeds in this order:
  1. `quick_is_def_eq`, then the `Bool.true` shortcut.
  2. `whnf_core(t, false, true)` on both sides (TC:1194-1195). The arguments are
     `cheap_rec = false` and `cheap_proj = true`.
  3. `quick_is_def_eq` again, if a side changed.
  4. `is_def_eq_proof_irrel` (TC:1202).
  5. `lazy_delta_reduction` (TC:1206).
  6. The proj/proj check through `lazy_delta_proj_reduction` (TC:1215-1221).
  7. Full `whnf_core` and a restart if a side changed (TC:1224-1227).
  8. The stuck comparisons.
- Cheap mode propagates through the whole `whnf_core` recursion:
  - app heads (TC:514);
  - β results (TC:523-524);
  - ι results (TC:533);
  - nested projections (TC:449-450, 505-506).
- After each lazy-δ unfold, Lean runs `whnf_core(unfold, false, true)` (TC:1016, 1023,
  1028, 1030, 1046-1047).
- `try_unfold_proj_app` (TC:983-990) runs *full* `whnf_core` on a projection-headed side
  before δ-unfolding the other side (TC:1013-1024).
- Cheap results are not cached; only full mode inserts into `m_whnf_core` (TC:547-549).
- **Recursor majors are reduced with full `whnf`** in this mode. Because
  `cheap_rec = false`, `reduce_recursor` passes `whnf` (TC:400), and `inductive_reduce_rec`
  applies it to the major (`git show v4.34.1:src/kernel/inductive.h`, line 93).

### (a) Upstream's flag-and-second-memo shape in `CoreFinal`/`CoreFast`

**Mechanics** [read]:
- Every function of the `CoreFinal` mutual block takes `fuel` and recurses on `fuel - 1`
  (CF:305-2047).
- There is no explicit memo in `CoreFinal`. The module relies on "100% cross-declaration
  Formal Aiur trace memoization" (CF:15-19).
- R27:297 states the cost model: "Memo hits still cost a lookup row each."
- The trie walks are constant lookups (`finalFind?`), not memo lookups. The brief's premise
  that circuit memo lookups are trie walks does not match the code.

So a mode flag on `whnfCoreFinal` costs [estimate]:
1. One extra input column on the `whnfCoreFinal` and `whnfBetaSpineFinal` chips, and on
   any other function that threads the flag.
2. A separate execution row (with its nested calls) for each term that is normalised in
   both modes. The overlap is real: types compared in definitional equality are also
   head-normalised by `whnfFinal` during inference (`inferIOFinal`, `ensureSortFinal`).
3. Per lazy-δ step:
   - a head-is-projection test on one-sided steps (one memoised spine-head lookup);
   - the proj/proj test and the restart test at the stuck point (two or three lookups).
4. Savings: no `whnfFinal` of the scrutinee under every projection reached on entry to
   definitional equality (CF:1240). Upstream's projection fixtures go from exponential to
   linear.

The host has a second `Std.HashMap`, `whnfCoreCheapC` (port diff of `Cached/StateC.lean`).
It measured about +3.5% CPU on `Init`+`Std` (brief). Upstream measured +4.8% instructions
on `Init` (`8afe1815c` message). **The IxVM-C row delta is unmeasured.**

### (b) D11's classification shape, evaluated on the host

**It misses the motivating input.** Lean structure projections such as `Complex.re` are
definitions whose body is a `.proj` [estimate; IxCK's `.projInfo` is a projection table,
not a projection function: `Env.lean:478-486`]. On the GRH pair `Complex.re w ≡ Complex.re w'`
(`forks/ix/plans/con-leche-port.md` §4), the steps under D11 are:
1. The entry sees constant heads, so it calls today's full `whnfCoreFinal`. Nothing changes.
2. Lazy δ: equal heads with abbrev hints, which are not `sameRegular`. CF:1124-1129
   unfolds both and re-enters `defeqFinal` on `(fun self => self.1) w`.
   `applyUnfoldInfo` does no β (`Env/Indexed.lean:391-392`).
3. The re-entered term's head is a λ, so it is classified "anything else" and takes full
   `whnfCoreFinal`. β exposes `w.1`, and the `.proj` arm runs full `whnfFinal w` (CF:1240).
   That is the blow-up.

Lean instead produces `w.1` by cheap `whnf_core` after the unfold. It leaves `w.1` stuck
and compares `w =?= w'` lazily (TC:1028-1030, 1215-1221).

**What else the head-only shape loses relative to Lean and upstream:**
- cheapness through β (TC:523), ι (TC:533) and nested app heads (TC:514);
- the post-unfold cheap normalisation (TC:1016-1047).

**Its step 4 compares scrutinees directly.** It does not do Lean's lazy δ followed by
projecting both sides (TC:1123-1142). That is the upstream attempt rejected on
`proj_lazy_struct` (`con-leche-port.md` §5, "Do not reinvent that shortcut").

**Recursor majors (R28 §7).** R28 says Lean's cheap path covers projections inside
recursor majors. That is wrong for the mode Lean uses here. Majors go through full `whnf`
(TC:400 with `cheap_rec = false`; `inductive.h:93`). A head-only classification loses
nothing there. Termination on real inputs is unaffected by that point; it is affected by
the δ and β gap above [read; estimate].

**Verdicts.** On inputs where every path terminates, D11's verdicts should equal Lean's.
Each new step is a sound attempt, and the final fallback (full normalisation, then the
stuck comparison) is today's [estimate; no theorem relates any IxCK core to Lean]. It
differs in resources exactly on the inputs the change exists for.

### (c) Host on upstream's shape, circuit on D11's shape

- **What relates them:** only that each is proved sound against the shared `Rules`
  judgement, the host by `checkDecls_strongModel` and similar, the circuit by
  `isDefEqFinal_sound` through `Verify/CoreFast.lean`. There is no equality or refinement
  between them (section 2). The accepted sets are not equal up to resources:
  - the host would accept the GRH declaration;
  - the circuit would still diverge on it, by (b).
  - The only available tie would be a differential test.
- **It fails "one copy, one decision"** (AGENTS.md §2): the same decision, how to
  normalise on entry to definitional equality, would be made twice, differently, with
  nothing tying the two. **Not recommended.**

### Recommendation

Use (a)'s semantics in every core: host spec, cached host twin, `Silent`, `CoreFast` and
`CoreFinal`. Add the `hasProj` routing in all of them, or in none.

The decision is then written in two places, the host spec family and the first-order
family. They are tied by construction and by review, not by a theorem; that is the status
quo for the other strategy decisions (section 2). A real tie, a verdict-refinement theorem
from `isDefEqFinal` to `coreKnot`'s `defeq`, is out of 0.5 scope [estimate: months, because
the circuit has its own fast paths].

A cheap interim tie: run `X86/FinalBridge.lean`'s pattern (unmodified `CoreFinal` run
natively) against the host on a corpus, as a differential test.

## 2. How the copies are tied together today

[read]
- **`CoreFinal` equals `CoreFast` (`VCF`).** VCF proves `CoreFinal` "bit-for-bit equal" to
  `CoreFast`:
  - at counter 0 (`CoreFinalAt0`, VCF:356-390, proved by `coreFinal_at0With`, VCF:494-644);
  - on `constsResolve` inputs under `FinalEnvAgree` (`CoreFinalSim`, VCF:742-790, proved by
    `coreFinal_sim`, VCF:3937-6126).

  `CoreFinal`'s soundness is a corollary of `CoreFast`'s (VCF:13-29).
- **`CoreFast` is sound against `Rules`.** VCFa proves it directly into
  `Rules.{Red,Infer,DefEq,Annot}` (VCFa:9-17; `CoreFastSound` VCFa:2842;
  `coreFast_soundP` VCFa:6588).
- **`NativeFast` is tied by equality.** It is equated with `checkNative (fastOpsSilent …)`,
  whose `isDefEq` is `isDefEqFinal` at counter 0 (`Verify/NativeFast.lean:13-20, 81-84`).
  `Verify/InductivesFast.lean:10-19` proves the generic inductive checkers sound for that
  ops record.
- **The two cores are independent.** No theorem relates `CoreFast`/`CoreFinal` to `Core`,
  `coreKnot`, `defeqBody` or `coreKnotSilent` [measured: grep of `Verify/` for files naming
  both families finds only unrelated hits in `Cached/KnotCongr.lean` and
  `Cached/InstalledC.lean`]. `con-leche-port.md` §6.1 says the same.
- **The host is one strategy.** `Checker/Silent.lean` instantiates the same `Core` at
  `SilentM` (`Silent.lean:8-16`). The cached twin is tied to the spec by simulation proofs.

So a strategy change in one family does not break the other's proofs, but verdicts can
split. Places where host and circuit verdicts can already differ:

1. **Budgets.**
   - Host:
     - `checkFuel` = 100000 is the knot recursion depth (Core.lean:2112);
     - `whnfLoopFuel` = 100000 (Core.lean:1233);
     - `whnfCoreLoopFuel` = 1000000 (Core.lean:1224);
     - `defeqLoopFuel` = 100000 (Core.lean:1871).
   - Circuit: one structural fuel of `fastCheckFuel` = 2^62−1 (`CoreHelpers.lean:24`,
     `LevelFast.lean:34`); `claimKernelFuel` is the same value (`ClaimVerify.lean:51`). It
     is erased in the compiled circuit (`fuel_erase_min` 4611686018427387903 in
     `tools/ixvm-c.pin.json`).
   - So the host declines on fuel where the circuit does not: `Tests/Ix/Kernel/Depth.lean:59,
     154` pins `delta` at 150000 as declined with "fuel exhausted: defeq loop", and the
     port's `proj_lazy_struct` is declined from n = 34000 (`con-leche-port.md` §10).
2. **Memoisation.**
   - The host's cached core memoises `whnfCore`/`whnf`/`infer`/`defeq` (`StateC.lean:139-159`).
     A memo hit consumes no fuel, so the host's fuel verdicts depend on memo state
     [estimate].
   - The circuit's call memo does not change results.
3. **Native reduction.**
   - Host `reduceNat`: `Nat.succ` and the fourteen binary operations, gated by `natOpStored`.
     It throws `notImplemented` on well-founded operations with literal arguments
     (Core.lean:345-391).
   - Circuit: additionally `reducePrimFinal`, with Int, BitVec, Char and char-list folds
     (CF:546-700), gated by capability flags that `advanceAssumed` can switch off (the
     controls at `Verify/FinalCheck.lean:2245-2253`).
4. **Annotation and circuit-only fast paths.**
   - `proofFastPairFinal`, syntactic proof irrelevance before any head normalisation
     (CF:1828-1832, again at 1033-1036 and 1491).
   - The closed-constructor shortcut (CF:1833-1857). It runs full `whnfFinal` (with δ) on
     the other side, outside lazy δ.
   - β without certificate when slots are `.never` (`runBetaPeelNeverFO`, CF:1175-1180),
     against the host's `betaGateFires` (Core.lean:1150).
   - The certificate skip in the projection fire (`slotsNeverFO`, CF:1266-1272), against
     `projCertAt`, which always certifies at the verified mode (Core.lean:1117-1119,
     1192-1196).
5. **A stuck projection's result.**
   - Circuit `whnfCoreFinal` returns `.proj sn i e₀`, the head-normalised scrutinee
     (CF:1258-1289).
   - The host returns the input `pe` (Core.lean:1197-1200), as Lean does (TC:507-508). The
     host's own comment says why: it keeps the head constant for the arguments-first
     comparison.
6. **The `Bool.true` shortcut.** The host has it (Core.lean:1626-1628, from TC:1181-1185).
   The circuit cores have none [measured: `grep -n BoolTrue` finds only a BitVec result in
   CF:684].
7. **After the host port:** projection strategy, `tryUnfoldProjApp` and the proj/proj lazy
   path (`forks/ix` Core.lean:1700-1871, 1948-1971).

## 3. Circuit-side change list (recommended design)

Each item applies identically to `CoreFinal` (CF) and `CoreFast` (CFa). VCF requires
equality.

### Executed

1. **`whnfCoreFinal` gains `cheap : Bool`.** CF:1151-1291; CFa:926-1070.
   - Thread the flag through the `.app` arms (CF:1166-1225; CFa from about 940): β
     continuations, ι continuations (CF:1194-1197, 1218-1223) and the `.proj`-headed spine
     (CF:1196-1225; CFa:971).
   - Thread it through `whnfBetaSpineFinal` (CF:1850-1884; CFa:1625-1662).
2. **The `.proj` arm** (CF:1233-1290; CFa:1008-1070):
   - Scrutinee: `if cheap then whnfCoreFinal … true pe else whnfFinal … pe` (CF:1240).
   - Factor the fire (CF:1253-1289) into one `reduceProjCoreFinal`, shared with item 5.
     String-literal expansion keeps full `whnfFinal` (TC:421-422).
   - On failure return the input `.proj sn i pe` instead of `e₀` (CF:1258, 1261, 1264,
     1287, 1289), as the host and Lean do.
3. **Entry** (CF:1836-1845; CFa:1612-1617): call `whnfCoreFinal … true`, or `(hasLetProjFO a)`
   under the routing option, on each side.

   The closed-constructor shortcut (CF:1833-1857) and the pre-normalisation
   `proofFastPairFinal` (CF:1828-1832) are left as they are for now (section 6).
4. **Lazy-δ step** (CF:1098-1144; CFa:873-919):
   - Each post-unfold `whnfCoreFinal` (CF:1102, 1106, 1132, 1139) becomes cheap.
   - The two literal restarts (CF:1057, 1071) become cheap.
   - The one-sided arms (CF:1131-1143, and the `infoA`-only path at 1130-1134) first try
     `tryUnfoldProjAppFinal` on the other side: if its spine head is `.proj`, run full
     `whnfCoreFinal … false`, and continue with the result if it changed (TC:1013-1024).
   - Factor the unfold decision (hint comparison, same-head shortcut at `sameRegular`,
     CF:1098-1129) into one non-mutual classifier in `CoreHelpers.lean`. Both the main path
     and item 5 then read one copy.
5. **Stuck point** (CF:1144 → before `defeqStuckFinal`; CFa:919):
   - New mutual `lazyDeltaProjFinal`: lazy-δ steps on the two scrutinees through the shared
     classifier; on stuck or different, `reduceProjCoreFinal` both and compare the fields;
     otherwise compare the scrutinees (TC:1123-1142). It returns a Bool and on `false` falls
     through.
   - Then, if either side's spine head is `.proj`: full `whnfCoreFinal … false` on both, and
     re-enter `defeqFinal` if either changed (TC:1224-1227).
   - `classifyStuckFO`'s `.projSub` (`CoreHelpers.lean:1198-1202`) stays as the
     post-restart congruence.
6. **`propIrrelFinal` position** (CF:1037-1041; CFa:811): unchanged. It already runs after
   the entry normalisation, which becomes cheap: Lean's order (section 6).
7. **Schedule** (`IxCCAiur/IxCCAiur/IxVM/Schedule.lean`):
   - Place the new mutual functions in groups:
     - `lazyDeltaProjFinal`, and `reduceProjCoreFinal` if it is mutual, next to
       `ixvm_hot_defeq_core` (1562-1563) or `ixvm_k_defeq_cold` (1824-1837);
     - `tryUnfoldProjAppFinal` next to `ixvm_hot_whnf_core` (1553-1554).
   - Keep `circuit_split_fastpath` on `whnfCoreFinal` (644).
   - `Ix.Kernel.defeqLoop` is at line 1826 in this tree. The 2063 in the brief is
     `forks/ix`'s copy of the file. It breaks only with the *host* port, which deletes
     `defeqLoop`.
   - `InlineFuse.lean:679` and `PolyFunSpecialize.lean:2320` mention `whnfCoreFinal` only in
     docstrings.

### Proofs

8. **VCFa (soundness into `Rules`; no new rule expected, upstream's claim carries)**
   [estimate]:
   - `step_whnfCore` VCFa:5002-5320: the flag, the factored fire, the returned input.
   - `step_defeqCore` VCFa:5770-6080: the one-sided project-first arms, the classifier.
   - `step_defeq` VCFa:6081-6185: the entry.
   - `step_whnfBetaSpine` VCFa:6186-6247.
   - New steps for `reduceProjCoreFinal`, `tryUnfoldProjApp`, `lazyDeltaProj` and the
     restart.
   - New fields in `CoreFastSound` (VCFa:2842 onward) and `coreFast_soundP` (VCFa:6588-6673).
   - Public wrappers (VCFa:6674-6730, 7510-7566) gain the flag argument where they mention
     `whnfCoreFast`.
9. **VCF (equality with `CoreFast`):**
   - `CoreFinalAt0` and `CoreFinalSim` structures (VCF:356-390, 742-790): new fields.
   - `coreFinal_at0With` (VCF:494-644): `simp only` clauses for the new functions.
   - `coreFinal_sim` arms: `defeqCore` VCF:3994-4352, `whnfCore` 4353-4751, `defeq`
     5693-5785, `whnfBetaSpine` 5786-5839, plus arms for the new functions.
   - Corollaries at VCF:7050-7070.
10. **`Verify/CoreFastThmBlind.lean`:** `CoreFinalTB` fields and arms (515-800: `defeqCore`
    531/644, `whnfCore` 532/649); new functions.
11. **`Verify/FinalCheck.lean:2260-2700`:** the f55/f60 negative controls unfold
    `whnfCoreFinal`/`defeqCoreFinal` by hand at fixed fuel (for example `hdc8`, `hwc9`, the
    `happ` steps). They need one more rewrite per new branch on the paths they walk (the
    one-sided `tryUnfoldProjApp` test, the stuck-point projection test) and the flag
    argument [estimate].
12. **IxCCAiur statements naming `whnfCoreFinal`:**
    - `IxVM/CompositionalPrim.lean:5352-5548` (14 lines of `*_sound_ext*` wrappers);
    - `IxVM/ClaimVerify.lean` (calls `whnfFinal`; its signature is unchanged);
    - `ConditionalSound.lean:3743-3758` and `PartitionGlue.lean:9406-9421` unfold
      `whnfFinal`/`defeqFinal` on reflexive pairs and sorts, which keep their first arms.

    They should survive, but rebuild them to check [estimate].
13. **`IxCK/Kernel/X86.lean:41-54` `#guard`s** run unmodified `CoreFinal` at `bridgeFuel` =
    128 (`X86/FinalBridge.lean:34`). Re-check them; they are tiny cases [estimate].

### Pins and manifests that rotate on a circuit-core change

Counts below come from grep [measured: `grep -c " IxCK.Kernel.Checker.CoreFinal "` per
manifest].
- `Tests/Fixtures/ixvm-c-closure-manifest.txt` (187 `CoreFinal`, 282 `CoreHelpers`
  constants) with its `pinnedDigest`, `IxCCAiur/IxCCAiur/ClosureManifest.lean:118`
  (`IXVM_C_CLOSURE_MANIFEST_WRITE`).
- `Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt` (same counts) with
  `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.lean:623`
  (`IX_COMPILED_IXVM_E2E_CLOSURE_MANIFEST_WRITE`).
- The circuit identity:
  - `tools/ixvm-c.pin.json`: `root_address`, `program_blake3`, `package_blake3`,
    `inlined_fn_count`, `rom_depth*`; `closure_blake3` likely;
  - `tools/formal-aiur.keys`: the `ixvm-c` and `ixvm-c-pin` lines;
  - `tools/ixvm-c-pgo.json`: chip names and function rows.
- Hard-coded copies of the root and package digests [measured: grep for
  `449cce25…`/`26fee749…`]:
  - `IxCCAiur/IxCCAiur/CertifiedBuild.lean:2245`;
  - `IxCCAiur/IxCCAiur/Translate/PureVerifyBridge.lean:1121-1201`;
  - `IxCCAiur/IxCCAiur/ConcreteArtifactWitness.lean:1046-1050`;
  - `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/NonVacuityWitnesses.lean:153-157`;
  - `Ix/Cli/FormalAiur.lean:221`;
  - `Tests/Fixtures/fri-security/ixvm-c-2p23.json`;
  - `crates/ixvm/src/pin.rs`.
- Not affected [measured, Python over `IxCC/docs/trusted-externs.json`]:
  - the IxCC trusted-externs ledger: neither its `ix-kernel` closure (111 files) nor its
    proof-only closure (457 files) contains `Checker/Core*` or `Verify/Core*`;
  - `check-bytes`, `compile-correct` and `release-05` manifests, which contain no
    `CoreFinal` constant.

The host port rotates a different set (`con-leche-port.md` §6.1, confirmed here):
- trusted-externs `Core.lean`/`CoreC.lean` SHA-256 lines (4013, 4071), and the deleted
  `defeqLoopI_eq_defeqLoopFast` csimp entry (4113);
- the check-bytes manifest (`IxCK/Kernel/Admission/ClosureManifest.lean:35`) and the
  compile-correct manifest (`Ix/Cert/ClosureManifest.lean:27`);
- the `Audit/Roots.lean:675-686` frozen function and csimp counts.

**Order: one rotation.** Land the circuit change, the host port, the budget change and the
annotation removal (0.5 scope; it touches CF:1175-1180, 1266-1272, 1828-1832)
sequentially on one branch. Rotate the IxVM-C pins once at the end.

## 4. Budgets

- **Why the host constants are `@[irreducible]`:**
  - "kept `irreducible` so that the `rfl` knot equations above do not try to evaluate
    them. Proofs that need to peel one iteration use these positivity witnesses instead"
    [read `Verify/Knot.lean:24-32`].
  - `checkFuel` is not irreducible (Core.lean:2112), and `Verify/Cached/StreamThm.lean:119`
    unfolds it by `rfl`.
  - Upstream later made it `@[irreducible, noinline]` (`c26f79316`).
- **One constant for step budgets: yes.**
  - Make the three host loop budgets equal to the circuit's `fastLevelFuel` = 2^62−1.
    Upstream used 2^62 (`b0a170c96`). Both are unboxed scalars, but 2^62−1 is the
    FuelErase constant the IxVM-C pin is built on.
  - Define the constant once in a module both families import (`CoreDefs.lean` or
    `Level.lean`; host `Core` cannot import `Checker/`).
  - The host's loops take no native stack (`Tests/Ix/Kernel/Depth.lean:3-14`), so this costs
    nothing but runaway time. Fuel exhaustion is never an accept (Core.lean:1868-1871).
- **Keep `checkFuel` separate.**
  - It bounds knot recursion, which is native recursion on the host. Upstream's #353 sized
    it to the stack (500000 at 1 GiB, about 1.2 KB a level; `c34ae27d3`); #354 then made it
    unbounded and accepted stack-overflow aborts, exit 134 (`c26f79316`).
  - In ix a batch `ix check kernel` is one process. An abort loses every verdict in the run,
    where today the host reports a named decline.
  - The circuit has no native stack, so a separate host-only bound is a different
    resource, not a second decision [estimate]. Raising it is the owner's call; measure the
    frame size first, as upstream did.
- **What breaks if the three loop constants become 2^62−1:**
  - `Verify/Knot.lean:31-32`: the witness `⟨99999, …⟩` becomes `⟨4611686018427387902, …⟩`.
    Its users (`BinderLoop.lean:545`, `InferLemmas.lean:505`, `BetaSpine.lean:1394`) are
    unaffected.
  - `Tests/Ix/Kernel/Depth.lean:59, 154`: the `delta` 150000 case expects
    `fuel exhausted: defeq loop`. It will be accepted, so flip the expectation (the case
    itself takes no stack per step). This is the one fixture that pins fuel exhaustion as a
    verdict [measured: grep].
  - `forks/ix` `Tests/Ix/Kernel/EntryCaseDefs.lean`: upstream's `proj_lazy_struct` becomes
    an accept (`con-leche-port.md` §10).
  - Manifests: check-bytes (4 fuel constants), compile-correct (2), ixvm-c (5) and
    compiled-ixvm-e2e (5) all list them [measured: grep for `LoopFuel` and `checkFuel`].
    They rotate with section 3's set, plus trusted-externs `Core.lean`.
- **What does not break [estimate]:**
  - `IxVM_A_Refinement`'s `familyFactsCheck 200 … = true` by `decide +kernel`
    (`FamilyAlias/Fixtures/FactsAtCompiledKeys.lean:33,50`; `FactsInAdviceLayout.lean:32-83`)
    pass 200 as the *knot* fuel (`FamilyAlias/Check.lean:171`). The kernel ignores
    `@[irreducible]` and peels a Nat literal in O(1) per iteration (literal to `succ` at the
    major), so the size of the loop constants does not change their cost. They do change
    with the host port's algorithm, which must be rebuilt anyway.
  - `#guard`s are compiled evaluation, and 2^62−1 is a scalar.

## 5. `X86/Checker.lean`

[read]
- **What it is.** Commit `a89e4e41` (2026-12-16), "additive IxCK-x86 track". It contains:
  - an arena-indexed, hash-consed kernel with per-declaration open-addressed memo arrays
    (`X86/Checker.lean:1-28, 36-63`);
  - its own `whnfCore`/`whnf`/`inferType`/`isDefEq` (775-1440);
  - a wire codec (`Wire.lean`) and a C11/pthread harness
    (`tools/ixck-x86/ixck_x86_harness.c`), compiled through `ixcc compile --rc on --opt
    --nat-cells`.
- **`FinalBridge.lean` is separate.** It wraps *unmodified* `CoreFinal`/`checkDeclsTrieFinal`
  as `Nat → Nat` entry points for x86 compilation and benchmarking (`FinalBridge.lean:7-25`).
- **Consumers.**
  - Only `tools/ixck-x86/{ExportEntry,IxckX86LeanBench,DumpIxk1}.lean` and
    `build_and_bench.sh`. Nothing under `Ix/`, `IxCC/`, `IxCCAiur/`, `flake.nix` or the
    manifests imports it [measured: grep; X86 count 0 in every closure manifest].
  - The IxCK library glob builds it (`IxCK/lakefile.lean:71-72`, `.andSubmodules
    IxCK.Kernel`), so its `#guard`s (`X86.lean:31-54`) run in every `lake -d IxCK build`.
  - `fe7a3d74` registers it as `.checker` in `Tests/Ix/Kernel/KernelLayout.lean`.
- **Release accept path:** none.
- **Proofs:** none. There are no theorems in `X86/`; the grep hits are docstrings.
- **Its strategy differs from every other core:**
  - full `whnf` on projection scrutinees (`Checker.lean:818-838`);
  - full `whnfCore` on both sides on entry (1232-1236), then proof irrelevance (1270-1292);
  - same-head argument comparison before unfolding at *any* hint (1315-1330), where Lean
    and the other cores do it only at equal regular hints (TC:1032-1044; Core.lean:1712-1728);
  - full `whnf` of both sides as the fallback (1332-1438).
- **Under "one copy" it is a third, unproven kernel.** The options, for the owner:
  1. exclude it from the release and from the `IxCK.Kernel` glob, marked experimental;
  2. delete `Checker.lean`, `Arena`, `Table` and `Wire`, and keep `FinalBridge.lean`, which
     adds no decision and could host the differential test from section 1;
  3. bring it in scope, which needs the projection fix and a soundness proof.

  It needs no change for this work unless option 3.

## 6. Proof irrelevance ordering

- **Lean v4.34.1:** proof irrelevance runs *after* cheap `whnf_core` (TC:1194-1203). The
  brief says Lean runs it before; at this tag it does not.
- **Upstream `61f4c5ffc` (#333):** a *deliberate deviation*. Its commit text says: "The
  official kernel runs proof irrelevance after the cheap `whnfCore`; here it runs before
  it". The verdict is the same wherever reduction terminates; it is an accept-superset on
  proofs with no normal form (`omega_kloop`).
- **R28 §7 and D11 step 6** say "Lean's order (TC:1236 before `whnf_core`)". That does not
  match the tag. R28's TC line numbers run about 12 to 34 lines off this file throughout,
  so it likely read another revision [estimate].

| Core | Today | To Lean v4.34.1 order | To #333 order |
| :--- | :--- | :--- | :--- |
| Host spec | after full `whnfCore`, gated by `pi` and `!quickPair` (Core.lean:1636-1658) | port: after cheap `whnfCore` and `quickDefEq` (`forks/ix` Core.lean:1953-1958) | move before cheap `whnfCore`; upstream's diff: 6 files, +106/−54 (`DefEqStepInv`, `DefEqBridge`, `DiscC5`, `Deep`, `CoreC`) |
| `CoreFinal`/`CoreFast` | syntactic `.yes` before head normalisation (CF:1828-1832; CFa about 1600), full `propIrrelFinal` after (CF:1037-1041; CFa:811) | after the cheap entry: no move; the syntactic pre-check stays a resource-only deviation, and goes or changes with annotation removal | move `propIrrelFinal` into `defeqFinal` before CF:1836; VCFa `step_defeq`/`step_defeqCore` and VCF arms (about 200 to 400 proof lines [estimate]) |
| X86 | after full `whnfCore` (`Checker.lean:1270-1292`) | needs the cheap mode | — |

Recommendation: keep Lean's order in every core. If the owner wants #333, list it in
`docs/claims.md` as a named resource deviation (AGENTS.md §2, last rule), in every core at
once.

## Not read, or not established

- No build, run or measurement of IxVM-C rows; every circuit cost above is an estimate. The
  measurement that decides between the exact flag and the `hasProj` routing: count
  `whnfCoreFinal` rows by `(cheap, e)` on the IxVM-C benchmark corpus before and after.
- The bodies of `CoreFast` beyond the anchors; `stuckIrrel` host against circuit; `CoreC`'s
  `…R` fast family; the `Cached` simulation proofs.
- Whether `closure_blake3` in `tools/ixvm-c.pin.json` covers host `Core` constants.
- How Ixon/IxCK stores Lean projection functions (assumed `defnInfo` with a `.proj` body
  and `abbrev` hint, as Lean exports them).
- The full text of R25, R26 and R27 beyond the sections cited; DESIGN `CHEAPPROJ` upstream;
  lean4 master (unauthenticated `gh`).
- Whether the f55/f60 controls and the IxCCAiur non-vacuity proofs survive: needs a build.
