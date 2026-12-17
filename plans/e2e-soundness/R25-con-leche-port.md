# R25: the con-leche cheap-projection port against the projection redesign

Inputs: `/home/sam/repos/ix.sb-ixcc-merge/con-leche-port.md` (the "port document", 404 lines), PLAN.md
rev. 3, D6, R10, R11, R14, D8, R22.
Trees, read only, nothing built or run:
- Ix: `/home/sam/repos/ix.e2e-soundness` @ `29e4825e0`. IxCK is unchanged since `ed26ff03`, the port
  document's base: `git log ed26ff03..HEAD` over `Core.lean`, `Cached/CoreC.lean` and
  `Checker/CoreFinal.lean` is empty.
- con-leche: `~/repos/clones/lean/con-leche` @ `e3f386afa`.
- Lean 4: `~/repos/clones/lean/lean4` @ `bf4206a44f`.

Abbreviations: `CL` = con-leche, `TC` = lean4 `src/kernel/type_checker.cpp`.

## 0. Verdict

- **The diagnosis is right.** **The proposed fix is sound and moves IxCK toward Lean.** Commit
  `8afe1815c` changes no rule. In the relation IxCK proves sound, it is neither more permissive than
  before nor more permissive than Lean.
- **The plan around the fix has gaps:**
  - it omits the IxVM-C cores (`Checker/CoreFinal.lean`, `Checker/CoreFast.lean`) and three other
    proof groups;
  - it misreads the β certificate as an IxCK-only feature;
  - its performance gate conflicts with the owner's rule.
- **Upstream HEAD's projection design should not replace D6.** It cannot be lifted out alone. It is
  sound only because of upstream's uniform inductive route, which deleted the modeled route and
  every prover-supplied model (`4b5310049`, `445b9cf4a`, +219k/−97k lines). That route also accepts
  inductive blocks Lean rejects (§2.2).
- **Recommendation:**
  - keep D6 for 0.5;
  - port `8afe1815c` as a separate, fully proved change, in every core that IxVM-C or `ixck` runs;
  - land it after W1's S5 and before W1's proof phase and the rotation (S13);
  - record upstream's uniform route as the worked example of PLAN's "no models" long-term option.

## 1. The port document

### 1.1 Diagnosis (§3-4): correct by reading

- `whnfCoreBody`'s `.proj` arm reduces the scrutinee with full `r.whnf` (`IxCK/Kernel/Core.lean:1163-1164`).
  The same holds in both cached twins (`Cached/CoreC.lean:958-960`, `:1265-1266`).
- `defeqStep` head-normalises with that `whnfCore` on entry (`Core.lean:1634-1635`). The lazy-delta
  continuations re-enter `defeqStep` through `k`, so they do the same.
- The `.proj`/`.proj` arm (`Core.lean:1838-1846`) is reached only when both sides stay stuck.
- When the scrutinee does reach a constructor, as `Complex.mul` does, the projection fires and the
  comparison splits into real and imaginary parts. That is the 19k to 309k node growth in §4.
- IxCK already has KEEPPROJ: a stuck projection returns its input (`Core.lean:1195-1200`; NOTICE,
  upstream task #323). So the remaining gap is exactly CHEAPPROJ.
- The Lean description in §4 matches `TC`:
  - `whnf_core(t, false, true)` at `:1245-1246`;
  - the proj/proj test and `lazy_delta_proj_reduction` at `:1263-1270` and `:1133-1151`;
  - `try_unfold_proj_app` at `:999-1007` and `:1029-1037`;
  - `reduce_proj` with `cheap_proj` at `:436-445`.
- One omission: Lean runs `is_def_eq_proof_irrel` **before** `whnf_core` (`TC:1238`). `8afe1815c`
  runs it after the cheap `whnfCore`. Upstream fixed this order in `61f4c5ffc` (#333).
- Whether the GRH chain then terminates cannot be settled by reading. The document says so itself
  (§4 and §12 Q1).

### 1.2 Is `8afe1815c` more permissive than Lean?

No.

- **No rule changes.** The diffs to `Rules/Rel.lean`, `Rules/Derived.lean` and
  `Semantics/DefEqStep.lean` change comments only. The commit deletes `Expr.quickPair`
  (`CoreDefs.lean`). Every new step is a chain of existing `Red` and `DefEq` rules (DESIGN.md,
  CHEAPPROJ, "Proofs").
- **The structure is Lean's.** `defeqBody` (`CL 8afe1815c Core.lean:1808-1830`) runs `quickDefEq`,
  then `propIrrel`, then `lazyDeltaReduction`, then `defeqProjPair`, then the full `whnfCore` and a
  restart, then `defeqStuck`.
- **A failed proj/proj test falls through to the full `whnfCore`**, as Lean's `if (…) return true`
  does (`TC:1268-1270`). It does not return `false`.
- **`lazyDeltaProjReduction` (`:1696-1710`) mirrors `TC:1133-1151` case for case.**
- **The "remaining differences" in DESIGN.md CHEAPPROJ cost time only, or are stricter:**
  - the separate cheap memo;
  - skipping the full `whnfCore` when no side is headed by a projection;
  - the verified-mode `projCertAt`;
  - no `cheap_rec`, `m_eager_reduce` or `failed_before`.
- **Strategy differences can change verdicts only where one checker runs out of fuel.** Before the
  port, IxCK was further from Lean's strategy than after it.
- **Upstream later changes in this area:**
  - `5a45beb0d` (#633, lazy comparison of applied projections, lean4#16613, a deliberate departure
    from Lean);
  - reverted by `5a851da56` (#637). The DESIGN rationale: "a departure from official's order here
    needs evidence from evaluation-heavy input".
  - Net: upstream HEAD keeps `8afe1815c`'s design.
  - `61f4c5ffc` (#333) moves proof irrelevance before any head normalisation, which matches Lean
    more closely. Port it together with this change.

### 1.3 Errors in the document

- **E1 (§5): wrong claim about the β certificate.** The document says "Upstream at `8afe1815c`
  reduces β without [the β certificate]". That is false:
  - `8afe1815c`'s `whnfCoreBody` has the certificate: `betaGateFires`, otherwise `inferIO` plus
    `defeq` (`CL 8afe1815c Core.lean:1035-1060`);
  - so do `projCertAt`, `projLitToCtor`, the `pw` check in `quickDefEq`, and `boolTrueShortcut`;
  - upstream removed the β certificate later, in the #339, #340 and #342 series (2026-10-11 to 12).
  - This makes the port easier than the document says. The IxCK-only items are:
    - the moded `Expr md`;
    - the `…R` twins and their factor theorems;
    - `ProjTable.off`;
    - the cores below.
- **E2 (§6, §7, §8): missing cores.** The IxVM-C cores and their proofs are not mentioned anywhere:
  - code: `Checker/CoreFinal.lean` (`whnfCoreFinal` `:1151`, `.proj` arm `:1233-1290`, which also runs
    full `whnfFinal` on the scrutinee) and `Checker/CoreFast.lean` (`whnfCoreFastP` `:926`,
    `defeqCoreFastP` `:797`);
  - proofs: `Verify/CoreFinal.lean` (7,213 lines), `Verify/CoreFast.lean` (7,566),
    `Verify/CoreFastThmBlind.lean` (2,397) and `Verify/FinalCheck.lean`.
  - These proofs go **directly to `Rules`** (`Verify/CoreFast.lean` header), so a Tier-1 port leaves
    them green but **unchanged**.
  - Result: `ix check kernel` would accept the GRH declaration and IxVM-C would still exhaust fuel on
    it. That is a verdict split between two shipped checkers (PLAN rule 3).
- **E3 (§7.2): missing proof files.** The table omits:
  - `Checker/Silent.lean:184` (it runs `whnfCoreBody`) with `Verify/Silent.lean` (2,225 lines);
  - `Verify/Rename/Core4.lean`, `Core6.lean`, `Core7.lean`;
  - `Verify/Denote/StrLit.lean` and `Cached/ExprNodes.lean`.
  - Host consumers it also omits: `Ix/IxVM/{Model,PwHints,PwCheck}.lean`,
    `Tests/Ix/Kernel/{TierInd,LevelSharing}.lean` and `IxCC/IxCCTests/Grounding/Oracle.lean`.
- **E4 (§6): the IxVM-A risk is probably overstated.** No file under `IxVM_A/` or
  `IxVM_A_Refinement/` names `whnfCore`, `defeqStep` or `defeqLoop` (grep). I did not trace any
  indirect dependency.
- **E5 (§1 item 3, §8.6): byte-identical `.ixe` is not a soundness criterion.** The document concedes
  that binder data may legitimately change. Identity neither proves nor disproves correctness. Use
  it only as a change detector, with every difference explained.
- **E6 (§8.7): the performance gate is too loose.** "Not beyond upstream's measured few percent"
  conflicts with the owner's rule that IxVM-C may not get slower (PLAN §3). Upstream measured +4.8 %
  instructions on Init, mostly from the separate cheap memo (CHEAPPROJ, "Measured").
- **E7 (§7.3, §2): the run instructions do not fit this machine.** They assume a 991 GiB machine and
  full parallelism. The production reproduction (332 GB) cannot run under PLAN's 30 GB cgroup cap.
  The 25 GB diagnostic run barely fits.
- **E8 (§9): `f04a8a52e` (#669) needs a version check before it is a candidate.** It follows lean4
  *master* (lean4#16595, #17106). Before porting it, check it against the Lean version Ix targets,
  or it may be more permissive than that version.

### 1.4 Is the procedure safe?

- **§7.1, definitions first with stubbed proofs, is acceptable as an experiment only:**
  - on a throwaway branch;
  - the binary and `.ixe` files it produces are never used as evidence;
  - nothing is merged while a `PORT-STUB` remains.
- **The conflict rule in §5 is right:** "when unsure keep the check".
- **§7.2 is realistic for the upstream-shaped files** (DiscC5, DefEqStepInv, DefEqBridge, PairM,
  Fueled, KnotC).
- **It underestimates the rest:**
  - the `…R` and `…Fast` loops need new factor theorems for a restructured defeq of two loops plus
    pieces, where today there is one step;
  - Silent and Rename need repair;
  - CoreFinal and CoreFast need a second, independent port with per-clause soundness to `Rules`
    (E2), and their own circuit-cost measurement.

## 2. Interaction with D6

### 2.1 (a) What upstream removed

Each removal is on upstream master; the reason is quoted from upstream.

| Subsystem IxCK keeps | Removed by | Upstream's reason |
|---|---|---|
| Modeled route (`checkModeled`, `ModeledF`/`ModeledC`), in-process modeller `Frontend/InModel*`, `Frontend/ProjRec.lean`, projection functions typed from the model, eta and unit-like caps from model theorems | DELMOD `4b5310049` (2026-09-26, 137 files, −31,955 lines), after FLIP (#315); merged to master by `445b9cf4a` | Charter item 1: "Every inductive block goes through one uniform installer and one proof" (DESIGN.md:79373). DESIGN.md:243-246: "the `_model` machinery, the `ProjRec` rewrite … do not [hold]" |
| Projection-function η certificates, `recSlotsAll` | `dc17e705c` (#342) | "no installed family has projection-function slots with a field … so the path never ran" |
| `CapsOk`, `EtaLaw`; η read from caps | `5066c2775` (#515) | structure η reads the projection table |
| `ProjTable.off`, `projInfo` constants | `6b3ce8dfb` (#362) | "the projection tables leave the constants; no carrier offset" |
| Reserved projection-name shape | `8e166ca53` (#363) | "Since #362 nothing is filed under any name shape" |
| Annotation pass, `BinderMeta`, β certificate | #342 series (`a1b4621d9`, `d0a8b35a4`), #339 and #340 | β soundness moved into a restricted model |

**Caution for D6.** D6's "unnameable" argument (D6 §2.4; R14) relies on IxCK's
`keyIsProjFnShapeFO` reservation, the reservation upstream deleted in #363. Keep it in IxCK.

### 2.2 (b) How upstream HEAD handles projections

- **`.proj` is native on every member with one constructor and no indices,** recursive, mutual and
  nested members included. The tables come from `checkBlockTables` (`Kernel/Inductives/BlockTail.lean:100`);
  the PROJREJ record says so.
- **The Prop guard runs at each use, as Lean's** (`Core.lean:1171-1195`, `projGuardSort` and
  `checkProjGuard`).
- **An indexed one-constructor family is declined.** This is the only point where it is stricter
  than Lean.
- **Eta is Lean's predicate:**
  - `eta := nIdx == 0 && !isRec && hasEta` (`BlockInstall.lean:71-75`);
  - `blockIsRec` is Lean's syntactic `is_rec` (`:102-103`);
  - rationale (`:66-69`): "Granting η at a recursive structure-like is sound in the model but not in
    practice … official's `!is_rec` is load-bearing".
- **Soundness rests on a canonical model, not on advice:**
  - each block is the least fixed tuple of its operator (`closed_of_acc`, `SetModel/Access.lean`);
  - every stored table satisfies `TowerTableLaw` (`Model/Env/Laws.lean:488`): carriers store their
    fields;
  - the main theorems are in `MainTheorem.lean:47-209`.
- **That route accepts more than Lean.** `Kernel/Inductives/Positivity.lean:234-241`, charter
  item 8: a container reached only after `whnf` is accepted where Lean rejects
  (`corner_nestpos_redex_bad`). This violates Ix rule 4.

### 2.3 (c) Adopt upstream HEAD instead of D6?

**No; partly.**

- **What would be simpler.** Upstream's design is simpler and closer to Lean than D6:
  - no projection functions;
  - no elaboration;
  - `eta/control-iLone` is accepted;
  - Prop and `Sort u` nested structures project at each use.
- **Why it cannot be adopted alone:**
  - it holds only for canonical carriers;
  - with Ix's prover-supplied models, a table semantics without parameters is unsound (R14 §2's
    repaired counterexample; D6 §4.2);
  - so adopting it means replacing IxCK's modeled route, IxVM-C's channel 7, D8's S3 and the
    admissibility machinery with upstream's uniform route;
  - that route was a 1,969-commit branch, and upstream has since restructured `Expr`, the model and
    the knot;
  - IxCK is 736 files and 392k lines, upstream 712 files and 275k lines;
  - it would also import upstream's accept-supersets, which need reject-only checks.
- **Cost on IxVM-C:** unmeasured. D9 guesses "no models" is cheaper per block, with low confidence.
- **What can be taken now:**
  - the PROJREJ reject/decline split;
  - Lean's syntactic `is_rec` (`blockIsRec`), if O6's alternative (keep eta on non-recursive mutual
    members through the model's eta theorem) is ever chosen;
  - upstream's uniform route as the concrete realisation of PLAN's "No models (metatheorem)" column,
    including its proofs.

### 2.4 Do the port and D6 conflict?

- **No semantic conflict.** D6 changes annotation's `.proj` arm and the modeled installs. The port
  changes `whnfCore` and defeq.
- **Overlap:**
  - the same core files and pins;
  - the same proof files: `Verify/InferLemmas`, `Deep`, `Cached/DiscC4`/`DiscC5` and `KnotC` hold
    both the annotation and the whnf and defeq lemmas;
  - D6 step 6 deletes `stuckIrrel` eta branches that the port's `defeqStuck` calls.
- **Gap of D6 plus the port.** D6's projection-function applications are recursor redexes, whose
  major goes through full `whnf`. So `.proj` on a modeled structure loses the cheap path, and the
  GRH class of blow-up can recur there.
  - Optional fix: treat a projection-function head as `.proj` in `reduceProjCore`,
    `tryUnfoldProjApp` and `defeqProjPair`. It is Lean-faithful through D6's bijection, but needs
    proofs.

## 3. The failing input

| Option | `Data.heightLe_inv_ratio` |
|---|---|
| D6 with the R14 and R22 fixes | **Still rejected.** The path uses native structures (`Complex`, the norm instances). D6 changes neither those nor defeq strategy. I could not check the export for a nested or mutual structure on the path |
| Port `8afe1815c` in Core and Cached only | Likely accepted by `ix check kernel` and the annotator; unproved until §7.1 runs. Still rejected in IxVM-C (E2) |
| Port also in CoreFinal and CoreFast | Likely accepted by both checkers. Cost unmeasured |
| Upstream HEAD's projection design | Unaffected by its nested and mutual parts. Only its CHEAPPROJ part, which is the port, matters |

## 4. Order and branch

- **The two pieces of work are independent of each other.**
  - D6 (W1 S4 and S5) is soundness work and has priority (PLAN rules 2 and 4).
  - The port is a completeness fix.
- **The executed port belongs in M2; its proofs must be complete before M3.**
  - PLAN's "prove first, rotate last" freezes kernel code once before M3.
  - A later port would redo M3 proofs and need a second rotation.
- **Sequence:**
  1. Now: run the §7.1 experiment on a throwaway branch cut from `sb/e2e-soundness`. IxCK is
     identical to `ed26ff03` there.
  2. Land W1 S1 to S5.
  3. Rebase the port over S5, with full proofs, including CoreFinal and CoreFast, and their cost
     measured against the owner's rule.
  4. Then M3 and the single rotation.
- **Not on `sb/ixcc-unify`.**
  - It does not touch IxCK: zero IxCK diff from the merge base `fe7a3d74f`.
  - Kernel changes there would add a third rotation of the trust ledger and pins, which unify
    already edits in `7a34b9e45`.

## 5. Not settled by reading

- Whether the port alone makes the GRH declaration check.
- Whether any modeled structure lies on its path.
- The CHEAPPROJ cost in CoreFinal and CoreFast, and its circuit size.
- Any indirect dependency of IxVM-A on Core's defeq algorithm.
- Whether `f04a8a52e` matches the Lean version Ix targets.
