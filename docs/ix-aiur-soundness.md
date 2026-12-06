# Ix → Aiur Bidirectional Soundness Audit & Remediation (`gb/ix-aiur-soundness`)

> **Branch:** `gb/ix-aiur-soundness` (branched off `jcb/ixcc` @ `57baa8ce6`)  
> **Goal:** Close every backward-soundness, forward-simulation (completeness), non-vacuity, and composition-seam gap across the full 8-square **Ix Kernel ↔ Formal Aiur / MultiStark** commutation diagram, under strict Lean 4 axiom hygiene (`[propext, Classical.choice, Quot.sound]` only, zero `sorry`/`admit`/`native_decide`/`bv_decide`, `warningAsError = true`).

---

## 1. Executive Summary & Live Progress

An 8-square audit of `jcb/ixcc` @ `57baa8ce6` (74 Critical/High/Medium findings independently cross-examined: **52 confirmed, 13 downgraded, 9 nuanced, 0 refuted**) established that while baseline axiom hygiene was clean and substantial proof infrastructure existed, the end-to-end diagram did **not** validly compose in either direction due to three structural classes of defects:

1. **Missing or broken forward simulation** ($f(a) \Downarrow_{\text{Ix}} b \implies \llbracket f \rrbracket(\llbracket a \rrbracket) \Downarrow_{\text{Aiur}} \llbracket b \rrbracket$): backward simulation alone is vacuously satisfied by a compiler that traps or diverges on every input.
2. **Provably vacuous (`→ False`) published proof families:** unsatisfiable hypotheses silently vacated fused `IxVMCertChain` headlines (`S5-03`, `S5-04`), `PartialEvalProof` (`S5-07`), `BigNatChainBridge.typed_entry_backward_sound_bound` (`S5-08`), `BoundSound.body_spec_of_front_fir_*` (`S2-2`), and `PureVerifyBridge`'s `hStatic55` under any `bindSlope ≥ 1` (`S8-04`).
3. **Live compiler/verifier soundness bugs & broken composition seams:** default `constFold` miscompiling unbounded `Shape.nat` (`S3-1`), `PolyFunSpecialize.trapConstCtorCaseArms` trapping live arms (`S3-2`), `Main.lean` auto-loading unauthenticated `.ixe` §7 `CircuitMeta` under `--certified-build` (`S8-02`), missing K-lane row weighting in in-circuit STARK verifiers and Rust `WideOuter` (`S7-01`, `S7-02`), `FieldLower` miscompiling `a ≤ b` as `a == b` (`S5-05`), uncomposed `IxCCGrounding` (`S1-01`), and `BigBoundHookBelow` accepted by zero downstream `IxVMCertChain` theorems (`S5-02`/`S8-03`).

### 8-Square Commutation Diagram & Branch Status

```mermaid
flowchart LR
  IX["Ix Kernel\n(DefEq / Denotes)"]
  SRC["IxCC.Src\n(Src.run)"]
  FIR0["IxCC.Fir P0\n(Fir.evalCall)"]
  FIR4["IxCC.Fir P4\n(Post-FirChain)"]
  AIUR0["Aiur Source\n(Generic.EvalFn)"]
  AIUR1["Aiur Linked\n(ParamsEntry + 23 Bindings)"]
  CORE["Aiur Core / Circuit\n(Prepared -> Core)"]
  OPT["Aiur Optimized\n(Depth -> Grouping -> MultiStark)"]

  IX -- "Sq 1: DONE (7648a23c6)" --> SRC
  SRC -- "Sq 2: DONE (77b873933)" --> FIR0
  FIR0 -- "Sq 3: DONE (77b873933)" --> FIR4
  FIR4 -- "Sq 4: DONE (6e2a4ca51, 8302c2819)" --> AIUR0
  AIUR0 -- "Sq 5: DONE (ed70c0252)" --> AIUR1
  AIUR1 -- "Sq 6: DONE (51ea5cef6)" --> CORE
  CORE -- "Sq 7: DONE (220c34c58)" --> OPT
  IX <-->|"Sq 8: DONE (BidirectionalClaim + IxVM-C)"| OPT
```

| Square | Layer Transition | Status on `gb/ix-aiur-soundness` | Commits / Notes |
| :---: | --- | :---: | --- |
| **Sq 1** | `Ix Kernel ↔ IxCC.Src` (`S1-01`..`S1-12`) | **DONE** | [`7648a23c6`](../IxCCAiur/IxCCAiur/GroundCompose.lean) + live CD3 run (`3,705` `sat` theorems) |
| **Sq 2** | `IxCC.Src ↔ IxCC.Fir` (`S2-1`..`S2-8`) | **DONE** | [`7648a23c6`](../IxCC/IxCC/Recheck/Proof/GuessBridge.lean), [`77b873933`](../IxCC/IxCC/Recheck/Proof/ClockedFront.lean) |
| **Sq 3** | `Fir P0 ↔ Fir P4` (`FirChain`, `PtrEq`, `Guess`, folds: `S3-1`..`S3-10`) | **DONE** | [`77b873933`](../IxCCAiur/IxCCAiur/FirPassCompose.lean) |
| **Sq 4** | `Fir ↔ Aiur Source` (`TypedLower`, `BigNatLower`, `TypedForward`, `BigNatForward`: `S4-01`..`S4-07`, `S5-03`) | **DONE** | [`6e2a4ca51`](../IxCCAiur/IxCCAiur/BigNatClaim.lean), [`8302c2819`](../IxCCAiur/IxCCAiur/BigNatForward.lean) (`TypedForward`, `BigNatForward`, `WordSim`, `BigNatWordBackward`, `Sq4Bridge`, `Audit` §17) |
| **Sq 5** | `LinkPasses`, `CertifiedBindings23`, `InlineFuse`, `PartialEval`, `FieldLower`, `BoundSound` (`S5-01`..`S5-16`) | **DONE** | [`ed70c0252`](../IxCCAiur/IxCCAiur/Sq5Forward.lean) (`BigBoundHookBelow`, `ix_to_aiur_forward_sq1_to_sq5`, `Audit` §18) |
| **Sq 6** | `Aiur.Modules.prepare ↔ Aiur.Core` (`S6-01`..`S6-06`, `S7-04`) | **DONE** | [`51ea5cef6`](../IxCCAiur/IxCCAiur/Sq6Bridge.lean) (`ExactEvalFn`, `WidthBridge`, `Represents`/`HeapCells`, `ix_to_aiur_forward_sq1_to_sq6_*`, `Aiur/Audit` + `IxCCAiur/Audit` §19) |
| **Sq 7** | `Aiur.Optimized ↔ Physical/Depth/Grouping/MultiStark` (`S7-01`..`S7-11`) | **DONE** | [`220c34c58`](../IxCCAiur/IxCCAiur/Sq7Bridge.lean) (K-lane weighting fixes in MultiStark/Compression/Rust `WideOuter`, `Depth`/`Grouping`/`MultiStark` forward completeness, `MultiStarkBridgeExt`, `ExportCodec`, `SplitBridge`, `Sq7Bridge`, `Audit` §20) |
| **Sq 8** | End-to-End Composition, Bidirectional Claim & IxVM-C Closure (`S8-01`..`S8-08`) | **DONE** | [`BidirectionalClaim`](../IxCCAiur/IxCCAiur/BidirectionalClaim.lean), [`GroundedClaim`](../IxCCAiur/IxCCAiur/GroundedClaim.lean), [`Sq8FibCert`](../IxCCAiur/IxCCAiur/Sq8FibCert.lean), [`Sq8PartitionCoherence`](../IxCCAiur/IxCCAiur/Sq8PartitionCoherence.lean), [`Sq8IxVMCert`](../IxCCAiur/IxCCAiur/Sq8IxVMCert.lean), 23-binding allowlist + `--certified-general` + `.ixa.pin.json` `rowCap` pin, 3-disjunct collision-only `no-False`, per-module `#print axioms` fences + [`CompiledIxVMClosureManifest`](../IxCCAiur/Compression/Refine/H3/CompiledIxVMClosureManifest.lean) / [`ClosureManifest`](../IxCCAiur/IxCCAiur/ClosureManifest.lean) (`A ≤ 2`) |

---

## 2. Semantic Foundations & Design Notes

### 2.1 Predicative / Relational Partial Semantics
Because Ix/Lean evaluation, `IxCC.Src`, `IxCC.Fir`, and Formal Aiur are **partial** (expressions may diverge, hit fuel/clock limits, or trap on invalid operations), the models are formulated **relationally / predicatively** rather than as total functions `Expr → Val`:
- **Ix Kernel (`IxCCGrounding` / `Models`):** `DefEq` and `SetModel.Denotes e X` are inductive / relational predicates over the ZFC set model (`Ix.Kernel.VSet.OmegaUniverses`), with soundness proved against any admissible model.
- **`IxCC.Src` and `IxCC.Fir`:** Fuel-/clock-indexed partial evaluators (`Src.run p k f args : Except Err Val`, `Fir.evalCall P k f args : Except Err Val`) with monotonicity in clock `k` — an `.ok v` result witnesses a finite terminating derivation, whereas `.error .outOfFuel` or `.error .trap` is explicitly **not** a value.
- **Formal Aiur Source (`Aiur.Generic.SourceSemantics.EvalFn`):** An **inductive** big-step evaluation relation `EvalFn world fn args heap result heap'` (and depth-bounded `EvalFnN world d ...`). A non-terminating or trapping Aiur expression simply has **no** derivation.
- **Aiur Circuits (`Circuit.System.checkMemo` / `Grouping.Plan.checkMemo`):** Decidable trace-acceptance predicates over weighted trace rows and a ROM.

### 2.2 Backward Simulation, Forward Simulation, Traps, and Non-Vacuity
**Traps and divergences are NOT values** — values are concrete (literals, constructors, words, tuples, ROM-backed pointers). This creates a critical asymmetry between the two directions of a commutation square:

- **Backward simulation (ZK soundness):**
  $$\llbracket f \rrbracket(\llbracket a \rrbracket) \Downarrow_{\text{target}} \llbracket b \rrbracket \implies f(a) \Downarrow_{\text{source}} b$$
  Because a trapping or diverging compiled program *never* produces a concrete target value $\llbracket b \rrbracket$, a compiler that **maps every expression to `.trap` or an infinite loop vacuously satisfies backward simulation!**
- **Forward simulation (completeness / semantic preservation):**
  $$f(a) \Downarrow_{\text{source}} b \;\land\; \text{InDomain}(f, a) \;\land\; \text{WithinBudget}(f, a) \implies \llbracket f \rrbracket(\llbracket a \rrbracket) \Downarrow_{\text{target}} \llbracket b \rrbracket$$
  Forward simulation rules out trivial trapping/diverging compilers, **subject to genuine semantic boundaries**:
  1. Call-by-name (`DefEq`) vs. call-by-value (`Src.run`): forward simulation holds on a **total CBV computable fragment** (`IxCCGrounding.Forward`).
  2. Finite resource/domain ceilings: `FuelErase` requires `noFuelZeroHit`; `TypedLower`/`BigNatLower` require `overflowFree` + `noNarrowingCoerceBig` (or limb entrypoints for `≥ 2^56`); Aiur `Depth` requires derivation height and logical trace rows within the field-characteristic ceiling (§3 below).
- **Compile-time non-vacuity witnesses:** To prevent `False → ...` vacuities like `S5-03`, `S5-04`, `S5-07`, `S5-08`, and `S2-2`, every major bridge and forward theorem on this branch is paired with a closed concrete `example`/`theorem` inhabiting its hypotheses on a real compiled `Generic.Source Goldilocks.F` program.

---

## 3. Fundamental Soundness & Completeness Limit: Cycles, Cycle Busting, and the Multi-Field Row Ceiling

A core theoretical distinction separates **Aiur's inductive source semantics** from **what a STARK + LogUp circuit can soundly prove**.

### 3.1 Why Cycles Break Circuit Soundness
- **Aiur source semantics (`Generic.SourceSemantics.EvalFn`)** is defined **inductively**: every derivation is a **finite, acyclic tree**. A non-terminating expression (`fn loop(x) { loop(x) }`) has no `EvalFn` derivation.
- **STARK + LogUp circuits (`Circuit.System.checkMemo`)**, however, enforce only (1) local polynomial gate constraints on each row and (2) global multiset balance between sends and receives (`∑ mult(send) = ∑ mult(receive)`).
- Without cycle busting, **any syntactic cycle in the chip call graph** (including *every* recursive function, even terminating ones!) allows a cheating prover to fabricate a **phantom self-supporting cycle**: e.g., a row for `loop(0) = 42` with provide multiplicity `2` pays once for its own self-call and once for the public claim, forging arbitrary outputs while satisfying every polynomial constraint and LogUp lookup ([`Aiur/Aiur/Optimized/Depth/Basic.lean`](../Aiur/Aiur/Optimized/Depth/Basic.lean#L6-L9)).

### 3.2 How Aiur's Two-Tier Cycle-Busting Mechanism Works

#### Tier 1 — Ranked SCCs + Field Depth Words (`Aiur.Optimized.Depth`)
1. **Ranked SCC partition ([`Classify.lean`](../Aiur/Aiur/Optimized/Depth/Classify.lean#L45-L92)):** An untrusted planner runs Tarjan's SCC algorithm on the chip call graph and assigns every chip a `rank : Nat` so that every cross-SCC call goes to a **strictly lower** rank (`rank(callee) < rank(caller)`). This immediately forbids cross-SCC cycles; every cycle must stay within a single recursive SCC. (`Depth.Certified` / `Facts` in [`Rule.lean`](../Aiur/Aiur/Optimized/Depth/Rule.lean#L35-L78) re-checks every rank and slot rule in Lean.)
2. **Depth word + 4 slot kinds ([`Basic.lean`](../Aiur/Aiur/Optimized/Depth/Basic.lean#L42-L57), [`Basic.lean`](../Aiur/Aiur/Optimized/Depth/Basic.lean#L121-L136)):** Every recursive chip appends one extra `Field` wire `d` to its received message `(args..., d) ↦ result`. Each call slot is compiled as:
   - **`plain`**: non-recursive callee or fixed table (no depth word).
   - **`external`**: recursive callee in a strictly lower-ranked SCC (1 free witness column for `d_callee`).
   - **`exact`** (zero overhead!): same SCC, at most one intra-SCC call fires per row (e.g. linear/tail recursion or disjoint `match` arms); demands `d - 1` directly (**0 extra columns, 0 lookups**).
   - **`gap`** (branching recursion): same SCC with multiple sibling recursive calls of potentially different subtree heights; demands `d - 1 - gap`, where `gap` is written in Horner form over fresh limb columns (default `[16, 8]` ⇒ `cfg.bits = 24`) each range-checked via a fixed lookup table `Depth::range{w}` proving $\text{limb}_i \in [0, 2^{w_i})$.
   Every intra-SCC edge therefore satisfies:
   $$d_{\text{caller}} - d_{\text{callee}} = (\Delta_e : F), \qquad \Delta_e = 1 + \text{gap}_e \in \bigl[1,\; 2^{\text{cfg.bits}}\bigr]$$
3. **Algebraic acyclicity proof ([`Soundness.lean`](../Aiur/Aiur/Optimized/Depth/Soundness.lean#L353-L375)):** Around any directed cycle of length $L \le N$ ($N = \text{rows.length}$ logical rows), rank cannot increase so all edges are intra-SCC, and telescoping gives:
   $$\Bigl(\sum_{e \in \text{cycle}} \Delta_e \;:\; F\Bigr) = \sum_{(u,v)} \bigl(d(u) - d(v)\bigr) = 0 \quad \text{in } F, \qquad 0 < L \le \sum_{e \in \text{cycle}} \Delta_e \le N \cdot 2^{\text{cfg.bits}}$$
   As long as no positive integer up to $N \cdot 2^{\text{cfg.bits}}$ vanishes in $F$, this is a contradiction (`Depth.acyclic`), unwinding the memo graph into a finite derivation tree of height $\le \text{rows.length}$ and erasing depth words back to the source system (`Depth.derives_erase_bounded`).

#### Tier 2 — Zero-Overhead Exempt SCCs ([`Structural.lean`](../Aiur/Aiur/Optimized/Depth/Structural.lean#L4-L27), [`StructuralEndToEnd.lean`](../Aiur/Aiur/Optimized/Depth/StructuralEndToEnd.lean#L12-L41))
SCCs statically certified by `Depth.Structural.check` pay **zero depth-word columns** and stay `plain`:
- **Structural recursion:** Every intra-SCC call passes a proper sub-part (tuple/constructor projection or `load`) of a designated parameter. Because entry arguments are pointer-free and pointers only come from `store` (finite store provenance), no reachable call can touch a cyclic pointer graph (`Prepared.structural_memo_sound`). **These SCCs do NOT hit the mod-$p$ depth-wraparound limit.**
- **Countdown recursion:** Every intra-SCC call moves a designated field parameter by a literal constant in `1..256` (`maxStep := 256`) in a consistent direction; the parameter acts as its own implicit depth word (subject to $N \cdot 256 < \operatorname{ringChar}(F)$).

### 3.3 Generic Finite-Field Soundness Ceiling (Not Goldilocks-Only!)
Aiur's core soundness theorems — `Depth.acyclic` ([`Soundness.lean`](../Aiur/Aiur/Optimized/Depth/Soundness.lean#L10-L25)), `Prepared.depth_native_heap_sound` ([`EndToEnd.lean`](../Aiur/Aiur/Optimized/Depth/EndToEnd.lean#L23-L35)), and `Depth.plan_checkMemo_sound` / `Prepared.depth_grouped_activated_heap_sound_certified_bounded` ([`Grouped.lean`](../Aiur/Aiur/Optimized/Depth/Grouped.lean#L38-L61), [`Grouped.lean`](../Aiur/Aiur/Optimized/Depth/Grouped.lean#L157-L182)) — are **completely generic over any `[Field F] [DecidableEq F]`**, row bound `N`, and gap width `cfg.bits` via:

```lean
(bound : rows.length ≤ N)
(characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
```

Circuit soundness against phantom cycles holds **if and only if** the cycle sum cannot wrap around modulo the **prime characteristic** $p = \operatorname{ringChar}(F)$:

$$N_{\text{logical}} \cdot 2^{\text{cfg.bits}} \;<\; p = \operatorname{ringChar}(F)$$

| Field $F$ | Prime characteristic $p = \operatorname{ringChar}(F)$ | Ceiling at `cfg.bits = 24` | Notes |
| --- | --- | --- | --- |
| **BabyBear** ($\mathbb{F}_p$) | $2^{31} - 2^{27} + 1 \approx 2.01 \times 10^9$ | $N \le 119$ rows | Too tight at `bits = 24`; needs smaller `cfg.bits` (e.g., `bits = 8` ⇒ $N \le 7.86 \times 10^6 \approx 2^{22.9}$) or multi-limb depth counters |
| **Goldilocks** ($\mathbb{F}_p$) | $2^{64} - 2^{32} + 1$ | **$N \le 2^{39}$ rows** | Default deployed specialization (`Depth.goldilocks_bound`, [`Grouped.lean`](../Aiur/Aiur/Optimized/Depth/Grouped.lean#L64-L68)); $2^{39} \cdot 2^{24} = 2^{63} < p$ |
| **BN254 / BLS12-381** | $\approx 2^{254}$ / $2^{255}$ | $N < 2^{230}$ | Effectively unreachable in practice |
| **Extension field $\mathbb{F}_{p^e}$** | Still **$p$** (NOT $p^e$) | Same as base field $\mathbb{F}_p$ | Natural-number sums $(n : F)$ live in the prime subfield $\mathbb{F}_p$, so extensions do not raise the ceiling |
| **Characteristic $0$** | $0$ (no wraparound) | Unbounded $N$ | $(n : F) \neq 0$ for every $n > 0$ |

> **Why K-lane horizontal vectorization weighting is critical (`S7-01`, `S7-02`):**  
> A horizontally vectorized chip with $K$ logical lanes per physical row packs $K \cdot R_{\text{phys}}$ **logical** rows into $R_{\text{phys}}$ physical rows. Above the ceiling ($N_{\text{logical}} \cdot 2^{\text{cfg.bits}} \ge p$, e.g. $N_{\text{logical}} \ge 2^{40}$ over Goldilocks at `bits = 24`), a prover can choose valid $\Delta_e \in [1, 2^{24}]$ summing to **exactly $p$**, forming a constraint-satisfying mod-$p$ phantom cycle that forges arbitrary outputs. Verifiers **must** bound $\sum_i K_i \cdot R_{\text{phys},i} \le 2^{39}$, never unweighted physical rows.

---

## 4. Completed Work on This Branch (Squares 1–8)

### 4.1 Square 1 (`Ix Kernel ↔ IxCC.Src`, `S1-01`..`S1-12` — Commit `7648a23c6`)
- **`IxCC/IxCCGrounding/Forward.lean`** (`S1-02`): Proved forward simulation (`Ix DefEq → Src.run`) on the total CBV computable fragment via backward grounding + termination witness + model faithfulness (`Ix.Kernel.VSet.OmegaUniverses`).
- **`IxCC/IxCCGrounding/CsimpQuot.lean`** (`S1-08`..`S1-12`): Soundness/grounding coverage for `.csimp` / `Quot.lift` / `opaqueByValue` filtering and canonical relevance checks.
- **`IxCC/IxCCCorrect/GroundExt.lean`** (`S1-07`): Completed `RootCheckExt` grounding for extended first-order types (`Word`, `Option`, `Prod`, `List`, `ByteArray`).
- **`IxCCAiur/IxCCAiur/GroundCompose.lean`** (`S1-01`, `S1-05`, `S1-06`): Composed `IxCCGrounding` + `IxCCCorrect` directly into `IxCCAiur` (`SameDenotation` + `VSet` variants, `Progress.ReturnsCanon`, `Driver.frontCertified_spec`), plus end-to-end grounded forward simulation `grounded_src_to_fir_forward_nat`.
- **Live CD3 Verification (`S1-03`, `S1-04`):** Fixed `CheckAll.lean.in` / `CheckSlice.lean` to use `frontDriverCertifiedOfFiles`, updated `RootUse.lean.in` and `runall.sh`, and ran the full live CD3 verification (`3,705` `sat` theorems, `IxccAll.cd3RootAgreement`, `h10_ixvmC_sound_instantiated`, `agrees=true`, `root_arity_9=true`, `front_ctors_ok=true`, `translator_binding_ok=true`).

### 4.2 Square 2 (`IxCC.Src ↔ IxCC.Fir`, `S2-1`..`S2-8` — Commits `7648a23c6`, `77b873933`)
- **`IxCC/IxCC/Recheck/Proof/FrontSound.lean`** (`S2-1`): Proved forward & backward semantic preservation for `Recheck.front` (`lazify` + `Src.Table.ofCert`).
- **`IxCC/IxCC/Recheck/Proof/ClockedFront.lean`** (`S2-2`, `S2-3`, `S2-4`, `S2-5`):
  - `front_fir_structured_forward_vr` retaining `Fir.Proof.VR` + `vr_obsV_injective`, eliminating the `BoundSound.body_spec_of_front_fir_*` vacuity (`S2-2`).
  - Explicit clock-tracked forward simulation (`front_fir_structured_forward_clocked`) covering internal functions as well as roots (`S2-3`).
  - Strengthened structured observation equality avoiding `.erased`-field / unboxed-wrapper collapse (`S2-4`) and discharged the stuck-source disjunct in `front_fir_structured_backward` (`S2-5`).
- **`IxCC/IxCC/Recheck/Proof/GuessBridge.lean`** (`S2-6`, `S2-7`, `S2-8`): Bridged guess-elimination, array/limb primitive lowering, and structured front-end theorems cleanly into `IxCCAiur`.

### 4.3 Square 3 (`Fir P0 ↔ Fir P4`, `S3-1`..`S3-10` — Commit `77b873933`)
- **`S3-1` (Critical bug fixed):** Removed `| .nat => true` from `isSmallNatShape` and `isWord64Shape` in [`GuessLower.lean`](../IxCCAiur/IxCCAiur/GuessLower.lean), and flipped `constFold := false` by default in [`Driver.lean`](../IxCCAiur/IxCCAiur/Driver.lean) and [`Main.lean`](../IxCCAiur/IxCCAiur/Main.lean).
- **`S3-2` (Critical bug fixed):** Made `PolyFunSpecialize.trapConstCtorCaseArms` fail closed if the fixpoint loop does not converge, split `checkCloneCode` into exact cloning (`checkCloneProgramExact`) + certified dead-arm trapping, and proved forward simulation.
- **`S3-3`, `S3-10`:** Proved `FuelErase.evalCall_fuelErase_forward` under explicit `noFuelZeroHit`, plus `evalCall_fuelErase_rebound`.
- **`S3-4`:** Whole-program `GuessLowerProof` with `EvalFnN` and forward completeness requiring checked `comp?`.
- **`S3-5`:** Restricted `checkReflCode` in [`PtrEqReflect.lean`](../IxCCAiur/IxCCAiur/PtrEqReflect.lean) with `noNatRec` so structural recursion strictly decreases `firValCtorDepth`, yielding a linear call-depth bound discharging `PtrEqClockBudget` and `BigPtrEqClockBudgetRelative` even when `wraps ≠ []`.
- **`S3-6`:** Fixed shadowing & convergence in `DeadFieldErase.{codeReturnsFlat, exportsAreFlat}` and proved forward `ValListRel` preservation.
- **`S3-7`..`S3-9`:** Proved `SplitFastpath` forward simulation, `FirChainExact` whole-chain forward simulation (`evalCall_firChain_fwd`), general `Compose` & `BigNatChainBridge` composition (`linkTypedWithEnv_firChain`), and pinned 39 new axiom fences in [`IxCCAiur/IxCCAiur/Audit.lean`](../IxCCAiur/IxCCAiur/Audit.lean).

### 4.4 Square 4 (`Fir ↔ Aiur Source`, `S4-01`..`S4-07` + `S5-03` — Commits `6e2a4ca51`, `8302c2819`)
- **`S4-01` (Whole-Program Constructive Forward Simulation `Fir → Aiur Source` + Sq1→Sq4 End-to-End):**
  - Modular `TypedForward`: [`TypedForward/World.lean`](../IxCCAiur/IxCCAiur/TypedForward/World.lean), [`TypedForward/Coerce.lean`](../IxCCAiur/IxCCAiur/TypedForward/Coerce.lean), [`TypedForward/Prim.lean`](../IxCCAiur/IxCCAiur/TypedForward/Prim.lean), [`TypedForward/Case.lean`](../IxCCAiur/IxCCAiur/TypedForward/Case.lean), and [`TypedForward.lean`](../IxCCAiur/IxCCAiur/TypedForward.lean) (`TypedForwardWorld`, `ValidHostHints`/`DeterministicHintComplete`, `eval_tCodeE_complete`, `typed_forward_sound`, `typed_entry_forward_sound`, plus concrete Goldilocks non-vacuity witness `typed_forward_nonvacuous_const_add`).
  - Modular `BigNatForward`: [`BigNatForward/World.lean`](../IxCCAiur/IxCCAiur/BigNatForward/World.lean), [`BigNatForward/Sim.lean`](../IxCCAiur/IxCCAiur/BigNatForward/Sim.lean), and [`BigNatForward.lean`](../IxCCAiur/IxCCAiur/BigNatForward.lean) (`BigNatForwardWorld`, `typed_forward_sound_big`, `typed_entry_forward_sound_big`, arbitrary-precision limb entrypoint `typed_entry_limb_forward_sound_big`, **end-to-end Squares 1→4 forward simulation `ix_to_aiur_forward_sq1_to_sq4`** + `_VSet` variants, plus Goldilocks non-vacuity witness `bignat_forward_nonvacuous` on $x = 2^{64} + 7 \ge 2^{56}$).
- **`S4-02` (Lowerer Semantic Obstructions Fixed):** Added `inferBigNatPlanSound`, `inferBigNatPlanAll`, decidable `overflowFree`, `noNarrowingCoerceBig`, `forwardLowerable`, `tEntryBigLimbE` / `lowerProgramWithBigNatLimbEntry`, `.w32`/`.w64` `case` lowering, `typedOverflowFree`, `typedInhabitedDataOk`, and `typedNoArrPrims` in [`TypedLower.lean`](../IxCCAiur/IxCCAiur/TypedLower.lean) and [`BigNatLower.lean`](../IxCCAiur/IxCCAiur/BigNatLower.lean).
- **`S4-03` (Active Peephole & Full Word-Op Backward Soundness):** Proved whole-expression `Peephole.evalExprN_of_rewriteExpr` ([`Peephole.lean`](../IxCCAiur/IxCCAiur/Peephole.lean)), full `.w8`/`.w16`/`.w32`/`.w64` backward soundness ([`TypedWordBackward.lean`](../IxCCAiur/IxCCAiur/TypedWordBackward.lean)), modular [`TypedBackward/Peephole.lean`](../IxCCAiur/IxCCAiur/TypedBackward/Peephole.lean) (`EvalExprSplit`), [`WordBase.lean`](../IxCCAiur/IxCCAiur/TypedBackward/WordBase.lean), [`WordPrims.lean`](../IxCCAiur/IxCCAiur/TypedBackward/WordPrims.lean), [`WordCoerce.lean`](../IxCCAiur/IxCCAiur/TypedBackward/WordCoerce.lean), [`WordSim.lean`](../IxCCAiur/IxCCAiur/TypedBackward/WordSim.lean) (`typed_backward_sound_word_N`, `typed_backward_sound_bigCompat_N`), and [`BigNatWordBackward.lean`](../IxCCAiur/IxCCAiur/BigNatWordBackward.lean) (`bigCoreProgramRelaxed` without `noWordPrims`, `bigWordCoreProgram`, `typed_backward_sound_big_word`).
- **`S4-04` (UInt64 Library Pinning):** Pinned `UInt64::{add, from_fields, eq}` in `Gadgets.checkU64Functions`, `TypedWorld.checkTypedWorld` tier `.u64`, and `Driver.typedWorldReportOfSource` (`Sq4Bridge.typedWorldReportOfSource_u64_pins_all` + negative controls).
- **`S5-03` & `S4-05` (`U32WorldSpec` Non-Vacuity & Constructive Discharge):** Fixed `U32WorldSpec(Bounded).compact_field_mk(_N)` vacuity in [`InlineFuseProof.lean`](../IxCCAiur/IxCCAiur/InlineFuseProof.lean) and [`InlineFuseDriverBridge.lean`](../IxCCAiur/IxCCAiur/InlineFuseDriverBridge.lean), proved constructive `u32WorldSpecBounded_of_check` + Goldilocks non-vacuity witness, and bridged automatic `spec0` discharge in [`CertifiedBuild.lean`](../IxCCAiur/IxCCAiur/CertifiedBuild.lean) and [`Sq4Bridge.lean`](../IxCCAiur/IxCCAiur/Sq4Bridge.lean) (`typed_circuit_sound_big_firChain_inlineFuse_of_check_goldilocks`).
- **`S4-06` (`BigNat` Return Metadata & Claims):** Added `exportIsBigNat` metadata, fixed `Driver.typedAiurRunWithAdvice` export index handling, and proved public `BigNat` result decoding & `GroundCompose` composition in [`BigNatClaim.lean`](../IxCCAiur/IxCCAiur/BigNatClaim.lean) (`result_bigNat`, `big_accepted_nat*`, `big_accepted_grounded_nat`).
- **`S4-07` (Generic Structured Params, `PolySpec` BigNat, `pruneUnreachableEnums`):** Generalized [`ParamsEntrySound.lean`](../IxCCAiur/IxCCAiur/ParamsEntrySound.lean) with `ShapeCert`-driven `genParamsEntry` (backward + forward + non-vacuity), composed `PolyShape` + `FirChain` + `BigNat` in [`PolySpec.lean`](../IxCCAiur/IxCCAiur/PolySpec.lean), proved `pruneUnreachableEnums_source_evalFn_eq` and `checkNoUncertifiedPasses_sound` in [`Sq4Bridge.lean`](../IxCCAiur/IxCCAiur/Sq4Bridge.lean), and pinned 13 flagship Square 4 axiom fences in [`Audit.lean`](../IxCCAiur/IxCCAiur/Audit.lean) §17.

### 4.5 Square 5 (`LinkPasses`, `CertifiedBindings23`, Post-Opts, `S5-01`..`S5-16` — Commit `ed70c0252`)
- **`S5-01` (`LinkPasses` + 23 Bindings Forward Simulation & Sq1→Sq5 End-to-End):** Created [`Sq5Forward.lean`](../IxCCAiur/IxCCAiur/Sq5Forward.lean) with `WorldFwdSub`, `evalFn_certifiedLinkFns_forward`, `evalFn_checkRunSub_forward`, `paramsEntry_linked_forward`, `aliasEntry_complete_of_check`, **end-to-end Squares 1→5 forward simulation `ix_to_aiur_forward_sq1_to_sq5`** (+ `_VSet`, `_unbounded`, `_limb`, `_typed`, `_aliased`, `_checkRunSub` variants), and Goldilocks non-vacuity witnesses (`sq5_forward_nonvacuous`, `sq5_forward_bound_alias_nonvacuous`).
- **`S5-02` & `S5-10` (`BigBoundHookBelow` End-to-End Threading & Clock-Bound Discharge):** Added depth-capped `BigBoundHookCap` / `bFunSoundN_of_bCodeSound_cap` / `typed_backward_sound_big_bound_cap` in [`BigNatWholeProof.lean`](../IxCCAiur/IxCCAiur/BigNatWholeProof.lean) (preserving legacy wrappers intact), and threaded it end-to-end in [`Sq5BoundHookBelow.lean`](../IxCCAiur/IxCCAiur/Sq5BoundHookBelow.lean) through `BigNatChainBridge` (`typed_circuit_sound_big_firChain_bound_relative_below_goldilocks`), `IxVMCertChain` (`ixvmC_sound_of_certifiedBindings23`, `ixvmC_sound_of_certifiedBindings23_checkReflEq`), and `PureVerifyBridge` (`h10_ixvmC_sound_of_driverCertified_below`, `h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_strict_below`), plus `firClockBound_of_clockedFront_firChain` and Goldilocks non-vacuity witness `sq5_boundHookBelow_nonvacuous`.
- **`S5-04` (`InlineFuseCheck` Non-Vacuity):** Added dynamic signature discovery (`fnSigsOfSource`, `tcCheckWithExtra` handling `u64Ty` `.index`, `checkEmittedHelpersSelfContained`) in [`InlineFuseCheck.lean`](../IxCCAiur/IxCCAiur/InlineFuseCheck.lean) and proved `inlineFuse_driver_except_dynamic_backward(_N)` + concrete Goldilocks non-vacuity witness with `IxVMIO::read_tag` (`inlineFuseDriver_nonvacuous_with_ixvmio`) in [`Sq5InlineFuseNonVac.lean`](../IxCCAiur/IxCCAiur/Sq5InlineFuseNonVac.lean).
- **`S5-05` (`FieldLower` Soundness Bugs Fixed):** Set `stripCheckU56 := false`, guarded `dropFirstParam` by `m == ambientModulus`, fixed `sub_borrow_56(a, b).0` miscompiling $a \le b$ as $a == b$ (with negative-control `#guard`), and proved `lowerFieldOps_backward_{goldilocks,bn254,bls12381}`, `lowerFieldOps_backward_noStrip`, and `fieldLowerSpec_nonvacuous` in [`FieldLower.lean`](../IxCCAiur/IxCCAiur/FieldLower.lean) and [`FieldLowerProof.lean`](../IxCCAiur/IxCCAiur/FieldLowerProof.lean).
- **`S5-06` & `S5-14` (`CompressionIntrinsics` & `BytesPrimLink` Fixes):** Guarded `dropFirstParam`, fixed bare `Blake3::hash` return type, made `isHintSafeTy` transitive in [`CompressionIntrinsics.lean`](../IxCCAiur/IxCCAiur/CompressionIntrinsics.lean), preserved `aliasSpec.extraModule?` in [`BytesPrimLink.lean`](../IxCCAiur/IxCCAiur/BytesPrimLink.lean), and proved `CompressionLowerBridgeExt` covering `blake3.hash_words` and `ixvm.io.*` in [`Sq5PrimLinkBridges.lean`](../IxCCAiur/IxCCAiur/Sq5PrimLinkBridges.lean).
- **`S5-07` (`PartialEvalProof` Non-Vacuity):** Proved legacy `PrepareSameOnNonProg` and `WorldProvidesFns` are provably false on Goldilocks, replaced them with typed `PrepareSameOnNonProgTyped` / `WorldProvidesFnsTyped`, proved depth-tracked `partialEvalFns_backward_typed_N` and `partialEvalFnsPruned_backward_typed`, and proved non-vacuity on real `Generic.Source Goldilocks.F` (`partialEval_nonvacuous_goldilocks`) in [`Sq5PartialEvalNonVac.lean`](../IxCCAiur/IxCCAiur/Sq5PartialEvalNonVac.lean).
- **`S5-08`, `S5-09`, `S5-16` (`BoundSound` Non-Vacuity, `Wire.ByteList` & Unicode `Char` Adapters, `WitnessIO` Proofs):** Added `isEntryQName` (`Prog::main*`, `Prog::params_main*`, `IxVM::verify_claim`) in [`BoundSound.lean`](../IxCCAiur/IxCCAiur/BoundSound.lean), proved `boundLoweredWorld_nonvacuous_with_main0` + `typed_entry_backward_sound_bound_nonvacuous`, constructed `wireByteList_streamInBridge` (for `IxVM.Wire.ByteList`) and full non-BMP `unicodeChar_bigInAdapter` (for `Char`), and proved all 10 remaining `WitnessIO` `Obj`/`addr32` adapters (with 4 compile-time `#guard` smoke tests) in [`Sq5BoundAndAdapters.lean`](../IxCCAiur/IxCCAiur/Sq5BoundAndAdapters.lean).
- **`S5-12` & `S5-13` (`ContainerPrimLink` & `*PrimLink` Bridges):** Fixed `exprOpaqueSafe` to reject `.load`/`.ptrEq`/`.assertEq` on opaque containers, added fixpoint `goodSpecs` filtering and `dedupTargetCoreEnums_nodup` + 10 negative-control `#guard`s in [`ContainerPrimLink.lean`](../IxCCAiur/IxCCAiur/ContainerPrimLink.lean), and proved `OpaqueContainerWorldBridgeSafe` (dropping the false `ptrEq_backward` field), heap-modulo `KernelPrimBindingSpecSafe`, non-empty-`enums` bridges across all 4 `*PrimLink` linkers, and `primLinks_nonvacuous_with_enums` in [`Sq5PrimLinkBridges.lean`](../IxCCAiur/IxCCAiur/Sq5PrimLinkBridges.lean).
- **`S5-11` & `S5-15` (Certified Driver Routing, Parametric `hfuel` Gate, Audit §18):** Added `checkStaticHfuelParametric` (valid for `blake3` `bindSlope = 63`, `bindSlack = 256`, `rowCap = 2^30`) and `CertifiedCutoverHyps` (`bytesPrimWorldOk`, `noRecursivePtrEqWrapsOk`) in [`CertifiedBuild.lean`](../IxCCAiur/IxCCAiur/CertifiedBuild.lean) and gated `--certified-build` in [`Main.lean`](../IxCCAiur/IxCCAiur/Main.lean); routed certified `Driver.applyTypedOptsCheckedWithTrace` through `LinkPasses.certifiedLinkFns` in [`Driver.lean`](../IxCCAiur/IxCCAiur/Driver.lean) and [`LinkPasses.lean`](../IxCCAiur/IxCCAiur/LinkPasses.lean); registered all Wave 5–7 and 6 `Sq5*` modules in [`lakefile.toml`](../IxCCAiur/lakefile.toml) and [`Audit.lean`](../IxCCAiur/IxCCAiur/Audit.lean) §18 (27 flagship axiom pins), and refreshed [`ClosureManifest.lean`](../IxCCAiur/IxCCAiur/ClosureManifest.lean) (`A=1` `Init.Prelude Classical.choice` only).

### 4.6 Square 6 (`Aiur.Modules.prepare ↔ Aiur.Core`, `S6-01`..`S6-06` + `S7-04` — Commit `51ea5cef6`)
- **`S6-01` & `S7-04` (`ptrEqFree`-Free Exact Forward Completeness Across All of `Aiur`):**
  - Created [`Aiur/Aiur/Generic/ExactSemantics.lean`](../Aiur/Aiur/Generic/ExactSemantics.lean) (`Builtin.ptrEqExact`, `SourceSemantics`/`OpenSource`/`OpenCore`/`Engine` `ExactEval*`, `Source.run_spec_exact`, `Modules.Prepared.ExactEvalFn` / `run_exact_spec`, `ExactEvalFn.of_evalFn_ptrEqFree`).
  - Created [`Aiur/Aiur/Generic/ExactCompleteness.lean`](../Aiur/Aiur/Generic/ExactCompleteness.lean) using call-tagging commutation (`tagPtrEqSrc`/`tagPtrEqCore`) to lift `Preparation`, `ControlLower`, and `PatternLowering` with zero duplication (`lowering_complete_exact`, `Specialized.native_core_complete_exact`).
  - Created [`Aiur/Aiur/Inlining/ExactCompleteness.lean`](../Aiur/Aiur/Inlining/ExactCompleteness.lean) (`Inlining.completeExpr_exact`, `Inlining.Prepared.entry_exact_complete`).
  - Created [`Aiur/Aiur/Optimized/ExactCompleteness.lean`](../Aiur/Aiur/Optimized/ExactCompleteness.lean) exporting `ptrEqFree`-free, `wellFormed`-free, `Represents`+`HeapCells`-preserving completeness across `Generic.{Specialized,Compiled}`, `Modules.Compiled`, `Optimized.{GenericArtifact,ModulesArtifact}`, and `DegreeBudget` (`compileQuotientAware_*_complete_exact`, closing `S7-04`), plus concrete Goldilocks `ptr_eq` + pointer-return non-vacuity witnesses (`sq6_ptrEq_physical_complete_nonvacuous`, `sq6_ptrEq_modules_physical_complete_nonvacuous` with `ptrEqFree = false`).
- **`S6-02` (`WidthROM` / `Erasure` / `Physical.Prepared` Forward Bridge):** Created [`Aiur/Aiur/Memory/WidthBridge.lean`](../Aiur/Aiur/Memory/WidthBridge.lean) defining `WidthROM.ofWireROM` / `WidthROM.ofHeapEncode`, proving `WidthROM.ofHeapEncode_valid`, `Erasure.derives_of_wireROM`, `Erasure.derives_of_ofHeap`, `Erasure.signed_of_derives`, `Signed`-free `Physical.Prepared.derives_forward`, `Physical.Prepared.checkMemo_of_ofHeap`, and `Grouping.Plan.derives_complete` lifting.
- **`S6-03` & `S6-06` (`HeapCells`/`Represents` Output Preservation & `WellFormed` Discharge):** Appended `compiler_heap_complete_represents*` in [`MemoryCorrectness.lean`](../Aiur/Aiur/MemoryCorrectness.lean), `System.ProvenanceModel.heap_complete_represents` in [`ProvenanceModel.lean`](../Aiur/Aiur/Circuit/ProvenanceModel.lean), and `WellFormed`-free `checker_*_complete_represents` / `checker*_run_complete_of_compiled` (discharging `system.WellFormed` internally via `Circuit.compile_wellFormed`) in [`CheckerCorrectness.lean`](../Aiur/Aiur/CheckerCorrectness.lean) without altering a single frozen `Aiur/Audit.lean` signature.
- **`S6-04` (Typed World & Enum Checkers):** Appended `WorldHasTypedFn`, `checkTypedFunction`, `checkEnumDecls`, `checkU64FunctionsTyped`, and `checkTypedWorldBase` in [`World.lean`](../IxCCAiur/IxCCAiur/World.lean) and `checkU32FunctionsTyped` / `checkTypedWorldFull` in [`TypedWorld.lean`](../IxCCAiur/IxCCAiur/TypedWorld.lean), with positive `#guard`s on real prepared `U8`/`U32`/`U64` libraries and negative-control `#guard`s rejecting tampered parameter types, return types, and enum declarations.
- **`S6-05` & End-to-End Squares 1→6 Composition:** Documented `Generic.elaborate` and per-program compilation totality in [`Aiur/Aiur/Audit.lean`](../Aiur/Aiur/Audit.lean) and pinned 26 flagship Square 6 `Aiur` theorems; created [`IxCCAiur/IxCCAiur/Sq6Bridge.lean`](../IxCCAiur/IxCCAiur/Sq6Bridge.lean) proving **`ix_to_aiur_forward_sq1_to_sq6_{checkMemo,physical,grouped,ptrEq}`** (+ `_VSet`, `_typed`, `_limb`, `evalFn_lift_to_exact_with_ptrEqWraps` for `PtrEqReflect` wrappers, and Goldilocks witnesses `sq6_forward_nonvacuous`, `sq6_forward_modules_nonvacuous`) and pinned 20 flagship theorems in [`IxCCAiur/IxCCAiur/Audit.lean`](../IxCCAiur/IxCCAiur/Audit.lean) §19.

### 4.7 Square 7 (`Aiur.Optimized ↔ Physical/Depth/Grouping/MultiStark`, `S7-01`..`S7-11`)
- **`S7-01` & `S7-02` (Critical/High Live K-Lane Row Weighting Bugs Fixed):**
  - Mirrored `batch.rs:circuit_row_weight` (handling preprocessed chips, segmented & unsegmented vectorized ROMs, and K-lane `CALL`-channel receive pulls with incremental per-circuit `at_most_row_bound` overflow protection) across all three in-circuit verifiers: [`StarkVerifier.lean`](../MultiStark/MultiStark/Modules/StarkVerifier.lean), [`FixedIxvmKey.lean`](../MultiStark/MultiStark/Modules/FixedIxvmKey.lean), and [`CompressWrapPure.lean`](../IxCCAiur/Compression/CompressWrapPure.lean) / [`CompressWrapSpec.lean`](../IxCCAiur/Compression/CompressWrapSpec.lean) (+ 9 negative-control `#guard` tests).
  - Fixed Rust `WideOuterBackend::check_outer_shape` in [`wide.rs`](../crates/aiur/src/trace/stark/wide.rs) to enforce K-lane row weighting on both `Standalone` and `Exported` outer proofs, enforced `MAX_VECTORIZED_LANES = 16` in [`trace.rs`](../crates/aiur/src/trace.rs) and [`Vectorize/Plan.lean`](../Aiur/Aiur/Optimized/Vectorize/Plan.lean), and added Rust unit tests in [`vectorize.rs`](../crates/aiur/src/trace/stark/tests/vectorize.rs) (`93/93` core + `7/7` `--features stark vectorize` passing).
- **`S7-03` (End-to-End Forward Completeness: `Depth` → `Grouping.Plan.checkMemo` → `MultiStark`):**
  - Created [`Aiur/Aiur/Optimized/Depth/Completeness.lean`](../Aiur/Aiur/Optimized/Depth/Completeness.lean) (`sccHeight`-based `Depth.derives_complete`, `derives_complete_of_depthCertified`, `Physical.Prepared.depth_derives_complete`, `Depth.system_checkContext`).
  - Created [`Aiur/Aiur/Optimized/Grouping/Completeness.lean`](../Aiur/Aiur/Optimized/Grouping/Completeness.lean) (`Grouping.Plan.checkMemo_complete`, `checkMemo_iff_memoDerives`, `VectorizedPlan.checkMemo_complete`).
  - Proved `checkMemo_implies_lowerFullSystem_satisfied`, `loweredSystemSatisfied_implies_stage2`, and full Square 7 completeness **`modulesArtifact_depth_grouped_multistark_complete_exact`** in [`Aiur/Aiur/MultiStarkBridgeExt.lean`](../Aiur/Aiur/MultiStarkBridgeExt.lean).
- **`S7-05`, `S7-06`, `S7-08`, `S7-09` (`MultiStarkBridgeExt` & `Vectorize`):**
  - Added `depth_vectorized_grouped_activated_heap_sound_bounded_goldilocks` in [`Vectorize/Plan.lean`](../Aiur/Aiur/Optimized/Vectorize/Plan.lean), `lowerFullSystemWithPolicy` (`isZk` & `LookupGroupPolicy.friAware`) in [`MultiStarkSpec.lean`](../Aiur/Aiur/MultiStarkSpec.lean), and `static_of_compiled_grouped_depthCertified` / `static_of_checkDepthPlan` in [`Tiling/Grouped.lean`](../Aiur/Aiur/Tiling/Grouped.lean).
  - Created [`Aiur/Aiur/MultiStarkBridgeExt.lean`](../Aiur/Aiur/MultiStarkBridgeExt.lean) proving segmented Stage-2 + `EvalFnBounded` (`lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks`), multi-shard `MEMSEG` closure (`multiShard_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks`), policy-parametric `FriAware`/`isZk` soundness, vectorized `MultiStarkBridge` (`lowerVectorizedFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks`), `goldilocks_smallCast_modulus` (`< Val::ORDER_U64`), constructive `fixedTablesValid_of_lowerFixedTables`, automatic `hshaped`/`hctxEmpty` discharge, and Schwartz-Zippel bounds.
- **`S7-07`, `S7-10`, `S7-11`, & `Sq7Bridge`:**
  - Deduplicated [`Trace/Export.lean`](../Aiur/Aiur/Trace/Export.lean) pure/IO safety checks (adding `allMemWidthsBelowModulus`) and created [`Trace/ExportCodec.lean`](../Aiur/Aiur/Trace/ExportCodec.lean) with pure Lean v3/v4 trace-section decoders and machine-checked round-trip proofs.
  - Created [`Optimized/SplitBridge.lean`](../Aiur/Aiur/Optimized/SplitBridge.lean) (`S7-10`), refreshed [`Aiur/Aiur/Audit.lean`](../Aiur/Aiur/Audit.lean) TCB docs & 38 Square 7 axiom pins (`S7-11`), and created [`IxCCAiur/IxCCAiur/Sq7Bridge.lean`](../IxCCAiur/IxCCAiur/Sq7Bridge.lean) (`ix_to_aiur_forward_sq1_to_sq7_{checkMemo,multistark}`, `typed_circuit_sound_big_of_stage2_segmented_bounded_goldilocks`, `ixvmC_sound_of_stage2_segmented_goldilocks`, `typed_circuit_sound_big_of_vectorized_stage2_bounded_goldilocks`) pinned in [`IxCCAiur/IxCCAiur/Audit.lean`](../IxCCAiur/IxCCAiur/Audit.lean) §20.

### 4.8 Square 8 (End-to-End Composition, Bidirectional Claim & IxVM-C Hardening, `S8-01`..`S8-08`)
- **`S8-01` (End-to-End 8-Square Bidirectional Equivalence — `BidirectionalClaim.lean`):**
  - Created [`IxCCAiur/IxCCAiur/BidirectionalClaim.lean`](../IxCCAiur/IxCCAiur/BidirectionalClaim.lean) unifying all 8 squares (`Ix ↔ IxCC.Src ↔ IxCC.Fir P0 ↔ IxCC.Fir P4 ↔ Aiur Source ↔ Linked Aiur ↔ Aiur Core ↔ Depth/Grouping/MultiStark`) into exact `↔` (`Iff`) equivalences between Ix kernel denotation (`SameDenotation`, `StrongModel` + `Denotes`, concrete `Ix.Kernel.VSet.{u}` under `VSet.OmegaUniverses.{u}`, and `DefEq`) and Goldilocks `Grouping.Plan.checkMemo` / Stage-2 Multi-STARK acceptance:
    - `ix_to_aiur_bidirectional_checkMemo` (`_strongModel`, `_VSet`, `_relative`, `_relative_VSet`, `_defEq_VSet`),
    - `ix_to_aiur_bidirectional_multistark` (`_VSet`, `_at_VSet`, `ix_to_aiur_multistark_segmented_implies_denotes_VSet`, `ix_to_aiur_checkMemo_iff_multistark`),
    - `ix_to_aiur_bidirectional_typedCert` (`_VSet`, `_verifiedTypedCert_VSet` carrying `ArtifactBytesSpec` BLAKE3 pins),
    - and concrete Goldilocks `K1.fib` non-vacuity witnesses (`fib_bidirectional_source_goldilocks`, `fib_5_bidirectional_goldilocks`, `fib_5_unconditional_forward_and_backward`, `fib_bidirectional_typedCert_goldilocks`, `fib_5_bidirectional_typedCert_goldilocks`).
- **`S8-02` (Critical Live Bug Fixed — 23-Binding Allowlist & `--certified-build` / `--certified-general` CLI Gates):**
  - Added canonical 23-binding allowlist enforcement (`certified23CanonicalAllowlist`, `certified23SymbolAllowed`, `certified23CanonicalNameFor?`, `certified23PairAllowed`, `validateCertifiedSchedule`) in [`Driver.lean`](../IxCCAiur/IxCCAiur/Driver.lean) and `checkCertifiedBindingsAllowlist` / `checkCertifiedBindingsAllowlist_sound` in [`CertifiedBuild.lean`](../IxCCAiur/IxCCAiur/CertifiedBuild.lean).
  - Made `certifiedBindingsAllowlistOk` mandatory in `CertifiedCutoverReport.mandatoryOk` and rejected unauthenticated `.ixe` §7 `CircuitMeta` or arbitrary `--schedule` bindings under `--certified-build` in [`Main.lean`](../IxCCAiur/IxCCAiur/Main.lean).
  - Added `--certified-general` CLI mode backed by `GeneralCertifiedReport` / `GeneralCertifiedHyps` (with mandatory `noBoundFunIdsOk` and `generalCertifiedChecks_implies_hyps`) for certified compilation of general non-IxVM programs.
- **`S8-03` & `S8-04` (Parametric `hfuel` Bounds, `.ixa.pin.json` Provenance Pinning & `BigBoundHookBelow` Closure):**
  - Pinned `rowCap`, `bindSlope`, `bindSlack`, `ptrSlope`, `ptrSlack`, and `maxRomDepth` into `.ixa.pin.json` via `Driver.pinJsonWithProvenance` and `Driver.ParametricHfuelPin.checkPinJson` ([`Driver.lean`](../IxCCAiur/IxCCAiur/Driver.lean), [`Main.lean`](../IxCCAiur/IxCCAiur/Main.lean)).
  - Proved `checkStaticHfuelParametric_implies_ixvmGroupedClockBound_le`, `checkStaticHfuelParametric_ptrZero_fuel55_implies_bounds`, and concrete `by decide` non-vacuity on the real 3,394-function `IxVM.verify` manifest (`ixvm_parametric_hfuel_nonvacuous` at `(bindSlope=63, bindSlack=256, rowCap=2^30)` and `(bindSlope=500, bindSlack=4096, rowCap=2^30)`) in [`Sq8IxVMCert.lean`](../IxCCAiur/IxCCAiur/Sq8IxVMCert.lean), composing end-to-end with Square 5's `BigBoundHookBelow` (`Sq5BoundHookBelow.lean`).
- **`S8-05` (Grounded General Claims, `ArtifactBytesSpec` & Concrete Kernel-Verified `K1.fib` Certificate):**
  - Created [`IxCCAiur/IxCCAiur/GroundedClaim.lean`](../IxCCAiur/IxCCAiur/GroundedClaim.lean) lifting `CompiledCert.Cert`, `CompiledCert.TypedCert` (Nat, Enum, Word, Prod Nat Nat, Option Nat, List UInt8, ByteArray), Stage-2 Multi-STARK (`Sq7Bridge`), general `FirPassCompose.FirChain` + `BigNatLower` + `BigNatChainBridge` (beyond `natCoreProgram`), and `CertifiedBuild.GeneralCertifiedHyps` directly to `SameDenotation`, `StrongModel` + `Denotes`, and concrete `VSet.{u}` under `VSet.OmegaUniverses.{u}`.
  - Extended [`CompiledCert.lean`](../IxCCAiur/IxCCAiur/CompiledCert.lean) with `ArtifactBytesSpec`, `VerifiedCert`, and `VerifiedTypedCert` binding `artifactBytes` to `Aiur.Trace.exportPreparedPlanWithEncoding` and `Aiur.Artifact.package`/`execution` with nonempty/magic-header proofs.
  - Created [`IxCCAiur/IxCCAiur/Sq8FibCert.lean`](../IxCCAiur/IxCCAiur/Sq8FibCert.lean) constructing a concrete kernel-verified backend witness for `Fib.fibTypedModule` (`fibTypedModule_eq`, `fibGenericPrepare_ok`, `fibTypedWorld_source_ok`, `fibDepthPlanMod_ok`, unconditional backward soundness `fib_concrete_source_backward_eq_K1_fib`, forward completeness `fib_source_forward_checkMemo_of_K1_fib`, `fib_5_source_checkMemo`, plus full `TypedCert` wrappers `fibTypedCert`, `fib_concrete_typedCert_backward_eq_K1_fib`, `fib_5_checkMemo`).
- **`S8-06` (Pure Trace-Plan Exporter & `noPtrEqWrapsOk` Discharge):**
  - Added pure `Driver.exportCertifiedTracePlan`, `Driver.compileAndExportCertifiedTracePlan`, and `*_depthCertified` ([`Driver.lean`](../IxCCAiur/IxCCAiur/Driver.lean)), plus `CertifiedBuild.checkNoPtrEqWraps` / `noPtrEqWraps_implies_activePtrEqWraps_nil` / `hbud_of_noPtrEqWrapsOk` (mandatory `noPtrEqWrapsOk` in `CertifiedCutoverReport`).
  - Discharged `physical`, `DepthCertified`, `dcfg.bits ≤ 24`, `groupPlan`, `WellFormedActivation`, and zero `PtrEq` clock budget directly from pure certified compilation (`Sq8IxVMCert.exportCertifiedTracePlan_discharge_five`, `certifiedCutover_extract_allowlist_and_hbud`, `h10_ixvmC_sound_of_compileAndExport_parametric_below`).
- **`S8-07` (Elimination of `ModelAdviceRemapsAddr` — 3-Disjunct Collision-Only `no-False`):**
  - Guarded channel-7 model advice insertion (`insertSimpleModels`, `insertOneRecIotas`, `insertRecAndIotaModels`, `insertProjModelPairsAux`, `insertProjModelsLoop`, `insertProjModelsIfPresent`) with `rt : WRoleTable` in [`IxVM/ClaimVerify.lean`](../IxCCAiur/IxCCAiur/IxVM/ClaimVerify.lean) and [`IxVM/PureVerify.lean`](../IxCCAiur/IxCCAiur/IxVM/PureVerify.lean) (with negative controls in [`IxVM/Fixtures.lean`](../IxCCAiur/IxCCAiur/IxVM/Fixtures.lean)), proved `ModelKeysDisjointRoles` invariants in [`IxVM/VerifySemantics.lean`](../IxCCAiur/IxCCAiur/IxVM/VerifySemantics.lean), and proved strictly **3-disjunct run-hashed BLAKE3 collision-only** `no-False` headlines (`ClaimBytesCollision ∨ RoleTableBytesCollision ∨ ConstBytesCollision`, **ZERO `ModelAdviceRemapsAddr` disjunct**, unconditionally for all `p.advice`) in [`IxVM/AxiomsTreeSemantics.lean`](../IxCCAiur/IxCCAiur/IxVM/AxiomsTreeSemantics.lean), [`IxVM/ConsistencyCorollary.lean`](../IxCCAiur/IxCCAiur/IxVM/ConsistencyCorollary.lean), and [`Sq8IxVMCert.lean`](../IxCCAiur/IxCCAiur/Sq8IxVMCert.lean) (`h10_ixvmC_check_no_False_collisionOnly_VSet_of_driverCertified_parametric_below`, `h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet`).
- **`S8-08` (General `n`-Shard Partition Coherence, `.reveal` Preimage Semantics & `eval_root` Merkle Authentication):**
  - **General `n`-shard coherence ([`Sq8PartitionCoherence.lean`](../IxCCAiur/IxCCAiur/Sq8PartitionCoherence.lean)):** Discharged `PartitionOrderedCoherent` (`hCoh`) for arbitrary finite `n`-shard topologically ordered, dependency-closed DAGs (`TopoExecDAG`, `TopoShardOrdered`, `partitionOrderedCoherent_of_topoOrdered`), concrete `0/1/2/3/(n+2)`-shard witnesses (`topoExecDAG_n_shard_witness`), and `hCoh`-free composed sharded headlines (`compiledPartitionCoherence_of_topoOrdered`, `ixvmC_partition_glued_of_runOk_coherent_VSet`, `ixvmC_compiled_partition_glued_sound_coherent_VSet`).
  - **`.reveal` commitment-preimage semantics:** Proved `VerifySemantics.RevealSemantic` / `verify_reveal_semantic` and `Sq8IxVMCert.ixvmKernelConclusion_reveal_semantic`.
  - **Validators 10/11 `eval_root` Merkle authentication:** Added `evalRootOkCircuit` / `evalRootOkStore` / `evalRootOkStore_sound` and proved `verify_check{,Env}_v10_11_evalRoot_auth` and `Sq8IxVMCert.ixvmKernelConclusion_v10_11_evalRoot_auth` (`IxVMKernelConclusionExt`).
- **Axiom Fences & ClosureManifest Refresh:** Registered all 5 new Square 8 satellite modules in [`IxCCAiur/lakefile.toml`](../IxCCAiur/lakefile.toml), fenced Square 8 headlines with internal `#guard_msgs in #print axioms` guards (standard axioms only) and pinned them in the 50-root [`CompiledIxVMClosureManifest.lean`](../IxCCAiur/Compression/Refine/H3/CompiledIxVMClosureManifest.lean) + [`Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt`](../Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt), alongside [`IxCCAiur/IxCCAiur/ClosureManifest.lean`](../IxCCAiur/IxCCAiur/ClosureManifest.lean) + [`Tests/Fixtures/ixvm-c-closure-manifest.txt`](../Tests/Fixtures/ixvm-c-closure-manifest.txt) (`A ≤ 2`, standard Lean axioms `[Classical.choice, Quot.sound]` only).

---

## 5. Honest Final Trusted Computing Base (TCB) & Explicit Boundaries

All 8 squares of the **Ix Kernel ↔ Formal Aiur / Multi-STARK** commutation diagram are mechanically closed in Lean 4 under standard axioms `[propext, Classical.choice, Quot.sound]` only. The remaining boundaries below lie **outside** the pure Lean 4 mechanized proof kernel and constitute the explicit, auditable TCB of a deployed proof:

1. **Cryptographic & Proof-System Assumptions (Plonky3 / Multi-STARK / FRI / LogUp / BLAKE3):**
   - Cryptographic knowledge soundness of the Rust Plonky3 FRI polynomial commitment scheme, Fiat-Shamir transcript binding, and concrete verifier implementation. (LogUp algebraic soundness and Schwartz-Zippel failure probabilities over extension fields are formalized in [`MultiStarkBridgeExt.lean`](../Aiur/Aiur/MultiStarkBridgeExt.lean); FRI/PCS extraction remains a cryptographic assumption.)
   - BLAKE3 collision resistance — exposed explicitly as the **only** three disjuncts (`ClaimBytesCollision ∨ RoleTableBytesCollision ∨ ConstBytesCollision`) in all `*_collisionOnly_*` `no-False` headlines (zero advice-remapping disjuncts remain).
2. **Rust Host `.ixa` Lowering & Verifier Parity:**
   - Operational equivalence between the Lean-formalized artifact/circuit semantics (`Aiur.Artifact`, `Aiur.MultiStarkSpec`, `Aiur.Trace.ExportCodec`) and the Rust host (`crates/aiur`) that deserializes `.ixa` packages, builds Plonky3 AIR matrices, and checks proofs.
   - Deployment verification of the `.ixa.pin.json` provenance fields (`program_blake3`, `package_blake3`, `rowCap`, `bindSlope`, `bindSlack`, `ptrSlope`, `ptrSlack`, `maxRomDepth`) so the deployed verifier enforces the exact `rowCap` certified by `ixcc-aiur --certified-build`.
3. **Per-Artifact Live CD3 Translator Execution on Box:**
   - Running `ixvm-translate` / `Tools/box/mkall.sh` / `ixvm-translate-check-all` for each concrete recompiled closure artifact to produce its concrete `CD3RootAgreement` and `hRunTrans` witness (exercised live in Square 1 on the 3,705-theorem `IxccAll` closure).
4. **Per-Artifact 23-Binding Fir `hBody` Clock Bounds:**
   - While `CertifiedBindings23` discharges `BigBoundHookBelow` and `Sq8IxVMCert` discharges parametric `hfuel` bounds (`checkStaticHfuelParametric`), any concrete compiled artifact linking a subset of the 23 allowlisted bindings must still supply its per-artifact Fir body clock-budget / `BigBoundSoundRelativeBelow` proof for the linked binding bodies.
5. **Set-Theoretic Universe Axiom (`VSet.OmegaUniverses`) & `Modules.Ref` `BEq` Opacity:**
   - Concrete `Ix.Kernel.VSet.{u}` consistency corollaries take `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}` (Grothendieck/inaccessible universes in ZFC, unavoidable for modeling a hierarchy of dependent type universes by Gödel's second incompleteness theorem).
   - Because `Aiur.Modules.instBEqRef.beq` in [`Aiur/Aiur/Modules/AST.lean`](../Aiur/Aiur/Modules/AST.lean) is compiled as `opaque`, the `Modules.Prepared`/`CompiledCert.TypedCert` wrappers in [`Sq8FibCert.lean`](../IxCCAiur/IxCCAiur/Sq8FibCert.lean) carry the 1-line reflexivity hypothesis `hRefRefl : ∀ r : Modules.Ref, (r == r) = true` (while `Sq8FibCert`'s source/artifact/physical/depth-plan backward & forward `checkMemo` theorems are 100% unconditional).

---

## 6. Verification & Axiom Hygiene Contract

Every commit on `gb/ix-aiur-soundness` is independently verified before pushing:
1. **Zero forbidden constructs:** 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`/`bv_decide`, 0 `unsafe`/`extern`/`implemented_by` in proof code (verified by comment- and string-stripped scans).
2. **Standard axioms only:** `[propext, Classical.choice, Quot.sound]` pinned via `#guard_msgs in #print axioms` and `IxCCAiur.Audit`.
3. **Zero warnings:** `IxCCAiur` builds with `warningAsError = true`.
4. **Independent gates:**
   - `(cd IxCC && lake exe check-build-graph && lake exe check-trusted-externs)`
   - `lake -d IxCCAiur build ...` (including `IxCCAiur.ClosureManifest` and `IxCCAiur.Compression.Refine.H3.CompiledIxVMClosureManifest` with standard Lean axioms `A ≤ 2` only)
   - `lake -d IxCCAiur env lean --run Scripts/KernelReplay.lean --worker <modified modules>`
