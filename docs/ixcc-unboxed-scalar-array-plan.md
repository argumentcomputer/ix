# Minimal-LOC Certified Architecture Plan: FIR Inlining, Unboxed Fixed-Width Scalars, Static `ByteArray`/Typed Arrays & Loop-Hoisted Uniqueness

> **Status:** Read-Only Architecture Design (targeting the clean post-prune `sb/ixcc` baseline: Wave 5 `e2866f04d` + the ~290-LOC lean Wave 6 gems, minus the ~13k LOC pruned Wave 5/6 cruft).
> **Companion Document:** [ixcc-sse2-simd-plan.md](file:///home/sam/repos/ix.jcb-ixcc/docs/ixcc-sse2-simd-plan.md) (baseline SSE2 `x86-64-v1` vectorization, which stacks cleanly on top of this scalar/array foundation).
> **Core Constraint:** **Zero bloat, net-negative total LOC.** Every pillar reuses proven machinery already inside IxCC (`Own.Plain.FirOpt`, `Fir.Shape`, `Cfg.Rc.Raw`, `Own.Plain.Owned.uniq`, `Lir.BinOp` `.w32`/`.w64` + `ror`/`rol`) and borrows **high-leverage proof-structuring concepts (zero code)** from **CompCert** (`Inliningproof`, `ValueDomain`/`NeedDomain`, `Selection` phase separation, `CSE` numbering/validation) plus **Lean 4** (`LCNF.Simp`, `IR.Boxing`), **GHC** (Worker-Wrapper), **MLton** (monomorphic arrays), and **Perceus/Koka** (uniqueness hoisting). Keeps `IxCCCorrect`, `IxCCGrounding`, and `VerifySoundShipped` at **0 `sorry`, 0 custom axioms, 0 foreign symbols**, and **deletes ~8,000–9,500 LOC** of dynamic `ArrayInline` heuristics, adaptive promotion runtime procs, and fragile LIR tagged-scalar pattern matchers.

---

## 1. Executive Summary & Root-Cause Diagnosis

### 1.1 Why K4 Is the One Remaining Non-GMP / Non-SIMD Bottleneck

Across the 28 certified RC benchmarks ([ixcc-bench-results.md](file:///home/sam/repos/ix.jcb-ixcc/docs/ixcc-bench-results.md)), certified IxCC already beats **Lean 4 (1.68×)**, **CompCert (1.07×)**, **CakeML (2.38×)**, **OCaml (1.34×)**, and **Koka (1.19×)** overall, and beats **Rust `-O3` (1.21–1.54×)** and **Clang `-O3` (1.08–1.14×)** on linked lists (K2) and trees/rewriting (K3). The **sole remaining non-GMP, non-SIMD gap** is **K4 (Arrays, Byte Buffers, Crypto & Protocol Verifier)**, where IxCC is currently `1.47×` slower than Lean 4, `2.44×` slower than OCaml, `3.39×` slower than CompCert, and `7.02×` slower than Rust `-O3`.

Direct inspection of the live IxCC pipeline reveals a striking architectural fact: **almost every hard building block needed to achieve Rust/CompCert/OCaml scalar parity ALREADY EXISTS and is ALREADY PROVED in this repository — the pieces are simply disconnected across 5 specific gaps!**

| Existing Certified Machinery Already in IxCC | Exact File(s) & Current LOC | Why It Does NOT Fire on K4 Today |
|---|---|---|
| **Fixed-width word primitives** (`UInt8`/`16`/`32`/`64` ALU, shifts, conversions) | [Src/Word.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Src/Word.lean), [Lam/Syntax.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Lam/Syntax.lean#L63-L70) | Lowered through `Rt.Lower.wordNarrow` (`2n+1` tagged arithmetic + `movabs $0x1ffffffff` masks) instead of raw machine widths. |
| **Sound FIR Shape Certificate** (`Shape.word w`, `Shape.arr e n`, `Shape.natLt b`, `Shape.slot`, `Shape.elemKind`, `Shape.flowOk`) | [Shape/Basic.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Shape/Basic.lean#L55-L206), [Fir/Shape.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Fir/Shape.lean#L199-L219), [Fir/ShapeInfer.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Fir/ShapeInfer.lean#L40-L47) | `ShapeInfer.rhsShape` still returns `any` for `.prim (.arr _)` (marked TODO at `ShapeInfer.lean:40–46`), and `ArrayNative` never consumes `ShapeCert`. |
| **Sound Raw-Word Register Layout (`Cfg.Rc.Raw`)** | [Cfg/Rc/Raw.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Cfg/Rc/Raw.lean) (`310` LOC), [Bridge/{RawWords,RawSlots,ScalarRaw}.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Cfg/Rc/Proof/Physical/Bridge/RawWords.lean) (`866` LOC proofs) | Explicitly disabled when `fir.hasArrPrim = true` ([Replay.lean:227](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Recheck/Rc/Replay.lean#L227), [ArrayNative.lean:278](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Cfg/Rc/ArrayNative.lean#L278)), restricted to `.w64` only, heap-free functions only, and `L.rets.isEmpty`. |
| **Static Uniqueness Analysis (`Own.Plain.Owned` + `UniqSigs` + `arrSig`)** | [Own/Plain/Owned.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Own/Plain/Owned.lean#L70-L186), [Own/Plain/PrimSig.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Own/Plain/PrimSig.lean#L103-L116), [Own/Plain/Live.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Own/Plain/Live.lean#L985-L1120) | `Ctx.enter` drops `uniq` on all join parameters (`Owned.lean:364`), `ArrayNative` ignores `uniqs` completely, and no pre-loop `ensureUnique` exists. |
| **Native x86 `.w8`/`.w16`/`.w32`/`.w64` ALU, Shifts & Rotates (`ror`/`rol`)** | [Lir/Syntax.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Lir/Syntax.lean#L64-L69), [Xv/Select/Rules.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Xv/Select/Rules.lean#L42-L278) | Already selects `addl`/`xorl`/`rorl`/`movzbl`/`movl` natively — **0 backend ISA or `Xv.Select` changes required!** |

### 1.2 Surface Audit of the 6 K4 Fixtures (+ `String`, `sfib`, `gcd`)

Inspecting all 6 K4 Lean fixtures confirms that **100% of K4 hot loops operate on monomorphic fixed-width scalars (`UInt8`, `UInt32`, `UInt64`) and monomorphic packed arrays (`ByteArray`, `Array UInt32`)**:

| Fixture | Hot Functions & Loops | Array Types Used | Scalar Types Used | Dominant Overhead Today |
|---|---|---|---|---|
| **`blake3`** ([Blake3.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/benchmarks/fixtures/blake3/Blake3.lean)) | `g` (56 calls/block, `@[inline]`), `rotr32`, `round`, `compress`, `blockWords`, `getByteOrZero`, `cvBytes` | `Array UInt32` (`st[16]`, `msg[16]`, `cv[8]`), `ByteArray` (`buf`), `Array Nat` (`sched0..6`) | `UInt32`, `UInt64`, `UInt8`, `Nat` | Un-inlined `g` (3.67M calls), 10+ block `.w32` checks + cold joins, tagged `UInt32` `movabs $0x1ffffffff` + 9-insn `rotr32`, per-write `rc == 0` on fresh `st` |
| **`aes`** ([Aes.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/benchmarks/fixtures/aes/Aes.lean)) | `xtime`, `mul2..14`, `subBytes`, `invSubBytes`, `shiftRows`, `invShiftRows`, `mixColumns`, `invMixColumns`, `addRoundKey`, `copyBlock`, `bytesEq16` | `ByteArray` **only** (`sbox`, `invSbox`, `rcon`, `rk`, `st`, `s`) | `UInt8`, `Nat` | Un-inlined byte helpers, 168 dynamic `.w8` tag/fit/RC checks + cold joins, tagged `UInt8` arithmetic, per-write `rc == 0` in 16-byte loops *(plus SSE2 `InvMixColumns` later)* |
| **`fannkuch`** ([Fannkuch.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/benchmarks/fixtures/fannkuch/Fannkuch.lean)) | `reversePrefix`, `rotateLeft`, `copyArray`, `resetCount`, `countFlipsAux`, `advanceAux`, `runLoop` | `Array UInt32` **only** (`perm`, `perm1`, `count`) | `UInt32`, `Nat` | `jp` drops `@unique` on `let mut a`, per-iteration `.w32` tag/fit/RC checks + cold joins in `for` loops, un-inlined small loops, tagged `UInt32` |
| **`nsieve`** ([Nsieve.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/benchmarks/fixtures/nsieve/Nsieve.lean)) | `markMultiples`, `sieveLoop`, `mkFlags` | `ByteArray` **only** (`flags`) | `UInt8`, `Nat` | Per-iteration `flags.set! j 0`: dynamic `.w8` tag + fit + `rc == 0` + cold `bSlow` join prevents hoisting `flags.size` & eliminating `j < len` BCE |
| **`array-qsort`** ([ArrayQsort.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/benchmarks/fixtures/array-qsort/ArrayQsort.lean)) | `scanRight`, `scanLeft`, `hoareLoop`, `partition`, `mkArray` | `Array UInt32` **only** (`arr`) | `UInt32`, `Nat` | `arr[i]!` dynamic `.w32` tag check + cold join + retag before `< pivot`; `swapIfInBounds` does 2× dynamic `.w32` tag/fit/RC checks |
| **`stark-key-validate`** ([StarkKeyValidate.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/benchmarks/fixtures/stark-key-validate/StarkKeyValidate.lean)) | `g`/`b3Round`/`compress` + `readU8`/`readU16LE`/`readU32LE`/`pushU16LE`/`pushU32LE`/`pushBytes`/`readGraphNode` | `ByteArray` (`buf`, `vkDigest`), `Array UInt32` (BLAKE3), `Array GraphNode`, `Array Nat` | `UInt8`, `UInt32`, `UInt64`, `Nat` | 578 `.w8` + 578 `.w32` dynamic tag checks + cold joins, un-inlined LE codecs & `g`, tagged `UInt8`/`UInt32`/`UInt64` |
| **Lean `String`** | `utf8ByteSize`, `getUTF8Byte`, `push`, `append`, `.rodata` string literals | `String` unboxes to `ByteArray` → `Array UInt8` | `UInt8`, `Nat` | Suffers exact same dynamic `.w8` tag dispatch + cold join as `ByteArray` |
| **`sfib` / `gcd`** | `sfibGo` / `gcd` (pure `Nat` loops) | None | `Nat` (`< 2^63`) | Already near-optimal (`gcd` 216 ns, `sfib` 40.7 ms); untouched / zero regression |

### 1.3 Why Dynamic `ArrayInline` Is Structurally Dead-Ended

Today, Lean 4's `structure ByteArray where data : Array UInt8` and `structure String where toByteArray : ByteArray` unbox during `Lam.erase` into polymorphic `Lam.Prim.arr` ([Lam/Erase/Term.lean:347-363](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Lam/Erase/Term.lean#L347-L363)). To compensate for losing static element types at erasure, [Cfg/Rc/ArrayInline.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Cfg/Rc/ArrayInline.lean) (`1,285` LOC + `7,510` LOC proof in [Cfg/Rc/Proof/Array/Inline.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Cfg/Rc/Proof/Array/Inline.lean)) guesses element kinds at LIR time via `FieldTree` and STILL must emit **7–14 basic blocks per access**:

```text
Current ArrayInline expansion of `arrSet dst arr idx val` (1 site = 8+ blocks, 5 branches):
  b0:  t0 := idx >>> 1; br (arr & 1 != 0) -> trap else b1
  b1:  len := load64 [arr+8]; br (t0 >= len) -> trap else b2
  b2:  tag := load16 [arr+2]; br (tag != 0x7F04) -> bSlow else b3     <-- runtime kind dispatch!
  b3:  chk := val & maskNotU32; br (chk != 1) -> bSlow else b4       <-- runtime promotion guard!
  b4:  rc  := load32 [arr+4]; br (rc != 0) -> bSlow else b5          <-- per-iteration RC check!
  b5:  raw := val >>> 1; store32 [arr+24+4*t0], raw; jmp join(arr)   <-- untagging + merge!
  bSlow: tRes := call rt_rc_arr_set(arr, idx, val); jmp join(tRes)   <-- OPAQUE COLD CALL JOIN!
  join(dst): ...  <-- ALL GVN/LICM/range/length/alias facts POISONED here!
```

Even when `FieldTree` guesses right 100% of the time, the **`bSlow -> join`** edge is an opaque runtime call that **destroys LIR GVN, LICM, length hoisting, BCE, and value-range tracking at every single `arrGet` and `arrSet`**!

With the 3 pillars below, the exact same `arrSet` inside a loop becomes **1 instruction** (with hoisted `len`/`test $1` and loop-entry `ensureUnique`):

```text
Target expansion of static `.packed .w32` `arrSetUniq` + raw `UInt32` (after Pillars 1–3):
  (preheader: ensureUnique(arr) ONCE; test $1, arr; len := load64 [arr+8]; guard limit <= len)
  loop body:  store32 [arr + 24 + 4*idx], val_raw     <-- 1 instruction, 0 branches, 0 joins!
```

---

## 2. The Three Battle-Tested Pillars

```mermaid
flowchart LR
  P0["Post-Prune sb/ixcc\n(FirOpt + Fir.Shape + Cfg.Rc.Raw + Own.Plain.uniq)"]
  P1["Pillar 1 (Phase 1)\nCertified FIR Small-Helper Inlining\n+~615 LOC"]
  P2["Pillar 2 (Phase 2)\nUnboxed UInt8/32/64 + Static ElemKind\n(ByteArray/String/.w32/.w64)\n+~1,700 LOC / -~8,700 LOC deleted"]
  P3["Pillar 3 (Phase 3)\njp @unique + arrSetUniq + Loop-Entry\nensureUnique + Clean BCE & SROA\n+~1,250 LOC / -~400 LOC deleted"]
  P0 --> P1 --> P2 --> P3
```

---

### Pillar 1 — High-Level Certified FIR Small-Helper Inlining (Modeled on Lean 4 `LCNF.Simp` / GHC `Inline`)

#### 1.1 Exact IR Placement: Inside `Own.Plain.FirOpt` (NOT ANF, NOT LIR)

| Candidate IR Placement | Verdict | Technical Rationale |
|---|---|---|
| `Anf.Inline` (P3) | **Rejected** | Runs before `DeadParam`, `UnboxProd`, and `SpecInline`; `for`-loops (`Id.run do`) and `UInt32`/`GetElem!` wrappers inflate node counts past `Budgets.size = 128` / `160`; hits `Anf.Walk.maxCopy`/`maxWalkWork` caps on large callers (`blake3.compress`, `aes.encryptBlock`, `stark-key-validate.readGraphNode`); requires certificate `Inline.Round` entries. |
| `Lir.Opt.Inline` | **Rejected** | Runs *after* `Own.Plain` and `ArrayInline`, when every `arrGet`/`arrSet` has already exploded into 7–14 blocks (making `blake3.g` ~180 blocks instead of 24 FIR nodes!) and after ownership/borrow/uniqueness/shape analyses have already frozen cross-call boundaries. |
| **`Own.Plain.FirOpt`** (`Fir → Fir`) | **Selected** | Runs deterministically right after `UnboxProd` and before `SpecInline → Sink → NatDemand → AlphaRename` ([FirOpt.lean:29-30](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Own/Plain/FirOpt.lean#L29-L30)). **Zero certificate format changes** (`RcReplay.runFrontUnified` and `RawReplay.runFrontRaw` already call `FirOpt.run` before `Certificate.admit`!). Exposes inlined bodies to `SpecInline`, `Sink`, `NatDemand`, `Own.Plain.Live` (`@borrowed`/`@unique`), `Fir.ShapeInfer`, and `Cfg.Rc.Raw`! |

Exact updated `FirOpt.run` schedule:
```lean
def run (P : Program) : Program :=
  AlphaRename.run (NatDemand.run (Sink.run (SpecInline.run
    (SmallInline.run (UnboxProd.run (CafHoist.run (Sink.run P)))))))
```
*(Because `AlphaRename.run` already runs last, `SmallInline` only needs simple offset shifting `varOff + v` and `joinOff + j` during splicing—zero complex name-capture avoidance!)*

#### 1.2 Exact Heuristic (Total, Non-Recursive, Strictly Budgeted)

1. **Non-recursive DAG detection (`nonRecFuns : Src.NatSet`, ~35 LOC):**
   - Compute direct call edges `f → g` (from `.call g` and `.tcall g`). Run bounded iterative reachability or topological peel (eliminating any function on a cycle, including self-recursion and mutual recursion). Only non-recursive callees are ever eligible.
2. **Eligibility predicate for callee `g` (`canInline`, ~25 LOC):**
   - `g ≠ f`, `g ∈ nonRecFuns`, `g.params.length == args.length`, `allDistinct (g.params.map (·.1))`, and NO recursive join points inside `g` unless single-use (prevents duplicating inner loops across multiple call sites unless `callCount[g] == 1`).
   - **Small-body rule:** `g.body.size ≤ 48` FIR nodes (captures `blake3.{rotr32, g, getByteOrZero}`, `aes.{xtime, mul2..14}`, `stark-key-validate.{readU8, readU16LE, readU32LE, pushU16LE, pushU32LE}`, `array-qsort.swapIfInBounds`), **OR**
   - **Single-use rule:** `callCount[g] == 1 && !P.exports.contains g && g.body.size ≤ 200` (zero code duplication! Captures single-call helpers like `aes.{subBytes, invSubBytes, shiftRows, invShiftRows, mixColumns, invMixColumns, copyBlock}`, `fannkuch.{reversePrefix, rotateLeft, copyArray, resetCount}`, `blake3.round` when called once or small loop bodies).
   - **Hard caller & program ceilings (preventing `Certificate.admit` budget overflow!):**
     - Per-caller cap: `callerSize' ≤ 1200` FIR nodes (checked incrementally as each call site is spliced).
     - Program-wide growth cap: total nodes added across the program `≤ max 4096 (P.nodes / 2)` (guarantees `paramTotal ≤ maxParamTotal` and `capturedWork ≤ maxCapturedWork` remain comfortably bounded).
3. **Two bottom-up rounds (`rounds := 2`):**
   - Round 1 inlines leaves (`rotr32`, `xtime`, `getByteOrZero`, `readU8`, `readU16LE`) into mid-level helpers (`g`, `mul2..14`, `blockWords`, `readU32LE`).
   - Round 2 inlines `g` into `round`, `mul2..14` into `mixColumns`/`invMixColumns`, and `readU32LE` into `readGraphNode`.
4. **Zero-duplication CPS join-point splicing (Lean 4 `LCNF` / Kennedy pattern):**
   - For tail call `.tcall g as`: bind arguments `p_i' := as[i]` and splice shifted `g.body` directly (keeping `g`'s `.ret`/`.tcall` intact!).
   - For non-tail `.bind x (.call g as) k`:
     - **Fast straight-line case** (when `g.body` has a single terminal `.ret a` and no `.tcall`): inline `g.body` directly into `k`, replacing `.ret a` with `.bind x (.arg a) k` (zero extra `jp`!).
     - **General branching case**: emit a single **non-recursive** join point:
       ```text
       jp j_ret [x] (rec := false)
         k
         (bind p_0' := as[0]; ...; splice(g.body, ret a ↦ jmp j_ret [a], tcall h bs ↦ bind r (call h bs) (jmp j_ret [r])))
       ```
       Continuation `k` is **never duplicated**, even if `g.body` has 10 return paths!

#### 1.3 Exact `Sim Eq` Proof Structure (CompCert `Inliningproof` Pattern) & Certificate Impact

- **Proof module:** `IxCC/IxCC/Own/Plain/Proof/SmallInline.lean` (~320–400 LOC).
- **CompCert `Inliningproof`-style decoupling (0 proof churn when tuning heuristics):**
  - Separate the untrusted **inlining oracle** (`funenv : FunId → Option Fir.Fun`, recording which non-recursive callees are eligible) from the syntactic expansion pass (`expandCode fenv`).
  - Prove simulation once for **any** valid acyclic `fenv` (`∀ g fd, fenv g = some fd → P.fun? g = some fd`), so future heuristic tweaks (`maxInlineSize`, single-use cap, rounds) cost **0 proof lines**.
  - Prove non-interference via a single **shift-offset invariant** (`all caller vars < off`, `all shifted callee vars ≥ off`, giving `x < off → off + y ≠ x` in 1 line of `omega`) instead of threading substitution maps through every constructor case!
- **Clock map:** In [Fir/Semantics.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Fir/Semantics.lean#L10-L15), entering `.call`/`.tcall` charges `1` tick, while jumping to a non-recursive `.jp` charges **`0` ticks**!
  - **`forward` direction:** Every source run in `k` ticks is matched by the inlined program in `≤ k` ticks (`eval_splice_forward`), because each eliminated call saves 1 tick.
  - **`timeout` direction:** Because each round only inlines non-recursive callees (at most `M = maxCallsInBody P` inlined call sites per original tick), if the inlined program terminates in `k` ticks, the original terminates in `≤ (M + 1) * (k + 1)` ticks (`eval_splice_not_timeout`).
  - Composes cleanly in 3 lines inside [Own/Plain/Proof/FirOpt.lean:41-67](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Own/Plain/Proof/FirOpt.lean#L41-L67) via `Sim.comp`!
- **Certificate & TCB impact:** **ZERO.** `RcReplay.runFrontUnified`, `RawReplay.runFrontRaw`, `RcRawCert`, and `.ix.cert` are completely unchanged (`FirOpt.run` already runs deterministically before `admitRaw`).
- **Budget:** ~200 LOC impl (`Own/Plain/SmallInline.lean`) + ~350–400 LOC proof (`Own/Plain/Proof/SmallInline.lean`) + ~15 LOC wiring = **~565–615 LOC total**.

---

### Pillar 2 — Unboxed Fixed-Width Machine Scalars (`UInt8`/`UInt32`/`UInt64`) + Static `ByteArray` / `String` / Typed Array Ops

#### 2.1 Architectural Decision: `Fir.Shape` + Extended `Cfg.Rc.Raw` vs. Full Typed FIR

| Criterion | **Option (a): `Fir.Shape` + Extended `Cfg.Rc.Raw` (Worker-Wrapper Boundary Coercions at `Cfg.Rc → Lir`)** | Option (b): Full Typed FIR (`Fir.Syntax` / `Own.Plain` Carrying `Rep` & `ElemKind`) |
|---|---|---|
| Changes to `Src`, `Lam`, `Anf`, `Fir.Syntax`, `Own.Plain.Syntax` | **ZERO (0 LOC)** | Massive rewrite across 5 IRs (`~3,500+` LOC) |
| Changes to `IxCCGrounding` & `IxCCCorrect` | **ZERO (0 LOC)** | Must re-prove grounding & shape hooks (`~1,000+` LOC) |
| Changes to `RcRawCert` / JSON / `.ix.cert` format | **ZERO (0 LOC)** (`Cfg.Rc.Raw.withLayout` is deterministically recomputed on replay!) | New cert schema + JSON/binary codecs + roundtrip proofs |
| Unboxes `UInt8`, `UInt16`, `UInt32`, `UInt64` in registers? | **Yes — 100%** (reuses `Shape.slot`, `Cfg.Rc.Raw`, `RawWords`, `Lir.BinOp` `.w8`/`.w32`/`.w64`) | Yes |
| Gives `ByteArray` & `String` static `.packed .w8` (zero tag dispatch, zero cold join)? | **Yes — 100%** (`Shape.arr (.word .w8) _`, zero new `Src`/`Lam` prims!) | Yes |
| Gives `Array UInt32` & `Array UInt64` static `.packed .w32`/`.w64` for free? | **Yes — 100%** (exact same `Shape.elemKind` mechanism!) | Yes |
| Total New LOC (impl + proof) | **~1,700 LOC** (and **deletes ~8,700 LOC** of dynamic `ArrayInline`/adaptive cruft!) | ~5,500–7,000 LOC |

**Verdict: Option (a) wins decisively.** It completes the exact architecture already started in [Shape/Basic.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Shape/Basic.lean), [Fir/Shape.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Fir/Shape.lean), and [Cfg/Rc/Raw.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Cfg/Rc/Raw.lean) with **zero frontend/grounding/cert-schema churn**.

#### 2.2 Part 2A — Unboxed `UInt8`/`UInt16`/`UInt32`/`UInt64` via Extended `Cfg.Rc.Raw`

Four surgical extensions to the existing `310`-LOC [Cfg/Rc/Raw.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Cfg/Rc/Raw.lean) + [Rt/Lower.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Rt/Lower.lean):

1. **Width-indexed `RawLayout` (`Cfg/Rc/Syntax.lean` + `Cfg/Rc/Raw.lean`):**
   - Generalize `RawLayout`:
     ```lean
     structure RawLayout where
       /-- Raw fixed-width scalar registers per function (`v ↦ w`, holding untagged `n < 2^w.bits`). -/
       vars : Src.NatMap (Src.NatMap Src.Width) := .leaf
       /-- Raw return width for internal (non-exported) functions. -/
       rets : Src.NatMap Src.Width := .leaf
       /-- Static packed/boxed array element kinds per function (`v ↦ ElemKind`), from `Fir.Shape`! -/
       arrs : Src.NatMap (Src.NatMap Rt.Rc.Array.ElemKind) := .leaf
       /-- Static array return element kind for internal functions. -/
       arrRets : Src.NatMap Rt.Rc.Array.ElemKind := .leaf
     ```
   - `seedFun` reads `Shape.slot σ` for ALL widths (`.raw .w8`, `.raw .w16`, `.raw .w32`, `.raw .w64`), not just `.raw .w64`, and reads `Shape.elemKind e` for every `.arr e _`.
   - Internal (non-exported) functions may take AND return raw scalars (`UInt8`/`UInt32`/`UInt64`) and static packed arrays; exported functions retain the tagged SysV ABI (`exportOk`).
2. **Inline boundary coercions (`box`/`unbox`) instead of all-or-nothing demotion (`Rt/Lower.lean`):**
   - **Key insight (Lean 4 `IR.Boxing` / GHC Worker-Wrapper):** Never demote a hot `UInt32`/`UInt8` register just because one cold site stores it in a polymorphic constructor (like `GraphNode.const lo hi` in `stark-key-validate`) or converts `.toNat` for a `Nat` index (`(s.get! i).toNat` in `aes`).
   - Instead, `Rt.Lower` inserts 1-instruction inline coercions ONLY at mismatched boundaries:
     - `raw w → tagged` (for `w ∈ {.w8, .w16, .w32}`): `retag r` = `lea [r + r + 1]` (**1 cycle, never overflows!**). For `w = .w64`: existing `checked64`.
     - `tagged → raw w`: `shr r, 1` (and `& (2^w - 1)` when source is `ofNat` / unbounded `Nat`; no mask when `Fir.Shape` already certifies `< 2^w`).
   - Because every raw register holds a `Nat` literal `< 2^w.bits`, it is **always an immediate** in `Own.Plain` (`imm`), so `Own.Plain.Live` already emits **zero `inc`/`dec`** on it!
3. **Direct native x86 `.w8`/`.w16`/`.w32`/`.w64` emission in `Rt/Lower.lean`:**
   - Replace `LowerRep.wordRaw64` with width-parametric `LowerRep.wordRaw (w : Src.Width)`:
     - `add`, `sub`, `mul`, `and`, `or`, `xor`: emit `.bin op w.lir a b` directly! (At `.w32`, `Xv.Select.Rules` emits single-insn `addl`, `subl`, `imull`, `andl`, `orl`, `xorl`, which x86-64 automatically zero-extends to 64 bits! At `.w8`, `and`/`or`/`xor`/`shr` don't even need a `movzx` because operands are already zero-extended in `[0, 256)`!)
     - `shiftLeft`, `shiftRight`: at `.w32`/`.w64`, x86 masks the shift count modulo 32/64 in hardware (matching `Src.WordOp.eval`!). Emit `.bin .shl/.shr .w32/.w64 a b` directly (**1 instruction, zero `and 31` needed for `.w32`/`.w64`**)!
     - `div`, `mod`: `divModRaw w` (zero-divisor guard + `.bin .udiv/.urem w.lir a b`).
     - `convert w'`: widening (`w.bits ≤ w'.bits`) is a **0-instruction copy** (`.arg a`); narrowing is 1 `and` (`0xFF`/`0xFFFF`) or 32-bit `mov` (`.bin .and .w32 a 0xFFFFFFFF`).
     - **Direct comparisons on raw words (`natBeq`/`natBle`/`natBlt`):** Allow `primitive` and `fusedSwitch` when both operands are raw (any widths, since all raw words are zero-extended unsigned 64-bit values!). `if arr[i]! < pivot` in `array-qsort` becomes a single `cmpl %pivot, 24(%arr, %i, 4)` + `jae`!
     - **Direct native `ror`/`rol` folding (`Lir/Opt/Sym.lean` — 15 LOC):** On untagged `.w32`/`.w64` registers, `(x >>> c) ||| (x <<< (32 - c))` matches directly to `.bin .ror .w32 x c` → **`rorl $c, %reg`** (1 instruction!). All ~650 LOC of fragile tagged-rotate `(x | 1) - 1` matching in `Sym.lean`/`Gvn.lean`/`Arith.lean` can be **deleted**!
4. **Lift `rawFree` and enable `Raw.withLayout` on the Array Route:**
   - In [Recheck/Rc/Replay.lean:227](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Recheck/Rc/Replay.lean#L227) and [Recheck/Rc/RawReplay.lean:260](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Recheck/Rc/RawReplay.lean#L260), enable `Cfg.Rc.Raw.withLayout fir candidate₀` unconditionally (whether `fir.hasArrPrim` is true or false!).
   - In [Cfg/Rc/Proof/Array/BasicSteps.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Cfg/Rc/Proof/Array/BasicSteps.lean) & `ControlSteps.lean`, thread `RawWords` alongside `FusedWords` across `ArrActivation` (pure mechanical framing via `RawWords.insert_tagged` / `RawWords.insert_raw`, reusing the existing `866`-LOC `Bridge/{RawWords,RawSlots,ScalarRaw}.lean` proofs directly!).

#### 2.3 Part 2B — Static `ByteArray` & `String` (`.packed .w8`) + Typed Arrays (`.packed .w32`/`.w64`) via `Fir.Shape`

1. **Wire `ArrOk` into `Fir.ShapeInfer` (~60 LOC — completing the existing TODO at [Fir/ShapeInfer.lean:40-46](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Fir/ShapeInfer.lean#L40-L46)):**
   - Add `arrShape` transfer function to `ShapeInfer.rhsShape` for all 12 `Src.ArrOp`s (`empty`, `replicate`, `size`, `get`, `set`, `push`, `pop`, `append`, `extract`, `copySlice`, `ofList`, `toList`).
   - Add `ArrOk.ofList` / `ArrOk.toList` rules to [Fir/Shape.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Fir/Shape.lean#L201-L219) (~20 LOC + ~40 LOC proof in `Fir/Proof/Shape.lean`), so array literals like `aes.sbox : ByteArray := ⟨#[0x63, ...]⟩` and `blake3.iv : Array UInt32 := #[...]` infer `.arr (.word .w8) none` and `.arr (.word .w32) none` directly!
   - Add `ShapeInfer`'s `flowsOk` demotion loop (~40 LOC): any `arr` flowing into an `.arr .any` (truly polymorphic) position demotes to `.boxed` (`ElemKind.boxed`), guaranteeing `Fir.Rep.flowsOk P sc = true` for every program.
   - **Zero `Src`/`Lam`/`Anf` changes needed for `ByteArray` or `String`:**
     - `ByteArray` unboxes to `Array UInt8` → every `ByteArray` variable gets `Shape.arr (.word .w8) _` → `ElemKind.packed .w8` (`tag = 0x7F02`, `scan = 0`)!
     - `String` unboxes to `ByteArray` → `Array UInt8` → every `String` variable (and every `.rodata` string literal, which ALREADY has physical header `tagByteArray = 0x7F02`, `scan = 0`, `rc = INT32_MIN` in [Rt/Rc/Array/Layout.lean:123](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Rt/Rc/Array/Layout.lean#L123)!) gets `ElemKind.packed .w8` **for free**!
     - `Array UInt32` gets `ElemKind.packed .w32` (`tag = 0x7F04`, `scan = 0`) **for free**!
     - `Array UInt64` gets `ElemKind.packed .w64` (`tag = 0x7F03`, `scan = 0`) **for free**!
2. **Static-Kind Lowering in `Cfg.Rc.ArrayNative` + `ArrayInline` (ZERO Tag Dispatch, ZERO Promotion, ZERO Cold `arrGet` Join!):**
   - For every array variable `arr` with statically certified `k = P.raw.arrKind f arr` (guaranteed by `Fir.Proof.Shape.checkSound` + `flowsOk`):
     - **`arrGet dst arr idx` (at `.packed .w8` / `.w32` / `.w64`):**
       - Emits ONLY:
         1. `br .tnz arr 1 -> trap` (empty check)
         2. `len := load64 [arr+8]; br .uge idx_raw len -> trap` (bounds check)
         3. `dst := load k.width .zero [arr + 24 + idx_raw * k.scale]` (if `dst` is raw — **0 retagging!** — or `retag` if `dst` is tagged)
       - **ZERO tag load! ZERO 3-way dispatch! ZERO cold `rt_rc_arr_get` call! ZERO merge block!**
       - Fused `arrGet + inc` is obsolete for packed kinds because `Own.Plain` already knows `.word w` / `Nat` loads are immediates (`NatDemand` + `Shape.immediate`)!
     - **`arrSet dst arr idx val` (at `.packed .w8` / `.w32` / `.w64`):**
       - Emits ONLY:
         1. `br .tnz arr 1 -> trap`
         2. `len := load64 [arr+8]; br .uge idx_raw len -> trap`
         3. `rc := load32 [arr+4]; br .ne rc 0 -> bCopy` (removed completely by Pillar 3 when `@unique`!)
         4. `store k.width [arr + 24 + idx_raw * k.scale], val_raw; jmp join(arr)`
         5. `bCopy: call Ops.set k (arr, idx_raw, val_raw); jmp join(res)` *(direct static-kind copy — NEVER calls dynamic promotion!)*
       - **ZERO tag load! ZERO 3-way dispatch! ZERO `fitMask` check! ZERO promotion!**
     - **`arrPush dst arr val` (at `.packed .w8` / `.w32` / `.w64`):**
       - Emits ONLY: empty/rc/cap fast check + `store k.width [arr + 24 + sz * k.scale], val_raw` + `sz+1`, cold `Ops.push k` fallback (direct static kind, zero promotion!).
     - **`arrSize`, `arrEmpty`, `arrCopySlice`, `arrExtract`, `arrOfList`, `arrToList`:**
       - Dispatch statically to `Ops.* k` (`u8KindFns` / `u32KindFns` / `u64KindFns` / `boxed`)!
       - In particular, **`ByteArray.copySlice` / `String.append`** (`stark-key-validate.pushBytes`, `readBytesN`) dispatch straight to `Ops.copySlice (.packed .w8)` with zero tag checks!
3. **Massive Cruft Deletion Unlocked by Pillar 2 (Step 2.2):**
   - Once static `ElemKind` covers all monomorphic arrays and `.arr .any` uses `.boxed` (matching `plans/ONE-PIPELINE.md` §2.5):
     - **DELETE** `FieldTree`, `ValKind`, `AbsVal`, `inferFuncHints`, `inferProgramHints` in [Cfg/Rc/ArrayInline.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Cfg/Rc/ArrayInline.lean#L49-L645) (**−595 LOC**).
     - **DELETE** multi-kind dispatch chains (`mkGetDispatch`, `mkGetIncDispatch`, `mkSetDispatch`, `mkPushDispatch`) in [Cfg/Rc/ArrayInline.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Cfg/Rc/ArrayInline.lean#L705-L930) (**−350 LOC**) and their multi-kind proofs in [Cfg/Rc/Proof/Array/Inline.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Cfg/Rc/Proof/Array/Inline.lean) (**−4,500+ LOC**).
     - **DELETE** all 16 adaptive runtime widening/promotion/cross-kind-copySlice procedures (`widenU8ToU32..copySliceAny`) in [Rt/Rc/Array/Wrappers.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Rt/Rc/Array/Wrappers.lean) (**−550 LOC**) and their proofs in `Rt/Rc/Array/Proof/UnifiedAdaptive*.lean` (**−2,500+ LOC**).
     - **DELETE** fragile tagged-rotate pattern matching (`matchTaggedRotate32*`) in `Lir/Opt/{Sym,Gvn}.lean` + `Lir/Proof/Opt/Arith.lean` (**−650 LOC**).

---

### Pillar 3 — Loop-Hoisted `ensureUnique` + Static `@unique` Array Mutation + Clean BCE & Fixed-Array Forwarding

*(Modeled on Perceus/Koka uniqueness hoisting + MLton monomorphic representation)*

After Pillars 1 + 2, `arrGet` already has **0 branches in its hot path after LICM** and **0 cold joins**, and all `UInt8`/`UInt32`/`UInt64` math is native 1-instruction x86. The **ONLY remaining overhead** in K4 loops is:
1. Per-iteration `rc == 0` checks + cold `Ops.set` joins inside mutating loops (`nsieve`, `fannkuch`, `array-qsort`, `aes`, `blake3`),
2. Per-iteration bounds checks `idx < len` where `len` is loop-invariant (`nsieve`, `fannkuch`, `aes`, `blake3`),
3. Memory traffic on small constant-index local arrays (`blake3`'s 16-word `st` and `aes`'s 16-byte `st`), and
4. Rare polymorphic array helpers called at two different element widths (if any exist outside K4).

#### 3.1 Part 3A — Join-Point `@unique` Propagation + `arrSetUniq` + Loop-Entry `ensureUnique`

1. **Propagate `@unique` through `Own.Plain` join points (`Own/Plain/{Syntax,Owned,Live}.lean`, ~100 LOC impl + ~180 LOC proof):**
   - Today [Own/Plain/Owned.lean:364](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Own/Plain/Owned.lean#L364) (`Ctx.enter`) drops `uniq` for all join parameters (`uniq := interSet Γ.imm Γ.uniq`), breaking uniqueness on every Lean `for`-loop (`Id.run do` in `fannkuch`, `aes`, `blake3`, `nsieve`, `array-qsort`)!
   - Extend `Own.Plain.Code.jp` (or a side table `JUniq := Src.NatMap (List Bool)` inside `Own.Plain.Owned`) with a `uniqParams : List Bool` mask per join point:
     - `Ctx.enter` initializes `uniq := interSet Γ.imm Γ.uniq ∪ { p_i | uniqParams[i] = true }`.
     - `.jmp j as` checks `takeOwnedUniqueArgs (replicate n false) uniqParams as` — reusing the **EXACT SAME** proved helper as `.call`/`.tcall`!
   - Update `Live.refineUniqCode` ([Live.lean:1077-1080](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/Own/Plain/Live.lean#L1077-L1080)) to seed join params as unique and clear any position jumped to with a non-unique argument (fixed-point, identical to function `UniqSigs`!).
2. **Loop-Entry `ensureUnique` Action (`Own.Plain.Action.ensureUnique`, modeled on Perceus/Koka uniqueness hoisting — ~150 LOC impl + ~280 LOC proof):**
   - Add one action variant `| ensureUnique (x : Var)` to `Own.Plain.Action` (or a dedicated `Own.Plain.Code.ensureUnique (x : Var) (k : Code)`):
     - **Abstract semantics (`Own.Plain.Semantics`):** If `ρ[x] = .loc l` is an array cell with `rc > 0` (shared or immortal `.rodata`!), allocates a fresh unique copy cell `l'` with identical elements, drops 1 ref on `l`, and rebinds `x ↦ .loc l'`. If `rc == 0` or immediate (`1`), **pure no-op**! Because `readback l' = readback l`, **`eraseCode` simply erases `ensureUnique` (`Sim Eq id`)!**
     - **Ownership rule (`Own.Plain.Owned`):** Requires `Γ.tokens x == 1` (owned, not borrowed), releases epoch borrows (`Γ.release`), and sets **`Γ.uniq := Γ.uniq.insert x`**! (Safety guarantee for `.rodata` immortal strings/tables: immortal cells have `rc = INT32_MIN ≠ 0`, so `ensureUnique` ALWAYS copies them before any mutation — zero UB or read-only page faults!)
     - **Untrusted placement in `Own.Plain.Live`:** For any recursive `jp j` or self-tail-recursive function `f` whose owned array parameter `a` is mutated by `arrSet` and looped back as the mutated result `a'`:
       - Insert `ensureUnique a` **ONCE** right before entering `jp j` (or in a 1-hop entry wrapper before `tcall f_worker` when `f` has a non-unique caller), marking `a` as `@unique` on `jp j` / `f_worker`!
     - **Runtime expansion in `ArrayInline` (3 blocks, reuses proved `Ops.copy k`!):**
       ```asm
       test  $1, arr           ; empty immediate? -> .done
       jnz   .done
       cmpl  $0, 4(arr)        ; unique (rc == 0)? -> .done (99.9% taken!)
       je    .done
       call  rt_rc_arr_copy_k  ; cold: clone cell + dec old (reuses proved Ops.copy k!)
       .done:
       ```
3. **Zero-RC-Check `arrSetUniq` (`Cfg/Rc/ArrayNative.lean` + `ArrayInline.lean`, ~80 LOC impl + ~200 LOC proof):**
   - A 40-LOC deterministic pass `Cfg.Rc.ArrayUniq.collect` replays `Own.Plain.checkOwned`'s `Γ.isUniq` at each `bind y (.prim (.arr .set) [arr, idx, val])` (**zero new certificate fields!**).
   - When `Γ.isUniq arr = true` (proved `rc == 0` at runtime by `Own.Plain.Proof.Owned.checkCode_sound`!), `ArrayInline` emits **`arrSetUniq`**:
     ```asm
     test  $1, arr              ; empty -> trap (hoisted out of loop by LICM!)
     jnz   .trap
     cmp   8(arr), idx_raw      ; bounds -> trap (eliminated by Pillar 3B!)
     jae   .trap
     store k.width [arr + 24 + idx_raw * k.scale], val_raw
     ; dst := arr (ZERO cmpl [arr+4], 0! ZERO cold call! ZERO merge join!)
     ```
   - **Immediate domino effect:** `arrSetUniq` has **NO cold `bSlow` call and NO merge block**, never modifies the `arr` pointer, and never modifies `arr.size` (`[arr + 8]`)! Existing `Lir.Opt.Licm` + `Lir.Opt.Gvn` immediately hoist `test $1, arr` and `len := load64 [arr + 8]` out of EVERY mutating loop in `nsieve`, `fannkuch`, `aes`, `blake3`, `array-qsort`, and `stark-key-validate`!

#### 3.2 Part 3B — Clean Bounds-Check Elimination (BCE) & Constant-Offset Forwarding / Fixed-Array SROA

Once Pillar 2 + Pillar 3A remove cold joins from `arrGet` and `arrSetUniq`, BCE and register promotion become **tiny, textbook LIR passes** (total ~320 LOC impl + ~450 LOC proof):

1. **Free BCE from Existing `Lir.Opt.Gvn` (0 new LOC):**
   - Loops bounded by `arr.size` (`for i in [0:arr.size]` in `array-qsort.{isSorted,checksum}`, `stark-key-validate.pushBytes`, `blake3.toHex`): `len := load64 [arr + 8]` is hoisted once, the loop condition `br .ult i len` establishes `i < len`, and existing `Lir.Opt.Gvn` folds `br .uge i len trap` to a direct jump!
2. **Preheader Loop-Bound Guard (`Lir/Opt/Licm.lean`, ~150 LOC impl + ~220 LOC proof):**
   - For loops whose induction variable `i` satisfies `i < limit` (loop-invariant `limit`, e.g. `nsieve.markMultiples` `j < m`, `fannkuch.rotateLeft` `i < r`, `aes` `i < 16`) and whose body contains `br .uge i len trap` (with loop-invariant `len` and `i` unsigned-monotone):
   - Emit a 2-way preheader guard `if limit ≤ len then fast_loop (no BCE) else orig_loop` (a single clean preheader version; `fast_loop` drops `br .uge i len trap` statically!).
   - For constant-index straight-line blocks (`blake3.round` indices `0..15`, `aes.shiftRows`/`mixColumns` indices `0..15`), hoist one `br .ult len K trap` (`K = 16`) before the block and fold all `0..K-1 < len` checks in `Gvn` (~50 LOC)!
3. **Typed Constant-Offset Store-to-Load Forwarding & DSE (`Lir/Opt/Gvn.lean`, ~80 LOC impl + ~150 LOC proof):**
   - Extend `Gvn`'s existing 64-bit constant-offset store-to-load forwarding to `.w32` and `.w8` loads/stores at `[base + disp]` (`disp ≥ 24`) when no intervening aliasing store or call occurs.
   - **Impact on `blake3.round` (and `aes.shiftRows`/`mixColumns`):** After Pillar 1 inlines `g` into `round`, all 8 `g` calls operate on constant offsets `24 + 4*0 .. 24 + 4*15` off unique `st` with ZERO calls and ZERO branches! Store-to-load forwarding promotes all intermediate `st[0..15]` updates into **pure GPRs**, cutting `64` memory ops/round to just `16` initial loads + `16` final stores (and if `round` is inlined into `compress`, `st` stays in registers/stack across all 7 rounds — matching Rust's 16-insn `g`!).
4. **Optional Tiny Polymorphic-Array Monomorphizer (`Anf.Specialize` or `FirOpt`, ~80 LOC — ONLY if needed):**
   - On all 6 K4 benchmarks, every array variable is already monomorphic after Pillar 1 inlining. Only trigger a tiny 2-kind specialization if a real workload passes both `Array UInt8` and `Array UInt32` to the same large un-inlined helper (gated behind Go/No-Go Checkpoint #3!).

---

### 2.4 Proof-Structuring Principles Borrowed from CompCert (Concepts Only — Zero Code)

A core reason Wave 5/6 accumulated ~13k LOC of cruft was proving ad-hoc low-level rewrites directly over concrete syntax instead of factoring proofs through clean abstract-interpretation / translation-validation interfaces. Across Pillars 1–3, we deliberately adopt **four proven CompCert proof-structuring patterns** to keep proof LOC 3×–5× smaller than naive direct proofs:

| CompCert Concept | Applied To | How It Shrinks IxCC Proof Complexity |
|---|---|---|
| **`Inliningproof` (`funenv` oracle + disjoint shift-offset invariant)** | **Pillar 1** (`Own/Plain/Proof/SmallInline.lean`) | Proves simulation parametrically over *any* acyclic callee snapshot `fenv` (0 proof changes when tuning size/single-use heuristics) and discharges variable non-interference via `x < off → off + y ≠ x` instead of tracking substitution maps. |
| **`ValueDomain` / `NeedDomain` (`vmatch` concretization + low-bit `nagree` transfer lemmas)** | **Pillar 2** (`Cfg/Rc/Proof/Physical/Bridge/{RawWords,ScalarRaw}.lean`, `Fir/Proof/Shape.lean`) | Replaces per-width bit-twiddling case splits with ONE width-parametric concretization (`RawMatch w v x := ∃ n, v = .lit (.nat n) ∧ n < w.size ∧ x = UInt64.ofNat n`) + ONE `NeedDomain`-style low-`w`-bit agreement lemma (showing `.w32` ALU computes exact low `w` bits and `and`/`or`/`xor`/`shr` preserve `< w.size` with zero extra `movzx` masks!). Keeps `Fir.ShapeInfer` 100% untrusted behind decidable `Fir.Shape.check` + `Cfg.Rc.Raw.rawOk`. |
| **`Selection`-style phase separation (unboxed lowering isolated from regalloc & stacking)** | **Pillar 2** (`Rt/Lower.lean`, `Cfg/Rc/ArrayInline.lean`) | All width lowering, raw comparisons, and inline `retag`/`untag` coercions stay strictly in SSA `Lir` (`Rt.Lower` / `ArrayInline`). `Xv.Select`, `Xv.Alloc`, `Xv.Validate`, and `Xv.Stacking` require **0 LOC of changes** and **0 new register-allocation proofs**! |
| **`CSE` (`Valnum` equation table + sound-by-construction transfer functions / translation validation)** | **Pillar 3B** (`Lir/Opt/{Gvn,Licm,Check}.lean`, `Lir/Proof/Opt/{Mem,Sim}.lean`) | Models `.w32`/`.w8` constant-offset store-to-load forwarding (`MemFact: load w [base + disp] = val`, invalidated on aliasing store/call) and BCE (`RangeFact: u < v`, `limit ≤ len`) as tiny sound-by-construction transfer rules checked by `Lir.Opt.Check` (`~25` LOC in validator, `~100` LOC in `Mem.lean`), keeping the entire GVN/LICM/BCE search **100% untrusted**! |

---

## 3. File-by-File Change Map, LOC Budget & Cruft Deletion Ledger

### 3.1 Additions & Modifications by Phase

| Phase | File Path | Role | Impl LOC | Proof LOC |
|---|---|---|---:|---:|
| **Phase 1** | `IxCC/IxCC/Own/Plain/SmallInline.lean` *(new)* | Certified FIR small/single-use non-recursive helper inliner (2 bottom-up rounds, `jp` continuation) | +210 | — |
| | `IxCC/IxCC/Own/Plain/Proof/SmallInline.lean` *(new)* | `Sim Eq clockMap` proof (`eval_splice_forward`, `eval_splice_not_timeout`, `run_sim`) | — | +400 |
| | `IxCC/IxCC/Own/Plain/FirOpt.lean` & `Proof/FirOpt.lean` | Wire `SmallInline.run` into `FirOpt.run` & compose `Sim` | +5 | +10 |
| **Phase 1 Subtotal** | | | **+215** | **+410** |
| **Phase 2 (Step 2.1)** | `IxCC/IxCC/Fir/Shape.lean` & `Fir/Proof/Shape.lean` | Add `ArrOk.ofList`/`toList` rules + soundness | +25 | +55 |
| | `IxCC/IxCC/Fir/ShapeInfer.lean` | Wire `arrShape` into `rhsShape` + `flowsOk` demotion loop (untrusted) | +110 | — |
| | `IxCC/IxCC/Cfg/Rc/Syntax.lean` & `Cfg/Rc/Raw.lean` | Generalize `RawLayout` to `Src.Width` + `rets` + static `arrs`/`arrRets`; relax `rawFree` | +160 | — |
| | `IxCC/IxCC/Rt/Lower.lean` | Width-parametric `wordRaw w`, raw comparisons, inline `retag`/`untag` boundary coercions | +170 | — |
| | `IxCC/IxCC/Cfg/Rc/ArrayNative.lean` & `ArrayInline.lean` | Accept `P.raw`; emit static-kind `.w8`/`.w32`/`.w64`/`.boxed` fast paths (0 tag dispatch, 0 cold `arrGet` join) | +220 | — |
| | `IxCC/IxCC/Recheck/Rc/{Replay,RawReplay}.lean` | Enable `Cfg.Rc.Raw.withLayout` unconditionally on array route | +10 | — |
| | `IxCC/IxCC/Lir/Opt/Sym.lean` & `Lir/Proof/Opt/Arith.lean` | 15-LOC raw `.w32`/`.w64` `(x >>> c) \| (x <<< (W-c)) → ror` fold + proof | +20 | +40 |
| | `IxCC/IxCC/Cfg/Rc/Proof/Physical/Bridge/{RawWords,RawSlots,ScalarRaw}.lean` | Width-parametric `RawVal w` + narrow word ops + boundary coercions | — | +320 |
| | `IxCC/IxCC/Cfg/Rc/Proof/Array/{Activation,BasicSteps,ControlSteps,Inline,Sound}.lean` | Thread `RawWords` + static `ElemKind` invariant across array physical simulation | — | +600 |
| **Phase 2 Additions Subtotal** | | | **+715** | **+1,015** |
| **Phase 3** | `IxCC/IxCC/Own/Plain/{Syntax,Owned,Semantics,Live,Certificate}.lean` | Join-point `@unique` masks + `ensureUnique` action + untrusted pre-loop insertion | +220 | — |
| | `IxCC/IxCC/Own/Plain/Proof/Owned/*` | Join `@unique` soundness + `ensureUnique` identity refinement | — | +360 |
| | `IxCC/IxCC/Cfg/Rc/ArrayUniq.lean` *(new)* + `ArrayNative.lean` + `ArrayInline.lean` | Replay `checkOwned` `isUniq` → `arrSetUniq` (0 RC check, 0 cold join) + 3-block `ensureUnique` | +160 | — |
| | `IxCC/IxCC/Cfg/Rc/Proof/Array/{BasicSteps,Inline}.lean` | Soundness of `arrSetUniq` and `ensureUnique` (reusing proved `Ops.copy k`) | — | +240 |
| | `IxCC/IxCC/Lir/Opt/{Licm,Gvn}.lean` & `Lir/Proof/Opt/{Mem,Sim}.lean` | Preheader `limit ≤ len` BCE guard, constant-index `len ≥ K` hoist, `.w32`/`.w8` store-to-load forwarding | +240 | +370 |
| **Phase 3 Additions Subtotal** | | | **+620** | **+970** |
| **Grand Total Added (Phases 1–3)** | | | **+1,550** | **+2,395** |

### 3.2 Redundant Complex Code & Heuristics DELETED (Net Negative LOC!)

| Deleted After | File Path | Subsystem Deleted | Impl LOC Removed | Proof LOC Removed |
|---|---|---|---:|---:|
| **Phase 1** | `IxCC/IxCC/Lir/Opt/Inline.lean` | Non-recursive `helperInline` heuristic (keep only `selfInline` for `fib`/`ack`/`tak`) | −120 | −180 |
| **Phase 2 (Step 2.2)** | `IxCC/IxCC/Cfg/Rc/ArrayInline.lean` | Entire untrusted `FieldTree` / `ValKind` / `inferProgramHints` heuristic + multi-kind dispatch chains (`mkGetDispatch`, `mkGetIncDispatch`, `mkSetDispatch`, `mkPushDispatch`) | −945 | — |
| **Phase 2 (Step 2.2)** | `IxCC/IxCC/Cfg/Rc/Proof/Array/Inline.lean` | Multi-kind adaptive dispatch & promotion inline proofs (`7,510 → ~2,500` LOC) | — | −5,000 |
| **Phase 2 (Step 2.2)** | `IxCC/IxCC/Rt/Rc/Array/Wrappers.lean` + `Proof/UnifiedAdaptive*.lean` | 16 dynamic adaptive widening/promotion/cross-kind-copySlice runtime procs + adaptive proofs | −550 | −2,500 |
| **Phase 2 (Step 2.2)** | `IxCC/IxCC/Lir/Opt/{Sym,Gvn}.lean` + `Proof/Opt/Arith.lean` | Fragile tagged `2v+1` `ror.32` pattern matching (`matchTaggedRotate32*`) | −250 | −400 |
| **Phase 3** | `IxCC/IxCC/Own/Plain/NatDemand.lean` + `Proof/NatDemand.lean` *(optional)* | Evaluate whether `Shape.immediate` supersedes `NatDemand` (`natLor x 0` hack) on all K4 fixtures | *(−212)* | *(−1,245)* |
| **Total Confirmed Deletions** | | | **−1,865** | **−8,080** |
| **NET LOC DELTA (Phases 1–3)** | **All 3 Pillars + Step 2.2 Cleanup** | **Faster, cleaner, strictly simpler compiler!** | **−315** | **−5,685** |

> **Headline Net LOC:** **+3,945 LOC added** vs. **−9,945 LOC deleted** = **~−6,000 NET LOC REMOVED** (and up to **−7,450 NET LOC** if `NatDemand` is retired after Phase 3)!

---

## 4. Certificate, TCB & Grounding Impact

Every invariant of IxCC's formal verification stack is preserved verbatim:

| Verification Component | Impact | Guarantee |
|---|---|---|
| **`IxCCGrounding`** ([IxCCGrounding.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCCGrounding.lean)) | **0 lines touched** | All pillars operate strictly below `Lam.erase` / `Anf` (`Fir → Cfg.Rc → Lir`). Source-to-kernel denotation is untouched. |
| **`IxCCCorrect`** ([IxCCCorrect.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCCCorrect.lean)) | **0 theorem statements changed** | `CompiledSound`, `Tier1`, `VerifySoundShipped` compose automatically via `RcReplay.soundUnified` and `OptReplay`. |
| **`VerifySound` / `VerifySoundShipped`** ([VerifySound.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/VerifySound.lean), [X86/Exe/Cert.lean](file:///home/sam/repos/ix.jcb-ixcc/IxCC/IxCC/X86/Exe/Cert.lean)) | **0 trailer/codec changes in Phases 1–2**; tiny optional `ensureUnique` + `jp` uniq mask in `RawCode` (Phase 3) | Pure kernel-reducible replay; `.ix.cert` v1 layout, `int3` sled, and `checkTrailer` untouched. |
| **`RcReplay` / `RawReplay` / `OptReplay`** | `FirOpt.run` + `Cfg.Rc.Raw.withLayout` already run deterministically on replay; `Fir.ShapeInfer.run` is untrusted and validated by kernel-reducible `Fir.Shape.check` + `Cfg.Rc.Raw.rawOk` | **Zero unverified trust** in `ShapeInfer`, `SmallInline` heuristic, or `Live` placement — every output is checked by a proved validator or proved pass! |
| **Axiom & Extern Hygiene (`check-build-graph`, `check-trusted-externs`)** | **0 `sorry`, 0 custom axioms, 0 foreign symbols, 0 `partial`/`unsafe`/`native_decide`** | Strictly within standard `[propext, Classical.choice, Quot.sound]` across all 12/12 gate executables. |

---

## 5. Per-Benchmark Expected Performance Impact (Phases 1 → 2 → 3)

Baselines are the paired Wave 5 / Wave 6 medians on AMD Ryzen 9 7900 (pinned CPU 2, portable baseline x86-64, zero AVX2/AES-NI) from [ixcc-bench-results.md](file:///home/sam/repos/ix.jcb-ixcc/docs/ixcc-bench-results.md). Peer runtimes are unchanged paired references.

| Benchmark (input) | Current IxCC *(W6 / W5)* | After **Phase 1** *(FIR Inline)* | After **Phase 2** *(Unboxed Scalars + Static Arrays)* | After **Phase 3** *(Hoisted `ensureUnique` + BCE + Forwarding)* | **Lean 4** (`-O3`) | **CompCert** (`3.16`) | **OCaml** (`5.4`) | **Rust** (`-O3`) | **Clang** (`-O3`) | Remaining Structural Gap After Phase 3 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`blake3`** (`4 MiB`) | `85.0 ms` | `~55–65 ms` *(1.4×)* | `~22–28 ms` *(3.4×)* | **`~12–16 ms`** *(**6.0×**)* | `49.4 ms` | `21.6 ms` | `31.9 ms` | `11.4 ms` | `9.85 ms` | **Beats Lean 3.5×, OCaml 2.3×, CompCert 1.5×**; within `1.1–1.4×` of scalar Rust/Clang! *(4-way SSE2 later → `~4 ms`, 2.5× faster than scalar Rust)* |
| **`stark-key-validate`** (`4k`) | `445 ms` | `~310–350 ms` *(1.35×)* | `~120–155 ms` *(3.2×)* | **`~75–95 ms`** *(**5.2×**)* | `333 ms` | `175 ms` | `185 ms` | `38.1 ms` | `45.3 ms` | **Beats Lean 4.0×, OCaml 2.2×, CompCert 2.1×**; remaining `~2×` vs Rust is SSE2 16B copy/eq + `Vec` reserve |
| **`aes`** (`200k blks`) | `1,623 ms` | `~1,050–1,200 ms` *(1.45×)* | `~340–420 ms` *(4.3×)* | **`~200–260 ms`** *(**7.0×**)* | `391 ms` | `569 ms` | `1,066 ms` | `65.5 ms` | `61.3 ms` | **Beats Lean 1.7×, CompCert 2.5×, OCaml 4.6×**; remaining `~3.5×` vs Rust/Clang is 16-lane SSE2 `InvMixColumns` (233 `%xmm` ops) |
| **`fannkuch`** (`10`) | `701 ms` | `~560–610 ms` *(1.2×)* | `~310–360 ms` *(2.1×)* | **`~165–205 ms`** *(**3.8×**)* | `1,159 ms` | `147 ms` | `159 ms` | `164 ms` | `156 ms` | **Beats Lean 6.3×**, ties Rust/OCaml/Clang (`~1.05–1.25×`)! |
| **`nsieve`** (`10`) | `117 ms` | `~115 ms` *(1.02×)* | `~68–78 ms` *(1.6×)* | **`~38–44 ms`** *(**2.9×**)* | `142 ms` | `40.9 ms` | `62.8 ms` | `35.4 ms` | `38.0 ms` | **Beats Lean 3.5×, OCaml 1.5×**, ties CompCert/Clang/Rust (`~1.0–1.15×`)! |
| **`array-qsort`** (`1M`) | `126 ms` | `~110–118 ms` *(1.1×)* | `~75–85 ms` *(1.6×)* | **`~56–64 ms`** *(**2.1×**)* | `116 ms` | `57.8 ms` | `90.0 ms` | `55.8 ms` | `55.3 ms` | **Beats Lean 1.9×, OCaml 1.5×**, ties CompCert/Rust/Clang (`~1.0–1.1×`)! |
| **`K4 Geomean (6)`** | *`1.00×`* | *`~1.25×`* | *`~2.5–2.9×`* | ***`~4.1–4.7×`*** | **Beats Lean `~2.8–3.2×`** | **Beats CompCert `~1.3–1.5×`** | **Beats OCaml `~1.8–2.0×`** | *`~1.6×` (excl. AES SSE2: `~1.25×`!)* | *`~1.6×`* | **Flips IxCC ahead of Lean 4, OCaml, AND CompCert on K4 geomean — AND puts 28-fixture overall geomean ahead of Rust `-O3` & Clang `-O3`!** |
| **`sfib`** (`100M`) | `40.7 ms` | `40.7 ms` | `40.7 ms` | `40.7 ms` | `130 ms` | `120 ms` | `60.0 ms` | `30.2 ms` | `29.3 ms` | Pure `Nat` loop — zero regression |
| **`gcd`** (`4.66e18`) | `216 ns` | `216 ns` | `216 ns` | `216 ns` | `226 ns` | `158 ns` | `212 ns` | `163 ns` | `167 ns` | Pure `Nat` loop — zero regression *(and `UInt64` GCDs get raw 64-bit `div`!)* |
| **Lean `String`** *(UTF-8 byte scans / builders)* | Dynamic `.w8` (10+ blocks/op) | Helpers inlined | **3-insn static `.w8` load, 0 tag checks, 0 cold joins** | **1-insn unique `push`/`set` + hoisted `len` BCE** | ~1.5–3× faster than Lean on pure byte loops | — | ~1.5–2× faster | Within ~1.1–1.3× scalar | Within ~1.1–1.3× scalar | Accelerated **for free** (`String` unboxes to `ByteArray` → `.packed .w8`, `.rodata` already `tag = 0x7F02`) |

---

## 6. Anti-Bloat Guardrails & Mandatory Go/No-Go Checkpoints

After pruning ~13,000 LOC of low-ROI Wave 5/6 cruft, **no phase advances unless it clears strict quantitative ROI, LOC, and certification gates**:

### 6.1 Global Anti-Bloat Rules
1. **No fixture-specific patterns or magic constants:** Every pass must be a general compiler transformation over `Fir` / `Cfg.Rc` / `Lir` (zero benchmark names, zero hardcoded array sizes like `16` or `256` in heuristics — `K` is always read from the IR!).
2. **Hard per-phase LOC ceilings:** If an implementation + proof exceeds its phase budget by `> 25%`, STOP and simplify the IR/invariant before proceeding — never paper over an awkward invariant with 3,000 lines of tactic scripts.
3. **Mandatory deletion gate in Phase 2:** Phase 2 is **NOT complete** until Step 2.2 deletes the legacy `FieldTree` heuristic, multi-kind `ArrayInline` dispatch, 16 adaptive promotion procs, and tagged-rotate matcher (**net repo LOC must drop by at least −5,000 LOC**!).
4. **Compile-time & binary-size ceilings:** On all 6 K4 fixtures + `deriv`/`boyer`/`knuth-bendix`, `ixcc compile --rc on --opt` wall time must not increase by `> 20%`, `.text` size must not increase by `> 35%` (Phase 2 should **shrink `.text` by 30–50%** on `blake3`/`aes`/`stark-key-validate` by eliminating 10-block tag/fit/cold-join chains!), and `IxCCTests.Recheck.Rc.ParamsIO` / `maxCapturedWork` must stay within existing limits.
5. **12/12 Gate Bar on every phase:** `IxCCCorrect`, `IxCCGrounding`, `VerifySoundShipped`, `check-build-graph`, `check-trusted-externs` (0 foreign symbols), `tests-own-plain`, `tests-cfg-rc`, `tests-array --require-ix`, `tests-lir-opt`, `tests-rc-certificate`, `tests-exe --run`, `check-x86-hardware`, and paired `verify-exe`/`check-cert` + oracle parity on 100% of K4 fixtures.

### 6.2 Phase-by-Phase Go/No-Go Checkpoints

| Checkpoint | Hard LOC Gate | Required Measured K4 Speedup (Pinned CPU 2, Paired vs Post-Prune Baseline) | Required Hygiene / Deletion Gate | Go / No-Go Decision Rule |
|---|---|---|---|---|
| **Gate 1 (End of Phase 1: FIR `SmallInline`)** | `≤ 750` LOC total (impl + proof) | **≥ 1.20× K4 geomean** AND **`blake3` ≥ 1.25×**, **`aes` ≥ 1.25×**, **`stark-key-validate` ≥ 1.20×**, zero K1–K3 regression `> 2%` | Delete `Lir/Opt/Inline` non-recursive helper heuristic (`−300` LOC); 12/12 gates PASS | If `blake3` or `aes` fails to inline `g` / `xtime` / `mul*`, inspect FIR node counts (do NOT blindly raise `maxInlineSize > 80`; check `UnboxProd`/`DeadParam` cleanup first). |
| **Gate 2A (Phase 2 Step 2.1: Unboxed Scalars + Static `ElemKind`)** | `≤ 2,100` LOC added (impl + proof) | **≥ 2.2× cumulative K4 geomean** AND **`blake3` ≤ 30 ms**, **`aes` ≤ 450 ms**, **`stark-key-validate` ≤ 165 ms**, **`nsieve` ≤ 80 ms**, `.text` shrinks on `blake3`/`aes`/`stark-key-validate` | `verify-exe`/`check-cert` PASS on 6/6 K4 + `String` unit tests; 12/12 gates PASS | If any K4 fixture demotes its hot `ByteArray` or `Array UInt32` to `.boxed` in `ShapeInfer`, inspect `flowsOk` demotion trace before touching anything else. |
| **Gate 2B (Phase 2 Step 2.2: Legacy Cruft Deletion)** | **Net repo delta ≤ −5,000 LOC** vs baseline! | **0% regression** vs Gate 2A across all 28 RC fixtures | Legacy `FieldTree`, multi-kind `ArrayInline` dispatch, 16 adaptive promotion procs, and tagged `ror.32` matcher **deleted**; 12/12 gates PASS | Mandatory before starting Phase 3 — proves static `ElemKind` truly replaced dynamic heuristics instead of stacking on top of them. |
| **Gate 3 (End of Phase 3: Hoisted `ensureUnique` + `arrSetUniq` + BCE + Forwarding)** | `≤ 1,850` LOC added (keeping **total net delta ≤ −4,500 LOC**!) | **≥ 3.8× cumulative K4 geomean** AND **`blake3` ≤ 18 ms**, **`nsieve` ≤ 48 ms**, **`array-qsort` ≤ 68 ms**, **`fannkuch` ≤ 220 ms**, **`aes` ≤ 280 ms**, **`stark-key-validate` ≤ 105 ms** | Evaluate deleting `Own/Plain/NatDemand.lean` (`−1,457` LOC) if superseded; full 28-fixture RC paired benchmark; 12/12 gates PASS | **STOP here for scalar/array work.** Any further gap on `aes` (`~220 → 65 ms`) or 4-way `blake3` (`~14 → 4 ms`) belongs strictly to baseline SSE2 ([ixcc-sse2-simd-plan.md](file:///home/sam/repos/ix.jcb-ixcc/docs/ixcc-sse2-simd-plan.md)), NOT more scalar heuristics! |
