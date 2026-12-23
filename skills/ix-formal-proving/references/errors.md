# Lean `v4.37.1` & `IxCC` `Recheck` Error Table

Frequency-ordered stripped error substring → cause → 1-line fix. Search by a plain substring from the first error line (later errors are usually cascades).

## Lean `v4.37.1` Elaboration & Proof Errors

| Error Substring | Likely Cause | 1-Line Fix |
|---|---|---|
| `unknown identifier` / unexpected extra universally quantified var | Missing `open` or forgot `set_option autoImplicit false` | Add `set_option autoImplicit false`, import defining module, qualify identifier |
| `deterministic timeout` (`maxHeartbeats`) | Unbounded `simp`, `decide`, or backtracking `assumption` over large context | Replace `simp` with `simp only [...]`; pass explicit lemmas; split leaf into helper (see [large.md](large.md)) |
| `maximum recursion depth has been reached` | Deep nested `by decide` / `rw` / left-associated `++` or `foldl` | Shard definitions/proofs or prove structural lemma by induction instead of ground reduction |
| `depends on axioms: [propext, Classical.choice, Quot.sound, Lean.ofReduceBool]` | `native_decide`, `decide +native`, or `bv_decide` leaked into proof | Replace with structural proof, `omega`, `simp only`, or bounded `decide +kernel` |
| `failed to synthesize` (`Decidable`, `Inhabited`, `SetTheory`) | Missing instance or wrong namespace (`Ix.Kernel.SetTheory`) | `open Ix.Kernel (SetTheory)` or pass `[SetTheory V]` / prove decidability via `Bool` helper |
| `type mismatch` with universe metavariables (`Type ?u` vs `Type w`) | Calling polymorphic model theorem without pinning universe | Specify `universe w` and apply `.{w}` (e.g. `Admits.{u}` in `CellsGroundedSound`) |
| `unsolved goals` after `simp` / `rw` | Leftover `Bool` vs `Prop` bridge or `if` branch not split | `simp only [Bool.and_eq_true, decide_eq_true_eq] at h` or `split at h` |
| `invalid occurrence of recursive application` / non-structural | Recursion without decreasing arg (`partial` banned) | Thread explicit `fuel : Nat` parameter or prove `termination_by` |
| `omega could not prove the goal` | Nonlinear product, bitwise op, or opaque `def` | Unfold `def` via `unfold f at h`, use `Nat.mul_le_mul` / `BitVec` lemma, or cut intermediate inequality |
| `tactic 'rewrite' failed, did not find instance` | Term differs by `let` / binder alpha / `def` unfolding | `dsimp only at h` or `unfold <def> at h` before `rw` |
| `depends on axioms` mismatch in `#guard_kernel_axioms` | Proof uses `sorryAx` or unexpected extra axiom | Fix offending leaf shown by `Ix.Kernel.Audit.reaching` |
| `import` rejected by `checkImportsWith` | Kernel module imported `Ix`, `Mathlib`, `Aiur`, or `Audit` | Move host/proof consumer outside `IxCK.Kernel` allowlist |
| `unexpected @[extern]` / `implemented_by` / `csimp` | `TrustLedger.auditHygiene` caught native escape or unlisted `csimp` | Remove `@[extern]`/`@[implemented_by]`; keep only proved `allowedProjectCSimps` |
| `forbidden native Blake3 import` | File imported `Blake3`, `Blake3.Rust`, or `Blake3.C` | Switch to `import Blake3.Pure` |
| `unknown short option '-j'` (Lake) | Lake controls parallelism internally | Run `lake build <target>` without `-j` |

## `IxCC` `Recheck`, `BinaryCert`, `CellsGrounded` & `VerifyOnly` Errors

| Error Substring | Likely Cause | 1-Line Fix |
|---|---|---|
| `binary cert: bad magic (expected E9 09)` | Stale/wrong header tag before `UnifiedBinaryCertV1` payload | Encode via `encodeUnifiedV1` (`encodeRecheckBodyV1` inside `PayloadKind.recheckCert`); verify `magicTag4 = #[0xE9, 0x09]` |
| `binary cert: unsupported version (expected 00 06)` | Version bytes mismatch (`ixVersion = #[0x00, 0x06]`) | Regenerate certificate on matching `IxVersion = [0x00, 0x06]` |
| `binary cert: payload checksum mismatch` | Mutated bytes or header length/checksum mismatch | Re-encode with `encodeUnifiedV1` (never patch payload bytes in place) |
| `binary cert: non-canonical 16-bit compact nat` (or `32-bit` / `64-bit`) | Overlong compact-nat encoding | Use `putCompactNat` (minimal width for `< 253`, `< 2^16`, `< 2^32`) |
| `binary cert: trailing bytes after payload` / `unconsumed bytes inside payload` | Outer buffer or inner record length mismatch | Decode exact slice; check `putFuncRecord` length prefix matches `specFuncRecordBody` |
| `binary cert: function #... missing both alloc and frame certificates` / `without frame layout` / `without alloc certificate` | Half-populated `FuncCertRecord` | Emit both `alloc` and `frame` certificates together or omit both |
| `binary cert: inconsistent function record metadata` | `BinaryCert.wf` failed (duplicate/unsorted `funId`, mismatched counts) | Check record invariants before encoding; verify `decodeRecheckBodyV1_records_consistent` |
| `binary cert: slot index exceeds limit` / `alloc numSlots exceeds limit` | Exceeds `maxAllocSlots` (`4096`) | Split large function or raise validated codec constant + round-trip proof together |
| `binary cert: frame size exceeds limit` / `frame slotOff count exceeds limit` | Exceeds `maxFrameSize` (`1048576`) or offset bound | Shrink stack frame / reduce locals; re-check frame layout certificate |
| `binary cert: invalid boolean tag` / `target class tag` / `option tag` / `GPR code` / `location tag` | Out-of-range enum byte in wire buffer | Encode through typed `putBool` / `putTargetClass` / `putOption` / `putGpr` / `putLoc` |
| `binary cert: list count exceeds remaining bytes` | Truncated stream or spoofed count prefix | Verify full buffer size before decoding; check producer length |
| `binary cert: truncated header` / `truncated payload` / `unexpected end of input` | Short byte slice passed to `decodeUnifiedV1` / `decodeRecheckBodyV1` | Read complete artifact before passing to decoder |
| `the allocation's function count differs from the program's` | `Recheck.Split.BackHalf` received mismatched alloc/program arity | Regenerate allocation cert from the exact same `Fir.Program` |
| `required pinned lazy row (arity ... ) is missing` | `FrontSound` table check missing lazy helper row | Include pinned lazy row matching declared arity in table |
| `signature layout/provenance validation failed` | `Recheck.Readback` layout or provenance check failed | Re-run `discover` on matching `Src.Program`/`Cfg.Program` |
| `wasm.verify_only_violation` | Reachable decl touches `Secret`/`SecretBuf` or `@[constant_time]` under `verifyOnly` | Isolate secret-bearing code out of `verifyOnly` root closure |
| `ownership candidate lowering declined` (`rc.cfg`) | Candidate CFG failed ownership lowering | Inspect binder ownership annotations (`@unique`/`@borrowed`) and retry |
| `scoped dense-source RC gate refused` (`rc.scope`) | Dense-source RC gate rejected IR | Fix scoping / aliasing violating dense-source RC rules |
| `relevance-S1` / `table.entry` | Relevance install or table entry check failed | Re-run relevance/table producer on matching kernel reading |
| `natlib.abi` / `natlib.missing` / `natlib.rep` | `NatLib.prepare` ABI mismatch, missing primitive, or bad rep | Match `NatLib` primitive table and ABI expected by Mode `0x03` |
| `cells.stdin` | Mode `0x03` `--stdin` byte-convention check failed | Verify `BytesAddrs` / stdin ABI matches `buildCellsGroundedBytesExe` |
| `exe.cert.attach` / `exe.cert.root` | Trailer self-check failed or missing program/artifact root | Ensure non-empty roots and valid core ELF before `attachCellsGroundedTrailer` |
| `repository file .github/workflows/ixcc.yml changed` | `IxCC/docs/trusted-externs.json` pins `ixcc.yml` SHA-256 | Update `ci.yml` caller if possible, or re-pin `trusted-externs.json` in same reviewed commit |
