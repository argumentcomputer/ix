# Live 4-Kernel `1-of-N` Bootstrap Verification (`Ix 0.6.0` "Bourbaki")

> **Verified Snapshot:** `jcb/ix-0.6` 4-kernel matrix @ `bcd1dbc430` · `tools/formal-aiur.keys` @ `9d49f7a7eb` (`5` active Pure-`v7` programs with `20` `vk-b2m16` pins incl. `*-zk` + `5` Option 1A `DOM_V7_VK_AUTH` / `hop25-tiling2` pins, verified `5/5` Lean↔Rust byte-equal by `CheckFormalKeys.lean --check`) · `Cryptix` (`jcb/cryptix-0.6`) @ `469e747` · `con-ix-final-v5` @ `43576d0c84` · 32-stage `ixcc-gen2 == ixcc-gen3` fixpoint @ `7c9fe8d88e`  
> **Reproducible Harness:** [bootstrap-4kernel.sh](../scripts/bootstrap-4kernel.sh) (complements the architectural design in [BOOTSTRAP.md](../BOOTSTRAP.md) and the Rung-1/Stage-2 runner [verify-1-of-n-bootstrap.sh](../scripts/verify-1-of-n-bootstrap.sh))  
> **Measurement Host:** Clean-room idle Intel Xeon 6975P-C (`64` vCPU / `32` cores, `495 GiB` RAM, Linux `7.0.0-1021-aws`, `x86_64`)

This document records the live **`1-of-N` 4-kernel bootstrap verification** of the `Ix 0.6.0` trust anchors across **four independent Lean 4 type checkers** written in three implementation languages (`C++`, `Lean 4`, and `Rust`), together with exact cryptographic digests, Pure Protocol `v7` verifying-key derivations, negative tamper controls, and one-command reproduction instructions.

---

## 1. Trust-Root Architecture (`1-of-N` Across Four Independent Kernels)

An adversary attempting to inject an unsound proof, a forged `a1.elf` seed compiler, or a poisoned Pure Protocol `v7` verifying key must simultaneously defeat **all four independent Lean 4 kernels**:

```mermaid
flowchart TD
  SRC["Ix 0.6.0 Pure-Lean Trust Anchors (commit bcd1dbc430)\n• Rung-1 a1.elf core (0 axioms, Eq.refl)\n• Ladder-3 Capstone & Stage-2 B2M16 / VerifyExe\n• 16/16 e2e-statement-lock capstones (strict-release)\n• Pure-v7 Formal Artifacts & QROM-128 / IxVM theorems"]

  EXP_ND["lean4export 3.1.0 NDJSON\n(exact shared term DAG)"]
  EXP_IXE["ix-compile Ixon v5 (.ixe)\n(64 B B2M16 content-addressed)"]

  K1["Kernel 1: Lean 4 v4.37.1\nOfficial C++ kernel\n(leanchecker --from-export)"]
  K2["Kernel 2: IxCK\nCertified ZFC-sound Ixon kernel\n(ixck check & --anon)"]
  K3["Kernel 3: con-leche\nFormally verified Lean ZFC kernel\n(con-leche --verified)"]
  K4["Kernel 4: con-ron\nFormally verified Aeneas Rust kernel\n(con-ron --verified)"]

  A1["Literal 3,235 B a1.elf\nExtracted via scripts/extract_rung1.py\nfrom BOTH .ixe and .ndjson\nSHA-256: 52900b00...46a5e36\nB2M16:   cb13d901...33d8ea5e"]
  S2["Bare-Metal Stage-2 Binaries\n(compiled directly by a1.elf; zero C/LLVM/glibc)\n• b2m16_stage2.elf (10,149 B)\n• verify-exe-stage2.elf (18,614 B)"]
  V7["Locked Pure-v7 Formal Artifacts\n(tools/formal-aiur.keys post-ad1eb9f302)\n• ixvm-a, aggregation-v7, aggregation-v7-a (live-derived)\n• ixvm-c, aggregation-v7-c (provenance-pinned)\n• 20 vk-b2m16 pins (*, *-vk64, *-zk-vk64, *-zk) + CheckFormalKeys --check\n• Fp^5 + BLAKE2b-512, lb=3, mla=4, lfp=8, q=187, qpow=28"]
  W3["Landed Self-Host & con-ix Digests\nscripts/bootstrap-4kernel.sh --stamp-*\n• ixcc-gen2 == ixcc-gen3 (104,427,808 B, 0 diff)\n• con-ix-final-v5 (10,805,720 B ELF64 || E9 09)"]

  SRC --> EXP_ND
  SRC --> EXP_IXE
  EXP_ND --> K1
  EXP_IXE --> K2
  EXP_ND --> K3
  EXP_ND --> K4
  K1 --> A1
  K2 --> A1
  K3 --> A1
  K4 --> A1
  A1 --> S2
  K1 --> V7
  K2 --> V7
  K3 --> V7
  K4 --> V7
  S2 --> W3
  V7 --> W3
```

---

## 2. Verified Commit & Tool Versions

| Component | Version / Exact Digest | Implementation / TCB Role |
| --- | --- | --- |
| **Repository (`ix`)** | `9d49f7a7eb` (`jcb/ix-0.6`; 4-kernel matrix originally timed at `bcd1dbc430`) | Source tree under verification |
| **Formal Keys Pin** | `9d49f7a7eb` ([tools/formal-aiur.keys](../tools/formal-aiur.keys)) | Pure Protocol `v7` `pkg` BLAKE3, `vk` BLAKE3, `vk-b2m16`, `*-vk64`, `*-zk-vk64`, `*-zk`, plus 5 Option 1A `DOM_V7_VK_AUTH` / `hop25-tiling2` pins (`5/5` active programs, `25` `B2M16` pins, `v6` `frontend-*` pruned) |
| **Cryptix PCS Proofs** | `469e747` (`jcb/cryptix-0.6`) | `CertiFRI v7` / Option D2 `CertiWHIR` (`Hop 3` `romLen=24776` + `Hop 4`) 128-bit PQ QROM proofs |
| **Kernel 1: `Lean 4`** | `v4.37.1` (`commit 6be762c4573d467cf3159beda61a8e74cc269a36`) | Official C++ kernel (`leanchecker --from-export` & `.olean` replay) |
| **Kernel 2: `IxCK`** | Built from `bcd1dbc430` (`.lake/build/bin/ixck`) | Certified ZFC-sound Ixon v5 (`64 B` `B2M16`) kernel (`meta` & `--anon`) |
| **Kernel 3: `con-leche`** | Bundled with `v4.37.1` toolchain (`con-leche --verified`) | Formally verified pure-Lean ZFC kernel |
| **Kernel 4: `con-ron`** | Bundled with `v4.37.1` toolchain (`con-ron --verified`) | Formally verified Aeneas-extracted Rust kernel (`mimalloc`) |
| **Exporter (`leanexport`)** | `lean4export 3.1.0` (`v4.37.1` `6be762c4573d`) | Shared NDJSON term-DAG exporter for Kernels 1, 3, and 4 |
| **Rust Toolchain** | `rustc 1.98.1` (`48a229cea`), `cargo 1.98.1` | Used only to run `ix-prover v7-vk` for Pure-`v7` key cross-check (outside kernel TCB) |

---

## 3. Live 4×N Verification Matrix (`jcb/ix-0.6 @ bcd1dbc430`)

All timings and Peak RSS values were captured sequentially on an idle 64-vCPU Xeon host with `/usr/bin/time -v` (parallel kernels configured at `16` workers unless noted; `leanchecker` is single-threaded).

### 3.1 Target 1 — `a1.elf` Bootstrap Core & Stage-2 `B2M16` Consensus

| Closure (Roots, Axioms) | Kernel | Status (`RC`) | Wall Time | Peak RSS | Constants / Subjects Verified | Notes |
| --- | --- | :---: | ---: | ---: | ---: | --- |
| **`a1_rung1`** (`5` zero-axiom roots: `a1_elf_eq`, `a1_elf_checked_eq`, `a1_elf_length`, `B0Elf.elfHeader_eq_ixcc`, `fibSpec_40`; **`0` axioms `∅`**) | **Lean 4 `v4.37.1`** | **PASS (`0`)** | `0.39 s` | `219.3 MiB` | `679` decls (`0` ax) | `leanchecker --from-export` |
| | **`IxCK` (`meta`)** | **PASS (`0`)** | `0.86 s` | `359.8 MiB` | `3,132` subj (`2,809` rec) | Strict `rc=0` whole-artifact logical admission |
| | **`IxCK` (`--anon`)** | **PASS (`0`)** | `0.88 s` | `336.8 MiB` | `2,739` subj (`2,809` rec) | Strict `rc=0` anonymous-mode admission |
| | **`con-leche`** (`16T`) | **PASS (`0`)** | `0.45 s` | `152.8 MiB` | `679` decls (`685` fold) | `--verified` |
| | **`con-ron`** (`16T`) | **PASS (`0`)** | `0.47 s` | `220.7 MiB` | `679` decls (`52,329` expr) | `--verified` |
| **`a1_capstone`** (`3` roots: `bootstrap_ladder3_capstone`, `b2m16MiniLir_valid_static_wx`, `verifyExeMiniLir_valid_static_wx`; `3` std axioms) | **Lean 4 `v4.37.1`** | **PASS (`0`)** | `4.01 s` | `280.5 MiB` | `4,473` decls (`3` ax) | `leanchecker --from-export` |
| | **`IxCK` (`meta`)** | **PASS-TIER (`9`)**† | `2.20 s` | `1,147.9 MiB` | `11,526` subj (`9,932` rec) | `11,526/11,526` passed (`0` fail); `Init` `lcProof` in typing tier |
| | **`con-leche`** (`16T`) | **PASS (`0`)** | `0.74 s` | `412.4 MiB` | `4,473` decls (`4,474` fold) | `--verified` |
| | **`con-ron`** (`16T`) | **PASS (`0`)** | `0.63 s` | `562.0 MiB` | `4,473` decls (`470,594` expr) | `--verified` |

> **† Note on `IxCK` exit code `0` vs `9` (`exitTier`) & K3/K4 fail-closed policy:** `ixck check` exits `0` **only** when the entire `.ixe` closure is strictly logical with zero typing-tier axioms (verified above on `a1_rung1` and `v7_params`). Closures importing `Init` `ByteArray`/`UInt64` pull auxiliary `_unsafe_rec` siblings referencing `lcProof` (`fe2bbf67...`) into `IxCK`'s isolated typing tier; `ixck` reports `exitTier` (`rc=9`) while still verifying `100%` of logical subjects with `0` failures and `0` non-standard logical axioms. `scripts/bootstrap-4kernel.sh` strictly enforces `rc=0` (never accepting `rc=9`) for zero-axiom logical cores (`a1_rung1`, `v7_params`), requires `failed=0` on `rc=9` tier-annotated closures, **always fails hard (`exit 1`) on any `rc=1` type-check rejection in K2 (`IxCK`), K3 (`con-leche`), or K4 (`con-ron`)** (permitting only `rc=124`/`134` resource limits on `tier_allowed` closures), and fails closed if `--stamp-con-ix` is invoked without an executable `verify-con-ix` binary.

#### Exact `a1.elf` Cryptographic Consensus & Bare-Metal Stage-2 Execution
- **Extractor self-test:** `python3 scripts/extract_rung1.py --self-test` → **PASS (`9/9`)**. *(Note: `scripts/extract_rung1.py` requires `python3` on `PATH`; inside a minimal Nix shell without `python3`, run `nix shell nixpkgs#python3 -c python3 scripts/extract_rung1.py --self-test`.)*
- **Cross-format bit-exact consensus:** Extracting the RHS of `IxCC.Bootstrap.a1_elf_eq` from `a1_rung1.ixe` (`IxCK`-verified), `a1_rung1.ndjson` (`Lean 4`/`con-leche`/`con-ron`-verified), and `a1_capstone.ndjson` yielded three **bit-for-bit identical `3,235 B` ELF64 binaries**:
  - **Size:** `3,235` bytes (`a1_elf_length := rfl`, `∅` axioms)
  - **SHA-256:** `52900b00f6a45f5296efacd0359ed97167c45f26bcbd3847acfb7c60046a5e36`
  - **`B2M16` (64 B):** `cb13d9010bbe5d64162a98d8f5be492a9fa1d30d7d2294d5c3c42a3623c662926a94da93f78914cd0b2e28b0a7ba825c7d22d51c0f13217eae6d927333d8ea5e`
- **Bare-metal Stage-2 execution:** Running `./a1.elf` compiled both `b2m16_stage2.elf` (`10,149 B`) and `verify-exe-stage2.elf` (`18,614 B`) with zero C/LLVM/Rust/glibc. Running `./b2m16_stage2.elf < a1.elf` reproduced the **exact same 128-hex `B2M16` digest** as pure-Lean `IxCC.Crypto.B2M16.AddressV1.b2m16Pure`.

---

### 3.2 Target 2 — Pure-`v7` `e2e-statement-lock --strict-release` (`16/16` Capstones)

First, the compile-time and CLI statement-lock gate passed with zero waivers:
- `lake -d IxE2EAudit exe e2e-statement-lock --self-test`: **PASS (`56/56` controls)** (`3.56 s`, `7.95 GiB` RSS, `RC=0`).
- `lake -d IxE2EAudit exe e2e-statement-lock --strict-release`: **PASS (`strictProved=16, baselineRatchet=0, planned=0, failed=0`)** (`35.21 s`, `11.50 GiB` RSS, `RC=0`).

All 16 registered `.release` capstones ([IxE2EAudit/Registry.lean](../IxE2EAudit/Registry.lean)) were exported via `leanexport` (`4.11 GiB` NDJSON, `209,974` declarations, strictly `3` standard axioms `[propext, Classical.choice, Quot.sound]`, `0` custom axioms, `0` `sorry`) and verified both monolithically and by subsystem group:

| Capstone Group (Count, Roots) | NDJSON Decls (`Axioms`) | Lean 4 `v4.37.1` | `IxCK` (`16T`) | `con-leche --verified` (`16T`) | `con-ron --verified` (`16T`) |
| --- | ---: | --- | --- | --- | --- |
| **All 16 Capstones (monolithic)** | `209,974` (`3`) | **PASS (`0`)** `763.12 s` / `15.06 GiB` | **PASS-TIER (`9`)** `239.92 s` / `36.55 GiB` (`388,242/388,242` subj) | *(split by group below)*‡ | *(split by group below)*‡ |
| **G1: `IxCK` Kernel Core (`4`):** `model_exists`, `model_exists_cfg`, `checkBytesStrict_{no_empty_type,has_model}` | `36,758` (`3`) | **PASS (`0`)** *(in monolithic)* | **PASS-TIER (`9`)** `41.06 s` / `9.08 GiB` (`55,785` subj, R61–62) | **PASS (`0`)** `6.77 s` / `1.28 GiB` | **PASS (`0`)** `8.30 s` / `1.25 GiB` |
| **G2: `IxCC` Grounded ELF (`4`):** `cellsGrounded_shipped`, `cellsGrounded_stdin{,V4}`, `Ep1Bridge.Cells.verify_sound` | `123,381` (`3`) | **PASS (`0`)** *(in monolithic)* | **PASS-TIER (`9`)** *(in monolithic)* | **PASS (`0`)** `21.29 s` / `2.92 GiB` | **PASS (`0`)** `28.77 s` / `2.81 GiB` |
| **G3: `IxCCArgument` V10 `E9 09` (`2`):** `verifyV10ExeArgumentBundle_ok_spec`, `v10_exe_argument_capstone` | `5,461` (`3`) | **PASS (`0`)** *(in monolithic)* | **PASS-TIER (`9`)** *(in monolithic)* | **PASS (`0`)** `0.13 s` / `102.0 MiB` | **PASS (`0`)** `0.20 s` / `253.1 MiB` |
| **G4: `Ix` Compiler, Frontend & Pure-`v7` QROM (`3`):** `compileWritten_sound_live`, `verifyElabProof_e2e_sound`, `verifyBoundWhirV2_transparent_qrom128_capstone` / `verifyBoundWhirV2_zk_qrom128_hvzk_capstone` / `verifyV7Envelope_qrom128_capstone` | `117,679` (`3`) | **PASS (`0`)** *(in monolithic)* | **PASS-TIER (`9`)** *(in monolithic)* | **PASS (`0`)** `26.24 s` / `4.64 GiB` | **PASS (`0`)** `27.17 s` / `2.94 GiB` |
| **G5: `IxNN` `E9 09` (`3`):** `batchThreadChunkInvariant`, `wholeNetFiniteNoNaN`, `machineRefinesSpec` | `130,189` (`3`) | **PASS (`0`)** *(in monolithic)* | **PASS-TIER (`9`)** *(in monolithic)* | **STACK OVERFLOW (`134`)**‡ (`50.5 s` / `17.9 GiB`) | **STACK OVERFLOW (`134`)**‡ (`50.6 s` / `9.8 GiB`) |

> **‡ Honest External-Kernel Limit on `G5` (`IxNN`):** **13 of 16** release capstones (`G1`–`G4`) pass with strict `RC=0` on both `con-leche` and `con-ron` (and **16 of 16** pass on both `Lean 4 v4.37.1` and `IxCK`, `0` failures). All three `IxNN` capstones (`G5`: `123,143`–`130,189` decls, deep `IxFP`/`IxNN` float-semantics proof terms) overflow the recursive worker stack (`SIGABRT`, `rc=134`) in both `con-leche` (even with `LEAN_STACK_SIZE_KB=8388608`) and `con-ron` under NDJSON mode, and both kernels' `--olean --module` readers decline Lean `v4.37.1`'s `.olean` format v4 (`rc=2`, reader expects format v2).

---

### 3.3 Target 3 — Locked Pure-`v7` Formal Artifacts (`tools/formal-aiur.keys`, post-`ad1eb9f302`)

#### 3.3.1 Artifact Pin & Live Derivation Verification
Pure Protocol `v7` parameters pinned in [tools/formal-aiur.keys](../tools/formal-aiur.keys):
`protocol v7`, `log_blowup = 3`, `max_log_arity = 4`, `log_final_poly_len = 8`, `num_queries = 187`, `query_pow_bits = 28` (`Fp^5` + `BLAKE2b-512` 128-bit PQ QROM `CDHZ25`).

- `lake env lean --run Scripts/CheckFormalKeys.lean --self-test` → **PASS**.
- `lake env lean --run Scripts/CheckFormalKeys.lean --check` → **PASS (`5/5` Pure-`v7` programs Lean↔Rust byte-equal, including `vk-b2m16 *-zk` layout-9 pins)**.
- Pure-Lean `Ix.Cli.FormalKeys.parse` → **PASS (`5` active Pure-`v7` program pins + `20` `vk-b2m16` pins: `<prog>`, `<prog>-vk64`, `<prog>-zk-vk64`, `<prog>-zk`; all retired `v6` and stale `v6` `frontend-*` lines pruned and rejected fail-closed)**.
- `tools/ixvm-c.pin.json` pure-Lean BLAKE3 == committed `ixvm-c-pin` (`e384e7ca2319ee994d75dcf8924474780b6c65ab977c6b6379608b1e26246cba`, **EXACT MATCH**).
- `tools/ixvm-c.certified-bindings.json` pure-Lean `B2M16` == `d1f4e8ce82eba4f3...c105b21ec23bd` (`29` bindings, **EXACT MATCH**).

Three of the five artifacts (`ixvm-a`, `aggregation-v7`, `aggregation-v7-a`) were **compiled live from pure Lean source** (`ixvm-a export-claim-trace`, `stark-export export-trace --aggregate-v7`) and hashed through `ix-prover v7-vk` + validated with pure-Lean `Ix.Cert.V7.KeyValidate.validateV7KeyHeader` (with full `5/5` Lean↔Rust parity including `*-zk` layout-9 pins verified by `CheckFormalKeys.lean --check`):

| Artifact | Circuits (`VK` Size) | `pkg` BLAKE3 (prefix) | `v7` VK `B2M16` (prefix) | `vkDigest64` (`-vk64`, prefix) | `zkVkDigest64` (`-zk-vk64`, prefix) | `v7-zk` VK `B2M16` (`-zk`, prefix) | Verification |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **`ixvm-a`** | `277` (`1,523,690 B`) | `41f06617af4d354e…` | `037edc4fbd860f60…` | `162f56839e0365ce…` | `96ef34725ca07ec1…` | `244a0092874cfdb5…` | **LIVE-DERIVED + `CheckFormalKeys --check` BIT-EXACT** (`21.50 s` exp / `1.07 s` `v7-vk`, `KeyValidate` PASS) |
| **`aggregation-v7`** | `62` (`846,362 B`) | `1e573faad9ac83e3…` | `83ef76ca5e46719b…` | `c9aca6259c10e98f…` | `f61024b1e7ee4a43…` | `4a4b3be3ebbebc08…` | **LIVE-DERIVED + `CheckFormalKeys --check` BIT-EXACT** (`11.96 s` exp / `0.57 s` `v7-vk`, `KeyValidate` PASS) |
| **`aggregation-v7-a`** | `69` (`931,933 B`) | `4426ab8bb04f1bb4…` | `5574565fea978c65…` | `59d5ea6b6985ffc0…` | `7c7e63da6e93817f…` | `4cdd14f8457b8c00…` | **LIVE-DERIVED + `CheckFormalKeys --check` BIT-EXACT** (`30.02 s` exp / `0.91 s` `v7-vk`, `KeyValidate` PASS) |
| **`ixvm-c`** | `328` (`20.1 MB` pkg) | `fcc599a74743d5bf…` | `5a067091f4edeb25…` | `adb975d01045ad64…` | `f79d8116b700b0e1…` | `3b41811d3aa8ede5…` | **PIN & PROVENANCE VERIFIED** (`ixvm-c-pin` `e384e7ca…` + allowlist `B2M16` + `CheckFormalKeys --check` exact) |
| **`aggregation-v7-c`** | fixed `ixvm-c` VK | `9f619e5c78dec1cc…` | `0389ef31f112c268…` | `bb5ea18beda5e2de…` | `a3ce882cc4744259…` | `b6c003a205bf8d81…` | **PIN VERIFIED** (`tools/formal-aiur.keys` post-`ad1eb9f302`, `CheckFormalKeys --check` exact) |

#### 3.3.2 4-Kernel Agreement on the Lean Theorem Closures Behind the Pure-`v7` Artifacts & `con-ix`

| Closure (Backing Artifact / Layer) | NDJSON Decls (`Axioms`) | Lean 4 `v4.37.1` | `IxCK` (`16T`) | `con-leche --verified` (`16T`) | `con-ron --verified` (`16T`) |
| --- | ---: | --- | --- | --- | --- |
| **`v7_params`** (`Ix.Cert.V7.Params`, `5` CDHZ25 & shard-cap theorems) | `281` (**`0` `∅`**) | **PASS (`0`)** `0.06 s` / `112.5 MiB` | **PASS (`0`)** `0.15 s` / `142.7 MiB` (`1,131` subj) | **PASS (`0`)** `0.02 s` / `57.2 MiB` | **PASS (`0`)** `0.04 s` / `78.5 MiB` |
| **`v7_keyvalidate`** (`Ix.Cert.V7.KeyValidate`, `3` layout-8 / v6-reject / mla1-reject theorems) | `486` (`1`) | **PASS (`0`)** `0.14 s` / `141.1 MiB` | **PASS-TIER (`9`)** `0.26 s` / `179.1 MiB` (`1,545` subj) | **PASS (`0`)** `0.06 s` / `69.3 MiB` | **PASS (`0`)** `0.07 s` / `102.4 MiB` |
| **`v7_envelope`** (`Ix.Cert.V7.Envelope`, `2` legacy-tag fail-closed theorems) | `1,489` (`3`) | **PASS (`0`)** `0.29 s` / `121.5 MiB` | **PASS-TIER (`9`)** `0.63 s` / `327.7 MiB` (`3,691` subj) | **PASS (`0`)** `0.05 s` / `75.1 MiB` | **PASS (`0`)** `0.13 s` / `154.9 MiB` |
| **`v7_fixed_ixvm_keycheck`** (`FixedIxvmKeyCheck.fixedIxvmKeyAdmissible_iff` — `aggregation-v7-{a,c}`) | `2,953` (`3`) | **PASS (`0`)** `0.72 s` / `127.5 MiB` | **PASS-TIER (`9`)** `0.78 s` / `391.5 MiB` (`6,397` subj) | **PASS (`0`)** `0.09 s` / `95.6 MiB` | **PASS (`0`)** `0.16 s` / `213.1 MiB` |
| **`aggr_v7_oracle`** (`AggregateV7RefinesG.v7_aggr_refinesG{,_nonvacuous}`, `v7_shrink_refinesG` — `aggregation-v7*`) | `9,864` (`3`) | **PASS (`0`)** `5.44 s` / `577.0 MiB` | **PASS-TIER (`9`)** `10.93 s` / `1.49 GiB` (`18,670` subj) | **PASS (`0`)** `0.96 s` / `318.3 MiB` | **PASS (`0`)** `0.88 s` / `420.5 MiB` |
| **`v7_key_fixedroot`** (`V7OuterQromCapstone`: `fixedRootVkOk_true`, `fixedRootVkOk_specs`, `verifyV7Envelope_qrom128_capstone`, `verifyBoundWhirV2_transparent_qrom128_capstone`, `verifyBoundWhirV2_zk_qrom128_hvzk_capstone`, `v7_adaptive_multihop_qrom_128`) | `54,579` (`3`) | **PASS (`0`)** `73.04 s` / `1.37 GiB` | **PASS-TIER (`9`)** `14.46 s` / `3.91 GiB` (`76,238` subj) | **PASS (`0`)** `16.09 s` / `1.42 GiB` | **PASS (`0`)** `12.58 s` / `1.28 GiB` |
| **`ixvm_a`** (`IxVM.Refinement.Endpoint.circuitComposed`, `acceptedAggrTree_singleRun_yields_kernel_model`) | `91,294` (`3`) | **PASS (`0`)** `2.98 s` + `3.62 s` (`.olean` `leanchecker`, `6.45 GiB`) | `ix-compile` `whnfCore` fuel limit at decl `49,710` | **PASS (`0`)** `60.59 s` / `11.77 GiB` | **PASS (`0`)** `71.88 s` / `6.40 GiB` |
| **`ixvm_c`** (`IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields8_two_run_soundness_hfuel55`) | `118,540` (`3`) | **PASS (`0`)** `270.97 s` / `3.50 GiB` | `ix-compile` hit default `maxRecDepth` | **PASS (`0`)** `14.24 s` / `2.46 GiB` | **PASS (`0`)** `21.35 s` / `2.42 GiB` |
| **`conix_zfc`** (`Ix.ConIx.Audit.{conIx_has_model,conIx_no_proof_of_False,conIxABI_cfk1_has_model,conIxABI_cfk1_no_proof_of_False}`) | `45,931` (`3`) | **PASS (`0`)** `156.28 s` / `1.85 GiB` | `ix-compile` `>180 s` timeout | `TIMEOUT` (slow single-decl syntactic WHNF) | `TIMEOUT` (`>180 s`) |

---

## 4. Negative Tamper Controls (All 4 Kernels Fail-Closed)

Every single kernel was tested against deterministic 1-bit / type-corrupted proof terms to confirm that `RC=0` reflects real type-checking rather than tautological or parse-only acceptance:

| Control | Mutation Applied | Kernel(s) Tested | Expected | Measured Result |
| --- | --- | --- | :---: | --- |
| **`tamper_lit`** | Exact 1-bit LSB flip in `a1_rung1.ndjson` (`natVal "3235" → "3234"` in `IxCC.Bootstrap.a1_elf_length`; 100% valid JSON & DAG IDs) | **Lean 4** (`--from-export`)<br>**`con-leche`** (`--verified`)<br>**`con-ron`** (`--verified`) | **REJECT (`rc=1`)** | **Lean 4:** `rc=1` (type mismatch)<br>**`con-leche`:** `rc=1` (`invalid: type mismatch at a1_elf_length, fold 469`)<br>**`con-ron`:** `rc=1` (`rejected: type mismatch at a1_elf_length, fold 469`) |
| **`tamper_proof`** | Replace proof value expr ID of `IxCC.Bootstrap.fibSpec_40` with its own type expr ID in `a1_rung1.ndjson` | **Lean 4** (`--from-export`)<br>**`con-leche`** (`--verified`)<br>**`con-ron`** (`--verified`) | **REJECT (`rc=1`)** | **Lean 4:** `rc=1` (type mismatch)<br>**`con-leche`:** `rc=1` (`invalid: type mismatch at fibSpec_40, fold 684`)<br>**`con-ron`:** `rc=1` (`rejected: type mismatch at fibSpec_40, fold 684`) |
| **`lean_src_1bit`** | `theorem tamper_a1_len : A1Compiler.a1ElfBytes.length = 3234 := rfl` | **Lean 4** (`lean`) | **REJECT (`rc=1`)** | **PASS:** `rc=1` (`Not a definitional equality`) |
| **`ixe_1bit_flip`** | Flip 1 bit in the middle of `a1_rung1.ixe` payload | **`IxCK`** (`ixck check`) | **REJECT (`rc≠0`)** | **PASS:** `rc=1` (`Env.get: const bytes hash mismatch`) |
| **`poisoned_axiom`** | Compile `axiom forgedFalse : False; theorem boom : False := forgedFalse` | **`ix-compile` / `IxCK`** | **REJECT (`rc≠0`)** | **PASS:** rejected fail-closed at live cert check (`non-standard axiom`) |
| **`cfk1_illtyped_prop`** | Authenticated `CFK1` proof term asserting `Prop : Prop := Prop` + corrupt magic (`Ix.Kernel.nativeSelfTest`) | **`IxCK` ZFC core** | **REJECT (`st1=0, st2=1`)** | **PASS:** `st0_valid=1, st1_illtyped_Prop_in_Prop=0, st2_corrupt_magic_rejected=1` |

---

## 5. Artifact Readiness & Frozen Release Digests

| Artifact Class | Status | Frozen Digest / Action at Final `0.6.0-rc1` Release Tag |
| --- | :---: | --- |
| **Rung-1 `a1.elf` (`3,235 B`) & Stage-2 `b2m16_stage2.elf` / `verify-exe-stage2.elf`** | **FINAL** (4/4 kernels `RC=0`, `0` axioms) | SHA-256 `52900b00...46a5e36`, `B2M16` `cb13d901...33d8ea5e`; re-verified automatically by `scripts/bootstrap-4kernel.sh` |
| **`e2e-statement-lock --strict-release` (`16/16 strictProved`, `56/56` self-tests)** | **FINAL** (`16/16` Lean 4 + `IxCK`, `13/16` `con-leche` + `con-ron`) | Re-checked automatically by `scripts/bootstrap-4kernel.sh` |
| **Pure-`v7` Formal Keys (`tools/formal-aiur.keys` @ `9d49f7a7eb`) & Backing Closures** | **FINAL** (`5/5` Pure-`v7` keys incl. `*-zk` + 5 Option 1A `DOM_V7_VK_AUTH` pins Lean↔Rust byte-equal via `CheckFormalKeys --check`) | Re-checked automatically by `scripts/bootstrap-4kernel.sh` |
| **Self-Hosted 32-Stage `ixcc-gen2 == ixcc-gen3` Fixed Point (`IxCC/scripts/selfhost-ixcc.sh`)** | **LANDED (`7c9fe8d88e`)** (`32/32` stage `.o`s + `104,427,808 B` static zero-libc ELF64, `0` diff) | SHA-256 `351b4ab3de5d521b9e2e1345e3d2399e2cdf906e0dfe922815ade673116711af`, `B2M16` `5c4eaa87...d70a` (re-stamp at final tag via `--stamp-ixcc-gen1` / `--stamp-ixcc-gen2`) |
| **Frozen Zero-C Static `con-ix-final-v5` (`ELF64 \|\| E9 09`, `43576d0c84`)** | **LANDED (`43576d0c84`)** (`10,805,720 B` `prod32`, `verify-con-ix PASS`, Ladder-3 `bootstrap-con-ix.sh PASS`, `Mathlib.cfka` `705,621/705,621 RC=0`) | SHA-256 `39df71a6ff582dde40277aa9fb6db919996b23273e937e21876d6bec9022488a` (re-stamp at final tag via `--stamp-con-ix`) |

---

## 6. One-Command Reproduction

### Quick Profile (`~2–3 min` after builds — Targets 1–4 + Live Pure-`v7` Derivation + JSON Report)
```bash
scripts/bootstrap-4kernel.sh \
  --profile quick \
  --jobs 16 \
  --out-json bootstrap-4kernel-summary.json
```

### Full Profile (All 5 `e2e-statement-lock` Groups + `v7_key_fixedroot` + `ixvm-a` + `ixvm-c`)
```bash
scripts/bootstrap-4kernel.sh \
  --profile full \
  --jobs 16 \
  --timeout 600 \
  --out-json bootstrap-4kernel-full.json
```

### Fast Final-Tag Wave-3 Re-Stamping (`~2 min` with `--skip-build`)
```bash
scripts/bootstrap-4kernel.sh \
  --skip-build \
  --profile quick \
  --stamp-ixcc-gen1 path/to/ixcc-gen1 \
  --stamp-ixcc-gen2 path/to/ixcc-gen2 \
  --stamp-con-ix    path/to/con-ix \
  --out-json release-0.6.0-stamp.json
```

All external kernel binaries (`leanchecker`, `leanexport`, `con-leche`, `con-ron`, `ixck`, `ix-compile`, `ixvm-a`, `stark-export`, `ix-prover`) are auto-discovered from the active Lean toolchain and repository `.lake/build/bin` / `target/release` directories, or can be explicitly overridden via `--con-leche`, `--con-ron`, `--ixck`, etc.
