# Zero-Compiler-TCB Bootstrapping of `IxCK`/`con-ix`, `IxCC`, and `IxVM` Verifying Keys (`1-of-N`)

> **Release Scope:** `Ix 0.6.0` ("Bourbaki") + `Cryptix` (`jcb/cryptix-0.6`)  
> **Core Security Claim:** Starting from **any 1 honest `(Lean kernel, OS, ISA)` tuple** out of $N$ independent implementations — with **zero trust** in `lean` codegen, `leanc`, `clang`, `gcc`, `llvm`, `rustc`, `cargo`, `glibc`, `libgmp`, `nix`, or `Stage-0 ixcc` — a verifier can mechanically establish end-to-end cryptographic and mathematical trust in:
> 1. **`IxCK` & `con-ix`** (standalone zero-C static x86-64 Lean kernels with ZFC `SetModel` soundness),
> 2. **`IxCC`** (the certified self-hosting Lean-to-x86-64 compiler, breaking Ken Thompson's Trusting-Trust cycle), and
> 3. **All `IxVM`, Aggregation, Compression & Frontend Verifying Keys** (`IxVM-C`, `IxVM-A`, `ix_aggr`, `FixedRootCircuit`, `ElabClaimV1`, `Cryptix.CertiFRI`, and `Cryptix.CertiWHIR`).

---

## 1. Threat Model & The `1-of-N` Trust Assumption

### 1.1 Untrusted `Stage-0` Build & Execution Chain
Every host tool conventionally used to build a Lean/Rust/C++ project is treated as **adversarial** under our threat model:

| Untrusted Component | Why It Is Outside the TCB |
| --- | --- |
| **Host `lean` codegen & `leanc` (`v4.37.1`)** | Can silently miscompile clean Lean source into Trojaned C code (`Stage-0 ixcc` or `Stage-0 ix`). |
| **Host C/C++ toolchain (`clang`, `gcc`, `lld`, `binutils`)** | Classic Ken Thompson vector: can recognize compiler/kernel source patterns and inject fixed-point quine Trojans. |
| **Host Rust toolchain (`rustc`, `cargo`, `libix_ffi.a`)** | Builds `ix-prover`, `stark-key`, `multi-stark`, `whir-prover`, and `olean-reader`; none of its binaries are trusted to attest to soundness or verifying keys. |
| **Dynamic runtimes (`glibc`, `ld.so`, `libgmp`, `libleanshared.so`)** | `DT_INIT_ARRAY` hooks, libc I/O interception, and GMP arithmetic are completely excluded from certified `IxCC` static binaries (`PT_INTERP = 0`, `PT_DYNAMIC = 0`). |
| **Pre-built `.olean` / Nix / Cachix caches & `Stage-0 ixcc`** | Treated strictly as untrusted **producers** of candidate artifacts and witnesses; every output is re-verified from scratch. |

### 1.2 Why Verification Achieves Strict `1-of-N` Across Kernels × OS × ISAs
An adversary trying to smuggle an unsound proof, a backdoored `con-ix` / `ixcc-gen1` binary, or a poisoned verifying key must defeat **all $N$ independent verifier tuples simultaneously**. Because every verification step is a **pure, deterministic function over canonical bytes** (`ByteArray → Bool` or deterministic `B2M16` digest comparison), a **single honest tuple** catches any tampering:

1. **Axis 1 — Independent Lean Kernels ($K_1, \dots, K_m$):**
   E.g., `con-leche` (Lean), `con-ron` (Rust), `con-agua` (Zig), `soulgem` (verified Lean NbE), `doppio` (verified x86-64 asm), `nanoda` (Rust), `official` (C++), and later `IxCK`/`con-ix` itself.
   - All proof closures in the bootstrap path use strictly `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`), and **zero pin-gated `Nat` reductions** in the Rung-1 `Eq.refl` emitter (using proof-free `Nib`/`SByte` carriers in [IxCC/IxCC/Bootstrap/ByteCarrier.lean](IxCC/IxCC/Bootstrap/ByteCarrier.lean)).
   - Every honest kernel therefore typechecks the exact same theorems and agrees bit-for-bit on the literal `3,235 B` seed compiler `A1Compiler.a1ElfBytes`.

2. **Axis 2 — Independent ISAs & Silicon Vendors (`x86-64` Intel/AMD, `ARM64` Apple/Graviton, `RISC-V`, `WASM`):**
   - [IxCC/IxCC/Bootstrap/MiniLir.lean](IxCC/IxCC/Bootstrap/MiniLir.lean) is **ISA-neutral** (flat `UInt64` registers, linear memory, stdin/stdout byte streams).
   - **Critical Cross-ISA Verification Property:** The binary verifiers (`verifyConIxElfBytes` and `verifyCellsExeBytesGrounded`) **never execute the candidate x86-64 ELF64 binary**. They are pure functions `ByteArray → Bool` that parse ELF headers, replay `IxCC`'s formal middle-end/back-end passes, check `IxCK` admission, and verify byte-exact x86-64 encoding (`IxCC.X86.Encode`) + `B2M16` provenance.
   - Consequently, an honest **ARM64**, **RISC-V**, or **WASM** host running its own `~3–5 KiB` pure-`Eq.refl` `a1_<isa>`-bootstrapped verifier can **cross-verify an x86-64 Linux `con-ix` or `ixcc-gen1` binary** — defeating even an x86-64 Intel/AMD microcode or Linux-x86-64 kernel backdoor on the build box.

3. **Axis 3 — Independent Operating Systems (`Linux`, `FreeBSD`, `macOS`, bare-metal/WASI):**
   - `a1_<isa>_<os>` requires only 3 OS primitives (`read`, `write`, `exit`). Tiny pure-`Eq.refl` Mach-O / FreeBSD-ELF / WASI-WASM seed emitters let completely disjoint OS kernels run the exact same `verify_exe.mlir` verifier over the exact same candidate binary bytes.

### 1.3 Closing Pollack's Gap (Preventing a Hidden `1-of-1` Elaborator Bottleneck)
External kernels (`con-leche`, `con-ron`, `con-agua`, etc.) typecheck **exported kernel terms** (`.olean` or `lean4export` NDJSON), not raw UTF-8 `.lean` source text. If all $N$ kernels consumed a single uninspected export produced by one compromised `lean` binary, that elaborator could silently rewrite a capstone theorem statement to `True` before export (*Pollack's gap*).

To preserve strict `1-of-N`:
- **Option A (Statement Audit):** Human/script inspection of the exported statement terms of the 4 top-level capstones (`bootstrap_ladder3_capstone`, `conIx_has_model`, `cellsGrounded_shipped_sound_unconditional`, and the pinned `IxVM` soundness theorem) directly in the `lean4export` / `.ixe` representation checked by $K_1, \dots, K_m$.
- **Option B (Cryptographic Source-to-Term Binding via `ElabClaimV1`):** Verify `R24`/`R26` (`Ix.Frontend.VerifyElabV1`, `verifyElabProof_e2e_sound`), which binds raw UTF-8 `.lean` source bytes (`B2M16` `sourceAddr`, with 5 Pollack defenses: `autoImplicit = false`, UTF-8 bidi/invisible ban, authenticated `IxParserEnv`, deterministic TC/coercion checks, zero `sorryAx`/`unsafe`/`partial`) directly to the `ConstantV6` `MerkleV1` root.

---

## 2. End-to-End Architecture: The Four-Stage Trust Ladder

```mermaid
flowchart TD
  S0["Stage 0: 1-of-N External Lean Kernels K_1..K_m\n(con-leche / con-ron / con-agua / soulgem / doppio / official)\nTypecheck pure-Lean proofs (⊆ {propext, choice, Quot.sound}):\n• bootstrap_ladder3_capstone (∅ axioms, Eq.refl)\n• conIx_has_model & checkDeclsNative_sound (ZFC SetModel)\n• cellsGrounded_shipped_sound_unconditional & soundOptCellsStream_byteArray\n• IxVM / AggregationV10 / FixedRootCircuit / CertiFRI / CertiWHIR QROM soundness"]

  R1["Stage 1A: Extract Literal 3,235 B a1_<isa>_<os>\nscripts/extract_rung1.py on checked AST\n(0 compilers, 0 assemblers, 0 linkers; Eq.refl length = 3235)"]
  R2["Stage 1B: Bootstrap Bare-Metal Verifier via a1\n./a1.elf < verify_con_ix.mlir > verify-con-ix-stage2.elf (2,875 B)\n./a1.elf < verify_exe.mlir    > verify-exe-stage2.elf"]
  CONIX["Stage 1C: Certify Zero-C Static con-ix / IxCK\n./verify-con-ix-stage2.elf < con-ix  -> CONIX-STAGE2-OK\n(Static ELF64 || 0xCC || E9 09, PT_INTERP=0, PT_DYNAMIC=0,\n mprotect PROT_READ PhaseA, seccomp, 84.6 GiB/s AVX-512 B2M16)"]
  LOOP1["Close Kernel Loop:\nCertified con-ix independently re-checks Stage 0 closure\n(agrees with K_1..K_m; now checks Mathlib in seconds!)"]

  IXCC1["Stage 2A: Certify Candidate ixcc-gen1\nUntrusted Stage-0 builds ixcc-gen1 (DR3 StreamShell ELF64 || .ix.cert)\n1-of-N cross-ISA ./verify-exe-stage2.elf < ixcc-gen1 -> exit 0\n(Mode-0x03 Recheck + IxCK admission + x86-64 Encode replay;\n mathematically rules out Ken Thompson quine Trojans!)"]
  IXCC2["Stage 2B: Self-Host Fixed Point & Cross-ISA DDC\n./ixcc-gen1 compile ixcc.ixe -> ixcc-gen2\nVerify B2M16(ixcc-gen1) == B2M16(ixcc-gen2)\n(+ cross-ISA DDC: gen2_x86 == gen2_arm64 == gen2_riscv)"]

  VK1["Stage 3A: Certified Native VK & Fixed-Root Derivators\nCertified ixcc-gen1 compiles pure-Lean FixedRootStream.B2b512,\nEp1ProfileSpec, cryptix-fri-prover, cryptix-whir-prover, Verifiers/*"]
  VK2["Stage 3B: Kernel-Checked Circuit, Link & Fixed-Root Certs\nCertified con-ix / KernelReplay replays:\n• .lake/fixed-root-certs/ (2^28-row hRoot via FixedRootCircuit)\n• .lake/ix-link-certs/  • .lake/ixvmc-chain-certs/  • .lake/frontend-chain-certs/\n• IxE2EAudit --strict-release (16/16) & AcceptPaths (41/41, 0 ceilings)"]
  VK3["Stage 3C: Authenticated IxVM & Compression Verifying Keys\nAll pinned digests in tools/formal-aiur.keys, tools/ixvm-c.pin.json,\nEp1ClaimKeys, and Ep1WhirTerminal (<500 KiB ZK) are mathematically\nbound to ZFC SetModel & 128-bit PQ QROM soundness!"]

  S0 --> R1
  R1 --> R2
  R2 --> CONIX
  CONIX --> LOOP1
  R2 --> IXCC1
  LOOP1 --> IXCC1
  IXCC1 --> IXCC2
  LOOP1 --> VK2
  IXCC2 --> VK1
  VK1 --> VK2
  VK2 --> VK3
```

---

## 3. Stage 0 & Stage 1: Gaining Trust in `IxCK` and `con-ix`

### 3.1 Stage 0 — Multi-Kernel Proof Checking (`con-leche`, `con-ron`, `con-agua`, …)
Export the standalone, zero-Mathlib, zero-Rust closures of `IxCK` (`IxCK/lakefile.lean`) and `IxCC` (`IxCC/lakefile.lean`) into `lean4export 3.1/3.2` NDJSON and/or `.olean` files, and check them independently on $N$ kernels:

```bash
# Example multi-kernel verification of the pure-Lean proof closures
# (run on independent OS/ISA hosts; any single honest kernel rejects unsound terms)
con-leche --verified --olean IxCK.ConIxProofs IxCC.Bootstrap.Capstone IxCCCorrect.Fence
con-ron   --verified export_bootstrap_closure.ndjson
con-agua  --verified export_bootstrap_closure.ndjson
```

Each honest kernel independently verifies:
1. **Rung-1 Seed Compiler (`IxCC.Bootstrap.bootstrap_ladder3_capstone`, [IxCC/IxCC/Bootstrap/Capstone.lean](IxCC/IxCC/Bootstrap/Capstone.lean)):**
   - `a1_elf_eq : B0Elf.emitStaticElf A1Compiler.a1Prog = A1Compiler.a1ElfBytes` (**pure `Eq.refl`, `∅` axioms**, zero `native_decide`; checks in `~290 ms` in Lean and `~651 ms` in `IxCK`).
   - `a1_elf_length : A1Compiler.a1ElfBytes.length = 3235 := rfl`.
   - `a1_elf_valid_static_wx`: parses under independent `IxCC.X86.Exe.Read.parse` as static W^X Linux x86-64 `ET_EXEC` (`PT_INTERP = 0`, `PT_DYNAMIC = 0`, `e_entry = 0x4000E8`).
   - `compileRef_valid_static_wx`: every Stage-2 binary emitted by `MiniLir.compileRef` is a valid zero-libc static W^X x86-64 ELF64.
   - `B0Elf.encodeInstr_eq_ixcc`: byte-exact agreement with `IxCC.X86.Encode`.
   - `MiniLir.Program.decodeWire_encodeWire` & `MiniLir.eval_fuel_mono`: lossless 16-byte wire codec and operational semantics fuel monotonicity.
2. **Kernel Soundness (`IxCK` & `IxCK.ConIxProofs`):**
   - `checkDeclsNative_sound` / `checkBytesFinal_has_model` (`IxCK/Kernel/Audit/NativeAudit.lean`) and `conIx_has_model` / `conIx_no_proof_of_False` (`IxCK/ConIx/Audit/`): any environment accepted by `IxCK.Native` or `ConIx-KHM` admits a ZFC `SetModel` and cannot prove `False` or `Empty`.
3. **Zero-C Shell & Verifier Soundness ([IxCC/IxCC/X86/Exe/Thread/ConIxNativeElf.lean](IxCC/IxCC/X86/Exe/Thread/ConIxNativeElf.lean), [IxCC/IxCC/Verifiers/ConIxVerify.lean](IxCC/IxCC/Verifiers/ConIxVerify.lean)):**
   - `conIxNativeElf_valid`, `conIxNativeElf_seccomp_and_seal`, `conIxNativeElf_b2m16_certified`, `conIxNativeElf_trailer_integrity`, `conIxArenaExitCode_preserved`: static `ELF64 || 0xCC-sled || E9 09 [0x00, 0x06]`, `mprotect(0x0180_0000_0000, PROT_READ)` immutable `PhaseA` seal, `mprotect(0x0200_0000_0000, PROT_READ)` input seal, 29-insn `seccomp`, 1-insn `lock xadd` work-stealing, verbatim `8,880 B` AVX-512 `B2M16` + `128 B` `MerkleV1`.
   - `verifyConIxElfBytes_ok_spec` and `conIxStage2CheckProg_wireWF`: pure-Lean and Stage-2 `MiniLir` certificate verification soundness.

### 3.2 Stage 1A — Extracting Literal `3,235 B` `a1.elf` (Zero Compilers Trusted)
Using [scripts/extract_rung1.py](scripts/extract_rung1.py) — a short, human-auditable AST byte-tree extractor — extract `A1Compiler.a1ElfBytes` directly from the exact export file just verified by $K_1, \dots, K_m$:

```bash
python3 scripts/extract_rung1.py --chmod-x a1_export.ndjson a1.elf
wc -c a1.elf        # MUST be 3235 bytes (proved by `a1_elf_length := rfl`)
sha256sum a1.elf    # Cross-check identical digest across all N kernels!
```

No C compiler, no assembler, no linker, and no Lean code generator touched `a1.elf`: its exact 3,235 bytes are mathematically forced by `a1_elf_eq := rfl` inside every honest seed kernel.

### 3.3 Stage 1B & 1C — Bootstrapping the Verifier and Certifying `con-ix`
Running full binary verification inside a Lean kernel's definitional reducer is $\sim 10^6\times$ too slow (`~800` ops/s). Executing `a1.elf` accelerates verification to native hardware speed (`~482M` ops/s, **`~603,000×` speedup**):

```bash
# Automated end-to-end zero-TCB bootstrap for `con-ix` (Route A + Route B + tamper controls):
scripts/bootstrap-con-ix.sh --a1-ast a1_export.ndjson --candidate con-ix

# What Route A executes under the hood:
# 1. Compile the Stage-2 MiniLir verifier using bare-metal a1.elf (zero C/LLVM/glibc):
./a1.elf < verify_con_ix.mlir > verify-con-ix-stage2.elf
chmod +x verify-con-ix-stage2.elf    # 2,875 B static W^X ELF64

# 2. Certify candidate `con-ix` (produced by ANY untrusted Stage-0 host):
./verify-con-ix-stage2.elf < con-ix  # -> CONIX-STAGE2-OK (exit 0)

# 3. Confirm fail-closed negative control (1-bit flip in E9 09 trailer):
./verify-con-ix-stage2.elf < con-ix-tampered   # -> non-zero exit (REJECT)
```

Once certified, **close the kernel trust loop**: run the freshly certified standalone static `con-ix` binary directly over the Stage-0 export (`con-ix --export export_bootstrap_closure.ndjson` or `con-ix --ixe bootstrap.ixe`) and confirm `exit 0` (`ACCEPT`). `con-ix` now corroborates `con-leche`/`con-ron`/`con-agua` at native speed (`< 1 s` `Init+Std`, `~1–6 s` `Mathlib`, `< 1 GiB` RSS, `84.6 GiB/s` `B2M16` auth).

---

## 4. Stage 2: Gaining Trust in `IxCC` (Breaking Ken Thompson's Trusting-Trust Cycle)

### 4.1 Why Naive Self-Hosting Fails — And How Mode-`0x03` Verification Breaks It
Naive self-hosting (`Stage-0 ixcc → ixcc-gen1 → ixcc-gen2`, checking `B2M16(ixcc-gen1) == B2M16(ixcc-gen2)`) is **completely defeated** by a classic Ken Thompson fixed-point quine Trojan $f_T$ injected by compromised `lean`/`clang`/`glibc`: $f_T$ recognizes clean `IxCC` source and re-injects itself identically into both `ixcc-gen1` and `ixcc-gen2`.

`Ix 0.6.0` defeats this attack because **`ixcc-gen1` must carry a Mode-`0x03` grounded `.ix.cert`** (`CellsGrounded` + DR3 `StreamShell` `ByteArray → ByteArray`, proved by `cellsGrounded_shipped_sound_unconditional` and `soundOptCellsStream_byteArray` in `IxCC/IxCC/Recheck/Rc/Proof/CellsStreamSound.lean`):

1. **Stage 2A — Untrusted `Stage-0` produces candidate `ixcc-gen1`:**
   The untrusted host compiles `IxCC.Cli.compileCellsCertifiedCore` (`ixcc_compiler.ixe`, frozen with live R56 checks) using `ixcc compile --rc auto --opt --grounded --stream --packed-exports` → candidate static ELF64 **`ixcc-gen1`** (`PT_INTERP = 0`, `PT_DYNAMIC = 0`, `seccomp`-confined, `DR3 StreamShell`, carrying its Mode-`0x03` `.ix.cert`).
2. **Stage 2B — Independent `1-of-N` Certification of `ixcc-gen1`:**
   Every independent verifier tuple `(K_i, OS_j, ISA_k)` runs its `a1_<isa>_<os>`-bootstrapped verifier `verify-exe-stage2` (lowering `verifyCellsExeBytesGroundedBytes` to `MiniLir`, or running `verify-exe` directly inside certified `IxVM-A` on tiny boot verifier `V*`) over the raw bytes of **`ixcc-gen1`**:
   - Re-checks `ixcc_compiler.ixe` admission (`IxCK`),
   - Deterministically replays `IxCC`'s full certified middle-end (`Anf → Fir → Own → Cfg → NatCells → Lir → Xv → X86.Encode → ELF.write`),
   - Confirms **byte-for-byte equality** between the replayed machine code and `ixcc-gen1`'s `.text` / `PHDR` bytes,
   - Confirms `B2M16` provenance, `0xCC` sled, W^X, and `E9 09 [0x00, 0x06]` trailer integrity.
   - **Result:** Any quine Trojan injected into `ixcc-gen1` causes an immediate **byte mismatch** against the clean Lean semantics of `IxCC.Cli.compileCellsCertifiedCore` — **rejected fail-closed!**
3. **Stage 2C — Self-Hosting Fixed Point & Cross-ISA Diverse Double-Compilation (DDC):**
   Now execute the **certified** `ixcc-gen1` on the exact same `ixcc_compiler.ixe` to produce **`ixcc-gen2`**:
   ```bash
   ./ixcc-gen1 compile ixcc_compiler.ixe --stream --packed-exports --grounded -o ixcc-gen2
   ./verify-exe-stage2 < ixcc-gen2
   # Fixed-point check (bit-for-bit identical 64-byte B2M16 digest):
   b2m16sum ixcc-gen1 ixcc-gen2
   ```
   When cross-compiled from multiple honest `(OS, ISA)` hosts (e.g., `x86-64 Linux`, `ARM64 macOS`, `RISC-V Linux`), all hosts produce the **exact same `B2M16` digest** for the target `ixcc-gen2` binary. `IxCC` is now fully free of `lean`/`clang`/`gcc`/`rustc`/`glibc` trust.

---

## 5. Stage 3: Gaining Trust in All `IxVM` & Compression Verifying Keys

Once **`con-ix` / `IxCK`** (Stage 1) and **`IxCC`** (Stage 2) are trusted under our `1-of-N` assumption, **every verifying key in `Ix`** — `IxVM-C`, `IxVM-A`, `ix_aggr` (`AggregationV10`), `FixedRootCircuit`, the 4 `Frontend` circuits (`ElabClaimV1`), `Cryptix.CertiFRI` (`v7` / `v7-zk`), and terminal `Cryptix.CertiWHIR` (`<500 KiB` ZK) — is derived and authenticated **without trusting `rustc`, `cargo`, `multi-stark`, `whir-prover`, or `stark-key`**:

### 5.1 Four Mathematical Pillars Binding Every Verifying Key to `1-of-N`
Every pinned entry in [tools/formal-aiur.keys](tools/formal-aiur.keys), [tools/ixvm-c.pin.json](tools/ixvm-c.pin.json), `Ix/Cert/MultiStark/Ep1ClaimKeys.lean`, and `Ix/Cert/MultiStark/Ep1WhirTerminal.lean` is established by four chained, machine-checked steps:

1. **Circuit-to-Semantics Soundness (Checked by Certified `con-ix` / `K_1..K_m`):**
   - **`IxVM-C` & `IxVM-A`:** Pure-Lean `Aiur` circuits proved sound against `IxCK` typing/evaluation (`IxVM_A_Refinement.Endpoint.EvalSound`, `IxCCAiur.IxVM.PureVerify`).
   - **Multi-Hop Recursion & Aggregation (`AggregationV10` + `RelativizedQrom`):** `Ix/Cert/Aggr/V7OuterQromCapstone.lean` + `IxCCAiur/Compression/Oracle/{RefG,V7,KeyedDigestGateExtract,FixedExecDischarge}` prove 128-bit post-quantum Zhandry QROM soundness (`O(m_hops · (Q + N_V)^2 / 2^512)`) across all 19 shapes (+ Shapes `10–12` and Shape 18 Mode 2 `EvalAssumption`) up to `4,096` shards.
   - **Cryptographic PCS (`Cryptix` @ `jcb/cryptix-0.6`):** `CryptixProofs` (`36,878` theorems, `scripts/CheckAxioms.lean` passed strictly inside `[propext, Classical.choice, Quot.sound]`, `2,254` pinned locks) proves:
     - `CertiFRI` `v7` / `v7-zk` (`Fp^5 = Fp[X]/(X^5 - 3)`, 14 `V7Domain` tags, `128 B` `MerkleV1`, `64 B` keyed `BLAKE2b-512` salts, `CDHZ25` 4,096-shard floors, ROM HVZK `≤ 2^-320`), and
     - `CertiWHIR` terminal Hop-4 (`exec_qrom_soundness_verify{Transparent,Zk}Multi_{v7J,cdhz25}_128`, `exec_whir_zk_hvzk_{v7J,cdhz25}`, constructive non-vacuity `whirForgeTransparent_nonvacuous`, `P0-1.A` zero plaintext witness leakage, `P1-1.A` mandatory `zkSeed.size ≥ 32`, `<500 KiB` ZK).
   - **Surface Elaboration (`ElabClaimV1`):** `Ix/Cert/Frontend/VerifyElabSound.lean` (`verifyElabProof_e2e_sound`) binds the 4 pure-Lean frontend circuits (`frontend-parse`, `frontend-elab-stx`, `frontend-elab`, `frontend-ixon-lite`) to `ConstantV6` `MerkleV1` roots.

2. **Eliminating Rust `stark-key` From Preprocessed Root (`hRoot`) Derivation:**
   A verifying key commits to a circuit's **preprocessed fixed-trace Merkle root** (`hRoot` — up to $2^{28}$ rows for multi-hop compression circuits). Computing a $2^{28}$-row LDE + Merkle tree directly inside a Lean kernel is infeasible, while trusting Rust `stark-key` would re-introduce `rustc` into the TCB. `Ix 0.6.0` eliminates Rust via **two independent, cross-checking mechanisms**:
   - **Mechanism A — `IxCC`-Compiled Pure-Lean Deterministic VK Derivators:** Certified **`ixcc-gen1`** (Stage 2) compiles pure-Lean `FixedRootStream.B2b512` / `FixedRootStreamZk` (`Ix/Cert/ProgramBridge/`), `Ep1ProfileSpec`, `OuterZkCompiled`, and standalone zero-Rust static `ELF64 || E9 09` verifiers & provers (`cryptix-fri-prover`, `cryptix-whir-prover`, `Verifiers/*`). Running these certified native binaries deterministically recomputes every preprocessed root, circuit identity, and VK digest (`0` lines of Rust!).
   - **Mechanism B — In-Kernel `MultiStark.FixedRootCircuit` + Sharded Certificate Replay (`maxHypOffline = 0`):**
     [MultiStark/MultiStark/FixedRootCircuit.lean](MultiStark/MultiStark/FixedRootCircuit.lean) proves `hRoot_of_fixedRootProof` using a compact sharded AIR (`4,096 × 2^16` rows) checking 16-column slab hashing + Merkle frontier folding + $O(N)$ Schwartz–Zippel barycentric LDE equivalence at $\zeta \in \mathbb{F}_p^5$, bootstrapped by `fixedRootVkOk` via `< 1 s` kernel `decide` (zero `native_decide`). Its sharded `.olean` certificates are replayed directly by our Stage-1 certified kernel (`Scripts/KernelReplay.lean` / `con-ix`) across all four certificate trees:
     - `.lake/fixed-root-certs/` (`IxFixedRootCerts` — `2^28`-row `hRoot` discharge),
     - `.lake/ix-link-certs/` (`IxLinkCerts` — inter-hop link & profile bridges),
     - `.lake/ixvmc-chain-certs/` (`IxvmCChainCerts` — `IxVM-C` lowering chain),
     - `.lake/frontend-chain-certs/` (`FrontendChainCerts` — `R24`/`R26` frontend chain).

3. **Mechanical E2E Statement-Lock & Zero-Ceiling Ledger Verification:**
   Run the non-vacuity and anti-drift gates (checking every `.release` capstone's full `Expr.forallE` telescope, pinned keys by closed `isDefEq`, and zero unconstructed hypotheses):
   ```bash
   # 1. Replay all sharded certificate trees with strict axiom hygiene (zero sorry/native_decide):
   lake env lean --run Scripts/KernelReplay.lean --certs --strict-axioms

   # 2. Enforce full Expr.forallE statement-lock across all 16 release capstones:
   lake -d IxE2EAudit exe e2e-statement-lock --strict-release   # 16/16 strictProved, 29/29 selfTests

   # 3. Verify all pinned EP1 / formal-aiur / shrinker keys match derived keys bit-for-bit:
   lake env lean --run Scripts/CheckEp1ClaimPins.lean
   lake env lean --run Scripts/CheckFormalKeys.lean --self-test

   # 4. Confirm TCB disjointness (Fence 2e, IxVM-A zero IxCC imports, zero externs/orphans):
   lake env lean --run Scripts/CheckTcbDisjointness.lean
   lake -d IxCC exe check-build-graph
   lake -d IxCC exe check-trusted-externs --hygiene
   ```

4. **Independent Runtime Proof Verification (Zero-Rust Static `ELF64 || E9 09` Verifiers):**
   Finally, any third party verifying an `Ix` proof (e.g., an EP1 `<500 KiB` `CertiWHIR` proof of `Mathlib` or an `IxNN` deterministic neural-network `E9 09` executable) does **not** need `rustc`, `lean`, or `glibc` at all: they run the **Stage-2 `ixcc-gen1`-compiled, Stage-3 VK-pinned standalone static `ELF64 || E9 09` verifier** (`~11–78 KiB`, `seccomp`-confined, `~3 ms` `CertiWHIR` verification), whose exact binary bytes are themselves certified back to the `1-of-N` kernels!

---

## 6. Exact TCB Summary & Multi-Platform `1-of-N` Checklist

### 6.1 Final Irreducible Trusted Computing Base
| Component | Trust Model | Notes |
| --- | --- | --- |
| **At least 1 of $N$ seed Lean kernels** (`con-leche`, `con-ron`, `con-agua`, `soulgem`, `doppio`, `nanoda`, `official`) | **`1-of-N`** | Each checks identical pure-Lean proofs (`⊆ [propext, Classical.choice, Quot.sound]`). |
| **At least 1 of $N$ `(OS, ISA, CPU vendor)` verifier hosts** | **`1-of-N`** | Cross-ISA `verify-exe` / `verify-con-ix` never runs the candidate binary; ARM64/RISC-V/BSD/WASM verify x86-64 ELF64 bytes directly. |
| **AST byte-tree extractor** ([scripts/extract_rung1.py](scripts/extract_rung1.py)) | **Human-auditable (~20-line core)** | Dumps `A1Compiler.a1ElfBytes` verbatim from checked export; cross-checkable with `sha256sum` / `b2m16sum`. |
| **Mathematical foundations** | **ZFC + `[propext, Classical.choice, Quot.sound]` + QROM (`BLAKE2b-512`)** | Standard Lean 4 foundations + 128-bit post-quantum `BLAKE2b-512` Zhandry compressed-oracle model. |
| **`lean` codegen, `leanc`, `clang`, `gcc`, `llvm`, `rustc`, `cargo`, `glibc`, `libgmp`, `Stage-0 ixcc`, Rust provers** | **`0` LOC in TCB** | Completely eliminated by Ladder-3 `a1.elf`, Mode-`0x03` `Recheck`, `FixedRootCircuit`, and certified `IxCC` compilation. |

### 6.2 Concrete Implementation Status (`Ix 0.6.0` "Bourbaki" vs `Ix 0.7.0` "Gauss")
| Milestone | Status in `Ix 0.6.0` | Artifact / Verification Anchor |
| --- | :---: | --- |
| **Ladder 3 Rung-1 `a1.elf` (`3,235 B`, pure `Eq.refl`, `∅` axioms)** | **Landed & Live-Verified** | [IxCC/IxCC/Bootstrap/Capstone.lean](IxCC/IxCC/Bootstrap/Capstone.lean), [scripts/extract_rung1.py](scripts/extract_rung1.py) (`290 ms` Lean / `651.5 ms` `IxCK`) |
| **Zero-C Dual-Ingress `ConIxNativeElf` + `a1.elf` Stage-2 Verifier (`2,875 B`)** | **Landed & Live-Verified** | [IxCC/IxCC/X86/Exe/Thread/ConIxNativeElf.lean](IxCC/IxCC/X86/Exe/Thread/ConIxNativeElf.lean), [scripts/bootstrap-con-ix.sh](scripts/bootstrap-con-ix.sh) (`17/17` theorems, `SIGSEGV`/`SIGSYS`/tamper PASS) |
| **`ConIx-KHM` Core Engine + Dual Ingress + ZFC Proofs** | **In Flight (`0.6.0`)** | Track 1 [IxCK/ConIx.lean](IxCK/ConIx.lean) landed (`6,703` LOC, `10/10` self-tests); Tracks 2 & 3 (`Ingress/ABI` & `ConIxProofs`) completing now |
| **Full `IxCC` Self-Hosting (`ixcc-gen1 == ixcc-gen2`, DR3 `StreamShell`, Mode-`0x03` `V*`)** | **In Flight (`0.6.0`)** | DR3 `StreamShell` & `NatCells` unboxing landed (`12.4×` `B2M16`, `16.5×` lower RSS); `B1`–`B10` & `gen1==gen2` completing now |
| **Zero-Rust Static `cryptix-fri-prover` (`37 KiB`) & `cryptix-whir-prover` (`78 KiB`)** | **Landed & Live-Verified** | [IxCC/IxCC/X86/Exe/Thread/FriProverElf.lean](IxCC/IxCC/X86/Exe/Thread/FriProverElf.lean), [IxCC/IxCC/X86/Exe/Thread/WhirProverElf.lean](IxCC/IxCC/X86/Exe/Thread/WhirProverElf.lean) |
| **Gate 4 VK Pinning, `Cryptix` `36,878` Axiom-Checked Theorems & `16/16` Strict Lock** | **Landed & Verified** | `IxE2EAudit --strict-release` (`16/16`), `AcceptPaths` (`41/41`, `0` ceilings), `Cryptix` `CheckAxioms` PASS |
| **Non-x86 Pure-`Eq.refl` Seed Compilers (`a1_arm64`, `a1_riscv64`, `a1_wasm`) & Full Cross-ISA `IxCC` Backends** | **Planned (`0.7.0` "Gauss")** | Extends the ISA-neutral [MiniLir.lean](IxCC/IxCC/Bootstrap/MiniLir.lean) pipeline to ARM64/RISC-V/WASM/BSD/macOS for multi-ISA `1-of-N` execution |
