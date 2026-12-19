# Installing and Building Ix 0.5.0

Ix 0.5.0 (Lean `4.34.1`, CertiFRI `784c2b89`) ships three primary executables:

| Binary | Role | Typical size | CUDA / Prover linked |
|---|---|---:|---|
| `ixck` | Standalone certified Ixon kernel checker (IxCK) and host admission verifier (`check`, `verify-host`; `--version` reports `4.34.1\|0.5.0`) | ~149 MB | Neither (CPU-only) |
| `ix` | Compiler, `.ix` frontend (`ix elab`), sharder, prover, aggregator, transparent STARK shrinker, verifier, and `ix margin` CLI (`--version` reports `4.34.1\|0.5.0`) | ~705 MB (CPU build) | CPU default; CUDA opt-in via `IX_CUDA=1` |
| `ixcc` | Certified Lean-to-x86-64 compiler (`IxCC/`, `0` native externs, supports grounded standard-input executables) | — | CPU-only |

## 1. Prerequisites

- **Operating system:** Linux (`x86_64-linux` primary target for proving, CUDA, `ixcc`, and the Nix flake; `aarch64-linux` supported for CPU builds). macOS is not currently supported.
- **Lean toolchain:** `leanprover/lean4:v4.34.1` (pinned in [`lean-toolchain`](../lean-toolchain), managed by `elan`).
- **Rust toolchain:** `1.98.1` (pinned in [`rust-toolchain.toml`](../rust-toolchain.toml), managed by `rustup`).
- **System build dependencies:** `clang`, `libclang`, `pkg-config`, OpenSSL headers (`libssl-dev`), `zstd`, `git`, `curl`.
- **Optional Nix:** Nix with flakes enabled (`nix build` / `nix develop`) provides pinned toolchains and system headers automatically.
- **Optional CUDA (GPU proving):** NVIDIA driver and CUDA toolkit (`nvcc`); set `CUDA_HOME` or `NVCC` if `nvcc` is not on `PATH`.

## 2. Source-Build Memory Requirement (~56 GiB Peak)

> [!IMPORTANT]
> **Source builds peak at ~56 GiB RSS** while compiling `IxCK/Kernel/Binding/Witness.lean`, which elaborates and kernel-checks the role-binding witness directly in Lean.
> - Plan for a **64 GiB RAM host** (or at least 32 GiB RAM with ample fast swap) for cold source builds.
> - Cap Lean worker concurrency when memory is tight (`LEAN_NUM_THREADS=4` to `6`, `CARGO_BUILD_JOBS=6`).
> - Runtime verification (`ixck check`, `ix verify`, `ix margin verify`) does **not** require this memory and runs comfortably on an **8–16 GiB CPU host** (see [hardware.md](hardware.md)).

## 3. Building with Nix (Recommended for Reproducibility)

From the repository root:

```sh
# Build the CLI, standalone kernel checker, or certified x86-64 compiler via Nix
nix build .#ix
nix build .#ixck
nix build .#ixcc-cli

# Or enter a dev shell with Lean, Rust, and system libraries on PATH
nix develop
```

Without `--outer-vk` and `--outer-meta`, `ix verify` checks a multi-hop (`lean-tiling2-v1`) shrunk
proof against the pinned outer verifying keys and metadata in the directory `IX_TILING2_OUTER_DIR`
(the six `outer-stark-*.vk` files and `outer-meta.json` of `tools/ep1-tiling2/`), or, when it is
unset, in `tools/ep1-tiling2/` of the checkout `ix` finds (`IX_ROOT`, the checkout it was built in,
or the working directory). The Nix package installs these files and its `ix` wrapper sets
`IX_TILING2_OUTER_DIR` to them; for another installed `ix`, copy the directory and set the
variable. Each file must match the BLAKE3 digest compiled into `ix` from
`tools/ep1-tiling2/manifest.json`, so the directory itself is not trusted.

## 4. Building from Source with Lake and Cargo

### Fetch prebuilt Mathlib artifacts first

Avoid compiling Mathlib from source on cold checkouts:

```sh
lake exe cache get
```

### Build the standalone kernel checker (`ixck`)

`ixck` links only the minimal CPU support library (`ix_rs`) and excludes the prover, networking stack, and CUDA:

```sh
lake build ixck
.lake/build/bin/ixck --version
.lake/build/bin/ixck --help
```

### Build the full `ix` CLI (CPU default)

```sh
lake build ix
.lake/build/bin/ix --version
.lake/build/bin/ix --help
```

On the first build after a compiler or certified-program revision change, `lake build ix` invokes `formal-codegen`, which compiles the certified Aiur programs into `.lake/aiur/` and generates native Rust executors in `.lake/build/formal-generated/`. Expect **~15–30 minutes** on a cold cache; subsequent builds reuse `.lake/aiur/` and skip Cargo when Rust inputs are unchanged.

### Build `ix` with CUDA (GPU proving)

On a Linux host with NVIDIA GPUs and `nvcc`:

```sh
# Multi-GPU STARK proving
IX_CUDA=1 lake build ix

# With device trace codegen (recommended for production GPU proving)
IX_CUDA_TRACE_CODEGEN=1 lake build ix

# Optional: compiled CUDA trace writers for formal IxVM
IX_FORMAL_COMPILED_TRACE=1 lake build ix
```

Lake auto-detects installed GPU SM architectures; set `MULTI_STARK_CUDA_ARCHS` explicitly for cross-builds (for example `120` for Blackwell or `80` for Ampere/CI).

CUDA builds place `libmulti_stark_cuda.so` in `.lake/build/lib/` and load it via `$ORIGIN/../lib`. If you copy `.lake/build/bin/ix` out of the build tree, copy `.lake/build/lib/` beside it. A binary linked by the Nix Rust toolchain on a non-NixOS Linux host runs on Nix glibc, whose loader does not search `/usr/lib/x86_64-linux-gnu`; the CUDA runtime then fails to open `libcuda.so.1` and reports "CUDA driver version is insufficient" (error 35). Give it the driver library and the matching `libstdc++`, and nothing else: `export LD_PRELOAD=/usr/lib/x86_64-linux-gnu/libcuda.so.1` and `export LD_LIBRARY_PATH="$(dirname "$(gcc -print-file-name=libstdc++.so.6)"):$LD_LIBRARY_PATH"`. Binaries built with the host toolchain need neither. (This note is restored from the removed GPU guide and was not re-tested for this release.)

### Build `ixcc` (certified Lean-to-x86-64 compiler)

```sh
lake -d IxCC build ixcc
lake -d IxCC exe ixcc --help
```

`ixcc` links zero native externs (`native_interfaces: []` in [`IxCC/docs/trusted-externs.json`](../IxCC/docs/trusted-externs.json)) and supports `ixcc compile --exe --stdin`, `ixcc check-cert --stdin`, and `ixcc verify-exe` for standalone certified x86-64 ELF binaries.

## 5. Sanity Check

```sh
# Verify pinned formal program keys match tools/formal-aiur.keys
lake env lean --run Scripts/CheckFormalKeys.lean

# Verify versions and standalone checker help
.lake/build/bin/ix --version      # 4.34.1|0.5.0
.lake/build/bin/ixck --version    # 4.34.1|0.5.0
.lake/build/bin/ixck --help
```

By default, content-addressed objects (`.ixe` blobs, claims, proofs, assumption trees) are stored under `~/.ix/store/`.
