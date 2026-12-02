# Peer-compiler comparison

IxCC's x86-64 output measured against verified compilers (CompCert, CakeML),
production functional compilers (Lean 4's `leanc`, OCaml 5, OxCaml, Koka 3.2.2)
and optimizing C/C++ compilers (GCC, Clang) on the 27 canonical fixtures of the
K1–K5 ladder ([fixtures](../fixtures/README.md)) plus 3 extended cross-peer
fixtures ([`extra-fixtures.json`](extra-fixtures.json): `deriv`, `fannkuch`,
`nsieve`). It implements the [benchmark design](../../docs/benchmark-plan.md)'s
"reference toolchains" rows and produces the native comparison table of the Ix
paper. Like the [runner](../runner/README.md), it is optional: no CI check
builds these compilers.

## Rows

Every row computes the fixture's `entry` on the same arguments and prints
the Lean `main`'s output. Every output is compared with the fixture's oracle
before a row is measured, and again on every measured run. All standalone
certified `ixcc` executables are built with `--embed-cert` (Mode `0x01` or
`0x02`) and checked with `ixcc verify-exe` during `bench-peers check`.

| Row | Diagnostic | Memory policy | Source & Build |
| --- | --- | --- | --- |
| `ixcc` | no | RC (auto, fallback immortal) | certified: `ixcc compile --rc auto` (explicitly passed; never silently `--rc off`); standalone `--exe --embed-cert` for `Nat` results, else [`ixcc_harness.c`](ixcc_harness.c) |
| `ixcc-off` | no | immortal bump (zero free) | certified: `ixcc compile --rc off` (immortal bump arena; always pair with `ixcc-rc` and peak RSS) |
| `ixcc-opt` | no | RC (auto, fallback immortal) | certified: `ixcc compile --rc auto --opt` (`OptReplay`: `ixcc/opt-cert/1` or `ixcc/rc-opt-cert/1`) |
| `ixcc-off-opt` | no | immortal bump (zero free) | certified: `ixcc compile --rc off --opt` (`OptReplay` on immortal bump arena) |
| `ixcc-rc` | no | plain RC + cell reuse | certified: `ixcc compile --rc on` (`ixcc/rc-cert/2`; single-threaded RC with Perceus-style cell reuse) |
| `ixcc-rc-opt` | no | plain RC + cell reuse | certified: `ixcc compile --rc on --opt` (`ixcc/rc-opt-cert/1`; plain RC + `OptReplay`) |
| `ixcc-bignat` | **yes** (K4–K5) | immortal bump (zero free) | `ixcc compile --rc off --bignat` (`Cli.lean` requires `--rc off` with `--bignat`; kept diagnostic until end-to-end `lowerRepBig` refinement and C-1 library digest pinning land) |
| `ixcc-bignat-opt` | **yes** (K4–K5) | immortal bump (zero free) | `ixcc compile --rc off --bignat --opt` (diagnostic for the same reason) |
| `lean-clang` | no | RC + cell reuse (`libleanrt`) | `lean -c`; `leanc -O3 -DNDEBUG -fomit-frame-pointer -momit-leaf-frame-pointer`, unhardened |
| `clang-O2`, `gcc-O2` (`-O3` on request) | no | manual / twin-specific | the C/C++ twin at that level, unhardened, frame pointers omitted; `--rc-twins` substitutes intrusive-RC recycling C++ twins for `nqueens` and `const_fold` |
| `compcert` | no | manual / intrusive-RC C99 (K2–K3) | `ccomp -O -fstruct-passing`; uses pure-C99 intrusive-RC twins on K2–K3 (`nqueens.c`, `rbmap.c`, `const_fold.c`) in addition to all C K1/K4/K5 twins |
| `ocaml` | no | tracing GC (OCaml 5) | [`twins/<f>/<f>.ml`](twins), `ocamlfind ocamlopt -O3`, OCaml 5.4.0 with flambda |
| `oxcaml` | no | tracing GC (OxCaml 5) | the same `.ml`, `ocamlfind ocamlopt -O3`, OxCaml 5.4.0+ox (flambda2) |
| `cakeml` | no | copying GC (`--gc=simple`) | [`twins/<f>/<f>.cml`](twins), `cake --target=x64 --reg_alg=2 --gc=simple`, linked with `basis_ffi.c` |
| `koka` | no | Perceus RC + FBIP | [`twins/<f>/<f>.kk`](twins), `koka -O2` (Koka 3.2.2) across core Perceus/K1–K3 suite (`fib`, `sfib`, `nqueens`, `rbmap`, `rbmap_checkpoint`, `const_fold`, `binarytrees`, `reverse`, `list-qsort`, `foldl`, `queue`, `deriv`) |

"Unhardened" means `NIX_HARDENING_ENABLE=`: nixpkgs' compiler wrappers
otherwise add `-fzero-call-used-regs`, frame pointers, stack protectors and
PIE, which upstream compilers do not.

**Twins & Extended Suite.** The OCaml, CakeML, Koka, and pure-C99 K2–K3
programs are direct ports of the Lean fixtures: same algorithm, data structures,
recursion shape, and iteration counts, idiomatic in the target language.
`extra-fixtures.json` adds 3 pure-integer/ADT/array benchmarks that bridge
CompCert, CakeML, OCaml, Koka, Lean 4, and IxCC (controllable via
`--suite core|extended|all`, default `all`):

- `deriv` (K3): symbolic differentiation & algebraic simplification of $x^x$
  (standard Koka/Perceus/Lean/OCaml/CakeML symbolic AST workload).
- `fannkuch` (K4): CLBG Fannkuch-Redux integer-array permutation kernel.
- `nsieve` (K4): CLBG Sieve of Eratosthenes over a byte flag array.

The canonical 27-fixture `IxCC/benchmarks/fixtures/manifest.json` is left
unmodified.

## Profiles

- **Process** (all fixtures): each program once per process at the bench
  arguments; the time runs from just before `fork` to the return of `wait4`
  ([`launch.c`](launch.c): the child pinned to one CPU before `exec`, the stack
  soft limit raised to the hard limit, as Lean's harness does), so it includes
  start-up, the runtime's initialisation and exit. Peak RSS (`ru_maxrss`), user
  and system time, faults and context switches come from `wait4`'s `rusage`.
  `ixcc_harness.c` gates `REGION_BUMP_BYTES=...` stderr logging behind
  `IXCC_PRINT_BUMP=1` so timed runs pay zero extra stderr syscall overhead.
- **Entry** (K1): the operation alone, repeated in one process
  (`REPS WARMUP ARGS`, printing `REPS RESULT NS_PER_OP SINK HEAP`). The C rows
  and `ixcc` use the runner's [driver](../runner/entry/driver.c) and adapters;
  OCaml, OxCaml and CakeML have the same protocol in their own harness
  (`twins/ocaml/bench_entry.ml`, `twins/cakeml/bench_entry.cml`), selected by
  `--entry`. `calibrate` picks `REPS` so a timed chunk lasts about 250 ms.

Both profiles run paired, randomised blocks: in each block every fixture's
rows run back to back in a shuffled order on the same CPU. With `--gate`, a
block counts only if the CPU's SMT siblings stayed under 10% busy and at
most that many other CPUs were over half busy; a disturbed block is kept,
marked invalid and run again. The report gives each row's median, the
median paired ratio row / base with a 95% bootstrap interval per fixture,
median peak RSS per fixture, and per rung the geometric mean over the fixtures
both rows have, with a hierarchical-bootstrap interval and the fixture count.

## Fairness & Methodology Guarantees

`bench-peers` enforces and documents the following fairness rules directly in
`build.json`, `report.md`, `report.json`, and `paper-table.tex`:

1. **Memory-management transparency (immortal vs RC vs GC):**
   `ixcc` explicitly passes `--rc auto` (never silently defaulting to
   `--rc off`). Immortal bump rows (`ixcc-off`, `ixcc-off-opt`, `ixcc-bignat`,
   `ixcc-bignat-opt`) perform zero deallocation in a 32 GiB `MAP_NORESERVE`
   arena and must always be read alongside certified `ixcc-rc` / `ixcc-rc-opt`
   and the **Peak RSS** table in `report.md`.
2. **Non-leaking C++ controls (`--rc-twins`):**
   Upstream `nqueens/upstream/nqueens.cpp` and `const_fold/cfold.cpp` never
   free memory. Passing `--rc-twins` compiles the intrusive single-threaded RC
   recycling controls (`nqueens_rc.cpp`, `cfold_rc.cpp`) instead. Note also
   that `rbmap`'s upstream C++ twin uses mutable `std::map` (`int` keys) and
   `rbmap_checkpoint.cpp` uses atomic `std::shared_ptr`. CompCert's pure-C99
   K2–K3 twins (`twins/{nqueens,rbmap,const_fold}/*.c`) all use single-threaded
   intrusive RC with deterministic deallocation (zero leaks).
3. **`sum-loop` closed-form collapse:**
   Clang and GCC collapse `sum-loop` to $O(1)$ closed-form arithmetic while
   Lean/IxCC/OCaml/CakeML execute $10^8$ loop iterations. `report` flags these
   cells and **excludes `sum-loop` from Clang/GCC K1 geometric means**.
4. **K1 startup bias:**
   `tak`, `gcd`, and `even-odd` take `< 10 ms` per process, where static
   zero-libc IxCC `--exe` (~0.2 ms startup) differs from glibc/OCaml/Lean
   (~2–5 ms). `paper-table.tex` computes K1 headline geometric means **strictly
   from the `entry` profile** (emitting `---` rather than falling back to
   process-profile K1).
5. **K5 bignum stratification & `big-div` operation count:**
   `report.md` stratifies K5 into **GMP-assembly peers** (`lean-clang`, C,
   `compcert`, `ocaml`, `oxcaml` — hand-tuned x86-64 assembly FFT/Toom/ADX) vs
   **verified pure bignums** (`ixcc-bignat`, `ixcc-bignat-opt`, `cakeml`).
   Upstream `fixtures/big-div/big_div.c` performs one fused `mpz_tdiv_qr` call
   per iteration whereas Lean, IxCC, OCaml, and CakeML compute `div` and `mod`
   separately (2× work); pass `--fair-big-div` to build the 2-call
   [`twins/big-div/big_div_fair.c`](twins/big-div/big_div_fair.c) twin
   (`mpz_tdiv_q` + `mpz_tdiv_r`).
6. **Code-size (`textBytes`) runtime inclusion:**
   `ixcc` `.text` measures `f.o`, which embeds IxCC's entire LIR runtime
   (`rt_rc_*`, `rt_bignat_*`), whereas `lean-clang` `.text` measures `f.o`
   alone (excluding shared `libleanrt`).
7. **Peer runtime & harness asymmetries:**
   - **OCaml:** K1 `bench_entry.ml` calls the benchmarked function through an
     indirect closure (`Sys.opaque_identity`), and stock OCaml boxes `Int64` in
     `gcd`'s 63-bit loop (`twins/ocaml/STATUS.md`).
   - **CakeML v3479:** lacks bitwise/shift ops on `int` (K5 emulates `^^^` /
     shifts via `div`/`mod`/`pow2`), boxes every `Word64` op (hurting `blake3`),
     and uses `--gc=simple` copying GC whose speed is heap-size sensitive
     (`CML_HEAP_SIZE` tuned per fixture in `twins/cakeml/env.json`).
   - **IxCC `blake3` under `--rc on`:** `ixcc_harness.c` (`RET_BLAKE3`) handles
     both DR3 packed `ByteArray` cells (`tag = 0x7F02`, `scan = 0x00`) and
     certified RC boxed `Array UInt8` cells (`tag = 0x7F01`, `scan = 0xFF`).

## Toolchains

[`shell.nix`](shell.nix) builds every compiler from the nixpkgs revision the
root `flake.lock` pins (GCC 14.3.0, Clang 21.1.2, GMP 6.3.0, CompCert 3.16,
OCaml 5.4.0 with flambda and Zarith 1.14, Koka 3.2.2) and the CakeML v3479
bootstrap, and exports each by absolute path (`BENCH_*`). OxCaml is not in
nixpkgs: [`oxcaml.sh`](oxcaml.sh) builds the switch `ox` (5.4.0+ox, with
Zarith) from pinned revisions of the OxCaml and default opam repositories
and writes `oxcaml.json`. Lean and `ixcc` come from the root development
shell. [`toolchains.json`](toolchains.json) records these pins, beside the
runner's [`../toolchains.json`](../toolchains.json).

## Running

From the repository root, on the benchmark host:

```sh
# toolchains (once)
nix-shell IxCC/benchmarks/comparisons/shell.nix --run true
nix-shell IxCC/benchmarks/comparisons/shell.nix --run 'IxCC/benchmarks/comparisons/oxcaml.sh TOOLS'
nix develop --command bash -c 'lake -d IxCC build ixcc && lake build ix'

# optional: pre-freeze and pre-compile BigNat library once (emits bignat-bootstrap.json + bignat-compiled.json)
nix develop --command lake -d IxCC env lean --run IxCC/benchmarks/comparisons/FreezeBigNat.lean .lake/build/bin/ix OUT/bignat

# setup: closures (with --equations --word-equations), programs, verify-exe + oracle checks
peers() { nix develop --command nix-shell IxCC/benchmarks/comparisons/shell.nix --run "cd IxCC/benchmarks/runner && $*"; }
peers lake build bench-peers
peers ./.lake/build/bin/bench-peers freeze OUT
peers ./.lake/build/bin/bench-peers build OUT --rc-twins --fair-big-div --oxcaml TOOLS --bignat-lib OUT/bignat/bignat-compiled.json
peers ./.lake/build/bin/bench-peers check OUT --bench

# the measured session, on an otherwise idle host
IxCC/benchmarks/comparisons/run.sh OUT [CPU] [BLOCKS] [ENTRY_BLOCKS]
```

`build` records every outcome in `OUT/build.json`: `built`, `declined`,
`rejected`, `unsupported` or `failed`, along with memory policies, fairness
flags, commands, compile time, SHA-256, `.text`, file size, and `--embed-cert`
status. `check --bench` verifies SHA-256 digests, runs `ixcc verify-exe` on
every standalone certified `ixcc` executable, and checks every program at both
test and bench sizes against the oracle (`OUT/check.json`). `report` writes
`report.md`, `report.json` and `paper-table.tex`.
