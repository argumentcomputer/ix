# Peer-compiler comparison

IxCC's x86-64 output measured against verified compilers (CompCert, CakeML),
production functional compilers (Lean 4's `leanc`, OCaml 5, OxCaml) and
optimizing C compilers (GCC, Clang) on the 27 fixtures of the K1–K5 ladder
([fixtures](../fixtures/README.md)). It implements the
[benchmark design](../../docs/benchmark-plan.md)'s "reference toolchains" rows
and produces the native comparison table of the Ix paper. Like the
[runner](../runner/README.md), it is optional: no CI check builds these
compilers.

## Rows

Every row computes the fixture's `entry` on the same arguments and prints
the Lean `main`'s output. Every output is compared with the fixture's oracle
before a row is measured, and again on every measured run.

| Row | Source | Build |
| --- | --- | --- |
| `ixcc` | the closure of `entry`, frozen by `bench-peers freeze` | `ixcc compile` with certificate replay, `--rc auto`; a standalone `--exe` for a `Nat` result, otherwise the object with [`ixcc_harness.c`](ixcc_harness.c) |
| `ixcc-opt` | same | diagnostic: `--uncertified --opt` (not covered by certificate replay) |
| `ixcc-bignat` | same, K4–K5 | diagnostic: `--uncertified --bignat` (no certificate) |
| `lean-clang` | the fixture's Lean file | `lean -c`; `leanc -O3 -DNDEBUG -fomit-frame-pointer -momit-leaf-frame-pointer`, unhardened |
| `clang-O2`, `gcc-O2` (`-O3` on request) | the fixture's C or C++ twin | the manifest's command at that level, unhardened, frame pointers omitted |
| `compcert` | the C twin | `ccomp -O -fstruct-passing`; C++ twins (`nqueens`, K3) are unsupported |
| `ocaml` | [`twins/<f>/<f>.ml`](twins) | `ocamlfind ocamlopt -O3`, OCaml 5.4.0 with flambda |
| `oxcaml` | the same `.ml` | `ocamlfind ocamlopt -O3`, OxCaml 5.4.0+ox (flambda2) |
| `cakeml` | [`twins/<f>/<f>.cml`](twins) | `cake --target=x64 --reg_alg=2 --gc=simple`, linked with the release's `basis_ffi.c` |

"Unhardened" means `NIX_HARDENING_ENABLE=`: nixpkgs' compiler wrappers
otherwise add `-fzero-call-used-regs`, frame pointers, stack protectors and
PIE, which upstream compilers do not.

**Twins.** The OCaml and CakeML programs are ports of the Lean variant, not
of the C twin: the same algorithm, data structures, recursion shape and
iteration counts, idiomatic in the target language. Lean `Nat` is OCaml
`int` where every value provably fits (the header of each file says so),
`Int64` for `gcd`'s 63-bit arguments, and Zarith in K5; CakeML's `int` is
exact everywhere. Each file's header names the Lean definitions it ports and
any deviation; `twins/ocaml/STATUS.md` and `twins/cakeml/STATUS.md` record
the correctness checks and the runtime settings. The C and C++ twins are the
manifest's, unchanged.

**Numeric domains differ, and the report says so.** `ixcc` and Lean compute
exact `Nat`; the C twins use `uint64_t`, which is exact at the recorded
arguments. In K5, the `lean-clang`, C, CompCert and OCaml rows call GMP
(directly or through Zarith), while `ixcc-bignat` runs IxCC's pure-Lean
`BigNat` and CakeML its own bignums.

## Profiles

- **Process** (all fixtures): each program once per process at the bench
  arguments; the time runs from just before `fork` to the return of `wait4`
  ([`launch.c`](launch.c): the child pinned to one CPU before `exec`, the stack
  soft limit raised to the hard limit, as Lean's harness does), so it includes
  start-up, the runtime's initialisation and exit. RSS, user and system time,
  faults and context switches come from `wait4`'s `rusage`.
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
median paired ratio row / `ixcc` with a 95% bootstrap interval per fixture,
and per rung the geometric mean over the fixtures both rows have, with a
hierarchical-bootstrap interval and the fixture count.

## Toolchains

[`shell.nix`](shell.nix) builds every compiler from the nixpkgs revision the
root `flake.lock` pins (GCC 14.3.0, Clang 21.1.2, GMP 6.3.0, CompCert 3.16,
OCaml 5.4.0 with flambda and Zarith 1.14, Koka 3.2.2) and the CakeML v3479
bootstrap, and exports each by absolute path (`BENCH_*`). OxCaml is not in
nixpkgs: [`oxcaml.sh`](oxcaml.sh) builds the switch `ox` (5.4.0+ox, with
Zarith) from pinned revisions of the OxCaml and default opam repositories
and writes `oxcaml.json`. Lean and `ixcc` come from the root development
shell. [`toolchains.json`](toolchains.json) records these pins, beside the runner's [`../toolchains.json`](../toolchains.json).

## Running

From the repository root, on the benchmark host:

```sh
# toolchains (once)
nix-shell IxCC/benchmarks/comparisons/shell.nix --run true
nix-shell IxCC/benchmarks/comparisons/shell.nix --run 'IxCC/benchmarks/comparisons/oxcaml.sh TOOLS'
nix develop --command bash -c 'lake -d IxCC build ixcc && lake build ix'

# setup: closures, programs, correctness at test and bench size
peers() { nix develop --command nix-shell IxCC/benchmarks/comparisons/shell.nix --run "cd IxCC/benchmarks/runner && $*"; }
peers lake build bench-peers
peers ./.lake/build/bin/bench-peers freeze OUT
peers ./.lake/build/bin/bench-peers build OUT --oxcaml TOOLS [--bignat-lib FILE]
peers ./.lake/build/bin/bench-peers check OUT --bench

# the measured session, on an otherwise idle host
IxCC/benchmarks/comparisons/run.sh OUT [CPU] [BLOCKS] [ENTRY_BLOCKS]
```

`build` records every outcome in `OUT/build.json`: `built`, `declined`
(the compiler refused the program: an `ixcc` decline, or CompCert on a
C + GMP twin), `rejected` (a failed certificate check), `unsupported` (no
twin in that language) or `failed`, with the commands, compile time,
SHA-256, `.text` and file size. `check --bench` runs every program at both
sizes against the oracle (`OUT/check.json`); only programs that pass both
are measured, and a program slower than `--bench-limit` seconds (default
600) at bench size is left out as a timeout. `report` writes `report.md`,
`report.json` and `paper-table.tex` (the paper's Panel A: rung geometric
means of row / `ixcc`, K1 from the entry profile).

## Known limits

Each is a property of a peer or of a row, recorded with the results rather
than worked around:

- **CompCert** compiles C only, so `nqueens` and the K3 twins (C++) have no
  CompCert row. Struct-by-value parameters need `-fstruct-passing` (`queue`),
  an ABI option, not an optimisation. Its K5 rows call GMP, which GCC built.
- **CakeML v3479's basis has no shift or bitwise operation on `int`**, so the
  K5 twins compute Lean's `>>>`, `<<<`, `&&&`, `|||` and `^^^` with `div`,
  `mod` and powers of two. The fixtures' digests (`bitLen`, `big-mul`'s
  fold-back) then dominate `big-fib`, `factorial` and `big-mul`: about 91%,
  96% and 90% of their time in diagnostic builds (`twins/cakeml/STATUS.md`).
  `Word64` has no multiplication, so the K1 sink multiplies by 31 as
  `(s << 5) - s`. The copying collector's semispace size is
  `CML_HEAP_SIZE`; `twins/cakeml/env.json` sets 1024 MiB, which the sweep
  in `STATUS.md` found fastest, with larger heaps only for `const_fold` and
  `rbmap_checkpoint`.
- **OCaml** boxes `gcd`'s `Int64` loop in the stock compiler (its bench
  arguments exceed `max_int`), and `reverse` and `list-qsort` are
  dominated by its collector (no reuse, deep non-tail recursion). No row
  tunes a garbage collector.
- **`ixcc`'s certified row** covers what certificate replay accepts; a
  fixture outside it is a decline in `build.json`, and one too slow at bench
  size a timeout in `check.json`. The `ixcc-opt` and `ixcc-bignat` rows
  are diagnostic: certificate replay does not cover them, and the report
  labels them so.
