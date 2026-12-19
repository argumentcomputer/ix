# IxCC Certified Multi-Core Benchmark Suite (`IxCC/benchmarks/mt/`)

Industry-standard 6-benchmark multithreaded peer-comparison suite evaluating IxCC's formally verified, zero-libc, seccomp-confined **`ThreadShell`** ELF64 runtime (`IxCC/Sys/Thread/*`, `IxCC/X86/Exe/ThreadShell.lean`) head-to-head against **Clang 21**, **GCC 14**, **Rust 1.98**, **OCaml 5.4**, and **Lean 4.34** across **`1, 2, 4, 8, 12, 24`** threads.

## Suite Contents
| Benchmark | Provenance | Workload | Oracle | Memory / Compute Profile |
|---|---|---|---|---|
| `mt_binarytrees` | CLBG #1 multicore | Depth `N=21` | `613766494` | Per-thread allocator & non-atomic Perceus RC scaling |
| `mt_nqueens` | OCaml 5 `sandmark` / Koka Perceus | `N=14`, 2-row prefix partitioning | `365596` | Functional RC list-building & cell-reuse scaling |
| `mt_chacha20` | RFC 8439 stream cipher | `64 MiB` (`1024 × 64 KiB` chunks) | `510336329830` | Multi-core ARX crypto throughput (GB/s) |
| `mt_blake3` | Official BLAKE3 Merkle tree | `64 MiB` (`1024 × 64 KiB` subtrees) | `2190364077097` | Multi-core Merkle tree hashing (GB/s) |
| `mt_prime_count` | CLBG / OpenMP `schedule(static, 1024)` | `N=20,000,000` trial division | `1270607` | Pure compute-bound integer division scaling |
| `mt_mandelbrot` | CLBG fixed-point Mandelbrot | `4096×4096`, Q24, 50 iters | `6666849` | Pure compute-bound ALU loop scaling |

All Lean workers share the exact `ThreadShell` ABI:
```lean
def worker (nThreads tid arg : Nat) : Nat
```
compiled once with `ixcc compile --rc on --opt --root worker -o worker.o` and wrapped via `IxCCTests/Sys/ThreadWrap.lean` into a static, zero-libc, 50-`PT_LOAD` (`1 RX + 49 RW` with 4 KiB unmapped MMU guard pages) seccomp-2 ELF64 (`8.7–33.6 KB`).

## Reproducing
```bash
./build.sh ./build /path/to/repo     # Build all 6 benchmarks across IxCC + peers
./verify.sh ./build                  # Verify 49 RW PT_LOADs, 4 KiB guard gaps, Seccomp=2, T=1..24 parity
./bench.sh ./results.tsv 3           # Run paired interleaved median-of-3 across T={1,2,4,8,12,24}
./summarize.sh ./results.tsv         # Print Markdown tables + geometric means
```

## Verified Results (`HEAD = 8e35ccde8`, AMD Ryzen 9 7900 12c/24t, median of 3, 630/630 exact parity)

### Binary & Security Properties (`ixcc-mt`)
- **Static zero-libc ELF64:** `8,679–33,607 B` (`0 PT_INTERP`, `0 PT_DYNAMIC`; vs `1.6 MB` OCaml 5, `4.46 MB` Lean 4, `4.56 MB` Rust)
- **Hardware MMU Isolation:** `50 PT_LOAD` (`1 RX + 49 RW`) with `min_guard_gap = 4096 B` between every adjacent stack/heap slice
- **Kernel Confinement:** Live `/proc/<pid>/status` verified `Seccomp: 2` (`SECCOMP_MODE_FILTER`) across active worker threads

### Head-to-Head Summary (`T=12` Physical Cores & `T=24` SMT)
| Benchmark | `ixcc-mt` 1T → 12T → 24T (ms) | 12T/24T Spd | Clang 21 (12T) | GCC 14 (12T) | Rust 1.98 (12T) | OCaml 5.4 (12T) | Lean 4 (12T) | `ixcc-mt` RSS 1T/12T |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `mt_binarytrees` (`N=21`) | **3546.7 → 597.2 → 773.2** | 5.94x / 4.59x | 1710.7 (**2.86x**) | 1692.1 (**2.83x**) | 1789.7 (**3.00x**) | 1721.0 (**2.88x**) | 617.1 (**1.03x**) | 192.0 / 815.8 MiB |
| `mt_nqueens` (`N=14`) | **3264.8 → 399.7 → 352.1** | 8.17x / 9.27x | 506.7 (**1.27x**) | 452.4 (**1.13x**) | 672.4 (**1.68x**) | 687.7 (**1.72x**) | 545.1 (**1.36x**) | **4.1 / 46.9 MiB** |
| `mt_chacha20` (`64 MiB`) | **695.6 → 97.1 → 71.4** *(0.94 GB/s)* | 7.16x / 9.74x | 27.0 (0.28x) | 28.7 (0.30x) | 28.7 (0.30x) | 81.4 (0.84x) | 118.4 (**1.22x**) | **0.4 / 2.2 MiB** |
| `mt_blake3` (`64 MiB`) | **294.4 → 41.0 → 33.6** *(2.00 GB/s)* | 7.18x / 8.77x | 19.4 (0.47x) | 18.7 (0.45x) | 17.9 (0.44x) | 50.7 (**1.24x**) | 79.5 (**1.94x**) | **0.4 / 2.2 MiB** |
| `mt_prime_count` (`20M`) | **5354.3 → 542.8 → 515.0** | 9.86x / 10.40x | 578.1 (**1.07x**) | 606.1 (**1.12x**) | 511.0 (0.94x) | 634.7 (**1.17x**) | 898.2 (**1.65x**) | **0.6 / 0.4 MiB** |
| `mt_mandelbrot` (`4096`) | **1438.3 → 145.1 → 125.2** | 9.92x / 11.49x | 67.8 (0.47x) | 79.1 (0.55x) | 67.5 (0.47x) | --- | 225.1 (**1.55x**) | **0.4 / 0.4 MiB** |

*(Ratios in parentheses are `Peer / IxCC` at 12T: `>1.00x` means certified IxCC is faster.)*

### Overall Geometric Mean (`Peer / IxCC`, `>1.00x` = IxCC faster)
| Peer Compiler | 5-Bench (T=1) | 5-Bench (T=12) | 5-Bench (T=24) | 6-Bench incl. Mandelbrot (T=1 / T=12 / T=24) |
|---|---:|---:|---:|---:|
| **OCaml 5.4** (`Domain.spawn`) | **1.11x** | **1.43x** | **1.59x** | *(5-bench; nix-gc cleaned `ocamlopt`)* |
| **Lean 4.34** (`Task.spawn`) | **1.47x** | **1.41x** | **1.39x** | **1.46x / 1.43x / 1.44x** |
| **Rust 1.98** (`std::thread::scope`) | 0.84x | 0.91x | 0.91x | 0.76x / 0.81x / 0.81x |
| **Clang 21** (`-O3 -pthread`) | 0.91x | 0.87x | 0.83x | 0.81x / 0.79x / 0.75x |
| **GCC 14** (`-O3 -pthread`) | 0.93x | 0.86x | 0.80x | 0.82x / 0.80x / 0.71x |
