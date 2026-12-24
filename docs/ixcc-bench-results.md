# IxCC Benchmark Results — Release 0.5.0 (Unified Mode `0x03`)

> **How to read this document:**
> - **Revision:** Release `0.5.0` (`1f917e75` on `main`, zero compiler/kernel/runtime diff from single-SHA benchmark snapshot `c4a3bcaaef`). Unified counted-cells **Mode `0x03`** backend with built-in certified arbitrary-precision `NatLib` (`IxMP.Nat`); legacy `--rc off`, `--shape-only`, `--cert-mode`, `--machine`, `--dump-ir fir`, and `thread-exe` flags are retired (`6 / 6` negative controls exit `2`).
> - **Host & measurement discipline:** Dedicated idle AWS `r8i.16xlarge` (Intel Xeon 6975P-C, 32 physical cores / 64 threads, `495 GiB` RAM, `0 B` swap, Linux `7.0.0-1018-aws`), isolated pinned core **`CPU 2`** (`--gate 2`) for single-core suites — **`6,470 / 6,470` valid Suite 1 timed samples with `0` disturbed attempts** (`4,210` process + `2,260` K1 entry).
> - **Ratios:** Every peer speedup is **`peer time / IxCC time`** (`> 1.00×` = certified IxCC is faster; `< 1.00×` = peer is faster).
> - **Certification & hardware fidelity:**
>   - **Suite 1 (`34 / 34` built & verified, `0` failures):** **`28 / 34` full grounded Mode `0x03`** (`25` standalone `.ix.cert` `ixcc verify-exe` + `3` `.o`-harnessed `ixcc check-cert` on `const_fold`/`list-qsort`/`reverse`, including **all `6 / 6` K5 arbitrary-precision `Nat` benchmarks**) and **`6 / 34` `--replay-only` verified** (`rbmap_checkpoint`, `binarytrees`, `blake3` via `check-cert`; `boyer`, `knuth-bendix`, `aes` via `verify-exe --replay-only`). Flagless `ixcc-default` passes `8 / 34` (`base6` `7.5 MiB` closures within stock `16 MiB` `Accept.lean` budget; the remaining `26 / 34` `mul`/`div` `NatLib` closures pass with `--max-total-bytes 67108864`).
>   - **Live silicon validation:** `check-x86-hardware` **`80,408 / 80,408` PASS** on live Intel Xeon 6975P-C silicon (`2,079` expected memory faults, `502` expected `#DE`).
>   - **Trust hygiene:** `0 sorry`, `0` custom axioms, `0 unsafe`, `0 native_decide`, `0 bv_decide`, `0` native `@[extern]` across the compiler, grounding, and verifier codebase; all headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
> - **Compiler versions & fairness flags:**
>   - **IxCC (`ixcc-rc-opt`):** `ixcc compile --rc on --opt --embed-cert` (unified Mode `0x03` counted-cells, Perceus RC + FBIP reuse, `OptReplay`, pure-Lean `NatLib` = `IxMP.Nat`, zero `libc` / zero `libgmp`).
>   - **Lean 4:** `4.34.1` (`lean -c; leanc -O3 -DNDEBUG`, links `libleanrt` + `libgmp`).
>   - **CompCert:** `3.16` (`ccomp -O -fstruct-passing`, pure-C99 intrusive-RC twins on K2–K3, `-lgmp` on K5).
>   - **CakeML:** `v3479` (`--gc=simple`, pure-functional bignums on K5; timed out `>600 s` on `big-fib` and `factorial`).
>   - **OCaml / OxCaml:** `5.4.0+flambda` / `5.4.0+ox` (`ocamlopt -O3`, Zarith/`libgmp` on K5).
>   - **Koka:** `3.2.2` (`koka -O2`, Perceus RC + FBIP, 9 paired fixtures).
>   - **Rust:** `rustc 1.98.1` (`-C opt-level=3`, safe `std::rc::Rc` with `Rc::get_mut`/`Rc::make_mut` reuse on K2–K3, `Vec` on K4, `-lgmp` on K5, `std::thread::scope` on MT).
>   - **Clang / GCC:** `21.1.2` / `14.3.0` (`-O3`, intrusive-RC twins on K2–K3 via `--rc-twins`, `-lgmp` on K5, `-pthread` on MT; `sum-loop` excluded from Clang/GCC/Rust geomeans due to $O(1)$ closed-form collapse).

---

## Executive Summary — Overall Geometric Means (`peer / ixcc-rc-opt`)

| Slice | vs **CakeML** | vs **Lean 4** | vs **OCaml 5.4** | vs **OxCaml** | vs **Koka** | vs **CompCert** | vs **Rust `-O3`** | vs **Clang `-O3`** | vs **GCC `-O3`** | vs **`ixcc-rc`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **28/28 Non-GMP (K1=`entry`, K2–K4=`process`)** | **2.155×** *(28)* | **1.510×** *(28)* | **1.216×** *(28)* | **1.047×** *(28)* | 0.914× *(7)* | 0.945× *(26)* | 0.731× *(27)* | 0.657× *(27)* | 0.613× *(27)* | **1.529×** *(28)* |
| **28/28 Non-GMP (`process` only)** | **2.013×** *(28)* | **1.494×** *(28)* | **1.195×** *(28)* | **1.028×** *(28)* | **1.051×** *(9)* | 0.944× *(26)* | 0.717× *(27)* | 0.638× *(27)* | 0.594× *(27)* | **1.413×** *(28)* |
| **6/6 K5 Arbitrary-Precision `Nat` (grounded `NatLib`)** | **14.722×** *(4)* | 0.146× *(6)* | 0.134× *(6)* | 0.133× *(6)* | — | 0.112× *(6)* | 0.112× *(6)* | 0.112× *(6)* | 0.112× *(6)* | **1.746×** *(6)* |
| **34/34 All Rungs (K1=`entry`, K2–K5=`process`)** | **2.740×** *(32)* | **1.000×** *(34)* | 0.824× *(34)* | 0.727× *(34)* | 0.914× *(7)* | 0.634× *(32)* | 0.519× *(33)* | 0.476× *(33)* | 0.450× *(33)* | **1.565×** *(34)* |

### Per-Rung Geometric Means (`K1` strictly from `entry` profile)

| Rung | N | vs **Lean 4** | vs **CakeML** | vs **CompCert** | vs **OCaml 5.4** | vs **OxCaml** | vs **Koka** | vs **Rust `-O3`** | vs **Clang `-O3`** | vs **GCC `-O3`** | vs **`ixcc-rc`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **K1: Scalar & Recursion** *(entry, 20 blks)* | 9 | **3.18×** | **3.04×** | **1.57×** | **1.61×** | **1.62×** | — | 0.96× | **1.01×** | 0.86× | **2.67×** |
| **K2: Lists & Reuse** *(process, 10 blks)* | 5 | **1.66×** | **1.86×** | 0.94× | **2.82×** | **1.60×** | 0.83× *(4/5)* | 0.97× | 0.87× | 0.85× | **1.17×** |
| **K3: Trees & Rewriting** *(process, 10 blks)* | 8 | 0.84× | **1.35×** | 0.99× *(6/8)* | 0.91× | 0.79× | **1.05×** *(3/8)* | **1.19×** | 0.87× | 0.77× | **1.08×** |
| **K4: Arrays, Crypto & Verifier** *(process, 10 blks)* | 6 | **1.00×** | **2.71×** | 0.42× | 0.58× | 0.56× | — | 0.21× | 0.20× | 0.22× | **1.32×** |
| **K5: Arbitrary-Precision `Nat`** *(process, 10 blks)* | 6 | 0.15× | **14.72×** *(4/6)* | 0.11× | 0.13× | 0.13× | — | 0.11× | 0.11× | 0.11× | **1.75×** |

---

## 1. Suite 1 — Per-Fixture Results (34 / 34 RC Peer Ladder)

### 1A. K1: Scalar Recursion & Tight Loops (`entry` profile, 20 paired blocks, pinned CPU 2)

| Benchmark | **IxCC (`--rc on --opt`)** | Peak RSS | **Lean 4** | **CompCert** | **CakeML** | **OCaml 5.4** | **OxCaml** | **Rust `-O3`** | **Clang `-O3`** | **GCC `-O3`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `fib` | **244.13 ms** | 536 KiB | 573.16 ms (**2.35×**) | 557.41 ms (**2.28×**) | 740.20 ms (**3.03×**) | 408.21 ms (**1.67×**) | 388.35 ms (**1.59×**) | 270.15 ms (**1.11×**) | 215.00 ms (0.88×) | 116.85 ms (0.48×) |
| `sum-loop`\* | **26.93 ms** | 534 KiB | 151.61 ms (**5.63×**) | 25.90 ms (0.96×) | 122.14 ms (**4.54×**) | 25.96 ms (0.96×) | 51.79 ms (**1.92×**) | *(O(1) excl.)* | *(O(1) excl.)* | *(O(1) excl.)* |
| `ackermann` | **28.85 ms** | 534 KiB | 74.59 ms (**2.59×**) | 37.75 ms (**1.31×**) | 43.88 ms (**1.52×**) | 44.17 ms (**1.53×**) | 44.19 ms (**1.53×**) | 27.11 ms (0.94×) | 31.94 ms (**1.11×**) | 13.38 ms (0.46×) |
| `tak` | **3.43 ms** | 536 KiB | 5.51 ms (**1.61×**) | 5.23 ms (**1.52×**) | 6.68 ms (**1.95×**) | 4.24 ms (**1.24×**) | 4.50 ms (**1.31×**) | 3.21 ms (0.94×) | 2.76 ms (0.81×) | 1.84 ms (0.54×) |
| `gcd` | **393.8 ns** | 524 KiB | 460.2 ns (**1.17×**) | 424.9 ns (**1.08×**) | 477.2 ns (**1.21×**) | 458.7 ns (**1.17×**) | 432.3 ns (**1.10×**) | 382.0 ns (0.97×) | 384.9 ns (0.98×) | 425.5 ns (**1.08×**) |
| `collatz` | **212.53 ms** | 536 KiB | 501.68 ms (**2.36×**) | 212.63 ms (**1.00×**) | 913.06 ms (**4.30×**) | 387.39 ms (**1.82×**) | 275.00 ms (**1.29×**) | 142.59 ms (0.67×) | 132.89 ms (0.63×) | 177.70 ms (0.84×) |
| `prime-count` | **286.85 ms** | 536 KiB | 524.06 ms (**1.83×**) | 469.87 ms (**1.64×**) | 570.60 ms (**1.99×**) | 468.09 ms (**1.63×**) | 470.18 ms (**1.64×**) | 285.30 ms (0.99×) | 284.48 ms (0.99×) | 469.77 ms (**1.64×**) |
| `even-odd` | **25.92 µs** | 532 KiB | 411.85 µs (**15.89×**) | 38.88 µs (**1.50×**) | 98.54 µs (**3.80×**) | 44.78 µs (**1.73×**) | 45.12 µs (**1.74×**) | 34.80 µs (**1.34×**) | 35.24 µs (**1.36×**) | 35.90 µs (**1.39×**) |
| `sfib` | **25.91 ms** | 534 KiB | 197.33 ms (**7.62×**) | 129.91 ms (**5.01×**) | 358.40 ms (**13.83×**) | 100.63 ms (**3.88×**) | 77.69 ms (**3.00×**) | 22.18 ms (0.86×) | 43.20 ms (**1.67×**) | 31.65 ms (**1.22×**) |

### 1B. K2: Linked Lists & Perceus Reuse (`process` profile, 10 paired blocks)

| Benchmark | **IxCC (`--rc on --opt`)** | Peak RSS | **Lean 4** | **CompCert** | **CakeML** | **OCaml 5.4** | **OxCaml** | **Koka** | **Rust `-O3`** | **Clang `-O3`** | **GCC `-O3`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `nqueens` | **838.26 ms** | 92.5 MiB | 1.294 s (**1.54×**) | 873.35 ms (**1.04×**) | 1.505 s (**1.80×**) | 966.39 ms (**1.15×**) | 908.33 ms (**1.08×**) | 645.14 ms (0.77×) | 837.05 ms (**1.00×**) | 799.73 ms (0.96×) | 820.95 ms (0.98×) |
| `queue` | **127.07 ms** | 114.0 MiB | 144.86 ms (**1.15×**) | 195.46 ms (**1.54×**) | 497.96 ms (**3.88×**) | 472.57 ms (**3.70×**) | 490.51 ms (**3.89×**) | 97.86 ms (0.75×) | 308.38 ms (**2.48×**) | 167.42 ms (**1.31×**) | 160.37 ms (**1.27×**) |
| `reverse` | **2.585 s** | 3.6 MiB | 3.349 s (**1.30×**) | 2.914 s (**1.13×**) | 3.921 s (**1.52×**) | 28.883 s (**11.19×**) | 9.884 s (**3.82×**) | 1.666 s (0.64×) | 1.863 s (0.72×) | 2.605 s (**1.01×**) | 2.437 s (0.94×) |
| `foldl` **(#1 overall)** | **2.077 s** | 2.0 MiB | 8.122 s (**3.91×**) | 2.153 s (**1.04×**) | 3.226 s (**1.55×**) | 2.138 s (**1.03×**) | 2.140 s (**1.03×**) | 2.613 s (**1.26×**) | 2.312 s (**1.11×**) | 2.149 s (**1.04×**) | 2.127 s (**1.02×**) |
| `list-qsort` | **782.92 ms** | 2.5 MiB | 1.109 s (**1.42×**) | 306.48 ms (0.39×) | 1.053 s (**1.34×**) | 2.846 s (**3.64×**) | 498.45 ms (0.64×) | — | 344.93 ms (0.44×) | 298.40 ms (0.38×) | 289.92 ms (0.37×) |

### 1C. K3: Symbolic Trees & Algebraic Rewriting (`process` profile, 10 paired blocks)

| Benchmark | **IxCC (`--rc on --opt`)** | Peak RSS | **Lean 4** | **CompCert** | **CakeML** | **OCaml 5.4** | **OxCaml** | **Koka** | **Rust `-O3`** | **Clang `-O3`** | **GCC `-O3`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `deriv` **(#1 overall)** | **18.09 ms** | 12.5 MiB | 21.14 ms (**1.15×**) | 41.91 ms (**2.33×**) | 33.49 ms (**1.85×**) | 28.43 ms (**1.57×**) | 19.50 ms (**1.08×**) | 18.41 ms (**1.02×**) | 35.32 ms (**1.96×**) | 36.18 ms (**2.00×**) | 34.25 ms (**1.90×**) |
| `const_fold` | **1.428 s** | 705.6 MiB | 1.638 s (**1.15×**) | 2.588 s (**1.80×**) | 2.559 s (**1.79×**) | 8.368 s (**5.86×**) | 5.299 s (**3.71×**) | 1.288 s (0.90×) | 3.513 s (**2.46×**) | 2.267 s (**1.59×**) | 2.289 s (**1.61×**) |
| `rbmap_fbip` | **407.39 ms** | 91.5 MiB | 492.34 ms (**1.21×**) | 591.02 ms (**1.45×**) | 1.264 s (**3.11×**) | 336.26 ms (0.83×) | 369.58 ms (0.92×) | — | 785.84 ms (**1.94×**) | 471.64 ms (**1.15×**) | 438.69 ms (**1.09×**) |
| `rbmap_checkpoint` | **3.230 s** | 2.67 GiB | 1.883 s (0.58×) | — | 2.275 s (0.71×) | 3.827 s (**1.19×**) | 4.075 s (**1.26×**) | — | 3.697 s (**1.15×**) | 4.483 s (**1.39×**) | 4.669 s (**1.45×**) |
| `binarytrees` | **4.803 s** | 193.5 MiB | 5.020 s (**1.04×**) | — | 7.590 s (**1.58×**) | 4.655 s (0.97×) | 3.868 s (0.81×) | 6.013 s (**1.25×**) | 11.109 s (**2.33×**) | 2.745 s (0.57×) | 1.415 s (0.30×) |
| `rbmap` | **993.33 ms** | 91.5 MiB | 583.47 ms (0.59×) | 591.73 ms (0.59×) | 1.168 s (**1.18×**) | 374.31 ms (0.38×) | 421.15 ms (0.42×) | — | 663.63 ms (0.66×) | 468.85 ms (0.47×) | 434.25 ms (0.44×) |
| `knuth-bendix` | **745.26 ms** | 536 KiB | 785.13 ms (**1.05×**) | 521.80 ms (0.70×) | 980.00 ms (**1.32×**) | 390.26 ms (0.52×) | 379.41 ms (0.51×) | — | 497.34 ms (0.67×) | 484.40 ms (0.65×) | 414.36 ms (0.56×) |
| `boyer` | **1.649 s** | 1.0 MiB | 661.30 ms (0.40×) | 623.51 ms (0.38×) | 1.034 s (0.63×) | 451.14 ms (0.27×) | 302.84 ms (0.18×) | — | 579.89 ms (0.35×) | 589.07 ms (0.36×) | 564.12 ms (0.34×) |

### 1D. K4: Unboxed Arrays, Crypto & STARK Verifier (`process` profile, 10 paired blocks)

| Benchmark | **IxCC (`--rc on --opt`)** | Peak RSS | **Lean 4** | **CompCert** | **CakeML** | **OCaml 5.4** | **OxCaml** | **Rust `-O3`** | **Clang `-O3`** | **GCC `-O3`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `blake3` | **55.92 ms** | 13.6 MiB | 57.01 ms (**1.02×**) | 24.01 ms (0.43×) | 896.30 ms (**16.12×**) | 30.73 ms (0.55×) | 32.95 ms (0.59×) | 9.80 ms (0.18×) | 9.69 ms (0.17×) | 10.55 ms (0.19×) |
| `array-qsort` | **152.98 ms** | 7.5 MiB | 165.88 ms (**1.09×**) | 78.57 ms (0.51×) | 182.12 ms (**1.19×**) | 111.79 ms (0.73×) | 99.32 ms (0.65×) | 79.63 ms (0.52×) | 71.26 ms (0.47×) | 79.11 ms (0.52×) |
| `fannkuch` | **606.89 ms** | 532 KiB | 1.390 s (**2.29×**) | 163.18 ms (0.27×) | 544.27 ms (0.90×) | 213.39 ms (0.35×) | 207.14 ms (0.34×) | 205.08 ms (0.34×) | 170.87 ms (0.28×) | 174.18 ms (0.29×) |
| `nsieve` | **156.81 ms** | 25.5 MiB | 212.78 ms (**1.36×**) | 104.44 ms (0.67×) | 196.18 ms (**1.25×**) | 123.85 ms (0.79×) | 115.85 ms (0.74×) | 103.41 ms (0.66×) | 102.95 ms (0.66×) | 103.52 ms (0.66×) |
| `aes` | **1.503 s** | 534 KiB | 627.41 ms (0.42×) | 599.81 ms (0.40×) | 4.411 s (**2.93×**) | 1.521 s (**1.01×**) | 1.538 s (**1.02×**) | 79.79 ms (0.05×) | 79.04 ms (0.05×) | 80.95 ms (0.05×) |
| `stark-key-validate` | **566.34 ms** | 540 KiB | 396.23 ms (0.70×) | 199.95 ms (0.35×) | 3.565 s (**6.30×**) | 197.89 ms (0.35×) | 178.31 ms (0.32×) | 44.23 ms (0.08×) | 51.52 ms (0.09×) | 67.17 ms (0.12×) |

### 1E. K5: Arbitrary-Precision `Nat` (`6 / 6` Grounded Mode `0x03` Pure-Lean `NatLib`, Zero `libgmp`)

| Benchmark | **IxCC (`--rc on --opt`)** | Peak RSS | **CakeML** *(verified pure)* | **Lean 4** *(`+libgmp`)* | **OCaml 5.4** *(`+Zarith`)* | **CompCert** *(`+libgmp`)* | **Rust `-O3`** *(`+libgmp`)* | **Clang `-O3`** *(`+libgmp`)* | **GCC `-O3`** *(`+libgmp`)* |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `big-fib` | **399.81 ms** | 11.0 MiB | *>600 s timeout* | 32.58 ms (0.08×) | 26.73 ms (0.07×) | 25.24 ms (0.06×) | 25.21 ms (0.06×) | 25.18 ms (0.06×) | 25.17 ms (0.06×) |
| `factorial` | **521.24 ms** | 13.0 MiB | *>600 s timeout* | 65.49 ms (0.13×) | 56.68 ms (0.11×) | 55.33 ms (0.11×) | 54.87 ms (0.11×) | 55.06 ms (0.11×) | 55.06 ms (0.11×) |
| `pi-digits` | **1.753 s** | 1.0 MiB | 2.315 s (**1.32×**) | 304.45 ms (0.17×) | 249.16 ms (0.14×) | 110.60 ms (0.06×) | 110.54 ms (0.06×) | 110.49 ms (0.06×) | 110.42 ms (0.06×) |
| `big-mul` | **579.66 ms** | 526 KiB | 36.745 s (**63.38×**) | 81.20 ms (0.14×) | 79.03 ms (0.14×) | 75.99 ms (0.13×) | 75.67 ms (0.13×) | 76.03 ms (0.13×) | 75.87 ms (0.13×) |
| `big-div` | **559.76 ms** | 536 KiB | 4.956 s (**8.86×**) | 88.26 ms (0.16×) | 98.04 ms (0.18×) | 85.08 ms (0.15×) | 85.17 ms (0.15×) | 84.93 ms (0.15×) | 85.00 ms (0.15×) |
| `big-gcd` | **198.58 ms** | 534 KiB | 12.610 s (**63.48×**) | 49.18 ms (0.25×) | 46.55 ms (0.23×) | 46.75 ms (0.24×) | 46.85 ms (0.24×) | 46.70 ms (0.24×) | 46.70 ms (0.24×) |

### 1F. `x86_64-base` vs. `x86_64-modern` Paired A/B (`34 / 34`, CPU 2, 10 interleaved blocks)

All `34 / 34` fixtures emit distinct `.o` under `--isa modern` (lowering `NatLib` limb arithmetic to BMI2 `mulx`, ADX `adcx`/`adox`, `lzcnt`, and `popcnt`). Across all **6 / 6 K5 arbitrary-precision `Nat`** benchmarks, `--isa modern` improves runtime by **`1.0267×` geomean** (`big-mul` **`+5.4%`** `579.7 → 549.9 ms`, `big-fib` **`+4.3%`** `399.2 → 382.8 ms`, `factorial` `+2.4%`, `big-div` `+1.8%`, `pi-digits` `+1.4%`, `big-gcd` `+0.9%`), with additional gains on `rbmap` (`+6.1%`), `boyer` (`+3.9%`), `deriv` (`+2.5%`), `knuth-bendix` (`+2.1%`), and `blake3` (`+1.3%`).

---

## 2. Certified `IxMP` Limb Primitives (Mode `0x03`, `4 / 4` Standalone + `6 / 6` K5)

Under unified Mode `0x03`, `IxCC.NatEntry` is backed directly by `IxMP.Nat`, which is exercised and grounded end-to-end across all `6 / 6` K5 benchmarks above. The 4 standalone / `IxMP.Word` suites (`ixmp-add`, `ixmp-addw`, `ixmp-word`, `ixmp-mul`) compile with grounded Mode `0x03` `ixcc verify-exe` PASS and pass **`6,150 / 6,150` differential tests** (`0` mismatches):

- **`ixmp-word` 64-bit limb primitives vs. Lean 4 (`3,690 / 3,690` diff PASS):** `subBorrowLo` **`98.4×` faster** at `n=16` (`53.8 ns` vs. `5,294.0 ns`) and **`121.3×`** at `n=10,000`; `addCarryLo` **`91.6×`** at `n=16` (`50.3 ns` vs. `4,607.4 ns`) and **`112.6×`** at `n=10,000`; `mulWideLo` / `mulWideHi` **`66.0×` / `56.2×`** at `n=16` and **`87.9×` / `70.6×`** at `n=10,000`; `clz` **`11.6×`** at `n=16..1,000`.
- **`ixmp-add` / `ixmp-addw` / `ixmp-mul`:** Outrun Lean 4 at small limb counts (`n=16..32`: `ixmp-addw` `add` `1.55×`, `sub` `1.64×`; `ixmp-add` `add` `1.46×`; `ixmp-mul` `mul1` `1.35×`).

---

## 3. Multi-Core `ThreadShell` (`6 / 6` Grounded Mode `0x03`, `1 → 24` Threads)

All `6 / 6` multi-core benchmarks build at default grounded Mode `0x03` as static zero-`libc` ELFs (`163–237 KB`, `50 PT_LOAD` with `4 KiB` guard gaps, live `Seccomp: 2`) and pass **`648 / 648` exact parity** checks (multi-threaded emission remains gated off in the default CLI until machine-code thread-runtime proofs land in 1.0):

| Benchmark (`arg`) | `ixcc-mt` 1T (ms) | `ixcc-mt` 24T (ms) | 24T Scaling | RSS 1T / 12T (MiB) | vs **Clang** (24T) | vs **GCC** (24T) | vs **Rust** (24T) | vs **OCaml** (24T) | vs **Lean** (24T) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `mt_binarytrees` (`21`) | 5,102.9 | **491.3** | 10.39× | 192.0 / 816.0 | **2.88×** | **2.82×** | **3.16×** | **3.34×** | 0.71× |
| `mt_nqueens` (`14`) | 6,565.9 | **283.2** **(#1)** | 23.18× | 4.0 / 45.5 | **1.12×** | **1.13×** | **1.38×** | **1.82×** | **1.24×** |
| `mt_prime_count` (`20M`) | 7,350.5 | **308.3** | 23.84× | 0.5 / 0.5 | **1.00×** | **1.65×** | **1.00×** | **1.68×** | **1.84×** |
| `mt_chacha20` (`64 MiB`) | 1,130.2 | **49.7** *(1.35 GB/s)* | 22.73× | 0.5 / 0.5 | 0.31× | 0.33× | 0.31× | 0.77× | **1.16×** |
| `mt_blake3` (`64 MiB`) | 841.8 | **36.9** *(1.82 GB/s)* | 22.79× | 0.5 / 0.5 | 0.18× | 0.19× | 0.18× | 0.66× | **1.21×** |
| `mt_mandelbrot` (`4096`) | 2,562.8 | **109.0** | 23.51× | 0.5 / 0.5 | 0.37× | 0.37× | 0.37× | 0.66× | **1.37×** |

- **24T geomeans (`peer / ixcc-mt`):** Across all 6 benchmarks: **OCaml `1.23×`**, **Lean `1.21×`**, GCC `0.70×`, Rust `0.67×`, Clang `0.64×`. Across the 5 non-Mandelbrot benchmarks: **OCaml `1.39×`**, **Lean `1.18×`**, GCC `0.80×`, Rust `0.75×`, Clang `0.71×`.

---

## 4. Seven Peer-Coverage Fixtures (`7 / 7`, `49 / 49` Parity, CPU 2)

`3 / 7` full grounded Mode `0x03` (`msg-loop`, `unionfind`, `closure-interp`) + `4 / 7` `--replay-only` Mode `0x03` (`chacha20` with `36 pxor + 36 movdqu` SSE2 instructions, `json-utf8`, `vec-stencil`, `hash-map`):

| Fixture (`arg`) | `ixcc-rc-opt` (ms / KiB) | vs **Lean 4** | vs **OCaml** | vs **CompCert** | vs **Rust `-O3`** | vs **Clang `-O3`** | vs **GCC `-O3`** |
|---|---:|---:|---:|---:|---:|---:|---:|
| `chacha20` (`4194304`) | **65.10** / 12,288 | **1.28×** | 0.80× | 0.44× | 0.40× | 0.35× | 0.38× |
| `msg-loop` (`5000000`) | **158.29** / 532 | 0.67× | 0.39× | 0.55× | 0.72× | 0.58× | 0.59× |
| `json-utf8` (`25000`) | **48.92** / 50,688 | 0.73× | 0.40× | 0.16× | 0.13× | 0.12× | 0.12× |
| `hash-map` (`400000`) | **57.37** / 13,312 | **1.31×** | 0.85× | 0.55× | 0.50× | 0.50× | 0.51× |
| `unionfind` (`1000000`) | **87.56** / 11,776 | **1.61×** | 0.70× | 0.49× | 0.46× | 0.46× | 0.51× |
| `closure-interp` (`10000`) | **278.52** / 532 | **1.22×** | 0.53× | 0.99× | **1.09×** | 0.89× | 0.92× |
| `vec-stencil` (`1000`) | **109.20** / 1,024 | **1.07×** | 0.48× | 0.21× | 0.07× | 0.07× | 0.03× |
| **7/7 Geomean (`peer / ixcc`)** | **1.00×** | **1.080×** | 0.568× | 0.418× | 0.346× | 0.319× | 0.299× |

---

## 5. Mode `0x03` Trade-Off & Path to 1.0

Unifying onto tagged arbitrary-precision counted-cells `Nat` eliminates 64-bit `Nat` overflow unsoundness and unlocks grounded K5 arbitrary-precision arithmetic (`14.72×` faster than verified CakeML), while introducing tag/overflow checks in tight `Nat`-indexed byte/array loops (explaining the K4 and `mt_chacha20`/`mt_blake3` gap to unverified C/Rust). Closing the remaining gap to C/Rust/GMP reduces to two well-scoped compiler passes tracked in [docs/roadmap-0.5-to-1.0.md](roadmap-0.5-to-1.0.md):
1. **Range-eliminating / unboxing statically bounded `Nat` loop indices.**
2. **Certified `x86_64-modern` / `x86_64-avx512` SIMD, bounds-check hoisting, and BMI2/ADX limb-loop specialization.**
