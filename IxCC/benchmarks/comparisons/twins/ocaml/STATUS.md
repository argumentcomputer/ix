# OCaml twins: status

These are correctness checks, not measurements. They were run on the cloud test box on
2026-11-29, against the box checkout of `jcb/ixcc-bench-peers` at `fbecd6b153`.

## Toolchains

- **Stock:** OCaml 5.4.0 with flambda, findlib 1.9.8 and Zarith 1.14, all from
  `comparisons/shell.nix` (`$BENCH_OCAMLFIND`).
- **OxCaml:** OCaml 5.4.0+ox (`oxcaml-compiler.5.4.0-ox9`, flambda2) with Zarith 1.14+ox1,
  from the opam switch that `comparisons/oxcaml.sh` builds. It runs inside the same nix-shell,
  with `OCAMLPATH`, `OCAMLFIND_DESTDIR`, `OCAMLFIND_CONF` and `CAML_LD_LIBRARY_PATH` unset,
  the switch's `bin` first on `PATH`, and `OCAMLFIND_CONF=<switch>/lib/findlib.conf`.

## Build commands

Every build uses `-O3` and no other flags. `I` is the fixture name with `-` replaced by `_`.

| Rung | Build |
| --- | --- |
| K1, as the runner builds it (cwd holds copies of the three files) | `ocamlfind ocamlopt -O3 bench_clock.c bench_entry.ml I.ml -o OUT` |
| K1, in place (from `IxCC/benchmarks/comparisons`) | `ocamlfind ocamlopt -O3 -I twins/ocaml twins/ocaml/bench_clock.c twins/ocaml/bench_entry.ml twins/F/I.ml -o OUT` |
| K2–K4 | `ocamlfind ocamlopt -O3 I.ml -o OUT` |
| K5 | `ocamlfind ocamlopt -O3 -package zarith -linkpkg I.ml -o OUT` |

Three passes ran: stock with the in-place commands, OxCaml with the runner's commands, and
stock with the runner's commands. All 81 builds compiled with no warnings, and every pass
gave the same outputs.

## How each fixture was checked

Every run was pinned to cores 56–59 at `nice 10`, under `systemd-run --user --scope` with
`MemoryMax=64G` and `MemorySwapMax=0`.

- **Test:** run at `test_args` and compared with `expected.txt` byte for byte.
- **Bench:** run at `bench_args` and compared byte for byte with the manifest's
  `bench_expected`. Wall time and peak RSS come from GNU `time -f '%e s %M KB'`, as rough
  figures.
- **K1 entry:** `./prog --entry 3 2 <bench args>`. The line must match
  `^3 RESULT \d+\.\d{3} SINK 18446744073709551615$`, and RESULT must equal `bench_expected`.
  The C driver (`runner/entry/driver.c` with `row_idiomatic.c` and the fixture's C twin,
  `clang -O2`) ran with `3 2 <bench args>`, and its SINK must equal the OCaml SINK.

## Results

"ok" means a byte-identical match. Wall time and RSS are at the bench arguments.

| Fixture | Rung | Domain | Stock test | Stock bench | Stock wall / RSS | OxCaml test | OxCaml bench | OxCaml wall / RSS | Notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| fib | K1 | int | ok | ok | 0.38 s / 3.2 MB | ok | ok | 0.38 s / 3.2 MB | entry ok, sink = C |
| sum-loop | K1 | int | ok | ok | 0.02 s / 3.2 MB | ok | ok | 0.05 s / 3.2 MB | entry ok, sink = C |
| ackermann | K1 | int | ok | ok | 0.04 s / 3.2 MB | ok | ok | 0.04 s / 3.2 MB | entry ok, sink = C |
| tak | K1 | int | ok | ok | 0.00 s / 2.7 MB | ok | ok | 0.00 s / 3.2 MB | entry ok, sink = C; `pred0` is Nat's truncating `- 1` |
| gcd | K1 | Int64 | ok | ok | 0.00 s / 2.6 MB | ok | ok | 0.00 s / 3.2 MB | entry ok, sink = C; F(91) > max_int, hence Int64 |
| collatz | K1 | int | ok | ok | 0.34 s / 3.2 MB | ok | ok | 0.27 s / 3.2 MB | entry ok, sink = C |
| prime-count | K1 | int | ok | ok | 0.47 s / 3.2 MB | ok | ok | 0.47 s / 3.2 MB | entry ok, sink = C |
| even-odd | K1 | int | ok | ok | 0.00 s / 3.2 MB | ok | ok | 0.00 s / 3.2 MB | entry ok, sink = C; the mutual tail calls are jumps, so the stack does not grow |
| sfib | K1 | int | ok | ok | 0.10 s / 3.3 MB | ok | ok | 0.05 s / 3.3 MB | entry ok, sink = C |
| nqueens | K2 | int | ok | ok | 1.04 s / 179 MB | ok | ok | 0.93 s / 157 MB | `q - diag` is not truncated; it is equivalent because queens are ≥ 1 |
| queue | K2 | int | ok | ok | 0.54 s / 216 MB | ok | ok | 0.50 s / 185 MB | |
| reverse | K2 | int | ok | ok | 28.85 s / 14 MB | ok | ok | 9.97 s / 22 MB | see "Diagnostics" |
| foldl | K2 | int | ok | ok | 2.14 s / 5.8 MB | ok | ok | 2.13 s / 5.8 MB | |
| list-qsort | K2 | int | ok | ok | 3.00 s / 1.55 GB | ok | ok | 0.49 s / 15 MB | see "Diagnostics" |
| rbmap | K3 | int | ok | ok | 0.39 s / 100 MB | ok | ok | 0.43 s / 105 MB | |
| rbmap_checkpoint | K3 | int | ok | ok | 3.95 s / 2.80 GB | ok | ok | 4.06 s / 2.81 GB | 2·10⁶ + 1 persistent versions stay live |
| const_fold | K3 | int | ok | ok | 10.55 s / 1.40 GB | ok | ok | 5.34 s / 1.35 GB | the default stack is enough; see "Diagnostics" |
| binarytrees | K3 | int (UInt32 masked) | ok | ok | 4.70 s / 217 MB | ok | ok | 3.91 s / 147 MB | single-threaded, as in the Lean variant |
| rbmap_fbip | K3 | int | ok | ok | 0.35 s / 101 MB | ok | ok | 0.38 s / 106 MB | |
| blake3 | K4 | int (UInt32 masked) | ok | ok | 0.03 s / 8.8 MB | ok | ok | 0.03 s / 16 MB | official BLAKE3 test vectors |
| array-qsort | K4 | int (UInt32 masked) | ok | ok | 0.11 s / 11 MB | ok | ok | 0.10 s / 11 MB | updates the array in place and returns only indices |
| big-fib | K5 | Zarith Z | ok | ok | 0.02 s / 8.2 MB | ok | ok | 0.02 s / 9.5 MB | |
| factorial | K5 | Zarith Z | ok | ok | 0.05 s / 9.7 MB | ok | ok | 0.05 s / 14 MB | |
| pi-digits | K5 | Zarith Z | ok | ok | 0.24 s / 7.4 MB | ok | ok | 0.24 s / 16 MB | |
| big-mul | K5 | Zarith Z | ok | ok | 0.07 s / 5.9 MB | ok | ok | 0.07 s / 8.9 MB | |
| big-div | K5 | Zarith Z | ok | ok | 0.09 s / 5.8 MB | ok | ok | 0.09 s / 8.4 MB | Z.div and Z.rem are separate calls, as in Lean |
| big-gcd | K5 | Zarith Z | ok | ok | 0.04 s / 5.4 MB | ok | ok | 0.04 s / 7.4 MB | |

No fixture failed, and no fixture needs `ulimit -s`, `OCAMLRUNPARAM` or any other runtime
variable. Accordingly, `env.json` is `{"default": {}}`.

### K1 entry lines (`--entry 3 2 <bench args>`)

RESULT and SINK are the same for stock OCaml, OxCaml and the C driver. NS_PER_OP comes from
3 timed calls, so it is a rough figure.

| Fixture | RESULT | SINK | Stock ns/op | OxCaml ns/op |
| --- | --- | --- | --- | --- |
| fib | 102334155 | 97657995787275 | 385086164.333 | 388765903.000 |
| sum-loop | 4999999950000000 | 12264981267685683072 | 26099782.667 | 51832642.333 |
| ackermann | 8189 | 7814803645 | 43310626.667 | 44107456.000 |
| tak | 9 | 8588745 | 4474544.333 | 4516333.667 |
| gcd | 1 | 954305 | 881.667 | 770.333 |
| collatz | 131434272 | 125428382940960 | 342111803.000 | 275380541.000 |
| prime-count | 148933 | 142127506565 | 469205147.000 | 470643890.333 |
| even-odd | 1 | 954305 | 43515.667 | 45384.667 |
| sfib | 258574 | 246758461070 | 100197295.333 | 77732769.333 |

### Harness behaviour

The harness also matched the C driver on these points:

- With `REPS=0 WARMUP=0` it prints `0 R 0.000 R 18446744073709551615`, which is the C
  driver's line (fib 25, gcd 1071 462).
- Bad process-mode arguments print the Lean usage line and exit 1.
- Bad `--entry` arguments exit 2.
- An argument at or above max_int (int) or 2^63 (Int64) is rejected.

## Diagnostics

These runs used no tuning and only explain the numbers above.

- **Entry-loop allocation (stock, `OCAMLRUNPARAM=v=0x400`).**
  - For sum-loop and tak, `minor_words` is the same at `REPS=0` and at `REPS=10000`
    (215 vs 219, and 246 vs 251). The timed loop allocates nothing: the Int64 sink is
    unboxed.
  - gcd allocates about 267 words per call, from the boxed Int64 arguments of the
    tail-recursive `gcd` and its boxed result. That is the cost of the Int64 domain in stock
    OCaml.
  - The OxCaml runtime prints no `v=0x400` summary, so these counts are stock only.
- **const_fold stack.** The non-tail recursions in `appendAdd` and `constFolding` run about
  2^23 frames deep at bench size.
  - Stock needs `l` between 16M and 32M words: it fails at `l=16M` and passes at `l=32M`.
  - OxCaml needs between 32M and 64M words: it fails at `l=32M` and passes at `l=64M`.
  - Both pass with the default, which is at least 64M words (OCaml 5's default is 128M
    words, 1 GiB), so no `OCAMLRUNPARAM` is needed. The headroom is about 4× on stock and
    at least 1–2× on OxCaml.
- **reverse (stock 29 s vs OxCaml 10 s).** The quadratic naive reverse allocates a fresh list
  per `append`, and OCaml has no in-place reuse (the C twin and Lean relink cells in place).
  The non-tail `rev` and `append` recursions keep about 5·10⁴ to 10⁵ frames on the stack.
  Stock made 22803 minor and 16994 major collections. A plausible cause of the stock time
  is that every minor GC scans that deep stack and promotes the list in flight; this was
  inferred, not profiled.
- **list-qsort (stock 1.55 GB vs OxCaml 15 MB).**
  - Stock allocated 750M minor words and promoted 230M of them. Each minor GC promotes the
    ~2·10⁴-element lists that `part` is building, and the major heap grew to 197M words.
  - OxCaml kept the heap at 15 MB. Its flambda2 probably unboxes `part`'s tupled
    accumulator, and its runtime paces the major GC differently; this was not profiled.
  - The twin keeps Lean's tupled `part p rst (h :: l1, l2)`, so the difference is the
    compilers' and runtimes'.

## Judgement calls (the per-fixture ones are also in the twin headers)

- **Nat subtraction.**
  - Truncation is reachable in `tak` (`x - 1` etc.) and in `const_fold` (`mkExpr`'s `v - 1`
    at v = 0). There it is a `pred0` helper, as in the C twins.
  - Everywhere else plain subtraction is provably equal to Nat's:
    - nqueens `q - diag`: queens are ≥ 1, so a negative result never matches;
    - the array-qsort indices;
    - big-fib `2b - a`;
    - the guarded pi-digits subtractions.
- **array-qsort.** Lean threads the uniquely owned array through every call and returns
  `(arr, j)` pairs. The twin mutates one `int array` in place and returns only the index, or
  unit, which is how in-place updates are written in OCaml.
- **blake3.**
  - `g` mutates the state array in place (Lean's unique `set!`).
  - `compress`, `blockWords` and `parentOutput` allocate fresh arrays, as Lean does.
  - The 16-element parent literal is `Array.append left right`.
  - `chunkLoop`'s two identical exits (fuel 0, rem ≤ 64) are one test.
- **gcd.**
  - It is a tail-recursive function rather than a while loop, to keep Lean's shape. Stock
    OCaml therefore boxes Int64 per step.
  - Int64 is used because the bench operand F(91) exceeds max_int.
- **K5.**
  - Every Lean `Nat` is `Z.t`, fuel and counters included. Shift amounts go through
    `Z.to_int`.
  - `bitLen` is ported literally (doubling plus binary search over shifts), not as
    `Z.numbits`.
  - big-div keeps Lean's separate `/` and `%`.
- **Loops.**
  - Lean `for … in [a:b]` loops over `let mut` locals are OCaml `for` loops over local refs
    (sum-loop, the collatz `entry`, primeCount, mkArray, checksum, blockWords, cvBytes and
    mkInput).
  - `isSorted`'s early `return` is a tail-recursive local loop.
- **Unreachable definitions are left out:** `Queue.isEmpty`, and `size` and `toStringAux` in
  const_fold.
- **Evaluation order.** OCaml evaluates application arguments right to left. All the code is
  pure, so results and work are the same, but, for example, `qsort` sorts the right part
  first, and the three inner `tak` calls run in reverse order.
- **binarytrees.** `2 ^ (m - d + minN)` is `1 lsl (m - d + min_n)`, computed once per row.
- **Lean `@[inline]`** on rbmap's `balance1` and `balance2` (and in blake3) is `[@inline]`.
- **K1 harness.**
  - Arguments are an `int array` (or `int64 array`) passed through `Sys.opaque_identity`
    before each call.
  - The entry is called through a closure, an indirect call, where the C driver makes a
    direct call to `row_entry`.
  - Process mode requires exactly the Lean `main`'s arity. rbmap and rbmap_fbip read only
    their first argument, as Lean's `xs.head!`.
  - Malformed numbers print the usage line, where Lean's `toNat!` would panic.
