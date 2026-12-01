# CakeML twins: status

These are the CakeML v3479 twins of the 27 benchmark fixtures
(`twins/<fixture>/<ident>.cml`, plus this directory's K1 prelude
`bench_entry.cml`, its FFI `bench_ffi.c`, and `env.json`). All 27 build,
print `expected.txt` at the test arguments, and print `bench_expected` at the
bench arguments. The checks ran on 2026-11-29 on the cloud box, under
`nice -n 10` on 4 shared cores (60-63) with a 64 GiB cap. The times below
are rough correctness-run times, not measurements.

## Build and run

Toolchain: `IxCC/benchmarks/comparisons/shell.nix` (`$BENCH_CAKE` is the
v3479 bootstrap `cake`; `$BENCH_CAKE_FFI` is the release `basis_ffi.c`;
`$BENCH_GCC` is GCC 14.3.0). Run from `IxCC/benchmarks/comparisons`:

```sh
# K1 (F = fixture directory, I = F with '-' -> '_')
cat twins/cakeml/bench_entry.cml twins/F/I.cml > I.full.cml
CML_HEAP_SIZE=4096 CML_STACK_SIZE=1024 $BENCH_CAKE --target=x64 --reg_alg=2 --gc=simple < I.full.cml > I.S
$BENCH_GCC -O2 -o I I.S $BENCH_CAKE_FFI twins/cakeml/bench_ffi.c -lm
./I A1 [A2 ...]                      # process profile: prints the Lean main's output
./I --entry REPS WARMUP A1 [A2 ...]  # entry profile: REPS RESULT NS_PER_OP SINK HEAP

# K2-K5: the twin alone, no bench_ffi.c
CML_HEAP_SIZE=4096 CML_STACK_SIZE=1024 $BENCH_CAKE --target=x64 --reg_alg=2 --gc=simple < twins/F/I.cml > I.S
$BENCH_GCC -O2 -o I I.S $BENCH_CAKE_FFI -lm
```

The link line is the release Makefile's (`$(CC) prog.S basis_ffi.c -lm`;
the Makefile uses `-DEVAL` only when it builds the compiler). GCC warns that
the `.S` has no `.note.GNU-stack`; the warning is harmless. Compiling one
twin takes about a second. `cake` also works with its default heap and
stack (the output is byte-identical; checked for blake3, big-mul and
rbmap_checkpoint).

Runtime: `CML_HEAP_SIZE` and `CML_STACK_SIZE` are in MiB. `basis_ffi.c`
mallocs heap + stack once at start-up and uses 1024 for each when the
variable is unset. `env.json` gives the settings for measured runs:

```json
{"default": {"CML_HEAP_SIZE": "1024", "CML_STACK_SIZE": "1024"},
 "const_fold": {"CML_HEAP_SIZE": "4096", "CML_STACK_SIZE": "2048"},
 "rbmap_checkpoint": {"CML_HEAP_SIZE": "16384", "CML_STACK_SIZE": "1024"}}
```

## Results

The minimum is the smallest power-of-two heap (with a 4096 MiB stack) and the
smallest power-of-two stack (with an 8192 MiB heap) that runs the bench
arguments. The pair was then re-run together. "At min" is that pair's run.
"At env.json" is the run with the `env.json` setting, which also repeated
the test-argument check.

| Fixture | Rung | Representation | Test | Bench | Min heap / stack (MiB) | At min: wall / RSS | At env.json: wall / RSS | Notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| fib | K1 | `int` | ok | ok | 1 / 1 | 0.74 s / 2.7 MB | 0.77 s / 2.7 MB | `--entry 3 2 40` ok |
| sum-loop | K1 | `int` | ok | ok | 1 / 1 | 0.12 s / 2.7 MB | 0.12 s / 2.7 MB | `--entry` ok; sink wraps mod 2^64 and equals driver.c's |
| ackermann | K1 | `int` | ok | ok | 1 / 1 | 0.04 s / 2.7 MB | 0.04 s / 2.7 MB | `--entry` ok |
| tak | K1 | `int`, truncating `pred` | ok | ok | 1 / 1 | <0.01 s / 2.7 MB | <0.01 s / 2.7 MB | `--entry` ok (6.8 ms/op) |
| gcd | K1 | `int` (bench operands are CakeML bignums: >= 2^61) | ok | ok | 1 / 1 | <0.01 s / 2.7 MB | <0.01 s / 2.6 MB | `--entry` ok (about 0.5-0.7 us/op) |
| collatz | K1 | `int` | ok | ok | 1 / 1 | 0.91 s / 2.7 MB | 0.91 s / 2.7 MB | `--entry` ok |
| prime-count | K1 | `int`, `bool` | ok | ok | 1 / 1 | 0.57 s / 2.7 MB | 0.57 s / 2.7 MB | `--entry` ok |
| even-odd | K1 | `int`, `bool` | ok | ok | 1 / 1 | <0.01 s / 2.6 MB | <0.01 s / 2.6 MB | `--entry` ok; sibling tail calls, constant stack |
| sfib | K1 | `int` | ok | ok | 1 / 1 | 0.35 s / 2.7 MB | 0.35 s / 2.7 MB | `--entry` ok |
| nqueens | K2 | `int list list` | ok | ok | 256 / 1 | 1.64 s / 264 MB | 1.55 s / 221 MB | |
| queue | K2 | upstream `'a q` of `int` lists | ok | ok | 256 / 1 | 0.87 s / 264 MB | 0.54 s / 869 MB | upstream definitions verbatim |
| reverse | K2 | upstream, `int list` | ok | ok | 4 / 2 | 16.5 s / 6.8 MB | 3.75 s / 1.05 GB | non-tail `append` 50000 deep |
| foldl | K2 | upstream, `int list list` (shared inner list) | ok | ok | 4 / 1 | 3.95 s / 5.7 MB | 3.23 s / 4.2 MB | |
| list-qsort | K2 | upstream, `int list` | ok | ok | 1 / 1 | 19.3 s / 3.2 MB | 1.04 s / 1.05 GB | small heap: GC-bound |
| rbmap | K3 | `tree` datatype, `int` keys | ok | ok | 256 / 1 | 1.81 s / 264 MB | 1.18 s / 1.05 GB | |
| rbmap_checkpoint | K3 | same, persistent checkpoints | ok | ok | 8192 / 1 | 2.32 s / 3.8 GB | 2.39 s / 3.8 GB | all 2*10^6 checkpoints live; override 16384 |
| const_fold | K3 | `expr` datatype, `int` | ok | ok | 1024 / 512 | 3.42 s / 1.3 GB | 2.63 s / 3.7 GB | recursion about 2^23 deep; override 4096 / 2048 |
| binarytrees | K3 | `tree` datatype; UInt32 as `int` mod 2^32 | ok | ok | 512 / 1 | 9.40 s / 526 MB | 7.59 s / 1.05 GB | |
| rbmap_fbip | K3 | `tree` and `zipper` datatypes | ok | ok | 256 / 1 | 2.31 s / 264 MB | 1.27 s / 1.05 GB | |
| blake3 | K4 | `Word8Array`; UInt32 as masked boxed `Word64` in `Array` | ok | ok | 16 / 1 | 0.63 s / 18 MB | 0.93 s / 1.05 GB | |
| array-qsort | K4 | one `int Array.array` in place; UInt32 as `int` mod 2^32 | ok | ok | 16 / 1 | 0.18 s / 9.3 MB | 0.18 s / 9.3 MB | |
| big-fib | K5 | `int`; emulated shifts | ok | ok | 8 / 1 | 80.5 s / 9.3 MB | 80.8 s / 38 MB | digest is 91% of the time (below) |
| factorial | K5 | `int`; emulated shifts | ok | ok | 8 / 1 | 178 s / 9.8 MB | 178 s / 64 MB | digest is 96% of the time (below) |
| pi-digits | K5 | `int`, `bool` | ok | ok | 1 / 1 | 1.84 s / 2.7 MB | 2.32 s / 1.05 GB | no bit operations |
| big-mul | K5 | `int`; emulated shifts, and, or, xor | ok | ok | 1 / 1 | 36.7 s / 2.7 MB | 37.0 s / 345 MB | the multiplications are 8% of the loop (below) |
| big-div | K5 | `int`; emulated shifts | ok | ok | 1 / 1 | 4.95 s / 2.7 MB | 4.96 s / 18 MB | digest 0.09 s |
| big-gcd | K5 | `int`; basis `Int.gcd`; emulated shifts | ok | ok | 1 / 1 | 12.3 s / 2.6 MB | 12.7 s / 1.05 GB | digest < 1 ms |

The K1 entry profile was also checked against the real
`runner/entry/driver.c`, compiled with C rows for the same functions:
`sum-loop` (REPS 0, 3 and 7), `gcd` (REPS 10^6 at the bench arguments, at
heap / stack 1 / 1) and `tak` (REPS 20). REPS, RESULT, SINK and HEAP were
identical, including the wrap of the sink mod 2^64. The process profile and
`--entry` exit 1 or 2 on bad arguments, as in the OCaml twins.

## Why env.json is not "a few times the largest minimum"

CakeML's `--gc=simple` collector is a copying collector, so time does not
fall steadily as the heap grows. Past about 1 GiB, most allocation-heavy
twins get slower. Before the first collection, allocation walks a fresh
semispace, and every new page faults. The program also loses cache
locality. Wall time with a 2048 MiB stack (`-` means the run fails):

| Fixture | 64 | 256 | 1024 | 4096 | 16384 |
| --- | ---: | ---: | ---: | ---: | ---: |
| reverse | 3.10 | 3.53 | 3.81 | 4.76 | 8.94 |
| list-qsort | 0.53 | 0.71 | 1.01 | 2.11 | 2.68 |
| blake3 | 0.50 | 0.68 | 0.94 | 1.45 | 1.45 |
| pi-digits | 1.91 | 2.02 | 2.29 | 2.56 | 2.59 |
| big-gcd | 12.2 | 12.3 | 12.7 | 13.7 | 13.7 |
| rbmap | - | 1.98 | 1.20 | 2.13 | 2.10 |
| rbmap_fbip | - | 2.54 | 1.29 | 2.25 | 2.65 |
| binarytrees | - | - | 7.60 | 7.97 | 11.5 |
| queue | - | 0.85 | 0.56 | 0.45 | 0.45 |
| nqueens | - | 1.64 | 1.53 | 1.53 | 1.53 |
| const_fold | - | - | 3.39 | 2.66 | 2.35 |

These were flat within 1%: array-qsort (0.18), foldl (3.23), big-div (4.96)
and big-mul (36.8).

A uniform heap of "a few times the largest minimum" (rbmap_checkpoint's
8192) would measure page faults, not code. At 16384 MiB, reverse runs 2.3
times slower than at 1024, list-qsort 2.7 times slower and blake3 1.5
times slower.
So `env.json` keeps the release's own 1024 / 1024 default, which is near the
best tested size for the rbmap family and binarytrees, and adds two
overrides:

- const_fold: its minimum is 1024 / 512 (at the limit, it runs 3.39 s), so
  it gets 4096 / 2048;
- rbmap_checkpoint: its minimum is 8192 (everything it allocates stays
  live), so it gets 16384.

The heap setting can still move a K2/K3 row by about 2 times in either
direction. Treat the CakeML rows as "CakeML at a 1 GiB heap". If the paper
wants one setting that runs every fixture, 16384 / 2048 runs all 27, at the
costs in the table above.

## Where K5 time goes (diagnostic builds, not delivered)

These builds timed the parts of `entry` with the `bench_now` clock:

| Fixture | Bignum core | Digest (`bignumDigest`) | Note |
| --- | ---: | ---: | --- |
| big-fib 5000000 | 7.3 s (`fastFib`) | 73.3 s | 91% digest |
| factorial 300000 | 7.7 s (`factorial`) | 170.4 s | 96% digest |
| big-mul 2048 300 | 36.7 s (`mulLoop`) | 0.09 s | the 300 products `a * b` alone take 3.1 s; the other 33.6 s is the emulated `&&& mask`, `>>> bits` and `^^^` |
| big-div 1024 200 | 4.86 s (`divLoop`) | 0.09 s | |
| big-gcd 512 100 | 13.6 s (`gcdLoop`) | < 1 ms | |

The basis has no shift or bitwise operation on `int`, so `v >>> k` costs a
squaring chain for 2^k plus a long division. That is about one bignum
multiplication of the operand's size, where Lean (GMP) shifts in linear
time. `bitLen` makes about 2 log2(bitLen v) such shifts on the full-size
result (about 45 for big-fib and factorial), so the digest dominates
those two rows. In big-mul, the fold-back takes two long divisions by 2^bits
and a divide-and-conquer xor per repetition, about ten times the cost of
the multiplication. The twins port the Lean program as written. Whether the
paper reports these rows as they are, with this breakdown, or changes the
fixture's digest or fold-back for every row, is a decision for the
benchmark owners. A CakeML-only change would make the twin compute
something other than the Lean program does.

## CakeML v3479 basis and language facts the twins depend on

Each was checked by compiling probes on the box. The release does not ship
the basis sources; `basis/types.txt` at the release revision `e8eca63a`
lists the signatures.

- `Int` has `+ - * div mod`, the comparisons, `~`, `compare`, `gcd`,
  `toString`, `fromString`, `fromNatString`. It has no shift, bitwise,
  `divmod` or `log2`. There is a top-level `exp : int -> int -> int`, which
  the twins do not use.
- `Word64` has `fromInt` (mod 2^64), `toInt`, `andb`, `orb`, `xorb`,
  `notb`, `+`, `-`, `<<`, `>>`, `~>>`, `ror` and the comparisons. It has no
  multiplication. Word64 values are boxed on x64 (data_to_word's `WordOp
  W64` allocates a two-word cell per result). `Word8` is the only other
  word type; there is no 32-bit word.
- Small ints are tagged for |i| < 2^61 (data_to_word `small_int`). Above
  that, `int` is a bignum.
- `Word8Array`: `array`, `sub`, `update`, `length`, `copy`, `substring`.
  `Array`: `array`, `sub`, `update`, `length`, `fromList`, `tabulate`, ...
  `Vector`: `fromList`, `sub`, ...
- `CommandLine.arguments ()` excludes the program name.
  `TextIO.print` and `TextIO.print_err` write stdout and stderr.
  `Runtime.exit : int -> unit`.
- The syntax has no `of` in datatype declarations (constructors are
  curried: `Node color tree int bool tree`). The bools are `True` and
  `False`. Hex literals work (`0x6A09E667`). A failed match raises `Bind`;
  there is no `Match` constructor.
- The FFI call is `#(name) conf bytes`, which calls C `ffiname(conf,
  conf_len, bytes, bytes_len)`.

## Judgement calls

- K1 sink: a `Word64` with `sink * 31` written as `(sink << 5) - sink`. The
  basis has no Word64 multiplication, and an `int` sink would put a bignum
  multiply and a mod in the timed loop. Cross-checked against driver.c above.
- K1 NS_PER_OP: formatted by `ffibench_per` in `bench_ffi.c` with
  driver.c's own double arithmetic and `%.3f`.
- Lean's truncating `Nat` subtraction: `pred` where it can truncate (tak's
  three decrements, const_fold's `v - 1`). Elsewhere the header gives the
  reason the difference is non-negative, and the twin uses `int`
  subtraction. nqueens' `q - diag` can be negative, but `queen <> q - diag`
  has the same value either way, because queen >= 1.
- `List.length` is a tail-recursive count, as Lean's compiled `List.length`
  (lengthTR) is (nqueens, reverse, list-qsort).
- queue: the upstream definitions are verbatim. `entry n = run_queue n handle
  Bind => 0` reproduces the Lean port's `default` at n = 0, the only input
  where upstream's partial `head` fails.
- binarytrees: Lean's UInt32 sums run on exact `int` and are reduced mod 2^32
  at each `check` call site and in the `sumT` accumulator. This is
  bit-identical, because addition commutes with the reduction. A `mod` per
  node would add a hardware division per node that Lean does not have.
  Rows are computed in Lean's order (d = 4, 6, ...).
- blake3: UInt32 is a masked `Word64`, the only word type with xor. Each
  Lean expression is masked once. CakeML boxes each Word64 result, which
  Lean's unboxed UInt32 does not need. The state is updated in place; the
  chaining values and blocks are fresh arrays, as in Lean.
- array-qsort: one mutable array. Lean threads the array through hoareLoop,
  partition and qsortAux; here they return only the index or unit. The LCG
  is `int` mod 2^32, because there is no Word64 multiply.
- K5: `shr` / `shl` use `pow2` by repeated squaring. Powers that are loop
  invariants are computed once where Lean computes the corresponding
  constant once: big-mul's 2^bits (from Lean's `mask`) and its xor power
  table, and big-div's 2^shift. big-mul's `&&& mask`, `||| topBit` and
  `||| 1` use identities that hold for the values that occur (mask =
  2^bits - 1, x < 2^bits); each identity is stated in the header. `^^^` is a
  real (divide-and-conquer) xor. mkLimb's `||| 1` on a 31-bit value is
  `Word64.orb`. `Nat.gcd` is the basis `Int.gcd` (Euclid). Lean's compiled
  Nat.gcd is GMP's.
- No in-place reuse: Lean reuses unshared cells (rbmap, rbmap_fbip, the K2
  lists); CakeML allocates fresh cells and relies on its copying GC. That is
  CakeML's execution model, not a change to the program.

## Test procedure (box, `~/runs/bench-peers/twin-tests/cakeml/`)

The procedure has four steps:

1. `twin.sh build|test|bench|entry FX [HEAP STACK]`: build exactly as above;
   compare with `expected.txt` at `test_args` and with `bench_expected` at
   `bench_args` (from the box checkout's `manifest.json`); run
   `--entry 3 2 <bench args>` for K1. Every run was under `systemd-run
   --user --scope -p MemoryMax=64G -p MemorySwapMax=0 nice -n 10 taskset
   -c 60-63`, timed with `time -f '%e s %M KB'`.
2. `minsearch.sh`: the power-of-two searches and the pair run (logs in
   `logs/min-*.log`).
3. `sweep.sh`: the heap sweep above (`logs/sweep.log`).
4. `final.sh`: a fresh build of every twin, then the test, bench and
   `--entry` checks under `env.json` (`logs/final-*.log`). These are the
   "At env.json" column.
