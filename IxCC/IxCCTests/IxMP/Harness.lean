import Lean.Data.Json

/-! # The IxMP harness (`tests-ixmp`)

Invariant I5 of the IxMP plan says an operation is in IxMP only when (a) its theorem is proved and
fenced, (b) a fixture that uses it compiles on IxCC's certified route and passes `ixcc verify-exe`,
(c) a differential test against an independent oracle passes, and (d) its time is recorded against
GMP. This harness does (b), (c) and (d) for the fixtures of `IxCC/benchmarks/fixtures/ixmp-*/`; (a)
is a proof and is not checked here.

**Why (b) is never enough on its own.** The theorem behind `verify-exe`
(`IxCC.Correct.correctToday_of_verifyExeBytes`) allows a reported resource failure (`heap`, `stack`,
`natOverflow`) on every input, so an accepted executable may never print a result. The harness
therefore always runs the differential test after the build, and counts a resource stop of the
subject on any test input as a coverage failure, with the operation and the operand shape.

## A fixture

`benchmarks/fixtures/<name>/` holds three programs with one interface,
`entry op na nb shape reps` (all decimal naturals; `shape = seed * 64 + ka * 8 + kb`, since an
executable's root takes at most five parameters), printing one natural:

* the subject (`<Subject>.lean`), the limb code under test, compiled on the certified route;
* the `Nat` twin (`<Subject>Nat.lean`), the same computation over Lean's `Nat`, compiled by Lean
  as the oracle and the `lean` timing row, and by `ixcc --bignat` as the side-path baseline
  (diagnostic: that route has no source-to-object theorem);
* the GMP twin (`<subject>_gmp.c`), the same computation with GMP's `mpz` layer, plus `mpn`
  kernel codes for timing.

`reps = 0` prints a checksum of the result of one operation on operands `a` (`na` limbs, limb kind
`ka`) and `b` (`nb` limbs, kind `kb`) generated from `seed`; `reps > 0` prints an
accumulator over `reps` operations. A fixture is registered in `fixtures` below with its operations
(`OpSpec`). To add an operation: a branch in each of the three programs, and an `OpSpec`.

## Commands (run from `IxCC/`, inside `nix develop`; `time` also inside the comparisons shell)

* `build`: freeze the subject and the `Nat` twin (`ix compile`), compile the subject with
  `ixcc compile --rc on --opt --embed-cert --cert-mode 01`, run `ixcc verify-exe` on it and read
  the object's provenance note, count the dispatchers and closure cells in the subject's Fir (rule R11:
  recorded in `build.json` as `fir_closures`; a dispatcher fails the build; the Fir is kept in `subject.fir.txt`),
  build the `Nat` twin with Lean (`lean -c`, `leanc -O3`) and, with
  `--bignat-lib`, with `ixcc --rc off --bignat --opt`, and build the GMP twins and `launch.c`.
* `check`: the differential test (subject against the `Nat` twin, and the GMP twin against it).
* `time`: ns per operation by differencing `REPS = N` and `REPS = 1` runs under `launch` (one
  pinned CPU), median of `--blocks` blocks; with `--perf`, cycles and instructions per limb from
  `perf stat` (user space) the same way.
* `dump`: `--dump-ir fir --dump-ir lir --dump-ir xl` of the subject, split per function, with a
  summary of each function's hot (non-`cold`) blocks.
* `gate`: `build`, then `check` (the I5 (b) and (c) evidence); `all`: `gate`, `dump`, `time`.

Every command writes under `--out DIR`: `build.json`, `check.jsonl`, `check.md`, `time.jsonl`,
`time.md`, `dump/`. -/

set_option autoImplicit false

namespace IxCCTests.IxMP

open System Lean

/-! ## Fixtures -/

/-- One operation of a fixture. -/
structure OpSpec where
  /-- The `op` argument of the three programs. -/
  code : Nat
  name : String
  /-- The operand shape `(na, nb, kind)` timed at size `n`; per-limb figures divide by `n`. -/
  timeShape : Nat → Nat × Nat × Nat
  /-- The GMP twin's `mpn` kernel code for this operation (timing only), if any. -/
  mpn : Option Nat := none
  /-- A second GMP kernel to time against (a label and its code), e.g. GMP's own schoolbook product
  beside `mpn_mul`; rows `gmp-alt` and `bwl-alt`. -/
  alt : Option (String × Nat) := none
  /-- Alternate kernel available specifically in the GMP build tuned for this host. -/
  hostAlt : Option Nat := none

structure FixtureSpec where
  /-- The directory under `benchmarks/fixtures/`. -/
  name : String
  /-- The subject module (`<subject>.lean`); the `Nat` twin is `<subject>Nat.lean`. -/
  subject : String
  /-- The GMP twin's C file, if the fixture has one. -/
  gmpTwin : Option String
  /-- `ix compile` needs the package's modules (`--lake-dir` defaults to `IxCC/` then). -/
  importsPackage : Bool := false
  ops : List OpSpec

def FixtureSpec.natTwin (f : FixtureSpec) : String := f.subject ++ "Nat"

/-- `ixmp-add`: addition and truncating subtraction (`IxmpAdd.lean`). Timing shapes: `a + b` with
two random `n`-limb operands; `a - b` with a random `(n+1)`-limb `a` and `n`-limb `b`. -/
def ixmpAdd : FixtureSpec where
  name := "ixmp-add"
  subject := "IxmpAdd"
  gmpTwin := some "ixmp_add_gmp.c"
  ops := [
    { code := 0, name := "add", timeShape := fun n => (n, n, 0), mpn := some 100 },
    { code := 1, name := "sub", timeShape := fun n => (n + 1, n, 0), mpn := some 101 }]

/-- `ixmp-word`: lane P's word layer `IxMP.Word`, each function applied to `n` pairs of full-range
limbs (`IxmpWord.lean`, which imports `IxMP.Word`); per-limb figures are per word operation. -/
def ixmpWord : FixtureSpec where
  name := "ixmp-word"
  subject := "IxmpWord"
  gmpTwin := none
  importsPackage := true
  ops := [
    { code := 0, name := "addCarryLo", timeShape := fun n => (n, n, 0) },
    { code := 1, name := "addCarryOut", timeShape := fun n => (n, n, 0) },
    { code := 2, name := "subBorrowLo", timeShape := fun n => (n, n, 0) },
    { code := 3, name := "subBorrowOut", timeShape := fun n => (n, n, 0) },
    { code := 4, name := "mulWideLo", timeShape := fun n => (n, n, 0) },
    { code := 5, name := "mulWideHi", timeShape := fun n => (n, n, 0) },
    { code := 6, name := "divWideQ", timeShape := fun n => (n, n, 0) },
    { code := 7, name := "divWideR", timeShape := fun n => (n, n, 0) },
    { code := 8, name := "clz", timeShape := fun n => (n, n, 0) }]

/-- `ixmp-mul` (lane W): schoolbook multiplication whose high words come from `IxMP.Word.mulWideHi`,
a limb component IxCC names by statement (`IxmpMul.lean`, which imports `IxMP.Word`). Timing
shapes: `a * b` with two random `n`-limb operands (per-limb figures are per `n`, not per product);
`a * b[0]` with a random `n`-limb `a` (per-limb figures are per limb product). -/
def ixmpMul : FixtureSpec where
  name := "ixmp-mul"
  subject := "IxmpMul"
  gmpTwin := none
  importsPackage := true
  ops := [
    { code := 0, name := "mul", timeShape := fun n => (n, n, 0) },
    { code := 1, name := "mul1", timeShape := fun n => (n, 1, 0) }]

/-- `ixmp-nat` (lane M): IxMP's explicit natural `IxMP.Natural` (`IxmpNat.lean`, which imports
`IxMP.Nat`): `add`, `sub` (truncating), `cmp` of two random operands (decided at the top limb),
`cmp-full` (`a` against `a` with bit 0 flipped: a full scan), and the kernels `IxMP.Mpn.addN`,
`subN` into a fresh destination whose extra top limb takes the carry (borrow), and `beq`, `blt`, `ble`
(lane S: the result 0 or 1). -/
def ixmpNat : FixtureSpec where
  name := "ixmp-nat"
  subject := "IxmpNat"
  gmpTwin := some "ixmp_nat_gmp.c"
  importsPackage := true
  ops := [
    { code := 0, name := "add", timeShape := fun n => (n, n, 0), mpn := some 100 },
    { code := 1, name := "sub", timeShape := fun n => (n + 1, n, 0), mpn := some 101 },
    { code := 2, name := "cmp", timeShape := fun n => (n, n, 0), mpn := some 102 },
    { code := 3, name := "cmp-full", timeShape := fun n => (n, n, 0), mpn := some 103 },
    { code := 4, name := "addN", timeShape := fun n => (n, n, 0), mpn := some 100 },
    { code := 5, name := "subN", timeShape := fun n => (n, n, 0), mpn := some 101 },
    { code := 6, name := "beq", timeShape := fun n => (n, n, 0) },
    { code := 7, name := "blt", timeShape := fun n => (n, n, 0) },
    { code := 8, name := "ble", timeShape := fun n => (n, n, 0) }]

/-- `ixmp-addw` (lane W): `ixmp-add`'s addition and subtraction with each limb's sum and carry from
`IxMP.Word.addCarryLo/Out` and `subBorrowLo/Out`, limb components IxCC names by statement
(`IxmpAddW.lean`, which imports `IxMP.Word`). Timing shapes as `ixmp-add`'s. -/
def ixmpAddW : FixtureSpec where
  name := "ixmp-addw"
  subject := "IxmpAddW"
  gmpTwin := none
  importsPackage := true
  ops := [
    { code := 0, name := "add", timeShape := fun n => (n, n, 0) },
    { code := 1, name := "sub", timeShape := fun n => (n + 1, n, 0) }]

/-- `ixmp-nmul` (lane M): IxMP's multiplication (`IxmpNmul.lean`, which imports `IxMP.Nat`):
`Natural.mul` (schoolbook, rows `mulRow`/`addMulRow`), and the kernels `mul1`, `addMul1`, `subMul1` on
`a` and `b[0]`. Per-limb figures divide by `n`: for `mul` (`n × n`) divide again by `n` for a figure
per limb product. `mul` is also timed against GMP's own schoolbook product (`alt`, code 114,
`__gmpn_mul_basecase`), which separates the basecase gap from the algorithm gap. -/
def ixmpNmul : FixtureSpec where
  name := "ixmp-nmul"
  subject := "IxmpNmul"
  gmpTwin := some "ixmp_nmul_gmp.c"
  importsPackage := true
  ops := [
    { code := 0, name := "mul", timeShape := fun n => (n, n, 0), mpn := some 110,
      alt := some ("basecase", 114) },
    { code := 1, name := "mul1", timeShape := fun n => (n, 1, 0), mpn := some 111 },
    { code := 2, name := "addMul1", timeShape := fun n => (n, 1, 0), mpn := some 112 },
    { code := 3, name := "subMul1", timeShape := fun n => (n, 1, 0), mpn := some 113 }]

/-- `ixmp-ndiv` (lane M): IxMP's division by a limb (`IxMP.Mpn.divRem1N`), decimal printing
(`IxMP.Natural.toDecimalChars`, `Nat.toDigits 10`), and `Natural.add`/`addIn`/`sub`/`subIn` with
operands kept across repetitions (rule R8: the in-place forms, and since `024520ee4f` `add`/`sub`
(copy-on-share), copy one each repetition), and the borrowed forms `addLimbsPush`/`subLimbsPush`
(`add-push`, `sub-push`, lane S), which only read them. Reading and consuming operations are timed
in separate loops. -/
def ixmpNdiv : FixtureSpec where
  name := "ixmp-ndiv"
  subject := "IxmpNdiv"
  gmpTwin := some "ixmp_ndiv_gmp.c"
  importsPackage := true
  ops := [
    { code := 0, name := "divRem1", timeShape := fun n => (n, 1, 0), mpn := some 120 },
    { code := 1, name := "toDecimal", timeShape := fun n => (n, 1, 0), mpn := some 121 },
    { code := 2, name := "add", timeShape := fun n => (n, n, 0), mpn := some 122 },
    { code := 3, name := "addIn", timeShape := fun n => (n, n, 0), mpn := some 122 },
    { code := 4, name := "sub", timeShape := fun n => (n + 1, n, 0), mpn := some 123 },
    { code := 5, name := "subIn", timeShape := fun n => (n + 1, n, 0), mpn := some 123 },
    { code := 6, name := "add-push", timeShape := fun n => (n, n, 0), mpn := some 122 },
    { code := 7, name := "sub-push", timeShape := fun n => (n + 1, n, 0), mpn := some 123 }]

/-- `ixmp-nbits` (lane M, adopted by lane S): Lean's `Nat` primitives on `IxMP.Natural` beyond the
arithmetic (`IxmpNbits.lean`, which imports `IxMP.Nat`): shifts by a bit count `k = b mod 4096`
(`shiftLeft`, `shiftRight`, over `IxMP.Mpn.lshiftPush`/`rshiftPush`), `land`, `lor`, `xor`, `pred`,
`log2`, division by the limb `b mod 2^64` (`divLimb`, `modLimb`), and `ofNat` of `(a mod 2^64) / 2`
(lane S; timed at one limb). GMP rows: the `mpz` layer only. -/
def ixmpNbits : FixtureSpec where
  name := "ixmp-nbits"
  subject := "IxmpNbits"
  gmpTwin := some "ixmp_nbits_gmp.c"
  importsPackage := true
  ops := [
    { code := 0, name := "shiftLeft", timeShape := fun n => (n, 1, 0) },
    { code := 1, name := "shiftRight", timeShape := fun n => (n, 1, 0) },
    { code := 2, name := "land", timeShape := fun n => (n, n, 0) },
    { code := 3, name := "lor", timeShape := fun n => (n, n, 0) },
    { code := 4, name := "xor", timeShape := fun n => (n, n, 0) },
    { code := 5, name := "pred", timeShape := fun n => (n, 1, 0) },
    { code := 6, name := "log2", timeShape := fun n => (n, 1, 0) },
    { code := 7, name := "divLimb", timeShape := fun n => (n, 1, 0) },
    { code := 8, name := "modLimb", timeShape := fun n => (n, 1, 0) },
    { code := 9, name := "ofNat", timeShape := fun _ => (1, 0, 0) }]

/-- The recursion thresholds `ixmp-algs` registers for its scans (`kT`, `sT`). -/
def algsThresholds : List Nat := [2, 3, 5, 8, 12, 16, 20, 24, 28, 32, 40, 48, 56, 64, 80, 96, 128]

/-- The scan operation `base + t` of `ixmp-algs`, named `pre` followed by `t`. -/
def algsScanOp (base : Nat) (pre : String) (mpn t : Nat) : OpSpec :=
  { code := base + t, name := s!"{pre}{t}", timeShape := fun n => (n, n, 0), mpn := some mpn }

/-- `ixmp-algs` (lane A, adopted by lane S): IxMP's subquadratic multiplication (`IxmpAlgs.lean`,
which imports `IxMP.Nat.MulFast`): `Natural.mulFast` (Toom-3 from `toom3Threshold` and Karatsuba in
one work buffer) at the balanced shape and three unbalanced ones (`mul-2to1`, `mul-4to1`, `mul-3to2`
differ from `mul` only in their timing shapes), lane M's schoolbook `Natural.mul` beside it
(`mul-school`), `mulFastWith 0 T` (`kT`: the work buffer from two limbs, Karatsuba down to `T` limbs;
`k2`, `k3`, `k5` reach every node shape in the differential test), `mulFastWith3 0 T T` (`ttT`: Toom-3
and Karatsuba down to `T` limbs, every Toom node shape) and `mulFastWith3 0 K T` (`tT`: the Toom-3
threshold scan), the squarings `sqrFast` (`sqr`), `sqrFastWith 0 T` (`sT`) beside `Natural.mul a a`
(`sqr-school`), the work buffer's schoolbook product `IxMP.Mpn.mulBaseW` (`mul-basebuf`) and its
setup alone (`setup`, computing `a + B^na b`). Ops `sqr`, `sqr-school`, `sT` compute `a * a`. GMP
rows: `mpn_mul` (`mpn_sqr` for the squarings) and, as `alt`, GMP's own basecase
`__gmpn_mul_basecase`. For squares both GMP builds use `mpn_sqr`. Only the host-tuned build
also times its internal `__gmpn_sqr_basecase`. -/
def ixmpAlgs : FixtureSpec where
  name := "ixmp-algs"
  subject := "IxmpAlgs"
  gmpTwin := some "ixmp_algs_gmp.c"
  importsPackage := true
  ops := [
    { code := 0, name := "mul", timeShape := fun n => (n, n, 0), mpn := some 110,
      alt := some ("basecase", 114) },
    { code := 1, name := "mul-school", timeShape := fun n => (n, n, 0), mpn := some 110,
      alt := some ("basecase", 114) },
    { code := 2, name := "mul-2to1", timeShape := fun n => (2 * n, n, 0), mpn := some 110,
      alt := some ("basecase", 114) },
    { code := 3, name := "mul-4to1", timeShape := fun n => (4 * n, n, 0), mpn := some 110,
      alt := some ("basecase", 114) },
    { code := 4, name := "mul-3to2", timeShape := fun n => (n + n / 2, n, 0), mpn := some 110,
      alt := some ("basecase", 114) },
    { code := 5, name := "sqr", timeShape := fun n => (n, n, 0), mpn := some 115,
      hostAlt := some 116 },
    { code := 6, name := "sqr-school", timeShape := fun n => (n, n, 0), mpn := some 115,
      hostAlt := some 116 },
    { code := 7, name := "mul-basebuf", timeShape := fun n => (n, n, 0), mpn := some 110,
      alt := some ("basecase", 114) },
    { code := 8, name := "setup", timeShape := fun n => (n, n, 0) }] ++
  algsThresholds.map (algsScanOp 1000 "k" 110) ++ algsThresholds.map (algsScanOp 2000 "s" 115) ++
  [3, 5, 9].map (algsScanOp 5000 "tt" 110) ++
  [48, 96, 128, 192, 256, 384, 512].map (algsScanOp 7000 "t" 110)


/-- `ixmp-ndivmod` (lane M): IxMP's division with remainder by a natural of any size
(`IxMP.Natural.div`, `mod`: schoolbook long division, `IxMP.Mpn.divLoop`), `gcd` (Euclid on `mod`) and
`pow` (binary powering on `mul`, exponent `b mod 8`). Timing shapes: `div` and `mod` are 2n by n limbs
(about n² limb products: divide the per-limb figures by n again for a figure per limb product), with
`mpn_tdiv_qr` as the `mpn` row; `gcd` of two n-limb operands; `pow` an n-limb base to the power 7
(kind 2: `b` all ones). -/
def ixmpNdivmod : FixtureSpec where
  name := "ixmp-ndivmod"
  subject := "IxmpNdivmod"
  gmpTwin := some "ixmp_ndivmod_gmp.c"
  importsPackage := true
  ops := [
    { code := 0, name := "div", timeShape := fun n => (2 * n, n, 0), mpn := some 130 },
    { code := 1, name := "mod", timeShape := fun n => (2 * n, n, 0), mpn := some 131 },
    { code := 2, name := "gcd", timeShape := fun n => (n, n, 0) },
    { code := 3, name := "pow", timeShape := fun n => (n, 1, 2) }]


/-- `ixmp-nsmall` (lane M): the live `Natural.add`, `sub`, `mul` (straight-line paths for results of
one or two limbs: `add11`, `sub11`, `sub2x`, `mul11`) against their general paths, each operation in
its own timing loop; ops 6 and 7 are the borrowed push forms of `add` and `sub` (`addLimbsPush`,
`subLimbsPush`), for the choice of the live general form; ops 8 to 15 the small divisions (live `div`,
`mod` against their general paths: one-limb divisor; `div`, `mod` n by n, `div22`/`mod22` at 2); ops 16, 17
`x / y + x % y` from one long division (`divMod`, a pair of naturals) and from `div` then `mod` (timed 2n by
n); ops 18 to 21 `log2` and `ofNat` against lane M's first forms. Timing shapes: `add`, `mul` two random
n-limb operands; `sub` an all-ones n-limb `a` (so `a ≥ b`) minus a random n-limb `b` (kind 16). -/
def ixmpNsmall : FixtureSpec where
  name := "ixmp-nsmall"
  subject := "IxmpNsmall"
  gmpTwin := some "ixmp_nsmall_gmp.c"
  importsPackage := true
  ops := [
    { code := 0, name := "add", timeShape := fun n => (n, n, 0), mpn := some 140 },
    { code := 1, name := "addGen", timeShape := fun n => (n, n, 0), mpn := some 140 },
    { code := 2, name := "sub", timeShape := fun n => (n, n, 16), mpn := some 141 },
    { code := 3, name := "subGen", timeShape := fun n => (n, n, 16), mpn := some 141 },
    { code := 4, name := "mul", timeShape := fun n => (n, n, 0), mpn := some 142 },
    { code := 5, name := "mulGen", timeShape := fun n => (n, n, 0), mpn := some 142 },
    { code := 6, name := "addPush", timeShape := fun n => (n, n, 0), mpn := some 140 },
    { code := 7, name := "subPush", timeShape := fun n => (n, n, 16), mpn := some 141 },
    { code := 8, name := "div1", timeShape := fun n => (n, 1, 0), mpn := none },
    { code := 9, name := "div1Gen", timeShape := fun n => (n, 1, 0), mpn := none },
    { code := 10, name := "mod1", timeShape := fun n => (n, 1, 0), mpn := none },
    { code := 11, name := "mod1Gen", timeShape := fun n => (n, 1, 0), mpn := none },
    { code := 12, name := "divNN", timeShape := fun n => (n, n, 0), mpn := none },
    { code := 13, name := "divNNGen", timeShape := fun n => (n, n, 0), mpn := none },
    { code := 14, name := "modNN", timeShape := fun n => (n, n, 0), mpn := none },
    { code := 15, name := "modNNGen", timeShape := fun n => (n, n, 0), mpn := none },
    { code := 16, name := "divModSum", timeShape := fun n => (2 * n, n, 0), mpn := none },
    { code := 17, name := "divModSumSep", timeShape := fun n => (2 * n, n, 0), mpn := none },
    { code := 18, name := "log2", timeShape := fun n => (n, 1, 0), mpn := none },
    { code := 19, name := "log2Old", timeShape := fun n => (n, 1, 0), mpn := none },
    { code := 20, name := "ofNat", timeShape := fun _ => (1, 1, 0), mpn := none },
    { code := 21, name := "ofNatOld", timeShape := fun _ => (1, 1, 0), mpn := none }]

/-- `ixmp-int` (lane A): IxMP's integers `IxMP.Integer` (`IxmpInt.lean`, which imports `IxMP.Int.Pow`)
against Lean's own `Int` (the twin) and GMP's `mpz`. `op = 16 * s + base`: `s = 0` takes the operand
signs from the shape (every sign pair over the matrix), `s = 1 … 4` fixes them (`++`, `+-`, `-+`, `--`).
Timing ops name their signs (`add-pp`: two non-negative operands); `nat-add`, `nat-mul` time the
magnitudes' `Natural.add`, `Natural.mulFast` alone, so the integer layer's own cost is the
difference. -/
def ixmpInt : FixtureSpec where
  name := "ixmp-int"
  subject := "IxmpInt"
  gmpTwin := some "ixmp_int_gmp.c"
  importsPackage := true
  ops := [
    { code := 0, name := "add", timeShape := fun n => (n, n, 0) },
    { code := 1, name := "sub", timeShape := fun n => (n, n, 0) },
    { code := 2, name := "mul", timeShape := fun n => (n, n, 0) },
    { code := 3, name := "neg", timeShape := fun n => (n, n, 0) },
    { code := 4, name := "natAbs", timeShape := fun n => (n, n, 0) },
    { code := 5, name := "cmp", timeShape := fun n => (n, n, 0) },
    { code := 6, name := "beq", timeShape := fun n => (n, n, 0) },
    { code := 7, name := "blt", timeShape := fun n => (n, n, 0) },
    { code := 8, name := "ble", timeShape := fun n => (n, n, 0) },
    { code := 9, name := "ofNat", timeShape := fun n => (n, n, 0) },
    { code := 10, name := "negSucc", timeShape := fun n => (n, n, 0) },
    { code := 11, name := "toNat", timeShape := fun n => (n, n, 0) },
    { code := 12, name := "nonneg", timeShape := fun n => (n, n, 0) },
    { code := 64, name := "add-pp", timeShape := fun n => (n, n, 0) },
    { code := 128, name := "add-pn", timeShape := fun n => (n, n, 0) },
    { code := 65, name := "sub-pp", timeShape := fun n => (n, n, 0) },
    { code := 130, name := "mul-pn", timeShape := fun n => (n, n, 0) },
    { code := 69, name := "cmp-pp", timeShape := fun n => (n, n, 0) },
    { code := 13, name := "nat-add", timeShape := fun n => (n, n, 0) },
    { code := 14, name := "nat-mul", timeShape := fun n => (n, n, 0) },
    { code := 15, name := "add-gen", timeShape := fun n => (n, n, 0) },
    { code := 16, name := "sub-gen", timeShape := fun n => (n, n, 0) },
    { code := 17, name := "mul-gen", timeShape := fun n => (n, n, 0) },
    { code := 79, name := "add-gen-pp", timeShape := fun n => (n, n, 0) },
    { code := 143, name := "add-gen-pn", timeShape := fun n => (n, n, 0) },
    { code := 145, name := "mul-gen-pn", timeShape := fun n => (n, n, 0) },
    { code := 18, name := "pow", timeShape := fun n => (n, 1, 0) },
    { code := 19, name := "ediv", timeShape := fun n => (2 * n, n, 0) },
    { code := 20, name := "emod", timeShape := fun n => (2 * n, n, 0) },
    { code := 21, name := "tdiv", timeShape := fun n => (2 * n, n, 0) },
    { code := 22, name := "tmod", timeShape := fun n => (2 * n, n, 0) },
    { code := 23, name := "fdiv", timeShape := fun n => (2 * n, n, 0) },
    { code := 24, name := "fmod", timeShape := fun n => (2 * n, n, 0) },
    { code := 25, name := "bdiv", timeShape := fun n => (2 * n, n, 0) },
    { code := 26, name := "bmod", timeShape := fun n => (2 * n, n, 0) },
    { code := 36, name := "tdiv-tmod", timeShape := fun n => (2 * n, n, 0) },
    { code := 37, name := "ediv-emod", timeShape := fun n => (2 * n, n, 0) },
    { code := 38, name := "fdiv-fmod", timeShape := fun n => (2 * n, n, 0) },
    { code := 39, name := "bdiv-bmod", timeShape := fun n => (2 * n, n, 0) }]

/-- `ixmp-intx` (lane A): the rest of the `Int` table on `IxMP.Integer` (`IxmpIntX.lean`, which imports
`IxMP.Int.More`), in a program of its own (all of `ixmp-int` in one program exceeds `ixcc`'s 16 MiB ingress
budget). Ops as `ixmp-int`'s: 0 `add`, 27 `sign`, 28 `not`, 29, 30 `shiftRight`, `shiftLeft`, 31 `gcd`, 32 `lcm`,
33 `Int.toNat?` (through `nonneg` and `toNatural`), 34 the decimal characters, 35 `divExact (a * b) b`. -/
def ixmpIntX : FixtureSpec where
  name := "ixmp-intx"
  subject := "IxmpIntX"
  gmpTwin := some "ixmp_int_gmp.c"
  importsPackage := true
  ops := [
    { code := 0, name := "add", timeShape := fun n => (n, n, 0) },
    { code := 27, name := "sign", timeShape := fun n => (n, n, 0) },
    { code := 28, name := "not", timeShape := fun n => (n, n, 0) },
    { code := 29, name := "shiftRight", timeShape := fun n => (n, n, 0) },
    { code := 30, name := "shiftLeft", timeShape := fun n => (n, n, 0) },
    { code := 33, name := "toNat-opt", timeShape := fun n => (n, n, 0) },
    { code := 34, name := "toDecimal", timeShape := fun n => (n, n, 0) },
    { code := 35, name := "divExact", timeShape := fun n => (n, n, 0) }]

/-- `ixmp-intg` (lane A): `gcd` and `lcm` of `IxMP.Integer` (`IxmpIntG.lean`), apart from `ixmp-intx`, which with them
exceeded `ixcc`'s 16 MiB ingress budget at `4c037c245d`. Ops as `ixmp-int`'s: 0 `add`, 31 `gcd`, 32 `lcm`. -/
def ixmpIntG : FixtureSpec where
  name := "ixmp-intg"
  subject := "IxmpIntG"
  gmpTwin := some "ixmp_int_gmp.c"
  importsPackage := true
  ops := [
    { code := 0, name := "add", timeShape := fun n => (n, n, 0) },
    { code := 31, name := "gcd", timeShape := fun n => (n, n, 0) },
    { code := 32, name := "lcm", timeShape := fun n => (n, n, 0) }]

/-- A rule probe (lane S's code-shape rules, kept as tests by lane W): `ixmp-add`'s interface and
operations, or `ixmp-mul`'s, with one shape that broke a rule before lane W's fixes. -/
def ruleProbe (name subject : String) (mul : Bool := false) : FixtureSpec where
  name := name
  subject := subject
  gmpTwin := none
  importsPackage := mul
  ops := if mul then ixmpMul.ops else [
    { code := 0, name := "add", timeShape := fun n => (n, n, 0) },
    { code := 1, name := "sub", timeShape := fun n => (n + 1, n, 0) }]

/-- A rule probe on `ixmp-nat`'s interface and operations (`IxMP.Natural`). -/
def ruleProbeNat (name subject : String) (extra : List OpSpec := []) : FixtureSpec :=
  { ixmpNat with name, subject, gmpTwin := none, ops := ixmpNat.ops ++ extra }

/-- Lane M's first `log2` and `ofNat` alone (`RuleLog2.lean`, as its probe `BitsO`). -/
def ruleProbeLog2 : FixtureSpec where
  name := "ixmp-rule-log2"
  subject := "RuleLog2"
  gmpTwin := none
  importsPackage := true
  ops := [{ code := 0, name := "log2Old", timeShape := fun n => (n, n, 0) }]

/-- R1 (b), a load through a join point (`getLimb`); R6 and R1 (a), a pure binding between a load
and its use (the carry helper as a tail-call argument), and R1 (a) before a comparison; R2, an
`Array UInt64 × Bool` pair elsewhere in the program; R5, an array filled with literal limbs
elsewhere in the program, and the multiply's destination allocated as literal zeros (pushed, or
`Array.replicate`), then written with `set`; lane M's finding 10, an empty subtrahend (`#[]`)
passed to a kernel elsewhere in the program (`natpred`), its first `ofNat` and `log2` run in
`ixmp-nat`'s program (`natofnat`) and alone, as in its probe `BitsO` (`log2`). -/
def ruleProbes : List FixtureSpec := [
  ruleProbe "ixmp-rule-getlimb" "RuleGetLimb",
  ruleProbe "ixmp-rule-helper" "RuleHelper",
  ruleProbe "ixmp-rule-cmp" "RuleCmp",
  ruleProbe "ixmp-rule-pairbool" "RulePairBool",
  ruleProbe "ixmp-rule-literal" "RuleLiteral",
  ruleProbeNat "ixmp-rule-natpred" "RuleNatPred",
  ruleProbeNat "ixmp-rule-natofnat" "RuleNatOfNat"
    [{ code := 9, name := "ofNatOld", timeShape := fun n => (n, n, 0) },
     { code := 10, name := "log2Old", timeShape := fun n => (n, n, 0) }],
  ruleProbeLog2,
  ruleProbe "ixmp-rule-zeros" "RuleZeros" (mul := true),
  ruleProbe "ixmp-rule-replicate" "RuleReplicate" (mul := true)]

/-- The fixtures of the gate (IxMP operations); `ruleProbes`, the rule-probe group, follow. -/
def ixmpFixtures : List FixtureSpec :=
  [ixmpAdd, ixmpAddW, ixmpWord, ixmpMul, ixmpNat, ixmpNmul, ixmpNdiv, ixmpNbits, ixmpAlgs, ixmpNdivmod,
    ixmpNsmall, ixmpInt, ixmpIntX, ixmpIntG]

/-- The R11 probe that stops (lane S, 2026-12-05): `ixmp-int`'s program and operations with one definition,
`bdiv`, in lane A's generic form `bdivWith Natural.div Natural.mod` (not inlined, so its function values become
closures and a dispatcher), against `ixmp-int`'s twin (copied). It keeps its own program and the op list
`ixmp-int` had at `149cdcc614` (`op = 32 * s + base`), independent of the current `ixmp-int` (lane A's, `op = 64 * s
+ base`). -/
def ruleProbeClosureInt : FixtureSpec where
  name := "ixmp-rule-closure-int"
  subject := "RuleClosureInt"
  gmpTwin := none
  importsPackage := true
  ops := [
    { code := 0, name := "add", timeShape := fun n => (n, n, 0) },
    { code := 1, name := "sub", timeShape := fun n => (n, n, 0) },
    { code := 2, name := "mul", timeShape := fun n => (n, n, 0) },
    { code := 3, name := "neg", timeShape := fun n => (n, n, 0) },
    { code := 4, name := "natAbs", timeShape := fun n => (n, n, 0) },
    { code := 5, name := "cmp", timeShape := fun n => (n, n, 0) },
    { code := 6, name := "beq", timeShape := fun n => (n, n, 0) },
    { code := 7, name := "blt", timeShape := fun n => (n, n, 0) },
    { code := 8, name := "ble", timeShape := fun n => (n, n, 0) },
    { code := 9, name := "ofNat", timeShape := fun n => (n, n, 0) },
    { code := 10, name := "negSucc", timeShape := fun n => (n, n, 0) },
    { code := 11, name := "toNat", timeShape := fun n => (n, n, 0) },
    { code := 12, name := "nonneg", timeShape := fun n => (n, n, 0) },
    { code := 32, name := "add-pp", timeShape := fun n => (n, n, 0) },
    { code := 64, name := "add-pn", timeShape := fun n => (n, n, 0) },
    { code := 33, name := "sub-pp", timeShape := fun n => (n, n, 0) },
    { code := 66, name := "mul-pn", timeShape := fun n => (n, n, 0) },
    { code := 37, name := "cmp-pp", timeShape := fun n => (n, n, 0) },
    { code := 13, name := "nat-add", timeShape := fun n => (n, n, 0) },
    { code := 14, name := "nat-mul", timeShape := fun n => (n, n, 0) },
    { code := 15, name := "add-gen", timeShape := fun n => (n, n, 0) },
    { code := 16, name := "sub-gen", timeShape := fun n => (n, n, 0) },
    { code := 17, name := "mul-gen", timeShape := fun n => (n, n, 0) },
    { code := 47, name := "add-gen-pp", timeShape := fun n => (n, n, 0) },
    { code := 79, name := "add-gen-pn", timeShape := fun n => (n, n, 0) },
    { code := 81, name := "mul-gen-pn", timeShape := fun n => (n, n, 0) },
    { code := 18, name := "pow", timeShape := fun n => (n, 1, 0) },
    { code := 19, name := "ediv", timeShape := fun n => (2 * n, n, 0) },
    { code := 20, name := "emod", timeShape := fun n => (2 * n, n, 0) },
    { code := 21, name := "tdiv", timeShape := fun n => (2 * n, n, 0) },
    { code := 22, name := "tmod", timeShape := fun n => (2 * n, n, 0) },
    { code := 23, name := "fdiv", timeShape := fun n => (2 * n, n, 0) },
    { code := 24, name := "fmod", timeShape := fun n => (2 * n, n, 0) },
    { code := 25, name := "bdiv", timeShape := fun n => (2 * n, n, 0) },
    { code := 26, name := "bmod", timeShape := fun n => (2 * n, n, 0) }]

/-- Probes for rule R11 (lane S; lane A's finding: a function value that takes or returns a limb array):
`ixmp-rule-closure-arr`, `ixmp-add`'s program plus a function value over limb arrays on an array that never
meets `add`'s and `sub`'s; `ixmp-rule-closure-nat`, `ixmp-nat`'s program plus function values over `Nat`,
`Bool` and `UInt64` only; `ixmp-rule-closure-int` (above). For rule R14 (lane A's finding: a limb array inside a
sum type): `ixmp-rule-option`, `ixmp-add`'s program plus an array of its own through an `Option`. Their expected
results (rules still in force) are recorded in `notes/slice.md`, R11 and R14;
they are run apart from `ruleProbes`, whose every probe must pass. -/
def ruleProbesOpen : List FixtureSpec := [
  ruleProbe "ixmp-rule-closure-arr" "RuleClosureArr",
  ruleProbeNat "ixmp-rule-closure-nat" "RuleClosureNat",
  ruleProbeClosureInt,
  ruleProbe "ixmp-rule-option" "RuleOption",
  ruleProbeNat "ixmp-rule-option-nat" "RuleOptionNat"]

/-- `ixmp-entry` (lane U): the library unit's entries `IxMP.Entry.add` and `IxMP.Entry.beq` called
explicitly on naturals made from limb 0 (`IxmpEntry.lean`). Ops 0 to 2 are the fast paths; op 3 is the
slow path, which stops with `natOverflow` until the natural cells land. Timing shapes one limb. -/
def ixmpEntry : FixtureSpec where
  name := "ixmp-entry"
  subject := "IxmpEntry"
  gmpTwin := none
  importsPackage := true
  ops := [
    { code := 0, name := "add", timeShape := fun _ => (1, 1, 0) },
    { code := 1, name := "beq", timeShape := fun _ => (1, 1, 0) },
    { code := 2, name := "beq-eq", timeShape := fun _ => (1, 1, 0) },
    { code := 3, name := "add-slow", timeShape := fun _ => (1, 1, 0) }]

/-- `ixmp-routed` (lane U, probe, box only): `ixmp-nat` plus op 9, `IxMP.Natural.add`'s live form with
its index `+` routed through `IxMP.Entry.add` (`IxmpRouted.lean`). -/
def ixmpRouted : FixtureSpec where
  name := "ixmp-routed"
  subject := "IxmpRouted"
  gmpTwin := none
  importsPackage := true
  ops := [
    { code := 0, name := "add", timeShape := fun n => (n, n, 0) },
    { code := 9, name := "add-routed", timeShape := fun n => (n, n, 0) }]

/-- The library unit's fixtures, run apart from the gate: lane U's `ixmp-entry` (its slow path stops with
`natOverflow` until lane N's cells land, so it is an open probe, not a gate fixture) and `ixmp-routed` (the
cost of the big-`Nat` mode's routing). Their files (`IxMP.Entry`, `benchmarks/fixtures/ixmp-entry/`,
`ixmp-routed/`) are lane U's commits `1dfb59c90d`, `d556257d9f`, `015daec57b`, not yet on `jcb/ixmp`. -/
def unitProbesOpen : List FixtureSpec := [ixmpEntry, ixmpRouted]

def fixtures : List FixtureSpec := ixmpFixtures ++ ruleProbes ++ ruleProbesOpen ++ unitProbesOpen

/-! ## Options -/

structure Opts where
  command : String := "help"
  fixture : String := "ixmp-add"
  out : String := "plans/ixmp-harness"
  ix : String := "ix"
  ixcc : String := ".lake/build/bin/ixcc"
  /-- Run `ix compile` under `lake -d DIR env` (a subject that imports a package's modules). -/
  lakeDir : Option String := none
  bignatLib : Option String := none
  cc : Option String := none
  gmpInclude : Option String := none
  gmpLib : Option String := none
  /-- A GMP install prefix built for the host (`include/gmp.h`, `lib/libgmp.a`). -/
  gmpBwl : Option String := none
  cpu : Nat := 30
  jobs : Nat := 12
  blocks : Nat := 5
  targetMs : Nat := 200
  timeoutS : Nat := 300
  perf : Bool := false
  quick : Bool := false
  sizes : List Nat := [1, 2, 4, 8, 16, 32, 64, 128, 256, 1000, 10000, 100000]
  ops : Option (List String) := none
  /-- `time` only: the rows to time (default: every row whose executable was built). -/
  rows : Option (List String) := none
  stack : Nat := 4294967296
  region : Nat := 68719476736

def usage : String := "\n".intercalate [
  "usage: tests-ixmp (build|check|time|dump|gate|all) [--fixture NAME] [--out DIR] [--ix PATH]",
  "  [--ixcc PATH] [--lake-dir DIR] [--bignat-lib FILE] [--cc PATH] [--gmp-include DIR]",
  "  [--gmp-lib DIR] [--gmp-bwl PREFIX] [--cpu N] [--jobs N] [--blocks N] [--target-ms N]",
  "  [--timeout S] [--sizes N,N,...] [--ops NAME,...] [--rows NAME,...] [--perf] [--quick]",
  "Run from IxCC/ inside `nix develop`; `time` and the GMP twins need the comparisons shell",
  "(BENCH_GCC, BENCH_GMP_INCLUDE, BENCH_GMP_LIB are the defaults of --cc, --gmp-include, --gmp-lib)."]

def natList (s : String) : Except String (List Nat) :=
  (s.splitOn ",").mapM fun t => match t.toNat? with
    | some n => .ok n
    | none => .error s!"not a natural: {t}"

def natArg (k v : String) : Except String Nat :=
  match v.toNat? with
  | some n => .ok n
  | none => .error s!"{k}: not a natural: {v}"

def parseArgs : Opts → List String → Except String Opts
  | o, [] => .ok o
  | o, "--fixture" :: v :: rest => parseArgs { o with fixture := v } rest
  | o, "--out" :: v :: rest => parseArgs { o with out := v } rest
  | o, "--ix" :: v :: rest => parseArgs { o with ix := v } rest
  | o, "--ixcc" :: v :: rest => parseArgs { o with ixcc := v } rest
  | o, "--lake-dir" :: v :: rest => parseArgs { o with lakeDir := some v } rest
  | o, "--bignat-lib" :: v :: rest => parseArgs { o with bignatLib := some v } rest
  | o, "--cc" :: v :: rest => parseArgs { o with cc := some v } rest
  | o, "--gmp-include" :: v :: rest => parseArgs { o with gmpInclude := some v } rest
  | o, "--gmp-lib" :: v :: rest => parseArgs { o with gmpLib := some v } rest
  | o, "--gmp-bwl" :: v :: rest => parseArgs { o with gmpBwl := some v } rest
  | o, "--cpu" :: v :: rest => do parseArgs { o with cpu := ← natArg "--cpu" v } rest
  | o, "--jobs" :: v :: rest => do parseArgs { o with jobs := ← natArg "--jobs" v } rest
  | o, "--blocks" :: v :: rest => do parseArgs { o with blocks := ← natArg "--blocks" v } rest
  | o, "--target-ms" :: v :: rest => do parseArgs { o with targetMs := ← natArg "--target-ms" v } rest
  | o, "--timeout" :: v :: rest => do parseArgs { o with timeoutS := ← natArg "--timeout" v } rest
  | o, "--sizes" :: v :: rest => do parseArgs { o with sizes := ← natList v } rest
  | o, "--ops" :: v :: rest => parseArgs { o with ops := some (v.splitOn ",") } rest
  | o, "--rows" :: v :: rest => parseArgs { o with rows := some (v.splitOn ",") } rest
  | o, "--perf" :: rest => parseArgs { o with perf := true } rest
  | o, "--quick" :: rest => parseArgs { o with quick := true } rest
  | o, a :: rest =>
    if o.command == "help" && !a.startsWith "-" then parseArgs { o with command := a } rest
    else .error s!"unknown or incomplete argument: {a}"

/-! ## Process helpers -/

def trim (s : String) : String := s.trimAscii.toString

def hasSubstr (haystack needle : String) : Bool :=
  needle.isEmpty || (haystack.splitOn needle).length > 1

def firstLines (text : String) (n : Nat := 12) : String :=
  "\n".intercalate ((text.splitOn "\n").take n)

def exec (cmd : String) (args : List String) (cwd : Option FilePath := none)
    (env : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  IO.Process.output { cmd, args := args.toArray, cwd, env }

def say (msg : String) : IO Unit := do
  IO.println msg
  (← IO.getStdout).flush

/-- An absolute path for a tool given as a path (left alone when it is a bare command name). -/
def toolPath (s : String) : IO String := do
  if hasSubstr s "/" && (← FilePath.pathExists s) then
    return (← IO.FS.realPath s).toString
  return s

/-- One decimal place. -/
def fmt1 (x : Float) : String :=
  if x.isNaN || x < 0 then "n/a"
  else
    let k := (x * 10).round.toUInt64.toNat
    s!"{k / 10}.{k % 10}"

/-- Two decimal places. -/
def fmt2 (x : Float) : String :=
  if x.isNaN || x < 0 then "n/a"
  else
    let k := (x * 100).round.toUInt64.toNat
    let f := k % 100
    s!"{k / 100}.{if f < 10 then "0" else ""}{f}"

def median (values : Array Float) : Float :=
  let s := values.qsort (· < ·)
  if s.isEmpty then 0 / 0
  else if s.size % 2 == 1 then s[s.size / 2]!
  else (s[s.size / 2 - 1]! + s[s.size / 2]!) / 2

/-- Run `f` on every element, at most `jobs` at a time, keeping the order. -/
def parMap {α β : Type} (jobs : Nat) (xs : Array α) (f : α → IO β) : IO (Array β) := do
  let j := max 1 jobs
  let mut out : Array β := #[]
  let mut i := 0
  while i < xs.size do
    let chunk := xs.extract i (i + j)
    let mut tasks := #[]
    for x in chunk do
      tasks := tasks.push (← IO.asTask (f x) (prio := .dedicated))
    for t in tasks do
      match ← IO.wait t with
      | .ok b => out := out.push b
      | .error e => throw e
    i := i + j
  return out

/-! ## Paths -/

structure Paths where
  /-- `IxCC/`, the current directory. -/
  root : FilePath
  /-- The fixture's directory. -/
  dir : FilePath
  out : FilePath

def Paths.subject (p : Paths) : FilePath := p.out / "subject"
def Paths.natLean (p : Paths) : FilePath := p.out / "nat-lean"
def Paths.natBignat (p : Paths) : FilePath := p.out / "nat-bignat"
def Paths.gmp (p : Paths) : FilePath := p.out / "gmp"
def Paths.gmpBwl (p : Paths) : FilePath := p.out / "gmp-bwl"
def Paths.launch (p : Paths) : FilePath := p.out / "launch"

def findFixture (name : String) : Except String FixtureSpec :=
  match fixtures.find? (·.name == name) with
  | some f => .ok f
  | none => .error s!"no fixture {name} (known: {", ".intercalate (fixtures.map (·.name))})"

def selectedOps (o : Opts) (f : FixtureSpec) : List OpSpec :=
  match o.ops with
  | some names => f.ops.filter (names.contains ·.name)
  | none => f.ops

def paths (o : Opts) (f : FixtureSpec) : IO Paths := do
  let root ← IO.currentDir
  let dir := root / "benchmarks" / "fixtures" / f.name
  unless ← dir.pathExists do
    throw (IO.userError s!"no fixture directory {dir} (run from IxCC/)")
  IO.FS.createDirAll o.out
  let out ← IO.FS.realPath o.out
  IO.FS.createDirAll (out / "tmp")
  return { root, dir := ← IO.FS.realPath dir, out }

/-! ## Build (I5 (b)) -/

/-- `ix compile` of `entry`'s closure with its equations sidecar. -/
def freeze (o : Opts) (p : Paths) (m : String) (pkg : Bool := false) : IO Unit := do
  let ix ← toolPath o.ix
  let args := ["compile", "--no-build", "--consts", "entry", "--equations", "--word-equations",
    "--out", (p.out / s!"{m}.ixe").toString,
    "--equations-out", (p.out / s!"{m}.equations.json").toString, s!"{m}.lean"]
  let lakeDir := match o.lakeDir with
    | some d => some d
    | none => if pkg then some p.root.toString else none
  let (cmd, args) := match lakeDir with
    | some d => ("lake", ["-d", d, "env", ix] ++ args)
    | none => (ix, args)
  let r ← exec cmd args (cwd := some p.dir)
  IO.FS.writeFile (p.out / s!"{m}.ix.log") (r.stdout ++ r.stderr)
  unless r.exitCode == 0 do
    throw (IO.userError s!"ix compile {m} exited {r.exitCode}:\n{firstLines r.stderr 30}")

/-- `ixcc compile` of a frozen closure to a standalone executable. -/
def ixccCompile (o : Opts) (p : Paths) (m : String) (exe : FilePath) (mode : List String)
    (extra : List String := []) : IO IO.Process.Output := do
  let ixcc ← toolPath o.ixcc
  exec ixcc (["compile", (p.out / s!"{m}.ixe").toString,
    "--equations", (p.out / s!"{m}.equations.json").toString, "--root", "entry",
    "-o", exe.toString ++ ".o", "--exe", exe.toString,
    "--stack", toString o.stack, "--region", toString o.region] ++ mode ++ ["--stats"] ++ extra)

/-- The certified route: reference counting, validated optimisation, embedded certificate.
Passes `--uncertified` (`--replay-only`) because S7-5's default `--certified` CLI refuses `--opt`;
grounded verification of `--opt` executables runs via `ixmp-ground --exe` (`verifySoundShipped`). -/
def certifiedMode : List String := ["--uncertified", "--rc", "on", "--opt", "--embed-cert", "--cert-mode", "01"]

structure Verified where
  ok : Bool
  exitCode : Nat
  firstLine : String
  policy : String
  plain : Bool
  bigNat : Bool
  deriving ToJson

/-- `ixcc verify-exe --uncertified`; accepted only as a plain executable without a BigNat line. -/
def verifyExe (o : Opts) (exe : FilePath) (log : FilePath) : IO Verified := do
  let ixcc ← toolPath o.ixcc
  let r ← exec ixcc ["verify-exe", exe.toString, "--uncertified", "--stats"]
  IO.FS.writeFile log (r.stdout ++ r.stderr)
  let lines := r.stdout.splitOn "\n"
  let first := lines.headD ""
  let plain := hasSubstr first "kind plain"
  let bigNat := lines.any (·.startsWith "bignat:")
  let policy := match first.splitOn "policy " with
    | _ :: rest :: _ => (rest.splitOn ",").headD ""
    | _ => ""
  return { ok := r.exitCode == 0 && plain && !bigNat, exitCode := r.exitCode.toNat,
           firstLine := first, policy, plain, bigNat }

structure ProvenanceNote where
  found : Bool
  tag : Nat := 0
  lowering : Nat := 0
  passPolicy : Nat := 0
  /-- `Recheck.provenanceCovered`: the pass policy's bit `0x80000000` (`uncertifiedPolicyBit`)
  is clear, or the note is of the `ixir2` kind. -/
  covered : Bool := false
  deriving ToJson

def readU32 (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + b[i + 1]!.toNat * 256 + b[i + 2]!.toNat * 65536 + b[i + 3]!.toNat * 16777216

def findBytes (hay needle : ByteArray) : Option Nat := Id.run do
  if hay.size < needle.size then return none
  for i in [0:hay.size - needle.size + 1] do
    if (List.range needle.size).all fun j => hay[i + j]! == needle[j]! then return some i
  return none

/-- The object's `.note.ixcc` provenance (`IxCC.X86.ELF.Provenance.bytes`: the domain string and a
NUL, a kind tag, the 32-byte root, then for `ixir1Policy` the lowering and pass-policy words). -/
def readProvenance (obj : FilePath) : IO ProvenanceNote := do
  let b ← IO.FS.readBinFile obj
  let domain := "ixcc/x86-object-provenance/1".toUTF8
  match findBytes b domain with
  | none => return { found := false }
  | some i =>
    let t := i + domain.size + 1
    let tag := b[t]!.toNat
    if tag == 0 && t + 41 ≤ b.size then
      let lowering := readU32 b (t + 33)
      let passPolicy := readU32 b (t + 37)
      return { found := true, tag, lowering, passPolicy, covered := (passPolicy / 2147483648) % 2 == 0 }
    else return { found := true, tag, covered := true }

def gitHead (p : Paths) : IO (String × Bool) := do
  let h ← exec "git" ["rev-parse", "HEAD"] (cwd := some p.root)
  let s ← exec "git" ["status", "--porcelain", "--", "."] (cwd := some p.root)
  return (trim h.stdout, !(trim s.stdout).isEmpty)

def sha256 (path : FilePath) : IO String := do
  let r ← exec "sha256sum" [path.toString]
  return (trim r.stdout).splitOn " " |>.headD ""

def envOr (v : Option String) (var : String) : IO (Option String) := do
  match v with
  | some s => return some s
  | none => IO.getEnv var

/-- Surviving function values in the subject's Fir (rule R11, lane S): the dispatchers P8 generates (functions
headed `[dispatch N]`) and the closure cells built (`clo(` on the right of a binding). A program with no
dispatcher has no function value left; one with a dispatcher may carry a limb array through a closure cell,
whose shape is `fn any any`, and then every connected limb array is boxed. -/
structure FirClosures where
  ok : Bool
  dispatchers : Nat
  cells : Nat
  deriving ToJson

/-- The subject's Fir (`ixcc compile … --rc on --opt --dump-ir fir`, no executable) into `subject.fir.txt`, and
its closures counted. -/
def firClosures (o : Opts) (p : Paths) (m : String) : IO FirClosures := do
  let ixcc ← toolPath o.ixcc
  let r ← exec ixcc ["compile", (p.out / s!"{m}.ixe").toString,
    "--equations", (p.out / s!"{m}.equations.json").toString, "--root", "entry",
    "-o", (p.out / "subject-fir.o").toString, "--uncertified", "--rc", "on", "--opt", "--dump-ir", "fir"]
  IO.FS.writeFile (p.out / "subject.fir.txt") r.stdout
  let lines := r.stdout.splitOn "\n"
  let dispatchers := lines.countP fun l => !l.startsWith " " && hasSubstr l " [dispatch "
  let cells := lines.countP fun l => hasSubstr l ":= clo("
  return { ok := r.exitCode == 0, dispatchers, cells }

/-- The ingress decoder's byte budget for a closure (`ixcc`'s `ixon-v4` environment limit, 16 MiB). -/
def ingressBudget : Nat := 16 * 1024 * 1024

/-- A subject's closure size (rule R15, lane S): the frozen `.ixe` in bytes, its share of `ingressBudget`, and the
records the kernel accepted (from `ixcc compile --stats`, `kernel: accepted N records`; 0 if not found). -/
structure ClosureSize where
  bytes : Nat
  percentOfBudget : Nat
  records : Nat
  warn : Bool
  deriving ToJson

def closureSize (p : Paths) (m : String) (compileLog : String) : IO ClosureSize := do
  let bytes := (← IO.FS.readBinFile (p.out / s!"{m}.ixe")).size
  let records := match compileLog.splitOn "kernel: accepted " with
    | _ :: rest :: _ => ((rest.splitOn " ").headD "").toNat?.getD 0
    | _ => 0
  let pct := bytes * 100 / ingressBudget
  return { bytes, percentOfBudget := pct, records, warn := pct ≥ 80 }

def build (o : Opts) (f : FixtureSpec) : IO Bool := do
  let p ← paths o f
  let (commit, dirty) ← gitHead p
  say s!"== build {f.name} at {commit}{if dirty then " (with uncommitted changes)" else ""} into {p.out}"
  -- the subject, certified
  freeze o p f.subject f.importsPackage
  let cs0 ← closureSize p f.subject ""
  say s!"subject closure: {cs0.bytes} bytes ({cs0.percentOfBudget}% of the 16 MiB ingress budget)\
    {if cs0.warn then " WARNING closure above 80% of the budget (rule R15)" else ""}"
  let r ← ixccCompile o p f.subject p.subject certifiedMode
  IO.FS.writeFile (p.out / "subject.compile.log") (r.stdout ++ r.stderr)
  unless r.exitCode == 0 do
    throw (IO.userError s!"ixcc compile (certified) exited {r.exitCode}:\n{firstLines r.stderr 30}")
  let v ← verifyExe o p.subject (p.out / "subject.verify.log")
  let prov ← readProvenance (p.out / "subject.o")
  say s!"subject: verify-exe {if v.ok then "accepted" else "REFUSED"} ({v.firstLine}); \
    provenance lowering {prov.lowering}, pass policy {prov.passPolicy}, covered {prov.covered}"
  let cs ← closureSize p f.subject (r.stdout ++ r.stderr)
  let cl ← firClosures o p f.subject
  say s!"subject Fir: {if cl.ok then "" else "NOT DUMPED, "}{cl.dispatchers} dispatchers, {cl.cells} closure \
    cells{if cl.ok && cl.dispatchers == 0 then "" else " (rule R11: a function value survives to a closure)"}"
  -- the Nat twin, by Lean
  freeze o p f.natTwin
  let c ← exec "lean" ["-c", (p.out / s!"{f.natTwin}.c").toString, s!"{f.natTwin}.lean"] (cwd := some p.dir)
  unless c.exitCode == 0 do
    throw (IO.userError s!"lean -c {f.natTwin} exited {c.exitCode}:\n{firstLines (c.stdout ++ c.stderr) 30}")
  let l ← exec "leanc" ["-O3", "-DNDEBUG", "-o", p.natLean.toString, (p.out / s!"{f.natTwin}.c").toString]
  unless l.exitCode == 0 do
    throw (IO.userError s!"leanc {f.natTwin} exited {l.exitCode}:\n{firstLines l.stderr 30}")
  -- the Nat twin on the side path (baseline only)
  let mut bignat := "not built (no --bignat-lib)"
  if let some lib := o.bignatLib then
    let lib ← toolPath lib
    let b ← ixccCompile o p f.natTwin p.natBignat ["--uncertified", "--rc", "off", "--bignat", "--opt", "--bignat-lib", lib]
    IO.FS.writeFile (p.out / "nat-bignat.compile.log") (b.stdout ++ b.stderr)
    bignat := if b.exitCode == 0 then "built (diagnostic: --rc off --bignat --opt, no source-to-object theorem)"
      else s!"failed (exit {b.exitCode}): {firstLines b.stderr 3}"
    say s!"nat-bignat: {bignat}"
  -- the GMP twins and the launcher
  let hard : Array (String × Option String) := #[("NIX_HARDENING_ENABLE", some "")]
  let cc ← envOr o.cc "BENCH_GCC"
  let inc ← envOr o.gmpInclude "BENCH_GMP_INCLUDE"
  let lib ← envOr o.gmpLib "BENCH_GMP_LIB"
  let mut gmp := "not built (no --cc/--gmp-include/--gmp-lib)"
  let mut gmpBwl := "not built (no --gmp-bwl)"
  let mut launch := "not built (no --cc)"
  if let some cc := cc then
    let ls ← exec cc ["-O2", "-o", p.launch.toString, (p.root / "benchmarks" / "comparisons" / "launch.c").toString] (env := hard)
    launch := if ls.exitCode == 0 then "built" else s!"failed: {firstLines ls.stderr 3}"
    match f.gmpTwin with
    | none =>
      gmp := "the fixture has no GMP twin"
      gmpBwl := "the fixture has no GMP twin"
    | some t =>
      let twin := (p.dir / t).toString
      if let (some inc, some lib) := (inc, lib) then
        let g ← exec cc ["-O2", s!"-I{inc}", s!"-L{lib}", s!"-Wl,-rpath,{lib}", "-o", p.gmp.toString, twin, "-lgmp"] (env := hard)
        gmp := if g.exitCode == 0 then s!"built ({cc} -O2, {lib})" else s!"failed: {firstLines g.stderr 3}"
      if let some bwl := o.gmpBwl then
        let g ← exec cc ["-O2", s!"-I{bwl}/include", "-o", p.gmpBwl.toString, twin, s!"{bwl}/lib/libgmp.a"] (env := hard)
        gmpBwl := if g.exitCode == 0 then s!"built ({cc} -O2, {bwl}/lib/libgmp.a)" else s!"failed: {firstLines g.stderr 3}"
  say s!"gmp: {gmp}\ngmp-bwl: {gmpBwl}\nlaunch: {launch}"
  let ixcc ← toolPath o.ixcc
  let ix ← toolPath o.ix
  let j := Json.mkObj [
    ("fixture", toJson f.name), ("commit", toJson commit), ("dirty", toJson dirty),
    ("ixcc", toJson ixcc), ("ixcc_sha256", toJson (← sha256 ixcc)),
    ("ix", toJson ix), ("ix_version", toJson (trim (← exec ix ["--version"]).stdout)),
    ("subject_mode", toJson certifiedMode), ("verify", toJson v), ("provenance", toJson prov),
    ("fir_closures", toJson cl), ("closure", toJson cs),
    ("subject_sha256", toJson (← sha256 p.subject)),
    ("nat_bignat", toJson bignat), ("gmp", toJson gmp), ("gmp_bwl", toJson gmpBwl),
    ("launch", toJson launch)]
  IO.FS.writeFile (p.out / "build.json") (j.pretty ++ "\n")
  -- R11: a function value that survives to a closure fails the build (every fixture and rule probe showed 0
  -- dispatchers at `fb227f160f` and `8063798f67`; the open probe `ixmp-rule-closure-int` is expected to fail here).
  return v.ok && prov.covered && cl.ok && cl.dispatchers == 0

/-! ## Differential test (I5 (c)) -/

structure Case where
  op : OpSpec
  na : Nat
  nb : Nat
  kind : Nat
  seed : Nat

/-- The programs' arguments `OP NA NB SHAPE REPS`, `SHAPE = seed * 64 + ka * 8 + kb` (an
executable's root takes at most five parameters). -/
def Case.args (c : Case) (reps : Nat := 0) : List String :=
  [toString c.op.code, toString c.na, toString c.nb, toString (c.seed * 64 + c.kind), toString reps]

def Case.label (c : Case) : String :=
  s!"{c.op.name} na={c.na} nb={c.nb} kinds={c.kind / 8},{c.kind % 8} seed={c.seed}"

inductive Outcome where
  | value (n : Nat)
  /-- A reported resource failure of the executable shell (`heap`, `stack`, `natOverflow`). -/
  | resource (what : String)
  | failed (detail : String)

def Outcome.render : Outcome → String
  | .value n => toString n
  | .resource m => s!"stop: {m}"
  | .failed d => s!"failed: {d}"

/-- The executable shell's exit statuses (`IxCC.X86.Exe.Message.status`): 65 heap, 66 stack,
67 `natOverflow`; `timeout` exits 124 (137 after the kill). -/
def classify (r : IO.Process.Output) : Outcome :=
  match r.exitCode.toNat with
  | 0 => match (trim r.stdout).toNat? with
    | some n => .value n
    | none => .failed s!"unparsable output: {firstLines r.stdout 2}"
  | 65 => .resource "heap"
  | 66 => .resource "stack"
  | 67 => .resource "natOverflow"
  | 124 => .failed "timeout"
  | 137 => .failed "timeout (killed)"
  | c => .failed s!"exit {c}: {trim (firstLines r.stderr 2)}"

def runOne (o : Opts) (exe : FilePath) (args : List String) : IO Outcome := do
  let r ← exec "timeout" (["--kill-after=5", toString o.timeoutS, exe.toString] ++ args)
  return classify r

/-- Limb-kind pairs `ka * 8 + kb`: every pair of the six kinds, and a sample of ten. -/
def kindsAll : List Nat := (List.range 6).flatMap fun ka => (List.range 6).map fun kb => ka * 8 + kb
def kindsSample : List Nat := [0, 9, 18, 21, 42, 10, 36, 25, 1, 32]

def largeSizes (quick : Bool) : List Nat :=
  if quick then [4, 8, 64, 1000]
  else [4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 100, 127, 128, 129, 255, 256, 257,
    1000, 1024, 4095, 4096, 10000]

/-- The test matrix of one operation: every length pair below 4 with every kind pair, then each
larger size with eight length pairs (equal, one shorter either way, one limb either way, half
either way, zero) and the kind sample. -/
def cases (quick : Bool) (op : OpSpec) : Array Case := Id.run do
  let mut cs : Array Case := #[]
  let small := if quick then [0, 1, 2] else [0, 1, 2, 3]
  let ks := if quick then kindsSample else kindsAll
  for na in small do
    for nb in small do
      for k in ks do
        cs := cs.push { op, na, nb, kind := k, seed := 1 }
  for n in largeSizes quick do
    for (na, nb) in [(n, n), (n, n - 1), (n - 1, n), (n, 1), (1, n), (n, n / 2), (n / 2, n), (n, 0)] do
      for k in kindsSample do
        cs := cs.push { op, na, nb, kind := k, seed := n % 7 + 2 }
  return cs

structure CaseResult where
  c : Case
  subject : Outcome
  oracle : Outcome
  gmp : Option Outcome

/-- `ok`; `coverage` (the subject stopped with a resource failure); `mismatch` (the subject printed
another value than the oracle); `subject-failed`; `oracle-failed`; `twin-mismatch` (the GMP twin
disagrees with the oracle: a bug in a twin, not in the subject). -/
def CaseResult.verdict (r : CaseResult) : String :=
  match r.oracle with
  | .value ov =>
    let twinOk := match r.gmp with
      | some (.value g) => g == ov
      | some _ => false
      | none => true
    match r.subject with
    | .value sv => if sv != ov then "mismatch" else if twinOk then "ok" else "twin-mismatch"
    | .resource _ => "coverage"
    | .failed _ => "subject-failed"
  | _ => "oracle-failed"

def CaseResult.json (f : FixtureSpec) (r : CaseResult) : Json :=
  Json.mkObj [("fixture", toJson f.name), ("op", toJson r.c.op.name), ("na", toJson r.c.na),
    ("nb", toJson r.c.nb), ("ka", toJson (r.c.kind / 8)), ("kb", toJson (r.c.kind % 8)),
    ("seed", toJson r.c.seed), ("verdict", toJson r.verdict),
    ("subject", toJson r.subject.render), ("oracle", toJson r.oracle.render),
    ("gmp", toJson (r.gmp.map (·.render)))]

def check (o : Opts) (f : FixtureSpec) : IO Bool := do
  let p ← paths o f
  for e in [p.subject, p.natLean] do
    unless ← e.pathExists do throw (IO.userError s!"missing {e}: run `build` first")
  let verifyOk ← do
    try
      let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (p.out / "build.json")))
      pure ((j.getObjValD "verify").getObjValD "ok" == Json.bool true)
    catch _ => pure false
  let haveGmp ← p.gmp.pathExists
  let all := (selectedOps o f).foldl (fun acc op => acc ++ cases o.quick op) #[]
  say s!"== check {f.name}: {all.size} cases, oracle {p.natLean.fileName.getD ""}{if haveGmp then " and the GMP twin" else ""}, {o.jobs} jobs"
  let results ← parMap o.jobs all fun c => do
    let s ← runOne o p.subject c.args
    let r ← runOne o p.natLean c.args
    let g ← if haveGmp then some <$> runOne o p.gmp c.args else pure none
    return ({ c, subject := s, oracle := r, gmp := g } : CaseResult)
  IO.FS.writeFile (p.out / "check.jsonl")
    (String.join (results.toList.map fun r => (r.json f).compress ++ "\n"))
  let mut md := s!"# Differential test: {f.name}\n\nsubject `ixcc --rc on --opt --embed-cert` \
    (verify-exe {if verifyOk then "accepted" else "NOT accepted"}); oracle: the Nat twin compiled by \
    Lean; {if haveGmp then "GMP twin checked against the oracle" else "no GMP twin"}.\n\n\
    | op | cases | ok | coverage (resource stop) | mismatch | other |\n|---|---:|---:|---:|---:|---:|\n"
  let mut allOk := verifyOk
  for op in selectedOps o f do
    let rs := results.filter (·.c.op.code == op.code)
    let n (v : String) := (rs.filter (·.verdict == v)).size
    let other := rs.size - n "ok" - n "coverage" - n "mismatch"
    md := md ++ s!"| {op.name} | {rs.size} | {n "ok"} | {n "coverage"} | {n "mismatch"} | {other} |\n"
    if n "ok" != rs.size then allOk := false
  let bad := results.filter (·.verdict != "ok")
  if !bad.isEmpty then
    md := md ++ "\nFirst failures:\n\n"
    for r in bad.toList.take 40 do
      md := md ++ s!"- {r.verdict}: {r.c.label}: subject {r.subject.render}, oracle {r.oracle.render}\
        {match r.gmp with | some g => s!", gmp {g.render}" | none => ""}\n"
  IO.FS.writeFile (p.out / "check.md") md
  say md
  say s!"check {f.name}: {if allOk then "PASS" else "FAIL"}"
  return allOk

/-! ## Timing (I5 (d)) -/

structure Row where
  name : String
  exe : FilePath
  code : OpSpec → Option Nat
  note : String

instance : Inhabited Row := ⟨{ name := "", exe := "", code := fun _ => none, note := "" }⟩

def rowsOf (p : Paths) : IO (List Row) := do
  let all : List Row := [
    { name := "ixmp", exe := p.subject, code := fun op => some op.code,
      note := "the subject, ixcc --rc on --opt --embed-cert (certified route)" },
    { name := "bignat", exe := p.natBignat, code := fun op => some op.code,
      note := "the Nat twin, ixcc --rc off --bignat --opt (side path: diagnostic baseline)" },
    { name := "lean", exe := p.natLean, code := fun op => some op.code,
      note := "the Nat twin, lean -c + leanc -O3 (Lean's runtime GMP)" },
    { name := "gmp-mpz", exe := p.gmp, code := fun op => some op.code,
      note := "GMP twin, mpz layer, distribution GMP" },
    { name := "gmp-mpn", exe := p.gmp, code := fun op => op.mpn,
      note := "GMP twin, mpn kernel, distribution GMP" },
    { name := "bwl-mpz", exe := p.gmpBwl, code := fun op => some op.code,
      note := "GMP twin, mpz layer, GMP built for the host" },
    { name := "bwl-mpn", exe := p.gmpBwl, code := fun op => op.mpn,
      note := "GMP twin, mpn kernel, GMP built for the host" },
    { name := "gmp-alt", exe := p.gmp, code := fun op => op.alt.map (·.2),
      note := "GMP twin, the operation's second GMP kernel (`alt`, e.g. `mpn_mul_basecase`), distribution GMP" },
    { name := "bwl-alt", exe := p.gmpBwl, code := fun op => op.hostAlt <|> op.alt.map (·.2),
      note := "GMP twin, the operation's second GMP kernel, GMP built for the host" }]
  all.filterM fun r => r.exe.pathExists

structure Launch where
  wallNs : Nat
  maxrssKib : Nat
  out : String

/-- One run under `launch` (pinned to `--cpu`). -/
def launchRun (o : Opts) (p : Paths) (exe : FilePath) (args : List String) :
    IO (Except String Launch) := do
  let outFile := p.out / "tmp" / "launch.out"
  let r ← exec p.launch.toString ([toString o.cpu, toString o.timeoutS, outFile.toString, exe.toString] ++ args)
  let line := ((r.stdout.splitOn "\n").filter (!·.isEmpty)).getLast?.getD ""
  match Json.parse line with
  | .error e => return .error s!"launch: {e}: {firstLines (r.stdout ++ r.stderr) 3}"
  | .ok j =>
    let get (k : String) : Nat := ((j.getObjValD k).getNat?).toOption.getD 0
    let exitV := ((j.getObjValD "exit").getInt?).toOption.getD (-1)
    if exitV != 0 || get "timeout" != 0 || get "signal" != 0 then
      return .error s!"exit {exitV} signal {get "signal"} timeout {get "timeout"}: {firstLines r.stderr 2}"
    let out ← try IO.FS.readFile outFile catch _ => pure ""
    return .ok { wallNs := get "wall_ns", maxrssKib := get "maxrss_kib", out := trim out }

/-- User-space cycles and instructions of one run (`sudo -n perf stat`), if available. -/
def perfRun (o : Opts) (exe : FilePath) (args : List String) : IO (Option (Float × Float)) := do
  let r ← exec "sudo" (["-n", "perf", "stat", "-x,", "-e", "cycles:u,instructions:u", "--",
    "taskset", "-c", toString o.cpu, exe.toString] ++ args)
  if r.exitCode != 0 then return none
  let mut cyc : Option Float := none
  let mut ins : Option Float := none
  for line in r.stderr.splitOn "\n" do
    match line.splitOn "," with
    | v :: _ :: ev :: _ =>
      if ev.startsWith "cycles" then cyc := v.toNat?.map (·.toFloat)
      else if ev.startsWith "instructions" then ins := v.toNat?.map (·.toFloat)
    | _ => pure ()
  match cyc, ins with
  | some c, some i => return some (c, i)
  | _, _ => return none

structure Sample where
  row : String
  reps : Nat
  ns : Array Float
  cycOp : Option Float
  insOp : Option Float
  out : String
  error : Option String

def Sample.failed (row e : String) : Sample :=
  { row, reps := 0, ns := #[], cycOp := none, insOp := none, out := "", error := some e }

def timeArgs (op : OpSpec) (code n reps : Nat) : List String :=
  let (na, nb, kind) := op.timeShape n
  [toString code, toString na, toString nb, toString (64 + kind), toString reps]

/-- Choose `N` so that `N` operations take about `--target-ms`; the side-path row is capped so its
immortal arena stays below 16 GiB. -/
def calibrate (o : Opts) (p : Paths) (row : Row) (op : OpSpec) (code n : Nat) :
    IO (Except String Nat) := do
  let base ← launchRun o p row.exe (timeArgs op code n 1)
  match base with
  | .error e => return .error e
  | .ok b =>
    let mut r := 10
    let mut est : Option (Float × Float) := none
    for _ in [0:10] do
      match ← launchRun o p row.exe (timeArgs op code n r) with
      | .error e => return .error e
      | .ok t =>
        let dt := t.wallNs.toFloat - b.wallNs.toFloat
        if dt > 30e6 || t.wallNs > 20000000000 then
          let rss := (t.maxrssKib.toFloat - b.maxrssKib.toFloat) * 1024 / (r - 1).toFloat
          est := some (max dt 1 / (r - 1).toFloat, rss)
          break
        r := r * 10
    match est with
    | none => return .ok r
    | some (perOp, rssPerOp) =>
      let n0 := (o.targetMs.toFloat * 1e6 / perOp).toUInt64.toNat
      let cap := if row.name == "bignat" && rssPerOp > 0 then
          (16 * 1073741824 / rssPerOp).toUInt64.toNat else n0
      return .ok (max 2 (min n0 cap))

def time (o : Opts) (f : FixtureSpec) : IO Unit := do
  let p ← paths o f
  unless ← p.launch.pathExists do throw (IO.userError "no launcher: run `build` with --cc")
  let rows := (← rowsOf p).filter fun r => (o.rows.map (·.contains r.name)).getD true
  let (commit, dirty) ← gitHead p
  say s!"== time {f.name} on CPU {o.cpu}: rows {", ".intercalate (rows.map (·.name))}"
  let mut lines : Array String := #[]
  let mut md := s!"# Timing: {f.name}\n\nCommit {commit}{if dirty then " (uncommitted changes)" else ""}; \
    one pinned CPU ({o.cpu}); ns per operation = median over {o.blocks} blocks of \
    (wall(N) - wall(1)) / (N - 1) under `launch`; c/l and i/l = user-space cycles and instructions \
    per limb from `perf stat`, differenced the same way (n/a without `--perf`).\n\nRows:\n"
  for r in rows do md := md ++ s!"- `{r.name}`: {r.note}\n"
  for op in selectedOps o f do
    md := md ++ s!"\n## {op.name}\n\n| n | " ++
      " | ".intercalate (rows.map fun r => s!"{r.name} ns") ++ " | " ++
      " | ".intercalate (rows.map fun r => s!"{r.name} c/l") ++
      " | ixmp i/l | ixmp / gmp-mpn | ixmp / bwl-mpn | ixmp / gmp-alt | ixmp / bwl-alt | outputs |\n|" ++
      String.join (List.replicate (2 * rows.length + 7) "---:|") ++ "\n"
    for n in o.sizes do
      -- every row prints the same accumulator at the same REPS
      let mut outs : Array String := #[]
      for r in rows do
        if let some code := r.code op then
          match ← launchRun o p r.exe (timeArgs op code n 3) with
          | .ok t => outs := outs.push t.out
          | .error e => outs := outs.push s!"error: {e}"
      let agree := outs.all (· == outs[0]!)
      -- calibration
      let mut plan : Array (Row × Nat × Nat) := #[]
      let mut samples : Array Sample := #[]
      for r in rows do
        if let some code := r.code op then
          match ← calibrate o p r op code n with
          | .ok reps => plan := plan.push (r, code, reps)
          | .error e => samples := samples.push (Sample.failed r.name e)
      -- blocks, row order rotated per block
      let mut ns : Array (Array Float) := plan.map fun _ => #[]
      for b in [0:o.blocks] do
        for k in [0:plan.size] do
          let idx := (k + b) % plan.size
          let (r, code, reps) := plan[idx]!
          match ← launchRun o p r.exe (timeArgs op code n 1), ← launchRun o p r.exe (timeArgs op code n reps) with
          | .ok t1, .ok tn =>
            ns := ns.set! idx (ns[idx]!.push ((tn.wallNs.toFloat - t1.wallNs.toFloat) / (reps - 1).toFloat))
          | _, _ => pure ()
      for k in [0:plan.size] do
        let (r, code, reps) := plan[k]!
        let mut cyc : Option Float := none
        let mut ins : Option Float := none
        if o.perf then
          match ← perfRun o r.exe (timeArgs op code n 1), ← perfRun o r.exe (timeArgs op code n reps) with
          | some (c1, i1), some (cn, i_n) =>
            cyc := some ((cn - c1) / (reps - 1).toFloat)
            ins := some ((i_n - i1) / (reps - 1).toFloat)
          | _, _ => pure ()
        let s : Sample := { row := r.name, reps, ns := ns[k]!, cycOp := cyc, insOp := ins, out := "", error := none }
        samples := samples.push s
      let get (name : String) : Option Sample := samples.find? (·.row == name)
      let nsOf (name : String) : Float := match get name with
        | some s => if s.ns.isEmpty then 0 / 0 else median s.ns
        | none => 0 / 0
      let perLimb (x : Option Float) : Float := match x with
        | some c => c / (max n 1).toFloat
        | none => 0 / 0
      let cl (name : String) : Float := match get name with
        | some s => perLimb s.cycOp
        | none => 0 / 0
      for s in samples do
        let j := Json.mkObj [("fixture", toJson f.name), ("commit", toJson commit), ("op", toJson op.name),
          ("n", toJson n), ("row", toJson s.row), ("reps", toJson s.reps),
          ("ns_samples", toJson (s.ns.map fun x => x.toString)), ("ns_median", toJson (fmt1 (nsOf s.row))),
          ("cycles_per_op", toJson (s.cycOp.map fmt1)), ("instructions_per_op", toJson (s.insOp.map fmt1)),
          ("cycles_per_limb", toJson (fmt2 (perLimb s.cycOp))),
          ("instructions_per_limb", toJson (fmt2 (perLimb s.insOp))),
          ("cpu", toJson o.cpu), ("outputs_agree", toJson agree), ("error", toJson s.error)]
        lines := lines.push j.compress
      let ixIns := match get "ixmp" with
        | some s => perLimb s.insOp
        | none => 0 / 0
      md := md ++ s!"| {n} | " ++ " | ".intercalate (rows.map fun r => fmt1 (nsOf r.name)) ++ " | " ++
        " | ".intercalate (rows.map fun r => fmt2 (cl r.name)) ++
        s!" | {fmt2 ixIns} | {fmt2 (nsOf "ixmp" / nsOf "gmp-mpn")} | {fmt2 (nsOf "ixmp" / nsOf "bwl-mpn")} | \
          {fmt2 (nsOf "ixmp" / nsOf "gmp-alt")} | {fmt2 (nsOf "ixmp" / nsOf "bwl-alt")} | \
          {if agree then "agree" else "DIFFER"} |\n"
      say (s!"{op.name} n={n}: " ++ ", ".intercalate (rows.map fun r => s!"{r.name} {fmt1 (nsOf r.name)} ns"))
      IO.FS.writeFile (p.out / "time.jsonl") (String.join (lines.toList.map (· ++ "\n")))
      IO.FS.writeFile (p.out / "time.md") md
  say md

/-! ## IR dumps for choosing code shapes -/

/-- Split a dump level into functions (a line starting with `fn ` in Lir and Xl, with `f<digit>` at
column 0 in Fir). -/
def splitFunctions (text : String) (isHead : String → Bool) : Array (String × Array String) := Id.run do
  let mut out : Array (String × Array String) := #[]
  for line in text.splitOn "\n" do
    if isHead line then
      out := out.push (((line.splitOn " ").drop (if line.startsWith "fn " then 1 else 0)).headD line, #[line])
    else if h : 0 < out.size then
      let (n, ls) := out[out.size - 1]
      out := out.set (out.size - 1) (n, ls.push line)
  return out

/-- A block header of the Lir and Xl dumps: two spaces, `b<k>`, optional parameters, optional
` cold`, and a colon. -/
def isBlockHead (line : String) : Bool :=
  line.startsWith "  b" && !line.startsWith "   " && line.endsWith ":"

/-- The hot (non-`cold`) blocks of a function and their instruction lines. -/
def hotBlocks (ls : Array String) : Array (String × Array String) := Id.run do
  let mut out : Array (String × Array String) := #[]
  let mut cur : Option (String × Array String) := none
  for line in ls do
    if isBlockHead line then
      if let some c := cur then out := out.push c
      cur := if hasSubstr line " cold:" then none else some (trim line, #[])
    else if line.startsWith "    " then
      if let some (h, is) := cur then cur := some (h, is.push (trim line))
  if let some c := cur then out := out.push c
  return out

def dump (o : Opts) (f : FixtureSpec) : IO Unit := do
  let p ← paths o f
  let d := p.out / "dump"
  IO.FS.createDirAll (d / "xl")
  IO.FS.createDirAll (d / "lir")
  IO.FS.createDirAll (d / "fir")
  unless ← (p.out / s!"{f.subject}.ixe").pathExists do freeze o p f.subject f.importsPackage
  let ixcc ← toolPath o.ixcc
  let r ← exec ixcc ["compile", (p.out / s!"{f.subject}.ixe").toString,
    "--equations", (p.out / s!"{f.subject}.equations.json").toString, "--root", "entry",
    "-o", (d / "subject.o").toString, "--uncertified", "--rc", "on", "--opt",
    "--dump-ir", "fir", "--dump-ir", "lir", "--dump-ir", "xl"]
  unless r.exitCode == 0 do
    throw (IO.userError s!"ixcc compile --dump-ir exited {r.exitCode}:\n{firstLines r.stderr 20}")
  let mut level := ""
  let mut texts : List (String × String) := [("fir", ""), ("lir", ""), ("xl", "")]
  for line in r.stdout.splitOn "\n" do
    if line == "== fir ==" then level := "fir"
    else if line == "== lir ==" then level := "lir"
    else if line == "== xl ==" then level := "xl"
    else if level != "" then
      texts := texts.map fun (k, t) => if k == level then (k, t ++ line ++ "\n") else (k, t)
  let text (k : String) : String := (texts.lookup k).getD ""
  for (k, t) in texts do IO.FS.writeFile (d / s!"{k}.txt") t
  let firFns := splitFunctions (text "fir") fun l =>
    l.startsWith "f" && (hasSubstr l " [const " || hasSubstr l " [spec ")
  for (n, ls) in firFns do IO.FS.writeFile (d / "fir" / s!"{n}.txt") ("\n".intercalate ls.toList)
  let mut md := s!"# IR of {f.subject} (`ixcc compile --rc on --opt`)\n\nFiles: `fir.txt`, `lir.txt`, \
    `xl.txt`, and one file per function under `fir/`, `lir/`, `xl/` (`fN.txt`, the hot blocks in \
    `fN.hot.txt`). Fir function `fN` is Lir/Xl function `fN` for the program's own functions; the \
    runtime's procedures come after them.\n\n\
    | fn | xl blocks | xl hot blocks | xl hot instructions | lir hot instructions | header |\n\
    |---|---:|---:|---:|---:|---|\n"
  let lirFns := splitFunctions (text "lir") (·.startsWith "fn ")
  let xlFns := splitFunctions (text "xl") (·.startsWith "fn ")
  for (n, ls) in lirFns do
    IO.FS.writeFile (d / "lir" / s!"{n}.txt") ("\n".intercalate ls.toList)
  for (n, ls) in xlFns do
    IO.FS.writeFile (d / "xl" / s!"{n}.txt") ("\n".intercalate ls.toList)
    let hot := hotBlocks ls
    let render := hot.toList.map fun (h, is) => h ++ "\n" ++ String.join (is.toList.map (s!"    {·}\n"))
    IO.FS.writeFile (d / "xl" / s!"{n}.hot.txt") (String.join render)
    let lirHot := match lirFns.find? (·.1 == n) with
      | some (_, lls) => (hotBlocks lls).foldl (fun (a : Nat) (x : String × Array String) => a + x.2.size) 0
      | none => 0
    let blocks := (ls.filter isBlockHead).size
    let hotIns := hot.foldl (fun (a : Nat) (x : String × Array String) => a + x.2.size) 0
    md := md ++ s!"| {n} | {blocks} | {hot.size} | {hotIns} | {lirHot} | `{(ls[0]?).getD ""}` |\n"
  IO.FS.writeFile (d / "summary.md") md
  say s!"dump {f.name}: {xlFns.size} functions, {d}/summary.md"

/-! ## Entry -/

def runCommand (o : Opts) : IO UInt32 := do
  if o.command == "help" then
    IO.println usage
    return 0
  let f ← IO.ofExcept (findFixture o.fixture)
  match o.command with
  | "build" => return if ← build o f then 0 else 1
  | "check" => return if ← check o f then 0 else 1
  | "time" => time o f; return 0
  | "dump" => dump o f; return 0
  | "gate" =>
    let b ← build o f
    let c ← check o f
    say s!"gate {f.name}: build/verify-exe {if b then "ok" else "FAIL"}, differential {if c then "PASS" else "FAIL"}"
    return if b && c then 0 else 1
  | "all" =>
    let b ← build o f
    let c ← check o f
    dump o f
    time o f
    say s!"all {f.name}: build/verify-exe {if b then "ok" else "FAIL"}, differential {if c then "PASS" else "FAIL"}"
    return if b && c then 0 else 1
  | other => throw (IO.userError s!"unknown command {other}\n{usage}")

def main (args : List String) : IO UInt32 := do
  match parseArgs {} args with
  | .error e =>
    IO.eprintln s!"{e}\n{usage}"
    return 2
  | .ok o =>
    try runCommand o
    catch e =>
      IO.eprintln s!"tests-ixmp: {e}"
      return 1

end IxCCTests.IxMP
