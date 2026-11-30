import IxCC.Link.Instr
import IxCC.Link.UnitId
import IxCCTests.BigNat.NativeDiffCore

/-! # The differential as the test of `NatLib.Spec` and `NatLib.TotalBig` (`tests-nat-unit`)

Design note: `plans/ONE-PIPELINE.md`, section 4.6; decision D6 (two named hypotheses about the one
pinned image, `notes/nat-link.md`). The cases are `tests-bignat-nativediff`'s
(`IxCCTests.BigNat.NativeDiff.buildAllCases`: boundary, zero-divisor, Knuth add-back, Karatsuba
thresholds and randomized stress, same seed), run on **the unit's image** at `Fir`:

* **`Spec`**: the entry's plain run (`Fir.run`) at clock `--clock` is checked against Lean's `Nat`
  (`Lam.Prim.sem`, as `primVal`). A value that differs, or a run that is stuck or traps, refutes
  `Spec`; a timeout is no evidence either way and is counted.
* **`TotalBig`**: the entry's instrumented run (`Instr.run (slowHook L)`: a `Nat` primitive whose
  operand or result reaches `2^63` calls the unit's own entry) at clock `--total-clock` must answer,
  with the same value. A timeout is reported; it refutes `TotalBig` only with the regress evidence
  printed alongside (a primitive the hook always sends to an entry whose own body makes it again).

The image is an input (`IMAGE`, its canonical bytes, `nat-unit write`), checked against its BLAKE3
digest when `--digest HEX` is given, so the test re-runs on any image. With `--sources MANIFEST --root DIR` it first checks that the
library's sources (`IxCC.Link.librarySources`, digests written by `nat-unit write`) are unchanged:
a library change fails the check until the image is regenerated, so it cannot break linking silently. Operand size is capped by
`--max-limbs` (default 8): the unit's `Array UInt64` runs as `List` at `Fir`, so the interpreter is
quadratic or worse in the limb count; the larger cases are the native differential's once the unit
runs natively. `log2` has no `Lam.Prim` (it is an entry without a primitive) and is skipped; `sqr`
is `natMul a a`.

Exit status: 1 on any `Spec` refutation; with `--require-total`, also on any instrumented run that
does not answer. Replaces `IxCCTests/BigNat/WireTest.lean`'s native wiring of the side path's
library, which is unregistered and is deleted with the side path. -/

namespace IxCCTests.Link.SpecDiff

open IxCC IxCC.Link
open IxCCTests.BigNat.NativeDiff (DiffOp DiffCase buildAllCases previewNum)

/-- The primitive a differential operation tests and its literal arguments. -/
def primOf : DiffOp → Nat → Nat → Option (Lam.Prim × List Nat)
  | .add, a, b => some (.natAdd, [a, b])
  | .sub, a, b => some (.natSub, [a, b])
  | .mul, a, b => some (.natMul, [a, b])
  | .div, a, b => some (.natDiv, [a, b])
  | .mod, a, b => some (.natMod, [a, b])
  | .gcd, a, b => some (.natGcd, [a, b])
  | .land, a, b => some (.natLand, [a, b])
  | .lor, a, b => some (.natLor, [a, b])
  | .xor, a, b => some (.natXor, [a, b])
  | .shiftLeft, a, b => some (.natShl, [a, b])
  | .shiftRight, a, b => some (.natShr, [a, b])
  | .pow, a, b => some (.natPow, [a, b])
  | .pred, a, _ => some (.natPred, [a])
  | .sqr, a, _ => some (.natMul, [a, a])
  | .beq, a, b => some (.natBeq, [a, b])
  | .ble, a, b => some (.natBle, [a, b])
  | .blt, a, b => some (.natBlt, [a, b])
  | .log2, _, _ => none

/-- 64-bit limbs of `n`. -/
def limbs (n : Nat) : Nat := if n = 0 then 0 else n.log2 / 64 + 1

structure Opts where
  image : String := ""
  digest : Option String := none
  digestFile : Option String := none
  sources : Option String := none
  root : String := "."
  count : Nat := 100000
  seed : UInt64 := 0x9e3779b97f4a7c15
  clock : Nat := 1 <<< 20
  totalClock : Nat := 1 <<< 12
  maxLimbs : Nat := 8
  requireTotal : Bool := false
  failFast : Bool := false
  measureEvery : Nat := 64

def parse : List String → Opts → Except String Opts
  | [], o => if o.image.isEmpty then .error "no IMAGE" else .ok o
  | "--digest" :: h :: rest, o => parse rest { o with digest := some h }
  | "--digest-file" :: f :: rest, o => parse rest { o with digestFile := some f }
  | "--sources" :: f :: rest, o => parse rest { o with sources := some f }
  | "--root" :: d :: rest, o => parse rest { o with root := d }
  | "--count" :: n :: rest, o => do parse rest { o with count := ← num n }
  | "--seed" :: n :: rest, o => do parse rest { o with seed := UInt64.ofNat (← num n) }
  | "--clock" :: n :: rest, o => do parse rest { o with clock := ← num n }
  | "--total-clock" :: n :: rest, o => do parse rest { o with totalClock := ← num n }
  | "--max-limbs" :: n :: rest, o => do parse rest { o with maxLimbs := ← num n }
  | "--measure-every" :: n :: rest, o => do parse rest { o with measureEvery := max 1 (← num n) }
  | "--require-total" :: rest, o => parse rest { o with requireTotal := true }
  | "--fail-fast" :: rest, o => parse rest { o with failFast := true }
  | f :: rest, o =>
    if f.startsWith "--" then .error s!"unknown option {f}" else parse rest { o with image := f }
where
  num (s : String) : Except String Nat :=
    match s.toNat? with
    | some n => .ok n
    | none => .error s!"not a natural: {s}"

structure Stats where
  cases : Nat := 0
  skippedSize : Nat := 0
  skippedNoPrim : Nat := 0
  specOk : Nat := 0
  specTimeout : Nat := 0
  specRefuted : Nat := 0
  totalOk : Nat := 0
  totalTimeout : Nat := 0
  totalRefuted : Nat := 0
  maxPlainClock : Nat := 0
  measured : Nat := 0

def render (r : Sem.Result Fir.Val) : String :=
  match r with
  | .ok (.lit (.nat n)) => previewNum (toString n)
  | .ok (.ctor c fs) => s!"ctor tag {c.tag}/{fs.length}"
  | .ok _ => "other value"
  | .timeout => "timeout"
  | .stuck => "stuck"
  | .trap => "trap"
  | .resource _ => "resource"

/-- The least power of two at which the plain run answers (it answers at `hi`). -/
def minClock (L : NatLib) (g : Fir.FunId) (args : List Fir.Val) (hi : Nat) : Nat := Id.run do
  let mut k := 1
  for _ in [:64] do
    if k ≥ hi then return hi
    match Fir.run L.prog k g args with
    | .ok _ => return k
    | _ => k := 2 * k
  return hi

/-- The regress probe: the `pow` entry on `(2, 64)`, whose result `2^64` takes the slow path, plain and
instrumented. Today's image computes `limbBase = 2^64` inside `toLimbs` by that very primitive (`toLimbsFuel`
calls the `HPow` wrapper on `2` and `64`), so the instrumented run of the `pow` entry on `(2, 64)` makes the
same hooked call on the same arguments, nested, and cannot answer. -/
def regressProbe (L : NatLib) (clock : Nat) : List String :=
  match L.entry .natPow with
  | none => ["no pow entry"]
  | some g =>
    let args := natArgsOf [2, 64]
    let hook := slowHook L .natPow args
    [s!"slowHook on natPow [2, 64] (result 2^64): {hook.map toString |>.getD "none"} (the pow entry is {g})",
     s!"pow entry on (2, 64): plain at clock {clock}: {render (Fir.run L.prog clock g args)}; \
       instrumented at clock {clock}: {render (Instr.run (slowHook L) L.prog clock g args)}"]

def run (o : Opts) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile o.image
  let L ← IO.ofExcept (UnitImage.decode bytes)
  let hex := L.digest.toHex
  IO.println s!"image {o.image}: {bytes.size} canonical bytes, BLAKE3 {hex}, {L.prog.size} functions, \
    {L.entries.length} entries"
  let want ← match o.digest, o.digestFile with
    | some h, _ => pure (some h)
    | none, some f => pure (some ((← IO.FS.readFile f).trimAscii.toString))
    | none, none => pure none
  if let some want := want then
    unless want == hex do
      IO.eprintln s!"tests-nat-unit: the image's digest {hex} is not the expected {want}"
      return 1
  if let some manifest := o.sources then
    let mut stale : List String := []
    for line in (← IO.FS.readFile manifest).splitOn "\n" do
      match line.splitOn "  " with
      | [h, p] =>
        let now := (Ixon.Address.blake3 (← IO.FS.readBinFile (System.FilePath.mk o.root / p))).toHex
        unless now == h do stale := stale ++ [p]
      | _ => pure ()
    unless stale.isEmpty do
      IO.eprintln s!"tests-nat-unit: the library changed since the image was produced ({", ".intercalate stale}); \
        refreeze the closure and run nat-unit write (fixtures/nat-unit/README.md)"
      return 1
    IO.println s!"library sources: unchanged since the image was produced ({manifest})"
  for l in regressProbe L o.totalClock do IO.println s!"regress probe: {l}"
  let (cases, _) := buildAllCases { targetCount := o.count, seed := o.seed }
  IO.println s!"cases: {cases.size} (tests-bignat-nativediff's generator, seed {o.seed}); \
    operands up to {o.maxLimbs} limbs; plain clock {o.clock}, instrumented clock {o.totalClock}"
  let t0 ← IO.monoMsNow
  let mut st : Stats := {}
  let mut idx := 0
  for c in cases do
    idx := idx + 1
    st := { st with cases := st.cases + 1 }
    let some (op, ns) := primOf c.op c.a c.b
      | st := { st with skippedNoPrim := st.skippedNoPrim + 1 }
    if ns.any (fun n => limbs n > o.maxLimbs) then
      st := { st with skippedSize := st.skippedSize + 1 }
      continue
    let some r := op.sem ns
      | st := { st with skippedNoPrim := st.skippedNoPrim + 1 }
    let some g := L.entry op
      | IO.eprintln s!"tests-nat-unit: the image has no entry for {op.name}"
        return 1
    let expected := primVal L.prog r
    let args := natArgsOf ns
    -- Spec, at the plain semantics
    let plain := Fir.run L.prog o.clock g args
    match plain with
    | .ok v =>
      if expected == some v then
        st := { st with specOk := st.specOk + 1 }
        if idx % o.measureEvery == 0 then
          let m := minClock L g args o.clock
          st := { st with maxPlainClock := max st.maxPlainClock m, measured := st.measured + 1 }
      else
        st := { st with specRefuted := st.specRefuted + 1 }
        IO.eprintln s!"SPEC REFUTED [{c.tag}] {op.name} {ns.map (previewNum ∘ toString)}: \
          got {render plain}, Lean {(expected.map fun v => render (.ok v)).getD "none"}"
        if o.failFast then break
    | .timeout => st := { st with specTimeout := st.specTimeout + 1 }
    | _ =>
      st := { st with specRefuted := st.specRefuted + 1 }
      IO.eprintln s!"SPEC REFUTED (goes wrong) [{c.tag}] {op.name} \
        {ns.map (previewNum ∘ toString)}: {render plain}"
      if o.failFast then break
    -- TotalBig, at the instrumented semantics
    let instr := Instr.run (slowHook L) L.prog o.totalClock g args
    match instr with
    | .ok v =>
      if expected == some v then st := { st with totalOk := st.totalOk + 1 }
      else
        st := { st with totalRefuted := st.totalRefuted + 1 }
        IO.eprintln s!"INSTRUMENTED VALUE DIFFERS [{c.tag}] {op.name}: {render instr}"
    | .timeout =>
      if st.totalTimeout < 5 then
        IO.eprintln s!"no answer within {o.totalClock} (instrumented) [{c.tag}] {op.name} \
          {ns.map (previewNum ∘ toString)}"
      st := { st with totalTimeout := st.totalTimeout + 1 }
    | _ =>
      st := { st with totalRefuted := st.totalRefuted + 1 }
      IO.eprintln s!"INSTRUMENTED RUN GOES WRONG [{c.tag}] {op.name}: {render instr}"
  let t1 ← IO.monoMsNow
  let tested := st.cases - st.skippedSize - st.skippedNoPrim
  IO.println s!"tested {tested} of {st.cases} cases in {t1 - t0} ms \
    ({st.skippedSize} over {o.maxLimbs} limbs, {st.skippedNoPrim} without a primitive)"
  IO.println s!"Spec (plain Fir, clock {o.clock}): {st.specOk} agree with Lean, \
    {st.specTimeout} no answer within the clock, {st.specRefuted} refuted; \
    largest clock needed (sampled, {st.measured} runs): {st.maxPlainClock}"
  IO.println s!"TotalBig (instrumented, clock {o.totalClock}): {st.totalOk} answer, \
    {st.totalTimeout} no answer within the clock, {st.totalRefuted} wrong"
  let specFail := st.specRefuted > 0 || st.totalRefuted > 0
  let totalFail := o.requireTotal && st.totalTimeout > 0
  IO.println s!"tests-nat-unit: {if specFail then "SPEC REFUTED" else if totalFail then "TOTALBIG NOT MET" else "ok"}\
    {if !o.requireTotal && st.totalTimeout > 0 then " (TotalBig reported, not required: fixtures/nat-unit/README.md)" else ""}"
  return if specFail || totalFail then 1 else 0

def main (args : List String) : IO UInt32 := do
  match parse args {} with
  | .ok o => run o
  | .error e =>
    IO.eprintln s!"tests-nat-unit: {e}\nusage: tests-nat-unit IMAGE [--digest HEX | --digest-file F] [--sources MANIFEST --root DIR] [--count N] \
      [--seed N] [--clock K] [--total-clock K] [--max-limbs L] [--measure-every N] \
      [--require-total] [--fail-fast]"
    return 2

end IxCCTests.Link.SpecDiff

def main (args : List String) : IO UInt32 := IxCCTests.Link.SpecDiff.main args
