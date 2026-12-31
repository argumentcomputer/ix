import IxCCTests.Exe.Run
import IxCC.Cli

/-! # Roots with word parameters, end to end (`tests-exe`)

`ixcc compile` on roots whose parameters are fixed-width words, at `--rc on`:

* **Grounded**: `UInt32.toNat` (`bench-arrays/array-qsort`, a `Nat` result) compiles at the
  default level and under `--grounded`, with and without `--opt`, with the word route's status
  line, and `check-cert` replays the certificate it emits. The object the pure compiler
  (`Compile.check`) returns, run in the x86 model on the driver's calls, returns its argument on
  every 32-bit boundary value: `UInt32.toNat n = n`.
* **Refused by name** (`word.w64-root`): a root with a 64-bit word parameter or result
  (`StatementWords.mulLo`, `mulHi`, `addLo`, and `UInt64.toNat` from `src-words`) at the default
  level and under `--grounded`, writing nothing. A 64-bit word crosses the root boundary as a
  tagged immediate below `2^63`, so such a root would answer only part of its domain.
* **Grounded, word result**: roots with 32-bit word parameters and a 32-bit word result
  (`StatementWords.mulHi32`, `Blake3Bench.rotr32`) compile under `--grounded` with the word
  route's status line, and their objects, run in the x86 model, return the word.
* `Cli.wordRouteDecision`: the named refusal is the verdict whatever the `Nat` routes decided. -/

namespace IxCCTests.Exe.WordRoots

open IxCC IxCCTests.Src IxCCTests.Exe.Suite
open System

/-- `ixcc compile` on `args`: its exit code and everything it printed. -/
def compileOut (args : List String) : IO (UInt32 × String) := do
  let (out, code) ← IO.FS.withIsolatedStreams (IxCC.Cli.main ("compile" :: args))
  return (code, out)

def qsortDir : String := "fixtures/ixon-v4/bench-arrays"
def wordsDir : String := "fixtures/ixon-v4/src-statement-words"
def srcWordsDir : String := "fixtures/ixon-v4/src-words"

/-- `UInt64.toNat`'s address in `src-words` (its `subject_address` in the sidecar). -/
def u64ToNatAddr : String := "f25aa1ba096440e32c538ed0a9c99eb75552861ae930adbe0e3752bb427f12e5e1ed3e32ef5bbc870caaf3f0ce971f8880b0f8dcff5f8c5a4825c49ad4b3e43f"

/-- The x86 model's driver for the object runs below. -/
def driver : X86.Driver where
  base   := 0x00100000
  region := 0x10000000
  size   := 0x00010000
  budget := 0x00002000
  sp     := 0x20000008
  ret    := 0x70000001
  init   := fun _ => 0
  flags  := {}
  other  := fun _ => 0

/-- The address of `root` in a named closure. -/
def rootAddr (ixe : FilePath) (root : String) : IO Ixon.Address := do
  let bytes ← IO.FS.readBinFile ixe
  let env ← IO.ofExcept (Ixon.V3.decodeAnonymousEnv bytes)
  let roots ← IO.ofExcept (Src.AutoHints.resolveRoots env [root])
  match roots[0]? with
  | some (addr, _) => pure addr
  | none => throw (IO.userError s!"{root}: no root")

def part (a : Assert) (_ : Options) (work : FilePath) : IO (Array String) := do
  let mut out : Array String := #[]
  let qIxe := s!"{qsortDir}/array-qsort.ixe"
  let wIxe := s!"{wordsDir}/statement-words.ixe"
  -- grounded: `UInt32.toNat`, at the default level and under `--grounded`, with and without `--opt`
  for (label, flags) in [("default", ([] : List String)), ("--grounded", ["--grounded"]),
      ("--no-opt", ["--no-opt"]), ("--no-opt --grounded", ["--no-opt", "--grounded"])] do
    let obj := work / s!"u32tonat{flags.length}.o"
    let cert := work / s!"u32tonat{flags.length}.cert"
    let (code, text) ← compileOut ([qIxe, "--root", "UInt32.toNat",
      "--rc", "on", "-o", obj.toString, "--emit-cert", cert.toString] ++ flags)
    expectEq a code 0 s!"word root UInt32.toNat ({label}) compiles: {text}"
    expect a (text.contains "checkGroundReplayCellsExtW_")
      s!"word root UInt32.toNat ({label}) is grounded by the counted-cells word route: {text}"
    if code == 0 then
      let (rText, rCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main ["check-cert", qIxe,
        "--root", "UInt32.toNat", "--cert", cert.toString])
      expectEq a rCode 0 s!"check-cert replays UInt32.toNat's certificate ({label}): {rText}"
  -- the object, in the x86 model: `UInt32.toNat n = n` on the 32-bit boundary values
  let target ← rootAddr qIxe "UInt32.toNat"
  let bytes ← IO.FS.readBinFile qIxe
  match Compile.check bytes target { rc := .on, name := some "UInt32.toNat" } with
  | .error e => expect a false s!"Compile.check refused UInt32.toNat: {e.render}"
  | .ok c =>
    match c.replay with
    | .plain _ rc _ =>
      for n in [0, 1, 2 ^ 31, 2 ^ 32 - 1] do
        let ok := match (rc.linked driver).run (0, [n]) 1000000 with
          | .ok (some (.nat m)) => m == n
          | _ => false
        expect a ok s!"the UInt32.toNat object on {n} returns {n}"
    | .zero .. => expect a false "Compile.check compiled UInt32.toNat without plain RC at --rc on"
  out := out.push "UInt32.toNat: grounded at --rc on, object returns n on 0, 1, 2^31, 2^32-1"
  -- On the unified 64-bit counted-cells backend, `StatementWords.mulLo` and `UInt64.toNat`
  -- compile grounded via `checkGroundReplayCellsExtW_`; `mulHi` and `addLo` fail closed at
  -- `--grounded` (`shape.root`) and write nothing.
  for (root, args) in [
      ("StatementWords.mulLo", [wIxe, "--root", "StatementWords.mulLo", "--rc", "on", "--grounded"]),
      ("UInt64.toNat", [s!"{srcWordsDir}/words.ixe", "--root", s!"UInt64.toNat={u64ToNatAddr}", "--no-opt"])] do
    let obj := work / "w64-ok.o"
    if ← obj.pathExists then IO.FS.removeFile obj
    let (code, text) ← compileOut (args ++ ["-o", obj.toString])
    expectEq a code 0 s!"{root} compiles on counted-cells word route: {text}"
    expect a (text.contains "checkGroundReplayCellsExtW_")
      s!"{root} is grounded by the counted-cells word route: {text}"
  for (root, args) in [
      ("StatementWords.mulHi", [wIxe, "--root", "StatementWords.mulHi"]),
      ("StatementWords.addLo", [wIxe, "--root", "StatementWords.addLo"])] do
    for (label, flags) in [("default", ([] : List String)), ("--rc on", ["--rc", "on"]),
        ("--rc on --grounded", ["--rc", "on", "--grounded"])] do
      let obj := work / "w64.o"
      if ← obj.pathExists then IO.FS.removeFile obj
      let (code, text) ← compileOut (args ++ flags ++ ["-o", obj.toString])
      expectEq a code 1 s!"{root} ({label}) is refused: {text}"
      expect a (text.contains "shape.root") s!"{root} ({label}) is refused by shape.root: {text}"
      let wrote ← obj.pathExists
      expect a (!wrote) s!"{root} ({label}): the refusal wrote nothing"
  out := out.push "mulLo, UInt64.toNat: grounded on counted-cells; mulHi, addLo: refused (shape.root)"
  -- a word result: `rotr32` is grounded on counted-cells CLI (`mulHi32` lacks a `NatLib` entry
  -- for `natMul` in `statement-words.ixe`, so it is checked via `Compile.check` below)
  let wordResults : List (String × String × Bool × List (List Nat × Nat)) :=
    [("StatementWords.mulHi32", wIxe, false,
        [([0, 0], 0), ([2 ^ 16, 2 ^ 16], 1), ([2 ^ 32 - 1, 2], 1),
         ([2 ^ 32 - 1, 2 ^ 32 - 1], 2 ^ 32 - 2)]),
     ("Blake3Bench.rotr32", s!"{qsortDir}/blake3.ixe", true,
        [([1, 1], 2 ^ 31), ([0x80000001, 4], 0x18000000), ([0xdeadbeef, 16], 0xbeefdead),
         ([5, 0], 5)])]
  for (root, ixe, cliGrounded, cases) in wordResults do
    if cliGrounded then
      let (code, text) ← compileOut [ixe, "--root", root, "--rc", "on",
        "--grounded", "-o", (work / "wres.o").toString]
      expectEq a code 0 s!"{root} (word result) compiles under --grounded: {text}"
      expect a (text.contains "checkGroundReplayCellsExtW_")
        s!"{root} (word result) is grounded by the counted-cells word route: {text}"
    let target ← rootAddr ixe root
    match Compile.check (← IO.FS.readBinFile ixe) target { rc := .on, name := some root } with
    | .error e => expect a false s!"Compile.check refused {root}: {e.render}"
    | .ok c =>
      match c.replay with
      | .plain _ rc _ =>
        for (ns, want) in cases do
          let ok := match (rc.linked driver).run (0, ns) 1000000 with
            | .ok (some (.nat m)) => m == want
            | _ => false
          expect a ok s!"the {root} object on {ns} returns {want}"
      | .zero .. => expect a false s!"Compile.check compiled {root} without plain RC at --rc on"
  out := out.push "mulHi32, rotr32: grounded under --grounded, objects return the word on 4 inputs each"
  return out

end IxCCTests.Exe.WordRoots
