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
def u64ToNatAddr : String := "b15266d22b62aabf5799e9008036bbfcca016b7fee6d5937300e133079471ed2"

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

/-- The address of `root` in a closure, read through its equations sidecar. -/
def rootAddr (ixe eqs : FilePath) (root : String) : IO Ixon.Address := do
  let bytes ← IO.FS.readBinFile ixe
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile eqs))
  let env ← IO.ofExcept (Ixon.V3.decodeAnonymousEnv bytes)
  let hints ← IO.ofExcept (Src.AutoHints.ofCompileEquationsJson env json [root])
  match Src.loadEnv {} env hints with
  | .ok l =>
    match l.program.roots.head? with
    | some (addr, _) => pure addr
    | none => throw (IO.userError s!"{root}: no root")
  | .error d => throw (IO.userError s!"{root}: refused ({d.code}: {d.message})")

def part (a : Assert) (_ : Options) (work : FilePath) : IO (Array String) := do
  let mut out : Array String := #[]
  let qIxe := s!"{qsortDir}/array-qsort.ixe"
  let qEqs := s!"{qsortDir}/array-qsort.equations.json"
  let wIxe := s!"{wordsDir}/statement-words.ixe"
  let wEqs := s!"{wordsDir}/statement-words.equations.json"
  -- grounded: `UInt32.toNat`, at the default level and under `--grounded`, with and without `--opt`
  for (label, flags) in [("default", ([] : List String)), ("--grounded", ["--grounded"]),
      ("--no-opt", ["--no-opt"]), ("--no-opt --grounded", ["--no-opt", "--grounded"])] do
    let obj := work / s!"u32tonat{flags.length}.o"
    let cert := work / s!"u32tonat{flags.length}.cert"
    let (code, text) ← compileOut ([qIxe, "--equations", qEqs, "--root", "UInt32.toNat",
      "--rc", "on", "-o", obj.toString, "--emit-cert", cert.toString] ++ flags)
    expectEq a code 0 s!"word root UInt32.toNat ({label}) compiles: {text}"
    expect a (text.contains "word arguments zero-extended to 64 bits")
      s!"word root UInt32.toNat ({label}) is grounded by the word route: {text}"
    if code == 0 then
      let (rText, rCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main ["check-cert", qIxe,
        "--equations", qEqs, "--root", "UInt32.toNat", "--cert", cert.toString])
      expectEq a rCode 0 s!"check-cert replays UInt32.toNat's certificate ({label}): {rText}"
  -- the object, in the x86 model: `UInt32.toNat n = n` on the 32-bit boundary values
  let target ← rootAddr qIxe qEqs "UInt32.toNat"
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
  -- refused by name: 64-bit word parameters or results, at the default level and `--grounded`
  let hostile : List (String × List String) :=
    [("StatementWords.mulLo", [wIxe, "--equations", wEqs, "--root", "StatementWords.mulLo"]),
     ("StatementWords.mulHi", [wIxe, "--equations", wEqs, "--root", "StatementWords.mulHi"]),
     ("StatementWords.addLo", [wIxe, "--equations", wEqs, "--root", "StatementWords.addLo"]),
     ("UInt64.toNat", [s!"{srcWordsDir}/words.ixe", "--root", s!"UInt64.toNat={u64ToNatAddr}",
       "--no-opt"])]
  for (root, args) in hostile do
    for (label, flags) in [("default", ([] : List String)), ("--rc on", ["--rc", "on"]),
        ("--rc on --grounded", ["--rc", "on", "--grounded"])] do
      let obj := work / "w64.o"
      if ← obj.pathExists then IO.FS.removeFile obj
      let (code, text) ← compileOut (args ++ flags ++ ["-o", obj.toString])
      expectEq a code 1 s!"{root} ({label}) is refused: {text}"
      expect a (text.contains "word.w64-root") s!"{root} ({label}) is refused by name: {text}"
      let wrote ← obj.pathExists
      expect a (!wrote) s!"{root} ({label}): the refusal wrote nothing"
  out := out.push "mulLo, mulHi, addLo, UInt64.toNat: refused by name (word.w64-root)"
  -- a word result: grounded by the word route, and the object returns the word
  let wordResults : List (String × String × String × List (List Nat × Nat)) :=
    [("StatementWords.mulHi32", wIxe, wEqs,
        [([0, 0], 0), ([2 ^ 16, 2 ^ 16], 1), ([2 ^ 32 - 1, 2], 1),
         ([2 ^ 32 - 1, 2 ^ 32 - 1], 2 ^ 32 - 2)]),
     ("Blake3Bench.rotr32", s!"{qsortDir}/blake3.ixe", s!"{qsortDir}/blake3.equations.json",
        [([1, 1], 2 ^ 31), ([0x80000001, 4], 0x18000000), ([0xdeadbeef, 16], 0xbeefdead),
         ([5, 0], 5)])]
  for (root, ixe, eqs, cases) in wordResults do
    let (code, text) ← compileOut [ixe, "--equations", eqs, "--root", root, "--rc", "on",
      "--grounded", "-o", (work / "wres.o").toString]
    expectEq a code 0 s!"{root} (word result) compiles under --grounded: {text}"
    expect a (text.contains "word arguments zero-extended to 64 bits")
      s!"{root} (word result) is grounded by the word route: {text}"
    let target ← rootAddr ixe eqs root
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
  -- `wordRouteDecision`: the named refusal is the verdict whatever the `Nat` routes decided
  let w64 : IxCC.Recheck.Err := { stage := .cert, code := IxCC.Cli.wordW64Code, message := "w" }
  for lvl in ([.grounded, .shaped, .replayOnly] : List X86.Exe.Cert.CertLevel) do
    for d in [(.ok (false, false, false, none) :
          Except IxCC.Recheck.Err (Bool × Bool × Bool × Option IxCC.SrcShape.Cert)),
        .ok (true, false, true, none),
        .error { stage := .cert, code := "shape.root", message := "n" }] do
      expect a (match IxCC.Cli.wordRouteDecision lvl (some (.error w64)) d with
          | .error e => e.code == IxCC.Cli.wordW64Code | .ok _ => false)
        "word route: word.w64-root is the verdict at every level"
  return out

end IxCCTests.Exe.WordRoots
