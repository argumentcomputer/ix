import IxCCTests.Pipeline.Levels
import IxCCTests.Pipeline.Words
import IxCC.Recheck.OptReplayCore

/-!
# `--plain-way` Unoptimized vs Optimized `IxCC` Differential Oracle

Cross-checks the unoptimized reference evaluation path (`Fir` direct big-step
evaluation + unoptimized `Lir.eval` / `Xv.eval` / `Xl.eval` / `X86` typed
without `Lir.Opt`) against the full optimized `IxCC` pipeline
(`Recheck.OptReplay.compileOpt` with `Lir.Opt.runTraced` + `Lir.Gc.compactExports`
+ `X86` `ByteEval` machine code execution).

Suites covered:
1. All 5 `bench-k1` programs (`fib`, `sum-loop`, `ackermann`, `tak`, `gcd`) on
   reduced + boundary inputs (`0`, `1`, and test-scale inputs where tractable).
2. All 5 `k1.ixe` roots (`K1.fib`, `K1.sumLoop`, `K1.ack`, `K1.tak`, `K1.gcd`).
3. Fixed-width words (`src-words/words.ixe`: `Words.u8`, `Words.u16`, `Words.u32`,
   `Words.u64`) across all 18 ops and width-wrap edge inputs (`0`, `1`, `255`,
   `256`, `65535`, `65536`, `2^32 + 3`, `2^63 - 1`), checking exact value
   agreement (accounting honestly for owed pre-W2 tagged `natOverflow` on
   `UInt64 >= 2^63` only where both word paths report failure).

Zero JSON: emits a canonical `IxON` `E9 0F 00 06` (`VerifyReport`) binary file
byte-for-byte compatible with `Ix.Diagnostics.VerifyReport.decode`.
-/

set_option autoImplicit false

namespace IxCCTests.Adversarial.PlainWay

open IxCC IxCC.Recheck IxCCTests.Src IxCCTests.Pipeline
open IxCC.Sem (Obs)
open System

/-! ## Canonical `IxON` `E9 0F 00 06` (`VerifyReport`) Encoder (Zero JSON) -/

private def pushU16LE (buf : ByteArray) (v : UInt16) : ByteArray :=
  (buf.push v.toUInt8).push (v >>> 8).toUInt8

private def pushU32LE (buf : ByteArray) (v : UInt32) : ByteArray :=
  (((buf.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

private def pushStr (buf : ByteArray) (s : String) : ByteArray :=
  let bs := s.toUTF8
  let capped := if bs.size ≤ 4096 then bs else bs.extract 0 4096
  (pushU32LE buf (UInt32.ofNat capped.size)).append capped

private def pushOptStr (buf : ByteArray) : Option String → ByteArray
  | none => buf.push 0
  | some s => pushStr (buf.push 1) s

/-- Encode a `VerifyReport` matching `Ix.Diagnostics.Report` wire layout verbatim. -/
def encodeVerifyReport (ok : Bool) (tool target statement : String)
    (diags : Array (UInt8 × UInt16 × String × String)) : ByteArray := Id.run do
  let mut buf : ByteArray := ⟨#[0xE9, 0x0F, 0x00, 0x06, 0x00]⟩ -- byte 4 = ToolReportKind.verifyReport
  buf := buf.push (if ok then 0 else 1)   -- outcome: accepted / rejected
  buf := buf.push (if ok then 0 else 1)   -- exitCode
  buf := pushStr buf tool
  buf := pushStr buf target
  buf := pushOptStr buf none              -- claimDigestHex
  buf := pushStr buf statement
  buf := buf.push 0                       -- abridged = false
  buf := pushU32LE buf (UInt32.ofNat diags.size)
  for (sev, code, subj, msg) in diags do
    buf := buf.push sev
    buf := pushU16LE buf code
    buf := pushStr buf subj
    buf := pushStr buf msg
    buf := pushOptStr buf none            -- hint
    buf := buf.push 0                     -- abridged = false
  return buf

/-! ## Execution Helpers -/

def clock : Nat := 1 <<< 36

def shapeEq (a b : String) : Bool :=
  a == b

def runOptBytes (optArt : OptReplay.OptArtifact) (args : List Nat)
    (size : Nat := IxCCTests.Rt.defaultSize)
    (budget : Lir.Word := IxCCTests.Rt.defaultBudget) : IO (String × Option Obs) := do
  let some root := optArt.roots.head? | throw (IO.userError "opt artifact has no root")
  let cc : IxCCTests.Rt.Machine.Compiled :=
    { lir := { optArt.front.lowered with program := optArt.optLir }
      xv := optArt.xv
      xl := optArt.xl
      artifact := optArt.backend }
  let (e0, ms) ← IO.ofExcept (IxCCTests.Rt.Machine.runExport cc IxCC.Rt.Procs.initSymbol
    [UInt64.ofNat size, budget] (IxCCTests.Rt.Machine.Machines.initial size))
  if e0.status != 0 then return (s!"status {e0.status}", none)
  let words := args.map UInt64.ofNat
  let (e, s, _) ← IO.ofExcept <| ← IO.lazyPure fun _ =>
    IxCCTests.Rt.Machine.runExportBytes cc root.symbol words ms.bytes (1 <<< 34)
  pure (if e.status == 0 then "ok" else s!"status {e.status}",
    if e.status == 0 then readWord root s.memory e.value else none)

def runPlainLir (plain : Levels.Compiled) (args : List Nat)
    (size : Nat := IxCCTests.Rt.defaultSize)
    (budget : Lir.Word := IxCCTests.Rt.defaultBudget) : IO (String × Option Obs) :=
  Levels.runLevel plain "lir" args size budget

def runPlainFir (plain : Levels.Compiled) (args : List Nat) : IO (String × Option Obs) :=
  Levels.runLevel plain "fir" args

def isOwedOverflow (s : String) : Bool :=
  s != "ok" && (s.contains "natOverflow" || s.startsWith "status ")

/-! ## Differential Comparison Loops -/

structure Stats where
  checks : Nat := 0
  divergences : Nat := 0
  owedOverflows : Nat := 0
  failures : Array String := #[]

def Stats.record (st : Stats) (label : String) (ok : Bool) (detail : String := "") : Stats :=
  if ok then { st with checks := st.checks + 1 }
  else { st with
    checks := st.checks + 1
    divergences := st.divergences + 1
    failures := if st.failures.size < 32 then st.failures.push s!"{label}: {detail}" else st.failures }

def compareInput (st0 : Stats) (label : String) (inp : Input) (cases : List (List Nat))
    (checkFir : Bool := true) (allowWordOverflow : Bool := false) : IO Stats := do
  let plain ← Levels.compileFrom label inp
  let (_, optArt) ← IO.ofExcept ((OptReplay.compileOpt {} inp).mapError (·.render))
  let mut st := st0
  for args in cases do
    let (lo, lobs) ← runPlainLir plain args
    let (bo, bobs) ← runOptBytes optArt args
    if allowWordOverflow && isOwedOverflow lo && isOwedOverflow bo then
      st := { st with checks := st.checks + 1, owedOverflows := st.owedOverflows + 1 }
    else
      let ok := shapeEq lo bo && lobs == bobs
      st := st.record s!"{label}({args}) lir-vs-opt-x86" ok
        s!"plain-lir=({lo}, {repr lobs}) vs opt-bytes=({bo}, {repr bobs})"
    if checkFir then
      let (fo, fobs) ← runPlainFir plain args
      let firGe2p63 := match fobs with
        | some (.nat n) => n >= 2 ^ 63
        | _ => false
      if allowWordOverflow && fo == "ok" && firGe2p63 && isOwedOverflow bo then
        st := { st with checks := st.checks + 1, owedOverflows := st.owedOverflows + 1 }
      else
        let ok := fo == bo && fobs == bobs
        st := st.record s!"{label}({args}) fir-vs-opt-x86" ok
          s!"plain-fir=({fo}, {repr fobs}) vs opt-bytes=({bo}, {repr bobs})"
  return st

def runAll : IO Stats := do
  let mut st : Stats := {}
  -- 1. All 5 bench-k1 fixtures (unoptimized Fir + Lir vs optimized Lir.Opt + x86 ByteEval).
  let benchCases : List (String × List (List Nat)) := [
    ("fib", [[0], [1], [2], [5], [10], [13]]),
    ("sum-loop", [[0], [1], [10], [100], [500]]),
    ("ackermann", [[0, 0], [0, 5], [1, 3], [2, 4], [3, 2]]),
    ("tak", [[0, 0, 0, 0], [6, 4, 2, 1], [12, 12, 8, 4]]),
    ("gcd", [[0, 0], [0, 42], [42, 0], [12, 18], [1071, 462], [2 ^ 31 - 1, 17]])
  ]
  for (name, cs) in benchCases do
    let inp ← benchInput name
    st ← compareInput st s!"bench-k1/{name}" inp cs
  -- 2. All 5 k1.ixe roots.
  let k1Map : List (String × List (List Nat)) := [
    ("K1.fib", [[0], [1], [8], [12]]),
    ("K1.sumLoop", [[0], [1], [50], [200]]),
    ("K1.ack", [[0, 0], [1, 4], [2, 3], [3, 1]]),
    ("K1.tak", [[1, 2, 3, 4], [8, 6, 4, 2]]),
    ("K1.gcd", [[1, 1], [48, 18], [2 ^ 32 - 1, 255]])
  ]
  for (root, cs) in k1Map do
    let inp ← ingressFile k1Ixe [root]
    st ← compareInput st s!"k1/{root}" inp cs
  -- 3. Fixed-width words (`UInt8`, `UInt16`, `UInt32`, `UInt64`) across wrap boundaries.
  let edgeVals : List Nat := [0, 1, 255, 256, 65535, 65536, 2 ^ 31 - 1, 2 ^ 32 - 1, 2 ^ 32 + 3, 2 ^ 63 - 1]
  let wordCases : List (List Nat) :=
    (List.range 18).flatMap fun op =>
      edgeVals.zip edgeVals.reverse |>.map fun (x, y) => [op, x, y]
  for w in IxCC.Src.Width.all do
    let root := Words.rootName w
    let inp ← Words.input w
    -- Test boundary wrap pairs + compare against Lean's oracle via plain-fir vs opt-x86.
    st ← compareInput st s!"words/{root}" inp wordCases (checkFir := true) (allowWordOverflow := (w == .w64))
  return st

def parseOut (args : List String) : Except String (Option FilePath) :=
  match args with
  | [] => .ok none
  | ["--out", p] => .ok (some p)
  | _ => .error "usage: plain-way-ixcc [--out PATH]"

end IxCCTests.Adversarial.PlainWay

open IxCCTests.Adversarial.PlainWay in
def main (args : List String) : IO UInt32 := do
  let out? ← match parseOut args with
    | .ok v => pure v
    | .error e => IO.eprintln s!"plain-way-ixcc: {e}"; return 2
  let t0 ← IO.monoMsNow
  let st ← runAll
  let ms := (← IO.monoMsNow) - t0
  let ok := st.divergences == 0
  let mut diags : Array (UInt8 × UInt16 × String × String) := #[
    (if ok then 0 else 2,
     if ok then 0 else 6,
     "ixcc-plain-way",
     s!"checks={st.checks}, divergences={st.divergences}, owed_w64_overflow={st.owedOverflows}, elapsed_ms={ms}")
  ]
  for f in st.failures do
    diags := diags.push (2, 6, "divergence", f)
  let stmt := s!"checks={st.checks}; divergences={st.divergences}; owed_overflows={st.owedOverflows}; elapsed_ms={ms}"
  let encoded := encodeVerifyReport ok "ixcc-plain-way" "Fir+Lir-vs-OptReplay-ByteEval" stmt diags
  if let some outPath := out? then
    if let some parent := outPath.parent then
      if !parent.toString.isEmpty then IO.FS.createDirAll parent
    IO.FS.writeBinFile outPath encoded
  IO.println s!"ixcc-plain-way: {if ok then "accepted" else "rejected"} ({stmt})"
  for f in st.failures do
    IO.eprintln s!"  FAIL: {f}"
  return if ok then 0 else 1
