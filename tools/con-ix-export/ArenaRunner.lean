import IxCK.ConIx.ABI

/-!
# Lean-Compiled `con-ix` Arena Compliance Runner (`tools/con-ix-export/ArenaRunner.lean`)

Calls the exact 7-root `IxCK.ConIx.ABI` interface directly on:
* `lean4export` `3.1.0` / `3.2.0` NDJSON files or `stdin` (`-`)
* `.olean` `v1`–`v4` single files or multi-file `"OLPK"` packed bundles
* `.ixe` v6 (`[0xE9, 0x00, 0x00, 0x06]`) containers
* `CFK1` chunks

Exits with exact Lean Kernel Arena codes:
* `0` = ACCEPT
* `1` = REJECT
* `2` = DECLINE
* `64` = CLI / usage error
* `80` = I/O error

Build (standalone against `IxCK` without modifying `lakefile.lean`):
```
lake -d IxCK build IxCK.ConIx
(cd IxCK && lake env lean -c "$OUT/ArenaRunner.c" ../tools/con-ix-export/ArenaRunner.lean)
(cd IxCK && lake env leanc -O3 "$OUT/ArenaRunner.c" -o "$OUT/arena-runner")
```

Usage:
```
arena-runner [--ixe|--export|--olean] <path|-> [path2 ...] [-j N] [--batch B] [--fuel F] [--tasks T] [--stats]
arena-runner --selftest [caseId]
```
-/

set_option autoImplicit false

open Ix.ConIx

namespace ConIxArenaRunner

private def usageText : String :=
  "con-ix (ArenaRunner): usage: arena-runner [--ixe|--export|--olean] <path|-> [path2 ...] [-j N] [--batch B] [--fuel F] [--tasks T] [--stats]\n" ++
  "                             arena-runner --selftest [caseId]\n"

private inductive ModeReq where
  | auto
  | ixe
  | ndjson
  | olean
  deriving BEq, DecidableEq

private structure Config where
  mode     : ModeReq := .auto
  paths    : Array String := #[]
  threads  : Nat := 1
  batch    : Nat := 32
  fuel     : Nat := 100000
  maxTasks : Nat := 0
  stats    : Bool := false
  selftest : Option Nat := none

private def parseNatArg (s : String) : Option Nat :=
  s.toNat?

private def parseArgs : List String → Config → Except String Config
  | [], cfg => .ok cfg
  | "-h" :: _, _ | "--help" :: _, _ => .error usageText
  | "--ixe" :: rest, cfg => parseArgs rest { cfg with mode := .ixe }
  | "--export" :: rest, cfg => parseArgs rest { cfg with mode := .ndjson }
  | "--olean" :: rest, cfg => parseArgs rest { cfg with mode := .olean }
  | "--stats" :: rest, cfg => parseArgs rest { cfg with stats := true }
  | "--selftest" :: [], cfg => .ok { cfg with selftest := some 0 }
  | "--selftest" :: v :: rest, cfg =>
    match parseNatArg v with
    | some n => parseArgs rest { cfg with selftest := some n }
    | none => parseArgs (v :: rest) { cfg with selftest := some 0 }
  | "-j" :: v :: rest, cfg | "--threads" :: v :: rest, cfg =>
    match parseNatArg v with
    | some n =>
      if n == 0 then .error "con-ix: thread count must be >= 1\n"
      else parseArgs rest { cfg with threads := n }
    | none => .error s!"con-ix: invalid thread count '{v}'\n"
  | "--batch" :: v :: rest, cfg =>
    match parseNatArg v with
    | some n =>
      if n == 0 then .error "con-ix: batch size must be >= 1\n"
      else parseArgs rest { cfg with batch := n }
    | none => .error s!"con-ix: invalid batch size '{v}'\n"
  | "--fuel" :: v :: rest, cfg =>
    match parseNatArg v with
    | some n => parseArgs rest { cfg with fuel := n }
    | none => .error s!"con-ix: invalid fuel '{v}'\n"
  | "--tasks" :: v :: rest, cfg =>
    match parseNatArg v with
    | some n => parseArgs rest { cfg with maxTasks := n }
    | none => .error s!"con-ix: invalid tasks '{v}'\n"
  | "-" :: rest, cfg => parseArgs rest { cfg with paths := cfg.paths.push "-" }
  | arg :: rest, cfg =>
    if arg.startsWith "-" then
      .error s!"con-ix: unknown option '{arg}'\n{usageText}"
    else
      parseArgs rest { cfg with paths := cfg.paths.push arg }

/-- Pack raw `ByteArray` into little-endian `Array UInt32`, matching `IxckShell`'s
flat `sharedInputBase` word array layout (final partial word zero-padded). -/
private def byteArrayToWords (bs : ByteArray) : Array UInt32 := Id.run do
  let n := bs.size
  let nWords := (n + 3) / 4
  let mut out := Array.emptyWithCapacity nWords
  let mut i := 0
  while i < n do
    let b0 := (bs.get! i).toUInt32
    let b1 := if i + 1 < n then (bs.get! (i + 1)).toUInt32 <<< 8 else 0
    let b2 := if i + 2 < n then (bs.get! (i + 2)).toUInt32 <<< 16 else 0
    let b3 := if i + 3 < n then (bs.get! (i + 3)).toUInt32 <<< 24 else 0
    out := out.push (b0 ||| b1 ||| b2 ||| b3)
    i := i + 4
  return out

private def pushU32LE (buf : ByteArray) (v : UInt32) : ByteArray :=
  (((buf.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8).push
    ((v >>> 16) &&& 0xFF).toUInt8).push ((v >>> 24) &&& 0xFF).toUInt8

private def pushU64LE (buf : ByteArray) (v : UInt64) : ByteArray :=
  pushU32LE (pushU32LE buf (v &&& 0xFFFFFFFF).toUInt32) ((v >>> 32) &&& 0xFFFFFFFF).toUInt32

private def padTo64 (buf : ByteArray) : ByteArray := Id.run do
  let r := buf.size % 64
  if r == 0 then return buf
  let mut out := buf
  for _ in [0 : 64 - r] do
    out := out.push 0
  return out

/-- Pack multiple `.olean` blobs into the 64 B-aligned `"OLPK"` container format
expected by `Ix.ConIx.parseOleanRegionSet`. -/
private def packOleanFiles (blobs : Array ByteArray) : ByteArray := Id.run do
  let hdrRaw := 8 + blobs.size * 16
  let hdrPad := (hdrRaw + 63) / 64 * 64
  let mut total := hdrPad
  let mut offs : Array Nat := Array.emptyWithCapacity blobs.size
  for b in blobs do
    offs := offs.push total
    total := total + ((b.size + 63) / 64 * 64)
  let mut out := ByteArray.emptyWithCapacity total
  out := pushU32LE out oleanPackMagicLE
  out := pushU32LE out (UInt32.ofNat blobs.size)
  for i in [0 : blobs.size] do
    out := pushU64LE out (UInt64.ofNat offs[i]!)
    out := pushU64LE out (UInt64.ofNat blobs[i]!.size)
  out := padTo64 out
  for b in blobs do
    out := out ++ b
    out := padTo64 out
  return out

private def readStdinAll : IO ByteArray := do
  let stdin ← IO.getStdin
  let mut acc := ByteArray.empty
  repeat do
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    acc := acc ++ chunk
  return acc

private def readInput (cfg : Config) : IO (Except String ByteArray) := do
  if cfg.paths.isEmpty then
    return .error usageText
  if cfg.mode == .olean && cfg.paths.size > 1 then
    let mut blobs := Array.emptyWithCapacity cfg.paths.size
    for p in cfg.paths do
      try
        let bs ← IO.FS.readBinFile p
        blobs := blobs.push bs
      catch e =>
        return .error s!"con-ix: failed to read '{p}': {e}\n"
    return .ok (packOleanFiles blobs)
  else if cfg.paths.size > 1 then
    return .error "con-ix: multiple input paths are only supported with --olean\n"
  else
    let p := cfg.paths[0]!
    if p == "-" then
      try
        return .ok (← readStdinAll)
      catch e =>
        return .error s!"con-ix: failed to read stdin: {e}\n"
    else
      try
        return .ok (← IO.FS.readBinFile p)
      catch e =>
        return .error s!"con-ix: failed to read '{p}': {e}\n"

private def modeName (m : UInt32) : String :=
  if m == modeCfk1 then "cfk1"
  else if m == modeIxeV6 then "ixe-v6"
  else if m == modeExport then "export"
  else if m == modeOlean then "olean"
  else "empty"

private def modeMatches (req : ModeReq) (actual : UInt32) : Bool :=
  match req with
  | .auto   => true
  | .ixe    => actual == modeIxeV6 || actual == modeCfk1
  | .ndjson => actual == modeExport
  | .olean  => actual == modeOlean

private def runSelfTest (caseId : Nat) : IO UInt32 := do
  if caseId == 0 then
    let mut allOk := true
    let cases : Array (Nat × Nat × String) := #[
      (1, 0, "adversarial_cfk1_prop_in_prop"),
      (2, 1, "corrupt_magic_reject"),
      (11, 1, "order_radix_scheduler"),
      (12, 1, "ingress_ixev6_roletable_bignat"),
      (13, 1, "ingress_export_31_32_fallback_decline_spoof"),
      (14, 1, "ingress_olean_v2_v4_olpk"),
      (15, 1, "fallback_to_ixck_native"),
      (16, 1, "abi_cfk1_7root"),
      (17, 1, "abi_cached_reuse"),
      (18, 1, "track1_core_guard")
    ]
    for (cid, expect, label) in cases do
      let got := conix_self_test cid
      let ok := got == expect
      if !ok then allOk := false
      IO.println s!"selftest {cid} ({label}): got={got} expect={expect} {if ok then "PASS" else "FAIL"}"
    let overall := conix_self_test 0
    IO.println s!"selftest 0 (overall): got={overall} expect=1 {if overall == 1 then "PASS" else "FAIL"}"
    return if allOk && overall == 1 then 0 else 1
  else
    let got := conix_self_test caseId
    let expect := if caseId == 1 then 0 else 1
    IO.println s!"selftest {caseId}: got={got} expect={expect} {if got == expect then "PASS" else "FAIL"}"
    return if got == expect then 0 else 1

private def checkBatchedLoop (env : ConIxPhaseAEnv) (total batch fuel : Nat) :
    Nat → Nat → Nat → ConIxWorkerCache → Nat × Nat × Option Nat
  | 0, _, checked, _ =>
    if checked == total then (0, checked, none) else (1, checked, some checked)
  | rem + 1, lo, checked, cache =>
    if lo >= total then
      if checked == total then (0, checked, none) else (1, checked, some checked)
    else
      let hi := min total (lo + batch)
      let ⟨resVal, nextCache⟩ := conix_check_batch_cached env cache lo hi fuel
      if resVal >= conixCheckErrBit then
        (1, checked, some (resVal - conixCheckErrBit))
      else if resVal >= conixDeclineBit then
        (2, checked, some (resVal - conixDeclineBit))
      else
        checkBatchedLoop env total batch fuel rem hi (checked + resVal) nextCache

private def checkBatched (env : ConIxPhaseAEnv) (total batch fuel : Nat) :
    Nat × Nat × Option Nat :=
  let isSmall := if total <= 256 then 1 else 0
  let cache := conix_worker_cache_empty isSmall
  let step := max 1 batch
  checkBatchedLoop env total step fuel (total / step + 2) 0 0 cache

def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args {} with
    | .ok c => pure c
    | .error msg =>
      IO.eprint msg
      return 64
  if let some cid := cfg.selftest then
    return ← runSelfTest cid

  let t0 ← IO.monoNanosNow
  let bs ← match ← readInput cfg with
    | .ok b => pure b
    | .error msg =>
      IO.eprint msg
      return 80

  let capHint := min 1048576 (max 128 (bs.size / 128))
  let words := byteArrayToWords bs
  let env0 := conix_env_empty capHint
  let env := conix_env_add_batch env0 words bs.size
  let t1 ← IO.monoNanosNow

  let tc := conix_env_task_count env
  if env.failed || tc >= conixDeclineBit then
    let code : UInt32 :=
      if env.declined || (tc >= conixDeclineBit && tc < conixCheckErrBit) then 2 else 1
    let verdict := if code == 2 then "DECLINE" else "REJECT"
    if cfg.stats then
      let phaseAMs := (t1 - t0) / 1000000
      IO.eprintln s!"verdict={verdict} exit={code} stage=phaseA mode={modeName env.mode} bytes={bs.size} tasks=0 checked=0 phaseA_ms={phaseAMs} phaseB_ms=0 total_ms={phaseAMs}"
    return code

  if !modeMatches cfg.mode env.mode then
    if cfg.stats then
      let phaseAMs := (t1 - t0) / 1000000
      IO.eprintln s!"verdict=REJECT exit=1 stage=modeMismatch mode={modeName env.mode} bytes={bs.size} tasks={tc} checked=0 phaseA_ms={phaseAMs} phaseB_ms=0 total_ms={phaseAMs}"
    return 1

  let target := if cfg.maxTasks > 0 && cfg.maxTasks < tc then cfg.maxTasks else tc
  let (code, checked, failIdx) := checkBatched env target cfg.batch cfg.fuel
  let t2 ← IO.monoNanosNow
  if cfg.stats then
    let verdict := if code == 0 then "ACCEPT" else if code == 2 then "DECLINE" else "REJECT"
    let phaseAMs := (t1 - t0) / 1000000
    let phaseBMs := (t2 - t1) / 1000000
    let totalMs := (t2 - t0) / 1000000
    let failStr := match failIdx with | some i => toString i | none => "-"
    IO.eprintln s!"verdict={verdict} exit={code} stage=phaseB mode={modeName env.mode} bytes={bs.size} tasks={target} checked={checked} failed_idx={failStr} phaseA_ms={phaseAMs} phaseB_ms={phaseBMs} total_ms={totalMs}"
  return UInt32.ofNat code

end ConIxArenaRunner

def main (args : List String) : IO UInt32 :=
  ConIxArenaRunner.main args
