import IxCK.ConIx.ABI
import Std.Sync.Mutex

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

/-- Pack `bs[off .. off + len)` into little-endian `Array UInt32`, matching `IxckShell`'s
flat `sharedInputBase` word array layout (final partial word zero-padded). -/
private def byteArraySliceToWords (bs : ByteArray) (off len : Nat) : Array UInt32 := Id.run do
  let nWords := (len + 3) / 4
  let mut out := Array.emptyWithCapacity nWords
  let mut i := 0
  while i < len do
    let p := off + i
    let b0 := (bs.get! p).toUInt32
    let b1 := if i + 1 < len then (bs.get! (p + 1)).toUInt32 <<< 8 else 0
    let b2 := if i + 2 < len then (bs.get! (p + 2)).toUInt32 <<< 16 else 0
    let b3 := if i + 3 < len then (bs.get! (p + 3)).toUInt32 <<< 24 else 0
    out := out.push (b0 ||| b1 ||| b2 ||| b3)
    i := i + 4
  return out

private def readU32LE (bs : ByteArray) (off : Nat) : UInt32 :=
  if off + 4 <= bs.size then
    (bs.get! off).toUInt32 |||
    ((bs.get! (off + 1)).toUInt32 <<< 8) |||
    ((bs.get! (off + 2)).toUInt32 <<< 16) |||
    ((bs.get! (off + 3)).toUInt32 <<< 24)
  else 0

private def readU64LE (bs : ByteArray) (off : Nat) : UInt64 :=
  if off + 8 <= bs.size then
    (readU32LE bs off).toUInt64 ||| ((readU32LE bs (off + 4)).toUInt64 <<< 32)
  else 0

private def cfkaMagicLE : UInt32 := 0x414B4643
private def cfkcMagicLE : UInt32 := 0x434B4643

/-- Ingest `bs` into `ConIxPhaseAEnv`, transparently unwrapping `"CFKA"` (80 B header)
and multi-chunk `"CFKC"` framing into repeated `conix_env_add_batch` calls, or passing
any single-buffer payload (`.ixe` v6, `.olean`/`OLPK`, `CFK1`, NDJSON) directly. -/
private def ingestBytes (bs : ByteArray) : ConIxPhaseAEnv := Id.run do
  let capHint := min 1048576 (max 128 (bs.size / 128))
  let env0 := conix_env_empty capHint
  let (payOff, payLen) :=
    if bs.size >= 80 && readU32LE bs 0 == cfkaMagicLE then
      let flags := readU32LE bs 4
      let plen := (readU64LE bs 8).toNat
      if flags == 1 && 80 + plen == bs.size then (80, plen) else (0, bs.size)
    else (0, bs.size)
  if payLen >= 8 && readU32LE bs payOff == cfkcMagicLE then
    let nChunks := (readU32LE bs (payOff + 4)).toNat
    let payEnd := payOff + payLen
    let mut cur := payOff + 8
    let mut env := env0
    for _ in [0 : nChunks] do
      if cur + 4 > payEnd then
        return { env with failed := true }
      let clen := (readU32LE bs cur).toNat
      cur := cur + 4
      if clen < 12 || clen % 4 != 0 || cur + clen > payEnd then
        return { env with failed := true }
      let words := byteArraySliceToWords bs cur clen
      env := conix_env_add_batch env words clen
      if env.failed then return env
      cur := cur + clen
    return env
  else
    let words := byteArraySliceToWords bs payOff payLen
    return conix_env_add_batch env0 words payLen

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

private def checkBatchedParallel (env : ConIxPhaseAEnv) (total threads batch fuel : Nat) :
    IO (Nat × Nat × Option Nat) := do
  if threads <= 1 || total <= batch then
    return checkBatched env total batch fuel
  let nWorkers := min threads ((total + batch - 1) / batch)
  let step := max 1 batch
  let isSmall := if total <= 256 then 1 else 0
  let cursor ← Std.Mutex.new (0 : Nat)
  let stopFlag ← Std.Mutex.new (0 : Nat) -- 0 = ok, 1 = reject, 2 = decline
  let mut tasks : Array (Task (Except IO.Error (Nat × Nat × Option Nat))) :=
    Array.emptyWithCapacity nWorkers
  for _ in [0 : nWorkers] do
    let t ← IO.asTask (prio := .dedicated) do
      let mut cache := conix_worker_cache_empty isSmall
      let mut checked : Nat := 0
      let mut myCode : Nat := 0
      let mut myFail : Option Nat := none
      repeat do
        let st ← stopFlag.atomically get
        if st != 0 then break
        let lo ← cursor.atomically do
          let c ← get
          if c >= total then return total
          let next := min total (c + step)
          set next
          return c
        if lo >= total then break
        let hi := min total (lo + step)
        let ⟨resVal, nextCache⟩ := conix_check_batch_cached env cache lo hi fuel
        cache := nextCache
        if resVal >= conixCheckErrBit then
          myCode := 1
          myFail := some (resVal - conixCheckErrBit)
          stopFlag.atomically (set 1)
          break
        else if resVal >= conixDeclineBit then
          myCode := 2
          myFail := some (resVal - conixDeclineBit)
          stopFlag.atomically (set 2)
          break
        else
          checked := checked + resVal
      return (myCode, checked, myFail)
    tasks := tasks.push t
  let mut totalChecked : Nat := 0
  let mut worstCode : Nat := 0
  let mut firstFail : Option Nat := none
  for t in tasks do
    match ← IO.wait t with
    | .ok (c, ch, fi) =>
      totalChecked := totalChecked + ch
      if c == 1 || (c == 2 && worstCode == 0) then
        worstCode := c
        firstFail := fi
    | .error _ =>
      worstCode := 1
  if worstCode == 0 && totalChecked != total then
    return (1, totalChecked, some totalChecked)
  return (worstCode, totalChecked, firstFail)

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

  let env := ingestBytes bs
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
  let (code, checked, failIdx) ← checkBatchedParallel env target cfg.threads cfg.batch cfg.fuel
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
