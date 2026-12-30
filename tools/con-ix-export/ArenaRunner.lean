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

-- Lean v4.37.1 requires a closed `Nonempty` witness for `unsafe Runtime.markPersistent`.
local instance {α : Type} : Nonempty (α → BaseIO α) := ⟨pure⟩

/-- Mark `x` and all objects reachable from it persistent (`m_rc = 0`) so parallel workers
avoid `lean_mark_mt` and atomic refcount contention. Must ONLY be called when `threads > 1`
so 1T keeps Lean's inline `m_rc > 0` fast path. -/
private def markPersistent {α : Type} (x : α) : IO Unit := do
  let _ ← (unsafe Runtime.markPersistent x : BaseIO α)
  pure ()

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

private theorem usize_toNat_add_of_lt (p q : USize) (h : p.toNat + q.toNat < USize.size) :
    (p + q).toNat = p.toNat + q.toNat := by
  rw [USize.toNat_add]
  exact Nat.mod_eq_of_lt h

private theorem usize_toNat_ofNat_lt (n : Nat) (h : n < USize.size) :
    (USize.ofNat n).toNat = n := by
  have h1 : (USize.ofNat n).toNat = n % USize.size := USize.toNat_ofNat'
  rw [h1]
  exact Nat.mod_eq_of_lt h

private theorem usize_1_toNat : (1 : USize).toNat = 1 := by simp
private theorem usize_2_toNat : (2 : USize).toNat = 2 := by simp
private theorem usize_3_toNat : (3 : USize).toNat = 3 := by simp
private theorem usize_4_toNat : (4 : USize).toNat = 4 := by simp

private def byteArraySliceToWordsLoop (bs : ByteArray) (endP : USize)
    (hEnd : endP.toNat ≤ bs.size) (p : USize) (hAlign : (endP.toNat - p.toNat) % 4 = 0)
    (out : Array UInt32) : Array UInt32 :=
  if h : p < endP then
    have _hlt : p.toNat < endP.toNat := h
    have _hSize : endP.toNat < USize.size := USize.toNat_lt_size endP
    have _hStep : p.toNat + 4 ≤ endP.toNat := by omega
    have h0 : p.toNat < bs.size := by omega
    have h1 : (p + 1).toNat < bs.size := by
      have := usize_toNat_add_of_lt p 1 (by rw [usize_1_toNat]; omega)
      rw [usize_1_toNat] at this; omega
    have h2 : (p + 2).toNat < bs.size := by
      have := usize_toNat_add_of_lt p 2 (by rw [usize_2_toNat]; omega)
      rw [usize_2_toNat] at this; omega
    have h3 : (p + 3).toNat < bs.size := by
      have := usize_toNat_add_of_lt p 3 (by rw [usize_3_toNat]; omega)
      rw [usize_3_toNat] at this; omega
    have _hp4 : (p + 4).toNat = p.toNat + 4 := by
      have := usize_toNat_add_of_lt p 4 (by rw [usize_4_toNat]; omega)
      rw [usize_4_toNat] at this; exact this
    let b0 := (bs.uget p h0).toUInt32
    let b1 := (bs.uget (p + 1) h1).toUInt32 <<< 8
    let b2 := (bs.uget (p + 2) h2).toUInt32 <<< 16
    let b3 := (bs.uget (p + 3) h3).toUInt32 <<< 24
    byteArraySliceToWordsLoop bs endP hEnd (p + 4) (by omega) (out.push (b0 ||| b1 ||| b2 ||| b3))
  else out
termination_by endP.toNat - p.toNat
decreasing_by
  omega

/-- Pack `bs[off .. off + len)` into little-endian `Array UInt32`, matching `IxckShell`'s
flat `sharedInputBase` word array layout (final partial word zero-padded). -/
private def byteArraySliceToWords (bs : ByteArray) (off len : Nat) : Array UInt32 :=
  let nWords := (len + 3) / 4
  let out0 := Array.emptyWithCapacity nWords
  if hBounds : off + len ≤ bs.size ∧ off + len < USize.size then
    let rem := len % 4
    let fullLen := len - rem
    let startP : USize := USize.ofNat off
    let endP : USize := USize.ofNat (off + fullLen)
    have _hStart : startP.toNat = off := usize_toNat_ofNat_lt off (by omega)
    have _hEndEq : endP.toNat = off + fullLen := usize_toNat_ofNat_lt (off + fullLen) (by omega)
    have hEnd : endP.toNat ≤ bs.size := by omega
    have hAlign : (endP.toNat - startP.toNat) % 4 = 0 := by omega
    let out1 := byteArraySliceToWordsLoop bs endP hEnd startP hAlign out0
    if _hRem : rem = 0 then
      out1
    else
      have h0 : endP.toNat < bs.size := by omega
      let b0 := (bs.uget endP h0).toUInt32
      let b1 :=
        if _h1 : 1 < rem then
          have hb1 : (endP + 1).toNat < bs.size := by
            have := usize_toNat_add_of_lt endP 1 (by rw [usize_1_toNat]; omega)
            rw [usize_1_toNat] at this; omega
          (bs.uget (endP + 1) hb1).toUInt32 <<< 8
        else 0
      let b2 :=
        if _h2 : 2 < rem then
          have hb2 : (endP + 2).toNat < bs.size := by
            have := usize_toNat_add_of_lt endP 2 (by rw [usize_2_toNat]; omega)
            rw [usize_2_toNat] at this; omega
          (bs.uget (endP + 2) hb2).toUInt32 <<< 16
        else 0
      out1.push (b0 ||| b1 ||| b2)
  else Id.run do
    let mut out := out0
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
any single-buffer payload (`.ixe` v6, `.olean`/`OLPK`, `CFK1`, NDJSON) directly.
When `"CFKC"` multi-chunk framing is detected with `threads > 1` and `nChunks > 1`,
validates all chunk headers fail-closed, decodes chunks in parallel via
`Ix.Kernel.nativeDecodeChunk` (marking each valid chunk's `lvls` and `hExprs` persistent
on its worker thread while leaving `tailWords` freeable), and installs decoded chunks
sequentially in exact order via `Ix.Kernel.nativeInstallDecodedChunk`. -/
private def ingestBytes (bs : ByteArray) (threads : Nat) : IO ConIxPhaseAEnv := do
  let capHint := min 1048576 (max 128 (bs.size / 128))
  let (payOff, payLen) :=
    if bs.size >= 80 && readU32LE bs 0 == cfkaMagicLE then
      let flags := readU32LE bs 4
      let plen := (readU64LE bs 8).toNat
      if flags == 1 && 80 + plen == bs.size then (80, plen) else (0, bs.size)
    else (0, bs.size)
  if payLen >= 8 && readU32LE bs payOff == cfkcMagicLE then
    let nChunks := (readU32LE bs (payOff + 4)).toNat
    let payEnd := payOff + payLen
    if threads <= 1 || nChunks <= 1 then
      let mut cur := payOff + 8
      let mut env := conix_env_empty capHint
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
      let mut cur := payOff + 8
      let maxPossible := (payEnd - cur) / 16
      if nChunks > maxPossible then
        return mkFailedConIxEnv false
      let mut spans : Array (Nat × Nat) := Array.emptyWithCapacity nChunks
      let mut totalChunkBytes : Nat := 0
      for _ in [0 : nChunks] do
        if cur + 4 > payEnd then
          return mkFailedConIxEnv false
        let clen := (readU32LE bs cur).toNat
        cur := cur + 4
        if clen < 12 || clen % 4 != 0 || cur + clen > payEnd then
          return mkFailedConIxEnv false
        spans := spans.push (cur, clen)
        totalChunkBytes := totalChunkBytes + clen
        cur := cur + clen
      let nWorkers := min threads nChunks
      let mut taskListRev : List (Task (Except IO.Error (Array Ix.Kernel.DecodedCfkChunk))) := []
      let mut startIdx := 0
      let mut accBytes := 0
      for w in [0 : nWorkers] do
        let endIdx ←
          if w + 1 == nWorkers then
            pure nChunks
          else do
            let target := (totalChunkBytes * (w + 1)) / nWorkers
            let maxEnd := nChunks - (nWorkers - 1 - w)
            let mut e := startIdx
            let mut b := accBytes
            while e < maxEnd && (e == startIdx || b < target) do
              b := b + spans[e]!.2
              e := e + 1
            accBytes := b
            pure e
        let sliceLo := startIdx
        let sliceHi := endIdx
        startIdx := endIdx
        let t ← IO.asTask (prio := .dedicated) do
          let mut out : Array Ix.Kernel.DecodedCfkChunk := Array.emptyWithCapacity (sliceHi - sliceLo)
          for idx in [sliceLo : sliceHi] do
            let (off, clen) := spans[idx]!
            let words := byteArraySliceToWords bs off clen
            let dec := Ix.Kernel.nativeDecodeChunk words clen
            if dec.ok then
              markPersistent dec.lvls
              markPersistent dec.hExprs
              out := out.push dec
            else
              out := out.push dec
              break
          return out
        taskListRev := t :: taskListRev
      let mut nEnv : Ix.Kernel.PhaseAEnv := Ix.Kernel.nativeEnvEmpty capHint
      let mut failed : Bool := false
      let mut remTasks := taskListRev.reverse
      while !remTasks.isEmpty do
        match remTasks with
        | [] => break
        | t :: rest =>
          remTasks := rest
          match ← IO.wait t with
          | .ok chunkArr =>
            if !failed && !nEnv.failed then
              for dec in chunkArr do
                nEnv := Ix.Kernel.nativeInstallDecodedChunk nEnv dec
                if nEnv.failed then break
          | .error _ =>
            failed := true
      if failed || nEnv.failed then
        return mkFailedConIxEnv false
      else
        return { mode        := modeCfk1
                 failed      := false
                 declined    := false
                 conixEnv    := default
                 nativeEnv   := nEnv
                 rawBytes    := #[]
                 streamMagic := 0
                 streamNext  := 0
                 streamTotal := 0
                 ixeRes      := none
                 exportRes   := none
                 oleanRes    := none }
  else
    let words := byteArraySliceToWords bs payOff payLen
    return conix_env_add_batch (conix_env_empty capHint) words payLen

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

/-- Classify a `CFK1` Phase-B task as heavy if it is an inductive block (`.indTask`)
or a `.valTask` whose combined saturating AST size `(tySize + valSize) >= 512`. -/
private def isHeavyCfkTask (t : Ix.Kernel.HDeclTask .anon) : Bool :=
  match t with
  | .indTask .. => true
  | .valTask _ _ _ _ _ _ _ _ _ _ _ _ tyH valH _ _ =>
    (Ix.Kernel.hMetaSizeRaw tyH.metaW).toNat + (Ix.Kernel.hMetaSizeRaw valH.metaW).toNat >= 512

/-- Target span size for normal `CFK1` tasks, shrinking monotonically toward the tail
to avoid end-of-phase load imbalance while keeping worker task indices ascending. -/
private def adaptiveChunkSize (pos total step : Nat) : Nat :=
  let pct := (pos * 100) / max 1 total
  if pct < 75 then step
  else if pct < 90 then max 1 (step / 2)
  else if pct < 97 then max 1 (step / 4)
  else if pct < 99 then min step (max 1 (min 4 (step / 8)))
  else 1

private def pushAdaptiveRun (spans : Array (Nat × Nat)) (runLo runHi total step : Nat) :
    Array (Nat × Nat) := Id.run do
  let mut acc := spans
  let mut p := runLo
  while p < runHi do
    let sz := adaptiveChunkSize p total step
    let q := min runHi (p + sz)
    acc := acc.push (p, q)
    p := q
  return acc

/-- Partition `0 .. total - 1` into two strictly ascending worklists:
1. `heavyIdxs`: heavy task indices claimed 1-by-1 first.
2. `normalSpans`: adaptive contiguous spans `[lo, hi)` of all remaining indices.
Every index in `0 .. total - 1` appears in either `heavyIdxs` or exactly one span of
`normalSpans`, preserving monotonic `CheckCache` prefix limits within each phase. -/
private def buildCfkWorklists (tasks : Array (Ix.Kernel.HDeclTask .anon))
    (total step : Nat) : Array Nat × Array (Nat × Nat) := Id.run do
  let mut heavyIdxs : Array Nat := Array.emptyWithCapacity (total / 16)
  let mut normalSpans : Array (Nat × Nat) := Array.emptyWithCapacity (total / max 1 step + 64)
  let mut inNormal := false
  let mut runLo : Nat := 0
  for i in [0 : total] do
    let isHeavy :=
      if h : i < tasks.size then isHeavyCfkTask tasks[i] else false
    if isHeavy then
      if inNormal then
        normalSpans := pushAdaptiveRun normalSpans runLo i total step
        inNormal := false
      heavyIdxs := heavyIdxs.push i
    else
      if !inNormal then
        runLo := i
        inNormal := true
  if inNormal then
    normalSpans := pushAdaptiveRun normalSpans runLo total total step
  return (heavyIdxs, normalSpans)

private def checkBatchedParallel (env : ConIxPhaseAEnv) (total threads batch fuel : Nat) :
    IO (Nat × Nat × Option Nat) := do
  if threads <= 1 || total <= batch then
    return checkBatched env total batch fuel
  let envRun :=
    if env.mode == modeCfk1 then
      { env with nativeEnv :=
        { env.nativeEnv with
          indTrie  := Ix.Kernel.KeyTrie.empty
          ev       := []
          indCache := Ix.Kernel.CheckCache.empty 8 8 8 8
          lc       := Ix.Kernel.LiftCache.empty 16
          uc       := Ix.Kernel.UnliftCache.empty 16 } }
    else env
  markPersistent envRun
  let step := max 1 batch
  let isSmall := if total <= 256 then 1 else 0
  let stopRef ← IO.mkRef (0 : Nat) -- 0 = ok, 1 = reject, 2 = decline
  let mut tasks : Array (Task (Except IO.Error (Nat × Nat × Option Nat))) := #[]
  if envRun.mode == modeCfk1 && total > 64 then
    let (heavyIdxs, normalSpans) := buildCfkWorklists envRun.nativeEnv.tasks total step
    let heavyCount := heavyIdxs.size
    let normalCount := normalSpans.size
    let nWorkers := max 1 (min threads (heavyCount + normalCount))
    let heavyCursor ← IO.mkRef (0 : Nat)
    let normalCursor ← IO.mkRef (0 : Nat)
    tasks := Array.emptyWithCapacity nWorkers
    for _ in [0 : nWorkers] do
      let t ← IO.asTask (prio := .dedicated) do
        let mut cache := conix_worker_cache_empty isSmall
        let mut checked : Nat := 0
        let mut myCode : Nat := 0
        let mut myFail : Option Nat := none
        if heavyCount > 0 then
          repeat do
            let st ← stopRef.get
            if st != 0 then break
            let hPos ← heavyCursor.modifyGet fun c =>
              if c >= heavyCount then (heavyCount, c) else (c, c + 1)
            if h : hPos < heavyIdxs.size then
              let idx := heavyIdxs[hPos]
              let ⟨resVal, nextCache⟩ := conix_check_batch_cached envRun cache idx (idx + 1) fuel
              cache := nextCache
              if resVal >= conixCheckErrBit then
                myCode := 1
                myFail := some (resVal - conixCheckErrBit)
                stopRef.set 1
                break
              else if resVal >= conixDeclineBit then
                myCode := 2
                myFail := some (resVal - conixDeclineBit)
                stopRef.set 2
                break
              else
                checked := checked + resVal
            else
              break
        if myCode == 0 && normalCount > 0 then
          repeat do
            let st ← stopRef.get
            if st != 0 then break
            let sPos ← normalCursor.modifyGet fun c =>
              if c >= normalCount then (normalCount, c) else (c, c + 1)
            if h : sPos < normalSpans.size then
              let (lo, hi) := normalSpans[sPos]
              let ⟨resVal, nextCache⟩ := conix_check_batch_cached envRun cache lo hi fuel
              cache := nextCache
              if resVal >= conixCheckErrBit then
                myCode := 1
                myFail := some (resVal - conixCheckErrBit)
                stopRef.set 1
                break
              else if resVal >= conixDeclineBit then
                myCode := 2
                myFail := some (resVal - conixDeclineBit)
                stopRef.set 2
                break
              else
                checked := checked + resVal
            else
              break
        return (myCode, checked, myFail)
      tasks := tasks.push t
  else
    let nWorkers := min threads ((total + step - 1) / step)
    let cursorRef ← IO.mkRef (0 : Nat)
    tasks := Array.emptyWithCapacity nWorkers
    for _ in [0 : nWorkers] do
      let t ← IO.asTask (prio := .dedicated) do
        let mut cache := conix_worker_cache_empty isSmall
        let mut checked : Nat := 0
        let mut myCode : Nat := 0
        let mut myFail : Option Nat := none
        repeat do
          let st ← stopRef.get
          if st != 0 then break
          let (lo, hi) ← cursorRef.modifyGet fun c =>
            if c >= total then ((total, total), c)
            else
              let rem := total - c
              let dynStep := min step (max 1 (rem / (nWorkers * 4)))
              let next := min total (c + dynStep)
              ((c, next), next)
          if lo >= total then break
          let ⟨resVal, nextCache⟩ := conix_check_batch_cached envRun cache lo hi fuel
          cache := nextCache
          if resVal >= conixCheckErrBit then
            myCode := 1
            myFail := some (resVal - conixCheckErrBit)
            stopRef.set 1
            break
          else if resVal >= conixDeclineBit then
            myCode := 2
            myFail := some (resVal - conixDeclineBit)
            stopRef.set 2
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
  let bsSize := bs.size

  let env ← ingestBytes bs cfg.threads
  let t1 ← IO.monoNanosNow

  let envMode := env.mode
  let tc := conix_env_task_count env
  if env.failed || tc >= conixDeclineBit then
    let code : UInt32 :=
      if env.declined || (tc >= conixDeclineBit && tc < conixCheckErrBit) then 2 else 1
    let verdict := if code == 2 then "DECLINE" else "REJECT"
    if cfg.stats then
      let phaseAMs := (t1 - t0) / 1000000
      IO.eprintln s!"verdict={verdict} exit={code} stage=phaseA mode={modeName envMode} bytes={bsSize} tasks=0 checked=0 phaseA_ms={phaseAMs} phaseB_ms=0 total_ms={phaseAMs}"
    return code

  if !modeMatches cfg.mode envMode then
    if cfg.stats then
      let phaseAMs := (t1 - t0) / 1000000
      IO.eprintln s!"verdict=REJECT exit=1 stage=modeMismatch mode={modeName envMode} bytes={bsSize} tasks={tc} checked=0 phaseA_ms={phaseAMs} phaseB_ms=0 total_ms={phaseAMs}"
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
    IO.eprintln s!"verdict={verdict} exit={code} stage=phaseB mode={modeName envMode} bytes={bsSize} tasks={target} checked={checked} failed_idx={failStr} phaseA_ms={phaseAMs} phaseB_ms={phaseBMs} total_ms={totalMs}"
  return UInt32.ofNat code

end ConIxArenaRunner

def main (args : List String) : IO UInt32 :=
  ConIxArenaRunner.main args
