import IxCK.ConIx.Ingress.NdjsonStream
import IxCK.ConIx.Ingress.Export

/-!
# Raw `.ndjson` Streaming & Parse-Only Benchmark Driver (`tools/con-ix-bench/NdjsonBench.lean`)

Measures raw `.ndjson` parse throughput (MB/s, ms) for:
* `--mode fast`   : wholesale `ndParseByteArray` (`NdjsonFast` + `NdjsonStream`)
* `--mode stream` : incremental `64 KiB` chunked `ndStreamFeedChunk` (`NdjsonStream`)
* `--mode stdin`  : incremental `64 KiB` stdin streaming (`-`) without buffering the full file!
* `--mode export` : `Ix.ConIx.loadExportBytes` (Phase-A parse + kernel Phase-A installation)
* `--mode export-stream` : incremental `64 KiB` `Ix.ConIx.feedExportChunkBytes` from file or stdin!
-/

set_option autoImplicit false

open Ix.ConIx
open Ix.ConIx.Ndjson

namespace NdjsonBench

private def runNdStreamHandle (h : IO.FS.Stream) (chunkSz : Nat) : IO (NdStreamState × Nat) := do
  let mut st := ndStreamInit
  let mut totalBytes : Nat := 0
  while true do
    let chunk ← h.read chunkSz.toUSize
    if chunk.size == 0 then break
    totalBytes := totalBytes + chunk.size
    st := ndStreamFeedChunk st chunk
    if st.status != ndOk then break
  return (ndStreamFinish st, totalBytes)

private def runExportStreamHandle (h : IO.FS.Stream) (chunkSz : Nat) : IO (ExportLoadState × Nat) := do
  let mut st := ExportLoadState.mkInit false false
  let mut carry : Array UInt8 := emptyU8 0
  let mut totalBytes : Nat := 0
  while true do
    let chunk ← h.read chunkSz.toUSize
    if chunk.size == 0 then break
    totalBytes := totalBytes + chunk.size
    let (st', carry') := feedExportChunkByteArray st carry chunk
    st := st'
    carry := carry'
    if st.status != arenaAccept then break
  return (finishExportStream st carry, totalBytes)

private def fmtMbs (bytes : Nat) (ns : Nat) : String :=
  if ns == 0 then "inf"
  else
    -- MB/s = (bytes / 1e6) / (ns / 1e9) = (bytes * 1000) / ns
    let tenths := (bytes * 10000) / ns
    s!"{tenths / 10}.{tenths % 10}"

private def fmtMs (ns : Nat) : String :=
  let tenths := ns / 100000
  s!"{tenths / 10}.{tenths % 10}"

def main (args : List String) : IO UInt32 := do
  let (mode, path, iters, chunkKb) :=
    match args with
    | [m, p] => (m, p, 3, 64)
    | [m, p, it] => (m, p, (it.toNat?).getD 3, 64)
    | [m, p, it, ck] => (m, p, (it.toNat?).getD 3, (ck.toNat?).getD 64)
    | _ => ("", "", 0, 64)
  if mode.isEmpty || path.isEmpty then
    IO.eprintln "usage: ndjson-bench <fast|stream|stdin|export|export-stream> <path|-> [iters=3] [chunkKiB=64]"
    return 64
  let chunkSz := chunkKb * 1024
  if mode == "stdin" || (mode == "stream" && path == "-") then
    let stdin ← IO.getStdin
    let t0 ← IO.monoNanosNow
    let (st, nBytes) ← runNdStreamHandle stdin chunkSz
    let t1 ← IO.monoNanosNow
    let dt := t1 - t0
    IO.println s!"mode=stdin bytes={nBytes} status={st.status} lines={st.lineCount} names={st.tables.names.size} lvls={st.tables.levels.size} exprs={st.tables.exprs.size} decls={st.tables.decls.size} ms={fmtMs dt} mbs={fmtMbs nBytes dt}"
    return st.status.toUInt8.toUInt32
  else if mode == "export-stream" && path == "-" then
    let stdin ← IO.getStdin
    let t0 ← IO.monoNanosNow
    let (st, nBytes) ← runExportStreamHandle stdin chunkSz
    let t1 ← IO.monoNanosNow
    let dt := t1 - t0
    IO.println s!"mode=export-stream-stdin bytes={nBytes} status={st.status} names={st.names.size} lvls={st.levels.size} exprs={st.proofTbl.size} tasks={st.env.tasks.size} ms={fmtMs dt} mbs={fmtMbs nBytes dt}"
    return st.status.toUInt8.toUInt32
  else if mode == "fast" then
    let bs ← IO.FS.readBinFile path
    let mut bestNs : Nat := 0
    let mut lastSt := ndStreamInit
    for _ in [:iters] do
      let t0 ← IO.monoNanosNow
      let st := ndParseByteArray bs
      let t1 ← IO.monoNanosNow
      let dt := t1 - t0
      lastSt := st
      if bestNs == 0 || dt < bestNs then bestNs := dt
    IO.println s!"mode=fast file={path} bytes={bs.size} status={lastSt.status} lines={lastSt.lineCount} names={lastSt.tables.names.size} lvls={lastSt.tables.levels.size} exprs={lastSt.tables.exprs.size} decls={lastSt.tables.decls.size} best_ms={fmtMs bestNs} best_mbs={fmtMbs bs.size bestNs}"
    return lastSt.status.toUInt8.toUInt32
  else if mode == "stream" then
    let mut bestNs : Nat := 0
    let mut lastSt := ndStreamInit
    let mut nBytes : Nat := 0
    for _ in [:iters] do
      let fh ← IO.FS.Handle.mk path .read
      let stream := IO.FS.Stream.ofHandle fh
      let t0 ← IO.monoNanosNow
      let (st, nb) ← runNdStreamHandle stream chunkSz
      let t1 ← IO.monoNanosNow
      let dt := t1 - t0
      lastSt := st
      nBytes := nb
      if bestNs == 0 || dt < bestNs then bestNs := dt
    IO.println s!"mode=stream file={path} bytes={nBytes} chunk_kib={chunkKb} status={lastSt.status} lines={lastSt.lineCount} names={lastSt.tables.names.size} lvls={lastSt.tables.levels.size} exprs={lastSt.tables.exprs.size} decls={lastSt.tables.decls.size} best_ms={fmtMs bestNs} best_mbs={fmtMbs nBytes bestNs}"
    return lastSt.status.toUInt8.toUInt32
  else if mode == "export" then
    let bs ← IO.FS.readBinFile path
    let mut bestNs : Nat := 0
    let mut lastSt := ExportLoadState.mkInit false true
    for _ in [:iters] do
      let t0 ← IO.monoNanosNow
      let st := loadExportByteArray bs
      let t1 ← IO.monoNanosNow
      let dt := t1 - t0
      lastSt := st
      if bestNs == 0 || dt < bestNs then bestNs := dt
    IO.println s!"mode=export file={path} bytes={bs.size} status={lastSt.status} names={lastSt.names.size} lvls={lastSt.levels.size} exprs={lastSt.proofTbl.size} tasks={lastSt.env.tasks.size} best_ms={fmtMs bestNs} best_mbs={fmtMbs bs.size bestNs}"
    return lastSt.status.toUInt8.toUInt32
  else if mode == "export-stream" then
    let mut bestNs : Nat := 0
    let mut lastSt := ExportLoadState.mkInit false true
    let mut nBytes : Nat := 0
    for _ in [:iters] do
      let fh ← IO.FS.Handle.mk path .read
      let stream := IO.FS.Stream.ofHandle fh
      let t0 ← IO.monoNanosNow
      let (st, nb) ← runExportStreamHandle stream chunkSz
      let t1 ← IO.monoNanosNow
      let dt := t1 - t0
      lastSt := st
      nBytes := nb
      if bestNs == 0 || dt < bestNs then bestNs := dt
    IO.println s!"mode=export-stream file={path} bytes={nBytes} chunk_kib={chunkKb} status={lastSt.status} names={lastSt.names.size} lvls={lastSt.levels.size} exprs={lastSt.proofTbl.size} tasks={lastSt.env.tasks.size} best_ms={fmtMs bestNs} best_mbs={fmtMbs nBytes bestNs}"
    return lastSt.status.toUInt8.toUInt32
  else
    IO.eprintln s!"unknown mode: {mode}"
    return 64

end NdjsonBench

def main (args : List String) : IO UInt32 := NdjsonBench.main args
