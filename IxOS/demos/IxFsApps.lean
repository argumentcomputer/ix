import IxOS.Fs

/-!
# 100% Pure Ix Filesystem SIPs (`IxFsApps.lean`) — Built on `IxOS.Fs`

Compiled **100% from Ix to native x86-64 `.ixsip`** via `lake -d IxOS env ix compile` ->
`ixcc --ixos` -> `ixos-compile pack` (**ZERO C in any client or analyzer!**).

Imports the reusable `IxOS.Fs` capability client library (`DirCap`, `FsReq`/`FsResp`,
`TextStats`, `splitChunks`, `repeatBytes`, `runFsActor`), eliminating all manual IPC
send/recv state-machine boilerplate and adding transparent multi-chunk (> 4 KiB) file I/O:

1. `IxFsMod.analyzeResp` (`EntryKind.pure`): zero-copy `PF_R` `FsResp` stats via `IxOS.Fs.analyzeResp`.
2. `IxFsMod.ixReaderStep` (`EntryKind.actor`): streams `hello.txt` across any number of `PF_R`
   chunks through whatever `DirCap` or `MockFS` the Shell delegates (`tag=201`, `tag=202`).
3. `IxFsMod.ixWriterStep` (`EntryKind.actor`): atomically writes & verifies `ix_note.txt`
   (`tag=301`), or exits `13 (EACCES)` (`tag=313`) under a read-only `--ro` `DirCap`.
4. `IxFsMod.ixPipelineStep` (`EntryKind.actor`): writes `ix_pipe.txt`, reads it into a `PF_R`
   `FsResp` arena, and forwards that exact `PF_R` arena zero-copy to `EntryKind.pure`
   `IxFsMod.analyzeResp` via `FsAction.callPure` (`tag=401`, `tag=402`).
5. `IxFsMod.ixBigFileStep` (`EntryKind.actor`): generates a 10,000-byte payload (`500 × 20B`),
   splits it with `IxOS.Fs.splitChunks` into 3 chunks (`4093 + 4093 + 1814`), writes `big_ix.txt`
   multi-chunk via `FsAction.writeAll`, streams it back across 3 zero-copy `PF_R` chunks via
   `FsAction.readStatsAll`, and verifies exact `(bytes=10000, chunks=3, words=2000, lines=500)`
   (`tag=501`, `tag=502`, `tag=503`) — or exits `13 (EACCES)` (`tag=513`) when confined `--ro`!
-/

namespace IxFsMod

open IxOS.Fs

/-! ## 1. Pure Zero-Copy `PF_R` File Analyzer (`EntryKind.pure`) -/

def analyzeResp (r : FsResp) : Nat :=
  IxOS.Fs.analyzeResp r

/-! ## 2. 100% Pure Ix Streaming FS Reader Actor (`ixReaderStep`) -/

inductive ReaderSt where
  | start
  | afterRead
  | log2 (words lines : UInt64)
  | done (code : UInt64)

private def readerHandler (st : ReaderSt) (ev : FsClientEvent) : FsAction ReaderSt :=
  match st with
  | ReaderSt.start =>
    FsAction.readStatsAll DirCap.root "hello.txt" ReaderSt.afterRead
  | ReaderSt.afterRead =>
    match ev with
    | FsClientEvent.readStatsDone _ _ ts =>
      FsAction.log 201 ts.bytes ts.bsum (ReaderSt.log2 ts.words ts.lines)
    | FsClientEvent.fsErr e =>
      FsAction.log 299 e 0 (ReaderSt.done e)
    | _ => FsAction.exit 3
  | ReaderSt.log2 words lines =>
    FsAction.log 202 words lines (ReaderSt.done 0)
  | ReaderSt.done code =>
    FsAction.exit code

def ixReaderStep (st : FsDriverState ReaderSt) (ev : FsActorEvent) :
    FsActorStep (FsDriverState ReaderSt) :=
  runFsActor ReaderSt.start readerHandler st ev

/-! ## 3. 100% Pure Ix Atomic FS Writer + Verifier Actor (`ixWriterStep`) -/

inductive WriterSt where
  | start
  | afterWrite
  | afterRead (written : UInt64)
  | done (code : UInt64)

private def writerHandler (st : WriterSt) (ev : FsClientEvent) : FsAction WriterSt :=
  match st with
  | WriterSt.start =>
    FsAction.writeAll DirCap.root "ix_note.txt"
      ["Written by 100% pure Ix SIP!".toByteArray] WriterSt.afterWrite
  | WriterSt.afterWrite =>
    match ev with
    | FsClientEvent.writeDone written =>
      FsAction.readStatsAll DirCap.root "ix_note.txt" (WriterSt.afterRead written)
    | FsClientEvent.fsErr e =>
      FsAction.log 313 e 0 (WriterSt.done e)
    | _ => FsAction.exit 3
  | WriterSt.afterRead written =>
    match ev with
    | FsClientEvent.readStatsDone _ _ ts =>
      FsAction.log 301 written ts.bsum (WriterSt.done 0)
    | FsClientEvent.fsErr e =>
      FsAction.log 314 e 0 (WriterSt.done e)
    | _ => FsAction.exit 6
  | WriterSt.done code =>
    FsAction.exit code

def ixWriterStep (st : FsDriverState WriterSt) (ev : FsActorEvent) :
    FsActorStep (FsDriverState WriterSt) :=
  runFsActor WriterSt.start writerHandler st ev

/-! ## 4. 100% Pure Ix FS -> Zero-Copy `PF_R` `EntryKind.pure` Pipeline (`ixPipelineStep`) -/

inductive PipeSt where
  | start
  | afterWrite
  | afterRead
  | afterPure
  | log2 (words lines : UInt64)
  | afterQuit
  | done (code : UInt64)

private def pipeHandler (st : PipeSt) (ev : FsClientEvent) : FsAction PipeSt :=
  match st with
  | PipeSt.start =>
    FsAction.writeAll DirCap.root "ix_pipe.txt"
      ["IxOS zero-copy PF_R page cache!\n".toByteArray] PipeSt.afterWrite
  | PipeSt.afterWrite =>
    match ev with
    | FsClientEvent.writeDone _ =>
      FsAction.rpc DirCap.root (DirCap.readReq "ix_pipe.txt") PipeSt.afterRead
    | FsClientEvent.fsErr e =>
      FsAction.log 499 e 0 (PipeSt.done e)
    | _ => FsAction.exit 3
  | PipeSt.afterRead =>
    match ev with
    | FsClientEvent.resp r =>
      -- Forward `r : FsResp` ZERO-COPY (exact PF_R page-cache arena!) to `analyzeResp`!
      FsAction.callPure 0 r PipeSt.afterPure
    | _ => FsAction.exit 7
  | PipeSt.afterPure =>
    match ev with
    | FsClientEvent.pureWord packed =>
      FsAction.log 401 (TextStats.unpackBytes packed) (TextStats.unpackSum packed)
        (PipeSt.log2 (TextStats.unpackWords packed) (TextStats.unpackLines packed))
    | _ => FsAction.exit 8
  | PipeSt.log2 words lines =>
    FsAction.log 402 words lines PipeSt.afterQuit
  | PipeSt.afterQuit =>
    match ev with
    | FsClientEvent.start =>
      FsAction.rpc DirCap.root DirCap.quitReq (PipeSt.done 0)
    | _ => FsAction.exit 0
  | PipeSt.done code =>
    FsAction.exit code

def ixPipelineStep (st : FsDriverState PipeSt) (ev : FsActorEvent) :
    FsActorStep (FsDriverState PipeSt) :=
  runFsActor PipeSt.start pipeHandler st ev

/-! ## 5. 100% Pure Ix Multi-Chunk (> 4 KiB) Streaming File Actor (`ixBigFileStep`) -/

inductive BigSt where
  | start
  | afterWrite
  | afterRead (written : UInt64)
  | log2 (bytes bsum words lines : UInt64)
  | log3 (words lines : UInt64)
  | done (code : UInt64)

-- 20-byte line (4 words, 1 newline) repeated 500 times = 10,000 bytes (3 chunks: 4093+4093+1814)!
private def bigLine : List UInt8 :=
  "IxOS PF_R chunk 42!\n".toByteArray.data.toList

private def bigFileHandler (st : BigSt) (ev : FsClientEvent) : FsAction BigSt :=
  match st with
  | BigSt.start =>
    let chunks := splitChunks (repeatBytes 500 bigLine)
    FsAction.writeAll DirCap.root "big_ix.txt" chunks BigSt.afterWrite
  | BigSt.afterWrite =>
    match ev with
    | FsClientEvent.writeDone written =>
      FsAction.readStatsAll DirCap.root "big_ix.txt" (BigSt.afterRead written)
    | FsClientEvent.fsErr e =>
      FsAction.log 513 e 0 (BigSt.done e)
    | _ => FsAction.exit 3
  | BigSt.afterRead written =>
    match ev with
    | FsClientEvent.readStatsDone _ chunks ts =>
      FsAction.log 501 written chunks (BigSt.log2 ts.bytes ts.bsum ts.words ts.lines)
    | FsClientEvent.fsErr e =>
      FsAction.log 514 e 0 (BigSt.done e)
    | _ => FsAction.exit 6
  | BigSt.log2 bytes bsum words lines =>
    FsAction.log 502 bytes bsum (BigSt.log3 words lines)
  | BigSt.log3 words lines =>
    FsAction.log 503 words lines (BigSt.done 0)
  | BigSt.done code =>
    FsAction.exit code

def ixBigFileStep (st : FsDriverState BigSt) (ev : FsActorEvent) :
    FsActorStep (FsDriverState BigSt) :=
  runFsActor BigSt.start bigFileHandler st ev

end IxFsMod
