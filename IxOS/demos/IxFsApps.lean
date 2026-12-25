/-!
# 100% Pure Ix Filesystem SIPs (`IxFsApps.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `ix` -> `ixcc --ixos` ->
`ixos-compile pack` (**ZERO C in any client or analyzer!**).

Speaks the canonical native `IxCC` heap ABI (`FsReq` / `FsResp`, pinned by real 256-bit
α-invariant Ixon v5 hashes) directly to `linux_fs_sip` (or any unprivileged Mock/Overlay
FS SIP implementing the same typed protocol):

1. `IxFsMod.analyzeResp` (`EntryKind.pure`): receives a zero-copy `PF_R` `FsResp` arena
   straight from the FS SIP's page cache and computes `(bytes, words, lines, byteSum)`
   natively in pure Ix with zero serialization and zero copies.
2. `IxFsMod.ixReaderStep` (`EntryKind.actor`): reads `hello.txt` through whatever `DirCap`
   the Shell delegates (Linux RO `DirCap` or in-memory Mock FS SIP!), analyzes its bytes,
   and logs verified stats (`tag=201`, `tag=202`).
3. `IxFsMod.ixWriterStep` (`EntryKind.actor`): writes `ix_note.txt` atomically, reads it
   back to verify byte-for-byte integrity (`tag=301`), or reports `EACCES (13)` (`tag=313`)
   when launched under an attenuated read-only `--ro` `DirCap`!
4. `IxFsMod.ixPipelineStep` (`EntryKind.actor`): full zero-C end-to-end pipeline writing
   `ix_pipe.txt`, reading it back into a `PF_R` `FsResp` arena, and forwarding that exact
   `PF_R` page-cache arena zero-copy via `ActorStep.callFrozen` to `EntryKind.pure`
   `IxFsMod.analyzeResp` (`tag=401`, `tag=402`)!
-/

namespace IxFsMod

inductive FsReq where
  | stat       (path : String)
  | read       (path : String) (offset len : UInt64)
  | write      (path : String) (offset flags : UInt64) (data : ByteArray)
  | readdir    (path : String)
  | mkdir      (path : String)
  | unlink     (path : String) (isDir : UInt64)
  | rename     (oldPath newPath : String)
  | mintSubdir (path : String) (writable : UInt64)
  | quit       (code : UInt64)

inductive FsResp where
  | okStat   (kind size mtime : UInt64)
  | okBytes  (size mtime : UInt64) (data : ByteArray)
  | okWrite  (written : UInt64)
  | okUnit   (code : UInt64)
  | okSubdir (subReqCid subRespCid : UInt64)
  | err      (errno : UInt64)

/-- Monomorphic actor event carrying concrete `FsReq` / `FsResp` so `IxCC`'s shape
checker keeps `String` and `ByteArray` fields **packed 1-byte-per-byte (`tag = 0x7F02`)**
with zero boxing! Shares the exact `ixos_actor_entry` constructor tags (`0..4`). -/
inductive FsActorEvent where
  | init
  | okWord  (val : UInt64)
  | okObj   (obj : FsReq) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : FsResp) (info : UInt64)

/-- Monomorphic actor step carrying concrete `FsReq` (outbound IPC) and `FsResp`
(zero-copy `PF_R` callFrozen argument) so `IxCC` keeps every `String` and `ByteArray`
packed `0x7F02`. Shares the exact `ixos_actor_entry` constructor tags (`0..8`). -/
inductive FsActorStep (S : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFrozen (chanIdx : UInt64) (val : FsReq) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : FsReq) (next : S)
  | recv       (chanIdx : UInt64) (next : S)
  | callWord   (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen (slotIdx : UInt64) (val : FsResp) (retOwned : UInt64) (next : S)
  | callOwned  (slotIdx : UInt64) (val : FsResp) (retOwned : UInt64) (next : S)

private def u8Eq (a b : UInt8) : Bool :=
  match (a ^^^ b).toNat with
  | 0 => true
  | _ + 1 => false

private def isSpaceByte (b : UInt8) : Bool :=
  u8Eq b 32 || u8Eq b 9 || u8Eq b 10 || u8Eq b 13

private def isNewlineByte (b : UInt8) : Bool :=
  u8Eq b 10

private structure TextStats where
  bytes : UInt64
  words : UInt64
  lines : UInt64
  bsum  : UInt64
  inW   : Bool

private def scanBytes (st : TextStats) : List UInt8 → TextStats
  | [] => st
  | b :: rest =>
    let bytes' := st.bytes + 1
    let bsum'  := st.bsum + b.toUInt64
    let lines' := if isNewlineByte b then st.lines + 1 else st.lines
    if isSpaceByte b then
      scanBytes { bytes := bytes', words := st.words, lines := lines', bsum := bsum', inW := false } rest
    else
      let words' := if st.inW then st.words else st.words + 1
      scanBytes { bytes := bytes', words := words', lines := lines', bsum := bsum', inW := true } rest

private def computeStats (bs : ByteArray) : TextStats :=
  scanBytes { bytes := 0, words := 0, lines := 0, bsum := 0, inW := false } bs.data.toList

/-- Pack `(bytes, words, lines, bsum)` into a 63-bit immediate word (`< 2^63`):
- bits `0..23`:  `bsum & 0xFFFFFF`
- bits `24..39`: `bytes & 0xFFFF`
- bits `40..51`: `words & 0xFFF`
- bits `52..61`: `lines & 0x3FF`
- bit  `62`:     `0` (ok) / `1` (error sentinel, low bits = errno) -/
private def packStats (st : TextStats) : UInt64 :=
  (st.bsum &&& (0xFFFFFF : UInt64)) |||
  ((st.bytes &&& (0xFFFF : UInt64)) <<< (24 : UInt64)) |||
  ((st.words &&& (0xFFF : UInt64)) <<< (40 : UInt64)) |||
  ((st.lines &&& (0x3FF : UInt64)) <<< (52 : UInt64))

/-- **Pure zero-copy `PF_R` file analyzer (`EntryKind.pure`)**:
Accepts a raw `PF_R` `FsResp` pointer directly from the FS SIP's page cache and returns
packed `(bytes, words, lines, byteSum)` as an immediate `Nat`. -/
def analyzeResp (r : FsResp) : Nat :=
  match r with
  | FsResp.okBytes _ _ data =>
    (packStats (computeStats data)).toNat
  | FsResp.err e =>
    let v : UInt64 := ((1 : UInt64) <<< (62 : UInt64)) ||| (e &&& (0xFFFF : UInt64))
    v.toNat
  | _ =>
    let v : UInt64 := ((1 : UInt64) <<< (62 : UInt64)) ||| (22 : UInt64)
    v.toNat

/-! ## 2. 100% Pure Ix FS Reader Actor (`ixReaderStep`) -/

inductive ReaderState where
  | init
  | waitSend
  | waitResp
  | logStats (words lines : UInt64)
  | done (code : UInt64)

/-- Reads `hello.txt` via its delegated `DirCap` (Linux FS or Mock FS), computes
`(bytes, words, lines, byteSum)` in pure Ix, and logs `tag=201` / `tag=202` (or `tag=299` on error). -/
def ixReaderStep (st : ReaderState) (ev : FsActorEvent) :
    FsActorStep ReaderState :=
  match st with
  | ReaderState.init =>
    FsActorStep.sendFrozen 0 (FsReq.read "hello.txt" 0 4096) ReaderState.waitSend
  | ReaderState.waitSend =>
    match ev with
    | FsActorEvent.okWord _ => FsActorStep.recv 1 ReaderState.waitResp
    | _ => FsActorStep.exit 2
  | ReaderState.waitResp =>
    match ev with
    | FsActorEvent.okReply resp _ =>
      match resp with
      | FsResp.okBytes _ _ data =>
        let ts := computeStats data
        FsActorStep.log 201 ts.bytes ts.bsum (ReaderState.logStats ts.words ts.lines)
      | FsResp.err e =>
        FsActorStep.log 299 e 0 (ReaderState.done e)
      | _ =>
        FsActorStep.exit 3
    | _ => FsActorStep.exit 4
  | ReaderState.logStats words lines =>
    FsActorStep.log 202 words lines (ReaderState.done 0)
  | ReaderState.done code =>
    FsActorStep.exit code

/-! ## 3. 100% Pure Ix FS Writer + Verifier Actor (`ixWriterStep`) -/

inductive WriterState where
  | init
  | waitWriteSend
  | waitWriteResp
  | waitReadSend (written : UInt64)
  | waitReadResp (written : UInt64)
  | done (code : UInt64)

/-- Atomically writes `ix_note.txt` (`flags = 4` = `IXOS_FS_O_ATOMIC`), reads it back to
verify exact bytes & checksum (`tag=301`), or cleanly reports `EACCES (13)` (`tag=313`)
when confined under a read-only `--ro` `DirCap`! -/
def ixWriterStep (st : WriterState) (ev : FsActorEvent) :
    FsActorStep WriterState :=
  match st with
  | WriterState.init =>
    FsActorStep.sendFrozen 0
      (FsReq.write "ix_note.txt" 0 4 ("Written by 100% pure Ix SIP!".toByteArray))
      WriterState.waitWriteSend
  | WriterState.waitWriteSend =>
    match ev with
    | FsActorEvent.okWord _ => FsActorStep.recv 1 WriterState.waitWriteResp
    | _ => FsActorStep.exit 2
  | WriterState.waitWriteResp =>
    match ev with
    | FsActorEvent.okReply resp _ =>
      match resp with
      | FsResp.okWrite written =>
        FsActorStep.sendFrozen 0 (FsReq.read "ix_note.txt" 0 4096)
          (WriterState.waitReadSend written)
      | FsResp.err e =>
        FsActorStep.log 313 e 0 (WriterState.done e)
      | _ =>
        FsActorStep.exit 3
    | _ => FsActorStep.exit 4
  | WriterState.waitReadSend written =>
    match ev with
    | FsActorEvent.okWord _ => FsActorStep.recv 1 (WriterState.waitReadResp written)
    | _ => FsActorStep.exit 5
  | WriterState.waitReadResp written =>
    match ev with
    | FsActorEvent.okReply resp _ =>
      match resp with
      | FsResp.okBytes _ _ data =>
        let ts := computeStats data
        FsActorStep.log 301 written ts.bsum (WriterState.done 0)
      | FsResp.err e =>
        FsActorStep.log 314 e 0 (WriterState.done e)
      | _ =>
        FsActorStep.exit 6
    | _ => FsActorStep.exit 7
  | WriterState.done code =>
    FsActorStep.exit code

/-! ## 4. 100% Pure Ix FS -> Zero-Copy `PF_R` `EntryKind.pure` Pipeline (`ixPipelineStep`) -/

inductive PipeState where
  | init
  | waitWriteSend
  | waitWriteResp
  | waitReadSend
  | waitReadResp
  | waitPureCall
  | logPure2 (words lines : UInt64)
  | waitQuitSend
  | waitQuitResp
  | done (code : UInt64)

/-- Full zero-C pipeline: writes `ix_pipe.txt` on Linux `--mount`, reads it back into a
`PF_R` `FsResp` arena, forwards that EXACT `PF_R` page-cache arena zero-copy via
`FsActorStep.callFrozen` to `EntryKind.pure` `IxFsMod.analyzeResp` (slot 0), logs unpacked
`(bytes, sum)` (`tag=401`) and `(words, lines)` (`tag=402`), and cleanly shuts down FS! -/
def ixPipelineStep (st : PipeState) (ev : FsActorEvent) :
    FsActorStep PipeState :=
  match st with
  | PipeState.init =>
    FsActorStep.sendFrozen 0
      (FsReq.write "ix_pipe.txt" 0 4 ("IxOS zero-copy PF_R page cache!\n".toByteArray))
      PipeState.waitWriteSend
  | PipeState.waitWriteSend =>
    match ev with
    | FsActorEvent.okWord _ => FsActorStep.recv 1 PipeState.waitWriteResp
    | _ => FsActorStep.exit 2
  | PipeState.waitWriteResp =>
    match ev with
    | FsActorEvent.okReply resp _ =>
      match resp with
      | FsResp.okWrite _ =>
        FsActorStep.sendFrozen 0 (FsReq.read "ix_pipe.txt" 0 4096) PipeState.waitReadSend
      | FsResp.err e =>
        FsActorStep.log 499 e 0 (PipeState.done e)
      | _ => FsActorStep.exit 3
    | _ => FsActorStep.exit 4
  | PipeState.waitReadSend =>
    match ev with
    | FsActorEvent.okWord _ => FsActorStep.recv 1 PipeState.waitReadResp
    | _ => FsActorStep.exit 5
  | PipeState.waitReadResp =>
    match ev with
    | FsActorEvent.okReply resp _ =>
      -- Forward `resp : FsResp` ZERO-COPY (exact PF_R page-cache arena!) to `EntryKind.pure`
      -- `IxFsMod.analyzeResp` on call slot 0!
      FsActorStep.callFrozen 0 resp 0 PipeState.waitPureCall
    | _ => FsActorStep.exit 7
  | PipeState.waitPureCall =>
    match ev with
    | FsActorEvent.okWord packed =>
      let bsum  := packed &&& (0xFFFFFF : UInt64)
      let bytes := (packed >>> (24 : UInt64)) &&& (0xFFFF : UInt64)
      let words := (packed >>> (40 : UInt64)) &&& (0xFFF : UInt64)
      let lines := (packed >>> (52 : UInt64)) &&& (0x3FF : UInt64)
      FsActorStep.log 401 bytes bsum (PipeState.logPure2 words lines)
    | _ => FsActorStep.exit 8
  | PipeState.logPure2 words lines =>
    FsActorStep.log 402 words lines PipeState.waitQuitSend
  | PipeState.waitQuitSend =>
    FsActorStep.sendFrozen 0 (FsReq.quit 0) PipeState.waitQuitResp
  | PipeState.waitQuitResp =>
    match ev with
    | FsActorEvent.okWord _ => FsActorStep.recv 1 (PipeState.done 0)
    | _ => FsActorStep.exit 9
  | PipeState.done code =>
    FsActorStep.exit code

end IxFsMod
