import IxOS.ElfPack
import IxOS.Steward

/-!
# `IxOS.ElfPackSip` — 100% Pure-Ix Live In-OS `.o → .ixsip` Packer SIP

Implements a 100% pure-Ix, zero-C, zero-`NatLib` Software-Isolated Process (`runElfPackActor`)
that runs live inside 4-core static zero-libc `ixosd-native --mount <dir>` and performs
end-to-end self-hosted binary packaging and dynamic code admission inside IxOS:

1. **Multi-chunk `DirCap` read (`O(1)` `PF_R` arenas):** Reads an x86-64 relocatable object
   (`.o`) through its Monitor-bound `DirCap` (`ch0 = FsReq`, `ch1 = FsResp`) in `maxChunkBytes`
   (4,093-byte) chunks, cloning each `PF_R` `FsResp.okBytes` payload into a local actor-owned
   `ByteArray` via `IxOS.Fs.cloneBytes` so `actor_release_dead_arenas` drops every `PF_R` arena
   immediately (`held_arenas ≤ 1` regardless of `.o` size).
2. **In-OS pure-Ix ELF64 → `.ixsip` packing (`IxOS.ElfPack.packElfList`):** Flattens the
   chunks into `List UInt8` via `IxOS.Fs.concatChunksBytes` (zero single-cell `ByteArray` cap
   under 64 KiB `--ixos-slab` heaps!), invokes `IxOS.ElfPack.packElfList` + `encodeImageFast`,
   and splits the encoded `.ixsip` bytes into 4,093-byte chunks (`IxOS.Fs.splitChunks`).
3. **Host-mount persistence (`FsReq.write`):** Writes the freshly packed `.ixsip` image back to
   `--mount` (atomic single-chunk write or positional multi-chunk `pwrite`), producing a file
   bit-for-bit identical to host `ixos-compile pack`.
4. **Live Function Registry admission & execution (`stageCodeChunk` + `spawnTyped`):** Streams
   the exact same freshly packed `.ixsip` chunks directly into the live Monitor via
   `CapActorStep.stageCodeChunk` (`tag 24`), opens a typed completion channel (`openChan`),
   spawns the freshly packed entrypoint immediately via `CapActorStep.spawnTyped` (`tag 17`),
   waits for the child's typed result on `recvChan`, cleanly stops the FS SIP when requested,
   and emits verification markers (`actor-log tag=952/953/954/950`).
-/

set_option autoImplicit false

namespace IxOS.ElfPackSip

open IxOS
open IxOS.Format
open IxOS.ElfPack
open IxOS.Abi
open IxOS.Steward

/-! ## 1. Well-Known Packer & Target Addresses (`Hash256`) -/

/-- Well-known entrypoint address for the live pure-Ix `.o → .ixsip` packer SIP. -/
def ixElfPackAddr : Hash256 :=
  Hash256.mk8 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44440020

/-- Well-known entrypoint address assigned to the target pure-Ix actor packed live in-OS. -/
def ixPackTargetAddr : Hash256 :=
  Hash256.mk8 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44440021

/-! ## 2. Configuration & Persistent Actor State Machine -/

abbrev PackerEvent := CapActorEvent IxOS.Fs.FsReq IxOS.Fs.FsResp
abbrev PackerStep (S : Type) := CapActorStep S IxOS.Fs.FsReq IxOS.Fs.FsResp

/-- Static configuration for a pure-Ix in-OS `.o → .ixsip` pack-admit-spawn run. -/
structure PackerConfig where
  inObjPath   : String
  outSipPath  : String
  entrySym    : String
  targetAddr  : Hash256
  initSym     : String := "cx_init"
  entryKind   : EntryKind := EntryKind.actor
  entryParams : List ParamSpec := [ParamSpec.chanSend natWordHash.toDigest]
  quitFsAfter : Bool := true

/-- Default configuration packing `target_actor.o` → `target_actor.ixsip`, admitting
`cx_IxPackerMod_ixTargetActorStep.placed` at `ixPackTargetAddr`, and spawning it live. -/
def defaultPackerConfig : PackerConfig :=
  { inObjPath   := "target_actor.o"
    outSipPath  := "target_actor.ixsip"
    entrySym    := "cx_IxPackerMod_ixTargetActorStep.placed"
    targetAddr  := ixPackTargetAddr
    initSym     := "cx_init"
    entryKind   := EntryKind.actor
    entryParams := [ParamSpec.chanSend natWordHash.toDigest]
    quitFsAfter := true }

/-- Persistent state machine for `runElfPackActor`. Constructor 0 (`init`) is nullary
(`ctor0Word 0 = 1`), matching `IxOS/tender/tender.c` `ixos_actor_entry`'s startup state. -/
inductive PackerState where
  | init
  | readSend        (off chunks : UInt64) (accRev : List ByteArray)
  | readResp        (off chunks : UInt64) (accRev : List ByteArray)
  | doPack          (objChunks : List ByteArray) (objBytesLen objChunksN : UInt64)
  | writeStart      (allChunks : List ByteArray) (sipLen : UInt64)
  | writeSend       (off written : UInt64) (rest allChunks : List ByteArray) (sipLen : UInt64)
  | writeResp       (off written : UInt64) (rest allChunks : List ByteArray) (sipLen : UInt64)
  | afterStageChunk (rest : List ByteArray) (sipLen written : UInt64)
  | afterAdmit      (sipLen written : UInt64)
  | openDone        (codeId : UInt64)
  | afterOpenDone   (codeId : UInt64)
  | afterSpawn      (codeId doneCid : UInt64)
  | afterChildDone  (codeId childSid : UInt64)
  | quitSend        (childVal : UInt64)
  | quitResp        (childVal : UInt64)
  | doneOk
  | fail            (code : UInt64)

private def packerFail (stepCode detail : UInt64) : PackerStep PackerState :=
  CapActorStep.log 959 stepCode detail (PackerState.fail stepCode)

private def stageNextChunk (chunks : List ByteArray) (sipLen written : UInt64) :
    PackerStep PackerState :=
  match chunks with
  | [] => packerFail 40 0
  | [last] =>
    CapActorStep.stageCodeChunk last 1 (PackerState.afterAdmit sipLen written)
  | c :: rest =>
    CapActorStep.stageCodeChunk c 0 (PackerState.afterStageChunk rest sipLen written)

/-- Pack raw `.o` chunks in pure Ix via `IxOS.ElfPack.packElfList` + `encodeImageFast`
and split the encoded `.ixsip` bytes into `maxChunkBytes` (4,093-byte) chunks. -/
def packChunksToSipChunks (cfg : PackerConfig) (objChunks : List ByteArray) :
    Except String (List ByteArray × UInt64) :=
  let objList := IxOS.Fs.concatChunksBytes objChunks
  let exp : ExportRequest :=
    { symbol     := cfg.entrySym
      targetAddr := cfg.targetAddr.toDigest
      kind       := cfg.entryKind
      params     := cfg.entryParams
      retType    := { w0 := 0, w1 := 0, w2 := 0, w3 := 1 } }
  let opts : PackOptions :=
    { envRoot       := { w0 := 0xE0, w1 := 0xE1, w2 := 0xE2, w3 := 0xE3 }
      isa           := IsaTier.x86_64_base
      policy        := CompilePolicyTag.plainRc
      minStackBytes := 65536
      initSymbol?   := some cfg.initSym
      exports       := [exp]
      boundaryTypes := []
      proof         := AdmissionProof.devUnsigned }
  match packElfList objList opts with
  | .error msg => .error msg
  | .ok (img, _) =>
    let sipBytes := encodeImageFast img
    let sipLen   := listLenU64 sipBytes
    let chunks   := IxOS.Fs.splitChunks sipBytes
    .ok (chunks, sipLen)

/-- 100% pure-Ix live in-OS `.o → .ixsip` Packer SIP actor (`ch0 = FsReq`, `ch1 = FsResp`).
Reads `cfg.inObjPath` over `DirCap`, packs it via `IxOS.ElfPack.packElfList`, writes
`cfg.outSipPath` back over `DirCap`, admits it directly into the live Function Registry via
`stageCodeChunk`, spawns `cfg.targetAddr` via `spawnTyped`, awaits its completion word on a
fresh typed `natWordHash` channel, and logs:
- `tag=952`: `v0=<objBytes>`, `v1=<readChunks>`
- `tag=953`: `v0=<sipBytes>`, `v1=<sipChunks>`
- `tag=954`: `v0=<admittedCodeId>`, `v1=<writtenBytes>`
- `tag=950`: `v0=1`, `v1=<childReplyWord>` (success) or `tag=959` on error. -/
def runElfPackActor (cfg : PackerConfig) (st : PackerState) (ev : PackerEvent) :
    PackerStep PackerState :=
  match st with
  | PackerState.init =>
    CapActorStep.sendFrozen 0 (IxOS.Fs.DirCap.readReq cfg.inObjPath 0 IxOS.Fs.maxChunkBytes)
      (PackerState.readSend 0 0 [])
  | PackerState.readSend off chunks accRev =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.recv 1 (PackerState.readResp off chunks accRev)
    | _ => packerFail 10 off
  | PackerState.readResp off chunks accRev =>
    match ev with
    | CapActorEvent.okReply r _ =>
      match r with
      | IxOS.Fs.FsResp.okBytes totalSize _ data =>
        let chunkLen := IxOS.Fs.byteArrayLenU64 data
        if u64Eq chunkLen 0 then
          CapActorStep.log 952 totalSize chunks
            (PackerState.doPack (listRev accRev) totalSize chunks)
        else
          let ownedChunk := IxOS.Fs.cloneBytes data
          let accRev'    := ownedChunk :: accRev
          let off'       := off + chunkLen
          let chunks'    := chunks + 1
          if u64Lt off' totalSize then
            CapActorStep.sendFrozen 0
              (IxOS.Fs.DirCap.readReq cfg.inObjPath off' IxOS.Fs.maxChunkBytes)
              (PackerState.readSend off' chunks' accRev')
          else
            CapActorStep.log 952 totalSize chunks'
              (PackerState.doPack (listRev accRev') totalSize chunks')
      | IxOS.Fs.FsResp.err e => packerFail 11 e
      | _ => packerFail 12 off
    | _ => packerFail 13 off
  | PackerState.doPack objChunks objBytesLen _ =>
    match packChunksToSipChunks cfg objChunks with
    | .error _ => packerFail 20 objBytesLen
    | .ok (sipChunks, sipLen) =>
      let nChunks := listLenU64 sipChunks
      CapActorStep.log 953 sipLen nChunks (PackerState.writeStart sipChunks sipLen)
  | PackerState.writeStart allChunks sipLen =>
    match allChunks with
    | [] => packerFail 30 0
    | [only] =>
      CapActorStep.sendFrozen 0 (IxOS.Fs.DirCap.writeAtomicReq cfg.outSipPath only)
        (PackerState.writeSend 0 0 [] allChunks sipLen)
    | first :: rest =>
      CapActorStep.sendFrozen 0 (IxOS.Fs.DirCap.writeChunkReq cfg.outSipPath 0 first true)
        (PackerState.writeSend 0 0 rest allChunks sipLen)
  | PackerState.writeSend off written rest allChunks sipLen =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.recv 1 (PackerState.writeResp off written rest allChunks sipLen)
    | _ => packerFail 31 off
  | PackerState.writeResp off written rest allChunks sipLen =>
    match ev with
    | CapActorEvent.okReply r _ =>
      match r with
      | IxOS.Fs.FsResp.okWrite n =>
        let written' := written + n
        let off'     := off + n
        match rest with
        | [] =>
          if u64Eq written' sipLen then
            stageNextChunk allChunks sipLen written'
          else
            packerFail 32 written'
        | nextChunk :: more =>
          CapActorStep.sendFrozen 0
            (IxOS.Fs.DirCap.writeChunkReq cfg.outSipPath off' nextChunk false)
            (PackerState.writeSend off' written' more allChunks sipLen)
      | IxOS.Fs.FsResp.err e => packerFail 33 e
      | _ => packerFail 34 off
    | _ => packerFail 35 off
  | PackerState.afterStageChunk rest sipLen written =>
    match ev with
    | CapActorEvent.okWord _ => stageNextChunk rest sipLen written
    | _ =>
      CapActorStep.stageCodeChunk ByteArray.empty 2 (PackerState.fail 41)
  | PackerState.afterAdmit _ written =>
    match ev with
    | CapActorEvent.okWord codeId =>
      CapActorStep.log 954 codeId written (PackerState.openDone codeId)
    | _ => packerFail 42 written
  | PackerState.openDone codeId =>
    CapActorStep.openChan natWordHash 1 (PackerState.afterOpenDone codeId)
  | PackerState.afterOpenDone codeId =>
    match ev with
    | CapActorEvent.okWord doneCid =>
      let args : List DynSpawnArg := [DynSpawnArg.chanSend doneCid natWordHash]
      CapActorStep.spawnTyped cfg.targetAddr args (PackerState.afterSpawn codeId doneCid)
    | _ => packerFail 50 codeId
  | PackerState.afterSpawn codeId doneCid =>
    match ev with
    | CapActorEvent.okWord childSid =>
      CapActorStep.recvChan doneCid natWordHash 2 (PackerState.afterChildDone codeId childSid)
    | _ => packerFail 51 codeId
  | PackerState.afterChildDone _ childSid =>
    match ev with
    | CapActorEvent.okWord childVal =>
      if cfg.quitFsAfter then
        CapActorStep.sendFrozen 0 IxOS.Fs.DirCap.quitReq (PackerState.quitSend childVal)
      else
        CapActorStep.log 950 1 childVal PackerState.doneOk
    | _ => packerFail 52 childSid
  | PackerState.quitSend childVal =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 (PackerState.quitResp childVal)
    | _ => packerFail 60 childVal
  | PackerState.quitResp childVal =>
    match ev with
    | CapActorEvent.okReply (IxOS.Fs.FsResp.okUnit _) _ =>
      CapActorStep.log 950 1 childVal PackerState.doneOk
    | _ => packerFail 61 childVal
  | PackerState.doneOk =>
    CapActorStep.exit 0
  | PackerState.fail code =>
    CapActorStep.exit code

end IxOS.ElfPackSip
