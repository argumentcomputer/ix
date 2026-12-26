import IxOS.ElfPackSip

/-!
# 100% Pure-Ix In-OS Packer SIP & Live-Packed Target Actor (`IxPackerApps.lean`)

Compiled **100% from Ix to native x86-64 `.o` / `.ixsip`** via `ix compile --no-build --equations`
-> `ixcc compile --ixos --replay-only` (ZERO C, ZERO `NatLib`!):

1. `IxPackerMod.ixElfPackStep` (`EntryKind.actor`, `ixElfPackAddr`):
   Live in-OS `.o → .ixsip` Packer SIP (`IxOS.ElfPackSip.runElfPackActor`) holding a `DirCap`
   (`ch0 = FsReq`, `ch1 = FsResp`) plus `LoadCap` + `SpawnCap`. Reads `target_actor.o` over
   `DirCap` in 4,093-byte chunks, packs it purely in Ix via `IxOS.ElfPack.packElfList`, writes
   `target_actor.ixsip` back over `DirCap`, admits it directly into the live Function Registry
   via `stageCodeChunk`, spawns `ixTargetActorStep` live via `spawnTyped`, awaits `42` on a
   fresh typed `natWordHash` channel, and logs `actor-log tag=950 v0=1 v1=42`.
2. `IxPackerMod.ixTargetActorStep` (`EntryKind.actor`, `ixPackTargetAddr`):
   Pure-Ix target actor compiled only to a relocatable ELF64 object `target_actor.o` on the host,
   then **packed, persisted, admitted, and spawned entirely inside live `ixosd-native`** by
   `ixElfPackStep`! Computes `42` from `7` via pure `UInt64` arithmetic, logs
   `actor-log tag=951 v0=42 v1=7`, sends `42` on `ch0`, and exits `0`.
3. `IxPackerMod.ixReadBytesCheckStep` (`EntryKind.actor`):
   Minimal pure-Ix `runFsActor` client directly exercising `IxOS.Fs.FsAction.readBytesAll` and
   `IxOS.Fs.FsClientEvent.readBytesDone` over `DirCap.root`.
-/

set_option autoImplicit false

namespace IxPackerMod

open IxOS.Fs
open IxOS.Steward
open IxOS.ElfPackSip

/-! ## 1. Live In-OS Pure-Ix `.o → .ixsip` Packer SIP Entrypoint -/

/-- 100% pure-Ix live in-OS `.o → .ixsip` packer SIP actor entrypoint. -/
def ixElfPackStep (st : PackerState) (ev : PackerEvent) : PackerStep PackerState :=
  runElfPackActor defaultPackerConfig st ev

/-! ## 2. Pure-Ix Target Actor (Packed & Spawned Live Inside `ixosd-native`) -/

/-- Persistent state for `ixTargetActorStep` (constructor 0 `init` is nullary). -/
inductive TargetSt where
  | init
  | afterLog  (answer : UInt64)
  | afterSend

abbrev TargetEvent := CapActorEvent UInt64 UInt64
abbrev TargetStep  := CapActorStep TargetSt UInt64 UInt64

private def sumSteps (n acc : UInt64) : UInt64 :=
  match _h : n.toNat with
  | 0 => acc
  | _ + 1 => sumSteps (n - 1) (acc + 6)
termination_by n.toNat
decreasing_by exact IxOS.ElfPack.u64_sub_one_lt (by rw [_h]; exact Nat.succ_pos _)

/-- 100% pure-Ix target actor (`ch0 = chanSend natWordHash`) compiled to `target_actor.o`,
then packed live in-OS by `ix-elfpack.ixsip`, admitted via `stageCodeChunk`, and spawned via
`spawnTyped`. Computes `6 * 7 = 42`, logs `actor-log tag=951 v0=42 v1=7`, sends `42` on `ch0`,
and exits `0`. -/
def ixTargetActorStep (st : TargetSt) (_ev : TargetEvent) : TargetStep :=
  match st with
  | TargetSt.init =>
    let seed : UInt64 := 7
    let answer : UInt64 := sumSteps seed 0
    CapActorStep.log 951 answer seed (TargetSt.afterLog answer)
  | TargetSt.afterLog answer =>
    CapActorStep.sendFrozen 0 answer TargetSt.afterSend
  | TargetSt.afterSend =>
    CapActorStep.exit 0

/-! ## 3. Reusable `IxOS.Fs.FsAction.readBytesAll` Smoke Actor -/

inductive ReadCheckSt where
  | start
  | afterRead
  | done (code : UInt64)

private def readCheckHandler (st : ReadCheckSt) (ev : FsClientEvent) : FsAction ReadCheckSt :=
  match st with
  | ReadCheckSt.start =>
    FsAction.readBytesAll DirCap.root "target_actor.o" ReadCheckSt.afterRead
  | ReadCheckSt.afterRead =>
    match ev with
    | FsClientEvent.readBytesDone totalSize chunks _ =>
      FsAction.log 955 totalSize chunks (ReadCheckSt.done 0)
    | FsClientEvent.fsErr e =>
      FsAction.log 958 e 0 (ReadCheckSt.done e)
    | _ => FsAction.exit 9
  | ReadCheckSt.done code =>
    FsAction.exit code

/-- 100% pure-Ix `runFsActor` smoke entrypoint exercising `FsAction.readBytesAll`. -/
def ixReadBytesCheckStep (st : FsDriverState ReadCheckSt) (ev : FsActorEvent) :
    FsActorStep (FsDriverState ReadCheckSt) :=
  runFsActor ReadCheckSt.start readCheckHandler st ev

end IxPackerMod
