import IxOS.Types
import IxOS.Memory
import IxOS.Ipc
import IxOS.Scheduler
import IxOS.Monitor
import IxOS.Format
import IxOS.AdmissionVerify
import IxOSDaemon.TenderFfi

/-!
# `ixosd`: Living Multi-Core IxOS Runtime Daemon (`IxOSDaemon.Main`)

Runs a single long-lived host process executing our **machine-checked Lean `IxOS.Monitor`
and `IxOS.Format` state machine** on the main Monitor thread while `K` OS worker threads
(one per CPU core by default, `--cores K`) execute real compiled x86-64 `.ixsip` SIPs
concurrently inside a shared 2 GiB W^X code window and shared `mmap`/`mprotect` slab pool.

Usage:
  ixosd [--cores N] [--slabs N] [--sip-quota N] [--fuel-quantum N] [--socket PATH] [--store-dir PATH] [--mount PATH [--mount-ro]] [--net-loopback|--net-allow-all] [--net-port-range MIN:MAX] [--gpu-dev PATH|sw] [--pinned-vk HEX64] [--stark-verifier PATH] [--dev-allow-unsigned]
-/

set_option autoImplicit false

namespace IxOSDaemon

open IxOS
open IxOS.Format

private def slabBytes : Nat := 65536

private def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def parseHexU64? (s : String) : Option UInt64 := Id.run do
  if s.length != 16 then return none
  let mut acc : UInt64 := 0
  for c in s.toList do
    match hexDigit? c with
    | none => return none
    | some d => acc := (acc <<< 4) ||| UInt64.ofNat d
  return some acc

def parseDigestHex? (raw : String) : Option Digest := do
  let s := if raw.startsWith "0x" || raw.startsWith "0X" then (raw.drop 2).toString else raw
  if s.length != 64 then none
  let w0 ← parseHexU64? (s.take 16).toString
  let w1 ← parseHexU64? ((s.drop 16).take 16).toString
  let w2 ← parseHexU64? ((s.drop 32).take 16).toString
  let w3 ← parseHexU64? ((s.drop 48).take 16).toString
  return { w0, w1, w2, w3 }

private def u64ToHex16 (v : UInt64) : String := Id.run do
  let hex := "0123456789abcdef".toList.toArray
  let mut out : List Char := []
  let mut x := v
  for _ in List.range 16 do
    let nib := (x &&& 0xF).toNat
    out := hex[nib]! :: out
    x := x >>> 4
  return String.ofList out

private def digestToHex (d : Digest) : String :=
  u64ToHex16 d.w0 ++ u64ToHex16 d.w1 ++ u64ToHex16 d.w2 ++ u64ToHex16 d.w3

private def readU64LE (bs : ByteArray) (off : Nat) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for i in List.range 8 do
    if off + i < bs.size then
      acc := acc ||| ((bs.get! (off + i)).toUInt64 <<< UInt64.ofNat (8 * i))
  return acc

private def bytesToDigestAt (bs : ByteArray) (off : Nat) : Digest :=
  { w0 := readU64LE bs off
    w1 := readU64LE bs (off + 8)
    w2 := readU64LE bs (off + 16)
    w3 := readU64LE bs (off + 24) }

private def bytesToDigest (bs : ByteArray) : Digest :=
  bytesToDigestAt bs 0

private def slabIdOfAddr (poolBase : UInt64) (numSlabs : Nat) (addr : UInt64) : Option SlabId :=
  if addr.toNat < poolBase.toNat then none
  else
    let rel := addr.toNat - poolBase.toNat
    let sid := rel / slabBytes
    if sid < numSlabs && rel % slabBytes == 0 then some sid else none

private def slabAddrOfId (poolBase : UInt64) (sid : SlabId) : UInt64 :=
  poolBase + UInt64.ofNat (sid * slabBytes)

private def arenaBaseAddr (st : MonitorState) (poolBase : UInt64) (aid : ArenaId) : UInt64 :=
  match st.mem.findArena? aid with
  | some a =>
    match a.slabs.head? with
    | some sid => slabAddrOfId poolBase sid
    | none => 0
  | none => 0

/-- Synchronize hardware `mprotect` permissions after a Monitor transition that may have
freed or unpinned slabs (restoring `PROT_READ | PROT_WRITE` + scrubbing every newly `.free`
slab, and restoring `PROT_READ | PROT_WRITE` without scrubbing when a `.netDma` slab is
returned to `.sipPrivate`). -/
private def syncFreedSlabs (oldSt newSt : MonitorState) : IO Unit := do
  for sNew in newSt.mem.slabs do
    match oldSt.mem.findSlab? sNew.id with
    | some sOld =>
      if sNew.owner == .free then
        if sOld.owner != .free then
          tenderSlabProtect (UInt64.ofNat sNew.id) protRW 1
      else
        match sOld.owner, sNew.owner with
        | .netDma _ _ _, .sipPrivate _ _ =>
          tenderSlabProtect (UInt64.ofNat sNew.id) protRW 0
        | _, _ => pure ()
    | none => pure ()

/-- Synchronize `MonitorState.fsMountHolder` into the tender so only that exact SIP
may invoke Linux `--mount` `IXOS_IO_FS_*` operations (all other SIPs get `-EPERM`). -/
private def syncFsHolder (st : MonitorState) : IO Unit :=
  match st.fsMountHolder with
  | some sid => tenderSetFsHolder 1 (UInt64.ofNat sid)
  | none     => tenderSetFsHolder 0 0

/-- Synchronize `MonitorState.netHolder` into the tender so only that exact SIP
may invoke Linux host-network `IXOS_IO_NET_*` operations (all other SIPs get `-EPERM`,
and revoking or changing the holder immediately closes all host sockets). -/
private def syncNetHolder (st : MonitorState) : IO Unit :=
  match st.netHolder with
  | some sid => tenderSetNetHolder 1 (UInt64.ofNat sid)
  | none     => tenderSetNetHolder 0 0

/-- Synchronize `MonitorState.gpuHolder` into the tender so only that exact SIP
may invoke `IXOS_IO_GPU_*` hardware operations (all other SIPs get `-EPERM`). -/
private def syncGpuHolder (st : MonitorState) : IO Unit :=
  match st.gpuHolder with
  | some sid => tenderSetGpuHolder 1 (UInt64.ofNat sid)
  | none     => tenderSetGpuHolder 0 0

/-- Per-daemon mutable state owned strictly by the single Lean Monitor thread. -/
structure DaemonCtx where
  st             : MonitorState
  cache          : AdmissionCache
  policy         : AdmissionPolicy
  windowBase     : UInt64
  poolBase       : UInt64
  numSlabs       : Nat
  numCores       : Nat
  yieldCount     : Nat := 0
  dispatchCount  : Nat := 0
  /-- Remember `initOffset` for each admitted `CodeId`. -/
  initOffsets    : List (CodeId × UInt32) := []
  /-- Remember initial `ctx` slab assigned to each spawned `SipId`. -/
  ctxSlabs       : List (SipId × SlabId) := []
  /-- Optional external pinned EP1 STARK verifier executable (`--stark-verifier <path>`). -/
  starkVerifier? : Option String := none

private def stubAddr (windowBase : UInt64) (s : StubId) : UInt64 :=
  windowBase + UInt64.ofNat (16 * s.toUInt8.toNat)

/-- Invoke an explicitly configured external pinned EP1 STARK verifier executable with
`<codeHashHex> <vkHex> <claimPath> <proofPath>`. Uses a private `0700` `mkdtemp` directory
via `IO.FS.withTempDir` (preventing `/tmp` symlink TOCTOU attacks) and removes it on exit.
Returns `true` iff exit code is 0; fails closed (`false`) on any I/O error or non-zero exit. -/
private def runExternalStarkVerifier (verifierPath : String)
    (codeHash vk : Digest) (claim proof : List UInt8) : IO Bool := do
  try
    IO.FS.withTempDir fun tmpDir => do
      let claimPath := tmpDir / "claim.bin"
      let proofPath := tmpDir / "proof.bin"
      IO.FS.writeBinFile claimPath (ByteArray.mk claim.toArray)
      IO.FS.writeBinFile proofPath (ByteArray.mk proof.toArray)
      let out ← IO.Process.output
        { cmd := verifierPath
          args := #[digestToHex codeHash, digestToHex vk, claimPath.toString, proofPath.toString] }
      return out.exitCode == 0
  catch _ =>
    return false

/-- Single shared verified admission + W^X mapping path used by BOTH `ixosctl load`
(`caller? = none`) and the `ixos_load_code` runtime stub (`caller? = some sipId`,
requiring `SipCap.load`). -/
private def admitAndMapBytes (ctx : DaemonCtx) (caller? : Option SipId) (raw : ByteArray) :
    IO (Except String (DaemonCtx × CodeId × Bool × UInt64 × List EntrySpec)) := do
  match caller? with
  | some caller =>
    if !ctx.st.sipHasCap caller .load then
      return .error "missing load capability"
  | none => pure ()
  match decodeImage raw.data.toList with
  | none => return .error "invalid .ixsip wire format"
  | some img =>
    let canon := ByteArray.mk (canonicalImageBytes img).toArray
    let (w0, w1, w2, w3) ← tenderBlake3 canon
    let codeHash : Digest := { w0, w1, w2, w3 }
    match ctx.st.findCodeByHash? codeHash with
    | some existing =>
      return .ok (ctx, existing.id, true, existing.codeBase, existing.entries)
    | none =>
      let loadBase ← tenderNextLoadBase ()
      let key : AdmissionCacheKey :=
        { codeHash := codeHash
          verifierKeyHash := ctx.policy.pinnedVkHash
          isa := img.isa
          policy := img.policy }
      let starkOk : Bool ←
        if validateImage img && ctx.policy.hostIsa.compatible img.isa && !ctx.cache.contains key then
          match img.proof with
          | .starkProof claim vk proof =>
            if AdmissionVerify.verifyStarkClaimBinding ctx.policy.pinnedVkHash codeHash claim vk then
              match ctx.starkVerifier? with
              | some vpath => runExternalStarkVerifier vpath codeHash vk claim proof
              | none => pure false
            else
              pure false
          | _ => pure false
        else
          pure false
      let verifiers := AdmissionVerify.mkProdVerifiers ctx.policy.pinnedVkHash (fun _ _ _ _ => starkOk)
      match admitImage ctx.policy verifiers ctx.cache codeHash loadBase img with
      | .rejected reason => return .error s!"admission rejected: {reason}"
      | .admittedFromCache mod cache' | .admittedVerified mod cache' =>
        match patchImageText loadBase (stubAddr ctx.windowBase) img with
        | none => return .error "patchImageText failed (rel32 overflow or bad reloc)"
        | some patchedList =>
          let patchedBytes := ByteArray.mk patchedList.toArray
          let rodataBytes := ByteArray.mk img.rodata.toArray
          let mapped ← tenderMapModule loadBase patchedBytes rodataBytes
          if mapped == 0 then
            return .error "failed to map code window slice"
          let admitReq :=
            match caller? with
            | some caller => MonitorReq.admitCodeBy caller mod
            | none        => MonitorReq.admitCode mod
          let (st', resp) := ctx.st.step admitReq
          match resp with
          | .codeAdmitted cid dedup =>
            let ctx' :=
              { ctx with
                st := st'
                cache := cache'
                initOffsets := (cid, img.initOffset) :: ctx.initOffsets }
            return .ok (ctx', cid, dedup, loadBase, mod.entries)
          | .rejected reason => return .error s!"monitor admitCode rejected: {reason}"
          | _ => return .error "unexpected admitCode response"

/-- Handle an `ixosctl` control-plane command line on the Monitor thread. -/
private def handleCtl (ctx : DaemonCtx) (line : String) : IO (DaemonCtx × String × Bool × Bool) := do
  let parts := (line.trimAscii.toString.splitOn " ").filter (fun s => !s.isEmpty)
  match parts with
  | [] => return (ctx, "ERR empty command", false, false)
  | ["PING"] => return (ctx, "OK PONG", false, false)
  | ["SHUTDOWN"] => return (ctx, "OK SHUTTING_DOWN", false, true)
  | ["LOAD", path] =>
    try
      let raw ← IO.FS.readBinFile path
      match ← admitAndMapBytes ctx none raw with
      | .error e => return (ctx, s!"ERR {e}", false, false)
      | .ok (ctx', cid, dedup, loadBase, entries) =>
        let entryStrs := entries.map fun e => digestToHex e.targetAddr
        if dedup then
          return (ctx', s!"OK LOADED codeId={cid} dedup=true entries={String.intercalate "," entryStrs}", false, false)
        else
          return (ctx', s!"OK LOADED codeId={cid} dedup=false loadBase=0x{u64ToHex16 loadBase} entries={String.intercalate "," entryStrs}", false, false)
    catch e =>
      return (ctx, s!"ERR reading {path}: {e}", false, false)

  | ["ACCOUNT", pStr, qStr, wStr] =>
    match pStr.toNat?, qStr.toNat?, wStr.toNat? with
    | some p, some q, some w =>
      let (st', resp) := ctx.st.step (.createAccount p (Digest.ofNats p 1 2 3) none q w)
      match resp with
      | .accountCreated aid => return ({ ctx with st := st' }, s!"OK ACCOUNT id={aid} principal={p} quota={q}", false, false)
      | .rejected r => return (ctx, s!"ERR {r}", false, false)
      | _ => return (ctx, "ERR unexpected response", false, false)
    | _, _, _ => return (ctx, "ERR usage: ACCOUNT <principal> <slabQuota> <fuelWeight>", false, false)

  | ["LOOKUP", hex] =>
    match parseDigestHex? hex with
    | none => return (ctx, "ERR invalid 64-hex targetAddr", false, false)
    | some ta =>
      let (_, resp) := ctx.st.step (.lookupEntry ta)
      match resp with
      | .entryFound cid e =>
        return (ctx, s!"OK FOUND codeId={cid} off={e.textOffset} kind={repr e.kind} params={e.params.length}", false, false)
      | .entryNotFound => return (ctx, "OK NOT_FOUND", false, false)
      | _ => return (ctx, "ERR unexpected response", false, false)

  | ["OPENCHAN", sStr, rStr, taHex, capStr] =>
    match sStr.toNat?, rStr.toNat?, parseDigestHex? taHex, capStr.toNat? with
    | some s, some r, some ta, some cap =>
      let (st', resp) := ctx.st.step (.openChannel s r ta cap)
      match resp with
      | .chanOpened cid => return ({ ctx with st := st' }, s!"OK CHAN id={cid} {s}->{r} cap={cap}", false, false)
      | .rejected reason => return (ctx, s!"ERR {reason}", false, false)
      | _ => return (ctx, "ERR unexpected response", false, false)
    | _, _, _, _ => return (ctx, "ERR usage: OPENCHAN <senderSip> <recvSip> <typeAddrHex64> <cap>", false, false)

  | "SPAWN" :: accStr :: targetHex :: argStrs =>
    match accStr.toNat?, parseDigestHex? targetHex with
    | some acc, some ta =>
      match ctx.st.lookupEntry? ta with
      | none => return (ctx, "ERR entrypoint not loaded", false, false)
      | some (mod, entry) =>
        let isStep := entry.kind == .monadicStep
        let isActor := entry.kind == .actor
        let isBlob := isStep || isActor
        let mut regArgs : Array UInt64 := #[]
        let argBlob := if isBlob then String.intercalate "\n" argStrs else ""
        if !isBlob then
          for s in argStrs do
            match s.toNat? with
            | some n => regArgs := regArgs.push (UInt64.ofNat n)
            | none => return (ctx, s!"ERR invalid numeric spawn arg '{s}'", false, false)
        let stackSz : Nat := if isBlob then 262144 else 65536
        let (st1, resp1) := ctx.st.step (.spawnEntry none acc ta [] 10000 0 stackSz)
        match resp1 with
        | .sipSpawned childSid =>
          -- Allocate an initial private slab (`cls = 1`) for the SIP's `r15 = ctx` block.
          let (st2, resp2) := st1.step (.allocSlab childSid 1)
          match resp2 with
          | .slabAllocated ctxSlabId =>
            tenderSlabProtect (UInt64.ofNat ctxSlabId) protRW 1
            let regionBase := slabAddrOfId ctx.poolBase ctxSlabId
            let entryAddr := mod.codeBase + UInt64.ofNat entry.textOffset.toNat
            let initOff := (ctx.initOffsets.find? (fun p => p.1 == mod.id)).map (·.2) |>.getD 0
            let initAddr :=
              if initOff != entry.textOffset && (isBlob || initOff != 0) then
                mod.codeBase + UInt64.ofNat initOff.toNat
              else 0
            let a0 := regArgs[0]?.getD 0
            let a1 := regArgs[1]?.getD 0
            let a2 := if isBlob then UInt64.ofNat acc else regArgs[2]?.getD 0
            let a3 := regArgs[3]?.getD 0
            let a4 := regArgs[4]?.getD 0
            let kindTag : UInt64 := if isActor then 3 else if isStep then 2 else 0
            let stBase ← tenderPrepareSip (UInt64.ofNat childSid) entryAddr initAddr regionBase
              (UInt64.ofNat stackSz) a0 a1 a2 a3 a4 kindTag argBlob
            if stBase == 0 then
              let (stRoll, _) := st2.step (.killSip childSid .oom)
              syncFreedSlabs st2 stRoll
              return ({ ctx with st := stRoll }, "ERR failed to allocate coroutine stack", false, false)
            let ctx' := { ctx with st := st2, ctxSlabs := (childSid, ctxSlabId) :: ctx.ctxSlabs }
            return (ctx', s!"OK SPAWNED sip={childSid} account={acc} codeId={mod.id} ctxSlab={ctxSlabId}", true, false)
          | .rejected reason =>
            let (stRoll, _) := st1.step (.killSip childSid .oom)
            return ({ ctx with st := stRoll }, s!"ERR initial ctx slab failed: {reason}", false, false)
          | _ => return (ctx, "ERR unexpected slab alloc response", false, false)
        | .rejected reason => return (ctx, s!"ERR spawn rejected: {reason}", false, false)
        | _ => return (ctx, "ERR unexpected spawn response", false, false)
    | _, _ => return (ctx, "ERR usage: SPAWN <account> <targetHex64> [u64_args...]", false, false)

  | ["SPAWNPAIR", accStr, sTargetHex, rTargetHex, taHex, capStr] =>
    match accStr.toNat?, parseDigestHex? sTargetHex, parseDigestHex? rTargetHex,
          parseDigestHex? taHex, capStr.toNat? with
    | some acc, some sTa, some rTa, some chanTa, some cap =>
      match ctx.st.lookupEntry? sTa, ctx.st.lookupEntry? rTa with
      | some (sMod, sEntry), some (rMod, rEntry) =>
        let sStep := sEntry.kind == .monadicStep
        let rStep := rEntry.kind == .monadicStep
        let sStackSz : Nat := if sStep then 262144 else 65536
        let rStackSz : Nat := if rStep then 262144 else 65536
        let (st1, resp1) := ctx.st.step (.spawnEntry none acc sTa [] 10000 0 sStackSz)
        match resp1 with
        | .sipSpawned sSid =>
          let (st2, resp2) := st1.step (.spawnEntry none acc rTa [] 10000 0 rStackSz)
          match resp2 with
          | .sipSpawned rSid =>
            let (st3, resp3) := st2.step (.openChannel sSid rSid chanTa cap)
            match resp3 with
            | .chanOpened cid =>
              let (st4, resp4) := st3.step (.allocSlab sSid 1)
              let (st5, resp5) := st4.step (.allocSlab rSid 1)
              match resp4, resp5 with
              | .slabAllocated sCtx, .slabAllocated rCtx =>
                tenderSlabProtect (UInt64.ofNat sCtx) protRW 1
                tenderSlabProtect (UInt64.ofNat rCtx) protRW 1
                let sBase := slabAddrOfId ctx.poolBase sCtx
                let rBase := slabAddrOfId ctx.poolBase rCtx
                let sEntryAddr := sMod.codeBase + UInt64.ofNat sEntry.textOffset.toNat
                let rEntryAddr := rMod.codeBase + UInt64.ofNat rEntry.textOffset.toNat
                let sInitOff := (ctx.initOffsets.find? (fun p => p.1 == sMod.id)).map (·.2) |>.getD 0
                let rInitOff := (ctx.initOffsets.find? (fun p => p.1 == rMod.id)).map (·.2) |>.getD 0
                let sInit := if sInitOff != sEntry.textOffset && (sStep || sInitOff != 0) then sMod.codeBase + UInt64.ofNat sInitOff.toNat else 0
                let rInit := if rInitOff != rEntry.textOffset && (rStep || rInitOff != 0) then rMod.codeBase + UInt64.ofNat rInitOff.toNat else 0
                let sb1 ← tenderPrepareSip (UInt64.ofNat sSid) sEntryAddr sInit sBase
                  (UInt64.ofNat sStackSz) (UInt64.ofNat cid) (UInt64.ofNat rSid) (UInt64.ofNat acc) 0 0
                  (if sStep then 2 else 0) (if sStep then digestToHex chanTa else "")
                let sb2 ← tenderPrepareSip (UInt64.ofNat rSid) rEntryAddr rInit rBase
                  (UInt64.ofNat rStackSz) (UInt64.ofNat cid) (UInt64.ofNat sSid) (UInt64.ofNat acc) 0 0
                  (if rStep then 2 else 0) (if rStep then digestToHex chanTa else "")
                if sb1 == 0 || sb2 == 0 then
                  let (stK1, _) := st5.step (.killSip sSid .oom)
                  let (stK2, _) := stK1.step (.killSip rSid .oom)
                  syncFreedSlabs st5 stK2
                  return ({ ctx with st := stK2 }, "ERR failed to allocate pair coroutine stacks", false, false)
                let ctx' :=
                  { ctx with
                    st := st5
                    ctxSlabs := (sSid, sCtx) :: (rSid, rCtx) :: ctx.ctxSlabs }
                return (ctx', s!"OK SPAWNPAIR sender={sSid} receiver={rSid} chan={cid} cap={cap}", true, false)
              | _, _ =>
                let (stK1, _) := st5.step (.killSip sSid .oom)
                let (stK2, _) := stK1.step (.killSip rSid .oom)
                syncFreedSlabs st5 stK2
                return ({ ctx with st := stK2 }, "ERR pair initial ctx slab allocation failed", false, false)
            | .rejected r =>
              let (stK1, _) := st2.step (.killSip sSid .oom)
              let (stK2, _) := stK1.step (.killSip rSid .oom)
              return ({ ctx with st := stK2 }, s!"ERR openChannel failed: {r}", false, false)
            | _ => return (ctx, "ERR unexpected openChannel response", false, false)
          | .rejected r =>
            let (stK, _) := st1.step (.killSip sSid .oom)
            return ({ ctx with st := stK }, s!"ERR receiver spawn failed: {r}", false, false)
          | _ => return (ctx, "ERR unexpected receiver spawn response", false, false)
        | .rejected r => return (ctx, s!"ERR sender spawn failed: {r}", false, false)
        | _ => return (ctx, "ERR unexpected sender spawn response", false, false)
      | _, _ => return (ctx, "ERR sender or receiver entrypoint not loaded", false, false)
    | _, _, _, _, _ => return (ctx, "ERR usage: SPAWNPAIR <acc> <senderHex64> <recvHex64> <typeHex64> <cap>", false, false)

  | "SPAWNBIDIR" :: accStr :: aTargetHex :: bTargetHex :: reqTaHex :: respTaHex :: capStr :: extraArgs =>
    match accStr.toNat?, parseDigestHex? aTargetHex, parseDigestHex? bTargetHex,
          parseDigestHex? reqTaHex, parseDigestHex? respTaHex, capStr.toNat? with
    | some acc, some aTa, some bTa, some reqTa, some respTa, some cap =>
      match ctx.st.lookupEntry? aTa, ctx.st.lookupEntry? bTa with
      | some (aMod, aEntry), some (bMod, bEntry) =>
        let aStep := aEntry.kind == .monadicStep
        let bStep := bEntry.kind == .monadicStep
        let aActor := aEntry.kind == .actor
        let bActor := bEntry.kind == .actor
        let aBlob := aStep || aActor
        let bBlob := bStep || bActor
        let aStackSz : Nat := if aBlob then 262144 else 65536
        let bStackSz : Nat := if bBlob then 262144 else 65536
        let (st1, resp1) := ctx.st.step (.spawnEntry none acc aTa [] 10000 0 aStackSz)
        match resp1 with
        | .sipSpawned aSid =>
          let (st2, resp2) := st1.step (.spawnEntry none acc bTa [] 10000 0 bStackSz)
          match resp2 with
          | .sipSpawned bSid =>
            let (st3, resp3) := st2.step (.openChannel aSid bSid reqTa cap)
            let (st4, resp4) := st3.step (.openChannel bSid aSid respTa cap)
            match resp3, resp4 with
            | .chanOpened reqCid, .chanOpened respCid =>
              let (st5, rAllocA) := st4.step (.allocSlab aSid 1)
              let (st6, rAllocB) := st5.step (.allocSlab bSid 1)
              match rAllocA, rAllocB with
              | .slabAllocated aCtx, .slabAllocated bCtx =>
                tenderSlabProtect (UInt64.ofNat aCtx) protRW 1
                tenderSlabProtect (UInt64.ofNat bCtx) protRW 1
                let aBase := slabAddrOfId ctx.poolBase aCtx
                let bBase := slabAddrOfId ctx.poolBase bCtx
                let aEntryAddr := aMod.codeBase + UInt64.ofNat aEntry.textOffset.toNat
                let bEntryAddr := bMod.codeBase + UInt64.ofNat bEntry.textOffset.toNat
                let aInitOff := (ctx.initOffsets.find? (fun p => p.1 == aMod.id)).map (·.2) |>.getD 0
                let bInitOff := (ctx.initOffsets.find? (fun p => p.1 == bMod.id)).map (·.2) |>.getD 0
                let aInit := if aInitOff != aEntry.textOffset && (aBlob || aInitOff != 0) then aMod.codeBase + UInt64.ofNat aInitOff.toNat else 0
                let bInit := if bInitOff != bEntry.textOffset && (bBlob || bInitOff != 0) then bMod.codeBase + UInt64.ofNat bInitOff.toNat else 0
                let extraLines := if extraArgs.isEmpty then "" else "\n" ++ String.intercalate "\n" extraArgs
                let bidirBlob := digestToHex reqTa ++ "\n" ++ digestToHex respTa ++ extraLines
                let aKind : UInt64 := if aActor then 3 else if aStep then 2 else 0
                let bKind : UInt64 := if bActor then 3 else if bStep then 2 else 0
                let sb1 ← tenderPrepareSip (UInt64.ofNat aSid) aEntryAddr aInit aBase
                  (UInt64.ofNat aStackSz) (UInt64.ofNat reqCid) (UInt64.ofNat respCid) (UInt64.ofNat acc) 0 0
                  aKind (if aBlob then bidirBlob else "")
                let sb2 ← tenderPrepareSip (UInt64.ofNat bSid) bEntryAddr bInit bBase
                  (UInt64.ofNat bStackSz) (UInt64.ofNat reqCid) (UInt64.ofNat respCid) (UInt64.ofNat acc) 0 0
                  bKind (if bBlob then bidirBlob else "")
                if sb1 == 0 || sb2 == 0 then
                  let (stK1, _) := st6.step (.killSip aSid .oom)
                  let (stK2, _) := stK1.step (.killSip bSid .oom)
                  syncFreedSlabs st6 stK2
                  return ({ ctx with st := stK2 }, "ERR failed to allocate bidir coroutine stacks", false, false)
                let ctx' :=
                  { ctx with
                    st := st6
                    ctxSlabs := (aSid, aCtx) :: (bSid, bCtx) :: ctx.ctxSlabs }
                return (ctx', s!"OK SPAWNBIDIR client={aSid} server={bSid} reqChan={reqCid} respChan={respCid}", true, false)
              | _, _ =>
                let (stK1, _) := st6.step (.killSip aSid .oom)
                let (stK2, _) := stK1.step (.killSip bSid .oom)
                syncFreedSlabs st6 stK2
                return ({ ctx with st := stK2 }, "ERR bidir ctx slab allocation failed", false, false)
            | _, _ =>
              let (stK1, _) := st4.step (.killSip aSid .oom)
              let (stK2, _) := stK1.step (.killSip bSid .oom)
              return ({ ctx with st := stK2 }, "ERR bidir openChannel failed", false, false)
          | .rejected r =>
            let (stK, _) := st1.step (.killSip aSid .oom)
            return ({ ctx with st := stK }, s!"ERR server spawn failed: {r}", false, false)
          | _ => return (ctx, "ERR unexpected server spawn response", false, false)
        | .rejected r => return (ctx, s!"ERR client spawn failed: {r}", false, false)
        | _ => return (ctx, "ERR unexpected client spawn response", false, false)
      | _, _ => return (ctx, "ERR client or server entrypoint not loaded", false, false)
    | _, _, _, _, _, _ => return (ctx, "ERR usage: SPAWNBIDIR <acc> <clientHex64> <serverHex64> <reqTypeHex64> <respTypeHex64> <cap>", false, false)

  | ["SPAWNFS", accStr, fsHex] =>
    match accStr.toNat?, parseDigestHex? fsHex with
    | some acc, some fsTa =>
      match ctx.st.lookupEntry? fsTa with
      | none => return (ctx, "ERR fs entrypoint not loaded", false, false)
      | some (mod, entry) =>
        let isStep := entry.kind == .monadicStep
        let isActor := entry.kind == .actor
        let isBlob := isStep || isActor
        let stackSz : Nat := if isBlob then 262144 else 131072
        let (st1, resp1) := ctx.st.step (.spawnEntry none acc fsTa [] 10000 0 stackSz)
        match resp1 with
        | .sipSpawned fsSid =>
          let (st2, rGrant) := st1.step (.grantFsMount fsSid)
          match rGrant with
          | .ok =>
            let (st3, rAlloc) := st2.step (.allocSlab fsSid 1)
            match rAlloc with
            | .slabAllocated fsCtx =>
              tenderSlabProtect (UInt64.ofNat fsCtx) protRW 1
              let fsBase := slabAddrOfId ctx.poolBase fsCtx
              let entryAddr := mod.codeBase + UInt64.ofNat entry.textOffset.toNat
              let initOff := (ctx.initOffsets.find? (fun p => p.1 == mod.id)).map (·.2) |>.getD 0
              let initAddr :=
                if initOff != entry.textOffset && (isBlob || initOff != 0) then
                  mod.codeBase + UInt64.ofNat initOff.toNat
                else 0
              let kindTag : UInt64 := if isActor then 3 else if isStep then 2 else 0
              syncFsHolder st3
              let stBase ← tenderPrepareSip (UInt64.ofNat fsSid) entryAddr initAddr fsBase
                (UInt64.ofNat stackSz)
                (if isBlob then 0 else UInt64.ofNat acc) 0
                (if isBlob then UInt64.ofNat acc else 0) 0 0 kindTag ""
              if stBase == 0 then
                let (stRoll, _) := st3.step (.killSip fsSid .oom)
                syncFreedSlabs st3 stRoll
                syncFsHolder stRoll
                return ({ ctx with st := stRoll }, "ERR failed to allocate fs coroutine stack", false, false)
              let ctx' := { ctx with st := st3, ctxSlabs := (fsSid, fsCtx) :: ctx.ctxSlabs }
              return (ctx', s!"OK SPAWNFS sip={fsSid} account={acc} codeId={mod.id}", true, false)
            | _ =>
              let (stRoll, _) := st2.step (.killSip fsSid .oom)
              syncFsHolder stRoll
              return ({ ctx with st := stRoll }, "ERR fs ctx slab failed", false, false)
          | .rejected reason =>
            let (stRoll, _) := st1.step (.killSip fsSid .oom)
            return ({ ctx with st := stRoll }, s!"ERR grantFsMount rejected: {reason}", false, false)
          | _ =>
            let (stRoll, _) := st1.step (.killSip fsSid .oom)
            return ({ ctx with st := stRoll }, "ERR unexpected grantFsMount response", false, false)
        | .rejected reason => return (ctx, s!"ERR spawn fs rejected: {reason}", false, false)
        | _ => return (ctx, "ERR unexpected spawn fs response", false, false)
    | _, _ => return (ctx, "ERR usage: SPAWNFS <acc> <fsHex64>", false, false)

  | "SPAWNFSBIDIR" :: accStr :: aTargetHex :: bTargetHex :: reqTaHex :: respTaHex :: capStr :: extraArgs =>
    match accStr.toNat?, parseDigestHex? aTargetHex, parseDigestHex? bTargetHex,
          parseDigestHex? reqTaHex, parseDigestHex? respTaHex, capStr.toNat? with
    | some acc, some aTa, some bTa, some reqTa, some respTa, some cap =>
      match ctx.st.lookupEntry? aTa, ctx.st.lookupEntry? bTa with
      | some (aMod, aEntry), some (bMod, bEntry) =>
        let aStep := aEntry.kind == .monadicStep
        let bStep := bEntry.kind == .monadicStep
        let aActor := aEntry.kind == .actor
        let bActor := bEntry.kind == .actor
        let aBlob := aStep || aActor
        let bBlob := bStep || bActor
        let aStackSz : Nat := if aBlob then 262144 else 65536
        let bStackSz : Nat := if bBlob then 262144 else 131072
        let (st1, resp1) := ctx.st.step (.spawnEntry none acc aTa [] 10000 0 aStackSz)
        match resp1 with
        | .sipSpawned aSid =>
          let (st2, resp2) := st1.step (.spawnEntry none acc bTa [] 10000 0 bStackSz)
          match resp2 with
          | .sipSpawned bSid =>
            let (st2g, rGrant) := st2.step (.grantFsMount bSid)
            match rGrant with
            | .ok =>
              let (st3, resp3) := st2g.step (.openChannel aSid bSid reqTa cap)
              let (st4, resp4) := st3.step (.openChannel bSid aSid respTa cap)
              match resp3, resp4 with
              | .chanOpened reqCid, .chanOpened respCid =>
                let (st5, rAllocA) := st4.step (.allocSlab aSid 1)
                let (st6, rAllocB) := st5.step (.allocSlab bSid 1)
                match rAllocA, rAllocB with
                | .slabAllocated aCtx, .slabAllocated bCtx =>
                  tenderSlabProtect (UInt64.ofNat aCtx) protRW 1
                  tenderSlabProtect (UInt64.ofNat bCtx) protRW 1
                  let aBase := slabAddrOfId ctx.poolBase aCtx
                  let bBase := slabAddrOfId ctx.poolBase bCtx
                  let aEntryAddr := aMod.codeBase + UInt64.ofNat aEntry.textOffset.toNat
                  let bEntryAddr := bMod.codeBase + UInt64.ofNat bEntry.textOffset.toNat
                  let aInitOff := (ctx.initOffsets.find? (fun p => p.1 == aMod.id)).map (·.2) |>.getD 0
                  let bInitOff := (ctx.initOffsets.find? (fun p => p.1 == bMod.id)).map (·.2) |>.getD 0
                  let aInit := if aInitOff != aEntry.textOffset && (aBlob || aInitOff != 0) then aMod.codeBase + UInt64.ofNat aInitOff.toNat else 0
                  let bInit := if bInitOff != bEntry.textOffset && (bBlob || bInitOff != 0) then bMod.codeBase + UInt64.ofNat bInitOff.toNat else 0
                  let extraLines := if extraArgs.isEmpty then "" else "\n" ++ String.intercalate "\n" extraArgs
                  let fsBlob := digestToHex reqTa ++ "\n" ++ digestToHex respTa
                  let clientBlob := fsBlob ++ extraLines
                  let aKind : UInt64 := if aActor then 3 else if aStep then 2 else 0
                  let bKind : UInt64 := if bActor then 3 else if bStep then 2 else 0
                  syncFsHolder st6
                  let sb1 ← tenderPrepareSip (UInt64.ofNat aSid) aEntryAddr aInit aBase
                    (UInt64.ofNat aStackSz) (UInt64.ofNat reqCid) (UInt64.ofNat respCid) (UInt64.ofNat acc) 0 0
                    aKind (if aBlob then clientBlob else "")
                  let sb2 ← tenderPrepareSip (UInt64.ofNat bSid) bEntryAddr bInit bBase
                    (UInt64.ofNat bStackSz) (UInt64.ofNat reqCid) (UInt64.ofNat respCid) (UInt64.ofNat acc) 0 0
                    bKind (if bBlob then fsBlob else "")
                  if sb1 == 0 || sb2 == 0 then
                    let (stK1, _) := st6.step (.killSip aSid .oom)
                    let (stK2, _) := stK1.step (.killSip bSid .oom)
                    syncFreedSlabs st6 stK2
                    syncFsHolder stK2
                    if sb1 != 0 then tenderDestroySip (UInt64.ofNat aSid)
                    if sb2 != 0 then tenderDestroySip (UInt64.ofNat bSid)
                    return ({ ctx with st := stK2 }, "ERR failed to allocate fs-bidir coroutine stacks", false, false)
                  let ctx' :=
                    { ctx with
                      st := st6
                      ctxSlabs := (aSid, aCtx) :: (bSid, bCtx) :: ctx.ctxSlabs }
                  return (ctx', s!"OK SPAWNFSBIDIR client={aSid} fsSip={bSid} reqChan={reqCid} respChan={respCid}", true, false)
                | _, _ =>
                  let (stK1, _) := st6.step (.killSip aSid .oom)
                  let (stK2, _) := stK1.step (.killSip bSid .oom)
                  syncFreedSlabs st6 stK2
                  syncFsHolder stK2
                  return ({ ctx with st := stK2 }, "ERR fs-bidir ctx slab allocation failed", false, false)
              | _, _ =>
                let (stK1, _) := st4.step (.killSip aSid .oom)
                let (stK2, _) := stK1.step (.killSip bSid .oom)
                syncFsHolder stK2
                return ({ ctx with st := stK2 }, "ERR fs-bidir openChannel failed", false, false)
            | .rejected reason =>
              let (stK1, _) := st2.step (.killSip aSid .oom)
              let (stK2, _) := stK1.step (.killSip bSid .oom)
              return ({ ctx with st := stK2 }, s!"ERR grantFsMount rejected: {reason}", false, false)
            | _ =>
              let (stK1, _) := st2.step (.killSip aSid .oom)
              let (stK2, _) := stK1.step (.killSip bSid .oom)
              return ({ ctx with st := stK2 }, "ERR unexpected grantFsMount response", false, false)
          | .rejected r =>
            let (stK, _) := st1.step (.killSip aSid .oom)
            return ({ ctx with st := stK }, s!"ERR fs server spawn failed: {r}", false, false)
          | _ => return (ctx, "ERR unexpected fs server spawn response", false, false)
        | .rejected r => return (ctx, s!"ERR client spawn failed: {r}", false, false)
        | _ => return (ctx, "ERR unexpected client spawn response", false, false)
      | _, _ => return (ctx, "ERR client or fs server entrypoint not loaded", false, false)
    | _, _, _, _, _, _ => return (ctx, "ERR usage: SPAWNFSBIDIR <acc> <clientHex64> <fsHex64> <reqTypeHex64> <respTypeHex64> <cap>", false, false)

  | ["SPAWNNET", accStr, netHex] =>
    match accStr.toNat?, parseDigestHex? netHex with
    | some acc, some netTa =>
      match ctx.st.lookupEntry? netTa with
      | none => return (ctx, "ERR net entrypoint not loaded", false, false)
      | some (mod, entry) =>
        let (st1, resp1) := ctx.st.step (.spawnEntry none acc netTa [] 10000 0 131072)
        match resp1 with
        | .sipSpawned netSid =>
          let (st2, rGrant) := st1.step (.grantNetDriver netSid)
          match rGrant with
          | .ok =>
            let (st3, rAlloc) := st2.step (.allocSlab netSid 1)
            match rAlloc with
            | .slabAllocated netCtx =>
              tenderSlabProtect (UInt64.ofNat netCtx) protRW 1
              let netBase := slabAddrOfId ctx.poolBase netCtx
              let entryAddr := mod.codeBase + UInt64.ofNat entry.textOffset.toNat
              let initOff := (ctx.initOffsets.find? (fun p => p.1 == mod.id)).map (·.2) |>.getD 0
              let initAddr := if initOff != entry.textOffset && initOff != 0 then mod.codeBase + UInt64.ofNat initOff.toNat else 0
              syncNetHolder st3
              let stBase ← tenderPrepareSip (UInt64.ofNat netSid) entryAddr initAddr netBase
                131072 (UInt64.ofNat acc) 0 0 0 0 0 ""
              if stBase == 0 then
                let (stRoll, _) := st3.step (.killSip netSid .oom)
                syncFreedSlabs st3 stRoll
                syncNetHolder stRoll
                return ({ ctx with st := stRoll }, "ERR failed to allocate net coroutine stack", false, false)
              let ctx' := { ctx with st := st3, ctxSlabs := (netSid, netCtx) :: ctx.ctxSlabs }
              return (ctx', s!"OK SPAWNNET sip={netSid} account={acc} codeId={mod.id}", true, false)
            | _ =>
              let (stRoll, _) := st2.step (.killSip netSid .oom)
              syncNetHolder stRoll
              return ({ ctx with st := stRoll }, "ERR net ctx slab failed", false, false)
          | .rejected reason =>
            let (stRoll, _) := st1.step (.killSip netSid .oom)
            return ({ ctx with st := stRoll }, s!"ERR grantNetDriver rejected: {reason}", false, false)
          | _ =>
            let (stRoll, _) := st1.step (.killSip netSid .oom)
            return ({ ctx with st := stRoll }, "ERR unexpected grantNetDriver response", false, false)
        | .rejected reason => return (ctx, s!"ERR spawn net rejected: {reason}", false, false)
        | _ => return (ctx, "ERR unexpected spawn net response", false, false)
    | _, _ => return (ctx, "ERR usage: SPAWNNET <acc> <netHex64>", false, false)

  | "SPAWNNETBIDIR" :: accStr :: aTargetHex :: bTargetHex :: reqTaHex :: respTaHex :: capStr :: extraArgs =>
    match accStr.toNat?, parseDigestHex? aTargetHex, parseDigestHex? bTargetHex,
          parseDigestHex? reqTaHex, parseDigestHex? respTaHex, capStr.toNat? with
    | some acc, some aTa, some bTa, some reqTa, some respTa, some cap =>
      match ctx.st.lookupEntry? aTa, ctx.st.lookupEntry? bTa with
      | some (aMod, aEntry), some (bMod, bEntry) =>
        let aStep := aEntry.kind == .monadicStep
        let aActor := aEntry.kind == .actor
        let aBlob := aStep || aActor
        let aStackSz : Nat := if aBlob then 262144 else 65536
        let (st1, resp1) := ctx.st.step (.spawnEntry none acc aTa [] 10000 0 aStackSz)
        match resp1 with
        | .sipSpawned aSid =>
          let (st2, resp2) := st1.step (.spawnEntry none acc bTa [] 10000 0 131072)
          match resp2 with
          | .sipSpawned bSid =>
            let (st2g, rGrant) := st2.step (.grantNetDriver bSid)
            match rGrant with
            | .ok =>
              let (st3, resp3) := st2g.step (.openChannel aSid bSid reqTa cap)
              let (st4, resp4) := st3.step (.openChannel bSid aSid respTa cap)
              match resp3, resp4 with
              | .chanOpened reqCid, .chanOpened respCid =>
                let (st5, rAllocA) := st4.step (.allocSlab aSid 1)
                let (st6, rAllocB) := st5.step (.allocSlab bSid 1)
                match rAllocA, rAllocB with
                | .slabAllocated aCtx, .slabAllocated bCtx =>
                  tenderSlabProtect (UInt64.ofNat aCtx) protRW 1
                  tenderSlabProtect (UInt64.ofNat bCtx) protRW 1
                  let aBase := slabAddrOfId ctx.poolBase aCtx
                  let bBase := slabAddrOfId ctx.poolBase bCtx
                  let aEntryAddr := aMod.codeBase + UInt64.ofNat aEntry.textOffset.toNat
                  let bEntryAddr := bMod.codeBase + UInt64.ofNat bEntry.textOffset.toNat
                  let aInitOff := (ctx.initOffsets.find? (fun p => p.1 == aMod.id)).map (·.2) |>.getD 0
                  let bInitOff := (ctx.initOffsets.find? (fun p => p.1 == bMod.id)).map (·.2) |>.getD 0
                  let aInit := if aInitOff != aEntry.textOffset && (aBlob || aInitOff != 0) then aMod.codeBase + UInt64.ofNat aInitOff.toNat else 0
                  let bInit := if bInitOff != bEntry.textOffset && bInitOff != 0 then bMod.codeBase + UInt64.ofNat bInitOff.toNat else 0
                  let extraLines := if extraArgs.isEmpty then "" else "\n" ++ String.intercalate "\n" extraArgs
                  let bidirBlob := digestToHex reqTa ++ "\n" ++ digestToHex respTa ++ extraLines
                  let aKind : UInt64 := if aActor then 3 else if aStep then 2 else 0
                  syncNetHolder st6
                  let sb1 ← tenderPrepareSip (UInt64.ofNat aSid) aEntryAddr aInit aBase
                    (UInt64.ofNat aStackSz) (UInt64.ofNat reqCid) (UInt64.ofNat respCid) (UInt64.ofNat acc) 0 0
                    aKind (if aBlob then bidirBlob else "")
                  let sb2 ← tenderPrepareSip (UInt64.ofNat bSid) bEntryAddr bInit bBase
                    131072 (UInt64.ofNat reqCid) (UInt64.ofNat respCid) (UInt64.ofNat acc) 0 0 0 ""
                  if sb1 == 0 || sb2 == 0 then
                    let (stK1, _) := st6.step (.killSip aSid .oom)
                    let (stK2, _) := stK1.step (.killSip bSid .oom)
                    syncFreedSlabs st6 stK2
                    syncNetHolder stK2
                    if sb1 != 0 then tenderDestroySip (UInt64.ofNat aSid)
                    if sb2 != 0 then tenderDestroySip (UInt64.ofNat bSid)
                    return ({ ctx with st := stK2 }, "ERR failed to allocate net-bidir coroutine stacks", false, false)
                  let ctx' :=
                    { ctx with
                      st := st6
                      ctxSlabs := (aSid, aCtx) :: (bSid, bCtx) :: ctx.ctxSlabs }
                  return (ctx', s!"OK SPAWNNETBIDIR client={aSid} netSip={bSid} reqChan={reqCid} respChan={respCid}", true, false)
                | _, _ =>
                  let (stK1, _) := st6.step (.killSip aSid .oom)
                  let (stK2, _) := stK1.step (.killSip bSid .oom)
                  syncFreedSlabs st6 stK2
                  syncNetHolder stK2
                  return ({ ctx with st := stK2 }, "ERR net-bidir ctx slab allocation failed", false, false)
              | _, _ =>
                let (stK1, _) := st4.step (.killSip aSid .oom)
                let (stK2, _) := stK1.step (.killSip bSid .oom)
                syncNetHolder stK2
                return ({ ctx with st := stK2 }, "ERR net-bidir openChannel failed", false, false)
            | .rejected reason =>
              let (stK1, _) := st2.step (.killSip aSid .oom)
              let (stK2, _) := stK1.step (.killSip bSid .oom)
              return ({ ctx with st := stK2 }, s!"ERR grantNetDriver rejected: {reason}", false, false)
            | _ =>
              let (stK1, _) := st2.step (.killSip aSid .oom)
              let (stK2, _) := stK1.step (.killSip bSid .oom)
              return ({ ctx with st := stK2 }, "ERR unexpected grantNetDriver response", false, false)
          | .rejected r =>
            let (stK, _) := st1.step (.killSip aSid .oom)
            return ({ ctx with st := stK }, s!"ERR net server spawn failed: {r}", false, false)
          | _ => return (ctx, "ERR unexpected net server spawn response", false, false)
        | .rejected r => return (ctx, s!"ERR client spawn failed: {r}", false, false)
        | _ => return (ctx, "ERR unexpected client spawn response", false, false)
      | _, _ => return (ctx, "ERR client or net server entrypoint not loaded", false, false)
    | _, _, _, _, _, _ => return (ctx, "ERR usage: SPAWNNETBIDIR <acc> <clientHex64> <netHex64> <reqTypeHex64> <respTypeHex64> <cap>", false, false)

  | ["SPAWNGPU", accStr, gpuHex] =>
    match accStr.toNat?, parseDigestHex? gpuHex with
    | some acc, some gpuTa =>
      match ctx.st.lookupEntry? gpuTa with
      | none => return (ctx, "ERR gpu entrypoint not loaded", false, false)
      | some (mod, entry) =>
        let (st1, resp1) := ctx.st.step (.spawnEntry none acc gpuTa [] 10000 0 131072)
        match resp1 with
        | .sipSpawned gpuSid =>
          let (st2, rGrant) := st1.step (.grantGpuDevice gpuSid)
          match rGrant with
          | .ok =>
            let (st3, rAlloc) := st2.step (.allocSlab gpuSid 1)
            match rAlloc with
            | .slabAllocated gpuCtx =>
              tenderSlabProtect (UInt64.ofNat gpuCtx) protRW 1
              let gpuBase := slabAddrOfId ctx.poolBase gpuCtx
              let entryAddr := mod.codeBase + UInt64.ofNat entry.textOffset.toNat
              let initOff := (ctx.initOffsets.find? (fun p => p.1 == mod.id)).map (·.2) |>.getD 0
              let initAddr := if initOff != entry.textOffset && initOff != 0 then mod.codeBase + UInt64.ofNat initOff.toNat else 0
              syncGpuHolder st3
              let stBase ← tenderPrepareSip (UInt64.ofNat gpuSid) entryAddr initAddr gpuBase
                131072 (UInt64.ofNat acc) 0 0 0 0 0 ""
              if stBase == 0 then
                let (stRoll, _) := st3.step (.killSip gpuSid .oom)
                syncFreedSlabs st3 stRoll
                syncGpuHolder stRoll
                return ({ ctx with st := stRoll }, "ERR failed to allocate gpu coroutine stack", false, false)
              let ctx' := { ctx with st := st3, ctxSlabs := (gpuSid, gpuCtx) :: ctx.ctxSlabs }
              return (ctx', s!"OK SPAWNGPU sip={gpuSid} account={acc} codeId={mod.id}", true, false)
            | _ =>
              let (stRoll, _) := st2.step (.killSip gpuSid .oom)
              syncGpuHolder stRoll
              return ({ ctx with st := stRoll }, "ERR gpu ctx slab failed", false, false)
          | .rejected reason =>
            let (stRoll, _) := st1.step (.killSip gpuSid .oom)
            return ({ ctx with st := stRoll }, s!"ERR grantGpuDevice rejected: {reason}", false, false)
          | _ =>
            let (stRoll, _) := st1.step (.killSip gpuSid .oom)
            return ({ ctx with st := stRoll }, "ERR unexpected grantGpuDevice response", false, false)
        | .rejected reason => return (ctx, s!"ERR spawn gpu rejected: {reason}", false, false)
        | _ => return (ctx, "ERR unexpected spawn gpu response", false, false)
    | _, _ => return (ctx, "ERR usage: SPAWNGPU <acc> <gpuHex64>", false, false)

  | "SPAWNGPUBIDIR" :: accStr :: aTargetHex :: bTargetHex :: reqTaHex :: respTaHex :: capStr :: extraArgs =>
    match accStr.toNat?, parseDigestHex? aTargetHex, parseDigestHex? bTargetHex,
          parseDigestHex? reqTaHex, parseDigestHex? respTaHex, capStr.toNat? with
    | some acc, some aTa, some bTa, some reqTa, some respTa, some cap =>
      match ctx.st.lookupEntry? aTa, ctx.st.lookupEntry? bTa with
      | some (aMod, aEntry), some (bMod, bEntry) =>
        let aStep := aEntry.kind == .monadicStep
        let aActor := aEntry.kind == .actor
        let aBlob := aStep || aActor
        let aStackSz : Nat := if aBlob then 262144 else 65536
        let (st1, resp1) := ctx.st.step (.spawnEntry none acc aTa [] 10000 0 aStackSz)
        match resp1 with
        | .sipSpawned aSid =>
          let (st2, resp2) := st1.step (.spawnEntry none acc bTa [] 10000 0 131072)
          match resp2 with
          | .sipSpawned bSid =>
            let (st2g, rGrant) := st2.step (.grantGpuDevice bSid)
            match rGrant with
            | .ok =>
              let (st3, resp3) := st2g.step (.openChannel aSid bSid reqTa cap)
              let (st4, resp4) := st3.step (.openChannel bSid aSid respTa cap)
              match resp3, resp4 with
              | .chanOpened reqCid, .chanOpened respCid =>
                let (st5, rAllocA) := st4.step (.allocSlab aSid 1)
                let (st6, rAllocB) := st5.step (.allocSlab bSid 1)
                match rAllocA, rAllocB with
                | .slabAllocated aCtx, .slabAllocated bCtx =>
                  tenderSlabProtect (UInt64.ofNat aCtx) protRW 1
                  tenderSlabProtect (UInt64.ofNat bCtx) protRW 1
                  let aBase := slabAddrOfId ctx.poolBase aCtx
                  let bBase := slabAddrOfId ctx.poolBase bCtx
                  let aEntryAddr := aMod.codeBase + UInt64.ofNat aEntry.textOffset.toNat
                  let bEntryAddr := bMod.codeBase + UInt64.ofNat bEntry.textOffset.toNat
                  let aInitOff := (ctx.initOffsets.find? (fun p => p.1 == aMod.id)).map (·.2) |>.getD 0
                  let bInitOff := (ctx.initOffsets.find? (fun p => p.1 == bMod.id)).map (·.2) |>.getD 0
                  let aInit := if aInitOff != aEntry.textOffset && (aBlob || aInitOff != 0) then aMod.codeBase + UInt64.ofNat aInitOff.toNat else 0
                  let bInit := if bInitOff != bEntry.textOffset && bInitOff != 0 then bMod.codeBase + UInt64.ofNat bInitOff.toNat else 0
                  let extraLines := if extraArgs.isEmpty then "" else "\n" ++ String.intercalate "\n" extraArgs
                  let bidirBlob := digestToHex reqTa ++ "\n" ++ digestToHex respTa ++ extraLines
                  let aKind : UInt64 := if aActor then 3 else if aStep then 2 else 0
                  syncGpuHolder st6
                  let sb1 ← tenderPrepareSip (UInt64.ofNat aSid) aEntryAddr aInit aBase
                    (UInt64.ofNat aStackSz) (UInt64.ofNat reqCid) (UInt64.ofNat respCid) (UInt64.ofNat acc) 0 0
                    aKind (if aBlob then bidirBlob else "")
                  let sb2 ← tenderPrepareSip (UInt64.ofNat bSid) bEntryAddr bInit bBase
                    131072 (UInt64.ofNat reqCid) (UInt64.ofNat respCid) (UInt64.ofNat acc) 0 0 0 ""
                  if sb1 == 0 || sb2 == 0 then
                    let (stK1, _) := st6.step (.killSip aSid .oom)
                    let (stK2, _) := stK1.step (.killSip bSid .oom)
                    syncFreedSlabs st6 stK2
                    syncGpuHolder stK2
                    if sb1 != 0 then tenderDestroySip (UInt64.ofNat aSid)
                    if sb2 != 0 then tenderDestroySip (UInt64.ofNat bSid)
                    return ({ ctx with st := stK2 }, "ERR failed to allocate gpu-bidir coroutine stacks", false, false)
                  let ctx' :=
                    { ctx with
                      st := st6
                      ctxSlabs := (aSid, aCtx) :: (bSid, bCtx) :: ctx.ctxSlabs }
                  return (ctx', s!"OK SPAWNGPUBIDIR client={aSid} gpuSip={bSid} reqChan={reqCid} respChan={respCid}", true, false)
                | _, _ =>
                  let (stK1, _) := st6.step (.killSip aSid .oom)
                  let (stK2, _) := stK1.step (.killSip bSid .oom)
                  syncFreedSlabs st6 stK2
                  syncGpuHolder stK2
                  return ({ ctx with st := stK2 }, "ERR gpu-bidir ctx slab allocation failed", false, false)
              | _, _ =>
                let (stK1, _) := st4.step (.killSip aSid .oom)
                let (stK2, _) := stK1.step (.killSip bSid .oom)
                syncGpuHolder stK2
                return ({ ctx with st := stK2 }, "ERR gpu-bidir openChannel failed", false, false)
            | .rejected reason =>
              let (stK1, _) := st2.step (.killSip aSid .oom)
              let (stK2, _) := stK1.step (.killSip bSid .oom)
              return ({ ctx with st := stK2 }, s!"ERR grantGpuDevice rejected: {reason}", false, false)
            | _ =>
              let (stK1, _) := st2.step (.killSip aSid .oom)
              let (stK2, _) := stK1.step (.killSip bSid .oom)
              return ({ ctx with st := stK2 }, "ERR unexpected grantGpuDevice response", false, false)
          | .rejected r =>
            let (stK, _) := st1.step (.killSip aSid .oom)
            return ({ ctx with st := stK }, s!"ERR gpu server spawn failed: {r}", false, false)
          | _ => return (ctx, "ERR unexpected gpu server spawn response", false, false)
        | .rejected r => return (ctx, s!"ERR client spawn failed: {r}", false, false)
        | _ => return (ctx, "ERR unexpected client spawn response", false, false)
      | _, _ => return (ctx, "ERR client or gpu server entrypoint not loaded", false, false)
    | _, _, _, _, _, _ => return (ctx, "ERR usage: SPAWNGPUBIDIR <acc> <clientHex64> <gpuHex64> <reqTypeHex64> <respTypeHex64> <cap>", false, false)

  | ["KILL", sidStr] =>
    match sidStr.toNat? with
    | some sid =>
      let (st', resp) := ctx.st.step (.killSip sid .monitorKill)
      syncFreedSlabs ctx.st st'
      syncFsHolder st'
      syncNetHolder st'
      syncGpuHolder st'
      tenderDestroySip (UInt64.ofNat sid)
      match resp with
      | .ok => return ({ ctx with st := st' }, s!"OK KILLED sip={sid}", true, false)
      | .rejected r => return (ctx, s!"ERR {r}", false, false)
      | _ => return (ctx, "ERR unexpected kill response", false, false)
    | none => return (ctx, "ERR usage: KILL <sipId>", false, false)

  | ["KILLACC", accStr] =>
    match accStr.toNat? with
    | some acc =>
      let victims := ctx.st.liveAccountSips acc
      let (st', _) := ctx.st.step (.killAccount acc .monitorKill)
      syncFreedSlabs ctx.st st'
      syncFsHolder st'
      syncNetHolder st'
      syncGpuHolder st'
      for v in victims do
        tenderDestroySip (UInt64.ofNat v)
      return ({ ctx with st := st' }, s!"OK KILLED_ACCOUNT acc={acc} count={victims.length}", true, false)
    | none => return (ctx, "ERR usage: KILLACC <accountId>", false, false)

  | ["PS"] =>
    let mut lines : List String :=
      [s!"OK PS cores={ctx.numCores} dispatches={ctx.dispatchCount} yields={ctx.yieldCount} runQueue={ctx.st.sched.runQueue.length}"]
    for r in ctx.st.sched.sips.reverse do
      lines := lines ++ [s!"  sip={r.id} code={r.codeId} acc={r.account} state={repr r.state} entry={digestToHex r.entryAddr}"]
    return (ctx, String.intercalate "\n" lines, false, false)

  | ["MEMSTAT"] =>
    let total := ctx.st.mem.slabs.length
    let free := ctx.st.mem.freeSlabCount
    let frozen := (ctx.st.mem.slabs.filter fun s => match s.owner with | .frozenArena _ => true | _ => false).length
    let transit := (ctx.st.mem.slabs.filter fun s => match s.owner with | .inTransit _ => true | _ => false).length
    let netDma := (ctx.st.mem.slabs.filter fun s => match s.owner with | .netDma _ _ _ => true | _ => false).length
    let gpuDma := (ctx.st.mem.slabs.filter fun s => match s.owner with | .gpuDma _ _ _ => true | _ => false).length
    let priv := total - free - frozen - transit - netDma - gpuDma
    let s := s!"OK MEMSTAT totalSlabs={total} free={free} private={priv} frozen={frozen} inTransit={transit} arenas={ctx.st.mem.arenas.length} channels={ctx.st.ipc.channels.length} modules={ctx.st.codeModules.length} netDma={netDma} gpuDma={gpuDma}"
    return (ctx, s, false, false)

  | _ => return (ctx, s!"ERR unknown command: {line}", false, false)

/-- Main verified Monitor reactor loop running on the single Lean main thread. -/
private def reactorLoop (ctx0 : DaemonCtx) : IO Unit := do
  let mut ctx := ctx0
  let mut running := true
  while running do
    let req ← tenderNextReq ()
    if req.kind == reqShutdown then
      tenderReply req.reqId 0 0 0 0 "" 1
      running := false
    else if req.kind == reqCtlLine then
      let line := String.fromUTF8! req.payload
      let (ctx', replyStr, wake, stop) ← handleCtl ctx line
      ctx := ctx'
      tenderReply req.reqId 0 0 0 0 replyStr (if wake then 1 else 0)
      if stop then running := false
    else if req.kind == reqDispatch then
      let (st', resp) := ctx.st.step (.dispatch req.coreId.toNat)
      match resp with
      | .dispatched sid =>
        ctx := { ctx with st := st', dispatchCount := ctx.dispatchCount + 1 }
        tenderReply req.reqId 1 (UInt64.ofNat sid) 0 0 "" 0
      | _ =>
        tenderReply req.reqId 0 0 0 0 "" 0
    else if req.kind == reqYield then
      let (st', resp) := ctx.st.step (.yieldFuel req.coreId.toNat req.sipId.toNat)
      match resp with
      | .ok =>
        ctx := { ctx with st := st', yieldCount := ctx.yieldCount + 1 }
        tenderReply req.reqId 0 0 0 0 "" 1
      | _ =>
        tenderReply req.reqId (-1) 0 0 0 "" 0
    else if req.kind == reqSlabAlloc then
      let cls := if req.a0.toNat == 0 then 1 else req.a0.toNat
      let (st', resp) := ctx.st.step (.allocSlab req.sipId.toNat cls)
      match resp with
      | .slabAllocated sid =>
        tenderSlabProtect (UInt64.ofNat sid) protRW 1
        ctx := { ctx with st := st' }
        tenderReply req.reqId 0 (slabAddrOfId ctx.poolBase sid) (UInt64.ofNat sid) 0 "" 0
      | _ =>
        tenderReply req.reqId (-12) 0 0 0 "" 0 -- ENOMEM
    else if req.kind == reqSlabFree then
      match slabIdOfAddr ctx.poolBase ctx.numSlabs req.a0 with
      | none => tenderReply req.reqId (-22) 0 0 0 "" 0 -- EINVAL
      | some sid =>
        let (st1, _) := ctx.st.step (.setSlabUsed req.sipId.toNat sid 0)
        let (st2, resp) := st1.step (.freeSlab req.sipId.toNat sid)
        match resp with
        | .ok =>
          syncFreedSlabs ctx.st st2
          ctx := { ctx with st := st2 }
          tenderReply req.reqId 0 0 0 0 "" 0
        | _ => tenderReply req.reqId (-1) 0 0 0 "" 0
    else if req.kind == reqFreezeArena then
      match slabIdOfAddr ctx.poolBase ctx.numSlabs req.a0 with
      | none => tenderReply req.reqId (-22) 0 0 0 "" 0
      | some sid =>
        let ta := bytesToDigest req.payload
        let (st', resp) := ctx.st.step (.freezeSlab req.sipId.toNat sid ta)
        match resp with
        | .arenaFrozen aid =>
          -- Hardware W^X read-only enforcement across all CPU cores!
          tenderSlabProtect (UInt64.ofNat sid) protRead 0
          ctx := { ctx with st := st' }
          tenderReply req.reqId 0 (UInt64.ofNat aid) 0 0 "" 0
        | _ => tenderReply req.reqId (-1) 0 0 0 "" 0
    else if req.kind == reqDropArena then
      let (st', resp) := ctx.st.step (.dropArena req.sipId.toNat req.a0.toNat)
      match resp with
      | .ok =>
        syncFreedSlabs ctx.st st'
        ctx := { ctx with st := st' }
        tenderReply req.reqId 0 0 0 0 "" 0
      | _ => tenderReply req.reqId (-1) 0 0 0 "" 0
    else if req.kind == reqIpcSend then
      -- a0 = chanId, a1 = kind (0=inlineWord, 1=frozen, 2=owned), a2 = arg0, a3 = offset, payload = 32B typeAddr
      let cid := req.a0.toNat
      let kind := req.a1.toNat
      let ta := bytesToDigest req.payload
      let sendErrCode : Int64 :=
        match ctx.st.ipc.find? cid with
        | some ch =>
          if ch.closed then -32 -- EPIPE (receiver exited / channel closed)
          else if ch.queue.length >= ch.capacity && ch.sender == req.sipId.toNat && ch.typeAddr == ta then
            -11 -- EAGAIN (bounded channel full: caller yields for cooperative backpressure!)
          else -1
        | none => -1
      if kind == 0 then
        let (st', resp) := ctx.st.step (.sendWord req.sipId.toNat cid req.a2 ta)
        match resp with
        | .ok =>
          ctx := { ctx with st := st' }
          tenderReply req.reqId 0 0 0 0 "" 1
        | _ => tenderReply req.reqId sendErrCode 0 0 0 "" 0
      else if kind == 1 then
        let (st', resp) := ctx.st.step (.sendFrozen req.sipId.toNat cid req.a2.toNat req.a3.toNat ta)
        match resp with
        | .ok =>
          ctx := { ctx with st := st' }
          tenderReply req.reqId 0 0 0 0 "" 1
        | _ => tenderReply req.reqId sendErrCode 0 0 0 "" 0
      else if kind == 2 then
        match slabIdOfAddr ctx.poolBase ctx.numSlabs req.a2 with
        | none => tenderReply req.reqId (-22) 0 0 0 "" 0
        | some sid =>
          let (st', resp) := ctx.st.step (.sendOwned req.sipId.toNat cid sid req.a3.toNat ta)
          match resp with
          | .ok =>
            -- Revoke hardware access while slab is `.inTransit`!
            tenderSlabProtect (UInt64.ofNat sid) protNone 0
            ctx := { ctx with st := st' }
            tenderReply req.reqId 0 0 0 0 "" 1
          | _ => tenderReply req.reqId sendErrCode 0 0 0 "" 0
      else
        tenderReply req.reqId (-22) 0 0 0 "" 0
    else if req.kind == reqIpcRecv then
      -- a0 = chanId, a1 = recvCls
      let cid := req.a0.toNat
      let recvCls := if req.a1.toNat == 0 then 1 else req.a1.toNat
      let (st', resp) := ctx.st.step (.recvMsg req.sipId.toNat cid recvCls)
      match resp with
      | .msgReceived payload =>
        ctx := { ctx with st := st' }
        match payload with
        | .inlineWord val _ =>
          tenderReply req.reqId 0 0 val 0 "" 0
        | .frozen aid off _ =>
          let ptr := arenaBaseAddr st' ctx.poolBase aid + UInt64.ofNat off
          tenderReply req.reqId 0 1 ptr (UInt64.ofNat aid) "" 0
        | .owned sid off _ =>
          -- Restore hardware RW access for the exclusive new owner!
          tenderSlabProtect (UInt64.ofNat sid) protRW 0
          let ptr := slabAddrOfId ctx.poolBase sid + UInt64.ofNat off
          tenderReply req.reqId 0 2 ptr (UInt64.ofNat sid) "" 0
      | .blocked _ =>
        ctx := { ctx with st := st' }
        tenderReply req.reqId 1 0 0 0 "" 0 -- status=1 => parked in blockedRecv!
      | .chanClosedEmpty =>
        tenderReply req.reqId (-104) 0 0 0 "" 0 -- ECONNRESET
      | _ =>
        tenderReply req.reqId (-1) 0 0 0 "" 0
    else if req.kind == reqExitSip then
      let (st', _) := ctx.st.step (.exitSip req.sipId.toNat (UInt8.ofNat req.a0.toNat))
      syncFreedSlabs ctx.st st'
      syncFsHolder st'
      syncNetHolder st'
      syncGpuHolder st'
      tenderDestroySip req.sipId
      ctx := { ctx with st := st' }
      tenderReply req.reqId 0 0 0 0 "" 1
    else if req.kind == reqLookupEntry then
      let ta := bytesToDigest req.payload
      let (_, resp) := ctx.st.step (.lookupEntryBy req.sipId.toNat ta)
      match resp with
      | .entryFound cid e =>
        tenderReply req.reqId 0 (UInt64.ofNat cid) e.textOffset.toUInt64 0 "" 0
      | .rejected _ =>
        tenderReply req.reqId (-1) 0 0 0 "" 0 -- EPERM
      | _ =>
        tenderReply req.reqId (-2) 0 0 0 "" 0 -- ENOENT
    else if req.kind == reqSpawn then
      let ta := bytesToDigest req.payload
      let acc := req.a0.toNat
      if !ctx.st.sipHasCap req.sipId.toNat (.spawn acc) then
        tenderReply req.reqId (-1) 0 0 0 "" 0 -- EPERM
      else
      match ctx.st.lookupEntry? ta with
      | none =>
        tenderReply req.reqId (-2) 0 0 0 "" 0 -- ENOENT
      | some (mod, entry) =>
        let isStep := entry.kind == .monadicStep
        let stackSz : Nat := if isStep then 262144 else 65536
        let (st1, resp1) := ctx.st.step (.spawnEntry (some req.sipId.toNat) acc ta [] 10000 0 stackSz)
        match resp1 with
        | .sipSpawned childSid =>
          let (st2, resp2) := st1.step (.allocSlab childSid 1)
          match resp2 with
          | .slabAllocated ctxSlabId =>
            tenderSlabProtect (UInt64.ofNat ctxSlabId) protRW 1
            let regionBase := slabAddrOfId ctx.poolBase ctxSlabId
            let entryAddr := mod.codeBase + UInt64.ofNat entry.textOffset.toNat
            let initOff := (ctx.initOffsets.find? (fun p => p.1 == mod.id)).map (·.2) |>.getD 0
            let initAddr :=
              if initOff != entry.textOffset && (isStep || initOff != 0) then
                mod.codeBase + UInt64.ofNat initOff.toNat
              else 0
            let kindTag : UInt64 := if isStep then 2 else 0
            let argBlob : String :=
              if !isStep then ""
              else if req.payload.size > 32 then
                String.fromUTF8! (req.payload.extract 32 req.payload.size)
              else
                let parts : List String :=
                  (if req.a3 != 0 then [toString req.a1.toNat, toString req.a2.toNat, toString req.a3.toNat]
                   else if req.a2 != 0 then [toString req.a1.toNat, toString req.a2.toNat]
                   else [toString req.a1.toNat])
                String.intercalate "\n" parts
            let stBase ← tenderPrepareSip (UInt64.ofNat childSid) entryAddr initAddr regionBase
              (UInt64.ofNat stackSz) req.a1 req.a2 (if isStep then UInt64.ofNat acc else req.a3)
              0 0 kindTag argBlob
            if stBase == 0 then
              let (stRoll, _) := st2.step (.killSip childSid .oom)
              syncFreedSlabs st2 stRoll
              ctx := { ctx with st := stRoll }
              tenderReply req.reqId (-12) 0 0 0 "" 0
            else
              ctx := { ctx with st := st2, ctxSlabs := (childSid, ctxSlabId) :: ctx.ctxSlabs }
              tenderReply req.reqId 0 (UInt64.ofNat childSid) 0 0 "" 1
          | _ =>
            let (stRoll, _) := st1.step (.killSip childSid .oom)
            ctx := { ctx with st := stRoll }
            tenderReply req.reqId (-12) 0 0 0 "" 0 -- ENOMEM
        | _ =>
          tenderReply req.reqId (-1) 0 0 0 "" 0
    else if req.kind == reqKillSip then
      let targetSid := req.a0.toNat
      let (st', resp) := ctx.st.step (.killSipBy req.sipId.toNat targetSid .monitorKill)
      match resp with
      | .ok =>
        syncFreedSlabs ctx.st st'
        syncFsHolder st'
        syncNetHolder st'
        syncGpuHolder st'
        tenderDestroySip req.a0
        ctx := { ctx with st := st' }
        tenderReply req.reqId 0 0 0 0 "" 1
      | .rejected reason =>
        let errCode : Int64 := if reason == "missing kill capability" then -1 else -3
        tenderReply req.reqId errCode 0 0 0 "" 0
      | _ =>
        tenderReply req.reqId (-3) 0 0 0 "" 0 -- ESRCH
    else if req.kind == reqLoadCode then
      match ← admitAndMapBytes ctx (some req.sipId.toNat) req.payload with
      | .ok (ctx', cid, _, _, _) =>
        ctx := ctx'
        tenderReply req.reqId 0 (UInt64.ofNat cid) 0 0 "" 0
      | .error _ =>
        tenderReply req.reqId (-13) 0 0 0 "" 0 -- EACCES / EINVAL
    else if req.kind == reqOpenChan then
      let receiver :=
        if req.a0 == UInt64.ofNat (2 ^ 64 - 1) then req.sipId.toNat else req.a0.toNat
      let cap := req.a1.toNat
      let ta := bytesToDigest req.payload
      let (st', resp) := ctx.st.step (.openChannel req.sipId.toNat receiver ta cap)
      match resp with
      | .chanOpened cid =>
        ctx := { ctx with st := st' }
        tenderReply req.reqId 0 (UInt64.ofNat cid) 0 0 "" 0
      | _ =>
        tenderReply req.reqId (-22) 0 0 0 "" 0
    else if req.kind == reqSpawnTyped then
      let acc := req.a0.toNat
      let nargs := req.a1.toNat
      let capMask := req.a2.toNat
      let childCaps := SipCap.ofMask acc capMask
      let ta := bytesToDigestAt req.payload 0
      if !ctx.st.sipHasCap req.sipId.toNat (.spawn acc) ||
         !ctx.st.sipCanDelegate req.sipId.toNat childCaps then
        tenderReply req.reqId (-1) 0 0 0 "" 0 -- EPERM
      else
      match ctx.st.lookupEntry? ta with
      | none => tenderReply req.reqId (-2) 0 0 0 "" 0
      | some (mod, entry) =>
        -- Deserialize `nargs × 64B` `struct ixos_spawn_arg` entries starting at byte 32.
        let mut parseOk := req.payload.size ≥ 32 + nargs * 64 && nargs ≤ 5
        let mut sargs : List SpawnArg := []
        let mut lastChanOff : Nat := 0
        for i in List.range nargs do
          let base := 32 + i * 64
          let k := (readU64LE req.payload base).toNat
          let a0 := readU64LE req.payload (base + 8)
          let off := (readU64LE req.payload (base + 16)).toNat
          let cls := (readU64LE req.payload (base + 24)).toNat
          let argTa := bytesToDigestAt req.payload (base + 32)
          if k == 0 then
            sargs := sargs ++ [.inlineWord a0 argTa]
          else if k == 1 then
            sargs := sargs ++ [.frozen a0.toNat off argTa]
          else if k == 2 then
            match slabIdOfAddr ctx.poolBase ctx.numSlabs a0 with
            | some sid => sargs := sargs ++ [.owned sid off argTa (if cls == 0 then 1 else cls)]
            | none => parseOk := false
          else if k == 3 then
            lastChanOff := off
            sargs := sargs ++ [.chanSend a0.toNat]
          else if k == 4 then
            sargs := sargs ++ [.chanRecv a0.toNat]
          else
            parseOk := false
        if !parseOk then
          tenderReply req.reqId (-22) 0 0 0 "" 0
        else
          let isPure := entry.kind == .pure
          let isActor := entry.kind == .actor
          let stackSz : Nat := if isPure || isActor then 262144 else 65536
          let (st1, resp1) := ctx.st.step
            (.spawnEntryWithCaps (some req.sipId.toNat) acc ta sargs childCaps 10000 0 stackSz)
          match resp1 with
          | .sipSpawned childSid =>
            let (st2, resp2) := st1.step (.allocSlab childSid 1)
            match resp2 with
            | .slabAllocated ctxSlabId =>
              tenderSlabProtect (UInt64.ofNat ctxSlabId) protRW 1
              let regionBase := slabAddrOfId ctx.poolBase ctxSlabId
              let entryAddr := mod.codeBase + UInt64.ofNat entry.textOffset.toNat
              let initOff := (ctx.initOffsets.find? (fun p => p.1 == mod.id)).map (·.2) |>.getD 0
              let initAddr :=
                if initOff != entry.textOffset && (isPure || isActor || initOff != 0) then
                  mod.codeBase + UInt64.ofNat initOff.toNat
                else 0
              -- Materialize each verified typed SpawnArg into child's entry registers `rsi..r9`!
              let regVals : Array UInt64 := (sargs.map fun sa =>
                match sa with
                | .inlineWord val _   => val
                | .frozen aid off _   => arenaBaseAddr st2 ctx.poolBase aid + UInt64.ofNat off
                | .owned sid off _ _  => slabAddrOfId ctx.poolBase sid + UInt64.ofNat off
                | .chanSend cid       => UInt64.ofNat cid
                | .chanRecv cid       => UInt64.ofNat cid).toArray
              let (kindTag, extraBlob, a2Val, a3Val) : UInt64 × String × UInt64 × UInt64 :=
                if isPure then
                  let (hasReply, replyCid, leanArgs) : Nat × Nat × List SpawnArg :=
                    match sargs.reverse with
                    | .chanSend cid :: revRest => (1, cid, revRest.reverse)
                    | _ => (0, 0, sargs)
                  let retOwned : Nat := if lastChanOff != 0 then 1 else 0
                  let inOwnedSlab : UInt64 :=
                    match leanArgs.head? with
                    | some (.owned sid _ _ _) => slabAddrOfId ctx.poolBase sid
                    | _ => 0
                  let kindOf : SpawnArg → Nat
                    | .inlineWord _ _ => 0
                    | .frozen _ _ _   => 1
                    | .owned _ _ _ _  => 2
                    | _               => 3
                  let ks := (leanArgs.map kindOf).toArray
                  let blob :=
                    s!"{digestToHex entry.retType} {hasReply} {replyCid} {retOwned} {leanArgs.length} {u64ToHex16 inOwnedSlab} {ks[0]?.getD 0} {ks[1]?.getD 0} {ks[2]?.getD 0} {ks[3]?.getD 0}"
                  (1, blob, regVals[2]?.getD 0, regVals[3]?.getD 0)
                else if isActor then
                  let zeroDigest := Digest.ofNats 0 0 0 0
                  let unitDigest := Digest.ofNats 0 0 0 1
                  let paired := entry.params.zip sargs
                  let hasExplicitDone : Bool :=
                    entry.retType != zeroDigest && entry.retType != unitDigest &&
                    match paired.reverse with
                    | (ParamSpec.chanSend dta, SpawnArg.chanSend _) :: _ => dta == entry.retType
                    | _ => false
                  let hasLegacyDone : Bool :=
                    (entry.retType == zeroDigest || entry.retType == unitDigest) &&
                    paired.length == 3 &&
                    match paired.reverse with
                    | (ParamSpec.chanSend _, SpawnArg.chanSend _) :: _ => true
                    | _ => false
                  let (chanPairs, doneLine) : List (ParamSpec × SpawnArg) × String :=
                    if hasExplicitDone || hasLegacyDone then
                      match paired.reverse with
                      | (ParamSpec.chanSend dta, SpawnArg.chanSend dcid) :: revRest =>
                        (revRest.reverse, s!"done={dcid}:{digestToHex dta}")
                      | _ => (paired, "")
                    else (paired, "")
                  let cfgLine? : Option String :=
                    chanPairs.findSome? fun
                      | (ParamSpec.frozen cfgTa, SpawnArg.frozen aid off _) =>
                        let ptr := arenaBaseAddr st2 ctx.poolBase aid + UInt64.ofNat off
                        some s!"cfg={aid}:{u64ToHex16 ptr}:{digestToHex cfgTa}"
                      | _ => none
                  let onlyChans : List (Nat × Digest) :=
                    chanPairs.filterMap fun
                      | (ParamSpec.chanSend ta, SpawnArg.chanSend c) => some (c, ta)
                      | (ParamSpec.chanRecv ta, SpawnArg.chanRecv c) => some (c, ta)
                      | _ => none
                  let chanLines : List String :=
                    (onlyChans.zipIdx).filterMap fun ((c, ta), idx) =>
                      if idx < 4 then some s!"ch{idx}={c}:{digestToHex ta}" else none
                  let lines :=
                    chanLines ++
                    (match cfgLine? with | some cl => [cl] | none => []) ++
                    [s!"acc={acc}"] ++
                    (if doneLine.isEmpty then [] else [doneLine])
                  (3, String.intercalate "\n" lines, UInt64.ofNat acc, 0)
                else
                  (0, "", regVals[2]?.getD 0, regVals[3]?.getD 0)
              let stBase ← tenderPrepareSip (UInt64.ofNat childSid) entryAddr initAddr regionBase
                (UInt64.ofNat stackSz)
                (regVals[0]?.getD 0) (regVals[1]?.getD 0) a2Val
                a3Val (regVals[4]?.getD 0) kindTag extraBlob
              if stBase == 0 then
                let (stRoll, _) := st2.step (.killSip childSid .oom)
                syncFreedSlabs st2 stRoll
                ctx := { ctx with st := stRoll }
                tenderReply req.reqId (-12) 0 0 0 "" 0
              else
                ctx := { ctx with st := st2, ctxSlabs := (childSid, ctxSlabId) :: ctx.ctxSlabs }
                tenderReply req.reqId 0 (UInt64.ofNat childSid) 0 0 "" 1
            | _ =>
              let (stRoll, _) := st1.step (.killSip childSid .oom)
              syncFreedSlabs st1 stRoll
              ctx := { ctx with st := stRoll }
              tenderReply req.reqId (-12) 0 0 0 "" 0
          | .rejected reason =>
            let errCode : Int64 :=
              if reason == "missing spawn capability" || reason == "capability amplification refused" then -1
              else -22
            tenderReply req.reqId errCode 0 0 0 "" 0
          | _ =>
            tenderReply req.reqId (-22) 0 0 0 "" 0 -- type or capability mismatch
    else if req.kind == reqIpcRecvAny then
      -- a0 = recvCls, payload = N × 8B little-endian ChanId list
      let recvCls := if req.a0.toNat == 0 then 1 else req.a0.toNat
      let n := req.payload.size / 8
      let mut cids : List ChanId := []
      for i in List.range n do
        cids := cids ++ [(readU64LE req.payload (i * 8)).toNat]
      let (st', resp) := ctx.st.step (.recvAny req.sipId.toNat cids recvCls)
      match resp with
      | .msgReceivedFrom cid payload =>
        ctx := { ctx with st := st' }
        let cidShift := (UInt64.ofNat cid) <<< 8
        match payload with
        | .inlineWord val _ =>
          tenderReply req.reqId 0 (cidShift ||| 0) val 0 "" 0
        | .frozen aid off _ =>
          let ptr := arenaBaseAddr st' ctx.poolBase aid + UInt64.ofNat off
          tenderReply req.reqId 0 (cidShift ||| 1) ptr (UInt64.ofNat aid) "" 0
        | .owned sid off _ =>
          tenderSlabProtect (UInt64.ofNat sid) protRW 0
          let ptr := slabAddrOfId ctx.poolBase sid + UInt64.ofNat off
          tenderReply req.reqId 0 (cidShift ||| 2) ptr (UInt64.ofNat sid) "" 0
      | .blockedAny =>
        ctx := { ctx with st := st' }
        tenderReply req.reqId 1 0 0 0 "" 0
      | .chanClosedFrom cid =>
        tenderReply req.reqId (-104) (UInt64.ofNat cid) 0 0 "" 0
      | _ =>
        tenderReply req.reqId (-22) 0 0 0 "" 0
    else if req.kind == reqOpenChanPeer then
      -- a0 = viaChan, a1 = senderIsCaller (0/1), a2 = cap, payload = 32B typeAddr
      let viaChan := req.a0.toNat
      let senderIsCaller := req.a1 != 0
      let cap := req.a2.toNat
      let ta := bytesToDigest req.payload
      let (st', resp) := ctx.st.step (.openChanToPeer req.sipId.toNat viaChan senderIsCaller ta cap)
      match resp with
      | .chanOpened cid =>
        ctx := { ctx with st := st' }
        tenderReply req.reqId 0 (UInt64.ofNat cid) 0 0 "" 0
      | _ =>
        tenderReply req.reqId (-22) 0 0 0 "" 0
    else if req.kind == reqDropCaps then
      let acc := (ctx.st.sched.findSip? req.sipId.toNat).map (·.account) |>.getD 0
      let dropList := SipCap.ofMask acc req.a0.toNat
      let (st', resp) := ctx.st.step (.dropCaps req.sipId.toNat dropList)
      match resp with
      | .capsUpdated rem =>
        ctx := { ctx with st := st' }
        tenderReply req.reqId 0 (UInt64.ofNat (SipCap.toMask acc rem)) 0 0 "" 0
      | _ =>
        tenderReply req.reqId (-1) 0 0 0 "" 0
    else if req.kind == reqMonitorStats then
      let (_, resp) := ctx.st.step (.queryMonitorStats req.sipId.toNat)
      match resp with
      | .monitorStats ms =>
        let packed : Nat :=
          ((ms.freeSlabs % 65536) * 4294967296) +
          ((ms.liveSipCount % 65536) * 65536) +
          (ms.moduleCount % 65536)
        tenderReply req.reqId 0 (UInt64.ofNat packed) 0 0 "" 0
      | _ =>
        tenderReply req.reqId (-1) 0 0 0 "" 0 -- EPERM
    else if req.kind == reqGpuPinSlab then
      match slabIdOfAddr ctx.poolBase ctx.numSlabs req.a0 with
      | none => tenderReply req.reqId (-22) 0 0 0 "" 0 -- EINVAL
      | some sid =>
        let (st', resp) := ctx.st.step (.pinSlabForGpu req.sipId.toNat sid req.a1.toNat)
        match resp with
        | .ok =>
          tenderSlabProtect (UInt64.ofNat sid) protNone 0
          ctx := { ctx with st := st' }
          tenderReply req.reqId 0 0 0 0 "" 0
        | _ =>
          tenderReply req.reqId (-1) 0 0 0 "" 0 -- EPERM
    else if req.kind == reqGpuUnpinSlab then
      match slabIdOfAddr ctx.poolBase ctx.numSlabs req.a0 with
      | none => tenderReply req.reqId (-22) 0 0 0 "" 0 -- EINVAL
      | some sid =>
        let (st', resp) := ctx.st.step (.unpinSlabFromGpu req.sipId.toNat sid req.a1.toNat)
        match resp with
        | .ok =>
          let scrub : UInt8 :=
            match st'.mem.findSlab? sid with
            | some s => if s.owner == .free then 1 else 0
            | none => 0
          tenderSlabProtect (UInt64.ofNat sid) protRW scrub
          ctx := { ctx with st := st' }
          tenderReply req.reqId 0 0 0 0 "" 0
        | _ =>
          tenderReply req.reqId (-1) 0 0 0 "" 0 -- EPERM
    else if req.kind == reqNetPinSlab then
      let ringId := req.a0.toNat
      let slabAddr := req.a1
      match slabIdOfAddr ctx.poolBase ctx.numSlabs slabAddr with
      | none => tenderReply req.reqId (-22) 0 0 0 "" 0 -- EINVAL
      | some sid =>
        let (st', resp) := ctx.st.step (.pinSlabForNet req.sipId.toNat sid ringId)
        match resp with
        | .ok =>
          -- Hardware PROT_READ blocks CPU writes while allowing zero-copy kernel sendto() reads!
          tenderSlabProtect (UInt64.ofNat sid) protRead 0
          ctx := { ctx with st := st' }
          tenderReply req.reqId 0 0 0 0 "" 0
        | .rejected reason =>
          let errCode : Int64 := if reason == "missing net driver capability" then -1 else -22
          tenderReply req.reqId errCode 0 0 0 "" 0
        | _ =>
          tenderReply req.reqId (-22) 0 0 0 "" 0
    else if req.kind == reqNetUnpinSlab then
      let ringId := req.a0.toNat
      let slabAddr := req.a1
      match slabIdOfAddr ctx.poolBase ctx.numSlabs slabAddr with
      | none => tenderReply req.reqId (-22) 0 0 0 "" 0 -- EINVAL
      | some sid =>
        let (st', resp) := ctx.st.step (.unpinSlabFromNet req.sipId.toNat sid ringId)
        match resp with
        | .ok =>
          let scrub : UInt8 :=
            match st'.mem.findSlab? sid with
            | some s => if s.owner == .free then 1 else 0
            | none => 0
          tenderSlabProtect (UInt64.ofNat sid) protRW scrub
          ctx := { ctx with st := st' }
          tenderReply req.reqId 0 0 0 0 "" 0
        | .rejected reason =>
          let errCode : Int64 := if reason == "missing net driver capability" then -1 else -22
          tenderReply req.reqId errCode 0 0 0 "" 0
        | _ =>
          tenderReply req.reqId (-22) 0 0 0 "" 0
    else
      tenderReply req.reqId (-38) 0 0 0 "" 0

end IxOSDaemon

def main (args : List String) : IO UInt32 := do
  let nproc ← IxOSDaemon.tenderNproc ()
  let mut numCores : Nat := max 1 nproc.toNat
  let mut numSlabs : Nat := 256
  let mut sipQuota : Nat := 16
  let mut fuelQuantum : Nat := 4096
  let mut socketPath : String := "/tmp/ixosd.sock"
  let mut storeDir : String := ""
  let mut mountDir : String := ""
  let mut mountRo : Bool := false
  let mut netEnabled : Bool := false
  let mut netAllowExternal : Bool := false
  let mut netPortMin : Nat := 1
  let mut netPortMax : Nat := 65535
  let mut gpuDev : String := ""
  let mut devUnsigned : Bool := false
  let mut pinnedVk : IxOS.Digest := IxOS.Digest.ofNats 0x51 0x52 0x53 0x54
  let mut starkVerifier? : Option String := none

  let mut rem := args
  while !rem.isEmpty do
    match rem with
    | "--cores" :: n :: tl =>
      match n.toNat? with
      | some k => numCores := max 1 k; rem := tl
      | none => IO.eprintln s!"invalid --cores '{n}'"; return 2
    | "--slabs" :: n :: tl =>
      match n.toNat? with
      | some k => numSlabs := max 4 k; rem := tl
      | none => IO.eprintln s!"invalid --slabs '{n}'"; return 2
    | "--sip-quota" :: n :: tl =>
      match n.toNat? with
      | some k => sipQuota := max 2 k; rem := tl
      | none => IO.eprintln s!"invalid --sip-quota '{n}'"; return 2
    | "--fuel-quantum" :: n :: tl =>
      match n.toNat? with
      | some k => fuelQuantum := max 1 k; rem := tl
      | none => IO.eprintln s!"invalid --fuel-quantum '{n}'"; return 2
    | "--socket" :: p :: tl =>
      socketPath := p; rem := tl
    | "--store-dir" :: p :: tl =>
      storeDir := p; rem := tl
    | "--mount" :: p :: tl =>
      mountDir := p; rem := tl
    | "--mount-ro" :: tl =>
      mountRo := true; rem := tl
    | "--net-loopback" :: tl =>
      netEnabled := true; netAllowExternal := false; rem := tl
    | "--net-allow-all" :: tl =>
      netEnabled := true; netAllowExternal := true; rem := tl
    | "--net-port-range" :: spec :: tl =>
      match spec.splitOn ":" with
      | [minStr, maxStr] =>
        match minStr.toNat?, maxStr.toNat? with
        | some pmin, some pmax =>
          if pmin ≤ pmax && pmax ≤ 65535 then
            netPortMin := pmin; netPortMax := pmax; rem := tl
          else
            IO.eprintln s!"invalid --net-port-range '{spec}' (must satisfy 0 <= MIN <= MAX <= 65535)"
            return 2
        | _, _ =>
          IO.eprintln s!"invalid --net-port-range '{spec}' (expected MIN:MAX)"
          return 2
      | _ =>
        IO.eprintln s!"invalid --net-port-range '{spec}' (expected MIN:MAX)"
        return 2
    | "--net-port-range" :: [] =>
      IO.eprintln "missing argument for --net-port-range"; return 2
    | "--gpu-dev" :: p :: tl =>
      gpuDev := p; rem := tl
    | "--gpu-dev" :: [] =>
      IO.eprintln "missing argument for --gpu-dev"; return 2
    | "--pinned-vk" :: hex :: tl =>
      match IxOSDaemon.parseDigestHex? hex with
      | some d => pinnedVk := d; rem := tl
      | none => IO.eprintln s!"invalid 64-hex --pinned-vk '{hex}'"; return 2
    | "--pinned-vk" :: [] =>
      IO.eprintln "missing argument for --pinned-vk"; return 2
    | "--stark-verifier" :: p :: tl =>
      starkVerifier? := some p; rem := tl
    | "--stark-verifier" :: [] =>
      IO.eprintln "missing argument for --stark-verifier"; return 2
    | "--dev-allow-unsigned" :: tl =>
      devUnsigned := true; rem := tl
    | flag :: _ =>
      IO.eprintln s!"unknown flag '{flag}'"; return 2
    | [] => break

  if devUnsigned then
    IO.eprintln "[ixosd] WARNING: --dev-allow-unsigned enabled (Stage 1 dev mode; NOT a production verification build)"

  let (windowBase, poolBase) ← IxOSDaemon.tenderStart (UInt64.ofNat numCores) (UInt64.ofNat numSlabs) socketPath storeDir
  if windowBase == 0 || poolBase == 0 then
    IO.eprintln "[ixosd] FATAL: failed to initialize platform tender"
    return 1
  IxOSDaemon.tenderSetFuelQuantum (UInt64.ofNat fuelQuantum)
  if !mountDir.isEmpty then
    let okM ← IxOSDaemon.tenderSetMount mountDir (if mountRo then 1 else 0)
    if okM == 0 then
      IO.eprintln s!"[ixosd] FATAL: failed to open --mount directory '{mountDir}'"
      IxOSDaemon.tenderStop ()
      return 1
  if netEnabled then
    let okN ← IxOSDaemon.tenderSetNetConfig 1 (if netAllowExternal then 1 else 0)
      (UInt64.ofNat netPortMin) (UInt64.ofNat netPortMax)
    if okN == 0 then
      IO.eprintln s!"[ixosd] FATAL: failed to configure networking (ports {netPortMin}:{netPortMax})"
      IxOSDaemon.tenderStop ()
      return 1
  if !gpuDev.isEmpty then
    let okG ← IxOSDaemon.tenderSetGpuDev gpuDev
    if okG == 0 then
      IO.eprintln s!"[ixosd] FATAL: failed to open --gpu-dev '{gpuDev}'"
      IxOSDaemon.tenderStop ()
      return 1

  let mem := IxOS.MemPool.mkUniform poolBase 65536 numSlabs sipQuota
  let initSt := IxOS.MonitorState.init numCores mem
  let pol : IxOS.Format.AdmissionPolicy :=
    { allowDevUnsigned := devUnsigned
      pinnedVkHash := pinnedVk
      hostIsa := .x86_64_avx2 }
  let ctx : IxOSDaemon.DaemonCtx :=
    { st := initSt
      cache := IxOS.Format.AdmissionCache.empty
      policy := pol
      windowBase := windowBase
      poolBase := poolBase
      numSlabs := numSlabs
      numCores := numCores
      starkVerifier? := starkVerifier? }

  IO.println s!"[ixosd] ready: cores={numCores} slabs={numSlabs} (64 KiB each) socket={socketPath}"
  IxOSDaemon.reactorLoop ctx
  IxOSDaemon.tenderStop ()
  IO.println "[ixosd] shutdown complete"
  return 0
