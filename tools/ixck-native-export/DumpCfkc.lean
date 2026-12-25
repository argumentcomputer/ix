import Ix.Address.Admission
import Ix.KernelCheck.Stream
import Ix.RoleBinding.Artifact
import IxCK.Kernel.Admission.Tier
import IxCK.Kernel.Frontend.Prepare
import IxCK.Kernel.Native

/-!
# Pure-`IxCK` `.ixe` → Chunked `CFKC` Exporter for `Native` (`tools/ixck-native-export/DumpCfkc.lean`)

Reads a real Ixon `.ixe` artifact (v4 or v5, e.g. `InitStd.ixe` or `Mathlib.ixe`)
using authenticated fail-closed ingress (`Ixon.deEnvVerifiedForVerify` BLAKE3 check,
`admitBinding`, `RolePins.committed`, and `checkPreludePinned` for bound `.ixe`),
refuses external assumptions, typing-tier records, `readRecord` failures, and
`max_decls` prefix caps unless `--allow-unverified-partial` is explicitly passed,
prepares the prelude via `Ix.Kernel.Frontend.preparePrelude`, and emits DAG-shared
`CFK1` chunks wrapped in a `CFKC` container matching
`IxCK/Kernel/Checker/NativeABI.lean` and `tools/ixck-native/ixe_loader.c`
bit-for-bit.

Usage:
  lake env lean --run tools/ixck-native-export/DumpCfkc.lean \
    <input.ixe> <out.cfkc> [max_decls|all] [mode:0|1|2] [--par-ind] [--allow-custom-literal-support] [--allow-unverified-partial]

Modes:
  mode = 1:           Zero-trust-gap planned annotations verified bit-for-bit in parallel Phase B
  mode = 2 (default): Phase-A certified `annotateCached` + Phase-B parallel `infer`/`isDefEq`
  mode = 0:           100% synchronous Phase-A `checkDeclNativeSeq`
-/

open Ix.Kernel Ix.Kernel.Reader

namespace NativeExport

local instance : Inhabited Address := ⟨⟨ByteArray.empty⟩⟩
local instance {α : Type} : Nonempty (α → BaseIO α) := ⟨pure⟩

private def cfkcMagic : UInt32 := 0x434B4643 -- "CFKC"

private def addrLt (a b : Address) : Bool := Id.run do
  let n := min a.hash.size b.hash.size
  for i in [0:n] do
    let x := a.hash[i]!
    let y := b.hash[i]!
    if x != y then return x < y
  return a.hash.size < b.hash.size

private structure ParsedIxe where
  bindingBytes : Option ByteArray
  blobs        : Std.HashMap Address ByteArray
  consts       : Array (Address × Ixon.Constant)
  hints        : Std.HashMap Address ReducibilityHint

private def getFusedHint : Ixon.GetM ReducibilityHint := do
  match (← Ixon.getTagN 0).value with
  | 0 => pure .opaque
  | 1 => pure .abbrev
  | v => pure (.regular (v - 2).toNat)

private def parseIxeAnon (bytes : ByteArray) (workers : Nat := 16) : IO ParsedIxe := do
  let res : Except String (Option ByteArray × Std.HashMap Address ByteArray ×
      Array (Address × ByteArray) × Std.HashMap Address ReducibilityHint) :=
    Ixon.runGet (do
      let tag ← Ixon.getTagN 4
      if tag.flag != (0xE : UInt8) then
        throw s!"bad flag {tag.flag}"
      if tag.value != 4 && tag.value != 5 then
        throw s!"bad version {tag.value}"
      let _root : Address ← Ixon.Serialize.get
      let mainTag ← Ixon.getU8
      if mainTag == 1 then
        let _ : Address ← Ixon.Serialize.get
        pure ()
      else if mainTag != 0 then
        throw s!"bad mainTag {mainTag}"
      let numAssump := (← Ixon.getTagN 0).value.toNat
      for _ in [0:numAssump] do
        let _ : Address ← Ixon.Serialize.get
        pure ()
      let bindingBytes ←
        if tag.value == 5 then
          let _addr : Address ← Ixon.Serialize.get
          let blen := (← Ixon.getTagN 0).value.toNat
          let bs ← Ixon.getBytes blen
          pure (some bs)
        else pure none
      let numBlobs := (← Ixon.getTagN 0).value.toNat
      let mut blobs : Std.HashMap Address ByteArray := Std.HashMap.emptyWithCapacity numBlobs
      for _ in [0:numBlobs] do
        let a : Address ← Ixon.Serialize.get
        let len := (← Ixon.getTagN 0).value.toNat
        let bs ← Ixon.getBytes len
        blobs := blobs.insert a bs
      let numConsts := (← Ixon.getTagN 0).value.toNat
      let mut rawConsts : Array (Address × ByteArray) := Array.emptyWithCapacity numConsts
      let mut constOrder : Array Address := Array.emptyWithCapacity numConsts
      for _ in [0:numConsts] do
        let a : Address ← Ixon.Serialize.get
        let len := (← Ixon.getTagN 0).value.toNat
        let bs ← Ixon.getBytes len
        rawConsts := rawConsts.push (a, bs)
        constOrder := constOrder.push a
      let numHints := (← Ixon.getTagN 0).value.toNat
      let mut hints : Std.HashMap Address ReducibilityHint := Std.HashMap.emptyWithCapacity numHints
      let mut cursor : Nat := 0
      for _ in [0:numHints] do
        let delta := (← Ixon.getTagN 0).value.toNat
        let idx := cursor + delta - 1
        let a := constOrder[idx]!
        let h ← getFusedHint
        hints := hints.insert a h
        cursor := idx + 1
      pure (bindingBytes, blobs, rawConsts, hints)) bytes
  let (bindingBytes, blobs, rawConsts, hints) ← IO.ofExcept (res.mapError IO.userError)
  let n := rawConsts.size
  let chunk := (n + workers - 1) / workers
  let mut tasks : Array (Task (Except String (Array (Address × Ixon.Constant)))) := #[]
  for w in [0:workers] do
    let lo := w * chunk
    let hi := min n ((w + 1) * chunk)
    if lo < hi then
      tasks := tasks.push <| Task.spawn (prio := .dedicated) fun () => Id.run do
        let mut out := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          let (a, bs) := rawConsts[i]!
          match Ixon.deConstant bs with
          | .ok c => out := out.push (a, c)
          | .error e => return .error s!"decode const {i}: {e}"
        return .ok out
  let mut consts : Array (Address × Ixon.Constant) := Array.emptyWithCapacity n
  for t in tasks do
    let part ← IO.ofExcept (t.get.mapError IO.userError)
    consts := consts ++ part
  pure { bindingBytes, blobs, consts, hints }

private def ownerOf (address : Address) (source : Ixon.Constant) : Address :=
  match source.info with
  | .dPrj p => p.block
  | .iPrj p => p.block
  | .rPrj p => p.block
  | .cPrj p => p.block
  | _ => address

private def postorder (store : Std.HashMap Address Ixon.Constant)
    (extra : Std.HashMap Address (Array Address))
    (roots : Array Address) (cap : Nat) : Array Address := Id.run do
  let mut done : Std.HashSet Address := Std.HashSet.emptyWithCapacity cap
  let mut active : Std.HashSet Address := Std.HashSet.emptyWithCapacity 256
  let mut out : Array Address := Array.emptyWithCapacity cap
  for address in roots do
    let some source := store[address]? | continue
    let root := ownerOf address source
    if done.contains root then continue
    let mut stack : Array (Address × Bool) := #[(root, false)]
    while !stack.isEmpty do
      let top : Address × Bool := stack.back!
      let node := top.1
      let expanded := top.2
      stack := stack.pop
      if expanded then
        active := active.erase node
        unless done.contains node do
          done := done.insert node
          out := out.push node
      else unless done.contains node || active.contains node do
        active := active.insert node
        stack := stack.push (node, true)
        let refs : Array Address := match store[node]? with
          | some c => c.refs
          | none => #[]
        for ref in refs do
          if let some target := store[ref]? then
            let dep := ownerOf ref target
            unless dep == node || done.contains dep || active.contains dep do
              stack := stack.push (dep, false)
        if let some ex := extra[node]? then
          for ref in ex do
            if let some target := store[ref]? then
              let dep := ownerOf ref target
              unless dep == node || done.contains dep || active.contains dep do
                stack := stack.push (dep, false)
  return out

private def groundEdges (roles : Std.HashMap (ConstRef Address) (CName .anon)) :
    Std.HashMap Address (Array Address) := Id.run do
  let byName : Std.HashMap (CName .anon) (ConstRef Address) :=
    roles.fold (fun m r n => m.insert n r) {}
  let mut out : Std.HashMap Address (Array Address) := {}
  for (r, n) in roles.toList do
    if natOpNames.contains n || natDivModNames.contains n then
      for g in natOpDeps n do
        if let some gr := byName[g]? then
          if gr.block != r.block then
            out := out.insert r.block ((out.getD r.block #[]).push gr.block)
  return out

private def natOpOwners (store : Std.HashMap Address Ixon.Constant)
    (roles : Std.HashMap (ConstRef Address) (CName .anon)) : Array Address := Id.run do
  let byName : Std.HashMap (CName .anon) (ConstRef Address) :=
    roles.fold (fun m r n => m.insert n r) {}
  let targets : List (CName .anon) := natOpNames ++ natDivModNames
  let mut out : Array Address := #[]
  for n in targets do
    if let some r := byName[n]? then
      let o := match store[r.block]? with
        | some c => ownerOf r.block c
        | none => r.block
      if !out.contains o then
        out := out.push o
  return out

private def mergeEdges (a b : Std.HashMap Address (Array Address)) :
    Std.HashMap Address (Array Address) :=
  b.fold (fun m k vs => m.insert k ((m.getD k #[]) ++ vs.filter (!(m.getD k #[]).contains ·))) a

private def prepareFromIxeVerified (path : System.FilePath) (workers : Nat := 16)
    (pins : Ix.Kernel.Admission.RolePins := .committed) (profile : Bool := false) :
    IO (Evidences .anon × Array (Declaration .anon) × Nat × Bool) := do
  let t0 ← IO.monoNanosNow
  let bytes ← IO.FS.readBinFile path
  let env ← IO.ofExcept ((Ixon.deEnvVerifiedForVerify bytes Ixon.loadMaxDepth workers).mapError
    fun e => IO.userError s!"ixe verification failed: {e}")
  let tDeEnv ← IO.monoNanosNow
  unless env.assumptions.isEmpty do
    throw (IO.userError s!"refusing .ixe with {env.assumptions.size} external assumption(s)")
  let (roleTable, bound) ← match env.roleBinding with
    | some raw =>
      match Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨raw.address, raw.bytes⟩ with
      | .ok t => pure (t, true)
      | .error e =>
        throw (IO.userError s!"role binding rejected: {Ix.RoleBinding.Artifact.Error.binding e}")
    | none =>
      let t ← IO.ofExcept (defaultTable.mapError fun e => IO.userError s!"default table failed: {e}")
      pure (t, false)
  if let .error e := Ix.Kernel.Admission.admitPinnedRoles pins roleTable then
    throw (IO.userError s!"role pins rejected: {Ix.RoleBinding.Artifact.Error.admission e}")
  let mut keepFull : Std.HashSet Address := {}
  for (_, address) in roleTable.bound do
    keepFull := keepFull.insert address
    if let some lc := env.consts[address]? then
      if let .ok rec := Benchmarks.Kernel.CheckIxeStream.decodeOwn Ixon.loadMaxDepth address lc then
        keepFull := keepFull.insert (ownerOf address rec)
  for (_, evEntries) in roleTable.evidence do
    for entry in evEntries do
      if let .proof address := entry then
        keepFull := keepFull.insert address
        if let some lc := env.consts[address]? then
          if let .ok rec := Benchmarks.Kernel.CheckIxeStream.decodeOwn Ixon.loadMaxDepth address lc then
            keepFull := keepFull.insert (ownerOf address rec)
  let rawConsts := env.consts.toArray
  let envBlobs := env.blobs
  let envAnonHints := env.anonHints
  let n := rawConsts.size
  let chunk := Nat.max 256 ((n + 63) / 64)
  let numChunks := if n == 0 then 0 else (n + chunk - 1) / chunk
  let mut tasks : Array (Task (Except String (Array (Address × Ixon.Constant × Ixon.Constant × (Bool × Bool)) × Nat))) :=
    Array.emptyWithCapacity numChunks
  for w in [0:numChunks] do
    let lo := w * chunk
    let hi := min n ((w + 1) * chunk)
    if lo < hi then
      tasks := tasks.push <| Task.spawn fun () => Id.run do
        let mut out := Array.emptyWithCapacity (hi - lo)
        let mut tierCnt : Nat := 0
        for i in [lo:hi] do
          let (a, lc) := rawConsts[i]!
          match Benchmarks.Kernel.CheckIxeStream.decodeOwn Ixon.loadMaxDepth a lc with
          | .ok c =>
            if Ix.Kernel.Admission.isTierInfo c.info then
              tierCnt := tierCnt + 1
            else
              let sk := if keepFull.contains a then c else Benchmarks.Kernel.CheckIxeStream.skeleton c
              out := out.push (a, c, sk, literalKinds c)
          | .error e => return .error s!"decode const {i} ({a}): {e}"
        return .ok (out, tierCnt)
  let mut decodedChunks : Array (Array (Address × Ixon.Constant × Ixon.Constant × (Bool × Bool))) :=
    Array.emptyWithCapacity numChunks
  let mut store : Std.HashMap Address Ixon.Constant := Std.HashMap.emptyWithCapacity (n + 1024)
  let mut litFlags : Array (Address × Bool × Bool) := #[]
  let mut totalTier : Nat := 0
  for ti in [:tasks.size] do
    let (part, tierCnt) ← IO.ofExcept ((tasks.getD ti (Task.pure (.ok (#[], 0)))).get.mapError IO.userError)
    tasks := tasks.set! ti (Task.pure (.ok (#[], 0)))
    totalTier := totalTier + tierCnt
    decodedChunks := decodedChunks.push part
    for (a, _, sk, (nat, str)) in part do
      if nat || str then litFlags := litFlags.push (a, nat, str)
      store := store.insert a sk
  unless totalTier == 0 do
    throw (IO.userError s!"refusing .ixe with {totalTier} typing-tier record(s) (pass --allow-unverified-partial to override)")
  let tDecode ← IO.monoNanosNow
  let pre : Prelude .anon ←
    if bound then
      if let .error e := Ix.RoleBinding.Artifact.checkBindings roleTable store then
        throw (IO.userError s!"checkBindings failed: {e}")
      let fullLookup : Address → Option Ixon.Constant := fun a =>
        match env.consts[a]? with
        | some lc => (Benchmarks.Kernel.CheckIxeStream.decodeOwn Ixon.loadMaxDepth a lc).toOption
        | none => none
      let preRecords ← IO.ofExcept
        ((Ix.RoleBinding.preludeRecords roleTable fullLookup Ix.Kernel.preludeShape).mapError
          fun e => IO.userError s!"preludeRecords failed: {e}")
      let pre ← IO.ofExcept
        ((readPrelude roleTable preRecords #[] envBlobs.toList).mapError
          fun e => IO.userError s!"readPrelude failed: {e}")
      if let .error e := checkPreludeShape pre then
        throw (IO.userError s!"checkPreludeShape failed: {e}")
      if let .error e := checkFallbackRecursors pre then
        throw (IO.userError s!"checkFallbackRecursors failed: {e}")
      if let .error e := Ix.RoleBinding.Artifact.checkPreludePinned roleTable preRecords then
        throw (IO.userError s!"checkPreludePinned failed: {e}")
      pure pre
    else
      IO.ofExcept ((preludeFor roleTable).mapError fun e => IO.userError s!"preludeFor failed: {e}")
  let mut preludeOnly : Std.HashSet Address := {}
  for (a, c) in pre.records do
    unless store.contains a do
      let (nat, str) := literalKinds c
      if nat || str then litFlags := litFlags.push (a, nat, str)
      store := store.insert a c
      preludeOnly := preludeOnly.insert a
  let evidence : Std.HashMap Address Ixon.Constant := pre.evidence.foldl
    (fun m (a, c) => if store.contains a then m else m.insert a c) {}
  let records := store.toArray
  let look : Store := fun a => store[a]? <|> evidence[a]?
  let roles := bindingsOf look roleTable
  let index := buildIndex look (records.filter fun (_, c) => !(recursorMembers c).isEmpty)
  let extra := mergeEdges (groundEdges roles.names)
    (Benchmarks.Kernel.CheckIxeStep.literalEdgesOfFlags roles.names litFlags)
  let first := pre.records.foldl (fun acc (a, c) =>
    let o := ownerOf a c
    if acc.contains o then acc else acc.push o) #[]
  let natFirst := natOpOwners store roles.names
  let mut allKeys := Array.emptyWithCapacity store.size
  for (a, _) in store do allKeys := allKeys.push a
  let sortedKeys := allKeys.qsort addrLt
  let ordered := postorder store extra (first ++ natFirst ++ sortedKeys) store.size
  let hints := Benchmarks.Kernel.CheckIxeStep.Hints.ofStore store envAnonHints
  let blobsFn : Address → Option ByteArray := fun a =>
    envBlobs[a]? <|> (pre.blobs.find? (·.1 == a)).map (·.2)
  let keysObj := Benchmarks.Kernel.CheckIxeStep.fastKeysOf look roles records
  let cx : Ctx .anon :=
    { store := look, blob := blobsFn, roles, index, hint := hints.lookup,
      reconstruct := fun _ => none, keys := keysObj }
  let ic := InternCache.ofStore cx store
  let _ ← (unsafe Runtime.markPersistent cx : BaseIO _)
  let _ ← (unsafe Runtime.markPersistent ic : BaseIO _)
  let tSetup ← IO.monoNanosNow
  let mut preTasks : Array (Task (Array (Address × Option Benchmarks.Kernel.CheckIxeStream.PreRead × Option Ixon.Constant))) :=
    Array.emptyWithCapacity decodedChunks.size
  for ci in [:decodedChunks.size] do
    let part := decodedChunks[ci]!
    decodedChunks := decodedChunks.set! ci #[]
    preTasks := preTasks.push <| Task.spawn fun () =>
      Benchmarks.Kernel.CheckIxeStream.preReadChunkWith cx ic part
  let mut preReads : Std.HashMap Address Benchmarks.Kernel.CheckIxeStream.PreRead :=
    Std.HashMap.emptyWithCapacity n
  let mut fallbackConsts : Std.HashMap Address Ixon.Constant := {}
  for ci in [:preTasks.size] do
    let preChunk := (preTasks.getD ci (Task.pure #[])).get
    preTasks := preTasks.set! ci (Task.pure #[])
    for (address, pr?, c?) in preChunk do
      if let some pr := pr? then
        preReads := preReads.insert address pr
      if let some c := c? then
        fallbackConsts := fallbackConsts.insert address c
  let mut rState := pre.state
  let mut decls : Array (Declaration .anon) := Array.emptyWithCapacity ordered.size
  for a in ordered do
    let res? : Option (Except ReadError (Read .anon)) := match preReads[a]? with
      | some (.ready r) => some r
      | some (.defn cv value kind safety) =>
        some <| match lowerDefinition (cx.hint (.member a 0)) rState (rState.heights.getD · 0)
            cv value kind safety with
          | .ok (decl, rw) => .ok { decls := #[decl], projRewrites := if rw then 1 else 0 }
          | .error e => .error e
      | none =>
        match fallbackConsts[a]? with
        | some c => some (readRecord cx rState a c)
        | none =>
          if preludeOnly.contains a then
            match store[a]? with
            | some c => some (readRecord cx rState a c)
            | none => none
          else none
    match res? with
    | none => continue
    | some (.ok r) =>
      rState := rState.commit r
      for d in r.decls do
        decls := decls.push d
    | some (.error e) =>
      throw (IO.userError s!"readRecord failed at {a}: {e}")
  let tRead ← IO.monoNanosNow
  let ev := evidenceOf cx rState roleTable
  let prepared := Ix.Kernel.Frontend.preparePrelude pre.ix decls
  let tDone ← IO.monoNanosNow
  if profile then
    let dt := fun a b => Float.ofNat (b - a) / 1.0e9
    IO.eprintln s!"[prep_profile] deEnv={dt t0 tDeEnv}s decode={dt tDeEnv tDecode}s setup={dt tDecode tSetup}s read={dt tSetup tRead}s finish={dt tRead tDone}s"
  pure (ev, prepared, 0, bound)

private def prepareFromIxeUnverified (path : System.FilePath) (workers : Nat := 16) :
    IO (Evidences .anon × Array (Declaration .anon) × Nat × Bool) := do
  let bytes ← IO.FS.readBinFile path
  let parsed ← parseIxeAnon bytes workers
  let (roleTable, bound) ← match parsed.bindingBytes with
    | some bs =>
      match RoleTable.ofBytes bs with
      | some t => pure (t, true)
      | none => throw (IO.userError "bad role table bytes")
    | none =>
      let t ← IO.ofExcept (defaultTable.mapError IO.userError)
      pure (t, false)
  let pre ← IO.ofExcept ((preludeFor roleTable).mapError IO.userError)
  let (logicalList, tierArr) := Ix.Kernel.Admission.partitionTier parsed.consts.toList
  unless tierArr.isEmpty do
    IO.eprintln s!"warning: --allow-unverified-partial dropping {tierArr.size} typing-tier record(s)"
  let logical := logicalList.toArray
  let mut store : Std.HashMap Address Ixon.Constant := Std.HashMap.emptyWithCapacity (logical.size + 1024)
  for (a, c) in logical do store := store.insert a c
  for (a, c) in pre.records do
    unless store.contains a do store := store.insert a c
  let evidence : Std.HashMap Address Ixon.Constant := pre.evidence.foldl
    (fun m (a, c) => if store.contains a then m else m.insert a c) {}
  let records := store.toArray
  let look : Store := fun a => store[a]? <|> evidence[a]?
  let roles := bindingsOf look roleTable
  let index := buildIndex look (records.filter fun (_, c) => !(recursorMembers c).isEmpty)
  let extra := mergeEdges (groundEdges roles.names) (literalEdges roles.names records)
  let first := pre.records.foldl (fun acc (a, c) =>
    let o := ownerOf a c
    if acc.contains o then acc else acc.push o) #[]
  let natFirst := natOpOwners store roles.names
  let mut allKeys := Array.emptyWithCapacity store.size
  for (a, _) in store do allKeys := allKeys.push a
  let sortedKeys := allKeys.qsort addrLt
  let ordered := postorder store extra (first ++ natFirst ++ sortedKeys) store.size
  let mut projAt : Std.HashMap (ConstRef Address) Address := Std.HashMap.emptyWithCapacity (store.size / 2)
  for (a, c) in store do
    if let .dPrj p := c.info then projAt := projAt.insert (.member p.block p.idx.toNat) a
  let hintFn : ConstRef Address → Option ReducibilityHint := fun r =>
    parsed.hints[(projAt[r]?).getD r.block]?
  let blobsFn : Address → Option ByteArray := fun a =>
    parsed.blobs[a]? <|> (pre.blobs.find? (·.1 == a)).map (·.2)
  let keysObj := keysOf look roles records
  let cx : Ctx .anon :=
    { store := look, blob := blobsFn, roles, index, hint := hintFn,
      reconstruct := fun _ => none, keys := keysObj }
  let mut rState := pre.state
  let mut decls : Array (Declaration .anon) := Array.emptyWithCapacity ordered.size
  let mut skipped : Std.HashSet Address := {}
  let mut skippedCnt : Nat := 0
  for a in ordered do
    let some c := store[a]? | continue
    let mut blocked := false
    for r in c.refs do
      if let some tc := store[r]? then
        if skipped.contains (ownerOf r tc) then blocked := true
    if !blocked then
      if let some ex := extra[a]? then
        for r in ex do
          if let some tc := store[r]? then
            if skipped.contains (ownerOf r tc) then blocked := true
    if blocked then
      skipped := skipped.insert a
      skippedCnt := skippedCnt + 1
      continue
    match readRecord cx rState a c with
    | .ok r =>
      rState := rState.commit r
      for d in r.decls do
        decls := decls.push d
    | .error _ =>
      skipped := skipped.insert a
      skippedCnt := skippedCnt + 1
  let ev := evidenceOf cx rState roleTable
  let prepared := Ix.Kernel.Frontend.preparePrelude pre.ix decls
  pure (ev, prepared, skippedCnt, bound)

/-! ## `CFK1` / `CFKC` binary encoder matching `NativeABI.lean` -/

private def roleIndexMap : Std.HashMap Role UInt32 := Id.run do
  let arr := cfkRoleArray
  let mut m : Std.HashMap Role UInt32 := Std.HashMap.emptyWithCapacity arr.size
  for i in [:arr.size] do
    m := m.insert arr[i]! (UInt32.ofNat i)
  return m

private def roleIdx (r : Role) : UInt32 :=
  roleIndexMap.getD r 0

private def pushBigNat (ws : Array UInt32) (n : Nat) : Array UInt32 :=
  if n == 0 then ws.push 0
  else if n < (1 <<< 32) then (ws.push 1).push (UInt32.ofNat n)
  else Id.run do
    let mut limbs : Array UInt32 := #[]
    let mut x := n
    while x > 0 do
      limbs := limbs.push (UInt32.ofNat (x &&& 0xFFFFFFFF))
      x := x >>> 32
    let mut out := ws.push (UInt32.ofNat limbs.size)
    for l in limbs do
      out := out.push l
    return out

private def pushNatList (ws : Array UInt32) (ns : List Nat) : Array UInt32 := Id.run do
  let mut out := ws.push (UInt32.ofNat ns.length)
  for n in ns do
    out := out.push (UInt32.ofNat n)
  return out

private def pushAddress (ws : Array UInt32) (addr : Address) : Array UInt32 := Id.run do
  let bs := addr.hash
  let mut out := ws
  for i in [:16] do
    let off := i * 4
    let b0 := (bs.get! (off + 0)).toUInt32
    let b1 := (bs.get! (off + 1)).toUInt32
    let b2 := (bs.get! (off + 2)).toUInt32
    let b3 := (bs.get! (off + 3)).toUInt32
    let w : UInt32 := b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
    out := out.push w
  return out

private def pushDerived (ws : Array UInt32) : Derived → Array UInt32
  | .model         => ws.push 0
  | .impl          => ws.push 1
  | .tag           => ws.push 2
  | .auxFamily     => ws.push 3
  | .member n      => (ws.push 4).push (UInt32.ofNat n)
  | .ctor n        => (ws.push 5).push (UInt32.ofNat n)
  | .recursor      => ws.push 6
  | .iota n        => (ws.push 7).push (UInt32.ofNat n)
  | .eta           => ws.push 8
  | .unitlike      => ws.push 9
  | .projModel n   => (ws.push 10).push (UInt32.ofNat n)
  | .projIota      => ws.push 11
  | .projFn n      => (ws.push 12).push (UInt32.ofNat n)
  | .projTable     => ws.push 13
  | .pack n        => (ws.push 14).push (UInt32.ofNat n)
  | .unpack n      => (ws.push 15).push (UInt32.ofNat n)
  | .unpackPack n  => (ws.push 16).push (UInt32.ofNat n)
  | .packUnpack n  => (ws.push 17).push (UInt32.ofNat n)
  | .congrPack n   => (ws.push 18).push (UInt32.ofNat n)
  | .unpackAll     => ws.push 19
  | .packUnpackAll => ws.push 20
  | .implRec       => ws.push 21

private def pushKey (ws : Array UInt32) : Key .anon → Array UInt32
  | .id addr => pushAddress (ws.push 0) addr
  | .role r  => (ws.push 1).push (roleIdx r)
  | .aux b d => pushDerived (pushKey (ws.push 2) b) d

private def pushKeyList (ws : Array UInt32) (ks : List (Key .anon)) : Array UInt32 := Id.run do
  let mut out := ws.push (UInt32.ofNat ks.length)
  for k in ks do
    out := pushKey out k
  return out

private def pushPropWhen (ws : Array UInt32) (pw : PropWhen) : Array UInt32 :=
  match pw.toList? with
  | none    => ws.push 0
  | some ps => pushNatList (ws.push 1) ps

private def pushBinderMeta (ws : Array UInt32) (bm : BinderMeta) : Array UInt32 :=
  pushPropWhen ws bm.pw

private def pushLetMeta (ws : Array UInt32) (lm : LetMeta) : Array UInt32 :=
  ws.push (if lm.nonDep then 1 else 0)

private def pushHint (ws : Array UInt32) : ReducibilityHint → Array UInt32
  | .opaque    => ws.push 0
  | .abbrev    => ws.push 1
  | .regular h => (ws.push 2).push (UInt32.ofNat h)

private def pushBasisKind (ws : Array UInt32) : BasisKind → Array UInt32
  | .eqK    => ws.push 0
  | .natK   => ws.push 1
  | .punitK => ws.push 2
  | .emptyK => ws.push 3
  | .falseK => ws.push 4
  | .quotK  => ws.push 5

private def pushQuotKind (ws : Array UInt32) : QuotKind → Array UInt32
  | .type  => ws.push 0
  | .ctor  => ws.push 1
  | .lift  => ws.push 2
  | .ind   => ws.push 3
  | .sound => ws.push 4

private def pushIndCaps (ws : Array UInt32) (caps : IndCaps .anon) : Array UInt32 := Id.run do
  let mut fl : UInt32 := 0
  if caps.eta then fl := fl ||| 1
  if caps.etaCtor.isSome then fl := fl ||| 2
  if caps.unitlike then fl := fl ||| 4
  if caps.ruleK then fl := fl ||| 8
  let mut out := ws.push fl
  match caps.etaCtor with
  | some k => out := pushKey out k
  | none => pure ()
  out := out.push (UInt32.ofNat caps.etaParams)
  out := out.push (UInt32.ofNat caps.etaFields)
  out := out.push (UInt32.ofNat caps.unitParams)
  out := pushPropWhen out caps.sortZ
  out := pushKeyList out caps.all
  out := out.push (UInt32.ofNat caps.nparams)
  out := pushKeyList out caps.ctors
  return out

private structure ChunkBuilder where
  lvlWords  : Array UInt32 := #[]
  lvlCount  : Nat := 0
  lvlMap    : Std.HashMap Level UInt32 := {}
  exprWords : Array UInt32 := #[]
  exprCount : Nat := 0
  exprMap   : Std.HashMap (Expr .anon) UInt32 := {}
  evWords   : Array UInt32 := #[]
  evCount   : Nat := 0
  declWords : Array UInt32 := #[]
  declCount : Nat := 0
  taskCount : Nat := 0

private def ChunkBuilder.init : ChunkBuilder :=
  { lvlWords := Array.emptyWithCapacity 512
    lvlMap := Std.HashMap.emptyWithCapacity 256
    exprWords := Array.emptyWithCapacity 16384
    exprMap := Std.HashMap.emptyWithCapacity 4096
    evWords := #[]
    declWords := Array.emptyWithCapacity 4096 }

private def ChunkBuilder.approxWords (cb : ChunkBuilder) : Nat :=
  6 + cb.lvlWords.size + cb.exprWords.size + cb.evWords.size + cb.declWords.size

@[inline] private def ChunkBuilder.finishLevel (cb : ChunkBuilder) (l : Level)
    (f : Array UInt32 → Array UInt32) : UInt32 × ChunkBuilder :=
  match cb with
  | ⟨lw, lc, lm, ew, ec, em, evw, evc, dw, dc, tc⟩ =>
    let id := UInt32.ofNat lc
    (id, ⟨f lw, lc + 1, lm.insert l id, ew, ec, em, evw, evc, dw, dc, tc⟩)

@[inline] private def ChunkBuilder.finishExpr (cb : ChunkBuilder) (e : Expr .anon)
    (f : Array UInt32 → Array UInt32) : UInt32 × ChunkBuilder :=
  match cb with
  | ⟨lw, lc, lm, ew, ec, em, evw, evc, dw, dc, tc⟩ =>
    let id := UInt32.ofNat ec
    (id, ⟨lw, lc, lm, f ew, ec + 1, em.insert e id, evw, evc, dw, dc, tc⟩)

@[inline] private def ChunkBuilder.appendDeclWords (cb : ChunkBuilder) (addTasks : Nat)
    (f : Array UInt32 → Array UInt32) : ChunkBuilder :=
  match cb with
  | ⟨lw, lc, lm, ew, ec, em, evw, evc, dw, dc, tc⟩ =>
    ⟨lw, lc, lm, ew, ec, em, evw, evc, f dw, dc + 1, tc + addTasks⟩

@[inline] private def ChunkBuilder.appendEvWords (cb : ChunkBuilder)
    (ews : Array UInt32) (addEv : Nat) : ChunkBuilder :=
  match cb with
  | ⟨lw, lc, lm, ew, ec, em, evw, evc, dw, dc, tc⟩ =>
    ⟨lw, lc, lm, ew, ec, em, evw ++ ews, evc + addEv, dw, dc, tc⟩

private def encLevel (l : Level) (cb : ChunkBuilder) : UInt32 × ChunkBuilder :=
  match cb.lvlMap[l]? with
  | some id => (id, cb)
  | none =>
    match l with
    | .zero => cb.finishLevel l fun ws => ws.push 0
    | .succ u =>
      let (iu, c1) := encLevel u cb
      c1.finishLevel l fun ws => (ws.push 1).push iu
    | .max u v =>
      let (iu, c1) := encLevel u cb
      let (iv, c2) := encLevel v c1
      c2.finishLevel l fun ws => ((ws.push 2).push iu).push iv
    | .imax u v =>
      let (iu, c1) := encLevel u cb
      let (iv, c2) := encLevel v c1
      c2.finishLevel l fun ws => ((ws.push 3).push iu).push iv
    | .param p => cb.finishLevel l fun ws => (ws.push 4).push (UInt32.ofNat p)

private def encLevelList (us : List Level) (acc : Array UInt32) (cb : ChunkBuilder) :
    Array UInt32 × ChunkBuilder :=
  match us with
  | [] => (acc, cb)
  | u :: rest =>
    let (iu, cb1) := encLevel u cb
    encLevelList rest (acc.push iu) cb1

private def encExpr (e : Expr .anon) (cb : ChunkBuilder) : UInt32 × ChunkBuilder :=
  match cb.exprMap[e]? with
  | some id => (id, cb)
  | none =>
    match e with
    | .bvar i => cb.finishExpr e fun ws => (ws.push 0).push (UInt32.ofNat i)
    | .fvar i ty =>
      let (ti, c1) := encExpr ty cb
      c1.finishExpr e fun ws => ((ws.push 1).push (UInt32.ofNat i)).push ti
    | .sort u =>
      let (iu, c1) := encLevel u cb
      c1.finishExpr e fun ws => (ws.push 2).push iu
    | .const k us =>
      let (lids, c1) := encLevelList us (Array.emptyWithCapacity us.length) cb
      c1.finishExpr e fun ws => Id.run do
        let mut out := (pushKey (ws.push 3) k).push (UInt32.ofNat lids.size)
        for iu in lids do out := out.push iu
        return out
    | .app f a =>
      let (fi, c1) := encExpr f cb
      let (ai, c2) := encExpr a c1
      c2.finishExpr e fun ws => ((ws.push 4).push fi).push ai
    | .lam ty b bm =>
      let (ti, c1) := encExpr ty cb
      let (bi, c2) := encExpr b c1
      c2.finishExpr e fun ws => pushBinderMeta (((ws.push 5).push ti).push bi) bm
    | .forallE ty b bm =>
      let (ti, c1) := encExpr ty cb
      let (bi, c2) := encExpr b c1
      c2.finishExpr e fun ws => pushBinderMeta (((ws.push 6).push ti).push bi) bm
    | .letE ty v b lm =>
      let (ti, c1) := encExpr ty cb
      let (vi, c2) := encExpr v c1
      let (bi, c3) := encExpr b c2
      c3.finishExpr e fun ws => pushLetMeta ((((ws.push 7).push ti).push vi).push bi) lm
    | .lit (.natVal n) =>
      cb.finishExpr e fun ws => pushBigNat (ws.push 8) n
    | .lit (.strVal s) =>
      let cs := s.toList
      cb.finishExpr e fun ws => Id.run do
        let mut out := (ws.push 9).push (UInt32.ofNat cs.length)
        for ch in cs do
          out := out.push (UInt32.ofNat ch.toNat)
        return out
    | .proj sn idx sub =>
      let (si, c1) := encExpr sub cb
      c1.finishExpr e fun ws => ((pushKey (ws.push 10) sn).push (UInt32.ofNat idx)).push si

private def pushConstValWords (ws : Array UInt32) (cv : ConstantVal .anon) (tyId : UInt32) :
    Array UInt32 :=
  let ws1 := pushKey ws cv.name
  let ws2 := pushNatList ws1 cv.levelParams
  ws2.push tyId

private def pushEvidences (ev : Evidences .anon) (cb : ChunkBuilder) : ChunkBuilder := Id.run do
  let mut c := cb
  let mut ws : Array UInt32 := #[]
  let entries := ev.reverse
  for (role, items) in entries do
    ws := ws.push (roleIdx role)
    ws := ws.push (UInt32.ofNat items.length)
    for item in items do
      match item with
      | .defeq => ws := ws.push 0
      | .proof (k, e) =>
        let (ei, c1) := encExpr e c
        c := c1
        ws := (pushKey (ws.push 1) k).push ei
  return c.appendEvWords ws entries.length

private def isNatOpOrDivModDecl : Declaration .anon → Bool
  | .defnDecl cv _ _ =>
    keyListContainsFO natOpNames cv.name || keyListContainsFO natDivModNames cv.name
  | _ => false

/-- Prefix length up through the last `natOp`/`natDivMod` definition. All declarations in
`[0, syncPrefixLen)` MUST emit `mode = 0` so Phase A installs full theorem/opaque bodies
into `indTrie` before `evidenceLocalIdx` checks `Nat.div`/`Nat.mod`/etc., and every Phase-B
task sees `t.natOpCount == envNatOpCount` with fast `Nat` ops enabled. -/
private def computeSyncPrefixLen (decls : Array (Declaration .anon)) : Nat := Id.run do
  let mut lastEnd : Nat := 0
  let mut idx : Nat := 0
  for d in decls do
    idx := idx + 1
    if isNatOpOrDivModDecl d then
      lastEnd := idx
  return lastEnd

private def canUseParallelMode (isDefn : Bool) (cv : ConstantVal .anon) : Bool :=
  !keyIsCompilerTrustFO cv.name &&
    (!isDefn || !(keyListContainsFO natOpNames cv.name || keyListContainsFO natDivModNames cv.name))

private def encodeConstInfoList (cis : List (ConstantInfo .anon)) (ws0 : Array UInt32)
    (cb0 : ChunkBuilder) : Array UInt32 × ChunkBuilder := Id.run do
  let mut c := cb0
  let mut ws := ws0
  for ci in cis do
    match ci with
    | .indInfo cv caps =>
      let (tyId, c1) := encExpr cv.type c
      c := c1
      ws := pushIndCaps (pushConstValWords (ws.push 3) cv tyId) caps
    | .ctorInfo cv np nf =>
      let (tyId, c1) := encExpr cv.type c
      c := c1
      ws := ((pushConstValWords (ws.push 4) cv tyId).push (UInt32.ofNat np)).push (UInt32.ofNat nf)
    | .recInfo cv majIdx rp rules =>
      let (tyId, c1) := encExpr cv.type c
      c := c1
      ws := (((pushConstValWords (ws.push 5) cv tyId).push (UInt32.ofNat majIdx)).push (UInt32.ofNat rp)).push (UInt32.ofNat rules.length)
      for rl in rules do
        let (ri, c2) := encExpr rl.rhs c
        c := c2
        let mut fl : UInt32 := 0
        if rl.k then fl := fl ||| 1
        if rl.eta then fl := fl ||| 2
        if rl.paramsBlind then fl := fl ||| 4
        ws := ((((pushKey ws rl.ctor).push (UInt32.ofNat rl.nfields)).push (UInt32.ofNat rl.ctorParams)).push fl).push ri
        match rl.fire with
        | .inert => ws := ws.push 0
        | .plain => ws := ws.push 1
        | .nested ls ps =>
          ws := (ws.push 2).push (UInt32.ofNat ls.length)
          for l in ls do
            let (li, c3) := encLevel l c
            c := c3
            ws := ws.push li
          ws := ws.push (UInt32.ofNat ps.length)
          for p in ps do
            let (pi, c3) := encExpr p c
            c := c3
            ws := ws.push pi
    | .projInfo tbl =>
      let (ssId, c1) := encLevel tbl.structSort c
      c := c1
      let mut bodyIds : Array UInt32 := Array.emptyWithCapacity tbl.bodies.size
      for b in tbl.bodies do
        let (bi, c2) := encExpr b c
        c := c2
        bodyIds := bodyIds.push bi
      let mut guardIds : Array UInt32 := Array.emptyWithCapacity tbl.guards.length
      for g in tbl.guards do
        let (gi, c2) := encLevel g c
        c := c2
        guardIds := guardIds.push gi
      ws := pushKey (ws.push 6) tbl.structName
      ws := pushNatList ws tbl.levelParams
      ws := ws.push (UInt32.ofNat tbl.numParams)
      ws := pushKey ws tbl.ctor
      ws := ws.push (UInt32.ofNat tbl.numFields)
      ws := ws.push ssId
      ws := ws.push (UInt32.ofNat bodyIds.size)
      for bi in bodyIds do ws := ws.push bi
      ws := ws.push (UInt32.ofNat guardIds.size)
      for gi in guardIds do ws := ws.push gi
      ws := ws.push (UInt32.ofNat tbl.off)
    | _ => pure ()
  return (ws, c)

/-- Emit a `CFK1` `tag = 7` parallel `indDecl` carrying untrusted newest-first
`plannedAdded` hints (verified bit-for-bit against `checkBlockWithHEnv` in Phase B). -/
private def pushParIndDecl (numParams : Nat) (block plannedAdded : List (ConstantInfo .anon))
    (cb : ChunkBuilder) : ChunkBuilder :=
  let ws0 : Array UInt32 :=
    (((Array.emptyWithCapacity 128).push 7).push (UInt32.ofNat numParams)).push (UInt32.ofNat block.length)
  let (ws1, c1) := encodeConstInfoList block ws0 cb
  let ws2 := ws1.push (UInt32.ofNat plannedAdded.length)
  let (ws3, c2) := encodeConstInfoList plannedAdded ws2 c1
  c2.appendDeclWords 1 (· ++ ws3)

private def pushDecl (valMode : Nat) (d : Declaration .anon) (cb : ChunkBuilder)
    (plannedInd? : Option (List (ConstantInfo .anon)) := none) : ChunkBuilder :=
  match d with
  | .defnDecl cv val hint =>
    let m : Nat := if valMode != 0 && canUseParallelMode true cv then valMode else 0
    let (tyId, c1) := encExpr cv.type cb
    let (vi, c2) := encExpr val c1
    c2.appendDeclWords (if m != 0 then 1 else 0) fun ws =>
      let ws1 := pushConstValWords ((ws.push 0).push (UInt32.ofNat m)) cv tyId
      pushHint (ws1.push vi) hint
  | .thmDecl cv val =>
    let m : Nat := if valMode != 0 && canUseParallelMode false cv then valMode else 0
    let (tyId, c1) := encExpr cv.type cb
    let (vi, c2) := encExpr val c1
    c2.appendDeclWords (if m != 0 then 1 else 0) fun ws =>
      (pushConstValWords ((ws.push 1).push (UInt32.ofNat m)) cv tyId).push vi
  | .opaqueDecl cv val =>
    let m : Nat := if valMode != 0 && canUseParallelMode false cv then valMode else 0
    let (tyId, c1) := encExpr cv.type cb
    let (vi, c2) := encExpr val c1
    c2.appendDeclWords (if m != 0 then 1 else 0) fun ws =>
      (pushConstValWords ((ws.push 2).push (UInt32.ofNat m)) cv tyId).push vi
  | .axiomDecl cv =>
    let (tyId, c1) := encExpr cv.type cb
    c1.appendDeclWords 0 fun ws =>
      pushConstValWords (ws.push 3) cv tyId
  | .basisDecl bk =>
    cb.appendDeclWords 0 fun ws =>
      pushBasisKind (ws.push 4) bk
  | .indDecl block numParams =>
    match plannedInd? with
    | some planned => pushParIndDecl numParams block planned cb
    | none =>
      let ws0 : Array UInt32 :=
        (((Array.emptyWithCapacity 64).push 5).push (UInt32.ofNat numParams)).push (UInt32.ofNat block.length)
      let (ws1, c1) := encodeConstInfoList block ws0 cb
      c1.appendDeclWords 0 (· ++ ws1)
  | .quotDecl qk cv =>
    let (tyId, c1) := encExpr cv.type cb
    c1.appendDeclWords 0 fun ws =>
      pushConstValWords (pushQuotKind (ws.push 6) qk) cv tyId

private structure PlanState where
  ctx     : FinalHEnv .anon
  limit   : Nat
  indTrie : FinalTrie .anon
  cache   : CheckCache .anon
  lc      : LiftCache .anon
  uc      : UnliftCache .anon

private def PlanState.dummy : PlanState :=
  { ctx := FinalHEnv.empty 16 false
    limit := 0
    indTrie := KeyTrie.empty
    cache := CheckCache.empty 8 8 8 8
    lc := LiftCache.empty 16
    uc := UnliftCache.empty 16 }

private def PlanState.init (capHint : Nat) : PlanState :=
  let cap := FinalHEnv.nextPow2Loop 26 (capHint * 2 + 16) 256
  { ctx := FinalHEnv.empty cap true
    limit := 0
    indTrie := KeyTrie.empty
    cache := CheckCache.empty 8192 16384 16384 4096
    lc := LiftCache.empty 8192
    uc := UnliftCache.empty 8192 }

private def pushDeclMode1 (ev : Evidences .anon) (forceSync parInd : Bool) (d : Declaration .anon)
    (cb : ChunkBuilder) (ps : PlanState) : Except String (ChunkBuilder × PlanState) :=
  match ps with
  | ⟨ctx, limit, indTrie, cache, lc, uc⟩ =>
    if forceSync then
      let st0 : CachedCheckState .anon :=
        ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc, DualArena.ofEmpty 128⟩
      match checkDeclNativeSeq cfPhaseAFuel false ev st0 d with
      | .error _ => .error "mode1 sync prefix decl failed"
      | .ok st1 =>
        let ps' : PlanState :=
          ⟨st1.ctx, st1.limit, st1.indTrie, st1.cache, st1.lc, st1.uc⟩
        .ok (pushDecl 0 d cb, ps')
    else match d with
    | .defnDecl cv val hint =>
      if !canUseParallelMode true cv then
        let st0 : CachedCheckState .anon :=
          ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc, DualArena.ofEmpty 128⟩
        match checkDeclNativeSeq cfPhaseAFuel false ev st0 d with
        | .error _ => .error "mode1 sync defn failed"
        | .ok st1 =>
          let ps' : PlanState :=
            ⟨st1.ctx, st1.limit, st1.indTrie, st1.cache, st1.lc, st1.uc⟩
          .ok (pushDecl 0 d cb, ps')
      else
        let c0 := cache.bumpIntern
        let (tyH, lc1, c0a) := hLiftExprIC cv.type lc c0
        match annotateCached cfPhaseAFuel ctx false 0 tyH c0a with
        | .err => .error "mode1 annotate defn type failed"
        | .ok tyA c1 =>
          let (valH, lc2, c1a) := hLiftExprIC val lc1 c1
          match annotateCached cfPhaseAFuel ctx false 0 valH c1a with
          | .err => .error "mode1 annotate defn val failed"
          | .ok valA c2 =>
            let (tyRawA, uc1) := hUnliftIfChanged cv.type tyH tyA uc
            let (valRawA, uc2) := hUnliftIfChanged val valH valA uc1
            let limit' := limit + 1
            let cvH : HConstantVal .anon := ⟨cv.name, cv.levelParams, tyA⟩
            let cvInst : ConstantVal .anon := ⟨cv.name, cv.levelParams, tyRawA⟩
            let hci : HConstInfo .anon := .defnInfo cvH valA hint
            let ci : ConstantInfo .anon := .defnInfo cvInst valRawA hint
            let ctx' := (ctx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
            let indTrie' := indTrie.overlay ci
            let (tyId, c1b) := encExpr cv.type cb
            let (vi, c2b) := encExpr val c1b
            let (pTyI, c3b) := encExpr tyRawA c2b
            let (pValI, c4b) := encExpr valRawA c3b
            let cb' := c4b.appendDeclWords 1 fun ws =>
              let ws1 := pushConstValWords ((ws.push 0).push 1) cv tyId
              let ws2 := pushHint (ws1.push vi) hint
              (ws2.push pTyI).push pValI
            .ok (cb', ⟨ctx', limit', indTrie', c2, lc2, uc2⟩)
    | .thmDecl cv val =>
      if !canUseParallelMode false cv then
        let st0 : CachedCheckState .anon :=
          ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc, DualArena.ofEmpty 128⟩
        match checkDeclNativeSeq cfPhaseAFuel false ev st0 d with
        | .error _ => .error "mode1 sync thm failed"
        | .ok st1 =>
          let ps' : PlanState :=
            ⟨st1.ctx, st1.limit, st1.indTrie, st1.cache, st1.lc, st1.uc⟩
          .ok (pushDecl 0 d cb, ps')
      else
        let c0 := cache.bumpIntern
        let (tyH, lc1, c0a) := hLiftExprIC cv.type lc c0
        match annotateCached cfPhaseAFuel ctx false 0 tyH c0a with
        | .err => .error "mode1 annotate thm type failed"
        | .ok tyA c1 =>
          let (tyRawA, uc1) := hUnliftIfChanged cv.type tyH tyA uc
          let limit' := limit + 1
          let cvH : HConstantVal .anon := ⟨cv.name, cv.levelParams, tyA⟩
          let cvInst : ConstantVal .anon := ⟨cv.name, cv.levelParams, tyRawA⟩
          let hci : HConstInfo .anon := .thmInfo cvH HExpr.dummy
          let ci : ConstantInfo .anon := .thmInfo cvInst (.bvar 0)
          let ctx' := (ctx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
          let indTrie' := indTrie.overlay ci
          let (tyId, c1b) := encExpr cv.type cb
          let (vi, c2b) := encExpr val c1b
          let (pTyI, c3b) := encExpr tyRawA c2b
          let cb' := c3b.appendDeclWords 1 fun ws =>
            ((pushConstValWords ((ws.push 1).push 1) cv tyId).push vi).push pTyI
          .ok (cb', ⟨ctx', limit', indTrie', c1, lc1, uc1⟩)
    | .opaqueDecl cv val =>
      if !canUseParallelMode false cv then
        let st0 : CachedCheckState .anon :=
          ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc, DualArena.ofEmpty 128⟩
        match checkDeclNativeSeq cfPhaseAFuel false ev st0 d with
        | .error _ => .error "mode1 sync opaque failed"
        | .ok st1 =>
          let ps' : PlanState :=
            ⟨st1.ctx, st1.limit, st1.indTrie, st1.cache, st1.lc, st1.uc⟩
          .ok (pushDecl 0 d cb, ps')
      else
        let c0 := cache.bumpIntern
        let (tyH, lc1, c0a) := hLiftExprIC cv.type lc c0
        match annotateCached cfPhaseAFuel ctx false 0 tyH c0a with
        | .err => .error "mode1 annotate opaque type failed"
        | .ok tyA c1 =>
          let (tyRawA, uc1) := hUnliftIfChanged cv.type tyH tyA uc
          let limit' := limit + 1
          let cvH : HConstantVal .anon := ⟨cv.name, cv.levelParams, tyA⟩
          let cvInst : ConstantVal .anon := ⟨cv.name, cv.levelParams, tyRawA⟩
          let hci : HConstInfo .anon := .axiomInfo cvH
          let ci : ConstantInfo .anon := .axiomInfo cvInst
          let ctx' := (ctx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
          let indTrie' := indTrie.overlay ci
          let (tyId, c1b) := encExpr cv.type cb
          let (vi, c2b) := encExpr val c1b
          let (pTyI, c3b) := encExpr tyRawA c2b
          let cb' := c3b.appendDeclWords 1 fun ws =>
            ((pushConstValWords ((ws.push 2).push 1) cv tyId).push vi).push pTyI
          .ok (cb', ⟨ctx', limit', indTrie', c1, lc1, uc1⟩)
    | .indDecl block nP =>
      let st0 : CachedCheckState .anon :=
        ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc, DualArena.ofEmpty 128⟩
      match checkDeclNativeSeq cfPhaseAFuel false ev st0 d with
      | .error _ => .error "mode1 sync indDecl failed"
      | .ok st1 =>
        let added := st1.env.consts
        let ps' : PlanState :=
          ⟨st1.ctx, st1.limit, st1.indTrie, st1.cache, st1.lc, st1.uc⟩
        let usePar := parInd && (basisPinHitFO block).isNone &&
          declAnchorOkFO d && indParamsOkFO nP block &&
          (blockParts?FO nP block).isSome && !added.isEmpty
        let cb' := if usePar then pushParIndDecl nP block added cb else pushDecl 0 d cb
        .ok (cb', ps')
    | _ =>
      let st0 : CachedCheckState .anon :=
        ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc, DualArena.ofEmpty 128⟩
      match checkDeclNativeSeq cfPhaseAFuel false ev st0 d with
      | .error _ => .error "mode1 sync decl failed"
      | .ok st1 =>
        let ps' : PlanState :=
          ⟨st1.ctx, st1.limit, st1.indTrie, st1.cache, st1.lc, st1.uc⟩
        .ok (pushDecl 0 d cb, ps')

private def collectExprConsts (e : Expr .anon)
    (vis : Std.HashSet (Expr .anon)) (ks : Std.HashSet (Key .anon)) :
    Std.HashSet (Expr .anon) × Std.HashSet (Key .anon) :=
  if vis.contains e then (vis, ks)
  else
    let vis := vis.insert e
    match e with
    | .const k _ => (vis, ks.insert k)
    | .proj sn _ sub => collectExprConsts sub vis (ks.insert sn)
    | .app f a =>
      let (vis1, ks1) := collectExprConsts f vis ks
      collectExprConsts a vis1 ks1
    | .lam ty b _ | .forallE ty b _ =>
      let (vis1, ks1) := collectExprConsts ty vis ks
      collectExprConsts b vis1 ks1
    | .letE ty v b _ =>
      let (vis1, ks1) := collectExprConsts ty vis ks
      let (vis2, ks2) := collectExprConsts v vis1 ks1
      collectExprConsts b vis2 ks2
    | .fvar _ ty => collectExprConsts ty vis ks
    | .bvar _ | .sort _ | .lit _ => (vis, ks)

private def collectIndBlockConsts (block : List (ConstantInfo .anon))
    (vis : Std.HashSet (Expr .anon)) (ks : Std.HashSet (Key .anon)) :
    Std.HashSet (Expr .anon) × Std.HashSet (Key .anon) := Id.run do
  let mut v := vis
  let mut k := ks
  for ci in block do
    let (v1, k1) := collectExprConsts ci.toConstantVal.type v k
    v := v1; k := k1
    if let .recInfo _ _ _ rules := ci then
      for rl in rules do
        let (v2, k2) := collectExprConsts rl.rhs v k
        v := v2; k := k2
  return (v, k)

/-- Compute exact newest-first `plannedAdded` hints for all safe post-prefix `indDecl`
blocks (used by `mode = 2 --par-ind` to emit `CFK1` `tag = 7`). A single O(DAG) backward
pass marks only declarations transitively referenced by any `indDecl`, skipping annotation
of the ~85-95% of non-inductive theorems/defs never read by `checkBlockWithTrie`. -/
private def planParIndDecls (ev : Evidences .anon) (syncPrefixLen : Nat)
    (decls : Array (Declaration .anon)) : Std.HashMap Nat (List (ConstantInfo .anon)) := Id.run do
  let mut vis : Std.HashSet (Expr .anon) := Std.HashSet.emptyWithCapacity 65536
  let mut needed : Std.HashSet (Key .anon) := Std.HashSet.emptyWithCapacity 32768
  let mut idx := decls.size
  while idx > 0 do
    idx := idx - 1
    if h : idx < decls.size then
      match decls[idx] with
      | .indDecl block _ =>
        let isPostPar := idx >= syncPrefixLen && (basisPinHitFO block).isNone
        let isNeeded := isPostPar || block.any (fun ci => needed.contains ci.toConstantVal.name)
        if isNeeded then
          let (v1, k1) := collectIndBlockConsts block vis needed
          vis := v1; needed := k1
      | .defnDecl cv val _ =>
        if needed.contains cv.name then
          let (v1, k1) := collectExprConsts cv.type vis needed
          let (v2, k2) := collectExprConsts val v1 k1
          vis := v2; needed := k2
      | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv | .quotDecl _ cv =>
        if needed.contains cv.name then
          let (v1, k1) := collectExprConsts cv.type vis needed
          vis := v1; needed := k1
      | .basisDecl _ => pure ()
  let mut ps := PlanState.init (needed.size + syncPrefixLen + 1024)
  let mut planned : Std.HashMap Nat (List (ConstantInfo .anon)) := {}
  for i in [:decls.size] do
    if h : i < decls.size then
      let d := decls[i]
      match ps with
      | ⟨ctx, limit, indTrie, cache, lc, uc⟩ =>
        ps := PlanState.dummy
        if i < syncPrefixLen then
          let st0 : CachedCheckState .anon := ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc, DualArena.ofEmpty 128⟩
          match checkDeclNativeSeq cfPhaseAFuel false ev st0 d with
          | .ok st1 => ps := ⟨st1.ctx, st1.limit, st1.indTrie, st1.cache, st1.lc, st1.uc⟩
          | .error _ => ps := ⟨ctx, limit, indTrie, cache, lc, uc⟩
        else
          match d with
          | .basisDecl _ | .quotDecl _ _ =>
            let st0 : CachedCheckState .anon := ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc, DualArena.ofEmpty 128⟩
            match checkDeclNativeSeq cfPhaseAFuel false ev st0 d with
            | .ok st1 => ps := ⟨st1.ctx, st1.limit, st1.indTrie, st1.cache, st1.lc, st1.uc⟩
            | .error _ => ps := ⟨ctx, limit, indTrie, cache, lc, uc⟩
          | .axiomDecl cv =>
            if needed.contains cv.name then
              let st0 : CachedCheckState .anon := ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc, DualArena.ofEmpty 128⟩
              match checkDeclNativeSeq cfPhaseAFuel false ev st0 d with
              | .ok st1 => ps := ⟨st1.ctx, st1.limit, st1.indTrie, st1.cache, st1.lc, st1.uc⟩
              | .error _ => ps := ⟨ctx, limit, indTrie, cache, lc, uc⟩
            else
              ps := ⟨ctx, limit, indTrie, cache, lc, uc⟩
          | .defnDecl cv val hint =>
            if !needed.contains cv.name then
              ps := ⟨ctx, limit, indTrie, cache, lc, uc⟩
            else if !canUseParallelMode true cv then
              let st0 : CachedCheckState .anon := ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc, DualArena.ofEmpty 128⟩
              match checkDeclNativeSeq cfPhaseAFuel false ev st0 d with
              | .ok st1 => ps := ⟨st1.ctx, st1.limit, st1.indTrie, st1.cache, st1.lc, st1.uc⟩
              | .error _ => ps := ⟨ctx, limit, indTrie, cache, lc, uc⟩
            else
              let c0 := cache.bumpIntern
              let (tyH, lc1, c0a) := hLiftExprIC cv.type lc c0
              match annotateCached cfPhaseAFuel ctx false 0 tyH c0a with
              | .err => ps := ⟨ctx, limit, indTrie, c0a, lc1, uc⟩
              | .ok tyA c1 =>
                let (valH, lc2, c1a) := hLiftExprIC val lc1 c1
                match annotateCached cfPhaseAFuel ctx false 0 valH c1a with
                | .err => ps := ⟨ctx, limit, indTrie, c1a, lc2, uc⟩
                | .ok valA c2 =>
                  let (tyRawA, uc1) := hUnliftIfChanged cv.type tyH tyA uc
                  let (valRawA, uc2) := hUnliftIfChanged val valH valA uc1
                  let limit' := limit + 1
                  let hci : HConstInfo .anon := .defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint
                  let ci : ConstantInfo .anon := .defnInfo ⟨cv.name, cv.levelParams, tyRawA⟩ valRawA hint
                  let ctx' := (ctx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                  ps := ⟨ctx', limit', indTrie.overlay ci, c2, lc2, uc2⟩
          | .thmDecl cv _ =>
            if !needed.contains cv.name then
              ps := ⟨ctx, limit, indTrie, cache, lc, uc⟩
            else
              let c0 := cache.bumpIntern
              let (tyH, lc1, c0a) := hLiftExprIC cv.type lc c0
              match annotateCached cfPhaseAFuel ctx false 0 tyH c0a with
              | .err => ps := ⟨ctx, limit, indTrie, c0a, lc1, uc⟩
              | .ok tyA c1 =>
                let (tyRawA, uc1) := hUnliftIfChanged cv.type tyH tyA uc
                let limit' := limit + 1
                let hci : HConstInfo .anon := .thmInfo ⟨cv.name, cv.levelParams, tyA⟩ HExpr.dummy
                let ci : ConstantInfo .anon := .thmInfo ⟨cv.name, cv.levelParams, tyRawA⟩ (.bvar 0)
                let ctx' := (ctx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                ps := ⟨ctx', limit', indTrie.overlay ci, c1, lc1, uc1⟩
          | .opaqueDecl cv _ =>
            if !needed.contains cv.name then
              ps := ⟨ctx, limit, indTrie, cache, lc, uc⟩
            else
              let c0 := cache.bumpIntern
              let (tyH, lc1, c0a) := hLiftExprIC cv.type lc c0
              match annotateCached cfPhaseAFuel ctx false 0 tyH c0a with
              | .err => ps := ⟨ctx, limit, indTrie, c0a, lc1, uc⟩
              | .ok tyA c1 =>
                let (tyRawA, uc1) := hUnliftIfChanged cv.type tyH tyA uc
                let limit' := limit + 1
                let hci : HConstInfo .anon := .axiomInfo ⟨cv.name, cv.levelParams, tyA⟩
                let ci : ConstantInfo .anon := .axiomInfo ⟨cv.name, cv.levelParams, tyRawA⟩
                let ctx' := (ctx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                ps := ⟨ctx', limit', indTrie.overlay ci, c1, lc1, uc1⟩
          | .indDecl block nP =>
            let st0 : CachedCheckState .anon := ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc, DualArena.ofEmpty 128⟩
            match checkDeclNativeSeq cfPhaseAFuel false ev st0 d with
            | .ok st1 =>
              let added := st1.env.consts
              if (basisPinHitFO block).isNone && declAnchorOkFO d &&
                  indParamsOkFO nP block && (blockParts?FO nP block).isSome &&
                  !added.isEmpty then
                planned := planned.insert i added
              ps := ⟨st1.ctx, st1.limit, st1.indTrie, st1.cache, st1.lc, st1.uc⟩
            | .error _ =>
              ps := ⟨ctx, limit, indTrie, cache, lc, uc⟩
  return planned

private def pushU32LE (b : ByteArray) (w : UInt32) : ByteArray :=
  (((b.push (w &&& 0xFF).toUInt8).push ((w >>> 8) &&& 0xFF).toUInt8).push
    ((w >>> 16) &&& 0xFF).toUInt8).push ((w >>> 24) &&& 0xFF).toUInt8

private def appendWordsLE (out : ByteArray) (ws : Array UInt32) : ByteArray := Id.run do
  let mut b := out
  for w in ws do
    b := pushU32LE b w
  return b

private def finalizeChunk (cb : ChunkBuilder) : ByteArray := Id.run do
  let totalWords := cb.approxWords
  let mut out := ByteArray.emptyWithCapacity (totalWords * 4)
  out := pushU32LE out cfk1Magic
  out := pushU32LE out (UInt32.ofNat cb.declCount)
  out := pushU32LE out (UInt32.ofNat cb.taskCount)
  out := pushU32LE out (UInt32.ofNat cb.lvlCount)
  out := appendWordsLE out cb.lvlWords
  out := pushU32LE out (UInt32.ofNat cb.exprCount)
  out := appendWordsLE out cb.exprWords
  out := pushU32LE out (UInt32.ofNat cb.evCount)
  out := appendWordsLE out cb.evWords
  out := appendWordsLE out cb.declWords
  return out

private def writeChunk (handle : IO.FS.Handle) (ch : ByteArray) : IO Unit := do
  let lenBuf := pushU32LE (ByteArray.emptyWithCapacity 4) (UInt32.ofNat ch.size)
  handle.write lenBuf
  handle.write ch

private structure BatchEncodeRes where
  chunks : Array ByteArray := #[]
  decls  : Nat := 0
  tasks  : Nat := 0
  deriving Inhabited

private def encodeDeclRange (valMode syncPrefixLen maxChunkDecls maxChunkWords : Nat)
    (ev? : Option (Evidences .anon))
    (plannedInds : Std.HashMap Nat (List (ConstantInfo .anon)))
    (decls : Array (Declaration .anon))
    (lo hi : Nat) : BatchEncodeRes := Id.run do
  let mut outChunks : Array ByteArray := #[]
  let mut cb : ChunkBuilder := match ev? with
    | some ev => pushEvidences ev ChunkBuilder.init
    | none => ChunkBuilder.init
  let mut localDecls : Nat := 0
  let mut localTasks : Nat := 0
  for i in [lo:hi] do
    if h : i < decls.size then
      if cb.declCount > 0 && (cb.declCount >= maxChunkDecls || cb.approxWords >= maxChunkWords) then
        outChunks := outChunks.push (finalizeChunk cb)
        cb := ChunkBuilder.init
      let prevTasks := cb.taskCount
      let effMode := if i < syncPrefixLen then 0 else valMode
      let planned? := if i < syncPrefixLen then none else plannedInds[i]?
      let cb0 := cb
      cb := {}
      cb := pushDecl effMode decls[i] cb0 planned?
      localDecls := localDecls + 1
      localTasks := localTasks + (cb.taskCount - prevTasks)
  if cb.declCount > 0 then
    outChunks := outChunks.push (finalizeChunk cb)
  return { chunks := outChunks, decls := localDecls, tasks := localTasks }

private def parseNatArg? (s : String) : Option Nat :=
  if s.isEmpty then none else s.toNat?

end NativeExport

open NativeExport in
def main (args : List String) : IO UInt32 := do
  let allowUnverifiedPartial := args.contains "--allow-unverified-partial"
  let allowCustomLiteralSupport := args.contains "--allow-custom-literal-support"
  let parInd := args.contains "--par-ind"
  let showProfile := args.contains "--profile"
  let posArgs := args.filter fun a =>
    a != "--allow-unverified-partial" && a != "--allow-custom-literal-support" &&
      a != "--par-ind" && a != "--profile"
  let parsed : Except String (System.FilePath × System.FilePath × Option Nat × Nat) :=
    match posArgs with
    | [i, o] => .ok (System.FilePath.mk i, System.FilePath.mk o, none, 2)
    | [i, o, n] =>
      if n == "0" || n == "all" then .ok (System.FilePath.mk i, System.FilePath.mk o, none, 2)
      else match parseNatArg? n with
        | some k => .ok (System.FilePath.mk i, System.FilePath.mk o, some k, 2)
        | none => .error s!"invalid max_decls '{n}' (expected non-negative integer or 'all')"
    | [i, o, n, m] =>
      let limE : Except String (Option Nat) :=
        if n == "0" || n == "all" then .ok none
        else match parseNatArg? n with
          | some k => .ok (some k)
          | none => .error s!"invalid max_decls '{n}' (expected non-negative integer or 'all')"
      match limE, parseNatArg? m with
      | .ok lim, some k => .ok (System.FilePath.mk i, System.FilePath.mk o, lim, k)
      | .error e, _ => .error e
      | _, none => .error s!"invalid mode '{m}' (expected 0, 1, or 2)"
    | _ =>
      .error "usage: DumpCfkc <input.ixe> <out.cfkc> [max_decls|all] [mode:0|1|2] [--par-ind] [--allow-custom-literal-support] [--allow-unverified-partial]"
  let (inPath, outPath, maxDecls?, valMode) ← match parsed with
    | .ok v => pure v
    | .error msg =>
      IO.eprintln msg
      return 2
  unless valMode == 0 || valMode == 1 || valMode == 2 do
    IO.eprintln s!"unsupported mode {valMode} (expected 0, 1, or 2)"
    return 2
  if !allowUnverifiedPartial && maxDecls?.isSome then
    IO.eprintln "refusing max_decls prefix cap without --allow-unverified-partial"
    return 2

  let pins : Ix.Kernel.Admission.RolePins :=
    if allowCustomLiteralSupport then .trustAnchors else .committed
  let t0 ← IO.monoNanosNow
  let (ev, allDecls, skippedCnt, bound) ←
    try
      if allowUnverifiedPartial then
        prepareFromIxeUnverified inPath 16
      else
        prepareFromIxeVerified inPath 16 pins showProfile
    catch e =>
      IO.eprintln s!"DumpCfkc error: {e}"
      return 1
  if !allowUnverifiedPartial && skippedCnt > 0 then
    IO.eprintln s!"DumpCfkc refusing partial export: skipped={skippedCnt}"
    return 1
  let tPrep ← IO.monoNanosNow
  let decls := match maxDecls? with
    | none => allDecls
    | some n => allDecls.extract 0 (min n allDecls.size)
  let syncPrefixLen := if valMode == 0 then 0 else computeSyncPrefixLen decls

  let maxChunkWords : Nat := 1 <<< 20 -- 4 MiB target per CFK1 chunk
  let maxChunkDecls : Nat := 512
  let handle ← IO.FS.Handle.mk outPath .write
  let hdr0 := pushU32LE (pushU32LE (ByteArray.emptyWithCapacity 8) cfkcMagic) 0
  handle.write hdr0
  let mut totalChunks : Nat := 0
  let mut totalBytes : Nat := 8
  let mut totalDecls : Nat := 0
  let mut totalTasks : Nat := 0

  if valMode == 1 then
    let mut cb : ChunkBuilder := pushEvidences ev ChunkBuilder.init
    let mut ps : PlanState := PlanState.init decls.size
    let mut idx : Nat := 0
    for d in decls do
      if cb.declCount > 0 && (cb.declCount >= maxChunkDecls || cb.approxWords >= maxChunkWords) then
        let ch := finalizeChunk cb
        writeChunk handle ch
        totalChunks := totalChunks + 1
        totalBytes := totalBytes + 4 + ch.size
        cb := ChunkBuilder.init
      let prevTasks := cb.taskCount
      let cb0 := cb
      let ps0 := ps
      cb := {}
      ps := PlanState.dummy
      match pushDeclMode1 ev (idx < syncPrefixLen) parInd d cb0 ps0 with
      | .ok (cb', ps') =>
        cb := cb'
        ps := ps'
      | .error e =>
        handle.flush
        try IO.FS.removeFile outPath catch _ => pure ()
        IO.eprintln s!"DumpCfkc mode=1 failed at decl {totalDecls}: {e}"
        return 1
      idx := idx + 1
      totalDecls := totalDecls + 1
      totalTasks := totalTasks + (cb.taskCount - prevTasks)
    if cb.declCount > 0 then
      let ch := finalizeChunk cb
      writeChunk handle ch
      totalChunks := totalChunks + 1
      totalBytes := totalBytes + 4 + ch.size
  else
    let plannedInds : Std.HashMap Nat (List (ConstantInfo .anon)) :=
      if parInd && valMode != 0 then planParIndDecls ev syncPrefixLen decls else {}
    let numBatches : Nat :=
      if decls.isEmpty then 0 else (decls.size + maxChunkDecls - 1) / maxChunkDecls
    if numBatches == 1 then
      let res := encodeDeclRange valMode syncPrefixLen maxChunkDecls maxChunkWords (some ev) plannedInds decls 0 decls.size
      for ch in res.chunks do
        writeChunk handle ch
        totalChunks := totalChunks + 1
        totalBytes := totalBytes + 4 + ch.size
      totalDecls := totalDecls + res.decls
      totalTasks := totalTasks + res.tasks
    else if numBatches > 1 then
      let _ ← (unsafe Runtime.markPersistent decls : BaseIO _)
      let _ ← (unsafe Runtime.markPersistent plannedInds : BaseIO _)
      let maxInFlight : Nat := 64
      let ringCap : Nat := min maxInFlight numBatches
      let emptyTask : Task BatchEncodeRes := Task.pure default
      let spawnBatch : Nat → Task BatchEncodeRes := fun b =>
        let lo := b * maxChunkDecls
        let hi := min decls.size ((b + 1) * maxChunkDecls)
        let ev? := if b == 0 then some ev else none
        Task.spawn fun () =>
          encodeDeclRange valMode syncPrefixLen maxChunkDecls maxChunkWords ev? plannedInds decls lo hi
      let mut queue : Array (Task BatchEncodeRes) := Array.emptyWithCapacity ringCap
      let mut nextSpawn : Nat := 0
      while nextSpawn < ringCap do
        queue := queue.push (spawnBatch nextSpawn)
        nextSpawn := nextSpawn + 1
      let mut head : Nat := 0
      for _ in [:numBatches] do
        let res := (queue.getD head emptyTask).get
        if nextSpawn < numBatches then
          queue := queue.set! head (spawnBatch nextSpawn)
          nextSpawn := nextSpawn + 1
        else
          queue := queue.set! head emptyTask
        head := (head + 1) % ringCap
        for ch in res.chunks do
          writeChunk handle ch
          totalChunks := totalChunks + 1
          totalBytes := totalBytes + 4 + ch.size
        totalDecls := totalDecls + res.decls
        totalTasks := totalTasks + res.tasks

  handle.rewind
  let hdrFinal := pushU32LE (pushU32LE (ByteArray.emptyWithCapacity 8) cfkcMagic)
    (UInt32.ofNat totalChunks)
  handle.write hdrFinal
  handle.flush
  let t1 ← IO.monoNanosNow
  let sec := Float.ofNat (t1 - t0) / 1.0e9
  let prepSec := Float.ofNat (tPrep - t0) / 1.0e9
  let encSec := Float.ofNat (t1 - tPrep) / 1.0e9
  IO.println s!"dump_cfkc mode={valMode} verified={!allowUnverifiedPartial} bound={bound} decls={totalDecls} tasks={totalTasks} skipped={skippedCnt} chunks={totalChunks} bytes={totalBytes} s={sec} sync_prefix={syncPrefixLen} prep_s={prepSec} encode_s={encSec}"
  return 0
