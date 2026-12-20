import Ix.Address.Admission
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
    <input.ixe> <out.cfkc> [max_decls|all] [mode:0|1|2] [--allow-unverified-partial]

Modes:
  mode = 1:           Zero-trust-gap planned annotations verified bit-for-bit in parallel Phase B
  mode = 2 (default): Phase-A certified `annotateCached` + Phase-B parallel `infer`/`isDefEq`
  mode = 0:           100% synchronous Phase-A `checkDeclNativeSeq`
-/

open Ix.Kernel Ix.Kernel.Reader

namespace NativeExport

local instance : Inhabited Address := ⟨⟨ByteArray.empty⟩⟩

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

private def mergeEdges (a b : Std.HashMap Address (Array Address)) :
    Std.HashMap Address (Array Address) :=
  b.fold (fun m k vs => m.insert k ((m.getD k #[]) ++ vs.filter (!(m.getD k #[]).contains ·))) a

private def prepareFromIxeVerified (path : System.FilePath) (workers : Nat := 16) :
    IO (Evidences .anon × Array (Declaration .anon) × Nat × Bool) := do
  let bytes ← IO.FS.readBinFile path
  let env ← IO.ofExcept ((Ixon.deEnvVerifiedForVerify bytes Ixon.loadMaxDepth workers).mapError
    fun e => IO.userError s!"ixe verification failed: {e}")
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
  if let .error e := Ix.Kernel.Admission.admitPinnedRoles .committed roleTable then
    throw (IO.userError s!"role pins rejected: {Ix.RoleBinding.Artifact.Error.admission e}")
  let rawConsts := env.consts.toArray
  let n := rawConsts.size
  let chunk := if workers ≤ 1 then n else (n + workers - 1) / workers
  let mut tasks : Array (Task (Except String (Array (Address × Ixon.Constant)))) := #[]
  if n > 0 then
    let numChunks := if chunk == 0 then 1 else (n + chunk - 1) / chunk
    for w in [0:numChunks] do
      let lo := w * chunk
      let hi := min n ((w + 1) * chunk)
      if lo < hi then
        tasks := tasks.push <| Task.spawn (prio := .dedicated) fun () => Id.run do
          let mut out := Array.emptyWithCapacity (hi - lo)
          for i in [lo:hi] do
            let (a, lc) := rawConsts[i]!
            match lc.get with
            | .ok c => out := out.push (a, c)
            | .error e => return .error s!"decode const {i} ({a}): {e}"
          return .ok out
  let mut consts : Array (Address × Ixon.Constant) := Array.emptyWithCapacity n
  for t in tasks do
    let part ← IO.ofExcept (t.get.mapError IO.userError)
    consts := consts ++ part
  let (logicalList, tierArr) := Ix.Kernel.Admission.partitionTier consts.toList
  unless tierArr.isEmpty do
    throw (IO.userError s!"refusing .ixe with {tierArr.size} typing-tier record(s) (pass --allow-unverified-partial to override)")
  let mut fullStore : Std.HashMap Address Ixon.Constant := Std.HashMap.emptyWithCapacity (consts.size + 1024)
  for (a, c) in consts do fullStore := fullStore.insert a c
  let pre : Prelude .anon ←
    if bound then
      if let .error e := Ix.RoleBinding.Artifact.checkBindings roleTable fullStore then
        throw (IO.userError s!"checkBindings failed: {e}")
      let preRecords ← IO.ofExcept
        ((Ix.RoleBinding.preludeRecords roleTable (fullStore[·]?) Ix.Kernel.preludeShape).mapError
          fun e => IO.userError s!"preludeRecords failed: {e}")
      let pre ← IO.ofExcept
        ((readPrelude roleTable preRecords #[] env.blobs.toList).mapError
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
  let mut allKeys := Array.emptyWithCapacity store.size
  for (a, _) in store do allKeys := allKeys.push a
  let sortedKeys := allKeys.qsort addrLt
  let ordered := postorder store extra (first ++ sortedKeys) store.size
  let hints := Benchmarks.Kernel.CheckIxeStep.Hints.ofStore store env.anonHints
  let blobsFn : Address → Option ByteArray := fun a =>
    env.blobs[a]? <|> (pre.blobs.find? (·.1 == a)).map (·.2)
  let keysObj := keysOf look roles records
  let cx : Ctx .anon :=
    { store := look, blob := blobsFn, roles, index, hint := hints.lookup,
      reconstruct := fun _ => none, keys := keysObj }
  let mut rState := pre.state
  let mut decls : Array (Declaration .anon) := Array.emptyWithCapacity ordered.size
  for a in ordered do
    let some c := store[a]? | continue
    match readRecord cx rState a c with
    | .ok r =>
      rState := rState.commit r
      decls := decls ++ r.decls
    | .error e =>
      throw (IO.userError s!"readRecord failed at {a}: {e}")
  let ev := evidenceOf cx rState roleTable
  let prepared := Ix.Kernel.Frontend.preparePrelude pre.ix decls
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
  let mut allKeys := Array.emptyWithCapacity store.size
  for (a, _) in store do allKeys := allKeys.push a
  let sortedKeys := allKeys.qsort addrLt
  let ordered := postorder store extra (first ++ sortedKeys) store.size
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
      decls := decls ++ r.decls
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
  for i in [:8] do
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

private def ChunkBuilder.approxWords (cb : ChunkBuilder) : Nat :=
  6 + cb.lvlWords.size + cb.exprWords.size + cb.evWords.size + cb.declWords.size

private def encLevel (l : Level) (cb : ChunkBuilder) : UInt32 × ChunkBuilder :=
  match cb.lvlMap[l]? with
  | some id => (id, cb)
  | none =>
    let (ws', cb1) := match l with
      | .zero => (cb.lvlWords.push 0, cb)
      | .succ u =>
        let (iu, c1) := encLevel u cb
        ((c1.lvlWords.push 1).push iu, c1)
      | .max u v =>
        let (iu, c1) := encLevel u cb
        let (iv, c2) := encLevel v c1
        (((c2.lvlWords.push 2).push iu).push iv, c2)
      | .imax u v =>
        let (iu, c1) := encLevel u cb
        let (iv, c2) := encLevel v c1
        (((c2.lvlWords.push 3).push iu).push iv, c2)
      | .param p => ((cb.lvlWords.push 4).push (UInt32.ofNat p), cb)
    let id := UInt32.ofNat cb1.lvlCount
    (id, { cb1 with
      lvlWords := ws'
      lvlCount := cb1.lvlCount + 1
      lvlMap := cb1.lvlMap.insert l id })

private def encExpr (e : Expr .anon) (cb : ChunkBuilder) : UInt32 × ChunkBuilder :=
  match cb.exprMap[e]? with
  | some id => (id, cb)
  | none =>
    let (ws', cb1) := match e with
      | .bvar i => ((cb.exprWords.push 0).push (UInt32.ofNat i), cb)
      | .fvar i ty =>
        let (ti, c1) := encExpr ty cb
        (((c1.exprWords.push 1).push (UInt32.ofNat i)).push ti, c1)
      | .sort u =>
        let (iu, c1) := encLevel u cb
        ((c1.exprWords.push 2).push iu, c1)
      | .const k us => Id.run do
        let mut c := cb
        let mut lids : Array UInt32 := Array.emptyWithCapacity us.length
        for u in us do
          let (iu, c') := encLevel u c
          c := c'
          lids := lids.push iu
        let mut ws := pushKey (c.exprWords.push 3) k
        ws := ws.push (UInt32.ofNat lids.size)
        for iu in lids do ws := ws.push iu
        return (ws, c)
      | .app f a =>
        let (fi, c1) := encExpr f cb
        let (ai, c2) := encExpr a c1
        (((c2.exprWords.push 4).push fi).push ai, c2)
      | .lam ty b bm =>
        let (ti, c1) := encExpr ty cb
        let (bi, c2) := encExpr b c1
        (pushBinderMeta (((c2.exprWords.push 5).push ti).push bi) bm, c2)
      | .forallE ty b bm =>
        let (ti, c1) := encExpr ty cb
        let (bi, c2) := encExpr b c1
        (pushBinderMeta (((c2.exprWords.push 6).push ti).push bi) bm, c2)
      | .letE ty v b lm =>
        let (ti, c1) := encExpr ty cb
        let (vi, c2) := encExpr v c1
        let (bi, c3) := encExpr b c2
        (pushLetMeta ((((c3.exprWords.push 7).push ti).push vi).push bi) lm, c3)
      | .lit (.natVal n) =>
        (pushBigNat (cb.exprWords.push 8) n, cb)
      | .lit (.strVal s) => Id.run do
        let cs := s.toList
        let mut ws := (cb.exprWords.push 9).push (UInt32.ofNat cs.length)
        for ch in cs do
          ws := ws.push (UInt32.ofNat ch.toNat)
        return (ws, cb)
      | .proj sn idx sub =>
        let (si, c1) := encExpr sub cb
        let ws := ((pushKey (c1.exprWords.push 10) sn).push (UInt32.ofNat idx)).push si
        (ws, c1)
    let id := UInt32.ofNat cb1.exprCount
    (id, { cb1 with
      exprWords := ws'
      exprCount := cb1.exprCount + 1
      exprMap := cb1.exprMap.insert e id })

private def pushConstValIds (ws : Array UInt32) (cv : ConstantVal .anon) (cb : ChunkBuilder) :
    Array UInt32 × ChunkBuilder :=
  let (tyId, cb1) := encExpr cv.type cb
  let ws1 := pushKey ws cv.name
  let ws2 := pushNatList ws1 cv.levelParams
  (ws2.push tyId, cb1)

private def pushEvidences (ev : Evidences .anon) (cb : ChunkBuilder) : ChunkBuilder := Id.run do
  let mut c := cb
  let mut ws := c.evWords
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
  return { c with evWords := ws, evCount := c.evCount + entries.length }

private def canUseParallelMode (isDefn : Bool) (cv : ConstantVal .anon) : Bool :=
  !keyIsCompilerTrustFO cv.name &&
    (!isDefn || !(keyListContainsFO natOpNames cv.name || keyListContainsFO natDivModNames cv.name))

private def pushDecl (valMode : Nat) (d : Declaration .anon) (cb : ChunkBuilder) : ChunkBuilder :=
  match d with
  | .defnDecl cv val hint =>
    let m : Nat := if valMode != 0 && canUseParallelMode true cv then valMode else 0
    let (ws1, c1) := pushConstValIds ((cb.declWords.push 0).push (UInt32.ofNat m)) cv cb
    let (vi, c2) := encExpr val c1
    let ws2 := pushHint (ws1.push vi) hint
    { c2 with
      declWords := ws2
      declCount := c2.declCount + 1
      taskCount := c2.taskCount + (if m != 0 then 1 else 0) }
  | .thmDecl cv val =>
    let m : Nat := if valMode != 0 && canUseParallelMode false cv then valMode else 0
    let (ws1, c1) := pushConstValIds ((cb.declWords.push 1).push (UInt32.ofNat m)) cv cb
    let (vi, c2) := encExpr val c1
    { c2 with
      declWords := ws1.push vi
      declCount := c2.declCount + 1
      taskCount := c2.taskCount + (if m != 0 then 1 else 0) }
  | .opaqueDecl cv val =>
    let m : Nat := if valMode != 0 && canUseParallelMode false cv then valMode else 0
    let (ws1, c1) := pushConstValIds ((cb.declWords.push 2).push (UInt32.ofNat m)) cv cb
    let (vi, c2) := encExpr val c1
    { c2 with
      declWords := ws1.push vi
      declCount := c2.declCount + 1
      taskCount := c2.taskCount + (if m != 0 then 1 else 0) }
  | .axiomDecl cv =>
    let (ws1, c1) := pushConstValIds (cb.declWords.push 3) cv cb
    { c1 with declWords := ws1, declCount := c1.declCount + 1 }
  | .basisDecl bk =>
    let ws1 := pushBasisKind (cb.declWords.push 4) bk
    { cb with declWords := ws1, declCount := cb.declCount + 1 }
  | .indDecl block numParams => Id.run do
    let mut c := cb
    let mut ws := ((c.declWords.push 5).push (UInt32.ofNat numParams)).push (UInt32.ofNat block.length)
    for ci in block do
      match ci with
      | .indInfo cv caps =>
        let (ws1, c1) := pushConstValIds (ws.push 3) cv c
        c := c1
        ws := pushIndCaps ws1 caps
      | .ctorInfo cv np nf =>
        let (ws1, c1) := pushConstValIds (ws.push 4) cv c
        c := c1
        ws := (ws1.push (UInt32.ofNat np)).push (UInt32.ofNat nf)
      | .recInfo cv majIdx rp rules =>
        let (ws1, c1) := pushConstValIds (ws.push 5) cv c
        c := c1
        ws := ((ws1.push (UInt32.ofNat majIdx)).push (UInt32.ofNat rp)).push (UInt32.ofNat rules.length)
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
      | _ => pure ()
    return { c with declWords := ws, declCount := c.declCount + 1 }
  | .quotDecl qk cv =>
    let (ws1, c1) := pushConstValIds (pushQuotKind (cb.declWords.push 6) qk) cv cb
    { c1 with declWords := ws1, declCount := c1.declCount + 1 }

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

private def pushDeclMode1 (ev : Evidences .anon) (d : Declaration .anon)
    (cb : ChunkBuilder) (ps : PlanState) : Except String (ChunkBuilder × PlanState) :=
  match ps with
  | ⟨ctx, limit, indTrie, cache, lc, uc⟩ =>
    match d with
    | .defnDecl cv val hint =>
      if !canUseParallelMode true cv then
        let st0 : CachedCheckState .anon :=
          ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc⟩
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
            let (ws1, c1b) := pushConstValIds ((cb.declWords.push 0).push 1) cv cb
            let (vi, c2b) := encExpr val c1b
            let ws2 := pushHint (ws1.push vi) hint
            let (pTyI, c3b) := encExpr tyRawA c2b
            let (pValI, c4b) := encExpr valRawA c3b
            let cb' := { c4b with
              declWords := (ws2.push pTyI).push pValI
              declCount := c4b.declCount + 1
              taskCount := c4b.taskCount + 1 }
            .ok (cb', ⟨ctx', limit', indTrie', c2, lc2, uc2⟩)
    | .thmDecl cv val =>
      if !canUseParallelMode false cv then
        let st0 : CachedCheckState .anon :=
          ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc⟩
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
          let ci : ConstantInfo .anon := .thmInfo cvInst val
          let ctx' := (ctx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
          let indTrie' := indTrie.overlay ci
          let (ws1, c1b) := pushConstValIds ((cb.declWords.push 1).push 1) cv cb
          let (vi, c2b) := encExpr val c1b
          let (pTyI, c3b) := encExpr tyRawA c2b
          let cb' := { c3b with
            declWords := (ws1.push vi).push pTyI
            declCount := c3b.declCount + 1
            taskCount := c3b.taskCount + 1 }
          .ok (cb', ⟨ctx', limit', indTrie', c1, lc1, uc1⟩)
    | .opaqueDecl cv val =>
      if !canUseParallelMode false cv then
        let st0 : CachedCheckState .anon :=
          ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc⟩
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
          let (ws1, c1b) := pushConstValIds ((cb.declWords.push 2).push 1) cv cb
          let (vi, c2b) := encExpr val c1b
          let (pTyI, c3b) := encExpr tyRawA c2b
          let cb' := { c3b with
            declWords := (ws1.push vi).push pTyI
            declCount := c3b.declCount + 1
            taskCount := c3b.taskCount + 1 }
          .ok (cb', ⟨ctx', limit', indTrie', c1, lc1, uc1⟩)
    | _ =>
      let st0 : CachedCheckState .anon :=
        ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc⟩
      match checkDeclNativeSeq cfPhaseAFuel false ev st0 d with
      | .error _ => .error "mode1 sync decl failed"
      | .ok st1 =>
        let ps' : PlanState :=
          ⟨st1.ctx, st1.limit, st1.indTrie, st1.cache, st1.lc, st1.uc⟩
        .ok (pushDecl 0 d cb, ps')

private def wordsToBytes (ws : Array UInt32) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (ws.size * 4)
  for w in ws do
    out := out.push (w &&& 0xFF).toUInt8
    out := out.push ((w >>> 8) &&& 0xFF).toUInt8
    out := out.push ((w >>> 16) &&& 0xFF).toUInt8
    out := out.push ((w >>> 24) &&& 0xFF).toUInt8
  return out

private def finalizeChunk (cb : ChunkBuilder) : ByteArray := Id.run do
  let totalWords := cb.approxWords
  let mut ws := Array.emptyWithCapacity totalWords
  ws := ws.push cfk1Magic
  ws := ws.push (UInt32.ofNat cb.declCount)
  ws := ws.push (UInt32.ofNat cb.taskCount)
  ws := ws.push (UInt32.ofNat cb.lvlCount)
  ws := ws ++ cb.lvlWords
  ws := ws.push (UInt32.ofNat cb.exprCount)
  ws := ws ++ cb.exprWords
  ws := ws.push (UInt32.ofNat cb.evCount)
  ws := ws ++ cb.evWords
  ws := ws ++ cb.declWords
  return wordsToBytes ws

private def pushU32LE (b : ByteArray) (w : UInt32) : ByteArray :=
  (((b.push (w &&& 0xFF).toUInt8).push ((w >>> 8) &&& 0xFF).toUInt8).push
    ((w >>> 16) &&& 0xFF).toUInt8).push ((w >>> 24) &&& 0xFF).toUInt8

private def parseNatArg? (s : String) : Option Nat :=
  if s.isEmpty then none else s.toNat?

end NativeExport

open NativeExport in
def main (args : List String) : IO UInt32 := do
  let allowUnverifiedPartial := args.contains "--allow-unverified-partial"
  let posArgs := args.filter (· != "--allow-unverified-partial")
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
      .error "usage: DumpCfkc <input.ixe> <out.cfkc> [max_decls|all] [mode:0|1|2] [--allow-unverified-partial]"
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

  let t0 ← IO.monoNanosNow
  let (ev, allDecls, skippedCnt, bound) ←
    try
      if allowUnverifiedPartial then
        prepareFromIxeUnverified inPath 16
      else
        prepareFromIxeVerified inPath 16
    catch e =>
      IO.eprintln s!"DumpCfkc error: {e}"
      return 1
  if !allowUnverifiedPartial && skippedCnt > 0 then
    IO.eprintln s!"DumpCfkc refusing partial export: skipped={skippedCnt}"
    return 1
  let decls := match maxDecls? with
    | none => allDecls
    | some n => allDecls.extract 0 (min n allDecls.size)

  let mut chunks : Array ByteArray := #[]
  let mut cb : ChunkBuilder := pushEvidences ev {}
  let mut ps : PlanState := if valMode == 1 then PlanState.init decls.size else PlanState.dummy
  let maxChunkWords : Nat := 1 <<< 20 -- 4 MiB target per CFK1 chunk
  let maxChunkDecls : Nat := 512
  let mut totalDecls : Nat := 0
  let mut totalTasks : Nat := 0

  for d in decls do
    if cb.declCount > 0 && (cb.declCount >= maxChunkDecls || cb.approxWords >= maxChunkWords) then
      chunks := chunks.push (finalizeChunk cb)
      cb := {}
    let prevTasks := cb.taskCount
    if valMode == 1 then
      let cb0 := cb
      let ps0 := ps
      cb := {}
      ps := PlanState.dummy
      match pushDeclMode1 ev d cb0 ps0 with
      | .ok (cb', ps') =>
        cb := cb'
        ps := ps'
      | .error e =>
        IO.eprintln s!"DumpCfkc mode=1 failed at decl {totalDecls}: {e}"
        return 1
    else
      let cb0 := cb
      cb := {}
      cb := pushDecl valMode d cb0
    totalDecls := totalDecls + 1
    totalTasks := totalTasks + (cb.taskCount - prevTasks)

  if cb.declCount > 0 then
    chunks := chunks.push (finalizeChunk cb)

  let mut totalBytes : Nat := 8
  for ch in chunks do
    totalBytes := totalBytes + 4 + ch.size
  let mut out := ByteArray.emptyWithCapacity totalBytes
  out := pushU32LE out cfkcMagic
  out := pushU32LE out (UInt32.ofNat chunks.size)
  for ch in chunks do
    out := pushU32LE out (UInt32.ofNat ch.size)
    out := out ++ ch
  IO.FS.writeBinFile outPath out
  let t1 ← IO.monoNanosNow
  let sec := Float.ofNat (t1 - t0) / 1.0e9
  IO.println s!"dump_cfkc mode={valMode} verified={!allowUnverifiedPartial} bound={bound} decls={totalDecls} tasks={totalTasks} skipped={skippedCnt} chunks={chunks.size} bytes={out.size} s={sec}"
  return 0
