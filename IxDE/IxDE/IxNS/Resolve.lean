import Ix.Address
import Ix.TagRegistry
import Ix.Version
import IxDE.IxNS.Hcbpt
import IxDE.IxNS.Types
import IxDE.IxNS.Auth
import IxDE.IxNS.Transition

/-!
# `IxDE.IxNS.Resolve` — Recursive Longest-Prefix `Lean.Name` Resolution, `.in.*` Overlays, `ix.lock.ixon`, & Credible Exit

Implements the pure recursive resolution layer (`IxNS : Lean.Name → Address(Ixon.Proof)`):
1. **Cycle-Free Root `.` (`Lean.Name.anonymous`):**
   `resolve(snapshot, .anonymous) = snapshot.rootProofAddr`, while every non-empty `Lean.Name`
   verifies against `snapshot.trie` (`F8 40` `InclusionProof`).
2. **Protocol-Reserved `.in.*` Local Overlay (`OverlayMode.shallowShadow | .deepMerge`):**
   - `.in.*` names resolve STRICTLY in `LocalOverlay` (never leaking to `.` or remote zones!).
   - Explicit tombstones are permitted on `.parentRevocable` / local names, and **blocked**
     against `.governanceClawback` / `.irrevocable` protected zones.
3. **Recursive Longest-Prefix Delegation Walk (`E8 21`):**
   - Resolves `.` → `.google` → `.google.ix` → `.google.ix.lanes.alice` recursively across
     delegated sub-namespace `ZoneSnapshot`s with cycle-safe fuel and `F8 40` inclusion proof.
   - Propagates `.maxDelegationHopsExceeded` and `.zoneNotFound` fail-closed (ONLY falls back
     from `activeZoneAid` to `rootZoneAid` on `.nameNotFound`, `P1-6`!).
4. **Zero-JSON `ix.lock.ixon` (`E9 12` `artifactPin` w/ disjoint 12-byte magic, `P2-1`) + Per-Mount Scoped Nix `follows` (`P1-6`):**
   - Each mount's `follows` rules are strictly scoped to prefixes inside that mount's `petname`
     (a mount can NEVER rewrite unrelated prefixes like `.mathlib.*` globally!).
5. **Credible Exit / Alternate-Root Switching (`switchRoot`):**
   - Switching `.` to any alternate root (including `.irrevocable` roots) requires **zero**
     hash or proof rewrites.
6. **Hardened Canonical Projections (`P1-6`, `P2-5`):**
   - `projectPosixPath` rejects `.`, `..`, `/`, `\`, `\0`, empty, and control characters fail-closed!
   - `projectHttpsUrl` validates `gatewayHost` against RFC 3986 host syntax fail-closed!

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxNS

open Ix
open Ix.TagRegistry
open Ix.Crypto.Hcbpt512
open IxDE.IxNS.Wire

/-! ## 1. Explicit Plan 9 `.in.*` Local Overlay (`shallowShadow` vs `deepMerge` + Tombstones) -/

inductive OverlayMode where
  | shallowShadow  -- overlay prefix completely shadows underlying subtree
  | deepMerge      -- overlay entries override specific names while falling through on misses
  deriving BEq, DecidableEq, Repr, Inhabited

inductive OverlayEntry where
  | bind (proofAddr : Address)
  | tombstone
  deriving BEq, DecidableEq, Repr, Inhabited

structure LocalOverlay where
  mode    : OverlayMode := .deepMerge
  entries : List (NsName × OverlayEntry) := []
  deriving BEq, Repr, Inhabited

namespace LocalOverlay

def empty (mode : OverlayMode := .deepMerge) : LocalOverlay := { mode, entries := [] }

def lookup (ov : LocalOverlay) (nm : NsName) : Option OverlayEntry :=
  (ov.entries.find? (fun p => p.1 == nm)).map Prod.snd

def setBind (ov : LocalOverlay) (nm : NsName) (addr : Address) : LocalOverlay :=
  { ov with entries := (nm, .bind addr) :: ov.entries.filter (fun p => p.1 != nm) }

def setTombstone (ov : LocalOverlay) (nm : NsName) : LocalOverlay :=
  { ov with entries := (nm, .tombstone) :: ov.entries.filter (fun p => p.1 != nm) }

/-- True iff in `shallowShadow` mode an overlay entry shadows a strict prefix of `nm`. -/
def isShadowed (ov : LocalOverlay) (nm : NsName) : Bool :=
  match ov.mode with
  | .deepMerge => false
  | .shallowShadow =>
    ov.entries.any fun (k, _) => k != nm && k.isPrefixOf nm

end LocalOverlay

/-! ## 2. Zero-JSON `ix.lock.ixon` (`E9 12` `artifactPin`) + Per-Mount Scoped Nix `follows` Overrides -/

/-- Disjoint 12-byte sub-magic (`0xFFFFFFFF || "IXNSLCK\x01"`) under `E9 12` (`artifactPin`)
    eliminating any prefix collision with un-subkinded `E9` string-length-prefixed formats (`P2-1`). -/
def IX_LOCKFILE_MAGIC : List UInt8 :=
  [0xFF, 0xFF, 0xFF, 0xFF, 0x49, 0x58, 0x4E, 0x53, 0x4C, 0x43, 0x4B, 0x01]

private def stripPrefixBytes (pfx bs : List UInt8) : Option (List UInt8) :=
  match pfx, bs with
  | [], rest => some rest
  | a :: as, b :: rest => if a == b then stripPrefixBytes as rest else none
  | _ :: _, [] => none

/-- One pinned external namespace mount inside `ix.lock.ixon` (ZERO JSON).
    Every `(fromP, toP)` in `follows` MUST satisfy `petname.isPrefixOf fromP` (`P1-6`). -/
structure LockMount where
  petname       : NsName
  zoneAid       : Address
  epochSeq      : UInt64
  stateRoot     : Address
  fetchLocators : List String := []
  follows       : List (NsName × NsName) := []
  deriving BEq, DecidableEq, Repr, Inhabited

namespace LockMount

/-- True iff every `follows` rule in this mount is strictly confined within `m.petname` (`P1-6`). -/
def followsScopedValid (m : LockMount) : Bool :=
  m.follows.all fun (fromP, _) => !fromP.isAnonymous && m.petname.isPrefixOf fromP

def encodeBytes (m : LockMount) : Except String (List UInt8) := do
  if !m.followsScopedValid then
    throw s!"lockMount: follows rule escapes declaring mount '{m.petname.toDotString}'"
  let pBs ← m.petname.encodeBytes
  let zBs ← encAddr64 m.zoneAid
  let sBs ← encAddr64 m.stateRoot
  let fBs ← encList encStr m.fetchLocators
  let flBs ← encList (fun (a, b) => do
    let aBs ← a.encodeBytes
    let bBs ← b.encodeBytes
    return aBs ++ bBs) m.follows
  return pBs ++ zBs ++ encU64LE m.epochSeq ++ sBs ++ fBs ++ flBs

def decodeBytes (bs : List UInt8) : Option (LockMount × List UInt8) := do
  let (petname, r1) ← NsName.decodeBytes bs
  let (zoneAid, r2) ← decAddr64 r1
  let (epochSeq, r3) ← decU64LE r2
  let (stateRoot, r4) ← decAddr64 r3
  let (fetchLocators, r5) ← decList decStr r4
  let (follows, r6) ← decList (fun xs => do
    let (a, x1) ← NsName.decodeBytes xs
    let (b, x2) ← NsName.decodeBytes x1
    return ((a, b), x2)) r5
  let m : LockMount := { petname, zoneAid, epochSeq, stateRoot, fetchLocators, follows }
  if !m.followsScopedValid then none
  else return (m, r6)

end LockMount

/-- Canonical binary `ix.lock.ixon` lockfile (`E9 12` `artifactPin`, ZERO JSON). -/
structure IxLockFile where
  mounts : List LockMount := []
  deriving BEq, DecidableEq, Repr, Inhabited

namespace IxLockFile

def empty : IxLockFile := { mounts := [] }

def findMount? (lf : IxLockFile) (petname : NsName) : Option LockMount :=
  lf.mounts.find? (fun m => m.petname == petname)

/-- Longest-prefix matching pinned mount in `lf` for `name`. -/
def longestMount? (lf : IxLockFile) (name : NsName) : Option (LockMount × NsName) :=
  let cands := lf.mounts.filterMap fun m =>
    (m.petname.stripPrefix? name).map fun rem => (m, rem)
  cands.foldl (fun best cur =>
    match best with
    | none => some cur
    | some b => if cur.1.petname.length > b.1.petname.length then some cur else best) none

/-- Rewrite `name` using ONLY the `follows` rules of the longest-prefix owning mount `m`
    AND strictly enforcing `m.petname.isPrefixOf fromP` (`P1-6`: a mount can NEVER hijack
    an unrelated prefix outside its own `petname`!). Bounded by `maxHops` against cycles. -/
def applyFollows (lf : IxLockFile) (name : NsName) (maxHops : Nat := 8) : NsName :=
  let rec loop : Nat → NsName → NsName
    | 0, cur => cur
    | fuel + 1, cur =>
      match lf.longestMount? cur with
      | none => cur
      | some (mount, _) =>
        let scopedFollows := mount.follows.filter fun (fromP, _) =>
          !fromP.isAnonymous && mount.petname.isPrefixOf fromP
        let matched? := scopedFollows.findSome? fun (fromP, toP) =>
          (fromP.stripPrefix? cur).map fun rem => toP.append rem
        match matched? with
        | none => cur
        | some rewritten =>
          if rewritten == cur then cur
          else loop fuel rewritten
  loop maxHops name

def encodeCanonical (lf : IxLockFile) (ver : IxVersion := IxVersion.current) :
    Except String ByteArray := do
  let mBs ← encList LockMount.encodeBytes lf.mounts
  let bs := encTagHeader .artifactPin ver ++ IX_LOCKFILE_MAGIC ++ mBs
  return ByteArray.mk bs.toArray

def decodeCanonical (bytes : ByteArray) : Except String IxLockFile := do
  let body ← stripTagHeader .artifactPin bytes
  match stripPrefixBytes IX_LOCKFILE_MAGIC body with
  | some rest =>
    finishDecode "ixLockFile" (do
      let (mounts, r) ← decList LockMount.decodeBytes rest
      return ({ mounts }, r))
  | none => throw "ixLockFile: missing disjoint binary lockfile magic header"

end IxLockFile

/-! ## 3. Immutable `ZoneSnapshot` & Recursive `ResolverContext` -/

/-- One immutable zone snapshot at `epochSeq` with cycle-free root `.` proof address
    and 512-bit `H-CBPT` trie. -/
structure ZoneSnapshot where
  zoneAid       : Address
  epochSeq      : UInt64
  rootProofAddr : Address  -- Cycle-free answer for `NsName.anonymous` (`.`)!
  trie          : NsTrie
  delegations   : List IxNSDelegationClaim := []
  deriving BEq, Repr, Inhabited

namespace ZoneSnapshot

/-- Canonical 512-bit `H-CBPT` state root commitment of this `ZoneSnapshot`. -/
def stateRoot (snap : ZoneSnapshot) : Address := snap.trie.rootAddress

def fromZoneState (st : ZoneState) (rootProofAddr : Address) : ZoneSnapshot :=
  { zoneAid := st.auth.aid
    epochSeq := st.epochSeq
    rootProofAddr
    trie := st.trie
    delegations := st.delegations }

/-- Find the longest-prefix active delegation inside this zone matching `name` at `citedEpoch`. -/
def longestDelegation? (snap : ZoneSnapshot) (name : NsName) (citedEpoch : UInt64) :
    Option (IxNSDelegationClaim × NsName) :=
  let active := snap.delegations.filter fun d =>
    d.prefix_.isPrefixOf name &&
    citedEpoch ≥ d.validFrom &&
    (match d.validUntil with | some vu => citedEpoch ≤ vu | none => true) &&
    (match d.revokedAtEpoch with | some rv => citedEpoch < rv | none => true)
  active.foldl (fun best d =>
    match d.prefix_.stripPrefix? name with
    | none => best
    | some rem =>
      match best with
      | none => some (d, rem)
      | some b => if d.prefix_.length > b.1.prefix_.length then some (d, rem) else best) none

/-- True iff any delegation in `snap` protects `name` under `.governanceClawback` or `.irrevocable`. -/
def isProtected (snap : ZoneSnapshot) (name : NsName) : Bool :=
  snap.delegations.any fun d =>
    d.prefix_.isPrefixOf name &&
    (d.covenant.governanceMode.isProtected || !d.covenant.allowLocalTombstone)

end ZoneSnapshot

/-- Layered resolution context combining `.in.*` local overlay, active/root zones,
    delegated sub-zones, and `ix.lock.ixon` pinned mounts. -/
structure ResolverContext where
  rootZoneAid   : Address
  activeZoneAid : Address
  localOverlay  : LocalOverlay := LocalOverlay.empty
  zones         : List (Address × ZoneSnapshot) := []
  lockFile      : IxLockFile := IxLockFile.empty
  citedEpoch    : UInt64 := 0
  deriving BEq, Repr, Inhabited

namespace ResolverContext

def findZone? (ctx : ResolverContext) (aid : Address) : Option ZoneSnapshot :=
  (ctx.zones.find? (fun p => p.1 == aid)).map Prod.snd

def registerZone (ctx : ResolverContext) (snap : ZoneSnapshot) : ResolverContext :=
  { ctx with zones := (snap.zoneAid, snap) :: ctx.zones.filter (fun p => p.1 != snap.zoneAid) }

/-- **Credible Exit / Alternate-Root Switching:** switches the global `.` root anchor to
    `altRootZoneAid` with ZERO changes to `Ixon` hashes, proofs, or `ix.lock.ixon` pins! -/
def switchRoot (ctx : ResolverContext) (altRootZoneAid : Address) : ResolverContext :=
  { ctx with rootZoneAid := altRootZoneAid }

end ResolverContext

inductive ResolveError where
  | zoneNotFound (zoneAid : Address)
  | nameNotFound (name : NsName)
  | tombstoned (name : NsName)
  | protectedTombstoneBlocked (name : NsName)
  | localOverlayShadowed (name : NsName)
  | lockStateRootMismatch (petname : NsName) (expected actual : Address)
  | maxDelegationHopsExceeded (name : NsName)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Verified resolution output mapping `Lean.Name` → `Address(Ixon.Proof)` with `F8 40` proof. -/
structure ResolvedBinding where
  name               : NsName
  proofAddr          : Address
  sourceZoneAid      : Address
  epochSeq           : UInt64
  inclusionProof?    : Option InclusionProof := none
  viaOverlay         : Bool := false
  viaLockMount       : Bool := false
  delegationHops     : Nat := 0
  deriving BEq, Repr, Inhabited

/-! ## 4. Recursive Longest-Prefix Resolution Engine -/

private def resolveInZoneRec (ctx : ResolverContext) (origName : NsName) :
    Nat → Address → NsName → Nat → Except ResolveError ResolvedBinding
  | 0, _, _, _ => .error (.maxDelegationHopsExceeded origName)
  | fuel + 1, zoneAid, relName, hops => do
    let some snap := ctx.findZone? zoneAid
      | throw (.zoneNotFound zoneAid)
    if relName.isAnonymous then
      return {
        name := origName
        proofAddr := snap.rootProofAddr
        sourceZoneAid := snap.zoneAid
        epochSeq := snap.epochSeq
        inclusionProof? := none
        delegationHops := hops
      }
    -- 1. Check longest-prefix active delegation to a child sub-namespace zone
    match snap.longestDelegation? relName ctx.citedEpoch with
    | some (deleg, rem) =>
      if deleg.delegateAid != zoneAid && (ctx.findZone? deleg.delegateAid).isSome && !rem.isAnonymous then
        resolveInZoneRec ctx origName fuel deleg.delegateAid rem (hops + 1)
      else
        match snap.trie.get relName with
        | some addr =>
          return {
            name := origName
            proofAddr := addr
            sourceZoneAid := snap.zoneAid
            epochSeq := snap.epochSeq
            inclusionProof? := snap.trie.proveInclusion relName
            delegationHops := hops
          }
        | none => throw (.nameNotFound origName)
    | none =>
      match snap.trie.get relName with
      | some addr =>
        return {
          name := origName
          proofAddr := addr
          sourceZoneAid := snap.zoneAid
          epochSeq := snap.epochSeq
          inclusionProof? := snap.trie.proveInclusion relName
          delegationHops := hops
        }
      | none => throw (.nameNotFound origName)

/-- Resolve `name : NsName` across:
    1. Cycle-free global root `.` (`NsName.anonymous`) → `rootSnap.rootProofAddr`
    2. Protocol-reserved `.in.*` → STRICTLY `ctx.localOverlay` (never leaks to remote/global zones!)
    3. Local overlay overrides / tombstones (tombstones blocked on `.governanceClawback` / `.irrevocable`!)
    4. `ix.lock.ixon` pinned mounts + per-mount scoped Nix `follows` overrides (`P1-6`!)
    5. Recursive longest-prefix walk across `activeZoneAid` / `rootZoneAid` and delegated sub-zones
       (ONLY falling back on `.nameNotFound`, propagating `.maxDelegationHopsExceeded`/`.zoneNotFound`!). -/
def resolveName (ctx : ResolverContext) (name : NsName) (maxHops : Nat := 16) :
    Except ResolveError ResolvedBinding := do
  -- Step 0: Cycle-free global root `.`
  if name.isAnonymous then
    let some rootSnap := ctx.findZone? ctx.rootZoneAid
      | throw (.zoneNotFound ctx.rootZoneAid)
    return {
      name := NsName.anonymous
      proofAddr := rootSnap.rootProofAddr
      sourceZoneAid := rootSnap.zoneAid
      epochSeq := rootSnap.epochSeq
      inclusionProof? := none
      viaOverlay := false
      delegationHops := 0
    }

  -- Step 1: Protocol-reserved `.in` / `.in.*` resolves STRICTLY in local overlay (never hits global root!)
  if name.isReservedLocal then
    match ctx.localOverlay.lookup name with
    | some (.bind addr) =>
      return {
        name
        proofAddr := addr
        sourceZoneAid := ctx.activeZoneAid
        epochSeq := 0
        viaOverlay := true
      }
    | some .tombstone => throw (.tombstoned name)
    | none => throw (.nameNotFound name)

  -- Step 2: Check non-`.in.*` local overlay entry (respecting protected-zone tombstone block!)
  let rootProtected : Bool :=
    match ctx.findZone? ctx.rootZoneAid with
    | some rs => rs.isProtected name
    | none => false
  let activeProtected : Bool :=
    match ctx.findZone? ctx.activeZoneAid with
    | some as_ => as_.isProtected name
    | none => false
  match ctx.localOverlay.lookup name with
  | some (.bind addr) =>
    return {
      name
      proofAddr := addr
      sourceZoneAid := ctx.activeZoneAid
      epochSeq := 0
      viaOverlay := true
    }
  | some .tombstone =>
    if rootProtected || activeProtected then
      throw (.protectedTombstoneBlocked name)
    else
      throw (.tombstoned name)
  | none =>
    if ctx.localOverlay.isShadowed name then
      throw (.localOverlayShadowed name)

  -- Step 3: Apply per-mount scoped Nix `follows` overrides & check `ix.lock.ixon` pinned mounts
  let effName := ctx.lockFile.applyFollows name
  match ctx.lockFile.longestMount? effName with
  | some (mount, rem) =>
    let some mSnap := ctx.findZone? mount.zoneAid
      | throw (.zoneNotFound mount.zoneAid)
    if mSnap.trie.rootAddress != mount.stateRoot then
      throw (.lockStateRootMismatch mount.petname mount.stateRoot mSnap.trie.rootAddress)
    let res ← resolveInZoneRec ctx name maxHops mount.zoneAid rem 1
    return { res with viaLockMount := true }
  | none => pure ()

  -- Step 4: Try active zone first; fall back to `rootZoneAid` STRICTLY on `.nameNotFound` (`P1-6`!).
  match resolveInZoneRec ctx name maxHops ctx.activeZoneAid effName 0 with
  | .ok res => return res
  | .error (.nameNotFound _) =>
    if ctx.activeZoneAid == ctx.rootZoneAid then
      throw (.nameNotFound name)
    else
      resolveInZoneRec ctx name maxHops ctx.rootZoneAid effName 0
  | .error e => throw e

/-! ## 5. Hardened Canonical Projections (POSIX `/ixns/...` & Stateless Zero-Trust HTTPS) -/

private def validatePosixSegment (s : String) : Except String Unit := do
  if s.isEmpty || s == "." || s == ".." then
    throw s!"ixns posix projection: forbidden path traversal or empty segment '{s}'"
  let bs := s.toUTF8
  for i in [:bs.size] do
    let b := bs.get! i
    if b < 0x20 || b == 0x7F || b == '/'.toNat.toUInt8 || b == '\\'.toNat.toUInt8 then
      throw s!"ixns posix projection: forbidden control or separator byte in segment '{s}'"
  pure ()

/-- Canonical 1-to-1 POSIX path projection (zero dot-escaping: `.self.alicesmith.docs.«README.md»`
    → `/ixns/self/alicesmith/docs/README.md`). Fails closed on `.`, `..`, `/`, `\`, `\0`, empty,
    or control-char path-traversal segments (`P1-6`)! -/
def projectPosixPath (name : NsName) : Except String String := do
  if name.segs.isEmpty then
    return "/ixns"
  let mut parts : List String := []
  for seg in name.segs do
    let s := seg.toString
    validatePosixSegment s
    parts := parts ++ [s]
  return "/ixns/" ++ "/".intercalate parts

private def isRfc3986HostChar (b : UInt8) : Bool :=
  (b ≥ 'a'.toNat.toUInt8 && b ≤ 'z'.toNat.toUInt8) ||
  (b ≥ 'A'.toNat.toUInt8 && b ≤ 'Z'.toNat.toUInt8) ||
  (b ≥ '0'.toNat.toUInt8 && b ≤ '9'.toNat.toUInt8) ||
  b == '-'.toNat.toUInt8 || b == '.'.toNat.toUInt8

private def parsePortStr (s : String) : Option Nat := Id.run do
  let bs := s.toUTF8
  if bs.isEmpty || bs.size > 5 then return none
  let mut acc : Nat := 0
  for i in [:bs.size] do
    let b := bs.get! i
    if b < '0'.toNat.toUInt8 || b > '9'.toNat.toUInt8 then return none
    acc := acc * 10 + (b.toNat - '0'.toNat)
  if acc == 0 || acc > 65535 then return none
  return some acc

/-- Validate `gatewayHost` against RFC 3986 DNS host (+ optional `:port`) syntax (`P2-5`). -/
def validateGatewayHost (host : String) : Except String Unit := do
  if host.isEmpty || host.toUTF8.size > 255 then
    throw s!"ixns https projection: invalid gatewayHost length '{host}'"
  let (hostPart, portPart?) ← match host.splitOn ":" with
    | [h] => pure (h, none)
    | [h, p] => pure (h, some p)
    | _ => throw s!"ixns https projection: malformed gatewayHost '{host}'"
  if let some p := portPart? then
    if (parsePortStr p).isNone then
      throw s!"ixns https projection: invalid port '{p}' in gatewayHost '{host}'"
  let labels := hostPart.splitOn "."
  if labels.isEmpty then
    throw s!"ixns https projection: empty gatewayHost '{host}'"
  for lbl in labels do
    let bs := lbl.toUTF8
    if bs.isEmpty || bs.size > 63 then
      throw s!"ixns https projection: invalid hostname label '{lbl}' in '{host}'"
    if bs.get! 0 == '-'.toNat.toUInt8 || bs.get! (bs.size - 1) == '-'.toNat.toUInt8 then
      throw s!"ixns https projection: hostname label cannot start/end with '-' in '{host}'"
    for i in [:bs.size] do
      let b := bs.get! i
      if !isRfc3986HostChar b || b == '.'.toNat.toUInt8 then
        throw s!"ixns https projection: invalid host character in '{host}'"
  pure ()

private def isRfc3986Unreserved (b : UInt8) : Bool :=
  (b ≥ 'a'.toNat.toUInt8 && b ≤ 'z'.toNat.toUInt8) ||
  (b ≥ 'A'.toNat.toUInt8 && b ≤ 'Z'.toNat.toUInt8) ||
  (b ≥ '0'.toNat.toUInt8 && b ≤ '9'.toNat.toUInt8) ||
  b == '-'.toNat.toUInt8 || b == '.'.toNat.toUInt8 ||
  b == '_'.toNat.toUInt8 || b == '~'.toNat.toUInt8

private def pctEncodePathSeg (s : String) : String := Id.run do
  let bs := s.toUTF8
  let mut chars : Array Char := Array.emptyWithCapacity bs.size
  for i in [:bs.size] do
    let b := bs.get! i
    if isRfc3986Unreserved b then
      chars := chars.push (Char.ofNat b.toNat)
    else
      chars := chars.push '%'
      chars := chars.push (Ix.Crypto.Blake2b512.Digest64.hexDigit (b >>> 4))
      chars := chars.push (Ix.Crypto.Blake2b512.Digest64.hexDigit (b &&& 0x0F))
  return String.ofList chars.toList

/-- Canonical 1-to-1 stateless zero-trust HTTPS projection (`https://arg.mn/ixns/mathlib/Data/Nat/add_comm`),
    validating `gatewayHost` against RFC 3986 (`P2-5`) and rejecting path traversal (`P1-6`)! -/
def projectHttpsUrl (gatewayHost : String) (name : NsName) : Except String String := do
  validateGatewayHost gatewayHost
  let _ ← projectPosixPath name
  if name.segs.isEmpty then
    return s!"https://{gatewayHost}/ixns"
  let encodedSegs := name.segs.map fun seg => pctEncodePathSeg seg.toString
  return s!"https://{gatewayHost}/ixns/" ++ "/".intercalate encodedSegs

/-! ## 6. Phase-2 Programmable Sub-Namespace Context Derivation & Transition Verification Bridge -/

/-- Compute the strictest covering ancestor `SubtreePredicate` across `delegations` for `target`,
    verifying pairwise monotonicity fail-closed! -/
def strictestCoveringPredicate (delegations : List IxNSDelegationClaim) (target : NsName)
    (basePred : SubtreePredicate := .any) : Except String SubtreePredicate :=
  delegations.foldlM (fun acc d =>
    if d.prefix_.isPrefixOf target then
      if acc.subsumes d.covenant.subtreePredicate then
        .ok d.covenant.subtreePredicate
      else if d.covenant.subtreePredicate.subsumes acc then
        .ok acc
      else
        .error s!"ixns resolve: incompatible ancestor SubtreePredicates covering '{target.toDotString}'"
    else
      .ok acc) basePred

/-- Derive the authoritative `TransitionCtx` for a delegated child zone `deleg` directly from
    its parent `ZoneSnapshot` and verified parent `EA 07` checkpoint (`parentCp`).
    Verifies `deleg ∈ parentSnap.delegations` (`P2-7`) and inherits the strictest covering
    ancestor `SubtreePredicate`! -/
def deriveChildTransitionCtx (parentSnap : ZoneSnapshot) (parentCp : EpochCheckpointV1)
    (deleg : IxNSDelegationClaim) (forcedQueueOverride? : Option Address := none) :
    Except String TransitionCtx := do
  if parentSnap.zoneAid != parentCp.zoneAid then
    throw "deriveChildTransitionCtx: parentSnap.zoneAid mismatches parentCp.zoneAid"
  if parentSnap.zoneAid != deleg.parentAid then
    throw "deriveChildTransitionCtx: deleg.parentAid mismatches parentSnap.zoneAid"
  if parentSnap.epochSeq != parentCp.epochSeq then
    throw "deriveChildTransitionCtx: parentSnap.epochSeq mismatches parentCp.epochSeq"
  if !parentSnap.delegations.contains deleg then
    throw "deriveChildTransitionCtx: deleg is not present in parentSnap.delegations"
  let inheritedPred ← strictestCoveringPredicate parentSnap.delegations deleg.prefix_
    deleg.covenant.subtreePredicate
  TransitionCtx.fromParentCheckpoint parentCp inheritedPred deleg.prefix_ forcedQueueOverride?

/-- Verify a programmable `.custom` child `ZoneSnapshot` advance (`oldChildSnap → newChildSnap`)
    against its parent snapshot, signature-verified authoritative parent `EA 07` checkpoint,
    `ZoneTransitionEvidence`, and `mutations` (`P1-1` & `P2-7`):
    1. Asserts `parentSnap.zoneAid == parentCp.zoneAid`, `parentSnap.epochSeq == parentCp.epochSeq`,
       and `deleg ∈ parentSnap.delegations` (`P2-7`).
    2. Asserts child `zoneAid == deleg.delegateAid`, strict epoch advance `newChildSnap.epochSeq > oldChildSnap.epochSeq`,
       and `oldChildSnap.stateRoot == evidence.oldState`.
    3. Deterministically validates AND applies `mutations` to `(oldChildSnap.trie, oldChildSnap.delegations)`
       via `validateCustomTransition` to compute `expectedNewSnap`.
    4. Asserts `newChildSnap == expectedNewSnap` AND `expectedNewSnap.stateRoot == evidence.newState`
       (so passing `mutations := []` with a tampered `newChildSnap` ALWAYS fails closed, `P1-1`!). -/
def verifyDelegatedZoneTransition
    (parentSnap : ZoneSnapshot)
    (parentCp : EpochCheckpointV1)
    (deleg : IxNSDelegationClaim)
    (oldChildSnap newChildSnap : ZoneSnapshot)
    (evidence : ZoneTransitionEvidence)
    (mutations : List ProposedZoneMutation)
    (isLocalOverlay : Bool)
    (verifier : TransitionProofVerifier)
    (verifyClaimKind : ClaimKindVerifier)
    (forcedQueueOverride? : Option Address := none) :
    Except TransitionError Unit :=
  if parentSnap.zoneAid != parentCp.zoneAid then
    .error (.forgedParentZoneAid parentSnap.zoneAid parentCp.zoneAid)
  else if parentSnap.epochSeq != parentCp.epochSeq then
    .error (.forgedParentEpoch parentCp.epochSeq parentSnap.epochSeq)
  else if !parentSnap.delegations.contains deleg then
    .error (.delegationAuthError (.delegationNotFound deleg.prefix_))
  else if oldChildSnap.zoneAid != deleg.delegateAid then
    .error (.forgedParentZoneAid deleg.delegateAid oldChildSnap.zoneAid)
  else if newChildSnap.zoneAid != deleg.delegateAid then
    .error (.forgedParentZoneAid deleg.delegateAid newChildSnap.zoneAid)
  else if newChildSnap.epochSeq ≤ oldChildSnap.epochSeq then
    .error (.delegationAuthError (.epochSeqMismatch (oldChildSnap.epochSeq + 1) newChildSnap.epochSeq))
  else if newChildSnap.rootProofAddr.hash.size != 64 then
    .error (.malformedAddress "rootProofAddr")
  else if oldChildSnap.stateRoot != evidence.oldState then
    .error (.oldStateMismatch oldChildSnap.stateRoot evidence.oldState)
  else
    match validateCustomTransition parentCp parentSnap.delegations deleg
        oldChildSnap.trie oldChildSnap.delegations evidence mutations
        isLocalOverlay verifier verifyClaimKind forcedQueueOverride? with
    | .error e => .error e
    | .ok (expectedNewTrie, expectedNewSubs) =>
      let expectedNewSnap : ZoneSnapshot := {
        oldChildSnap with
        epochSeq := newChildSnap.epochSeq
        rootProofAddr := newChildSnap.rootProofAddr
        trie := expectedNewTrie
        delegations := expectedNewSubs
      }
      if newChildSnap != expectedNewSnap then
        .error (.newStateMismatch expectedNewSnap.stateRoot newChildSnap.stateRoot)
      else if expectedNewSnap.stateRoot != evidence.newState then
        .error (.newStateMismatch expectedNewSnap.stateRoot evidence.newState)
      else if newChildSnap.stateRoot != evidence.newState then
        .error (.newStateMismatch expectedNewSnap.stateRoot newChildSnap.stateRoot)
      else
        .ok ()

end IxDE.IxNS
