import Ix.Address
import Ix.TagRegistry
import Ix.Version
import IxDE.IxNS.Hcbpt
import IxDE.IxNS.Types
import IxDE.IxNS.Auth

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
4. **Zero-JSON `ix.lock.ixon` (`E9 12` `artifactPin`) + Nix `follows` Overrides:**
   - Pins petnames (`` `Init ``, `` `Mathlib ``, `` `LibA ``, `` `LibB ``) to explicit
     `(zoneAid, epochSeq, stateRoot)` mounts + untrusted fetch locators + `follows` overrides
     for clean diamond unification.
5. **Credible Exit / Alternate-Root Switching (`switchRoot`):**
   - Switching `.` to any alternate root (including `.irrevocable` roots) requires **zero**
     hash or proof rewrites.
6. **Canonical 1-to-1 Projections:**
   - POSIX path projection (`/ixns/self/alicesmith/docs/README.md`, zero dot-escaping)
   - Stateless zero-trust HTTPS projection (`https://arg.mn/ixns/mathlib/Data/Nat/add_comm`)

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

/-! ## 2. Zero-JSON `ix.lock.ixon` (`E9 12` `artifactPin`) + Nix-Style `follows` Overrides -/

/-- One pinned external namespace mount inside `ix.lock.ixon` (ZERO JSON). -/
structure LockMount where
  petname       : NsName
  zoneAid       : Address
  epochSeq      : UInt64
  stateRoot     : Address
  fetchLocators : List String := []
  follows       : List (NsName × NsName) := []
  deriving BEq, DecidableEq, Repr, Inhabited

namespace LockMount

def encodeBytes (m : LockMount) : List UInt8 :=
  m.petname.encodeBytes ++
    encAddr64 m.zoneAid ++
    encU64LE m.epochSeq ++
    encAddr64 m.stateRoot ++
    encList encStr m.fetchLocators ++
    encList (fun (a, b) => a.encodeBytes ++ b.encodeBytes) m.follows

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
  return ({ petname, zoneAid, epochSeq, stateRoot, fetchLocators, follows }, r6)

end LockMount

/-- Canonical binary `ix.lock.ixon` lockfile (`E9 12` `artifactPin`, ZERO JSON). -/
structure IxLockFile where
  mounts : List LockMount := []
  deriving BEq, DecidableEq, Repr, Inhabited

namespace IxLockFile

def empty : IxLockFile := { mounts := [] }

def findMount? (lf : IxLockFile) (petname : NsName) : Option LockMount :=
  lf.mounts.find? (fun m => m.petname == petname)

/-- Rewrite `name` if any mount specifies a Nix-style `follows` override `(fromPrefix ↦ toPrefix)`. -/
def applyFollows (lf : IxLockFile) (name : NsName) : NsName :=
  let allFollows := lf.mounts.flatMap (·.follows)
  let rec go : List (NsName × NsName) → NsName
    | [] => name
    | (fromP, toP) :: rest =>
      match fromP.stripPrefix? name with
      | some rem => toP.append rem
      | none => go rest
  go allFollows

/-- Longest-prefix matching pinned mount in `lf` for `name`. -/
def longestMount? (lf : IxLockFile) (name : NsName) : Option (LockMount × NsName) :=
  let cands := lf.mounts.filterMap fun m =>
    (m.petname.stripPrefix? name).map fun rem => (m, rem)
  cands.foldl (fun best cur =>
    match best with
    | none => some cur
    | some b => if cur.1.petname.length > b.1.petname.length then some cur else best) none

def encodeCanonical (lf : IxLockFile) (ver : IxVersion := IxVersion.current) : ByteArray :=
  let bs := encTagHeader .artifactPin ver ++ [0x4C] ++ encList LockMount.encodeBytes lf.mounts
  ByteArray.mk bs.toArray

def decodeCanonical (bytes : ByteArray) : Except String IxLockFile := do
  let body ← stripTagHeader .artifactPin bytes
  match body with
  | 0x4C :: rest =>
    finishDecode "ixLockFile" (do
      let (mounts, r) ← decList LockMount.decodeBytes rest
      return ({ mounts }, r))
  | _ => throw "ixLockFile: missing lockfile subkind 0x4C"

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
        -- Either exact delegation entry lookup or leaf stored directly inside this zone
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
    4. `ix.lock.ixon` pinned mounts + Nix `follows` overrides (verifying pinned `stateRoot`!)
    5. Recursive longest-prefix walk across `activeZoneAid` / `rootZoneAid` and delegated sub-zones! -/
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

  -- Step 1: Protocol-reserved `.in.*` resolves STRICTLY in local overlay (never hits global root!)
  if name.isLocalIn then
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

  -- Step 3: Apply Nix-style `follows` overrides & check `ix.lock.ixon` pinned mounts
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

  -- Step 4: Try active zone first, then fall back to global `rootZoneAid`
  match resolveInZoneRec ctx name maxHops ctx.activeZoneAid effName 0 with
  | .ok res => return res
  | .error _ =>
    if ctx.activeZoneAid == ctx.rootZoneAid then
      throw (.nameNotFound name)
    else
      resolveInZoneRec ctx name maxHops ctx.rootZoneAid effName 0

/-! ## 5. Canonical 1-to-1 Projections (POSIX `/ixns/...` & Stateless Zero-Trust HTTPS) -/

/-- Canonical 1-to-1 POSIX path projection (zero dot-escaping: `.self.alicesmith.docs.«README.md»`
    → `/ixns/self/alicesmith/docs/README.md`). -/
def projectPosixPath (name : NsName) : String :=
  if name.segs.isEmpty then "/ixns"
  else "/ixns/" ++ "/".intercalate (name.segs.map NameSegment.toString)

/-- Canonical 1-to-1 stateless zero-trust HTTPS projection (`https://arg.mn/ixns/mathlib/Data/Nat/add_comm`). -/
def projectHttpsUrl (gatewayHost : String) (name : NsName) : String :=
  s!"https://{gatewayHost}{projectPosixPath name}"

end IxDE.IxNS
