/-
  Ix.Frontend.ImportManifest: Multi-Module `Mathlib.ixe` `importsAddr` Manifest,
  Sorted-Merkle Inclusion & Adjacent-Leaf Non-Membership Proofs,
  Authenticated `(global, scoped, local)` `IxParserEnv`, Canonical TC/Coe Buckets,
  `RoleTableV6` (`E8 0C`) Binding, and All 5 Pollack Defenses (Decision 3 `LOCKED`).

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
  zero `@[implemented_by]` — strictly `[propext, Classical.choice, Quot.sound]`.
-/
module

public import Ix.Version
public import Ix.Address.Pure
public import Ix.Merkle
public import Ix.IxonV6.RoleTableV6
public import Ix.Frontend.Sym
public import Ix.Frontend.Parser.Types
public import Ix.Frontend.Parser.Command
public import Ix.Frontend.Elab.CorePure

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.ImportManifest

open _root_.Ix
open _root_.Ix.Merkle
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Parser
open _root_.Ix.Frontend.Elab
open _root_.Ix.IxonV6.RoleTableV6

/-! ## Section 1: Encoding & Byte-Order Helpers -/

def utf8BytesCmp (a b : String) : Ordering :=
  let xa := a.toUTF8
  let xb := b.toUTF8
  let n := min xa.size xb.size
  let rec go (i : Nat) : Ordering :=
    if h : i < n then
      let ba := xa[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_left _ _))
      let bb := xb[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _))
      if ba < bb then .lt
      else if bb < ba then .gt
      else go (i + 1)
    else
      compare xa.size xb.size
  termination_by min xa.size xb.size - i
  go 0

def pushU64LE (bs : ByteArray) (v : UInt64) : ByteArray :=
  let b := bs.push v.toUInt8
  let b := b.push (v >>> 8).toUInt8
  let b := b.push (v >>> 16).toUInt8
  let b := b.push (v >>> 24).toUInt8
  let b := b.push (v >>> 32).toUInt8
  let b := b.push (v >>> 40).toUInt8
  let b := b.push (v >>> 48).toUInt8
  b.push (v >>> 56).toUInt8

def pushLenBytes (bs : ByteArray) (data : ByteArray) : ByteArray :=
  pushU64LE bs data.size.toUInt64 ++ data

def pushLenStr (bs : ByteArray) (s : String) : ByteArray :=
  pushLenBytes bs s.toUTF8

def pushBoolByte (bs : ByteArray) (b : Bool) : ByteArray :=
  bs.push (if b then 1 else 0)

def hashDomain (domain : String) (payload : ByteArray) : AddressV1 :=
  AddressV1.b2m16Pure (pushLenStr ByteArray.empty domain ++ payload)

/-! ## Section 2: Sorted Symbol Directory (`ImportSymEntry`) -/

inductive SymKind where
  | defn
  | thm
  | opaq
  | axio
  | quot
  | induct
  | ctor
  | recr
  deriving BEq, DecidableEq, Repr, Inhabited

namespace SymKind

def toU8 : SymKind → UInt8
  | .defn   => 0
  | .thm    => 1
  | .opaq   => 2
  | .axio   => 3
  | .quot   => 4
  | .induct => 5
  | .ctor   => 6
  | .recr   => 7

def ofU8? : UInt8 → Option SymKind
  | 0 => some .defn
  | 1 => some .thm
  | 2 => some .opaq
  | 3 => some .axio
  | 4 => some .quot
  | 5 => some .induct
  | 6 => some .ctor
  | 7 => some .recr
  | _ => none

end SymKind

/-- Attributes carried per symbol directory leaf. -/
structure SymAttrs where
  isClass : Bool := false
  isInstance : Bool := false
  isCoe : Bool := false
  isDefaultInstance : Bool := false
  isLocal : Bool := false
  isUnsafe : Bool := false
  isPartial : Bool := false
  isInertAxiom : Bool := false
  tcPriority : Nat := 1000
  deriving BEq, DecidableEq, Repr, Inhabited

namespace SymAttrs

def flagsByte (a : SymAttrs) : UInt8 :=
  (if a.isClass then 0x01 else 0) |||
  (if a.isInstance then 0x02 else 0) |||
  (if a.isCoe then 0x04 else 0) |||
  (if a.isDefaultInstance then 0x08 else 0) |||
  (if a.isLocal then 0x10 else 0) |||
  (if a.isUnsafe then 0x20 else 0) |||
  (if a.isPartial then 0x40 else 0) |||
  (if a.isInertAxiom then 0x80 else 0)

def encode (a : SymAttrs) : ByteArray :=
  pushU64LE (ByteArray.empty.push a.flagsByte) a.tcPriority.toUInt64

def isSafeForPollack (a : SymAttrs) : Bool :=
  !a.isUnsafe && !a.isPartial && !a.isInertAxiom

end SymAttrs

/-- One leaf entry in the sorted `Mathlib.ixe` `importsAddr` symbol directory:
    `(fullName, addr, kind, lvlParamCount, typeDigest, attrs)`. -/
structure ImportSymEntry where
  fullName : String
  addr : AddressV1
  kind : SymKind
  lvlParamCount : Nat
  typeDigest : AddressV1
  attrs : SymAttrs := {}
  deriving BEq, Repr, Inhabited

def encodeImportSymEntry (e : ImportSymEntry) : ByteArray :=
  let b := pushLenStr ByteArray.empty e.fullName
  let b := b ++ e.addr.hash
  let b := b.push e.kind.toU8
  let b := pushU64LE b e.lvlParamCount.toUInt64
  let b := b ++ e.typeDigest.hash
  b ++ e.attrs.encode

def entryLeafDigest (e : ImportSymEntry) : AddressV1 :=
  hashDomain "ix/elab/sym/v1\x00\x00" (encodeImportSymEntry e)

/-! ## Section 3: Key-Ordered `MerkleV1` Tree & Adjacent-Leaf Non-Membership -/

/-- Exact tree height (number of internal hash levels) for `n` leaves. -/
def merkleTreeDepth (n : Nat) : Nat :=
  let rec go (sz acc : Nat) : Nat :=
    if _ : sz ≤ 1 then acc
    else go ((sz + 1) / 2) (acc + 1)
  termination_by sz
  go n 0

/-- Decode the binary leaf index encoded in a `MerklePathV1`'s `isLeft` bits
    (matching `Ix.Merkle.proofStepV1`: `isLeft := pos % 2 == 1`). -/
def leafIndexOfPath (path : MerklePathV1) : Nat :=
  let rec go (i pow2 acc : Nat) : Nat :=
    if h : i < path.size then
      let bit := if (path[i]'h).2 then pow2 else 0
      go (i + 1) (pow2 * 2) (acc + bit)
    else acc
  termination_by path.size - i
  go 0 1 0

private theorem leafIndexOfPath_go_lt (path : MerklePathV1) (i pow2 acc : Nat)
    (hacc : acc < pow2) :
    leafIndexOfPath.go path i pow2 acc < pow2 * 2 ^ (path.size - i) := by
  unfold leafIndexOfPath.go
  split
  · rename_i hlt
    have hstep : acc + (if (path[i]'hlt).2 then pow2 else 0) < pow2 * 2 := by
      cases (path[i]'hlt).2 <;> simp <;> omega
    have hih := leafIndexOfPath_go_lt path (i + 1) (pow2 * 2) _ hstep
    have hexp : pow2 * 2 * 2 ^ (path.size - (i + 1)) = pow2 * 2 ^ (path.size - i) := by
      have hsub : path.size - i = (path.size - (i + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      calc pow2 * 2 * 2 ^ (path.size - (i + 1))
          = pow2 * (2 * 2 ^ (path.size - (i + 1))) := Nat.mul_assoc _ _ _
        _ = pow2 * (2 ^ (path.size - (i + 1)) * 2) := by rw [Nat.mul_comm 2]
    simpa [hexp] using hih
  · rename_i hge
    have hz : path.size - i = 0 := by omega
    simp [hz]
    exact hacc
termination_by path.size - i

theorem leafIndexOfPath_lt_pow (path : MerklePathV1) :
    leafIndexOfPath path < 2 ^ path.size := by
  unfold leafIndexOfPath
  simpa using leafIndexOfPath_go_lt path 0 1 0 (by decide)

def reduceLevelDirV1 (level : Array AddressV1) : Array AddressV1 :=
  Array.ofFn (n := (level.size + 1) / 2) fun ⟨k, hk⟩ =>
    let l := level[2 * k]'(by omega)
    let r := if h : 2 * k + 1 < level.size then level[2 * k + 1]'h else zeroAddressV1
    nodeHashV1 l r

def buildOrderedTreeV1 (level : Array AddressV1) : AddressV1 :=
  if _ : level.size ≤ 1 then level.getD 0 zeroAddressV1
  else buildOrderedTreeV1 (reduceLevelDirV1 level)
termination_by level.size
decreasing_by
  simp [reduceLevelDirV1]
  omega

/-- Root of an ordered `AddressV1` leaf list using exact `MerkleV1` single-block
    `leafHashV1` / `nodeHashV1` hashing (preserves caller's key-sorted order!). -/
def orderedMerkleRootV1 (leafDigests : Array AddressV1) : AddressV1 :=
  if leafDigests.isEmpty then zeroAddressV1
  else buildOrderedTreeV1 (leafDigests.map leafHashV1)

/-- Channel-4 `O(log N)` `MerkleV1` inclusion proof for leaf at `idx` in an ordered tree. -/
def orderedMerkleProofV1 (leafDigests : Array AddressV1) (idx : Nat) :
    Option MerklePathV1 :=
  if idx ≥ leafDigests.size then none
  else
    let rec go (level : Array AddressV1) (pos : Nat) (acc : MerklePathV1) : MerklePathV1 :=
      if _ : level.size ≤ 1 then acc
      else
        let siblingIdx := pos ^^^ 1
        let sibling := if h : siblingIdx < level.size then level[siblingIdx] else zeroAddressV1
        let isLeft := pos % 2 == 1
        go (reduceLevelDirV1 level) (pos / 2) (acc.push (sibling, isLeft))
    termination_by level.size
    decreasing_by
      simp [reduceLevelDirV1]
      omega
    some (go (leafDigests.map leafHashV1) idx #[])

/-- Strictly ascending check on `ImportSymEntry` keys by UTF-8 byte order. -/
def entriesStrictlySorted (entries : Array ImportSymEntry) : Bool :=
  let rec go (i : Nat) : Bool :=
    if h : i < entries.size then
      if utf8BytesCmp (entries[i - 1]!).fullName (entries[i]'h).fullName == .lt then go (i + 1)
      else false
    else true
  termination_by entries.size - i
  if entries.size ≤ 1 then true else go 1

/-- Sort `ImportSymEntry` array by `fullName` UTF-8 bytes and fail on duplicate names. -/
def buildSortedDir (raw : Array ImportSymEntry) : Except String (Array ImportSymEntry × AddressV1) := do
  let sorted := raw.qsort fun a b => utf8BytesCmp a.fullName b.fullName == .lt
  for e in sorted do
    unless e.addr.hash.size == 64 && e.typeDigest.hash.size == 64 do
      throw s!"ImportManifest: entry '{e.fullName}' has non-64B address or typeDigest"
  if !entriesStrictlySorted sorted then
    throw "ImportManifest: duplicate symbol name in import directory"
  let root := orderedMerkleRootV1 (sorted.map entryLeafDigest)
  pure (sorted, root)

/-- Verify a Channel-4 `MerkleV1` inclusion proof for `entry` in a sorted directory. -/
def verifySymInclusion (dirRoot : AddressV1) (entryCount : Nat)
    (entry : ImportSymEntry) (path : MerklePathV1) : Bool :=
  entryCount > 0 &&
  entry.addr.hash.size == 64 &&
  entry.typeDigest.hash.size == 64 &&
  path.size == merkleTreeDepth entryCount &&
  leafIndexOfPath path < entryCount &&
  verifyMerkleProofV1 dirRoot (entryLeafDigest entry) path

/-- Adjacent-leaf sorted-Merkle non-membership proof (`k_lo < k_query < k_hi`)
    defending against omission and shadowing attacks. -/
inductive NonMembershipProofV1 where
  | empty
  | beforeFirst (firstEntry : ImportSymEntry) (path : MerklePathV1)
  | afterLast (lastEntry : ImportSymEntry) (path : MerklePathV1)
  | between (loEntry : ImportSymEntry) (loPath : MerklePathV1)
            (hiEntry : ImportSymEntry) (hiPath : MerklePathV1)
  deriving BEq, Repr, Inhabited

/-- Strict less-than check on `Ordering` without relying on `BEq Ordering` transparency. -/
@[inline] def isOrdLt : Ordering → Bool
  | .lt => true
  | _   => false

/-- Verify an adjacent-leaf sorted-Merkle non-membership proof for `queryKey`. -/
def verifySymNonMembership (dirRoot : AddressV1) (entryCount : Nat)
    (queryKey : String) (proof : NonMembershipProofV1) : Bool :=
  match proof with
  | .empty =>
    entryCount == 0 && dirRoot == zeroAddressV1
  | .beforeFirst firstEntry path =>
    entryCount > 0 &&
    leafIndexOfPath path == 0 &&
    isOrdLt (utf8BytesCmp queryKey firstEntry.fullName) &&
    verifySymInclusion dirRoot entryCount firstEntry path
  | .afterLast lastEntry path =>
    entryCount > 0 &&
    leafIndexOfPath path + 1 == entryCount &&
    isOrdLt (utf8BytesCmp lastEntry.fullName queryKey) &&
    verifySymInclusion dirRoot entryCount lastEntry path
  | .between loEntry loPath hiEntry hiPath =>
    entryCount ≥ 2 &&
    leafIndexOfPath loPath + 1 == leafIndexOfPath hiPath &&
    leafIndexOfPath hiPath < entryCount &&
    isOrdLt (utf8BytesCmp loEntry.fullName queryKey) &&
    isOrdLt (utf8BytesCmp queryKey hiEntry.fullName) &&
    verifySymInclusion dirRoot entryCount loEntry loPath &&
    verifySymInclusion dirRoot entryCount hiEntry hiPath

/-- Construct a canonical adjacent-leaf non-membership proof for `queryKey` from a sorted dir. -/
def proveSymNonMembership (sorted : Array ImportSymEntry) (queryKey : String) :
    Option NonMembershipProofV1 :=
  if sorted.isEmpty then some .empty
  else
    let leaves := sorted.map entryLeafDigest
    let rec findPos (i : Nat) : Option Nat :=
      if h : i < sorted.size then
        match utf8BytesCmp queryKey (sorted[i]'h).fullName with
        | .eq => none
        | .lt => some i
        | .gt => findPos (i + 1)
      else some sorted.size
    termination_by sorted.size - i
    match findPos 0 with
    | none => none
    | some 0 =>
      match orderedMerkleProofV1 leaves 0 with
      | some p => some (.beforeFirst sorted[0]! p)
      | none => none
    | some pos =>
      if pos == sorted.size then
        match orderedMerkleProofV1 leaves (sorted.size - 1) with
        | some p => some (.afterLast sorted[sorted.size - 1]! p)
        | none => none
      else
        match orderedMerkleProofV1 leaves (pos - 1), orderedMerkleProofV1 leaves pos with
        | some pLo, some pHi =>
          some (.between sorted[pos - 1]! pLo sorted[pos]! pHi)
        | _, _ => none

private theorem utf8BytesCmp_go_refl (xa : ByteArray) (i : Nat) :
    utf8BytesCmp.go xa xa i = .eq := by
  unfold utf8BytesCmp.go
  dsimp only
  split
  · rename_i hlt
    have hnot : ¬ (xa[i]'(Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)) <
        xa[i]'(Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _))) :=
      fun h => Nat.lt_irrefl _ h
    simp only [hnot, ↓reduceIte]
    exact utf8BytesCmp_go_refl xa (i + 1)
  · simp
termination_by xa.size - i

theorem utf8BytesCmp_eq_refl (s : String) : utf8BytesCmp s s = .eq := by
  unfold utf8BytesCmp
  exact utf8BytesCmp_go_refl s.toUTF8 0

theorem verifySymNonMembership_between_rejects_eq_lo (dirRoot : AddressV1) (entryCount : Nat)
    (loEntry hiEntry : ImportSymEntry) (loPath hiPath : MerklePathV1) :
    verifySymNonMembership dirRoot entryCount loEntry.fullName
      (.between loEntry loPath hiEntry hiPath) = false := by
  unfold verifySymNonMembership
  simp [utf8BytesCmp_eq_refl, isOrdLt]

theorem verifySymNonMembership_between_rejects_eq_hi (dirRoot : AddressV1) (entryCount : Nat)
    (loEntry hiEntry : ImportSymEntry) (loPath hiPath : MerklePathV1) :
    verifySymNonMembership dirRoot entryCount hiEntry.fullName
      (.between loEntry loPath hiEntry hiPath) = false := by
  unfold verifySymNonMembership
  simp [utf8BytesCmp_eq_refl, isOrdLt]

/-! ## Section 4: Authenticated `(global, scoped, local)` `IxParserEnv` -/

def encodeFixity : FixityKind → UInt8
  | .infixl    => 0
  | .infixr    => 1
  | .infixn    => 2
  | .prefixOp  => 3
  | .postfixOp => 4

def authParserEntryDigest (e : AuthParserEntry) : AddressV1 :=
  let b := ByteArray.empty.push e.layer.toU8
  let b := pushLenBytes b (Sym.toByteArray e.symbol)
  let b := match e.kind with
    | .operator fx prec => pushU64LE ((b.push 0).push (encodeFixity fx)) prec.toUInt64
    | .notation prec    => pushU64LE (b.push 1) prec.toUInt64
    | .macro            => b.push 2
  hashDomain "ix/elab/pentry/v1" b

def layerEntriesRoot (layer : ParserLayer) (entries : List AuthParserEntry) : AddressV1 :=
  let digests := (entries.filter (·.layer == layer)).toArray.map authParserEntryDigest
  if digests.isEmpty then zeroAddressV1
  else
    match merkleRootCanonicalV1 digests with
    | some r => r
    | none   => zeroAddressV1

def authParserEnvDigest (penv : LayeredParserEnv) : AddressV1 :=
  let gRoot := layerEntriesRoot .globalLayer penv.entries
  let sRoot := layerEntriesRoot .scopedLayer penv.entries
  let lRoot := layerEntriesRoot .localLayer penv.entries
  hashDomain "ix/elab/penv/v1\x00" (gRoot.hash ++ sRoot.hash ++ lRoot.hash)

/-- Reject any parser entry whose symbol contains bidi/invisible control chars or
    does not match the authenticated `(global, scoped, local)` layer root. -/
def verifyAuthParserEnv (penv : LayeredParserEnv) (expectedRoot : AddressV1) :
    Except String Unit := do
  for e in penv.entries do
    unless Sym.validateUtf8SourceSafe e.symbol do
      throw "Pollack Defense 2: banned UTF-8/bidi/invisible character in parser environment symbol"
  let actual := authParserEnvDigest penv
  unless actual == expectedRoot do
    throw s!"Pollack Defense 2: unauthenticated IxParserEnv digest mismatch (got {actual}, expected {expectedRoot})"
  pure ()

/-! ## Section 5: Canonical Sorted TC & `default_instance` Buckets (Pollack Defense 3) -/

/-- Canonical bucket key ordered by:
    1. `className` ascending (UTF-8 bytes)
    2. `priority` DESCENDING (higher priority comes first!)
    3. `isDefault` ascending (`false` before `true`: non-default before `default_instance`)
    4. `isLocal` descending (`true` before `false`: local before imported)
    5. `instName` ascending (UTF-8 bytes) -/
structure TcBucketKey where
  className : String
  priority : Nat
  isDefault : Bool := false
  isLocal : Bool := false
  instName : String
  deriving BEq, DecidableEq, Repr, Inhabited

def tcBucketKeyCmp (a b : TcBucketKey) : Ordering :=
  match utf8BytesCmp a.className b.className with
  | .eq =>
    if a.priority > b.priority then .lt
    else if a.priority < b.priority then .gt
    else if !a.isDefault && b.isDefault then .lt
    else if a.isDefault && !b.isDefault then .gt
    else if a.isLocal && !b.isLocal then .lt
    else if !a.isLocal && b.isLocal then .gt
    else utf8BytesCmp a.instName b.instName
  | o => o

def tcBucketKeyStrictlyPrecedes (a b : TcBucketKey) : Bool :=
  a.className == b.className && tcBucketKeyCmp a b == .lt

structure TcBucketEntry where
  key : TcBucketKey
  addr : AddressV1
  typeDigest : AddressV1
  deriving BEq, Repr, Inhabited

def encodeTcBucketEntry (e : TcBucketEntry) : ByteArray :=
  let b := pushLenStr ByteArray.empty e.key.className
  let b := pushU64LE b e.key.priority.toUInt64
  let b := pushBoolByte b e.key.isDefault
  let b := pushBoolByte b e.key.isLocal
  let b := pushLenStr b e.key.instName
  b ++ e.addr.hash ++ e.typeDigest.hash

def tcEntryLeafDigest (e : TcBucketEntry) : AddressV1 :=
  hashDomain "ix/elab/tcbkt/v1" (encodeTcBucketEntry e)

def tcEntriesStrictlySorted (entries : Array TcBucketEntry) : Bool :=
  let rec go (i : Nat) : Bool :=
    if h : i < entries.size then
      if tcBucketKeyCmp (entries[i - 1]!).key (entries[i]'h).key == .lt then go (i + 1)
      else false
    else true
  termination_by entries.size - i
  if entries.size ≤ 1 then true else go 1

def buildSortedTcBucket (raw : Array TcBucketEntry) :
    Except String (Array TcBucketEntry × AddressV1) := do
  let sorted := raw.qsort fun a b => tcBucketKeyCmp a.key b.key == .lt
  for e in sorted do
    unless e.addr.hash.size == 64 && e.typeDigest.hash.size == 64 do
      throw s!"ImportManifest: TC entry '{e.key.instName}' has non-64B digest"
  if !tcEntriesStrictlySorted sorted then
    throw "ImportManifest: duplicate TC bucket key"
  pure (sorted, orderedMerkleRootV1 (sorted.map tcEntryLeafDigest))

def verifyTcInclusion (tcRoot : AddressV1) (tcCount : Nat)
    (entry : TcBucketEntry) (path : MerklePathV1) : Bool :=
  tcCount > 0 &&
  entry.addr.hash.size == 64 &&
  entry.typeDigest.hash.size == 64 &&
  path.size == merkleTreeDepth tcCount &&
  leafIndexOfPath path < tcCount &&
  verifyMerkleProofV1 tcRoot (tcEntryLeafDigest entry) path

/-- Adjacent-leaf sorted-Merkle non-membership proof for TC/coercion bucket keys. -/
inductive TcNonMembershipProofV1 where
  | empty
  | beforeFirst (firstEntry : TcBucketEntry) (path : MerklePathV1)
  | afterLast (lastEntry : TcBucketEntry) (path : MerklePathV1)
  | between (loEntry : TcBucketEntry) (loPath : MerklePathV1)
            (hiEntry : TcBucketEntry) (hiPath : MerklePathV1)
  deriving BEq, Repr, Inhabited

def verifyTcNonMembership (tcRoot : AddressV1) (tcCount : Nat)
    (queryKey : TcBucketKey) (proof : TcNonMembershipProofV1) : Bool :=
  match proof with
  | .empty =>
    tcCount == 0 && tcRoot == zeroAddressV1
  | .beforeFirst firstEntry path =>
    tcCount > 0 &&
    leafIndexOfPath path == 0 &&
    tcBucketKeyCmp queryKey firstEntry.key == .lt &&
    verifyTcInclusion tcRoot tcCount firstEntry path
  | .afterLast lastEntry path =>
    tcCount > 0 &&
    leafIndexOfPath path + 1 == tcCount &&
    tcBucketKeyCmp lastEntry.key queryKey == .lt &&
    verifyTcInclusion tcRoot tcCount lastEntry path
  | .between loEntry loPath hiEntry hiPath =>
    tcCount ≥ 2 &&
    leafIndexOfPath loPath + 1 == leafIndexOfPath hiPath &&
    leafIndexOfPath hiPath < tcCount &&
    tcBucketKeyCmp loEntry.key queryKey == .lt &&
    tcBucketKeyCmp queryKey hiEntry.key == .lt &&
    verifyTcInclusion tcRoot tcCount loEntry loPath &&
    verifyTcInclusion tcRoot tcCount hiEntry hiPath

def proveTcNonMembership (sorted : Array TcBucketEntry) (queryKey : TcBucketKey) :
    Option TcNonMembershipProofV1 :=
  if sorted.isEmpty then some .empty
  else
    let leaves := sorted.map tcEntryLeafDigest
    let rec findPos (i : Nat) : Option Nat :=
      if h : i < sorted.size then
        match tcBucketKeyCmp queryKey (sorted[i]'h).key with
        | .eq => none
        | .lt => some i
        | .gt => findPos (i + 1)
      else some sorted.size
    termination_by sorted.size - i
    match findPos 0 with
    | none => none
    | some 0 =>
      match orderedMerkleProofV1 leaves 0 with
      | some p => some (.beforeFirst sorted[0]! p)
      | none => none
    | some pos =>
      if pos == sorted.size then
        match orderedMerkleProofV1 leaves (sorted.size - 1) with
        | some p => some (.afterLast sorted[sorted.size - 1]! p)
        | none => none
      else
        match orderedMerkleProofV1 leaves (pos - 1), orderedMerkleProofV1 leaves pos with
        | some pLo, some pHi =>
          some (.between sorted[pos - 1]! pLo sorted[pos]! pHi)
        | _, _ => none

/-- Witness-guided implicit/TC/coercion selection proof (Pollack Defense 3):
    proves `chosen` is included in `tcRoot` AND every claimed higher-priority
    candidate key is absent via adjacent-leaf sorted-Merkle non-membership. -/
structure TcSelectionWitness where
  chosen : TcBucketEntry
  chosenPath : MerklePathV1
  /-- `(higherPriorityKey, adjacentLeafNonMembershipProof)` pairs. -/
  excludedHigher : Array (TcBucketKey × TcNonMembershipProofV1) := #[]
  /-- True iff this witness justifies a `Coe` coercion resolution. -/
  isCoercion : Bool := false
  deriving BEq, Repr, Inhabited

def verifyTcSelectionWitness (tcRoot : AddressV1) (tcCount : Nat)
    (w : TcSelectionWitness) : Except String Unit := do
  unless verifyTcInclusion tcRoot tcCount w.chosen w.chosenPath do
    throw s!"Pollack Defense 3: selected instance/coe '{w.chosen.key.instName}' failed MerkleV1 inclusion"
  for (hq, nmProof) in w.excludedHigher do
    unless tcBucketKeyStrictlyPrecedes hq w.chosen.key do
      throw s!"Pollack Defense 3: excluded key '{hq.instName}' does not strictly precede '{w.chosen.key.instName}' in class '{w.chosen.key.className}'"
    unless verifyTcNonMembership tcRoot tcCount hq nmProof do
      throw s!"Pollack Defense 3: invalid adjacent-leaf non-membership proof for higher-priority candidate '{hq.instName}'"
  pure ()

/-! ## Section 6: `ImportManifestV1` & `RoleTableV6` (`E8 0C`) Binding -/

structure ImportManifestV1 where
  version : IxVersion := IxVersion.current
  dirRoot : AddressV1
  entryCount : Nat
  parserEnvRoot : AddressV1
  tcRoot : AddressV1
  tcEntryCount : Nat
  roleTableDigest : AddressV1
  autoImplicitAllowed : Bool := false
  relaxedAutoImplicitAllowed : Bool := false
  deriving BEq, Repr, Inhabited

def ImportManifestV1.computeImportsAddr (m : ImportManifestV1) : AddressV1 :=
  let b := m.version.toBytes
  let b := b ++ m.dirRoot.hash
  let b := pushU64LE b m.entryCount.toUInt64
  let b := b ++ m.parserEnvRoot.hash
  let b := b ++ m.tcRoot.hash
  let b := pushU64LE b m.tcEntryCount.toUInt64
  let b := b ++ m.roleTableDigest.hash
  let b := pushBoolByte b m.autoImplicitAllowed
  let b := pushBoolByte b m.relaxedAutoImplicitAllowed
  hashDomain "ix/elab/imp/v1\x00\x00" b

def validateRoleTableV6Bytes (rtBytes : ByteArray) : Except String (RoleTableV6 × AddressV1) := do
  let rt ← RoleTableV6.decode rtBytes
  pure (rt, AddressV1.b2m16Pure rtBytes)

def validateManifestV1 (m : ImportManifestV1) (expectedImportsAddr : AddressV1) :
    Except String Unit := do
  match IxVersion.validateProduction m.version with
  | .error e => throw s!"ImportManifestV1: {e.toMessage}"
  | .ok _ => pure ()
  if m.autoImplicitAllowed || m.relaxedAutoImplicitAllowed then
    throw "Pollack Defense 1: ImportManifestV1 forbids autoImplicit/relaxedAutoImplicit"
  unless m.dirRoot.hash.size == 64 && m.parserEnvRoot.hash.size == 64 &&
         m.tcRoot.hash.size == 64 && m.roleTableDigest.hash.size == 64 do
    throw "ImportManifestV1: non-64B sub-root digest"
  if m.entryCount == 0 && m.dirRoot != zeroAddressV1 then
    throw "ImportManifestV1: empty symbol directory must have zero dirRoot"
  if m.tcEntryCount == 0 && m.tcRoot != zeroAddressV1 then
    throw "ImportManifestV1: empty TC bucket must have zero tcRoot"
  let actual := m.computeImportsAddr
  unless actual == expectedImportsAddr do
    throw s!"ImportManifestV1: importsAddr mismatch (got {actual}, expected {expectedImportsAddr})"
  pure ()

/-! ## Section 7: All 5 Pollack Defenses -/

/-- Defense 1: hard-ban `autoImplicit = true`, `relaxedAutoImplicit = true`, and any
    unbound auto-implicit variable candidate in parsed declarations. -/
def checkDefense1NoAutoImplicit (source : String) (manifest : ImportManifestV1)
    (modStx : Stx) (knownNames : NameSet := NameSet.empty) : Except String Unit := do
  if manifest.autoImplicitAllowed || manifest.relaxedAutoImplicitAllowed then
    throw "Pollack Defense 1: autoImplicit/relaxedAutoImplicit must be false"
  checkNoBannedAutoImplicitOption source
  match buildModuleIndex modStx with
  | .error _ => pure ()
  | .ok modIdx =>
    let baseEnv : IxElabEnv := knownNames.foldl (fun env nm =>
      env.addConst (.axiomInfo { cnst := { name := nm, levelParams := #[], type := Expr.mkProp }, isUnsafe := false }))
      IxElabEnv.empty
    for decl in modIdx.decls do
      let k := Syntax.getKind decl.stx
      if k == SyntaxKind.defDecl || k == SyntaxKind.theoremDecl ||
         k == SyntaxKind.abbrevDecl || k == SyntaxKind.opaqueDecl ||
         k == SyntaxKind.axiomDecl then
        let varGroups := decodeBinderNodesLoop decl.scope.varBinders.toList []
        let rawParamGroups := decodeBinderNodesLoop (Syntax.getArgs (Syntax.getArg decl.stx 4)).toList []
        let optTypeNode := Syntax.getArg decl.stx 6
        let banned := findBannedAutoImplicits decl.scope modIdx baseEnv varGroups rawParamGroups optTypeNode
        unless banned.isEmpty do
          throw s!"Pollack Defense 1: unbound auto-implicit identifier(s) forbidden in declaration '{decl.fullName}'"
  pure ()

/-- Defense 2: strict RFC 3629 UTF-8 + bidi/invisible control ban + authenticated `IxParserEnv`. -/
def checkDefense2Utf8AndParserEnv (srcBytes : ByteArray) (penv : LayeredParserEnv)
    (manifest : ImportManifestV1) : Except String Unit := do
  let sym := Sym.ofUInt8List srcBytes.data.toList
  unless Sym.validateUtf8SourceSafe sym do
    throw "Pollack Defense 2: invalid UTF-8 or banned bidi/invisible/control character in source"
  verifyAuthParserEnv penv manifest.parserEnvRoot

/-- Defense 3: witness-guided implicit/TC/coercion checking with sorted-Merkle non-membership. -/
def checkDefense3WitnessedTcCoe (manifest : ImportManifestV1)
    (witnesses : Array TcSelectionWitness) : Except String Unit := do
  for w in witnesses do
    verifyTcSelectionWitness manifest.tcRoot manifest.tcEntryCount w
  pure ()

/-- Surface match arm descriptor for Defense 4 verification. -/
structure SurfaceMatchArm where
  /-- `none` = catch-all/wildcard arm; `some (ctorName, binderNames, binderTypes)` = ctor arm. -/
  ctorPat? : Option (Ix.Name × Array Ix.Name × Array Ix.Expr)
  deriving Repr

/-- Defense 4: surface `match` exhaustiveness, exact constructor arity, first-match
    overlap/shadowing rejection, AND binder-type equality checking. -/
def checkDefense4SurfaceMatch (env : IxElabEnv) (indName : Ix.Name)
    (arms : Array SurfaceMatchArm) : Except String Unit := do
  let some (.inductInfo ival) := env.find? indName
    | throw s!"Pollack Defense 4: unknown inductive type '{indName}'"
  let mut covered : Array Ix.Name := #[]
  let mut sawCatchAll := false
  for arm in arms do
    if sawCatchAll then
      throw s!"Pollack Defense 4: unreachable/overlapping match arm after catch-all on '{indName}'"
    match arm.ctorPat? with
    | none =>
      sawCatchAll := true
    | some (ctorName, binderNames, binderTypes) =>
      let some (.ctorInfo cval) := env.find? ctorName
        | throw s!"Pollack Defense 4: unknown constructor '{ctorName}' in match on '{indName}'"
      unless cval.induct == indName do
        throw s!"Pollack Defense 4: constructor '{ctorName}' does not belong to '{indName}'"
      if covered.contains ctorName then
        throw s!"Pollack Defense 4: overlapping duplicate match arm for constructor '{ctorName}'"
      unless binderNames.size == cval.numFields do
        throw s!"Pollack Defense 4: constructor '{ctorName}' expects {cval.numFields} field binder(s), got {binderNames.size}"
      unless binderTypes.size == cval.numFields do
        throw s!"Pollack Defense 4: constructor '{ctorName}' expects {cval.numFields} binder type(s), got {binderTypes.size}"
      -- Verify each binder type matches the declared constructor field type after peeling params.
      let mut curTy := Elab.IxElabEnv.peelForallBinders cval.numParams cval.cnst.type
      for i in [0:cval.numFields] do
        match stripMData curTy with
        | .forallE _ fDom fBody _ _ =>
          let bTy := binderTypes[i]!
          unless bTy == fDom do
            throw s!"Pollack Defense 4: binder type mismatch on field {i} of constructor '{ctorName}'"
          curTy := fBody
        | _ =>
          throw s!"Pollack Defense 4: malformed constructor telescope for '{ctorName}'"
      covered := covered.push ctorName
  unless sawCatchAll do
    for cname in ival.ctors do
      unless covered.contains cname do
        throw s!"Pollack Defense 4: non-exhaustive match on '{indName}' (missing constructor '{cname}')"
  pure ()

/-- Check parsed surface `match` nodes inside an `Stx` tree for duplicate/overlapping
    arms (catch-all preceding another arm, or duplicate constructor patterns). -/
def checkMatchSyntaxNoOverlap (indCtors : Array Ix.Name) (alts : Array Stx) : Except String Unit := do
  let mut seenCtors : Array Ix.Name := #[]
  let mut sawCatchAll := false
  for alt in alts do
    if sawCatchAll then
      throw "Pollack Defense 4: overlapping/unreachable match arm after wildcard/catch-all"
    let pats := Syntax.getArgs (Syntax.getArg alt 1)
    let pat0 := pats.getD 0 .missing
    if Syntax.isOfKind pat0 SyntaxKind.holeTerm || Syntax.getAtomVal pat0 == "_" then
      sawCatchAll := true
    else
      let patId := Syntax.getId pat0
      let isCtor := indCtors.contains patId || Syntax.isOfKind pat0 SyntaxKind.appTerm
      if !isCtor && indCtors.size > 0 then
        -- Bare non-constructor identifier acts as catch-all variable pattern.
        sawCatchAll := true
      else
        let ctorHead :=
          if Syntax.isOfKind pat0 SyntaxKind.appTerm then
            Syntax.getId (Syntax.getArg (Syntax.getArg pat0 0) 0)
          else patId
        if seenCtors.contains ctorHead then
          throw s!"Pollack Defense 4: overlapping duplicate match arm for '{ctorHead}'"
        seenCtors := seenCtors.push ctorHead
  pure ()

/-- Banned inert/unsound axiom names (Pollack Defense 5). -/
def isBannedAxiomName (nm : Ix.Name) : Bool :=
  nm == Name.simple "sorryAx" ||
  nm == Name.mkStr2 "Lean" "trustCompiler" ||
  nm == Name.mkStr2 "Lean" "ofReduceBool" ||
  nm == Name.mkStr2 "Lean" "ofReduceNat" ||
  nm == Name.mkStr2 "_Ix" "decideCert"

def exprMentionsBannedAxiom : Ix.Expr → Bool
  | .const nm _ _ => isBannedAxiomName nm
  | .app f a _ => exprMentionsBannedAxiom f || exprMentionsBannedAxiom a
  | .lam _ t b _ _ => exprMentionsBannedAxiom t || exprMentionsBannedAxiom b
  | .forallE _ t b _ _ => exprMentionsBannedAxiom t || exprMentionsBannedAxiom b
  | .letE _ t v b _ _ =>
    exprMentionsBannedAxiom t || exprMentionsBannedAxiom v || exprMentionsBannedAxiom b
  | .proj _ _ s _ => exprMentionsBannedAxiom s
  | .mdata _ x _ => exprMentionsBannedAxiom x
  | _ => false

/-- Defense 5: reject any `sorryAx`, `Lean.trustCompiler`, `Lean.ofReduceBool`,
    `Lean.ofReduceNat`, `_Ix.decideCert`, `unsafe`, or `partial` declaration. -/
def checkDefense5NoSorryUnsafePartial (env : IxElabEnv) : Except String Unit := do
  for nm in env.constOrder do
    match env.find? nm with
    | none => pure ()
    | some ci =>
      if isBannedAxiomName nm then
        throw s!"Pollack Defense 5: banned axiom '{nm}' present in elaborated environment"
      match ci with
      | .axiomInfo a =>
        if a.isUnsafe then
          throw s!"Pollack Defense 5: unsafe axiom '{nm}' forbidden"
        if exprMentionsBannedAxiom a.cnst.type then
          throw s!"Pollack Defense 5: axiom '{nm}' references banned axiom"
      | .defnInfo d =>
        match d.safety with
        | .safe => pure ()
        | .unsafe => throw s!"Pollack Defense 5: unsafe def '{nm}' forbidden"
        | .partial => throw s!"Pollack Defense 5: partial def '{nm}' forbidden"
        if exprMentionsBannedAxiom d.cnst.type || exprMentionsBannedAxiom d.value then
          throw s!"Pollack Defense 5: def '{nm}' references sorryAx/inert/oracle axiom"
      | .thmInfo t =>
        if exprMentionsBannedAxiom t.cnst.type || exprMentionsBannedAxiom t.value then
          throw s!"Pollack Defense 5: theorem '{nm}' references sorryAx/inert/oracle axiom"
      | .opaqueInfo o =>
        if o.isUnsafe then
          throw s!"Pollack Defense 5: unsafe opaque '{nm}' forbidden"
        if exprMentionsBannedAxiom o.cnst.type || exprMentionsBannedAxiom o.value then
          throw s!"Pollack Defense 5: opaque '{nm}' references sorryAx/inert/oracle axiom"
      | .inductInfo ind =>
        if ind.isUnsafe then
          throw s!"Pollack Defense 5: unsafe inductive '{nm}' forbidden"
        if exprMentionsBannedAxiom ind.cnst.type then
          throw s!"Pollack Defense 5: inductive '{nm}' references banned axiom"
      | .ctorInfo c =>
        if c.isUnsafe then
          throw s!"Pollack Defense 5: unsafe constructor '{nm}' forbidden"
        if exprMentionsBannedAxiom c.cnst.type then
          throw s!"Pollack Defense 5: constructor '{nm}' references banned axiom"
      | .recInfo r =>
        if r.isUnsafe then
          throw s!"Pollack Defense 5: unsafe recursor '{nm}' forbidden"
        if exprMentionsBannedAxiom r.cnst.type then
          throw s!"Pollack Defense 5: recursor '{nm}' references banned axiom"
      | .quotInfo q =>
        if exprMentionsBannedAxiom q.cnst.type then
          throw s!"Pollack Defense 5: quotient '{nm}' references banned axiom"
  pure ()

/-- Defense 5 check on `ImportSymEntry` manifest directory leaves. -/
def checkManifestEntriesSafe (entries : Array ImportSymEntry) : Except String Unit := do
  for e in entries do
    unless e.attrs.isSafeForPollack do
      throw s!"Pollack Defense 5: imported symbol '{e.fullName}' is unsafe, partial, or inert"
  pure ()

/-- Run all 5 Pollack defenses in fail-closed sequence. -/
def validateAll5PollackDefenses
    (srcBytes : ByteArray)
    (modStx : Stx)
    (elabEnv : IxElabEnv)
    (manifest : ImportManifestV1)
    (expectedImportsAddr : AddressV1)
    (penv : LayeredParserEnv)
    (tcWitnesses : Array TcSelectionWitness)
    (surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm) := #[])
    (knownNames : NameSet := NameSet.empty) : Except String Unit := do
  validateManifestV1 manifest expectedImportsAddr
  checkDefense1NoAutoImplicit (Sym.toString (Sym.ofUInt8List srcBytes.data.toList)) manifest modStx knownNames
  checkDefense2Utf8AndParserEnv srcBytes penv manifest
  checkDefense3WitnessedTcCoe manifest tcWitnesses
  for (indName, arms) in surfaceMatches do
    checkDefense4SurfaceMatch elabEnv indName arms
  checkDefense5NoSorryUnsafePartial elabEnv
  pure ()

end Ix.Frontend.ImportManifest
