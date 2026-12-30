module

public import IxCK.Ixon.Codec
public import IxCK.Ixon.V6.Types
public import IxCK.Ixon.V6.NodeV6
public import Std.Data.HashMap

/-!
# `ConstantV6` Header-First Codec & 1-Pass `encodeDagV6`

Self-contained `ConstantV6` wire format (§3.1–§3.2):
* NO format-version byte inside `ConstantV6`.
* NO `PropWhen` (`BinderBlock`), NO `Recursor.k`, NO `RecursorRule.fields`.
* `n_roots` omitted on the wire and derived deterministically from `VariantHdr`.
* Header-first strictly-sorted 64-byte `B2M16` tables (`constRefs`, `natBlobs`,
  `strBlobs`) and `putUniv`-sorted `univs`.
* `encodeDagV6`: deterministic 1-pass iterative post-order DFS with `lo[]`
  implicit-slot cursor and maximal `deg = 1` telescope fusion.
-/

@[expose] public section

namespace Ixon.V6.Codec

open Ixon
open Ix (DefKind DefinitionSafety QuotKind)
open Ixon.V6.NodeCodec

/-! ## 64-Byte `Addr64` Wire Primitives -/

def putAddr64 (a : Addr64) : Except String (PutM Unit) :=
  if a.hash.size == 64 then
    pure (putBytes a.hash)
  else
    throw s!"putAddr64: expected 64 bytes, got {a.hash.size}"

def getAddr64 : GetM Addr64 := do
  let bs ← getBytes 64
  pure ⟨bs⟩

/-! ## `VariantHdr` Header-First Codec -/

def encodeDefKind : DefKind → UInt8
  | .defn => 0
  | .opaq => 1
  | .thm  => 2

def decodeDefKind? : UInt8 → Option DefKind
  | 0 => some .defn
  | 1 => some .opaq
  | 2 => some .thm
  | _ => none

def encodeSafety : DefinitionSafety → UInt8
  | .unsaf => 0
  | .safe  => 1
  | .part  => 2

def decodeSafety? : UInt8 → Option DefinitionSafety
  | 0 => some .unsaf
  | 1 => some .safe
  | 2 => some .part
  | _ => none

def encodeQuotKind : QuotKind → UInt8
  | .type => 0
  | .ctor => 1
  | .lift => 2
  | .ind  => 3

def decodeQuotKind? : UInt8 → Option QuotKind
  | 0 => some .type
  | 1 => some .ctor
  | 2 => some .lift
  | 3 => some .ind
  | _ => none

def putDefnFields (kind : DefKind) (safety : DefinitionSafety)
    (asserts : DefAsserts) (lvls : UInt64) : Except String (PutM Unit) := do
  if kind == .thm && asserts != {} then
    throw "ConstantV6 Defn: theorem must have default empty DefAsserts"
  let b : UInt8 :=
    encodeSafety safety ||| (encodeDefKind kind <<< 2) ||| (asserts.toCode <<< 4)
  let ext := asserts.extCode
  pure <| do
    putU8 b
    if ext != 0 then putU8 ext
    putTagN0 0 lvls

def getDefnFields : GetM (DefKind × DefinitionSafety × DefAsserts × UInt64) := do
  let b ← getU8
  let some safety := decodeSafety? (b &&& 0x03)
    | throw s!"ConstantV6 Defn: invalid safety code {b &&& 0x03}"
  let some kind := decodeDefKind? ((b >>> 2) &&& 0x03)
    | throw s!"ConstantV6 Defn: invalid kind code {(b >>> 2) &&& 0x03}"
  let aCode := b >>> 4
  let aExt ← if (aCode &&& 8) == 8 then getU8 else pure 0
  let some asserts := DefAsserts.ofCodes? aCode aExt
    | throw s!"ConstantV6 Defn: non-canonical DefAsserts ({aCode}, {aExt})"
  if kind == .thm && asserts != {} then
    throw "ConstantV6 Defn: theorem must have default empty DefAsserts"
  let lvls ← getTagN0
  pure (kind, safety, asserts, lvls.value)

def putRecrFields (isUnsafe : Bool) (lvls params indices motives minors nRules : UInt64) :
    PutM Unit := do
  putU8 (if isUnsafe then 1 else 0)
  putTagN0 0 lvls
  putTagN0 0 params
  putTagN0 0 indices
  putTagN0 0 motives
  putTagN0 0 minors
  putTagN0 0 nRules

def getRecrFields : GetM (Bool × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  let flags ← getU8
  if flags > 1 then throw s!"ConstantV6 Recr: reserved flags bits set ({flags})"
  let lvls ← getTagN0
  let params ← getTagN0
  let indices ← getTagN0
  let motives ← getTagN0
  let minors ← getTagN0
  let nRules ← getTagN0
  pure (flags == 1, lvls.value, params.value, indices.value, motives.value, minors.value, nRules.value)

def putCtorHdr (c : CtorHdr) : Except String (PutM Unit) := do
  let hasModes := !c.fieldModes.isInherited
  let flags : UInt8 := (if c.isUnsafe then 1 else 0) ||| (if hasModes then 2 else 0)
  let modeBytes := c.fieldModes.toArray.map FieldMode.toCode
  if hasModes && modeBytes.size != c.fields.toNat then
    throw "ConstantV6 CtorHdr: fieldModes length mismatch"
  pure <| do
    putU8 flags
    putTagN0 0 c.lvls
    putTagN0 0 c.cidx
    putTagN0 0 c.params
    putTagN0 0 c.fields
    if hasModes then
      for mb in modeBytes do putU8 mb

def getCtorHdr : GetM CtorHdr := do
  let flags ← getU8
  if flags > 3 then throw s!"ConstantV6 CtorHdr: reserved flags bits set ({flags})"
  let isUnsafe := (flags &&& 1) == 1
  let hasModes := (flags &&& 2) == 2
  let lvls := (← getTagN0).value
  let cidx := (← getTagN0).value
  let params := (← getTagN0).value
  let fields := (← getTagN0).value
  let fieldModes : FieldModes fields.toNat ←
    if !hasModes then pure .inherited
    else do
      checkCount fields 1
      let mut arr := Array.mkEmpty fields.toNat
      for _ in [0:fields.toNat] do
        let mb ← getU8
        let some fm := FieldMode.ofCode? mb
          | throw s!"ConstantV6 CtorHdr: invalid FieldMode byte {mb}"
        arr := arr.push fm
      let some fms := FieldModes.listed? arr
        | throw "ConstantV6 CtorHdr: hasFieldModes=1 requires >=1 .shared field"
      pure fms
  pure { isUnsafe, lvls, cidx, params, fields, fieldModes }

def putMemberHdr : MemberHdr → Except String (PutM Unit)
  | .defn kind safety asserts lvls => do
    let body ← putDefnFields kind safety asserts lvls
    pure do putU8 MemberHdr.TAG_DEFN; body
  | .indc isUnsafe lvls params indices ctors => do
    let mut ctorPuts := Array.mkEmpty ctors.size
    for c in ctors do
      ctorPuts := ctorPuts.push (← putCtorHdr c)
    pure do
      putU8 MemberHdr.TAG_IND
      putU8 (if isUnsafe then 1 else 0)
      putTagN0 0 lvls
      putTagN0 0 params
      putTagN0 0 indices
      putTagN0 0 ctors.size.toUInt64
      for p in ctorPuts do p
  | .recr isUnsafe lvls params indices motives minors nRules =>
    pure do
      putU8 MemberHdr.TAG_RECR
      putRecrFields isUnsafe lvls params indices motives minors nRules

def getMemberHdr : GetM MemberHdr := do
  let tag ← getU8
  if tag == MemberHdr.TAG_DEFN then
    let (k, s, a, l) ← getDefnFields
    pure (.defn k s a l)
  else if tag == MemberHdr.TAG_IND then
    let flags ← getU8
    if flags > 1 then throw s!"ConstantV6 IndHdr: reserved flags bits set ({flags})"
    let lvls := (← getTagN0).value
    let params := (← getTagN0).value
    let indices := (← getTagN0).value
    let nCtors := (← getTagN0).value
    checkCount nCtors 5
    let mut ctors := Array.mkEmpty nCtors.toNat
    for _ in [0:nCtors.toNat] do
      ctors := ctors.push (← getCtorHdr)
    pure (.indc (flags == 1) lvls params indices ctors)
  else if tag == MemberHdr.TAG_RECR then
    let (u, l, p, i, m, mn, nr) ← getRecrFields
    pure (.recr u l p i m mn nr)
  else
    throw s!"ConstantV6 MemberHdr: invalid tag {tag}"

def putVariantHdr : VariantHdr → Except String (PutM Unit)
  | .defn kind safety asserts lvls => do
    let body ← putDefnFields kind safety asserts lvls
    pure do putTagN4 0xD 0; body
  | .recr isUnsafe lvls params indices motives minors nRules =>
    pure do
      putTagN4 0xD 1
      putRecrFields isUnsafe lvls params indices motives minors nRules
  | .axio isUnsafe lvls =>
    pure do
      putTagN4 0xD 2
      putU8 (if isUnsafe then 1 else 0)
      putTagN0 0 lvls
  | .quot kind lvls =>
    pure do
      putTagN4 0xD 3
      putU8 (encodeQuotKind kind)
      putTagN0 0 lvls
  | .cPrj mutIdx cidx block => do
    let bp ← putAddr64 block
    pure do
      putTagN4 0xD 4
      putTagN0 0 mutIdx
      putTagN0 0 cidx
      bp
  | .rPrj mutIdx block => do
    let bp ← putAddr64 block
    pure do
      putTagN4 0xD 5
      putTagN0 0 mutIdx
      bp
  | .iPrj mutIdx block => do
    let bp ← putAddr64 block
    pure do
      putTagN4 0xD 6
      putTagN0 0 mutIdx
      bp
  | .dPrj mutIdx block => do
    let bp ← putAddr64 block
    pure do
      putTagN4 0xD 7
      putTagN0 0 mutIdx
      bp
  | .muts members => do
    if members.isEmpty then
      throw "ConstantV6 Muts: empty mutual block rejected"
    if members.size ≥ UInt64.size then
      throw "ConstantV6 Muts: member count overflow"
    let mut memPuts := Array.mkEmpty members.size
    for m in members do
      memPuts := memPuts.push (← putMemberHdr m)
    pure do
      putTagN4 0xC members.size.toUInt64
      for p in memPuts do p

def getVariantHdr : GetM VariantHdr := do
  let tag ← getTagN4
  if tag.flag == 0xD then
    match tag.value with
    | 0 =>
      let (k, s, a, l) ← getDefnFields
      pure (.defn k s a l)
    | 1 =>
      let (u, l, p, i, m, mn, nr) ← getRecrFields
      pure (.recr u l p i m mn nr)
    | 2 =>
      let u ← getU8
      if u > 1 then throw s!"ConstantV6 Axio: invalid isUnsafe byte {u}"
      let lvls := (← getTagN0).value
      pure (.axio (u == 1) lvls)
    | 3 =>
      let q ← getU8
      let some qk := decodeQuotKind? q
        | throw s!"ConstantV6 Quot: invalid quotKind {q}"
      let lvls := (← getTagN0).value
      pure (.quot qk lvls)
    | 4 =>
      let mutIdx := (← getTagN0).value
      let cidx := (← getTagN0).value
      let blk ← getAddr64
      pure (.cPrj mutIdx cidx blk)
    | 5 =>
      let mutIdx := (← getTagN0).value
      let blk ← getAddr64
      pure (.rPrj mutIdx blk)
    | 6 =>
      let mutIdx := (← getTagN0).value
      let blk ← getAddr64
      pure (.iPrj mutIdx blk)
    | 7 =>
      let mutIdx := (← getTagN0).value
      let blk ← getAddr64
      pure (.dPrj mutIdx blk)
    | v => throw s!"ConstantV6: invalid singleton variant {v}"
  else if tag.flag == 0xC then
    if tag.value == 0 then
      throw "ConstantV6 Muts: empty mutual block rejected"
    checkCount tag.value 3
    let mut members := Array.mkEmpty tag.value.toNat
    for _ in [0:tag.value.toNat] do
      members := members.push (← getMemberHdr)
    pure (.muts members)
  else
    throw s!"ConstantV6: invalid head flag {tag.flag} (expected 0xC or 0xD)"

/-! ## Universe Table Canonical Ordering (`putUniv` Bytes) -/

/-- Raw serialized bytes of a `Univ` using existing `TagN(2)` collapsed-succ grammar. -/
def univBytes (u : Ixon.Univ) : ByteArray := runPut (Ixon.putUniv u)

def bytesCmp (a b : ByteArray) : Ordering :=
  let n := min a.size b.size
  let rec go (i : Nat) : Ordering :=
    if h : i < n then
      let ba := a[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_left _ _))
      let bb := b[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _))
      if ba < bb then .lt
      else if bb < ba then .gt
      else go (i + 1)
    else compare a.size b.size
  termination_by min a.size b.size - i
  go 0

/-- Check that `univs` is strictly ascending by `putUniv` bytes. -/
def univTableSorted (univs : Array Ixon.Univ) : Bool :=
  let rec go (i : Nat) (prev : ByteArray) : Bool :=
    if h : i < univs.size then
      let cur := univBytes (univs[i]'h)
      if bytesCmp prev cur == .lt then go (i + 1) cur else false
    else true
  termination_by univs.size - i
  if h : 0 < univs.size then go 1 (univBytes (univs[0]'h)) else true

/-! ## Complete `ConstantV6` Wire Codec (Header-First, Zero Version Byte) -/

/-- Encode a `ConstantV6` record to exact wire bytes (no semantic/DAG check here;
use `WireCheckV6.checkConstantV6` for admission). -/
def encodeConstantV6 (c : ConstantV6) : Except String ByteArray := do
  let hdrPut ← putVariantHdr c.hdr
  if c.hdr.isProj then
    if !c.constRefs.isEmpty || !c.natBlobs.isEmpty || !c.strBlobs.isEmpty ||
       !c.univs.isEmpty || !c.nodes.isEmpty || !c.roots.isEmpty then
      throw "encodeConstantV6: projection constant must have 0 tables/nodes/roots"
    return runPut hdrPut
  if c.roots.size != c.hdr.nRoots then
    throw s!"encodeConstantV6: expected {c.hdr.nRoots} roots, got {c.roots.size}"
  if c.nodes.isEmpty then
    throw "encodeConstantV6: non-projection constant must have >= 1 DAG node"
  let mut refPuts := Array.mkEmpty c.constRefs.size
  for a in c.constRefs do refPuts := refPuts.push (← putAddr64 a)
  let mut natPuts := Array.mkEmpty c.natBlobs.size
  for a in c.natBlobs do natPuts := natPuts.push (← putAddr64 a)
  let mut strPuts := Array.mkEmpty c.strBlobs.size
  for a in c.strBlobs do strPuts := strPuts.push (← putAddr64 a)
  let mut nodePuts := Array.mkEmpty c.nodes.size
  for nd in c.nodes do nodePuts := nodePuts.push (← putNodeV6 nd)
  return runPut do
    hdrPut
    putTagN0 0 c.constRefs.size.toUInt64
    putTagN0 0 c.natBlobs.size.toUInt64
    putTagN0 0 c.strBlobs.size.toUInt64
    putTagN0 0 c.univs.size.toUInt64
    putTagN0 0 c.nodes.size.toUInt64
    for p in refPuts do p
    for p in natPuts do p
    for p in strPuts do p
    for u in c.univs do Ixon.putUniv u
    for p in nodePuts do p
    for d in c.roots do putTagN0 0 d

/-- Decode a `ConstantV6` record from exact wire bytes (rejects trailing bytes). -/
def decodeConstantV6 (bytes : ByteArray) : Except String ConstantV6 :=
  runGetExact (do
    let hdr ← getVariantHdr
    if hdr.isProj then
      pure { hdr, constRefs := #[], natBlobs := #[], strBlobs := #[],
             univs := #[], nodes := #[], roots := #[] }
    else
      let nRefs := (← getTagN0).value
      let nNats := (← getTagN0).value
      let nStrs := (← getTagN0).value
      let nUnivs := (← getTagN0).value
      let nNodes := (← getTagN0).value
      if nNodes == 0 then
        throw "decodeConstantV6: non-projection constant must have >= 1 DAG node"
      checkCount nRefs 64
      checkCount nNats 64
      checkCount nStrs 64
      checkCount nUnivs 1
      checkCount nNodes 1
      let mut constRefs := Array.mkEmpty nRefs.toNat
      for _ in [0:nRefs.toNat] do constRefs := constRefs.push (← getAddr64)
      let mut natBlobs := Array.mkEmpty nNats.toNat
      for _ in [0:nNats.toNat] do natBlobs := natBlobs.push (← getAddr64)
      let mut strBlobs := Array.mkEmpty nStrs.toNat
      for _ in [0:nStrs.toNat] do strBlobs := strBlobs.push (← getAddr64)
      let mut univs := Array.mkEmpty nUnivs.toNat
      for _ in [0:nUnivs.toNat] do univs := univs.push (← Ixon.getUniv)
      let mut nodes := Array.mkEmpty nNodes.toNat
      for _ in [0:nNodes.toNat] do nodes := nodes.push (← getNodeV6)
      let nRoots := hdr.nRoots
      checkCount nRoots.toUInt64 1
      let mut roots := Array.mkEmpty nRoots
      for _ in [0:nRoots] do roots := roots.push (← getTagN0).value
      pure { hdr, constRefs, natBlobs, strBlobs, univs, nodes, roots }) bytes

/-! ## Deterministic 1-Pass Iterative Post-Order DAG Encoder (`encodeDagV6`) -/

/-- Hash-consed minimal-DAG key over integer child IDs (before post-order emission). -/
inductive DagKey where
  | sort (uIdx : UInt64)
  | var (bvar : UInt64)
  | ref (constRefIdx : UInt64) (univIdxs : Array UInt64)
  | recur (mutIdx : UInt64) (univIdxs : Array UInt64)
  | prj (constRefIdx : UInt64) (field : UInt64) (child : Nat)
  | str (strBlobIdx : UInt64)
  | natImm (val : UInt64)
  | natBlob (natBlobIdx : UInt64)
  | app (fn arg : Nat)
  | lam (mode : AllMode) (ty body : Nat)
  | all (mode : AllMode) (ty body : Nat)
  | letE (nonDep : Bool) (mode : LetMode) (ty val body : Nat)
  deriving BEq, Hashable, Repr, Inhabited

namespace DagKey

def isInline : DagKey → Bool
  | .sort u => u.toNat ≤ 14 || u.toNat < 15 + 128
  | .var b => b.toNat ≤ 14 || b.toNat < 15 + 128
  | .str i => i.toNat ≤ 14 || i.toNat < 15 + 128
  | .natBlob i => i.toNat ≤ 14 || i.toNat < 15 + 128
  | .natImm v => v.toNat ≤ 0xFF
  | .ref idx us => us.isEmpty && idx.toNat < 128
  | .recur idx us => us.isEmpty && idx.toNat < 128
  | _ => false

def children : DagKey → Array Nat
  | .sort _ | .var _ | .ref _ _ | .recur _ _ | .str _ | .natImm _ | .natBlob _ => #[]
  | .prj _ _ c => #[c]
  | .app f a => #[f, a]
  | .lam _ t b | .all _ t b => #[t, b]
  | .letE _ _ t v b => #[t, v, b]

def toLeafNode? : DagKey → Option NodeV6
  | .sort u => some (.sort u)
  | .var b => some (.var b)
  | .ref i us => some (.ref i us)
  | .recur i us => some (.recur i us)
  | .str i => some (.str i)
  | .natImm v => some (.natImm v)
  | .natBlob i => some (.natBlob i)
  | _ => none

end DagKey

/-- Intermediate fused spine key (maximal `deg = 1` telescope fused!). -/
inductive FusedKey where
  | leaf (k : DagKey)
  | prj (constRefIdx field : UInt64) (child : Nat)
  | app (children : Array Nat)
  | lam (children : Array Nat) (modes : Array AllMode)
  | all (children : Array Nat) (modes : Array AllMode)
  | letE (nonDep : Bool) (mode : LetMode) (ty val body : Nat)

def buildMinimalDag (rootExprs : Array V6Expr) :
    Array DagKey × Array Nat := Id.run do
  let mut keys : Array DagKey := #[]
  let mut intern : Std.HashMap DagKey Nat := {}
  let addKey := fun (ks : Array DagKey) (mp : Std.HashMap DagKey Nat) (k : DagKey) =>
    match mp[k]? with
    | some id => (id, ks, mp)
    | none =>
      let id := ks.size
      (id, ks.push k, mp.insert k id)
  let rec visit (e : V6Expr) (ks : Array DagKey) (mp : Std.HashMap DagKey Nat) :
      Nat × Array DagKey × Std.HashMap DagKey Nat :=
    match e with
    | .sort u => addKey ks mp (.sort u)
    | .var b => addKey ks mp (.var b)
    | .ref i us => addKey ks mp (.ref i us)
    | .recur i us => addKey ks mp (.recur i us)
    | .str i => addKey ks mp (.str i)
    | .natImm v => addKey ks mp (.natImm v)
    | .natBlob i => addKey ks mp (.natBlob i)
    | .prj i f v =>
      let (vid, ks1, mp1) := visit v ks mp
      addKey ks1 mp1 (.prj i f vid)
    | .app f a =>
      let (fid, ks1, mp1) := visit f ks mp
      let (aid, ks2, mp2) := visit a ks1 mp1
      addKey ks2 mp2 (.app fid aid)
    | .lam m t b =>
      let (tid, ks1, mp1) := visit t ks mp
      let (bid, ks2, mp2) := visit b ks1 mp1
      addKey ks2 mp2 (.lam m tid bid)
    | .all m t b =>
      let (tid, ks1, mp1) := visit t ks mp
      let (bid, ks2, mp2) := visit b ks1 mp1
      addKey ks2 mp2 (.all m tid bid)
    | .letE nd m t v b =>
      let (tid, ks1, mp1) := visit t ks mp
      let (vid, ks2, mp2) := visit v ks1 mp1
      let (bid, ks3, mp3) := visit b ks2 mp2
      addKey ks3 mp3 (.letE nd m tid vid bid)
  let mut rootIds : Array Nat := Array.mkEmpty rootExprs.size
  for r in rootExprs do
    let (id, ks', mp') := visit r keys intern
    keys := ks'
    intern := mp'
    rootIds := rootIds.push id
  return (keys, rootIds)

/-- Compute minimal-DAG in-degrees (edge occurrences + root occurrences). -/
def computeDagDegrees (keys : Array DagKey) (rootIds : Array Nat) : Array Nat := Id.run do
  let mut deg := Array.replicate keys.size 0
  for r in rootIds do
    deg := deg.set! r (deg[r]! + 1)
  for k in keys do
    for c in k.children do
      deg := deg.set! c (deg[c]! + 1)
  return deg

/-- Fuse one minimal-DAG node into its maximal `deg = 1` telescope. -/
def fuseNode (keys : Array DagKey) (deg : Array Nat) (id : Nat) : FusedKey :=
  match keys[id]! with
  | .app f a => Id.run do
    let mut argsRev := #[a]
    let mut cur := f
    let mut fuel := keys.size
    while fuel > 0 do
      fuel := fuel - 1
      if deg[cur]! == 1 then
        match keys[cur]! with
        | .app f' a' =>
          argsRev := argsRev.push a'
          cur := f'
        | _ => break
      else
        break
    let mut children := Array.mkEmpty (argsRev.size + 1)
    children := children.push cur
    let mut j := argsRev.size
    while j > 0 do
      j := j - 1
      children := children.push argsRev[j]!
    return .app children
  | .lam m t b => Id.run do
    let mut tys := #[t]
    let mut modes := #[m]
    let mut cur := b
    let mut fuel := keys.size
    while fuel > 0 do
      fuel := fuel - 1
      if deg[cur]! == 1 then
        match keys[cur]! with
        | .lam m' t' b' =>
          tys := tys.push t'
          modes := modes.push m'
          cur := b'
        | _ => break
      else
        break
    return .lam (tys.push cur) modes
  | .all m t b => Id.run do
    let mut tys := #[t]
    let mut modes := #[m]
    let mut cur := b
    let mut fuel := keys.size
    while fuel > 0 do
      fuel := fuel - 1
      if deg[cur]! == 1 then
        match keys[cur]! with
        | .all m' t' b' =>
          tys := tys.push t'
          modes := modes.push m'
          cur := b'
        | _ => break
      else
        break
    return .all (tys.push cur) modes
  | .prj refIdx field c => .prj refIdx field c
  | .letE nd mode ty val body => .letE nd mode ty val body
  | other => .leaf other

def fusedChildren : FusedKey → Array Nat
  | .leaf _ => #[]
  | .prj _ _ c => #[c]
  | .app cs | .lam cs _ | .all cs _ => cs
  | .letE _ _ t v b => #[t, v, b]

/-- Deterministic **1-pass iterative post-order DFS** DAG encoder (`encodeDagV6`).
Produces `(nodes, rootDeltas)` where:
* `isInline` leaves emit fresh right before their consuming parent slot so
  every slot referencing an inline leaf is `.implicit` (zero explicit
  back-edges to inline leaves!).
* `!isInline` nodes deduplicate on the minimal syntactic DAG and emit once on
  first post-order finish.
* Maximal `deg = 1` `APP`/`LAM`/`ALL` spines fuse into single nodes.
* Implicit-slot bits are assigned greedily right-to-left using `lo[i]`. -/
def encodeDagV6 (rootExprs : Array V6Expr) : Array NodeV6 × Array UInt64 := Id.run do
  if rootExprs.isEmpty then return (#[], #[])
  let (keys, rootIds) := buildMinimalDag rootExprs
  let deg := computeDagDegrees keys rootIds
  let n := keys.size
  let mut emittedId : Array (Option Nat) := Array.replicate n none
  let mut nodes : Array NodeV6 := #[]
  let mut lo : Array Nat := #[]
  let mut valStack : Array Nat := #[]
  -- Explicit iterative DFS stack: `(dagId, isFinish)`.
  let mut stack : Array (Nat × Bool) := #[]
  let mut ri := rootIds.size
  while ri > 0 do
    ri := ri - 1
    stack := stack.push (rootIds[ri]!, false)
  let buildSlots := fun (curIdx : Nat) (cs : Array Nat) (los : Array Nat) => Id.run do
    let mut slots := Array.replicate cs.size SlotRef.implicit
    let mut top := curIdx
    let mut s := cs.size
    while s > 0 do
      s := s - 1
      let cid := cs[s]!
      if top > 0 && cid == top - 1 then
        slots := slots.set! s .implicit
        top := los[top - 1]!
      else
        slots := slots.set! s (.explicit (curIdx - 1 - cid).toUInt64)
    return (slots, top)
  while !stack.isEmpty do
    let (id, isFinish) := stack.back!
    stack := stack.pop
    let k := keys[id]!
    if !isFinish then
      if !k.isInline then
        if let some eid := emittedId[id]! then
          valStack := valStack.push eid
          continue
      let fk := fuseNode keys deg id
      let cs := fusedChildren fk
      stack := stack.push (id, true)
      let mut j := cs.size
      while j > 0 do
        j := j - 1
        stack := stack.push (cs[j]!, false)
    else
      if !k.isInline then
        if let some eid := emittedId[id]! then
          valStack := valStack.push eid
          continue
      let fk := fuseNode keys deg id
      let arity := (fusedChildren fk).size
      let mut childNodeIds := Array.replicate arity 0
      let mut p := arity
      while p > 0 do
        p := p - 1
        childNodeIds := childNodeIds.set! p valStack.back!
        valStack := valStack.pop
      let curIdx := nodes.size
      let (nd, nodeLo) :=
        match fk with
        | .leaf lk => (lk.toLeafNode?.getD (.var 0), curIdx)
        | .prj refIdx field _ =>
          let (ss, top) := buildSlots curIdx childNodeIds lo
          (.prj refIdx field ss[0]!, top)
        | .app _ =>
          let (ss, top) := buildSlots curIdx childNodeIds lo
          (.app ss, top)
        | .lam _ ms =>
          let (ss, top) := buildSlots curIdx childNodeIds lo
          if ms.any (fun m => !m.isDefault) then (.lamModed ss ms, top)
          else (.lam ss, top)
        | .all _ ms =>
          let (ss, top) := buildSlots curIdx childNodeIds lo
          if ms.any (fun m => !m.isDefault) then (.allModed ss ms, top)
          else (.all ss, top)
        | .letE nd mode _ _ _ =>
          let (ss, top) := buildSlots curIdx childNodeIds lo
          if mode == .value .many then (.letE nd ss[0]! ss[1]! ss[2]!, top)
          else (.letModed nd mode ss[0]! ss[1]! ss[2]!, top)
      nodes := nodes.push nd
      lo := lo.push nodeLo
      if !k.isInline then
        emittedId := emittedId.set! id (some curIdx)
      valStack := valStack.push curIdx
  let total := nodes.size
  let rootDeltas := valStack.map fun eid =>
    (total - 1 - eid).toUInt64
  return (nodes, rootDeltas)

/-- Build a complete `ConstantV6` from header, pre-sorted tables, and root `V6Expr`s. -/
def buildConstantV6 (hdr : VariantHdr) (constRefs natBlobs strBlobs : Array Addr64)
    (univs : Array Ixon.Univ) (rootExprs : Array V6Expr) : ConstantV6 :=
  if hdr.isProj then
    { hdr, constRefs := #[], natBlobs := #[], strBlobs := #[],
      univs := #[], nodes := #[], roots := #[] }
  else
    let (nodes, roots) := encodeDagV6 rootExprs
    { hdr, constRefs, natBlobs, strBlobs, univs, nodes, roots }

end Ixon.V6.Codec
