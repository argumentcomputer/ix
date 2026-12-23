module

public import IxCK.Ixon.Codec
public import IxCK.Ixon.V6.Types

/-!
# `NodeV6` Wire Codec (`0x0..0xE`, `0xF` Reserved)

Implements the exact byte-level framing of `NodeV6` (§3.2):
* `SORT`, `VAR`, `STR`, `NAT_BLOB`: `aux ∈ 0..14` inline, `15` + `TagN0(v - 15)`.
* `REF`, `RECUR`: `aux ∈ 0..13` = `|us|`, `14` + `TagN0(|us| - 14)`, `15` rejected.
* `PRJ`: `bit0` = `child_implicit`, `bit1` = `(field == 0)`, `bits2..3 = 0`.
* `NAT_IMM`: `0..11` (1B), `12` (`u8`), `13` (`u16 LE`), `14` (`u32 LE`), `15` (`u64 LE`);
  non-minimal rung strictly rejected.
* `APP`, `LAM`, `ALL`, `LAM_MODED`, `ALL_MODED`:
  `0..3` binary 2-bit mask, `4..13` `k = aux-2 ∈ [2,11]`, `14` `k = 12+TagN0`
  (all-1s mask rejected!), `15` all-implicit `k = 2+TagN0` (0 mask bytes).
* `LET` (`0xB`), `LET_MODED` (`0xC`, `mode.toCode ∈ 1..7`): `bits0..2` mask, `bit3` `nonDep`.
* `LAM_MODED` (`0xD`), `ALL_MODED` (`0xE`): at least one non-default `AllMode`.
* `0xF`: reserved and rejected fail-closed.
-/

@[expose] public section

namespace Ixon.V6.NodeCodec

open Ixon

/-- Pack 4-bit opcode and 4-bit aux into 1 header byte. -/
@[inline] def packHdr (op aux : UInt8) : UInt8 := (op <<< 4) ||| (aux &&& 0x0F)

/-- Append `len` little-endian bytes of `v`. -/
def putU64LELen (v : UInt64) : Nat → PutM Unit
  | 0 => pure ()
  | k + 1 => do
    putU8 v.toUInt8
    putU64LELen (v >>> 8) k

/-- Read `len` little-endian bytes into a `UInt64`. -/
def getU64LELen : Nat → GetM UInt64
  | 0 => pure 0
  | k + 1 => do
    let lo ← getU8
    let hi ← getU64LELen k
    pure (lo.toUInt64 ||| (hi <<< 8))

/-- Pack child `SlotRef` implicit bits (LSB-first: bit `j` = `slots[j].isImplicit`). -/
def packMaskBytes (slots : Array SlotRef) : ByteArray := Id.run do
  let nBytes := (slots.size + 7) / 8
  let mut out := Array.replicate nBytes (0 : UInt8)
  for i in [0:slots.size] do
    if slots[i]!.isImplicit then
      let bIdx := i / 8
      let bit := (1 : UInt8) <<< (i % 8).toUInt8
      out := out.set! bIdx (out[bIdx]! ||| bit)
  return ByteArray.mk out

/-- Check whether every slot in `slots` is implicit. -/
def allImplicit (slots : Array SlotRef) : Bool :=
  slots.all SlotRef.isImplicit

/-- Check that trailing pad bits above `count` in the mask bytes are strictly zero. -/
def maskPadZero (mask : ByteArray) (count : Nat) : Bool :=
  let rem := count % 8
  if rem == 0 || mask.size == 0 then true
  else
    let last := mask[mask.size - 1]!
    let padMask : UInt8 := ((0xFF : Nat) <<< rem).toUInt8
    (last &&& padMask) == 0

/-- Read `explicit` deltas for every slot whose mask bit is 0. -/
def getSlotsFromMask (count : Nat) (mask : ByteArray) : GetM (Array SlotRef) := do
  let mut out := Array.mkEmpty count
  for i in [0:count] do
    let isImp := ((mask[i / 8]! >>> (i % 8).toUInt8) &&& 1) == 1
    if isImp then
      out := out.push .implicit
    else
      let d ← getTagN0
      out := out.push (.explicit d.value)
  pure out

/-- Write `explicit` deltas for every slot whose mask bit is 0. -/
def putExplicitDeltas (slots : Array SlotRef) : PutM Unit := do
  for s in slots do
    match s with
    | .implicit => pure ()
    | .explicit d => putTagN0 0 d

/-- Encode a spine node (`APP`/`LAM`/`ALL`/`LAM_MODED`/`ALL_MODED`) header, mask, and deltas. -/
def putSpineCore (op : UInt8) (slots : Array SlotRef) : PutM Unit := do
  let arity := slots.size
  let k := arity - 1
  if k == 1 then
    let b0 : UInt8 := if slots[0]!.isImplicit then 1 else 0
    let b1 : UInt8 := if slots[1]!.isImplicit then 2 else 0
    putU8 (packHdr op (b0 ||| b1))
    putExplicitDeltas slots
  else if allImplicit slots then
    putU8 (packHdr op 15)
    putTagN0 0 (k - 2).toUInt64
  else if k ≤ 11 then
    putU8 (packHdr op (k + 2).toUInt8)
    let mask := packMaskBytes slots
    putBytes mask
    putExplicitDeltas slots
  else
    putU8 (packHdr op 14)
    putTagN0 0 (k - 12).toUInt64
    let mask := packMaskBytes slots
    putBytes mask
    putExplicitDeltas slots

/-- Decode a spine node (`APP`/`LAM`/`ALL`/`LAM_MODED`/`ALL_MODED`) slots. -/
def getSpineCore (aux : UInt8) : GetM (Array SlotRef) := do
  if aux ≤ 3 then
    let s0 ← if aux &&& 1 == 1 then pure .implicit else (.explicit ·.value) <$> getTagN0
    let s1 ← if aux &&& 2 == 2 then pure .implicit else (.explicit ·.value) <$> getTagN0
    pure #[s0, s1]
  else if aux ≤ 13 then
    let k := aux.toNat - 2
    let count := k + 1
    let nBytes := (count + 7) / 8
    let mask ← getBytes nBytes
    if !maskPadZero mask count then
      throw "NodeV6 spine: non-zero mask padding bits"
    let slots ← getSlotsFromMask count mask
    if allImplicit slots then
      throw "NodeV6 spine: all-implicit mask must use aux=15"
    pure slots
  else if aux == 14 then
    let extra ← getTagN0
    let k := 12 + extra.value.toNat
    if k + 1 ≥ UInt64.size then
      throw "NodeV6 spine: arity overflow"
    let count := k + 1
    let nBytes := (count + 7) / 8
    let mask ← getBytes nBytes
    if !maskPadZero mask count then
      throw "NodeV6 spine: non-zero mask padding bits"
    let slots ← getSlotsFromMask count mask
    if allImplicit slots then
      throw "NodeV6 spine: aux=14 with all-implicit mask must use aux=15"
    pure slots
  else
    let extra ← getTagN0
    let k := 2 + extra.value.toNat
    if k + 1 ≥ UInt64.size then
      throw "NodeV6 spine: arity overflow"
    pure (Array.replicate (k + 1) .implicit)

/-- Encode one small-inline index (`SORT`/`VAR`/`STR`/`NAT_BLOB`). -/
def putInlineIdx (op : UInt8) (v : UInt64) : PutM Unit := do
  if v.toNat ≤ 14 then
    putU8 (packHdr op v.toUInt8)
  else
    putU8 (packHdr op 15)
    putTagN0 0 (v - 15)

/-- Decode one small-inline index (`SORT`/`VAR`/`STR`/`NAT_BLOB`). -/
def getInlineIdx (aux : UInt8) : GetM UInt64 := do
  if aux ≤ 14 then
    pure aux.toUInt64
  else
    let extra ← getTagN0
    if 15 + extra.value.toNat ≥ UInt64.size then
      throw "NodeV6 index overflow"
    pure (15 + extra.value)

/-- Check `NodeV6` structural and minimality invariants (excluding DAG position bounds). -/
def nodeWF (n : NodeV6) : Bool :=
  match n with
  | .sort _ | .var _ | .str _ | .natImm _ | .natBlob _ | .prj _ _ _ | .letE .. => true
  | .ref _ us | .recur _ us => us.size < UInt64.size
  | .app ss | .lam ss | .all ss => ss.size ≥ 2 && ss.size < UInt64.size
  | .letModed _ m _ _ _ => m.toCode != 0 && m.toCode ≤ 7
  | .lamModed ss ms | .allModed ss ms =>
    ss.size ≥ 2 && ss.size < UInt64.size &&
    ms.size + 1 == ss.size &&
    ms.any (fun m => !m.isDefault)

/-- Encode one canonical `NodeV6` (fails closed on illegal `nodeWF` shapes). -/
def putNodeV6 (n : NodeV6) : Except String (PutM Unit) := do
  if !nodeWF n then
    throw "putNodeV6: node violates NodeV6 invariants"
  match n with
  | .sort u => pure (putInlineIdx NodeV6.OP_SORT u)
  | .var b => pure (putInlineIdx NodeV6.OP_VAR b)
  | .str i => pure (putInlineIdx NodeV6.OP_STR i)
  | .natBlob i => pure (putInlineIdx NodeV6.OP_NAT_BLOB i)
  | .natImm v =>
    pure <| do
      if v.toNat ≤ 11 then
        putU8 (packHdr NodeV6.OP_NAT_IMM v.toUInt8)
      else if v.toNat ≤ 0xFF then
        putU8 (packHdr NodeV6.OP_NAT_IMM 12)
        putU8 v.toUInt8
      else if v.toNat ≤ 0xFFFF then
        putU8 (packHdr NodeV6.OP_NAT_IMM 13)
        putU64LELen v 2
      else if v.toNat ≤ 0xFFFFFFFF then
        putU8 (packHdr NodeV6.OP_NAT_IMM 14)
        putU64LELen v 4
      else
        putU8 (packHdr NodeV6.OP_NAT_IMM 15)
        putU64LELen v 8
  | .ref idx us =>
    pure <| do
      if us.size ≤ 13 then
        putU8 (packHdr NodeV6.OP_REF us.size.toUInt8)
      else
        putU8 (packHdr NodeV6.OP_REF 14)
        putTagN0 0 (us.size - 14).toUInt64
      putTagN0 0 idx
      for u in us do putTagN0 0 u
  | .recur idx us =>
    pure <| do
      if us.size ≤ 13 then
        putU8 (packHdr NodeV6.OP_RECUR us.size.toUInt8)
      else
        putU8 (packHdr NodeV6.OP_RECUR 14)
        putTagN0 0 (us.size - 14).toUInt64
      putTagN0 0 idx
      for u in us do putTagN0 0 u
  | .prj refIdx field child =>
    pure <| do
      let b0 : UInt8 := if child.isImplicit then 1 else 0
      let b1 : UInt8 := if field == 0 then 2 else 0
      putU8 (packHdr NodeV6.OP_PRJ (b0 ||| b1))
      putTagN0 0 refIdx
      if field != 0 then putTagN0 0 (field - 1)
      match child with
      | .implicit => pure ()
      | .explicit d => putTagN0 0 d
  | .app ss => pure (putSpineCore NodeV6.OP_APP ss)
  | .lam ss => pure (putSpineCore NodeV6.OP_LAM ss)
  | .all ss => pure (putSpineCore NodeV6.OP_ALL ss)
  | .letE nonDep ty val body =>
    pure <| do
      let b0 : UInt8 := if ty.isImplicit then 1 else 0
      let b1 : UInt8 := if val.isImplicit then 2 else 0
      let b2 : UInt8 := if body.isImplicit then 4 else 0
      let b3 : UInt8 := if nonDep then 8 else 0
      putU8 (packHdr NodeV6.OP_LET (b0 ||| b1 ||| b2 ||| b3))
      putExplicitDeltas #[ty, val, body]
  | .letModed nonDep mode ty val body =>
    pure <| do
      let b0 : UInt8 := if ty.isImplicit then 1 else 0
      let b1 : UInt8 := if val.isImplicit then 2 else 0
      let b2 : UInt8 := if body.isImplicit then 4 else 0
      let b3 : UInt8 := if nonDep then 8 else 0
      putU8 (packHdr NodeV6.OP_LET_MODED (b0 ||| b1 ||| b2 ||| b3))
      putExplicitDeltas #[ty, val, body]
      putU8 mode.toCode
  | .lamModed ss ms =>
    pure <| do
      putSpineCore NodeV6.OP_LAM_MODED ss
      for m in ms do putU8 m.toCode
  | .allModed ss ms =>
    pure <| do
      putSpineCore NodeV6.OP_ALL_MODED ss
      for m in ms do putU8 m.toCode

/-- Decode one canonical `NodeV6`, rejecting reserved `0xF`, non-minimal `NAT_IMM`,
all-1s `aux=14`, pad bits, `LET_MODED` code 0, and all-default `*_MODED`. -/
def getNodeV6 : GetM NodeV6 := do
  let hdr ← getU8
  let op := hdr >>> 4
  let aux := hdr &&& 0x0F
  match op with
  | 0x0 => .sort <$> getInlineIdx aux
  | 0x1 => .var <$> getInlineIdx aux
  | 0x2 =>
    if aux == 15 then throw "NodeV6 REF: aux=15 is reserved/rejected"
    let nUs ←
      if aux ≤ 13 then pure aux.toNat
      else do
        let extra ← getTagN0
        if 14 + extra.value.toNat ≥ UInt64.size then
          throw "NodeV6 REF: universe count overflow"
        pure (14 + extra.value.toNat)
    let idx ← getTagN0
    checkCount nUs.toUInt64 1
    let mut us := Array.mkEmpty nUs
    for _ in [0:nUs] do us := us.push (← getTagN0).value
    pure (.ref idx.value us)
  | 0x3 =>
    if aux == 15 then throw "NodeV6 RECUR: aux=15 is reserved/rejected"
    let nUs ←
      if aux ≤ 13 then pure aux.toNat
      else do
        let extra ← getTagN0
        if 14 + extra.value.toNat ≥ UInt64.size then
          throw "NodeV6 RECUR: universe count overflow"
        pure (14 + extra.value.toNat)
    let idx ← getTagN0
    checkCount nUs.toUInt64 1
    let mut us := Array.mkEmpty nUs
    for _ in [0:nUs] do us := us.push (← getTagN0).value
    pure (.recur idx.value us)
  | 0x4 =>
    if aux &&& 0x0C != 0 then
      throw "NodeV6 PRJ: reserved aux bits 2..3 must be 0"
    let childImp := (aux &&& 1) == 1
    let fieldZero := (aux &&& 2) == 2
    let refIdx ← getTagN0
    let field ←
      if fieldZero then pure 0
      else do
        let f ← getTagN0
        if f.value.toNat + 1 ≥ UInt64.size then
          throw "NodeV6 PRJ: field index overflow"
        pure (f.value + 1)
    let child ← if childImp then pure .implicit else (.explicit ·.value) <$> getTagN0
    pure (.prj refIdx.value field child)
  | 0x5 => .str <$> getInlineIdx aux
  | 0x6 =>
    if aux ≤ 11 then
      pure (.natImm aux.toUInt64)
    else if aux == 12 then
      let v ← getU8
      if v.toNat ≤ 11 then throw "NodeV6 NAT_IMM: non-minimal u8 rung"
      pure (.natImm v.toUInt64)
    else if aux == 13 then
      let v ← getU64LELen 2
      if v.toNat ≤ 0xFF then throw "NodeV6 NAT_IMM: non-minimal u16 rung"
      pure (.natImm v)
    else if aux == 14 then
      let v ← getU64LELen 4
      if v.toNat ≤ 0xFFFF then throw "NodeV6 NAT_IMM: non-minimal u32 rung"
      pure (.natImm v)
    else
      let v ← getU64LELen 8
      if v.toNat ≤ 0xFFFFFFFF then throw "NodeV6 NAT_IMM: non-minimal u64 rung"
      pure (.natImm v)
  | 0x7 => .natBlob <$> getInlineIdx aux
  | 0x8 => .app <$> getSpineCore aux
  | 0x9 => .lam <$> getSpineCore aux
  | 0xA => .all <$> getSpineCore aux
  | 0xB =>
    let nonDep := (aux &&& 8) == 8
    let ty ← if aux &&& 1 == 1 then pure .implicit else (.explicit ·.value) <$> getTagN0
    let val ← if aux &&& 2 == 2 then pure .implicit else (.explicit ·.value) <$> getTagN0
    let body ← if aux &&& 4 == 4 then pure .implicit else (.explicit ·.value) <$> getTagN0
    pure (.letE nonDep ty val body)
  | 0xC =>
    let nonDep := (aux &&& 8) == 8
    let ty ← if aux &&& 1 == 1 then pure .implicit else (.explicit ·.value) <$> getTagN0
    let val ← if aux &&& 2 == 2 then pure .implicit else (.explicit ·.value) <$> getTagN0
    let body ← if aux &&& 4 == 4 then pure .implicit else (.explicit ·.value) <$> getTagN0
    let code ← getU8
    let some m := LetMode.ofCode? code
      | throw s!"NodeV6 LET_MODED: invalid LetMode code {code}"
    if code == 0 then
      throw "NodeV6 LET_MODED: default mode 0 must use LET (0xB)"
    pure (.letModed nonDep m ty val body)
  | 0xD =>
    let slots ← getSpineCore aux
    let k := slots.size - 1
    checkCount k.toUInt64 1
    let mut ms := Array.mkEmpty k
    for _ in [0:k] do
      let code ← getU8
      let some m := AllMode.ofCode? code
        | throw s!"NodeV6 LAM_MODED: invalid AllMode code {code}"
      ms := ms.push m
    if !ms.any (fun m => !m.isDefault) then
      throw "NodeV6 LAM_MODED: all default modes must use LAM (0x9)"
    pure (.lamModed slots ms)
  | 0xE =>
    let slots ← getSpineCore aux
    let k := slots.size - 1
    checkCount k.toUInt64 1
    let mut ms := Array.mkEmpty k
    for _ in [0:k] do
      let code ← getU8
      let some m := AllMode.ofCode? code
        | throw s!"NodeV6 ALL_MODED: invalid AllMode code {code}"
      ms := ms.push m
    if !ms.any (fun m => !m.isDefault) then
      throw "NodeV6 ALL_MODED: all default modes must use ALL (0xA)"
    pure (.allModed slots ms)
  | 0xF => throw "NodeV6 opcode 0xF is reserved"
  | op => throw s!"NodeV6 invalid opcode {op}"

/-- Serialize one `NodeV6` to exact bytes. -/
def serNodeV6 (n : NodeV6) : Except String ByteArray := do
  let m ← putNodeV6 n
  pure (runPut m)

/-- Decode one `NodeV6` from exact bytes (rejects trailing bytes). -/
def deNodeV6 (bs : ByteArray) : Except String NodeV6 :=
  runGetExact getNodeV6 bs

/-- Exact serialized byte length of a `NodeV6` node (for `isInline`). -/
def nodeWireSize (n : NodeV6) : Nat :=
  match serNodeV6 n with
  | .ok bs => bs.size
  | .error _ => 99

/-- `IxON v6` inline leaf predicate: `arity == 0 && wireSize <= 2`. -/
def isInlineNode (n : NodeV6) : Bool :=
  n.isLeaf && nodeWireSize n ≤ 2

/-- Leaf-level inline predicate for `V6Expr` (computed without allocating a node). -/
def isInlineExpr : V6Expr → Bool
  | .sort u => u.toNat ≤ 14 || u.toNat < 15 + 128
  | .var b => b.toNat ≤ 14 || b.toNat < 15 + 128
  | .str i => i.toNat ≤ 14 || i.toNat < 15 + 128
  | .natBlob i => i.toNat ≤ 14 || i.toNat < 15 + 128
  | .natImm v => v.toNat ≤ 0xFF
  | .ref idx us => us.isEmpty && idx.toNat < 128
  | .recur idx us => us.isEmpty && idx.toNat < 128
  | _ => false

end Ixon.V6.NodeCodec
