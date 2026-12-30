module

public section

/-! # The pure address key

`Address` is a 64-byte `BLAKE2b-512` `B2M16` content address used as the key
for Ix objects (`abbrev AddressV1 := Address`). This module holds the key type
and its pure operations only: equality, ordering, hashing, and hexadecimal
conversion. It imports no hashing backend, so the certified kernel
(`Ix.Kernel`) can depend on it without reaching any foreign code; inside the
kernel an address is an opaque key. `Ix.Address.Pure` adds `Address.b2m16Pure`
over the pure Lean implementation, and `Ix.Address.Admission` instantiates
`Address.admissionHash` directly as `Address.b2m16Pure` (zero `@[implemented_by]`).

`AddressV05` is kept strictly for read-only legacy `v0.5` 32-byte BLAKE3
archive migration.
-/


/-- A 64-byte `BLAKE2b-512` `B2M16` content hash used as a content address for Ix objects. -/
structure Address where
  hash : ByteArray
  deriving BEq, DecidableEq

/-- `BLAKE2b-512` / `B2M16` output is uniformly distributed, so the first 8 bytes
    are already a full-quality 64-bit hash. The derived instance instead folds
    all 64 bytes through the generic `ByteArray` hash on every probe of every
    Address-keyed map (the kernel's whnf/defeq/infer caches and the intern table
    are all keyed this way).

    Adversarial collisions: `Hashable` is 64-bit regardless, so ANY instance
    (this one or the derived 64-byte `mixHash` fold — both unseeded, public
    functions) admits birthday bucket collisions at ~2^32 evaluations per
    colliding pair, ~2^57 for a 10-deep bucket; a prefix collision additionally
    costs real preimage work, whereas `mixHash` folds may have cheaper analytic
    shortcuts. Deep buckets degrade probes to linear scans — a complexity-DoS
    lever, never unsoundness: equality is always the full 64-byte `BEq`, and
    kernel work per constant is fuel-bounded. If HashDoS hardening is ever
    required for hostile envs, the fix is seeded hashing or Ord-tree maps at the
    ingress-facing tables, not a different unseeded 64-bit function. -/
instance : Hashable Address where
  hash a :=
    let h := a.hash
    (h.get! 0).toUInt64
    ||| ((h.get! 1).toUInt64 <<< 8)
    ||| ((h.get! 2).toUInt64 <<< 16)
    ||| ((h.get! 3).toUInt64 <<< 24)
    ||| ((h.get! 4).toUInt64 <<< 32)
    ||| ((h.get! 5).toUInt64 <<< 40)
    ||| ((h.get! 6).toUInt64 <<< 48)
    ||| ((h.get! 7).toUInt64 <<< 56)

/-- Convert a nibble (0--15) to its lowercase hexadecimal character. -/
def hexOfNat : Nat -> Option Char
| 0 => .some '0'
| 1 => .some '1'
| 2 => .some '2'
| 3 => .some '3'
| 4 => .some '4'
| 5 => .some '5'
| 6 => .some '6'
| 7 => .some '7'
| 8 => .some '8'
| 9 => .some '9'
| 10 => .some 'a'
| 11 => .some 'b'
| 12 => .some 'c'
| 13 => .some 'd'
| 14 => .some 'e'
| 15 => .some 'f'
|  _ => .none

/-- Parse a hexadecimal character (case-insensitive) into a nibble value 0--15. -/
def natOfHex : Char -> Option Nat
| '0' => .some 0
| '1' => .some 1
| '2' => .some 2
| '3' => .some 3
| '4' => .some 4
| '5' => .some 5
| '6' => .some 6
| '7' => .some 7
| '8' => .some 8
| '9' => .some 9
| 'a' => .some 10
| 'b' => .some 11
| 'c' => .some 12
| 'd' => .some 13
| 'e' => .some 14
| 'f' => .some 15
| 'A' => .some 10
| 'B' => .some 11
| 'C' => .some 12
| 'D' => .some 13
| 'E' => .some 14
| 'F' => .some 15
|  _ => .none

/-- Convert a byte (UInt8) to a two‐digit big-endian hexadecimal string. -/
def hexOfByte (b : UInt8) : String :=
  let hi := hexOfNat (UInt8.toNat (b >>> 4))
  let lo := hexOfNat (UInt8.toNat (b &&& 0xF))
  String.ofList [hi.get!, lo.get!]

/-- Convert a ByteArray to a big-endian hexadecimal string. -/
def hexOfBytes (ba : ByteArray) : String :=
  (ba.toList.map hexOfByte).foldl (· ++ ·) ""

instance : ToString Address where
  toString adr := hexOfBytes adr.hash

instance : Repr Address where
  reprPrec a _ := "#" ++ (toString a).toFormat

instance : Ord Address where
  compare a b := compare a.hash.data.toList b.hash.data.toList

/-- Digest byte width (`BLAKE2b-512` / `B2M16`). -/
def Address.byteSize : Nat := 64

/-- Lowercase hexadecimal encoding length. -/
def Address.hexLen : Nat := 128

/-- Fixed 64-byte zero sentinel (e.g. canonical Merkle odd-level padding). -/
def Address.zero : Address := ⟨⟨Array.replicate 64 0⟩⟩

theorem Address.zero_hash_size : Address.zero.hash.size = 64 := by
  simp [Address.zero, ByteArray.size]

instance : Inhabited Address where
  default := Address.zero

/-- Byte-loop lexicographic comparison. Agrees with the `Ord Address` instance
    (and with Rust's derived `Ord` on `Address([u8; 64])`) but avoids the
    per-compare `List` conversion; use this on hot paths. -/
def Address.cmpBytes (a b : Address) : Ordering := Id.run do
  let x := a.hash
  let y := b.hash
  let n := min x.size y.size
  for i in [0:n] do
    let xi := x[i]!
    let yi := y[i]!
    if xi < yi then return .lt
    if yi < xi then return .gt
  return compare x.size y.size

/-- Decode two hex characters (high nibble, low nibble) into a single byte. -/
def byteOfHex : Char -> Char -> Option UInt8
| hi, lo => do
  let hi <- natOfHex hi
  let lo <- natOfHex lo
  UInt8.ofNat (hi <<< 4 + lo)

/-- Parse a hexadecimal string into a `ByteArray`. Returns `none` on odd length or invalid chars. -/
def bytesOfHex (s: String) : Option ByteArray := do
  let bs <- go s.toList
  return ⟨bs.toArray⟩
  where
    go : List Char -> Option (List UInt8)
    | hi::lo::rest => do
      let b <- byteOfHex hi lo
      let bs <- go rest
      b :: bs
    | [] => return []
    | _ => .none

/-- Parse a strict 128-character hex string into an `Address`. Returns `none` if
the string is not a valid 64-byte hex encoding. -/
def Address.fromString (s: String) : Option Address := do
  if s.length != 128 then .none
  else
    let ba <- bytesOfHex s
    if ba.size == 64 then .some ⟨ba⟩ else .none

/-- Read a 64-byte `Address` from `bytes` starting at `offset`. -/
def Address.ofBytesAt? (bytes : ByteArray) (offset : Nat) : Option Address :=
  if offset + 64 ≤ bytes.size then
    some ⟨bytes.extract offset (offset + 64)⟩
  else
    none

/-- Encode an `Address` as a hierarchical `Lean.Name` under the `Ix._#` namespace. -/
def Address.toUniqueName (addr: Address): Lean.Name :=
  .str (.str (.str .anonymous "Ix") "_#") (hexOfBytes addr.hash)

/-- Decode an `Address` from a `Lean.Name` previously created by `Address.toUniqueName`. -/
def Address.fromUniqueName (name: Lean.Name) : Option Address :=
  match name with
  | .str (.str (.str .anonymous "Ix") "_#") s => Address.fromString s
  | _ => .none

/-! ## `AddressV1` alias (definitionally equal to 64-byte `Address`) -/

/-- Alias for the universal 64-byte `BLAKE2b-512` `B2M16` content address. -/
abbrev AddressV1 := Address

namespace AddressV1

abbrev mk := Address.mk
abbrev byteSize : Nat := Address.byteSize
abbrev hexLen : Nat := Address.hexLen
abbrev zero : AddressV1 := Address.zero
abbrev cmpBytes := Address.cmpBytes
abbrev fromString := Address.fromString
abbrev ofBytesAt? := Address.ofBytesAt?
abbrev zero_hash_size := Address.zero_hash_size

/-- Encode an `AddressV1` as a hierarchical `Lean.Name` under `Ix._#1`. -/
def toUniqueName (addr : AddressV1) : Lean.Name :=
  .str (.str (.str .anonymous "Ix") "_#1") (hexOfBytes addr.hash)

/-- Decode an `AddressV1` from a `Lean.Name` created by `AddressV1.toUniqueName`. -/
def fromUniqueName (name : Lean.Name) : Option AddressV1 :=
  match name with
  | .str (.str (.str .anonymous "Ix") "_#1") s => Address.fromString s
  | _ => .none

end AddressV1

/-! ## Legacy `v0.5` 32-byte BLAKE3 Address (`AddressV05`, migration-only) -/

/-- A legacy `v0.5` 32-byte BLAKE3 content address, retained strictly for
read-only `v0.5 → v0.6` archive migration and standalone `b3sum`. -/
structure AddressV05 where
  hash : ByteArray
  deriving BEq, DecidableEq

instance : Hashable AddressV05 where
  hash a :=
    let h := a.hash
    (h.get! 0).toUInt64
    ||| ((h.get! 1).toUInt64 <<< 8)
    ||| ((h.get! 2).toUInt64 <<< 16)
    ||| ((h.get! 3).toUInt64 <<< 24)
    ||| ((h.get! 4).toUInt64 <<< 32)
    ||| ((h.get! 5).toUInt64 <<< 40)
    ||| ((h.get! 6).toUInt64 <<< 48)
    ||| ((h.get! 7).toUInt64 <<< 56)

namespace AddressV05

def byteSize : Nat := 32

def hexLen : Nat := 64

def zero : AddressV05 := ⟨⟨Array.replicate 32 0⟩⟩

theorem zero_hash_size : zero.hash.size = 32 := by
  simp [zero, ByteArray.size]

def cmpBytes (a b : AddressV05) : Ordering := Id.run do
  let x := a.hash
  let y := b.hash
  let n := min x.size y.size
  for i in [0:n] do
    let xi := x[i]!
    let yi := y[i]!
    if xi < yi then return .lt
    if yi < xi then return .gt
  return compare x.size y.size

def fromString (s : String) : Option AddressV05 := do
  if s.length != 64 then .none
  else
    let ba ← bytesOfHex s
    if ba.size == 32 then .some ⟨ba⟩ else .none

def ofBytesAt? (bytes : ByteArray) (offset : Nat) : Option AddressV05 :=
  if offset + 32 ≤ bytes.size then
    some ⟨bytes.extract offset (offset + 32)⟩
  else
    none

def toUniqueName (addr : AddressV05) : Lean.Name :=
  .str (.str (.str .anonymous "Ix") "_#") (hexOfBytes addr.hash)

def fromUniqueName (name : Lean.Name) : Option AddressV05 :=
  match name with
  | .str (.str (.str .anonymous "Ix") "_#") s => AddressV05.fromString s
  | _ => .none

end AddressV05

instance : ToString AddressV05 where
  toString adr := hexOfBytes adr.hash

instance : Repr AddressV05 where
  reprPrec a _ := "#05:" ++ (toString a).toFormat

instance : Ord AddressV05 where
  compare a b := compare a.hash.data.toList b.hash.data.toList

instance : Inhabited AddressV05 where
  default := AddressV05.zero

end
