module

@[expose] public section

/-!
# Pure Open-Addressed `Array`-Backed Hash Tables (`IxCK.Experimental.X86.Table`)

Zero-`USize`, zero-`Std.HashMap`, zero-`String`-literal, zero-`panic!` open-addressed
hash tables backed by contiguous `Array UInt32` and `Array UInt64` buffers.

Designed for `IxCC-x86 --rc on --opt --nat-cells`:
* All arrays are statically inferred as `.packed .w32` or `.packed .w64` (zero boxing).
* All mutations use `Array.setIfInBounds` / `Array.push` (in-place when `rc == 0`, zero
  `panic!` string literals).
* All probes return raw `UInt32` with `notFound32 = 0xFFFFFFFF` sentinel (zero `Option`
  heap allocation on cache lookups).
* All `UInt64` constants stay strictly below `2^63` so `--nat-cells` `bigLitRefusal`
  and `rawResultRefusal` never trigger.
-/

set_option autoImplicit false

namespace Ix.Experimental.X86

/-- Primitive `Nat.beq`-backed equality helpers (avoids `instBEqOfDecidableEq` / `BitVec.decEq`
typeclass chains during ANF inlining while lowering to identical 1-instruction x86-64 `cmp`). -/
@[inline] def beqU8 (a b : UInt8) : Bool := Nat.beq a.toNat b.toNat
@[inline] def beqU32 (a b : UInt32) : Bool := Nat.beq a.toNat b.toNat
@[inline] def beqU64 (a b : UInt64) : Bool := Nat.beq a.toNat b.toNat
@[inline] def beqBool (a b : Bool) : Bool :=
  match a, b with
  | true, true => true
  | false, false => true
  | _, _ => false

local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-- Sentinel key/value marking an empty `UInt32` slot or cache miss (`2^32 - 1`). -/
def notFound32 : UInt32 := 0xFFFFFFFF

/-- Sentinel key marking an empty `UInt64` slot (`2^63 - 1`, strictly `< 2^63`). -/
def emptyKey64 : UInt64 := 0x7FFFFFFFFFFFFFFF

/-- Murmur3 / splitmix32 finalizer for 32-bit keys. -/
@[inline] def hash32 (k : UInt32) : UInt32 :=
  let x := k ^^^ (k >>> (16 : UInt32))
  let x := x * (0x85ebca6b : UInt32)
  let x := x ^^^ (x >>> (13 : UInt32))
  let x := x * (0xc2b2ae35 : UInt32)
  x ^^^ (x >>> (16 : UInt32))

/-- High-avalanche 64→32 bit mixer using `< 2^63` odd multipliers (`--nat-cells` safe). -/
@[inline] def hash64 (k : UInt64) : UInt32 :=
  let x := k ^^^ (k >>> (30 : UInt64))
  let x := x * (0x2545f4914f6cdd1d : UInt64)
  let x := x ^^^ (x >>> (27 : UInt64))
  let x := x * (0x5851f42d4c957f2d : UInt64)
  let x := x ^^^ (x >>> (31 : UInt64))
  x.toUInt32

/-- Pack two `< 2^31` `UInt32` IDs into one `< 2^63` `UInt64` key. -/
@[inline] def packPair32 (a b : UInt32) : UInt64 :=
  ((a &&& (0x7FFFFFFF : UInt32)).toUInt64 <<< (32 : UInt64)) ||| b.toUInt64

/-- Pack a 4-bit tag (`< 16`) and two `< 2^29` `UInt32` IDs into one `< 2^63` `UInt64` key. -/
@[inline] def packTagPair32 (tag : UInt8) (a b : UInt32) : UInt64 :=
  let hi := ((tag.toUInt64 &&& (0x0F : UInt64)) <<< (58 : UInt64)) |||
            ((a.toUInt64 &&& (0x1FFFFFFF : UInt64)) <<< (29 : UInt64))
  hi ||| (b.toUInt64 &&& (0x1FFFFFFF : UInt64))

/-- High-avalanche 64-bit pair mixer masked to 58 bits (`< 2^63`, `--nat-cells` safe). -/
@[inline] def mix58 (a b : UInt64) : UInt64 :=
  let x := (a ^^^ b) * (0x2545f4914f6cdd1d : UInt64)
  let x := x ^^^ (x >>> (29 : UInt64))
  (x * (0x5851f42d4c957f2d : UInt64)) &&& (0x03FFFFFFFFFFFFFF : UInt64)

/-- Pack a 4-bit tag (`< 15`) and a 58-bit hash into one `< 2^63` `UInt64` key
disjoint from `emptyKey64` (`0x7FFFFFFFFFFFFFFF`). -/
@[inline] def packTagHash58 (tag : UInt8) (h : UInt64) : UInt64 :=
  ((tag.toUInt64 &&& (0x0F : UInt64)) <<< (58 : UInt64)) ||| (h &&& (0x03FFFFFFFFFFFFFF : UInt64))

/-- O(1) `UInt32` strict-less comparison via `Nat.blt` (`Prim.natLt` — lowers to 1 x86-64 `cmp`
on raw `.word .w32` registers without pulling `instDecidableLtBitVec` into `--nat-cells`!). -/
@[inline] def u32Lt (a b : UInt32) : Bool :=
  Nat.blt a.toNat b.toNat

/-- Empty typed array constructors with non-`emptyElem` static shapes AND distinct capacity
offsets (`+1`/`+0`/`+2`/`+3`) so `Anf.Walk` CSE never merges `Array.emptyWithCapacity`
across different element widths (`w8` / `w32` / `w64` / boxed `Nat`)! -/
@[inline] def emptyU8 (cap : Nat) : Array UInt8 :=
  ((Array.emptyWithCapacity (cap + 1)).push (0xFF : UInt8)).pop

@[inline] def emptyU32 (cap : Nat) : Array UInt32 :=
  ((Array.emptyWithCapacity cap).push notFound32).pop

@[inline] def emptyU64 (cap : Nat) : Array UInt64 :=
  ((Array.emptyWithCapacity (cap + 2)).push emptyKey64).pop

/-- Non-inlined recursive zero whose inferred shape is always unbounded `.nat`
(never constant-folded by ANF), guaranteeing `Array Nat` starts as `.boxed` (`allBoxed = true`). -/
def mkBoxedNatZeroLoop : Nat → Nat → Nat
  | 0, x => Nat.shiftLeft (x - x) 65
  | k + 1, x => mkBoxedNatZeroLoop k (x + 1)

@[inline] def emptyNat (cap _seed : Nat) : Array Nat :=
  ((Array.emptyWithCapacity (cap + 3)).push (mkBoxedNatZeroLoop 0 cap)).pop

/-! ## Tail-recursive packed array initializers (zero `ForIn` / `Id.run` closures;
4 distinct parameter permutations prevent anonymous `.ixe` BLAKE3 dedup across widths/phases) -/

def mkFill32Loop (v : UInt32) : Nat → Array UInt32 → Array UInt32
  | 0, acc => acc
  | 1, acc => acc.push (v ||| (0 : UInt32))
  | n + 2, acc =>
    let w := v ||| (0 : UInt32)
    mkFill32Loop w n ((acc.push w).push w)

def mkFill32 (n : Nat) (v : UInt32) : Array UInt32 :=
  mkFill32Loop (v ||| (0 : UInt32)) n (emptyU32 n)

def mkFill64Loop : Nat → Array UInt64 → UInt64 → Array UInt64
  | 0, acc, _ => acc
  | 1, acc, v => acc.push (v ||| (0 : UInt64))
  | n + 2, acc, v =>
    let w := v ||| (0 : UInt64)
    mkFill64Loop n ((acc.push w).push w) w

def mkFill64 (n : Nat) (v : UInt64) : Array UInt64 :=
  mkFill64Loop n (emptyU64 n) (v ||| (0 : UInt64))

/-! ## `Map32`: open-addressed `UInt32 → UInt32` table -/

/-- Open-addressed linear-probing `UInt32 → UInt32` hash map.
`cap` is always a power of two (`≥ 8`), and `notFound32` (`0xFFFFFFFF`) marks empty slots.
`len`, `cap`, and `mask` are all `UInt32` so every constructor site shares ONE uniform
`DynData` signature (`[.arr .w32, .arr .w32, .natPack, .natPack, .natPack]`) under `--nat-cells`! -/
structure Map32 where
  keys : Array UInt32
  vals : Array UInt32
  len  : UInt32
  cap  : UInt32
  mask : UInt32
  deriving Inhabited

namespace Map32

/-- Create an empty `Map32` with power-of-two capacity `cap` (clamped to `≥ 8`). -/
def empty (cap : Nat := 64) : Map32 :=
  let c := if Nat.blt cap 8 then 8 else cap
  let c32 := UInt32.ofNat c
  { keys := mkFill32 c notFound32
    vals := mkFill32 c notFound32
    len := (0 : UInt32)
    cap := c32
    mask := c32 - (1 : UInt32) }

def probeGetLoop (keys vals : Array UInt32) (mask : UInt32) (k : UInt32) :
    Nat → UInt32 → UInt32
  | 0, _ => notFound32
  | fuel + 1, idx =>
    let i := idx.toNat
    let cur := (keys.getD i notFound32) ||| (0 : UInt32)
    if cur == notFound32 then notFound32
    else if cur == k then (vals.getD i notFound32) ||| (0 : UInt32)
    else probeGetLoop keys vals mask k fuel ((idx + (1 : UInt32)) &&& mask)

/-- Lookup `k`, returning `notFound32` on miss (zero `Option` allocation). -/
@[inline] def getRaw (m : Map32) (k : UInt32) : UInt32 :=
  if k == notFound32 then notFound32
  else
    let idx : UInt32 := hash32 k &&& m.mask
    probeGetLoop m.keys m.vals m.mask k m.cap.toNat idx

/-- Lookup `k` as `Option UInt32`. -/
@[inline] def get? (m : Map32) (k : UInt32) : Option UInt32 :=
  let v := m.getRaw k
  if v == notFound32 then none else some v

def probeInsertLoop (keys vals : Array UInt32) (mask cap : UInt32) (k v : UInt32) :
    Nat → UInt32 → UInt32 → Map32
  | 0, _, len => { keys, vals, len, cap, mask }
  | fuel + 1, idx, len =>
    let i := idx.toNat
    let cur := (keys.getD i notFound32) ||| (0 : UInt32)
    if cur == notFound32 then
      { keys := keys.setIfInBounds i (k ||| (0 : UInt32)),
        vals := vals.setIfInBounds i (v ||| (0 : UInt32)),
        len := len + (1 : UInt32), cap, mask }
    else if cur == k then
      { keys, vals := vals.setIfInBounds i (v ||| (0 : UInt32)), len, cap, mask }
    else
      probeInsertLoop keys vals mask cap k v fuel ((idx + (1 : UInt32)) &&& mask) len

def rehashLoop (oldKeys oldVals : Array UInt32) (oldCap newCap newMask : UInt32) :
    Nat → Nat → Array UInt32 → Array UInt32 → UInt32 → Map32
  | 0, _, nkeys, nvals, nlen =>
    { keys := nkeys, vals := nvals, len := nlen, cap := newCap, mask := newMask }
  | fuel + 1, i, nkeys, nvals, nlen =>
    if Nat.ble oldCap.toNat i then
      { keys := nkeys, vals := nvals, len := nlen, cap := newCap, mask := newMask }
    else
      let k := (oldKeys.getD i notFound32) ||| (0 : UInt32)
      if k == notFound32 then
        rehashLoop oldKeys oldVals oldCap newCap newMask fuel (i + 1) nkeys nvals nlen
      else
        let v := (oldVals.getD i (0 : UInt32)) ||| (0 : UInt32)
        let idx : UInt32 := hash32 k &&& newMask
        let ⟨nk', nv', nl', _, _⟩ :=
          probeInsertLoop nkeys nvals newMask newCap k v newCap.toNat idx nlen
        rehashLoop oldKeys oldVals oldCap newCap newMask fuel (i + 1) nk' nv' nl'

/-- Double capacity and reinsert all live entries. -/
def rehash (m : Map32) : Map32 :=
  let ⟨oldKeys, oldVals, _, oldCap, _⟩ := m
  let newCap : UInt32 := oldCap * (2 : UInt32)
  let newMask : UInt32 := newCap - (1 : UInt32)
  let nkeys := mkFill32 newCap.toNat notFound32
  let nvals := mkFill32 newCap.toNat notFound32
  rehashLoop oldKeys oldVals oldCap newCap newMask oldCap.toNat 0 nkeys nvals (0 : UInt32)

/-- Insert or overwrite `(k, v)` with 62.5% load-factor growth (linear in-place update). -/
def insert (m : Map32) (k v : UInt32) : Map32 :=
  let k := k ||| (0 : UInt32)
  let v := v ||| (0 : UInt32)
  if k == notFound32 then m
  else
    let m1 := if Nat.ble (m.cap.toNat * 5) ((m.len.toNat + 1) * 8) then m.rehash else m
    let ⟨keys, vals, len, cap, mask⟩ := m1
    let idx : UInt32 := hash32 k &&& mask
    probeInsertLoop keys vals mask cap k v cap.toNat idx len

end Map32

/-! ## `Map64`: open-addressed `UInt64 → UInt32` table -/

/-- Open-addressed linear-probing `UInt64 → UInt32` hash map (used for 2-key memos
such as `defEqCache`, `lvlLeqCache`, `inst1Cache`, and thread-local level/expr interning).
`cap` is always a power of two (`≥ 8`), and `emptyKey64` (`2^63 - 1`) marks empty slots.
`len`, `cap`, and `mask` are all `UInt32` so every constructor site shares ONE uniform
`DynData` signature (`[.arr .w64, .arr .w32, .natPack, .natPack, .natPack]`) under `--nat-cells`! -/
structure Map64 where
  keys : Array UInt64
  vals : Array UInt32
  len  : UInt32
  cap  : UInt32
  mask : UInt32
  deriving Inhabited

namespace Map64

/-- Create an empty `Map64` with power-of-two capacity `cap` (clamped to `≥ 8`). -/
def empty (cap : Nat := 64) : Map64 :=
  let c := if Nat.blt cap 8 then 8 else cap
  let c32 := UInt32.ofNat c
  { keys := mkFill64 c emptyKey64
    vals := mkFill32 c notFound32
    len := (0 : UInt32)
    cap := c32
    mask := c32 - (1 : UInt32) }

def probeGetLoop (keys : Array UInt64) (vals : Array UInt32) (mask : UInt32) (k : UInt64) :
    Nat → UInt32 → UInt32
  | 0, _ => notFound32
  | fuel + 1, idx =>
    let i := idx.toNat
    let cur := (keys.getD i emptyKey64) ||| (0 : UInt64)
    if cur == emptyKey64 then notFound32
    else if cur == k then (vals.getD i notFound32) ||| (0 : UInt32)
    else probeGetLoop keys vals mask k fuel ((idx + (1 : UInt32)) &&& mask)

/-- Lookup `k`, returning `notFound32` on miss (zero `Option` allocation). -/
@[inline] def getRaw (m : Map64) (k : UInt64) : UInt32 :=
  if k == emptyKey64 then notFound32
  else
    let idx : UInt32 := hash64 k &&& m.mask
    probeGetLoop m.keys m.vals m.mask k m.cap.toNat idx

/-- Lookup `k` as `Option UInt32`. -/
@[inline] def get? (m : Map64) (k : UInt64) : Option UInt32 :=
  let v := m.getRaw k
  if v == notFound32 then none else some v

def probeInsertLoop (keys : Array UInt64) (vals : Array UInt32) (mask cap : UInt32)
    (k : UInt64) (v : UInt32) :
    Nat → UInt32 → UInt32 → Map64
  | 0, _, len => { keys, vals, len, cap, mask }
  | fuel + 1, idx, len =>
    let i := idx.toNat
    let cur := (keys.getD i emptyKey64) ||| (0 : UInt64)
    if cur == emptyKey64 then
      { keys := keys.setIfInBounds i (k ||| (0 : UInt64)),
        vals := vals.setIfInBounds i (v ||| (0 : UInt32)),
        len := len + (1 : UInt32), cap, mask }
    else if cur == k then
      { keys, vals := vals.setIfInBounds i (v ||| (0 : UInt32)), len, cap, mask }
    else
      probeInsertLoop keys vals mask cap k v fuel ((idx + (1 : UInt32)) &&& mask) len

def rehashLoop (oldKeys : Array UInt64) (oldVals : Array UInt32)
    (oldCap newCap newMask : UInt32) :
    Nat → Nat → Array UInt64 → Array UInt32 → UInt32 → Map64
  | 0, _, nkeys, nvals, nlen =>
    { keys := nkeys, vals := nvals, len := nlen, cap := newCap, mask := newMask }
  | fuel + 1, i, nkeys, nvals, nlen =>
    if Nat.ble oldCap.toNat i then
      { keys := nkeys, vals := nvals, len := nlen, cap := newCap, mask := newMask }
    else
      let k := (oldKeys.getD i emptyKey64) ||| (0 : UInt64)
      if k == emptyKey64 then
        rehashLoop oldKeys oldVals oldCap newCap newMask fuel (i + 1) nkeys nvals nlen
      else
        let v := (oldVals.getD i (0 : UInt32)) ||| (0 : UInt32)
        let idx : UInt32 := hash64 k &&& newMask
        let ⟨nk', nv', nl', _, _⟩ :=
          probeInsertLoop nkeys nvals newMask newCap k v newCap.toNat idx nlen
        rehashLoop oldKeys oldVals oldCap newCap newMask fuel (i + 1) nk' nv' nl'

/-- Double capacity and reinsert all live entries. -/
def rehash (m : Map64) : Map64 :=
  let ⟨oldKeys, oldVals, _, oldCap, _⟩ := m
  let newCap : UInt32 := oldCap * (2 : UInt32)
  let newMask : UInt32 := newCap - (1 : UInt32)
  let nkeys := mkFill64 newCap.toNat emptyKey64
  let nvals := mkFill32 newCap.toNat notFound32
  rehashLoop oldKeys oldVals oldCap newCap newMask oldCap.toNat 0 nkeys nvals (0 : UInt32)

/-- Insert or overwrite `(k, v)` with 62.5% load-factor growth (linear in-place update). -/
def insert (m : Map64) (k : UInt64) (v : UInt32) : Map64 :=
  let k := k ||| (0 : UInt64)
  let v := v ||| (0 : UInt32)
  if k == emptyKey64 then m
  else
    let m1 := if Nat.ble (m.cap.toNat * 5) ((m.len.toNat + 1) * 8) then m.rehash else m
    let ⟨keys, vals, len, cap, mask⟩ := m1
    let idx : UInt32 := hash64 k &&& mask
    probeInsertLoop keys vals mask cap k v cap.toNat idx len

end Map64

/-! ## `EnvMap64` & `ShardedMap64`: content-address-distinct Phase-A `EnvX` hash tables

Structurally distinct parameter ordering, `Array Nat` (`allBoxed = true` at export boundaries!),
and constructor arity (`envTag : Bool`) from thread-local `Map32` / `Map64` so content-addressed
`.ixe` compilation NEVER merges them and `EnvX` boxing NEVER triggers `FLOW_BAD` / demotion
into thread-local packed `.w8` / `.w32` / `.w64` (`scan = 0`) heap cells! -/

def emptyKey64Nat : Nat := 0x7FFFFFFFFFFFFFFF
def notFound32Nat : Nat := 0xFFFFFFFF

/-- Phase-A `EnvX`-isolated typed empty arrays (distinct capacity offsets `+21..+24` so
`Anf.Walk` CSE never merges them with thread-local `emptyU8`/`emptyU32`/`emptyU64`/`emptyNat`,
and non-`emptyElem` static shapes so `hasUnresolvedDynArg` never blocks `EnvX`/`DualArena`!). -/
@[inline] def envEmptyU8 (cap : Nat) : Array UInt8 :=
  ((Array.emptyWithCapacity (cap + 21)).push (0xFF : UInt8)).pop

@[inline] def envEmptyU32 (cap : Nat) : Array UInt32 :=
  ((Array.emptyWithCapacity (cap + 22)).push notFound32).pop

@[inline] def envEmptyU64 (cap : Nat) : Array UInt64 :=
  ((Array.emptyWithCapacity (cap + 23)).push emptyKey64).pop

@[inline] def envEmptyNat (cap _seed : Nat) : Array Nat :=
  ((Array.emptyWithCapacity (cap + 24)).push (mkBoxedNatZeroLoop 0 (cap + 1))).pop

def mkEnvFillNatLoop : Array Nat → Nat → Nat → Array Nat
  | acc, 0, _ => acc
  | acc, 1, v => acc.push v
  | acc, n + 2, v => mkEnvFillNatLoop ((acc.push v).push v) n v

def mkEnvFillNat (n : Nat) (v : Nat) : Array Nat :=
  mkEnvFillNatLoop (envEmptyNat n n) n v

structure EnvMap64 where
  keys   : Array Nat
  vals   : Array Nat
  len    : UInt32
  cap    : UInt32
  mask   : UInt32
  envTag : Bool := true
  deriving Inhabited

namespace EnvMap64

def empty (cap : Nat := 64) : EnvMap64 :=
  let c := if Nat.blt cap 8 then 8 else cap
  let c32 := UInt32.ofNat c
  { keys := mkEnvFillNat c emptyKey64Nat
    vals := mkEnvFillNat c notFound32Nat
    len := (0 : UInt32)
    cap := c32
    mask := c32 - (1 : UInt32)
    envTag := true }

def probeGetLoop (mask : UInt32) (kNat : Nat) (keys : Array Nat) (vals : Array Nat) :
    Nat → UInt32 → UInt32
  | 0, _ => notFound32
  | fuel + 1, idx =>
    let i := idx.toNat
    let cur := keys.getD i emptyKey64Nat
    if Nat.beq cur emptyKey64Nat then notFound32
    else if Nat.beq cur kNat then (UInt32.ofNat (vals.getD i notFound32Nat)) ||| (0 : UInt32)
    else probeGetLoop mask kNat keys vals fuel ((idx + (1 : UInt32)) &&& mask)

@[inline] def getRaw (m : EnvMap64) (k : UInt64) : UInt32 :=
  if k == emptyKey64 then notFound32
  else
    let idx : UInt32 := hash64 k &&& m.mask
    (probeGetLoop m.mask k.toNat m.keys m.vals m.cap.toNat idx) ||| (0 : UInt32)

def probeInsertLoop (mask cap : UInt32) (kNat vNat : Nat)
    (keys : Array Nat) (vals : Array Nat) :
    Nat → UInt32 → UInt32 → EnvMap64
  | 0, _, len => { keys, vals, len, cap, mask, envTag := true }
  | fuel + 1, idx, len =>
    let i := idx.toNat
    let cur := keys.getD i emptyKey64Nat
    if Nat.beq cur emptyKey64Nat then
      { keys := keys.setIfInBounds i kNat, vals := vals.setIfInBounds i vNat,
        len := len + (1 : UInt32), cap, mask, envTag := true }
    else if Nat.beq cur kNat then
      { keys, vals := vals.setIfInBounds i vNat, len, cap, mask, envTag := true }
    else
      probeInsertLoop mask cap kNat vNat keys vals fuel ((idx + (1 : UInt32)) &&& mask) len

def rehashLoop (oldCap newCap newMask : UInt32)
    (oldKeys : Array Nat) (oldVals : Array Nat) :
    Nat → Nat → Array Nat → Array Nat → UInt32 → EnvMap64
  | 0, _, nkeys, nvals, nlen =>
    { keys := nkeys, vals := nvals, len := nlen, cap := newCap, mask := newMask, envTag := true }
  | fuel + 1, i, nkeys, nvals, nlen =>
    if Nat.ble oldCap.toNat i then
      { keys := nkeys, vals := nvals, len := nlen, cap := newCap, mask := newMask, envTag := true }
    else
      let kNat := oldKeys.getD i emptyKey64Nat
      if Nat.beq kNat emptyKey64Nat then
        rehashLoop oldCap newCap newMask oldKeys oldVals fuel (i + 1) nkeys nvals nlen
      else
        let vNat := oldVals.getD i 0
        let idx : UInt32 := hash64 (UInt64.ofNat kNat) &&& newMask
        let ⟨nk', nv', nl', _, _, _⟩ :=
          probeInsertLoop newMask newCap kNat vNat nkeys nvals newCap.toNat idx nlen
        rehashLoop oldCap newCap newMask oldKeys oldVals fuel (i + 1) nk' nv' nl'

def rehash (m : EnvMap64) : EnvMap64 :=
  let ⟨oldKeys, oldVals, _, oldCap, _, _⟩ := m
  let newCap : UInt32 := oldCap * (2 : UInt32)
  let newMask : UInt32 := newCap - (1 : UInt32)
  let nkeys := mkEnvFillNat newCap.toNat emptyKey64Nat
  let nvals := mkEnvFillNat newCap.toNat notFound32Nat
  rehashLoop oldCap newCap newMask oldKeys oldVals oldCap.toNat 0 nkeys nvals (0 : UInt32)

def insert (m : EnvMap64) (k : UInt64) (v : UInt32) : EnvMap64 :=
  if k == emptyKey64 then m
  else
    let m1 := if Nat.ble (m.cap.toNat * 5) ((m.len.toNat + 1) * 8) then m.rehash else m
    let ⟨keys, vals, len, cap, mask, _⟩ := m1
    let idx : UInt32 := hash64 k &&& mask
    probeInsertLoop mask cap k.toNat v.toNat keys vals cap.toNat idx len

end EnvMap64

/-- 32-shard `EnvMap64` for large `EnvX` hash-consing (each shard stays `≤ 64 MiB` even on
full Mathlib's `101M+` expressions). -/
structure ShardedMap64 where
  shards : Array EnvMap64
  deriving Inhabited

namespace ShardedMap64

def mkShardsLoop (shardCap : Nat) : Nat → Array EnvMap64 → Array EnvMap64
  | 0, acc => acc
  | n + 1, acc => mkShardsLoop shardCap n (acc.push (EnvMap64.empty shardCap))

def empty (shardCap : Nat := 64) : ShardedMap64 :=
  { shards := mkShardsLoop shardCap 32 (Array.emptyWithCapacity 33) }

@[inline] def shardIdx (k : UInt64) : Nat :=
  (hash64 k >>> (27 : UInt32)).toNat

def emptyPlaceholder : EnvMap64 :=
  { keys := envEmptyNat 0 0
    vals := envEmptyNat 0 1
    len := (0 : UInt32)
    cap := (0 : UInt32)
    mask := (0 : UInt32)
    envTag := true }

@[inline] def getRaw (m : ShardedMap64) (k : UInt64) : UInt32 :=
  if k == emptyKey64 then notFound32
  else
    let si := shardIdx k
    let sh := m.shards.getD si emptyPlaceholder
    (if sh.cap == (0 : UInt32) then notFound32 else sh.getRaw k) ||| (0 : UInt32)

def insert (m : ShardedMap64) (k : UInt64) (v : UInt32) : ShardedMap64 :=
  if k == emptyKey64 then m
  else
    let ⟨shards⟩ := m
    let si := shardIdx k
    let sh := shards.getD si emptyPlaceholder
    -- Clear slot with static placeholder so `sh` stays uniquely owned (in-place update!)
    let cleared := shards.setIfInBounds si emptyPlaceholder
    let sh' := if sh.cap == (0 : UInt32) then (EnvMap64.empty 64).insert k v else sh.insert k v
    { shards := cleared.setIfInBounds si sh' }

end ShardedMap64

end Ix.Experimental.X86
