module

@[expose] public section

/-!
# Pure Open-Addressed `Array`-Backed Hash Tables (`IxCK.Kernel.X86.Table`)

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

namespace Ix.Kernel.X86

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

/-! ## Tail-recursive packed array initializers (zero `ForIn` / `Id.run` closures) -/

def mkFill32Loop (v : UInt32) : Nat → Array UInt32 → Array UInt32
  | 0, acc => acc
  | n + 1, acc => mkFill32Loop v n (acc.push v)

def mkFill32 (n : Nat) (v : UInt32) : Array UInt32 :=
  mkFill32Loop v n (Array.emptyWithCapacity n)

def mkFill64Loop (v : UInt64) : Nat → Array UInt64 → Array UInt64
  | 0, acc => acc
  | n + 1, acc => mkFill64Loop v n (acc.push v)

def mkFill64 (n : Nat) (v : UInt64) : Array UInt64 :=
  mkFill64Loop v n (Array.emptyWithCapacity n)

/-! ## `Map32`: open-addressed `UInt32 → UInt32` table -/

/-- Open-addressed linear-probing `UInt32 → UInt32` hash map.
`cap` is always a power of two (`≥ 8`), and `notFound32` (`0xFFFFFFFF`) marks empty slots. -/
structure Map32 where
  keys : Array UInt32
  vals : Array UInt32
  len  : Nat
  cap  : Nat
  deriving Inhabited

namespace Map32

/-- Create an empty `Map32` with power-of-two capacity `cap` (clamped to `≥ 8`). -/
def empty (cap : Nat := 64) : Map32 :=
  let c := if Nat.blt cap 8 then 8 else cap
  { keys := mkFill32 c notFound32
    vals := mkFill32 c (0 : UInt32)
    len := 0
    cap := c }

def probeGetLoop (keys vals : Array UInt32) (mask : Nat) (k : UInt32) :
    Nat → Nat → UInt32
  | 0, _ => notFound32
  | fuel + 1, idx =>
    let cur := keys.getD idx notFound32
    if cur == notFound32 then notFound32
    else if cur == k then vals.getD idx notFound32
    else probeGetLoop keys vals mask k fuel ((idx + 1) &&& mask)

/-- Lookup `k`, returning `notFound32` on miss (zero `Option` allocation). -/
@[inline] def getRaw (m : Map32) (k : UInt32) : UInt32 :=
  if k == notFound32 then notFound32
  else
    let mask := m.cap - 1
    let idx := (hash32 k).toNat &&& mask
    probeGetLoop m.keys m.vals mask k m.cap idx

/-- Lookup `k` as `Option UInt32`. -/
@[inline] def get? (m : Map32) (k : UInt32) : Option UInt32 :=
  let v := m.getRaw k
  if v == notFound32 then none else some v

def probeInsertLoop (keys vals : Array UInt32) (mask : Nat) (k v : UInt32) :
    Nat → Nat → Nat → Array UInt32 × Array UInt32 × Nat
  | 0, _, len => (keys, vals, len)
  | fuel + 1, idx, len =>
    let cur := keys.getD idx notFound32
    if cur == notFound32 then
      (keys.setIfInBounds idx k, vals.setIfInBounds idx v, len + 1)
    else if cur == k then
      (keys, vals.setIfInBounds idx v, len)
    else
      probeInsertLoop keys vals mask k v fuel ((idx + 1) &&& mask) len

def rehashLoop (oldKeys oldVals : Array UInt32) (oldCap newCap newMask : Nat) :
    Nat → Nat → Array UInt32 → Array UInt32 → Nat → Map32
  | 0, _, nkeys, nvals, nlen =>
    { keys := nkeys, vals := nvals, len := nlen, cap := newCap }
  | fuel + 1, i, nkeys, nvals, nlen =>
    if Nat.ble oldCap i then
      { keys := nkeys, vals := nvals, len := nlen, cap := newCap }
    else
      let k := oldKeys.getD i notFound32
      if k == notFound32 then
        rehashLoop oldKeys oldVals oldCap newCap newMask fuel (i + 1) nkeys nvals nlen
      else
        let v := oldVals.getD i (0 : UInt32)
        let idx := (hash32 k).toNat &&& newMask
        let r := probeInsertLoop nkeys nvals newMask k v newCap idx nlen
        rehashLoop oldKeys oldVals oldCap newCap newMask fuel (i + 1) r.1 r.2.1 r.2.2

/-- Double capacity and reinsert all live entries. -/
def rehash (m : Map32) : Map32 :=
  let newCap := m.cap * 2
  let newMask := newCap - 1
  let nkeys := mkFill32 newCap notFound32
  let nvals := mkFill32 newCap (0 : UInt32)
  rehashLoop m.keys m.vals m.cap newCap newMask m.cap 0 nkeys nvals 0

/-- Insert or overwrite `(k, v)` with 62.5% load-factor growth. -/
def insert (m : Map32) (k v : UInt32) : Map32 :=
  if k == notFound32 then m
  else
    let m1 := if Nat.ble (m.cap * 5) ((m.len + 1) * 8) then m.rehash else m
    let mask := m1.cap - 1
    let idx := (hash32 k).toNat &&& mask
    let r := probeInsertLoop m1.keys m1.vals mask k v m1.cap idx m1.len
    { keys := r.1, vals := r.2.1, len := r.2.2, cap := m1.cap }

end Map32

/-! ## `Map64`: open-addressed `UInt64 → UInt32` table -/

/-- Open-addressed linear-probing `UInt64 → UInt32` hash map (used for 2-key memos
such as `defEqCache`, `lvlLeqCache`, `inst1Cache`, and DAG hash-consing).
`cap` is always a power of two (`≥ 8`), and `emptyKey64` (`2^63 - 1`) marks empty slots. -/
structure Map64 where
  keys : Array UInt64
  vals : Array UInt32
  len  : Nat
  cap  : Nat
  deriving Inhabited

namespace Map64

/-- Create an empty `Map64` with power-of-two capacity `cap` (clamped to `≥ 8`). -/
def empty (cap : Nat := 64) : Map64 :=
  let c := if Nat.blt cap 8 then 8 else cap
  { keys := mkFill64 c emptyKey64
    vals := mkFill32 c (0 : UInt32)
    len := 0
    cap := c }

def probeGetLoop (keys : Array UInt64) (vals : Array UInt32) (mask : Nat) (k : UInt64) :
    Nat → Nat → UInt32
  | 0, _ => notFound32
  | fuel + 1, idx =>
    let cur := keys.getD idx emptyKey64
    if cur == emptyKey64 then notFound32
    else if cur == k then vals.getD idx notFound32
    else probeGetLoop keys vals mask k fuel ((idx + 1) &&& mask)

/-- Lookup `k`, returning `notFound32` on miss (zero `Option` allocation). -/
@[inline] def getRaw (m : Map64) (k : UInt64) : UInt32 :=
  if k == emptyKey64 then notFound32
  else
    let mask := m.cap - 1
    let idx := (hash64 k).toNat &&& mask
    probeGetLoop m.keys m.vals mask k m.cap idx

/-- Lookup `k` as `Option UInt32`. -/
@[inline] def get? (m : Map64) (k : UInt64) : Option UInt32 :=
  let v := m.getRaw k
  if v == notFound32 then none else some v

def probeInsertLoop (keys : Array UInt64) (vals : Array UInt32) (mask : Nat)
    (k : UInt64) (v : UInt32) :
    Nat → Nat → Nat → Array UInt64 × Array UInt32 × Nat
  | 0, _, len => (keys, vals, len)
  | fuel + 1, idx, len =>
    let cur := keys.getD idx emptyKey64
    if cur == emptyKey64 then
      (keys.setIfInBounds idx k, vals.setIfInBounds idx v, len + 1)
    else if cur == k then
      (keys, vals.setIfInBounds idx v, len)
    else
      probeInsertLoop keys vals mask k v fuel ((idx + 1) &&& mask) len

def rehashLoop (oldKeys : Array UInt64) (oldVals : Array UInt32)
    (oldCap newCap newMask : Nat) :
    Nat → Nat → Array UInt64 → Array UInt32 → Nat → Map64
  | 0, _, nkeys, nvals, nlen =>
    { keys := nkeys, vals := nvals, len := nlen, cap := newCap }
  | fuel + 1, i, nkeys, nvals, nlen =>
    if Nat.ble oldCap i then
      { keys := nkeys, vals := nvals, len := nlen, cap := newCap }
    else
      let k := oldKeys.getD i emptyKey64
      if k == emptyKey64 then
        rehashLoop oldKeys oldVals oldCap newCap newMask fuel (i + 1) nkeys nvals nlen
      else
        let v := oldVals.getD i (0 : UInt32)
        let idx := (hash64 k).toNat &&& newMask
        let r := probeInsertLoop nkeys nvals newMask k v newCap idx nlen
        rehashLoop oldKeys oldVals oldCap newCap newMask fuel (i + 1) r.1 r.2.1 r.2.2

/-- Double capacity and reinsert all live entries. -/
def rehash (m : Map64) : Map64 :=
  let newCap := m.cap * 2
  let newMask := newCap - 1
  let nkeys := mkFill64 newCap emptyKey64
  let nvals := mkFill32 newCap (0 : UInt32)
  rehashLoop m.keys m.vals m.cap newCap newMask m.cap 0 nkeys nvals 0

/-- Insert or overwrite `(k, v)` with 62.5% load-factor growth. -/
def insert (m : Map64) (k : UInt64) (v : UInt32) : Map64 :=
  if k == emptyKey64 then m
  else
    let m1 := if Nat.ble (m.cap * 5) ((m.len + 1) * 8) then m.rehash else m
    let mask := m1.cap - 1
    let idx := (hash64 k).toNat &&& mask
    let r := probeInsertLoop m1.keys m1.vals mask k v m1.cap idx m1.len
    { keys := r.1, vals := r.2.1, len := r.2.2, cap := m1.cap }

end Map64

end Ix.Kernel.X86
