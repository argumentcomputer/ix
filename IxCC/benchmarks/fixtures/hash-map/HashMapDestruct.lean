/-! Benchmark `hash-map` (destructured control variant of `HashMap.lean`).

Identical to `HashMap.lean` except `insert` explicitly destructures
`let ⟨keys, vals, len, cap⟩ := m` before calling `probeInsert`, releasing the
parent `HMap` reference so `keys`/`vals` stay unique (`rc == 1`) under IxCC
even before struct-projection hoisting lands. -/

namespace HashMapBench

@[inline] def hash32 (k : UInt32) : UInt32 :=
  let x := k ^^^ (k >>> (16 : UInt32))
  let x := x * (0x85ebca6b : UInt32)
  let x := x ^^^ (x >>> (13 : UInt32))
  let x := x * (0xc2b2ae35 : UInt32)
  x ^^^ (x >>> (16 : UInt32))

structure HMap where
  keys : Array UInt32
  vals : Array UInt32
  len  : Nat
  cap  : Nat

def mkZeroArray (n : Nat) : Array UInt32 := Id.run do
  let mut a := Array.emptyWithCapacity n
  for _ in [0:n] do
    a := a.push (0 : UInt32)
  return a

def emptyMap (cap : Nat) : HMap :=
  { keys := mkZeroArray cap, vals := mkZeroArray cap, len := 0, cap := cap }

def probeInsert (keys vals : Array UInt32) (mask : Nat) (k v : UInt32) :
    Nat → Nat → Nat → Array UInt32 × Array UInt32 × Nat
  | 0, _, len => (keys, vals, len)
  | fuel + 1, idx, len =>
    let cur := keys[idx]!
    if cur == (0 : UInt32) then
      (keys.set! idx k, vals.set! idx v, len + 1)
    else if cur == k then
      (keys, vals.set! idx v, len)
    else
      probeInsert keys vals mask k v fuel ((idx + 1) &&& mask) len

def rehash (m : HMap) : HMap := Id.run do
  let newCap := m.cap * 2
  let newMask := newCap - 1
  let mut nkeys := mkZeroArray newCap
  let mut nvals := mkZeroArray newCap
  let mut nlen : Nat := 0
  for i in [0:m.cap] do
    let k := m.keys[i]!
    if k != (0 : UInt32) then
      let v := m.vals[i]!
      let idx := (hash32 k).toNat &&& newMask
      let (nk, nv, nl) := probeInsert nkeys nvals newMask k v newCap idx nlen
      nkeys := nk
      nvals := nv
      nlen := nl
  return { keys := nkeys, vals := nvals, len := nlen, cap := newCap }

def insert (m : HMap) (k v : UInt32) : HMap :=
  let m := if (m.len + 1) * 8 >= m.cap * 5 then rehash m else m
  let ⟨keys, vals, len, cap⟩ := m
  let mask := cap - 1
  let idx := (hash32 k).toNat &&& mask
  let (nk, nv, nl) := probeInsert keys vals mask k v cap idx len
  { keys := nk, vals := nv, len := nl, cap := cap }

def probeGet (keys vals : Array UInt32) (mask : Nat) (k : UInt32) : Nat → Nat → UInt32
  | 0, _ => (0 : UInt32)
  | fuel + 1, idx =>
    let cur := keys[idx]!
    if cur == (0 : UInt32) then (0 : UInt32)
    else if cur == k then vals[idx]!
    else probeGet keys vals mask k fuel ((idx + 1) &&& mask)

@[inline] def get (m : HMap) (k : UInt32) : UInt32 :=
  let mask := m.cap - 1
  let idx := (hash32 k).toNat &&& mask
  probeGet m.keys m.vals mask k m.cap idx

def runHashMap (n : Nat) : Nat := Id.run do
  let mut m := emptyMap 16
  let keyMod := if n == 0 then 1 else n * 2
  for i in [0:n] do
    let raw := (UInt32.ofNat i) * (2654435761 : UInt32) + (17 : UInt32)
    let k := UInt32.ofNat ((raw.toNat % keyMod) + 1)
    let v := UInt32.ofNat (((i * 131 + 7) % 1000000007) + 1)
    m := insert m k v
  let qMod := if n == 0 then 1 else n * 3
  let mut hits : Nat := 0
  let mut acc : Nat := 0
  for i in [0:n * 2] do
    let raw := (UInt32.ofNat i) * (1103515245 : UInt32) + (12345 : UInt32)
    let k := UInt32.ofNat ((raw.toNat % qMod) + 1)
    let v := get m k
    if v != (0 : UInt32) then
      hits := hits + 1
      acc := (acc * 31 + v.toNat) % 1000000007
  for i in [0:n / 2] do
    let raw := (UInt32.ofNat i) * (2654435761 : UInt32) + (17 : UInt32)
    let k := UInt32.ofNat ((raw.toNat % keyMod) + 1)
    let cur := get m k
    m := insert m k (cur + UInt32.ofNat (i + 1))
  let mut finalHash : Nat := (m.len + hits + acc) % 1000000007
  for i in [0:n / 4] do
    let raw := (UInt32.ofNat i) * (2654435761 : UInt32) + (17 : UInt32)
    let k := UInt32.ofNat ((raw.toNat % keyMod) + 1)
    let v := get m k
    finalHash := (finalHash * 131 + v.toNat) % 1000000007
  return finalHash

end HashMapBench

def entry (n : Nat) : Nat := HashMapBench.runHashMap n

def main : List String → IO UInt32
  | [s] =>
    match s.toNat? with
    | some n => do
      IO.println (entry n)
      pure 0
    | none => do
      IO.eprintln "usage: hash-map N"
      pure 1
  | _ => do
    IO.eprintln "usage: hash-map N"
    pure 1
