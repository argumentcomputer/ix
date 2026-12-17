/-! Roots whose result types nest one-field wrappers and arrays: a wrapper of a wrapper, an
array of wrappers, an array of arrays, a wrapper of an array of pairs, and a two-field
structure with an array field. -/

namespace NestedRoots

def bytes (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    b := b.push (i % 251).toUInt8
  return b

structure Wrapped where
  inner : ByteArray

def wrapped (n : Nat) : Wrapped := ⟨bytes n⟩

def arrBytes (n : Nat) : Array ByteArray := Id.run do
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do
    a := a.push (bytes i)
  return a

def nats (n : Nat) : Array Nat := Id.run do
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do
    a := a.push (i * i)
  return a

def nested (n : Nat) : Array (Array Nat) := Id.run do
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do
    a := a.push (nats i)
  return a

structure Pairs where
  ps : Array (Nat × Nat)

def pairs (n : Nat) : Pairs := Id.run do
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do
    a := a.push (i, n - i)
  return ⟨a⟩

structure WithArr where
  xs : Array Nat
  k : Nat

def withArr (n : Nat) : WithArr := ⟨nats n, n⟩

end NestedRoots

def entry (n : Nat) : Nat :=
  (NestedRoots.wrapped n).inner.size + (NestedRoots.arrBytes n).size +
    (NestedRoots.nested n).size + (NestedRoots.pairs n).ps.size + (NestedRoots.withArr n).k +
    (NestedRoots.nats n).size
