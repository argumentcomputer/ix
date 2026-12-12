/-! K4 `nsieve`: standalone total CLBG Sieve of Eratosthenes over packed `ByteArray`.

For `n >= 2`, counts primes below `10000 * 2^n`, `10000 * 2^(n-1)`, and
`10000 * 2^(n-2)`, returning `c0 * 1000000007 + c1 * 1000003 + c2`. -/

namespace NsieveBench

def mkFlags (m : Nat) : ByteArray := Id.run do
  let mut flags := ByteArray.emptyWithCapacity m
  for _ in [0:m] do
    flags := flags.push (1 : UInt8)
  return flags

def markMultiples (m step : Nat) : Nat → ByteArray → Nat → ByteArray
  | 0, flags, _ => flags
  | fuel + 1, flags, j =>
    if j < m then
      markMultiples m step fuel (flags.set! j 0) (j + step)
    else
      flags

def sieveLoop (m : Nat) : Nat → ByteArray → Nat → Nat → Nat
  | 0, _, _, count => count
  | fuel + 1, flags, i, count =>
    if i < m then
      if flags.get! i != 0 then
        let flags' := markMultiples m i m flags (i + i)
        sieveLoop m fuel flags' (i + 1) (count + 1)
      else
        sieveLoop m fuel flags (i + 1) count
    else
      count

def nsieve (m : Nat) : Nat :=
  if m ≤ 2 then 0
  else
    let flags := mkFlags m
    sieveLoop m m flags 2 0

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

def entryAux (n : Nat) : Nat :=
  let n0 := if n < 2 then 2 else n
  let c0 := nsieve (10000 * pow2 n0)
  let c1 := nsieve (10000 * pow2 (n0 - 1))
  let c2 := nsieve (10000 * pow2 (n0 - 2))
  c0 * 1000000007 + c1 * 1000003 + c2

end NsieveBench

/-- The pure benchmark entry: encoded prime counts for `m, m/2, m/4`. -/
def entry (n : Nat) : Nat := NsieveBench.entryAux n

def main : List String → IO UInt32
  | [n] => do IO.println (toString (entry n.toNat!)); pure 0
  | _ => do IO.eprintln "usage: nsieve N"; pure 1
