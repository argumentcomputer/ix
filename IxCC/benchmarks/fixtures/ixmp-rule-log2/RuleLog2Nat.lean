/-! # Rule probe `ixmp-rule-log2`: the `Nat` twin

The same output as `RuleLog2.lean` with `log2` computed by `Nat.log2` on the operand's value and its limbs taken
with `Nat` division (Lean's `Nat`, i.e. GMP). The generator and the observation are copied. -/

def fill : Nat → UInt64 → Array UInt64 → Array UInt64
  | 0, _, acc => acc
  | k + 1, s, acc =>
    let s' := s * 6364136223846793005 + 1442695040888963407
    fill k s' (acc.push (s' ||| ((1 : UInt64) <<< 63)))

def sumLoop (a : Array UInt64) : Nat → Nat → UInt64 → UInt64
  | 0, _, h => h
  | k + 1, i, h => if hi : i < a.size then sumLoop a k (i + 1) ((h ^^^ a[i]) * 1099511628211) else h

/-- The value of little-endian limbs. -/
def natOf (a : Array UInt64) : Nat := a.foldr (fun w acc => acc * 2 ^ 64 + w.toNat) 0

/-- The limbs of `v`, least significant first (`fuel` bounds the count). -/
def limbsOf : Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, acc => acc
  | k + 1, v, acc => if v = 0 then acc else limbsOf k (v / 2 ^ 64) (acc.push (UInt64.ofNat (v % 2 ^ 64)))

def entry (op na _nb shape reps : Nat) : Nat :=
  let x := natOf (fill (na + 1) (UInt64.ofNat (shape * 16 + op)) (Array.emptyWithCapacity (na + 1)))
  let r := limbsOf 4 (Nat.log2 x) #[]
  (sumLoop r r.size 0 (UInt64.ofNat reps) &&& 4294967295).toNat

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-rule-log2-nat OP NA NB SHAPE REPS"; pure 1
