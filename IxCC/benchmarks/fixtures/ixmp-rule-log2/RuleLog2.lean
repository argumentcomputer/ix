import IxMP.Nat

/-! # Rule probe `ixmp-rule-log2` (lane W; lane M's findings 8 and 10)

Lane M's probe `BitsO` (`/home/jcb/projects/ix-ixmp/mpn/plans/ixmp-mpn/probe/BitsO.lean`) on the harness interface:
its first `IxMP.Natural.log2` (the top limb loaded, then `64 * (n - 1)` computed, then `clz` of the limb) and
`ofNat` (limbs pushed straight from `UInt64.ofNat` of a `Nat` onto `#[]`), copied as they were before lane M's fix
`a1b92f824d`, on an operand of `na + 1` limbs with the top bit set. Before lane W's B2 the `NatDemand` guard on the
top limb stopped it with `natOverflow` on every operand; the `Nat` twin is `RuleLog2Nat.lean`.
`entry op na nb shape reps`: `op` is unused but for the seed, `nb` is unused. -/

def fill : Nat → UInt64 → Array UInt64 → Array UInt64
  | 0, _, acc => acc
  | k + 1, s, acc =>
    let s' := s * 6364136223846793005 + 1442695040888963407
    fill k s' (acc.push (s' ||| ((1 : UInt64) <<< 63)))

def sumLoop (a : Array UInt64) : Nat → Nat → UInt64 → UInt64
  | 0, _, h => h
  | k + 1, i, h => if hi : i < a.size then sumLoop a k (i + 1) ((h ^^^ a[i]) * 1099511628211) else h

/-- Lane M's `natLimbsPush` before `a1b92f824d`. -/
def natLimbsPushOld (acc : Array UInt64) (v : Nat) : Array UInt64 :=
  if _h : v = 0 then acc else natLimbsPushOld (acc.push (UInt64.ofNat v)) (v >>> 64)
termination_by v
decreasing_by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

/-- Lane M's `IxMP.Natural.ofNat` before `a1b92f824d`. -/
def ofNatOld (v : Nat) : IxMP.Natural := IxMP.Natural.ofLimbs (natLimbsPushOld #[] v)

/-- Lane M's `IxMP.Natural.log2` before `a1b92f824d`. -/
def log2Old (x : IxMP.Natural) : IxMP.Natural :=
  if h : 0 < x.limbs.size then
    let t := x.limbs[x.limbs.size - 1]
    ofNatOld (64 * (x.limbs.size - 1) + (63 - (IxMP.Word.clz t).toNat))
  else IxMP.Natural.zero

def entry (op na _nb shape reps : Nat) : Nat :=
  let x := IxMP.Natural.ofLimbs
    (fill (na + 1) (UInt64.ofNat (shape * 16 + op)) (Array.emptyWithCapacity (na + 1)))
  let r := (log2Old x).limbs
  (sumLoop r r.size 0 (UInt64.ofNat reps) &&& 4294967295).toNat

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-rule-log2 OP NA NB SHAPE REPS"; pure 1
