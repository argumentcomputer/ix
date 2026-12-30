-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Scalar
public import X86.Syntax.Simd

/-! Results of integer operations on lanes. -/

@[expose] public section
namespace X86.Insn
variable {n : Nat}

def Sign.saturate (n : Nat) (v : Int) : Sign → Bits n
  | .unsigned => saturateUnsigned n v
  | .signed => saturateSigned n v

def Narrowing.apply (w : Nat) (x : Bits n) : Narrowing → Bits w
  | .truncate => Bits.zext w x
  | .saturate .signed => saturateSigned w x.toInt
  | .saturate .unsigned => saturateUnsigned w (Int.ofNat x.toNat)

def PackedOp.apply (a b : Bits n) : PackedOp → Bits n
  | .padd => a + b
  | .psub => a - b
  | .pand => a &&& b
  | .pandn => ~~~a &&& b
  | .por => a ||| b
  | .pxor => a ^^^ b
  | .pavg => Bits.ofNat n ((a.toNat + b.toNat + 1) / 2)
  | .pmull => a * b
  | .padds sign => sign.saturate n (sign.toInt a + sign.toInt b)
  | .psubs sign => sign.saturate n (sign.toInt a - sign.toInt b)
  | .pmin sign => if sign.toInt a <ᵇ sign.toInt b then a else b
  | .pmax sign => if sign.toInt a <ᵇ sign.toInt b then b else a
  | .pmulh sign => (sign.product a b).slice n n
  | .pmulhrs => (Sign.signed.product a b + Bits.ofNat (2 * n) (2 ^ (n - 2))).slice (n - 1) n
  | .pmuldq sign => Bits.zext n (sign.product (Bits.zext (n / 2) a) (Bits.zext (n / 2) b))
  | .psign => if b == 0#n then 0#n else negateIf (Bits.msb b) a
  | .shiftv op => op.apply a b.toNat

def LogicOp.packedOp : LogicOp → PackedOp
  | .and => .pand
  | .andn => .pandn
  | .or => .por
  | .xor => .pxor

def PackedUnaryOp.apply (a : Bits n) : PackedUnaryOp → Bits n
  | .pabs => negateIf (Bits.msb a) a
  | .vplzcnt => Bits.ofNat n (leadingZeros a)
  | .vpopcnt => Bits.ofNat n (Bits.onePositions a).length
  | .vbitrev => reverseLanes 1 a

def PairwiseOp.op : PairwiseOp → PackedOp
  | .phaddw | .phaddd => .padd
  | .phsubw | .phsubd => .psub
  | .phaddsw => .padds .signed
  | .phsubsw => .psubs .signed

/-- `f` on each pair of neighbouring lanes of `a`, then of `b`. -/
def pairwise (w : Nat) (f : Bits w → Bits w → Bits w) (a b : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => f (Bits.lane (b ++ a) w (2 * i)) (Bits.lane (b ++ a) w (2 * i + 1))

def sumLanes (w : Nat) (f : Bits w → Bits w → Int) (a b : Bits n) : Int :=
  (List.range (n / w)).foldl (fun total i => total + f (a.lane w i) (b.lane w i)) (Int.ofNat 0)

def dotProduct (w : Nat) (left right : Sign) (a b : Bits n) : Int :=
  sumLanes w (fun x y => left.toInt x * right.toInt y) a b

/-- The sum of the absolute differences of unsigned bytes. -/
def byteDistance (w : Nat) (a b : Bits n) : Bits w :=
  Bits.ofInt w (sumLanes 8 (fun x y => Int.ofNat (max x.toNat y.toNat - min x.toNat y.toNat)) a b)

def PmaddOp.apply (a b : Bits n) : PmaddOp → Bits n
  | .pmaddwd => Bits.ofInt n (dotProduct 16 .signed .signed a b)
  | .pmaddubsw => saturateSigned n (dotProduct 8 .unsigned .signed a b)

/-- The 128-bit block numbered `block`. MPSADBW has three control bits for even blocks and three
for odd ones. -/
def SlidingSumOp.apply (control : Bits 8) (block : Nat) (a b : Bits 128) : SlidingSumOp → Bits 128
  | .mpsadbw =>
    let select := control.slice (3 * (block % 2)) 3
    let fixed := b.lane 32 (select.field 0 2)
    Bits.ofLanes 128 16 fun i => byteDistance 16 (a.slice (32 * select.field 2 1 + 8 * i) 32) fixed
  | .vdbpsadbw =>
    let shuffled := Bits.ofLanes 128 32 fun i => b.lane 32 (control.field (2 * i) 2)
    Bits.ofLanes 128 16 fun i =>
      byteDistance 16 (a.lane 32 (i / 2)) (shuffled.slice (64 * (i / 4) + 8 * (i % 4)) 32)

/-- A product is unsigned only if both factors are. -/
def Sign.times : Sign → Sign → Sign
  | .unsigned, right => right
  | .signed, _ => .signed

def Overflow.add (sign : Sign) (a : Bits n) (v : Int) : Overflow → Bits n
  | .wrap => a + Bits.ofInt n v
  | .saturate => sign.saturate n (sign.toInt a + v)

def product52 (a b : Bits 64) : Bits 104 := Sign.unsigned.product (Bits.zext 52 a) (Bits.zext 52 b)

def BitSum.apply (a b : Bits n) : BitSum → Bits n
  | .or => a ||| b
  | .xor => a ^^^ b

/-- Rows are 16-bit lanes. The set bits of a left row pick the right rows to add. -/
def BitSum.multiplyAdd (sum : BitSum) (old left right : Bits 256) : Bits 256 :=
  zipLanes 16 (fun row picks =>
    (Bits.onePositions picks).foldl (fun total k => sum.apply total (right.lane 16 k)) row) old left

/-- The smallest unsigned word, then the first position that holds it. -/
def minimumWord (x : Bits 128) : Bits 128 :=
  let better := fun best i => if Bits.ult (x.lane 16 i) (x.lane 16 best) then i else best
  let best := (List.range 8).foldl better 0
  Bits.ofList 128 [x.lane 16 best, Bits.ofNat 16 best]

def shiftLanes (shift : PlainShift) (lane : Size) (x count : Bits n) : Bits n :=
  mapLanes lane.bits (fun a => shift.op.apply a (count.field 0 64)) x

def MaskOp.apply (a b : Bits n) : MaskOp → Bits n
  | .kadd => a + b
  | .kand => a &&& b
  | .kandn => ~~~a &&& b
  | .kor => a ||| b
  | .kxnor => ~~~(a ^^^ b)
  | .kxor => a ^^^ b

def IntPredicate.holds (a b : Bits n) : IntPredicate → Bool
  | .equal => a == b
  | .notEqual => a != b
  | .less => Bits.slt a b
  | .lessOrEqual => Bits.sle a b
  | .greater => Bits.slt b a
  | .greaterOrEqual => Bits.sle b a
  | .below => Bits.ult a b
  | .belowOrEqual => Bits.ule a b
  | .above => Bits.ult b a
  | .aboveOrEqual => Bits.ule b a
  | .never => false
  | .always => true
  | .overlap => a &&& b != 0#n
  | .disjoint => a &&& b == 0#n

def filled (w : Nat) (b : Bool) : Bits w := if b then Bits.allOnes w else 0#w

/-- Bit `i` is `bit i` for `i` below `count`, and zero above. -/
def gatherBits (m count : Nat) (bit : Nat → Bool) : Bits m :=
  Bits.ofFlags m ((List.range count).map fun i => (i, bit i))

/-- The top bit of each lane. -/
def signBits (w : Nat) (x : Bits n) : Bits 64 :=
  gatherBits 64 (n / w) fun i => Bits.msb (x.lane w i)

/-- Each lane lists the lower lanes equal to it. -/
def conflicts (w : Nat) (x : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => gatherBits w i fun j => x.lane w j == x.lane w i

/-- The lanes of `x` that equal some lane of `y`. -/
def occursIn (w : Nat) (x y : Bits n) : Bits 64 :=
  gatherBits 64 (n / w) fun i => (List.range (n / w)).any fun j => x.lane w i == y.lane w j

end X86.Insn
