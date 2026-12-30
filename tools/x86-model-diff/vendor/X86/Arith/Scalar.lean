-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Lanes
public import X86.Syntax.General

/-! Results, flags and conditions of integer operations. -/

@[expose] public section
namespace X86.Insn
variable {n : Nat}

def AluOp.apply (a b : Bits n) : AluOp → Bits n
  | .add => a + b
  | .sub => a - b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b

def CarryOp.apply (carry : Bool) (a b : Bits n) : CarryOp → Bits n
  | .adc => a + b + Bits.ofBool n carry
  | .sbb => a - b - Bits.ofBool n carry

def UnaryOp.apply (a : Bits n) : UnaryOp → Bits n
  | .inc => a + 1#n
  | .dec => a - 1#n
  | .neg => -a

def Adjusted.apply (a correction : Bits n) : Adjusted → Bits n
  | .sum => a + correction
  | .difference => a - correction

/-- How many low bits of a shift count are used. -/
def countBits : Size → Nat
  | .b64 => 6
  | _ => 5

def ShiftOp.apply (a : Bits n) (k : Nat) : ShiftOp → Bits n
  | .shl => a <<< min k n
  | .shr => a >>> k
  | .sar => Bits.sshiftRight a k
  | .rol => (a <<< (k % n)) ||| (a >>> (n - k % n))
  | .ror => (a >>> (k % n)) ||| (a <<< (n - k % n))

def PlainShift.op : PlainShift → ShiftOp
  | .shl => .shl
  | .shr => .shr
  | .sar => .sar

def ShiftOp.carry (a x : Bits n) (k : Nat) : ShiftOp → Bool
  | .shl => k ≤ᵇ n && a.bit (n - k)
  | .shr => a.bit (k - 1)
  | .sar => a.bit (min (k - 1) (n - 1))
  | .rol => x.bit 0
  | .ror => Bits.msb x

def Direction.pick {α : Type} (left right : α) : Direction → α
  | .left => left
  | .right => right

def Sign.pick {α : Type} (unsigned signed : α) : Sign → α
  | .unsigned => unsigned
  | .signed => signed

def Half.pick {α : Type} (low high : α) : Half → α
  | .low => low
  | .high => high

def Adjusted.pick {α : Type} (sum difference : α) : Adjusted → α
  | .sum => sum
  | .difference => difference

/-- The carry rotates as the top bit of a wider word. -/
def Direction.rotateWithCarry (carry : Bool) (a : Bits n) (k : Nat) : Direction → Bits (1 + n)
  | .left => ShiftOp.rol.apply (Bits.ofBool 1 carry ++ a) k
  | .right => ShiftOp.ror.apply (Bits.ofBool 1 carry ++ a) k

/-- Shift `a` by `k ≤ n`, filling from `b`. -/
def Direction.shiftIn (a b : Bits n) (k : Nat) : Direction → Bits n
  | .left => Bits.slice (a ++ b) (n - k) n
  | .right => Bits.slice (b ++ a) k n

def Direction.lastOut (a : Bits n) (k : Nat) : Direction → Bool
  | .left => a.bit (n - k)
  | .right => a.bit (k - 1)

def Sign.extend (m : Nat) (x : Bits n) : Sign → Bits m
  | .unsigned => Bits.zext m x
  | .signed => Bits.sext m x

def Sign.toInt (x : Bits n) : Sign → Int
  | .unsigned => Int.ofNat x.toNat
  | .signed => x.toInt

def Sign.negative (x : Bits n) : Sign → Bool
  | .unsigned => false
  | .signed => Bits.msb x

/-- `x` does not fit in `m` bits. -/
def Sign.overflows (sign : Sign) (m : Nat) (x : Bits n) : Bool := sign.extend n (Bits.zext m x) != x

def Sign.product (sign : Sign) (a b : Bits n) : Bits (2 * n) :=
  sign.extend (2 * n) a * sign.extend (2 * n) b

def negateIf (b : Bool) (x : Bits n) : Bits n := if b then -x else x

def Sign.magnitude (sign : Sign) (m : Nat) (x : Bits n) : Bits m :=
  negateIf (sign.negative x) (sign.extend m x)

/-- PF is the even parity of bits 0 to 7. -/
def resultFlags (x : Bits n) (f : Flags) : Flags :=
  { f with
    zf := x == 0#n
    sf := Bits.msb x
    pf := ((List.range 8).filter (Bits.bit x)).length % 2 == 0 }

/-- Flags after `x = a + b`, with or without a carry in. -/
def addFlags (a b x : Bits n) (f : Flags) : Flags :=
  { resultFlags x f with
    cf := Bits.msb ((a &&& b) ||| ((a ||| b) &&& ~~~x))
    af := Bits.bit (a ^^^ b ^^^ x) 4
    of := Bits.msb ((a ^^^ x) &&& (b ^^^ x)) }

/-- Flags after `x = a - b`, with or without a borrow in. -/
def subFlags (a b x : Bits n) (f : Flags) : Flags :=
  { resultFlags x f with
    cf := Bits.msb ((~~~a &&& b) ||| ((~~~a ||| b) &&& x))
    af := Bits.bit (a ^^^ b ^^^ x) 4
    of := Bits.msb ((a ^^^ b) &&& (a ^^^ x)) }

abbrev compareFlags (a b : Bits n) : Flags → Flags := subFlags a b (a - b)

def CarryOp.flags (a b x : Bits n) (f : Flags) : CarryOp → Flags
  | .adc => addFlags a b x f
  | .sbb => subFlags a b x f

def AdxOp.read (f : Flags) : AdxOp → Bool
  | .adcx => f.cf
  | .adox => f.of

def AdxOp.flag : AdxOp → Flag
  | .adcx => .cf
  | .adox => .of

def UnaryOp.flags (a x : Bits n) (f : Flags) : UnaryOp → Flags
  | .inc => { addFlags a 1#n x f with cf := f.cf }
  | .dec => { subFlags a 1#n x f with cf := f.cf }
  | .neg => subFlags 0#n a x f

def Cond.holds (f : Flags) : Cond → Bool
  | .overflow => f.of
  | .noOverflow => !f.of
  | .below => f.cf
  | .aboveOrEqual => !f.cf
  | .equal => f.zf
  | .notEqual => !f.zf
  | .belowOrEqual => f.cf || f.zf
  | .above => !(f.cf || f.zf)
  | .negative => f.sf
  | .nonNegative => !f.sf
  | .parityEven => f.pf
  | .parityOdd => !f.pf
  | .less => f.sf != f.of
  | .greaterOrEqual => f.sf == f.of
  | .lessOrEqual => f.zf || f.sf != f.of
  | .greater => !f.zf && f.sf == f.of

def SourceCond.holds (f : Flags) : SourceCond → Bool
  | .always => true
  | .never => false
  | .cond c => c.holds f

def LoopOp.continues (f : Flags) : LoopOp → Bool
  | .loop => true
  | .loope => f.zf
  | .loopne => !f.zf

/-- How many bits come before the first set bit, counting from this end. -/
def Half.zeros (x : Bits n) : Half → Nat
  | .low => trailingZeros x
  | .high => leadingZeros x

def BlsOp.apply (x : Bits n) : BlsOp → Bits n
  | .blsi => x &&& -x
  | .blsmsk => x ^^^ (x - 1#n)
  | .blsr => x &&& (x - 1#n)

def BlsOp.carry (x : Bits n) : BlsOp → Bool
  | .blsi => x != 0#n
  | .blsmsk | .blsr => x == 0#n

def lowBits (x : Bits n) (count : Nat) : Bits n := Bits.zext n (Bits.zext count x)

def BtOp.apply (a : Bits n) (k : Nat) : BtOp → Bits n
  | .bts => a.setBit k true
  | .btr => a.setBit k false
  | .btc => a.setBit k (!a.bit k)

def Half.firstSet (x : Bits n) : Half → Nat
  | .low => trailingZeros x
  | .high => Nat.log2 x.toNat

end X86.Insn
