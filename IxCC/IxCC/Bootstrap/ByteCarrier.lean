/-!
# Proof-free structural byte carrier for Kernel-Only Rung-0 Bootstrap (`B₀`)

Provides 100% Peano-free, proof-field-free, `Nat`/`BitVec`/`Fin.isLt`-free
data structures for pure Lean kernel (`Eq.refl`) and `IxCK` definitional
reduction:

* `Bit` (2 constructors), `Oct` (8 constructors), `Nib` (16 constructors)
* `SByte`, `Word16`, `Word32`, `Word64` (little-endian structural records)
* `ByteList` and `DList` (difference-list $O(1)$ byte concatenation, zero
  quadratic `List.append` / `ByteArray.append` blowup)
* `Trie8` (exact depth-8 binary radix trie indexed by `SByte`: 8 ι-steps per
  insert/lookup, zero `USize`, zero `HashMap`, zero `List.set`)
* Structural two's-complement 32-bit addition/subtraction (`Word32.add`,
  `Word32.sub`, `Word32.addNib`) with zero `Nat.div`/`Nat.mod`/`Int32`.

Every computational function in this module spells out all constructors
explicitly (zero wildcard `_ =>` arms) so Lean 4's pattern-matcher compiler
emits zero classical axioms (`∅`) and minimal `.ixe` closures.

The `Nat`/`UInt8`/`ByteArray` conversion functions and algebraic bridge
theorems live in the specification section at the bottom and are never reduced
inside Rung-0 `Eq.refl` proofs.
-/

namespace IxCC.Bootstrap

/-! ## Core Proof-Free Inductive Carriers -/

/-- Two-valued structural bit (carry, REX flag, radix-trie direction). -/
inductive Bit where
  | o
  | i
  deriving DecidableEq, Repr, Inhabited

/-- Three-bit octal field (ModRM `reg`/`rm`, SIB `index`/`base`). -/
inductive Oct where
  | o0 | o1 | o2 | o3 | o4 | o5 | o6 | o7
  deriving DecidableEq, Repr, Inhabited

/-- Two-bit field (ModRM `mod`, SIB `scale`). -/
inductive Pair2 where
  | p0 | p1 | p2 | p3
  deriving DecidableEq, Repr, Inhabited

/-- 16-constructor hexadecimal nibble (`0x0..0xF`). -/
inductive Nib where
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7
  | x8 | x9 | xA | xB | xC | xD | xE | xF
  deriving DecidableEq, Repr, Inhabited

/-- Proof-free byte (`hi * 16 + lo`), carrying zero `Fin.isLt` proof fields. -/
structure SByte where
  hi : Nib
  lo : Nib
  deriving DecidableEq, Repr, Inhabited

/-- Little-endian 16-bit word (`b0` is LSB, `b1` is MSB). -/
structure Word16 where
  b0 : SByte
  b1 : SByte
  deriving DecidableEq, Repr, Inhabited

/-- Little-endian 32-bit word (`b0` is LSB, `b3` is MSB). -/
structure Word32 where
  b0 : SByte
  b1 : SByte
  b2 : SByte
  b3 : SByte
  deriving DecidableEq, Repr, Inhabited

/-- Little-endian 64-bit word (`lo` is low 32 bits, `hi` is high 32 bits). -/
structure Word64 where
  lo : Word32
  hi : Word32
  deriving DecidableEq, Repr, Inhabited

/-- Proof-free byte list (avoids `List UInt8` `Fin.isLt` terms and `Array` wrapping). -/
inductive ByteList where
  | nil : ByteList
  | cons (head : SByte) (tail : ByteList) : ByteList
  deriving DecidableEq, Repr, Inhabited

/-- Difference list over `ByteList` for $O(1)$ concatenation in kernel reduction. -/
abbrev DList := ByteList → ByteList

/-! ## Explicit Zero-Wildcard Bit & Nibble Operations -/

namespace Bit

def not : Bit → Bit
  | .o => .i
  | .i => .o

def and : Bit → Bit → Bit
  | .o, .o => .o
  | .o, .i => .o
  | .i, .o => .o
  | .i, .i => .i

def or : Bit → Bit → Bit
  | .o, .o => .o
  | .o, .i => .i
  | .i, .o => .i
  | .i, .i => .i

def xor : Bit → Bit → Bit
  | .o, .o => .o
  | .o, .i => .i
  | .i, .o => .i
  | .i, .i => .o

/-- Full 1-bit adder returning `(sum, carryOut)`. -/
def fullAdd : Bit → Bit → Bit → Bit × Bit
  | .o, .o, .o => (.o, .o)
  | .o, .o, .i => (.i, .o)
  | .o, .i, .o => (.i, .o)
  | .o, .i, .i => (.o, .i)
  | .i, .o, .o => (.i, .o)
  | .i, .o, .i => (.o, .i)
  | .i, .i, .o => (.o, .i)
  | .i, .i, .i => (.i, .i)

def beq : Bit → Bit → Bool
  | .o, .o => true
  | .o, .i => false
  | .i, .o => false
  | .i, .i => true

end Bit

namespace Nib

def not : Nib → Nib
  | .x0 => .xF | .x1 => .xE | .x2 => .xD | .x3 => .xC
  | .x4 => .xB | .x5 => .xA | .x6 => .x9 | .x7 => .x8
  | .x8 => .x7 | .x9 => .x6 | .xA => .x5 | .xB => .x4
  | .xC => .x3 | .xD => .x2 | .xE => .x1 | .xF => .x0

/-- Bit decomposition `(b3, b2, b1, b0)` from MSB to LSB. -/
def toBits : Nib → Bit × Bit × Bit × Bit
  | .x0 => (.o, .o, .o, .o)
  | .x1 => (.o, .o, .o, .i)
  | .x2 => (.o, .o, .i, .o)
  | .x3 => (.o, .o, .i, .i)
  | .x4 => (.o, .i, .o, .o)
  | .x5 => (.o, .i, .o, .i)
  | .x6 => (.o, .i, .i, .o)
  | .x7 => (.o, .i, .i, .i)
  | .x8 => (.i, .o, .o, .o)
  | .x9 => (.i, .o, .o, .i)
  | .xA => (.i, .o, .i, .o)
  | .xB => (.i, .o, .i, .i)
  | .xC => (.i, .i, .o, .o)
  | .xD => (.i, .i, .o, .i)
  | .xE => (.i, .i, .i, .o)
  | .xF => (.i, .i, .i, .i)

/-- Reconstruct a `Nib` from bits `(b3, b2, b1, b0)` (MSB to LSB). -/
def ofBits : Bit → Bit → Bit → Bit → Nib
  | .o, .o, .o, .o => .x0
  | .o, .o, .o, .i => .x1
  | .o, .o, .i, .o => .x2
  | .o, .o, .i, .i => .x3
  | .o, .i, .o, .o => .x4
  | .o, .i, .o, .i => .x5
  | .o, .i, .i, .o => .x6
  | .o, .i, .i, .i => .x7
  | .i, .o, .o, .o => .x8
  | .i, .o, .o, .i => .x9
  | .i, .o, .i, .o => .xA
  | .i, .o, .i, .i => .xB
  | .i, .i, .o, .o => .xC
  | .i, .i, .o, .i => .xD
  | .i, .i, .i, .o => .xE
  | .i, .i, .i, .i => .xF

private def add0_0 : Nib → Nib × Bit
  | .x0 => (.x0,.o) | .x1 => (.x1,.o) | .x2 => (.x2,.o) | .x3 => (.x3,.o)
  | .x4 => (.x4,.o) | .x5 => (.x5,.o) | .x6 => (.x6,.o) | .x7 => (.x7,.o)
  | .x8 => (.x8,.o) | .x9 => (.x9,.o) | .xA => (.xA,.o) | .xB => (.xB,.o)
  | .xC => (.xC,.o) | .xD => (.xD,.o) | .xE => (.xE,.o) | .xF => (.xF,.o)
private def add0_1 : Nib → Nib × Bit
  | .x0 => (.x1,.o) | .x1 => (.x2,.o) | .x2 => (.x3,.o) | .x3 => (.x4,.o)
  | .x4 => (.x5,.o) | .x5 => (.x6,.o) | .x6 => (.x7,.o) | .x7 => (.x8,.o)
  | .x8 => (.x9,.o) | .x9 => (.xA,.o) | .xA => (.xB,.o) | .xB => (.xC,.o)
  | .xC => (.xD,.o) | .xD => (.xE,.o) | .xE => (.xF,.o) | .xF => (.x0,.i)
private def add0_2 : Nib → Nib × Bit
  | .x0 => (.x2,.o) | .x1 => (.x3,.o) | .x2 => (.x4,.o) | .x3 => (.x5,.o)
  | .x4 => (.x6,.o) | .x5 => (.x7,.o) | .x6 => (.x8,.o) | .x7 => (.x9,.o)
  | .x8 => (.xA,.o) | .x9 => (.xB,.o) | .xA => (.xC,.o) | .xB => (.xD,.o)
  | .xC => (.xE,.o) | .xD => (.xF,.o) | .xE => (.x0,.i) | .xF => (.x1,.i)
private def add0_3 : Nib → Nib × Bit
  | .x0 => (.x3,.o) | .x1 => (.x4,.o) | .x2 => (.x5,.o) | .x3 => (.x6,.o)
  | .x4 => (.x7,.o) | .x5 => (.x8,.o) | .x6 => (.x9,.o) | .x7 => (.xA,.o)
  | .x8 => (.xB,.o) | .x9 => (.xC,.o) | .xA => (.xD,.o) | .xB => (.xE,.o)
  | .xC => (.xF,.o) | .xD => (.x0,.i) | .xE => (.x1,.i) | .xF => (.x2,.i)
private def add0_4 : Nib → Nib × Bit
  | .x0 => (.x4,.o) | .x1 => (.x5,.o) | .x2 => (.x6,.o) | .x3 => (.x7,.o)
  | .x4 => (.x8,.o) | .x5 => (.x9,.o) | .x6 => (.xA,.o) | .x7 => (.xB,.o)
  | .x8 => (.xC,.o) | .x9 => (.xD,.o) | .xA => (.xE,.o) | .xB => (.xF,.o)
  | .xC => (.x0,.i) | .xD => (.x1,.i) | .xE => (.x2,.i) | .xF => (.x3,.i)
private def add0_5 : Nib → Nib × Bit
  | .x0 => (.x5,.o) | .x1 => (.x6,.o) | .x2 => (.x7,.o) | .x3 => (.x8,.o)
  | .x4 => (.x9,.o) | .x5 => (.xA,.o) | .x6 => (.xB,.o) | .x7 => (.xC,.o)
  | .x8 => (.xD,.o) | .x9 => (.xE,.o) | .xA => (.xF,.o) | .xB => (.x0,.i)
  | .xC => (.x1,.i) | .xD => (.x2,.i) | .xE => (.x3,.i) | .xF => (.x4,.i)
private def add0_6 : Nib → Nib × Bit
  | .x0 => (.x6,.o) | .x1 => (.x7,.o) | .x2 => (.x8,.o) | .x3 => (.x9,.o)
  | .x4 => (.xA,.o) | .x5 => (.xB,.o) | .x6 => (.xC,.o) | .x7 => (.xD,.o)
  | .x8 => (.xE,.o) | .x9 => (.xF,.o) | .xA => (.x0,.i) | .xB => (.x1,.i)
  | .xC => (.x2,.i) | .xD => (.x3,.i) | .xE => (.x4,.i) | .xF => (.x5,.i)
private def add0_7 : Nib → Nib × Bit
  | .x0 => (.x7,.o) | .x1 => (.x8,.o) | .x2 => (.x9,.o) | .x3 => (.xA,.o)
  | .x4 => (.xB,.o) | .x5 => (.xC,.o) | .x6 => (.xD,.o) | .x7 => (.xE,.o)
  | .x8 => (.xF,.o) | .x9 => (.x0,.i) | .xA => (.x1,.i) | .xB => (.x2,.i)
  | .xC => (.x3,.i) | .xD => (.x4,.i) | .xE => (.x5,.i) | .xF => (.x6,.i)
private def add0_8 : Nib → Nib × Bit
  | .x0 => (.x8,.o) | .x1 => (.x9,.o) | .x2 => (.xA,.o) | .x3 => (.xB,.o)
  | .x4 => (.xC,.o) | .x5 => (.xD,.o) | .x6 => (.xE,.o) | .x7 => (.xF,.o)
  | .x8 => (.x0,.i) | .x9 => (.x1,.i) | .xA => (.x2,.i) | .xB => (.x3,.i)
  | .xC => (.x4,.i) | .xD => (.x5,.i) | .xE => (.x6,.i) | .xF => (.x7,.i)
private def add0_9 : Nib → Nib × Bit
  | .x0 => (.x9,.o) | .x1 => (.xA,.o) | .x2 => (.xB,.o) | .x3 => (.xC,.o)
  | .x4 => (.xD,.o) | .x5 => (.xE,.o) | .x6 => (.xF,.o) | .x7 => (.x0,.i)
  | .x8 => (.x1,.i) | .x9 => (.x2,.i) | .xA => (.x3,.i) | .xB => (.x4,.i)
  | .xC => (.x5,.i) | .xD => (.x6,.i) | .xE => (.x7,.i) | .xF => (.x8,.i)
private def add0_A : Nib → Nib × Bit
  | .x0 => (.xA,.o) | .x1 => (.xB,.o) | .x2 => (.xC,.o) | .x3 => (.xD,.o)
  | .x4 => (.xE,.o) | .x5 => (.xF,.o) | .x6 => (.x0,.i) | .x7 => (.x1,.i)
  | .x8 => (.x2,.i) | .x9 => (.x3,.i) | .xA => (.x4,.i) | .xB => (.x5,.i)
  | .xC => (.x6,.i) | .xD => (.x7,.i) | .xE => (.x8,.i) | .xF => (.x9,.i)
private def add0_B : Nib → Nib × Bit
  | .x0 => (.xB,.o) | .x1 => (.xC,.o) | .x2 => (.xD,.o) | .x3 => (.xE,.o)
  | .x4 => (.xF,.o) | .x5 => (.x0,.i) | .x6 => (.x1,.i) | .x7 => (.x2,.i)
  | .x8 => (.x3,.i) | .x9 => (.x4,.i) | .xA => (.x5,.i) | .xB => (.x6,.i)
  | .xC => (.x7,.i) | .xD => (.x8,.i) | .xE => (.x9,.i) | .xF => (.xA,.i)
private def add0_C : Nib → Nib × Bit
  | .x0 => (.xC,.o) | .x1 => (.xD,.o) | .x2 => (.xE,.o) | .x3 => (.xF,.o)
  | .x4 => (.x0,.i) | .x5 => (.x1,.i) | .x6 => (.x2,.i) | .x7 => (.x3,.i)
  | .x8 => (.x4,.i) | .x9 => (.x5,.i) | .xA => (.x6,.i) | .xB => (.x7,.i)
  | .xC => (.x8,.i) | .xD => (.x9,.i) | .xE => (.xA,.i) | .xF => (.xB,.i)
private def add0_D : Nib → Nib × Bit
  | .x0 => (.xD,.o) | .x1 => (.xE,.o) | .x2 => (.xF,.o) | .x3 => (.x0,.i)
  | .x4 => (.x1,.i) | .x5 => (.x2,.i) | .x6 => (.x3,.i) | .x7 => (.x4,.i)
  | .x8 => (.x5,.i) | .x9 => (.x6,.i) | .xA => (.x7,.i) | .xB => (.x8,.i)
  | .xC => (.x9,.i) | .xD => (.xA,.i) | .xE => (.xB,.i) | .xF => (.xC,.i)
private def add0_E : Nib → Nib × Bit
  | .x0 => (.xE,.o) | .x1 => (.xF,.o) | .x2 => (.x0,.i) | .x3 => (.x1,.i)
  | .x4 => (.x2,.i) | .x5 => (.x3,.i) | .x6 => (.x4,.i) | .x7 => (.x5,.i)
  | .x8 => (.x6,.i) | .x9 => (.x7,.i) | .xA => (.x8,.i) | .xB => (.x9,.i)
  | .xC => (.xA,.i) | .xD => (.xB,.i) | .xE => (.xC,.i) | .xF => (.xD,.i)
private def add0_F : Nib → Nib × Bit
  | .x0 => (.xF,.o) | .x1 => (.x0,.i) | .x2 => (.x1,.i) | .x3 => (.x2,.i)
  | .x4 => (.x3,.i) | .x5 => (.x4,.i) | .x6 => (.x5,.i) | .x7 => (.x6,.i)
  | .x8 => (.x7,.i) | .x9 => (.x8,.i) | .xA => (.x9,.i) | .xB => (.xA,.i)
  | .xC => (.xB,.i) | .xD => (.xC,.i) | .xE => (.xD,.i) | .xF => (.xE,.i)

/-- Factored 16-branch 4-bit addition (`cin = .o`): unfolds only 16 arms per dispatch (16× smaller AST). -/
def add0 (a b : Nib) : Nib × Bit :=
  match a with
  | .x0 => add0_0 b | .x1 => add0_1 b | .x2 => add0_2 b | .x3 => add0_3 b
  | .x4 => add0_4 b | .x5 => add0_5 b | .x6 => add0_6 b | .x7 => add0_7 b
  | .x8 => add0_8 b | .x9 => add0_9 b | .xA => add0_A b | .xB => add0_B b
  | .xC => add0_C b | .xD => add0_D b | .xE => add0_E b | .xF => add0_F b

/-- Fast increment by 1 with carry-out (for carry propagation). -/
def incCarry : Nib → Nib × Bit
  | .x0 => (.x1, .o) | .x1 => (.x2, .o) | .x2 => (.x3, .o) | .x3 => (.x4, .o)
  | .x4 => (.x5, .o) | .x5 => (.x6, .o) | .x6 => (.x7, .o) | .x7 => (.x8, .o)
  | .x8 => (.x9, .o) | .x9 => (.xA, .o) | .xA => (.xB, .o) | .xB => (.xC, .o)
  | .xC => (.xD, .o) | .xD => (.xE, .o) | .xE => (.xF, .o) | .xF => (.x0, .i)

/-- Direct 4-bit addition with `cin = .i`. -/
def add1 (a b : Nib) : Nib × Bit :=
  match a.incCarry with
  | (a', .o) => add0 a' b
  | (_,  .i) => (b, .i)

/-- Exact 4-bit addition with carry-in, returning `(sumNib, carryOut)`. -/
def addCarry (a b : Nib) (cin : Bit) : Nib × Bit :=
  match cin with
  | .o => add0 a b
  | .i => add1 a b

def isZero : Nib → Bool
  | .x0 => true
  | .x1 => false | .x2 => false | .x3 => false | .x4 => false
  | .x5 => false | .x6 => false | .x7 => false | .x8 => false
  | .x9 => false | .xA => false | .xB => false | .xC => false
  | .xD => false | .xE => false | .xF => false

/-- Strict CPS force for `Nib` in call-by-name kernel reducers (Lean 4 & `IxCK`),
preventing lazy thunk chains across `measureProg` / `emitProgChecked`. -/
def force {α : Type} (n : Nib) (k : Nib → α) : α :=
  match n with
  | .x0 => k .x0 | .x1 => k .x1 | .x2 => k .x2 | .x3 => k .x3
  | .x4 => k .x4 | .x5 => k .x5 | .x6 => k .x6 | .x7 => k .x7
  | .x8 => k .x8 | .x9 => k .x9 | .xA => k .xA | .xB => k .xB
  | .xC => k .xC | .xD => k .xD | .xE => k .xE | .xF => k .xF

end Nib

namespace Oct

def toBits : Oct → Bit × Bit × Bit
  | .o0 => (.o, .o, .o)
  | .o1 => (.o, .o, .i)
  | .o2 => (.o, .i, .o)
  | .o3 => (.o, .i, .i)
  | .o4 => (.i, .o, .o)
  | .o5 => (.i, .o, .i)
  | .o6 => (.i, .i, .o)
  | .o7 => (.i, .i, .i)

def toNibLo : Oct → Nib
  | .o0 => .x0 | .o1 => .x1 | .o2 => .x2 | .o3 => .x3
  | .o4 => .x4 | .o5 => .x5 | .o6 => .x6 | .o7 => .x7

def toNibHi8 : Oct → Nib
  | .o0 => .x8 | .o1 => .x9 | .o2 => .xA | .o3 => .xB
  | .o4 => .xC | .o5 => .xD | .o6 => .xE | .o7 => .xF

end Oct

namespace Pair2

def toBits : Pair2 → Bit × Bit
  | .p0 => (.o, .o)
  | .p1 => (.o, .i)
  | .p2 => (.i, .o)
  | .p3 => (.i, .i)

end Pair2

namespace SByte

def zero : SByte := ⟨.x0, .x0⟩

def isZero (b : SByte) : Bool :=
  match b.hi.isZero, b.lo.isZero with
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => false

def not (b : SByte) : SByte :=
  match b with | ⟨hi, lo⟩ => ⟨hi.not, lo.not⟩

def addCarry (a b : SByte) (cin : Bit) : SByte × Bit :=
  match a, b with
  | ⟨ah, al⟩, ⟨bh, bl⟩ =>
    match Nib.addCarry al bl cin with
    | (lo, c1) =>
      match Nib.addCarry ah bh c1 with
      | (hi, c2) => (⟨hi, lo⟩, c2)

def incCarry (a : SByte) : SByte × Bit :=
  match a with
  | ⟨ah, al⟩ =>
    match al.incCarry with
    | (lo, .o) => (⟨ah, lo⟩, .o)
    | (lo, .i) =>
      match ah.incCarry with
      | (hi, c2) => (⟨hi, lo⟩, c2)

/-- Add a single nibble `n` (`0..15`) to byte `a`, returning `(sum, carryOut)`. -/
def addNibCarry (a : SByte) (n : Nib) : SByte × Bit :=
  match a with
  | ⟨ah, al⟩ =>
    match Nib.add0 al n with
    | (lo, .o) => (⟨ah, lo⟩, .o)
    | (lo, .i) =>
      match ah.incCarry with
      | (hi, c2) => (⟨hi, lo⟩, c2)

/-- Assemble an x86-64 REX prefix byte (`0x40 | w<<3 | r<<2 | x<<1 | b`). -/
def rex (w r x b : Bit) : SByte :=
  ⟨.x4, Nib.ofBits w r x b⟩

/-- Assemble an x86-64 ModRM or SIB byte (`(hi2 << 6) | (mid3 << 3) | lo3`). -/
def modRM (mode : Pair2) (reg rm : Oct) : SByte :=
  match mode.toBits with
  | (m1, m0) =>
    match reg.toBits with
    | (r2, r1, r0) =>
      match rm.toBits with
      | (b2, b1, b0) => ⟨Nib.ofBits m1 m0 r2 r1, Nib.ofBits r0 b2 b1 b0⟩

/-- Opcode byte `baseHi || (baseLo + low3)` for `0x50+r`, `0x58+r`, `0xB8+r`. -/
def ofHiOctLo (hi : Nib) (rm : Oct) : SByte := ⟨hi, rm.toNibLo⟩

/-- Opcode byte `baseHi || (8 + low3)` for `0x58+r`, `0xB8+r`. -/
def ofHiOctHi8 (hi : Nib) (rm : Oct) : SByte := ⟨hi, rm.toNibHi8⟩

def force {α : Type} (b : SByte) (k : SByte → α) : α :=
  match b with
  | ⟨h, l⟩ => Nib.force h fun hi => Nib.force l fun lo => k ⟨hi, lo⟩

end SByte

namespace Word16

def zero : Word16 := ⟨SByte.zero, SByte.zero⟩

def ofSByte (b : SByte) : Word16 := ⟨b, SByte.zero⟩

end Word16

namespace Word32

def zero : Word32 := ⟨SByte.zero, SByte.zero, SByte.zero, SByte.zero⟩

def ofSByte (b : SByte) : Word32 := ⟨b, SByte.zero, SByte.zero, SByte.zero⟩

def not (w : Word32) : Word32 :=
  match w with | ⟨b0, b1, b2, b3⟩ => ⟨b0.not, b1.not, b2.not, b3.not⟩

def addCarry (a b : Word32) (cin : Bit) : Word32 :=
  match a, b with
  | ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩ =>
    match SByte.addCarry a0 b0 cin with
    | (r0, c1) =>
      match SByte.addCarry a1 b1 c1 with
      | (r1, c2) =>
        match SByte.addCarry a2 b2 c2 with
        | (r2, c3) =>
          match SByte.addCarry a3 b3 c3 with
          | (r3, _) => ⟨r0, r1, r2, r3⟩

/-- Wrapping 32-bit addition (`(a + b) mod 2^32`), 100% Peano-free. -/
def add (a b : Word32) : Word32 := addCarry a b .o

/-- Wrapping 32-bit two's-complement subtraction (`(a - b) mod 2^32`), for x86-64 `rel32`. -/
def sub (a b : Word32) : Word32 := addCarry a b.not .i

/-- Fast short-circuit increment of a `Word32` PC cursor by a single nibble (`0..15`). -/
def addNib (w : Word32) (n : Nib) : Word32 :=
  match w with
  | ⟨b0, b1, b2, b3⟩ =>
    match SByte.addNibCarry b0 n with
    | (r0, .o) => ⟨r0, b1, b2, b3⟩
    | (r0, .i) =>
      match b1.incCarry with
      | (r1, .o) => ⟨r0, r1, b2, b3⟩
      | (r1, .i) =>
        match b2.incCarry with
        | (r2, .o) => ⟨r0, r1, r2, b3⟩
        | (r2, .i) =>
          match b3.incCarry with
          | (r3, _) => ⟨r0, r1, r2, r3⟩

def force {α : Type} (w : Word32) (k : Word32 → α) : α :=
  match w with
  | ⟨b0, b1, b2, b3⟩ =>
    SByte.force b0 fun b0' => SByte.force b1 fun b1' =>
    SByte.force b2 fun b2' => SByte.force b3 fun b3' => k ⟨b0', b1', b2', b3'⟩

end Word32

namespace Word64

def zero : Word64 := ⟨Word32.zero, Word32.zero⟩

def ofWord32 (w : Word32) : Word64 := ⟨w, Word32.zero⟩

def ofSByte (b : SByte) : Word64 := ⟨Word32.ofSByte b, Word32.zero⟩

end Word64

/-! ## Difference-List Byte Emission (`DList`) -/

namespace ByteList

def append : ByteList → ByteList → ByteList
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (append xs ys)

end ByteList

namespace DList

def empty : DList := fun tl => tl

def push (b : SByte) : DList := fun tl => .cons b tl

def push2 (b0 b1 : SByte) : DList := fun tl => .cons b0 (.cons b1 tl)

def push3 (b0 b1 b2 : SByte) : DList := fun tl => .cons b0 (.cons b1 (.cons b2 tl))

def push4 (b0 b1 b2 b3 : SByte) : DList := fun tl =>
  .cons b0 (.cons b1 (.cons b2 (.cons b3 tl)))

def pushW16 (w : Word16) : DList :=
  match w with | ⟨b0, b1⟩ => push2 b0 b1

def pushW32 (w : Word32) : DList :=
  match w with | ⟨b0, b1, b2, b3⟩ => push4 b0 b1 b2 b3

def pushW64 (w : Word64) : DList :=
  match w with | ⟨lo, hi⟩ => fun tl => pushW32 lo (pushW32 hi tl)

def append (a b : DList) : DList := fun tl => a (b tl)

def toByteList (d : DList) : ByteList := d .nil

end DList

/-! ## Exact Depth-8 Binary Radix Trie (`Trie8`) -/

/-- Binary radix trie node; `Trie8` uses exact 8-bit paths indexed by `SByte`. -/
inductive Trie (α : Type) where
  | empty : Trie α
  | leaf (val : α) : Trie α
  | node (l r : Trie α) : Trie α
  deriving Repr, Inhabited

namespace Trie8

private def insert1 {α : Type} (b0 : Bit) (v : α) : Trie α → Trie α
  | .empty =>
    match b0 with
    | .o => .node (.leaf v) .empty
    | .i => .node .empty (.leaf v)
  | .leaf _ =>
    match b0 with
    | .o => .node (.leaf v) .empty
    | .i => .node .empty (.leaf v)
  | .node l r =>
    match b0 with
    | .o => .node (.leaf v) r
    | .i => .node l (.leaf v)

private def insertStep {α : Type} (b : Bit) (next : Trie α → Trie α) : Trie α → Trie α
  | .empty =>
    match b with
    | .o => .node (next .empty) .empty
    | .i => .node .empty (next .empty)
  | .leaf _ =>
    match b with
    | .o => .node (next .empty) .empty
    | .i => .node .empty (next .empty)
  | .node l r =>
    match b with
    | .o => .node (next l) r
    | .i => .node l (next r)

/-- Insert `(k, v)` into an exact 8-bit radix trie in 8 ι-steps (zero `Nat`). -/
def insert {α : Type} (t : Trie α) (k : SByte) (v : α) : Trie α :=
  match k with
  | ⟨hi, lo⟩ =>
    match hi.toBits with
    | (h3, h2, h1, h0) =>
      match lo.toBits with
      | (l3, l2, l1, l0) =>
        insertStep h3 (insertStep h2 (insertStep h1 (insertStep h0
          (insertStep l3 (insertStep l2 (insertStep l1 (insert1 l0 v))))))) t

private def lookupStep {α : Type} (b : Bit) : Trie α → Trie α
  | .empty => .empty
  | .leaf _ => .empty
  | .node l r =>
    match b with
    | .o => l
    | .i => r

private def lookupLeaf {α : Type} : Trie α → Option α
  | .empty => none
  | .leaf v => some v
  | .node _ _ => none

/-- Look up key `k : SByte` in an exact 8-bit radix trie in 8 ι-steps (zero `Nat`). -/
def lookup {α : Type} (t : Trie α) (k : SByte) : Option α :=
  match k with
  | ⟨hi, lo⟩ =>
    match hi.toBits with
    | (h3, h2, h1, h0) =>
      match lo.toBits with
      | (l3, l2, l1, l0) =>
        lookupLeaf
          (lookupStep l0 (lookupStep l1 (lookupStep l2 (lookupStep l3
            (lookupStep h0 (lookupStep h1 (lookupStep h2 (lookupStep h3 t))))))))

private def insert1CPS {α β : Type} (b0 : Bit) (v : α) (t : Trie α) (k : Trie α → β) : β :=
  match t with
  | .empty =>
    match b0 with
    | .o => k (.node (.leaf v) .empty)
    | .i => k (.node .empty (.leaf v))
  | .leaf _ =>
    match b0 with
    | .o => k (.node (.leaf v) .empty)
    | .i => k (.node .empty (.leaf v))
  | .node l r =>
    match b0 with
    | .o => k (.node (.leaf v) r)
    | .i => k (.node l (.leaf v))

private def insertStepCPS {α β : Type} (b : Bit)
    (next : Trie α → (Trie α → β) → β) (t : Trie α) (k : Trie α → β) : β :=
  match t with
  | .empty =>
    match b with
    | .o => next .empty fun l' => k (.node l' .empty)
    | .i => next .empty fun r' => k (.node .empty r')
  | .leaf _ =>
    match b with
    | .o => next .empty fun l' => k (.node l' .empty)
    | .i => next .empty fun r' => k (.node .empty r')
  | .node l r =>
    match b with
    | .o => next l fun l' => k (.node l' r)
    | .i => next r fun r' => k (.node l r')

/-- Strict CPS insert into the 8-bit radix trie: forces the exact 8-node path strictly
in `O(1)` stack depth (eliminating `N`-deep lazy `Trie8.insert` thunk chains in call-by-name kernels). -/
def insertCPS {α β : Type} (t : Trie α) (key : SByte) (v : α) (k : Trie α → β) : β :=
  match key with
  | ⟨hi, lo⟩ =>
    match hi.toBits with
    | (h3, h2, h1, h0) =>
      match lo.toBits with
      | (l3, l2, l1, l0) =>
        insertStepCPS h3 (insertStepCPS h2 (insertStepCPS h1 (insertStepCPS h0
          (insertStepCPS l3 (insertStepCPS l2 (insertStepCPS l1 (insert1CPS l0 v))))))) t k

def empty {α : Type} : Trie α := .empty

/-- Strictly force an entire radix trie into constructor normal form (once between Pass 1 and Pass 2). -/
def force {α β : Type} (fv : α → (α → β) → β) : Trie α → (Trie α → β) → β
  | .empty, k => k .empty
  | .leaf v, k => fv v fun v' => k (.leaf v')
  | .node l r, k =>
    force fv l fun l' => force fv r fun r' => k (.node l' r')

end Trie8

/-- Balanced binary tree of byte chunks (`O(log N)` spine depth so pure kernel
`Eq.refl` succeeds under Lean 4's default `maxRecDepth = 512` and inside `IxCK`
with zero `set_option maxRecDepth` overrides). -/
inductive ByteTree : Type where
  | empty : ByteTree
  | leaf (bytes : ByteList) : ByteTree
  | node (left right : ByteTree) : ByteTree
  deriving Repr, DecidableEq

namespace ByteTree

def toDList : ByteTree → DList
  | .empty => DList.empty
  | .leaf bs => fun acc => ByteList.append bs acc
  | .node l r => DList.append l.toDList r.toDList

def toByteList (t : ByteTree) : ByteList := t.toDList .nil

end ByteTree

/-! ## Specification-Domain Bridges & Proved Algebraic Soundness

Nothing below is ever invoked inside `B0Elf.emitStaticElf` or `a1_elf_eq`; these
definitions bridge the proof-free Rung-0 carrier into `Nat`, `UInt8`, `List UInt8`,
and `ByteArray` for formal soundness theorems and host tests.
-/

def Bit.toNat : Bit → Nat
  | .o => 0
  | .i => 1

def Pair2.toNat : Pair2 → Nat
  | .p0 => 0 | .p1 => 1 | .p2 => 2 | .p3 => 3

def Oct.toNat : Oct → Nat
  | .o0 => 0 | .o1 => 1 | .o2 => 2 | .o3 => 3
  | .o4 => 4 | .o5 => 5 | .o6 => 6 | .o7 => 7

def Nib.toNat : Nib → Nat
  | .x0 => 0  | .x1 => 1  | .x2 => 2  | .x3 => 3
  | .x4 => 4  | .x5 => 5  | .x6 => 6  | .x7 => 7
  | .x8 => 8  | .x9 => 9  | .xA => 10 | .xB => 11
  | .xC => 12 | .xD => 13 | .xE => 14 | .xF => 15

def Nib.ofNatMod (n : Nat) : Nib :=
  match n % 16 with
  | 0 => .x0 | 1 => .x1 | 2 => .x2 | 3 => .x3
  | 4 => .x4 | 5 => .x5 | 6 => .x6 | 7 => .x7
  | 8 => .x8 | 9 => .x9 | 10 => .xA | 11 => .xB
  | 12 => .xC | 13 => .xD | 14 => .xE | _ => .xF

def SByte.toNat (b : SByte) : Nat := b.hi.toNat * 16 + b.lo.toNat

def SByte.toUInt8 (b : SByte) : UInt8 := UInt8.ofNat b.toNat

def SByte.ofNat (n : Nat) : SByte := ⟨Nib.ofNatMod (n / 16), Nib.ofNatMod n⟩

def SByte.ofUInt8 (b : UInt8) : SByte := SByte.ofNat b.toNat

def Word16.toNat (w : Word16) : Nat :=
  w.b0.toNat + w.b1.toNat * 256

def Word16.ofNat (n : Nat) : Word16 :=
  ⟨SByte.ofNat n, SByte.ofNat (n / 256)⟩

def Word32.toNat (w : Word32) : Nat :=
  w.b0.toNat + w.b1.toNat * 256 + w.b2.toNat * 65536 + w.b3.toNat * 16777216

def Word32.ofNat (n : Nat) : Word32 :=
  ⟨SByte.ofNat n, SByte.ofNat (n / 256), SByte.ofNat (n / 65536), SByte.ofNat (n / 16777216)⟩

def Word64.toNat (w : Word64) : Nat :=
  w.lo.toNat + w.hi.toNat * 4294967296

def Word64.ofNat (n : Nat) : Word64 :=
  ⟨Word32.ofNat n, Word32.ofNat (n / 4294967296)⟩

def Word64.ofUInt64 (w : UInt64) : Word64 := Word64.ofNat w.toNat

def ByteList.length : ByteList → Nat
  | .nil => 0
  | .cons _ tl => tl.length + 1

def ByteList.toListUInt8 : ByteList → List UInt8
  | .nil => []
  | .cons b tl => b.toUInt8 :: tl.toListUInt8

def ByteList.toByteArray (bs : ByteList) : ByteArray :=
  ByteArray.mk bs.toListUInt8.toArray

def ByteList.ofListUInt8 : List UInt8 → ByteList
  | [] => .nil
  | b :: bs => .cons (SByte.ofUInt8 b) (ofListUInt8 bs)

def ByteList.ofByteArray (ba : ByteArray) : ByteList :=
  ofListUInt8 ba.toList

def ByteTree.length : ByteTree → Nat
  | .empty => 0
  | .leaf bs => bs.length
  | .node l r => l.length + r.length

def ByteTree.toListUInt8 : ByteTree → List UInt8
  | .empty => []
  | .leaf bs => bs.toListUInt8
  | .node l r => l.toListUInt8 ++ r.toListUInt8

def ByteTree.toByteArray (t : ByteTree) : ByteArray :=
  ByteArray.mk t.toListUInt8.toArray

theorem ByteTree.toListUInt8_eq_toByteList (t : ByteTree) :
    t.toListUInt8 = t.toByteList.toListUInt8 := by
  have hgo : ∀ (t : ByteTree) (acc : ByteList),
      (t.toDList acc).toListUInt8 = t.toListUInt8 ++ acc.toListUInt8 := by
    intro t
    induction t with
    | empty => intro acc; rfl
    | leaf bs =>
      intro acc
      simp only [ByteTree.toDList, ByteTree.toListUInt8]
      induction bs with
      | nil => rfl
      | cons b tl ih =>
        simp only [ByteList.append, ByteList.toListUInt8, List.cons_append, ih]
    | node l r ihl ihr =>
      intro acc
      simp only [ByteTree.toDList, DList.append, ByteTree.toListUInt8, ihl, ihr, List.append_assoc]
  simpa [ByteTree.toByteList, ByteList.toListUInt8] using (hgo t .nil).symm

theorem ByteTree.length_eq_toListUInt8 (t : ByteTree) :
    t.length = t.toListUInt8.length := by
  induction t with
  | empty => rfl
  | leaf bs =>
    simp only [ByteTree.length, ByteTree.toListUInt8]
    induction bs with
    | nil => rfl
    | cons _ tl ih => simp [ByteList.length, ByteList.toListUInt8, ih]
  | node l r ihl ihr =>
    simp [ByteTree.length, ByteTree.toListUInt8, ihl, ihr]

/-! ### Algebraic & Data-Structure Soundness Theorems -/

theorem Bit.toNat_lt (b : Bit) : b.toNat < 2 := by
  cases b <;> decide

theorem Bit.fullAdd_toNat (a b c : Bit) :
    (Bit.fullAdd a b c).1.toNat + 2 * (Bit.fullAdd a b c).2.toNat =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

theorem Nib.toNat_lt (n : Nib) : n.toNat < 16 := by
  cases n <;> decide

theorem Nib.force_eq {α : Type} (n : Nib) (k : Nib → α) : Nib.force n k = k n := by
  cases n <;> rfl

theorem SByte.force_eq {α : Type} (b : SByte) (k : SByte → α) : SByte.force b k = k b := by
  rcases b with ⟨h, l⟩; unfold SByte.force; dsimp only; rw [Nib.force_eq, Nib.force_eq]

theorem Word32.force_eq {α : Type} (w : Word32) (k : Word32 → α) : Word32.force w k = k w := by
  rcases w with ⟨b0, b1, b2, b3⟩
  unfold Word32.force
  dsimp only
  rw [SByte.force_eq, SByte.force_eq, SByte.force_eq, SByte.force_eq]

theorem Trie8.force_eq {α β : Type} (fv : α → (α → β) → β)
    (hfv : ∀ x g, fv x g = g x) (t : Trie α) (k : Trie α → β) :
    Trie8.force fv t k = k t := by
  induction t generalizing k with
  | empty => rfl
  | leaf v => simp only [Trie8.force, hfv]
  | node l r ihl ihr => simp only [Trie8.force, ihl, ihr]

private theorem Trie8.insert1CPS_eq {α β : Type} (b0 : Bit) (v : α) (t : Trie α) (k : Trie α → β) :
    insert1CPS b0 v t k = k (insert1 b0 v t) := by
  cases t <;> cases b0 <;> rfl

private theorem Trie8.insertStepCPS_eq {α β : Type} (b : Bit)
    (f : Trie α → Trie α) (fcps : Trie α → (Trie α → β) → β)
    (hf : ∀ t k, fcps t k = k (f t)) (t : Trie α) (k : Trie α → β) :
    insertStepCPS b fcps t k = k (insertStep b f t) := by
  cases t <;> cases b <;> simp only [insertStepCPS, insertStep, hf]

theorem Trie8.insertCPS_eq {α β : Type} (t : Trie α) (key : SByte) (v : α) (k : Trie α → β) :
    Trie8.insertCPS t key v k = k (Trie8.insert t key v) := by
  rcases key with ⟨hi, lo⟩
  unfold Trie8.insertCPS Trie8.insert
  dsimp only
  generalize hi.toBits = hb
  generalize lo.toBits = lb
  rcases hb with ⟨h3, h2, h1, h0⟩
  rcases lb with ⟨l3, l2, l1, l0⟩
  dsimp only
  have s0 : ∀ u (g : Trie α → β), insert1CPS l0 v u g = g (insert1 l0 v u) := insert1CPS_eq l0 v
  have s1 := insertStepCPS_eq l1 _ _ s0
  have s2 := insertStepCPS_eq l2 _ _ s1
  have s3 := insertStepCPS_eq l3 _ _ s2
  have s4 := insertStepCPS_eq h0 _ _ s3
  have s5 := insertStepCPS_eq h1 _ _ s4
  have s6 := insertStepCPS_eq h2 _ _ s5
  exact insertStepCPS_eq h3 _ _ s6 t k

theorem Nib.ofBits_toNat (b3 b2 b1 b0 : Bit) :
    (Nib.ofBits b3 b2 b1 b0).toNat =
      8 * b3.toNat + 4 * b2.toNat + 2 * b1.toNat + b0.toNat := by
  cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> rfl

theorem Nib.toBits_toNat (n : Nib) :
    let (b3, b2, b1, b0) := n.toBits
    8 * b3.toNat + 4 * b2.toNat + 2 * b1.toNat + b0.toNat = n.toNat := by
  cases n <;> rfl

theorem Nib.ofBits_toBits (n : Nib) :
    let (b3, b2, b1, b0) := n.toBits
    Nib.ofBits b3 b2 b1 b0 = n := by
  cases n <;> rfl

theorem Nib.not_toNat (n : Nib) : n.not.toNat + n.toNat = 15 := by
  cases n <;> rfl

theorem Nib.incCarry_toNat (n : Nib) :
    n.incCarry.1.toNat + 16 * n.incCarry.2.toNat = n.toNat + 1 := by
  cases n <;> rfl

theorem Nib.add0_toNat (a b : Nib) :
    (Nib.add0 a b).1.toNat + 16 * (Nib.add0 a b).2.toNat = a.toNat + b.toNat := by
  cases a <;> cases b <;> rfl

theorem Nib.add1_toNat (a b : Nib) :
    (Nib.add1 a b).1.toNat + 16 * (Nib.add1 a b).2.toNat = a.toNat + b.toNat + 1 := by
  unfold Nib.add1
  have hi := Nib.incCarry_toNat a
  cases h : a.incCarry with
  | mk a' c =>
    rw [h] at hi
    cases c with
    | o =>
      have ha := Nib.add0_toNat a' b
      simp only [Bit.toNat] at hi
      change (a'.add0 b).1.toNat + 16 * (a'.add0 b).2.toNat = a.toNat + b.toNat + 1
      omega
    | i =>
      simp only [Bit.toNat] at hi ⊢
      have ha' := a'.toNat_lt
      have hb := b.toNat_lt
      have ha := a.toNat_lt
      omega

theorem Nib.addCarry_toNat (a b : Nib) (cin : Bit) :
    (Nib.addCarry a b cin).1.toNat + 16 * (Nib.addCarry a b cin).2.toNat =
      a.toNat + b.toNat + cin.toNat := by
  cases cin with
  | o => exact Nib.add0_toNat a b
  | i => exact Nib.add1_toNat a b

theorem SByte.toNat_lt (b : SByte) : b.toNat < 256 := by
  have h1 := b.hi.toNat_lt
  have h2 := b.lo.toNat_lt
  unfold SByte.toNat
  omega

theorem SByte.toUInt8_toNat (b : SByte) : b.toUInt8.toNat = b.toNat := by
  unfold SByte.toUInt8
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt b.toNat_lt]

theorem SByte.not_toNat (b : SByte) : b.not.toNat + b.toNat = 255 := by
  rcases b with ⟨hi, lo⟩
  simp only [SByte.not, SByte.toNat]
  have h1 := Nib.not_toNat hi
  have h2 := Nib.not_toNat lo
  omega

private theorem mod_2_32_of_eq (x y c : Nat) (hx : x < 2 ^ 32) (h : x + 2 ^ 32 * c = y) :
    x = y % 2 ^ 32 := by
  rw [← h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem SByte.incCarry_toNat (b : SByte) :
    b.incCarry.1.toNat + 256 * b.incCarry.2.toNat = b.toNat + 1 := by
  rcases b with ⟨hi, lo⟩
  simp only [SByte.incCarry, SByte.toNat]
  have hlo := Nib.incCarry_toNat lo
  have hhi := Nib.incCarry_toNat hi
  cases h : lo.incCarry with
  | mk lo' c1 =>
    rw [h] at hlo
    cases c1 with
    | o => simp only [Bit.toNat] at hlo ⊢; omega
    | i =>
      cases h2 : hi.incCarry with
      | mk hi' c2 =>
        rw [h2] at hhi
        simp only at hlo hhi ⊢
        change lo'.toNat + 16 * 1 = lo.toNat + 1 at hlo
        omega

theorem SByte.addCarry_toNat (a b : SByte) (cin : Bit) :
    (SByte.addCarry a b cin).1.toNat + 256 * (SByte.addCarry a b cin).2.toNat =
      a.toNat + b.toNat + cin.toNat := by
  rcases a with ⟨ah, al⟩
  rcases b with ⟨bh, bl⟩
  simp only [SByte.addCarry, SByte.toNat]
  have hlo := Nib.addCarry_toNat al bl cin
  cases e1 : Nib.addCarry al bl cin with
  | mk rlo c1 =>
    rw [e1] at hlo
    have hhi := Nib.addCarry_toNat ah bh c1
    cases e2 : Nib.addCarry ah bh c1 with
    | mk rhi c2 =>
      rw [e2] at hhi
      simp only at hlo hhi ⊢
      omega

theorem SByte.addNibCarry_toNat (a : SByte) (n : Nib) :
    (SByte.addNibCarry a n).1.toNat + 256 * (SByte.addNibCarry a n).2.toNat =
      a.toNat + n.toNat := by
  rcases a with ⟨ah, al⟩
  simp only [SByte.addNibCarry, SByte.toNat]
  have hlo := Nib.add0_toNat al n
  have hhi := Nib.incCarry_toNat ah
  cases h : Nib.add0 al n with
  | mk lo' c1 =>
    rw [h] at hlo
    cases c1 with
    | o => simp only [Bit.toNat] at hlo ⊢; omega
    | i =>
      cases h2 : ah.incCarry with
      | mk hi' c2 =>
        rw [h2] at hhi
        simp only at hlo hhi ⊢
        change lo'.toNat + 16 * 1 = al.toNat + n.toNat at hlo
        omega

theorem SByte.rex_toNat (w r x b : Bit) :
    (SByte.rex w r x b).toNat =
      0x40 + 8 * w.toNat + 4 * r.toNat + 2 * x.toNat + b.toNat := by
  cases w <;> cases r <;> cases x <;> cases b <;> rfl

theorem SByte.modRM_toNat (mode : Pair2) (reg rm : Oct) :
    (SByte.modRM mode reg rm).toNat =
      64 * mode.toNat + 8 * reg.toNat + rm.toNat := by
  cases mode <;> cases reg <;> cases rm <;> rfl

theorem Word32.toNat_lt (w : Word32) : w.toNat < 2 ^ 32 := by
  unfold Word32.toNat
  have h0 := w.b0.toNat_lt
  have h1 := w.b1.toNat_lt
  have h2 := w.b2.toNat_lt
  have h3 := w.b3.toNat_lt
  omega

theorem Word32.not_toNat (w : Word32) : w.not.toNat + w.toNat = 2 ^ 32 - 1 := by
  rcases w with ⟨b0, b1, b2, b3⟩
  simp only [Word32.not, Word32.toNat]
  have h0 := SByte.not_toNat b0
  have h1 := SByte.not_toNat b1
  have h2 := SByte.not_toNat b2
  have h3 := SByte.not_toNat b3
  omega

theorem Word32.addCarry_toNat (a b : Word32) (cin : Bit) :
    (Word32.addCarry a b cin).toNat = (a.toNat + b.toNat + cin.toNat) % 2 ^ 32 := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  simp only [Word32.addCarry, Word32.toNat]
  have h0 := SByte.addCarry_toNat a0 b0 cin
  cases e0 : SByte.addCarry a0 b0 cin with
  | mk r0 c1 =>
    rw [e0] at h0
    have h1 := SByte.addCarry_toNat a1 b1 c1
    cases e1 : SByte.addCarry a1 b1 c1 with
    | mk r1 c2 =>
      rw [e1] at h1
      have h2 := SByte.addCarry_toNat a2 b2 c2
      cases e2 : SByte.addCarry a2 b2 c2 with
      | mk r2 c3 =>
        rw [e2] at h2
        have h3 := SByte.addCarry_toNat a3 b3 c3
        cases e3 : SByte.addCarry a3 b3 c3 with
        | mk r3 c4 =>
          rw [e3] at h3
          have hr0 := r0.toNat_lt; have hr1 := r1.toNat_lt
          have hr2 := r2.toNat_lt; have hr3 := r3.toNat_lt
          simp only at h0 h1 h2 h3 ⊢
          exact mod_2_32_of_eq _ _ c4.toNat (by omega) (by omega)

theorem Word32.add_toNat (a b : Word32) :
    (Word32.add a b).toNat = (a.toNat + b.toNat) % 2 ^ 32 := by
  have h1 : (Word32.add a b).toNat = (Word32.addCarry a b .o).toNat := rfl
  have h2 := Word32.addCarry_toNat a b .o
  have h3 : a.toNat + b.toNat + Bit.o.toNat = a.toNat + b.toNat := Nat.add_zero _
  exact h1.trans (h2.trans (congrArg (· % 2 ^ 32) h3))

theorem Word32.sub_toNat (a b : Word32) :
    (Word32.sub a b).toNat = (a.toNat + 2 ^ 32 - b.toNat) % 2 ^ 32 := by
  have h := Word32.addCarry_toNat a b.not .i
  have hnot := Word32.not_toNat b
  have hblt := Word32.toNat_lt b
  have heq : a.toNat + b.not.toNat + Bit.i.toNat = a.toNat + 2 ^ 32 - b.toNat := by
    change a.toNat + b.not.toNat + 1 = a.toNat + 2 ^ 32 - b.toNat
    omega
  change (Word32.addCarry a b.not .i).toNat = _
  rw [h, heq]

theorem Word32.addNib_toNat (w : Word32) (n : Nib) :
    (Word32.addNib w n).toNat = (w.toNat + n.toNat) % 2 ^ 32 := by
  rcases w with ⟨b0, b1, b2, b3⟩
  simp only [Word32.addNib, Word32.toNat]
  have h0 := SByte.addNibCarry_toNat b0 n
  have h1 := SByte.incCarry_toNat b1
  have h2 := SByte.incCarry_toNat b2
  have h3 := SByte.incCarry_toNat b3
  have hw1 := b1.toNat_lt; have hw2 := b2.toNat_lt; have hw3 := b3.toNat_lt
  cases e0 : SByte.addNibCarry b0 n with
  | mk r0 c1 =>
    rw [e0] at h0
    have hr0 := r0.toNat_lt
    cases c1 with
    | o =>
      simp only [Bit.toNat] at h0 ⊢
      exact mod_2_32_of_eq _ _ 0 (by omega) (by omega)
    | i =>
      cases e1 : b1.incCarry with
      | mk r1 c2 =>
        rw [e1] at h1
        have hr1 := r1.toNat_lt
        cases c2 with
        | o =>
          simp only [Bit.toNat] at h0 h1 ⊢
          exact mod_2_32_of_eq _ _ 0 (by omega) (by omega)
        | i =>
          cases e2 : b2.incCarry with
          | mk r2 c3 =>
            rw [e2] at h2
            have hr2 := r2.toNat_lt
            cases c3 with
            | o =>
              simp only [Bit.toNat] at h0 h1 h2 ⊢
              exact mod_2_32_of_eq _ _ 0 (by omega) (by omega)
            | i =>
              cases e3 : b3.incCarry with
              | mk r3 c4 =>
                rw [e3] at h3
                have hr3 := r3.toNat_lt
                simp only at h0 h1 h2 h3 ⊢
                change r0.toNat + 256 * 1 = b0.toNat + n.toNat at h0
                change r1.toNat + 256 * 1 = b1.toNat + 1 at h1
                change r2.toNat + 256 * 1 = b2.toNat + 1 at h2
                exact mod_2_32_of_eq _ _ c4.toNat (by omega) (by omega)

theorem ByteList.toListUInt8_append (a b : ByteList) :
    (a.append b).toListUInt8 = a.toListUInt8 ++ b.toListUInt8 := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [ByteList.append, ByteList.toListUInt8, ih]

theorem ByteList.length_toListUInt8 (a : ByteList) :
    a.toListUInt8.length = a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [ByteList.toListUInt8, ByteList.length, ih]

theorem DList.push_eq (b : SByte) (tl : ByteList) :
    DList.push b tl = .cons b tl := rfl

theorem DList.append_eq (a b : DList) (tl : ByteList) :
    (DList.append a b) tl = a (b tl) := rfl

/-! ### `Trie8` Exact Map Laws -/

private theorem Trie8.lookupStep_insert1_eq {α : Type} (b : Bit) (v : α) (t : Trie α) :
    lookupStep b (insert1 b v t) = .leaf v := by
  cases t <;> cases b <;> rfl

private theorem Trie8.lookupStep_insert1_ne {α : Type} {b1 b2 : Bit} (h : b1 ≠ b2)
    (v : α) (t : Trie α) :
    lookupStep b2 (insert1 b1 v t) = lookupStep b2 t := by
  cases t <;> cases b1 <;> cases b2 <;> first | contradiction | rfl

private theorem Trie8.lookupStep_insertStep_eq {α : Type} (b : Bit) (f : Trie α → Trie α)
    (t : Trie α) :
    lookupStep b (insertStep b f t) = f (lookupStep b t) := by
  cases t <;> cases b <;> rfl

private theorem Trie8.lookupStep_insertStep_ne {α : Type} {b1 b2 : Bit} (h : b1 ≠ b2)
    (f : Trie α → Trie α) (t : Trie α) :
    lookupStep b2 (insertStep b1 f t) = lookupStep b2 t := by
  cases t <;> cases b1 <;> cases b2 <;> first | contradiction | rfl

theorem Trie8.lookup_empty {α : Type} (k : SByte) :
    Trie8.lookup (Trie8.empty (α := α)) k = none := by
  unfold Trie8.lookup Trie8.empty
  rcases k with ⟨hi, lo⟩
  cases hi <;> cases lo <;> rfl

theorem Trie8.lookup_insert_eq {α : Type} (t : Trie α) (k : SByte) (v : α) :
    Trie8.lookup (Trie8.insert t k v) k = some v := by
  unfold Trie8.lookup Trie8.insert
  simp only [lookupStep_insertStep_eq, lookupStep_insert1_eq, lookupLeaf]

theorem Trie8.lookup_insert_ne {α : Type} (t : Trie α) {k1 k2 : SByte} (hne : k1 ≠ k2) (v : α) :
    Trie8.lookup (Trie8.insert t k1 v) k2 = Trie8.lookup t k2 := by
  have hbits : (k1.hi.toBits, k1.lo.toBits) ≠ (k2.hi.toBits, k2.lo.toBits) := by
    intro heq
    apply hne
    have hhi : k1.hi = k2.hi := by
      have h1 := congrArg (fun p => Nib.ofBits p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) heq
      have a1 := Nib.ofBits_toBits k1.hi
      have a2 := Nib.ofBits_toBits k2.hi
      simpa only [a1, a2] using h1
    have hlo : k1.lo = k2.lo := by
      have h2 := congrArg (fun p => Nib.ofBits p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) heq
      have a1 := Nib.ofBits_toBits k1.lo
      have a2 := Nib.ofBits_toBits k2.lo
      simpa only [a1, a2] using h2
    cases k1; cases k2
    cases hhi; cases hlo; rfl
  unfold Trie8.lookup Trie8.insert
  rcases k1 with ⟨k1h, k1l⟩
  rcases k2 with ⟨k2h, k2l⟩
  dsimp only at hbits ⊢
  generalize k1h.toBits = ah at hbits ⊢
  generalize k1l.toBits = al at hbits ⊢
  generalize k2h.toBits = bh at hbits ⊢
  generalize k2l.toBits = bl at hbits ⊢
  rcases ah with ⟨a7, a6, a5, a4⟩
  rcases al with ⟨a3, a2, a1, a0⟩
  rcases bh with ⟨b7, b6, b5, b4⟩
  rcases bl with ⟨b3, b2, b1, b0⟩
  dsimp only
  by_cases h7 : a7 = b7
  · subst h7; rw [lookupStep_insertStep_eq]
    by_cases h6 : a6 = b6
    · subst h6; rw [lookupStep_insertStep_eq]
      by_cases h5 : a5 = b5
      · subst h5; rw [lookupStep_insertStep_eq]
        by_cases h4 : a4 = b4
        · subst h4; rw [lookupStep_insertStep_eq]
          by_cases h3 : a3 = b3
          · subst h3; rw [lookupStep_insertStep_eq]
            by_cases h2 : a2 = b2
            · subst h2; rw [lookupStep_insertStep_eq]
              by_cases h1 : a1 = b1
              · subst h1; rw [lookupStep_insertStep_eq]
                have h0 : a0 ≠ b0 := fun e => hbits (by subst e; rfl)
                rw [lookupStep_insert1_ne h0]
              · rw [lookupStep_insertStep_ne h1]
            · rw [lookupStep_insertStep_ne h2]
          · rw [lookupStep_insertStep_ne h3]
        · rw [lookupStep_insertStep_ne h4]
      · rw [lookupStep_insertStep_ne h5]
    · rw [lookupStep_insertStep_ne h6]
  · rw [lookupStep_insertStep_ne h7]

end IxCC.Bootstrap
