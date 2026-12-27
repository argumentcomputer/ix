import Std.Data.ExtHashMap

/-!
# Intel ISA Specification Language Runtime (`IxCCSdm.Isa`)

Adapted from AeneasVerif/kraken `bugfinders/KrakenSDM/Isa.lean` (MIT License,
commit `0ed346cb96b11324208bfecc55392edd8e5a25c7`) for classic Lean 4.37.1.

Provides dynamically-width-tagged bitvectors (`Bits`), slicing/logic/equality
typeclasses, the `Outcome` nondeterminism/exception monad, and Intel ISA
standard-library primitives (`Isa.*`).
-/

set_option autoImplicit false

namespace IxCCSdm

/-- A bitvector together with its runtime width. -/
structure Bits where
  w : Nat
  v : BitVec w
  deriving DecidableEq

instance : Inhabited Bits := ⟨⟨0, 0⟩⟩

/-! ## Width checks -/

def checkedImpl {α} (ok : Bool) (what : String) (r : α) : α :=
  if ok then r else
    have : Inhabited α := ⟨r⟩
    panic! s!"IxCCSdm: {what}"

/-- `r`, after checking `ok` in executable code (`rfl` in proofs). -/
@[implemented_by checkedImpl]
def checked {α} (_ok : Bool) (_what : String) (r : α) : α := r

@[simp] theorem checked_eq {α} (ok : Bool) (what : String) (r : α) :
    checked ok what r = r := rfl

namespace Bits

def same (op : String) (a b : Bits) (r : Bits) : Bits :=
  checked (a.w == b.w) s!"width mismatch in {op}: {a.w} and {b.w}" r

instance : HAdd Bits Bits Bits := ⟨fun a b => same "+" a b ⟨a.w, a.v + b.v.setWidth a.w⟩⟩
instance : HSub Bits Bits Bits := ⟨fun a b => same "-" a b ⟨a.w, a.v - b.v.setWidth a.w⟩⟩
instance : HMul Bits Bits Bits := ⟨fun a b => same "*" a b ⟨a.w, a.v * b.v.setWidth a.w⟩⟩
instance : HAdd Bits Int Bits := ⟨fun a b => ⟨a.w, a.v + BitVec.ofInt a.w b⟩⟩
instance : HAdd Int Bits Bits := ⟨fun a b => ⟨b.w, BitVec.ofInt b.w a + b.v⟩⟩
instance : HSub Bits Int Bits := ⟨fun a b => ⟨a.w, a.v - BitVec.ofInt a.w b⟩⟩
instance : HMul Bits Int Bits := ⟨fun a b => ⟨a.w, a.v * BitVec.ofInt a.w b⟩⟩
/-- `x ++ y`, with `x` as the most significant part. -/
instance : HAppend Bits Bits Bits := ⟨fun a b => ⟨a.w + b.w, a.v ++ b.v⟩⟩

def and (a b : Bits) : Bits := same "and" a b ⟨a.w, a.v &&& b.v.setWidth a.w⟩
def or (a b : Bits) : Bits := same "or" a b ⟨a.w, a.v ||| b.v.setWidth a.w⟩
def xor (a b : Bits) : Bits := same "xor" a b ⟨a.w, a.v ^^^ b.v.setWidth a.w⟩

end Bits

/-- Bit slices `x[lo +: w]` of bitvectors and two's-complement integers. -/
class Sliceable (α : Type) where
  slice : α → Int → Int → Bits

instance : Sliceable Bits := ⟨fun x lo w =>
  checked (0 ≤ lo && 0 ≤ w && lo + w ≤ x.w) s!"slice [{lo} +: {w}] of a {x.w}-bit value"
    ⟨w.toNat, (x.v >>> lo.toNat).setWidth w.toNat⟩⟩
instance : Sliceable Int := ⟨fun x lo w => ⟨w.toNat, BitVec.ofInt w.toNat (x >>> lo.toNat)⟩⟩

/-- `and`, `or`, `xor` and `not` over `Bool` and `Bits`. -/
class Logic (α : Type) where
  and : α → α → α
  or : α → α → α
  xor : α → α → α
  not : α → α

instance : Logic Bool := ⟨(· && ·), (· || ·), Bool.xor, (! ·)⟩
instance : Logic Bits := ⟨Bits.and, Bits.or, Bits.xor, fun a => ⟨a.w, ~~~a.v⟩⟩

/-- `==` and `!=` with runtime width checking on `Bits`. -/
class IsaEq (α : Type) where
  eq : α → α → Bool

instance (priority := low) {α} [DecidableEq α] : IsaEq α := ⟨fun a b => decide (a = b)⟩
instance : IsaEq Bits :=
  ⟨fun a b => checked (a.w == b.w) s!"width mismatch in ==: {a.w} and {b.w}" (decide (a = b))⟩

/-- Execution outcome of an Intel SDM specification step. -/
inductive Outcome (α : Type) where
  | ok (a : α)
  /-- Architectural exception with x86 vector number (e.g. `#DE = 0`, `#UD = 6`, `#GP = 13`, `#PF = 14`). -/
  | exc (vector : Int)
  /-- Specification/environment failure (unmodelled construct, failed assertion, unreachable). -/
  | fail (msg : String)
  /-- `UNSPECIFIED : Bits(w)` nondeterministic choice. -/
  | choose (w : Nat) (k : BitVec w → Outcome α)

namespace Outcome

def bind {α β} : Outcome α → (α → Outcome β) → Outcome β
  | .ok a, f => f a
  | .exc v, _ => .exc v
  | .fail m, _ => .fail m
  | .choose w k, f => .choose w (fun x => (k x).bind f)

instance : Monad Outcome where
  pure := .ok
  bind := bind

/-- Universal quantification over all nondeterministic completions; rejects exceptions and failures. -/
def All {α} (P : α → Prop) : Outcome α → Prop
  | .ok a => P a
  | .exc _ => False
  | .fail _ => False
  | .choose _ k => ∀ x, (k x).All P

/-- Whether every nondeterministic completion raises architectural exception `vec`. -/
def Raises {α} (vec : Int) : Outcome α → Prop
  | .ok _ => False
  | .exc v => v = vec
  | .fail _ => False
  | .choose _ k => ∀ x, (k x).Raises vec

theorem All_bind {α β} (x : Outcome α) (f : α → Outcome β) (P : β → Prop) :
    (x.bind f).All P ↔ x.All (fun a => (f a).All P) := by
  induction x with
  | ok a => rfl
  | exc v => rfl
  | fail m => rfl
  | choose w k ih =>
      simp only [bind, All]
      exact forall_congr' fun v => ih v

theorem All_imp {α} {P Q : α → Prop} {x : Outcome α}
    (hx : x.All P) (h : ∀ a, P a → Q a) : x.All Q := by
  induction x with
  | ok a => exact h a hx
  | exc _ => exact hx
  | fail _ => exact hx
  | choose _ _ ih => exact fun v => ih v (hx v)

/-- Deterministic evaluation supplying `pick w` for every `UNSPECIFIED : Bits(w)`. -/
def eval {α} (pick : (w : Nat) → BitVec w) : Outcome α → Except (Sum Int String) α
  | .ok a => .ok a
  | .exc v => .error (.inl v)
  | .fail m => .error (.inr m)
  | .choose w k => (k (pick w)).eval pick

end Outcome

namespace Isa

def bv (w v : Nat) : Bits := ⟨w, BitVec.ofNat w v⟩

/-- Match against a bitmask literal such as `01xx` (most significant digit first). -/
def matchMask (x : Bits) (mask : String) : Bool :=
  let digits := mask.toList.reverse
  digits.length == x.w &&
    (digits.zipIdx.all fun (c, i) => c == 'x' || x.v.getLsbD i == (c == '1'))

def setSlice (x : Bits) (lo w : Int) (v : Bits) : Bits :=
  checked (0 ≤ lo && v.w == w && lo + w ≤ x.w)
    s!"assignment of a {v.w}-bit value to slice [{lo} +: {w}] of a {x.w}-bit value" <|
  let mask : BitVec x.w := (BitVec.allOnes w.toNat).setWidth x.w <<< lo.toNat
  ⟨x.w, (x.v &&& ~~~mask) ||| ((v.v.setWidth w.toNat).setWidth x.w <<< lo.toNat)⟩

/-- `for i := a to b`: integers from `a` to `b` inclusive, empty when `a > b`. -/
def intRange (a b : Int) : List Int :=
  (List.range (b - a + 1).toNat).map (fun (i : Nat) => a + (i : Int))

def repeatFuel : Nat := 16

def pow (a b : Int) : Int := checked (0 ≤ b) s!"negative exponent {b}" (a ^ b.toNat)

def unspec (w : Int) : Outcome Bits := .choose w.toNat (fun x => .ok ⟨w.toNat, x⟩)
def unspecBool : Outcome Bool := .choose 1 (fun x => .ok (x == 1))
def raise {α} (vector : Int) : Outcome α := .exc vector
def fail {α} (msg : String) : Outcome α := .fail msg
def div (x y : Int) : Outcome Int := if 0 ≤ x ∧ 0 < y then .ok (x / y) else .fail s!"{x} / {y}"
def mod (x y : Int) : Outcome Int := if 0 ≤ x ∧ 0 < y then .ok (x % y) else .fail s!"{x} % {y}"
def assert (c : Bool) (msg : String) : Outcome Unit := if c then pure () else .fail msg
def unreachable {α} : Outcome α := .fail "unreachable"

def Unsigned (a : Bits) : Int := a.v.toNat
def Signed (a : Bits) : Int := a.v.toInt
def Zero (n : Int) : Bits := ⟨n.toNat, 0⟩
def All_Ones (n : Int) : Bits := ⟨n.toNat, BitVec.allOnes n.toNat⟩
def Zero_Extend (a : Bits) (n : Int) : Bits := ⟨n.toNat, a.v.setWidth n.toNat⟩
def Sign_Extend (a : Bits) (n : Int) : Bits := ⟨n.toNat, a.v.signExtend n.toNat⟩
def Is_Zero (a : Bits) : Bool := a.v == 0
def Is_All_Ones (a : Bits) : Bool := a.v == BitVec.allOnes a.w
def Is_Parity_Even (a : Bits) : Bool := (List.range a.w).countP (a.v.getLsbD ·) % 2 == 0
def Min (a b : Int) : Int := min a b
def Max (a b : Int) : Int := max a b
def Bit (b : Bool) : Bits := bv 1 (if b then 1 else 0)
def Is_Even (a : Int) : Bool := a % 2 == 0

def Shift_Left_Logical (x : Bits) (amount : Int) : Bits :=
  checked (0 ≤ amount) s!"negative shift amount {amount}" ⟨x.w, x.v <<< amount.toNat⟩
def Shift_Right_Arithmetic (x : Bits) (amount : Int) : Bits :=
  checked (0 ≤ amount) s!"negative shift amount {amount}" ⟨x.w, x.v.sshiftRight amount.toNat⟩
def Rotate_Left (x : Bits) (amount : Int) : Bits :=
  checked (0 ≤ amount) s!"negative rotate amount {amount}" ⟨x.w, x.v.rotateLeft amount.toNat⟩
def Rotate_Right (a : Bits) (n : Int) : Bits :=
  checked (0 ≤ n) s!"Rotate_Right by {n}" ⟨a.w, a.v.rotateRight n.toNat⟩
def Shift_Right_Logical (a : Bits) (n : Int) : Bits :=
  checked (0 ≤ n) s!"Shift_Right_Logical by {n}" ⟨a.w, a.v >>> n.toNat⟩

def Shift_Left_Logical_fast (x : Bits) (amount : Int) : Bits :=
  checked (0 ≤ amount) s!"negative shift amount {amount}"
    ⟨x.w, if amount.toNat < x.w then x.v <<< amount.toNat else 0#x.w⟩

def Shift_Right_Logical_fast (a : Bits) (n : Int) : Bits :=
  checked (0 ≤ n) s!"Shift_Right_Logical by {n}" ⟨a.w, if n.toNat < a.w then a.v >>> n.toNat else 0#a.w⟩

@[csimp] theorem Shift_Left_Logical_eq_fast : @Shift_Left_Logical = @Shift_Left_Logical_fast := by
  funext x amount
  simp only [Shift_Left_Logical, Shift_Left_Logical_fast, checked_eq]
  split
  · rfl
  · rw [BitVec.shiftLeft_eq_zero (by omega)]

@[csimp] theorem Shift_Right_Logical_eq_fast : @Shift_Right_Logical = @Shift_Right_Logical_fast := by
  funext a n
  simp only [Shift_Right_Logical, Shift_Right_Logical_fast, checked_eq]
  split
  · rfl
  · rw [BitVec.ushiftRight_eq_zero (by omega)]

def Log2 (x : Int) : Int :=
  checked (0 < x && x.toNat == 2 ^ x.toNat.log2) s!"Log2 {x}" (x.toNat.log2 : Int)
def Align_Down (x a : Int) : Int := checked (0 < a) s!"Align_Down {x} {a}" (a * (x / a))
def Truncated_Divide (x y : Int) : Int :=
  checked (y != 0) s!"Truncated_Divide {x} {y}" (x.tdiv y)
def Truncated_Remainder (x y : Int) : Int :=
  checked (y != 0) s!"Truncated_Remainder {x} {y}" (x.tmod y)

def Count_Trailing_Zero_Bits (a : Bits) : Int :=
  ((List.range a.w).takeWhile (fun i => !a.v.getLsbD i)).length
def Count_Leading_Zero_Bits (a : Bits) : Int :=
  ((List.range a.w).reverse.takeWhile (fun i => !a.v.getLsbD i)).length
def Count_Set_Bits (a : Bits) : Int := (List.range a.w).countP (a.v.getLsbD ·)
def Bits_Align_Down (x : Bits) (a : Int) : Bits :=
  checked (0 < a && a.toNat == 2 ^ a.toNat.log2) s!"Bits::Align_Down {a}"
    ⟨x.w, x.v &&& ~~~(BitVec.ofNat x.w (a.toNat - 1))⟩
def Repeat (a : Bits) (count : Int) : Bits :=
  checked (0 ≤ count) s!"Repeat {count} times" ⟨a.w * count.toNat, a.v.replicate count.toNat⟩

end Isa

end IxCCSdm
