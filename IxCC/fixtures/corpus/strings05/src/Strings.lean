/-! # Strings for IxCC 0.5

Roots over Lean's `String`, a UTF-8 `ByteArray` with an erased validity proof.
Each root's body is compiled from Lean's own definitions. -/

namespace Strings

/-- A literal with a two-byte character. -/
def lit : String := "héllo"

/-- A literal appended to a computed string. -/
def app (n : Nat) : String := "a" ++ toString n

/-- Character count of a literal-prefixed computed string. -/
def len (n : Nat) : Nat := ("abc" ++ toString n).length

/-- UTF-8 byte count of a literal-prefixed computed string. -/
def size (n : Nat) : Nat := ("é" ++ toString n).utf8ByteSize

/-- String equality against a literal. -/
def eq (n : Nat) : Bool := toString n == "42"

/-- A two-byte character pushed onto a literal. -/
def push : String := "x".push 'é'

/-- Decimal rendering of a natural number. -/
def repr (n : Nat) : String := Nat.repr n

/-- A literal's length plus the argument. -/
def stringLength (n : Nat) : Nat := "abc".length + n

end Strings
