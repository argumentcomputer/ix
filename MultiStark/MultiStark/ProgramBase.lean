import Aiur.Library.Field.Goldilocks
import Blake3.Rust

/-! Shared Goldilocks field aliases (`modulus`, `F`) and BLAKE3 hex-digest helper
used by both Protocol `v6` (`MultiStark.Program`) and Protocol `v7`
(`MultiStark.ProgramV7`) Aiur programs. -/
namespace MultiStark
open Aiur

abbrev modulus := Library.U32.Goldilocks.modulus
abbrev F := Library.U32.Goldilocks.F

/-- BLAKE3, in lowercase hex, of `text`. -/
def hexDigest (text : String) : String :=
  String.join ((Blake3.Rust.hash text.toUTF8).val.toList.map fun b =>
    let digits := Nat.toDigits 16 b.toNat
    String.ofList (if digits.length < 2 then '0' :: digits else digits))

end MultiStark
