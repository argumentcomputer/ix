module

public import IxCK.Kernel.Basis.Names
public import IxCK.Kernel.Expr

@[expose] public section

/-!
# Pure-`Nat` UTF-8 string-literal decoding for `IxCK`

Decodes the UTF-8 byte list of a Lean `String` (`s.toByteArray.data.toList`) into
either its list of Unicode scalar codepoints (`List Nat`) or directly into the
kernel's `List Char` / `String.ofList` constructor expression using pure `Nat`
arithmetic (`UInt8.toNat`, `Nat.blt`, `-`, `*`, `+`) and single-scrutinee
structural recursion on `List UInt8`.

This eliminates `String.toList`, `ByteArray.utf8Decode?.go`, `Char`, `UInt32`,
`UInt8.land`, `UInt8.toUInt32`, `UInt32.{lor,shiftLeft,toNat}`, and `Nat.pow`
from the lowered string-literal conversion path while keeping `Literal.strVal : String`
unchanged.

Exact equivalence with Lean's `String.toList` and `Ix.Kernel.strLitToConstructor`
is proved in `IxCK/Kernel/Verify/Utf8Nat.lean`.
-/

namespace Ix.Kernel

/-- Decode a UTF-8 byte list into Unicode scalar codepoints using pure `Nat`
arithmetic and single-scrutinee structural recursion (zero `UInt32`, zero `Char`,
zero `Nat.pow`, zero `WellFounded.fix`). On valid UTF-8 (such as
`s.toByteArray.data.toList` for any `s : String`), returns `s.toList.map Char.toNat`. -/
def utf8DecodeNatBytes : List UInt8 → List Nat
  | [] => []
  | b0 :: rest =>
    let n0 := b0.toNat
    if Nat.blt n0 128 then
      n0 :: utf8DecodeNatBytes rest
    else if Nat.blt n0 224 then
      match rest with
      | [] => []
      | b1 :: rest1 =>
        ((n0 - 192) * 64 + (b1.toNat - 128)) :: utf8DecodeNatBytes rest1
    else if Nat.blt n0 240 then
      match rest with
      | [] => []
      | b1 :: rest1 =>
        match rest1 with
        | [] => []
        | b2 :: rest2 =>
          ((n0 - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128)) ::
            utf8DecodeNatBytes rest2
    else
      match rest with
      | [] => []
      | b1 :: rest1 =>
        match rest1 with
        | [] => []
        | b2 :: rest2 =>
          match rest2 with
          | [] => []
          | b3 :: rest3 =>
            ((n0 - 240) * 262144 + (b1.toNat - 128) * 4096 +
              (b2.toNat - 128) * 64 + (b3.toNat - 128)) ::
              utf8DecodeNatBytes rest3

/-- Decode a Lean `String` to its list of Unicode scalar codepoints using pure
`Nat` arithmetic over its UTF-8 bytes (`s.toByteArray.data.toList`). -/
@[inline] def utf8DecodeStringNat (s : String) : List Nat :=
  utf8DecodeNatBytes s.toByteArray.data.toList

/-- Kernel expression for `List.nil.{0} Char`. -/
@[inline] def strLitNilExpr : Expr md :=
  .app (.const listNilName [.zero]) (.const charName [])

/-- Kernel expression for `List.cons.{0} Char (Char.ofNat cp) tl`. -/
@[inline] def strLitConsExpr (cp : Nat) (tl : Expr md) : Expr md :=
  .app (.app (.app (.const listConsName [.zero]) (.const charName []))
    (.app (.const charOfNatName []) (.lit (.natVal cp)))) tl

/-- Build the kernel `List Char` expression from a list of `Nat` codepoints. -/
def strLitToConstructorNatListFO : List Nat → Expr md
  | [] => strLitNilExpr
  | cp :: rest => strLitConsExpr cp (strLitToConstructorNatListFO rest)

/-- Single-pass pure-`Nat` UTF-8 decoder directly constructing the kernel's
`List Char` expression (`List.cons.{0} Char (Char.ofNat cp) (... (List.nil.{0} Char))`)
from a UTF-8 byte list with zero intermediate list allocation, zero `Char`,
zero `UInt32`, and zero `Nat.pow`. -/
def strLitToConstructorBytesFO : List UInt8 → Expr md
  | [] => strLitNilExpr
  | b0 :: rest =>
    let n0 := b0.toNat
    if Nat.blt n0 128 then
      strLitConsExpr n0 (strLitToConstructorBytesFO rest)
    else if Nat.blt n0 224 then
      match rest with
      | [] => strLitNilExpr
      | b1 :: rest1 =>
        strLitConsExpr ((n0 - 192) * 64 + (b1.toNat - 128))
          (strLitToConstructorBytesFO rest1)
    else if Nat.blt n0 240 then
      match rest with
      | [] => strLitNilExpr
      | b1 :: rest1 =>
        match rest1 with
        | [] => strLitNilExpr
        | b2 :: rest2 =>
          strLitConsExpr ((n0 - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128))
            (strLitToConstructorBytesFO rest2)
    else
      match rest with
      | [] => strLitNilExpr
      | b1 :: rest1 =>
        match rest1 with
        | [] => strLitNilExpr
        | b2 :: rest2 =>
          match rest2 with
          | [] => strLitNilExpr
          | b3 :: rest3 =>
            strLitConsExpr
              ((n0 - 240) * 262144 + (b1.toNat - 128) * 4096 +
                (b2.toNat - 128) * 64 + (b3.toNat - 128))
              (strLitToConstructorBytesFO rest3)

/-- Pure-`Nat` `List Char` expression for a `String` literal (`strLitList s.toList`). -/
@[inline] def strLitToConstructorListNatFO (s : String) : Expr md :=
  strLitToConstructorBytesFO s.toByteArray.data.toList

/-- Pure-`Nat` constructor form of a `String` literal (`strLitToConstructor s`),
decoding UTF-8 bytes directly via `strLitToConstructorBytesFO`. -/
@[inline] def strLitToConstructorNatFO (s : String) : Expr md :=
  .app (.const stringOfListName []) (strLitToConstructorListNatFO s)

end Ix.Kernel
