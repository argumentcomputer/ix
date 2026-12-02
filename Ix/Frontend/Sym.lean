/-
  Ix.Frontend.Sym: Monomorphic UTF-8 byte-string (`ByteList` / `Sym`),
  lightweight `FName`, and `FSourceInfo` with compile-time `s% "..."` and
  `fn% "..."` macros.

  Eliminates all Lean `String` literals (`Lit.str` / `Obj::S`), `ByteArray`,
  `Char`, `UInt8`, `UInt32`, and `Nat.bitwise` from the IxCC → Aiur circuit
  closure, matching `IxVMIO::Bytes::Stream` (`ByteList`) with zero conversion!
-/
module

public import Lean
public import Ix.Environment

@[expose] public section

set_option autoImplicit false

namespace Ix.Frontend

/-! ## Section 1: Monomorphic UTF-8 Byte List (`ByteList` / `Sym`) -/

/-- Canonical UTF-8 byte list for `Sym`. Constructor order (`cons` before `nil`)
    is intentionally distinct from `Wire.ByteList` (`nil` before `cons`) so Ixon
    assigns them different content addresses and `Sym`'s polymorphic usage never
    pollutes `Wire.ByteList` out of zero-copy `Bytes::Stream` lowering! -/
inductive ByteList where
  | cons (byte : Nat) (rest : ByteList)
  | nil
  deriving BEq, DecidableEq, Repr

instance : Inhabited ByteList := ⟨.nil⟩

/-- Monomorphic UTF-8 byte string used throughout the circuit-compiled frontend. -/
abbrev Sym := ByteList

namespace Sym

def empty : Sym := .nil

@[inline] def isEmpty : Sym → Bool
  | .nil => true
  | .cons _ _ => false

def beq : Sym → Sym → Bool
  | .nil, .nil => true
  | .cons a as, .cons b bs => if Nat.beq a b then beq as bs else false
  | _, _ => false

instance (priority := 2000) : BEq ByteList where
  beq := Sym.beq

def cmp : Sym → Sym → Ordering
  | .nil, .nil => .eq
  | .nil, .cons _ _ => .lt
  | .cons _ _, .nil => .gt
  | .cons a as, .cons b bs =>
    if Nat.blt a b then .lt
    else if Nat.blt b a then .gt
    else cmp as bs

def lengthAcc : Sym → Nat → Nat
  | .nil, acc => acc
  | .cons _ rest, acc => lengthAcc rest (Nat.add acc 1)

def length (s : Sym) : Nat := lengthAcc s 0

def reverseAcc : Sym → Sym → Sym
  | .nil, acc => acc
  | .cons b rest, acc => reverseAcc rest (.cons b acc)

def reverse (s : Sym) : Sym := reverseAcc s .nil

/-- Prepend `s` in front of `tail` in O(|s|) without intermediate reversal. -/
def append : Sym → Sym → Sym
  | .nil, tail => tail
  | .cons b rest, tail => .cons b (append rest tail)

/-- Prepend reversed `rev` in front of `tail` (`rev.reverse ++ tail`) in O(|rev|). -/
def prependRev : Sym → Sym → Sym
  | .nil, tail => tail
  | .cons b rest, tail => prependRev rest (.cons b tail)

def drop : Nat → Sym → Sym
  | 0, s => s
  | _, .nil => .nil
  | n + 1, .cons _ rest => drop n rest

def dropPrefix : Sym → Sym → Option Sym
  | .nil, bs => some bs
  | .cons p ps, .cons b bs => if Nat.beq p b then dropPrefix ps bs else none
  | .cons _ _, .nil => none

def intercalate (sep : Sym) : List Sym → Sym
  | [] => .nil
  | [x] => x
  | x :: xs => append x (append sep (intercalate sep xs))

/-- Strict UTF-8 validation on `ByteList` (RFC 3629: rejects overlong encodings,
    UTF-16 surrogates U+D800..U+DFFF, and codepoints > U+10FFFF).
    Pure `Nat` comparisons (< 256), zero `Char`/`UInt32`/`Nat.bitwise`! -/
def validateUtf8 : ByteList → Bool
  | .nil => true
  | .cons b0 r1 =>
    if Nat.blt b0 128 then
      validateUtf8 r1
    else if Nat.ble 194 b0 && Nat.ble b0 223 then
      match r1 with
      | .cons b1 r2 =>
        if Nat.ble 128 b1 && Nat.ble b1 191 then validateUtf8 r2 else false
      | _ => false
    else if Nat.ble 224 b0 && Nat.ble b0 239 then
      match r1 with
      | .cons b1 (.cons b2 r3) =>
        let ok1 :=
          if Nat.beq b0 224 then Nat.ble 160 b1 && Nat.ble b1 191
          else if Nat.beq b0 237 then Nat.ble 128 b1 && Nat.ble b1 159
          else Nat.ble 128 b1 && Nat.ble b1 191
        if ok1 && Nat.ble 128 b2 && Nat.ble b2 191 then validateUtf8 r3 else false
      | _ => false
    else if Nat.ble 240 b0 && Nat.ble b0 244 then
      match r1 with
      | .cons b1 (.cons b2 (.cons b3 r4)) =>
        let ok1 :=
          if Nat.beq b0 240 then Nat.ble 144 b1 && Nat.ble b1 191
          else if Nat.beq b0 244 then Nat.ble 128 b1 && Nat.ble b1 143
          else Nat.ble 128 b1 && Nat.ble b1 191
        if ok1 && Nat.ble 128 b2 && Nat.ble b2 191 &&
           Nat.ble 128 b3 && Nat.ble b3 191 then validateUtf8 r4 else false
      | _ => false
    else
      false

/-- Count Unicode scalar characters in a valid UTF-8 `ByteList`
    (counts bytes that are NOT UTF-8 continuation bytes `0x80..0xBF`). -/
def utf8CharCountAcc : ByteList → Nat → Nat
  | .nil, acc => acc
  | .cons b rest, acc =>
    if Nat.ble 128 b && Nat.ble b 191 then
      utf8CharCountAcc rest acc
    else
      utf8CharCountAcc rest (Nat.add acc 1)

def utf8CharCount (s : Sym) : Nat := utf8CharCountAcc s 0

/-- Host-only conversion: `String → Sym` (UTF-8 bytes). -/
def ofString (s : String) : Sym :=
  s.toUTF8.data.toList.foldr (fun b acc => .cons b.toNat acc) .nil

/-- Host-only conversion: `Sym → ByteArray`. -/
def toByteArray (s : Sym) : ByteArray :=
  let rec go : Sym → List UInt8 → List UInt8
    | .nil, acc => acc.reverse
    | .cons b rest, acc => go rest (UInt8.ofNat b :: acc)
  ByteArray.mk (Array.mk (go s []))

/-- Circuit-safe conversion `Sym → String` (zero `panicWithPosWithDecl`, zero `Lit.str`). -/
def toString (s : Sym) : String :=
  let ba := toByteArray s
  if h : ba.IsValidUTF8 then String.ofByteArray ba h
  else String.ofByteArray ByteArray.empty (by decide)

/-- Decimal formatting of `Nat` into `Sym` (pure `Nat` div/mod, no `String`). -/
def ofNatAux : Nat → Nat → Sym → Sym
  | 0, _, acc => acc
  | k + 1, n, acc =>
    let d := Nat.add 48 (Nat.mod n 10)
    let q := Nat.div n 10
    if Nat.beq q 0 then .cons d acc
    else ofNatAux k q (.cons d acc)

def ofNat (n : Nat) : Sym :=
  ofNatAux 20 n .nil

end Sym

/-! ## Section 2: Lightweight `FName` (Zero `String`, Zero `Address`) -/

/-- Monomorphic hierarchical name using `Sym` (`ByteList`) with zero `String` or `Address` fields. -/
inductive FName where
  | anon
  | str (pre : FName) (s : Sym)
  | num (pre : FName) (n : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace FName

@[inline] def isAnonymous : FName → Bool
  | .anon => true
  | _ => false

def beq : FName → FName → Bool
  | .anon, .anon => true
  | .str p1 s1, .str p2 s2 => if Sym.beq s1 s2 then beq p1 p2 else false
  | .num p1 n1, .num p2 n2 => if Nat.beq n1 n2 then beq p1 p2 else false
  | _, _ => false

instance (priority := 2000) : BEq FName where
  beq := FName.beq

def cmp : FName → FName → Ordering
  | .anon, .anon => .eq
  | .anon, _ => .lt
  | _, .anon => .gt
  | .num p1 n1, .num p2 n2 =>
    if Nat.blt n1 n2 then .lt
    else if Nat.blt n2 n1 then .gt
    else cmp p1 p2
  | .num .., .str .. => .lt
  | .str .., .num .. => .gt
  | .str p1 s1, .str p2 s2 =>
    match Sym.cmp s1 s2 with
    | .eq => cmp p1 p2
    | ord => ord

def toSym : FName → Sym
  | .anon => .nil
  | .str .anon s => s
  | .str p s => Sym.append (toSym p) (.cons 46 s)
  | .num .anon n => Sym.ofNat n
  | .num p n => Sym.append (toSym p) (.cons 46 (Sym.ofNat n))

@[inline] def simple (s : Sym) : FName := .str .anon s
@[inline] def mkStr (pre : FName) (s : Sym) : FName := .str pre s
@[inline] def mkStr2 (s1 s2 : Sym) : FName := .str (.str .anon s1) s2
@[inline] def mkNat (pre : FName) (n : Nat) : FName := .num pre n

/-- Host-only conversion: `FName → Ix.Name`. -/
def toIxName : FName → Ix.Name
  | .anon => .anonymous ⟨ByteArray.empty⟩
  | .str pre s => .str (toIxName pre) (Sym.toString s) ⟨ByteArray.empty⟩
  | .num pre n => .num (toIxName pre) n ⟨ByteArray.empty⟩

/-- Host-only conversion: `Ix.Name → FName`. -/
def ofIxName : Ix.Name → FName
  | .anonymous _ => .anon
  | .str pre s _ => .str (ofIxName pre) (Sym.ofString s)
  | .num pre n _ => .num (ofIxName pre) n

end FName

/-! ## Section 3: Lightweight `FSourceInfo` (Zero `String` / `Ix.Substring`) -/

/-- Compact source span carrying only the information the parser & elaborator read:
    whether leading trivia contained a newline (`hasLeadingNl`) and token span `[startPos, stopPos)`. -/
inductive FSourceInfo where
  | none
  | original (hasLeadingNl : Bool) (startPos stopPos : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace FSourceInfo

@[inline] def hasLeadingNewline : FSourceInfo → Bool
  | .original hasNl _ _ => hasNl
  | .none => false

@[inline] def startPos? : FSourceInfo → Option Nat
  | .original _ pos _ => Option.some pos
  | .none => Option.none

@[inline] def endPos? : FSourceInfo → Option Nat
  | .original _ _ pos => Option.some pos
  | .none => Option.none

/-- Host-only conversion to `Ix.SourceInfo`. -/
def toIxSourceInfo : FSourceInfo → Ix.SourceInfo
  | .none => .none
  | .original hasNl startPos stopPos =>
    let emptyStr := String.ofByteArray (ByteArray.mk (Array.mk [])) (by decide)
    let nlStr := String.ofByteArray (ByteArray.mk (Array.mk [UInt8.ofNat 10])) (by decide)
    let trailing : Ix.Substring := { str := emptyStr, startPos := 0, stopPos := 0 }
    if hasNl then
      .original { str := nlStr, startPos := 0, stopPos := 1 } startPos trailing stopPos
    else
      .original { str := emptyStr, startPos := 0, stopPos := 0 } startPos trailing stopPos

/-- Host-only conversion from `Ix.SourceInfo`. -/
def ofIxSourceInfo : Ix.SourceInfo → FSourceInfo
  | .original leading pos _ endPos =>
    .original (leading.str.toList.contains '\n') pos endPos
  | _ => .none

end FSourceInfo

/-! ## Section 4: Compile-Time Macros `s% "..."` and `fn% "..."` (Zero `Lit.str`!) -/

open Lean in
meta def mkByteListTerm (bytes : List UInt8) : Term :=
  bytes.foldr
    (fun b acc => Unhygienic.run `(Ix.Frontend.ByteList.cons $(quote b.toNat) $acc))
    (Unhygienic.run `(Ix.Frontend.ByteList.nil))

open Lean in
meta def mkFNameTerm (parts : List String) : Term :=
  parts.foldl
    (fun acc p =>
      let symTerm := mkByteListTerm p.toUTF8.data.toList
      Unhygienic.run `(Ix.Frontend.FName.str $acc $symTerm))
    (Unhygienic.run `(Ix.Frontend.FName.anon))

/-- Compile-time UTF-8 `Sym` (`ByteList`) literal: `s% "def"` expands to
    `ByteList.cons 100 (ByteList.cons 101 (ByteList.cons 102 ByteList.nil))` with zero `Lit.str`! -/
syntax "s% " str : term
macro_rules
  | `(s% $lit:str) => pure (mkByteListTerm lit.getString.toUTF8.data.toList)

/-- Compile-time `FName` literal: `fn% "Ix.term.app"` expands to nested `FName.str`
    with zero `Lit.str`! -/
syntax "fn% " str : term
macro_rules
  | `(fn% $lit:str) =>
    let s := lit.getString
    let parts := if s.isEmpty then [] else s.splitOn "."
    pure (mkFNameTerm parts)

open Lean in
meta def mkUInt8ListTerm (bytes : List UInt8) : Term :=
  bytes.foldr
    (fun b acc => Unhygienic.run `(List.cons (UInt8.ofNat $(quote b.toNat)) $acc))
    (Unhygienic.run `(List.nil))

/-- Compile-time constructor-based `String` literal (`String.ofByteArray ... (by decide)`):
    has type `String` with ZERO `Lit.str` / `Obj::S` in IxCC! -/
syntax "str% " str : term
macro_rules
  | `(str% $lit:str) =>
    let xs := mkUInt8ListTerm lit.getString.toUTF8.data.toList
    `(String.ofByteArray (ByteArray.mk (Array.mk $xs)) (by decide))

end Ix.Frontend
