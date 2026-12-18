import IxCCAiur.WitnessIO
import IxCCAiur.HeapOrdered
import IxCCAiur.Compression.StarkWireStream8

/-! # Direct slot reads into the 8-byte-packed `Bytes8` list (`DirectByteRead8`)

Twin of `DirectByteRead` targeting `StarkWire.Bytes8` (`nil`, `cons8 b0..b7 rest`, `cons1 b rest`).
Each full 8-byte chunk allocates a single `cons8` cell instead of eight `<ROM:3>` `ByteList.cons`
cells, cutting proof-stream ROM allocations by `8x`. Trailing `0..7` bytes use `cons1`.

Soundness: whatever the hints answer, a successful read returns a `DataBytes8Rel` list of checked
bytes (`bytes8Canon`) of length below `2^32`, ordered in the heap (`HeapOrdered`). -/

set_option autoImplicit false

namespace IxCC.AiurBackend.DirectByteRead8

open Aiur
open Lower (Fn Expr qualified litE vE callE letE seqE assertion)

/-- Lowered `StarkWire.Bytes8` enum descriptor (`nil`, 8-byte `cons8`, 1-byte `cons1`). -/
structure DataBytes8Desc where
  enumName : String
  nilCtor : String
  cons8Ctor : String
  cons1Ctor : String
  deriving Repr, BEq, DecidableEq

def readBytes8Name : String := "_aggregation_read_bytes8"
def readSlotBytes8Name : String := "_aggregation_read_slot_bytes8"
def readBlocks8Name : String := "_aggregation_read_blocks8"

def cons1E (d : DataBytes8Desc) (b tail : Expr) : Expr :=
  Aiur.Generic.Expr.construct d.enumName (some []) d.cons1Ctor [b, .store tail]

def cons8E (d : DataBytes8Desc) (b0 b1 b2 b3 b4 b5 b6 b7 tail : Expr) : Expr :=
  Aiur.Generic.Expr.construct d.enumName (some []) d.cons8Ctor
    [b0, b1, b2, b3, b4, b5, b6, b7, .store tail]

def byteE (c : String) : Expr := callE "UInt8::to_field" [vE c]

def readBytes8Arm1 (d : DataBytes8Desc) : Expr :=
  .letValue (.array [.bind "b"])
    (.hint (.array .field 1) (.tuple [vE "channel", vE "idx"]) "stark.io.read1") <|
  letE "c" (callE "UInt8::from_field" [vE "b"]) <|
  cons1E d (byteE "c")
    (callE readBytes8Name
      [vE "channel", Lower.addE (vE "idx") (litE 1), Lower.subE (vE "len") (litE 1), vE "tail"])

def readBytes8Arm8 (d : DataBytes8Desc) : Expr :=
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
    (.hint (.array .field 8) (.tuple [vE "channel", vE "idx"]) "stark.io.read8") <|
  .letValue (.tuple [.bind "c0", .bind "c1"]) (callE "UInt8::from_fields" [vE "b0", vE "b1"]) <|
  .letValue (.tuple [.bind "c2", .bind "c3"]) (callE "UInt8::from_fields" [vE "b2", vE "b3"]) <|
  .letValue (.tuple [.bind "c4", .bind "c5"]) (callE "UInt8::from_fields" [vE "b4", vE "b5"]) <|
  .letValue (.tuple [.bind "c6", .bind "c7"]) (callE "UInt8::from_fields" [vE "b6", vE "b7"]) <|
  letE "rest"
    (callE readBytes8Name
      [vE "channel", Lower.addE (vE "idx") (litE 8), Lower.subE (vE "len") (litE 8), vE "tail"]) <|
  cons8E d (byteE "c0") (byteE "c1") (byteE "c2") (byteE "c3")
           (byteE "c4") (byteE "c5") (byteE "c6") (byteE "c7") (vE "rest")

def readBytes8Body (d : DataBytes8Desc) : Expr :=
  Lower.matchE (vE "len")
    [(.literal 0, vE "tail"),
     (.literal 1, readBytes8Arm1 d), (.literal 2, readBytes8Arm1 d), (.literal 3, readBytes8Arm1 d),
     (.literal 4, readBytes8Arm1 d), (.literal 5, readBytes8Arm1 d), (.literal 6, readBytes8Arm1 d),
     (.literal 7, readBytes8Arm1 d), (.wildcard, readBytes8Arm8 d)]

def readBytes8Fn (d : DataBytes8Desc) : Fn :=
  { name := readBytes8Name
    params := [("channel", .field), ("idx", .field), ("len", .field), ("tail", .named d.enumName [])]
    result := .named d.enumName []
    isInline := false
    body := readBytes8Body d }

def readBlocks8Body (d : DataBytes8Desc) : Expr :=
  let nil := Aiur.Generic.Expr.construct d.enumName (some []) d.nilCtor []
  Lower.matchE (vE "hi")
    [(.literal 0, callE readBytes8Name [vE "channel", vE "idx", vE "lo", nil]),
     (.wildcard,
      letE "rest"
        (callE readBlocks8Name
          [vE "channel", Lower.addE (vE "idx") (litE 65536), Lower.subE (vE "hi") (litE 1), vE "lo"]) <|
      callE readBytes8Name [vE "channel", vE "idx", litE 65536, vE "rest"])]

def readBlocks8Fn (d : DataBytes8Desc) : Fn :=
  { name := readBlocks8Name
    params := [("channel", .field), ("idx", .field), ("hi", .field), ("lo", .field)]
    result := .named d.enumName []
    isInline := false
    body := readBlocks8Body d }

def readSlotBytes8Body : Expr :=
  .letValue (.tuple [.bind "offset", .bind "length"])
    (.hint (.tuple [.field, .field]) (.tuple [vE "channel", vE "key"]) "stark.io.info") <|
  .letValue (.array [.bind "l0", .bind "l1", .bind "l2", .bind "l3",
                     .wildcard, .wildcard, .wildcard, .wildcard])
    (.hint (.array .field 8) (vE "length") "bytes_le") <|
  seqE (callE "UInt8::from_fields" [vE "l0", vE "l1"]) <|
  seqE (callE "UInt8::from_fields" [vE "l2", vE "l3"]) <|
  letE "lo" (Lower.addE (vE "l0") (.binary .mul (litE 256) (vE "l1"))) <|
  letE "hi" (Lower.addE (vE "l2") (.binary .mul (litE 256) (vE "l3"))) <|
  seqE (.builtin (.assertEq (assertion "aggregation slot8 length u32 range check"))
    [Lower.addE (vE "lo") (.binary .mul (litE 65536) (vE "hi")), vE "length"]) <|
  callE readBlocks8Name [vE "channel", vE "offset", vE "hi", vE "lo"]

def readSlotBytes8 (d : DataBytes8Desc) : Fn :=
  { name := readSlotBytes8Name
    params := [("channel", .field), ("key", .field)]
    result := .named d.enumName []
    body := readSlotBytes8Body }

/-! ## Heap relation -/

section Soundness

open Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.AiurBackend.Lower (qualifyName)
open IxCC.AiurBackend.HeapOrdered (HeapOrdered)

variable {F : Type} [Field F] [DecidableEq F]

/-- Heap representation of a canonical `StarkWire.Bytes8` stream over `bs : List UInt8`. -/
inductive DataBytes8Rel (en nilC cons8C cons1C : String) (h : Heap F) :
    List UInt8 → SourceValue F → Prop where
  | nil : DataBytes8Rel en nilC cons8C cons1C h [] (.construct en nilC [])
  | cons1 {b : UInt8} {bs : List UInt8} {addr : Nat} {tailVal : SourceValue F}
      (atAddr : h[addr]? = some tailVal)
      (tail : DataBytes8Rel en nilC cons8C cons1C h bs tailVal) :
      DataBytes8Rel en nilC cons8C cons1C h (b :: bs)
        (.construct en cons1C [.field (b.toNat : F), .ptr (.enum en) addr])
  | cons8 {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8} {bs : List UInt8} {addr : Nat}
      {tailVal : SourceValue F}
      (atAddr : h[addr]? = some tailVal)
      (tail : DataBytes8Rel en nilC cons8C cons1C h bs tailVal) :
      DataBytes8Rel en nilC cons8C cons1C h
        (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs)
        (.construct en cons8C
          [.field (b0.toNat : F), .field (b1.toNat : F), .field (b2.toNat : F), .field (b3.toNat : F),
           .field (b4.toNat : F), .field (b5.toNat : F), .field (b6.toNat : F), .field (b7.toNat : F),
           .ptr (.enum en) addr])

omit [DecidableEq F] in
theorem DataBytes8Rel.mono {en nilC cons8C cons1C : String} {h1 h2 : Heap F}
    (ext : Heap.Extends h1 h2) {bs : List UInt8} {v : SourceValue F}
    (hr : DataBytes8Rel en nilC cons8C cons1C h1 bs v) :
    DataBytes8Rel en nilC cons8C cons1C h2 bs v := by
  induction hr with
  | nil => exact .nil
  | cons1 ha _ ih => exact .cons1 (ext.getElem?_eq ha) ih
  | cons8 ha _ ih => exact .cons8 (ext.getElem?_eq ha) ih

/-- An address-ordered `Bytes8` stream over `bs`. -/
def Bytes8Ord (d : DataBytes8Desc) (h : Heap F) (bs : List UInt8) (v : SourceValue F) : Prop :=
  DataBytes8Rel (qualifyName d.enumName) d.nilCtor d.cons8Ctor d.cons1Ctor h bs v ∧
    HeapOrdered h h.length v

end Soundness

end IxCC.AiurBackend.DirectByteRead8
