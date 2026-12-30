import IxCCAiur.Blake3Core
import IxCCAiur.Blake2bCore
import IxCCAiur.WitnessIO
import IxCCAiur.TypedWorld

/-! # Pure ASTs & World Checker for `BytesPrim` (`IxCCAiur.BytesPrimCore`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BytesPrimSpec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit qualifyName isPlainExpr isPlainExpr_map
   letE seqE vE litE callE addE subE matchE assertion)
open IxCC.AiurBackend.Gadgets (checkU64Functions)
open IxCC.AiurBackend.World (checkNoFunction checkMap checkTable checkTables)
open IxCC.AiurBackend.TypedWorld (checkU32Functions)
open IxCC.AiurBackend.Blake3Spec (checkBlake3World)
open IxCC.AiurBackend.Blake2bSpec (checkBlake2b512World)
open IxCC.AiurBackend.WitnessIO (u8Ty byteStreamTy checkIxvmIOFunctions)

/-- Formal Aiur type `UInt32::U32`. -/
def u32Ty : Lower.Ty := .named "UInt32::U32" []

/-- Formal Aiur type `UInt64::U64`. -/
def u64Ty : Lower.Ty := .named "UInt64::U64" []

/-- Formal Aiur type `Bytes::Address = [UInt8::U8; 32]`. -/
def addressTy : Lower.Ty := .array u8Ty 32

/-- Formal Aiur type `Bytes::AddressRef = &[UInt8::U8; 32]`. -/
def addressRefTy : Lower.Ty := .ptr addressTy

/-- Formal Aiur type `[Field; 8]` for packed 8-word 32-bit digests (`DigestWords`). -/
def digestWordsTy : Lower.Ty := .array .field 8

/-- Formal Aiur type `[Field; 2]` for a packed 64-bit word `[lo32, hi32]` (`0 ≤ lo32, hi32 < 2^32`). -/
def wordPTy : Lower.Ty := .array .field 2

/-- Formal Aiur type `[[Field; 2]; 4]` for 4 packed 64-bit BLAKE2b state words (`va` / `vc`). -/
def wordP4Ty : Lower.Ty := .array wordPTy 4

/-- Formal Aiur type `[UInt64::U64; 4]` for 4 byte-unpacked 64-bit BLAKE2b state words (`vb` / `vd`). -/
def u64x4Ty : Lower.Ty := .array u64Ty 4

/-- Formal Aiur type `[[Field; 2]; 16]` for a packed 128-byte BLAKE2b message block. -/
def block128PTy : Lower.Ty := .array wordPTy 16

/-- Combine two little-endian `UInt32` halves into a `UInt64`. -/
def u64OfU32Pair (lo hi : UInt32) : UInt64 :=
  UInt64.ofNat (lo.toNat + 4294967296 * hi.toNat)

/-- Low 32 bytes (8 little-endian `UInt32`s) of a 64-byte `BLAKE2b-512` digest. -/
def digest64LoWords (d : Cryptix.CertiBlake2b.Digest64) : Vector UInt32 8 :=
  #v[d.w0.toUInt32, (d.w0 >>> 32).toUInt32, d.w1.toUInt32, (d.w1 >>> 32).toUInt32,
     d.w2.toUInt32, (d.w2 >>> 32).toUInt32, d.w3.toUInt32, (d.w3 >>> 32).toUInt32]

/-- High 32 bytes (8 little-endian `UInt32`s) of a 64-byte `BLAKE2b-512` digest. -/
def digest64HiWords (d : Cryptix.CertiBlake2b.Digest64) : Vector UInt32 8 :=
  #v[d.w4.toUInt32, (d.w4 >>> 32).toUInt32, d.w5.toUInt32, (d.w5 >>> 32).toUInt32,
     d.w6.toUInt32, (d.w6 >>> 32).toUInt32, d.w7.toUInt32, (d.w7 >>> 32).toUInt32]

/-- Pack 4 little-endian `UInt32` words into a 4-tuple of `UInt64`s (for `BLAKE2b-512`). -/
def words8ToDigest64 (hLo hHi : Vector UInt32 8) : Cryptix.CertiBlake2b.Digest64 :=
  ⟨ u64OfU32Pair hLo[0] hLo[1], u64OfU32Pair hLo[2] hLo[3]
  , u64OfU32Pair hLo[4] hLo[5], u64OfU32Pair hLo[6] hLo[7]
  , u64OfU32Pair hHi[0] hHi[1], u64OfU32Pair hHi[2] hHi[3]
  , u64OfU32Pair hHi[4] hHi[5], u64OfU32Pair hHi[6] hHi[7] ⟩

/-- Pack 4×8 little-endian `UInt32` words into a 16-word `BLAKE2b-512` `Block`. -/
def words32ToBlock128 (m0 m1 m2 m3 : Vector UInt32 8) : Cryptix.CertiBlake2b.Block :=
  ⟨ u64OfU32Pair m0[0] m0[1], u64OfU32Pair m0[2] m0[3]
  , u64OfU32Pair m0[4] m0[5], u64OfU32Pair m0[6] m0[7]
  , u64OfU32Pair m1[0] m1[1], u64OfU32Pair m1[2] m1[3]
  , u64OfU32Pair m1[4] m1[5], u64OfU32Pair m1[6] m1[7]
  , u64OfU32Pair m2[0] m2[1], u64OfU32Pair m2[2] m2[3]
  , u64OfU32Pair m2[4] m2[5], u64OfU32Pair m2[6] m2[7]
  , u64OfU32Pair m3[0] m3[1], u64OfU32Pair m3[2] m3[3]
  , u64OfU32Pair m3[4] m3[5], u64OfU32Pair m3[6] m3[7] ⟩


/-! ## Section 2: Standalone Formal Aiur Module `BytesPrim` (`Lower.isPlainExpr = true`) -/

private def mulE (a b : Expr) : Expr := .binary .mul a b

private def divE (a b : Expr) : Expr := .binary .div a b

private def constrainEqE (msg : String) (lhs rhs : Expr) : Expr :=
  .builtin (.assertEq { message := some msg, runtimeCheck := false }) [lhs, rhs]

private def pack4U8Vars (r0 r1 r2 r3 : String) : Expr :=
  addE (addE (addE (callE "UInt8::to_field" [vE r0])
    (mulE (litE 256) (callE "UInt8::to_field" [vE r1])))
    (mulE (litE 65536) (callE "UInt8::to_field" [vE r2])))
    (mulE (litE 16777216) (callE "UInt8::to_field" [vE r3]))

private def pack7U8Vars (r0 r1 r2 r3 r4 r5 r6 : String) : Expr :=
  addE (addE (addE (addE (addE (addE
    (callE "UInt8::to_field" [vE r0])
    (mulE (litE 256) (callE "UInt8::to_field" [vE r1])))
    (mulE (litE 65536) (callE "UInt8::to_field" [vE r2])))
    (mulE (litE 16777216) (callE "UInt8::to_field" [vE r3])))
    (mulE (litE 4294967296) (callE "UInt8::to_field" [vE r4])))
    (mulE (litE 1099511627776) (callE "UInt8::to_field" [vE r5])))
    (mulE (litE 281474976710656) (callE "UInt8::to_field" [vE r6]))

private def listNilE (elemTy : Lower.Ty) : Expr :=
  .store (.construct "Lists::Node" (some [elemTy]) "Nil" [])

private def listConsE (elemTy : Lower.Ty) (hd tl : Expr) : Expr :=
  .store (.construct "Lists::Node" (some [elemTy]) "Cons" [hd, tl])

private def listNilP (elemTy : Lower.Ty) : Pat :=
  .construct (.named "Lists::Node" [elemTy]) "Nil" []

private def listConsP (elemTy : Lower.Ty) (pHd pTl : Pat) : Pat :=
  .construct (.named "Lists::Node" [elemTy]) "Cons" [pHd, pTl]

private def u8Idx (v : String) (i : Nat) : Expr :=
  callE "UInt8::to_field" [.index (vE v) i]

private def pack7Expr (v : String) (off : Nat) : Expr :=
  addE (mulE (addE (mulE (addE (mulE (addE (mulE (addE (mulE (addE (mulE
    (u8Idx v (off + 6)) (litE 256))
    (u8Idx v (off + 5))) (litE 256))
    (u8Idx v (off + 4))) (litE 256))
    (u8Idx v (off + 3))) (litE 256))
    (u8Idx v (off + 2))) (litE 256))
    (u8Idx v (off + 1))) (litE 256))
    (u8Idx v off)

private def pack3Expr (v : String) (off : Nat) : Expr :=
  addE (mulE (addE (mulE (u8Idx v (off + 2)) (litE 256)) (u8Idx v (off + 1))) (litE 256))
    (u8Idx v off)

private def pack4WordExpr (v : String) (off : Nat) : Expr :=
  addE (addE (addE (u8Idx v off)
    (mulE (litE 256) (u8Idx v (off + 1))))
    (mulE (litE 65536) (u8Idx v (off + 2))))
    (mulE (litE 16777216) (u8Idx v (off + 3)))

private def wordToU8sBody : Expr :=
  callE "UInt32::to_bytes" [callE "UInt32::from_field" [vE "w"]]

private def cons4U8Body (elemTy : Lower.Ty) : Expr :=
  listConsE elemTy (vE "b0") <|
  listConsE elemTy (vE "b1") <|
  listConsE elemTy (vE "b2") <|
  listConsE elemTy (vE "b3") (vE "tail")

private def addrEqTailBody : Expr :=
  letE "av" (.load (vE "a")) <|
  letE "bv" (.load (vE "b")) <|
  matchE (subE (pack7Expr "av" 1) (pack7Expr "bv" 1))
    [ (.literal 0,
        matchE (subE (pack7Expr "av" 8) (pack7Expr "bv" 8))
          [ (.literal 0,
              matchE (subE (pack7Expr "av" 15) (pack7Expr "bv" 15))
                [ (.literal 0,
                    matchE (subE (pack7Expr "av" 22) (pack7Expr "bv" 22))
                      [ (.literal 0,
                          matchE (subE (pack3Expr "av" 29) (pack3Expr "bv" 29))
                            [ (.literal 0, litE 1)
                            , (.wildcard, litE 0) ])
                      , (.wildcard, litE 0) ])
                , (.wildcard, litE 0) ])
          , (.wildcard, litE 0) ])
    , (.wildcard, litE 0) ]

private def addrEqBody (pfx : String) : Expr :=
  letE "av" (.load (vE "a")) <|
  letE "bv" (.load (vE "b")) <|
  matchE (subE (u8Idx "av" 0) (u8Idx "bv" 0))
    [ (.literal 0, callE (pfx ++ "addr_eq_tail") [vE "a", vE "b"])
    , (.wildcard, litE 0) ]

private def digestWordsEqAux : Nat → Expr
  | 0 => litE 1
  | k + 1 =>
    let idx := 7 - k
    matchE (subE (.index (vE "a") idx) (.index (vE "b") idx))
      [ (.literal 0, digestWordsEqAux k)
      , (.wildcard, litE 0) ]

private def digestWordsEqBody : Expr := digestWordsEqAux 8

private def byteCrumbs4Body : Expr :=
  letE "bits" (callE "UInt8::raw_bit_decomposition" [vE "b"]) <|
  .tuple
    [ addE (.index (vE "bits") 0) (mulE (litE 2) (.index (vE "bits") 1))
    , addE (.index (vE "bits") 2) (mulE (litE 2) (.index (vE "bits") 3))
    , addE (.index (vE "bits") 4) (mulE (litE 2) (.index (vE "bits") 5))
    , addE (.index (vE "bits") 6) (mulE (litE 2) (.index (vE "bits") 7)) ]

private def wVar : Nat → String
  | 0 => "w0" | 1 => "w1" | 2 => "w2" | 3 => "w3"
  | 4 => "w4" | 5 => "w5" | 6 => "w6" | _ => "w7"

private def rwVar : Nat → String
  | 0 => "r0" | 1 => "r1" | 2 => "r2" | 3 => "r3"
  | 4 => "r4" | 5 => "r5" | 6 => "r6" | _ => "r7"

private def bVar : Nat → String
  | 0 => "b0" | 1 => "b1" | 2 => "b2" | 3 => "b3"
  | 4 => "b4" | 5 => "b5" | 6 => "b6" | _ => "b7"

private def sVar : Nat → String
  | 0 => "s0" | 1 => "s1" | 2 => "s2" | 3 => "s3"
  | 4 => "s4" | 5 => "s5" | 6 => "s6" | _ => "s7"

private def letUnpackDigest (pfx arrVar : String) (varFn : String → Nat → String) (body : Expr) : Expr :=
  (List.range 8).foldr (fun i acc =>
    letE (varFn "" i) (callE (pfx ++ "word_to_u8s") [.index (vE arrVar) i]) acc) body

private def digestToAddrBody (pfx : String) : Expr :=
  letUnpackDigest pfx "d" (fun _ i => wVar i) <|
  .store (.array ((List.range 32).map fun i => .index (vE (wVar (i / 4))) (i % 4)))

private def addrToDigestBody : Expr :=
  letE "av" (.load (vE "a")) <|
  .array ((List.range 8).map fun i => pack4WordExpr "av" (4 * i))

private def prependDigestBody (pfx : String) : Expr :=
  letUnpackDigest pfx "d" (fun _ i => wVar i) <|
  let step (i : Nat) (acc : Expr) : Expr :=
    callE (pfx ++ "cons4_u8")
      [ .index (vE (wVar i)) 0, .index (vE (wVar i)) 1
      , .index (vE (wVar i)) 2, .index (vE (wVar i)) 3, acc ]
  step 0 (step 1 (step 2 (step 3 (step 4 (step 5 (step 6 (step 7 (vE "tail"))))))))

private def digestToStreamBody (pfx : String) (elemTy : Lower.Ty) : Expr :=
  callE (pfx ++ "prepend_digest") [vE "d", listNilE elemTy]

private def addrToStreamBody : Expr :=
  callE "IxVMIO::address_to_stream" [.load (vE "a")]

private def packRevAux (acc : Expr) : List Expr → Expr
  | [] => acc
  | x :: xs => packRevAux (addE (callE "UInt8::to_field" [x]) (mulE (litE 256) acc)) xs

private def packRevExpr (revBs : List Expr) : Expr :=
  packRevAux (litE 0) revBs

private def take7Aux (elemTy : Lower.Ty) : Nat → Expr → List Expr → Expr
  | 0, cur, revBs => .tuple [litE revBs.length, packRevExpr revBs, cur]
  | rem + 1, cur, revBs =>
    let idx := revBs.length
    let bi := bVar idx
    let si := sVar (idx + 1)
    matchE (.load cur)
      [ (listNilP elemTy, .tuple [litE idx, packRevExpr revBs, cur])
      , (listConsP elemTy (.bind bi) (.bind si), take7Aux elemTy rem (vE si) (vE bi :: revBs)) ]

private def take7Body (elemTy : Lower.Ty) : Expr :=
  take7Aux elemTy 7 (vE "s") []

private def bytesEq8Body (pfx : String) : Expr :=
  .letValue (.tuple [.bind "ca", .bind "pa", .bind "ra"]) (callE (pfx ++ "take7") [vE "a"]) <|
  .letValue (.tuple [.bind "cb", .bind "pb", .bind "rb"]) (callE (pfx ++ "take7") [vE "b"]) <|
  matchE (subE (vE "ca") (vE "cb"))
    [ (.literal 0,
        matchE (subE (vE "pa") (vE "pb"))
          [ (.literal 0,
              matchE (vE "ca")
                [ (.literal 7, callE (pfx ++ "bytes_eq_8") [vE "ra", vE "rb"])
                , (.wildcard, litE 1) ])
          , (.wildcard, litE 0) ])
    , (.wildcard, litE 0) ]

private def u64ToLeBody : Expr :=
  callE "UInt64::from_field" [vE "x"]

private def u64FromLeBody : Expr :=
  callE "UInt64::to_field" [vE "u"]

private def u64ToStreamBody (pfx : String) : Expr :=
  letE "u" (callE "UInt64::from_field" [vE "x"]) <|
  letE "t1" (callE (pfx ++ "cons4_u8")
    [.index (vE "u") 4, .index (vE "u") 5, .index (vE "u") 6, .index (vE "u") 7, vE "tail"]) <|
  callE (pfx ++ "cons4_u8")
    [.index (vE "u") 0, .index (vE "u") 1, .index (vE "u") 2, .index (vE "u") 3, vE "t1"]

private def u64FromStreamBody (pfx : String) (elemTy : Lower.Ty) : Expr :=
  .letValue (.tuple [.bind "c", .bind "p", .bind "r1"]) (callE (pfx ++ "take7") [vE "s"]) <|
  matchE (vE "c")
    [ (.literal 7,
        matchE (.load (vE "r1"))
          [ (listConsP elemTy (.bind "b7") (.bind "r2"),
              matchE (callE "UInt8::to_field" [vE "b7"])
                [ (.literal 0, .tuple [litE 1, vE "p", vE "r2"])
                , (.wildcard, .tuple [litE 0, litE 0, vE "s"]) ])
          , (listNilP elemTy, .tuple [litE 0, litE 0, vE "s"]) ])
    , (.wildcard, .tuple [litE 0, litE 0, vE "s"]) ]

private def u32Of4 (e0 e1 e2 e3 : Expr) : Expr :=
  callE "UInt32::from_bytes" [.array [e0, e1, e2, e3]]

private def z8Expr (z : Expr) : Expr := .array (List.replicate 8 z)

private def blake3HashLeaf33Body (pfx : String) : Expr :=
  letUnpackDigest pfx "d" (fun _ i => wVar i) <|
  letE "z" (callE "UInt8::from_field" [litE 0]) <|
  letE "z4" (u32Of4 (vE "z") (vE "z") (vE "z") (vE "z")) <|
  let b (i : Nat) : Expr := .index (vE (wVar (i / 4))) (i % 4)
  let blk : Expr := .array
    [ u32Of4 (vE "z") (b 0)  (b 1)  (b 2)
    , u32Of4 (b 3)    (b 4)  (b 5)  (b 6)
    , u32Of4 (b 7)    (b 8)  (b 9)  (b 10)
    , u32Of4 (b 11)   (b 12) (b 13) (b 14)
    , u32Of4 (b 15)   (b 16) (b 17) (b 18)
    , u32Of4 (b 19)   (b 20) (b 21) (b 22)
    , u32Of4 (b 23)   (b 24) (b 25) (b 26)
    , u32Of4 (b 27)   (b 28) (b 29) (b 30)
    , u32Of4 (b 31)   (vE "z") (vE "z") (vE "z")
    , vE "z4", vE "z4", vE "z4", vE "z4", vE "z4", vE "z4", vE "z4" ]
  letE "cv" (callE "Blake3::compress_init"
    [callE "Blake3::iv" [], blk, z8Expr (vE "z"), litE 33, litE 11]) <|
  callE "Blake3::pack_digest" [vE "cv"]

private def blake3HashNode65B0Body (pfx : String) : Expr :=
  letUnpackDigest pfx "l" (fun _ i => wVar i) <|
  letUnpackDigest pfx "r" (fun _ i => rwVar i) <|
  .letValue (.tuple [.bind "z", .bind "one"]) (callE "UInt8::from_fields" [litE 0, litE 1]) <|
  let lb (i : Nat) : Expr := .index (vE (wVar (i / 4))) (i % 4)
  let rb (i : Nat) : Expr := .index (vE (rwVar (i / 4))) (i % 4)
  let blk0 : Expr := .array
    [ u32Of4 (vE "one") (lb 0)  (lb 1)  (lb 2)
    , u32Of4 (lb 3)     (lb 4)  (lb 5)  (lb 6)
    , u32Of4 (lb 7)     (lb 8)  (lb 9)  (lb 10)
    , u32Of4 (lb 11)    (lb 12) (lb 13) (lb 14)
    , u32Of4 (lb 15)    (lb 16) (lb 17) (lb 18)
    , u32Of4 (lb 19)    (lb 20) (lb 21) (lb 22)
    , u32Of4 (lb 23)    (lb 24) (lb 25) (lb 26)
    , u32Of4 (lb 27)    (lb 28) (lb 29) (lb 30)
    , u32Of4 (lb 31)    (rb 0)  (rb 1)  (rb 2)
    , u32Of4 (rb 3)     (rb 4)  (rb 5)  (rb 6)
    , u32Of4 (rb 7)     (rb 8)  (rb 9)  (rb 10)
    , u32Of4 (rb 11)    (rb 12) (rb 13) (rb 14)
    , u32Of4 (rb 15)    (rb 16) (rb 17) (rb 18)
    , u32Of4 (rb 19)    (rb 20) (rb 21) (rb 22)
    , u32Of4 (rb 23)    (rb 24) (rb 25) (rb 26)
    , u32Of4 (rb 27)    (rb 28) (rb 29) (rb 30) ]
  letE "cv1" (callE "Blake3::compress_init"
    [callE "Blake3::iv" [], blk0, z8Expr (vE "z"), litE 64, litE 1]) <|
  .tuple [vE "cv1", rb 31]

private def blake3HashNode65Body (pfx : String) : Expr :=
  .letValue (.tuple [.bind "cv1", .bind "last_b"])
    (callE (pfx ++ "blake3_hash_node65_b0") [vE "l", vE "r"]) <|
  letE "z" (callE "UInt8::from_field" [litE 0]) <|
  letE "z4" (u32Of4 (vE "z") (vE "z") (vE "z") (vE "z")) <|
  let blk1 : Expr := .array
    [ u32Of4 (vE "last_b") (vE "z") (vE "z") (vE "z")
    , vE "z4", vE "z4", vE "z4", vE "z4", vE "z4", vE "z4", vE "z4"
    , vE "z4", vE "z4", vE "z4", vE "z4", vE "z4", vE "z4", vE "z4", vE "z4" ]
  letE "cv2" (callE "Blake3::compress_init"
    [vE "cv1", blk1, z8Expr (vE "z"), litE 1, litE 10]) <|
  callE "Blake3::pack_digest" [vE "cv2"]

private def blake3HashProj38Body (pfx : String) : Expr :=
  letUnpackDigest pfx "blk" (fun _ i => wVar i) <|
  letE "z" (callE "UInt8::from_field" [litE 0]) <|
  letE "z4" (u32Of4 (vE "z") (vE "z") (vE "z") (vE "z")) <|
  let b (i : Nat) : Expr := .index (vE (wVar (i / 4))) (i % 4)
  let m : Expr := .array
    [ u32Of4 (vE "tb") (vE "ib") (b 0)  (b 1)
    , u32Of4 (b 2)     (b 3)     (b 4)  (b 5)
    , u32Of4 (b 6)     (b 7)     (b 8)  (b 9)
    , u32Of4 (b 10)    (b 11)    (b 12) (b 13)
    , u32Of4 (b 14)    (b 15)    (b 16) (b 17)
    , u32Of4 (b 18)    (b 19)    (b 20) (b 21)
    , u32Of4 (b 22)    (b 23)    (b 24) (b 25)
    , u32Of4 (b 26)    (b 27)    (b 28) (b 29)
    , u32Of4 (b 30)    (b 31)    (vE "z") (vE "z")
    , vE "z4", vE "z4", vE "z4", vE "z4", vE "z4", vE "z4", vE "z4" ]
  letE "cv" (callE "Blake3::compress_init"
    [callE "Blake3::iv" [], m, z8Expr (vE "z"), litE 38, litE 11]) <|
  callE "Blake3::pack_digest" [vE "cv"]

private def blake3HashProj39Body (pfx : String) : Expr :=
  letUnpackDigest pfx "blk" (fun _ i => wVar i) <|
  letE "z" (callE "UInt8::from_field" [litE 0]) <|
  letE "z4" (u32Of4 (vE "z") (vE "z") (vE "z") (vE "z")) <|
  let b (i : Nat) : Expr := .index (vE (wVar (i / 4))) (i % 4)
  let m : Expr := .array
    [ u32Of4 (vE "tb") (vE "ib") (vE "cb") (b 0)
    , u32Of4 (b 1)     (b 2)     (b 3)     (b 4)
    , u32Of4 (b 5)     (b 6)     (b 7)     (b 8)
    , u32Of4 (b 9)     (b 10)    (b 11)    (b 12)
    , u32Of4 (b 13)    (b 14)    (b 15)    (b 16)
    , u32Of4 (b 17)    (b 18)    (b 19)    (b 20)
    , u32Of4 (b 21)    (b 22)    (b 23)    (b 24)
    , u32Of4 (b 25)    (b 26)    (b 27)    (b 28)
    , u32Of4 (b 29)    (b 30)    (b 31)    (vE "z")
    , vE "z4", vE "z4", vE "z4", vE "z4", vE "z4", vE "z4", vE "z4" ]
  letE "cv" (callE "Blake3::compress_init"
    [callE "Blake3::iv" [], m, z8Expr (vE "z"), litE 39, litE 11]) <|
  callE "Blake3::pack_digest" [vE "cv"]

private def blake3HashProjBody (pfx : String) : Expr :=
  .letValue (.tuple [.bind "tb", .bind "ib"])
    (callE "UInt8::from_fields" [vE "tag_byte", vE "idx"]) <|
  .letValue (.tuple [.bind "cb", .wildcard])
    (callE "UInt8::from_fields" [vE "cidx", litE 0]) <|
  matchE (vE "has_cidx")
    [ (.literal 0, callE (pfx ++ "blake3_hash_proj38") [vE "tb", vE "ib", vE "blk"])
    , (.literal 1, callE (pfx ++ "blake3_hash_proj39") [vE "tb", vE "ib", vE "cb", vE "blk"]) ]

private def words8ToU64x4Body : Expr :=
  (List.range 8).foldr (fun i acc =>
    letE (wVar i) (callE "UInt32::to_bytes" [callE "UInt32::from_field" [.index (vE "d") i]]) acc) <|
  .array
    [ .array
        [ .index (vE "w0") 0, .index (vE "w0") 1, .index (vE "w0") 2, .index (vE "w0") 3
        , .index (vE "w1") 0, .index (vE "w1") 1, .index (vE "w1") 2, .index (vE "w1") 3 ]
    , .array
        [ .index (vE "w2") 0, .index (vE "w2") 1, .index (vE "w2") 2, .index (vE "w2") 3
        , .index (vE "w3") 0, .index (vE "w3") 1, .index (vE "w3") 2, .index (vE "w3") 3 ]
    , .array
        [ .index (vE "w4") 0, .index (vE "w4") 1, .index (vE "w4") 2, .index (vE "w4") 3
        , .index (vE "w5") 0, .index (vE "w5") 1, .index (vE "w5") 2, .index (vE "w5") 3 ]
    , .array
        [ .index (vE "w6") 0, .index (vE "w6") 1, .index (vE "w6") 2, .index (vE "w6") 3
        , .index (vE "w7") 0, .index (vE "w7") 1, .index (vE "w7") 2, .index (vE "w7") 3 ] ]

private def words8ToWordP4Body : Expr :=
  seqE (callE "UInt32::from_field" [.index (vE "d") 0]) <|
  seqE (callE "UInt32::from_field" [.index (vE "d") 1]) <|
  seqE (callE "UInt32::from_field" [.index (vE "d") 2]) <|
  seqE (callE "UInt32::from_field" [.index (vE "d") 3]) <|
  seqE (callE "UInt32::from_field" [.index (vE "d") 4]) <|
  seqE (callE "UInt32::from_field" [.index (vE "d") 5]) <|
  seqE (callE "UInt32::from_field" [.index (vE "d") 6]) <|
  seqE (callE "UInt32::from_field" [.index (vE "d") 7]) <|
  .array
    [ .array [.index (vE "d") 0, .index (vE "d") 1]
    , .array [.index (vE "d") 2, .index (vE "d") 3]
    , .array [.index (vE "d") 4, .index (vE "d") 5]
    , .array [.index (vE "d") 6, .index (vE "d") 7] ]

private def b2pAdd3XorRotrBody (xName msgLo msgHi : String)
    (o0 o1 o2 o3 o4 o5 o6 o7 : String) : Expr :=
  letE "sum_lo" (addE (addE (.index (vE "a") 0) (callE "Blake2b512::lo32" [vE "b"]))
    (.index (vE xName) 0)) <|
  letE "raw_lo" (.hint (.array .field 4) (vE "sum_lo") "u32.bytes") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 0, .index (vE "raw_lo") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 1, .index (vE "raw_lo") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 2, .index (vE "raw_lo") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 3, .index (vE "raw_lo") 3]) <|
  letE "res_lo" (pack4U8Vars "r0" "r1" "r2" "r3") <|
  letE "c_lo" (divE (subE (vE "sum_lo") (vE "res_lo")) (litE 4294967296)) <|
  seqE (constrainEqE msgLo
    (mulE (mulE (vE "c_lo") (subE (vE "c_lo") (litE 1))) (subE (vE "c_lo") (litE 2))) (litE 0)) <|
  letE "sum_hi" (addE (addE (addE (.index (vE "a") 1) (callE "Blake2b512::hi32" [vE "b"]))
    (.index (vE xName) 1)) (vE "c_lo")) <|
  letE "raw_hi" (.hint (.array .field 4) (vE "sum_hi") "u32.bytes") <|
  .letValue (.tuple [.bind "x4", .bind "r4"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 4, .index (vE "raw_hi") 0]) <|
  .letValue (.tuple [.bind "x5", .bind "r5"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 5, .index (vE "raw_hi") 1]) <|
  .letValue (.tuple [.bind "x6", .bind "r6"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 6, .index (vE "raw_hi") 2]) <|
  .letValue (.tuple [.bind "x7", .bind "r7"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 7, .index (vE "raw_hi") 3]) <|
  letE "res_hi" (pack4U8Vars "r4" "r5" "r6" "r7") <|
  letE "c_hi" (divE (subE (vE "sum_hi") (vE "res_hi")) (litE 4294967296)) <|
  seqE (constrainEqE msgHi
    (mulE (mulE (vE "c_hi") (subE (vE "c_hi") (litE 1))) (subE (vE "c_hi") (litE 2))) (litE 0)) <|
  .tuple
    [ .array [vE "res_lo", vE "res_hi"]
    , .array [vE o0, vE o1, vE o2, vE o3, vE o4, vE o5, vE o6, vE o7] ]

private def b2pAdd3XorRotr32Body : Expr :=
  b2pAdd3XorRotrBody "x" "b2p add3 c_lo" "b2p add3 c_hi"
    "x4" "x5" "x6" "x7" "x0" "x1" "x2" "x3"

private def b2pAdd3XorRotr16Body : Expr :=
  b2pAdd3XorRotrBody "y" "b2p add3b c_lo" "b2p add3b c_hi"
    "x2" "x3" "x4" "x5" "x6" "x7" "x0" "x1"

private def b2pAdd3SelXorRotrBody (msgLo msgHi : String)
    (o0 o1 o2 o3 o4 o5 o6 o7 : String) : Expr :=
  letE "s2" (subE (subE (litE 1) (vE "s0")) (vE "s1")) <|
  letE "ab_lo" (addE (.index (vE "a") 0) (callE "Blake2b512::lo32" [vE "b"])) <|
  letE "sum_lo0" (addE (vE "ab_lo") (.index (vE "m0") 0)) <|
  letE "sum_lo1" (addE (vE "ab_lo") (.index (vE "m1") 0)) <|
  letE "sum_lo2" (addE (vE "ab_lo") (.index (vE "m2") 0)) <|
  letE "raw_lo" (.hint (.array .field 4)
    (addE (addE (mulE (vE "s0") (vE "sum_lo0")) (mulE (vE "s1") (vE "sum_lo1")))
          (mulE (vE "s2") (vE "sum_lo2")))
    "u32.bytes") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 0, .index (vE "raw_lo") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 1, .index (vE "raw_lo") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 2, .index (vE "raw_lo") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 3, .index (vE "raw_lo") 3]) <|
  letE "res_lo" (pack4U8Vars "r0" "r1" "r2" "r3") <|
  letE "c_lo0" (divE (subE (vE "sum_lo0") (vE "res_lo")) (litE 4294967296)) <|
  letE "c_lo1" (divE (subE (vE "sum_lo1") (vE "res_lo")) (litE 4294967296)) <|
  letE "c_lo2" (divE (subE (vE "sum_lo2") (vE "res_lo")) (litE 4294967296)) <|
  seqE (constrainEqE msgLo
    (addE (addE
      (mulE (vE "s0") (mulE (mulE (vE "c_lo0") (subE (vE "c_lo0") (litE 1))) (subE (vE "c_lo0") (litE 2))))
      (mulE (vE "s1") (mulE (mulE (vE "c_lo1") (subE (vE "c_lo1") (litE 1))) (subE (vE "c_lo1") (litE 2)))))
      (mulE (vE "s2") (mulE (mulE (vE "c_lo2") (subE (vE "c_lo2") (litE 1))) (subE (vE "c_lo2") (litE 2)))))
    (litE 0)) <|
  letE "ab_hi" (addE (.index (vE "a") 1) (callE "Blake2b512::hi32" [vE "b"])) <|
  letE "sum_hi0" (addE (addE (vE "ab_hi") (.index (vE "m0") 1)) (vE "c_lo0")) <|
  letE "sum_hi1" (addE (addE (vE "ab_hi") (.index (vE "m1") 1)) (vE "c_lo1")) <|
  letE "sum_hi2" (addE (addE (vE "ab_hi") (.index (vE "m2") 1)) (vE "c_lo2")) <|
  letE "raw_hi" (.hint (.array .field 4)
    (addE (addE (mulE (vE "s0") (vE "sum_hi0")) (mulE (vE "s1") (vE "sum_hi1")))
          (mulE (vE "s2") (vE "sum_hi2")))
    "u32.bytes") <|
  .letValue (.tuple [.bind "x4", .bind "r4"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 4, .index (vE "raw_hi") 0]) <|
  .letValue (.tuple [.bind "x5", .bind "r5"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 5, .index (vE "raw_hi") 1]) <|
  .letValue (.tuple [.bind "x6", .bind "r6"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 6, .index (vE "raw_hi") 2]) <|
  .letValue (.tuple [.bind "x7", .bind "r7"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 7, .index (vE "raw_hi") 3]) <|
  letE "res_hi" (pack4U8Vars "r4" "r5" "r6" "r7") <|
  letE "c_hi0" (divE (subE (vE "sum_hi0") (vE "res_hi")) (litE 4294967296)) <|
  letE "c_hi1" (divE (subE (vE "sum_hi1") (vE "res_hi")) (litE 4294967296)) <|
  letE "c_hi2" (divE (subE (vE "sum_hi2") (vE "res_hi")) (litE 4294967296)) <|
  seqE (constrainEqE msgHi
    (addE (addE
      (mulE (vE "s0") (mulE (mulE (vE "c_hi0") (subE (vE "c_hi0") (litE 1))) (subE (vE "c_hi0") (litE 2))))
      (mulE (vE "s1") (mulE (mulE (vE "c_hi1") (subE (vE "c_hi1") (litE 1))) (subE (vE "c_hi1") (litE 2)))))
      (mulE (vE "s2") (mulE (mulE (vE "c_hi2") (subE (vE "c_hi2") (litE 1))) (subE (vE "c_hi2") (litE 2)))))
    (litE 0)) <|
  .tuple
    [ .array [vE "res_lo", vE "res_hi"]
    , .array [vE o0, vE o1, vE o2, vE o3, vE o4, vE o5, vE o6, vE o7] ]

private def b2pAdd3SelXorRotr32Body : Expr :=
  b2pAdd3SelXorRotrBody "b2p add3s c_lo" "b2p add3s c_hi"
    "x4" "x5" "x6" "x7" "x0" "x1" "x2" "x3"

private def b2pAdd3SelXorRotr16Body : Expr :=
  b2pAdd3SelXorRotrBody "b2p add3sb c_lo" "b2p add3sb c_hi"
    "x2" "x3" "x4" "x5" "x6" "x7" "x0" "x1"

private def b2pAdd3Sel4XorRotrBody (msgLo msgHi : String)
    (o0 o1 o2 o3 o4 o5 o6 o7 : String) : Expr :=
  letE "s0" (.index (vE "sel") 0) <|
  letE "s1" (.index (vE "sel") 1) <|
  letE "s2" (.index (vE "sel") 2) <|
  letE "s3" (subE (subE (subE (litE 1) (vE "s0")) (vE "s1")) (vE "s2")) <|
  letE "m0" (.index (vE "ms") 0) <|
  letE "m1" (.index (vE "ms") 1) <|
  letE "m2" (.index (vE "ms") 2) <|
  letE "m3" (.index (vE "ms") 3) <|
  letE "ab_lo" (addE (.index (vE "a") 0) (callE "Blake2b512::lo32" [vE "b"])) <|
  letE "sum_lo0" (addE (vE "ab_lo") (.index (vE "m0") 0)) <|
  letE "sum_lo1" (addE (vE "ab_lo") (.index (vE "m1") 0)) <|
  letE "sum_lo2" (addE (vE "ab_lo") (.index (vE "m2") 0)) <|
  letE "sum_lo3" (addE (vE "ab_lo") (.index (vE "m3") 0)) <|
  letE "raw_lo" (.hint (.array .field 4)
    (addE (addE (addE (mulE (vE "s0") (vE "sum_lo0")) (mulE (vE "s1") (vE "sum_lo1")))
                (mulE (vE "s2") (vE "sum_lo2")))
          (mulE (vE "s3") (vE "sum_lo3")))
    "u32.bytes") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 0, .index (vE "raw_lo") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 1, .index (vE "raw_lo") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 2, .index (vE "raw_lo") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 3, .index (vE "raw_lo") 3]) <|
  letE "res_lo" (pack4U8Vars "r0" "r1" "r2" "r3") <|
  letE "c_lo0" (divE (subE (vE "sum_lo0") (vE "res_lo")) (litE 4294967296)) <|
  letE "c_lo1" (divE (subE (vE "sum_lo1") (vE "res_lo")) (litE 4294967296)) <|
  letE "c_lo2" (divE (subE (vE "sum_lo2") (vE "res_lo")) (litE 4294967296)) <|
  letE "c_lo3" (divE (subE (vE "sum_lo3") (vE "res_lo")) (litE 4294967296)) <|
  seqE (constrainEqE msgLo
    (addE (addE (addE
      (mulE (vE "s0") (mulE (mulE (vE "c_lo0") (subE (vE "c_lo0") (litE 1))) (subE (vE "c_lo0") (litE 2))))
      (mulE (vE "s1") (mulE (mulE (vE "c_lo1") (subE (vE "c_lo1") (litE 1))) (subE (vE "c_lo1") (litE 2)))))
      (mulE (vE "s2") (mulE (mulE (vE "c_lo2") (subE (vE "c_lo2") (litE 1))) (subE (vE "c_lo2") (litE 2)))))
      (mulE (vE "s3") (mulE (mulE (vE "c_lo3") (subE (vE "c_lo3") (litE 1))) (subE (vE "c_lo3") (litE 2)))))
    (litE 0)) <|
  letE "ab_hi" (addE (.index (vE "a") 1) (callE "Blake2b512::hi32" [vE "b"])) <|
  letE "sum_hi0" (addE (addE (vE "ab_hi") (.index (vE "m0") 1)) (vE "c_lo0")) <|
  letE "sum_hi1" (addE (addE (vE "ab_hi") (.index (vE "m1") 1)) (vE "c_lo1")) <|
  letE "sum_hi2" (addE (addE (vE "ab_hi") (.index (vE "m2") 1)) (vE "c_lo2")) <|
  letE "sum_hi3" (addE (addE (vE "ab_hi") (.index (vE "m3") 1)) (vE "c_lo3")) <|
  letE "raw_hi" (.hint (.array .field 4)
    (addE (addE (addE (mulE (vE "s0") (vE "sum_hi0")) (mulE (vE "s1") (vE "sum_hi1")))
                (mulE (vE "s2") (vE "sum_hi2")))
          (mulE (vE "s3") (vE "sum_hi3")))
    "u32.bytes") <|
  .letValue (.tuple [.bind "x4", .bind "r4"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 4, .index (vE "raw_hi") 0]) <|
  .letValue (.tuple [.bind "x5", .bind "r5"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 5, .index (vE "raw_hi") 1]) <|
  .letValue (.tuple [.bind "x6", .bind "r6"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 6, .index (vE "raw_hi") 2]) <|
  .letValue (.tuple [.bind "x7", .bind "r7"])
    (callE "UInt8::xor_check_right" [.index (vE "d") 7, .index (vE "raw_hi") 3]) <|
  letE "res_hi" (pack4U8Vars "r4" "r5" "r6" "r7") <|
  letE "c_hi0" (divE (subE (vE "sum_hi0") (vE "res_hi")) (litE 4294967296)) <|
  letE "c_hi1" (divE (subE (vE "sum_hi1") (vE "res_hi")) (litE 4294967296)) <|
  letE "c_hi2" (divE (subE (vE "sum_hi2") (vE "res_hi")) (litE 4294967296)) <|
  letE "c_hi3" (divE (subE (vE "sum_hi3") (vE "res_hi")) (litE 4294967296)) <|
  seqE (constrainEqE msgHi
    (addE (addE (addE
      (mulE (vE "s0") (mulE (mulE (vE "c_hi0") (subE (vE "c_hi0") (litE 1))) (subE (vE "c_hi0") (litE 2))))
      (mulE (vE "s1") (mulE (mulE (vE "c_hi1") (subE (vE "c_hi1") (litE 1))) (subE (vE "c_hi1") (litE 2)))))
      (mulE (vE "s2") (mulE (mulE (vE "c_hi2") (subE (vE "c_hi2") (litE 1))) (subE (vE "c_hi2") (litE 2)))))
      (mulE (vE "s3") (mulE (mulE (vE "c_hi3") (subE (vE "c_hi3") (litE 1))) (subE (vE "c_hi3") (litE 2)))))
    (litE 0)) <|
  .tuple
    [ .array [vE "res_lo", vE "res_hi"]
    , .array [vE o0, vE o1, vE o2, vE o3, vE o4, vE o5, vE o6, vE o7] ]

private def b2pAdd3Sel4XorRotr32Body : Expr :=
  b2pAdd3Sel4XorRotrBody "b2p add3s4 c_lo" "b2p add3s4 c_hi"
    "x4" "x5" "x6" "x7" "x0" "x1" "x2" "x3"

private def b2pAdd3Sel4XorRotr16Body : Expr :=
  b2pAdd3Sel4XorRotrBody "b2p add3s4b c_lo" "b2p add3s4b c_hi"
    "x2" "x3" "x4" "x5" "x6" "x7" "x0" "x1"

private def b2pAdd2XorRotr24Body : Expr :=
  letE "sum_lo" (addE (.index (vE "c") 0) (callE "Blake2b512::lo32" [vE "d"])) <|
  letE "raw_lo" (.hint (.array .field 4) (vE "sum_lo") "u32.bytes") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (callE "UInt8::xor_check_right" [.index (vE "b") 0, .index (vE "raw_lo") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (callE "UInt8::xor_check_right" [.index (vE "b") 1, .index (vE "raw_lo") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (callE "UInt8::xor_check_right" [.index (vE "b") 2, .index (vE "raw_lo") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (callE "UInt8::xor_check_right" [.index (vE "b") 3, .index (vE "raw_lo") 3]) <|
  letE "res_lo" (pack4U8Vars "r0" "r1" "r2" "r3") <|
  letE "c_lo" (divE (subE (vE "sum_lo") (vE "res_lo")) (litE 4294967296)) <|
  seqE (constrainEqE "b2p add2 c_lo"
    (mulE (vE "c_lo") (subE (vE "c_lo") (litE 1))) (litE 0)) <|
  letE "sum_hi" (addE (addE (.index (vE "c") 1) (callE "Blake2b512::hi32" [vE "d"])) (vE "c_lo")) <|
  letE "raw_hi" (.hint (.array .field 4) (vE "sum_hi") "u32.bytes") <|
  .letValue (.tuple [.bind "x4", .bind "r4"])
    (callE "UInt8::xor_check_right" [.index (vE "b") 4, .index (vE "raw_hi") 0]) <|
  .letValue (.tuple [.bind "x5", .bind "r5"])
    (callE "UInt8::xor_check_right" [.index (vE "b") 5, .index (vE "raw_hi") 1]) <|
  .letValue (.tuple [.bind "x6", .bind "r6"])
    (callE "UInt8::xor_check_right" [.index (vE "b") 6, .index (vE "raw_hi") 2]) <|
  .letValue (.tuple [.bind "x7", .bind "r7"])
    (callE "UInt8::xor_check_right" [.index (vE "b") 7, .index (vE "raw_hi") 3]) <|
  letE "res_hi" (pack4U8Vars "r4" "r5" "r6" "r7") <|
  letE "c_hi" (divE (subE (vE "sum_hi") (vE "res_hi")) (litE 4294967296)) <|
  seqE (constrainEqE "b2p add2 c_hi"
    (mulE (vE "c_hi") (subE (vE "c_hi") (litE 1))) (litE 0)) <|
  .tuple
    [ .array [vE "res_lo", vE "res_hi"]
    , .array [vE "x3", vE "x4", vE "x5", vE "x6", vE "x7", vE "x0", vE "x1", vE "x2"] ]

private def b2pAdd2XorRotr63Body : Expr :=
  letE "sum_lo" (addE (.index (vE "c") 0) (callE "Blake2b512::lo32" [vE "d"])) <|
  letE "raw_lo" (.hint (.array .field 4) (vE "sum_lo") "u32.bytes") <|
  .letValue (.tuple [.bind "p0", .bind "r0"])
    (callE "UInt8::xor_split7_check_right" [.index (vE "b") 0, .index (vE "raw_lo") 0]) <|
  .letValue (.tuple [.bind "p1", .bind "r1"])
    (callE "UInt8::xor_split7_check_right" [.index (vE "b") 1, .index (vE "raw_lo") 1]) <|
  .letValue (.tuple [.bind "p2", .bind "r2"])
    (callE "UInt8::xor_split7_check_right" [.index (vE "b") 2, .index (vE "raw_lo") 2]) <|
  .letValue (.tuple [.bind "p3", .bind "r3"])
    (callE "UInt8::xor_split7_check_right" [.index (vE "b") 3, .index (vE "raw_lo") 3]) <|
  letE "res_lo" (pack4U8Vars "r0" "r1" "r2" "r3") <|
  letE "c_lo" (divE (subE (vE "sum_lo") (vE "res_lo")) (litE 4294967296)) <|
  seqE (constrainEqE "b2p add2b c_lo"
    (mulE (vE "c_lo") (subE (vE "c_lo") (litE 1))) (litE 0)) <|
  letE "sum_hi" (addE (addE (.index (vE "c") 1) (callE "Blake2b512::hi32" [vE "d"])) (vE "c_lo")) <|
  letE "raw_hi" (.hint (.array .field 4) (vE "sum_hi") "u32.bytes") <|
  .letValue (.tuple [.bind "p4", .bind "r4"])
    (callE "UInt8::xor_split7_check_right" [.index (vE "b") 4, .index (vE "raw_hi") 0]) <|
  .letValue (.tuple [.bind "p5", .bind "r5"])
    (callE "UInt8::xor_split7_check_right" [.index (vE "b") 5, .index (vE "raw_hi") 1]) <|
  .letValue (.tuple [.bind "p6", .bind "r6"])
    (callE "UInt8::xor_split7_check_right" [.index (vE "b") 6, .index (vE "raw_hi") 2]) <|
  .letValue (.tuple [.bind "p7", .bind "r7"])
    (callE "UInt8::xor_split7_check_right" [.index (vE "b") 7, .index (vE "raw_hi") 3]) <|
  letE "res_hi" (pack4U8Vars "r4" "r5" "r6" "r7") <|
  letE "c_hi" (divE (subE (vE "sum_hi") (vE "res_hi")) (litE 4294967296)) <|
  seqE (constrainEqE "b2p add2b c_hi"
    (mulE (vE "c_hi") (subE (vE "c_hi") (litE 1))) (litE 0)) <|
  letE "rot"
    (.array
      [ callE "UInt8::join7" [vE "p7", vE "p0"]
      , callE "UInt8::join7" [vE "p0", vE "p1"]
      , callE "UInt8::join7" [vE "p1", vE "p2"]
      , callE "UInt8::join7" [vE "p2", vE "p3"]
      , callE "UInt8::join7" [vE "p3", vE "p4"]
      , callE "UInt8::join7" [vE "p4", vE "p5"]
      , callE "UInt8::join7" [vE "p5", vE "p6"]
      , callE "UInt8::join7" [vE "p6", vE "p7"] ]) <|
  .tuple [.array [vE "res_lo", vE "res_hi"], vE "rot"]

private def b2pGFnBody (pfx : String) : Expr :=
  .letValue (.tuple [.bind "a", .bind "d"])
    (callE (pfx ++ "b2p_add3_rotr32") [vE "a", vE "b", vE "x", vE "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (callE (pfx ++ "b2p_add2_rotr24") [vE "c", vE "d", vE "b"]) <|
  .letValue (.tuple [.bind "a", .bind "d"])
    (callE (pfx ++ "b2p_add3_rotr16") [vE "a", vE "b", vE "y", vE "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (callE (pfx ++ "b2p_add2_rotr63") [vE "c", vE "d", vE "b"]) <|
  .tuple [vE "a", vE "b", vE "c", vE "d"]

private def b2pRoundBody (pfx : String) : Expr :=
  .letValue (.tuple [.bind "v0", .bind "v4", .bind "v8", .bind "v12"])
    (callE (pfx ++ "b2p_g_fn")
      [.index (vE "va") 0, .index (vE "vb") 0, .index (vE "vc") 0, .index (vE "vd") 0,
       .index (vE "m") 0, .index (vE "m") 1]) <|
  .letValue (.tuple [.bind "v1", .bind "v5", .bind "v9", .bind "v13"])
    (callE (pfx ++ "b2p_g_fn")
      [.index (vE "va") 1, .index (vE "vb") 1, .index (vE "vc") 1, .index (vE "vd") 1,
       .index (vE "m") 2, .index (vE "m") 3]) <|
  .letValue (.tuple [.bind "v2", .bind "v6", .bind "v10", .bind "v14"])
    (callE (pfx ++ "b2p_g_fn")
      [.index (vE "va") 2, .index (vE "vb") 2, .index (vE "vc") 2, .index (vE "vd") 2,
       .index (vE "m") 4, .index (vE "m") 5]) <|
  .letValue (.tuple [.bind "v3", .bind "v7", .bind "v11", .bind "v15"])
    (callE (pfx ++ "b2p_g_fn")
      [.index (vE "va") 3, .index (vE "vb") 3, .index (vE "vc") 3, .index (vE "vd") 3,
       .index (vE "m") 6, .index (vE "m") 7]) <|
  .letValue (.tuple [.bind "v0", .bind "v5", .bind "v10", .bind "v15"])
    (callE (pfx ++ "b2p_g_fn")
      [vE "v0", vE "v5", vE "v10", vE "v15", .index (vE "m") 8, .index (vE "m") 9]) <|
  .letValue (.tuple [.bind "v1", .bind "v6", .bind "v11", .bind "v12"])
    (callE (pfx ++ "b2p_g_fn")
      [vE "v1", vE "v6", vE "v11", vE "v12", .index (vE "m") 10, .index (vE "m") 11]) <|
  .letValue (.tuple [.bind "v2", .bind "v7", .bind "v8", .bind "v13"])
    (callE (pfx ++ "b2p_g_fn")
      [vE "v2", vE "v7", vE "v8", vE "v13", .index (vE "m") 12, .index (vE "m") 13]) <|
  .letValue (.tuple [.bind "v3", .bind "v4", .bind "v9", .bind "v14"])
    (callE (pfx ++ "b2p_g_fn")
      [vE "v3", vE "v4", vE "v9", vE "v14", .index (vE "m") 14, .index (vE "m") 15]) <|
  .tuple
    [ .array [vE "v0", vE "v1", vE "v2", vE "v3"]
    , .array [vE "v4", vE "v5", vE "v6", vE "v7"]
    , .array [vE "v8", vE "v9", vE "v10", vE "v11"]
    , .array [vE "v12", vE "v13", vE "v14", vE "v15"] ]

private def b2pPermM (idxs : List Nat) : Expr :=
  .array (idxs.map fun i => .index (vE "m") i)

private def b2pGSelFnBody (pfx : String) : Expr :=
  .letValue (.tuple [.bind "a", .bind "d"])
    (callE (pfx ++ "b2p_add3_sel_rotr32")
      [vE "a", vE "b", vE "x0", vE "x1", vE "x2", vE "s0", vE "s1", vE "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (callE (pfx ++ "b2p_add2_rotr24") [vE "c", vE "d", vE "b"]) <|
  .letValue (.tuple [.bind "a", .bind "d"])
    (callE (pfx ++ "b2p_add3_sel_rotr16")
      [vE "a", vE "b", vE "y0", vE "y1", vE "y2", vE "s0", vE "s1", vE "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (callE (pfx ++ "b2p_add2_rotr63") [vE "c", vE "d", vE "b"]) <|
  .tuple [vE "a", vE "b", vE "c", vE "d"]

private def b2pRoundSelBody (pfx : String) : Expr :=
  .letValue (.tuple [.bind "v0", .bind "v4", .bind "v8", .bind "v12"])
    (callE (pfx ++ "b2p_g_sel_fn")
      [.index (vE "va") 0, .index (vE "vb") 0, .index (vE "vc") 0, .index (vE "vd") 0,
       .index (vE "m0") 0, .index (vE "m1") 0, .index (vE "m2") 0,
       .index (vE "m0") 1, .index (vE "m1") 1, .index (vE "m2") 1,
       vE "s0", vE "s1"]) <|
  .letValue (.tuple [.bind "v1", .bind "v5", .bind "v9", .bind "v13"])
    (callE (pfx ++ "b2p_g_sel_fn")
      [.index (vE "va") 1, .index (vE "vb") 1, .index (vE "vc") 1, .index (vE "vd") 1,
       .index (vE "m0") 2, .index (vE "m1") 2, .index (vE "m2") 2,
       .index (vE "m0") 3, .index (vE "m1") 3, .index (vE "m2") 3,
       vE "s0", vE "s1"]) <|
  .letValue (.tuple [.bind "v2", .bind "v6", .bind "v10", .bind "v14"])
    (callE (pfx ++ "b2p_g_sel_fn")
      [.index (vE "va") 2, .index (vE "vb") 2, .index (vE "vc") 2, .index (vE "vd") 2,
       .index (vE "m0") 4, .index (vE "m1") 4, .index (vE "m2") 4,
       .index (vE "m0") 5, .index (vE "m1") 5, .index (vE "m2") 5,
       vE "s0", vE "s1"]) <|
  .letValue (.tuple [.bind "v3", .bind "v7", .bind "v11", .bind "v15"])
    (callE (pfx ++ "b2p_g_sel_fn")
      [.index (vE "va") 3, .index (vE "vb") 3, .index (vE "vc") 3, .index (vE "vd") 3,
       .index (vE "m0") 6, .index (vE "m1") 6, .index (vE "m2") 6,
       .index (vE "m0") 7, .index (vE "m1") 7, .index (vE "m2") 7,
       vE "s0", vE "s1"]) <|
  .letValue (.tuple [.bind "v0", .bind "v5", .bind "v10", .bind "v15"])
    (callE (pfx ++ "b2p_g_sel_fn")
      [vE "v0", vE "v5", vE "v10", vE "v15",
       .index (vE "m0") 8, .index (vE "m1") 8, .index (vE "m2") 8,
       .index (vE "m0") 9, .index (vE "m1") 9, .index (vE "m2") 9,
       vE "s0", vE "s1"]) <|
  .letValue (.tuple [.bind "v1", .bind "v6", .bind "v11", .bind "v12"])
    (callE (pfx ++ "b2p_g_sel_fn")
      [vE "v1", vE "v6", vE "v11", vE "v12",
       .index (vE "m0") 10, .index (vE "m1") 10, .index (vE "m2") 10,
       .index (vE "m0") 11, .index (vE "m1") 11, .index (vE "m2") 11,
       vE "s0", vE "s1"]) <|
  .letValue (.tuple [.bind "v2", .bind "v7", .bind "v8", .bind "v13"])
    (callE (pfx ++ "b2p_g_sel_fn")
      [vE "v2", vE "v7", vE "v8", vE "v13",
       .index (vE "m0") 12, .index (vE "m1") 12, .index (vE "m2") 12,
       .index (vE "m0") 13, .index (vE "m1") 13, .index (vE "m2") 13,
       vE "s0", vE "s1"]) <|
  .letValue (.tuple [.bind "v3", .bind "v4", .bind "v9", .bind "v14"])
    (callE (pfx ++ "b2p_g_sel_fn")
      [vE "v3", vE "v4", vE "v9", vE "v14",
       .index (vE "m0") 14, .index (vE "m1") 14, .index (vE "m2") 14,
       .index (vE "m0") 15, .index (vE "m1") 15, .index (vE "m2") 15,
       vE "s0", vE "s1"]) <|
  .tuple
    [ .array [vE "v0", vE "v1", vE "v2", vE "v3"]
    , .array [vE "v4", vE "v5", vE "v6", vE "v7"]
    , .array [vE "v8", vE "v9", vE "v10", vE "v11"]
    , .array [vE "v12", vE "v13", vE "v14", vE "v15"] ]

private def blake2bRound3Body (pfx : String) : Expr :=
  .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
    (callE (pfx ++ "b2p_round") [vE "va", vE "vb", vE "vc", vE "vd", vE "m0"]) <|
  .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
    (callE (pfx ++ "b2p_round") [vE "va", vE "vb", vE "vc", vE "vd", vE "m1"]) <|
  callE (pfx ++ "b2p_round") [vE "va", vE "vb", vE "vc", vE "vd", vE "m2"]

private def blake2bRound4Body (pfx : String) : Expr :=
  seqE (constrainEqE "b2p sel s0 bool" (mulE (vE "s0") (subE (vE "s0") (litE 1))) (litE 0)) <|
  seqE (constrainEqE "b2p sel s1 bool" (mulE (vE "s1") (subE (vE "s1") (litE 1))) (litE 0)) <|
  seqE (constrainEqE "b2p sel s0s1" (mulE (vE "s0") (vE "s1")) (litE 0)) <|
  .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
    (callE (pfx ++ "b2p_round_sel")
      [ vE "va", vE "vb", vE "vc", vE "vd"
      , vE "m"
      , b2pPermM [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13]
      , b2pPermM [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5]
      , vE "s0", vE "s1" ]) <|
  .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
    (callE (pfx ++ "b2p_round_sel")
      [ vE "va", vE "vb", vE "vc", vE "vd"
      , b2pPermM [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]
      , b2pPermM [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9]
      , b2pPermM [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]
      , vE "s0", vE "s1" ]) <|
  .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
    (callE (pfx ++ "b2p_round_sel")
      [ vE "va", vE "vb", vE "vc", vE "vd"
      , b2pPermM [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4]
      , b2pPermM [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11]
      , vE "m"
      , vE "s0", vE "s1" ]) <|
  callE (pfx ++ "b2p_round_sel")
    [ vE "va", vE "vb", vE "vc", vE "vd"
    , b2pPermM [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8]
    , b2pPermM [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10]
    , b2pPermM [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]
    , vE "s0", vE "s1" ]

private def blake2bRound6Body (pfx : String) : Expr :=
  .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
    (callE (pfx ++ "blake2b_round3")
      [vE "va", vE "vb", vE "vc", vE "vd", vE "m0", vE "m1", vE "m2"]) <|
  callE (pfx ++ "blake2b_round3")
    [vE "va", vE "vb", vE "vc", vE "vd", vE "m3", vE "m4", vE "m5"]

private def b2pGSel4FnBody (pfx : String) : Expr :=
  .letValue (.tuple [.bind "a", .bind "d"])
    (callE (pfx ++ "b2p_add3_sel4_rotr32") [vE "a", vE "b", vE "xs", vE "sel", vE "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (callE (pfx ++ "b2p_add2_rotr24") [vE "c", vE "d", vE "b"]) <|
  .letValue (.tuple [.bind "a", .bind "d"])
    (callE (pfx ++ "b2p_add3_sel4_rotr16") [vE "a", vE "b", vE "ys", vE "sel", vE "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (callE (pfx ++ "b2p_add2_rotr63") [vE "c", vE "d", vE "b"]) <|
  .tuple [vE "a", vE "b", vE "c", vE "d"]

private def b2pRoundSel4Body (pfx : String) : Expr :=
  let mkArr (j : Nat) : Expr :=
    .array [.index (vE "m0") j, .index (vE "m1") j, .index (vE "m2") j, .index (vE "m3") j]
  .letValue (.tuple [.bind "v0", .bind "v4", .bind "v8", .bind "v12"])
    (callE (pfx ++ "b2p_g_sel4_fn")
      [.index (vE "va") 0, .index (vE "vb") 0, .index (vE "vc") 0, .index (vE "vd") 0,
       mkArr 0, mkArr 1, vE "sel"]) <|
  .letValue (.tuple [.bind "v1", .bind "v5", .bind "v9", .bind "v13"])
    (callE (pfx ++ "b2p_g_sel4_fn")
      [.index (vE "va") 1, .index (vE "vb") 1, .index (vE "vc") 1, .index (vE "vd") 1,
       mkArr 2, mkArr 3, vE "sel"]) <|
  .letValue (.tuple [.bind "v2", .bind "v6", .bind "v10", .bind "v14"])
    (callE (pfx ++ "b2p_g_sel4_fn")
      [.index (vE "va") 2, .index (vE "vb") 2, .index (vE "vc") 2, .index (vE "vd") 2,
       mkArr 4, mkArr 5, vE "sel"]) <|
  .letValue (.tuple [.bind "v3", .bind "v7", .bind "v11", .bind "v15"])
    (callE (pfx ++ "b2p_g_sel4_fn")
      [.index (vE "va") 3, .index (vE "vb") 3, .index (vE "vc") 3, .index (vE "vd") 3,
       mkArr 6, mkArr 7, vE "sel"]) <|
  .letValue (.tuple [.bind "v0", .bind "v5", .bind "v10", .bind "v15"])
    (callE (pfx ++ "b2p_g_sel4_fn")
      [vE "v0", vE "v5", vE "v10", vE "v15", mkArr 8, mkArr 9, vE "sel"]) <|
  .letValue (.tuple [.bind "v1", .bind "v6", .bind "v11", .bind "v12"])
    (callE (pfx ++ "b2p_g_sel4_fn")
      [vE "v1", vE "v6", vE "v11", vE "v12", mkArr 10, mkArr 11, vE "sel"]) <|
  .letValue (.tuple [.bind "v2", .bind "v7", .bind "v8", .bind "v13"])
    (callE (pfx ++ "b2p_g_sel4_fn")
      [vE "v2", vE "v7", vE "v8", vE "v13", mkArr 12, mkArr 13, vE "sel"]) <|
  .letValue (.tuple [.bind "v3", .bind "v4", .bind "v9", .bind "v14"])
    (callE (pfx ++ "b2p_g_sel4_fn")
      [vE "v3", vE "v4", vE "v9", vE "v14", mkArr 14, mkArr 15, vE "sel"]) <|
  .tuple
    [ .array [vE "v0", vE "v1", vE "v2", vE "v3"]
    , .array [vE "v4", vE "v5", vE "v6", vE "v7"]
    , .array [vE "v8", vE "v9", vE "v10", vE "v11"]
    , .array [vE "v12", vE "v13", vE "v14", vE "v15"] ]

private def blake2bRound3SelBody (pfx : String) : Expr :=
  seqE (constrainEqE "b2p sel4 s0 bool" (mulE (vE "s0") (subE (vE "s0") (litE 1))) (litE 0)) <|
  seqE (constrainEqE "b2p sel4 s1 bool" (mulE (vE "s1") (subE (vE "s1") (litE 1))) (litE 0)) <|
  seqE (constrainEqE "b2p sel4 s2 bool" (mulE (vE "s2") (subE (vE "s2") (litE 1))) (litE 0)) <|
  seqE (constrainEqE "b2p sel4 s0s1" (mulE (vE "s0") (vE "s1")) (litE 0)) <|
  seqE (constrainEqE "b2p sel4 s0s2" (mulE (vE "s0") (vE "s2")) (litE 0)) <|
  seqE (constrainEqE "b2p sel4 s1s2" (mulE (vE "s1") (vE "s2")) (litE 0)) <|
  letE "sel" (.array [vE "s0", vE "s1", vE "s2"]) <|
  .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
    (callE (pfx ++ "b2p_round_sel4")
      [ vE "va", vE "vb", vE "vc", vE "vd"
      , vE "m"
      , b2pPermM [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8]
      , b2pPermM [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11]
      , b2pPermM [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]
      , vE "sel" ]) <|
  .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
    (callE (pfx ++ "b2p_round_sel4")
      [ vE "va", vE "vb", vE "vc", vE "vd"
      , b2pPermM [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]
      , b2pPermM [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13]
      , b2pPermM [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10]
      , vE "m"
      , vE "sel" ]) <|
  callE (pfx ++ "b2p_round_sel4")
    [ vE "va", vE "vb", vE "vc", vE "vd"
    , b2pPermM [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4]
    , b2pPermM [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9]
    , b2pPermM [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5]
    , b2pPermM [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]
    , vE "sel" ]

private def blake2bRound6SelBody (pfx : String) : Expr :=
  seqE (constrainEqE "b2p sel6 s0 bool" (mulE (vE "s0") (subE (vE "s0") (litE 1))) (litE 0)) <|
  .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
    (callE (pfx ++ "b2p_round_sel")
      [ vE "va", vE "vb", vE "vc", vE "vd"
      , vE "m", vE "m"
      , b2pPermM [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11]
      , vE "s0", litE 0 ]) <|
  .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
    (callE (pfx ++ "b2p_round_sel")
      [ vE "va", vE "vb", vE "vc", vE "vd"
      , b2pPermM [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3], vE "m"
      , b2pPermM [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10]
      , vE "s0", litE 0 ]) <|
  .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
    (callE (pfx ++ "b2p_round_sel")
      [ vE "va", vE "vb", vE "vc", vE "vd"
      , b2pPermM [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4], vE "m"
      , b2pPermM [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5]
      , vE "s0", litE 0 ]) <|
  .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
    (callE (pfx ++ "b2p_round_sel")
      [ vE "va", vE "vb", vE "vc", vE "vd"
      , b2pPermM [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8], vE "m"
      , b2pPermM [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]
      , vE "s0", litE 0 ]) <|
  .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
    (callE (pfx ++ "b2p_round_sel")
      [ vE "va", vE "vb", vE "vc", vE "vd"
      , b2pPermM [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13], vE "m"
      , vE "m"
      , vE "s0", litE 0 ]) <|
  callE (pfx ++ "b2p_round_sel")
    [ vE "va", vE "vb", vE "vc", vE "vd"
    , b2pPermM [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9], vE "m"
    , b2pPermM [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]
    , vE "s0", litE 0 ]

private def b2pXorWordPU64Body : Expr :=
  letE "alo" (.hint (.array .field 4) (.index (vE "a") 0) "u32.bytes") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (callE "UInt8::xor_check_right" [.index (vE "h") 0, .index (vE "alo") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (callE "UInt8::xor_check_right" [.index (vE "h") 1, .index (vE "alo") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (callE "UInt8::xor_check_right" [.index (vE "h") 2, .index (vE "alo") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (callE "UInt8::xor_check_right" [.index (vE "h") 3, .index (vE "alo") 3]) <|
  seqE (constrainEqE "b2p xor alo" (pack4U8Vars "r0" "r1" "r2" "r3") (.index (vE "a") 0)) <|
  letE "ahi" (.hint (.array .field 4) (.index (vE "a") 1) "u32.bytes") <|
  .letValue (.tuple [.bind "x4", .bind "r4"])
    (callE "UInt8::xor_check_right" [.index (vE "h") 4, .index (vE "ahi") 0]) <|
  .letValue (.tuple [.bind "x5", .bind "r5"])
    (callE "UInt8::xor_check_right" [.index (vE "h") 5, .index (vE "ahi") 1]) <|
  .letValue (.tuple [.bind "x6", .bind "r6"])
    (callE "UInt8::xor_check_right" [.index (vE "h") 6, .index (vE "ahi") 2]) <|
  .letValue (.tuple [.bind "x7", .bind "r7"])
    (callE "UInt8::xor_check_right" [.index (vE "h") 7, .index (vE "ahi") 3]) <|
  seqE (constrainEqE "b2p xor ahi" (pack4U8Vars "r4" "r5" "r6" "r7") (.index (vE "a") 1)) <|
  letE "clo" (.hint (.array .field 4) (.index (vE "c") 0) "u32.bytes") <|
  .letValue (.tuple [.bind "y0", .bind "s0"])
    (callE "UInt8::xor_check_right" [vE "x0", .index (vE "clo") 0]) <|
  .letValue (.tuple [.bind "y1", .bind "s1"])
    (callE "UInt8::xor_check_right" [vE "x1", .index (vE "clo") 1]) <|
  .letValue (.tuple [.bind "y2", .bind "s2"])
    (callE "UInt8::xor_check_right" [vE "x2", .index (vE "clo") 2]) <|
  .letValue (.tuple [.bind "y3", .bind "s3"])
    (callE "UInt8::xor_check_right" [vE "x3", .index (vE "clo") 3]) <|
  seqE (constrainEqE "b2p xor clo" (pack4U8Vars "s0" "s1" "s2" "s3") (.index (vE "c") 0)) <|
  letE "chi" (.hint (.array .field 4) (.index (vE "c") 1) "u32.bytes") <|
  .letValue (.tuple [.bind "y4", .bind "s4"])
    (callE "UInt8::xor_check_right" [vE "x4", .index (vE "chi") 0]) <|
  .letValue (.tuple [.bind "y5", .bind "s5"])
    (callE "UInt8::xor_check_right" [vE "x5", .index (vE "chi") 1]) <|
  .letValue (.tuple [.bind "y6", .bind "s6"])
    (callE "UInt8::xor_check_right" [vE "x6", .index (vE "chi") 2]) <|
  .letValue (.tuple [.bind "y7", .bind "s7"])
    (callE "UInt8::xor_check_right" [vE "x7", .index (vE "chi") 3]) <|
  seqE (constrainEqE "b2p xor chi" (pack4U8Vars "s4" "s5" "s6" "s7") (.index (vE "c") 1)) <|
  .array [vE "y0", vE "y1", vE "y2", vE "y3", vE "y4", vE "y5", vE "y6", vE "y7"]

private def b2pConstU64 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Expr :=
  .letValue (.tuple [.bind "cb0", .bind "cb1"]) (callE "UInt8::from_fields" [litE b0, litE b1]) <|
  .letValue (.tuple [.bind "cb2", .bind "cb3"]) (callE "UInt8::from_fields" [litE b2, litE b3]) <|
  .letValue (.tuple [.bind "cb4", .bind "cb5"]) (callE "UInt8::from_fields" [litE b4, litE b5]) <|
  .letValue (.tuple [.bind "cb6", .bind "cb7"]) (callE "UInt8::from_fields" [litE b6, litE b7]) <|
  .array [vE "cb0", vE "cb1", vE "cb2", vE "cb3", vE "cb4", vE "cb5", vE "cb6", vE "cb7"]

private def b2pMuxByte (b nb : Nat) : Expr :=
  addE (litE b) (mulE (vE "is_last") (subE (litE nb) (litE b)))

private def b2pMuxIv6Body : Expr :=
  .letValue (.tuple [.bind "cb0", .bind "cb1"])
    (callE "UInt8::from_fields" [b2pMuxByte 0x6b 0x94, b2pMuxByte 0xbd 0x42]) <|
  .letValue (.tuple [.bind "cb2", .bind "cb3"])
    (callE "UInt8::from_fields" [b2pMuxByte 0x41 0xbe, b2pMuxByte 0xfb 0x04]) <|
  .letValue (.tuple [.bind "cb4", .bind "cb5"])
    (callE "UInt8::from_fields" [b2pMuxByte 0xab 0x54, b2pMuxByte 0xd9 0x26]) <|
  .letValue (.tuple [.bind "cb6", .bind "cb7"])
    (callE "UInt8::from_fields" [b2pMuxByte 0x83 0x7c, b2pMuxByte 0x1f 0xe0]) <|
  .array [vE "cb0", vE "cb1", vE "cb2", vE "cb3", vE "cb4", vE "cb5", vE "cb6", vE "cb7"]

private def b2pXorIvField7Body : Expr :=
  letE "raw" (.hint (.array .field 8) (vE "t") "bytes_le") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (callE "UInt8::xor_check_right" [.index (vE "ivw") 0, .index (vE "raw") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (callE "UInt8::xor_check_right" [.index (vE "ivw") 1, .index (vE "raw") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (callE "UInt8::xor_check_right" [.index (vE "ivw") 2, .index (vE "raw") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (callE "UInt8::xor_check_right" [.index (vE "ivw") 3, .index (vE "raw") 3]) <|
  .letValue (.tuple [.bind "x4", .bind "r4"])
    (callE "UInt8::xor_check_right" [.index (vE "ivw") 4, .index (vE "raw") 4]) <|
  .letValue (.tuple [.bind "x5", .bind "r5"])
    (callE "UInt8::xor_check_right" [.index (vE "ivw") 5, .index (vE "raw") 5]) <|
  .letValue (.tuple [.bind "x6", .bind "r6"])
    (callE "UInt8::xor_check_right" [.index (vE "ivw") 6, .index (vE "raw") 6]) <|
  seqE (constrainEqE "b2p xor iv field7"
    (pack7U8Vars "r0" "r1" "r2" "r3" "r4" "r5" "r6") (vE "t")) <|
  .array [vE "x0", vE "x1", vE "x2", vE "x3", vE "x4", vE "x5", vE "x6", .index (vE "ivw") 7]

private def b2pXorConstU64 (vNm : String) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Expr :=
  .letValue (.tuple [.bind "xc0", .bind "xr0"]) (callE "UInt8::xor_check_right" [.index (vE vNm) 0, litE b0]) <|
  .letValue (.tuple [.bind "xc1", .bind "xr1"]) (callE "UInt8::xor_check_right" [.index (vE vNm) 1, litE b1]) <|
  .letValue (.tuple [.bind "xc2", .bind "xr2"]) (callE "UInt8::xor_check_right" [.index (vE vNm) 2, litE b2]) <|
  .letValue (.tuple [.bind "xc3", .bind "xr3"]) (callE "UInt8::xor_check_right" [.index (vE vNm) 3, litE b3]) <|
  .letValue (.tuple [.bind "xc4", .bind "xr4"]) (callE "UInt8::xor_check_right" [.index (vE vNm) 4, litE b4]) <|
  .letValue (.tuple [.bind "xc5", .bind "xr5"]) (callE "UInt8::xor_check_right" [.index (vE vNm) 5, litE b5]) <|
  .letValue (.tuple [.bind "xc6", .bind "xr6"]) (callE "UInt8::xor_check_right" [.index (vE vNm) 6, litE b6]) <|
  .letValue (.tuple [.bind "xc7", .bind "xr7"]) (callE "UInt8::xor_check_right" [.index (vE vNm) 7, litE b7]) <|
  .array [vE "xc0", vE "xc1", vE "xc2", vE "xc3", vE "xc4", vE "xc5", vE "xc6", vE "xc7"]

private def b2m16FinalizeExpr (pfx : String) : Expr :=
  letE "o0" (callE (pfx ++ "b2p_xor_wordp_u64") [.index (vE "hl") 0, .index (vE "va") 0, .index (vE "vc") 0]) <|
  letE "o1" (callE (pfx ++ "b2p_xor_wordp_u64") [.index (vE "hl") 1, .index (vE "va") 1, .index (vE "vc") 1]) <|
  letE "o2" (callE (pfx ++ "b2p_xor_wordp_u64") [.index (vE "hl") 2, .index (vE "va") 2, .index (vE "vc") 2]) <|
  letE "o3" (callE (pfx ++ "b2p_xor_wordp_u64") [.index (vE "hl") 3, .index (vE "va") 3, .index (vE "vc") 3]) <|
  letE "o4" (callE "Blake2b512::u64_xor" [callE "Blake2b512::u64_xor" [.index (vE "hh") 0, .index (vE "vb") 0], .index (vE "vd") 0]) <|
  letE "o5" (callE "Blake2b512::u64_xor" [callE "Blake2b512::u64_xor" [.index (vE "hh") 1, .index (vE "vb") 1], .index (vE "vd") 1]) <|
  letE "o6" (callE "Blake2b512::u64_xor" [callE "Blake2b512::u64_xor" [.index (vE "hh") 2, .index (vE "vb") 2], .index (vE "vd") 2]) <|
  letE "o7" (callE "Blake2b512::u64_xor" [callE "Blake2b512::u64_xor" [.index (vE "hh") 3, .index (vE "vb") 3], .index (vE "vd") 3]) <|
  .tuple
    [ .array
        [ callE "Blake2b512::lo32" [vE "o0"], callE "Blake2b512::hi32" [vE "o0"]
        , callE "Blake2b512::lo32" [vE "o1"], callE "Blake2b512::hi32" [vE "o1"]
        , callE "Blake2b512::lo32" [vE "o2"], callE "Blake2b512::hi32" [vE "o2"]
        , callE "Blake2b512::lo32" [vE "o3"], callE "Blake2b512::hi32" [vE "o3"] ]
    , .array
        [ callE "Blake2b512::lo32" [vE "o4"], callE "Blake2b512::hi32" [vE "o4"]
        , callE "Blake2b512::lo32" [vE "o5"], callE "Blake2b512::hi32" [vE "o5"]
        , callE "Blake2b512::lo32" [vE "o6"], callE "Blake2b512::hi32" [vE "o6"]
        , callE "Blake2b512::lo32" [vE "o7"], callE "Blake2b512::hi32" [vE "o7"] ] ]

private def b2m16RoundsExpr (b2Rounds : Nat) (pfx : String) (tail : Expr) : Expr :=
  match b2Rounds with
  | 3 =>
    .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
      (callE (pfx ++ "blake2b_round3_sel")
        [vE "va", vE "vb", vE "vc", vE "vd", vE "m", litE 1, litE 0, litE 0]) <|
    .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
      (callE (pfx ++ "blake2b_round3_sel")
        [vE "va", vE "vb", vE "vc", vE "vd", vE "m", litE 0, litE 1, litE 0]) <|
    .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
      (callE (pfx ++ "blake2b_round3_sel")
        [vE "va", vE "vb", vE "vc", vE "vd", vE "m", litE 0, litE 0, litE 1]) <|
    .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
      (callE (pfx ++ "blake2b_round3_sel")
        [vE "va", vE "vb", vE "vc", vE "vd", vE "m", litE 0, litE 0, litE 0]) <|
    tail
  | 6 =>
    .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
      (callE (pfx ++ "blake2b_round6_sel")
        [vE "va", vE "vb", vE "vc", vE "vd", vE "m", litE 1]) <|
    .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
      (callE (pfx ++ "blake2b_round6_sel")
        [vE "va", vE "vb", vE "vc", vE "vd", vE "m", litE 0]) <|
    tail
  | 12 =>
    let step (mExpr : Expr) (k : Expr) : Expr :=
      .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
        (callE (pfx ++ "b2p_round") [vE "va", vE "vb", vE "vc", vE "vd", mExpr]) k
    step (vE "m") <|
    step (b2pPermM [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]) <|
    step (b2pPermM [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4]) <|
    step (b2pPermM [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8]) <|
    step (b2pPermM [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13]) <|
    step (b2pPermM [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9]) <|
    step (b2pPermM [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11]) <|
    step (b2pPermM [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10]) <|
    step (b2pPermM [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5]) <|
    step (b2pPermM [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]) <|
    step (vE "m") <|
    step (b2pPermM [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]) <|
    tail
  | _ =>
    .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
      (callE (pfx ++ "blake2b_round4")
        [vE "va", vE "vb", vE "vc", vE "vd", vE "m", litE 1, litE 0]) <|
    .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
      (callE (pfx ++ "blake2b_round4")
        [vE "va", vE "vb", vE "vc", vE "vd", vE "m", litE 0, litE 1]) <|
    .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
      (callE (pfx ++ "blake2b_round4")
        [vE "va", vE "vb", vE "vc", vE "vd", vE "m", litE 0, litE 0]) <|
    tail

private def b2m16Compress64With (pfx : String) (roundsTail : Expr) : Expr :=
  letE "hl" (callE (pfx ++ "words8_to_u64x4") [vE "h_lo"]) <|
  letE "hh" (callE (pfx ++ "words8_to_u64x4") [vE "h_hi"]) <|
  letE "p0" (callE (pfx ++ "words8_to_wordp4") [vE "m0"]) <|
  letE "p1" (callE (pfx ++ "words8_to_wordp4") [vE "m1"]) <|
  letE "p2" (callE (pfx ++ "words8_to_wordp4") [vE "m2"]) <|
  letE "p3" (callE (pfx ++ "words8_to_wordp4") [vE "m3"]) <|
  letE "iv" (callE "Blake2b512::iv" []) <|
  letE "v12" (callE (pfx ++ "b2p_xor_iv_field7") [.index (vE "iv") 4, vE "t_lo"]) <|
  letE "v13" (callE (pfx ++ "b2p_xor_iv_field7") [.index (vE "iv") 5, vE "t_hi"]) <|
  seqE (constrainEqE "b2m16 is_last bool"
    (mulE (vE "is_last") (subE (vE "is_last") (litE 1))) (litE 0)) <|
  letE "v14" b2pMuxIv6Body <|
  letE "v15" (.index (vE "iv") 7) <|
  letE "m"
    (.array
      [ .index (vE "p0") 0, .index (vE "p0") 1, .index (vE "p0") 2, .index (vE "p0") 3
      , .index (vE "p1") 0, .index (vE "p1") 1, .index (vE "p1") 2, .index (vE "p1") 3
      , .index (vE "p2") 0, .index (vE "p2") 1, .index (vE "p2") 2, .index (vE "p2") 3
      , .index (vE "p3") 0, .index (vE "p3") 1, .index (vE "p3") 2, .index (vE "p3") 3 ]) <|
  letE "va"
    (.array
      [ .array [.index (vE "h_lo") 0, .index (vE "h_lo") 1]
      , .array [.index (vE "h_lo") 2, .index (vE "h_lo") 3]
      , .array [.index (vE "h_lo") 4, .index (vE "h_lo") 5]
      , .array [.index (vE "h_lo") 6, .index (vE "h_lo") 7] ]) <|
  letE "vb" (vE "hh") <|
  letE "vc"
    (.array
      [ .array [litE 0xf3bcc908, litE 0x6a09e667]
      , .array [litE 0x84caa73b, litE 0xbb67ae85]
      , .array [litE 0xfe94f82b, litE 0x3c6ef372]
      , .array [litE 0x5f1d36f1, litE 0xa54ff53a] ]) <|
  letE "vd" (.array [vE "v12", vE "v13", vE "v14", vE "v15"]) <|
  roundsTail

private def b2m16Compress64Body (pfx : String) (b2Rounds : Nat := 4) : Expr :=
  b2m16Compress64With pfx (b2m16RoundsExpr b2Rounds pfx (b2m16FinalizeExpr pfx))

private def pack16BytesModBody : Expr :=
  seqE (callE "UInt8::from_fields" [vE "b0", vE "b1"]) <|
  seqE (callE "UInt8::from_fields" [vE "b2", vE "b3"]) <|
  seqE (callE "UInt8::from_fields" [vE "b4", vE "b5"]) <|
  seqE (callE "UInt8::from_fields" [vE "b6", vE "b7"]) <|
  seqE (callE "UInt8::from_fields" [vE "b8", vE "b9"]) <|
  seqE (callE "UInt8::from_fields" [vE "b10", vE "b11"]) <|
  seqE (callE "UInt8::from_fields" [vE "b12", vE "b13"]) <|
  seqE (callE "UInt8::from_fields" [vE "b14", vE "b15"]) <|
  let pack4 (a b c d : String) : Expr :=
    addE (vE a) (mulE (litE 256)
      (addE (vE b) (mulE (litE 256) (addE (vE c) (mulE (litE 256) (vE d))))))
  .tuple
    [ pack4 "b0" "b1" "b2" "b3"
    , pack4 "b4" "b5" "b6" "b7"
    , pack4 "b8" "b9" "b10" "b11"
    , pack4 "b12" "b13" "b14" "b15" ]

/-- All `BytesPrim` function definitions parameterized by BLAKE2b round unroll factor
`b2Rounds ∈ {3, 4, 6, 12}` (default `4`). -/
def bytesPrimFunctionsWith (b2Rounds : Nat := 4) : List Fn :=
  [ { name := "word_to_u8s", params := [("w", .field)], result := .array u8Ty 4
      isInline := false, body := wordToU8sBody }
  , { name := "cons4_u8"
      params := [("b0", u8Ty), ("b1", u8Ty), ("b2", u8Ty), ("b3", u8Ty), ("tail", byteStreamTy)]
      result := byteStreamTy, isInline := false, body := cons4U8Body u8Ty }
  , { name := "addr_eq_tail", params := [("a", addressRefTy), ("b", addressRefTy)]
      result := .field, isInline := false, body := addrEqTailBody }
  , { name := "addr_eq", params := [("a", addressRefTy), ("b", addressRefTy)]
      result := .field, isInline := false, body := addrEqBody "" }
  , { name := "digest_words_eq", params := [("a", digestWordsTy), ("b", digestWordsTy)]
      result := .field, isInline := false, body := digestWordsEqBody }
  , { name := "byte_crumbs4", params := [("b", .field)]
      result := .tuple [.field, .field, .field, .field], isInline := false
      body := byteCrumbs4Body }
  , { name := "digest_to_addr", params := [("d", digestWordsTy)]
      result := addressRefTy, isInline := false, body := digestToAddrBody "" }
  , { name := "addr_to_digest", params := [("a", addressRefTy)]
      result := digestWordsTy, isInline := false, body := addrToDigestBody }
  , { name := "prepend_digest", params := [("d", digestWordsTy), ("tail", byteStreamTy)]
      result := byteStreamTy, isInline := false, body := prependDigestBody "" }
  , { name := "digest_to_stream", params := [("d", digestWordsTy)]
      result := byteStreamTy, isInline := false, body := digestToStreamBody "" u8Ty }
  , { name := "addr_to_stream", params := [("a", addressRefTy)]
      result := byteStreamTy, isInline := false, body := addrToStreamBody }
  , { name := "take7", params := [("s", byteStreamTy)]
      result := .tuple [.field, .field, byteStreamTy], isInline := false
      body := take7Body u8Ty }
  , { name := "bytes_eq_8", params := [("a", byteStreamTy), ("b", byteStreamTy)]
      result := .field, isInline := false, body := bytesEq8Body "" }
  , { name := "u64_to_le", params := [("x", .field)]
      result := u64Ty, isInline := false, body := u64ToLeBody }
  , { name := "u64_from_le", params := [("u", u64Ty)]
      result := .field, isInline := false, body := u64FromLeBody }
  , { name := "u64_to_stream", params := [("x", .field), ("tail", byteStreamTy)]
      result := byteStreamTy, isInline := false, body := u64ToStreamBody "" }
  , { name := "u64_from_stream", params := [("s", byteStreamTy)]
      result := .tuple [.field, .field, byteStreamTy], isInline := false
      body := u64FromStreamBody "" u8Ty }
  , { name := "blake3_hash_leaf33", params := [("d", digestWordsTy)]
      result := digestWordsTy, isInline := false, body := blake3HashLeaf33Body "" }
  , { name := "blake3_hash_node65_b0", params := [("l", digestWordsTy), ("r", digestWordsTy)]
      result := .tuple [.array u32Ty 8, u8Ty], isInline := false
      body := blake3HashNode65B0Body "" }
  , { name := "blake3_hash_node65", params := [("l", digestWordsTy), ("r", digestWordsTy)]
      result := digestWordsTy, isInline := false, body := blake3HashNode65Body "" }
  , { name := "blake3_hash_proj38"
      params := [("tb", u8Ty), ("ib", u8Ty), ("blk", digestWordsTy)]
      result := digestWordsTy, isInline := false, body := blake3HashProj38Body "" }
  , { name := "blake3_hash_proj39"
      params := [("tb", u8Ty), ("ib", u8Ty), ("cb", u8Ty), ("blk", digestWordsTy)]
      result := digestWordsTy, isInline := false, body := blake3HashProj39Body "" }
  , { name := "blake3_hash_proj"
      params := [("tag_byte", .field), ("idx", .field), ("has_cidx", .field),
                 ("cidx", .field), ("blk", digestWordsTy)]
      result := digestWordsTy, isInline := false, body := blake3HashProjBody "" }
  , { name := "words8_to_u64x4"
      params := [("d", digestWordsTy)]
      result := .array u64Ty 4, isInline := true, body := words8ToU64x4Body }
  , { name := "words8_to_wordp4"
      params := [("d", digestWordsTy)]
      result := wordP4Ty, isInline := true, body := words8ToWordP4Body }
  , { name := "b2p_add3_rotr32"
      params := [("a", wordPTy), ("b", u64Ty), ("x", wordPTy), ("d", u64Ty)]
      result := .tuple [wordPTy, u64Ty], isInline := true, body := b2pAdd3XorRotr32Body }
  , { name := "b2p_add2_rotr24"
      params := [("c", wordPTy), ("d", u64Ty), ("b", u64Ty)]
      result := .tuple [wordPTy, u64Ty], isInline := true, body := b2pAdd2XorRotr24Body }
  , { name := "b2p_add3_rotr16"
      params := [("a", wordPTy), ("b", u64Ty), ("y", wordPTy), ("d", u64Ty)]
      result := .tuple [wordPTy, u64Ty], isInline := true, body := b2pAdd3XorRotr16Body }
  , { name := "b2p_add2_rotr63"
      params := [("c", wordPTy), ("d", u64Ty), ("b", u64Ty)]
      result := .tuple [wordPTy, u64Ty], isInline := true, body := b2pAdd2XorRotr63Body }
  , { name := "b2p_g_fn"
      params := [("a", wordPTy), ("b", u64Ty), ("c", wordPTy), ("d", u64Ty),
                 ("x", wordPTy), ("y", wordPTy)]
      result := .tuple [wordPTy, u64Ty, wordPTy, u64Ty], isInline := true
      body := b2pGFnBody "" }
  , { name := "b2p_round"
      params := [("va", wordP4Ty), ("vb", u64x4Ty), ("vc", wordP4Ty), ("vd", u64x4Ty),
                 ("m", block128PTy)]
      result := .tuple [wordP4Ty, u64x4Ty, wordP4Ty, u64x4Ty], isInline := true
      body := b2pRoundBody "" }
  , { name := "b2p_add3_sel_rotr32"
      params := [("a", wordPTy), ("b", u64Ty), ("m0", wordPTy), ("m1", wordPTy),
                 ("m2", wordPTy), ("s0", .field), ("s1", .field), ("d", u64Ty)]
      result := .tuple [wordPTy, u64Ty], isInline := true, body := b2pAdd3SelXorRotr32Body }
  , { name := "b2p_add3_sel_rotr16"
      params := [("a", wordPTy), ("b", u64Ty), ("m0", wordPTy), ("m1", wordPTy),
                 ("m2", wordPTy), ("s0", .field), ("s1", .field), ("d", u64Ty)]
      result := .tuple [wordPTy, u64Ty], isInline := true, body := b2pAdd3SelXorRotr16Body }
  , { name := "b2p_g_sel_fn"
      params := [("a", wordPTy), ("b", u64Ty), ("c", wordPTy), ("d", u64Ty),
                 ("x0", wordPTy), ("x1", wordPTy), ("x2", wordPTy),
                 ("y0", wordPTy), ("y1", wordPTy), ("y2", wordPTy),
                 ("s0", .field), ("s1", .field)]
      result := .tuple [wordPTy, u64Ty, wordPTy, u64Ty], isInline := true
      body := b2pGSelFnBody "" }
  , { name := "b2p_round_sel"
      params := [("va", wordP4Ty), ("vb", u64x4Ty), ("vc", wordP4Ty), ("vd", u64x4Ty),
                 ("m0", block128PTy), ("m1", block128PTy), ("m2", block128PTy),
                 ("s0", .field), ("s1", .field)]
      result := .tuple [wordP4Ty, u64x4Ty, wordP4Ty, u64x4Ty], isInline := true
      body := b2pRoundSelBody "" }
  , { name := "blake2b_round3"
      params := [("va", wordP4Ty), ("vb", u64x4Ty), ("vc", wordP4Ty), ("vd", u64x4Ty),
                 ("m0", block128PTy), ("m1", block128PTy), ("m2", block128PTy)]
      result := .tuple [wordP4Ty, u64x4Ty, wordP4Ty, u64x4Ty], isInline := true
      body := blake2bRound3Body "" }
  , { name := "blake2b_round4"
      params := [("va", wordP4Ty), ("vb", u64x4Ty), ("vc", wordP4Ty), ("vd", u64x4Ty),
                 ("m", block128PTy), ("s0", .field), ("s1", .field)]
      result := .tuple [wordP4Ty, u64x4Ty, wordP4Ty, u64x4Ty], isInline := false
      body := blake2bRound4Body "" }
  , { name := "blake2b_round6"
      params := [("va", wordP4Ty), ("vb", u64x4Ty), ("vc", wordP4Ty), ("vd", u64x4Ty),
                 ("m0", block128PTy), ("m1", block128PTy), ("m2", block128PTy),
                 ("m3", block128PTy), ("m4", block128PTy), ("m5", block128PTy)]
      result := .tuple [wordP4Ty, u64x4Ty, wordP4Ty, u64x4Ty], isInline := false
      body := blake2bRound6Body "" }
  , { name := "b2p_add3_sel4_rotr32"
      params := [("a", wordPTy), ("b", u64Ty), ("ms", wordP4Ty),
                 ("sel", .array .field 3), ("d", u64Ty)]
      result := .tuple [wordPTy, u64Ty], isInline := true, body := b2pAdd3Sel4XorRotr32Body }
  , { name := "b2p_add3_sel4_rotr16"
      params := [("a", wordPTy), ("b", u64Ty), ("ms", wordP4Ty),
                 ("sel", .array .field 3), ("d", u64Ty)]
      result := .tuple [wordPTy, u64Ty], isInline := true, body := b2pAdd3Sel4XorRotr16Body }
  , { name := "b2p_g_sel4_fn"
      params := [("a", wordPTy), ("b", u64Ty), ("c", wordPTy), ("d", u64Ty),
                 ("xs", wordP4Ty), ("ys", wordP4Ty), ("sel", .array .field 3)]
      result := .tuple [wordPTy, u64Ty, wordPTy, u64Ty], isInline := true
      body := b2pGSel4FnBody "" }
  , { name := "b2p_round_sel4"
      params := [("va", wordP4Ty), ("vb", u64x4Ty), ("vc", wordP4Ty), ("vd", u64x4Ty),
                 ("m0", block128PTy), ("m1", block128PTy), ("m2", block128PTy), ("m3", block128PTy),
                 ("sel", .array .field 3)]
      result := .tuple [wordP4Ty, u64x4Ty, wordP4Ty, u64x4Ty], isInline := true
      body := b2pRoundSel4Body "" }
  , { name := "blake2b_round3_sel"
      params := [("va", wordP4Ty), ("vb", u64x4Ty), ("vc", wordP4Ty), ("vd", u64x4Ty),
                 ("m", block128PTy), ("s0", .field), ("s1", .field), ("s2", .field)]
      result := .tuple [wordP4Ty, u64x4Ty, wordP4Ty, u64x4Ty], isInline := false
      body := blake2bRound3SelBody "" }
  , { name := "blake2b_round6_sel"
      params := [("va", wordP4Ty), ("vb", u64x4Ty), ("vc", wordP4Ty), ("vd", u64x4Ty),
                 ("m", block128PTy), ("s0", .field)]
      result := .tuple [wordP4Ty, u64x4Ty, wordP4Ty, u64x4Ty], isInline := false
      body := blake2bRound6SelBody "" }
  , { name := "b2p_xor_iv_field7"
      params := [("ivw", u64Ty), ("t", .field)]
      result := u64Ty, isInline := true, body := b2pXorIvField7Body }
  , { name := "b2p_xor_wordp_u64"
      params := [("h", u64Ty), ("a", wordPTy), ("c", wordPTy)]
      result := u64Ty, isInline := true, body := b2pXorWordPU64Body }
  , { name := "b2m16_compress64"
      params := [("h_lo", digestWordsTy), ("h_hi", digestWordsTy),
                 ("m0", digestWordsTy), ("m1", digestWordsTy),
                 ("m2", digestWordsTy), ("m3", digestWordsTy),
                 ("t_lo", .field), ("t_hi", .field), ("is_last", .field)]
      result := .tuple [digestWordsTy, digestWordsTy], isInline := false
      body := b2m16Compress64Body "" b2Rounds }
  , { name := "pack_16bytes_mod"
      params := [("b0", .field), ("b1", .field), ("b2", .field), ("b3", .field),
                 ("b4", .field), ("b5", .field), ("b6", .field), ("b7", .field),
                 ("b8", .field), ("b9", .field), ("b10", .field), ("b11", .field),
                 ("b12", .field), ("b13", .field), ("b14", .field), ("b15", .field)]
      result := .tuple [.field, .field, .field, .field], isInline := false
      body := pack16BytesModBody } ]

def bytesPrimFunctions : List Fn := bytesPrimFunctionsWith 4

/-- Formal Aiur module `BytesPrim` parameterized by BLAKE2b round unroll factor (`3|4|6|12`). -/
def bytesPrimModuleWith (b2Rounds : Nat := 4) : Aiur.Modules.Program Nat :=
  { modules := [{
      name := "BytesPrim"
      body := .definitions { program := { functions := bytesPrimFunctionsWith b2Rounds } } }] }

/-- Formal Aiur module `BytesPrim` exporting all verified bulk-bytes, address, BLAKE3, and
BLAKE2b chips (default `b2Rounds = 4`). -/
def bytesPrimModule : Aiur.Modules.Program Nat := bytesPrimModuleWith 4

/-- Every `BytesPrim` function body is strictly plain (`Lower.isPlainExpr = true`). -/
theorem bytesPrimFunctions_plain :
    ∀ f ∈ bytesPrimFunctions, isPlainExpr f.body = true := by
  decide

/-! ## Section 3: Elaborated Bodies, Computable World Checker & Base Contracts -/

private def toFieldExpr {F : Type} [Field F] (e : Expr) : Aiur.Generic.Expr F :=
  e.map (Nat.cast : Nat → F)

private theorem isPlainExpr_toFieldExpr {F : Type} [Field F] {e : Expr}
    (h : isPlainExpr e = true) :
    isPlainExpr (toFieldExpr (F := F) e) = true := by
  unfold toFieldExpr
  rw [isPlainExpr_map]
  exact h

/-- Expected elaborated `(qualifiedName, paramNames, body)` entries for all 23 `BytesPrim`
functions in a prepared `Generic.Source F`. -/
def expectedBytesPrimFns {F : Type} [Field F] :
    List (String × List String × Aiur.Generic.Expr F) :=
  [ ("BytesPrim::word_to_u8s", ["w"], toFieldExpr wordToU8sBody)
  , ("BytesPrim::cons4_u8", ["b0", "b1", "b2", "b3", "tail"], toFieldExpr (cons4U8Body .field))
  , ("BytesPrim::addr_eq_tail", ["a", "b"], toFieldExpr addrEqTailBody)
  , ("BytesPrim::addr_eq", ["a", "b"], toFieldExpr (addrEqBody "BytesPrim::"))
  , ("BytesPrim::digest_words_eq", ["a", "b"], toFieldExpr digestWordsEqBody)
  , ("BytesPrim::byte_crumbs4", ["b"], toFieldExpr byteCrumbs4Body)
  , ("BytesPrim::digest_to_addr", ["d"], toFieldExpr (digestToAddrBody "BytesPrim::"))
  , ("BytesPrim::addr_to_digest", ["a"], toFieldExpr addrToDigestBody)
  , ("BytesPrim::prepend_digest", ["d", "tail"], toFieldExpr (prependDigestBody "BytesPrim::"))
  , ("BytesPrim::digest_to_stream", ["d"], toFieldExpr (digestToStreamBody "BytesPrim::" .field))
  , ("BytesPrim::addr_to_stream", ["a"], toFieldExpr addrToStreamBody)
  , ("BytesPrim::take7", ["s"], toFieldExpr (take7Body .field))
  , ("BytesPrim::bytes_eq_8", ["a", "b"], toFieldExpr (bytesEq8Body "BytesPrim::"))
  , ("BytesPrim::u64_to_le", ["x"], toFieldExpr u64ToLeBody)
  , ("BytesPrim::u64_from_le", ["u"], toFieldExpr u64FromLeBody)
  , ("BytesPrim::u64_to_stream", ["x", "tail"], toFieldExpr (u64ToStreamBody "BytesPrim::"))
  , ("BytesPrim::u64_from_stream", ["s"], toFieldExpr (u64FromStreamBody "BytesPrim::" .field))
  , ("BytesPrim::blake3_hash_leaf33", ["d"], toFieldExpr (blake3HashLeaf33Body "BytesPrim::"))
  , ("BytesPrim::blake3_hash_node65_b0", ["l", "r"], toFieldExpr (blake3HashNode65B0Body "BytesPrim::"))
  , ("BytesPrim::blake3_hash_node65", ["l", "r"], toFieldExpr (blake3HashNode65Body "BytesPrim::"))
  , ("BytesPrim::blake3_hash_proj38", ["tb", "ib", "blk"], toFieldExpr (blake3HashProj38Body "BytesPrim::"))
  , ("BytesPrim::blake3_hash_proj39", ["tb", "ib", "cb", "blk"], toFieldExpr (blake3HashProj39Body "BytesPrim::"))
  , ("BytesPrim::blake3_hash_proj", ["tag_byte", "idx", "has_cidx", "cidx", "blk"],
      toFieldExpr (blake3HashProjBody "BytesPrim::"))
  , ("BytesPrim::words8_to_u64x4", ["d"], toFieldExpr words8ToU64x4Body)
  , ("BytesPrim::words8_to_wordp4", ["d"], toFieldExpr words8ToWordP4Body)
  , ("BytesPrim::b2p_add3_rotr32", ["a", "b", "x", "d"], toFieldExpr b2pAdd3XorRotr32Body)
  , ("BytesPrim::b2p_add2_rotr24", ["c", "d", "b"], toFieldExpr b2pAdd2XorRotr24Body)
  , ("BytesPrim::b2p_add3_rotr16", ["a", "b", "y", "d"], toFieldExpr b2pAdd3XorRotr16Body)
  , ("BytesPrim::b2p_add2_rotr63", ["c", "d", "b"], toFieldExpr b2pAdd2XorRotr63Body)
  , ("BytesPrim::b2p_g_fn", ["a", "b", "c", "d", "x", "y"], toFieldExpr (b2pGFnBody "BytesPrim::"))
  , ("BytesPrim::b2p_round", ["va", "vb", "vc", "vd", "m"], toFieldExpr (b2pRoundBody "BytesPrim::"))
  , ("BytesPrim::b2p_add3_sel_rotr32", ["a", "b", "m0", "m1", "m2", "s0", "s1", "d"],
      toFieldExpr b2pAdd3SelXorRotr32Body)
  , ("BytesPrim::b2p_add3_sel_rotr16", ["a", "b", "m0", "m1", "m2", "s0", "s1", "d"],
      toFieldExpr b2pAdd3SelXorRotr16Body)
  , ("BytesPrim::b2p_g_sel_fn",
      ["a", "b", "c", "d", "x0", "x1", "x2", "y0", "y1", "y2", "s0", "s1"],
      toFieldExpr (b2pGSelFnBody "BytesPrim::"))
  , ("BytesPrim::b2p_round_sel", ["va", "vb", "vc", "vd", "m0", "m1", "m2", "s0", "s1"],
      toFieldExpr (b2pRoundSelBody "BytesPrim::"))
  , ("BytesPrim::blake2b_round3", ["va", "vb", "vc", "vd", "m0", "m1", "m2"],
      toFieldExpr (blake2bRound3Body "BytesPrim::"))
  , ("BytesPrim::blake2b_round4", ["va", "vb", "vc", "vd", "m", "s0", "s1"],
      toFieldExpr (blake2bRound4Body "BytesPrim::"))
  , ("BytesPrim::blake2b_round6", ["va", "vb", "vc", "vd", "m0", "m1", "m2", "m3", "m4", "m5"],
      toFieldExpr (blake2bRound6Body "BytesPrim::"))
  , ("BytesPrim::b2p_add3_sel4_rotr32", ["a", "b", "ms", "sel", "d"],
      toFieldExpr b2pAdd3Sel4XorRotr32Body)
  , ("BytesPrim::b2p_add3_sel4_rotr16", ["a", "b", "ms", "sel", "d"],
      toFieldExpr b2pAdd3Sel4XorRotr16Body)
  , ("BytesPrim::b2p_g_sel4_fn", ["a", "b", "c", "d", "xs", "ys", "sel"],
      toFieldExpr (b2pGSel4FnBody "BytesPrim::"))
  , ("BytesPrim::b2p_round_sel4", ["va", "vb", "vc", "vd", "m0", "m1", "m2", "m3", "sel"],
      toFieldExpr (b2pRoundSel4Body "BytesPrim::"))
  , ("BytesPrim::blake2b_round3_sel", ["va", "vb", "vc", "vd", "m", "s0", "s1", "s2"],
      toFieldExpr (blake2bRound3SelBody "BytesPrim::"))
  , ("BytesPrim::blake2b_round6_sel", ["va", "vb", "vc", "vd", "m", "s0"],
      toFieldExpr (blake2bRound6SelBody "BytesPrim::"))
  , ("BytesPrim::b2p_xor_iv_field7", ["ivw", "t"], toFieldExpr b2pXorIvField7Body)
  , ("BytesPrim::b2p_xor_wordp_u64", ["h", "a", "c"], toFieldExpr b2pXorWordPU64Body)
  , ("BytesPrim::pack_16bytes_mod",
      ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7",
       "b8", "b9", "b10", "b11", "b12", "b13", "b14", "b15"],
      toFieldExpr pack16BytesModBody) ]

private def checkFnBody {F : Type} [Field F] [DecidableEq F] (s : Generic.Source F)
    (nm : String) (ps : List String) (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? nm with
  | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
  | none => false

/-- Check `BytesPrim::b2m16_compress64` matches one of the four certified round-unroll bodies
(`b2Rounds ∈ {4, 3, 6, 12}`). -/
def checkB2m16Compress64 {F : Type} [Field F] [DecidableEq F] (s : Generic.Source F) : Bool :=
  let ps := ["h_lo", "h_hi", "m0", "m1", "m2", "m3", "t_lo", "t_hi", "is_last"]
  checkFnBody s "BytesPrim::b2m16_compress64" ps (toFieldExpr (b2m16Compress64Body "BytesPrim::" 4)) ||
  checkFnBody s "BytesPrim::b2m16_compress64" ps (toFieldExpr (b2m16Compress64Body "BytesPrim::" 3)) ||
  checkFnBody s "BytesPrim::b2m16_compress64" ps (toFieldExpr (b2m16Compress64Body "BytesPrim::" 6)) ||
  checkFnBody s "BytesPrim::b2m16_compress64" ps (toFieldExpr (b2m16Compress64Body "BytesPrim::" 12))

/-- Computable table check for `UInt8::raw_bit_decomposition` (`byte_inputs => byte_bits`). -/
def checkU8BitDecompTable {F : Type} [Field F] [DecidableEq F] (s : Generic.Source F) : Bool :=
  checkNoFunction s "UInt8::raw_bit_decomposition" &&
  checkMap s "UInt8::raw_bit_decomposition" "UInt8::byte_inputs" "UInt8::byte_bits" &&
  checkTable s "UInt8::byte_inputs"
    ((List.range 256).map fun (x : Nat) => .tuple [.field (x : F)]) &&
  checkTable s "UInt8::byte_bits"
    ((List.range 256).map fun (x : Nat) =>
      .tuple ((List.range 8).map fun i => .field (((x / 2 ^ i) % 2 : Nat) : F)))

/-- Computable check that all `BytesPrim::*` elaborated functions (including one of the
certified `b2m16_compress64` round-unroll variants) are bound in `s`. -/
def checkBytesPrimFunctions {F : Type} [Field F] [DecidableEq F] (s : Generic.Source F) : Bool :=
  ((expectedBytesPrimFns (F := F)).all fun entry =>
    decide (entry.1.toList.head? ≠ some '$') &&
    checkFnBody s entry.1 entry.2.1 entry.2.2) &&
  checkB2m16Compress64 s

/-- Complete computable world check for `BytesPrim`: verifies `UInt8` tables (including
`raw_bit_decomposition`), `UInt32`, `UInt64`, `Blake3`, `IxVMIO`, and all 23 `BytesPrim::*`
elaborated bodies. -/
def checkBytesPrimWorld {F : Type} [Field F] [DecidableEq F] (s : Generic.Source F) : Bool :=
  checkTables s &&
  checkU8BitDecompTable s &&
  checkU32Functions s &&
  checkU64Functions s &&
  checkBlake3World s &&
  checkBlake2b512World s &&
  checkIxvmIOFunctions s &&
  checkBytesPrimFunctions s


end IxCC.AiurBackend.BytesPrimSpec
