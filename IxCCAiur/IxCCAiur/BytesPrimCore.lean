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

private def b2m16Compress64Body (pfx : String) : Expr :=
  letE "hl" (callE (pfx ++ "words8_to_u64x4") [vE "h_lo"]) <|
  letE "hh" (callE (pfx ++ "words8_to_u64x4") [vE "h_hi"]) <|
  letE "q0" (callE (pfx ++ "words8_to_u64x4") [vE "m0"]) <|
  letE "q1" (callE (pfx ++ "words8_to_u64x4") [vE "m1"]) <|
  letE "q2" (callE (pfx ++ "words8_to_u64x4") [vE "m2"]) <|
  letE "q3" (callE (pfx ++ "words8_to_u64x4") [vE "m3"]) <|
  letE "tl" (callE "UInt64::from_field" [vE "t_lo"]) <|
  letE "th" (callE "UInt64::from_field" [vE "t_hi"]) <|
  letE "out" (callE "Blake2b512::compress"
    [ .array
        [ .index (vE "hl") 0, .index (vE "hl") 1, .index (vE "hl") 2, .index (vE "hl") 3
        , .index (vE "hh") 0, .index (vE "hh") 1, .index (vE "hh") 2, .index (vE "hh") 3 ]
    , .array
        [ .index (vE "q0") 0, .index (vE "q0") 1, .index (vE "q0") 2, .index (vE "q0") 3
        , .index (vE "q1") 0, .index (vE "q1") 1, .index (vE "q1") 2, .index (vE "q1") 3
        , .index (vE "q2") 0, .index (vE "q2") 1, .index (vE "q2") 2, .index (vE "q2") 3
        , .index (vE "q3") 0, .index (vE "q3") 1, .index (vE "q3") 2, .index (vE "q3") 3 ]
    , vE "tl", vE "th", vE "is_last" ]) <|
  .tuple
    [ .array
        [ callE "Blake2b512::lo32" [.index (vE "out") 0]
        , callE "Blake2b512::hi32" [.index (vE "out") 0]
        , callE "Blake2b512::lo32" [.index (vE "out") 1]
        , callE "Blake2b512::hi32" [.index (vE "out") 1]
        , callE "Blake2b512::lo32" [.index (vE "out") 2]
        , callE "Blake2b512::hi32" [.index (vE "out") 2]
        , callE "Blake2b512::lo32" [.index (vE "out") 3]
        , callE "Blake2b512::hi32" [.index (vE "out") 3] ]
    , .array
        [ callE "Blake2b512::lo32" [.index (vE "out") 4]
        , callE "Blake2b512::hi32" [.index (vE "out") 4]
        , callE "Blake2b512::lo32" [.index (vE "out") 5]
        , callE "Blake2b512::hi32" [.index (vE "out") 5]
        , callE "Blake2b512::lo32" [.index (vE "out") 6]
        , callE "Blake2b512::hi32" [.index (vE "out") 6]
        , callE "Blake2b512::lo32" [.index (vE "out") 7]
        , callE "Blake2b512::hi32" [.index (vE "out") 7] ] ]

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

/-- All 23 `BytesPrim` function definitions. -/
def bytesPrimFunctions : List Fn :=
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
      result := .array u64Ty 4, isInline := false, body := words8ToU64x4Body }
  , { name := "b2m16_compress64"
      params := [("h_lo", digestWordsTy), ("h_hi", digestWordsTy),
                 ("m0", digestWordsTy), ("m1", digestWordsTy),
                 ("m2", digestWordsTy), ("m3", digestWordsTy),
                 ("t_lo", .field), ("t_hi", .field), ("is_last", .field)]
      result := .tuple [digestWordsTy, digestWordsTy], isInline := false
      body := b2m16Compress64Body "" }
  , { name := "pack_16bytes_mod"
      params := [("b0", .field), ("b1", .field), ("b2", .field), ("b3", .field),
                 ("b4", .field), ("b5", .field), ("b6", .field), ("b7", .field),
                 ("b8", .field), ("b9", .field), ("b10", .field), ("b11", .field),
                 ("b12", .field), ("b13", .field), ("b14", .field), ("b15", .field)]
      result := .tuple [.field, .field, .field, .field], isInline := false
      body := pack16BytesModBody } ]

/-- Formal Aiur module `BytesPrim` exporting all 23 verified bulk-bytes, address, and
fixed-width BLAKE3 chips. -/
def bytesPrimModule : Aiur.Modules.Program Nat :=
  { modules := [{
      name := "BytesPrim"
      body := .definitions { program := { functions := bytesPrimFunctions } } }] }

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
  , ("BytesPrim::b2m16_compress64",
      ["h_lo", "h_hi", "m0", "m1", "m2", "m3", "t_lo", "t_hi", "is_last"],
      toFieldExpr (b2m16Compress64Body "BytesPrim::"))
  , ("BytesPrim::pack_16bytes_mod",
      ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7",
       "b8", "b9", "b10", "b11", "b12", "b13", "b14", "b15"],
      toFieldExpr pack16BytesModBody) ]

private def checkFnBody {F : Type} [Field F] [DecidableEq F] (s : Generic.Source F)
    (nm : String) (ps : List String) (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? nm with
  | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
  | none => false

/-- Computable table check for `UInt8::raw_bit_decomposition` (`byte_inputs => byte_bits`). -/
def checkU8BitDecompTable {F : Type} [Field F] [DecidableEq F] (s : Generic.Source F) : Bool :=
  checkNoFunction s "UInt8::raw_bit_decomposition" &&
  checkMap s "UInt8::raw_bit_decomposition" "UInt8::byte_inputs" "UInt8::byte_bits" &&
  checkTable s "UInt8::byte_inputs"
    ((List.range 256).map fun (x : Nat) => .tuple [.field (x : F)]) &&
  checkTable s "UInt8::byte_bits"
    ((List.range 256).map fun (x : Nat) =>
      .tuple ((List.range 8).map fun i => .field (((x / 2 ^ i) % 2 : Nat) : F)))

/-- Computable check that all 23 `BytesPrim::*` elaborated functions are bound in `s`. -/
def checkBytesPrimFunctions {F : Type} [Field F] [DecidableEq F] (s : Generic.Source F) : Bool :=
  (expectedBytesPrimFns (F := F)).all fun entry =>
    decide (entry.1.toList.head? ≠ some '$') &&
    checkFnBody s entry.1 entry.2.1 entry.2.2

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
