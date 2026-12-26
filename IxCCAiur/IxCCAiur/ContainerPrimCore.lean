import IxCCAiur.KernelPrimCore
import Aiur.Library.Option

/-! # Pure ASTs & World Checker for `ContainerPrim` (`IxCCAiur.ContainerPrimCore`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.ContainerPrimSpec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn isPlainExpr isPlainList isPlainArms isPlainExpr_map
   letE seqE vE litE callE addE subE matchE assertion)
open IxCC.AiurBackend.World (checkNoFunction checkMap checkTable)
open IxCC.AiurBackend.WitnessIO (u8Ty)

/-- Source-level Formal Aiur type alias for 32-byte address pointers (`Bytes::AddressRef`). -/
def addrRefTy : Lower.Ty := .named "Bytes::AddressRef" []

/-- Monomorphized nominal enum symbol for `ContainerPrim::Idx16Node<V>`. -/
def idx16NodeEnum (valTy : Aiur.Generic.Ty) : String :=
  (Aiur.Generic.Instance.mk "ContainerPrim::Idx16Node" [valTy]).symbol

/-- Monomorphized nominal enum symbol for `ContainerPrim::AddrBucket<V>`. -/
def addrBucketEnum (valTy : Aiur.Generic.Ty) : String :=
  (Aiur.Generic.Instance.mk "ContainerPrim::AddrBucket" [valTy]).symbol

/-- Monomorphized nominal enum symbol for `ContainerPrim::RadixNode<V>`. -/
def radixNodeEnum (valTy : Aiur.Generic.Ty) : String :=
  (Aiur.Generic.Instance.mk "ContainerPrim::RadixNode" [valTy]).symbol

/-- Monomorphized symbol of a 1-parameter generic `ContainerPrim` function. -/
def genericFnSym (fnName : String) (valTy : Aiur.Generic.Ty) : String :=
  (Aiur.Generic.Instance.mk fnName [valTy]).symbol


/-! ## Section 2: Standalone Formal Aiur Module `ContainerPrim` -/

section ContainerPrimBodies

private def mulE (a b : Expr) : Expr := .binary .mul a b

private def pV : Lower.Ty := .param "V"
private def pT : Lower.Ty := .param "T"
private def listTyV : Lower.Ty := .named "Lists::List" [pV]
private def optTyV : Lower.Ty := .named "Options::Option" [pV]
private def idx16NodeTy (qual : String → String) : Lower.Ty := .named (qual "Idx16Node") [pV]
private def idx16PtrTy (qual : String → String) : Lower.Ty := .ptr (idx16NodeTy qual)
private def idx16BranchTy (qual : String → String) : Lower.Ty :=
  .array (.ptr (.array (idx16PtrTy qual) 4)) 4
private def addrBucketTy (qual : String → String) : Lower.Ty := .named (qual "AddrBucket") [pV]
private def addrBucketPtrTy (qual : String → String) : Lower.Ty := .ptr (addrBucketTy qual)
private def radixNodeTy (qual : String → String) : Lower.Ty := .named (qual "RadixNode") [pV]
private def radixPtrTy (qual : String → String) : Lower.Ty := .ptr (radixNodeTy qual)
private def radixBranchTy (qual : String → String) : Lower.Ty :=
  .array (.ptr (.array (radixPtrTy qual) 4)) 4
private def quadPtrT : Lower.Ty := .ptr (.array pT 4)

/-- Nominal enum declarations of `ContainerPrim`: `Idx16Node<V>`, `AddrBucket<V>`, `RadixNode<V>`. -/
def containerPrimEnums : List Aiur.Generic.EnumDecl :=
  [ { name := "Idx16Node"
      typeParams := ["V"]
      constructors :=
        [ { name := "Empty", fields := [] }
        , { name := "Leaf", fields := [.field, pV] }
        , { name := "Branch", fields := [idx16BranchTy id] } ] }
  , { name := "AddrBucket"
      typeParams := ["V"]
      constructors :=
        [ { name := "Nil", fields := [] }
        , { name := "Cons", fields := [addrRefTy, pV, addrBucketPtrTy id] } ] }
  , { name := "RadixNode"
      typeParams := ["V"]
      constructors :=
        [ { name := "Empty", fields := [] }
        , { name := "Leaf", fields := [addrRefTy, pV] }
        , { name := "Branch", fields := [radixBranchTy id] }
        , { name := "Bucket", fields := [addrBucketPtrTy id] } ] } ]

/-! ### Shared 4×4 Radix & Byte/U16/Address Chip Bodies -/

/-- `ContainerPrim::pick4<T>(q: [T; 4], b0: Field, b1: Field) -> T`. -/
def cpPick4Body : Expr :=
  .letValue (.tuple [.bind "p0", .bind "p1"])
    (matchE (vE "b0")
      [ (.literal 0, .tuple [.index (vE "q") 0, .index (vE "q") 2])
      , (.wildcard, .tuple [.index (vE "q") 1, .index (vE "q") 3]) ]) <|
  matchE (vE "b1")
    [ (.literal 0, vE "p0")
    , (.wildcard, vE "p1") ]

/-- `ContainerPrim::set4<T>(q: [T; 4], b0: Field, b1: Field, v: T) -> [T; 4]`. -/
def cpSet4Body : Expr :=
  .letValue (.tuple [.bind "a0", .bind "a1", .bind "a2", .bind "a3"])
    (matchE (vE "b0")
      [ (.literal 0, .tuple [vE "v", .index (vE "q") 1, vE "v", .index (vE "q") 3])
      , (.wildcard, .tuple [.index (vE "q") 0, vE "v", .index (vE "q") 2, vE "v"]) ]) <|
  matchE (vE "b1")
    [ (.literal 0, .array [vE "a0", vE "a1", .index (vE "q") 2, .index (vE "q") 3])
    , (.wildcard, .array [.index (vE "q") 0, .index (vE "q") 1, vE "a2", vE "a3"]) ]

/-- `ContainerPrim::branch_pick<T>(qs: [&[T; 4]; 4], nib: [Field; 4]) -> T`. -/
def cpBranchPickBody (qual : String → String) : Expr :=
  letE "qp" (.call (qual "pick4") (some [quadPtrT])
    [vE "qs", .index (vE "nib") 2, .index (vE "nib") 3]) <|
  .call (qual "pick4") (some [pT])
    [.load (vE "qp"), .index (vE "nib") 0, .index (vE "nib") 1]

/-- `ContainerPrim::branch_set<T>(qs: [&[T; 4]; 4], nib: [Field; 4], v: T) -> [&[T; 4]; 4]`. -/
def cpBranchSetBody (qual : String → String) : Expr :=
  letE "qp" (.call (qual "pick4") (some [quadPtrT])
    [vE "qs", .index (vE "nib") 2, .index (vE "nib") 3]) <|
  letE "qn" (.store (.call (qual "set4") (some [pT])
    [.load (vE "qp"), .index (vE "nib") 0, .index (vE "nib") 1, vE "v"])) <|
  .call (qual "set4") (some [quadPtrT])
    [vE "qs", .index (vE "nib") 2, .index (vE "nib") 3, vE "qn"]

/-- `ContainerPrim::nibble_bits(b0: UInt8::U8, b1: UInt8::U8, depth: Field) -> [Field; 4]`. -/
def cpNibbleBitsBody : Expr :=
  .letValue (.tuple [.bind "byte", .bind "hi"])
    (matchE (vE "depth")
      [ (.literal 0, .tuple [vE "b0", litE 0])
      , (.literal 1, .tuple [vE "b0", litE 1])
      , (.literal 2, .tuple [vE "b1", litE 0])
      , (.wildcard, .tuple [vE "b1", litE 1]) ]) <|
  letE "bits" (callE "UInt8::bit_decomposition" [vE "byte"]) <|
  matchE (vE "hi")
    [ (.literal 0, .array [.index (vE "bits") 0, .index (vE "bits") 1,
                           .index (vE "bits") 2, .index (vE "bits") 3])
    , (.wildcard, .array [.index (vE "bits") 4, .index (vE "bits") 5,
                          .index (vE "bits") 6, .index (vE "bits") 7]) ]

/-- `ContainerPrim::split_u16(idx: Field) -> (UInt8::U8, UInt8::U8)`:
checks `idx < 65536` and returns `(idx % 256, idx / 256)` via existing `"bytes_le"` hint
and 1 `UInt8::from_fields` pair lookup. -/
def cpSplitU16Body : Expr :=
  letE "raw" (.hint (.array .field 8) (vE "idx") "bytes_le") <|
  .letValue (.tuple [.bind "lo", .bind "hi"])
    (callE "UInt8::from_fields" [.index (vE "raw") 0, .index (vE "raw") 1]) <|
  seqE (.builtin (.assertEq (assertion "split_u16: recomposition failed"))
    [addE (callE "UInt8::to_field" [vE "lo"])
       (mulE (litE 256) (callE "UInt8::to_field" [vE "hi"])), vE "idx"]) <|
  .tuple [vE "lo", vE "hi"]

/-- `ContainerPrim::addr_head2(key: Bytes::AddressRef) -> (UInt8::U8, UInt8::U8)`. -/
def cpAddrHead2Body : Expr :=
  letE "arr" (.load (vE "key")) <|
  .tuple [.index (vE "arr") 0, .index (vE "arr") 1]

/-- `ContainerPrim::word32_to_bytes4(w: Field) -> [UInt8::U8; 4]`:
checks `w < 2^32` and returns its 4 little-endian checked `UInt8::U8` bytes using
existing `"bytes_le"` hint and 2 `UInt8::from_fields` lookups (zero `UInt32` dependency). -/
def cpWord32ToBytes4Body : Expr :=
  letE "raw" (.hint (.array .field 8) (vE "w") "bytes_le") <|
  .letValue (.tuple [.bind "b0", .bind "b1"])
    (callE "UInt8::from_fields" [.index (vE "raw") 0, .index (vE "raw") 1]) <|
  .letValue (.tuple [.bind "b2", .bind "b3"])
    (callE "UInt8::from_fields" [.index (vE "raw") 2, .index (vE "raw") 3]) <|
  letE "rec"
    (addE
      (addE
        (addE (callE "UInt8::to_field" [vE "b0"])
          (mulE (litE 256) (callE "UInt8::to_field" [vE "b1"])))
        (mulE (litE 65536) (callE "UInt8::to_field" [vE "b2"])))
      (mulE (litE 16777216) (callE "UInt8::to_field" [vE "b3"]))) <|
  seqE (.builtin (.assertEq (assertion "word32_to_bytes4: recomposition failed"))
    [vE "rec", vE "w"]) <|
  .array [vE "b0", vE "b1", vE "b2", vE "b3"]

/-- `ContainerPrim::addr_of_words8(w0..w7: Field) -> Bytes::AddressRef`:
packs 8 little-endian 32-bit `Field` words (`DigestWords`) into a canonical `Bytes::AddressRef`. -/
def cpAddrOfWords8Body (qual : String → String) : Expr :=
  letE "a0" (callE (qual "word32_to_bytes4") [vE "w0"]) <|
  letE "a1" (callE (qual "word32_to_bytes4") [vE "w1"]) <|
  letE "a2" (callE (qual "word32_to_bytes4") [vE "w2"]) <|
  letE "a3" (callE (qual "word32_to_bytes4") [vE "w3"]) <|
  letE "a4" (callE (qual "word32_to_bytes4") [vE "w4"]) <|
  letE "a5" (callE (qual "word32_to_bytes4") [vE "w5"]) <|
  letE "a6" (callE (qual "word32_to_bytes4") [vE "w6"]) <|
  letE "a7" (callE (qual "word32_to_bytes4") [vE "w7"]) <|
  .store (.array
    [ .index (vE "a0") 0, .index (vE "a0") 1, .index (vE "a0") 2, .index (vE "a0") 3
    , .index (vE "a1") 0, .index (vE "a1") 1, .index (vE "a1") 2, .index (vE "a1") 3
    , .index (vE "a2") 0, .index (vE "a2") 1, .index (vE "a2") 2, .index (vE "a2") 3
    , .index (vE "a3") 0, .index (vE "a3") 1, .index (vE "a3") 2, .index (vE "a3") 3
    , .index (vE "a4") 0, .index (vE "a4") 1, .index (vE "a4") 2, .index (vE "a4") 3
    , .index (vE "a5") 0, .index (vE "a5") 1, .index (vE "a5") 2, .index (vE "a5") 3
    , .index (vE "a6") 0, .index (vE "a6") 1, .index (vE "a6") 2, .index (vE "a6") 3
    , .index (vE "a7") 0, .index (vE "a7") 1, .index (vE "a7") 2, .index (vE "a7") 3 ])

/-! ### Memoized `IdxTable` Chip Bodies (`Lists::List<V>`) -/

/-- `ContainerPrim::idx_nil<V>() -> Lists::List<V>`. -/
def cpIdxNilBody : Expr :=
  .store (.construct "Lists::Node" (some [pV]) "Nil" [])

/-- `ContainerPrim::idx_cons<V>(hd: V, tl: Lists::List<V>) -> Lists::List<V>`. -/
def cpIdxConsBody : Expr :=
  .store (.construct "Lists::Node" (some [pV]) "Cons" [vE "hd", vE "tl"])

/-- `ContainerPrim::idx_drop<V>(list: Lists::List<V>, n: Field) -> Lists::List<V>`:
total memoized drop keeping `list` fixed across recursion (`O(N)` rows across `Q` queries). -/
def cpIdxDropBody (qual : String → String) : Expr :=
  matchE (vE "n")
    [ (.literal 0, vE "list")
    , (.wildcard,
       matchE (.load (.call (qual "idx_drop") (some [pV]) [vE "list", subE (vE "n") (litE 1)]))
         [ (.construct (.named "Lists::Node" [pV]) "Nil" [],
            .store (.construct "Lists::Node" (some [pV]) "Nil" []))
         , (.construct (.named "Lists::Node" [pV]) "Cons" [.wildcard, .bind "rest"],
            vE "rest") ]) ]

/-- `ContainerPrim::idx_lookup<V>(list: Lists::List<V>, idx: Field) -> Options::Option<V>`. -/
def cpIdxLookupBody (qual : String → String) : Expr :=
  matchE (.load (.call (qual "idx_drop") (some [pV]) [vE "list", vE "idx"]))
    [ (.construct (.named "Lists::Node" [pV]) "Nil" [],
       .construct "Options::Option" (some [pV]) "None" [])
    , (.construct (.named "Lists::Node" [pV]) "Cons" [.bind "v", .wildcard],
       .construct "Options::Option" (some [pV]) "Some" [vE "v"]) ]

/-- `ContainerPrim::idx_lookup_or_default<V>(list: Lists::List<V>, idx: Field, default: V) -> V`. -/
def cpIdxLookupOrDefaultBody (qual : String → String) : Expr :=
  matchE (.load (.call (qual "idx_drop") (some [pV]) [vE "list", vE "idx"]))
    [ (.construct (.named "Lists::Node" [pV]) "Nil" [], vE "default")
    , (.construct (.named "Lists::Node" [pV]) "Cons" [.bind "v", .wildcard], vE "v") ]

/-! ### 16-Way Static Radix `Idx16Table` Chip Bodies (`&Idx16Node<V>`) -/

/-- `ContainerPrim::idx16_empty<V>() -> &Idx16Node<V>`. -/
def cpIdx16EmptyBody (qual : String → String) : Expr :=
  .store (.construct (qual "Idx16Node") (some [pV]) "Empty" [])

/-- `ContainerPrim::idx16_get_go<V>(node, idx, b0, b1, depth) -> Options::Option<V>`. -/
def cpIdx16GetGoBody (qual : String → String) : Expr :=
  matchE (.load (vE "node"))
    [ (.construct (idx16NodeTy qual) "Empty" [],
       .construct "Options::Option" (some [pV]) "None" [])
    , (.construct (idx16NodeTy qual) "Leaf" [.bind "ek", .bind "ev"],
       matchE (subE (vE "ek") (vE "idx"))
         [ (.literal 0, .construct "Options::Option" (some [pV]) "Some" [vE "ev"])
         , (.wildcard, .construct "Options::Option" (some [pV]) "None" []) ])
    , (.construct (idx16NodeTy qual) "Branch" [.bind "qs"],
       letE "nib" (callE (qual "nibble_bits") [vE "b0", vE "b1", vE "depth"]) <|
       letE "child" (.call (qual "branch_pick") (some [idx16PtrTy qual]) [vE "qs", vE "nib"]) <|
       .call (qual "idx16_get_go") (some [pV])
         [vE "child", vE "idx", vE "b0", vE "b1", addE (vE "depth") (litE 1)]) ]

/-- `ContainerPrim::idx16_get<V>(node: &Idx16Node<V>, idx: Field) -> Options::Option<V>`. -/
def cpIdx16GetBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "b0", .bind "b1"]) (callE (qual "split_u16") [vE "idx"]) <|
  .call (qual "idx16_get_go") (some [pV]) [vE "node", vE "idx", vE "b0", vE "b1", litE 0]

/-- `ContainerPrim::idx16_mk_branch<V>(ek, ev, eb0, eb1, depth) -> [&[&Idx16Node<V>; 4]; 4]`. -/
def cpIdx16MkBranchBody (qual : String → String) : Expr :=
  letE "e" (.store (.construct (qual "Idx16Node") (some [pV]) "Empty" [])) <|
  letE "eq" (.store (.array [vE "e", vE "e", vE "e", vE "e"])) <|
  letE "nib" (callE (qual "nibble_bits") [vE "eb0", vE "eb1", vE "depth"]) <|
  .call (qual "branch_set") (some [idx16PtrTy qual])
    [.array [vE "eq", vE "eq", vE "eq", vE "eq"], vE "nib",
     .store (.construct (qual "Idx16Node") (some [pV]) "Leaf" [vE "ek", vE "ev"])]

/-- `ContainerPrim::idx16_split_leaf<V>(ek, ev, idx, val, b0, b1, depth) -> &Idx16Node<V>`. -/
def cpIdx16SplitLeafBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "eb0", .bind "eb1"]) (callE (qual "split_u16") [vE "ek"]) <|
  letE "qs" (.call (qual "idx16_mk_branch") (some [pV])
    [vE "ek", vE "ev", vE "eb0", vE "eb1", vE "depth"]) <|
  .call (qual "idx16_set_go") (some [pV])
    [.store (.construct (qual "Idx16Node") (some [pV]) "Branch" [vE "qs"]),
     vE "idx", vE "val", vE "b0", vE "b1", vE "depth"]

/-- `ContainerPrim::idx16_set_go<V>(node, idx, val, b0, b1, depth) -> &Idx16Node<V>`. -/
def cpIdx16SetGoBody (qual : String → String) : Expr :=
  matchE (.load (vE "node"))
    [ (.construct (idx16NodeTy qual) "Empty" [],
       .store (.construct (qual "Idx16Node") (some [pV]) "Leaf" [vE "idx", vE "val"]))
    , (.construct (idx16NodeTy qual) "Leaf" [.bind "ek", .bind "ev"],
       matchE (subE (vE "ek") (vE "idx"))
         [ (.literal 0,
            .store (.construct (qual "Idx16Node") (some [pV]) "Leaf" [vE "idx", vE "val"]))
         , (.wildcard,
            .call (qual "idx16_split_leaf") (some [pV])
              [vE "ek", vE "ev", vE "idx", vE "val", vE "b0", vE "b1", vE "depth"]) ])
    , (.construct (idx16NodeTy qual) "Branch" [.bind "qs"],
       letE "nib" (callE (qual "nibble_bits") [vE "b0", vE "b1", vE "depth"]) <|
       letE "old_c" (.call (qual "branch_pick") (some [idx16PtrTy qual]) [vE "qs", vE "nib"]) <|
       letE "new_c" (.call (qual "idx16_set_go") (some [pV])
         [vE "old_c", vE "idx", vE "val", vE "b0", vE "b1", addE (vE "depth") (litE 1)]) <|
       .store (.construct (qual "Idx16Node") (some [pV]) "Branch"
         [.call (qual "branch_set") (some [idx16PtrTy qual]) [vE "qs", vE "nib", vE "new_c"]])) ]

/-- `ContainerPrim::idx16_set<V>(node: &Idx16Node<V>, idx: Field, val: V) -> &Idx16Node<V>`. -/
def cpIdx16SetBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "b0", .bind "b1"]) (callE (qual "split_u16") [vE "idx"]) <|
  .call (qual "idx16_set_go") (some [pV]) [vE "node", vE "idx", vE "val", vE "b0", vE "b1", litE 0]

/-! ### 16-Way `FlatRadixMap` Chip Bodies (`&RadixNode<V>`, `&AddrBucket<V>`) -/

/-- `ContainerPrim::bucket_find<V>(es: &AddrBucket<V>, key: Bytes::AddressRef) -> Options::Option<V>`. -/
def cpBucketFindBody (qual : String → String) : Expr :=
  matchE (.load (vE "es"))
    [ (.construct (addrBucketTy qual) "Nil" [],
       .construct "Options::Option" (some [pV]) "None" [])
    , (.construct (addrBucketTy qual) "Cons" [.bind "ek", .bind "ev", .bind "rest"],
       matchE (callE "Bytes::address_eq" [vE "ek", vE "key"])
         [ (.literal 1, .construct "Options::Option" (some [pV]) "Some" [vE "ev"])
         , (.wildcard, .call (qual "bucket_find") (some [pV]) [vE "rest", vE "key"]) ]) ]

/-- `ContainerPrim::bucket_insert<V>(es: &AddrBucket<V>, key: Bytes::AddressRef, val: V) -> &AddrBucket<V>`. -/
def cpBucketInsertBody (qual : String → String) : Expr :=
  matchE (.load (vE "es"))
    [ (.construct (addrBucketTy qual) "Nil" [],
       .store (.construct (qual "AddrBucket") (some [pV]) "Cons"
         [vE "key", vE "val", .store (.construct (qual "AddrBucket") (some [pV]) "Nil" [])]))
    , (.construct (addrBucketTy qual) "Cons" [.bind "ek", .bind "ev", .bind "rest"],
       matchE (callE "Bytes::address_eq" [vE "ek", vE "key"])
         [ (.literal 1,
            .store (.construct (qual "AddrBucket") (some [pV]) "Cons" [vE "key", vE "val", vE "rest"]))
         , (.wildcard,
            .store (.construct (qual "AddrBucket") (some [pV]) "Cons"
              [vE "ek", vE "ev", .call (qual "bucket_insert") (some [pV]) [vE "rest", vE "key", vE "val"]])) ]) ]

/-- `ContainerPrim::addr_empty<V>() -> &RadixNode<V>`. -/
def cpAddrEmptyBody (qual : String → String) : Expr :=
  .store (.construct (qual "RadixNode") (some [pV]) "Empty" [])

/-- `ContainerPrim::addr_find_go<V>(node, key, b0, b1, depth) -> Options::Option<V>`. -/
def cpAddrFindGoBody (qual : String → String) : Expr :=
  matchE (.load (vE "node"))
    [ (.construct (radixNodeTy qual) "Empty" [],
       .construct "Options::Option" (some [pV]) "None" [])
    , (.construct (radixNodeTy qual) "Leaf" [.bind "ek", .bind "ev"],
       matchE (callE "Bytes::address_eq" [vE "ek", vE "key"])
         [ (.literal 1, .construct "Options::Option" (some [pV]) "Some" [vE "ev"])
         , (.wildcard, .construct "Options::Option" (some [pV]) "None" []) ])
    , (.construct (radixNodeTy qual) "Branch" [.bind "qs"],
       letE "nib" (callE (qual "nibble_bits") [vE "b0", vE "b1", vE "depth"]) <|
       letE "child" (.call (qual "branch_pick") (some [radixPtrTy qual]) [vE "qs", vE "nib"]) <|
       .call (qual "addr_find_go") (some [pV])
         [vE "child", vE "key", vE "b0", vE "b1", addE (vE "depth") (litE 1)])
    , (.construct (radixNodeTy qual) "Bucket" [.bind "es"],
       .call (qual "bucket_find") (some [pV]) [vE "es", vE "key"]) ]

/-- `ContainerPrim::addr_find<V>(node: &RadixNode<V>, key: Bytes::AddressRef) -> Options::Option<V>`. -/
def cpAddrFindBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "b0", .bind "b1"]) (callE (qual "addr_head2") [vE "key"]) <|
  .call (qual "addr_find_go") (some [pV]) [vE "node", vE "key", vE "b0", vE "b1", litE 0]

/-- `ContainerPrim::addr_find_or_default<V>(node, key, default) -> V`. -/
def cpAddrFindOrDefaultBody (qual : String → String) : Expr :=
  matchE (.call (qual "addr_find") (some [pV]) [vE "node", vE "key"])
    [ (.construct (.named "Options::Option" [pV]) "None" [], vE "default")
    , (.construct (.named "Options::Option" [pV]) "Some" [.bind "v"], vE "v") ]

/-- `ContainerPrim::addr_mk_branch<V>(ek, ev, depth) -> [&[&RadixNode<V>; 4]; 4]`. -/
def cpAddrMkBranchBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "eb0", .bind "eb1"]) (callE (qual "addr_head2") [vE "ek"]) <|
  letE "e" (.store (.construct (qual "RadixNode") (some [pV]) "Empty" [])) <|
  letE "eq" (.store (.array [vE "e", vE "e", vE "e", vE "e"])) <|
  letE "nib" (callE (qual "nibble_bits") [vE "eb0", vE "eb1", vE "depth"]) <|
  .call (qual "branch_set") (some [radixPtrTy qual])
    [.array [vE "eq", vE "eq", vE "eq", vE "eq"], vE "nib",
     .store (.construct (qual "RadixNode") (some [pV]) "Leaf" [vE "ek", vE "ev"])]

/-- `ContainerPrim::addr_split_leaf<V>(ek, ev, key, val, b0, b1, depth) -> &RadixNode<V>`. -/
def cpAddrSplitLeafBody (qual : String → String) : Expr :=
  matchE (vE "depth")
    [ (.literal 4,
       .store (.construct (qual "RadixNode") (some [pV]) "Bucket"
         [.store (.construct (qual "AddrBucket") (some [pV]) "Cons"
            [vE "key", vE "val",
             .store (.construct (qual "AddrBucket") (some [pV]) "Cons"
               [vE "ek", vE "ev",
                .store (.construct (qual "AddrBucket") (some [pV]) "Nil" [])])])]))
    , (.wildcard,
       letE "qs" (.call (qual "addr_mk_branch") (some [pV]) [vE "ek", vE "ev", vE "depth"]) <|
       .call (qual "addr_insert_go") (some [pV])
         [.store (.construct (qual "RadixNode") (some [pV]) "Branch" [vE "qs"]),
          vE "key", vE "val", vE "b0", vE "b1", vE "depth"]) ]

/-- `ContainerPrim::addr_insert_go<V>(node, key, val, b0, b1, depth) -> &RadixNode<V>`. -/
def cpAddrInsertGoBody (qual : String → String) : Expr :=
  matchE (.load (vE "node"))
    [ (.construct (radixNodeTy qual) "Empty" [],
       .store (.construct (qual "RadixNode") (some [pV]) "Leaf" [vE "key", vE "val"]))
    , (.construct (radixNodeTy qual) "Leaf" [.bind "ek", .bind "ev"],
       matchE (callE "Bytes::address_eq" [vE "ek", vE "key"])
         [ (.literal 1,
            .store (.construct (qual "RadixNode") (some [pV]) "Leaf" [vE "key", vE "val"]))
         , (.wildcard,
            .call (qual "addr_split_leaf") (some [pV])
              [vE "ek", vE "ev", vE "key", vE "val", vE "b0", vE "b1", vE "depth"]) ])
    , (.construct (radixNodeTy qual) "Branch" [.bind "qs"],
       letE "nib" (callE (qual "nibble_bits") [vE "b0", vE "b1", vE "depth"]) <|
       letE "old_c" (.call (qual "branch_pick") (some [radixPtrTy qual]) [vE "qs", vE "nib"]) <|
       letE "new_c" (.call (qual "addr_insert_go") (some [pV])
         [vE "old_c", vE "key", vE "val", vE "b0", vE "b1", addE (vE "depth") (litE 1)]) <|
       .store (.construct (qual "RadixNode") (some [pV]) "Branch"
         [.call (qual "branch_set") (some [radixPtrTy qual]) [vE "qs", vE "nib", vE "new_c"]]))
    , (.construct (radixNodeTy qual) "Bucket" [.bind "es"],
       .store (.construct (qual "RadixNode") (some [pV]) "Bucket"
         [.call (qual "bucket_insert") (some [pV]) [vE "es", vE "key", vE "val"]])) ]

/-- `ContainerPrim::addr_insert<V>(node: &RadixNode<V>, key: Bytes::AddressRef, val: V) -> &RadixNode<V>`. -/
def cpAddrInsertBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "b0", .bind "b1"]) (callE (qual "addr_head2") [vE "key"]) <|
  .call (qual "addr_insert_go") (some [pV]) [vE "node", vE "key", vE "val", vE "b0", vE "b1", litE 0]

/-! ### Complete `ContainerPrim` Function List & `Aiur.Modules.Program Nat` -/

/-- All 31 functions of the standalone `ContainerPrim` Formal Aiur module. The four 4×4 radix
selectors (`pick4`, `set4`, `branch_pick`, `branch_set`) are mandatory-inline: they are tiny
non-recursive bodies, and inlining them into the radix walks (`idx16_get_go`, `idx16_set_go`,
`idx16_mk_branch`, `addr_find_go`, `addr_insert_go`, `addr_mk_branch`) removes their separate
chip rows. `isInline` only affects circuit compilation, so every `EvalFn` contract below is
unchanged. -/
def containerPrimFunctions : List Fn :=
  [ -- Shared 4×4 radix & byte/u16/address helpers (9)
    { name := "pick4", typeParams := ["T"]
      params := [("q", .array pT 4), ("b0", .field), ("b1", .field)]
      result := pT, isInline := true, body := cpPick4Body }
  , { name := "set4", typeParams := ["T"]
      params := [("q", .array pT 4), ("b0", .field), ("b1", .field), ("v", pT)]
      result := .array pT 4, isInline := true, body := cpSet4Body }
  , { name := "branch_pick", typeParams := ["T"]
      params := [("qs", .array quadPtrT 4), ("nib", .array .field 4)]
      result := pT, isInline := true, body := cpBranchPickBody id }
  , { name := "branch_set", typeParams := ["T"]
      params := [("qs", .array quadPtrT 4), ("nib", .array .field 4), ("v", pT)]
      result := .array quadPtrT 4, isInline := true, body := cpBranchSetBody id }
  , { name := "nibble_bits", typeParams := []
      params := [("b0", u8Ty), ("b1", u8Ty), ("depth", .field)]
      result := .array .field 4, isInline := false, body := cpNibbleBitsBody }
  , { name := "split_u16", typeParams := []
      params := [("idx", .field)]
      result := .tuple [u8Ty, u8Ty], isInline := false, body := cpSplitU16Body }
  , { name := "addr_head2", typeParams := []
      params := [("key", addrRefTy)]
      result := .tuple [u8Ty, u8Ty], isInline := false, body := cpAddrHead2Body }
  , { name := "word32_to_bytes4", typeParams := []
      params := [("w", .field)]
      result := .array u8Ty 4, isInline := false, body := cpWord32ToBytes4Body }
  , { name := "addr_of_words8", typeParams := []
      params := [("w0", .field), ("w1", .field), ("w2", .field), ("w3", .field),
                 ("w4", .field), ("w5", .field), ("w6", .field), ("w7", .field)]
      result := addrRefTy, isInline := false, body := cpAddrOfWords8Body id }
  -- Memoized IdxTable (5)
  , { name := "idx_nil", typeParams := ["V"]
      params := [], result := listTyV, isInline := true, body := cpIdxNilBody }
  , { name := "idx_cons", typeParams := ["V"]
      params := [("hd", pV), ("tl", listTyV)], result := listTyV, isInline := true,
      body := cpIdxConsBody }
  , { name := "idx_drop", typeParams := ["V"]
      params := [("list", listTyV), ("n", .field)], result := listTyV, isInline := false,
      body := cpIdxDropBody id }
  , { name := "idx_lookup", typeParams := ["V"]
      params := [("list", listTyV), ("idx", .field)], result := optTyV, isInline := false,
      body := cpIdxLookupBody id }
  , { name := "idx_lookup_or_default", typeParams := ["V"]
      params := [("list", listTyV), ("idx", .field), ("default", pV)], result := pV,
      isInline := false, body := cpIdxLookupOrDefaultBody id }
  -- 16-way static radix Idx16Table (7)
  , { name := "idx16_empty", typeParams := ["V"]
      params := [], result := idx16PtrTy id, isInline := true, body := cpIdx16EmptyBody id }
  , { name := "idx16_get_go", typeParams := ["V"]
      params := [("node", idx16PtrTy id), ("idx", .field), ("b0", u8Ty), ("b1", u8Ty), ("depth", .field)]
      result := optTyV, isInline := false, body := cpIdx16GetGoBody id }
  , { name := "idx16_get", typeParams := ["V"]
      params := [("node", idx16PtrTy id), ("idx", .field)]
      result := optTyV, isInline := false, body := cpIdx16GetBody id }
  , { name := "idx16_mk_branch", typeParams := ["V"]
      params := [("ek", .field), ("ev", pV), ("eb0", u8Ty), ("eb1", u8Ty), ("depth", .field)]
      result := idx16BranchTy id, isInline := false, body := cpIdx16MkBranchBody id }
  , { name := "idx16_split_leaf", typeParams := ["V"]
      params := [("ek", .field), ("ev", pV), ("idx", .field), ("val", pV),
                 ("b0", u8Ty), ("b1", u8Ty), ("depth", .field)]
      result := idx16PtrTy id, isInline := false, body := cpIdx16SplitLeafBody id }
  , { name := "idx16_set_go", typeParams := ["V"]
      params := [("node", idx16PtrTy id), ("idx", .field), ("val", pV),
                 ("b0", u8Ty), ("b1", u8Ty), ("depth", .field)]
      result := idx16PtrTy id, isInline := false, body := cpIdx16SetGoBody id }
  , { name := "idx16_set", typeParams := ["V"]
      params := [("node", idx16PtrTy id), ("idx", .field), ("val", pV)]
      result := idx16PtrTy id, isInline := false, body := cpIdx16SetBody id }
  -- 16-way FlatRadixMap (10)
  , { name := "bucket_find", typeParams := ["V"]
      params := [("es", addrBucketPtrTy id), ("key", addrRefTy)]
      result := optTyV, isInline := false, body := cpBucketFindBody id }
  , { name := "bucket_insert", typeParams := ["V"]
      params := [("es", addrBucketPtrTy id), ("key", addrRefTy), ("val", pV)]
      result := addrBucketPtrTy id, isInline := false, body := cpBucketInsertBody id }
  , { name := "addr_empty", typeParams := ["V"]
      params := [], result := radixPtrTy id, isInline := true, body := cpAddrEmptyBody id }
  , { name := "addr_find_go", typeParams := ["V"]
      params := [("node", radixPtrTy id), ("key", addrRefTy), ("b0", u8Ty), ("b1", u8Ty), ("depth", .field)]
      result := optTyV, isInline := false, body := cpAddrFindGoBody id }
  , { name := "addr_find", typeParams := ["V"]
      params := [("node", radixPtrTy id), ("key", addrRefTy)]
      result := optTyV, isInline := false, body := cpAddrFindBody id }
  , { name := "addr_find_or_default", typeParams := ["V"]
      params := [("node", radixPtrTy id), ("key", addrRefTy), ("default", pV)]
      result := pV, isInline := false, body := cpAddrFindOrDefaultBody id }
  , { name := "addr_mk_branch", typeParams := ["V"]
      params := [("ek", addrRefTy), ("ev", pV), ("depth", .field)]
      result := radixBranchTy id, isInline := false, body := cpAddrMkBranchBody id }
  , { name := "addr_split_leaf", typeParams := ["V"]
      params := [("ek", addrRefTy), ("ev", pV), ("key", addrRefTy), ("val", pV),
                 ("b0", u8Ty), ("b1", u8Ty), ("depth", .field)]
      result := radixPtrTy id, isInline := false, body := cpAddrSplitLeafBody id }
  , { name := "addr_insert_go", typeParams := ["V"]
      params := [("node", radixPtrTy id), ("key", addrRefTy), ("val", pV),
                 ("b0", u8Ty), ("b1", u8Ty), ("depth", .field)]
      result := radixPtrTy id, isInline := false, body := cpAddrInsertGoBody id }
  , { name := "addr_insert", typeParams := ["V"]
      params := [("node", radixPtrTy id), ("key", addrRefTy), ("val", pV)]
      result := radixPtrTy id, isInline := false, body := cpAddrInsertBody id } ]

/-- Standalone Formal Aiur module `ContainerPrim` exporting all 31 verified container chips
and 3 generic container enums. -/
def containerPrimModule : Aiur.Modules.Program Nat :=
  { modules := [{
      name := "ContainerPrim"
      body := .definitions {
        program := {
          enums := containerPrimEnums
          functions := containerPrimFunctions
        }
      }
    }] }

/-- Every function emitted in `containerPrimModule` is strictly plain (`Lower.isPlainExpr = true`). -/
theorem containerPrimFunctions_plain : ∀ f ∈ containerPrimFunctions, isPlainExpr f.body = true := by
  intro f hf
  simp only [containerPrimFunctions, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end ContainerPrimBodies

/-! ## Section 3: Elaborated Base & `ContainerPrim` ASTs, World Hypotheses & Executable Checkers -/

section WorldAndChecker

variable {F : Type} [Field F] [DecidableEq F]

private def cpQual : String → String
  | "pick4" => "ContainerPrim::pick4"
  | "set4" => "ContainerPrim::set4"
  | "branch_pick" => "ContainerPrim::branch_pick"
  | "branch_set" => "ContainerPrim::branch_set"
  | "nibble_bits" => "ContainerPrim::nibble_bits"
  | "split_u16" => "ContainerPrim::split_u16"
  | "addr_head2" => "ContainerPrim::addr_head2"
  | "word32_to_bytes4" => "ContainerPrim::word32_to_bytes4"
  | "addr_of_words8" => "ContainerPrim::addr_of_words8"
  | "idx_nil" => "ContainerPrim::idx_nil"
  | "idx_cons" => "ContainerPrim::idx_cons"
  | "idx_drop" => "ContainerPrim::idx_drop"
  | "idx_lookup" => "ContainerPrim::idx_lookup"
  | "idx_lookup_or_default" => "ContainerPrim::idx_lookup_or_default"
  | "Idx16Node" => "ContainerPrim::Idx16Node"
  | "idx16_empty" => "ContainerPrim::idx16_empty"
  | "idx16_get_go" => "ContainerPrim::idx16_get_go"
  | "idx16_get" => "ContainerPrim::idx16_get"
  | "idx16_mk_branch" => "ContainerPrim::idx16_mk_branch"
  | "idx16_split_leaf" => "ContainerPrim::idx16_split_leaf"
  | "idx16_set_go" => "ContainerPrim::idx16_set_go"
  | "idx16_set" => "ContainerPrim::idx16_set"
  | "AddrBucket" => "ContainerPrim::AddrBucket"
  | "RadixNode" => "ContainerPrim::RadixNode"
  | "bucket_find" => "ContainerPrim::bucket_find"
  | "bucket_insert" => "ContainerPrim::bucket_insert"
  | "addr_empty" => "ContainerPrim::addr_empty"
  | "addr_find_go" => "ContainerPrim::addr_find_go"
  | "addr_find" => "ContainerPrim::addr_find"
  | "addr_find_or_default" => "ContainerPrim::addr_find_or_default"
  | "addr_mk_branch" => "ContainerPrim::addr_mk_branch"
  | "addr_split_leaf" => "ContainerPrim::addr_split_leaf"
  | "addr_insert_go" => "ContainerPrim::addr_insert_go"
  | "addr_insert" => "ContainerPrim::addr_insert"
  | nm => "ContainerPrim::" ++ nm

private abbrev u8f (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .call "UInt8::to_field" (some []) [e]

private abbrev elabBody (e : Expr) : Aiur.Generic.Expr F :=
  e.map (Nat.cast : Nat → F)

/-- Expected elaborated body of `UInt8::bit_decomposition(x)`. -/
def u8BitDecompBody : Aiur.Generic.Expr F :=
  .call "UInt8::raw_bit_decomposition" (some []) [.var "x"]

private def pack7Expr (pfx : String) (lo : Nat) : Aiur.Generic.Expr F :=
  let f (k : Nat) := u8f (.var (pfx ++ toString (lo + k)))
  let step (acc : Aiur.Generic.Expr F) (k : Nat) :=
    .binary .add (.binary .mul acc (.literal (256 : F))) (f k)
  step (step (step (step (step (step (f 6) 5) 4) 3) 2) 1) 0

private def pack3Expr (pfx : String) (lo : Nat) : Aiur.Generic.Expr F :=
  let f (k : Nat) := u8f (.var (pfx ++ toString (lo + k)))
  let step (acc : Aiur.Generic.Expr F) (k : Nat) :=
    .binary .add (.binary .mul acc (.literal (256 : F))) (f k)
  step (step (f 2) 1) 0

private def tailBindNames (pfx : String) : List String :=
  (List.range 31).map fun i => pfx ++ toString (i + 1)

private def tailArrayPat (pfx : String) : Aiur.Generic.Pattern F :=
  .array (.wildcard :: (tailBindNames pfx).map .bind)

/-- Expected elaborated body of `Bytes::address_eq_tail(a, b)`. -/
def bytesAddressEqTailBody : Aiur.Generic.Expr F :=
  .letValue (tailArrayPat "a") (.load (.var "a")) <|
  .letValue (tailArrayPat "b") (.load (.var "b")) <|
  .letValue (.bind "pa1") (pack7Expr "a" 1) <|
  .letValue (.bind "pb1") (pack7Expr "b" 1) <|
  .matchValue (.binary .sub (.var "pa1") (.var "pb1"))
    [ (.literal (0 : F),
       .letValue (.bind "pa2") (pack7Expr "a" 8) <|
       .letValue (.bind "pb2") (pack7Expr "b" 8) <|
       .matchValue (.binary .sub (.var "pa2") (.var "pb2"))
         [ (.literal (0 : F),
            .letValue (.bind "pa3") (pack7Expr "a" 15) <|
            .letValue (.bind "pb3") (pack7Expr "b" 15) <|
            .matchValue (.binary .sub (.var "pa3") (.var "pb3"))
              [ (.literal (0 : F),
                 .letValue (.bind "pa4") (pack7Expr "a" 22) <|
                 .letValue (.bind "pb4") (pack7Expr "b" 22) <|
                 .matchValue (.binary .sub (.var "pa4") (.var "pb4"))
                   [ (.literal (0 : F),
                      .letValue (.bind "pa5") (pack3Expr "a" 29) <|
                      .letValue (.bind "pb5") (pack3Expr "b" 29) <|
                      .matchValue (.binary .sub (.var "pa5") (.var "pb5"))
                        [ (.literal (0 : F), .literal (1 : F))
                        , (.wildcard, .literal (0 : F)) ])
                   , (.wildcard, .literal (0 : F)) ])
              , (.wildcard, .literal (0 : F)) ])
         , (.wildcard, .literal (0 : F)) ])
    , (.wildcard, .literal (0 : F)) ]

/-- Expected elaborated body of `Bytes::address_eq(a, b)`. -/
def bytesAddressEqBody : Aiur.Generic.Expr F :=
  .letValue (.bind "av") (.load (.var "a")) <|
  .letValue (.bind "bv") (.load (.var "b")) <|
  .matchValue (.binary .sub (u8f (.index (.var "av") 0)) (u8f (.index (.var "bv") 0)))
    [ (.literal (0 : F), .call "Bytes::address_eq_tail" (some []) [.var "a", .var "b"])
    , (.wildcard, .literal (0 : F)) ]

/-- Expected elaborated non-generic `(name, params, body)` entries in `ContainerPrim`. -/
def expectedMonoContainerFnsNat : List (String × List String × Expr) :=
  [ ("ContainerPrim::nibble_bits", ["b0", "b1", "depth"], cpNibbleBitsBody)
  , ("ContainerPrim::split_u16", ["idx"], cpSplitU16Body)
  , ("ContainerPrim::addr_head2", ["key"], cpAddrHead2Body)
  , ("ContainerPrim::word32_to_bytes4", ["w"], cpWord32ToBytes4Body)
  , ("ContainerPrim::addr_of_words8", ["w0", "w1", "w2", "w3", "w4", "w5", "w6", "w7"],
     cpAddrOfWords8Body cpQual) ]

/-- Expected elaborated 1-parameter generic `(name, typeParam, params, body)` entries in `ContainerPrim`. -/
def expectedGenericContainerFnsNat : List (String × String × List String × Expr) :=
  [ ("ContainerPrim::pick4", "T", ["q", "b0", "b1"], cpPick4Body)
  , ("ContainerPrim::set4", "T", ["q", "b0", "b1", "v"], cpSet4Body)
  , ("ContainerPrim::branch_pick", "T", ["qs", "nib"], cpBranchPickBody cpQual)
  , ("ContainerPrim::branch_set", "T", ["qs", "nib", "v"], cpBranchSetBody cpQual)
  , ("ContainerPrim::idx_nil", "V", [], cpIdxNilBody)
  , ("ContainerPrim::idx_cons", "V", ["hd", "tl"], cpIdxConsBody)
  , ("ContainerPrim::idx_drop", "V", ["list", "n"], cpIdxDropBody cpQual)
  , ("ContainerPrim::idx_lookup", "V", ["list", "idx"], cpIdxLookupBody cpQual)
  , ("ContainerPrim::idx_lookup_or_default", "V", ["list", "idx", "default"],
     cpIdxLookupOrDefaultBody cpQual)
  , ("ContainerPrim::idx16_empty", "V", [], cpIdx16EmptyBody cpQual)
  , ("ContainerPrim::idx16_get_go", "V", ["node", "idx", "b0", "b1", "depth"],
     cpIdx16GetGoBody cpQual)
  , ("ContainerPrim::idx16_get", "V", ["node", "idx"], cpIdx16GetBody cpQual)
  , ("ContainerPrim::idx16_mk_branch", "V", ["ek", "ev", "eb0", "eb1", "depth"],
     cpIdx16MkBranchBody cpQual)
  , ("ContainerPrim::idx16_split_leaf", "V", ["ek", "ev", "idx", "val", "b0", "b1", "depth"],
     cpIdx16SplitLeafBody cpQual)
  , ("ContainerPrim::idx16_set_go", "V", ["node", "idx", "val", "b0", "b1", "depth"],
     cpIdx16SetGoBody cpQual)
  , ("ContainerPrim::idx16_set", "V", ["node", "idx", "val"], cpIdx16SetBody cpQual)
  , ("ContainerPrim::bucket_find", "V", ["es", "key"], cpBucketFindBody cpQual)
  , ("ContainerPrim::bucket_insert", "V", ["es", "key", "val"], cpBucketInsertBody cpQual)
  , ("ContainerPrim::addr_empty", "V", [], cpAddrEmptyBody cpQual)
  , ("ContainerPrim::addr_find_go", "V", ["node", "key", "b0", "b1", "depth"],
     cpAddrFindGoBody cpQual)
  , ("ContainerPrim::addr_find", "V", ["node", "key"], cpAddrFindBody cpQual)
  , ("ContainerPrim::addr_find_or_default", "V", ["node", "key", "default"],
     cpAddrFindOrDefaultBody cpQual)
  , ("ContainerPrim::addr_mk_branch", "V", ["ek", "ev", "depth"], cpAddrMkBranchBody cpQual)
  , ("ContainerPrim::addr_split_leaf", "V", ["ek", "ev", "key", "val", "b0", "b1", "depth"],
     cpAddrSplitLeafBody cpQual)
  , ("ContainerPrim::addr_insert_go", "V", ["node", "key", "val", "b0", "b1", "depth"],
     cpAddrInsertGoBody cpQual)
  , ("ContainerPrim::addr_insert", "V", ["node", "key", "val"], cpAddrInsertBody cpQual) ]

def expectedMonoContainerFns : List (String × List String × Aiur.Generic.Expr F) :=
  expectedMonoContainerFnsNat.map fun e => (e.1, e.2.1, elabBody e.2.2)

def expectedGenericContainerFns : List (String × String × List String × Aiur.Generic.Expr F) :=
  expectedGenericContainerFnsNat.map fun e => (e.1, e.2.1, e.2.2.1, elabBody e.2.2.2)


private def checkMonoFnBody (s : Generic.Source F) (nm : String) (ps : List String)
    (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? nm with
  | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
  | none => false

private def checkGenericFnBody (s : Generic.Source F) (nm tp : String) (ps : List String)
    (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? nm with
  | some f => (f.typeParams == [tp]) && (f.params.map Prod.fst == ps) && (f.body == body)
  | none => false

/-- Check ONLY the 2 existing `UInt8` static maps (`range_pair`, `raw_bit_decomposition`) and
their 4 existing tables (`pair_inputs`, `pair_units`, `byte_inputs`, `byte_bits`). -/
def checkContainerPrimBaseTables (s : Generic.Source F) : Bool :=
  checkNoFunction s "UInt8::range_pair" &&
  checkNoFunction s "UInt8::raw_bit_decomposition" &&
  checkMap s "UInt8::range_pair" "UInt8::pair_inputs" "UInt8::pair_units" &&
  checkMap s "UInt8::raw_bit_decomposition" "UInt8::byte_inputs" "UInt8::byte_bits" &&
  checkTable s "UInt8::pair_inputs"
    (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
      fun (a, b) => .tuple [.field (a : F), .field (b : F)]) &&
  checkTable s "UInt8::pair_units"
    (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
      fun _ => .tuple []) &&
  checkTable s "UInt8::byte_inputs"
    ((List.range 256).map fun (x : Nat) => .tuple [.field (x : F)]) &&
  checkTable s "UInt8::byte_bits"
    ((List.range 256).map fun (x : Nat) =>
      .tuple ((List.range 8).map fun i => .field (((x / 2 ^ i) % 2 : Nat) : F)))

/-- Check the 5 base `UInt8` / `Bytes` functions needed by `ContainerPrim`. -/
def checkContainerPrimBaseFns (s : Generic.Source F) : Bool :=
  checkMonoFnBody s "UInt8::to_field" ["byte"] TypedWorld.u8ToFieldExpr &&
  checkMonoFnBody s "UInt8::from_fields" ["a", "b"] TypedWorld.u8FromFieldsExpr &&
  checkMonoFnBody s "UInt8::bit_decomposition" ["x"] u8BitDecompBody &&
  checkMonoFnBody s "Bytes::address_eq_tail" ["a", "b"] bytesAddressEqTailBody &&
  checkMonoFnBody s "Bytes::address_eq" ["a", "b"] bytesAddressEqBody

/-- Check all 31 elaborated `ContainerPrim::*` functions (5 monomorphic + 26 generic). -/
def checkContainerPrimFunctions (s : Generic.Source F) : Bool :=
  (expectedMonoContainerFns (F := F)).all (fun entry =>
    decide (entry.1.toList.head? ≠ some '$') &&
    checkMonoFnBody s entry.1 entry.2.1 entry.2.2) &&
  (expectedGenericContainerFns (F := F)).all (fun entry =>
    checkGenericFnBody s entry.1 entry.2.1 entry.2.2.1 entry.2.2.2)

/-- Complete computable world check for `ContainerPrim`. -/
def checkContainerPrimWorld (s : Generic.Source F) : Bool :=
  checkContainerPrimBaseTables s && checkContainerPrimBaseFns s && checkContainerPrimFunctions s


end WorldAndChecker

end IxCC.AiurBackend.ContainerPrimSpec
