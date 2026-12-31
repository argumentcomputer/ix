import MultiStark.StarkShrinkNarrow
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowRefines
import IxCCAiur.Compression.Refine.Transcript.Hash
import IxCCAiur.Compression.Refine.Transcript.Absorb
import Ix.Cert.MultiStarkSource.Mmcs
import Ix.Cert.ProgramBridge.OuterTiling2Sound

/-! # Refinement of `MultiStark.StarkShrinkNarrow.FixedHopKey.program` (`Refine.Outer.StarkShrinkNarrowFixedHopRefines`)

Refines the shipped fixed-hop multi-arity narrow-tiling outer shrinker wrapper
`MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey` for **arbitrary** predecessor verifying
key `predKey : ByteArray` (`predKey.size < 2 ^ 64`) at BOTH entry points:

* **`FixedHop::verify_root(reserved, statement_digest)`** — checks `reserved = 0^8`, hashes
  channel-2 claims bytes, checks `statement_digest = BLAKE3("ix/compress-wrap/v1\0" ‖ key_digest ‖ claims_digest)`
  using the fixed-table digest of `predKey`, streams `predKey` from fixed tables via
  `FixedHop::skip_bytes(FixedHop::key_stream(0, KEY_WORDS), KEY_OFFSET)`, deserializes system &
  claims, and calls `StarkVerifier::verify_batch_at`. Refines directly to
  `FixedHopRootMirrorLenient predKey reserved stmtDig` (and `FixedHopRootMirror`, hitting
  `CompressWrapPure.verifyRootBytes = 1` at sampler fuel `64`), with `kb = predKey` pinned!
* **`FixedHop::verify_pinned(inner_vk_digest, claims_digest_words)`** — checks
  `inner_vk_digest = pack_digest(key_digest)` and `claims_digest_words = pack_digest(hash(claims_bytes))`,
  streams `predKey` from fixed tables, and calls `StarkVerifier::verify_batch_at`. Refines directly
  to `FixedHopPinnedMirrorLenient predKey a b` (implying `RecursionEntryMirrorLenient a b` with
  `kb = predKey` pinned!) and `FixedHopPinnedMirror` / `RecursionEntryMirror` at fuel `64`.

## Architecture
1. **Section 1 — `NarrowFixedHop` Prepared Program, Static Tables, World, `Matches`, & Non-Vacuity:**
   Constructs `NarrowFixedHop.program key`, `NarrowFixedHop.coreTables key`, kernel-checked
   `NarrowFixedHop.tablesChecked` / `NarrowFixedHop.source` (for arbitrary `key.size < 2 ^ 64`,
   zero `native_decide`), `NarrowFixedHop.W key`, and `NarrowFixedHop.Matches key prepared`
   extending `Refine.Outer.NarrowRec.program` and `IxVM_A.coreTables` by the exact 7 added functions
   (`CompressWrap::{statement_bytes,verify_root}`,
   `FixedHop::{key_stream,skip_bytes,key_digest,verify_root,verify_pinned}`), 2 fixed maps
   (`FixedHop::{key_word,key_digest_bytes}`), 4 fixed tables, and 2 constants
   (`FixedHop::{KEY_WORDS,KEY_OFFSET}`), with elaboration-time `#check_narrow_fixed_hop_program`
   verifying exact agreement with `MultiStarkSource.Elab.prepareProgram` on the real shipped
   `MultiStark.StarkShrinkNarrow.FixedHopKey.program` (both empty and non-empty padded keys, both
   entry points).
2. **Section 2 — One-Way `SubWorld` Embedding `NarrowFixedHop.W key → NarrowRec.W`:**
   Transfers ALL 432 functions of `NarrowRec.W` (including `StarkVerifier::verify_batch_at` and
   `Blake3::hash`) from `NarrowFixedHop.W key` to `NarrowRec.W` (and onward to
   `MultiStarkSource.Aggregate.W`) with identical call traces — zero PCS/FRI/StarkVerifier
   duplication!
3. **Section 3 — Refinement of Fixed-Hop Helpers (`key_stream`, `skip_bytes`, `key_digest`,
   `CompressWrap::statement_bytes`, and shared `verify_tail`):**
   Proves exact fixed-table stream recovery (`skip_bytes(key_stream(0, KEY_WORDS), KEY_OFFSET)`
   yields `RepBytes` of `predKey.data.toList`), exact digest recovery (`key_digest()` yields
   `cvV (blake3HashBytes (ofBytes predKey.data.toList))`), and exact 84-byte statement preimage
   assembly (`statementPreimage`).
4. **Section 4 — Top-Level Refinements & Constructive `OuterTiling2` Bridges (Options B & C):**
   Proves `verify_root_fixedHop_narrow_{refinesF,lenient,source_lenient,prepared_lenient,strict64,prepared_strict64}`,
   `verify_pinned_fixedHop_narrow_{refinesF,lenient,source_lenient,prepared_lenient,strict64,prepared_strict64}`,
   known-claims dichotomy, and zero-`MirrorBridge` `OuterTiling2{Single,Mixed}SourceObsHolds` bridges
   for both entry points.
5. **Section 5 — Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Fences:**
   Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero warnings. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Outer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer (PatAgree selectArm_agree selectArm_mem)

/-! ## Section 1: `NarrowFixedHop` Prepared Program, Static Tables, World & `Matches` -/

namespace NarrowFixedHop

/-- Leading zero-byte pad count making `pad key + key.size` a multiple of 4. -/
def pad (key : ByteArray) : Nat := (4 - key.size % 4) % 4

/-- Zero-prefixed key bytes padded to a multiple of 4 bytes (matching `FixedHopKey.source`). -/
def padded (key : ByteArray) : ByteArray :=
  ByteArray.mk (Array.replicate (pad key) 0) ++ key

/-- Number of 4-byte words in `padded key`. -/
def words (key : ByteArray) : Nat := (padded key).size / 4

/-- The 32-byte BLAKE3 digest embedded in `FixedHop::key_digest_outputs`. -/
def keyDigestBytes (key : ByteArray) : ByteArray := (Blake3.Pure.hash key).val

theorem pad_lt_four (key : ByteArray) : pad key < 4 := Nat.mod_lt _ (by decide)

theorem padded_size (key : ByteArray) : (padded key).size = pad key + key.size := by
  rw [padded, ByteArray.size_append]
  exact congrArg (· + key.size) Array.size_replicate

theorem padded_size_mod_four (key : ByteArray) : (padded key).size % 4 = 0 := by
  rw [padded_size, pad]
  omega

theorem four_mul_words (key : ByteArray) : 4 * words key = pad key + key.size := by
  have hm := padded_size_mod_four key
  have hs := padded_size key
  unfold words
  omega

theorem padded_data_toList (key : ByteArray) :
    (padded key).data.toList = List.replicate (pad key) 0 ++ key.data.toList := by
  simp only [padded, ByteArray.data_append, Array.toList_append, Array.toList_replicate]

theorem padded_drop_pad (key : ByteArray) :
    (padded key).data.toList.drop (pad key) = key.data.toList := by
  rw [padded_data_toList, List.drop_append]
  simp

theorem words_lt_modulus {key : ByteArray} (hsz : key.size < 2 ^ 64) :
    words key < Refine.p := by
  have hw := four_mul_words key
  have hp := pad_lt_four key
  have hmod : Refine.p = 18446744069414584321 := rfl
  omega

theorem pad_lt_modulus (key : ByteArray) : pad key < Refine.p := by
  have hp := pad_lt_four key
  have hmod : Refine.p = 18446744069414584321 := rfl
  omega

theorem keyDigestBytes_size (key : ByteArray) : (keyDigestBytes key).size = 32 :=
  (Blake3.Pure.hash key).property

/-! ### Exact 7 added `Generic.Function F` definitions -/

/-- Shared 6-step verification tail of `FixedHop::verify_root` and `FixedHop::verify_pinned`
(consuming the already-streamed & BLAKE3-committed `key_bytes` and `claims_bytes` bindings). -/
def fixedHopVerifyTail : Generic.Expr F :=
  .letValue (.tuple [.bind "sys", .bind "srest"])
    (.call "SystemDeserialize::read_system" (some []) [.var "key_bytes"])
    (.letValue (.construct (.named "Lists::Node" [.field]) "Nil" [])
      (.load (.var "srest"))
      (.letValue (.tuple [.bind "claims", .bind "crest"])
        (.call "StarkVerifier::read_claims" (some []) [.var "claims_bytes"])
        (.letValue (.construct (.named "Lists::Node" [.field]) "Nil" [])
          (.load (.var "crest"))
          (.letValue (.tuple [.bind "idx", .bind "len"])
            (.hint (.tuple [.field, .field]) (.tuple [.literal 0, .literal 0]) "stark.io.info")
            (.letValue .wildcard
              (.builtin (.assertEq { message := none, runtimeCheck := true })
                [.call "StarkVerifier::verify_batch_at" (some [])
                  [.var "sys", .var "idx", .var "len", .var "claims"],
                 .literal 1])
              (.tuple []))))))

def CompressWrap.statement_bytes : Generic.Function F := {
  name := "CompressWrap::statement_bytes"
  typeParams := []
  params := [
    ("key_digest", .array (.array .field 4) 8),
    ("claims_digest", .array (.array .field 4) 8)
  ]
  result := .ptr (.named "Lists::Node" [.field])
  isInline := true
  body :=
    .letValue (.bind "tail")
      (.call "StarkHash::b3_flatten_onto" (some [])
        [.var "key_digest",
         .call "StarkHash::b3_flatten_onto" (some [])
           [.var "claims_digest",
            .store (.construct "Lists::Node" (some [.field]) "Nil" [])]])
      (.call "StarkVerifier::b8_onto" (some [])
        [.array [
          .global "UInt8::BYTE_105" (some .field), .global "UInt8::BYTE_120" (some .field),
          .global "UInt8::BYTE_47" (some .field), .global "UInt8::BYTE_99" (some .field),
          .global "UInt8::BYTE_111" (some .field), .global "UInt8::BYTE_109" (some .field),
          .global "UInt8::BYTE_112" (some .field), .global "UInt8::BYTE_114" (some .field)],
         .call "StarkVerifier::b8_onto" (some [])
           [.array [
             .global "UInt8::BYTE_101" (some .field), .global "UInt8::BYTE_115" (some .field),
             .global "UInt8::BYTE_115" (some .field), .global "UInt8::BYTE_45" (some .field),
             .global "UInt8::BYTE_119" (some .field), .global "UInt8::BYTE_114" (some .field),
             .global "UInt8::BYTE_97" (some .field), .global "UInt8::BYTE_112" (some .field)],
            .call "StarkHash::b3_w4_onto" (some [])
              [.call "UInt32::from_bytes" (some [])
                [.array [
                  .global "UInt8::BYTE_47" (some .field), .global "UInt8::BYTE_118" (some .field),
                  .global "UInt8::BYTE_49" (some .field), .global "UInt8::BYTE_0" (some .field)]],
               .var "tail"]]])
}

def CompressWrap.verify_root : Generic.Function F := {
  name := "CompressWrap::verify_root"
  typeParams := []
  params := [("reserved", .array .field 8), ("statement_digest", .array .field 8)]
  result := .tuple []
  isInline := false
  body :=
    .letValue .wildcard
      (.builtin (.assertEq
          ⟨some "compression wrapper reserved words must be zero", true⟩)
        [.var "reserved", .repeat (.literal 0) 8])
      (.letValue (.tuple [.bind "sidx", .bind "slen"])
        (.hint (.tuple [.field, .field]) (.tuple [.literal 1, .literal 0]) "stark.io.info")
        (.letValue (.bind "system_bytes")
          (.call "StarkIO::read_byte_stream" (some []) [.literal 1, .var "sidx", .var "slen"])
          (.letValue (.tuple [.bind "cidx", .bind "clen"])
            (.hint (.tuple [.field, .field]) (.tuple [.literal 2, .literal 0]) "stark.io.info")
            (.letValue (.bind "claims_bytes")
              (.call "StarkIO::read_byte_stream" (some []) [.literal 2, .var "cidx", .var "clen"])
              (.letValue (.bind "key_digest")
                (.call "Blake3::hash" (some []) [.var "system_bytes"])
                (.letValue (.bind "claims_digest")
                  (.call "Blake3::hash" (some []) [.var "claims_bytes"])
                  (.letValue (.bind "bytes")
                    (.call "CompressWrap::statement_bytes" (some [])
                      [.var "key_digest", .var "claims_digest"])
                    (.letValue .wildcard
                      (.builtin (.assertEq {
                          message := some "compression wrapper statement digest mismatch",
                          runtimeCheck := true })
                        [.call "Blake3::pack_digest" (some [])
                          [.call "Blake3::hash" (some []) [.var "bytes"]],
                         .var "statement_digest"])
                      (.letValue .wildcard
                        (.call "MultiStark::verify_multi_stark_proof" (some [])
                          [.call "Blake3::pack_digest" (some []) [.var "key_digest"],
                           .call "Blake3::pack_digest" (some []) [.var "claims_digest"]])
                        (.tuple []))))))))))
}

def FixedHop.key_stream : Generic.Function F := {
  name := "FixedHop::key_stream"
  typeParams := []
  params := [("index", .field), ("remaining", .field)]
  result := .ptr (.named "Lists::Node" [.field])
  isInline := false
  body :=
    .matchValue (.var "remaining") [
      (.literal 0, .store (.construct "Lists::Node" (some [.field]) "Nil" [])),
      (.wildcard,
        .letValue (.bind "w") (.call "FixedHop::key_word" (some []) [.var "index"])
          (.letValue (.tuple [.bind "b0", .bind "b1"])
            (.call "UInt8::from_fields" (some []) [.index (.var "w") 0, .index (.var "w") 1])
            (.letValue (.tuple [.bind "b2", .bind "b3"])
              (.call "UInt8::from_fields" (some []) [.index (.var "w") 2, .index (.var "w") 3])
              (.letValue (.bind "tail")
                (.call "FixedHop::key_stream" (some [])
                  [.binary .add (.var "index") (.literal 1),
                   .binary .sub (.var "remaining") (.literal 1)])
                (.store (.construct "Lists::Node" (some [.field]) "Cons"
                  [.var "b0",
                   .store (.construct "Lists::Node" (some [.field]) "Cons"
                     [.var "b1",
                      .store (.construct "Lists::Node" (some [.field]) "Cons"
                        [.var "b2",
                         .store (.construct "Lists::Node" (some [.field]) "Cons"
                           [.var "b3", .var "tail"])])])]))))))
    ]
}

def FixedHop.skip_bytes : Generic.Function F := {
  name := "FixedHop::skip_bytes"
  typeParams := []
  params := [("stream", .ptr (.named "Lists::Node" [.field])), ("count", .field)]
  result := .ptr (.named "Lists::Node" [.field])
  isInline := false
  body :=
    .matchValue (.var "count") [
      (.literal 0, .var "stream"),
      (.wildcard,
        .letValue (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "byte", .bind "rest"])
          (.load (.var "stream"))
          (.letValue .wildcard
            (.builtin (.assertEq
                ⟨some "fixed-hop key pad byte must be zero", true⟩)
              [.call "UInt8::to_field" (some []) [.var "byte"], .literal 0])
            (.call "FixedHop::skip_bytes" (some [])
              [.var "rest", .binary .sub (.var "count") (.literal 1)])))
    ]
}

def FixedHop.key_digest : Generic.Function F := {
  name := "FixedHop::key_digest"
  typeParams := []
  params := []
  result := .array (.array .field 4) 8
  isInline := true
  body :=
    .letValue (.bind "d") (.call "FixedHop::key_digest_bytes" (some []) [])
      (.array [
        .call "UInt32::from_fields" (some [])
          [.array [.index (.var "d") 0, .index (.var "d") 1,
                   .index (.var "d") 2, .index (.var "d") 3]],
        .call "UInt32::from_fields" (some [])
          [.array [.index (.var "d") 4, .index (.var "d") 5,
                   .index (.var "d") 6, .index (.var "d") 7]],
        .call "UInt32::from_fields" (some [])
          [.array [.index (.var "d") 8, .index (.var "d") 9,
                   .index (.var "d") 10, .index (.var "d") 11]],
        .call "UInt32::from_fields" (some [])
          [.array [.index (.var "d") 12, .index (.var "d") 13,
                   .index (.var "d") 14, .index (.var "d") 15]],
        .call "UInt32::from_fields" (some [])
          [.array [.index (.var "d") 16, .index (.var "d") 17,
                   .index (.var "d") 18, .index (.var "d") 19]],
        .call "UInt32::from_fields" (some [])
          [.array [.index (.var "d") 20, .index (.var "d") 21,
                   .index (.var "d") 22, .index (.var "d") 23]],
        .call "UInt32::from_fields" (some [])
          [.array [.index (.var "d") 24, .index (.var "d") 25,
                   .index (.var "d") 26, .index (.var "d") 27]],
        .call "UInt32::from_fields" (some [])
          [.array [.index (.var "d") 28, .index (.var "d") 29,
                   .index (.var "d") 30, .index (.var "d") 31]]])
}

def FixedHop.verify_root : Generic.Function F := {
  name := "FixedHop::verify_root"
  typeParams := []
  params := [("reserved", .array .field 8), ("statement_digest", .array .field 8)]
  result := .tuple []
  isInline := false
  body :=
    .letValue .wildcard
      (.builtin (.assertEq
          ⟨some "fixed-hop wrapper reserved words must be zero", true⟩)
        [.var "reserved", .repeat (.literal 0) 8])
      (.letValue (.tuple [.bind "cidx", .bind "clen"])
        (.hint (.tuple [.field, .field]) (.tuple [.literal 2, .literal 0]) "stark.io.info")
        (.letValue (.bind "claims_bytes")
          (.call "StarkIO::read_byte_stream" (some []) [.literal 2, .var "cidx", .var "clen"])
          (.letValue (.bind "claims_digest")
            (.call "Blake3::hash" (some []) [.var "claims_bytes"])
            (.letValue (.bind "key_bytes")
              (.call "FixedHop::skip_bytes" (some [])
                [.call "FixedHop::key_stream" (some [])
                  [.literal 0, .global "FixedHop::KEY_WORDS" (some .field)],
                 .global "FixedHop::KEY_OFFSET" (some .field)])
              (.letValue (.bind "computed_key_digest")
                (.call "Blake3::hash" (some []) [.var "key_bytes"])
                (.letValue .wildcard
                  (.builtin (.assertEq {
                      message := some "fixed-hop key_values digest mismatch",
                      runtimeCheck := true })
                    [.call "Blake3::pack_digest" (some []) [.var "computed_key_digest"],
                     .call "Blake3::pack_digest" (some []) [.call "FixedHop::key_digest" (some []) []]])
                  (.letValue (.bind "bytes")
                    (.call "CompressWrap::statement_bytes" (some [])
                      [.var "computed_key_digest", .var "claims_digest"])
                    (.letValue .wildcard
                      (.builtin (.assertEq {
                          message := some "fixed-hop wrapper statement digest mismatch",
                          runtimeCheck := true })
                        [.call "Blake3::pack_digest" (some [])
                          [.call "Blake3::hash" (some []) [.var "bytes"]],
                         .var "statement_digest"])
                      fixedHopVerifyTail))))))))
}

def FixedHop.verify_pinned : Generic.Function F := {
  name := "FixedHop::verify_pinned"
  typeParams := []
  params := [("inner_vk_digest", .array .field 8), ("claims_digest_words", .array .field 8)]
  result := .tuple []
  isInline := false
  body :=
    .letValue (.bind "key_bytes")
      (.call "FixedHop::skip_bytes" (some [])
        [.call "FixedHop::key_stream" (some [])
          [.literal 0, .global "FixedHop::KEY_WORDS" (some .field)],
         .global "FixedHop::KEY_OFFSET" (some .field)])
      (.letValue (.bind "computed_key_digest")
        (.call "Blake3::hash" (some []) [.var "key_bytes"])
        (.letValue (.bind "packed_key_digest")
          (.call "Blake3::pack_digest" (some []) [.var "computed_key_digest"])
          (.letValue .wildcard
            (.builtin (.assertEq
                ⟨some "fixed-hop key_values digest mismatch", true⟩)
              [.var "packed_key_digest",
               .call "Blake3::pack_digest" (some []) [.call "FixedHop::key_digest" (some []) []]])
            (.letValue .wildcard
              (.builtin (.assertEq
                  ⟨some "fixed-hop pinned verifying key digest mismatch", true⟩)
                [.var "packed_key_digest", .var "inner_vk_digest"])
              (.letValue (.tuple [.bind "cidx", .bind "clen"])
                (.hint (.tuple [.field, .field]) (.tuple [.literal 2, .literal 0]) "stark.io.info")
                (.letValue (.bind "claims_bytes")
                  (.call "StarkIO::read_byte_stream" (some []) [.literal 2, .var "cidx", .var "clen"])
                  (.letValue (.bind "claims_digest")
                    (.call "Blake3::hash" (some []) [.var "claims_bytes"])
                    (.letValue .wildcard
                      (.builtin (.assertEq
                          ⟨some "fixed-hop claims digest mismatch", true⟩)
                        [.call "Blake3::pack_digest" (some []) [.var "claims_digest"],
                         .var "claims_digest_words"])
                      fixedHopVerifyTail))))))))
}

def addedFunctions : List (Generic.Function F) := [
  CompressWrap.statement_bytes, CompressWrap.verify_root,
  FixedHop.key_stream, FixedHop.skip_bytes, FixedHop.key_digest,
  FixedHop.verify_root, FixedHop.verify_pinned
]

def functions : List (Generic.Function F) := NarrowRec.functions ++ addedFunctions

def fixedHopGenericMaps : List Generic.MapDecl := [
  { name := "FixedHop::key_word", params := [("index", .field)], result := .array .field 4,
    input := "FixedHop::key_inputs", output := "FixedHop::key_values" },
  { name := "FixedHop::key_digest_bytes", params := [], result := .array .field 32,
    input := "FixedHop::key_digest_inputs", output := "FixedHop::key_digest_outputs" }
]

def fixedHopGenericTables (key : ByteArray) : List (Generic.Table F) :=
  let p := padded key
  let w := words key
  let d := keyDigestBytes key
  [ { name := "FixedHop::key_inputs"
      rowType := .tuple [.field]
      rows := (List.range w).map fun (i : Nat) => .tuple [.literal (i : F)] },
    { name := "FixedHop::key_values"
      rowType := .array .field 4
      rows := (List.range w).map fun (i : Nat) =>
        .array ((List.range 4).map fun j => .literal ((p.get! (4 * i + j)).toNat : F)) },
    { name := "FixedHop::key_digest_inputs"
      rowType := .tuple []
      rows := [.tuple []] },
    { name := "FixedHop::key_digest_outputs"
      rowType := .array .field 32
      rows := [.array (d.data.toList.map fun b => .literal (b.toNat : F))] } ]

def fixedHopConsts (key : ByteArray) : List (Generic.ConstDecl F) := [
  ⟨"FixedHop::KEY_WORDS", .literal (words key : F)⟩,
  ⟨"FixedHop::KEY_OFFSET", .literal (pad key : F)⟩
]

def program (key : ByteArray) : Generic.Program F := {
  functions := functions
  enums := MultiStarkSource.Recursion.enums
  structs := MultiStarkSource.Recursion.structs
  tables := IxVM_A.genericTables ++ fixedHopGenericTables key
  maps := MultiStarkSource.Recursion.maps ++ fixedHopGenericMaps
  aliases := MultiStarkSource.Recursion.aliases
  consts := MultiStarkSource.Recursion.consts ++ fixedHopConsts key
}

def keyInputsRows (key : ByteArray) : List (Aiur.Constant F) :=
  (List.range (words key)).map fun (i : Nat) => .tuple [.field (i : F)]

def keyValuesRows (key : ByteArray) : List (Aiur.Constant F) :=
  let p := padded key
  (List.range (words key)).map fun (i : Nat) =>
    .tuple ((List.range 4).map fun j => .field ((p.get! (4 * i + j)).toNat : F))

def keyDigestOutputRow (key : ByteArray) : Aiur.Constant F :=
  .tuple ((keyDigestBytes key).data.toList.map fun b => .field (b.toNat : F))

def fixedHopCoreTables (key : ByteArray) : List (Aiur.Table F) := [
  { name := "FixedHop::key_inputs"
    rowType := .tuple [.field]
    rows := keyInputsRows key },
  { name := "FixedHop::key_values"
    rowType := .tuple (List.replicate 4 .field)
    rows := keyValuesRows key },
  { name := "FixedHop::key_digest_inputs"
    rowType := .tuple []
    rows := [.tuple []] },
  { name := "FixedHop::key_digest_outputs"
    rowType := .tuple (List.replicate 32 .field)
    rows := [keyDigestOutputRow key] }
]

def keyWordCoreMap : Aiur.MapDecl := {
  name := "FixedHop::key_word"
  params := [("index", .field)]
  result := .tuple (List.replicate 4 .field)
  input := "FixedHop::key_inputs"
  output := "FixedHop::key_values"
}

def keyDigestBytesCoreMap : Aiur.MapDecl := {
  name := "FixedHop::key_digest_bytes"
  params := []
  result := .tuple (List.replicate 32 .field)
  input := "FixedHop::key_digest_inputs"
  output := "FixedHop::key_digest_outputs"
}

def fixedHopCoreMaps : List Aiur.MapDecl := [keyWordCoreMap, keyDigestBytesCoreMap]

def coreTables (key : ByteArray) : Aiur.Program F := {
  IxVM_A.coreTables with
  tables := IxVM_A.coreTables.tables ++ fixedHopCoreTables key
  maps := IxVM_A.coreTables.maps ++ fixedHopCoreMaps
}

/-- Source semantics world of `FixedHopKey.program key` (definitionally equal to
`prepared.environment.source.world` under `Matches key prepared`). -/
def W (key : ByteArray) : SourceSemantics.World F where
  prepare name args := match (program key).sourceFunction? name with
    | some f => f.prepare (program key).enum? args
    | none => return ([], [], constantExpr (← lookupMap (coreTables key) name args))
  typed t v := hasType (program key).enum? t v
  constant name t := (elaborateConst (program key) name t).mapError
    (fun _ => EvalError.unboundVariable ("::" ++ name))
  constDepth := (program key).consts.length + 1

/-- Deployed preparation matching `NarrowFixedHop.program key` and `NarrowFixedHop.coreTables key`. -/
def Matches (key : ByteArray)
    (prepared : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)) : Prop :=
  prepared.environment.source.program = program key ∧
    prepared.environment.source.tables = coreTables key

theorem Matches.world_eq {key : ByteArray}
    {prepared : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)}
    (m : Matches key prepared) : prepared.environment.source.world = W key := by
  obtain ⟨hp, ht⟩ := m
  cases hs : prepared.environment.source with
  | mk p t c =>
    rw [hs] at hp ht
    simp only at hp ht
    subst hp ht
    dsimp only [Source.world, sourceWorld, W]
    congr 1
    funext name args
    cases (program key).sourceFunction? name <;> rfl

theorem Matches.evalFn {key : ByteArray}
    {prepared : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)}
    (m : Matches key prepared) {name : String} {args : List (SourceValue F)}
    {value : SourceValue F} {heap : Heap F} (ev : prepared.EvalFn name args value heap) :
    ∃ entry, prepared.find? name = some entry ∧
      SourceSemantics.EvalFn (W key) entry.resolved.name args [] value heap := by
  obtain ⟨entry, found, ev⟩ := ev
  exact ⟨entry, found, m.world_eq ▸ ev⟩

theorem Matches.obsFn {key : ByteArray}
    {prepared : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)}
    (m : Matches key prepared) {name : String} {args : List (SourceValue F)}
    {value : SourceValue F} {heap : Heap F} {calls : List (SourceSemantics.Call F)}
    (ev : prepared.ObsFn name args value heap calls) :
    ∃ entry, prepared.find? name = some entry ∧
      SourceSemantics.ObsFn (W key) entry.resolved.name args [] value heap calls := by
  obtain ⟨entry, found, ev⟩ := ev
  exact ⟨entry, found, m.world_eq ▸ ev⟩

/-! ### Kernel-checked `typecheck (coreTables key) = .ok ()`, `source`, & `Matches.source_eq` -/

private theorem checkTable_eq_of_enums {p q : Aiur.Program F} (he : p.enums = q.enums)
    (t : Aiur.Table F) : Aiur.checkTable p t = Aiur.checkTable q t := by
  have hrow : Aiur.checkTableRow p = Aiur.checkTableRow q := by
    funext tbl e; unfold Aiur.checkTableRow; rw [he]
  unfold Aiur.checkTable; rw [he, hrow]

private theorem checkMap_eq_of_find {p q : Aiur.Program F} {m : Aiur.MapDecl}
    (he : q.enums = p.enums)
    (hi : q.findTable? m.input = p.findTable? m.input)
    (ho : q.findTable? m.output = p.findTable? m.output) :
    Aiur.checkMap q m = Aiur.checkMap p m := by
  unfold Aiur.checkMap
  rw [he, hi, ho]

private theorem findTable_eq_ixvm (key : ByteArray) {name : String} {t : Aiur.Table F}
    (h : IxVM_A.coreTables.findTable? name = some t) :
    (coreTables key).findTable? name = IxVM_A.coreTables.findTable? name := by
  unfold coreTables Aiur.Program.findTable?
  dsimp only
  rw [List.find?_append]
  have h' : IxVM_A.coreTables.tables.find? (·.name == name) = some t := h
  rw [h']
  rfl

private theorem find?_coreTableList_none {s : String}
    (h : (IxVM_A.coreTableList.map (·.name)).all (· != s) = true) :
    IxVM_A.coreTableList.find? (·.name == s) = none := by
  rw [List.find?_eq_none]
  intro t ht
  have hall := List.all_eq_true.mp h t.name (List.mem_map_of_mem ht)
  simpa [bne_iff_ne] using hall

private theorem find_keyInputs (key : ByteArray) :
    (coreTables key).findTable? "FixedHop::key_inputs" =
      some { name := "FixedHop::key_inputs", rowType := .tuple [.field], rows := keyInputsRows key } := by
  unfold coreTables Aiur.Program.findTable?
  dsimp only
  rw [List.find?_append]
  have hnone : IxVM_A.coreTables.tables.find? (·.name == "FixedHop::key_inputs") = none :=
    find?_coreTableList_none (by decide +kernel)
  rw [hnone, Option.none_or]
  simp [fixedHopCoreTables]

private theorem find_keyValues (key : ByteArray) :
    (coreTables key).findTable? "FixedHop::key_values" =
      some { name := "FixedHop::key_values", rowType := .tuple (List.replicate 4 .field),
             rows := keyValuesRows key } := by
  unfold coreTables Aiur.Program.findTable?
  dsimp only
  rw [List.find?_append]
  have hnone : IxVM_A.coreTables.tables.find? (·.name == "FixedHop::key_values") = none :=
    find?_coreTableList_none (by decide +kernel)
  rw [hnone, Option.none_or]
  simp [fixedHopCoreTables]

private theorem find_keyDigestInputs (key : ByteArray) :
    (coreTables key).findTable? "FixedHop::key_digest_inputs" =
      some { name := "FixedHop::key_digest_inputs", rowType := .tuple [], rows := [.tuple []] } := by
  unfold coreTables Aiur.Program.findTable?
  dsimp only
  rw [List.find?_append]
  have hnone : IxVM_A.coreTables.tables.find? (·.name == "FixedHop::key_digest_inputs") = none :=
    find?_coreTableList_none (by decide +kernel)
  rw [hnone, Option.none_or]
  simp [fixedHopCoreTables]

private theorem find_keyDigestOutputs (key : ByteArray) :
    (coreTables key).findTable? "FixedHop::key_digest_outputs" =
      some { name := "FixedHop::key_digest_outputs", rowType := .tuple (List.replicate 32 .field),
             rows := [keyDigestOutputRow key] } := by
  unfold coreTables Aiur.Program.findTable?
  dsimp only
  rw [List.find?_append]
  have hnone : IxVM_A.coreTables.tables.find? (·.name == "FixedHop::key_digest_outputs") = none :=
    find?_coreTableList_none (by decide +kernel)
  rw [hnone, Option.none_or]
  simp [fixedHopCoreTables]

private theorem coreTables_tables_ok (key : ByteArray) :
    ∀ table ∈ (coreTables key).tables, Aiur.checkTable (coreTables key) table = .ok () := by
  intro table hmem
  simp only [coreTables, List.mem_append] at hmem
  rcases hmem with hIx | hFh
  · exact (checkTable_eq_of_enums (p := coreTables key) (q := IxVM_A.coreTables) rfl table).trans
      (IxVM_A.tables_ok table hIx)
  · simp only [fixedHopCoreTables, List.mem_cons, List.not_mem_nil, or_false] at hFh
    rcases hFh with rfl | rfl | rfl | rfl
    · refine Aiur.checkTable_ok_of
        (by dsimp only [coreTables, IxVM_A.coreTables]; decide +kernel)
        (by dsimp only [coreTables, IxVM_A.coreTables]; decide +kernel) ?_
      intro row hrow
      simp only [keyInputsRows, List.mem_map] at hrow
      obtain ⟨i, -, rfl⟩ := hrow
      simp [Aiur.Value.type, Aiur.Value.wellFormed]
    · refine Aiur.checkTable_ok_of
        (by dsimp only [coreTables, IxVM_A.coreTables]; decide +kernel)
        (by dsimp only [coreTables, IxVM_A.coreTables]; decide +kernel) ?_
      intro row hrow
      simp only [keyValuesRows, List.mem_map] at hrow
      obtain ⟨i, -, rfl⟩ := hrow
      constructor
      · simp only [Aiur.Value.type, List.map_map, Function.comp_def, List.map_const',
          List.length_range]
      · simp only [Aiur.Value.wellFormed, List.map_map, Function.comp_def]
        simp
    · refine Aiur.checkTable_ok_of
        (by dsimp only [coreTables, IxVM_A.coreTables]; decide +kernel)
        (by dsimp only [coreTables, IxVM_A.coreTables]; decide +kernel) ?_
      intro row hrow
      simp only [List.mem_singleton] at hrow
      subst hrow
      exact ⟨by simp [Aiur.Value.type], by simp [Aiur.Value.wellFormed]⟩
    · refine Aiur.checkTable_ok_of
        (by dsimp only [coreTables, IxVM_A.coreTables]; decide +kernel)
        (by dsimp only [coreTables, IxVM_A.coreTables]; decide +kernel) ?_
      intro row hrow
      simp only [List.mem_singleton] at hrow
      subst hrow
      unfold keyDigestOutputRow
      constructor
      · have hlen : (keyDigestBytes key).data.toList.length = 32 := by
          rw [Array.length_toList]; exact keyDigestBytes_size key
        simp only [Aiur.Value.type, List.map_map, Function.comp_def, List.map_const', hlen]
      · simp only [Aiur.Value.wellFormed, List.map_map, Function.comp_def, List.all_eq_true,
          List.mem_map, id_eq]
        rintro _ ⟨_, _, rfl⟩
        rfl

private theorem coreTables_maps_ok (key : ByteArray) (hsz : key.size < 2 ^ 64) :
    ∀ map ∈ (coreTables key).maps, Aiur.checkMap (coreTables key) map = .ok () := by
  intro map hmem
  simp only [coreTables, List.mem_append] at hmem
  rcases hmem with hIx | hFh
  · have hIx' := hIx
    simp only [IxVM_A.coreTables, IxVM_A.maps, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hIx
    rcases hIx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (checkMap_eq_of_find (p := IxVM_A.coreTables) (q := coreTables key) rfl
        (findTable_eq_ixvm key IxVM_A.find_byteInputs)
        (findTable_eq_ixvm key IxVM_A.find_byteValues)).trans (IxVM_A.maps_ok _ hIx')
    · exact (checkMap_eq_of_find (p := IxVM_A.coreTables) (q := coreTables key) rfl
        (findTable_eq_ixvm key IxVM_A.find_byteInputs)
        (findTable_eq_ixvm key IxVM_A.find_byteBits)).trans (IxVM_A.maps_ok _ hIx')
    · exact (checkMap_eq_of_find (p := IxVM_A.coreTables) (q := coreTables key) rfl
        (findTable_eq_ixvm key IxVM_A.find_pairInputsT)
        (findTable_eq_ixvm key IxVM_A.find_pairUnits)).trans (IxVM_A.maps_ok _ hIx')
    · exact (checkMap_eq_of_find (p := IxVM_A.coreTables) (q := coreTables key) rfl
        (findTable_eq_ixvm key IxVM_A.find_pairInputsT)
        (findTable_eq_ixvm key IxVM_A.find_pairXors)).trans (IxVM_A.maps_ok _ hIx')
    · exact (checkMap_eq_of_find (p := IxVM_A.coreTables) (q := coreTables key) rfl
        (findTable_eq_ixvm key IxVM_A.find_pairInputsT)
        (findTable_eq_ixvm key IxVM_A.find_pairAdds)).trans (IxVM_A.maps_ok _ hIx')
    · exact (checkMap_eq_of_find (p := IxVM_A.coreTables) (q := coreTables key) rfl
        (findTable_eq_ixvm key IxVM_A.find_pairInputsT)
        (findTable_eq_ixvm key IxVM_A.find_pairSubs)).trans (IxVM_A.maps_ok _ hIx')
    · exact (checkMap_eq_of_find (p := IxVM_A.coreTables) (q := coreTables key) rfl
        (findTable_eq_ixvm key IxVM_A.find_pairInputsT)
        (findTable_eq_ixvm key IxVM_A.find_pairMuls)).trans (IxVM_A.maps_ok _ hIx')
    · exact (checkMap_eq_of_find (p := IxVM_A.coreTables) (q := coreTables key) rfl
        (findTable_eq_ixvm key IxVM_A.find_pairInputsT)
        (findTable_eq_ixvm key IxVM_A.find_pairXorParts4)).trans (IxVM_A.maps_ok _ hIx')
    · exact (checkMap_eq_of_find (p := IxVM_A.coreTables) (q := coreTables key) rfl
        (findTable_eq_ixvm key IxVM_A.find_pairInputsT)
        (findTable_eq_ixvm key IxVM_A.find_pairXorParts7)).trans (IxVM_A.maps_ok _ hIx')
    · exact (checkMap_eq_of_find (p := IxVM_A.coreTables) (q := coreTables key) rfl
        (findTable_eq_ixvm key IxVM_A.find_sumInputs)
        (findTable_eq_ixvm key IxVM_A.find_sumBytes)).trans (IxVM_A.maps_ok _ hIx')
  · simp only [fixedHopCoreMaps, List.mem_cons, List.not_mem_nil, or_false] at hFh
    rcases hFh with rfl | rfl
    · refine Aiur.checkMap_ok_of ?_
        (by dsimp only [coreTables, IxVM_A.coreTables, keyWordCoreMap]; decide +kernel)
        (by dsimp only [coreTables, IxVM_A.coreTables, keyWordCoreMap]; decide +kernel)
        (by dsimp only [coreTables, IxVM_A.coreTables, keyWordCoreMap]; decide +kernel)
        (by dsimp only [keyWordCoreMap]; decide +kernel)
        (find_keyInputs key) (find_keyValues key) rfl rfl
        (by simp [keyInputsRows, keyValuesRows]) ?_
      · rintro ⟨n, t⟩ hp
        simp only [keyWordCoreMap, List.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        dsimp only [coreTables, IxVM_A.coreTables]
        decide +kernel
      · unfold keyInputsRows
        apply List.Nodup.map_on _ List.nodup_range
        intro x hx y hy h
        simp only [List.mem_range] at hx hy
        simp only [Aiur.Value.tuple.injEq, List.cons.injEq, Aiur.Value.field.injEq, and_true] at h
        have hw := words_lt_modulus hsz
        exact Refine.natCast_inj (lt_trans hx hw) (lt_trans hy hw) h
    · refine Aiur.checkMap_ok_of ?_
        (by dsimp only [coreTables, IxVM_A.coreTables, keyDigestBytesCoreMap]; decide +kernel)
        (by dsimp only [coreTables, IxVM_A.coreTables, keyDigestBytesCoreMap]; decide +kernel)
        (by dsimp only [coreTables, IxVM_A.coreTables, keyDigestBytesCoreMap]; decide +kernel)
        (by dsimp only [keyDigestBytesCoreMap]; decide +kernel)
        (find_keyDigestInputs key) (find_keyDigestOutputs key) rfl rfl
        (by simp only [List.length_singleton])
        (List.nodup_singleton _)
      · rintro _ hp
        simp [keyDigestBytesCoreMap] at hp

/-- **Kernel-checked static table typechecking** for `NarrowFixedHop.coreTables key` for arbitrary
predecessor verifying key `key : ByteArray` (`key.size < 2 ^ 64`, zero `native_decide`). -/
theorem tablesChecked (key : ByteArray) (hsz : key.size < 2 ^ 64) :
    Aiur.typecheck (coreTables key) = .ok () := by
  refine Aiur.typecheck_ok_of rfl
    (by change Aiur.checkDeclarations [] = .ok (); decide +kernel)
    (by change Aiur.findDuplicate ((IxVM_A.coreTables.maps ++ fixedHopCoreMaps).map (·.name)) [] = none
        decide +kernel)
    ?_ (coreTables_tables_ok key) (coreTables_maps_ok key hsz)
  have htabNames : (coreTables key).tables.map (·.name) =
      IxVM_A.coreTableList.map (·.name) ++
      ["FixedHop::key_inputs", "FixedHop::key_values",
       "FixedHop::key_digest_inputs", "FixedHop::key_digest_outputs"] := by
    simp only [coreTables, IxVM_A.coreTables, List.map_append, fixedHopCoreTables,
      List.map_cons, List.map_nil]
  rw [htabNames]
  decide +kernel

/-- Checked `Generic.Source F` of `MultiStark.StarkShrinkNarrow.FixedHopKey.program key`
for arbitrary predecessor verifying key `key : ByteArray` (`key.size < 2 ^ 64`). -/
def source (key : ByteArray) (hsz : key.size < 2 ^ 64) : Generic.Source F :=
  ⟨program key, coreTables key, tablesChecked key hsz⟩

theorem source_world_eq (key : ByteArray) (hsz : key.size < 2 ^ 64) :
    (source key hsz).world = W key := by
  dsimp only [source, Generic.Source.world, Generic.sourceWorld, W]
  congr 1
  funext name args
  cases (program key).sourceFunction? name <;> rfl

theorem Matches.source_eq {key : ByteArray} (hsz : key.size < 2 ^ 64)
    {prepared : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)}
    (m : Matches key prepared) :
    prepared.environment.source = source key hsz := by
  obtain ⟨hp, ht⟩ := m
  cases hs : prepared.environment.source with
  | mk p t c =>
    rw [hs] at hp ht
    simp only at hp ht
    subst hp ht
    rfl

/-! ### Function lookup & `Nodup` -/

private theorem added_names_disjoint_narrow :
    addedFunctions.all (fun f => !(NarrowRec.functions.any fun g => g.name == f.name)) = true := by
  decide +kernel

private theorem added_names_nodup : (addedFunctions.map (·.name)).Nodup := by
  decide

theorem functionNames_nodup : (functions.map (·.name)).Nodup := by
  unfold functions
  rw [List.map_append, List.nodup_append]
  refine ⟨NarrowRec.functionNames_nodup, added_names_nodup, ?_⟩
  intro x hx y hy hxy
  subst hxy
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
  have hdisj := List.all_eq_true.mp added_names_disjoint_narrow f hf
  simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hdisj
  obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hx
  exact hdisj g hg hgn

private theorem lookup_added (key : ByteArray) (f : Generic.Function F)
    (hmem : f ∈ addedFunctions) (htp : f.typeParams = [])
    (hhead : f.name.toByteArray.data.toList.head? ≠ some 36) :
    (program key).sourceFunction? f.name =
      some { types := [], params := f.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := f.body } :=
  Program.sourceFunction?_of_mem (p := program key) (f := f) functionNames_nodup
    (List.mem_append_right _ hmem) (head_ne_of_bytes hhead) htp

theorem statement_bytes_lookup (key : ByteArray) :
    (program key).sourceFunction? "CompressWrap::statement_bytes" =
      some { types := [],
             params := CompressWrap.statement_bytes.params.map fun (n, t) =>
               (n, (t.subst []).toCore),
             body := CompressWrap.statement_bytes.body } :=
  lookup_added key CompressWrap.statement_bytes (by simp [addedFunctions]) rfl (by decide +kernel)

theorem key_stream_lookup (key : ByteArray) :
    (program key).sourceFunction? "FixedHop::key_stream" =
      some { types := [],
             params := FixedHop.key_stream.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := FixedHop.key_stream.body } :=
  lookup_added key FixedHop.key_stream (by simp [addedFunctions]) rfl (by decide +kernel)

theorem skip_bytes_lookup (key : ByteArray) :
    (program key).sourceFunction? "FixedHop::skip_bytes" =
      some { types := [],
             params := FixedHop.skip_bytes.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := FixedHop.skip_bytes.body } :=
  lookup_added key FixedHop.skip_bytes (by simp [addedFunctions]) rfl (by decide +kernel)

theorem key_digest_lookup (key : ByteArray) :
    (program key).sourceFunction? "FixedHop::key_digest" =
      some { types := [],
             params := FixedHop.key_digest.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := FixedHop.key_digest.body } :=
  lookup_added key FixedHop.key_digest (by simp [addedFunctions]) rfl (by decide +kernel)

theorem verify_root_lookup (key : ByteArray) :
    (program key).sourceFunction? "FixedHop::verify_root" =
      some { types := [],
             params := FixedHop.verify_root.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := FixedHop.verify_root.body } :=
  lookup_added key FixedHop.verify_root (by simp [addedFunctions]) rfl (by decide +kernel)

theorem verify_pinned_lookup (key : ByteArray) :
    (program key).sourceFunction? "FixedHop::verify_pinned" =
      some { types := [],
             params := FixedHop.verify_pinned.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := FixedHop.verify_pinned.body } :=
  lookup_added key FixedHop.verify_pinned (by simp [addedFunctions]) rfl (by decide +kernel)

private theorem keyWord_not_fn :
    functions.all (fun f => f.name != "FixedHop::key_word") = true := by decide +kernel

private theorem keyDigestBytes_not_fn :
    functions.all (fun f => f.name != "FixedHop::key_digest_bytes") = true := by decide +kernel

theorem key_word_sourceFunction?_none (key : ByteArray) :
    (program key).sourceFunction? "FixedHop::key_word" = none := by
  have hsym : Instance.ofSymbol "FixedHop::key_word" = .ok ⟨"FixedHop::key_word", []⟩ :=
    Instance.ofSymbol_symbol ⟨"FixedHop::key_word", []⟩ (fun _ => head_ne_of_bytes (by decide +kernel))
  have hff : (program key).findFunction? "FixedHop::key_word" = none := by
    unfold Generic.Program.findFunction?
    rw [List.find?_eq_none]
    intro f hf
    simpa [bne_iff_ne] using List.all_eq_true.mp keyWord_not_fn f hf
  simp [Generic.Program.sourceFunction?, hsym, Except.toOption, hff]

theorem key_digest_bytes_sourceFunction?_none (key : ByteArray) :
    (program key).sourceFunction? "FixedHop::key_digest_bytes" = none := by
  have hsym : Instance.ofSymbol "FixedHop::key_digest_bytes" =
      .ok ⟨"FixedHop::key_digest_bytes", []⟩ :=
    Instance.ofSymbol_symbol ⟨"FixedHop::key_digest_bytes", []⟩
      (fun _ => head_ne_of_bytes (by decide +kernel))
  have hff : (program key).findFunction? "FixedHop::key_digest_bytes" = none := by
    unfold Generic.Program.findFunction?
    rw [List.find?_eq_none]
    intro f hf
    simpa [bne_iff_ne] using List.all_eq_true.mp keyDigestBytes_not_fn f hf
  simp [Generic.Program.sourceFunction?, hsym, Except.toOption, hff]

/-! ### Constant agreement & fixed-hop constant lookup -/

private theorem rec_consts_no_keyWords :
    MultiStarkSource.Recursion.consts.all (fun c => c.name != "FixedHop::KEY_WORDS") = true := by
  decide +kernel

private theorem rec_consts_no_keyOffset :
    MultiStarkSource.Recursion.consts.all (fun c => c.name != "FixedHop::KEY_OFFSET") = true := by
  decide +kernel

private theorem elaborateConst_literal_field (p : Generic.Program F) (name : String) (v : F)
    (hfind : Consts.lookup p.consts name = .ok (.literal v)) :
    elaborateConst p name .field = .ok (.literal v) := by
  unfold elaborateConst
  rw [hfind]
  with_unfolding_all rfl

theorem constant_key_words (key : ByteArray) :
    (W key).constant "FixedHop::KEY_WORDS" .field = .ok (.literal (words key : F)) := by
  have hfind : Consts.lookup (program key).consts "FixedHop::KEY_WORDS" =
      .ok (.literal (words key : F)) := by
    unfold Consts.lookup
    dsimp only [program]
    rw [List.find?_append]
    have hnone : MultiStarkSource.Recursion.consts.find? (·.name == "FixedHop::KEY_WORDS") = none := by
      rw [List.find?_eq_none]
      intro c hc
      simpa [bne_iff_ne] using List.all_eq_true.mp rec_consts_no_keyWords c hc
    rw [hnone]
    rfl
  simp only [W, elaborateConst_literal_field (program key) "FixedHop::KEY_WORDS" _ hfind,
    Except.mapError]

theorem constant_key_offset (key : ByteArray) :
    (W key).constant "FixedHop::KEY_OFFSET" .field = .ok (.literal (pad key : F)) := by
  have hfind : Consts.lookup (program key).consts "FixedHop::KEY_OFFSET" =
      .ok (.literal (pad key : F)) := by
    unfold Consts.lookup
    dsimp only [program]
    rw [List.find?_append]
    have hnone : MultiStarkSource.Recursion.consts.find? (·.name == "FixedHop::KEY_OFFSET") = none := by
      rw [List.find?_eq_none]
      intro c hc
      simpa [bne_iff_ne] using List.all_eq_true.mp rec_consts_no_keyOffset c hc
    rw [hnone]
    rfl
  simp only [W, elaborateConst_literal_field (program key) "FixedHop::KEY_OFFSET" _ hfind,
    Except.mapError]

private def tinyConstProg (fns : List (Generic.Function F)) (tabs : List (Generic.Table F))
    (mps : List Generic.MapDecl) (consts : List (Generic.ConstDecl F)) : Generic.Program F := {
  functions := fns
  enums := MultiStarkSource.Recursion.enums
  structs := MultiStarkSource.Recursion.structs
  tables := tabs
  maps := mps
  aliases := MultiStarkSource.Recursion.aliases
  consts := consts
}

private inductive FhByteTrie (α : Type) where
  | node (val : Option α) (children : List (UInt8 × FhByteTrie α))

private def FhByteTrie.findChild {α : Type} (b : UInt8) :
    List (UInt8 × FhByteTrie α) → Option (FhByteTrie α)
  | [] => none
  | (k, ch) :: rest => if k == b then some ch else FhByteTrie.findChild b rest

private def FhByteTrie.lookup {α : Type} : FhByteTrie α → List UInt8 → Option α
  | .node val _, [] => val
  | .node _ children, b :: bs =>
    match FhByteTrie.findChild b children with
    | some ch => ch.lookup bs
    | none => none

private inductive FhByteTrie.Forall {α : Type} (P : List UInt8 → α → Prop) :
    List UInt8 → FhByteTrie α → Prop where
  | node {acc : List UInt8} {val : Option α} {children : List (UInt8 × FhByteTrie α)}
      (hv : ∀ v, val = some v → P acc.reverse v)
      (hc : ∀ p ∈ children, FhByteTrie.Forall P (p.1 :: acc) p.2) :
      FhByteTrie.Forall P acc (.node val children)

private theorem FhByteTrie.findChild_mem {α : Type} {b : UInt8}
    {children : List (UInt8 × FhByteTrie α)} {ch : FhByteTrie α}
    (h : FhByteTrie.findChild b children = some ch) : (b, ch) ∈ children := by
  induction children with
  | nil => simp [findChild] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    simp only [findChild] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      rw [beq_iff_eq.mp heq, h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem FhByteTrie.lookup_sound {α : Type} {P : List UInt8 → α → Prop} :
    ∀ {bs acc : List UInt8} {t : FhByteTrie α} {v : α},
      t.Forall P acc → t.lookup bs = some v → P (acc.reverse ++ bs) v
  | [], acc, .node val _, v, .node hv _, hlu => by
    simp only [lookup] at hlu
    simpa using hv v hlu
  | b :: bs, acc, .node _ children, v, .node _ hc, hlu => by
    simp only [lookup] at hlu
    cases hfc : FhByteTrie.findChild b children with
    | none => simp [hfc] at hlu
    | some ch =>
      rw [hfc] at hlu
      have hrec := FhByteTrie.lookup_sound (hc (b, ch) (FhByteTrie.findChild_mem hfc)) hlu
      simpa [List.reverse_cons, List.append_assoc] using hrec

private theorem fhTrie_forall_node {α : Type} {P : List UInt8 → α → Prop}
    {acc : List UInt8} {val : Option α} {children : List (UInt8 × FhByteTrie α)}
    (hv : ∀ v, val = some v → P acc.reverse v)
    (hc : ∀ p ∈ children, FhByteTrie.Forall P (p.1 :: acc) p.2) :
    FhByteTrie.Forall P acc (.node val children) :=
  .node hv hc

private theorem fhTrie_val_none {α : Type} {P : α → Prop} :
    ∀ v, (none : Option α) = some v → P v :=
  fun _ h => nomatch h

private theorem fhTrie_val_some {α : Type} {P : α → Prop} {v₀ : α} (h : P v₀) :
    ∀ v, some v₀ = some v → P v :=
  fun _ heq => Option.some.inj heq ▸ h

private theorem fhTrie_leaf_ok {P : String → Generic.Ty × Bool → Prop}
    {bs : List UInt8} {v₀ : Generic.Ty × Bool} (name₀ : String)
    (hbytes : name₀.toByteArray.data.toList = bs) (h : P name₀ v₀) :
    ∀ name : String, name.toByteArray.data.toList = bs → P name v₀ := by
  intro name hbn
  have heq : name = name₀ := by
    apply String.toByteArray_inj.mp
    cases h1 : name.toByteArray with | mk d1 =>
    cases h2 : name₀.toByteArray with | mk d2 =>
    rw [h1] at hbn; rw [h2] at hbytes
    cases d1; cases d2
    dsimp only at hbn hbytes
    rw [hbn, ← hbytes]
  exact heq ▸ h

mutual
private def fhPatOkRank0 (trie : FhByteTrie (Generic.Ty × Bool)) : Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .global name (some type) =>
    match trie.lookup name.toByteArray.data.toList with
    | some (ty', true) => ty' == type
    | _ => false
  | .global _ none => false
  | .load p | .repeat p _ => fhPatOkRank0 trie p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
    fhPatOkRank0List trie ps
  | .orElse l r _ => fhPatOkRank0 trie l && fhPatOkRank0 trie r

private def fhPatOkRank0List (trie : FhByteTrie (Generic.Ty × Bool)) :
    List (Generic.Pattern F) → Bool
  | [] => true
  | p :: ps => fhPatOkRank0 trie p && fhPatOkRank0List trie ps
end

private theorem fhPatOkRank0List_iff {trie : FhByteTrie (Generic.Ty × Bool)}
    {ps : List (Generic.Pattern F)} :
    fhPatOkRank0List trie ps = true ↔ ∀ p ∈ ps, fhPatOkRank0 trie p = true := by
  induction ps with
  | nil => simp [fhPatOkRank0List]
  | cons p ps ih =>
    simp only [fhPatOkRank0List, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

mutual
private def fhPatOk (trie : FhByteTrie (Generic.Ty × Bool)) : Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .global name (some type) =>
    match trie.lookup name.toByteArray.data.toList with
    | some (ty', _) => ty' == type
    | none => false
  | .global _ none => false
  | .load p | .repeat p _ => fhPatOk trie p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
    fhPatOkList trie ps
  | .orElse l r _ => fhPatOk trie l && fhPatOk trie r

private def fhPatOkList (trie : FhByteTrie (Generic.Ty × Bool)) :
    List (Generic.Pattern F) → Bool
  | [] => true
  | p :: ps => fhPatOk trie p && fhPatOkList trie ps
end

private theorem fhPatOkList_iff {trie : FhByteTrie (Generic.Ty × Bool)}
    {ps : List (Generic.Pattern F)} :
    fhPatOkList trie ps = true ↔ ∀ p ∈ ps, fhPatOk trie p = true := by
  induction ps with
  | nil => simp [fhPatOkList]
  | cons p ps ih =>
    simp only [fhPatOkList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private def FhGlobalOk (trie : FhByteTrie (Generic.Ty × Bool)) (name : String) :
    Generic.Ty × Bool → Prop
  | (ty, true) =>
    ty.concrete = true ∧
    ∃ v : F,
      (∀ key : ByteArray, (W key).constant name ty = .ok (.literal v)) ∧
      NarrowRec.W.constant name ty = .ok (.literal v)
  | (ty, false) =>
    ty.concrete = true ∧
    ∃ pat,
      (∀ key : ByteArray, (W key).constant name ty = .ok pat) ∧
      NarrowRec.W.constant name ty = .ok pat ∧
      fhPatOkRank0 trie pat = true

private theorem consts_lookup_append_ok {cs extraC : List (Generic.ConstDecl F)}
    {name : String} {pat : Generic.Pattern F}
    (h : Consts.lookup cs name = .ok pat) :
    Consts.lookup (cs ++ extraC) name = .ok pat := by
  unfold Consts.lookup at h ⊢
  rw [List.find?_append]
  cases hf : cs.find? (·.name == name) with
  | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
  | some d =>
    rw [hf] at h
    simpa using h

private theorem fhGlobalOk_nonLit_of_tiny (trie : FhByteTrie (Generic.Ty × Bool))
    (name : String) (ty : Generic.Ty) (pat : Generic.Pattern F)
    (hconc : ty.concrete = true)
    (hpat : fhPatOkRank0 trie pat = true)
    (hElab : ∀ (fns : List (Generic.Function F)) (tabs : List (Generic.Table F))
        (mps : List Generic.MapDecl) (extraC : List (Generic.ConstDecl F)),
        elaborateConst (tinyConstProg fns tabs mps (MultiStarkSource.Recursion.consts ++ extraC))
          name ty = .ok pat) :
    FhGlobalOk trie name (ty, false) := by
  refine ⟨hconc, pat, ?_, ?_, hpat⟩
  · intro key
    have h := hElab functions (IxVM_A.genericTables ++ fixedHopGenericTables key)
      (MultiStarkSource.Recursion.maps ++ fixedHopGenericMaps) (fixedHopConsts key)
    have h1 : elaborateConst (program key) name ty = .ok pat := h
    simp only [W, h1, Except.mapError]
  · have h := hElab NarrowRec.functions IxVM_A.genericTables MultiStarkSource.Recursion.maps []
    have hprog : NarrowRec.program = tinyConstProg NarrowRec.functions IxVM_A.genericTables
        MultiStarkSource.Recursion.maps (MultiStarkSource.Recursion.consts ++ []) := by
      simp [NarrowRec.program, tinyConstProg]
    have h2 : elaborateConst NarrowRec.program name ty = .ok pat := by rw [hprog]; exact h
    simp only [NarrowRec.W, NarrowRec.source, Source.world, sourceWorld, h2, Except.mapError]

section FhTrieElab
open Lean Elab Command

private def fhTrieInsert {α : Type} :
    FhByteTrie α → List UInt8 → α → FhByteTrie α
  | .node _ children, [], v => .node (some v) children
  | .node val children, b :: bs, v =>
    let rec go : List (UInt8 × FhByteTrie α) → List (UInt8 × FhByteTrie α)
      | [] => [(b, fhTrieInsert (.node none []) bs v)]
      | (k, ch) :: rest =>
        if k == b then (k, fhTrieInsert ch bs v) :: rest
        else (k, ch) :: go rest
    .node val (go children)

private partial def fhTrieToExpr {α : Type} (αExpr : Lean.Expr) (valToExpr : α → Lean.Expr) :
    FhByteTrie α → Lean.Expr
  | .node val children =>
    let optVal := match val with
      | none => mkApp (mkConst ``Option.none [0]) αExpr
      | some v => mkApp2 (mkConst ``Option.some [0]) αExpr (valToExpr v)
    let pairTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt8)
      (mkApp (mkConst ``FhByteTrie) αExpr)
    let chExpr := children.foldr
      (fun (k, ch) tail =>
        let p := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``UInt8)
          (mkApp (mkConst ``FhByteTrie) αExpr) (toExpr k) (fhTrieToExpr αExpr valToExpr ch)
        mkApp3 (mkConst ``List.cons [0]) pairTy p tail)
      (mkApp (mkConst ``List.nil [0]) pairTy)
    mkApp3 (mkConst ``FhByteTrie.node) αExpr optVal chExpr

private partial def fhUnpackListExpr (e : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    Array Lean.Expr :=
  if e.isAppOfArity ``List.cons 3 then
    fhUnpackListExpr (e.getArg! 2) (acc.push (e.getArg! 1))
  else acc

elab "#fh_const_keys_and_trie" : command => do
  let rKeys := MultiStarkSource.Recursion.consts.map (fun c => nameKey c.name)
  let natListTy := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let kPriv := mkPrivateName (← getEnv) `Refine.Outer.NarrowFixedHop.fhConstKeys
  liftCoreM <| addAndCompile (.defnDecl {
    name := kPriv, levelParams := [], type := natListTy, value := toExpr rKeys,
    hints := .regular 0, safety := .safe
  })
  let mut trie : FhByteTrie (Generic.Ty × Bool) := .node none []
  for (n, t) in NarrowRec.narrowGlobals do
    let isLit : Bool :=
      t == .field &&
      match Consts.lookup MultiStarkSource.Recursion.consts n with
      | .ok (.literal _) => true
      | _ => false
    trie := fhTrieInsert trie n.toByteArray.data.toList (t, isLit)
  let valTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Generic.Ty) (mkConst ``Bool)
  let trieTy := mkApp (mkConst ``FhByteTrie) valTy
  let valToExpr : Generic.Ty × Bool → Lean.Expr := fun (t, b) =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Generic.Ty) (mkConst ``Bool) (toExpr t) (toExpr b)
  let privTrie := mkPrivateName (← getEnv) `Refine.Outer.NarrowFixedHop.fhGlobalTrie
  liftCoreM <| addAndCompile (.defnDecl {
    name := privTrie, levelParams := [], type := trieTy,
    value := fhTrieToExpr valTy valToExpr trie,
    hints := .regular 0, safety := .safe
  })

end FhTrieElab

#fh_const_keys_and_trie

private theorem fhConstKeys_eq :
    MultiStarkSource.Recursion.consts.map (fun c => nameKey c.name) = fhConstKeys := by
  decide +kernel

set_option cbv.maxSteps 1000000 in
private theorem fhConstKeys_nodup : fhConstKeys.Nodup :=
  nodup_of_sortedKeys (by cbv; decide +kernel)

private theorem fhConstNames_nodup :
    (MultiStarkSource.Recursion.consts.map (·.name)).Nodup :=
  nodup_of_nameKeys (by simpa only [List.map_map, Function.comp_def, fhConstKeys_eq] using fhConstKeys_nodup)

private theorem fhGlobalOk_lit (name : String) (v : F)
    {d : Generic.ConstDecl F}
    (h1 : d ∈ MultiStarkSource.Recursion.consts)
    (hn : d.name = name) (hv : d.value = .literal v) :
    FhGlobalOk fhGlobalTrie name (.field, true) := by
  have hl : Consts.lookup MultiStarkSource.Recursion.consts name = .ok (.literal v) := by
    have h := Consts.lookup_of_mem fhConstNames_nodup h1
    rwa [hn, hv] at h
  refine ⟨by simp [Generic.Ty.concrete, Generic.Ty.parameters], v, ?_, ?_⟩
  · intro key
    have hlKey : Consts.lookup (program key).consts name = .ok (.literal v) :=
      consts_lookup_append_ok hl
    simp only [W, elaborateConst_literal_field (program key) name v hlKey, Except.mapError]
  · simp only [NarrowRec.W, NarrowRec.source, Source.world, sourceWorld,
      elaborateConst_literal_field NarrowRec.program name v hl, Except.mapError]

section FhTrieProofElab
open Lean Elab Command

private partial def buildFhTrieProof (instToExpr : ToExpr F)
    (rExprs rMems : Array Lean.Expr)
    (rIdx : Std.HashMap String Nat)
    (bytesToName : Std.HashMap (List UInt8) String)
    (PExpr : Lean.Expr)
    (acc : List UInt8) (accExpr : Lean.Expr)
    (t : FhByteTrie (Generic.Ty × Bool)) : MetaM Lean.Expr := do
  let fieldType := mkConst ``MultiStark.F
  let patType := mkApp (mkConst ``Generic.Pattern) fieldType
  let fnListTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``Generic.Function) fieldType)
  let tabListTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``Generic.Table) fieldType)
  let mapListTy := mkApp (mkConst ``List [0]) (mkConst ``Generic.MapDecl)
  let cdListTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``Generic.ConstDecl) fieldType)
  let excPatTy := mkApp2 (mkConst ``Except [0, 0]) (mkConst ``String) patType
  let valTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Generic.Ty) (mkConst ``Bool)
  let trieTy := mkApp (mkConst ``FhByteTrie) valTy
  let pairChTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt8) trieTy
  let u8ListTy := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
  let trieConst := mkConst ``fhGlobalTrie
  let mkArr (a b : Lean.Expr) : Lean.Expr := Lean.Expr.forallE `_ a b .default
  let valToExpr : Generic.Ty × Bool → Lean.Expr := fun (t, b) =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Generic.Ty) (mkConst ``Bool) (toExpr t) (toExpr b)
  let bytesExprOfName (nExpr : Lean.Expr) : Lean.Expr :=
    mkApp2 (mkConst ``Array.toList [0]) (mkConst ``UInt8)
      (mkApp (mkConst ``ByteArray.data) (mkApp (mkConst ``String.toByteArray) nExpr))
  match t with
  | .node val children =>
    let revExpr := mkApp2 (mkConst ``List.reverse [0]) (mkConst ``UInt8) accExpr
    let pAtRev := Lean.Expr.lam `v valTy
      (Lean.Expr.forallE `name (mkConst ``String)
        (mkArr
          (mkApp3 (mkConst ``Eq [1]) u8ListTy (bytesExprOfName (mkBVar 0)) revExpr)
          (mkApp3 (mkConst ``FhGlobalOk) trieConst (mkBVar 1) (mkBVar 2)))
        .default)
      .default
    let hv : Lean.Expr ← match val with
      | none => pure (mkApp2 (mkConst ``fhTrie_val_none) valTy pAtRev)
      | some (ty, isLit) =>
        let bs := acc.reverse
        let some name₀ := bytesToName[bs]?
          | throwError "no const name for trie bytes {bs}"
        let nameExpr := toExpr name₀
        let vExpr := valToExpr (ty, isLit)
        let hOk : Lean.Expr ←
          if isLit then
            let some rk := rIdx[name₀]? | throwError "const {name₀} not in Recursion.consts"
            let d := rExprs[rk]!
            let litVal := (d.getArg! 2).getArg! 1
            pure <| mkAppN (mkConst ``fhGlobalOk_lit)
              #[nameExpr, litVal, d, rMems[rk]!,
                mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``String) nameExpr,
                mkApp2 (mkConst ``Eq.refl [1]) patType (d.getArg! 2)]
          else
            let .ok pat := elaborateConst NarrowRec.program name₀ ty
              | throwError "failed to elaborate non-lit const {name₀}"
            let patExpr := @toExpr _ (@Generic.instToExprPattern _ instToExpr) pat
            let okPat := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``String) patType patExpr
            let hElab :=
              Lean.Expr.lam `fns fnListTy
                (Lean.Expr.lam `tabs tabListTy
                  (Lean.Expr.lam `mps mapListTy
                    (Lean.Expr.lam `extraC cdListTy
                      (mkApp2 (mkConst ``Eq.refl [1]) excPatTy okPat) .default) .default) .default)
                .default
            pure <| mkAppN (mkConst ``fhGlobalOk_nonLit_of_tiny)
              #[trieConst, nameExpr, toExpr ty, patExpr,
                mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true),
                mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true),
                hElab]
        let hLeaf := mkAppN (mkConst ``fhTrie_leaf_ok)
          #[mkApp (mkConst ``FhGlobalOk) trieConst, revExpr, vExpr, nameExpr,
            mkApp2 (mkConst ``Eq.refl [1]) u8ListTy revExpr, hOk]
        pure <| mkAppN (mkConst ``fhTrie_val_some) #[valTy, pAtRev, vExpr, hLeaf]
    let childPred := Lean.Expr.lam `p pairChTy
      (mkAppN (mkConst ``FhByteTrie.Forall)
        #[valTy, PExpr,
          mkApp3 (mkConst ``List.cons [0]) (mkConst ``UInt8)
            (mkProj ``Prod 0 (mkBVar 0)) accExpr,
          mkProj ``Prod 1 (mkBVar 0)])
      .default
    let mut chTailList := mkApp (mkConst ``List.nil [0]) pairChTy
    let mut chTailProof := mkApp2 (mkConst ``forall_mem_nil_intro) pairChTy childPred
    for (b, ch) in children.reverse do
      let bExpr := toExpr b
      let chAccExpr := mkApp3 (mkConst ``List.cons [0]) (mkConst ``UInt8) bExpr accExpr
      let chProof ← buildFhTrieProof instToExpr rExprs rMems rIdx bytesToName PExpr (b :: acc) chAccExpr ch
      let chExpr := fhTrieToExpr valTy valToExpr ch
      let pairExpr := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``UInt8) trieTy bExpr chExpr
      chTailProof := mkAppN (mkConst ``forall_mem_cons_intro)
        #[pairChTy, childPred, pairExpr, chTailList, chProof, chTailProof]
      chTailList := mkApp3 (mkConst ``List.cons [0]) pairChTy pairExpr chTailList
    let optVal := match val with
      | none => mkApp (mkConst ``Option.none [0]) valTy
      | some v => mkApp2 (mkConst ``Option.some [0]) valTy (valToExpr v)
    return mkAppN (mkConst ``fhTrie_forall_node)
      #[valTy, PExpr, accExpr, optVal, chTailList, hv, chTailProof]

elab "#fh_global_trie_sound" : command => do
  let env ← getEnv
  let some (.defnInfo rInfo) := env.find? ``MultiStarkSource.Recursion.consts
    | throwError "MultiStarkSource.Recursion.consts not found"
  let rExprs := fhUnpackListExpr rInfo.value
  let rConsts := MultiStarkSource.Recursion.consts
  unless rExprs.size == rConsts.length do
    throwError "const list expression length mismatch"
  let mut rIdx : Std.HashMap String Nat := {}
  for i in [0:rConsts.length] do
    rIdx := rIdx.insert rConsts[i]!.name i
  let mut bytesToName : Std.HashMap (List UInt8) String := {}
  for c in rConsts do
    bytesToName := bytesToName.insert c.name.toByteArray.data.toList c.name
  let fieldType := mkConst ``MultiStark.F
  let cdType := mkApp (mkConst ``Generic.ConstDecl) fieldType
  let cdListType := mkApp (mkConst ``List [0]) cdType
  let rConstsConst := mkConst ``MultiStarkSource.Recursion.consts
  let valTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Generic.Ty) (mkConst ``Bool)
  let u8ListTy := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
  let trieConst := mkConst ``fhGlobalTrie
  let mkArr (a b : Lean.Expr) : Lean.Expr := Lean.Expr.forallE `_ a b .default
  let mkMem (ty listTy listVal x : Lean.Expr) : Lean.Expr :=
    mkAppN (mkConst ``Membership.mem [0, 0])
      #[ty, listTy, mkApp (mkConst ``List.instMembership [0]) ty, listVal, x]
  let mkAllMem (ty listTy curList targetList : Lean.Expr) : Lean.Expr :=
    Lean.Expr.forallE `x ty
      (mkArr (mkMem ty listTy curList (mkBVar 0)) (mkMem ty listTy targetList (mkBVar 1)))
      .default
  let mut rSuf : Array Lean.Expr :=
    Array.replicate (rExprs.size + 1) (mkApp (mkConst ``List.nil [0]) cdType)
  for i in [0:rExprs.size] do
    let j := rExprs.size - 1 - i
    rSuf := rSuf.set! j (mkApp3 (mkConst ``List.cons [0]) cdType rExprs[j]! rSuf[j + 1]!)
  let bytesExprOfName (nExpr : Lean.Expr) : Lean.Expr :=
    mkApp2 (mkConst ``Array.toList [0]) (mkConst ``UInt8)
      (mkApp (mkConst ``ByteArray.data) (mkApp (mkConst ``String.toByteArray) nExpr))
  let PExpr : Lean.Expr :=
    Lean.Expr.lam `bs u8ListTy
      (Lean.Expr.lam `v valTy
        (Lean.Expr.forallE `name (mkConst ``String)
          (mkArr
            (mkApp3 (mkConst ``Eq [1]) u8ListTy (bytesExprOfName (mkBVar 0)) (mkBVar 2))
            (mkApp3 (mkConst ``FhGlobalOk) trieConst (mkBVar 1) (mkBVar 2)))
          .default)
        .default)
      .default
  let quoteField ← liftTermElabM
    (Modules.numeralQuoter (mkConst ``MultiStark.F) (fun x : F => x.val))
  let proofVal : Lean.Expr ← liftTermElabM do
    let rec buildRLets (i : Nat) (curH : Lean.Expr) (rMems : Array Lean.Expr) :
        MetaM Lean.Expr := do
      if h : i < rExprs.size then
        let a := rExprs[i]
        let tail := rSuf[i + 1]!
        let stepVal := mkAppN (mkConst ``mem_step)
          #[cdType, a, tail, rConstsConst, curH]
        let stepTy := mkApp2 (mkConst ``And)
          (mkMem cdType cdListType rConstsConst a)
          (mkAllMem cdType cdListType tail rConstsConst)
        Meta.withLetDecl (`rc ++ Name.mkNum .anonymous i) stepTy stepVal fun p => do
          let memA := mkAppN (mkConst ``And.left)
            #[mkMem cdType cdListType rConstsConst a,
              mkAllMem cdType cdListType tail rConstsConst, p]
          let nextH := mkAppN (mkConst ``And.right)
            #[mkMem cdType cdListType rConstsConst a,
              mkAllMem cdType cdListType tail rConstsConst, p]
          let body ← buildRLets (i + 1) nextH (rMems.push memA)
          Meta.mkLetFVars #[p] body
      else
        buildFhTrieProof quoteField rExprs rMems rIdx bytesToName PExpr
          [] (mkApp (mkConst ``List.nil [0]) (mkConst ``UInt8)) fhGlobalTrie
    let rId := Lean.Expr.lam `x cdType
      (Lean.Expr.lam `hx (mkMem cdType cdListType rConstsConst (mkBVar 0)) (mkBVar 0) .default)
      .default
    buildRLets 0 rId #[]
  let thmType := mkAppN (mkConst ``FhByteTrie.Forall)
    #[valTy, PExpr, mkApp (mkConst ``List.nil [0]) (mkConst ``UInt8), trieConst]
  let privName := mkPrivateName (← getEnv) `Refine.Outer.NarrowFixedHop.fhGlobalTrie_forall
  liftCoreM <| addDecl (.thmDecl {
    name := privName
    levelParams := []
    type := thmType
    value := proofVal
  })

end FhTrieProofElab

#fh_global_trie_sound

private theorem fhGlobalTrie_lookup_ok {name : String} {v : Generic.Ty × Bool}
    (h : fhGlobalTrie.lookup name.toByteArray.data.toList = some v) :
    FhGlobalOk fhGlobalTrie name v :=
  FhByteTrie.lookup_sound fhGlobalTrie_forall h name rfl

private theorem narrowGlobals_in_fhTrie :
    NarrowRec.narrowGlobals.all (fun e =>
      match fhGlobalTrie.lookup e.1.toByteArray.data.toList with
      | some (ty', _) => ty' == e.2
      | none => false) = true := by
  decide +kernel

theorem constant_narrowGlobals (key : ByteArray) {name : String} {ty : Generic.Ty}
    (hmem : (name, ty) ∈ NarrowRec.narrowGlobals) :
    (W key).constant name ty = NarrowRec.W.constant name ty := by
  have h := List.all_eq_true.mp narrowGlobals_in_fhTrie (name, ty) hmem
  cases hlu : fhGlobalTrie.lookup name.toByteArray.data.toList with
  | none => simp [hlu] at h
  | some pair =>
    rcases pair with ⟨ty', isLit⟩
    simp only [hlu, beq_iff_eq] at h; subst h
    cases isLit with
    | true =>
      obtain ⟨-, v, h1, h2⟩ := fhGlobalTrie_lookup_ok hlu
      rw [h1 key, h2]
    | false =>
      obtain ⟨-, pat, h1, h2, -⟩ := fhGlobalTrie_lookup_ok hlu
      rw [h1 key, h2]

/-! ### Map lookups in `coreTables key` -/

private theorem ixvm_maps_no_fixedHop :
    IxVM_A.coreTables.maps.all
      (fun m => m.name != "FixedHop::key_word" && m.name != "FixedHop::key_digest_bytes") = true := by
  decide +kernel

private theorem ixvm_tables_no_fixedHop :
    IxVM_A.coreTables.tables.all
      (fun t => t.name != "FixedHop::key_inputs" && t.name != "FixedHop::key_values" &&
        t.name != "FixedHop::key_digest_inputs" && t.name != "FixedHop::key_digest_outputs") = true := by
  decide +kernel

theorem findMap?_ixvm (key : ByteArray) {name : String} {m : Aiur.MapDecl}
    (h : IxVM_A.coreTables.findMap? name = some m) :
    (coreTables key).findMap? name = some m := by
  unfold Aiur.Program.findMap? at h ⊢
  dsimp only [coreTables]
  rw [List.find?_append, h]
  rfl

theorem findTable?_ixvm (key : ByteArray) {name : String} {t : Aiur.Table F}
    (h : IxVM_A.coreTables.findTable? name = some t) :
    (coreTables key).findTable? name = some t := by
  unfold Aiur.Program.findTable? at h ⊢
  dsimp only [coreTables]
  rw [List.find?_append, h]
  rfl

theorem findMap?_fixedHop_of_ne (key : ByteArray) {name : String}
    (h1 : name ≠ "FixedHop::key_word") (h2 : name ≠ "FixedHop::key_digest_bytes") :
    (coreTables key).findMap? name = IxVM_A.coreTables.findMap? name := by
  unfold Aiur.Program.findMap?
  dsimp only [coreTables, fixedHopCoreMaps, keyWordCoreMap, keyDigestBytesCoreMap]
  rw [List.find?_append]
  cases h : IxVM_A.coreTables.maps.find? (·.name == name) with
  | some m => rfl
  | none =>
    simp [List.find?, beq_false_of_ne h1.symm, beq_false_of_ne h2.symm]

private theorem ixvm_maps_tables_exist :
    IxVM_A.coreTables.maps.all (fun m =>
      (IxVM_A.coreTables.findTable? m.input).isSome &&
      (IxVM_A.coreTables.findTable? m.output).isSome) = true := by
  decide +kernel

theorem mapRows_ixvm (key : ByteArray) {m : Aiur.MapDecl} (hm : m ∈ IxVM_A.coreTables.maps) :
    (coreTables key).mapRows m = IxVM_A.coreTables.mapRows m := by
  have h := List.all_eq_true.mp ixvm_maps_tables_exist m hm
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨tIn, hIn⟩, ⟨tOut, hOut⟩⟩ := h
  unfold Aiur.Program.mapRows
  rw [hIn, hOut, findTable?_ixvm key hIn, findTable?_ixvm key hOut]

theorem lookupMap_of_ne_fixedHop (key : ByteArray) {name : String}
    (h1 : name ≠ "FixedHop::key_word") (h2 : name ≠ "FixedHop::key_digest_bytes")
    (args : List (SourceValue F)) :
    lookupMap (coreTables key) name args = lookupMap IxVM_A.coreTables name args := by
  unfold lookupMap
  rw [findMap?_fixedHop_of_ne key h1 h2]
  cases hfm : IxVM_A.coreTables.findMap? name with
  | none => rfl
  | some m =>
    have hm : m ∈ IxVM_A.coreTables.maps := List.mem_of_find?_eq_some hfm
    have hmr := mapRows_ixvm key hm
    have henums : (coreTables key).enums = IxVM_A.coreTables.enums := rfl
    simp only [hmr, henums]

theorem findMap?_key_word (key : ByteArray) :
    (coreTables key).findMap? "FixedHop::key_word" = some keyWordCoreMap := by
  unfold Aiur.Program.findMap?
  dsimp only [coreTables, fixedHopCoreMaps, keyWordCoreMap]
  rw [List.find?_append]
  have hnone : IxVM_A.coreTables.maps.find? (·.name == "FixedHop::key_word") = none := by
    rw [List.find?_eq_none]
    intro m hm
    have h := (Bool.and_eq_true ..).mp (List.all_eq_true.mp ixvm_maps_no_fixedHop m hm)
    simpa [bne_iff_ne] using h.1
  rw [hnone]
  rfl

theorem findMap?_key_digest_bytes (key : ByteArray) :
    (coreTables key).findMap? "FixedHop::key_digest_bytes" = some keyDigestBytesCoreMap := by
  unfold Aiur.Program.findMap?
  dsimp only [coreTables, fixedHopCoreMaps, keyWordCoreMap, keyDigestBytesCoreMap]
  rw [List.find?_append]
  have hnone : IxVM_A.coreTables.maps.find? (·.name == "FixedHop::key_digest_bytes") = none := by
    rw [List.find?_eq_none]
    intro m hm
    have h := (Bool.and_eq_true ..).mp (List.all_eq_true.mp ixvm_maps_no_fixedHop m hm)
    simpa [bne_iff_ne] using h.2
  rw [hnone]
  rfl

private theorem ixvm_findTable?_none_fixedHop (name : String)
    (h : name = "FixedHop::key_inputs" ∨ name = "FixedHop::key_values" ∨
      name = "FixedHop::key_digest_inputs" ∨ name = "FixedHop::key_digest_outputs") :
    IxVM_A.coreTables.tables.find? (·.name == name) = none := by
  rw [List.find?_eq_none]
  intro t ht
  have hall := List.all_eq_true.mp ixvm_tables_no_fixedHop t ht
  simp only [Bool.and_eq_true, bne_iff_ne] at hall
  rcases h with rfl | rfl | rfl | rfl
  · simpa using hall.1.1.1
  · simpa using hall.1.1.2
  · simpa using hall.1.2
  · simpa using hall.2

theorem mapRows_key_word (key : ByteArray) :
    (coreTables key).mapRows keyWordCoreMap = (keyInputsRows key).zip (keyValuesRows key) := by
  unfold Aiur.Program.mapRows Aiur.Program.findTable?
  dsimp only [coreTables, fixedHopCoreTables, keyWordCoreMap]
  rw [List.find?_append, List.find?_append,
    ixvm_findTable?_none_fixedHop _ (Or.inl rfl),
    ixvm_findTable?_none_fixedHop _ (Or.inr (Or.inl rfl))]
  rfl

theorem mapRows_key_digest_bytes (key : ByteArray) :
    (coreTables key).mapRows keyDigestBytesCoreMap = [(.tuple [], keyDigestOutputRow key)] := by
  unfold Aiur.Program.mapRows Aiur.Program.findTable?
  dsimp only [coreTables, fixedHopCoreTables, keyDigestBytesCoreMap]
  rw [List.find?_append, List.find?_append,
    ixvm_findTable?_none_fixedHop _ (Or.inr (Or.inr (Or.inl rfl))),
    ixvm_findTable?_none_fixedHop _ (Or.inr (Or.inr (Or.inr rfl)))]
  rfl

/-! ## Section 2: One-Way `SubWorld` Embedding `NarrowFixedHop.W key → NarrowRec.W` -/

/-- The 9 symbols added on top of `NarrowRec`: 7 functions and 2 fixed-table maps. -/
def fixedHopExcluded : List String := [
  "CompressWrap::statement_bytes", "CompressWrap::verify_root",
  "FixedHop::key_stream", "FixedHop::skip_bytes", "FixedHop::key_digest",
  "FixedHop::verify_root", "FixedHop::verify_pinned",
  "FixedHop::key_word", "FixedHop::key_digest_bytes"
]

/-- A callee symbol whose underlying name is NOT one of the 9 added `CompressWrap`/`FixedHop`
symbols (hence belongs to `NarrowRec.W`). Wrapped as a `structure` so `Meta.whnf` never unfolds
`Instance.ofSymbol` on long concrete symbol names. -/
structure IsNarrowBase (name : String) : Prop where
  ok : match (Instance.ofSymbol name).toOption with
    | some k => k.name ∉ fixedHopExcluded
    | none => True

theorem isNarrowBase_instanceName {name : String} {types : Types}
    {typeArgs : Option (List Generic.Ty)}
    (hne : name ∉ fixedHopExcluded) (hhead : name.toList.head? ≠ some '$') :
    IsNarrowBase (instanceName types name typeArgs) := by
  refine ⟨?_⟩
  unfold instanceName
  have hsym := Instance.ofSymbol_symbol ⟨name, (typeArgs.getD []).map (Generic.Ty.subst types)⟩
    (fun _ => hhead)
  rw [hsym]
  exact hne

theorem isNarrowBase_of_contains (name : String)
    (hne : fixedHopExcluded.contains name = false)
    (hh : name.toByteArray.data.toList.head? ≠ some 36) :
    IsNarrowBase name := by
  have h := isNarrowBase_instanceName (types := []) (typeArgs := none)
    (fun hm => Bool.noConfusion (hne.symm.trans (List.contains_iff_mem.mpr hm)))
    (head_ne_of_bytes hh)
  simpa [instanceName, Instance.symbol] using h

mutual
private def fhFastExprOk (trie : FhByteTrie (Generic.Ty × Bool)) : Generic.Expr F → Bool
  | .literal _ | .var _ | .global _ none => true
  | .global name (some type) =>
    match trie.lookup name.toByteArray.data.toList with
    | some (ty', _) => ty' == type
    | none => false
  | .tuple es | .array es | .construct _ _ _ es | .constructAs _ _ _ es | .record _ es
  | .update _ es | .builtin _ es => fhFastExprOkList trie es
  | .repeat e _ | .index e _ | .slice e _ _ | .member e _ | .project e _ | .store e | .load e
  | .hint _ e _ | .neg e | .control _ e => fhFastExprOk trie e
  | .letValue p e b => fhPatOk trie p && fhFastExprOk trie e && fhFastExprOk trie b
  | .binary _ l r => fhFastExprOk trie l && fhFastExprOk trie r
  | .call name _ es =>
    match name.toByteArray.data.toList.head? with
    | some 36 => false
    | some 67 => !(fixedHopExcluded.contains name) && fhFastExprOkList trie es
    | some 70 => !(fixedHopExcluded.contains name) && fhFastExprOkList trie es
    | _ => fhFastExprOkList trie es
  | .matchValue e arms => fhFastExprOk trie e && fhFastExprOkArms trie arms

private def fhFastExprOkList (trie : FhByteTrie (Generic.Ty × Bool)) :
    List (Generic.Expr F) → Bool
  | [] => true
  | e :: es => fhFastExprOk trie e && fhFastExprOkList trie es

private def fhFastExprOkArms (trie : FhByteTrie (Generic.Ty × Bool)) :
    List (Generic.Pattern F × Generic.Expr F) → Bool
  | [] => true
  | (p, b) :: arms => fhPatOk trie p && fhFastExprOk trie b && fhFastExprOkArms trie arms
end

private theorem fhFastExprOkList_iff {trie : FhByteTrie (Generic.Ty × Bool)}
    {es : List (Generic.Expr F)} :
    fhFastExprOkList trie es = true ↔ ∀ e ∈ es, fhFastExprOk trie e = true := by
  induction es with
  | nil => simp [fhFastExprOkList]
  | cons e es ih =>
    simp only [fhFastExprOkList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private theorem fhFastExprOkArms_iff {trie : FhByteTrie (Generic.Ty × Bool)}
    {arms : List (Generic.Pattern F × Generic.Expr F)} :
    fhFastExprOkArms trie arms = true ↔
      ∀ a ∈ arms, fhPatOk trie a.1 = true ∧ fhFastExprOk trie a.2 = true := by
  induction arms with
  | nil => simp [fhFastExprOkArms]
  | cons a arms ih =>
    rcases a with ⟨p, b⟩
    simp only [fhFastExprOkArms, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

set_option maxHeartbeats 2000000 in
private theorem narrow_all_exprOk_fixedHop :
    NarrowRec.functions.all (fun f => fhFastExprOk fhGlobalTrie f.body) = true := by
  decide +kernel

private theorem list_map_congr_id_fh {α : Type} {f : α → α} :
    ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, h x List.mem_cons_self,
      list_map_congr_id_fh (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem ty_subst_of_concrete_fh (env : Types) :
    ∀ t : Generic.Ty, t.concrete = true → t.subst env = t
  | .field, _ => by simp [Generic.Ty.subst]
  | .param _, h => by simp [Generic.Ty.concrete, Generic.Ty.parameters] at h
  | .ptr target, h => by
    simp only [Generic.Ty.subst]; congr 1
    exact ty_subst_of_concrete_fh env target
      (by simpa [Generic.Ty.concrete, Generic.Ty.parameters] using h)
  | .array target _, h => by
    simp only [Generic.Ty.subst]; congr 1
    exact ty_subst_of_concrete_fh env target
      (by simpa [Generic.Ty.concrete, Generic.Ty.parameters] using h)
  | .tuple items, h => by
    simp only [Generic.Ty.concrete, Generic.Ty.parameters, List.isEmpty_iff,
      List.flatMap_eq_nil_iff] at h
    simp only [Generic.Ty.subst]; congr 1
    exact list_map_congr_id_fh fun x hx =>
      ty_subst_of_concrete_fh env x (by simp [Generic.Ty.concrete, h x hx])
  | .named _ args, h => by
    simp only [Generic.Ty.concrete, Generic.Ty.parameters, List.isEmpty_iff,
      List.flatMap_eq_nil_iff] at h
    simp only [Generic.Ty.subst]; congr 1
    exact list_map_congr_id_fh fun x hx =>
      ty_subst_of_concrete_fh env x (by simp [Generic.Ty.concrete, h x hx])
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals have := List.sizeOf_lt_of_mem hx; omega

private theorem matchListWith_congr_fh {α : Type}
    {f₁ f₂ : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (hf : ∀ a b, f₁ a b = f₂ a b) :
    ∀ (xs : List α) (ys : List (SourceValue F)),
      matchListWith f₁ xs ys = matchListWith f₂ xs ys
  | [], [] => rfl
  | a :: xs, b :: ys => by simp only [matchListWith, hf a b, matchListWith_congr_fh hf xs ys]
  | [], _ :: _ | _ :: _, [] => rfl

private theorem narrow_constDepth_ge2 : 2 ≤ NarrowRec.W.constDepth := by decide

private theorem fixedHop_constDepth_ge2 (key : ByteArray) : 2 ≤ (W key).constDepth := by
  have h : (W key).constDepth = MultiStarkSource.Recursion.consts.length + 3 := by
    simp [W, program, fixedHopConsts]
  omega

private theorem matchPatternWith_fh_rank0 (key : ByteArray) (d₁ d₂ : Nat)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (types : Types) :
    ∀ p : Generic.Pattern F, fhPatOkRank0 fhGlobalTrie p = true → ∀ heap v,
      matchPatternWith (W key).constant d₁ types heap p v =
        matchPatternWith NarrowRec.W.constant d₂ types heap p v
  | .literal _, _, _, _ | .wildcard, _, _, _ | .bind _, _, _, _ => by simp only [matchPatternWith]
  | .global name (some ty), h, heap, v => by
    simp only [fhPatOkRank0] at h
    cases hlu : fhGlobalTrie.lookup name.toByteArray.data.toList with
    | none => simp [hlu] at h
    | some pair =>
      rcases pair with ⟨ty', isLit⟩
      cases isLit with
      | false => simp [hlu] at h
      | true =>
        simp only [hlu, beq_iff_eq] at h; subst h
        obtain ⟨hconc, val, h1, h2⟩ := fhGlobalTrie_lookup_ok hlu
        obtain ⟨d₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₁ ≠ 0)
        obtain ⟨d₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₂ ≠ 0)
        simp only [matchPatternWith, ty_subst_of_concrete_fh types ty' hconc,
          h1 key, h2, bind, Except.bind]
  | .global _ none, h, _, _ => by simp [fhPatOkRank0] at h
  | .load p, h, heap, v => by
    simp only [fhPatOkRank0] at h
    simp only [matchPatternWith, matchPatternWith_fh_rank0 key d₁ d₂ hd₁ hd₂ types p h]
  | .repeat p _, h, heap, v => by
    simp only [fhPatOkRank0] at h
    have ih := matchPatternWith_fh_rank0 key d₁ d₂ hd₁ hd₂ types p h heap
    cases v <;> simp only [matchPatternWith, ih]
  | .tuple ps, h, heap, v => by
    rw [fhPatOkRank0, fhPatOkRank0List_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith (W key).constant d₁ types heap q.1 u =
          matchPatternWith NarrowRec.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_fh_rank0 key d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .array ps, h, heap, v => by
    rw [fhPatOkRank0, fhPatOkRank0List_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith (W key).constant d₁ types heap q.1 u =
          matchPatternWith NarrowRec.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_fh_rank0 key d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .construct _ _ ps, h, heap, v => by
    rw [fhPatOkRank0, fhPatOkRank0List_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith (W key).constant d₁ types heap q.1 u =
          matchPatternWith NarrowRec.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_fh_rank0 key d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .constructAs _ _ _ ps, h, heap, v => by
    rw [fhPatOkRank0, fhPatOkRank0List_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith (W key).constant d₁ types heap q.1 u =
          matchPatternWith NarrowRec.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_fh_rank0 key d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .record head ps, h, heap, v => by
    rw [fhPatOkRank0, fhPatOkRank0List_iff] at h
    cases v with
    | construct name ctor vs =>
      simp only [matchPatternWith]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      simp only [bind, Except.bind, pure, Except.pure]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      exact matchListWith_congr_fh
        (fun child u => by
          cases child with
          | none => rfl
          | some q => exact matchPatternWith_fh_rank0 key d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u)
        _ vs
    | field _ | tuple _ | ptr _ _ => simp only [matchPatternWith]
  | .orElse l r _, h, heap, v => by
    simp only [fhPatOkRank0, Bool.and_eq_true] at h
    have ihl := matchPatternWith_fh_rank0 key d₁ d₂ hd₁ hd₂ types l h.1 heap v
    have ihr := matchPatternWith_fh_rank0 key d₁ d₂ hd₁ hd₂ types r h.2 heap v
    simp only [matchPatternWith, ihl, ihr]
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem q.2; omega)

private theorem matchPatternWith_fh (key : ByteArray) (d₁ d₂ : Nat)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (types : Types) :
    ∀ p : Generic.Pattern F, fhPatOk fhGlobalTrie p = true → ∀ heap v,
      matchPatternWith (W key).constant d₁ types heap p v =
        matchPatternWith NarrowRec.W.constant d₂ types heap p v
  | .literal _, _, _, _ | .wildcard, _, _, _ | .bind _, _, _, _ => by simp only [matchPatternWith]
  | .global name (some ty), h, heap, v => by
    simp only [fhPatOk] at h
    cases hlu : fhGlobalTrie.lookup name.toByteArray.data.toList with
    | none => simp [hlu] at h
    | some pair =>
      rcases pair with ⟨ty', isLit⟩
      simp only [hlu, beq_iff_eq] at h; subst h
      obtain ⟨d₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₁ ≠ 0)
      obtain ⟨d₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₂ ≠ 0)
      cases isLit with
      | true =>
        obtain ⟨hconc, val, h1, h2⟩ := fhGlobalTrie_lookup_ok hlu
        simp only [matchPatternWith, ty_subst_of_concrete_fh types ty' hconc,
          h1 key, h2, bind, Except.bind]
      | false =>
        obtain ⟨hconc, pat, h1, h2, hpat⟩ := fhGlobalTrie_lookup_ok hlu
        simp only [matchPatternWith, ty_subst_of_concrete_fh types ty' hconc,
          h1 key, h2, bind, Except.bind]
        exact matchPatternWith_fh_rank0 key d₁' d₂' (by omega) (by omega) [] pat hpat heap v
  | .global _ none, h, _, _ => by simp [fhPatOk] at h
  | .load p, h, heap, v => by
    simp only [fhPatOk] at h
    simp only [matchPatternWith, matchPatternWith_fh key d₁ d₂ hd₁ hd₂ types p h]
  | .repeat p _, h, heap, v => by
    simp only [fhPatOk] at h
    have ih := matchPatternWith_fh key d₁ d₂ hd₁ hd₂ types p h heap
    cases v <;> simp only [matchPatternWith, ih]
  | .tuple ps, h, heap, v => by
    rw [fhPatOk, fhPatOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith (W key).constant d₁ types heap q.1 u =
          matchPatternWith NarrowRec.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_fh key d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .array ps, h, heap, v => by
    rw [fhPatOk, fhPatOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith (W key).constant d₁ types heap q.1 u =
          matchPatternWith NarrowRec.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_fh key d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .construct _ _ ps, h, heap, v => by
    rw [fhPatOk, fhPatOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith (W key).constant d₁ types heap q.1 u =
          matchPatternWith NarrowRec.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_fh key d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .constructAs _ _ _ ps, h, heap, v => by
    rw [fhPatOk, fhPatOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith (W key).constant d₁ types heap q.1 u =
          matchPatternWith NarrowRec.W.constant d₂ types heap q.1 u :=
      fun q u => matchPatternWith_fh key d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .record head ps, h, heap, v => by
    rw [fhPatOk, fhPatOkList_iff] at h
    cases v with
    | construct name ctor vs =>
      simp only [matchPatternWith]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      simp only [bind, Except.bind, pure, Except.pure]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      exact matchListWith_congr_fh
        (fun child u => by
          cases child with
          | none => rfl
          | some q => exact matchPatternWith_fh key d₁ d₂ hd₁ hd₂ types q.1 (h q.1 q.2) heap u)
        _ vs
    | field _ | tuple _ | ptr _ _ => simp only [matchPatternWith]
  | .orElse l r _, h, heap, v => by
    simp only [fhPatOk, Bool.and_eq_true] at h
    have ihl := matchPatternWith_fh key d₁ d₂ hd₁ hd₂ types l h.1 heap v
    have ihr := matchPatternWith_fh key d₁ d₂ hd₁ hd₂ types r h.2 heap v
    simp only [matchPatternWith, ihl, ihr]
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem q.2; omega)

private theorem patAgree_fh_to_narrow (key : ByteArray) {types : Types} {p : Generic.Pattern F}
    (hp : fhPatOk fhGlobalTrie p = true) :
    PatAgree (W key) NarrowRec.W types p :=
  fun heap v => matchPatternWith_fh key (W key).constDepth NarrowRec.W.constDepth
    (fixedHop_constDepth_ge2 key) narrow_constDepth_ge2 types p hp heap v

private theorem fh_mapM_toExpr_all {P : Generic.Pattern F → Prop} {Q : Generic.Expr F → Prop}
    (hstep : ∀ p e, P p → Consts.toExpr p = .ok e → Q e) :
    ∀ {ps : List (Generic.Pattern F)} {es : List (Generic.Expr F)},
      (∀ p ∈ ps, P p) → ps.mapM Consts.toExpr = .ok es → ∀ e ∈ es, Q e
  | [], es, _, hm => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
    subst hm; intro _ h; cases h
  | p :: ps, es, hp, hm => by
    simp only [List.mapM_cons, bind, Except.bind] at hm
    cases h1 : Consts.toExpr p with
    | error _ => simp [h1] at hm
    | ok e1 =>
      rw [h1] at hm
      cases h2 : ps.mapM Consts.toExpr with
      | error _ => simp [h2] at hm
      | ok es2 =>
        rw [h2] at hm; simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
        intro e he
        rcases List.mem_cons.mp he with rfl | he2
        · exact hstep p e (hp p List.mem_cons_self) h1
        · exact fh_mapM_toExpr_all hstep (fun q hq => hp q (List.mem_cons_of_mem _ hq)) h2 e he2

private theorem subClosed_of_fhLitGlobal (key : ByteArray) {types : Types} {name : String}
    {ty : Generic.Ty} (h : FhGlobalOk fhGlobalTrie name (ty, true)) :
    SubClosed (W key) NarrowRec.W IsNarrowBase types (.global name (some ty)) := by
  obtain ⟨hconc, val, h1, h2⟩ := h
  have hsub := ty_subst_of_concrete_fh types ty hconc
  refine .global (fun pat hp => ?_) (fun pat body hp hb => ?_)
  · rw [hsub, h1 key, Except.ok.injEq] at hp; subst hp
    rw [hsub]; exact h2
  · rw [hsub, h1 key, Except.ok.injEq] at hp; subst hp
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at hb; subst hb
    exact .literal

private theorem subClosed_of_fhToExpr_rank0 (key : ByteArray) :
    ∀ (p : Generic.Pattern F) (e : Generic.Expr F),
      fhPatOkRank0 fhGlobalTrie p = true → Consts.toExpr p = .ok e →
      SubClosed (W key) NarrowRec.W IsNarrowBase [] e
  | .literal _, e, _, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .literal
  | .global name (some ty), e, hp, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [fhPatOkRank0] at hp
    cases hlu : fhGlobalTrie.lookup name.toByteArray.data.toList with
    | none => simp [hlu] at hp
    | some pair =>
      rcases pair with ⟨ty', isLit⟩
      cases isLit with
      | false => simp [hlu] at hp
      | true =>
        simp only [hlu, beq_iff_eq] at hp; subst hp
        exact subClosed_of_fhLitGlobal key (fhGlobalTrie_lookup_ok hlu)
  | .global _ none, _, hp, _ => by simp [fhPatOkRank0] at hp
  | .load p, e, hp, h => by
    simp only [fhPatOkRank0] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hpe : Consts.toExpr p with
    | error _ => simp [hpe] at h
    | ok e' =>
      rw [hpe] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .store (subClosed_of_fhToExpr_rank0 key p e' hp hpe)
  | .repeat p _, e, hp, h => by
    simp only [fhPatOkRank0] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hpe : Consts.toExpr p with
    | error _ => simp [hpe] at h
    | ok e' =>
      rw [hpe] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .«repeat» (subClosed_of_fhToExpr_rank0 key p e' hp hpe)
  | .tuple ps, e, hp, h => by
    rw [fhPatOkRank0, fhPatOkRank0List_iff] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .tuple (fh_mapM_toExpr_all (P := fun q => q ∈ ps ∧ fhPatOkRank0 fhGlobalTrie q = true)
        (fun q b hq hb => subClosed_of_fhToExpr_rank0 key q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
  | .array ps, e, hp, h => by
    rw [fhPatOkRank0, fhPatOkRank0List_iff] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .array (fh_mapM_toExpr_all (P := fun q => q ∈ ps ∧ fhPatOkRank0 fhGlobalTrie q = true)
        (fun q b hq hb => subClosed_of_fhToExpr_rank0 key q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
  | .record _ ps, e, hp, h => by
    rw [fhPatOkRank0, fhPatOkRank0List_iff] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .record (fh_mapM_toExpr_all (P := fun q => q ∈ ps ∧ fhPatOkRank0 fhGlobalTrie q = true)
        (fun q b hq hb => subClosed_of_fhToExpr_rank0 key q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
  | .construct ty _ ps, e, hp, h => by
    cases ty with
    | named _ _ =>
      rw [fhPatOkRank0, fhPatOkRank0List_iff] at hp
      simp only [Consts.toExpr, bind, Except.bind] at h
      cases hm : ps.mapM Consts.toExpr with
      | error _ => simp [hm] at h
      | ok es =>
        rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        exact .construct (fh_mapM_toExpr_all (P := fun q => q ∈ ps ∧ fhPatOkRank0 fhGlobalTrie q = true)
          (fun q b hq hb => subClosed_of_fhToExpr_rank0 key q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
    | _ => simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at h
  | .constructAs _ _ _ ps, e, hp, h => by
    rw [fhPatOkRank0, fhPatOkRank0List_iff] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .constructAs (fh_mapM_toExpr_all (P := fun q => q ∈ ps ∧ fhPatOkRank0 fhGlobalTrie q = true)
        (fun q b hq hb => subClosed_of_fhToExpr_rank0 key q b hq.2 hb) (fun q hq => ⟨hq, hp q hq⟩) hm)
  | .orElse .., _, _, h | .wildcard, _, _, h | .bind _, _, _, h => by
    simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at h
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hq.1; omega)

private theorem subClosed_of_fhExprOk (key : ByteArray) :
    ∀ (types : Types) (e : Generic.Expr F),
      fhFastExprOk fhGlobalTrie e = true →
      SubClosed (W key) NarrowRec.W IsNarrowBase types e
  | _, .literal _, _ => .literal
  | _, .var _, _ => .var
  | _, .global _ none, _ => .globalNone
  | types, .global name (some ty), h => by
    simp only [fhFastExprOk] at h
    cases hlu : fhGlobalTrie.lookup name.toByteArray.data.toList with
    | none => simp [hlu] at h
    | some pair =>
      rcases pair with ⟨ty', isLit⟩
      simp only [hlu, beq_iff_eq] at h; subst h
      cases isLit with
      | true => exact subClosed_of_fhLitGlobal key (fhGlobalTrie_lookup_ok hlu)
      | false =>
        obtain ⟨hconc, pat, h1, h2, hpat⟩ := fhGlobalTrie_lookup_ok hlu
        have hsub := ty_subst_of_concrete_fh types ty' hconc
        refine .global (fun p hp => ?_) (fun p b hp hb => ?_)
        · rw [hsub, h1 key, Except.ok.injEq] at hp; subst hp
          rw [hsub]; exact h2
        · rw [hsub, h1 key, Except.ok.injEq] at hp; subst hp
          exact subClosed_of_fhToExpr_rank0 key pat b hpat hb
  | types, .tuple es, h => by
    rw [fhFastExprOk, fhFastExprOkList_iff] at h
    exact .tuple fun x hx => subClosed_of_fhExprOk key types x (h x hx)
  | types, .array es, h => by
    rw [fhFastExprOk, fhFastExprOkList_iff] at h
    exact .array fun x hx => subClosed_of_fhExprOk key types x (h x hx)
  | types, .repeat e _, h => .repeat (subClosed_of_fhExprOk key types e h)
  | types, .index e _, h => .index (subClosed_of_fhExprOk key types e h)
  | types, .slice e _ _, h => .slice (subClosed_of_fhExprOk key types e h)
  | types, .construct _ _ _ es, h => by
    rw [fhFastExprOk, fhFastExprOkList_iff] at h
    exact .construct fun x hx => subClosed_of_fhExprOk key types x (h x hx)
  | types, .constructAs _ _ _ es, h => by
    rw [fhFastExprOk, fhFastExprOkList_iff] at h
    exact .constructAs fun x hx => subClosed_of_fhExprOk key types x (h x hx)
  | types, .record _ es, h => by
    rw [fhFastExprOk, fhFastExprOkList_iff] at h
    exact .record fun x hx => subClosed_of_fhExprOk key types x (h x hx)
  | types, .member e _, h => .member (subClosed_of_fhExprOk key types e h)
  | types, .update _ es, h => by
    rw [fhFastExprOk, fhFastExprOkList_iff] at h
    exact .update fun x hx => subClosed_of_fhExprOk key types x (h x hx)
  | types, .builtin _ es, h => by
    rw [fhFastExprOk, fhFastExprOkList_iff] at h
    exact .builtin fun x hx => subClosed_of_fhExprOk key types x (h x hx)
  | types, .project e _, h => .project (subClosed_of_fhExprOk key types e h)
  | types, .letValue p e b, h => by
    simp only [fhFastExprOk, Bool.and_eq_true] at h
    exact .letValue (patAgree_fh_to_narrow key h.1.1)
      (subClosed_of_fhExprOk key types e h.1.2)
      (subClosed_of_fhExprOk key types b h.2)
  | types, .store e, h => .store (subClosed_of_fhExprOk key types e h)
  | types, .load e, h => .load (subClosed_of_fhExprOk key types e h)
  | types, .hint _ e _, h => .hint (subClosed_of_fhExprOk key types e h)
  | types, .neg e, h => .neg (subClosed_of_fhExprOk key types e h)
  | types, .binary _ l r, h => by
    simp only [fhFastExprOk, Bool.and_eq_true] at h
    exact .binary (subClosed_of_fhExprOk key types l h.1)
      (subClosed_of_fhExprOk key types r h.2)
  | types, .call name _ es, h => by
    simp only [fhFastExprOk] at h
    have hFHBytes : ∀ s ∈ fixedHopExcluded,
        s.toByteArray.data.toList.head? = some 67 ∨
        s.toByteArray.data.toList.head? = some 70 := by
      intro s hs
      simp only [fixedHopExcluded, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; decide +kernel
      · left; decide +kernel
      · right; decide +kernel
      · right; decide +kernel
      · right; decide +kernel
      · right; decide +kernel
      · right; decide +kernel
      · right; decide +kernel
      · right; decide +kernel
    cases hb : name.toByteArray.data.toList.head? with
    | none =>
      rw [hb] at h
      have hne : name ∉ fixedHopExcluded := fun hm => by
        rcases hFHBytes name hm with h67 | h70 <;> (rw [hb] at *; cases ‹_›)
      have hh : name.toList.head? ≠ some '$' := head_ne_of_bytes (by rw [hb]; decide)
      rw [fhFastExprOkList_iff] at h
      exact .call (isNarrowBase_instanceName hne hh)
        fun x hx => subClosed_of_fhExprOk key types x (h x hx)
    | some b =>
      rw [hb] at h
      by_cases hb36 : b = 36
      · subst hb36; simp at h
      · have hh : name.toList.head? ≠ some '$' := head_ne_of_bytes (by rw [hb]; simp [hb36])
        by_cases hb67 : b = 67
        · subst hb67
          simp only [Bool.and_eq_true, Bool.not_eq_true', fhFastExprOkList_iff] at h
          have hne : name ∉ fixedHopExcluded := fun hm =>
            Bool.noConfusion (h.1.symm.trans (List.contains_iff_mem.mpr hm))
          exact .call (isNarrowBase_instanceName hne hh)
            fun x hx => subClosed_of_fhExprOk key types x (h.2 x hx)
        · by_cases hb70 : b = 70
          · subst hb70
            simp only [Bool.and_eq_true, Bool.not_eq_true', fhFastExprOkList_iff] at h
            have hne : name ∉ fixedHopExcluded := fun hm =>
              Bool.noConfusion (h.1.symm.trans (List.contains_iff_mem.mpr hm))
            exact .call (isNarrowBase_instanceName hne hh)
              fun x hx => subClosed_of_fhExprOk key types x (h.2 x hx)
          · have hne : name ∉ fixedHopExcluded := fun hm => by
              rcases hFHBytes name hm with h67 | h70
              · rw [hb] at h67; exact hb67 (Option.some.inj h67)
              · rw [hb] at h70; exact hb70 (Option.some.inj h70)
            have h' : fhFastExprOkList fhGlobalTrie es = true := by
              split at h
              · rename_i h36; exact absurd (Option.some.inj h36) hb36
              · rename_i h67; exact absurd (Option.some.inj h67) hb67
              · rename_i h70; exact absurd (Option.some.inj h70) hb70
              · exact h
            rw [fhFastExprOkList_iff] at h'
            exact .call (isNarrowBase_instanceName hne hh)
              fun x hx => subClosed_of_fhExprOk key types x (h' x hx)
  | types, .matchValue e arms, h => by
    simp only [fhFastExprOk, Bool.and_eq_true, fhFastExprOkArms_iff] at h
    exact .matchValue (subClosed_of_fhExprOk key types e h.1)
      (fun a ha => patAgree_fh_to_narrow key (h.2 a ha).1)
      (fun a ha => subClosed_of_fhExprOk key types a.2 (h.2 a ha).2)
  | types, .control _ e, h => .control (subClosed_of_fhExprOk key types e h)
termination_by _ e _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hx; omega)
    | (have := List.sizeOf_lt_of_mem ha; cases a; simp_all only [Prod.mk.sizeOf_spec]; omega)
private theorem subClosed_constantExpr (key : ByteArray) :
    ∀ c : Constant F, SubClosed (W key) NarrowRec.W IsNarrowBase [] (constantExpr c)
  | .field _ => by simp only [constantExpr]; exact .literal
  | .ptr _ a => Empty.elim a
  | .tuple vs => by
    simp only [constantExpr]
    refine .tuple fun e he => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    exact subClosed_constantExpr key v
  | .construct _ _ vs => by
    simp only [constantExpr]
    refine .construct fun e he => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    exact subClosed_constantExpr key v
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem hv; omega

private theorem added_in_excluded :
    addedFunctions.all (fun f => fixedHopExcluded.contains f.name) = true := by decide +kernel

theorem sourceFunction?_fixedHop_eq_narrow (key : ByteArray) {name : String}
    (hB : IsNarrowBase name) :
    (program key).sourceFunction? name = NarrowRec.program.sourceFunction? name := by
  unfold Generic.Program.sourceFunction?
  simp only [bind, Option.bind]
  cases hsym : (Instance.ofSymbol name).toOption with
  | none => rfl
  | some k =>
    have hBk := hB.ok
    simp only [hsym] at hBk
    have hff : (program key).findFunction? k.name = NarrowRec.program.findFunction? k.name := by
      unfold Generic.Program.findFunction?
      dsimp only [program, functions, NarrowRec.program]
      rw [List.find?_append]
      cases h1 : NarrowRec.functions.find? (·.name == k.name) with
      | some f => rfl
      | none =>
        rw [List.find?_eq_none.mpr]
        · rfl
        · intro f hf heq
          have heq' : f.name = k.name := beq_iff_eq.mp heq
          have hin := List.contains_iff_mem.mp (List.all_eq_true.mp added_in_excluded f hf)
          exact hBk (heq' ▸ hin)
    dsimp only
    rw [hff]

private theorem map_name_ne_fixedHop {name : String} (hB : IsNarrowBase name) :
    name ≠ "FixedHop::key_word" ∧ name ≠ "FixedHop::key_digest_bytes" := by
  have hBk := hB.ok
  constructor <;> intro h <;> subst h
  · have hsym : Instance.ofSymbol "FixedHop::key_word" = .ok ⟨"FixedHop::key_word", []⟩ :=
      Instance.ofSymbol_symbol ⟨"FixedHop::key_word", []⟩ (fun _ => head_ne_of_bytes (by decide +kernel))
    rw [hsym] at hBk
    simp [Except.toOption, fixedHopExcluded] at hBk
  · have hsym : Instance.ofSymbol "FixedHop::key_digest_bytes" =
        .ok ⟨"FixedHop::key_digest_bytes", []⟩ :=
      Instance.ofSymbol_symbol ⟨"FixedHop::key_digest_bytes", []⟩
        (fun _ => head_ne_of_bytes (by decide +kernel))
    rw [hsym] at hBk
    simp [Except.toOption, fixedHopExcluded] at hBk

/-- **One-way sub-world embedding `NarrowFixedHop.W key → NarrowRec.W`** for EVERY `key : ByteArray`
on all 432 base functions and 10 base maps (`IsNarrowBase`), preserving call traces identically. -/
theorem fixedHop_to_narrow_subWorld (key : ByteArray) :
    SubWorld (W key) NarrowRec.W IsNarrowBase := by
  refine ⟨?_, fun _ _ h => h, ?_⟩
  · intro name hB args triple hprep
    simp only [W, NarrowRec.W, NarrowRec.source, Source.world, sourceWorld] at hprep ⊢
    rw [sourceFunction?_fixedHop_eq_narrow key hB] at hprep
    cases hsf : NarrowRec.program.sourceFunction? name with
    | some sf =>
      rw [hsf] at hprep
      exact hprep
    | none =>
      rw [hsf] at hprep
      obtain ⟨h1, h2⟩ := map_name_ne_fixedHop hB
      rwa [lookupMap_of_ne_fixedHop key h1 h2] at hprep
  · intro name hB args types locals expr hprep
    simp only [W] at hprep
    rw [sourceFunction?_fixedHop_eq_narrow key hB] at hprep
    cases hsf : NarrowRec.program.sourceFunction? name with
    | some sf =>
      rw [hsf] at hprep
      dsimp only at hprep
      unfold SourceFunction.prepare at hprep
      split at hprep
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨rfl, -, rfl⟩ := hprep
        simp only [Generic.Program.sourceFunction?, bind, Option.bind] at hsf
        cases hsym : (Instance.ofSymbol name).toOption with
        | none => simp [hsym] at hsf
        | some k =>
          rw [hsym] at hsf
          dsimp only at hsf
          cases hff : NarrowRec.program.findFunction? k.name with
          | none => simp [hff] at hsf
          | some f =>
            rw [hff] at hsf
            dsimp only at hsf
            cases hargs : (arguments f.typeParams k.types).toOption with
            | none => simp [hargs] at hsf
            | some ts =>
              simp only [hargs, pure, Option.some.injEq] at hsf
              have hmem : f ∈ NarrowRec.functions := List.mem_of_find?_eq_some hff
              have hok := List.all_eq_true.mp narrow_all_exprOk_fixedHop f hmem
              have hbody : sf.body = f.body := by rw [← hsf]
              rw [hbody]
              exact subClosed_of_fhExprOk key _ f.body hok
      · cases hprep
    | none =>
      rw [hsf] at hprep
      dsimp only at hprep
      cases hl : lookupMap (coreTables key) name args with
      | error _ => simp [hl, bind, Except.bind] at hprep
      | ok c =>
        simp only [hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨rfl, -, rfl⟩ := hprep
        exact subClosed_constantExpr key c

/-- Transfer any observed derivation of a base callee (`IsNarrowBase`, including
`StarkVerifier::verify_batch_at` and `Blake3::hash`) from `NarrowFixedHop.W key` into `NarrowRec.W`
with identical call trace `cs`. -/
theorem fixedHop_to_narrow_obs (key : ByteArray) {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn (W key) name args h r h' cs) (hB : IsNarrowBase name) :
    ObsFn NarrowRec.W name args h r h' cs :=
  ObsFn.transferSub (fixedHop_to_narrow_subWorld key) ob hB

/-- Transfer any shared callee (`IsNarrowBase` ∧ `IsNarrowShared`) from `NarrowFixedHop.W key`
directly into `MultiStarkSource.Aggregate.W` (with subset call trace `cs' ⊆ cs`). -/
theorem fixedHop_to_aggr_obs (key : ByteArray) {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn (W key) name args h r h' cs)
    (hB : IsNarrowBase name) (hS : IsNarrowShared name) :
    ObsFn MultiStarkSource.Aggregate.W name args h r h'
      (narrowToAggrCalls (fixedHop_to_narrow_obs key ob hB) hS) :=
  narrow_to_aggr_obs (fixedHop_to_narrow_obs key ob hB) hS

/-- Transfer `Blake3::hash` from `NarrowFixedHop.W key` directly into
`MultiStarkSource.Aggregate.W` (closing the `Blake3Narrow` delta via `narrow_blake3_hash_to_aggr`). -/
theorem fixedHop_blake3_hash_to_aggr (key : ByteArray) {inp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn (W key) "Blake3::hash" [inp] h r h' cs) :
    ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [inp] h r h'
      (narrowBlake3HashCalls (fixedHop_to_narrow_obs key ob
        (isNarrowBase_of_contains "Blake3::hash" (by decide +kernel) (by decide +kernel)))) :=
  narrow_blake3_hash_to_aggr (fixedHop_to_narrow_obs key ob
    (isNarrowBase_of_contains "Blake3::hash" (by decide +kernel) (by decide +kernel)))

end NarrowFixedHop

namespace NarrowFixedHopElab
open Lean Elab Command

private def checkFixedHopKey (label : String) (key : ByteArray) : CommandElabM Unit := do
  let prog := MultiStark.StarkShrinkNarrow.FixedHopKey.program key
  let (source, assembledTables) ← ofExcept (MultiStarkSource.Elab.prepareProgram prog
    MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry)
  ofExcept (source.checkEntry MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry)
  let expectedProg := Refine.Outer.NarrowFixedHop.program key
  let expectedCore := Refine.Outer.NarrowFixedHop.coreTables key
  unless source.program.functions == expectedProg.functions do
    let recLen := Refine.Outer.NarrowRec.functions.length
    let got := (source.program.functions.drop recLen).map (·.name)
    let exp := (expectedProg.functions.drop recLen).map (·.name)
    throwError "NarrowFixedHop ({label}): functions differ from prepared FixedHopKey.program (got {got}, expected {exp})"
  unless source.program.enums == expectedProg.enums &&
      source.program.structs == expectedProg.structs &&
      source.program.maps == expectedProg.maps &&
      source.program.aliases == expectedProg.aliases &&
      source.program.consts == expectedProg.consts do
    throwError "NarrowFixedHop ({label}): metadata differs from prepared FixedHopKey.program"
  let genLen := IxVM_A.genericTables.length
  ofExcept (MultiStarkSource.Elab.checkTables
    (source.program.tables.take genLen) (assembledTables.take genLen))
  let expectedFixedGen := Refine.Outer.NarrowFixedHop.fixedHopGenericTables key
  let expectedFixedHeaders := expectedFixedGen.map fun t => { t with rows := [] }
  unless source.program.tables.drop genLen == expectedFixedHeaders do
    throwError "NarrowFixedHop ({label}): FixedHop table headers differ from prepared FixedHopKey.program"
  unless assembledTables.drop genLen == expectedFixedGen do
    throwError "NarrowFixedHop ({label}): FixedHop assembled table rows differ from prepared FixedHopKey.program"
  let fixedCore ← ofExcept ((assembledTables.drop genLen).mapM fun t => do
    let rows ← t.rows.mapM Generic.constantOfSource
    return ({ name := t.name, rowType := t.rowType.toCore, rows } : Aiur.Table MultiStark.F))
  unless fixedCore == Refine.Outer.NarrowFixedHop.fixedHopCoreTables key do
    throwError "NarrowFixedHop ({label}): FixedHop core tables differ from prepared FixedHopKey.program"
  unless source.tables.functions == expectedCore.functions &&
      source.tables.enums == expectedCore.enums &&
      source.tables.maps == expectedCore.maps &&
      source.tables.tables.map (fun t => (t.name, t.rowType)) ==
        expectedCore.tables.map (fun t => (t.name, t.rowType)) do
    throwError "NarrowFixedHop ({label}): static coreTables metadata differs from prepared FixedHopKey.program"

/-- Elaboration-time non-vacuity check verifying that `MultiStarkSource.Elab.prepareProgram`
on the real shipped `MultiStark.StarkShrinkNarrow.FixedHopKey.program` agrees exactly with
`NarrowFixedHop.program key` and `NarrowFixedHop.coreTables key` (checking both `rootEntry`
and `pinnedEntry` on `ByteArray.empty` and on a non-empty padded 5-byte key `#[1, 2, 3, 4, 5]`). -/
elab "#check_narrow_fixed_hop_program" : command => Modules.Frontend.uncounted do
  checkFixedHopKey "empty" ByteArray.empty
  checkFixedHopKey "padded5" (ByteArray.mk #[1, 2, 3, 4, 5])

end NarrowFixedHopElab

#check_narrow_fixed_hop_program

/-! ## Section 3: Refinement of Fixed-Hop Helpers (`key_stream`, `skip_bytes`, `key_digest`,
`CompressWrap::statement_bytes`, and shared `fixedHopVerifyTail`) -/

section FixedHopHelpers

open StarkWire CompressWrapPure RecursionEntryPure Refine.Lenient
open WireBridge (ofBytes byteListLen_ofBytes digest8OfWords packDigest8_blake3Pure_eq)
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStarkRefinement (packDigest8V05 packDigest8V05_inj addressV05_blake3Pure_size)
open MultiStarkSource.Aggregate.Leaf (Stream byteV byteV_ofNat stream_nil_snoc stream_cons_snoc
  u8_fromFields)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open Refine.StarkHash (cvV b3_w4_onto_refines b3_flatten_onto_refines)
open Refine.StarkVerifier (b8_onto_refines)
open Refine.Aggregation (digestWV pack_hash_spec)

/-! ### 3.1 Basic `ObsExpr`/`ObsArgs` inversion helpers in `NarrowFixedHop.W key` -/

private theorem fh_obsFn_function_inv {key : ByteArray} {name : String} {sf : SourceFunction F}
    (hfn : (NarrowFixedHop.program key).sourceFunction? name = some sf)
    (free : ControlLower.hasControl sf.body = false)
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)}
    (h : ObsFn (NarrowFixedHop.W key) name args before result after calls) :
    ObsExpr (NarrowFixedHop.W key) sf.types ((sf.params.map Prod.fst).zip args) sf.body
      before result after calls := by
  have hprep : ∀ {t l b}, (NarrowFixedHop.W key).prepare name args = .ok (t, l, b) →
      t = sf.types ∧ l = (sf.params.map Prod.fst).zip args ∧ b = sf.body := by
    intro t l b hp
    simp only [NarrowFixedHop.W, hfn, SourceFunction.prepare] at hp
    split at hp
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
      exact ⟨hp.1.symm, hp.2.1.symm, hp.2.2.symm⟩
    · cases hp
  cases h with
  | intro prepared body =>
    obtain ⟨rfl, rfl, rfl⟩ := hprep prepared
    exact body
  | returned prepared body =>
    obtain ⟨-, -, rfl⟩ := hprep prepared
    exact (body.hasControl free).elim

private theorem fh_transfer_aggr (key : ByteArray) {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn (NarrowFixedHop.W key) name args h r h' cs)
    (hneF : NarrowFixedHop.fixedHopExcluded.contains name = false := by decide +kernel)
    (hneN : NarrowRecElab.narrowExcluded.contains name = false := by decide +kernel)
    (hh : name.toByteArray.data.toList.head? ≠ some 36 := by decide +kernel) :
    ObsFn MultiStarkSource.Aggregate.W name args h r h'
      (narrowToAggrCalls
        (NarrowFixedHop.fixedHop_to_narrow_obs key ob
          (NarrowFixedHop.isNarrowBase_of_contains name hneF hh))
        (isNarrowShared_of_contains name hneN hh)) :=
  NarrowFixedHop.fixedHop_to_aggr_obs key ob
    (NarrowFixedHop.isNarrowBase_of_contains name hneF hh)
    (isNarrowShared_of_contains name hneN hh)

private theorem fh_obsArgs_cons_lit {key : ByteArray} {locals : Environment F Nat} {x : F}
    {es : List (Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F} {cs : List (Call F)}
    (a : ObsArgs (NarrowFixedHop.W key) [] locals (.literal x :: es) h vs h' cs) :
    ∃ vs', vs = .field x :: vs' ∧ ObsArgs (NarrowFixedHop.W key) [] locals es h vs' h' cs := by
  obtain ⟨_, vs', _, _, _, rfl, dl, a', rfl⟩ := a.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dl.literal_inv
  exact ⟨vs', rfl, a'⟩

private theorem fh_obsArgs_cons_var {key : ByteArray} {locals : Environment F Nat} {x : String}
    {v : SourceValue F} {es : List (Generic.Expr F)} {vs : List (SourceValue F)}
    {h h' : Heap F} {cs : List (Call F)}
    (a : ObsArgs (NarrowFixedHop.W key) [] locals (.var x :: es) h vs h' cs)
    (hx : locals.find? (·.1 == x) = some (x, v)) :
    ∃ vs', vs = v :: vs' ∧ ObsArgs (NarrowFixedHop.W key) [] locals es h vs' h' cs := by
  obtain ⟨_, vs', _, _, _, rfl, dv, a', rfl⟩ := a.cons_inv
  obtain ⟨lv, rfl, rfl⟩ := dv.var_inv
  rw [hx] at lv
  obtain ⟨rfl⟩ := Option.some.inj (congrArg (Option.map Prod.snd) lv)
  exact ⟨vs', rfl, a'⟩

private theorem fh_obsArgs_cons_index_var {key : ByteArray} {locals : Environment F Nat}
    {x : String} {xs : List (SourceValue F)} {i : Nat} {v : SourceValue F}
    {es : List (Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F} {cs : List (Call F)}
    (a : ObsArgs (NarrowFixedHop.W key) [] locals (.index (.var x) i :: es) h vs h' cs)
    (hx : locals.find? (·.1 == x) = some (x, .tuple xs))
    (hi : xs[i]? = some v) :
    ∃ vs', vs = v :: vs' ∧ ObsArgs (NarrowFixedHop.W key) [] locals es h vs' h' cs := by
  obtain ⟨_, vs', _, _, _, rfl, di, a', rfl⟩ := a.cons_inv
  obtain ⟨_, dv, hp⟩ := di.index_inv
  obtain ⟨lv, rfl, rfl⟩ := dv.var_inv
  rw [hx] at lv
  obtain ⟨rfl⟩ := Option.some.inj (congrArg (Option.map Prod.snd) lv)
  simp only [projectValue, hi, pure, Except.pure, Except.ok.injEq] at hp
  subst hp
  exact ⟨vs', rfl, a'⟩

private theorem fh_constant_u8_byte (key : ByteArray) (name : String) (b : Nat)
    (hrec : Consts.lookup MultiStarkSource.Recursion.consts name = .ok (.literal (b : F))) :
    (NarrowFixedHop.W key).constant name .field = .ok (.literal (b : F)) := by
  have hfind : Consts.lookup (NarrowFixedHop.program key).consts name = .ok (.literal (b : F)) := by
    unfold Consts.lookup at hrec ⊢
    dsimp only [NarrowFixedHop.program]
    rw [List.find?_append]
    cases hf : MultiStarkSource.Recursion.consts.find? (·.name == name) with
    | none => simp [hf] at hrec
    | some c =>
      rw [hf] at hrec
      exact hrec
  unfold NarrowFixedHop.W
  dsimp only
  have helab : elaborateConst (NarrowFixedHop.program key) name .field = .ok (.literal (b : F)) := by
    unfold elaborateConst
    rw [hfind]
    with_unfolding_all rfl
  simp only [helab, Except.mapError]

private theorem fh_obsArgs_cons_global_byte {key : ByteArray} {locals : Environment F Nat}
    {name : String} {b : Nat} {es : List (Generic.Expr F)} {vs : List (SourceValue F)}
    {h h' : Heap F} {cs : List (Call F)}
    (a : ObsArgs (NarrowFixedHop.W key) [] locals (.global name (some .field) :: es) h vs h' cs)
    (hrec : Consts.lookup MultiStarkSource.Recursion.consts name = .ok (.literal (b : F)) := by
      simp only [Nat.cast_ofNat, Nat.cast_zero]; rfl) :
    ∃ vs', vs = .field (b : F) :: vs' ∧
      ObsArgs (NarrowFixedHop.W key) [] locals es h vs' h' cs := by
  obtain ⟨_, vs', _, _, _, rfl, dg, a', rfl⟩ := a.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dg.global_literal_inv
    (by simpa [Generic.Ty.subst] using fh_constant_u8_byte key name b hrec)
  exact ⟨vs', rfl, a'⟩

private theorem fh_matchPattern_pair_bind_inv {key : ByteArray} {h : Heap F} {n1 n2 : String}
    {v : SourceValue F} {bs : Environment F Nat}
    (mt : (NarrowFixedHop.W key).matchPattern [] h (.tuple [.bind n1, .bind n2]) v = .ok (some bs)) :
    ∃ v1 v2, v = .tuple [v1, v2] ∧ bs = [(n1, v1), (n2, v2)] := by
  obtain ⟨vs, hv, hlen, ml⟩ := matchPattern_tuple_inv mt
  rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml
  exact ⟨v1, v2, hv, ml.symm⟩

private theorem fh_hint_pair_fields {enums} {c : Aiur.Constant F}
    (ht : hasType enums (.tuple [.field, .field]) c = true) :
    ∃ x1 x2 : F, (c.toValue : SourceValue F) = .tuple [.field x1, .field x2] := by
  have hty : c.type = .tuple [.field, .field] := by
    simp only [hasType, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1
  cases c with
  | field _ => simp [Value.type] at hty
  | ptr _ a => exact Empty.elim a
  | construct _ _ _ => simp [Value.type] at hty
  | tuple xs =>
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> simp [Value.type] at hty
    cases x with
    | field a =>
      cases y with
      | field b => exact ⟨a, b, by simp [Constant.toValue, Value.mapAddress]⟩
      | ptr _ e => exact Empty.elim e
      | tuple _ => simp [Value.type] at hty
      | construct _ _ _ => simp [Value.type] at hty
    | ptr _ e => exact Empty.elim e
    | tuple _ => simp [Value.type] at hty
    | construct _ _ _ => simp [Value.type] at hty

private theorem fh_let_hint_pair_inv {key : ByteArray} {locals : Environment F Nat}
    {n1 n2 ch : String} {k0 k1 : F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr (NarrowFixedHop.W key) [] locals
      (.letValue (.tuple [.bind n1, .bind n2])
        (.hint (.tuple [.field, .field]) (.tuple [.literal k0, .literal k1]) ch)
        rest) h r h' cs) :
    ∃ (x1 x2 : F),
      ObsExpr (NarrowFixedHop.W key) [] ((n1, .field x1) :: (n2, .field x2) :: locals) rest h r h' cs := by
  obtain ⟨_, _, _, _, _, dh, mt, drest, hc⟩ := d.letValue_inv
  obtain ⟨_, c, dk, ht, rfl⟩ := dh.hint_inv
  obtain ⟨_, ak, rfl⟩ := dk.tuple_inv
  obtain ⟨_, rfl, ak1⟩ := fh_obsArgs_cons_lit ak
  obtain ⟨_, rfl, ak2⟩ := fh_obsArgs_cons_lit ak1
  obtain ⟨rfl, rfl, rfl⟩ := ak2.nil_inv
  simp only [NarrowFixedHop.W, Generic.Ty.subst, Generic.Ty.toCore, List.map] at ht
  obtain ⟨x1, x2, hcv⟩ := fh_hint_pair_fields ht
  rw [hcv] at mt
  obtain ⟨_, _, hvs, rfl⟩ := fh_matchPattern_pair_bind_inv mt
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvs
  obtain ⟨rfl, rfl⟩ := hvs
  subst hc
  exact ⟨x1, x2, drest⟩

private theorem fh_let_read_byte_stream_inv {key : ByteArray} {locals : Environment F Nat}
    {outName idxName lenName : String} {tag xidx xlen : F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr (NarrowFixedHop.W key) [] locals
      (.letValue (.bind outName)
        (.call "StarkIO::read_byte_stream" (some []) [.literal tag, .var idxName, .var lenName])
        rest) h r h' cs)
    (hIdx : locals.find? (·.1 == idxName) = some (idxName, .field xidx))
    (hLen : locals.find? (·.1 == lenName) = some (lenName, .field xlen)) :
    ∃ (bytes : SourceValue F) (m : Heap F) (cs1 cs2 : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field tag, .field xidx, .field xlen] h bytes m cs1 ∧
      ObsExpr (NarrowFixedHop.W key) [] ((outName, bytes) :: locals) rest m r h' cs2 ∧
      cs1 ⊆ cs ∧ cs2 ⊆ cs := by
  obtain ⟨bytes, m, _, _, cs2, dc, mt, drest, hc⟩ := d.letValue_inv
  obtain ⟨_, _, _, cs1, ac, ev, hca⟩ := dc.call_inv
  obtain ⟨_, rfl, aa1⟩ := fh_obsArgs_cons_lit ac
  obtain ⟨_, rfl, aa2⟩ := fh_obsArgs_cons_var aa1 hIdx
  obtain ⟨_, rfl, aa3⟩ := fh_obsArgs_cons_var aa2 hLen
  obtain ⟨rfl, rfl, rfl⟩ := aa3.nil_inv
  rw [instanceName_plain_some] at ev
  have hmt := matchPattern_bind_inv mt
  subst hmt
  exact ⟨bytes, m, _, cs2, fh_transfer_aggr key ev, drest,
    fun c hc' => by simp [hc, hca, narrow_to_aggr_obs_subset _ _ hc'], fun c hc' => by simp [hc, hc']⟩

private theorem fh_digest8OfWords_of_digestWV_eq {a : Digest8} {w : Digest32Words}
    (h : IxVM.Refinement.digest8Value a = digestWV w) :
    digest8OfWords w = a := by
  simp only [IxVM.Refinement.digest8Value, digestWV, Refine.natV, List.ofFn_succ,
    List.ofFn_zero, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  funext i
  fin_cases i
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h0.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h1.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h2.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h3.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h4.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h5.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h6.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h7.symm

private theorem fh_repBytes_nil_of_load_nil {h : Heap F} {bs : ByteList} {v : SourceValue F}
    (hb : Refine.RepBytes h bs v)
    (ld : loadValue h v = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" [])) :
    bs = .nil := by
  obtain ⟨l, rfl, hstr⟩ := hb
  cases hstr with
  | nil _ => rfl
  | cons cell _ _ => simp [loadValue, cell] at ld

private theorem fh_digest8_eq_zero_of_repeat {a : Digest8}
    (h : IxVM.Refinement.digest8Value a = .tuple (List.replicate 8 (.field 0))) :
    a = fun _ => 0 := by
  simp only [IxVM.Refinement.digest8Value, List.ofFn_succ, List.ofFn_zero, List.replicate,
    Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  funext i
  fin_cases i <;> assumption

/-! ### 3.2 Fixed-table map call inversions (`FixedHop::key_word`, `FixedHop::key_digest_bytes`) -/

private theorem constantExpr_hasControl :
    ∀ c : Aiur.Constant F, ControlLower.hasControl (constantExpr c) = false
  | .field _ => by simp [constantExpr, ControlLower.hasControl]
  | .ptr _ a => Empty.elim a
  | .tuple xs => by
    simp only [constantExpr, ControlLower.hasControl, List.any_eq_false, List.mem_map, id_eq]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp [constantExpr_hasControl v]
  | .construct _ _ xs => by
    simp only [constantExpr, ControlLower.hasControl, List.any_eq_false, List.mem_map, id_eq]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp [constantExpr_hasControl v]
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem hv; omega

private theorem fh_obs_constant_inv (world : World F) (value : Aiur.Constant F)
    {types : Types} {locals : Environment F Nat} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)}
    (h : ObsExpr world types locals (constantExpr value) before result after calls) :
    result = value.toValue ∧ after = before := by
  have children (values : List (Aiur.Constant F))
      (smaller : ∀ v ∈ values, sizeOf v < sizeOf value) :
      ∀ {results : List (SourceValue F)} {before after : Heap F} {calls : List (Call F)},
        ObsArgs world types locals (values.map constantExpr) before results after calls →
          results = values.map (Value.mapAddress Empty.elim) ∧ after = before := by
    induction values with
    | nil => intro _ _ _ _ h; obtain ⟨rfl, rfl, _⟩ := h.nil_inv; exact ⟨rfl, rfl⟩
    | cons v vs ih =>
      intro _ _ _ _ h
      rw [List.map_cons] at h
      obtain ⟨_, _, _, _, _, rfl, head, tail, _⟩ := h.cons_inv
      obtain ⟨rfl, rfl⟩ := fh_obs_constant_inv world v head
      obtain ⟨rfl, rfl⟩ := ih (fun x hx => smaller x (by simp [hx])) tail
      exact ⟨rfl, rfl⟩
  cases value with
  | field x =>
    simp only [constantExpr] at h
    obtain ⟨rfl, rfl, _⟩ := h.literal_inv
    exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl⟩
  | ptr _ a => exact Empty.elim a
  | tuple values =>
    simp only [constantExpr] at h
    obtain ⟨results, items, rfl⟩ := h.tuple_inv
    obtain ⟨rfl, rfl⟩ := children values
      (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega) items
    exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl⟩
  | construct name ctor values =>
    simp only [constantExpr] at h
    cases h with
    | construct items =>
      obtain ⟨rfl, rfl⟩ := children values
        (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega) items
      exact ⟨by simp [Constant.toValue, Value.mapAddress, instanceName, Generic.Instance.symbol], rfl⟩
termination_by sizeOf value
decreasing_by exact smaller _ (by simp)

private theorem fh_obsFn_map_inv {key : ByteArray} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hfn : (NarrowFixedHop.program key).sourceFunction? name = none)
    (ob : ObsFn (NarrowFixedHop.W key) name args h r h' cs) :
    ∃ row : Aiur.Constant F,
      lookupMap (NarrowFixedHop.coreTables key) name args = .ok row ∧
      r = row.toValue ∧ h' = h := by
  cases ob with
  | intro hprep d =>
    simp only [NarrowFixedHop.W, hfn, bind, Except.bind, pure, Except.pure] at hprep
    cases hl : lookupMap (NarrowFixedHop.coreTables key) name args with
    | error _ => simp [hl] at hprep
    | ok row =>
      simp only [hl, Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      obtain ⟨rfl, rfl⟩ := fh_obs_constant_inv (NarrowFixedHop.W key) row d
      exact ⟨row, rfl, rfl, rfl⟩
  | returned hprep d =>
    simp only [NarrowFixedHop.W, hfn, bind, Except.bind, pure, Except.pure] at hprep
    cases hl : lookupMap (NarrowFixedHop.coreTables key) name args with
    | error _ => simp [hl] at hprep
    | ok row =>
      simp only [hl, Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      exact (d.hasControl (constantExpr_hasControl row)).elim

private theorem constant_toValue_field (x : F) :
    Constant.toValue (Value.field x : Aiur.Constant F) = (.field x : SourceValue F) := by
  simp [Constant.toValue, Value.mapAddress]

private theorem constant_toValue_tuple (xs : List (Aiur.Constant F)) :
    Constant.toValue (Value.tuple xs : Aiur.Constant F) =
      (Value.tuple (xs.map Constant.toValue) : SourceValue F) := by
  simp [Constant.toValue, Value.mapAddress]

/-- **`FixedHop::key_word(i)`** returns the exact 4 bytes of word `i` of `padded key` and leaves
the heap unchanged (for any `key.size < 2 ^ 64` and `i < words key`). -/
theorem fixedHop_key_word_spec {key : ByteArray} (hsz : key.size < 2 ^ 64) {i : Nat}
    (hi : i < NarrowFixedHop.words key) {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn (NarrowFixedHop.W key) "FixedHop::key_word" [.field (i : F)] h r h' cs) :
    h' = h ∧
      r = .tuple [
        byteV ((NarrowFixedHop.padded key).get! (4 * i)),
        byteV ((NarrowFixedHop.padded key).get! (4 * i + 1)),
        byteV ((NarrowFixedHop.padded key).get! (4 * i + 2)),
        byteV ((NarrowFixedHop.padded key).get! (4 * i + 3))] := by
  obtain ⟨row, hlook, rfl, rfl⟩ :=
    fh_obsFn_map_inv (NarrowFixedHop.key_word_sourceFunction?_none key) ob
  obtain ⟨map, k, hfind, -, -, hconst, hmem, -⟩ := Aiur.lookupMap_spec hlook
  rw [NarrowFixedHop.findMap?_key_word key] at hfind
  cases hfind
  rw [NarrowFixedHop.mapRows_key_word key] at hmem
  have hk : k = .tuple [.field (i : F)] := by
    have h' : (Constant.toValue (Value.tuple [Value.field (i : F)] : Aiur.Constant F) : SourceValue F).toConstant? =
        some (.tuple [.field (i : F)]) := Aiur.Constant.toConstant_toValue _
    simp only [constant_toValue_tuple, constant_toValue_field, List.map] at h'
    rw [h'] at hconst
    exact (Option.some.inj hconst).symm
  subst hk
  have hzip : (NarrowFixedHop.keyInputsRows key).zip (NarrowFixedHop.keyValuesRows key) =
      (List.range (NarrowFixedHop.words key)).map (fun (idx : Nat) =>
        (Value.tuple [.field (idx : F)],
         Value.tuple ((List.range 4).map fun j =>
           .field (((NarrowFixedHop.padded key).get! (4 * idx + j)).toNat : F)))) := by
    unfold NarrowFixedHop.keyInputsRows NarrowFixedHop.keyValuesRows
    generalize List.range (NarrowFixedHop.words key) = l
    induction l with
    | nil => rfl
    | cons x xs ih => exact congrArg (_ :: ·) ih
  rw [hzip, List.mem_map] at hmem
  obtain ⟨idx, hidxMem, hpair⟩ := hmem
  have hidxW : idx < NarrowFixedHop.words key := List.mem_range.mp hidxMem
  simp only [Prod.mk.injEq, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at hpair
  obtain ⟨hidxEq, rfl⟩ := hpair
  have hmod := NarrowFixedHop.words_lt_modulus hsz
  have heqIdx : idx = i :=
    Refine.natCast_inj (by unfold Refine.Canon; omega) (by unfold Refine.Canon; omega) hidxEq
  subst heqIdx
  refine ⟨rfl, ?_⟩
  simp [constant_toValue_tuple, constant_toValue_field, List.range_succ, byteV]

/-- **`FixedHop::key_digest_bytes()`** returns the exact 32 bytes of `keyDigestBytes key`
(`(Blake3.Pure.hash key).val`) and leaves the heap unchanged. -/
theorem fixedHop_key_digest_bytes_spec (key : ByteArray) {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (ob : ObsFn (NarrowFixedHop.W key) "FixedHop::key_digest_bytes" [] h r h' cs) :
    h' = h ∧ r = .tuple ((NarrowFixedHop.keyDigestBytes key).data.toList.map byteV) := by
  obtain ⟨row, hlook, rfl, rfl⟩ :=
    fh_obsFn_map_inv (NarrowFixedHop.key_digest_bytes_sourceFunction?_none key) ob
  obtain ⟨map, k, hfind, -, -, -, hmem, -⟩ := Aiur.lookupMap_spec hlook
  rw [NarrowFixedHop.findMap?_key_digest_bytes key] at hfind
  cases hfind
  rw [NarrowFixedHop.mapRows_key_digest_bytes key] at hmem
  simp only [List.mem_singleton, Prod.mk.injEq] at hmem
  obtain ⟨-, rfl⟩ := hmem
  refine ⟨rfl, ?_⟩
  simp [NarrowFixedHop.keyDigestOutputRow, constant_toValue_tuple, constant_toValue_field,
    List.map_map, Function.comp, byteV]

/-! ### 3.3 `UInt32::from_fields` identity spec via `IxVM_A.source.world` -/

private def u32FromFieldsNames : List String :=
  multistark_closure% "UInt32::from_fields"

private theorem u32FromFields_agree :
    MultiStarkSource.Transfer.Agree MultiStarkSource.Aggregate.W IxVM_A.source.world
      (· ∈ u32FromFieldsNames) :=
  MultiStarkSource.Transfer.agree_of_sourceAgree (fuel := 2) (by decide +kernel) rfl

private theorem u32_from_fields_id_ixvm {v0 v1 v2 v3 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn IxVM_A.source.world "UInt32::from_fields" [.tuple [v0, v1, v2, v3]] h r h') :
    h' = h ∧ r = .tuple [v0, v1, v2, v3] := by
  have body := ev.function_inv IxVM_A.UInt32.from_fields.lookup
    (by simp [IxVM_A.UInt32.from_fields, ControlLower.hasControl])
  simp only [IxVM_A.UInt32.from_fields, List.map, List.zip] at body
  obtain ⟨_, _, _, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨_, _, args8, callee9⟩ := d3.call_inv
  obtain ⟨_, _, _, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨_, d15, hp0⟩ := d13.index_inv
  obtain ⟨l15, rfl⟩ := d15.var_inv
  simp at l15
  subst l15
  simp only [projectValue, List.getElem?_cons_zero, pure, Except.pure, Except.ok.injEq] at hp0
  subst hp0
  obtain ⟨_, _, _, rfl, d19, args20⟩ := args14.cons_inv
  obtain ⟨_, d21, hp1⟩ := d19.index_inv
  obtain ⟨l21, rfl⟩ := d21.var_inv
  simp at l21
  subst l21
  simp only [projectValue, List.getElem?_cons_succ, List.getElem?_cons_zero, pure, Except.pure,
    Except.ok.injEq] at hp1
  subst hp1
  obtain ⟨rfl, rfl⟩ := args20.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨rfl, rfl, -, -, -, -, -, -⟩ := IxVM.Refinement.Deserialize.u8FromFields_eval_inv callee9
  obtain ⟨ys22, hp23, hl24, ml25⟩ := matchPattern_tuple_inv mt4
  rcases ys22 with _ | ⟨y26, _ | ⟨y27, _ | ⟨_, _⟩⟩⟩ <;> simp at hl24
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp23
  rcases hp23 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml25
  subst ml25
  obtain ⟨_, _, _, d31, mt32, d33⟩ := d5.letValue_inv
  obtain ⟨_, _, args36, callee37⟩ := d31.call_inv
  obtain ⟨_, _, _, rfl, d41, args42⟩ := args36.cons_inv
  obtain ⟨_, d43, hp2⟩ := d41.index_inv
  obtain ⟨l43, rfl⟩ := d43.var_inv
  simp at l43
  subst l43
  simp only [projectValue, List.getElem?_cons_succ, List.getElem?_cons_zero, pure, Except.pure,
    Except.ok.injEq] at hp2
  subst hp2
  obtain ⟨_, _, _, rfl, d47, args48⟩ := args42.cons_inv
  obtain ⟨_, d49, hp3⟩ := d47.index_inv
  obtain ⟨l49, rfl⟩ := d49.var_inv
  simp at l49
  subst l49
  simp only [projectValue, List.getElem?_cons_succ, List.getElem?_cons_zero, pure, Except.pure,
    Except.ok.injEq] at hp3
  subst hp3
  obtain ⟨rfl, rfl⟩ := args48.nil_inv
  rw [instanceName_plain_some] at callee37
  obtain ⟨rfl, rfl, -, -, -, -, -, -⟩ := IxVM.Refinement.Deserialize.u8FromFields_eval_inv callee37
  obtain ⟨ys50, hp51, hl52, ml53⟩ := matchPattern_tuple_inv mt32
  rcases ys50 with _ | ⟨y54, _ | ⟨y55, _ | ⟨_, _⟩⟩⟩ <;> simp at hl52
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hp51
  rcases hp51 with ⟨rfl, rfl⟩
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml53
  subst ml53
  obtain ⟨_, aOut, rfl⟩ := d33.array_inv
  obtain ⟨_, _, _, rfl, db0, aOut1⟩ := aOut.cons_inv
  obtain ⟨lb0, rfl⟩ := db0.var_inv
  simp at lb0
  obtain ⟨_, _, _, rfl, db1, aOut2⟩ := aOut1.cons_inv
  obtain ⟨lb1, rfl⟩ := db1.var_inv
  simp at lb1
  obtain ⟨_, _, _, rfl, db2, aOut3⟩ := aOut2.cons_inv
  obtain ⟨lb2, rfl⟩ := db2.var_inv
  simp at lb2
  obtain ⟨_, _, _, rfl, db3, aOut4⟩ := aOut3.cons_inv
  obtain ⟨lb3, rfl⟩ := db3.var_inv
  simp at lb3
  obtain ⟨rfl, rfl⟩ := aOut4.nil_inv
  subst lb0 lb1 lb2 lb3
  exact ⟨rfl, rfl⟩

private theorem fh_u32_from_fields_id (key : ByteArray) {v0 v1 v2 v3 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn (NarrowFixedHop.W key) "UInt32::from_fields" [.tuple [v0, v1, v2, v3]] h r h' cs) :
    h' = h ∧ r = .tuple [v0, v1, v2, v3] := by
  have evA : EvalFn MultiStarkSource.Aggregate.W "UInt32::from_fields" [.tuple [v0, v1, v2, v3]] h r h' :=
    (fh_transfer_aggr key ob).erase
  have evI := MultiStarkSource.Transfer.EvalFn.transfer u32FromFields_agree evA (by decide +kernel)
  exact u32_from_fields_id_ixvm evI

/-! ### 3.4 `FixedHop::key_stream`, `FixedHop::skip_bytes`, and `FixedHop::key_digest` -/

private theorem padded_drop_take_step (key : ByteArray) {idx rem : Nat}
    (hbd : idx + (rem + 1) ≤ NarrowFixedHop.words key) :
    ((NarrowFixedHop.padded key).data.toList.drop (4 * idx)).take (4 * (rem + 1)) =
      (NarrowFixedHop.padded key).get! (4 * idx) ::
      (NarrowFixedHop.padded key).get! (4 * idx + 1) ::
      (NarrowFixedHop.padded key).get! (4 * idx + 2) ::
      (NarrowFixedHop.padded key).get! (4 * idx + 3) ::
      ((NarrowFixedHop.padded key).data.toList.drop (4 * (idx + 1))).take (4 * rem) := by
  have hlen : (NarrowFixedHop.padded key).data.toList.length = 4 * NarrowFixedHop.words key := by
    rw [Array.length_toList]
    exact (NarrowFixedHop.padded_size key).trans (NarrowFixedHop.four_mul_words key).symm
  have hget : ∀ k (hk : k < (NarrowFixedHop.padded key).data.toList.length),
      (NarrowFixedHop.padded key).data.toList[k] = (NarrowFixedHop.padded key).get! k := by
    intro k hk
    have hk' : k < (NarrowFixedHop.padded key).data.size := by rwa [Array.length_toList] at hk
    change (NarrowFixedHop.padded key).data[k]'hk' = (NarrowFixedHop.padded key).get! k
    unfold ByteArray.get!
    exact (getElem!_pos (NarrowFixedHop.padded key).data k hk').symm
  have hstep : ∀ (l : List UInt8) (k n : Nat) (hk : k < l.length),
      (l.drop k).take (n + 1) = l[k] :: (l.drop (k + 1)).take n := by
    intro l k n hk
    rw [List.drop_eq_getElem_cons hk, List.take_succ_cons]
  have h0 : 4 * idx < (NarrowFixedHop.padded key).data.toList.length := by omega
  have h1 : 4 * idx + 1 < (NarrowFixedHop.padded key).data.toList.length := by omega
  have h2 : 4 * idx + 2 < (NarrowFixedHop.padded key).data.toList.length := by omega
  have h3 : 4 * idx + 3 < (NarrowFixedHop.padded key).data.toList.length := by omega
  have hrw : 4 * (rem + 1) = 4 * rem + 4 := by omega
  rw [hrw, hstep _ _ _ h0, hstep _ _ _ h1, hstep _ _ _ h2, hstep _ _ _ h3,
    hget _ h0, hget _ h1, hget _ h2, hget _ h3]
  have h4 : 4 * idx + 1 + 1 + 1 + 1 = 4 * (idx + 1) := by omega
  rw [h4]

private theorem fixedHop_key_stream_noControl :
    ControlLower.hasControl NarrowFixedHop.FixedHop.key_stream.body = false := by decide +kernel

/-- **`FixedHop::key_stream(idx, rem)`** allocates a valid byte stream holding bytes
`[4*idx .. 4*(idx+rem))` of `padded key` and extends the heap. -/
theorem fixedHop_key_stream_spec {key : ByteArray} (hsz : key.size < 2 ^ 64) :
    ∀ (rem idx : Nat), idx + rem ≤ NarrowFixedHop.words key →
      ∀ {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)},
      ObsFn (NarrowFixedHop.W key) "FixedHop::key_stream"
        [.field (idx : F), .field (rem : F)] h r h' cs →
      Heap.Extends h h' ∧
        Stream h' (((NarrowFixedHop.padded key).data.toList.drop (4 * idx)).take (4 * rem)) r
  | 0, idx, _, h, h', r, cs, ob => by
    have body := fh_obsFn_function_inv (NarrowFixedHop.key_stream_lookup key)
      fixedHop_key_stream_noControl ob
    simp only [NarrowFixedHop.FixedHop.key_stream, List.map, List.zip] at body
    obtain ⟨_, _, _, _, _, _, dv, hsel, dbr, _⟩ := body.matchValue_inv
    obtain ⟨lv, rfl, rfl⟩ := dv.var_inv
    simp at lv
    subst lv
    rcases selectArm_literal_inv hsel with ⟨_, rfl, rfl⟩ | ⟨hne, _⟩
    · obtain ⟨_, _, dc, rfl, rfl⟩ := dbr.store_inv
      obtain ⟨_, ac, rfl⟩ := dc.construct_inv
      obtain ⟨rfl, rfl, rfl⟩ := ac.nil_inv
      rw [MultiStarkSource.Aggregate.Leaf.node_instance]
      refine ⟨Heap.Extends.snoc _ _, ?_⟩
      simpa using stream_nil_snoc _
    · exact absurd (by simp) hne
  | rem + 1, idx, hbd, h, h', r, cs, ob => by
    have body := fh_obsFn_function_inv (NarrowFixedHop.key_stream_lookup key)
      fixedHop_key_stream_noControl ob
    simp only [NarrowFixedHop.FixedHop.key_stream, List.map, List.zip] at body
    obtain ⟨_, _, _, _, _, _, dv, hsel, dbr, _⟩ := body.matchValue_inv
    obtain ⟨lv, rfl, rfl⟩ := dv.var_inv
    simp at lv
    subst lv
    have hremNe : ((rem : F) + 1) ≠ 0 := by
      intro hz
      have hz' : ((rem + 1 : Nat) : F) = ((0 : Nat) : F) := by push_cast; exact hz
      have hmod := NarrowFixedHop.words_lt_modulus hsz
      have h0 : rem + 1 = 0 :=
        Refine.natCast_inj (by unfold Refine.Canon; omega) (by unfold Refine.Canon; decide) hz'
      omega
    rcases selectArm_literal_inv hsel with ⟨heq0, _, _⟩ | ⟨_, hsel2⟩
    · exact absurd (Value.field.inj heq0) hremNe
    · simp only [SourceSemantics.selectArm, matchPattern_wildcard, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel2
      obtain ⟨rfl, rfl⟩ := hsel2
      -- 1. let w = FixedHop::key_word(index)
      obtain ⟨wV, m1, _, _, _, dw, mtw, d1, _⟩ := dbr.letValue_inv
      obtain ⟨_, _, _, _, aw, evKw, _⟩ := dw.call_inv
      obtain ⟨_, rfl, aw1⟩ := fh_obsArgs_cons_var aw rfl
      obtain ⟨rfl, rfl, rfl⟩ := aw1.nil_inv
      rw [instanceName_plain_some] at evKw
      obtain ⟨rfl, rfl⟩ := fixedHop_key_word_spec hsz (by omega : idx < NarrowFixedHop.words key) evKw
      have hmtw := matchPattern_bind_inv mtw; subst hmtw
      -- 2. let (b0, b1) = UInt8::from_fields(w[0], w[1])
      obtain ⟨_, m2, _, _, _, db01, mtb01, d2, _⟩ := d1.letValue_inv
      obtain ⟨_, _, _, _, ab01, evU01, _⟩ := db01.call_inv
      obtain ⟨_, rfl, ab01a⟩ := fh_obsArgs_cons_index_var ab01 rfl rfl
      obtain ⟨_, rfl, ab01b⟩ := fh_obsArgs_cons_index_var ab01a rfl rfl
      obtain ⟨rfl, rfl, rfl⟩ := ab01b.nil_inv
      rw [instanceName_plain_some] at evU01
      obtain ⟨a0, a1, ha0, ha1, hr01, rfl⟩ := u8_fromFields (fh_transfer_aggr key evU01).erase
      rw [hr01, ← ha0, ← ha1] at mtb01
      obtain ⟨_, _, hvs01, rfl⟩ := fh_matchPattern_pair_bind_inv mtb01
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvs01
      obtain ⟨rfl, rfl⟩ := hvs01
      -- 3. let (b2, b3) = UInt8::from_fields(w[2], w[3])
      obtain ⟨_, m3, _, _, _, db23, mtb23, d3, _⟩ := d2.letValue_inv
      obtain ⟨_, _, _, _, ab23, evU23, _⟩ := db23.call_inv
      obtain ⟨_, rfl, ab23a⟩ := fh_obsArgs_cons_index_var ab23 rfl rfl
      obtain ⟨_, rfl, ab23b⟩ := fh_obsArgs_cons_index_var ab23a rfl rfl
      obtain ⟨rfl, rfl, rfl⟩ := ab23b.nil_inv
      rw [instanceName_plain_some] at evU23
      obtain ⟨a2, a3, ha2, ha3, hr23, rfl⟩ := u8_fromFields (fh_transfer_aggr key evU23).erase
      rw [hr23, ← ha2, ← ha3] at mtb23
      obtain ⟨_, _, hvs23, rfl⟩ := fh_matchPattern_pair_bind_inv mtb23
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvs23
      obtain ⟨rfl, rfl⟩ := hvs23
      -- 4. let tail = FixedHop::key_stream(index + 1, remaining - 1)
      obtain ⟨tailV, m4, _, _, _, dt, mtt, d4, _⟩ := d3.letValue_inv
      obtain ⟨_, _, _, _, atc, evRec, _⟩ := dt.call_inv
      obtain ⟨_, _, _, _, _, rfl, dadd, atc1, _⟩ := atc.cons_inv
      obtain ⟨_, _, _, _, _, daddL, daddR, hopAdd, _⟩ := dadd.binary_inv
      obtain ⟨lIdx, rfl, rfl⟩ := daddL.var_inv
      simp at lIdx
      subst lIdx
      obtain ⟨rfl, rfl, rfl⟩ := daddR.literal_inv
      simp only [evalBinOp, Except.ok.injEq] at hopAdd
      subst hopAdd
      obtain ⟨_, _, _, _, _, rfl, dsub, atc2, _⟩ := atc1.cons_inv
      obtain ⟨_, _, _, _, _, dsubL, dsubR, hopSub, _⟩ := dsub.binary_inv
      obtain ⟨lRem, rfl, rfl⟩ := dsubL.var_inv
      simp at lRem
      subst lRem
      obtain ⟨rfl, rfl, rfl⟩ := dsubR.literal_inv
      simp only [evalBinOp, Except.ok.injEq] at hopSub
      subst hopSub
      obtain ⟨rfl, rfl, rfl⟩ := atc2.nil_inv
      rw [instanceName_plain_some] at evRec
      have hidxCast : (idx : F) + 1 = ((idx + 1 : Nat) : F) := by push_cast; ring
      have hremCast : ((rem : F) + 1) - 1 = (rem : F) := by ring
      rw [hidxCast, hremCast] at evRec
      obtain ⟨extRec, hTail⟩ :=
        fixedHop_key_stream_spec hsz rem (idx + 1) (by omega) evRec
      have hmtt := matchPattern_bind_inv mtt; subst hmtt
      -- 5. Four nested `Cons` stores
      obtain ⟨_, _, dCons0, rfl, rfl⟩ := d4.store_inv
      obtain ⟨_, aCons0, rfl⟩ := dCons0.construct_inv
      obtain ⟨_, rfl, aCons0a⟩ := fh_obsArgs_cons_var aCons0 rfl
      obtain ⟨_, _, _, _, _, rfl, dSt1, aCons0b, _⟩ := aCons0a.cons_inv
      obtain ⟨rfl, rfl, rfl⟩ := aCons0b.nil_inv
      obtain ⟨_, _, dCons1, rfl, rfl⟩ := dSt1.store_inv
      obtain ⟨_, aCons1, rfl⟩ := dCons1.construct_inv
      obtain ⟨_, rfl, aCons1a⟩ := fh_obsArgs_cons_var aCons1 rfl
      obtain ⟨_, _, _, _, _, rfl, dSt2, aCons1b, _⟩ := aCons1a.cons_inv
      obtain ⟨rfl, rfl, rfl⟩ := aCons1b.nil_inv
      obtain ⟨_, _, dCons2, rfl, rfl⟩ := dSt2.store_inv
      obtain ⟨_, aCons2, rfl⟩ := dCons2.construct_inv
      obtain ⟨_, rfl, aCons2a⟩ := fh_obsArgs_cons_var aCons2 rfl
      obtain ⟨_, _, _, _, _, rfl, dSt3, aCons2b, _⟩ := aCons2a.cons_inv
      obtain ⟨rfl, rfl, rfl⟩ := aCons2b.nil_inv
      obtain ⟨_, _, dCons3, rfl, rfl⟩ := dSt3.store_inv
      obtain ⟨_, aCons3, rfl⟩ := dCons3.construct_inv
      obtain ⟨_, rfl, aCons3a⟩ := fh_obsArgs_cons_var aCons3 rfl
      obtain ⟨_, rfl, aCons3b⟩ := fh_obsArgs_cons_var aCons3a rfl
      obtain ⟨rfl, rfl, rfl⟩ := aCons3b.nil_inv
      rw [MultiStarkSource.Aggregate.Leaf.node_instance]
      refine ⟨extRec.trans ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
        ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)))), ?_⟩
      rw [padded_drop_take_step key hbd]
      simp only [Value.type]
      exact stream_cons_snoc (stream_cons_snoc (stream_cons_snoc (stream_cons_snoc hTail)))

private theorem fixedHop_skip_bytes_noControl :
    ControlLower.hasControl NarrowFixedHop.FixedHop.skip_bytes.body = false := by decide +kernel

/-- **`FixedHop::skip_bytes(stream, k)`** drops exactly `k` leading zero-pad bytes from a byte
stream without modifying the heap (for any `k < Refine.p`), enforcing strictly that every skipped
pad byte is `0`. -/
theorem fixedHop_skip_bytes_spec (key : ByteArray) :
    ∀ (k : Nat), k < Refine.p →
      ∀ {l : List UInt8} {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      Stream h l s →
      ObsFn (NarrowFixedHop.W key) "FixedHop::skip_bytes" [s, .field (k : F)] h r h' cs →
      h' = h ∧ k ≤ l.length ∧ (∀ b ∈ l.take k, b = 0) ∧ Stream h (l.drop k) r
  | 0, _, l, s, r, h, h', cs, hs, ob => by
    have body := fh_obsFn_function_inv (NarrowFixedHop.skip_bytes_lookup key)
      fixedHop_skip_bytes_noControl ob
    simp only [NarrowFixedHop.FixedHop.skip_bytes, List.map, List.zip] at body
    obtain ⟨_, _, _, _, _, _, dv, hsel, dbr, _⟩ := body.matchValue_inv
    obtain ⟨lv, rfl, rfl⟩ := dv.var_inv
    simp at lv
    subst lv
    rcases selectArm_literal_inv hsel with ⟨_, rfl, rfl⟩ | ⟨hne, _⟩
    · obtain ⟨ls, rfl, rfl⟩ := dbr.var_inv
      simp at ls
      subst ls
      exact ⟨rfl, Nat.zero_le _, by simp, by simpa using hs⟩
    · exact absurd (by simp) hne
  | k + 1, hk, l, s, r, h, h', cs, hs, ob => by
    have body := fh_obsFn_function_inv (NarrowFixedHop.skip_bytes_lookup key)
      fixedHop_skip_bytes_noControl ob
    simp only [NarrowFixedHop.FixedHop.skip_bytes, List.map, List.zip] at body
    obtain ⟨_, _, _, _, _, _, dv, hsel, dbr, _⟩ := body.matchValue_inv
    obtain ⟨lv, rfl, rfl⟩ := dv.var_inv
    simp at lv
    subst lv
    have hkNe : ((k : F) + 1) ≠ 0 := by
      intro hz
      have hz' : ((k + 1 : Nat) : F) = ((0 : Nat) : F) := by push_cast; exact hz
      have h0 : k + 1 = 0 :=
        Refine.natCast_inj (by unfold Refine.Canon; omega) (by unfold Refine.Canon; decide) hz'
      omega
    rcases selectArm_literal_inv hsel with ⟨heq0, _, _⟩ | ⟨_, hsel2⟩
    · exact absurd (Value.field.inj heq0) hkNe
    · simp only [SourceSemantics.selectArm, matchPattern_wildcard, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel2
      obtain ⟨rfl, rfl⟩ := hsel2
      obtain ⟨_, _, _, _, _, dl, mt, dpad, _⟩ := dbr.letValue_inv
      obtain ⟨_, dvs, hld⟩ := dl.load_inv
      obtain ⟨lvs, rfl, rfl⟩ := dvs.var_inv
      simp at lvs
      subst lvs
      obtain ⟨vs2, hv2, hlen2, ml2⟩ := matchPattern_construct_inv mt
      rcases vs2 with _ | ⟨vByte, _ | ⟨vRest, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen2
      rw [constructorName_named, MultiStarkSource.Aggregate.Leaf.node_instance] at hv2
      subst hv2
      simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml2
      subst ml2
      cases l with
      | nil =>
        cases hs with
        | nil hcell => simp [loadValue, hcell] at hld
      | cons bHead lTail =>
        cases hs with
        | cons hcell hhead htail =>
          simp only [loadValue, hcell, bind, Except.bind] at hld
          split at hld
          · cases hld
          · simp only [pure, Except.pure, Except.ok.injEq, Value.construct.injEq, List.cons.injEq,
              true_and, and_true] at hld
            obtain ⟨rfl, rfl⟩ := hld
            obtain ⟨_, _, _, _, _, dPad, mtPad, drec, _⟩ := dpad.letValue_inv
            obtain ⟨_, aPad, apPad⟩ := dPad.builtin_inv
            obtain ⟨_, _, _, _, _, rfl, dToF, aPad1, _⟩ := aPad.cons_inv
            obtain ⟨_, _, _, _, aToF, evToF, _⟩ := dToF.call_inv
            obtain ⟨_, rfl, aToF1⟩ := fh_obsArgs_cons_var aToF rfl
            obtain ⟨rfl, rfl, rfl⟩ := aToF1.nil_inv
            obtain ⟨_, rfl, aPad2⟩ := fh_obsArgs_cons_lit aPad1
            obtain ⟨rfl, rfl, rfl⟩ := aPad2.nil_inv
            obtain ⟨hPadEq, rfl⟩ := Builtin.assertEq_inv apPad
            rw [instanceName_plain_some] at evToF
            obtain ⟨rfl, rfl⟩ := Refine.StarkVerifier.u8_to_field (fh_transfer_aggr key evToF).erase
            have hmtPad := matchPattern_wildcard_inv mtPad; subst hmtPad
            have hb0 : bHead = 0 := by
              have hNat : bHead.toNat = 0 :=
                Refine.natCast_inj
                  (by
                    unfold Refine.Canon
                    have hlt : bHead.toNat < 256 := bHead.toNat_lt
                    have hmod : Refine.p = 18446744069414584321 := rfl
                    omega)
                  (by unfold Refine.Canon; decide)
                  (Value.field.inj (hhead.symm.trans hPadEq))
              exact UInt8.toNat_inj.mp (by simpa using hNat)
            obtain ⟨_, _, _, _, arec, evRec, _⟩ := drec.call_inv
            obtain ⟨_, rfl, arec1⟩ := fh_obsArgs_cons_var arec rfl
            obtain ⟨_, _, _, _, _, rfl, dsub, arec2, _⟩ := arec1.cons_inv
            obtain ⟨_, _, _, _, _, dsubL, dsubR, hopSub, _⟩ := dsub.binary_inv
            obtain ⟨lCnt, rfl, rfl⟩ := dsubL.var_inv
            simp at lCnt
            subst lCnt
            obtain ⟨rfl, rfl, rfl⟩ := dsubR.literal_inv
            simp only [evalBinOp, Except.ok.injEq] at hopSub
            subst hopSub
            obtain ⟨rfl, rfl, rfl⟩ := arec2.nil_inv
            rw [instanceName_plain_some] at evRec
            have hkCast : ((k : F) + 1) - 1 = (k : F) := by ring
            rw [hkCast] at evRec
            obtain ⟨rfl, hle, hzeros, hst⟩ := fixedHop_skip_bytes_spec key k (by omega) htail evRec
            refine ⟨rfl, Nat.succ_le_succ hle, ?_, by simpa using hst⟩
            intro b hb
            simp only [List.take_succ_cons, List.mem_cons] at hb
            rcases hb with rfl | hb'
            · exact hb0
            · exact hzeros b hb'

/-- **Combined fixed-table key stream recovery (`Stream`)**:
`FixedHop::skip_bytes(FixedHop::key_stream(0, KEY_WORDS), KEY_OFFSET)` yields an exact
`Stream m2 key.data.toList s2` for any `key.size < 2 ^ 64`. -/
theorem fixedHop_key_bytes_stream_spec {key : ByteArray} (hsz : key.size < 2 ^ 64)
    {s1 s2 : SourceValue F} {h m1 m2 : Heap F} {cs1 cs2 : List (Call F)}
    (obStream : ObsFn (NarrowFixedHop.W key) "FixedHop::key_stream"
      [.field 0, .field (NarrowFixedHop.words key : F)] h s1 m1 cs1)
    (obSkip : ObsFn (NarrowFixedHop.W key) "FixedHop::skip_bytes"
      [s1, .field (NarrowFixedHop.pad key : F)] m1 s2 m2 cs2) :
    Heap.Extends h m2 ∧ m2 = m1 ∧ Stream m2 key.data.toList s2 := by
  have obStream' : ObsFn (NarrowFixedHop.W key) "FixedHop::key_stream"
      [.field ((0 : Nat) : F), .field (NarrowFixedHop.words key : F)] h s1 m1 cs1 := by
    simpa using obStream
  obtain ⟨ext1, hst1⟩ := fixedHop_key_stream_spec hsz (NarrowFixedHop.words key) 0 (by omega) obStream'
  have htake : ((NarrowFixedHop.padded key).data.toList.drop (4 * 0)).take
      (4 * NarrowFixedHop.words key) = (NarrowFixedHop.padded key).data.toList := by
    simp only [Nat.mul_zero, List.drop_zero]
    apply List.take_of_length_le
    rw [Array.length_toList]
    have h1 : (NarrowFixedHop.padded key).data.size = NarrowFixedHop.pad key + key.size :=
      NarrowFixedHop.padded_size key
    have h2 := NarrowFixedHop.four_mul_words key
    omega
  rw [htake] at hst1
  obtain ⟨rfl, -, -, hst2⟩ :=
    fixedHop_skip_bytes_spec key (NarrowFixedHop.pad key) (NarrowFixedHop.pad_lt_modulus key) hst1 obSkip
  rw [NarrowFixedHop.padded_drop_pad key] at hst2
  exact ⟨ext1, rfl, hst2⟩

/-- **Combined fixed-table key stream recovery**: `FixedHop::skip_bytes(FixedHop::key_stream(0, KEY_WORDS), KEY_OFFSET)`
yields an exact `Refine.RepBytes` of `key.data.toList` for any `key.size < 2 ^ 64`. -/
theorem fixedHop_key_bytes_spec {key : ByteArray} (hsz : key.size < 2 ^ 64)
    {s1 s2 : SourceValue F} {h m1 m2 : Heap F} {cs1 cs2 : List (Call F)}
    (obStream : ObsFn (NarrowFixedHop.W key) "FixedHop::key_stream"
      [.field 0, .field (NarrowFixedHop.words key : F)] h s1 m1 cs1)
    (obSkip : ObsFn (NarrowFixedHop.W key) "FixedHop::skip_bytes"
      [s1, .field (NarrowFixedHop.pad key : F)] m1 s2 m2 cs2) :
    Heap.Extends h m2 ∧ m2 = m1 ∧ Refine.RepBytes m2 (ofBytes key.data.toList) s2 := by
  obtain ⟨ext1, hm, hst2⟩ := fixedHop_key_bytes_stream_spec hsz obStream obSkip
  exact ⟨ext1, hm, key.data.toList, rfl, hst2⟩

/-! ### 3.5 `FixedHop::key_digest` exact recovery of `cvV (blake3HashBytes (ofBytes key.data.toList))` -/

private theorem fh_obsArgs_cons_u32_word {key : ByteArray} {locals : Environment F Nat}
    {bs : List UInt8} {k : Nat} {es : List (Generic.Expr F)} {vs : List (SourceValue F)}
    {h h' : Heap F} {cs : List (Call F)}
    (a : ObsArgs (NarrowFixedHop.W key) [] locals
      (.call "UInt32::from_fields" (some [])
        [.array [.index (.var "d") (4 * k), .index (.var "d") (4 * k + 1),
                 .index (.var "d") (4 * k + 2), .index (.var "d") (4 * k + 3)]] :: es)
      h vs h' cs)
    (hd : locals.find? (·.1 == "d") = some ("d", .tuple (bs.map byteV)))
    (hk : 4 * k + 3 < bs.length) :
    ∃ vs' cs', vs = .tuple [
        byteV (bs[4 * k]'(by omega)), byteV (bs[4 * k + 1]'(by omega)),
        byteV (bs[4 * k + 2]'(by omega)), byteV (bs[4 * k + 3]'(by omega))] :: vs' ∧
      ObsArgs (NarrowFixedHop.W key) [] locals es h vs' h' cs' := by
  obtain ⟨_, vs', _, _, cs', rfl, dc, a', _⟩ := a.cons_inv
  obtain ⟨_, _, _, _, ac, evU32, _⟩ := dc.call_inv
  obtain ⟨_, _, _, _, _, rfl, darr, ac1, _⟩ := ac.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := ac1.nil_inv
  obtain ⟨_, aarr, rfl⟩ := darr.array_inv
  have hget : ∀ j (hj : j < bs.length), (bs.map byteV)[j]? = some (byteV (bs[j]'hj)) := by
    intro j hj; simp [hj]
  obtain ⟨_, rfl, aarr1⟩ := fh_obsArgs_cons_index_var aarr hd (hget (4 * k) (by omega))
  obtain ⟨_, rfl, aarr2⟩ := fh_obsArgs_cons_index_var aarr1 hd (hget (4 * k + 1) (by omega))
  obtain ⟨_, rfl, aarr3⟩ := fh_obsArgs_cons_index_var aarr2 hd (hget (4 * k + 2) (by omega))
  obtain ⟨_, rfl, aarr4⟩ := fh_obsArgs_cons_index_var aarr3 hd (hget (4 * k + 3) (by omega))
  obtain ⟨rfl, rfl, rfl⟩ := aarr4.nil_inv
  rw [instanceName_plain_some] at evU32
  obtain ⟨rfl, rfl⟩ := fh_u32_from_fields_id key evU32
  exact ⟨vs', cs', rfl, a'⟩

private theorem cvV_eq_bytes_words (D : Digest32) :
    let bs := (CompressWrapSpec.digest32ToBytes D).toList
    have hbs : bs.length = 32 := by simp [bs]
    cvV D = .tuple [
      .tuple [byteV (bs[0]'(by omega)), byteV (bs[1]'(by omega)),
              byteV (bs[2]'(by omega)), byteV (bs[3]'(by omega))],
      .tuple [byteV (bs[4]'(by omega)), byteV (bs[5]'(by omega)),
              byteV (bs[6]'(by omega)), byteV (bs[7]'(by omega))],
      .tuple [byteV (bs[8]'(by omega)), byteV (bs[9]'(by omega)),
              byteV (bs[10]'(by omega)), byteV (bs[11]'(by omega))],
      .tuple [byteV (bs[12]'(by omega)), byteV (bs[13]'(by omega)),
              byteV (bs[14]'(by omega)), byteV (bs[15]'(by omega))],
      .tuple [byteV (bs[16]'(by omega)), byteV (bs[17]'(by omega)),
              byteV (bs[18]'(by omega)), byteV (bs[19]'(by omega))],
      .tuple [byteV (bs[20]'(by omega)), byteV (bs[21]'(by omega)),
              byteV (bs[22]'(by omega)), byteV (bs[23]'(by omega))],
      .tuple [byteV (bs[24]'(by omega)), byteV (bs[25]'(by omega)),
              byteV (bs[26]'(by omega)), byteV (bs[27]'(by omega))],
      .tuple [byteV (bs[28]'(by omega)), byteV (bs[29]'(by omega)),
              byteV (bs[30]'(by omega)), byteV (bs[31]'(by omega))]] := by
  intro bs hbs
  simp only [cvV, IxVM.Refinement.Ingress.vecV, IxVM.Refinement.Ingress.wv,
    IxVM.Refinement.Ingress.w4, List.ofFn_succ, List.ofFn_zero,
    CompressWrapSpec.digest32ToBytes, _root_.Blake3.Pure.cvBytes,
    Vector.getElem_toList, Vector.getElem_ofFn, bs, byteV]
  rfl

private theorem fixedHop_key_digest_noControl :
    ControlLower.hasControl NarrowFixedHop.FixedHop.key_digest.body = false := by decide +kernel

/-- **`FixedHop::key_digest()`** returns the exact mirror chaining value
`cvV (blake3HashBytes (ofBytes key.data.toList))` and leaves the heap unchanged. -/
theorem fixedHop_key_digest_spec {key : ByteArray} (hsz : key.size < 2 ^ 64)
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn (NarrowFixedHop.W key) "FixedHop::key_digest" [] h r h' cs) :
    h' = h ∧ r = cvV (blake3HashBytes (ofBytes key.data.toList)) := by
  have body := fh_obsFn_function_inv (NarrowFixedHop.key_digest_lookup key)
    fixedHop_key_digest_noControl ob
  simp only [NarrowFixedHop.FixedHop.key_digest, List.map, List.zip] at body
  obtain ⟨_, _, _, _, _, dd, mtd, darr, _⟩ := body.letValue_inv
  obtain ⟨_, _, _, _, ad, evKdb, _⟩ := dd.call_inv
  obtain ⟨rfl, rfl, rfl⟩ := ad.nil_inv
  rw [instanceName_plain_some] at evKdb
  obtain ⟨rfl, rfl⟩ := fixedHop_key_digest_bytes_spec key evKdb
  have hmtd := matchPattern_bind_inv mtd; subst hmtd
  obtain ⟨_, aOut, rfl⟩ := darr.array_inv
  have hlen : (NarrowFixedHop.keyDigestBytes key).data.toList.length = 32 := by
    rw [Array.length_toList]; exact NarrowFixedHop.keyDigestBytes_size key
  obtain ⟨_, _, rfl, a1⟩ := fh_obsArgs_cons_u32_word (k := 0) aOut rfl (by omega)
  obtain ⟨_, _, rfl, a2⟩ := fh_obsArgs_cons_u32_word (k := 1) a1 rfl (by omega)
  obtain ⟨_, _, rfl, a3⟩ := fh_obsArgs_cons_u32_word (k := 2) a2 rfl (by omega)
  obtain ⟨_, _, rfl, a4⟩ := fh_obsArgs_cons_u32_word (k := 3) a3 rfl (by omega)
  obtain ⟨_, _, rfl, a5⟩ := fh_obsArgs_cons_u32_word (k := 4) a4 rfl (by omega)
  obtain ⟨_, _, rfl, a6⟩ := fh_obsArgs_cons_u32_word (k := 5) a5 rfl (by omega)
  obtain ⟨_, _, rfl, a7⟩ := fh_obsArgs_cons_u32_word (k := 6) a6 rfl (by omega)
  obtain ⟨_, _, rfl, a8⟩ := fh_obsArgs_cons_u32_word (k := 7) a7 rfl (by omega)
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  have hpure : (NarrowFixedHop.keyDigestBytes key).data.toList =
      (CompressWrapSpec.digest32ToBytes (blake3HashBytes (ofBytes key.data.toList))).toList := by
    have hlenB : byteListLen (ofBytes key.data.toList) ≤ 1024 * 2 ^ 64 := by
      rw [byteListLen_ofBytes, Array.length_toList]
      exact Nat.le_trans (le_of_lt hsz) (by decide)
    have hb3 := CompressWrapSpec.blake3HashBytes_eq_pure
      (Refine.Transcript.validBytes_ofBytes key.data.toList) hlenB
    rw [Refine.Transcript.toUInt8List_ofBytes] at hb3
    rw [hb3]
    simp [NarrowFixedHop.keyDigestBytes, _root_.Blake3.Pure.hash, Vector.toList]
  refine ⟨rfl, ?_⟩
  rw [cvV_eq_bytes_words]
  simp only [hpure]

/-! ### 3.6 `CompressWrap::statement_bytes` refinement to `StarkWire.statementPreimage` -/

private theorem compressWrap_statement_bytes_noControl :
    ControlLower.hasControl NarrowFixedHop.CompressWrap.statement_bytes.body = false := by decide +kernel

private theorem statementDomainOnto_eq_b8_b8_w4 (tail : ByteList) :
    u64BytesOnto ⟨105, 120, 47, 99, 111, 109, 112, 114⟩
      (u64BytesOnto ⟨101, 115, 115, 45, 119, 114, 97, 112⟩
        (u32Onto (UInt32.ofNat (47 + 256 * 118 + 65536 * 49 + 16777216 * 0)) tail)) =
      statementDomainOnto tail := rfl

private theorem wv_domain_tail :
    IxVM.Refinement.Ingress.wv (UInt32.ofNat (47 + 256 * 118 + 65536 * 49 + 16777216 * 0)) =
      .tuple [.field ((47 : Nat) : F), .field ((118 : Nat) : F),
              .field ((49 : Nat) : F), .field ((0 : Nat) : F)] := by
  simp [IxVM.Refinement.Ingress.wv, IxVM.Refinement.Ingress.w4, _root_.Blake3.Pure.wordBytes]

/-- **`CompressWrap::statement_bytes(key_digest, claims_digest)`** allocates an exact byte stream
holding the 84-byte `statementPreimage kd cd` (`"ix/compress-wrap/v1\0" ‖ kd ‖ cd`). -/
theorem compressWrap_statement_bytes_spec (key : ByteArray) {kd cd : Digest32}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn (NarrowFixedHop.W key) "CompressWrap::statement_bytes" [cvV kd, cvV cd] h r h' cs) :
    Heap.Extends h h' ∧ Refine.RepBytes h' (statementPreimage kd cd) r := by
  have body := fh_obsFn_function_inv (NarrowFixedHop.statement_bytes_lookup key)
    compressWrap_statement_bytes_noControl ob
  simp only [NarrowFixedHop.CompressWrap.statement_bytes, List.map, List.zip] at body
  -- 1. let tail = b3_flatten_onto(key_digest, b3_flatten_onto(claims_digest, &(Nil)))
  obtain ⟨tailV, m3, _, _, _, df1, mtt, db8_1, _⟩ := body.letValue_inv
  obtain ⟨_, _, _, _, af1, evF1, _⟩ := df1.call_inv
  obtain ⟨_, rfl, af1a⟩ := fh_obsArgs_cons_var af1 rfl
  obtain ⟨_, _, _, _, _, rfl, df2, af1b, _⟩ := af1a.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := af1b.nil_inv
  obtain ⟨_, _, _, _, af2, evF2, _⟩ := df2.call_inv
  obtain ⟨_, rfl, af2a⟩ := fh_obsArgs_cons_var af2 rfl
  obtain ⟨_, _, _, _, _, rfl, dnil, af2b, _⟩ := af2a.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := af2b.nil_inv
  obtain ⟨_, mNil, dcnil, rfl, rfl⟩ := dnil.store_inv
  obtain ⟨_, acnil, rfl⟩ := dcnil.construct_inv
  obtain ⟨rfl, hmNil, rfl⟩ := acnil.nil_inv
  rw [hmNil] at evF2
  rw [MultiStarkSource.Aggregate.Leaf.node_instance] at evF2
  simp only [Value.type] at evF2
  have hRepNil : Refine.RepBytes (h ++ [.construct IxVM.Refinement.byteStreamEnum "Nil" []]) .nil
      (.ptr (.enum IxVM.Refinement.byteStreamEnum) h.length) := ⟨[], rfl, stream_nil_snoc h⟩
  rw [instanceName_plain_some] at evF2 evF1
  obtain ⟨eF2, hRepCd⟩ := b3_flatten_onto_refines hRepNil (fh_transfer_aggr key evF2).erase
  obtain ⟨eF1, hRepKdCd⟩ := b3_flatten_onto_refines hRepCd (fh_transfer_aggr key evF1).erase
  have hmtt := matchPattern_bind_inv mtt; subst hmtt
  -- 2. b8_onto(dom0..7, b8_onto(dom8..15, b3_w4_onto(UInt32::from_bytes(dom16..19), tail)))
  obtain ⟨_, _, _, _, ab8_1, evB8_1, _⟩ := db8_1.call_inv
  obtain ⟨_, _, _, _, _, rfl, da1, ab8_1a, _⟩ := ab8_1.cons_inv
  obtain ⟨_, aa1, rfl⟩ := da1.array_inv
  obtain ⟨_, rfl, aa1_1⟩ := fh_obsArgs_cons_global_byte (b := 105) aa1
  obtain ⟨_, rfl, aa1_2⟩ := fh_obsArgs_cons_global_byte (b := 120) aa1_1
  obtain ⟨_, rfl, aa1_3⟩ := fh_obsArgs_cons_global_byte (b := 47) aa1_2
  obtain ⟨_, rfl, aa1_4⟩ := fh_obsArgs_cons_global_byte (b := 99) aa1_3
  obtain ⟨_, rfl, aa1_5⟩ := fh_obsArgs_cons_global_byte (b := 111) aa1_4
  obtain ⟨_, rfl, aa1_6⟩ := fh_obsArgs_cons_global_byte (b := 109) aa1_5
  obtain ⟨_, rfl, aa1_7⟩ := fh_obsArgs_cons_global_byte (b := 112) aa1_6
  obtain ⟨_, rfl, aa1_8⟩ := fh_obsArgs_cons_global_byte (b := 114) aa1_7
  obtain ⟨rfl, rfl, rfl⟩ := aa1_8.nil_inv
  obtain ⟨_, _, _, _, _, rfl, db8_2, ab8_1b, _⟩ := ab8_1a.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := ab8_1b.nil_inv
  obtain ⟨_, _, _, _, ab8_2, evB8_2, _⟩ := db8_2.call_inv
  obtain ⟨_, _, _, _, _, rfl, da2, ab8_2a, _⟩ := ab8_2.cons_inv
  obtain ⟨_, aa2, rfl⟩ := da2.array_inv
  obtain ⟨_, rfl, aa2_1⟩ := fh_obsArgs_cons_global_byte (b := 101) aa2
  obtain ⟨_, rfl, aa2_2⟩ := fh_obsArgs_cons_global_byte (b := 115) aa2_1
  obtain ⟨_, rfl, aa2_3⟩ := fh_obsArgs_cons_global_byte (b := 115) aa2_2
  obtain ⟨_, rfl, aa2_4⟩ := fh_obsArgs_cons_global_byte (b := 45) aa2_3
  obtain ⟨_, rfl, aa2_5⟩ := fh_obsArgs_cons_global_byte (b := 119) aa2_4
  obtain ⟨_, rfl, aa2_6⟩ := fh_obsArgs_cons_global_byte (b := 114) aa2_5
  obtain ⟨_, rfl, aa2_7⟩ := fh_obsArgs_cons_global_byte (b := 97) aa2_6
  obtain ⟨_, rfl, aa2_8⟩ := fh_obsArgs_cons_global_byte (b := 112) aa2_7
  obtain ⟨rfl, rfl, rfl⟩ := aa2_8.nil_inv
  obtain ⟨_, _, _, _, _, rfl, dw4, ab8_2b, _⟩ := ab8_2a.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := ab8_2b.nil_inv
  obtain ⟨_, _, _, _, aw4, evW4, _⟩ := dw4.call_inv
  obtain ⟨_, _, _, _, _, rfl, dfb, aw4a, _⟩ := aw4.cons_inv
  obtain ⟨_, _, _, _, afb, evFb, _⟩ := dfb.call_inv
  obtain ⟨_, _, _, _, _, rfl, da3, afb1, _⟩ := afb.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := afb1.nil_inv
  obtain ⟨_, aa3, rfl⟩ := da3.array_inv
  obtain ⟨_, rfl, aa3_1⟩ := fh_obsArgs_cons_global_byte (b := 47) aa3
  obtain ⟨_, rfl, aa3_2⟩ := fh_obsArgs_cons_global_byte (b := 118) aa3_1
  obtain ⟨_, rfl, aa3_3⟩ := fh_obsArgs_cons_global_byte (b := 49) aa3_2
  obtain ⟨_, rfl, aa3_4⟩ := fh_obsArgs_cons_global_byte (b := 0) aa3_3
  obtain ⟨rfl, rfl, rfl⟩ := aa3_4.nil_inv
  obtain ⟨_, rfl, aw4b⟩ := fh_obsArgs_cons_var aw4a rfl
  obtain ⟨rfl, rfl, rfl⟩ := aw4b.nil_inv
  rw [instanceName_plain_some] at evFb evW4 evB8_2 evB8_1
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Mmcs.u32_fromBytes_spec (fh_transfer_aggr key evFb).erase
  rw [← wv_domain_tail] at evW4
  obtain ⟨eW4, hRepW4⟩ := b3_w4_onto_refines hRepKdCd (fh_transfer_aggr key evW4).erase
  have hOk2 : Refine.U64Ok ⟨101, 115, 115, 45, 119, 114, 97, 112⟩ := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hOk1 : Refine.U64Ok ⟨105, 120, 47, 99, 111, 109, 112, 114⟩ := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨eB8_2, hRepB8_2⟩ := b8_onto_refines hOk2 hRepW4 (fh_transfer_aggr key evB8_2)
  obtain ⟨eB8_1, hRepB8_1⟩ := b8_onto_refines hOk1 hRepB8_2 (fh_transfer_aggr key evB8_1)
  rw [statementDomainOnto_eq_b8_b8_w4] at hRepB8_1
  exact ⟨((Heap.Extends.snoc h _).trans (eF2.trans eF1)).trans (eW4.trans (eB8_2.trans eB8_1)),
    hRepB8_1⟩

/-! ### 3.7 Shared verification tail refinement (`fixedHopVerifyTail`) -/

private theorem fh_isNarrowBase_verify_batch_at :
    NarrowFixedHop.IsNarrowBase "StarkVerifier::verify_batch_at" :=
  NarrowFixedHop.isNarrowBase_of_contains "StarkVerifier::verify_batch_at"
    (by decide +kernel) (by decide +kernel)

/-- **Shared refinement of `fixedHopVerifyTail`** (used verbatim by BOTH `FixedHop::verify_root`
and `FixedHop::verify_pinned`): deserializes the already-streamed & BLAKE3-committed `key_bytes`
and `claims_bytes` with empty remainders, and refines `StarkVerifier::verify_batch_at`
via `NarrowFixedHop.fixedHop_to_narrow_obs` + `verify_batch_at_narrow_coreF`. -/
theorem fixedHop_verify_tail_spec {fuel : Nat} {predKey cb : ByteArray}
    {locals : Environment F Nat} {kbytes cbytes r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hKeyBind : locals.find? (·.1 == "key_bytes") = some ("key_bytes", kbytes))
    (hkbRep : Refine.RepBytes h (ofBytes predKey.data.toList) kbytes)
    (hClBind : locals.find? (·.1 == "claims_bytes") = some ("claims_bytes", cbytes))
    (hcbRep : Refine.RepBytes h (ofBytes cb.data.toList) cbytes)
    (d : ObsExpr (NarrowFixedHop.W predKey) [] locals NarrowFixedHop.fixedHopVerifyTail h r h' cs)
    (hb : Refine.FieldArgsBounded cs Refine.callBound)
    (hsamp : SampleBound fuel cs) :
    r = .tuple [] ∧
    (readSystem (ofBytes predKey.data.toList)).ok = 1 ∧
    (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
    (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
    (cb.size < 2 ^ 35 →
      ∃ pb : ByteArray,
        verifyBatchBytesCoreF fuel 1 (ofBytes predKey.data.toList)
          (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1) := by
  -- 1. let (sys, srest) = SystemDeserialize::read_system(key_bytes)
  obtain ⟨_, mSys, _, _, csAfterSys, dSys, mtSys, dLoadS, hcSys⟩ := d.letValue_inv
  obtain ⟨_, _, _, _, aSys, evSys, _⟩ := dSys.call_inv
  obtain ⟨_, rfl, aSys1⟩ := fh_obsArgs_cons_var aSys hKeyBind
  obtain ⟨rfl, hmSysArg, rfl⟩ := aSys1.nil_inv
  rw [hmSysArg] at evSys
  rw [instanceName_plain_some] at evSys
  obtain ⟨sysV, srestV, rfl, rfl⟩ := fh_matchPattern_pair_bind_inv mtSys
  -- 2. let Lists::Node::Nil = *srest
  obtain ⟨_, mAfterS, _, _, csAfterNilS, dlS, mtNilS, dClLet, hcNilS⟩ := dLoadS.letValue_inv
  obtain ⟨_, dvsS, hldS⟩ := dlS.load_inv
  obtain ⟨lvsS, hmS, rfl⟩ := dvsS.var_inv
  rw [hmS] at hldS dClLet
  simp at lvsS
  subst lvsS
  obtain ⟨vsNilS, hvNilS, hlenNilS, mlNilS⟩ := matchPattern_construct_inv mtNilS
  rcases vsNilS with _ | ⟨_, _⟩ <;> simp at hlenNilS
  rw [constructorName_named, MultiStarkSource.Aggregate.Leaf.node_instance] at hvNilS
  subst hvNilS
  simp [matchListWith, pure, Except.pure] at mlNilS
  subst mlNilS
  obtain ⟨extSys, sysV', srestV', rbS, htupleS, hrbS, hsysNil⟩ :=
    Refine.SystemDeserialize.read_system_refines (fh_transfer_aggr predKey evSys).erase hkbRep
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupleS
  obtain ⟨rfl, rfl⟩ := htupleS
  obtain ⟨hSysOk, hSysRep⟩ := hsysNil (fh_repBytes_nil_of_load_nil hrbS hldS)
  -- 3. let (claims, crest) = StarkVerifier::read_claims(claims_bytes)
  obtain ⟨_, mCl, _, _, csAfterCl, dCl, mtCl, dLoadC, hcCl⟩ := dClLet.letValue_inv
  obtain ⟨_, _, _, _, aCl, evCl, _⟩ := dCl.call_inv
  have hClBind' : (("sys", sysV) :: ("srest", srestV) :: locals).find? (·.1 == "claims_bytes") =
      some ("claims_bytes", cbytes) := by
    simpa [List.find?] using hClBind
  obtain ⟨_, rfl, aCl1⟩ := fh_obsArgs_cons_var aCl hClBind'
  obtain ⟨rfl, hmClArg, rfl⟩ := aCl1.nil_inv
  rw [hmClArg] at evCl
  rw [instanceName_plain_some] at evCl
  obtain ⟨claimsV, crestV, rfl, rfl⟩ := fh_matchPattern_pair_bind_inv mtCl
  -- 4. let Lists::Node::Nil = *crest
  obtain ⟨_, mAfterC, _, _, csAfterNilC, dlC, mtNilC, dHint, hcNilC⟩ := dLoadC.letValue_inv
  obtain ⟨_, dvsC, hldC⟩ := dlC.load_inv
  obtain ⟨lvsC, hmC, rfl⟩ := dvsC.var_inv
  rw [hmC] at hldC dHint
  simp at lvsC
  subst lvsC
  obtain ⟨vsNilC, hvNilC, hlenNilC, mlNilC⟩ := matchPattern_construct_inv mtNilC
  rcases vsNilC with _ | ⟨_, _⟩ <;> simp at hlenNilC
  rw [constructorName_named, MultiStarkSource.Aggregate.Leaf.node_instance] at hvNilC
  subst hvNilC
  simp [matchListWith, pure, Except.pure] at mlNilC
  subst mlNilC
  have hcbRepM : Refine.RepBytes mSys (ofBytes cb.data.toList) cbytes := by
    obtain ⟨l, hl, hst⟩ := hcbRep
    exact ⟨l, hl, stream_mono extSys hst⟩
  obtain ⟨extCl, hClLaxOk, claimsV', crestV', htupleC, hClLaxRep, hrbC⟩ :=
    Refine.StarkVerifier.read_claims_refines_lax (fh_transfer_aggr predKey evCl) hcbRepM
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupleC
  obtain ⟨rfl, rfl⟩ := htupleC
  have hClLaxRest : (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil :=
    fh_repBytes_nil_of_load_nil hrbC hldC
  -- 5. let (idx, len) = hint("stark.io.info", (0, 0))
  obtain ⟨idx, len, dBat⟩ := fh_let_hint_pair_inv dHint
  -- 6. assert_eq!(StarkVerifier::verify_batch_at(sys, idx, len, claims), 1); ()
  obtain ⟨_, _, _, _, _, dBatB, mtBat, dUnit, hcBat⟩ := dBat.letValue_inv
  obtain ⟨_, aBatB, apBat⟩ := dBatB.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, dBatV, aBatB1, hcBatA⟩ := aBatB.cons_inv
  obtain ⟨_, _, _, csBat, aBatV, evBat, hcBatV⟩ := dBatV.call_inv
  obtain ⟨_, rfl, aBatV1⟩ := fh_obsArgs_cons_var aBatV rfl
  obtain ⟨_, rfl, aBatV2⟩ := fh_obsArgs_cons_var aBatV1 rfl
  obtain ⟨_, rfl, aBatV3⟩ := fh_obsArgs_cons_var aBatV2 rfl
  obtain ⟨_, rfl, aBatV4⟩ := fh_obsArgs_cons_var aBatV3 rfl
  obtain ⟨rfl, hmBatArg, rfl⟩ := aBatV4.nil_inv
  rw [hmBatArg] at evBat
  obtain ⟨_, rfl, aBatB2⟩ := fh_obsArgs_cons_lit aBatB1
  obtain ⟨rfl, hmBatB, rfl⟩ := aBatB2.nil_inv
  obtain ⟨hbat1, rfl⟩ := Builtin.assertEq_inv apBat
  subst hbat1
  rw [instanceName_plain_some] at evBat
  have hmtBat := matchPattern_wildcard_inv mtBat; subst hmtBat
  obtain ⟨_, aUnit, rfl⟩ := dUnit.tuple_inv
  obtain ⟨rfl, hmUnit, rfl⟩ := aUnit.nil_inv
  rw [← hmBatB, ← hmUnit] at evBat
  have hsubBat : csBat ⊆ cs := by
    intro c hc
    have h1 : c ∈ csAfterNilC := by simp [hcBat, hcBatA, hcBatV, hc]
    have h2 : c ∈ csAfterCl := by simp [hcNilC, h1]
    have h3 : c ∈ csAfterNilS := by simp [hcCl, h2]
    have h4 : c ∈ csAfterSys := by simp [hcNilS, h3]
    simp [hcSys, h4]
  have evBatN : ObsFn NarrowRec.W "StarkVerifier::verify_batch_at"
      [sysV, .field idx, .field len, claimsV] mCl (.field 1) h' csBat :=
    NarrowFixedHop.fixedHop_to_narrow_obs predKey evBat fh_isNarrowBase_verify_batch_at
  refine ⟨rfl, hSysOk, hClLaxOk, hClLaxRest, ?_⟩
  intro hcb35
  have hcl35 : cb.data.toList.length < 2 ^ 35 := by
    rw [Array.length_toList]; exact hcb35
  have hClEq : readClaims (ofBytes cb.data.toList) =
      Refine.SysDes.readClaimsLax (ofBytes cb.data.toList) :=
    Refine.SysDes.readClaims_of_lax hClLaxOk hClLaxRest hcl35
  have hClOk : (readClaims (ofBytes cb.data.toList)).ok = 1 := by rw [hClEq]; exact hClLaxOk
  have hClRep : Refine.RepU64ListList mCl (readClaims (ofBytes cb.data.toList)).val claimsV := by
    rw [hClEq]; exact hClLaxRep
  have hClTotal : Refine.StarkVerifier.ClaimsTotalOk (readClaims (ofBytes cb.data.toList)).val (2 ^ 32) := by
    rw [hClEq]; exact Refine.StarkVerifier.claimsTotalOk_of_readClaimsLax hClLaxOk hClLaxRest hcl35
  obtain ⟨-, -, pb, hcore⟩ := verify_batch_at_narrow_coreF (fuel := fuel) hSysOk hClOk
    (Refine.repSys_mono extCl hSysRep) hClRep hClTotal evBatN
    (hb.mono hsubBat) (hsamp.mono fun c hc => hsubBat hc)
  exact ⟨pb, hcore⟩

end FixedHopHelpers

/-! ## Section 4: Top-Level Mirrors, Refinements (`verify_root` & `verify_pinned`), &
Constructive `OuterTiling2` Bridges (Options B & C, ZERO `MirrorBridge`) -/

section FixedHopTopLevel

open StarkWire CompressWrapPure RecursionEntryPure Refine.Lenient
open WireBridge (ofBytes byteListLen_ofBytes digest8OfWords packDigest8_blake3Pure_eq)
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStarkRefinement (packDigest8V05 packDigest8V05_inj addressV05_blake3Pure_size)
open MultiStarkSource.Aggregate.Leaf (Stream)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open Refine.StarkHash (cvV)
open Refine.Aggregation (digestWV pack_hash_spec)

/-! ### 4.1 Pure statement-digest helper bridges -/

private theorem packDigest8_compressWrapPreimage_eq {kb cb : ByteArray}
    (hkb : kb.size < 2 ^ 64) (hcb : cb.size < 2 ^ 64) :
    packDigest8V05 (AddressV05.blake3Pure
      (ByteArray.mk (Ix.Cert.AiurCompression.compressWrapPreimage
        (AddressV05.blake3Pure kb).hash.data.toList
        (AddressV05.blake3Pure cb).hash.data.toList).toArray)) =
      digest8OfWords (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) := by
  have hkbL : byteListLen (ofBytes kb.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes, Array.length_toList]
    exact Nat.le_trans (le_of_lt hkb) (by decide)
  have hcbL : byteListLen (ofBytes cb.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes, Array.length_toList]
    exact Nat.le_trans (le_of_lt hcb) (by decide)
  have hpre := CompressWrapSpec.statementPreimage_eq_compressWrapPreimage
    (blake3HashBytes (ofBytes kb.data.toList)) (blake3HashBytes (ofBytes cb.data.toList))
  have hkbP := CompressWrapSpec.blake3HashBytes_eq_pure
    (Refine.Transcript.validBytes_ofBytes kb.data.toList) hkbL
  have hcbP := CompressWrapSpec.blake3HashBytes_eq_pure
    (Refine.Transcript.validBytes_ofBytes cb.data.toList) hcbL
  rw [Refine.Transcript.toUInt8List_ofBytes] at hkbP hcbP
  let preBA : ByteArray := ByteArray.mk (Ix.Cert.AiurCompression.compressWrapPreimage
    (AddressV05.blake3Pure kb).hash.data.toList (AddressV05.blake3Pure cb).hash.data.toList).toArray
  have hpreList : preBA.data.toList =
      CompressWrapSpec.byteListToUInt8List (statementPreimage
        (blake3HashBytes (ofBytes kb.data.toList)) (blake3HashBytes (ofBytes cb.data.toList))) := by
    rw [hpre, hkbP, hcbP]
    simp [preBA, AddressV05.blake3Pure, _root_.Blake3.Pure.hash, Vector.toList]
  have hpreSize : preBA.size < 2 ^ 64 := by
    have hlen : preBA.data.toList.length = 84 := by
      rw [hpreList, CompressWrapSpec.byteListToUInt8List_length,
        CompressWrapSpec.statementPreimage_length]
    change preBA.data.size < 2 ^ 64
    rw [← Array.length_toList, hlen]
    decide
  have hofPre : ofBytes preBA.data.toList =
      statementPreimage (blake3HashBytes (ofBytes kb.data.toList))
        (blake3HashBytes (ofBytes cb.data.toList)) := by
    rw [hpreList]
    exact Refine.Transcript.ofBytes_toUInt8List _
      (CompressWrapSpec.statementPreimage_validBytes _ _)
  rw [packDigest8_blake3Pure_eq preBA hpreSize, hofPre]
  rfl

private theorem verifyRootBytes_of_core64 {kb cb pb : ByteArray} {stmtW : Digest32Words}
    (hstmt : computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList) = stmtW)
    (hcore : verifyBatchBytesCoreF 64 1 (ofBytes kb.data.toList)
      (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1) :
    verifyRootBytes 0 0 0 0 0 0 0 0
      stmtW.w0 stmtW.w1 stmtW.w2 stmtW.w3 stmtW.w4 stmtW.w5 stmtW.w6 stmtW.w7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
  rw [verifyBatchBytesCoreF_64] at hcore
  subst hstmt
  unfold verifyRootBytes verifyRootBytesWithFloor
  simpa [verifyBatchBytesCore] using hcore

private theorem fh_statementDigest_collision_of_ne {predKey cb cb₀ : ByteArray}
    (hpk : predKey.size < 2 ^ 64) (hcb : cb.size < 2 ^ 64) (hcb₀ : cb₀.size < 2 ^ 64)
    (hne : cb ≠ cb₀)
    (hDigEq : digest8OfWords (computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb.data.toList)) =
      digest8OfWords (computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb₀.data.toList))) :
    CompressWrapSpec.StatementDigestCollision
      (ofBytes predKey.data.toList) (ofBytes cb.data.toList)
      (ofBytes predKey.data.toList) (ofBytes cb₀.data.toList) := by
  have hpkL : byteListLen (ofBytes predKey.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes, Array.length_toList]
    exact Nat.le_trans (le_of_lt hpk) (by decide)
  have hcbL : byteListLen (ofBytes cb.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes, Array.length_toList]
    exact Nat.le_trans (le_of_lt hcb) (by decide)
  have hcb0L : byteListLen (ofBytes cb₀.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes, Array.length_toList]
    exact Nat.le_trans (le_of_lt hcb₀) (by decide)
  have hW1 := (CompressWrapSpec.computeStatementDigest_eq_pure
    (Refine.Transcript.validBytes_ofBytes predKey.data.toList)
    (Refine.Transcript.validBytes_ofBytes cb.data.toList) hpkL hcbL).2
  have hW2 := (CompressWrapSpec.computeStatementDigest_eq_pure
    (Refine.Transcript.validBytes_ofBytes predKey.data.toList)
    (Refine.Transcript.validBytes_ofBytes cb₀.data.toList) hpkL hcb0L).2
  have hStmtEq : computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb.data.toList) =
      computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb₀.data.toList) := by
    generalize h1 : computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb.data.toList) = w1
    generalize h2 : computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb₀.data.toList) = w2
    rw [h1] at hW1 hDigEq; rw [h2] at hW2 hDigEq
    cases w1 with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    cases w2 with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
      have hlt : ∀ {x y : Nat}, x < 2 ^ 32 → y < 2 ^ 32 → (x : F) = (y : F) → x = y :=
        fun hx hy he => Refine.natCast_inj (lt_trans hx (by decide)) (lt_trans hy (by decide)) he
      have hw : ∀ k : Fin 8, (digest8OfWords ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ k : F) =
          digest8OfWords ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ k := fun k => congrFun hDigEq k
      simp only [CompressWrapSpec.digest32WordsToList, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq] at hW1 hW2
      have e0 := hlt hW1.1 hW2.1 (by simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using hw 0)
      have e1 := hlt hW1.2.1 hW2.2.1 (by simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using hw 1)
      have e2 := hlt hW1.2.2.1 hW2.2.2.1 (by simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using hw 2)
      have e3 := hlt hW1.2.2.2.1 hW2.2.2.2.1 (by simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using hw 3)
      have e4 := hlt hW1.2.2.2.2.1 hW2.2.2.2.2.1 (by simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using hw 4)
      have e5 := hlt hW1.2.2.2.2.2.1 hW2.2.2.2.2.2.1 (by simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using hw 5)
      have e6 := hlt hW1.2.2.2.2.2.2.1 hW2.2.2.2.2.2.2.1 (by simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using hw 6)
      have e7 := hlt hW1.2.2.2.2.2.2.2 hW2.2.2.2.2.2.2.2 (by simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using hw 7)
      subst e0 e1 e2 e3 e4 e5 e6 e7; rfl
  rcases CompressWrapSpec.computeStatementDigest_injective_or_collision
    (Refine.Transcript.validBytes_ofBytes predKey.data.toList)
    (Refine.Transcript.validBytes_ofBytes cb.data.toList)
    (Refine.Transcript.validBytes_ofBytes predKey.data.toList)
    (Refine.Transcript.validBytes_ofBytes cb₀.data.toList)
    hpkL hcbL hpkL hcb0L hStmtEq with hcol | ⟨-, hblEq⟩
  · exact hcol
  · exfalso
    apply hne
    have hlist : cb.data.toList = cb₀.data.toList := by
      have := congrArg CompressWrapSpec.byteListToUInt8List hblEq
      simpa [Refine.Transcript.toUInt8List_ofBytes] using this
    cases cb with | mk d1 => cases cb₀ with | mk d2 =>
      congr 1; exact Array.ext' hlist

/-! ### 4.2 Public Mirror Predicates & Projections (zero cross-lane name collisions) -/

/-- **Unconditional lenient mirror statement of `FixedHop::verify_root(reserved, stmtDig)`** for
a fixed predecessor verifying key `predKey : ByteArray`:
`reserved = 0^8`, concrete claims bytes `cb` (`< 2 ^ 64`) combine with `predKey` under
`"ix/compress-wrap/v1\0"` to pack to `stmtDig`, both `predKey` and `cb` decode canonically
(`readSystem` / `readClaimsLax`), and whenever `cb.size < 2 ^ 35` there exist lenient fuel and
proof bytes `pb` accepted by `verifyMultiStarkProofPureF fuel` with **`kb = predKey` pinned**. -/
def FixedHopRootMirrorLenient (predKey : ByteArray) (reserved stmtDig : Digest8) : Prop :=
  reserved = (fun _ => 0) ∧
  ∃ (cb : ByteArray) (sd cd stmtW : Digest32Words),
    predKey.size < 2 ^ 64 ∧ cb.size < 2 ^ 64 ∧
    packDigest (blake3HashBytes (ofBytes predKey.data.toList)) = sd ∧
    packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
    computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb.data.toList) = stmtW ∧
    digest8OfWords stmtW = stmtDig ∧
    packDigest8V05 (AddressV05.blake3Pure
      (ByteArray.mk (Ix.Cert.AiurCompression.compressWrapPreimage
        (AddressV05.blake3Pure predKey).hash.data.toList
        (AddressV05.blake3Pure cb).hash.data.toList).toArray)) = stmtDig ∧
    (readSystem (ofBytes predKey.data.toList)).ok = 1 ∧
    (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
    (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
    (cb.size < 2 ^ 35 →
      ∃ (fuel : Nat) (pb : ByteArray),
        verifyMultiStarkProofPureF fuel sd cd
          (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)

/-- Project `FixedHopRootMirrorLenient predKey reserved stmtDig` directly into the
`CompressWrap` statement-root lenient mirror shape (with `kb = predKey` pinned). -/
theorem FixedHopRootMirrorLenient.to_compressWrapStmt {predKey : ByteArray} {reserved stmtDig : Digest8}
    (h : FixedHopRootMirrorLenient predKey reserved stmtDig) :
    reserved = (fun _ => 0) ∧
    ∃ (kb cb : ByteArray) (sd cd : Digest32Words),
      kb = predKey ∧ kb.size < 2 ^ 64 ∧ cb.size < 2 ^ 64 ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      digest8OfWords (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) = stmtDig ∧
      (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ (fuel : Nat) (pb : ByteArray),
          verifyMultiStarkProofPureF fuel sd cd
            (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1) := by
  obtain ⟨hres, cb, sd, cd, stmtW, hpk, hcb, hsd, hcd, hstmt, hstmtDig, -, hsys, hcl, hcr, hacc⟩ := h
  exact ⟨hres, predKey, cb, sd, cd, rfl, hpk, hcb, hsd, hcd,
    (congrArg digest8OfWords hstmt).trans hstmtDig, hsys, hcl, hcr, hacc⟩

/-- Project `FixedHopRootMirrorLenient predKey reserved stmtDig` directly into the
by-digests `RecursionEntryMirrorLenient` shape (for `CompressWrapMultiHopE2E.StatementRootMirrorProvider.ofByDigests`). -/
theorem FixedHopRootMirrorLenient.to_byDigests {predKey : ByteArray} {reserved stmtDig : Digest8}
    (h : FixedHopRootMirrorLenient predKey reserved stmtDig) :
    reserved = (fun _ => 0) ∧
    ∃ (kd cd : ByteArray),
      kd = (AddressV05.blake3Pure predKey).hash ∧ kd.size = 32 ∧ cd.size = 32 ∧
      packDigest8V05 (AddressV05.blake3Pure
        (ByteArray.mk (Ix.Cert.AiurCompression.compressWrapPreimage
          kd.data.toList cd.data.toList).toArray)) = stmtDig ∧
      RecursionEntryMirrorLenient (packDigest8V05 ⟨kd⟩) (packDigest8V05 ⟨cd⟩) := by
  obtain ⟨hres, cb, sd, cd, -, hpk, hcb, hsd, hcd, -, -, hpreDig, hsys, hcl, hcr, hacc⟩ := h
  refine ⟨hres, (AddressV05.blake3Pure predKey).hash, (AddressV05.blake3Pure cb).hash, rfl,
    addressV05_blake3Pure_size predKey, addressV05_blake3Pure_size cb, hpreDig, ?_⟩
  have hsdDig : digest8OfWords sd = packDigest8V05 (AddressV05.blake3Pure predKey) := by
    rw [← hsd, packDigest8_blake3Pure_eq predKey hpk]
  have hcdDig : digest8OfWords cd = packDigest8V05 (AddressV05.blake3Pure cb) := by
    rw [← hcd, packDigest8_blake3Pure_eq cb hcb]
  exact ⟨predKey, cb, sd, cd, hpk, hcb, hsd, rfl, hsdDig, hcd, rfl, hcdDig, hsys, hcl, hcr, hacc⟩

/-- **Strict fuel-64 mirror statement of `FixedHop::verify_root(reserved, stmtDig)`**:
hits shipped `CompressWrapPure.verifyRootBytes = 1` with **`kb = predKey` pinned**. -/
def FixedHopRootMirror (predKey : ByteArray) (reserved stmtDig : Digest8) : Prop :=
  reserved = (fun _ => 0) ∧
  ∃ (cb pb : ByteArray) (stmtW : Digest32Words),
    predKey.size < 2 ^ 64 ∧ cb.size < 2 ^ 64 ∧
    computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb.data.toList) = stmtW ∧
    digest8OfWords stmtW = stmtDig ∧
    verifyRootBytes 0 0 0 0 0 0 0 0
      stmtW.w0 stmtW.w1 stmtW.w2 stmtW.w3 stmtW.w4 stmtW.w5 stmtW.w6 stmtW.w7
      (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1

/-- **Unconditional lenient mirror statement of `FixedHop::verify_pinned(a, b)`**:
`RecursionEntryMirrorLenient a b` with **`kb = predKey` pinned**. -/
def FixedHopPinnedMirrorLenient (predKey : ByteArray) (a b : Digest8) : Prop :=
  ∃ (cb : ByteArray) (sd cd : Digest32Words),
    predKey.size < 2 ^ 64 ∧ cb.size < 2 ^ 64 ∧
    packDigest (blake3HashBytes (ofBytes predKey.data.toList)) = sd ∧
    packDigest8V05 (AddressV05.blake3Pure predKey) = a ∧ digest8OfWords sd = a ∧
    packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
    packDigest8V05 (AddressV05.blake3Pure cb) = b ∧ digest8OfWords cd = b ∧
    (readSystem (ofBytes predKey.data.toList)).ok = 1 ∧
    (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
    (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
    (cb.size < 2 ^ 35 →
      ∃ (fuel : Nat) (pb : ByteArray),
        verifyMultiStarkProofPureF fuel sd cd
          (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)

/-- Project `FixedHopPinnedMirrorLenient predKey a b` directly to `RecursionEntryMirrorLenient a b`. -/
theorem FixedHopPinnedMirrorLenient.to_recursionEntryMirrorLenient {predKey : ByteArray}
    {a b : Digest8} (h : FixedHopPinnedMirrorLenient predKey a b) :
    RecursionEntryMirrorLenient a b := by
  obtain ⟨cb, sd, cd, rest⟩ := h
  exact ⟨predKey, cb, sd, cd, rest⟩

/-- **Strict fuel-64 mirror statement of `FixedHop::verify_pinned(a, b)`**:
`RecursionEntryMirror a b` with **`kb = predKey` pinned**. -/
def FixedHopPinnedMirror (predKey : ByteArray) (a b : Digest8) : Prop :=
  ∃ (cb pb : ByteArray) (sd cd : Digest32Words),
    predKey.size < 2 ^ 64 ∧ cb.size < 2 ^ 64 ∧
    digest8OfWords sd = a ∧ digest8OfWords cd = b ∧
    verifyMultiStarkProofPure sd cd
      (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1

/-- Project `FixedHopPinnedMirror predKey a b` directly to `RecursionEntryMirror a b`. -/
theorem FixedHopPinnedMirror.to_recursionEntryMirror {predKey : ByteArray} {a b : Digest8}
    (h : FixedHopPinnedMirror predKey a b) :
    RecursionEntryMirror a b := by
  obtain ⟨cb, pb, sd, cd, rest⟩ := h
  exact ⟨predKey, cb, pb, sd, cd, rest⟩

/-! ### 4.3 `FixedHop::verify_root` top-level refinements -/

private theorem fixedHop_verify_root_noControl :
    ControlLower.hasControl NarrowFixedHop.FixedHop.verify_root.body = false := by decide +kernel

/-- **Core refinement of `FixedHop::verify_root(reserved, stmtDig)` at arbitrary sampler fuel `fuel`**
for **arbitrary** predecessor verifying key `predKey : ByteArray` (`predKey.size < 2 ^ 64`). -/
theorem verify_root_fixedHop_narrow_refinesF {fuel : Nat} {predKey : ByteArray}
    (hsz : predKey.size < 2 ^ 64) {reserved stmtDig : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn (NarrowFixedHop.W predKey) MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
      [] value heap calls)
    (hb : Refine.FieldArgsBounded calls Refine.callBound)
    (hsamp : SampleBound fuel calls) :
    reserved = (fun _ => 0) ∧
    ∃ (cb : ByteArray) (sd cd stmtW : Digest32Words),
      cb.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes predKey.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb.data.toList) = stmtW ∧
      digest8OfWords stmtW = stmtDig ∧
      packDigest8V05 (AddressV05.blake3Pure
        (ByteArray.mk (Ix.Cert.AiurCompression.compressWrapPreimage
          (AddressV05.blake3Pure predKey).hash.data.toList
          (AddressV05.blake3Pure cb).hash.data.toList).toArray)) = stmtDig ∧
      (readSystem (ofBytes predKey.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyBatchBytesCoreF fuel 1 (ofBytes predKey.data.toList)
            (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          verifyMultiStarkProofPureF fuel sd cd
            (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1) := by
  have body := fh_obsFn_function_inv (NarrowFixedHop.verify_root_lookup predKey)
    fixedHop_verify_root_noControl ob
  simp only [NarrowFixedHop.FixedHop.verify_root, List.map, List.zip] at body
  -- 1. assert_eq!(reserved, [0; 8])
  obtain ⟨_, _, _, _, csAfterRes, dRes, mtRes, dHintC, hcRes⟩ := body.letValue_inv
  obtain ⟨_, aRes, apRes⟩ := dRes.builtin_inv
  obtain ⟨_, rfl, aRes1⟩ := fh_obsArgs_cons_var aRes rfl
  obtain ⟨_, _, _, _, _, rfl, dRep0, aRes2, _⟩ := aRes1.cons_inv
  obtain ⟨_, dLit0, rfl⟩ := dRep0.repeat_inv
  obtain ⟨rfl, rfl, rfl⟩ := dLit0.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := aRes2.nil_inv
  obtain ⟨hResEq, rfl⟩ := Builtin.assertEq_inv apRes
  have hResZero : reserved = fun _ => 0 := fh_digest8_eq_zero_of_repeat hResEq
  have hmtRes := matchPattern_wildcard_inv mtRes; subst hmtRes
  -- 2. let (cidx, clen) = hint("stark.io.info", (2, 0))
  obtain ⟨cidx, clen, dRbs⟩ := fh_let_hint_pair_inv dHintC
  -- 3. let claims_bytes = StarkIO::read_byte_stream(2, cidx, clen)
  obtain ⟨cbytes, m1, csRbs, csAfterRbs, evRbs, dHashC, hsubRbs, hsubAfterRbs⟩ :=
    fh_let_read_byte_stream_inv dRbs rfl rfl
  have hsubRbsAll : csRbs ⊆ calls := fun c hc => by simp [hcRes, hsubRbs hc]
  obtain ⟨eRbs, lCl, hlClLen, hstCl⟩ := read_byte_stream_bounded evRbs (hb.mono hsubRbsAll)
  let cb : ByteArray := ⟨lCl.toArray⟩
  have hcbToList : cb.data.toList = lCl := by simp [cb]
  have hcbSize : cb.size ≤ 8 * Refine.callBound + 7 := by
    simpa [cb, ByteArray.size] using hlClLen
  have hcb64 : cb.size < 2 ^ 64 := lt_of_le_of_lt hcbSize (by decide)
  have hlCl64 : lCl.length < 2 ^ 64 := lt_of_le_of_lt hlClLen (by decide)
  -- 4. let claims_digest = Blake3::hash(claims_bytes)
  obtain ⟨cdV, m2, _, _, csAfterHashC, dHashCExpr, mtHashC, dKeyBytes, hcHashC⟩ := dHashC.letValue_inv
  obtain ⟨_, _, _, _, aHashC, evHashC, _⟩ := dHashCExpr.call_inv
  obtain ⟨_, rfl, aHashC1⟩ := fh_obsArgs_cons_var aHashC rfl
  obtain ⟨rfl, rfl, rfl⟩ := aHashC1.nil_inv
  rw [instanceName_plain_some] at evHashC
  have evHashCA := NarrowFixedHop.fixedHop_blake3_hash_to_aggr predKey evHashC
  obtain ⟨eHashC, rfl⟩ := MultiStarkSource.Aggregate.Hash.hash_spec evHashCA.erase hstCl
  have hmtHashC := matchPattern_bind_inv mtHashC; subst hmtHashC
  have hcvCl : IxVM.Refinement.Ingress.vecV (Aiur.Library.Blake3.hashModel lCl) =
      cvV (blake3HashBytes (ofBytes cb.data.toList)) := by
    rw [hcbToList, ← Refine.Aggregation.digest32ToCV_blake3HashBytes lCl hlCl64]
  -- 5. let key_bytes = FixedHop::skip_bytes(FixedHop::key_stream(0, KEY_WORDS), KEY_OFFSET)
  obtain ⟨kbytes, mKey, _, _, csAfterKey, dKeyExpr, mtKey, dHashK, hcKey⟩ := dKeyBytes.letValue_inv
  obtain ⟨_, _, _, _, aSkip, evSkip, _⟩ := dKeyExpr.call_inv
  obtain ⟨sraw, _, mStream, _, _, rfl, dStream, aSkip1, _⟩ := aSkip.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dOff, aSkip2, _⟩ := aSkip1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dOff.global_literal_inv
    (by simpa [Generic.Ty.subst] using NarrowFixedHop.constant_key_offset predKey)
  obtain ⟨rfl, rfl, rfl⟩ := aSkip2.nil_inv
  obtain ⟨_, _, _, _, aStream, evStream, _⟩ := dStream.call_inv
  obtain ⟨_, rfl, aStream1⟩ := fh_obsArgs_cons_lit aStream
  obtain ⟨_, _, _, _, _, rfl, dWords, aStream2, _⟩ := aStream1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dWords.global_literal_inv
    (by simpa [Generic.Ty.subst] using NarrowFixedHop.constant_key_words predKey)
  obtain ⟨rfl, rfl, rfl⟩ := aStream2.nil_inv
  rw [instanceName_plain_some] at evStream evSkip
  obtain ⟨eKey, -, hstKey⟩ := fixedHop_key_bytes_stream_spec hsz evStream evSkip
  have hmtKey := matchPattern_bind_inv mtKey; subst hmtKey
  -- 6. let computed_key_digest = Blake3::hash(key_bytes)
  obtain ⟨ckdV, mHashK, _, _, csAfterHashK, dHashKExpr, mtHashK, dAsKey, hcHashK⟩ := dHashK.letValue_inv
  obtain ⟨_, _, _, _, aHashK, evHashK, _⟩ := dHashKExpr.call_inv
  obtain ⟨_, rfl, aHashK1⟩ := fh_obsArgs_cons_var aHashK rfl
  obtain ⟨rfl, rfl, rfl⟩ := aHashK1.nil_inv
  rw [instanceName_plain_some] at evHashK
  have evHashKA := NarrowFixedHop.fixedHop_blake3_hash_to_aggr predKey evHashK
  obtain ⟨eHashK, rfl⟩ := MultiStarkSource.Aggregate.Hash.hash_spec evHashKA.erase hstKey
  have hmtHashK := matchPattern_bind_inv mtHashK; subst hmtHashK
  have hcvKey : IxVM.Refinement.Ingress.vecV (Aiur.Library.Blake3.hashModel predKey.data.toList) =
      cvV (blake3HashBytes (ofBytes predKey.data.toList)) := by
    rw [← Refine.Aggregation.digest32ToCV_blake3HashBytes predKey.data.toList
      (by rw [Array.length_toList]; exact hsz)]
  -- 7. assert_eq!(Blake3::pack_digest(computed_key_digest), Blake3::pack_digest(FixedHop::key_digest()))
  obtain ⟨_, mAsKey, _, _, csAfterAsKey, dAsKeyExpr, mtAsKey, dStmt, hcAsKey⟩ := dAsKey.letValue_inv
  obtain ⟨_, aAsKey, apAsKey⟩ := dAsKeyExpr.builtin_inv
  obtain ⟨_, _, mPackK1, _, _, rfl, dPackK1, aAsKey1, _⟩ := aAsKey.cons_inv
  obtain ⟨_, _, _, _, aPackK1, evPackK1, _⟩ := dPackK1.call_inv
  obtain ⟨_, rfl, aPackK1a⟩ := fh_obsArgs_cons_var aPackK1 rfl
  obtain ⟨rfl, rfl, rfl⟩ := aPackK1a.nil_inv
  obtain ⟨_, _, mPackK2, _, _, rfl, dPackK2, aAsKey2, _⟩ := aAsKey1.cons_inv
  obtain ⟨_, _, _, _, aPackK2, evPackK2, _⟩ := dPackK2.call_inv
  obtain ⟨_, _, mKd2, _, _, rfl, dKd2, aPackK2a, _⟩ := aPackK2.cons_inv
  obtain ⟨_, _, _, _, aKd2, evKd2, _⟩ := dKd2.call_inv
  obtain ⟨rfl, rfl, rfl⟩ := aKd2.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := aPackK2a.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := aAsKey2.nil_inv
  obtain ⟨-, rfl⟩ := Builtin.assertEq_inv apAsKey
  have eAsKey : Heap.Extends _ _ :=
    evPackK1.heap_extends.trans (evKd2.heap_extends.trans evPackK2.heap_extends)
  have hmtAsKey := matchPattern_wildcard_inv mtAsKey; subst hmtAsKey
  -- 8. let bytes = CompressWrap::statement_bytes(computed_key_digest, claims_digest)
  obtain ⟨bytesV, m3, _, _, csAfterStmt, dStmtExpr, mtStmt, dAssertStmt, hcStmt⟩ := dStmt.letValue_inv
  obtain ⟨_, _, _, _, aStmt, evStmt, _⟩ := dStmtExpr.call_inv
  obtain ⟨_, rfl, aStmt1⟩ := fh_obsArgs_cons_var aStmt rfl
  obtain ⟨_, rfl, aStmt2⟩ := fh_obsArgs_cons_var aStmt1 rfl
  obtain ⟨rfl, rfl, rfl⟩ := aStmt2.nil_inv
  rw [instanceName_plain_some] at evStmt
  rw [hcvKey, hcvCl] at evStmt
  obtain ⟨eStmt, hRepPre⟩ := compressWrap_statement_bytes_spec predKey evStmt
  have hmtStmt := matchPattern_bind_inv mtStmt; subst hmtStmt
  -- 9. assert_eq!(Blake3::pack_digest(Blake3::hash(bytes)), statement_digest)
  obtain ⟨_, m5, _, _, csTail, dAsStmt, mtAsStmt, dTail, hcAsStmt⟩ := dAssertStmt.letValue_inv
  obtain ⟨_, aAsStmt, apAsStmt⟩ := dAsStmt.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, dPack, aAsStmt1, _⟩ := aAsStmt.cons_inv
  obtain ⟨_, _, _, _, aPack, evPack, _⟩ := dPack.call_inv
  obtain ⟨_, _, _, _, _, rfl, dHashP, aPack1, _⟩ := aPack.cons_inv
  obtain ⟨_, _, _, _, aHashP, evHashP, _⟩ := dHashP.call_inv
  obtain ⟨_, rfl, aHashP1⟩ := fh_obsArgs_cons_var aHashP rfl
  obtain ⟨rfl, rfl, rfl⟩ := aHashP1.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := aPack1.nil_inv
  obtain ⟨_, rfl, aAsStmt2⟩ := fh_obsArgs_cons_var aAsStmt1 rfl
  obtain ⟨rfl, rfl, rfl⟩ := aAsStmt2.nil_inv
  obtain ⟨hStmtEq, rfl⟩ := Builtin.assertEq_inv apAsStmt
  subst hStmtEq
  rw [instanceName_plain_some] at evHashP evPack
  obtain ⟨lPre, hlPreEq, hstPre⟩ := hRepPre
  have hlPre64 : lPre.length < 2 ^ 64 := by
    have h84 : lPre.length = 84 := by
      have := congrArg byteListLen hlPreEq
      rw [byteListLen_ofBytes, CompressWrapSpec.statementPreimage_length] at this
      exact this.symm
    omega
  obtain ⟨ePack, hStmtWV⟩ := pack_hash_spec hstPre hlPre64
    (NarrowFixedHop.fixedHop_blake3_hash_to_aggr predKey evHashP).erase
    (fh_transfer_aggr predKey evPack).erase
  rw [← hlPreEq] at hStmtWV
  have hStmtDig :
      digest8OfWords (computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb.data.toList)) =
        stmtDig :=
    fh_digest8OfWords_of_digestWV_eq hStmtWV
  have hmtAsStmt := matchPattern_wildcard_inv mtAsStmt; subst hmtAsStmt
  -- 10. Shared `fixedHopVerifyTail`
  have hsubTail : csTail ⊆ calls := by
    intro c hc
    have h1 : c ∈ csAfterStmt := by simp [hcAsStmt, hc]
    have h2 : c ∈ csAfterAsKey := by simp [hcStmt, h1]
    have h3 : c ∈ csAfterHashK := by simp [hcAsKey, h2]
    have h4 : c ∈ csAfterKey := by simp [hcHashK, h3]
    have h5 : c ∈ csAfterHashC := by simp [hcKey, h4]
    have h6 : c ∈ csAfterRbs := by simp [hcHashC, h5]
    have h7 : c ∈ csAfterRes := hsubAfterRbs h6
    simp [hcRes, h7]
  have eKeyToM5 : Heap.Extends _ _ :=
    eHashK.trans (eAsKey.trans (eStmt.trans ePack))
  have hkbRepM5 : Refine.RepBytes m5 (ofBytes predKey.data.toList) kbytes :=
    ⟨predKey.data.toList, rfl, stream_mono eKeyToM5 hstKey⟩
  have hcbRepM5 : Refine.RepBytes m5 (ofBytes cb.data.toList) cbytes :=
    ⟨lCl, by rw [hcbToList], stream_mono (eHashC.trans (eKey.trans eKeyToM5)) hstCl⟩
  obtain ⟨-, hSysOk, hClLaxOk, hClLaxRest, hCore⟩ :=
    fixedHop_verify_tail_spec (fuel := fuel) (by rfl) hkbRepM5 (by rfl) hcbRepM5 dTail
      (hb.mono hsubTail) (hsamp.mono fun c hc => hsubTail hc)
  let sd := packDigest (blake3HashBytes (ofBytes predKey.data.toList))
  let cd := packDigest (blake3HashBytes (ofBytes cb.data.toList))
  let stmtW := computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb.data.toList)
  refine ⟨hResZero, cb, sd, cd, stmtW, hcbSize, rfl, rfl, rfl, hStmtDig,
    (packDigest8_compressWrapPreimage_eq hsz hcb64).trans hStmtDig,
    hSysOk, hClLaxOk, hClLaxRest, ?_⟩
  intro hcb35
  obtain ⟨pb, hcore⟩ := hCore hcb35
  refine ⟨pb, hcore, ?_⟩
  unfold verifyMultiStarkProofPureF
  rw [verifyMultiStarkProofWithFloorF_eq_one_iff]
  exact ⟨rfl, rfl, hcore⟩

/-- **Unconditional lenient refinement of `FixedHop::verify_root`** (arbitrary `predKey.size < 2 ^ 64`). -/
theorem verify_root_fixedHop_narrow_lenient {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64)
    {reserved stmtDig : Digest8} {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn (NarrowFixedHop.W predKey) MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
      [] value heap calls)
    (hb : Refine.FieldArgsBounded calls Refine.callBound) :
    FixedHopRootMirrorLenient predKey reserved stmtDig := by
  obtain ⟨hres, cb, sd, cd, stmtW, hcb, hsd, hcd, hstmt, hstmtDig, hpreDig, hsys, hcl, hcr, hacc⟩ :=
    verify_root_fixedHop_narrow_refinesF hsz ob hb (sampleBound_of_length calls)
  exact ⟨hres, cb, sd, cd, stmtW, hsz, lt_of_le_of_lt hcb (by decide),
    hsd, hcd, hstmt, hstmtDig, hpreDig, hsys, hcl, hcr, fun h35 =>
      let ⟨pb, _, hp⟩ := hacc h35
      ⟨calls.length + 1, pb, hp⟩⟩

/-- **Source-world lenient refinement of `FixedHop::verify_root`** through `NarrowFixedHop.Matches`. -/
theorem verify_root_fixedHop_narrow_source_lenient {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64)
    {prepared : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)}
    (hm : NarrowFixedHop.Matches predKey prepared) {reserved stmtDig : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn prepared.environment.source.world MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
      [] value heap calls)
    (hb : Refine.FieldArgsBounded calls Refine.callBound) :
    FixedHopRootMirrorLenient predKey reserved stmtDig :=
  verify_root_fixedHop_narrow_lenient hsz (hm.world_eq ▸ ob) hb

/-- **Prepared-program lenient refinement of `FixedHop::verify_root`**. -/
theorem verify_root_fixedHop_narrow_prepared_lenient {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64)
    {prepared : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)}
    (hm : NarrowFixedHop.Matches predKey prepared)
    (hres : ∀ entry, prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry →
      entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry)
    {reserved stmtDig : Digest8} {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig] value heap calls)
    (hb : Refine.FieldArgsBounded calls Refine.callBound) :
    FixedHopRootMirrorLenient predKey reserved stmtDig := by
  obtain ⟨entry, hfind, obW⟩ := hm.obsFn ob
  rw [hres entry hfind] at obW
  exact verify_root_fixedHop_narrow_lenient hsz obW hb

/-- **Known-claims dichotomy for `FixedHopRootMirrorLenient`**: given known claims `cb₀`
(`cb₀.size < 2 ^ 35`) whose `"ix/compress-wrap/v1\0"` digest with `predKey` equals `stmtDig`,
either `(predKey, cb₀)` is accepted by `verifyMultiStarkProofPureF` OR there is a concrete
256-bit BLAKE3 `StatementDigestCollision`. -/
theorem knownClaims_of_fixedHopRoot_lenient {predKey : ByteArray} {reserved stmtDig : Digest8}
    (hm : FixedHopRootMirrorLenient predKey reserved stmtDig)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hstmt₀ : digest8OfWords
      (computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb₀.data.toList)) = stmtDig) :
    (reserved = (fun _ => 0) ∧
      ∃ (fuel : Nat) (pb : ByteArray) (sd cd : Digest32Words),
        packDigest (blake3HashBytes (ofBytes predKey.data.toList)) = sd ∧
        packDigest (blake3HashBytes (ofBytes cb₀.data.toList)) = cd ∧
        verifyMultiStarkProofPureF fuel sd cd
          (ofBytes predKey.data.toList) (ofBytes cb₀.data.toList) (ofBytes pb.data.toList) = 1) ∨
      (∃ cb : ByteArray, cb ≠ cb₀ ∧
        CompressWrapSpec.StatementDigestCollision
          (ofBytes predKey.data.toList) (ofBytes cb.data.toList)
          (ofBytes predKey.data.toList) (ofBytes cb₀.data.toList)) := by
  obtain ⟨hres, cb, sd, cd, stmtW, hpk, hcb, hsd, hcd, hstmt, hstmtDig, -, -, -, -, hacc⟩ := hm
  by_cases heq : cb = cb₀
  · subst heq
    obtain ⟨fuel, pb, hp⟩ := hacc hcb₀
    exact .inl ⟨hres, fuel, pb, sd, cd, hsd, hcd, hp⟩
  · right
    exact ⟨cb, heq, fh_statementDigest_collision_of_ne hpk hcb (lt_of_lt_of_le hcb₀ (by decide)) heq
      (((congrArg digest8OfWords hstmt).trans hstmtDig).trans hstmt₀.symm)⟩

/-- **Strict fuel-64 refinement (`FixedHopRootMirror`, hitting `CompressWrapPure.verifyRootBytes = 1`)**
of `FixedHop::verify_root` with known claims `cb₀` (`cb₀.size < 2 ^ 35`). -/
theorem verify_root_fixedHop_narrow_strict64 {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64)
    {reserved stmtDig : Digest8} {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn (NarrowFixedHop.W predKey) MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
      [] value heap calls)
    (hb : Refine.FieldArgsBounded calls Refine.callBound)
    (h64 : SampleBound 64 calls)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hstmt₀ : digest8OfWords
      (computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb₀.data.toList)) = stmtDig) :
    FixedHopRootMirror predKey reserved stmtDig ∨
      (∃ cb : ByteArray, cb ≠ cb₀ ∧
        CompressWrapSpec.StatementDigestCollision
          (ofBytes predKey.data.toList) (ofBytes cb.data.toList)
          (ofBytes predKey.data.toList) (ofBytes cb₀.data.toList)) := by
  obtain ⟨hres, cb, sd, cd, stmtW, hcb, -, -, hstmt, hstmtDig, -, -, -, -, hacc⟩ :=
    verify_root_fixedHop_narrow_refinesF hsz ob hb h64
  by_cases heq : cb = cb₀
  · subst heq
    obtain ⟨pb, hcore, -⟩ := hacc hcb₀
    exact .inl ⟨hres, cb, pb, stmtW, hsz, lt_of_lt_of_le hcb₀ (by decide), hstmt, hstmtDig,
      verifyRootBytes_of_core64 hstmt hcore⟩
  · right
    exact ⟨cb, heq, fh_statementDigest_collision_of_ne hsz (lt_of_le_of_lt hcb (by decide))
      (lt_of_lt_of_le hcb₀ (by decide)) heq
      (((congrArg digest8OfWords hstmt).trans hstmtDig).trans hstmt₀.symm)⟩

/-- **Prepared-program strict fuel-64 refinement of `FixedHop::verify_root`**. -/
theorem verify_root_fixedHop_narrow_prepared_strict64 {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64)
    {prepared : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)}
    (hm : NarrowFixedHop.Matches predKey prepared)
    (hres : ∀ entry, prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry →
      entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry)
    {reserved stmtDig : Digest8} {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig] value heap calls)
    (hb : Refine.FieldArgsBounded calls Refine.callBound)
    (h64 : SampleBound 64 calls)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hstmt₀ : digest8OfWords
      (computeStatementDigest (ofBytes predKey.data.toList) (ofBytes cb₀.data.toList)) = stmtDig) :
    FixedHopRootMirror predKey reserved stmtDig ∨
      (∃ cb : ByteArray, cb ≠ cb₀ ∧
        CompressWrapSpec.StatementDigestCollision
          (ofBytes predKey.data.toList) (ofBytes cb.data.toList)
          (ofBytes predKey.data.toList) (ofBytes cb₀.data.toList)) := by
  obtain ⟨entry, hfind, obW⟩ := hm.obsFn ob
  rw [hres entry hfind] at obW
  exact verify_root_fixedHop_narrow_strict64 hsz obW hb h64 cb₀ hcb₀ hstmt₀

/-! ### 4.4 `FixedHop::verify_pinned` top-level refinements -/

private theorem fixedHop_verify_pinned_noControl :
    ControlLower.hasControl NarrowFixedHop.FixedHop.verify_pinned.body = false := by decide +kernel

/-- **Core refinement of `FixedHop::verify_pinned(a, b)` at arbitrary sampler fuel `fuel`**
for **arbitrary** predecessor verifying key `predKey : ByteArray` (`predKey.size < 2 ^ 64`). -/
theorem verify_pinned_fixedHop_narrow_refinesF {fuel : Nat} {predKey : ByteArray}
    (hsz : predKey.size < 2 ^ 64) {a b : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn (NarrowFixedHop.W predKey) MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] value heap calls)
    (hb : Refine.FieldArgsBounded calls Refine.callBound)
    (hsamp : SampleBound fuel calls) :
    ∃ (cb : ByteArray) (sd cd : Digest32Words),
      cb.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes predKey.data.toList)) = sd ∧
      packDigest8V05 (AddressV05.blake3Pure predKey) = a ∧ digest8OfWords sd = a ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      packDigest8V05 (AddressV05.blake3Pure cb) = b ∧ digest8OfWords cd = b ∧
      (readSystem (ofBytes predKey.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyMultiStarkProofPureF fuel sd cd
            (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1) := by
  have body := fh_obsFn_function_inv (NarrowFixedHop.verify_pinned_lookup predKey)
    fixedHop_verify_pinned_noControl ob
  simp only [NarrowFixedHop.FixedHop.verify_pinned, List.map, List.zip] at body
  -- 1. let key_bytes = FixedHop::skip_bytes(FixedHop::key_stream(0, KEY_WORDS), KEY_OFFSET)
  obtain ⟨kbytes, mKey, _, _, csAfterKey, dKeyExpr, mtKey, dHashK, hcKey⟩ := body.letValue_inv
  obtain ⟨_, _, _, _, aSkip, evSkip, _⟩ := dKeyExpr.call_inv
  obtain ⟨sraw, _, mStream, _, _, rfl, dStream, aSkip1, _⟩ := aSkip.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dOff, aSkip2, _⟩ := aSkip1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dOff.global_literal_inv
    (by simpa [Generic.Ty.subst] using NarrowFixedHop.constant_key_offset predKey)
  obtain ⟨rfl, rfl, rfl⟩ := aSkip2.nil_inv
  obtain ⟨_, _, _, _, aStream, evStream, _⟩ := dStream.call_inv
  obtain ⟨_, rfl, aStream1⟩ := fh_obsArgs_cons_lit aStream
  obtain ⟨_, _, _, _, _, rfl, dWords, aStream2, _⟩ := aStream1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dWords.global_literal_inv
    (by simpa [Generic.Ty.subst] using NarrowFixedHop.constant_key_words predKey)
  obtain ⟨rfl, rfl, rfl⟩ := aStream2.nil_inv
  rw [instanceName_plain_some] at evStream evSkip
  obtain ⟨eKey, -, hstKey⟩ := fixedHop_key_bytes_stream_spec hsz evStream evSkip
  have hmtKey := matchPattern_bind_inv mtKey; subst hmtKey
  -- 2. let computed_key_digest = Blake3::hash(key_bytes)
  obtain ⟨ckdV, mHashK, _, _, csAfterHashK, dHashKExpr, mtHashK, dPackKLet, hcHashK⟩ := dHashK.letValue_inv
  obtain ⟨_, _, _, _, aHashK, evHashK, _⟩ := dHashKExpr.call_inv
  obtain ⟨_, rfl, aHashK1⟩ := fh_obsArgs_cons_var aHashK rfl
  obtain ⟨rfl, rfl, rfl⟩ := aHashK1.nil_inv
  rw [instanceName_plain_some] at evHashK
  have hmtHashK := matchPattern_bind_inv mtHashK; subst hmtHashK
  -- 3. let packed_key_digest = Blake3::pack_digest(computed_key_digest)
  obtain ⟨pkdV, mPackK, _, _, csAfterPackK, dPackKExpr, mtPackK, dAsKey, hcPackK⟩ := dPackKLet.letValue_inv
  obtain ⟨_, _, _, _, aPackK, evPackK, _⟩ := dPackKExpr.call_inv
  obtain ⟨_, rfl, aPackK1⟩ := fh_obsArgs_cons_var aPackK rfl
  obtain ⟨rfl, rfl, rfl⟩ := aPackK1.nil_inv
  rw [instanceName_plain_some] at evPackK
  obtain ⟨eKeyHP, hPkdWV⟩ := pack_hash_spec hstKey (by rw [Array.length_toList]; exact hsz)
    (NarrowFixedHop.fixedHop_blake3_hash_to_aggr predKey evHashK).erase
    (fh_transfer_aggr predKey evPackK).erase
  have hmtPackK := matchPattern_bind_inv mtPackK; subst hmtPackK
  -- 4. assert_eq!(packed_key_digest, Blake3::pack_digest(FixedHop::key_digest()))
  obtain ⟨_, mAsKey, _, _, csAfterAsKey, dAsKeyExpr, mtAsKey, dAsVk, hcAsKey⟩ := dAsKey.letValue_inv
  obtain ⟨_, aAsKey, apAsKey⟩ := dAsKeyExpr.builtin_inv
  obtain ⟨_, rfl, aAsKey1⟩ := fh_obsArgs_cons_var aAsKey rfl
  obtain ⟨_, _, mPackK2, _, _, rfl, dPackK2, aAsKey2, _⟩ := aAsKey1.cons_inv
  obtain ⟨_, _, _, _, aPackK2, evPackK2, _⟩ := dPackK2.call_inv
  obtain ⟨_, _, mKd2, _, _, rfl, dKd2, aPackK2a, _⟩ := aPackK2.cons_inv
  obtain ⟨_, _, _, _, aKd2, evKd2, _⟩ := dKd2.call_inv
  obtain ⟨rfl, rfl, rfl⟩ := aKd2.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := aPackK2a.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := aAsKey2.nil_inv
  obtain ⟨-, rfl⟩ := Builtin.assertEq_inv apAsKey
  have eAsKey : Heap.Extends _ _ :=
    evKd2.heap_extends.trans evPackK2.heap_extends
  have hmtAsKey := matchPattern_wildcard_inv mtAsKey; subst hmtAsKey
  -- 5. assert_eq!(packed_key_digest, inner_vk_digest)
  obtain ⟨_, m1, _, _, csAfterVk, dVk, mtVk, dHintC, hcVk⟩ := dAsVk.letValue_inv
  obtain ⟨_, aVk, apVk⟩ := dVk.builtin_inv
  obtain ⟨_, rfl, aVk1⟩ := fh_obsArgs_cons_var aVk rfl
  obtain ⟨_, rfl, aVk2⟩ := fh_obsArgs_cons_var aVk1 rfl
  obtain ⟨rfl, rfl, rfl⟩ := aVk2.nil_inv
  obtain ⟨hVkEq, rfl⟩ := Builtin.assertEq_inv apVk
  have hVkWV : IxVM.Refinement.digest8Value a =
      digestWV (packDigest (blake3HashBytes (ofBytes predKey.data.toList))) :=
    hVkEq.symm.trans hPkdWV
  have hsdA : digest8OfWords (packDigest (blake3HashBytes (ofBytes predKey.data.toList))) = a :=
    fh_digest8OfWords_of_digestWV_eq hVkWV
  have hpkA : packDigest8V05 (AddressV05.blake3Pure predKey) = a := by
    rw [packDigest8_blake3Pure_eq predKey hsz]
    exact hsdA
  have hmtVk := matchPattern_wildcard_inv mtVk; subst hmtVk
  -- 6. let (cidx, clen) = hint("stark.io.info", (2, 0))
  obtain ⟨cidx, clen, dRbs⟩ := fh_let_hint_pair_inv dHintC
  -- 7. let claims_bytes = StarkIO::read_byte_stream(2, cidx, clen)
  obtain ⟨cbytes, m2, csRbs, csAfterRbs, evRbs, dHashC, hsubRbs, hsubAfterRbs⟩ :=
    fh_let_read_byte_stream_inv dRbs rfl rfl
  have hsubRbsAll : csRbs ⊆ calls := by
    intro c hc
    have h1 : c ∈ csAfterVk := hsubRbs hc
    have h2 : c ∈ csAfterAsKey := by simp [hcVk, h1]
    have h3 : c ∈ csAfterPackK := by simp [hcAsKey, h2]
    have h4 : c ∈ csAfterHashK := by simp [hcPackK, h3]
    have h5 : c ∈ csAfterKey := by simp [hcHashK, h4]
    simp [hcKey, h5]
  obtain ⟨eRbs, lCl, hlClLen, hstCl⟩ := read_byte_stream_bounded evRbs (hb.mono hsubRbsAll)
  let cb : ByteArray := ⟨lCl.toArray⟩
  have hcbToList : cb.data.toList = lCl := by simp [cb]
  have hcbSize : cb.size ≤ 8 * Refine.callBound + 7 := by
    simpa [cb, ByteArray.size] using hlClLen
  have hcb64 : cb.size < 2 ^ 64 := lt_of_le_of_lt hcbSize (by decide)
  have hlCl64 : lCl.length < 2 ^ 64 := lt_of_le_of_lt hlClLen (by decide)
  -- 8. let claims_digest = Blake3::hash(claims_bytes)
  obtain ⟨cdV, m3, _, _, csAfterHashC, dHashCExpr, mtHashC, dAssertCl, hcHashC⟩ := dHashC.letValue_inv
  obtain ⟨_, _, _, _, aHashC, evHashC, _⟩ := dHashCExpr.call_inv
  obtain ⟨_, rfl, aHashC1⟩ := fh_obsArgs_cons_var aHashC rfl
  obtain ⟨rfl, rfl, rfl⟩ := aHashC1.nil_inv
  rw [instanceName_plain_some] at evHashC
  have hmtHashC := matchPattern_bind_inv mtHashC; subst hmtHashC
  -- 9. assert_eq!(Blake3::pack_digest(claims_digest), claims_digest_words)
  obtain ⟨_, m4, _, _, csTail, dAsCl, mtAsCl, dTail, hcAsCl⟩ := dAssertCl.letValue_inv
  obtain ⟨_, aAsCl, apAsCl⟩ := dAsCl.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, dPackC, aAsCl1, _⟩ := aAsCl.cons_inv
  obtain ⟨_, _, _, _, aPackC, evPackC, _⟩ := dPackC.call_inv
  obtain ⟨_, rfl, aPackC1⟩ := fh_obsArgs_cons_var aPackC rfl
  obtain ⟨rfl, rfl, rfl⟩ := aPackC1.nil_inv
  obtain ⟨_, rfl, aAsCl2⟩ := fh_obsArgs_cons_var aAsCl1 rfl
  obtain ⟨rfl, rfl, rfl⟩ := aAsCl2.nil_inv
  obtain ⟨hClDigEq, rfl⟩ := Builtin.assertEq_inv apAsCl
  subst hClDigEq
  rw [instanceName_plain_some] at evPackC
  obtain ⟨eClHP, hClWV⟩ := pack_hash_spec hstCl hlCl64
    (NarrowFixedHop.fixedHop_blake3_hash_to_aggr predKey evHashC).erase
    (fh_transfer_aggr predKey evPackC).erase
  have hcdB : digest8OfWords (packDigest (blake3HashBytes (ofBytes cb.data.toList))) = b := by
    rw [hcbToList]; exact fh_digest8OfWords_of_digestWV_eq hClWV
  have hcbB : packDigest8V05 (AddressV05.blake3Pure cb) = b := by
    rw [packDigest8_blake3Pure_eq cb hcb64]; exact hcdB
  have hmtAsCl := matchPattern_wildcard_inv mtAsCl; subst hmtAsCl
  -- 10. Shared `fixedHopVerifyTail`
  have hsubTail : csTail ⊆ calls := by
    intro c hc
    have h1 : c ∈ csAfterHashC := by simp [hcAsCl, hc]
    have h2 : c ∈ csAfterRbs := by simp [hcHashC, h1]
    have h3 : c ∈ csAfterVk := hsubAfterRbs h2
    have h4 : c ∈ csAfterAsKey := by simp [hcVk, h3]
    have h5 : c ∈ csAfterPackK := by simp [hcAsKey, h4]
    have h6 : c ∈ csAfterHashK := by simp [hcPackK, h5]
    have h7 : c ∈ csAfterKey := by simp [hcHashK, h6]
    simp [hcKey, h7]
  have eKeyToM4 : Heap.Extends _ _ :=
    eKeyHP.trans (eAsKey.trans (eRbs.trans eClHP))
  have hkbRepM4 : Refine.RepBytes m4 (ofBytes predKey.data.toList) kbytes :=
    ⟨predKey.data.toList, rfl, stream_mono eKeyToM4 hstKey⟩
  have hcbRepM4 : Refine.RepBytes m4 (ofBytes cb.data.toList) cbytes :=
    ⟨lCl, by rw [hcbToList], stream_mono eClHP hstCl⟩
  obtain ⟨-, hSysOk, hClLaxOk, hClLaxRest, hCore⟩ :=
    fixedHop_verify_tail_spec (fuel := fuel) (by rfl) hkbRepM4 (by rfl) hcbRepM4 dTail
      (hb.mono hsubTail) (hsamp.mono fun c hc => hsubTail hc)
  let sd := packDigest (blake3HashBytes (ofBytes predKey.data.toList))
  let cd := packDigest (blake3HashBytes (ofBytes cb.data.toList))
  refine ⟨cb, sd, cd, hcbSize, rfl, hpkA, hsdA, rfl, hcbB, hcdB, hSysOk, hClLaxOk, hClLaxRest, ?_⟩
  intro hcb35
  obtain ⟨pb, hcore⟩ := hCore hcb35
  refine ⟨pb, ?_⟩
  unfold verifyMultiStarkProofPureF
  rw [verifyMultiStarkProofWithFloorF_eq_one_iff]
  exact ⟨rfl, rfl, hcore⟩

/-- **Unconditional lenient refinement of `FixedHop::verify_pinned`** (arbitrary `predKey.size < 2 ^ 64`). -/
theorem verify_pinned_fixedHop_narrow_lenient {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64)
    {a b : Digest8} {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn (NarrowFixedHop.W predKey) MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] value heap calls)
    (hb : Refine.FieldArgsBounded calls Refine.callBound) :
    FixedHopPinnedMirrorLenient predKey a b := by
  obtain ⟨cb, sd, cd, hcb, hsd, hka, hsda, hcd, hcbB, hcdb, hsys, hcl, hcr, hacc⟩ :=
    verify_pinned_fixedHop_narrow_refinesF hsz ob hb (sampleBound_of_length calls)
  exact ⟨cb, sd, cd, hsz, lt_of_le_of_lt hcb (by decide),
    hsd, hka, hsda, hcd, hcbB, hcdb, hsys, hcl, hcr, fun h35 =>
      let ⟨pb, hp⟩ := hacc h35
      ⟨calls.length + 1, pb, hp⟩⟩

/-- **Source-world lenient refinement of `FixedHop::verify_pinned`** through `NarrowFixedHop.Matches`. -/
theorem verify_pinned_fixedHop_narrow_source_lenient {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64)
    {prepared : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)}
    (hm : NarrowFixedHop.Matches predKey prepared) {a b : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn prepared.environment.source.world MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] value heap calls)
    (hb : Refine.FieldArgsBounded calls Refine.callBound) :
    FixedHopPinnedMirrorLenient predKey a b :=
  verify_pinned_fixedHop_narrow_lenient hsz (hm.world_eq ▸ ob) hb

/-- **Prepared-program lenient refinement of `FixedHop::verify_pinned`**. -/
theorem verify_pinned_fixedHop_narrow_prepared_lenient {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64)
    {prepared : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)}
    (hm : NarrowFixedHop.Matches predKey prepared)
    (hres : ∀ entry, prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry →
      entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry)
    {a b : Digest8} {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] value heap calls)
    (hb : Refine.FieldArgsBounded calls Refine.callBound) :
    FixedHopPinnedMirrorLenient predKey a b := by
  obtain ⟨entry, hfind, obW⟩ := hm.obsFn ob
  rw [hres entry hfind] at obW
  exact verify_pinned_fixedHop_narrow_lenient hsz obW hb

/-- **Strict fuel-64 refinement (`FixedHopPinnedMirror`)** of `FixedHop::verify_pinned` with
known claims `cb₀` (`cb₀.size < 2 ^ 35`). -/
theorem verify_pinned_fixedHop_narrow_strict64 {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64)
    {a b : Digest8} {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn (NarrowFixedHop.W predKey) MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] value heap calls)
    (hb : Refine.FieldArgsBounded calls Refine.callBound)
    (h64 : SampleBound 64 calls)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8V05 (AddressV05.blake3Pure cb₀) = b) :
    FixedHopPinnedMirror predKey a b ∨
      (∃ cb : ByteArray, cb ≠ cb₀ ∧ AddressV05.blake3Pure cb = AddressV05.blake3Pure cb₀) := by
  obtain ⟨cb, sd, cd, -, -, -, hsda, -, hcbB, hcdb, -, -, -, hacc⟩ :=
    verify_pinned_fixedHop_narrow_refinesF hsz ob hb h64
  by_cases heq : cb = cb₀
  · subst heq
    obtain ⟨pb, hp⟩ := hacc hcb₀
    rw [congrFun (congrFun (congrFun (congrFun (congrFun verifyMultiStarkProofPureF_64 sd) cd) _) _) _] at hp
    exact .inl ⟨cb, pb, sd, cd, hsz, lt_of_lt_of_le hcb₀ (by decide), hsda, hcdb, hp⟩
  · exact .inr ⟨cb, heq,
      packDigest8V05_inj (addressV05_blake3Pure_size cb) (addressV05_blake3Pure_size cb₀) (hcbB.trans hb₀.symm)⟩

/-- **Prepared-program strict fuel-64 refinement of `FixedHop::verify_pinned`**. -/
theorem verify_pinned_fixedHop_narrow_prepared_strict64 {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64)
    {prepared : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)}
    (hm : NarrowFixedHop.Matches predKey prepared)
    (hres : ∀ entry, prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry →
      entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry)
    {a b : Digest8} {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] value heap calls)
    (hb : Refine.FieldArgsBounded calls Refine.callBound)
    (h64 : SampleBound 64 calls)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8V05 (AddressV05.blake3Pure cb₀) = b) :
    FixedHopPinnedMirror predKey a b ∨
      (∃ cb : ByteArray, cb ≠ cb₀ ∧ AddressV05.blake3Pure cb = AddressV05.blake3Pure cb₀) := by
  obtain ⟨entry, hfind, obW⟩ := hm.obsFn ob
  rw [hres entry hfind] at obW
  exact verify_pinned_fixedHop_narrow_strict64 hsz obW hb h64 cb₀ hcb₀ hb₀

/-! ### 4.5 Constructive Zero-`MirrorBridge` `OuterTiling2` Bridges (Options B & C, Both Entries) -/

open Ix.Cert.ProgramBridge
open Cryptix.CertiFRI.P3 (Goldilocks)

private theorem fh_fieldArgsAt_eq_ss (name : String) (j : Nat) (cs : List (Call F)) :
    Refine.fieldArgsAt name j cs = SourceSemantics.fieldArgsAt name j cs := by
  unfold Refine.fieldArgsAt SourceSemantics.fieldArgsAt
  congr 1; funext c
  split_ifs
  · cases c.args[j]? with
    | none => rfl
    | some v => cases v <;> rfl
  · rfl

/-- **Option C (`SingleCircuit`) zero-`MirrorBridge` bridge for `FixedHop::verify_root`**:
lifts `OuterTiling2SingleSourceObsHolds` on `FixedHopKey.program predKey` directly into
`FixedHopRootMirrorLenient predKey reserved stmtDig`. -/
theorem outerTiling2SingleSourceObsHolds_to_fixedHop_root_lenient {predKey : ByteArray}
    (hsz : predKey.size < 2 ^ 64)
    (prep : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey))
    (hm : NarrowFixedHop.Matches predKey prep)
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Cryptix.CertiFRI.P3.Digest}
    {T : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hsrc : L.base.source = prep.environment.source)
    (hret : tiling2RetainedOkB Refine.retainedNames L.base = true)
    {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Cryptix.CertiFRI.P3.Digest}
    (hholds : OuterTiling2SingleSourceObsHolds L pre)
    {sel : Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
      prep.environment.assembly.instances}
    (hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel)
    (hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    {reserved stmtDig : Digest8}
    (hargs : R.args = [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig])
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    FixedHopRootMirrorLenient predKey reserved stmtDig := by
  obtain ⟨_, _, _, _, calls, _, hobs, -, -, -, -, hfb⟩ :=
    modules_obsFn_of_tiling2Single prep L hsrc hholds hfind R hname hclaims
  rw [hargs] at hobs
  have hfbRet : Refine.FieldArgsBounded calls Refine.callBound := by
    intro name hn j
    rw [fh_fieldArgsAt_eq_ss]
    exact hfb name (tiling2RetainedOkB_spec hret name hn) j
  exact verify_root_fixedHop_narrow_prepared_lenient hsz hm
    (fun entry he => by rw [hfind] at he; cases he; exact hres) hobs hfbRet

/-- **Option B (`MixedCompact`) zero-`MirrorBridge` bridge for `FixedHop::verify_root`**:
lifts `OuterTiling2MixedSourceObsHolds` on `FixedHopKey.program predKey` directly into
`FixedHopRootMirrorLenient predKey reserved stmtDig`. -/
theorem outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient {predKey : ByteArray}
    (hsz : predKey.size < 2 ^ 64)
    (prep : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey))
    (hm : NarrowFixedHop.Matches predKey prep)
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Cryptix.CertiFRI.P3.Digest}
    {T : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hsrc : L.base.source = prep.environment.source)
    (hret : tiling2RetainedOkB Refine.retainedNames L.base = true)
    {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Cryptix.CertiFRI.P3.Digest}
    (hholds : OuterTiling2MixedSourceObsHolds L pre)
    {sel : Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
      prep.environment.assembly.instances}
    (hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel)
    (hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    {reserved stmtDig : Digest8}
    (hargs : R.args = [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig])
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    FixedHopRootMirrorLenient predKey reserved stmtDig := by
  obtain ⟨_, _, _, _, calls, _, hobs, -, -, -, -, hfb⟩ :=
    modules_obsFn_of_tiling2Mixed prep L hsrc hholds hfind R hname hclaims
  rw [hargs] at hobs
  have hfbRet : Refine.FieldArgsBounded calls Refine.callBound := by
    intro name hn j
    rw [fh_fieldArgsAt_eq_ss]
    exact hfb name (tiling2RetainedOkB_spec hret name hn) j
  exact verify_root_fixedHop_narrow_prepared_lenient hsz hm
    (fun entry he => by rw [hfind] at he; cases he; exact hres) hobs hfbRet

/-- **Option C (`SingleCircuit`) zero-`MirrorBridge` bridge for `FixedHop::verify_pinned`**:
lifts `OuterTiling2SingleSourceObsHolds` on `FixedHopKey.program predKey` directly into
`FixedHopPinnedMirrorLenient predKey a b` (hence `RecursionEntryMirrorLenient a b` with
`kb = predKey` pinned). -/
theorem outerTiling2SingleSourceObsHolds_to_fixedHop_pinned_lenient {predKey : ByteArray}
    (hsz : predKey.size < 2 ^ 64)
    (prep : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey))
    (hm : NarrowFixedHop.Matches predKey prep)
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Cryptix.CertiFRI.P3.Digest}
    {T : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hsrc : L.base.source = prep.environment.source)
    (hret : tiling2RetainedOkB Refine.retainedNames L.base = true)
    {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Cryptix.CertiFRI.P3.Digest}
    (hholds : OuterTiling2SingleSourceObsHolds L pre)
    {sel : Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
      prep.environment.assembly.instances}
    (hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some sel)
    (hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    {a b : Digest8}
    (hargs : R.args = [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b])
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    FixedHopPinnedMirrorLenient predKey a b := by
  obtain ⟨_, _, _, _, calls, _, hobs, -, -, -, -, hfb⟩ :=
    modules_obsFn_of_tiling2Single prep L hsrc hholds hfind R hname hclaims
  rw [hargs] at hobs
  have hfbRet : Refine.FieldArgsBounded calls Refine.callBound := by
    intro name hn j
    rw [fh_fieldArgsAt_eq_ss]
    exact hfb name (tiling2RetainedOkB_spec hret name hn) j
  exact verify_pinned_fixedHop_narrow_prepared_lenient hsz hm
    (fun entry he => by rw [hfind] at he; cases he; exact hres) hobs hfbRet

/-- **Option B (`MixedCompact`) zero-`MirrorBridge` bridge for `FixedHop::verify_pinned`**:
lifts `OuterTiling2MixedSourceObsHolds` on `FixedHopKey.program predKey` directly into
`FixedHopPinnedMirrorLenient predKey a b` (hence `RecursionEntryMirrorLenient a b` with
`kb = predKey` pinned). -/
theorem outerTiling2MixedSourceObsHolds_to_fixedHop_pinned_lenient {predKey : ByteArray}
    (hsz : predKey.size < 2 ^ 64)
    (prep : Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey))
    (hm : NarrowFixedHop.Matches predKey prep)
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Cryptix.CertiFRI.P3.Digest}
    {T : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Goldilocks}
    (L : OuterTiling2MixedLink sys T)
    (hsrc : L.base.source = prep.environment.source)
    (hret : tiling2RetainedOkB Refine.retainedNames L.base = true)
    {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Cryptix.CertiFRI.P3.Digest}
    (hholds : OuterTiling2MixedSourceObsHolds L pre)
    {sel : Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
      prep.environment.assembly.instances}
    (hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some sel)
    (hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry)
    (R : Tiling2RootSpec L.base) (hname : R.name = sel.resolved.name)
    {a b : Digest8}
    (hargs : R.args = [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b])
    (hclaims : batchClaimsFp pre = requestClaimRows L.base.S L.base.idOf R.root) :
    FixedHopPinnedMirrorLenient predKey a b := by
  obtain ⟨_, _, _, _, calls, _, hobs, -, -, -, -, hfb⟩ :=
    modules_obsFn_of_tiling2Mixed prep L hsrc hholds hfind R hname hclaims
  rw [hargs] at hobs
  have hfbRet : Refine.FieldArgsBounded calls Refine.callBound := by
    intro name hn j
    rw [fh_fieldArgsAt_eq_ss]
    exact hfb name (tiling2RetainedOkB_spec hret name hn) j
  exact verify_pinned_fixedHop_narrow_prepared_lenient hsz hm
    (fun entry he => by rw [hfind] at he; cases he; exact hres) hobs hfbRet

end FixedHopTopLevel

/-! ## Section 5: Mechanical `#guard_msgs` Axiom Fences -/

section AxiomAudit

/-- info: 'Refine.Outer.NarrowFixedHop.fixedHop_to_narrow_subWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.NarrowFixedHop.fixedHop_to_narrow_subWorld

/-- info: 'Refine.Outer.fixedHop_key_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.fixedHop_key_bytes_spec

/-- info: 'Refine.Outer.fixedHop_key_digest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.fixedHop_key_digest_spec

/-- info: 'Refine.Outer.compressWrap_statement_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.compressWrap_statement_bytes_spec

/-- info: 'Refine.Outer.fixedHop_verify_tail_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.fixedHop_verify_tail_spec

/-- info: 'Refine.Outer.FixedHopRootMirrorLenient.to_compressWrapStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.FixedHopRootMirrorLenient.to_compressWrapStmt

/-- info: 'Refine.Outer.FixedHopRootMirrorLenient.to_byDigests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.FixedHopRootMirrorLenient.to_byDigests

/-- info: 'Refine.Outer.FixedHopPinnedMirrorLenient.to_recursionEntryMirrorLenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.FixedHopPinnedMirrorLenient.to_recursionEntryMirrorLenient

/-- info: 'Refine.Outer.FixedHopPinnedMirror.to_recursionEntryMirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.FixedHopPinnedMirror.to_recursionEntryMirror

/-- info: 'Refine.Outer.verify_root_fixedHop_narrow_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.verify_root_fixedHop_narrow_refinesF

/-- info: 'Refine.Outer.verify_root_fixedHop_narrow_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.verify_root_fixedHop_narrow_lenient

/-- info: 'Refine.Outer.verify_root_fixedHop_narrow_source_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.verify_root_fixedHop_narrow_source_lenient

/-- info: 'Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient

/-- info: 'Refine.Outer.knownClaims_of_fixedHopRoot_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.knownClaims_of_fixedHopRoot_lenient

/-- info: 'Refine.Outer.verify_root_fixedHop_narrow_strict64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.verify_root_fixedHop_narrow_strict64

/-- info: 'Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64

/-- info: 'Refine.Outer.verify_pinned_fixedHop_narrow_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.verify_pinned_fixedHop_narrow_refinesF

/-- info: 'Refine.Outer.verify_pinned_fixedHop_narrow_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.verify_pinned_fixedHop_narrow_lenient

/-- info: 'Refine.Outer.verify_pinned_fixedHop_narrow_source_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.verify_pinned_fixedHop_narrow_source_lenient

/-- info: 'Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient

/-- info: 'Refine.Outer.verify_pinned_fixedHop_narrow_strict64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.verify_pinned_fixedHop_narrow_strict64

/-- info: 'Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64

/-- info: 'Refine.Outer.outerTiling2SingleSourceObsHolds_to_fixedHop_root_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.outerTiling2SingleSourceObsHolds_to_fixedHop_root_lenient

/-- info: 'Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient

/-- info: 'Refine.Outer.outerTiling2SingleSourceObsHolds_to_fixedHop_pinned_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.outerTiling2SingleSourceObsHolds_to_fixedHop_pinned_lenient

/-- info: 'Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_pinned_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_pinned_lenient

end AxiomAudit

end Refine.Outer
