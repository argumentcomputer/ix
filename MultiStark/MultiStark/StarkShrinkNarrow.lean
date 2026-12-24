import Aiur.Modules.Frontend
import Aiur.Library.Blake3Narrow
import Aiur.Library.Option
import Aiur.Library.Field.Goldilocks
import Aiur.Artifact
import Aiur.Trace.Export
import Blake3.Pure
import MultiStark.Program
import MultiStark.Modules.ProofDeserialize
import MultiStark.Modules.SystemDeserialize
import MultiStark.Modules.VkDigest
import MultiStark.Modules.PcsMultiArity
import MultiStark.Modules.StarkIO
import MultiStark.Modules.StarkHash
import MultiStark.Modules.Mmcs
import MultiStark.Modules.StarkVerifierOuterHop
import MultiStark.Modules.Transcript
import MultiStark.Modules.Recursion
import MultiStark.Modules.CompressWrap

/-! # Narrow-tiling multi-arity outer-hop shrinker (`MultiStark.StarkShrinkNarrow`)

Composes the Track C4 4-hop `<500 KiB` Goldilocks shrinker programs using:
* `Aiur.Library.Blake3Narrow` (non-`inline` `Blake3::g_function` and factored
  `take_block` via `take_u32` / `take4_u32` so `Periodic.mixed_heap_sound` /
  `tiling_export2` can keep `Blake3::g_function` as a dedicated wide unit while
  narrow-tiling `Blake3::compress` and the rest of the recursive verifier),
* `MultiStark.Source.pcsMultiArity` (2/4/8-ary FRI folding with
  `max_log_arity ∈ {1, 2, 3}` and `log_final_poly_len ∈ {0, 8}` Horner eval),
* `MultiStark.Source.starkVerifierOuterHop` (admitting strictly the CertiFRI-proved
  pinned presets: inner binary `lb = 2, lfp = 0, mla = 1, q >= 128, qpow = 20` (`L = 5`)
  and outer multi-arity `balanced` / `ultraZk` `lb = 4, lfp = 8, mla = 3, cpow = 0,
  (q, qpow) ∈ {(58, 28), (55, 30)}` (`L ∈ {8, 10}`), with preset row budgets and
  unified unsegmented-ROM 1-shard enforcement),
* `FixedHopKey` (mirroring `MultiStark.CompressGLFixed`, embedding a
  predecessor hop's verifying key bytes and digest in fixed tables to eliminate
  in-circuit key-stream hashing on Hop 3 / Hop 4).

Existing `Pcs.lean`, `StarkVerifier.lean`, `Blake3.lean`, and pinned
`ixvm` / `aggregation` keys remain 100% untouched. -/

namespace MultiStark.StarkShrinkNarrow
open Aiur

abbrev modulus := MultiStark.modulus
abbrev F := MultiStark.F

/-- The recursive verifier entry point. -/
def recursionEntry : String := "MultiStark::verify_multi_stark_proof"
/-- The compression wrapper entry point. -/
def compressWrapEntry : String := "CompressWrap::verify_root"

/-- Library templates using non-`inline` `Blake3::g_function`. -/
def libraries : Modules.Program Nat :=
  Library.Blake3Narrow.templates.append Library.Option.declarations
    |>.append Library.Field.Goldilocks.declarations

/-- Multi-arity outer-hop recursive verifier source (`MultiStark::verify_multi_stark_proof`). -/
def recursionSource : Modules.Program Nat :=
  [Source.proofDeserialize, Source.systemDeserialize, Source.vkDigest,
    Source.pcsMultiArity, Source.starkIO, Source.starkHash, Source.mmcs,
    Source.starkVerifierOuterHop, Source.transcript, Source.recursion].foldl
    Modules.Program.append {}

/-- Multi-arity outer-hop compression wrapper source (`CompressWrap::verify_root`). -/
def compressWrapSource : Modules.Program Nat :=
  recursionSource.append Source.compressWrap

/-- Specialize `source` over native Goldilocks with `Blake3Narrow`. -/
def withLibraries (source : Modules.Program Nat) : Modules.Program F :=
  Library.Blake3Narrow.Goldilocks.program.append (Library.Option.declarations.toField F)
    |>.append Library.Field.Goldilocks.program
    |>.append (source.toField F)

/-- Native Goldilocks outer-hop recursive verifier (`MultiStark::verify_multi_stark_proof`). -/
def recursionProgram : Modules.Program F := withLibraries recursionSource

/-- Native Goldilocks outer-hop compression wrapper (`CompressWrap::verify_root`). -/
def compressWrapProgram : Modules.Program F := withLibraries compressWrapSource

/-- Source identity digest of `recursionProgram`. -/
def recursionDigest : String := aiur_eval% MultiStark.hexDigest (reprStr recursionProgram)

/-- Source identity digest of `compressWrapProgram`. -/
def compressWrapDigest : String := aiur_eval% MultiStark.hexDigest (reprStr compressWrapProgram)

/-- Compile a `StarkShrinkNarrow` program into an `.ixa` package (ungrouped by default
so `tiling_export2` sees every chip, including `Blake3::g_function`, cleanly). -/
def compileSource (source : Modules.Program F) (entry : String)
    (groups : List (String × List String) := []) (trace : Bool := true) : IO ByteArray := do
  let prepared ← IO.ofExcept (Modules.prepare source [entry])
  let exported ← IO.ofExcept prepared.exportExecution
  let (exported, circuits) ← if trace then do
      let (exported, circuits) ← Trace.exportPlanParallel modulus ZMod.val
        prepared.environment.source prepared.entries exported groups
      pure (exported, some circuits)
    else pure (exported, none)
  IO.ofExcept (Artifact.package exported modulus ZMod.val circuits)

/-- Compile the narrow-tiling outer-hop `CompressWrap::verify_root` `.ixa` package. -/
def compilePackage (trace : Bool := true)
    (groups : List (String × List String) := []) : IO ByteArray :=
  compileSource compressWrapProgram compressWrapEntry groups trace

/-- Compile the narrow-tiling outer-hop `MultiStark::verify_multi_stark_proof` `.ixa` package. -/
def compileVerifierPackage (trace : Bool := true)
    (groups : List (String × List String) := []) : IO ByteArray :=
  compileSource recursionProgram recursionEntry groups trace

/-! ## `FixedHopKey` — predecessor hop VK pinned in fixed tables

Follows `MultiStark.CompressGLFixed`: embeds a predecessor hop's verifying key
bytes (`key : ByteArray`) and its BLAKE3 digest in fixed tables, eliminating
runtime IO-channel-1 reading and BLAKE3 hashing of the predecessor key on
Hop 3 / Hop 4.

Provides two entry points:
* `FixedHop::verify_root(reserved, statement_digest)` — matches
  `CompressWrap::verify_root` (statement digest over pinned key digest and
  channel-2 claims digest).
* `FixedHop::verify_pinned(key_digest_words, claims_digest_words)` — matches
  `MultiStark::verify_multi_stark_proof` (direct 16-word public signature,
  asserting `key_digest_words` equals the pinned fixed-table key digest). -/
namespace FixedHopKey

private def template : Modules.Program Nat := aiur⟦
module FixedHop {
  -- Replaced, with every table below, by `source`.
  const KEY_WORDS: Field = 0;
  const KEY_OFFSET: Field = 0;
  table key_inputs: (Field,) {}
  table key_values: [Field; 4] {}
  map key_word(index: Field) -> [Field; 4] = key_inputs => key_values;
  table key_digest_inputs: () {}
  table key_digest_outputs: [Field; 32] {}
  map key_digest_bytes() -> [Field; 32] = key_digest_inputs => key_digest_outputs;

  fn key_stream(index: Field, remaining: Field) -> Bytes::Stream {
    match remaining {
      0 => &(Lists::Node::Nil),
      _ => {
        let w = key_word(index);
        let (b0, b1) = UInt8::from_fields(w[0], w[1]);
        let (b2, b3) = UInt8::from_fields(w[2], w[3]);
        let tail = key_stream(index + 1, remaining - 1);
        &(Lists::Node::Cons(b0, &(Lists::Node::Cons(b1,
          &(Lists::Node::Cons(b2, &(Lists::Node::Cons(b3, tail))))))))
      },
    }
  }

  fn skip_bytes(stream: Bytes::Stream, count: Field) -> Bytes::Stream {
    match count {
      0 => stream,
      _ => {
        let Lists::Node::Cons(byte, rest) = *stream;
        assert_eq!(UInt8::to_field(byte), 0, "fixed-hop key pad byte must be zero");
        skip_bytes(rest, count - 1)
      },
    }
  }

  inline fn key_digest() -> [UInt32::U32; 8] {
    let d = key_digest_bytes();
    [UInt32::from_fields([d[0], d[1], d[2], d[3]]), UInt32::from_fields([d[4], d[5], d[6], d[7]]),
     UInt32::from_fields([d[8], d[9], d[10], d[11]]), UInt32::from_fields([d[12], d[13], d[14], d[15]]),
     UInt32::from_fields([d[16], d[17], d[18], d[19]]), UInt32::from_fields([d[20], d[21], d[22], d[23]]),
     UInt32::from_fields([d[24], d[25], d[26], d[27]]), UInt32::from_fields([d[28], d[29], d[30], d[31]])]
  }

  fn verify_root(reserved: [Field; 8], statement_digest: [Field; 8]) -> () {
    assert_eq!(reserved, [0; 8], "fixed-hop wrapper reserved words must be zero");
    let (cidx, clen) = hint::<(Field, Field)>("stark.io.info", (2, 0));
    let claims_bytes = StarkIO::read_byte_stream(2, cidx, clen);
    let claims_digest = Blake3::hash(claims_bytes);
    let key_bytes = skip_bytes(key_stream(0, KEY_WORDS), KEY_OFFSET);
    let computed_key_digest = Blake3::hash(key_bytes);
    assert_eq!(Blake3::pack_digest(computed_key_digest), Blake3::pack_digest(key_digest()),
      "fixed-hop key_values digest mismatch");
    let bytes = CompressWrap::statement_bytes(computed_key_digest, claims_digest);
    assert_eq!(Blake3::pack_digest(Blake3::hash(bytes)), statement_digest,
      "fixed-hop wrapper statement digest mismatch");
    let (sys, srest) = SystemDeserialize::read_system(key_bytes);
    let Lists::Node::Nil = (*(srest));
    let (claims, crest) = StarkVerifier::read_claims(claims_bytes);
    let Lists::Node::Nil = (*(crest));
    let (idx, len) = hint::<(Field, Field)>("stark.io.info", (0, 0));
    assert_eq!(StarkVerifier::verify_batch_at(sys, idx, len, claims), 1);
    ()
  }

  fn verify_pinned(inner_vk_digest: [Field; 8], claims_digest_words: [Field; 8]) -> () {
    let key_bytes = skip_bytes(key_stream(0, KEY_WORDS), KEY_OFFSET);
    let computed_key_digest = Blake3::hash(key_bytes);
    let packed_key_digest = Blake3::pack_digest(computed_key_digest);
    assert_eq!(packed_key_digest, Blake3::pack_digest(key_digest()),
      "fixed-hop key_values digest mismatch");
    assert_eq!(packed_key_digest, inner_vk_digest,
      "fixed-hop pinned verifying key digest mismatch");
    let (cidx, clen) = hint::<(Field, Field)>("stark.io.info", (2, 0));
    let claims_bytes = StarkIO::read_byte_stream(2, cidx, clen);
    let claims_digest = Blake3::hash(claims_bytes);
    assert_eq!(Blake3::pack_digest(claims_digest), claims_digest_words,
      "fixed-hop claims digest mismatch");
    let (sys, srest) = SystemDeserialize::read_system(key_bytes);
    let Lists::Node::Nil = (*(srest));
    let (claims, crest) = StarkVerifier::read_claims(claims_bytes);
    let Lists::Node::Nil = (*(crest));
    let (idx, len) = hint::<(Field, Field)>("stark.io.info", (0, 0));
    assert_eq!(StarkVerifier::verify_batch_at(sys, idx, len, claims), 1);
    ()
  }
}
⟧

def rootEntry : String := "FixedHop::verify_root"
def pinnedEntry : String := "FixedHop::verify_pinned"

/-- Exposed alias of `template` for compile-time checking in `MultiStark.StarkShrinkNarrowCheck`. -/
def templateForCheck : Modules.Program Nat := template

/-- Instantiate the fixed-hop module with `key`'s 4-byte words, leading pad
offset, and BLAKE3 digest. -/
def source (key : ByteArray) : Modules.Program Nat :=
  let pad := (4 - key.size % 4) % 4
  let padded := (ByteArray.mk (Array.replicate pad 0)).append key
  let words := padded.size / 4
  let literal (n : Nat) : Generic.Expr Nat := .literal n
  let row (values : List Nat) : Generic.Expr Nat := .array (values.map literal)
  let digest := (Blake3.Pure.hash key).val
  let tables : List (Generic.Table Nat) := [
    ⟨"key_inputs", .tuple [.field], (List.range words).map fun i => .tuple [literal i]⟩,
    ⟨"key_values", .array .field 4, (List.range words).map fun i =>
      row ((List.range 4).map fun j => (padded.get! (4 * i + j)).toNat)⟩,
    ⟨"key_digest_inputs", .tuple [], [.tuple []]⟩,
    ⟨"key_digest_outputs", .array .field 32, [row (digest.data.toList.map (·.toNat))]⟩]
  let consts := [("KEY_WORDS", words), ("KEY_OFFSET", pad)]
  { template with modules := template.modules.map fun m =>
    { m with body := match m.body with
      | .definitions d => .definitions { d with program := { d.program with
          tables := tables
          consts := d.program.consts.map fun c =>
            match consts.find? (·.1 == c.name) with
            | some (_, v) => ⟨c.name, .literal v⟩
            | none => c } }
      | body => body } }

/-- Full Goldilocks program with `key` embedded in fixed tables. -/
def program (key : ByteArray) : Modules.Program F :=
  withLibraries (compressWrapSource.append (source key))

/-- Compile `FixedHop::verify_root` for a pinned predecessor hop key. -/
def compilePackage (key : ByteArray) (trace : Bool := true)
    (groups : List (String × List String) := []) : IO ByteArray :=
  compileSource (program key) rootEntry groups trace

/-- Compile `FixedHop::verify_pinned` for a pinned predecessor hop key. -/
def compilePinnedPackage (key : ByteArray) (trace : Bool := true)
    (groups : List (String × List String) := []) : IO ByteArray :=
  compileSource (program key) pinnedEntry groups trace

end FixedHopKey

end MultiStark.StarkShrinkNarrow
