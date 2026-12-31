import Aiur.Modules.Frontend
import Aiur.Library.U8
import Aiur.Library.U64
import Aiur.Library.U32.Goldilocks
import Aiur.Library.List
import Aiur.Library.Field
import Aiur.Library.Bytes
import Aiur.Library.Field.Goldilocks
import Aiur.Library.Field.GoldilocksExt5
import Aiur.Library.Blake2b512
import Aiur.Artifact
import Aiur.Trace.Export
import MultiStark.Modules.V7.Primitives
import MultiStark.Modules.V7.TranscriptV7
import MultiStark.Modules.V7.MmcsV7
import MultiStark.Modules.V7.PcsFriExt5
import MultiStark.Modules.V7.StarkVerifierV7
import MultiStark.Modules.V7.StarkShrinkV7
import MultiStark.Modules.V7.AggregateProgramV7
import MultiStark.FixedRootCircuit

/-! # Compiled Protocol `v7` In-Circuit Verifier, Shrinker & Aggregator Package

Composes the Goldilocks-specialized Aiur `Blake2b512`, `GoldilocksExt5`, `V7Primitives`,
`TranscriptV7`, `MmcsV7`, `PcsFriExt5`, `StarkVerifierV7`, `FixedHopV7`, `StarkShrinkV7`,
`AggregateProgramV7`, and `FixedRootCircuit` modules so `lake -d MultiStark build` builds
and `#aiur_check`s every Protocol `v7` module together.
-/
namespace MultiStark.V7
open Aiur

abbrev modulus := Library.U32.Goldilocks.modulus
abbrev F := Library.U32.Goldilocks.F

theorem u64_compatible : Library.U64.Compatible F :=
  Library.U64.compatible_of_charP F modulus (by decide)

def entryModule : Modules.Program Nat := aiur_library% (aggregateProgramV7Deps.append aggregateProgramV7) ⟦
module V7Entry {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Ext5 = [Field; 5];

  inline fn u64_to_fields(w: U64) -> [Field; 8] {
    [UInt8::to_field(w[0]), UInt8::to_field(w[1]), UInt8::to_field(w[2]), UInt8::to_field(w[3]),
     UInt8::to_field(w[4]), UInt8::to_field(w[5]), UInt8::to_field(w[6]), UInt8::to_field(w[7])]
  }

  -- Compute RFC 7693 `BLAKE2b-512("abc")` in-circuit and check all 64 bytes against the KAT.
  fn verify_blake2b_abc() -> Field {
    let m0: U64 = [UInt8::BYTE_97, UInt8::BYTE_98, UInt8::BYTE_99, UInt8::BYTE_0,
                   UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    let block: [U64; 16] = [
      m0, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO
    ];
    let got = Blake2b512::hash_single_block(Blake2b512::plain_init(), block, UInt8::BYTE_3);
    let expected: Digest64 = [
      [UInt8::BYTE_186, UInt8::BYTE_128, UInt8::BYTE_165, UInt8::BYTE_63, UInt8::BYTE_152, UInt8::BYTE_28, UInt8::BYTE_77, UInt8::BYTE_13],
      [UInt8::BYTE_106, UInt8::BYTE_39, UInt8::BYTE_151, UInt8::BYTE_182, UInt8::BYTE_159, UInt8::BYTE_18, UInt8::BYTE_246, UInt8::BYTE_233],
      [UInt8::BYTE_76, UInt8::BYTE_33, UInt8::BYTE_47, UInt8::BYTE_20, UInt8::BYTE_104, UInt8::BYTE_90, UInt8::BYTE_196, UInt8::BYTE_183],
      [UInt8::BYTE_75, UInt8::BYTE_18, UInt8::BYTE_187, UInt8::BYTE_111, UInt8::BYTE_219, UInt8::BYTE_255, UInt8::BYTE_162, UInt8::BYTE_209],
      [UInt8::BYTE_125, UInt8::BYTE_135, UInt8::BYTE_197, UInt8::BYTE_57, UInt8::BYTE_42, UInt8::BYTE_171, UInt8::BYTE_121, UInt8::BYTE_45],
      [UInt8::BYTE_194, UInt8::BYTE_82, UInt8::BYTE_213, UInt8::BYTE_222, UInt8::BYTE_69, UInt8::BYTE_51, UInt8::BYTE_204, UInt8::BYTE_149],
      [UInt8::BYTE_24, UInt8::BYTE_211, UInt8::BYTE_138, UInt8::BYTE_168, UInt8::BYTE_219, UInt8::BYTE_241, UInt8::BYTE_146, UInt8::BYTE_90],
      [UInt8::BYTE_185, UInt8::BYTE_35, UInt8::BYTE_134, UInt8::BYTE_237, UInt8::BYTE_212, UInt8::BYTE_0, UInt8::BYTE_153, UInt8::BYTE_35]
    ];
    assert_eq!(V7Primitives::digest64_eq(got, expected), 1);
    -- Also verify packed 2-round `MmcsV7::b2_compress_p` matches RFC 7693 `BLAKE2b-512("abc")` bit-for-bit.
    let zp: MmcsV7::WordP = [0, 0];
    let pblock: MmcsV7::Block128P = [
      MmcsV7::u64_to_wordp(m0), zp, zp, zp, zp, zp, zp, zp, zp, zp, zp, zp, zp, zp, zp, zp
    ];
    let got_p = MmcsV7::b2_compress_p(Blake2b512::plain_init(), pblock, 3, 1);
    assert_eq!(V7Primitives::digest64_eq(got_p, expected), 1);
    1
  }

  -- Exercise `GoldilocksExt5` 14-mul split-Karatsuba product + hinted inverse,
  -- `MmcsV7`, `TranscriptV7`, `PcsFriExt5` (contractive `CDHZ25` 187/142/136, `mla ∈ {3, 4}`, `lfp = 8`), `StarkVerifierV7`,
  -- `FixedHopV7`, `StarkShrinkV7`, and `AggregateProgramV7`.
  fn verify_v7_roundtrip(a: Ext5, b: Ext5) -> Ext5 {
    assert_eq!(verify_blake2b_abc(), 1);
    let prod = GoldilocksExt5::eg5_mul(a, b);
    let a_inv = GoldilocksExt5::eg5_inv_nonzero(a);
    let back = GoldilocksExt5::eg5_mul(prod, a_inv);
    assert_eq!(GoldilocksExt5::eg5_eq(back, b), 1);
    let h0 = TranscriptV7::init_v7_merkle_leaf();
    let node = MmcsV7::mmcs_compress(h0, h0, 0);
    let _ = MmcsV7::assert_digest64_eq(node, node);
    let (chal, _) = TranscriptV7::ch_sample_ext5(UInt64::ONE, node, UInt64::ZERO, 0, 1);
    let _ = PcsFriExt5::assert_cdhz25_params(3, 187, 0, 28, 3, 8, 0);
    let _ = PcsFriExt5::assert_cdhz25_params(3, 187, 0, 28, 4, 8, 0);
    let _ = PcsFriExt5::assert_cdhz25_params(4, 142, 0, 28, 3, 8, 0);
    let _ = PcsFriExt5::assert_cdhz25_params(4, 142, 0, 28, 4, 8, 0);
    let _ = PcsFriExt5::assert_cdhz25_params(4, 136, 0, 28, 3, 8, 0);
    let _ = PcsFriExt5::assert_max_shards_v7(4096);
    let _ = StarkVerifierV7::fixed_active_ok(1, 65536, 65536);
    let _ = AggregateProgramV7::verify_eq_check_record_flags_v10(1);
    GoldilocksExt5::eg5_add(prod, chal)
  }
}
⟧

/-- Complete Protocol `v7` module template including `TranscriptV7`, `MmcsV7`,
`PcsFriExt5`, `StarkVerifierV7`, `FixedHopV7`, `StarkShrinkV7`, and `AggregateProgramV7`. -/
def fullTemplate : Modules.Program Nat :=
  aggregateProgramV7Deps.append aggregateProgramV7 |>.append entryModule

#aiur_check fullTemplate

/-- Complete Goldilocks-specialized Protocol `v7` primitives, verifier, shrinker & aggregator Aiur program. -/
def v7Program : Modules.Program F :=
  Library.U8.source.toField F
    |>.append (Library.U64.specialize F u64_compatible)
    |>.append (Library.List.declarations.toField F)
    |>.append (Library.Field.declarations.toField F)
    |>.append (Library.Bytes.declarations.toField F)
    |>.append Library.Field.Goldilocks.program
    |>.append (Library.Field.GoldilocksExt5.declarations.toField F)
    |>.append (Library.Blake2b512.declarations.toField F)
    |>.append (primitives.toField F)
    |>.append (transcriptV7.toField F)
    |>.append (mmcsV7.toField F)
    |>.append (pcsFriExt5.toField F)
    |>.append (starkVerifierV7.toField F)
    |>.append (starkShrinkV7.toField F)
    |>.append (aggregateProgramV7.toField F)
    |>.append (entryModule.toField F)

/-- Exported reference ensuring `MultiStark.FixedRootCircuit` builds alongside `V7Program`. -/
def fixedRootVkReady : Bool := MultiStark.FixedRootCircuit.fixedRootVkOk

theorem fixedRootVkReady_true : fixedRootVkReady = true :=
  MultiStark.FixedRootCircuit.fixedRootVkOk_true

/-- Compile the Protocol `v7` verifier/shrinker/aggregator program into a certified `.ixa` package. -/
def compileV7PrimitivesPackage (trace : Bool := true) : IO ByteArray := do
  let prepared ← IO.ofExcept (Modules.prepare v7Program ["V7Entry::verify_v7_roundtrip"])
  let exported ← IO.ofExcept prepared.exportExecution
  let (exported, circuits) ← if trace then do
      let (exported, circuits) ← Trace.exportPlanParallel modulus ZMod.val
        prepared.environment.source prepared.entries exported []
      pure (exported, some circuits)
    else pure (exported, none)
  IO.ofExcept (Artifact.package exported modulus ZMod.val circuits)

end MultiStark.V7
