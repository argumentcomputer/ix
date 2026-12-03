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

/-! # Compiled Protocol `v7` In-Circuit Verifier Primitives Package

Composes the Goldilocks-specialized Aiur `Blake2b512`, `GoldilocksExt5`, and
`V7Primitives` modules with flat `Field`-array test/verification entry points
so the verified Aiur compiler produces an executable + provable `.ixa` package
verifiable bit-for-bit against Rust `multi-stark` Protocol `v7` (`BLAKE2b-512`
+ `Goldilocks^5`) and provable under `V7Backend` on CPU.
-/
namespace MultiStark.V7
open Aiur

abbrev modulus := Library.U32.Goldilocks.modulus
abbrev F := Library.U32.Goldilocks.F

theorem u64_compatible : Library.U64.Compatible F :=
  Library.U64.compatible_of_charP F modulus (by decide)

def entryModule : Modules.Program Nat := aiur_library% (dependencies.append primitives) ⟦
module V7Entry {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Ext5 = [Field; 5];

  inline fn u64_to_fields(w: U64) -> [Field; 8] {
    [UInt8::to_field(w[0]), UInt8::to_field(w[1]), UInt8::to_field(w[2]), UInt8::to_field(w[3]),
     UInt8::to_field(w[4]), UInt8::to_field(w[5]), UInt8::to_field(w[6]), UInt8::to_field(w[7])]
  }

  -- Compute RFC 7693 `BLAKE2b-512("abc")` in-circuit and return its first 8 bytes
  -- plus last 8 bytes (and check all 64 bytes via `digest64_eq` against the KAT).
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
    -- Expected RFC 7693 BLAKE2b-512("abc"):
    -- ba80a53f981c4d0d 6a2797b69f12f6e9 4c212f14685ac4b7 4b12bb6fdbffa2d1
    -- 7d87c5392aab792d c252d5de4533cc95 18d38aa8dbf1925a b92386edd4009923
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
    V7Primitives::digest64_eq(got, expected)
  }

  -- Exercise `GoldilocksExt5` 14-mul split-Karatsuba product + hinted inverse
  -- AND `Blake2b512` `v7_merkle_compress` + `v7_batch_sample_ext5` in one entry.
  fn verify_v7_roundtrip(a: Ext5, b: Ext5) -> Ext5 {
    assert_eq!(verify_blake2b_abc(), 1);
    let prod = GoldilocksExt5::eg5_mul(a, b);
    let a_inv = GoldilocksExt5::eg5_inv_nonzero(a);
    let back = GoldilocksExt5::eg5_mul(prod, a_inv);
    assert_eq!(GoldilocksExt5::eg5_eq(back, b), 1);
    -- Also exercise domain-separated v7 Merkle compress & counter-mode squeeze:
    let h0 = Blake2b512::v7_merkle_leaf_init();
    let node = V7Primitives::v7_merkle_compress(h0, h0);
    let chal = V7Primitives::v7_batch_sample_ext5(UInt64::ONE, node, UInt64::ZERO);
    GoldilocksExt5::eg5_add(prod, chal)
  }
}
⟧

def fullTemplate : Modules.Program Nat :=
  dependencies.append primitives |>.append entryModule

#aiur_check fullTemplate

/-- Complete Goldilocks-specialized Protocol `v7` primitives Aiur program. -/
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
    |>.append (entryModule.toField F)

/-- Compile the Protocol `v7` primitives program into a certified `.ixa` package. -/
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
