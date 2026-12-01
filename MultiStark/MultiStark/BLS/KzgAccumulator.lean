import Aiur.Modules.Frontend

/-! Deferred BLS12-381 pairing operands use the shared strict six-u128 G1 codec
(`2 × 48` compressed bytes = `6 × 16`-byte little-endian chunks). `unpack`
calls `BLS12381G1Encoding::from_chunks` → `BLS12381G1::from_bytes`, which
strictly enforces BOTH canonical on-curve coordinates AND prime-order `G1`
subgroup membership on every carried deferred accumulator pair. -/
namespace MultiStark.BLS.Source

def kzgAccumulator : Aiur.Modules.Program Nat := aiur⟦
module KzgAccumulator {
  inline fn pack(a: BLS12381G1::Point, b: BLS12381G1::Point) -> [Field;6] {
    BLS12381G1Encoding::to_chunks(a,b)
  }
  inline fn unpack(raw: [Field;6]) -> (BLS12381G1::Point,BLS12381G1::Point) {
    BLS12381G1Encoding::from_chunks(raw)
  }
}
⟧

end MultiStark.BLS.Source
