import IxMP.Hash.Poseidon2Proof

/-!
# Certified Poseidon2-Goldilocks Width-12 Tests (`IxCCTests.IxMP.Poseidon2Tests`)

Compile-time `#guard` functional, canonicality, padding, and avalanche/diffusion tests for
`IxMP.Hash.Poseidon2`, plus `#guard_msgs in #print axioms` fences for the top-level theorems.
-/

set_option autoImplicit false

open IxMP.Field
open IxMP.Hash.Poseidon2

namespace IxCCTests.IxMP.Poseidon2Tests

private def glP : Nat := Goldilocks.modulus
private def u64Max : UInt64 := 0 - 1

private def isCan (x : Goldilocks) : Bool := x.val.toNat < glP

private def stateCan (s : State12) : Bool :=
  isCan s.s0 && isCan s.s1 && isCan s.s2 && isCan s.s3 &&
  isCan s.s4 && isCan s.s5 && isCan s.s6 && isCan s.s7 &&
  isCan s.s8 && isCan s.s9 && isCan s.s10 && isCan s.s11

private def digestCan (d : Digest4) : Bool :=
  isCan d.d0 && isCan d.d1 && isCan d.d2 && isCan d.d3

private def glVecs : List Goldilocks :=
  [ Goldilocks.zero
  , Goldilocks.one
  , ⟨2⟩
  , ⟨7⟩
  , ⟨42⟩
  , ⟨0xFFFFFFFF⟩
  , ⟨0x123456789ABCDEF0⟩
  , ⟨Goldilocks.MOD_U64 - 1⟩
  , ⟨Goldilocks.MOD_U64⟩       -- non-canonical `p ≡ 0`
  , ⟨Goldilocks.MOD_U64 + 1⟩   -- non-canonical `p + 1 ≡ 1`
  , ⟨u64Max⟩                   -- non-canonical `2^64 - 1`
  ]

/-! ## Parameter Sanity (`defaultParams12`) -/

#guard defaultParams12.extInitRC.length == 4
#guard defaultParams12.intRC.length == 22
#guard defaultParams12.extFinalRC.length == 4
#guard defaultParams12.extInitRC.all stateCan
#guard defaultParams12.intRC.all isCan
#guard defaultParams12.extFinalRC.all stateCan
#guard stateCan defaultParams12.diag

/-! ## S-box (`sbox7`) & Linear Layers (`applyMat4`, `M_E`, `M_I`) -/

#guard glVecs.all fun x =>
  let y := sbox7 x
  isCan y && y.toNat == sbox7Spec x.toNat

private def stA : State12 :=
  ⟨⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩, ⟨10⟩, ⟨11⟩⟩

private def stB : State12 :=
  ⟨⟨0x123456789ABCDEF0⟩, ⟨Goldilocks.MOD_U64 - 1⟩, ⟨Goldilocks.MOD_U64⟩, ⟨u64Max⟩,
   ⟨0xFFFFFFFF⟩, ⟨42⟩, ⟨7⟩, ⟨0x8000000000000001⟩,
   ⟨0xCAFEBABE12345678⟩, ⟨0xDEADBEEF87654321⟩, ⟨Goldilocks.MOD_U64 + 5⟩, ⟨1⟩⟩

#guard
  let (r0, r1, r2, r3) := applyMat4 stB.s0 stB.s1 stB.s2 stB.s3
  let (e0, e1, e2, e3) := applyMat4Spec stB.s0.toNat stB.s1.toNat stB.s2.toNat stB.s3.toNat
  isCan r0 && isCan r1 && isCan r2 && isCan r3 &&
  r0.toNat == e0 && r1.toNat == e1 && r2.toNat == e2 && r3.toNat == e3

#guard
  let r := applyExternalLinear stA
  stateCan r && r.toSpec == applyExternalLinearSpec stA.toSpec

#guard
  let r := applyExternalLinear stB
  stateCan r && r.toSpec == applyExternalLinearSpec stB.toSpec

#guard
  let r := applyInternalLinear defaultDiag12 stA
  stateCan r && r.toSpec == applyInternalLinearSpec defaultDiag12.toSpec stA.toSpec

#guard
  let r := applyInternalLinear defaultDiag12 stB
  stateCan r && r.toSpec == applyInternalLinearSpec defaultDiag12.toSpec stB.toSpec

/-! ## Full Permutation (`permute`) vs `Nat`-mod-`p` Spec -/

#guard
  let r := permute defaultParams12 State12.zero
  stateCan r && r.toSpec == permuteSpec defaultParams12.toSpec State12Spec.zero

#guard
  let r := permute defaultParams12 stA
  stateCan r && r.toSpec == permuteSpec defaultParams12.toSpec stA.toSpec

#guard
  let r := permute defaultParams12 stB
  stateCan r && r.toSpec == permuteSpec defaultParams12.toSpec stB.toSpec

/-! ## Merkle `compress2to1` & Full-Digest Avalanche -/

private def digL : Digest4 := ⟨⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩⟩
private def digLFlip : Digest4 := ⟨⟨1 ^^^ 1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩⟩
private def digR : Digest4 := ⟨⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩⟩
private def digRFlip : Digest4 := ⟨⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨8 ^^^ 1⟩⟩

#guard
  let h := compress2to1 defaultParams12 digL digR
  digestCan h && h.toSpec == compress2to1Spec defaultParams12.toSpec digL.toSpec digR.toSpec

#guard
  let h0 := compress2to1 defaultParams12 digL digR
  let h1 := compress2to1 defaultParams12 digLFlip digR
  let h2 := compress2to1 defaultParams12 digL digRFlip
  h0.d0 != h1.d0 && h0.d1 != h1.d1 && h0.d2 != h1.d2 && h0.d3 != h1.d3 &&
  h0.d0 != h2.d0 && h0.d1 != h2.d1 && h0.d2 != h2.d2 && h0.d3 != h2.d3

/-! ## STARK Sponge (`spongeHash`) Padding, Spec Agreement, and Diffusion -/

private def sampleMsgs : List (List Goldilocks) :=
  [ []
  , [⟨0⟩]
  , [⟨1⟩]
  , [⟨1⟩, ⟨2⟩]
  , [⟨1⟩, ⟨2⟩, ⟨3⟩]
  , [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
  , [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩]
  , [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩]
  , [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩]
  , [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩]
  , [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩]
  , [⟨Goldilocks.MOD_U64⟩, ⟨u64Max⟩, ⟨42⟩]
  ]

#guard sampleMsgs.all fun m =>
  let h := spongeHash defaultParams12 m
  digestCan h && h.toSpec == spongeHashSpec defaultParams12.toSpec (m.map Goldilocks.toNat)

-- `1-0*` padding separates `[]` from `[0]` and `[1]` from `[1, 0]`, and 1-bit flips diffuse across
-- all 4 digest lanes.
#guard
  let hEmpty := spongeHash defaultParams12 []
  let hZero := spongeHash defaultParams12 [⟨0⟩]
  let hOne := spongeHash defaultParams12 [⟨1⟩]
  let hOneZero := spongeHash defaultParams12 [⟨1⟩, ⟨0⟩]
  hEmpty.d0 != hZero.d0 && hEmpty.d1 != hZero.d1 &&
  hEmpty.d2 != hZero.d2 && hEmpty.d3 != hZero.d3 &&
  hZero.d0 != hOne.d0 && hZero.d1 != hOne.d1 &&
  hZero.d2 != hOne.d2 && hZero.d3 != hOne.d3 &&
  hOne.d0 != hOneZero.d0 && hOne.d1 != hOneZero.d1 &&
  hOne.d2 != hOneZero.d2 && hOne.d3 != hOneZero.d3

/-! ## Axiom Fences -/

/-- info: 'IxMP.Hash.Poseidon2.permute_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Hash.Poseidon2.permute_canonical

/-- info: 'IxMP.Hash.Poseidon2.permute_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Hash.Poseidon2.permute_toNat

/-- info: 'IxMP.Hash.Poseidon2.compress2to1_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Hash.Poseidon2.compress2to1_toNat

/-- info: 'IxMP.Hash.Poseidon2.spongeHash_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Hash.Poseidon2.spongeHash_toNat

/--
info: 'IxMP.Hash.Poseidon2.defaultParams12_canonical' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Hash.Poseidon2.defaultParams12_canonical

end IxCCTests.IxMP.Poseidon2Tests
