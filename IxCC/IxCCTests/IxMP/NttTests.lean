import IxMP.Field.NttProof

/-!
# Certified Goldilocks NTT Tests (`IxCCTests.IxMP.NttTests`)

Compile-time `#guard` tests for `IxMP.Field.Ntt`:
- `rootOfUnity` primitive-root order checks (`k = 0..8`).
- `nttInPlace` vs reference `dft` exact equality on sizes `1, 2, 4, 8, 16`.
- `inttInPlace (nttInPlace a)` round-trip on sizes `1, 2, 4, 8, 16, 64` (including `0, 1, p - 1`
  and non-canonical `UInt64` inputs).
- `polyMulNtt` vs schoolbook polynomial multiplication over `Goldilocks`.
- `#guard_msgs in #print axioms` fences on `primitive_rootOfUnity`, `nttInPlace_eq_dft`,
  `inttInPlace_nttInPlace`, and `cyclicConv_ntt`.
-/

set_option autoImplicit false

open IxMP.Field
open IxMP.Field.Ntt

namespace IxCCTests.IxMP.NttTests

private def u64Max : UInt64 := 0 - 1
private def pMinus1 : Goldilocks := ⟨Goldilocks.MOD_U64 - 1⟩
private def glP : Nat := Goldilocks.modulus

/-! ## Root-of-Unity Order Checks (`k = 0..8`) -/

#guard (List.range 9).all fun k =>
  let ω := rootOfUnity k
  let canOk := ω.val.toNat < glP
  let powFull := Goldilocks.pow ω (2 ^ k) == Goldilocks.one
  let powHalf :=
    if k == 0 then true
    else Goldilocks.pow ω (2 ^ (k - 1)) == pMinus1
  canOk && powFull && powHalf

#guard rootOfUnity 0 == Goldilocks.one
#guard rootOfUnity 1 == pMinus1
#guard Goldilocks.sqr (rootOfUnity 2) == pMinus1
#guard Goldilocks.pow (rootOfUnity 32) (2 ^ 31) == pMinus1

/-! ## Test Vector Generators -/

private def sampleVal (seed i : Nat) : Goldilocks :=
  match (seed + i) % 8 with
  | 0 => Goldilocks.zero
  | 1 => Goldilocks.one
  | 2 => pMinus1
  | 3 => ⟨Goldilocks.MOD_U64⟩       -- non-canonical `p ≡ 0`
  | 4 => ⟨u64Max⟩                   -- non-canonical `2^64 - 1`
  | 5 => ⟨UInt64.ofNat (0x123456789ABCDEF * (i + 1) + seed)⟩
  | 6 => ⟨UInt64.ofNat (0xFEDCBA987654321 * (i + 3) + 7 * seed)⟩
  | _ => ⟨UInt64.ofNat (i * i + 17 * seed + 3)⟩

private def mkVec (k seed : Nat) : Array Goldilocks :=
  Array.ofFn (n := 2 ^ k) fun i => sampleVal seed i.val

private theorem mkVec_size (k seed : Nat) : (mkVec k seed).size = 2 ^ k := by
  unfold mkVec; exact Array.size_ofFn

private def mkBoundaryVec (k : Nat) : Array Goldilocks :=
  Array.ofFn (n := 2 ^ k) fun i =>
    match i.val % 4 with
    | 0 => Goldilocks.zero
    | 1 => Goldilocks.one
    | 2 => pMinus1
    | _ => ⟨0xFFFFFFFF00000000⟩

private theorem mkBoundaryVec_size (k : Nat) : (mkBoundaryVec k).size = 2 ^ k := by
  unfold mkBoundaryVec; exact Array.size_ofFn

/-! ## `nttInPlace` vs Reference `dft` (Sizes `1, 2, 4, 8, 16`) -/

private def checkNttVsDft (k seed : Nat) : Bool :=
  let a := mkVec k seed
  nttInPlace k a (mkVec_size k seed) == dft (rootOfUnity k) a

#guard checkNttVsDft 0 0
#guard checkNttVsDft 0 2
#guard checkNttVsDft 0 3
#guard checkNttVsDft 1 0
#guard checkNttVsDft 1 5
#guard checkNttVsDft 2 1
#guard checkNttVsDft 2 7
#guard checkNttVsDft 3 2
#guard checkNttVsDft 3 11
#guard checkNttVsDft 4 3
#guard checkNttVsDft 4 19

#guard
  let a := mkBoundaryVec 4
  nttInPlace 4 a (mkBoundaryVec_size 4) == dft (rootOfUnity 4) a

/-! ## `inttInPlace (nttInPlace a)` Round-Trip (Sizes `1, 2, 4, 8, 16, 64`) -/

private def checkRoundTrip (k seed : Nat) : Bool :=
  let a := mkVec k seed
  let fa := nttInPlace k a (mkVec_size k seed)
  let rt := inttInPlace k fa (nttInPlace_size k a (mkVec_size k seed))
  rt == a.map Goldilocks.canonicalize

private def checkBoundaryRoundTrip (k : Nat) : Bool :=
  let a := mkBoundaryVec k
  let fa := nttInPlace k a (mkBoundaryVec_size k)
  let rt := inttInPlace k fa (nttInPlace_size k a (mkBoundaryVec_size k))
  rt == a.map Goldilocks.canonicalize

#guard checkRoundTrip 0 0
#guard checkRoundTrip 0 4
#guard checkRoundTrip 1 1
#guard checkRoundTrip 2 2
#guard checkRoundTrip 3 5
#guard checkRoundTrip 4 9
#guard checkRoundTrip 6 13
#guard checkBoundaryRoundTrip 0
#guard checkBoundaryRoundTrip 1
#guard checkBoundaryRoundTrip 2
#guard checkBoundaryRoundTrip 3
#guard checkBoundaryRoundTrip 4
#guard checkBoundaryRoundTrip 6

/-! ## Cyclic Convolution & `polyMulNtt` vs Schoolbook Multiplication -/

private def checkCyclicConv (k seedA seedB : Nat) : Bool :=
  let a := mkVec k seedA
  let b := mkVec k seedB
  let ha := mkVec_size k seedA
  let hb := mkVec_size k seedB
  let fa := nttInPlace k a ha
  let fb := nttInPlace k b hb
  let fc := pointwiseMul fa fb (2 ^ k) (nttInPlace_size k a ha) (nttInPlace_size k b hb)
  inttInPlace k fc (pointwiseMul_size fa fb (2 ^ k) _ _) == cyclicConv a b (2 ^ k) ha hb

#guard checkCyclicConv 0 1 2
#guard checkCyclicConv 1 2 5
#guard checkCyclicConv 2 3 7
#guard checkCyclicConv 3 4 11

private def schoolbookPolyMul (a b : Array Goldilocks) : Array Goldilocks :=
  if a.isEmpty || b.isEmpty then #[]
  else
    let outLen := a.size + b.size - 1
    Array.ofFn (n := outLen) fun k =>
      let rec go (i : Nat) (acc : Goldilocks) : Goldilocks :=
        match i with
        | 0 => acc
        | i' + 1 =>
          let acc' :=
            if hi : i' < a.size then
              if i' ≤ k.val then
                let j := k.val - i'
                if hj : j < b.size then
                  Goldilocks.add acc (Goldilocks.mul (a[i']'hi) (b[j]'hj))
                else acc
              else acc
            else acc
          go i' acc'
      go a.size Goldilocks.zero

private def polyA1 : Array Goldilocks := #[⟨1⟩, ⟨2⟩, ⟨3⟩]
private def polyB1 : Array Goldilocks := #[⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩]
private def polyA2 : Array Goldilocks :=
  #[Goldilocks.zero, pMinus1, Goldilocks.one, pMinus1, ⟨0x123456789ABCDEF⟩, ⟨Goldilocks.MOD_U64⟩]
private def polyB2 : Array Goldilocks :=
  #[pMinus1, ⟨u64Max⟩, ⟨42⟩, Goldilocks.zero, pMinus1, ⟨0xFEDCBA987654321⟩, ⟨7⟩]

#guard polyMulNtt #[] polyB1 == #[]
#guard polyMulNtt polyA1 #[] == #[]
#guard polyMulNtt #[pMinus1] #[pMinus1] == schoolbookPolyMul #[pMinus1] #[pMinus1]
#guard polyMulNtt polyA1 polyB1 == schoolbookPolyMul polyA1 polyB1
#guard polyMulNtt polyA2 polyB2 == schoolbookPolyMul polyA2 polyB2
#guard polyMulNtt (mkBoundaryVec 3) (mkVec 3 9) == schoolbookPolyMul (mkBoundaryVec 3) (mkVec 3 9)

/-! ## Axiom Fences -/

/--
info: 'IxMP.Field.Ntt.primitive_rootOfUnity' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Ntt.primitive_rootOfUnity

/--
info: 'IxMP.Field.Ntt.nttInPlace_eq_dft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Ntt.nttInPlace_eq_dft

/--
info: 'IxMP.Field.Ntt.inttInPlace_nttInPlace' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.Ntt.inttInPlace_nttInPlace

/--
info: 'IxMP.Field.Ntt.cyclicConv_ntt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Ntt.cyclicConv_ntt

end IxCCTests.IxMP.NttTests
