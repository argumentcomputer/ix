import IxCCAiur.Compression.AggregatePure

open scoped Ix.Circuit
open StarkWire AggregatePure

namespace AggrAxiomMerge

/-- Count unequal coordinates without a short-circuit chain of enables. -/
@[circuit_noinline]
def wordDifferences (a b : U64Bytes) : Nat :=
  (a.b0 != b.b0).toNat + (a.b1 != b.b1).toNat + (a.b2 != b.b2).toNat +
  (a.b3 != b.b3).toNat + (a.b4 != b.b4).toNat + (a.b5 != b.b5).toNat +
  (a.b6 != b.b6).toNat + (a.b7 != b.b7).toNat

@[circuit_noinline]
def equalDigest (a b : DigestBytes) : Nat :=
  if wordDifferences a.d0 b.d0 + wordDifferences a.d1 b.d1 +
      wordDifferences a.d2 b.d2 + wordDifferences a.d3 b.d3 == 0 then 1 else 0

private theorem wordDifferences_zero (a b : U64Bytes) :
    wordDifferences a b = 0 ↔ u64BytesEq a b = 1 := by
  simp [wordDifferences, u64BytesEq, Nat.add_eq_zero_iff, and_assoc]

private theorem equalDigest_eq (a b : DigestBytes) : equalDigest a b = digestBytesEq a b := by
  simp [equalDigest, digestBytesEq, Nat.add_eq_zero_iff, wordDifferences_zero]

@[circuit_noinline]
def equalAddress : OptAddr → OptAddr → Nat
  | .none, .none => 1
  | .some a, .some b => equalDigest a b
  | _, _ => 0

private theorem equalAddress_eq (a b : OptAddr) : equalAddress a b = optAddrEq a b := by
  cases a <;> cases b <;> simp [equalAddress, optAddrEq, equalDigest_eq]

/-- All three canonical tree readers must succeed before their decoded lists are compared.
Multiplication of the Nat success flags yields one exactly when all three flags are one. -/
@[circuit_noinline]
def checkTrees (left right output : DigestBytes) (lb rb ob : ByteList) : Nat :=
  let l := aggrCheckCanonicalTree left lb
  let r := aggrCheckCanonicalTree right rb
  let o := aggrCheckCanonicalTree output ob
  if l.ok * r.ok * o.ok == 1 then aggrAssertUnion l.val r.val o.val else 0

@[circuit_noinline]
def checkRoots (left right output : DigestBytes) (lb rb ob : ByteList) : Nat :=
  if equalDigest left right == 1 then equalDigest left output
  else checkTrees left right output lb rb ob

@[circuit_noinline]
def verify (left right output : OptAddr) (lb rb ob : ByteList) : Nat :=
  match left, right, output with
  | .none, r, o => equalAddress r o
  | .some l, .none, o => equalAddress (.some l) o
  | .some _, .some _, .none => 0
  | .some l, .some r, .some o => checkRoots l r o lb rb ob

private theorem validPair (x y : Nat) : x * y = 1 ↔ x = 1 ∧ y = 1 :=
  ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩,
    fun ⟨hx, hy⟩ => by simp [hx, hy]⟩

theorem aggrAssertAxiomsMerge_eq_verify (left right output : OptAddr) (lb rb ob : ByteList) :
    aggrAssertAxiomsMerge left right output lb rb ob = verify left right output lb rb ob := by
  cases left <;> cases right <;> cases output <;>
    simp [aggrAssertAxiomsMerge, verify, checkRoots, checkTrees, equalAddress_eq, equalDigest_eq, optAddrEq,
      validPair, and_assoc]

/-- info: 'AggrAxiomMerge.aggrAssertAxiomsMerge_eq_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrAssertAxiomsMerge_eq_verify

end AggrAxiomMerge
