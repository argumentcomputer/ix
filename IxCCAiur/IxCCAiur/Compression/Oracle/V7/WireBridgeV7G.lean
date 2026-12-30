import IxCCAiur.Compression.Oracle.V7.CompressWrapPureV7G
import CryptixProofs.CertiFRI.P3.GoldilocksExt5
import CryptixProofs.CertiFRI.P3.GoldilocksExt5Model
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinnedMulti
import Ix.Cert.V7.Transcript

/-! # Protocol `v7` / `v7-zk` Wire Bridge (`Oracle.V7.WireBridgeV7G`)

Connects the Protocol `v7` oracle-parametric verifier mirror (`CompressWrapPureV7G`) to
`Cryptix.CertiFRI.P3.GoldilocksExt5`, `Cryptix.CertiFRI.P3.Fp5Model`, `Cryptix.CertiFRI.P3.V7` transcript soundness,
`Ix.Crypto.Blake2b512.Digest64` / `Ix.Cert.V7.V7Domain`, and the `Cryptix.CertiFRI.P3.GoldilocksExt5`
Horner-FRI and Endpoint-1 `Digest64` QROM-Q1 soundness theorems:

1. **`GoldilocksExt5` (`Fp[X] / (X^5 - 3)`) wire conversion:**
   `Ext5Gl`, `Ext5Ok`, `ext5GlOf`, `toFp5`, `eq_ext5GlOf_of_toFp5`, operation preservation
   (`zero`, `one`, `add`, `sub`, `neg`, `mul`, `inv?`, `embed`, `basis`), `Fp5Model` bridges,
   and equivalence of the 14-mul split-Karatsuba formula from
   `Aiur.Library.Field.GoldilocksExt5.eg5_mul` with `Fp5Model.mul`.
2. **`Digest64` / `BLAKE2b-512` wire conversion:**
   `U64Limbs`, `Digest64Limbs` matching `Aiur.Library.Blake2b512` (`8 × 8` bytes), round-trip
   bridges between `Digest64Limbs`, `Cryptix.CertiFRI.P3.Digest64`, and `Ix.Crypto.Blake2b512.Digest64`,
   exact equality of all 14 non-plain `V7Domain.personalList` tags with
   `Cryptix.CertiFRI.P3.V7.Blake2bDomain.personalBytes`, and `V7KeyedInput` domain-separation injectivity.
3. **Trace consistency & polymorphic soundness bridge:**
   Preservation of `TraceConsistent` and `AllV7BatchQueries` across `v7VerifyShardG`,
   `v7VerifyBatchG`, and `v7VerifyRootG`, plus `v7VerifyBatchG_sound_bridge` (polymorphic in
   `floorOk : V7Params → Bool` and `shardCapOk : ExtDegree → Nat → Bool` so CDHZ25 retunes such as
   `185 → 187`, `140 → 142`, and `1000 → 4096` require zero edits) and concrete Endpoint-1
   `Digest64` soundness bridges directly instantiating
   `Cryptix.CertiFRI.P3.GoldilocksExt5.soundness_verifyBatch` and
   `Cryptix.CertiFRI.P3.GoldilocksExt5.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_ep1_digest64`
   / `qrom_soundness_v7_ep1_128_of_model`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`;
standard axioms `[propext, Classical.choice, Quot.sound]` only. -/

set_option autoImplicit false

namespace Oracle.V7.WireBridgeV7G

open Aiur (SourceValue)
open Oracle.V7.CompressWrapPureV7G
open Cryptix.CertiFRI.P3 (Digest64 Goldilocks GoldilocksExt5 Fp5Model GoldilocksField)
open Cryptix.CertiFRI.P3.V7
open Ix.Cert.V7 (ExtDegree V7Params V7Domain)

/-! ## Section 1: `GoldilocksExt5` (`Fp[X] / (X^5 - 3)`) Wire Conversion -/

/-- Natural-number wire tuple for a `GoldilocksExt5` element (`c0 + c1*X + c2*X^2 + c3*X^3 + c4*X^4`). -/
@[ext]
structure Ext5Gl where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Every coordinate is a canonical Goldilocks representative `< p`. -/
def Ext5Ok (x : Ext5Gl) : Prop :=
  x.c0 < Goldilocks.order ∧
  x.c1 < Goldilocks.order ∧
  x.c2 < Goldilocks.order ∧
  x.c3 < Goldilocks.order ∧
  x.c4 < Goldilocks.order

/-- Encode `GoldilocksExt5` as canonical `Ext5Gl` naturals. -/
def ext5GlOf (x : GoldilocksExt5) : Ext5Gl :=
  ⟨x.c0.toNat, x.c1.toNat, x.c2.toNat, x.c3.toNat, x.c4.toNat⟩

/-- Strictly canonical decode from `Ext5Gl` to `GoldilocksExt5` (rejects any limb `≥ p`). -/
def toFp5 (x : Ext5Gl) : Option GoldilocksExt5 :=
  if x.c0 < Goldilocks.order ∧ x.c1 < Goldilocks.order ∧ x.c2 < Goldilocks.order ∧
     x.c3 < Goldilocks.order ∧ x.c4 < Goldilocks.order then
    GoldilocksExt5.ofCanonical? x.c0.toUInt64 x.c1.toUInt64 x.c2.toUInt64
      x.c3.toUInt64 x.c4.toUInt64
  else none

/-- Represent `Ext5Gl` as an in-circuit `Ext5 = [Field; 5]` `SourceValue F`. -/
def ext5V (x : Ext5Gl) : SourceValue F :=
  .tuple [.field (x.c0 : F), .field (x.c1 : F), .field (x.c2 : F),
          .field (x.c3 : F), .field (x.c4 : F)]

/-- Base Goldilocks arithmetic helpers on `Nat`. -/
def glMod : Nat := Goldilocks.order
def glAdd (a b : Nat) : Nat := (a + b) % glMod
def glSub (a b : Nat) : Nat := (a + (glMod - b % glMod)) % glMod
def glNeg (a : Nat) : Nat := if a % glMod = 0 then 0 else glMod - a % glMod
def glMul (a b : Nat) : Nat := (a * b) % glMod

def ext5GlZero : Ext5Gl := ⟨0, 0, 0, 0, 0⟩
def ext5GlOne : Ext5Gl := ⟨1, 0, 0, 0, 0⟩
def ext5GlEmbed (a : Nat) : Ext5Gl := ⟨a % glMod, 0, 0, 0, 0⟩

def ext5GlAdd (a b : Ext5Gl) : Ext5Gl :=
  ⟨glAdd a.c0 b.c0, glAdd a.c1 b.c1, glAdd a.c2 b.c2, glAdd a.c3 b.c3, glAdd a.c4 b.c4⟩

def ext5GlSub (a b : Ext5Gl) : Ext5Gl :=
  ⟨glSub a.c0 b.c0, glSub a.c1 b.c1, glSub a.c2 b.c2, glSub a.c3 b.c3, glSub a.c4 b.c4⟩

def ext5GlNeg (a : Ext5Gl) : Ext5Gl :=
  ⟨glNeg a.c0, glNeg a.c1, glNeg a.c2, glNeg a.c3, glNeg a.c4⟩

/-- Schoolbook product modulo `X^5 - 3` on `Ext5Gl`. -/
def ext5GlMul (a b : Ext5Gl) : Ext5Gl :=
  let s0 := glMul a.c0 b.c0
  let s1 := glAdd (glMul a.c0 b.c1) (glMul a.c1 b.c0)
  let s2 := glAdd (glAdd (glMul a.c0 b.c2) (glMul a.c1 b.c1)) (glMul a.c2 b.c0)
  let s3 := glAdd (glAdd (glAdd (glMul a.c0 b.c3) (glMul a.c1 b.c2)) (glMul a.c2 b.c1))
    (glMul a.c3 b.c0)
  let s4 := glAdd (glAdd (glAdd (glAdd (glMul a.c0 b.c4) (glMul a.c1 b.c3)) (glMul a.c2 b.c2))
    (glMul a.c3 b.c1)) (glMul a.c4 b.c0)
  let s5 := glAdd (glAdd (glAdd (glMul a.c1 b.c4) (glMul a.c2 b.c3)) (glMul a.c3 b.c2))
    (glMul a.c4 b.c1)
  let s6 := glAdd (glAdd (glMul a.c2 b.c4) (glMul a.c3 b.c3)) (glMul a.c4 b.c2)
  let s7 := glAdd (glMul a.c3 b.c4) (glMul a.c4 b.c3)
  let s8 := glMul a.c4 b.c4
  ⟨glAdd s0 (glMul 3 s5), glAdd s1 (glMul 3 s6), glAdd s2 (glMul 3 s7), glAdd s3 (glMul 3 s8), s4⟩

/-- Inverse on `Ext5Gl` delegating to `GoldilocksExt5.inv?`. -/
def ext5GlInv? (a : Ext5Gl) : Option Ext5Gl :=
  (toFp5 a).bind fun x => (GoldilocksExt5.inv? x).map ext5GlOf

/-- Basis list `(c0, c1, c2, c3, c4)` matching `GoldilocksExt5.toBasis`. -/
def ext5GlBasis (a : Ext5Gl) : Array Nat :=
  #[a.c0, a.c1, a.c2, a.c3, a.c4]

private theorem toUInt64_toNat_of_lt_order {n : Nat} (hn : n < Goldilocks.order) :
    n.toUInt64.toNat = n := by
  have hp : Goldilocks.order < 2 ^ 64 := by unfold Goldilocks.order; decide
  show n % 2 ^ 64 = n
  exact Nat.mod_eq_of_lt (Nat.lt_trans hn hp)

private theorem ofCanonical?_toUInt64 {n : Nat} (hn : n < Goldilocks.order) :
    Goldilocks.ofCanonical? n.toUInt64 =
      some ⟨n.toUInt64, by rw [UInt64.lt_iff_toNat_lt, toUInt64_toNat_of_lt_order hn]; exact hn⟩ := by
  unfold Goldilocks.ofCanonical?
  have hlt : n.toUInt64 < (0xFFFFFFFF00000001 : UInt64) := by
    rw [UInt64.lt_iff_toNat_lt, toUInt64_toNat_of_lt_order hn]
    exact hn
  simp [hlt]

private theorem gl_toNat_eq_of_ofCanonical? {w : UInt64} {g : Goldilocks}
    (h : Goldilocks.ofCanonical? w = some g) : g.toNat = w.toNat := by
  unfold Goldilocks.ofCanonical? at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h; rfl
  · cases h

theorem ext5GlOf_ok (x : GoldilocksExt5) : Ext5Ok (ext5GlOf x) :=
  ⟨Goldilocks.toNat_lt_order x.c0, Goldilocks.toNat_lt_order x.c1,
   Goldilocks.toNat_lt_order x.c2, Goldilocks.toNat_lt_order x.c3,
   Goldilocks.toNat_lt_order x.c4⟩

theorem toFp5_ext5GlOf (x : GoldilocksExt5) : toFp5 (ext5GlOf x) = some x := by
  unfold toFp5 ext5GlOf
  have hok : x.c0.toNat < Goldilocks.order ∧ x.c1.toNat < Goldilocks.order ∧
      x.c2.toNat < Goldilocks.order ∧ x.c3.toNat < Goldilocks.order ∧
      x.c4.toNat < Goldilocks.order := ext5GlOf_ok x
  simp only [hok, GoldilocksExt5.ofCanonical?]
  have hword (g : Goldilocks) : g.toNat.toUInt64 = g.val := by
    apply UInt64.toNat_inj.mp
    rw [toUInt64_toNat_of_lt_order (Goldilocks.toNat_lt_order g)]
    rfl
  simp only [hword]
  have hc (g : Goldilocks) : Goldilocks.ofCanonical? g.val = some g := by
    unfold Goldilocks.ofCanonical?
    simp only [g.canonical, ↓reduceDIte]
  rw [hc x.c0, hc x.c1, hc x.c2, hc x.c3, hc x.c4]
  simp only [and_self, ↓reduceIte]

theorem eq_ext5GlOf_of_toFp5 {x : Ext5Gl} {y : GoldilocksExt5} (h : toFp5 x = some y) :
    x = ext5GlOf y := by
  unfold toFp5 at h
  split at h
  · next hok =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := hok
    unfold GoldilocksExt5.ofCanonical? at h
    rw [ofCanonical?_toUInt64 h0, ofCanonical?_toUInt64 h1, ofCanonical?_toUInt64 h2,
        ofCanonical?_toUInt64 h3, ofCanonical?_toUInt64 h4] at h
    simp only [Option.some.injEq] at h
    subst h
    ext <;> dsimp [ext5GlOf, Goldilocks.toNat] <;> exact (toUInt64_toNat_of_lt_order ‹_›).symm
  · cases h

theorem toFp5_ok {x : Ext5Gl} {y : GoldilocksExt5} (h : toFp5 x = some y) : Ext5Ok x := by
  rw [eq_ext5GlOf_of_toFp5 h]
  exact ext5GlOf_ok y

theorem toFp5_of_ok {x : Ext5Gl} (hx : Ext5Ok x) : ∃ y, toFp5 x = some y ∧ x = ext5GlOf y := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hx
  refine ⟨⟨⟨x.c0.toUInt64, by rw [UInt64.lt_iff_toNat_lt, toUInt64_toNat_of_lt_order h0]; exact h0⟩,
           ⟨x.c1.toUInt64, by rw [UInt64.lt_iff_toNat_lt, toUInt64_toNat_of_lt_order h1]; exact h1⟩,
           ⟨x.c2.toUInt64, by rw [UInt64.lt_iff_toNat_lt, toUInt64_toNat_of_lt_order h2]; exact h2⟩,
           ⟨x.c3.toUInt64, by rw [UInt64.lt_iff_toNat_lt, toUInt64_toNat_of_lt_order h3]; exact h3⟩,
           ⟨x.c4.toUInt64, by rw [UInt64.lt_iff_toNat_lt, toUInt64_toNat_of_lt_order h4]; exact h4⟩⟩, ?_, ?_⟩
  · unfold toFp5
    simp only [h0, h1, h2, h3, h4, and_self, ↓reduceIte, GoldilocksExt5.ofCanonical?,
      ofCanonical?_toUInt64]
  · ext <;> dsimp [ext5GlOf, Goldilocks.toNat] <;> exact (toUInt64_toNat_of_lt_order ‹_›).symm

private theorem gl_toZMod_eq_natCast (g : Goldilocks) :
    Goldilocks.toZMod g = ((g.toNat : Nat) : GoldilocksField) := rfl

private theorem zmod_val_eq_toNat (g : Goldilocks) : (Goldilocks.toZMod g).val = g.toNat := by
  rw [gl_toZMod_eq_natCast]
  exact ZMod.val_natCast_of_lt (Goldilocks.toNat_lt_order g)

private theorem ext5GlOf_toZMod (x : GoldilocksExt5) :
    (ext5GlOf x).c0 = (Goldilocks.toZMod x.c0).val ∧
    (ext5GlOf x).c1 = (Goldilocks.toZMod x.c1).val ∧
    (ext5GlOf x).c2 = (Goldilocks.toZMod x.c2).val ∧
    (ext5GlOf x).c3 = (Goldilocks.toZMod x.c3).val ∧
    (ext5GlOf x).c4 = (Goldilocks.toZMod x.c4).val :=
  ⟨(zmod_val_eq_toNat x.c0).symm, (zmod_val_eq_toNat x.c1).symm,
   (zmod_val_eq_toNat x.c2).symm, (zmod_val_eq_toNat x.c3).symm,
   (zmod_val_eq_toNat x.c4).symm⟩

private theorem glAdd_eq_val (a b : Goldilocks) :
    glAdd a.toNat b.toNat = (Goldilocks.toZMod (a.add b)).val := by
  change glAdd a.toNat b.toNat = (Goldilocks.toZMod (a + b)).val
  rw [Goldilocks.toZMod_add, gl_toZMod_eq_natCast, gl_toZMod_eq_natCast, ← Nat.cast_add,
      ZMod.val_natCast]
  rfl

private theorem glSub_eq_val (a b : Goldilocks) :
    glSub a.toNat b.toNat = (Goldilocks.toZMod (a.sub b)).val := by
  change glSub a.toNat b.toNat = (Goldilocks.toZMod (a - b)).val
  rw [Goldilocks.toZMod_sub, gl_toZMod_eq_natCast, gl_toZMod_eq_natCast]
  have hb := Goldilocks.toNat_lt_order b
  have hcast : ((glSub a.toNat b.toNat : Nat) : GoldilocksField) =
      (a.toNat : GoldilocksField) - (b.toNat : GoldilocksField) := by
    unfold glSub glMod
    rw [Nat.mod_eq_of_lt hb, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.le_of_lt hb)]
    have hp : (Goldilocks.order : GoldilocksField) = 0 := ZMod.natCast_self Goldilocks.order
    rw [hp, zero_sub]
    ring
  rw [← hcast, ZMod.val_natCast_of_lt (show glSub a.toNat b.toNat < Goldilocks.order from
    Nat.mod_lt _ (by unfold glMod Goldilocks.order; decide))]

private theorem glNeg_eq_val (a : Goldilocks) :
    glNeg a.toNat = (Goldilocks.toZMod a.neg).val := by
  change glNeg a.toNat = (Goldilocks.toZMod (-a)).val
  rw [Goldilocks.toZMod_neg, gl_toZMod_eq_natCast]
  have ha := Goldilocks.toNat_lt_order a
  unfold glNeg glMod
  rw [Nat.mod_eq_of_lt ha]
  by_cases h0 : a.toNat = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hlt : Goldilocks.order - a.toNat < Goldilocks.order := by omega
    have hcast : ((Goldilocks.order - a.toNat : Nat) : GoldilocksField) = -(a.toNat : GoldilocksField) := by
      rw [Nat.cast_sub (Nat.le_of_lt ha), ZMod.natCast_self, zero_sub]
    rw [← hcast, ZMod.val_natCast_of_lt hlt]

private theorem glMul_eq_val (a b : Goldilocks) :
    glMul a.toNat b.toNat = (Goldilocks.toZMod (a.mul b)).val := by
  change glMul a.toNat b.toNat = (Goldilocks.toZMod (a * b)).val
  rw [Goldilocks.toZMod_mul, gl_toZMod_eq_natCast, gl_toZMod_eq_natCast, ← Nat.cast_mul,
      ZMod.val_natCast]
  rfl

private theorem glAdd_cast (a b : Nat) :
    ((glAdd a b : Nat) : GoldilocksField) = (a : GoldilocksField) + (b : GoldilocksField) := by
  unfold glAdd glMod; rw [ZMod.natCast_mod, Nat.cast_add]

private theorem glMul_cast (a b : Nat) :
    ((glMul a b : Nat) : GoldilocksField) = (a : GoldilocksField) * (b : GoldilocksField) := by
  unfold glMul glMod; rw [ZMod.natCast_mod, Nat.cast_mul]

private theorem gl_lt_order_add (a b : Nat) : glAdd a b < Goldilocks.order :=
  Nat.mod_lt _ (by unfold glMod Goldilocks.order; decide)

private theorem ext5Gl_eq_ext5GlOf_of_cast {x : Ext5Gl} {y : GoldilocksExt5}
    (hx : Ext5Ok x)
    (h0 : (x.c0 : GoldilocksField) = Goldilocks.toZMod y.c0)
    (h1 : (x.c1 : GoldilocksField) = Goldilocks.toZMod y.c1)
    (h2 : (x.c2 : GoldilocksField) = Goldilocks.toZMod y.c2)
    (h3 : (x.c3 : GoldilocksField) = Goldilocks.toZMod y.c3)
    (h4 : (x.c4 : GoldilocksField) = Goldilocks.toZMod y.c4) :
    x = ext5GlOf y := by
  obtain ⟨o0, o1, o2, o3, o4⟩ := hx
  ext
  · dsimp [ext5GlOf]; rw [← ZMod.val_natCast_of_lt o0, h0, zmod_val_eq_toNat]
  · dsimp [ext5GlOf]; rw [← ZMod.val_natCast_of_lt o1, h1, zmod_val_eq_toNat]
  · dsimp [ext5GlOf]; rw [← ZMod.val_natCast_of_lt o2, h2, zmod_val_eq_toNat]
  · dsimp [ext5GlOf]; rw [← ZMod.val_natCast_of_lt o3, h3, zmod_val_eq_toNat]
  · dsimp [ext5GlOf]; rw [← ZMod.val_natCast_of_lt o4, h4, zmod_val_eq_toNat]

theorem toFp5_zero : toFp5 ext5GlZero = some GoldilocksExt5.zero := by
  have h : ext5GlZero = ext5GlOf GoldilocksExt5.zero := rfl
  rw [h, toFp5_ext5GlOf]

theorem toFp5_one : toFp5 ext5GlOne = some GoldilocksExt5.one := by
  have h : ext5GlOne = ext5GlOf GoldilocksExt5.one := rfl
  rw [h, toFp5_ext5GlOf]

theorem toFp5_embed (a : Goldilocks) :
    toFp5 (ext5GlEmbed a.toNat) = some (GoldilocksExt5.embed a) := by
  have h : ext5GlEmbed a.toNat = ext5GlOf (GoldilocksExt5.embed a) := by
    ext <;> simp [ext5GlEmbed, ext5GlOf, GoldilocksExt5.embed, glMod,
      Nat.mod_eq_of_lt (Goldilocks.toNat_lt_order a)] <;> rfl
  rw [h, toFp5_ext5GlOf]

theorem toFp5_add (a b : GoldilocksExt5) :
    toFp5 (ext5GlAdd (ext5GlOf a) (ext5GlOf b)) = some (GoldilocksExt5.add a b) := by
  have heq : ext5GlAdd (ext5GlOf a) (ext5GlOf b) = ext5GlOf (GoldilocksExt5.add a b) := by
    ext <;> dsimp [ext5GlAdd, ext5GlOf, GoldilocksExt5.add] <;>
      rw [glAdd_eq_val, zmod_val_eq_toNat]
  rw [heq, toFp5_ext5GlOf]

theorem toFp5_sub (a b : GoldilocksExt5) :
    toFp5 (ext5GlSub (ext5GlOf a) (ext5GlOf b)) = some (GoldilocksExt5.sub a b) := by
  have heq : ext5GlSub (ext5GlOf a) (ext5GlOf b) = ext5GlOf (GoldilocksExt5.sub a b) := by
    ext <;> dsimp [ext5GlSub, ext5GlOf, GoldilocksExt5.sub] <;>
      rw [glSub_eq_val, zmod_val_eq_toNat]
  rw [heq, toFp5_ext5GlOf]

theorem toFp5_neg (a : GoldilocksExt5) :
    toFp5 (ext5GlNeg (ext5GlOf a)) = some (GoldilocksExt5.neg a) := by
  have heq : ext5GlNeg (ext5GlOf a) = ext5GlOf (GoldilocksExt5.neg a) := by
    ext <;> dsimp [ext5GlNeg, ext5GlOf, GoldilocksExt5.neg] <;>
      rw [glNeg_eq_val, zmod_val_eq_toNat]
  rw [heq, toFp5_ext5GlOf]

theorem toFp5_mul (a b : GoldilocksExt5) :
    toFp5 (ext5GlMul (ext5GlOf a) (ext5GlOf b)) = some (GoldilocksExt5.mul a b) := by
  have hok : Ext5Ok (ext5GlMul (ext5GlOf a) (ext5GlOf b)) :=
    ⟨gl_lt_order_add _ _, gl_lt_order_add _ _, gl_lt_order_add _ _,
     gl_lt_order_add _ _, gl_lt_order_add _ _⟩
  have hmod := GoldilocksExt5.toModel_mul a b
  have heq : ext5GlMul (ext5GlOf a) (ext5GlOf b) = ext5GlOf (GoldilocksExt5.mul a b) := by
    refine ext5Gl_eq_ext5GlOf_of_cast hok ?_ ?_ ?_ ?_ ?_
    · change _ = (GoldilocksExt5.toModel (a * b)).c0
      rw [hmod]
      change _ = (Fp5Model.mul a.toModel b.toModel).c0
      simp only [ext5GlMul, ext5GlOf, glAdd_cast, glMul_cast, Fp5Model.mul,
        GoldilocksExt5.toModel, gl_toZMod_eq_natCast, Nat.cast_ofNat]
    · change _ = (GoldilocksExt5.toModel (a * b)).c1
      rw [hmod]
      change _ = (Fp5Model.mul a.toModel b.toModel).c1
      simp only [ext5GlMul, ext5GlOf, glAdd_cast, glMul_cast, Fp5Model.mul,
        GoldilocksExt5.toModel, gl_toZMod_eq_natCast, Nat.cast_ofNat]
    · change _ = (GoldilocksExt5.toModel (a * b)).c2
      rw [hmod]
      change _ = (Fp5Model.mul a.toModel b.toModel).c2
      simp only [ext5GlMul, ext5GlOf, glAdd_cast, glMul_cast, Fp5Model.mul,
        GoldilocksExt5.toModel, gl_toZMod_eq_natCast, Nat.cast_ofNat]
    · change _ = (GoldilocksExt5.toModel (a * b)).c3
      rw [hmod]
      change _ = (Fp5Model.mul a.toModel b.toModel).c3
      simp only [ext5GlMul, ext5GlOf, glAdd_cast, glMul_cast, Fp5Model.mul,
        GoldilocksExt5.toModel, gl_toZMod_eq_natCast, Nat.cast_ofNat]
    · change _ = (GoldilocksExt5.toModel (a * b)).c4
      rw [hmod]
      change _ = (Fp5Model.mul a.toModel b.toModel).c4
      simp only [ext5GlMul, ext5GlOf, glAdd_cast, glMul_cast, Fp5Model.mul,
        GoldilocksExt5.toModel, gl_toZMod_eq_natCast]
  rw [heq, toFp5_ext5GlOf]

theorem toFp5_inv? (a : GoldilocksExt5) :
    (ext5GlInv? (ext5GlOf a)).bind toFp5 = GoldilocksExt5.inv? a := by
  have hmap : ∀ o : Option GoldilocksExt5, (o.map ext5GlOf).bind toFp5 = o := by
    intro o
    cases o with
    | none => rfl
    | some y => exact toFp5_ext5GlOf y
  have h1 : ext5GlInv? (ext5GlOf a) = (GoldilocksExt5.inv? a).map ext5GlOf := by
    change (toFp5 (ext5GlOf a)).bind (fun x => (GoldilocksExt5.inv? x).map ext5GlOf) =
      (GoldilocksExt5.inv? a).map ext5GlOf
    rw [toFp5_ext5GlOf]
    exact Option.bind_some a (fun x => (GoldilocksExt5.inv? x).map ext5GlOf)
  exact (congrArg (fun o => o.bind toFp5) h1).trans (hmap (GoldilocksExt5.inv? a))

theorem ext5Gl_basis_eq (a : GoldilocksExt5) :
    ext5GlBasis (ext5GlOf a) = (GoldilocksExt5.toBasis a).map Goldilocks.toNat := by
  unfold ext5GlBasis ext5GlOf GoldilocksExt5.toBasis
  simp

/-- Exact algebraic equivalence of the 14-mul split-Karatsuba formula in
`Aiur.Library.Field.GoldilocksExt5.eg5_mul` with `Fp5Model.mul` modulo `X^5 - 3`. -/
theorem eg5_karatsuba_eq_fp5Mul (a b : Fp5Model) :
    let p0 := a.c0 * b.c0
    let p1 := a.c1 * b.c1
    let p01 := (a.c0 + a.c1) * (b.c0 + b.c1) - p0 - p1
    let q0 := a.c2 * b.c2
    let q1 := a.c3 * b.c3
    let q2 := a.c4 * b.c4
    let q01 := (a.c2 + a.c3) * (b.c2 + b.c3) - q0 - q1
    let q02 := (a.c2 + a.c4) * (b.c2 + b.c4) - q0 - q2
    let q12 := (a.c3 + a.c4) * (b.c3 + b.c4) - q1 - q2
    let s0 := a.c0 + a.c2
    let s1 := a.c1 + a.c3
    let s2 := a.c4
    let t0 := b.c0 + b.c2
    let t1 := b.c1 + b.c3
    let t2 := b.c4
    let r0 := s0 * t0
    let r1 := s1 * t1
    let r01 := (s0 + s1) * (t0 + t1) - r0 - r1
    let r02 := (s0 + s2) * (t0 + t2) - r0 - q2
    let r12 := (s1 + s2) * (t1 + t2) - r1 - q2
    let m0 := r0 - p0 - q0
    let m1 := r01 - p01 - q01
    let m2 := (r02 + r1) - p1 - (q02 + q1)
    let m3 := r12 - q12
    let c0 := p0
    let c1 := p01
    let c2 := p1 + m0
    let c3 := m1
    let c4 := m2 + q0
    let c5 := m3 + q01
    let c6 := q02 + q1
    let c7 := q12
    let c8 := q2
    (⟨c0 + 3 * c5, c1 + 3 * c6, c2 + 3 * c7, c3 + 3 * c8, c4⟩ : Fp5Model) = a * b := by
  change _ = Fp5Model.mul a b
  ext <;> dsimp only [Fp5Model.mul] <;> ring

/-- Field cardinality and characteristic-not-two exported from `CryptixProofs.CertiFRI`. -/
theorem fp5_card_eq : Fintype.card Fp5Model = Goldilocks.order ^ 5 :=
  Fp5Model.card_fp5Model

theorem fp5_two_ne_zero : (2 : Fp5Model) ≠ 0 :=
  Fp5Model.two_ne_zero

/-! ## Section 2: `Digest64` / `BLAKE2b-512` Wire Conversion Matching `Aiur.Library.Blake2b512` -/

/-- 8 little-endian byte limbs matching `Aiur.Library.Blake2b512`'s `U64 = [U8; 8]`. -/
@[ext]
structure U64Limbs where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat
  b6 : Nat
  b7 : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

def U64LimbsOk (w : U64Limbs) : Prop :=
  w.b0 < 256 ∧ w.b1 < 256 ∧ w.b2 < 256 ∧ w.b3 < 256 ∧
  w.b4 < 256 ∧ w.b5 < 256 ∧ w.b6 < 256 ∧ w.b7 < 256

/-- 8 `U64` words matching `Aiur.Library.Blake2b512`'s `Digest64 = [U64; 8]` (64 bytes). -/
@[ext]
structure Digest64Limbs where
  w0 : U64Limbs
  w1 : U64Limbs
  w2 : U64Limbs
  w3 : U64Limbs
  w4 : U64Limbs
  w5 : U64Limbs
  w6 : U64Limbs
  w7 : U64Limbs
  deriving BEq, DecidableEq, Repr, Inhabited

def Digest64LimbsOk (d : Digest64Limbs) : Prop :=
  U64LimbsOk d.w0 ∧ U64LimbsOk d.w1 ∧ U64LimbsOk d.w2 ∧ U64LimbsOk d.w3 ∧
  U64LimbsOk d.w4 ∧ U64LimbsOk d.w5 ∧ U64LimbsOk d.w6 ∧ U64LimbsOk d.w7

def u64LimbsOf (w : UInt64) : U64Limbs :=
  ⟨w.toUInt8.toNat, (w >>> 8).toUInt8.toNat, (w >>> 16).toUInt8.toNat, (w >>> 24).toUInt8.toNat,
   (w >>> 32).toUInt8.toNat, (w >>> 40).toUInt8.toNat, (w >>> 48).toUInt8.toNat, (w >>> 56).toUInt8.toNat⟩

def u64LimbsToUInt64 (w : U64Limbs) : UInt64 :=
  w.b0.toUInt8.toUInt64
    ||| (w.b1.toUInt8.toUInt64 <<< 8)
    ||| (w.b2.toUInt8.toUInt64 <<< 16)
    ||| (w.b3.toUInt8.toUInt64 <<< 24)
    ||| (w.b4.toUInt8.toUInt64 <<< 32)
    ||| (w.b5.toUInt8.toUInt64 <<< 40)
    ||| (w.b6.toUInt8.toUInt64 <<< 48)
    ||| (w.b7.toUInt8.toUInt64 <<< 56)

theorem u64LimbsOf_ok (w : UInt64) : U64LimbsOk (u64LimbsOf w) :=
  ⟨UInt8.toNat_lt _, UInt8.toNat_lt _, UInt8.toNat_lt _, UInt8.toNat_lt _,
   UInt8.toNat_lt _, UInt8.toNat_lt _, UInt8.toNat_lt _, UInt8.toNat_lt _⟩

theorem u64LimbsToUInt64_of (w : UInt64) : u64LimbsToUInt64 (u64LimbsOf w) = w := by
  unfold u64LimbsToUInt64 u64LimbsOf
  simp only [UInt8.ofNat_toNat]
  exact word64_of_shift_bytes_v7 w

theorem u64LimbsOf_toUInt64 {w : U64Limbs} (hw : U64LimbsOk w) :
    u64LimbsOf (u64LimbsToUInt64 w) = w := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := w
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hw
  have hbit (j : Nat) :
      (u64LimbsToUInt64 ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩).toNat.testBit j =
        (if j < 8 then b0.testBit j
         else if j < 16 then b1.testBit (j - 8)
         else if j < 24 then b2.testBit (j - 16)
         else if j < 32 then b3.testBit (j - 24)
         else if j < 40 then b4.testBit (j - 32)
         else if j < 48 then b5.testBit (j - 40)
         else if j < 56 then b6.testBit (j - 48)
         else if j < 64 then b7.testBit (j - 56)
         else false) := by
    have hlim (n k : Nat) (hn : n < 256) (hk : k ≤ 56) :
        (n.toUInt8.toUInt64 <<< k.toUInt64).toNat.testBit j =
          (decide (k ≤ j ∧ j < k + 8) && n.testBit (j - k)) := by
      have hkNat : k.toUInt64.toNat = k := by show k % 2 ^ 64 = k; omega
      have hnNat : n.toUInt8.toNat = n := by show n % 256 = n; exact Nat.mod_eq_of_lt hn
      simp only [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, hnNat, hkNat,
        show k % 64 = k by omega, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      by_cases h1 : j < 64
      · by_cases h2 : k ≤ j
        · by_cases h3 : j < k + 8
          · simp [h1, h2, h3]
          · have hnb : n.testBit (j - k) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (show 256 ≤ 2 ^ (j - k) from
                Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))))
            simp [h1, h2, h3, hnb]
        · simp [h1, h2]
      · have hnot : ¬ (k ≤ j ∧ j < k + 8) := fun h => h1 (by omega)
        simp [h1, hnot]
    unfold u64LimbsToUInt64
    simp only [UInt64.toNat_or, Nat.testBit_or]
    have e0 : b0.toUInt8.toUInt64.toNat.testBit j = (decide (0 ≤ j ∧ j < 8) && b0.testBit j) := by
      simpa using hlim b0 0 h0 (by decide)
    rw [e0,
        show (8 : UInt64) = (8 : Nat).toUInt64 from rfl, hlim b1 8 h1 (by decide),
        show (16 : UInt64) = (16 : Nat).toUInt64 from rfl, hlim b2 16 h2 (by decide),
        show (24 : UInt64) = (24 : Nat).toUInt64 from rfl, hlim b3 24 h3 (by decide),
        show (32 : UInt64) = (32 : Nat).toUInt64 from rfl, hlim b4 32 h4 (by decide),
        show (40 : UInt64) = (40 : Nat).toUInt64 from rfl, hlim b5 40 h5 (by decide),
        show (48 : UInt64) = (48 : Nat).toUInt64 from rfl, hlim b6 48 h6 (by decide),
        show (56 : UInt64) = (56 : Nat).toUInt64 from rfl, hlim b7 56 h7 (by decide)]
    have hdecF (k : Nat) (h : ¬(k ≤ j ∧ j < k + 8)) : decide (k ≤ j ∧ j < k + 8) = false :=
      decide_eq_false h
    have hdecT (k : Nat) (h : k ≤ j ∧ j < k + 8) : decide (k ≤ j ∧ j < k + 8) = true :=
      decide_eq_true h
    by_cases h8 : j < 8
    · rw [hdecT 0 (by omega), hdecF 8 (by omega), hdecF 16 (by omega), hdecF 24 (by omega),
          hdecF 32 (by omega), hdecF 40 (by omega), hdecF 48 (by omega), hdecF 56 (by omega)]
      simp [h8]
    · by_cases h16 : j < 16
      · rw [hdecF 0 (by omega), hdecT 8 (by omega), hdecF 16 (by omega), hdecF 24 (by omega),
            hdecF 32 (by omega), hdecF 40 (by omega), hdecF 48 (by omega), hdecF 56 (by omega)]
        simp [h8, h16]
      · by_cases h24 : j < 24
        · rw [hdecF 0 (by omega), hdecF 8 (by omega), hdecT 16 (by omega), hdecF 24 (by omega),
              hdecF 32 (by omega), hdecF 40 (by omega), hdecF 48 (by omega), hdecF 56 (by omega)]
          simp [h8, h16, h24]
        · by_cases h32 : j < 32
          · rw [hdecF 0 (by omega), hdecF 8 (by omega), hdecF 16 (by omega), hdecT 24 (by omega),
                hdecF 32 (by omega), hdecF 40 (by omega), hdecF 48 (by omega), hdecF 56 (by omega)]
            simp [h8, h16, h24, h32]
          · by_cases h40 : j < 40
            · rw [hdecF 0 (by omega), hdecF 8 (by omega), hdecF 16 (by omega), hdecF 24 (by omega),
                  hdecT 32 (by omega), hdecF 40 (by omega), hdecF 48 (by omega), hdecF 56 (by omega)]
              simp [h8, h16, h24, h32, h40]
            · by_cases h48 : j < 48
              · rw [hdecF 0 (by omega), hdecF 8 (by omega), hdecF 16 (by omega), hdecF 24 (by omega),
                    hdecF 32 (by omega), hdecT 40 (by omega), hdecF 48 (by omega), hdecF 56 (by omega)]
                simp [h8, h16, h24, h32, h40, h48]
              · by_cases h56 : j < 56
                · rw [hdecF 0 (by omega), hdecF 8 (by omega), hdecF 16 (by omega), hdecF 24 (by omega),
                      hdecF 32 (by omega), hdecF 40 (by omega), hdecT 48 (by omega), hdecF 56 (by omega)]
                  simp [h8, h16, h24, h32, h40, h48, h56]
                · by_cases h64 : j < 64
                  · rw [hdecF 0 (by omega), hdecF 8 (by omega), hdecF 16 (by omega), hdecF 24 (by omega),
                        hdecF 32 (by omega), hdecF 40 (by omega), hdecF 48 (by omega), hdecT 56 (by omega)]
                    simp [h8, h16, h24, h32, h40, h48, h56, h64]
                  · rw [hdecF 0 (by omega), hdecF 8 (by omega), hdecF 16 (by omega), hdecF 24 (by omega),
                        hdecF 32 (by omega), hdecF 40 (by omega), hdecF 48 (by omega), hdecF 56 (by omega)]
                    simp [h8, h16, h24, h32, h40, h48, h56, h64]
  have hextract (k b : Nat) (hk : k < 64) (hb : b < 256)
      (hmatch : ∀ t, t < 8 →
        (u64LimbsToUInt64 ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩).toNat.testBit (k + t) = b.testBit t) :
      ((u64LimbsToUInt64 ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩) >>> k.toUInt64).toUInt8.toNat = b := by
    apply Nat.eq_of_testBit_eq
    intro t
    have hkNat : k.toUInt64.toNat = k := by show k % 2 ^ 64 = k; omega
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hkNat,
      show k % 64 = k by omega, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases ht : t < 8
    · simpa [ht] using hmatch t ht
    · have hnb : b.testBit t = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (show 256 ≤ 2 ^ t from
          Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))))
      simp [ht, hnb]
  ext
  · simpa [u64LimbsOf] using hextract 0 b0 (by decide) h0 (fun t ht => by
      rw [hbit]; simp [ht])
  · simpa [u64LimbsOf] using hextract 8 b1 (by decide) h1 (fun t ht => by
      rw [hbit]; simp [show ¬ 8 + t < 8 by omega, show 8 + t < 16 by omega])
  · simpa [u64LimbsOf] using hextract 16 b2 (by decide) h2 (fun t ht => by
      rw [hbit]; simp [show ¬ 16 + t < 8 by omega, show ¬ 16 + t < 16 by omega,
        show 16 + t < 24 by omega])
  · simpa [u64LimbsOf] using hextract 24 b3 (by decide) h3 (fun t ht => by
      rw [hbit]; simp [show ¬ 24 + t < 8 by omega, show ¬ 24 + t < 16 by omega,
        show ¬ 24 + t < 24 by omega, show 24 + t < 32 by omega])
  · simpa [u64LimbsOf] using hextract 32 b4 (by decide) h4 (fun t ht => by
      rw [hbit]; simp [show ¬ 32 + t < 8 by omega, show ¬ 32 + t < 16 by omega,
        show ¬ 32 + t < 24 by omega, show ¬ 32 + t < 32 by omega,
        show 32 + t < 40 by omega])
  · simpa [u64LimbsOf] using hextract 40 b5 (by decide) h5 (fun t ht => by
      rw [hbit]; simp [show ¬ 40 + t < 8 by omega, show ¬ 40 + t < 16 by omega,
        show ¬ 40 + t < 24 by omega, show ¬ 40 + t < 32 by omega,
        show ¬ 40 + t < 40 by omega, show 40 + t < 48 by omega])
  · simpa [u64LimbsOf] using hextract 48 b6 (by decide) h6 (fun t ht => by
      rw [hbit]; simp [show ¬ 48 + t < 8 by omega, show ¬ 48 + t < 16 by omega,
        show ¬ 48 + t < 24 by omega, show ¬ 48 + t < 32 by omega,
        show ¬ 48 + t < 40 by omega, show ¬ 48 + t < 48 by omega,
        show 48 + t < 56 by omega])
  · simpa [u64LimbsOf] using hextract 56 b7 (by decide) h7 (fun t ht => by
      rw [hbit]; simp [show ¬ 56 + t < 8 by omega, show ¬ 56 + t < 16 by omega,
        show ¬ 56 + t < 24 by omega, show ¬ 56 + t < 32 by omega,
        show ¬ 56 + t < 40 by omega, show ¬ 56 + t < 48 by omega,
        show ¬ 56 + t < 56 by omega, show 56 + t < 64 by omega])

def digest64LimbsOf (d : Digest64) : Digest64Limbs :=
  ⟨u64LimbsOf d.w0, u64LimbsOf d.w1, u64LimbsOf d.w2, u64LimbsOf d.w3,
   u64LimbsOf d.w4, u64LimbsOf d.w5, u64LimbsOf d.w6, u64LimbsOf d.w7⟩

def digest64LimbsToP3 (d : Digest64Limbs) : Digest64 :=
  ⟨u64LimbsToUInt64 d.w0, u64LimbsToUInt64 d.w1, u64LimbsToUInt64 d.w2, u64LimbsToUInt64 d.w3,
   u64LimbsToUInt64 d.w4, u64LimbsToUInt64 d.w5, u64LimbsToUInt64 d.w6, u64LimbsToUInt64 d.w7⟩

def digest64P3ToIx (d : Digest64) : Ix.Crypto.Blake2b512.Digest64 :=
  ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩

def digest64IxToP3 (d : Ix.Crypto.Blake2b512.Digest64) : Digest64 :=
  ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩

def digest64LimbsToIx (d : Digest64Limbs) : Ix.Crypto.Blake2b512.Digest64 :=
  digest64P3ToIx (digest64LimbsToP3 d)

theorem digest64LimbsOf_ok (d : Digest64) : Digest64LimbsOk (digest64LimbsOf d) :=
  ⟨u64LimbsOf_ok _, u64LimbsOf_ok _, u64LimbsOf_ok _, u64LimbsOf_ok _,
   u64LimbsOf_ok _, u64LimbsOf_ok _, u64LimbsOf_ok _, u64LimbsOf_ok _⟩

theorem digest64LimbsToP3_of (d : Digest64) : digest64LimbsToP3 (digest64LimbsOf d) = d := by
  cases d
  simp only [digest64LimbsToP3, digest64LimbsOf, u64LimbsToUInt64_of]

theorem digest64LimbsOf_toP3 {d : Digest64Limbs} (hd : Digest64LimbsOk d) :
    digest64LimbsOf (digest64LimbsToP3 d) = d := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hd
  cases d
  simp only [digest64LimbsOf, digest64LimbsToP3,
    u64LimbsOf_toUInt64 h0, u64LimbsOf_toUInt64 h1, u64LimbsOf_toUInt64 h2, u64LimbsOf_toUInt64 h3,
    u64LimbsOf_toUInt64 h4, u64LimbsOf_toUInt64 h5, u64LimbsOf_toUInt64 h6, u64LimbsOf_toUInt64 h7]

theorem digest64P3_ix_roundtrip (d : Digest64) :
    digest64IxToP3 (digest64P3ToIx d) = d := rfl

theorem digest64Ix_p3_roundtrip (d : Ix.Crypto.Blake2b512.Digest64) :
    digest64P3ToIx (digest64IxToP3 d) = d := rfl

theorem digest64P3_toBytes_eq_ix (d : Digest64) :
    d.toBytes = (digest64P3ToIx d).toBytes := rfl

/-- Map all 14 non-plain `Cryptix.CertiFRI.P3.V7.Blake2bDomain` tags to `Ix.Cert.V7.V7Domain`. -/
def v7DomainOfP3 : Blake2bDomain → Option V7Domain
  | .plain                      => none
  | .v7MerkleLeaf               => some .v7MerkleLeaf
  | .v7MerkleCompress           => some .v7MerkleCompress
  | .v7TranscriptAbsorbSingle   => some .v7TranscriptAbsorbSingle
  | .v7TranscriptSqueezeSingle  => some .v7TranscriptSqueezeSingle
  | .v7TranscriptAbsorbBatch    => some .v7TranscriptAbsorbBatch
  | .v7TranscriptSqueezeBatch   => some .v7TranscriptSqueezeBatch
  | .v7VerifyingKey             => some .v7VerifyingKey
  | .v7ZkMerkleLeaf             => some .v7ZkMerkleLeaf
  | .v7ZkMerkleCompress         => some .v7ZkMerkleCompress
  | .v7ZkTranscriptAbsorbSingle => some .v7ZkTranscriptAbsorbSingle
  | .v7ZkTranscriptSqueezeSingle => some .v7ZkTranscriptSqueezeSingle
  | .v7ZkTranscriptAbsorbBatch  => some .v7ZkTranscriptAbsorbBatch
  | .v7ZkTranscriptSqueezeBatch => some .v7ZkTranscriptSqueezeBatch
  | .v7ZkVerifyingKey           => some .v7ZkVerifyingKey
  | _                           => none

/-- Exact 16-byte padded `personal` agreement across `Cryptix.CertiFRI.P3` and `Ix.Cert.V7`. -/
theorem v7Domain_personal_word64_agree (d : Blake2bDomain) (dIx : V7Domain)
    (h : v7DomainOfP3 d = some dIx) :
    Cryptix.CertiFRI.P3.LittleEndian.word64 d.personalBytes 0 =
      Ix.Crypto.Blake2b512.word64 dIx.personal 0 ∧
    Cryptix.CertiFRI.P3.LittleEndian.word64 d.personalBytes 8 =
      Ix.Crypto.Blake2b512.word64 dIx.personal 8 := by
  cases d <;> simp [v7DomainOfP3] at h <;> subst h <;> decide

/-- `V7KeyedInput` domain separation: distinct domains always yield distinct initial states. -/
theorem v7KeyedInput_domain_injective {k₁ k₂ : V7KeyedInput}
    (h : k₁.1.initState = k₂.1.initState) : k₁.1 = k₂.1 :=
  v7_domain_initState_injective h

/-- `V7KeyedInput` absorb and squeeze inputs never share an initial chaining state. -/
theorem v7KeyedInput_absorb_squeeze_disjoint {k₁ k₂ : V7KeyedInput}
    (h1 : k₁.1.isAbsorb = true) (h2 : k₂.1.isSqueeze = true) :
    k₁.1.initState ≠ k₂.1.initState :=
  v7_domains_disjoint.1 k₁.1 k₂.1 h1 (Or.inl h2)

/-- `V7KeyedInput` transparent (`v7`) and ZK (`v7-zk`) inputs never share an initial chaining state. -/
theorem v7KeyedInput_zk_transparent_disjoint {k₁ k₂ : V7KeyedInput}
    (h1 : k₁.1.isV7 = true) (h2 : k₂.1.isV7Zk = true) :
    k₁.1.initState ≠ k₂.1.initState :=
  v7_domains_disjoint.2.1 k₁.1 k₂.1 h1 h2

/-! ## Section 3: Trace Consistency & Polymorphic Soundness Bridge -/

theorem v7VerifyShardG_traceConsistent (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) (s : V7ShardProof)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    TraceConsistent G (v7VerifyShardGWithLog G zk params c s).2 ∧
    AllV7BatchQueries (v7VerifyShardGWithLog G zk params c s).2 := by
  have ht := v7VerifyShardGWithLog_tracksV7 G zk params c s habs hsqz
  exact ⟨ht.consistent, ht.allBatch⟩

theorem v7VerifyBatchG_traceConsistent (floorOk : V7Params → Bool)
    (shardCapOk : ExtDegree → Nat → Bool) (G : V7ByteOracleFn) (proof : V7BatchProof) :
    TraceConsistent G (v7VerifyBatchGWithLogWith floorOk shardCapOk G proof).2 ∧
    AllV7BatchQueries (v7VerifyBatchGWithLogWith floorOk shardCapOk G proof).2 := by
  have ht := v7VerifyBatchGWithLogWith_tracksV7 floorOk shardCapOk G proof
  exact ⟨ht.consistent, ht.allBatch⟩

theorem v7VerifyRootG_traceConsistent (floorOk : V7Params → Bool)
    (shardCapOk : ExtDegree → Nat → Bool) (G : V7ByteOracleFn)
    (headerBytes : ByteArray) (expectedVk expectedClaim : Digest64) (proof : V7BatchProof) :
    TraceConsistent G
      (v7VerifyRootGWithLogWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof).2 ∧
    AllV7BatchQueries
      (v7VerifyRootGWithLogWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof).2 := by
  have ht := v7VerifyRootGWithLogWith_tracksV7 floorOk shardCapOk G headerBytes expectedVk
    expectedClaim proof
  exact ⟨ht.consistent, ht.allBatch⟩

/-- Extract `floorOk proof.params = true`, `shardCapOk proof.extDegree proof.shards.length = true`,
and ZK salt/shape compliance from any accepted `v7VerifyBatchGWith` run. -/
theorem v7VerifyBatchGWith_policy_of_accept {floorOk : V7Params → Bool}
    {shardCapOk : ExtDegree → Nat → Bool} {G : V7ByteOracleFn} {proof : V7BatchProof}
    (hacc : v7VerifyBatchGWith floorOk shardCapOk G proof = true) :
    floorOk proof.params = true ∧
    shardCapOk proof.extDegree proof.shards.length = true ∧
    (proof.zk = true → proof.fixedOuterShape = true ∧ proof.saltBytes = Ix.Cert.V7.zkLeafSaltBytes.toUInt8) ∧
    (proof.zk = false → proof.saltBytes = 0) := by
  unfold v7VerifyBatchGWith at hacc
  by_cases hpol : v7BatchPolicyOkWith floorOk shardCapOk proof = true
  · unfold v7BatchPolicyOkWith at hpol
    simp only [Bool.and_eq_true] at hpol
    refine ⟨hpol.1.1, hpol.1.2, ?_, ?_⟩
    · intro hzk; simpa [hzk] using hpol.2
    · intro hzk; simpa [hzk] using hpol.2
  · have hpf : v7BatchPolicyOkWith floorOk shardCapOk proof = false := Bool.eq_false_iff.mpr hpol
    simp [hpf] at hacc

/-- **Polymorphic Protocol `v7` / `v7-zk` soundness bridge** for accepted `v7VerifyBatchGWith` runs:
connects acceptance under any `floorOk` (e.g., `Ix.Cert.V7.meetsCdhz25Floor` or tightened
`187`/`142`/`136` floors) and any `shardCapOk` (e.g., `1000` or `4096`) to trace consistency,
8-domain batch confinement, domain-separation disjointness, single-block squeeze message
injectivity, and `Fp5Model` cardinality/characteristic facts. -/
theorem v7VerifyBatchG_sound_bridge {floorOk : V7Params → Bool}
    {shardCapOk : ExtDegree → Nat → Bool} {G : V7ByteOracleFn} {proof : V7BatchProof}
    (hacc : v7VerifyBatchGWith floorOk shardCapOk G proof = true) :
    let log := (v7VerifyBatchGWithLogWith floorOk shardCapOk G proof).2
    (v7VerifyBatchGWithLogWith floorOk shardCapOk G proof).1 = true ∧
    TraceConsistent G log ∧
    AllV7BatchQueries log ∧
    floorOk proof.params = true ∧
    shardCapOk proof.extDegree proof.shards.length = true ∧
    (proof.zk = true → proof.fixedOuterShape = true ∧ proof.saltBytes = Ix.Cert.V7.zkLeafSaltBytes.toUInt8) ∧
    (proof.zk = false → proof.saltBytes = 0) ∧
    Fintype.card Fp5Model = Goldilocks.order ^ 5 ∧
    (∀ d : Blake2bDomain, ∀ r : UInt64, ∀ st : Digest64, ∀ ctr : UInt64,
      (squeezeMsg r st ctr).size = 80 ∧
      d.hashBytes (squeezeMsg r st ctr) =
        Cryptix.CertiFRI.P3.Blake2b.compress d.initState
          (Cryptix.CertiFRI.P3.Blake2b.bytesBlock (squeezeMsg r st ctr) 0) 80 0 true) := by
  have ht := v7VerifyBatchGWithLogWith_tracksV7 floorOk shardCapOk G proof
  obtain ⟨hfl, hcap, hzkT, hzkF⟩ := v7VerifyBatchGWith_policy_of_accept hacc
  exact ⟨ht.val_eq.trans hacc, ht.consistent, ht.allBatch, hfl, hcap, hzkT, hzkF,
    Fp5Model.card_fp5Model, fun d r st ctr =>
      ⟨squeezeMsg_size r st ctr, v7_squeeze_single_compress d r st ctr⟩⟩

section Ep1SoundBridges
set_option exponentiation.threshold 300

/-- **Direct Endpoint-1 `Digest64` classical 261-bit ROM soundness bridge**, delegating to
`Cryptix.CertiFRI.P3.GoldilocksExt5.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_ep1_digest64`. -/
theorem v7_ep1_digest64_sound_bridge {fslots slots width : ℕ}
    (B : Cryptix.CertiFRI.Exec.Stark.Bounds) (s₀ : Digest64)
    (sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest64)
    (hfri : sys.fri = Cryptix.CertiFRI.P3.GoldilocksExt5.v7Ep1FriParams)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : Cryptix.CertiFRI.Exec.Stark.BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 261 * (14 * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * Cryptix.CertiFRI.Exec.Stark.zetaBound sys + Cryptix.CertiFRI.Exec.Stark.cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * Cryptix.CertiFRI.Exec.Stark.rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * Cryptix.CertiFRI.Exec.Stark.rowItemBound B * Cryptix.CertiFRI.Exec.Stark.lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 131 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : Cryptix.CertiFRI.Oracle.OracleComp
      (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Goldilocks GoldilocksExt5 Digest64 Fp5Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 3 * (Q + B.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 250)
    (attempt : A → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Goldilocks GoldilocksExt5 Digest64) :
    Cryptix.CertiFRI.Oracle.OracleComp.prob (fun out l =>
        ∃ f : ∀ x, Cryptix.CertiFRI.Exec.Stark.STAnsSponge Goldilocks GoldilocksExt5 Digest64 Fp5Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ GoldilocksExt5.starkModel sys true f (attempt out.1) = true ∧
            Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys B (attempt out.1) ∧
            Cryptix.CertiFRI.Exec.Stark.BatchViolatesPinnedJ s₀ GoldilocksExt5.starkModel sys (287 / 1024) l f (attempt out.1))
      (Cryptix.CertiFRI.Exec.Stark.batchExperimentPinnedSponge s₀ GoldilocksExt5.starkModel sys B true adv attempt) [] ≤
      ((Q + B.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 261 :=
  Cryptix.CertiFRI.P3.GoldilocksExt5.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_ep1_digest64
    (B := B) s₀ sys hfri hdeg hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hwidth
    hadv hQ attempt

/-- **Direct Endpoint-1 `Digest64` QROM-Q1 128-bit PQ soundness bridge**, delegating to
`Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_ep1_128_of_model`. -/
theorem v7_ep1_qrom128_sound_bridge
    (sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest64) (B : Cryptix.CertiFRI.Exec.Stark.Bounds)
    (hC : 4 * 2 ^ 261 * (14 * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * Cryptix.CertiFRI.Exec.Stark.zetaBound sys + Cryptix.CertiFRI.Exec.Stark.cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * Cryptix.CertiFRI.Exec.Stark.rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * Cryptix.CertiFRI.Exec.Stark.rowItemBound B * Cryptix.CertiFRI.Exec.Stark.lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (m : Cryptix.CertiFRI.Qrom.QromBcsLiftingModel Digest64)
    (hC1_le : m.C1 ≤ Cryptix.CertiFRI.Qrom.cms19Conservative.C1)
    (hC2_le : m.C2 ≤ Cryptix.CertiFRI.Qrom.cms19Conservative.C2)
    {i : ℕ}
    (hε : m.ε_rbr ≤ Cryptix.CertiFRI.Exec.Stark.roundErrP GoldilocksExt5.starkModel sys B 14 ((3 / 4 : ℝ) / 2 ^ 261) i)
    (hN : m.Q + m.Nv ≤ 2 ^ 128) :
    m.forgeProb ≤ ((m.Q + m.Nv : ℝ) / 2 ^ 128) ^ 2 :=
  Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_ep1_128_of_model sys B hC hZ hβ hγ hpin m
    hC1_le hC2_le hε hN

end Ep1SoundBridges

/-! ## Axiom audit fences -/

/-- info: 'Oracle.V7.WireBridgeV7G.toFp5_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toFp5_mul

/-- info: 'Oracle.V7.WireBridgeV7G.eg5_karatsuba_eq_fp5Mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eg5_karatsuba_eq_fp5Mul

/-- info: 'Oracle.V7.WireBridgeV7G.v7VerifyBatchG_sound_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7VerifyBatchG_sound_bridge

/-- info: 'Oracle.V7.WireBridgeV7G.v7_ep1_digest64_sound_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7_ep1_digest64_sound_bridge

end Oracle.V7.WireBridgeV7G
