import IxMP.Field.Goldilocks

/-!
# Certified Poseidon2-Goldilocks Width-12 Permutation & STARK Sponge (`IxMP.Hash.Poseidon2`)

Flat scalar implementation and mathematical `Nat`-mod-`p` specification of the Poseidon2 width-12
permutation (Grassi–Khovratovich–Schofnegger, ePrint 2023/323) over the Goldilocks prime field
`𝔽_p` (`p = 2^64 - 2^32 + 1`), together with Merkle 2-to-1 compression and an 8-lane rate STARK
sponge (`Digest4` = 4 Goldilocks elements = 256-bit digest).

- `State12` is a flat 12-field structure of `Goldilocks` lanes (no `Array` bounds overhead).
- `sbox7` computes `x^7` in 4 Goldilocks multiplications (`x2, x3, x4, x7`).
- `applyMat4` applies the Poseidon2 4×4 MDS matrix `[[5,7,1,3],[4,6,1,1],[1,3,5,7],[1,1,4,6]]`
  using 12 field additions.
- `applyExternalLinear` applies `M_E = circ(2 M_4, M_4, M_4)` across the three 4-lane chunks.
- `applyInternalLinear` applies `M_I = diag(d_0, ..., d_11) + 1·1^T` in `O(t)` operations.
- `Params12` parameterizes all round constants and the internal diagonal; `defaultParams12`
  instantiates `R_F = 8` (4 + 4 external rounds) and `R_P = 22` internal rounds with the standard
  Goldilocks width-12 diagonal and transparent deterministic round constants.
-/

set_option autoImplicit false

namespace IxMP.Hash.Poseidon2

open IxMP.Field

/-- Flat 12-lane Goldilocks permutation state. -/
structure State12 where
  s0 : Goldilocks
  s1 : Goldilocks
  s2 : Goldilocks
  s3 : Goldilocks
  s4 : Goldilocks
  s5 : Goldilocks
  s6 : Goldilocks
  s7 : Goldilocks
  s8 : Goldilocks
  s9 : Goldilocks
  s10 : Goldilocks
  s11 : Goldilocks
  deriving DecidableEq, Repr, BEq

/-- 4-lane Goldilocks digest (256-bit STARK / Merkle commitment). -/
structure Digest4 where
  d0 : Goldilocks
  d1 : Goldilocks
  d2 : Goldilocks
  d3 : Goldilocks
  deriving DecidableEq, Repr, BEq

/-- Parameter set for a width-12 Poseidon2 permutation over Goldilocks. -/
structure Params12 where
  extInitRC : List State12
  intRC : List Goldilocks
  extFinalRC : List State12
  diag : State12
  deriving DecidableEq, Repr, BEq

namespace State12

/-- All-zero 12-lane state. -/
@[inline] def zero : State12 :=
  ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero,
   Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero,
   Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- Lane-wise field addition of two 12-lane states. -/
@[inline] def add (a b : State12) : State12 :=
  ⟨Goldilocks.add a.s0 b.s0, Goldilocks.add a.s1 b.s1,
   Goldilocks.add a.s2 b.s2, Goldilocks.add a.s3 b.s3,
   Goldilocks.add a.s4 b.s4, Goldilocks.add a.s5 b.s5,
   Goldilocks.add a.s6 b.s6, Goldilocks.add a.s7 b.s7,
   Goldilocks.add a.s8 b.s8, Goldilocks.add a.s9 b.s9,
   Goldilocks.add a.s10 b.s10, Goldilocks.add a.s11 b.s11⟩

/-- Extract the first 4 lanes as a `Digest4`. -/
@[inline] def toDigest4 (s : State12) : Digest4 :=
  ⟨s.s0, s.s1, s.s2, s.s3⟩

end State12

/-! ## Core Permutation Operations -/

/-- Degree-7 S-box `x ↦ x^7 (mod p)` in 4 field multiplications. -/
@[inline] def sbox7 (x : Goldilocks) : Goldilocks :=
  let x2 := Goldilocks.sqr x
  let x3 := Goldilocks.mul x2 x
  let x4 := Goldilocks.sqr x2
  Goldilocks.mul x3 x4

/-- Field doubling `2x (mod p)` via one addition. -/
@[inline] def mul2 (x : Goldilocks) : Goldilocks :=
  Goldilocks.add x x

/-- Field quadrupling `4x (mod p)` via two additions. -/
@[inline] def mul4 (x : Goldilocks) : Goldilocks :=
  mul2 (mul2 x)

/-- Poseidon2 4×4 MDS matrix `M_4 = [[5,7,1,3],[4,6,1,1],[1,3,5,7],[1,1,4,6]]` via 12 additions. -/
@[inline] def applyMat4 (a b c d : Goldilocks) :
    Goldilocks × Goldilocks × Goldilocks × Goldilocks :=
  let t0 := Goldilocks.add a b
  let t1 := Goldilocks.add c d
  let t2 := Goldilocks.add (mul2 b) t1
  let t3 := Goldilocks.add (mul2 d) t0
  let t4 := Goldilocks.add (mul4 t1) t3
  let t5 := Goldilocks.add (mul4 t0) t2
  let t6 := Goldilocks.add t3 t5
  let t7 := Goldilocks.add t2 t4
  (t6, t5, t7, t4)

/-- Poseidon2 width-12 external linear layer `M_E = circ(2 M_4, M_4, M_4)`. -/
def applyExternalLinear (s : State12) : State12 :=
  let (a0, a1, a2, a3) := applyMat4 s.s0 s.s1 s.s2 s.s3
  let (b0, b1, b2, b3) := applyMat4 s.s4 s.s5 s.s6 s.s7
  let (c0, c1, c2, c3) := applyMat4 s.s8 s.s9 s.s10 s.s11
  let t0 := Goldilocks.add (Goldilocks.add a0 b0) c0
  let t1 := Goldilocks.add (Goldilocks.add a1 b1) c1
  let t2 := Goldilocks.add (Goldilocks.add a2 b2) c2
  let t3 := Goldilocks.add (Goldilocks.add a3 b3) c3
  ⟨Goldilocks.add a0 t0, Goldilocks.add a1 t1, Goldilocks.add a2 t2, Goldilocks.add a3 t3,
   Goldilocks.add b0 t0, Goldilocks.add b1 t1, Goldilocks.add b2 t2, Goldilocks.add b3 t3,
   Goldilocks.add c0 t0, Goldilocks.add c1 t1, Goldilocks.add c2 t2, Goldilocks.add c3 t3⟩

/-- Sum of all 12 state lanes modulo `p`. -/
@[inline] def stateSum (s : State12) : Goldilocks :=
  let u0 := Goldilocks.add (Goldilocks.add s.s0 s.s1) (Goldilocks.add s.s2 s.s3)
  let u1 := Goldilocks.add (Goldilocks.add s.s4 s.s5) (Goldilocks.add s.s6 s.s7)
  let u2 := Goldilocks.add (Goldilocks.add s.s8 s.s9) (Goldilocks.add s.s10 s.s11)
  Goldilocks.add (Goldilocks.add u0 u1) u2

/-- Poseidon2 width-12 internal linear layer `M_I(s)_i = s_i * diag_i + ∑_j s_j`. -/
def applyInternalLinear (diag s : State12) : State12 :=
  let sum := stateSum s
  ⟨Goldilocks.add (Goldilocks.mul s.s0 diag.s0) sum,
   Goldilocks.add (Goldilocks.mul s.s1 diag.s1) sum,
   Goldilocks.add (Goldilocks.mul s.s2 diag.s2) sum,
   Goldilocks.add (Goldilocks.mul s.s3 diag.s3) sum,
   Goldilocks.add (Goldilocks.mul s.s4 diag.s4) sum,
   Goldilocks.add (Goldilocks.mul s.s5 diag.s5) sum,
   Goldilocks.add (Goldilocks.mul s.s6 diag.s6) sum,
   Goldilocks.add (Goldilocks.mul s.s7 diag.s7) sum,
   Goldilocks.add (Goldilocks.mul s.s8 diag.s8) sum,
   Goldilocks.add (Goldilocks.mul s.s9 diag.s9) sum,
   Goldilocks.add (Goldilocks.mul s.s10 diag.s10) sum,
   Goldilocks.add (Goldilocks.mul s.s11 diag.s11) sum⟩

/-- Apply `sbox7` to all 12 lanes. -/
@[inline] def applySboxAll (s : State12) : State12 :=
  ⟨sbox7 s.s0, sbox7 s.s1, sbox7 s.s2, sbox7 s.s3,
   sbox7 s.s4, sbox7 s.s5, sbox7 s.s6, sbox7 s.s7,
   sbox7 s.s8, sbox7 s.s9, sbox7 s.s10, sbox7 s.s11⟩

/-- Full (external) Poseidon2 round: add round constants, full S-box layer, `M_E`. -/
def externalRound (rc s : State12) : State12 :=
  applyExternalLinear (applySboxAll (State12.add s rc))

/-- Partial (internal) Poseidon2 round: add `rc` to lane 0, S-box on lane 0, `M_I`. -/
def internalRound (diag : State12) (rc : Goldilocks) (s : State12) : State12 :=
  applyInternalLinear diag { s with s0 := sbox7 (Goldilocks.add s.s0 rc) }

/-- Full Poseidon2 width-12 permutation: initial `M_E`, initial external rounds, internal rounds,
and final external rounds. -/
def permute (p : Params12) (s : State12) : State12 :=
  let s0 := applyExternalLinear s
  let s1 := p.extInitRC.foldl (fun st rc => externalRound rc st) s0
  let s2 := p.intRC.foldl (fun st rc => internalRound p.diag rc st) s1
  p.extFinalRC.foldl (fun st rc => externalRound rc st) s2

/-! ## Standard Goldilocks Width-12 Parameters (`R_F = 8`, `R_P = 22`) -/

/-- Standard Goldilocks width-12 internal diagonal entries (all distinct and `< p`). -/
def defaultDiag12 : State12 :=
  ⟨⟨0xc3b6c08e23ba9300⟩, ⟨0xd84b5de94a324fb6⟩, ⟨0x0d0c371c5b35b84f⟩, ⟨0x7964f570e7188037⟩,
   ⟨0x5daf18bbd996604b⟩, ⟨0x6743bc47b9595257⟩, ⟨0x5528b9362c59bb70⟩, ⟨0xac45e25b7127b68b⟩,
   ⟨0xa2077d7dfbb606b5⟩, ⟨0xf3faac6faee378ae⟩, ⟨0x0c6388b51545e883⟩, ⟨0xd27dbb6944917b60⟩⟩

/-- Transparent deterministic SplitMix64 round-constant generator over domain seed
`0x506f736569646f6e` (`"Poseidon"`), canonicalized into `[0, p)` via `Goldilocks.ofUInt64`. -/
def splitmixRC (idx : Nat) : Goldilocks :=
  let z0 : UInt64 := 0x506f736569646f6e + (UInt64.ofNat idx + 1) * 0x9e3779b97f4a7c15
  let z1 : UInt64 := (z0 ^^^ (z0 >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 : UInt64 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  Goldilocks.ofUInt64 (z2 ^^^ (z2 >>> 31))

/-- Generate a 12-lane external round-constant vector starting at offset `base`. -/
def rcState12 (base : Nat) : State12 :=
  ⟨splitmixRC base, splitmixRC (base + 1), splitmixRC (base + 2), splitmixRC (base + 3),
   splitmixRC (base + 4), splitmixRC (base + 5), splitmixRC (base + 6), splitmixRC (base + 7),
   splitmixRC (base + 8), splitmixRC (base + 9), splitmixRC (base + 10), splitmixRC (base + 11)⟩

/-- Default Poseidon2-Goldilocks width-12 parameters: `R_F = 8` (4 initial + 4 final external
rounds) and `R_P = 22` internal rounds. -/
def defaultParams12 : Params12 :=
  { extInitRC := (List.range 4).map fun r => rcState12 (12 * r)
    intRC := (List.range 22).map fun r => splitmixRC (48 + r)
    extFinalRC := (List.range 4).map fun r => rcState12 (70 + 12 * r)
    diag := defaultDiag12 }

/-! ## STARK Merkle Compression & 8-Lane Rate Sponge -/

/-- 2-to-1 STARK Merkle compression: place `left` and `right` in rate lanes `0..7`, zero
capacity lanes `8..11`, permute, and take lanes `0..3`. -/
def compress2to1 (p : Params12) (left right : Digest4) : Digest4 :=
  let st : State12 :=
    ⟨left.d0, left.d1, left.d2, left.d3,
     right.d0, right.d1, right.d2, right.d3,
     Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
  (permute p st).toDigest4

/-- Absorb 8 rate lanes into the permutation state, leaving the 4 capacity lanes unchanged. -/
@[inline] def absorbChunk (s : State12) (x0 x1 x2 x3 x4 x5 x6 x7 : Goldilocks) : State12 :=
  ⟨Goldilocks.add s.s0 x0, Goldilocks.add s.s1 x1,
   Goldilocks.add s.s2 x2, Goldilocks.add s.s3 x3,
   Goldilocks.add s.s4 x4, Goldilocks.add s.s5 x5,
   Goldilocks.add s.s6 x6, Goldilocks.add s.s7 x7,
   s.s8, s.s9, s.s10, s.s11⟩

/-- Absorb an arbitrary-length `List Goldilocks` in 8-lane rate blocks with `1-0*` padding,
permuting after each block. -/
def absorbLoop (p : Params12) (s : State12) : List Goldilocks → State12
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest =>
    absorbLoop p (permute p (absorbChunk s x0 x1 x2 x3 x4 x5 x6 x7)) rest
  | [x0, x1, x2, x3, x4, x5, x6] =>
    permute p (absorbChunk s x0 x1 x2 x3 x4 x5 x6 Goldilocks.one)
  | [x0, x1, x2, x3, x4, x5] =>
    permute p (absorbChunk s x0 x1 x2 x3 x4 x5 Goldilocks.one Goldilocks.zero)
  | [x0, x1, x2, x3, x4] =>
    permute p (absorbChunk s x0 x1 x2 x3 x4 Goldilocks.one Goldilocks.zero Goldilocks.zero)
  | [x0, x1, x2, x3] =>
    permute p (absorbChunk s x0 x1 x2 x3 Goldilocks.one
      Goldilocks.zero Goldilocks.zero Goldilocks.zero)
  | [x0, x1, x2] =>
    permute p (absorbChunk s x0 x1 x2 Goldilocks.one
      Goldilocks.zero Goldilocks.zero Goldilocks.zero Goldilocks.zero)
  | [x0, x1] =>
    permute p (absorbChunk s x0 x1 Goldilocks.one
      Goldilocks.zero Goldilocks.zero Goldilocks.zero Goldilocks.zero Goldilocks.zero)
  | [x0] =>
    permute p (absorbChunk s x0 Goldilocks.one
      Goldilocks.zero Goldilocks.zero Goldilocks.zero Goldilocks.zero
      Goldilocks.zero Goldilocks.zero)
  | [] =>
    permute p (absorbChunk s Goldilocks.one
      Goldilocks.zero Goldilocks.zero Goldilocks.zero Goldilocks.zero
      Goldilocks.zero Goldilocks.zero Goldilocks.zero)

/-- Rate-8 STARK sponge hash with `1-0*` padding, squeezing a 4-lane `Digest4`. -/
def spongeHash (p : Params12) (msg : List Goldilocks) : Digest4 :=
  (absorbLoop p State12.zero msg).toDigest4

/-! ## Mathematical `Nat`-mod-`p` Specification -/

/-- Mathematical `Nat` 12-lane state modulo `Goldilocks.modulus`. -/
structure State12Spec where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  s5 : Nat
  s6 : Nat
  s7 : Nat
  s8 : Nat
  s9 : Nat
  s10 : Nat
  s11 : Nat
  deriving DecidableEq, Repr, BEq

/-- Mathematical `Nat` 4-lane digest modulo `Goldilocks.modulus`. -/
structure Digest4Spec where
  d0 : Nat
  d1 : Nat
  d2 : Nat
  d3 : Nat
  deriving DecidableEq, Repr, BEq

/-- Mathematical `Nat` parameter set modulo `Goldilocks.modulus`. -/
structure Params12Spec where
  extInitRC : List State12Spec
  intRC : List Nat
  extFinalRC : List State12Spec
  diag : State12Spec
  deriving DecidableEq, Repr, BEq

/-- Project a `State12` to its `Nat` residues in `[0, p)`. -/
def State12.toSpec (s : State12) : State12Spec :=
  ⟨s.s0.toNat, s.s1.toNat, s.s2.toNat, s.s3.toNat,
   s.s4.toNat, s.s5.toNat, s.s6.toNat, s.s7.toNat,
   s.s8.toNat, s.s9.toNat, s.s10.toNat, s.s11.toNat⟩

/-- Project a `Digest4` to its `Nat` residues in `[0, p)`. -/
def Digest4.toSpec (d : Digest4) : Digest4Spec :=
  ⟨d.d0.toNat, d.d1.toNat, d.d2.toNat, d.d3.toNat⟩

/-- Project a `Params12` to its `Nat` residues in `[0, p)`. -/
def Params12.toSpec (p : Params12) : Params12Spec :=
  { extInitRC := p.extInitRC.map State12.toSpec
    intRC := p.intRC.map Goldilocks.toNat
    extFinalRC := p.extFinalRC.map State12.toSpec
    diag := p.diag.toSpec }

/-- All-zero mathematical state. -/
def State12Spec.zero : State12Spec :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Lane-wise modular addition on `State12Spec`. -/
def State12Spec.add (a b : State12Spec) : State12Spec :=
  let p := Goldilocks.modulus
  ⟨(a.s0 + b.s0) % p, (a.s1 + b.s1) % p, (a.s2 + b.s2) % p, (a.s3 + b.s3) % p,
   (a.s4 + b.s4) % p, (a.s5 + b.s5) % p, (a.s6 + b.s6) % p, (a.s7 + b.s7) % p,
   (a.s8 + b.s8) % p, (a.s9 + b.s9) % p, (a.s10 + b.s10) % p, (a.s11 + b.s11) % p⟩

/-- Extract the first 4 lanes of a `State12Spec`. -/
def State12Spec.toDigest4 (s : State12Spec) : Digest4Spec :=
  ⟨s.s0, s.s1, s.s2, s.s3⟩

/-- Mathematical S-box specification `x^7 mod p`. -/
def sbox7Spec (x : Nat) : Nat :=
  x ^ 7 % Goldilocks.modulus

/-- Mathematical 4×4 MDS matrix-vector product `M_4 · (a, b, c, d)^T mod p`. -/
def applyMat4Spec (a b c d : Nat) : Nat × Nat × Nat × Nat :=
  let p := Goldilocks.modulus
  ((5 * a + 7 * b + c + 3 * d) % p,
   (4 * a + 6 * b + c + d) % p,
   (a + 3 * b + 5 * c + 7 * d) % p,
   (a + b + 4 * c + 6 * d) % p)

/-- Mathematical external linear layer `M_E = circ(2 M_4, M_4, M_4) mod p`. -/
def applyExternalLinearSpec (s : State12Spec) : State12Spec :=
  let p := Goldilocks.modulus
  let (a0, a1, a2, a3) := applyMat4Spec s.s0 s.s1 s.s2 s.s3
  let (b0, b1, b2, b3) := applyMat4Spec s.s4 s.s5 s.s6 s.s7
  let (c0, c1, c2, c3) := applyMat4Spec s.s8 s.s9 s.s10 s.s11
  let t0 := (a0 + b0 + c0) % p
  let t1 := (a1 + b1 + c1) % p
  let t2 := (a2 + b2 + c2) % p
  let t3 := (a3 + b3 + c3) % p
  ⟨(a0 + t0) % p, (a1 + t1) % p, (a2 + t2) % p, (a3 + t3) % p,
   (b0 + t0) % p, (b1 + t1) % p, (b2 + t2) % p, (b3 + t3) % p,
   (c0 + t0) % p, (c1 + t1) % p, (c2 + t2) % p, (c3 + t3) % p⟩

/-- Mathematical sum of all 12 lanes modulo `p`. -/
def stateSumSpec (s : State12Spec) : Nat :=
  (s.s0 + s.s1 + s.s2 + s.s3 + s.s4 + s.s5 + s.s6 + s.s7 + s.s8 + s.s9 + s.s10 + s.s11) %
    Goldilocks.modulus

/-- Mathematical internal linear layer `M_I(s)_i = (s_i * diag_i + ∑_j s_j) mod p`. -/
def applyInternalLinearSpec (diag s : State12Spec) : State12Spec :=
  let p := Goldilocks.modulus
  let sum := stateSumSpec s
  ⟨(s.s0 * diag.s0 + sum) % p, (s.s1 * diag.s1 + sum) % p,
   (s.s2 * diag.s2 + sum) % p, (s.s3 * diag.s3 + sum) % p,
   (s.s4 * diag.s4 + sum) % p, (s.s5 * diag.s5 + sum) % p,
   (s.s6 * diag.s6 + sum) % p, (s.s7 * diag.s7 + sum) % p,
   (s.s8 * diag.s8 + sum) % p, (s.s9 * diag.s9 + sum) % p,
   (s.s10 * diag.s10 + sum) % p, (s.s11 * diag.s11 + sum) % p⟩

/-- Mathematical S-box layer on all 12 lanes. -/
def applySboxAllSpec (s : State12Spec) : State12Spec :=
  ⟨sbox7Spec s.s0, sbox7Spec s.s1, sbox7Spec s.s2, sbox7Spec s.s3,
   sbox7Spec s.s4, sbox7Spec s.s5, sbox7Spec s.s6, sbox7Spec s.s7,
   sbox7Spec s.s8, sbox7Spec s.s9, sbox7Spec s.s10, sbox7Spec s.s11⟩

/-- Mathematical external round specification. -/
def externalRoundSpec (rc s : State12Spec) : State12Spec :=
  applyExternalLinearSpec (applySboxAllSpec (State12Spec.add s rc))

/-- Mathematical internal round specification. -/
def internalRoundSpec (diag : State12Spec) (rc : Nat) (s : State12Spec) : State12Spec :=
  applyInternalLinearSpec diag { s with s0 := sbox7Spec ((s.s0 + rc) % Goldilocks.modulus) }

/-- Mathematical width-12 Poseidon2 permutation specification. -/
def permuteSpec (p : Params12Spec) (s : State12Spec) : State12Spec :=
  let s0 := applyExternalLinearSpec s
  let s1 := p.extInitRC.foldl (fun st rc => externalRoundSpec rc st) s0
  let s2 := p.intRC.foldl (fun st rc => internalRoundSpec p.diag rc st) s1
  p.extFinalRC.foldl (fun st rc => externalRoundSpec rc st) s2

/-- Mathematical 2-to-1 Merkle compression specification. -/
def compress2to1Spec (p : Params12Spec) (left right : Digest4Spec) : Digest4Spec :=
  let st : State12Spec :=
    ⟨left.d0, left.d1, left.d2, left.d3,
     right.d0, right.d1, right.d2, right.d3, 0, 0, 0, 0⟩
  (permuteSpec p st).toDigest4

/-- Mathematical 8-lane rate chunk absorption. -/
def absorbChunkSpec (s : State12Spec) (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) : State12Spec :=
  let p := Goldilocks.modulus
  ⟨(s.s0 + x0) % p, (s.s1 + x1) % p, (s.s2 + x2) % p, (s.s3 + x3) % p,
   (s.s4 + x4) % p, (s.s5 + x5) % p, (s.s6 + x6) % p, (s.s7 + x7) % p,
   s.s8, s.s9, s.s10, s.s11⟩

/-- Mathematical rate-8 absorption loop with `1-0*` padding. -/
def absorbLoopSpec (p : Params12Spec) (s : State12Spec) : List Nat → State12Spec
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest =>
    absorbLoopSpec p (permuteSpec p (absorbChunkSpec s x0 x1 x2 x3 x4 x5 x6 x7)) rest
  | [x0, x1, x2, x3, x4, x5, x6] =>
    permuteSpec p (absorbChunkSpec s x0 x1 x2 x3 x4 x5 x6 1)
  | [x0, x1, x2, x3, x4, x5] =>
    permuteSpec p (absorbChunkSpec s x0 x1 x2 x3 x4 x5 1 0)
  | [x0, x1, x2, x3, x4] =>
    permuteSpec p (absorbChunkSpec s x0 x1 x2 x3 x4 1 0 0)
  | [x0, x1, x2, x3] =>
    permuteSpec p (absorbChunkSpec s x0 x1 x2 x3 1 0 0 0)
  | [x0, x1, x2] =>
    permuteSpec p (absorbChunkSpec s x0 x1 x2 1 0 0 0 0)
  | [x0, x1] =>
    permuteSpec p (absorbChunkSpec s x0 x1 1 0 0 0 0 0)
  | [x0] =>
    permuteSpec p (absorbChunkSpec s x0 1 0 0 0 0 0 0)
  | [] =>
    permuteSpec p (absorbChunkSpec s 1 0 0 0 0 0 0 0)

/-- Mathematical rate-8 STARK sponge hash specification. -/
def spongeHashSpec (p : Params12Spec) (msg : List Nat) : Digest4Spec :=
  (absorbLoopSpec p State12Spec.zero msg).toDigest4

end IxMP.Hash.Poseidon2
