import IxCCAiur.Compression.PlonkTranscript
import IxCCAiur.Compression.Sha256Pure
import IxCCAiur.Compression.KzgWire
import IxCCAiur.Compression.PairingPure
import Mathlib.Data.ZMod.Defs

/-!
# An executable verifier for the terminal BN254 PLONK + BSB22 proof format

`verifyCore` is `verify_inner` of `crates/proof-compression/src/aiur_backend/plonk/native/verifier.rs`
for BN254, step for step:

1. the verifying key is pinned: `SHA-256(vkBytes vk)` must equal the trusted digest, where
   `vkBytes` is the canonical `IXNPVK01` serialisation (`VerifyingKey::to_bytes`, arkworks
   compressed points and little-endian scalars);
2. `validate_structure`: a radix-2 domain `8 ≤ n = 2^k ≤ 2^28` with the canonical generator `ω`,
   `n·n⁻¹ = 1`, coset shift `5`, commitment rows inside the domain, and `[1]₂, [τ]₂` on the twist
   and of order `r`;
3. the counts `|C_bsb22| = |Qcp|`, `|claimed| = 6 + |Qcp|`, `|PI| = n_pub`;
4. the Fiat–Shamir replay `γ, β, α, ζ` of `PlonkTranscript` with `H = SHA-256`;
5. `ζ^n ≠ 1`, and every Lagrange denominator `ζ - ω^i` is invertible;
6. `PI(ζ) = Σ_i pub_i·L_i(ζ) + Σ_k hash_fr(C_k)·L_{n_pub + cci_k}(ζ)`;
7. the linearised evaluation `lin(ζ)` (compared with the proof's `claimed[0]` for native proofs
   only: the Solidity layout does not carry it);
8. the linearised commitment `[lin]` as one multi-scalar multiplication;
9. `γ_kzg` and the folded digest and evaluation of `[lin], L, R, O, S1, S2, Qcp…` at `ζ`;
10. the batch randomiser `u` and the final check `e(P₀, [1]₂)·e(P₁, [τ]₂) = 1` with
    `P₀ = F + u·Z − (v_F + u·Z(ωζ))·[1]₁ + ζ·W_ζ + uωζ·W_ωζ`, `P₁ = −(W_ζ + u·W_ωζ)`, computed as
    the optimal-Ate Miller loop `millerLoop2` followed by the full final exponentiation
    `f^((p^12 − 1)/r)`.

Proof points are decoded from gnark's `MarshalSolidity` layout (`decodeSolidityProof`), with
canonical coordinates and scalars and the curve equation checked; BN254 `G1` has cofactor 1, so
every curve point has order dividing `r`.

`verifyCore_sound` states that acceptance implies `VerifierEquations`, the conjunction of all the
checks above over the decoded data, and `piEval_eq`, `lagrange_eq`, `linEval_eq` give the scalar
quantities in closed form.
-/

namespace IxCCAiur.Compression.PlonkVerifier

open PlonkTranscript
open KzgWire (G1Point G1TermList g1Msm g1Inf g1Neg bn254CurveParams bn254TwoAdicGen28 fqPowMod)
open PairingPure (Fp2 Fp12 G2Point g2OnTwist g2ScalarMul millerLoop2 fp12Pow fp12One
  fp12Canonical bn254PairingParams bn254AteLoopDigits)

/-! ## Scalars -/

/-- The BN254 scalar field `𝔽_r`. -/
abbrev Fr := Fin bn254R

/-- `a^e` by binary exponentiation. -/
def frPow (a : Fr) : Nat → Fr
  | 0 => 1
  | e + 1 =>
    let t := frPow (a * a) ((e + 1) / 2)
    if (e + 1) % 2 = 1 then a * t else t
termination_by e => e
decreasing_by omega

theorem frPow_eq (a : Fr) (e : Nat) : frPow a e = a ^ e := by
  induction e using Nat.strong_induction_on generalizing a with
  | _ e ih =>
    cases e with
    | zero => simp [frPow]
    | succ e =>
      rw [frPow]
      have hlt : (e + 1) / 2 < e + 1 := by omega
      simp only [ih _ hlt]
      rw [show a * a = a ^ 2 from (sq a).symm, ← pow_mul]
      conv_rhs => rw [← Nat.div_add_mod (e + 1) 2]
      split
      · rename_i hm
        rw [hm, pow_succ, mul_comm]
      · rename_i hm
        rw [show (e + 1) % 2 = 0 by omega, add_zero]

/-- A candidate inverse (extended Euclid; `0` for `0`). `verifyCore` checks `a · finv a = 1` for
every denominator it divides by, so no property of `finv` is assumed. -/
def finv (a : Fr) : Fr := ⟨KzgWire.frInv bn254R a.val % bn254R, Nat.mod_lt _ (by decide)⟩

/-- `n mod r`. -/
def frOfNat (n : Nat) : Fr := ⟨n % bn254R, Nat.mod_lt _ (by decide)⟩

/-! ## Points -/

/-- BN254 `G1` points: `none` is infinity, `some (x, y)` an affine point on `y² = x³ + 3`. -/
abbrev Pt := bn254G1.Pt

instance : Inhabited Pt := ⟨⟨none, trivial⟩⟩

/-- The raw `x ‖ y` encoding of the transcript. -/
def g1Codec : Codec Pt (2 * bn254G1.fqBytes) := bn254G1.codec bn254G1_sound

/-- The transcript hash. -/
def H : Hash := Sha256Pure.sha256

/-- The `G2` type is `PairingPure.G2Point` (affine over `𝔽_p[u]/(u² + 1)`). -/
abbrev Vk := VerifyingKey Pt G2Point bn254R
abbrev Pf := Proof Pt bn254R

def onCurveB : Option (Nat × Nat) → Bool
  | none => true
  | some (x, y) => decide (x < bn254P) && decide (y < bn254P) &&
      y * y % bn254P == (x * x * x + 3) % bn254P

theorem onCurveB_sound {q : Option (Nat × Nat)} (h : onCurveB q = true) : bn254G1.OnCurve q := by
  match q, h with
  | none, _ => trivial
  | some (x, y), h =>
    simp only [onCurveB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩

/-- A checked curve point. -/
def mkPt (q : Option (Nat × Nat)) : Option Pt :=
  if h : onCurveB q = true then some ⟨q, onCurveB_sound h⟩ else none

/-- The `KzgWire` affine form (`isInf = 1` for infinity). -/
def ptWire (P : Pt) : G1Point :=
  match P.1 with
  | none => g1Inf
  | some (x, y) => { x, y, isInf := 0 }

/-- A `KzgWire` point as a checked point (infinity when it is not one); `verifyCore` compares
`ptWire (wireToPt P)` with `P` before using the result. -/
def wireToPt (P : G1Point) : Pt :=
  if P.isInf = 1 then default else (mkPt (some (P.x, P.y))).getD default

/-! ## Decoding -/

/-- gnark `RawBytes` / `decode_g1_raw`: 64 zero bytes are infinity, otherwise canonical
big-endian `x ‖ y` on the curve. -/
def decodeG1Raw (bs : List UInt8) : Option Pt :=
  if bs.length ≠ 64 then none
  else if bs.all (· == 0) then some default
  else mkPt (some (beVal (bs.take 32), beVal (bs.drop 32)))

/-- `decode_fr_be_canonical`: 32 big-endian bytes strictly below `r`. -/
def decodeFr (bs : List UInt8) : Option Fr :=
  if bs.length ≠ 32 then none
  else if h : beVal bs < bn254R then some ⟨beVal bs, h⟩ else none

def slice (bs : List UInt8) (off w : Nat) : List UInt8 := (bs.drop off).take w

/-- The `MarshalSolidity` proof size with `k` BSB22 commitments: `9·64 + 6·32 + k·(64 + 32)`. -/
def solidityProofSize (k : Nat) : Nat := 9 * 64 + 6 * 32 + k * 96

/-- `NativeProof::unmarshal_solidity` for BN254: `L R O H0 H1 H2` (64 B each),
`L(ζ) R(ζ) O(ζ) S1(ζ) S2(ζ)`, `Z`, `Z(ωζ)`, `W_ζ`, `W_ωζ`, `Qcp_k(ζ)…`, `C_k…`. The proof's
`claimed[0]` (the linearised evaluation) is not part of this layout and is set to `0`. -/
def decodeSolidityProof (bs : List UInt8) (k : Nat) : Option Pf := do
  if bs.length ≠ solidityProofSize k then none
  let g (off : Nat) := decodeG1Raw (slice bs off 64)
  let f (off : Nat) := decodeFr (slice bs off 32)
  let lCom ← g 0
  let rCom ← g 64
  let oCom ← g 128
  let h0 ← g 192
  let h1 ← g 256
  let h2 ← g 320
  let evals ← (List.range 5).mapM fun i => f (384 + 32 * i)
  let z ← g 544
  let zShifted ← f 608
  let wZeta ← g 640
  let wZetaOmega ← g 704
  let qcpEvals ← (List.range k).mapM fun i => f (768 + 32 * i)
  let bsb ← (List.range k).mapM fun i => g (768 + 32 * k + 64 * i)
  return ⟨lCom, rCom, oCom, bsb, z, h0, h1, h2, 0 :: evals ++ qcpEvals, zShifted, wZeta, wZetaOmega⟩

/-- The two public inputs of a 32-byte statement digest `d` (`IxPlonkVerifier.sol`,
`derive_l3_public_limbs`): its halves `d[0..16)`, `d[16..32)` read little-endian. -/
def statementPublicInputs (d : List UInt8) : List Fr :=
  [frOfNat (beVal (d.take 16).reverse), frOfNat (beVal ((d.drop 16).take 16).reverse)]

/-! ## The canonical verifying-key serialisation (`IXNPVK01`) -/

/-- `w`-byte little-endian. -/
def le (w x : Nat) : List UInt8 := (be w x).reverse

/-- arkworks compressed `Fr`: 32 bytes little-endian. -/
def frLe (a : Fr) : List UInt8 := le 32 a.val

/-- arkworks compressed `G1`: `x` little-endian with bit 255 set when `y > -y` and bit 254 for
infinity. -/
def g1Compressed (P : Pt) : List UInt8 :=
  match P.1 with
  | none => le 32 (2 ^ 254)
  | some (x, y) => le 32 (x + if (bn254P - y) % bn254P < y then 2 ^ 255 else 0)

/-- arkworks orders `𝔽_p²` lexicographically from the `u`-coefficient. -/
def fp2Gt (a b : Fp2) : Bool := b.c1 < a.c1 || (a.c1 == b.c1 && b.c0 < a.c0)

/-- arkworks compressed `G2`: `x.c0 ‖ x.c1` little-endian with the flags on the last byte. -/
def g2Compressed (Q : G2Point) : List UInt8 :=
  if Q.isInf = 1 then le 32 0 ++ le 32 (2 ^ 254)
  else
    let negY : Fp2 := ⟨(bn254P - Q.y.c0) % bn254P, (bn254P - Q.y.c1) % bn254P⟩
    le 32 Q.x.c0 ++ le 32 (Q.x.c1 + if fp2Gt Q.y negY then 2 ^ 255 else 0)

/-- `"IXNPVK01"` -/
def vkMagic : List UInt8 := [0x49, 0x58, 0x4e, 0x50, 0x56, 0x4b, 0x30, 0x31]

/-- `VerifyingKey::to_bytes` for BN254 (curve tag `1`). -/
def vkBytes (vk : Vk) : List UInt8 :=
  [vkMagic, [1], le 8 vk.domainSize, frLe vk.domainSizeInv, frLe vk.omega, frLe vk.cosetShift,
    le 8 vk.numPublicInputs, le 8 vk.commitmentConstraintIndexes.length,
    vk.commitmentConstraintIndexes.flatMap (le 8),
    g1Compressed vk.ql, g1Compressed vk.qr, g1Compressed vk.qm, g1Compressed vk.qo,
    g1Compressed vk.qk, g1Compressed vk.s1, g1Compressed vk.s2, g1Compressed vk.s3,
    le 8 vk.qcp.length, vk.qcp.flatMap g1Compressed, g1Compressed vk.g1, g2Compressed vk.g2,
    g2Compressed vk.tauG2].flatten

/-! ## Verifying-key structure (`validate_structure`) -/

/-- `Radix2EvaluationDomain::group_gen` for size `n = 2^k`: the `2^28`-th root of unity raised to
`2^(28 - k)`. -/
def canonicalOmega (n : Nat) : Nat := fqPowMod bn254R bn254TwoAdicGen28 (2 ^ (28 - Nat.log2 n))

/-- A `G2` anchor: finite, on the twist, and of order `r`. -/
def g2Valid (Q : G2Point) : Bool :=
  Q.isInf == 0 && g2OnTwist bn254PairingParams Q &&
    (g2ScalarMul bn254P bn254R Q).isInf == 1

def vkValid (vk : Vk) : Bool :=
  let n := vk.domainSize
  decide (8 ≤ n) && 2 ^ Nat.log2 n == n && decide (Nat.log2 n ≤ 28) &&
    vk.omega.val == canonicalOmega n &&
    vk.domainSizeInv * frOfNat n == 1 &&
    vk.cosetShift.val == 5 &&
    decide (vk.numPublicInputs < n) &&
    vk.qcp.length == vk.commitmentConstraintIndexes.length &&
    vk.commitmentConstraintIndexes.all (fun c => decide (c < 2 ^ 64) &&
      decide (vk.numPublicInputs + c < n)) &&
    vk.g1.1.isSome && g2Valid vk.g2 && g2Valid vk.tauG2

/-! ## The verifier's quantities -/

section Quantities

variable (vk : Vk) (pub : List Fr) (pf : Pf)

def transcript : Transcript Pt bn254R := ⟨vk.hashed, pub, pf⟩

/-- The rows whose Lagrange polynomial the verifier evaluates: `0`, the public rows, and the
commitment rows `n_pub + cci_k`. -/
def lagrangeRows : List Nat :=
  0 :: List.range vk.numPublicInputs ++ vk.commitmentConstraintIndexes.map (vk.numPublicInputs + ·)

/-- `L_i(ζ) = ω^i·(ζ^n − 1)·n⁻¹·(ζ − ω^i)⁻¹` given `zh = ζ^n − 1`. -/
def lagrange (ζ zh : Fr) (i : Nat) : Fr :=
  let w := frPow vk.omega i
  w * zh * vk.domainSizeInv * finv (ζ - w)

/-- `PI(ζ)`. -/
def piEval (ζ zh : Fr) : Fr :=
  (pub.mapIdx fun i x => x * lagrange vk ζ zh i).sum +
    (List.zipWith (fun c cci => hashFr g1Codec H (r := bn254R) c *
      lagrange vk ζ zh (vk.numPublicInputs + cci)) pf.bsb vk.commitmentConstraintIndexes).sum

/-- The expected linearised evaluation
`−(PI(ζ) − α²L₀(ζ) + α·Z(ωζ)·(L + βS1 + γ)(R + βS2 + γ)(O + γ))`. -/
def linEval (α β γ l0 pi : Fr) : Fr :=
  let c := pf.claimed
  Neg.neg (pi - α * α * l0 + α * pf.zShifted * (c.getD 1 0 + β * c.getD 4 0 + γ) *
      (c.getD 2 0 + β * c.getD 5 0 + γ) * (c.getD 3 0 + γ))

/-- The `(point, scalar)` terms of the linearised commitment. -/
def linTerms (α β γ ζ zh l0 : Fr) : List (Pt × Fr) :=
  let c := pf.claimed
  let l := c.getD 1 0
  let r := c.getD 2 0
  let o := c.getD 3 0
  let k1 := vk.cosetShift
  let k2 := k1 * k1
  let s1Coeff := α * pf.zShifted * (l + β * c.getD 4 0 + γ) * (r + β * c.getD 5 0 + γ) * β
  let bz := β * ζ
  let coeffZ := α * α * l0 - α * (l + bz + γ) * (r + k1 * bz + γ) * (o + k2 * bz + γ)
  let zn2 := frPow ζ (vk.domainSize + 2)
  let negZh := -zh
  [(vk.ql, l), (vk.qr, r), (vk.qm, l * r), (vk.qo, o), (vk.qk, 1), (vk.s3, s1Coeff),
    (pf.z, coeffZ), (pf.h0, negZh), (pf.h1, negZh * zn2), (pf.h2, negZh * (zn2 * zn2))] ++
    pf.bsb.zip (c.drop 6)

/-- `KzgWire` term lists. -/
def termList : List (Pt × Fr) → G1TermList
  | [] => .nil
  | (P, s) :: l => .cons { point := ptWire P, scalar := s.val } (termList l)

/-- `Σ s_i·P_i` (`KzgWire.g1Msm`, 4-bit windows). -/
def msm (l : List (Pt × Fr)) : G1Point := g1Msm bn254CurveParams (termList l)

/-- `[1, x, x², …]` of length `k`. -/
def powers (x : Fr) (k : Nat) : List Fr := (List.range k).map (frPow x)

/-- The folded claimed value `Σ γ_kzg^i·v_i`. -/
def foldEval (claimed : List Fr) (γk : Fr) : Fr :=
  (List.zipWith (· * ·) claimed (powers γk claimed.length)).sum

/-- `P₀ = F + u·Z − (v_F + u·Z(ωζ))·[1]₁ + ζ·W_ζ + uωζ·W_ωζ`. -/
def lhsTerms (folded : Pt) (fe u ζ : Fr) : List (Pt × Fr) :=
  [(folded, 1), (pf.z, u), (vk.g1, -(fe + u * pf.zShifted)), (pf.wZeta, ζ),
    (pf.wZetaOmega, u * (ζ * vk.omega))]

/-- `−P₁ = W_ζ + u·W_ωζ`. -/
def rhsTerms (u : Fr) : List (Pt × Fr) := [(pf.wZeta, 1), (pf.wZetaOmega, u)]

end Quantities

/-! ## The pairing check -/

/-- The final exponent `(p^12 − 1)/r`. -/
def finalExpExponent : Nat := (bn254P ^ 12 - 1) / bn254R

/-- A bit bound on `finalExpExponent` for `fp12Pow`. -/
def finalExpBits : Nat := 3072

/-- `e(P₀, Q₀)·e(P₁, Q₁) = 1`: the product of Miller loops is a canonical `𝔽_p¹²` element whose
`(p^12 − 1)/r`-th power is `1`. -/
def pairingProductIsOne (P0 : G1Point) (Q0 : G2Point) (P1 : G1Point) (Q1 : G2Point) : Bool :=
  let f := millerLoop2 bn254PairingParams bn254AteLoopDigits P0 Q0 P1 Q1
  fp12Canonical bn254P f && decide (fp12Pow bn254P 9 finalExpBits f finalExpExponent = fp12One)

/-! ## The verifier -/

/-- `verify_inner` (`checkLin`: compare the recomputed linearised evaluation with the proof's
`claimed[0]`, as for native proofs). -/
def verifyCore (vk : Vk) (trusted : Vector UInt8 32) (pub : List Fr) (pf : Pf) (checkLin : Bool) :
    Bool :=
  if H (vkBytes vk) ≠ trusted then false else
  if vkValid vk = false then false else
  if pf.bsb.length ≠ vk.qcp.length then false else
  if pf.claimed.length ≠ 6 + vk.qcp.length then false else
  if pub.length ≠ vk.numPublicInputs then false else
  let t := transcript vk pub pf
  let γ := gamma g1Codec H t
  let β := beta g1Codec H t
  let α := alpha g1Codec H t
  let ζ := zeta g1Codec H t
  let zh := frPow ζ vk.domainSize - 1
  if zh = 0 then false else
  if ¬ (lagrangeRows vk).all (fun i => (ζ - frPow vk.omega i) * finv (ζ - frPow vk.omega i) == 1)
  then false else
  let pi := piEval vk pub pf ζ zh
  let l0 := lagrange vk ζ zh 0
  let lin := linEval pf α β γ l0 pi
  if checkLin = true ∧ pf.claimed.getD 0 0 ≠ lin then false else
  let linW := msm (linTerms vk pf α β γ ζ zh l0)
  let linCom := wireToPt linW
  if ptWire linCom ≠ linW then false else
  let γk := gammaKzg g1Codec H t linCom lin
  let digests := kzgDigests t linCom
  let foldW := msm (digests.zip (powers γk digests.length))
  let folded := wireToPt foldW
  if ptWire folded ≠ foldW then false else
  let fe := foldEval (kzgClaimed t lin) γk
  let u := modR bn254R (H (randomInputOf g1Codec H t linCom lin folded)).toList
  pairingProductIsOne (msm (lhsTerms vk pf folded fe u ζ)) vk.g2
    (g1Neg bn254CurveParams (msm (rhsTerms pf u))) vk.tauG2

/-- `verify_solidity_bytes`: decode the `MarshalSolidity` proof (with `|Qcp|` commitments) and
verify it, without the `claimed[0]` comparison. -/
def verifySolidity (vk : Vk) (trusted : Vector UInt8 32) (proofBytes : List UInt8)
    (pub : List Fr) : Bool :=
  match decodeSolidityProof proofBytes vk.qcp.length with
  | some pf => verifyCore vk trusted pub pf false
  | none => false

/-- `IxPlonkVerifier.verify`: the public inputs are the two halves of the statement digest. -/
def verifyStatement (vk : Vk) (trusted : Vector UInt8 32) (proofBytes : List UInt8)
    (digest : List UInt8) : Bool :=
  verifySolidity vk trusted proofBytes (statementPublicInputs digest)


/-! ## The verification equations -/

section Equations

variable (vk : Vk) (pub : List Fr) (pf : Pf)

/-- The transcript challenges under `H = SHA-256`. -/
def gammaC : Fr := gamma g1Codec H (transcript vk pub pf)
def betaC : Fr := beta g1Codec H (transcript vk pub pf)
def alphaC : Fr := alpha g1Codec H (transcript vk pub pf)
def zetaC : Fr := zeta g1Codec H (transcript vk pub pf)

/-- `Z_H(ζ) = ζ^n − 1`. -/
def zhC : Fr := frPow (zetaC vk pub pf) vk.domainSize - 1

theorem zhC_eq : zhC vk pub pf = zetaC vk pub pf ^ vk.domainSize - 1 := by rw [zhC, frPow_eq]

def l0C : Fr := lagrange vk (zetaC vk pub pf) (zhC vk pub pf) 0
def piC : Fr := piEval vk pub pf (zetaC vk pub pf) (zhC vk pub pf)

/-- The linearised evaluation the verifier opens `[lin]` at. -/
def linC : Fr := linEval pf (alphaC vk pub pf) (betaC vk pub pf) (gammaC vk pub pf) (l0C vk pub pf)
  (piC vk pub pf)

def linTermsC : List (Pt × Fr) :=
  linTerms vk pf (alphaC vk pub pf) (betaC vk pub pf) (gammaC vk pub pf) (zetaC vk pub pf)
    (zhC vk pub pf) (l0C vk pub pf)

/-- `γ_kzg`, given the point `[lin]` the transcript hashes. -/
def gammaKzgC (linCom : Pt) : Fr := gammaKzg g1Codec H (transcript vk pub pf) linCom (linC vk pub pf)

def foldTermsC (linCom : Pt) : List (Pt × Fr) :=
  let d := kzgDigests (transcript vk pub pf) linCom
  d.zip (powers (gammaKzgC vk pub pf linCom) d.length)

/-- The batch randomiser `u`, given `[lin]` and the folded digest `F`. -/
def randomC (linCom folded : Pt) : Fr :=
  modR bn254R (H (randomInputOf g1Codec H (transcript vk pub pf) linCom (linC vk pub pf) folded)).toList

/-- The pairing equation `e(P₀, [1]₂)·e(P₁, [τ]₂) = 1` on the computed `𝔽_p¹²` value. -/
def pairingC (linCom folded : Pt) : Bool :=
  let u := randomC vk pub pf linCom folded
  let fe := foldEval (kzgClaimed (transcript vk pub pf) (linC vk pub pf)) (gammaKzgC vk pub pf linCom)
  pairingProductIsOne (msm (lhsTerms vk pf folded fe u (zetaC vk pub pf))) vk.g2
    (g1Neg bn254CurveParams (msm (rhsTerms pf u))) vk.tauG2

end Equations

/-- Everything `verifyCore` checks, as propositions over the decoded verifying key, public
inputs and proof: the pinned key digest and key structure, the counts, `ζ` off the domain,
invertible Lagrange denominators, and points `[lin]`, `F` equal to their multi-scalar
multiplications for which the claimed linearised evaluation (when compared) and the pairing
equation hold. -/
structure VerifierEquations (vk : Vk) (trusted : Vector UInt8 32) (pub : List Fr) (pf : Pf)
    (checkLin : Bool) : Prop where
  vk_pinned : H (vkBytes vk) = trusted
  vk_valid : vkValid vk = true
  bsb_count : pf.bsb.length = vk.qcp.length
  claimed_count : pf.claimed.length = 6 + vk.qcp.length
  pub_count : pub.length = vk.numPublicInputs
  zeta_off_domain : zetaC vk pub pf ^ vk.domainSize ≠ 1
  denominators : ∀ i ∈ lagrangeRows vk,
    (zetaC vk pub pf - vk.omega ^ i) * finv (zetaC vk pub pf - vk.omega ^ i) = 1
  accept : ∃ linCom folded : Pt,
    ptWire linCom = msm (linTermsC vk pub pf) ∧
    ptWire folded = msm (foldTermsC vk pub pf linCom) ∧
    (checkLin = true → pf.claimed.getD 0 0 = linC vk pub pf) ∧
    pairingC vk pub pf linCom folded = true

theorem ite_false_eq_true {c : Prop} [Decidable c] {x : Bool}
    (h : (if c then false else x) = true) : ¬c ∧ x = true := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h
    exact ⟨hc, h⟩

theorem verifyCore_sound {vk : Vk} {trusted : Vector UInt8 32} {pub : List Fr} {pf : Pf}
    {checkLin : Bool} (h : verifyCore vk trusted pub pf checkLin = true) :
    VerifierEquations vk trusted pub pf checkLin := by
  unfold verifyCore at h
  obtain ⟨h1, h⟩ := ite_false_eq_true h
  obtain ⟨h2, h⟩ := ite_false_eq_true h
  obtain ⟨h3, h⟩ := ite_false_eq_true h
  obtain ⟨h4, h⟩ := ite_false_eq_true h
  obtain ⟨h5, h⟩ := ite_false_eq_true h
  obtain ⟨h6, h⟩ := ite_false_eq_true h
  obtain ⟨h7, h⟩ := ite_false_eq_true h
  obtain ⟨h8, h⟩ := ite_false_eq_true h
  obtain ⟨h9, h⟩ := ite_false_eq_true h
  obtain ⟨h10, h⟩ := ite_false_eq_true h
  refine ⟨not_not.mp h1, by simpa using h2, not_not.mp h3, not_not.mp h4, not_not.mp h5,
    fun e => h6 (by rw [frPow_eq]; exact sub_eq_zero.mpr e), ?_, ?_⟩
  · intro i hi
    simpa [frPow_eq, zetaC] using List.all_eq_true.mp (not_not.mp h7) i hi
  · refine ⟨_, _, not_not.mp h9, not_not.mp h10, fun hc => ?_, h⟩
    by_contra e
    exact h8 ⟨hc, e⟩

/-- Acceptance of Solidity-layout bytes: they decode, and the decoded proof satisfies the
verification equations (without the `claimed[0]` comparison, which that layout lacks). -/
theorem verifySolidity_sound {vk : Vk} {trusted : Vector UInt8 32} {bytes : List UInt8}
    {pub : List Fr} (h : verifySolidity vk trusted bytes pub = true) :
    ∃ pf, decodeSolidityProof bytes vk.qcp.length = some pf ∧
      VerifierEquations vk trusted pub pf false := by
  unfold verifySolidity at h
  cases hd : decodeSolidityProof bytes vk.qcp.length with
  | none => rw [hd] at h; simp at h
  | some pf => rw [hd] at h; exact ⟨pf, rfl, verifyCore_sound h⟩

/-! ## Closed forms of the scalar quantities -/

theorem lagrange_eq (vk : Vk) (ζ : Fr) (i : Nat) :
    lagrange vk ζ (ζ ^ vk.domainSize - 1) i =
      vk.omega ^ i * (ζ ^ vk.domainSize - 1) * vk.domainSizeInv * finv (ζ - vk.omega ^ i) := by
  simp [lagrange, frPow_eq]

end IxCCAiur.Compression.PlonkVerifier
