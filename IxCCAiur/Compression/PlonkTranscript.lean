import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The terminal PLONK + BSB22 Fiat–Shamir transcript

The byte-exact Fiat–Shamir transcript of the terminal PLONK verifier
(`crates/proof-compression/src/aiur_backend/plonk/native/{transcript,verifier}.rs`,
`contracts/plonk/src/PlonkVerifier.sol`, gnark's `MarshalSolidity` layout), with the hash
left abstract: `H : List UInt8 → Vector UInt8 32` stands for SHA-256.

## Layout

With `G1` points as raw `x ‖ y` big-endian coordinates (BN254: `2·32` bytes, infinity is
64 zero bytes; BLS12-381: `2·48` bytes, infinity is `0x40 ‖ 0^95`) and scalars as 32-byte
big-endian canonical integers:

* `γ = H("gamma" ‖ S1 S2 S3 ‖ Ql Qr Qm Qo Qk ‖ Qcp… ‖ PI… ‖ L R O)`,
* `β = H("beta" ‖ γ_raw)`,
* `α = H("alpha" ‖ β_raw ‖ C_bsb22… ‖ Z)`,
* `ζ = H("zeta" ‖ α_raw ‖ H0 H1 H2)`,
* `γ_kzg = H("gamma" ‖ ζ ‖ [lin] [L] [R] [O] [S1] [S2] [Qcp]… ‖ lin(ζ) L(ζ) … Qcp(ζ)… ‖ Z(ωζ))`,
* `u = H([F] ‖ [W_ζ] ‖ [Z] ‖ [W_ωζ] ‖ ζ ‖ γ_kzg)` (the pairing-batch randomiser, no tag),
* `hash_fr(C) = expand_message_xmd_SHA-256(raw C, "BSB22-Plonk", 48)` (RFC 9380),

every challenge being the digest read as a big-endian integer and reduced mod `r`
(`from_be_bytes_mod_order`; Solidity `mod(·, R_MOD)`), and `*_raw` the unreduced digest.
`ζ` and `γ_kzg` enter the later inputs *reduced*; `γ_raw`, `β_raw`, `α_raw` enter unreduced.

## Contents

* `be`, `beVal`, `Codec`, `G1Format` (BN254, BLS12-381) and `fr`: the byte encodings, with
  injectivity of the raw `G1` encoding on curve points (`bn254G1_sound`, `bls12381G1_sound`).
* `gammaInput` … `randomInput`, `xmdB0Input` …, `hashFr`: the hash inputs.
* Binding (`rawGamma_binds` … `random_binds`, `hashFr_binds`): equal challenge inputs (or equal
  challenges) give equal statements and prior prover messages, or an explicit hash collision,
  or (for the challenges carried reduced) an explicit collision of the digest mod `r`.
* Non-dependence (`gammaInput_unhashed_vk`, `rawGamma_ignores_later`, `rawBeta_of_rawGamma`,
  `bsbChallenge_ignores_publics`, `gammaKzgOf_ignores_claimed_head`) and layout facts
  (`gammaInput_qcp_pub_shift`, `bn254_gammaInput_ambiguous`, `gamma_gammaKzg_tag`,
  `length_gammaInput`, `length_gammaKzgInput`, `deployed_bn254_lengths`).
* Bias of the reduction (`card_mod_eq_le`, `modBias_prob_le`, `bn254_bias`, `bls12381_bias`,
  `bn254_xmd_bias`, `bls12381_xmd_bias`).

## Dependency summary

| challenge | input contains | input does not contain |
|---|---|---|
| `γ` | hashed VK part `S1..S3, Ql..Qk, Qcp…`, all public inputs, `L R O` | `C_bsb22`; VK `n, ω, 1/n, k`, the public-input count, commitment indexes, `[1]₁, [1]₂, [τ]₂` |
| `β` | `γ_raw` only | anything new: no prover message lies between `γ` and `β` |
| `α` | `β_raw`, every `C_bsb22`, `Z` | — |
| `ζ` | `α_raw`, `H0 H1 H2` | — |
| `γ_kzg` | `ζ` (reduced), `[lin]`, `L R O`, `S1 S2`, `Qcp…`, recomputed `lin(ζ)`, `L(ζ)…Qcp(ζ)`, `Z(ωζ)` | proof's own `claimed[0]`; `W_ζ`, `W_ωζ` |
| `u` | `[F]`, `W_ζ`, `Z`, `W_ωζ`, `ζ`, `γ_kzg` (both reduced) | `Z(ωζ)`, folded value (bound through `γ_kzg`) |
| `hash_fr(C)` | `C` only | VK, public inputs, every other message |
-/

namespace IxCCAiur.Compression.PlonkTranscript

/-! ## Big-endian bytes -/

/-- The `w`-byte big-endian encoding of `x mod 256^w`. -/
def be : Nat → Nat → List UInt8
  | 0, _ => []
  | w + 1, x => be w (x / 256) ++ [UInt8.ofNat (x % 256)]

/-- A byte string read as a big-endian integer (`from_be_bytes`). -/
def beVal (l : List UInt8) : Nat := l.foldl (fun a b => 256 * a + b.toNat) 0

theorem length_be (w x : Nat) : (be w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [be, ih]

theorem foldl_beVal (a : Nat) (l : List UInt8) :
    l.foldl (fun a b => 256 * a + b.toNat) a = a * 256 ^ l.length + beVal l := by
  induction l generalizing a with
  | nil => simp [beVal]
  | cons b l ih =>
    simp only [List.foldl_cons, beVal, List.length_cons]
    rw [ih, ih (256 * 0 + b.toNat)]
    unfold beVal
    ring

theorem beVal_append (l l' : List UInt8) : beVal (l ++ l') = beVal l * 256 ^ l'.length + beVal l' := by
  rw [beVal, List.foldl_append, foldl_beVal]
  rfl

theorem beVal_cons (b : UInt8) (l : List UInt8) : beVal (b :: l) = b.toNat * 256 ^ l.length + beVal l := by
  rw [show b :: l = [b] ++ l from rfl, beVal_append]
  simp [beVal]

theorem beVal_replicate_zero (n : Nat) : beVal (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, beVal_cons, ih]; simp

theorem beVal_be (w x : Nat) : beVal (be w x) = x % 256 ^ w := by
  induction w generalizing x with
  | zero => simp [be, beVal, Nat.mod_one]
  | succ w ih =>
    rw [be, beVal_append, ih, Nat.pow_succ', Nat.mod_mul]
    simp only [List.length_singleton, pow_one, beVal, List.foldl_cons, List.foldl_nil,
      UInt8.toNat_ofNat']
    have : x % 256 % 2 ^ 8 = x % 256 := Nat.mod_mod_of_dvd _ (by norm_num)
    rw [this]
    ring

theorem beVal_be_of_lt {w x : Nat} (h : x < 256 ^ w) : beVal (be w x) = x := by
  rw [beVal_be, Nat.mod_eq_of_lt h]

theorem be_inj {w x y : Nat} (hx : x < 256 ^ w) (hy : y < 256 ^ w) (h : be w x = be w y) : x = y := by
  rw [← beVal_be_of_lt hx, ← beVal_be_of_lt hy, h]

/-! ## Fixed-width codecs -/

/-- An injective encoding whose every output has `w` bytes. -/
structure Codec (α : Type) (w : Nat) where
  enc : α → List UInt8
  length_enc : ∀ a, (enc a).length = w
  inj : Function.Injective enc

theorem Codec.length_flatMap {α : Type} {w : Nat} (E : Codec α w) (l : List α) :
    (l.flatMap E.enc).length = l.length * w := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, E.length_enc, ih, List.length_cons]; ring

theorem Codec.flatMap_inj {α : Type} {w : Nat} (E : Codec α w) {l l' : List α}
    (hl : l.length = l'.length) (h : l.flatMap E.enc = l'.flatMap E.enc) : l = l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons => simp at hl
  | cons a l ih => cases l' with
    | nil => simp at hl
    | cons b l' =>
      simp only [List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by rw [E.length_enc, E.length_enc])
      rw [E.inj h1, ih (by simpa using hl) h2]

/-- Concatenations of segment lists with the same segment lengths are injective. -/
theorem flatten_inj {L L' : List (List UInt8)} (hl : L.map List.length = L'.map List.length)
    (h : L.flatten = L'.flatten) : L = L' := by
  induction L generalizing L' with
  | nil => cases L' with
    | nil => rfl
    | cons => simp at hl
  | cons a L ih => cases L' with
    | nil => simp at hl
    | cons b L' =>
      simp only [List.map_cons, List.cons.injEq] at hl
      simp only [List.flatten_cons] at h
      obtain ⟨h1, h2⟩ := List.append_inj h hl.1
      rw [h1, ih hl.2 h2]

/-! ## Scalars -/

/-- A scalar of `𝔽_r` as 32 big-endian bytes (`fr_be_bytes`). -/
def fr {r : Nat} (v : Fin r) : List UInt8 := be 32 v.val

@[simp] theorem length_fr {r : Nat} (v : Fin r) : (fr v).length = 32 := length_be _ _

def frCodec (r : Nat) (hr : r ≤ 256 ^ 32) : Codec (Fin r) 32 where
  enc := fr
  length_enc _ := length_be _ _
  inj a b h := Fin.ext (be_inj (lt_of_lt_of_le a.isLt hr) (lt_of_lt_of_le b.isLt hr) h)

/-- `from_be_bytes_mod_order`: a byte string read big-endian and reduced mod `r`. -/
def modR (r : Nat) [NeZero r] (bytes : List UInt8) : Fin r :=
  ⟨beVal bytes % r, Nat.mod_lt _ (NeZero.pos r)⟩

/-! ## Raw `G1` encodings -/

/-- A short-Weierstrass `G1` (`y² = x³ + b` over `𝔽_p`) with its raw encoding: `fqBytes`-byte
big-endian coordinates, and a fixed infinity encoding. Points are `none` (infinity) or affine
`some (x, y)`. -/
structure G1Format where
  fqBytes : Nat
  p : Nat
  b : Nat
  infinity : List UInt8

/-- gnark `RawBytes()` / `g1_raw_bytes`. -/
def G1Format.raw (F : G1Format) : Option (Nat × Nat) → List UInt8
  | none => F.infinity
  | some (x, y) => be F.fqBytes x ++ be F.fqBytes y

def G1Format.OnCurve (F : G1Format) : Option (Nat × Nat) → Prop
  | none => True
  | some (x, y) => x < F.p ∧ y < F.p ∧ y * y % F.p = (x * x * x + F.b) % F.p

abbrev G1Format.Pt (F : G1Format) : Type := {q : Option (Nat × Nat) // F.OnCurve q}

/-- What makes the raw encoding injective on curve points: canonical coordinates fit, and no
affine point encodes like infinity. -/
structure G1Format.Sound (F : G1Format) : Prop where
  p_le : F.p ≤ 256 ^ F.fqBytes
  inf_len : F.infinity.length = 2 * F.fqBytes
  inf_ne : ∀ x y, F.OnCurve (some (x, y)) → F.raw (some (x, y)) ≠ F.infinity

def G1Format.codec (F : G1Format) (hF : F.Sound) : Codec F.Pt (2 * F.fqBytes) where
  enc q := F.raw q.1
  length_enc q := by
    rcases q with ⟨_ | ⟨x, y⟩, _⟩
    · exact hF.inf_len
    · simp [G1Format.raw, length_be, two_mul]
  inj := by
    rintro ⟨_ | ⟨x, y⟩, ha⟩ ⟨_ | ⟨x', y'⟩, hb⟩ h
    · rfl
    · exact absurd h.symm (hF.inf_ne x' y' hb)
    · exact absurd h (hF.inf_ne x y ha)
    · change be F.fqBytes x ++ be F.fqBytes y = be F.fqBytes x' ++ be F.fqBytes y' at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp [length_be])
      have hx := be_inj (lt_of_lt_of_le ha.1 hF.p_le) (lt_of_lt_of_le hb.1 hF.p_le) h1
      have hy := be_inj (lt_of_lt_of_le ha.2.1 hF.p_le) (lt_of_lt_of_le hb.2.1 hF.p_le) h2
      subst hx hy
      rfl

/-- BN254 base field modulus. -/
def bn254P : Nat := 21888242871839275222246405745257275088696311157297823662689037894645226208583
/-- BN254 scalar field modulus. -/
def bn254R : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617
/-- BLS12-381 base field modulus. -/
def bls12381P : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
/-- BLS12-381 scalar field modulus. -/
def bls12381R : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

instance : NeZero bn254R := ⟨by decide⟩
instance : NeZero bls12381R := ⟨by decide⟩

theorem bn254R_le : bn254R ≤ 256 ^ 32 := by decide
theorem bls12381R_le : bls12381R ≤ 256 ^ 32 := by decide

/-- BN254 `G1`: `y² = x³ + 3`, 32-byte coordinates, infinity as 64 zero bytes. -/
def bn254G1 : G1Format := ⟨32, bn254P, 3, List.replicate 64 0⟩

/-- BLS12-381 `G1`: `y² = x³ + 4`, 48-byte coordinates, infinity as `0x40 ‖ 0^95`. -/
def bls12381G1 : G1Format := ⟨48, bls12381P, 4, 0x40 :: List.replicate 95 0⟩

/-- `(0, 0)` is not on `y² = x³ + 3`, so no BN254 point encodes as 64 zero bytes. -/
theorem bn254G1_sound : bn254G1.Sound where
  p_le := by decide
  inf_len := by simp [bn254G1]
  inf_ne := by
    intro x y hc h
    have hv := congrArg beVal h
    change beVal (be 32 x ++ be 32 y) = beVal (List.replicate 64 0) at hv
    have hp : bn254P ≤ 256 ^ 32 := by decide
    rw [beVal_append, beVal_replicate_zero, length_be, beVal_be_of_lt (lt_of_lt_of_le hc.1 hp),
      beVal_be_of_lt (lt_of_lt_of_le hc.2.1 hp)] at hv
    obtain ⟨hx0, hy⟩ := Nat.add_eq_zero_iff.mp hv
    have hx : x = 0 := by simpa using hx0
    subst hx hy
    have := hc.2.2
    simp only [bn254G1] at this
    norm_num [bn254P] at this

/-- Every BLS12-381 coordinate is below `2^381`, so the first byte of an affine encoding is
below `0x20` and never the infinity flag `0x40`. -/
theorem bls12381G1_sound : bls12381G1.Sound where
  p_le := by decide
  inf_len := by simp [bls12381G1]
  inf_ne := by
    intro x y hc h
    have hv := congrArg beVal h
    change beVal (be 48 x ++ be 48 y) = beVal (0x40 :: List.replicate 95 0) at hv
    have hp : bls12381P ≤ 256 ^ 48 := by decide
    have hx : x < bls12381P := hc.1
    have hy : y < 256 ^ 48 := lt_of_lt_of_le hc.2.1 hp
    rw [beVal_append, beVal_cons, beVal_replicate_zero, length_be, List.length_replicate,
      beVal_be_of_lt (lt_of_lt_of_le hx hp), beVal_be_of_lt hy] at hv
    have hP : bls12381P + 1 ≤ 32 * 256 ^ 47 := by decide
    have h1 : x * 256 ^ 48 + y < (x + 1) * 256 ^ 48 := by rw [Nat.add_mul, one_mul]; omega
    have h2 : (x + 1) * 256 ^ 48 ≤ 32 * 256 ^ 47 * 256 ^ 48 :=
      Nat.mul_le_mul_right _ (le_trans (Nat.succ_le_of_lt hx) (le_trans (Nat.le_succ _) hP))
    have h3 : (32 * 256 ^ 47 * 256 ^ 48 : Nat) < (0x40 : UInt8).toNat * 256 ^ 95 + 0 := by decide
    omega

/-! ## Verifying key, public inputs and proof messages -/

/-- The VK commitments the transcript hashes, in hash order. -/
structure VkHashed (P : Type) where
  s1 : P
  s2 : P
  s3 : P
  ql : P
  qr : P
  qm : P
  qo : P
  qk : P
  qcp : List P

/-- The full verifying key (`preprocess.rs` `VerifyingKey`); `Q` is the `G2` type. -/
structure VerifyingKey (P Q : Type) (r : Nat) where
  domainSize : Nat
  domainSizeInv : Fin r
  omega : Fin r
  cosetShift : Fin r
  numPublicInputs : Nat
  commitmentConstraintIndexes : List Nat
  ql : P
  qr : P
  qm : P
  qo : P
  qk : P
  s1 : P
  s2 : P
  s3 : P
  qcp : List P
  g1 : P
  g2 : Q
  tauG2 : Q

def VerifyingKey.hashed {P Q : Type} {r : Nat} (vk : VerifyingKey P Q r) : VkHashed P :=
  ⟨vk.s1, vk.s2, vk.s3, vk.ql, vk.qr, vk.qm, vk.qo, vk.qk, vk.qcp⟩

/-- The proof messages in prover order (`prover.rs` `NativeProof`). `claimed` is
`[lin(ζ), L(ζ), R(ζ), O(ζ), S1(ζ), S2(ζ), Qcp_k(ζ)…]`. -/
structure Proof (P : Type) (r : Nat) where
  lCom : P
  rCom : P
  oCom : P
  bsb : List P
  z : P
  h0 : P
  h1 : P
  h2 : P
  claimed : List (Fin r)
  zShifted : Fin r
  wZeta : P
  wZetaOmega : P

/-- A statement (hashed VK part and public inputs) together with a proof. -/
structure Transcript (P : Type) (r : Nat) where
  vk : VkHashed P
  pub : List (Fin r)
  pf : Proof P r

/-- The counts the verifier fixes before hashing (`verify_inner`: `|PI| = vk.num_public_inputs`,
`|C_bsb22| = |Qcp|`, `|claimed| = 6 + |Qcp|`; Solidity: `VK_NB_PUBLIC_INPUTS`, proof size). -/
def Transcript.SameShape {P : Type} {r : Nat} (t t' : Transcript P r) : Prop :=
  t.vk.qcp.length = t'.vk.qcp.length ∧ t.pub.length = t'.pub.length ∧
    t.pf.bsb.length = t'.pf.bsb.length ∧ t.pf.claimed.length = t'.pf.claimed.length

/-! ## Hash inputs -/

/-- `"gamma"` -/
def tagGamma : List UInt8 := [0x67, 0x61, 0x6d, 0x6d, 0x61]
/-- `"beta"` -/
def tagBeta : List UInt8 := [0x62, 0x65, 0x74, 0x61]
/-- `"alpha"` -/
def tagAlpha : List UInt8 := [0x61, 0x6c, 0x70, 0x68, 0x61]
/-- `"zeta"` -/
def tagZeta : List UInt8 := [0x7a, 0x65, 0x74, 0x61]
/-- `"BSB22-Plonk"` -/
def bsb22Dst : List UInt8 := [0x42, 0x53, 0x42, 0x32, 0x32, 0x2d, 0x50, 0x6c, 0x6f, 0x6e, 0x6b]

/-- A 32-byte hash (SHA-256). -/
abbrev Hash := List UInt8 → Vector UInt8 32

/-- A collision of `H`. -/
def Collision (H : Hash) (a b : List UInt8) : Prop := a ≠ b ∧ H a = H b

/-- Distinct inputs whose digests agree mod `r` (every `Collision` is one). -/
def ReducedCollision (r : Nat) [NeZero r] (H : Hash) (a b : List UInt8) : Prop :=
  a ≠ b ∧ modR r (H a).toList = modR r (H b).toList

section Inputs

variable {P : Type} {gw : Nat} (G : Codec P gw) {r : Nat} [NeZero r] (H : Hash)

/-- `derive_gamma`. -/
def gammaInput (vk : VkHashed P) (pub : List (Fin r)) (pf : Proof P r) : List UInt8 :=
  [tagGamma, G.enc vk.s1, G.enc vk.s2, G.enc vk.s3, G.enc vk.ql, G.enc vk.qr, G.enc vk.qm,
    G.enc vk.qo, G.enc vk.qk, vk.qcp.flatMap G.enc, pub.flatMap fr, G.enc pf.lCom,
    G.enc pf.rCom, G.enc pf.oCom].flatten

/-- `derive_beta`. -/
def betaInput (gammaRaw : List UInt8) : List UInt8 := tagBeta ++ gammaRaw

/-- `derive_alpha`. -/
def alphaInput (betaRaw : List UInt8) (pf : Proof P r) : List UInt8 :=
  [tagAlpha, betaRaw, pf.bsb.flatMap G.enc, G.enc pf.z].flatten

/-- `derive_zeta`. -/
def zetaInput (alphaRaw : List UInt8) (pf : Proof P r) : List UInt8 :=
  [tagZeta, alphaRaw, G.enc pf.h0, G.enc pf.h1, G.enc pf.h2].flatten

/-- `derive_gamma_kzg`. -/
def gammaKzgInput (zeta : Fin r) (digests : List P) (claimed : List (Fin r)) (zShifted : Fin r) :
    List UInt8 :=
  [tagGamma, fr zeta, digests.flatMap G.enc, claimed.flatMap fr, fr zShifted].flatten

/-- `derive_batch_verify_random`. -/
def randomInput (folded wZeta z wZetaOmega : P) (zeta gammaKzg : Fin r) : List UInt8 :=
  [G.enc folded, G.enc wZeta, G.enc z, G.enc wZetaOmega, fr zeta, fr gammaKzg].flatten

def rawGamma (t : Transcript P r) : List UInt8 := (H (gammaInput G t.vk t.pub t.pf)).toList
def rawBeta (t : Transcript P r) : List UInt8 := (H (betaInput (rawGamma G H t))).toList
def rawAlpha (t : Transcript P r) : List UInt8 := (H (alphaInput G (rawBeta G H t) t.pf)).toList
def rawZeta (t : Transcript P r) : List UInt8 := (H (zetaInput G (rawAlpha G H t) t.pf)).toList

def gamma (t : Transcript P r) : Fin r := modR r (rawGamma G H t)
def beta (t : Transcript P r) : Fin r := modR r (rawBeta G H t)
def alpha (t : Transcript P r) : Fin r := modR r (rawAlpha G H t)
def zeta (t : Transcript P r) : Fin r := modR r (rawZeta G H t)

/-- The opened digests, in `verify_inner` order: the recomputed linearised commitment `linCom`,
`L R O`, `S1 S2`, `Qcp…`. -/
def kzgDigests (t : Transcript P r) (linCom : P) : List P :=
  linCom :: t.pf.lCom :: t.pf.rCom :: t.pf.oCom :: t.vk.s1 :: t.vk.s2 :: t.vk.qcp

/-- The claimed values, with the recomputed `linEval` in place of the proof's `claimed[0]`. -/
def kzgClaimed (t : Transcript P r) (linEval : Fin r) : List (Fin r) :=
  linEval :: t.pf.claimed.drop 1

def gammaKzgInputOf (t : Transcript P r) (linCom : P) (linEval : Fin r) : List UInt8 :=
  gammaKzgInput G (zeta G H t) (kzgDigests t linCom) (kzgClaimed t linEval) t.pf.zShifted

def gammaKzg (t : Transcript P r) (linCom : P) (linEval : Fin r) : Fin r :=
  modR r (H (gammaKzgInputOf G H t linCom linEval)).toList

/-- The batch randomiser input; `folded` is the `γ_kzg`-folded digest. -/
def randomInputOf (t : Transcript P r) (linCom : P) (linEval : Fin r) (folded : P) : List UInt8 :=
  randomInput G folded t.pf.wZeta t.pf.z t.pf.wZetaOmega (zeta G H t) (gammaKzg G H t linCom linEval)

/-! ### `hash_fr`: RFC 9380 `expand_message_xmd` with SHA-256, 48 output bytes -/

/-- `b0 = H(Z_pad(64) ‖ msg ‖ I2OSP(48, 2) ‖ I2OSP(0, 1) ‖ DST ‖ I2OSP(|DST|, 1))`. -/
def xmdB0Input (msg dst : List UInt8) : List UInt8 :=
  [List.replicate 64 0, msg, [0, 48, 0], dst, [UInt8.ofNat dst.length]].flatten

/-- `b1 = H(b0 ‖ 1 ‖ DST ‖ |DST|)`. -/
def xmdB1Input (b0 dst : List UInt8) : List UInt8 := [b0, [1], dst, [UInt8.ofNat dst.length]].flatten

/-- `b2 = H((b0 ⊕ b1) ‖ 2 ‖ DST ‖ |DST|)`. -/
def xmdB2Input (b0 b1 dst : List UInt8) : List UInt8 :=
  [List.zipWith (· ^^^ ·) b0 b1, [2], dst, [UInt8.ofNat dst.length]].flatten

/-- The 48 uniform bytes `b1 ‖ b2[0..16)`. -/
def xmdUniform (msg dst : List UInt8) : List UInt8 :=
  let b0 := (H (xmdB0Input msg dst)).toList
  let b1 := (H (xmdB1Input b0 dst)).toList
  let b2 := (H (xmdB2Input b0 b1 dst)).toList
  b1 ++ b2.take 16

/-- `hash_fr_bsb22`: the BSB22 commitment challenge. -/
def hashFr (c : P) : Fin r := modR r (xmdUniform H (G.enc c) bsb22Dst)

/-- The in-circuit challenge of the `k`-th BSB22 commitment. -/
def bsbChallenge (t : Transcript P r) (k : Fin t.pf.bsb.length) : Fin r :=
  hashFr G H (r := r) t.pf.bsb[k]

end Inputs

/-! ## Binding -/

section Binding

variable {P : Type} {gw : Nat} (G : Codec P gw) {r : Nat} (hr : r ≤ 256 ^ 32) (H : Hash)

theorem length_flatMap_fr (l : List (Fin r)) : (l.flatMap fr).length = l.length * 32 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, fr, length_be, ih, List.length_cons]; ring

include hr in
theorem flatMap_fr_inj {l l' : List (Fin r)} (hl : l.length = l'.length)
    (h : l.flatMap fr = l'.flatMap fr) : l = l' :=
  (frCodec r hr).flatMap_inj hl h

include hr in
theorem fr_inj {a b : Fin r} (h : fr a = fr b) : a = b := (frCodec r hr).inj h

include hr in
/-- The `γ` input determines the hashed VK part, every public input and `L R O`. -/
theorem gammaInput_inj {vk vk' : VkHashed P} {pub pub' : List (Fin r)} {pf pf' : Proof P r}
    (hq : vk.qcp.length = vk'.qcp.length) (hp : pub.length = pub'.length)
    (h : gammaInput G vk pub pf = gammaInput G vk' pub' pf') :
    vk = vk' ∧ pub = pub' ∧ pf.lCom = pf'.lCom ∧ pf.rCom = pf'.rCom ∧ pf.oCom = pf'.oCom := by
  have e := flatten_inj (by simp [G.length_enc, G.length_flatMap, hq, hp]) h
  simp only [List.cons.injEq] at e
  obtain ⟨-, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, -⟩ := e
  refine ⟨?_, flatMap_fr_inj hr hp e10, G.inj e11, G.inj e12, G.inj e13⟩
  cases vk; cases vk'
  simp only [VkHashed.mk.injEq]
  exact ⟨G.inj e1, G.inj e2, G.inj e3, G.inj e4, G.inj e5, G.inj e6, G.inj e7, G.inj e8,
    G.flatMap_inj hq e9⟩

theorem betaInput_inj {a b : List UInt8} (h : betaInput a = betaInput b) : a = b :=
  List.append_cancel_left h

theorem alphaInput_inj {a b : List UInt8} {pf pf' : Proof P r} (ha : a.length = b.length)
    (hb : pf.bsb.length = pf'.bsb.length) (h : alphaInput G a pf = alphaInput G b pf') :
    a = b ∧ pf.bsb = pf'.bsb ∧ pf.z = pf'.z := by
  have e := flatten_inj (by simp [G.length_enc, G.length_flatMap, ha, hb]) h
  simp only [List.cons.injEq] at e
  obtain ⟨-, e1, e2, e3, -⟩ := e
  exact ⟨e1, G.flatMap_inj hb e2, G.inj e3⟩

theorem zetaInput_inj {a b : List UInt8} {pf pf' : Proof P r} (ha : a.length = b.length)
    (h : zetaInput G a pf = zetaInput G b pf') :
    a = b ∧ pf.h0 = pf'.h0 ∧ pf.h1 = pf'.h1 ∧ pf.h2 = pf'.h2 := by
  have e := flatten_inj (by simp [G.length_enc, ha]) h
  simp only [List.cons.injEq] at e
  obtain ⟨-, e1, e2, e3, e4, -⟩ := e
  exact ⟨e1, G.inj e2, G.inj e3, G.inj e4⟩

include hr in
theorem gammaKzgInput_inj {z z' zs zs' : Fin r} {d d' : List P} {c c' : List (Fin r)}
    (hd : d.length = d'.length) (hc : c.length = c'.length)
    (h : gammaKzgInput G z d c zs = gammaKzgInput G z' d' c' zs') :
    z = z' ∧ d = d' ∧ c = c' ∧ zs = zs' := by
  have e := flatten_inj (by simp [fr, length_be, G.length_flatMap, hd, hc]) h
  simp only [List.cons.injEq] at e
  obtain ⟨-, e1, e2, e3, e4, -⟩ := e
  exact ⟨fr_inj hr e1, G.flatMap_inj hd e2, flatMap_fr_inj hr hc e3, fr_inj hr e4⟩

include hr in
theorem randomInput_inj {f w z wo f' w' z' wo' : P} {a b a' b' : Fin r}
    (h : randomInput G f w z wo a b = randomInput G f' w' z' wo' a' b') :
    f = f' ∧ w = w' ∧ z = z' ∧ wo = wo' ∧ a = a' ∧ b = b' := by
  have e := flatten_inj (by simp [fr, length_be, G.length_enc]) h
  simp only [List.cons.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, -⟩ := e
  exact ⟨G.inj e1, G.inj e2, G.inj e3, G.inj e4, fr_inj hr e5, fr_inj hr e6⟩

/-- Statement and round-1 messages agree. -/
def AgreeGamma (t t' : Transcript P r) : Prop :=
  t.vk = t'.vk ∧ t.pub = t'.pub ∧ t.pf.lCom = t'.pf.lCom ∧ t.pf.rCom = t'.pf.rCom ∧
    t.pf.oCom = t'.pf.oCom

/-- … and the BSB22 commitments and `Z`. -/
def AgreeAlpha (t t' : Transcript P r) : Prop :=
  AgreeGamma t t' ∧ t.pf.bsb = t'.pf.bsb ∧ t.pf.z = t'.pf.z

/-- … and the quotient shards. -/
def AgreeZeta (t t' : Transcript P r) : Prop :=
  AgreeAlpha t t' ∧ t.pf.h0 = t'.pf.h0 ∧ t.pf.h1 = t'.pf.h1 ∧ t.pf.h2 = t'.pf.h2

/-- A collision of `H` at one of the four chained inputs of `t, t'`. -/
def ChainCollision [NeZero r] (t t' : Transcript P r) : Prop :=
  Collision H (gammaInput G t.vk t.pub t.pf) (gammaInput G t'.vk t'.pub t'.pf) ∨
    Collision H (betaInput (rawGamma G H t)) (betaInput (rawGamma G H t')) ∨
    Collision H (alphaInput G (rawBeta G H t) t.pf) (alphaInput G (rawBeta G H t') t'.pf) ∨
    Collision H (zetaInput G (rawAlpha G H t) t.pf) (zetaInput G (rawAlpha G H t') t'.pf)

include hr in
/-- `γ_raw` binds the hashed VK part, the public inputs and `L R O`, or exhibits a collision. -/
theorem rawGamma_binds [NeZero r] {t t' : Transcript P r} (hs : t.SameShape t')
    (h : rawGamma G H t = rawGamma G H t') :
    Collision H (gammaInput G t.vk t.pub t.pf) (gammaInput G t'.vk t'.pub t'.pf) ∨
      AgreeGamma t t' := by
  by_cases e : gammaInput G t.vk t.pub t.pf = gammaInput G t'.vk t'.pub t'.pf
  · exact .inr (gammaInput_inj G hr hs.1 hs.2.1 e)
  · exact .inl ⟨e, Vector.toList_inj.mp h⟩

include hr in
/-- `β_raw` binds everything `γ_raw` binds: `β` is a function of `γ_raw` alone, and no prover
message lies between the two challenges. -/
theorem rawBeta_binds [NeZero r] {t t' : Transcript P r} (hs : t.SameShape t')
    (h : rawBeta G H t = rawBeta G H t') :
    Collision H (gammaInput G t.vk t.pub t.pf) (gammaInput G t'.vk t'.pub t'.pf) ∨
      Collision H (betaInput (rawGamma G H t)) (betaInput (rawGamma G H t')) ∨
      AgreeGamma t t' := by
  by_cases e : betaInput (rawGamma G H t) = betaInput (rawGamma G H t')
  · rcases rawGamma_binds G hr H hs (betaInput_inj e) with c | a
    · exact .inl c
    · exact .inr (.inr a)
  · exact .inr (.inl ⟨e, Vector.toList_inj.mp h⟩)

include hr in
theorem rawAlpha_binds [NeZero r] {t t' : Transcript P r} (hs : t.SameShape t')
    (h : rawAlpha G H t = rawAlpha G H t') :
    Collision H (gammaInput G t.vk t.pub t.pf) (gammaInput G t'.vk t'.pub t'.pf) ∨
      Collision H (betaInput (rawGamma G H t)) (betaInput (rawGamma G H t')) ∨
      Collision H (alphaInput G (rawBeta G H t) t.pf) (alphaInput G (rawBeta G H t') t'.pf) ∨
      AgreeAlpha t t' := by
  by_cases e : alphaInput G (rawBeta G H t) t.pf = alphaInput G (rawBeta G H t') t'.pf
  · obtain ⟨e1, e2, e3⟩ := alphaInput_inj G (by simp [rawBeta]) hs.2.2.1 e
    rcases rawBeta_binds G hr H hs e1 with c | c | a
    · exact .inl c
    · exact .inr (.inl c)
    · exact .inr (.inr (.inr ⟨a, e2, e3⟩))
  · exact .inr (.inr (.inl ⟨e, Vector.toList_inj.mp h⟩))

include hr in
/-- `ζ_raw` binds the statement and every prover message before it, or exhibits a collision. -/
theorem rawZeta_binds [NeZero r] {t t' : Transcript P r} (hs : t.SameShape t')
    (h : rawZeta G H t = rawZeta G H t') : ChainCollision G H t t' ∨ AgreeZeta t t' := by
  by_cases e : zetaInput G (rawAlpha G H t) t.pf = zetaInput G (rawAlpha G H t') t'.pf
  · obtain ⟨e1, e2, e3, e4⟩ := zetaInput_inj G (by simp [rawAlpha]) e
    rcases rawAlpha_binds G hr H hs e1 with c | c | c | a
    · exact .inl (.inl c)
    · exact .inl (.inr (.inl c))
    · exact .inl (.inr (.inr (.inl c)))
    · exact .inr ⟨a, e2, e3, e4⟩
  · exact .inl (.inr (.inr (.inr ⟨e, Vector.toList_inj.mp h⟩)))

include hr in
/-- The reduced `ζ` binds as `ζ_raw` does, up to a collision of the digest mod `r`. -/
theorem zeta_binds [NeZero r] {t t' : Transcript P r} (hs : t.SameShape t') (h : zeta G H t = zeta G H t') :
    ReducedCollision r H (zetaInput G (rawAlpha G H t) t.pf) (zetaInput G (rawAlpha G H t') t'.pf) ∨
      ChainCollision G H t t' ∨ AgreeZeta t t' := by
  by_cases e : zetaInput G (rawAlpha G H t) t.pf = zetaInput G (rawAlpha G H t') t'.pf
  · exact .inr (rawZeta_binds G hr H hs (by simp only [rawZeta, e]))
  · exact .inl ⟨e, h⟩

theorem length_kzgDigests (t : Transcript P r) (c : P) : (kzgDigests t c).length = 6 + t.vk.qcp.length := by
  simp [kzgDigests]; omega

theorem length_kzgClaimed (t : Transcript P r) (v : Fin r) :
    (kzgClaimed t v).length = 1 + (t.pf.claimed.length - 1) := by
  simp [kzgClaimed]; omega

include hr in
/-- `γ_kzg`'s input binds the opened digests, the claimed values and `Z(ωζ)`, and through `ζ`
the statement and every earlier prover message. -/
theorem gammaKzgInput_binds [NeZero r] {t t' : Transcript P r} (hs : t.SameShape t') {c c' : P} {v v' : Fin r}
    (h : gammaKzgInputOf G H t c v = gammaKzgInputOf G H t' c' v') :
    kzgDigests t c = kzgDigests t' c' ∧ kzgClaimed t v = kzgClaimed t' v' ∧
      t.pf.zShifted = t'.pf.zShifted ∧
      (ReducedCollision r H (zetaInput G (rawAlpha G H t) t.pf) (zetaInput G (rawAlpha G H t') t'.pf) ∨
        ChainCollision G H t t' ∨ AgreeZeta t t') := by
  obtain ⟨e1, e2, e3, e4⟩ := gammaKzgInput_inj G hr
    (by rw [length_kzgDigests, length_kzgDigests, hs.1])
    (by rw [length_kzgClaimed, length_kzgClaimed, hs.2.2.2]) h
  exact ⟨e2, e3, e4, zeta_binds G hr H hs e1⟩

include hr in
/-- The batch randomiser's input binds `[F]`, both opening proofs, `Z`, and through `γ_kzg` and `ζ`
everything before them, up to a collision (of `H`, or of `H mod r`). -/
theorem random_binds [NeZero r] {t t' : Transcript P r} (hs : t.SameShape t') {c c' f f' : P} {v v' : Fin r}
    (h : randomInputOf G H t c v f = randomInputOf G H t' c' v' f') :
    f = f' ∧ t.pf.wZeta = t'.pf.wZeta ∧ t.pf.z = t'.pf.z ∧ t.pf.wZetaOmega = t'.pf.wZetaOmega ∧
      (ReducedCollision r H (gammaKzgInputOf G H t c v) (gammaKzgInputOf G H t' c' v') ∨
        (kzgDigests t c = kzgDigests t' c' ∧ kzgClaimed t v = kzgClaimed t' v' ∧
          t.pf.zShifted = t'.pf.zShifted)) ∧
      (ReducedCollision r H (zetaInput G (rawAlpha G H t) t.pf) (zetaInput G (rawAlpha G H t') t'.pf) ∨
        ChainCollision G H t t' ∨ AgreeZeta t t') := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := randomInput_inj G hr h
  refine ⟨e1, e2, e3, e4, ?_, zeta_binds G hr H hs e5⟩
  by_cases e : gammaKzgInputOf G H t c v = gammaKzgInputOf G H t' c' v'
  · obtain ⟨d1, d2, d3, -⟩ := gammaKzgInput_binds G hr H hs e
    exact .inr ⟨d1, d2, d3⟩
  · exact .inl ⟨e, e6⟩

/-- An `expand_message_xmd` break between two messages: a collision of `H` at `b0` or `b1`, or
distinct uniform strings that agree mod `r`. -/
def XmdBreak (r : Nat) [NeZero r] (H : Hash) (m m' : List UInt8) : Prop :=
  Collision H (xmdB0Input m bsb22Dst) (xmdB0Input m' bsb22Dst) ∨
    Collision H (xmdB1Input (H (xmdB0Input m bsb22Dst)).toList bsb22Dst)
      (xmdB1Input (H (xmdB0Input m' bsb22Dst)).toList bsb22Dst) ∨
    (xmdUniform H m bsb22Dst ≠ xmdUniform H m' bsb22Dst ∧
      modR r (xmdUniform H m bsb22Dst) = modR r (xmdUniform H m' bsb22Dst))

/-- `hash_fr` binds the commitment. -/
theorem hashFr_binds [NeZero r] {c c' : P} (h : hashFr G H (r := r) c = hashFr G H c') :
    c = c' ∨ XmdBreak r H (G.enc c) (G.enc c') := by
  by_cases eu : xmdUniform H (G.enc c) bsb22Dst = xmdUniform H (G.enc c') bsb22Dst
  · simp only [xmdUniform] at eu
    have eb1 := (List.append_inj eu (by simp)).1
    by_cases e1 : xmdB1Input (H (xmdB0Input (G.enc c) bsb22Dst)).toList bsb22Dst =
        xmdB1Input (H (xmdB0Input (G.enc c') bsb22Dst)).toList bsb22Dst
    · have eb0 := flatten_inj (by simp) e1
      simp only [List.cons.injEq] at eb0
      by_cases e0 : xmdB0Input (G.enc c) bsb22Dst = xmdB0Input (G.enc c') bsb22Dst
      · have e := flatten_inj (by simp [G.length_enc]) e0
        simp only [List.cons.injEq] at e
        exact .inl (G.inj e.2.1)
      · exact .inr (.inl ⟨e0, Vector.toList_inj.mp eb0.1⟩)
    · exact .inr (.inr (.inl ⟨e1, Vector.toList_inj.mp eb1⟩))
  · exact .inr (.inr (.inr ⟨eu, h⟩))

end Binding

/-! ## What the challenges do not depend on -/

section Independence

variable {P Q : Type} {gw : Nat} (G : Codec P gw) {r : Nat} (H : Hash)

/-- `γ` reads only the hashed VK part. The other fields (`n`, `1/n`, `ω`, `k`, `|PI|`, the
commitment row indexes, `[1]₁`, `[1]₂`, `[τ]₂`) are bound by the trusted VK digest that
`verify_inner` compares before anything else (`vk.sha256()` serialises every field), and in
Solidity by the verifier's code hash. -/
theorem gammaInput_unhashed_vk {vk vk' : VerifyingKey P Q r} (h : vk.hashed = vk'.hashed)
    (pub : List (Fin r)) (pf : Proof P r) :
    gammaInput G vk.hashed pub pf = gammaInput G vk'.hashed pub pf := by
  rw [h]

/-- `γ_raw` (and so `β`) ignores every message after `L R O`, including the BSB22 commitments,
although the native prover computes them before `L R O`. This loses no binding: the commitment
row forces `L(ω^(np+cci)) = hash_fr(C)` and `L` is hashed into `γ`, so replacing `C` after `γ`
needs a second preimage of `hash_fr`; the `Qcp·Pi2` gate rows that tie `C` to the committed wires
are checked only at `ζ`, after `α` hashes `C` directly. -/
theorem rawGamma_ignores_later [NeZero r] {t t' : Transcript P r} (h : AgreeGamma t t') :
    rawGamma G H t = rawGamma G H t' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [rawGamma, gammaInput, h1, h2, h3, h4, h5]

theorem rawBeta_of_rawGamma [NeZero r] {t t' : Transcript P r} (h : rawGamma G H t = rawGamma G H t') :
    rawBeta G H t = rawBeta G H t' := by
  simp only [rawBeta, h]

/-- The BSB22 challenge does not depend on the public inputs, the VK, or any other message.
Binding still holds for the terminal circuit: the in-circuit check that uses the challenge
(`Scs.Satisfied`: `w gamma = H (committed.map w)`) is the LogUp balance, whose event
`ChallengeGood` is a function of the committed values only (`Aiur.Plonk.committed_binds`), and the
committed list `commitList` contains every message cell of every table, including the root table
whose cells `0, 1` are the two public statement limbs. Public inputs are copy-constrained to
committed cells, so a prover cannot change them after seeing the challenge without changing `C`;
the remaining uncommitted wires (LogUp accumulators, inverses, the `β` gadget) are chosen after
the challenge by design and enter no message. Grinding `C` (through its free blinding
coefficient) gives one oracle query per attempt, the usual `q·ε` bound. -/
theorem bsbChallenge_ignores_publics [NeZero r] (t : Transcript P r) (pub : List (Fin r))
    (k : Fin t.pf.bsb.length) :
    bsbChallenge G H { t with pub := pub } k = bsbChallenge G H t k := rfl

/-- `γ_kzg` reads the recomputed linearised evaluation, never the proof's `claimed[0]`. -/
theorem gammaKzgOf_ignores_claimed_head [NeZero r] (t : Transcript P r) (a : Fin r) (c : P) (v : Fin r) :
    gammaKzgInputOf G H { t with pf := { t.pf with claimed := a :: t.pf.claimed.drop 1 } } c v =
      gammaKzgInputOf G H t c v := by
  simp [gammaKzgInputOf, kzgClaimed, kzgDigests, zeta, rawZeta, rawAlpha, rawBeta, rawGamma,
    gammaInput, alphaInput, zetaInput]

/-! ### Layout facts -/

/-- The `γ` layout is not self-delimiting: moving the last `Qcp` point into two leading public
inputs whose bytes equal its encoding leaves the input unchanged. Binding therefore needs the
counts `|Qcp|` and `|PI|` fixed before hashing (`SameShape`), which both verifiers enforce from
the pinned VK. -/
theorem gammaInput_qcp_pub_shift (vk : VkHashed P) (q : P) (a b : Fin r) (pub : List (Fin r))
    (pf : Proof P r) (h : G.enc q = fr a ++ fr b) :
    gammaInput G { vk with qcp := vk.qcp ++ [q] } pub pf = gammaInput G vk (a :: b :: pub) pf := by
  simp [gammaInput, List.flatMap_append, h]

/-- The BN254 generator `(1, 2)`. -/
def bn254Gen : bn254G1.Pt :=
  ⟨some (1, 2), show 1 < bn254P ∧ 2 < bn254P ∧ 2 * 2 % bn254P = (1 * 1 * 1 + 3) % bn254P by decide⟩

/-- A concrete instance: one `Qcp` equal to the BN254 generator and no public inputs hashes
exactly like no `Qcp` and public inputs `(1, 2)`. -/
theorem bn254_gammaInput_ambiguous (vk : VkHashed bn254G1.Pt) (pf : Proof bn254G1.Pt bn254R) :
    gammaInput (bn254G1.codec bn254G1_sound) { vk with qcp := vk.qcp ++ [bn254Gen] } [] pf =
      gammaInput (bn254G1.codec bn254G1_sound) vk [⟨1, by decide⟩, ⟨2, by decide⟩] pf :=
  gammaInput_qcp_pub_shift _ vk bn254Gen _ _ [] pf rfl

/-- `γ` and `γ_kzg` use the same tag `"gamma"`. -/
theorem gamma_gammaKzg_tag (vk : VkHashed P) (pub : List (Fin r)) (pf : Proof P r) (z zs : Fin r)
    (d : List P) (c : List (Fin r)) :
    (gammaInput G vk pub pf).take 5 = tagGamma ∧ (gammaKzgInput G z d c zs).take 5 = tagGamma := by
  constructor <;> simp [gammaInput, gammaKzgInput, tagGamma]

theorem length_gammaInput (vk : VkHashed P) (pub : List (Fin r)) (pf : Proof P r) :
    (gammaInput G vk pub pf).length = 5 + gw * (11 + vk.qcp.length) + 32 * pub.length := by
  simp [gammaInput, G.length_enc, G.length_flatMap, tagGamma]; ring

theorem length_alphaInput (b : List UInt8) (pf : Proof P r) :
    (alphaInput G b pf).length = 5 + b.length + gw * pf.bsb.length + gw := by
  simp [alphaInput, tagAlpha, G.length_enc, G.length_flatMap]; ring

theorem length_gammaKzgInput (z zs : Fin r) (d : List P) (c : List (Fin r)) :
    (gammaKzgInput G z d c zs).length = 69 + gw * d.length + 32 * c.length := by
  simp [gammaKzgInput, fr, length_be, G.length_flatMap, tagGamma]; ring

/-- The two `"gamma"` inputs of one verification have equal lengths only if
`5·gw + 32·|PI| = 256 + 32·|Qcp|` (`|Qcp| = |PI| + 2` for BN254, `|PI| + 7` for BLS12-381).
With the single commitment the native prover requires, and `gw ≥ 64`, they always differ, so no
`γ_kzg` query can coincide with a `γ` query. -/
theorem gammaInput_ne_gammaKzgInput (hgw : 64 ≤ gw) (t : Transcript P r) (c : P) (v z zs : Fin r)
    (hq : t.vk.qcp.length = 1) :
    gammaInput G t.vk t.pub t.pf ≠
      gammaKzgInput G z (kzgDigests t c) (kzgClaimed t v) zs ∨
      (kzgClaimed t v).length ≠ 7 := by
  by_cases hc : (kzgClaimed t v).length = 7
  · left
    intro e
    have := congrArg List.length e
    rw [length_gammaInput, length_gammaKzgInput, length_kzgDigests, hc, hq] at this
    omega
  · exact .inr hc

/-- The SHA-256 input lengths of the deployed BN254 shape (`|PI| = 2`, one BSB22 commitment):
`γ` 837, `β` 36, `α` 165, `ζ` 228, `γ_kzg` 741, `u` 320, XMD `b0` 143, `b1`/`b2` 45. They are
pairwise distinct, so no two roles ever query `H` at the same point. -/
theorem deployed_bn254_lengths (t : Transcript bn254G1.Pt bn254R) (hq : t.vk.qcp.length = 1)
    (hp : t.pub.length = 2) (hb : t.pf.bsb.length = 1) (hc : t.pf.claimed.length = 7)
    (H : Hash) (c f : bn254G1.Pt) (v : Fin bn254R) (b0 b1 : List UInt8) (hb0 : b0.length = 32)
    (hb1 : b1.length = 32) :
    let G := bn254G1.codec bn254G1_sound
    (gammaInput G t.vk t.pub t.pf).length = 837 ∧
      (betaInput (rawGamma G H t)).length = 36 ∧
      (alphaInput G (rawBeta G H t) t.pf).length = 165 ∧
      (zetaInput G (rawAlpha G H t) t.pf).length = 228 ∧
      (gammaKzgInputOf G H t c v).length = 741 ∧
      (randomInputOf G H t c v f).length = 320 ∧
      (xmdB0Input (G.enc c) bsb22Dst).length = 143 ∧
      (xmdB1Input b0 bsb22Dst).length = 45 ∧
      (xmdB2Input b0 b1 bsb22Dst).length = 45 ∧
      [837, 36, 165, 228, 741, 320, 143, 45].Nodup := by
  intro G
  have hG : ∀ q, (G.enc q).length = 64 := G.length_enc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · rw [length_gammaInput, hq, hp]; decide
  · simp [betaInput, rawGamma, tagBeta]
  · rw [length_alphaInput, hb, rawBeta, Vector.length_toList]; decide
  · simp [zetaInput, rawAlpha, tagZeta, hG]
  · rw [gammaKzgInputOf, length_gammaKzgInput, length_kzgDigests, length_kzgClaimed, hq, hc]; decide
  · simp [randomInputOf, randomInput, hG, fr, length_be]
  · simp [xmdB0Input, hG, bsb22Dst]
  · simp [xmdB1Input, hb0, bsb22Dst]
  · simp [xmdB2Input, hb0, hb1, bsb22Dst]

end Independence

/-! ## Bias of the reduction mod `r` -/

/-- At most `⌈N / r⌉` integers below `N` share a residue mod `r`. -/
theorem card_mod_eq_le (N r c : Nat) (hr : 0 < r) :
    ((Finset.range N).filter (fun d => d % r = c)).card ≤ (N + r - 1) / r := by
  have hlt := Nat.lt_div_mul_add (a := N + r - 1) hr
  calc ((Finset.range N).filter (fun d => d % r = c)).card
      ≤ (Finset.range ((N + r - 1) / r)).card := by
        apply Finset.card_le_card_of_injOn (fun d => d / r)
        · intro d hd
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hd
          simp only [Finset.coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul hr]
          omega
        · intro a ha b hb e
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
          simp only at e
          rw [← Nat.div_add_mod a r, ← Nat.div_add_mod b r, e, ha.2, hb.2]
    _ = (N + r - 1) / r := Finset.card_range _

/-- The multiplicative loss over `1/r` of reducing a uniform value below `N` mod `r`. -/
def modBias (r N : Nat) : ℚ := ((r * ((N + r - 1) / r) : Nat) : ℚ) / N

/-- For `d` uniform below `N`, `Pr[d mod r = c] ≤ modBias r N · (1/r)`. -/
theorem modBias_prob_le (N r c : Nat) (hr : 0 < r) (hN : 0 < N) :
    (((Finset.range N).filter (fun d => d % r = c)).card : ℚ) / N ≤ modBias r N * (1 / r) := by
  have h := card_mod_eq_le N r c hr
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [modBias]
  generalize (N + r - 1) / r = q at h ⊢
  have e : ((r * q : Nat) : ℚ) / N * (1 / r) = q / N := by
    push_cast
    field_simp
  rw [e]
  gcongr

/-- BN254: `⌈2^256 / r⌉ = 6`, so every 32-byte challenge (`γ, β, α, ζ, γ_kzg, u`) hits a fixed
residue with probability at most `6 / 2^256 = (6r / 2^256) · (1/r)`, a loss factor in
`(1.13, 1.14)`. -/
theorem bn254_bias :
    (2 ^ 256 + bn254R - 1) / bn254R = 6 ∧
      modBias bn254R (2 ^ 256) = 6 * bn254R / 2 ^ 256 ∧
      (113 / 100 : ℚ) < modBias bn254R (2 ^ 256) ∧ modBias bn254R (2 ^ 256) < 114 / 100 := by
  have h6 : (2 ^ 256 + bn254R - 1) / bn254R = 6 := by decide
  refine ⟨h6, ?_, ?_, ?_⟩ <;> simp only [modBias, h6] <;> norm_num [bn254R]

/-- BLS12-381 (`r < 2^255`): `⌈2^256 / r⌉ = 3`, loss factor `3r / 2^256 ∈ (1.35, 1.36)`. -/
theorem bls12381_bias :
    (2 ^ 256 + bls12381R - 1) / bls12381R = 3 ∧
      modBias bls12381R (2 ^ 256) = 3 * bls12381R / 2 ^ 256 ∧
      (135 / 100 : ℚ) < modBias bls12381R (2 ^ 256) ∧ modBias bls12381R (2 ^ 256) < 136 / 100 := by
  have h3 : (2 ^ 256 + bls12381R - 1) / bls12381R = 3 := by decide
  refine ⟨h3, ?_, ?_, ?_⟩ <;> simp only [modBias, h3] <;> norm_num [bls12381R]

/-- `r · ⌈N / r⌉ ≤ N + r - 1`, so the loss factor is below `1 + r / N`. -/
theorem modBias_lt (r N : Nat) (hN : 0 < N) : modBias r N < 1 + (r : ℚ) / N := by
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have h : r * ((N + r - 1) / r) ≤ N + r - 1 := Nat.mul_div_le (N + r - 1) r
  have h' : r * ((N + r - 1) / r) < N + r := by omega
  rw [modBias, div_lt_iff₀ hN', add_mul, one_mul, div_mul_cancel₀ _ hN'.ne']
  exact_mod_cast h'

set_option exponentiation.threshold 512 in
/-- `hash_fr` reduces 48 uniform bytes: loss factor below `1 + 2^-128` on BN254. -/
theorem bn254_xmd_bias : modBias bn254R (2 ^ 384) < 1 + 1 / 2 ^ 128 := by
  refine lt_of_lt_of_le (modBias_lt _ _ (by positivity)) ?_
  have : (bn254R : ℚ) * 2 ^ 128 ≤ 2 ^ 384 := by
    have h : bn254R * 2 ^ 128 ≤ 2 ^ 384 := by decide
    exact_mod_cast h
  rw [add_le_add_iff_left, Nat.cast_pow, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using this

set_option exponentiation.threshold 512 in
/-- … and on BLS12-381. -/
theorem bls12381_xmd_bias : modBias bls12381R (2 ^ 384) < 1 + 1 / 2 ^ 128 := by
  refine lt_of_lt_of_le (modBias_lt _ _ (by positivity)) ?_
  have : (bls12381R : ℚ) * 2 ^ 128 ≤ 2 ^ 384 := by
    have h : bls12381R * 2 ^ 128 ≤ 2 ^ 384 := by decide
    exact_mod_cast h
  rw [add_le_add_iff_left, Nat.cast_pow, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using this

end IxCCAiur.Compression.PlonkTranscript
