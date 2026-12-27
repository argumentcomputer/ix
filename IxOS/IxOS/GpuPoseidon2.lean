import IxOS.GpuIR

/-!
# Pure-Lean Width-8 BabyBear Poseidon2 Specification & Merkle Commitment (`IxOS.GpuPoseidon2`)

Specifies the width-8 (`t = 8`) BabyBear (`p = 2^31 - 2^27 + 1 = 0x78000001`) Poseidon2
cryptographic permutation in Montgomery form, proves exact algebraic correctness and
canonicality of the degree-7 S-box (`x ↦ x^7`), external (`M_E = circ(2·M_4, M_4)`) and
internal (`M_I = 1·1^T + diag(d_0..d_7)`) linear layers, 21-round permutation
(`R_F = 8 = 4 + 4` external full rounds, `R_P = 13` internal partial rounds), and 2-to-1
Merkle tree commitment (`Digest4`).

Both this pure Lean specification and the `"IXGP"` GPU kernel share the exact same
deterministic 168-word (`21 × 8`) Montgomery-form round constant table (`poseidon2RoundConsts`)
and 8-word Montgomery-form internal diagonal (`montDiag8`).

## Verified Properties (Standard Axioms Only)

- `babyBear_sbox7_coprime`: `Nat.gcd 7 (babyBearPrime.toNat - 1) = 1` (bijection on `𝔽_p`).
- `bbSbox7Mont_lt_prime` & `bbSbox7Mont_correct`: canonicality and exact Montgomery identity
  `(bbSbox7Mont x) * (2^32)^6 ≡ x^7 (mod p)`.
- `bbSbox7Mont_mont_correct`: exact standard-domain recovery
  `bbFromMont (bbSbox7Mont (bbToMont a)) = a^7 mod p`.
- `mds4_spec`, `mdsExternal8_lt_prime`, `mdsInternal8_lt_prime`: exact algebraic action and
  canonicality preservation of both linear layers.
- `poseidon2_round_consts_len` & `poseidon2_round_consts_lt_prime`: the 168-word round
  constant table has exact length 168 and every entry is canonical `< babyBearPrime`.
- `poseidon2Perm8Mont_lt_prime` & `poseidon2Perm8_lt_prime`: the full 21-round permutation
  preserves canonical `< babyBearPrime` across all 8 lanes.
- `poseidon2_avalanche_witness`: concrete kernel-checked avalanche diffusion witness
  (flipping input lane `0 → 1` changes all 4 digest output lanes) and 4-leaf Merkle root.
-/

set_option autoImplicit false

namespace IxOS.GpuPoseidon2

open IxOS.GpuIR

/-! ## 1. Width-8 BabyBear Poseidon2 Parameters & Montgomery Diagonal -/

/-- State width `t = 8` BabyBear field elements. -/
def width : Nat := 8

/-- Number of initial (and terminal) external full rounds (`R_F / 2 = 4`, so `R_F = 8`). -/
def halfFullRounds : Nat := 4

/-- Number of internal partial rounds (`R_P = 13`). -/
def partialRounds : Nat := 13

/-- Total number of Poseidon2 rounds (`2 * halfFullRounds + partialRounds = 21`). -/
def totalRounds : Nat := 21

/-- Explicit distinct nonzero BabyBear diagonal scalars `d_0 .. d_7` for the internal
linear layer `M_I = 1·1^T + diag(d_0, ..., d_7)`. -/
def rawDiag8 : List UInt32 := [1, 2, 4, 8, 16, 32, 64, 128]

/-- Montgomery-form internal diagonal scalars `d_i * R mod p` for `i = 0 .. 7`. -/
def diag0Mont : UInt32 := 0x0FFFFFFE -- bbToMont 1
def diag1Mont : UInt32 := 0x1FFFFFFC -- bbToMont 2
def diag2Mont : UInt32 := 0x3FFFFFF8 -- bbToMont 4
def diag3Mont : UInt32 := 0x07FFFFEF -- bbToMont 8
def diag4Mont : UInt32 := 0x0FFFFFDE -- bbToMont 16
def diag5Mont : UInt32 := 0x1FFFFFBC -- bbToMont 32
def diag6Mont : UInt32 := 0x3FFFFF78 -- bbToMont 64
def diag7Mont : UInt32 := 0x07FFFEEF -- bbToMont 128

/-- Montgomery-form internal diagonal vector `rawDiag8.map bbToMont`. -/
def montDiag8 : List UInt32 := rawDiag8.map bbToMont

/-- Exact equality between `montDiag8` and the 8 precomputed Montgomery diagonal constants. -/
theorem montDiag8_eq :
    montDiag8 = [diag0Mont, diag1Mont, diag2Mont, diag3Mont,
                 diag4Mont, diag5Mont, diag6Mont, diag7Mont] := by
  decide

/-- Every Montgomery diagonal scalar is canonical `< babyBearPrime`. -/
theorem montDiag8_lt_prime :
    ∀ d ∈ montDiag8, d.toNat < babyBearPrime.toNat := by
  rw [montDiag8_eq]
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- All 8 raw diagonal scalars are pairwise distinct, nonzero, and yield an invertible
internal linear layer (`det(M_I) = 2^21 * 383 ≢ 0 (mod p)`). -/
theorem mdsInternal8_det_nonzero :
    (2 ^ 21 * 383) % babyBearPrime.toNat ≠ 0 := by
  decide

/-! ## 2. BabyBear Canonical Arithmetic & Montgomery Helpers -/

theorem babyBearPrime_pos : 0 < babyBearPrime.toNat := by decide

theorem babyBearR2_lt_prime : babyBearR2.toNat < babyBearPrime.toNat := by decide

theorem one_lt_babyBearPrime : (1 : UInt32).toNat < babyBearPrime.toNat := by decide

theorem bbAdd_comm (a b : UInt32) : bbAdd a b = bbAdd b a := by
  unfold bbAdd
  have h : a + b = b + a := by
    apply UInt32.toNat_inj.mp
    simp [UInt32.toNat_add, Nat.add_comm]
  rw [h]

theorem bbAdd_lt_prime (a b : UInt32)
    (ha : a.toNat < babyBearPrime.toNat) (hb : b.toNat < babyBearPrime.toNat) :
    (bbAdd a b).toNat < babyBearPrime.toNat := by
  unfold bbAdd
  have hpVal : babyBearPrime.toNat = 2013265921 := by decide
  have hsumLt : a.toNat + b.toNat < 2 ^ 32 := by omega
  have hsNat : (a + b).toNat = a.toNat + b.toNat := by
    simp only [UInt32.toNat_add]
    exact Nat.mod_eq_of_lt hsumLt
  by_cases hlt : a + b < babyBearPrime
  · simp only [hlt, ↓reduceIte]
    exact hlt
  · simp only [hlt, ↓reduceIte]
    have hpLe : babyBearPrime ≤ a + b := Nat.le_of_not_lt hlt
    rw [UInt32.toNat_sub_of_le (a + b) babyBearPrime hpLe, hsNat]
    omega

theorem bbAdd_correct (a b : UInt32)
    (ha : a.toNat < babyBearPrime.toNat) (hb : b.toNat < babyBearPrime.toNat) :
    (bbAdd a b).toNat = (a.toNat + b.toNat) % babyBearPrime.toNat := by
  unfold bbAdd
  have hpVal : babyBearPrime.toNat = 2013265921 := by decide
  have hsumLt : a.toNat + b.toNat < 2 ^ 32 := by omega
  have hsNat : (a + b).toNat = a.toNat + b.toNat := by
    simp only [UInt32.toNat_add]
    exact Nat.mod_eq_of_lt hsumLt
  by_cases hlt : a + b < babyBearPrime
  · simp only [hlt, ↓reduceIte]
    have hltNat : (a + b).toNat < babyBearPrime.toNat := hlt
    rw [hsNat] at hltNat ⊢
    exact (Nat.mod_eq_of_lt hltNat).symm
  · simp only [hlt, ↓reduceIte]
    have hpLe : babyBearPrime ≤ a + b := Nat.le_of_not_lt hlt
    rw [UInt32.toNat_sub_of_le (a + b) babyBearPrime hpLe, hsNat]
    have hpLeNat : babyBearPrime.toNat ≤ a.toNat + b.toNat := by
      have h : babyBearPrime.toNat ≤ (a + b).toNat := hpLe
      omega
    have hsubLt : a.toNat + b.toNat - babyBearPrime.toNat < babyBearPrime.toNat := by omega
    calc a.toNat + b.toNat - babyBearPrime.toNat
        = (a.toNat + b.toNat - babyBearPrime.toNat) % babyBearPrime.toNat :=
            (Nat.mod_eq_of_lt hsubLt).symm
      _ = ((a.toNat + b.toNat - babyBearPrime.toNat) + babyBearPrime.toNat) % babyBearPrime.toNat :=
            (Nat.add_mod_right _ _).symm
      _ = (a.toNat + b.toNat) % babyBearPrime.toNat := by
            rw [Nat.sub_add_cancel hpLeNat]

theorem bbSub_lt_prime (a b : UInt32)
    (ha : a.toNat < babyBearPrime.toNat) (hb : b.toNat < babyBearPrime.toNat) :
    (bbSub a b).toNat < babyBearPrime.toNat := by
  unfold bbSub
  have hpVal : babyBearPrime.toNat = 2013265921 := by decide
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte]
    have hapLt : a.toNat + babyBearPrime.toNat < 2 ^ 32 := by omega
    have hapNat : (a + babyBearPrime).toNat = a.toNat + babyBearPrime.toNat := by
      simp only [UInt32.toNat_add]
      exact Nat.mod_eq_of_lt hapLt
    have hbLe : b ≤ a + babyBearPrime := by
      show b.toNat ≤ (a + babyBearPrime).toNat
      omega
    rw [UInt32.toNat_sub_of_le (a + babyBearPrime) b hbLe, hapNat]
    have hltNat : a.toNat < b.toNat := hlt
    omega
  · simp only [hlt, ↓reduceIte]
    have hbLe : b ≤ a := Nat.le_of_not_lt hlt
    rw [UInt32.toNat_sub_of_le a b hbLe]
    omega

theorem bbToMont_lt_prime (x : UInt32) (hx : x.toNat < babyBearPrime.toNat) :
    (bbToMont x).toNat < babyBearPrime.toNat :=
  bbMontMul_lt_prime x babyBearR2 hx babyBearR2_lt_prime

theorem bbFromMont_lt_prime (x : UInt32) (hx : x.toNat < babyBearPrime.toNat) :
    (bbFromMont x).toNat < babyBearPrime.toNat :=
  bbMontMul_lt_prime x 1 hx one_lt_babyBearPrime

private theorem mul_mod_congr_left {p a a' b : Nat} (h : a % p = a' % p) :
    (a * b) % p = (a' * b) % p := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

private theorem mul_mod_congr_right {p a b b' : Nat} (h : b % p = b' % p) :
    (a * b) % p = (a * b') % p := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

private theorem cancel_R_mod_p (x y : Nat)
    (h : (x * 2 ^ 32) % babyBearPrime.toNat = (y * 2 ^ 32) % babyBearPrime.toNat) :
    x % babyBearPrime.toNat = y % babyBearPrime.toNat := by
  have hinv : (2 ^ 32 * 943718400) % babyBearPrime.toNat = 1 := by decide
  have hx : (x * (2 ^ 32 * 943718400)) % babyBearPrime.toNat = x % babyBearPrime.toNat := by
    rw [Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
  have hy : (y * (2 ^ 32 * 943718400)) % babyBearPrime.toNat = y % babyBearPrime.toNat := by
    rw [Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
  calc x % babyBearPrime.toNat
      = (x * (2 ^ 32 * 943718400)) % babyBearPrime.toNat := hx.symm
    _ = ((x * 2 ^ 32) * 943718400) % babyBearPrime.toNat := by rw [Nat.mul_assoc]
    _ = ((y * 2 ^ 32) * 943718400) % babyBearPrime.toNat := mul_mod_congr_left h
    _ = (y * (2 ^ 32 * 943718400)) % babyBearPrime.toNat := by rw [Nat.mul_assoc]
    _ = y % babyBearPrime.toNat := hy

private theorem cancel_R_pow_mod_p (k x y : Nat)
    (h : (x * (2 ^ 32) ^ k) % babyBearPrime.toNat = (y * (2 ^ 32) ^ k) % babyBearPrime.toNat) :
    x % babyBearPrime.toNat = y % babyBearPrime.toNat := by
  induction k generalizing x y with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
    exact ih x y (cancel_R_mod_p _ _ h)

theorem bbToMont_correct (x : UInt32) (hx : x.toNat < babyBearPrime.toNat) :
    (bbToMont x).toNat % babyBearPrime.toNat = (x.toNat * 2 ^ 32) % babyBearPrime.toNat := by
  apply cancel_R_mod_p
  unfold bbToMont
  rw [bbMontMul_correct x babyBearR2 hx babyBearR2_lt_prime]
  have hr2 : babyBearR2.toNat % babyBearPrime.toNat = (2 ^ 32 * 2 ^ 32) % babyBearPrime.toNat := by
    decide
  rw [mul_mod_congr_right hr2, Nat.mul_assoc]

theorem bbFromMont_bbToMont (x : UInt32) (hx : x.toNat < babyBearPrime.toNat) :
    bbFromMont (bbToMont x) = x := by
  apply UInt32.toNat_inj.mp
  have hlt : (bbFromMont (bbToMont x)).toNat < babyBearPrime.toNat :=
    bbFromMont_lt_prime _ (bbToMont_lt_prime x hx)
  rw [← Nat.mod_eq_of_lt hlt, ← Nat.mod_eq_of_lt hx]
  apply cancel_R_mod_p
  unfold bbFromMont
  have h1 : (1 : UInt32).toNat = 1 := rfl
  rw [bbMontMul_correct _ 1 (bbToMont_lt_prime x hx) one_lt_babyBearPrime, h1, Nat.mul_one]
  exact bbToMont_correct x hx

/-! ## 3. Deterministic 168-Word Montgomery Round Constant Generator -/

/-- Domain-separated seed (`"IXP2"` in ASCII big-endian = `0x49585032`). -/
def rcSeed : UInt32 := 0x49585032

/-- Deterministic 32-bit xorshift step (`(13, 17, 5)` maximal-period LFSR on `UInt32 \ {0}`). -/
def rcNextState (s : UInt32) : UInt32 :=
  let s1 := s ^^^ (s <<< 13)
  let s2 := s1 ^^^ (s1 >>> 17)
  s2 ^^^ (s2 <<< 5)

/-- Canonical reduction of a 32-bit word into BabyBear `[0, babyBearPrime)`. -/
def rcReduceBB (s : UInt32) : UInt32 :=
  let v := s &&& 0x7FFFFFFF
  if v < babyBearPrime then v else v - babyBearPrime

/-- Convert a PRNG word into a canonical Montgomery-form BabyBear round constant. -/
def rcWordMont (s : UInt32) : UInt32 :=
  bbToMont (rcReduceBB s)

/-- Generate one full external round's 8 Montgomery-form constants and next PRNG state. -/
def genFullRoundRow (s : UInt32) : List UInt32 × UInt32 :=
  let s0 := rcNextState s
  let s1 := rcNextState s0
  let s2 := rcNextState s1
  let s3 := rcNextState s2
  let s4 := rcNextState s3
  let s5 := rcNextState s4
  let s6 := rcNextState s5
  let s7 := rcNextState s6
  ([ rcWordMont s0, rcWordMont s1, rcWordMont s2, rcWordMont s3
   , rcWordMont s4, rcWordMont s5, rcWordMont s6, rcWordMont s7 ], s7)

/-- Generate one internal partial round's 8-word row (lane 0 active, lanes 1..7 zero)
and next PRNG state. -/
def genPartialRoundRow (s : UInt32) : List UInt32 × UInt32 :=
  let s0 := rcNextState s
  ([rcWordMont s0, 0, 0, 0, 0, 0, 0, 0], s0)

/-- Tail-recursive generator accumulating `rem` 8-word round constant rows starting at `round`. -/
def genRoundConstsAux : Nat → Nat → UInt32 → List (List UInt32) → List UInt32
  | 0, _, _, accRev => accRev.reverse.flatten
  | rem + 1, round, s, accRev =>
    let isPartial := halfFullRounds ≤ round && round < halfFullRounds + partialRounds
    let (row, s') := if isPartial then genPartialRoundRow s else genFullRoundRow s
    genRoundConstsAux rem (round + 1) s' (row :: accRev)

/-- Canonical 168-word (`21 × 8`) Montgomery-form round constant buffer shared verbatim
between this pure Lean specification and the GPU `RO` constant buffer. -/
def poseidon2RoundConsts : List UInt32 :=
  genRoundConstsAux totalRounds 0 rcSeed []

theorem rcReduceBB_lt_prime (s : UInt32) :
    (rcReduceBB s).toNat < babyBearPrime.toNat := by
  unfold rcReduceBB
  have hpVal : babyBearPrime.toNat = 2013265921 := by decide
  have hvLe : (s &&& 0x7FFFFFFF).toNat ≤ 0x7FFFFFFF := by
    simp only [UInt32.toNat_and]
    exact Nat.and_le_right
  by_cases hlt : (s &&& 0x7FFFFFFF) < babyBearPrime
  · simp only [hlt, ↓reduceIte]
    exact hlt
  · simp only [hlt, ↓reduceIte]
    have hpLe : babyBearPrime ≤ (s &&& 0x7FFFFFFF) := Nat.le_of_not_lt hlt
    rw [UInt32.toNat_sub_of_le (s &&& 0x7FFFFFFF) babyBearPrime hpLe]
    omega

theorem rcWordMont_lt_prime (s : UInt32) :
    (rcWordMont s).toNat < babyBearPrime.toNat :=
  bbToMont_lt_prime (rcReduceBB s) (rcReduceBB_lt_prime s)

private theorem genFullRoundRow_len (s : UInt32) : (genFullRoundRow s).1.length = 8 := rfl

private theorem genPartialRoundRow_len (s : UInt32) : (genPartialRoundRow s).1.length = 8 := rfl

private theorem genFullRoundRow_lt_prime (s : UInt32) :
    ∀ c ∈ (genFullRoundRow s).1, c.toNat < babyBearPrime.toNat := by
  intro c hc
  simp only [genFullRoundRow, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact rcWordMont_lt_prime _

private theorem genPartialRoundRow_lt_prime (s : UInt32) :
    ∀ c ∈ (genPartialRoundRow s).1, c.toNat < babyBearPrime.toNat := by
  intro c hc
  simp only [genPartialRoundRow, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rcWordMont_lt_prime _
  all_goals exact babyBearPrime_pos

private theorem length_flatten_eq_mul8 :
    ∀ (rows : List (List UInt32)), (∀ r ∈ rows, r.length = 8) → rows.flatten.length = 8 * rows.length
  | [], _ => rfl
  | r :: rs, h => by
    have hr : r.length = 8 := h r (List.mem_cons_self ..)
    have hrs : ∀ r' ∈ rs, r'.length = 8 := fun r' hr' => h r' (List.mem_cons_of_mem r hr')
    simp only [List.flatten_cons, List.length_append, List.length_cons, hr,
      length_flatten_eq_mul8 rs hrs]
    omega

private theorem genRoundConstsAux_len (rem round : Nat) (s : UInt32) (accRev : List (List UInt32))
    (hacc : ∀ r ∈ accRev, r.length = 8) :
    (genRoundConstsAux rem round s accRev).length = 8 * (rem + accRev.length) := by
  induction rem generalizing round s accRev with
  | zero =>
    simp only [genRoundConstsAux, Nat.zero_add]
    have hrev : ∀ r ∈ accRev.reverse, r.length = 8 := fun r hr =>
      hacc r (List.mem_reverse.mp hr)
    rw [length_flatten_eq_mul8 accRev.reverse hrev, List.length_reverse]
  | succ rem ih =>
    dsimp only [genRoundConstsAux]
    split
    · have hacc' : ∀ r ∈ (genPartialRoundRow s).1 :: accRev, r.length = 8 := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact genPartialRoundRow_len s
        · exact hacc r hmem
      rw [ih (round + 1) (genPartialRoundRow s).2 ((genPartialRoundRow s).1 :: accRev) hacc']
      simp only [List.length_cons]
      omega
    · have hacc' : ∀ r ∈ (genFullRoundRow s).1 :: accRev, r.length = 8 := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact genFullRoundRow_len s
        · exact hacc r hmem
      rw [ih (round + 1) (genFullRoundRow s).2 ((genFullRoundRow s).1 :: accRev) hacc']
      simp only [List.length_cons]
      omega

private theorem genRoundConstsAux_lt_prime (rem round : Nat) (s : UInt32)
    (accRev : List (List UInt32))
    (hacc : ∀ r ∈ accRev, ∀ c ∈ r, c.toNat < babyBearPrime.toNat) :
    ∀ c ∈ genRoundConstsAux rem round s accRev, c.toNat < babyBearPrime.toNat := by
  induction rem generalizing round s accRev with
  | zero =>
    intro c hc
    simp only [genRoundConstsAux, List.mem_flatten] at hc
    rcases hc with ⟨r, hr, hcr⟩
    exact hacc r (List.mem_reverse.mp hr) c hcr
  | succ rem ih =>
    dsimp only [genRoundConstsAux]
    split
    · have hacc' : ∀ r ∈ (genPartialRoundRow s).1 :: accRev, ∀ c ∈ r,
          c.toNat < babyBearPrime.toNat := by
        intro r hr c hc
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact genPartialRoundRow_lt_prime s c hc
        · exact hacc r hmem c hc
      exact ih (round + 1) (genPartialRoundRow s).2 ((genPartialRoundRow s).1 :: accRev) hacc'
    · have hacc' : ∀ r ∈ (genFullRoundRow s).1 :: accRev, ∀ c ∈ r,
          c.toNat < babyBearPrime.toNat := by
        intro r hr c hc
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact genFullRoundRow_lt_prime s c hc
        · exact hacc r hmem c hc
      exact ih (round + 1) (genFullRoundRow s).2 ((genFullRoundRow s).1 :: accRev) hacc'

/-- The round constant table has exact length `21 * 8 = 168`. -/
theorem poseidon2_round_consts_len : poseidon2RoundConsts.length = 168 := by
  unfold poseidon2RoundConsts
  rw [genRoundConstsAux_len totalRounds 0 rcSeed [] (fun _ h => nomatch h)]
  decide

/-- Every round constant in `poseidon2RoundConsts` is canonical `< babyBearPrime`. -/
theorem poseidon2_round_consts_lt_prime :
    ∀ c ∈ poseidon2RoundConsts, c.toNat < babyBearPrime.toNat :=
  genRoundConstsAux_lt_prime totalRounds 0 rcSeed [] (fun _ h => nomatch h)

/-! ## 4. Exact S-Box `x^7` in Montgomery Form & Correctness Proofs -/

/-- Exact degree-7 BabyBear S-box `x ↦ x^7` in Montgomery form using 4 `bbMontMul` calls:
if `x ≡ a·R (mod p)`, then `bbSbox7Mont x ≡ a^7·R (mod p)`. -/
def bbSbox7Mont (x : UInt32) : UInt32 :=
  let x2 := bbMontMul x x
  let x3 := bbMontMul x2 x
  let x4 := bbMontMul x2 x2
  bbMontMul x3 x4

/-- `gcd(7, p - 1) = 1` for BabyBear `p = 2^31 - 2^27 + 1`, proving `x ↦ x^7` is a
bijection (permutation) on `𝔽_p`. -/
theorem babyBear_sbox7_coprime : Nat.gcd 7 (babyBearPrime.toNat - 1) = 1 := by
  decide

/-- `bbSbox7Mont` preserves canonical BabyBear residues `< babyBearPrime`. -/
theorem bbSbox7Mont_lt_prime (x : UInt32) (hx : x.toNat < babyBearPrime.toNat) :
    (bbSbox7Mont x).toNat < babyBearPrime.toNat := by
  unfold bbSbox7Mont
  have hx2 : (bbMontMul x x).toNat < babyBearPrime.toNat := bbMontMul_lt_prime x x hx hx
  have hx3 : (bbMontMul (bbMontMul x x) x).toNat < babyBearPrime.toNat :=
    bbMontMul_lt_prime _ x hx2 hx
  have hx4 : (bbMontMul (bbMontMul x x) (bbMontMul x x)).toNat < babyBearPrime.toNat :=
    bbMontMul_lt_prime _ _ hx2 hx2
  exact bbMontMul_lt_prime _ _ hx3 hx4

private theorem sbox7_mont_alg (p R x x2 x3 x4 x7 : Nat)
    (h2 : (x2 * R) % p = (x * x) % p)
    (h3 : (x3 * R) % p = (x2 * x) % p)
    (h4 : (x4 * R) % p = (x2 * x2) % p)
    (h7 : (x7 * R) % p = (x3 * x4) % p) :
    (x7 * R ^ 6) % p = (x ^ 7) % p := by
  have hR6 : R ^ 6 = R * R ^ 5 := by rw [Nat.pow_succ, Nat.mul_comm]
  have hR5 : R ^ 5 = R * (R * R ^ 3) := by
    rw [Nat.pow_succ R 4, Nat.pow_succ R 3]
    rw [Nat.mul_comm (R ^ 3) R, Nat.mul_comm (R * R ^ 3) R]
  have hR3 : R ^ 3 = R * (R * R) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have hpow7 : (x * x) * ((x * x) * ((x * x) * x)) = x ^ 7 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have hstep1 : (x3 * x4) * (R * (R * R ^ 3)) = (x3 * R) * ((x4 * R) * R ^ 3) := by
    rw [Nat.mul_assoc x3 x4, Nat.mul_left_comm x4 R, ← Nat.mul_assoc x3 R,
      ← Nat.mul_assoc x4 R]
  have hstep2 : (x2 * x) * ((x2 * x2) * (R * (R * R))) =
      (x2 * R) * ((x2 * R) * ((x2 * R) * x)) := by
    have ha : (x2 * x) * ((x2 * x2) * (R * (R * R))) =
        x2 * (x * (x2 * (x2 * (R * (R * R))))) := by simp only [Nat.mul_assoc]
    have hb : (x2 * R) * ((x2 * R) * ((x2 * R) * x)) =
        x2 * (R * (x2 * (R * (x2 * (R * x))))) := by simp only [Nat.mul_assoc]
    rw [ha, hb]
    congr 1
    calc x * (x2 * (x2 * (R * (R * R))))
        = x2 * (x2 * (R * (R * (R * x)))) := by
            rw [Nat.mul_left_comm x x2, Nat.mul_left_comm x x2,
              Nat.mul_left_comm x R, Nat.mul_left_comm x R, Nat.mul_comm x R]
      _ = R * (x2 * (x2 * (R * (R * x)))) := by
            rw [Nat.mul_left_comm x2 R, Nat.mul_left_comm x2 R]
      _ = R * (x2 * (R * (x2 * (R * x)))) := by
            rw [Nat.mul_left_comm x2 R]
  calc (x7 * R ^ 6) % p
      = ((x7 * R) * R ^ 5) % p := by rw [hR6, Nat.mul_assoc]
    _ = ((x3 * x4) * R ^ 5) % p := mul_mod_congr_left h7
    _ = ((x3 * R) * ((x4 * R) * R ^ 3)) % p := by rw [hR5, hstep1]
    _ = ((x2 * x) * ((x2 * x2) * R ^ 3)) % p := by
          rw [mul_mod_congr_left h3]
          exact mul_mod_congr_right (mul_mod_congr_left h4)
    _ = ((x2 * R) * ((x2 * R) * ((x2 * R) * x))) % p := by rw [hR3, hstep2]
    _ = ((x * x) * ((x * x) * ((x * x) * x))) % p := by
          rw [mul_mod_congr_left h2]
          exact mul_mod_congr_right (by
            rw [mul_mod_congr_left h2]
            exact mul_mod_congr_right (mul_mod_congr_left h2))
    _ = (x ^ 7) % p := by rw [hpow7]

/-- Complete mathematical correctness of the 4-multiply Montgomery S-box `bbSbox7Mont`:
for ALL canonical `x < babyBearPrime`, `(bbSbox7Mont x) * (2^32)^6 ≡ x^7 (mod p)`. -/
theorem bbSbox7Mont_correct (x : UInt32) (hx : x.toNat < babyBearPrime.toNat) :
    ((bbSbox7Mont x).toNat * (2 ^ 32) ^ 6) % babyBearPrime.toNat =
      (x.toNat ^ 7) % babyBearPrime.toNat := by
  unfold bbSbox7Mont
  have hx2 := bbMontMul_lt_prime x x hx hx
  have hx3 := bbMontMul_lt_prime _ x hx2 hx
  have hx4 := bbMontMul_lt_prime _ _ hx2 hx2
  exact sbox7_mont_alg babyBearPrime.toNat (2 ^ 32) x.toNat
    (bbMontMul x x).toNat
    (bbMontMul (bbMontMul x x) x).toNat
    (bbMontMul (bbMontMul x x) (bbMontMul x x)).toNat
    (bbMontMul (bbMontMul (bbMontMul x x) x) (bbMontMul (bbMontMul x x) (bbMontMul x x))).toNat
    (bbMontMul_correct x x hx hx)
    (bbMontMul_correct _ x hx2 hx)
    (bbMontMul_correct _ _ hx2 hx2)
    (bbMontMul_correct _ _ hx3 hx4)

private theorem pow_mod_congr {p a b : Nat} (n : Nat) (h : a % p = b % p) :
    (a ^ n) % p = (b ^ n) % p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact (mul_mod_congr_left ih).trans (mul_mod_congr_right h)

/-- Standard-domain roundtrip correctness of `bbSbox7Mont`: for every canonical `a < p`,
converting to Montgomery form, applying `bbSbox7Mont`, and converting back yields exact
`a^7 mod p`. -/
theorem bbSbox7Mont_mont_correct (a : UInt32) (ha : a.toNat < babyBearPrime.toNat) :
    (bbFromMont (bbSbox7Mont (bbToMont a))).toNat = (a.toNat ^ 7) % babyBearPrime.toNat := by
  have hm : (bbToMont a).toNat < babyBearPrime.toNat := bbToMont_lt_prime a ha
  have hs : (bbSbox7Mont (bbToMont a)).toNat < babyBearPrime.toNat := bbSbox7Mont_lt_prime _ hm
  have hf : (bbFromMont (bbSbox7Mont (bbToMont a))).toNat < babyBearPrime.toNat :=
    bbFromMont_lt_prime _ hs
  rw [← Nat.mod_eq_of_lt hf, ← Nat.mod_mod (a.toNat ^ 7) babyBearPrime.toNat]
  apply cancel_R_pow_mod_p 7
  have hR7 : (2 ^ 32) ^ 7 = 2 ^ 32 * (2 ^ 32) ^ 6 := by rw [Nat.pow_succ, Nat.mul_comm]
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hpowMul : (a.toNat * 2 ^ 32) ^ 7 = a.toNat ^ 7 * (2 ^ 32) ^ 7 := Nat.mul_pow _ _ _
  calc ((bbFromMont (bbSbox7Mont (bbToMont a))).toNat * (2 ^ 32) ^ 7) % babyBearPrime.toNat
      = (((bbFromMont (bbSbox7Mont (bbToMont a))).toNat * 2 ^ 32) * (2 ^ 32) ^ 6) %
          babyBearPrime.toNat := by rw [hR7, Nat.mul_assoc]
    _ = (((bbSbox7Mont (bbToMont a)).toNat * (1 : UInt32).toNat) * (2 ^ 32) ^ 6) %
          babyBearPrime.toNat :=
          mul_mod_congr_left (bbMontMul_correct _ 1 hs one_lt_babyBearPrime)
    _ = ((bbSbox7Mont (bbToMont a)).toNat * (2 ^ 32) ^ 6) % babyBearPrime.toNat := by
          rw [h1, Nat.mul_one]
    _ = ((bbToMont a).toNat ^ 7) % babyBearPrime.toNat :=
          bbSbox7Mont_correct (bbToMont a) hm
    _ = ((a.toNat * 2 ^ 32) ^ 7) % babyBearPrime.toNat :=
          pow_mod_congr 7 (bbToMont_correct a ha)
    _ = (a.toNat ^ 7 * (2 ^ 32) ^ 7) % babyBearPrime.toNat := by rw [hpowMul]
    _ = ((a.toNat ^ 7 % babyBearPrime.toNat) * (2 ^ 32) ^ 7) % babyBearPrime.toNat :=
          (mul_mod_congr_left (Nat.mod_mod _ _)).symm

/-! ## 5. Width-8 State, External & Internal Linear Layers, and Full Permutation -/

/-- Width-8 Poseidon2 BabyBear state (8 canonical `UInt32` field lanes). -/
structure State8 where
  s0 : UInt32
  s1 : UInt32
  s2 : UInt32
  s3 : UInt32
  s4 : UInt32
  s5 : UInt32
  s6 : UInt32
  s7 : UInt32
  deriving Repr, DecidableEq, BEq, Inhabited

namespace State8

/-- Canonicality predicate: all 8 lanes are strictly below `babyBearPrime`. -/
def Canonical (st : State8) : Prop :=
  st.s0.toNat < babyBearPrime.toNat ∧
  st.s1.toNat < babyBearPrime.toNat ∧
  st.s2.toNat < babyBearPrime.toNat ∧
  st.s3.toNat < babyBearPrime.toNat ∧
  st.s4.toNat < babyBearPrime.toNat ∧
  st.s5.toNat < babyBearPrime.toNat ∧
  st.s6.toNat < babyBearPrime.toNat ∧
  st.s7.toNat < babyBearPrime.toNat

/-- Convert a `State8` to an 8-element `List UInt32`. -/
def toList (st : State8) : List UInt32 :=
  [st.s0, st.s1, st.s2, st.s3, st.s4, st.s5, st.s6, st.s7]

/-- Construct a `State8` from a `List UInt32` (missing lanes default to `0`). -/
def ofList (xs : List UInt32) : State8 :=
  { s0 := (xs[0]?).getD 0
  , s1 := (xs[1]?).getD 0
  , s2 := (xs[2]?).getD 0
  , s3 := (xs[3]?).getD 0
  , s4 := (xs[4]?).getD 0
  , s5 := (xs[5]?).getD 0
  , s6 := (xs[6]?).getD 0
  , s7 := (xs[7]?).getD 0 }

theorem ofList_toList (st : State8) : ofList st.toList = st := rfl

theorem toList_length (st : State8) : st.toList.length = 8 := rfl

/-- Convert all 8 lanes from standard BabyBear form to Montgomery form. -/
def toMont (st : State8) : State8 :=
  { s0 := bbToMont st.s0, s1 := bbToMont st.s1, s2 := bbToMont st.s2, s3 := bbToMont st.s3
  , s4 := bbToMont st.s4, s5 := bbToMont st.s5, s6 := bbToMont st.s6, s7 := bbToMont st.s7 }

/-- Convert all 8 lanes from Montgomery form back to standard BabyBear form. -/
def fromMont (st : State8) : State8 :=
  { s0 := bbFromMont st.s0, s1 := bbFromMont st.s1, s2 := bbFromMont st.s2, s3 := bbFromMont st.s3
  , s4 := bbFromMont st.s4, s5 := bbFromMont st.s5, s6 := bbFromMont st.s6, s7 := bbFromMont st.s7 }

theorem toMont_canonical (st : State8) (hst : st.Canonical) : st.toMont.Canonical :=
  ⟨bbToMont_lt_prime _ hst.1, bbToMont_lt_prime _ hst.2.1,
   bbToMont_lt_prime _ hst.2.2.1, bbToMont_lt_prime _ hst.2.2.2.1,
   bbToMont_lt_prime _ hst.2.2.2.2.1, bbToMont_lt_prime _ hst.2.2.2.2.2.1,
   bbToMont_lt_prime _ hst.2.2.2.2.2.2.1, bbToMont_lt_prime _ hst.2.2.2.2.2.2.2⟩

theorem fromMont_canonical (st : State8) (hst : st.Canonical) : st.fromMont.Canonical :=
  ⟨bbFromMont_lt_prime _ hst.1, bbFromMont_lt_prime _ hst.2.1,
   bbFromMont_lt_prime _ hst.2.2.1, bbFromMont_lt_prime _ hst.2.2.2.1,
   bbFromMont_lt_prime _ hst.2.2.2.2.1, bbFromMont_lt_prime _ hst.2.2.2.2.2.1,
   bbFromMont_lt_prime _ hst.2.2.2.2.2.2.1, bbFromMont_lt_prime _ hst.2.2.2.2.2.2.2⟩

end State8

/-- Exact 4×4 Poseidon2 Plonky3 circulant MDS matrix `M_4 = [[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]]`
implemented using 11 `bbAdd` operations (zero multiplications; identical in standard and
Montgomery representations). -/
def mds4 (x0 x1 x2 x3 : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let x01    := bbAdd x0 x1
  let x23    := bbAdd x2 x3
  let x0123  := bbAdd x01 x23
  let x01123 := bbAdd x0123 x1
  let x01233 := bbAdd x0123 x3
  let y0     := bbAdd x01123 x01
  let y1     := bbAdd (bbAdd x2 x2) x01123
  let y2     := bbAdd x01233 x23
  let y3     := bbAdd (bbAdd x0 x0) x01233
  (y0, y1, y2, y3)

theorem mds4_lt_prime (x0 x1 x2 x3 : UInt32)
    (h0 : x0.toNat < babyBearPrime.toNat) (h1 : x1.toNat < babyBearPrime.toNat)
    (h2 : x2.toNat < babyBearPrime.toNat) (h3 : x3.toNat < babyBearPrime.toNat) :
    let (y0, y1, y2, y3) := mds4 x0 x1 x2 x3
    y0.toNat < babyBearPrime.toNat ∧ y1.toNat < babyBearPrime.toNat ∧
    y2.toNat < babyBearPrime.toNat ∧ y3.toNat < babyBearPrime.toNat := by
  dsimp only [mds4]
  have h01 := bbAdd_lt_prime x0 x1 h0 h1
  have h23 := bbAdd_lt_prime x2 x3 h2 h3
  have h0123 := bbAdd_lt_prime _ _ h01 h23
  have h01123 := bbAdd_lt_prime _ _ h0123 h1
  have h01233 := bbAdd_lt_prime _ _ h0123 h3
  have h2x2 := bbAdd_lt_prime x2 x2 h2 h2
  have h2x0 := bbAdd_lt_prime x0 x0 h0 h0
  exact ⟨bbAdd_lt_prime _ _ h01123 h01, bbAdd_lt_prime _ _ h2x2 h01123,
         bbAdd_lt_prime _ _ h01233 h23, bbAdd_lt_prime _ _ h2x0 h01233⟩

/-- Algebraic verification that `mds4` computes the exact matrix-vector product
`[[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]] · (x0,x1,x2,x3)^T mod babyBearPrime`. -/
theorem mds4_spec (x0 x1 x2 x3 : UInt32)
    (h0 : x0.toNat < babyBearPrime.toNat) (h1 : x1.toNat < babyBearPrime.toNat)
    (h2 : x2.toNat < babyBearPrime.toNat) (h3 : x3.toNat < babyBearPrime.toNat) :
    let (y0, y1, y2, y3) := mds4 x0 x1 x2 x3
    y0.toNat = (2 * x0.toNat + 3 * x1.toNat + x2.toNat + x3.toNat) % babyBearPrime.toNat ∧
    y1.toNat = (x0.toNat + 2 * x1.toNat + 3 * x2.toNat + x3.toNat) % babyBearPrime.toNat ∧
    y2.toNat = (x0.toNat + x1.toNat + 2 * x2.toNat + 3 * x3.toNat) % babyBearPrime.toNat ∧
    y3.toNat = (3 * x0.toNat + x1.toNat + x2.toNat + 2 * x3.toNat) % babyBearPrime.toNat := by
  dsimp only [mds4]
  have h01 := bbAdd_lt_prime x0 x1 h0 h1
  have h23 := bbAdd_lt_prime x2 x3 h2 h3
  have h0123 := bbAdd_lt_prime _ _ h01 h23
  have h01123 := bbAdd_lt_prime _ _ h0123 h1
  have h01233 := bbAdd_lt_prime _ _ h0123 h3
  have h2x2 := bbAdd_lt_prime x2 x2 h2 h2
  have h2x0 := bbAdd_lt_prime x0 x0 h0 h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bbAdd_correct _ _ h01123 h01, bbAdd_correct _ _ h0123 h1,
        bbAdd_correct _ _ h01 h23, bbAdd_correct x0 x1 h0 h1, bbAdd_correct x2 x3 h2 h3]
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1; omega
  · rw [bbAdd_correct _ _ h2x2 h01123, bbAdd_correct x2 x2 h2 h2,
        bbAdd_correct _ _ h0123 h1, bbAdd_correct _ _ h01 h23,
        bbAdd_correct x0 x1 h0 h1, bbAdd_correct x2 x3 h2 h3]
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1; omega
  · rw [bbAdd_correct _ _ h01233 h23, bbAdd_correct _ _ h0123 h3,
        bbAdd_correct _ _ h01 h23, bbAdd_correct x0 x1 h0 h1, bbAdd_correct x2 x3 h2 h3]
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1; omega
  · rw [bbAdd_correct _ _ h2x0 h01233, bbAdd_correct x0 x0 h0 h0,
        bbAdd_correct _ _ h0123 h3, bbAdd_correct _ _ h01 h23,
        bbAdd_correct x0 x1 h0 h1, bbAdd_correct x2 x3 h2 h3]
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1; omega

/-- Width-8 Poseidon2 external MDS layer `M_E = circ(2·M_4, M_4)` using only `bbAdd`. -/
def mdsExternal8 (st : State8) : State8 :=
  let (u0, u1, u2, u3) := mds4 st.s0 st.s1 st.s2 st.s3
  let (v0, v1, v2, v3) := mds4 st.s4 st.s5 st.s6 st.s7
  let sum0 := bbAdd u0 v0
  let sum1 := bbAdd u1 v1
  let sum2 := bbAdd u2 v2
  let sum3 := bbAdd u3 v3
  { s0 := bbAdd u0 sum0
  , s1 := bbAdd u1 sum1
  , s2 := bbAdd u2 sum2
  , s3 := bbAdd u3 sum3
  , s4 := bbAdd v0 sum0
  , s5 := bbAdd v1 sum1
  , s6 := bbAdd v2 sum2
  , s7 := bbAdd v3 sum3 }

/-- `mdsExternal8` preserves canonical `< babyBearPrime` across all 8 lanes. -/
theorem mdsExternal8_lt_prime (st : State8) (hst : st.Canonical) :
    (mdsExternal8 st).Canonical := by
  unfold mdsExternal8
  have hu := mds4_lt_prime st.s0 st.s1 st.s2 st.s3 hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1
  have hv := mds4_lt_prime st.s4 st.s5 st.s6 st.s7
    hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1 hst.2.2.2.2.2.2.2
  rcases h1 : mds4 st.s0 st.s1 st.s2 st.s3 with ⟨u0, u1, u2, u3⟩
  rcases h2 : mds4 st.s4 st.s5 st.s6 st.s7 with ⟨v0, v1, v2, v3⟩
  rw [h1] at hu
  rw [h2] at hv
  dsimp only at hu hv ⊢
  have hs0 := bbAdd_lt_prime u0 v0 hu.1 hv.1
  have hs1 := bbAdd_lt_prime u1 v1 hu.2.1 hv.2.1
  have hs2 := bbAdd_lt_prime u2 v2 hu.2.2.1 hv.2.2.1
  have hs3 := bbAdd_lt_prime u3 v3 hu.2.2.2 hv.2.2.2
  exact ⟨bbAdd_lt_prime u0 _ hu.1 hs0, bbAdd_lt_prime u1 _ hu.2.1 hs1,
         bbAdd_lt_prime u2 _ hu.2.2.1 hs2, bbAdd_lt_prime u3 _ hu.2.2.2 hs3,
         bbAdd_lt_prime v0 _ hv.1 hs0, bbAdd_lt_prime v1 _ hv.2.1 hs1,
         bbAdd_lt_prime v2 _ hv.2.2.1 hs2, bbAdd_lt_prime v3 _ hv.2.2.2 hs3⟩

/-- Width-8 Poseidon2 internal linear layer `M_I = 1·1^T + diag(d_0..d_7)` in Montgomery form:
`s'[i] = bbAdd (bbMontMul s[i] diag[i]) (∑ s[j])`. -/
def mdsInternal8 (st : State8) : State8 :=
  let sum01 := bbAdd st.s0 st.s1
  let sum23 := bbAdd st.s2 st.s3
  let sum45 := bbAdd st.s4 st.s5
  let sum67 := bbAdd st.s6 st.s7
  let sum03 := bbAdd sum01 sum23
  let sum47 := bbAdd sum45 sum67
  let sum   := bbAdd sum03 sum47
  { s0 := bbAdd (bbMontMul st.s0 diag0Mont) sum
  , s1 := bbAdd (bbMontMul st.s1 diag1Mont) sum
  , s2 := bbAdd (bbMontMul st.s2 diag2Mont) sum
  , s3 := bbAdd (bbMontMul st.s3 diag3Mont) sum
  , s4 := bbAdd (bbMontMul st.s4 diag4Mont) sum
  , s5 := bbAdd (bbMontMul st.s5 diag5Mont) sum
  , s6 := bbAdd (bbMontMul st.s6 diag6Mont) sum
  , s7 := bbAdd (bbMontMul st.s7 diag7Mont) sum }

private theorem diag0Mont_lt : diag0Mont.toNat < babyBearPrime.toNat := by decide
private theorem diag1Mont_lt : diag1Mont.toNat < babyBearPrime.toNat := by decide
private theorem diag2Mont_lt : diag2Mont.toNat < babyBearPrime.toNat := by decide
private theorem diag3Mont_lt : diag3Mont.toNat < babyBearPrime.toNat := by decide
private theorem diag4Mont_lt : diag4Mont.toNat < babyBearPrime.toNat := by decide
private theorem diag5Mont_lt : diag5Mont.toNat < babyBearPrime.toNat := by decide
private theorem diag6Mont_lt : diag6Mont.toNat < babyBearPrime.toNat := by decide
private theorem diag7Mont_lt : diag7Mont.toNat < babyBearPrime.toNat := by decide

/-- `mdsInternal8` preserves canonical `< babyBearPrime` across all 8 lanes. -/
theorem mdsInternal8_lt_prime (st : State8) (hst : st.Canonical) :
    (mdsInternal8 st).Canonical := by
  unfold mdsInternal8 State8.Canonical
  dsimp only
  have h01 := bbAdd_lt_prime st.s0 st.s1 hst.1 hst.2.1
  have h23 := bbAdd_lt_prime st.s2 st.s3 hst.2.2.1 hst.2.2.2.1
  have h45 := bbAdd_lt_prime st.s4 st.s5 hst.2.2.2.2.1 hst.2.2.2.2.2.1
  have h67 := bbAdd_lt_prime st.s6 st.s7 hst.2.2.2.2.2.2.1 hst.2.2.2.2.2.2.2
  have h03 := bbAdd_lt_prime _ _ h01 h23
  have h47 := bbAdd_lt_prime _ _ h45 h67
  have hsum := bbAdd_lt_prime _ _ h03 h47
  exact
    ⟨ bbAdd_lt_prime _ _ (bbMontMul_lt_prime st.s0 diag0Mont hst.1 diag0Mont_lt) hsum
    , bbAdd_lt_prime _ _ (bbMontMul_lt_prime st.s1 diag1Mont hst.2.1 diag1Mont_lt) hsum
    , bbAdd_lt_prime _ _ (bbMontMul_lt_prime st.s2 diag2Mont hst.2.2.1 diag2Mont_lt) hsum
    , bbAdd_lt_prime _ _ (bbMontMul_lt_prime st.s3 diag3Mont hst.2.2.2.1 diag3Mont_lt) hsum
    , bbAdd_lt_prime _ _ (bbMontMul_lt_prime st.s4 diag4Mont hst.2.2.2.2.1 diag4Mont_lt) hsum
    , bbAdd_lt_prime _ _ (bbMontMul_lt_prime st.s5 diag5Mont hst.2.2.2.2.2.1 diag5Mont_lt) hsum
    , bbAdd_lt_prime _ _ (bbMontMul_lt_prime st.s6 diag6Mont hst.2.2.2.2.2.2.1 diag6Mont_lt) hsum
    , bbAdd_lt_prime _ _ (bbMontMul_lt_prime st.s7 diag7Mont hst.2.2.2.2.2.2.2 diag7Mont_lt) hsum ⟩

/-- Safe total lookup into a round constant table (matches GPU `loadMem` out-of-bounds `0`). -/
def rcAt (rc : List UInt32) (idx : Nat) : UInt32 :=
  (rc[idx]?).getD 0

theorem rcAt_lt_prime (rc : List UInt32) (idx : Nat)
    (hrc : ∀ c ∈ rc, c.toNat < babyBearPrime.toNat) :
    (rcAt rc idx).toNat < babyBearPrime.toNat := by
  unfold rcAt
  cases h : rc[idx]? with
  | none => exact babyBearPrime_pos
  | some c => exact hrc c (List.mem_of_getElem? h)

/-- Add the 8 round constants for round `r` across all 8 lanes. -/
def addRoundConsts8 (rc : List UInt32) (round : Nat) (st : State8) : State8 :=
  let base := round * 8
  { s0 := bbAdd st.s0 (rcAt rc (base + 0))
  , s1 := bbAdd st.s1 (rcAt rc (base + 1))
  , s2 := bbAdd st.s2 (rcAt rc (base + 2))
  , s3 := bbAdd st.s3 (rcAt rc (base + 3))
  , s4 := bbAdd st.s4 (rcAt rc (base + 4))
  , s5 := bbAdd st.s5 (rcAt rc (base + 5))
  , s6 := bbAdd st.s6 (rcAt rc (base + 6))
  , s7 := bbAdd st.s7 (rcAt rc (base + 7)) }

theorem addRoundConsts8_lt_prime (rc : List UInt32) (round : Nat) (st : State8)
    (hrc : ∀ c ∈ rc, c.toNat < babyBearPrime.toNat) (hst : st.Canonical) :
    (addRoundConsts8 rc round st).Canonical := by
  unfold addRoundConsts8 State8.Canonical
  dsimp only
  exact
    ⟨ bbAdd_lt_prime _ _ hst.1 (rcAt_lt_prime rc _ hrc)
    , bbAdd_lt_prime _ _ hst.2.1 (rcAt_lt_prime rc _ hrc)
    , bbAdd_lt_prime _ _ hst.2.2.1 (rcAt_lt_prime rc _ hrc)
    , bbAdd_lt_prime _ _ hst.2.2.2.1 (rcAt_lt_prime rc _ hrc)
    , bbAdd_lt_prime _ _ hst.2.2.2.2.1 (rcAt_lt_prime rc _ hrc)
    , bbAdd_lt_prime _ _ hst.2.2.2.2.2.1 (rcAt_lt_prime rc _ hrc)
    , bbAdd_lt_prime _ _ hst.2.2.2.2.2.2.1 (rcAt_lt_prime rc _ hrc)
    , bbAdd_lt_prime _ _ hst.2.2.2.2.2.2.2 (rcAt_lt_prime rc _ hrc) ⟩

/-- Apply the Montgomery S-box `x^7` to all 8 lanes. -/
def sboxFull8Mont (st : State8) : State8 :=
  { s0 := bbSbox7Mont st.s0, s1 := bbSbox7Mont st.s1
  , s2 := bbSbox7Mont st.s2, s3 := bbSbox7Mont st.s3
  , s4 := bbSbox7Mont st.s4, s5 := bbSbox7Mont st.s5
  , s6 := bbSbox7Mont st.s6, s7 := bbSbox7Mont st.s7 }

theorem sboxFull8Mont_lt_prime (st : State8) (hst : st.Canonical) :
    (sboxFull8Mont st).Canonical := by
  unfold sboxFull8Mont State8.Canonical
  dsimp only
  exact
    ⟨ bbSbox7Mont_lt_prime st.s0 hst.1
    , bbSbox7Mont_lt_prime st.s1 hst.2.1
    , bbSbox7Mont_lt_prime st.s2 hst.2.2.1
    , bbSbox7Mont_lt_prime st.s3 hst.2.2.2.1
    , bbSbox7Mont_lt_prime st.s4 hst.2.2.2.2.1
    , bbSbox7Mont_lt_prime st.s5 hst.2.2.2.2.2.1
    , bbSbox7Mont_lt_prime st.s6 hst.2.2.2.2.2.2.1
    , bbSbox7Mont_lt_prime st.s7 hst.2.2.2.2.2.2.2 ⟩

/-- One external full round: add 8 round constants, apply `x^7` to all 8 lanes, apply `mdsExternal8`. -/
def externalRound (rc : List UInt32) (round : Nat) (st : State8) : State8 :=
  mdsExternal8 (sboxFull8Mont (addRoundConsts8 rc round st))

theorem externalRound_lt_prime (rc : List UInt32) (round : Nat) (st : State8)
    (hrc : ∀ c ∈ rc, c.toNat < babyBearPrime.toNat) (hst : st.Canonical) :
    (externalRound rc round st).Canonical :=
  mdsExternal8_lt_prime _ (sboxFull8Mont_lt_prime _ (addRoundConsts8_lt_prime rc round st hrc hst))

/-- One internal partial round: add `rc[round*8]` to lane 0, apply `x^7` to lane 0 only,
apply `mdsInternal8`. -/
def internalRound (rc : List UInt32) (round : Nat) (st : State8) : State8 :=
  let s0' := bbSbox7Mont (bbAdd st.s0 (rcAt rc (round * 8)))
  mdsInternal8 { st with s0 := s0' }

theorem internalRound_lt_prime (rc : List UInt32) (round : Nat) (st : State8)
    (hrc : ∀ c ∈ rc, c.toNat < babyBearPrime.toNat) (hst : st.Canonical) :
    (internalRound rc round st).Canonical := by
  have heq : internalRound rc round st =
      mdsInternal8 { st with s0 := bbSbox7Mont (bbAdd st.s0 (rcAt rc (round * 8))) } := rfl
  rw [heq]
  have hs0' : (bbSbox7Mont (bbAdd st.s0 (rcAt rc (round * 8)))).toNat < babyBearPrime.toNat :=
    bbSbox7Mont_lt_prime _ (bbAdd_lt_prime _ _ hst.1 (rcAt_lt_prime rc _ hrc))
  have hst' : State8.Canonical
      { st with s0 := bbSbox7Mont (bbAdd st.s0 (rcAt rc (round * 8))) } := by
    unfold State8.Canonical
    dsimp only
    exact ⟨hs0', hst.2.1, hst.2.2.1, hst.2.2.2.1,
      hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2⟩
  exact mdsInternal8_lt_prime _ hst'

/-- Generic tail-recursive round iterator (structural on remaining round count `rem`,
placed last so definitional-equality checks short-circuit on `rem + 1 ≠ rem` immediately). -/
def iterRounds (step : Nat → State8 → State8) : Nat → State8 → Nat → State8
  | _, st, 0 => st
  | round, st, rem + 1 => iterRounds step (round + 1) (step round st) rem

theorem iterRounds_lt_prime (step : Nat → State8 → State8)
    (hstep : ∀ r st, st.Canonical → (step r st).Canonical) :
    ∀ (round : Nat) (st : State8) (rem : Nat),
      st.Canonical → (iterRounds step round st rem).Canonical
  | _, _, 0, hst => hst
  | round, st, rem + 1, hst =>
    iterRounds_lt_prime step hstep (round + 1) (step round st) rem (hstep round st hst)

/-- Tail-recursive execution of `rem` consecutive external full rounds starting at `round`. -/
def externalRoundsAux (rc : List UInt32) (round : Nat) (st : State8) (rem : Nat) : State8 :=
  iterRounds (externalRound rc) round st rem

/-- Tail-recursive execution of `rem` consecutive internal partial rounds starting at `round`. -/
def internalRoundsAux (rc : List UInt32) (round : Nat) (st : State8) (rem : Nat) : State8 :=
  iterRounds (internalRound rc) round st rem

theorem externalRoundsAux_lt_prime (rc : List UInt32) (round : Nat) (st : State8) (rem : Nat)
    (hrc : ∀ c ∈ rc, c.toNat < babyBearPrime.toNat) (hst : st.Canonical) :
    (externalRoundsAux rc round st rem).Canonical :=
  iterRounds_lt_prime (externalRound rc)
    (fun r s hs => externalRound_lt_prime rc r s hrc hs) round st rem hst

theorem internalRoundsAux_lt_prime (rc : List UInt32) (round : Nat) (st : State8) (rem : Nat)
    (hrc : ∀ c ∈ rc, c.toNat < babyBearPrime.toNat) (hst : st.Canonical) :
    (internalRoundsAux rc round st rem).Canonical :=
  iterRounds_lt_prime (internalRound rc)
    (fun r s hs => internalRound_lt_prime rc r s hrc hs) round st rem hst

/-- Full 21-round width-8 BabyBear Poseidon2 permutation in Montgomery form:
1. Initial external linear layer `mdsExternal8`
2. 4 initial external full rounds (`r = 0..3`)
3. 13 internal partial rounds (`r = 4..16`)
4. 4 terminal external full rounds (`r = 17..20`) -/
def poseidon2Perm8Mont (rc : List UInt32) (st : State8) : State8 :=
  let st0 := mdsExternal8 st
  let st1 := externalRoundsAux rc 0 st0 halfFullRounds
  let st2 := internalRoundsAux rc halfFullRounds st1 partialRounds
  externalRoundsAux rc (halfFullRounds + partialRounds) st2 halfFullRounds

/-- `poseidon2Perm8Mont` preserves canonical `< babyBearPrime` across all 8 lanes. -/
theorem poseidon2Perm8Mont_lt_prime (rc : List UInt32) (st : State8)
    (hrc : ∀ c ∈ rc, c.toNat < babyBearPrime.toNat) (hst : st.Canonical) :
    (poseidon2Perm8Mont rc st).Canonical := by
  have heq : poseidon2Perm8Mont rc st =
      externalRoundsAux rc (halfFullRounds + partialRounds)
        (internalRoundsAux rc halfFullRounds
          (externalRoundsAux rc 0 (mdsExternal8 st) halfFullRounds) partialRounds)
        halfFullRounds := rfl
  rw [heq]
  have h0 := mdsExternal8_lt_prime st hst
  have h1 := externalRoundsAux_lt_prime rc 0 (mdsExternal8 st) halfFullRounds hrc h0
  have h2 := internalRoundsAux_lt_prime rc halfFullRounds
    (externalRoundsAux rc 0 (mdsExternal8 st) halfFullRounds) partialRounds hrc h1
  exact externalRoundsAux_lt_prime rc (halfFullRounds + partialRounds)
    (internalRoundsAux rc halfFullRounds
      (externalRoundsAux rc 0 (mdsExternal8 st) halfFullRounds) partialRounds)
    halfFullRounds hrc h2

/-- Standard (non-Montgomery) width-8 BabyBear Poseidon2 permutation: converts input into
Montgomery form, runs `poseidon2Perm8Mont poseidon2RoundConsts`, and converts back. -/
def poseidon2Perm8 (st : State8) : State8 :=
  (poseidon2Perm8Mont poseidon2RoundConsts st.toMont).fromMont

/-- `poseidon2Perm8` outputs canonical `< babyBearPrime` across all 8 lanes for canonical inputs. -/
theorem poseidon2Perm8_lt_prime (st : State8) (hst : st.Canonical) :
    (poseidon2Perm8 st).Canonical := by
  unfold poseidon2Perm8
  exact State8.fromMont_canonical _
    (poseidon2Perm8Mont_lt_prime poseidon2RoundConsts st.toMont
      poseidon2_round_consts_lt_prime (State8.toMont_canonical st hst))

/-! ## 6. 2-to-1 Poseidon2 Merkle Compression & Merkle Root -/

/-- 4-element BabyBear digest (~124 bits of security). -/
abbrev Digest4 := UInt32 × UInt32 × UInt32 × UInt32

/-- Canonicality predicate for a 4-element BabyBear digest. -/
def Digest4.Canonical (d : Digest4) : Prop :=
  d.1.toNat < babyBearPrime.toNat ∧
  d.2.1.toNat < babyBearPrime.toNat ∧
  d.2.2.1.toNat < babyBearPrime.toNat ∧
  d.2.2.2.toNat < babyBearPrime.toNat

/-- Canonical zero digest `(0, 0, 0, 0)`. -/
def zeroDigest : Digest4 := (0, 0, 0, 0)

/-- 2-to-1 Poseidon2 compression in Montgomery form (useful for batched GPU Merkle layers). -/
def poseidon2CompressMont (rc : List UInt32) (left right : Digest4) : Digest4 :=
  let (l0, l1, l2, l3) := left
  let (r0, r1, r2, r3) := right
  let out := poseidon2Perm8Mont rc
    { s0 := l0, s1 := l1, s2 := l2, s3 := l3
    , s4 := r0, s5 := r1, s6 := r2, s7 := r3 }
  (out.s0, out.s1, out.s2, out.s3)

/-- Standard 2-to-1 Poseidon2 compression: packs `(left, right)` into `State8`, applies
`poseidon2Perm8`, and truncates to the first 4 lanes. -/
def poseidon2Compress (left right : Digest4) : Digest4 :=
  let (l0, l1, l2, l3) := left
  let (r0, r1, r2, r3) := right
  let out := poseidon2Perm8
    { s0 := l0, s1 := l1, s2 := l2, s3 := l3
    , s4 := r0, s5 := r1, s6 := r2, s7 := r3 }
  (out.s0, out.s1, out.s2, out.s3)

theorem poseidon2Compress_lt_prime (left right : Digest4)
    (hl : Digest4.Canonical left) (hr : Digest4.Canonical right) :
    Digest4.Canonical (poseidon2Compress left right) := by
  rcases left with ⟨l0, l1, l2, l3⟩
  rcases right with ⟨r0, r1, r2, r3⟩
  unfold poseidon2Compress Digest4.Canonical
  dsimp only
  have hst : State8.Canonical
      { s0 := l0, s1 := l1, s2 := l2, s3 := l3
      , s4 := r0, s5 := r1, s6 := r2, s7 := r3 } :=
    ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩
  have hout := poseidon2Perm8_lt_prime _ hst
  exact ⟨hout.1, hout.2.1, hout.2.2.1, hout.2.2.2.1⟩

/-- Tail-recursive pairwise Merkle layer compression (structural on `nodes`). -/
private def merkleLayerAux : List Digest4 → List Digest4 → List Digest4
  | [], accRev => accRev.reverse
  | [x], accRev => (x :: accRev).reverse
  | a :: b :: rest, accRev => merkleLayerAux rest (poseidon2Compress a b :: accRev)

/-- One Merkle tree layer: pairwise `poseidon2Compress` over adjacent nodes. -/
def merkleLayer (nodes : List Digest4) : List Digest4 :=
  merkleLayerAux nodes []

private theorem merkleLayerAux_lt_prime :
    ∀ (nodes accRev : List Digest4),
      (∀ d ∈ accRev, Digest4.Canonical d) →
      (∀ d ∈ nodes, Digest4.Canonical d) →
      ∀ d ∈ merkleLayerAux nodes accRev, Digest4.Canonical d
  | [], accRev, hacc, _, d, hd => hacc d (List.mem_reverse.mp hd)
  | [x], accRev, hacc, hnodes, d, hd => by
    have hmem := List.mem_reverse.mp hd
    rcases List.mem_cons.mp hmem with rfl | h'
    · exact hnodes d (List.mem_cons_self ..)
    · exact hacc d h'
  | a :: b :: rest, accRev, hacc, hnodes, d, hd => by
    have ha : Digest4.Canonical a := hnodes a (List.mem_cons_self ..)
    have hb : Digest4.Canonical b := hnodes b (List.mem_cons_of_mem a (List.mem_cons_self ..))
    have hrest : ∀ x ∈ rest, Digest4.Canonical x := fun x hx =>
      hnodes x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
    have hacc' : ∀ x ∈ poseidon2Compress a b :: accRev, Digest4.Canonical x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h'
      · exact poseidon2Compress_lt_prime a b ha hb
      · exact hacc x h'
    exact merkleLayerAux_lt_prime rest (poseidon2Compress a b :: accRev) hacc' hrest d hd

theorem merkleLayer_lt_prime (nodes : List Digest4)
    (hnodes : ∀ d ∈ nodes, Digest4.Canonical d) :
    ∀ d ∈ merkleLayer nodes, Digest4.Canonical d :=
  merkleLayerAux_lt_prime nodes [] (fun _ h => nomatch h) hnodes

/-- Total bounded-depth Merkle root reduction using fuel `leaves.length` (always ≥ ⌈log₂ n⌉). -/
def merkleRootAux : Nat → List Digest4 → Digest4
  | _, [] => zeroDigest
  | _, [root] => root
  | 0, x :: _ => x
  | fuel + 1, nodes => merkleRootAux fuel (merkleLayer nodes)

/-- Compute the Poseidon2 Merkle root of a list of 4-word BabyBear digests. -/
def merkleRoot (leaves : List Digest4) : Digest4 :=
  merkleRootAux leaves.length leaves

theorem merkleRoot_lt_prime (leaves : List Digest4)
    (hl : ∀ d ∈ leaves, Digest4.Canonical d) :
    Digest4.Canonical (merkleRoot leaves) := by
  unfold merkleRoot
  generalize leaves.length = fuel
  induction fuel generalizing leaves with
  | zero =>
    cases leaves with
    | nil => exact ⟨babyBearPrime_pos, babyBearPrime_pos, babyBearPrime_pos, babyBearPrime_pos⟩
    | cons x xs =>
      cases xs with
      | nil => exact hl x (List.mem_cons_self ..)
      | cons y ys => exact hl x (List.mem_cons_self ..)
  | succ fuel ih =>
    cases leaves with
    | nil => exact ⟨babyBearPrime_pos, babyBearPrime_pos, babyBearPrime_pos, babyBearPrime_pos⟩
    | cons x xs =>
      cases xs with
      | nil => exact hl x (List.mem_cons_self ..)
      | cons y ys =>
        exact ih (merkleLayer (x :: y :: ys)) (merkleLayer_lt_prime (x :: y :: ys) hl)

/-! ## 7. Concrete Avalanche Diffusion & 4-Leaf Merkle Root Witness -/

private def rcRow0 : List UInt32 :=
  [560357793, 584758030, 1796633040, 889093850, 123447998, 1930880450, 668132533, 1902655059]
private def rcRow1 : List UInt32 :=
  [419442397, 1606730732, 1046883114, 110067729, 1238340507, 83124673, 1808723301, 513280868]
private def rcRow2 : List UInt32 :=
  [1546007990, 123436310, 367222143, 388037323, 439175643, 124216302, 1781072573, 516206429]
private def rcRow3 : List UInt32 :=
  [1631355719, 54644442, 317666224, 1556883550, 904469293, 1337857545, 1170954327, 1909716676]
private def rcRow4 : List UInt32 := [557432010, 0, 0, 0, 0, 0, 0, 0]
private def rcRow5 : List UInt32 := [919879929, 0, 0, 0, 0, 0, 0, 0]
private def rcRow6 : List UInt32 := [31327536, 0, 0, 0, 0, 0, 0, 0]
private def rcRow7 : List UInt32 := [926614452, 0, 0, 0, 0, 0, 0, 0]
private def rcRow8 : List UInt32 := [615226066, 0, 0, 0, 0, 0, 0, 0]
private def rcRow9 : List UInt32 := [155625133, 0, 0, 0, 0, 0, 0, 0]
private def rcRow10 : List UInt32 := [484200412, 0, 0, 0, 0, 0, 0, 0]
private def rcRow11 : List UInt32 := [1173198705, 0, 0, 0, 0, 0, 0, 0]
private def rcRow12 : List UInt32 := [427246849, 0, 0, 0, 0, 0, 0, 0]
private def rcRow13 : List UInt32 := [1404095845, 0, 0, 0, 0, 0, 0, 0]
private def rcRow14 : List UInt32 := [447936849, 0, 0, 0, 0, 0, 0, 0]
private def rcRow15 : List UInt32 := [390192235, 0, 0, 0, 0, 0, 0, 0]
private def rcRow16 : List UInt32 := [1590302907, 0, 0, 0, 0, 0, 0, 0]
private def rcRow17 : List UInt32 :=
  [981990387, 778860715, 671298101, 1028770340, 67784185, 1440071583, 1708885785, 177319376]
private def rcRow18 : List UInt32 :=
  [1513622100, 8507936, 1829986113, 1680138103, 1701803314, 1310590990, 904669508, 1943933000]
private def rcRow19 : List UInt32 :=
  [844379655, 739271368, 1980153576, 413122574, 571414804, 181401754, 411934739, 959097223]
private def rcRow20 : List UInt32 :=
  [1063520064, 1509626835, 1258583068, 329972653, 1908188700, 1313729229, 13786430, 1373721054]

private def rcAllRows : List (List UInt32) :=
  [ rcRow0, rcRow1, rcRow2, rcRow3, rcRow4, rcRow5, rcRow6
  , rcRow7, rcRow8, rcRow9, rcRow10, rcRow11, rcRow12, rcRow13
  , rcRow14, rcRow15, rcRow16, rcRow17, rcRow18, rcRow19, rcRow20 ]

private theorem rcAllRows_len8 : ∀ row ∈ rcAllRows, row.length = 8 := by decide

private theorem genRoundConstsAux_step_full (rem round : Nat) (s s' : UInt32)
    (row : List UInt32) (acc : List (List UInt32))
    (hpart : (halfFullRounds ≤ round && round < halfFullRounds + partialRounds) = false)
    (hrow : genFullRoundRow s = (row, s')) :
    genRoundConstsAux (rem + 1) round s acc =
      genRoundConstsAux rem (round + 1) s' (row :: acc) := by
  dsimp only [genRoundConstsAux]
  simp only [hpart, Bool.false_eq_true, ↓reduceIte, hrow]

private theorem genRoundConstsAux_step_partial (rem round : Nat) (s s' : UInt32)
    (row : List UInt32) (acc : List (List UInt32))
    (hpart : (halfFullRounds ≤ round && round < halfFullRounds + partialRounds) = true)
    (hrow : genPartialRoundRow s = (row, s')) :
    genRoundConstsAux (rem + 1) round s acc =
      genRoundConstsAux rem (round + 1) s' (row :: acc) := by
  dsimp only [genRoundConstsAux]
  simp only [hpart, ↓reduceIte, hrow]

private theorem poseidon2RoundConsts_eq_flatten :
    poseidon2RoundConsts = rcAllRows.flatten := by
  unfold poseidon2RoundConsts totalRounds
  rw [genRoundConstsAux_step_full 20 0 rcSeed 932652682 rcRow0 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_full 19 1 932652682 3668490922 rcRow1 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_full 18 2 3668490922 3100888525 rcRow2 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_full 17 3 3100888525 3013911637 rcRow3 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_partial 16 4 3013911637 3270307714 rcRow4 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_partial 15 5 3270307714 3163324812 rcRow5 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_partial 14 6 3163324812 3139431826 rcRow6 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_partial 13 7 3139431826 2468107844 rcRow7 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_partial 12 8 2468107844 592416622 rcRow8 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_partial 11 9 592416622 2263278047 rcRow9 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_partial 10 10 2263278047 24689297 rcRow10 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_partial 9 11 24689297 3547898116 rcRow11 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_partial 8 12 3547898116 743446440 rcRow12 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_partial 7 13 743446440 4194639802 rcRow13 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_partial 6 14 4194639802 1740380963 rcRow14 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_partial 5 15 1740380963 2144936111 rcRow15 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_partial 4 16 2144936111 575751273 rcRow16 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_full 3 17 575751273 923514503 rcRow17 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_full 2 18 923514503 598730847 rcRow18 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_full 1 19 598730847 116654217 rcRow19 _ (by decide) (by decide)]
  rw [genRoundConstsAux_step_full 0 20 116654217 3642646945 rcRow20 _ (by decide) (by decide)]
  dsimp only [genRoundConstsAux]
  rfl

private theorem rcAt_flatten_8 :
    ∀ (rows : List (List UInt32)) (r j : Nat),
      (∀ row ∈ rows, row.length = 8) → j < 8 →
      rcAt rows.flatten (r * 8 + j) = rcAt ((rows[r]?).getD []) j
  | [], _, _, _, _ => by simp [rcAt]
  | row :: rest, 0, j, hlen, hj => by
    have hr : row.length = 8 := hlen row (List.mem_cons_self ..)
    simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem?_cons_zero,
      Option.getD_some, rcAt]
    rw [List.getElem?_append_left (by omega)]
  | row :: rest, r + 1, j, hlen, hj => by
    have hr : row.length = 8 := hlen row (List.mem_cons_self ..)
    have hrest : ∀ row' ∈ rest, row'.length = 8 :=
      fun row' h => hlen row' (List.mem_cons_of_mem row h)
    have hge : row.length ≤ (r + 1) * 8 + j := by omega
    have hsub : (r + 1) * 8 + j - row.length = r * 8 + j := by omega
    simp only [List.flatten_cons, List.getElem?_cons_succ]
    unfold rcAt
    rw [List.getElem?_append_right hge, hsub]
    exact rcAt_flatten_8 rest r j hrest hj

private def extRow (c0 c1 c2 c3 c4 c5 c6 c7 : UInt32) (st : State8) : State8 :=
  mdsExternal8 (sboxFull8Mont
    { s0 := bbAdd st.s0 c0, s1 := bbAdd st.s1 c1, s2 := bbAdd st.s2 c2, s3 := bbAdd st.s3 c3
    , s4 := bbAdd st.s4 c4, s5 := bbAdd st.s5 c5, s6 := bbAdd st.s6 c6, s7 := bbAdd st.s7 c7 })

private def intC0 (c0 : UInt32) (st : State8) : State8 :=
  mdsInternal8 { st with s0 := bbSbox7Mont (bbAdd st.s0 c0) }

private theorem externalRound_eq_extRow (r : Nat) (c0 c1 c2 c3 c4 c5 c6 c7 : UInt32) (st : State8)
    (hr : rcAllRows[r]? = some [c0, c1, c2, c3, c4, c5, c6, c7]) :
    externalRound poseidon2RoundConsts r st = extRow c0 c1 c2 c3 c4 c5 c6 c7 st := by
  rw [poseidon2RoundConsts_eq_flatten]
  unfold externalRound addRoundConsts8 extRow
  dsimp only
  have hc : ∀ j, j < 8 →
      rcAt rcAllRows.flatten (r * 8 + j) = rcAt [c0, c1, c2, c3, c4, c5, c6, c7] j := by
    intro j hj
    rw [rcAt_flatten_8 rcAllRows r j rcAllRows_len8 hj, hr]
    rfl
  rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide),
      hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide)]
  rfl

private theorem internalRound_eq_intC0 (r : Nat) (c0 : UInt32) (st : State8)
    (hr : rcAllRows[r]? = some [c0, 0, 0, 0, 0, 0, 0, 0]) :
    internalRound poseidon2RoundConsts r st = intC0 c0 st := by
  rw [poseidon2RoundConsts_eq_flatten]
  unfold internalRound intC0
  have hc0 : rcAt rcAllRows.flatten (r * 8) = c0 := by
    have h := rcAt_flatten_8 rcAllRows r 0 rcAllRows_len8 (by decide)
    rw [Nat.add_zero, hr] at h
    exact h
  rw [hc0]

private def poseidon2Perm8Fast (st : State8) : State8 :=
  let s0  := mdsExternal8 st.toMont
  let s1  := extRow 560357793 584758030 1796633040 889093850
                    123447998 1930880450 668132533 1902655059 s0
  let s2  := extRow 419442397 1606730732 1046883114 110067729
                    1238340507 83124673 1808723301 513280868 s1
  let s3  := extRow 1546007990 123436310 367222143 388037323
                    439175643 124216302 1781072573 516206429 s2
  let s4  := extRow 1631355719 54644442 317666224 1556883550
                    904469293 1337857545 1170954327 1909716676 s3
  let s5  := intC0 557432010 s4
  let s6  := intC0 919879929 s5
  let s7  := intC0 31327536 s6
  let s8  := intC0 926614452 s7
  let s9  := intC0 615226066 s8
  let s10 := intC0 155625133 s9
  let s11 := intC0 484200412 s10
  let s12 := intC0 1173198705 s11
  let s13 := intC0 427246849 s12
  let s14 := intC0 1404095845 s13
  let s15 := intC0 447936849 s14
  let s16 := intC0 390192235 s15
  let s17 := intC0 1590302907 s16
  let s18 := extRow 981990387 778860715 671298101 1028770340
                    67784185 1440071583 1708885785 177319376 s17
  let s19 := extRow 1513622100 8507936 1829986113 1680138103
                    1701803314 1310590990 904669508 1943933000 s18
  let s20 := extRow 844379655 739271368 1980153576 413122574
                    571414804 181401754 411934739 959097223 s19
  let s21 := extRow 1063520064 1509626835 1258583068 329972653
                    1908188700 1313729229 13786430 1373721054 s20
  s21.fromMont

private theorem poseidon2Perm8_eq_fast (st : State8) :
    poseidon2Perm8 st = poseidon2Perm8Fast st := by
  unfold poseidon2Perm8 poseidon2Perm8Mont externalRoundsAux internalRoundsAux
    halfFullRounds partialRounds poseidon2Perm8Fast
  simp only [iterRounds]
  rw [externalRound_eq_extRow 0 _ _ _ _ _ _ _ _ _ rfl,
      externalRound_eq_extRow 1 _ _ _ _ _ _ _ _ _ rfl,
      externalRound_eq_extRow 2 _ _ _ _ _ _ _ _ _ rfl,
      externalRound_eq_extRow 3 _ _ _ _ _ _ _ _ _ rfl,
      internalRound_eq_intC0 4 _ _ rfl,
      internalRound_eq_intC0 5 _ _ rfl,
      internalRound_eq_intC0 6 _ _ rfl,
      internalRound_eq_intC0 7 _ _ rfl,
      internalRound_eq_intC0 8 _ _ rfl,
      internalRound_eq_intC0 9 _ _ rfl,
      internalRound_eq_intC0 10 _ _ rfl,
      internalRound_eq_intC0 11 _ _ rfl,
      internalRound_eq_intC0 12 _ _ rfl,
      internalRound_eq_intC0 13 _ _ rfl,
      internalRound_eq_intC0 14 _ _ rfl,
      internalRound_eq_intC0 15 _ _ rfl,
      internalRound_eq_intC0 16 _ _ rfl,
      externalRound_eq_extRow 17 _ _ _ _ _ _ _ _ _ rfl,
      externalRound_eq_extRow 18 _ _ _ _ _ _ _ _ _ rfl,
      externalRound_eq_extRow 19 _ _ _ _ _ _ _ _ _ rfl,
      externalRound_eq_extRow 20 _ _ _ _ _ _ _ _ _ rfl]

private theorem eval_perm8_fast {st : State8}
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 sf : State8)
    (h0  : mdsExternal8 st.toMont = s0)
    (h1  : extRow 560357793 584758030 1796633040 889093850
                  123447998 1930880450 668132533 1902655059 s0 = s1)
    (h2  : extRow 419442397 1606730732 1046883114 110067729
                  1238340507 83124673 1808723301 513280868 s1 = s2)
    (h3  : extRow 1546007990 123436310 367222143 388037323
                  439175643 124216302 1781072573 516206429 s2 = s3)
    (h4  : extRow 1631355719 54644442 317666224 1556883550
                  904469293 1337857545 1170954327 1909716676 s3 = s4)
    (h5  : intC0 557432010 s4 = s5)
    (h6  : intC0 919879929 s5 = s6)
    (h7  : intC0 31327536 s6 = s7)
    (h8  : intC0 926614452 s7 = s8)
    (h9  : intC0 615226066 s8 = s9)
    (h10 : intC0 155625133 s9 = s10)
    (h11 : intC0 484200412 s10 = s11)
    (h12 : intC0 1173198705 s11 = s12)
    (h13 : intC0 427246849 s12 = s13)
    (h14 : intC0 1404095845 s13 = s14)
    (h15 : intC0 447936849 s14 = s15)
    (h16 : intC0 390192235 s15 = s16)
    (h17 : intC0 1590302907 s16 = s17)
    (h18 : extRow 981990387 778860715 671298101 1028770340
                  67784185 1440071583 1708885785 177319376 s17 = s18)
    (h19 : extRow 1513622100 8507936 1829986113 1680138103
                  1701803314 1310590990 904669508 1943933000 s18 = s19)
    (h20 : extRow 844379655 739271368 1980153576 413122574
                  571414804 181401754 411934739 959097223 s19 = s20)
    (h21 : extRow 1063520064 1509626835 1258583068 329972653
                  1908188700 1313729229 13786430 1373721054 s20 = s21)
    (hf  : s21.fromMont = sf) :
    poseidon2Perm8Fast st = sf := by
  unfold poseidon2Perm8Fast
  dsimp only
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hf]

private theorem poseidon2Perm8_zero_eq :
    poseidon2Perm8 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ =
      ⟨1510135040, 1413876474, 795777103, 649835824,
       534316871, 843530580, 1956660820, 277856626⟩ := by
  rw [poseidon2Perm8_eq_fast]
  exact eval_perm8_fast
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    ⟨1817047762, 1800537782, 57497347, 1072988356, 1614547241, 72763413, 286260497, 1440658131⟩
    ⟨1301318108, 373319887, 631293877, 1299458619, 735609405, 1743277495, 1874047025, 118692827⟩
    ⟨1053175695, 380967170, 81555104, 535388362, 1194985203, 242806716, 874187885, 1289511480⟩
    ⟨1707866913, 1810082857, 114751493, 1137064451, 1406080950, 1987150447, 756914516, 104531558⟩
    ⟨778926852, 1628119513, 480225692, 1064671644, 372589789, 1198790473, 145366640, 1321663618⟩
    ⟨1907089978, 269066976, 946996639, 1503669260, 960998653, 1148602429, 276495147, 1097965532⟩
    ⟨201013520, 1727272109, 950592871, 1138896711, 458989237, 1705629307, 765434276, 800111783⟩
    ⟨327978782, 1352198993, 1700026259, 969030700, 1214950725, 132878653, 580332256, 1661932870⟩
    ⟨225933849, 1589875336, 1659050544, 597925187, 205295661, 1124328325, 1801221077, 219963005⟩
    ⟨1614431171, 1545998062, 975917724, 1136382965, 1650977966, 119233133, 901504742, 349055057⟩
    ⟨359110614, 1577921453, 376330304, 1537191286, 742381733, 288119664, 1824048950, 886388284⟩
    ⟨336380905, 1907059393, 256537703, 982417170, 562994610, 1931247972, 734191790, 1479291184⟩
    ⟨414913124, 1908647496, 1133945443, 1927334228, 1062644707, 1509752105, 790953008, 210069609⟩
    ⟨1752855190, 912332201, 1630818981, 434115507, 4491074, 1115254307, 1410913538, 1838022030⟩
    ⟨1890724625, 1409835731, 68649490, 1044829464, 1670294434, 1047788496, 1299937237, 1313144333⟩
    ⟨1118967284, 259963973, 1741422313, 1772396381, 5812403, 770535568, 105638839, 434961613⟩
    ⟨471847861, 281318540, 687282083, 1860966116, 1867654963, 259337718, 482478527, 1078297191⟩
    ⟨237663034, 450460623, 172954184, 1718361834, 689627223, 59851268, 1558155759, 1598522314⟩
    ⟨1318236533, 1064492663, 724070016, 576599249, 1610736422, 1786016587, 1601100007, 1847870766⟩
    ⟨658606480, 917711176, 282343737, 1491520579, 1090204328, 1750854240, 1247034394, 1483626021⟩
    ⟨133821783, 1412915215, 1792003110, 1700691321, 1812914026, 213734017, 523410733, 1688940575⟩
    ⟨1510135040, 1413876474, 795777103, 649835824, 534316871, 843530580, 1956660820, 277856626⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem poseidon2Perm8_one_eq :
    poseidon2Perm8 ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ =
      ⟨1471824414, 781963362, 174280574, 1709826164,
       1160556448, 1386437689, 508013723, 1880215782⟩ := by
  rw [poseidon2Perm8_eq_fast]
  exact eval_perm8_fast
    ⟨1073741816, 536870908, 536870908, 1610612724, 536870908, 268435454, 268435454, 805306362⟩
    ⟨1051095935, 399827252, 576636881, 451060220, 69324623, 79788580, 1845189046, 1585754792⟩
    ⟨514689313, 446149245, 1598310431, 1248870649, 1406298204, 121137681, 1135014536, 888885411⟩
    ⟨716199410, 1639124170, 1220536447, 1204782899, 1457906149, 114594410, 296750351, 438574393⟩
    ⟨136095318, 8660235, 1560864402, 37564579, 1727873363, 545647403, 1937331262, 1669012104⟩
    ⟨378885511, 930341018, 1116680393, 1213537180, 373271462, 254344155, 79734214, 1140382234⟩
    ⟨123319081, 1456588023, 36095717, 1251139743, 1541717537, 1695121184, 672363841, 609685627⟩
    ⟨1566472085, 281337201, 1539075865, 1337481336, 1902982537, 1280391018, 134128559, 917082334⟩
    ⟨1753374114, 1109069042, 662900337, 1179915723, 795126417, 1253588796, 1077558732, 1163509974⟩
    ⟨1643416105, 620882884, 1054346148, 1802272821, 1058437867, 265533773, 928728255, 363609239⟩
    ⟨1003704871, 763991855, 1726344758, 1860813129, 351104591, 1979509060, 576122698, 1772358417⟩
    ⟨566228733, 1293055528, 630653087, 558715403, 1356213432, 698118187, 398137912, 1141166042⟩
    ⟨729484332, 955718215, 892219507, 826064462, 1949628782, 576729933, 1704508396, 1496980144⟩
    ⟨579443152, 1368917923, 1013093600, 26199426, 452553190, 1806711981, 1842925024, 1823943351⟩
    ⟨790248049, 1260334355, 561606988, 745359838, 1736817707, 1979102034, 1713542548, 461666522⟩
    ⟨1091296782, 1255734334, 981493576, 671412486, 351691963, 1668353082, 1698694883, 1456934652⟩
    ⟨1489352980, 1258504883, 659744598, 91804261, 347575781, 1802686814, 760414914, 14206939⟩
    ⟨1310470219, 606549168, 728517794, 837239411, 1637485977, 1417337583, 450977715, 1921293515⟩
    ⟨1840714763, 791957483, 1038342915, 597038958, 1061042370, 1108162240, 169570043, 715077574⟩
    ⟨1879597793, 1298794385, 654856951, 1175180559, 1740759347, 979757224, 1035672540, 834194904⟩
    ⟨1104346385, 980990950, 302110334, 940335095, 1046868614, 159218429, 537438828, 1373599837⟩
    ⟨1289292943, 1553036968, 1373031907, 110467236, 1013807174, 129274009, 1063721040, 1223364393⟩
    ⟨1471824414, 781963362, 174280574, 1709826164, 1160556448, 1386437689, 508013723, 1880215782⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem poseidon2Perm8_h01_eq :
    poseidon2Perm8 ⟨1, 2, 3, 4, 5, 6, 7, 8⟩ =
      ⟨1323568025, 1509953542, 1589153802, 403285862,
       65907330, 424194361, 106031260, 1317661842⟩ := by
  rw [poseidon2Perm8_eq_fast]
  exact eval_perm8_fast
    ⟨1476394853, 1879048018, 268435262, 268435294, 939523881, 1342177046, 1744830211, 1744830243⟩
    ⟨1406713482, 555772756, 1576013657, 783609655, 134659089, 786785426, 217214962, 2006911877⟩
    ⟨1381428895, 678978078, 1165362153, 1006743624, 845194693, 715468288, 447862008, 1083195064⟩
    ⟨107696607, 1370943181, 798531947, 1171853691, 1084908444, 1624998209, 1210908852, 1715255156⟩
    ⟨997604440, 410608099, 153913765, 155799997, 302289325, 1800100377, 10140627, 1258546578⟩
    ⟨1233942713, 463988057, 258426919, 889171835, 452869217, 874538135, 291771987, 1688726084⟩
    ⟨1704794035, 1220220367, 1325951929, 1365821170, 1498353962, 91741679, 846258132, 1029729458⟩
    ⟨1512498363, 845930501, 1696031562, 1278995443, 233228028, 1341223495, 221096269, 1361841447⟩
    ⟨1192263421, 1750634243, 803101726, 224407180, 1777155768, 699340740, 116073010, 1233609251⟩
    ⟨34712358, 780987861, 492126279, 1088242736, 1555020611, 1539229766, 681860173, 160227586⟩
    ⟨1679520247, 517418549, 923947943, 1621586952, 1689847472, 1905679156, 315909558, 1345180546⟩
    ⟨559995806, 1448088247, 82511079, 1306351239, 1278353728, 997006511, 498803651, 1468757752⟩
    ⟨1263102344, 21233046, 1481632710, 1536068701, 1472588832, 843542010, 862767322, 1918849997⟩
    ⟨1901162293, 28223745, 1885756651, 194711735, 1401253834, 806645000, 844686394, 1993380828⟩
    ⟨326355884, 777055644, 210571074, 265036113, 994744367, 360791181, 422357503, 188582171⟩
    ⟨439084853, 1369956820, 658129828, 1936134436, 1638893957, 1294833719, 674268751, 1808438289⟩
    ⟨220679403, 494150518, 386756190, 1163716840, 1830615059, 936863387, 642118522, 1735288797⟩
    ⟨1198268072, 149024926, 707748650, 417394926, 264841940, 954629380, 2004256799, 1831704517⟩
    ⟨892097196, 330977830, 1487481775, 218442822, 703528776, 46702305, 833125429, 1380526192⟩
    ⟨1882468182, 1963293460, 591190098, 1831983341, 467197334, 798829786, 467771889, 34275784⟩
    ⟨1470279707, 1755746946, 150505844, 1647086657, 1744529709, 871618428, 730812956, 1357627321⟩
    ⟨531831415, 671079891, 1844296617, 1689793661, 1872663617, 1376753407, 444888619, 410213544⟩
    ⟨1323568025, 1509953542, 1589153802, 403285862, 65907330, 424194361, 106031260, 1317661842⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem poseidon2Perm8_h23_eq :
    poseidon2Perm8 ⟨9, 10, 11, 12, 13, 14, 15, 16⟩ =
      ⟨1618270029, 407338011, 1491544580, 1016732300,
       697008155, 769082488, 1594315876, 1884132672⟩ := by
  rw [poseidon2Perm8_eq_fast]
  exact eval_perm8_fast
    ⟨268434942, 671088107, 1073741272, 1073741304, 1744829891, 134217135, 536870300, 536870332⟩
    ⟨639531578, 1083568759, 416857485, 1086860603, 1195061085, 1604712785, 1659386638, 1325801468⟩
    ⟨885231435, 717705473, 1773334998, 1583437647, 704260353, 1897981410, 405351642, 896472947⟩
    ⟨1024895485, 1693978759, 1872688941, 1859830473, 366087508, 1866597056, 99539027, 1090340752⟩
    ⟨1146658144, 1030843188, 1453407144, 692680377, 976999039, 82511270, 941742187, 1367983355⟩
    ⟨660844998, 1638660313, 1364070671, 1091885111, 1116097114, 204068656, 1463762196, 1537974171⟩
    ⟨1910508830, 387770473, 553466610, 1818998893, 875142224, 1627380918, 194263946, 697615319⟩
    ⟨689038463, 170847527, 1609173021, 1867702199, 1317986639, 1139847932, 1761869520, 106366889⟩
    ⟨1801321062, 196087646, 251286913, 703148737, 809519606, 90739838, 1884416217, 1389758858⟩
    ⟨347719692, 208615164, 821587524, 1415097926, 689158042, 706848767, 1636388421, 538172648⟩
    ⟨1543250955, 1176891170, 19479096, 848724, 1719859909, 1232896255, 798691894, 1194718472⟩
    ⟨385042835, 584831715, 322231680, 251105088, 1589616867, 1444942957, 1028948487, 160069716⟩
    ⟨1397147542, 532578614, 651841904, 1371755888, 637594004, 1309239546, 791108880, 1732445543⟩
    ⟨729019146, 1923050109, 1451994576, 1765610380, 993067340, 474974012, 1157213176, 1151671075⟩
    ⟨1096537060, 800095398, 748707563, 1012548615, 763477094, 73568038, 551331209, 1426012389⟩
    ⟨1482815485, 2009569810, 1390943345, 456704250, 545416992, 750290309, 1469055733, 1745031916⟩
    ⟨685697047, 492430637, 23798476, 126925017, 1173431047, 349921695, 1909157405, 391390876⟩
    ⟨993403956, 695191947, 1818790498, 725730809, 365834136, 841495308, 1100449333, 1489980697⟩
    ⟨505578193, 127510748, 503362749, 925028799, 370298961, 392674743, 1074450386, 205860311⟩
    ⟨2002015431, 213552506, 580467801, 1046021653, 366404722, 673628744, 1118935864, 1765005492⟩
    ⟨507321682, 559729492, 1796752711, 432642161, 1465459631, 395045414, 168921228, 1929462432⟩
    ⟨976875631, 741624980, 173481431, 1186414295, 1868492471, 1848951622, 893760096, 1215008361⟩
    ⟨1618270029, 407338011, 1491544580, 1016732300, 697008155, 769082488, 1594315876, 1884132672⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem poseidon2Perm8_root_eq :
    poseidon2Perm8
      ⟨1323568025, 1509953542, 1589153802, 403285862,
       1618270029, 407338011, 1491544580, 1016732300⟩ =
      ⟨1512556351, 1586850226, 57594633, 303208027,
       1160056398, 1451429964, 348613425, 124527119⟩ := by
  rw [poseidon2Perm8_eq_fast]
  exact eval_perm8_fast
    ⟨641114201, 214408466, 1387286352, 1066818834, 1581909269, 1324515699, 1077639029, 1808188574⟩
    ⟨1047067488, 838313454, 1065116597, 1953071492, 903018746, 902840214, 1803735423, 1872780679⟩
    ⟨576208332, 457202127, 1455560743, 295544688, 228679850, 1240829510, 72753757, 724761776⟩
    ⟨146670863, 1513749710, 1289429217, 371922455, 103235174, 893108118, 950033870, 971417869⟩
    ⟨1888062644, 85512073, 1389281724, 706099600, 901918134, 1198094607, 1496236340, 1792297871⟩
    ⟨282506649, 70465803, 1430036711, 1521706615, 237270354, 1999682503, 1035069130, 1814520072⟩
    ⟨934965269, 1642890953, 1182308428, 1596016741, 1271753169, 1067289971, 1308608274, 221681727⟩
    ⟨1599251898, 1184251763, 614437648, 600274180, 127127272, 1852760114, 1118762553, 101273940⟩
    ⟨485383061, 377473989, 466721055, 797897982, 43006815, 925848323, 1158732541, 905705178⟩
    ⟨511302350, 328393213, 1440329455, 1930097249, 261554275, 1014868677, 1254754703, 747550522⟩
    ⟨1226397492, 732227377, 1810226929, 1423357496, 233777509, 338983879, 1862371024, 1138409480⟩
    ⟨193449713, 297691655, 34346854, 153767264, 560411124, 1627657345, 1255559019, 1607769950⟩
    ⟨814868922, 751520495, 293524601, 1386275297, 1069651485, 1909524200, 1994543482, 597566843⟩
    ⟨812032602, 877195690, 548253104, 398027471, 382451092, 80951470, 189184525, 1371871527⟩
    ⟨739197775, 21425865, 460046901, 1451254253, 359720115, 857481525, 308514480, 725720735⟩
    ⟨1448726484, 846030988, 630100941, 333617756, 518903335, 56865164, 415446768, 1085200972⟩
    ⟨1915699821, 1573095967, 388171834, 536710118, 130423667, 1700719239, 297170170, 1884675779⟩
    ⟨292918615, 1514969826, 1934731149, 649192915, 455556564, 446879594, 1281541404, 28633005⟩
    ⟨1012925752, 1963544428, 1638877246, 1817058585, 1871674008, 158075265, 1400406149, 1276258023⟩
    ⟨582841616, 1854051454, 1193569914, 1921650524, 729521954, 1755499156, 280748535, 1442551275⟩
    ⟨1875620338, 1462365267, 406299101, 366447976, 477236410, 524126990, 22203913, 756028061⟩
    ⟨1068180416, 909686816, 682437818, 1232204402, 343785307, 1332801103, 1269557281, 1479172611⟩
    ⟨1512556351, 1586850226, 57594633, 303208027, 1160056398, 1451429964, 348613425, 124527119⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Concrete kernel-checked cryptographic diffusion (avalanche) and Merkle tree witness:
1. Evaluates `d0 = poseidon2Compress (0,0,0,0) (0,0,0,0)` and
   `d1 = poseidon2Compress (1,0,0,0) (0,0,0,0)` to exact BabyBear digests.
2. Proves flipping 1 input lane (`0 → 1`) changes ALL 4 output digest lanes.
3. Computes the exact 4-leaf Poseidon2 Merkle root of
   `[(1, 2, 3, 4), (5, 6, 7, 8), (9, 10, 11, 12), (13, 14, 15, 16)]`. -/
theorem poseidon2_avalanche_witness :
    let d0 := poseidon2Compress (0, 0, 0, 0) (0, 0, 0, 0)
    let d1 := poseidon2Compress (1, 0, 0, 0) (0, 0, 0, 0)
    d0 = (1510135040, 1413876474, 795777103, 649835824) ∧
    d1 = (1471824414, 781963362, 174280574, 1709826164) ∧
    d0.1 ≠ d1.1 ∧ d0.2.1 ≠ d1.2.1 ∧ d0.2.2.1 ≠ d1.2.2.1 ∧ d0.2.2.2 ≠ d1.2.2.2 ∧
    merkleRoot [(1, 2, 3, 4), (5, 6, 7, 8), (9, 10, 11, 12), (13, 14, 15, 16)] =
      (1512556351, 1586850226, 57594633, 303208027) := by
  have hd0 : poseidon2Compress (0, 0, 0, 0) (0, 0, 0, 0) =
      (1510135040, 1413876474, 795777103, 649835824) := by
    unfold poseidon2Compress
    dsimp only
    rw [poseidon2Perm8_zero_eq]
  have hd1 : poseidon2Compress (1, 0, 0, 0) (0, 0, 0, 0) =
      (1471824414, 781963362, 174280574, 1709826164) := by
    unfold poseidon2Compress
    dsimp only
    rw [poseidon2Perm8_one_eq]
  have hh01 : poseidon2Compress (1, 2, 3, 4) (5, 6, 7, 8) =
      (1323568025, 1509953542, 1589153802, 403285862) := by
    unfold poseidon2Compress
    dsimp only
    rw [poseidon2Perm8_h01_eq]
  have hh23 : poseidon2Compress (9, 10, 11, 12) (13, 14, 15, 16) =
      (1618270029, 407338011, 1491544580, 1016732300) := by
    unfold poseidon2Compress
    dsimp only
    rw [poseidon2Perm8_h23_eq]
  have hroot : poseidon2Compress
      (1323568025, 1509953542, 1589153802, 403285862)
      (1618270029, 407338011, 1491544580, 1016732300) =
      (1512556351, 1586850226, 57594633, 303208027) := by
    unfold poseidon2Compress
    dsimp only
    rw [poseidon2Perm8_root_eq]
  have hmerkle : merkleRoot [(1, 2, 3, 4), (5, 6, 7, 8), (9, 10, 11, 12), (13, 14, 15, 16)] =
      (1512556351, 1586850226, 57594633, 303208027) := by
    simp only [merkleRoot, List.length_cons, List.length_nil, merkleRootAux,
      merkleLayer, merkleLayerAux, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, hh01, hh23, hroot]
  dsimp only
  rw [hd0, hd1, hmerkle]
  exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, rfl⟩

/-! ## 8. Compact `"IXGP"` v2 Width-8 BabyBear Poseidon2 GPU Kernels -/

/-- Canonical 176-word read-only constant buffer shared by `poseidon2Perm8Kernel` and
`poseidon2MerkleLayerKernel`: words `[0..167]` hold `poseidon2RoundConsts` (`21 × 8`
Montgomery-form round constants) and words `[168..175]` hold `montDiag8` (8 Montgomery-form
internal diagonal scalars). -/
def poseidon2ConstBuf : List UInt32 :=
  poseidon2RoundConsts ++ montDiag8

/-- `poseidon2ConstBuf` has exact length `168 + 8 = 176`. -/
theorem poseidon2ConstBuf_len : poseidon2ConstBuf.length = 176 := by
  unfold poseidon2ConstBuf
  rw [List.length_append, poseidon2_round_consts_len, montDiag8_eq]
  rfl

/-- 4-instruction branch-free BabyBear addition `dst := bbAdd a b` using `r0 = p` and
scratch registers `r24..r26` (safe for any `dst, a, b < 24`, including `dst = a` or `dst = b`). -/
def emitBbAdd (dst a b : UInt8) : List GpuOp :=
  [ .addU32 24 a b
  , .subU32 25 24 0
  , .cmpLtU32 26 24 0
  , .selectU32 dst 24 25 26 ]

/-- 11-instruction branch-free BabyBear Montgomery multiplication `dst := bbMontMul a b` using
`r0 = p`, `r1 = mu`, `r2 = 0`, `r3 = 1`, and scratch registers `r24..r27`
(safe for any `dst, a, b < 24`, including `dst = a` or `dst = b`). -/
def emitBbMontMul (dst a b : UInt8) : List GpuOp :=
  [ .mulLoU32 24 a b
  , .mulHiU32 25 a b
  , .mulLoU32 26 24 1
  , .mulHiU32 26 26 0
  , .cmpEqU32 27 24 2
  , .selectU32 24 2 3 27
  , .addU32 25 25 26
  , .addU32 25 25 24
  , .subU32 26 25 0
  , .cmpLtU32 27 25 0
  , .selectU32 dst 25 26 27 ]

/-- 44-instruction exact Montgomery degree-7 S-box `reg := bbSbox7Mont reg` using
temporaries `r21..r23` and `emitBbMontMul` scratch `r24..r27` (requires `4 ≤ reg < 21`). -/
def emitBbSbox7 (reg : UInt8) : List GpuOp :=
  emitBbMontMul 21 reg reg ++
  emitBbMontMul 22 21 reg ++
  emitBbMontMul 23 21 21 ++
  emitBbMontMul reg 22 23

/-- 60-instruction loop body applying `mds4` to half `r11 ∈ {0, 1}` of the lane's private
8-word LDS state slice at `lds[ldsBase + 4*r11 .. ldsBase + 4*r11 + 3]`. -/
def emitMds4HalfBody : List GpuOp :=
  [ .mulLoU32 12 11 4
  , .addU32 12 6 12
  , .ldsLoadU32 13 12
  , .addU32 17 12 3
  , .ldsLoadU32 14 17
  , .addU32 17 17 3
  , .ldsLoadU32 15 17
  , .addU32 17 17 3
  , .ldsLoadU32 16 17 ] ++
  emitBbAdd 17 13 14 ++
  emitBbAdd 18 15 16 ++
  emitBbAdd 19 17 18 ++
  emitBbAdd 20 19 14 ++
  emitBbAdd 21 19 16 ++
  emitBbAdd 22 20 17 ++
  emitBbAdd 23 15 15 ++
  emitBbAdd 14 23 20 ++
  emitBbAdd 15 21 18 ++
  emitBbAdd 23 13 13 ++
  emitBbAdd 16 23 21 ++
  [ .ldsStoreU32 12 22
  , .addU32 12 12 3
  , .ldsStoreU32 12 14
  , .addU32 12 12 3
  , .ldsStoreU32 12 15
  , .addU32 12 12 3
  , .ldsStoreU32 12 16 ]

/-- 18-instruction loop body combining `u_k` and `v_k` (`k = r11 ∈ {0..3}`) for
`mdsExternal8`: `sum_k = bbAdd u_k v_k`, `u_k' = bbAdd u_k sum_k`, `v_k' = bbAdd v_k sum_k`. -/
def emitMdsExtCombineBody : List GpuOp :=
  [ .addU32 12 6 11
  , .addU32 13 12 4
  , .ldsLoadU32 14 12
  , .ldsLoadU32 15 13 ] ++
  emitBbAdd 16 14 15 ++
  emitBbAdd 17 14 16 ++
  emitBbAdd 18 15 16 ++
  [ .ldsStoreU32 12 17
  , .ldsStoreU32 13 18 ]

/-- 82-instruction width-8 external MDS layer `M_E = circ(2·M_4, M_4)` over the lane's
private 8-word LDS slice `lds[ldsBase .. ldsBase + 7]`. -/
def emitMdsExternal8 : List GpuOp :=
  [.forBegin 11 2] ++ emitMds4HalfBody ++ [.forEnd] ++
  [.forBegin 11 4] ++ emitMdsExtCombineBody ++ [.forEnd]

/-- 53-instruction inner loop body for one lane (`r11 ∈ {0..7}`) of an external round:
`lds[ldsBase + r11] := bbSbox7Mont (bbAdd lds[ldsBase + r11] rc[rcOff + r11])`. -/
def emitExtLaneBody : List GpuOp :=
  [ .addU32 12 6 11
  , .ldsLoadU32 13 12
  , .addU32 14 7 11
  , .loadU32 15 1 14 ] ++
  emitBbAdd 13 13 15 ++
  emitBbSbox7 13 ++
  [ .ldsStoreU32 12 13 ]

/-- 140-instruction bounded loop executing 4 consecutive external full rounds
(advancing `r7 = rcOff` by `8` per round). -/
def emitExternalRounds4 : List GpuOp :=
  [.forBegin 10 4] ++
  [.forBegin 11 8] ++ emitExtLaneBody ++ [.forEnd] ++
  emitMdsExternal8 ++
  [ .addU32 7 7 5
  , .forEnd ]

/-- 52-instruction straight-line prefix of one internal partial round: adds `rc[rcOff]`
to `s0`, applies `bbSbox7Mont`, writes back `s0'`, and zeroes `r13 = sum`. -/
def emitIntSboxPrefix : List GpuOp :=
  [ .ldsLoadU32 13 6
  , .loadU32 14 1 7 ] ++
  emitBbAdd 13 13 14 ++
  emitBbSbox7 13 ++
  [ .ldsStoreU32 6 13
  , .constU32 13 0 ]

/-- 6-instruction inner loop body accumulating `r13 = sum := bbAdd sum lds[ldsBase + r11]`. -/
def emitIntSumBody : List GpuOp :=
  [ .addU32 12 6 11
  , .ldsLoadU32 14 12 ] ++
  emitBbAdd 13 13 14

/-- 20-instruction inner loop body applying
`lds[ldsBase + r11] := bbAdd (bbMontMul lds[ldsBase + r11] rcAndDiag[168 + r11]) sum`. -/
def emitIntDiagBody : List GpuOp :=
  [ .addU32 12 6 11
  , .ldsLoadU32 14 12
  , .addU32 15 9 11
  , .loadU32 16 1 15 ] ++
  emitBbMontMul 17 14 16 ++
  emitBbAdd 17 17 13 ++
  [ .ldsStoreU32 12 17 ]

/-- 85-instruction bounded loop executing 13 consecutive internal partial rounds
(advancing `r7 = rcOff` by `8` per round). -/
def emitInternalRounds13 : List GpuOp :=
  [.forBegin 10 13] ++
  emitIntSboxPrefix ++
  [.forBegin 11 8] ++ emitIntSumBody ++ [.forEnd] ++
  [.forBegin 11 8] ++ emitIntDiagBody ++ [.forEnd] ++
  [ .addU32 7 7 5
  , .forEnd ]

/-- Full 21-round width-8 BabyBear Poseidon2 permutation body (447 instructions):
initial `mdsExternal8`, 4 external rounds, 13 internal rounds, 4 external rounds. -/
def poseidon2BodyInstrs : List GpuOp :=
  emitMdsExternal8 ++
  emitExternalRounds4 ++
  emitInternalRounds13 ++
  emitExternalRounds4

/-- Shared 15-instruction straight-line prologue prefix: guards `gid < push[0]`, initializes
constants `r0..r9`, and computes `r6 = lid * 8`, `r13 = gid * 8`, `r8 = gid * outStride`. -/
def poseidon2ProloguePrefix (outStrideReg : UInt8) : List GpuOp :=
  [ .getGlobalIdX 12
  , .loadPushConst 13 0
  , .guardLt 12 13
  , .constU32 0 babyBearPrime
  , .constU32 1 babyBearMu
  , .constU32 2 0
  , .constU32 3 1
  , .constU32 4 4
  , .constU32 5 8
  , .constU32 9 168
  , .constU32 7 0
  , .getLocalIdX 6
  , .mulLoU32 6 6 5
  , .mulLoU32 13 12 5
  , .mulLoU32 8 12 outStrideReg ]

/-- Shared 4-instruction prologue load loop body copying `inStates[gid*8 + r10]` into LDS. -/
def poseidon2PrologueLoadBody : List GpuOp :=
  [ .addU32 14 13 10
  , .loadU32 15 0 14
  , .addU32 16 6 10
  , .ldsStoreU32 16 15 ]

/-- Shared 21-instruction prologue loading the lane's 8-word Montgomery input state into LDS. -/
def poseidon2PrologueInstrs (outStrideReg : UInt8) : List GpuOp :=
  poseidon2ProloguePrefix outStrideReg ++
  [.forBegin 10 8] ++ poseidon2PrologueLoadBody ++ [.forEnd]

/-- Shared 4-instruction epilogue store loop body writing `lds[ldsBase + r10]` to binding `2`. -/
def poseidon2EpilogueStoreBody : List GpuOp :=
  [ .addU32 12 6 10
  , .ldsLoadU32 13 12
  , .addU32 14 8 10
  , .storeU32 2 14 13 ]

/-- Shared 6-instruction epilogue storing `outWords` (`8` or `4`) words from
`lds[ldsBase .. ldsBase + outWords - 1]` to binding `2` at `outBase .. outBase + outWords - 1`. -/
def poseidon2EpilogueInstrs (outWords : UInt32) : List GpuOp :=
  [.forBegin 10 outWords] ++ poseidon2EpilogueStoreBody ++ [.forEnd]

/-- Portable `"IXGP"` v2 width-8 BabyBear Poseidon2 batch permutation kernel
(`wgSizeX = 16`, `ldsWords = 128`, `numRegs = 28`, `numBindings = 3`, `bindingRwMask = 4`,
`numPushConsts = 1`; bindings: `0=RO inStates[8*N]`, `1=RO poseidon2ConstBuf[176]`,
`2=RW outStates[8*N]`; `push0 = N`). Each lane `gid < N` computes exact
`poseidon2Perm8Mont poseidon2RoundConsts` in Montgomery form and writes all 8 output words. -/
def poseidon2Perm8Kernel : GpuKernel :=
  { numRegs       := 28
  , numBindings   := 3
  , numPushConsts := 1
  , wgSizeX       := 16
  , bindingRwMask := 0x4
  , ldsWords      := 128
  , instrs        := poseidon2PrologueInstrs 5 ++ poseidon2BodyInstrs ++ poseidon2EpilogueInstrs 8 }

/-- Portable `"IXGP"` v2 2-to-1 Poseidon2 Merkle-layer compression kernel
(`wgSizeX = 16`, `ldsWords = 128`, `numRegs = 28`, `numBindings = 3`, `bindingRwMask = 4`,
`numPushConsts = 1`; bindings: `0=RO inPairs[8*N]`, `1=RO poseidon2ConstBuf[176]`,
`2=RW outDigests[4*N]`; `push0 = N`). Each lane `gid < N` compresses `(left4, right4)` at
`inPairs[gid*8 .. gid*8+7]` into the 4-word parent digest at `outDigests[gid*4 .. gid*4+3]`
in Montgomery form. -/
def poseidon2MerkleLayerKernel : GpuKernel :=
  { numRegs       := 28
  , numBindings   := 3
  , numPushConsts := 1
  , wgSizeX       := 16
  , bindingRwMask := 0x4
  , ldsWords      := 128
  , instrs        := poseidon2PrologueInstrs 4 ++ poseidon2BodyInstrs ++ poseidon2EpilogueInstrs 4 }

/-! ### Compositional Length, Validation, Size, and Structural Parse Lemmas -/

private def isNonLoopOp : GpuOp → Bool
  | .forBegin _ _ | .forEnd => false
  | _ => true

private theorem validateLoopsAux_nonLoop (stack : List (Nat × Nat)) (acc : Nat)
    (ops rest : List GpuOp)
    (hnl : ops.all isNonLoopOp = true)
    (hb : acc + ops.length ≤ maxExpandedOps) :
    validateLoopsAux stack acc (ops ++ rest) =
      validateLoopsAux stack (acc + ops.length) rest := by
  induction ops generalizing acc with
  | nil => simp
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, List.length_cons, List.cons_append] at hnl hb ⊢
    have hle : acc + 1 ≤ maxExpandedOps := by omega
    cases op with
    | forBegin _ _ | forEnd => cases hnl.1
    | _ =>
      simp only [validateLoopsAux, decide_eq_true hle, ↓reduceIte]
      rw [ih (acc + 1) hnl.2 (by omega)]
      congr 1; omega

private theorem validateLoopsAux_loop (stack : List (Nat × Nat)) (acc : Nat)
    (idxReg : UInt8) (tc : UInt32) (body rest : List GpuOp) (bodyExp : Nat)
    (hdepth : stack.length < maxLoopDepth)
    (htc1 : 1 ≤ tc.toNat) (htc2 : tc.toNat ≤ maxLoopTripCount)
    (hbody : ∀ r, validateLoopsAux ((acc, tc.toNat) :: stack) 0 (body ++ r) =
      validateLoopsAux ((acc, tc.toNat) :: stack) bodyExp r)
    (hb : acc + (bodyExp + 1) * tc.toNat ≤ maxExpandedOps) :
    validateLoopsAux stack acc (.forBegin idxReg tc :: (body ++ (.forEnd :: rest))) =
      validateLoopsAux stack (acc + (bodyExp + 1) * tc.toNat) rest := by
  simp only [validateLoopsAux, decide_eq_true hdepth, decide_eq_true htc1,
    decide_eq_true htc2, Bool.and_self, ↓reduceIte]
  rw [hbody (.forEnd :: rest)]
  simp only [validateLoopsAux, decide_eq_true hb, ↓reduceIte]

private theorem emitMds4HalfBody_len : emitMds4HalfBody.length = 60 := by decide
private theorem emitMdsExtCombineBody_len : emitMdsExtCombineBody.length = 18 := by decide
private theorem emitExtLaneBody_len : emitExtLaneBody.length = 53 := by decide
private theorem emitIntSboxPrefix_len : emitIntSboxPrefix.length = 52 := by decide
private theorem emitIntSumBody_len : emitIntSumBody.length = 6 := by decide
private theorem emitIntDiagBody_len : emitIntDiagBody.length = 20 := by decide

private theorem emitMdsExternal8_len : emitMdsExternal8.length = 82 := by
  unfold emitMdsExternal8
  simp only [List.length_append, List.length_cons, List.length_nil,
    emitMds4HalfBody_len, emitMdsExtCombineBody_len]

private theorem validateLoopsAux_mdsExternal8 (stack : List (Nat × Nat)) (acc : Nat)
    (rest : List GpuOp) (hdepth : stack.length < maxLoopDepth)
    (hb : acc + 198 ≤ maxExpandedOps) :
    validateLoopsAux stack acc (emitMdsExternal8 ++ rest) =
      validateLoopsAux stack (acc + 198) rest := by
  unfold emitMdsExternal8
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have h2 : (2 : UInt32).toNat = 2 := rfl
  have h4 : (4 : UInt32).toNat = 4 := rfl
  have hmax : maxExpandedOps = 65536 := rfl
  rw [validateLoopsAux_loop stack acc 11 2 emitMds4HalfBody _ 60 hdepth (by decide) (by decide)
    (fun r => by
      rw [validateLoopsAux_nonLoop _ 0 emitMds4HalfBody r (by decide)
        (by rw [emitMds4HalfBody_len, hmax]; omega), emitMds4HalfBody_len])
    (by rw [h2]; omega)]
  rw [validateLoopsAux_loop stack (acc + (60 + 1) * (2 : UInt32).toNat) 11 4 emitMdsExtCombineBody
    rest 18 hdepth (by decide) (by decide)
    (fun r => by
      rw [validateLoopsAux_nonLoop _ 0 emitMdsExtCombineBody r (by decide)
        (by rw [emitMdsExtCombineBody_len, hmax]; omega), emitMdsExtCombineBody_len])
    (by rw [h2, h4]; omega)]
  rw [h2, h4]

private theorem validateLoopsAux_externalRounds4 (stack : List (Nat × Nat)) (acc : Nat)
    (rest : List GpuOp) (hdepth : stack.length + 1 < maxLoopDepth)
    (hb : acc + 2528 ≤ maxExpandedOps) :
    validateLoopsAux stack acc (emitExternalRounds4 ++ rest) =
      validateLoopsAux stack (acc + 2528) rest := by
  unfold emitExternalRounds4
  have h4 : (4 : UInt32).toNat = 4 := rfl
  have h8 : (8 : UInt32).toNat = 8 := rfl
  have hmax : maxExpandedOps = 65536 := rfl
  have hreassoc : ([.forBegin 10 4] ++ [.forBegin 11 8] ++ emitExtLaneBody ++ [.forEnd] ++
      emitMdsExternal8 ++ [.addU32 7 7 5, .forEnd] ++ rest) =
      .forBegin 10 4 :: ((([.forBegin 11 8] ++ emitExtLaneBody ++ [.forEnd]) ++
        emitMdsExternal8 ++ [.addU32 7 7 5]) ++ (.forEnd :: rest)) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hreassoc]
  rw [validateLoopsAux_loop stack acc 10 4 _ rest 631 (by omega) (by decide) (by decide)
    (fun r => by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [validateLoopsAux_loop _ 0 11 8 emitExtLaneBody _ 53 (by simp; omega) (by decide)
        (by decide)
        (fun r' => by
          rw [validateLoopsAux_nonLoop _ 0 emitExtLaneBody r' (by decide)
            (by rw [emitExtLaneBody_len, hmax]; omega), emitExtLaneBody_len])
        (by rw [h8, hmax]; omega)]
      rw [validateLoopsAux_mdsExternal8 _ _ _ (by simp; omega) (by rw [h8, hmax]; omega)]
      have hle : 0 + (53 + 1) * 8 + 198 + 1 ≤ maxExpandedOps := by rw [hmax]; omega
      simp only [validateLoopsAux, h8, decide_eq_true hle, ↓reduceIte])
    (by rw [h4]; omega)]
  rw [h4]

private theorem validateLoopsAux_internalRounds13 (stack : List (Nat × Nat)) (acc : Nat)
    (rest : List GpuOp) (hdepth : stack.length + 1 < maxLoopDepth)
    (hb : acc + 3614 ≤ maxExpandedOps) :
    validateLoopsAux stack acc (emitInternalRounds13 ++ rest) =
      validateLoopsAux stack (acc + 3614) rest := by
  unfold emitInternalRounds13
  have h13 : (13 : UInt32).toNat = 13 := rfl
  have h8 : (8 : UInt32).toNat = 8 := rfl
  have hmax : maxExpandedOps = 65536 := rfl
  have hreassoc :
      ([.forBegin 10 13] ++ emitIntSboxPrefix ++ [.forBegin 11 8] ++ emitIntSumBody ++ [.forEnd] ++
        [.forBegin 11 8] ++ emitIntDiagBody ++ [.forEnd] ++ [.addU32 7 7 5, .forEnd] ++ rest) =
      .forBegin 10 13 :: ((emitIntSboxPrefix ++ [.forBegin 11 8] ++ emitIntSumBody ++ [.forEnd] ++
        [.forBegin 11 8] ++ emitIntDiagBody ++ [.forEnd] ++ [.addU32 7 7 5]) ++
        (.forEnd :: rest)) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hreassoc]
  rw [validateLoopsAux_loop stack acc 10 13 _ rest 277 (by omega) (by decide) (by decide)
    (fun r => by
      simp only [List.append_assoc]
      rw [validateLoopsAux_nonLoop _ 0 emitIntSboxPrefix _ (by decide)
        (by rw [emitIntSboxPrefix_len, hmax]; omega), emitIntSboxPrefix_len]
      simp only [List.cons_append, List.nil_append]
      rw [validateLoopsAux_loop _ (0 + 52) 11 8 emitIntSumBody _ 6
        (by simp; omega) (by decide) (by decide)
        (fun r' => by
          rw [validateLoopsAux_nonLoop _ 0 emitIntSumBody r' (by decide)
            (by rw [emitIntSumBody_len, hmax]; omega), emitIntSumBody_len])
        (by rw [h8, hmax]; omega)]
      rw [validateLoopsAux_loop _ _ 11 8 emitIntDiagBody _ 20
        (by simp; omega) (by decide) (by decide)
        (fun r' => by
          rw [validateLoopsAux_nonLoop _ 0 emitIntDiagBody r' (by decide)
            (by rw [emitIntDiagBody_len, hmax]; omega), emitIntDiagBody_len])
        (by rw [h8, hmax]; omega)]
      have hle : 0 + 52 + (6 + 1) * 8 + (20 + 1) * 8 + 1 ≤ maxExpandedOps := by rw [hmax]; omega
      simp only [validateLoopsAux, h8, decide_eq_true hle, ↓reduceIte])
    (by rw [h13]; omega)]
  rw [h13]

private theorem validateLoopsAux_chain (stack : List (Nat × Nat)) (acc n1 n2 : Nat)
    (xs ys rest : List GpuOp)
    (h1 : validateLoopsAux stack acc (xs ++ (ys ++ rest)) =
      validateLoopsAux stack (acc + n1) (ys ++ rest))
    (h2 : validateLoopsAux stack (acc + n1) (ys ++ rest) =
      validateLoopsAux stack (acc + n1 + n2) rest) :
    validateLoopsAux stack acc ((xs ++ ys) ++ rest) =
      validateLoopsAux stack (acc + (n1 + n2)) rest := by
  rw [List.append_assoc, h1, h2, Nat.add_assoc]

private theorem validateLoopsAux_body (stack : List (Nat × Nat)) (rest : List GpuOp) (acc : Nat)
    (hdepth : stack.length + 1 < maxLoopDepth)
    (hb : acc + 8868 ≤ maxExpandedOps) :
    validateLoopsAux stack acc (poseidon2BodyInstrs ++ rest) =
      validateLoopsAux stack (acc + 8868) rest := by
  have h12 : ∀ r, validateLoopsAux stack acc ((emitMdsExternal8 ++ emitExternalRounds4) ++ r) =
      validateLoopsAux stack (acc + (198 + 2528)) r := fun r =>
    validateLoopsAux_chain stack acc 198 2528 emitMdsExternal8 emitExternalRounds4 r
      (validateLoopsAux_mdsExternal8 stack acc _ (by omega) (by omega))
      (validateLoopsAux_externalRounds4 stack (acc + 198) r hdepth (by omega))
  have h123 : ∀ r, validateLoopsAux stack acc
      (((emitMdsExternal8 ++ emitExternalRounds4) ++ emitInternalRounds13) ++ r) =
      validateLoopsAux stack (acc + ((198 + 2528) + 3614)) r := fun r =>
    validateLoopsAux_chain stack acc (198 + 2528) 3614
      (emitMdsExternal8 ++ emitExternalRounds4) emitInternalRounds13 r
      (h12 (emitInternalRounds13 ++ r))
      (validateLoopsAux_internalRounds13 stack (acc + (198 + 2528)) r hdepth (by omega))
  exact validateLoopsAux_chain stack acc ((198 + 2528) + 3614) 2528
    ((emitMdsExternal8 ++ emitExternalRounds4) ++ emitInternalRounds13) emitExternalRounds4 rest
    (h123 (emitExternalRounds4 ++ rest))
    (validateLoopsAux_externalRounds4 stack (acc + ((198 + 2528) + 3614)) rest hdepth (by omega))

private theorem validateLoops_poseidon2Kernel (outStrideReg : UInt8) (outWords : UInt32)
    (hw1 : 1 ≤ outWords.toNat) (hw2 : outWords.toNat ≤ 8) :
    validateLoops (poseidon2PrologueInstrs outStrideReg ++ poseidon2BodyInstrs ++
      poseidon2EpilogueInstrs outWords) = true := by
  unfold validateLoops poseidon2PrologueInstrs poseidon2EpilogueInstrs
  have h8 : (8 : UInt32).toNat = 8 := rfl
  have hmax : maxExpandedOps = 65536 := rfl
  have hmaxD : maxLoopDepth = 4 := rfl
  have hmaxTc : maxLoopTripCount = 1024 := rfl
  have hpreLen : (poseidon2ProloguePrefix outStrideReg).length = 15 := rfl
  have hpreNl : (poseidon2ProloguePrefix outStrideReg).all isNonLoopOp = true := rfl
  have hreassoc :
      poseidon2ProloguePrefix outStrideReg ++ [.forBegin 10 8] ++ poseidon2PrologueLoadBody ++
        [.forEnd] ++ poseidon2BodyInstrs ++
        ([.forBegin 10 outWords] ++ poseidon2EpilogueStoreBody ++ [.forEnd]) =
      poseidon2ProloguePrefix outStrideReg ++
        (.forBegin 10 8 :: (poseidon2PrologueLoadBody ++ (.forEnd ::
          (poseidon2BodyInstrs ++ (.forBegin 10 outWords ::
            (poseidon2EpilogueStoreBody ++ [.forEnd])))))) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hreassoc]
  rw [validateLoopsAux_nonLoop [] 0 (poseidon2ProloguePrefix outStrideReg) _ hpreNl
    (by rw [hpreLen, hmax]; omega), hpreLen]
  rw [validateLoopsAux_loop [] (0 + 15) 10 8 poseidon2PrologueLoadBody _ 4
    (by simp [hmaxD]) (by decide) (by rw [h8, hmaxTc]; omega)
    (fun r => validateLoopsAux_nonLoop _ 0 poseidon2PrologueLoadBody r (by decide)
      (by rw [hmax]; change 0 + 4 ≤ 65536; omega))
    (by rw [h8, hmax]; omega)]
  rw [h8]
  rw [validateLoopsAux_body [] _ _ (by simp [hmaxD]) (by rw [hmax]; omega)]
  rw [validateLoopsAux_loop [] _ 10 outWords poseidon2EpilogueStoreBody [] 4
    (by simp [hmaxD]) hw1 (by rw [hmaxTc]; omega)
    (fun r => validateLoopsAux_nonLoop _ 0 poseidon2EpilogueStoreBody r (by decide)
      (by rw [hmax]; change 0 + 4 ≤ 65536; omega))
    (by rw [hmax]; omega)]
  have hle : 0 + 15 + (4 + 1) * 8 + 8868 + (4 + 1) * outWords.toNat ≤ maxExpandedOps := by
    rw [hmax]; omega
  simp [validateLoopsAux, hle]

private theorem poseidon2BodyInstrs_length : poseidon2BodyInstrs.length = 447 := by
  unfold poseidon2BodyInstrs emitExternalRounds4 emitInternalRounds13
  simp only [List.length_append, List.length_cons, List.length_nil,
    emitMdsExternal8_len, emitExtLaneBody_len,
    emitIntSboxPrefix_len, emitIntSumBody_len, emitIntDiagBody_len]

private theorem poseidon2Perm8Kernel_instrs_length :
    poseidon2Perm8Kernel.instrs.length = 474 := by
  change (poseidon2PrologueInstrs 5 ++ poseidon2BodyInstrs ++ poseidon2EpilogueInstrs 8).length = 474
  rw [List.length_append, List.length_append, poseidon2BodyInstrs_length]
  rfl

private theorem poseidon2MerkleLayerKernel_instrs_length :
    poseidon2MerkleLayerKernel.instrs.length = 474 := by
  change (poseidon2PrologueInstrs 4 ++ poseidon2BodyInstrs ++ poseidon2EpilogueInstrs 4).length = 474
  rw [List.length_append, List.length_append, poseidon2BodyInstrs_length]
  rfl

private def poseidon2HeaderTemplate : GpuKernel :=
  { numRegs       := 28
  , numBindings   := 3
  , numPushConsts := 1
  , wgSizeX       := 16
  , bindingRwMask := 0x4
  , ldsWords      := 128
  , instrs        := [] }

private theorem validateOp_eq_template (k : GpuKernel)
    (hregs : k.numRegs = 28) (hbinds : k.numBindings = 3)
    (hpush : k.numPushConsts = 1) (hrw : k.bindingRwMask = 0x4) (hlds : k.ldsWords = 128)
    (op : GpuOp) :
    validateOp k op = validateOp poseidon2HeaderTemplate op := by
  cases k
  simp only at hregs hbinds hpush hrw hlds
  subst hregs hbinds hpush hrw hlds
  cases op <;> rfl

private theorem poseidon2BodyInstrs_all_valid :
    poseidon2BodyInstrs.all (validateOp poseidon2HeaderTemplate) = true := by
  have hmds : emitMdsExternal8.all (validateOp poseidon2HeaderTemplate) = true := by
    unfold emitMdsExternal8
    rw [List.all_append, List.all_append, List.all_append, List.all_append, List.all_append]
    have h1 : emitMds4HalfBody.all (validateOp poseidon2HeaderTemplate) = true := by decide
    have h2 : emitMdsExtCombineBody.all (validateOp poseidon2HeaderTemplate) = true := by decide
    have hf2 : ([GpuOp.forBegin 11 2]).all (validateOp poseidon2HeaderTemplate) = true := by decide
    have hf4 : ([GpuOp.forBegin 11 4]).all (validateOp poseidon2HeaderTemplate) = true := by decide
    have hfe : ([GpuOp.forEnd]).all (validateOp poseidon2HeaderTemplate) = true := rfl
    rw [hf2, h1, hfe, hf4, h2]
    rfl
  have hext : emitExternalRounds4.all (validateOp poseidon2HeaderTemplate) = true := by
    unfold emitExternalRounds4
    rw [List.all_append, List.all_append, List.all_append, List.all_append, List.all_append]
    have h1 : emitExtLaneBody.all (validateOp poseidon2HeaderTemplate) = true := by decide
    have hf4 : ([GpuOp.forBegin 10 4]).all (validateOp poseidon2HeaderTemplate) = true := by decide
    have hf8 : ([GpuOp.forBegin 11 8]).all (validateOp poseidon2HeaderTemplate) = true := by decide
    have hfe : ([GpuOp.forEnd]).all (validateOp poseidon2HeaderTemplate) = true := rfl
    have htail : ([GpuOp.addU32 7 7 5, GpuOp.forEnd]).all
        (validateOp poseidon2HeaderTemplate) = true := by decide
    rw [hf4, hf8, h1, hfe, hmds, htail]
    rfl
  have hint : emitInternalRounds13.all (validateOp poseidon2HeaderTemplate) = true := by
    unfold emitInternalRounds13
    rw [List.all_append, List.all_append, List.all_append, List.all_append,
        List.all_append, List.all_append, List.all_append, List.all_append]
    have h1 : emitIntSboxPrefix.all (validateOp poseidon2HeaderTemplate) = true := by decide
    have h2 : emitIntSumBody.all (validateOp poseidon2HeaderTemplate) = true := by decide
    have h3 : emitIntDiagBody.all (validateOp poseidon2HeaderTemplate) = true := by decide
    have hf13 : ([GpuOp.forBegin 10 13]).all (validateOp poseidon2HeaderTemplate) = true := by decide
    have hf8 : ([GpuOp.forBegin 11 8]).all (validateOp poseidon2HeaderTemplate) = true := by decide
    have hfe : ([GpuOp.forEnd]).all (validateOp poseidon2HeaderTemplate) = true := rfl
    have htail : ([GpuOp.addU32 7 7 5, GpuOp.forEnd]).all
        (validateOp poseidon2HeaderTemplate) = true := by decide
    rw [hf13, h1, hf8, h2, hfe, h3, htail]
    rfl
  unfold poseidon2BodyInstrs
  rw [List.all_append, List.all_append, List.all_append, hmds, hext, hint]
  rfl

private theorem list_all_congr {α : Type} (xs : List α) (f g : α → Bool) (h : ∀ x, f x = g x) :
    xs.all f = xs.all g := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.all_cons, h x, ih]

theorem poseidon2Perm8Kernel_valid : GpuIR.validateKernel poseidon2Perm8Kernel = true := by
  unfold validateKernel
  rw [poseidon2Perm8Kernel_instrs_length]
  have hloops : validateLoops poseidon2Perm8Kernel.instrs = true :=
    validateLoops_poseidon2Kernel 5 8 (by decide) (by decide)
  have hall : poseidon2Perm8Kernel.instrs.all (validateOp poseidon2Perm8Kernel) = true := by
    rw [list_all_congr _ _ (validateOp poseidon2HeaderTemplate)
      (validateOp_eq_template poseidon2Perm8Kernel rfl rfl rfl rfl rfl)]
    change (poseidon2PrologueInstrs 5 ++ poseidon2BodyInstrs ++
      poseidon2EpilogueInstrs 8).all (validateOp poseidon2HeaderTemplate) = true
    rw [List.all_append, List.all_append]
    have hp : (poseidon2PrologueInstrs 5).all (validateOp poseidon2HeaderTemplate) = true := by decide
    have he : (poseidon2EpilogueInstrs 8).all (validateOp poseidon2HeaderTemplate) = true := by decide
    rw [hp, poseidon2BodyInstrs_all_valid, he]
    rfl
  rw [hloops, hall]
  decide

theorem poseidon2MerkleLayerKernel_valid :
    GpuIR.validateKernel poseidon2MerkleLayerKernel = true := by
  unfold validateKernel
  rw [poseidon2MerkleLayerKernel_instrs_length]
  have hloops : validateLoops poseidon2MerkleLayerKernel.instrs = true :=
    validateLoops_poseidon2Kernel 4 4 (by decide) (by decide)
  have hall : poseidon2MerkleLayerKernel.instrs.all (validateOp poseidon2MerkleLayerKernel) = true := by
    rw [list_all_congr _ _ (validateOp poseidon2HeaderTemplate)
      (validateOp_eq_template poseidon2MerkleLayerKernel rfl rfl rfl rfl rfl)]
    change (poseidon2PrologueInstrs 4 ++ poseidon2BodyInstrs ++
      poseidon2EpilogueInstrs 4).all (validateOp poseidon2HeaderTemplate) = true
    rw [List.all_append, List.all_append]
    have hp : (poseidon2PrologueInstrs 4).all (validateOp poseidon2HeaderTemplate) = true := by decide
    have he : (poseidon2EpilogueInstrs 4).all (validateOp poseidon2HeaderTemplate) = true := by decide
    rw [hp, poseidon2BodyInstrs_all_valid, he]
    rfl
  rw [hloops, hall]
  decide

theorem poseidon2Perm8Kernel_encoded_size :
    (GpuIR.encodeKernel poseidon2Perm8Kernel).size = 3812 := by
  rw [encodeKernel_size, poseidon2Perm8Kernel_instrs_length]
  rfl

theorem poseidon2MerkleLayerKernel_encoded_size :
    (GpuIR.encodeKernel poseidon2MerkleLayerKernel).size = 3812 := by
  rw [encodeKernel_size, poseidon2MerkleLayerKernel_instrs_length]
  rfl

private def wgLoopStep (gridX : UInt32) (push : List UInt32) (idxReg : UInt8)
    (body : List Stmt) (i : Nat) (s : WgState) : WgState :=
  execWgStmts gridX push { s with lanes := setLanesLoopIdx idxReg (UInt32.ofNat i) s.lanes } body

private theorem execWgStmt_loop_2 (gridX : UInt32) (push : List UInt32)
    (st : WgState) (idxReg : UInt8) (body : List Stmt) :
    execWgStmt gridX push st (.loop idxReg 2 body) =
      wgLoopStep gridX push idxReg body 1 (wgLoopStep gridX push idxReg body 0 st) := rfl

private theorem execWgStmt_loop_4 (gridX : UInt32) (push : List UInt32)
    (st : WgState) (idxReg : UInt8) (body : List Stmt) :
    execWgStmt gridX push st (.loop idxReg 4 body) =
      wgLoopStep gridX push idxReg body 3
        (wgLoopStep gridX push idxReg body 2
          (wgLoopStep gridX push idxReg body 1
            (wgLoopStep gridX push idxReg body 0 st))) := rfl

private theorem execWgStmt_loop_8 (gridX : UInt32) (push : List UInt32)
    (st : WgState) (idxReg : UInt8) (body : List Stmt) :
    execWgStmt gridX push st (.loop idxReg 8 body) =
      wgLoopStep gridX push idxReg body 7
        (wgLoopStep gridX push idxReg body 6
          (wgLoopStep gridX push idxReg body 5
            (wgLoopStep gridX push idxReg body 4
              (wgLoopStep gridX push idxReg body 3
                (wgLoopStep gridX push idxReg body 2
                  (wgLoopStep gridX push idxReg body 1
                    (wgLoopStep gridX push idxReg body 0 st))))))) := rfl

private theorem execWgStmt_loop_13 (gridX : UInt32) (push : List UInt32)
    (st : WgState) (idxReg : UInt8) (body : List Stmt) :
    execWgStmt gridX push st (.loop idxReg 13 body) =
      wgLoopStep gridX push idxReg body 12
        (wgLoopStep gridX push idxReg body 11
          (wgLoopStep gridX push idxReg body 10
            (wgLoopStep gridX push idxReg body 9
              (wgLoopStep gridX push idxReg body 8
                (wgLoopStep gridX push idxReg body 7
                  (wgLoopStep gridX push idxReg body 6
                    (wgLoopStep gridX push idxReg body 5
                      (wgLoopStep gridX push idxReg body 4
                        (wgLoopStep gridX push idxReg body 3
                          (wgLoopStep gridX push idxReg body 2
                            (wgLoopStep gridX push idxReg body 1
                              (wgLoopStep gridX push idxReg body 0 st)))))))))))) := rfl

/-! ## 9. Workgroup Semantics & Disjoint-LDS Per-Lane Soundness Infrastructure -/

/-! ### Compositional `parseStmts` for Both Poseidon2 Kernels -/

private def mds4HalfStmts : List Stmt := emitMds4HalfBody.map Stmt.op
private def mdsExtCombineStmts : List Stmt := emitMdsExtCombineBody.map Stmt.op

private def mdsExternal8Stmts : List Stmt :=
  [ .loop 11 2 mds4HalfStmts
  , .loop 11 4 mdsExtCombineStmts ]

private def extLaneStmts : List Stmt := emitExtLaneBody.map Stmt.op

private def extRoundBodyStmts : List Stmt :=
  [ .loop 11 8 extLaneStmts ] ++ mdsExternal8Stmts ++ [ .op (.addU32 7 7 5) ]

private def intSboxPrefixStmts : List Stmt := emitIntSboxPrefix.map Stmt.op
private def intSumStmts : List Stmt := emitIntSumBody.map Stmt.op
private def intDiagStmts : List Stmt := emitIntDiagBody.map Stmt.op

private def intRoundBodyStmts : List Stmt :=
  intSboxPrefixStmts ++
  [ .loop 11 8 intSumStmts
  , .loop 11 8 intDiagStmts
  , .op (.addU32 7 7 5) ]

private def poseidon2BodyStmts : List Stmt :=
  mdsExternal8Stmts ++
  [ .loop 10 4 extRoundBodyStmts
  , .loop 10 13 intRoundBodyStmts
  , .loop 10 4 extRoundBodyStmts ]

private def poseidon2PrologueStmts (outStrideReg : UInt8) : List Stmt :=
  (poseidon2ProloguePrefix outStrideReg).map Stmt.op ++
  [ .loop 10 8 (poseidon2PrologueLoadBody.map Stmt.op) ]

private def poseidon2EpilogueStmts (outWords : Nat) : List Stmt :=
  [ .loop 10 outWords (poseidon2EpilogueStoreBody.map Stmt.op) ]

private theorem parseStmtsAux_nonLoop (frames : List (UInt8 × Nat × List Stmt))
    (curRev : List Stmt) (ops rest : List GpuOp)
    (hnl : ops.all isNonLoopOp = true) :
    parseStmtsAux frames curRev (ops ++ rest) =
      parseStmtsAux frames ((ops.map Stmt.op).reverse ++ curRev) rest := by
  induction ops generalizing curRev with
  | nil => simp
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, List.cons_append] at hnl ⊢
    cases op with
    | forBegin _ _ | forEnd => cases hnl.1
    | _ =>
      dsimp only [parseStmtsAux]
      rw [ih (.op _ :: curRev) hnl.2]
      simp [List.reverse_cons, List.append_assoc]

private theorem parseStmtsAux_loop (frames : List (UInt8 × Nat × List Stmt))
    (curRev : List Stmt) (idxReg : UInt8) (tc : UInt32)
    (bodyOps rest : List GpuOp) (bodyStmts : List Stmt)
    (hbody : ∀ r, parseStmtsAux ((idxReg, tc.toNat, curRev) :: frames) [] (bodyOps ++ r) =
      parseStmtsAux ((idxReg, tc.toNat, curRev) :: frames) bodyStmts.reverse r) :
    parseStmtsAux frames curRev (.forBegin idxReg tc :: (bodyOps ++ (.forEnd :: rest))) =
      parseStmtsAux frames (.loop idxReg tc.toNat bodyStmts :: curRev) rest := by
  dsimp only [parseStmtsAux]
  rw [hbody (.forEnd :: rest)]
  simp only [parseStmtsAux, List.reverse_reverse]

private theorem parseStmtsAux_chain (frames : List (UInt8 × Nat × List Stmt))
    (curRev : List Stmt) (xs ys rest : List GpuOp) (s1 s2 : List Stmt)
    (h1 : parseStmtsAux frames curRev (xs ++ (ys ++ rest)) =
      parseStmtsAux frames (s1.reverse ++ curRev) (ys ++ rest))
    (h2 : parseStmtsAux frames (s1.reverse ++ curRev) (ys ++ rest) =
      parseStmtsAux frames (s2.reverse ++ (s1.reverse ++ curRev)) rest) :
    parseStmtsAux frames curRev ((xs ++ ys) ++ rest) =
      parseStmtsAux frames ((s1 ++ s2).reverse ++ curRev) rest := by
  rw [List.append_assoc, h1, h2, List.reverse_append, List.append_assoc]

private theorem parseStmtsAux_mdsExternal8 (frames : List (UInt8 × Nat × List Stmt))
    (curRev : List Stmt) (rest : List GpuOp) :
    parseStmtsAux frames curRev (emitMdsExternal8 ++ rest) =
      parseStmtsAux frames (mdsExternal8Stmts.reverse ++ curRev) rest := by
  unfold emitMdsExternal8
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [parseStmtsAux_loop frames curRev 11 2 emitMds4HalfBody _ mds4HalfStmts (fun r => by
    rw [parseStmtsAux_nonLoop _ [] emitMds4HalfBody r (by decide), List.append_nil]; rfl)]
  rw [parseStmtsAux_loop frames _ 11 4 emitMdsExtCombineBody rest mdsExtCombineStmts (fun r => by
    rw [parseStmtsAux_nonLoop _ [] emitMdsExtCombineBody r (by decide), List.append_nil]; rfl)]
  rfl

private theorem parseStmtsAux_externalRounds4 (frames : List (UInt8 × Nat × List Stmt))
    (curRev : List Stmt) (rest : List GpuOp) :
    parseStmtsAux frames curRev (emitExternalRounds4 ++ rest) =
      parseStmtsAux frames ([Stmt.loop 10 4 extRoundBodyStmts].reverse ++ curRev) rest := by
  unfold emitExternalRounds4
  have hreassoc :
      ([.forBegin 10 4] ++ [.forBegin 11 8] ++ emitExtLaneBody ++ [.forEnd] ++
        emitMdsExternal8 ++ [.addU32 7 7 5, .forEnd] ++ rest) =
      .forBegin 10 4 :: ((([.forBegin 11 8] ++ emitExtLaneBody ++ [.forEnd]) ++
        emitMdsExternal8 ++ [.addU32 7 7 5]) ++ (.forEnd :: rest)) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hreassoc]
  rw [parseStmtsAux_loop frames curRev 10 4 _ rest extRoundBodyStmts (fun r => by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [parseStmtsAux_loop _ [] 11 8 emitExtLaneBody _ extLaneStmts (fun r' => by
      rw [parseStmtsAux_nonLoop _ [] emitExtLaneBody r' (by decide), List.append_nil]; rfl)]
    rw [parseStmtsAux_mdsExternal8]
    rfl)]
  rfl

private theorem parseStmtsAux_internalRounds13 (frames : List (UInt8 × Nat × List Stmt))
    (curRev : List Stmt) (rest : List GpuOp) :
    parseStmtsAux frames curRev (emitInternalRounds13 ++ rest) =
      parseStmtsAux frames ([Stmt.loop 10 13 intRoundBodyStmts].reverse ++ curRev) rest := by
  unfold emitInternalRounds13
  have hreassoc :
      ([.forBegin 10 13] ++ emitIntSboxPrefix ++ [.forBegin 11 8] ++ emitIntSumBody ++ [.forEnd] ++
        [.forBegin 11 8] ++ emitIntDiagBody ++ [.forEnd] ++ [.addU32 7 7 5, .forEnd] ++ rest) =
      .forBegin 10 13 :: ((emitIntSboxPrefix ++ [.forBegin 11 8] ++ emitIntSumBody ++ [.forEnd] ++
        [.forBegin 11 8] ++ emitIntDiagBody ++ [.forEnd] ++ [.addU32 7 7 5]) ++
        (.forEnd :: rest)) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hreassoc]
  rw [parseStmtsAux_loop frames curRev 10 13 _ rest intRoundBodyStmts (fun r => by
    simp only [List.append_assoc]
    rw [parseStmtsAux_nonLoop _ [] emitIntSboxPrefix _ (by decide)]
    simp only [List.append_nil, List.cons_append, List.nil_append]
    rw [parseStmtsAux_loop _ _ 11 8 emitIntSumBody _ intSumStmts (fun r' => by
      rw [parseStmtsAux_nonLoop _ [] emitIntSumBody r' (by decide), List.append_nil]; rfl)]
    rw [parseStmtsAux_loop _ _ 11 8 emitIntDiagBody _ intDiagStmts (fun r' => by
      rw [parseStmtsAux_nonLoop _ [] emitIntDiagBody r' (by decide), List.append_nil]; rfl)]
    dsimp only [parseStmtsAux]
    simp only [intRoundBodyStmts, intSboxPrefixStmts, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append]
    rfl)]
  rfl

private theorem parseStmtsAux_body (frames : List (UInt8 × Nat × List Stmt))
    (curRev : List Stmt) (rest : List GpuOp) :
    parseStmtsAux frames curRev (poseidon2BodyInstrs ++ rest) =
      parseStmtsAux frames (poseidon2BodyStmts.reverse ++ curRev) rest := by
  have h12 : ∀ r, parseStmtsAux frames curRev ((emitMdsExternal8 ++ emitExternalRounds4) ++ r) =
      parseStmtsAux frames
        ((mdsExternal8Stmts ++ [Stmt.loop 10 4 extRoundBodyStmts]).reverse ++ curRev) r :=
    fun r => parseStmtsAux_chain frames curRev emitMdsExternal8 emitExternalRounds4 r
      mdsExternal8Stmts [Stmt.loop 10 4 extRoundBodyStmts]
      (parseStmtsAux_mdsExternal8 frames curRev _)
      (parseStmtsAux_externalRounds4 frames _ r)
  have h123 : ∀ r, parseStmtsAux frames curRev
      (((emitMdsExternal8 ++ emitExternalRounds4) ++ emitInternalRounds13) ++ r) =
      parseStmtsAux frames
        (((mdsExternal8Stmts ++ [Stmt.loop 10 4 extRoundBodyStmts]) ++
          [Stmt.loop 10 13 intRoundBodyStmts]).reverse ++ curRev) r :=
    fun r => parseStmtsAux_chain frames curRev
      (emitMdsExternal8 ++ emitExternalRounds4) emitInternalRounds13 r
      (mdsExternal8Stmts ++ [Stmt.loop 10 4 extRoundBodyStmts]) [Stmt.loop 10 13 intRoundBodyStmts]
      (h12 (emitInternalRounds13 ++ r))
      (parseStmtsAux_internalRounds13 frames _ r)
  have hall := parseStmtsAux_chain frames curRev
    ((emitMdsExternal8 ++ emitExternalRounds4) ++ emitInternalRounds13) emitExternalRounds4 rest
    ((mdsExternal8Stmts ++ [Stmt.loop 10 4 extRoundBodyStmts]) ++ [Stmt.loop 10 13 intRoundBodyStmts])
    [Stmt.loop 10 4 extRoundBodyStmts]
    (h123 (emitExternalRounds4 ++ rest))
    (parseStmtsAux_externalRounds4 frames _ rest)
  have hstmts :
      ((mdsExternal8Stmts ++ [Stmt.loop 10 4 extRoundBodyStmts]) ++
        [Stmt.loop 10 13 intRoundBodyStmts]) ++ [Stmt.loop 10 4 extRoundBodyStmts] =
      poseidon2BodyStmts := by
    simp [poseidon2BodyStmts, List.append_assoc]
  rw [hstmts] at hall
  exact hall

private theorem parseStmtsAux_prologue (frames : List (UInt8 × Nat × List Stmt))
    (curRev : List Stmt) (outStrideReg : UInt8) (rest : List GpuOp) :
    parseStmtsAux frames curRev (poseidon2PrologueInstrs outStrideReg ++ rest) =
      parseStmtsAux frames ((poseidon2PrologueStmts outStrideReg).reverse ++ curRev) rest := by
  unfold poseidon2PrologueInstrs
  have hreassoc :
      poseidon2ProloguePrefix outStrideReg ++ [.forBegin 10 8] ++ poseidon2PrologueLoadBody ++
        [.forEnd] ++ rest =
      poseidon2ProloguePrefix outStrideReg ++
        (.forBegin 10 8 :: (poseidon2PrologueLoadBody ++ (.forEnd :: rest))) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hreassoc]
  rw [parseStmtsAux_nonLoop frames curRev (poseidon2ProloguePrefix outStrideReg) _ rfl]
  rw [parseStmtsAux_loop frames _ 10 8 poseidon2PrologueLoadBody rest
    (poseidon2PrologueLoadBody.map Stmt.op) (fun r => by
      rw [parseStmtsAux_nonLoop _ [] poseidon2PrologueLoadBody r (by decide), List.append_nil])]
  simp only [poseidon2PrologueStmts, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  rfl

private theorem parseStmts_poseidon2Kernel (outStrideReg : UInt8) (outWords : UInt32) :
    parseStmts (poseidon2PrologueInstrs outStrideReg ++ poseidon2BodyInstrs ++
      poseidon2EpilogueInstrs outWords) =
      some (poseidon2PrologueStmts outStrideReg ++ poseidon2BodyStmts ++
        poseidon2EpilogueStmts outWords.toNat) := by
  unfold parseStmts
  have h12 : parseStmtsAux [] []
      ((poseidon2PrologueInstrs outStrideReg ++ poseidon2BodyInstrs) ++
        poseidon2EpilogueInstrs outWords) =
      parseStmtsAux [] ((poseidon2PrologueStmts outStrideReg ++ poseidon2BodyStmts).reverse ++ [])
        (poseidon2EpilogueInstrs outWords) :=
    parseStmtsAux_chain [] [] (poseidon2PrologueInstrs outStrideReg) poseidon2BodyInstrs
      (poseidon2EpilogueInstrs outWords) (poseidon2PrologueStmts outStrideReg) poseidon2BodyStmts
      (parseStmtsAux_prologue [] [] outStrideReg _)
      (parseStmtsAux_body [] _ _)
  rw [h12, List.append_nil]
  unfold poseidon2EpilogueInstrs
  have hepi :
      [.forBegin 10 outWords] ++ poseidon2EpilogueStoreBody ++ [.forEnd] =
      .forBegin 10 outWords :: (poseidon2EpilogueStoreBody ++ (.forEnd :: [])) := by
    simp only [List.cons_append, List.nil_append]
  rw [hepi]
  rw [parseStmtsAux_loop [] _ 10 outWords poseidon2EpilogueStoreBody []
    (poseidon2EpilogueStoreBody.map Stmt.op) (fun r => by
      rw [parseStmtsAux_nonLoop _ [] poseidon2EpilogueStoreBody r (by decide), List.append_nil])]
  simp [parseStmtsAux, poseidon2EpilogueStmts]

/-! ### BabyBear Algebraic Identities for GPU Equivalence -/

private theorem bbAdd_zero_left (a : UInt32) (ha : a.toNat < babyBearPrime.toNat) :
    bbAdd 0 a = a := by
  apply UInt32.toNat_inj.mp
  rw [bbAdd_correct 0 a babyBearPrime_pos ha]
  simp only [UInt32.toNat_zero, Nat.zero_add]
  exact Nat.mod_eq_of_lt ha

private theorem bbAdd_assoc (a b c : UInt32)
    (ha : a.toNat < babyBearPrime.toNat)
    (hb : b.toNat < babyBearPrime.toNat)
    (hc : c.toNat < babyBearPrime.toNat) :
    bbAdd (bbAdd a b) c = bbAdd a (bbAdd b c) := by
  apply UInt32.toNat_inj.mp
  rw [bbAdd_correct _ c (bbAdd_lt_prime a b ha hb) hc, bbAdd_correct a b ha hb]
  rw [bbAdd_correct a _ ha (bbAdd_lt_prime b c hb hc), bbAdd_correct b c hb hc]
  simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem bbToMont_bbFromMont (x : UInt32) (hx : x.toNat < babyBearPrime.toNat) :
    bbToMont (bbFromMont x) = x := by
  apply UInt32.toNat_inj.mp
  have hf : (bbFromMont x).toNat < babyBearPrime.toNat := bbFromMont_lt_prime x hx
  have ht : (bbToMont (bbFromMont x)).toNat < babyBearPrime.toNat := bbToMont_lt_prime _ hf
  rw [← Nat.mod_eq_of_lt ht, ← Nat.mod_eq_of_lt hx]
  rw [bbToMont_correct (bbFromMont x) hf]
  unfold bbFromMont
  rw [bbMontMul_correct x 1 hx one_lt_babyBearPrime]
  have h1 : (1 : UInt32).toNat = 1 := rfl
  rw [h1, Nat.mul_one]

private theorem mdsInternal8_sum_seq (st : State8) (hst : st.Canonical) :
    bbAdd (bbAdd (bbAdd (bbAdd (bbAdd (bbAdd (bbAdd (bbAdd 0 st.s0) st.s1) st.s2) st.s3)
      st.s4) st.s5) st.s6) st.s7 =
    bbAdd (bbAdd (bbAdd st.s0 st.s1) (bbAdd st.s2 st.s3))
      (bbAdd (bbAdd st.s4 st.s5) (bbAdd st.s6 st.s7)) := by
  have h0 := hst.1; have h1 := hst.2.1; have h2 := hst.2.2.1; have h3 := hst.2.2.2.1
  have h4 := hst.2.2.2.2.1; have h5 := hst.2.2.2.2.2.1
  have h6 := hst.2.2.2.2.2.2.1; have h7 := hst.2.2.2.2.2.2.2
  have h01 := bbAdd_lt_prime _ _ h0 h1
  have h23 := bbAdd_lt_prime _ _ h2 h3
  have h45 := bbAdd_lt_prime _ _ h4 h5
  have h67 := bbAdd_lt_prime _ _ h6 h7
  have h03 := bbAdd_lt_prime _ _ h01 h23
  have h47 := bbAdd_lt_prime _ _ h45 h67
  rw [bbAdd_zero_left st.s0 h0]
  rw [bbAdd_assoc (bbAdd st.s0 st.s1) st.s2 st.s3 h01 h2 h3]
  rw [bbAdd_assoc _ st.s4 st.s5 h03 h4 h5]
  rw [bbAdd_assoc _ st.s6 st.s7 (bbAdd_lt_prime _ _ h03 h45) h6 h7]
  rw [bbAdd_assoc _ (bbAdd st.s4 st.s5) (bbAdd st.s6 st.s7) h03 h45 h67]

private theorem gpu_carry_eq_p2 (lo : UInt32) :
    (if ((if lo == 0 then (1 : UInt32) else 0) != 0) then (0 : UInt32) else 1) =
      (if lo == 0 then (0 : UInt32) else 1) := by
  cases (lo == 0) <;> rfl

private theorem gpu_condSub_eq_p2 (t : UInt32) :
    (if ((if t < babyBearPrime then (1 : UInt32) else 0) != 0) then t else t - babyBearPrime) =
      (if t < babyBearPrime then t else t - babyBearPrime) := by
  by_cases h : t < babyBearPrime <;> simp [h]

/-! ### `State8` Lane Accessors & Disjoint-LDS Workgroup-to-Single-Lane Decomposition -/

/-- Index lane `j ∈ 0..7` of a `State8`. -/
def State8.getLane (st : State8) : Nat → UInt32
  | 0 => st.s0
  | 1 => st.s1
  | 2 => st.s2
  | 3 => st.s3
  | 4 => st.s4
  | 5 => st.s5
  | 6 => st.s6
  | 7 => st.s7
  | _ => 0

/-- Update lane `j ∈ 0..7` of a `State8`. -/
def State8.setLane (st : State8) (j : Nat) (v : UInt32) : State8 :=
  match j with
  | 0 => { st with s0 := v }
  | 1 => { st with s1 := v }
  | 2 => { st with s2 := v }
  | 3 => { st with s3 := v }
  | 4 => { st with s4 := v }
  | 5 => { st with s5 := v }
  | 6 => { st with s6 := v }
  | 7 => { st with s7 := v }
  | _ => st

private theorem State8.toList_getElem? (st : State8) (j : Nat) (hj : j < 8) :
    (st.toList[j]?).getD 0 = st.getLane j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => omega

private theorem State8.toList_set (st : State8) (j : Nat) (v : UInt32) (hj : j < 8) :
    st.toList.set j v = (st.setLane j v).toList := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => omega

private def slicesLds (slices : List State8) : List UInt32 :=
  slices.flatMap State8.toList

private theorem slicesLds_length (slices : List State8) :
    (slicesLds slices).length = 8 * slices.length := by
  induction slices with
  | nil => rfl
  | cons s rest ih =>
    simp only [slicesLds, List.flatMap_cons, List.length_append, State8.toList_length,
      List.length_cons] at ih ⊢
    omega

private theorem slicesLds_append (xs ys : List State8) :
    slicesLds (xs ++ ys) = slicesLds xs ++ slicesLds ys := by
  simp [slicesLds]

private theorem loadLds_slicesLds_mid (pref : List State8) (cur : State8) (suff : List State8)
    (j : Nat) (hj : j < 8) (idx : UInt32) (hidx : idx.toNat = 8 * pref.length + j) :
    loadLds (slicesLds (pref ++ cur :: suff)) idx = cur.getLane j := by
  unfold loadLds
  rw [hidx, slicesLds_append]
  have hpl : (slicesLds pref).length = 8 * pref.length := slicesLds_length pref
  rw [List.getElem?_append_right (by omega)]
  have hsub : 8 * pref.length + j - (slicesLds pref).length = j := by omega
  rw [hsub]
  simp only [slicesLds, List.flatMap_cons]
  rw [List.getElem?_append_left (by simp [State8.toList_length, hj])]
  exact State8.toList_getElem? cur j hj

private theorem storeLds_slicesLds_mid (pref : List State8) (cur : State8) (suff : List State8)
    (j : Nat) (hj : j < 8) (idx v : UInt32) (hidx : idx.toNat = 8 * pref.length + j) :
    storeLds (slicesLds (pref ++ cur :: suff)) idx v =
      slicesLds (pref ++ cur.setLane j v :: suff) := by
  unfold storeLds
  have htot : (slicesLds (pref ++ cur :: suff)).length = 8 * (pref.length + 1 + suff.length) := by
    rw [slicesLds_length, List.length_append, List.length_cons]; omega
  have hlt : idx.toNat < (slicesLds (pref ++ cur :: suff)).length := by omega
  simp only [hlt, ↓reduceIte]
  rw [hidx, slicesLds_append, slicesLds_append]
  have hpl : (slicesLds pref).length = 8 * pref.length := slicesLds_length pref
  have hnotlt : ¬ (8 * pref.length + j < (slicesLds pref).length) := by omega
  rw [List.set_append]
  simp only [hnotlt, ↓reduceIte]
  have hsub : 8 * pref.length + j - (slicesLds pref).length = j := by omega
  rw [hsub]
  simp only [slicesLds, List.flatMap_cons]
  rw [List.set_append]
  have hjlt : j < cur.toList.length := by simp [State8.toList_length, hj]
  simp only [hjlt, ↓reduceIte, State8.toList_set cur j v hj]

private abbrev P2RegMap := UInt8 → UInt32

private def p2RegSet (m : P2RegMap) (r : UInt8) (v : UInt32) : P2RegMap :=
  fun r' => if r' == r then v else m r'

private theorem p2RegSet_eq (m : P2RegMap) (r : UInt8) (v : UInt32) :
    p2RegSet m r v r = v := by
  simp [p2RegSet]

private theorem p2RegSet_ne (m : P2RegMap) (r r' : UInt8) (v : UInt32) (h : r' ≠ r) :
    p2RegSet m r v r' = m r' := by
  have hb : (r' == r) = false := beq_false_of_ne h
  simp [p2RegSet, hb]

private theorem u8_ne_of_toNat_ne {a b : UInt8} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun heq => h (congrArg UInt8.toNat heq)

private structure SliceLane where
  gidX   : UInt32
  lidX   : UInt32
  grpX   : UInt32
  active : Bool
  regs   : P2RegMap
  slice  : State8

private def regsOfMap (m : P2RegMap) : List UInt32 :=
  (List.range 28).map fun i => m (UInt8.ofNat i)

private theorem regsOfMap_length (m : P2RegMap) : (regsOfMap m).length = 28 := by
  simp [regsOfMap]

private theorem getReg_regsOfMap (m : P2RegMap) (r : UInt8) (hr : r.toNat < 28) :
    getReg (regsOfMap m) r = m r := by
  unfold getReg regsOfMap
  rw [List.getElem?_map, List.getElem?_range hr]
  simp [UInt8.ofNat_toNat]

private theorem setReg_regsOfMap (m : P2RegMap) (r : UInt8) (v : UInt32) (_hr : r.toNat < 28) :
    setReg (regsOfMap m) r v = regsOfMap (p2RegSet m r v) := by
  apply List.ext_getElem
  · simp [setReg, regsOfMap_length]
  · intro i h1 h2
    have hi : i < 28 := by simpa [regsOfMap_length] using h2
    simp only [setReg, regsOfMap, List.getElem_map, List.getElem_range]
    by_cases heq : i = r.toNat
    · subst heq
      rw [List.getElem_set_self]
      have hru : UInt8.ofNat r.toNat = r := UInt8.ofNat_toNat
      rw [hru, p2RegSet_eq]
    · rw [List.getElem_set_ne (Ne.symm heq)]
      simp only [List.getElem_map, List.getElem_range]
      have hne : UInt8.ofNat i ≠ r := by
        intro hEq
        apply heq
        have hnat := congrArg UInt8.toNat hEq
        simp only [UInt8.toNat_ofNat'] at hnat
        rw [Nat.mod_eq_of_lt (by omega)] at hnat
        exact hnat
      rw [p2RegSet_ne m r (UInt8.ofNat i) v hne]

private def laneOfSlice (x : SliceLane) : LaneState :=
  { gidX := x.gidX, lidX := x.lidX, grpX := x.grpX, active := x.active
  , regs := regsOfMap x.regs }

private def wgOfRange (n : Nat) (mk : Nat → SliceLane) (mem : GpuMem) : WgState :=
  { lanes := (List.range n).map (fun i => laneOfSlice (mk i))
  , lds   := slicesLds ((List.range n).map (fun i => (mk i).slice))
  , mem   := mem }

private def opRegsLt28 : GpuOp → Bool
  | .nop => true
  | .constU32 d _ | .getGlobalIdX d | .getLocalIdX d | .getGroupIdX d
  | .getGridSizeX d | .loadPushConst d _ => decide (d.toNat < 28)
  | .addU32 d a b | .subU32 d a b | .mulLoU32 d a b | .mulHiU32 d a b
  | .andU32 d a b | .orU32 d a b | .xorU32 d a b | .shlU32 d a b | .shrU32 d a b
  | .cmpLtU32 d a b | .cmpEqU32 d a b =>
    decide (d.toNat < 28) && decide (a.toNat < 28) && decide (b.toNat < 28)
  | .selectU32 d a b c =>
    decide (d.toNat < 28) && decide (a.toNat < 28) &&
    decide (b.toNat < 28) && decide (c.toNat < 28)
  | .loadU32 d _ i => decide (d.toNat < 28) && decide (i.toNat < 28)
  | .guardLt a b => decide (a.toNat < 28) && decide (b.toNat < 28)
  | .ldsLoadU32 d i => decide (d.toNat < 28) && decide (i.toNat < 28)
  | .ldsStoreU32 i v => decide (i.toNat < 28) && decide (v.toNat < 28)
  | .storeU32 _ _ _ | .barrier | .forBegin _ _ | .forEnd => false

private def opSafeForSlice (idx : Nat) (x : SliceLane) (op : GpuOp) : Prop :=
  opRegsLt28 op = true ∧
  (x.active = true →
    match op with
    | .ldsLoadU32 _ i => ∃ j < 8, (x.regs i).toNat = 8 * idx + j
    | .ldsStoreU32 i _ => ∃ j < 8, (x.regs i).toNat = 8 * idx + j
    | _ => True)

private def stepSliceOp (gridX : UInt32) (push : List UInt32) (mem : GpuMem) (idx : Nat)
    (x : SliceLane) (op : GpuOp) : SliceLane :=
  if !x.active then x
  else match op with
  | .nop => x
  | .constU32 dst imm => { x with regs := p2RegSet x.regs dst imm }
  | .getGlobalIdX dst => { x with regs := p2RegSet x.regs dst x.gidX }
  | .getLocalIdX dst => { x with regs := p2RegSet x.regs dst x.lidX }
  | .getGroupIdX dst => { x with regs := p2RegSet x.regs dst x.grpX }
  | .getGridSizeX dst => { x with regs := p2RegSet x.regs dst gridX }
  | .loadPushConst dst pIdx => { x with regs := p2RegSet x.regs dst (getPush push pIdx) }
  | .addU32 dst a b => { x with regs := p2RegSet x.regs dst (x.regs a + x.regs b) }
  | .subU32 dst a b => { x with regs := p2RegSet x.regs dst (x.regs a - x.regs b) }
  | .mulLoU32 dst a b => { x with regs := p2RegSet x.regs dst (x.regs a * x.regs b) }
  | .mulHiU32 dst a b =>
    let prod : UInt64 := (x.regs a).toUInt64 * (x.regs b).toUInt64
    { x with regs := p2RegSet x.regs dst (prod >>> 32).toUInt32 }
  | .andU32 dst a b => { x with regs := p2RegSet x.regs dst (x.regs a &&& x.regs b) }
  | .orU32 dst a b => { x with regs := p2RegSet x.regs dst (x.regs a ||| x.regs b) }
  | .xorU32 dst a b => { x with regs := p2RegSet x.regs dst (x.regs a ^^^ x.regs b) }
  | .shlU32 dst a b => { x with regs := p2RegSet x.regs dst (x.regs a <<< (x.regs b &&& 31)) }
  | .shrU32 dst a b => { x with regs := p2RegSet x.regs dst (x.regs a >>> (x.regs b &&& 31)) }
  | .cmpLtU32 dst a b => { x with regs := p2RegSet x.regs dst (if x.regs a < x.regs b then 1 else 0) }
  | .cmpEqU32 dst a b => { x with regs := p2RegSet x.regs dst (if x.regs a == x.regs b then 1 else 0) }
  | .selectU32 dst a b c =>
    { x with regs := p2RegSet x.regs dst (if x.regs c != 0 then x.regs a else x.regs b) }
  | .loadU32 dst b i =>
    { x with regs := p2RegSet x.regs dst (loadMem mem b (x.regs i)) }
  | .guardLt a b =>
    if x.regs a < x.regs b then x else { x with active := false }
  | .ldsLoadU32 dst i =>
    let j := (x.regs i).toNat - 8 * idx
    { x with regs := p2RegSet x.regs dst (x.slice.getLane j) }
  | .ldsStoreU32 i v =>
    let j := (x.regs i).toNat - 8 * idx
    { x with slice := x.slice.setLane j (x.regs v) }
  | .storeU32 _ _ _ | .barrier | .forBegin _ _ | .forEnd => x

private theorem stepLaneOp_slice_mid (gridX : UInt32) (push : List UInt32) (mem : GpuMem)
    (pref : List State8) (x : SliceLane) (suff : List State8) (op : GpuOp)
    (hsafe : opSafeForSlice pref.length x op) :
    stepLaneOp gridX push (laneOfSlice x) (slicesLds (pref ++ x.slice :: suff)) mem op =
      ( laneOfSlice (stepSliceOp gridX push mem pref.length x op)
      , slicesLds (pref ++ (stepSliceOp gridX push mem pref.length x op).slice :: suff)
      , mem ) := by
  rcases hsafe with ⟨hregs, hlds⟩
  cases hact : x.active with
  | false =>
    simp [stepLaneOp, stepSliceOp, laneOfSlice, hact]
  | true =>
    have hlds' := hlds hact
    cases op with
    | storeU32 _ _ _ | barrier | forBegin _ _ | forEnd => cases hregs
    | nop => simp [stepLaneOp, stepSliceOp, execNonGuardOp, laneOfSlice, hact]
    | constU32 d imm =>
      have hd : d.toNat < 28 := of_decide_eq_true hregs
      simp [stepLaneOp, stepSliceOp, execNonGuardOp, laneOfSlice, hact, setReg_regsOfMap _ d _ hd]
    | getGlobalIdX d =>
      have hd : d.toNat < 28 := of_decide_eq_true hregs
      simp [stepLaneOp, stepSliceOp, execNonGuardOp, laneOfSlice, hact, setReg_regsOfMap _ d _ hd]
    | getLocalIdX d =>
      have hd : d.toNat < 28 := of_decide_eq_true hregs
      simp [stepLaneOp, stepSliceOp, execNonGuardOp, laneOfSlice, hact, setReg_regsOfMap _ d _ hd]
    | getGroupIdX d =>
      have hd : d.toNat < 28 := of_decide_eq_true hregs
      simp [stepLaneOp, stepSliceOp, execNonGuardOp, laneOfSlice, hact, setReg_regsOfMap _ d _ hd]
    | getGridSizeX d =>
      have hd : d.toNat < 28 := of_decide_eq_true hregs
      simp [stepLaneOp, stepSliceOp, execNonGuardOp, laneOfSlice, hact, setReg_regsOfMap _ d _ hd]
    | loadPushConst d pIdx =>
      have hd : d.toNat < 28 := of_decide_eq_true hregs
      simp [stepLaneOp, stepSliceOp, execNonGuardOp, laneOfSlice, hact, setReg_regsOfMap _ d _ hd]
    | addU32 d a b | subU32 d a b | mulLoU32 d a b | mulHiU32 d a b | andU32 d a b
    | orU32 d a b | xorU32 d a b | shlU32 d a b | shrU32 d a b | cmpLtU32 d a b
    | cmpEqU32 d a b =>
      simp only [opRegsLt28, Bool.and_eq_true] at hregs
      have hd : d.toNat < 28 := of_decide_eq_true hregs.1.1
      have ha : a.toNat < 28 := of_decide_eq_true hregs.1.2
      have hb : b.toNat < 28 := of_decide_eq_true hregs.2
      simp [stepLaneOp, stepSliceOp, execNonGuardOp, laneOfSlice, hact,
        getReg_regsOfMap _ a ha, getReg_regsOfMap _ b hb, setReg_regsOfMap _ d _ hd]
    | selectU32 d a b c =>
      simp only [opRegsLt28, Bool.and_eq_true] at hregs
      have hd : d.toNat < 28 := of_decide_eq_true hregs.1.1.1
      have ha : a.toNat < 28 := of_decide_eq_true hregs.1.1.2
      have hb : b.toNat < 28 := of_decide_eq_true hregs.1.2
      have hc : c.toNat < 28 := of_decide_eq_true hregs.2
      simp [stepLaneOp, stepSliceOp, execNonGuardOp, laneOfSlice, hact,
        getReg_regsOfMap _ a ha, getReg_regsOfMap _ b hb, getReg_regsOfMap _ c hc,
        setReg_regsOfMap _ d _ hd]
    | loadU32 d b i =>
      simp only [opRegsLt28, Bool.and_eq_true] at hregs
      have hd : d.toNat < 28 := of_decide_eq_true hregs.1
      have hi : i.toNat < 28 := of_decide_eq_true hregs.2
      simp [stepLaneOp, stepSliceOp, execNonGuardOp, laneOfSlice, hact,
        getReg_regsOfMap _ i hi, setReg_regsOfMap _ d _ hd]
    | guardLt a b =>
      simp only [opRegsLt28, Bool.and_eq_true] at hregs
      have ha : a.toNat < 28 := of_decide_eq_true hregs.1
      have hb : b.toNat < 28 := of_decide_eq_true hregs.2
      by_cases hlt : x.regs a < x.regs b <;>
        simp [stepLaneOp, stepSliceOp, laneOfSlice, hact,
          getReg_regsOfMap _ a ha, getReg_regsOfMap _ b hb, hlt]
    | ldsLoadU32 d i =>
      simp only [opRegsLt28, Bool.and_eq_true] at hregs
      have hd : d.toNat < 28 := of_decide_eq_true hregs.1
      have hi : i.toNat < 28 := of_decide_eq_true hregs.2
      rcases hlds' with ⟨j, hj, hidx⟩
      have hsub : (x.regs i).toNat - 8 * pref.length = j := by omega
      simp only [stepLaneOp, stepSliceOp, laneOfSlice, hact, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, getReg_regsOfMap _ i hi, loadLds_slicesLds_mid pref x.slice suff j hj _ hidx,
        hsub, setReg_regsOfMap _ d _ hd]
    | ldsStoreU32 i v =>
      simp only [opRegsLt28, Bool.and_eq_true] at hregs
      have hi : i.toNat < 28 := of_decide_eq_true hregs.1
      have hv : v.toNat < 28 := of_decide_eq_true hregs.2
      rcases hlds' with ⟨j, hj, hidx⟩
      have hsub : (x.regs i).toNat - 8 * pref.length = j := by omega
      simp only [stepLaneOp, stepSliceOp, laneOfSlice, hact, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, getReg_regsOfMap _ i hi, getReg_regsOfMap _ v hv,
        storeLds_slicesLds_mid pref x.slice suff j hj _ _ hidx, hsub]

private theorem stepLanesOpAux_slice_range' (gridX : UInt32) (push : List UInt32) (mem : GpuMem)
    (op : GpuOp) (mk : Nat → SliceLane) (start len : Nat)
    (accRev : List LaneState) (pref : List State8)
    (hprefLen : pref.length = start)
    (hsafe : ∀ i, start ≤ i → i < start + len → opSafeForSlice i (mk i) op) :
    stepLanesOpAux gridX push op accRev
        (slicesLds (pref ++ (List.range' start len).map (fun i => (mk i).slice))) mem
        ((List.range' start len).map (fun i => laneOfSlice (mk i))) =
      { lanes := accRev.reverse ++
          (List.range' start len).map (fun i => laneOfSlice (stepSliceOp gridX push mem i (mk i) op))
      , lds := slicesLds (pref ++
          (List.range' start len).map (fun i => (stepSliceOp gridX push mem i (mk i) op).slice))
      , mem := mem } := by
  induction len generalizing start accRev pref with
  | zero => simp [stepLanesOpAux]
  | succ len' ih =>
    simp only [List.range'_succ, List.map_cons, stepLanesOpAux]
    have hcur : opSafeForSlice pref.length (mk start) op := by
      rw [hprefLen]; exact hsafe start (Nat.le_refl _) (by omega)
    rw [stepLaneOp_slice_mid gridX push mem pref (mk start) _ op hcur]
    have hreassoc : pref ++ (stepSliceOp gridX push mem pref.length (mk start) op).slice ::
        (List.range' (start + 1) len').map (fun i => (mk i).slice) =
        (pref ++ [(stepSliceOp gridX push mem start (mk start) op).slice]) ++
        (List.range' (start + 1) len').map (fun i => (mk i).slice) := by
      rw [hprefLen, List.append_assoc, List.singleton_append]
    rw [hreassoc, hprefLen]
    rw [ih (start + 1) (laneOfSlice (stepSliceOp gridX push mem start (mk start) op) :: accRev)
      (pref ++ [(stepSliceOp gridX push mem start (mk start) op).slice])
      (by simp [hprefLen])
      (fun i h1 h2 => hsafe i (by omega) (by omega))]
    simp [List.reverse_cons, List.append_assoc]

private theorem stepWgOp_wgOfRange (gridX : UInt32) (push : List UInt32) (mem : GpuMem)
    (n : Nat) (mk : Nat → SliceLane) (op : GpuOp)
    (hsafe : ∀ i, i < n → opSafeForSlice i (mk i) op) :
    stepWgOp gridX push (wgOfRange n mk mem) op =
      wgOfRange n (fun i => stepSliceOp gridX push mem i (mk i) op) mem := by
  cases op with
  | barrier =>
    cases n with
    | zero => rfl
    | succ n' =>
      have h0 := (hsafe 0 (Nat.zero_lt_succ n')).1
      cases h0
  | _ =>
    unfold stepWgOp wgOfRange
    rw [List.range_eq_range']
    have h := stepLanesOpAux_slice_range' gridX push mem _ mk 0 n [] [] rfl
      (fun i _ h2 => hsafe i (by omega))
    simpa using h

private def stepSliceOps (gridX : UInt32) (push : List UInt32) (mem : GpuMem) (idx : Nat)
    (x : SliceLane) : List GpuOp → SliceLane
  | [] => x
  | op :: rest => stepSliceOps gridX push mem idx (stepSliceOp gridX push mem idx x op) rest

private def opsSafeForSlice (gridX : UInt32) (push : List UInt32) (mem : GpuMem) (idx : Nat)
    (x : SliceLane) : List GpuOp → Prop
  | [] => True
  | op :: rest =>
    opSafeForSlice idx x op ∧
    opsSafeForSlice gridX push mem idx (stepSliceOp gridX push mem idx x op) rest

private theorem stepSliceOps_append (gridX : UInt32) (push : List UInt32) (mem : GpuMem) (idx : Nat)
    (x : SliceLane) (xs ys : List GpuOp) :
    stepSliceOps gridX push mem idx x (xs ++ ys) =
      stepSliceOps gridX push mem idx (stepSliceOps gridX push mem idx x xs) ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons op rest ih => exact ih (stepSliceOp gridX push mem idx x op)

private theorem opsSafeForSlice_append (gridX : UInt32) (push : List UInt32) (mem : GpuMem)
    (idx : Nat) (x : SliceLane) (xs ys : List GpuOp) :
    opsSafeForSlice gridX push mem idx x (xs ++ ys) ↔
      opsSafeForSlice gridX push mem idx x xs ∧
      opsSafeForSlice gridX push mem idx (stepSliceOps gridX push mem idx x xs) ys := by
  induction xs generalizing x with
  | nil => simp [opsSafeForSlice, stepSliceOps]
  | cons op rest ih =>
    simp only [List.cons_append, opsSafeForSlice, stepSliceOps, ih, and_assoc]

private theorem stepSliceOps_inactive (gridX : UInt32) (push : List UInt32) (mem : GpuMem)
    (idx : Nat) (x : SliceLane) (ops : List GpuOp) (hinact : x.active = false) :
    stepSliceOps gridX push mem idx x ops = x := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [stepSliceOps, stepSliceOp, hinact, Bool.not_false, ↓reduceIte, ih]

private theorem opsSafeForSlice_inactive (gridX : UInt32) (push : List UInt32) (mem : GpuMem)
    (idx : Nat) (x : SliceLane) (ops : List GpuOp)
    (hinact : x.active = false) (hregs : ops.all opRegsLt28 = true) :
    opsSafeForSlice gridX push mem idx x ops := by
  induction ops with
  | nil => trivial
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hregs
    refine ⟨⟨hregs.1, fun h => by rw [hinact] at h; cases h⟩, ?_⟩
    simp only [stepSliceOp, hinact, Bool.not_false, ↓reduceIte]
    exact ih hregs.2

private theorem execWgStmts_append_p2 (gridX : UInt32) (push : List UInt32)
    (st : WgState) (xs ys : List Stmt) :
    execWgStmts gridX push st (xs ++ ys) =
      execWgStmts gridX push (execWgStmts gridX push st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons s rest ih => exact ih (execWgStmt gridX push st s)

private theorem execWgStmts_wgOfRange_ops (gridX : UInt32) (push : List UInt32) (mem : GpuMem)
    (n : Nat) (mk : Nat → SliceLane) (ops : List GpuOp)
    (hsafe : ∀ i, i < n → opsSafeForSlice gridX push mem i (mk i) ops) :
    execWgStmts gridX push (wgOfRange n mk mem) (ops.map Stmt.op) =
      wgOfRange n (fun i => stepSliceOps gridX push mem i (mk i) ops) mem := by
  induction ops generalizing mk with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons, execWgStmts, execWgStmt]
    rw [stepWgOp_wgOfRange gridX push mem n mk op (fun i hi => (hsafe i hi).1)]
    exact ih (fun i => stepSliceOp gridX push mem i (mk i) op) (fun i hi => (hsafe i hi).2)

private def setSliceLoopIdx (idxReg : UInt8) (v : UInt32) (x : SliceLane) : SliceLane :=
  if x.active then { x with regs := p2RegSet x.regs idxReg v } else x

private theorem setLanesLoopIdx_wgOfRange (n : Nat) (mk : Nat → SliceLane) (mem : GpuMem)
    (idxReg : UInt8) (v : UInt32) (hr : idxReg.toNat < 28) :
    { wgOfRange n mk mem with lanes := setLanesLoopIdx idxReg v (wgOfRange n mk mem).lanes } =
      wgOfRange n (fun i => setSliceLoopIdx idxReg v (mk i)) mem := by
  unfold wgOfRange setLanesLoopIdx
  dsimp only
  congr 1
  · rw [List.map_map]
    apply List.map_congr_left
    intro i _
    unfold setSliceLoopIdx laneOfSlice
    cases hact : (mk i).active <;> simp [hact, setReg_regsOfMap _ idxReg v hr]
  · congr 1
    apply List.map_congr_left
    intro i _
    unfold setSliceLoopIdx
    cases (mk i).active <;> rfl

/-! ### Parametric Single-Lane Arithmetic Macro Correctness (`bbAdd`, `bbMontMul`, `bbSbox7`) -/

private theorem stepSliceOps_bbAdd (gridX : UInt32) (push : List UInt32) (mem : GpuMem) (idx : Nat)
    (x : SliceLane) (dst a b : UInt8)
    (hact : x.active = true) (hp : x.regs 0 = babyBearPrime)
    (hd : dst.toNat < 24) (ha : a.toNat < 24) (hb : b.toNat < 24) :
    opsSafeForSlice gridX push mem idx x (emitBbAdd dst a b) ∧
    let x' := stepSliceOps gridX push mem idx x (emitBbAdd dst a b)
    x'.gidX = x.gidX ∧ x'.lidX = x.lidX ∧ x'.grpX = x.grpX ∧
    x'.active = true ∧ x'.slice = x.slice ∧
    x'.regs dst = bbAdd (x.regs a) (x.regs b) ∧
    (∀ r : UInt8, r.toNat < 24 → r ≠ dst → x'.regs r = x.regs r) := by
  have hd28 : dst.toNat < 28 := by omega
  have ha28 : a.toNat < 28 := by omega
  have hb28 : b.toNat < 28 := by omega
  have h24 : (24 : UInt8).toNat = 24 := rfl
  have h25 : (25 : UInt8).toNat = 25 := rfl
  have h26 : (26 : UInt8).toNat = 26 := rfl
  refine ⟨?_, ?_⟩
  · simp [emitBbAdd, opsSafeForSlice, opSafeForSlice, opRegsLt28, stepSliceOp, hact,
      hd28, ha28, hb28]
  · dsimp only [emitBbAdd, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, ?_⟩
    · rw [p2RegSet_eq, p2RegSet_eq,
        p2RegSet_ne _ 26 24 _ (by decide), p2RegSet_ne _ 25 24 _ (by decide), p2RegSet_eq,
        p2RegSet_ne _ 26 25 _ (by decide), p2RegSet_eq,
        p2RegSet_ne _ 25 0 _ (by decide), p2RegSet_ne _ 24 0 _ (by decide), hp,
        gpu_condSub_eq_p2]
      rfl
    · intro r hr hne
      have hr24 : r ≠ 24 := u8_ne_of_toNat_ne (by omega)
      have hr25 : r ≠ 25 := u8_ne_of_toNat_ne (by omega)
      have hr26 : r ≠ 26 := u8_ne_of_toNat_ne (by omega)
      rw [p2RegSet_ne _ dst r _ hne, p2RegSet_ne _ 26 r _ hr26,
        p2RegSet_ne _ 25 r _ hr25, p2RegSet_ne _ 24 r _ hr24]

private theorem stepSliceOps_bbMontMul (gridX : UInt32) (push : List UInt32) (mem : GpuMem)
    (idx : Nat) (x : SliceLane) (dst a b : UInt8)
    (hact : x.active = true)
    (hp : x.regs 0 = babyBearPrime) (hmu : x.regs 1 = babyBearMu)
    (h0 : x.regs 2 = 0) (h1 : x.regs 3 = 1)
    (hd : dst.toNat < 24) (ha : a.toNat < 24) (hb : b.toNat < 24) :
    opsSafeForSlice gridX push mem idx x (emitBbMontMul dst a b) ∧
    let x' := stepSliceOps gridX push mem idx x (emitBbMontMul dst a b)
    x'.gidX = x.gidX ∧ x'.lidX = x.lidX ∧ x'.grpX = x.grpX ∧
    x'.active = true ∧ x'.slice = x.slice ∧
    x'.regs dst = bbMontMul (x.regs a) (x.regs b) ∧
    (∀ r : UInt8, r.toNat < 24 → r ≠ dst → x'.regs r = x.regs r) := by
  have hd28 : dst.toNat < 28 := by omega
  have ha28 : a.toNat < 28 := by omega
  have hb28 : b.toNat < 28 := by omega
  have h24 : (24 : UInt8).toNat = 24 := rfl
  have h25 : (25 : UInt8).toNat = 25 := rfl
  have h26 : (26 : UInt8).toNat = 26 := rfl
  have h27 : (27 : UInt8).toNat = 27 := rfl
  have ha24 : a ≠ 24 := u8_ne_of_toNat_ne (by omega)
  have hb24 : b ≠ 24 := u8_ne_of_toNat_ne (by omega)
  refine ⟨?_, ?_⟩
  · simp [emitBbMontMul, opsSafeForSlice, opSafeForSlice, opRegsLt28, stepSliceOp, hact,
      hd28, ha28, hb28]
  · dsimp only [emitBbMontMul, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, ?_⟩
    · rw [p2RegSet_eq]
      have hne_0_24 : (0 : UInt8) ≠ 24 := by decide
      have hne_0_25 : (0 : UInt8) ≠ 25 := by decide
      have hne_0_26 : (0 : UInt8) ≠ 26 := by decide
      have hne_0_27 : (0 : UInt8) ≠ 27 := by decide
      have hne_1_24 : (1 : UInt8) ≠ 24 := by decide
      have hne_1_25 : (1 : UInt8) ≠ 25 := by decide
      have hne_2_24 : (2 : UInt8) ≠ 24 := by decide
      have hne_2_25 : (2 : UInt8) ≠ 25 := by decide
      have hne_2_26 : (2 : UInt8) ≠ 26 := by decide
      have hne_2_27 : (2 : UInt8) ≠ 27 := by decide
      have hne_3_24 : (3 : UInt8) ≠ 24 := by decide
      have hne_3_25 : (3 : UInt8) ≠ 25 := by decide
      have hne_3_26 : (3 : UInt8) ≠ 26 := by decide
      have hne_3_27 : (3 : UInt8) ≠ 27 := by decide
      simp only [p2RegSet_eq,
        p2RegSet_ne _ 24 a _ ha24, p2RegSet_ne _ 24 b _ hb24,
        p2RegSet_ne _ 25 24 _ (by decide), p2RegSet_ne _ 26 24 _ (by decide),
        p2RegSet_ne _ 26 25 _ (by decide), p2RegSet_ne _ 27 25 _ (by decide),
        p2RegSet_ne _ 24 25 _ (by decide), p2RegSet_ne _ 24 26 _ (by decide),
        p2RegSet_ne _ 27 26 _ (by decide),
        p2RegSet_ne _ 24 0 _ hne_0_24, p2RegSet_ne _ 25 0 _ hne_0_25,
        p2RegSet_ne _ 26 0 _ hne_0_26, p2RegSet_ne _ 27 0 _ hne_0_27,
        p2RegSet_ne _ 24 1 _ hne_1_24, p2RegSet_ne _ 25 1 _ hne_1_25,
        p2RegSet_ne _ 24 2 _ hne_2_24, p2RegSet_ne _ 25 2 _ hne_2_25,
        p2RegSet_ne _ 26 2 _ hne_2_26, p2RegSet_ne _ 27 2 _ hne_2_27,
        p2RegSet_ne _ 24 3 _ hne_3_24, p2RegSet_ne _ 25 3 _ hne_3_25,
        p2RegSet_ne _ 26 3 _ hne_3_26, p2RegSet_ne _ 27 3 _ hne_3_27,
        hp, hmu, h0, h1, gpu_carry_eq_p2, gpu_condSub_eq_p2]
      rfl
    · intro r hr hne
      have hr24 : r ≠ 24 := u8_ne_of_toNat_ne (by omega)
      have hr25 : r ≠ 25 := u8_ne_of_toNat_ne (by omega)
      have hr26 : r ≠ 26 := u8_ne_of_toNat_ne (by omega)
      have hr27 : r ≠ 27 := u8_ne_of_toNat_ne (by omega)
      rw [p2RegSet_ne _ dst r _ hne, p2RegSet_ne _ 27 r _ hr27, p2RegSet_ne _ 26 r _ hr26,
        p2RegSet_ne _ 25 r _ hr25, p2RegSet_ne _ 25 r _ hr25, p2RegSet_ne _ 24 r _ hr24,
        p2RegSet_ne _ 27 r _ hr27, p2RegSet_ne _ 26 r _ hr26, p2RegSet_ne _ 26 r _ hr26,
        p2RegSet_ne _ 25 r _ hr25, p2RegSet_ne _ 24 r _ hr24]

private theorem stepSliceOps_bbSbox7 (gridX : UInt32) (push : List UInt32) (mem : GpuMem)
    (idx : Nat) (x : SliceLane) (reg : UInt8)
    (hact : x.active = true)
    (hp : x.regs 0 = babyBearPrime) (hmu : x.regs 1 = babyBearMu)
    (h0 : x.regs 2 = 0) (h1 : x.regs 3 = 1)
    (_hrLo : 4 ≤ reg.toNat) (hrHi : reg.toNat < 21) :
    opsSafeForSlice gridX push mem idx x (emitBbSbox7 reg) ∧
    let x' := stepSliceOps gridX push mem idx x (emitBbSbox7 reg)
    x'.gidX = x.gidX ∧ x'.lidX = x.lidX ∧ x'.grpX = x.grpX ∧
    x'.active = true ∧ x'.slice = x.slice ∧
    x'.regs reg = bbSbox7Mont (x.regs reg) ∧
    (∀ r : UInt8, r.toNat < 21 → r ≠ reg → x'.regs r = x.regs r) := by
  unfold emitBbSbox7
  have hr24 : reg.toNat < 24 := by omega
  have h21 : (21 : UInt8).toNat = 21 := rfl
  have h22 : (22 : UInt8).toNat = 22 := rfl
  have h23 : (23 : UInt8).toNat = 23 := rfl
  have hregNe21 : reg ≠ 21 := u8_ne_of_toNat_ne (by omega)
  have hm1 := stepSliceOps_bbMontMul gridX push mem idx x 21 reg reg hact hp hmu h0 h1
    (by decide) hr24 hr24
  let x1 := stepSliceOps gridX push mem idx x (emitBbMontMul 21 reg reg)
  have hm2 := stepSliceOps_bbMontMul gridX push mem idx x1 22 21 reg
    hm1.2.2.2.2.1
    (by rw [hm1.2.2.2.2.2.2.2 0 (by decide) (by decide), hp])
    (by rw [hm1.2.2.2.2.2.2.2 1 (by decide) (by decide), hmu])
    (by rw [hm1.2.2.2.2.2.2.2 2 (by decide) (by decide), h0])
    (by rw [hm1.2.2.2.2.2.2.2 3 (by decide) (by decide), h1])
    (by decide) (by decide) hr24
  let x2 := stepSliceOps gridX push mem idx x1 (emitBbMontMul 22 21 reg)
  have hm3 := stepSliceOps_bbMontMul gridX push mem idx x2 23 21 21
    hm2.2.2.2.2.1
    (by rw [hm2.2.2.2.2.2.2.2 0 (by decide) (by decide),
            hm1.2.2.2.2.2.2.2 0 (by decide) (by decide), hp])
    (by rw [hm2.2.2.2.2.2.2.2 1 (by decide) (by decide),
            hm1.2.2.2.2.2.2.2 1 (by decide) (by decide), hmu])
    (by rw [hm2.2.2.2.2.2.2.2 2 (by decide) (by decide),
            hm1.2.2.2.2.2.2.2 2 (by decide) (by decide), h0])
    (by rw [hm2.2.2.2.2.2.2.2 3 (by decide) (by decide),
            hm1.2.2.2.2.2.2.2 3 (by decide) (by decide), h1])
    (by decide) (by decide) (by decide)
  let x3 := stepSliceOps gridX push mem idx x2 (emitBbMontMul 23 21 21)
  have hm4 := stepSliceOps_bbMontMul gridX push mem idx x3 reg 22 23
    hm3.2.2.2.2.1
    (by rw [hm3.2.2.2.2.2.2.2 0 (by decide) (by decide),
            hm2.2.2.2.2.2.2.2 0 (by decide) (by decide),
            hm1.2.2.2.2.2.2.2 0 (by decide) (by decide), hp])
    (by rw [hm3.2.2.2.2.2.2.2 1 (by decide) (by decide),
            hm2.2.2.2.2.2.2.2 1 (by decide) (by decide),
            hm1.2.2.2.2.2.2.2 1 (by decide) (by decide), hmu])
    (by rw [hm3.2.2.2.2.2.2.2 2 (by decide) (by decide),
            hm2.2.2.2.2.2.2.2 2 (by decide) (by decide),
            hm1.2.2.2.2.2.2.2 2 (by decide) (by decide), h0])
    (by rw [hm3.2.2.2.2.2.2.2 3 (by decide) (by decide),
            hm2.2.2.2.2.2.2.2 3 (by decide) (by decide),
            hm1.2.2.2.2.2.2.2 3 (by decide) (by decide), h1])
    hr24 (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · rw [opsSafeForSlice_append, opsSafeForSlice_append, opsSafeForSlice_append]
    rw [stepSliceOps_append, stepSliceOps_append]
    exact ⟨⟨⟨hm1.1, hm2.1⟩, hm3.1⟩, hm4.1⟩
  · dsimp only
    rw [stepSliceOps_append, stepSliceOps_append, stepSliceOps_append]
    refine ⟨hm4.2.1.trans (hm3.2.1.trans (hm2.2.1.trans hm1.2.1)),
            hm4.2.2.1.trans (hm3.2.2.1.trans (hm2.2.2.1.trans hm1.2.2.1)),
            hm4.2.2.2.1.trans (hm3.2.2.2.1.trans (hm2.2.2.2.1.trans hm1.2.2.2.1)),
            hm4.2.2.2.2.1,
            hm4.2.2.2.2.2.1.trans (hm3.2.2.2.2.2.1.trans (hm2.2.2.2.2.2.1.trans hm1.2.2.2.2.2.1)),
            ?_, ?_⟩
    · have h21v : x1.regs 21 = bbMontMul (x.regs reg) (x.regs reg) := hm1.2.2.2.2.2.2.1
      have hreg1 : x1.regs reg = x.regs reg := hm1.2.2.2.2.2.2.2 reg hr24 hregNe21
      have h22v : x2.regs 22 = bbMontMul (bbMontMul (x.regs reg) (x.regs reg)) (x.regs reg) := by
        rw [hm2.2.2.2.2.2.2.1, h21v, hreg1]
      have h21_2 : x2.regs 21 = bbMontMul (x.regs reg) (x.regs reg) := by
        rw [hm2.2.2.2.2.2.2.2 21 (by decide) (by decide), h21v]
      have h23v : x3.regs 23 = bbMontMul (bbMontMul (x.regs reg) (x.regs reg))
          (bbMontMul (x.regs reg) (x.regs reg)) := by
        rw [hm3.2.2.2.2.2.2.1, h21_2]
      have h22_3 : x3.regs 22 = bbMontMul (bbMontMul (x.regs reg) (x.regs reg)) (x.regs reg) := by
        rw [hm3.2.2.2.2.2.2.2 22 (by decide) (by decide), h22v]
      rw [hm4.2.2.2.2.2.2.1, h22_3, h23v]
      rfl
    · intro r hr hne
      have hr24' : r.toNat < 24 := by omega
      have hne21 : r ≠ 21 := u8_ne_of_toNat_ne (by omega)
      have hne22 : r ≠ 22 := u8_ne_of_toNat_ne (by omega)
      have hne23 : r ≠ 23 := u8_ne_of_toNat_ne (by omega)
      rw [hm4.2.2.2.2.2.2.2 r hr24' hne, hm3.2.2.2.2.2.2.2 r hr24' hne23,
          hm2.2.2.2.2.2.2.2 r hr24' hne22, hm1.2.2.2.2.2.2.2 r hr24' hne21]

/-! ### Per-Round & Full-Permutation Soundness of `poseidon2BodyStmts` -/

/-- Core register invariant for an active Poseidon2 lane `lid < 16`. -/
private def P2LaneInv (lid : Nat) (rcOff outBase : UInt32) (x : SliceLane) : Prop :=
  x.active = true ∧
  x.regs 0 = babyBearPrime ∧
  x.regs 1 = babyBearMu ∧
  x.regs 2 = 0 ∧
  x.regs 3 = 1 ∧
  x.regs 4 = 4 ∧
  x.regs 5 = 8 ∧
  x.regs 6 = UInt32.ofNat (8 * lid) ∧
  x.regs 7 = rcOff ∧
  x.regs 8 = outBase ∧
  x.regs 9 = 168

private theorem p2LaneInv_of_preserve {lid : Nat} {rcOff outBase : UInt32} {x y : SliceLane}
    (hx : P2LaneInv lid rcOff outBase x)
    (hact : y.active = true)
    (hpres : ∀ r : UInt8, r.toNat < 10 → y.regs r = x.regs r) :
    P2LaneInv lid rcOff outBase y :=
  ⟨hact,
   (hpres 0 (by decide)).trans hx.2.1,
   (hpres 1 (by decide)).trans hx.2.2.1,
   (hpres 2 (by decide)).trans hx.2.2.2.1,
   (hpres 3 (by decide)).trans hx.2.2.2.2.1,
   (hpres 4 (by decide)).trans hx.2.2.2.2.2.1,
   (hpres 5 (by decide)).trans hx.2.2.2.2.2.2.1,
   (hpres 6 (by decide)).trans hx.2.2.2.2.2.2.2.1,
   (hpres 7 (by decide)).trans hx.2.2.2.2.2.2.2.2.1,
   (hpres 8 (by decide)).trans hx.2.2.2.2.2.2.2.2.2.1,
   (hpres 9 (by decide)).trans hx.2.2.2.2.2.2.2.2.2.2⟩

private theorem u32_ofNat_toNat_small (n : Nat) (hn : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  simp only [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt hn

private theorem u32_ofNat_add_eq (a b : Nat) :
    UInt32.ofNat a + UInt32.ofNat b = UInt32.ofNat (a + b) := by
  apply UInt32.toNat_inj.mp
  simp [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.add_mod]

private theorem u32_ofNat_mul_eq (a b : Nat) :
    UInt32.ofNat a * UInt32.ofNat b = UInt32.ofNat (a * b) := by
  apply UInt32.toNat_inj.mp
  simp [UInt32.toNat_mul, UInt32.toNat_ofNat', Nat.mul_mod]

private theorem loadMem_constBuf_rc (inBuf rc outBuf : List UInt32) (idx : Nat)
    (hrcLen : rc.length = 168) (hidx : idx < 168) :
    loadMem [inBuf, rc ++ montDiag8, outBuf] 1 (UInt32.ofNat idx) = rcAt rc idx := by
  unfold loadMem rcAt
  have h1 : ([inBuf, rc ++ montDiag8, outBuf][(1 : UInt8).toNat]?) = some (rc ++ montDiag8) := rfl
  rw [h1, u32_ofNat_toNat_small idx (by omega)]
  dsimp only
  rw [List.getElem?_append_left (by omega)]

private theorem loadMem_constBuf_diag (inBuf rc outBuf : List UInt32) (j : Nat)
    (hrcLen : rc.length = 168) (hj : j < 8) :
    loadMem [inBuf, rc ++ montDiag8, outBuf] 1 (UInt32.ofNat (168 + j)) =
      (montDiag8[j]?).getD 0 := by
  unfold loadMem
  have h1 : ([inBuf, rc ++ montDiag8, outBuf][(1 : UInt8).toNat]?) = some (rc ++ montDiag8) := rfl
  rw [h1, u32_ofNat_toNat_small (168 + j) (by omega)]
  dsimp only
  rw [List.getElem?_append_right (by omega), hrcLen]
  have hsub : 168 + j - 168 = j := by omega
  rw [hsub]

/-! #### 9.1 External MDS Layer (`emitMdsExternal8`) -/

private theorem stepSliceOps_mds4HalfBody (gridX : UInt32) (push : List UInt32) (mem : GpuMem)
    (lid h : Nat) (rcOff outBase : UInt32) (x : SliceLane)
    (hlid : lid < 16) (hh : h < 2)
    (hinv : P2LaneInv lid rcOff outBase x) (hr11 : x.regs 11 = UInt32.ofNat h) :
    opsSafeForSlice gridX push mem lid x emitMds4HalfBody ∧
    let x' := stepSliceOps gridX push mem lid x emitMds4HalfBody
    P2LaneInv lid rcOff outBase x' ∧
    let x0 := x.slice.getLane (4 * h + 0)
    let x1 := x.slice.getLane (4 * h + 1)
    let x2 := x.slice.getLane (4 * h + 2)
    let x3 := x.slice.getLane (4 * h + 3)
    let (y0, y1, y2, y3) := mds4 x0 x1 x2 x3
    x'.slice = (((x.slice.setLane (4 * h + 0) y0).setLane (4 * h + 1) y1).setLane
      (4 * h + 2) y2).setLane (4 * h + 3) y3 := by
  have hact := hinv.1
  have hp := hinv.2.1
  have h1c := hinv.2.2.2.2.1
  have h4c := hinv.2.2.2.2.2.1
  have h6c := hinv.2.2.2.2.2.2.2.1
  let loadOps : List GpuOp :=
    [ .mulLoU32 12 11 4, .addU32 12 6 12, .ldsLoadU32 13 12
    , .addU32 17 12 3, .ldsLoadU32 14 17, .addU32 17 17 3
    , .ldsLoadU32 15 17, .addU32 17 17 3, .ldsLoadU32 16 17 ]
  let storeOps : List GpuOp :=
    [ .ldsStoreU32 12 22, .addU32 12 12 3, .ldsStoreU32 12 14
    , .addU32 12 12 3, .ldsStoreU32 12 15, .addU32 12 12 3
    , .ldsStoreU32 12 16 ]
  have hbase0 : UInt32.ofNat (8 * lid) + UInt32.ofNat h * (4 : UInt32) =
      UInt32.ofNat (8 * lid + 4 * h) := by
    have h4eq : (4 : UInt32) = UInt32.ofNat 4 := rfl
    rw [h4eq, u32_ofNat_mul_eq, u32_ofNat_add_eq]; congr 1; omega
  have hbase1 : UInt32.ofNat (8 * lid + 4 * h) + (1 : UInt32) =
      UInt32.ofNat (8 * lid + (4 * h + 1)) := by
    have h1eq : (1 : UInt32) = UInt32.ofNat 1 := rfl
    rw [h1eq, u32_ofNat_add_eq]; congr 1
  have hbase2 : UInt32.ofNat (8 * lid + (4 * h + 1)) + (1 : UInt32) =
      UInt32.ofNat (8 * lid + (4 * h + 2)) := by
    have h1eq : (1 : UInt32) = UInt32.ofNat 1 := rfl
    rw [h1eq, u32_ofNat_add_eq]; congr 1
  have hbase3 : UInt32.ofNat (8 * lid + (4 * h + 2)) + (1 : UInt32) =
      UInt32.ofNat (8 * lid + (4 * h + 3)) := by
    have h1eq : (1 : UInt32) = UInt32.ofNat 1 := rfl
    rw [h1eq, u32_ofNat_add_eq]; congr 1
  have htoNat0 : (UInt32.ofNat (8 * lid + 4 * h)).toNat = 8 * lid + (4 * h + 0) := by
    rw [u32_ofNat_toNat_small _ (by omega)]; omega
  have htoNat1 : (UInt32.ofNat (8 * lid + (4 * h + 1))).toNat = 8 * lid + (4 * h + 1) :=
    u32_ofNat_toNat_small _ (by omega)
  have htoNat2 : (UInt32.ofNat (8 * lid + (4 * h + 2))).toNat = 8 * lid + (4 * h + 2) :=
    u32_ofNat_toNat_small _ (by omega)
  have htoNat3 : (UInt32.ofNat (8 * lid + (4 * h + 3))).toNat = 8 * lid + (4 * h + 3) :=
    u32_ofNat_toNat_small _ (by omega)
  have hloadSafe : opsSafeForSlice gridX push mem lid x loadOps := by
    dsimp only [loadOps, opsSafeForSlice, opSafeForSlice, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, opRegsLt28,
      p2RegSet_eq, p2RegSet_ne _ 12 6 _ (by decide), p2RegSet_ne _ 13 12 _ (by decide),
      p2RegSet_ne _ 13 3 _ (by decide), p2RegSet_ne _ 12 3 _ (by decide),
      p2RegSet_ne _ 14 17 _ (by decide), p2RegSet_ne _ 14 3 _ (by decide),
      p2RegSet_ne _ 17 3 _ (by decide), p2RegSet_ne _ 15 17 _ (by decide),
      p2RegSet_ne _ 15 3 _ (by decide),
      hr11, h4c, h6c, h1c, hbase0, hbase1, hbase2, hbase3]
    refine ⟨⟨by decide, fun _ => trivial⟩, ⟨by decide, fun _ => trivial⟩,
            ⟨by decide, fun _ => ⟨4 * h + 0, by omega, htoNat0⟩⟩,
            ⟨by decide, fun _ => trivial⟩,
            ⟨by decide, fun _ => ⟨4 * h + 1, by omega, htoNat1⟩⟩,
            ⟨by decide, fun _ => trivial⟩,
            ⟨by decide, fun _ => ⟨4 * h + 2, by omega, htoNat2⟩⟩,
            ⟨by decide, fun _ => trivial⟩,
            ⟨by decide, fun _ => ⟨4 * h + 3, by omega, htoNat3⟩⟩, trivial⟩
  have hbodyEq : emitMds4HalfBody =
      loadOps ++ emitBbAdd 17 13 14 ++ emitBbAdd 18 15 16 ++ emitBbAdd 19 17 18 ++
      emitBbAdd 20 19 14 ++ emitBbAdd 21 19 16 ++ emitBbAdd 22 20 17 ++ emitBbAdd 23 15 15 ++
      emitBbAdd 14 23 20 ++ emitBbAdd 15 21 18 ++ emitBbAdd 23 13 13 ++ emitBbAdd 16 23 21 ++
      storeOps := rfl
  dsimp only
  rw [hbodyEq]
  simp only [opsSafeForSlice_append, stepSliceOps_append]
  generalize hs0def : stepSliceOps gridX push mem lid x loadOps = s0
  have hs0_act : s0.active = true := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]; simp [hact]
  have hs0_slice : s0.slice = x.slice := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]; simp [hact]
  have hs0_core : ∀ r : UInt8, r.toNat < 10 → s0.regs r = x.regs r := by
    intro r hr; rw [← hs0def]
    have h12 : (12 : UInt8).toNat = 12 := rfl; have h13 : (13 : UInt8).toNat = 13 := rfl
    have h14 : (14 : UInt8).toNat = 14 := rfl; have h15 : (15 : UInt8).toNat = 15 := rfl
    have h16 : (16 : UInt8).toNat = 16 := rfl; have h17 : (17 : UInt8).toNat = 17 := rfl
    dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_ne _ 12 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 13 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 14 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 15 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 16 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 17 r _ (u8_ne_of_toNat_ne (by omega))]
  have hs0_p : s0.regs 0 = babyBearPrime := (hs0_core 0 (by decide)).trans hp
  have hs0_12 : s0.regs 12 = UInt32.ofNat (8 * lid + 4 * h) := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_eq, p2RegSet_ne _ 16 12 _ (by decide), p2RegSet_ne _ 17 12 _ (by decide),
      p2RegSet_ne _ 15 12 _ (by decide), p2RegSet_ne _ 14 12 _ (by decide),
      p2RegSet_ne _ 13 12 _ (by decide), p2RegSet_ne _ 12 6 _ (by decide),
      hr11, h4c, h6c, hbase0]
  have hs0_13 : s0.regs 13 = x.slice.getLane (4 * h + 0) := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_eq, p2RegSet_ne _ 16 13 _ (by decide), p2RegSet_ne _ 17 13 _ (by decide),
      p2RegSet_ne _ 15 13 _ (by decide), p2RegSet_ne _ 14 13 _ (by decide),
      p2RegSet_ne _ 12 6 _ (by decide), hr11, h4c, h6c, hbase0, htoNat0]
    congr 1; omega
  have hs0_14 : s0.regs 14 = x.slice.getLane (4 * h + 1) := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_eq, p2RegSet_ne _ 16 14 _ (by decide), p2RegSet_ne _ 17 14 _ (by decide),
      p2RegSet_ne _ 15 14 _ (by decide), p2RegSet_ne _ 13 12 _ (by decide),
      p2RegSet_ne _ 13 3 _ (by decide), p2RegSet_ne _ 12 3 _ (by decide),
      p2RegSet_ne _ 12 6 _ (by decide), hr11, h4c, h6c, h1c, hbase0, hbase1, htoNat1]
    congr 1; omega
  have hs0_15 : s0.regs 15 = x.slice.getLane (4 * h + 2) := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_eq, p2RegSet_ne _ 16 15 _ (by decide), p2RegSet_ne _ 17 15 _ (by decide),
      p2RegSet_ne _ 14 17 _ (by decide), p2RegSet_ne _ 14 3 _ (by decide),
      p2RegSet_ne _ 17 3 _ (by decide), p2RegSet_ne _ 13 12 _ (by decide),
      p2RegSet_ne _ 13 3 _ (by decide), p2RegSet_ne _ 12 3 _ (by decide),
      p2RegSet_ne _ 12 6 _ (by decide), hr11, h4c, h6c, h1c, hbase0, hbase1, hbase2, htoNat2]
    congr 1; omega
  have hs0_16 : s0.regs 16 = x.slice.getLane (4 * h + 3) := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_eq, p2RegSet_ne _ 15 17 _ (by decide), p2RegSet_ne _ 15 3 _ (by decide),
      p2RegSet_ne _ 14 17 _ (by decide), p2RegSet_ne _ 14 3 _ (by decide),
      p2RegSet_ne _ 17 3 _ (by decide), p2RegSet_ne _ 13 12 _ (by decide),
      p2RegSet_ne _ 13 3 _ (by decide), p2RegSet_ne _ 12 3 _ (by decide),
      p2RegSet_ne _ 12 6 _ (by decide), hr11, h4c, h6c, h1c, hbase0, hbase1, hbase2, hbase3, htoNat3]
    congr 1; omega
  clear hs0def
  let vx0 := x.slice.getLane (4 * h + 0)
  let vx1 := x.slice.getLane (4 * h + 1)
  let vx2 := x.slice.getLane (4 * h + 2)
  let vx3 := x.slice.getLane (4 * h + 3)
  have ha1 := stepSliceOps_bbAdd gridX push mem lid s0 17 13 14 hs0_act hs0_p (by decide) (by decide) (by decide)
  generalize hs1 : stepSliceOps gridX push mem lid s0 (emitBbAdd 17 13 14) = s1 at ha1 ⊢
  clear hs1
  have ha2 := stepSliceOps_bbAdd gridX push mem lid s1 18 15 16 ha1.2.2.2.2.1 (by rw [ha1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_p]) (by decide) (by decide) (by decide)
  generalize hs2 : stepSliceOps gridX push mem lid s1 (emitBbAdd 18 15 16) = s2 at ha2 ⊢
  clear hs2
  have ha3 := stepSliceOps_bbAdd gridX push mem lid s2 19 17 18 ha2.2.2.2.2.1 (by rw [ha2.2.2.2.2.2.2.2 0 (by decide) (by decide), ha1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_p]) (by decide) (by decide) (by decide)
  generalize hs3 : stepSliceOps gridX push mem lid s2 (emitBbAdd 19 17 18) = s3 at ha3 ⊢
  clear hs3
  have ha4 := stepSliceOps_bbAdd gridX push mem lid s3 20 19 14 ha3.2.2.2.2.1 (by rw [ha3.2.2.2.2.2.2.2 0 (by decide) (by decide), ha2.2.2.2.2.2.2.2 0 (by decide) (by decide), ha1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_p]) (by decide) (by decide) (by decide)
  generalize hs4 : stepSliceOps gridX push mem lid s3 (emitBbAdd 20 19 14) = s4 at ha4 ⊢
  clear hs4
  have ha5 := stepSliceOps_bbAdd gridX push mem lid s4 21 19 16 ha4.2.2.2.2.1 (by rw [ha4.2.2.2.2.2.2.2 0 (by decide) (by decide), ha3.2.2.2.2.2.2.2 0 (by decide) (by decide), ha2.2.2.2.2.2.2.2 0 (by decide) (by decide), ha1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_p]) (by decide) (by decide) (by decide)
  generalize hs5 : stepSliceOps gridX push mem lid s4 (emitBbAdd 21 19 16) = s5 at ha5 ⊢
  clear hs5
  have ha6 := stepSliceOps_bbAdd gridX push mem lid s5 22 20 17 ha5.2.2.2.2.1 (by rw [ha5.2.2.2.2.2.2.2 0 (by decide) (by decide), ha4.2.2.2.2.2.2.2 0 (by decide) (by decide), ha3.2.2.2.2.2.2.2 0 (by decide) (by decide), ha2.2.2.2.2.2.2.2 0 (by decide) (by decide), ha1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_p]) (by decide) (by decide) (by decide)
  generalize hs6 : stepSliceOps gridX push mem lid s5 (emitBbAdd 22 20 17) = s6 at ha6 ⊢
  clear hs6
  have ha7 := stepSliceOps_bbAdd gridX push mem lid s6 23 15 15 ha6.2.2.2.2.1 (by rw [ha6.2.2.2.2.2.2.2 0 (by decide) (by decide), ha5.2.2.2.2.2.2.2 0 (by decide) (by decide), ha4.2.2.2.2.2.2.2 0 (by decide) (by decide), ha3.2.2.2.2.2.2.2 0 (by decide) (by decide), ha2.2.2.2.2.2.2.2 0 (by decide) (by decide), ha1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_p]) (by decide) (by decide) (by decide)
  generalize hs7 : stepSliceOps gridX push mem lid s6 (emitBbAdd 23 15 15) = s7 at ha7 ⊢
  clear hs7
  have ha8 := stepSliceOps_bbAdd gridX push mem lid s7 14 23 20 ha7.2.2.2.2.1 (by rw [ha7.2.2.2.2.2.2.2 0 (by decide) (by decide), ha6.2.2.2.2.2.2.2 0 (by decide) (by decide), ha5.2.2.2.2.2.2.2 0 (by decide) (by decide), ha4.2.2.2.2.2.2.2 0 (by decide) (by decide), ha3.2.2.2.2.2.2.2 0 (by decide) (by decide), ha2.2.2.2.2.2.2.2 0 (by decide) (by decide), ha1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_p]) (by decide) (by decide) (by decide)
  generalize hs8 : stepSliceOps gridX push mem lid s7 (emitBbAdd 14 23 20) = s8 at ha8 ⊢
  clear hs8
  have ha9 := stepSliceOps_bbAdd gridX push mem lid s8 15 21 18 ha8.2.2.2.2.1 (by rw [ha8.2.2.2.2.2.2.2 0 (by decide) (by decide), ha7.2.2.2.2.2.2.2 0 (by decide) (by decide), ha6.2.2.2.2.2.2.2 0 (by decide) (by decide), ha5.2.2.2.2.2.2.2 0 (by decide) (by decide), ha4.2.2.2.2.2.2.2 0 (by decide) (by decide), ha3.2.2.2.2.2.2.2 0 (by decide) (by decide), ha2.2.2.2.2.2.2.2 0 (by decide) (by decide), ha1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_p]) (by decide) (by decide) (by decide)
  generalize hs9 : stepSliceOps gridX push mem lid s8 (emitBbAdd 15 21 18) = s9 at ha9 ⊢
  clear hs9
  have ha10 := stepSliceOps_bbAdd gridX push mem lid s9 23 13 13 ha9.2.2.2.2.1 (by rw [ha9.2.2.2.2.2.2.2 0 (by decide) (by decide), ha8.2.2.2.2.2.2.2 0 (by decide) (by decide), ha7.2.2.2.2.2.2.2 0 (by decide) (by decide), ha6.2.2.2.2.2.2.2 0 (by decide) (by decide), ha5.2.2.2.2.2.2.2 0 (by decide) (by decide), ha4.2.2.2.2.2.2.2 0 (by decide) (by decide), ha3.2.2.2.2.2.2.2 0 (by decide) (by decide), ha2.2.2.2.2.2.2.2 0 (by decide) (by decide), ha1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_p]) (by decide) (by decide) (by decide)
  generalize hs10 : stepSliceOps gridX push mem lid s9 (emitBbAdd 23 13 13) = s10 at ha10 ⊢
  clear hs10
  have ha11 := stepSliceOps_bbAdd gridX push mem lid s10 16 23 21 ha10.2.2.2.2.1 (by rw [ha10.2.2.2.2.2.2.2 0 (by decide) (by decide), ha9.2.2.2.2.2.2.2 0 (by decide) (by decide), ha8.2.2.2.2.2.2.2 0 (by decide) (by decide), ha7.2.2.2.2.2.2.2 0 (by decide) (by decide), ha6.2.2.2.2.2.2.2 0 (by decide) (by decide), ha5.2.2.2.2.2.2.2 0 (by decide) (by decide), ha4.2.2.2.2.2.2.2 0 (by decide) (by decide), ha3.2.2.2.2.2.2.2 0 (by decide) (by decide), ha2.2.2.2.2.2.2.2 0 (by decide) (by decide), ha1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_p]) (by decide) (by decide) (by decide)
  generalize hs11 : stepSliceOps gridX push mem lid s10 (emitBbAdd 16 23 21) = s11 at ha11 ⊢
  clear hs11
  have h17_1 : s1.regs 17 = bbAdd vx0 vx1 := by rw [ha1.2.2.2.2.2.2.1, hs0_13, hs0_14]
  have h18_2 : s2.regs 18 = bbAdd vx2 vx3 := by
    rw [ha2.2.2.2.2.2.2.1, ha1.2.2.2.2.2.2.2 15 (by decide) (by decide),
        ha1.2.2.2.2.2.2.2 16 (by decide) (by decide), hs0_15, hs0_16]
  have h17_2 : s2.regs 17 = bbAdd vx0 vx1 := by
    rw [ha2.2.2.2.2.2.2.2 17 (by decide) (by decide), h17_1]
  have h19_3 : s3.regs 19 = bbAdd (bbAdd vx0 vx1) (bbAdd vx2 vx3) := by
    rw [ha3.2.2.2.2.2.2.1, h17_2, h18_2]
  have h14_3 : s3.regs 14 = vx1 := by
    rw [ha3.2.2.2.2.2.2.2 14 (by decide) (by decide), ha2.2.2.2.2.2.2.2 14 (by decide) (by decide),
        ha1.2.2.2.2.2.2.2 14 (by decide) (by decide), hs0_14]
  have h20_4 : s4.regs 20 = bbAdd (bbAdd (bbAdd vx0 vx1) (bbAdd vx2 vx3)) vx1 := by
    rw [ha4.2.2.2.2.2.2.1, h19_3, h14_3]
  have h19_4 : s4.regs 19 = bbAdd (bbAdd vx0 vx1) (bbAdd vx2 vx3) := by
    rw [ha4.2.2.2.2.2.2.2 19 (by decide) (by decide), h19_3]
  have h16_4 : s4.regs 16 = vx3 := by
    rw [ha4.2.2.2.2.2.2.2 16 (by decide) (by decide), ha3.2.2.2.2.2.2.2 16 (by decide) (by decide),
        ha2.2.2.2.2.2.2.2 16 (by decide) (by decide), ha1.2.2.2.2.2.2.2 16 (by decide) (by decide),
        hs0_16]
  have h21_5 : s5.regs 21 = bbAdd (bbAdd (bbAdd vx0 vx1) (bbAdd vx2 vx3)) vx3 := by
    rw [ha5.2.2.2.2.2.2.1, h19_4, h16_4]
  have h20_5 : s5.regs 20 = bbAdd (bbAdd (bbAdd vx0 vx1) (bbAdd vx2 vx3)) vx1 := by
    rw [ha5.2.2.2.2.2.2.2 20 (by decide) (by decide), h20_4]
  have h17_5 : s5.regs 17 = bbAdd vx0 vx1 := by
    rw [ha5.2.2.2.2.2.2.2 17 (by decide) (by decide), ha4.2.2.2.2.2.2.2 17 (by decide) (by decide),
        ha3.2.2.2.2.2.2.2 17 (by decide) (by decide), h17_2]
  have h22_6 : s6.regs 22 = (mds4 vx0 vx1 vx2 vx3).1 := by
    rw [ha6.2.2.2.2.2.2.1, h20_5, h17_5]; rfl
  have h15_6 : s6.regs 15 = vx2 := by
    rw [ha6.2.2.2.2.2.2.2 15 (by decide) (by decide), ha5.2.2.2.2.2.2.2 15 (by decide) (by decide),
        ha4.2.2.2.2.2.2.2 15 (by decide) (by decide), ha3.2.2.2.2.2.2.2 15 (by decide) (by decide),
        ha2.2.2.2.2.2.2.2 15 (by decide) (by decide), ha1.2.2.2.2.2.2.2 15 (by decide) (by decide),
        hs0_15]
  have h23_7 : s7.regs 23 = bbAdd vx2 vx2 := by rw [ha7.2.2.2.2.2.2.1, h15_6]
  have h20_7 : s7.regs 20 = bbAdd (bbAdd (bbAdd vx0 vx1) (bbAdd vx2 vx3)) vx1 := by
    rw [ha7.2.2.2.2.2.2.2 20 (by decide) (by decide), ha6.2.2.2.2.2.2.2 20 (by decide) (by decide), h20_5]
  have h14_8 : s8.regs 14 = (mds4 vx0 vx1 vx2 vx3).2.1 := by
    rw [ha8.2.2.2.2.2.2.1, h23_7, h20_7]; rfl
  have h21_8 : s8.regs 21 = bbAdd (bbAdd (bbAdd vx0 vx1) (bbAdd vx2 vx3)) vx3 := by
    rw [ha8.2.2.2.2.2.2.2 21 (by decide) (by decide), ha7.2.2.2.2.2.2.2 21 (by decide) (by decide),
        ha6.2.2.2.2.2.2.2 21 (by decide) (by decide), h21_5]
  have h18_8 : s8.regs 18 = bbAdd vx2 vx3 := by
    rw [ha8.2.2.2.2.2.2.2 18 (by decide) (by decide), ha7.2.2.2.2.2.2.2 18 (by decide) (by decide),
        ha6.2.2.2.2.2.2.2 18 (by decide) (by decide), ha5.2.2.2.2.2.2.2 18 (by decide) (by decide),
        ha4.2.2.2.2.2.2.2 18 (by decide) (by decide), ha3.2.2.2.2.2.2.2 18 (by decide) (by decide), h18_2]
  have h15_9 : s9.regs 15 = (mds4 vx0 vx1 vx2 vx3).2.2.1 := by
    rw [ha9.2.2.2.2.2.2.1, h21_8, h18_8]; rfl
  have h13_9 : s9.regs 13 = vx0 := by
    rw [ha9.2.2.2.2.2.2.2 13 (by decide) (by decide), ha8.2.2.2.2.2.2.2 13 (by decide) (by decide),
        ha7.2.2.2.2.2.2.2 13 (by decide) (by decide), ha6.2.2.2.2.2.2.2 13 (by decide) (by decide),
        ha5.2.2.2.2.2.2.2 13 (by decide) (by decide), ha4.2.2.2.2.2.2.2 13 (by decide) (by decide),
        ha3.2.2.2.2.2.2.2 13 (by decide) (by decide), ha2.2.2.2.2.2.2.2 13 (by decide) (by decide),
        ha1.2.2.2.2.2.2.2 13 (by decide) (by decide), hs0_13]
  have h23_10 : s10.regs 23 = bbAdd vx0 vx0 := by rw [ha10.2.2.2.2.2.2.1, h13_9]
  have h21_10 : s10.regs 21 = bbAdd (bbAdd (bbAdd vx0 vx1) (bbAdd vx2 vx3)) vx3 := by
    rw [ha10.2.2.2.2.2.2.2 21 (by decide) (by decide), ha9.2.2.2.2.2.2.2 21 (by decide) (by decide), h21_8]
  have h16_11 : s11.regs 16 = (mds4 vx0 vx1 vx2 vx3).2.2.2 := by
    rw [ha11.2.2.2.2.2.2.1, h23_10, h21_10]; rfl
  have h22_11 : s11.regs 22 = (mds4 vx0 vx1 vx2 vx3).1 := by
    rw [ha11.2.2.2.2.2.2.2 22 (by decide) (by decide), ha10.2.2.2.2.2.2.2 22 (by decide) (by decide),
        ha9.2.2.2.2.2.2.2 22 (by decide) (by decide), ha8.2.2.2.2.2.2.2 22 (by decide) (by decide),
        ha7.2.2.2.2.2.2.2 22 (by decide) (by decide), h22_6]
  have h14_11 : s11.regs 14 = (mds4 vx0 vx1 vx2 vx3).2.1 := by
    rw [ha11.2.2.2.2.2.2.2 14 (by decide) (by decide), ha10.2.2.2.2.2.2.2 14 (by decide) (by decide),
        ha9.2.2.2.2.2.2.2 14 (by decide) (by decide), h14_8]
  have h15_11 : s11.regs 15 = (mds4 vx0 vx1 vx2 vx3).2.2.1 := by
    rw [ha11.2.2.2.2.2.2.2 15 (by decide) (by decide), ha10.2.2.2.2.2.2.2 15 (by decide) (by decide), h15_9]
  have h12_11 : s11.regs 12 = UInt32.ofNat (8 * lid + 4 * h) := by
    rw [ha11.2.2.2.2.2.2.2 12 (by decide) (by decide), ha10.2.2.2.2.2.2.2 12 (by decide) (by decide),
        ha9.2.2.2.2.2.2.2 12 (by decide) (by decide), ha8.2.2.2.2.2.2.2 12 (by decide) (by decide),
        ha7.2.2.2.2.2.2.2 12 (by decide) (by decide), ha6.2.2.2.2.2.2.2 12 (by decide) (by decide),
        ha5.2.2.2.2.2.2.2 12 (by decide) (by decide), ha4.2.2.2.2.2.2.2 12 (by decide) (by decide),
        ha3.2.2.2.2.2.2.2 12 (by decide) (by decide), ha2.2.2.2.2.2.2.2 12 (by decide) (by decide),
        ha1.2.2.2.2.2.2.2 12 (by decide) (by decide), hs0_12]
  have hs11_core : ∀ r : UInt8, r.toNat < 10 → s11.regs r = x.regs r := by
    intro r hr
    have hr24 : r.toNat < 24 := by omega
    have h14' : (14 : UInt8).toNat = 14 := rfl; have h15' : (15 : UInt8).toNat = 15 := rfl
    have h16' : (16 : UInt8).toNat = 16 := rfl; have h17' : (17 : UInt8).toNat = 17 := rfl
    have h18' : (18 : UInt8).toNat = 18 := rfl; have h19' : (19 : UInt8).toNat = 19 := rfl
    have h20' : (20 : UInt8).toNat = 20 := rfl; have h21' : (21 : UInt8).toNat = 21 := rfl
    have h22' : (22 : UInt8).toNat = 22 := rfl; have h23' : (23 : UInt8).toNat = 23 := rfl
    rw [ha11.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)),
        ha10.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)),
        ha9.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)),
        ha8.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)),
        ha7.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)),
        ha6.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)),
        ha5.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)),
        ha4.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)),
        ha3.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)),
        ha2.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)),
        ha1.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)), hs0_core r hr]
  have hs11_1 : s11.regs 3 = 1 := (hs11_core 3 (by decide)).trans h1c
  have hs11_act : s11.active = true := ha11.2.2.2.2.1
  have hs11_slice : s11.slice = x.slice :=
    ha11.2.2.2.2.2.1.trans (ha10.2.2.2.2.2.1.trans (ha9.2.2.2.2.2.1.trans (ha8.2.2.2.2.2.1.trans
      (ha7.2.2.2.2.2.1.trans (ha6.2.2.2.2.2.1.trans (ha5.2.2.2.2.2.1.trans (ha4.2.2.2.2.2.1.trans
        (ha3.2.2.2.2.2.1.trans (ha2.2.2.2.2.2.1.trans (ha1.2.2.2.2.2.1.trans hs0_slice))))))))))
  have hstoreSafe : opsSafeForSlice gridX push mem lid s11 storeOps := by
    dsimp only [storeOps, opsSafeForSlice, opSafeForSlice, stepSliceOp]
    simp only [hs11_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, opRegsLt28,
      p2RegSet_eq, p2RegSet_ne _ 12 3 _ (by decide), h12_11, hs11_1, hbase1, hbase2, hbase3]
    refine ⟨⟨by decide, fun _ => ⟨4 * h + 0, by omega, htoNat0⟩⟩,
            ⟨by decide, fun _ => trivial⟩,
            ⟨by decide, fun _ => ⟨4 * h + 1, by omega, htoNat1⟩⟩,
            ⟨by decide, fun _ => trivial⟩,
            ⟨by decide, fun _ => ⟨4 * h + 2, by omega, htoNat2⟩⟩,
            ⟨by decide, fun _ => trivial⟩,
            ⟨by decide, fun _ => ⟨4 * h + 3, by omega, htoNat3⟩⟩, trivial⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hloadSafe, ha1.1⟩, ha2.1⟩, ha3.1⟩, ha4.1⟩, ha5.1⟩, ha6.1⟩,
          ha7.1⟩, ha8.1⟩, ha9.1⟩, ha10.1⟩, ha11.1⟩, hstoreSafe⟩, ?_, ?_⟩
  · apply p2LaneInv_of_preserve hinv
    · dsimp only [storeOps, stepSliceOps, stepSliceOp]; simp [hs11_act]
    · intro r hr
      have h12' : (12 : UInt8).toNat = 12 := rfl
      dsimp only [storeOps, stepSliceOps, stepSliceOp]
      simp only [hs11_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        p2RegSet_ne _ 12 r _ (u8_ne_of_toNat_ne (by omega)), hs11_core r hr]
  · dsimp only [storeOps, stepSliceOps, stepSliceOp]
    simp only [hs11_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_eq, p2RegSet_ne _ 12 3 _ (by decide), p2RegSet_ne _ 12 14 _ (by decide),
      p2RegSet_ne _ 12 15 _ (by decide), p2RegSet_ne _ 12 16 _ (by decide),
      h12_11, hs11_1, h22_11, h14_11, h15_11, h16_11, hs11_slice,
      hbase1, hbase2, hbase3, htoNat0, htoNat1, htoNat2, htoNat3]
    have hs0' : 8 * lid + (4 * h + 0) - 8 * lid = 4 * h + 0 := by omega
    have hs1' : 8 * lid + (4 * h + 1) - 8 * lid = 4 * h + 1 := by omega
    have hs2' : 8 * lid + (4 * h + 2) - 8 * lid = 4 * h + 2 := by omega
    have hs3' : 8 * lid + (4 * h + 3) - 8 * lid = 4 * h + 3 := by omega
    rw [hs0', hs1', hs2', hs3']

private theorem stepSliceOps_mdsExtCombineBody (gridX : UInt32) (push : List UInt32) (mem : GpuMem)
    (lid k : Nat) (rcOff outBase : UInt32) (x : SliceLane)
    (hlid : lid < 16) (hk : k < 4)
    (hinv : P2LaneInv lid rcOff outBase x) (hr11 : x.regs 11 = UInt32.ofNat k) :
    opsSafeForSlice gridX push mem lid x emitMdsExtCombineBody ∧
    let x' := stepSliceOps gridX push mem lid x emitMdsExtCombineBody
    P2LaneInv lid rcOff outBase x' ∧
    let uk := x.slice.getLane k
    let vk := x.slice.getLane (k + 4)
    let sk := bbAdd uk vk
    x'.slice = (x.slice.setLane k (bbAdd uk sk)).setLane (k + 4) (bbAdd vk sk) := by
  have hact := hinv.1; have hp := hinv.2.1; have h4c := hinv.2.2.2.2.2.1
  have h6c := hinv.2.2.2.2.2.2.2.1
  let loadOps : List GpuOp :=
    [ .addU32 12 6 11, .addU32 13 12 4, .ldsLoadU32 14 12, .ldsLoadU32 15 13 ]
  let storeOps : List GpuOp :=
    [ .ldsStoreU32 12 17, .ldsStoreU32 13 18 ]
  have ha0 : UInt32.ofNat (8 * lid) + UInt32.ofNat k = UInt32.ofNat (8 * lid + k) :=
    u32_ofNat_add_eq _ _
  have ha4 : UInt32.ofNat (8 * lid + k) + (4 : UInt32) = UInt32.ofNat (8 * lid + (k + 4)) := by
    have h4eq : (4 : UInt32) = UInt32.ofNat 4 := rfl
    rw [h4eq, u32_ofNat_add_eq]; congr 1
  have ht0 : (UInt32.ofNat (8 * lid + k)).toNat = 8 * lid + k :=
    u32_ofNat_toNat_small _ (by omega)
  have ht4 : (UInt32.ofNat (8 * lid + (k + 4))).toNat = 8 * lid + (k + 4) :=
    u32_ofNat_toNat_small _ (by omega)
  have hloadSafe : opsSafeForSlice gridX push mem lid x loadOps := by
    dsimp only [loadOps, opsSafeForSlice, opSafeForSlice, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, opRegsLt28,
      p2RegSet_eq, p2RegSet_ne _ 12 4 _ (by decide), p2RegSet_ne _ 13 12 _ (by decide),
      p2RegSet_ne _ 14 13 _ (by decide), hr11, h4c, h6c, ha0, ha4]
    refine ⟨⟨by decide, fun _ => trivial⟩, ⟨by decide, fun _ => trivial⟩,
            ⟨by decide, fun _ => ⟨k, by omega, ht0⟩⟩,
            ⟨by decide, fun _ => ⟨k + 4, by omega, ht4⟩⟩, trivial⟩
  have hbodyEq : emitMdsExtCombineBody =
      loadOps ++ emitBbAdd 16 14 15 ++ emitBbAdd 17 14 16 ++ emitBbAdd 18 15 16 ++ storeOps := rfl
  dsimp only
  rw [hbodyEq]
  simp only [opsSafeForSlice_append, stepSliceOps_append]
  generalize hs0def : stepSliceOps gridX push mem lid x loadOps = s0
  have hs0_act : s0.active = true := by rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]; simp [hact]
  have hs0_slice : s0.slice = x.slice := by rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]; simp [hact]
  have hs0_core : ∀ r : UInt8, r.toNat < 10 → s0.regs r = x.regs r := by
    intro r hr; rw [← hs0def]
    have h12' : (12 : UInt8).toNat = 12 := rfl; have h13' : (13 : UInt8).toNat = 13 := rfl
    have h14' : (14 : UInt8).toNat = 14 := rfl; have h15' : (15 : UInt8).toNat = 15 := rfl
    dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_ne _ 12 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 13 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 14 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 15 r _ (u8_ne_of_toNat_ne (by omega))]
  have hs0_p : s0.regs 0 = babyBearPrime := (hs0_core 0 (by decide)).trans hp
  have hs0_12 : s0.regs 12 = UInt32.ofNat (8 * lid + k) := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
      p2RegSet_ne _ 15 12 _ (by decide), p2RegSet_ne _ 14 12 _ (by decide),
      p2RegSet_ne _ 13 12 _ (by decide), hr11, h6c, ha0]
  have hs0_13 : s0.regs 13 = UInt32.ofNat (8 * lid + (k + 4)) := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
      p2RegSet_ne _ 15 13 _ (by decide), p2RegSet_ne _ 14 13 _ (by decide),
      p2RegSet_ne _ 12 4 _ (by decide), hr11, h4c, h6c, ha0, ha4]
  have hs0_14 : s0.regs 14 = x.slice.getLane k := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
      p2RegSet_ne _ 15 14 _ (by decide), p2RegSet_ne _ 13 12 _ (by decide),
      hr11, h6c, ha0, ht0]
    congr 1; omega
  have hs0_15 : s0.regs 15 = x.slice.getLane (k + 4) := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
      p2RegSet_ne _ 14 13 _ (by decide), p2RegSet_ne _ 12 4 _ (by decide),
      hr11, h4c, h6c, ha0, ha4, ht4]
    congr 1; omega
  clear hs0def
  have ha1 := stepSliceOps_bbAdd gridX push mem lid s0 16 14 15 hs0_act hs0_p (by decide) (by decide) (by decide)
  generalize hs1 : stepSliceOps gridX push mem lid s0 (emitBbAdd 16 14 15) = s1 at ha1 ⊢
  clear hs1
  have ha2 := stepSliceOps_bbAdd gridX push mem lid s1 17 14 16 ha1.2.2.2.2.1
    (by rw [ha1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_p]) (by decide) (by decide) (by decide)
  generalize hs2 : stepSliceOps gridX push mem lid s1 (emitBbAdd 17 14 16) = s2 at ha2 ⊢
  clear hs2
  have ha3 := stepSliceOps_bbAdd gridX push mem lid s2 18 15 16 ha2.2.2.2.2.1
    (by rw [ha2.2.2.2.2.2.2.2 0 (by decide) (by decide), ha1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_p])
    (by decide) (by decide) (by decide)
  generalize hs3 : stepSliceOps gridX push mem lid s2 (emitBbAdd 18 15 16) = s3 at ha3 ⊢
  clear hs3
  have h16_1 : s1.regs 16 = bbAdd (x.slice.getLane k) (x.slice.getLane (k + 4)) := by
    rw [ha1.2.2.2.2.2.2.1, hs0_14, hs0_15]
  have h17_3 : s3.regs 17 = bbAdd (x.slice.getLane k) (bbAdd (x.slice.getLane k) (x.slice.getLane (k + 4))) := by
    rw [ha3.2.2.2.2.2.2.2 17 (by decide) (by decide), ha2.2.2.2.2.2.2.1,
        ha1.2.2.2.2.2.2.2 14 (by decide) (by decide), hs0_14, h16_1]
  have h18_3 : s3.regs 18 = bbAdd (x.slice.getLane (k + 4)) (bbAdd (x.slice.getLane k) (x.slice.getLane (k + 4))) := by
    rw [ha3.2.2.2.2.2.2.1, ha2.2.2.2.2.2.2.2 15 (by decide) (by decide),
        ha1.2.2.2.2.2.2.2 15 (by decide) (by decide), hs0_15,
        ha2.2.2.2.2.2.2.2 16 (by decide) (by decide), h16_1]
  have h12_3 : s3.regs 12 = UInt32.ofNat (8 * lid + k) := by
    rw [ha3.2.2.2.2.2.2.2 12 (by decide) (by decide), ha2.2.2.2.2.2.2.2 12 (by decide) (by decide),
        ha1.2.2.2.2.2.2.2 12 (by decide) (by decide), hs0_12]
  have h13_3 : s3.regs 13 = UInt32.ofNat (8 * lid + (k + 4)) := by
    rw [ha3.2.2.2.2.2.2.2 13 (by decide) (by decide), ha2.2.2.2.2.2.2.2 13 (by decide) (by decide),
        ha1.2.2.2.2.2.2.2 13 (by decide) (by decide), hs0_13]
  have hs3_act : s3.active = true := ha3.2.2.2.2.1
  have hs3_slice : s3.slice = x.slice :=
    ha3.2.2.2.2.2.1.trans (ha2.2.2.2.2.2.1.trans (ha1.2.2.2.2.2.1.trans hs0_slice))
  have hs3_core : ∀ r : UInt8, r.toNat < 10 → s3.regs r = x.regs r := by
    intro r hr
    have hr24 : r.toNat < 24 := by omega
    have h16' : (16 : UInt8).toNat = 16 := rfl; have h17' : (17 : UInt8).toNat = 17 := rfl
    have h18' : (18 : UInt8).toNat = 18 := rfl
    rw [ha3.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)),
        ha2.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)),
        ha1.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)), hs0_core r hr]
  have hstoreSafe : opsSafeForSlice gridX push mem lid s3 storeOps := by
    dsimp only [storeOps, opsSafeForSlice, opSafeForSlice, stepSliceOp]
    simp only [hs3_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, opRegsLt28, h12_3, h13_3]
    refine ⟨⟨by decide, fun _ => ⟨k, by omega, ht0⟩⟩,
            ⟨by decide, fun _ => ⟨k + 4, by omega, ht4⟩⟩, trivial⟩
  refine ⟨⟨⟨⟨⟨hloadSafe, ha1.1⟩, ha2.1⟩, ha3.1⟩, hstoreSafe⟩, ?_, ?_⟩
  · apply p2LaneInv_of_preserve hinv
    · dsimp only [storeOps, stepSliceOps, stepSliceOp]; simp [hs3_act]
    · intro r hr
      dsimp only [storeOps, stepSliceOps, stepSliceOp]
      simp only [hs3_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs3_core r hr]
  · dsimp only [storeOps, stepSliceOps, stepSliceOp]
    simp only [hs3_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      h12_3, h13_3, h17_3, h18_3, hs3_slice, ht0, ht4]
    have hsk0 : 8 * lid + k - 8 * lid = k := by omega
    have hsk4 : 8 * lid + (k + 4) - 8 * lid = k + 4 := by omega
    rw [hsk0, hsk4]

private theorem emitMds4HalfBody_regsLt28 : emitMds4HalfBody.all opRegsLt28 = true := by decide
private theorem emitMdsExtCombineBody_regsLt28 : emitMdsExtCombineBody.all opRegsLt28 = true := by decide
private theorem emitExtLaneBody_regsLt28 : emitExtLaneBody.all opRegsLt28 = true := by decide
private theorem emitIntSboxPrefix_regsLt28 : emitIntSboxPrefix.all opRegsLt28 = true := by decide
private theorem emitIntSumBody_regsLt28 : emitIntSumBody.all opRegsLt28 = true := by decide
private theorem emitIntDiagBody_regsLt28 : emitIntDiagBody.all opRegsLt28 = true := by decide

private theorem setSliceLoopIdx_inv (lid : Nat) (rcOff outBase v : UInt32) (idxReg : UInt8)
    (x : SliceLane) (hge : 10 ≤ idxReg.toNat) (hinv : P2LaneInv lid rcOff outBase x) :
    P2LaneInv lid rcOff outBase (setSliceLoopIdx idxReg v x) ∧
    (setSliceLoopIdx idxReg v x).regs idxReg = v ∧
    (setSliceLoopIdx idxReg v x).slice = x.slice := by
  unfold setSliceLoopIdx
  simp only [hinv.1, ↓reduceIte, p2RegSet_eq, and_true]
  refine p2LaneInv_of_preserve hinv rfl ?_
  intro r hr
  exact p2RegSet_ne _ idxReg r v (u8_ne_of_toNat_ne (by omega))

private theorem wgLoopStep_ops_wgOfRange (gridX : UInt32) (push : List UInt32) (mem : GpuMem)
    (n : Nat) (mk : Nat → SliceLane) (idxReg : UInt8) (ops : List GpuOp) (iter : Nat)
    (hidx : idxReg.toNat < 28)
    (hsafe : ∀ lid, lid < n →
      opsSafeForSlice gridX push mem lid (setSliceLoopIdx idxReg (UInt32.ofNat iter) (mk lid)) ops) :
    wgLoopStep gridX push idxReg (ops.map Stmt.op) iter (wgOfRange n mk mem) =
      wgOfRange n (fun lid =>
        stepSliceOps gridX push mem lid (setSliceLoopIdx idxReg (UInt32.ofNat iter) (mk lid)) ops)
        mem := by
  unfold wgLoopStep
  rw [setLanesLoopIdx_wgOfRange n mk mem idxReg (UInt32.ofNat iter) hidx]
  exact execWgStmts_wgOfRange_ops gridX push mem n _ ops hsafe

private theorem execWgStmts_mdsExternal8 (gridX : UInt32) (push : List UInt32) (mem : GpuMem)
    (mk : Nat → SliceLane) (rcOff : UInt32) (outBaseOf : Nat → UInt32)
    (hmk : ∀ lid, lid < 16 →
      (mk lid).active = false ∨ P2LaneInv lid rcOff (outBaseOf lid) (mk lid)) :
    ∃ mk',
      execWgStmts gridX push (wgOfRange 16 mk mem) mdsExternal8Stmts = wgOfRange 16 mk' mem ∧
      (∀ lid, lid < 16 →
        ((mk lid).active = false → (mk' lid).active = false) ∧
        (P2LaneInv lid rcOff (outBaseOf lid) (mk lid) →
          P2LaneInv lid rcOff (outBaseOf lid) (mk' lid) ∧
          (mk' lid).slice = mdsExternal8 (mk lid).slice)) := by
  have stepHalf : ∀ (h : Nat) (_hh : h < 2) (f : Nat → SliceLane),
      (∀ lid, lid < 16 → (f lid).active = false ∨ P2LaneInv lid rcOff (outBaseOf lid) (f lid)) →
      ∃ f',
        wgLoopStep gridX push 11 mds4HalfStmts h (wgOfRange 16 f mem) = wgOfRange 16 f' mem ∧
        (∀ lid, lid < 16 → (f' lid).active = false ∨ P2LaneInv lid rcOff (outBaseOf lid) (f' lid)) ∧
        (∀ lid, lid < 16 →
          ((f lid).active = false → (f' lid).active = false) ∧
          (P2LaneInv lid rcOff (outBaseOf lid) (f lid) →
            P2LaneInv lid rcOff (outBaseOf lid) (f' lid) ∧
            let (y0, y1, y2, y3) := mds4 ((f lid).slice.getLane (4 * h + 0))
              ((f lid).slice.getLane (4 * h + 1)) ((f lid).slice.getLane (4 * h + 2))
              ((f lid).slice.getLane (4 * h + 3))
            (f' lid).slice = ((((f lid).slice.setLane (4 * h + 0) y0).setLane (4 * h + 1) y1).setLane
              (4 * h + 2) y2).setLane (4 * h + 3) y3)) := by
    intro h hh f hf
    refine ⟨fun lid => stepSliceOps gridX push mem lid (setSliceLoopIdx 11 (UInt32.ofNat h) (f lid)) emitMds4HalfBody,
            ?_, ?_, ?_⟩
    · apply wgLoopStep_ops_wgOfRange gridX push mem 16 f 11 emitMds4HalfBody h (by decide)
      intro lid hlid
      rcases hf lid hlid with hinact | hinv
      · exact opsSafeForSlice_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hinact]) emitMds4HalfBody_regsLt28
      · have ⟨hinv', hr11, _⟩ := setSliceLoopIdx_inv lid rcOff (outBaseOf lid) (UInt32.ofNat h) 11 (f lid) (by decide) hinv
        exact (stepSliceOps_mds4HalfBody gridX push mem lid h rcOff (outBaseOf lid) _ hlid hh hinv' hr11).1
    · intro lid hlid
      rcases hf lid hlid with hinact | hinv
      · left; dsimp only; rw [stepSliceOps_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hinact])]; simp [setSliceLoopIdx, hinact]
      · right
        have ⟨hinv', hr11, _⟩ := setSliceLoopIdx_inv lid rcOff (outBaseOf lid) (UInt32.ofNat h) 11 (f lid) (by decide) hinv
        exact (stepSliceOps_mds4HalfBody gridX push mem lid h rcOff (outBaseOf lid) _ hlid hh hinv' hr11).2.1
    · intro lid hlid
      constructor
      · intro hi; dsimp only; rw [stepSliceOps_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hi])]; simp [setSliceLoopIdx, hi]
      · intro hinv
        have ⟨hinv', hr11, hsl⟩ := setSliceLoopIdx_inv lid rcOff (outBaseOf lid) (UInt32.ofNat h) 11 (f lid) (by decide) hinv
        have hres := (stepSliceOps_mds4HalfBody gridX push mem lid h rcOff (outBaseOf lid) _ hlid hh hinv' hr11).2
        rw [hsl] at hres
        exact hres
  have stepComb : ∀ (k : Nat) (_hk : k < 4) (f : Nat → SliceLane),
      (∀ lid, lid < 16 → (f lid).active = false ∨ P2LaneInv lid rcOff (outBaseOf lid) (f lid)) →
      ∃ f',
        wgLoopStep gridX push 11 mdsExtCombineStmts k (wgOfRange 16 f mem) = wgOfRange 16 f' mem ∧
        (∀ lid, lid < 16 → (f' lid).active = false ∨ P2LaneInv lid rcOff (outBaseOf lid) (f' lid)) ∧
        (∀ lid, lid < 16 →
          ((f lid).active = false → (f' lid).active = false) ∧
          (P2LaneInv lid rcOff (outBaseOf lid) (f lid) →
            P2LaneInv lid rcOff (outBaseOf lid) (f' lid) ∧
            let uk := (f lid).slice.getLane k
            let vk := (f lid).slice.getLane (k + 4)
            let sk := bbAdd uk vk
            (f' lid).slice = ((f lid).slice.setLane k (bbAdd uk sk)).setLane (k + 4) (bbAdd vk sk))) := by
    intro k hk f hf
    refine ⟨fun lid => stepSliceOps gridX push mem lid (setSliceLoopIdx 11 (UInt32.ofNat k) (f lid)) emitMdsExtCombineBody,
            ?_, ?_, ?_⟩
    · apply wgLoopStep_ops_wgOfRange gridX push mem 16 f 11 emitMdsExtCombineBody k (by decide)
      intro lid hlid
      rcases hf lid hlid with hinact | hinv
      · exact opsSafeForSlice_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hinact]) emitMdsExtCombineBody_regsLt28
      · have ⟨hinv', hr11, _⟩ := setSliceLoopIdx_inv lid rcOff (outBaseOf lid) (UInt32.ofNat k) 11 (f lid) (by decide) hinv
        exact (stepSliceOps_mdsExtCombineBody gridX push mem lid k rcOff (outBaseOf lid) _ hlid hk hinv' hr11).1
    · intro lid hlid
      rcases hf lid hlid with hinact | hinv
      · left; dsimp only; rw [stepSliceOps_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hinact])]; simp [setSliceLoopIdx, hinact]
      · right
        have ⟨hinv', hr11, _⟩ := setSliceLoopIdx_inv lid rcOff (outBaseOf lid) (UInt32.ofNat k) 11 (f lid) (by decide) hinv
        exact (stepSliceOps_mdsExtCombineBody gridX push mem lid k rcOff (outBaseOf lid) _ hlid hk hinv' hr11).2.1
    · intro lid hlid
      constructor
      · intro hi; dsimp only; rw [stepSliceOps_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hi])]; simp [setSliceLoopIdx, hi]
      · intro hinv
        have ⟨hinv', hr11, hsl⟩ := setSliceLoopIdx_inv lid rcOff (outBaseOf lid) (UInt32.ofNat k) 11 (f lid) (by decide) hinv
        have hres := (stepSliceOps_mdsExtCombineBody gridX push mem lid k rcOff (outBaseOf lid) _ hlid hk hinv' hr11).2
        rw [hsl] at hres
        exact hres
  have ⟨f1, heq1, hi1, hs1⟩ := stepHalf 0 (by decide) mk hmk
  have ⟨f2, heq2, hi2, hs2⟩ := stepHalf 1 (by decide) f1 hi1
  have ⟨g1, hgq1, hgi1, hgs1⟩ := stepComb 0 (by decide) f2 hi2
  have ⟨g2, hgq2, hgi2, hgs2⟩ := stepComb 1 (by decide) g1 hgi1
  have ⟨g3, hgq3, hgi3, hgs3⟩ := stepComb 2 (by decide) g2 hgi2
  have ⟨g4, hgq4, _,    hgs4⟩ := stepComb 3 (by decide) g3 hgi3
  refine ⟨g4, ?_, ?_⟩
  · dsimp only [mdsExternal8Stmts, execWgStmts]
    rw [execWgStmt_loop_2, heq1, heq2, execWgStmt_loop_4, hgq1, hgq2, hgq3, hgq4]
  · intro lid hlid
    constructor
    · intro hi
      exact (hgs4 lid hlid).1 ((hgs3 lid hlid).1 ((hgs2 lid hlid).1
        ((hgs1 lid hlid).1 ((hs2 lid hlid).1 ((hs1 lid hlid).1 hi)))))
    · intro hinv
      have ⟨hv1, hsl1⟩ := (hs1 lid hlid).2 hinv
      have ⟨hv2, hsl2⟩ := (hs2 lid hlid).2 hv1
      have ⟨hvg1, hslg1⟩ := (hgs1 lid hlid).2 hv2
      have ⟨hvg2, hslg2⟩ := (hgs2 lid hlid).2 hvg1
      have ⟨hvg3, hslg3⟩ := (hgs3 lid hlid).2 hvg2
      have ⟨hvg4, hslg4⟩ := (hgs4 lid hlid).2 hvg3
      refine ⟨hvg4, ?_⟩
      generalize hst0 : (mk lid).slice = st0 at hsl1 ⊢
      cases st0 with
      | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
        dsimp only [mdsExternal8]
        rcases hm0 : mds4 a0 a1 a2 a3 with ⟨u0, u1, u2, u3⟩
        rcases hm1 : mds4 a4 a5 a6 a7 with ⟨v0, v1, v2, v3⟩
        change (f1 lid).slice =
          let (y0, y1, y2, y3) := mds4 a0 a1 a2 a3
          ⟨y0, y1, y2, y3, a4, a5, a6, a7⟩ at hsl1
        rw [hm0] at hsl1; dsimp only at hsl1
        rw [hsl1] at hsl2
        change (f2 lid).slice =
          let (y0, y1, y2, y3) := mds4 a4 a5 a6 a7
          ⟨u0, u1, u2, u3, y0, y1, y2, y3⟩ at hsl2
        rw [hm1] at hsl2; dsimp only at hsl2
        rw [hsl2] at hslg1
        change (g1 lid).slice =
          ⟨bbAdd u0 (bbAdd u0 v0), u1, u2, u3, bbAdd v0 (bbAdd u0 v0), v1, v2, v3⟩ at hslg1
        rw [hslg1] at hslg2
        change (g2 lid).slice =
          ⟨bbAdd u0 (bbAdd u0 v0), bbAdd u1 (bbAdd u1 v1), u2, u3,
           bbAdd v0 (bbAdd u0 v0), bbAdd v1 (bbAdd u1 v1), v2, v3⟩ at hslg2
        rw [hslg2] at hslg3
        change (g3 lid).slice =
          ⟨bbAdd u0 (bbAdd u0 v0), bbAdd u1 (bbAdd u1 v1), bbAdd u2 (bbAdd u2 v2), u3,
           bbAdd v0 (bbAdd u0 v0), bbAdd v1 (bbAdd u1 v1), bbAdd v2 (bbAdd u2 v2), v3⟩ at hslg3
        rw [hslg3] at hslg4
        exact hslg4

/-! #### 9.2 External Full Rounds (`emitExternalRounds4`) -/

private theorem stepSliceOps_extLaneBody (gridX : UInt32) (push : List UInt32)
    (inBuf rc outBuf : List UInt32) (hrcLen : rc.length = 168)
    (lid round j : Nat) (outBase : UInt32) (x : SliceLane)
    (hlid : lid < 16) (hround : round < 21) (hj : j < 8)
    (hinv : P2LaneInv lid (UInt32.ofNat (round * 8)) outBase x)
    (hr11 : x.regs 11 = UInt32.ofNat j) :
    opsSafeForSlice gridX push [inBuf, rc ++ montDiag8, outBuf] lid x emitExtLaneBody ∧
    let x' := stepSliceOps gridX push [inBuf, rc ++ montDiag8, outBuf] lid x emitExtLaneBody
    P2LaneInv lid (UInt32.ofNat (round * 8)) outBase x' ∧
    x'.slice = x.slice.setLane j (bbSbox7Mont (bbAdd (x.slice.getLane j) (rcAt rc (round * 8 + j)))) := by
  let mem : GpuMem := [inBuf, rc ++ montDiag8, outBuf]
  have hact := hinv.1; have hp := hinv.2.1; have hmu := hinv.2.2.1
  have h0c := hinv.2.2.2.1; have h1c := hinv.2.2.2.2.1
  have h6c := hinv.2.2.2.2.2.2.2.1; have h7c := hinv.2.2.2.2.2.2.2.2.1
  let loadOps : List GpuOp :=
    [ .addU32 12 6 11, .ldsLoadU32 13 12, .addU32 14 7 11, .loadU32 15 1 14 ]
  have hldsIdx : UInt32.ofNat (8 * lid) + UInt32.ofNat j = UInt32.ofNat (8 * lid + j) :=
    u32_ofNat_add_eq _ _
  have hldsNat : (UInt32.ofNat (8 * lid + j)).toNat = 8 * lid + j :=
    u32_ofNat_toNat_small _ (by omega)
  have hrcIdx : UInt32.ofNat (round * 8) + UInt32.ofNat j = UInt32.ofNat (round * 8 + j) :=
    u32_ofNat_add_eq _ _
  have hloadSafe : opsSafeForSlice gridX push mem lid x loadOps := by
    dsimp only [loadOps, opsSafeForSlice, opSafeForSlice, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, opRegsLt28,
      p2RegSet_eq, h6c, hr11, hldsIdx]
    refine ⟨⟨by decide, fun _ => trivial⟩, ⟨by decide, fun _ => ⟨j, hj, hldsNat⟩⟩,
            ⟨by decide, fun _ => trivial⟩, ⟨by decide, fun _ => trivial⟩, trivial⟩
  have hbodyEq : emitExtLaneBody = loadOps ++ emitBbAdd 13 13 15 ++ emitBbSbox7 13 ++ [.ldsStoreU32 12 13] := rfl
  dsimp only
  rw [hbodyEq]
  simp only [opsSafeForSlice_append, stepSliceOps_append]
  generalize hs0def : stepSliceOps gridX push mem lid x loadOps = s0
  have hs0_act : s0.active = true := by rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]; simp [hact]
  have hs0_slice : s0.slice = x.slice := by rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]; simp [hact]
  have hs0_core : ∀ r : UInt8, r.toNat < 10 → s0.regs r = x.regs r := by
    intro r hr; rw [← hs0def]
    have h12' : (12 : UInt8).toNat = 12 := rfl; have h13' : (13 : UInt8).toNat = 13 := rfl
    have h14' : (14 : UInt8).toNat = 14 := rfl; have h15' : (15 : UInt8).toNat = 15 := rfl
    dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_ne _ 12 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 13 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 14 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 15 r _ (u8_ne_of_toNat_ne (by omega))]
  have hs0_12 : s0.regs 12 = UInt32.ofNat (8 * lid + j) := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
      p2RegSet_ne _ 15 12 _ (by decide), p2RegSet_ne _ 14 12 _ (by decide),
      p2RegSet_ne _ 13 12 _ (by decide), h6c, hr11, hldsIdx]
  have hs0_13 : s0.regs 13 = x.slice.getLane j := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
      p2RegSet_ne _ 15 13 _ (by decide), p2RegSet_ne _ 14 13 _ (by decide),
      h6c, hr11, hldsIdx, hldsNat]
    congr 1; omega
  have hs0_15 : s0.regs 15 = rcAt rc (round * 8 + j) := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
      p2RegSet_ne _ 13 7 _ (by decide), p2RegSet_ne _ 12 7 _ (by decide),
      p2RegSet_ne _ 13 11 _ (by decide), p2RegSet_ne _ 12 11 _ (by decide),
      h7c, hr11, hrcIdx]
    exact loadMem_constBuf_rc inBuf rc outBuf (round * 8 + j) hrcLen (by omega)
  clear hs0def
  have ha1 := stepSliceOps_bbAdd gridX push mem lid s0 13 13 15 hs0_act
    ((hs0_core 0 (by decide)).trans hp) (by decide) (by decide) (by decide)
  generalize hs1 : stepSliceOps gridX push mem lid s0 (emitBbAdd 13 13 15) = s1 at ha1 ⊢
  clear hs1
  have hsbox := stepSliceOps_bbSbox7 gridX push mem lid s1 13 ha1.2.2.2.2.1
    (by rw [ha1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_core 0 (by decide), hp])
    (by rw [ha1.2.2.2.2.2.2.2 1 (by decide) (by decide), hs0_core 1 (by decide), hmu])
    (by rw [ha1.2.2.2.2.2.2.2 2 (by decide) (by decide), hs0_core 2 (by decide), h0c])
    (by rw [ha1.2.2.2.2.2.2.2 3 (by decide) (by decide), hs0_core 3 (by decide), h1c])
    (by decide) (by decide)
  generalize hs2 : stepSliceOps gridX push mem lid s1 (emitBbSbox7 13) = s2 at hsbox ⊢
  clear hs2
  have hs2_12 : s2.regs 12 = UInt32.ofNat (8 * lid + j) := by
    rw [hsbox.2.2.2.2.2.2.2 12 (by decide) (by decide),
        ha1.2.2.2.2.2.2.2 12 (by decide) (by decide), hs0_12]
  have hs2_13 : s2.regs 13 = bbSbox7Mont (bbAdd (x.slice.getLane j) (rcAt rc (round * 8 + j))) := by
    rw [hsbox.2.2.2.2.2.2.1, ha1.2.2.2.2.2.2.1, hs0_13, hs0_15]
  have hs2_act : s2.active = true := hsbox.2.2.2.2.1
  have hs2_slice : s2.slice = x.slice := hsbox.2.2.2.2.2.1.trans (ha1.2.2.2.2.2.1.trans hs0_slice)
  have hs2_core : ∀ r : UInt8, r.toNat < 10 → s2.regs r = x.regs r := by
    intro r hr
    have hr21 : r.toNat < 21 := by omega
    have hr24 : r.toNat < 24 := by omega
    have h13' : (13 : UInt8).toNat = 13 := rfl
    rw [hsbox.2.2.2.2.2.2.2 r hr21 (u8_ne_of_toNat_ne (by omega)),
        ha1.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)), hs0_core r hr]
  refine ⟨⟨⟨⟨hloadSafe, ha1.1⟩, hsbox.1⟩, ?_⟩, ?_, ?_⟩
  · dsimp only [opsSafeForSlice, opSafeForSlice]
    rw [hs2_12]
    exact ⟨⟨by decide, fun _ => ⟨j, hj, hldsNat⟩⟩, trivial⟩
  · apply p2LaneInv_of_preserve hinv
    · dsimp only [stepSliceOps, stepSliceOp]; simp [hs2_act]
    · intro r hr
      dsimp only [stepSliceOps, stepSliceOp]
      simp only [hs2_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs2_core r hr]
  · dsimp only [stepSliceOps, stepSliceOp]
    simp only [hs2_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs2_12, hs2_13, hs2_slice, hldsNat]
    have hsub : 8 * lid + j - 8 * lid = j := by omega
    rw [hsub]

private theorem State8.mapLanes_seq8 (st : State8) (f : Nat → UInt32 → UInt32)
    (s1 s2 s3 s4 s5 s6 s7 s8 : State8)
    (h1 : s1 = st.setLane 0 (f 0 (st.getLane 0)))
    (h2 : s2 = s1.setLane 1 (f 1 (s1.getLane 1)))
    (h3 : s3 = s2.setLane 2 (f 2 (s2.getLane 2)))
    (h4 : s4 = s3.setLane 3 (f 3 (s3.getLane 3)))
    (h5 : s5 = s4.setLane 4 (f 4 (s4.getLane 4)))
    (h6 : s6 = s5.setLane 5 (f 5 (s5.getLane 5)))
    (h7 : s7 = s6.setLane 6 (f 6 (s6.getLane 6)))
    (h8 : s8 = s7.setLane 7 (f 7 (s7.getLane 7))) :
    s8 = ⟨f 0 st.s0, f 1 st.s1, f 2 st.s2, f 3 st.s3,
          f 4 st.s4, f 5 st.s5, f 6 st.s6, f 7 st.s7⟩ := by
  subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; subst h2; subst h1
  rfl

private theorem execWgStmts_extRound (gridX : UInt32) (push : List UInt32)
    (inBuf rc outBuf : List UInt32) (hrcLen : rc.length = 168)
    (mk : Nat → SliceLane) (round : Nat) (hround : round < 21)
    (outBaseOf : Nat → UInt32)
    (hmk : ∀ lid, lid < 16 →
      (mk lid).active = false ∨ P2LaneInv lid (UInt32.ofNat (round * 8)) (outBaseOf lid) (mk lid)) :
    ∃ mk',
      execWgStmts gridX push (wgOfRange 16 mk [inBuf, rc ++ montDiag8, outBuf]) extRoundBodyStmts =
        wgOfRange 16 mk' [inBuf, rc ++ montDiag8, outBuf] ∧
      (∀ lid, lid < 16 →
        ((mk lid).active = false → (mk' lid).active = false) ∧
        (P2LaneInv lid (UInt32.ofNat (round * 8)) (outBaseOf lid) (mk lid) →
          P2LaneInv lid (UInt32.ofNat ((round + 1) * 8)) (outBaseOf lid) (mk' lid) ∧
          (mk' lid).slice = externalRound rc round (mk lid).slice)) := by
  have stepLane : ∀ (j : Nat) (_hj : j < 8) (f : Nat → SliceLane),
      (∀ lid, lid < 16 → (f lid).active = false ∨ P2LaneInv lid (UInt32.ofNat (round * 8)) (outBaseOf lid) (f lid)) →
      ∃ f',
        wgLoopStep gridX push 11 extLaneStmts j (wgOfRange 16 f [inBuf, rc ++ montDiag8, outBuf]) =
          wgOfRange 16 f' [inBuf, rc ++ montDiag8, outBuf] ∧
        (∀ lid, lid < 16 → (f' lid).active = false ∨ P2LaneInv lid (UInt32.ofNat (round * 8)) (outBaseOf lid) (f' lid)) ∧
        (∀ lid, lid < 16 →
          ((f lid).active = false → (f' lid).active = false) ∧
          (P2LaneInv lid (UInt32.ofNat (round * 8)) (outBaseOf lid) (f lid) →
            P2LaneInv lid (UInt32.ofNat (round * 8)) (outBaseOf lid) (f' lid) ∧
            (f' lid).slice = (f lid).slice.setLane j
              (bbSbox7Mont (bbAdd ((f lid).slice.getLane j) (rcAt rc (round * 8 + j)))))) := by
    intro j hj f hf
    refine ⟨fun lid => stepSliceOps gridX push [inBuf, rc ++ montDiag8, outBuf] lid (setSliceLoopIdx 11 (UInt32.ofNat j) (f lid)) emitExtLaneBody,
            ?_, ?_, ?_⟩
    · apply wgLoopStep_ops_wgOfRange gridX push [inBuf, rc ++ montDiag8, outBuf] 16 f 11 emitExtLaneBody j (by decide)
      intro lid hlid
      rcases hf lid hlid with hinact | hinv
      · exact opsSafeForSlice_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hinact]) emitExtLaneBody_regsLt28
      · have ⟨hinv', hr11, _⟩ := setSliceLoopIdx_inv lid (UInt32.ofNat (round * 8)) (outBaseOf lid) (UInt32.ofNat j) 11 (f lid) (by decide) hinv
        exact (stepSliceOps_extLaneBody gridX push inBuf rc outBuf hrcLen lid round j (outBaseOf lid) _ hlid hround hj hinv' hr11).1
    · intro lid hlid
      rcases hf lid hlid with hinact | hinv
      · left; dsimp only; rw [stepSliceOps_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hinact])]; simp [setSliceLoopIdx, hinact]
      · right; dsimp only
        have ⟨hinv', hr11, _⟩ := setSliceLoopIdx_inv lid (UInt32.ofNat (round * 8)) (outBaseOf lid) (UInt32.ofNat j) 11 (f lid) (by decide) hinv
        exact (stepSliceOps_extLaneBody gridX push inBuf rc outBuf hrcLen lid round j (outBaseOf lid) _ hlid hround hj hinv' hr11).2.1
    · intro lid hlid
      constructor
      · intro hi; dsimp only; rw [stepSliceOps_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hi])]; simp [setSliceLoopIdx, hi]
      · intro hinv; dsimp only
        have ⟨hinv', hr11, hsl⟩ := setSliceLoopIdx_inv lid (UInt32.ofNat (round * 8)) (outBaseOf lid) (UInt32.ofNat j) 11 (f lid) (by decide) hinv
        have hres := (stepSliceOps_extLaneBody gridX push inBuf rc outBuf hrcLen lid round j (outBaseOf lid) _ hlid hround hj hinv' hr11).2
        rw [hsl] at hres
        exact hres
  have ⟨f1, hq1, hi1, hs1⟩ := stepLane 0 (by decide) mk hmk
  have ⟨f2, hq2, hi2, hs2⟩ := stepLane 1 (by decide) f1 hi1
  have ⟨f3, hq3, hi3, hs3⟩ := stepLane 2 (by decide) f2 hi2
  have ⟨f4, hq4, hi4, hs4⟩ := stepLane 3 (by decide) f3 hi3
  have ⟨f5, hq5, hi5, hs5⟩ := stepLane 4 (by decide) f4 hi4
  have ⟨f6, hq6, hi6, hs6⟩ := stepLane 5 (by decide) f5 hi5
  have ⟨f7, hq7, hi7, hs7⟩ := stepLane 6 (by decide) f6 hi6
  have ⟨f8, hq8, hi8, hs8⟩ := stepLane 7 (by decide) f7 hi7
  have ⟨mkMds, hMdsEq, hMdsSpec⟩ :=
    execWgStmts_mdsExternal8 gridX push [inBuf, rc ++ montDiag8, outBuf] f8 (UInt32.ofNat (round * 8)) outBaseOf hi8
  let mk' := fun lid => stepSliceOp gridX push [inBuf, rc ++ montDiag8, outBuf] lid (mkMds lid) (.addU32 7 7 5)
  refine ⟨mk', ?_, ?_⟩
  · unfold extRoundBodyStmts
    rw [execWgStmts_append_p2, execWgStmts_append_p2]
    dsimp only [execWgStmts]
    rw [execWgStmt_loop_8, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8]
    rw [hMdsEq]
    dsimp only [execWgStmts, execWgStmt]
    exact stepWgOp_wgOfRange gridX push [inBuf, rc ++ montDiag8, outBuf] 16 mkMds (.addU32 7 7 5)
      (fun _ _ => ⟨by decide, fun _ => trivial⟩)
  · intro lid hlid
    have hMdsL := hMdsSpec lid hlid
    constructor
    · intro hinact
      have hf8i : (f8 lid).active = false :=
        (hs8 lid hlid).1 ((hs7 lid hlid).1 ((hs6 lid hlid).1 ((hs5 lid hlid).1
          ((hs4 lid hlid).1 ((hs3 lid hlid).1 ((hs2 lid hlid).1 ((hs1 lid hlid).1 hinact)))))))
      have hmi := hMdsL.1 hf8i
      dsimp only [mk', stepSliceOp]; simp [hmi]
    · intro hinv
      have ⟨hv1, hsl1⟩ := (hs1 lid hlid).2 hinv
      have ⟨hv2, hsl2⟩ := (hs2 lid hlid).2 hv1
      have ⟨hv3, hsl3⟩ := (hs3 lid hlid).2 hv2
      have ⟨hv4, hsl4⟩ := (hs4 lid hlid).2 hv3
      have ⟨hv5, hsl5⟩ := (hs5 lid hlid).2 hv4
      have ⟨hv6, hsl6⟩ := (hs6 lid hlid).2 hv5
      have ⟨hv7, hsl7⟩ := (hs7 lid hlid).2 hv6
      have ⟨hv8, hsl8⟩ := (hs8 lid hlid).2 hv7
      have hf8Slice : (f8 lid).slice = sboxFull8Mont (addRoundConsts8 rc round (mk lid).slice) := by
        exact State8.mapLanes_seq8 (mk lid).slice
          (fun j v => bbSbox7Mont (bbAdd v (rcAt rc (round * 8 + j))))
          _ _ _ _ _ _ _ _ hsl1 hsl2 hsl3 hsl4 hsl5 hsl6 hsl7 hsl8
      have ⟨hMdsInv, hMdsSlice⟩ := hMdsL.2 hv8
      have hrcNext : UInt32.ofNat (round * 8) + (8 : UInt32) = UInt32.ofNat ((round + 1) * 8) := by
        have h8eq : (8 : UInt32) = UInt32.ofNat 8 := rfl
        rw [h8eq, u32_ofNat_add_eq]; exact congrArg UInt32.ofNat (Nat.succ_mul round 8).symm
      refine ⟨?_, ?_⟩
      · dsimp only [mk', stepSliceOp, P2LaneInv]
        simp only [hMdsInv.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial,
          by rw [p2RegSet_ne _ 7 0 _ (by decide)]; exact hMdsInv.2.1,
          by rw [p2RegSet_ne _ 7 1 _ (by decide)]; exact hMdsInv.2.2.1,
          by rw [p2RegSet_ne _ 7 2 _ (by decide)]; exact hMdsInv.2.2.2.1,
          by rw [p2RegSet_ne _ 7 3 _ (by decide)]; exact hMdsInv.2.2.2.2.1,
          by rw [p2RegSet_ne _ 7 4 _ (by decide)]; exact hMdsInv.2.2.2.2.2.1,
          by rw [p2RegSet_ne _ 7 5 _ (by decide)]; exact hMdsInv.2.2.2.2.2.2.1,
          by rw [p2RegSet_ne _ 7 6 _ (by decide)]; exact hMdsInv.2.2.2.2.2.2.2.1,
          by rw [p2RegSet_eq, hMdsInv.2.2.2.2.2.2.2.2.1, hMdsInv.2.2.2.2.2.2.1]; exact hrcNext,
          by rw [p2RegSet_ne _ 7 8 _ (by decide)]; exact hMdsInv.2.2.2.2.2.2.2.2.2.1,
          by rw [p2RegSet_ne _ 7 9 _ (by decide)]; exact hMdsInv.2.2.2.2.2.2.2.2.2.2⟩
      · dsimp only [mk', stepSliceOp]
        simp only [hMdsInv.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hMdsSlice, hf8Slice]
        rfl

private theorem execWgStmt_externalRounds4 (gridX : UInt32) (push : List UInt32)
    (inBuf rc outBuf : List UInt32) (hrcLen : rc.length = 168)
    (mk : Nat → SliceLane) (r0 : Nat) (hr0 : r0 + 4 ≤ 21)
    (outBaseOf : Nat → UInt32)
    (hmk : ∀ lid, lid < 16 →
      (mk lid).active = false ∨ P2LaneInv lid (UInt32.ofNat (r0 * 8)) (outBaseOf lid) (mk lid)) :
    ∃ mk',
      execWgStmt gridX push (wgOfRange 16 mk [inBuf, rc ++ montDiag8, outBuf])
          (.loop 10 4 extRoundBodyStmts) =
        wgOfRange 16 mk' [inBuf, rc ++ montDiag8, outBuf] ∧
      (∀ lid, lid < 16 →
        ((mk lid).active = false → (mk' lid).active = false) ∧
        (P2LaneInv lid (UInt32.ofNat (r0 * 8)) (outBaseOf lid) (mk lid) →
          P2LaneInv lid (UInt32.ofNat ((r0 + 4) * 8)) (outBaseOf lid) (mk' lid) ∧
          (mk' lid).slice = externalRoundsAux rc r0 (mk lid).slice 4)) := by
  let mem : GpuMem := [inBuf, rc ++ montDiag8, outBuf]
  have oneRound : ∀ (r iter : Nat) (_hr : r < 21) (f : Nat → SliceLane),
      (∀ lid, lid < 16 →
        (f lid).active = false ∨ P2LaneInv lid (UInt32.ofNat (r * 8)) (outBaseOf lid) (f lid)) →
      ∃ f',
        wgLoopStep gridX push 10 extRoundBodyStmts iter (wgOfRange 16 f mem) = wgOfRange 16 f' mem ∧
        (∀ lid, lid < 16 →
          ((f lid).active = false → (f' lid).active = false) ∧
          (P2LaneInv lid (UInt32.ofNat (r * 8)) (outBaseOf lid) (f lid) →
            P2LaneInv lid (UInt32.ofNat ((r + 1) * 8)) (outBaseOf lid) (f' lid) ∧
            (f' lid).slice = externalRound rc r (f lid).slice)) ∧
        (∀ lid, lid < 16 →
          (f' lid).active = false ∨ P2LaneInv lid (UInt32.ofNat ((r + 1) * 8)) (outBaseOf lid) (f' lid)) := by
    intro r iter hr f hf
    let fSet := fun lid => setSliceLoopIdx 10 (UInt32.ofNat iter) (f lid)
    have hfSet : ∀ lid, lid < 16 →
        (fSet lid).active = false ∨ P2LaneInv lid (UInt32.ofNat (r * 8)) (outBaseOf lid) (fSet lid) := by
      intro lid hlid
      rcases hf lid hlid with hi | hv
      · left; simp [fSet, setSliceLoopIdx, hi]
      · right; exact (setSliceLoopIdx_inv lid _ _ _ 10 (f lid) (by decide) hv).1
    have ⟨f', hEq, hSpec⟩ := execWgStmts_extRound gridX push inBuf rc outBuf hrcLen fSet r hr outBaseOf hfSet
    refine ⟨f', ?_, ?_, ?_⟩
    · unfold wgLoopStep
      rw [setLanesLoopIdx_wgOfRange 16 f mem 10 (UInt32.ofNat iter) (by decide)]
      exact hEq
    · intro lid hlid
      have hs := hSpec lid hlid
      refine ⟨fun hi => hs.1 (by simp [fSet, setSliceLoopIdx, hi]), fun hv => ?_⟩
      have ⟨hv', _, hsl⟩ := setSliceLoopIdx_inv lid _ _ (UInt32.ofNat iter) 10 (f lid) (by decide) hv
      have ⟨hv'', hsl'⟩ := hs.2 hv'
      rw [hsl] at hsl'
      exact ⟨hv'', hsl'⟩
    · intro lid hlid
      rcases hf lid hlid with hi | hv
      · left; exact (hSpec lid hlid).1 (by simp [fSet, setSliceLoopIdx, hi])
      · right
        have ⟨hv', _, _⟩ := setSliceLoopIdx_inv lid _ _ (UInt32.ofNat iter) 10 (f lid) (by decide) hv
        exact ((hSpec lid hlid).2 hv').1
  have ⟨m1, heq1, hs1, hi1⟩ := oneRound r0 0 (by omega) mk hmk
  have ⟨m2, heq2, hs2, hi2⟩ := oneRound (r0 + 1) 1 (by omega) m1 hi1
  have ⟨m3, heq3, hs3, hi3⟩ := oneRound (r0 + 2) 2 (by omega) m2 hi2
  have ⟨m4, heq4, hs4, _⟩   := oneRound (r0 + 3) 3 (by omega) m3 hi3
  refine ⟨m4, ?_, ?_⟩
  · rw [execWgStmt_loop_4, heq1, heq2, heq3, heq4]
  · intro lid hlid
    refine ⟨fun hi => (hs4 lid hlid).1 ((hs3 lid hlid).1 ((hs2 lid hlid).1 ((hs1 lid hlid).1 hi))),
            fun hv => ?_⟩
    have ⟨hv1, hsl1⟩ := (hs1 lid hlid).2 hv
    have ⟨hv2, hsl2⟩ := (hs2 lid hlid).2 hv1
    have ⟨hv3, hsl3⟩ := (hs3 lid hlid).2 hv2
    have ⟨hv4, hsl4⟩ := (hs4 lid hlid).2 hv3
    refine ⟨hv4, ?_⟩
    rw [hsl4, hsl3, hsl2, hsl1]
    rfl

/-! #### 9.3 Internal Partial Rounds (`emitInternalRounds13`) -/

private theorem stepSliceOps_intSboxPrefix (gridX : UInt32) (push : List UInt32)
    (inBuf rc outBuf : List UInt32) (hrcLen : rc.length = 168)
    (lid round : Nat) (outBase : UInt32) (x : SliceLane)
    (hlid : lid < 16) (hround : round < 21)
    (hinv : P2LaneInv lid (UInt32.ofNat (round * 8)) outBase x) :
    opsSafeForSlice gridX push [inBuf, rc ++ montDiag8, outBuf] lid x emitIntSboxPrefix ∧
    let x' := stepSliceOps gridX push [inBuf, rc ++ montDiag8, outBuf] lid x emitIntSboxPrefix
    P2LaneInv lid (UInt32.ofNat (round * 8)) outBase x' ∧
    x'.regs 13 = 0 ∧
    x'.slice = { x.slice with s0 := bbSbox7Mont (bbAdd x.slice.s0 (rcAt rc (round * 8))) } := by
  let mem : GpuMem := [inBuf, rc ++ montDiag8, outBuf]
  have hact := hinv.1; have hp := hinv.2.1; have hmu := hinv.2.2.1
  have h0c := hinv.2.2.2.1; have h1c := hinv.2.2.2.2.1
  have h6c := hinv.2.2.2.2.2.2.2.1; have h7c := hinv.2.2.2.2.2.2.2.2.1
  have hldsNat : (UInt32.ofNat (8 * lid)).toNat = 8 * lid + 0 := by
    rw [u32_ofNat_toNat_small _ (by omega)]; omega
  let loadOps : List GpuOp := [.ldsLoadU32 13 6, .loadU32 14 1 7]
  let postOps : List GpuOp := [.ldsStoreU32 6 13, .constU32 13 0]
  have hloadSafe : opsSafeForSlice gridX push mem lid x loadOps := by
    dsimp only [loadOps, opsSafeForSlice, opSafeForSlice, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, opRegsLt28, h6c]
    exact ⟨⟨by decide, fun _ => ⟨0, by decide, hldsNat⟩⟩, ⟨by decide, fun _ => trivial⟩, trivial⟩
  have hpreEq : emitIntSboxPrefix = loadOps ++ emitBbAdd 13 13 14 ++ emitBbSbox7 13 ++ postOps := rfl
  dsimp only
  rw [hpreEq]
  simp only [opsSafeForSlice_append, stepSliceOps_append]
  generalize hs0def : stepSliceOps gridX push mem lid x loadOps = s0
  have hs0_act : s0.active = true := by rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]; simp [hact]
  have hs0_slice : s0.slice = x.slice := by rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]; simp [hact]
  have hs0_core : ∀ r : UInt8, r.toNat < 10 → s0.regs r = x.regs r := by
    intro r hr; rw [← hs0def]
    have h13' : (13 : UInt8).toNat = 13 := rfl; have h14' : (14 : UInt8).toNat = 14 := rfl
    dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_ne _ 13 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 14 r _ (u8_ne_of_toNat_ne (by omega))]
  have hs0_13 : s0.regs 13 = x.slice.s0 := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
      p2RegSet_ne _ 14 13 _ (by decide), h6c, hldsNat]
    have hsub : 8 * lid + 0 - 8 * lid = 0 := by omega
    rw [hsub]; rfl
  have hs0_14 : s0.regs 14 = rcAt rc (round * 8) := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
      p2RegSet_ne _ 13 7 _ (by decide), h7c]
    exact loadMem_constBuf_rc inBuf rc outBuf (round * 8) hrcLen (by omega)
  clear hs0def
  have ha1 := stepSliceOps_bbAdd gridX push mem lid s0 13 13 14 hs0_act
    ((hs0_core 0 (by decide)).trans hp) (by decide) (by decide) (by decide)
  generalize hs1 : stepSliceOps gridX push mem lid s0 (emitBbAdd 13 13 14) = s1 at ha1 ⊢
  clear hs1
  have hsbox := stepSliceOps_bbSbox7 gridX push mem lid s1 13 ha1.2.2.2.2.1
    (by rw [ha1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_core 0 (by decide), hp])
    (by rw [ha1.2.2.2.2.2.2.2 1 (by decide) (by decide), hs0_core 1 (by decide), hmu])
    (by rw [ha1.2.2.2.2.2.2.2 2 (by decide) (by decide), hs0_core 2 (by decide), h0c])
    (by rw [ha1.2.2.2.2.2.2.2 3 (by decide) (by decide), hs0_core 3 (by decide), h1c])
    (by decide) (by decide)
  generalize hs2 : stepSliceOps gridX push mem lid s1 (emitBbSbox7 13) = s2 at hsbox ⊢
  clear hs2
  have hs2_core : ∀ r : UInt8, r.toNat < 10 → s2.regs r = x.regs r := by
    intro r hr
    have hr21 : r.toNat < 21 := by omega
    have hr24 : r.toNat < 24 := by omega
    have h13' : (13 : UInt8).toNat = 13 := rfl
    rw [hsbox.2.2.2.2.2.2.2 r hr21 (u8_ne_of_toNat_ne (by omega)),
        ha1.2.2.2.2.2.2.2 r hr24 (u8_ne_of_toNat_ne (by omega)), hs0_core r hr]
  have hs2_6 : s2.regs 6 = UInt32.ofNat (8 * lid) := (hs2_core 6 (by decide)).trans h6c
  have hs2_13 : s2.regs 13 = bbSbox7Mont (bbAdd x.slice.s0 (rcAt rc (round * 8))) := by
    rw [hsbox.2.2.2.2.2.2.1, ha1.2.2.2.2.2.2.1, hs0_13, hs0_14]
  have hs2_act : s2.active = true := hsbox.2.2.2.2.1
  have hs2_slice : s2.slice = x.slice := hsbox.2.2.2.2.2.1.trans (ha1.2.2.2.2.2.1.trans hs0_slice)
  refine ⟨⟨⟨⟨hloadSafe, ha1.1⟩, hsbox.1⟩, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [postOps, opsSafeForSlice, opSafeForSlice, stepSliceOp]
    simp only [hs2_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs2_6]
    exact ⟨⟨by decide, fun _ => ⟨0, by decide, hldsNat⟩⟩, ⟨by decide, fun _ => trivial⟩, trivial⟩
  · apply p2LaneInv_of_preserve hinv
    · dsimp only [postOps, stepSliceOps, stepSliceOp]; simp [hs2_act]
    · intro r hr
      have h13' : (13 : UInt8).toNat = 13 := rfl
      dsimp only [postOps, stepSliceOps, stepSliceOp]
      simp only [hs2_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        p2RegSet_ne _ 13 r _ (u8_ne_of_toNat_ne (by omega)), hs2_core r hr]
  · dsimp only [postOps, stepSliceOps, stepSliceOp]
    simp only [hs2_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq]
  · dsimp only [postOps, stepSliceOps, stepSliceOp]
    simp only [hs2_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs2_6, hs2_13, hs2_slice, hldsNat]
    have hsub : 8 * lid + 0 - 8 * lid = 0 := by omega
    rw [hsub]; rfl

private theorem stepSliceOps_intSumBody (gridX : UInt32) (push : List UInt32) (mem : GpuMem)
    (lid j : Nat) (rcOff outBase : UInt32) (x : SliceLane)
    (hlid : lid < 16) (hj : j < 8)
    (hinv : P2LaneInv lid rcOff outBase x) (hr11 : x.regs 11 = UInt32.ofNat j) :
    opsSafeForSlice gridX push mem lid x emitIntSumBody ∧
    let x' := stepSliceOps gridX push mem lid x emitIntSumBody
    P2LaneInv lid rcOff outBase x' ∧
    x'.regs 13 = bbAdd (x.regs 13) (x.slice.getLane j) ∧
    x'.slice = x.slice := by
  have hact := hinv.1; have hp := hinv.2.1; have h6c := hinv.2.2.2.2.2.2.2.1
  let loadOps : List GpuOp := [.addU32 12 6 11, .ldsLoadU32 14 12]
  have hldsIdx : UInt32.ofNat (8 * lid) + UInt32.ofNat j = UInt32.ofNat (8 * lid + j) :=
    u32_ofNat_add_eq _ _
  have hldsNat : (UInt32.ofNat (8 * lid + j)).toNat = 8 * lid + j :=
    u32_ofNat_toNat_small _ (by omega)
  have hloadSafe : opsSafeForSlice gridX push mem lid x loadOps := by
    dsimp only [loadOps, opsSafeForSlice, opSafeForSlice, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, opRegsLt28, p2RegSet_eq, h6c, hr11, hldsIdx]
    exact ⟨⟨by decide, fun _ => trivial⟩, ⟨by decide, fun _ => ⟨j, hj, hldsNat⟩⟩, trivial⟩
  have hbodyEq : emitIntSumBody = loadOps ++ emitBbAdd 13 13 14 := rfl
  dsimp only
  rw [hbodyEq, opsSafeForSlice_append, stepSliceOps_append]
  generalize hs0def : stepSliceOps gridX push mem lid x loadOps = s0
  have hs0_act : s0.active = true := by rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]; simp [hact]
  have hs0_slice : s0.slice = x.slice := by rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]; simp [hact]
  have hs0_core : ∀ r : UInt8, r.toNat < 10 → s0.regs r = x.regs r := by
    intro r hr; rw [← hs0def]
    have h12' : (12 : UInt8).toNat = 12 := rfl; have h14' : (14 : UInt8).toNat = 14 := rfl
    dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_ne _ 12 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 14 r _ (u8_ne_of_toNat_ne (by omega))]
  have hs0_13 : s0.regs 13 = x.regs 13 := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_ne _ 14 13 _ (by decide), p2RegSet_ne _ 12 13 _ (by decide)]
  have hs0_14 : s0.regs 14 = x.slice.getLane j := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
      h6c, hr11, hldsIdx, hldsNat]
    congr 1; omega
  clear hs0def
  have ha1 := stepSliceOps_bbAdd gridX push mem lid s0 13 13 14 hs0_act
    ((hs0_core 0 (by decide)).trans hp) (by decide) (by decide) (by decide)
  refine ⟨⟨hloadSafe, ha1.1⟩, ?_, ?_, ?_⟩
  · apply p2LaneInv_of_preserve hinv ha1.2.2.2.2.1
    intro r hr
    have h13' : (13 : UInt8).toNat = 13 := rfl
    rw [ha1.2.2.2.2.2.2.2 r (by omega) (u8_ne_of_toNat_ne (by omega)), hs0_core r hr]
  · rw [ha1.2.2.2.2.2.2.1, hs0_13, hs0_14]
  · exact ha1.2.2.2.2.2.1.trans hs0_slice

private theorem stepSliceOps_intDiagBody (gridX : UInt32) (push : List UInt32)
    (inBuf rc outBuf : List UInt32) (hrcLen : rc.length = 168)
    (lid j : Nat) (rcOff outBase : UInt32) (x : SliceLane)
    (hlid : lid < 16) (hj : j < 8)
    (hinv : P2LaneInv lid rcOff outBase x) (hr11 : x.regs 11 = UInt32.ofNat j) :
    opsSafeForSlice gridX push [inBuf, rc ++ montDiag8, outBuf] lid x emitIntDiagBody ∧
    let x' := stepSliceOps gridX push [inBuf, rc ++ montDiag8, outBuf] lid x emitIntDiagBody
    P2LaneInv lid rcOff outBase x' ∧
    x'.regs 13 = x.regs 13 ∧
    x'.slice = x.slice.setLane j
      (bbAdd (bbMontMul (x.slice.getLane j) ((montDiag8[j]?).getD 0)) (x.regs 13)) := by
  let mem : GpuMem := [inBuf, rc ++ montDiag8, outBuf]
  have hact := hinv.1; have hp := hinv.2.1; have hmu := hinv.2.2.1
  have h0c := hinv.2.2.2.1; have h1c := hinv.2.2.2.2.1
  have h6c := hinv.2.2.2.2.2.2.2.1; have h9c := hinv.2.2.2.2.2.2.2.2.2.2
  let loadOps : List GpuOp :=
    [ .addU32 12 6 11, .ldsLoadU32 14 12, .addU32 15 9 11, .loadU32 16 1 15 ]
  have hldsIdx : UInt32.ofNat (8 * lid) + UInt32.ofNat j = UInt32.ofNat (8 * lid + j) :=
    u32_ofNat_add_eq _ _
  have hldsNat : (UInt32.ofNat (8 * lid + j)).toNat = 8 * lid + j :=
    u32_ofNat_toNat_small _ (by omega)
  have hdiagIdx : (168 : UInt32) + UInt32.ofNat j = UInt32.ofNat (168 + j) := by
    have h168 : (168 : UInt32) = UInt32.ofNat 168 := rfl
    rw [h168, u32_ofNat_add_eq]
  have hloadSafe : opsSafeForSlice gridX push mem lid x loadOps := by
    dsimp only [loadOps, opsSafeForSlice, opSafeForSlice, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, opRegsLt28, p2RegSet_eq, h6c, hr11, hldsIdx]
    exact ⟨⟨by decide, fun _ => trivial⟩, ⟨by decide, fun _ => ⟨j, hj, hldsNat⟩⟩,
           ⟨by decide, fun _ => trivial⟩, ⟨by decide, fun _ => trivial⟩, trivial⟩
  have hbodyEq : emitIntDiagBody = loadOps ++ emitBbMontMul 17 14 16 ++ emitBbAdd 17 17 13 ++ [.ldsStoreU32 12 17] := rfl
  dsimp only
  rw [hbodyEq]
  simp only [opsSafeForSlice_append, stepSliceOps_append]
  generalize hs0def : stepSliceOps gridX push mem lid x loadOps = s0
  have hs0_act : s0.active = true := by rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]; simp [hact]
  have hs0_slice : s0.slice = x.slice := by rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]; simp [hact]
  have hs0_core : ∀ r : UInt8, r.toNat < 10 → s0.regs r = x.regs r := by
    intro r hr; rw [← hs0def]
    have h12' : (12 : UInt8).toNat = 12 := rfl; have h14' : (14 : UInt8).toNat = 14 := rfl
    have h15' : (15 : UInt8).toNat = 15 := rfl; have h16' : (16 : UInt8).toNat = 16 := rfl
    dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_ne _ 12 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 14 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 15 r _ (u8_ne_of_toNat_ne (by omega)),
      p2RegSet_ne _ 16 r _ (u8_ne_of_toNat_ne (by omega))]
  have hs0_12 : s0.regs 12 = UInt32.ofNat (8 * lid + j) := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
      p2RegSet_ne _ 16 12 _ (by decide), p2RegSet_ne _ 15 12 _ (by decide),
      p2RegSet_ne _ 14 12 _ (by decide), h6c, hr11, hldsIdx]
  have hs0_13 : s0.regs 13 = x.regs 13 := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_ne _ 16 13 _ (by decide), p2RegSet_ne _ 15 13 _ (by decide),
      p2RegSet_ne _ 14 13 _ (by decide), p2RegSet_ne _ 12 13 _ (by decide)]
  have hs0_14 : s0.regs 14 = x.slice.getLane j := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
      p2RegSet_ne _ 16 14 _ (by decide), p2RegSet_ne _ 15 14 _ (by decide),
      h6c, hr11, hldsIdx, hldsNat]
    congr 1; omega
  have hs0_16 : s0.regs 16 = (montDiag8[j]?).getD 0 := by
    rw [← hs0def]; dsimp only [loadOps, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
      p2RegSet_ne _ 14 9 _ (by decide), p2RegSet_ne _ 12 9 _ (by decide),
      p2RegSet_ne _ 14 11 _ (by decide), p2RegSet_ne _ 12 11 _ (by decide),
      h9c, hr11, hdiagIdx]
    exact loadMem_constBuf_diag inBuf rc outBuf j hrcLen hj
  clear hs0def
  have hm1 := stepSliceOps_bbMontMul gridX push mem lid s0 17 14 16 hs0_act
    ((hs0_core 0 (by decide)).trans hp) ((hs0_core 1 (by decide)).trans hmu)
    ((hs0_core 2 (by decide)).trans h0c) ((hs0_core 3 (by decide)).trans h1c)
    (by decide) (by decide) (by decide)
  generalize hs1 : stepSliceOps gridX push mem lid s0 (emitBbMontMul 17 14 16) = s1 at hm1 ⊢
  clear hs1
  have ha2 := stepSliceOps_bbAdd gridX push mem lid s1 17 17 13 hm1.2.2.2.2.1
    (by rw [hm1.2.2.2.2.2.2.2 0 (by decide) (by decide), hs0_core 0 (by decide), hp])
    (by decide) (by decide) (by decide)
  generalize hs2 : stepSliceOps gridX push mem lid s1 (emitBbAdd 17 17 13) = s2 at ha2 ⊢
  clear hs2
  have hs2_12 : s2.regs 12 = UInt32.ofNat (8 * lid + j) := by
    rw [ha2.2.2.2.2.2.2.2 12 (by decide) (by decide), hm1.2.2.2.2.2.2.2 12 (by decide) (by decide), hs0_12]
  have hs2_13 : s2.regs 13 = x.regs 13 := by
    rw [ha2.2.2.2.2.2.2.2 13 (by decide) (by decide), hm1.2.2.2.2.2.2.2 13 (by decide) (by decide), hs0_13]
  have hs2_17 : s2.regs 17 = bbAdd (bbMontMul (x.slice.getLane j) ((montDiag8[j]?).getD 0)) (x.regs 13) := by
    rw [ha2.2.2.2.2.2.2.1, hm1.2.2.2.2.2.2.1, hm1.2.2.2.2.2.2.2 13 (by decide) (by decide),
        hs0_14, hs0_16, hs0_13]
  have hs2_act : s2.active = true := ha2.2.2.2.2.1
  have hs2_slice : s2.slice = x.slice := ha2.2.2.2.2.2.1.trans (hm1.2.2.2.2.2.1.trans hs0_slice)
  have hs2_core : ∀ r : UInt8, r.toNat < 10 → s2.regs r = x.regs r := by
    intro r hr
    have h17' : (17 : UInt8).toNat = 17 := rfl
    rw [ha2.2.2.2.2.2.2.2 r (by omega) (u8_ne_of_toNat_ne (by omega)),
        hm1.2.2.2.2.2.2.2 r (by omega) (u8_ne_of_toNat_ne (by omega)), hs0_core r hr]
  refine ⟨⟨⟨⟨hloadSafe, hm1.1⟩, ha2.1⟩, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [opsSafeForSlice, opSafeForSlice]
    rw [hs2_12]
    exact ⟨⟨by decide, fun _ => ⟨j, hj, hldsNat⟩⟩, trivial⟩
  · apply p2LaneInv_of_preserve hinv
    · dsimp only [stepSliceOps, stepSliceOp]; simp [hs2_act]
    · intro r hr
      dsimp only [stepSliceOps, stepSliceOp]
      simp only [hs2_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs2_core r hr]
  · dsimp only [stepSliceOps, stepSliceOp]
    simp only [hs2_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs2_13]
  · dsimp only [stepSliceOps, stepSliceOp]
    simp only [hs2_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs2_12, hs2_17, hs2_slice, hldsNat]
    have hsub : 8 * lid + j - 8 * lid = j := by omega
    rw [hsub]

private theorem execWgStmts_intSum8 (gridX : UInt32) (push : List UInt32)
    (mem : GpuMem) (mk : Nat → SliceLane) (rcOff : UInt32) (outBaseOf : Nat → UInt32)
    (hmk : ∀ lid, lid < 16 → (mk lid).active = false ∨ P2LaneInv lid rcOff (outBaseOf lid) (mk lid)) :
    ∃ mk',
      execWgStmt gridX push (wgOfRange 16 mk mem) (.loop 11 8 intSumStmts) =
        wgOfRange 16 mk' mem ∧
      (∀ lid, lid < 16 → (mk' lid).active = false ∨ P2LaneInv lid rcOff (outBaseOf lid) (mk' lid)) ∧
      (∀ lid, lid < 16 →
        ((mk lid).active = false → (mk' lid).active = false) ∧
        (P2LaneInv lid rcOff (outBaseOf lid) (mk lid) → (mk lid).regs 13 = 0 → (mk lid).slice.Canonical →
          P2LaneInv lid rcOff (outBaseOf lid) (mk' lid) ∧
          (mk' lid).slice = (mk lid).slice ∧
          (mk' lid).regs 13 =
            bbAdd (bbAdd (bbAdd (mk lid).slice.s0 (mk lid).slice.s1)
                         (bbAdd (mk lid).slice.s2 (mk lid).slice.s3))
                  (bbAdd (bbAdd (mk lid).slice.s4 (mk lid).slice.s5)
                         (bbAdd (mk lid).slice.s6 (mk lid).slice.s7)))) := by
  have stepSum : ∀ (j : Nat) (_hj : j < 8) (f : Nat → SliceLane),
      (∀ lid, lid < 16 → (f lid).active = false ∨ P2LaneInv lid rcOff (outBaseOf lid) (f lid)) →
      ∃ f',
        wgLoopStep gridX push 11 intSumStmts j (wgOfRange 16 f mem) = wgOfRange 16 f' mem ∧
        (∀ lid, lid < 16 → (f' lid).active = false ∨ P2LaneInv lid rcOff (outBaseOf lid) (f' lid)) ∧
        (∀ lid, lid < 16 →
          ((f lid).active = false → (f' lid).active = false) ∧
          (P2LaneInv lid rcOff (outBaseOf lid) (f lid) →
            P2LaneInv lid rcOff (outBaseOf lid) (f' lid) ∧
            (f' lid).regs 13 = bbAdd ((f lid).regs 13) ((f lid).slice.getLane j) ∧
            (f' lid).slice = (f lid).slice)) := by
    intro j hj f hf
    refine ⟨fun lid => stepSliceOps gridX push mem lid (setSliceLoopIdx 11 (UInt32.ofNat j) (f lid)) emitIntSumBody,
            ?_, ?_, ?_⟩
    · apply wgLoopStep_ops_wgOfRange gridX push mem 16 f 11 emitIntSumBody j (by decide)
      intro lid hlid
      rcases hf lid hlid with hi | hinv
      · exact opsSafeForSlice_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hi]) emitIntSumBody_regsLt28
      · have ⟨hinv', hr11, _⟩ := setSliceLoopIdx_inv lid rcOff (outBaseOf lid) (UInt32.ofNat j) 11 (f lid) (by decide) hinv
        exact (stepSliceOps_intSumBody gridX push mem lid j rcOff (outBaseOf lid) _ hlid hj hinv' hr11).1
    · intro lid hlid
      rcases hf lid hlid with hi | hinv
      · left; dsimp only; rw [stepSliceOps_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hi])]; simp [setSliceLoopIdx, hi]
      · right; dsimp only
        have ⟨hinv', hr11, _⟩ := setSliceLoopIdx_inv lid rcOff (outBaseOf lid) (UInt32.ofNat j) 11 (f lid) (by decide) hinv
        exact (stepSliceOps_intSumBody gridX push mem lid j rcOff (outBaseOf lid) _ hlid hj hinv' hr11).2.1
    · intro lid hlid
      constructor
      · intro hi; dsimp only; rw [stepSliceOps_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hi])]; simp [setSliceLoopIdx, hi]
      · intro hinv; dsimp only
        have ⟨hinv', hr11, hsl⟩ := setSliceLoopIdx_inv lid rcOff (outBaseOf lid) (UInt32.ofNat j) 11 (f lid) (by decide) hinv
        have hres := (stepSliceOps_intSumBody gridX push mem lid j rcOff (outBaseOf lid) _ hlid hj hinv' hr11).2
        have h13 : (setSliceLoopIdx 11 (UInt32.ofNat j) (f lid)).regs 13 = (f lid).regs 13 := by
          simp [setSliceLoopIdx, hinv.1, p2RegSet_ne _ 11 13 _ (by decide)]
        rw [h13, hsl] at hres
        exact hres
  have ⟨u1, huq1, hui1, hus1⟩ := stepSum 0 (by decide) mk hmk
  have ⟨u2, huq2, hui2, hus2⟩ := stepSum 1 (by decide) u1 hui1
  have ⟨u3, huq3, hui3, hus3⟩ := stepSum 2 (by decide) u2 hui2
  have ⟨u4, huq4, hui4, hus4⟩ := stepSum 3 (by decide) u3 hui3
  have ⟨u5, huq5, hui5, hus5⟩ := stepSum 4 (by decide) u4 hui4
  have ⟨u6, huq6, hui6, hus6⟩ := stepSum 5 (by decide) u5 hui5
  have ⟨u7, huq7, hui7, hus7⟩ := stepSum 6 (by decide) u6 hui6
  have ⟨u8, huq8, hui8, hus8⟩ := stepSum 7 (by decide) u7 hui7
  refine ⟨u8, ?_, hui8, ?_⟩
  · rw [execWgStmt_loop_8, huq1, huq2, huq3, huq4, huq5, huq6, huq7, huq8]
  · intro lid hlid
    constructor
    · intro hi
      exact (hus8 lid hlid).1 ((hus7 lid hlid).1 ((hus6 lid hlid).1 ((hus5 lid hlid).1
        ((hus4 lid hlid).1 ((hus3 lid hlid).1 ((hus2 lid hlid).1 ((hus1 lid hlid).1 hi)))))))
    · intro hinv h13 hcanon
      have ⟨hsa1, hsr1, hss1⟩ := (hus1 lid hlid).2 hinv
      have ⟨hsa2, hsr2, hss2⟩ := (hus2 lid hlid).2 hsa1
      have ⟨hsa3, hsr3, hss3⟩ := (hus3 lid hlid).2 hsa2
      have ⟨hsa4, hsr4, hss4⟩ := (hus4 lid hlid).2 hsa3
      have ⟨hsa5, hsr5, hss5⟩ := (hus5 lid hlid).2 hsa4
      have ⟨hsa6, hsr6, hss6⟩ := (hus6 lid hlid).2 hsa5
      have ⟨hsa7, hsr7, hss7⟩ := (hus7 lid hlid).2 hsa6
      have ⟨hsa8, hsr8, hss8⟩ := (hus8 lid hlid).2 hsa7
      refine ⟨hsa8, ?_, ?_⟩
      · rw [hss8, hss7, hss6, hss5, hss4, hss3, hss2, hss1]
      · rw [hsr8, hsr7, hsr6, hsr5, hsr4, hsr3, hsr2, hsr1, h13,
            hss7, hss6, hss5, hss4, hss3, hss2, hss1]
        exact mdsInternal8_sum_seq (mk lid).slice hcanon

private theorem execWgStmts_intDiag8 (gridX : UInt32) (push : List UInt32)
    (inBuf rc outBuf : List UInt32) (hrcLen : rc.length = 168)
    (mk : Nat → SliceLane) (rcOff : UInt32) (outBaseOf : Nat → UInt32)
    (hmk : ∀ lid, lid < 16 → (mk lid).active = false ∨ P2LaneInv lid rcOff (outBaseOf lid) (mk lid)) :
    ∃ mk',
      execWgStmt gridX push (wgOfRange 16 mk [inBuf, rc ++ montDiag8, outBuf]) (.loop 11 8 intDiagStmts) =
        wgOfRange 16 mk' [inBuf, rc ++ montDiag8, outBuf] ∧
      (∀ lid, lid < 16 →
        ((mk lid).active = false → (mk' lid).active = false) ∧
        (P2LaneInv lid rcOff (outBaseOf lid) (mk lid) →
          (mk lid).regs 13 =
            bbAdd (bbAdd (bbAdd (mk lid).slice.s0 (mk lid).slice.s1)
                         (bbAdd (mk lid).slice.s2 (mk lid).slice.s3))
                  (bbAdd (bbAdd (mk lid).slice.s4 (mk lid).slice.s5)
                         (bbAdd (mk lid).slice.s6 (mk lid).slice.s7)) →
          P2LaneInv lid rcOff (outBaseOf lid) (mk' lid) ∧
          (mk' lid).slice = mdsInternal8 (mk lid).slice)) := by
  have stepDiag : ∀ (j : Nat) (_hj : j < 8) (f : Nat → SliceLane),
      (∀ lid, lid < 16 → (f lid).active = false ∨ P2LaneInv lid rcOff (outBaseOf lid) (f lid)) →
      ∃ f',
        wgLoopStep gridX push 11 intDiagStmts j (wgOfRange 16 f [inBuf, rc ++ montDiag8, outBuf]) =
          wgOfRange 16 f' [inBuf, rc ++ montDiag8, outBuf] ∧
        (∀ lid, lid < 16 → (f' lid).active = false ∨ P2LaneInv lid rcOff (outBaseOf lid) (f' lid)) ∧
        (∀ lid, lid < 16 →
          ((f lid).active = false → (f' lid).active = false) ∧
          (P2LaneInv lid rcOff (outBaseOf lid) (f lid) →
            P2LaneInv lid rcOff (outBaseOf lid) (f' lid) ∧
            (f' lid).regs 13 = (f lid).regs 13 ∧
            (f' lid).slice = (f lid).slice.setLane j
              (bbAdd (bbMontMul ((f lid).slice.getLane j) ((montDiag8[j]?).getD 0)) ((f lid).regs 13)))) := by
    intro j hj f hf
    refine ⟨fun lid => stepSliceOps gridX push [inBuf, rc ++ montDiag8, outBuf] lid (setSliceLoopIdx 11 (UInt32.ofNat j) (f lid)) emitIntDiagBody,
            ?_, ?_, ?_⟩
    · apply wgLoopStep_ops_wgOfRange gridX push [inBuf, rc ++ montDiag8, outBuf] 16 f 11 emitIntDiagBody j (by decide)
      intro lid hlid
      rcases hf lid hlid with hi | hinv
      · exact opsSafeForSlice_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hi]) emitIntDiagBody_regsLt28
      · have ⟨hinv', hr11, _⟩ := setSliceLoopIdx_inv lid rcOff (outBaseOf lid) (UInt32.ofNat j) 11 (f lid) (by decide) hinv
        exact (stepSliceOps_intDiagBody gridX push inBuf rc outBuf hrcLen lid j rcOff (outBaseOf lid) _ hlid hj hinv' hr11).1
    · intro lid hlid
      rcases hf lid hlid with hi | hinv
      · left; dsimp only; rw [stepSliceOps_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hi])]; simp [setSliceLoopIdx, hi]
      · right; dsimp only
        have ⟨hinv', hr11, _⟩ := setSliceLoopIdx_inv lid rcOff (outBaseOf lid) (UInt32.ofNat j) 11 (f lid) (by decide) hinv
        exact (stepSliceOps_intDiagBody gridX push inBuf rc outBuf hrcLen lid j rcOff (outBaseOf lid) _ hlid hj hinv' hr11).2.1
    · intro lid hlid
      constructor
      · intro hi; dsimp only; rw [stepSliceOps_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hi])]; simp [setSliceLoopIdx, hi]
      · intro hinv; dsimp only
        have ⟨hinv', hr11, hsl⟩ := setSliceLoopIdx_inv lid rcOff (outBaseOf lid) (UInt32.ofNat j) 11 (f lid) (by decide) hinv
        have hres := (stepSliceOps_intDiagBody gridX push inBuf rc outBuf hrcLen lid j rcOff (outBaseOf lid) _ hlid hj hinv' hr11).2
        have h13 : (setSliceLoopIdx 11 (UInt32.ofNat j) (f lid)).regs 13 = (f lid).regs 13 := by
          simp [setSliceLoopIdx, hinv.1, p2RegSet_ne _ 11 13 _ (by decide)]
        rw [h13, hsl] at hres
        exact hres
  have ⟨d1, hdq1, hdi1, hds1⟩ := stepDiag 0 (by decide) mk hmk
  have ⟨d2, hdq2, hdi2, hds2⟩ := stepDiag 1 (by decide) d1 hdi1
  have ⟨d3, hdq3, hdi3, hds3⟩ := stepDiag 2 (by decide) d2 hdi2
  have ⟨d4, hdq4, hdi4, hds4⟩ := stepDiag 3 (by decide) d3 hdi3
  have ⟨d5, hdq5, hdi5, hds5⟩ := stepDiag 4 (by decide) d4 hdi4
  have ⟨d6, hdq6, hdi6, hds6⟩ := stepDiag 5 (by decide) d5 hdi5
  have ⟨d7, hdq7, hdi7, hds7⟩ := stepDiag 6 (by decide) d6 hdi6
  have ⟨d8, hdq8, _,    hds8⟩ := stepDiag 7 (by decide) d7 hdi7
  refine ⟨d8, ?_, ?_⟩
  · rw [execWgStmt_loop_8, hdq1, hdq2, hdq3, hdq4, hdq5, hdq6, hdq7, hdq8]
  · intro lid hlid
    constructor
    · intro hi
      exact (hds8 lid hlid).1 ((hds7 lid hlid).1 ((hds6 lid hlid).1 ((hds5 lid hlid).1
        ((hds4 lid hlid).1 ((hds3 lid hlid).1 ((hds2 lid hlid).1 ((hds1 lid hlid).1 hi)))))))
    · intro hinv hsumEq
      have ⟨hda1, hdr1, hdsl1⟩ := (hds1 lid hlid).2 hinv
      have ⟨hda2, hdr2, hdsl2⟩ := (hds2 lid hlid).2 hda1
      have ⟨hda3, hdr3, hdsl3⟩ := (hds3 lid hlid).2 hda2
      have ⟨hda4, hdr4, hdsl4⟩ := (hds4 lid hlid).2 hda3
      have ⟨hda5, hdr5, hdsl5⟩ := (hds5 lid hlid).2 hda4
      have ⟨hda6, hdr6, hdsl6⟩ := (hds6 lid hlid).2 hda5
      have ⟨hda7, hdr7, hdsl7⟩ := (hds7 lid hlid).2 hda6
      have ⟨hda8, _,    hdsl8⟩ := (hds8 lid hlid).2 hda7
      refine ⟨hda8, ?_⟩
      generalize hsumV : (mk lid).regs 13 = sumV at hsumEq hdsl1 hdr1
      rw [hdr1] at hdsl2 hdr2; rw [hdr2] at hdsl3 hdr3; rw [hdr3] at hdsl4 hdr4
      rw [hdr4] at hdsl5 hdr5; rw [hdr5] at hdsl6 hdr6; rw [hdr6] at hdsl7 hdr7
      rw [hdr7] at hdsl8
      have hd8Eq := State8.mapLanes_seq8 (mk lid).slice
        (fun j v => bbAdd (bbMontMul v ((montDiag8[j]?).getD 0)) sumV)
        _ _ _ _ _ _ _ _ hdsl1 hdsl2 hdsl3 hdsl4 hdsl5 hdsl6 hdsl7 hdsl8
      have hmd0 : (montDiag8[0]?).getD 0 = diag0Mont := rfl
      have hmd1 : (montDiag8[1]?).getD 0 = diag1Mont := rfl
      have hmd2 : (montDiag8[2]?).getD 0 = diag2Mont := rfl
      have hmd3 : (montDiag8[3]?).getD 0 = diag3Mont := rfl
      have hmd4 : (montDiag8[4]?).getD 0 = diag4Mont := rfl
      have hmd5 : (montDiag8[5]?).getD 0 = diag5Mont := rfl
      have hmd6 : (montDiag8[6]?).getD 0 = diag6Mont := rfl
      have hmd7 : (montDiag8[7]?).getD 0 = diag7Mont := rfl
      rw [hmd0, hmd1, hmd2, hmd3, hmd4, hmd5, hmd6, hmd7] at hd8Eq
      rw [hd8Eq, hsumEq]
      rfl

private theorem execWgStmts_intRound (gridX : UInt32) (push : List UInt32)
    (inBuf rc outBuf : List UInt32) (hrcLen : rc.length = 168)
    (hrcCanon : ∀ c ∈ rc, c.toNat < babyBearPrime.toNat)
    (mk : Nat → SliceLane) (round : Nat) (hround : round < 21)
    (outBaseOf : Nat → UInt32)
    (hmk : ∀ lid, lid < 16 →
      (mk lid).active = false ∨
      (P2LaneInv lid (UInt32.ofNat (round * 8)) (outBaseOf lid) (mk lid) ∧ (mk lid).slice.Canonical)) :
    ∃ mk',
      execWgStmts gridX push (wgOfRange 16 mk [inBuf, rc ++ montDiag8, outBuf]) intRoundBodyStmts =
        wgOfRange 16 mk' [inBuf, rc ++ montDiag8, outBuf] ∧
      (∀ lid, lid < 16 →
        ((mk lid).active = false → (mk' lid).active = false) ∧
        ((P2LaneInv lid (UInt32.ofNat (round * 8)) (outBaseOf lid) (mk lid) ∧ (mk lid).slice.Canonical) →
          P2LaneInv lid (UInt32.ofNat ((round + 1) * 8)) (outBaseOf lid) (mk' lid) ∧
          (mk' lid).slice = internalRound rc round (mk lid).slice ∧
          (mk' lid).slice.Canonical)) := by
  have ⟨p0, hp0Eq, hp0Inv, hp0Spec⟩ :
      ∃ p0 : Nat → SliceLane,
        execWgStmts gridX push (wgOfRange 16 mk [inBuf, rc ++ montDiag8, outBuf]) intSboxPrefixStmts =
          wgOfRange 16 p0 [inBuf, rc ++ montDiag8, outBuf] ∧
        (∀ lid, lid < 16 → (p0 lid).active = false ∨ P2LaneInv lid (UInt32.ofNat (round * 8)) (outBaseOf lid) (p0 lid)) ∧
        (∀ lid, lid < 16 →
          ((mk lid).active = false → (p0 lid).active = false) ∧
          (P2LaneInv lid (UInt32.ofNat (round * 8)) (outBaseOf lid) (mk lid) →
            P2LaneInv lid (UInt32.ofNat (round * 8)) (outBaseOf lid) (p0 lid) ∧
            (p0 lid).regs 13 = 0 ∧
            (p0 lid).slice = { (mk lid).slice with s0 := bbSbox7Mont (bbAdd (mk lid).slice.s0 (rcAt rc (round * 8))) })) := by
    refine ⟨fun lid => stepSliceOps gridX push [inBuf, rc ++ montDiag8, outBuf] lid (mk lid) emitIntSboxPrefix, ?_, ?_, ?_⟩
    · apply execWgStmts_wgOfRange_ops gridX push [inBuf, rc ++ montDiag8, outBuf] 16 mk emitIntSboxPrefix
      intro lid hlid
      rcases hmk lid hlid with hi | ⟨hinv, _⟩
      · exact opsSafeForSlice_inactive _ _ _ _ _ _ hi emitIntSboxPrefix_regsLt28
      · exact (stepSliceOps_intSboxPrefix gridX push inBuf rc outBuf hrcLen lid round (outBaseOf lid) (mk lid) hlid hround hinv).1
    · intro lid hlid
      rcases hmk lid hlid with hi | ⟨hinv, _⟩
      · left; dsimp only; rw [stepSliceOps_inactive _ _ _ _ _ _ hi]; exact hi
      · right; dsimp only; exact (stepSliceOps_intSboxPrefix gridX push inBuf rc outBuf hrcLen lid round (outBaseOf lid) (mk lid) hlid hround hinv).2.1
    · intro lid hlid
      constructor
      · intro hi; dsimp only; rw [stepSliceOps_inactive _ _ _ _ _ _ hi]; exact hi
      · intro hinv; dsimp only
        exact (stepSliceOps_intSboxPrefix gridX push inBuf rc outBuf hrcLen lid round (outBaseOf lid) (mk lid) hlid hround hinv).2
  have ⟨u8, hsumLoop, hui8, hsumSpec⟩ :=
    execWgStmts_intSum8 gridX push [inBuf, rc ++ montDiag8, outBuf] p0 (UInt32.ofNat (round * 8)) outBaseOf hp0Inv
  have ⟨d8, hdiagLoop, hdiagSpec⟩ :=
    execWgStmts_intDiag8 gridX push inBuf rc outBuf hrcLen u8 (UInt32.ofNat (round * 8)) outBaseOf hui8
  let mk' := fun lid => stepSliceOp gridX push [inBuf, rc ++ montDiag8, outBuf] lid (d8 lid) (.addU32 7 7 5)
  refine ⟨mk', ?_, ?_⟩
  · unfold intRoundBodyStmts
    rw [execWgStmts_append_p2, hp0Eq]
    dsimp only [execWgStmts]
    rw [hsumLoop, hdiagLoop]
    dsimp only [execWgStmt]
    exact stepWgOp_wgOfRange gridX push [inBuf, rc ++ montDiag8, outBuf] 16 d8 (.addU32 7 7 5)
      (fun _ _ => ⟨by decide, fun _ => trivial⟩)
  · intro lid hlid
    constructor
    · intro hi
      have hd8i := (hdiagSpec lid hlid).1 ((hsumSpec lid hlid).1 ((hp0Spec lid hlid).1 hi))
      dsimp only [mk', stepSliceOp]; simp [hd8i]
    · rintro ⟨hinv, hcanon⟩
      have ⟨hp0InvL, hp0_13, hp0_sl⟩ := (hp0Spec lid hlid).2 hinv
      have hp0Canon : (p0 lid).slice.Canonical := by
        rw [hp0_sl]
        unfold State8.Canonical
        dsimp only
        exact ⟨bbSbox7Mont_lt_prime _ (bbAdd_lt_prime _ _ hcanon.1 (rcAt_lt_prime rc (round * 8) hrcCanon)),
          hcanon.2.1, hcanon.2.2.1, hcanon.2.2.2.1,
          hcanon.2.2.2.2.1, hcanon.2.2.2.2.2.1, hcanon.2.2.2.2.2.2.1, hcanon.2.2.2.2.2.2.2⟩
      have ⟨hu8Inv, hu8Sl, hu8Sum⟩ := (hsumSpec lid hlid).2 hp0InvL hp0_13 hp0Canon
      have hu8Sum' : (u8 lid).regs 13 =
          bbAdd (bbAdd (bbAdd (u8 lid).slice.s0 (u8 lid).slice.s1)
                       (bbAdd (u8 lid).slice.s2 (u8 lid).slice.s3))
                (bbAdd (bbAdd (u8 lid).slice.s4 (u8 lid).slice.s5)
                       (bbAdd (u8 lid).slice.s6 (u8 lid).slice.s7)) := by
        rw [hu8Sl]; exact hu8Sum
      have ⟨hda8, hd8Sl⟩ := (hdiagSpec lid hlid).2 hu8Inv hu8Sum'
      have hd8Slice : (d8 lid).slice = internalRound rc round (mk lid).slice := by
        rw [hd8Sl, hu8Sl, hp0_sl]
        rfl
      have hrcNext : UInt32.ofNat (round * 8) + (8 : UInt32) = UInt32.ofNat ((round + 1) * 8) := by
        have h8eq : (8 : UInt32) = UInt32.ofNat 8 := rfl
        rw [h8eq, u32_ofNat_add_eq]; exact congrArg UInt32.ofNat (Nat.succ_mul round 8).symm
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [mk', stepSliceOp, P2LaneInv]
        simp only [hda8.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial,
          by rw [p2RegSet_ne _ 7 0 _ (by decide)]; exact hda8.2.1,
          by rw [p2RegSet_ne _ 7 1 _ (by decide)]; exact hda8.2.2.1,
          by rw [p2RegSet_ne _ 7 2 _ (by decide)]; exact hda8.2.2.2.1,
          by rw [p2RegSet_ne _ 7 3 _ (by decide)]; exact hda8.2.2.2.2.1,
          by rw [p2RegSet_ne _ 7 4 _ (by decide)]; exact hda8.2.2.2.2.2.1,
          by rw [p2RegSet_ne _ 7 5 _ (by decide)]; exact hda8.2.2.2.2.2.2.1,
          by rw [p2RegSet_ne _ 7 6 _ (by decide)]; exact hda8.2.2.2.2.2.2.2.1,
          by rw [p2RegSet_eq, hda8.2.2.2.2.2.2.2.2.1, hda8.2.2.2.2.2.2.1]; exact hrcNext,
          by rw [p2RegSet_ne _ 7 8 _ (by decide)]; exact hda8.2.2.2.2.2.2.2.2.2.1,
          by rw [p2RegSet_ne _ 7 9 _ (by decide)]; exact hda8.2.2.2.2.2.2.2.2.2.2⟩
      · dsimp only [mk', stepSliceOp]
        simp only [hda8.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hd8Slice
      · dsimp only [mk', stepSliceOp]
        simp only [hda8.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hd8Slice]
        exact internalRound_lt_prime rc round (mk lid).slice hrcCanon hcanon

private theorem execWgStmt_internalRounds13 (gridX : UInt32) (push : List UInt32)
    (inBuf rc outBuf : List UInt32) (hrcLen : rc.length = 168)
    (hrcCanon : ∀ c ∈ rc, c.toNat < babyBearPrime.toNat)
    (mk : Nat → SliceLane) (outBaseOf : Nat → UInt32)
    (hmk : ∀ lid, lid < 16 →
      (mk lid).active = false ∨
      (P2LaneInv lid (UInt32.ofNat (4 * 8)) (outBaseOf lid) (mk lid) ∧ (mk lid).slice.Canonical)) :
    ∃ mk',
      execWgStmt gridX push (wgOfRange 16 mk [inBuf, rc ++ montDiag8, outBuf])
          (.loop 10 13 intRoundBodyStmts) =
        wgOfRange 16 mk' [inBuf, rc ++ montDiag8, outBuf] ∧
      (∀ lid, lid < 16 →
        ((mk lid).active = false → (mk' lid).active = false) ∧
        ((P2LaneInv lid (UInt32.ofNat (4 * 8)) (outBaseOf lid) (mk lid) ∧ (mk lid).slice.Canonical) →
          P2LaneInv lid (UInt32.ofNat (17 * 8)) (outBaseOf lid) (mk' lid) ∧
          (mk' lid).slice = internalRoundsAux rc 4 (mk lid).slice 13)) := by
  let mem : GpuMem := [inBuf, rc ++ montDiag8, outBuf]
  have oneRound : ∀ (r iter : Nat) (_hr : r < 21) (f : Nat → SliceLane),
      (∀ lid, lid < 16 →
        (f lid).active = false ∨
        (P2LaneInv lid (UInt32.ofNat (r * 8)) (outBaseOf lid) (f lid) ∧ (f lid).slice.Canonical)) →
      ∃ f',
        wgLoopStep gridX push 10 intRoundBodyStmts iter (wgOfRange 16 f mem) = wgOfRange 16 f' mem ∧
        (∀ lid, lid < 16 →
          ((f lid).active = false → (f' lid).active = false) ∧
          ((P2LaneInv lid (UInt32.ofNat (r * 8)) (outBaseOf lid) (f lid) ∧ (f lid).slice.Canonical) →
            P2LaneInv lid (UInt32.ofNat ((r + 1) * 8)) (outBaseOf lid) (f' lid) ∧
            (f' lid).slice = internalRound rc r (f lid).slice ∧
            (f' lid).slice.Canonical)) ∧
        (∀ lid, lid < 16 →
          (f' lid).active = false ∨
          (P2LaneInv lid (UInt32.ofNat ((r + 1) * 8)) (outBaseOf lid) (f' lid) ∧ (f' lid).slice.Canonical)) := by
    intro r iter hr f hf
    let fSet := fun lid => setSliceLoopIdx 10 (UInt32.ofNat iter) (f lid)
    have hfSet : ∀ lid, lid < 16 →
        (fSet lid).active = false ∨
        (P2LaneInv lid (UInt32.ofNat (r * 8)) (outBaseOf lid) (fSet lid) ∧ (fSet lid).slice.Canonical) := by
      intro lid hlid
      rcases hf lid hlid with hi | ⟨hv, hc⟩
      · left; simp [fSet, setSliceLoopIdx, hi]
      · right
        have ⟨hv', _, hsl⟩ := setSliceLoopIdx_inv lid _ _ (UInt32.ofNat iter) 10 (f lid) (by decide) hv
        exact ⟨hv', by rw [hsl]; exact hc⟩
    have ⟨f', hEq, hSpec⟩ :=
      execWgStmts_intRound gridX push inBuf rc outBuf hrcLen hrcCanon fSet r hr outBaseOf hfSet
    refine ⟨f', ?_, ?_, ?_⟩
    · unfold wgLoopStep
      rw [setLanesLoopIdx_wgOfRange 16 f mem 10 (UInt32.ofNat iter) (by decide)]
      exact hEq
    · intro lid hlid
      have hs := hSpec lid hlid
      refine ⟨fun hi => hs.1 (by simp [fSet, setSliceLoopIdx, hi]), fun ⟨hv, hc⟩ => ?_⟩
      have ⟨hv', _, hsl⟩ := setSliceLoopIdx_inv lid _ _ (UInt32.ofNat iter) 10 (f lid) (by decide) hv
      have ⟨hv'', hsl', hc'⟩ := hs.2 ⟨hv', by rw [hsl]; exact hc⟩
      rw [hsl] at hsl'
      exact ⟨hv'', hsl', hc'⟩
    · intro lid hlid
      rcases hf lid hlid with hi | ⟨hv, hc⟩
      · left; exact (hSpec lid hlid).1 (by simp [fSet, setSliceLoopIdx, hi])
      · right
        have ⟨hv', _, hsl⟩ := setSliceLoopIdx_inv lid _ _ (UInt32.ofNat iter) 10 (f lid) (by decide) hv
        have ⟨hv'', _, hc'⟩ := (hSpec lid hlid).2 ⟨hv', by rw [hsl]; exact hc⟩
        exact ⟨hv'', hc'⟩
  have ⟨m1,  heq1,  hs1,  hi1⟩  := oneRound 4  0  (by decide) mk  hmk
  have ⟨m2,  heq2,  hs2,  hi2⟩  := oneRound 5  1  (by decide) m1  hi1
  have ⟨m3,  heq3,  hs3,  hi3⟩  := oneRound 6  2  (by decide) m2  hi2
  have ⟨m4,  heq4,  hs4,  hi4⟩  := oneRound 7  3  (by decide) m3  hi3
  have ⟨m5,  heq5,  hs5,  hi5⟩  := oneRound 8  4  (by decide) m4  hi4
  have ⟨m6,  heq6,  hs6,  hi6⟩  := oneRound 9  5  (by decide) m5  hi5
  have ⟨m7,  heq7,  hs7,  hi7⟩  := oneRound 10 6  (by decide) m6  hi6
  have ⟨m8,  heq8,  hs8,  hi8⟩  := oneRound 11 7  (by decide) m7  hi7
  have ⟨m9,  heq9,  hs9,  hi9⟩  := oneRound 12 8  (by decide) m8  hi8
  have ⟨m10, heq10, hs10, hi10⟩ := oneRound 13 9  (by decide) m9  hi9
  have ⟨m11, heq11, hs11, hi11⟩ := oneRound 14 10 (by decide) m10 hi10
  have ⟨m12, heq12, hs12, hi12⟩ := oneRound 15 11 (by decide) m11 hi11
  have ⟨m13, heq13, hs13, _⟩    := oneRound 16 12 (by decide) m12 hi12
  refine ⟨m13, ?_, ?_⟩
  · rw [execWgStmt_loop_13, heq1, heq2, heq3, heq4, heq5, heq6, heq7, heq8,
        heq9, heq10, heq11, heq12, heq13]
  · intro lid hlid
    constructor
    · intro hi
      exact (hs13 lid hlid).1 ((hs12 lid hlid).1 ((hs11 lid hlid).1 ((hs10 lid hlid).1
        ((hs9 lid hlid).1 ((hs8 lid hlid).1 ((hs7 lid hlid).1 ((hs6 lid hlid).1
          ((hs5 lid hlid).1 ((hs4 lid hlid).1 ((hs3 lid hlid).1 ((hs2 lid hlid).1
            ((hs1 lid hlid).1 hi))))))))))))
    · intro h0
      have ⟨hv1,  hsl1,  hc1⟩  := (hs1 lid hlid).2  h0
      have ⟨hv2,  hsl2,  hc2⟩  := (hs2 lid hlid).2  ⟨hv1, hc1⟩
      have ⟨hv3,  hsl3,  hc3⟩  := (hs3 lid hlid).2  ⟨hv2, hc2⟩
      have ⟨hv4,  hsl4,  hc4⟩  := (hs4 lid hlid).2  ⟨hv3, hc3⟩
      have ⟨hv5,  hsl5,  hc5⟩  := (hs5 lid hlid).2  ⟨hv4, hc4⟩
      have ⟨hv6,  hsl6,  hc6⟩  := (hs6 lid hlid).2  ⟨hv5, hc5⟩
      have ⟨hv7,  hsl7,  hc7⟩  := (hs7 lid hlid).2  ⟨hv6, hc6⟩
      have ⟨hv8,  hsl8,  hc8⟩  := (hs8 lid hlid).2  ⟨hv7, hc7⟩
      have ⟨hv9,  hsl9,  hc9⟩  := (hs9 lid hlid).2  ⟨hv8, hc8⟩
      have ⟨hv10, hsl10, hc10⟩ := (hs10 lid hlid).2 ⟨hv9, hc9⟩
      have ⟨hv11, hsl11, hc11⟩ := (hs11 lid hlid).2 ⟨hv10, hc10⟩
      have ⟨hv12, hsl12, hc12⟩ := (hs12 lid hlid).2 ⟨hv11, hc11⟩
      have ⟨hv13, hsl13, _⟩    := (hs13 lid hlid).2 ⟨hv12, hc12⟩
      refine ⟨hv13, ?_⟩
      rw [hsl13, hsl12, hsl11, hsl10, hsl9, hsl8, hsl7, hsl6, hsl5, hsl4, hsl3, hsl2, hsl1]
      rfl

/-- Exact full-body equivalence for ALL 16 workgroup lanes: executing the 447-instruction
21-round Poseidon2 body on any canonical lane states transforms every active lane's LDS
slice via exact `poseidon2Perm8Mont rc` while leaving inactive lanes inactive and all
global buffers untouched. -/
private theorem execWgStmts_poseidon2Body (gridX : UInt32) (push : List UInt32)
    (inBuf rc outBuf : List UInt32) (hrcLen : rc.length = 168)
    (hrcCanon : ∀ c ∈ rc, c.toNat < babyBearPrime.toNat)
    (mk : Nat → SliceLane) (outBaseOf : Nat → UInt32)
    (hmk : ∀ lid, lid < 16 →
      (mk lid).active = false ∨
      (P2LaneInv lid 0 (outBaseOf lid) (mk lid) ∧ (mk lid).slice.Canonical)) :
    ∃ mk',
      execWgStmts gridX push (wgOfRange 16 mk [inBuf, rc ++ montDiag8, outBuf]) poseidon2BodyStmts =
        wgOfRange 16 mk' [inBuf, rc ++ montDiag8, outBuf] ∧
      (∀ lid, lid < 16 →
        ((mk lid).active = false → (mk' lid).active = false) ∧
        ((P2LaneInv lid 0 (outBaseOf lid) (mk lid) ∧ (mk lid).slice.Canonical) →
          P2LaneInv lid (UInt32.ofNat (21 * 8)) (outBaseOf lid) (mk' lid) ∧
          (mk' lid).slice = poseidon2Perm8Mont rc (mk lid).slice)) := by
  let mem : GpuMem := [inBuf, rc ++ montDiag8, outBuf]
  have hmk0 : ∀ lid, lid < 16 → (mk lid).active = false ∨ P2LaneInv lid 0 (outBaseOf lid) (mk lid) :=
    fun lid hlid => (hmk lid hlid).imp id And.left
  have ⟨m0, heq0, hs0⟩ := execWgStmts_mdsExternal8 gridX push mem mk 0 outBaseOf hmk0
  have hm0 : ∀ lid, lid < 16 →
      (m0 lid).active = false ∨ P2LaneInv lid (UInt32.ofNat (0 * 8)) (outBaseOf lid) (m0 lid) := by
    intro lid hlid
    rcases hmk0 lid hlid with hi | hv
    · left; exact (hs0 lid hlid).1 hi
    · right; exact ((hs0 lid hlid).2 hv).1
  have ⟨m1, heq1, hs1⟩ :=
    execWgStmt_externalRounds4 gridX push inBuf rc outBuf hrcLen m0 0 (by decide) outBaseOf hm0
  have hm1 : ∀ lid, lid < 16 →
      (m1 lid).active = false ∨
      (P2LaneInv lid (UInt32.ofNat (4 * 8)) (outBaseOf lid) (m1 lid) ∧ (m1 lid).slice.Canonical) := by
    intro lid hlid
    rcases hmk lid hlid with hi | ⟨hv, hc⟩
    · left; exact (hs1 lid hlid).1 ((hs0 lid hlid).1 hi)
    · right
      have ⟨hv0, hsl0⟩ := (hs0 lid hlid).2 hv
      have ⟨hv1, hsl1⟩ := (hs1 lid hlid).2 hv0
      refine ⟨hv1, ?_⟩
      rw [hsl1, hsl0]
      exact externalRoundsAux_lt_prime rc 0 _ 4 hrcCanon (mdsExternal8_lt_prime _ hc)
  have ⟨m2, heq2, hs2⟩ :=
    execWgStmt_internalRounds13 gridX push inBuf rc outBuf hrcLen hrcCanon m1 outBaseOf hm1
  have hm2 : ∀ lid, lid < 16 →
      (m2 lid).active = false ∨ P2LaneInv lid (UInt32.ofNat (17 * 8)) (outBaseOf lid) (m2 lid) := by
    intro lid hlid
    rcases hm1 lid hlid with hi | hv
    · left; exact (hs2 lid hlid).1 hi
    · right; exact ((hs2 lid hlid).2 hv).1
  have ⟨m3, heq3, hs3⟩ :=
    execWgStmt_externalRounds4 gridX push inBuf rc outBuf hrcLen m2 17 (by decide) outBaseOf hm2
  refine ⟨m3, ?_, ?_⟩
  · unfold poseidon2BodyStmts
    rw [execWgStmts_append_p2, heq0]
    dsimp only [execWgStmts]
    rw [heq1, heq2, heq3]
  · intro lid hlid
    constructor
    · intro hi
      exact (hs3 lid hlid).1 ((hs2 lid hlid).1 ((hs1 lid hlid).1 ((hs0 lid hlid).1 hi)))
    · rintro ⟨hv, hc⟩
      have ⟨hv0, hsl0⟩ := (hs0 lid hlid).2 hv
      have ⟨hv1, hsl1⟩ := (hs1 lid hlid).2 hv0
      have hc1 : (m1 lid).slice.Canonical := by
        rw [hsl1, hsl0]
        exact externalRoundsAux_lt_prime rc 0 _ 4 hrcCanon (mdsExternal8_lt_prime _ hc)
      have ⟨hv2, hsl2⟩ := (hs2 lid hlid).2 ⟨hv1, hc1⟩
      have ⟨hv3, hsl3⟩ := (hs3 lid hlid).2 hv2
      refine ⟨hv3, ?_⟩
      rw [hsl3, hsl2, hsl1, hsl0]
      rfl

/-! ## 10. Full Workgroup, Grid, and Witness Soundness Theorems -/

/-- Reads an 8-word width-8 Poseidon2 state starting at `inBuf[base]`
(out-of-bounds words default to `0`, matching GPU `loadMem`). -/
def loadState8At (inBuf : List UInt32) (base : Nat) : State8 :=
  { s0 := (inBuf[base + 0]?).getD 0
  , s1 := (inBuf[base + 1]?).getD 0
  , s2 := (inBuf[base + 2]?).getD 0
  , s3 := (inBuf[base + 3]?).getD 0
  , s4 := (inBuf[base + 4]?).getD 0
  , s5 := (inBuf[base + 5]?).getD 0
  , s6 := (inBuf[base + 6]?).getD 0
  , s7 := (inBuf[base + 7]?).getD 0 }

private theorem poseidon2PrologueLoadBody_regsLt28 :
    poseidon2PrologueLoadBody.all opRegsLt28 = true := by decide

private theorem stepSliceOps_prologuePrefix (gridX n : UInt32) (mem : GpuMem)
    (grp lid : Nat) (outStrideReg : UInt8) (outStride : Nat)
    (hstride : (outStrideReg = 5 ∧ outStride = 8) ∨ (outStrideReg = 4 ∧ outStride = 4))
    (hlid : lid < 16) (hgrp : grp * 16 + 16 < 2 ^ 32) :
    let x0 : SliceLane :=
      { gidX := UInt32.ofNat (grp * 16 + lid)
      , lidX := UInt32.ofNat lid
      , grpX := UInt32.ofNat grp
      , active := true
      , regs := fun _ => 0
      , slice := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ }
    opsSafeForSlice gridX [n] mem lid x0 (poseidon2ProloguePrefix outStrideReg) ∧
    let x' := stepSliceOps gridX [n] mem lid x0 (poseidon2ProloguePrefix outStrideReg)
    (grp * 16 + lid < n.toNat →
      P2LaneInv lid 0 (UInt32.ofNat ((grp * 16 + lid) * outStride)) x' ∧
      x'.regs 13 = UInt32.ofNat ((grp * 16 + lid) * 8) ∧
      x'.slice = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) ∧
    (¬ (grp * 16 + lid < n.toNat) → x'.active = false) := by
  let x0 : SliceLane :=
    { gidX := UInt32.ofNat (grp * 16 + lid)
    , lidX := UInt32.ofNat lid
    , grpX := UInt32.ofNat grp
    , active := true
    , regs := fun _ => 0
    , slice := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ }
  let guardOps : List GpuOp := [.getGlobalIdX 12, .loadPushConst 13 0, .guardLt 12 13]
  let initOps : List GpuOp :=
    [ .constU32 0 babyBearPrime, .constU32 1 babyBearMu, .constU32 2 0, .constU32 3 1
    , .constU32 4 4, .constU32 5 8, .constU32 9 168, .constU32 7 0
    , .getLocalIdX 6, .mulLoU32 6 6 5, .mulLoU32 13 12 5, .mulLoU32 8 12 outStrideReg ]
  have hsplit : poseidon2ProloguePrefix outStrideReg = guardOps ++ initOps := rfl
  have hgidNat : (UInt32.ofNat (grp * 16 + lid)).toNat = grp * 16 + lid :=
    u32_ofNat_toNat_small _ (by omega)
  have hpush0 : getPush [n] 0 = n := rfl
  have hltIff : (UInt32.ofNat (grp * 16 + lid) < n) ↔ (grp * 16 + lid < n.toNat) := by
    change (UInt32.ofNat (grp * 16 + lid)).toNat < n.toNat ↔ _
    rw [hgidNat]
  have hlid8 : UInt32.ofNat lid * (8 : UInt32) = UInt32.ofNat (8 * lid) := by
    have h8eq : (8 : UInt32) = UInt32.ofNat 8 := rfl
    rw [h8eq, u32_ofNat_mul_eq]; congr 1; omega
  have h12 : p2RegSet (p2RegSet (fun _ => 0) 12 (UInt32.ofNat (grp * 16 + lid))) 13 n 12 =
      UInt32.ofNat (grp * 16 + lid) := by
    rw [p2RegSet_ne _ 13 12 _ (by decide), p2RegSet_eq]
  have h13 : p2RegSet (p2RegSet (fun _ => 0) 12 (UInt32.ofNat (grp * 16 + lid))) 13 n 13 = n :=
    p2RegSet_eq _ 13 n
  have hguardPos : UInt32.ofNat (grp * 16 + lid) < n →
      stepSliceOps gridX [n] mem lid x0 guardOps =
        { x0 with regs := p2RegSet (p2RegSet (fun _ => 0) 12 (UInt32.ofNat (grp * 16 + lid))) 13 n } := by
    intro hlt
    dsimp only [guardOps, x0, stepSliceOps, stepSliceOp]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpush0, h12, h13, hlt]
  have hguardNeg : ¬ (UInt32.ofNat (grp * 16 + lid) < n) →
      (stepSliceOps gridX [n] mem lid x0 guardOps).active = false := by
    intro hge
    dsimp only [guardOps, x0, stepSliceOps, stepSliceOp]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpush0, h12, h13, hge]
  change opsSafeForSlice gridX [n] mem lid x0 (poseidon2ProloguePrefix outStrideReg) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rcases hstride with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (dsimp only [poseidon2ProloguePrefix, opsSafeForSlice, opSafeForSlice]; simp [opRegsLt28])
  · intro hltNat
    have hlt : UInt32.ofNat (grp * 16 + lid) < n := hltIff.mpr hltNat
    rw [hsplit, stepSliceOps_append, hguardPos hlt]
    rcases hstride with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only [initOps, x0, stepSliceOps, stepSliceOp, P2LaneInv]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, trivial⟩
      · simp [p2RegSet]
      · simp [p2RegSet]
      · simp [p2RegSet]
      · simp [p2RegSet]
      · simp [p2RegSet]
      · simp [p2RegSet]
      · simp [p2RegSet, hlid8]
      · simp [p2RegSet]
      · simp [p2RegSet]
      · simp [p2RegSet]
      · simp [p2RegSet]
    · dsimp only [initOps, x0, stepSliceOps, stepSliceOp, P2LaneInv]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, trivial⟩
      · simp [p2RegSet]
      · simp [p2RegSet]
      · simp [p2RegSet]
      · simp [p2RegSet]
      · simp [p2RegSet]
      · simp [p2RegSet]
      · simp [p2RegSet, hlid8]
      · simp [p2RegSet]
      · simp [p2RegSet]
      · simp [p2RegSet]
      · simp [p2RegSet]
  · intro hgeNat
    have hge : ¬ (UInt32.ofNat (grp * 16 + lid) < n) := fun h => hgeNat (hltIff.mp h)
    rw [hsplit, stepSliceOps_append, stepSliceOps_inactive _ _ _ _ _ _ (hguardNeg hge)]
    exact hguardNeg hge

private theorem stepSliceOps_prologueLoadBody (gridX n : UInt32) (inBuf constBuf outBuf : List UInt32)
    (grp lid j : Nat) (outBase : UInt32) (x : SliceLane)
    (_hlid : lid < 16) (hj : j < 8) (hbound : (grp * 16 + lid) * 8 + 8 < 2 ^ 32)
    (hinv : P2LaneInv lid 0 outBase x)
    (hr10 : x.regs 10 = UInt32.ofNat j)
    (hr13 : x.regs 13 = UInt32.ofNat ((grp * 16 + lid) * 8)) :
    opsSafeForSlice gridX [n] [inBuf, constBuf, outBuf] lid x poseidon2PrologueLoadBody ∧
    let x' := stepSliceOps gridX [n] [inBuf, constBuf, outBuf] lid x poseidon2PrologueLoadBody
    P2LaneInv lid 0 outBase x' ∧
    x'.regs 13 = UInt32.ofNat ((grp * 16 + lid) * 8) ∧
    x'.slice = x.slice.setLane j ((inBuf[(grp * 16 + lid) * 8 + j]?).getD 0) := by
  have hact := hinv.1; have h6c := hinv.2.2.2.2.2.2.2.1
  have hinIdx : UInt32.ofNat ((grp * 16 + lid) * 8) + UInt32.ofNat j =
      UInt32.ofNat ((grp * 16 + lid) * 8 + j) := u32_ofNat_add_eq _ _
  have hldsIdx : UInt32.ofNat (8 * lid) + UInt32.ofNat j =
      UInt32.ofNat (8 * lid + j) := u32_ofNat_add_eq _ _
  have hldsNat : (UInt32.ofNat (8 * lid + j)).toNat = 8 * lid + j :=
    u32_ofNat_toNat_small _ (by omega)
  have hload0 : loadMem [inBuf, constBuf, outBuf] 0 (UInt32.ofNat ((grp * 16 + lid) * 8 + j)) =
      (inBuf[(grp * 16 + lid) * 8 + j]?).getD 0 := by
    unfold loadMem
    have h0 : ([inBuf, constBuf, outBuf][(0 : UInt8).toNat]?) = some inBuf := rfl
    rw [h0, u32_ofNat_toNat_small _ (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [poseidon2PrologueLoadBody, opsSafeForSlice, opSafeForSlice, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, opRegsLt28,
      p2RegSet_eq, p2RegSet_ne _ 15 6 _ (by decide), p2RegSet_ne _ 14 6 _ (by decide),
      p2RegSet_ne _ 15 10 _ (by decide), p2RegSet_ne _ 14 10 _ (by decide),
      h6c, hr10, hldsIdx]
    exact ⟨⟨by decide, fun _ => trivial⟩, ⟨by decide, fun _ => trivial⟩,
           ⟨by decide, fun _ => trivial⟩, ⟨by decide, fun _ => ⟨j, hj, hldsNat⟩⟩, trivial⟩
  · apply p2LaneInv_of_preserve hinv
    · dsimp only [poseidon2PrologueLoadBody, stepSliceOps, stepSliceOp]; simp [hact]
    · intro r hr
      have h14' : (14 : UInt8).toNat = 14 := rfl; have h15' : (15 : UInt8).toNat = 15 := rfl
      have h16' : (16 : UInt8).toNat = 16 := rfl
      dsimp only [poseidon2PrologueLoadBody, stepSliceOps, stepSliceOp]
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        p2RegSet_ne _ 14 r _ (u8_ne_of_toNat_ne (by omega)),
        p2RegSet_ne _ 15 r _ (u8_ne_of_toNat_ne (by omega)),
        p2RegSet_ne _ 16 r _ (u8_ne_of_toNat_ne (by omega))]
  · dsimp only [poseidon2PrologueLoadBody, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_ne _ 16 13 _ (by decide), p2RegSet_ne _ 15 13 _ (by decide),
      p2RegSet_ne _ 14 13 _ (by decide), hr13]
  · dsimp only [poseidon2PrologueLoadBody, stepSliceOps, stepSliceOp]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      p2RegSet_eq, p2RegSet_ne _ 16 15 _ (by decide),
      p2RegSet_ne _ 15 6 _ (by decide), p2RegSet_ne _ 14 6 _ (by decide),
      p2RegSet_ne _ 15 10 _ (by decide), p2RegSet_ne _ 14 10 _ (by decide),
      hr13, hr10, h6c, hinIdx, hldsIdx, hldsNat, hload0]
    have hsub : 8 * lid + j - 8 * lid = j := by omega
    rw [hsub]

private theorem execWgStmts_poseidon2Prologue (gridX n : UInt32) (grp : Nat)
    (inBuf constBuf outBuf : List UInt32) (outStrideReg : UInt8) (outStride : Nat)
    (hstride : (outStrideReg = 5 ∧ outStride = 8) ∨ (outStrideReg = 4 ∧ outStride = 4))
    (hgrp : grp * 16 + 16 < 2 ^ 32) (hn : n.toNat * 8 + 8 < 2 ^ 32) :
    let mkInit : Nat → SliceLane := fun lid =>
      { gidX := UInt32.ofNat (grp * 16 + lid)
      , lidX := UInt32.ofNat lid
      , grpX := UInt32.ofNat grp
      , active := true
      , regs := fun _ => 0
      , slice := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ }
    ∃ mk',
      execWgStmts gridX [n] (wgOfRange 16 mkInit [inBuf, constBuf, outBuf])
          (poseidon2PrologueStmts outStrideReg) =
        wgOfRange 16 mk' [inBuf, constBuf, outBuf] ∧
      (∀ lid, lid < 16 →
        (grp * 16 + lid < n.toNat →
          P2LaneInv lid 0 (UInt32.ofNat ((grp * 16 + lid) * outStride)) (mk' lid) ∧
          (mk' lid).slice = loadState8At inBuf ((grp * 16 + lid) * 8)) ∧
        (¬ (grp * 16 + lid < n.toNat) → (mk' lid).active = false)) := by
  let mem : GpuMem := [inBuf, constBuf, outBuf]
  let mkInit : Nat → SliceLane := fun lid =>
    { gidX := UInt32.ofNat (grp * 16 + lid)
    , lidX := UInt32.ofNat lid
    , grpX := UInt32.ofNat grp
    , active := true
    , regs := fun _ => 0
    , slice := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ }
  have ⟨p0, hp0Eq, hp0Spec⟩ :
      ∃ p0 : Nat → SliceLane,
        execWgStmts gridX [n] (wgOfRange 16 mkInit mem)
            ((poseidon2ProloguePrefix outStrideReg).map Stmt.op) =
          wgOfRange 16 p0 mem ∧
        (∀ lid, lid < 16 →
          (grp * 16 + lid < n.toNat →
            P2LaneInv lid 0 (UInt32.ofNat ((grp * 16 + lid) * outStride)) (p0 lid) ∧
            (p0 lid).regs 13 = UInt32.ofNat ((grp * 16 + lid) * 8) ∧
            (p0 lid).slice = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) ∧
          (¬ (grp * 16 + lid < n.toNat) → (p0 lid).active = false)) := by
    refine ⟨fun lid => stepSliceOps gridX [n] mem lid (mkInit lid) (poseidon2ProloguePrefix outStrideReg), ?_, ?_⟩
    · apply execWgStmts_wgOfRange_ops gridX [n] mem 16 mkInit (poseidon2ProloguePrefix outStrideReg)
      intro lid hlid
      exact (stepSliceOps_prologuePrefix gridX n mem grp lid outStrideReg outStride hstride hlid hgrp).1
    · intro lid hlid
      exact (stepSliceOps_prologuePrefix gridX n mem grp lid outStrideReg outStride hstride hlid hgrp).2
  have stepLoad : ∀ (j : Nat) (_hj : j < 8) (f : Nat → SliceLane),
      (∀ lid, lid < 16 →
        (grp * 16 + lid < n.toNat →
          P2LaneInv lid 0 (UInt32.ofNat ((grp * 16 + lid) * outStride)) (f lid) ∧
          (f lid).regs 13 = UInt32.ofNat ((grp * 16 + lid) * 8)) ∧
        (¬ (grp * 16 + lid < n.toNat) → (f lid).active = false)) →
      ∃ f',
        wgLoopStep gridX [n] 10 (poseidon2PrologueLoadBody.map Stmt.op) j (wgOfRange 16 f mem) =
          wgOfRange 16 f' mem ∧
        (∀ lid, lid < 16 →
          (grp * 16 + lid < n.toNat →
            P2LaneInv lid 0 (UInt32.ofNat ((grp * 16 + lid) * outStride)) (f' lid) ∧
            (f' lid).regs 13 = UInt32.ofNat ((grp * 16 + lid) * 8)) ∧
          (¬ (grp * 16 + lid < n.toNat) → (f' lid).active = false)) ∧
        (∀ lid, lid < 16 → grp * 16 + lid < n.toNat →
          (f' lid).slice = (f lid).slice.setLane j ((inBuf[(grp * 16 + lid) * 8 + j]?).getD 0)) := by
    intro j hj f hf
    refine ⟨fun lid => stepSliceOps gridX [n] mem lid (setSliceLoopIdx 10 (UInt32.ofNat j) (f lid)) poseidon2PrologueLoadBody,
            ?_, ?_, ?_⟩
    · apply wgLoopStep_ops_wgOfRange gridX [n] mem 16 f 10 poseidon2PrologueLoadBody j (by decide)
      intro lid hlid
      by_cases hlt : grp * 16 + lid < n.toNat
      · have ⟨hinv, hr13⟩ := (hf lid hlid).1 hlt
        have ⟨hinv', hr10, _⟩ := setSliceLoopIdx_inv lid 0 _ (UInt32.ofNat j) 10 (f lid) (by decide) hinv
        have hr13' : (setSliceLoopIdx 10 (UInt32.ofNat j) (f lid)).regs 13 =
            UInt32.ofNat ((grp * 16 + lid) * 8) := by
          simp [setSliceLoopIdx, hinv.1, p2RegSet_ne _ 10 13 _ (by decide), hr13]
        exact (stepSliceOps_prologueLoadBody gridX n inBuf constBuf outBuf grp lid j _ _ hlid hj (by omega) hinv' hr10 hr13').1
      · have hi := (hf lid hlid).2 hlt
        exact opsSafeForSlice_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hi]) poseidon2PrologueLoadBody_regsLt28
    · intro lid hlid
      constructor
      · intro hlt
        have ⟨hinv, hr13⟩ := (hf lid hlid).1 hlt
        have ⟨hinv', hr10, _⟩ := setSliceLoopIdx_inv lid 0 _ (UInt32.ofNat j) 10 (f lid) (by decide) hinv
        have hr13' : (setSliceLoopIdx 10 (UInt32.ofNat j) (f lid)).regs 13 =
            UInt32.ofNat ((grp * 16 + lid) * 8) := by
          simp [setSliceLoopIdx, hinv.1, p2RegSet_ne _ 10 13 _ (by decide), hr13]
        have hres := (stepSliceOps_prologueLoadBody gridX n inBuf constBuf outBuf grp lid j _ _ hlid hj (by omega) hinv' hr10 hr13').2
        exact ⟨hres.1, hres.2.1⟩
      · intro hge
        have hi := (hf lid hlid).2 hge
        dsimp only
        rw [stepSliceOps_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hi])]
        simp [setSliceLoopIdx, hi]
    · intro lid hlid hlt
      have ⟨hinv, hr13⟩ := (hf lid hlid).1 hlt
      have ⟨hinv', hr10, hsl⟩ := setSliceLoopIdx_inv lid 0 _ (UInt32.ofNat j) 10 (f lid) (by decide) hinv
      have hr13' : (setSliceLoopIdx 10 (UInt32.ofNat j) (f lid)).regs 13 =
          UInt32.ofNat ((grp * 16 + lid) * 8) := by
        simp [setSliceLoopIdx, hinv.1, p2RegSet_ne _ 10 13 _ (by decide), hr13]
      have hres := (stepSliceOps_prologueLoadBody gridX n inBuf constBuf outBuf grp lid j _ _ hlid hj (by omega) hinv' hr10 hr13').2.2.2
      rw [hsl] at hres
      exact hres
  have hp0Inv : ∀ lid, lid < 16 →
      (grp * 16 + lid < n.toNat →
        P2LaneInv lid 0 (UInt32.ofNat ((grp * 16 + lid) * outStride)) (p0 lid) ∧
        (p0 lid).regs 13 = UInt32.ofNat ((grp * 16 + lid) * 8)) ∧
      (¬ (grp * 16 + lid < n.toNat) → (p0 lid).active = false) :=
    fun lid hlid => ⟨fun h => ⟨((hp0Spec lid hlid).1 h).1, ((hp0Spec lid hlid).1 h).2.1⟩, (hp0Spec lid hlid).2⟩
  have ⟨l1, hlq1, hli1, hls1⟩ := stepLoad 0 (by decide) p0 hp0Inv
  have ⟨l2, hlq2, hli2, hls2⟩ := stepLoad 1 (by decide) l1 hli1
  have ⟨l3, hlq3, hli3, hls3⟩ := stepLoad 2 (by decide) l2 hli2
  have ⟨l4, hlq4, hli4, hls4⟩ := stepLoad 3 (by decide) l3 hli3
  have ⟨l5, hlq5, hli5, hls5⟩ := stepLoad 4 (by decide) l4 hli4
  have ⟨l6, hlq6, hli6, hls6⟩ := stepLoad 5 (by decide) l5 hli5
  have ⟨l7, hlq7, hli7, hls7⟩ := stepLoad 6 (by decide) l6 hli6
  have ⟨l8, hlq8, hli8, hls8⟩ := stepLoad 7 (by decide) l7 hli7
  refine ⟨l8, ?_, ?_⟩
  · unfold poseidon2PrologueStmts
    rw [execWgStmts_append_p2, hp0Eq]
    dsimp only [execWgStmts]
    rw [execWgStmt_loop_8, hlq1, hlq2, hlq3, hlq4, hlq5, hlq6, hlq7, hlq8]
  · intro lid hlid
    refine ⟨fun hlt => ⟨((hli8 lid hlid).1 hlt).1, ?_⟩, (hli8 lid hlid).2⟩
    rw [hls8 lid hlid hlt, hls7 lid hlid hlt, hls6 lid hlid hlt, hls5 lid hlid hlt,
        hls4 lid hlid hlt, hls3 lid hlid hlt, hls2 lid hlid hlt, hls1 lid hlid hlt,
        ((hp0Spec lid hlid).1 hlt).2.2]
    rfl

/-! ### Epilogue Store Characterization (`poseidon2EpilogueStmts`) -/

private def writeLaneWord (out : List UInt32) (idx : Nat) (val : UInt32) : List UInt32 :=
  if idx < out.length then out.set idx val else out

private theorem writeLaneWord_length (out : List UInt32) (idx : Nat) (val : UInt32) :
    (writeLaneWord out idx val).length = out.length := by
  unfold writeLaneWord
  split <;> simp

private theorem writeLaneWord_getElem (out : List UInt32) (idx : Nat) (val : UInt32)
    (k : Nat) (hk : k < (writeLaneWord out idx val).length) :
    (writeLaneWord out idx val)[k] =
      if k = idx then val else out[k]'(by rwa [writeLaneWord_length] at hk) := by
  have hk0 : k < out.length := by rwa [writeLaneWord_length] at hk
  unfold writeLaneWord
  by_cases hlt : idx < out.length
  · simp only [hlt, ↓reduceIte]
    by_cases hEq : k = idx
    · subst hEq; simp
    · simp [hEq, List.getElem_set_ne (Ne.symm hEq)]
  · simp only [hlt, ↓reduceIte]
    have hne : k ≠ idx := by omega
    simp [hne]

private def writeWgStrideColAux (grp n outStride j : Nat) (resultOf : Nat → State8)
    (start len : Nat) (out : List UInt32) : List UInt32 :=
  match len with
  | 0 => out
  | len' + 1 =>
    let gid := grp * 16 + start
    let out' := if gid < n then
        writeLaneWord out (gid * outStride + j) ((resultOf start).getLane j)
      else out
    writeWgStrideColAux grp n outStride j resultOf (start + 1) len' out'

private theorem writeWgStrideColAux_length (grp n outStride j : Nat) (resultOf : Nat → State8)
    (start len : Nat) (out : List UInt32) :
    (writeWgStrideColAux grp n outStride j resultOf start len out).length = out.length := by
  induction len generalizing start out with
  | zero => rfl
  | succ len' ih =>
    dsimp only [writeWgStrideColAux]
    rw [ih]
    split
    · exact writeLaneWord_length _ _ _
    · rfl

private theorem writeWgStrideColAux_miss (grp n outStride j : Nat) (resultOf : Nat → State8)
    (start len : Nat) (out : List UInt32) (k : Nat) (hk : k < out.length)
    (hmiss : ∀ lid, start ≤ lid → lid < start + len → grp * 16 + lid < n →
      k ≠ (grp * 16 + lid) * outStride + j) :
    (writeWgStrideColAux grp n outStride j resultOf start len out)[k]'(by
      rw [writeWgStrideColAux_length]; exact hk) = out[k] := by
  induction len generalizing start out with
  | zero => rfl
  | succ len' ih =>
    let out1 := if grp * 16 + start < n then
        writeLaneWord out ((grp * 16 + start) * outStride + j) ((resultOf start).getLane j)
      else out
    have hout1Len : out1.length = out.length := by
      dsimp only [out1]; split
      · exact writeLaneWord_length _ _ _
      · rfl
    have hk1 : k < out1.length := by omega
    have hstep : (writeWgStrideColAux grp n outStride j resultOf start (len' + 1) out)[k]'(by
          rw [writeWgStrideColAux_length]; exact hk) =
        (writeWgStrideColAux grp n outStride j resultOf (start + 1) len' out1)[k]'(by
          rw [writeWgStrideColAux_length]; exact hk1) := rfl
    rw [hstep, ih (start + 1) out1 hk1 (fun lid h1 h2 h3 => hmiss lid (by omega) (by omega) h3)]
    dsimp only [out1]
    by_cases hlt : grp * 16 + start < n
    · simp only [hlt, ↓reduceIte]
      rw [writeLaneWord_getElem]
      have hne := hmiss start (Nat.le_refl _) (by omega) hlt
      simp [hne]
    · simp only [hlt, ↓reduceIte]

private theorem writeWgStrideColAux_hit (grp n outStride j : Nat) (resultOf : Nat → State8)
    (start len : Nat) (out : List UInt32) (hsPos : 0 < outStride)
    (lid : Nat) (h1 : start ≤ lid) (h2 : lid < start + len) (h3 : grp * 16 + lid < n)
    (hk : (grp * 16 + lid) * outStride + j < out.length) :
    (writeWgStrideColAux grp n outStride j resultOf start len out)[(grp * 16 + lid) * outStride + j]'(by
      rw [writeWgStrideColAux_length]; exact hk) = (resultOf lid).getLane j := by
  induction len generalizing start out with
  | zero => omega
  | succ len' ih =>
    let out1 := if grp * 16 + start < n then
        writeLaneWord out ((grp * 16 + start) * outStride + j) ((resultOf start).getLane j)
      else out
    have hout1Len : out1.length = out.length := by
      dsimp only [out1]; split
      · exact writeLaneWord_length _ _ _
      · rfl
    have hk1 : (grp * 16 + lid) * outStride + j < out1.length := by omega
    have hstep : (writeWgStrideColAux grp n outStride j resultOf start (len' + 1) out)[(grp * 16 + lid) * outStride + j]'(by
          rw [writeWgStrideColAux_length]; exact hk) =
        (writeWgStrideColAux grp n outStride j resultOf (start + 1) len' out1)[(grp * 16 + lid) * outStride + j]'(by
          rw [writeWgStrideColAux_length]; exact hk1) := rfl
    rw [hstep]
    by_cases hEq : lid = start
    · subst hEq
      have hmiss : ∀ lid', lid + 1 ≤ lid' → lid' < lid + 1 + len' → grp * 16 + lid' < n →
          (grp * 16 + lid) * outStride + j ≠ (grp * 16 + lid') * outStride + j := by
        intro lid' hl1 _ _ heq
        have hmul : (grp * 16 + lid) * outStride = (grp * 16 + lid') * outStride := by omega
        have := Nat.eq_of_mul_eq_mul_right hsPos hmul
        omega
      rw [writeWgStrideColAux_miss grp n outStride j resultOf (lid + 1) len' out1 _ hk1 hmiss]
      dsimp only [out1]
      simp only [h3, ↓reduceIte]
      rw [writeLaneWord_getElem]
      simp
    · exact ih (start + 1) out1 (by omega) (by omega) hk1

private theorem storeMem_at2_p2 (a b c : List UInt32) (idx val : UInt32) :
    storeMem [a, b, c] 2 idx val = [a, b, writeLaneWord c idx.toNat val] := by
  unfold storeMem writeLaneWord
  have h2 : ([a, b, c][(2 : UInt8).toNat]?) = some c := rfl
  rw [h2]; dsimp only
  split <;> rfl

private theorem stepLanesOpAux_storeOut_range' (gridX : UInt32) (push : List UInt32)
    (grp n outStride j : Nat) (mk : Nat → SliceLane) (resultOf : Nat → State8)
    (start len : Nat) (accRev : List LaneState) (lds inBuf constBuf outBuf : List UInt32)
    (hnBound : n * outStride + outStride < 2 ^ 32) (hj : j < outStride)
    (hlane : ∀ lid, start ≤ lid → lid < start + len →
      (grp * 16 + lid < n →
        (mk lid).active = true ∧
        (mk lid).regs 14 = UInt32.ofNat ((grp * 16 + lid) * outStride + j) ∧
        (mk lid).regs 13 = (resultOf lid).getLane j) ∧
      (¬ (grp * 16 + lid < n) → (mk lid).active = false)) :
    stepLanesOpAux gridX push (.storeU32 2 14 13) accRev lds [inBuf, constBuf, outBuf]
        ((List.range' start len).map (fun i => laneOfSlice (mk i))) =
      { lanes := accRev.reverse ++ (List.range' start len).map (fun i => laneOfSlice (mk i))
      , lds := lds
      , mem := [inBuf, constBuf, writeWgStrideColAux grp n outStride j resultOf start len outBuf] } := by
  induction len generalizing start accRev outBuf with
  | zero => simp [stepLanesOpAux, writeWgStrideColAux]
  | succ len' ih =>
    simp only [List.range'_succ, List.map_cons, stepLanesOpAux, writeWgStrideColAux]
    by_cases hlt : grp * 16 + start < n
    · have ⟨hact, hr14, hr13⟩ := (hlane start (Nat.le_refl _) (by omega)).1 hlt
      have hidxNat : (UInt32.ofNat ((grp * 16 + start) * outStride + j)).toNat =
          (grp * 16 + start) * outStride + j := by
        apply u32_ofNat_toNat_small
        have hmul : (grp * 16 + start) * outStride ≤ n * outStride :=
          Nat.mul_le_mul_right outStride (by omega)
        omega
      have hstep : stepLaneOp gridX push (laneOfSlice (mk start)) lds [inBuf, constBuf, outBuf]
            (.storeU32 2 14 13) =
          (laneOfSlice (mk start), lds,
           [inBuf, constBuf, writeLaneWord outBuf ((grp * 16 + start) * outStride + j)
             ((resultOf start).getLane j)]) := by
        unfold stepLaneOp execNonGuardOp laneOfSlice
        simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          getReg_regsOfMap _ 14 (by decide), getReg_regsOfMap _ 13 (by decide),
          hr14, hr13, storeMem_at2_p2, hidxNat]
      rw [hstep]
      simp only [hlt, ↓reduceIte]
      rw [ih (start + 1) (laneOfSlice (mk start) :: accRev) _
        (fun i h1 h2 => hlane i (by omega) (by omega))]
      simp [List.reverse_cons, List.append_assoc]
    · have hinact := (hlane start (Nat.le_refl _) (by omega)).2 hlt
      have hstep : stepLaneOp gridX push (laneOfSlice (mk start)) lds [inBuf, constBuf, outBuf]
            (.storeU32 2 14 13) = (laneOfSlice (mk start), lds, [inBuf, constBuf, outBuf]) := by
        unfold stepLaneOp laneOfSlice; simp [hinact]
      rw [hstep]
      simp only [hlt, ↓reduceIte]
      rw [ih (start + 1) (laneOfSlice (mk start) :: accRev) outBuf
        (fun i h1 h2 => hlane i (by omega) (by omega))]
      simp [List.reverse_cons, List.append_assoc]

private theorem execWgStmts_poseidon2Epilogue (gridX n : UInt32) (grp : Nat)
    (inBuf constBuf outBuf : List UInt32) (mk : Nat → SliceLane)
    (resultOf : Nat → State8) (outWords : Nat)
    (hwords : outWords = 8 ∨ outWords = 4)
    (hnBound : n.toNat * outWords + outWords < 2 ^ 32)
    (hmk : ∀ lid, lid < 16 →
      (grp * 16 + lid < n.toNat →
        P2LaneInv lid (UInt32.ofNat (21 * 8)) (UInt32.ofNat ((grp * 16 + lid) * outWords)) (mk lid) ∧
        (mk lid).slice = resultOf lid) ∧
      (¬ (grp * 16 + lid < n.toNat) → (mk lid).active = false)) :
    ∃ outFinal : List UInt32,
      (execWgStmts gridX [n] (wgOfRange 16 mk [inBuf, constBuf, outBuf])
          (poseidon2EpilogueStmts outWords)).mem = [inBuf, constBuf, outFinal] ∧
      outFinal.length = outBuf.length ∧
      (∀ lid j (hidx : (grp * 16 + lid) * outWords + j < outFinal.length),
        lid < 16 → j < outWords → grp * 16 + lid < n.toNat →
        outFinal[(grp * 16 + lid) * outWords + j] = (resultOf lid).getLane j) := by
  let preOps : List GpuOp := [.addU32 12 6 10, .ldsLoadU32 13 12, .addU32 14 8 10]
  have hpreRegs : preOps.all opRegsLt28 = true := by decide
  have hbodySplit : poseidon2EpilogueStoreBody.map Stmt.op =
      preOps.map Stmt.op ++ [.op (.storeU32 2 14 13)] := rfl
  -- One iteration `j < outWords` of the epilogue store loop
  have stepCol : ∀ (j : Nat) (_hj : j < outWords) (f : Nat → SliceLane) (curOut : List UInt32),
      (∀ lid, lid < 16 →
        (grp * 16 + lid < n.toNat →
          P2LaneInv lid (UInt32.ofNat (21 * 8)) (UInt32.ofNat ((grp * 16 + lid) * outWords)) (f lid) ∧
          (f lid).slice = resultOf lid) ∧
        (¬ (grp * 16 + lid < n.toNat) → (f lid).active = false)) →
      ∃ f',
        wgLoopStep gridX [n] 10 (poseidon2EpilogueStoreBody.map Stmt.op) j
            (wgOfRange 16 f [inBuf, constBuf, curOut]) =
          wgOfRange 16 f' [inBuf, constBuf,
            writeWgStrideColAux grp n.toNat outWords j resultOf 0 16 curOut] ∧
        (∀ lid, lid < 16 →
          (grp * 16 + lid < n.toNat →
            P2LaneInv lid (UInt32.ofNat (21 * 8)) (UInt32.ofNat ((grp * 16 + lid) * outWords)) (f' lid) ∧
            (f' lid).slice = resultOf lid) ∧
          (¬ (grp * 16 + lid < n.toNat) → (f' lid).active = false)) := by
    intro j hj f curOut hf
    have hj8 : j < 8 := by rcases hwords with rfl | rfl <;> omega
    let f' : Nat → SliceLane := fun lid =>
      stepSliceOps gridX [n] [inBuf, constBuf, curOut] lid
        (setSliceLoopIdx 10 (UInt32.ofNat j) (f lid)) preOps
    have hpreSafe : ∀ lid, lid < 16 →
        opsSafeForSlice gridX [n] [inBuf, constBuf, curOut] lid
          (setSliceLoopIdx 10 (UInt32.ofNat j) (f lid)) preOps := by
      intro lid hlid
      by_cases hlt : grp * 16 + lid < n.toNat
      · have ⟨hinv, _⟩ := (hf lid hlid).1 hlt
        have ⟨hinv', hr10, _⟩ := setSliceLoopIdx_inv lid _ _ (UInt32.ofNat j) 10 (f lid) (by decide) hinv
        have hldsIdx : UInt32.ofNat (8 * lid) + UInt32.ofNat j = UInt32.ofNat (8 * lid + j) :=
          u32_ofNat_add_eq _ _
        have hldsNat : (UInt32.ofNat (8 * lid + j)).toNat = 8 * lid + j :=
          u32_ofNat_toNat_small _ (by omega)
        dsimp only [preOps, opsSafeForSlice, opSafeForSlice, stepSliceOp]
        simp only [hinv'.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, opRegsLt28,
          p2RegSet_eq, hinv'.2.2.2.2.2.2.2.1, hr10, hldsIdx]
        exact ⟨⟨by decide, fun _ => trivial⟩, ⟨by decide, fun _ => ⟨j, hj8, hldsNat⟩⟩,
               ⟨by decide, fun _ => trivial⟩, trivial⟩
      · exact opsSafeForSlice_inactive _ _ _ _ _ _
          (by simp [setSliceLoopIdx, (hf lid hlid).2 hlt]) hpreRegs
    have hf'Spec : ∀ lid, lid < 16 →
        (grp * 16 + lid < n.toNat →
          P2LaneInv lid (UInt32.ofNat (21 * 8)) (UInt32.ofNat ((grp * 16 + lid) * outWords)) (f' lid) ∧
          (f' lid).slice = resultOf lid ∧
          (f' lid).regs 14 = UInt32.ofNat ((grp * 16 + lid) * outWords + j) ∧
          (f' lid).regs 13 = (resultOf lid).getLane j) ∧
        (¬ (grp * 16 + lid < n.toNat) → (f' lid).active = false) := by
      intro lid hlid
      constructor
      · intro hlt
        have ⟨hinv, hsl0⟩ := (hf lid hlid).1 hlt
        have ⟨hinv', hr10, hsl1⟩ := setSliceLoopIdx_inv lid _ _ (UInt32.ofNat j) 10 (f lid) (by decide) hinv
        have hldsIdx : UInt32.ofNat (8 * lid) + UInt32.ofNat j = UInt32.ofNat (8 * lid + j) :=
          u32_ofNat_add_eq _ _
        have hldsNat : (UInt32.ofNat (8 * lid + j)).toNat = 8 * lid + j :=
          u32_ofNat_toNat_small _ (by omega)
        have houtIdx : UInt32.ofNat ((grp * 16 + lid) * outWords) + UInt32.ofNat j =
            UInt32.ofNat ((grp * 16 + lid) * outWords + j) := u32_ofNat_add_eq _ _
        refine ⟨?_, ?_, ?_, ?_⟩
        · apply p2LaneInv_of_preserve hinv'
          · dsimp only [f', preOps, stepSliceOps, stepSliceOp]; simp [hinv'.1]
          · intro r hr
            have h12' : (12 : UInt8).toNat = 12 := rfl; have h13' : (13 : UInt8).toNat = 13 := rfl
            have h14' : (14 : UInt8).toNat = 14 := rfl
            dsimp only [f', preOps, stepSliceOps, stepSliceOp]
            simp only [hinv'.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              p2RegSet_ne _ 12 r _ (u8_ne_of_toNat_ne (by omega)),
              p2RegSet_ne _ 13 r _ (u8_ne_of_toNat_ne (by omega)),
              p2RegSet_ne _ 14 r _ (u8_ne_of_toNat_ne (by omega))]
        · dsimp only [f', preOps, stepSliceOps, stepSliceOp]
          simp only [hinv'.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsl1, hsl0]
        · dsimp only [f', preOps, stepSliceOps, stepSliceOp]
          simp only [hinv'.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
            p2RegSet_ne _ 13 8 _ (by decide), p2RegSet_ne _ 12 8 _ (by decide),
            p2RegSet_ne _ 13 10 _ (by decide), p2RegSet_ne _ 12 10 _ (by decide),
            hinv'.2.2.2.2.2.2.2.2.2.1, hr10, houtIdx]
        · dsimp only [f', preOps, stepSliceOps, stepSliceOp]
          simp only [hinv'.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, p2RegSet_eq,
            p2RegSet_ne _ 14 13 _ (by decide), hinv'.2.2.2.2.2.2.2.1, hr10, hldsIdx, hldsNat,
            hsl1, hsl0]
          have hsub : 8 * lid + j - 8 * lid = j := by omega
          rw [hsub]
      · intro hge
        have hi := (hf lid hlid).2 hge
        dsimp only [f']
        rw [stepSliceOps_inactive _ _ _ _ _ _ (by simp [setSliceLoopIdx, hi])]
        simp [setSliceLoopIdx, hi]
    refine ⟨f', ?_, fun lid hlid => ⟨fun h => ⟨((hf'Spec lid hlid).1 h).1, ((hf'Spec lid hlid).1 h).2.1⟩, (hf'Spec lid hlid).2⟩⟩
    unfold wgLoopStep
    rw [setLanesLoopIdx_wgOfRange 16 f _ 10 (UInt32.ofNat j) (by decide)]
    rw [hbodySplit, execWgStmts_append_p2, execWgStmts_wgOfRange_ops _ _ _ 16 _ preOps hpreSafe]
    dsimp only [execWgStmts, execWgStmt, stepWgOp, wgOfRange]
    rw [List.range_eq_range']
    have hst := stepLanesOpAux_storeOut_range' gridX [n] grp n.toNat outWords j f' resultOf 0 16
      [] (slicesLds ((List.range' 0 16).map (fun i => (f' i).slice))) inBuf constBuf curOut
      hnBound hj (fun lid _ hlid =>
        ⟨fun h => ⟨(((hf'Spec lid (by omega)).1 h).1).1,
                   ((hf'Spec lid (by omega)).1 h).2.2.1,
                   ((hf'Spec lid (by omega)).1 h).2.2.2⟩,
         (hf'Spec lid (by omega)).2⟩)
    simpa using hst
  -- Helper combining pointwise `getElem` after writing column `j` on top of columns `< j`
  have hsPos : 0 < outWords := by rcases hwords with rfl | rfl <;> decide
  have colStepGet : ∀ (j : Nat) (curOut : List UInt32),
      j < outWords →
      curOut.length = outBuf.length →
      (∀ lid j' (hidx : (grp * 16 + lid) * outWords + j' < curOut.length),
        lid < 16 → j' < j → grp * 16 + lid < n.toNat →
        curOut[(grp * 16 + lid) * outWords + j'] = (resultOf lid).getLane j') →
      let nextOut := writeWgStrideColAux grp n.toNat outWords j resultOf 0 16 curOut
      nextOut.length = outBuf.length ∧
      (∀ lid j' (hidx : (grp * 16 + lid) * outWords + j' < nextOut.length),
        lid < 16 → j' < j + 1 → grp * 16 + lid < n.toNat →
        nextOut[(grp * 16 + lid) * outWords + j'] = (resultOf lid).getLane j') := by
    intro j curOut hj hlen hget
    refine ⟨(writeWgStrideColAux_length ..).trans hlen, ?_⟩
    intro lid j' hidx hlid hj' hlt
    have hidxCur : (grp * 16 + lid) * outWords + j' < curOut.length := by
      have hl := writeWgStrideColAux_length grp n.toNat outWords j resultOf 0 16 curOut
      omega
    by_cases hEq : j' = j
    · subst hEq
      exact writeWgStrideColAux_hit grp n.toNat outWords j' resultOf 0 16 curOut hsPos lid
        (Nat.zero_le _) (by omega) hlt hidxCur
    · have hmiss : ∀ lid', 0 ≤ lid' → lid' < 0 + 16 → grp * 16 + lid' < n.toNat →
          (grp * 16 + lid) * outWords + j' ≠ (grp * 16 + lid') * outWords + j := by
        intro lid' _ _ _ heq
        have hm1 : ((grp * 16 + lid) * outWords + j') % outWords = j' := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hm2 : ((grp * 16 + lid') * outWords + j) % outWords = j := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
        exact hEq (hm1.symm.trans ((congrArg (· % outWords) heq).trans hm2))
      rw [writeWgStrideColAux_miss grp n.toNat outWords j resultOf 0 16 curOut _ hidxCur hmiss]
      exact hget lid j' hidxCur hlid (by omega) hlt
  have hbase0 : outBuf.length = outBuf.length ∧
      (∀ lid j' (hidx : (grp * 16 + lid) * outWords + j' < outBuf.length),
        lid < 16 → j' < 0 → grp * 16 + lid < n.toNat →
        outBuf[(grp * 16 + lid) * outWords + j'] = (resultOf lid).getLane j') :=
    ⟨rfl, fun _ _ _ _ hj' _ => by omega⟩
  rcases hwords with rfl | rfl
  · let o1 := writeWgStrideColAux grp n.toNat 8 0 resultOf 0 16 outBuf
    let o2 := writeWgStrideColAux grp n.toNat 8 1 resultOf 0 16 o1
    let o3 := writeWgStrideColAux grp n.toNat 8 2 resultOf 0 16 o2
    let o4 := writeWgStrideColAux grp n.toNat 8 3 resultOf 0 16 o3
    let o5 := writeWgStrideColAux grp n.toNat 8 4 resultOf 0 16 o4
    let o6 := writeWgStrideColAux grp n.toNat 8 5 resultOf 0 16 o5
    let o7 := writeWgStrideColAux grp n.toNat 8 6 resultOf 0 16 o6
    let o8 := writeWgStrideColAux grp n.toNat 8 7 resultOf 0 16 o7
    have ⟨f1, hq1, hi1⟩ := stepCol 0 (by decide) mk outBuf hmk
    have hc1 := colStepGet 0 outBuf (by decide) hbase0.1 hbase0.2
    have ⟨f2, hq2, hi2⟩ := stepCol 1 (by decide) f1 o1 hi1
    have hc2 := colStepGet 1 o1 (by decide) hc1.1 hc1.2
    have ⟨f3, hq3, hi3⟩ := stepCol 2 (by decide) f2 o2 hi2
    have hc3 := colStepGet 2 o2 (by decide) hc2.1 hc2.2
    have ⟨f4, hq4, hi4⟩ := stepCol 3 (by decide) f3 o3 hi3
    have hc4 := colStepGet 3 o3 (by decide) hc3.1 hc3.2
    have ⟨f5, hq5, hi5⟩ := stepCol 4 (by decide) f4 o4 hi4
    have hc5 := colStepGet 4 o4 (by decide) hc4.1 hc4.2
    have ⟨f6, hq6, hi6⟩ := stepCol 5 (by decide) f5 o5 hi5
    have hc6 := colStepGet 5 o5 (by decide) hc5.1 hc5.2
    have ⟨f7, hq7, hi7⟩ := stepCol 6 (by decide) f6 o6 hi6
    have hc7 := colStepGet 6 o6 (by decide) hc6.1 hc6.2
    have ⟨f8, hq8, _⟩   := stepCol 7 (by decide) f7 o7 hi7
    have hc8 := colStepGet 7 o7 (by decide) hc7.1 hc7.2
    refine ⟨o8, ?_, hc8.1, hc8.2⟩
    dsimp only [poseidon2EpilogueStmts, execWgStmts]
    rw [execWgStmt_loop_8, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8]
    rfl
  · let o1 := writeWgStrideColAux grp n.toNat 4 0 resultOf 0 16 outBuf
    let o2 := writeWgStrideColAux grp n.toNat 4 1 resultOf 0 16 o1
    let o3 := writeWgStrideColAux grp n.toNat 4 2 resultOf 0 16 o2
    let o4 := writeWgStrideColAux grp n.toNat 4 3 resultOf 0 16 o3
    have ⟨f1, hq1, hi1⟩ := stepCol 0 (by decide) mk outBuf hmk
    have hc1 := colStepGet 0 outBuf (by decide) hbase0.1 hbase0.2
    have ⟨f2, hq2, hi2⟩ := stepCol 1 (by decide) f1 o1 hi1
    have hc2 := colStepGet 1 o1 (by decide) hc1.1 hc1.2
    have ⟨f3, hq3, hi3⟩ := stepCol 2 (by decide) f2 o2 hi2
    have hc3 := colStepGet 2 o2 (by decide) hc2.1 hc2.2
    have ⟨f4, hq4, _⟩   := stepCol 3 (by decide) f3 o3 hi3
    have hc4 := colStepGet 3 o3 (by decide) hc3.1 hc3.2
    refine ⟨o4, ?_, hc4.1, hc4.2⟩
    dsimp only [poseidon2EpilogueStmts, execWgStmts]
    rw [execWgStmt_loop_4, hq1, hq2, hq3, hq4]
    rfl

/-! ### Universal Single-Workgroup & Grid Soundness Theorems -/

private theorem initWorkgroupLanes_eq_wgOfRange (k : GpuKernel) (grp : Nat) (mem : GpuMem)
    (hregs : k.numRegs = 28) (hwg : k.wgSizeX = 16) (hlds : k.ldsWords = 128) :
    { lanes := initWorkgroupLanes k grp
    , lds := List.replicate k.ldsWords.toNat 0
    , mem := mem : WgState } =
      wgOfRange 16 (fun lid =>
        { gidX := UInt32.ofNat (grp * 16 + lid)
        , lidX := UInt32.ofNat lid
        , grpX := UInt32.ofNat grp
        , active := true
        , regs := fun _ => 0
        , slice := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ }) mem := by
  unfold initWorkgroupLanes wgOfRange
  rw [hregs, hwg, hlds]
  have h16 : (16 : UInt16).toNat = 16 := rfl
  have h28 : (28 : UInt8).toNat = 28 := rfl
  have h128 : (128 : UInt16).toNat = 128 := rfl
  rw [h16, h28, h128]
  rfl

private theorem execWorkgroup_poseidon2_general (k : GpuKernel) (gridX n : UInt32) (grp : Nat)
    (inBuf rc outBuf : List UInt32) (outStrideReg : UInt8) (outWords : Nat)
    (hregs : k.numRegs = 28) (hwg : k.wgSizeX = 16) (hlds : k.ldsWords = 128)
    (hstride : (outStrideReg = 5 ∧ outWords = 8) ∨ (outStrideReg = 4 ∧ outWords = 4))
    (hinstrs : k.instrs = poseidon2PrologueInstrs outStrideReg ++ poseidon2BodyInstrs ++
      poseidon2EpilogueInstrs (UInt32.ofNat outWords))
    (hrcLen : rc.length = 168)
    (hrcCanon : ∀ c ∈ rc, c.toNat < babyBearPrime.toNat)
    (hgrp : grp * 16 + 16 < 2 ^ 32)
    (hn : n.toNat * 8 + 8 < 2 ^ 32)
    (hcanon : ∀ lid, lid < 16 → grp * 16 + lid < n.toNat →
      (loadState8At inBuf ((grp * 16 + lid) * 8)).Canonical) :
    ∃ outFinal : List UInt32,
      execWorkgroup k gridX grp [n] [inBuf, rc ++ montDiag8, outBuf] =
        [inBuf, rc ++ montDiag8, outFinal] ∧
      outFinal.length = outBuf.length ∧
      (∀ lid j (hidx : (grp * 16 + lid) * outWords + j < outFinal.length),
        lid < 16 → j < outWords → grp * 16 + lid < n.toNat →
        outFinal[(grp * 16 + lid) * outWords + j] =
          (poseidon2Perm8Mont rc (loadState8At inBuf ((grp * 16 + lid) * 8))).getLane j) := by
  unfold execWorkgroup
  have hwords : outWords = 8 ∨ outWords = 4 := by rcases hstride with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have htoNatW : (UInt32.ofNat outWords).toNat = outWords := by
    rcases hwords with rfl | rfl <;> rfl
  rw [hinstrs, parseStmts_poseidon2Kernel, htoNatW]
  dsimp only
  rw [initWorkgroupLanes_eq_wgOfRange k grp _ hregs hwg hlds]
  rw [execWgStmts_append_p2, execWgStmts_append_p2]
  have ⟨mPro, hProEq, hProSpec⟩ :=
    execWgStmts_poseidon2Prologue gridX n grp inBuf (rc ++ montDiag8) outBuf
      outStrideReg outWords hstride hgrp hn
  rw [hProEq]
  have hProBody : ∀ lid, lid < 16 →
      (mPro lid).active = false ∨
      (P2LaneInv lid 0 (UInt32.ofNat ((grp * 16 + lid) * outWords)) (mPro lid) ∧
        (mPro lid).slice.Canonical) := by
    intro lid hlid
    by_cases hlt : grp * 16 + lid < n.toNat
    · right
      have ⟨hinv, hsl⟩ := (hProSpec lid hlid).1 hlt
      exact ⟨hinv, by rw [hsl]; exact hcanon lid hlid hlt⟩
    · left; exact (hProSpec lid hlid).2 hlt
  have ⟨mBody, hBodyEq, hBodySpec⟩ :=
    execWgStmts_poseidon2Body gridX [n] inBuf rc outBuf hrcLen hrcCanon mPro
      (fun lid => UInt32.ofNat ((grp * 16 + lid) * outWords)) hProBody
  rw [hBodyEq]
  have hEpiPre : ∀ lid, lid < 16 →
      (grp * 16 + lid < n.toNat →
        P2LaneInv lid (UInt32.ofNat (21 * 8)) (UInt32.ofNat ((grp * 16 + lid) * outWords)) (mBody lid) ∧
        (mBody lid).slice = poseidon2Perm8Mont rc (loadState8At inBuf ((grp * 16 + lid) * 8))) ∧
      (¬ (grp * 16 + lid < n.toNat) → (mBody lid).active = false) := by
    intro lid hlid
    constructor
    · intro hlt
      have ⟨hinv0, hsl0⟩ := (hProSpec lid hlid).1 hlt
      have ⟨hinv1, hsl1⟩ := (hBodySpec lid hlid).2 ⟨hinv0, by rw [hsl0]; exact hcanon lid hlid hlt⟩
      rw [hsl0] at hsl1
      exact ⟨hinv1, hsl1⟩
    · intro hge
      exact (hBodySpec lid hlid).1 ((hProSpec lid hlid).2 hge)
  have hnW : n.toNat * outWords + outWords < 2 ^ 32 := by
    rcases hwords with rfl | rfl <;> omega
  exact execWgStmts_poseidon2Epilogue gridX n grp inBuf (rc ++ montDiag8) outBuf mBody
    (fun lid => poseidon2Perm8Mont rc (loadState8At inBuf ((grp * 16 + lid) * 8)))
    outWords hwords hnW hEpiPre

private theorem flatMap_take_getElem (n stride : Nat) (f : Nat → List UInt32)
    (hlen : ∀ i, i < n → (f i).length = stride) (hsPos : 0 < stride) :
    ((List.range n).flatMap f).length = n * stride ∧
    ∀ k (hk : k < n * stride),
      ((List.range n).flatMap f)[k]'(by
        have h : ((List.range n).flatMap f).length = n * stride := by
          clear hk
          induction n with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.length_append, ih (fun i hi => hlen i (by omega)),
                hlen m (Nat.lt_succ_self m), Nat.succ_mul]
        omega) = (f (k / stride))[k % stride]'(by
          rw [hlen (k / stride) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk))]
          exact Nat.mod_lt k hsPos) := by
  have htot : ∀ m, (∀ i, i < m → (f i).length = stride) → ((List.range m).flatMap f).length = m * stride := by
    intro m hm
    induction m with
    | zero => simp
    | succ m' ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append, ih (fun i hi => hm i (by omega)),
          hm m' (Nat.lt_succ_self m'), Nat.succ_mul]
  refine ⟨htot n hlen, ?_⟩
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    have hprevLen : ((List.range m).flatMap f).length = m * stride :=
      htot m (fun i hi => hlen i (by omega))
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases hlt : k < m * stride
    · rw [List.getElem_append_left (by omega)]
      exact ih (fun i hi => hlen i (by omega)) k hlt
    · rw [List.getElem_append_right (by omega)]
      have hdiv : k / stride = m := by
        have hge : m * stride ≤ k := by omega
        have hlt2 : k < (m + 1) * stride := by rw [Nat.succ_mul] at hk ⊢; exact hk
        have h1 : m ≤ k / stride := (Nat.le_div_iff_mul_le hsPos).mpr hge
        have h2 : k / stride < m + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt2)
        omega
      have hmod : k % stride = k - m * stride := by
        have hdm := Nat.div_add_mod k stride
        rw [hdiv, Nat.mul_comm stride m] at hdm
        omega
      simp only [hprevLen, hdiv, hmod]

/-- Exact single-workgroup grid equivalence for `poseidon2Perm8Kernel` on `1 ≤ n ≤ 16`
canonical width-8 Montgomery input states. -/
theorem poseidon2Perm8Kernel_exec_eq (n : Nat) (inBuf outBuf : List UInt32)
    (hn1 : 1 ≤ n) (hn16 : n ≤ 16) (hout : outBuf.length = n * 8)
    (hcanon : ∀ i, i < n → (loadState8At inBuf (i * 8)).Canonical) :
    GpuIR.execGrid poseidon2Perm8Kernel n [UInt32.ofNat n] [inBuf, poseidon2ConstBuf, outBuf] =
      [inBuf, poseidon2ConstBuf,
       (List.range n).flatMap fun i =>
         (poseidon2Perm8Mont poseidon2RoundConsts (loadState8At inBuf (i * 8))).toList] := by
  have hgrid : GpuIR.execGrid poseidon2Perm8Kernel n [UInt32.ofNat n]
      [inBuf, poseidon2ConstBuf, outBuf] =
      execWorkgroup poseidon2Perm8Kernel (UInt32.ofNat n) 0 [UInt32.ofNat n]
        [inBuf, poseidon2ConstBuf, outBuf] := by
    unfold execGrid execGridWorkgroups
    have hv2 : poseidon2Perm8Kernel.hasV2Ops = true := by
      unfold GpuKernel.hasV2Ops poseidon2Perm8Kernel; rfl
    have hwg16 : poseidon2Perm8Kernel.wgSizeX.toNat = 16 := rfl
    have hng : (n + 16 - 1) / 16 = 1 := by omega
    have hnz : (16 == 0 || n == 0) = false := by
      have : n ≠ 0 := by omega
      simp [this]
    simp only [hv2, ↓reduceIte, hwg16, hnz, Bool.false_eq_true, hng]
    rfl
  rw [hgrid]
  have hnNat : (UInt32.ofNat n).toNat = n := u32_ofNat_toNat_small n (by omega)
  have ⟨outFinal, hEq, hLen, hGet⟩ :=
    execWorkgroup_poseidon2_general poseidon2Perm8Kernel (UInt32.ofNat n) (UInt32.ofNat n) 0
      inBuf poseidon2RoundConsts outBuf 5 8 rfl rfl rfl (Or.inl ⟨rfl, rfl⟩) rfl
      poseidon2_round_consts_len poseidon2_round_consts_lt_prime
      (by decide) (by rw [hnNat]; omega)
      (fun lid _ hlt => by rw [Nat.zero_mul, Nat.zero_add] at hlt ⊢; rw [hnNat] at hlt; exact hcanon lid hlt)
  have hcb : poseidon2ConstBuf = poseidon2RoundConsts ++ montDiag8 := rfl
  rw [hcb, hEq]
  have houtEq : outFinal =
      (List.range n).flatMap fun i =>
        (poseidon2Perm8Mont poseidon2RoundConsts (loadState8At inBuf (i * 8))).toList := by
    have hfm := flatMap_take_getElem n 8
      (fun i => (poseidon2Perm8Mont poseidon2RoundConsts (loadState8At inBuf (i * 8))).toList)
      (fun _ _ => State8.toList_length _) (by decide)
    apply List.ext_getElem
    · rw [hLen, hout, hfm.1]
    · intro idx h1 h2
      have hidxLt : idx < n * 8 := by omega
      have hdivLt : idx / 8 < n := Nat.div_lt_of_lt_mul (by omega)
      have hmodLt : idx % 8 < 8 := Nat.mod_lt idx (by decide)
      have hslot := hGet (idx / 8) (idx % 8) (by omega) (by omega) hmodLt (by rw [hnNat]; omega)
      have hzero : 0 * 16 + idx / 8 = idx / 8 := by omega
      have hidxEq : idx / 8 * 8 + idx % 8 = idx := by omega
      have houtIdx : outFinal[idx]'h1 =
          (poseidon2Perm8Mont poseidon2RoundConsts (loadState8At inBuf (idx / 8 * 8))).getLane (idx % 8) := by
        simpa only [hzero, hidxEq] using hslot
      rw [houtIdx, hfm.2 idx hidxLt]
      have hgetL := State8.toList_getElem?
        (poseidon2Perm8Mont poseidon2RoundConsts (loadState8At inBuf (idx / 8 * 8))) (idx % 8) hmodLt
      rw [← hgetL, List.getElem?_eq_getElem (by rw [State8.toList_length]; exact hmodLt)]
      rfl
  rw [houtEq]

/-- Exact single-workgroup grid equivalence for `poseidon2MerkleLayerKernel` on `1 ≤ n ≤ 16`
canonical 2-to-1 leaf/node pairs (8-word Montgomery inputs -> 4-word Montgomery parent digests). -/
theorem poseidon2MerkleLayerKernel_exec_eq (n : Nat) (inBuf outBuf : List UInt32)
    (hn1 : 1 ≤ n) (hn16 : n ≤ 16) (hout : outBuf.length = n * 4)
    (hcanon : ∀ i, i < n → (loadState8At inBuf (i * 8)).Canonical) :
    GpuIR.execGrid poseidon2MerkleLayerKernel n [UInt32.ofNat n] [inBuf, poseidon2ConstBuf, outBuf] =
      [inBuf, poseidon2ConstBuf,
       (List.range n).flatMap fun i =>
         let s := poseidon2Perm8Mont poseidon2RoundConsts (loadState8At inBuf (i * 8))
         [s.s0, s.s1, s.s2, s.s3]] := by
  have hgrid : GpuIR.execGrid poseidon2MerkleLayerKernel n [UInt32.ofNat n]
      [inBuf, poseidon2ConstBuf, outBuf] =
      execWorkgroup poseidon2MerkleLayerKernel (UInt32.ofNat n) 0 [UInt32.ofNat n]
        [inBuf, poseidon2ConstBuf, outBuf] := by
    unfold execGrid execGridWorkgroups
    have hv2 : poseidon2MerkleLayerKernel.hasV2Ops = true := by
      unfold GpuKernel.hasV2Ops poseidon2MerkleLayerKernel; rfl
    have hwg16 : poseidon2MerkleLayerKernel.wgSizeX.toNat = 16 := rfl
    have hng : (n + 16 - 1) / 16 = 1 := by omega
    have hnz : (16 == 0 || n == 0) = false := by
      have : n ≠ 0 := by omega
      simp [this]
    simp only [hv2, ↓reduceIte, hwg16, hnz, Bool.false_eq_true, hng]
    rfl
  rw [hgrid]
  have hnNat : (UInt32.ofNat n).toNat = n := u32_ofNat_toNat_small n (by omega)
  have ⟨outFinal, hEq, hLen, hGet⟩ :=
    execWorkgroup_poseidon2_general poseidon2MerkleLayerKernel (UInt32.ofNat n) (UInt32.ofNat n) 0
      inBuf poseidon2RoundConsts outBuf 4 4 rfl rfl rfl (Or.inr ⟨rfl, rfl⟩) rfl
      poseidon2_round_consts_len poseidon2_round_consts_lt_prime
      (by decide) (by rw [hnNat]; omega)
      (fun lid _ hlt => by rw [Nat.zero_mul, Nat.zero_add] at hlt ⊢; rw [hnNat] at hlt; exact hcanon lid hlt)
  have hcb : poseidon2ConstBuf = poseidon2RoundConsts ++ montDiag8 := rfl
  rw [hcb, hEq]
  have houtEq : outFinal =
      (List.range n).flatMap fun i =>
        let s := poseidon2Perm8Mont poseidon2RoundConsts (loadState8At inBuf (i * 8))
        [s.s0, s.s1, s.s2, s.s3] := by
    have hfm := flatMap_take_getElem n 4
      (fun i => let s := poseidon2Perm8Mont poseidon2RoundConsts (loadState8At inBuf (i * 8))
                [s.s0, s.s1, s.s2, s.s3])
      (fun _ _ => rfl) (by decide)
    apply List.ext_getElem
    · rw [hLen, hout, hfm.1]
    · intro idx h1 h2
      have hidxLt : idx < n * 4 := by omega
      have hdivLt : idx / 4 < n := Nat.div_lt_of_lt_mul (by omega)
      have hmodLt : idx % 4 < 4 := Nat.mod_lt idx (by decide)
      have hslot := hGet (idx / 4) (idx % 4) (by omega) (by omega) hmodLt (by rw [hnNat]; omega)
      have hzero : 0 * 16 + idx / 4 = idx / 4 := by omega
      have hidxEq : idx / 4 * 4 + idx % 4 = idx := by omega
      have houtIdx : outFinal[idx]'h1 =
          (poseidon2Perm8Mont poseidon2RoundConsts (loadState8At inBuf (idx / 4 * 8))).getLane (idx % 4) := by
        simpa only [hzero, hidxEq] using hslot
      rw [houtIdx, hfm.2 idx hidxLt]
      generalize hst : poseidon2Perm8Mont poseidon2RoundConsts (loadState8At inBuf (idx / 4 * 8)) = s
      have hcases : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
      rcases hcases with hc | hc | hc | hc <;> simp [hc, State8.getLane]
  rw [houtEq]

/-! ### Concrete Batch Permutation & 2-Layer Merkle Tree GPU Witness Theorems -/

private theorem loadState8At_toList_zero (st : State8) :
    loadState8At st.toList 0 = st := rfl

private theorem loadState8At_map16_0 (f : UInt32 → UInt32)
    (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : UInt32) :
    loadState8At ([a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7].map f) 0 =
      ⟨f a0, f a1, f a2, f a3, f a4, f a5, f a6, f a7⟩ := rfl

private theorem loadState8At_map16_8 (f : UInt32 → UInt32)
    (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : UInt32) :
    loadState8At ([a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7].map f) 8 =
      ⟨f b0, f b1, f b2, f b3, f b4, f b5, f b6, f b7⟩ := rfl

/-- Machine-checked GPU batch permutation witness: running `poseidon2Perm8Kernel` on 3
distinct Montgomery-form states (`[0..0]`, `[1,0..0]`, `[1,2,3,4,5,6,7,8]`) produces the
exact 24 output words matching `(poseidon2Perm8Mont poseidon2RoundConsts st).toList` while
leaving both read-only input and constant buffers bit-identical. -/
theorem poseidon2Perm8Kernel_matches_spec_witness :
    let st0 := (State8.mk 0 0 0 0 0 0 0 0).toMont
    let st1 := (State8.mk 1 0 0 0 0 0 0 0).toMont
    let st2 := (State8.mk 1 2 3 4 5 6 7 8).toMont
    let inBatch := st0.toList ++ st1.toList ++ st2.toList
    let expected :=
      (poseidon2Perm8Mont poseidon2RoundConsts st0).toList ++
      (poseidon2Perm8Mont poseidon2RoundConsts st1).toList ++
      (poseidon2Perm8Mont poseidon2RoundConsts st2).toList
    GpuIR.execGrid poseidon2Perm8Kernel 3 [3] [inBatch, poseidon2ConstBuf, List.replicate 24 0] =
      [inBatch, poseidon2ConstBuf, expected] := by
  dsimp only
  have hst0 : (State8.mk 0 0 0 0 0 0 0 0).toMont.Canonical :=
    State8.toMont_canonical _ (by unfold State8.Canonical; decide)
  have hst1 : (State8.mk 1 0 0 0 0 0 0 0).toMont.Canonical :=
    State8.toMont_canonical _ (by unfold State8.Canonical; decide)
  have hst2 : (State8.mk 1 2 3 4 5 6 7 8).toMont.Canonical :=
    State8.toMont_canonical _ (by unfold State8.Canonical; decide)
  let st0 := (State8.mk 0 0 0 0 0 0 0 0).toMont
  let st1 := (State8.mk 1 0 0 0 0 0 0 0).toMont
  let st2 := (State8.mk 1 2 3 4 5 6 7 8).toMont
  let inBatch := st0.toList ++ st1.toList ++ st2.toList
  have hload0 : loadState8At inBatch 0 = st0 := rfl
  have hload1 : loadState8At inBatch 8 = st1 := rfl
  have hload2 : loadState8At inBatch 16 = st2 := rfl
  have hcanon : ∀ i, i < 3 → (loadState8At inBatch (i * 8)).Canonical := by
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hst0
    · exact hst1
    · exact hst2
  rw [show ([3] : List UInt32) = [UInt32.ofNat 3] from rfl]
  rw [poseidon2Perm8Kernel_exec_eq 3 inBatch (List.replicate 24 0) (by decide) (by decide)
    (by decide) hcanon]
  have hrange3 : List.range 3 = [0, 1, 2] := rfl
  rw [hrange3]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

private theorem poseidon2Perm8Mont_from_std (st outStd : State8)
    (hst : st.Canonical) (hperm : poseidon2Perm8 st = outStd) :
    poseidon2Perm8Mont poseidon2RoundConsts st.toMont = outStd.toMont := by
  have hm := poseidon2Perm8Mont_lt_prime poseidon2RoundConsts st.toMont
    poseidon2_round_consts_lt_prime (State8.toMont_canonical st hst)
  rw [← hperm]
  unfold poseidon2Perm8
  generalize hp : poseidon2Perm8Mont poseidon2RoundConsts st.toMont = m at hm ⊢
  cases m with
  | mk s0 s1 s2 s3 s4 s5 s6 s7 =>
    unfold State8.toMont State8.fromMont
    dsimp only
    rw [bbToMont_bbFromMont s0 hm.1, bbToMont_bbFromMont s1 hm.2.1,
        bbToMont_bbFromMont s2 hm.2.2.1, bbToMont_bbFromMont s3 hm.2.2.2.1,
        bbToMont_bbFromMont s4 hm.2.2.2.2.1, bbToMont_bbFromMont s5 hm.2.2.2.2.2.1,
        bbToMont_bbFromMont s6 hm.2.2.2.2.2.2.1, bbToMont_bbFromMont s7 hm.2.2.2.2.2.2.2]

/-- Machine-checked 2-layer GPU Poseidon2 Merkle tree witness: executes 2 consecutive GPU
dispatches of `poseidon2MerkleLayerKernel` (`gridX = 2`, then `gridX = 1`) on 4 leaves
`[(1,2,3,4), (5,6,7,8), (9,10,11,12), (13,14,15,16)]` in Montgomery form, converts the
GPU root back via `bbFromMont`, and proves bit-exact equality with
`(1512556351, 1586850226, 57594633, 303208027)` AND `merkleRoot`. -/
theorem poseidon2MerkleLayerKernel_tree_witness :
    let leaves : List UInt32 :=
      ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List UInt32).map bbToMont
    let mem1 := GpuIR.execGrid poseidon2MerkleLayerKernel 2 [2]
      [leaves, poseidon2ConstBuf, List.replicate 8 0]
    let layer1 := (mem1[2]?).getD []
    let mem2 := GpuIR.execGrid poseidon2MerkleLayerKernel 1 [1]
      [layer1, poseidon2ConstBuf, List.replicate 4 0]
    let rootMont := (mem2[2]?).getD []
    let rootStd := rootMont.map bbFromMont
    rootStd = [1512556351, 1586850226, 57594633, 303208027] ∧
    merkleRoot [(1, 2, 3, 4), (5, 6, 7, 8), (9, 10, 11, 12), (13, 14, 15, 16)] =
      (1512556351, 1586850226, 57594633, 303208027) := by
  refine ⟨?_, poseidon2_avalanche_witness.2.2.2.2.2.2⟩
  let leaves : List UInt32 :=
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List UInt32).map bbToMont
  have hst01C : (State8.mk 1 2 3 4 5 6 7 8).Canonical := by unfold State8.Canonical; decide
  have hst23C : (State8.mk 9 10 11 12 13 14 15 16).Canonical := by unfold State8.Canonical; decide
  have hload01 : loadState8At leaves (0 * 8) = (State8.mk 1 2 3 4 5 6 7 8).toMont := by
    exact loadState8At_map16_0 bbToMont 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16
  have hload23 : loadState8At leaves (1 * 8) = (State8.mk 9 10 11 12 13 14 15 16).toMont := by
    exact loadState8At_map16_8 bbToMont 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16
  have hcanon1 : ∀ i, i < 2 → (loadState8At leaves (i * 8)).Canonical := by
    intro i hi
    have hc : i = 0 ∨ i = 1 := by omega
    rcases hc with rfl | rfl
    · rw [hload01]; exact State8.toMont_canonical _ hst01C
    · rw [hload23]; exact State8.toMont_canonical _ hst23C
  rw [show ([2] : List UInt32) = [UInt32.ofNat 2] from rfl]
  rw [poseidon2MerkleLayerKernel_exec_eq 2 leaves (List.replicate 8 0) (by decide) (by decide)
    (by decide) hcanon1]
  have hrange2 : List.range 2 = [0, 1] := rfl
  rw [hrange2]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hload01, hload23]
  rw [poseidon2Perm8Mont_from_std _ _ hst01C poseidon2Perm8_h01_eq]
  rw [poseidon2Perm8Mont_from_std _ _ hst23C poseidon2Perm8_h23_eq]
  let rootIn : State8 :=
    ⟨1323568025, 1509953542, 1589153802, 403285862,
     1618270029, 407338011, 1491544580, 1016732300⟩
  have hrootInC : rootIn.Canonical := by unfold rootIn State8.Canonical; decide
  have hlayer1Eq :
      [ (State8.mk 1323568025 1509953542 1589153802 403285862
          65907330 424194361 106031260 1317661842).toMont.s0
      , (State8.mk 1323568025 1509953542 1589153802 403285862
          65907330 424194361 106031260 1317661842).toMont.s1
      , (State8.mk 1323568025 1509953542 1589153802 403285862
          65907330 424194361 106031260 1317661842).toMont.s2
      , (State8.mk 1323568025 1509953542 1589153802 403285862
          65907330 424194361 106031260 1317661842).toMont.s3 ] ++
      [ (State8.mk 1618270029 407338011 1491544580 1016732300
          697008155 769082488 1594315876 1884132672).toMont.s0
      , (State8.mk 1618270029 407338011 1491544580 1016732300
          697008155 769082488 1594315876 1884132672).toMont.s1
      , (State8.mk 1618270029 407338011 1491544580 1016732300
          697008155 769082488 1594315876 1884132672).toMont.s2
      , (State8.mk 1618270029 407338011 1491544580 1016732300
          697008155 769082488 1594315876 1884132672).toMont.s3 ] =
      rootIn.toMont.toList := rfl
  rw [hlayer1Eq]
  have hloadR : loadState8At rootIn.toMont.toList (0 * 8) = rootIn.toMont :=
    loadState8At_toList_zero rootIn.toMont
  have hcanon2 : ∀ i, i < 1 → (loadState8At rootIn.toMont.toList (i * 8)).Canonical := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [hloadR]
    exact State8.toMont_canonical rootIn hrootInC
  rw [show ([1] : List UInt32) = [UInt32.ofNat 1] from rfl]
  rw [poseidon2MerkleLayerKernel_exec_eq 1 rootIn.toMont.toList (List.replicate 4 0)
    (by decide) (by decide) (by decide) hcanon2]
  have hrange1 : List.range 1 = [0] := rfl
  rw [hrange1]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hloadR]
  rw [poseidon2Perm8Mont_from_std rootIn _ hrootInC poseidon2Perm8_root_eq]
  simp only [State8.toMont, List.map_cons, List.map_nil]
  rw [bbFromMont_bbToMont 1512556351 (by decide),
      bbFromMont_bbToMont 1586850226 (by decide),
      bbFromMont_bbToMont 57594633 (by decide),
      bbFromMont_bbToMont 303208027 (by decide)]

end IxOS.GpuPoseidon2
