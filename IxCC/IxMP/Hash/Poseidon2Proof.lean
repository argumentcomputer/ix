import IxMP.Hash.Poseidon2

/-!
# Formal Correctness Proofs for Poseidon2-Goldilocks Width-12 (`IxMP.Hash.Poseidon2Proof`)

Proves canonicality and exact `Nat`-mod-`p` functional soundness for every layer of
`IxMP.Hash.Poseidon2`:

- `sbox7_canonical`, `sbox7_toNat`
- `applyMat4_canonical`, `applyMat4_toNat`
- `applyExternalLinear_canonical`, `applyExternalLinear_toNat`
- `applyInternalLinear_canonical`, `applyInternalLinear_toNat`
- `externalRound_canonical`, `externalRound_toNat`
- `internalRound_canonical`, `internalRound_toNat`
- `permute_canonical`, `permute_toNat`
- `compress2to1_canonical`, `compress2to1_toNat`
- `spongeHash_canonical`, `spongeHash_toNat`
- `defaultParams12_canonical`

All proofs work purely via `Goldilocks.toNat_{add,mul,sqr}` and `Goldilocks.canonical_{add,mul,sqr}`
without ever unfolding field arithmetic into `BitVec`.
-/

set_option autoImplicit false

namespace IxMP.Hash.Poseidon2

open IxMP.Field

/-! ## Canonicality Predicates -/

/-- Every lane of a `State12` is canonical (`val < Goldilocks.modulus`). -/
def State12.Canonical (s : State12) : Prop :=
  s.s0.Canonical ∧ s.s1.Canonical ∧ s.s2.Canonical ∧ s.s3.Canonical ∧
  s.s4.Canonical ∧ s.s5.Canonical ∧ s.s6.Canonical ∧ s.s7.Canonical ∧
  s.s8.Canonical ∧ s.s9.Canonical ∧ s.s10.Canonical ∧ s.s11.Canonical

/-- Every lane of a `Digest4` is canonical (`val < Goldilocks.modulus`). -/
def Digest4.Canonical (d : Digest4) : Prop :=
  d.d0.Canonical ∧ d.d1.Canonical ∧ d.d2.Canonical ∧ d.d3.Canonical

/-- All round constants and diagonal entries in `Params12` are canonical. -/
def Params12.Canonical (p : Params12) : Prop :=
  (∀ rc ∈ p.extInitRC, rc.Canonical) ∧
  (∀ rc ∈ p.intRC, rc.Canonical) ∧
  (∀ rc ∈ p.extFinalRC, rc.Canonical) ∧
  p.diag.Canonical

theorem State12.canonical_toDigest4 {s : State12} (hs : s.Canonical) : s.toDigest4.Canonical :=
  ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

theorem State12.canonical_zero : State12.zero.Canonical :=
  ⟨Goldilocks.canonical_zero, Goldilocks.canonical_zero, Goldilocks.canonical_zero,
   Goldilocks.canonical_zero, Goldilocks.canonical_zero, Goldilocks.canonical_zero,
   Goldilocks.canonical_zero, Goldilocks.canonical_zero, Goldilocks.canonical_zero,
   Goldilocks.canonical_zero, Goldilocks.canonical_zero, Goldilocks.canonical_zero⟩

theorem State12.toSpec_zero : State12.zero.toSpec = State12Spec.zero := by
  unfold State12.toSpec State12.zero State12Spec.zero
  simp only [Goldilocks.toNat_zero]

theorem State12.toSpec_add (a b : State12) :
    (State12.add a b).toSpec = State12Spec.add a.toSpec b.toSpec := by
  unfold State12.add State12.toSpec State12Spec.add
  simp only [Goldilocks.toNat_add]

theorem State12.toDigest4_toSpec (s : State12) :
    s.toDigest4.toSpec = s.toSpec.toDigest4 := rfl

/-! ## Modular Arithmetic Helpers -/

private theorem toNat_add_mod {x y : Goldilocks} {nx ny : Nat}
    (hx : x.toNat = nx % Goldilocks.modulus) (hy : y.toNat = ny % Goldilocks.modulus) :
    (Goldilocks.add x y).toNat = (nx + ny) % Goldilocks.modulus := by
  rw [Goldilocks.toNat_add, hx, hy, ← Nat.add_mod]

private theorem canonical_mul2 (x : Goldilocks) : (mul2 x).Canonical :=
  Goldilocks.canonical_add x x

private theorem toNat_mul2 (x : Goldilocks) :
    (mul2 x).toNat = (2 * x.toNat) % Goldilocks.modulus := by
  unfold mul2
  rw [Goldilocks.toNat_add, Nat.two_mul]

private theorem toNat_mul2_mod {x : Goldilocks} {nx : Nat}
    (hx : x.toNat = nx % Goldilocks.modulus) :
    (mul2 x).toNat = (2 * nx) % Goldilocks.modulus := by
  rw [toNat_mul2, hx, Nat.mul_mod_mod]

private theorem canonical_mul4 (x : Goldilocks) : (mul4 x).Canonical :=
  canonical_mul2 (mul2 x)

private theorem toNat_mul4_mod {x : Goldilocks} {nx : Nat}
    (hx : x.toNat = nx % Goldilocks.modulus) :
    (mul4 x).toNat = (4 * nx) % Goldilocks.modulus := by
  unfold mul4
  rw [toNat_mul2_mod (toNat_mul2_mod hx), ← Nat.mul_assoc]

/-! ## S-box (`sbox7`) -/

theorem sbox7_canonical (x : Goldilocks) : (sbox7 x).Canonical :=
  Goldilocks.canonical_mul _ _

theorem sbox7_toNat (x : Goldilocks) :
    (sbox7 x).toNat = sbox7Spec x.toNat := by
  unfold sbox7 sbox7Spec
  dsimp only
  have h2 : (Goldilocks.sqr x).toNat = (x.toNat * x.toNat) % Goldilocks.modulus :=
    Goldilocks.toNat_sqr x
  have h3 : (Goldilocks.mul (Goldilocks.sqr x) x).toNat =
      (x.toNat * x.toNat * x.toNat) % Goldilocks.modulus := by
    rw [Goldilocks.toNat_mul, h2, Nat.mod_mul_mod]
  have h4 : (Goldilocks.sqr (Goldilocks.sqr x)).toNat =
      (x.toNat * x.toNat * (x.toNat * x.toNat)) % Goldilocks.modulus := by
    rw [Goldilocks.toNat_sqr, h2, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [Goldilocks.toNat_mul, h3, h4, Nat.mod_mul_mod, Nat.mul_mod_mod]
  congr 1
  have hpow : ∀ n : Nat, n ^ 7 = n * n * n * (n * n * (n * n)) := fun n => by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  rw [hpow]

theorem applySboxAll_toSpec (s : State12) :
    (applySboxAll s).toSpec = applySboxAllSpec s.toSpec := by
  unfold applySboxAll State12.toSpec applySboxAllSpec
  simp only [sbox7_toNat]

/-! ## 4×4 MDS Matrix (`applyMat4`) -/

theorem applyMat4_canonical (a b c d : Goldilocks) :
    let r := applyMat4 a b c d
    r.1.Canonical ∧ r.2.1.Canonical ∧ r.2.2.1.Canonical ∧ r.2.2.2.Canonical := by
  unfold applyMat4
  dsimp only
  exact ⟨Goldilocks.canonical_add _ _, Goldilocks.canonical_add _ _,
    Goldilocks.canonical_add _ _, Goldilocks.canonical_add _ _⟩

theorem applyMat4_toNat (a b c d : Goldilocks) :
    let r := applyMat4 a b c d
    let s := applyMat4Spec a.toNat b.toNat c.toNat d.toNat
    r.1.toNat = s.1 ∧ r.2.1.toNat = s.2.1 ∧ r.2.2.1.toNat = s.2.2.1 ∧ r.2.2.2.toNat = s.2.2.2 := by
  unfold applyMat4 applyMat4Spec
  dsimp only
  let t0 := Goldilocks.add a b
  let t1 := Goldilocks.add c d
  let t2 := Goldilocks.add (mul2 b) t1
  let t3 := Goldilocks.add (mul2 d) t0
  let t4 := Goldilocks.add (mul4 t1) t3
  let t5 := Goldilocks.add (mul4 t0) t2
  let t6 := Goldilocks.add t3 t5
  let t7 := Goldilocks.add t2 t4
  have ht0 : t0.toNat = (a.toNat + b.toNat) % Goldilocks.modulus := Goldilocks.toNat_add a b
  have ht1 : t1.toNat = (c.toNat + d.toNat) % Goldilocks.modulus := Goldilocks.toNat_add c d
  have ht2 : t2.toNat = (2 * b.toNat + (c.toNat + d.toNat)) % Goldilocks.modulus :=
    toNat_add_mod (toNat_mul2 b) ht1
  have ht3 : t3.toNat = (2 * d.toNat + (a.toNat + b.toNat)) % Goldilocks.modulus :=
    toNat_add_mod (toNat_mul2 d) ht0
  have ht4 : t4.toNat =
      (4 * (c.toNat + d.toNat) + (2 * d.toNat + (a.toNat + b.toNat))) % Goldilocks.modulus :=
    toNat_add_mod (toNat_mul4_mod ht1) ht3
  have ht5 : t5.toNat =
      (4 * (a.toNat + b.toNat) + (2 * b.toNat + (c.toNat + d.toNat))) % Goldilocks.modulus :=
    toNat_add_mod (toNat_mul4_mod ht0) ht2
  have ht6 : t6.toNat =
      ((2 * d.toNat + (a.toNat + b.toNat)) +
        (4 * (a.toNat + b.toNat) + (2 * b.toNat + (c.toNat + d.toNat)))) % Goldilocks.modulus :=
    toNat_add_mod ht3 ht5
  have ht7 : t7.toNat =
      ((2 * b.toNat + (c.toNat + d.toNat)) +
        (4 * (c.toNat + d.toNat) + (2 * d.toNat + (a.toNat + b.toNat)))) % Goldilocks.modulus :=
    toNat_add_mod ht2 ht4
  refine ⟨ht6.trans (congrArg (· % Goldilocks.modulus) (by omega)),
          ht5.trans (congrArg (· % Goldilocks.modulus) (by omega)),
          ht7.trans (congrArg (· % Goldilocks.modulus) (by omega)),
          ht4.trans (congrArg (· % Goldilocks.modulus) (by omega))⟩

/-! ## External Linear Layer (`applyExternalLinear`) -/

theorem applyExternalLinear_canonical (s : State12) :
    (applyExternalLinear s).Canonical := by
  unfold applyExternalLinear State12.Canonical
  dsimp only
  exact ⟨Goldilocks.canonical_add _ _, Goldilocks.canonical_add _ _,
    Goldilocks.canonical_add _ _, Goldilocks.canonical_add _ _,
    Goldilocks.canonical_add _ _, Goldilocks.canonical_add _ _,
    Goldilocks.canonical_add _ _, Goldilocks.canonical_add _ _,
    Goldilocks.canonical_add _ _, Goldilocks.canonical_add _ _,
    Goldilocks.canonical_add _ _, Goldilocks.canonical_add _ _⟩

private theorem ext_chunk_toNat (a b c : Goldilocks) {na nb nc : Nat}
    (ha : a.toNat = na) (hb : b.toNat = nb) (hc : c.toNat = nc) :
    let t := Goldilocks.add (Goldilocks.add a b) c
    let ts := (na + nb + nc) % Goldilocks.modulus
    (Goldilocks.add a t).toNat = (na + ts) % Goldilocks.modulus ∧
    (Goldilocks.add b t).toNat = (nb + ts) % Goldilocks.modulus ∧
    (Goldilocks.add c t).toNat = (nc + ts) % Goldilocks.modulus := by
  intro t ts
  have ht : t.toNat = ts := by
    dsimp only [t, ts]
    rw [Goldilocks.toNat_add, Goldilocks.toNat_add, ha, hb, hc, Nat.mod_add_mod]
  exact ⟨by rw [Goldilocks.toNat_add, ha, ht],
         by rw [Goldilocks.toNat_add, hb, ht],
         by rw [Goldilocks.toNat_add, hc, ht]⟩

theorem applyExternalLinear_toNat (s : State12) :
    (applyExternalLinear s).toSpec = applyExternalLinearSpec s.toSpec := by
  unfold applyExternalLinear applyExternalLinearSpec State12.toSpec
  dsimp only
  obtain ⟨ha0, ha1, ha2, ha3⟩ := applyMat4_toNat s.s0 s.s1 s.s2 s.s3
  obtain ⟨hb0, hb1, hb2, hb3⟩ := applyMat4_toNat s.s4 s.s5 s.s6 s.s7
  obtain ⟨hc0, hc1, hc2, hc3⟩ := applyMat4_toNat s.s8 s.s9 s.s10 s.s11
  obtain ⟨k0a, k0b, k0c⟩ := ext_chunk_toNat _ _ _ ha0 hb0 hc0
  obtain ⟨k1a, k1b, k1c⟩ := ext_chunk_toNat _ _ _ ha1 hb1 hc1
  obtain ⟨k2a, k2b, k2c⟩ := ext_chunk_toNat _ _ _ ha2 hb2 hc2
  obtain ⟨k3a, k3b, k3c⟩ := ext_chunk_toNat _ _ _ ha3 hb3 hc3
  rw [k0a, k1a, k2a, k3a, k0b, k1b, k2b, k3b, k0c, k1c, k2c, k3c]

/-! ## Internal Linear Layer (`applyInternalLinear`) -/

theorem applyInternalLinear_canonical (diag s : State12) :
    (applyInternalLinear diag s).Canonical := by
  unfold applyInternalLinear State12.Canonical
  dsimp only
  exact ⟨Goldilocks.canonical_add _ _, Goldilocks.canonical_add _ _,
    Goldilocks.canonical_add _ _, Goldilocks.canonical_add _ _,
    Goldilocks.canonical_add _ _, Goldilocks.canonical_add _ _,
    Goldilocks.canonical_add _ _, Goldilocks.canonical_add _ _,
    Goldilocks.canonical_add _ _, Goldilocks.canonical_add _ _,
    Goldilocks.canonical_add _ _, Goldilocks.canonical_add _ _⟩

theorem stateSum_toNat (s : State12) :
    (stateSum s).toNat = stateSumSpec s.toSpec := by
  unfold stateSum stateSumSpec State12.toSpec
  dsimp only
  have hu0 : (Goldilocks.add (Goldilocks.add s.s0 s.s1) (Goldilocks.add s.s2 s.s3)).toNat =
      ((s.s0.toNat + s.s1.toNat) + (s.s2.toNat + s.s3.toNat)) % Goldilocks.modulus :=
    toNat_add_mod (Goldilocks.toNat_add s.s0 s.s1) (Goldilocks.toNat_add s.s2 s.s3)
  have hu1 : (Goldilocks.add (Goldilocks.add s.s4 s.s5) (Goldilocks.add s.s6 s.s7)).toNat =
      ((s.s4.toNat + s.s5.toNat) + (s.s6.toNat + s.s7.toNat)) % Goldilocks.modulus :=
    toNat_add_mod (Goldilocks.toNat_add s.s4 s.s5) (Goldilocks.toNat_add s.s6 s.s7)
  have hu2 : (Goldilocks.add (Goldilocks.add s.s8 s.s9) (Goldilocks.add s.s10 s.s11)).toNat =
      ((s.s8.toNat + s.s9.toNat) + (s.s10.toNat + s.s11.toNat)) % Goldilocks.modulus :=
    toNat_add_mod (Goldilocks.toNat_add s.s8 s.s9) (Goldilocks.toNat_add s.s10 s.s11)
  have hsum := toNat_add_mod (toNat_add_mod hu0 hu1) hu2
  exact hsum.trans (congrArg (· % Goldilocks.modulus) (by omega))

private theorem int_lane_toNat (x d sum : Goldilocks) {nsum : Nat} (hs : sum.toNat = nsum) :
    (Goldilocks.add (Goldilocks.mul x d) sum).toNat =
      (x.toNat * d.toNat + nsum) % Goldilocks.modulus := by
  rw [Goldilocks.toNat_add, Goldilocks.toNat_mul, hs, Nat.mod_add_mod]

theorem applyInternalLinear_toNat (diag s : State12) :
    (applyInternalLinear diag s).toSpec = applyInternalLinearSpec diag.toSpec s.toSpec := by
  unfold applyInternalLinear applyInternalLinearSpec State12.toSpec
  dsimp only
  have hsum := stateSum_toNat s
  unfold State12.toSpec at hsum
  simp only [int_lane_toNat _ _ _ hsum]

/-! ## Rounds & Full Permutation -/

theorem externalRound_canonical (rc s : State12) :
    (externalRound rc s).Canonical :=
  applyExternalLinear_canonical _

theorem externalRound_toNat (rc s : State12) :
    (externalRound rc s).toSpec = externalRoundSpec rc.toSpec s.toSpec := by
  unfold externalRound externalRoundSpec
  rw [applyExternalLinear_toNat, applySboxAll_toSpec, State12.toSpec_add]

theorem internalRound_canonical (diag : State12) (rc : Goldilocks) (s : State12) :
    (internalRound diag rc s).Canonical :=
  applyInternalLinear_canonical _ _

theorem internalRound_toNat (diag : State12) (rc : Goldilocks) (s : State12) :
    (internalRound diag rc s).toSpec = internalRoundSpec diag.toSpec rc.toNat s.toSpec := by
  unfold internalRound internalRoundSpec
  rw [applyInternalLinear_toNat]
  congr 1
  unfold State12.toSpec
  dsimp only
  rw [sbox7_toNat, Goldilocks.toNat_add]

private theorem foldl_externalRound_canonical (rcs : List State12) (s : State12)
    (hs : s.Canonical) :
    (rcs.foldl (fun st rc => externalRound rc st) s).Canonical := by
  induction rcs generalizing s with
  | nil => exact hs
  | cons rc rest ih =>
    simp only [List.foldl_cons]
    exact ih (externalRound rc s) (externalRound_canonical rc s)

private theorem foldl_internalRound_canonical (diag : State12) (rcs : List Goldilocks)
    (s : State12) (hs : s.Canonical) :
    (rcs.foldl (fun st rc => internalRound diag rc st) s).Canonical := by
  induction rcs generalizing s with
  | nil => exact hs
  | cons rc rest ih =>
    simp only [List.foldl_cons]
    exact ih (internalRound diag rc s) (internalRound_canonical diag rc s)

private theorem foldl_externalRound_toNat (rcs : List State12) (s : State12) :
    (rcs.foldl (fun st rc => externalRound rc st) s).toSpec =
      (rcs.map State12.toSpec).foldl (fun st rc => externalRoundSpec rc st) s.toSpec := by
  induction rcs generalizing s with
  | nil => rfl
  | cons rc rest ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, externalRound_toNat]

private theorem foldl_internalRound_toNat (diag : State12) (rcs : List Goldilocks) (s : State12) :
    (rcs.foldl (fun st rc => internalRound diag rc st) s).toSpec =
      (rcs.map Goldilocks.toNat).foldl (fun st rc => internalRoundSpec diag.toSpec rc st)
        s.toSpec := by
  induction rcs generalizing s with
  | nil => rfl
  | cons rc rest ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, internalRound_toNat]

theorem permute_canonical (p : Params12) (s : State12) :
    (permute p s).Canonical := by
  unfold permute
  exact foldl_externalRound_canonical _ _
    (foldl_internalRound_canonical _ _ _
      (foldl_externalRound_canonical _ _ (applyExternalLinear_canonical s)))

theorem permute_toNat (p : Params12) (s : State12) :
    (permute p s).toSpec = permuteSpec p.toSpec s.toSpec := by
  unfold permute permuteSpec Params12.toSpec
  dsimp only
  rw [foldl_externalRound_toNat, foldl_internalRound_toNat, foldl_externalRound_toNat,
    applyExternalLinear_toNat]

/-! ## STARK Merkle Compression & Sponge Hash -/

theorem compress2to1_canonical (p : Params12) (left right : Digest4) :
    (compress2to1 p left right).Canonical :=
  State12.canonical_toDigest4 (permute_canonical p _)

theorem compress2to1_toNat (p : Params12) (left right : Digest4) :
    (compress2to1 p left right).toSpec = compress2to1Spec p.toSpec left.toSpec right.toSpec := by
  unfold compress2to1 compress2to1Spec
  dsimp only
  rw [State12.toDigest4_toSpec, permute_toNat]
  congr 1

private theorem absorbChunk_toNat (s : State12) (x0 x1 x2 x3 x4 x5 x6 x7 : Goldilocks) :
    (absorbChunk s x0 x1 x2 x3 x4 x5 x6 x7).toSpec =
      absorbChunkSpec s.toSpec x0.toNat x1.toNat x2.toNat x3.toNat
        x4.toNat x5.toNat x6.toNat x7.toNat := by
  unfold absorbChunk absorbChunkSpec State12.toSpec
  simp only [Goldilocks.toNat_add]

private theorem absorbLoop_canonical (p : Params12) (s : State12) (msg : List Goldilocks) :
    (absorbLoop p s msg).Canonical := by
  match msg with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    unfold absorbLoop
    exact absorbLoop_canonical p _ rest
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _] | [_, _, _] | [_, _] | [_] | [] =>
    unfold absorbLoop
    exact permute_canonical p _

private theorem absorbLoop_toNat (p : Params12) (s : State12) (msg : List Goldilocks) :
    (absorbLoop p s msg).toSpec =
      absorbLoopSpec p.toSpec s.toSpec (msg.map Goldilocks.toNat) := by
  match msg with
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest =>
    simp only [List.map_cons, absorbLoop, absorbLoopSpec]
    rw [absorbLoop_toNat p _ rest, permute_toNat, absorbChunk_toNat]
  | [x0, x1, x2, x3, x4, x5, x6] =>
    simp only [List.map_cons, List.map_nil, absorbLoop, absorbLoopSpec]
    rw [permute_toNat, absorbChunk_toNat, Goldilocks.toNat_one]
  | [x0, x1, x2, x3, x4, x5] =>
    simp only [List.map_cons, List.map_nil, absorbLoop, absorbLoopSpec]
    rw [permute_toNat, absorbChunk_toNat, Goldilocks.toNat_one, Goldilocks.toNat_zero]
  | [x0, x1, x2, x3, x4] =>
    simp only [List.map_cons, List.map_nil, absorbLoop, absorbLoopSpec]
    rw [permute_toNat, absorbChunk_toNat, Goldilocks.toNat_one, Goldilocks.toNat_zero]
  | [x0, x1, x2, x3] =>
    simp only [List.map_cons, List.map_nil, absorbLoop, absorbLoopSpec]
    rw [permute_toNat, absorbChunk_toNat, Goldilocks.toNat_one, Goldilocks.toNat_zero]
  | [x0, x1, x2] =>
    simp only [List.map_cons, List.map_nil, absorbLoop, absorbLoopSpec]
    rw [permute_toNat, absorbChunk_toNat, Goldilocks.toNat_one, Goldilocks.toNat_zero]
  | [x0, x1] =>
    simp only [List.map_cons, List.map_nil, absorbLoop, absorbLoopSpec]
    rw [permute_toNat, absorbChunk_toNat, Goldilocks.toNat_one, Goldilocks.toNat_zero]
  | [x0] =>
    simp only [List.map_cons, List.map_nil, absorbLoop, absorbLoopSpec]
    rw [permute_toNat, absorbChunk_toNat, Goldilocks.toNat_one, Goldilocks.toNat_zero]
  | [] =>
    simp only [List.map_nil, absorbLoop, absorbLoopSpec]
    rw [permute_toNat, absorbChunk_toNat, Goldilocks.toNat_one, Goldilocks.toNat_zero]

theorem spongeHash_canonical (p : Params12) (msg : List Goldilocks) :
    (spongeHash p msg).Canonical :=
  State12.canonical_toDigest4 (absorbLoop_canonical p State12.zero msg)

theorem spongeHash_toNat (p : Params12) (msg : List Goldilocks) :
    (spongeHash p msg).toSpec = spongeHashSpec p.toSpec (msg.map Goldilocks.toNat) := by
  unfold spongeHash spongeHashSpec
  rw [State12.toDigest4_toSpec, absorbLoop_toNat, State12.toSpec_zero]

/-! ## Canonicality of `defaultParams12` -/

theorem splitmixRC_canonical (idx : Nat) : (splitmixRC idx).Canonical :=
  Goldilocks.canonical_ofUInt64 _

theorem rcState12_canonical (base : Nat) : (rcState12 base).Canonical :=
  ⟨splitmixRC_canonical _, splitmixRC_canonical _, splitmixRC_canonical _,
   splitmixRC_canonical _, splitmixRC_canonical _, splitmixRC_canonical _,
   splitmixRC_canonical _, splitmixRC_canonical _, splitmixRC_canonical _,
   splitmixRC_canonical _, splitmixRC_canonical _, splitmixRC_canonical _⟩

theorem defaultDiag12_canonical : defaultDiag12.Canonical := by
  unfold State12.Canonical Goldilocks.Canonical defaultDiag12
  decide

theorem defaultParams12_canonical : defaultParams12.Canonical := by
  unfold Params12.Canonical defaultParams12
  refine ⟨?_, ?_, ?_, defaultDiag12_canonical⟩
  · intro rc hmem
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hmem
    exact rcState12_canonical _
  · intro rc hmem
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hmem
    exact splitmixRC_canonical _
  · intro rc hmem
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hmem
    exact rcState12_canonical _

end IxMP.Hash.Poseidon2
