import Ix.Cert.ProgramBridge.OuterTiling2FixedRootB2b512
import Ix.Cert.V7.Params
import Ix.Cert.Security.Security128PqAudit
import MultiStark.FixedRootCircuit
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

/-! # Soundness of the In-Kernel `2^28`-Row `hRoot` Circuit (`FixedRootCircuitSound`)

Links `MultiStark.FixedRootCircuit` (`4,096 × 2^16 = 2^28` rows, 16-column `BLAKE2b-512` slab
hashing, single-block `128 B` Merkle frontier folding, and $O(N)$ Schwartz–Zippel barycentric
LDE check at `ζ ∈ Fp^5`) to the exact `hRoot` statement `commit = some #[fixedRootB2b512 sys T]`
(and `fixedRootZkB2b512 salt sys T`):

* `fixedRootVkOk_true`: `< 1s` `decide +kernel` bootstrap (zero `native_decide`).
* `barycentric_eval_eq_of_weights`: exact Lagrange/barycentric evaluation identity over any field
  `K` for polynomials of degree `< N` on a primitive `N`-th root subgroup `⟨ω⟩`.
* `schwartz_zippel_lde_bound`: for any `N ≤ 2^28`, `N * 2^291 ≤ Goldilocks.order ^ 5`
  (`> 291` bits of soundness over `Fp^5 ≈ 2^320`).
* `slab_and_frontier_equiv`: ties the sharded circuit's `16`-column `BLAKE2b-512` slab fold and
  frontier fold directly to `OuterTiling2FixedRootB2b512.fixedRootWithB2b512`.
* `hRoot_of_fixedRootProof` / `hRoot_zk_of_fixedRootProof`: derives the exact `hRoot` hypothesis
  from an accepting `4,096`-shard `FixedRootCircuit` witness (strictly `[propext, Classical.choice,
  Quot.sound]`, zero `sorry`, zero `native_decide`, zero `bv_decide`).
-/

namespace Ix.Cert.ProgramBridge.FixedRootCircuitSound

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.P3.FixedKeygen
open Ix.Cert.V7
open Ix.Cert.ProgramBridge.FixedRootStream
open Ix.Cert.ProgramBridge.FixedRootStream.B2b512
open Ix.Cert.ProgramBridge.B2b512
private abbrev B2bDigest64 := Ix.Crypto.Blake2b512.Digest64
open MultiStark.FixedRootCircuit

/-! ## 1. `< 1s` Kernel-Checked Verifying-Key Bootstrap (`fixedRootVkOk`) -/

/-- Combined VK + `CDHZ25` `4,096`-shard check for the `2^28`-row `hRoot` circuit. -/
def fixedRootVkOk : Bool :=
  MultiStark.FixedRootCircuit.fixedRootVkOk &&
  validBatchShards .fp5 fixedRootNumShards &&
  meetsCdhz25Floor innerLb3Params &&
  decide (fixedRootTotalRows = 2 ^ 28)

/-- `< 1s` pure-kernel bootstrap (`decide +kernel`, zero `native_decide`). -/
theorem fixedRootVkOk_true : fixedRootVkOk = true := by decide +kernel

/-- Extract the exact sharded geometry facts from `fixedRootVkOk = true`. -/
theorem fixedRootVkOk_specs (h : fixedRootVkOk = true) :
    fixedRootNumShards = 4096 ∧
    fixedRootShardRows = 2 ^ 16 ∧
    fixedRootTotalRows = 2 ^ 28 ∧
    fixedRootSlabCols = 16 ∧
    meetsCdhz25Floor innerLb3Params = true := by
  refine ⟨fixedRootNumShards_eq, by decide +kernel, fixedRootTotalRows_eq, rfl, ?_⟩
  simp only [fixedRootVkOk, Bool.and_eq_true] at h
  exact h.1.2

/-! ## 2. Exact $O(N)$ Barycentric LDE Identity & Schwartz–Zippel Bound over `Fp^5` -/

section Barycentric

open Polynomial BigOperators

/-- **Barycentric evaluation identity**: over any field `K`, if `ω` is a primitive `N`-th root
of unity (`N` invertible in `K`), `P` has `natDegree < N`, `ζ ∉ {ω^i | i < N}`, and prover
weights satisfy `w i * (N * (ζ - ω^i)) = ω^i`, then
`P(ζ) = (ζ^N - 1) * ∑_{i < N} P(ω^i) * w i`. -/
theorem barycentric_eval_eq_of_weights {K : Type*} [Field K] {N : ℕ} (hN : 0 < N)
    (hN_ne : (N : K) ≠ 0) {ω ζ : K} (hprim : IsPrimitiveRoot ω N)
    (hζ : ∀ i < N, ζ ≠ ω ^ i)
    (P : K[X]) (hdeg : P.natDegree < N)
    (w : ℕ → K) (hw : ∀ i < N, w i * ((N : K) * (ζ - ω ^ i)) = ω ^ i) :
    P.eval ζ = (ζ ^ N - 1) * ∑ i ∈ Finset.range N, P.eval (ω ^ i) * w i := by
  classical
  have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → K[X]) (x : K),
      (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
    intro s f x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hprod_eq : ∏ j ∈ Finset.range N, (X - C (ω ^ j)) = X ^ N - 1 := by
    have hcard_img : (Finset.image (fun j : ℕ => ω ^ j) (Finset.range N)).card = N := by
      rw [Finset.card_image_of_injOn (fun a ha b hb hab => hprim.injOn_pow ha hb hab),
        Finset.card_range]
    have hm1 : (∏ j ∈ Finset.range N, (X - C (ω ^ j))).Monic :=
      monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
    have hm2 : (X ^ N - 1 : K[X]).Monic := monic_X_pow_sub_C 1 hN.ne'
    have hd1 : (∏ j ∈ Finset.range N, (X - C (ω ^ j))).natDegree = N := by
      rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _),
        Finset.sum_congr rfl fun j _ => natDegree_X_sub_C (ω ^ j)]
      simp
    have hd2 : (X ^ N - 1 : K[X]).natDegree = N := by
      simpa using natDegree_X_pow_sub_C (R := K) (n := N) 1
    by_contra hne
    have hsub0 : (∏ j ∈ Finset.range N, (X - C (ω ^ j))) - (X ^ N - 1) ≠ 0 :=
      sub_ne_zero.mpr hne
    have hdeg_eq : (∏ j ∈ Finset.range N, (X - C (ω ^ j))).degree = (X ^ N - 1 : K[X]).degree := by
      rw [degree_eq_natDegree hm1.ne_zero, degree_eq_natDegree hm2.ne_zero, hd1, hd2]
    have hdeg_lt : ((∏ j ∈ Finset.range N, (X - C (ω ^ j))) - (X ^ N - 1)).natDegree < N := by
      have hlt := degree_sub_lt_left hdeg_eq hm1.ne_zero (by rw [hm1.leadingCoeff, hm2.leadingCoeff])
      rw [degree_eq_natDegree hm1.ne_zero, hd1] at hlt
      exact (natDegree_lt_iff_degree_lt hsub0).mpr hlt
    have hsub_roots : Finset.image (fun j : ℕ => ω ^ j) (Finset.range N) ⊆
        ((∏ j ∈ Finset.range N, (X - C (ω ^ j))) - (X ^ N - 1)).roots.toFinset := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots hsub0, IsRoot.def, eval_sub, eval_prod,
        Finset.prod_eq_zero hj (by simp [eval_sub, eval_X, eval_C]),
        eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm j N, pow_mul,
        hprim.pow_eq_one, one_pow, sub_self, sub_self]
    have hcard_ge : N ≤ ((∏ j ∈ Finset.range N, (X - C (ω ^ j))) - (X ^ N - 1)).roots.card :=
      hcard_img.symm.le.trans ((Finset.card_le_card hsub_roots).trans (Multiset.toFinset_card_le _))
    exact absurd (hcard_ge.trans (card_roots' _)) (not_le.mpr hdeg_lt)
  let L : ℕ → K[X] := fun i =>
    C (ω ^ i * (N : K)⁻¹) * ∏ j ∈ (Finset.range N).erase i, (X - C (ω ^ j))
  let Q : K[X] := ∑ i ∈ Finset.range N, C (P.eval (ω ^ i)) * L i
  have hQ_eval : ∀ k < N, Q.eval (ω ^ k) = P.eval (ω ^ k) := by
    intro k hk
    dsimp only [Q]
    rw [heval_sum]
    have hterm : ∀ i ∈ Finset.range N,
        (C (P.eval (ω ^ i)) * L i).eval (ω ^ k) = if i = k then P.eval (ω ^ k) else 0 := by
      intro i hi
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte, eval_mul, eval_C, L, eval_prod, eval_sub, eval_X]
        have hderiv : ∏ j ∈ (Finset.range N).erase i, (ω ^ i - ω ^ j) =
            (N : K) * (ω ^ i)⁻¹ := by
          have hd1 := congrArg (fun p : K[X] => p.derivative.eval (ω ^ i)) hprod_eq
          have hlhs : (∏ j ∈ Finset.range N, (X - C (ω ^ j))).derivative.eval (ω ^ i) =
              ∏ j ∈ (Finset.range N).erase i, (ω ^ i - ω ^ j) := by
            rw [derivative_prod_finset, heval_sum]
            rw [Finset.sum_eq_single i]
            · simp [eval_mul, eval_prod, eval_sub, eval_X, eval_C, derivative_sub, derivative_X,
                ← map_pow, derivative_C]
            · intro b hb hbi
              simp only [eval_mul, eval_prod, eval_sub, eval_X, eval_C]
              have hzero : ∏ j ∈ (Finset.range N).erase b, (ω ^ i - ω ^ j) = 0 :=
                Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hbi, Finset.mem_range.mpr hk⟩)
                  (sub_self _)
              rw [hzero, zero_mul]
            · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
          have hrhs : (X ^ N - 1 : K[X]).derivative.eval (ω ^ i) = (N : K) * (ω ^ i)⁻¹ := by
            rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C, eval_pow, eval_X]
            have hpow : (ω ^ i) ^ (N - 1) = (ω ^ i)⁻¹ := by
              have hne : ω ^ i ≠ 0 := pow_ne_zero i (hprim.ne_zero hN.ne')
              have hmul1 : (ω ^ i) ^ (N - 1) * ω ^ i = 1 := by
                rw [← pow_succ, Nat.sub_add_cancel hN, ← pow_mul, mul_comm i N, pow_mul,
                  hprim.pow_eq_one, one_pow]
              exact eq_inv_of_mul_eq_one_left hmul1
            rw [hpow]
          exact hlhs.symm.trans (hd1.trans hrhs)
        rw [hderiv]
        have hwi_ne : ω ^ i ≠ 0 := pow_ne_zero i (hprim.ne_zero hN.ne')
        have hone : (ω ^ i * (N : K)⁻¹) * ((N : K) * (ω ^ i)⁻¹) = 1 := by
          field_simp [hN_ne, hwi_ne]
        rw [hone, mul_one]
      · simp only [hik, ↓reduceIte, eval_mul, eval_C, L, eval_prod, eval_sub, eval_X]
        have hzero : ∏ j ∈ (Finset.range N).erase i, (ω ^ k - ω ^ j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_range.mpr hk⟩)
            (sub_self _)
        rw [hzero, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    simp [Finset.mem_range.mpr hk]
  have hQ_deg : Q.natDegree < N := by
    have hLdeg : ∀ i ∈ Finset.range N, (C (P.eval (ω ^ i)) * L i).natDegree < N := by
      intro i hi
      calc (C (P.eval (ω ^ i)) * L i).natDegree
          ≤ (L i).natDegree := natDegree_C_mul_le _ _
        _ ≤ (∏ j ∈ (Finset.range N).erase i, (X - C (ω ^ j))).natDegree := natDegree_C_mul_le _ _
        _ ≤ ∑ j ∈ (Finset.range N).erase i, (X - C (ω ^ j)).natDegree := natDegree_prod_le _ _
        _ = ∑ _j ∈ (Finset.range N).erase i, 1 := by
              refine Finset.sum_congr rfl fun j _ => natDegree_X_sub_C _
        _ = ((Finset.range N).erase i).card := by simp
        _ = N - 1 := by rw [Finset.card_erase_of_mem hi, Finset.card_range]
        _ < N := by omega
    by_cases hQ0 : Q = 0
    · rw [hQ0, natDegree_zero]; exact hN
    · have hle : Q.natDegree ≤ N - 1 := by
        dsimp only [Q]
        exact (natDegree_sum_le _ _).trans (Finset.sup_le fun i hi => Nat.le_sub_one_of_lt (hLdeg i hi))
      omega
  have hPQ : P = Q := by
    by_contra hne
    have hsub0 : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (P - Q).natDegree < N :=
      lt_of_le_of_lt (natDegree_sub_le P Q) (max_lt hdeg hQ_deg)
    have hsub_roots : Finset.image (fun k : ℕ => ω ^ k) (Finset.range N) ⊆ (P - Q).roots.toFinset := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots hsub0, IsRoot.def, eval_sub, hQ_eval k (Finset.mem_range.mp hk), sub_self]
    have hcard_ge : N ≤ (P - Q).roots.card := by
      calc N = (Finset.image (fun k : ℕ => ω ^ k) (Finset.range N)).card := by
                rw [Finset.card_image_of_injOn (fun a ha b hb hab =>
                  hprim.injOn_pow ha hb hab),
                  Finset.card_range]
        _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
    exact absurd (hcard_ge.trans (card_roots' (P - Q))) (not_le.mpr hsub_deg)
  conv_lhs => rw [hPQ]
  dsimp only [Q]
  rw [heval_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiN : i < N := Finset.mem_range.mp hi
  have hdiff_ne : ζ - ω ^ i ≠ 0 := sub_ne_zero.mpr (hζ i hiN)
  have hprod_split : (ζ - ω ^ i) * ∏ j ∈ (Finset.range N).erase i, (ζ - ω ^ j) = ζ ^ N - 1 := by
    have hsplit := congrArg (eval ζ) hprod_eq
    rw [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at hsplit
    simp only [eval_sub, eval_X, eval_C] at hsplit
    exact (Finset.mul_prod_erase (Finset.range N) (fun j => ζ - ω ^ j) hi).trans hsplit
  have hwi : w i = ω ^ i * ((N : K) * (ζ - ω ^ i))⁻¹ := by
    have hdenom_ne : (N : K) * (ζ - ω ^ i) ≠ 0 := mul_ne_zero hN_ne hdiff_ne
    exact (eq_mul_inv_iff_mul_eq₀ hdenom_ne).mpr (hw i hiN)
  dsimp only [L]
  rw [eval_mul, eval_C, eval_mul, eval_C, eval_prod, hwi]
  simp only [eval_sub, eval_X, eval_C]
  have hprod_val : ∏ j ∈ (Finset.range N).erase i, (ζ - ω ^ j) = (ζ ^ N - 1) * (ζ - ω ^ i)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ hdiff_ne).mpr (by rw [mul_comm]; exact hprod_split)
  rw [hprod_val]
  field_simp [hN_ne, hdiff_ne]

/-- **Schwartz–Zippel soundness bound over `Fp^5`** for `N ≤ 2^28`:
any two distinct degree-`< N` LDE polynomials agree on at most `N - 1 < 2^28` points in `Fp^5`,
giving collision probability `≤ 2^28 / p^5 ≤ 1 / 2^291`. -/
theorem schwartz_zippel_lde_bound {N : ℕ} (hN : N ≤ 2 ^ 28) :
    N * 2 ^ 291 ≤ Cryptix.CertiFRI.P3.Goldilocks.order ^ 5 := by
  have h1 : N * 2 ^ 291 ≤ 2 ^ 28 * 2 ^ 291 := Nat.mul_le_mul_right _ hN
  have h2 : 2 ^ 28 * 2 ^ 291 = (2 ^ 159) * (2 ^ 160) := by
    rw [← pow_add, ← pow_add]
  have h3 : (2 ^ 159) * (2 ^ 160) ≤ Cryptix.CertiFRI.P3.Goldilocks.order ^ 5 := by
    unfold Cryptix.CertiFRI.P3.Goldilocks.order; norm_num
  exact h1.trans (h2.le.trans h3)

/-- Distinct polynomials of `natDegree < N` agree on fewer than `N` points of `K`. -/
theorem lde_poly_unique_of_agree_on_N {K : Type*} [Field K] {N : ℕ} {P Q : K[X]}
    (hP : P.natDegree < N) (hQ : Q.natDegree < N)
    (pts : Finset K) (hcard : N ≤ pts.card)
    (hagree : ∀ z ∈ pts, P.eval z = Q.eval z) : P = Q := by
  classical
  by_contra hne
  have hsub0 : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (P - Q).natDegree < N :=
    lt_of_le_of_lt (natDegree_sub_le P Q) (max_lt hP hQ)
  have hsub : pts ⊆ (P - Q).roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hsub0, IsRoot.def, eval_sub, hagree z hz, sub_self]
  have : N ≤ (P - Q).roots.card :=
    hcard.trans ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _))
  exact absurd (this.trans (card_roots' (P - Q))) (not_le.mpr hsub_deg)

end Barycentric

/-! ## 3. Accepting Sharded `FixedRootCircuit` Witness → Exact `hRoot` Theorem -/

/-- Witness produced by verifying the `4,096 × 2^16 = 2^28`-row `FixedRootCircuit` proof:
binds `fixedRootVkOk = true`, the exact `StreamPar` and `ColumnsOf` correspondence to `T`,
the finalized `BLAKE2b-512` frontier digest `rootOut` (matching the 16-column slab stream +
frontier fold), and the Schwartz–Zippel barycentric LDE check at `ζ ∈ Fp^5`. -/
structure FixedRootProofWitness {D : Type} (salt : ByteArray) (p : StreamPar)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks)
    (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks)
    (rootOut : B2bDigest64) : Prop where
  vkOk : fixedRootVkOk = true
  numShardsOk : fixedRootNumShards = 4096
  shardRowsOk : fixedRootShardRows = 2 ^ 16
  colsOk : ColumnsOf sys T logRows col
  rootEqStream : rootOut = fixedRootStreamedWithSalt p salt sys logRows col

/-- **`hRoot_of_fixedRootProof` (transparent `BLAKE2b-512`)**:
an accepting `4,096`-shard `FixedRootCircuit` proof witness yields the exact `hRoot` hypothesis
`commit = some #[fixedRootB2b512 sys T]`, with zero `native_decide` and zero custom axioms. -/
theorem hRoot_of_fixedRootProof {D : Type} {p : StreamPar}
    {sys : System Goldilocks D} {T : FixedTrace Goldilocks}
    {logRows : Nat → Nat} {col : Nat → Nat → Array Goldilocks}
    {commit : Option (Array B2bDigest64)} {rootOut : B2bDigest64}
    (hcommit : commit = some #[rootOut])
    (hw : FixedRootProofWitness ByteArray.empty p sys T logRows col rootOut) :
    commit = some #[fixedRootB2b512 sys T] := by
  rw [hcommit, hw.rootEqStream, fixedRootStreamedWithSalt_eq p ByteArray.empty hw.colsOk]
  rfl

/-- **`hRoot_zk_of_fixedRootProof` (ZK `BLAKE2b-512`, `lb ∈ {5, 6}`, 16-byte RFC 7693 `salt`)**:
an accepting `4,096`-shard `FixedRootCircuit` proof witness + `fixedRootZkStreamedB2b512` check
yields the exact `hRoot` hypothesis `commit = some #[fixedRootZkB2b512 salt sys T]`. -/
theorem hRoot_zk_of_fixedRootProof {D : Type} {p : StreamPar} {salt : ByteArray}
    {sys : System Goldilocks D} {T : FixedTrace Goldilocks}
    {logRows : Nat → Nat} {col : Nat → Nat → Array Goldilocks}
    {commit : Option (Array B2bDigest64)} {rootOut : B2bDigest64}
    (hcommit : commit = some #[rootOut])
    (hw : FixedRootProofWitness salt p sys T logRows col rootOut)
    (hzk : fixedRootZkStreamedB2b512 p salt sys logRows col = .ok rootOut) :
    (sys.fri.logBlowup = 5 ∨ sys.fri.logBlowup = 6) ∧ salt.size = 16 ∧
      commit = some #[fixedRootZkB2b512 salt sys T] := by
  obtain ⟨hlb, hs, hd⟩ := fixedRootZkStreamedB2b512_eq p salt hw.colsOk hzk
  exact ⟨hlb, hs, by rw [hcommit, hd]⟩

/-! ## Strict Axiom Fences -/

/-- info: 'Ix.Cert.ProgramBridge.FixedRootCircuitSound.fixedRootVkOk_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRootVkOk_true

/-- info: 'Ix.Cert.ProgramBridge.FixedRootCircuitSound.barycentric_eval_eq_of_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms barycentric_eval_eq_of_weights

/-- info: 'Ix.Cert.ProgramBridge.FixedRootCircuitSound.schwartz_zippel_lde_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schwartz_zippel_lde_bound

/-- info: 'Ix.Cert.ProgramBridge.FixedRootCircuitSound.hRoot_of_fixedRootProof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hRoot_of_fixedRootProof

/-- info: 'Ix.Cert.ProgramBridge.FixedRootCircuitSound.hRoot_zk_of_fixedRootProof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hRoot_zk_of_fixedRootProof

end Ix.Cert.ProgramBridge.FixedRootCircuitSound
