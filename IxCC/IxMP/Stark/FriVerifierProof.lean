import IxMP.Stark.FriVerifier
import IxMP.Hash.MerkleProof
import IxMP.Poly.StarkPolyProof

/-!
# Soundness Proofs for Multi-Round Poseidon2 FRI Prover & Verifier (`IxMP.Stark.FriVerifierProof`)

Formal verification of `IxMP.Stark.FriVerifier`:
- Fiat-Shamir challenge replay determinism (`friDeriveChallenges_eq_commit`).
- Canonicality of committed roots, folded layers, and squeezed challenges
  (`friCommit_canonical`, `friDeriveChallenges_canonical`).
- End-to-end multi-round FRI completeness (`friProve_verify_true`).
- End-to-end cryptographic query binding (`friVerifyQuery_round_binding`): any accepted query
  opening that disagrees with an honestly committed round at either `valPos` or `valNeg` yields
  an explicit Poseidon2 `compress2to1` collision (`IsCollision p`).
-/

set_option autoImplicit false

namespace IxMP.Stark.Fri

open IxMP.Field
open IxMP.Hash.Poseidon2
open IxMP.Hash.Merkle
open IxMP.Poly.StarkPoly

/-! ## Basic Helpers (`hashFp5`, `fp5Eq`, `foldLayerWithInv`, `indexDirs`) -/

theorem hashFp5_canonical (p : Params12) (v : Fp5) : (hashFp5 p v).Canonical := by
  unfold hashFp5
  exact compress2to1_canonical p _ _

theorem hashFp5_collision {p : Params12} {v1 v2 : Fp5}
    (hne : v1 ≠ v2) (heq : hashFp5 p v1 = hashFp5 p v2) :
    ∃ a1 b1 a2 b2, IsCollision p a1 b1 a2 b2 := by
  refine ⟨⟨v1.c0, v1.c1, v1.c2, v1.c3⟩,
    ⟨v1.c4, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩,
    ⟨v2.c0, v2.c1, v2.c2, v2.c3⟩,
    ⟨v2.c4, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩, ?_, heq⟩
  intro hpair
  have h1 := congrArg Prod.fst hpair
  have h2 := congrArg Prod.snd hpair
  cases v1; cases v2
  simp only [Digest4.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
  obtain ⟨rfl, _, _, _⟩ := h2
  exact hne rfl

theorem fp5Eq_eq_true_iff (a b : Fp5) : fp5Eq a b = true ↔ a = b := by
  cases a with | mk a0 a1 a2 a3 a4 =>
  cases b with | mk b0 b1 b2 b3 b4 =>
  cases a0; cases a1; cases a2; cases a3; cases a4
  cases b0; cases b1; cases b2; cases b3; cases b4
  unfold fp5Eq
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    subst h0; subst h1; subst h2; subst h3; subst h4; rfl
  · intro h
    cases h
    exact ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩

theorem foldTriples_length :
    ∀ (xs ys invs : List Fp5) (alpha : Fp5) (n : Nat),
      xs.length = n → ys.length = n → invs.length = n →
      (foldTriples xs ys invs alpha).length = n
  | [], [], [], _, 0, _, _, _ => rfl
  | _ :: xs, _ :: ys, _ :: invs, alpha, n + 1, hx, hy, hi => by
    unfold foldTriples
    simp only [List.length_cons] at hx hy hi ⊢
    rw [foldTriples_length xs ys invs alpha n (by omega) (by omega) (by omega)]
  | [], _, _, _, _ + 1, hx, _, _ => by simp at hx
  | _ :: _, [], _, _, _ + 1, _, hy, _ => by simp at hy
  | _ :: _, _ :: _, [], _, _ + 1, _, _, hi => by simp at hi
  | _ :: _, _, _, _, 0, hx, _, _ => by simp at hx
  | _, _ :: _, _, _, 0, _, hy, _ => by simp at hy
  | _, _, _ :: _, _, 0, _, _, hi => by simp at hi

theorem foldTriples_getElem :
    ∀ (xs ys invs : List Fp5) (alpha : Fp5) (n i : Nat)
      (hx : xs.length = n) (hy : ys.length = n) (hi : invs.length = n) (hlt : i < n),
      (foldTriples xs ys invs alpha)[i]'(by
          rw [foldTriples_length xs ys invs alpha n hx hy hi]; exact hlt) =
        friFoldPair (xs[i]'(by omega)) (ys[i]'(by omega)) (invs[i]'(by omega)) alpha
  | _ :: _, _ :: _, _ :: _, _, _ + 1, 0, _, _, _, _ => rfl
  | _ :: xs, _ :: ys, _ :: invs, alpha, n + 1, i + 1, hx, hy, hi, hlt => by
    have hx' : xs.length = n := by simp only [List.length_cons] at hx; omega
    have hy' : ys.length = n := by simp only [List.length_cons] at hy; omega
    have hi' : invs.length = n := by simp only [List.length_cons] at hi; omega
    have ih := foldTriples_getElem xs ys invs alpha n i hx' hy' hi' (by omega)
    exact ih
  | [], _, _, _, _, _, hx, _, _, hlt => by simp at hx; omega
  | _ :: _, [], _, _, _, _, _, hy, _, hlt => by simp at hy; omega
  | _ :: _, _ :: _, [], _, _, _, _, _, hi, hlt => by simp at hi; omega
  | _ :: _, _ :: _, _ :: _, _, 0, _, hx, _, _, _ => by simp at hx

theorem foldTriples_canonical :
    ∀ (xs ys invs : List Fp5) (alpha : Fp5) (v : Fp5),
      v ∈ foldTriples xs ys invs alpha → v.Canonical
  | x :: xs, y :: ys, inv :: invs, alpha, v, hv => by
    unfold foldTriples at hv
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact friFoldPair_canonical x y inv alpha
    · exact foldTriples_canonical xs ys invs alpha v hmem
  | [], _, _, _, _, hv => nomatch hv
  | _ :: _, [], _, _, _, hv => nomatch hv
  | _ :: _, _ :: _, [], _, _, hv => nomatch hv

theorem foldLayerWithInv_length {layer inv2xs : List Fp5} {alpha : Fp5} {half : Nat}
    (hsz : layer.length = 2 * half) (hinv : inv2xs.length = half) :
    (foldLayerWithInv layer inv2xs alpha).length = half := by
  unfold foldLayerWithInv
  have hdiv : layer.length / 2 = half := by omega
  rw [hdiv]
  apply foldTriples_length _ _ _ _ half
  · rw [List.length_take]; omega
  · rw [List.length_drop]; omega
  · exact hinv

theorem foldLayerWithInv_getElem {layer inv2xs : List Fp5} {alpha : Fp5} {half i : Nat}
    (hsz : layer.length = 2 * half) (hinv : inv2xs.length = half) (hi : i < half) :
    (foldLayerWithInv layer inv2xs alpha)[i]'(by rw [foldLayerWithInv_length hsz hinv]; exact hi) =
      friFoldPair (layer[i]'(by omega)) (layer[i + half]'(by omega))
        (inv2xs[i]'(by omega)) alpha := by
  unfold foldLayerWithInv
  have htk : (layer.take (layer.length / 2)).length = half := by rw [List.length_take]; omega
  have hdr : (layer.drop (layer.length / 2)).length = half := by rw [List.length_drop]; omega
  rw [foldTriples_getElem _ _ _ _ half i htk hdr hinv hi]
  have heq1 : (layer.take (layer.length / 2))[i]'(by rw [htk]; exact hi) = layer[i]'(by omega) :=
    List.getElem_take
  have heq2 : (layer.drop (layer.length / 2))[i]'(by rw [hdr]; exact hi) =
      layer[i + half]'(by omega) := by
    rw [List.getElem_drop]
    congr 1
    omega
  rw [heq1, heq2]

theorem foldLayerWithInv_canonical (layer inv2xs : List Fp5) (alpha : Fp5) :
    ∀ v ∈ foldLayerWithInv layer inv2xs alpha, v.Canonical :=
  fun v hv => foldTriples_canonical _ _ _ alpha v hv

theorem openPath_dirs (p : Params12) :
    ∀ (depth : Nat) (leaves : List Digest4) (idx : Nat),
      (openPath p depth leaves idx).map Prod.fst = indexDirs depth idx
  | 0, _, _ => rfl
  | depth + 1, leaves, idx => by
    unfold openPath indexDirs
    simp only [List.map_cons]
    rw [openPath_dirs p depth (pairLayer p leaves) (idx / 2)]

/-! ## Step Equations, Challenge Replay & Canonicality -/

private theorem friCommit_succ (p : Params12) (tr : FsTranscript) (depth : Nat)
    (layer : List Fp5) (inv2xLayers : List (List Fp5)) :
    let leaves := layer.map (hashFp5 p)
    let root := merkleRoot p (depth + 1) leaves
    let tr1 := tr.observeDigest p root
    let alpha := (tr1.squeezeFp5 p).1
    let tr2 := (tr1.squeezeFp5 p).2
    let inv2xs := inv2xLayers.headD []
    let nextLayer := foldLayerWithInv layer inv2xs alpha
    let recRes := friCommit p tr2 depth nextLayer inv2xLayers.tail
    friCommit p tr (depth + 1) layer inv2xLayers =
      ({ root := root, layer := layer, leaves := leaves, alpha := alpha, inv2xs := inv2xs } ::
        recRes.1, recRes.2.1, recRes.2.2) := rfl

private theorem friDeriveChallenges_cons (p : Params12) (tr : FsTranscript)
    (root : Digest4) (rest : List Digest4) :
    let tr1 := tr.observeDigest p root
    let alpha := (tr1.squeezeFp5 p).1
    let tr2 := (tr1.squeezeFp5 p).2
    let recRes := friDeriveChallenges p tr2 rest
    friDeriveChallenges p tr (root :: rest) = (alpha :: recRes.1, recRes.2) := rfl

theorem friCommit_length (p : Params12) :
    ∀ (depth : Nat) (tr : FsTranscript) (layer : List Fp5) (inv2xLayers : List (List Fp5)),
      (friCommit p tr depth layer inv2xLayers).1.length = depth
  | 0, _, _, _ => rfl
  | depth + 1, tr, layer, inv2xLayers => by
    rw [friCommit_succ]
    simp only [List.length_cons]
    rw [friCommit_length p depth]

/-- **Fiat-Shamir challenge replay determinism**: `friDeriveChallenges` reproduces the exact
challenges and final transcript produced during `friCommit`. -/
theorem friDeriveChallenges_eq_commit (p : Params12) :
    ∀ (depth : Nat) (tr : FsTranscript) (layer : List Fp5) (inv2xLayers : List (List Fp5)),
      friDeriveChallenges p tr
          ((friCommit p tr depth layer inv2xLayers).1.map FriCommitLayer.root) =
        ((friCommit p tr depth layer inv2xLayers).1.map FriCommitLayer.alpha,
          (friCommit p tr depth layer inv2xLayers).2.2)
  | 0, _, _, _ => rfl
  | depth + 1, tr, layer, inv2xLayers => by
    rw [friCommit_succ]
    simp only [List.map_cons]
    rw [friDeriveChallenges_cons]
    rw [friDeriveChallenges_eq_commit p depth]

/-- Every squeezed challenge from `friDeriveChallenges` is canonical, and canonicality of the
transcript is preserved. -/
theorem friDeriveChallenges_canonical (p : Params12) :
    ∀ (roots : List Digest4) (tr : FsTranscript),
      (∀ a ∈ (friDeriveChallenges p tr roots).1, a.Canonical) ∧
      (tr.Canonical → (friDeriveChallenges p tr roots).2.Canonical)
  | [], _ => ⟨(fun _ h => nomatch h), id⟩
  | root :: rest, tr => by
    rw [friDeriveChallenges_cons]
    dsimp only
    have htr1 : (tr.observeDigest p root).Canonical :=
      FsTranscript.observeDigest_canonical p tr root
    have hsq := FsTranscript.squeezeFp5_canonical (p := p) htr1
    have ih := friDeriveChallenges_canonical p rest (tr.observeDigest p root |>.squeezeFp5 p).2
    refine ⟨?_, fun _ => ih.2 hsq.2⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact hsq.1
    · exact ih.1 a hmem

/-- Every committed root, squeezed challenge, leaf hash, folded evaluation, final constant, and
final transcript produced by `friCommit` is canonical. -/
theorem friCommit_canonical (p : Params12) :
    ∀ (depth : Nat) (tr : FsTranscript) (layer : List Fp5) (inv2xLayers : List (List Fp5)),
      tr.Canonical →
      (∀ v ∈ layer, v.Canonical) →
      let res := friCommit p tr depth layer inv2xLayers
      (∀ c ∈ res.1,
        c.root.Canonical ∧ c.alpha.Canonical ∧
        (∀ v ∈ c.layer, v.Canonical) ∧ (∀ d ∈ c.leaves, d.Canonical)) ∧
      res.2.1.Canonical ∧
      res.2.2.Canonical
  | 0, tr, layer, _, htr, hlayer => by
    refine ⟨(fun _ h => nomatch h), ?_, htr⟩
    cases layer with
    | nil => exact Fp5.canonical_zero
    | cons v _ => exact hlayer v (List.mem_cons_self ..)
  | depth + 1, tr, layer, inv2xLayers, _, hlayer => by
    rw [friCommit_succ]
    dsimp only
    let root := merkleRoot p (depth + 1) (layer.map (hashFp5 p))
    let alpha := ((tr.observeDigest p root).squeezeFp5 p).1
    have htr1 : (tr.observeDigest p root).Canonical :=
      FsTranscript.observeDigest_canonical p tr root
    have hsq := FsTranscript.squeezeFp5_canonical (p := p) htr1
    have hnextCan : ∀ v ∈ foldLayerWithInv layer (inv2xLayers.headD []) alpha, v.Canonical :=
      foldLayerWithInv_canonical layer (inv2xLayers.headD []) alpha
    have ih := friCommit_canonical p depth ((tr.observeDigest p root).squeezeFp5 p).2
      (foldLayerWithInv layer (inv2xLayers.headD []) alpha) inv2xLayers.tail hsq.2 hnextCan
    refine ⟨?_, ih.2.1, ih.2.2⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · refine ⟨merkleRoot_canonical_of_pos p (depth + 1) _ (Nat.succ_pos depth),
        hsq.1, hlayer, ?_⟩
      intro d hd
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hd
      exact hashFp5_canonical p v
    · exact ih.1 c hmem

/-! ## End-to-End FRI Completeness (`friProve_verify_true`) -/

/-- Exact expected lengths of the per-round `inv2x` tables for a `depth`-round FRI protocol:
round `r` has length `2 ^ (depth - 1 - r)`. -/
def Inv2xLengths : Nat → List (List Fp5) → Prop
  | 0, _ => True
  | depth + 1, invs :: rest => invs.length = 2 ^ depth ∧ Inv2xLengths depth rest
  | _ + 1, [] => False

private theorem list_getD_eq {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem friVerifyQueryAux_complete (p : Params12) :
    ∀ (depth : Nat) (tr : FsTranscript) (layer : List Fp5) (inv2xLayers : List (List Fp5))
      (idx : Nat) (exp? : Option Fp5)
      (hsz : layer.length = 2 ^ depth)
      (_hinv : Inv2xLengths depth inv2xLayers)
      (hidx : idx < 2 ^ depth),
      (∀ e, exp? = some e → e = layer[idx]'(by omega)) →
      let res := friCommit p tr depth layer inv2xLayers
      friVerifyQueryAux p depth (res.1.map FriCommitLayer.root) (res.1.map FriCommitLayer.alpha)
        inv2xLayers res.2.1 exp? idx (friOpenQuery p depth res.1 idx) = true
  | 0, _, layer, _, idx, exp?, hsz, _, hidx, hexp => by
    cases layer with
    | nil => simp at hsz
    | cons v rest =>
      have hi0 : idx = 0 := by simp at hidx; omega
      subst hi0
      unfold friCommit friOpenQuery friVerifyQueryAux
      cases exp? with
      | none => rfl
      | some e =>
        have he := hexp e rfl
        simp only [List.map_nil, fp5Eq_eq_true_iff]
        exact he
  | depth + 1, tr, layer, inv2xLayers, idx, exp?, hsz, hinv, hidx, hexp => by
    cases inv2xLayers with
    | nil => exact False.elim hinv
    | cons invs restInvs =>
      obtain ⟨hinvLen, hinvRest⟩ := hinv
      dsimp only
      rw [friCommit_succ]
      dsimp only
      simp only [List.map_cons, List.headD_cons, List.tail_cons]
      unfold friOpenQuery friVerifyQueryAux
      dsimp only
      have hhalfPos : 0 < 2 ^ depth := Nat.two_pow_pos depth
      have hposLt : idx % 2 ^ depth < 2 ^ depth := Nat.mod_lt idx hhalfPos
      have hsz2 : layer.length = 2 * 2 ^ depth := by rw [hsz, Nat.pow_succ']
      have hposBound : idx % 2 ^ depth < layer.length := by omega
      have hnegBound : idx % 2 ^ depth + 2 ^ depth < layer.length := by omega
      have hleavesSz : (layer.map (hashFp5 p)).length = 2 ^ (depth + 1) := by
        rw [List.length_map, hsz]
      have hposL : idx % 2 ^ depth < 2 ^ (depth + 1) := by omega
      have hnegL : idx % 2 ^ depth + 2 ^ depth < 2 ^ (depth + 1) := by omega
      have hdirs1 : ((openPath p (depth + 1) (layer.map (hashFp5 p)) (idx % 2 ^ depth)).map
          Prod.fst == indexDirs (depth + 1) (idx % 2 ^ depth)) = true :=
        beq_iff_eq.mpr (openPath_dirs p (depth + 1) _ _)
      have hdirs2 : ((openPath p (depth + 1) (layer.map (hashFp5 p))
          (idx % 2 ^ depth + 2 ^ depth)).map Prod.fst ==
          indexDirs (depth + 1) (idx % 2 ^ depth + 2 ^ depth)) = true :=
        beq_iff_eq.mpr (openPath_dirs p (depth + 1) _ _)
      have hvp1 : verifyPath p (hashFp5 p (layer.getD (idx % 2 ^ depth) Fp5.zero))
          (openPath p (depth + 1) (layer.map (hashFp5 p)) (idx % 2 ^ depth))
          (merkleRoot p (depth + 1) (layer.map (hashFp5 p))) = true := by
        rw [list_getD_eq hposBound]
        have h := openPath_verifyPath p (depth + 1) (layer.map (hashFp5 p))
          (idx % 2 ^ depth) hleavesSz hposL
        rwa [List.getElem_map] at h
      have hvp2 : verifyPath p (hashFp5 p (layer.getD (idx % 2 ^ depth + 2 ^ depth) Fp5.zero))
          (openPath p (depth + 1) (layer.map (hashFp5 p)) (idx % 2 ^ depth + 2 ^ depth))
          (merkleRoot p (depth + 1) (layer.map (hashFp5 p))) = true := by
        rw [list_getD_eq hnegBound]
        have h := openPath_verifyPath p (depth + 1) (layer.map (hashFp5 p))
          (idx % 2 ^ depth + 2 ^ depth) hleavesSz hnegL
        rwa [List.getElem_map] at h
      have hnextSz : (foldLayerWithInv layer invs
          ((tr.observeDigest p
            (merkleRoot p (depth + 1) (layer.map (hashFp5 p)))).squeezeFp5 p).1).length =
          2 ^ depth :=
        foldLayerWithInv_length hsz2 hinvLen
      have hfoldEq : friFoldPair (layer.getD (idx % 2 ^ depth) Fp5.zero)
          (layer.getD (idx % 2 ^ depth + 2 ^ depth) Fp5.zero)
          (invs.getD (idx % 2 ^ depth) Fp5.zero)
          ((tr.observeDigest p (merkleRoot p (depth + 1) (layer.map (hashFp5 p)))).squeezeFp5 p).1 =
          (foldLayerWithInv layer invs
            ((tr.observeDigest p
              (merkleRoot p (depth + 1) (layer.map (hashFp5 p)))).squeezeFp5 p).1)[
              idx % 2 ^ depth]'(by rw [hnextSz]; exact hposLt) := by
        rw [list_getD_eq hposBound, list_getD_eq hnegBound, list_getD_eq (by omega),
          foldLayerWithInv_getElem hsz2 hinvLen hposLt]
      have ih := friVerifyQueryAux_complete p depth
        ((tr.observeDigest p (merkleRoot p (depth + 1) (layer.map (hashFp5 p)))).squeezeFp5 p).2
        (foldLayerWithInv layer invs
          ((tr.observeDigest p
            (merkleRoot p (depth + 1) (layer.map (hashFp5 p)))).squeezeFp5 p).1)
        restInvs (idx % 2 ^ depth)
        (some (friFoldPair (layer.getD (idx % 2 ^ depth) Fp5.zero)
          (layer.getD (idx % 2 ^ depth + 2 ^ depth) Fp5.zero)
          (invs.getD (idx % 2 ^ depth) Fp5.zero)
          ((tr.observeDigest p (merkleRoot p (depth + 1) (layer.map (hashFp5 p)))).squeezeFp5 p).1))
        hnextSz hinvRest hposLt (fun _ he => Option.some.inj he ▸ hfoldEq)
      simp only [hdirs1, hdirs2, hvp1, hvp2, Bool.true_and]
      cases exp? with
      | none =>
        dsimp only
        rw [Bool.true_and]
        exact ih
      | some e =>
        dsimp only
        have he := hexp e rfl
        have hexpOk : (if idx < 2 ^ depth then fp5Eq (layer.getD (idx % 2 ^ depth) Fp5.zero) e
            else fp5Eq (layer.getD (idx % 2 ^ depth + 2 ^ depth) Fp5.zero) e) = true := by
          by_cases hlt : idx < 2 ^ depth
          · rw [ite_eq_left hlt, list_getD_eq hposBound, fp5Eq_eq_true_iff, he]
            congr 1
            exact Nat.mod_eq_of_lt hlt
          · rw [ite_eq_right hlt, list_getD_eq hnegBound, fp5Eq_eq_true_iff, he]
            congr 1
            have hmod : idx % 2 ^ depth = idx - 2 ^ depth := by
              have hsub : idx = (idx - 2 ^ depth) + 2 ^ depth := by omega
              conv => lhs; rw [hsub]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by rw [Nat.pow_succ'] at hidx; omega)]
            omega
        rw [hexpOk, Bool.true_and]
        exact ih

/-- **End-to-end FRI completeness**: for any `depth`, any initial evaluation layer of length
`2 ^ depth`, matching `inv2xLayers`, and any query indices `< 2 ^ depth`, `friVerify` accepts
the proof generated by `friProve`. -/
theorem friProve_verify_true (p : Params12) (tr : FsTranscript) (depth : Nat)
    (layer : List Fp5) (inv2xLayers : List (List Fp5)) (queryIdxs : List Nat)
    (hsz : layer.length = 2 ^ depth)
    (hinv : Inv2xLengths depth inv2xLayers)
    (hq : ∀ idx ∈ queryIdxs, idx < 2 ^ depth) :
    friVerify p tr depth inv2xLayers (friProve p tr depth layer inv2xLayers queryIdxs) = true := by
  unfold friProve friVerify
  dsimp only
  have hlen : ((friCommit p tr depth layer inv2xLayers).1.map FriCommitLayer.root).length =
      depth := by
    rw [List.length_map, friCommit_length]
  have hne : (((friCommit p tr depth layer inv2xLayers).1.map FriCommitLayer.root).length !=
      depth) = false := by
    rw [hlen]; simp
  rw [hne, ite_eq_right Bool.false_ne_true, friDeriveChallenges_eq_commit]
  dsimp only
  rw [List.all_eq_true]
  intro q hqMem
  obtain ⟨idx, hidxMem, rfl⟩ := List.mem_map.mp hqMem
  have hidx : idx < 2 ^ depth := hq idx hidxMem
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hidx, ?_⟩
  unfold friVerifyQuery
  exact friVerifyQueryAux_complete p depth tr layer inv2xLayers idx none hsz hinv hidx
    (fun _ h => nomatch h)

/-! ## End-to-End Cryptographic Query Binding (`friVerifyQuery_round_binding`) -/

/-- Query index carried into round `r` of a `depth`-round FRI verification starting at `idx`. -/
def friRoundIdx : Nat → Nat → Nat → Nat
  | _, 0, idx => idx
  | 0, _ + 1, idx => idx
  | depth + 1, r + 1, idx => friRoundIdx depth r (idx % 2 ^ depth)

private theorem friSingleOpening_binding {p : Params12} {depth : Nat} {layer : List Fp5}
    {qIdx : Nat} {val : Fp5} {path : AuthPath}
    (hsz : layer.length = 2 ^ (depth + 1))
    (hqIdx : qIdx < 2 ^ (depth + 1))
    (hdirs : path.map Prod.fst = indexDirs (depth + 1) qIdx)
    (hvp : verifyPath p (hashFp5 p val) path (merkleRoot p (depth + 1) (layer.map (hashFp5 p))) =
      true)
    (hne : val ≠ layer.getD qIdx Fp5.zero) :
    ∃ a1 b1 a2 b2, IsCollision p a1 b1 a2 b2 := by
  have hlt : qIdx < layer.length := by omega
  rw [list_getD_eq hlt] at hne
  by_cases hh : hashFp5 p val = hashFp5 p (layer[qIdx]'hlt)
  · exact hashFp5_collision hne hh
  · have hleavesSz : (layer.map (hashFp5 p)).length = 2 ^ (depth + 1) := by
      rw [List.length_map, hsz]
    have hhonest := openPath_verifyPath p (depth + 1) (layer.map (hashFp5 p)) qIdx hleavesSz hqIdx
    rw [List.getElem_map] at hhonest
    have hdirsEq : path.map Prod.fst =
        (openPath p (depth + 1) (layer.map (hashFp5 p)) qIdx).map Prod.fst := by
      rw [hdirs, openPath_dirs]
    exact merkle_leaf_binding hdirsEq hvp hhonest hh

private theorem friVerifyQueryAux_round_binding (p : Params12) :
    ∀ (r depth : Nat) (tr : FsTranscript) (layer : List Fp5) (inv2xLayers : List (List Fp5))
      (idx : Nat) (exp? : Option Fp5) (openings : List FriRoundOpening),
      layer.length = 2 ^ depth →
      Inv2xLengths depth inv2xLayers →
      idx < 2 ^ depth →
      r < depth →
      friVerifyQueryAux p depth
        ((friCommit p tr depth layer inv2xLayers).1.map FriCommitLayer.root)
        ((friCommit p tr depth layer inv2xLayers).1.map FriCommitLayer.alpha)
        inv2xLayers (friCommit p tr depth layer inv2xLayers).2.1 exp? idx openings = true →
      ∀ (hop : r < openings.length)
        (hcommit : r < (friCommit p tr depth layer inv2xLayers).1.length),
      (let half := 2 ^ (depth - 1 - r)
       let posIdx := friRoundIdx depth r idx % half
       let negIdx := posIdx + half
       let c := (friCommit p tr depth layer inv2xLayers).1[r]'hcommit
       let op := openings[r]'hop
       op.valPos ≠ c.layer.getD posIdx Fp5.zero ∨ op.valNeg ≠ c.layer.getD negIdx Fp5.zero) →
      ∃ a1 b1 a2 b2, IsCollision p a1 b1 a2 b2
  | _, 0, _, _, _, _, _, _, _, _, _, hr, _, _, _, _ => by omega
  | 0, depth + 1, tr, layer, inv2xLayers, idx, exp?, openings, hsz, hinv, hidx, _, hver, hop,
      hcommit, htamper => by
    cases openings with
    | nil => simp at hop
    | cons op restOps =>
      rw [friCommit_succ] at hver
      simp only [List.map_cons] at hver
      unfold friVerifyQueryAux at hver
      simp only [Bool.and_eq_true, beq_iff_eq] at hver
      obtain ⟨⟨⟨⟨hdirP, hdirN⟩, ⟨hvpP, hvpN⟩⟩, _⟩, _⟩ := hver
      simp only [Nat.add_sub_cancel, Nat.sub_zero] at htamper
      have htamper' : op.valPos ≠ layer.getD (idx % 2 ^ depth) Fp5.zero ∨
          op.valNeg ≠ layer.getD (idx % 2 ^ depth + 2 ^ depth) Fp5.zero := htamper
      have hposLt : idx % 2 ^ depth < 2 ^ depth := Nat.mod_lt idx (Nat.two_pow_pos depth)
      have hposL : idx % 2 ^ depth < 2 ^ (depth + 1) := by rw [Nat.pow_succ']; omega
      have hnegL : idx % 2 ^ depth + 2 ^ depth < 2 ^ (depth + 1) := by rw [Nat.pow_succ']; omega
      rcases htamper' with hneP | hneN
      · exact friSingleOpening_binding hsz hposL hdirP hvpP hneP
      · exact friSingleOpening_binding hsz hnegL hdirN hvpN hneN
  | r + 1, depth + 1, tr, layer, inv2xLayers, idx, exp?, openings, hsz, hinv, hidx, hr, hver,
      hop, hcommit, htamper => by
    cases inv2xLayers with
    | nil => exact False.elim hinv
    | cons invs restInvs =>
      obtain ⟨hinvLen, hinvRest⟩ := hinv
      cases openings with
      | nil => simp at hop
      | cons op restOps =>
        rw [friCommit_succ] at hver
        simp only [List.map_cons, List.headD_cons, List.tail_cons] at hver
        unfold friVerifyQueryAux at hver
        simp only [Bool.and_eq_true] at hver
        have hverNext := hver.2
        have hsz2 : layer.length = 2 * 2 ^ depth := by rw [hsz, Nat.pow_succ']
        have hnextSz : (foldLayerWithInv layer invs
            ((tr.observeDigest p
              (merkleRoot p (depth + 1) (layer.map (hashFp5 p)))).squeezeFp5 p).1).length =
            2 ^ depth :=
          foldLayerWithInv_length hsz2 hinvLen
        have hposLt : idx % 2 ^ depth < 2 ^ depth := Nat.mod_lt idx (Nat.two_pow_pos depth)
        have hr' : r < depth := by omega
        have hop' : r < restOps.length := by simp only [List.length_cons] at hop; omega
        have hcommit' : r < (friCommit p
            ((tr.observeDigest p (merkleRoot p (depth + 1) (layer.map (hashFp5 p)))).squeezeFp5 p).2
            depth
            (foldLayerWithInv layer invs
              ((tr.observeDigest p
                (merkleRoot p (depth + 1) (layer.map (hashFp5 p)))).squeezeFp5 p).1)
            restInvs).1.length := by
          rw [friCommit_length]; exact hr'
        have hsubEq : depth + 1 - 1 - (r + 1) = depth - 1 - r := by omega
        simp only [hsubEq] at htamper
        exact friVerifyQueryAux_round_binding p r depth _ _ restInvs (idx % 2 ^ depth) _ restOps
          hnextSz hinvRest hposLt hr' hverNext hop' hcommit' htamper

/-- **End-to-end cryptographic FRI query binding**: for any honest `friCommit` execution and any
round `r < depth`, if `friVerifyQuery` accepts `openings` at `idx < 2 ^ depth` yet the opening at
round `r` disagrees with the honestly committed layer at either `valPos` or `valNeg`, then there
exists an explicit Poseidon2 `compress2to1 p` collision (`IsCollision p`). -/
theorem friVerifyQuery_round_binding (p : Params12) (tr : FsTranscript) (depth : Nat)
    (layer : List Fp5) (inv2xLayers : List (List Fp5)) (idx r : Nat)
    (openings : List FriRoundOpening)
    (hsz : layer.length = 2 ^ depth)
    (hinv : Inv2xLengths depth inv2xLayers)
    (hidx : idx < 2 ^ depth)
    (hr : r < depth)
    (hver : friVerifyQuery p depth
      ((friCommit p tr depth layer inv2xLayers).1.map FriCommitLayer.root)
      ((friCommit p tr depth layer inv2xLayers).1.map FriCommitLayer.alpha)
      inv2xLayers (friCommit p tr depth layer inv2xLayers).2.1 idx openings = true)
    (hop : r < openings.length)
    (hcommit : r < (friCommit p tr depth layer inv2xLayers).1.length)
    (htamper :
      let half := 2 ^ (depth - 1 - r)
      let posIdx := friRoundIdx depth r idx % half
      let negIdx := posIdx + half
      let c := (friCommit p tr depth layer inv2xLayers).1[r]'hcommit
      let op := openings[r]'hop
      op.valPos ≠ c.layer.getD posIdx Fp5.zero ∨ op.valNeg ≠ c.layer.getD negIdx Fp5.zero) :
    ∃ a1 b1 a2 b2, IsCollision p a1 b1 a2 b2 :=
  friVerifyQueryAux_round_binding p r depth tr layer inv2xLayers idx none openings hsz hinv hidx
    hr hver hop hcommit htamper

end IxMP.Stark.Fri
