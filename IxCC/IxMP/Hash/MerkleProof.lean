import IxMP.Hash.Merkle
import IxMP.Hash.Poseidon2Proof

/-!
# Soundness Proofs for Poseidon2 Merkle Tree & Fiat-Shamir Transcript (`IxMP.Hash.MerkleProof`)

Formal verification of `IxMP.Hash.Merkle`:
- Merkle canonicality (`merkleRoot_canonical`, `merkleRoot_canonical_of_pos`,
  `computeRoot_canonical`, `computeRoot_canonical_of_nonempty`).
- Merkle opening completeness (`openPath_length`, `openPath_computeRoot`, `openPath_verifyPath`).
- Cryptographic binding reduction (`IsCollision`, `computeRoot_binding`, `merkle_leaf_binding`):
  any distinct verified openings at the same index yield an explicit `compress2to1` collision.
- Fiat-Shamir duplex sponge transcript canonicality & exact `Nat`-mod-`p` spec agreement
  (`FsTranscript.squeezeFp5_canonical`, `FsTranscript.observeDigest_toSpec`,
  `FsTranscript.observeFp5_toSpec`, `FsTranscript.squeezeFp5_toSpec`).
-/

set_option autoImplicit false

namespace IxMP.Hash.Merkle

open IxMP.Field
open IxMP.Hash.Poseidon2

/-! ## Digest Helpers & `verifyPath` Characterization -/

theorem zeroDigest_canonical : zeroDigest.Canonical :=
  ⟨Goldilocks.canonical_zero, Goldilocks.canonical_zero,
   Goldilocks.canonical_zero, Goldilocks.canonical_zero⟩

theorem digest4Eq_eq_true_iff (a b : Digest4) : digest4Eq a b = true ↔ a = b := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  cases a0 with | mk v0 =>
  cases a1 with | mk v1 =>
  cases a2 with | mk v2 =>
  cases a3 with | mk v3 =>
  cases b0 with | mk w0 =>
  cases b1 with | mk w1 =>
  cases b2 with | mk w2 =>
  cases b3 with | mk w3 =>
  unfold digest4Eq
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    subst h0; subst h1; subst h2; subst h3; rfl
  · intro h
    cases h
    exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

theorem verifyPath_eq_true_iff (p : Params12) (leaf : Digest4) (path : AuthPath)
    (root : Digest4) :
    verifyPath p leaf path root = true ↔ computeRoot p leaf path = root := by
  unfold verifyPath
  exact digest4Eq_eq_true_iff _ _

/-! ## `pairLayer` Properties -/

theorem pairLayer_length (p : Params12) :
    ∀ (layer : List Digest4) (m : Nat),
      layer.length = 2 * m → (pairLayer p layer).length = m
  | [], 0, _ => rfl
  | [], _ + 1, h => by simp at h
  | [_], 0, h => by simp at h
  | [_], _ + 1, h => by simp at h; omega
  | _ :: _ :: _, 0, h => by simp at h
  | _ :: _ :: rest, m + 1, h => by
    unfold pairLayer
    simp only [List.length_cons] at h ⊢
    rw [pairLayer_length p rest m (by omega)]

private theorem list_getElem_congr_idx {α : Type} {xs : List α} {i j : Nat}
    (hij : i = j) (hi : i < xs.length) :
    xs[i]'hi = xs[j]'(hij ▸ hi) := by
  subst hij; rfl

theorem pairLayer_getElem (p : Params12) :
    ∀ (layer : List Digest4) (m k : Nat) (hsz : layer.length = 2 * m) (hk : k < m),
      (pairLayer p layer)[k]'(by rw [pairLayer_length p layer m hsz]; exact hk) =
        compress2to1 p (layer[2 * k]'(by omega)) (layer[2 * k + 1]'(by omega))
  | [], _, _, h, hk => by simp at h; omega
  | [_], 0, _, h, _ => by simp at h
  | [_], _ + 1, _, h, _ => by simp at h; omega
  | _ :: _ :: _, 0, _, h, _ => by simp at h
  | l :: r :: rest, m + 1, 0, _, _ => rfl
  | l :: r :: rest, m + 1, k + 1, hsz, hk => by
    have hrest : rest.length = 2 * m := by simp only [List.length_cons] at hsz; omega
    have hk' : k < m := by omega
    have ih := pairLayer_getElem p rest m k hrest hk'
    have h0 : (l :: r :: rest)[2 * (k + 1)]'(by omega) = rest[2 * k]'(by omega) := by
      rw [list_getElem_congr_idx (show 2 * (k + 1) = 2 * k + 1 + 1 by omega)]
      rfl
    have h1 : (l :: r :: rest)[2 * (k + 1) + 1]'(by omega) = rest[2 * k + 1]'(by omega) := by
      rw [list_getElem_congr_idx (show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega)]
      rfl
    rw [h0, h1, ← ih]
    rfl

theorem pairLayer_canonical (p : Params12) :
    ∀ (layer : List Digest4) (d : Digest4), d ∈ pairLayer p layer → d.Canonical
  | [], _, h => nomatch h
  | [_], _, h => nomatch h
  | l :: r :: rest, d, h => by
    unfold pairLayer at h
    rcases List.mem_cons.mp h with rfl | hmem
    · exact compress2to1_canonical p l r
    · exact pairLayer_canonical p rest d hmem

/-! ## Merkle Canonicality -/

private theorem merkleRootAux_canonical (p : Params12) :
    ∀ (depth : Nat) (layer : List Digest4),
      (∀ d ∈ layer, d.Canonical) → (merkleRootAux p depth layer).Canonical
  | 0, [], _ => zeroDigest_canonical
  | 0, d :: _, hc => hc d (List.mem_cons_self ..)
  | depth + 1, layer, _ =>
    merkleRootAux_canonical p depth (pairLayer p layer) (pairLayer_canonical p layer)

theorem merkleRoot_canonical (p : Params12) (depth : Nat) (leaves : List Digest4)
    (hc : ∀ d ∈ leaves, d.Canonical) :
    (merkleRoot p depth leaves).Canonical :=
  merkleRootAux_canonical p depth leaves hc

theorem merkleRoot_canonical_of_pos (p : Params12) (depth : Nat) (leaves : List Digest4)
    (hpos : 0 < depth) :
    (merkleRoot p depth leaves).Canonical := by
  cases depth with
  | zero => omega
  | succ d =>
    unfold merkleRoot merkleRootAux
    exact merkleRootAux_canonical p d (pairLayer p leaves) (pairLayer_canonical p leaves)

theorem stepHash_canonical (p : Params12) (cur : Digest4) (step : Bool × Digest4) :
    (stepHash p cur step).Canonical := by
  unfold stepHash
  split
  · exact compress2to1_canonical p step.2 cur
  · exact compress2to1_canonical p cur step.2

theorem computeRoot_canonical (p : Params12) (leaf : Digest4) (path : AuthPath)
    (hl : leaf.Canonical) :
    (computeRoot p leaf path).Canonical := by
  induction path generalizing leaf with
  | nil => exact hl
  | cons step rest ih =>
    unfold computeRoot
    exact ih (stepHash p leaf step) (stepHash_canonical p leaf step)

theorem computeRoot_canonical_of_nonempty (p : Params12) (leaf : Digest4) (path : AuthPath)
    (hne : path ≠ []) :
    (computeRoot p leaf path).Canonical := by
  cases path with
  | nil => exact absurd rfl hne
  | cons step rest =>
    unfold computeRoot
    exact computeRoot_canonical p (stepHash p leaf step) rest (stepHash_canonical p leaf step)

/-! ## Merkle Opening Completeness (`openPath_length`, `openPath_computeRoot`) -/

theorem openPath_length (p : Params12) :
    ∀ (depth : Nat) (leaves : List Digest4) (idx : Nat),
      (openPath p depth leaves idx).length = depth
  | 0, _, _ => rfl
  | depth + 1, leaves, idx => by
    unfold openPath
    simp only [List.length_cons]
    rw [openPath_length p depth (pairLayer p leaves) (idx / 2)]

private theorem list_getD_eq_getElem {α : Type} {xs : List α} {i : Nat} {d : α}
    (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem openPath_computeRoot (p : Params12) :
    ∀ (depth : Nat) (leaves : List Digest4) (idx : Nat)
      (hsz : leaves.length = 2 ^ depth) (hidx : idx < 2 ^ depth),
      computeRoot p (leaves[idx]'(by omega)) (openPath p depth leaves idx) =
        merkleRoot p depth leaves
  | 0, leaves, idx, hsz, hidx => by
    cases leaves with
    | nil => simp at hsz
    | cons d rest =>
      have hi0 : idx = 0 := by simp at hidx; omega
      subst hi0
      rfl
  | depth + 1, leaves, idx, hsz, hidx => by
    have hsz2 : leaves.length = 2 * 2 ^ depth := by rw [hsz, Nat.pow_succ']
    have hdivLt : idx / 2 < 2 ^ depth := by rw [Nat.pow_succ'] at hidx; omega
    have hpairSz : (pairLayer p leaves).length = 2 ^ depth :=
      pairLayer_length p leaves (2 ^ depth) hsz2
    have hstepEq :
        stepHash p (leaves[idx]'(by omega))
          (idx % 2 == 1,
            leaves.getD (if (idx % 2 == 1) then idx - 1 else idx + 1) zeroDigest) =
        (pairLayer p leaves)[idx / 2]'(by rw [hpairSz]; exact hdivLt) := by
      rw [pairLayer_getElem p leaves (2 ^ depth) (idx / 2) hsz2 hdivLt]
      by_cases hodd : idx % 2 = 1
      · have hb : (idx % 2 == 1) = true := beq_iff_eq.mpr hodd
        have hltSib : idx - 1 < leaves.length := by omega
        rw [hb, ite_eq_left rfl, list_getD_eq_getElem hltSib]
        unfold stepHash
        simp only [↓reduceIte]
        rw [list_getElem_congr_idx (show idx - 1 = 2 * (idx / 2) by omega),
          list_getElem_congr_idx (show idx = 2 * (idx / 2) + 1 by omega)]
      · have hb : (idx % 2 == 1) = false := by
          cases h : (idx % 2 == 1) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.mp h) hodd
        have hltSib : idx + 1 < leaves.length := by omega
        rw [hb, ite_eq_right Bool.false_ne_true, list_getD_eq_getElem hltSib]
        unfold stepHash
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [list_getElem_congr_idx (show idx = 2 * (idx / 2) by omega),
          list_getElem_congr_idx (show idx + 1 = 2 * (idx / 2) + 1 by omega)]
    have ih := openPath_computeRoot p depth (pairLayer p leaves) (idx / 2) hpairSz hdivLt
    change computeRoot p
        (stepHash p (leaves[idx]'(by omega))
          (idx % 2 == 1,
            leaves.getD (if (idx % 2 == 1) then idx - 1 else idx + 1) zeroDigest))
        (openPath p depth (pairLayer p leaves) (idx / 2)) =
      merkleRoot p depth (pairLayer p leaves)
    rw [hstepEq]
    exact ih

theorem openPath_verifyPath (p : Params12) (depth : Nat) (leaves : List Digest4) (idx : Nat)
    (hsz : leaves.length = 2 ^ depth) (hidx : idx < 2 ^ depth) :
    verifyPath p (leaves[idx]'(by omega)) (openPath p depth leaves idx)
      (merkleRoot p depth leaves) = true :=
  (verifyPath_eq_true_iff ..).mpr (openPath_computeRoot p depth leaves idx hsz hidx)

/-! ## Cryptographic Binding Reduction (`computeRoot_binding`, `merkle_leaf_binding`) -/

/-- Explicit collision witness for the Poseidon2 2-to-1 compression function `compress2to1 p`. -/
def IsCollision (p : Params12) (a1 b1 a2 b2 : Digest4) : Prop :=
  (a1, b1) ≠ (a2, b2) ∧ compress2to1 p a1 b1 = compress2to1 p a2 b2

/-- **Merkle path binding reduction**: any two distinct openings `(leaf1, path1) ≠ (leaf2, path2)`
sharing the same index direction bits (`path1.map Prod.fst = path2.map Prod.fst`) and recomputing
the same root yield an explicit `compress2to1 p` collision. -/
theorem computeRoot_binding {p : Params12} :
    ∀ {leaf1 leaf2 : Digest4} {path1 path2 : AuthPath},
      path1.map Prod.fst = path2.map Prod.fst →
      computeRoot p leaf1 path1 = computeRoot p leaf2 path2 →
      (leaf1 ≠ leaf2 ∨ path1 ≠ path2) →
      ∃ a1 b1 a2 b2, IsCollision p a1 b1 a2 b2
  | _, _, [], [], _, hroot, hdiff => by
    unfold computeRoot at hroot
    rcases hdiff with hne | hne
    · exact absurd hroot hne
    · exact absurd rfl hne
  | _, _, [], _ :: _, hdirs, _, _ => by simp at hdirs
  | _, _, _ :: _, [], hdirs, _, _ => by simp at hdirs
  | leaf1, leaf2, (d1, s1) :: r1, (d2, s2) :: r2, hdirs, hroot, hdiff => by
    simp only [List.map_cons, List.cons.injEq] at hdirs
    obtain ⟨hd, hrDirs⟩ := hdirs
    subst hd
    change computeRoot p (stepHash p leaf1 (d1, s1)) r1 =
      computeRoot p (stepHash p leaf2 (d1, s2)) r2 at hroot
    by_cases hnext : stepHash p leaf1 (d1, s1) = stepHash p leaf2 (d1, s2)
    · by_cases hsame : leaf1 = leaf2 ∧ s1 = s2
      · obtain ⟨hl, hs⟩ := hsame
        have hrNe : r1 ≠ r2 := by
          rcases hdiff with hne | hne
          · exact absurd hl hne
          · intro hrEq; exact hne (by rw [hs, hrEq])
        exact computeRoot_binding hrDirs hroot (Or.inr hrNe)
      · cases d1 with
        | true =>
          unfold stepHash at hnext
          simp only [↓reduceIte] at hnext
          refine ⟨s1, leaf1, s2, leaf2, ?_, hnext⟩
          intro hpair
          have hs : s1 = s2 := congrArg Prod.fst hpair
          have hl : leaf1 = leaf2 := congrArg Prod.snd hpair
          exact hsame ⟨hl, hs⟩
        | false =>
          unfold stepHash at hnext
          simp only [Bool.false_eq_true, ↓reduceIte] at hnext
          refine ⟨leaf1, s1, leaf2, s2, ?_, hnext⟩
          intro hpair
          have hl : leaf1 = leaf2 := congrArg Prod.fst hpair
          have hs : s1 = s2 := congrArg Prod.snd hpair
          exact hsame ⟨hl, hs⟩
    · exact computeRoot_binding hrDirs hroot (Or.inl hnext)

/-- **Merkle leaf binding corollary**: two distinct leaves verifying at the same index against
the same Merkle root yield an explicit `compress2to1 p` collision. -/
theorem merkle_leaf_binding {p : Params12} {leaf1 leaf2 root : Digest4}
    {path1 path2 : AuthPath}
    (hdirs : path1.map Prod.fst = path2.map Prod.fst)
    (hv1 : verifyPath p leaf1 path1 root = true)
    (hv2 : verifyPath p leaf2 path2 root = true)
    (hne : leaf1 ≠ leaf2) :
    ∃ a1 b1 a2 b2, IsCollision p a1 b1 a2 b2 := by
  rw [verifyPath_eq_true_iff] at hv1 hv2
  exact computeRoot_binding hdirs (hv1.trans hv2.symm) (Or.inl hne)

/-! ## Fiat-Shamir Duplex Sponge Transcript Soundness -/

namespace FsTranscript

/-- Every lane in the Fiat-Shamir sponge state is canonical (`< Goldilocks.modulus`). -/
def Canonical (tr : FsTranscript) : Prop :=
  tr.state.Canonical

theorem canonical_init : FsTranscript.init.Canonical := by
  unfold FsTranscript.Canonical FsTranscript.init
  exact State12.canonical_zero

theorem observeDigest_canonical (p : Params12) (tr : FsTranscript) (d : Digest4) :
    (tr.observeDigest p d).Canonical := by
  unfold FsTranscript.Canonical FsTranscript.observeDigest
  exact permute_canonical p _

theorem observeBase_canonical (p : Params12) (tr : FsTranscript) (x : Goldilocks) :
    (tr.observeBase p x).Canonical := by
  unfold FsTranscript.Canonical FsTranscript.observeBase
  exact permute_canonical p _

theorem observeFp5_canonical (p : Params12) (tr : FsTranscript) (x : Fp5) :
    (tr.observeFp5 p x).Canonical := by
  unfold FsTranscript.Canonical FsTranscript.observeFp5
  exact permute_canonical p _

theorem squeezeBase_canonical {p : Params12} {tr : FsTranscript} (htr : tr.Canonical) :
    (tr.squeezeBase p).1.Canonical ∧ (tr.squeezeBase p).2.Canonical := by
  unfold FsTranscript.Canonical FsTranscript.squeezeBase
  exact ⟨htr.1, permute_canonical p tr.state⟩

theorem squeezeFp5_canonical {p : Params12} {tr : FsTranscript} (htr : tr.Canonical) :
    (tr.squeezeFp5 p).1.Canonical ∧ (tr.squeezeFp5 p).2.Canonical := by
  unfold FsTranscript.Canonical FsTranscript.squeezeFp5 Fp5.Canonical
  exact ⟨⟨htr.1, htr.2.1, htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2.1⟩, permute_canonical p tr.state⟩

theorem toSpec_init : FsTranscript.init.toSpec = FsTranscriptSpec.init := by
  unfold FsTranscript.toSpec FsTranscript.init FsTranscriptSpec.init
  rw [State12.toSpec_zero]

theorem observeDigest_toSpec (p : Params12) (tr : FsTranscript) (d : Digest4) :
    (tr.observeDigest p d).toSpec = observeDigestSpec p.toSpec tr.toSpec d.toSpec := by
  unfold FsTranscript.observeDigest FsTranscript.toSpec observeDigestSpec
  dsimp only
  rw [permute_toNat]
  congr 1
  unfold State12.toSpec Digest4.toSpec
  simp only [Goldilocks.toNat_add]

theorem observeBase_toSpec (p : Params12) (tr : FsTranscript) (x : Goldilocks) :
    (tr.observeBase p x).toSpec = observeBaseSpec p.toSpec tr.toSpec x.toNat := by
  unfold FsTranscript.observeBase FsTranscript.toSpec observeBaseSpec
  dsimp only
  rw [permute_toNat]
  congr 1
  unfold State12.toSpec
  simp only [Goldilocks.toNat_add]

theorem observeFp5_toSpec (p : Params12) (tr : FsTranscript) (x : Fp5) :
    (tr.observeFp5 p x).toSpec = observeFp5Spec p.toSpec tr.toSpec x.toTuple := by
  unfold FsTranscript.observeFp5 FsTranscript.toSpec observeFp5Spec
  dsimp only
  rw [permute_toNat]
  congr 1
  unfold State12.toSpec Fp5.toTuple
  simp only [Goldilocks.toNat_add]

theorem squeezeBase_toSpec (p : Params12) (tr : FsTranscript) :
    ((tr.squeezeBase p).1.toNat, (tr.squeezeBase p).2.toSpec) =
      squeezeBaseSpec p.toSpec tr.toSpec := by
  unfold FsTranscript.squeezeBase FsTranscript.toSpec squeezeBaseSpec
  dsimp only
  rw [permute_toNat]
  rfl

theorem squeezeFp5_toSpec (p : Params12) (tr : FsTranscript) :
    ((tr.squeezeFp5 p).1.toTuple, (tr.squeezeFp5 p).2.toSpec) =
      squeezeFp5Spec p.toSpec tr.toSpec := by
  unfold FsTranscript.squeezeFp5 FsTranscript.toSpec squeezeFp5Spec
  dsimp only
  rw [permute_toNat]
  rfl

end FsTranscript

end IxMP.Hash.Merkle
