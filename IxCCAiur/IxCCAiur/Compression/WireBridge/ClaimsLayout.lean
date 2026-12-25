import IxCCAiur.Compression.WireBridge.PcsBridge
import CryptixProofs.CertiFRI.Exec.Stark.PinnedLink
import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Nested

/-! # The layout of the pinned opening claims (`WireBridge.ClaimsLayout`)

`claimsShapeOk` (`WireBridge.PcsBridge`) checks conjuncts of `verifyClaimsFromTensor` and
`Fri.shapeOk` that read the layout of the claims `openingClaimsPinned sys P ζ z0 pins` and of the
input openings of the opening proof. The claim-side conjuncts follow from CertiFRI's shard checks:

* uniform widths (`widthsUniform_openingClaimsPinnedWith`) and the counts of points and of values
  (`size_claimPoints`, `size_claimValues_of_uniform`);
* the shape of the claims is `starkShapePinned` (`claimShape_openingClaimsPinnedWith`), given
  `shapeOk`, `sys.FixedOk` and `shardPinsOk`; its matrices are opened at one to three points, the
  first batch has one matrix per active circuit (there is one, `shapeOk`), and when every circuit
  with a fixed trace is active (`FixedActive`), the log-degrees of the matrices are exactly the
  proof's `logDegrees` (`starkShapePinned_facts`).

The conjuncts that read the opening proof against the shape (one input batch per commitment,
one row per matrix at every query) remain as the runnable `proofLayoutOk`.
`claimsShapeOk_of_layout` composes them.
-/

set_option autoImplicit false

namespace WireBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Exec.Stark

/-- **The layout of the input openings**, a runnable check of an opening proof against a claim
shape: one input batch per batch of the shape, and in each batch one row per matrix at every
query. -/
def proofLayoutOk (shape : ClaimShape) (proof : PcsProof) : Bool :=
  (proof.inputOpenings.size == shape.length)
    && (List.range shape.length).all (fun b =>
      match proof.inputOpenings[b]? with
      | some o => o.openedValues.all (·.size == (shape.getD b []).length)
      | none => false)

/-- Every circuit with a fixed trace is active in the bitmap. -/
def FixedActive {D : Type} (sys : System Goldilocks D) (active : Array Bool) : Prop :=
  ∀ ci, ci < sys.circuits.size → (sys.preprocessedIndices.getD ci none).isSome →
    active.getD ci false = true

theorem mem_traceShapes {act : List Nat} {lds : Array Nat} {w : Nat → Nat} {n : Nat}
    {m : MatrixShape} (hm : m ∈ traceShapes act lds w n) :
    ∃ ci pos, act[pos]? = some ci ∧ m = ⟨lds.getD pos 0, w ci, n⟩ := by
  unfold traceShapes at hm
  obtain ⟨⟨ci, pos⟩, hp, rfl⟩ := List.mem_map.mp hm
  exact ⟨ci, pos, List.mem_zipIdx_iff_getElem?.mp hp, rfl⟩

theorem getD_mem_toList {lds : Array Nat} {pos : Nat} (h : pos < lds.size) :
    lds.getD pos 0 ∈ lds.toList := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
  exact Array.getElem_mem_toList h

theorem mem_activeIndices {active : Array Bool} {ci : Nat} (hci : ci < active.size)
    (ha : active.getD ci false = true) : ci ∈ activeIndices active := by
  unfold activeIndices
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hci, ha⟩

/-- **The pinned claim shape.** With at least one active circuit, one log-degree per active
circuit, and every circuit with a fixed trace active, the matrices of `starkShapePinned` are
opened at some point, have log-degrees among `logDegrees`, every entry of `logDegrees` is the
log-degree of a matrix, and there is a matrix. -/
theorem starkShapePinned_facts {D : Type} {sys : System Goldilocks D} {d : Nat}
    {active : Array Bool} {lds : Array Nat} (hne : activeIndices active ≠ [])
    (hlen : lds.size = (activeIndices active).length)
    (hfa : ∀ ci, ci < sys.circuits.size → (sys.preprocessedIndices.getD ci none).isSome →
      ci ∈ activeIndices active) :
    (starkShapePinned sys d active lds).flatten ≠ [] ∧
      (∀ m ∈ (starkShapePinned sys d active lds).flatten,
        m.numPoints ≠ 0 ∧ m.logDegree ∈ lds.toList) ∧
      ∀ x ∈ lds.toList, ∃ m ∈ (starkShapePinned sys d active lds).flatten, m.logDegree = x := by
  have htr : ∀ {w : Nat → Nat} {n : Nat} {m : MatrixShape},
      m ∈ traceShapes (activeIndices active) lds w n → m.logDegree ∈ lds.toList := by
    intro w n m hm
    obtain ⟨ci, pos, hp, rfl⟩ := mem_traceShapes hm
    exact getD_mem_toList (hlen ▸ (List.getElem?_eq_some_iff.mp hp).1)
  have hfirst : ∀ m ∈ traceShapes (activeIndices active) lds
      (fun ci => (sys.circuits.getD ci default).mainWidth) 3,
      m ∈ (starkShapePinned sys d active lds).flatten := by
    intro m hm
    unfold starkShapePinned
    rw [List.flatten_append]
    exact List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_cons_self, hm⟩)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ci, hci⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨pos, hposlt, hpos⟩ := List.getElem_of_mem hci
    intro h0
    have hm := hfirst ⟨lds.getD pos 0, (sys.circuits.getD ci default).mainWidth, 3⟩ (by
      unfold traceShapes
      refine List.mem_map.mpr ⟨(ci, pos), ?_, rfl⟩
      exact List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hposlt, hpos]))
    rw [h0] at hm
    simp at hm
  · intro m hm
    unfold starkShapePinned at hm
    rw [List.flatten_append] at hm
    rcases List.mem_append.mp hm with hm | hm
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hm
      rcases hm with hm | hm | hm
      · exact ⟨by obtain ⟨_, _, _, rfl⟩ := mem_traceShapes hm; simp, htr hm⟩
      · exact ⟨by obtain ⟨_, _, _, rfl⟩ := mem_traceShapes hm; simp, htr hm⟩
      · exact ⟨by obtain ⟨_, _, _, rfl⟩ := mem_traceShapes hm; simp, htr hm⟩
    · cases hc : sys.preprocessedCommit with
      | none => rw [hc] at hm; cases hm
      | some _ =>
        rw [hc] at hm
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hm
        unfold fixedShapesPinned at hm
        obtain ⟨ci, hci, hsome⟩ := List.mem_filterMap.mp hm
        split at hsome
        · cases hsome
        · rename_i hnone
          split at hsome
          · rename_i pos hpos
            cases hsome
            refine ⟨by simp, getD_mem_toList ?_⟩
            rw [hlen]
            exact (List.idxOf?_eq_some_iff.mp hpos).1
          · rename_i hpos
            exfalso
            have hmem := hfa ci (List.mem_range.mp hci)
              (Option.isSome_iff_ne_none.mpr (by simpa using hnone))
            rw [List.idxOf?_eq_none_iff] at hpos
            exact hpos hmem
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [Array.length_toList] at hj
    have hjA : j < (activeIndices active).length := hlen ▸ hj
    refine ⟨⟨lds.getD j 0, ((sys.circuits.getD (activeIndices active)[j] default).mainWidth), 3⟩,
      hfirst _ ?_, ?_⟩
    · unfold traceShapes
      refine List.mem_map.mpr ⟨((activeIndices active)[j], j), ?_, rfl⟩
      exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hjA)
    · show lds.getD j 0 = lds.toList[j]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some,
        Array.getElem_toList]

/-- **`claimsShapeOk` from CertiFRI's shard checks.** For a shard whose proof passes `shapeOk`,
with claimed values at `z0` passing `shardPinsOk`, under `sys.FixedOk`, with every circuit with a
fixed trace active, the claims `openingClaimsPinned` pass `claimsShapeOk` when the opening proof
passes the runnable `proofLayoutOk` against their shape. -/
theorem claimsShapeOk_of_layoutWith {sys : System Goldilocks Digest} {P : Wire.ShardProof}
    {ζ z0 : GoldilocksExt3} {pins : Array (Array GoldilocksExt3)}
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : shardPinsOk sys P.active pins = true) (hfa : FixedActive sys P.active)
    (hlay : proofLayoutOk (claimShape (openingClaimsPinned sys P ζ z0 pins)) P.openingProof
      = true) :
    claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P ζ z0 pins) P.openingProof
      = true := by
  have hw := widthsUniform_openingClaimsPinnedWith sys P hsh hfixed ζ z0 pins hpins
  have hshape := claimShape_openingClaimsPinnedWith sys P hsh hfixed ζ z0 pins hpins
  have hsh' := hsh
  unfold Stark.shapeOkWith at hsh'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq] at hsh'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hasz⟩, hne⟩, hlen⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hsh'
  have hne' : activeIndices P.active ≠ [] := by simpa using hne
  have hfa' : ∀ ci, ci < sys.circuits.size → (sys.preprocessedIndices.getD ci none).isSome →
      ci ∈ activeIndices P.active := fun ci hci hs =>
    mem_activeIndices (hasz ▸ hci) (hfa ci hci hs)
  obtain ⟨hflat, hmats, hdegs⟩ := starkShapePinned_facts (d := ExtensionOps.degree
    (F := Goldilocks) (EF := GoldilocksExt3)) hne' hlen hfa'
  simp only [proofLayoutOk, Bool.and_eq_true] at hlay
  unfold claimsShapeOk
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hw, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hlay.1⟩, hlay.2⟩, ?_⟩, ?_⟩
  · rw [hshape]; simpa using hflat
  · rw [hshape, List.all_eq_true]
    intro m hm
    exact bne_iff_ne.mpr (hmats m hm).1
  · exact beq_iff_eq.mpr (size_claimPoints _ _)
  · exact beq_iff_eq.mpr (size_claimValues_of_uniform _ _ hw)
  · rw [hshape, List.all_eq_true]
    intro m hm
    exact decide_eq_true (hmats m hm).2
  · rw [hshape, List.all_eq_true]
    intro x hx
    obtain ⟨m, hm, hmx⟩ := hdegs x hx
    exact List.any_eq_true.mpr ⟨m, hm, beq_iff_eq.mpr hmx⟩

/-- `claimsShapeOk_of_layoutWith` with the shipped shape check. -/
theorem claimsShapeOk_of_layout {sys : System Goldilocks Digest} {P : Wire.ShardProof}
    {ζ z0 : GoldilocksExt3} {pins : Array (Array GoldilocksExt3)}
    (hsh : Stark.shapeOk sys P = true) (hfixed : sys.FixedOk)
    (hpins : shardPinsOk sys P.active pins = true) (hfa : FixedActive sys P.active)
    (hlay : proofLayoutOk (claimShape (openingClaimsPinned sys P ζ z0 pins)) P.openingProof
      = true) :
    claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P ζ z0 pins) P.openingProof
      = true :=
  claimsShapeOk_of_layoutWith (qlog := Stark.quotientLog) hsh hfixed hpins hfa hlay

end WireBridge
