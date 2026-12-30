import IxCCAiur.Compression.WireBridge.PcsBridge

/-! # The shape of the key's circuits from `decodeKey` and `keyOk` (`WireBridge.KeyCircuits`)

`verifyBatchBytesPinned_of_checks` takes, for every circuit of the decoded key, that its
operations read earlier nodes (`GraphEarlier`), that its lookup group size is at least `1`, and
that its constraint degree is at most `33`. `decodeKey` runs `Key.check`, which runs
`KeyCircuit.validate` on every circuit:

* `recomputeDegrees?` succeeds only if every operand is an earlier node
  (`graphEarlier_of_recomputeDegrees`);
* `validate` checks `1 ≤ lookupGroupSize` and that the quotient has at most `2 ^ logBlowup`
  chunks (`validate_facts`);
* `keyOk` runs the Aiur security floor, which bounds `logBlowup` by `4`
  (`logBlowup_le_of_keyOk`), so the chunk count is at most `16` and the degree at most `33`
  (`le_33_of_quotientDegree_le`).

`keyCircuits_of_keyOk` is the conjunction.
-/
set_option autoImplicit false
namespace WireBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- A fold that pushes one entry per node and accepts only nodes reading earlier entries sees
every node read earlier positions. -/
theorem foldlM_earlier (f : Array Nat → Node Goldilocks → Option (Array Nat))
    (hf : ∀ degs nd out, f degs nd = some out →
      out.size = degs.size + 1 ∧ NodeEarlier degs.size nd) :
    ∀ (l : List (Node Goldilocks)) (degs out : Array Nat), l.foldlM f degs = some out →
      ∀ i (h : i < l.length), NodeEarlier (degs.size + i) l[i]
  | [], _, _, _, i, h => by simp at h
  | nd :: l, degs, out, h, i, hi => by
    rw [List.foldlM_cons] at h
    cases hd : f degs nd with
    | none => simp [hd] at h
    | some d =>
      rw [hd, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨hs, he⟩ := hf degs nd d hd
      cases i with
      | zero => simpa using he
      | succ i =>
        have := foldlM_earlier f hf l d out h i (by simpa using hi)
        rw [hs] at this
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- `recomputeDegrees?` succeeds only on graphs whose operations read earlier nodes. -/
theorem graphEarlier_of_recomputeDegrees {nodes : Array (Node Goldilocks)} {degs : Array Nat}
    (h : recomputeDegrees? nodes = some degs) : GraphEarlier nodes := by
  unfold recomputeDegrees? at h
  rw [← Array.foldlM_toList] at h
  intro i hi
  have := foldlM_earlier _ ?_ nodes.toList #[] degs h i (by simpa using hi)
  · simpa using this
  · intro degs nd out hs
    clear h hi
    have lt : ∀ {a x : Nat}, degs[a]? = some x → a < degs.size := fun h =>
      (Array.getElem?_eq_some_iff.mp h).1
    cases nd with
    | add a b | sub a b =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.some.injEq] at hs
      obtain ⟨_, ha, _, hb, rfl⟩ := hs
      exact ⟨Array.size_push .., lt ha, lt hb⟩
    | mul a b =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hs
      obtain ⟨_, ha, _, hb, hs⟩ := hs
      split at hs
      · cases hs; exact ⟨Array.size_push .., lt ha, lt hb⟩
      · cases hs
    | neg a =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨_, ha, rfl⟩ := hs
      exact ⟨Array.size_push .., lt ha⟩
    | _ =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hs
      subst hs
      exact ⟨Array.size_push .., trivial⟩

/-- What `KeyCircuit.validate` checks of the graph, the lookup group size and the quotient. -/
theorem validate_facts {lb : Nat} {c : KeyCircuit} {u : Nat} (h : c.validate lb = some u) :
    (∃ degs, recomputeDegrees? c.graph.nodes = some degs) ∧ 1 ≤ c.lookupGroupSize ∧
      c.quotientDegree ≤ 2 ^ lb := by
  refine ⟨?_, ?_, ?_⟩
  · cases hr : recomputeDegrees? c.graph.nodes with
    | none => simp [KeyCircuit.validate, hr] at h
    | some d => exact ⟨d, rfl⟩
  · by_contra hc
    simp [KeyCircuit.validate, hc] at h
  · by_contra hc
    simp [KeyCircuit.validate, hc] at h

theorem list_mapM_some {α β : Type} {f : α → Option β} :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | a :: l, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some y =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some ys' =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨y, ha⟩
        · exact list_mapM_some l ys' hl x hx

theorem mem_of_mapM_some {α β : Type} {f : α → Option β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = some ys) : ∀ x ∈ xs.toList, ∃ y, f x = some y := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hl : xs.toList.mapM f with
  | none => simp [hl] at h
  | some l => exact list_mapM_some _ l hl

theorem keyCircuits_of_check {k : Key} (hc : k.check = true) (hlb : k.params.logBlowup ≤ 4) :
    ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33 := by
  unfold Key.check at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨-, hm⟩ := hc
  intro kc hkc
  cases hv : k.circuits.mapM (KeyCircuit.validate k.params.logBlowup) with
  | none => rw [hv] at hm; cases hm
  | some us =>
    obtain ⟨u, hu⟩ := mem_of_mapM_some hv kc hkc
    obtain ⟨⟨degs, hd⟩, hg, hq⟩ := validate_facts hu
    refine ⟨graphEarlier_of_recomputeDegrees hd, hg, le_33_of_quotientDegree_le ?_⟩
    have : 2 ^ k.params.logBlowup ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hlb
    exact hq.trans (this.trans (by decide))

theorem logBlowup_le_of_keyOk {k : Key} (h : Ix.Cert.MultiStark.Pinned.keyOk k = true) :
    k.params.logBlowup ≤ 4 := by
  obtain ⟨-, hf, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks h
  unfold Ix.Cert.MultiStark.Pinned.keyFloorOk Aiur.meetsSecurityFloor at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  exact hf.1.1.1.1.1.1.1.1.2

/-- **The shape of the circuits of a decoded key passing `keyOk`.** -/
theorem keyCircuits_of_keyOk {kb : ByteArray} {k : Key} (hk : decodeKey kb = some k)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true) :
    ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33 :=
  keyCircuits_of_check (decodeKey_check hk) (logBlowup_le_of_keyOk hkey)
end WireBridge
