import Ix.Cert.ProgramBridge.DynMemsegSoundRow

set_option autoImplicit false

/-! # Sharded Multi-Row Witness Checker for `zeroVars` Non-Membership (Tier C)

Extends `DynMemsegSoundRow` in two ways needed by large Tier C circuits:
1. **Multiple sparse witness rows in one pass + non-product zero witness:** positive columns of a
   single channel tag may be mutually disjoint (`s₁ * s₂ = 0`), so no single satisfying row can
   make all of them nonzero at once, and high-degree AIR zeros (e.g. `add`/`sub` of products) are
   not `collectMulFactorsExt` products. `mulFactorsWExt` distinguishes witnessed product
   factorizations (`.ok`), witnessed non-product roots (`.notProd`), and missing node witnesses
   (`.unknown`), and `checkMultiRowZeroW` runs it once per zero node across all rows in `rows`.
2. **`SegTree Nat` sharding over `zeros`:** `MultiRowsOk` splits `zeros` into independent leaves
   combined in `O(1)` by `multiRowsOk_node`, keeping every kernel `decide +kernel` obligation small.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge.KeyStructuralCert

/-- Three-valued result of reading `collectMulFactorsExt` from `(nw, aw)`:
- `.ok tc fs`: witnessed factorization `some (tc, fs)`
- `.notProd`: witnessed non-product (`collectMulFactorsExt` returns `none`)
- `.unknown`: insufficient witness / fuel (fail closed) -/
inductive MulFactorRes where
  | ok (tc : Nat) (fs : Array AdmissionSpec.Affine)
  | notProd
  | unknown

/-- Witness-backed `collectMulFactorsExt.go` distinguishing non-product nodes from missing witnesses. -/
def mulFactorsWExt (nw : Radix16 AdmissionSpec.NodeView)
    (aw : Radix16 (Option AdmissionSpec.Affine)) (n : Nat) (id tc : Nat)
    (acc : Array AdmissionSpec.Affine) : Nat → MulFactorRes
  | 0 => .unknown
  | fuel + 1 =>
    if id < n then
      match aw.getD id none with
      | some a => .ok tc (acc.push a)
      | none =>
        match nw.get id with
        | none => .unknown
        | some .isTransition => .ok (tc + 1) acc
        | some (.neg x) => if x < id then mulFactorsWExt nw aw n x tc acc fuel else .notProd
        | some (.mul x y) =>
          if x < id ∧ y < id then
            match mulFactorsWExt nw aw n x tc acc fuel with
            | .ok tc1 acc1 => mulFactorsWExt nw aw n y tc1 acc1 fuel
            | .notProd => .notProd
            | .unknown => .unknown
          else .notProd
        | some _ => .notProd
    else .unknown

private theorem mulFactorsWExt_sound (nw : Radix16 AdmissionSpec.NodeView)
    (aw : Radix16 (Option AdmissionSpec.Affine)) (nodes : Array AdmissionSpec.NodeView)
    (affs : Array (Option AdmissionSpec.Affine)) (n : Nat)
    (haffs : ∀ j < n, affs[j]?.join = aw.getD j none)
    (hnodes : ∀ j < n, ∀ v, nw.get j = some v → nodes[j]? = some v) :
    ∀ (fuel id tc : Nat) (acc : Array AdmissionSpec.Affine),
      (∀ tc' fs, mulFactorsWExt nw aw n id tc acc fuel = .ok tc' fs →
        AdmissionSpec.collectMulFactorsExt.go nodes affs id tc acc fuel = some (tc', fs)) ∧
      (mulFactorsWExt nw aw n id tc acc fuel = .notProd →
        AdmissionSpec.collectMulFactorsExt.go nodes affs id tc acc fuel = none)
  | 0, _, _, _ => ⟨fun _ _ h => by simp [mulFactorsWExt] at h, fun h => by simp [mulFactorsWExt] at h⟩
  | fuel + 1, id, tc, acc => by
    constructor
    · intro tc' fs hok
      unfold mulFactorsWExt at hok
      by_cases hid : id < n
      · simp only [hid, ↓reduceIte] at hok
        unfold AdmissionSpec.collectMulFactorsExt.go
        have hj := haffs id hid
        cases haw : aw.getD id none with
        | some a =>
          rw [haw] at hok hj
          have ha : affs[id]? = some (some a) := by
            cases hx : affs[id]? with
            | none => rw [hx] at hj; cases hj
            | some o => rw [hx] at hj; cases o <;> simp_all
          rw [ha]; cases hok; rfl
        | none =>
          rw [haw] at hok hj
          have hx' : affs[id]? = none ∨ affs[id]? = some none := by
            cases hx : affs[id]? with
            | none => exact Or.inl rfl
            | some o =>
              cases o with
              | none => exact Or.inr rfl
              | some a => rw [hx] at hj; cases hj
          cases hnw : nw.get id with
          | none => rw [hnw] at hok; cases hok
          | some v =>
            rw [hnw] at hok
            have hn := hnodes id hid v hnw
            cases v with
            | isTransition =>
              cases hok
              rcases hx' with hx | hx <;> simp only [hx, hn]
            | neg x =>
              by_cases hxl : x < id
              · simp only [hxl, ↓reduceIte] at hok
                have ih := (mulFactorsWExt_sound nw aw nodes affs n haffs hnodes fuel x tc acc).1 tc' fs hok
                rcases hx' with hx | hx <;> simp only [hx, hn, hxl, ↓reduceIte] <;> exact ih
              · simp only [hxl, ↓reduceIte] at hok; cases hok
            | mul x y =>
              by_cases hxy : x < id ∧ y < id
              · simp only [hxy, and_self, ↓reduceIte] at hok
                cases hm : mulFactorsWExt nw aw n x tc acc fuel with
                | ok tc1 acc1 =>
                  rw [hm] at hok
                  have ih1 := (mulFactorsWExt_sound nw aw nodes affs n haffs hnodes fuel x tc acc).1 tc1 acc1 hm
                  have ih2 := (mulFactorsWExt_sound nw aw nodes affs n haffs hnodes fuel y tc1 acc1).1 tc' fs hok
                  rcases hx' with hx | hx <;>
                    simp only [hx, hn, hxy.1, hxy.2, decide_true, Bool.and_self, ↓reduceIte, ih1] <;>
                    exact ih2
                | notProd => rw [hm] at hok; cases hok
                | unknown => rw [hm] at hok; cases hok
              · simp only [hxy, ↓reduceIte] at hok; cases hok
            | const _ | var _ | publicInput _ | isFirstRow | isLastRow | add _ _ | sub _ _ =>
              cases hok
      · simp only [hid, ↓reduceIte] at hok; cases hok
    · intro h
      unfold mulFactorsWExt at h
      by_cases hid : id < n
      · simp only [hid, ↓reduceIte] at h
        unfold AdmissionSpec.collectMulFactorsExt.go
        have hj := haffs id hid
        cases haw : aw.getD id none with
        | some a => rw [haw] at h; cases h
        | none =>
          rw [haw] at h hj
          have hx' : affs[id]? = none ∨ affs[id]? = some none := by
            cases hx : affs[id]? with
            | none => exact Or.inl rfl
            | some o =>
              cases o with
              | none => exact Or.inr rfl
              | some a => rw [hx] at hj; cases hj
          cases hnw : nw.get id with
          | none => rw [hnw] at h; cases h
          | some v =>
            rw [hnw] at h
            have hn := hnodes id hid v hnw
            cases v with
            | isTransition => cases h
            | neg x =>
              by_cases hxl : x < id
              · simp only [hxl, ↓reduceIte] at h
                have ih := (mulFactorsWExt_sound nw aw nodes affs n haffs hnodes fuel x tc acc).2 h
                rcases hx' with hx | hx <;> simp only [hx, hn, hxl, ↓reduceIte] <;> exact ih
              · rcases hx' with hx | hx <;> simp only [hx, hn, hxl, ↓reduceIte]
            | mul x y =>
              by_cases hxy : x < id ∧ y < id
              · simp only [hxy, and_self, ↓reduceIte] at h
                cases hm : mulFactorsWExt nw aw n x tc acc fuel with
                | ok tc1 acc1 =>
                  rw [hm] at h
                  have ih1 := (mulFactorsWExt_sound nw aw nodes affs n haffs hnodes fuel x tc acc).1 tc1 acc1 hm
                  have ih2 := (mulFactorsWExt_sound nw aw nodes affs n haffs hnodes fuel y tc1 acc1).2 h
                  rcases hx' with hx | hx <;>
                    simp only [hx, hn, hxy.1, hxy.2, decide_true, Bool.and_self, ↓reduceIte, ih1] <;>
                    exact ih2
                | notProd =>
                  have ih1 := (mulFactorsWExt_sound nw aw nodes affs n haffs hnodes fuel x tc acc).2 hm
                  rcases hx' with hx | hx <;>
                    simp only [hx, hn, hxy.1, hxy.2, decide_true, Bool.and_self, ↓reduceIte, ih1]
                | unknown => rw [hm] at h; cases h
              · have hxyb : (decide (x < id) && decide (y < id)) = false := by
                  by_cases hx1 : x < id
                  · have hy1 : ¬ (y < id) := fun hy => hxy ⟨hx1, hy⟩
                    simp [hx1, hy1]
                  · simp [hx1]
                rcases hx' with hx | hx <;> simp only [hx, hn, hxyb, Bool.false_eq_true, ↓reduceIte]
            | const _ | var _ | publicInput _ | isFirstRow | isLastRow | add _ _ | sub _ _ =>
              rcases hx' with hx | hx <;> simp only [hx, hn]
      · simp only [hid, ↓reduceIte] at h; cases h

/-- Per-zero multi-row check: `mulFactorsWExt` succeeds once and either the zero is not a
transition-free current-row product (including witnessed non-product roots) or its factor product
vanishes on every witness row. -/
def checkMultiRowZeroW (nw : Radix16 AdmissionSpec.NodeView)
    (aw : Radix16 (Option AdmissionSpec.Affine)) (n : Nat) (rows : List (List (Nat × Nat)))
    (z : Nat) : Bool :=
  match mulFactorsWExt nw aw n z 0 #[] (n + 1) with
  | .ok tc fs =>
    tc != 0 || !fs.all AdmissionSpec.Affine.isCurOnly ||
      rows.all (fun row => prodEval (rowOf row) fs.toList % AdmissionSpec.GOLDILOCKS_P_NAT == 0)
  | .notProd => true
  | .unknown => false

/-- Sharded multi-row check over a `SegTree Nat` of circuit zero indices. -/
def checkMultiRowsTree (nw : Radix16 AdmissionSpec.NodeView)
    (aw : Radix16 (Option AdmissionSpec.Affine)) (n : Nat) (rows : List (List (Nat × Nat))) :
    SegTree Nat → Bool
  | .leaf zs => zs.all (checkMultiRowZeroW nw aw n rows)
  | .node l r => checkMultiRowsTree nw aw n rows l && checkMultiRowsTree nw aw n rows r

/-- Compositional per-slice predicate for `checkMultiRowsTree`. -/
def MultiRowsOk (nw : Radix16 AdmissionSpec.NodeView)
    (aw : Radix16 (Option AdmissionSpec.Affine)) (n : Nat) (rows : List (List (Nat × Nat)))
    (zsT : SegTree Nat) : Prop :=
  checkMultiRowsTree nw aw n rows zsT = true

/-- `O(1)` composition rule combining two independently proved `MultiRowsOk` subtrees. -/
theorem multiRowsOk_node {nw : Radix16 AdmissionSpec.NodeView}
    {aw : Radix16 (Option AdmissionSpec.Affine)} {n : Nat} {rows : List (List (Nat × Nat))}
    {l r : SegTree Nat}
    (hl : MultiRowsOk nw aw n rows l) (hr : MultiRowsOk nw aw n rows r) :
    MultiRowsOk nw aw n rows (.node l r) := by
  simp only [MultiRowsOk, checkMultiRowsTree, Bool.and_eq_true]
  exact ⟨hl, hr⟩

private theorem checkMultiRowsTree_flatten (nw : Radix16 AdmissionSpec.NodeView)
    (aw : Radix16 (Option AdmissionSpec.Affine)) (n : Nat) (rows : List (List (Nat × Nat))) :
    ∀ t : SegTree Nat,
      checkMultiRowsTree nw aw n rows t = true →
      ∀ z ∈ t.flatten, checkMultiRowZeroW nw aw n rows z = true
  | .leaf zs, h, z, hz => List.all_eq_true.mp h z hz
  | .node l r, h, z, hz => by
    simp only [checkMultiRowsTree, Bool.and_eq_true] at h
    simp only [SegTree.flatten, List.mem_append] at hz
    rcases hz with hl | hr
    · exact checkMultiRowsTree_flatten nw aw n rows l h.1 z hl
    · exact checkMultiRowsTree_flatten nw aw n rows r h.2 z hr

/-- Every row in a checked `MultiRowsOk` tree satisfies `RowSatZeros`. -/
theorem rowSatZeros_of_multiRowsOk {nodes : Array AdmissionSpec.NodeView}
    {affs : Array (Option AdmissionSpec.Affine)} {zeros : Array Nat}
    {nw : Radix16 AdmissionSpec.NodeView} {aw : Radix16 (Option AdmissionSpec.Affine)} {n : Nat}
    {zerosT : SegTree Nat}
    (hn : nodes.size = n) (haffs : ∀ j < n, affs[j]?.join = aw.getD j none)
    (hnodes : ∀ j < n, ∀ v, nw.get j = some v → nodes[j]? = some v)
    (hZeros : zeros.toList = zerosT.flatten)
    {rows : List (List (Nat × Nat))} (hRows : MultiRowsOk nw aw n rows zerosT)
    {row : List (Nat × Nat)} (hmem : row ∈ rows) :
    RowSatZeros nodes zeros affs (rowOf row) := by
  intro z hz fs hcm hcur
  rw [hZeros] at hz
  have hz' := checkMultiRowsTree_flatten nw aw n rows zerosT hRows z hz
  unfold checkMultiRowZeroW at hz'
  cases hmf : mulFactorsWExt nw aw n z 0 #[] (n + 1) with
  | ok tc fs' =>
    rw [hmf] at hz'
    have hgo := (mulFactorsWExt_sound nw aw nodes affs n haffs hnodes (n + 1) z 0 #[]).1 tc fs' hmf
    have hcm' : AdmissionSpec.collectMulFactorsExt nodes z affs = some (tc, fs') := by
      unfold AdmissionSpec.collectMulFactorsExt
      rw [hn]
      exact hgo
    rw [hcm] at hcm'
    cases hcm'
    simp only [bne_self_eq_false, hcur, Bool.not_true, Bool.false_or] at hz'
    simpa [beq_iff_eq] using List.all_eq_true.mp hz' row hmem
  | notProd =>
    have hgo := (mulFactorsWExt_sound nw aw nodes affs n haffs hnodes (n + 1) z 0 #[]).2 hmf
    have hcm' : AdmissionSpec.collectMulFactorsExt nodes z affs = none := by
      unfold AdmissionSpec.collectMulFactorsExt
      rw [hn]
      exact hgo
    rw [hcm] at hcm'
    cases hcm'
  | unknown =>
    rw [hmf] at hz'
    cases hz'

/-- **Multi-row `zeroVars` non-membership:** any column made nonzero by any witness row in a
checked `MultiRowsOk` tree survives `BoolAnalysis.build`'s `zeroVars` (and `dropZeroVars`). -/
theorem zeroVars_contains_false_of_multiRowsOk {c : KeyCircuit}
    {aw : Radix16 (Option AdmissionSpec.Affine)} {nw : Radix16 AdmissionSpec.NodeView}
    {nodesT : SegTree (Node Goldilocks)} {zerosT : SegTree Nat}
    (hNodes : c.graph.nodes.toList = nodesT.flatten) (hCap : nodesT.length ≤ 2 ^ STR_TRIE_DEPTH)
    (hAffWit : AffWitOk aw 0 nodesT) (hNW : NodesSparseOk nw 0 nodesT)
    (hZeros : c.graph.zeros.toList = zerosT.flatten)
    (rows : List (List (Nat × Nat)))
    (hRows : MultiRowsOk nw aw c.graph.nodes.size rows zerosT)
    {row : List (Nat × Nat)} (hmem : row ∈ rows)
    {col : Nat} (hcol : rowOf row col % AdmissionSpec.GOLDILOCKS_P_NAT ≠ 0) :
    (AdmissionSpec.BoolAnalysis.build (Pinned.KeyCircuit.toAdmissionView c).nodes
      (Pinned.KeyCircuit.toAdmissionView c).zeros
      (AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)).zeroVars.contains
        col = false :=
  zeroVars_contains_false_of_row
    (rowSatZeros_of_multiRowsOk (by simp [Pinned.KeyCircuit.toAdmissionView])
      (computeAffines_join_of_affWit hNodes hCap hAffWit) (nodesSparse_view hNodes hNW)
      hZeros hRows hmem) hcol

/-! ## Axiom Fences -/

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.rowSatZeros_of_multiRowsOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rowSatZeros_of_multiRowsOk

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.zeroVars_contains_false_of_multiRowsOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroVars_contains_false_of_multiRowsOk

end Ix.Cert.ProgramBridge.DynamicMemsegCert
