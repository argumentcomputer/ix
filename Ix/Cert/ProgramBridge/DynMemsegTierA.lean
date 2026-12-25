import Ix.Cert.ProgramBridge.DynMemsegFacts
import Ix.Cert.ProgramBridge.DynMemsegDerived
import Ix.Cert.ProgramBridge.DynMemsegVarAnc
import Ix.Cert.ProgramBridge.DynMemsegDisj
import Ix.Cert.ProgramBridge.DynMemsegWitA
import Ix.Cert.ProgramBridge.DynMemsegClique

set_option autoImplicit false

/-! # Tier A: Dynamic-Channel `MEMSEG` Certificates for Sum-Bounded Lookups

Composes the layers:
* `build_decomp` names the loop results of `BoolAnalysis.build`;
* `base_facts` records every two-factor zero row at the fixpoint input;
* `buildInnerFixpoint_reach_empty` carries `BSInv`/`BSMono` across the fixpoint;
* `loop6_contains` turns a boolean `mainCur col` into `varBool.contains col`;
* `nonnegBoolAffBound_sum` bounds a sum-bounded pure-positive tag below `MEMSEG`;
* `circuitHasForbiddenMemsegBody_false` / `keyCircuitHasForbiddenMemseg_false_of_body` close the
  admission predicate.

`keyCircuitHasForbiddenMemseg_false_of_dynSumWit` is the per-circuit certificate: a kernel-checked
affine witness, a sparse node witness, and per-term zero-row indices. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge.KeyStructuralCert
open AdmissionSpec
open AdmissionSpec.BoolAnalysis

/-- A column made boolean by a two-factor zero row is in `varBool` of the built analysis. -/
theorem build_varBool_of_colBool (view : CircuitView) (affs : Array (Option Affine)) (col : Nat)
    (h : ColBoolByZero view affs col) :
    (BoolAnalysis.build view.nodes view.zeros affs).varBool.contains col = true := by
  obtain ⟨z, hz, fs, hc, hall, hsz, hm⟩ := h
  refine build_decomp view.nodes view.zeros affs (fun ba => ba.varBool.contains col = true) ?_
  intro s1 rz bp bl zf out d1 d2 d3 tagEqs vb vl1 le2 leVec va mb gv vps hs1 hrz hout _ _ _ _ hvb _ _ _
  subst hs1 hrz hout
  obtain ⟨hiB, hzB⟩ := base_facts view.nodes affs view.zeros _ bsInv_s1
  obtain ⟨hiF, hmF⟩ := buildInnerFixpoint_reach_empty none bp bl zf _ _ 128 true 0 0 _ hiB
  have hb := ((hzB z hz 0 fs hc rfl hall hsz).2.2 _ hm).mono hmF
  dsimp only
  rw [hvb]
  exact loop6_contains _ hiF col hb

/-- `LkSum` (semantic, on `computeAffines`) implies the body obligation `LkOK` on `build`. -/
theorem lkOK_of_lkSum (view : CircuitView) (affs : Array (Option Affine)) (lk : LookupView)
    (h : LkSum view affs lk) : LkOK view affs (BoolAnalysis.build view.nodes view.zeros affs) lk := by
  rcases h with h | h | ⟨hne, hlt, ca, hca, hnc, hterms, hsum⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨hne, hlt, ca, hca, hnc, ?_⟩)
    refine nonnegBoolAffBound_sum _ ca (fun t ht => ?_) hsum
    obtain ⟨h1, h2, h3, h4⟩ := hterms t ht
    exact ⟨h1, build_varBool_of_colBool view affs _ h4, h2, h3⟩

/-- **Per-circuit Tier A certificate (sum-bounded dynamic channels).** -/
theorem keyCircuitHasForbiddenMemseg_false_of_dynSumWit {c : KeyCircuit}
    {aw : Radix16 (Option Affine)} {nw : Radix16 NodeView}
    {nodesT : SegTree (Node Goldilocks)}
    (hNodes : c.graph.nodes.toList = nodesT.flatten)
    (hCap : nodesT.length ≤ 2 ^ STR_TRIE_DEPTH)
    (hAffWit : AffWitOk aw 0 nodesT) (hNW : NodesSparseOk nw 0 nodesT)
    (ws : List (List Nat))
    (hchk : checkDynLksW nw aw c.graph.nodes.size c.graph.zeros c.graph.lookups.toList ws = true) :
    Pinned.keyCircuitHasForbiddenMemseg c = false := by
  have hsound := dynLksW_sound hNodes hCap hAffWit hNW ws hchk
  exact keyCircuitHasForbiddenMemseg_false_of_body _ rfl
    (circuitHasForbiddenMemsegBody_false _ _ fun lk hlk => lkOK_of_lkSum _ _ lk (hsound lk hlk))

/--
info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.keyCircuitHasForbiddenMemseg_false_of_dynSumWit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms keyCircuitHasForbiddenMemseg_false_of_dynSumWit

/-! ## Outlier-bounded lookups -/

private theorem mainCur_inj {u w : Nat} (h : Affine.mainCur u = Affine.mainCur w) : u = w := by
  have := congrArg (fun a : Affine => a.terms[0]!.1) h
  simp [Affine.mainCur] at this
  omega

/-- A disjointness-table zero row makes its selector column disjoint from every other column
of its second factor, in both directions, in the built analysis. -/
theorem build_disjEntry (view : CircuitView) (affs : Array (Option Affine)) {u : Nat}
    {isExcl : Bool} {qcols : List Nat} (hE : DisjEntrySem view affs u isExcl qcols)
    {w : Nat} (hw : w ∈ qcols) (hwu : w ≠ u) :
    (BoolAnalysis.build view.nodes view.zeros affs).varsDisjoint u w = true ∧
      (BoolAnalysis.build view.nodes view.zeros affs).varsDisjoint w u = true := by
  obtain ⟨hbu, z, hz, fs, hc, hall, hsz, i, hi2, hsel, hex, hdir⟩ := hE
  refine build_decomp view.nodes view.zeros affs
    (fun ba => ba.varsDisjoint u w = true ∧ ba.varsDisjoint w u = true) ?_
  intro s1 rz bp bl zf out d1 d2 d3 tagEqs vb vl1 le2 leVec va mb gv vps hs1 hrz hout hd1 hd2 htg
    hd3 hvb _ _ hva
  subst hs1 hrz hout
  obtain ⟨hiB, hzB⟩ := base_facts view.nodes affs view.zeros _ bsInv_s1
  obtain ⟨hiF, hmF⟩ := buildInnerFixpoint_reach_empty none bp bl zf _ _ 128 true 0 0 _ hiB
  generalize hst : (buildInnerFixpoint none bp bl zf _ _ 128 true 0 0 _ rawMapEmpty rawMapEmpty) = out
    at hiF hmF hd1 hd2 htg hd3 hvb hva ⊢
  -- boolean facts in the post-fixpoint state
  have hbool : ∀ col, ColBoolByZero view affs col → StHasBool out.1 (Affine.mainCur col) := by
    intro col hcb
    obtain ⟨z', hz', fs', hc', hall', hsz', hm'⟩ := hcb
    exact ((hzB z' hz' 0 fs' hc' rfl hall' hsz').2.2 _ hm').mono hmF
  -- the product pair `(fs[i], fs[1 - i])`
  have hpair : StHasPair out.1 fs[i]! fs[1 - i]! := by
    obtain ⟨hp01, hp10, -⟩ := hzB z hz 0 fs hc rfl hall hsz
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hp01.mono hmF
    · exact hp10.mono hmF
  obtain ⟨pi, qi, hpi, hqi, hmem⟩ := hpair
  rw [hsel] at hpi
  obtain ⟨hpiLt, hpiA⟩ := hiF.intern_sound _ _ hpi
  obtain ⟨qiLt, hqiA⟩ := hiF.intern_sound _ _ hqi
  obtain ⟨uid, huid, hub⟩ := hbool u hbu
  rw [hpi] at huid
  cases huid
  have hpa : boolIdOf out.1 pi = some pi := by unfold boolIdOf; simp [hub]
  -- every column of the second factor gets an adjacency with `pi`
  have hadj : ∀ wid, out.1.internMap[Affine.mainCur w]? = some wid →
      out.1.isBool[wid]! = true → AdjHas d3 pi wid ∧ AdjHas d3 wid pi := by
    intro wid hwid hwb
    have hne : wid ≠ pi := by
      intro h
      subst h
      have h1 := (hiF.intern_sound _ _ hwid).2
      rw [hpiA] at h1
      exact hwu (mainCur_inj h1).symm
    have hd2' : AdjHas d2 pi wid ∧ AdjHas d2 wid pi := by
      cases isExcl with
      | true =>
        obtain ⟨hqc, hq2, hfc, hterms, hq⟩ := hex rfl
        rw [← hqiA] at hqc hq2 hfc hterms hq
        have hterms' : ∀ t ∈ out.1.affs[qi]!.terms.toList, t.1 % 2 = 0 ∧
            t.2 = out.1.affs[qi]!.terms[0]!.2 ∧
            ∃ bid, out.1.internMap[Affine.mainCur (t.1 / 2)]? = some bid ∧ out.1.isBool[bid]! = true := by
          intro t ht
          obtain ⟨h1, h2, h3⟩ := hterms t ht
          exact ⟨h1, h2, hbool _ h3⟩
        rw [hq] at hw
        obtain ⟨t, ht, htw⟩ := List.mem_map.mp hw
        have := disjAdj_d2_exclusive_zero out.1 hiF hmem (by rw [hpiA]; rfl) hqc hq2 hpa hfc hterms'
          t ht wid (by rw [htw]; exact hwid) hne
        rw [← hd1, ← hd2] at this
        exact this
      | false =>
        obtain ⟨v, hqv, hq, hbv⟩ := hdir rfl
        rw [hqv] at hw
        simp only [List.mem_singleton] at hw
        subst hw
        rw [hq] at hqi
        rw [hqi] at hwid
        cases hwid
        have hqa : boolIdOf out.1 qi = some qi := by unfold boolIdOf; simp [hwb]
        have h1 := disjAdj_d1_direct_pair out.1 hiF hmem (by rw [hpiA]; rfl)
          (by rw [hqiA, hq]; rfl) (by rw [hpiA]; rfl) (by rw [hqiA, hq]; rfl) hpa hqa
        have h2a := disjAdj_d2_mono out.1 hiF h1.1
        have h2b := disjAdj_d2_mono out.1 hiF h1.2
        rw [← hd1, ← hd2] at h2a h2b
        exact ⟨h2a, h2b⟩
    rw [hd2, hd1] at hd2'
    have h3a := disjAdj_d3_mono out.1 tagEqs hiF hd2'.1
    have h3b := disjAdj_d3_mono out.1 tagEqs hiF hd2'.2
    rw [← hd1, ← hd2, ← hd3] at h3a h3b
    exact ⟨h3a, h3b⟩
  -- `w` is boolean: it is a column of the second factor
  have hbw : ColBoolByZero view affs w := by
    cases isExcl with
    | true =>
      obtain ⟨-, -, -, hterms, hq⟩ := hex rfl
      rw [hq] at hw
      obtain ⟨t, ht, htw⟩ := List.mem_map.mp hw
      rw [← htw]
      exact (hterms t ht).2.2
    | false =>
      obtain ⟨v, hqv, -, hbv⟩ := hdir rfl
      rw [hqv] at hw
      simp only [List.mem_singleton] at hw
      rw [hw]; exact hbv
  obtain ⟨wid, hwid, hwb⟩ := hbool w hbw
  obtain ⟨hA1, hA2⟩ := hadj wid hwid hwb
  have hwidLt := (hiF.intern_sound _ _ hwid).1
  -- ancestors
  have hvbWF : vb.1.WF := by rw [hvb]; exact loop6_wf out.1
  have hvu : vb.1.contains u = true := by rw [hvb]; exact loop6_contains out.1 hiF u ⟨pi, hpi, hub⟩
  have hvw : vb.1.contains w = true := by rw [hvb]; exact loop6_contains out.1 hiF w ⟨wid, hwid, hwb⟩
  obtain ⟨au, hau, hpiu⟩ := loop10_varAnc out.1 leVec vb.1 hvbWF vl1 u pi hvu hpi
  obtain ⟨aw, haw, hwidw⟩ := loop10_varAnc out.1 leVec vb.1 hvbWF vl1 w wid hvw hwid
  rw [← hva] at hau haw
  rw [hd3, hd2, hd1] at hA1 hA2
  have hs1 := disjAdj_d3_sortedContains out.1 tagEqs hiF hA1 hpiLt
  have hs2 := disjAdj_d3_sortedContains out.1 tagEqs hiF hA2 hwidLt
  rw [← hd1, ← hd2, ← hd3] at hs1 hs2
  refine ⟨?_, ?_⟩
  · exact varsDisjoint_of_adj _ (Ne.symm hwu) hau haw hpiu hwidw hs1
  · exact varsDisjoint_of_adj _ hwu haw hau hwidw hpiu hs2

/-- `PairDisj` gives `varsDisjoint` in both directions in the built analysis. -/
theorem build_pairDisj (view : CircuitView) (affs : Array (Option Affine)) {a b : Nat}
    (h : PairDisj view affs a b) :
    (BoolAnalysis.build view.nodes view.zeros affs).varsDisjoint a b = true ∧
      (BoolAnalysis.build view.nodes view.zeros affs).varsDisjoint b a = true := by
  obtain ⟨hab, u, isExcl, qcols, hE, (⟨rfl, hb⟩ | ⟨rfl, ha⟩)⟩ := h
  · exact build_disjEntry view affs hE hb (Ne.symm hab)
  · exact (build_disjEntry view affs hE ha hab).symm

/-- `LkOut` (semantic) implies `LkOK` on `build`. -/
theorem lkOK_of_lkOut (view : CircuitView) (affs : Array (Option Affine)) (lk : LookupView)
    (h : LkOut view affs lk) : LkOK view affs (BoolAnalysis.build view.nodes view.zeros affs) lk := by
  obtain ⟨hne, hlt, ca, hca, hnc, hterms, B, M, hM, h64, hmax, hlt16, hpw⟩ := h
  refine Or.inr (Or.inr ⟨hne, hlt, ca, hca, hnc, ?_⟩)
  refine nonnegBoolAffBound_outlier _ ca B M (fun t ht => ?_) hM ?_ h64 hmax hlt16
  · obtain ⟨h1, h2, h3, h4⟩ := hterms t ht
    exact ⟨h1, build_varBool_of_colBool view affs _ h4, h2, h3⟩
  · refine hpw.imp fun hxy => ?_
    rcases hxy with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (build_pairDisj view affs h))

/-- **Per-circuit Tier A certificate (sum- or outlier-bounded dynamic channels).** -/
theorem keyCircuitHasForbiddenMemseg_false_of_dynWit {c : KeyCircuit}
    {aw : Radix16 (Option Affine)} {nw : Radix16 NodeView}
    {nodesT : SegTree (Node Goldilocks)}
    (hNodes : c.graph.nodes.toList = nodesT.flatten)
    (hCap : nodesT.length ≤ 2 ^ STR_TRIE_DEPTH)
    (hAffWit : AffWitOk aw 0 nodesT) (hNW : NodesSparseOk nw 0 nodesT)
    (bt : List (Nat × Nat)) (tab : List DisjEntry)
    (ws : List (Option (List Nat × Nat × List (List Nat))))
    (hchk : checkDynAW nw aw c.graph.nodes.size c.graph.zeros c.graph.lookups.toList bt tab ws = true) :
    Pinned.keyCircuitHasForbiddenMemseg c = false := by
  have hsound := dynAW_sound hNodes hCap hAffWit hNW bt tab ws hchk
  exact keyCircuitHasForbiddenMemseg_false_of_body _ rfl
    (circuitHasForbiddenMemsegBody_false _ _ fun lk hlk =>
      (hsound lk hlk).elim (lkOK_of_lkSum _ _ lk) (lkOK_of_lkOut _ _ lk))

/--
info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.keyCircuitHasForbiddenMemseg_false_of_dynWit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms keyCircuitHasForbiddenMemseg_false_of_dynWit

end Ix.Cert.ProgramBridge.DynamicMemsegCert
