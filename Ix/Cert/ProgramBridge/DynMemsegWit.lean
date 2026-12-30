import Ix.Cert.ProgramBridge.DynMemsegLookup

set_option autoImplicit false

/-! # Kernel-Cheap Witness Check for Sum-Bounded Dynamic-Channel Lookups

For a dynamic-channel circuit, every lookup with a non-constant channel tag `ca` must have
`ca = c + Σ coeff·xᵢ` with every `xᵢ` a current-row column made boolean by a two-factor zero
row, and `c + Σ coeff < 16`. The witness gives, per lookup term, the index of that zero row.

The check reads affines from the read-only `Radix16` witness `aw` (validated by `AffWitOk`), and
reads the product-tree nodes of the used zero rows from a sparse `Radix16 NodeView` witness `nw`
(validated by one pass over the nodes). `dynLksW_sound` turns a passing check into the semantic
per-lookup obligation `LkSum` on `computeAffines`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge.KeyStructuralCert

/-! ## Semantic obligations -/

/-- Column `col` is boolean by a two-factor current-row zero row of the circuit. -/
def ColBoolByZero (view : AdmissionSpec.CircuitView) (affs : Array (Option AdmissionSpec.Affine))
    (col : Nat) : Prop :=
  ∃ z ∈ view.zeros.toList, ∃ fs : Array AdmissionSpec.Affine,
    AdmissionSpec.collectMulFactorsExt view.nodes z affs = some (0, fs) ∧
    fs.all AdmissionSpec.Affine.isCurOnly = true ∧ fs.size = 2 ∧
    AdmissionSpec.Affine.mainCur col ∈ recordPairMarkedBools fs[0]! fs[1]!

/-- Per-lookup obligation: zero multiplicity, a constant non-`MEMSEG` channel, or a sum-bounded
pure-positive channel over boolean columns. -/
def LkSum (view : AdmissionSpec.CircuitView) (affs : Array (Option AdmissionSpec.Affine))
    (lk : AdmissionSpec.LookupView) : Prop :=
  ((affs[lk.multiplicity]?.join).bind AdmissionSpec.Affine.asConst? = some 0) ∨
  (lk.args.isEmpty = false ∧ ∃ v, (affs[lk.args[0]!]?.join).bind AdmissionSpec.Affine.asConst? = some v ∧
    v ≠ AdmissionSpec.MEMSEG_CHANNEL) ∨
  (lk.args.isEmpty = false ∧ lk.args[0]! < view.nodes.size ∧ ∃ ca, affs[lk.args[0]!]? = some (some ca) ∧
    ca.asConst? = none ∧
    (∀ t ∈ ca.terms.toList, t.1 % 2 = 0 ∧ 1 ≤ t.2 ∧ t.2 ≤ 64 ∧ ColBoolByZero view affs (t.1 / 2)) ∧
    ca.c + coeffSum ca.terms.toList < 16)

/-! ## Sparse node witness -/

/-- Every recorded entry of `nw` equals the projected node at its index. -/
def checkNodesSparseList (nw : Radix16 AdmissionSpec.NodeView) :
    Nat → List (Node Goldilocks) → Bool
  | _, [] => true
  | i, nd :: rest =>
    (match nw.get i with
      | none => true
      | some v => decide (v = nodeToAdmissionView nd)) && checkNodesSparseList nw (i + 1) rest

/-- Balanced `SegTree` version of `checkNodesSparseList`. -/
def checkNodesSparseTree (nw : Radix16 AdmissionSpec.NodeView) :
    Nat → SegTree (Node Goldilocks) → Bool
  | base, .leaf xs => checkNodesSparseList nw base xs
  | base, .node l r => checkNodesSparseTree nw base l && checkNodesSparseTree nw (base + l.length) r

/-- Compositional per-slice predicate for the sparse node witness. -/
def NodesSparseOk (nw : Radix16 AdmissionSpec.NodeView) (base : Nat)
    (tr : SegTree (Node Goldilocks)) : Prop :=
  checkNodesSparseTree nw base tr = true

theorem nodesSparseOk_node {nw : Radix16 AdmissionSpec.NodeView} {base : Nat}
    {l r : SegTree (Node Goldilocks)}
    (hl : NodesSparseOk nw base l) (hr : NodesSparseOk nw (base + l.length) r) :
    NodesSparseOk nw base (.node l r) := by
  simp only [NodesSparseOk, checkNodesSparseTree, Bool.and_eq_true]
  exact ⟨hl, hr⟩

/-- `O(1)` length composition without elaborator reduction on `l`/`r`. -/
theorem seg_len_node_eq {α : Type} {l r : SegTree α} {a b c : Nat}
    (hl : l.length = a) (hr : r.length = b) (hc : a + b = c) :
    (SegTree.node l r).length = c := by
  simp [SegTree.length, hl, hr, hc]

/-- `O(1)` base-offset rewrite for `SegTree` child composition. -/
theorem seg_add_eq {α : Type} {l : SegTree α} {base len sum : Nat}
    (hl : l.length = len) (hs : base + len = sum) : base + l.length = sum := by
  rw [hl, hs]

/-- `AffWitOk` node composition with explicit right-child base equality. -/
theorem affWitOk_node_eq {aw : Radix16 (Option AdmissionSpec.Affine)} {base base' : Nat}
    {l r : SegTree (Node Goldilocks)} (h : base + l.length = base')
    (hl : AffWitOk aw base l) (hr : AffWitOk aw base' r) : AffWitOk aw base (.node l r) :=
  affWitOk_node hl (h ▸ hr)

/-- `NodesSparseOk` node composition with explicit right-child base equality. -/
theorem nodesSparseOk_node_eq {nw : Radix16 AdmissionSpec.NodeView} {base base' : Nat}
    {l r : SegTree (Node Goldilocks)} (h : base + l.length = base')
    (hl : NodesSparseOk nw base l) (hr : NodesSparseOk nw base' r) :
    NodesSparseOk nw base (.node l r) :=
  nodesSparseOk_node hl (h ▸ hr)

private theorem checkNodesSparseList_append (nw : Radix16 AdmissionSpec.NodeView) :
    ∀ (xs ys : List (Node Goldilocks)) (i : Nat),
      checkNodesSparseList nw i (xs ++ ys) =
        (checkNodesSparseList nw i xs && checkNodesSparseList nw (i + xs.length) ys)
  | [], _, _ => by simp [checkNodesSparseList]
  | nd :: rest, ys, i => by
    simp only [List.cons_append, checkNodesSparseList, List.length_cons,
      checkNodesSparseList_append nw rest ys (i + 1), Bool.and_assoc]
    have hidx : i + 1 + rest.length = i + (rest.length + 1) := by omega
    rw [hidx]

private theorem checkNodesSparseTree_eq (nw : Radix16 AdmissionSpec.NodeView) :
    ∀ (tr : SegTree (Node Goldilocks)) (base : Nat),
      checkNodesSparseTree nw base tr = checkNodesSparseList nw base tr.flatten
  | .leaf _, _ => rfl
  | .node l r, base => by
    simp only [checkNodesSparseTree, SegTree.flatten, SegTree.length_eq_flatten_length,
      checkNodesSparseList_append,
      checkNodesSparseTree_eq nw l base, checkNodesSparseTree_eq nw r (base + l.flatten.length)]

private theorem checkNodesSparseList_get (nw : Radix16 AdmissionSpec.NodeView) :
    ∀ (xs : List (Node Goldilocks)) (i : Nat), checkNodesSparseList nw i xs = true →
      ∀ j (hj : j < xs.length) (v : AdmissionSpec.NodeView), nw.get (i + j) = some v →
        v = nodeToAdmissionView xs[j]
  | [], _, _, j, hj, _, _ => by simp at hj
  | nd :: rest, i, h, j, hj, v, hv => by
    simp only [checkNodesSparseList, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hv
      have h1 := h.1
      rw [hv] at h1
      simpa using h1
    | succ j =>
      have := checkNodesSparseList_get nw rest (i + 1) h.2 j (by simp at hj; omega) v
        (by rw [show i + 1 + j = i + (j + 1) by omega]; exact hv)
      simpa using this

/-- A checked sparse node witness agrees with the circuit's projected nodes. -/
theorem nodesSparse_view {c : KeyCircuit} {nw : Radix16 AdmissionSpec.NodeView}
    {nodesT : SegTree (Node Goldilocks)} (hNodes : c.graph.nodes.toList = nodesT.flatten)
    (hNW : NodesSparseOk nw 0 nodesT) :
    ∀ j < c.graph.nodes.size, ∀ v, nw.get j = some v →
      (Pinned.KeyCircuit.toAdmissionView c).nodes[j]? = some v := by
  have hList : checkNodesSparseList nw 0 c.graph.nodes.toList = true := by
    unfold NodesSparseOk at hNW
    rw [checkNodesSparseTree_eq, ← hNodes] at hNW
    exact hNW
  have hv : (Pinned.KeyCircuit.toAdmissionView c).nodes =
      c.graph.nodes.map nodeToAdmissionView := rfl
  intro j hj v hget
  have := checkNodesSparseList_get nw c.graph.nodes.toList 0 hList j (by simpa using hj) v
    (by simpa using hget)
  rw [hv, Array.getElem?_map, Array.getElem?_eq_getElem hj]
  simp [this]

/-! ## Product-tree factors read from the witnesses -/

/-- Twin of `collectMulFactorsExt.go` reading affines from `aw` and nodes from `nw`. -/
def mulFactorsW (nw : Radix16 AdmissionSpec.NodeView) (aw : Radix16 (Option AdmissionSpec.Affine))
    (n : Nat) (id tc : Nat) (acc : Array AdmissionSpec.Affine) :
    Nat → Option (Nat × Array AdmissionSpec.Affine)
  | 0 => none
  | fuel + 1 =>
    if id < n then
      match aw.getD id none with
      | some a => some (tc, acc.push a)
      | none =>
        match nw.get id with
        | some .isTransition => some (tc + 1, acc)
        | some (.neg x) => if x < id then mulFactorsW nw aw n x tc acc fuel else none
        | some (.mul x y) =>
          if x < id ∧ y < id then
            match mulFactorsW nw aw n x tc acc fuel with
            | some (tc1, acc1) => mulFactorsW nw aw n y tc1 acc1 fuel
            | none => none
          else none
        | _ => none
    else none

theorem mulFactorsW_sound (nw : Radix16 AdmissionSpec.NodeView)
    (aw : Radix16 (Option AdmissionSpec.Affine)) (nodes : Array AdmissionSpec.NodeView)
    (affs : Array (Option AdmissionSpec.Affine)) (n : Nat)
    (haffs : ∀ j < n, affs[j]?.join = aw.getD j none)
    (hnodes : ∀ j < n, ∀ v, nw.get j = some v → nodes[j]? = some v) :
    ∀ (fuel id tc : Nat) (acc : Array AdmissionSpec.Affine) (r : Nat × Array AdmissionSpec.Affine),
      mulFactorsW nw aw n id tc acc fuel = some r →
      AdmissionSpec.collectMulFactorsExt.go nodes affs id tc acc fuel = some r
  | 0, _, _, _, _, h => by simp [mulFactorsW] at h
  | fuel + 1, id, tc, acc, r, h => by
    unfold mulFactorsW at h
    by_cases hid : id < n
    · simp only [hid, ↓reduceIte] at h
      unfold AdmissionSpec.collectMulFactorsExt.go
      have hj := haffs id hid
      cases haw : aw.getD id none with
      | some a =>
        rw [haw] at h hj
        have : affs[id]? = some (some a) := by
          cases hx : affs[id]? with
          | none => rw [hx] at hj; cases hj
          | some o => rw [hx] at hj; cases o <;> simp_all
        rw [this]
        exact h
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
          | isTransition =>
            rcases hx' with hx | hx <;> simp only [hx, hn] <;> exact h
          | neg x =>
            by_cases hxl : x < id
            · simp only [hxl, ↓reduceIte] at h
              have ih := mulFactorsW_sound nw aw nodes affs n haffs hnodes fuel x tc acc r h
              rcases hx' with hx | hx <;> simp only [hx, hn, hxl, ↓reduceIte] <;> exact ih
            · simp [hxl] at h
          | mul x y =>
            by_cases hxy : x < id ∧ y < id
            · simp only [hxy, and_self, ↓reduceIte] at h
              cases hm : mulFactorsW nw aw n x tc acc fuel with
              | none => rw [hm] at h; cases h
              | some p =>
                rw [hm] at h
                obtain ⟨tc1, acc1⟩ := p
                have ih1 := mulFactorsW_sound nw aw nodes affs n haffs hnodes fuel x tc acc (tc1, acc1) hm
                have ih2 := mulFactorsW_sound nw aw nodes affs n haffs hnodes fuel y tc1 acc1 r h
                rcases hx' with hx | hx <;>
                  simp only [hx, hn, hxy.1, hxy.2, decide_true, Bool.and_self, ↓reduceIte, ih1] <;>
                  exact ih2
            · simp only [hxy, ↓reduceIte] at h
              cases h
          | const _ | var _ | publicInput _ | isFirstRow | isLastRow | add _ _ | sub _ _ =>
            simp at h
    · simp only [hid, ↓reduceIte] at h
      cases h

/-! ## Per-lookup witness check -/

/-- `col` is boolean by the zero row `zeros[zi]`. -/
def colBoolW (nw : Radix16 AdmissionSpec.NodeView) (aw : Radix16 (Option AdmissionSpec.Affine))
    (n : Nat) (zeros : Array Nat) (col zi : Nat) : Bool :=
  match zeros[zi]? with
  | none => false
  | some z =>
    match mulFactorsW nw aw n z 0 #[] (n + 1) with
    | some (tc, fs) =>
      decide (tc = 0) && decide (fs.size = 2) && fs.all AdmissionSpec.Affine.isCurOnly &&
        (recordPairMarkedBools fs[0]! fs[1]!).any (fun x => decide (x = AdmissionSpec.Affine.mainCur col))
    | none => false

/-- Every term is a boolean current-row column with coefficient in `[1, 64]`. -/
def termsOkW (nw : Radix16 AdmissionSpec.NodeView) (aw : Radix16 (Option AdmissionSpec.Affine))
    (n : Nat) (zeros : Array Nat) : List (Nat × Nat) → List Nat → Bool
  | [], _ => true
  | t :: ts, zi :: zis =>
    decide (t.1 % 2 = 0) && decide (1 ≤ t.2) && decide (t.2 ≤ 64) &&
      colBoolW nw aw n zeros (t.1 / 2) zi && termsOkW nw aw n zeros ts zis
  | _ :: _, [] => false

/-- Per-lookup check. -/
def checkDynLkW (nw : Radix16 AdmissionSpec.NodeView) (aw : Radix16 (Option AdmissionSpec.Affine))
    (n : Nat) (zeros : Array Nat) (lk : Lookup) (zis : List Nat) : Bool :=
  if decide (lk.multiplicity < n) &&
      ((aw.getD lk.multiplicity none).bind AdmissionSpec.Affine.asConst? == some 0) then true
  else match lk.args.toList with
    | [] => false
    | chId :: _ =>
      decide (chId < n) &&
      match aw.getD chId none with
      | none => false
      | some ca =>
        match ca.asConst? with
        | some v => v != AdmissionSpec.MEMSEG_CHANNEL
        | none =>
          decide (ca.c + coeffSum ca.terms.toList < 16) && termsOkW nw aw n zeros ca.terms.toList zis

/-- All lookups, aligned with their per-term zero-row witnesses. -/
def checkDynLksW (nw : Radix16 AdmissionSpec.NodeView) (aw : Radix16 (Option AdmissionSpec.Affine))
    (n : Nat) (zeros : Array Nat) : List Lookup → List (List Nat) → Bool
  | [], _ => true
  | lk :: lks, ws => checkDynLkW nw aw n zeros lk (ws.headD []) && checkDynLksW nw aw n zeros lks ws.tail

/-! ## Soundness -/

section Sound

variable {c : KeyCircuit} {nw : Radix16 AdmissionSpec.NodeView}
  {aw : Radix16 (Option AdmissionSpec.Affine)}

theorem colBoolW_sound
    (haffs : ∀ j < c.graph.nodes.size,
      (AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)[j]?.join =
        aw.getD j none)
    (hnodes : ∀ j < c.graph.nodes.size, ∀ v, nw.get j = some v →
      (Pinned.KeyCircuit.toAdmissionView c).nodes[j]? = some v)
    (col zi : Nat) (h : colBoolW nw aw c.graph.nodes.size c.graph.zeros col zi = true) :
    ColBoolByZero (Pinned.KeyCircuit.toAdmissionView c)
      (AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false) col := by
  unfold colBoolW at h
  cases hz : c.graph.zeros[zi]? with
  | none => rw [hz] at h; cases h
  | some z =>
    rw [hz] at h
    dsimp only at h
    cases hm : mulFactorsW nw aw c.graph.nodes.size z 0 #[] (c.graph.nodes.size + 1) with
    | none => rw [hm] at h; cases h
    | some p =>
      rw [hm] at h
      obtain ⟨tc, fs⟩ := p
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      obtain ⟨⟨⟨htc, hsz⟩, hall⟩, x, hx, hxe⟩ := h
      subst htc
      subst hxe
      refine ⟨z, ?_, fs, ?_, hall, hsz, hx⟩
      · have : (Pinned.KeyCircuit.toAdmissionView c).zeros = c.graph.zeros := rfl
        rw [this]
        exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hz)
      · have hsz' : (Pinned.KeyCircuit.toAdmissionView c).nodes.size = c.graph.nodes.size := by
          simp [Pinned.KeyCircuit.toAdmissionView]
        unfold AdmissionSpec.collectMulFactorsExt
        rw [hsz']
        exact mulFactorsW_sound nw aw _ _ c.graph.nodes.size haffs hnodes _ z 0 #[] (0, fs) hm

private theorem termsOkW_sound
    (haffs : ∀ j < c.graph.nodes.size,
      (AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)[j]?.join =
        aw.getD j none)
    (hnodes : ∀ j < c.graph.nodes.size, ∀ v, nw.get j = some v →
      (Pinned.KeyCircuit.toAdmissionView c).nodes[j]? = some v) :
    ∀ (ts : List (Nat × Nat)) (zis : List Nat),
      termsOkW nw aw c.graph.nodes.size c.graph.zeros ts zis = true →
      ∀ t ∈ ts, t.1 % 2 = 0 ∧ 1 ≤ t.2 ∧ t.2 ≤ 64 ∧
        ColBoolByZero (Pinned.KeyCircuit.toAdmissionView c)
          (AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false) (t.1 / 2)
  | [], _, _, _, hm => by cases hm
  | _ :: _, [], h, _, _ => by simp [termsOkW] at h
  | t :: ts, zi :: zis, h, x, hx => by
    simp only [termsOkW, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨h1, h2, h3, colBoolW_sound haffs hnodes _ zi h4⟩
    · exact termsOkW_sound haffs hnodes ts zis h5 x hmem

private theorem checkDynLkW_sound
    (haffs : ∀ j < c.graph.nodes.size,
      (AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)[j]?.join =
        aw.getD j none)
    (hnodes : ∀ j < c.graph.nodes.size, ∀ v, nw.get j = some v →
      (Pinned.KeyCircuit.toAdmissionView c).nodes[j]? = some v)
    (lk : Lookup) (zis : List Nat)
    (h : checkDynLkW nw aw c.graph.nodes.size c.graph.zeros lk zis = true) :
    LkSum (Pinned.KeyCircuit.toAdmissionView c)
      (AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)
      ⟨lk.multiplicity, lk.args⟩ := by
  have hsz' : (Pinned.KeyCircuit.toAdmissionView c).nodes.size = c.graph.nodes.size := by
    simp [Pinned.KeyCircuit.toAdmissionView]
  unfold checkDynLkW at h
  by_cases hm : (decide (lk.multiplicity < c.graph.nodes.size) &&
      ((aw.getD lk.multiplicity none).bind AdmissionSpec.Affine.asConst? == some 0)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
    refine Or.inl ?_
    dsimp only
    rw [haffs _ hm.1]
    exact hm.2
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
    cases hargs : lk.args.toList with
    | nil => rw [hargs] at h; cases h
    | cons chId rest =>
      rw [hargs] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlt, h⟩ := h
      have hne : lk.args.isEmpty = false := by
        cases hA : lk.args.isEmpty with
        | false => rfl
        | true =>
          have : lk.args.toList = [] := by simpa [Array.isEmpty, List.isEmpty_iff] using hA
          rw [this] at hargs; cases hargs
      have h0 : lk.args[0]! = chId := by
        have hlen : 0 < lk.args.size := by
          have := congrArg List.length hargs; simp at this; omega
        rw [getElem!_pos lk.args 0 hlen]
        have := congrArg (·[0]?) hargs
        simp only [List.getElem?_cons_zero, Array.getElem?_toList] at this
        rw [Array.getElem?_eq_getElem hlen] at this
        exact Option.some.inj this
      have hj := haffs chId hlt
      cases haw : aw.getD chId none with
      | none => rw [haw] at h; cases h
      | some ca =>
        rw [haw] at h hj
        dsimp only at h
        cases hc : ca.asConst? with
        | some v =>
          rw [hc] at h
          refine Or.inr (Or.inl ⟨hne, v, ?_, by simpa using h⟩)
          dsimp only
          rw [h0, hj]
          exact hc
        | none =>
          rw [hc] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          refine Or.inr (Or.inr ⟨hne, by dsimp only; rw [h0, hsz']; exact hlt, ca, ?_, hc,
            termsOkW_sound haffs hnodes _ zis h.2, h.1⟩)
          dsimp only
          rw [h0]
          cases hx : (AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes
              false)[chId]? with
          | none => rw [hx] at hj; cases hj
          | some o => rw [hx] at hj; cases o <;> simp_all

/-- **Witness soundness:** a passing `checkDynLksW` gives `LkSum` for every lookup. -/
theorem dynLksW_sound {nodesT : SegTree (Node Goldilocks)}
    (hNodes : c.graph.nodes.toList = nodesT.flatten)
    (hCap : nodesT.length ≤ 2 ^ STR_TRIE_DEPTH)
    (hAffWit : AffWitOk aw 0 nodesT) (hNW : NodesSparseOk nw 0 nodesT)
    (ws : List (List Nat))
    (hchk : checkDynLksW nw aw c.graph.nodes.size c.graph.zeros c.graph.lookups.toList ws = true) :
    ∀ lk ∈ (Pinned.KeyCircuit.toAdmissionView c).lookups.toList,
      LkSum (Pinned.KeyCircuit.toAdmissionView c)
        (AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false) lk := by
  have haffs := computeAffines_join_of_affWit hNodes hCap hAffWit
  have hnodes := nodesSparse_view hNodes hNW
  have hgo : ∀ (ls : List Lookup) (ws : List (List Nat)),
      checkDynLksW nw aw c.graph.nodes.size c.graph.zeros ls ws = true →
      ∀ l ∈ ls, LkSum (Pinned.KeyCircuit.toAdmissionView c)
        (AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)
        ⟨l.multiplicity, l.args⟩ := by
    intro ls
    induction ls with
    | nil => intro _ _ _ hm; cases hm
    | cons l rest ih =>
      intro ws hchk x hx
      simp only [checkDynLksW, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact checkDynLkW_sound haffs hnodes x _ hchk.1
      · exact ih ws.tail hchk.2 x hmem
  intro lk hlk
  have hv : (Pinned.KeyCircuit.toAdmissionView c).lookups =
      c.graph.lookups.map fun l => ⟨l.multiplicity, l.args⟩ := rfl
  rw [hv, Array.toList_map, List.mem_map] at hlk
  obtain ⟨l, hl, rfl⟩ := hlk
  exact hgo _ ws hchk l hl

end Sound

end Ix.Cert.ProgramBridge.DynamicMemsegCert
