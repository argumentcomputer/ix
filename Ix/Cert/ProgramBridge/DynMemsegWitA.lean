import Ix.Cert.ProgramBridge.DynMemsegWit

set_option autoImplicit false

/-! # Kernel-Cheap Witness Check for Outlier-Bounded Dynamic-Channel Lookups

Extends `DynMemsegWit` to tags whose coefficient sum is `≥ 16`. Such a tag is bounded by the
first-fit clique bound of `tightCliqueUpperBound`: given an outlier column list `B` and a
coefficient bound `M` with `c + (#B + 1) · M < 16`, every pair of terms outside `B` must be
disjoint. Disjointness comes from a zero row `x_u · q = 0` with `q` either an exclusive boolean
sum containing the other column (`exclusive_zero`) or a single boolean column (direct pair).

The witness has three parts:
* a boolean-column table (`col`, zero-row index), checked once per circuit;
* a disjointness table of zero rows (index, selector position, selector column, kind, columns of
  the other factor), also checked once;
* per lookup, `B`, `M` and, for every term pair, an index into the disjointness table.

`dynAW_sound` yields `LkSum ∨ LkOut` for every lookup. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge.KeyStructuralCert

/-! ## Semantic obligations -/

/-- The zero row behind a disjointness-table entry: `x_u · q = 0` with `q` an exclusive boolean
sum over `qcols` (`isExcl`) or the single boolean column `qcols = [v]`. -/
def DisjEntrySem (view : AdmissionSpec.CircuitView) (affs : Array (Option AdmissionSpec.Affine))
    (u : Nat) (isExcl : Bool) (qcols : List Nat) : Prop :=
  ColBoolByZero view affs u ∧
  ∃ z ∈ view.zeros.toList, ∃ fs : Array AdmissionSpec.Affine,
    AdmissionSpec.collectMulFactorsExt view.nodes z affs = some (0, fs) ∧
    fs.all AdmissionSpec.Affine.isCurOnly = true ∧ fs.size = 2 ∧
    ∃ i, i < 2 ∧ fs[i]! = AdmissionSpec.Affine.mainCur u ∧
      (isExcl = true →
        fs[1 - i]!.c = 0 ∧ 2 ≤ fs[1 - i]!.terms.size ∧
        (fs[1 - i]!.terms[0]!.2 = 1 ∨ fs[1 - i]!.terms[0]!.2 = AdmissionSpec.GOLDILOCKS_P_MINUS_1) ∧
        (∀ t ∈ fs[1 - i]!.terms.toList, t.1 % 2 = 0 ∧ t.2 = fs[1 - i]!.terms[0]!.2 ∧
          ColBoolByZero view affs (t.1 / 2)) ∧
        qcols = fs[1 - i]!.terms.toList.map (·.1 / 2)) ∧
      (isExcl = false →
        ∃ v, qcols = [v] ∧ fs[1 - i]! = AdmissionSpec.Affine.mainCur v ∧ ColBoolByZero view affs v)

/-- Columns `a ≠ b` are disjoint by a zero row. -/
def PairDisj (view : AdmissionSpec.CircuitView) (affs : Array (Option AdmissionSpec.Affine))
    (a b : Nat) : Prop :=
  a ≠ b ∧ ∃ u isExcl qcols, DisjEntrySem view affs u isExcl qcols ∧
    ((u = a ∧ b ∈ qcols) ∨ (u = b ∧ a ∈ qcols))

/-- Per-lookup outlier obligation. -/
def LkOut (view : AdmissionSpec.CircuitView) (affs : Array (Option AdmissionSpec.Affine))
    (lk : AdmissionSpec.LookupView) : Prop :=
  lk.args.isEmpty = false ∧ lk.args[0]! < view.nodes.size ∧ ∃ ca, affs[lk.args[0]!]? = some (some ca) ∧
    ca.asConst? = none ∧
    (∀ t ∈ ca.terms.toList, t.1 % 2 = 0 ∧ 1 ≤ t.2 ∧ t.2 ≤ 64 ∧ ColBoolByZero view affs (t.1 / 2)) ∧
    ∃ (B : List Nat) (M : Nat), (∀ t ∈ ca.terms.toList, t.2 ≤ M) ∧ ca.c ≤ 64 ∧
      ca.c + coeffSum ca.terms.toList ≤ AdmissionSpec.MAX_NONNEG_SEND_BOUND ∧
      ca.c + ((ca.terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M < 16 ∧
      ca.terms.toList.Pairwise (fun x y => x.1 / 2 ∈ B ∨ y.1 / 2 ∈ B ∨ PairDisj view affs (x.1 / 2) (y.1 / 2))

/-! ## Checks -/

/-- `col` has an entry in the boolean-column table. -/
def inBoolTab (bt : List (Nat × Nat)) (col : Nat) : Bool := bt.any fun e => decide (e.1 = col)

/-- Every boolean-column table entry is witnessed by its zero row. -/
def boolTabOkW (nw : Radix16 AdmissionSpec.NodeView) (aw : Radix16 (Option AdmissionSpec.Affine))
    (n : Nat) (zeros : Array Nat) (bt : List (Nat × Nat)) : Bool :=
  bt.all fun e => colBoolW nw aw n zeros e.1 e.2

/-- Disjointness-table entry: zero index, selector position, selector column, kind, columns. -/
abbrev DisjEntry := Nat × Nat × Nat × Bool × List Nat

/-- The other factor is an exclusive boolean sum over `qcols`, or the single column `qcols`. -/
def otherOkW (bt : List (Nat × Nat)) (q : AdmissionSpec.Affine) (isExcl : Bool) (qcols : List Nat) :
    Bool :=
  if isExcl then
    decide (q.c = 0) && decide (2 ≤ q.terms.size) &&
      (decide (q.terms[0]!.2 = 1) || decide (q.terms[0]!.2 = AdmissionSpec.GOLDILOCKS_P_MINUS_1)) &&
      q.terms.toList.all (fun t => decide (t.1 % 2 = 0) && decide (t.2 = q.terms[0]!.2) &&
        inBoolTab bt (t.1 / 2)) &&
      decide (qcols = q.terms.toList.map (·.1 / 2))
  else
    match qcols with
    | [v] => decide (q = AdmissionSpec.Affine.mainCur v) && inBoolTab bt v
    | _ => false

/-- One disjointness-table entry against its zero row. -/
def disjEntryOkW (nw : Radix16 AdmissionSpec.NodeView) (aw : Radix16 (Option AdmissionSpec.Affine))
    (n : Nat) (zeros : Array Nat) (bt : List (Nat × Nat)) (e : DisjEntry) : Bool :=
  match zeros[e.1]? with
  | none => false
  | some z =>
    match mulFactorsW nw aw n z 0 #[] (n + 1) with
    | some (tc, fs) =>
      decide (tc = 0) && decide (fs.size = 2) && fs.all AdmissionSpec.Affine.isCurOnly &&
        decide (e.2.1 < 2) && decide (fs[e.2.1]! = AdmissionSpec.Affine.mainCur e.2.2.1) &&
        inBoolTab bt e.2.2.1 && otherOkW bt fs[1 - e.2.1]! e.2.2.2.1 e.2.2.2.2
    | none => false

/-- A term pair is excused by `B` or covered by table entry `idx`. -/
def pairOkW (tab : List DisjEntry) (B : List Nat) (a b idx : Nat) : Bool :=
  decide (a ∈ B) || decide (b ∈ B) ||
    (decide (a ≠ b) &&
      match tab[idx]? with
      | some e => (decide (e.2.2.1 = a) && decide (b ∈ e.2.2.2.2)) ||
          (decide (e.2.2.1 = b) && decide (a ∈ e.2.2.2.2))
      | none => false)

/-- Pairs of `t` with the later terms `ys`. -/
def rowOkW (tab : List DisjEntry) (B : List Nat) (t : Nat × Nat) :
    List (Nat × Nat) → List Nat → Bool
  | [], _ => true
  | y :: ys, idx :: idxs => pairOkW tab B (t.1 / 2) (y.1 / 2) idx && rowOkW tab B t ys idxs
  | _ :: _, [] => false

/-- All term pairs. -/
def pairsOkW (tab : List DisjEntry) (B : List Nat) : List (Nat × Nat) → List (List Nat) → Bool
  | [], _ => true
  | t :: ts, w :: ws => rowOkW tab B t ts w && pairsOkW tab B ts ws
  | _ :: _, [] => false

/-- Per-lookup check: zero multiplicity, constant non-`MEMSEG` channel, or a pure-positive
boolean channel that is sum-bounded or outlier-bounded. -/
def checkLkAW (aw : Radix16 (Option AdmissionSpec.Affine)) (n : Nat) (bt : List (Nat × Nat))
    (tab : List DisjEntry) (lk : Lookup) (w : Option (List Nat × Nat × List (List Nat))) : Bool :=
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
          ca.terms.toList.all (fun t => decide (t.1 % 2 = 0) && decide (1 ≤ t.2) && decide (t.2 ≤ 64) &&
            inBoolTab bt (t.1 / 2)) &&
          (decide (ca.c + coeffSum ca.terms.toList < 16) ||
            match w with
            | none => false
            | some (B, M, pw) =>
              decide (ca.c ≤ 64) &&
                decide (ca.c + coeffSum ca.terms.toList ≤ AdmissionSpec.MAX_NONNEG_SEND_BOUND) &&
                decide (ca.c + ((ca.terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M < 16) &&
                ca.terms.toList.all (fun t => decide (t.2 ≤ M)) &&
                pairsOkW tab B ca.terms.toList pw)

/-- All lookups, aligned with their witnesses. -/
def checkLksAW (aw : Radix16 (Option AdmissionSpec.Affine)) (n : Nat) (bt : List (Nat × Nat))
    (tab : List DisjEntry) : List Lookup → List (Option (List Nat × Nat × List (List Nat))) → Bool
  | [], _ => true
  | lk :: lks, ws => checkLkAW aw n bt tab lk ws.head?.join && checkLksAW aw n bt tab lks ws.tail

/-- The whole per-circuit dynamic witness check. -/
def checkDynAW (nw : Radix16 AdmissionSpec.NodeView) (aw : Radix16 (Option AdmissionSpec.Affine))
    (n : Nat) (zeros : Array Nat) (lookups : List Lookup) (bt : List (Nat × Nat))
    (tab : List DisjEntry) (ws : List (Option (List Nat × Nat × List (List Nat)))) : Bool :=
  boolTabOkW nw aw n zeros bt && tab.all (disjEntryOkW nw aw n zeros bt) &&
    checkLksAW aw n bt tab lookups ws

/-! ## Soundness -/

/-- The projected view of a key circuit. -/
abbrev viewOf (c : KeyCircuit) : AdmissionSpec.CircuitView := Pinned.KeyCircuit.toAdmissionView c

/-- The affines of a key circuit. -/
abbrev affsOf (c : KeyCircuit) : Array (Option AdmissionSpec.Affine) :=
  AdmissionSpec.computeAffines (viewOf c).nodes false

section Sound

variable {c : KeyCircuit} {nw : Radix16 AdmissionSpec.NodeView}
  {aw : Radix16 (Option AdmissionSpec.Affine)}


private theorem inBoolTab_sound {bt : List (Nat × Nat)}
    (hbt : ∀ e ∈ bt, ColBoolByZero (viewOf c) (affsOf c) e.1) {col : Nat} (h : inBoolTab bt col = true) :
    ColBoolByZero (viewOf c) (affsOf c) col := by
  unfold inBoolTab at h
  obtain ⟨e, he, hee⟩ := List.any_eq_true.mp h
  have := hbt e he
  simp only [decide_eq_true_eq] at hee
  rw [← hee]; exact this

private theorem zeroRow_sound
    (haffs : ∀ j < c.graph.nodes.size, ((affsOf c))[j]?.join = aw.getD j none)
    (hnodes : ∀ j < c.graph.nodes.size, ∀ v, nw.get j = some v → ((viewOf c)).nodes[j]? = some v)
    {zi z : Nat} (hz : c.graph.zeros[zi]? = some z) {tc : Nat} {fs : Array AdmissionSpec.Affine}
    (hm : mulFactorsW nw aw c.graph.nodes.size z 0 #[] (c.graph.nodes.size + 1) = some (tc, fs)) :
    z ∈ ((viewOf c)).zeros.toList ∧ AdmissionSpec.collectMulFactorsExt ((viewOf c)).nodes z (affsOf c) = some (tc, fs) := by
  refine ⟨?_, ?_⟩
  · have : ((viewOf c)).zeros = c.graph.zeros := rfl
    rw [this]
    exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hz)
  · have hsz' : ((viewOf c)).nodes.size = c.graph.nodes.size := by simp [Pinned.KeyCircuit.toAdmissionView]
    unfold AdmissionSpec.collectMulFactorsExt
    rw [hsz']
    exact mulFactorsW_sound nw aw _ _ c.graph.nodes.size haffs hnodes _ z 0 #[] (tc, fs) hm

private theorem otherOkW_sound {bt : List (Nat × Nat)}
    (hbt : ∀ e ∈ bt, ColBoolByZero (viewOf c) (affsOf c) e.1) (q : AdmissionSpec.Affine) (isExcl : Bool)
    (qcols : List Nat) (h : otherOkW bt q isExcl qcols = true) :
    (isExcl = true →
        q.c = 0 ∧ 2 ≤ q.terms.size ∧
        (q.terms[0]!.2 = 1 ∨ q.terms[0]!.2 = AdmissionSpec.GOLDILOCKS_P_MINUS_1) ∧
        (∀ t ∈ q.terms.toList, t.1 % 2 = 0 ∧ t.2 = q.terms[0]!.2 ∧ ColBoolByZero (viewOf c) (affsOf c) (t.1 / 2)) ∧
        qcols = q.terms.toList.map (·.1 / 2)) ∧
      (isExcl = false → ∃ v, qcols = [v] ∧ q = AdmissionSpec.Affine.mainCur v ∧ ColBoolByZero (viewOf c) (affsOf c) v) := by
  unfold otherOkW at h
  cases isExcl with
  | true =>
    simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine ⟨fun _ => ⟨h1, h2, h3, fun t ht => ?_, h5⟩, fun h => by cases h⟩
    obtain ⟨⟨ha, hb⟩, hc⟩ := h4 t ht
    exact ⟨ha, hb, inBoolTab_sound hbt hc⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    match qcols, h with
    | [v], h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨v, rfl, h.1, inBoolTab_sound hbt h.2⟩

private theorem disjEntryOkW_sound
    (haffs : ∀ j < c.graph.nodes.size, ((affsOf c))[j]?.join = aw.getD j none)
    (hnodes : ∀ j < c.graph.nodes.size, ∀ v, nw.get j = some v → ((viewOf c)).nodes[j]? = some v)
    {bt : List (Nat × Nat)} (hbt : ∀ e ∈ bt, ColBoolByZero (viewOf c) (affsOf c) e.1) (e : DisjEntry)
    (h : disjEntryOkW nw aw c.graph.nodes.size c.graph.zeros bt e = true) :
    DisjEntrySem (viewOf c) (affsOf c) e.2.2.1 e.2.2.2.1 e.2.2.2.2 := by
  unfold disjEntryOkW at h
  cases hz : c.graph.zeros[e.1]? with
  | none => rw [hz] at h; cases h
  | some z =>
    rw [hz] at h
    dsimp only at h
    cases hm : mulFactorsW nw aw c.graph.nodes.size z 0 #[] (c.graph.nodes.size + 1) with
    | none => rw [hm] at h; cases h
    | some p =>
      rw [hm] at h
      obtain ⟨tc, fs⟩ := p
      dsimp only at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨htc, hsz⟩, hall⟩, hi⟩, hsel⟩, hu⟩, hoth⟩ := h
      subst htc
      obtain ⟨hzm, hc⟩ := zeroRow_sound haffs hnodes hz hm
      exact ⟨inBoolTab_sound hbt hu, z, hzm, fs, hc, hall, hsz, e.2.1, hi, hsel,
        otherOkW_sound hbt _ _ _ hoth⟩

private theorem pairOkW_sound {tab : List DisjEntry}
    (htab : ∀ e ∈ tab, DisjEntrySem (viewOf c) (affsOf c) e.2.2.1 e.2.2.2.1 e.2.2.2.2) (B : List Nat) (a b idx : Nat)
    (h : pairOkW tab B a b idx = true) : a ∈ B ∨ b ∈ B ∨ PairDisj (viewOf c) (affsOf c) a b := by
  unfold pairOkW at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | ⟨hne, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨hne, ?_⟩)
    cases he : tab[idx]? with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have hmem : e ∈ tab := List.mem_of_getElem? he
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨e.2.2.1, e.2.2.2.1, e.2.2.2.2, htab e hmem, h⟩

private theorem pairsOkW_sound {tab : List DisjEntry}
    (htab : ∀ e ∈ tab, DisjEntrySem (viewOf c) (affsOf c) e.2.2.1 e.2.2.2.1 e.2.2.2.2) (B : List Nat) :
    ∀ (ts : List (Nat × Nat)) (ws : List (List Nat)), pairsOkW tab B ts ws = true →
      ts.Pairwise (fun x y => x.1 / 2 ∈ B ∨ y.1 / 2 ∈ B ∨ PairDisj (viewOf c) (affsOf c) (x.1 / 2) (y.1 / 2))
  | [], _, _ => List.Pairwise.nil
  | _ :: _, [], h => by simp [pairsOkW] at h
  | t :: ts, w :: ws, h => by
    simp only [pairsOkW, Bool.and_eq_true] at h
    refine List.Pairwise.cons (fun y hy => ?_) (pairsOkW_sound htab B ts ws h.2)
    have hrow : ∀ (ys : List (Nat × Nat)) (idxs : List Nat), rowOkW tab B t ys idxs = true →
        ∀ y ∈ ys, t.1 / 2 ∈ B ∨ y.1 / 2 ∈ B ∨ PairDisj (viewOf c) (affsOf c) (t.1 / 2) (y.1 / 2) := by
      intro ys
      induction ys with
      | nil => intro _ _ y hy; cases hy
      | cons y0 ys ih =>
        intro idxs hr y hy
        cases idxs with
        | nil => simp [rowOkW] at hr
        | cons idx idxs =>
          simp only [rowOkW, Bool.and_eq_true] at hr
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact pairOkW_sound htab B _ _ idx hr.1
          · exact ih idxs hr.2 y hmem
    exact hrow ts w h.1 y hy

private theorem checkLkAW_sound
    (haffs : ∀ j < c.graph.nodes.size, ((affsOf c))[j]?.join = aw.getD j none)
    {bt : List (Nat × Nat)} (hbt : ∀ e ∈ bt, ColBoolByZero (viewOf c) (affsOf c) e.1)
    {tab : List DisjEntry} (htab : ∀ e ∈ tab, DisjEntrySem (viewOf c) (affsOf c) e.2.2.1 e.2.2.2.1 e.2.2.2.2)
    (lk : Lookup) (w : Option (List Nat × Nat × List (List Nat)))
    (h : checkLkAW aw c.graph.nodes.size bt tab lk w = true) :
    LkSum (viewOf c) (affsOf c) ⟨lk.multiplicity, lk.args⟩ ∨ LkOut (viewOf c) (affsOf c) ⟨lk.multiplicity, lk.args⟩ := by
  have hsz' : ((viewOf c)).nodes.size = c.graph.nodes.size := by
    simp [Pinned.KeyCircuit.toAdmissionView]
  unfold checkLkAW at h
  by_cases hm : (decide (lk.multiplicity < c.graph.nodes.size) &&
      ((aw.getD lk.multiplicity none).bind AdmissionSpec.Affine.asConst? == some 0)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
    refine Or.inl (Or.inl ?_)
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
        have hca : ((affsOf c))[chId]? = some (some ca) := by
          cases hx : ((affsOf c))[chId]? with
          | none => rw [hx] at hj; cases hj
          | some o => rw [hx] at hj; cases o <;> simp_all
        cases hc : ca.asConst? with
        | some v =>
          rw [hc] at h
          refine Or.inl (Or.inr (Or.inl ⟨hne, v, ?_, by simpa using h⟩))
          dsimp only
          rw [h0, hca]
          exact hc
        | none =>
          rw [hc] at h
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
          obtain ⟨hterms, hb⟩ := h
          have hT : ∀ t ∈ ca.terms.toList, t.1 % 2 = 0 ∧ 1 ≤ t.2 ∧ t.2 ≤ 64 ∧
              ColBoolByZero (viewOf c) (affsOf c) (t.1 / 2) := by
            intro t ht
            obtain ⟨⟨⟨ha, hb'⟩, hc'⟩, hd⟩ := hterms t ht
            exact ⟨ha, hb', hc', inBoolTab_sound hbt hd⟩
          have hidx : lk.args[0]! < ((viewOf c)).nodes.size := by rw [h0, hsz']; exact hlt
          have hcaA : ((affsOf c))[lk.args[0]!]? = some (some ca) := by rw [h0]; exact hca
          rcases hb with hs | hw
          · exact Or.inl (Or.inr (Or.inr ⟨hne, hidx, ca, hcaA, hc, hT, hs⟩))
          · cases w with
            | none => cases hw
            | some w =>
              obtain ⟨B, M, pw⟩ := w
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
              obtain ⟨⟨⟨⟨h64, hmax⟩, hlt16⟩, hM⟩, hpw⟩ := hw
              refine Or.inr ⟨hne, hidx, ca, hcaA, hc, hT, B, M, fun t ht => ?_, h64, hmax, hlt16,
                pairsOkW_sound htab B _ pw hpw⟩
              simpa using hM t ht

/-- **Witness soundness:** a passing `checkDynAW` gives `LkSum ∨ LkOut` for every lookup. -/
theorem dynAW_sound {nodesT : SegTree (Node Goldilocks)}
    (hNodes : c.graph.nodes.toList = nodesT.flatten)
    (hCap : nodesT.length ≤ 2 ^ STR_TRIE_DEPTH)
    (hAffWit : AffWitOk aw 0 nodesT) (hNW : NodesSparseOk nw 0 nodesT)
    (bt : List (Nat × Nat)) (tab : List DisjEntry)
    (ws : List (Option (List Nat × Nat × List (List Nat))))
    (hchk : checkDynAW nw aw c.graph.nodes.size c.graph.zeros c.graph.lookups.toList bt tab ws = true) :
    ∀ lk ∈ ((viewOf c)).lookups.toList, LkSum (viewOf c) (affsOf c) lk ∨ LkOut (viewOf c) (affsOf c) lk := by
  have haffs := computeAffines_join_of_affWit hNodes hCap hAffWit
  have hnodes := nodesSparse_view hNodes hNW
  unfold checkDynAW at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨hbtOk, htabOk⟩, hlks⟩ := hchk
  have hbt : ∀ e ∈ bt, ColBoolByZero (viewOf c) (affsOf c) e.1 := by
    intro e he
    unfold boolTabOkW at hbtOk
    exact (by
      have := List.all_eq_true.mp hbtOk e he
      exact colBoolW_sound haffs hnodes e.1 e.2 this)
  have htab : ∀ e ∈ tab, DisjEntrySem (viewOf c) (affsOf c) e.2.2.1 e.2.2.2.1 e.2.2.2.2 :=
    fun e he => disjEntryOkW_sound haffs hnodes hbt e (htabOk e he)
  have hgo : ∀ (ls : List Lookup) (ws : List (Option (List Nat × Nat × List (List Nat)))),
      checkLksAW aw c.graph.nodes.size bt tab ls ws = true →
      ∀ l ∈ ls, LkSum (viewOf c) (affsOf c) ⟨l.multiplicity, l.args⟩ ∨ LkOut (viewOf c) (affsOf c) ⟨l.multiplicity, l.args⟩ := by
    intro ls
    induction ls with
    | nil => intro _ _ _ hm; cases hm
    | cons l rest ih =>
      intro ws hchk x hx
      simp only [checkLksAW, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact checkLkAW_sound haffs hbt htab x _ hchk.1
      · exact ih ws.tail hchk.2 x hmem
  intro lk hlk
  have hv : ((viewOf c)).lookups = c.graph.lookups.map fun l => ⟨l.multiplicity, l.args⟩ := rfl
  rw [hv, Array.toList_map, List.mem_map] at hlk
  obtain ⟨l, hl, rfl⟩ := hlk
  exact hgo _ ws hlks l hl

end Sound

end Ix.Cert.ProgramBridge.DynamicMemsegCert
