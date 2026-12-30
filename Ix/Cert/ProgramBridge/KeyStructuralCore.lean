import Cryptix.CertiFRI.P3.Wire
import Cryptix.CertiFRI.P3.KeyChecks
import CryptixProofs.CertiFRI.P3.WireRoundTrip
import Ix.Cert.MultiStark.PinnedVerifier
import Ix.Cert.MultiStark.KeyBoundsCore
import Ix.Cert.MultiStark.FixedTablesCore

set_option autoImplicit false

/-! # Mathlib-Free Compositional `O(N log N)` Key Structural Certificates (`W7` / Phase C2-A)

Mathlib-free core of `Ix.Cert.ProgramBridge.KeyStructuralCert`, keeping per-circuit shard memory
under `~850 MB` (`~9×` lower than loading `CompiledPackageChecks` / Mathlib).

Replaces monolithic `O(N²)` `Array`-based verifying-key checks inside Lean 4's kernel with
**independent, structurally recursive `O(N log N)` per-circuit certificates** (`StructTrie` +
balanced `SegTree` chunking, zero `Array` random-access, zero `WellFounded`, zero `HashMap`)
plus an `O(C)` scalar summary check that discharges every Mathlib-free verifying-key hypothesis
(`Pinned.keyOk`, `Pinned.keyedBaseOk`, `Pinned.keyedPlainOk`, `KeyChecks.pinnedSysOk`,
`KeyChecks.pinnedGateOk`, `KeyBounds.tensorKeyOk`, `KeyBounds.claimLenOk`,
`FixedTables.programKeyBoundsOk`, and `decodeKey (encodeKey key) = some key`):

1. **`StructTrie` (`STR_TRIE_DEPTH = 20`, up to `1,048,576` nodes):** purely structural 20-bit
   binary trie for `O(log N)` kernel lookups and insertions.
2. **`SegTree` balanced chunking (`O(log(N/B) + B)` kernel stack depth):** eliminates elaborator
   and kernel `maxRecDepth` failures on 10,000–30,000+ node shipped circuits (`Blake3::compress`,
   `ixvm`, `ixvm-c`) with `rfl` bridge when `c.graph` arrays wrap `SegTree.flatten`.
3. **Single-pass `sweepAffDegFast` / `sweepAffDegTreeFast` (`O(N log N)`):** simultaneously computes
   exact `Wire.recomputeDegrees?` (`d_i`) and exact `isTransition`-degree bound (`t_i`), collapsing
   all 33 `O(N²)` sweeps of `Graph.quotientFits` and all 31 `O(N²)` sweeps of `Admissible.zetaBound`
   into one pass per circuit.
4. **Zero-stage2 `contextsOk` & plain-prefix discharge (`O(N)`):** discharges `KeyCircuit.contextsOk`,
   `Admissible.circuitLookupsPlainOk`, and `Admissible.circuitZerosPlainOk`.
5. **`StructTrie`-backed `computeAffinesKeyAux` / `computeAffinesKeyTree` (`O(N log N)`):**
   discharges `Pinned.keyCircuitHasForbiddenMemseg c = false` for every constant-channel circuit
   without running `circuitMemsegWidth?` or `BoolAnalysis.build`, alongside `emptyLookups` and
   canonical `<ROM:w>` helpers.
6. **Compositional key assembly (`keyStructuralCoreFacts_of_perCircuit`):** combines per-circuit
   `CircuitStructValid` proofs, per-circuit `keyCircuitHasForbiddenMemseg = false` proofs, a
   `NatBlake3Cert`-discharged `vkDigestOf` equality, and an `O(C)` scalar summary check into
   `KeyStructuralCoreFacts key sys claimLen`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.KeyStructuralCert

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark
open Ix.Cert.MultiStark

/-! ## Section 1: Purely Structural Binary Trie (`O(log N)` in Kernel) -/

/-- Trie depth `20` supports up to `2 ^ 20 = 1,048,576` nodes per circuit. -/
def STR_TRIE_DEPTH : Nat := 20

/-- Purely structural binary trie indexed by LSB-first bits of a `Nat`. -/
inductive StructTrie (α : Type) where
  | leaf
  | node (val : Option α) (left right : StructTrie α)

namespace StructTrie

/-- Structural `O(log N)` lookup (terminates structurally on `t`). -/
def get {α : Type} : StructTrie α → Nat → Option α
  | .leaf, _ => none
  | .node v l r, i =>
    if i == 0 then v
    else if i % 2 == 0 then l.get (i / 2)
    else r.get (i / 2)

/-- Structural `O(log N)` lookup with default value. -/
def getD {α : Type} (t : StructTrie α) (i : Nat) (d : α) : α :=
  (t.get i).getD d

/-- Structural insertion with fixed bit depth `fuel` (no `WellFounded`). -/
def setAux {α : Type} : Nat → StructTrie α → Nat → α → StructTrie α
  | 0, t, _, a =>
    match t with
    | .leaf => .node (some a) .leaf .leaf
    | .node _ l r => .node (some a) l r
  | fuel + 1, t, i, a =>
    if i == 0 then
      match t with
      | .leaf => .node (some a) .leaf .leaf
      | .node _ l r => .node (some a) l r
    else if i % 2 == 0 then
      match t with
      | .leaf => .node none (setAux fuel .leaf (i / 2) a) .leaf
      | .node v l r => .node v (setAux fuel l (i / 2) a) r
    else
      match t with
      | .leaf => .node none .leaf (setAux fuel .leaf (i / 2) a)
      | .node v l r => .node v l (setAux fuel r (i / 2) a)

/-- Insert `(i, a)` into `t` (exact for all `i < 2 ^ STR_TRIE_DEPTH`). -/
def set {α : Type} (t : StructTrie α) (i : Nat) (a : α) : StructTrie α :=
  setAux STR_TRIE_DEPTH t i a

theorem get_leaf {α : Type} (i : Nat) : (StructTrie.leaf : StructTrie α).get i = none := rfl

private theorem get_setAux {α : Type} :
    ∀ (fuel : Nat) (t : StructTrie α) (i j : Nat) (a : α),
      i < 2 ^ fuel →
      (setAux fuel t i a).get j = if j = i then some a else t.get j
  | 0, t, i, j, a, hi => by
    have hi0 : i = 0 := by simp at hi; exact hi
    subst hi0
    unfold setAux
    cases t with
    | leaf =>
      unfold get
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp [hj0, get_leaf]
    | node v l r =>
      unfold get
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp [hj0]
  | fuel + 1, t, i, j, a, hi => by
    unfold setAux
    by_cases hi0 : i = 0
    · subst hi0
      simp only [beq_self_eq_true, ↓reduceIte]
      cases t with
      | leaf =>
        unfold get
        by_cases hj0 : j = 0
        · subst hj0; simp
        · simp [hj0, get_leaf]
      | node v l r =>
        unfold get
        by_cases hj0 : j = 0
        · subst hj0; simp
        · simp [hj0]
    · have hi0b : (i == 0) = false := beq_false_of_ne hi0
      simp only [hi0b, Bool.false_eq_true, ↓reduceIte]
      have hdiv : i / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      by_cases hmod : i % 2 = 0
      · simp only [hmod, beq_self_eq_true, ↓reduceIte]
        cases t with
        | leaf =>
          unfold get
          by_cases hj0 : j = 0
          · subst hj0; have hne : (0 : Nat) ≠ i := Ne.symm hi0; simp [hne]
          · have hj0b : (j == 0) = false := beq_false_of_ne hj0
            simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
            by_cases hjmod : j % 2 = 0
            · simp only [hjmod, beq_self_eq_true, ↓reduceIte]
              rw [get_setAux fuel .leaf (i / 2) (j / 2) a hdiv, get_leaf]
              have hiff : (j / 2 = i / 2) ↔ (j = i) := by omega
              by_cases heq : j = i
              · simp [heq]
              · have hne : j / 2 ≠ i / 2 := mt hiff.mp heq
                simp [heq, hne]
            · have hjmodb : (j % 2 == 0) = false := beq_false_of_ne hjmod
              have hne : j ≠ i := by omega
              simp [hjmodb, hne, get_leaf]
        | node v l r =>
          unfold get
          by_cases hj0 : j = 0
          · subst hj0; have hne : (0 : Nat) ≠ i := Ne.symm hi0; simp [hne]
          · have hj0b : (j == 0) = false := beq_false_of_ne hj0
            simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
            by_cases hjmod : j % 2 = 0
            · simp only [hjmod, beq_self_eq_true, ↓reduceIte]
              rw [get_setAux fuel l (i / 2) (j / 2) a hdiv]
              have hiff : (j / 2 = i / 2) ↔ (j = i) := by omega
              by_cases heq : j = i
              · simp [heq]
              · have hne : j / 2 ≠ i / 2 := mt hiff.mp heq
                simp [heq, hne]
            · have hjmodb : (j % 2 == 0) = false := beq_false_of_ne hjmod
              have hne : j ≠ i := by omega
              simp [hjmodb, hne]
      · have hmodb : (i % 2 == 0) = false := beq_false_of_ne hmod
        simp only [hmodb, Bool.false_eq_true, ↓reduceIte]
        cases t with
        | leaf =>
          unfold get
          by_cases hj0 : j = 0
          · subst hj0; have hne : (0 : Nat) ≠ i := Ne.symm hi0; simp [hne]
          · have hj0b : (j == 0) = false := beq_false_of_ne hj0
            simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
            by_cases hjmod : j % 2 = 0
            · have hne : j ≠ i := by omega
              simp [hjmod, hne, get_leaf]
            · have hjmodb : (j % 2 == 0) = false := beq_false_of_ne hjmod
              simp only [hjmodb, Bool.false_eq_true, ↓reduceIte]
              rw [get_setAux fuel .leaf (i / 2) (j / 2) a hdiv, get_leaf]
              have hiff : (j / 2 = i / 2) ↔ (j = i) := by omega
              by_cases heq : j = i
              · simp [heq]
              · have hne : j / 2 ≠ i / 2 := mt hiff.mp heq
                simp [heq, hne]
        | node v l r =>
          unfold get
          by_cases hj0 : j = 0
          · subst hj0; have hne : (0 : Nat) ≠ i := Ne.symm hi0; simp [hne]
          · have hj0b : (j == 0) = false := beq_false_of_ne hj0
            simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
            by_cases hjmod : j % 2 = 0
            · have hne : j ≠ i := by omega
              simp [hjmod, hne]
            · have hjmodb : (j % 2 == 0) = false := beq_false_of_ne hjmod
              simp only [hjmodb, Bool.false_eq_true, ↓reduceIte]
              rw [get_setAux fuel r (i / 2) (j / 2) a hdiv]
              have hiff : (j / 2 = i / 2) ↔ (j = i) := by omega
              by_cases heq : j = i
              · simp [heq]
              · have hne : j / 2 ≠ i / 2 := mt hiff.mp heq
                simp [heq, hne]

theorem get_set {α : Type} (t : StructTrie α) (i j : Nat) (a : α)
    (hi : i < 2 ^ STR_TRIE_DEPTH) :
    (t.set i a).get j = if j = i then some a else t.get j :=
  get_setAux STR_TRIE_DEPTH t i j a hi

end StructTrie

/-! ### Balanced Chunk Tree (`SegTree`) for Shallow Kernel Stack Depth (`O(log(N/B) + B)`) -/

/-- Balanced binary chunk tree whose leaves hold small `List α` slices (e.g. `64`–`256` items).
Evaluating `SegTree`-structured traversals in Lean 4's kernel uses `O(log(N/B) + B)` stack depth
instead of `O(N)`, avoiding `maxRecDepth` failures on 10,000–30,000+ node shipped circuits. -/
inductive SegTree (α : Type) where
  | leaf (xs : List α)
  | node (l r : SegTree α)
  deriving Repr, Inhabited

namespace SegTree

/-- Linearize a `SegTree` into a flat `List α` (specification bridge; never reduced on large trees
during kernel checking when `c.graph` wraps `⟨tr.flatten⟩`). -/
def flatten {α : Type} : SegTree α → List α
  | .leaf xs => xs
  | .node l r => l.flatten ++ r.flatten

/-- Total element count (`O(log(N/B) + B)` stack depth). -/
def length {α : Type} : SegTree α → Nat
  | .leaf xs => xs.length
  | .node l r => l.length + r.length

theorem length_eq_flatten_length {α : Type} :
    ∀ t : SegTree α, t.length = t.flatten.length
  | .leaf _ => rfl
  | .node l r => by
    simp [length, flatten, length_eq_flatten_length l, length_eq_flatten_length r]

/-- Balanced emptiness test (`O(log(N/B))` stack depth). -/
def isEmpty {α : Type} : SegTree α → Bool
  | .leaf xs => xs.isEmpty
  | .node l r => l.isEmpty && r.isEmpty

theorem isEmpty_eq_flatten_isEmpty {α : Type} :
    ∀ t : SegTree α, t.isEmpty = t.flatten.isEmpty
  | .leaf _ => rfl
  | .node l r => by
    simp only [isEmpty, flatten, isEmpty_eq_flatten_isEmpty l, isEmpty_eq_flatten_isEmpty r]
    cases l.flatten <;> simp

/-- Balanced universal predicate check (`O(log(N/B) + B)` stack depth). -/
def all {α : Type} (p : α → Bool) : SegTree α → Bool
  | .leaf xs => xs.all p
  | .node l r => l.all p && r.all p

theorem all_eq_flatten_all {α : Type} (p : α → Bool) :
    ∀ t : SegTree α, t.all p = t.flatten.all p
  | .leaf _ => rfl
  | .node l r => by
    simp [all, flatten, List.all_append, all_eq_flatten_all p l, all_eq_flatten_all p r]

/-- Balanced left fold (`O(log(N/B) + B)` stack depth). -/
def foldl {α β : Type} (f : β → α → β) : β → SegTree α → β
  | acc, .leaf xs => xs.foldl f acc
  | acc, .node l r => r.foldl f (l.foldl f acc)

theorem foldl_eq_flatten_foldl {α β : Type} (f : β → α → β) :
    ∀ (t : SegTree α) (acc : β), t.foldl f acc = t.flatten.foldl f acc
  | .leaf _, _ => rfl
  | .node l r, acc => by
    simp [foldl, flatten, List.foldl_append, foldl_eq_flatten_foldl f l, foldl_eq_flatten_foldl f r]

end SegTree

/-! ## Section 2: Per-Circuit `O(N log N)` Structural & Degree Certificate -/

/-- Compact scalar summary of one `KeyCircuit`, verified in `O(|c| log |c|)` per circuit and
consumed in `O(C)` by key-level checks (`trailerOk`, `admissible`, `pinningOk`, `tensorKeyOk`,
`claimLenOk`). -/
structure CircuitSummary where
  mainWidth : Nat
  preprocessedWidth : Nat
  preprocessedHeight : Nat
  maxConstraintDegree : Nat
  lookupGroupSize : Nat
  quotientDegree : Nat
  stage2Width : Nat
  constraintCount : Nat
  lookupCount : Nat
  maxLookupArgs : Nat
  userMaxDeg : Nat
  maxAffA : Nat
  maxAffB : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Structural `List`-based check for `Lookup` wire widths. -/
def lookupWireOkFast (l : Lookup) : Bool :=
  decide (l.multiplicity < 65536) && decide (l.args.size < 65536) &&
    l.args.toList.all (· < 65536)

/-- Structural `List`-based check for `KeyCircuit.wireOk`. -/
def wireOkCircuitFast (c : KeyCircuit) : Bool :=
  decide (c.mainWidth < 65536) && decide (c.preprocessedWidth < 65536)
    && decide (c.preprocessedHeight < 4294967296) && decide (c.maxConstraintDegree < 65536)
    && decide (c.lookupGroupSize < 256) && decide (c.lookupPrefixLen < 65536)
    && decide (c.graph.nodes.size < 65536) && c.graph.nodes.toList.all nodeWireOk
    && decide (c.graph.zeros.size < 65536) && c.graph.zeros.toList.all (· < 65536)
    && decide (c.graph.lookups.size < 65536) && c.graph.lookups.toList.all lookupWireOkFast

private theorem array_all_eq_toList_all {α : Type} (arr : Array α) (p : α → Bool) :
    arr.all p = arr.toList.all p := by
  cases h : arr.toList.all p
  · cases h2 : arr.all p
    · rfl
    · rw [Array.all_eq_true_iff_forall_mem] at h2
      have : arr.toList.all p = true :=
        List.all_eq_true.mpr fun x hx => h2 x (Array.mem_toList_iff.mp hx)
      rw [this] at h; cases h
  · rw [List.all_eq_true] at h
    exact Array.all_eq_true_iff_forall_mem.mpr fun x hx => h x (Array.mem_toList_iff.mpr hx)

theorem wireOkCircuit_of_fast {c : KeyCircuit} (h : wireOkCircuitFast c = true) :
    c.wireOk = true := by
  have hlk : lookupWireOkFast = lookupWireOk := funext fun l => by
    unfold lookupWireOkFast lookupWireOk
    rw [array_all_eq_toList_all]
  unfold wireOkCircuitFast at h
  unfold KeyCircuit.wireOk
  rw [array_all_eq_toList_all, array_all_eq_toList_all, array_all_eq_toList_all, ← hlk]
  exact h

/-- Node is valid inside the lookup prefix (no public value, row selector, or stage-2 column). -/
def isLookupPrefixNode : Node Goldilocks → Bool
  | .pub _ | .isFirstRow | .isLastRow | .isTransition => false
  | .var col => col.source != .stage2
  | _ => true

/-- Node reads neither a stage-2 column nor a public value (`Admissible.nodeIsPlain`). -/
def isPlainNodeFast : Node Goldilocks → Bool
  | .var col => col.source != .stage2
  | .pub _ => false
  | _ => true

/-- Single-pass `O(N log N)` sweep over `nodes : List (Node Goldilocks)` computing:
- `affTrie : StructTrie (Nat × Nat)` mapping each node `i` to `(d_i, t_i)` where `d_i` is the exact
  `Wire.recomputeDegrees?` degree and `t_i` is the `isTransition` degree bound,
- `(maxA, maxB)` = `(max_i d_i, max_i t_i)`.
Fails (`none`) if any operand is not `< i` or any `d` exceeds `maxNodeDegree`. -/
def sweepAffDegAux :
    List (Node Goldilocks) → Nat → StructTrie (Nat × Nat) → Nat → Nat →
      Option (StructTrie (Nat × Nat) × Nat × Nat)
  | [], _, t, maxA, maxB => some (t, maxA, maxB)
  | nd :: rest, i, t, maxA, maxB =>
    let pair? : Option (Nat × Nat) := match nd with
      | .const _ | .pub _ => some (0, 0)
      | .isTransition => some (0, 1)
      | .var _ | .isFirstRow | .isLastRow => some (1, 0)
      | .add a b | .sub a b =>
        match t.get a, t.get b with
        | some (da, ta), some (db, tb) => some (max da db, max ta tb)
        | _, _ => none
      | .mul a b =>
        match t.get a, t.get b with
        | some (da, ta), some (db, tb) =>
          if da + db ≤ maxNodeDegree then some (da + db, ta + tb) else none
        | _, _ => none
      | .neg a => t.get a
    match pair? with
    | none => none
    | some (d, tb) =>
      sweepAffDegAux rest (i + 1) (t.set i (d, tb)) (max maxA d) (max maxB tb)

/-- Run `sweepAffDegAux` on `nodes.toList` when `nodes.size ≤ 2 ^ STR_TRIE_DEPTH`. -/
def sweepAffDegFast (nodes : List (Node Goldilocks)) :
    Option (StructTrie (Nat × Nat) × Nat × Nat) :=
  if nodes.length ≤ 2 ^ STR_TRIE_DEPTH then
    sweepAffDegAux nodes 0 .leaf 0 0
  else none

private theorem sweepAffDegAux_inv :
    ∀ (ns : List (Node Goldilocks)) (accDegs : Array Nat)
      (accSweep : Array Nat) (dcol dsel : Nat)
      (t : StructTrie (Nat × Nat)) (maxA maxB : Nat)
      (tOut : StructTrie (Nat × Nat)) (maxAOut maxBOut : Nat),
      dsel ≤ dcol →
      accDegs.size + ns.length ≤ 2 ^ STR_TRIE_DEPTH →
      accSweep.size = accDegs.size →
      (∀ j, t.get j = none ↔ accDegs.size ≤ j) →
      (∀ j (hj : j < accDegs.size),
        ∃ tb, t.get j = some (accDegs[j], tb) ∧
          accDegs[j] ≤ maxA ∧ tb ≤ maxB ∧
          accSweep.getD j 0 ≤ accDegs[j] * dcol + tb) →
      sweepAffDegAux ns accDegs.size t maxA maxB = some (tOut, maxAOut, maxBOut) →
      ∃ (degsOut : Array Nat),
        ns.foldlM (init := accDegs) (fun degs nd => do
          let d ← match nd with
            | .const _ | .pub _ | .isTransition => some 0
            | .var _ | .isFirstRow | .isLastRow => some 1
            | .add a b | .sub a b => do
              let da ← degs[a]?
              let db ← degs[b]?
              some (max da db)
            | .mul a b => do
              let da ← degs[a]?
              let db ← degs[b]?
              if da + db ≤ maxNodeDegree then some (da + db) else none
            | .neg a => degs[a]?
          some (degs.push d)) = some degsOut ∧
        degsOut.size = accDegs.size + ns.length ∧
        (∀ j, tOut.get j = none ↔ degsOut.size ≤ j) ∧
        (∀ j (hj : j < degsOut.size),
          ∃ tb, tOut.get j = some (degsOut[j], tb) ∧
            degsOut[j] ≤ maxAOut ∧ tb ≤ maxBOut ∧
            (ns.foldl (fun buf nd => buf.push (Admissible.nodeDeg dcol dsel buf nd)) accSweep).getD j 0
              ≤ degsOut[j] * dcol + tb) := by
  intro ns
  induction ns with
  | nil =>
    intro accDegs accSweep dcol dsel t maxA maxB tOut maxAOut maxBOut _ _ _ hnone hinv h
    simp only [sweepAffDegAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨accDegs, rfl, by simp, hnone, hinv⟩
  | cons nd rest ih =>
    intro accDegs accSweep dcol dsel t maxA maxB tOut maxAOut maxBOut hds hcap hsz hnone hinv h
    unfold sweepAffDegAux at h
    dsimp only at h
    have hltCap : accDegs.size < 2 ^ STR_TRIE_DEPTH := by simp at hcap; omega
    -- Extract step `(d, tb)` and relate to `accDegs` and `Admissible.nodeDeg`
    have hlookup : ∀ a da ta, t.get a = some (da, ta) →
        ∃ ha : a < accDegs.size, accDegs[a]? = some da ∧
          accSweep.getD a 0 ≤ da * dcol + ta := by
      intro a da ta hget
      have ha : a < accDegs.size := Nat.lt_of_not_ge fun hge => by
        have := (hnone a).mpr hge; rw [this] at hget; cases hget
      obtain ⟨tb', ht', _, _, hsw⟩ := hinv a ha
      rw [ht', Option.some.injEq, Prod.mk.injEq] at hget
      obtain ⟨rfl, rfl⟩ := hget
      exact ⟨ha, by rw [Array.getElem?_eq_getElem ha], hsw⟩
    have hstep :
        ∃ d tb,
          (match nd with
            | .const _ | .pub _ => some (0, 0)
            | .isTransition => some (0, 1)
            | .var _ | .isFirstRow | .isLastRow => some (1, 0)
            | .add a b | .sub a b =>
              match t.get a, t.get b with
              | some (da, ta), some (db, tb) => some (max da db, max ta tb)
              | _, _ => none
            | .mul a b =>
              match t.get a, t.get b with
              | some (da, ta), some (db, tb) =>
                if da + db ≤ maxNodeDegree then some (da + db, ta + tb) else none
              | _, _ => none
            | .neg a => t.get a) = some (d, tb) ∧
          (do
            let d' ← match nd with
              | .const _ | .pub _ | .isTransition => some 0
              | .var _ | .isFirstRow | .isLastRow => some 1
              | .add a b | .sub a b => do
                let da ← accDegs[a]?
                let db ← accDegs[b]?
                some (max da db)
              | .mul a b => do
                let da ← accDegs[a]?
                let db ← accDegs[b]?
                if da + db ≤ maxNodeDegree then some (da + db) else none
              | .neg a => accDegs[a]?
            some (accDegs.push d')) = some (accDegs.push d) ∧
          Admissible.nodeDeg dcol dsel accSweep nd ≤ d * dcol + tb := by
      cases nd with
      | const _ => exact ⟨0, 0, rfl, rfl, by simp [Admissible.nodeDeg]⟩
      | pub _ => exact ⟨0, 0, rfl, rfl, by simp [Admissible.nodeDeg]⟩
      | isTransition => exact ⟨0, 1, rfl, rfl, by simp [Admissible.nodeDeg]⟩
      | var _ => exact ⟨1, 0, rfl, rfl, by simp [Admissible.nodeDeg]⟩
      | isFirstRow => exact ⟨1, 0, rfl, rfl, by simp [Admissible.nodeDeg, hds]⟩
      | isLastRow => exact ⟨1, 0, rfl, rfl, by simp [Admissible.nodeDeg, hds]⟩
      | add a b =>
        cases hta : t.get a with
        | none => simp [hta] at h
        | some pa =>
          cases htb : t.get b with
          | none => simp [hta, htb] at h
          | some pb =>
            obtain ⟨_, hda, hswa⟩ := hlookup a pa.1 pa.2 hta
            obtain ⟨_, hdb, hswb⟩ := hlookup b pb.1 pb.2 htb
            refine ⟨max pa.1 pb.1, max pa.2 pb.2, by simp [hta, htb], by simp [hda, hdb], ?_⟩
            simp only [Admissible.nodeDeg]
            have h1 : pa.1 * dcol + pa.2 ≤ max pa.1 pb.1 * dcol + max pa.2 pb.2 :=
              Nat.add_le_add (Nat.mul_le_mul_right dcol (Nat.le_max_left _ _)) (Nat.le_max_left _ _)
            have h2 : pb.1 * dcol + pb.2 ≤ max pa.1 pb.1 * dcol + max pa.2 pb.2 :=
              Nat.add_le_add (Nat.mul_le_mul_right dcol (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
            exact Nat.max_le.mpr ⟨Nat.le_trans hswa h1, Nat.le_trans hswb h2⟩
      | sub a b =>
        cases hta : t.get a with
        | none => simp [hta] at h
        | some pa =>
          cases htb : t.get b with
          | none => simp [hta, htb] at h
          | some pb =>
            obtain ⟨_, hda, hswa⟩ := hlookup a pa.1 pa.2 hta
            obtain ⟨_, hdb, hswb⟩ := hlookup b pb.1 pb.2 htb
            refine ⟨max pa.1 pb.1, max pa.2 pb.2, by simp [hta, htb], by simp [hda, hdb], ?_⟩
            simp only [Admissible.nodeDeg]
            have h1 : pa.1 * dcol + pa.2 ≤ max pa.1 pb.1 * dcol + max pa.2 pb.2 :=
              Nat.add_le_add (Nat.mul_le_mul_right dcol (Nat.le_max_left _ _)) (Nat.le_max_left _ _)
            have h2 : pb.1 * dcol + pb.2 ≤ max pa.1 pb.1 * dcol + max pa.2 pb.2 :=
              Nat.add_le_add (Nat.mul_le_mul_right dcol (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
            exact Nat.max_le.mpr ⟨Nat.le_trans hswa h1, Nat.le_trans hswb h2⟩
      | mul a b =>
        cases hta : t.get a with
        | none => simp [hta] at h
        | some pa =>
          cases htb : t.get b with
          | none => simp [hta, htb] at h
          | some pb =>
            by_cases hle : pa.1 + pb.1 ≤ maxNodeDegree
            · obtain ⟨_, hda, hswa⟩ := hlookup a pa.1 pa.2 hta
              obtain ⟨_, hdb, hswb⟩ := hlookup b pb.1 pb.2 htb
              refine ⟨pa.1 + pb.1, pa.2 + pb.2, by simp [hta, htb, hle],
                by simp [hda, hdb, hle], ?_⟩
              simp only [Admissible.nodeDeg, Nat.add_mul]
              omega
            · simp [hta, htb, hle] at h
      | neg a =>
        cases hta : t.get a with
        | none => simp [hta] at h
        | some pa =>
          obtain ⟨_, hda, hswa⟩ := hlookup a pa.1 pa.2 hta
          exact ⟨pa.1, pa.2, by simp [hta], by simp [hda], by simpa [Admissible.nodeDeg] using hswa⟩
    obtain ⟨d, tb, hpairEq, hdegEq, hswLe⟩ := hstep
    rw [hpairEq] at h
    dsimp only at h
    have hnext := ih (accDegs.push d) (accSweep.push (Admissible.nodeDeg dcol dsel accSweep nd))
      dcol dsel (t.set accDegs.size (d, tb)) (max maxA d) (max maxB tb) tOut maxAOut maxBOut
      hds (by simp at hcap ⊢; omega) (by simp [hsz])
      (fun j => by
        rw [StructTrie.get_set t accDegs.size j (d, tb) hltCap]
        by_cases hj : j = accDegs.size
        · subst hj; simp
        · simp only [hj, ↓reduceIte, Array.size_push]
          rw [hnone j]; omega)
      (fun j hj => by
        rw [StructTrie.get_set t accDegs.size j (d, tb) hltCap]
        simp only [Array.size_push] at hj
        by_cases hjeq : j = accDegs.size
        · subst hjeq
          refine ⟨tb, by simp,
            by rw [Array.getElem_push_eq]; exact Nat.le_max_right _ _,
            Nat.le_max_right _ _, ?_⟩
          have hltPush : accDegs.size < (accSweep.push (Admissible.nodeDeg dcol dsel accSweep nd)).size := by
            simp [hsz]
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltPush, Option.getD_some]
          have heqIdx : (accSweep.push (Admissible.nodeDeg dcol dsel accSweep nd))[accDegs.size]'hltPush =
              Admissible.nodeDeg dcol dsel accSweep nd := by
            simp [← hsz]
          rw [heqIdx, Array.getElem_push_eq]
          exact hswLe
        · have hjlt : j < accDegs.size := by omega
          obtain ⟨tb', ht', hdLe, htLe, hsw'⟩ := hinv j hjlt
          refine ⟨tb', by simp [hjeq, ht', Array.getElem_push_lt hjlt],
            by rw [Array.getElem_push_lt hjlt]; exact Nat.le_trans hdLe (Nat.le_max_left _ _),
            Nat.le_trans htLe (Nat.le_max_left _ _), ?_⟩
          have hjltS : j < accSweep.size := by omega
          have hjltP : j < (accSweep.push (Admissible.nodeDeg dcol dsel accSweep nd)).size := by
            simp; omega
          have hgetS : (accSweep.push (Admissible.nodeDeg dcol dsel accSweep nd)).getD j 0 =
              accSweep.getD j 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjltP, Option.getD_some,
              Array.getElem_push_lt hjltS,
              Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjltS, Option.getD_some]
          rw [hgetS, Array.getElem_push_lt hjlt]
          exact hsw')
      (by simpa [Array.size_push] using h)
    obtain ⟨degsOut, hfoldM, hszOut, hnoneOut, hinvOut⟩ := hnext
    refine ⟨degsOut, ?_, by simp at hszOut ⊢; omega, hnoneOut, ?_⟩
    · rw [List.foldlM_cons]
      change Option.bind _ _ = some degsOut
      rw [hdegEq]
      exact hfoldM
    · simpa [List.foldl_cons] using hinvOut

/-- Soundness of `sweepAffDegFast`: gives exact `Wire.recomputeDegrees?` AND the uniform affine
degree bound for `Admissible.sweepDeg dcol dsel` at EVERY `dsel ≤ dcol`. -/
theorem sweepAffDegFast_spec {nodes : Array (Node Goldilocks)}
    {tOut : StructTrie (Nat × Nat)} {maxA maxB : Nat}
    (h : sweepAffDegFast nodes.toList = some (tOut, maxA, maxB)) :
    ∃ degs : Array Nat,
      Wire.recomputeDegrees? nodes = some degs ∧
      degs.size = nodes.size ∧
      (∀ j, tOut.get j = none ↔ degs.size ≤ j) ∧
      (∀ dcol dsel, dsel ≤ dcol → ∀ j (hj : j < degs.size),
        ∃ tb, tOut.get j = some (degs[j], tb) ∧
          degs[j] ≤ maxA ∧ tb ≤ maxB ∧
          (Admissible.sweepDeg dcol dsel nodes).getD j 0 ≤ degs[j] * dcol + tb) := by
  unfold sweepAffDegFast at h
  split at h
  · rename_i hcap
    have hrun := fun dcol dsel (hds : dsel ≤ dcol) =>
      sweepAffDegAux_inv nodes.toList #[] #[] dcol dsel .leaf 0 0 tOut maxA maxB
        hds (by simpa using hcap) rfl
        (fun j => by simp [StructTrie.get_leaf])
        (fun j hj => by simp at hj) h
    obtain ⟨degs, hfm, hsz, hnone, _⟩ := hrun 0 0 (Nat.le_refl 0)
    have hrecomp : Wire.recomputeDegrees? nodes = some degs := by
      unfold Wire.recomputeDegrees?
      rw [← Array.foldlM_toList]
      exact hfm
    refine ⟨degs, hrecomp, by simpa using hsz, hnone, fun dcol dsel hds j hj => ?_⟩
    obtain ⟨degs', hfm', _, _, hinv'⟩ := hrun dcol dsel hds
    have hdeq : degs' = degs := by
      rw [hfm] at hfm'; exact (Option.some.inj hfm').symm
    subst hdeq
    have hsw : Admissible.sweepDeg dcol dsel nodes =
        nodes.toList.foldl (fun buf nd => buf.push (Admissible.nodeDeg dcol dsel buf nd)) #[] := by
      unfold Admissible.sweepDeg
      rw [← Array.foldl_toList]
    rw [hsw]
    exact hinv' j hj
  · cases h

/-- For a prefix of `nodes` containing no `.isTransition`, every node `j < prefLen` has `tb = 0`
in `tOut` (so its true degree at `dcol = dsel = d` is at most `degs[j] * d`). -/
private theorem sweepAffDegAux_prefix_tb_zero :
    ∀ (ns : List (Node Goldilocks)) (idx prefLen : Nat)
      (t : StructTrie (Nat × Nat)) (maxA maxB : Nat)
      (tOut : StructTrie (Nat × Nat)) (maxAOut maxBOut : Nat),
      idx + ns.length ≤ 2 ^ STR_TRIE_DEPTH →
      (∀ j < min idx prefLen, ∀ d tb, t.get j = some (d, tb) → tb = 0) →
      (∀ j, t.get j = none ↔ idx ≤ j) →
      (∀ k, k < ns.length → idx + k < prefLen → ns[k]! ≠ .isTransition) →
      sweepAffDegAux ns idx t maxA maxB = some (tOut, maxAOut, maxBOut) →
      ∀ j < min (idx + ns.length) prefLen, ∀ d tb, tOut.get j = some (d, tb) → tb = 0 := by
  intro ns
  induction ns with
  | nil =>
    intro idx prefLen t maxA maxB tOut maxAOut maxBOut _ htb _ _ h
    simp only [sweepAffDegAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simpa using htb
  | cons nd rest ih =>
    intro idx prefLen t maxA maxB tOut maxAOut maxBOut hcap htb hnone hnoT h
    unfold sweepAffDegAux at h
    dsimp only at h
    have hltCap : idx < 2 ^ STR_TRIE_DEPTH := by simp at hcap; omega
    -- Extract step pair `(d, tb)` and prove `idx < prefLen → tb = 0`
    have hstep : ∃ d tb,
        (match nd with
          | .const _ | .pub _ => some (0, 0)
          | .isTransition => some (0, 1)
          | .var _ | .isFirstRow | .isLastRow => some (1, 0)
          | .add a b | .sub a b =>
            match t.get a, t.get b with
            | some (da, ta), some (db, tb) => some (max da db, max ta tb)
            | _, _ => none
          | .mul a b =>
            match t.get a, t.get b with
            | some (da, ta), some (db, tb) =>
              if da + db ≤ maxNodeDegree then some (da + db, ta + tb) else none
            | _, _ => none
          | .neg a => t.get a) = some (d, tb) ∧
        (idx < prefLen → tb = 0) := by
      have hltIdx : ∀ a p, t.get a = some p → a < idx := fun a p hget =>
        Nat.lt_of_not_ge fun hge => by have := (hnone a).mpr hge; rw [this] at hget; cases hget
      cases nd with
      | const _ => exact ⟨0, 0, rfl, fun _ => rfl⟩
      | pub _ => exact ⟨0, 0, rfl, fun _ => rfl⟩
      | var _ => exact ⟨1, 0, rfl, fun _ => rfl⟩
      | isFirstRow => exact ⟨1, 0, rfl, fun _ => rfl⟩
      | isLastRow => exact ⟨1, 0, rfl, fun _ => rfl⟩
      | isTransition =>
        refine ⟨0, 1, rfl, fun hlt => ?_⟩
        have hne := hnoT 0 (by simp) (by omega)
        simp at hne
      | add a b =>
        cases hta : t.get a with
        | none => simp [hta] at h
        | some pa =>
          cases htb' : t.get b with
          | none => simp [hta, htb'] at h
          | some pb =>
            refine ⟨max pa.1 pb.1, max pa.2 pb.2, by simp [hta, htb'], fun hlt => ?_⟩
            have ha := htb a (by have := hltIdx a pa hta; omega) pa.1 pa.2 hta
            have hb := htb b (by have := hltIdx b pb htb'; omega) pb.1 pb.2 htb'
            simp [ha, hb]
      | sub a b =>
        cases hta : t.get a with
        | none => simp [hta] at h
        | some pa =>
          cases htb' : t.get b with
          | none => simp [hta, htb'] at h
          | some pb =>
            refine ⟨max pa.1 pb.1, max pa.2 pb.2, by simp [hta, htb'], fun hlt => ?_⟩
            have ha := htb a (by have := hltIdx a pa hta; omega) pa.1 pa.2 hta
            have hb := htb b (by have := hltIdx b pb htb'; omega) pb.1 pb.2 htb'
            simp [ha, hb]
      | mul a b =>
        cases hta : t.get a with
        | none => simp [hta] at h
        | some pa =>
          cases htb' : t.get b with
          | none => simp [hta, htb'] at h
          | some pb =>
            by_cases hle : pa.1 + pb.1 ≤ maxNodeDegree
            · refine ⟨pa.1 + pb.1, pa.2 + pb.2, by simp [hta, htb', hle], fun hlt => ?_⟩
              have ha := htb a (by have := hltIdx a pa hta; omega) pa.1 pa.2 hta
              have hb := htb b (by have := hltIdx b pb htb'; omega) pb.1 pb.2 htb'
              simp [ha, hb]
            · simp [hta, htb', hle] at h
      | neg a =>
        cases hta : t.get a with
        | none => simp [hta] at h
        | some pa =>
          refine ⟨pa.1, pa.2, by simp [hta], fun hlt => ?_⟩
          exact htb a (by have := hltIdx a pa hta; omega) pa.1 pa.2 hta
    obtain ⟨d, tb, hpairEq, htbZero⟩ := hstep
    rw [hpairEq] at h
    dsimp only at h
    have hrec := ih (idx + 1) prefLen (t.set idx (d, tb)) (max maxA d) (max maxB tb)
      tOut maxAOut maxBOut (by simp at hcap; omega)
      (fun j hj d' tb' hget => by
        rw [StructTrie.get_set t idx j (d, tb) hltCap] at hget
        by_cases hjeq : j = idx
        · subst hjeq
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hget
          rw [← hget.2]
          exact htbZero (by omega)
        · simp only [hjeq, ↓reduceIte] at hget
          exact htb j (by omega) d' tb' hget)
      (fun j => by
        rw [StructTrie.get_set t idx j (d, tb) hltCap]
        by_cases hjeq : j = idx
        · subst hjeq; simp
        · simp only [hjeq, ↓reduceIte]; rw [hnone j]; omega)
      (fun k hk hlt => by
        have := hnoT (k + 1) (by simp; omega) (by omega)
        simpa using this)
      h
    intro j hj d' tb' hget
    exact hrec j (by simp at hj ⊢; omega) d' tb' hget

/-! ### `O(N)` `contextsOk` & Plain-Prefix Proofs -/

/-- Structural `List`-based lookup-prefix context check on the first `n` nodes. -/
def prefixCtxOkList : Nat → List (Node Goldilocks) → Bool
  | 0, _ => true
  | _, [] => true
  | n + 1, nd :: rest => isLookupPrefixNode nd && prefixCtxOkList n rest

private theorem prefixCtxOkList_spec :
    ∀ (n : Nat) (ns : List (Node Goldilocks)),
      prefixCtxOkList n ns = true →
      ∀ id < n, ∀ nd, ns[id]? = some nd → isLookupPrefixNode nd = true
  | 0, _, _, id, hid, _, _ => by omega
  | _ + 1, [], _, id, _, nd, hget => by simp at hget
  | n + 1, nd0 :: rest, h, id, hid, nd, hget => by
    simp only [prefixCtxOkList, Bool.and_eq_true] at h
    cases id with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget; exact h.1
    | succ id' =>
      simp only [List.getElem?_cons_succ] at hget
      exact prefixCtxOkList_spec n rest h.2 id' (by omega) nd hget

private theorem list_forIn_always_yield {α β : Type} (L : List α) (init : β)
    (f : α → β → Id (ForInStep β)) (P : β → Prop)
    (hinit : P init)
    (hstep : ∀ x ∈ L, ∀ s, P s → ∃ s', f x s = .yield s' ∧ P s') :
    P (forIn (m := Id) L init f).run := by
  induction L generalizing init with
  | nil => simpa using hinit
  | cons x xs ih =>
    rw [List.forIn_cons]
    obtain ⟨s', hfx, hPs'⟩ := hstep x (List.mem_cons_self ..) init hinit
    rw [hfx]
    exact ih s' hPs' (fun y hy => hstep y (List.mem_cons_of_mem _ hy))

private theorem contextsOk_of_plain {c : KeyCircuit}
    (hpref : prefixCtxOkList c.lookupPrefixLen c.graph.nodes.toList = true)
    (hplain : c.graph.nodes.toList.all isPlainNodeFast = true) :
    c.contextsOk = true := by
  have hplainAll : ∀ (id : Nat) nd, c.graph.nodes[id]? = some nd → isPlainNodeFast nd = true := by
    intro id nd hget
    rw [← Array.getElem?_toList] at hget
    exact List.all_eq_true.mp hplain nd (List.mem_of_getElem? hget)
  have hprefAll : ∀ id < c.lookupPrefixLen, ∀ nd,
      c.graph.nodes[id]? = some nd → isLookupPrefixNode nd = true := by
    intro id hid nd hget
    rw [← Array.getElem?_toList] at hget
    exact prefixCtxOkList_spec c.lookupPrefixLen c.graph.nodes.toList hpref id hid nd hget
  unfold KeyCircuit.contextsOk
  dsimp only
  have hsz1 : [:c.lookupPrefixLen].size = c.lookupPrefixLen := by simp [Std.Legacy.Range.size]
  have hsz2 : [:c.graph.nodes.size].size = c.graph.nodes.size := by simp [Std.Legacy.Range.size]
  rw [Id.run_bind, Std.Legacy.Range.forIn_eq_forIn_range', hsz1]
  have hst1 : [:c.lookupPrefixLen].start = 0 := rfl
  have hstp1 : [:c.lookupPrefixLen].step = 1 := rfl
  rw [hst1, hstp1]
  have hloop1 :
      (forIn (m := Id) (List.range' 0 c.lookupPrefixLen 1) ((none : Option Bool), PUnit.unit)
        (fun (id : Nat) (_ : Option Bool × PUnit) =>
          match c.graph.nodes[id]? with
          | some (Node.pub _) | some Node.isFirstRow | some Node.isLastRow | some Node.isTransition =>
            pure (ForInStep.done (some false, PUnit.unit))
          | some (Node.var col) =>
            if col.source == .stage2 then pure (ForInStep.done (some false, PUnit.unit))
            else pure (ForInStep.yield (none, PUnit.unit))
          | _ => pure (ForInStep.yield (none, PUnit.unit)))).run.1 = none := by
    refine list_forIn_always_yield _ _ _ (fun (s : Option Bool × PUnit) => s.1 = none) rfl ?_
    intro id hid s _
    have hidLt : id < c.lookupPrefixLen := by
      have := List.mem_range'_1.mp hid; omega
    cases hnd : c.graph.nodes[id]? with
    | none => exact ⟨(none, PUnit.unit), rfl, rfl⟩
    | some nd =>
      have hok := hprefAll id hidLt nd hnd
      cases nd with
      | const _ => exact ⟨(none, PUnit.unit), rfl, rfl⟩
      | var col =>
        have hne : (col.source == .stage2) = false := by
          simp only [isLookupPrefixNode, bne_iff_ne, ne_eq] at hok
          exact beq_false_of_ne hok
        exact ⟨(none, PUnit.unit), by simp [hne]; rfl, rfl⟩
      | pub _ => simp [isLookupPrefixNode] at hok
      | isFirstRow => simp [isLookupPrefixNode] at hok
      | isLastRow => simp [isLookupPrefixNode] at hok
      | isTransition => simp [isLookupPrefixNode] at hok
      | add _ _ => exact ⟨(none, PUnit.unit), rfl, rfl⟩
      | sub _ _ => exact ⟨(none, PUnit.unit), rfl, rfl⟩
      | mul _ _ => exact ⟨(none, PUnit.unit), rfl, rfl⟩
      | neg _ => exact ⟨(none, PUnit.unit), rfl, rfl⟩
  suffices hL1 : (forIn (m := Id) (List.range' 0 c.lookupPrefixLen 1) ((none : Option Bool), PUnit.unit) _).run.1 = none by
    rw [hL1]
    dsimp only
    rw [Id.run_bind]
    generalize hR : (forIn (m := Id) c.graph.zeros (Array.replicate c.graph.nodes.size false) _).run = reached
    rw [Id.run_bind, Std.Legacy.Range.forIn_eq_forIn_range', hsz2]
    have hst2 : [:c.graph.nodes.size].start = 0 := rfl
    have hstp2 : [:c.graph.nodes.size].step = 1 := rfl
    rw [hst2, hstp2]
    suffices hL3 : (forIn (m := Id) (List.range' 0 c.graph.nodes.size 1) ((none : Option Bool), reached) _).run.1 = none by
      rw [hL3]
      rfl
    refine list_forIn_always_yield _ _ _ (fun (s : Option Bool × Array Bool) => s.1 = none) rfl ?_
    intro i _ s _
    by_cases hreach : s.2.getD (c.graph.nodes.size - 1 - i) false = true
    · simp only [hreach, ↓reduceIte]
      cases hnd : c.graph.nodes[c.graph.nodes.size - 1 - i]? with
      | none => exact ⟨(none, s.2), rfl, rfl⟩
      | some nd =>
        have hok := hplainAll (c.graph.nodes.size - 1 - i) nd hnd
        cases nd with
        | const _ => exact ⟨(none, s.2), rfl, rfl⟩
        | var col =>
          have hne : (col.source == .stage2) = false := by
            simp only [isPlainNodeFast, bne_iff_ne, ne_eq] at hok
            exact beq_false_of_ne hok
          exact ⟨(none, s.2), by simp [hne]; rfl, rfl⟩
        | pub _ => simp [isPlainNodeFast] at hok
        | isFirstRow => exact ⟨(none, s.2), rfl, rfl⟩
        | isLastRow => exact ⟨(none, s.2), rfl, rfl⟩
        | isTransition => exact ⟨(none, s.2), rfl, rfl⟩
        | add a b => exact ⟨(none, (s.2.set! a true).set! b true), rfl, rfl⟩
        | sub a b => exact ⟨(none, (s.2.set! a true).set! b true), rfl, rfl⟩
        | mul a b => exact ⟨(none, (s.2.set! a true).set! b true), rfl, rfl⟩
        | neg a => exact ⟨(none, s.2.set! a true), rfl, rfl⟩
    · have hrf : s.2.getD (c.graph.nodes.size - 1 - i) false = false :=
        Bool.eq_false_iff.mpr hreach
      exact ⟨(none, s.2), by simp [hrf]; rfl, rfl⟩
  exact hloop1

private theorem plainPrefixLen_go_eq_size_of_all_plain (nodes : Array (Node Goldilocks))
    (hplain : nodes.toList.all isPlainNodeFast = true) (i : Nat) (_hi : i ≤ nodes.size) :
    Admissible.plainPrefixLen.go nodes i = nodes.size := by
  unfold Admissible.plainPrefixLen.go
  by_cases hlt : i < nodes.size
  · simp only [hlt, ↓reduceDIte]
    have hnd : Admissible.nodeIsPlain nodes[i] = true := by
      have hmem : nodes[i] ∈ nodes.toList :=
        Array.mem_toList_iff.mpr (Array.getElem_mem hlt)
      have hp := List.all_eq_true.mp hplain nodes[i] hmem
      cases h : nodes[i] <;> simp only [isPlainNodeFast, Admissible.nodeIsPlain, h] at hp ⊢ <;> exact hp
    simp only [hnd, ↓reduceIte]
    exact plainPrefixLen_go_eq_size_of_all_plain nodes hplain (i + 1) (by omega)
  · simp [hlt]
termination_by nodes.size - i

private theorem plainPrefixLen_eq_size_of_all_plain (nodes : Array (Node Goldilocks))
    (hplain : nodes.toList.all isPlainNodeFast = true) :
    Admissible.plainPrefixLen nodes = nodes.size :=
  plainPrefixLen_go_eq_size_of_all_plain nodes hplain 0 (Nat.zero_le _)

private theorem circuitLookupsPlainOk_of_plain {c : KeyCircuit}
    (hplain : c.graph.nodes.toList.all isPlainNodeFast = true)
    (hlpl : c.lookupPrefixLen ≤ c.graph.nodes.size)
    (hlks : c.graph.lookups.toList.all (fun l =>
      decide (l.multiplicity < c.lookupPrefixLen) &&
      l.args.toList.all (fun a => decide (a < c.lookupPrefixLen))) = true) :
    Admissible.circuitLookupsPlainOk c.toCircuit = true := by
  unfold Admissible.circuitLookupsPlainOk KeyCircuit.toCircuit
  dsimp only
  rw [plainPrefixLen_eq_size_of_all_plain c.graph.nodes hplain]
  rw [array_all_eq_toList_all, List.all_eq_true]
  intro l hl
  have h1 := List.all_eq_true.mp hlks l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  rw [Bool.and_eq_true, decide_eq_true_eq, array_all_eq_toList_all, List.all_eq_true]
  exact ⟨Nat.lt_of_lt_of_le h1.1 hlpl, fun a ha =>
    decide_eq_true (Nat.lt_of_lt_of_le (h1.2 a ha) hlpl)⟩

private theorem circuitZerosPlainOk_of_plain {c : KeyCircuit}
    (hplain : c.graph.nodes.toList.all isPlainNodeFast = true)
    (hzeros : c.graph.zeros.toList.all (fun z => decide (z < c.graph.nodes.size)) = true) :
    Admissible.circuitZerosPlainOk c.toCircuit = true := by
  unfold Admissible.circuitZerosPlainOk KeyCircuit.toCircuit
  dsimp only
  rw [plainPrefixLen_eq_size_of_all_plain c.graph.nodes hplain]
  rw [array_all_eq_toList_all]
  exact hzeros

/-! ### `O(L * arity * log N)` Structural `lookupDegreeFast` & Automatic Lookup `quotientFits` -/

/-- Structural `List`-based maximum argument degree of a lookup read from `affTrie`. -/
def lookupArgDegFast (affTrie : StructTrie (Nat × Nat)) (l : Lookup) : Nat :=
  l.args.toList.foldl (fun acc n => max acc (affTrie.getD n (0, 0)).1) 0

/-- Degree contribution of one lookup group `grp : List Lookup` (zero `Array` indexing). -/
def lookupGroupDegFast (affTrie : StructTrie (Nat × Nat)) (grp : List Lookup) : Nat :=
  let pairs := grp.map fun l => ((affTrie.getD l.multiplicity (0, 0)).1, lookupArgDegFast affTrie l)
  let sum := pairs.foldl (fun acc p => acc + p.2) 0
  pairs.foldl (fun acc p => max acc (p.1 + (sum - p.2))) (sum + 1)

/-- Split `xs` into consecutive chunks of length `k` using explicit structural fuel. -/
def chunksOfAux {α : Type} (k : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, xs => xs.take k :: chunksOfAux k fuel (xs.drop k)

/-- Structural `List`-based `KeyCircuit.lookupDegree` using `affTrie` (`O(L * arity * log N)`). -/
def lookupDegreeFast (groupSize : Nat) (affTrie : StructTrie (Nat × Nat))
    (lookups : List Lookup) : Nat :=
  let k := max groupSize 1
  (chunksOfAux k lookups.length lookups).foldl
    (fun acc grp => max acc (lookupGroupDegFast affTrie grp)) 1

private theorem chunksOfAux_eq_map_range {α : Type} (k : Nat) (hk : 1 ≤ k) :
    ∀ (fuel : Nat) (xs : List α), xs.length ≤ fuel →
      chunksOfAux k fuel xs =
        (List.range ((xs.length + k - 1) / k)).map (fun g => (xs.drop (g * k)).take k)
  | 0, [], _ => by
    have h0 : (0 + k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
    simp only [chunksOfAux, List.length_nil, h0, List.range_zero, List.map_nil]
  | 0, _ :: _, hlen => by simp at hlen
  | fuel + 1, [], _ => by
    have h0 : (0 + k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
    simp only [chunksOfAux, List.length_nil, h0, List.range_zero, List.map_nil]
  | fuel + 1, x :: xs, hlen => by
    unfold chunksOfAux
    have hpos : 0 < (x :: xs).length := by simp
    have hdropLe : ((x :: xs).drop k).length ≤ fuel := by
      simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
    rw [chunksOfAux_eq_map_range k hk fuel ((x :: xs).drop k) hdropLe]
    have hdiv : ((x :: xs).length + k - 1) / k = (((x :: xs).drop k).length + k - 1) / k + 1 := by
      simp only [List.length_drop, List.length_cons]
      by_cases hlt : xs.length + 1 ≤ k
      · have h1 : xs.length + 1 - k = 0 := by omega
        have h2 : (0 + k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
        have h3 : (xs.length + 1 + k - 1) / k = 1 := by
          have : xs.length + 1 + k - 1 = xs.length + k := by omega
          rw [this, Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (by omega)]
        rw [h1, h2, h3]
      · have hsub : xs.length + 1 + k - 1 = (xs.length + 1 - k + k - 1) + k := by omega
        rw [hsub, Nat.add_div_right _ (by omega)]
    rw [hdiv, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · apply List.map_congr_left
      intro g _
      simp only [Function.comp_apply, List.drop_drop]
      congr 2
      rw [Nat.succ_mul, Nat.add_comm]

private theorem foldl_max_ge_init {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_ge_mem {α : Type} (xs : List α) (f : α → Nat) (init : Nat)
    {x : α} (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init ys f _)
    · exact ih _ hmem

private theorem foldl_max_le_iff {α : Type} (xs : List α) (f : α → Nat) (init bound : Nat) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ bound ↔
      init ≤ bound ∧ ∀ x ∈ xs, f x ≤ bound := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.max_le, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨hi, hx⟩, hxs⟩; exact ⟨hi, hx, hxs⟩
    · rintro ⟨hi, hx, hxs⟩; exact ⟨⟨hi, hx⟩, hxs⟩

private theorem foldl_max_assoc {α : Type} (xs : List α) (f : α → Nat) (a b : Nat) :
    xs.foldl (fun acc x => max acc (f x)) (max a b) =
      max a (xs.foldl (fun acc x => max acc (f x)) b) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.max_assoc]
    exact ih a (max b (f x))

private theorem affTrie_getD_eq {degs : Array Nat} {affTrie : StructTrie (Nat × Nat)}
    (hnone : ∀ j, affTrie.get j = none ↔ degs.size ≤ j)
    (hget : ∀ j (hj : j < degs.size), ∃ tb, affTrie.get j = some (degs[j], tb))
    (j : Nat) : (affTrie.getD j (0, 0)).1 = degs.getD j 0 := by
  by_cases hj : j < degs.size
  · obtain ⟨tb, ht⟩ := hget j hj
    simp [StructTrie.getD, ht, Array.getD, hj]
  · have hge : degs.size ≤ j := by omega
    have hn := (hnone j).mpr hge
    simp [StructTrie.getD, hn, Array.getD, hj]

private theorem lookupArgDegFast_eq {degs : Array Nat} {affTrie : StructTrie (Nat × Nat)}
    (hnone : ∀ j, affTrie.get j = none ↔ degs.size ≤ j)
    (hget : ∀ j (hj : j < degs.size), ∃ tb, affTrie.get j = some (degs[j], tb))
    (l : Lookup) :
    lookupArgDegFast affTrie l = Model.lookupArgDeg degs l := by
  unfold lookupArgDegFast Model.lookupArgDeg
  rw [← Array.foldl_toList]
  congr 1
  funext acc n
  rw [affTrie_getD_eq hnone hget n]

private theorem forIn_range'_yield_foldl {β : Type} (L : List Nat) (init : β) (f : Nat → β → β) :
    (forIn (m := Id) L init (fun x s => pure (ForInStep.yield (f x s)))).run =
      L.foldl (fun s x => f x s) init := by
  induction L generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact ih (f x init)

private theorem list_range'_eq_map_range (start len : Nat) :
    List.range' start len 1 = (List.range len).map (fun i => start + i) := by
  induction len generalizing start with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero]
    rw [ih (start + 1)]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    omega

private theorem range'_sum_argDegs (lookups : Array Lookup) (degs : Array Nat)
    (start stop : Nat) (hstop : stop ≤ lookups.size) :
    let grp := (lookups.toList.drop start).take (stop - start)
    let res := (List.range' start (stop - start) 1).foldl
      (fun (s : Array Nat × Nat) j =>
        let l := lookups.getD j default
        let md := l.args.foldl (fun acc n => max acc (degs.getD n 0)) 0
        (s.1.push md, s.2 + md)) (#[], 0)
    res.1.toList = grp.map (Model.lookupArgDeg degs) ∧
    res.2 = (grp.map (Model.lookupArgDeg degs)).foldl (· + ·) 0 := by
  have hgen : ∀ (len : Nat) (st : Nat) (hbound : len = 0 ∨ st + len ≤ lookups.size)
      (accA : Array Nat) (accS : Nat),
      let grp := (lookups.toList.drop st).take len
      let res := (List.range' st len 1).foldl
        (fun (s : Array Nat × Nat) j =>
          let l := lookups.getD j default
          let md := Model.lookupArgDeg degs l
          (s.1.push md, s.2 + md)) (accA, accS)
      res.1.toList = accA.toList ++ grp.map (Model.lookupArgDeg degs) ∧
      res.2 = (grp.map (Model.lookupArgDeg degs)).foldl (· + ·) accS := by
    intro len
    induction len with
    | zero =>
      intro st _ accA accS
      simp
    | succ len ih =>
      intro st hbound accA accS
      have hstLen : st + (len + 1) ≤ lookups.size := by
        cases hbound with
        | inl h0 => omega
        | inr hle => exact hle
      have hst : st < lookups.size := by omega
      have hdrop : (lookups.toList.drop st).take (len + 1) =
          lookups[st] :: (lookups.toList.drop (st + 1)).take len := by
        have hcons : lookups.toList.drop st = lookups[st] :: lookups.toList.drop (st + 1) := by
          have h1 := List.getElem_cons_drop (as := lookups.toList) (i := st) (by rw [Array.length_toList]; exact hst)
          simpa using h1.symm
        rw [hcons, List.take_succ_cons]
      have hgetD : lookups.getD st default = lookups[st] := by
        simp [Array.getD, hst]
      dsimp only
      rw [List.range'_succ, List.foldl_cons, hgetD, hdrop, List.map_cons, List.foldl_cons]
      have hnext := ih (st + 1) (Or.inr (by omega)) (accA.push (Model.lookupArgDeg degs lookups[st]))
        (accS + Model.lookupArgDeg degs lookups[st])
      refine ⟨?_, hnext.2⟩
      rw [hnext.1]
      simp [Array.toList_push, List.append_assoc]
  have hbound0 : stop - start = 0 ∨ start + (stop - start) ≤ lookups.size := by
    by_cases hle : start ≤ stop
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have h0 := hgen (stop - start) start hbound0 #[] 0
  simpa [Model.lookupArgDeg] using h0

private theorem lookupGroupDegFast_eq_body {lookups : Array Lookup} {degs : Array Nat}
    {affTrie : StructTrie (Nat × Nat)}
    (hnone : ∀ j, affTrie.get j = none ↔ degs.size ≤ j)
    (hget : ∀ j (hj : j < degs.size), ∃ tb, affTrie.get j = some (degs[j], tb))
    (start stop : Nat) (hstop : stop ≤ lookups.size) (init : Nat) :
    let grp := (lookups.toList.drop start).take (stop - start)
    let st1 := (List.range' start (stop - start) 1).foldl
      (fun (s : Array Nat × Nat) j =>
        let l := lookups.getD j default
        let md := l.args.foldl (fun acc n => max acc (degs.getD n 0)) 0
        (s.1.push md, s.2 + md)) (#[], 0)
    (List.range' 0 (stop - start) 1).foldl
      (fun res offset =>
        let l := lookups.getD (start + offset) default
        max res (degs.getD l.multiplicity 0 + (st1.2 - st1.1.getD offset 0)))
      (max init (st1.2 + 1)) =
    max init (lookupGroupDegFast affTrie grp) := by
  intro grp st1
  have hst := range'_sum_argDegs lookups degs start stop hstop
  obtain ⟨hArr0, hSum⟩ := hst
  have hArr : st1.1.toList = grp.map (Model.lookupArgDeg degs) := hArr0
  -- Show `lookupGroupDegFast` pairs match `(degs.getD l.multiplicity 0, Model.lookupArgDeg degs l)`
  have hpairs :
      grp.map (fun l => ((affTrie.getD l.multiplicity (0, 0)).1, lookupArgDegFast affTrie l)) =
      grp.map (fun l => (degs.getD l.multiplicity 0, Model.lookupArgDeg degs l)) := by
    apply List.map_congr_left
    intro l _
    rw [affTrie_getD_eq hnone hget l.multiplicity, lookupArgDegFast_eq hnone hget l]
  have hsumFast :
      (grp.map (fun l => (degs.getD l.multiplicity 0, Model.lookupArgDeg degs l))).foldl
        (fun acc p => acc + p.2) 0 = st1.2 := by
    rw [hSum, List.foldl_map, List.foldl_map]
  -- Relate the offset loop to folding over `grp`
  have hlen : grp.length = stop - start := by
    simp only [grp, List.length_take, List.length_drop, Array.length_toList]
    omega
  have hArrSz : st1.1.size = stop - start := by
    have h1 := congrArg List.length hArr
    simp only [Array.length_toList, List.length_map, hlen] at h1
    exact h1
  have hfoldOff : ∀ (n k : Nat) (hn : k + n ≤ stop - start) (acc : Nat),
      (List.range' k n 1).foldl
        (fun res offset =>
          let l := lookups.getD (start + offset) default
          max res (degs.getD l.multiplicity 0 + (st1.2 - st1.1.getD offset 0))) acc =
      (grp.drop k |>.take n).foldl
        (fun res l => max res (degs.getD l.multiplicity 0 + (st1.2 - Model.lookupArgDeg degs l)))
        acc := by
    intro n
    induction n with
    | zero => intro k _ acc; simp
    | succ n ih =>
      intro k hn acc
      have hkLt : k < stop - start := by omega
      have hidxLt : start + k < lookups.size := by omega
      have hgrpAt : grp[k]'(by omega) = lookups[start + k] := by
        simp only [grp, List.getElem_take, List.getElem_drop]
        rfl
      have hdrop : (grp.drop k).take (n + 1) = lookups[start + k] :: (grp.drop (k + 1)).take n := by
        have h1 : grp.drop k = grp[k]'(by omega) :: grp.drop (k + 1) := by
          rw [List.getElem_cons_drop]
        rw [h1, hgrpAt, List.take_succ_cons]
      have hlkGetD : lookups.getD (start + k) default = lookups[start + k] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidxLt, Option.getD_some]
      have hargGetD : st1.1.getD k 0 = Model.lookupArgDeg degs lookups[start + k] := by
        have hkA : k < st1.1.size := by omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkA, Option.getD_some]
        have h1 : st1.1[k] = st1.1.toList[k]'(by simpa using hkA) := rfl
        rw [h1]
        have h2 : st1.1.toList[k]'(by simpa using hkA) =
            (grp.map (Model.lookupArgDeg degs))[k]'(by simp [hlen]; omega) := by
          simp only [hArr]
        rw [h2, List.getElem_map, hgrpAt]
      rw [List.range'_succ, List.foldl_cons, hdrop, List.foldl_cons, hlkGetD, hargGetD]
      exact ih (k + 1) (by omega) _
  have h0 := hfoldOff (stop - start) 0 (by omega) (max init (st1.2 + 1))
  have htakeAll : (grp.drop 0).take (stop - start) = grp := by
    simp [List.take_of_length_le (Nat.le_of_eq hlen)]
  rw [htakeAll] at h0
  rw [h0]
  unfold lookupGroupDegFast
  dsimp only
  rw [hpairs, hsumFast, List.foldl_map]
  exact foldl_max_assoc grp
    (fun l => degs.getD l.multiplicity 0 + (st1.2 - Model.lookupArgDeg degs l))
    init (st1.2 + 1)

private theorem lookupDegreeFast_eq {c : KeyCircuit} {degs : Array Nat}
    {affTrie : StructTrie (Nat × Nat)}
    (hnone : ∀ j, affTrie.get j = none ↔ degs.size ≤ j)
    (hget : ∀ j (hj : j < degs.size), ∃ tb, affTrie.get j = some (degs[j], tb)) :
    lookupDegreeFast c.lookupGroupSize affTrie c.graph.lookups.toList = c.lookupDegree degs := by
  unfold lookupDegreeFast KeyCircuit.lookupDegree
  dsimp only
  let k := max c.lookupGroupSize 1
  have hkPos : 1 ≤ k := by omega
  let numGroups := (c.graph.lookups.size + k - 1) / k
  rw [chunksOfAux_eq_map_range k hkPos c.graph.lookups.toList.length c.graph.lookups.toList
    (Nat.le_refl _)]
  simp only [Array.length_toList, List.foldl_map]
  have hszG : [:numGroups].size = numGroups := by simp [Std.Legacy.Range.size]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hszG]
  simp only [Id.run_bind, Id.run_pure]
  have hstepFold :
      (forIn (m := Id) (List.range' 0 numGroups 1) 1 (fun g acc => do
        let start := g * k
        let stop := min (start + k) c.graph.lookups.size
        let st1 ← forIn (m := Id) [start:stop] (#[], 0) fun j s =>
          let l := c.graph.lookups.getD j default
          let md := l.args.foldl (fun acc n => max acc (degs.getD n 0)) 0
          pure (ForInStep.yield (s.1.push md, s.2 + md))
        let res1 := max acc (st1.2 + 1)
        let res2 ← forIn (m := Id) [0:stop - start] res1 fun offset res =>
          let l := c.graph.lookups.getD (start + offset) default
          pure (ForInStep.yield (max res (degs.getD l.multiplicity 0 + (st1.2 - st1.1.getD offset 0))))
        pure (ForInStep.yield res2))).run =
      (List.range numGroups).foldl (fun acc g =>
        let start := g * k
        let stop := min (start + k) c.graph.lookups.size
        let st1 := (forIn (m := Id) [start:stop] (#[], 0) fun j s =>
          let l := c.graph.lookups.getD j default
          let md := l.args.foldl (fun acc n => max acc (degs.getD n 0)) 0
          pure (ForInStep.yield (s.1.push md, s.2 + md))).run
        let res1 := max acc (st1.2 + 1)
        (forIn (m := Id) [0:stop - start] res1 fun offset res =>
          let l := c.graph.lookups.getD (start + offset) default
          pure (ForInStep.yield (max res (degs.getD l.multiplicity 0 + (st1.2 - st1.1.getD offset 0))))).run) 1 := by
    have hr0 : List.range' 0 numGroups 1 = List.range numGroups := by
      rw [list_range'_eq_map_range]; simp
    rw [hr0]
    exact forIn_range'_yield_foldl (List.range numGroups) 1 _
  change _ = (forIn (m := Id) (List.range' 0 numGroups 1) 1 _).run
  rw [hstepFold]
  -- Now compare the two `List.foldl` over `List.range numGroups`
  have hcongr : ∀ (L : List Nat) (init : Nat),
      L.foldl (fun acc g =>
        let start := g * k
        let stop := min (start + k) c.graph.lookups.size
        let st1 := (forIn (m := Id) [start:stop] (#[], 0) fun j s =>
          let l := c.graph.lookups.getD j default
          let md := l.args.foldl (fun acc n => max acc (degs.getD n 0)) 0
          pure (ForInStep.yield (s.1.push md, s.2 + md))).run
        let res1 := max acc (st1.2 + 1)
        (forIn (m := Id) [0:stop - start] res1 fun offset res =>
          let l := c.graph.lookups.getD (start + offset) default
          pure (ForInStep.yield (max res (degs.getD l.multiplicity 0 + (st1.2 - st1.1.getD offset 0))))).run) init =
      L.foldl (fun acc g => max acc (lookupGroupDegFast affTrie ((c.graph.lookups.toList.drop (g * k)).take k))) init := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons g gs ih =>
      intro init
      simp only [List.foldl_cons]
      have hstepEq :
          (let start := g * k
           let stop := min (start + k) c.graph.lookups.size
           let st1 := (forIn (m := Id) [start:stop] (#[], 0) fun j s =>
             let l := c.graph.lookups.getD j default
             let md := l.args.foldl (fun acc n => max acc (degs.getD n 0)) 0
             pure (ForInStep.yield (s.1.push md, s.2 + md))).run
           let res1 := max init (st1.2 + 1)
           (forIn (m := Id) [0:stop - start] res1 fun offset res =>
             let l := c.graph.lookups.getD (start + offset) default
             pure (ForInStep.yield (max res (degs.getD l.multiplicity 0 + (st1.2 - st1.1.getD offset 0))))).run) =
          max init (lookupGroupDegFast affTrie ((c.graph.lookups.toList.drop (g * k)).take k)) := by
        dsimp only
        let start := g * k
        let stop := min (start + k) c.graph.lookups.size
        have hszA : [start:stop].size = stop - start := by simp [Std.Legacy.Range.size]
        have hszB : [0:stop - start].size = stop - start := by simp [Std.Legacy.Range.size]
        rw [Std.Legacy.Range.forIn_eq_forIn_range', hszB]
        rw [Std.Legacy.Range.forIn_eq_forIn_range', hszA]
        change (forIn (m := Id) (List.range' 0 (stop - start) 1)
          (max init ((forIn (m := Id) (List.range' start (stop - start) 1) (#[], 0) _).run.2 + 1)) _).run = _
        rw [forIn_range'_yield_foldl, forIn_range'_yield_foldl]
        have hbody := lookupGroupDegFast_eq_body hnone hget start stop (Nat.min_le_right _ _) init
        have htakeEq : (c.graph.lookups.toList.drop start).take (stop - start) =
            (c.graph.lookups.toList.drop start).take k := by
          by_cases _hle : start + k ≤ c.graph.lookups.size
          · have hsub : stop - start = k := by omega
            rw [hsub]
          · have h1 : (c.graph.lookups.toList.drop start).length ≤ stop - start := by
              simp only [List.length_drop, Array.length_toList]; omega
            have h2 : (c.graph.lookups.toList.drop start).length ≤ k := by
              simp only [List.length_drop, Array.length_toList]; omega
            rw [List.take_of_length_le h1, List.take_of_length_le h2]
        rw [htakeEq] at hbody
        exact hbody
      rw [hstepEq]
      exact ih _
  symm
  exact hcongr (List.range numGroups) 1

private theorem list_sum_sub_elem_le :
    ∀ (xs ys : List Nat) (i : Nat) (hlen : xs.length = ys.length),
      (∀ r (hr : r < xs.length), xs[r] ≤ ys[r]'(by omega)) →
      ∀ (hi : i < xs.length),
      xs.sum - xs[i] ≤ ys.sum - ys[i]'(by omega)
  | [], _, _, _, _, hi => by simp at hi
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | x :: xs, y :: ys, 0, hlen, hle, _ => by
    simp only [List.sum_cons, List.getElem_cons_zero, Nat.add_sub_cancel_left]
    have hsum : ∀ (as bs : List Nat), (hab : as.length = bs.length) →
        (∀ r (hr : r < as.length), as[r] ≤ bs[r]'(by omega)) → as.sum ≤ bs.sum := by
      intro as
      induction as with
      | nil => intro bs hbs _; cases bs <;> simp at hbs ⊢
      | cons a as ih =>
        intro bs hbs hall
        cases bs with
        | nil => simp at hbs
        | cons b bs =>
          simp only [List.sum_cons]
          have h0 := hall 0 (by simp)
          simp only [List.getElem_cons_zero] at h0
          have hrest := ih bs (by simpa using hbs) (fun r hr => hall (r + 1) (by simp; omega))
          omega
    exact hsum xs ys (by simpa using hlen) (fun r hr => hle (r + 1) (by simp; omega))
  | x :: xs, y :: ys, i + 1, hlen, hle, hi => by
    have hrec := list_sum_sub_elem_le xs ys i (by simpa using hlen)
      (fun r hr => hle (r + 1) (by simp; omega)) (by simp at hi; omega)
    have h0 := hle 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have hmemLe : ∀ (zs : List Nat) (j : Nat) (hj : j < zs.length), zs[j] ≤ zs.sum := by
      intro zs
      induction zs with
      | nil => intro j hj; simp at hj
      | cons z zs ih =>
        intro j hj
        cases j with
        | zero => simp
        | succ j =>
          simp only [List.getElem_cons_succ, List.sum_cons]
          have := ih j (by simp at hj; omega); omega
    have hxLe := hmemLe xs i (by simp at hi; omega)
    have hyLe := hmemLe ys i (by simp at hlen hi; omega)
    simp only [List.sum_cons, List.getElem_cons_succ]
    omega

private theorem list_sum_mul_right (xs : List Nat) (c : Nat) :
    (xs.map (· * c)).sum = xs.sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih, Nat.add_mul]

private theorem list_foldl_add_eq_sum (xs : List Nat) (init : Nat) :
    xs.foldl (· + ·) init = init + xs.sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

/-- Single-pass check of `zeros`: verifies `z < nNodes`, computes `userMax`, and (when `maxB > 1`)
checks that every zero fits `qd` across all `k ≤ twoAdicity`. When `maxB ≤ 1`, quotient fit holds
automatically for every zero with `d_z ≤ qd + 1`. -/
def checkZerosFast (nNodes qd maxB : Nat) (t : StructTrie (Nat × Nat)) :
    List Nat → Nat → Option Nat
  | [], acc => some acc
  | z :: rest, acc =>
    if z < nNodes then
      match t.get z with
      | some (d, tb) =>
        let ok :=
          if maxB ≤ 1 then true
          else if d ≤ qd + 1 && tb ≤ 1 then true
          else (List.range (twoAdicity + 1)).all fun k =>
            decide (d * (2 ^ k - 1) + tb < (qd + 1) * 2 ^ k)
        if ok then checkZerosFast nNodes qd maxB t rest (max acc d) else none
      | none => none
    else none

private theorem mul_pred_add_one_lt {d q n : Nat} (hq : 1 ≤ q) (hn : 1 ≤ n) (hd : d ≤ q + 1) :
    d * (n - 1) + 1 < (q + 1) * n := by
  have h1 : d * (n - 1) ≤ (q + 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) hd
  have h2 : (q + 1) * (n - 1) + (q + 1) = (q + 1) * n := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

private theorem checkZerosFast_spec (nNodes qd maxB : Nat) (t : StructTrie (Nat × Nat))
    (degs : Array Nat)
    (hqd : 1 ≤ qd)
    (hsz : degs.size = nNodes)
    (hget : ∀ j (hj : j < degs.size), ∃ tb, t.get j = some (degs[j], tb) ∧ tb ≤ maxB) :
    ∀ (zs : List Nat) (acc out : Nat),
      checkZerosFast nNodes qd maxB t zs acc = some out →
      (∀ z ∈ zs, z < nNodes) ∧
      out = zs.foldl (fun a z => max a (degs.getD z 0)) acc ∧
      (∀ z ∈ zs, ∀ d tb, t.get z = some (d, tb) →
        (maxB ≤ 1 → tb ≤ 1) ∧
        (¬ maxB ≤ 1 → ∀ k ≤ twoAdicity, d * (2 ^ k - 1) + tb < (qd + 1) * 2 ^ k)) := by
  intro zs
  induction zs with
  | nil =>
    intro acc out h
    simp only [checkZerosFast, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hm => absurd hm List.not_mem_nil, rfl, fun _ hm => absurd hm List.not_mem_nil⟩
  | cons z rest ih =>
    intro acc out h
    unfold checkZerosFast at h
    by_cases hzLt : z < nNodes
    · simp only [hzLt, ↓reduceIte] at h
      have hzD : z < degs.size := by omega
      obtain ⟨tb0, ht0, htbLe⟩ := hget z hzD
      rw [ht0] at h
      dsimp only at h
      let ok : Bool :=
        if maxB ≤ 1 then true
        else if degs[z] ≤ qd + 1 && tb0 ≤ 1 then true
        else (List.range (twoAdicity + 1)).all fun k =>
          decide (degs[z] * (2 ^ k - 1) + tb0 < (qd + 1) * 2 ^ k)
      have hokDef : ok =
        (if maxB ≤ 1 then true
         else if degs[z] ≤ qd + 1 && tb0 ≤ 1 then true
         else (List.range (twoAdicity + 1)).all fun k =>
           decide (degs[z] * (2 ^ k - 1) + tb0 < (qd + 1) * 2 ^ k)) := rfl
      change (if ok = true then checkZerosFast nNodes qd maxB t rest (max acc degs[z]) else none) = some out at h
      by_cases hok : ok = true
      · simp only [hok, ↓reduceIte] at h
        obtain ⟨hAllLt, hOut, hFit⟩ := ih (max acc degs[z]) out h
        have hgetD : degs.getD z 0 = degs[z] := by simp [Array.getD, hzD]
        refine ⟨fun w hw => ?_, ?_, fun w hw d tb htw => ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hmem
          · exact hzLt
          · exact hAllLt w hmem
        · rw [List.foldl_cons, hgetD]; exact hOut
        · rcases List.mem_cons.mp hw with hzw | hmem
          · subst hzw
            rw [ht0, Option.some.injEq, Prod.mk.injEq] at htw
            obtain ⟨rfl, rfl⟩ := htw
            refine ⟨fun hmb => by omega, fun hnmb k hk => ?_⟩
            rw [hokDef] at hok
            simp only [hnmb, ↓reduceIte] at hok
            by_cases hdt : (decide (degs[w] ≤ qd + 1) && decide (tb0 ≤ 1)) = true
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hdt
              have hlt := mul_pred_add_one_lt hqd (Nat.two_pow_pos k) hdt.1
              omega
            · simp only [hdt] at hok
              exact of_decide_eq_true (List.all_eq_true.mp hok k (List.mem_range.mpr (by omega)))
          · exact hFit w hmem d tb htw
      · simp [hok] at h
    · simp [hzLt] at h

private theorem one_le_quotientDegree (c : KeyCircuit) :
    1 ≤ c.quotientDegree ∧ c.maxConstraintDegree ≤ c.quotientDegree + 1 := by
  unfold KeyCircuit.quotientDegree
  have hle := Nat.le_nextPowerOfTwo (max c.maxConstraintDegree 2 - 1)
  omega

private theorem quotientFits_of_affine {c : KeyCircuit}
    {affTrie : StructTrie (Nat × Nat)} {maxA maxB userMax : Nat} {degs : Array Nat}
    (hsweep : sweepAffDegFast c.graph.nodes.toList = some (affTrie, maxA, maxB))
    (hpref : prefixCtxOkList c.lookupPrefixLen c.graph.nodes.toList = true)
    (hlpl : c.lookupPrefixLen ≤ c.graph.nodes.size)
    (hlks : c.graph.lookups.toList.all (fun l =>
      decide (l.multiplicity < c.lookupPrefixLen) &&
      l.args.toList.all (fun a => decide (a < c.lookupPrefixLen))) = true)
    (hzeros : checkZerosFast c.graph.nodes.size c.quotientDegree maxB affTrie
      c.graph.zeros.toList 0 = some userMax)
    (hrecomp : Wire.recomputeDegrees? c.graph.nodes = some degs)
    (hmaxEq : max userMax (lookupDegreeFast c.lookupGroupSize affTrie c.graph.lookups.toList) =
      c.maxConstraintDegree) :
    c.graph.quotientFits c.quotientDegree c.lookupGroupSize twoAdicity = true := by
  obtain ⟨degs', hrecomp', hsz, hnone, hswSpec⟩ := sweepAffDegFast_spec hsweep
  have hdeq : degs' = degs := by
    rw [hrecomp] at hrecomp'; exact (Option.some.inj hrecomp').symm
  subst degs'
  obtain ⟨hqdPos, hmcdLe⟩ := one_le_quotientDegree c
  have hgetTrie : ∀ j (hj : j < degs.size), ∃ tb, affTrie.get j = some (degs[j], tb) ∧ tb ≤ maxB := by
    intro j hj
    obtain ⟨tb, ht, _, htb, _⟩ := hswSpec 0 0 (Nat.le_refl 0) j hj
    exact ⟨tb, ht, htb⟩
  obtain ⟨hzLt, hUserMaxEq, hzFit⟩ := checkZerosFast_spec c.graph.nodes.size c.quotientDegree maxB
    affTrie degs hqdPos hsz hgetTrie c.graph.zeros.toList 0 userMax hzeros
  -- Prefix `tb = 0` from `prefixCtxOkList`
  have hprefTbZero : ∀ j < c.lookupPrefixLen, ∀ d tb, affTrie.get j = some (d, tb) → tb = 0 := by
    unfold sweepAffDegFast at hsweep
    split at hsweep
    · rename_i hcap
      have hnoT : ∀ k, k < c.graph.nodes.toList.length → 0 + k < c.lookupPrefixLen →
          c.graph.nodes.toList[k]! ≠ .isTransition := by
        intro k hk hlt
        have hget : c.graph.nodes.toList[k]? = some c.graph.nodes.toList[k] := List.getElem?_eq_getElem hk
        have hok := prefixCtxOkList_spec c.lookupPrefixLen c.graph.nodes.toList hpref k (by omega) _ hget
        have hbang : c.graph.nodes.toList[k]! = c.graph.nodes.toList[k] := by
          simp [List.getElem!_eq_getElem?_getD, hget]
        rw [hbang]
        intro heq; rw [heq] at hok; simp [isLookupPrefixNode] at hok
      have hres := sweepAffDegAux_prefix_tb_zero c.graph.nodes.toList 0 c.lookupPrefixLen .leaf 0 0
        affTrie maxA maxB (by simpa using hcap)
        (fun j hj => by simp at hj)
        (fun j => by simp [StructTrie.get_leaf])
        hnoT hsweep
      intro j hj d tb hget
      exact hres j (by simp only [Nat.zero_add, Array.length_toList]; omega) d tb hget
    · cases hsweep
  -- Unfold `Graph.quotientFits`
  unfold Graph.quotientFits Graph.quotientFitsAt
  rw [List.all_eq_true]
  intro k hkMem
  have hkLe : k ≤ twoAdicity := by
    have := List.mem_range.mp hkMem; omega
  let n := 2 ^ k
  have hnPos : 1 ≤ n := Nat.two_pow_pos k
  let sw := Admissible.sweepDeg (n - 1) (n - 1) c.graph.nodes
  let size := max c.lookupGroupSize 1
  have hszPos : 1 ≤ size := by omega
  rw [Bool.and_eq_true]
  constructor
  · -- Part 1: Zeros
    rw [array_all_eq_toList_all, List.all_eq_true]
    intro z hz
    rw [decide_eq_true_eq]
    have hzN : z < degs.size := by rw [hsz]; exact hzLt z hz
    obtain ⟨tb, htz, _, _, hswLe⟩ := hswSpec (n - 1) (n - 1) (Nat.le_refl _) z hzN
    obtain ⟨hLe1, hGt1⟩ := hzFit z hz degs[z] tb htz
    have hdzLeUser : degs[z] ≤ userMax := by
      rw [hUserMaxEq]
      have := foldl_max_ge_mem c.graph.zeros.toList (fun w => degs.getD w 0) 0 hz
      simpa [Array.getD, hzN] using this
    by_cases hmb : maxB ≤ 1
    · have htb1 : tb ≤ 1 := hLe1 hmb
      have hdzLeQ : degs[z] ≤ c.quotientDegree + 1 := by omega
      have hlt := mul_pred_add_one_lt hqdPos hnPos hdzLeQ
      dsimp only [n] at hlt hswLe
      exact Nat.lt_of_le_of_lt hswLe (by omega)
    · exact Nat.lt_of_le_of_lt hswLe (hGt1 hmb k hkLe)
  · -- Part 2: Lookups
    rw [List.all_eq_true]
    intro j hjMem
    unfold Model.lookupGroupFits
    let grp := c.graph.lookups.extract (j * size) ((j + 1) * size)
    change (decide (((List.range grp.size).map (fun i => Model.lookupArgDeg sw (grp.getD i default))).sum + (n - 1) < (c.quotientDegree + 1) * n) &&
      (List.range grp.size).all fun i =>
        let l := grp.getD i default
        decide (sw.getD l.multiplicity 0 + (((List.range grp.size).map (fun i => Model.lookupArgDeg sw (grp.getD i default))).sum - Model.lookupArgDeg sw l) < (c.quotientDegree + 1) * n)) = true
    have hswPrefLe : ∀ r < c.lookupPrefixLen, sw.getD r 0 ≤ degs.getD r 0 * (n - 1) := by
      intro r hr
      have hrD : r < degs.size := by omega
      obtain ⟨tb, htr, _, _, hswR⟩ := hswSpec (n - 1) (n - 1) (Nat.le_refl _) r hrD
      have htb0 := hprefTbZero r hr degs[r] tb htr
      subst htb0
      simpa [Array.getD, hrD] using hswR
    by_cases hgrp0 : grp.size = 0
    · simp only [hgrp0, List.range_zero, List.map_nil, List.sum_nil, Nat.zero_add,
        List.all_nil, Bool.and_true, decide_eq_true_eq]
      have : n - 1 < (c.quotientDegree + 1) * n := by
        have := mul_pred_add_one_lt hqdPos hnPos (d := 1) (by omega)
        omega
      exact this
    · have hgrpPos : 0 < grp.size := by omega
      have hgrpToList : grp.toList = (c.graph.lookups.toList.drop (j * size)).take size := by
        simp only [grp, Array.toList_extract, List.extract_eq_take_drop]
        have hsub : (j + 1) * size - j * size = size := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hsub]
      -- Since `grp.size > 0`, `j < numGroups` so `grp.toList ∈ chunksOfAux ...`
      have hjStartLt : j * size < c.graph.lookups.size := by
        have hlen : grp.toList.length = grp.size := Array.length_toList
        rw [hgrpToList, List.length_take, List.length_drop, Array.length_toList] at hlen
        omega
      have hjNumGroups : j < (c.graph.lookups.size + size - 1) / size := by
        have hle : (j + 1) * size ≤ c.graph.lookups.size + size - 1 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hdiv := Nat.div_le_div_right (c := size) hle
        rw [Nat.mul_div_cancel _ (by omega)] at hdiv
        omega
      have hgrpMem : grp.toList ∈ chunksOfAux size c.graph.lookups.size c.graph.lookups.toList := by
        rw [chunksOfAux_eq_map_range size hszPos c.graph.lookups.size c.graph.lookups.toList (by simp)]
        rw [List.mem_map]
        exact ⟨j, List.mem_range.mpr (by simpa using hjNumGroups), hgrpToList.symm⟩
      have hgrpDegLe : lookupGroupDegFast affTrie grp.toList ≤ c.quotientDegree + 1 := by
        have h1 : lookupGroupDegFast affTrie grp.toList ≤
            lookupDegreeFast c.lookupGroupSize affTrie c.graph.lookups.toList := by
          unfold lookupDegreeFast
          exact foldl_max_ge_mem _ (lookupGroupDegFast affTrie) 1 hgrpMem
        omega
      -- Every lookup in `grp` is in `c.graph.lookups.toList`
      have hgrpInLks : ∀ l ∈ grp.toList,
          l.multiplicity < c.lookupPrefixLen ∧ ∀ a ∈ l.args.toList, a < c.lookupPrefixLen := by
        intro l hl
        rw [hgrpToList] at hl
        have hl' : l ∈ c.graph.lookups.toList :=
          List.mem_of_mem_drop (List.mem_of_mem_take hl)
        have hok := List.all_eq_true.mp hlks l hl'
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
        exact ⟨hok.1, fun a ha => hok.2 a ha⟩
      -- Per-lookup argDeg bound: `lookupArgDeg sw l ≤ lookupArgDeg degs l * (n - 1)`
      have hargLe : ∀ l ∈ grp.toList,
          Model.lookupArgDeg sw l ≤ Model.lookupArgDeg degs l * (n - 1) := by
        intro l hl
        have hall := (hgrpInLks l hl).2
        unfold Model.lookupArgDeg
        rw [← Array.foldl_toList, ← Array.foldl_toList]
        rw [foldl_max_le_iff]
        refine ⟨Nat.zero_le _, fun a ha => ?_⟩
        have haPref := hall a ha
        have h1 := hswPrefLe a haPref
        have h2 : degs.getD a 0 ≤ l.args.toList.foldl (fun acc x => max acc (degs.getD x 0)) 0 :=
          foldl_max_ge_mem l.args.toList (fun x => degs.getD x 0) 0 ha
        exact Nat.le_trans h1 (Nat.mul_le_mul_right (n - 1) h2)
      -- Express `lookupGroupDegFast` in terms of `ds`
      let xs := (List.range grp.size).map (fun i => Model.lookupArgDeg sw (grp.getD i default))
      let ds := (List.range grp.size).map (fun i => Model.lookupArgDeg degs (grp.getD i default))
      change (decide (xs.sum + (n - 1) < (c.quotientDegree + 1) * n) &&
        (List.range grp.size).all fun i =>
          let l := grp.getD i default
          decide (sw.getD l.multiplicity 0 + (xs.sum - Model.lookupArgDeg sw l) < (c.quotientDegree + 1) * n)) = true
      have hdsEqMap : ds = grp.toList.map (Model.lookupArgDeg degs) := by
        apply List.ext_getElem
        · simp [ds]
        · intro i hi1 hi2
          have hi : i < grp.size := by simpa [ds] using hi1
          simp [ds, Array.getD, hi]
      have hxsLeDs : ∀ r (hr : r < xs.length), xs[r] ≤ (ds.map (· * (n - 1)))[r]'(by simp [xs, ds] at hr ⊢; exact hr) := by
        intro r hr
        have hrG : r < grp.size := by simpa [xs] using hr
        have hmem : grp.getD r default ∈ grp.toList := by
          simp only [Array.getD, hrG, ↓reduceDIte]
          exact Array.mem_toList_iff.mpr (Array.getElem_mem hrG)
        simpa [xs, ds, hrG] using hargLe (grp.getD r default) hmem
      have hxsSumLe : xs.sum ≤ ds.sum * (n - 1) := by
        have hsum : ∀ (as bs : List Nat) (hab : as.length = bs.length),
            (∀ r (hr : r < as.length), as[r] ≤ bs[r]'(by omega)) → as.sum ≤ bs.sum := by
          intro as
          induction as with
          | nil => intro bs hbs _; cases bs <;> simp at hbs ⊢
          | cons a as ih =>
            intro bs hbs hall
            cases bs with
            | nil => simp at hbs
            | cons b bs =>
              simp only [List.sum_cons]
              have h0 := hall 0 (by simp)
              simp only [List.getElem_cons_zero] at h0
              have hrest := ih bs (by simpa using hbs) (fun r hr => hall (r + 1) (by simp; omega))
              omega
        have := hsum xs (ds.map (· * (n - 1))) (by simp [xs, ds]) hxsLeDs
        rw [list_sum_mul_right] at this
        exact this
      have haffD : ∀ r, (affTrie.getD r (0, 0)).1 = degs.getD r 0 :=
        affTrie_getD_eq hnone (fun j hj => by obtain ⟨tb, ht, _⟩ := hgetTrie j hj; exact ⟨tb, ht⟩)
      have haffArg : ∀ l, lookupArgDegFast affTrie l = Model.lookupArgDeg degs l :=
        lookupArgDegFast_eq hnone (fun j hj => by obtain ⟨tb, ht, _⟩ := hgetTrie j hj; exact ⟨tb, ht⟩)
      have hpairsEq :
          grp.toList.map (fun l => ((affTrie.getD l.multiplicity (0, 0)).1, lookupArgDegFast affTrie l)) =
          grp.toList.map (fun l => (degs.getD l.multiplicity 0, Model.lookupArgDeg degs l)) := by
        apply List.map_congr_left
        intro l _
        rw [haffD, haffArg]
      have hsumFastEq :
          (grp.toList.map (fun l => (degs.getD l.multiplicity 0, Model.lookupArgDeg degs l))).foldl
            (fun acc p => acc + p.2) 0 = ds.sum := by
        rw [List.foldl_map]
        dsimp only
        rw [hdsEqMap]
        have hfl := List.foldl_map (f := Model.lookupArgDeg degs) (g := fun (acc x : Nat) => acc + x)
          (init := 0) (l := grp.toList)
        rw [← hfl, list_foldl_add_eq_sum]
        simp
      have hdsPlus1Le : ds.sum + 1 ≤ c.quotientDegree + 1 := by
        have h1 : ds.sum + 1 ≤ lookupGroupDegFast affTrie grp.toList := by
          unfold lookupGroupDegFast
          dsimp only
          rw [hpairsEq, hsumFastEq]
          exact foldl_max_ge_init _ _ (ds.sum + 1)
        exact Nat.le_trans h1 hgrpDegLe
      rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      constructor
      · -- `xs.sum + (n - 1) < (qd + 1) * n`
        have h1 : xs.sum + (n - 1) ≤ (ds.sum + 1) * (n - 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (ds.sum + 1) * (n - 1) ≤ (c.quotientDegree + 1) * (n - 1) :=
          Nat.mul_le_mul_right (n - 1) hdsPlus1Le
        have h3 := mul_pred_add_one_lt hqdPos hnPos (d := c.quotientDegree + 1) (Nat.le_refl _)
        exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (by omega)
      · -- Each lookup `i < grp.size`
        intro i hiMem
        rw [decide_eq_true_eq]
        have hi : i < grp.size := List.mem_range.mp hiMem
        let l := grp.getD i default
        change sw.getD l.multiplicity 0 + (xs.sum - Model.lookupArgDeg sw l) < (c.quotientDegree + 1) * n
        have hlMem : l ∈ grp.toList := by
          simp only [l, Array.getD, hi, ↓reduceDIte]
          exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)
        have hmultLe : sw.getD l.multiplicity 0 ≤ degs.getD l.multiplicity 0 * (n - 1) :=
          hswPrefLe l.multiplicity (hgrpInLks l hlMem).1
        have hsubLe : xs.sum - Model.lookupArgDeg sw l ≤
            (ds.sum - Model.lookupArgDeg degs l) * (n - 1) := by
          have hsub := list_sum_sub_elem_le xs (ds.map (· * (n - 1))) i
            (by simp [xs, ds]) hxsLeDs (by simp [xs, hi])
          have hxi : xs[i]'(by simp [xs, hi]) = Model.lookupArgDeg sw l := by
            simp [xs, l, hi]
          have hdi : (ds.map (· * (n - 1)))[i]'(by simp [ds, hi]) = Model.lookupArgDeg degs l * (n - 1) := by
            simp [ds, l, hi]
          rw [hxi, hdi, list_sum_mul_right, ← Nat.mul_sub_right_distrib] at hsub
          exact hsub
        have hpairLe : degs.getD l.multiplicity 0 + (ds.sum - Model.lookupArgDeg degs l) ≤
            c.quotientDegree + 1 := by
          have h1 : degs.getD l.multiplicity 0 + (ds.sum - Model.lookupArgDeg degs l) ≤
              lookupGroupDegFast affTrie grp.toList := by
            unfold lookupGroupDegFast
            dsimp only
            rw [hpairsEq, hsumFastEq, List.foldl_map]
            exact foldl_max_ge_mem grp.toList
              (fun x => degs.getD x.multiplicity 0 + (ds.sum - Model.lookupArgDeg degs x))
              (ds.sum + 1) hlMem
          exact Nat.le_trans h1 hgrpDegLe
        have htot : sw.getD l.multiplicity 0 + (xs.sum - Model.lookupArgDeg sw l) ≤
            (degs.getD l.multiplicity 0 + (ds.sum - Model.lookupArgDeg degs l)) * (n - 1) := by
          rw [Nat.add_mul]; exact Nat.add_le_add hmultLe hsubLe
        have h2 : (degs.getD l.multiplicity 0 + (ds.sum - Model.lookupArgDeg degs l)) * (n - 1) ≤
            (c.quotientDegree + 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) hpairLe
        have h3 := mul_pred_add_one_lt hqdPos hnPos (d := c.quotientDegree + 1) (Nat.le_refl _)
        exact Nat.lt_of_le_of_lt (Nat.le_trans htot h2) (by omega)

/-! ### Per-Circuit Checker `checkCircuitStructFast` & `CircuitStructValid` -/

/-- Structural `List`-based check of `KeyCircuit.nodeBoundsOk`. -/
def nodeBoundsOkFast (c : KeyCircuit) : Bool :=
  let s2w := c.stage2Width
  c.graph.nodes.toList.all fun nd =>
    match nd with
    | .pub i => decide (i < numPublics)
    | .var col =>
      let width := match col.source with
        | .preprocessed => c.preprocessedWidth
        | .main => c.mainWidth
        | .stage2 => s2w
      decide (col.index < width)
    | _ => true

private theorem nodeBoundsOk_of_fast {c : KeyCircuit} (h : nodeBoundsOkFast c = true) :
    c.nodeBoundsOk = true := by
  unfold nodeBoundsOkFast at h
  unfold KeyCircuit.nodeBoundsOk
  rw [array_all_eq_toList_all]
  exact h

/-- Single-pass check of lookups: every root `< lpl`, returning the maximum `l.args.size`. -/
def checkLookupsPrefixAndMaxLen (lpl : Nat) : List Lookup → Nat → Option Nat
  | [], acc => some acc
  | l :: rest, acc =>
    if l.multiplicity < lpl && l.args.toList.all (fun a => decide (a < lpl)) then
      checkLookupsPrefixAndMaxLen lpl rest (max acc l.args.size)
    else none

private theorem checkLookupsPrefixAndMaxLen_spec (lpl : Nat) :
    ∀ (ls : List Lookup) (acc out : Nat),
      checkLookupsPrefixAndMaxLen lpl ls acc = some out →
      ls.all (fun l => decide (l.multiplicity < lpl) && l.args.toList.all (fun a => decide (a < lpl))) = true ∧
      out = max acc ((ls.map fun l => l.args.size).foldr max 0)
  | [], acc, out, h => by
    simp only [checkLookupsPrefixAndMaxLen, Option.some.injEq] at h
    subst h; simp
  | l :: rest, acc, out, h => by
    unfold checkLookupsPrefixAndMaxLen at h
    split at h
    · rename_i hok
      obtain ⟨hrest, hout⟩ := checkLookupsPrefixAndMaxLen_spec lpl rest (max acc l.args.size) out h
      refine ⟨by simp only [List.all_cons, hok, hrest, Bool.and_self], ?_⟩
      rw [hout]; simp [Nat.max_assoc]
    · cases h

/-- Complete `O(N log N)` per-circuit structural & degree checker against `s : CircuitSummary`. -/
def checkCircuitStructFast (logBlowup : Nat) (c : KeyCircuit) (s : CircuitSummary) : Bool :=
  let prepOk :=
    if c.preprocessedHeight == 0 then c.preprocessedWidth == 0
    else (c.preprocessedHeight &&& (c.preprocessedHeight - 1)) == 0
  if !(wireOkCircuitFast c && prepOk &&
      decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup) &&
      decide (c.lookupPrefixLen ≤ c.graph.nodes.size) &&
      nodeBoundsOkFast c &&
      prefixCtxOkList c.lookupPrefixLen c.graph.nodes.toList &&
      c.graph.nodes.toList.all isPlainNodeFast &&
      decide (c.quotientDegree ≤ 2 ^ logBlowup)) then false
  else
    match checkLookupsPrefixAndMaxLen c.lookupPrefixLen c.graph.lookups.toList 0 with
    | none => false
    | some maxLkArgs =>
      match sweepAffDegFast c.graph.nodes.toList with
      | none => false
      | some (affTrie, maxA, maxB) =>
        match checkZerosFast c.graph.nodes.size c.quotientDegree maxB affTrie c.graph.zeros.toList 0 with
        | none => false
        | some userMax =>
          let lkDeg := lookupDegreeFast c.lookupGroupSize affTrie c.graph.lookups.toList
          (max userMax lkDeg == c.maxConstraintDegree) &&
          (s.mainWidth == c.mainWidth) &&
          (s.preprocessedWidth == c.preprocessedWidth) &&
          (s.preprocessedHeight == c.preprocessedHeight) &&
          (s.maxConstraintDegree == c.maxConstraintDegree) &&
          (s.lookupGroupSize == c.lookupGroupSize) &&
          (s.quotientDegree == c.quotientDegree) &&
          (s.stage2Width == c.stage2Width) &&
          (s.constraintCount == c.constraintCount) &&
          (s.lookupCount == c.graph.lookups.size) &&
          (s.maxLookupArgs == maxLkArgs) &&
          (s.userMaxDeg == userMax) &&
          (s.maxAffA == maxA) &&
          (s.maxAffB == maxB)

/-- Certificate bundle produced per circuit by `circuitStructValid_of_fast`. -/
structure CircuitStructValid (logBlowup : Nat) (c : KeyCircuit) (s : CircuitSummary) : Prop where
  wireOk : c.wireOk = true
  validate : KeyCircuit.validate logBlowup c = some s.userMaxDeg
  lookupsPlainOk : Admissible.circuitLookupsPlainOk c.toCircuit = true
  zerosPlainOk : Admissible.circuitZerosPlainOk c.toCircuit = true
  maxNodeDeg_le : ∀ k : Nat,
    Admissible.maxNodeDeg (2 ^ k) (2 ^ k - 1) c.graph.nodes ≤ s.maxAffA * 2 ^ k + s.maxAffB
  mainWidth_eq : c.mainWidth = s.mainWidth
  preprocessedWidth_eq : c.preprocessedWidth = s.preprocessedWidth
  preprocessedHeight_eq : c.preprocessedHeight = s.preprocessedHeight
  maxConstraintDegree_eq : c.maxConstraintDegree = s.maxConstraintDegree
  lookupGroupSize_eq : c.lookupGroupSize = s.lookupGroupSize
  quotientDegree_eq : c.quotientDegree = s.quotientDegree
  stage2Width_eq : c.stage2Width = s.stage2Width
  constraintCount_eq : c.constraintCount = s.constraintCount
  lookupCount_eq : c.graph.lookups.size = s.lookupCount
  maxLookupArgs_eq : (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0 = s.maxLookupArgs

private theorem sweepDeg_size (dcol dsel : Nat) (nodes : Array (Node Goldilocks)) :
    (Admissible.sweepDeg dcol dsel nodes).size = nodes.size := by
  unfold Admissible.sweepDeg
  rw [← Array.foldl_toList]
  have hgen : ∀ (ns : List (Node Goldilocks)) (acc : Array Nat),
      (ns.foldl (fun buf nd => buf.push (Admissible.nodeDeg dcol dsel buf nd)) acc).size =
      acc.size + ns.length := by
    intro ns
    induction ns with
    | nil => intro acc; simp
    | cons nd rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, Array.size_push, List.length_cons]
      omega
  simpa using hgen nodes.toList #[]

/-- Soundness of `checkCircuitStructFast`: a single `O(N log N)` kernel check proves
`CircuitStructValid logBlowup c s`. -/
theorem circuitStructValid_of_fast {logBlowup : Nat} {c : KeyCircuit} {s : CircuitSummary}
    (h : checkCircuitStructFast logBlowup c s = true) :
    CircuitStructValid logBlowup c s := by
  unfold checkCircuitStructFast at h
  dsimp only at h
  let prepOk : Bool :=
    if c.preprocessedHeight == 0 then c.preprocessedWidth == 0
    else (c.preprocessedHeight &&& (c.preprocessedHeight - 1)) == 0
  have hprepDef : prepOk =
    (if c.preprocessedHeight == 0 then c.preprocessedWidth == 0
     else (c.preprocessedHeight &&& (c.preprocessedHeight - 1)) == 0) := rfl
  let preCond : Bool :=
    wireOkCircuitFast c && prepOk &&
    decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup) &&
    decide (c.lookupPrefixLen ≤ c.graph.nodes.size) &&
    nodeBoundsOkFast c &&
    prefixCtxOkList c.lookupPrefixLen c.graph.nodes.toList &&
    c.graph.nodes.toList.all isPlainNodeFast &&
    decide (c.quotientDegree ≤ 2 ^ logBlowup)
  have hpreDef : preCond =
    (wireOkCircuitFast c && prepOk &&
     decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup) &&
     decide (c.lookupPrefixLen ≤ c.graph.nodes.size) &&
     nodeBoundsOkFast c &&
     prefixCtxOkList c.lookupPrefixLen c.graph.nodes.toList &&
     c.graph.nodes.toList.all isPlainNodeFast &&
     decide (c.quotientDegree ≤ 2 ^ logBlowup)) := rfl
  change (if (!preCond) = true then false else _) = true at h
  have hpre : preCond = true := by
    cases hb : preCond
    · simp [hb] at h
    · rfl
  simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  rw [hpreDef] at hpre
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hwireF, hprepOk⟩, hlg1⟩, hlgMax⟩, hlpl⟩, hnbF⟩, hprefCtx⟩, hplain⟩, hqdLe⟩ := hpre
  rw [hprepDef] at hprepOk
  cases hlksM : checkLookupsPrefixAndMaxLen c.lookupPrefixLen c.graph.lookups.toList 0 with
  | none => rw [hlksM] at h; cases h
  | some maxLkArgs =>
    rw [hlksM] at h
    dsimp only at h
    cases hswM : sweepAffDegFast c.graph.nodes.toList with
    | none => rw [hswM] at h; cases h
    | some swRes =>
      obtain ⟨affTrie, maxA, maxB⟩ := swRes
      rw [hswM] at h
      dsimp only at h
      cases hzM : checkZerosFast c.graph.nodes.size c.quotientDegree maxB affTrie
          c.graph.zeros.toList 0 with
      | none => rw [hzM] at h; cases h
      | some userMax =>
        rw [hzM] at h
        dsimp only at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmaxEq, hmw⟩, hpw⟩, hph⟩, hmcd⟩, hlgs⟩, hqd⟩, hs2w⟩, hcc⟩, hlc⟩, hmla⟩, hum⟩, hma⟩, hmb⟩ := h
        obtain ⟨hlksPref, hmaxLkEq⟩ := checkLookupsPrefixAndMaxLen_spec c.lookupPrefixLen
          c.graph.lookups.toList 0 maxLkArgs hlksM
        obtain ⟨degs, hrecomp, hszDeg, hnoneDeg, hswSpec⟩ := sweepAffDegFast_spec hswM
        have hgetTrie : ∀ j (hj : j < degs.size), ∃ tb, affTrie.get j = some (degs[j], tb) ∧ tb ≤ maxB := by
          intro j hj
          obtain ⟨tb, ht, _, htb, _⟩ := hswSpec 0 0 (Nat.le_refl 0) j hj
          exact ⟨tb, ht, htb⟩
        obtain ⟨hzLt, hUserMaxEq, _⟩ := checkZerosFast_spec c.graph.nodes.size c.quotientDegree maxB
          affTrie degs (one_le_quotientDegree c).1 hszDeg hgetTrie c.graph.zeros.toList 0 userMax hzM
        have hlkDegEq : lookupDegreeFast c.lookupGroupSize affTrie c.graph.lookups.toList =
            c.lookupDegree degs :=
          lookupDegreeFast_eq hnoneDeg (fun j hj => by obtain ⟨tb, ht, _⟩ := hgetTrie j hj; exact ⟨tb, ht⟩)
        have hctx : c.contextsOk = true := contextsOk_of_plain hprefCtx hplain
        have hnb : c.nodeBoundsOk = true := nodeBoundsOk_of_fast hnbF
        have hqf : c.graph.quotientFits c.quotientDegree c.lookupGroupSize twoAdicity = true :=
          quotientFits_of_affine hswM hprefCtx hlpl hlksPref hzM hrecomp hmaxEq
        have hzerosAll : c.graph.zeros.all (· < c.graph.nodes.size) = true := by
          rw [array_all_eq_toList_all, List.all_eq_true]
          exact fun z hz => decide_eq_true (hzLt z hz)
        have hlksAll : c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) = true := by
          rw [array_all_eq_toList_all, List.all_eq_true]
          intro l hl
          have h1 := List.all_eq_true.mp hlksPref l hl
          simp only [lookupRoots, List.all_cons, Bool.and_eq_true] at h1 ⊢
          exact h1
        have huserFold : c.graph.zeros.foldl (fun acc z => max acc (degs.getD z 0)) 0 = userMax := by
          rw [← Array.foldl_toList]; exact hUserMaxEq.symm
        have hval : KeyCircuit.validate logBlowup c = some userMax := by
          unfold KeyCircuit.validate
          dsimp only
          by_cases h0 : c.preprocessedHeight = 0
          · simp only [h0, beq_self_eq_true, ↓reduceIte] at hprepOk ⊢
            simp only [beq_iff_eq] at hprepOk
            have hpwNe : (c.preprocessedWidth != 0) = false := by simp [hprepOk]
            have hlgOk : (decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup)) = true := by
              simp [hlg1, hlgMax]
            have hmaxOk : (max userMax (c.lookupDegree degs) != c.maxConstraintDegree) = false := by
              rw [← hlkDegEq, hmaxEq]; simp
            simp only [hpwNe, hlgOk, hlpl, hrecomp, hnb, hzerosAll, hlksAll, hctx,
              huserFold, hmaxOk, hqdLe, hqf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              bind, Option.bind, decide_true]
          · have hb0 : (c.preprocessedHeight == 0) = false := beq_false_of_ne h0
            simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hprepOk ⊢
            simp only [beq_iff_eq] at hprepOk
            have hpowNe : ((c.preprocessedHeight &&& (c.preprocessedHeight - 1)) != 0) = false := by
              simp [hprepOk]
            have hlgOk : (decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup)) = true := by
              simp [hlg1, hlgMax]
            have hmaxOk : (max userMax (c.lookupDegree degs) != c.maxConstraintDegree) = false := by
              rw [← hlkDegEq, hmaxEq]; simp
            simp only [hpowNe, hlgOk, hlpl, hrecomp, hnb, hzerosAll, hlksAll, hctx,
              huserFold, hmaxOk, hqdLe, hqf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              bind, Option.bind, decide_true]
        have hmaxNodeLe : ∀ k : Nat,
            Admissible.maxNodeDeg (2 ^ k) (2 ^ k - 1) c.graph.nodes ≤ maxA * 2 ^ k + maxB := by
          intro k
          unfold Admissible.maxNodeDeg
          rw [← Array.foldl_toList, foldl_max_le_iff]
          refine ⟨Nat.zero_le _, fun d hd => ?_⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
          have hjS : j < (Admissible.sweepDeg (2 ^ k) (2 ^ k - 1) c.graph.nodes).size := by
            simpa using hj
          have hjN : j < degs.size := by
            rw [hszDeg, ← sweepDeg_size (2 ^ k) (2 ^ k - 1) c.graph.nodes]; exact hjS
          obtain ⟨tb, _, hdLe, htbLe, hswLe⟩ := hswSpec (2 ^ k) (2 ^ k - 1) (Nat.sub_le _ _) j hjN
          have hgetEq : (Admissible.sweepDeg (2 ^ k) (2 ^ k - 1) c.graph.nodes).getD j 0 =
              (Admissible.sweepDeg (2 ^ k) (2 ^ k - 1) c.graph.nodes).toList[j] := by
            simp [Array.getD, hjS]
          rw [← hgetEq]
          exact Nat.le_trans hswLe
            (Nat.add_le_add (Nat.mul_le_mul_right (2 ^ k) hdLe) htbLe)
        refine {
          wireOk := wireOkCircuit_of_fast hwireF
          validate := by rw [hum]; exact hval
          lookupsPlainOk := circuitLookupsPlainOk_of_plain hplain hlpl hlksPref
          zerosPlainOk := circuitZerosPlainOk_of_plain hplain (by
            rw [List.all_eq_true]; exact fun z hz => decide_eq_true (hzLt z hz))
          maxNodeDeg_le := fun k => by rw [hma, hmb]; exact hmaxNodeLe k
          mainWidth_eq := hmw.symm
          preprocessedWidth_eq := hpw.symm
          preprocessedHeight_eq := hph.symm
          maxConstraintDegree_eq := hmcd.symm
          lookupGroupSize_eq := hlgs.symm
          quotientDegree_eq := hqd.symm
          stage2Width_eq := hs2w.symm
          constraintCount_eq := hcc.symm
          lookupCount_eq := hlc.symm
          maxLookupArgs_eq := by rw [hmla, hmaxLkEq]; simp
        }

/-! ### Balanced `SegTree` Per-Circuit Structural Certificate (`O(log(N/B) + B)` Kernel Stack) -/

/-- Check that the first `rem` nodes of a leaf satisfy `isLookupPrefixNode`, returning remaining
prefix length (`0` once done) or `none` on failure. -/
def prefixCtxOkLeaf : Nat → List (Node Goldilocks) → Option Nat
  | 0, _ => some 0
  | rem, [] => some rem
  | rem + 1, nd :: rest =>
    if isLookupPrefixNode nd then prefixCtxOkLeaf rem rest else none

/-- Balanced `SegTree` lookup-prefix context check (short-circuits in `O(1)` once `rem = 0`). -/
def prefixCtxOkTree : Nat → SegTree (Node Goldilocks) → Option Nat
  | 0, _ => some 0
  | rem, .leaf xs => prefixCtxOkLeaf rem xs
  | rem, .node l r =>
    match prefixCtxOkTree rem l with
    | none => none
    | some 0 => some 0
    | some rem' => prefixCtxOkTree rem' r

private theorem prefixCtxOkLeaf_zero (xs : List (Node Goldilocks)) :
    prefixCtxOkLeaf 0 xs = some 0 := rfl

private theorem prefixCtxOkLeaf_append :
    ∀ (xs ys : List (Node Goldilocks)) (rem : Nat),
      prefixCtxOkLeaf rem (xs ++ ys) =
        (prefixCtxOkLeaf rem xs).bind fun rem' => prefixCtxOkLeaf rem' ys
  | [], ys, 0 => rfl
  | [], ys, _ + 1 => rfl
  | nd :: rest, ys, 0 => rfl
  | nd :: rest, ys, rem + 1 => by
    simp only [List.cons_append, prefixCtxOkLeaf]
    split
    · exact prefixCtxOkLeaf_append rest ys rem
    · rfl

private theorem prefixCtxOkLeaf_isSome_eq :
    ∀ (rem : Nat) (xs : List (Node Goldilocks)),
      (prefixCtxOkLeaf rem xs).isSome = prefixCtxOkList rem xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | rem + 1, nd :: rest => by
    simp only [prefixCtxOkLeaf, prefixCtxOkList]
    cases h : isLookupPrefixNode nd <;> simp [prefixCtxOkLeaf_isSome_eq rem rest]

private theorem prefixCtxOkTree_eq :
    ∀ (tr : SegTree (Node Goldilocks)) (rem : Nat),
      prefixCtxOkTree rem tr = prefixCtxOkLeaf rem tr.flatten
  | .leaf _, 0 => rfl
  | .leaf _, _ + 1 => rfl
  | .node _ _, 0 => rfl
  | .node l r, rem + 1 => by
    simp only [prefixCtxOkTree, SegTree.flatten, prefixCtxOkLeaf_append, prefixCtxOkTree_eq l]
    cases hL : prefixCtxOkLeaf (rem + 1) l.flatten with
    | none => rfl
    | some rem' =>
      cases rem' with
      | zero => rfl
      | succ k => exact prefixCtxOkTree_eq r (k + 1)

private theorem prefixCtxOkTree_isSome_eq (rem : Nat) (tr : SegTree (Node Goldilocks)) :
    (prefixCtxOkTree rem tr).isSome = prefixCtxOkList rem tr.flatten := by
  rw [prefixCtxOkTree_eq, prefixCtxOkLeaf_isSome_eq]

/-- Balanced `SegTree` version of `sweepAffDegAux`, threading `(nextIdx, trie, maxA, maxB)`. -/
def sweepAffDegTree :
    SegTree (Node Goldilocks) → Nat → StructTrie (Nat × Nat) → Nat → Nat →
      Option (Nat × StructTrie (Nat × Nat) × Nat × Nat)
  | .leaf xs, i, t, maxA, maxB =>
    (sweepAffDegAux xs i t maxA maxB).map fun (t', a', b') => (i + xs.length, t', a', b')
  | .node l r, i, t, maxA, maxB =>
    match sweepAffDegTree l i t maxA maxB with
    | none => none
    | some (i1, t1, a1, b1) => sweepAffDegTree r i1 t1 a1 b1

/-- Run `sweepAffDegTree` on `nodesT` when `nodesT.length ≤ 2 ^ STR_TRIE_DEPTH`. -/
def sweepAffDegTreeFast (nodesT : SegTree (Node Goldilocks)) :
    Option (StructTrie (Nat × Nat) × Nat × Nat) :=
  if nodesT.length ≤ 2 ^ STR_TRIE_DEPTH then
    (sweepAffDegTree nodesT 0 .leaf 0 0).map fun (_, t, a, b) => (t, a, b)
  else none

private theorem sweepAffDegAux_append :
    ∀ (xs ys : List (Node Goldilocks)) (i : Nat) (t : StructTrie (Nat × Nat)) (maxA maxB : Nat),
      sweepAffDegAux (xs ++ ys) i t maxA maxB =
        (sweepAffDegAux xs i t maxA maxB).bind fun (t1, a1, b1) =>
          sweepAffDegAux ys (i + xs.length) t1 a1 b1
  | [], _, _, _, _, _ => by simp [sweepAffDegAux]
  | nd :: rest, ys, i, t, maxA, maxB => by
    simp only [List.cons_append, sweepAffDegAux, List.length_cons]
    split
    · rfl
    · rename_i d tb _
      rw [sweepAffDegAux_append rest ys (i + 1) (t.set i (d, tb)) (max maxA d) (max maxB tb)]
      have hidx : i + 1 + rest.length = i + (rest.length + 1) := by omega
      rw [hidx]

private theorem sweepAffDegTree_eq :
    ∀ (tr : SegTree (Node Goldilocks)) (i : Nat) (t : StructTrie (Nat × Nat)) (maxA maxB : Nat),
      sweepAffDegTree tr i t maxA maxB =
        (sweepAffDegAux tr.flatten i t maxA maxB).map fun (t', a', b') =>
          (i + tr.flatten.length, t', a', b')
  | .leaf _, _, _, _, _ => rfl
  | .node l r, i, t, maxA, maxB => by
    simp only [sweepAffDegTree, SegTree.flatten, sweepAffDegAux_append,
      sweepAffDegTree_eq l, List.length_append]
    cases hL : sweepAffDegAux l.flatten i t maxA maxB with
    | none => rfl
    | some resL =>
      obtain ⟨t1, a1, b1⟩ := resL
      simp only [Option.map_some, Option.bind_some, sweepAffDegTree_eq r]
      cases hR : sweepAffDegAux r.flatten (i + l.flatten.length) t1 a1 b1 with
      | none => rfl
      | some resR =>
        obtain ⟨t2, a2, b2⟩ := resR
        simp only [Option.map_some, Nat.add_assoc]

private theorem sweepAffDegTreeFast_eq (nodesT : SegTree (Node Goldilocks)) :
    sweepAffDegTreeFast nodesT = sweepAffDegFast nodesT.flatten := by
  unfold sweepAffDegTreeFast sweepAffDegFast
  rw [SegTree.length_eq_flatten_length, sweepAffDegTree_eq]
  split
  · cases sweepAffDegAux nodesT.flatten 0 .leaf 0 0 <;> rfl
  · rfl

/-- Balanced `SegTree` version of `checkZerosFast`. -/
def checkZerosTree (nNodes qd maxB : Nat) (t : StructTrie (Nat × Nat)) :
    SegTree Nat → Nat → Option Nat
  | .leaf xs, acc => checkZerosFast nNodes qd maxB t xs acc
  | .node l r, acc =>
    match checkZerosTree nNodes qd maxB t l acc with
    | none => none
    | some acc1 => checkZerosTree nNodes qd maxB t r acc1

private theorem checkZerosFast_append (nNodes qd maxB : Nat) (t : StructTrie (Nat × Nat)) :
    ∀ (xs ys : List Nat) (acc : Nat),
      checkZerosFast nNodes qd maxB t (xs ++ ys) acc =
        (checkZerosFast nNodes qd maxB t xs acc).bind fun acc1 =>
          checkZerosFast nNodes qd maxB t ys acc1
  | [], _, _ => rfl
  | z :: rest, ys, acc => by
    simp only [List.cons_append, checkZerosFast]
    split
    · split
      · rename_i d tb _
        cases hok : (if maxB ≤ 1 then true
          else if d ≤ qd + 1 && tb ≤ 1 then true
          else (List.range (twoAdicity + 1)).all fun k =>
            decide (d * (2 ^ k - 1) + tb < (qd + 1) * 2 ^ k)) with
        | false => rfl
        | true => exact checkZerosFast_append nNodes qd maxB t rest ys _
      · rfl
    · rfl

private theorem checkZerosTree_eq (nNodes qd maxB : Nat) (t : StructTrie (Nat × Nat)) :
    ∀ (tr : SegTree Nat) (acc : Nat),
      checkZerosTree nNodes qd maxB t tr acc = checkZerosFast nNodes qd maxB t tr.flatten acc
  | .leaf _, _ => rfl
  | .node l r, acc => by
    simp only [checkZerosTree, SegTree.flatten, checkZerosFast_append, checkZerosTree_eq nNodes qd maxB t l]
    cases checkZerosFast nNodes qd maxB t l.flatten acc with
    | none => rfl
    | some acc1 => exact checkZerosTree_eq nNodes qd maxB t r acc1

/-- Balanced `SegTree` version of `checkLookupsPrefixAndMaxLen`. -/
def checkLookupsPrefixAndMaxLenTree (lpl : Nat) : SegTree Lookup → Nat → Option Nat
  | .leaf xs, acc => checkLookupsPrefixAndMaxLen lpl xs acc
  | .node l r, acc =>
    match checkLookupsPrefixAndMaxLenTree lpl l acc with
    | none => none
    | some acc1 => checkLookupsPrefixAndMaxLenTree lpl r acc1

private theorem checkLookupsPrefixAndMaxLen_append (lpl : Nat) :
    ∀ (xs ys : List Lookup) (acc : Nat),
      checkLookupsPrefixAndMaxLen lpl (xs ++ ys) acc =
        (checkLookupsPrefixAndMaxLen lpl xs acc).bind fun acc1 =>
          checkLookupsPrefixAndMaxLen lpl ys acc1
  | [], _, _ => rfl
  | l :: rest, ys, acc => by
    simp only [List.cons_append, checkLookupsPrefixAndMaxLen]
    split
    · exact checkLookupsPrefixAndMaxLen_append lpl rest ys _
    · rfl

private theorem checkLookupsPrefixAndMaxLenTree_eq (lpl : Nat) :
    ∀ (tr : SegTree Lookup) (acc : Nat),
      checkLookupsPrefixAndMaxLenTree lpl tr acc =
        checkLookupsPrefixAndMaxLen lpl tr.flatten acc
  | .leaf _, _ => rfl
  | .node l r, acc => by
    simp only [checkLookupsPrefixAndMaxLenTree, SegTree.flatten,
      checkLookupsPrefixAndMaxLen_append, checkLookupsPrefixAndMaxLenTree_eq lpl l]
    cases checkLookupsPrefixAndMaxLen lpl l.flatten acc with
    | none => rfl
    | some acc1 => exact checkLookupsPrefixAndMaxLenTree_eq lpl r acc1

/-- Streaming step for `O(L)` `lookupDegreeTree` over `SegTree Lookup`. -/
def lookupDegreeStep (k : Nat) (affTrie : StructTrie (Nat × Nat))
    (st : List Lookup × Nat × Nat) (l : Lookup) : List Lookup × Nat × Nat :=
  let (curRev, curLen, maxDeg) := st
  let curRev' := l :: curRev
  let curLen' := curLen + 1
  if curLen' == k then
    ([], 0, max maxDeg (lookupGroupDegFast affTrie curRev'.reverse))
  else
    (curRev', curLen', maxDeg)

/-- Finalize any trailing partial lookup group in `lookupDegreeTree`. -/
def lookupDegreeFinalize (affTrie : StructTrie (Nat × Nat))
    (st : List Lookup × Nat × Nat) : Nat :=
  let (curRev, _, maxDeg) := st
  if curRev.isEmpty then maxDeg
  else max maxDeg (lookupGroupDegFast affTrie curRev.reverse)

/-- Balanced `SegTree` version of `lookupDegreeFast` (`O(L * arity * log N)`, `O(log(L/B) + B)` stack). -/
def lookupDegreeTree (groupSize : Nat) (affTrie : StructTrie (Nat × Nat))
    (lookupsT : SegTree Lookup) : Nat :=
  let k := max groupSize 1
  lookupDegreeFinalize affTrie (lookupsT.foldl (lookupDegreeStep k affTrie) ([], 0, 1))

private theorem lookupDegreeStep_foldl_short (k : Nat) (affTrie : StructTrie (Nat × Nat)) :
    ∀ (xs curRev : List Lookup) (init : Nat),
      curRev.length + xs.length < k →
      xs.foldl (lookupDegreeStep k affTrie) (curRev, curRev.length, init) =
        (xs.reverse ++ curRev, curRev.length + xs.length, init)
  | [], _, _, _ => by simp
  | x :: xs, curRev, init, hlt => by
    simp only [List.length_cons] at hlt
    simp only [List.foldl_cons, lookupDegreeStep]
    have hne : (curRev.length + 1 == k) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlen' : (x :: curRev).length = curRev.length + 1 := rfl
    rw [← hlen']
    have hrec := lookupDegreeStep_foldl_short k affTrie xs (x :: curRev) init (by simp; omega)
    rw [hrec]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    have hsum : curRev.length + 1 + xs.length = curRev.length + (xs.length + 1) := by omega
    rw [hsum]

private theorem list_split_last {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∃ pre last, xs = pre ++ [last]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨pre, last, h⟩ := list_split_last (b :: rest) (by simp)
    exact ⟨a :: pre, last, by simp [h]⟩

private theorem lookupDegreeStep_foldl_full (k : Nat) (hk : 1 ≤ k)
    (affTrie : StructTrie (Nat × Nat)) (chunk : List Lookup) (hck : chunk.length = k)
    (init : Nat) :
    chunk.foldl (lookupDegreeStep k affTrie) ([], 0, init) =
      ([], 0, max init (lookupGroupDegFast affTrie chunk)) := by
  have hne : chunk ≠ [] := by intro h; simp [h] at hck; omega
  obtain ⟨pre, last, hsplit⟩ := list_split_last chunk hne
  have hdlLen : pre.length = k - 1 := by
    have : (pre ++ [last]).length = k := hsplit ▸ hck
    simp at this; omega
  rw [hsplit, List.foldl_append]
  have hshort := lookupDegreeStep_foldl_short k affTrie pre [] init
    (by simp [hdlLen]; omega)
  simp only [List.length_nil, Nat.zero_add, List.append_nil] at hshort
  rw [hshort, List.foldl_cons, List.foldl_nil, lookupDegreeStep]
  have heqK : (pre.length + 1 == k) = true := beq_iff_eq.mpr (by omega)
  simp only [heqK, ↓reduceIte]
  have hrev : (last :: pre.reverse).reverse = pre ++ [last] := by
    rw [List.reverse_cons, List.reverse_reverse]
  rw [hrev]

private theorem lookupDegreeFinalize_foldl_eq (k : Nat) (hk : 1 ≤ k)
    (affTrie : StructTrie (Nat × Nat)) :
    ∀ (fuel : Nat) (ls : List Lookup) (init : Nat),
      ls.length ≤ fuel →
      lookupDegreeFinalize affTrie (ls.foldl (lookupDegreeStep k affTrie) ([], 0, init)) =
        (chunksOfAux k fuel ls).foldl (fun acc grp => max acc (lookupGroupDegFast affTrie grp)) init
  | 0, [], _, _ => by simp [lookupDegreeFinalize, chunksOfAux]
  | 0, _ :: _, _, hle => by simp at hle
  | _ + 1, [], _, _ => by simp [lookupDegreeFinalize, chunksOfAux]
  | fuel + 1, l :: rest, init, hle => by
    let ls := l :: rest
    change lookupDegreeFinalize affTrie (ls.foldl (lookupDegreeStep k affTrie) ([], 0, init)) =
      (chunksOfAux k (fuel + 1) ls).foldl (fun acc grp => max acc (lookupGroupDegFast affTrie grp)) init
    by_cases hlt : ls.length < k
    · have htake : ls.take k = ls := List.take_of_length_le (by omega)
      have hdrop : ls.drop k = [] := List.drop_of_length_le (by omega)
      have hshort := lookupDegreeStep_foldl_short k affTrie ls [] init (by simpa using hlt)
      simp only [List.length_nil, Nat.zero_add, List.append_nil] at hshort
      rw [hshort]
      unfold lookupDegreeFinalize chunksOfAux
      rw [htake, hdrop]
      have hrevNe : ls.reverse.isEmpty = false := by simp [ls]
      simp only [hrevNe, Bool.false_eq_true, ↓reduceIte, List.reverse_reverse]
      cases fuel <;> simp [chunksOfAux]
    · have hge : k ≤ ls.length := by omega
      have hlenTake : (ls.take k).length = k := by simp [List.length_take]; omega
      have hsplit : ls = ls.take k ++ ls.drop k := (List.take_append_drop k ls).symm
      have hdropLe : (ls.drop k).length ≤ fuel := by
        simp only [List.length_drop, ls, List.length_cons] at hle ⊢; omega
      have hfold : ls.foldl (lookupDegreeStep k affTrie) ([], 0, init) =
          (ls.take k ++ ls.drop k).foldl (lookupDegreeStep k affTrie) ([], 0, init) :=
        congrArg (List.foldl (lookupDegreeStep k affTrie) ([], 0, init)) hsplit
      rw [hfold, List.foldl_append, lookupDegreeStep_foldl_full k hk affTrie (ls.take k) hlenTake init]
      rw [lookupDegreeFinalize_foldl_eq k hk affTrie fuel (ls.drop k)
        (max init (lookupGroupDegFast affTrie (ls.take k))) hdropLe]
      rfl

private theorem lookupDegreeTree_eq (groupSize : Nat) (affTrie : StructTrie (Nat × Nat))
    (lookupsT : SegTree Lookup) :
    lookupDegreeTree groupSize affTrie lookupsT =
      lookupDegreeFast groupSize affTrie lookupsT.flatten := by
  unfold lookupDegreeTree lookupDegreeFast
  dsimp only
  rw [SegTree.foldl_eq_flatten_foldl]
  exact lookupDegreeFinalize_foldl_eq (max groupSize 1) (by omega) affTrie
    lookupsT.flatten.length lookupsT.flatten 1 (Nat.le_refl _)

/-- Balanced `SegTree` version of `checkCircuitStructFast`. Never flattens `nodesT`, `zerosT`, or
`lookupsT`, using `O(log(N/B) + B)` kernel stack depth even on 30,000+ node circuits. -/
def checkCircuitStructTreeFast (logBlowup : Nat)
    (mainWidth preprocessedWidth preprocessedHeight maxConstraintDegree
      lookupGroupSize lookupPrefixLen : Nat)
    (nodesT : SegTree (Node Goldilocks)) (zerosT : SegTree Nat) (lookupsT : SegTree Lookup)
    (s : CircuitSummary) : Bool :=
  let nNodes := nodesT.length
  let nZeros := zerosT.length
  let nLookups := lookupsT.length
  let qd := (max maxConstraintDegree 2 - 1).nextPowerOfTwo
  let lgEff := max lookupGroupSize 1
  let lGroups := max ((nLookups + lgEff - 1) / lgEff) 1
  let s2w := lGroups * 3
  let cc := nZeros + lGroups * 3
  let wireOk :=
    decide (mainWidth < 65536) && decide (preprocessedWidth < 65536)
      && decide (preprocessedHeight < 4294967296) && decide (maxConstraintDegree < 65536)
      && decide (lookupGroupSize < 256) && decide (lookupPrefixLen < 65536)
      && decide (nNodes < 65536) && nodesT.all nodeWireOk
      && decide (nZeros < 65536) && zerosT.all (· < 65536)
      && decide (nLookups < 65536) && lookupsT.all lookupWireOkFast
  let prepOk :=
    if preprocessedHeight == 0 then preprocessedWidth == 0
    else (preprocessedHeight &&& (preprocessedHeight - 1)) == 0
  let nbOk :=
    nodesT.all fun nd =>
      match nd with
      | .pub i => decide (i < numPublics)
      | .var col =>
        let width := match col.source with
          | .preprocessed => preprocessedWidth
          | .main => mainWidth
          | .stage2 => s2w
        decide (col.index < width)
      | _ => true
  if !(wireOk && prepOk &&
      decide (1 ≤ lookupGroupSize) && decide (lookupGroupSize ≤ maxLookupGroup) &&
      decide (lookupPrefixLen ≤ nNodes) &&
      nbOk &&
      (prefixCtxOkTree lookupPrefixLen nodesT).isSome &&
      nodesT.all isPlainNodeFast &&
      decide (qd ≤ 2 ^ logBlowup)) then false
  else
    match checkLookupsPrefixAndMaxLenTree lookupPrefixLen lookupsT 0 with
    | none => false
    | some maxLkArgs =>
      match sweepAffDegTreeFast nodesT with
      | none => false
      | some (affTrie, maxA, maxB) =>
        match checkZerosTree nNodes qd maxB affTrie zerosT 0 with
        | none => false
        | some userMax =>
          let lkDeg := lookupDegreeTree lookupGroupSize affTrie lookupsT
          (max userMax lkDeg == maxConstraintDegree) &&
          (s.mainWidth == mainWidth) &&
          (s.preprocessedWidth == preprocessedWidth) &&
          (s.preprocessedHeight == preprocessedHeight) &&
          (s.maxConstraintDegree == maxConstraintDegree) &&
          (s.lookupGroupSize == lookupGroupSize) &&
          (s.quotientDegree == qd) &&
          (s.stage2Width == s2w) &&
          (s.constraintCount == cc) &&
          (s.lookupCount == nLookups) &&
          (s.maxLookupArgs == maxLkArgs) &&
          (s.userMaxDeg == userMax) &&
          (s.maxAffA == maxA) &&
          (s.maxAffB == maxB)

private theorem checkCircuitStructTreeFast_eq {logBlowup : Nat} {c : KeyCircuit}
    {s : CircuitSummary} {nodesT : SegTree (Node Goldilocks)} {zerosT : SegTree Nat}
    {lookupsT : SegTree Lookup}
    (hNodes : c.graph.nodes.toList = nodesT.flatten)
    (hZeros : c.graph.zeros.toList = zerosT.flatten)
    (hLookups : c.graph.lookups.toList = lookupsT.flatten) :
    checkCircuitStructTreeFast logBlowup c.mainWidth c.preprocessedWidth
      c.preprocessedHeight c.maxConstraintDegree c.lookupGroupSize c.lookupPrefixLen
      nodesT zerosT lookupsT s =
    checkCircuitStructFast logBlowup c s := by
  have hszN : nodesT.length = c.graph.nodes.size := by
    rw [SegTree.length_eq_flatten_length, ← hNodes, Array.length_toList]
  have hszZ : zerosT.length = c.graph.zeros.size := by
    rw [SegTree.length_eq_flatten_length, ← hZeros, Array.length_toList]
  have hszL : lookupsT.length = c.graph.lookups.size := by
    rw [SegTree.length_eq_flatten_length, ← hLookups, Array.length_toList]
  have hqd : (max c.maxConstraintDegree 2 - 1).nextPowerOfTwo = c.quotientDegree := rfl
  have hs2w : max ((c.graph.lookups.size + max c.lookupGroupSize 1 - 1) / max c.lookupGroupSize 1) 1 * 3 =
      c.stage2Width := rfl
  have hcc : c.graph.zeros.size + c.stage2Width = c.constraintCount := rfl
  unfold checkCircuitStructTreeFast checkCircuitStructFast wireOkCircuitFast nodeBoundsOkFast
  dsimp only
  simp only [SegTree.all_eq_flatten_all, prefixCtxOkTree_isSome_eq,
    checkLookupsPrefixAndMaxLenTree_eq, sweepAffDegTreeFast_eq, checkZerosTree_eq,
    lookupDegreeTree_eq, hszN, hszZ, hszL, hqd, hs2w, hcc, ← hNodes, ← hZeros, ← hLookups]

/-- Soundness of `checkCircuitStructTreeFast`: proves `CircuitStructValid logBlowup c s` using
`O(log(N/B) + B)` kernel stack depth (zero flattening of `c.graph` arrays during checking). -/
theorem circuitStructValid_of_treeFast {logBlowup : Nat} {c : KeyCircuit} {s : CircuitSummary}
    {nodesT : SegTree (Node Goldilocks)} {zerosT : SegTree Nat} {lookupsT : SegTree Lookup}
    (hNodes : c.graph.nodes.toList = nodesT.flatten)
    (hZeros : c.graph.zeros.toList = zerosT.flatten)
    (hLookups : c.graph.lookups.toList = lookupsT.flatten)
    (h : checkCircuitStructTreeFast logBlowup c.mainWidth c.preprocessedWidth
      c.preprocessedHeight c.maxConstraintDegree c.lookupGroupSize c.lookupPrefixLen
      nodesT zerosT lookupsT s = true) :
    CircuitStructValid logBlowup c s :=
  circuitStructValid_of_fast (by rw [← checkCircuitStructTreeFast_eq hNodes hZeros hLookups]; exact h)

/-! ### Read-Only `Radix16` Sharded Witness Certificates (Zero Trie Mutations in Kernel) -/

/-- Read-only 16-way radix tree for depth-4 (`O(1)`) kernel lookups on indices `< 65536`
(every wire-valid circuit has `nodes.size < 65536`). Eliminates persistent trie mutations
(`StructTrie.set`) inside Lean 4's kernel and allows large 10,000–30,000+ node circuits to be
verified in independent parallel `SegTree` slices (`nodesWitOk_node`, `zerosWit_node`,
`affWitOk_node`). -/
inductive Radix16 (α : Type) where
  | empty
  | leaf (a : α)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix16 α)

namespace Radix16

/-- Select child `d ∈ [0, 15]` of a `Radix16.node` using a 4-comparison binary decision tree. -/
@[inline] def child {α : Type} (r : Radix16 α) (d : Nat) : Radix16 α :=
  match r with
  | .node c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    if d < 8 then
      if d < 4 then
        if d < 2 then (if d == 0 then c0 else c1)
        else (if d == 2 then c2 else c3)
      else
        if d < 6 then (if d == 4 then c4 else c5)
        else (if d == 6 then c6 else c7)
    else
      if d < 12 then
        if d < 10 then (if d == 8 then c8 else c9)
        else (if d == 10 then c10 else c11)
      else
        if d < 14 then (if d == 12 then c12 else c13)
        else (if d == 14 then c14 else c15)
  | _ => .empty

/-- Fixed-depth-4 read-only lookup for `i < 65536` (zero allocations in kernel). -/
def get {α : Type} (t : Radix16 α) (i : Nat) : Option α :=
  match child (child (child (child t (i / 4096)) ((i / 256) % 16)) ((i / 16) % 16)) (i % 16) with
  | .leaf a => some a
  | _ => none

/-- Read-only lookup with default value. -/
def getD {α : Type} (t : Radix16 α) (i : Nat) (d : α) : α :=
  (t.get i).getD d

end Radix16

/-- Per-node column/public bounds predicate matching `KeyCircuit.nodeBoundsOk`. -/
def nodeBoundsPred (mainWidth preprocessedWidth stage2Width : Nat) (nd : Node Goldilocks) : Bool :=
  match nd with
  | .pub i => decide (i < numPublics)
  | .var col =>
    let width := match col.source with
      | .preprocessed => preprocessedWidth
      | .main => mainWidth
      | .stage2 => stage2Width
    decide (col.index < width)
  | _ => true

/-- Single-node fused check against read-only witness `w : Radix16 (Nat × Nat)`:
simultaneously verifies `nodeWireOk`, `isPlainNodeFast`, lookup-prefix context (for `i < lpl`),
`nodeBoundsPred`, and the exact `(d_i, tb_i)` recurrence with bounds `(maxA, maxB)`. -/
def checkNodeWitAll (w : Radix16 (Nat × Nat))
    (mainWidth preprocessedWidth stage2Width lookupPrefixLen maxA maxB : Nat)
    (i : Nat) (nd : Node Goldilocks) : Bool :=
  nodeWireOk nd &&
  isPlainNodeFast nd &&
  (decide (lookupPrefixLen ≤ i) || isLookupPrefixNode nd) &&
  nodeBoundsPred mainWidth preprocessedWidth stage2Width nd &&
  match w.get i with
  | none => false
  | some (d, tb) =>
    decide (d ≤ maxA) && decide (tb ≤ maxB) &&
    match nd with
    | .const _ | .pub _ => d == 0 && tb == 0
    | .isTransition => d == 0 && tb == 1
    | .var _ | .isFirstRow | .isLastRow => d == 1 && tb == 0
    | .neg a => decide (a < i) && (w.get a == some (d, tb))
    | .add a b | .sub a b =>
      decide (a < i) && decide (b < i) &&
      match w.get a, w.get b with
      | some (da, ta), some (db, tb2) => d == max da db && tb == max ta tb2
      | _, _ => false
    | .mul a b =>
      decide (a < i) && decide (b < i) &&
      match w.get a, w.get b with
      | some (da, ta), some (db, tb2) =>
        decide (da + db ≤ maxNodeDegree) && d == da + db && tb == ta + tb2
      | _, _ => false

/-- Linear leaf version of `checkNodeWitAll` starting at global node index `i`. -/
def checkNodesWitList (w : Radix16 (Nat × Nat))
    (mainWidth preprocessedWidth stage2Width lookupPrefixLen maxA maxB : Nat) :
    Nat → List (Node Goldilocks) → Bool
  | _, [] => true
  | i, nd :: rest =>
    checkNodeWitAll w mainWidth preprocessedWidth stage2Width lookupPrefixLen maxA maxB i nd &&
      checkNodesWitList w mainWidth preprocessedWidth stage2Width lookupPrefixLen maxA maxB (i + 1) rest

/-- Balanced `SegTree` version of `checkNodesWitList` starting at global node index `base`. -/
def checkNodesWitTree (w : Radix16 (Nat × Nat))
    (mainWidth preprocessedWidth stage2Width lookupPrefixLen maxA maxB : Nat) :
    Nat → SegTree (Node Goldilocks) → Bool
  | base, .leaf xs =>
    checkNodesWitList w mainWidth preprocessedWidth stage2Width lookupPrefixLen maxA maxB base xs
  | base, .node l r =>
    checkNodesWitTree w mainWidth preprocessedWidth stage2Width lookupPrefixLen maxA maxB base l &&
      checkNodesWitTree w mainWidth preprocessedWidth stage2Width lookupPrefixLen maxA maxB
        (base + l.length) r

/-- Compositional per-slice predicate for `nodesT` starting at global index `base` against
read-only witness `w`. Can be split across arbitrary `SegTree` subtrees via `nodesWitOk_node`. -/
def NodesWitOk (w : Radix16 (Nat × Nat))
    (mainWidth preprocessedWidth stage2Width lookupPrefixLen maxA maxB : Nat)
    (base : Nat) (tr : SegTree (Node Goldilocks)) : Prop :=
  checkNodesWitTree w mainWidth preprocessedWidth stage2Width lookupPrefixLen maxA maxB base tr = true

/-- `O(1)` composition rule combining two independently proved `NodesWitOk` subtrees. -/
theorem nodesWitOk_node {w : Radix16 (Nat × Nat)}
    {mw pw s2w lpl maxA maxB base : Nat} {l r : SegTree (Node Goldilocks)}
    (hl : NodesWitOk w mw pw s2w lpl maxA maxB base l)
    (hr : NodesWitOk w mw pw s2w lpl maxA maxB (base + l.length) r) :
    NodesWitOk w mw pw s2w lpl maxA maxB base (.node l r) := by
  simp only [NodesWitOk, checkNodesWitTree, Bool.and_eq_true]
  exact ⟨hl, hr⟩

private theorem checkNodesWitList_append (w : Radix16 (Nat × Nat))
    (mw pw s2w lpl maxA maxB : Nat) :
    ∀ (xs ys : List (Node Goldilocks)) (i : Nat),
      checkNodesWitList w mw pw s2w lpl maxA maxB i (xs ++ ys) =
        (checkNodesWitList w mw pw s2w lpl maxA maxB i xs &&
          checkNodesWitList w mw pw s2w lpl maxA maxB (i + xs.length) ys)
  | [], _, _ => by simp [checkNodesWitList]
  | nd :: rest, ys, i => by
    simp only [List.cons_append, checkNodesWitList, List.length_cons,
      checkNodesWitList_append w mw pw s2w lpl maxA maxB rest ys (i + 1), Bool.and_assoc]
    have hidx : i + 1 + rest.length = i + (rest.length + 1) := by omega
    rw [hidx]

private theorem checkNodesWitTree_eq (w : Radix16 (Nat × Nat))
    (mw pw s2w lpl maxA maxB : Nat) :
    ∀ (tr : SegTree (Node Goldilocks)) (base : Nat),
      checkNodesWitTree w mw pw s2w lpl maxA maxB base tr =
        checkNodesWitList w mw pw s2w lpl maxA maxB base tr.flatten
  | .leaf _, _ => rfl
  | .node l r, base => by
    simp only [checkNodesWitTree, SegTree.flatten, SegTree.length_eq_flatten_length,
      checkNodesWitList_append,
      checkNodesWitTree_eq w mw pw s2w lpl maxA maxB l base,
      checkNodesWitTree_eq w mw pw s2w lpl maxA maxB r (base + l.flatten.length)]

private theorem prefixCtxOkList_of_forall :
    ∀ (lpl : Nat) (xs : List (Node Goldilocks)),
      (∀ k (hk : k < xs.length), k < lpl → isLookupPrefixNode xs[k] = true) →
      prefixCtxOkList lpl xs = true
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | lpl + 1, nd :: rest, hall => by
    simp only [prefixCtxOkList, Bool.and_eq_true]
    refine ⟨hall 0 (by simp) (by omega), prefixCtxOkList_of_forall lpl rest fun k hk hkl => ?_⟩
    exact hall (k + 1) (by simp; omega) (by omega)

private theorem degWit_matches_sweepAffDeg_go (w : Radix16 (Nat × Nat))
    (mw pw s2w lpl maxA maxB : Nat) :
    ∀ (xs : List (Node Goldilocks)) (i : Nat) (t : StructTrie (Nat × Nat)) (accA accB : Nat),
      i + xs.length ≤ 2 ^ STR_TRIE_DEPTH →
      accA ≤ maxA → accB ≤ maxB →
      (∀ j < i, t.get j = w.get j) →
      (∀ j, i ≤ j → t.get j = none) →
      checkNodesWitList w mw pw s2w lpl maxA maxB i xs = true →
      xs.all nodeWireOk = true ∧
      xs.all isPlainNodeFast = true ∧
      (∀ k (hk : k < xs.length), i + k < lpl → isLookupPrefixNode xs[k] = true) ∧
      xs.all (nodeBoundsPred mw pw s2w) = true ∧
      ∃ tOut outA outB,
        sweepAffDegAux xs i t accA accB = some (tOut, outA, outB) ∧
        outA ≤ maxA ∧ outB ≤ maxB ∧
        (∀ j < i + xs.length, tOut.get j = w.get j) ∧
        (∀ j, i + xs.length ≤ j → tOut.get j = none)
  | [], i, t, accA, accB, _, ha, hb, hinv, hnone, _ =>
    ⟨rfl, rfl, fun k hk _ => by simp at hk, rfl,
      ⟨t, accA, accB, rfl, ha, hb, by simpa using hinv, by simpa using hnone⟩⟩
  | nd :: rest, i, t, accA, accB, hcap, ha, hb, hinv, hnone, hchk => by
    simp only [checkNodesWitList, Bool.and_eq_true] at hchk
    obtain ⟨hnd, hrest⟩ := hchk
    unfold checkNodeWitAll at hnd
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hnd
    obtain ⟨⟨⟨⟨hwire, hplain⟩, hpref⟩, hnb⟩, hw⟩ := hnd
    cases hwi : w.get i with
    | none => rw [hwi] at hw; cases hw
    | some p =>
      obtain ⟨d, tb⟩ := p
      rw [hwi] at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨hdLe, htbLe⟩, hrec⟩ := hw
      have hiCap : i < 2 ^ STR_TRIE_DEPTH := by simp at hcap; omega
      have hstepAux : ∀ (nd' : Node Goldilocks),
          (match nd' with
            | .const _ | .pub _ => d == 0 && tb == 0
            | .isTransition => d == 0 && tb == 1
            | .var _ | .isFirstRow | .isLastRow => d == 1 && tb == 0
            | .neg a => decide (a < i) && (w.get a == some (d, tb))
            | .add a b | .sub a b =>
              decide (a < i) && decide (b < i) &&
              match w.get a, w.get b with
              | some (da, ta), some (db, tb2) => d == max da db && tb == max ta tb2
              | _, _ => false
            | .mul a b =>
              decide (a < i) && decide (b < i) &&
              match w.get a, w.get b with
              | some (da, ta), some (db, tb2) =>
                decide (da + db ≤ maxNodeDegree) && d == da + db && tb == ta + tb2
              | _, _ => false) = true →
          (match nd' with
            | .const _ | .pub _ => some (0, 0)
            | .isTransition => some (0, 1)
            | .var _ | .isFirstRow | .isLastRow => some (1, 0)
            | .add a b | .sub a b =>
              match t.get a, t.get b with
              | some (da, ta), some (db, tb2) => some (max da db, max ta tb2)
              | _, _ => none
            | .mul a b =>
              match t.get a, t.get b with
              | some (da, ta), some (db, tb2) =>
                if da + db ≤ maxNodeDegree then some (da + db, ta + tb2) else none
              | _, _ => none
            | .neg a => t.get a) = some (d, tb) := by
        intro nd' hrc
        cases nd' with
        | const _ | pub _ =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hrc
          rw [hrc.1, hrc.2]
        | isTransition =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hrc
          rw [hrc.1, hrc.2]
        | var _ | isFirstRow | isLastRow =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hrc
          rw [hrc.1, hrc.2]
        | neg a =>
          dsimp only
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrc
          rw [hinv a hrc.1, hrc.2]
        | add a b | sub a b =>
          dsimp only
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrc
          obtain ⟨⟨haLt, hbLt⟩, hab⟩ := hrc
          rw [hinv a haLt, hinv b hbLt]
          cases hwa : w.get a with
          | none => rw [hwa] at hab; cases hab
          | some pa =>
            cases hwb : w.get b with
            | none => rw [hwa, hwb] at hab; cases hab
            | some pb =>
              rw [hwa, hwb] at hab
              simp only [Bool.and_eq_true, beq_iff_eq] at hab
              rw [hab.1, hab.2]
        | mul a b =>
          dsimp only
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrc
          obtain ⟨⟨haLt, hbLt⟩, hab⟩ := hrc
          rw [hinv a haLt, hinv b hbLt]
          cases hwa : w.get a with
          | none => rw [hwa] at hab; cases hab
          | some pa =>
            cases hwb : w.get b with
            | none => rw [hwa, hwb] at hab; cases hab
            | some pb =>
              rw [hwa, hwb] at hab
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab
              simp only [hab.1.1, ↓reduceIte, hab.1.2, hab.2]
      have hstepPair := hstepAux nd hrec
      have hih := degWit_matches_sweepAffDeg_go w mw pw s2w lpl maxA maxB rest (i + 1)
        (t.set i (d, tb)) (max accA d) (max accB tb) (by simp at hcap; omega)
        (by omega) (by omega)
        (fun j hj => by
          rw [StructTrie.get_set t i j (d, tb) hiCap]
          by_cases hji : j = i
          · subst hji; simp [hwi]
          · simp only [hji, ↓reduceIte]; exact hinv j (by omega))
        (fun j hj => by
          rw [StructTrie.get_set t i j (d, tb) hiCap]
          have hne : j ≠ i := by omega
          simp only [hne, ↓reduceIte]; exact hnone j (by omega))
        hrest
      obtain ⟨hwireR, hplainR, hprefR, hnbR, tOut, outA, outB, hswR, hAOut, hBOut, hinvOut, hnoneOut⟩ := hih
      refine ⟨by simp [hwire, hwireR], by simp [hplain, hplainR], fun k hk hkl => ?_,
        by simp [hnb, hnbR], tOut, outA, outB, ?_, hAOut, hBOut, ?_, ?_⟩
      · cases k with
        | zero =>
          simp only [List.getElem_cons_zero]
          rcases hpref with hge | hok
          · omega
          · exact hok
        | succ k' =>
          simp only [List.getElem_cons_succ]
          exact hprefR k' (by simp at hk; omega) (by omega)
      · unfold sweepAffDegAux
        dsimp only
        rw [hstepPair]
        exact hswR
      · intro j hj
        exact hinvOut j (by simp at hj ⊢; omega)
      · intro j hj
        exact hnoneOut j (by simp at hj ⊢; omega)

/-- Read-only `Radix16` version of `checkZerosFast` (linear leaf). -/
def checkZerosWitList (nNodes qd maxB : Nat) (w : Radix16 (Nat × Nat)) :
    List Nat → Nat → Option Nat
  | [], acc => some acc
  | z :: rest, acc =>
    if z < nNodes then
      match w.get z with
      | some (d, tb) =>
        let ok :=
          if maxB ≤ 1 then true
          else if d ≤ qd + 1 && tb ≤ 1 then true
          else (List.range (twoAdicity + 1)).all fun k =>
            decide (d * (2 ^ k - 1) + tb < (qd + 1) * 2 ^ k)
        if ok then checkZerosWitList nNodes qd maxB w rest (max acc d) else none
      | none => none
    else none

/-- Read-only `Radix16` balanced `SegTree` version of `checkZerosFast`. -/
def checkZerosWitTree (nNodes qd maxB : Nat) (w : Radix16 (Nat × Nat)) :
    SegTree Nat → Nat → Option Nat
  | .leaf xs, acc => checkZerosWitList nNodes qd maxB w xs acc
  | .node l r, acc =>
    match checkZerosWitTree nNodes qd maxB w l acc with
    | none => none
    | some acc1 => checkZerosWitTree nNodes qd maxB w r acc1

/-- `O(1)` composition rule for sharding `checkZerosWitTree` across `SegTree.node`. -/
theorem zerosWit_node {nNodes qd maxB : Nat} {w : Radix16 (Nat × Nat)}
    {l r : SegTree Nat} {acc acc1 out : Nat}
    (hl : checkZerosWitTree nNodes qd maxB w l acc = some acc1)
    (hr : checkZerosWitTree nNodes qd maxB w r acc1 = some out) :
    checkZerosWitTree nNodes qd maxB w (.node l r) acc = some out := by
  simp [checkZerosWitTree, hl, hr]

private theorem checkZerosWitList_eq_fast (nNodes qd maxB : Nat)
    (w : Radix16 (Nat × Nat)) (t : StructTrie (Nat × Nat))
    (hget : ∀ j < nNodes, t.get j = w.get j) :
    ∀ (zs : List Nat) (acc : Nat),
      checkZerosWitList nNodes qd maxB w zs acc = checkZerosFast nNodes qd maxB t zs acc
  | [], _ => rfl
  | z :: rest, acc => by
    unfold checkZerosWitList checkZerosFast
    by_cases hz : z < nNodes
    · simp only [hz, ↓reduceIte, hget z hz]
      cases w.get z with
      | none => rfl
      | some p =>
        obtain ⟨d, tb⟩ := p
        dsimp only
        cases (if maxB ≤ 1 then true
          else if d ≤ qd + 1 && tb ≤ 1 then true
          else (List.range (twoAdicity + 1)).all fun k =>
            decide (d * (2 ^ k - 1) + tb < (qd + 1) * 2 ^ k)) with
        | false => rfl
        | true => exact checkZerosWitList_eq_fast nNodes qd maxB w t hget rest (max acc d)
    · simp [hz]

private theorem checkZerosWitList_append (nNodes qd maxB : Nat) (w : Radix16 (Nat × Nat)) :
    ∀ (xs ys : List Nat) (acc : Nat),
      checkZerosWitList nNodes qd maxB w (xs ++ ys) acc =
        (checkZerosWitList nNodes qd maxB w xs acc).bind fun acc1 =>
          checkZerosWitList nNodes qd maxB w ys acc1
  | [], _, _ => rfl
  | z :: rest, ys, acc => by
    simp only [List.cons_append, checkZerosWitList]
    split
    · split
      · rename_i d tb _
        cases (if maxB ≤ 1 then true
          else if d ≤ qd + 1 && tb ≤ 1 then true
          else (List.range (twoAdicity + 1)).all fun k =>
            decide (d * (2 ^ k - 1) + tb < (qd + 1) * 2 ^ k)) with
        | false => rfl
        | true => exact checkZerosWitList_append nNodes qd maxB w rest ys _
      · rfl
    · rfl

private theorem checkZerosWitTree_eq_fast (nNodes qd maxB : Nat)
    (w : Radix16 (Nat × Nat)) (t : StructTrie (Nat × Nat))
    (hget : ∀ j < nNodes, t.get j = w.get j) :
    ∀ (tr : SegTree Nat) (acc : Nat),
      checkZerosWitTree nNodes qd maxB w tr acc =
        checkZerosFast nNodes qd maxB t tr.flatten acc
  | .leaf xs, acc => checkZerosWitList_eq_fast nNodes qd maxB w t hget xs acc
  | .node l r, acc => by
    simp only [checkZerosWitTree, SegTree.flatten, checkZerosFast_append,
      checkZerosWitTree_eq_fast nNodes qd maxB w t hget l acc]
    cases checkZerosFast nNodes qd maxB t l.flatten acc with
    | none => rfl
    | some acc1 => exact checkZerosWitTree_eq_fast nNodes qd maxB w t hget r acc1

/-- Read-only `Radix16` version of `lookupArgDegFast`. -/
def lookupArgDegWit (w : Radix16 (Nat × Nat)) (l : Lookup) : Nat :=
  l.args.toList.foldl (fun acc n => max acc (w.getD n (0, 0)).1) 0

/-- Read-only `Radix16` version of `lookupGroupDegFast`. -/
def lookupGroupDegWit (w : Radix16 (Nat × Nat)) (grp : List Lookup) : Nat :=
  let pairs := grp.map fun l => ((w.getD l.multiplicity (0, 0)).1, lookupArgDegWit w l)
  let sum := pairs.foldl (fun acc p => acc + p.2) 0
  pairs.foldl (fun acc p => max acc (p.1 + (sum - p.2))) (sum + 1)

/-- Streaming step for `lookupDegreeWitTree` reading `w : Radix16 (Nat × Nat)`. -/
def lookupDegreeWitStep (k : Nat) (w : Radix16 (Nat × Nat))
    (st : List Lookup × Nat × Nat) (l : Lookup) : List Lookup × Nat × Nat :=
  let (curRev, curLen, maxDeg) := st
  let curRev' := l :: curRev
  let curLen' := curLen + 1
  if curLen' == k then
    ([], 0, max maxDeg (lookupGroupDegWit w curRev'.reverse))
  else
    (curRev', curLen', maxDeg)

/-- Finalize trailing partial lookup group for `lookupDegreeWitTree`. -/
def lookupDegreeWitFinalize (w : Radix16 (Nat × Nat)) (st : List Lookup × Nat × Nat) : Nat :=
  let (curRev, _, maxDeg) := st
  if curRev.isEmpty then maxDeg
  else max maxDeg (lookupGroupDegWit w curRev.reverse)

/-- Read-only `Radix16` balanced `SegTree` version of `lookupDegreeFast`. -/
def lookupDegreeWitTree (groupSize : Nat) (w : Radix16 (Nat × Nat))
    (lookupsT : SegTree Lookup) : Nat :=
  let k := max groupSize 1
  lookupDegreeWitFinalize w (lookupsT.foldl (lookupDegreeWitStep k w) ([], 0, 1))

private theorem lookupGroupDegWit_eq_fast (w : Radix16 (Nat × Nat)) (t : StructTrie (Nat × Nat))
    (nNodes : Nat) (hget : ∀ j < nNodes, t.get j = w.get j)
    (grp : List Lookup)
    (hgrp : ∀ l ∈ grp, l.multiplicity < nNodes ∧ ∀ a ∈ l.args.toList, a < nNodes) :
    lookupGroupDegWit w grp = lookupGroupDegFast t grp := by
  unfold lookupGroupDegWit lookupGroupDegFast
  have hmap : grp.map (fun l => ((w.getD l.multiplicity (0, 0)).1, lookupArgDegWit w l)) =
      grp.map (fun l => ((t.getD l.multiplicity (0, 0)).1, lookupArgDegFast t l)) := by
    apply List.map_congr_left
    intro l hl
    obtain ⟨hm, ha⟩ := hgrp l hl
    have hgm : w.getD l.multiplicity (0, 0) = t.getD l.multiplicity (0, 0) := by
      simp [Radix16.getD, StructTrie.getD, hget l.multiplicity hm]
    have harg : lookupArgDegWit w l = lookupArgDegFast t l := by
      unfold lookupArgDegWit lookupArgDegFast
      have hfl : ∀ (xs : List Nat) (init : Nat), (∀ a ∈ xs, a < nNodes) →
          xs.foldl (fun acc n => max acc (w.getD n (0, 0)).1) init =
          xs.foldl (fun acc n => max acc (t.getD n (0, 0)).1) init := by
        intro xs
        induction xs with
        | nil => intro _ _; rfl
        | cons x xs ih =>
          intro init hxs
          have hx : x < nNodes := hxs x (List.mem_cons_self ..)
          have hgx : w.getD x (0, 0) = t.getD x (0, 0) := by
            simp [Radix16.getD, StructTrie.getD, hget x hx]
          simp only [List.foldl_cons, hgx]
          exact ih _ fun a hmem => hxs a (List.mem_cons_of_mem _ hmem)
      exact hfl l.args.toList 0 ha
    rw [hgm, harg]
  rw [hmap]

private theorem lookupDegreeWitTree_eq_fast (groupSize nNodes : Nat)
    (w : Radix16 (Nat × Nat)) (t : StructTrie (Nat × Nat))
    (hget : ∀ j < nNodes, t.get j = w.get j)
    (lookupsT : SegTree Lookup)
    (hlks : ∀ l ∈ lookupsT.flatten, l.multiplicity < nNodes ∧ ∀ a ∈ l.args.toList, a < nNodes) :
    lookupDegreeWitTree groupSize w lookupsT = lookupDegreeFast groupSize t lookupsT.flatten := by
  rw [← lookupDegreeTree_eq groupSize t lookupsT]
  unfold lookupDegreeWitTree lookupDegreeTree
  dsimp only
  rw [SegTree.foldl_eq_flatten_foldl, SegTree.foldl_eq_flatten_foldl]
  have hgen : ∀ (xs : List Lookup) (curRev : List Lookup) (curLen maxDeg : Nat),
      (∀ l ∈ curRev, l.multiplicity < nNodes ∧ ∀ a ∈ l.args.toList, a < nNodes) →
      (∀ l ∈ xs, l.multiplicity < nNodes ∧ ∀ a ∈ l.args.toList, a < nNodes) →
      xs.foldl (lookupDegreeWitStep (max groupSize 1) w) (curRev, curLen, maxDeg) =
        xs.foldl (lookupDegreeStep (max groupSize 1) t) (curRev, curLen, maxDeg) ∧
      ∀ l ∈ (xs.foldl (lookupDegreeStep (max groupSize 1) t) (curRev, curLen, maxDeg)).1,
        l.multiplicity < nNodes ∧ ∀ a ∈ l.args.toList, a < nNodes := by
    intro xs
    induction xs with
    | nil => intro curRev _ _ hc _; exact ⟨rfl, hc⟩
    | cons x xs ih =>
      intro curRev curLen maxDeg hc hxs
      have hx := hxs x (List.mem_cons_self ..)
      have hxs' : ∀ l ∈ xs, l.multiplicity < nNodes ∧ ∀ a ∈ l.args.toList, a < nNodes :=
        fun l hl => hxs l (List.mem_cons_of_mem _ hl)
      have hc' : ∀ l ∈ (x :: curRev), l.multiplicity < nNodes ∧ ∀ a ∈ l.args.toList, a < nNodes := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hmem
        · exact hx
        · exact hc l hmem
      simp only [List.foldl_cons, lookupDegreeWitStep, lookupDegreeStep]
      by_cases hfull : (curLen + 1 == max groupSize 1) = true
      · simp only [hfull, ↓reduceIte]
        have hgrp : lookupGroupDegWit w (x :: curRev).reverse =
            lookupGroupDegFast t (x :: curRev).reverse :=
          lookupGroupDegWit_eq_fast w t nNodes hget _ (fun l hl => hc' l (List.mem_reverse.mp hl))
        rw [hgrp]
        exact ih [] 0 _ (fun _ hm => absurd hm List.not_mem_nil) hxs'
      · have hf : (curLen + 1 == max groupSize 1) = false := Bool.eq_false_iff.mpr hfull
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact ih (x :: curRev) (curLen + 1) maxDeg hc' hxs'
  obtain ⟨hfold, hrem⟩ := hgen lookupsT.flatten [] 0 1
    (fun _ hm => absurd hm List.not_mem_nil) hlks
  rw [hfold]
  unfold lookupDegreeWitFinalize lookupDegreeFinalize
  dsimp only
  split
  · rfl
  · rw [lookupGroupDegWit_eq_fast w t nNodes hget _ (fun l hl => hrem l (List.mem_reverse.mp hl))]

/-- Scalar + lookup header check paired with sharded `NodesWitOk` and `checkZerosWitTree`. -/
def checkCircuitStructWitHeader (logBlowup : Nat)
    (mainWidth preprocessedWidth preprocessedHeight maxConstraintDegree
      lookupGroupSize lookupPrefixLen nNodes nZeros : Nat)
    (w : Radix16 (Nat × Nat)) (lookupsT : SegTree Lookup) (s : CircuitSummary) : Bool :=
  let nLookups := lookupsT.length
  let qd := (max maxConstraintDegree 2 - 1).nextPowerOfTwo
  let lgEff := max lookupGroupSize 1
  let lGroups := max ((nLookups + lgEff - 1) / lgEff) 1
  let s2w := lGroups * 3
  let cc := nZeros + lGroups * 3
  let prepOk :=
    if preprocessedHeight == 0 then preprocessedWidth == 0
    else (preprocessedHeight &&& (preprocessedHeight - 1)) == 0
  decide (mainWidth < 65536) && decide (preprocessedWidth < 65536) &&
  decide (preprocessedHeight < 4294967296) && decide (maxConstraintDegree < 65536) &&
  decide (lookupGroupSize < 256) && decide (lookupPrefixLen < 65536) &&
  decide (nNodes < 65536) && decide (nZeros < 65536) &&
  decide (nLookups < 65536) && lookupsT.all lookupWireOkFast &&
  prepOk &&
  decide (1 ≤ lookupGroupSize) && decide (lookupGroupSize ≤ maxLookupGroup) &&
  decide (lookupPrefixLen ≤ nNodes) &&
  decide (qd ≤ 2 ^ logBlowup) &&
  (checkLookupsPrefixAndMaxLenTree lookupPrefixLen lookupsT 0 == some s.maxLookupArgs) &&
  (max s.userMaxDeg (lookupDegreeWitTree lookupGroupSize w lookupsT) == maxConstraintDegree) &&
  (s.mainWidth == mainWidth) &&
  (s.preprocessedWidth == preprocessedWidth) &&
  (s.preprocessedHeight == preprocessedHeight) &&
  (s.maxConstraintDegree == maxConstraintDegree) &&
  (s.lookupGroupSize == lookupGroupSize) &&
  (s.quotientDegree == qd) &&
  (s.stage2Width == s2w) &&
  (s.constraintCount == cc) &&
  (s.lookupCount == nLookups)

/-- **Sharded read-only `Radix16` witness soundness theorem**: combines:
- `hNodesWit : NodesWitOk w ... 0 nodesT` (provable in parallel ~2,000-node `decide +kernel` slices
  via `nodesWitOk_node`),
- `hZerosWit : checkZerosWitTree nodesT.length s.quotientDegree s.maxAffB w zerosT 0 = some s.userMaxDeg`
  (shardable via `zerosWit_node`), and
- `hHeader : checkCircuitStructWitHeader ... = true` (single fast scalar + lookups check)
into `CircuitStructValid logBlowup c s` with zero trie mutations in Lean's kernel! -/
theorem circuitStructValid_of_wit {logBlowup : Nat} {c : KeyCircuit} {s : CircuitSummary}
    {w : Radix16 (Nat × Nat)}
    {nodesT : SegTree (Node Goldilocks)} {zerosT : SegTree Nat} {lookupsT : SegTree Lookup}
    (hNodes : c.graph.nodes.toList = nodesT.flatten)
    (hZeros : c.graph.zeros.toList = zerosT.flatten)
    (hLookups : c.graph.lookups.toList = lookupsT.flatten)
    (hNodesWit : NodesWitOk w c.mainWidth c.preprocessedWidth s.stage2Width
      c.lookupPrefixLen s.maxAffA s.maxAffB 0 nodesT)
    (hZerosWit : checkZerosWitTree nodesT.length s.quotientDegree s.maxAffB w zerosT 0 =
      some s.userMaxDeg)
    (hHeader : checkCircuitStructWitHeader logBlowup c.mainWidth c.preprocessedWidth
      c.preprocessedHeight c.maxConstraintDegree c.lookupGroupSize c.lookupPrefixLen
      nodesT.length zerosT.length w lookupsT s = true) :
    CircuitStructValid logBlowup c s := by
  have hszN : nodesT.length = c.graph.nodes.size := by
    rw [SegTree.length_eq_flatten_length, ← hNodes, Array.length_toList]
  have hszZ : zerosT.length = c.graph.zeros.size := by
    rw [SegTree.length_eq_flatten_length, ← hZeros, Array.length_toList]
  have hszL : lookupsT.length = c.graph.lookups.size := by
    rw [SegTree.length_eq_flatten_length, ← hLookups, Array.length_toList]
  unfold checkCircuitStructWitHeader at hHeader
  dsimp only at hHeader
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hHeader
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmwLt, hpwLt⟩, hphLt⟩, hmcdLt⟩, hlgsLt⟩, hlplLt⟩,
    hnLt⟩, hzLt⟩, hlLt⟩, hlkWire⟩, hprepOk⟩, hlg1⟩, hlgMax⟩, hlplLe⟩, hqdLe⟩,
    hlkPrefM⟩, hmaxDegEq⟩, hmwEq⟩, hpwEq⟩, hphEq⟩, hmcdEq⟩, hlgsEq⟩, hqdEq⟩,
    hs2wEq⟩, hccEq⟩, hlcEq⟩ := hHeader
  have hqdDef : (max c.maxConstraintDegree 2 - 1).nextPowerOfTwo = c.quotientDegree := rfl
  have hs2wDef : max ((lookupsT.length + max c.lookupGroupSize 1 - 1) / max c.lookupGroupSize 1) 1 * 3 =
      c.stage2Width := by
    unfold KeyCircuit.stage2Width KeyCircuit.lookupGroups; rw [hszL]
  have hccDef : zerosT.length +
      max ((lookupsT.length + max c.lookupGroupSize 1 - 1) / max c.lookupGroupSize 1) 1 * 3 =
      c.constraintCount := by
    unfold KeyCircuit.constraintCount KeyCircuit.lookupGroups; rw [hszZ, hszL]
  have hqdEq' : s.quotientDegree = c.quotientDegree := by rw [hqdEq, hqdDef]
  have hs2wEq' : s.stage2Width = c.stage2Width := by rw [hs2wEq, hs2wDef]
  have hccEq' : s.constraintCount = c.constraintCount := by rw [hccEq, hccDef]
  have hcap : c.graph.nodes.toList.length ≤ 2 ^ STR_TRIE_DEPTH := by
    simp only [Array.length_toList]
    have : 65536 ≤ 2 ^ STR_TRIE_DEPTH := by decide
    omega
  have hNodesList : checkNodesWitList w c.mainWidth c.preprocessedWidth c.stage2Width
      c.lookupPrefixLen s.maxAffA s.maxAffB 0 c.graph.nodes.toList = true := by
    unfold NodesWitOk at hNodesWit
    rw [checkNodesWitTree_eq, ← hNodes, hs2wEq'] at hNodesWit
    exact hNodesWit
  obtain ⟨hwireN, hplainN, hprefForall, hnbN, affTrie, maxA', maxB', hswAux,
      hmaxALe, hmaxBLe, hgetEq, hnoneEq⟩ :=
    degWit_matches_sweepAffDeg_go w c.mainWidth c.preprocessedWidth c.stage2Width
      c.lookupPrefixLen s.maxAffA s.maxAffB c.graph.nodes.toList 0 .leaf 0 0
      (by simpa using hcap) (Nat.zero_le _) (Nat.zero_le _)
      (fun _ hj => by omega) (fun j _ => StructTrie.get_leaf j) hNodesList
  have hprefCtx : prefixCtxOkList c.lookupPrefixLen c.graph.nodes.toList = true :=
    prefixCtxOkList_of_forall c.lookupPrefixLen c.graph.nodes.toList (by simpa using hprefForall)
  have hswFast : sweepAffDegFast c.graph.nodes.toList = some (affTrie, maxA', maxB') := by
    unfold sweepAffDegFast
    simp only [hcap, ↓reduceIte]
    exact hswAux
  have hgetN : ∀ j < c.graph.nodes.size, affTrie.get j = w.get j := by
    intro j hj; exact hgetEq j (by simpa using hj)
  have hlkPrefFast : checkLookupsPrefixAndMaxLen c.lookupPrefixLen c.graph.lookups.toList 0 =
      some s.maxLookupArgs := by
    rw [checkLookupsPrefixAndMaxLenTree_eq, ← hLookups] at hlkPrefM
    exact hlkPrefM
  obtain ⟨hlksPrefAll, _⟩ := checkLookupsPrefixAndMaxLen_spec c.lookupPrefixLen
    c.graph.lookups.toList 0 s.maxLookupArgs hlkPrefFast
  have hlkDegEq : lookupDegreeWitTree c.lookupGroupSize w lookupsT =
      lookupDegreeFast c.lookupGroupSize affTrie c.graph.lookups.toList := by
    rw [hLookups]
    exact lookupDegreeWitTree_eq_fast c.lookupGroupSize c.graph.nodes.size w affTrie hgetN lookupsT
      (fun l hl => by
        rw [← hLookups] at hl
        have h1 := List.all_eq_true.mp hlksPrefAll l hl
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
        exact ⟨by omega, fun a ha => by have := h1.2 a ha; omega⟩)
  have hzFastWithMaxB : checkZerosFast c.graph.nodes.size c.quotientDegree s.maxAffB affTrie
      c.graph.zeros.toList 0 = some s.userMaxDeg := by
    rw [hszN, hqdEq'] at hZerosWit
    rw [checkZerosWitTree_eq_fast c.graph.nodes.size c.quotientDegree s.maxAffB w affTrie hgetN
      zerosT 0, ← hZeros] at hZerosWit
    exact hZerosWit
  -- Since `maxB' ≤ s.maxAffB`, upgrade `checkZerosFast` from `s.maxAffB` to `maxB'` directly via
  -- `sweepAffDegFast_spec` + `checkZerosFast_spec` and assemble `CircuitStructValid`!
  obtain ⟨degs, hrecomp, hszDeg, hnoneDeg, hswSpec⟩ := sweepAffDegFast_spec hswFast
  have hgetTrieMaxB : ∀ j (hj : j < degs.size),
      ∃ tb, affTrie.get j = some (degs[j], tb) ∧ tb ≤ s.maxAffB := by
    intro j hj
    obtain ⟨tb, ht, _, htb, _⟩ := hswSpec 0 0 (Nat.le_refl 0) j hj
    exact ⟨tb, ht, Nat.le_trans htb hmaxBLe⟩
  obtain ⟨hzLtAll, hUserMaxEq, hzFit⟩ := checkZerosFast_spec c.graph.nodes.size c.quotientDegree
    s.maxAffB affTrie degs (one_le_quotientDegree c).1 hszDeg hgetTrieMaxB
    c.graph.zeros.toList 0 s.userMaxDeg hzFastWithMaxB
  have hZerosWire : c.graph.zeros.toList.all (· < 65536) = true := by
    rw [List.all_eq_true]
    intro z hz
    have h1 := hzLtAll z hz
    exact decide_eq_true (by omega)
  have hwireFast : wireOkCircuitFast c = true := by
    unfold wireOkCircuitFast
    rw [SegTree.all_eq_flatten_all, ← hLookups] at hlkWire
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmwLt, hpwLt⟩, hphLt⟩, hmcdLt⟩, hlgsLt⟩, hlplLt⟩, by omega⟩,
      hwireN⟩, by omega⟩, hZerosWire⟩, by omega⟩, hlkWire⟩
  have hnbFast : nodeBoundsOkFast c = true := by
    unfold nodeBoundsOkFast; exact hnbN
  have hmaxEq : max s.userMaxDeg (lookupDegreeFast c.lookupGroupSize affTrie c.graph.lookups.toList) =
      c.maxConstraintDegree := by
    rw [← hlkDegEq]; exact hmaxDegEq
  have hlkDegEq2 : lookupDegreeFast c.lookupGroupSize affTrie c.graph.lookups.toList =
      c.lookupDegree degs :=
    lookupDegreeFast_eq hnoneDeg (fun j hj => by obtain ⟨tb, ht, _⟩ := hgetTrieMaxB j hj; exact ⟨tb, ht⟩)
  have hctx : c.contextsOk = true := contextsOk_of_plain hprefCtx hplainN
  have hnb : c.nodeBoundsOk = true := nodeBoundsOk_of_fast hnbFast
  have hzerosFastMaxB' : checkZerosFast c.graph.nodes.size c.quotientDegree maxB' affTrie
      c.graph.zeros.toList 0 = some s.userMaxDeg := by
    -- If `maxB' ≤ 1`, `checkZerosFast` unconditionally passes each zero with `z < nNodes` and
    -- `affTrie.get z = some (d, tb)`; if `¬ maxB' ≤ 1`, then `¬ s.maxAffB ≤ 1` too so the
    -- per-zero condition in `checkZerosFast` is identical!
    have hgen : ∀ (zs : List Nat) (acc : Nat),
        checkZerosFast c.graph.nodes.size c.quotientDegree s.maxAffB affTrie zs acc = some s.userMaxDeg →
        checkZerosFast c.graph.nodes.size c.quotientDegree maxB' affTrie zs acc = some s.userMaxDeg := by
      intro zs
      induction zs with
      | nil => intro acc h; exact h
      | cons z rest ih =>
        intro acc h
        unfold checkZerosFast at h ⊢
        by_cases hz : z < c.graph.nodes.size
        · simp only [hz, ↓reduceIte] at h ⊢
          cases htz : affTrie.get z with
          | none => rw [htz] at h; cases h
          | some p =>
            rcases p with ⟨d, tb⟩
            simp only [htz] at h ⊢
            by_cases hmb' : maxB' ≤ 1
            · simp only [hmb', ↓reduceIte]
              cases hok : (if s.maxAffB ≤ 1 then true
                else if d ≤ c.quotientDegree + 1 && tb ≤ 1 then true
                else (List.range (twoAdicity + 1)).all fun k =>
                  decide (d * (2 ^ k - 1) + tb < (c.quotientDegree + 1) * 2 ^ k)) with
              | false => simp only [hok, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true => simp only [hok, ↓reduceIte] at h; exact ih _ h
            · have hmbS : ¬ s.maxAffB ≤ 1 := by omega
              simp only [hmb', hmbS, ↓reduceIte] at h ⊢
              cases hok : (if d ≤ c.quotientDegree + 1 && tb ≤ 1 then true
                else (List.range (twoAdicity + 1)).all fun k =>
                  decide (d * (2 ^ k - 1) + tb < (c.quotientDegree + 1) * 2 ^ k)) with
              | false => simp only [hok, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true => simp only [hok, ↓reduceIte] at h ⊢; exact ih _ h
        · simp [hz] at h
    exact hgen c.graph.zeros.toList 0 hzFastWithMaxB
  have hqf : c.graph.quotientFits c.quotientDegree c.lookupGroupSize twoAdicity = true :=
    quotientFits_of_affine hswFast hprefCtx (by omega) hlksPrefAll hzerosFastMaxB' hrecomp hmaxEq
  have hzerosAll : c.graph.zeros.all (· < c.graph.nodes.size) = true := by
    rw [array_all_eq_toList_all, List.all_eq_true]
    exact fun z hz => decide_eq_true (hzLtAll z hz)
  have hlksAll : c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) = true := by
    rw [array_all_eq_toList_all, List.all_eq_true]
    intro l hl
    have h1 := List.all_eq_true.mp hlksPrefAll l hl
    simp only [lookupRoots, List.all_cons, Bool.and_eq_true] at h1 ⊢
    exact h1
  have huserFold : c.graph.zeros.foldl (fun acc z => max acc (degs.getD z 0)) 0 = s.userMaxDeg := by
    rw [← Array.foldl_toList]; exact hUserMaxEq.symm
  have hval : KeyCircuit.validate logBlowup c = some s.userMaxDeg := by
    unfold KeyCircuit.validate
    dsimp only
    by_cases h0 : c.preprocessedHeight = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte] at hprepOk ⊢
      simp only [beq_iff_eq] at hprepOk
      have hpwNe : (c.preprocessedWidth != 0) = false := by simp [hprepOk]
      have hlgOk : (decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup)) = true := by
        simp [hlg1, hlgMax]
      have hmaxOk : (max s.userMaxDeg (c.lookupDegree degs) != c.maxConstraintDegree) = false := by
        rw [← hlkDegEq2, hmaxEq]; simp
      have hqdLe' : c.quotientDegree ≤ 2 ^ logBlowup := by rw [← hqdDef]; exact hqdLe
      simp only [hpwNe, hlgOk, (by omega : c.lookupPrefixLen ≤ c.graph.nodes.size), hrecomp, hnb,
        hzerosAll, hlksAll, hctx, huserFold, hmaxOk, hqdLe', hqf, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Option.bind, decide_true]
    · have hb0 : (c.preprocessedHeight == 0) = false := beq_false_of_ne h0
      simp only [h0, ↓reduceIte, beq_iff_eq] at hprepOk
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      have hpowNe : ((c.preprocessedHeight &&& (c.preprocessedHeight - 1)) != 0) = false := by
        simp [hprepOk]
      have hlgOk : (decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup)) = true := by
        simp [hlg1, hlgMax]
      have hmaxOk : (max s.userMaxDeg (c.lookupDegree degs) != c.maxConstraintDegree) = false := by
        rw [← hlkDegEq2, hmaxEq]; simp
      have hqdLe' : c.quotientDegree ≤ 2 ^ logBlowup := by rw [← hqdDef]; exact hqdLe
      simp only [hpowNe, hlgOk, (by omega : c.lookupPrefixLen ≤ c.graph.nodes.size), hrecomp, hnb,
        hzerosAll, hlksAll, hctx, huserFold, hmaxOk, hqdLe', hqf, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Option.bind, decide_true]
  have hmaxNodeLe : ∀ k : Nat,
      Admissible.maxNodeDeg (2 ^ k) (2 ^ k - 1) c.graph.nodes ≤ s.maxAffA * 2 ^ k + s.maxAffB := by
    intro k
    unfold Admissible.maxNodeDeg
    rw [← Array.foldl_toList, foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun d hd => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    have hjS : j < (Admissible.sweepDeg (2 ^ k) (2 ^ k - 1) c.graph.nodes).size := by
      simpa using hj
    have hjN : j < degs.size := by
      rw [hszDeg, ← sweepDeg_size (2 ^ k) (2 ^ k - 1) c.graph.nodes]; exact hjS
    obtain ⟨tb, _, hdLe, htbLe, hswLe⟩ := hswSpec (2 ^ k) (2 ^ k - 1) (Nat.sub_le _ _) j hjN
    have hgetEq' : (Admissible.sweepDeg (2 ^ k) (2 ^ k - 1) c.graph.nodes).getD j 0 =
        (Admissible.sweepDeg (2 ^ k) (2 ^ k - 1) c.graph.nodes).toList[j] := by
      simp [Array.getD, hjS]
    rw [← hgetEq']
    exact Nat.le_trans hswLe
      (Nat.add_le_add (Nat.mul_le_mul_right (2 ^ k) (Nat.le_trans hdLe hmaxALe))
        (Nat.le_trans htbLe hmaxBLe))
  obtain ⟨_, hmaxLkEq⟩ := checkLookupsPrefixAndMaxLen_spec c.lookupPrefixLen
    c.graph.lookups.toList 0 s.maxLookupArgs hlkPrefFast
  exact {
    wireOk := wireOkCircuit_of_fast hwireFast
    validate := hval
    lookupsPlainOk := circuitLookupsPlainOk_of_plain hplainN (by omega) hlksPrefAll
    zerosPlainOk := circuitZerosPlainOk_of_plain hplainN (by
      rw [List.all_eq_true]; exact fun z hz => decide_eq_true (hzLtAll z hz))
    maxNodeDeg_le := hmaxNodeLe
    mainWidth_eq := hmwEq.symm
    preprocessedWidth_eq := hpwEq.symm
    preprocessedHeight_eq := hphEq.symm
    maxConstraintDegree_eq := hmcdEq.symm
    lookupGroupSize_eq := hlgsEq.symm
    quotientDegree_eq := hqdEq'.symm
    stage2Width_eq := hs2wEq'.symm
    constraintCount_eq := hccEq'.symm
    lookupCount_eq := by rw [← hszL]; exact hlcEq.symm
    maxLookupArgs_eq := by rw [hmaxLkEq]; simp
  }

/-! ## Section 3: Compositional `Pinned.keyHasForbiddenMemseg` Certificates -/

/-- Exact mirror of the node projection in `Pinned.KeyCircuit.toAdmissionView`. -/
def nodeToAdmissionView (n : Node Goldilocks) : AdmissionSpec.NodeView :=
  match n with
  | .const v => .const v.toNat
  | .var col =>
    let sv : AdmissionSpec.ColSourceView := match col.source with
      | .preprocessed => .preprocessed
      | .main => .main
      | .stage2 => .stage2
    .var ⟨sv, col.next, col.index⟩
  | .pub idx => .publicInput idx
  | .isFirstRow => .isFirstRow
  | .isLastRow => .isLastRow
  | .isTransition => .isTransition
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .neg a => .neg a

/-- Single-node step of `computeAffinesKeyAux`. -/
def computeAffinesKeyStep (allowNext : Bool) (t : StructTrie (Option AdmissionSpec.Affine))
    (i : Nat) (nd : Node Goldilocks) : Option AdmissionSpec.Affine :=
  match nd with
  | .const v => some (AdmissionSpec.Affine.constant v.toNat)
  | .var col =>
    match col.source with
    | .main =>
      if !col.next then some (AdmissionSpec.Affine.mainCur col.index)
      else if allowNext then some (AdmissionSpec.Affine.mainNext col.index)
      else none
    | _ => none
  | .neg x =>
    if x < i then (t.getD x none).map AdmissionSpec.Affine.neg else none
  | .add x y =>
    if x < i && y < i then
      match t.getD x none, t.getD y none with
      | some l, some r => some (l.add r)
      | _, _ => none
    else none
  | .sub x y =>
    if x < i && y < i then
      match t.getD x none, t.getD y none with
      | some l, some r => some (l.sub r)
      | _, _ => none
    else none
  | .mul x y =>
    if x < i && y < i then
      match t.getD x none, t.getD y none with
      | some l, some r =>
        match l.asConst?, r.asConst? with
        | some c, _ => some (r.scale c)
        | _, some c => some (l.scale c)
        | none, none => none
      | _, _ => none
    else none
  | _ => none

/-- `O(N log N)` `StructTrie`-backed mirror of `AdmissionSpec.computeAffines`. -/
def computeAffinesKeyAux (allowNext : Bool) :
    List (Node Goldilocks) → Nat → StructTrie (Option AdmissionSpec.Affine) →
      StructTrie (Option AdmissionSpec.Affine)
  | [], _, t => t
  | nd :: rest, i, t =>
    computeAffinesKeyAux allowNext rest (i + 1) (t.set i (computeAffinesKeyStep allowNext t i nd))

/-- Check every lookup has either constant zero multiplicity OR non-empty `args` with constant
non-`MEMSEG` channel tag, using `StructTrie` (`O(L log N)`). -/
def checkLookupsConstNonMemsegFast (t : StructTrie (Option AdmissionSpec.Affine)) :
    List Lookup → Bool
  | [] => true
  | l :: rest =>
    let mConst := (t.getD l.multiplicity none).bind AdmissionSpec.Affine.asConst?
    let ok :=
      if mConst == some 0 then true
      else match l.args.toList with
        | [] => false
        | chId :: _ =>
          match (t.getD chId none).bind AdmissionSpec.Affine.asConst? with
          | some chVal => chVal != AdmissionSpec.MEMSEG_CHANNEL
          | none => false
    ok && checkLookupsConstNonMemsegFast t rest

/-- `O(N log N)` certificate check discharging `Pinned.keyCircuitHasForbiddenMemseg c = false`
for every constant-channel circuit (without evaluating `circuitMemsegWidth?` or `BoolAnalysis.build`). -/
def checkCircuitConstNonMemsegFast (c : KeyCircuit) : Bool :=
  if c.graph.lookups.toList.isEmpty then true
  else if c.graph.nodes.size ≤ 2 ^ STR_TRIE_DEPTH then
    let t := computeAffinesKeyAux false c.graph.nodes.toList 0 .leaf
    checkLookupsConstNonMemsegFast t c.graph.lookups.toList
  else false

private theorem computeAffines_step_eq (allowNext : Bool) (nd : Node Goldilocks) (i : Nat)
    (out : Array (Option AdmissionSpec.Affine)) (t : StructTrie (Option AdmissionSpec.Affine))
    (hinv : ∀ j < i, out[j]! = t.getD j none) :
    (match nodeToAdmissionView nd with
      | .const c => some (AdmissionSpec.Affine.constant c)
      | .var col =>
        if col.source == .main then
          if !col.next then some (AdmissionSpec.Affine.mainCur col.index)
          else if allowNext then some (AdmissionSpec.Affine.mainNext col.index)
          else none
        else none
      | .neg x => if x < i then (out[x]!).map AdmissionSpec.Affine.neg else none
      | .add x y =>
        if x < i && y < i then
          match out[x]!, out[y]! with
          | some l, some r => some (l.add r)
          | _, _ => none
        else none
      | .sub x y =>
        if x < i && y < i then
          match out[x]!, out[y]! with
          | some l, some r => some (l.sub r)
          | _, _ => none
        else none
      | .mul x y =>
        if x < i && y < i then
          match out[x]!, out[y]! with
          | some l, some r =>
            match l.asConst?, r.asConst? with
            | some c, _ => some (r.scale c)
            | _, some c => some (l.scale c)
            | none, none => none
          | _, _ => none
        else none
      | _ => none) =
    (match nd with
      | .const v => some (AdmissionSpec.Affine.constant v.toNat)
      | .var col =>
        match col.source with
        | .main =>
          if !col.next then some (AdmissionSpec.Affine.mainCur col.index)
          else if allowNext then some (AdmissionSpec.Affine.mainNext col.index)
          else none
        | _ => none
      | .neg x => if x < i then (t.getD x none).map AdmissionSpec.Affine.neg else none
      | .add x y =>
        if x < i && y < i then
          match t.getD x none, t.getD y none with
          | some l, some r => some (l.add r)
          | _, _ => none
        else none
      | .sub x y =>
        if x < i && y < i then
          match t.getD x none, t.getD y none with
          | some l, some r => some (l.sub r)
          | _, _ => none
        else none
      | .mul x y =>
        if x < i && y < i then
          match t.getD x none, t.getD y none with
          | some l, some r =>
            match l.asConst?, r.asConst? with
            | some c, _ => some (r.scale c)
            | _, some c => some (l.scale c)
            | none, none => none
          | _, _ => none
        else none
      | _ => none) := by
  cases nd with
  | const v => rfl
  | var col => rcases col with ⟨src, nxt, idx⟩; cases src <;> rfl
  | pub _ => rfl
  | isFirstRow => rfl
  | isLastRow => rfl
  | isTransition => rfl
  | neg x =>
    by_cases hx : x < i
    · simp [nodeToAdmissionView, hx, hinv x hx]
    · simp [nodeToAdmissionView, hx]
  | add x y =>
    by_cases hxy : x < i ∧ y < i
    · simp [nodeToAdmissionView, hxy.1, hxy.2, hinv x hxy.1, hinv y hxy.2]
    · have hbf : (decide (x < i) && decide (y < i)) = false := by
        cases h1 : decide (x < i) <;> cases h2 : decide (y < i)
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hxy
      simp [nodeToAdmissionView, hbf]
  | sub x y =>
    by_cases hxy : x < i ∧ y < i
    · simp [nodeToAdmissionView, hxy.1, hxy.2, hinv x hxy.1, hinv y hxy.2]
    · have hbf : (decide (x < i) && decide (y < i)) = false := by
        cases h1 : decide (x < i) <;> cases h2 : decide (y < i)
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hxy
      simp [nodeToAdmissionView, hbf]
  | mul x y =>
    by_cases hxy : x < i ∧ y < i
    · simp [nodeToAdmissionView, hxy.1, hxy.2, hinv x hxy.1, hinv y hxy.2]
    · have hbf : (decide (x < i) && decide (y < i)) = false := by
        cases h1 : decide (x < i) <;> cases h2 : decide (y < i)
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hxy
      simp [nodeToAdmissionView, hbf]

private def affineStep (allowNext : Bool) (views : Array AdmissionSpec.NodeView)
    (acc : Array (Option AdmissionSpec.Affine)) (i : Nat) : Array (Option AdmissionSpec.Affine) :=
  let a : Option AdmissionSpec.Affine := match views[i]! with
    | .const c => some (AdmissionSpec.Affine.constant c)
    | .var col =>
      if col.source == .main then
        if !col.next then some (AdmissionSpec.Affine.mainCur col.index)
        else if allowNext then some (AdmissionSpec.Affine.mainNext col.index)
        else none
      else none
    | .neg x => if x < i then (acc[x]!).map AdmissionSpec.Affine.neg else none
    | .add x y =>
      if x < i && y < i then
        match acc[x]!, acc[y]! with
        | some l, some r => some (l.add r)
        | _, _ => none
      else none
    | .sub x y =>
      if x < i && y < i then
        match acc[x]!, acc[y]! with
        | some l, some r => some (l.sub r)
        | _, _ => none
      else none
    | .mul x y =>
      if x < i && y < i then
        match acc[x]!, acc[y]! with
        | some l, some r =>
          match l.asConst?, r.asConst? with
          | some c, _ => some (r.scale c)
          | _, some c => some (l.scale c)
          | none, none => none
        | _, _ => none
      else none
    | _ => none
  acc.push a

private theorem computeAffinesKeyAux_spec (allowNext : Bool) (nodes : Array (Node Goldilocks))
    (hcap : nodes.size ≤ 2 ^ STR_TRIE_DEPTH) :
    let affs := AdmissionSpec.computeAffines (nodes.map nodeToAdmissionView) allowNext
    let t := computeAffinesKeyAux allowNext nodes.toList 0 .leaf
    ∀ j : Nat, affs[j]?.join = t.getD j none := by
  let views := nodes.map nodeToAdmissionView
  have hloop : ∀ (k len : Nat) (hk : k + len = nodes.size)
      (out : Array (Option AdmissionSpec.Affine)) (t : StructTrie (Option AdmissionSpec.Affine)),
      out.size = k →
      (∀ j < k, out[j]! = t.getD j none) →
      (∀ j, k ≤ j → t.get j = none) →
      let outFinal := (List.range' k len 1).foldl (affineStep allowNext views) out
      let tFinal := computeAffinesKeyAux allowNext (nodes.toList.drop k) k t
      outFinal.size = nodes.size ∧
      (∀ j < nodes.size, outFinal[j]! = tFinal.getD j none) ∧
      (∀ j, nodes.size ≤ j → tFinal.get j = none) := by
    intro k len
    induction len generalizing k with
    | zero =>
      intro hk out t hsz hinv hnone
      have hkeq : k = nodes.size := by omega
      subst hkeq
      have hdrop : nodes.toList.drop nodes.size = [] := List.drop_of_length_le (by simp)
      simp only [List.range'_zero, List.foldl_nil, hdrop, computeAffinesKeyAux]
      exact ⟨hsz, hinv, hnone⟩
    | succ len ih =>
      intro hk out t hsz hinv hnone
      have hkLt : k < nodes.size := by omega
      have hkCap : k < 2 ^ STR_TRIE_DEPTH := by omega
      have hdrop : nodes.toList.drop k = nodes[k] :: nodes.toList.drop (k + 1) := by
        have h1 := List.getElem_cons_drop (as := nodes.toList) (i := k)
          (by rw [Array.length_toList]; exact hkLt)
        simpa using h1.symm
      have hbang : views[k]! = nodeToAdmissionView nodes[k] := by
        have hkM : k < views.size := by simpa [views] using hkLt
        rw [getElem!_pos views k hkM, Array.getElem_map]
      let a : Option AdmissionSpec.Affine := computeAffinesKeyStep allowNext t k nodes[k]
      have hstepPush : affineStep allowNext views out k = out.push a := by
        unfold affineStep
        rw [hbang]
        unfold a computeAffinesKeyStep
        rw [computeAffines_step_eq allowNext nodes[k] k out t hinv]
      dsimp only
      rw [List.range'_succ, List.foldl_cons, hstepPush, hdrop]
      change _ ∧ _ ∧ _
      exact ih (k + 1) (by omega) (out.push a) (t.set k a) (by simp [hsz])
        (fun j hj => by
          by_cases hjk : j = k
          · subst hjk
            have hltP : j < (out.push a).size := by simp [hsz]
            simp only [getElem!_pos (out.push a) j hltP, Array.getElem_push, hsz,
              Nat.lt_irrefl, ↓reduceDIte, StructTrie.getD, StructTrie.get_set t j j a hkCap,
              ↓reduceIte, Option.getD_some]
          · have hjLt : j < k := by omega
            have hjOut : j < out.size := by omega
            have hltP : j < (out.push a).size := by simp [hsz]; omega
            simp only [getElem!_pos (out.push a) j hltP, Array.getElem_push, hjOut, ↓reduceDIte,
              StructTrie.getD, StructTrie.get_set t k j a hkCap, hjk, ↓reduceIte]
            have hprev := hinv j hjLt
            simp only [getElem!_pos out j hjOut, StructTrie.getD] at hprev
            exact hprev)
        (fun j hj => by
          have hne : j ≠ k := by omega
          rw [StructTrie.get_set t k j a hkCap, ite_eq_right_iff.mpr (fun heq => absurd heq hne)]
          exact hnone j (by omega))
  have h0 := hloop 0 nodes.size (by omega) (Array.mkEmpty views.size) .leaf
    (by simp) (fun j hj => by omega) (fun j _ => StructTrie.get_leaf j)
  have haffEq : AdmissionSpec.computeAffines views allowNext =
      (List.range' 0 nodes.size 1).foldl (affineStep allowNext views) (Array.mkEmpty views.size) := by
    unfold AdmissionSpec.computeAffines
    dsimp only
    have hszR : [:views.size].size = nodes.size := by simp [views, Std.Legacy.Range.size]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', hszR]
    simp only [Id.run_bind, Id.run_pure]
    exact forIn_range'_yield_foldl (List.range' 0 nodes.size 1) (Array.mkEmpty views.size)
      (fun i acc => affineStep allowNext views acc i)
  dsimp only
  intro j
  rw [haffEq]
  simp only [List.drop_zero] at h0
  obtain ⟨hszF, hinvF, hnoneF⟩ := h0
  by_cases hj : j < nodes.size
  · have hjF : j < ((List.range' 0 nodes.size 1).foldl (affineStep allowNext views)
        (Array.mkEmpty views.size)).size := by rw [hszF]; exact hj
    rw [Array.getElem?_eq_getElem hjF, Option.join_some, ← getElem!_pos _ j hjF]
    exact hinvF j hj
  · have hjGe : nodes.size ≤ j := by omega
    rw [Array.getElem?_eq_none (by rw [hszF]; exact hjGe), Option.join_none, StructTrie.getD,
      hnoneF j hjGe, Option.getD_none]

/-- Empty-lookup circuits unconditionally have `Pinned.keyCircuitHasForbiddenMemseg c = false` (`O(1)`). -/
theorem keyCircuitHasForbiddenMemseg_false_of_emptyLookups {c : KeyCircuit}
    (h : c.graph.lookups.isEmpty = true) :
    Pinned.keyCircuitHasForbiddenMemseg c = false := by
  unfold Pinned.keyCircuitHasForbiddenMemseg AdmissionSpec.circuitHasForbiddenMemseg
  have hemp : (Pinned.KeyCircuit.toAdmissionView c).lookups.isEmpty = true := by
    simp [Pinned.KeyCircuit.toAdmissionView, Array.isEmpty] at h ⊢; exact h
  cases (AdmissionSpec.circuitMemsegWidth? (Pinned.KeyCircuit.toAdmissionView c)).isSome <;>
    simp [hemp]

/-- Canonical segmented `<ROM:w>` circuits unconditionally have
`Pinned.keyCircuitHasForbiddenMemseg c = false`. -/
theorem keyCircuitHasForbiddenMemseg_false_of_memseg {c : KeyCircuit}
    (h : (Pinned.keyCircuitMemsegWidth? c).isSome = true) :
    Pinned.keyCircuitHasForbiddenMemseg c = false := by
  unfold Pinned.keyCircuitHasForbiddenMemseg AdmissionSpec.circuitHasForbiddenMemseg
  unfold Pinned.keyCircuitMemsegWidth? at h
  simp [h]

/-- `O(N log N)` discharge of `Pinned.keyCircuitHasForbiddenMemseg c = false` for every
constant-channel circuit (never runs `circuitMemsegWidth?` or `BoolAnalysis.build`). -/
theorem keyCircuitHasForbiddenMemseg_false_of_constFast {c : KeyCircuit}
    (h : checkCircuitConstNonMemsegFast c = true) :
    Pinned.keyCircuitHasForbiddenMemseg c = false := by
  unfold checkCircuitConstNonMemsegFast at h
  by_cases hemp : c.graph.lookups.toList.isEmpty = true
  · exact keyCircuitHasForbiddenMemseg_false_of_emptyLookups (by
      simpa [Array.isEmpty, List.isEmpty_iff] using hemp)
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hcap
      let t := computeAffinesKeyAux false c.graph.nodes.toList 0 .leaf
      have haffs : ∀ j, (AdmissionSpec.computeAffines
          (Pinned.KeyCircuit.toAdmissionView c).nodes false)[j]?.join = t.getD j none := by
        have hv : (Pinned.KeyCircuit.toAdmissionView c).nodes =
            c.graph.nodes.map nodeToAdmissionView := rfl
        rw [hv]
        exact computeAffinesKeyAux_spec false c.graph.nodes hcap
      have hallOk : ∀ l ∈ c.graph.lookups.toList,
          ((t.getD l.multiplicity none).bind AdmissionSpec.Affine.asConst? = some 0) ∨
          (∃ chId rest, l.args.toList = chId :: rest ∧
            ∃ chVal, (t.getD chId none).bind AdmissionSpec.Affine.asConst? = some chVal ∧
              chVal ≠ AdmissionSpec.MEMSEG_CHANNEL) := by
        have hgo : ∀ ls, checkLookupsConstNonMemsegFast t ls = true →
            ∀ l ∈ ls,
              ((t.getD l.multiplicity none).bind AdmissionSpec.Affine.asConst? = some 0) ∨
              (∃ chId rest, l.args.toList = chId :: rest ∧
                ∃ chVal, (t.getD chId none).bind AdmissionSpec.Affine.asConst? = some chVal ∧
                  chVal ≠ AdmissionSpec.MEMSEG_CHANNEL) := by
          intro ls
          induction ls with
          | nil => intro _ _ hm; cases hm
          | cons l rest ih =>
            intro hchk x hx
            simp only [checkLookupsConstNonMemsegFast, Bool.and_eq_true] at hchk
            rcases List.mem_cons.mp hx with rfl | hmem
            · have h1 := hchk.1
              by_cases hm0 : ((t.getD x.multiplicity none).bind AdmissionSpec.Affine.asConst? == some 0) = true
              · exact Or.inl (beq_iff_eq.mp hm0)
              · have hm0f : ((t.getD x.multiplicity none).bind AdmissionSpec.Affine.asConst? == some 0) = false :=
                  Bool.eq_false_iff.mpr hm0
                simp only [hm0f, Bool.false_eq_true, ↓reduceIte] at h1
                cases hargs : x.args.toList with
                | nil => rw [hargs] at h1; cases h1
                | cons chId restArgs =>
                  rw [hargs] at h1
                  dsimp only at h1
                  cases hch : (t.getD chId none).bind AdmissionSpec.Affine.asConst? with
                  | none => rw [hch] at h1; cases h1
                  | some chVal =>
                    rw [hch] at h1
                    exact Or.inr ⟨chId, restArgs, rfl, chVal, hch, by simpa using h1⟩
            · exact ih hchk.2 x hmem
        exact hgo c.graph.lookups.toList h
      unfold Pinned.keyCircuitHasForbiddenMemseg AdmissionSpec.circuitHasForbiddenMemseg
      cases hmemW : (AdmissionSpec.circuitMemsegWidth? (Pinned.KeyCircuit.toAdmissionView c)).isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hle : (Pinned.KeyCircuit.toAdmissionView c).lookups.isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]
          let v := Pinned.KeyCircuit.toAdmissionView c
          let affs := AdmissionSpec.computeAffines v.nodes false
          rw [Id.run_bind, ← Array.forIn_toList]
          suffices hnone : (forIn (m := Id) v.lookups.toList
              ((none : Option Bool), (none : Option AdmissionSpec.BoolAnalysis),
                (AdmissionSpec.rawMapEmpty : Std.HashMap.Raw Nat AdmissionSpec.BoolAnalysis)) _).run.1 = none by
            rw [hnone]
            rfl
          refine list_forIn_always_yield _ _ _
            (fun (s : Option Bool × Option AdmissionSpec.BoolAnalysis × Std.HashMap.Raw Nat AdmissionSpec.BoolAnalysis) => s.1 = none)
            rfl ?_
          intro lk hlk s _
          have hlkMap : v.lookups.toList = c.graph.lookups.toList.map fun l => ⟨l.multiplicity, l.args⟩ := by
            simp [v, Pinned.KeyCircuit.toAdmissionView]
          rw [hlkMap, List.mem_map] at hlk
          obtain ⟨l, hlMem, rfl⟩ := hlk
          rcases hallOk l hlMem with hm0 | ⟨chId, restArgs, hargs, chVal, hch, hne⟩
          · have hm0' : (((AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)[l.multiplicity]?.join).bind AdmissionSpec.Affine.asConst? == some 0) = true := by
              rw [haffs l.multiplicity, hm0]; rfl
            exact ⟨(none, s.2.1, s.2.2), by simp only [hm0', ↓reduceIte]; rfl, rfl⟩
          · by_cases hm0' : (((AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)[l.multiplicity]?.join).bind AdmissionSpec.Affine.asConst? == some 0) = true
            · exact ⟨(none, s.2.1, s.2.2), by simp only [hm0', ↓reduceIte]; rfl, rfl⟩
            · have hm0f' : (((AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)[l.multiplicity]?.join).bind AdmissionSpec.Affine.asConst? == some 0) = false :=
                Bool.eq_false_iff.mpr hm0'
              have hneEmp : l.args.isEmpty = false := by
                have hszPos : l.args.size = restArgs.length + 1 := by
                  rw [← Array.length_toList, hargs]; simp
                simp [Array.isEmpty, hszPos]
              have harg0 : l.args[0]! = chId := by
                have hpos : 0 < l.args.size := by
                  rw [← Array.length_toList, hargs]; simp
                rw [getElem!_pos l.args 0 hpos]
                have : l.args[0] = l.args.toList[0]'(by simpa using hpos) := rfl
                rw [this]; simp [hargs]
              have hchEq : ((AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)[chId]?.join).bind AdmissionSpec.Affine.asConst? = some chVal := by
                rw [haffs chId]; exact hch
              have hchNe : (chVal == AdmissionSpec.MEMSEG_CHANNEL) = false := beq_false_of_ne hne
              exact ⟨(none, s.2.1, s.2.2), by simp only [hm0f', hneEmp, harg0, hchEq, hchNe, Bool.false_eq_true, ↓reduceIte]; rfl, rfl⟩
        · simp
      · simp
    · cases h

/-- Balanced `SegTree` version of `computeAffinesKeyAux`. -/
def computeAffinesKeyTree (allowNext : Bool) :
    SegTree (Node Goldilocks) → Nat → StructTrie (Option AdmissionSpec.Affine) →
      Nat × StructTrie (Option AdmissionSpec.Affine)
  | .leaf xs, i, t => (i + xs.length, computeAffinesKeyAux allowNext xs i t)
  | .node l r, i, t =>
    let (i1, t1) := computeAffinesKeyTree allowNext l i t
    computeAffinesKeyTree allowNext r i1 t1

private theorem computeAffinesKeyAux_append (allowNext : Bool) :
    ∀ (xs ys : List (Node Goldilocks)) (i : Nat) (t : StructTrie (Option AdmissionSpec.Affine)),
      computeAffinesKeyAux allowNext (xs ++ ys) i t =
        computeAffinesKeyAux allowNext ys (i + xs.length) (computeAffinesKeyAux allowNext xs i t)
  | [], _, _, _ => by simp [computeAffinesKeyAux]
  | nd :: rest, ys, i, t => by
    simp only [List.cons_append, computeAffinesKeyAux, List.length_cons,
      computeAffinesKeyAux_append allowNext rest ys (i + 1)]
    have hidx : i + 1 + rest.length = i + (rest.length + 1) := by omega
    rw [hidx]

private theorem computeAffinesKeyTree_eq (allowNext : Bool) :
    ∀ (tr : SegTree (Node Goldilocks)) (i : Nat) (t : StructTrie (Option AdmissionSpec.Affine)),
      computeAffinesKeyTree allowNext tr i t =
        (i + tr.flatten.length, computeAffinesKeyAux allowNext tr.flatten i t)
  | .leaf _, _, _ => rfl
  | .node l r, i, t => by
    simp only [computeAffinesKeyTree, SegTree.flatten, computeAffinesKeyTree_eq allowNext l,
      computeAffinesKeyTree_eq allowNext r, computeAffinesKeyAux_append, List.length_append,
      Nat.add_assoc]

/-- Balanced `SegTree` version of `checkLookupsConstNonMemsegFast`. -/
def checkLookupsConstNonMemsegTree (t : StructTrie (Option AdmissionSpec.Affine)) :
    SegTree Lookup → Bool
  | .leaf xs => checkLookupsConstNonMemsegFast t xs
  | .node l r => checkLookupsConstNonMemsegTree t l && checkLookupsConstNonMemsegTree t r

private theorem checkLookupsConstNonMemsegFast_append (t : StructTrie (Option AdmissionSpec.Affine)) :
    ∀ (xs ys : List Lookup),
      checkLookupsConstNonMemsegFast t (xs ++ ys) =
        (checkLookupsConstNonMemsegFast t xs && checkLookupsConstNonMemsegFast t ys)
  | [], _ => by simp [checkLookupsConstNonMemsegFast]
  | l :: rest, ys => by
    simp only [List.cons_append, checkLookupsConstNonMemsegFast,
      checkLookupsConstNonMemsegFast_append t rest ys, Bool.and_assoc]

private theorem checkLookupsConstNonMemsegTree_eq (t : StructTrie (Option AdmissionSpec.Affine)) :
    ∀ tr : SegTree Lookup,
      checkLookupsConstNonMemsegTree t tr = checkLookupsConstNonMemsegFast t tr.flatten
  | .leaf _ => rfl
  | .node l r => by
    simp [checkLookupsConstNonMemsegTree, SegTree.flatten, checkLookupsConstNonMemsegFast_append,
      checkLookupsConstNonMemsegTree_eq t l, checkLookupsConstNonMemsegTree_eq t r]

/-- Balanced `SegTree` version of `checkCircuitConstNonMemsegFast` (`O(log(N/B) + B)` kernel stack). -/
def checkCircuitConstNonMemsegTreeFast (nodesT : SegTree (Node Goldilocks))
    (lookupsT : SegTree Lookup) : Bool :=
  if lookupsT.isEmpty then true
  else if nodesT.length ≤ 2 ^ STR_TRIE_DEPTH then
    let (_, t) := computeAffinesKeyTree false nodesT 0 .leaf
    checkLookupsConstNonMemsegTree t lookupsT
  else false

private theorem checkCircuitConstNonMemsegTreeFast_eq {c : KeyCircuit}
    {nodesT : SegTree (Node Goldilocks)} {lookupsT : SegTree Lookup}
    (hNodes : c.graph.nodes.toList = nodesT.flatten)
    (hLookups : c.graph.lookups.toList = lookupsT.flatten) :
    checkCircuitConstNonMemsegTreeFast nodesT lookupsT = checkCircuitConstNonMemsegFast c := by
  have hszN : nodesT.length = c.graph.nodes.size := by
    rw [SegTree.length_eq_flatten_length, ← hNodes, Array.length_toList]
  unfold checkCircuitConstNonMemsegTreeFast checkCircuitConstNonMemsegFast
  simp only [SegTree.isEmpty_eq_flatten_isEmpty, hszN, computeAffinesKeyTree_eq,
    checkLookupsConstNonMemsegTree_eq, ← hNodes, ← hLookups]

/-- Soundness of `checkCircuitConstNonMemsegTreeFast`: discharges
`Pinned.keyCircuitHasForbiddenMemseg c = false` for constant-channel circuits with `O(log(N/B) + B)`
kernel stack depth (works on 10,000–30,000+ node circuits without flattening). -/
theorem keyCircuitHasForbiddenMemseg_false_of_constTreeFast {c : KeyCircuit}
    {nodesT : SegTree (Node Goldilocks)} {lookupsT : SegTree Lookup}
    (hNodes : c.graph.nodes.toList = nodesT.flatten)
    (hLookups : c.graph.lookups.toList = lookupsT.flatten)
    (h : checkCircuitConstNonMemsegTreeFast nodesT lookupsT = true) :
    Pinned.keyCircuitHasForbiddenMemseg c = false :=
  keyCircuitHasForbiddenMemseg_false_of_constFast
    (by rw [← checkCircuitConstNonMemsegTreeFast_eq hNodes hLookups]; exact h)

/-! ### Read-Only `Radix16` Sharded Constant-Channel Affine Witness Certificate -/

/-- Single-node check of read-only witness `aw : Radix16 (Option AdmissionSpec.Affine)` against
`computeAffinesKeyStep false`. -/
def checkAffNodeWit (aw : Radix16 (Option AdmissionSpec.Affine))
    (i : Nat) (nd : Node Goldilocks) : Bool :=
  match aw.get i with
  | none => false
  | some v =>
    let exp : Option AdmissionSpec.Affine := match nd with
      | .const c => some (AdmissionSpec.Affine.constant c.toNat)
      | .var col =>
        match col.source with
        | .main => if !col.next then some (AdmissionSpec.Affine.mainCur col.index) else none
        | _ => none
      | .neg x => if x < i then (aw.getD x none).map AdmissionSpec.Affine.neg else none
      | .add x y =>
        if x < i && y < i then
          match aw.getD x none, aw.getD y none with
          | some l, some r => some (l.add r)
          | _, _ => none
        else none
      | .sub x y =>
        if x < i && y < i then
          match aw.getD x none, aw.getD y none with
          | some l, some r => some (l.sub r)
          | _, _ => none
        else none
      | .mul x y =>
        if x < i && y < i then
          match aw.getD x none, aw.getD y none with
          | some l, some r =>
            match l.asConst?, r.asConst? with
            | some c, _ => some (r.scale c)
            | _, some c => some (l.scale c)
            | none, none => none
          | _, _ => none
        else none
      | _ => none
    v == exp

/-- Linear leaf version of `checkAffNodeWit`. -/
def checkAffWitList (aw : Radix16 (Option AdmissionSpec.Affine)) :
    Nat → List (Node Goldilocks) → Bool
  | _, [] => true
  | i, nd :: rest => checkAffNodeWit aw i nd && checkAffWitList aw (i + 1) rest

/-- Balanced `SegTree` version of `checkAffWitList`. -/
def checkAffWitTree (aw : Radix16 (Option AdmissionSpec.Affine)) :
    Nat → SegTree (Node Goldilocks) → Bool
  | base, .leaf xs => checkAffWitList aw base xs
  | base, .node l r => checkAffWitTree aw base l && checkAffWitTree aw (base + l.length) r

/-- Compositional per-slice predicate verifying `aw : Radix16 (Option AdmissionSpec.Affine)`
matches `computeAffinesKeyAux false` on `tr` starting at global index `base`. -/
def AffWitOk (aw : Radix16 (Option AdmissionSpec.Affine)) (base : Nat)
    (tr : SegTree (Node Goldilocks)) : Prop :=
  checkAffWitTree aw base tr = true

/-- `O(1)` composition rule combining two independently proved `AffWitOk` subtrees. -/
theorem affWitOk_node {aw : Radix16 (Option AdmissionSpec.Affine)} {base : Nat}
    {l r : SegTree (Node Goldilocks)}
    (hl : AffWitOk aw base l) (hr : AffWitOk aw (base + l.length) r) :
    AffWitOk aw base (.node l r) := by
  simp only [AffWitOk, checkAffWitTree, Bool.and_eq_true]
  exact ⟨hl, hr⟩

/-- Read-only `Radix16` lookup check ensuring every lookup has `multiplicity < nNodes` and either
constant zero multiplicity or non-empty `args` with `args[0] < nNodes` and constant non-`MEMSEG`
channel tag. -/
def checkLookupsConstNonMemsegWitList (aw : Radix16 (Option AdmissionSpec.Affine))
    (nNodes : Nat) : List Lookup → Bool
  | [] => true
  | l :: rest =>
    let ok :=
      if l.multiplicity < nNodes &&
          ((aw.getD l.multiplicity none).bind AdmissionSpec.Affine.asConst? == some 0) then true
      else match l.args.toList with
        | [] => false
        | chId :: _ =>
          chId < nNodes &&
          match (aw.getD chId none).bind AdmissionSpec.Affine.asConst? with
          | some chVal => chVal != AdmissionSpec.MEMSEG_CHANNEL
          | none => false
    ok && checkLookupsConstNonMemsegWitList aw nNodes rest

/-- Balanced `SegTree` version of `checkLookupsConstNonMemsegWitList`. -/
def checkLookupsConstNonMemsegWitTree (aw : Radix16 (Option AdmissionSpec.Affine))
    (nNodes : Nat) : SegTree Lookup → Bool
  | .leaf xs => checkLookupsConstNonMemsegWitList aw nNodes xs
  | .node l r =>
    checkLookupsConstNonMemsegWitTree aw nNodes l &&
      checkLookupsConstNonMemsegWitTree aw nNodes r

/-- Compositional per-slice predicate for constant non-`MEMSEG` lookups against read-only `aw`. -/
def ConstLookupsWitOk (aw : Radix16 (Option AdmissionSpec.Affine)) (nNodes : Nat)
    (lookupsT : SegTree Lookup) : Prop :=
  checkLookupsConstNonMemsegWitTree aw nNodes lookupsT = true

/-- `O(1)` composition rule combining two `ConstLookupsWitOk` subtrees. -/
theorem constLookupsWitOk_node {aw : Radix16 (Option AdmissionSpec.Affine)} {nNodes : Nat}
    {l r : SegTree Lookup}
    (hl : ConstLookupsWitOk aw nNodes l) (hr : ConstLookupsWitOk aw nNodes r) :
    ConstLookupsWitOk aw nNodes (.node l r) := by
  simp only [ConstLookupsWitOk, checkLookupsConstNonMemsegWitTree, Bool.and_eq_true]
  exact ⟨hl, hr⟩

private theorem checkAffWitList_append (aw : Radix16 (Option AdmissionSpec.Affine)) :
    ∀ (xs ys : List (Node Goldilocks)) (i : Nat),
      checkAffWitList aw i (xs ++ ys) =
        (checkAffWitList aw i xs && checkAffWitList aw (i + xs.length) ys)
  | [], _, _ => by simp [checkAffWitList]
  | nd :: rest, ys, i => by
    simp only [List.cons_append, checkAffWitList, List.length_cons,
      checkAffWitList_append aw rest ys (i + 1), Bool.and_assoc]
    have hidx : i + 1 + rest.length = i + (rest.length + 1) := by omega
    rw [hidx]

private theorem checkAffWitTree_eq (aw : Radix16 (Option AdmissionSpec.Affine)) :
    ∀ (tr : SegTree (Node Goldilocks)) (base : Nat),
      checkAffWitTree aw base tr = checkAffWitList aw base tr.flatten
  | .leaf _, _ => rfl
  | .node l r, base => by
    simp only [checkAffWitTree, SegTree.flatten, SegTree.length_eq_flatten_length,
      checkAffWitList_append,
      checkAffWitTree_eq aw l base, checkAffWitTree_eq aw r (base + l.flatten.length)]

private theorem option_affine_beq_eq {a b : Option AdmissionSpec.Affine}
    (h : (a == b) = true) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => cases h
  | some x =>
    cases b with
    | none => cases h
    | some y =>
      rcases x with ⟨cx, tx⟩
      rcases y with ⟨cy, ty⟩
      have h' : (cx == cy && tx == ty) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2]

private theorem affWit_matches_computeAffines_go (aw : Radix16 (Option AdmissionSpec.Affine)) :
    ∀ (xs : List (Node Goldilocks)) (i : Nat) (t : StructTrie (Option AdmissionSpec.Affine)),
      i + xs.length ≤ 2 ^ STR_TRIE_DEPTH →
      (∀ j < i, t.get j = aw.get j) →
      (∀ j, i ≤ j → t.get j = none) →
      checkAffWitList aw i xs = true →
      (∀ j < i + xs.length, (computeAffinesKeyAux false xs i t).get j = aw.get j) ∧
      (∀ j, i + xs.length ≤ j → (computeAffinesKeyAux false xs i t).get j = none)
  | [], i, t, _, hinv, hnone, _ =>
    ⟨fun j hj => hinv j (by simpa using hj), fun j hj => hnone j (by simpa using hj)⟩
  | nd :: rest, i, t, hcap, hinv, hnone, hchk => by
    simp only [checkAffWitList, Bool.and_eq_true] at hchk
    obtain ⟨hnd, hrest⟩ := hchk
    unfold checkAffNodeWit at hnd
    cases hawi : aw.get i with
    | none => rw [hawi] at hnd; cases hnd
    | some v =>
      rw [hawi] at hnd
      have hveq := option_affine_beq_eq hnd
      have hiCap : i < 2 ^ STR_TRIE_DEPTH := by simp at hcap; omega
      have hgetD : ∀ x < i, t.getD x none = aw.getD x none := fun x hx => by
        simp [StructTrie.getD, Radix16.getD, hinv x hx]
      have hstepEq : computeAffinesKeyStep false t i nd = v := by
        rw [hveq]
        unfold computeAffinesKeyStep
        cases nd with
        | const _ | pub _ | isFirstRow | isLastRow | isTransition => rfl
        | var col => rcases col with ⟨src, nxt, idx⟩; cases src <;> rfl
        | neg x =>
          by_cases hx : x < i
          · simp [hx, hgetD x hx]
          · simp [hx]
        | add x y | sub x y | mul x y =>
          by_cases hxy : x < i ∧ y < i
          · simp [hxy.1, hxy.2, hgetD x hxy.1, hgetD y hxy.2]
          · have hbf : (decide (x < i) && decide (y < i)) = false := by
              cases h1 : decide (x < i) <;> cases h2 : decide (y < i)
              · rfl
              · rfl
              · rfl
              · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hxy
            simp [hbf]
      unfold computeAffinesKeyAux
      rw [hstepEq]
      have hih := affWit_matches_computeAffines_go aw rest (i + 1) (t.set i v)
        (by simp at hcap; omega)
        (fun j hj => by
          rw [StructTrie.get_set t i j v hiCap]
          by_cases hji : j = i
          · subst hji; simp [hawi]
          · simp only [hji, ↓reduceIte]; exact hinv j (by omega))
        (fun j hj => by
          rw [StructTrie.get_set t i j v hiCap]
          have hne : j ≠ i := by omega
          simp only [hne, ↓reduceIte]; exact hnone j (by omega))
        hrest
      exact ⟨fun j hj => hih.1 j (by simp at hj ⊢; omega),
        fun j hj => hih.2 j (by simp at hj ⊢; omega)⟩

private theorem checkLookupsConstNonMemsegWitList_append
    (aw : Radix16 (Option AdmissionSpec.Affine)) (nNodes : Nat) :
    ∀ (xs ys : List Lookup),
      checkLookupsConstNonMemsegWitList aw nNodes (xs ++ ys) =
        (checkLookupsConstNonMemsegWitList aw nNodes xs &&
          checkLookupsConstNonMemsegWitList aw nNodes ys)
  | [], _ => by simp [checkLookupsConstNonMemsegWitList]
  | l :: rest, ys => by
    simp only [List.cons_append, checkLookupsConstNonMemsegWitList,
      checkLookupsConstNonMemsegWitList_append aw nNodes rest ys, Bool.and_assoc]

private theorem checkLookupsConstNonMemsegWitTree_eq
    (aw : Radix16 (Option AdmissionSpec.Affine)) (nNodes : Nat) :
    ∀ tr : SegTree Lookup,
      checkLookupsConstNonMemsegWitTree aw nNodes tr =
        checkLookupsConstNonMemsegWitList aw nNodes tr.flatten
  | .leaf _ => rfl
  | .node l r => by
    simp [checkLookupsConstNonMemsegWitTree, SegTree.flatten,
      checkLookupsConstNonMemsegWitList_append,
      checkLookupsConstNonMemsegWitTree_eq aw nNodes l,
      checkLookupsConstNonMemsegWitTree_eq aw nNodes r]

private theorem checkLookupsConstNonMemsegFast_of_wit
    (aw : Radix16 (Option AdmissionSpec.Affine)) (t : StructTrie (Option AdmissionSpec.Affine))
    (nNodes : Nat) (hget : ∀ j < nNodes, t.get j = aw.get j) :
    ∀ ls : List Lookup,
      checkLookupsConstNonMemsegWitList aw nNodes ls = true →
      checkLookupsConstNonMemsegFast t ls = true
  | [], _ => rfl
  | l :: rest, h => by
    simp only [checkLookupsConstNonMemsegWitList, checkLookupsConstNonMemsegFast,
      Bool.and_eq_true] at h ⊢
    refine ⟨?_, checkLookupsConstNonMemsegFast_of_wit aw t nNodes hget rest h.2⟩
    have h1 := h.1
    by_cases hm : decide (l.multiplicity < nNodes) = true ∧
        ((aw.getD l.multiplicity none).bind AdmissionSpec.Affine.asConst? == some 0) = true
    · have hgm : t.getD l.multiplicity none = aw.getD l.multiplicity none := by
        simp [StructTrie.getD, Radix16.getD, hget l.multiplicity (of_decide_eq_true hm.1)]
      rw [hgm, hm.2]; rfl
    · simp only [hm, ↓reduceIte] at h1
      by_cases hm0 : ((t.getD l.multiplicity none).bind AdmissionSpec.Affine.asConst? == some 0) = true
      · simp [hm0]
      · have hm0f : ((t.getD l.multiplicity none).bind AdmissionSpec.Affine.asConst? == some 0) = false :=
          Bool.eq_false_iff.mpr hm0
        simp only [hm0f, Bool.false_eq_true, ↓reduceIte]
        cases hargs : l.args.toList with
        | nil => rw [hargs] at h1; cases h1
        | cons chId restArgs =>
          rw [hargs] at h1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          have hgc : t.getD chId none = aw.getD chId none := by
            simp [StructTrie.getD, Radix16.getD, hget chId h1.1]
          dsimp only
          rw [hgc]
          exact h1.2

/-- **Sharded read-only `Radix16` affine witness soundness theorem**: discharges
`Pinned.keyCircuitHasForbiddenMemseg c = false` for arbitrarily large constant-channel circuits
(such as 10,046-node `Blake3::compress`) with zero trie mutations in Lean's kernel! -/
theorem keyCircuitHasForbiddenMemseg_false_of_constWit {c : KeyCircuit}
    {aw : Radix16 (Option AdmissionSpec.Affine)}
    {nodesT : SegTree (Node Goldilocks)} {lookupsT : SegTree Lookup}
    (hNodes : c.graph.nodes.toList = nodesT.flatten)
    (hLookups : c.graph.lookups.toList = lookupsT.flatten)
    (hCap : nodesT.length ≤ 2 ^ STR_TRIE_DEPTH)
    (hAffWit : AffWitOk aw 0 nodesT)
    (hLookupsWit : ConstLookupsWitOk aw nodesT.length lookupsT) :
    Pinned.keyCircuitHasForbiddenMemseg c = false := by
  have hszN : nodesT.length = c.graph.nodes.size := by
    rw [SegTree.length_eq_flatten_length, ← hNodes, Array.length_toList]
  have hAffList : checkAffWitList aw 0 c.graph.nodes.toList = true := by
    unfold AffWitOk at hAffWit
    rw [checkAffWitTree_eq, ← hNodes] at hAffWit
    exact hAffWit
  obtain ⟨hget, _⟩ := affWit_matches_computeAffines_go aw c.graph.nodes.toList 0 .leaf
    (by simpa [hszN] using hCap) (fun _ hj => by omega) (fun j _ => StructTrie.get_leaf j) hAffList
  have hLksList : checkLookupsConstNonMemsegWitList aw c.graph.nodes.size c.graph.lookups.toList = true := by
    unfold ConstLookupsWitOk at hLookupsWit
    rw [checkLookupsConstNonMemsegWitTree_eq, hszN, ← hLookups] at hLookupsWit
    exact hLookupsWit
  refine keyCircuitHasForbiddenMemseg_false_of_constFast ?_
  unfold checkCircuitConstNonMemsegFast
  by_cases hemp : c.graph.lookups.toList.isEmpty = true
  · simp [hemp]
  · have hcap' : c.graph.nodes.size ≤ 2 ^ STR_TRIE_DEPTH := by omega
    simp only [hemp, hcap', ↓reduceIte]
    exact checkLookupsConstNonMemsegFast_of_wit aw _ c.graph.nodes.size
      (fun j hj => hget j (by simpa using hj)) c.graph.lookups.toList hLksList

/-- A checked read-only affine witness agrees with `computeAffines` on every node index. -/
theorem computeAffines_join_of_affWit {c : KeyCircuit}
    {aw : Radix16 (Option AdmissionSpec.Affine)} {nodesT : SegTree (Node Goldilocks)}
    (hNodes : c.graph.nodes.toList = nodesT.flatten)
    (hCap : nodesT.length ≤ 2 ^ STR_TRIE_DEPTH)
    (hAffWit : AffWitOk aw 0 nodesT) :
    ∀ j < c.graph.nodes.size,
      (AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)[j]?.join =
        aw.getD j none := by
  have hszN : nodesT.length = c.graph.nodes.size := by
    rw [SegTree.length_eq_flatten_length, ← hNodes, Array.length_toList]
  have hAffList : checkAffWitList aw 0 c.graph.nodes.toList = true := by
    unfold AffWitOk at hAffWit
    rw [checkAffWitTree_eq, ← hNodes] at hAffWit
    exact hAffWit
  obtain ⟨hget, _⟩ := affWit_matches_computeAffines_go aw c.graph.nodes.toList 0 .leaf
    (by simpa [hszN] using hCap) (fun _ hj => by omega) (fun j _ => StructTrie.get_leaf j) hAffList
  have hv : (Pinned.KeyCircuit.toAdmissionView c).nodes =
      c.graph.nodes.map nodeToAdmissionView := rfl
  intro j hj
  rw [hv, computeAffinesKeyAux_spec false c.graph.nodes (by omega)]
  simp [StructTrie.getD, Radix16.getD, hget j (by simpa using hj)]

/-- Post-`computeAffines` body of `AdmissionSpec.circuitHasForbiddenMemseg`, allowing
dynamic-channel circuits to skip `circuitMemsegWidth?` and supply `computeAffines` directly. -/
def circuitHasForbiddenMemsegBody (c : AdmissionSpec.CircuitView)
    (affs : Array (Option AdmissionSpec.Affine)) : Bool := Id.run do
  let mut baOpt : Option AdmissionSpec.BoolAnalysis := none
  let mut gCache : Std.HashMap.Raw Nat AdmissionSpec.BoolAnalysis := AdmissionSpec.rawMapEmpty
  for lk in c.lookups do
    let mConst := (affs[lk.multiplicity]?.join).bind AdmissionSpec.Affine.asConst?
    if mConst == some 0 then continue
    if lk.args.isEmpty then return true
    let chId := lk.args[0]!
    let chAff := affs[chId]?.join
    if let some chVal := chAff.bind AdmissionSpec.Affine.asConst? then
      if chVal == AdmissionSpec.MEMSEG_CHANNEL then return true
      else continue
    let ba ← match baOpt with
      | some ba => pure ba
      | none =>
        let built := AdmissionSpec.BoolAnalysis.build c.nodes c.zeros affs
        baOpt := some built
        pure built
    if let some ca := chAff then
      if ba.isProvenBoolAff ca then continue
    let (boundOpt, gc') := ba.provenNonnegUpperBound? c.nodes c.zeros chId affs gCache
    gCache := gc'
    match boundOpt with
    | some ub => if ub < AdmissionSpec.MEMSEG_CHANNEL then continue else return true
    | none => return true
  return false

/-- Discharge `Pinned.keyCircuitHasForbiddenMemseg c = false` for a dynamic-channel circuit
without ever evaluating `circuitMemsegWidth?`. -/
theorem keyCircuitHasForbiddenMemseg_false_of_body {c : KeyCircuit}
    (affs : Array (Option AdmissionSpec.Affine))
    (haffs : affs = AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)
    (hbody : circuitHasForbiddenMemsegBody (Pinned.KeyCircuit.toAdmissionView c) affs = false) :
    Pinned.keyCircuitHasForbiddenMemseg c = false := by
  subst haffs
  unfold Pinned.keyCircuitHasForbiddenMemseg AdmissionSpec.circuitHasForbiddenMemseg
  cases (AdmissionSpec.circuitMemsegWidth? (Pinned.KeyCircuit.toAdmissionView c)).isSome
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (Pinned.KeyCircuit.toAdmissionView c).lookups.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hbody
    · rfl
  · rfl

private theorem list_forIn_none_transfer {α γ δ : Type}
    (f : α → Option Bool × γ → Id (ForInStep (Option Bool × γ)))
    (g : α → Option Bool × δ → Id (ForInStep (Option Bool × δ)))
    (hstep : ∀ x (c1 : γ) (c2 : δ),
      (∃ c1', f x (none, c1) = .done (some true, c1')) ∨
      (∃ c1' c2', f x (none, c1) = .yield (none, c1') ∧ g x (none, c2) = .yield (none, c2'))) :
    ∀ (L : List α) (c1 : γ) (c2 : δ),
      (forIn (m := Id) L (none, c1) f).run.1 ≠ some true →
      (forIn (m := Id) L (none, c2) g).run.1 = none
  | [], _, _, _ => rfl
  | x :: xs, c1, c2, h => by
    rw [List.forIn_cons] at h ⊢
    rcases hstep x c1 c2 with ⟨c1', hdone⟩ | ⟨c1', c2', hfy, hgy⟩
    · rw [hdone] at h; exact absurd rfl h
    · rw [hfy] at h; rw [hgy]
      exact list_forIn_none_transfer f g hstep xs c1' c2' h

private theorem circuitHasExplicitForbiddenMemseg_false_of_full
    {c : AdmissionSpec.CircuitView}
    (h : AdmissionSpec.circuitHasForbiddenMemseg c = false) :
    AdmissionSpec.circuitHasExplicitForbiddenMemseg c = false := by
  unfold AdmissionSpec.circuitHasForbiddenMemseg at h
  unfold AdmissionSpec.circuitHasExplicitForbiddenMemseg
  cases hm : (AdmissionSpec.circuitMemsegWidth? c).isSome
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases he : c.lookups.isEmpty
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
      generalize haffDef : AdmissionSpec.computeAffines c.nodes false = affs at h ⊢
      rw [Id.run_bind, ← Array.forIn_toList] at h ⊢
      suffices hnoneG : (forIn (m := Id) c.lookups.toList ((none : Option Bool), PUnit.unit) _).run.1 = none by
        rw [hnoneG]
        rfl
      refine list_forIn_none_transfer _ _ ?_ c.lookups.toList
        (none, AdmissionSpec.rawMapEmpty) PUnit.unit
        (by
          split at h
          · rename_i r heq
            have hrf : r = false := h
            subst hrf
            exact fun h' => by rw [h'] at heq; cases heq
          · rename_i heq
            exact fun h' => by rw [h'] at heq; cases heq)
      intro lk s1 _
      clear h hm he haffDef
      by_cases hm0 : (((affs[lk.multiplicity]?.join).bind AdmissionSpec.Affine.asConst?) == some 0) = true
      · exact Or.inr ⟨s1, PUnit.unit, by simp only [hm0, ↓reduceIte]; rfl, by simp only [hm0, ↓reduceIte]; rfl⟩
      · have hm0f : (((affs[lk.multiplicity]?.join).bind AdmissionSpec.Affine.asConst?) == some 0) = false :=
          Bool.eq_false_iff.mpr hm0
        by_cases hemp : lk.args.isEmpty = true
        · exact Or.inl ⟨s1, by simp only [hm0f, hemp, Bool.false_eq_true, ↓reduceIte]; rfl⟩
        · have hempf : lk.args.isEmpty = false := Bool.eq_false_iff.mpr hemp
          cases hch : (affs[lk.args[0]!]?.join).bind AdmissionSpec.Affine.asConst? with
          | some chVal =>
            by_cases hmemC : (chVal == AdmissionSpec.MEMSEG_CHANNEL) = true
            · exact Or.inl ⟨s1, by simp only [hm0f, hempf, hmemC, Bool.false_eq_true, ↓reduceIte]; rfl⟩
            · have hmemCf : (chVal == AdmissionSpec.MEMSEG_CHANNEL) = false := Bool.eq_false_iff.mpr hmemC
              have hoptF : ((some chVal : Option Nat) == some AdmissionSpec.MEMSEG_CHANNEL) = false := by
                simpa using hmemCf
              exact Or.inr ⟨s1, PUnit.unit,
                by simp only [hm0f, hempf, hmemCf, Bool.false_eq_true, ↓reduceIte]; rfl,
                by simp only [hm0f, hempf, hoptF, Bool.false_eq_true, ↓reduceIte]; rfl⟩
          | none =>
            have hoptF : ((none : Option Nat) == some AdmissionSpec.MEMSEG_CHANNEL) = false := rfl
            rcases s1 with ⟨baOpt, gc⟩
            have hStepBA : ∀ (ba : AdmissionSpec.BoolAnalysis) (baOpt' : Option AdmissionSpec.BoolAnalysis),
                (∃ c1',
                  (match affs[lk.args[0]!]?.join with
                    | some ca =>
                      if ba.isProvenBoolAff ca = true then pure (ForInStep.yield ((none : Option Bool), baOpt', gc))
                      else
                        match (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).1 with
                        | some ub =>
                          if ub < AdmissionSpec.MEMSEG_CHANNEL then
                            pure (ForInStep.yield (none, baOpt', (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).2))
                          else
                            pure (ForInStep.done (some true, baOpt', (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).2))
                        | none =>
                          pure (ForInStep.done (some true, baOpt', (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).2))
                    | _ =>
                      match (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).1 with
                      | some ub =>
                        if ub < AdmissionSpec.MEMSEG_CHANNEL then
                          pure (ForInStep.yield (none, baOpt', (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).2))
                        else
                          pure (ForInStep.done (some true, baOpt', (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).2))
                      | none =>
                        pure (ForInStep.done (some true, baOpt', (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).2))
                  : Id _) = .done (some true, c1')) ∨
                (∃ c1',
                  (match affs[lk.args[0]!]?.join with
                    | some ca =>
                      if ba.isProvenBoolAff ca = true then pure (ForInStep.yield ((none : Option Bool), baOpt', gc))
                      else
                        match (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).1 with
                        | some ub =>
                          if ub < AdmissionSpec.MEMSEG_CHANNEL then
                            pure (ForInStep.yield (none, baOpt', (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).2))
                          else
                            pure (ForInStep.done (some true, baOpt', (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).2))
                        | none =>
                          pure (ForInStep.done (some true, baOpt', (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).2))
                    | _ =>
                      match (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).1 with
                      | some ub =>
                        if ub < AdmissionSpec.MEMSEG_CHANNEL then
                          pure (ForInStep.yield (none, baOpt', (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).2))
                        else
                          pure (ForInStep.done (some true, baOpt', (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).2))
                      | none =>
                        pure (ForInStep.done (some true, baOpt', (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).2))
                  : Id _) = .yield (none, c1')) := by
              intro ba baOpt'
              cases hca : affs[lk.args[0]!]?.join with
              | none =>
                cases hbd : (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).1 with
                | none => exact Or.inl ⟨_, rfl⟩
                | some ub =>
                  by_cases hub : ub < AdmissionSpec.MEMSEG_CHANNEL
                  · exact Or.inr ⟨_, by simp only [hub, ↓reduceIte]; rfl⟩
                  · exact Or.inl ⟨_, by simp only [hub, ↓reduceIte]; rfl⟩
              | some ca =>
                by_cases hb : ba.isProvenBoolAff ca = true
                · exact Or.inr ⟨_, by simp only [hb, ↓reduceIte]; rfl⟩
                · have hbf : ba.isProvenBoolAff ca = false := Bool.eq_false_iff.mpr hb
                  cases hbd : (ba.provenNonnegUpperBound? c.nodes c.zeros lk.args[0]! affs gc).1 with
                  | none => exact Or.inl ⟨_, by simp only [hbf, Bool.false_eq_true, ↓reduceIte]; rfl⟩
                  | some ub =>
                    by_cases hub : ub < AdmissionSpec.MEMSEG_CHANNEL
                    · exact Or.inr ⟨_, by simp only [hbf, Bool.false_eq_true, hub, ↓reduceIte]; rfl⟩
                    · exact Or.inl ⟨_, by simp only [hbf, Bool.false_eq_true, hub, ↓reduceIte]; rfl⟩
            cases baOpt with
            | some ba =>
              rcases hStepBA ba (some ba) with ⟨c1', hd⟩ | ⟨c1', hy⟩
              · exact Or.inl ⟨c1', by simp only [hm0f, hempf, Bool.false_eq_true, ↓reduceIte, pure_bind]; exact hd⟩
              · exact Or.inr ⟨c1', PUnit.unit,
                  by simp only [hm0f, hempf, Bool.false_eq_true, ↓reduceIte, pure_bind]; exact hy,
                  by simp only [hm0f, hempf, hoptF, Bool.false_eq_true, ↓reduceIte]; rfl⟩
            | none =>
              let built := AdmissionSpec.BoolAnalysis.build c.nodes c.zeros affs
              rcases hStepBA built (some built) with ⟨c1', hd⟩ | ⟨c1', hy⟩
              · exact Or.inl ⟨c1', by simp only [hm0f, hempf, Bool.false_eq_true, ↓reduceIte, pure_bind]; exact hd⟩
              · exact Or.inr ⟨c1', PUnit.unit,
                  by simp only [hm0f, hempf, Bool.false_eq_true, ↓reduceIte, pure_bind]; exact hy,
                  by simp only [hm0f, hempf, hoptF, Bool.false_eq_true, ↓reduceIte]; rfl⟩
    · simp
  · simp

/-- Compositional per-circuit assembly of `Pinned.keyHasForbiddenMemseg key = false`:
proving `Pinned.keyCircuitHasForbiddenMemseg key.circuits[i] = false` for every circuit
unconditionally discharges `Pinned.keyHasForbiddenMemseg key = false`! -/
theorem keyHasForbiddenMemseg_false_of_perCircuit {key : Key}
    (h : ∀ i (hi : i < key.circuits.size), Pinned.keyCircuitHasForbiddenMemseg key.circuits[i] = false) :
    Pinned.keyHasForbiddenMemseg key = false := by
  unfold Pinned.keyHasForbiddenMemseg AdmissionSpec.systemHasForbiddenMemseg
  have hfull : (key.circuits.map Pinned.KeyCircuit.toAdmissionView).any
      AdmissionSpec.circuitHasForbiddenMemseg = false := by
    rw [Bool.eq_false_iff]
    intro hany
    rw [Array.any_eq_true] at hany
    obtain ⟨i, hi, hc⟩ := hany
    have hi' : i < key.circuits.size := by simpa using hi
    have hfalse := h i hi'
    unfold Pinned.keyCircuitHasForbiddenMemseg at hfalse
    simp only [Array.getElem_map] at hc
    rw [hfalse] at hc; cases hc
  have hexpl : (key.circuits.map Pinned.KeyCircuit.toAdmissionView).any
      AdmissionSpec.circuitHasExplicitForbiddenMemseg = false := by
    rw [Bool.eq_false_iff]
    intro hany
    rw [Array.any_eq_true] at hany
    obtain ⟨i, hi, hc⟩ := hany
    have hi' : i < key.circuits.size := by simpa using hi
    have hfalse := circuitHasExplicitForbiddenMemseg_false_of_full (h i hi')
    simp only [Array.getElem_map] at hc
    rw [hfalse] at hc; cases hc
  split <;> assumption

/-! ## Section 4: `O(C)` Key-Level Summary Assembly & `KeyStructuralFacts` -/

/-- Structural `List`-based trailer check on `(preprocessedIndices, summaries)`. -/
def trailerOkSummariesAux :
    List (Option Nat) → List CircuitSummary → Nat → Nat → Option (Nat × Nat)
  | [], [], ranked, maxPrepLog => some (ranked, maxPrepLog)
  | idx :: idxs, s :: ss, ranked, maxPrepLog =>
    let hasPrep := s.preprocessedHeight != 0
    match idx with
    | none => if hasPrep then none else trailerOkSummariesAux idxs ss ranked maxPrepLog
    | some v =>
      if !hasPrep || v != ranked then none
      else trailerOkSummariesAux idxs ss (ranked + 1) (max maxPrepLog (Nat.log2 s.preprocessedHeight))
  | _, _, _, _ => none

/-- `O(C)` trailer check reading only `params`, `preprocessedCommit`, `preprocessedIndices`, and
`summaries`. -/
def trailerOkSummaries (params : KeyParams) (commit : Option (Array Digest))
    (indices : List (Option Nat)) (summaries : List CircuitSummary) : Bool :=
  match trailerOkSummariesAux indices summaries 0 0 with
  | none => false
  | some (ranked, maxPrepLog) =>
    match commit with
    | none => ranked == 0
    | some cap =>
      if ranked == 0 then false
      else
        let shift := min params.capHeight (maxPrepLog + params.logBlowup)
        decide (shift < 16) && cap.size == 2 ^ shift

private theorem trailerOk_of_summaries {key : Key} {summaries : List CircuitSummary}
    (hlen : summaries.length = key.circuits.size)
    (hph : ∀ i (hi : i < key.circuits.size),
      key.circuits[i].preprocessedHeight = (summaries[i]'(by omega)).preprocessedHeight)
    (ht : trailerOkSummaries key.params key.preprocessedCommit
      key.preprocessedIndices.toList summaries = true) :
    key.trailerOk = true := by
  unfold trailerOkSummaries at ht
  cases haux : trailerOkSummariesAux key.preprocessedIndices.toList summaries 0 0 with
  | none => rw [haux] at ht; cases ht
  | some p =>
    obtain ⟨rankedOut, maxLogOut⟩ := p
    rw [haux] at ht
    -- Length of `preprocessedIndices` equals `summaries.length = key.circuits.size`
    have hauxLen : ∀ (is : List (Option Nat)) (ss : List CircuitSummary) r m res,
        trailerOkSummariesAux is ss r m = some res → is.length = ss.length := by
      intro is
      induction is with
      | nil => intro ss r m res h; cases ss with | nil => rfl | cons _ _ => cases h
      | cons i is ih =>
        intro ss r m res h
        cases ss with
        | nil => cases h
        | cons s ss =>
          unfold trailerOkSummariesAux at h
          cases i with
          | none =>
            dsimp only at h; split at h
            · cases h
            · simp [ih ss _ _ _ h]
          | some v =>
            dsimp only at h; split at h
            · cases h
            · simp [ih ss _ _ _ h]
    have hisz : key.preprocessedIndices.size = key.circuits.size := by
      have := hauxLen _ _ _ _ _ haux
      simp only [Array.length_toList] at this
      omega
    -- Step-by-step match with `Key.trailerOk`'s loop
    have hloop : ∀ (k len : Nat) (hk : k + len = key.circuits.size) (r m : Nat),
        trailerOkSummariesAux (key.preprocessedIndices.toList.drop k) (summaries.drop k) r m =
          some (rankedOut, maxLogOut) →
        (forIn (m := Id) (List.range' k len 1) ((none : Option Bool), r, m)
          (fun ci s =>
            let c := key.circuits.getD ci default
            let hasPrep := c.preprocessedHeight != 0
            match key.preprocessedIndices.getD ci none with
            | none =>
              if hasPrep = true then pure (ForInStep.done (some false, s.2.1, s.2.2))
              else pure (ForInStep.yield (none, s.2.1, s.2.2))
            | some v =>
              if (!hasPrep || v != s.2.1) = true then
                pure (ForInStep.done (some false, s.2.1, s.2.2))
              else
                pure (ForInStep.yield (none, s.2.1 + 1, max s.2.2 (Nat.log2 c.preprocessedHeight))))).run =
        (none, rankedOut, maxLogOut) := by
      intro k len
      induction len generalizing k with
      | zero =>
        intro hk r m h
        have hkeq : k = key.circuits.size := by omega
        subst hkeq
        have hd1 : key.preprocessedIndices.toList.drop key.circuits.size = [] :=
          List.drop_of_length_le (by simp [hisz])
        have hd2 : summaries.drop key.circuits.size = [] :=
          List.drop_of_length_le (by omega)
        rw [hd1, hd2] at h
        simp only [trailerOkSummariesAux, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      | succ len ih =>
        intro hk r m h
        have hkC : k < key.circuits.size := by omega
        have hkI : k < key.preprocessedIndices.size := by omega
        have hkS : k < summaries.length := by omega
        have hd1 : key.preprocessedIndices.toList.drop k =
            key.preprocessedIndices[k] :: key.preprocessedIndices.toList.drop (k + 1) := by
          have h1 := List.getElem_cons_drop (as := key.preprocessedIndices.toList) (i := k)
            (by rw [Array.length_toList]; exact hkI)
          simpa using h1.symm
        have hd2 : summaries.drop k = summaries[k] :: summaries.drop (k + 1) :=
          (List.getElem_cons_drop (as := summaries) (i := k) hkS).symm
        have hcGetD : key.circuits.getD k default = key.circuits[k] := by simp [Array.getD, hkC]
        have hiGetD : key.preprocessedIndices.getD k none = key.preprocessedIndices[k] := by
          simp [Array.getD, hkI]
        rw [hd1, hd2] at h
        unfold trailerOkSummariesAux at h
        dsimp only at h
        rw [List.range'_succ, List.forIn_cons]
        dsimp only
        rw [hcGetD, hiGetD, hph k hkC]
        cases hidx : key.preprocessedIndices[k] with
        | none =>
          rw [hidx] at h
          dsimp only at h ⊢
          by_cases hp : ((summaries[k].preprocessedHeight != 0) = true)
          · simp [hp] at h
          · simp only [hp] at h ⊢
            exact ih (k + 1) (by omega) r m h
        | some v =>
          rw [hidx] at h
          dsimp only at h ⊢
          by_cases hbad : ((!(summaries[k].preprocessedHeight != 0) || v != r) = true)
          · simp [hbad] at h
          · simp only [hbad] at h ⊢
            exact ih (k + 1) (by omega) (r + 1) (max m (Nat.log2 summaries[k].preprocessedHeight)) h
    have h0 := hloop 0 key.circuits.size (by omega) 0 0 (by simpa using haux)
    unfold Key.trailerOk
    dsimp only
    have hne : (key.preprocessedIndices.size != key.circuits.size) = false := by
      simp [hisz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hszR : [:key.circuits.size].size = key.circuits.size := by simp [Std.Legacy.Range.size]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', hszR, Id.run_bind]
    have hstR : [:key.circuits.size].start = 0 := rfl
    have hstpR : [:key.circuits.size].step = 1 := rfl
    rw [hstR, hstpR]
    suffices h0' : (forIn (m := Id) (List.range' 0 key.circuits.size 1) ((none : Option Bool), 0, 0) _).run =
        (none, rankedOut, maxLogOut) by
      rw [h0']
      cases hcomm : key.preprocessedCommit with
      | none =>
        rw [hcomm] at ht
        exact ht
      | some cap =>
        rw [hcomm] at ht
        by_cases hr : rankedOut = 0
        · simp [hr] at ht
        · have hrb : (rankedOut == 0) = false := beq_false_of_ne hr
          simp only [hrb, Bool.false_eq_true, ↓reduceIte] at ht ⊢
          exact ht
    exact h0

private theorem trailerOkSummaries_none_all_none {params : KeyParams}
    {indices : List (Option Nat)} {summaries : List CircuitSummary}
    (ht : trailerOkSummaries params none indices summaries = true) :
    indices.all Option.isNone = true := by
  unfold trailerOkSummaries at ht
  cases haux : trailerOkSummariesAux indices summaries 0 0 with
  | none => rw [haux] at ht; cases ht
  | some p =>
    obtain ⟨ranked, maxLog⟩ := p
    rw [haux] at ht
    have hr0 : ranked = 0 := beq_iff_eq.mp ht
    subst hr0
    have hmono : ∀ (is : List (Option Nat)) (ss : List CircuitSummary) (r m rOut mOut : Nat),
        trailerOkSummariesAux is ss r m = some (rOut, mOut) →
        r ≤ rOut ∧ (r = rOut → is.all Option.isNone = true) := by
      intro is
      induction is with
      | nil =>
        intro ss r m rOut mOut h
        cases ss with
        | nil => simp only [trailerOkSummariesAux, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨by omega, fun _ => rfl⟩
        | cons _ _ => cases h
      | cons i is ih =>
        intro ss r m rOut mOut h
        cases ss with
        | nil => cases h
        | cons s ss =>
          unfold trailerOkSummariesAux at h
          dsimp only at h
          cases i with
          | none =>
            dsimp only at h
            by_cases hp : (s.preprocessedHeight != 0) = true
            · simp [hp] at h
            · simp only [hp] at h
              obtain ⟨hle, hall⟩ := ih ss r m rOut mOut h
              exact ⟨hle, fun heq => by simp [hall heq]⟩
          | some v =>
            dsimp only at h
            by_cases hbad : (!(s.preprocessedHeight != 0) || v != r) = true
            · simp [hbad] at h
            · simp only [hbad] at h
              obtain ⟨hle, _⟩ := ih ss (r + 1) _ rOut mOut h
              exact ⟨by omega, fun heq => by omega⟩
    exact (hmono indices summaries 0 0 0 maxLog haux).2 rfl

/-- Monotone scalar upper bound on `Admissible.zetaDegree c (2^k) (2^k)` at `k = maxLogDeg`. -/
def zetaDegreeUpper (maxLogDeg : Nat) (s : CircuitSummary) : Nat :=
  let n := 2 ^ maxLogDeg
  max ((max s.lookupGroupSize 1 + 1) * max (s.maxAffA * n + s.maxAffB) n)
    (n * s.quotientDegree + n)

/-- `O(C)` scalar upper bound on `Admissible.zetaBound sys` from `summaries`. -/
def summariesZetaBound (maxLogDeg : Nat) (summaries : List CircuitSummary) : Nat :=
  summaries.foldl (fun acc s => max acc (zetaDegreeUpper maxLogDeg s)) 0

private theorem foldr_max_eq_foldl_max {α : Type} (xs : List α) (f : α → Nat) :
    (xs.map f).foldr max 0 = xs.foldl (fun acc x => max acc (f x)) 0 := by
  have hgen : ∀ (ys : List α) (init : Nat),
      ys.foldl (fun acc x => max acc (f x)) init = max init ((ys.map f).foldr max 0) := by
    intro ys
    induction ys with
    | nil => intro init; simp
    | cons y ys ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.foldr_cons, ih, Nat.max_assoc]
  simpa using (hgen xs 0).symm

private theorem foldr_max_le_iff {xs : List Nat} {bound : Nat} :
    xs.foldr max 0 ≤ bound ↔ ∀ x ∈ xs, x ≤ bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Nat.max_le, List.mem_cons, forall_eq_or_imp, ih]

private theorem zetaBound_le_summaries {key : Key} {sys : System Goldilocks Digest}
    {summaries : List CircuitSummary}
    (hcirc : sys.circuits = key.circuits.map KeyCircuit.toCircuit)
    (hlen : summaries.length = key.circuits.size)
    (hval : ∀ i (hi : i < key.circuits.size),
      CircuitStructValid key.params.logBlowup key.circuits[i] (summaries[i]'(by omega))) :
    Admissible.zetaBound sys ≤ summariesZetaBound sys.maxLogDegree summaries := by
  unfold Admissible.zetaBound summariesZetaBound
  rw [foldr_max_le_iff]
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨c, hcMem, rfl⟩ := hx
  rw [hcirc, Array.toList_map, List.mem_map] at hcMem
  obtain ⟨kc, hkcMem, rfl⟩ := hcMem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hkcMem
  have hiC : i < key.circuits.size := by simpa using hi
  have hv := hval i hiC
  let s := summaries[i]'(by omega)
  have hsMem : s ∈ summaries := List.getElem_mem (by omega)
  have hbound : zetaDegreeUpper sys.maxLogDegree s ≤
      summaries.foldl (fun acc s => max acc (zetaDegreeUpper sys.maxLogDegree s)) 0 :=
    foldl_max_ge_mem summaries (zetaDegreeUpper sys.maxLogDegree) 0 hsMem
  refine Nat.le_trans ?_ hbound
  rw [foldr_max_le_iff]
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨k, hkMem, rfl⟩ := hy
  have hkLe : k ≤ sys.maxLogDegree := by
    have := List.mem_range.mp hkMem; omega
  have hpowLe : 2 ^ k ≤ 2 ^ sys.maxLogDegree := Nat.pow_le_pow_right (by omega) hkLe
  unfold Admissible.zetaDegree zetaDegreeUpper
  have hlg : (key.circuits.toList[i]'hi).toCircuit.lookupGroupSize = s.lookupGroupSize := by
    simpa [KeyCircuit.toCircuit] using hv.lookupGroupSize_eq
  have hqd : (key.circuits.toList[i]'hi).toCircuit.quotientDegree = s.quotientDegree := by
    simpa [KeyCircuit.toCircuit, Circuit.quotientDegree, KeyCircuit.quotientDegree] using hv.quotientDegree_eq
  have hnd : Admissible.maxNodeDeg (2 ^ k) (2 ^ k - 1) (key.circuits.toList[i]'hi).toCircuit.graph.nodes ≤
      s.maxAffA * 2 ^ k + s.maxAffB := by
    simpa [KeyCircuit.toCircuit] using hv.maxNodeDeg_le k
  have hmax1 : max (2 ^ k) (2 ^ k - 1) = 2 ^ k := Nat.max_eq_left (Nat.sub_le (2 ^ k) 1)
  rw [hlg, hqd, hmax1]
  have hleft :
      (max s.lookupGroupSize 1 + 1) * max (Admissible.maxNodeDeg (2 ^ k) (2 ^ k - 1) (key.circuits.toList[i]'hi).toCircuit.graph.nodes) (2 ^ k) ≤
      (max s.lookupGroupSize 1 + 1) * max (s.maxAffA * 2 ^ sys.maxLogDegree + s.maxAffB) (2 ^ sys.maxLogDegree) := by
    apply Nat.mul_le_mul_left
    exact Nat.max_le.mpr ⟨
      Nat.le_trans (Nat.le_trans hnd (Nat.add_le_add_right (Nat.mul_le_mul_left s.maxAffA hpowLe) s.maxAffB))
        (Nat.le_max_left _ _),
      Nat.le_trans hpowLe (Nat.le_max_right _ _)⟩
  have hright :
      2 ^ k * s.quotientDegree + 2 ^ k ≤
      2 ^ sys.maxLogDegree * s.quotientDegree + 2 ^ sys.maxLogDegree :=
    Nat.add_le_add (Nat.mul_le_mul_right s.quotientDegree hpowLe) hpowLe
  exact Nat.max_le.mpr ⟨Nat.le_trans hleft (Nat.le_max_left _ _),
    Nat.le_trans hright (Nat.le_max_right _ _)⟩

/-- `O(C)` header & summary check replacing all monolithic key-level checks (`trailerOk`,
`admissible.fixedOk/heightOk`, `pinningOk`, `mainWidthOk`, `tensorKeyOk`, `claimLenOk`,
`keyFloorOk`, `Preset.binary.friOk`, `Key.wireOk` header). -/
def checkKeyHeaderSummariesFast (key : Key) (summaries : List CircuitSummary)
    (claimLen : Nat) : Bool :=
  let p := key.params
  let maxLogDeg := Wire.twoAdicity - p.logBlowup
  let nCirc := summaries.length
  let commitOk := match key.preprocessedCommit with
    | none => true
    | some cap => cap.size == 1
  let indicesWireOk :=
    key.preprocessedIndices.toList.all fun
      | none => true
      | some i => decide (i < 65535)
  let fixedHeightMainOk :=
    (key.preprocessedIndices.toList.zip summaries).all fun (idx, s) =>
      (!idx.isNone || s.preprocessedWidth == 0) &&
      decide (Nat.log2 s.preprocessedHeight ≤ maxLogDeg) &&
      decide (0 < s.mainWidth)
  let maxConstr := summaries.foldl (fun m s => max m s.constraintCount) 0
  let zetaUb := summariesZetaBound maxLogDeg summaries
  let cosetB := 8 * nCirc * 2 ^ (maxLogDeg + p.logBlowup)
  let maxLkLen := summaries.foldl (fun m s => max m s.maxLookupArgs) 0
  let lenB := max 3 maxLkLen
  let fixedIts := MAX_BATCH_SHARDS * Pinned.MAX_SHARD_CLAIMS + 2 * MAX_CLOSURE_PAIRS
  let itemsBud := Pinned.roundBudget / (2 * lenB)
  let boundsM := max (max (max nCirc maxLogDeg) (max MAX_BATCH_SHARDS Pinned.MAX_SHARD_CLAIMS))
    (max (2 * MAX_CLOSURE_PAIRS) lenB)
  let maxW := summaries.foldl (fun m s =>
    max m (max (max s.mainWidth s.stage2Width) (max (s.quotientDegree * 3) s.preprocessedWidth))) 0
  p.ok && p.wireOk && p.stage1Pinning && (p.capHeight == 0) &&
  (p.logBlowup == 2) && decide (128 ≤ p.numQueries) && (p.queryPowBits == 20) &&
  decide (p.commitPowBits ≤ 64) && decide (p.maxLogArity ≤ 1) &&
  Pinned.keyFloorOk p &&
  decide (nCirc < 65536) &&
  (key.circuits.size == nCirc) &&
  (key.preprocessedIndices.size == nCirc) &&
  commitOk && indicesWireOk &&
  trailerOkSummaries p key.preprocessedCommit key.preprocessedIndices.toList summaries &&
  fixedHeightMainOk &&
  decide (5 * (maxConstr - 1) ≤ Pinned.roundBudget) &&
  decide (5 * zetaUb + cosetB ≤ Pinned.roundBudget) &&
  decide (fixedIts ≤ itemsBud) &&
  decide (boundsM < Goldilocks.order) &&
  decide (Fri.tensorNumChallenges maxW + Fri.tensorNumChallenges (9 * nCirc) ≤ Stark.defaultTensorChallengeCap) &&
  decide (maxLogDeg + p.logBlowup ≤ 32) &&
  decide (claimLen ≤ lenB)

/-- Canonical pinned system constructed from `key` and its optional single commitment root `commit`. -/
def mkPinnedSystem (key : Key) (commit : Option Digest) : System Goldilocks Digest where
  circuits := key.circuits.map KeyCircuit.toCircuit
  preprocessedCommit := commit
  preprocessedIndices := key.preprocessedIndices
  fri := key.params.toFriParams
  maxLogDegree := Wire.twoAdicity - key.params.logBlowup

theorem toPinnedSystem_eq_mk_none {key : Key}
    (hpin : key.params.stage1Pinning = true)
    (hcap : key.params.capHeight = 0)
    (hcomm : key.preprocessedCommit = none) :
    key.toPinnedSystem = some (mkPinnedSystem key none) := by
  simp [Key.toPinnedSystem, Key.buildSystem, mkPinnedSystem, hpin, hcap, hcomm]

theorem toPinnedSystem_eq_mk_some {key : Key} {d : Digest}
    (hpin : key.params.stage1Pinning = true)
    (hcap : key.params.capHeight = 0)
    (hcomm : key.preprocessedCommit = some #[d]) :
    key.toPinnedSystem = some (mkPinnedSystem key (some d)) := by
  simp [Key.toPinnedSystem, Key.buildSystem, mkPinnedSystem, hpin, hcap, hcomm]

theorem noFixedOk_eq_of_toPinnedSystem {key : Key} {sys : System Goldilocks Digest}
    (hsys : key.toPinnedSystem = some sys) :
    Pinned.noFixedOk key = key.preprocessedIndices.toList.all Option.isNone := by
  have hidx : sys.preprocessedIndices = key.preprocessedIndices := by
    unfold Key.toPinnedSystem Key.buildSystem at hsys
    split at hsys
    · split at hsys
      · cases hsys
      · cases hcomm : key.preprocessedCommit with
        | none =>
          simp only [hcomm, Option.map_some, Option.some.injEq] at hsys
          rw [← hsys]
        | some cap =>
          rw [hcomm] at hsys
          cases hcl : cap.toList with
          | nil => simp [hcl] at hsys
          | cons d rest =>
            cases rest with
            | nil =>
              simp only [hcl, Option.map_some, Option.some.injEq] at hsys
              rw [← hsys]
            | cons _ _ => simp [hcl] at hsys
    · cases hsys
  unfold Pinned.noFixedOk
  rw [hsys]
  dsimp only
  rw [hidx, array_all_eq_toList_all]

private theorem array_mapM_eq_some_of_forall {α β : Type} (arr : Array α) (f : α → Option β)
    (out : List β) (hlen : out.length = arr.size)
    (hf : ∀ i (hi : i < arr.size), f arr[i] = some (out[i]'(by omega))) :
    arr.mapM f = some out.toArray := by
  have hlist : ∀ (xs : List α) (ys : List β) (hyl : ys.length = xs.length),
      (∀ i (hi : i < xs.length), f xs[i] = some (ys[i]'(by omega))) →
      xs.mapM f = some ys := by
    intro xs
    induction xs with
    | nil => intro ys hyl _; cases ys <;> simp at hyl ⊢
    | cons x xs ih =>
      intro ys hyl hfx
      cases ys with
      | nil => simp at hyl
      | cons y ys =>
        have h0 := hfx 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        have hrest := ih ys (by simpa using hyl) (fun i hi => by
          have h1 := hfx (i + 1) (by simp; omega)
          simpa only [List.getElem_cons_succ] using h1)
        simp [List.mapM_cons, h0, hrest]
  have hm := hlist arr.toList out (by simpa using hlen) (fun i hi => hf i (by simpa using hi))
  rw [Array.mapM_eq_mapM_toList]
  simpa using hm

private theorem templateKey_trailerOk_of_some {key : Key} {d : Digest}
    (hcomm : key.preprocessedCommit = some #[d]) (ht : key.trailerOk = true) :
    (Pinned.templateKey key).trailerOk = true := by
  unfold Key.trailerOk at ht ⊢
  simp only [Pinned.templateKey, hcomm] at ht ⊢
  exact ht

private theorem templateKey_check_of_some {key : Key} {d : Digest}
    (hcomm : key.preprocessedCommit = some #[d]) (hck : key.check = true) :
    (Pinned.templateKey key).check = true := by
  unfold Key.check at hck ⊢
  simp only [Pinned.templateKey, Bool.and_eq_true] at hck ⊢
  refine ⟨hck.1, ?_⟩
  cases hm : key.circuits.mapM (KeyCircuit.validate key.params.logBlowup) with
  | none => rw [hm] at hck; cases hck.2
  | some umax =>
    rw [hm] at hck
    simp only [Bool.and_eq_true] at hck ⊢
    exact ⟨hck.2.1, templateKey_trailerOk_of_some hcomm hck.2.2⟩

private theorem keyCircuit_lookupGroups_eq (c : KeyCircuit) :
    c.lookupGroups = Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize := by
  unfold KeyCircuit.lookupGroups Stark.lookupGroups
  dsimp only
  have hk : 1 ≤ max c.lookupGroupSize 1 := by omega
  have heq : c.graph.lookups.size + max c.lookupGroupSize 1 - 1 =
      c.graph.lookups.size + (max c.lookupGroupSize 1 - 1) := by omega
  rw [heq]

private theorem maxLookupLen_eq_summaries {key : Key} {summaries : List CircuitSummary}
    (hlen : summaries.length = key.circuits.size)
    (hmla : ∀ i (hi : i < key.circuits.size),
      (key.circuits[i].graph.lookups.toList.map fun l => l.args.size).foldr max 0 =
        (summaries[i]'(by omega)).maxLookupArgs) :
    Pinned.maxLookupLen key = summaries.foldl (fun m s => max m s.maxLookupArgs) 0 := by
  unfold Pinned.maxLookupLen
  rw [← Array.foldl_toList]
  have hgen : ∀ (cs : List KeyCircuit) (ss : List CircuitSummary) (init : Nat)
      (hsl : ss.length = cs.length),
      (∀ i (hi : i < cs.length),
        (cs[i].graph.lookups.toList.map fun l => l.args.size).foldr max 0 =
          (ss[i]'(by omega)).maxLookupArgs) →
      cs.foldl (fun m c => c.graph.lookups.foldl (fun m l => max m l.args.size) m) init =
      ss.foldl (fun m s => max m s.maxLookupArgs) init := by
    intro cs
    induction cs with
    | nil => intro ss init hsl _; cases ss <;> simp at hsl ⊢
    | cons c cs ih =>
      intro ss init hsl hall
      cases ss with
      | nil => simp at hsl
      | cons s ss =>
        have h0 := hall 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        simp only [List.foldl_cons]
        have hinner : c.graph.lookups.foldl (fun m l => max m l.args.size) init =
            max init s.maxLookupArgs := by
          rw [← Array.foldl_toList]
          have hfa := foldl_max_assoc c.graph.lookups.toList (fun l => l.args.size) init 0
          have hinit0 : max init 0 = init := by omega
          rw [hinit0] at hfa
          rw [hfa, ← foldr_max_eq_foldl_max, h0]
        rw [hinner]
        exact ih ss _ (by simpa using hsl) (fun i hi => by
          have h1 := hall (i + 1) (by simp; omega)
          simpa only [List.getElem_cons_succ] using h1)
  exact hgen key.circuits.toList summaries 0 (by simpa using hlen) (fun i hi => hmla i (by simpa using hi))

/-- Mathlib-free bundle of verifying-key structural, admissibility, and wire-roundtrip facts
for a verifying key `key`, its pinned system `sys`, and a claim length `claimLen`. -/
structure KeyStructuralCoreFacts (key : Key) (sys : System Goldilocks Digest) (claimLen : Nat) : Prop where
  decode_encode : Wire.decodeKey (Wire.encodeKey key) = some key
  toPinnedSystem_eq : key.toPinnedSystem = some sys
  wireOk : key.wireOk = true
  check : key.check = true
  pinnedSysOk : KeyChecks.pinnedSysOk (Pinned.aiurProfile key) .binary sys false true = true
  pinnedGateOk : KeyChecks.pinnedGateOk (Pinned.aiurProfile key) sys = true
  keyOk : Pinned.keyOk key = true
  keyedBaseOk : Pinned.keyedBaseOk key = true
  keyedPlainOk : Pinned.keyedPlainOk key = true
  tensorKeyOk : KeyBounds.tensorKeyOk sys 3 = true
  programKeyBoundsOk : FixedTables.programKeyBoundsOk (Wire.encodeKey key) = true
  claimLenOk : KeyBounds.claimLenOk key claimLen = true
  logBlowup_eq : key.params.logBlowup = 2
  numQueries_ge : 128 ≤ key.params.numQueries
  queryPowBits_eq : key.params.queryPowBits = 20
  fixedBranchOk :
    (if Pinned.noFixedOk key then sys.preprocessedIndices.all Option.isNone
     else match key.preprocessedCommit with | some cap => cap.size == 1 | none => false) = true

/-- **Mathlib-free compositional verifying-key structural certificate theorem**: combines
per-circuit `CircuitStructValid` proofs, per-circuit `keyCircuitHasForbiddenMemseg = false` proofs,
a `vkDigestOf` equality, and an `O(C)` scalar summary check into `KeyStructuralCoreFacts`. -/
theorem keyStructuralCoreFacts_of_perCircuit {key : Key} {sys : System Goldilocks Digest}
    {summaries : List CircuitSummary} {claimLen : Nat}
    (hSys : key.toPinnedSystem = some sys)
    (hHeader : checkKeyHeaderSummariesFast key summaries claimLen = true)
    (hCircuits : ∀ i (hi : i < key.circuits.size),
      CircuitStructValid key.params.logBlowup key.circuits[i]
        (summaries[i]'(by
          unfold checkKeyHeaderSummariesFast at hHeader
          simp only [Bool.and_eq_true, beq_iff_eq] at hHeader
          omega)))
    (hNoMemseg : ∀ i (hi : i < key.circuits.size),
      Pinned.keyCircuitHasForbiddenMemseg key.circuits[i] = false)
    (hVkDigest : key.vkDigest = Wire.vkDigestOf key.circuits (summaries.map (·.userMaxDeg)).toArray) :
    KeyStructuralCoreFacts key sys claimLen := by
  -- Unpack `hHeader`
  unfold checkKeyHeaderSummariesFast at hHeader
  dsimp only at hHeader
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hHeader
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpOk, hpWire⟩, hpin⟩, hcap0⟩, hlb2⟩, hnq128⟩, hqpow20⟩, hcpow64⟩,
    hma1⟩, hfloor⟩, hncLt⟩, hcszEq⟩, hiszEq⟩, hcommOk⟩, hidxWire⟩, htrailer⟩, hFHM⟩,
    hConstrB⟩, hZetaB⟩, hFixedIts⟩, hBoundsM⟩, hTensorW⟩, hTensorLog⟩, hClaimLen⟩ := hHeader
  have hlen : summaries.length = key.circuits.size := hcszEq.symm
  -- Unpack `sys` fields from `hSys`
  have hsysFields :
      sys.circuits = key.circuits.map KeyCircuit.toCircuit ∧
      sys.preprocessedIndices = key.preprocessedIndices ∧
      sys.fri = key.params.toFriParams ∧
      sys.maxLogDegree = Wire.twoAdicity - key.params.logBlowup := by
    unfold Key.toPinnedSystem Key.buildSystem at hSys
    simp only [hpin, hcap0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hSys
    cases hcomm : key.preprocessedCommit with
    | none =>
      simp only [hcomm, Option.map_some, Option.some.injEq] at hSys
      rw [← hSys]; exact ⟨rfl, rfl, rfl, rfl⟩
    | some cap =>
      rw [hcomm] at hSys
      cases hcl : cap.toList with
      | nil => simp [hcl] at hSys
      | cons d rest =>
        cases rest with
        | nil =>
          simp only [hcl, Option.map_some, Option.some.injEq] at hSys
          rw [← hSys]; exact ⟨rfl, rfl, rfl, rfl⟩
        | cons _ _ => simp [hcl] at hSys
  obtain ⟨hSysCirc, hSysIdx, hSysFri, hSysMaxLog⟩ := hsysFields
  have hPinnedBuild : Pinned.pinnedBuild key = some sys := by
    unfold Key.toPinnedSystem at hSys
    simpa [hpin] using hSys
  -- 1. `key.wireOk = true`
  have hWireOk : key.wireOk = true := by
    unfold Key.wireOk
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hpWire, by omega⟩, ?_⟩, ?_⟩, by omega⟩, ?_⟩
    · rw [Array.all_eq_true]
      intro i hi; exact (hCircuits i hi).wireOk
    · cases hcomm : key.preprocessedCommit with
      | none => rfl
      | some cap =>
        rw [hcomm] at hcommOk
        simp only [beq_iff_eq] at hcommOk
        simp [hcommOk]
    · rw [array_all_eq_toList_all]; exact hidxWire
  -- 2. `key.check = true`
  have hTrailerOk : key.trailerOk = true :=
    trailerOk_of_summaries hlen (fun i hi => (hCircuits i hi).preprocessedHeight_eq) htrailer
  have hMapM : key.circuits.mapM (KeyCircuit.validate key.params.logBlowup) =
      some (summaries.map (·.userMaxDeg)).toArray :=
    array_mapM_eq_some_of_forall key.circuits (KeyCircuit.validate key.params.logBlowup)
      (summaries.map (·.userMaxDeg)) (by simp [hlen])
      (fun i hi => by
        simp only [List.getElem_map]
        exact (hCircuits i hi).validate)
  have hCheck : key.check = true := by
    unfold Key.check
    simp only [hpOk, hMapM, hVkDigest, beq_self_eq_true, hTrailerOk, Bool.and_self]
  -- 3. `decodeKey (encodeKey key) = some key`
  have hDecode : Wire.decodeKey (Wire.encodeKey key) = some key :=
    Wire.decodeKey_encodeKey key (Key.wireOk_spec hWireOk) hCheck
  -- 4. `sys.admissible`, `mainWidthOk`, `constraintsPlainOk`
  have hFHMIdx : ∀ i (hi : i < key.circuits.size),
      (!(key.preprocessedIndices[i]'(by omega)).isNone ||
        (summaries[i]'(by omega)).preprocessedWidth == 0) = true ∧
      Nat.log2 (summaries[i]'(by omega)).preprocessedHeight ≤ Wire.twoAdicity - key.params.logBlowup ∧
      0 < (summaries[i]'(by omega)).mainWidth := by
    intro i hi
    have hzipMem : (key.preprocessedIndices[i]'(by omega), summaries[i]'(by omega)) ∈
        key.preprocessedIndices.toList.zip summaries := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp [hiszEq, hlen, hi], ?_⟩
      simp [List.getElem_zip]
    have h1 := List.all_eq_true.mp hFHM _ hzipMem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hFixedOk : Admissible.fixedOk sys = true := by
    unfold Admissible.fixedOk
    rw [List.all_eq_true]
    intro ci hci
    have hci' : ci < key.circuits.size := by
      have := List.mem_range.mp hci; simpa [hSysCirc] using this
    have hciIdx : ci < key.preprocessedIndices.size := by omega
    have hgetIdx : sys.preprocessedIndices.getD ci none = key.preprocessedIndices[ci] := by
      rw [hSysIdx]; simp [Array.getD, hciIdx]
    have hgetC : (sys.circuits.getD ci default).preprocessedWidth =
        (summaries[ci]'(by omega)).preprocessedWidth := by
      rw [hSysCirc, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by rw [Array.size_map]; exact hci'), Option.getD_some,
        Array.getElem_map]
      exact (hCircuits ci hci').preprocessedWidth_eq
    rw [hgetIdx, hgetC]
    exact (hFHMIdx ci hci').1
  have hHeightOk : Admissible.heightOk sys = true := by
    unfold Admissible.heightOk
    rw [List.all_eq_true]
    intro ci hci
    have hci' : ci < key.circuits.size := by
      have := List.mem_range.mp hci; simpa [hSysCirc] using this
    have hgetC : (sys.circuits.getD ci default).preprocessedHeight =
        (summaries[ci]'(by omega)).preprocessedHeight := by
      rw [hSysCirc, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by rw [Array.size_map]; exact hci'), Option.getD_some,
        Array.getElem_map]
      exact (hCircuits ci hci').preprocessedHeight_eq
    rw [hgetC, hSysMaxLog, decide_eq_true_eq]
    exact (hFHMIdx ci hci').2.1
  have hLookupsPlain : Admissible.lookupsPlainOk sys = true := by
    unfold Admissible.lookupsPlainOk
    rw [hSysCirc, Array.all_eq_true]
    intro i hi
    have hi' : i < key.circuits.size := by simpa using hi
    simpa [Array.getElem_map] using (hCircuits i hi').lookupsPlainOk
  have hAdmissible : sys.admissible = true := by
    simp [System.admissible, hFixedOk, hHeightOk, hLookupsPlain]
  have hMainWidth : Admissible.mainWidthOk sys = true := by
    unfold Admissible.mainWidthOk
    rw [hSysCirc, Array.all_eq_true]
    intro i hi
    have hi' : i < key.circuits.size := by simpa using hi
    simp only [Array.getElem_map, KeyCircuit.toCircuit, decide_eq_true_eq]
    rw [(hCircuits i hi').mainWidth_eq]
    exact (hFHMIdx i hi').2.2
  have hConstraintsPlain : Admissible.constraintsPlainOk sys = true := by
    unfold Admissible.constraintsPlainOk
    rw [hSysCirc, Array.all_eq_true]
    intro i hi
    have hi' : i < key.circuits.size := by simpa using hi
    simpa [Array.getElem_map] using (hCircuits i hi').zerosPlainOk
  -- 5. Exact summary equalities for `maxLookupLen`, `lenBound`, `constraintBound`, `cosetBound`, `boundsMax`, `maxWidthBound`
  have hMaxLkEq : Pinned.maxLookupLen key = summaries.foldl (fun m s => max m s.maxLookupArgs) 0 :=
    maxLookupLen_eq_summaries hlen (fun i hi => (hCircuits i hi).maxLookupArgs_eq)
  have hLenBoundEq : Admissible.lenBound sys (Pinned.aiurSizeBounds key) =
      max 3 (summaries.foldl (fun m s => max m s.maxLookupArgs) 0) := by
    unfold Admissible.lenBound Pinned.aiurSizeBounds
    dsimp only
    rw [hMaxLkEq]
    have hsysMax : (sys.circuits.toList.map fun c =>
        (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0).foldr max 0 =
        summaries.foldl (fun m s => max m s.maxLookupArgs) 0 := by
      rw [← foldr_max_eq_foldl_max]
      congr 1
      rw [hSysCirc, Array.toList_map, List.map_map]
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        have hi' : i < key.circuits.size := by simpa using hi1
        simp only [List.getElem_map, Function.comp_apply, KeyCircuit.toCircuit]
        exact (hCircuits i hi').maxLookupArgs_eq
    rw [hsysMax]
    omega
  have hConstrEq : Admissible.constraintBound sys 3 =
      summaries.foldl (fun m s => max m s.constraintCount) 0 := by
    unfold Admissible.constraintBound
    rw [← foldr_max_eq_foldl_max]
    congr 1
    rw [hSysCirc, Array.toList_map, List.map_map]
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi' : i < key.circuits.size := by simpa using hi1
      simp only [List.getElem_map, Function.comp_apply, KeyCircuit.toCircuit]
      rw [← keyCircuit_lookupGroups_eq]
      exact (hCircuits i hi').constraintCount_eq
  have hCosetEq : Admissible.cosetBound sys =
      8 * summaries.length * 2 ^ ((Wire.twoAdicity - key.params.logBlowup) + key.params.logBlowup) := by
    unfold Admissible.cosetBound
    rw [hSysCirc, Array.size_map, hlen, hSysMaxLog, hSysFri]
    rfl
  have hZetaLe : Admissible.zetaBound sys ≤
      summariesZetaBound (Wire.twoAdicity - key.params.logBlowup) summaries := by
    rw [← hSysMaxLog]
    exact zetaBound_le_summaries hSysCirc hlen hCircuits
  have hPinningOk : Admissible.pinningOk Goldilocks.order 3 5 (Pinned.aiurBoundsOf key sys) sys = true := by
    rw [Pinned.pinningOk_iff]
    have hfix : Pinned.fixedItems (Pinned.aiurSizeBounds key) ≤
        Pinned.itemsBudget sys (Pinned.aiurSizeBounds key) := by
      unfold Pinned.fixedItems Pinned.itemsBudget
      rw [hLenBoundEq]
      exact hFixedIts
    obtain ⟨hR1, hR2, hR3⟩ := Pinned.rowRounds_aiurBoundsOf hfix
    refine ⟨?_, ?_, hR1, hR2, hR3, ?_⟩
    · rw [hConstrEq]; exact hConstrB
    · rw [hCosetEq]; omega
    · unfold Admissible.boundsMax Pinned.aiurBoundsOf Pinned.aiurSizeBounds
      dsimp only
      rw [hSysCirc, Array.size_map, ← hlen, hSysMaxLog, hMaxLkEq]
      exact hBoundsM
  have hBoundsEq : (Pinned.aiurProfile key).bounds = Pinned.aiurBoundsOf key sys := by
    simp [Pinned.aiurProfile, Pinned.aiurBounds, hPinnedBuild]
  -- 6. `keyHasForbiddenMemseg`, `keyOk`, `keyedBaseOk`, `keyedPlainOk`
  have hNoMem : Pinned.keyHasForbiddenMemseg key = false :=
    keyHasForbiddenMemseg_false_of_perCircuit hNoMemseg
  have hKeyAdm : Pinned.keyAdmissionOk key = true := by
    simp [Pinned.keyAdmissionOk, hPinnedBuild, hAdmissible, hPinningOk, hMainWidth, hConstraintsPlain]
  have hKeyOk : Pinned.keyOk key = true := by
    simp [Pinned.keyOk, hpin, hfloor, hKeyAdm, hWireOk, hNoMem]
  have hKeyedAndPlain :
      Pinned.keyedBaseOk key = true ∧ Pinned.keyedPlainOk key = true ∧
      (if Pinned.noFixedOk key then sys.preprocessedIndices.all Option.isNone
       else match key.preprocessedCommit with | some cap => cap.size == 1 | none => false) = true := by
    by_cases hnf : Pinned.noFixedOk key = true
    · have hfs : Pinned.familySystem key = some sys := by
        simp [Pinned.familySystem, hnf, hSys]
      have hAllNone : sys.preprocessedIndices.all Option.isNone = true := by
        unfold Pinned.noFixedOk at hnf; rw [hSys] at hnf; exact hnf
      refine ⟨?_, ?_, by simp [hnf, hAllNone]⟩
      · simp [Pinned.keyedBaseOk, hnf, hfs, hBoundsEq, hAdmissible, hPinningOk, hMainWidth]
      · simp [Pinned.keyedPlainOk, hfs, hConstraintsPlain]
    · have hnfF : Pinned.noFixedOk key = false := Bool.eq_false_iff.mpr hnf
      -- Since `noFixedOk key = false`, `preprocessedCommit` cannot be `none`
      have hcommSome : ∃ d, key.preprocessedCommit = some #[d] := by
        cases hc : key.preprocessedCommit with
        | none =>
          exfalso
          rw [hc] at htrailer
          have hall := trailerOkSummaries_none_all_none htrailer
          rw [noFixedOk_eq_of_toPinnedSystem hSys] at hnfF
          rw [hall] at hnfF; cases hnfF
        | some cap =>
          rw [hc] at hcommOk
          simp only [beq_iff_eq] at hcommOk
          cases hcl : cap.toList with
          | nil =>
            have : cap.size = 0 := by rw [← Array.length_toList, hcl]; rfl
            omega
          | cons d rest =>
            cases rest with
            | nil =>
              have hcapEq : cap = #[d] := by
                apply Array.ext
                · simp [hcommOk]
                · intro i hi1 hi2
                  have hi0 : i = 0 := by simp at hi2; omega
                  subst hi0
                  have : cap[0] = cap.toList[0]'(by simpa using hi1) := rfl
                  rw [this]; simp [hcl]
              exact ⟨d, by rw [hcapEq]⟩
            | cons _ _ =>
              have : cap.size ≥ 2 := by rw [← Array.length_toList, hcl]; simp
              omega
      obtain ⟨d, hd⟩ := hcommSome
      have hTplCheck : (Pinned.templateKey key).check = true :=
        templateKey_check_of_some hd hCheck
      let sysT : System Goldilocks Digest := { sys with preprocessedCommit := some default }
      have hTplSys : (Pinned.templateKey key).toPinnedSystem = some sysT := by
        unfold Key.toPinnedSystem Key.buildSystem at hSys ⊢
        simp only [Pinned.templateKey, hpin, hcap0, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, hd] at hSys ⊢
        have hSys' : some (mkPinnedSystem key (some d)) = some sys := hSys
        have hEqSys : mkPinnedSystem key (some d) = sys := Option.some.inj hSys'
        subst hEqSys
        rfl
      have hfs : Pinned.familySystem key = some sysT := by
        simp [Pinned.familySystem, hnfF, hTplSys]
      -- `admissible`, `pinningOk`, `mainWidthOk`, `constraintsPlainOk` do not read `preprocessedCommit`
      have hAdmT : sysT.admissible = true := hAdmissible
      have hPinT : Admissible.pinningOk Goldilocks.order 3 5 (Pinned.aiurBoundsOf key sys) sysT = true :=
        hPinningOk
      have hMwT : Admissible.mainWidthOk sysT = true := hMainWidth
      have hPlainT : Admissible.constraintsPlainOk sysT = true := hConstraintsPlain
      refine ⟨?_, ?_, by simp [hnfF, hd]⟩
      · simp [Pinned.keyedBaseOk, hnfF, hTplCheck, hfs, hBoundsEq, hAdmT, hPinT, hMwT]
      · simp [Pinned.keyedPlainOk, hfs, hPlainT]
  obtain ⟨hKeyedBase, hKeyedPlain, hFixedBranch⟩ := hKeyedAndPlain
  -- 7. `pinnedSysOk`, `pinnedGateOk`
  have hFriOk : Preset.binary.friOk (Pinned.aiurProfile key) = true := by
    unfold Preset.friOk Profile.multiArity Pinned.aiurProfile KeyParams.toFriParams
    dsimp only
    have hmaF : decide (1 < key.params.maxLogArity) = false := decide_eq_false (by omega)
    simp [hmaF, hlb2, hnq128, hqpow20, hcpow64]
  have hPinnedSysOk : KeyChecks.pinnedSysOk (Pinned.aiurProfile key) .binary sys false true = true := by
    simp [KeyChecks.pinnedSysOk, Preset.pinned, Preset.listBound, hFriOk, hAdmissible,
      hBoundsEq, hPinningOk, hMainWidth, hConstraintsPlain]
  have hPinnedGateOk : KeyChecks.pinnedGateOk (Pinned.aiurProfile key) sys = true := by
    simp [KeyChecks.pinnedGateOk, Pinned.aiurProfile, hSysFri]
  -- 8. `tensorKeyOk`, `programKeyBoundsOk`, `claimLenOk`, `verifyTimeKeyOnlyCheck`
  have hMaxWidthEq : Admissible.maxWidthBound sys 3 =
      summaries.foldl (fun m s =>
        max m (max (max s.mainWidth s.stage2Width) (max (s.quotientDegree * 3) s.preprocessedWidth))) 0 := by
    unfold Admissible.maxWidthBound
    rw [← foldr_max_eq_foldl_max]
    congr 1
    rw [hSysCirc, Array.toList_map, List.map_map]
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi' : i < key.circuits.size := by simpa using hi1
      have hv := hCircuits i hi'
      simp only [List.getElem_map, Function.comp_apply, KeyCircuit.toCircuit, Array.getElem_toList]
      rw [hv.mainWidth_eq, hv.stage2Width_eq, hv.preprocessedWidth_eq]
      have hqdEq : (max key.circuits[i].maxConstraintDegree 2 - 1).nextPowerOfTwo =
          (summaries[i]'(by omega)).quotientDegree := hv.quotientDegree_eq
      simp only [Circuit.quotientDegree, hqdEq]
  have hTensorOk : KeyBounds.tensorKeyOk sys 3 = true := by
    unfold KeyBounds.tensorKeyOk
    rw [hMaxWidthEq, hSysCirc, Array.size_map, ← hlen, hSysMaxLog, hSysFri]
    simp only [KeyParams.toFriParams, Bool.and_eq_true]
    exact ⟨decide_eq_true hTensorW, decide_eq_true hTensorLog⟩
  have hProgBoundsOk : FixedTables.programKeyBoundsOk (Wire.encodeKey key) = true := by
    simp [FixedTables.programKeyBoundsOk, hDecode, hSys, hTensorOk]
  have hClaimLenOk : KeyBounds.claimLenOk key claimLen = true := by
    unfold KeyBounds.claimLenOk
    rw [hMaxLkEq, decide_eq_true_eq]
    exact hClaimLen
  exact {
    decode_encode := hDecode
    toPinnedSystem_eq := hSys
    wireOk := hWireOk
    check := hCheck
    pinnedSysOk := hPinnedSysOk
    pinnedGateOk := hPinnedGateOk
    keyOk := hKeyOk
    keyedBaseOk := hKeyedBase
    keyedPlainOk := hKeyedPlain
    tensorKeyOk := hTensorOk
    programKeyBoundsOk := hProgBoundsOk
    claimLenOk := hClaimLenOk
    logBlowup_eq := hlb2
    numQueries_ge := hnq128
    queryPowBits_eq := hqpow20
    fixedBranchOk := hFixedBranch
  }

/-! ## Section 5: Core Axiom Fences -/

section CoreAxiomFences

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.sweepAffDegFast_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sweepAffDegFast_spec

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.circuitStructValid_of_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circuitStructValid_of_fast

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.circuitStructValid_of_treeFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circuitStructValid_of_treeFast

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.circuitStructValid_of_wit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circuitStructValid_of_wit

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.keyCircuitHasForbiddenMemseg_false_of_constFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyCircuitHasForbiddenMemseg_false_of_constFast

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.keyCircuitHasForbiddenMemseg_false_of_constTreeFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyCircuitHasForbiddenMemseg_false_of_constTreeFast

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.keyCircuitHasForbiddenMemseg_false_of_constWit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyCircuitHasForbiddenMemseg_false_of_constWit

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.keyCircuitHasForbiddenMemseg_false_of_emptyLookups' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyCircuitHasForbiddenMemseg_false_of_emptyLookups

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.keyCircuitHasForbiddenMemseg_false_of_memseg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyCircuitHasForbiddenMemseg_false_of_memseg

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.keyCircuitHasForbiddenMemseg_false_of_body' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyCircuitHasForbiddenMemseg_false_of_body

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.keyHasForbiddenMemseg_false_of_perCircuit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyHasForbiddenMemseg_false_of_perCircuit

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.keyStructuralCoreFacts_of_perCircuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyStructuralCoreFacts_of_perCircuit

end CoreAxiomFences

end Ix.Cert.ProgramBridge.KeyStructuralCert
