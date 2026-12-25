import Ix.Cert.MultiStark.Types
import Ix.Cert.MultiStark.Air
import Cryptix.CertiFRI.Stark.System

/-! # Executable `LookupsPlain` & Compiler-Context Checks (`Ix.Cert.MultiStark.LookupsPlain`)

Mathlib-free executable validation and soundness proofs enforcing the same graph-context
invariants as `multi-stark`'s constraint compiler (`Context::Lookup`, base constraints) and
`crates/stark-key/src/lib.rs` (`check_compiler_contexts`):

1. **Lookup prefix isolation (`checkLookupsPlain`, `SysCircuit.LookupsPlain`):**
   Every lookup multiplicity and argument root lies strictly inside `lookupPrefixLen ≤ nodes.size`,
   and no node in `[0, lookupPrefixLen)` reads a public value, a row selector
   (`isFirstRow`, `isLastRow`, `isTransition`), or a stage-2 column.
2. **Base-constraint context (`checkZerosNoStage2`, `checkConstraintsPlain`, `checkCompilerContexts`):**
   Every zero root in `zeros` lies strictly inside `plainPrefixLen nodes` (exact
   `Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk`, rejecting both `Stage2` columns and
   `Public` inputs in `zeros` as well as any unused `Stage2`/`Public` node placed before a
   zero root).
3. **Topological order (`checkTopological`, `SysCircuit.Topological`):**
   Every arithmetic node (`add`, `sub`, `mul`, `neg`) refers strictly to earlier nodes.
4. **Semantic independence (`sweepGraph_prefix_congr_of_lookupsPlain`,
   `lookup_eval_congr_of_checkLookupsPlain`):**
   Whenever `checkTopological c.nodes = true` and `checkLookupsPlain c = true`, evaluating
   `sweepGraph?` on two contexts that agree on `(prepCur, prepNext, mainCur, mainNext)` produces
   identical values for every lookup multiplicity and argument, independent of stage-2 columns,
   public inputs, and row selectors.
-/

namespace Ix.Cert.MultiStark

open Cryptix.CertiFRI.P3

/-- Maximum lookup group size supported by the direct LogUp evaluator
(`multi_stark::lookup::MAX_LOOKUP_GROUP`). -/
def MAX_LOOKUP_GROUP : Nat := 8

/-- Public-input width in base coordinates for cubic extension `Fp^3`
(`multi_stark::lookup::num_publics(3) = 4 * 3`). -/
def LOOKUP_NUM_PUBLICS : Nat := 12

/-- Check that every index `i` in `[start, stop)` satisfies `p i`. -/
def allRange (start stop : Nat) (p : Nat → Bool) : Bool :=
  if _ : start < stop then
    p start && allRange (start + 1) stop p
  else
    true
termination_by stop - start

theorem allRange_eq_true_iff (start stop : Nat) (p : Nat → Bool) :
    allRange start stop p = true ↔ ∀ i, start ≤ i → i < stop → p i = true := by
  unfold allRange
  split
  · next h =>
    have ih := allRange_eq_true_iff (start + 1) stop p
    constructor
    · intro hboth i hlo hhi
      simp only [Bool.and_eq_true] at hboth
      if heq : i = start then
        subst heq; exact hboth.1
      else
        exact ih.mp hboth.2 i (by omega) hhi
    · intro hall
      simp only [Bool.and_eq_true]
      exact ⟨hall start (Nat.le_refl _) h, ih.mpr fun i hlo hhi => hall i (by omega) hhi⟩
  · next h =>
    constructor
    · intro _ i hlo hhi; omega
    · intro _; rfl
termination_by stop - start

/-- Whether a `GraphNode` is legal in a lookup expression (`Context::Lookup`):
may read only constants, preprocessed columns, main columns, and arithmetic ops —
never public values, row selectors, or stage-2 columns. -/
def GraphNode.isLookupPlain : GraphNode → Bool
  | .const _ => true
  | .var .preprocessed _ _ => true
  | .var .main _ _ => true
  | .var .stage2 _ _ => false
  | .publicInput _ => false
  | .isFirstRow => false
  | .isLastRow => false
  | .isTransition => false
  | .add _ _ => true
  | .sub _ _ => true
  | .mul _ _ => true
  | .neg _ => true

/-- Proposition that a `GraphNode` is legal in a lookup expression (`Context::Lookup`). -/
def GraphNode.LookupPlain (n : GraphNode) : Prop :=
  n.isLookupPlain = true

/-- Whether all child node indices of `n` lie strictly before `idx`. -/
def GraphNode.childrenInRange (idx : Nat) : GraphNode → Bool
  | .add a b => decide (a < idx) && decide (b < idx)
  | .sub a b => decide (a < idx) && decide (b < idx)
  | .mul a b => decide (a < idx) && decide (b < idx)
  | .neg a => decide (a < idx)
  | _ => true

/-- Proposition that all child indices of `n` lie strictly before `idx`. -/
def GraphNode.ChildrenBefore (idx : Nat) (n : GraphNode) : Prop :=
  n.childrenInRange idx = true

/-- Executable check that every node in `nodes` refers strictly to earlier nodes. -/
def checkTopological (nodes : Array GraphNode) : Bool :=
  allRange 0 nodes.size fun i =>
    match nodes[i]? with
    | some n => n.childrenInRange i
    | none => false

/-- Proposition that every node of `c.nodes` refers strictly to earlier nodes. -/
def SysCircuit.Topological (c : SysCircuit) : Prop :=
  ∀ (i : Nat) (node : GraphNode), c.nodes[i]? = some node → node.ChildrenBefore i

theorem checkTopological_sound {c : SysCircuit} (h : checkTopological c.nodes = true) :
    c.Topological := by
  intro i node hnode
  have hi : i < c.nodes.size := by
    cases Nat.lt_or_ge i c.nodes.size with
    | inl hlt => exact hlt
    | inr hge =>
      rw [Array.getElem?_eq_none hge] at hnode
      cases hnode
  have hall := (allRange_eq_true_iff 0 c.nodes.size _).mp h i (Nat.zero_le _) hi
  rw [hnode] at hall
  exact hall

/-- Proposition that `c` has plain lookups: there is a prefix of `k ≤ c.nodes.size` nodes,
every node in the prefix is `LookupPlain` (reads only constants, preprocessed/main columns, and
arithmetic ops — no public inputs, row selectors, or stage-2 columns), and every lookup's
multiplicity and arguments lie inside the prefix. -/
def SysCircuit.LookupsPlain (c : SysCircuit) : Prop :=
  ∃ k, k ≤ c.nodes.size ∧
    (∀ i < k, ∀ node, c.nodes[i]? = some node → node.LookupPlain) ∧
    (∀ l ∈ c.lookups, l.multiplicity < k ∧ ∀ a ∈ l.args, a < k)

/-- Executable check for `SysCircuit.LookupsPlain` using `c.lookupPrefixLen` as the prefix bound. -/
def checkLookupsPlain (c : SysCircuit) : Bool :=
  decide (c.lookupPrefixLen ≤ c.nodes.size) &&
    allRange 0 c.lookupPrefixLen (fun i =>
      match c.nodes[i]? with
      | some n => n.isLookupPlain
      | none => false) &&
    c.lookups.all fun l =>
      decide (l.multiplicity < c.lookupPrefixLen) &&
        l.args.all fun a => decide (a < c.lookupPrefixLen)

/-- Soundness of the executable `checkLookupsPlain` validator: acceptance implies
`SysCircuit.LookupsPlain`. -/
theorem checkLookupsPlain_sound {c : SysCircuit} (h : checkLookupsPlain c = true) :
    c.LookupsPlain := by
  unfold checkLookupsPlain at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hnodes⟩, hlookups⟩ := h
  refine ⟨c.lookupPrefixLen, hlen, ?_, ?_⟩
  · intro i hi node hget
    have hp := (allRange_eq_true_iff 0 c.lookupPrefixLen _).mp hnodes i (Nat.zero_le _) hi
    rw [hget] at hp
    exact hp
  · intro l hl
    have hmem : ∀ x ∈ c.lookups,
        (decide (x.multiplicity < c.lookupPrefixLen) &&
          x.args.all fun a => decide (a < c.lookupPrefixLen)) = true :=
      Array.all_eq_true_iff_forall_mem.mp hlookups
    have hl' := hmem l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
    refine ⟨hl'.1, fun a ha => ?_⟩
    have ha' := Array.all_eq_true_iff_forall_mem.mp hl'.2 a ha
    exact of_decide_eq_true ha'

/-- Descriptive check that every node in `nodes[0..lookupPrefixLen)` is legal in `Context::Lookup`
and every lookup root lies strictly inside `lookupPrefixLen` (`crates/stark-key/src/lib.rs`). -/
def checkLookupPrefix (c : SysCircuit) : Except String Unit := do
  unless c.lookupPrefixLen ≤ c.nodes.size do
    throw s!"lookup_prefix_len {c.lookupPrefixLen} exceeds node_count {c.nodes.size}"
  for i in [0:c.lookupPrefixLen] do
    let some node := c.nodes[i]?
      | throw s!"lookup prefix node {i} out of bounds ({c.nodes.size})"
    match node with
    | .publicInput _ =>
      throw s!"lookup prefix node {i} reads a public value, which a lookup may not read"
    | .isFirstRow | .isLastRow | .isTransition =>
      throw s!"lookup prefix node {i} reads a row selector, which a lookup may not read"
    | .var .stage2 _ _ =>
      throw s!"lookup prefix node {i} reads a stage-2 column, which a lookup may not read"
    | _ => pure ()
  for l in c.lookups do
    unless l.multiplicity < c.lookupPrefixLen do
      throw s!"lookup multiplicity node {l.multiplicity} exceeds lookup_prefix_len {c.lookupPrefixLen}"
    for a in l.args do
      unless a < c.lookupPrefixLen do
        throw s!"lookup arg node {a} exceeds lookup_prefix_len {c.lookupPrefixLen}"

/-- Whether a `GraphNode` is plain in the `Cryptix.CertiFRI.Stark.Admissible.nodeIsPlain` sense:
reads neither a `Stage2` column nor a public value (`publicInput _`). Row selectors
(`isFirstRow`, `isLastRow`, `isTransition`), constants, preprocessed/main vars, and
arithmetic ops are plain. -/
def GraphNode.isPlainAdmissible : GraphNode → Bool
  | .var .stage2 _ _ => false
  | .publicInput _ => false
  | _ => true

/-- Length of the longest prefix of `nodes` whose nodes are all `isPlainAdmissible`
(exact counterpart of `Cryptix.CertiFRI.Stark.Admissible.plainPrefixLen`). -/
def plainPrefixLen (nodes : Array GraphNode) : Nat :=
  go 0
where
  go (i : Nat) : Nat :=
    if h : i < nodes.size then
      if nodes[i].isPlainAdmissible then go (i + 1) else i
    else
      nodes.size
  termination_by nodes.size - i

/-- Executable check for `Cryptix.CertiFRI.Stark.Admissible.circuitZerosPlainOk`: every zero root of `c`
lies strictly inside `plainPrefixLen c.nodes` (rejecting both `Stage2` and `Public` inside `zeros`
as well as any unused `Stage2`/`Public` node placed before a `zeros` root). -/
def checkConstraintsPlain (c : SysCircuit) : Bool :=
  let k := plainPrefixLen c.nodes
  c.zeros.all fun z => decide (z < k)

/-- Descriptive check enforcing exact `Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk`:
every root in `zeros` lies strictly inside `plainPrefixLen nodes` (rejecting `Stage2` and
`Public` in `zeros` and any non-plain node at or before a zero root). -/
def checkZerosPlainPrefix (nodes : Array GraphNode) (zeros : Array Nat) : Except String Unit := do
  let k := plainPrefixLen nodes
  for z in zeros do
    unless z < nodes.size do
      throw s!"zero constraint node id {z} out of bounds ({nodes.size})"
    unless z < k do
      throw s!"zero constraint node id {z} exceeds plain prefix length {k} (violates Admissible.constraintsPlainOk: stage-2 or public node at or before zero root)"

/-- Check that no node reachable from any root in `zeros` reads a stage-2 column
(`crates/stark-key/src/lib.rs`, `check_compiler_contexts`). Assumes `nodes` is topological
(children precede parents), so one descending sweep suffices. -/
def checkZerosNoStage2 (nodes : Array GraphNode) (zeros : Array Nat) : Except String Unit := do
  let mut reached := Array.replicate nodes.size false
  for z in zeros do
    unless z < nodes.size do
      throw s!"zero constraint node id {z} out of bounds ({nodes.size})"
    reached := reached.setIfInBounds z true
  for offset in [0:nodes.size] do
    let id := nodes.size - 1 - offset
    if reached.getD id false then
      match nodes[id]? with
      | some (.var .stage2 _ col) =>
        throw s!"constraint node {id} reads stage-2 column {col}, which a base constraint may not read"
      | some (.add a b) | some (.sub a b) | some (.mul a b) =>
        reached := reached.setIfInBounds a true |>.setIfInBounds b true
      | some (.neg a) =>
        reached := reached.setIfInBounds a true
      | _ => pure ()

/-- Full compiler-context check matching `crates/stark-key/src/lib.rs` (`check_compiler_contexts`)
and `Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk`:
1. `checkLookupsPlain c` (lookup prefix nodes and lookup roots), with detailed diagnostics;
2. `checkZerosNoStage2 c.nodes c.zeros` (no stage-2 column reachable from any zero root);
3. `checkZerosPlainPrefix c.nodes c.zeros` & `checkConstraintsPlain c` (every zero root lies
   strictly inside `plainPrefixLen c.nodes`, excluding both `Stage2` and `Public` in or before
   `zeros`). -/
def checkCompilerContexts (c : SysCircuit) : Except String Unit := do
  checkLookupPrefix c
  unless checkLookupsPlain c do
    throw "circuit failed LookupsPlain check"
  checkZerosNoStage2 c.nodes c.zeros
  checkZerosPlainPrefix c.nodes c.zeros
  unless checkConstraintsPlain c do
    throw "circuit failed Admissible.constraintsPlainOk check"

/-- Boolean wrapper around `checkCompilerContexts`. -/
def compilerContextsOk (c : SysCircuit) : Bool :=
  (checkCompilerContexts c).isOk

theorem checkCompilerContexts_implies_checkLookupsPlain {c : SysCircuit}
    (h : checkCompilerContexts c = .ok ()) : checkLookupsPlain c = true := by
  unfold checkCompilerContexts at h
  cases hp : checkLookupPrefix c with
  | error e => simp [hp, bind, Except.bind] at h
  | ok u =>
    simp only [hp, bind, Except.bind] at h
    cases hlp : checkLookupsPlain c with
    | true => rfl
    | false => simp [hlp, throw, throwThe, MonadExceptOf.throw] at h

theorem checkCompilerContexts_implies_checkConstraintsPlain {c : SysCircuit}
    (h : checkCompilerContexts c = .ok ()) : checkConstraintsPlain c = true := by
  unfold checkCompilerContexts at h
  cases hp : checkLookupPrefix c with
  | error e => simp [hp, bind, Except.bind] at h
  | ok u =>
    simp only [hp, bind, Except.bind] at h
    cases hlp : checkLookupsPlain c with
    | false => simp [hlp, throw, throwThe, MonadExceptOf.throw] at h
    | true =>
      simp only [hlp, ↓reduceIte] at h
      cases hz : checkZerosNoStage2 c.nodes c.zeros with
      | error e => simp [hz] at h
      | ok _ =>
        simp only [hz] at h
        cases hzp : checkZerosPlainPrefix c.nodes c.zeros with
        | error e => simp [hzp] at h
        | ok _ =>
          simp only [hzp] at h
          cases hcp : checkConstraintsPlain c with
          | true => rfl
          | false => simp [hcp, throw, throwThe, MonadExceptOf.throw] at h

theorem checkCompilerContexts_implies_lookupsPlain {c : SysCircuit}
    (h : checkCompilerContexts c = .ok ()) : c.LookupsPlain :=
  checkLookupsPlain_sound (checkCompilerContexts_implies_checkLookupsPlain h)

theorem compilerContextsOk_implies_lookupsPlain {c : SysCircuit}
    (h : compilerContextsOk c = true) : c.LookupsPlain := by
  unfold compilerContextsOk at h
  cases hcc : checkCompilerContexts c with
  | error _ => simp [hcc, Except.isOk, Except.toBool] at h
  | ok u => exact checkCompilerContexts_implies_lookupsPlain hcc

/-! ## Semantic Independence of `sweepGraph?` on Plain Lookup Prefixes -/

/-- Single node evaluation step of `sweepGraph?`, factored out for induction. -/
private def evalStep? (prepCur prepNext mainCur mainNext s2Cur s2Next publics : Array EF)
    (isFirst isLast isTrans : EF) (vals : Array EF) (node : GraphNode) : Option EF :=
  match node with
  | .const c => some (GoldilocksExt3.embed c)
  | .var src off col =>
    let row := match src, off with
      | .preprocessed, .current => prepCur
      | .preprocessed, .next => prepNext
      | .main, .current => mainCur
      | .main, .next => mainNext
      | .stage2, .current => s2Cur
      | .stage2, .next => s2Next
    row[col]?
  | .publicInput idx => publics[idx]?
  | .isFirstRow => some isFirst
  | .isLastRow => some isLast
  | .isTransition => some isTrans
  | .add a b => do
    let va ← vals[a]?
    let vb ← vals[b]?
    pure (va.add vb)
  | .sub a b => do
    let va ← vals[a]?
    let vb ← vals[b]?
    pure (va.sub vb)
  | .mul a b => do
    let va ← vals[a]?
    let vb ← vals[b]?
    pure (va.mul vb)
  | .neg a => do
    let va ← vals[a]?
    pure va.neg

private theorem evalStep?_congr_of_plain
    {prepCur prepNext mainCur mainNext : Array EF}
    {s2Cur₁ s2Next₁ publics₁ s2Cur₂ s2Next₂ publics₂ : Array EF}
    {isFirst₁ isLast₁ isTrans₁ isFirst₂ isLast₂ isTrans₂ : EF}
    {vals₁ vals₂ : Array EF} {idx : Nat} {node : GraphNode}
    (hplain : node.LookupPlain)
    (htopo : node.ChildrenBefore idx)
    (hbuf : ∀ j < idx, vals₁[j]? = vals₂[j]?) :
    evalStep? prepCur prepNext mainCur mainNext s2Cur₁ s2Next₁ publics₁
      isFirst₁ isLast₁ isTrans₁ vals₁ node =
    evalStep? prepCur prepNext mainCur mainNext s2Cur₂ s2Next₂ publics₂
      isFirst₂ isLast₂ isTrans₂ vals₂ node := by
  cases node with
  | const c => rfl
  | var src off col =>
    cases src with
    | preprocessed => cases off <;> rfl
    | main => cases off <;> rfl
    | stage2 => simp [GraphNode.LookupPlain, GraphNode.isLookupPlain] at hplain
  | publicInput _ => simp [GraphNode.LookupPlain, GraphNode.isLookupPlain] at hplain
  | isFirstRow => simp [GraphNode.LookupPlain, GraphNode.isLookupPlain] at hplain
  | isLastRow => simp [GraphNode.LookupPlain, GraphNode.isLookupPlain] at hplain
  | isTransition => simp [GraphNode.LookupPlain, GraphNode.isLookupPlain] at hplain
  | add a b =>
    simp only [GraphNode.ChildrenBefore, GraphNode.childrenInRange, Bool.and_eq_true,
      decide_eq_true_eq] at htopo
    simp only [evalStep?, hbuf a htopo.1, hbuf b htopo.2]
  | sub a b =>
    simp only [GraphNode.ChildrenBefore, GraphNode.childrenInRange, Bool.and_eq_true,
      decide_eq_true_eq] at htopo
    simp only [evalStep?, hbuf a htopo.1, hbuf b htopo.2]
  | mul a b =>
    simp only [GraphNode.ChildrenBefore, GraphNode.childrenInRange, Bool.and_eq_true,
      decide_eq_true_eq] at htopo
    simp only [evalStep?, hbuf a htopo.1, hbuf b htopo.2]
  | neg a =>
    simp only [GraphNode.ChildrenBefore, GraphNode.childrenInRange,
      decide_eq_true_eq] at htopo
    simp only [evalStep?, hbuf a htopo]

private theorem sweepGraph?_eq_foldlM (nodes : Array GraphNode)
    (prepCur prepNext mainCur mainNext s2Cur s2Next publics : Array EF)
    (isFirst isLast isTrans : EF) :
    sweepGraph? nodes prepCur prepNext mainCur mainNext s2Cur s2Next publics
      isFirst isLast isTrans =
    nodes.toList.foldlM (init := Array.mkEmpty nodes.size) (fun vals node => do
      let v ← evalStep? prepCur prepNext mainCur mainNext s2Cur s2Next publics
        isFirst isLast isTrans vals node
      pure (vals.push v)) := by
  have hgen : ∀ (l : List GraphNode) (init : Array EF),
      forIn l init (fun node vals => do
        let v ← evalStep? prepCur prepNext mainCur mainNext s2Cur s2Next publics
          isFirst isLast isTrans vals node
        pure (ForInStep.yield (vals.push v))) =
      l.foldlM (init := init) (fun vals node => do
        let v ← evalStep? prepCur prepNext mainCur mainNext s2Cur s2Next publics
          isFirst isLast isTrans vals node
        pure (vals.push v)) := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons hd tl ih =>
      intro init
      simp only [List.forIn_cons, List.foldlM_cons, bind, Option.bind]
      cases evalStep? prepCur prepNext mainCur mainNext s2Cur s2Next publics
        isFirst isLast isTrans init hd with
      | none => rfl
      | some v => exact ih (init.push v)
  unfold sweepGraph?
  change (forIn nodes (Array.mkEmpty nodes.size) _ >>= pure) = _
  rw [bind_pure, ← Array.forIn_toList]
  refine Eq.trans ?_ (hgen nodes.toList (Array.mkEmpty nodes.size))
  congr 1
  funext node vals
  cases node with
  | const _ | var _ _ _ | publicInput _ | isFirstRow | isLastRow | isTransition => rfl
  | add a b =>
    simp only [evalStep?, bind, Option.bind, pure]
    cases vals[a]? <;> cases vals[b]? <;> rfl
  | sub a b =>
    simp only [evalStep?, bind, Option.bind, pure]
    cases vals[a]? <;> cases vals[b]? <;> rfl
  | mul a b =>
    simp only [evalStep?, bind, Option.bind, pure]
    cases vals[a]? <;> cases vals[b]? <;> rfl
  | neg a =>
    simp only [evalStep?, bind, Option.bind, pure]
    cases vals[a]? <;> rfl

private theorem foldlM_sweep_prefix_congr
    {prepCur prepNext mainCur mainNext : Array EF}
    {s2Cur₁ s2Next₁ publics₁ s2Cur₂ s2Next₂ publics₂ : Array EF}
    {isFirst₁ isLast₁ isTrans₁ isFirst₂ isLast₂ isTrans₂ : EF}
    (k : Nat) (l : List GraphNode) (vals₁ vals₂ out₁ out₂ : Array EF)
    (hsize : vals₁.size = vals₂.size)
    (hbuf : ∀ i < min vals₁.size k, vals₁[i]? = vals₂[i]?)
    (htopo : ∀ (j : Nat) (node : GraphNode), l[j]? = some node → node.ChildrenBefore (vals₁.size + j))
    (hplain : ∀ (j : Nat), vals₁.size + j < k → ∀ (node : GraphNode), l[j]? = some node → node.LookupPlain)
    (h1 : l.foldlM (init := vals₁) (fun vals node => do
      let v ← evalStep? prepCur prepNext mainCur mainNext s2Cur₁ s2Next₁ publics₁
        isFirst₁ isLast₁ isTrans₁ vals node
      pure (vals.push v)) = some out₁)
    (h2 : l.foldlM (init := vals₂) (fun vals node => do
      let v ← evalStep? prepCur prepNext mainCur mainNext s2Cur₂ s2Next₂ publics₂
        isFirst₂ isLast₂ isTrans₂ vals node
      pure (vals.push v)) = some out₂) :
    ∀ i < min (vals₁.size + l.length) k, out₁[i]? = out₂[i]? := by
  induction l generalizing vals₁ vals₂ with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simpa using hbuf
  | cons hd tl ih =>
    simp only [List.foldlM_cons, bind, Option.bind] at h1 h2
    cases hs1 : evalStep? prepCur prepNext mainCur mainNext s2Cur₁ s2Next₁ publics₁
        isFirst₁ isLast₁ isTrans₁ vals₁ hd with
    | none => simp [hs1] at h1
    | some v1 =>
      cases hs2 : evalStep? prepCur prepNext mainCur mainNext s2Cur₂ s2Next₂ publics₂
          isFirst₂ isLast₂ isTrans₂ vals₂ hd with
      | none => simp [hs2] at h2
      | some v2 =>
        simp only [hs1, hs2, pure] at h1 h2
        have hstep := ih (vals₁.push v1) (vals₂.push v2)
          (by simp only [Array.size_push, hsize])
          (by
            intro i hi
            rw [Array.size_push] at hi
            by_cases hilt : i < vals₁.size
            · have hilt₂ : i < vals₂.size := by omega
              rw [Array.getElem?_push_lt hilt, Array.getElem?_push_lt hilt₂]
              have hb := hbuf i (by omega)
              rwa [Array.getElem?_eq_getElem hilt, Array.getElem?_eq_getElem hilt₂] at hb
            · have hieq : i = vals₁.size := by omega
              subst hieq
              rw [Array.getElem?_push_size, hsize, Array.getElem?_push_size]
              have hltK : vals₁.size < k := by omega
              have hpl : hd.LookupPlain := hplain 0 (by omega) hd rfl
              have htp : hd.ChildrenBefore vals₁.size := by
                simpa using htopo 0 hd rfl
              have heqStep := evalStep?_congr_of_plain
                (prepCur := prepCur) (prepNext := prepNext)
                (mainCur := mainCur) (mainNext := mainNext)
                (s2Cur₁ := s2Cur₁) (s2Next₁ := s2Next₁) (publics₁ := publics₁)
                (s2Cur₂ := s2Cur₂) (s2Next₂ := s2Next₂) (publics₂ := publics₂)
                (isFirst₁ := isFirst₁) (isLast₁ := isLast₁) (isTrans₁ := isTrans₁)
                (isFirst₂ := isFirst₂) (isLast₂ := isLast₂) (isTrans₂ := isTrans₂)
                hpl htp (fun j hj => hbuf j (by omega))
              rw [hs1, hs2] at heqStep
              exact heqStep)
          (by
            intro j node hnode
            rw [Array.size_push]
            have h := htopo (j + 1) node (by simpa using hnode)
            have heq : vals₁.size + (j + 1) = vals₁.size + 1 + j := by omega
            rwa [← heq])
          (by
            intro j hj node hnode
            rw [Array.size_push] at hj
            exact hplain (j + 1) (by omega) node (by simpa using hnode))
          h1 h2
        intro i hi
        refine hstep i ?_
        rw [Array.size_push]
        simp only [List.length_cons] at hi
        omega

/-- **Prefix Congruence of `sweepGraph?` under `Topological` and `LookupsPlain`:**
If `c` is topological and its first `k ≤ c.nodes.size` nodes are `LookupPlain`, then evaluating
`sweepGraph?` on two contexts that share `(prepCur, prepNext, mainCur, mainNext)` produces
identical values on every node `i < k`, independent of stage-2 columns, public inputs, and
row selectors. -/
theorem sweepGraph_prefix_congr_of_lookupsPlain {c : SysCircuit}
    (htopo : c.Topological)
    {k : Nat} (hk : k ≤ c.nodes.size)
    (hplain : ∀ i < k, ∀ node, c.nodes[i]? = some node → node.LookupPlain)
    {prepCur prepNext mainCur mainNext : Array EF}
    {s2Cur₁ s2Next₁ publics₁ s2Cur₂ s2Next₂ publics₂ : Array EF}
    {isFirst₁ isLast₁ isTrans₁ isFirst₂ isLast₂ isTrans₂ : EF}
    {vals₁ vals₂ : Array EF}
    (h1 : sweepGraph? c.nodes prepCur prepNext mainCur mainNext s2Cur₁ s2Next₁ publics₁
      isFirst₁ isLast₁ isTrans₁ = some vals₁)
    (h2 : sweepGraph? c.nodes prepCur prepNext mainCur mainNext s2Cur₂ s2Next₂ publics₂
      isFirst₂ isLast₂ isTrans₂ = some vals₂) :
    ∀ i < k, vals₁[i]? = vals₂[i]? := by
  rw [sweepGraph?_eq_foldlM] at h1 h2
  have hsz : (Array.mkEmpty (α := EF) c.nodes.size).size = 0 := rfl
  have hres := foldlM_sweep_prefix_congr k c.nodes.toList
    (Array.mkEmpty c.nodes.size) (Array.mkEmpty c.nodes.size) vals₁ vals₂
    rfl
    (fun i hi => by simp only [hsz, Nat.zero_min] at hi; exact absurd hi (Nat.not_lt_zero _))
    (fun j node hnode => by
      rw [hsz, Nat.zero_add]
      rw [Array.getElem?_toList] at hnode
      exact htopo j node hnode)
    (fun j hj node hnode => by
      rw [hsz, Nat.zero_add] at hj
      rw [Array.getElem?_toList] at hnode
      exact hplain j hj node hnode)
    h1 h2
  intro i hi
  refine hres i ?_
  rw [hsz, Nat.zero_add, Array.length_toList]
  omega

/-- **Lookup-Evaluation Independence from `checkTopological` + `checkLookupsPlain`:**
For any circuit passing the executable checks `checkTopological` and `checkLookupsPlain`,
every lookup's multiplicity and arguments evaluate identically under `sweepGraph?` for any
two contexts sharing `(prepCur, prepNext, mainCur, mainNext)` — completely independent of
stage-2 columns, public values (`β, γ, accPrev, accNext`), and row selectors. -/
theorem lookup_eval_congr_of_checkLookupsPlain {c : SysCircuit}
    (htopo : checkTopological c.nodes = true)
    (hlp : checkLookupsPlain c = true)
    {prepCur prepNext mainCur mainNext : Array EF}
    {s2Cur₁ s2Next₁ publics₁ s2Cur₂ s2Next₂ publics₂ : Array EF}
    {isFirst₁ isLast₁ isTrans₁ isFirst₂ isLast₂ isTrans₂ : EF}
    {vals₁ vals₂ : Array EF}
    (h1 : sweepGraph? c.nodes prepCur prepNext mainCur mainNext s2Cur₁ s2Next₁ publics₁
      isFirst₁ isLast₁ isTrans₁ = some vals₁)
    (h2 : sweepGraph? c.nodes prepCur prepNext mainCur mainNext s2Cur₂ s2Next₂ publics₂
      isFirst₂ isLast₂ isTrans₂ = some vals₂) :
    ∀ l ∈ c.lookups,
      vals₁[l.multiplicity]? = vals₂[l.multiplicity]? ∧
      ∀ a ∈ l.args, vals₁[a]? = vals₂[a]? := by
  obtain ⟨k, hk, hnodes, hlookups⟩ := checkLookupsPlain_sound hlp
  have hpre := sweepGraph_prefix_congr_of_lookupsPlain (checkTopological_sound htopo) hk hnodes h1 h2
  intro l hl
  obtain ⟨hm, hargs⟩ := hlookups l hl
  exact ⟨hpre l.multiplicity hm, fun a ha => hpre a (hargs a ha)⟩

/-! ## Executable `LookupsPlain` & `PlainOk` Validators for `Cryptix.CertiFRI.Stark.Circuit`

Mathlib-free executable checkers targeting `Cryptix.CertiFRI.Stark.{Node, Graph, Circuit, System}`
directly:
- `certiFriNodeIsPlain`: `true` iff a `Cryptix.CertiFRI.Stark.Node` reads neither a stage-2 column
  nor a public value (matching `Cryptix.CertiFRI.Stark.Node.Plain`).
- `certiFriPlainPrefixLen`: maximal prefix length `k ≤ nodes.size` of plain nodes.
- `checkCertiFriLookupsPlain`: executable validator implying `Cryptix.CertiFRI.Stark.Circuit.LookupsPlain`.
- `checkCertiFriPlainOk`: executable validator implying `Cryptix.CertiFRI.Stark.Circuit.PlainOk`.
- `checkCertiFriSystemLookupsPlain`: checks every circuit in a `Cryptix.CertiFRI.Stark.System`. -/

/-- Executable check matching `Cryptix.CertiFRI.Stark.Node.Plain`: reads neither `.stage2` nor `.pub`. -/
def certiFriNodeIsPlain {F : Type} : Cryptix.CertiFRI.Stark.Node F → Bool
  | .var col => col.source != .stage2
  | .pub _ => false
  | _ => true

/-- Maximal prefix length `k ≤ nodes.size` such that every node `i < k` satisfies
`certiFriNodeIsPlain`. -/
def certiFriPlainPrefixLen {F : Type} (nodes : Array (Cryptix.CertiFRI.Stark.Node F)) : Nat :=
  go 0
where
  go (i : Nat) : Nat :=
    if h : i < nodes.size then
      if certiFriNodeIsPlain nodes[i] then go (i + 1) else i
    else
      nodes.size
  termination_by nodes.size - i

private theorem certiFriPlainPrefixLen_go_ge {F : Type}
    (nodes : Array (Cryptix.CertiFRI.Stark.Node F)) (i : Nat) (hi : i ≤ nodes.size) :
    i ≤ certiFriPlainPrefixLen.go nodes i := by
  unfold certiFriPlainPrefixLen.go
  split
  · next h =>
    split
    · exact Nat.le_trans (Nat.le_succ i) (certiFriPlainPrefixLen_go_ge nodes (i + 1) h)
    · exact Nat.le_refl i
  · exact hi
termination_by nodes.size - i

private theorem certiFriPlainPrefixLen_go_le {F : Type}
    (nodes : Array (Cryptix.CertiFRI.Stark.Node F)) (i : Nat) (_hi : i ≤ nodes.size) :
    certiFriPlainPrefixLen.go nodes i ≤ nodes.size := by
  unfold certiFriPlainPrefixLen.go
  split
  · next h =>
    split
    · exact certiFriPlainPrefixLen_go_le nodes (i + 1) h
    · exact Nat.le_of_lt h
  · exact Nat.le_refl _
termination_by nodes.size - i

private theorem certiFriPlainPrefixLen_go_plain {F : Type}
    (nodes : Array (Cryptix.CertiFRI.Stark.Node F)) (i : Nat) (hi : i ≤ nodes.size)
    (hpre : ∀ j < i, ∀ node, nodes[j]? = some node → certiFriNodeIsPlain node = true) :
    ∀ j < certiFriPlainPrefixLen.go nodes i, ∀ node, nodes[j]? = some node →
      certiFriNodeIsPlain node = true := by
  unfold certiFriPlainPrefixLen.go
  split
  · next h =>
    split
    · next hp =>
      refine certiFriPlainPrefixLen_go_plain nodes (i + 1) h fun j hj node hnode => ?_
      if hlt : j < i then
        exact hpre j hlt node hnode
      else
        have heq : j = i := by omega
        subst heq
        rw [Array.getElem?_eq_getElem h, Option.some.injEq] at hnode
        subst hnode
        exact hp
    · exact hpre
  · intro j hj node hnode
    exact hpre j (by omega) node hnode
termination_by nodes.size - i

theorem certiFriPlainPrefixLen_le {F : Type} (nodes : Array (Cryptix.CertiFRI.Stark.Node F)) :
    certiFriPlainPrefixLen nodes ≤ nodes.size :=
  certiFriPlainPrefixLen_go_le nodes 0 (Nat.zero_le _)

theorem certiFriPlainPrefixLen_isPlain {F : Type} (nodes : Array (Cryptix.CertiFRI.Stark.Node F)) :
    ∀ i < certiFriPlainPrefixLen nodes, ∀ node, nodes[i]? = some node →
      certiFriNodeIsPlain node = true :=
  certiFriPlainPrefixLen_go_plain nodes 0 (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _))

theorem certiFriPlainPrefixLen_eq_size_of_all {F : Type}
    (nodes : Array (Cryptix.CertiFRI.Stark.Node F))
    (hall : ∀ i < nodes.size, ∀ node, nodes[i]? = some node → certiFriNodeIsPlain node = true) :
    certiFriPlainPrefixLen nodes = nodes.size := by
  suffices ∀ i, i ≤ nodes.size → certiFriPlainPrefixLen.go nodes i = nodes.size from
    this 0 (Nat.zero_le _)
  intro i hi
  unfold certiFriPlainPrefixLen.go
  split
  · next h =>
    have hp : certiFriNodeIsPlain nodes[i] = true :=
      hall i h nodes[i] (Array.getElem?_eq_getElem h)
    simp only [hp, ↓reduceIte]
    exact certiFriPlainPrefixLen_eq_size_of_all_aux nodes hall (i + 1) h
  · rfl
where
  certiFriPlainPrefixLen_eq_size_of_all_aux {F : Type}
      (nodes : Array (Cryptix.CertiFRI.Stark.Node F))
      (hall : ∀ i < nodes.size, ∀ node, nodes[i]? = some node → certiFriNodeIsPlain node = true)
      (i : Nat) (hi : i ≤ nodes.size) :
      certiFriPlainPrefixLen.go nodes i = nodes.size := by
    unfold certiFriPlainPrefixLen.go
    split
    · next h =>
      have hp : certiFriNodeIsPlain nodes[i] = true :=
        hall i h nodes[i] (Array.getElem?_eq_getElem h)
      simp only [hp, ↓reduceIte]
      exact certiFriPlainPrefixLen_eq_size_of_all_aux nodes hall (i + 1) h
    · rfl
  termination_by nodes.size - i

/-- Executable validator for `Cryptix.CertiFRI.Stark.Circuit.LookupsPlain`. -/
def checkCertiFriLookupsPlain {F : Type} (c : Cryptix.CertiFRI.Stark.Circuit F) : Bool :=
  let k := certiFriPlainPrefixLen c.graph.nodes
  c.graph.lookups.all fun l =>
    decide (l.multiplicity < k) && l.args.all fun a => decide (a < k)

/-- Executable validator for `Cryptix.CertiFRI.Stark.Circuit.PlainOk` (both zeros and lookups
within the maximal plain node prefix). -/
def checkCertiFriPlainOk {F : Type} (c : Cryptix.CertiFRI.Stark.Circuit F) : Bool :=
  let k := certiFriPlainPrefixLen c.graph.nodes
  (c.graph.zeros.all fun z => decide (z < k)) &&
    c.graph.lookups.all fun l =>
      decide (l.multiplicity < k) && l.args.all fun a => decide (a < k)

/-- Executable validator checking `checkCertiFriLookupsPlain` on every circuit of a
`Cryptix.CertiFRI.Stark.System`. -/
def checkCertiFriSystemLookupsPlain {F D : Type} (sys : Cryptix.CertiFRI.Stark.System F D) : Bool :=
  sys.circuits.all checkCertiFriLookupsPlain

theorem checkCertiFriLookupsPlain_implies {F : Type} {c : Cryptix.CertiFRI.Stark.Circuit F}
    (h : checkCertiFriLookupsPlain c = true) :
    ∃ k, k ≤ c.graph.nodes.size ∧
      (∀ i < k, ∀ node, c.graph.nodes[i]? = some node → certiFriNodeIsPlain node = true) ∧
      (∀ l ∈ c.graph.lookups, l.multiplicity < k ∧ ∀ a ∈ l.args, a < k) := by
  unfold checkCertiFriLookupsPlain at h
  refine ⟨certiFriPlainPrefixLen c.graph.nodes, certiFriPlainPrefixLen_le c.graph.nodes,
    certiFriPlainPrefixLen_isPlain c.graph.nodes, ?_⟩
  intro l hl
  have hmem := Array.all_eq_true_iff_forall_mem.mp h l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
  exact ⟨hmem.1, fun a ha => of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp hmem.2 a ha)⟩

theorem checkCertiFriPlainOk_implies {F : Type} {c : Cryptix.CertiFRI.Stark.Circuit F}
    (h : checkCertiFriPlainOk c = true) :
    ∃ k, k ≤ c.graph.nodes.size ∧
      (∀ i < k, ∀ node, c.graph.nodes[i]? = some node → certiFriNodeIsPlain node = true) ∧
      (∀ z ∈ c.graph.zeros, z < k) ∧
      (∀ l ∈ c.graph.lookups, l.multiplicity < k ∧ ∀ a ∈ l.args, a < k) := by
  unfold checkCertiFriPlainOk at h
  simp only [Bool.and_eq_true] at h
  refine ⟨certiFriPlainPrefixLen c.graph.nodes, certiFriPlainPrefixLen_le c.graph.nodes,
    certiFriPlainPrefixLen_isPlain c.graph.nodes, ?_, ?_⟩
  · intro z hz
    exact of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp h.1 z hz)
  · intro l hl
    have hmem := Array.all_eq_true_iff_forall_mem.mp h.2 l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact ⟨hmem.1, fun a ha => of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp hmem.2 a ha)⟩

/-! ## Regression Controls: Wave 17 Finding 30 (`Admissible.constraintsPlainOk`) -/

section Finding30LookupsPlainControls

private def f30PublicInZerosCircuit : SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.var .main .current 0, .publicInput 6, .sub 0 1],
    zeros := #[2], lookups := #[] }

private def f30UnusedPublicBeforeZeroCircuit : SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.publicInput 0, .var .main .current 0],
    zeros := #[1], lookups := #[] }

private def f30UnusedStage2BeforeZeroCircuit : SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.var .stage2 .current 0, .var .main .current 0],
    zeros := #[1], lookups := #[] }

private def f30PlainZeroTrailingPublicCircuit : SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
    nodes := #[.var .main .current 0, .isTransition, .mul 0 1, .publicInput 0],
    zeros := #[2], lookups := #[] }

#guard (checkCompilerContexts f30PublicInZerosCircuit).isOk == false
#guard checkConstraintsPlain f30PublicInZerosCircuit == false
#guard (checkCompilerContexts f30UnusedPublicBeforeZeroCircuit).isOk == false
#guard checkConstraintsPlain f30UnusedPublicBeforeZeroCircuit == false
#guard (checkCompilerContexts f30UnusedStage2BeforeZeroCircuit).isOk == false
#guard checkConstraintsPlain f30UnusedStage2BeforeZeroCircuit == false
#guard (checkCompilerContexts f30PlainZeroTrailingPublicCircuit).isOk == true
#guard checkConstraintsPlain f30PlainZeroTrailingPublicCircuit == true

end Finding30LookupsPlainControls

end Ix.Cert.MultiStark
