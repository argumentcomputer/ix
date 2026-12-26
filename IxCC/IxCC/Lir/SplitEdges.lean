import IxCC.Lir.Graph

/-!
# Critical-edge splitting

A Lir pass that makes every edge non-critical (`WellFormed`
condition 3). `Rt.lower` is responsible for emitting
critical-edge-free Lir; this pass is the tool it (and the tests) use.

Each critical edge `b → s` with arguments `as` becomes `b → e` without
arguments and `e → s` with `as`, where `e` is a new empty block. The
arguments are read in `e` rather than `b`, in the same environment: `e`
defines nothing, and `brOvf`'s result is already bound on the edge.

**The clock is preserved exactly.** The new blocks of `b` are placed right
after `b` in label order and later labels shift up, so labels keep their
relative order. Then `b → e` is forward (free) and `e → s` is charged iff
`s ≤ b` in the old numbering, just as `b → s` was. `eval` therefore gives the
same outcome at every clock, which `check-lir` tests on generated programs.
-/

namespace IxCC.Lir

namespace Func

/-- The new label of each old block, from `label` on: its index plus the
split blocks before it (`offset` so far). -/
def newLabels : List Nat → Nat → Nat → List Label
  | [], _, _ => []
  | split :: splits, label, offset => (label + offset) :: newLabels splits (label + 1) (offset + split)

/-- A block's edges with each critical one redirected to its split block
(numbered from `first`), and the critical edges in order. -/
def splitEdges (critical : Edge → Bool) (relabel : Label → Label) (first : Label) :
    List Edge → List Edge → List Edge → List Edge × List Edge
  | [], edges, pending => (edges, pending)
  | e :: rest, edges, pending =>
    if critical e then
      splitEdges critical relabel first rest (edges ++ [{ target := first + pending.length, args := [] }])
        (pending ++ [e])
    else
      splitEdges critical relabel first rest (edges ++ [{ e with target := relabel e.target }]) pending

/-- Split every critical edge (see the module note). The entry keeps
label 0, and a function without critical edges is returned unchanged.
Kernel-evaluable style: the blocks are walked as a list, the
predecessor counts and labels are lists built once, and no array is
indexed. -/
def splitCriticalEdges (f : Func) : Func :=
  let blocks := f.blocks.toList
  let n := blocks.length
  let succs := blocks.flatMap (·.term.succs)
  let preds := (List.range n).map succs.count
  let critical (b : Block) (e : Edge) : Bool :=
    b.term.edges.length ≥ 2 && (preds[e.target]?.getD 0) ≥ 2
  let splits := blocks.map fun b => (b.term.edges.filter (critical b)).length
  if splits.all (· == 0) then f else
  let labels := newLabels splits 0 0
  let total := splits.sum
  let relabel (l : Label) : Label := if l < n then labels[l]?.getD l else l + total
  let rec emit : List Block → List Label → List Block
    | [], _ => []
    | block :: rest, label :: labels =>
      let (edges, pending) := splitEdges (critical block) relabel (label + 1) block.term.edges [] []
      ({ block with term := block.term.setEdges edges } ::
        pending.map fun e =>
          let targetCold := ((blocks[e.target]?).map (·.cold)).getD false
          { term := .jump { e with target := relabel e.target }, cold := block.cold || targetCold }) ++
        emit rest labels
    | _ :: _, [] => []
  { f with blocks := (emit blocks labels).toArray }

/-! ## `O(B + E)` compiled fast path for `Func.splitCriticalEdges` -/

private def addSuccCounts (counts : Array Nat) (ss : List Label) : Array Nat :=
  ss.foldl (init := counts) fun counts s =>
    if s < counts.size then counts.modify s (· + 1) else counts

private theorem addSuccCounts_size (counts : Array Nat) (ss : List Label) :
    (addSuccCounts counts ss).size = counts.size := by
  induction ss generalizing counts with
  | nil => rfl
  | cons s ss ih =>
    simp only [addSuccCounts, List.foldl_cons] at ih ⊢
    rw [ih]
    split <;> simp

private theorem addSuccCounts_getElem (counts : Array Nat) (ss : List Label)
    {i : Nat} (hi : i < counts.size) :
    (addSuccCounts counts ss)[i]'(by rw [addSuccCounts_size]; exact hi) =
      counts[i] + ss.count i := by
  induction ss generalizing counts with
  | nil => simp [addSuccCounts]
  | cons s ss ih =>
    simp only [addSuccCounts, List.foldl_cons] at ih ⊢
    by_cases hs : s < counts.size
    · simp only [hs, ↓reduceIte]
      have hsz : (counts.modify s (· + 1)).size = counts.size := Array.size_modify
      have hih := ih (counts.modify s (· + 1)) (by rw [hsz]; exact hi)
      rw [hih]
      by_cases hsi : s = i
      · subst hsi
        rw [Array.getElem_modify_self, List.count_cons_self]
        omega
      · rw [Array.getElem_modify_of_ne hsi, List.count_cons_of_ne hsi]
    · simp only [hs, ↓reduceIte]
      have hne : s ≠ i := fun h => hs (h ▸ hi)
      rw [ih counts hi, List.count_cons_of_ne hne]

private theorem predCounts_fold_size (bs : List Block) (counts : Array Nat) :
    (bs.foldl (init := counts) fun counts b => addSuccCounts counts b.term.succs).size =
      counts.size := by
  induction bs generalizing counts with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [ih, addSuccCounts_size]

private theorem predCounts_fold_getElem (bs : List Block) (counts : Array Nat)
    {i : Nat} (hi : i < counts.size) :
    (bs.foldl (init := counts) fun counts b => addSuccCounts counts b.term.succs)[i]'(by
        rw [predCounts_fold_size]; exact hi) =
      counts[i] + (bs.flatMap (·.term.succs)).count i := by
  induction bs generalizing counts with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.count_append]
    have hi1 : i < (addSuccCounts counts b.term.succs).size := by
      rw [addSuccCounts_size]; exact hi
    rw [ih (addSuccCounts counts b.term.succs) hi1, addSuccCounts_getElem counts b.term.succs hi]
    omega

private theorem predCounts_getD_eq (f : Func) (t : Nat) :
    (f.predCounts[t]?.getD 0) =
      (((List.range f.blocks.toList.length).map
        (f.blocks.toList.flatMap (·.term.succs)).count)[t]?.getD 0) := by
  have hfold : f.predCounts =
      f.blocks.toList.foldl (init := Array.replicate f.blocks.size 0)
        (fun counts b => addSuccCounts counts b.term.succs) := rfl
  have hsz : f.predCounts.size = f.blocks.size := by
    rw [hfold, predCounts_fold_size, Array.size_replicate]
  by_cases ht : t < f.blocks.size
  · have htList : t < ((List.range f.blocks.toList.length).map
        (f.blocks.toList.flatMap (·.term.succs)).count).length := by
      simp [ht]
    rw [Array.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem htList]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    have hg := predCounts_fold_getElem f.blocks.toList (Array.replicate f.blocks.size 0)
      (i := t) (by simp [ht])
    simpa [hfold, Array.getElem_replicate] using hg
  · have hge1 : f.predCounts.size ≤ t := by omega
    have hge2 : ((List.range f.blocks.toList.length).map
        (f.blocks.toList.flatMap (·.term.succs)).count).length ≤ t := by
      simp; omega
    rw [Array.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

private def buildSplitLabelsGo (blocks : Array Block) (critical : Block → Edge → Bool) :
    Nat → Nat → Nat → Array Label → Array Label × Nat
  | 0, _, offset, acc => (acc, offset)
  | rem + 1, i, offset, acc =>
    if h : i < blocks.size then
      let b := blocks[i]
      let s := if b.term.edges.length ≥ 2 then (b.term.edges.filter (critical b)).length else 0
      buildSplitLabelsGo blocks critical rem (i + 1) (offset + s) (acc.push (i + offset))
    else (acc, offset)

private theorem block_splits_eq (predsArr : Array Nat) (b : Block) :
    (let critical (b : Block) (e : Edge) : Bool :=
       b.term.edges.length ≥ 2 && (predsArr[e.target]?.getD 0) ≥ 2
     if b.term.edges.length ≥ 2 then (b.term.edges.filter (critical b)).length else 0) =
    (b.term.edges.filter fun e =>
      b.term.edges.length ≥ 2 && (predsArr[e.target]?.getD 0) ≥ 2).length := by
  dsimp only
  by_cases h : b.term.edges.length ≥ 2
  · simp [h]
  · simp only [h, decide_false, Bool.false_and, ↓reduceIte]
    have hnil : b.term.edges.filter (fun _ => false) = [] := by
      induction b.term.edges with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    simp [hnil]

private theorem buildSplitLabelsGo_spec (blocks : Array Block) (predsArr : Array Nat) :
    let critical (b : Block) (e : Edge) : Bool :=
      b.term.edges.length ≥ 2 && (predsArr[e.target]?.getD 0) ≥ 2
    let splits := blocks.toList.map fun b => (b.term.edges.filter (critical b)).length
    ∀ (rem i offset : Nat) (acc : Array Label), i + rem = blocks.size →
      (buildSplitLabelsGo blocks critical rem i offset acc).1.toList =
        acc.toList ++ newLabels (splits.drop i) i offset ∧
      (buildSplitLabelsGo blocks critical rem i offset acc).2 =
        offset + (splits.drop i).sum := by
  intro critical splits rem
  induction rem with
  | zero =>
    intro i offset acc hi
    have hge : splits.length ≤ i := by simp [splits]; omega
    simp [buildSplitLabelsGo, List.drop_eq_nil_of_le hge, newLabels]
  | succ rem ih =>
    intro i offset acc hi
    have hlt : i < blocks.size := by omega
    have hltS : i < splits.length := by simp [splits]; omega
    have hdrop : splits.drop i = splits[i] :: splits.drop (i + 1) := List.drop_eq_getElem_cons hltS
    have hsi : splits[i] = (blocks[i].term.edges.filter (critical blocks[i])).length := by
      simp [splits]
    simp only [buildSplitLabelsGo, hlt, ↓reduceDIte]
    have hseq : (if blocks[i].term.edges.length ≥ 2 then
        (blocks[i].term.edges.filter (critical blocks[i])).length else 0) = splits[i] := by
      rw [hsi]; exact block_splits_eq predsArr blocks[i]
    rw [hseq]
    obtain ⟨h1, h2⟩ := ih (i + 1) (offset + splits[i]) (acc.push (i + offset)) (by omega)
    rw [h1, h2, hdrop]
    simp only [newLabels, List.sum_cons, Array.toList_push, List.append_assoc, List.singleton_append]
    exact ⟨trivial, by omega⟩

private theorem sum_eq_zero_iff_all_zero : ∀ (xs : List Nat), (xs.sum == 0) = xs.all (· == 0)
  | [] => rfl
  | x :: xs => by
    simp only [List.sum_cons, List.all_cons]
    cases x with
    | zero => simpa using sum_eq_zero_iff_all_zero xs
    | succ k =>
      have h1 : (k + 1 + xs.sum == 0) = false := by
        simp only [beq_eq_false_iff_ne]; omega
      simp [h1]

private def emitBlocksGo (blocks : Array Block) (labelsArr : Array Label)
    (critical : Block → Edge → Bool) (relabel : Label → Label) :
    Nat → Nat → Array Block → Array Block
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < blocks.size then
      let block := blocks[i]
      let label := labelsArr[i]?.getD 0
      let (edges, pending) := splitEdges (critical block) relabel (label + 1) block.term.edges [] []
      let acc := acc.push { block with term := block.term.setEdges edges }
      let acc := pending.foldl (init := acc) fun acc e =>
        let targetCold := ((blocks[e.target]?).map (·.cold)).getD false
        acc.push { term := .jump { e with target := relabel e.target },
                   cold := block.cold || targetCold }
      emitBlocksGo blocks labelsArr critical relabel rem (i + 1) acc
    else acc

private theorem foldl_push_toList {α β : Type} (g : α → β) (xs : List α) (acc : Array β) :
    (xs.foldl (init := acc) fun acc x => acc.push (g x)).toList = acc.toList ++ xs.map g := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, ih, Array.toList_push, List.append_assoc,
      List.singleton_append]

private theorem emitBlocksGo_spec (blocks : Array Block) (labelsArr : Array Label)
    (critical : Block → Edge → Bool) (relabel : Label → Label)
    (hsz : labelsArr.size = blocks.size) :
    ∀ (rem i : Nat) (acc : Array Block), i + rem = blocks.size →
      (emitBlocksGo blocks labelsArr critical relabel rem i acc).toList =
        acc.toList ++ splitCriticalEdges.emit blocks.toList critical relabel
          (blocks.toList.drop i) (labelsArr.toList.drop i) := by
  intro rem
  induction rem with
  | zero =>
    intro i acc hi
    have hge1 : blocks.toList.length ≤ i := by simp; omega
    have hge2 : labelsArr.toList.length ≤ i := by simp [hsz]; omega
    simp [emitBlocksGo, List.drop_eq_nil_of_le hge1, List.drop_eq_nil_of_le hge2,
      splitCriticalEdges.emit]
  | succ rem ih =>
    intro i acc hi
    have hlt : i < blocks.size := by omega
    have hltL : i < labelsArr.size := by omega
    have hdropB : blocks.toList.drop i = blocks[i] :: blocks.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hlt]), Array.getElem_toList]
    have hdropL : labelsArr.toList.drop i = labelsArr[i] :: labelsArr.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hltL]), Array.getElem_toList]
    simp only [emitBlocksGo, hlt, ↓reduceDIte, Array.getElem?_eq_getElem hltL, Option.getD_some]
    rw [hdropB, hdropL, splitCriticalEdges.emit]
    rw [ih (i + 1) _ (by omega)]
    rw [foldl_push_toList]
    simp only [Array.toList_push, Array.getElem?_toList, List.append_assoc, List.cons_append,
      List.nil_append]

/-- `O(B + E)` compiled fast path for `Func.splitCriticalEdges`: uses `f.predCounts` (`Array Nat`),
`O(1)` array indexing for labels and cold flags, and direct pre-sized `Array Block` construction. -/
def splitCriticalEdgesFast (f : Func) : Func :=
  let blocks := f.blocks
  let n := blocks.size
  let predsArr := f.predCounts
  let critical (b : Block) (e : Edge) : Bool :=
    b.term.edges.length ≥ 2 && (predsArr[e.target]?.getD 0) ≥ 2
  let (labelsArr, total) := buildSplitLabelsGo blocks critical n 0 0 (Array.mkEmpty n)
  if total == 0 then f else
  let relabel (l : Label) : Label :=
    if h : l < labelsArr.size then labelsArr[l] else l + total
  let out := emitBlocksGo blocks labelsArr critical relabel n 0 (Array.mkEmpty (n + total))
  { f with blocks := out }

private theorem toList_mkEmpty {α : Type} (k : Nat) : (Array.mkEmpty k : Array α).toList = [] := rfl

theorem splitCriticalEdges_eq_fast_apply (f : Func) :
    f.splitCriticalEdges = f.splitCriticalEdgesFast := by
  unfold splitCriticalEdges splitCriticalEdgesFast
  have hcrit : ∀ (b : Block) (e : Edge),
      (decide (b.term.edges.length ≥ 2) &&
        decide (((List.range f.blocks.toList.length).map
          (f.blocks.toList.flatMap (·.term.succs)).count)[e.target]?.getD 0 ≥ 2)) =
      (decide (b.term.edges.length ≥ 2) &&
        decide ((f.predCounts[e.target]?.getD 0) ≥ 2)) := by
    intro b e
    rw [predCounts_getD_eq]
  dsimp only
  simp only [hcrit]
  let critical : Block → Edge → Bool := fun b e =>
    decide (b.term.edges.length ≥ 2) && decide ((f.predCounts[e.target]?.getD 0) ≥ 2)
  let splits := f.blocks.toList.map fun b => (b.term.edges.filter (critical b)).length
  obtain ⟨hlab, htot⟩ := buildSplitLabelsGo_spec f.blocks f.predCounts f.blocks.size 0 0
    (Array.mkEmpty f.blocks.size) (by omega)
  simp only [List.drop_zero, toList_mkEmpty, List.nil_append, Nat.zero_add] at hlab htot
  let pair := buildSplitLabelsGo f.blocks critical f.blocks.size 0 0 (Array.mkEmpty f.blocks.size)
  have hlab' : pair.1.toList = newLabels splits 0 0 := hlab
  have htot' : pair.2 = splits.sum := htot
  have hzero : splits.all (· == 0) = (pair.2 == 0) := by
    rw [htot', sum_eq_zero_iff_all_zero]
  by_cases hz : (pair.2 == 0) = true
  · have hz1 : splits.all (· == 0) = true := hzero.trans hz
    change (if splits.all (· == 0) = true then f else _) = (if (pair.2 == 0) = true then f else _)
    simp only [hz, hz1, ↓reduceIte]
  · have hz1 : splits.all (· == 0) ≠ true := fun h => hz (hzero.symm.trans h)
    change (if splits.all (· == 0) = true then f else _) = (if (pair.2 == 0) = true then f else _)
    rw [ite_eq_right (fun h => absurd h hz1), ite_eq_right (fun h => absurd h hz)]
    have hnewLen : ∀ (ss : List Nat) (a b : Nat), (newLabels ss a b).length = ss.length := by
      intro ss
      induction ss with
      | nil => intros; rfl
      | cons _ _ ih => intro a b; simp [newLabels, ih]
    have hlabSz : pair.1.size = f.blocks.size := by
      have : pair.1.toList.length = (newLabels splits 0 0).length := congrArg List.length hlab'
      simpa [hnewLen, splits] using this
    have hrel :
        (fun l : Label => if l < f.blocks.toList.length then
            (newLabels splits 0 0)[l]?.getD l else l + splits.sum) =
        (fun l : Label => if h : l < pair.1.size then pair.1[l] else l + pair.2) := by
      funext l
      rw [← hlab', ← htot']
      simp only [Array.length_toList]
      by_cases hl : l < f.blocks.size
      · have hl' : l < pair.1.size := hlabSz.symm ▸ hl
        simp only [hl, hl', ↓reduceIte, ↓reduceDIte, Array.getElem?_toList,
          Array.getElem?_eq_getElem hl', Option.getD_some]
      · have hl' : ¬ l < pair.1.size := fun h => hl (hlabSz ▸ h)
        simp [hl, hl']
    rw [hrel]
    refine congrArg (fun bs => { f with blocks := bs }) ?_
    apply Array.toList_inj.mp
    rw [List.toList_toArray]
    have hemit := emitBlocksGo_spec f.blocks pair.1 critical
      (fun l => if h : l < pair.1.size then pair.1[l] else l + pair.2)
      hlabSz f.blocks.size 0 (Array.mkEmpty (f.blocks.size + pair.2)) (by omega)
    simp only [toList_mkEmpty, List.nil_append, List.drop_zero, hlab'] at hemit
    exact hemit.symm

@[csimp] theorem funcSplitCriticalEdges_eq_fast : @splitCriticalEdges = @splitCriticalEdgesFast := by
  funext f
  exact splitCriticalEdges_eq_fast_apply f

end Func

/-- Split every function's critical edges. The functions are mapped as a list (no
library `Array` loop: `RcReplay.runUnified` reaches this); `splitCriticalEdges_eq` is the
`Array.map` form. -/
def Program.splitCriticalEdges (p : Program) : Program :=
  { p with funcs := ⟨p.funcs.toList.map Func.splitCriticalEdges⟩ }

/-- `Program.splitCriticalEdges` as an `Array.map`. -/
theorem Program.splitCriticalEdges_eq (p : Program) :
    p.splitCriticalEdges = { p with funcs := p.funcs.map Func.splitCriticalEdges } := by
  unfold Program.splitCriticalEdges
  congr 1
  apply Array.toList_inj.mp
  simp

/-! ## Parallel compiled fast path for `Program.splitCriticalEdges` -/

private def splitChunkRangesGo (funcs : Array Func) (minBlocks maxFuncs : Nat) :
    Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, start, cur, _, _, acc =>
    (if start < cur then (start, cur) :: acc else acc).reverse
  | rem + 1, start, cur, blkSum, fnCnt, acc =>
    let b := (funcs[cur]?.map (·.blocks.size)).getD 0
    let cur' := cur + 1
    let blkSum' := blkSum + b
    let fnCnt' := fnCnt + 1
    if blkSum' ≥ minBlocks || fnCnt' ≥ maxFuncs then
      splitChunkRangesGo funcs minBlocks maxFuncs rem cur' cur' 0 0 ((start, cur') :: acc)
    else
      splitChunkRangesGo funcs minBlocks maxFuncs rem start cur' blkSum' fnCnt' acc

private def isSpanPartition : List (Nat × Nat) → Nat → Nat → Prop
  | [], lo, hi => lo = hi
  | (a, b) :: rest, lo, hi => lo = a ∧ a ≤ b ∧ isSpanPartition rest b hi

private theorem isSpanPartition_le : ∀ {spans : List (Nat × Nat)} {lo hi : Nat},
    isSpanPartition spans lo hi → lo ≤ hi
  | [], _, _, h => by cases h; exact Nat.le_refl _
  | (_, _) :: _, _, _, ⟨rfl, hab, hrest⟩ => Nat.le_trans hab (isSpanPartition_le hrest)

private theorem isSpanPartition_append {xs ys : List (Nat × Nat)} {a b c : Nat}
    (hx : isSpanPartition xs a b) (hy : isSpanPartition ys b c) :
    isSpanPartition (xs ++ ys) a c := by
  induction xs generalizing a with
  | nil =>
    cases hx
    exact hy
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    rcases hx with ⟨rfl, hlr, hrest⟩
    exact ⟨rfl, hlr, ih hrest⟩

private theorem splitChunkRangesGo_partition (funcs : Array Func) (minBlocks maxFuncs : Nat) :
    ∀ (rem start cur blkSum fnCnt : Nat) (acc : List (Nat × Nat)),
      start ≤ cur → isSpanPartition acc.reverse 0 start →
      isSpanPartition (splitChunkRangesGo funcs minBlocks maxFuncs rem start cur blkSum fnCnt acc)
        0 (cur + rem) := by
  intro rem
  induction rem with
  | zero =>
    intro start cur blkSum fnCnt acc hle hacc
    simp only [splitChunkRangesGo, Nat.add_zero]
    split
    · rename_i hlt
      rw [List.reverse_cons]
      exact isSpanPartition_append hacc ⟨rfl, Nat.le_of_lt hlt, rfl⟩
    · rename_i hge
      have heq : start = cur := by omega
      subst heq
      exact hacc
  | succ rem ih =>
    intro start cur blkSum fnCnt acc hle hacc
    simp only [splitChunkRangesGo]
    split
    · have hacc' : isSpanPartition (((start, cur + 1) :: acc).reverse) 0 (cur + 1) := by
        rw [List.reverse_cons]
        exact isSpanPartition_append hacc ⟨rfl, by omega, rfl⟩
      have h := ih (cur + 1) (cur + 1) 0 0 ((start, cur + 1) :: acc) (Nat.le_refl _) hacc'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    · have h := ih start (cur + 1)
        (blkSum + (funcs[cur]?.map (·.blocks.size)).getD 0) (fnCnt + 1) acc (by omega) hacc
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private def mapSplitSliceGo (funcs : Array Func) : Nat → Nat → Array Func → Array Func
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < funcs.size then
      mapSplitSliceGo funcs rem (i + 1) (acc.push funcs[i].splitCriticalEdges)
    else acc

private theorem mapSplitSliceGo_toList (funcs : Array Func) :
    ∀ (rem i : Nat) (acc : Array Func), i + rem ≤ funcs.size →
      (mapSplitSliceGo funcs rem i acc).toList =
        acc.toList ++ ((funcs.toList.drop i).take rem).map Func.splitCriticalEdges := by
  intro rem
  induction rem with
  | zero => intro i acc _; simp [mapSplitSliceGo]
  | succ rem ih =>
    intro i acc hle
    have hlt : i < funcs.size := by omega
    simp only [mapSplitSliceGo, hlt, ↓reduceDIte]
    rw [ih (i + 1) (acc.push funcs[i].splitCriticalEdges) (by omega)]
    have hdrop : funcs.toList.drop i = funcs[i] :: funcs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hlt]), Array.getElem_toList]
    rw [hdrop]
    simp [Array.toList_push, List.append_assoc]

private theorem joinSplitTasks_toList (funcs : Array Func) :
    ∀ (spans : List (Nat × Nat)) (lo hi : Nat) (acc : Array Func),
      isSpanPartition spans lo hi → hi ≤ funcs.size →
      ((spans.map fun (a, b) =>
          Task.spawn fun _ => mapSplitSliceGo funcs (b - a) a (Array.mkEmpty (b - a))).foldl
        (init := acc) (fun out t => out ++ t.get)).toList =
        acc.toList ++ ((funcs.toList.drop lo).take (hi - lo)).map Func.splitCriticalEdges := by
  intro spans
  induction spans with
  | nil =>
    intro lo hi acc hpart _
    cases hpart
    simp
  | cons p rest ih =>
    intro lo hi acc hpart hhi
    rcases p with ⟨a, b⟩
    rcases hpart with ⟨rfl, hab, hrest⟩
    have hble : b ≤ hi := isSpanPartition_le hrest
    simp only [List.map_cons, List.foldl_cons]
    have hget : (Task.spawn fun _ => mapSplitSliceGo funcs (b - lo) lo (Array.mkEmpty (b - lo))).get =
        mapSplitSliceGo funcs (b - lo) lo (Array.mkEmpty (b - lo)) := rfl
    rw [hget, ih b hi _ hrest hhi]
    rw [Array.toList_append, mapSplitSliceGo_toList funcs (b - lo) lo _ (by omega)]
    have hmk : (Array.mkEmpty (b - lo) : Array Func).toList = [] := rfl
    simp only [hmk, List.nil_append, List.append_assoc, ← List.map_append]
    congr 2
    have hsplit : (funcs.toList.drop lo).take (hi - lo) =
        (funcs.toList.drop lo).take (b - lo) ++ ((funcs.toList.drop lo).drop (b - lo)).take (hi - b) := by
      have hlen : hi - lo = (b - lo) + (hi - b) := by omega
      rw [hlen, List.take_add]
    rw [hsplit, List.drop_drop, show lo + (b - lo) = b by omega]

/-- Parallel compiled fast path for `Program.splitCriticalEdges`: partitions functions into
block-weighted contiguous chunks and splits them concurrently via `Task.spawn`. -/
def Program.splitCriticalEdgesFast (p : Program) : Program :=
  if p.funcs.size < 2 then
    { p with funcs := p.funcs.map Func.splitCriticalEdges }
  else
    let spans := splitChunkRangesGo p.funcs 64 16 p.funcs.size 0 0 0 0 []
    let tasks := spans.map fun (a, b) =>
      Task.spawn fun _ => mapSplitSliceGo p.funcs (b - a) a (Array.mkEmpty (b - a))
    let out := tasks.foldl (init := Array.mkEmpty p.funcs.size) fun out t => out ++ t.get
    { p with funcs := out }

@[csimp] theorem programSplitCriticalEdges_eq_fast :
    @Program.splitCriticalEdges = @Program.splitCriticalEdgesFast := by
  funext p
  unfold Program.splitCriticalEdges Program.splitCriticalEdgesFast
  split
  · congr 1
    apply Array.toList_inj.mp
    simp
  · congr 1
    apply Array.toList_inj.mp
    have hpart := splitChunkRangesGo_partition p.funcs 64 16 p.funcs.size 0 0 0 0 []
      (Nat.le_refl 0) rfl
    simp only [Nat.zero_add] at hpart
    have hjoin := joinSplitTasks_toList p.funcs
      (splitChunkRangesGo p.funcs 64 16 p.funcs.size 0 0 0 0 [])
      0 p.funcs.size (Array.mkEmpty p.funcs.size) hpart (Nat.le_refl _)
    have hmk : (Array.mkEmpty p.funcs.size : Array Func).toList = [] := rfl
    simp only [hmk, List.nil_append, List.drop_zero, Nat.sub_zero,
      List.take_of_length_le (show p.funcs.toList.length ≤ p.funcs.size by simp)] at hjoin
    exact hjoin.symm

end IxCC.Lir
