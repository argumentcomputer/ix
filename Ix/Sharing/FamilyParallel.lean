module

public import Ix.Sharing.Family
public import Ix.Sharing.ParallelTable
public import Ix.Sharing.ParallelChoices
public import Ix.Sharing.Exact.KnapsackFast
import all Ix.Sharing.Exact.KnapsackFast
import all Ix.Sharing.Family
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Ix.Sharing.Family.Parallel

open Ix.Sharing.Exact

def merge (left right : CTable) : CTable :=
  ParallelTable.merge entryLt left right

theorem better_eq (entry : Entry) (previous : Option Entry) :
    ParallelTable.better entryLt entry previous = betterEntry entry previous := by
  cases previous with
  | none => rfl
  | some previous => cases previous; rfl

theorem add_eq (rows : CTable) (entry : Entry) :
    rows.add entry = ParallelTable.add entryLt (fun e : Entry => e.2.size) rows entry := by
  unfold ParallelTable.add
  simp only [better_eq]
  rfl

theorem merge_add (left right : CTable) (entry : Entry) :
    merge left (right.add entry) = (merge left right).add entry := by
  unfold merge
  rw [add_eq, add_eq]
  exact ParallelTable.merge_add entryLt (fun e : Entry => e.2.size)
    (fun _ _ _ => entryLt_trans) (fun _ _ => entryLt_total) left right entry

@[simp] theorem merge_empty (rows : CTable) : merge rows #[] = rows :=
  ParallelTable.merge_empty_right entryLt rows

def visit (cost : Cost) (rows : CTable) (set : Array Nat) : CTable :=
  rows.add (cost set, set)

theorem merge_fold (cost : Cost) (left right : CTable) (remaining chosen : List Nat) :
    merge left (foldChoices (visit cost) remaining chosen right) =
      foldChoices (visit cost) remaining chosen (merge left right) := by
  induction remaining generalizing chosen right with
  | nil => exact merge_add left right _
  | cons member rest ih =>
    simp only [foldChoices]
    rw [ih, ih]

theorem merge_foldRev (cost : Cost) (left right : CTable) (remaining chosen : List Nat) :
    merge left (foldChoicesRev (visit cost) remaining chosen right) =
      foldChoicesRev (visit cost) remaining chosen (merge left right) := by
  induction remaining generalizing chosen right with
  | nil => exact merge_add left right _
  | cons member rest ih =>
    simp only [foldChoicesRev]
    rw [ih, ih]

/-- Each branch uses the bounded subset fold and retains only one
winning row per count. The prefix depth is capped at three before task creation. -/
def exactTable (depth : Nat) (cost : Cost) (members : List Nat) : CTable :=
  if decide (members.Pairwise (· ≤ ·)) then
    ParallelChoices.run depth members [] #[] merge (foldChoicesRev (visit cost))
  else
    ParallelChoices.run depth members [] #[] merge (foldChoices (visit cost))

theorem exactTable_eq (depth : Nat) (cost : Cost) (members : List Nat) :
    exactTable depth cost members = foldChoices (visit cost) members [] #[] := by
  unfold exactTable
  split
  · rename_i h
    have hrun : ParallelChoices.run depth members [] #[] merge (foldChoicesRev (visit cost)) =
        foldChoicesRev (visit cost) members [] #[] := by
      apply ParallelChoices.run_eq
      · intro member rest chosen acc
        rfl
      · intro remaining chosen acc
        rw [merge_foldRev, merge_empty]
    rw [hrun]
    exact foldChoicesRev_eq (visit cost) members [] #[] (by simpa using of_decide_eq_true h)
  · apply ParallelChoices.run_eq
    · intro member rest chosen acc
      rfl
    · intro remaining chosen acc
      rw [merge_fold, merge_empty]

/-- Ordered insertion into an ascending list. -/
def insSorted (m : Nat) : List Nat → List Nat
  | [] => [m]
  | x :: xs => if m ≤ x then m :: x :: xs else x :: insSorted m xs

theorem insSorted_perm (m : Nat) (xs : List Nat) : (insSorted m xs).Perm (m :: xs) := by
  induction xs with
  | nil => simp [insSorted]
  | cons x xs ih =>
    unfold insSorted
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons x ih).trans (List.Perm.swap m x xs)

theorem insSorted_pairwise (m : Nat) (xs : List Nat) (h : xs.Pairwise (· ≤ ·)) :
    (insSorted m xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insSorted]
  | cons x xs ih =>
    unfold insSorted
    split
    · rename_i hmx
      exact List.pairwise_cons.mpr ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hmx
        · exact Nat.le_trans hmx (List.rel_of_pairwise_cons h hy), h⟩
    · rename_i hmx
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih h.of_cons⟩
      have hy' := (insSorted_perm m xs).mem_iff.mp hy
      rcases List.mem_cons.mp hy' with rfl | hy'
      · omega
      · exact List.rel_of_pairwise_cons h hy'

theorem sorted_cons_toList (m : Nat) (chosen : List Nat) :
    (sorted (m :: chosen)).toList = insSorted m (sorted chosen).toList := by
  have h1 := sorted_pairwise_le (m :: chosen)
  have h2 := insSorted_pairwise m (sorted chosen).toList (sorted_pairwise_le chosen)
  have hp1 : (sorted (m :: chosen)).toList.Perm (m :: chosen) := by
    simpa [sorted] using List.mergeSort_perm (m :: chosen) (fun a b => decide (a ≤ b))
  have hp2 : (insSorted m (sorted chosen).toList).Perm (m :: chosen) :=
    (insSorted_perm m _).trans
      (List.Perm.cons m (by simpa [sorted] using List.mergeSort_perm chosen (fun a b => decide (a ≤ b))))
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => Nat.le_antisymm h1 h2) h1 h2 (hp1.trans hp2.symm)

theorem compareLex_insSorted (xs : List Nat) (hxs : xs.Pairwise (· ≤ ·)) (m₁ m₂ : Nat) :
    List.compareLex compareDesc (insSorted m₁ xs) (insSorted m₂ xs) = compare m₂ m₁ := by
  induction xs generalizing m₁ m₂ with
  | nil =>
    simp [insSorted, List.compareLex_cons_cons, List.compareLex_nil_nil, compareDesc_eq]
  | cons x xs ih =>
    unfold insSorted
    by_cases h1 : m₁ ≤ x <;> by_cases h2 : m₂ ≤ x
    · simp only [h1, h2, ite_true, List.compareLex_cons_cons, compareDesc_eq]
      rcases Nat.lt_trichotomy m₂ m₁ with hlt | heq | hgt
      · simp [Nat.compare_eq_lt.mpr hlt]
      · subst heq
        simp [Std.ReflCmp.compare_self (cmp := List.compareLex compareDesc)]
      · simp [Nat.compare_eq_gt.mpr hgt]
    · simp only [h1, h2, ite_true, ite_false, List.compareLex_cons_cons, compareDesc_eq]
      by_cases h1x : m₁ = x
      · subst h1x
        simp only [Nat.compare_eq_eq.mpr rfl, Ordering.eq_then]
        have hins : m₁ :: xs = insSorted m₁ xs := by
          cases xs with
          | nil => rfl
          | cons y ys =>
            have hxy : m₁ ≤ y := List.rel_of_pairwise_cons hxs List.mem_cons_self
            simp [insSorted, hxy]
        rw [hins, ih hxs.of_cons m₁ m₂]
      · have h1lt : m₁ < x := by omega
        have h2gt : m₁ < m₂ := by omega
        simp [Nat.compare_eq_gt.mpr h1lt, Nat.compare_eq_gt.mpr h2gt]
    · simp only [h1, h2, ite_true, ite_false, List.compareLex_cons_cons, compareDesc_eq]
      by_cases h2x : m₂ = x
      · subst h2x
        simp only [Nat.compare_eq_eq.mpr rfl, Ordering.eq_then]
        have hins : m₂ :: xs = insSorted m₂ xs := by
          cases xs with
          | nil => rfl
          | cons y ys =>
            have hxy : m₂ ≤ y := List.rel_of_pairwise_cons hxs List.mem_cons_self
            simp [insSorted, hxy]
        rw [hins, ih hxs.of_cons m₁ m₂]
      · have h2lt : m₂ < x := by omega
        have h1gt : m₂ < m₁ := by omega
        simp [Nat.compare_eq_lt.mpr h2lt, Nat.compare_eq_lt.mpr h1gt]
    · simp only [h1, h2, ite_false, List.compareLex_cons_cons, compareDesc_eq,
        Nat.compare_eq_eq.mpr rfl, Ordering.eq_then]
      exact ih hxs.of_cons m₁ m₂

/-- Comparing two single-member extensions of the same `chosen` set by `setPrec`
reduces directly to comparing the added member IDs (larger ID wins ties),
eliminating sorting during greedy selection. -/
theorem setPrec_sorted_cons (chosen : List Nat) (m₁ m₂ : Nat) :
    setPrec (sorted (m₁ :: chosen)) (sorted (m₂ :: chosen)) = decide (m₁ > m₂) := by
  unfold setPrec
  rw [Array.compareLex_eq_compareLex_toList, sorted_cons_toList, sorted_cons_toList,
    compareLex_insSorted (sorted chosen).toList (sorted_pairwise_le chosen) m₁ m₂]
  rcases Nat.lt_trichotomy m₂ m₁ with hlt | heq | hgt
  · simp [Nat.compare_eq_lt.mpr hlt, hlt]
    decide
  · subst heq
    simp
    decide
  · simp [Nat.compare_eq_gt.mpr hgt, Nat.not_lt.mpr (Nat.le_of_lt hgt)]
    decide

@[inline] def pickBetter (a b : Nat × _root_.Int) : Nat × _root_.Int :=
  if b.2 < a.2 || (b.2 == a.2 && b.1 > a.1) then b else a

theorem pickBetter_assoc (a b c : Nat × _root_.Int) :
    pickBetter (pickBetter a b) c = pickBetter a (pickBetter b c) := by
  unfold pickBetter
  by_cases hba : (b.2 < a.2 || (b.2 == a.2 && b.1 > a.1)) = true <;>
  by_cases hcb : (c.2 < b.2 || (c.2 == b.2 && c.1 > b.1)) = true
  · have hca : (c.2 < a.2 || (c.2 == a.2 && c.1 > a.1)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at *
      omega
    simp [hba, hcb, hca]
  · simp [hba, hcb]
  · simp [hba, hcb]
  · have hca : (c.2 < a.2 || (c.2 == a.2 && c.1 > a.1)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hca'
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hba hcb hca'
      omega
    simp [hba, hcb, hca]

def pickTailCost (eval : Nat → _root_.Int) : Nat × _root_.Int → List Nat → Nat × _root_.Int
  | best, [] => best
  | best, m :: rest => pickTailCost eval (pickBetter best (m, eval m)) rest

theorem pickTailCost_eq_foldl (eval : Nat → _root_.Int) (best : Nat × _root_.Int) (rest : List Nat) :
    pickTailCost eval best rest = rest.foldl (fun acc m => pickBetter acc (m, eval m)) best := by
  induction rest generalizing best with
  | nil => rfl
  | cons m rest ih =>
    unfold pickTailCost
    simpa only [List.foldl_cons] using ih (pickBetter best (m, eval m))

theorem pickTailCost_eq_pickTail (cost : Cost) (chosen : List Nat) (eval : Nat → _root_.Int)
    (best : Nat × _root_.Int) (rest : List Nat)
    (hbest : best.2 = cost (sorted (best.1 :: chosen)))
    (hrest : ∀ x ∈ rest, eval x = cost (sorted (x :: chosen))) :
    (pickTailCost eval best rest).1 =
      (pickTail cost chosen (best.1, score cost chosen best.1) rest).1 := by
  induction rest generalizing best with
  | nil => rfl
  | cons m rest ih =>
    unfold pickTailCost pickTail
    dsimp only
    have hm : eval m = cost (sorted (m :: chosen)) := hrest m List.mem_cons_self
    have hrest' : ∀ x ∈ rest, eval x = cost (sorted (x :: chosen)) :=
      fun x hx => hrest x (List.mem_cons_of_mem _ hx)
    have hcmp : (eval m < best.2 || (eval m == best.2 && m > best.1)) =
        betterEntry (score cost chosen m) (some (score cost chosen best.1)) := by
      rw [betterEntry_some]
      unfold entryLt score
      dsimp only
      rw [hm, hbest, setPrec_sorted_cons]
    unfold pickBetter
    dsimp only
    rw [hcmp]
    split
    · exact ih (m, eval m) hm hrest'
    · exact ih best hbest hrest'

def pickCostSeq (eval : Nat → _root_.Int) (m : Nat) (rest : List Nat) : Nat :=
  (pickTailCost eval (m, eval m) rest).1

def splitChunksAux {α : Type} (chunkSize : Nat) : Nat → List α → List (List α)
  | 0, [] => []
  | 0, xs => [xs]
  | _ + 1, [] => []
  | fuel + 1, xs =>
    let head := xs.take chunkSize
    let tail := xs.drop chunkSize
    if tail.isEmpty then [xs]
    else head :: splitChunksAux chunkSize fuel tail

theorem splitChunksAux_flatten {α : Type} (chunkSize fuel : Nat) (xs : List α) :
    (splitChunksAux chunkSize fuel xs).flatten = xs := by
  induction fuel generalizing xs with
  | zero => cases xs <;> simp [splitChunksAux]
  | succ fuel ih =>
    cases xs with
    | nil => simp [splitChunksAux]
    | cons x xs' =>
      unfold splitChunksAux
      dsimp only
      split
      · simp
      · simp only [List.flatten_cons, ih, List.take_append_drop]

theorem splitChunksAux_nonempty {α : Type} {chunkSize : Nat} (hcs : 0 < chunkSize)
    (fuel : Nat) (xs : List α) :
    ∀ c ∈ splitChunksAux chunkSize fuel xs, c ≠ [] := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [splitChunksAux]
    | cons x xs' => simp [splitChunksAux]
  | succ fuel ih =>
    cases xs with
    | nil => simp [splitChunksAux]
    | cons x xs' =>
      unfold splitChunksAux
      dsimp only
      split
      · simp
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · cases chunkSize with
          | zero => omega
          | succ n => simp
        · exact ih (List.drop chunkSize (x :: xs')) c hc

def pickChunk? (eval : Nat → _root_.Int) : List Nat → Option (Nat × _root_.Int)
  | [] => none
  | m :: rest => some (pickTailCost eval (m, eval m) rest)

def pickBetterOpt : Option (Nat × _root_.Int) → Option (Nat × _root_.Int) → Option (Nat × _root_.Int)
  | a, none => a
  | none, some b => some b
  | some a, some b => some (pickBetter a b)

theorem pickBetterOpt_foldl_eq (eval : Nat → _root_.Int) (init : Nat × _root_.Int) (xs : List Nat) :
    pickBetterOpt (some init) (pickChunk? eval xs) =
      some (xs.foldl (fun acc x => pickBetter acc (x, eval x)) init) := by
  cases xs with
  | nil => rfl
  | cons m rest =>
    dsimp only [pickChunk?, pickBetterOpt]
    rw [pickTailCost_eq_foldl]
    simp only [List.foldl_cons, Option.some.injEq]
    have hshift : ∀ (l : List Nat) (a b : Nat × _root_.Int),
        pickBetter a (l.foldl (fun acc x => pickBetter acc (x, eval x)) b) =
          l.foldl (fun acc x => pickBetter acc (x, eval x)) (pickBetter a b) := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons x l ihl =>
        intro a b
        simp only [List.foldl_cons]
        rw [ihl a (pickBetter b (x, eval x)), pickBetter_assoc]
    exact hshift rest init (m, eval m)

theorem pickChunks_foldl_eq (eval : Nat → _root_.Int) (chunks : List (List Nat))
    (acc : Option (Nat × _root_.Int)) :
    (chunks.map (pickChunk? eval)).foldl pickBetterOpt acc =
      match acc with
      | none => pickChunk? eval chunks.flatten
      | some init => some (chunks.flatten.foldl (fun a x => pickBetter a (x, eval x)) init) := by
  induction chunks generalizing acc with
  | nil =>
    cases acc <;> rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons, List.flatten_cons]
    cases acc with
    | none =>
      cases c with
      | nil =>
        simpa [pickChunk?, pickBetterOpt] using ih none
      | cons m rest =>
        simp only [pickChunk?, pickBetterOpt, List.cons_append]
        rw [ih (some (pickTailCost eval (m, eval m) rest))]
        simp only [pickTailCost_eq_foldl, List.foldl_append]
    | some init =>
      rw [pickBetterOpt_foldl_eq, ih]
      simp only [List.foldl_append]

/-- Evaluate candidate extensions of a greedy step in up to eight parallel tasks,
preserving exact leftmost-tie selection order. -/
def pickCostPar (eval : Nat → _root_.Int) (m : Nat) (rest : List Nat) : Nat :=
  let n := rest.length + 1
  if n < 16 then
    pickCostSeq eval m rest
  else
    let chunkSize := (n + 7) / 8
    let chunks := (splitChunksAux chunkSize 7 (m :: rest)).toArray
    let pending := chunks.map fun chunk => Task.spawn fun _ => pickChunk? eval chunk
    let results := pending.map Task.get
    match results.foldl pickBetterOpt none with
    | some (best, _) => best
    | none => m

theorem pickCostPar_eq_seq (eval : Nat → _root_.Int) (m : Nat) (rest : List Nat) :
    pickCostPar eval m rest = pickCostSeq eval m rest := by
  unfold pickCostPar
  dsimp only
  split
  · rfl
  · have htasks :
        ((splitChunksAux ((rest.length + 1 + 7) / 8) 7 (m :: rest)).toArray.map
          fun chunk => Task.spawn fun _ => pickChunk? eval chunk).map Task.get =
        (splitChunksAux ((rest.length + 1 + 7) / 8) 7 (m :: rest)).toArray.map (pickChunk? eval) := by
      simp only [Array.map_map, Function.comp_def]
      rfl
    rw [htasks, ← Array.foldl_toList, Array.toList_map, List.toList_toArray,
      pickChunks_foldl_eq, splitChunksAux_flatten]
    rfl

def greedyOrderWithAux {β : Type} (parallel : Bool)
    (mkBase : List Nat → β) (evalCand : List Nat → β → Nat → _root_.Int) :
    Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, chosen, m :: rest =>
    let base := mkBase chosen
    let eval := evalCand chosen base
    let next := if parallel then pickCostPar eval m rest else pickCostSeq eval m rest
    next :: greedyOrderWithAux parallel mkBase evalCand fuel (next :: chosen) ((m :: rest).erase next)

theorem pickCostSeq_mem (eval : Nat → _root_.Int) (m : Nat) (rest : List Nat) :
    pickCostSeq eval m rest = m ∨ pickCostSeq eval m rest ∈ rest := by
  unfold pickCostSeq
  suffices ∀ (best : Nat × _root_.Int) (l : List Nat),
      (pickTailCost eval best l).1 = best.1 ∨ (pickTailCost eval best l).1 ∈ l from
    this (m, eval m) rest
  intro best l
  induction l generalizing best with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    unfold pickTailCost pickBetter
    dsimp only
    split
    · rcases ih (x, eval x) with h | h
      · exact Or.inr (by rw [h]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases ih best with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem greedyOrderWithAux_eq {β : Type} (parallel : Bool) (members : List Nat) (cost : Cost)
    (mkBase : List Nat → β) (evalCand : List Nat → β → Nat → _root_.Int)
    (heval : ∀ chosen, (∀ x ∈ chosen, x ∈ members) → chosen.Nodup →
      ∀ m ∈ members, m ∉ chosen → evalCand chosen (mkBase chosen) m = cost (sorted (m :: chosen)))
    (fuel : Nat) (chosen pool : List Nat)
    (hch : ∀ x ∈ chosen, x ∈ members) (hnd : chosen.Nodup)
    (hpool : ∀ x ∈ pool, x ∈ members) (hpool_nd : pool.Nodup) (hdisj : ∀ x ∈ pool, x ∉ chosen) :
    greedyOrderWithAux parallel mkBase evalCand fuel chosen pool = greedyOrderAux cost fuel chosen pool := by
  induction fuel generalizing chosen pool with
  | zero => rfl
  | succ fuel ih =>
    cases pool with
    | nil => rfl
    | cons m rest =>
      unfold greedyOrderWithAux greedyOrderAux
      dsimp only
      have hpar : (if parallel then pickCostPar (evalCand chosen (mkBase chosen)) m rest
          else pickCostSeq (evalCand chosen (mkBase chosen)) m rest) =
          pickCostSeq (evalCand chosen (mkBase chosen)) m rest := by
        cases parallel
        · rfl
        · exact pickCostPar_eq_seq _ _ _
      rw [hpar]
      have hm_mem : m ∈ members := hpool m List.mem_cons_self
      have hm_nch : m ∉ chosen := hdisj m List.mem_cons_self
      have hpick : pickCostSeq (evalCand chosen (mkBase chosen)) m rest = pick cost chosen m rest := by
        unfold pickCostSeq pick
        exact pickTailCost_eq_pickTail cost chosen (evalCand chosen (mkBase chosen))
          (m, evalCand chosen (mkBase chosen) m) rest
          (heval chosen hch hnd m hm_mem hm_nch)
          (fun x hx => heval chosen hch hnd x
            (hpool x (List.mem_cons_of_mem _ hx)) (hdisj x (List.mem_cons_of_mem _ hx)))
      rw [hpick]
      have hnext_pool : pick cost chosen m rest ∈ m :: rest := by
        rw [← hpick]
        rcases pickCostSeq_mem (evalCand chosen (mkBase chosen)) m rest with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h
      have hnext_mem : pick cost chosen m rest ∈ members := hpool _ hnext_pool
      have hnext_nch : pick cost chosen m rest ∉ chosen := hdisj _ hnext_pool
      have hch' : ∀ x ∈ pick cost chosen m rest :: chosen, x ∈ members := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hnext_mem
        · exact hch x hx
      have hnd' : (pick cost chosen m rest :: chosen).Nodup := List.nodup_cons.mpr ⟨hnext_nch, hnd⟩
      have hpool' : ∀ x ∈ (m :: rest).erase (pick cost chosen m rest), x ∈ members :=
        fun x hx => hpool x (List.mem_of_mem_erase hx)
      have hpool_nd' : ((m :: rest).erase (pick cost chosen m rest)).Nodup :=
        hpool_nd.erase _
      have hdisj' : ∀ x ∈ (m :: rest).erase (pick cost chosen m rest),
          x ∉ pick cost chosen m rest :: chosen := by
        intro x hx hxc
        rcases List.mem_cons.mp hxc with rfl | hxc
        · exact (List.Nodup.mem_erase_iff hpool_nd).mp hx |>.1 rfl
        · exact hdisj x (List.mem_of_mem_erase hx) hxc
      rw [ih (pick cost chosen m rest :: chosen) ((m :: rest).erase (pick cost chosen m rest))
        hch' hnd' hpool' hpool_nd' hdisj']

theorem greedyOrderWithAux_eq_any (parallel : Bool) (cost : Cost)
    (fuel : Nat) (chosen pool : List Nat) :
    greedyOrderWithAux parallel (fun _ => ()) (fun ch _ m => cost (sorted (m :: ch))) fuel chosen pool =
      greedyOrderAux cost fuel chosen pool := by
  induction fuel generalizing chosen pool with
  | zero => rfl
  | succ fuel ih =>
    cases pool with
    | nil => rfl
    | cons m rest =>
      unfold greedyOrderWithAux greedyOrderAux
      dsimp only
      have hpar : (if parallel then pickCostPar (fun x => cost (sorted (x :: chosen))) m rest
          else pickCostSeq (fun x => cost (sorted (x :: chosen))) m rest) =
          pickCostSeq (fun x => cost (sorted (x :: chosen))) m rest := by
        cases parallel
        · rfl
        · exact pickCostPar_eq_seq _ _ _
      rw [hpar]
      have hpick : pickCostSeq (fun x => cost (sorted (x :: chosen))) m rest =
          pick cost chosen m rest := by
        unfold pickCostSeq pick
        exact pickTailCost_eq_pickTail cost chosen _ _ rest rfl (fun _ _ => rfl)
      rw [hpick, ih]

theorem sorted_perm_eq {xs ys : List Nat} (hp : xs.Perm ys) : sorted xs = sorted ys := by
  apply Array.toList_inj.mp
  have h1 : (sorted xs).toList.Perm xs := by
    simpa [sorted] using List.mergeSort_perm xs (fun a b => decide (a ≤ b))
  have h2 : (sorted ys).toList.Perm ys := by
    simpa [sorted] using List.mergeSort_perm ys (fun a b => decide (a ≤ b))
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => Nat.le_antisymm h1 h2)
    (sorted_pairwise_le xs) (sorted_pairwise_le ys) (h1.trans (hp.trans h2.symm))

/-- Build the `m + 1` sorted prefix sets of a greedy order incrementally in `O(m²)`. -/
def chainSetsFast (order : List Nat) : List (Array Nat) :=
  go [] order
where
  go (accSorted : List Nat) : List Nat → List (Array Nat)
    | [] => [accSorted.toArray]
    | x :: xs => accSorted.toArray :: go (insSorted x accSorted) xs

theorem chainSetsFast_go_eq (order : List Nat) :
    ∀ (pfx accSorted : List Nat), accSorted = (sorted pfx).toList →
      chainSetsFast.go accSorted order =
        (List.range (order.length + 1)).map fun k => sorted (pfx ++ order.take k) := by
  induction order with
  | nil =>
    intro pfx accSorted hacc
    simp [chainSetsFast.go, hacc]
  | cons x xs ih =>
    intro pfx accSorted hacc
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [chainSetsFast.go, List.map_cons, List.take_zero, List.append_nil, List.map_map,
      Function.comp_def]
    congr 1
    · rw [hacc, Array.toArray_toList]
    · have hnext : insSorted x accSorted = (sorted (pfx ++ [x])).toList := by
        rw [hacc, ← sorted_cons_toList x pfx]
        exact congrArg Array.toList (sorted_perm_eq (List.perm_append_singleton x pfx).symm)
      rw [ih (pfx ++ [x]) (insSorted x accSorted) hnext]
      apply List.map_congr_left
      intro k _
      simp only [List.take_succ_cons, List.append_assoc, List.singleton_append]

theorem chainSetsFast_eq (order : List Nat) :
    chainSetsFast order = (List.range (order.length + 1)).map fun k => sorted (order.take k) := by
  simpa [chainSetsFast] using chainSetsFast_go_eq order [] [] (by simp [sorted])

/-- Evaluate the `m + 1` chain entries, splitting across up to eight tasks when parallel. -/
def chainTableOfOrder (parallel : Bool) (cost : Cost) (order : List Nat) : CTable :=
  let sets := chainSetsFast order
  if parallel && order.length ≥ 16 then
    let chunkSize := (sets.length + 7) / 8
    let chunks := (splitChunksAux chunkSize 7 sets).toArray
    let pending := chunks.map fun chunk => Task.spawn fun _ => chunk.map fun s => (cost s, s)
    let results := pending.map Task.get
    results.foldl (fun tb chunk => chunk.foldl (fun acc e => acc.add e) tb) #[]
  else
    sets.foldl (visit cost) #[]

theorem chainTableOfOrder_eq (parallel : Bool) (cost : Cost) (order : List Nat) :
    chainTableOfOrder parallel cost order =
      ((List.range (order.length + 1)).map fun k => sorted (order.take k)).foldl (visit cost) #[] := by
  unfold chainTableOfOrder
  dsimp only
  rw [chainSetsFast_eq]
  generalize ((List.range (order.length + 1)).map fun k => sorted (order.take k)) = sets
  split
  · have htasks :
        ((splitChunksAux ((sets.length + 7) / 8) 7 sets).toArray.map
          fun chunk => Task.spawn fun _ => chunk.map fun s => (cost s, s)).map Task.get =
        (splitChunksAux ((sets.length + 7) / 8) 7 sets).toArray.map
          fun chunk => chunk.map fun s => (cost s, s) := by
      simp only [Array.map_map, Function.comp_def]
      rfl
    rw [htasks, ← Array.foldl_toList, Array.toList_map, List.toList_toArray]
    have hfold : ∀ (chunks : List (List (Array Nat))) (tb : CTable),
        (chunks.map fun chunk => chunk.map fun s => (cost s, s)).foldl
            (fun tb chunk => chunk.foldl (fun acc e => acc.add e) tb) tb =
          chunks.flatten.foldl (visit cost) tb := by
      intro chunks
      induction chunks with
      | nil => intro tb; rfl
      | cons c cs ih =>
        intro tb
        simp only [List.map_cons, List.foldl_cons, List.flatten_cons, List.foldl_append, ih]
        congr 1
        rw [List.foldl_map]
        rfl
    rw [hfold, splitChunksAux_flatten]
  · rfl

theorem pick_mem (cost : Cost) (chosen : List Nat) (m : Nat) (rest : List Nat) :
    pick cost chosen m rest ∈ m :: rest := by
  unfold pick
  suffices ∀ (best : Nat × Entry) (l : List Nat),
      (pickTail cost chosen best l).1 = best.1 ∨ (pickTail cost chosen best l).1 ∈ l by
    rcases this (m, score cost chosen m) rest with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h
  intro best l
  induction l generalizing best with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    unfold pickTail
    dsimp only
    split
    · rcases ih (x, score cost chosen x) with h | h
      · exact Or.inr (by rw [h]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases ih best with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem greedyOrderAux_length (cost : Cost) (fuel : Nat) :
    ∀ (chosen pool : List Nat), pool.length = fuel →
      (greedyOrderAux cost fuel chosen pool).length = fuel := by
  induction fuel with
  | zero =>
    intro chosen pool _
    rfl
  | succ fuel ih =>
    intro chosen pool hlen
    cases pool with
    | nil => simp at hlen
    | cons m rest =>
      unfold greedyOrderAux
      simp only [List.length_cons]
      have hmem := pick_mem cost chosen m rest
      have helen : ((m :: rest).erase (pick cost chosen m rest)).length = fuel := by
        rw [List.length_erase_of_mem hmem, hlen]
        omega
      rw [ih _ _ helen]

/-- Greedy table using a per-step precomputed base `mkBase` and candidate evaluator `evalCand`
(proved equal to `cost (sorted (m :: chosen))` on distinct subsets of `members`), parallelized
across up to eight tasks when `parallel = true`. Taking `mkBase : List Nat → β` separately guarantees
Lean evaluates `mkBase chosen` once per greedy step instead of re-running it per candidate. -/
def greedyTableWith {β : Type} (parallel : Bool) (cost : Cost)
    (mkBase : List Nat → β) (evalCand : List Nat → β → Nat → _root_.Int)
    (members : List Nat) : CTable :=
  let order := greedyOrderWithAux parallel mkBase evalCand members.length [] members
  chainTableOfOrder parallel cost order

theorem greedyTableWith_eq {β : Type} (parallel : Bool) (cfg : Config) (cost : Cost)
    (mkBase : List Nat → β) (evalCand : List Nat → β → Nat → _root_.Int) (members : List Nat)
    (hgreedy : ¬ members.length ≤ cfg.exactLimit) (hnd : members.Nodup)
    (heval : ∀ chosen, (∀ x ∈ chosen, x ∈ members) → chosen.Nodup →
      ∀ m ∈ members, m ∉ chosen → evalCand chosen (mkBase chosen) m = cost (sorted (m :: chosen))) :
    greedyTableWith parallel cost mkBase evalCand members = Family.table cfg cost members := by
  unfold greedyTableWith
  dsimp only
  rw [greedyOrderWithAux_eq parallel members cost mkBase evalCand heval members.length [] members
      (fun _ h => nomatch h) List.nodup_nil (fun _ h => h) hnd (fun _ _ h => nomatch h),
    chainTableOfOrder_eq, greedyOrderAux_length cost members.length [] members rfl]
  simp only [Family.table, foldFamily, hgreedy, ite_false, chain, greedyOrder]
  rfl

/-- Parallel greedy table for an arbitrary `cost` function (no `Nodup` assumption). -/
def greedyTablePar (parallel : Bool) (cost : Cost) (members : List Nat) : CTable :=
  let order := greedyOrderWithAux parallel (fun _ => ()) (fun ch _ m => cost (sorted (m :: ch)))
    members.length [] members
  chainTableOfOrder parallel cost order

theorem greedyTablePar_eq (parallel : Bool) (cfg : Config) (cost : Cost) (members : List Nat)
    (hgreedy : ¬ members.length ≤ cfg.exactLimit) :
    greedyTablePar parallel cost members = Family.table cfg cost members := by
  unfold greedyTablePar
  dsimp only
  rw [greedyOrderWithAux_eq_any parallel cost members.length [] members, chainTableOfOrder_eq,
    greedyOrderAux_length cost members.length [] members rfl]
  simp only [Family.table, foldFamily, hgreedy, ite_false, chain, greedyOrder]
  rfl

/-- Whether a greedy family's local node evaluations justify spawning parallel tasks
that capture the position table. -/
def areaParallelGreedy (cfg : Config) (positions area members : Nat) : Bool :=
  if cfg.exactLimit < members then
    decide (8 * positions ≤ area * (members * (members + 1) / 2))
  else false

/-- Large exact families within the production K16 range use the
parallel evaluator; smaller exact families use the sort-free leaf fold when
members are ascending; greedy families use the sort-free parallel selector. -/
def tableWithDepth (depth : Nat) (cfg : Config) (cost : Cost) (members : List Nat) : CTable :=
  if 12 ≤ members.length ∧ members.length ≤ 16 ∧ members.length ≤ cfg.exactLimit then
    exactTable depth cost members
  else if members.length ≤ cfg.exactLimit then
    foldChoicesFast (visit cost) members [] #[]
  else greedyTablePar true cost members

/-- Complete table equality, including lengths, empty cells and ties. Member
lists may contain duplicates; no sortedness or cost-oracle premise is added. -/
theorem tableWithDepth_eq (depth : Nat) (cfg : Config) (cost : Cost) (members : List Nat) :
    tableWithDepth depth cfg cost members = Family.table cfg cost members := by
  unfold tableWithDepth
  split
  · rename_i selected
    rw [exactTable_eq]
    simp only [Family.table, foldFamily, selected.2.2, ite_true]
    rfl
  · split
    · rename_i exact
      rw [foldChoicesFast_eq]
      simp only [Family.table, foldFamily, exact, ite_true]
      rfl
    · rename_i notExact
      exact greedyTablePar_eq true cfg cost members notExact

def table (cfg : Config) (cost : Cost) (members : List Nat) : CTable :=
  tableWithDepth 3 cfg cost members

theorem table_eq (cfg : Config) (cost : Cost) (members : List Nat) :
    table cfg cost members = Family.table cfg cost members :=
  tableWithDepth_eq 3 cfg cost members

/-- A genuinely sequential family fold. Calling `tableWithDepth 0` would
still spawn a task and mark every array captured by `cost` as multithreaded. -/
def tableSequential (cfg : Config) (cost : Cost) (members : List Nat) : CTable :=
  foldFamily cfg cost members (visit cost) #[]

theorem tableSequential_eq (cfg : Config) (cost : Cost) (members : List Nat) :
    tableSequential cfg cost members = Family.table cfg cost members := rfl

/-- A subset task captures the full position table. Lean marks that table as
multithreaded, so clearing it afterwards copies all `positions` cells. Admit
this copy only when it fits within one of the eight branches' local node
evaluations. The bounded member check precedes exponentiation, including for
offline configurations with a larger exact limit. -/
def areaParallel (cfg : Config) (positions area members : Nat) : Bool :=
  if 12 ≤ members ∧ members ≤ 16 ∧ members ≤ cfg.exactLimit then
    decide (8 * positions ≤ area * 2 ^ members)
  else false

/-- Across admitted components, position-table copying is bounded by their
local subset evaluations, rather than by DAG size times component count. -/
theorem areaParallel_copy_bound (cfg : Config) (positions area members : Nat)
    (h : areaParallel cfg positions area members = true) :
    8 * positions ≤ area * 2 ^ members := by
  unfold areaParallel at h
  split at h
  · exact of_decide_eq_true h
  · cases h

/-- Preserve position-buffer reuse when the area is small relative to the
whole DAG; the family and every winning row are independent of this choice. -/
def tableForArea (cfg : Config) (positions area : Nat) (cost : Cost)
    (members : List Nat) : CTable :=
  if areaParallel cfg positions area members.length ||
      areaParallelGreedy cfg positions area members.length then
    table cfg cost members
  else if members.length ≤ cfg.exactLimit then
    tableSequential cfg cost members
  else greedyTablePar false cost members

theorem tableForArea_eq (cfg : Config) (positions area : Nat) (cost : Cost)
    (members : List Nat) :
    tableForArea cfg positions area cost members = Family.table cfg cost members := by
  unfold tableForArea
  split
  · exact table_eq cfg cost members
  · split
    · exact tableSequential_eq cfg cost members
    · rename_i notExact
      exact greedyTablePar_eq false cfg cost members notExact

@[csimp] theorem table_eq_function : @Family.table = @table := by
  funext cfg cost members
  exact (table_eq cfg cost members).symm

end Ix.Sharing.Family.Parallel
