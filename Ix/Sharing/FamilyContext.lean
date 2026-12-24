module

public import Ix.Sharing.FamilyNormalizeArea
public import Ix.Sharing.FamilyParallel
public import Ix.Sharing.Exact.BatchUpWalk
import all Ix.Sharing.Family
import all Ix.Sharing.FamilyParallel
import all Ix.Sharing.FamilyCached
import all Ix.Sharing.FamilyNormalize
import all Ix.Sharing.FamilyNormalizeSpec
import all Ix.Sharing.FamilyNormalizeArea
import all Ix.Sharing.Exact.UniformSearch
import all Ix.Sharing.Exact.UniformSearchLocal
import all Ix.Sharing.Exact.AreaSearch
import all Ix.Sharing.Exact.AreaTruncRows
import all Ix.Sharing.Exact.AreaCostEq
import all Ix.Sharing.Exact.AreaBlockEq
import all Ix.Sharing.Exact.AreaSearchEq
import all Ix.Sharing.Exact.Reexpand
import all Ix.Sharing.Exact.Search
import all Ix.Sharing.Exact.EvalUpFast
import all Ix.Sharing.Exact.TieredFast
import all Ix.Sharing.Exact.BatchUpWalk
import Std.Data.HashMap.Lemmas
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The fixed component family needs an ancestor count and a constant cost,
but its usual area evaluator does not need the sorted ancestor closure or the
reclassification tables. Keep the closure walk unsorted, and construct the full
context at most once if an opacity check requests it. Preparation checks and
state/work refusals retain the original result and ordering. -/

namespace Ix.Sharing.Family.LightContext

open Ix.Sharing.Exact
open Ix.Sharing.Exact.AreaProof (lightCx)

/-- These tables support reclassification, which the fixed family does not run. -/
def eraseUnused (context : SCtx) : SCtx :=
  { context with memberIdx := {}, areaIdx := {}, inEdges := #[], rootOcc := #[] }

theorem localSearchOK_erase (context : SCtx) :
    localSearchOK (eraseUnused context) = localSearchOK context := by
  unfold localSearchOK eraseUnused
  rfl

theorem phiA_erase (context : SCtx) (positions : Array Nat) (base : TBase) (aux : AAux)
    (fallback : Unit → SCtx × Array Nat) (avail : Nat → Bool) (stored : Array Nat) :
    phiA (eraseUnused context) positions base aux fallback avail stored =
      phiA context positions base aux fallback avail stored := by
  unfold phiA memberFlags eraseUnused
  rfl

def context (stage : UStage) (members area : Array Nat) : SCtx :=
  { up := stage.up, facts := stage.f, cand := stage.cand, bounds0 := stage.b0,
    vis0 := stage.vis0, members, memberIdx := {}, area, areaIdx := {}, inEdges := #[],
    rootOcc := #[], slack := stage.slack, theta := stage.theta, baseEv := stage.baseEv,
    widthCs := stage.widthCs, allTrue := stage.allTrue, closure := #[], rootsC := #[],
    storedInC := #[], allUnc := stage.unc }

theorem context_eq (ex : Expanded) (stage : UStage) (members : Array Nat) :
    context stage members (componentArea stage.up stage.f members) =
      eraseUnused (lightCx (componentContext ex stage members)) := by
  unfold context eraseUnused lightCx componentContext mkSCtx
  rfl

/-- The full context is constructed only when the memoizing thunk is forced. -/
@[noinline] def fullContext (ex : Expanded) (stage : UStage) (members : Array Nat) : SCtx × Array Nat :=
  let full := componentContext ex stage members
  (full, setPositions (Array.replicate ex.dag.size 0) full.closure)

@[noinline] def forceContext (cached : Thunk (SCtx × Array Nat)) (_ : Unit) : SCtx × Array Nat :=
  cached.get

def trace (cfg : Config) (width index : Nat) (members : Array Nat) (areaSize closureSize : Nat)
    (eval : (Nat → Bool) → Array Nat → Nat × Nat) : ComponentTrace :=
  let baseline := (eval (fun _ => false) #[]).1
  let cost : Cost := fun selected => ((eval selected.contains selected).1 : _root_.Int) - baseline
  let size := members.size
  let exact := size ≤ cfg.exactLimit
  { width, index, exact, members, areaSize, closureSize, rows := table cfg cost members.toList,
    evaluations := if exact then 2 ^ size else size * (size + 1) / 2 + size + 1 }

def traceParallel (cfg : Config) (width index : Nat) (members : Array Nat) (areaSize closureSize : Nat)
    (eval : (Nat → Bool) → Array Nat → Nat × Nat) : ComponentTrace :=
  let baseline := (eval (fun _ => false) #[]).1
  let cost : Cost := fun selected => ((eval selected.contains selected).1 : _root_.Int) - baseline
  let size := members.size
  let exact := size ≤ cfg.exactLimit
  { width, index, exact, members, areaSize, closureSize,
    rows := Parallel.table cfg cost members.toList,
    evaluations := if exact then 2 ^ size else size * (size + 1) / 2 + size + 1 }

@[csimp] theorem trace_eq_parallel : @trace = @traceParallel := by
  funext cfg width index members areaSize closureSize eval
  simp only [trace, traceParallel, Parallel.table_eq]

/-- The same trace, with task selection accounting for the position buffer
captured by the area evaluator. The sequential branch never spawns a task. -/
def traceForArea (cfg : Config) (positions width index : Nat) (members : Array Nat)
    (areaSize closureSize : Nat) (eval : (Nat → Bool) → Array Nat → Nat × Nat) : ComponentTrace :=
  let baseline := (eval (fun _ => false) #[]).1
  let cost : Cost := fun selected => ((eval selected.contains selected).1 : _root_.Int) - baseline
  let size := members.size
  let exact := size ≤ cfg.exactLimit
  { width, index, exact, members, areaSize, closureSize,
    rows := Parallel.tableForArea cfg positions areaSize cost members.toList,
    evaluations := if exact then 2 ^ size else size * (size + 1) / 2 + size + 1 }

theorem traceForArea_eq (cfg : Config) (positions width index : Nat) (members : Array Nat)
    (areaSize closureSize : Nat) (eval : (Nat → Bool) → Array Nat → Nat × Nat) :
    traceForArea cfg positions width index members areaSize closureSize eval =
      trace cfg width index members areaSize closureSize eval := by
  simp only [traceForArea, trace, Parallel.tableForArea_eq]

def areaFlagsFast (k : Nat) (posA ts : @& Array Nat) : Array Bool :=
  ts.foldl (fun f t => let q := posA[t]!; if q != 0 then f.set! (q - 1) true else f)
    (Array.replicate k false)

def allGuardFast (p : @& Prep) (tb : @& TBase) (w : Nat)
    (posA C I S storedA : @& Array Nat) : Bool :=
  storedA.all (fun c => tGuardDirect p tb w posA C I S c)

def sumRdAFast (posA arr baseArr ts : @& Array Nat) : Nat :=
  ts.foldl (fun acc x => acc + rdA posA arr baseArr x) 0

/-- `phiA` computing member flags directly from `stored` in `O(|stored|)` via
`areaFlagsFast`, and running `areaFoldDirect` and `tGuardDirect` without closure
allocations. -/
@[inline] def phiASet (cx : SCtx) (posA : Array Nat) (tb : TBase) (aux : AAux)
    (fb : Unit → SCtx × Array Nat) (avail : Nat → Bool) (stored : Array Nat) : Nat × Nat :=
  let w := cx.up.w
  match areaFoldDirect cx.up.prep cx.up.opaq tb w cx.area posA (areaFlagsFast cx.area.size posA stored) with
  | (C, I, S, _) =>
    if allGuardFast cx.up.prep tb w posA C I S aux.storedA then
      let roots := sumRdAFast posA C tb.cost aux.rootsA
      let base := sumRdAFast posA I tb.inl aux.storedA
      let entries := sumRdAFast posA I tb.inl stored
      (aux.K + roots + base + entries, aux.csize + stored.size)
    else
      match fb () with
      | (cs, posC) => phiEL2 cs posA posC avail stored

private theorem phiASet_eq_of_flags (cx : SCtx) (posA : Array Nat) (tb : TBase) (aux : AAux)
    (fb : Unit → SCtx × Array Nat) (avail : Nat → Bool) (stored : Array Nat)
    (hfl : areaFlags cx.area.size posA stored = memberFlags cx posA avail) :
    phiASet cx posA tb aux fb avail stored = phiA cx posA tb aux fb avail stored := by
  have hfast : areaFlagsFast cx.area.size posA stored = areaFlags cx.area.size posA stored := rfl
  unfold phiASet allGuardFast sumRdAFast phiA tGuardDirect tGuard
  rw [hfast, hfl, ← areaFold_eq_direct]

private theorem areaFlags_size (k : Nat) (posA ts : Array Nat) :
    (areaFlags k posA ts).size = k := by
  unfold areaFlags
  rw [← Array.foldl_toList]
  suffices ∀ (l : List Nat) (f : Array Bool), f.size = k →
      (l.foldl (fun f t => let q := posA[t]!; if q != 0 then f.set! (q - 1) true else f) f).size = k by
    exact this ts.toList _ Array.size_replicate
  intro l
  induction l with
  | nil => intro f hf; exact hf
  | cons x l ih =>
    intro f hf
    simp only [List.foldl_cons]
    split <;> apply ih <;> simp [hf]

private theorem areaFlags_congr (k : Nat) (posA ts₁ ts₂ : Array Nat)
    (h : ∀ x, x ∈ ts₁.toList ↔ x ∈ ts₂.toList) :
    areaFlags k posA ts₁ = areaFlags k posA ts₂ := by
  apply Array.ext
  · rw [areaFlags_size, areaFlags_size]
  · intro i hi₁ hi₂
    rw [← getElem!_pos _ i hi₁, ← getElem!_pos _ i hi₂]
    apply Bool.eq_iff_iff.mpr
    rw [AreaProof.areaFlags_spec, AreaProof.areaFlags_spec]
    exact and_congr_right fun _ => exists_congr fun x => and_congr_left fun _ => h x

private theorem memberFlags_eq_areaFlags_filter (cx : SCtx) (posA : Array Nat) (avail : Nat → Bool) :
    memberFlags cx posA avail = areaFlags cx.area.size posA (cx.members.filter avail) := by
  unfold memberFlags areaFlags
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  suffices ∀ (l : List Nat) (fl : Array Bool),
      l.foldl (fun fl m => match posOf posA m with
        | some j => if avail m then fl.set! j true else fl
        | none => fl) fl =
      (l.filter avail).foldl (fun f t =>
        let q := posA[t]!; if q != 0 then f.set! (q - 1) true else f) fl by
    exact this cx.members.toList _
  intro l
  induction l with
  | nil => intro fl; rfl
  | cons m l ih =>
    intro fl
    simp only [List.foldl_cons, List.filter_cons]
    have hstep : (match posOf posA m with
        | some j => if avail m then fl.set! j true else fl
        | none => fl) =
        if avail m then (let q := posA[m]!; if q != 0 then fl.set! (q - 1) true else fl) else fl := by
      unfold posOf
      by_cases hq : posA[m]! = 0 <;> by_cases ha : avail m = true <;> simp [hq, ha]
    rw [hstep]
    cases avail m <;> simp only [ite_true, Bool.false_eq_true, ite_false, List.foldl_cons] <;> exact ih _

private theorem areaFlags_empty_eq_memberFlags (cx : SCtx) (posA : Array Nat) :
    areaFlags cx.area.size posA #[] = memberFlags cx posA (fun _ => false) := by
  rw [memberFlags_eq_areaFlags_filter]
  apply areaFlags_congr
  intro x
  simp

private theorem areaFlags_subset_eq_memberFlags (cx : SCtx) (posA : Array Nat)
    (selected : Array Nat) (hsub : ∀ x ∈ selected.toList, x ∈ cx.members.toList) :
    areaFlags cx.area.size posA selected = memberFlags cx posA selected.contains := by
  rw [memberFlags_eq_areaFlags_filter]
  apply areaFlags_congr
  intro x
  rw [Array.toList_filter, List.mem_filter, Array.contains_iff_mem, ← Array.mem_toList_iff]
  exact ⟨fun hx => ⟨hsub x hx, hx⟩, fun h => h.2⟩

private theorem mem_sorted {xs : List Nat} {x : Nat} (hx : x ∈ (sorted xs).toList) : x ∈ xs := by
  unfold sorted at hx
  exact (List.Perm.mem_iff (List.mergeSort_perm xs _)).mp hx

private theorem foldChoices_congr {α : Type} (members : List Nat)
    (visit₁ visit₂ : α → Array Nat → α)
    (hvisit : ∀ a (s : Array Nat), (∀ x ∈ s.toList, x ∈ members) → visit₁ a s = visit₂ a s)
    (remaining chosen : List Nat)
    (hrem : ∀ x ∈ remaining, x ∈ members) (hch : ∀ x ∈ chosen, x ∈ members) (acc : α) :
    foldChoices visit₁ remaining chosen acc = foldChoices visit₂ remaining chosen acc := by
  induction remaining generalizing chosen acc with
  | nil =>
    unfold foldChoices
    exact hvisit acc (sorted chosen) (fun x hx => hch x (mem_sorted hx))
  | cons m rest ih =>
    unfold foldChoices
    have hm : m ∈ members := hrem m List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ∈ members := fun x hx => hrem x (List.mem_cons_of_mem _ hx)
    rw [ih chosen hrest hch acc, ih (m :: chosen) hrest
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact hm; exact hch x hx) _]

private theorem score_congr (members : List Nat) (cost₁ cost₂ : Cost)
    (hcost : ∀ s : Array Nat, (∀ x ∈ s.toList, x ∈ members) → cost₁ s = cost₂ s)
    (chosen : List Nat) (hch : ∀ x ∈ chosen, x ∈ members) (m : Nat) (hm : m ∈ members) :
    score cost₁ chosen m = score cost₂ chosen m := by
  unfold score
  dsimp only
  rw [hcost (sorted (m :: chosen))]
  intro x hx
  rcases List.mem_cons.mp (mem_sorted hx) with rfl | hx
  · exact hm
  · exact hch x hx

private theorem pickTail_congr (members : List Nat) (cost₁ cost₂ : Cost)
    (hcost : ∀ s : Array Nat, (∀ x ∈ s.toList, x ∈ members) → cost₁ s = cost₂ s)
    (chosen : List Nat) (hch : ∀ x ∈ chosen, x ∈ members)
    (best : Nat × Entry) (rest : List Nat) (hrest : ∀ x ∈ rest, x ∈ members) :
    pickTail cost₁ chosen best rest = pickTail cost₂ chosen best rest := by
  induction rest generalizing best with
  | nil => rfl
  | cons m rest ih =>
    unfold pickTail
    dsimp only
    rw [score_congr members cost₁ cost₂ hcost chosen hch m (hrest m List.mem_cons_self)]
    exact ih _ (fun x hx => hrest x (List.mem_cons_of_mem _ hx))

private theorem pickTail_fst_mem (cost : Cost) (chosen : List Nat) (best : Nat × Entry)
    (rest : List Nat) :
    (pickTail cost chosen best rest).1 = best.1 ∨ (pickTail cost chosen best rest).1 ∈ rest := by
  induction rest generalizing best with
  | nil => exact Or.inl rfl
  | cons m rest ih =>
    unfold pickTail
    dsimp only
    by_cases hb : betterEntry (score cost chosen m) (some best.2) = true
    · simp only [hb, ite_true]
      rcases ih (m, score cost chosen m) with h | h
      · exact Or.inr (by rw [h]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · simp only [hb, Bool.false_eq_true, ite_false]
      rcases ih best with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem greedyOrderAux_congr_and_mem (members : List Nat) (cost₁ cost₂ : Cost)
    (hcost : ∀ s : Array Nat, (∀ x ∈ s.toList, x ∈ members) → cost₁ s = cost₂ s)
    (fuel : Nat) (chosen pool : List Nat)
    (hch : ∀ x ∈ chosen, x ∈ members) (hpool : ∀ x ∈ pool, x ∈ members) :
    greedyOrderAux cost₁ fuel chosen pool = greedyOrderAux cost₂ fuel chosen pool ∧
      (∀ x ∈ greedyOrderAux cost₁ fuel chosen pool, x ∈ members) := by
  induction fuel generalizing chosen pool with
  | zero =>
    unfold greedyOrderAux
    exact ⟨rfl, fun _ h => nomatch h⟩
  | succ fuel ih =>
    cases pool with
    | nil =>
      unfold greedyOrderAux
      exact ⟨rfl, fun _ h => nomatch h⟩
    | cons m rest =>
      unfold greedyOrderAux
      dsimp only
      have hm : m ∈ members := hpool m List.mem_cons_self
      have hrest : ∀ x ∈ rest, x ∈ members := fun x hx => hpool x (List.mem_cons_of_mem _ hx)
      have hpick : pick cost₁ chosen m rest = pick cost₂ chosen m rest := by
        unfold pick
        rw [score_congr members cost₁ cost₂ hcost chosen hch m hm,
          pickTail_congr members cost₁ cost₂ hcost chosen hch _ rest hrest]
      have hnext_mem : pick cost₁ chosen m rest ∈ members := by
        unfold pick
        rcases pickTail_fst_mem cost₁ chosen (m, score cost₁ chosen m) rest with h | h
        · rw [h]; exact hm
        · exact hrest _ h
      have hch' : ∀ x ∈ pick cost₁ chosen m rest :: chosen, x ∈ members := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hnext_mem
        · exact hch x hx
      have hpool' : ∀ x ∈ (m :: rest).erase (pick cost₁ chosen m rest), x ∈ members :=
        fun x hx => hpool x (List.mem_of_mem_erase hx)
      obtain ⟨heq, hmem⟩ := ih (pick cost₁ chosen m rest :: chosen)
        ((m :: rest).erase (pick cost₁ chosen m rest)) hch' hpool'
      refine ⟨by rw [← hpick, heq], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hnext_mem
      · exact hmem x hx

private theorem table_congr_subset (cfg : Config) (members : List Nat) (cost₁ cost₂ : Cost)
    (hcost : ∀ s : Array Nat, (∀ x ∈ s.toList, x ∈ members) → cost₁ s = cost₂ s) :
    table cfg cost₁ members = table cfg cost₂ members := by
  unfold table foldFamily
  split
  · exact foldChoices_congr members _ _
      (fun tb s hs => by rw [hcost s hs])
      members [] (fun x hx => hx) (fun _ h => nomatch h) #[]
  · unfold chain greedyOrder
    obtain ⟨hord, hmem⟩ := greedyOrderAux_congr_and_mem members cost₁ cost₂ hcost
      members.length [] members (fun _ h => nomatch h) (fun x hx => hx)
    rw [hord]
    have hchain_mem : ∀ s ∈ List.map (fun k => sorted ((greedyOrderAux cost₂ members.length [] members).take k))
        (List.range (members.length + 1)), ∀ x ∈ s.toList, x ∈ members := by
      intro s hs x hx
      rcases List.mem_map.mp hs with ⟨k, _, rfl⟩
      rw [← hord] at hx
      exact hmem x (List.mem_of_mem_take (mem_sorted hx))
    generalize List.map (fun k => sorted ((greedyOrderAux cost₂ members.length [] members).take k))
      (List.range (members.length + 1)) = ch at hchain_mem
    suffices ∀ (l : List (Array Nat)), (∀ s ∈ l, ∀ x ∈ s.toList, x ∈ members) →
        ∀ tb : CTable, l.foldl (fun tb set => tb.add (cost₁ set, set)) tb =
          l.foldl (fun tb set => tb.add (cost₂ set, set)) tb by
      exact this ch hchain_mem #[]
    intro l hl tb
    induction l generalizing tb with
    | nil => rfl
    | cons s l ih =>
      simp only [List.foldl_cons]
      rw [hcost s (hl s List.mem_cons_self)]
      exact ih (fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')) _

theorem trace_phiASet_eq (cfg : Config) (width index : Nat) (stage : UStage)
    (members area : Array Nat) (closureSize : Nat)
    (posA : Array Nat) (tb : TBase) (aux : AAux) (fb : Unit → SCtx × Array Nat) :
    trace cfg width index members area.size closureSize
        (phiASet (context stage members area) posA tb aux fb) =
      trace cfg width index members area.size closureSize
        (phiA (context stage members area) posA tb aux fb) := by
  let cx := context stage members area
  have hbase : phiASet cx posA tb aux fb (fun _ => false) #[] =
      phiA cx posA tb aux fb (fun _ => false) #[] :=
    phiASet_eq_of_flags cx posA tb aux fb (fun _ => false) #[]
      (areaFlags_empty_eq_memberFlags cx posA)
  have hrows : table cfg
        (fun selected => ((phiASet cx posA tb aux fb selected.contains selected).1 : _root_.Int) -
          ((phiA cx posA tb aux fb (fun _ => false) #[]).1 : _root_.Int))
        members.toList =
      table cfg
        (fun selected => ((phiA cx posA tb aux fb selected.contains selected).1 : _root_.Int) -
          ((phiA cx posA tb aux fb (fun _ => false) #[]).1 : _root_.Int))
        members.toList := by
    apply table_congr_subset
    intro selected hsub
    have hsel : phiASet cx posA tb aux fb selected.contains selected =
        phiA cx posA tb aux fb selected.contains selected :=
      phiASet_eq_of_flags cx posA tb aux fb selected.contains selected
        (areaFlags_subset_eq_memberFlags cx posA selected hsub)
    rw [hsel]
  unfold trace
  dsimp only
  rw [hbase, hrows]

def auxiliary (ex : Expanded) (stage : UStage) (base : TBase)
    (area positions found marks : Array Nat) : AAux :=
  { csize := found.size
    K := areaK base stage.up.opaq ex.roots found marks positions
    rootsA := ex.roots.filter (fun root => positions[root]! != 0)
    storedA := area.filter (stage.up.opaq[·]!) }

theorem positioned {terms positions : Array Nat}
    (table : LocalSearch.PosFn terms.size (terms[·]!) (posOf positions)) (term : Nat) :
    positions[term]! ≠ 0 ↔ term ∈ terms.toList := by
  constructor
  · intro nonzero
    have value : positions[term]! = (positions[term]! - 1) + 1 := by omega
    have item := (table term (positions[term]! - 1)).mp
      ((LocalSearch.posOf_some positions term _).mpr value)
    exact AreaProof.inA_iff_mem.mp ⟨_, item.1, item.2⟩
  · intro member
    obtain ⟨i, hi, eq⟩ := AreaProof.inA_iff_mem.mpr member
    have entry := (table term i).mpr ⟨hi, eq⟩
    have := (LocalSearch.posOf_some positions term i).mp entry
    omega

/-- The walk's unique marks can always be cleared without sorting its output. -/
theorem clear_walk (ex : Expanded) (members marks found stack : Array Nat)
    (walk : upWalk (parentsOf ex.dag) members (Array.replicate ex.dag.size 0) = (marks, found, stack)) :
    clearPositions marks found = Array.replicate ex.dag.size 0 := by
  obtain ⟨invariant, _⟩ := LocalSearch.upWalk_spec ex.dag members
  rw [walk] at invariant
  apply LocalSearch.clearPositions_zero _ _ _ invariant.size
  intro term absent
  rw [invariant.marks term]
  have notFound : term ∉ found.toList := by
    intro member
    rw [Array.mem_toList_iff, Array.mem_iff_getElem] at member
    obtain ⟨i, hi, rfl⟩ := member
    exact absent i hi (getElem!_pos found i hi)
  rw [ite_eq_right notFound]

/-- Checked area preparation preserves the exact closure size and every
candidate cost, including the opacity fallback, without preparing the closure. -/
theorem trace_walk_eq (cfg : Config) (ex : Expanded) (stage : UStage) (width index : Nat)
    (members : Array Nat)
    (stageOK : AreaProof.StageOK ex stage.up stage.baseEv stage.widthCs stage.allTrue)
    (base : TBase) (baseEq : base = TBase.ofPrep stage.up.prep stage.up.w stage.up.opaq)
    (baseOK : tStageOK stage.up.prep stage.up.w stage.up.opaq base = true)
    (marks found stack : Array Nat)
    (walk : upWalk (parentsOf ex.dag) members (Array.replicate ex.dag.size 0) = (marks, found, stack))
    (membersOK : members.all (fun m => decide (m < ex.dag.size) && !stage.up.opaq[m]!) = true)
    (areaOK : areaOK ex.dag.size stage.up.opaq (parentsOf ex.dag) members
      (componentArea stage.up stage.f members)
      (setPositions (Array.replicate stage.up.prep.dag.size 0) (componentArea stage.up stage.f members)) = true)
    (walkOK : (stack.isEmpty && (componentArea stage.up stage.f members).all (fun y => marks[y]! != 0)) = true)
    (localOK : localSearchOK (context stage members (componentArea stage.up stage.f members)) = true) :
    let full := componentContext ex stage members
    let area := componentArea stage.up stage.f members
    let positions := setPositions (Array.replicate stage.up.prep.dag.size 0) area
    found.size = full.closure.size ∧
      trace cfg width index members area.size found.size
          (phiA (context stage members area) positions base
            (auxiliary ex stage base area positions found marks)
            (forceContext (Thunk.mk fun _ => fullContext ex stage members))) =
        component cfg ex stage width index members := by
  let full := componentContext ex stage members
  let area := componentArea stage.up stage.f members
  let positions := setPositions (Array.replicate stage.up.prep.dag.size 0) area
  change found.size = full.closure.size ∧ _
  have sameSize : stage.up.prep.dag.size = ex.dag.size := by rw [stageOK.prep]; rfl
  have fullClosure : full.closure = upClosure ex.dag ((markTable ex.dag.size members)[·]!) := rfl
  have fullRoots : full.rootsC = ex.roots.filter ((markTable ex.dag.size full.closure)[·]!) := rfl
  have fullStored : full.storedInC = full.closure.filter (stage.up.opaq[·]!) := rfl
  obtain ⟨invariant, done⟩ := LocalSearch.upWalk_spec ex.dag members
  rw [walk] at invariant done
  rw [Bool.and_eq_true] at walkOK
  obtain ⟨emptyStack, markedArea⟩ := walkOK
  have emptyList : stack.toList = [] := by
    rw [Array.isEmpty_iff] at emptyStack
    rw [emptyStack]
  have foundMembers := done emptyList
  have closureMembers := LocalSearch.mem_upClosure stageOK.dag.cp ((markTable ex.dag.size members)[·]!)
  have sameMembers : ∀ term, term ∈ found.toList ↔ term ∈ full.closure.toList :=
    fun term => (foundMembers term).trans (by rw [fullClosure]; exact (closureMembers term).symm)
  have sortedClosure : full.closure.toList.Pairwise (· < ·) := by
    rw [fullClosure]; exact LocalSearch.upClosure_sorted _ _
  have permutation : found.toList.Perm full.closure.toList :=
    (List.perm_ext_iff_of_nodup invariant.nodup (sortedClosure.imp Nat.ne_of_lt)).mpr sameMembers
  have closureSize : found.size = full.closure.size := by simpa using permutation.length_eq
  refine ⟨closureSize, ?_⟩
  have closureInc := LocalSearch.strictInc_of_sorted sortedClosure
  have closureBound : ∀ term ∈ full.closure.toList, term < ex.dag.size := by
    rw [fullClosure]
    intro term member
    exact ((closureMembers term).mp member).lt
  have closureAt : ∀ i, i < full.closure.size → full.closure[i]! < ex.dag.size :=
    fun i hi => closureBound _ (LocalSearch.mem_of_getElem! hi)
  have closureTable := LocalSearch.setPositions_posFn full.closure ex.dag.size closureInc closureAt
  let closurePositions := setPositions (Array.replicate ex.dag.size 0) full.closure
  rw [context_eq ex stage members, localSearchOK_erase] at localOK
  change localSearchOK (lightCx full) = true at localOK
  have fullOK := AreaProof.localSearchOK_full full localOK closureInc
    (fun i hi => by change full.closure[i]! < stage.up.prep.dag.size; rw [sameSize]; exact closureAt i hi)
  obtain ⟨_, _, _, _, _, _, _, _, areaBound, _⟩ := LocalSearch.localSearchOK_spec fullOK
  have areaInc := (LocalSearch.localSearchOK_inc fullOK).1
  have areaTable := LocalSearch.setPositions_posFn full.area full.up.prep.dag.size areaInc areaBound
  have ready : LocalSearch.Ready full positions closurePositions := ⟨fullOK, areaTable, closureTable⟩
  have markEq : ∀ term : Nat, (marks[term]! != 0) = (markTable ex.dag.size full.closure)[term]! := by
    intro term
    rw [invariant.marks term, LocalSearch.markTable_read]
    by_cases member : term ∈ found.toList
    · rw [ite_eq_left member]
      have memberFull := (sameMembers term).mp member
      simp [closureBound term memberFull, Array.mem_toList_iff.mp memberFull]
    · rw [ite_eq_right member]
      have notFull : term ∉ full.closure :=
        fun h => member ((sameMembers term).mpr (Array.mem_toList_iff.mpr h))
      simp [notFull]
  have positionedArea : full.area.all (fun term => closurePositions[term]! != 0) = true := by
    apply Array.all_eq_true'.mpr
    intro term member
    have marked := Array.all_eq_true'.mp markedArea term member
    have memberFound : term ∈ found.toList := by
      by_cases foundCase : term ∈ found.toList
      · exact foundCase
      · rw [invariant.marks term, ite_eq_right foundCase] at marked
        simp at marked
    have present := (positioned closureTable term).mpr ((sameMembers term).mp memberFound)
    simpa using present
  have areaReady : familyAreaOK ex full (parentsOf ex.dag) positions closurePositions = true := by
    unfold familyAreaOK
    simp only [Bool.and_eq_true]
    exact ⟨⟨membersOK, areaOK⟩, positionedArea⟩
  have constantCost : areaK base stage.up.opaq ex.roots found marks positions =
      familyOutsideSum full.rootsC positions base.cost +
        familyOutsideSum full.storedInC positions base.inl := by
    rw [AreaProof.areaK_eq, AreaProof.sum_perm (permutation.filter _), fullRoots, fullStored]
    simp only [familyOutsideSum, ← Array.foldl_toList, AreaProof.foldl_if_add, Nat.zero_add,
      Array.toList_filter, List.filter_filter, markEq, Bool.and_comm]
    exact Nat.add_comm _ _
  have sameAux : auxiliary ex stage base area positions found marks = familyAreaAux ex full positions base := by
    unfold auxiliary familyAreaAux
    rw [closureSize, constantCost]
    rfl
  have membersIn : LocalSearch.MembersIn full positions := by
    intro member present
    have memberArray := Array.contains_iff_mem.mp present
    have position := Array.all_eq_true'.mp
      (show members.all (fun m => positions[m]! != 0) = true from by
        have := areaOK
        unfold Ix.Sharing.Exact.areaOK at this
        simp only [Bool.and_eq_true] at this
        exact this.1.2) member memberArray
    unfold posOf
    have nonzero : positions[member]! ≠ 0 := by simpa using position
    simp [nonzero]
  have sameEval : phiA (context stage members area) positions base
        (auxiliary ex stage base area positions found marks)
        (forceContext (Thunk.mk fun _ => fullContext ex stage members)) = full.phiE := by
    funext avail stored
    rw [context_eq ex stage members, phiA_erase, sameAux]
    change phiA (lightCx full) positions base (familyAreaAux ex full positions base)
      (forceContext (Thunk.mk fun _ => fullContext ex stage members)) avail stored = full.phiE avail stored
    have equal := familyAreaPhi_eq ex stage members positions closurePositions stageOK base baseEq baseOK
      ready areaReady avail stored
    change phiA (lightCx full) positions base (familyAreaAux ex full positions base)
      (fun _ => (full, closurePositions)) avail stored = _ at equal
    change phiA (lightCx full) positions base (familyAreaAux ex full positions base)
      (fun _ => (full, closurePositions)) avail stored = _
    rw [equal]
    exact (LocalSearch.phiE_eq_L2 ready membersIn avail stored).symm
  rw [sameEval, closureSize]
  rfl

/-! ## Sparse incremental area evaluation for greedy components

During greedy selection (`m > cfg.exactLimit`), each step fixes `chosen` and evaluates
`phiASet` on `chosen ∪ {m}` for every remaining member `m`. Computing the base table
`(C₀, I₀, S₀, B₀)` once per step and propagating only the affected ancestors of `m` in
ascending area-index order via a pairing heap preserves the exact `phiASet` value
(falling back to `phiASet` if the sparse override grows large or an opacity guard fails). -/

inductive PHeap where
  | empty
  | node (val : Nat) (children : List PHeap)

def PHeap.merge : PHeap → PHeap → PHeap
  | .empty, h => h
  | h, .empty => h
  | .node v1 c1, .node v2 c2 =>
    if v1 ≤ v2 then .node v1 (.node v2 c2 :: c1) else .node v2 (.node v1 c1 :: c2)

@[inline] def PHeap.insert (h : PHeap) (v : Nat) : PHeap := h.merge (.node v [])

def PHeap.mergePairs : List PHeap → PHeap
  | [] => .empty
  | [h] => h
  | h1 :: h2 :: rest => (h1.merge h2).merge (mergePairs rest)

def PHeap.insertArr (h : PHeap) (xs : Array Nat) : PHeap :=
  xs.foldl PHeap.insert h

mutual
def PHeap.size : PHeap → Nat
  | .empty => 0
  | .node _ cs => 1 + PHeap.sizeList cs

def PHeap.sizeList : List PHeap → Nat
  | [] => 0
  | c :: cs => c.size + PHeap.sizeList cs
end

private theorem PHeap.size_merge (h1 h2 : PHeap) :
    (h1.merge h2).size = h1.size + h2.size := by
  cases h1 with
  | empty => simp [PHeap.merge, PHeap.size]
  | node v1 c1 =>
    cases h2 with
    | empty => simp [PHeap.merge, PHeap.size]
    | node v2 c2 =>
      simp only [PHeap.merge]
      split <;> simp [PHeap.size, PHeap.sizeList] <;> omega

private theorem PHeap.size_mergePairs (cs : List PHeap) :
    (PHeap.mergePairs cs).size = PHeap.sizeList cs := by
  match cs with
  | [] => rfl
  | [h] => simp [PHeap.mergePairs, PHeap.sizeList]
  | h1 :: h2 :: rest =>
    simp only [PHeap.mergePairs, PHeap.sizeList, PHeap.size_merge, PHeap.size_mergePairs rest]
    omega

def PHeap.popNext (cur : Nat) : PHeap → Option (Nat × PHeap)
  | .empty => none
  | .node v cs =>
    if v < cur then PHeap.popNext cur (PHeap.mergePairs cs)
    else some (v, PHeap.mergePairs cs)
termination_by h => h.size
decreasing_by
  simp only [PHeap.size, PHeap.size_mergePairs]
  omega

mutual
def PHeap.Has : PHeap → Nat → Prop
  | .empty, _ => False
  | .node v cs, x => x = v ∨ PHeap.HasList cs x

def PHeap.HasList : List PHeap → Nat → Prop
  | [], _ => False
  | c :: cs, x => c.Has x ∨ PHeap.HasList cs x
end

mutual
def PHeap.WF : PHeap → Prop
  | .empty => True
  | .node v cs => PHeap.WFList v cs

def PHeap.WFList (v : Nat) : List PHeap → Prop
  | [] => True
  | c :: cs => c.WF ∧ (∀ x, c.Has x → v ≤ x) ∧ PHeap.WFList v cs
end

private theorem PHeap.has_merge (h1 h2 : PHeap) (x : Nat) :
    (h1.merge h2).Has x ↔ h1.Has x ∨ h2.Has x := by
  cases h1 with
  | empty => simp [PHeap.merge, PHeap.Has]
  | node v1 c1 =>
    cases h2 with
    | empty => simp [PHeap.merge, PHeap.Has]
    | node v2 c2 =>
      simp only [PHeap.merge]
      split
      · simp only [PHeap.Has, PHeap.HasList]
        constructor
        · rintro (rfl | (rfl | h) | h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Or.inr h)
        · rintro ((rfl | h) | (rfl | h))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inl (Or.inr h))
      · simp only [PHeap.Has, PHeap.HasList]
        constructor
        · rintro (rfl | (rfl | h) | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
        · rintro ((rfl | h) | (rfl | h))
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

private theorem PHeap.wf_merge {h1 h2 : PHeap} (hw1 : h1.WF) (hw2 : h2.WF) :
    (h1.merge h2).WF := by
  cases h1 with
  | empty => simpa [PHeap.merge] using hw2
  | node v1 c1 =>
    cases h2 with
    | empty => simpa [PHeap.merge] using hw1
    | node v2 c2 =>
      simp only [PHeap.merge]
      split
      · rename_i hle
        refine ⟨hw2, ?_, hw1⟩
        intro x hx
        simp only [PHeap.Has] at hx
        rcases hx with rfl | hx
        · exact hle
        · have hrec : ∀ cs, PHeap.WFList v2 cs → PHeap.HasList cs x → v2 ≤ x := by
            intro cs
            induction cs with
            | nil => intro _ h; exact False.elim h
            | cons c cs ih =>
              intro ⟨_, hle', hrest⟩ h
              rcases h with hc | hcs
              · exact hle' x hc
              · exact ih hrest hcs
          exact Nat.le_trans hle (hrec c2 hw2 hx)
      · rename_i hgt
        refine ⟨hw1, ?_, hw2⟩
        intro x hx
        simp only [PHeap.Has] at hx
        rcases hx with rfl | hx
        · omega
        · have hrec : ∀ cs, PHeap.WFList v1 cs → PHeap.HasList cs x → v1 ≤ x := by
            intro cs
            induction cs with
            | nil => intro _ h; exact False.elim h
            | cons c cs ih =>
              intro ⟨_, hle', hrest⟩ h
              rcases h with hc | hcs
              · exact hle' x hc
              · exact ih hrest hcs
          have := hrec c1 hw1 hx
          omega

private theorem PHeap.has_mergePairs (cs : List PHeap) (x : Nat) :
    (PHeap.mergePairs cs).Has x ↔ PHeap.HasList cs x := by
  match cs with
  | [] => simp [PHeap.mergePairs, PHeap.Has, PHeap.HasList]
  | [h] => simp [PHeap.mergePairs, PHeap.HasList]
  | h1 :: h2 :: rest =>
    simp only [PHeap.mergePairs, PHeap.HasList, PHeap.has_merge, PHeap.has_mergePairs rest]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

private theorem PHeap.wf_mergePairs {v : Nat} (cs : List PHeap) (hw : PHeap.WFList v cs) :
    (PHeap.mergePairs cs).WF := by
  match cs with
  | [] => trivial
  | [h] => exact hw.1
  | h1 :: h2 :: rest =>
    obtain ⟨hw1, _, hw2, _, hrest⟩ := hw
    exact PHeap.wf_merge (PHeap.wf_merge hw1 hw2) (PHeap.wf_mergePairs rest hrest)

private theorem PHeap.has_wfList_le {v : Nat} {cs : List PHeap} (hw : PHeap.WFList v cs)
    {x : Nat} (hx : PHeap.HasList cs x) : v ≤ x := by
  induction cs with
  | nil => exact False.elim hx
  | cons c cs ih =>
    obtain ⟨_, hle, hrest⟩ := hw
    rcases hx with hc | hcs
    · exact hle x hc
    · exact ih hrest hcs

private theorem PHeap.has_insert (h : PHeap) (v x : Nat) :
    (h.insert v).Has x ↔ h.Has x ∨ x = v := by
  simp [PHeap.insert, PHeap.has_merge, PHeap.Has, PHeap.HasList]

private theorem PHeap.wf_insert {h : PHeap} (hw : h.WF) (v : Nat) : (h.insert v).WF :=
  PHeap.wf_merge hw (by trivial)

private theorem PHeap.has_insertArr (h : PHeap) (xs : Array Nat) (x : Nat) :
    (h.insertArr xs).Has x ↔ h.Has x ∨ x ∈ xs.toList := by
  unfold PHeap.insertArr
  rw [← Array.foldl_toList]
  suffices ∀ (l : List Nat) (acc : PHeap),
      (l.foldl PHeap.insert acc).Has x ↔ acc.Has x ∨ x ∈ l from this xs.toList h
  intro l
  induction l with
  | nil => intro acc; simp
  | cons y l ih =>
    intro acc
    simp only [List.foldl_cons, List.mem_cons, ih, PHeap.has_insert]
    exact ⟨fun | .inl (.inl h) => .inl h | .inl (.inr h) => .inr (.inl h) | .inr h => .inr (.inr h),
           fun | .inl h => .inl (.inl h) | .inr (.inl h) => .inl (.inr h) | .inr (.inr h) => .inr h⟩

private theorem PHeap.wf_insertArr {h : PHeap} (hw : h.WF) (xs : Array Nat) :
    (h.insertArr xs).WF := by
  unfold PHeap.insertArr
  rw [← Array.foldl_toList]
  suffices ∀ (l : List Nat) (acc : PHeap), acc.WF → (l.foldl PHeap.insert acc).WF from
    this xs.toList h hw
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons y l ih =>
    intro acc hacc
    exact ih (acc.insert y) (PHeap.wf_insert hacc y)

private theorem PHeap.popNext_none (cur : Nat) (h : PHeap) :
    h.popNext cur = none → ∀ x, h.Has x → x < cur := by
  intro hnone
  match h with
  | .empty => intro _ hx; exact False.elim hx
  | .node v cs =>
    unfold PHeap.popNext at hnone
    split at hnone
    · rename_i hlt
      have ih := PHeap.popNext_none cur (PHeap.mergePairs cs) hnone
      intro x hx
      rcases hx with rfl | hcs
      · exact hlt
      · exact ih x ((PHeap.has_mergePairs cs x).mpr hcs)
    · cases hnone
termination_by h.size
decreasing_by
  simp only [PHeap.size, PHeap.size_mergePairs]
  omega

private theorem PHeap.popNext_some (cur : Nat) (h : PHeap) (hw : h.WF) {v : Nat} {h' : PHeap}
    (hsome : h.popNext cur = some (v, h')) :
    h'.WF ∧ cur ≤ v ∧ h.Has v ∧
      (∀ x, h.Has x → cur ≤ x → v ≤ x) ∧
      (∀ x, h.Has x → cur ≤ x → x = v ∨ h'.Has x) ∧
      (∀ x, h'.Has x → h.Has x) := by
  match h with
  | .empty => unfold PHeap.popNext at hsome; cases hsome
  | .node w cs =>
    unfold PHeap.popNext at hsome
    split at hsome
    · rename_i hlt
      have hwm := PHeap.wf_mergePairs cs hw
      obtain ⟨hw', hcv, hmv, hmin, hrem, hsub⟩ :=
        PHeap.popNext_some cur (PHeap.mergePairs cs) hwm hsome
      refine ⟨hw', hcv, Or.inr ((PHeap.has_mergePairs cs v).mp hmv), ?_, ?_, ?_⟩
      · intro x hx hcx
        rcases hx with rfl | hcs
        · omega
        · exact hmin x ((PHeap.has_mergePairs cs x).mpr hcs) hcx
      · intro x hx hcx
        rcases hx with rfl | hcs
        · omega
        · exact hrem x ((PHeap.has_mergePairs cs x).mpr hcs) hcx
      · intro x hx
        exact Or.inr ((PHeap.has_mergePairs cs x).mp (hsub x hx))
    · rename_i hge
      cases hsome
      refine ⟨PHeap.wf_mergePairs cs hw, by omega, Or.inl rfl, ?_, ?_, ?_⟩
      · intro x hx _
        rcases hx with rfl | hcs
        · exact Nat.le_refl _
        · exact PHeap.has_wfList_le hw hcs
      · intro x hx _
        rcases hx with rfl | hcs
        · exact Or.inl rfl
        · exact Or.inr ((PHeap.has_mergePairs cs x).mpr hcs)
      · intro x hx
        exact Or.inr ((PHeap.has_mergePairs cs x).mp hx)
termination_by h.size
decreasing_by
  simp only [PHeap.size, PHeap.size_mergePairs]
  omega

structure AreaGraph where
  areaParents : Array (Array Nat)
  spineParents : Array (Array Nat)
  rootMult : Array Nat

private theorem family_beq_iff (a b : Exact.Family) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | exact nomatch h

private theorem family_bne_iff (a b : Exact.Family) : (a != b) = true ↔ a ≠ b := by
  rw [bne, Bool.not_eq_true', ne_eq, ← family_beq_iff]
  cases a == b <;> simp

def AreaGraph.baseAP (opaq : @& Array Bool) (parents : @& Array (Array Nat))
    (area posA : @& Array Nat) : Array (Array Nat) :=
  Array.ofFn fun idx : Fin area.size =>
    let t := area[idx.val]!
    if opaq[t]! then #[]
    else parents[t]!.filterMap fun q =>
      if posA[q]! != 0 then some (posA[q]! - 1) else none

def AreaGraph.tailStep (p : @& Prep) (opaq : @& Array Bool) (tb : @& TBase)
    (area posA : @& Array Nat) (ap : Array (Array Nat)) (pIdx : Nat) : Array (Array Nat) :=
  let t := area[pIdx]!
  if p.family[t]! != .none then
    let tl := tb.tTail[t]!
    let ptl := posA[tl]!
    if ptl != 0 && !opaq[tl]! then
      let idx := ptl - 1
      if idx < ap.size then ap.set! idx (ap[idx]!.push pIdx) else ap
    else ap
  else ap

def AreaGraph.spArr (p : @& Prep) (opaq : @& Array Bool) (parents : @& Array (Array Nat))
    (area posA : @& Array Nat) : Array (Array Nat) :=
  Array.ofFn fun idx : Fin area.size =>
    let t := area[idx.val]!
    let fam := p.family[t]!
    if opaq[t]! || fam == .none then #[]
    else parents[t]!.filterMap fun q =>
      if posA[q]! != 0 && p.family[q]! == fam && (p.dag.node q).spineNext == t then
        some (posA[q]! - 1)
      else none

def AreaGraph.rmStep (posA : @& Array Nat) (rm : Array Nat) (r : Nat) : Array Nat :=
  let pq := posA[r]!
  if pq != 0 && pq - 1 < rm.size then rm.set! (pq - 1) (rm[pq - 1]! + 1) else rm

def AreaGraph.build (p : @& Prep) (opaq : @& Array Bool) (tb : @& TBase)
    (parents : @& Array (Array Nat)) (area posA rootsA : @& Array Nat) : AreaGraph :=
  let base := AreaGraph.baseAP opaq parents area posA
  let areaParents := foldRange (AreaGraph.tailStep p opaq tb area posA) 0 area.size base
  let spineParents := AreaGraph.spArr p opaq parents area posA
  let rootMult := rootsA.foldl (AreaGraph.rmStep posA) (Array.replicate area.size 0)
  { areaParents, spineParents, rootMult }

private structure AreaGraphOK (p : Prep) (opaq : Array Bool) (tb : TBase)
    (area posA rootsA : Array Nat) (g : AreaGraph) : Prop where
  ap_size : g.areaParents.size = area.size
  sp_size : g.spineParents.size = area.size
  rm_size : g.rootMult.size = area.size
  ap_gt : ∀ i < area.size, ∀ pIdx ∈ g.areaParents[i]!.toList, i < pIdx ∧ pIdx < area.size
  sp_gt : ∀ i < area.size, ∀ pIdx ∈ g.spineParents[i]!.toList, i < pIdx ∧ pIdx < area.size
  ap_child : ∀ i < area.size, ∀ pIdx < area.size, opaq[area[i]!]! = false →
    area[i]! ∈ (p.dag.node area[pIdx]!).children → pIdx ∈ g.areaParents[i]!.toList
  ap_tail : ∀ i < area.size, ∀ pIdx < area.size, opaq[area[i]!]! = false →
    p.family[area[pIdx]!]! ≠ .none → tb.tTail[area[pIdx]!]! = area[i]! →
    pIdx ∈ g.areaParents[i]!.toList
  sp_next : ∀ i < area.size, ∀ pIdx < area.size, opaq[area[i]!]! = false →
    p.family[area[pIdx]!]! ≠ .none → p.family[area[i]!]! = p.family[area[pIdx]!]! →
    (p.dag.node area[pIdx]!).spineNext = area[i]! → pIdx ∈ g.spineParents[i]!.toList
  sp_sub_ap : ∀ i < area.size, ∀ pIdx ∈ g.spineParents[i]!.toList, pIdx ∈ g.areaParents[i]!.toList
  rm_eq : ∀ i < area.size, g.rootMult[i]! = rootsA.toList.count area[i]!

private theorem AreaGraph.baseAP_getElem! (opaq : Array Bool) (parents : Array (Array Nat))
    (area posA : Array Nat) (i : Nat) (hi : i < area.size) :
    (AreaGraph.baseAP opaq parents area posA)[i]! =
      if opaq[area[i]!]! then #[]
      else parents[area[i]!]!.filterMap fun q =>
        if posA[q]! != 0 then some (posA[q]! - 1) else none := by
  unfold AreaGraph.baseAP
  rw [getElem!_pos _ i (by simp [hi]), Array.getElem_ofFn]

private theorem AreaGraph.spArr_getElem! (p : Prep) (opaq : Array Bool) (parents : Array (Array Nat))
    (area posA : Array Nat) (i : Nat) (hi : i < area.size) :
    (AreaGraph.spArr p opaq parents area posA)[i]! =
      if opaq[area[i]!]! || p.family[area[i]!]! == .none then #[]
      else parents[area[i]!]!.filterMap fun q =>
        if posA[q]! != 0 && p.family[q]! == p.family[area[i]!]! && (p.dag.node q).spineNext == area[i]! then
          some (posA[q]! - 1)
        else none := by
  unfold AreaGraph.spArr
  rw [getElem!_pos _ i (by simp [hi]), Array.getElem_ofFn]

private theorem AreaGraph.build_ok (p : Prep) (opaq : Array Bool) (tb : TBase)
    (area posA rootsA : Array Nat)
    (hDag : AreaProof.DagOK p.dag)
    (hfam : ∀ t, t < p.dag.size → p.family[t]! = (p.dag.node t).head.family)
    (hT : ∀ t, t < p.dag.size →
      AreaProof.SpineRow p.dag p.family (fun u => !opaq[u]!) tb.tLen tb.tTail t)
    (hinc : strictInc area = true)
    (hareaLt : ∀ i < area.size, area[i]! < p.dag.size)
    (hpos : LocalSearch.PosFn area.size (area[·]!) (posOf posA)) :
    AreaGraphOK p opaq tb area posA rootsA
      (AreaGraph.build p opaq tb (parentsOf p.dag) area posA rootsA) := by
  have hpos_iff : ∀ u i, i < area.size → (posA[u]! ≠ 0 ∧ posA[u]! - 1 = i ↔ u = area[i]!) := by
    intro u i hi
    constructor
    · rintro ⟨hnz, heq⟩
      have hsome : posOf posA u = some i :=
        (LocalSearch.posOf_some posA u i).mpr (by omega)
      exact ((hpos u i).mp hsome).2.symm
    · rintro rfl
      have hsome := (hpos area[i]! i).mpr ⟨hi, rfl⟩
      have hv := (LocalSearch.posOf_some posA area[i]! i).mp hsome
      omega
  have hpos_lt : ∀ u, posA[u]! ≠ 0 → posA[u]! - 1 < area.size ∧ area[posA[u]! - 1]! = u := by
    intro u hnz
    have hsome : posOf posA u = some (posA[u]! - 1) :=
      (LocalSearch.posOf_some posA u (posA[u]! - 1)).mpr (by omega)
    exact (hpos u (posA[u]! - 1)).mp hsome
  have hbase_size : (AreaGraph.baseAP opaq (parentsOf p.dag) area posA).size = area.size := by
    simp [AreaGraph.baseAP]
  have hbase_gt : ∀ i < area.size, ∀ pIdx ∈ (AreaGraph.baseAP opaq (parentsOf p.dag) area posA)[i]!.toList,
      i < pIdx ∧ pIdx < area.size := by
    intro i hi pIdx hp
    rw [AreaGraph.baseAP_getElem! opaq (parentsOf p.dag) area posA i hi] at hp
    split at hp
    · simp at hp
    · rw [Array.toList_filterMap, List.mem_filterMap] at hp
      obtain ⟨q, hq, hqm⟩ := hp
      split at hqm
      · rename_i hnz
        simp only [Option.some.injEq] at hqm
        have hnz' : posA[q]! ≠ 0 := by simpa using hnz
        obtain ⟨hplt, hpa⟩ := hpos_lt q hnz'
        rw [hqm] at hplt hpa
        have hqP : q ∈ (parentsOf p.dag)[area[i]!]! := Array.mem_toList_iff.mp hq
        obtain ⟨_, hqDag, hchild⟩ := (LocalSearch.mem_parentsOf p.dag area[i]! q).mp hqP
        have hlt : area[i]! < area[pIdx]! := by
          rw [hpa]; exact hDag.child_lt hqDag hchild
        exact ⟨(AreaProof.strictInc_lt_iff hinc hi hplt).mp hlt, hplt⟩
      · cases hqm
  have hbase_child : ∀ i < area.size, ∀ pIdx < area.size, opaq[area[i]!]! = false →
      area[i]! ∈ (p.dag.node area[pIdx]!).children →
      pIdx ∈ (AreaGraph.baseAP opaq (parentsOf p.dag) area posA)[i]!.toList := by
    intro i hi pIdx hpIdx ho hch
    rw [AreaGraph.baseAP_getElem! opaq (parentsOf p.dag) area posA i hi, ho]
    simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_filterMap, List.mem_filterMap]
    refine ⟨area[pIdx]!, ?_, ?_⟩
    · rw [Array.mem_toList_iff, LocalSearch.mem_parentsOf]
      exact ⟨hareaLt i hi, hareaLt pIdx hpIdx, hch⟩
    · obtain ⟨hnz, heq⟩ := (hpos_iff area[pIdx]! pIdx hpIdx).mpr rfl
      simp [hnz, heq]
  have htail : ∀ m, m ≤ area.size →
      let ap := foldRange (AreaGraph.tailStep p opaq tb area posA) 0 m
        (AreaGraph.baseAP opaq (parentsOf p.dag) area posA)
      ap.size = area.size ∧
      (∀ i < area.size, ∀ pIdx ∈ ap[i]!.toList, i < pIdx ∧ pIdx < area.size) ∧
      (∀ i < area.size, ∀ pIdx ∈ (AreaGraph.baseAP opaq (parentsOf p.dag) area posA)[i]!.toList,
        pIdx ∈ ap[i]!.toList) ∧
      (∀ i < area.size, ∀ pIdx < m, opaq[area[i]!]! = false →
        p.family[area[pIdx]!]! ≠ .none → tb.tTail[area[pIdx]!]! = area[i]! →
        pIdx ∈ ap[i]!.toList) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [LocalSearch.foldRange_zero]
      exact ⟨hbase_size, hbase_gt, fun _ _ _ h => h, fun _ _ _ h => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨hsz, hgt, hsub, hcov⟩ := ih (by omega)
      simp only [LocalSearch.foldRange_succ, Nat.zero_add]
      generalize foldRange (AreaGraph.tailStep p opaq tb area posA) 0 m
        (AreaGraph.baseAP opaq (parentsOf p.dag) area posA) = ap at hsz hgt hsub hcov
      unfold AreaGraph.tailStep
      dsimp only
      split
      · rename_i hfam_ne
        have hfam_ne' : p.family[area[m]!]! ≠ .none := (family_bne_iff _ _).mp hfam_ne
        split
        · rename_i htl_ok
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at htl_ok
          obtain ⟨hptl_nz, htl_no⟩ := htl_ok
          obtain ⟨hidx_lt, hidx_eq⟩ := hpos_lt tb.tTail[area[m]!]! hptl_nz
          have hidx_sz : posA[tb.tTail[area[m]!]!]! - 1 < ap.size := by omega
          rw [ite_eq_left hidx_sz]
          have hlt_tl : area[posA[tb.tTail[area[m]!]!]! - 1]! < area[m]! := by
            rw [hidx_eq]
            exact AreaProof.ttail_lt hDag hfam hT area[m]! (hareaLt m (by omega)) hfam_ne'
          have hidx_lt_m : posA[tb.tTail[area[m]!]!]! - 1 < m :=
            (AreaProof.strictInc_lt_iff hinc hidx_lt (by omega)).mp hlt_tl
          refine ⟨by simp [hsz], ?_, ?_, ?_⟩
          · intro i hi pIdx hp
            by_cases heq : i = posA[tb.tTail[area[m]!]!]! - 1
            · subst heq
              rw [Array.getElem!_set!_self _ _ _ hidx_sz, Array.toList_push, List.mem_append] at hp
              rcases hp with hp | hp
              · exact hgt _ hi pIdx hp
              · simp only [List.mem_singleton] at hp; subst hp; omega
            · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm heq)] at hp
              exact hgt i hi pIdx hp
          · intro i hi pIdx hp
            by_cases heq : i = posA[tb.tTail[area[m]!]!]! - 1
            · subst heq
              rw [Array.getElem!_set!_self _ _ _ hidx_sz, Array.toList_push, List.mem_append]
              exact Or.inl (hsub _ hi pIdx hp)
            · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm heq)]
              exact hsub i hi pIdx hp
          · intro i hi pIdx hpIdx ho hfn htl_eq
            by_cases hpm : pIdx = m
            · subst hpm
              have hi_eq : i = posA[tb.tTail[area[pIdx]!]!]! - 1 := by
                have := (hpos_iff area[i]! i hi).mpr rfl
                rw [← htl_eq] at this
                exact this.2.symm
              subst hi_eq
              rw [Array.getElem!_set!_self _ _ _ hidx_sz, Array.toList_push, List.mem_append]
              exact Or.inr List.mem_cons_self
            · by_cases heq : i = posA[tb.tTail[area[m]!]!]! - 1
              · subst heq
                rw [Array.getElem!_set!_self _ _ _ hidx_sz, Array.toList_push, List.mem_append]
                exact Or.inl (hcov _ hi pIdx (by omega) ho hfn htl_eq)
              · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm heq)]
                exact hcov i hi pIdx (by omega) ho hfn htl_eq
        · rename_i htl_no
          refine ⟨hsz, hgt, hsub, fun i hi pIdx hpIdx ho hfn htl_eq => ?_⟩
          by_cases hpm : pIdx = m
          · subst hpm
            exfalso
            obtain ⟨hnz, _⟩ := (hpos_iff area[i]! i hi).mpr rfl
            rw [← htl_eq] at hnz ho
            exact htl_no (by simp [hnz, ho])
          · exact hcov i hi pIdx (by omega) ho hfn htl_eq
      · rename_i hfam_eq
        have hfam_eq' : p.family[area[m]!]! = .none := by
          cases h : p.family[area[m]!]! with
          | none => rfl
          | _ => exfalso; exact hfam_eq (by rw [h]; rfl)
        refine ⟨hsz, hgt, hsub, fun i hi pIdx hpIdx ho hfn htl_eq => ?_⟩
        by_cases hpm : pIdx = m
        · subst hpm; exact absurd hfam_eq' hfn
        · exact hcov i hi pIdx (by omega) ho hfn htl_eq
  obtain ⟨hap_sz, hap_gt, hap_sub, hap_cov⟩ := htail area.size (Nat.le_refl _)
  have hsp_gt : ∀ i < area.size, ∀ pIdx ∈ (AreaGraph.spArr p opaq (parentsOf p.dag) area posA)[i]!.toList,
      i < pIdx ∧ pIdx < area.size := by
    intro i hi pIdx hp
    rw [AreaGraph.spArr_getElem! p opaq (parentsOf p.dag) area posA i hi] at hp
    split at hp
    · simp at hp
    · rw [Array.toList_filterMap, List.mem_filterMap] at hp
      obtain ⟨q, hq, hqm⟩ := hp
      split at hqm
      · rename_i hcond
        simp only [Option.some.injEq] at hqm
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
        obtain ⟨hplt, hpa⟩ := hpos_lt q hcond.1.1
        rw [hqm] at hplt hpa
        have hqP : q ∈ (parentsOf p.dag)[area[i]!]! := Array.mem_toList_iff.mp hq
        obtain ⟨_, hqDag, hchild⟩ := (LocalSearch.mem_parentsOf p.dag area[i]! q).mp hqP
        have hlt : area[i]! < area[pIdx]! := by
          rw [hpa]; exact hDag.child_lt hqDag hchild
        exact ⟨(AreaProof.strictInc_lt_iff hinc hi hplt).mp hlt, hplt⟩
      · cases hqm
  have hsp_next : ∀ i < area.size, ∀ pIdx < area.size, opaq[area[i]!]! = false →
      p.family[area[pIdx]!]! ≠ .none → p.family[area[i]!]! = p.family[area[pIdx]!]! →
      (p.dag.node area[pIdx]!).spineNext = area[i]! →
      pIdx ∈ (AreaGraph.spArr p opaq (parentsOf p.dag) area posA)[i]!.toList := by
    intro i hi pIdx hpIdx ho hfn hfeq hnx
    have hfi : (p.family[area[i]!]! == .none) = false := by
      cases h : p.family[area[i]!]! == .none
      · rfl
      · exact absurd ((family_beq_iff _ _).mp h) (by rwa [hfeq])
    rw [AreaGraph.spArr_getElem! p opaq (parentsOf p.dag) area posA i hi, ho, hfi]
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Array.toList_filterMap, List.mem_filterMap]
    refine ⟨area[pIdx]!, ?_, ?_⟩
    · rw [Array.mem_toList_iff, LocalSearch.mem_parentsOf]
      have hmem : area[i]! ∈ (p.dag.node area[pIdx]!).children := by
        rw [← hnx]
        exact AreaProof.nx_mem hDag hfam (hareaLt pIdx hpIdx) hfn
      exact ⟨hareaLt i hi, hareaLt pIdx hpIdx, hmem⟩
    · obtain ⟨hnz, heq⟩ := (hpos_iff area[pIdx]! pIdx hpIdx).mpr rfl
      have hfb : (p.family[area[pIdx]!]! == p.family[area[i]!]!) = true :=
        (family_beq_iff _ _).mpr hfeq.symm
      simp [hnz, hfb, hnx, heq]
  have hsp_sub : ∀ i < area.size, ∀ pIdx ∈ (AreaGraph.spArr p opaq (parentsOf p.dag) area posA)[i]!.toList,
      pIdx ∈ (AreaGraph.baseAP opaq (parentsOf p.dag) area posA)[i]!.toList := by
    intro i hi pIdx hp
    rw [AreaGraph.spArr_getElem! p opaq (parentsOf p.dag) area posA i hi] at hp
    split at hp
    · simp at hp
    · rename_i hno
      simp only [Bool.or_eq_true, not_or] at hno
      have ho : opaq[area[i]!]! = false := by
        cases h : opaq[area[i]!]! with
        | false => rfl
        | true => exact absurd h hno.1
      rw [Array.toList_filterMap, List.mem_filterMap] at hp
      obtain ⟨q, hq, hqm⟩ := hp
      split at hqm
      · rename_i hcond
        simp only [Option.some.injEq] at hqm
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
        rw [AreaGraph.baseAP_getElem! opaq (parentsOf p.dag) area posA i hi, ho]
        simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_filterMap, List.mem_filterMap]
        exact ⟨q, hq, by simp [hcond.1.1, hqm]⟩
      · cases hqm
  have hrm : ∀ (l : List Nat) (acc : Array Nat), acc.size = area.size →
      (l.foldl (AreaGraph.rmStep posA) acc).size = area.size ∧
      ∀ i < area.size, (l.foldl (AreaGraph.rmStep posA) acc)[i]! = acc[i]! + l.count area[i]! := by
    intro l
    induction l with
    | nil =>
      intro acc hsz
      exact ⟨hsz, fun i _ => by simp⟩
    | cons r l ih =>
      intro acc hsz
      simp only [List.foldl_cons, List.count_cons]
      have hstep_sz : (AreaGraph.rmStep posA acc r).size = area.size := by
        unfold AreaGraph.rmStep
        dsimp only
        split <;> simp [hsz]
      obtain ⟨hsz', hcnt⟩ := ih (AreaGraph.rmStep posA acc r) hstep_sz
      refine ⟨hsz', fun i hi => ?_⟩
      rw [hcnt i hi]
      unfold AreaGraph.rmStep
      dsimp only
      by_cases hr : r = area[i]!
      · subst hr
        obtain ⟨hnz, heq⟩ := (hpos_iff area[i]! i hi).mpr rfl
        have hlt : posA[area[i]!]! - 1 < acc.size := by omega
        rw [ite_eq_left (by simp [hnz, hlt]), heq, Array.getElem!_set!_self _ _ _ (by omega)]
        simp; omega
      · split
        · rename_i hcond
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
          have hne : posA[r]! - 1 ≠ i := fun h => hr ((hpos_iff r i hi).mp ⟨hcond.1, h⟩)
          rw [Array.getElem!_set!_ne _ _ _ _ hne]
          simp [beq_eq_false_iff_ne.mpr hr]
        · simp [beq_eq_false_iff_ne.mpr hr]
  have hrm0 := hrm rootsA.toList (Array.replicate area.size 0) Array.size_replicate
  refine ⟨hap_sz, by simp [AreaGraph.build, AreaGraph.spArr], ?_, hap_gt, hsp_gt, ?_, hap_cov, hsp_next, ?_, ?_⟩
  · simpa [AreaGraph.build, ← Array.foldl_toList] using hrm0.1
  · intro i hi pIdx hpIdx ho hch
    exact hap_sub i hi pIdx (hbase_child i hi pIdx hpIdx ho hch)
  · intro i hi pIdx hp
    exact hap_sub i hi pIdx (hsp_sub i hi pIdx hp)
  · intro i hi
    have h0 := hrm0.2 i hi
    have hrep : (Array.replicate area.size 0)[i]! = 0 := by
      rw [getElem!_pos _ i (by simp [hi])]; simp
    simpa [AreaGraph.build, ← Array.foldl_toList, hrep] using h0

@[inline] def rdCOv (posA : @& Array Nat) (ov : @& Std.HashMap Nat (Nat × Nat × Nat × Nat))
    (C₀ base : @& Array Nat) (c : Nat) : Nat :=
  let q := posA[c]!
  if q != 0 && q - 1 < C₀.size then
    match ov[q - 1]? with
    | some r => r.1
    | none => C₀[q - 1]!
  else base[c]!

@[inline] def rdIOv (posA : @& Array Nat) (ov : @& Std.HashMap Nat (Nat × Nat × Nat × Nat))
    (I₀ base : @& Array Nat) (c : Nat) : Nat :=
  let q := posA[c]!
  if q != 0 && q - 1 < I₀.size then
    match ov[q - 1]? with
    | some r => r.2.1
    | none => I₀[q - 1]!
  else base[c]!

@[inline] def rdSOv (posA : @& Array Nat) (ov : @& Std.HashMap Nat (Nat × Nat × Nat × Nat))
    (S₀ base : @& Array Nat) (c : Nat) : Nat :=
  let q := posA[c]!
  if q != 0 && q - 1 < S₀.size then
    match ov[q - 1]? with
    | some r => r.2.2.1
    | none => S₀[q - 1]!
  else base[c]!

@[inline] def rdBOv (posA : @& Array Nat) (ov : @& Std.HashMap Nat (Nat × Nat × Nat × Nat))
    (B₀ base : @& Array Nat) (c : Nat) : Nat :=
  let q := posA[c]!
  if q != 0 && q - 1 < B₀.size then
    match ov[q - 1]? with
    | some r => r.2.2.2
    | none => B₀[q - 1]!
  else base[c]!

@[inline] def avOv (posA : @& Array Nat) (fl₀ : @& Array Bool) (j : Nat) (c : Nat) : Bool :=
  let q := posA[c]!
  q != 0 && (q - 1 == j || fl₀[q - 1]!)

def tScanOv (tLen : @& Array Nat) (w : Nat) (posA : @& Array Nat)
    (ov : @& Std.HashMap Nat (Nat × Nat × Nat × Nat))
    (S₀ baseS B₀ baseB : @& Array Nat) (l s : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, cur, best =>
    if cur = 0 then best
    else
      let u := cur - 1
      let cand := tag4Size (l - tLen[u]!) + (s - rdSOv posA ov S₀ baseS u) + w
      tScanOv tLen w posA ov S₀ baseS B₀ baseB l s fuel (rdBOv posA ov B₀ baseB u)
        (if cand < best then cand else best)

private theorem tScanOv_eq (tLen : Array Nat) (w : Nat) (posA : Array Nat)
    (ov : Std.HashMap Nat (Nat × Nat × Nat × Nat)) (S₀ baseS B₀ baseB : Array Nat) (l s : Nat) :
    ∀ fuel cur best,
      tScanOv tLen w posA ov S₀ baseS B₀ baseB l s fuel cur best =
        tScan tLen w (rdSOv posA ov S₀ baseS) (rdBOv posA ov B₀ baseB) l s fuel cur best
  | 0, _, _ => rfl
  | fuel + 1, cur, best => by
    unfold tScanOv tScan
    split
    · rfl
    · exact tScanOv_eq tLen w posA ov S₀ baseS B₀ baseB l s fuel _ _

@[inline] def tRowOv (p : @& Prep) (opaq : @& Array Bool) (tb : @& TBase) (w : Nat)
    (posA : @& Array Nat) (fl₀ : @& Array Bool) (j : Nat)
    (ov : @& Std.HashMap Nat (Nat × Nat × Nat × Nat)) (C₀ S₀ B₀ : @& Array Nat) (t : Nat) :
    Nat × Nat × Nat × Nat :=
  let node := p.dag.node t
  let fam := p.family[t]!
  if fam == .none then
    let inl := node.children.foldl (fun acc c => acc + rdCOv posA ov C₀ tb.cost c) node.head.ownBytes
    (if opaq[t]! then w else if avOv posA fl₀ j t then min w inl else inl, inl, 0, 0)
  else
    let nxt := node.spineNext
    let same := p.family[nxt]! == fam && !opaq[nxt]!
    let s := node.sideExtra + rdCOv posA ov C₀ tb.cost node.sideChild +
      (if same then rdSOv posA ov S₀ tb.sides nxt else 0)
    let bl := if same then (if avOv posA fl₀ j nxt then nxt + 1 else rdBOv posA ov B₀ tb.below nxt) else 0
    let l := tb.tLen[t]!
    let inl := tScanOv tb.tLen w posA ov S₀ tb.sides B₀ tb.below l s l bl
      (tag4Size l + s + rdCOv posA ov C₀ tb.cost tb.tTail[t]!)
    (if opaq[t]! then w else if avOv posA fl₀ j t then min w inl else inl, inl, s, bl)

private theorem tRowOv_eq (p : Prep) (opaq : Array Bool) (tb : TBase) (w : Nat)
    (posA : Array Nat) (fl₀ : Array Bool) (j : Nat)
    (ov : Std.HashMap Nat (Nat × Nat × Nat × Nat)) (C₀ S₀ B₀ : Array Nat) (t : Nat) :
    tRowOv p opaq tb w posA fl₀ j ov C₀ S₀ B₀ t =
      tRow p opaq tb.tLen tb.tTail w (avOv posA fl₀ j) (rdCOv posA ov C₀ tb.cost)
        (rdSOv posA ov S₀ tb.sides) (rdBOv posA ov B₀ tb.below) t := by
  unfold tRowOv tRow
  simp only [tScanOv_eq]

@[inline] def tGuardOv (p : @& Prep) (tb : @& TBase) (w : Nat) (posA : @& Array Nat)
    (ov : @& Std.HashMap Nat (Nat × Nat × Nat × Nat)) (C₀ I₀ S₀ : @& Array Nat) (c : Nat) : Bool :=
  decide (w ≤ rdIOv posA ov I₀ tb.inl c) &&
    (p.family[c]! == .none ||
      decide (w ≤ rdSOv posA ov S₀ tb.sides c + rdCOv posA ov C₀ tb.cost tb.tTail[c]!))

structure StepBase where
  fl₀ : Array Bool
  C₀ : Array Nat
  I₀ : Array Nat
  S₀ : Array Nat
  B₀ : Array Nat
  guard₀ : Bool
  roots₀ : Nat
  base₀ : Nat
  entries₀ : Nat

structure PropState where
  cur : Nat
  heap : PHeap
  ov : Std.HashMap Nat (Nat × Nat × Nat × Nat)
  dRoots : _root_.Int
  dBase : _root_.Int
  dEntries : _root_.Int
  inlM : Nat
  guardOK : Bool
  aborted : Bool

def propagateAux (p : @& Prep) (opaq : @& Array Bool) (tb : @& TBase) (w : Nat)
    (area posA : @& Array Nat) (g : @& AreaGraph) (sb : @& StepBase) (j maxSparse : Nat) :
    Nat → PropState → PropState
  | 0, st => { st with aborted := true }
  | fuel + 1, st =>
    match st.heap.popNext st.cur with
    | none => st
    | some (v, heap') =>
      if st.ov.size > maxSparse then { st with aborted := true }
      else
        let t := area[v]!
        let (c, inl, s, b) := tRowOv p opaq tb w posA sb.fl₀ j st.ov sb.C₀ sb.S₀ sb.B₀ t
        let c₀ := sb.C₀[v]!
        let inl₀ := sb.I₀[v]!
        let s₀ := sb.S₀[v]!
        let b₀ := sb.B₀[v]!
        let inlM' := if v == j then inl else st.inlM
        let changed := c != c₀ || inl != inl₀ || s != s₀ || b != b₀
        let ov' := if changed then st.ov.insert v (c, inl, s, b) else st.ov
        let dRoots' :=
          if changed && g.rootMult[v]! != 0 then
            st.dRoots + (g.rootMult[v]! : _root_.Int) * ((c : _root_.Int) - (c₀ : _root_.Int))
          else st.dRoots
        let isOpaq := opaq[t]!
        let dBase' :=
          if changed && isOpaq then
            st.dBase + ((inl : _root_.Int) - (inl₀ : _root_.Int))
          else st.dBase
        let guardOK' :=
          if isOpaq then
            st.guardOK && tGuardOv p tb w posA ov' sb.C₀ sb.I₀ sb.S₀ t
          else st.guardOK
        let dEntries' :=
          if changed && sb.fl₀[v]! then
            st.dEntries + ((inl : _root_.Int) - (inl₀ : _root_.Int))
          else st.dEntries
        let heap'' :=
          if isOpaq then heap'
          else if v == j || c != c₀ then heap'.insertArr g.areaParents[v]!
          else if p.family[t]! != .none then heap'.insertArr g.spineParents[v]!
          else heap'
        propagateAux p opaq tb w area posA g sb j maxSparse fuel
          { cur := v + 1, heap := heap'', ov := ov', dRoots := dRoots',
            dBase := dBase', dEntries := dEntries', inlM := inlM',
            guardOK := guardOK', aborted := false }

def mkStepBase (cx : SCtx) (posA : Array Nat) (tb : TBase) (aux : AAux) (chosen : List Nat) :
    StepBase :=
  let chosenArr := chosen.toArray
  let fl₀ := areaFlagsFast cx.area.size posA chosenArr
  let (C₀, I₀, S₀, B₀) := areaFoldDirect cx.up.prep cx.up.opaq tb cx.up.w cx.area posA fl₀
  let guard₀ := allGuardFast cx.up.prep tb cx.up.w posA C₀ I₀ S₀ aux.storedA
  let roots₀ := sumRdAFast posA C₀ tb.cost aux.rootsA
  let base₀ := sumRdAFast posA I₀ tb.inl aux.storedA
  let entries₀ := sumRdAFast posA I₀ tb.inl chosenArr
  { fl₀, C₀, I₀, S₀, B₀, guard₀, roots₀, base₀, entries₀ }

def sparseCandCost (cx : SCtx) (posA : Array Nat) (tb : TBase) (aux : AAux)
    (fb : Unit → SCtx × Array Nat) (g : AreaGraph) (baseline : Nat) (chosen : List Nat)
    (sb : StepBase) (m : Nat) : _root_.Int :=
  let q := posA[m]!
  if !sb.guard₀ || q == 0 || q - 1 ≥ cx.area.size || sb.fl₀[q - 1]! || cx.up.opaq[m]! then
    let set := sorted (m :: chosen)
    ((phiASet cx posA tb aux fb set.contains set).1 : _root_.Int) - (baseline : _root_.Int)
  else
    let j := q - 1
    let init : PropState :=
      { cur := 0, heap := .node j [], ov := {}, dRoots := 0, dBase := 0, dEntries := 0,
        inlM := sb.I₀[j]!, guardOK := true, aborted := false }
    let st := propagateAux cx.up.prep cx.up.opaq tb cx.up.w cx.area posA g sb j
      (cx.area.size / 4 + 64) (cx.area.size + 1) init
    if st.aborted || !st.guardOK then
      let set := sorted (m :: chosen)
      ((phiASet cx posA tb aux fb set.contains set).1 : _root_.Int) - (baseline : _root_.Int)
    else
      ((aux.K : _root_.Int) + (sb.roots₀ : _root_.Int) + st.dRoots +
        (sb.base₀ : _root_.Int) + st.dBase + (sb.entries₀ : _root_.Int) + st.dEntries +
        (st.inlM : _root_.Int)) - (baseline : _root_.Int)

private theorem sum_map_update_int (xs : List Nat) (f₀ f₁ : Nat → Nat) (x : Nat)
    (hother : ∀ y ∈ xs, y ≠ x → f₁ y = f₀ y) :
    ((xs.map f₁).sum : _root_.Int) =
      ((xs.map f₀).sum : _root_.Int) +
        (xs.count x : _root_.Int) * ((f₁ x : _root_.Int) - (f₀ x : _root_.Int)) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, Int.natCast_add]
    rw [ih (fun z hz hzx => hother z (List.mem_cons_of_mem _ hz) hzx)]
    by_cases hyx : y = x
    · subst hyx
      simp only [beq_self_eq_true, ↓reduceIte]
      have hmul : (((ys.count y : _root_.Int) + (1 : Nat)) * ((f₁ y : _root_.Int) - (f₀ y : _root_.Int))) =
          (ys.count y : _root_.Int) * ((f₁ y : _root_.Int) - (f₀ y : _root_.Int)) +
            ((f₁ y : _root_.Int) - (f₀ y : _root_.Int)) := by
        rw [Int.add_mul, Int.natCast_one, Int.one_mul]
      omega
    · have hfy : f₁ y = f₀ y := hother y List.mem_cons_self hyx
      have hbeq : (y == x) = false := beq_eq_false_iff_ne.mpr hyx
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hfy, Int.natCast_zero, Int.add_zero]
      omega

private theorem avOv_eq_avA (posA : Array Nat) (fl₀ : Array Bool) (j : Nat)
    (hj : j < fl₀.size) (c : Nat) :
    avOv posA fl₀ j c = avA posA (fl₀.set! j true) c := by
  unfold avOv avA
  dsimp only
  by_cases hq : posA[c]! = 0
  · simp [hq]
  · have hq' : (posA[c]! != 0) = true := bne_iff_ne.mpr hq
    rw [hq']
    simp only [Bool.true_and]
    by_cases hqj : posA[c]! - 1 = j
    · rw [hqj, beq_self_eq_true, Bool.true_or, Array.getElem!_set!_self _ _ _ hj]
    · rw [beq_eq_false_iff_ne.mpr hqj, Bool.false_or, Array.getElem!_set!_ne _ _ _ _ (Ne.symm hqj)]

private theorem areaFlags_cons_eq_set (k : Nat) (posA : Array Nat) (chosen : List Nat) (m : Nat)
    (hm : posA[m]! ≠ 0) :
    areaFlags k posA (sorted (m :: chosen)) = (areaFlags k posA chosen.toArray).set! (posA[m]! - 1) true := by
  have hperm : ∀ x, x ∈ (sorted (m :: chosen)).toList ↔ x = m ∨ x ∈ chosen := by
    intro x
    unfold sorted
    rw [List.toList_toArray, List.Perm.mem_iff (List.mergeSort_perm (m :: chosen) _), List.mem_cons]
  have h1 : areaFlags k posA (sorted (m :: chosen)) = areaFlags k posA (chosen.toArray.push m) := by
    apply areaFlags_congr
    intro x
    rw [hperm, Array.toList_push, List.mem_append, List.mem_singleton, List.toList_toArray]
    exact ⟨fun | .inl h => .inr h | .inr h => .inl h, fun | .inl h => .inr h | .inr h => .inl h⟩
  rw [h1]
  unfold areaFlags
  rw [← Array.foldl_toList, Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Array.foldl_toList]
  simp [hm]

private theorem count_eq_one_of_nodup_mem {l : List Nat} (hnd : l.Nodup) {x : Nat} (hx : x ∈ l) :
    l.count x = 1 := by
  induction l with
  | nil => exact nomatch hx
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.count_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · rw [beq_self_eq_true, List.count_eq_zero.mpr hnd.1]; rfl
    · have hne : a ≠ x := fun h => hnd.1 (h ▸ ht)
      rw [beq_eq_false_iff_ne.mpr hne, ih hnd.2 ht]; rfl

set_option maxHeartbeats 1600000 in
private theorem sparseCandCost_eq (cx : SCtx) (posA : Array Nat) (tb : TBase) (aux : AAux)
    (fb : Unit → SCtx × Array Nat) (g : AreaGraph) (baseline : Nat) (chosen : List Nat)
    (hDag : AreaProof.DagOK cx.up.prep.dag)
    (hfam : ∀ t, t < cx.up.prep.dag.size → cx.up.prep.family[t]! = (cx.up.prep.dag.node t).head.family)
    (hT : ∀ t, t < cx.up.prep.dag.size →
      AreaProof.SpineRow cx.up.prep.dag cx.up.prep.family (fun u => !cx.up.opaq[u]!) tb.tLen tb.tTail t)
    (htb : ∀ t, t < cx.up.prep.dag.size →
      AreaProof.TRow cx.up.prep cx.up.opaq tb.tLen tb.tTail cx.up.w (fun _ => false)
        (tb.cost[·]!) (tb.inl[·]!) (tb.sides[·]!) (tb.below[·]!) t)
    (hinc : strictInc cx.area = true)
    (hareaLt : ∀ i < cx.area.size, cx.area[i]! < cx.up.prep.dag.size)
    (hpos : LocalSearch.PosFn cx.area.size (cx.area[·]!) (posOf posA))
    (hclose : ∀ y q, AreaProof.InA cx.area y → cx.up.opaq[y]! = false →
      q < cx.up.prep.dag.size → y ∈ (cx.up.prep.dag.node q).children → AreaProof.InA cx.area q)
    (hstoredA : aux.storedA = cx.area.filter (cx.up.opaq[·]!))
    (hg : AreaGraphOK cx.up.prep cx.up.opaq tb cx.area posA aux.rootsA g)
    (_hch_in : ∀ x ∈ chosen, AreaProof.InA cx.area x)
    (hch_nd : chosen.Nodup)
    (m : Nat) (_hm_nch : m ∉ chosen) :
    sparseCandCost cx posA tb aux fb g baseline chosen (mkStepBase cx posA tb aux chosen) m =
      ((phiASet cx posA tb aux fb (sorted (m :: chosen)).contains (sorted (m :: chosen))).1 : _root_.Int) -
        (baseline : _root_.Int) := by
  unfold sparseCandCost
  let sb := mkStepBase cx posA tb aux chosen
  change (let q := posA[m]!;
    if !sb.guard₀ || q == 0 || q - 1 ≥ cx.area.size || sb.fl₀[q - 1]! || cx.up.opaq[m]! then
      let set := sorted (m :: chosen)
      ((phiASet cx posA tb aux fb set.contains set).1 : _root_.Int) - (baseline : _root_.Int)
    else
      let j := q - 1
      let init : PropState :=
        { cur := 0, heap := .node j [], ov := {}, dRoots := 0, dBase := 0, dEntries := 0,
          inlM := sb.I₀[j]!, guardOK := true, aborted := false }
      let st := propagateAux cx.up.prep cx.up.opaq tb cx.up.w cx.area posA g sb j
        (cx.area.size / 4 + 64) (cx.area.size + 1) init
      if st.aborted || !st.guardOK then
        let set := sorted (m :: chosen)
        ((phiASet cx posA tb aux fb set.contains set).1 : _root_.Int) - (baseline : _root_.Int)
      else
        ((aux.K : _root_.Int) + (sb.roots₀ : _root_.Int) + st.dRoots +
          (sb.base₀ : _root_.Int) + st.dBase + (sb.entries₀ : _root_.Int) + st.dEntries +
          (st.inlM : _root_.Int)) - (baseline : _root_.Int)) = _
  dsimp only
  split
  · rfl
  · rename_i hok
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, not_or] at hok
    obtain ⟨⟨⟨⟨hguard0, hq_nz⟩, hj_lt⟩, hfl0_j⟩, hopaq_m⟩ := hok
    have hguard0' : sb.guard₀ = true := by cases h : sb.guard₀ <;> simp_all
    have hfl0_j' : sb.fl₀[posA[m]! - 1]! = false := by cases h : sb.fl₀[posA[m]! - 1]! <;> simp_all
    have hopaq_m' : cx.up.opaq[m]! = false := by cases h : cx.up.opaq[m]! <;> simp_all
    have hj_lt' : posA[m]! - 1 < cx.area.size := by omega
    let j := posA[m]! - 1
    let p := cx.up.prep
    let opaq := cx.up.opaq
    let w := cx.up.w
    let area := cx.area
    have hjm : area[j]! = m := by
      have hsome : posOf posA m = some j := (LocalSearch.posOf_some posA m j).mpr (by omega)
      exact ((hpos m j).mp hsome).2
    have hfl0_sz : sb.fl₀.size = area.size := areaFlags_size area.size posA chosen.toArray
    let fl₁ := sb.fl₀.set! j true
    have hfl1_eq : areaFlagsFast area.size posA (sorted (m :: chosen)) = fl₁ :=
      areaFlags_cons_eq_set area.size posA chosen m hq_nz
    let r₀ := areaFold p opaq tb w area posA sb.fl₀
    let r₁ := areaFold p opaq tb w area posA fl₁
    have hr0_eq : (sb.C₀, sb.I₀, sb.S₀, sb.B₀) = r₀ := by
      change (areaFoldDirect p opaq tb w area posA sb.fl₀) = areaFold p opaq tb w area posA sb.fl₀
      rw [areaFold_eq_direct]
    obtain ⟨r0_1, r0_2, r0_3, r0_4, r0_5⟩ := AreaProof.areaFold_entries p opaq tb w area posA sb.fl₀
      area.size (Nat.le_refl _)
    obtain ⟨r1_1, r1_2, r1_3, r1_4, r1_5⟩ := AreaProof.areaFold_entries p opaq tb w area posA fl₁
      area.size (Nat.le_refl _)
    have hC0_sz : sb.C₀.size = area.size := by rw [show sb.C₀ = r₀.1 from congrArg Prod.fst hr0_eq]; exact r0_1
    have hI0_sz : sb.I₀.size = area.size := by rw [show sb.I₀ = r₀.2.1 from congrArg (fun x => x.2.1) hr0_eq]; exact r0_2
    have hS0_sz : sb.S₀.size = area.size := by rw [show sb.S₀ = r₀.2.2.1 from congrArg (fun x => x.2.2.1) hr0_eq]; exact r0_3
    have hB0_sz : sb.B₀.size = area.size := by rw [show sb.B₀ = r₀.2.2.2 from congrArg (fun x => x.2.2.2) hr0_eq]; exact r0_4
    have hrows0 := AreaProof.area_rows hDag hfam hT tb rfl rfl htb area posA sb.fl₀ hinc hpos hclose
    have hrows1 := AreaProof.area_rows hDag hfam hT tb rfl rfl htb area posA fl₁ hinc hpos hclose
    have hpos_in : ∀ u i, i < area.size → area[i]! = u → posA[u]! = i + 1 := by
      intro u i hi hiu
      exact (LocalSearch.posOf_some posA u i).mp ((hpos u i).mpr ⟨hi, hiu⟩)
    have hpos_lt : ∀ u, posA[u]! ≠ 0 → posA[u]! - 1 < area.size ∧ area[posA[u]! - 1]! = u := by
      intro u hnz
      exact (hpos u (posA[u]! - 1)).mp ((LocalSearch.posOf_some posA u (posA[u]! - 1)).mpr (by omega))
    -- Helper: reading r₀/r₁ via rdA at area[i]
    have hrd0 : ∀ i < area.size,
        rdA posA r₀.1 tb.cost area[i]! = sb.C₀[i]! ∧
        rdA posA r₀.2.1 tb.inl area[i]! = sb.I₀[i]! ∧
        rdA posA r₀.2.2.1 tb.sides area[i]! = sb.S₀[i]! ∧
        rdA posA r₀.2.2.2 tb.below area[i]! = sb.B₀[i]! := by
      intro i hi
      have hp := hpos_in area[i]! i hi rfl
      have hC : r₀.1 = sb.C₀ := (congrArg Prod.fst hr0_eq).symm
      have hI : r₀.2.1 = sb.I₀ := (congrArg (fun x => x.2.1) hr0_eq).symm
      have hS : r₀.2.2.1 = sb.S₀ := (congrArg (fun x => x.2.2.1) hr0_eq).symm
      have hB : r₀.2.2.2 = sb.B₀ := (congrArg (fun x => x.2.2.2) hr0_eq).symm
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold rdA; dsimp only; rw [hp, hC, hC0_sz]; simp [hi]
      · unfold rdA; dsimp only; rw [hp, hI, hI0_sz]; simp [hi]
      · unfold rdA; dsimp only; rw [hp, hS, hS0_sz]; simp [hi]
      · unfold rdA; dsimp only; rw [hp, hB, hB0_sz]; simp [hi]
    have hr1_1 : r₁.1.size = area.size := r1_1
    have hr1_2 : r₁.2.1.size = area.size := r1_2
    have hr1_3 : r₁.2.2.1.size = area.size := r1_3
    have hr1_4 : r₁.2.2.2.size = area.size := r1_4
    have hrd1 : ∀ i < area.size,
        rdA posA r₁.1 tb.cost area[i]! = r₁.1[i]! ∧
        rdA posA r₁.2.1 tb.inl area[i]! = r₁.2.1[i]! ∧
        rdA posA r₁.2.2.1 tb.sides area[i]! = r₁.2.2.1[i]! ∧
        rdA posA r₁.2.2.2 tb.below area[i]! = r₁.2.2.2[i]! := by
      intro i hi
      have hp := hpos_in area[i]! i hi rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold rdA; dsimp only; rw [hp, hr1_1]; simp [hi]
      · unfold rdA; dsimp only; rw [hp, hr1_2]; simp [hi]
      · unfold rdA; dsimp only; rw [hp, hr1_3]; simp [hi]
      · unfold rdA; dsimp only; rw [hp, hr1_4]; simp [hi]
    clear r0_1 r0_2 r0_3 r0_4 r0_5 r1_1 r1_2 r1_3 r1_4 r1_5 hr1_1 hr1_2 hr1_3 hr1_4 hr0_eq
    -- Opaque terms always have C = w
    have hopaq_C : ∀ i < area.size, opaq[area[i]!]! = true → r₁.1[i]! = sb.C₀[i]! := by
      intro i hi ho
      have h1 := (hrows1 area[i]! (hareaLt i hi)).parts.1
      have h0 := (hrows0 area[i]! (hareaLt i hi)).parts.1
      rw [(hrd1 i hi).1] at h1
      rw [(hrd0 i hi).1] at h0
      unfold AreaProof.tCost at h1 h0
      rw [ho] at h1 h0
      simp only [ite_true] at h1 h0
      rw [h1, h0]
    -- Spine-change predicate for clean `TSp` coverage
    let spChanged (u : Nat) : Prop :=
      u = m ∨ rdA posA r₁.2.2.1 tb.sides u ≠ rdA posA r₀.2.2.1 tb.sides u ∨
        rdA posA r₁.2.2.2 tb.below u ≠ rdA posA r₀.2.2.2 tb.below u
    let rdRow (ov : Std.HashMap Nat (Nat × Nat × Nat × Nat)) (i : Nat) : Nat × Nat × Nat × Nat :=
      match ov[i]? with
      | some r => r
      | none => (sb.C₀[i]!, sb.I₀[i]!, sb.S₀[i]!, sb.B₀[i]!)
    let Inv (st : PropState) : Prop :=
      st.cur ≤ area.size ∧
      st.heap.WF ∧
      (∀ x, st.heap.Has x → x < area.size) ∧
      (∀ i < st.cur, rdRow st.ov i = (r₁.1[i]!, r₁.2.1[i]!, r₁.2.2.1[i]!, r₁.2.2.2[i]!)) ∧
      (∀ i, st.cur ≤ i → i < area.size → st.ov[i]? = none) ∧
      (j < st.cur ∨ st.heap.Has j) ∧
      (∀ i < st.cur, opaq[area[i]!]! = false → (i = j ∨ r₁.1[i]! ≠ sb.C₀[i]!) →
        ∀ pIdx ∈ g.areaParents[i]!.toList, pIdx < st.cur ∨ st.heap.Has pIdx) ∧
      (∀ i < st.cur, opaq[area[i]!]! = false → p.family[area[i]!]! ≠ .none →
        (spChanged area[i]! ∨ ∃ u, AreaProof.TSp p opaq area[i]! u ∧ spChanged u) →
        ∀ pIdx ∈ g.spineParents[i]!.toList, pIdx < st.cur ∨ st.heap.Has pIdx) ∧
      ((aux.rootsA.toList.map (rdCOv posA st.ov sb.C₀ tb.cost)).sum : _root_.Int) =
        (sb.roots₀ : _root_.Int) + st.dRoots ∧
      ((aux.storedA.toList.map (rdIOv posA st.ov sb.I₀ tb.inl)).sum : _root_.Int) =
        (sb.base₀ : _root_.Int) + st.dBase ∧
      ((chosen.map (rdIOv posA st.ov sb.I₀ tb.inl)).sum : _root_.Int) =
        (sb.entries₀ : _root_.Int) + st.dEntries ∧
      st.inlM = rdIOv posA st.ov sb.I₀ tb.inl m ∧
      (st.guardOK = true → ∀ i < area.size, opaq[area[i]!]! = true →
        (i < st.cur ∨ ¬ st.heap.Has i) →
        tGuardOv p tb w posA st.ov sb.C₀ sb.I₀ sb.S₀ area[i]! = true)
    have mkInv : ∀ (cur : Nat) (heap : PHeap) (ov : Std.HashMap Nat (Nat × Nat × Nat × Nat))
        (dRoots dBase dEntries : _root_.Int) (inlM : Nat) (guardOK aborted : Bool),
        cur ≤ area.size →
        heap.WF →
        (∀ x, heap.Has x → x < area.size) →
        (∀ i < cur, rdRow ov i = (r₁.1[i]!, r₁.2.1[i]!, r₁.2.2.1[i]!, r₁.2.2.2[i]!)) →
        (∀ i, cur ≤ i → i < area.size → ov[i]? = none) →
        (j < cur ∨ heap.Has j) →
        (∀ i < cur, opaq[area[i]!]! = false → (i = j ∨ r₁.1[i]! ≠ sb.C₀[i]!) →
          ∀ pIdx ∈ g.areaParents[i]!.toList, pIdx < cur ∨ heap.Has pIdx) →
        (∀ i < cur, opaq[area[i]!]! = false → p.family[area[i]!]! ≠ .none →
          (spChanged area[i]! ∨ ∃ u, AreaProof.TSp p opaq area[i]! u ∧ spChanged u) →
          ∀ pIdx ∈ g.spineParents[i]!.toList, pIdx < cur ∨ heap.Has pIdx) →
        ((aux.rootsA.toList.map (rdCOv posA ov sb.C₀ tb.cost)).sum : _root_.Int) =
          (sb.roots₀ : _root_.Int) + dRoots →
        ((aux.storedA.toList.map (rdIOv posA ov sb.I₀ tb.inl)).sum : _root_.Int) =
          (sb.base₀ : _root_.Int) + dBase →
        ((chosen.map (rdIOv posA ov sb.I₀ tb.inl)).sum : _root_.Int) =
          (sb.entries₀ : _root_.Int) + dEntries →
        inlM = rdIOv posA ov sb.I₀ tb.inl m →
        (guardOK = true → ∀ i < area.size, opaq[area[i]!]! = true →
          (i < cur ∨ ¬ heap.Has i) →
          tGuardOv p tb w posA ov sb.C₀ sb.I₀ sb.S₀ area[i]! = true) →
        Inv { cur, heap, ov, dRoots, dBase, dEntries, inlM, guardOK, aborted } :=
      fun _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    -- Helper: `rd*Ov` at `u` from `rdRow`
    have hrdOv_in : ∀ (ov : Std.HashMap Nat (Nat × Nat × Nat × Nat)) (i : Nat), i < area.size →
        rdCOv posA ov sb.C₀ tb.cost area[i]! = (rdRow ov i).1 ∧
        rdIOv posA ov sb.I₀ tb.inl area[i]! = (rdRow ov i).2.1 ∧
        rdSOv posA ov sb.S₀ tb.sides area[i]! = (rdRow ov i).2.2.1 ∧
        rdBOv posA ov sb.B₀ tb.below area[i]! = (rdRow ov i).2.2.2 := by
      intro ov i hi
      have hp := hpos_in area[i]! i hi rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold rdCOv rdRow; rw [hp, hC0_sz]; simp only [Nat.add_sub_cancel, hi, decide_true]; cases ov[i]? <;> rfl
      · unfold rdIOv rdRow; rw [hp, hI0_sz]; simp only [Nat.add_sub_cancel, hi, decide_true]; cases ov[i]? <;> rfl
      · unfold rdSOv rdRow; rw [hp, hS0_sz]; simp only [Nat.add_sub_cancel, hi, decide_true]; cases ov[i]? <;> rfl
      · unfold rdBOv rdRow; rw [hp, hB0_sz]; simp only [Nat.add_sub_cancel, hi, decide_true]; cases ov[i]? <;> rfl
    have hrdOv_out : ∀ (ov : Std.HashMap Nat (Nat × Nat × Nat × Nat)) (u : Nat), ¬ AreaProof.InA area u →
        rdCOv posA ov sb.C₀ tb.cost u = rdA posA r₁.1 tb.cost u ∧
        rdIOv posA ov sb.I₀ tb.inl u = rdA posA r₁.2.1 tb.inl u ∧
        rdSOv posA ov sb.S₀ tb.sides u = rdA posA r₁.2.2.1 tb.sides u ∧
        rdBOv posA ov sb.B₀ tb.below u = rdA posA r₁.2.2.2 tb.below u := by
      intro ov u hout
      have hq0 : posA[u]! = 0 := by
        cases hq : posA[u]! with
        | zero => rfl
        | succ k =>
          exfalso
          have hnz : posA[u]! ≠ 0 := by omega
          obtain ⟨hlt, heq⟩ := hpos_lt u hnz
          exact hout ⟨posA[u]! - 1, hlt, heq⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [rdCOv, rdIOv, rdSOv, rdBOv, rdA, hq0]
    -- Gap lemma: if no heap element lies in `[st.cur, lim)`, every `i ∈ [st.cur, lim)` is unchanged
    have hgap : ∀ (st : PropState) (lim : Nat), Inv st → st.cur ≤ lim → lim ≤ area.size →
        (∀ x, st.heap.Has x → ¬ (st.cur ≤ x ∧ x < lim)) →
        ∀ i, st.cur ≤ i → i < lim →
          i ≠ j ∧
          (r₁.1[i]!, r₁.2.1[i]!, r₁.2.2.1[i]!, r₁.2.2.2[i]!) = (sb.C₀[i]!, sb.I₀[i]!, sb.S₀[i]!, sb.B₀[i]!) ∧
          (∀ u, AreaProof.TSp p opaq area[i]! u → ¬ spChanged u) := by
      intro st lim hinv hcl hls hno
      obtain ⟨_, _, _, _, _, hj_cov, hap_cov, hsp_cov, _, _, _, _, _⟩ := hinv
      intro i
      induction i using Nat.strongRecOn with
      | _ i ih =>
        intro hci hil
        have hi : i < area.size := by omega
        have hnot_j : i ≠ j := by
          intro heq
          subst heq
          rcases hj_cov with hlt | hhas
          · omega
          · exact hno j hhas ⟨hci, hil⟩
        -- Prove no node on `area[i]!`'s truncated spine changed
        have htsp_clean : ∀ u, AreaProof.TSp p opaq area[i]! u → ¬ spChanged u := by
          intro u htu
          cases htu with
          | one hf hs ho =>
            intro hchg
            by_cases hin : AreaProof.InA area (AreaProof.nx p area[i]!)
            · obtain ⟨iu, hiu_lt, hiu_eq⟩ := hin
              have hnx_lt : AreaProof.nx p area[i]! < area[i]! := AreaProof.nx_lt hDag hfam (hareaLt i hi) hf
              have hiu_lt_i : iu < i := (AreaProof.strictInc_lt_iff hinc hiu_lt hi).mp (by rwa [hiu_eq])
              by_cases hiu_cur : iu < st.cur
              · have hsp_mem : i ∈ g.spineParents[iu]!.toList :=
                  hg.sp_next iu hiu_lt i hi (by rwa [hiu_eq]) hf (by rwa [hiu_eq]) hiu_eq.symm
                have hfam_iu : p.family[area[iu]!]! ≠ .none := by rw [hiu_eq, hs]; exact hf
                rcases hsp_cov iu hiu_cur (by rwa [hiu_eq]) hfam_iu (Or.inl (by rwa [hiu_eq])) i hsp_mem with h1 | h2
                · omega
                · exact hno i h2 ⟨hci, hil⟩
              · obtain ⟨hneq, heq, _⟩ := ih iu hiu_lt_i (by omega) (by omega)
                simp only [Prod.mk.injEq] at heq
                rcases hchg with hcm | hcs | hcb
                · have : iu = j := by
                    have h1 := hpos_in (AreaProof.nx p area[i]!) iu hiu_lt hiu_eq
                    rw [hcm] at h1
                    have h2 := hpos_in m j hj_lt' hjm
                    omega
                  exact hneq this
                · rw [← hiu_eq, (hrd1 iu hiu_lt).2.2.1, (hrd0 iu hiu_lt).2.2.1] at hcs
                  exact hcs heq.2.2.1
                · rw [← hiu_eq, (hrd1 iu hiu_lt).2.2.2, (hrd0 iu hiu_lt).2.2.2] at hcb
                  exact hcb heq.2.2.2
            · rcases hchg with hcm | hcs | hcb
              · exact hin ⟨j, hj_lt', by rw [hjm, hcm]⟩
              · rw [AreaProof.rdA_out hpos _ _ hin, AreaProof.rdA_out hpos _ _ hin] at hcs
                exact hcs rfl
              · rw [AreaProof.rdA_out hpos _ _ hin, AreaProof.rdA_out hpos _ _ hin] at hcb
                exact hcb rfl
          | step hf hs ho hrest =>
            intro hchg
            by_cases hin : AreaProof.InA area (AreaProof.nx p area[i]!)
            · obtain ⟨iw, hiw_lt, hiw_eq⟩ := hin
              have hnx_lt : AreaProof.nx p area[i]! < area[i]! := AreaProof.nx_lt hDag hfam (hareaLt i hi) hf
              have hiw_lt_i : iw < i := (AreaProof.strictInc_lt_iff hinc hiw_lt hi).mp (by rwa [hiw_eq])
              by_cases hiw_cur : iw < st.cur
              · have hsp_mem : i ∈ g.spineParents[iw]!.toList :=
                  hg.sp_next iw hiw_lt i hi (by rwa [hiw_eq]) hf (by rwa [hiw_eq]) hiw_eq.symm
                have hfam_iw : p.family[area[iw]!]! ≠ .none := by rw [hiw_eq, hs]; exact hf
                rcases hsp_cov iw hiw_cur (by rwa [hiw_eq]) hfam_iw
                    (Or.inr ⟨u, by rwa [hiw_eq], hchg⟩) i hsp_mem with h1 | h2
                · omega
                · exact hno i h2 ⟨hci, hil⟩
              · obtain ⟨_, _, hclean⟩ := ih iw hiw_lt_i (by omega) (by omega)
                exact hclean u (by rwa [hiw_eq]) hchg
            · have hin_u : ¬ AreaProof.InA area u := fun hu =>
                hin (AreaProof.TSp_area hDag hfam hclose
                  (Nat.lt_trans (AreaProof.nx_lt hDag hfam (hareaLt i hi) hf) (hareaLt i hi)) hrest hu)
              rcases hchg with hcm | hcs | hcb
              · exact hin_u ⟨j, hj_lt', by rw [hjm, hcm]⟩
              · rw [AreaProof.rdA_out hpos _ _ hin_u, AreaProof.rdA_out hpos _ _ hin_u] at hcs
                exact hcs rfl
              · rw [AreaProof.rdA_out hpos _ _ hin_u, AreaProof.rdA_out hpos _ _ hin_u] at hcb
                exact hcb rfl
        -- Now prove `r₁` and `r₀` agree at `area[i]!` via `tRow_congrS`
        have hrow_eq : (r₁.1[i]!, r₁.2.1[i]!, r₁.2.2.1[i]!, r₁.2.2.2[i]!) =
            (sb.C₀[i]!, sb.I₀[i]!, sb.S₀[i]!, sb.B₀[i]!) := by
          have hr1t := hrows1 area[i]! (hareaLt i hi)
          have hr0t := hrows0 area[i]! (hareaLt i hi)
          unfold AreaProof.TRow at hr1t hr0t
          obtain ⟨c1, i1, s1, b1⟩ := hrd1 i hi
          obtain ⟨c0, i0, s0, b0⟩ := hrd0 i hi
          rw [c1, i1, s1, b1] at hr1t
          rw [c0, i0, s0, b0] at hr0t
          rw [hr1t, hr0t]
          apply AreaProof.tRow_congrS hDag hfam (hareaLt i hi)
            (fun u => u < area[i]! ∧ rdA posA r₁.1 tb.cost u = rdA posA r₀.1 tb.cost u)
            (fun u => AreaProof.TSp p opaq area[i]! u)
          · intro u hu; exact hu.2
          · intro u hu
            have hnc := htsp_clean u hu
            have hnu : u ≠ m := fun h => hnc (Or.inl h)
            have hns : rdA posA r₁.2.2.1 tb.sides u = rdA posA r₀.2.2.1 tb.sides u :=
              Classical.byContradiction fun h => hnc (Or.inr (Or.inl h))
            have hnb : rdA posA r₁.2.2.2 tb.below u = rdA posA r₀.2.2.2 tb.below u :=
              Classical.byContradiction fun h => hnc (Or.inr (Or.inr h))
            refine ⟨hns, hnb, ?_⟩
            rw [← avOv_eq_avA posA sb.fl₀ j (by rw [hfl0_sz]; exact hj_lt')]
            unfold avOv avA
            dsimp only
            by_cases hqu : posA[u]! = 0
            · simp [hqu]
            · have hneq : posA[u]! - 1 ≠ j := by
                intro heq
                obtain ⟨_, hua⟩ := hpos_lt u hqu
                rw [heq, hjm] at hua
                exact hnu hua.symm
              rw [beq_eq_false_iff_ne.mpr hneq, Bool.false_or]
          · intro c hc
            refine ⟨hDag.child_lt (hareaLt i hi) hc, ?_⟩
            by_cases hinc_c : AreaProof.InA area c
            · obtain ⟨ic, hic_lt, hic_eq⟩ := hinc_c
              have hic_lt_i : ic < i :=
                (AreaProof.strictInc_lt_iff hinc hic_lt hi).mp (by rw [hic_eq]; exact hDag.child_lt (hareaLt i hi) hc)
              rw [← hic_eq, (hrd1 ic hic_lt).1, (hrd0 ic hic_lt).1]
              by_cases hoc : opaq[area[ic]!]! = true
              · exact hopaq_C ic hic_lt hoc
              · have hoc' : opaq[area[ic]!]! = false := by simpa using hoc
                by_cases hic_cur : ic < st.cur
                · exact Classical.byContradiction fun hne => by
                    have hmem : i ∈ g.areaParents[ic]!.toList :=
                      hg.ap_child ic hic_lt i hi hoc' (by rwa [hic_eq])
                    rcases hap_cov ic hic_cur hoc' (Or.inr hne) i hmem with h1 | h2
                    · omega
                    · exact hno i h2 ⟨hci, hil⟩
                · exact ((ih ic hic_lt_i (by omega) (by omega)).2.1 |> fun e => by
                    simp only [Prod.mk.injEq] at e; exact e.1)
            · rw [AreaProof.rdA_out hpos _ _ hinc_c, AreaProof.rdA_out hpos _ _ hinc_c]
          · intro hf hs ho; exact .one hf hs ho
          · intro hf
            refine ⟨AreaProof.ttail_lt hDag hfam hT area[i]! (hareaLt i hi) hf, ?_⟩
            by_cases hint : AreaProof.InA area tb.tTail[area[i]!]!
            · obtain ⟨it, hit_lt, hit_eq⟩ := hint
              have hit_lt_i : it < i :=
                (AreaProof.strictInc_lt_iff hinc hit_lt hi).mp
                  (by rw [hit_eq]; exact AreaProof.ttail_lt hDag hfam hT area[i]! (hareaLt i hi) hf)
              rw [← hit_eq, (hrd1 it hit_lt).1, (hrd0 it hit_lt).1]
              by_cases hot : opaq[area[it]!]! = true
              · exact hopaq_C it hit_lt hot
              · have hot' : opaq[area[it]!]! = false := by simpa using hot
                by_cases hit_cur : it < st.cur
                · exact Classical.byContradiction fun hne => by
                    have hmem : i ∈ g.areaParents[it]!.toList :=
                      hg.ap_tail it hit_lt i hi hot' hf hit_eq.symm
                    rcases hap_cov it hit_cur hot' (Or.inr hne) i hmem with h1 | h2
                    · omega
                    · exact hno i h2 ⟨hci, hil⟩
                · exact ((ih it hit_lt_i (by omega) (by omega)).2.1 |> fun e => by
                    simp only [Prod.mk.injEq] at e; exact e.1)
            · rw [AreaProof.rdA_out hpos _ _ hint, AreaProof.rdA_out hpos _ _ hint]
          · intro u hu hb
            obtain ⟨a1, a2, a3⟩ := AreaProof.TSp.lt_fam hDag hfam (hareaLt i hi) hu
            obtain ⟨a, _⟩ := AreaProof.tLink hDag hfam hrows1 u (Nat.lt_trans a1 (hareaLt i hi))
              (by rw [a2]; exact a3) hb
            exact hu.trans a
          · rw [← avOv_eq_avA posA sb.fl₀ j (by rw [hfl0_sz]; exact hj_lt')]
            unfold avOv avA
            dsimp only
            have hp := hpos_in area[i]! i hi rfl
            rw [hp]
            simp [hnot_j]
        exact ⟨hnot_j, hrow_eq, htsp_clean⟩
    -- Inductive preservation of `Inv` through `propagateAux`
    have hprop : ∀ (fuel : Nat) (st : PropState), Inv st →
        let fin := propagateAux p opaq tb w area posA g sb j (area.size / 4 + 64) fuel st
        fin.aborted = false →
        (∀ i < area.size, rdRow fin.ov i = (r₁.1[i]!, r₁.2.1[i]!, r₁.2.2.1[i]!, r₁.2.2.2[i]!)) ∧
        ((aux.rootsA.toList.map (rdCOv posA fin.ov sb.C₀ tb.cost)).sum : _root_.Int) =
          (sb.roots₀ : _root_.Int) + fin.dRoots ∧
        ((aux.storedA.toList.map (rdIOv posA fin.ov sb.I₀ tb.inl)).sum : _root_.Int) =
          (sb.base₀ : _root_.Int) + fin.dBase ∧
        ((chosen.map (rdIOv posA fin.ov sb.I₀ tb.inl)).sum : _root_.Int) =
          (sb.entries₀ : _root_.Int) + fin.dEntries ∧
        fin.inlM = rdIOv posA fin.ov sb.I₀ tb.inl m ∧
        (fin.guardOK = true → ∀ i < area.size, opaq[area[i]!]! = true →
          tGuardOv p tb w posA fin.ov sb.C₀ sb.I₀ sb.S₀ area[i]! = true) := by
      intro fuel
      induction fuel with
      | zero =>
        intro st _
        dsimp only
        intro hab
        simp [propagateAux] at hab
      | succ fuel ih =>
        intro st hinv
        dsimp only
        intro hab
        unfold propagateAux at hab ⊢
        cases hpop : st.heap.popNext st.cur with
        | none =>
          have hnone := PHeap.popNext_none st.cur st.heap hpop
          have hno : ∀ x, st.heap.Has x → ¬ (st.cur ≤ x ∧ x < area.size) := by
            intro x hx ⟨h1, _⟩; have := hnone x hx; omega
          have ⟨hcur_le, _, _, hsettled, hnone_ov, _, _, _, hsumR, hsumB, hsumE, hinlM, hgrd⟩ := hinv
          refine ⟨?_, hsumR, hsumB, hsumE, hinlM, ?_⟩
          · intro i hi
            by_cases hic : i < st.cur
            · exact hsettled i hic
            · obtain ⟨_, heq, _⟩ := hgap st area.size hinv hcur_le (Nat.le_refl _) hno i (by omega) hi
              have hovn := hnone_ov i (by omega) hi
              simp only [rdRow, hovn, heq]
          · intro hgok i hi ho
            apply hgrd hgok i hi ho
            by_cases hic : i < st.cur
            · exact Or.inl hic
            · exact Or.inr fun hhas => by have := hnone i hhas; omega
        | some vh =>
          obtain ⟨v, heap'⟩ := vh
          simp only [hpop] at hab ⊢
          split at hab
          · simp at hab
          · rename_i hnot_big
            rw [ite_eq_right hnot_big]
            have ⟨hcur_le, hwf, hbound, hsettled, hnone_ov, hj_cov, hap_cov, hsp_cov,
              hsumR, hsumB, hsumE, hinlM, hgrd⟩ := hinv
            obtain ⟨hwf', hcv, hmv, hmin, hrem, hsub⟩ :=
              PHeap.popNext_some st.cur st.heap hwf hpop
            have hv_lt : v < area.size := hbound v hmv
            have hno_gap : ∀ x, st.heap.Has x → ¬ (st.cur ≤ x ∧ x < v) := by
              intro x hx ⟨h1, h2⟩
              have := hmin x hx h1
              omega
            -- Every `i < v` is now settled in `st.ov`!
            have hlt_v : ∀ i < v, rdRow st.ov i = (r₁.1[i]!, r₁.2.1[i]!, r₁.2.2.1[i]!, r₁.2.2.2[i]!) := by
              intro i hi
              by_cases hic : i < st.cur
              · exact hsettled i hic
              · obtain ⟨_, heq, _⟩ := hgap st v hinv hcv (Nat.le_of_lt hv_lt) hno_gap i (by omega) hi
                have hovn := hnone_ov i (by omega) (by omega)
                simp only [rdRow, hovn, heq]
            -- So `tRowOv` at `area[v]!` computes the exact `r₁` row at `v`!
            have hrow_v : tRowOv p opaq tb w posA sb.fl₀ j st.ov sb.C₀ sb.S₀ sb.B₀ area[v]! =
                (r₁.1[v]!, r₁.2.1[v]!, r₁.2.2.1[v]!, r₁.2.2.2[v]!) := by
              rw [tRowOv_eq]
              have hr1v := hrows1 area[v]! (hareaLt v hv_lt)
              unfold AreaProof.TRow at hr1v
              obtain ⟨c1, i1, s1, b1⟩ := hrd1 v hv_lt
              rw [c1, i1, s1, b1] at hr1v
              rw [hr1v]
              apply AreaProof.tRow_congrS hDag hfam (hareaLt v hv_lt)
                (fun u => u < area[v]!) (fun u => u < area[v]!)
              · intro u hu
                by_cases hinu : AreaProof.InA area u
                · obtain ⟨iu, hiu_lt, hiu_eq⟩ := hinu
                  have hiu_v : iu < v := (AreaProof.strictInc_lt_iff hinc hiu_lt hv_lt).mp (by rwa [hiu_eq])
                  rw [← hiu_eq, (hrdOv_in st.ov iu hiu_lt).1, hlt_v iu hiu_v, (hrd1 iu hiu_lt).1]
                · exact (hrdOv_out st.ov u hinu).1
              · intro u hu
                have hav : avOv posA sb.fl₀ j u = avA posA fl₁ u :=
                  avOv_eq_avA posA sb.fl₀ j (by rw [hfl0_sz]; exact hj_lt') u
                by_cases hinu : AreaProof.InA area u
                · obtain ⟨iu, hiu_lt, hiu_eq⟩ := hinu
                  have hiu_v : iu < v := (AreaProof.strictInc_lt_iff hinc hiu_lt hv_lt).mp (by rwa [hiu_eq])
                  rw [← hiu_eq, (hrdOv_in st.ov iu hiu_lt).2.2.1, (hrdOv_in st.ov iu hiu_lt).2.2.2,
                    hlt_v iu hiu_v, (hrd1 iu hiu_lt).2.2.1, (hrd1 iu hiu_lt).2.2.2]
                  exact ⟨rfl, rfl, by rwa [hiu_eq]⟩
                · exact ⟨(hrdOv_out st.ov u hinu).2.2.1, (hrdOv_out st.ov u hinu).2.2.2, hav⟩
              · intro c hc; exact hDag.child_lt (hareaLt v hv_lt) hc
              · intro hf _ _; exact AreaProof.nx_lt hDag hfam (hareaLt v hv_lt) hf
              · intro hf; exact AreaProof.ttail_lt hDag hfam hT area[v]! (hareaLt v hv_lt) hf
              · intro u hu hb
                have hbe : rdBOv posA st.ov sb.B₀ tb.below u = rdA posA r₁.2.2.2 tb.below u := by
                  by_cases hinu : AreaProof.InA area u
                  · obtain ⟨iu, hiu_lt, hiu_eq⟩ := hinu
                    have hiu_v : iu < v := (AreaProof.strictInc_lt_iff hinc hiu_lt hv_lt).mp (by rwa [hiu_eq])
                    rw [← hiu_eq, (hrdOv_in st.ov iu hiu_lt).2.2.2, hlt_v iu hiu_v, (hrd1 iu hiu_lt).2.2.2]
                  · exact (hrdOv_out st.ov u hinu).2.2.2
                rw [hbe] at hb
                have := AreaProof.tLinkLt hDag hfam u (Nat.lt_trans hu (hareaLt v hv_lt))
                  (fun z hz => hrows1 z (Nat.lt_of_le_of_lt hz (Nat.lt_trans hu (hareaLt v hv_lt)))) hb
                rw [hbe]
                exact Nat.lt_trans this hu
              · exact avOv_eq_avA posA sb.fl₀ j (by rw [hfl0_sz]; exact hj_lt') area[v]!
            rw [hrow_v] at hab ⊢
            let c := r₁.1[v]!
            let inl := r₁.2.1[v]!
            let s := r₁.2.2.1[v]!
            let b := r₁.2.2.2[v]!
            let c₀ := sb.C₀[v]!
            let inl₀ := sb.I₀[v]!
            let s₀ := sb.S₀[v]!
            let b₀ := sb.B₀[v]!
            let changed := (c != c₀ || inl != inl₀ || s != s₀ || b != b₀)
            let ov' := if changed then st.ov.insert v (c, inl, s, b) else st.ov
            let heap'' :=
              if opaq[area[v]!]! then heap'
              else if v == j || c != c₀ then heap'.insertArr g.areaParents[v]!
              else if p.family[area[v]!]! != .none then heap'.insertArr g.spineParents[v]!
              else heap'
            have hch_false : changed ≠ true → c = c₀ ∧ inl = inl₀ ∧ s = s₀ ∧ b = b₀ := by
              intro hch
              by_cases h1 : c = c₀ <;> by_cases h2 : inl = inl₀ <;>
                by_cases h3 : s = s₀ <;> by_cases h4 : b = b₀ <;>
                simp [changed, h1, h2, h3, h4] at hch ⊢
            -- Show `ov'` agrees with `st.ov` off `v`, and equals `(c, inl, s, b)` at `v`
            have hov'_v : rdRow ov' v = (c, inl, s, b) := by
              have hvn : st.ov[v]? = none := hnone_ov v hcv hv_lt
              by_cases hch : changed = true
              · simp [rdRow, ov', hch]
              · have hch' := hch_false hch
                simp [rdRow, ov', hch, hvn, hch'.1, hch'.2.1, hch'.2.2.1, hch'.2.2.2, c₀, inl₀, s₀, b₀]
            have hov'_ne : ∀ i, i ≠ v → ov'[i]? = st.ov[i]? := by
              intro i hine
              by_cases hch : changed = true
              · simp [ov', hch, Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr (Ne.symm hine)]
              · simp [ov', hch]
            have hheap''_has : ∀ x, heap'.Has x → heap''.Has x := by
              intro x hx
              dsimp only [heap'']
              split
              · exact hx
              · split
                · exact (PHeap.has_insertArr heap' g.areaParents[v]! x).mpr (Or.inl hx)
                · split
                  · exact (PHeap.has_insertArr heap' g.spineParents[v]! x).mpr (Or.inl hx)
                  · exact hx
            have hcov_lift : ∀ x, x < st.cur ∨ st.heap.Has x → x < v + 1 ∨ heap''.Has x := by
              intro x hx
              rcases hx with hlt | hhas
              · exact Or.inl (by omega)
              · by_cases hcx : st.cur ≤ x
                · rcases hrem x hhas hcx with rfl | h'
                  · exact Or.inl (by omega)
                  · exact Or.inr (hheap''_has x h')
                · exact Or.inl (by omega)
            -- Now prove `Inv` for the next state and apply `ih`!
            have hinv' : Inv
              { cur := v + 1, heap := heap'', ov := ov',
                dRoots := if changed && g.rootMult[v]! != 0 then
                  st.dRoots + (g.rootMult[v]! : _root_.Int) * ((c : _root_.Int) - (c₀ : _root_.Int))
                  else st.dRoots,
                dBase := if changed && opaq[area[v]!]! then
                  st.dBase + ((inl : _root_.Int) - (inl₀ : _root_.Int))
                  else st.dBase,
                dEntries := if changed && sb.fl₀[v]! then
                  st.dEntries + ((inl : _root_.Int) - (inl₀ : _root_.Int))
                  else st.dEntries,
                inlM := if v == j then inl else st.inlM,
                guardOK := if opaq[area[v]!]! then
                  st.guardOK && tGuardOv p tb w posA ov' sb.C₀ sb.I₀ sb.S₀ area[v]!
                  else st.guardOK,
                aborted := false } := by
              clear hab hrow_v
              apply mkInv
              -- 0. v + 1 ≤ area.size
              · exact hv_lt
              -- 1. heap''.WF
              · dsimp only [heap'']
                split
                · exact hwf'
                · split
                  · exact PHeap.wf_insertArr hwf' _
                  · split
                    · exact PHeap.wf_insertArr hwf' _
                    · exact hwf'
              -- 2. heap'' elements < area.size
              · intro x hx
                dsimp only [heap''] at hx
                split at hx
                · exact hbound x (hsub x hx)
                · split at hx
                  · rcases (PHeap.has_insertArr _ _ _).mp hx with h1 | h2
                    · exact hbound x (hsub x h1)
                    · exact (hg.ap_gt v hv_lt x h2).2
                  · split at hx
                    · rcases (PHeap.has_insertArr _ _ _).mp hx with h1 | h2
                      · exact hbound x (hsub x h1)
                      · exact (hg.sp_gt v hv_lt x h2).2
                    · exact hbound x (hsub x hx)
              -- 3. settled < v + 1
              · intro i hi
                by_cases hiv : i = v
                · subst hiv; exact hov'_v
                · have hne := hov'_ne i hiv
                  simp only [rdRow, hne]
                  exact hlt_v i (by omega)
              -- 4. ov' none for i ≥ v + 1
              · intro i hiv hi
                rw [hov'_ne i (by omega)]
                exact hnone_ov i (by omega) hi
              -- 5. j < v + 1 ∨ heap''.Has j
              · exact hcov_lift j hj_cov
              -- 6. areaParents coverage for i < v + 1
              · intro i hi ho hchg pIdx hpIdx
                by_cases hic : i < st.cur
                · exact hcov_lift pIdx (hap_cov i hic ho hchg pIdx hpIdx)
                · by_cases hiv : i = v
                  · cases hiv
                    have hcond : (v == j || c != c₀) = true := by
                      rcases hchg with h | h
                      · simp [h]
                      · simp [c, c₀, h]
                    dsimp only [heap'']
                    simp only [ho, Bool.false_eq_true, ↓reduceIte, hcond]
                    exact Or.inr ((PHeap.has_insertArr _ _ _).mpr (Or.inr hpIdx))
                  · exfalso
                    obtain ⟨hneq, heq, _⟩ := hgap st v hinv hcv (Nat.le_of_lt hv_lt) hno_gap i (by omega) (by omega)
                    simp only [Prod.mk.injEq] at heq
                    rcases hchg with rfl | hne
                    · exact hneq rfl
                    · exact hne heq.1
              -- 7. spineParents coverage for i < v + 1
              · intro i hi ho hfn hchg pIdx hpIdx
                by_cases hic : i < st.cur
                · exact hcov_lift pIdx (hsp_cov i hic ho hfn hchg pIdx hpIdx)
                · by_cases hiv : i = v
                  · cases hiv
                    have hfn' : (p.family[area[v]!]! != Exact.Family.none) = true :=
                      (family_bne_iff _ _).mpr hfn
                    dsimp only [heap'']
                    simp only [ho, Bool.false_eq_true, hfn', ↓reduceIte]
                    split
                    · exact Or.inr ((PHeap.has_insertArr _ _ _).mpr (Or.inr (hg.sp_sub_ap v hv_lt pIdx hpIdx)))
                    · exact Or.inr ((PHeap.has_insertArr _ _ _).mpr (Or.inr hpIdx))
                  · exfalso
                    obtain ⟨hneq, heq, hclean⟩ := hgap st v hinv hcv (Nat.le_of_lt hv_lt) hno_gap i (by omega) (by omega)
                    simp only [Prod.mk.injEq] at heq
                    rcases hchg with hself | ⟨u, htu, huchg⟩
                    · rcases hself with hcm | hcs | hcb
                      · have : i = j := by
                          have h1 := hpos_in area[i]! i (by omega) rfl
                          rw [hcm] at h1
                          have h2 := hpos_in m j hj_lt' hjm
                          omega
                        exact hneq this
                      · rw [(hrd1 i (by omega)).2.2.1, (hrd0 i (by omega)).2.2.1] at hcs
                        exact hcs heq.2.2.1
                      · rw [(hrd1 i (by omega)).2.2.2, (hrd0 i (by omega)).2.2.2] at hcb
                        exact hcb heq.2.2.2
                    · exact hclean u htu huchg
              -- 8. rootsA sum invariant
              · have hother : ∀ y ∈ aux.rootsA.toList, y ≠ area[v]! →
                    rdCOv posA ov' sb.C₀ tb.cost y = rdCOv posA st.ov sb.C₀ tb.cost y := by
                  intro y _ hy
                  unfold rdCOv
                  by_cases hqy : posA[y]! = 0
                  · simp [hqy]
                  · have hne : posA[y]! - 1 ≠ v := by
                      intro heq
                      obtain ⟨_, hya⟩ := hpos_lt y hqy
                      rw [heq] at hya
                      exact hy hya.symm
                    simp [hqy, hov'_ne _ hne]
                rw [sum_map_update_int aux.rootsA.toList (rdCOv posA st.ov sb.C₀ tb.cost)
                  (rdCOv posA ov' sb.C₀ tb.cost) area[v]! hother, hsumR, ← hg.rm_eq v hv_lt]
                have hov_old : rdCOv posA st.ov sb.C₀ tb.cost area[v]! = c₀ := by
                  rw [(hrdOv_in st.ov v hv_lt).1]
                  simp [rdRow, hnone_ov v hcv hv_lt, c₀]
                have hov_new : rdCOv posA ov' sb.C₀ tb.cost area[v]! = c := by
                  rw [(hrdOv_in ov' v hv_lt).1, hov'_v]
                rw [hov_old, hov_new]
                by_cases hch : changed = true
                · by_cases hrm0 : g.rootMult[v]! = 0
                  · simp [hch, hrm0]
                  · simp [hch, hrm0]; omega
                · have hc_eq : c = c₀ := (hch_false hch).1
                  simp [hch, hc_eq]
              -- 9. storedA sum invariant
              · have hother : ∀ y ∈ aux.storedA.toList, y ≠ area[v]! →
                    rdIOv posA ov' sb.I₀ tb.inl y = rdIOv posA st.ov sb.I₀ tb.inl y := by
                  intro y _ hy
                  unfold rdIOv
                  by_cases hqy : posA[y]! = 0
                  · simp [hqy]
                  · have hne : posA[y]! - 1 ≠ v := by
                      intro heq
                      obtain ⟨_, hya⟩ := hpos_lt y hqy
                      rw [heq] at hya
                      exact hy hya.symm
                    simp [hqy, hov'_ne _ hne]
                rw [sum_map_update_int aux.storedA.toList (rdIOv posA st.ov sb.I₀ tb.inl)
                  (rdIOv posA ov' sb.I₀ tb.inl) area[v]! hother, hsumB]
                have hnd_area : area.toList.Nodup :=
                  (AreaProof.strictInc_pairwise hinc).imp Nat.ne_of_lt
                have hcnt_st : aux.storedA.toList.count area[v]! = if opaq[area[v]!]! then 1 else 0 := by
                  rw [hstoredA, Array.toList_filter]
                  have hnd_f : (area.toList.filter (opaq[·]!)).Nodup := hnd_area.filter _
                  by_cases ho : opaq[area[v]!]! = true
                  · simp only [ho, ite_true]
                    have hmem : area[v]! ∈ area.toList.filter (opaq[·]!) :=
                      List.mem_filter.mpr ⟨LocalSearch.mem_of_getElem! hv_lt, ho⟩
                    exact count_eq_one_of_nodup_mem hnd_f hmem
                  · simp only [ho]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    apply List.count_eq_zero.mpr
                    intro hmem
                    exact ho (List.mem_filter.mp hmem).2
                have hov_old : rdIOv posA st.ov sb.I₀ tb.inl area[v]! = inl₀ := by
                  rw [(hrdOv_in st.ov v hv_lt).2.1]
                  simp [rdRow, hnone_ov v hcv hv_lt, inl₀]
                have hov_new : rdIOv posA ov' sb.I₀ tb.inl area[v]! = inl := by
                  rw [(hrdOv_in ov' v hv_lt).2.1, hov'_v]
                rw [hcnt_st, hov_old, hov_new]
                by_cases hch : changed = true <;> by_cases ho : opaq[area[v]!]! = true
                · simp [hch, ho, Int.add_assoc]
                · simp [hch, ho]
                · have hi_eq : inl = inl₀ := (hch_false hch).2.1
                  simp [hch, ho, hi_eq]
                · simp [hch, ho]
              -- 10. chosen entries sum invariant
              · have hother : ∀ y ∈ chosen, y ≠ area[v]! →
                    rdIOv posA ov' sb.I₀ tb.inl y = rdIOv posA st.ov sb.I₀ tb.inl y := by
                  intro y _ hy
                  unfold rdIOv
                  by_cases hqy : posA[y]! = 0
                  · simp [hqy]
                  · have hne : posA[y]! - 1 ≠ v := by
                      intro heq
                      obtain ⟨_, hya⟩ := hpos_lt y hqy
                      rw [heq] at hya
                      exact hy hya.symm
                    simp [hqy, hov'_ne _ hne]
                rw [sum_map_update_int chosen (rdIOv posA st.ov sb.I₀ tb.inl)
                  (rdIOv posA ov' sb.I₀ tb.inl) area[v]! hother, hsumE]
                have hfl0_mem : sb.fl₀[v]! = true ↔ area[v]! ∈ chosen := by
                  have hspec := AreaProof.areaFlags_spec area.size posA chosen.toArray v
                  have hfl0_eq : sb.fl₀ = areaFlags area.size posA chosen.toArray := rfl
                  rw [hfl0_eq, hspec]
                  simp only [hv_lt, true_and]
                  constructor
                  · rintro ⟨x, hx, hpx⟩
                    have hnz : posA[x]! ≠ 0 := by omega
                    obtain ⟨_, hxa⟩ := hpos_lt x hnz
                    have : posA[x]! - 1 = v := by omega
                    rw [this] at hxa
                    rwa [hxa]
                  · intro hmem
                    exact ⟨area[v]!, hmem, hpos_in area[v]! v hv_lt rfl⟩
                have hcnt_ch : chosen.count area[v]! = if sb.fl₀[v]! then 1 else 0 := by
                  by_cases hf : sb.fl₀[v]! = true
                  · simp only [hf, ite_true]
                    exact count_eq_one_of_nodup_mem hch_nd (hfl0_mem.mp hf)
                  · simp only [hf]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    apply List.count_eq_zero.mpr
                    intro hmem
                    exact hf (hfl0_mem.mpr hmem)
                have hov_old : rdIOv posA st.ov sb.I₀ tb.inl area[v]! = inl₀ := by
                  rw [(hrdOv_in st.ov v hv_lt).2.1]
                  simp [rdRow, hnone_ov v hcv hv_lt, inl₀]
                have hov_new : rdIOv posA ov' sb.I₀ tb.inl area[v]! = inl := by
                  rw [(hrdOv_in ov' v hv_lt).2.1, hov'_v]
                rw [hcnt_ch, hov_old, hov_new]
                by_cases hch : changed = true <;> by_cases hf : sb.fl₀[v]! = true
                · simp [hch, hf, Int.add_assoc]
                · simp [hch, hf]
                · have hi_eq : inl = inl₀ := (hch_false hch).2.1
                  simp [hch, hf, hi_eq]
                · simp [hch, hf]
              -- 11. inlM invariant
              · by_cases hvj : v = j
                · simp only [hvj, beq_self_eq_true, ↓reduceIte]
                  rw [← hvj] at hjm
                  rw [← hjm, (hrdOv_in ov' v hv_lt).2.1, hov'_v]
                · simp only [beq_eq_false_iff_ne.mpr hvj, Bool.false_eq_true, ↓reduceIte]
                  rw [hinlM, ← hjm, (hrdOv_in st.ov j hj_lt').2.1, (hrdOv_in ov' j hj_lt').2.1]
                  simp only [rdRow, hov'_ne j (Ne.symm hvj)]
              -- 12. guardOK invariant
              · intro hgok' i hi ho hi_cov
                have hgok_prev : st.guardOK = true := by
                  by_cases hov : opaq[area[v]!]! = true
                  · simp only [hov, ↓reduceIte, Bool.and_eq_true] at hgok'
                    exact hgok'.1
                  · simp only [hov, Bool.false_eq_true, ↓reduceIte] at hgok'
                    exact hgok'
                by_cases hiv : i = v
                · subst hiv
                  simp only [ho, ↓reduceIte, Bool.and_eq_true] at hgok'
                  exact hgok'.2
                · -- For `i ≠ v`, show `tGuardOv` at `area[i]!` is unchanged between `st.ov` and `ov'`!
                  have hi_prev : i < st.cur ∨ ¬ st.heap.Has i := by
                    by_cases hic : i < st.cur
                    · exact Or.inl hic
                    · refine Or.inr fun hhas => ?_
                      rcases hrem i hhas (by omega) with rfl | h'
                      · exact hiv rfl
                      · rcases hi_cov with hlt | hnhas
                        · exact hno_gap i hhas ⟨by omega, by omega⟩
                        · exact hnhas (hheap''_has i h')
                  have hprev := hgrd hgok_prev i hi ho hi_prev
                  -- Compare `tGuardOv` with `ov'` vs `st.ov` at `area[i]!`
                  have hI_eq : rdIOv posA ov' sb.I₀ tb.inl area[i]! = rdIOv posA st.ov sb.I₀ tb.inl area[i]! := by
                    rw [(hrdOv_in ov' i hi).2.1, (hrdOv_in st.ov i hi).2.1]
                    simp only [rdRow, hov'_ne i hiv]
                  have hS_eq : rdSOv posA ov' sb.S₀ tb.sides area[i]! = rdSOv posA st.ov sb.S₀ tb.sides area[i]! := by
                    rw [(hrdOv_in ov' i hi).2.2.1, (hrdOv_in st.ov i hi).2.2.1]
                    simp only [rdRow, hov'_ne i hiv]
                  unfold tGuardOv at hprev ⊢
                  rw [hI_eq, hS_eq]
                  by_cases hfn : p.family[area[i]!]! = .none
                  · have hfn_beq : (p.family[area[i]!]! == Exact.Family.none) = true :=
                      (family_beq_iff _ _).mpr hfn
                    simp only [hfn_beq, Bool.true_or, Bool.and_true] at hprev ⊢
                    exact hprev
                  · have hC_tl : rdCOv posA ov' sb.C₀ tb.cost tb.tTail[area[i]!]! =
                        rdCOv posA st.ov sb.C₀ tb.cost tb.tTail[area[i]!]! := by
                      unfold rdCOv
                      by_cases hqt : posA[tb.tTail[area[i]!]!]! = 0
                      · simp [hqt]
                      · by_cases htv : posA[tb.tTail[area[i]!]!]! - 1 = v
                        · -- `tb.tTail[area[i]!]! = area[v]!`, so `v < i`!
                          obtain ⟨_, hta⟩ := hpos_lt tb.tTail[area[i]!]! hqt
                          rw [htv] at hta
                          have hlt_vi : v < i :=
                            (AreaProof.strictInc_lt_iff hinc hv_lt hi).mp
                              (by rw [hta]; exact AreaProof.ttail_lt hDag hfam hT area[i]! (hareaLt i hi) hfn)
                          -- So `¬ i < v + 1`, hence `¬ heap''.Has i`!
                          have hnhas_i : ¬ heap''.Has i := by
                            rcases hi_cov with hlt | hn
                            · omega
                            · exact hn
                          -- Hence `c = c₀` (otherwise `v` pushed `areaParents[v] ∋ i`!)
                          have hc_eq : c = c₀ := by
                            by_cases hov : opaq[area[v]!]! = true
                            · exact hopaq_C v hv_lt hov
                            · have hov' : opaq[area[v]!]! = false := by simpa using hov
                              exact Classical.byContradiction fun hne => by
                                have hmem : i ∈ g.areaParents[v]!.toList :=
                                  hg.ap_tail v hv_lt i hi hov' hfn hta.symm
                                have hcond : (v == j || c != c₀) = true := by simp [hne]
                                have : heap''.Has i := by
                                  dsimp only [heap'']
                                  simp only [hov', Bool.false_eq_true, ↓reduceIte, hcond]
                                  exact (PHeap.has_insertArr _ _ _).mpr (Or.inr hmem)
                                exact hnhas_i this
                          have hvn : st.ov[v]? = none := hnone_ov v hcv hv_lt
                          simp only [htv, hC0_sz, hv_lt, decide_true, hvn]
                          by_cases hch : changed = true
                          · simp [ov', hch, hc_eq, c₀]
                          · simp [ov', hch, hvn]
                        · simp [hqt, hov'_ne _ htv]
                    rw [hC_tl]
                    exact hprev
            exact ih _ hinv' hab
    -- Verify initial state satisfies `Inv`
    have hinv0 : Inv
        { cur := 0, heap := .node j [], ov := {}, dRoots := 0, dBase := 0, dEntries := 0,
          inlM := sb.I₀[j]!, guardOK := true, aborted := false } := by
      have hrd0_emp : ∀ u,
          rdCOv posA {} sb.C₀ tb.cost u = rdA posA sb.C₀ tb.cost u ∧
          rdIOv posA {} sb.I₀ tb.inl u = rdA posA sb.I₀ tb.inl u ∧
          rdSOv posA {} sb.S₀ tb.sides u = rdA posA sb.S₀ tb.sides u := by
        intro u
        refine ⟨?_, ?_, ?_⟩ <;> simp [rdCOv, rdIOv, rdSOv, rdA]
      refine ⟨Nat.zero_le _, by trivial, ?_, fun _ h => absurd h (Nat.not_lt_zero _), ?_, Or.inr (Or.inl rfl),
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [PHeap.Has, PHeap.HasList, or_false] at hx
        rw [hx]; exact hj_lt'
      · intro i _ _; simp
      · simp only [Int.add_zero]
        have hfn : rdCOv posA {} sb.C₀ tb.cost = rdA posA sb.C₀ tb.cost :=
          funext fun u => (hrd0_emp u).1
        rw [hfn]
        show ((aux.rootsA.toList.map (fun u => rdA posA sb.C₀ tb.cost u)).sum : _root_.Int) =
          (sumRdAFast posA sb.C₀ tb.cost aux.rootsA : _root_.Int)
        unfold sumRdAFast
        rw [AreaProof.foldl_add_arr, Nat.zero_add]
      · simp only [Int.add_zero]
        have hfn : rdIOv posA {} sb.I₀ tb.inl = rdA posA sb.I₀ tb.inl :=
          funext fun u => (hrd0_emp u).2.1
        rw [hfn]
        show ((aux.storedA.toList.map (fun u => rdA posA sb.I₀ tb.inl u)).sum : _root_.Int) =
          (sumRdAFast posA sb.I₀ tb.inl aux.storedA : _root_.Int)
        unfold sumRdAFast
        rw [AreaProof.foldl_add_arr, Nat.zero_add]
      · simp only [Int.add_zero]
        have hfn : rdIOv posA {} sb.I₀ tb.inl = rdA posA sb.I₀ tb.inl :=
          funext fun u => (hrd0_emp u).2.1
        rw [hfn]
        show ((chosen.map (fun u => rdA posA sb.I₀ tb.inl u)).sum : _root_.Int) =
          (sumRdAFast posA sb.I₀ tb.inl chosen.toArray : _root_.Int)
        unfold sumRdAFast
        rw [AreaProof.foldl_add_arr, Nat.zero_add, List.toList_toArray]
      · rw [← hjm, (hrdOv_in {} j hj_lt').2.1]
        simp [rdRow]
      · intro _ i hi ho _
        have hmem : area[i]! ∈ aux.storedA := by
          rw [hstoredA, ← Array.mem_toList_iff, Array.toList_filter, List.mem_filter]
          exact ⟨LocalSearch.mem_of_getElem! hi, ho⟩
        have hgd0 : aux.storedA.all (tGuardDirect p tb w posA sb.C₀ sb.I₀ sb.S₀) = true := hguard0'
        have hgd : tGuardDirect p tb w posA sb.C₀ sb.I₀ sb.S₀ area[i]! = true :=
          Array.all_eq_true'.mp hgd0 area[i]! hmem
        unfold tGuardOv
        unfold tGuardDirect at hgd
        rw [(hrd0_emp area[i]!).2.1, (hrd0_emp area[i]!).2.2, (hrd0_emp tb.tTail[area[i]!]!).1]
        exact hgd
    -- Combine with the `if st.aborted || !st.guardOK` check
    generalize hfin : propagateAux p opaq tb w area posA g sb j
      (area.size / 4 + 64) (area.size + 1)
      { cur := 0, heap := .node j [], ov := {}, dRoots := 0, dBase := 0, dEntries := 0,
        inlM := sb.I₀[j]!, guardOK := true, aborted := false } = fin
    split
    · rfl
    · rename_i hok_fin
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hok_fin
      have hab_f : fin.aborted = false := by cases h : fin.aborted <;> simp_all
      have hgk_t : fin.guardOK = true := by cases h : fin.guardOK <;> simp_all
      obtain ⟨hall, hsumR, hsumB, hsumE, hinlM, hgrd⟩ := hprop (area.size + 1) _ hinv0 (by rwa [hfin])
      rw [hfin] at hall hsumR hsumB hsumE hinlM hgrd
      -- Every `rd*Ov` on `fin.ov` equals `rdA` on `r₁`!
      have hfin_rd : ∀ u,
          rdCOv posA fin.ov sb.C₀ tb.cost u = rdA posA r₁.1 tb.cost u ∧
          rdIOv posA fin.ov sb.I₀ tb.inl u = rdA posA r₁.2.1 tb.inl u ∧
          rdSOv posA fin.ov sb.S₀ tb.sides u = rdA posA r₁.2.2.1 tb.sides u := by
        intro u
        by_cases hinu : AreaProof.InA area u
        · obtain ⟨iu, hiu_lt, hiu_eq⟩ := hinu
          rw [← hiu_eq]
          obtain ⟨a, b, c, _⟩ := hrdOv_in fin.ov iu hiu_lt
          obtain ⟨a', b', c', _⟩ := hrd1 iu hiu_lt
          rw [a, b, c, a', b', c', hall iu hiu_lt]
          exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨a, b, c, _⟩ := hrdOv_out fin.ov u hinu
          exact ⟨a, b, c⟩
      -- Show `allGuardFast` is true on `r₁`!
      have hallG : allGuardFast p tb w posA r₁.1 r₁.2.1 r₁.2.2.1 aux.storedA = true := by
        unfold allGuardFast
        apply Array.all_eq_true'.mpr
        intro c hc
        have hc' : c ∈ area.toList.filter (opaq[·]!) := by
          rw [← Array.toList_filter, ← hstoredA]
          exact Array.mem_toList_iff.mpr hc
        obtain ⟨hca, hco⟩ := List.mem_filter.mp hc'
        obtain ⟨ic, hic_lt, hic_eq⟩ := AreaProof.inA_iff_mem.mpr hca
        have hgi := hgrd hgk_t ic hic_lt (by rwa [hic_eq])
        rw [hic_eq] at hgi
        unfold tGuardOv at hgi
        unfold tGuardDirect
        rw [(hfin_rd c).2.1, (hfin_rd c).2.2, (hfin_rd tb.tTail[c]!).1] at hgi
        exact hgi
      -- Unfold `phiASet` and equate sums!
      unfold phiASet
      rw [hfl1_eq, ← areaFold_eq_direct]
      change _ = ((if allGuardFast p tb w posA r₁.1 r₁.2.1 r₁.2.2.1 aux.storedA then
            let roots := sumRdAFast posA r₁.1 tb.cost aux.rootsA
            let base := sumRdAFast posA r₁.2.1 tb.inl aux.storedA
            let entries := sumRdAFast posA r₁.2.1 tb.inl (sorted (m :: chosen))
            (aux.K + roots + base + entries, aux.csize + (sorted (m :: chosen)).size)
          else
            match fb () with
            | (cs, posC) => phiEL2 cs posA posC (sorted (m :: chosen)).contains (sorted (m :: chosen))).1 : _root_.Int) -
          (baseline : _root_.Int)
      simp only [hallG, ↓reduceIte]
      have hroots_eq : (sumRdAFast posA r₁.1 tb.cost aux.rootsA : _root_.Int) =
          (sb.roots₀ : _root_.Int) + fin.dRoots := by
        rw [← hsumR]
        have hfn : rdCOv posA fin.ov sb.C₀ tb.cost = rdA posA r₁.1 tb.cost :=
          funext fun u => (hfin_rd u).1
        rw [hfn]
        unfold sumRdAFast
        rw [AreaProof.foldl_add_arr, Nat.zero_add]
      have hbase_eq : (sumRdAFast posA r₁.2.1 tb.inl aux.storedA : _root_.Int) =
          (sb.base₀ : _root_.Int) + fin.dBase := by
        rw [← hsumB]
        have hfn : rdIOv posA fin.ov sb.I₀ tb.inl = rdA posA r₁.2.1 tb.inl :=
          funext fun u => (hfin_rd u).2.1
        rw [hfn]
        unfold sumRdAFast
        rw [AreaProof.foldl_add_arr, Nat.zero_add]
      have hentries_eq : (sumRdAFast posA r₁.2.1 tb.inl (sorted (m :: chosen)) : _root_.Int) =
          (sb.entries₀ : _root_.Int) + fin.dEntries + (fin.inlM : _root_.Int) := by
        rw [← hsumE, hinlM]
        have hfn : rdIOv posA fin.ov sb.I₀ tb.inl = rdA posA r₁.2.1 tb.inl :=
          funext fun u => (hfin_rd u).2.1
        rw [hfn]
        unfold sumRdAFast
        rw [AreaProof.foldl_add_arr, Nat.zero_add]
        have hperm : (sorted (m :: chosen)).toList.Perm (m :: chosen) := by
          simpa [sorted] using List.mergeSort_perm (m :: chosen) (fun a b => decide (a ≤ b))
        rw [AreaProof.sum_perm hperm, List.map_cons, List.sum_cons]
        omega
      simp only [Int.natCast_add]
      rw [hroots_eq, hbase_eq, hentries_eq]
      omega

@[noinline] def runStepTrace (cfg : Config) (ex : Expanded) (stage : UStage)
    (width index : Nat) (parents : Array (Array Nat)) (light : SCtx)
    (members area areaPositions : Array Nat) (base : TBase) (found marks : Array Nat) :
    Except SharingError CompResult :=
  let aux := auxiliary ex stage base area areaPositions found marks
  let eval := phiASet light areaPositions base aux (fun _ => fullContext ex stage members)
  if members.size > cfg.exactLimit && strictInc members then
    let baseline := (eval (fun _ => false) #[]).1
    let cost : Cost := fun selected => ((eval selected.contains selected).1 : _root_.Int) - baseline
    let g := AreaGraph.build stage.up.prep stage.up.opaq base parents area areaPositions aux.rootsA
    let parallel := Parallel.areaParallelGreedy cfg areaPositions.size area.size members.size
    let mkBase := mkStepBase light areaPositions base aux
    let evalCand := fun chosen sb =>
      sparseCandCost light areaPositions base aux (fun _ => fullContext ex stage members)
        g baseline chosen sb
    let rows := Parallel.greedyTableWith parallel cost mkBase evalCand members.toList
    retainedResult stage.slack
      { width, index, exact := false, members, areaSize := area.size, closureSize := found.size,
        rows, evaluations := members.size * (members.size + 1) / 2 + members.size + 1 }
  else
    retainedResult stage.slack
      (traceForArea cfg areaPositions.size width index members area.size found.size eval)

def step (cfg : Config) (limits : Limits) (ex : Expanded) (stage : UStage)
    (width : Nat) (parents : Array (Array Nat)) (base : TBase) (acc : FamilyState)
    (members : Array Nat) : Except SharingError FamilyState := do
  let ((results, states, work), areaPositions, closurePositions) := acc
  let nextStates ← bump states (familyCalls cfg members.size) limits.maxStates .states
  if members.all (fun m => decide (m < ex.dag.size) && !stage.up.opaq[m]!) then
    let area := componentArea stage.up stage.f members
    let areaPositions := setPositions areaPositions area
    if areaOK ex.dag.size stage.up.opaq parents members area areaPositions then
      let (marks, found, stack) := upWalk parents members closurePositions
      if stack.isEmpty && area.all (fun y => marks[y]! != 0) then
        let light := context stage members area
        if localSearchOK light then
          let nextWork ← bump work (familyWork cfg members.size found.size) limits.maxCostEvals .costEvals
          let result ← runStepTrace cfg ex stage width results.size parents light
            members area areaPositions base found marks
          let closurePositions := clearPositions marks found
          return ((results.push result, nextStates, nextWork),
            clearPositions areaPositions area, closurePositions)
        else
          familyStepArea cfg limits ex stage width parents base
            ((results, states, work), clearPositions areaPositions area, clearPositions marks found) members
      else
        familyStepArea cfg limits ex stage width parents base
          ((results, states, work), clearPositions areaPositions area, clearPositions marks found) members
    else
      familyStepArea cfg limits ex stage width parents base
        ((results, states, work), clearPositions areaPositions area, closurePositions) members
  else
    familyStepArea cfg limits ex stage width parents base
      ((results, states, work), areaPositions, closurePositions) members

theorem step_eq_area (cfg : Config) (limits : Limits) (ex : Expanded) (stage : UStage)
    (width : Nat) (stageOK : AreaProof.StageOK ex stage.up stage.baseEv stage.widthCs stage.allTrue)
    (base : TBase) (baseEq : base = TBase.ofPrep stage.up.prep stage.up.w stage.up.opaq)
    (baseOK : tStageOK stage.up.prep stage.up.w stage.up.opaq base = true)
    (acc : MeterState) (members : Array Nat) :
    step cfg limits ex stage width (parentsOf ex.dag) base
        (acc, Array.replicate stage.up.prep.dag.size 0, Array.replicate ex.dag.size 0) members =
      familyStepArea cfg limits ex stage width (parentsOf ex.dag) base
        (acc, Array.replicate stage.up.prep.dag.size 0, Array.replicate ex.dag.size 0) members := by
  have original := familyStepArea_eq_reference cfg limits ex stage width stageOK base baseEq baseOK acc members
  obtain ⟨results, states, work⟩ := acc
  have clearArea := AreaProof.clear_set_any stage.up.prep.dag.size (componentArea stage.up stage.f members)
  unfold step
  dsimp only
  cases stateCharge : bump states (familyCalls cfg members.size) limits.maxStates .states with
  | error error =>
    unfold familyStepArea
    simp only [stateCharge, Bind.bind, Except.bind]
  | ok nextStates =>
    simp only [Bind.bind, Except.bind]
    split
    · rename_i membersOK
      split
      · rename_i areaReady
        generalize walk : upWalk (parentsOf ex.dag) members (Array.replicate ex.dag.size 0) = walked
        obtain ⟨marks, found, stack⟩ := walked
        have clearClosure := clear_walk ex members marks found stack walk
        split
        · rename_i walkOK
          split
          · rename_i localOK
            obtain ⟨sameSize, sameTrace⟩ := trace_walk_eq cfg ex stage width results.size members
              stageOK base baseEq baseOK marks found stack walk membersOK areaReady walkOK localOK
            have hrun : runStepTrace cfg ex stage width results.size (parentsOf ex.dag)
                (context stage members (componentArea stage.up stage.f members)) members
                (componentArea stage.up stage.f members)
                (setPositions (Array.replicate stage.up.prep.dag.size 0) (componentArea stage.up stage.f members))
                base found marks =
                retainedResult stage.slack
                  (trace cfg width results.size members (componentArea stage.up stage.f members).size found.size
                    (phiASet (context stage members (componentArea stage.up stage.f members))
                      (setPositions (Array.replicate stage.up.prep.dag.size 0) (componentArea stage.up stage.f members))
                      base
                      (auxiliary ex stage base (componentArea stage.up stage.f members)
                        (setPositions (Array.replicate stage.up.prep.dag.size 0) (componentArea stage.up stage.f members))
                        found marks)
                      (fun _ => fullContext ex stage members))) := by
              unfold runStepTrace
              dsimp only
              split
              · rename_i hgreedy_cond
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hgreedy_cond
                obtain ⟨hgt_lim, hmem_inc⟩ := hgreedy_cond
                have hnot_ex : ¬ members.toList.length ≤ cfg.exactLimit := by
                  simp only [Array.length_toList]; omega
                have hmem_nd : members.toList.Nodup :=
                  (AreaProof.strictInc_pairwise hmem_inc).imp Nat.ne_of_lt
                -- Derive `DagOK`, `hfam`, `hT`, `htb`, `hinc`, `hareaLt`, `hpos`, `hclose` from `stageOK`, `areaReady`, `localOK`
                have hprep : stage.up.prep = Prep.ofDag ex.dag := stageOK.prep
                have hdag_eq : stage.up.prep.dag = ex.dag := by rw [hprep]; rfl
                have hDag : AreaProof.DagOK stage.up.prep.dag := by rw [hdag_eq]; exact stageOK.dag
                have hfam : ∀ t, t < stage.up.prep.dag.size →
                    stage.up.prep.family[t]! = (stage.up.prep.dag.node t).head.family := by
                  intro t ht
                  rw [hprep] at ht ⊢
                  exact AreaProof.ofDag_family ht
                have hbase_rows := AreaProof.tbase_rows hDag hfam stage.up.opaq stage.up.w
                rw [← baseEq] at hbase_rows
                obtain ⟨hTL, hTT, htb⟩ := hbase_rows
                have hT : ∀ t, t < stage.up.prep.dag.size →
                    AreaProof.SpineRow stage.up.prep.dag stage.up.prep.family
                      (fun u => !stage.up.opaq[u]!) base.tLen base.tTail t := by
                  rw [hTL, hTT]
                  exact AreaProof.tSpineTables_rows hDag hfam stage.up.opaq
                let area := componentArea stage.up stage.f members
                let posA := setPositions (Array.replicate stage.up.prep.dag.size 0) area
                have hareaOK' := areaReady
                unfold Ix.Sharing.Exact.areaOK at hareaOK'
                simp only [Bool.and_eq_true] at hareaOK'
                obtain ⟨⟨⟨hinc, harea_all⟩, hm_in⟩, hpar_closed⟩ := hareaOK'
                have hareaLt : ∀ i < area.size, area[i]! < stage.up.prep.dag.size := by
                  intro i hi
                  have h1 := Array.all_eq_true'.mp harea_all area[i]!
                    (Array.mem_toList_iff.mp (LocalSearch.mem_of_getElem! hi))
                  rw [hdag_eq]
                  exact of_decide_eq_true h1
                have hpos : LocalSearch.PosFn area.size (area[·]!) (posOf posA) :=
                  LocalSearch.setPositions_posFn area stage.up.prep.dag.size hinc hareaLt
                have hclose : ∀ y q, AreaProof.InA area y → stage.up.opaq[y]! = false →
                    q < stage.up.prep.dag.size → y ∈ (stage.up.prep.dag.node q).children →
                    AreaProof.InA area q := by
                  intro y q hy ho hq hch
                  obtain ⟨iy, hiy, hy_eq⟩ := hy
                  have hpar_y := Array.all_eq_true'.mp hpar_closed y
                    (by rw [← hy_eq]; exact Array.mem_toList_iff.mp (LocalSearch.mem_of_getElem! hiy))
                  simp only [Bool.or_eq_true, ho, Bool.false_eq_true, false_or] at hpar_y
                  have hq_mem : q ∈ (parentsOf ex.dag)[y]! := by
                    rw [LocalSearch.mem_parentsOf]
                    rw [hdag_eq] at hq hch
                    exact ⟨by rw [← hdag_eq, ← hy_eq]; exact hareaLt iy hiy, hq, hch⟩
                  have hq_pos := Array.all_eq_true'.mp hpar_y q hq_mem
                  have hq_nz : posA[q]! ≠ 0 := by simpa using hq_pos
                  exact AreaProof.inA_iff_mem.mpr ((positioned hpos q).mp hq_nz)
                have hpar_eq : parentsOf ex.dag = parentsOf stage.up.prep.dag := by rw [hdag_eq]
                have hg : AreaGraphOK stage.up.prep stage.up.opaq base area posA
                    (auxiliary ex stage base area posA found marks).rootsA
                    (AreaGraph.build stage.up.prep stage.up.opaq base (parentsOf ex.dag) area posA
                      (auxiliary ex stage base area posA found marks).rootsA) := by
                  rw [hpar_eq]
                  exact AreaGraph.build_ok stage.up.prep stage.up.opaq base area posA
                    (auxiliary ex stage base area posA found marks).rootsA hDag hfam hT hinc hareaLt hpos
                have hm_area : ∀ x ∈ members.toList, AreaProof.InA area x := by
                  intro x hx
                  have hx_pos := Array.all_eq_true'.mp hm_in x (Array.mem_toList_iff.mp hx)
                  have hx_nz : posA[x]! ≠ 0 := by simpa using hx_pos
                  exact AreaProof.inA_iff_mem.mpr ((positioned hpos x).mp hx_nz)
                have hrows_eq := Parallel.greedyTableWith_eq
                  (Parallel.areaParallelGreedy cfg posA.size area.size members.size) cfg
                  (fun selected =>
                    ((phiASet (context stage members area) posA base
                        (auxiliary ex stage base area posA found marks)
                        (fun _ => fullContext ex stage members) selected.contains selected).1 : _root_.Int) -
                      ((phiASet (context stage members area) posA base
                        (auxiliary ex stage base area posA found marks)
                        (fun _ => fullContext ex stage members) (fun _ => false) #[]).1 : _root_.Int))
                  (mkStepBase (context stage members area) posA base
                    (auxiliary ex stage base area posA found marks))
                  (fun chosen sb =>
                    sparseCandCost (context stage members area) posA base
                      (auxiliary ex stage base area posA found marks)
                      (fun _ => fullContext ex stage members)
                      (AreaGraph.build stage.up.prep stage.up.opaq base (parentsOf ex.dag) area posA
                        (auxiliary ex stage base area posA found marks).rootsA)
                      ((phiASet (context stage members area) posA base
                        (auxiliary ex stage base area posA found marks)
                        (fun _ => fullContext ex stage members) (fun _ => false) #[]).1)
                      chosen sb)
                  members.toList hnot_ex hmem_nd (by
                    intro chosen hch hnd m _ hm_nch
                    exact sparseCandCost_eq (context stage members area) posA base
                      (auxiliary ex stage base area posA found marks)
                      (fun _ => fullContext ex stage members) _ _ chosen
                      hDag hfam hT htb hinc hareaLt hpos hclose rfl hg
                      (fun x hx => hm_area x (hch x hx)) hnd m hm_nch)
                have hex_not : ¬ members.size ≤ cfg.exactLimit := by omega
                congr 1
                unfold trace
                dsimp only
                simp only [hex_not, ↓reduceIte]
                exact congrArg (fun r => ComponentTrace.mk width results.size false members area.size found.size r
                  (members.size * (members.size + 1) / 2 + members.size + 1)) hrows_eq
              · rw [traceForArea_eq]
            have hfb : (fun (_ : Unit) => fullContext ex stage members) =
                forceContext (Thunk.mk fun _ => fullContext ex stage members) := rfl
            rw [hrun, trace_phiASet_eq, hfb, sameTrace, sameSize, clearArea, clearClosure, original]
            unfold familyReferenceStep
            simp only [stateCharge, Bind.bind, Except.bind]
            cases workCharge : bump work (familyWork cfg members.size (componentContext ex stage members).closure.size)
                limits.maxCostEvals .costEvals with
            | error error => rfl
            | ok nextWork =>
              cases retainedResult stage.slack (component cfg ex stage width results.size members) <;> rfl
          · rw [clearArea, clearClosure]
        · rw [clearArea, clearClosure]
      · rw [clearArea]
    · rfl

theorem fold_eq_reference (cfg : Config) (limits : Limits) (ex : Expanded) (stage : UStage)
    (width : Nat) (stageOK : AreaProof.StageOK ex stage.up stage.baseEv stage.widthCs stage.allTrue)
    (base : TBase) (baseEq : base = TBase.ofPrep stage.up.prep stage.up.w stage.up.opaq)
    (baseOK : tStageOK stage.up.prep stage.up.w stage.up.opaq base = true)
    (members : List (Array Nat)) (acc : MeterState) :
    members.foldlM (step cfg limits ex stage width (parentsOf ex.dag) base)
        (acc, Array.replicate stage.up.prep.dag.size 0, Array.replicate ex.dag.size 0) =
      (members.foldlM (familyReferenceStep cfg limits ex stage width) acc).map
        (fun next => (next, Array.replicate stage.up.prep.dag.size 0, Array.replicate ex.dag.size 0)) := by
  exact LocalSearch.foldlM_sim _ _ _
    (fun acc members =>
      (step_eq_area cfg limits ex stage width stageOK base baseEq baseOK acc members).trans
        (familyStepArea_eq_reference cfg limits ex stage width stageOK base baseEq baseOK acc members))
    members acc

def components (cfg : Config) (limits : Limits) (ex : Expanded) (stage : UStage)
    (width : Nat) (parents : Array (Array Nat)) : Except SharingError MeterState :=
  if stage.comps.isEmpty then
    .ok (#[], 0, 0)
  else
    let base := TBase.ofPrep stage.up.prep stage.up.w stage.up.opaq
    if tStageOK stage.up.prep stage.up.w stage.up.opaq base then
      (stage.comps.foldlM (step cfg limits ex stage width parents base)
        ((#[], 0, 0), Array.replicate stage.up.prep.dag.size 0, Array.replicate ex.dag.size 0)).map (·.1)
    else familyComponents cfg limits ex stage width parents

theorem components_eq (cfg : Config) (limits : Limits) (ex : Expanded) (stage : UStage)
    (width : Nat) (stageOK : AreaProof.StageOK ex stage.up stage.baseEv stage.widthCs stage.allTrue) :
    components cfg limits ex stage width (parentsOf ex.dag) =
      familyComponentsArea cfg limits ex stage width (parentsOf ex.dag) := by
  unfold components familyComponentsArea
  dsimp only
  split
  · rename_i hEmpty
    rw [Array.isEmpty_iff] at hEmpty
    unfold familyComponents
    simp only [hEmpty]
    split <;> rfl
  · split
    · rename_i baseOK
      rw [← Array.foldlM_toList, ← Array.foldlM_toList,
        fold_eq_reference cfg limits ex stage width stageOK _ rfl baseOK,
        familyFoldArea_eq_reference cfg limits ex stage width stageOK _ rfl baseOK]
    · rfl

def uniform (cfg : Config) (limits : Limits) (ex : Expanded) (prep : Prep)
    (facts : GraphFacts) (parents : Array (Array Nat)) (reIx : ReIndex) (width : Nat) :
    Except SharingError UniformSharingResult := do
  let stage := uniformStageF width ex prep facts
  let (results, states, costEvals) ← components cfg limits ex stage width parents
  let (delta, chosen, lowerBracket) ← uniformKnapsack limits stage.cs.size results
  let modelInt : _root_.Int := (csBase ex prep stage : Nat) + delta + tag0Size (stage.cs.size + chosen.size)
  let model := modelInt.toNat
  if model > limits.maxOutputBytes then throw (.resourceExhausted .outputBytes limits.maxOutputBytes)
  let choice : UniformChoice :=
    { facts, certainStored := stage.cs, certainExcluded := stage.ce, uncertain := stage.unc,
      lowDegree := stage.low, components := stage.comps, stored := mergeSorted stage.cs chosen,
      model, states, costEvals, lowerBracket }
  uniformFinishIx width limits ex prep facts.deg reIx choice

/-- `uniformStageCached` skipping the dead `UPrep.mk'` pass (`tLen`, `tTail`, `base` are
never read on the fast `LightContext` area path; rebuilt lazily only on fallback). -/
def uniformStageLight (w : Nat) (ex : Expanded) (p : Prep) (f : GraphFacts)
    (cache : EmptyCache) : UStage :=
  let n := ex.dag.size
  let cand := searchCandidates p f w
  let b0 := uniformBoundsFast p w cand
  let vis0 := visibleCounts ex.dag ex.roots cand
  let nCand := (cand.filter id).size
  let thetaMax : _root_.Int := tag0StepBound nCand + 1
  let clsMax := classifyWith p f w b0 vis0 thetaMax
  let nCsMax := (clsMax.filter (· == .certainStored)).size
  let theta : _root_.Int := if tag0Size nCand == tag0Size nCsMax then 1 else thetaMax
  let cls := if theta == 1 then classifyWith p f w b0 vis0 1 else clsMax
  let pick (c : UClass) := (Array.range n).filter (cls[·]! == c)
  let cs := pick .certainStored
  let unc := pick .uncertain
  let opaq := cs.foldl (fun acc t => acc.set! t true) (Array.replicate n false)
  let widthCs : Array (Option Nat) :=
    if cs.isEmpty then cache.noneArr
    else cs.foldl (fun acc t => acc.set! t (some w)) (Array.replicate n none)
  let allTrue := Array.replicate n true
  let baseEv :=
    if cs.isEmpty then cache.ev.get
    else p.evalAllFast widthCs
  let up : UPrep := { prep := p, w, opaq, tLen := #[], tTail := #[], base := #[] }
  { f, cand, b0, vis0, theta, cls, cs, ce := pick .certainExcluded, unc,
    low := pick .lowDegree, opaq, up, widthCs, allTrue,
    baseEv, comps := uncertainComponentsFast ex.dag cls,
    slack := tag0Size (cs.size + unc.size) - tag0Size cs.size,
    rootCount := ex.roots.foldl (fun acc r => acc.modify r (· + 1)) (Array.replicate n 0) }

def restoreStage (stage : UStage) : UStage :=
  { stage with up := UPrep.mk' stage.up.prep stage.up.w stage.up.opaq }

private theorem restoreStage_light (w : Nat) (ex : Expanded) (p : Prep) (f : GraphFacts)
    (cache : EmptyCache) :
    restoreStage (uniformStageLight w ex p f cache) = uniformStageCached w ex p f cache := by
  unfold restoreStage uniformStageLight uniformStageCached
  rfl

private theorem uprep_mk_prep (p : Prep) (w : Nat) (opaq : Array Bool) :
    (UPrep.mk' p w opaq).prep = p := by
  unfold UPrep.mk'; rfl

private theorem uprep_mk_w (p : Prep) (w : Nat) (opaq : Array Bool) :
    (UPrep.mk' p w opaq).w = w := by
  unfold UPrep.mk'; rfl

private theorem uprep_mk_opaq (p : Prep) (w : Nat) (opaq : Array Bool) :
    (UPrep.mk' p w opaq).opaq = opaq := by
  unfold UPrep.mk'; rfl

@[noinline] def runStepTraceAux (cfg : Config) (ex : Expanded) (stage : UStage)
    (fullStage : Thunk UStage) (width index : Nat) (parents : Array (Array Nat)) (light : SCtx)
    (members area areaPositions : Array Nat) (base : TBase) (aux : AAux) :
    Except SharingError CompResult :=
  let eval := phiASet light areaPositions base aux (fun _ => fullContext ex fullStage.get members)
  if members.size > cfg.exactLimit && strictInc members then
    let baseline := (eval (fun _ => false) #[]).1
    let cost : Cost := fun selected => ((eval selected.contains selected).1 : _root_.Int) - baseline
    let g := AreaGraph.build stage.up.prep stage.up.opaq base parents area areaPositions aux.rootsA
    let parallel := Parallel.areaParallelGreedy cfg areaPositions.size area.size members.size
    let mkBase := mkStepBase light areaPositions base aux
    let evalCand := fun chosen sb =>
      sparseCandCost light areaPositions base aux (fun _ => fullContext ex fullStage.get members)
        g baseline chosen sb
    let rows := Parallel.greedyTableWith parallel cost mkBase evalCand members.toList
    retainedResult stage.slack
      { width, index, exact := false, members, areaSize := area.size, closureSize := aux.csize,
        rows, evaluations := members.size * (members.size + 1) / 2 + members.size + 1 }
  else
    retainedResult stage.slack
      (traceForArea cfg areaPositions.size width index members area.size aux.csize eval)

@[noinline] def runStepTraceLight (cfg : Config) (ex : Expanded) (stage : UStage)
    (fullStage : Thunk UStage) (width index : Nat) (parents : Array (Array Nat)) (light : SCtx)
    (members area areaPositions : Array Nat) (base : TBase) (found marks : Array Nat) :
    Except SharingError CompResult :=
  runStepTraceAux cfg ex stage fullStage width index parents light members area areaPositions base
    (auxiliary ex stage base area areaPositions found marks)

def stepLight (cfg : Config) (limits : Limits) (ex : Expanded) (stage : UStage)
    (fullStage : Thunk UStage) (width : Nat) (parents : Array (Array Nat)) (base : TBase)
    (acc : FamilyState) (members : Array Nat) : Except SharingError FamilyState := do
  let ((results, states, work), areaPositions, closurePositions) := acc
  let nextStates ← bump states (familyCalls cfg members.size) limits.maxStates .states
  if members.all (fun m => decide (m < ex.dag.size) && !stage.up.opaq[m]!) then
    let area := componentArea stage.up stage.f members
    let areaPositions := setPositions areaPositions area
    if areaOK ex.dag.size stage.up.opaq parents members area areaPositions then
      let (marks, found, stack) := upWalk parents members closurePositions
      if stack.isEmpty && area.all (fun y => marks[y]! != 0) then
        let light := context stage members area
        if localSearchOK light then
          let nextWork ← bump work (familyWork cfg members.size found.size) limits.maxCostEvals .costEvals
          let result ← runStepTraceLight cfg ex stage fullStage width results.size parents light
            members area areaPositions base found marks
          let closurePositions := clearPositions marks found
          return ((results.push result, nextStates, nextWork),
            clearPositions areaPositions area, closurePositions)
        else
          familyStepArea cfg limits ex fullStage.get width parents base
            ((results, states, work), clearPositions areaPositions area, clearPositions marks found) members
      else
        familyStepArea cfg limits ex fullStage.get width parents base
          ((results, states, work), clearPositions areaPositions area, clearPositions marks found) members
    else
      familyStepArea cfg limits ex fullStage.get width parents base
        ((results, states, work), clearPositions areaPositions area, closurePositions) members
  else
    familyStepArea cfg limits ex fullStage.get width parents base
      ((results, states, work), areaPositions, closurePositions) members

def stepBatch32 (cfg : Config) (limits : Limits) (ex : Expanded) (stage : UStage)
    (fullStage : Thunk UStage) (width : Nat) (parents : Array (Array Nat)) (base : TBase)
    (reach : Array UInt32) (cntBk inlBk : Array Nat) (r : Nat)
    (acc : FamilyState) (members : Array Nat) : Except SharingError FamilyState := do
  let ((results, states, work), areaPositions, closurePositions) := acc
  let nextStates ← bump states (familyCalls cfg members.size) limits.maxStates .states
  if members.all (fun m => decide (m < ex.dag.size) && !stage.up.opaq[m]!) then
    let area := componentArea stage.up stage.f members
    let areaPositions := setPositions areaPositions area
    if areaOK ex.dag.size stage.up.opaq parents members area areaPositions then
      let rs := r.toUInt32
      if area.all (fun y => ((reach[y]! >>> rs) &&& 1) != 0) then
        let light := context stage members area
        if localSearchOK light then
          let csize := batchUpBucketSum cntBk r
          let nextWork ← bump work (familyWork cfg members.size csize) limits.maxCostEvals .costEvals
          let K := batchAreaK reach r base stage.up.opaq ex.roots area areaPositions inlBk
          let aux : AAux := AAux.mk csize K
            (ex.roots.filter (fun root => areaPositions[root]! != 0))
            (area.filter (stage.up.opaq[·]!))
          let result ← runStepTraceAux cfg ex stage fullStage width results.size parents light
            members area areaPositions base aux
          return ((results.push result, nextStates, nextWork),
            clearPositions areaPositions area, closurePositions)
        else
          stepLight cfg limits ex stage fullStage width parents base
            ((results, states, work), clearPositions areaPositions area, closurePositions) members
      else
        stepLight cfg limits ex stage fullStage width parents base
          ((results, states, work), clearPositions areaPositions area, closurePositions) members
    else
      familyStepArea cfg limits ex fullStage.get width parents base
        ((results, states, work), clearPositions areaPositions area, closurePositions) members
  else
    familyStepArea cfg limits ex fullStage.get width parents base
      ((results, states, work), areaPositions, closurePositions) members

def componentsBatchChunk (cfg : Config) (limits : Limits) (ex : Expanded) (stage : UStage)
    (fullStage : Thunk UStage) (width : Nat) (parents : Array (Array Nat)) (base : TBase)
    (reach : Array UInt32) (cntBk inlBk : Array Nat) (b : Nat) :
    Nat → Nat → FamilyState → Except SharingError FamilyState
  | 0, _, acc => .ok acc
  | k + 1, r, acc => do
    let acc ← stepBatch32 cfg limits ex stage fullStage width parents base
      reach cntBk inlBk r acc stage.comps[b + r]!
    componentsBatchChunk cfg limits ex stage fullStage width parents base
      reach cntBk inlBk b k (r + 1) acc

def componentsBatchLoop (cfg : Config) (limits : Limits) (ex : Expanded) (stage : UStage)
    (fullStage : Thunk UStage) (width : Nat) (parents : Array (Array Nat)) (base : TBase) :
    Nat → Nat → Nat → FamilyState → Except SharingError FamilyState
  | 0, _, _, acc => .ok acc
  | fuel + 1, rem, b, acc =>
    if rem == 0 then .ok acc
    else do
      let len := min 32 rem
      let (reach, cntBk, inlBk) := batch32UpClosure ex.dag stage.up.opaq base.inl stage.comps b len
      let acc ← componentsBatchChunk cfg limits ex stage fullStage width parents base
        reach cntBk inlBk b len 0 acc
      componentsBatchLoop cfg limits ex stage fullStage width parents base
        fuel (rem - len) (b + len) acc

def componentsLight (cfg : Config) (limits : Limits) (ex : Expanded) (stage : UStage)
    (width : Nat) (parents : Array (Array Nat)) : Except SharingError MeterState :=
  if stage.comps.isEmpty then
    .ok (#[], 0, 0)
  else
    let base := TBase.ofPrep stage.up.prep stage.up.w stage.up.opaq
    let fullStage := Thunk.mk fun _ => restoreStage stage
    if tStageOK stage.up.prep stage.up.w stage.up.opaq base then
      if stage.comps.size < 8 || !childrenPrecede ex.dag.nodes then
        (stage.comps.foldlM (stepLight cfg limits ex stage fullStage width parents base)
          ((#[], 0, 0), Array.replicate stage.up.prep.dag.size 0, Array.replicate ex.dag.size 0)).map (·.1)
      else
        (componentsBatchLoop cfg limits ex stage fullStage width parents base
          stage.comps.size stage.comps.size 0
          ((#[], 0, 0), Array.replicate stage.up.prep.dag.size 0, Array.replicate ex.dag.size 0)).map (·.1)
    else familyComponents cfg limits ex fullStage.get width parents

private theorem stepLight_eq (cfg : Config) (limits : Limits) (ex : Expanded) (stage : UStage)
    (width : Nat) (parents : Array (Array Nat)) (base : TBase)
    (acc : FamilyState) (members : Array Nat) :
    stepLight cfg limits ex stage (Thunk.mk fun _ => restoreStage stage) width parents base acc members =
      step cfg limits ex (restoreStage stage) width parents base acc members := by
  have hphi : ∀ area pos aux fb avail sel,
      phiASet (context stage members area) pos base aux fb avail sel =
      phiASet (context (restoreStage stage) members area) pos base aux fb avail sel := by
    intro area pos aux fb avail sel
    unfold phiASet context restoreStage; simp only [uprep_mk_prep, uprep_mk_w, uprep_mk_opaq]
  have hmk : ∀ area pos aux,
      mkStepBase (context stage members area) pos base aux =
      mkStepBase (context (restoreStage stage) members area) pos base aux := by
    intro area pos aux
    unfold mkStepBase context restoreStage; simp only [uprep_mk_prep, uprep_mk_w, uprep_mk_opaq]
  have hsp : ∀ area pos aux fb g bl chosen sb,
      sparseCandCost (context stage members area) pos base aux fb g bl chosen sb =
      sparseCandCost (context (restoreStage stage) members area) pos base aux fb g bl chosen sb := by
    intro area pos aux fb g bl chosen sb
    funext m
    unfold sparseCandCost
    have hp := fun avail sel => hphi area pos aux fb avail sel
    simp only [hp]
    unfold context restoreStage
    simp only [uprep_mk_prep, uprep_mk_w, uprep_mk_opaq]
  have hrun : ∀ area pos found marks idx,
      runStepTraceLight cfg ex stage (Thunk.mk fun _ => restoreStage stage) width idx parents
        (context stage members area) members area pos base found marks =
      runStepTrace cfg ex (restoreStage stage) width idx parents
        (context (restoreStage stage) members area) members area pos base found marks := by
    intro area pos found marks idx
    unfold runStepTraceLight runStepTraceAux runStepTrace
    have haux : auxiliary ex stage base area pos found marks =
        auxiliary ex (restoreStage stage) base area pos found marks := by
      unfold auxiliary restoreStage; simp only [uprep_mk_opaq]
    have hphiFn : phiASet (context stage members area) pos base
          (auxiliary ex stage base area pos found marks)
          (fun _ => fullContext ex (Thunk.mk fun _ => restoreStage stage).get members) =
        phiASet (context (restoreStage stage) members area) pos base
          (auxiliary ex (restoreStage stage) base area pos found marks)
          (fun _ => fullContext ex (restoreStage stage) members) := by
      funext avail sel
      rw [haux]
      exact hphi area pos _ _ avail sel
    have hmk' : mkStepBase (context stage members area) pos base
          (auxiliary ex stage base area pos found marks) =
        mkStepBase (context (restoreStage stage) members area) pos base
          (auxiliary ex (restoreStage stage) base area pos found marks) := by
      rw [haux]; exact hmk area pos _
    have hsp' : (fun chosen sb =>
          sparseCandCost (context stage members area) pos base
            (auxiliary ex stage base area pos found marks)
            (fun _ => fullContext ex (Thunk.mk fun _ => restoreStage stage).get members)
            (AreaGraph.build stage.up.prep stage.up.opaq base parents area pos
              (auxiliary ex stage base area pos found marks).rootsA)
            ((phiASet (context stage members area) pos base
              (auxiliary ex stage base area pos found marks)
              (fun _ => fullContext ex (Thunk.mk fun _ => restoreStage stage).get members)
              (fun _ => false) #[]).1) chosen sb) =
        (fun chosen sb =>
          sparseCandCost (context (restoreStage stage) members area) pos base
            (auxiliary ex (restoreStage stage) base area pos found marks)
            (fun _ => fullContext ex (restoreStage stage) members)
            (AreaGraph.build (restoreStage stage).up.prep (restoreStage stage).up.opaq base parents area pos
              (auxiliary ex (restoreStage stage) base area pos found marks).rootsA)
            ((phiASet (context (restoreStage stage) members area) pos base
              (auxiliary ex (restoreStage stage) base area pos found marks)
              (fun _ => fullContext ex (restoreStage stage) members)
              (fun _ => false) #[]).1) chosen sb) := by
      funext chosen sb
      rw [hphiFn, haux]
      have hg : AreaGraph.build (restoreStage stage).up.prep (restoreStage stage).up.opaq base parents area pos
            (auxiliary ex (restoreStage stage) base area pos found marks).rootsA =
          AreaGraph.build stage.up.prep stage.up.opaq base parents area pos
            (auxiliary ex (restoreStage stage) base area pos found marks).rootsA := by
        unfold restoreStage; simp only [uprep_mk_prep, uprep_mk_opaq]
      rw [hg]
      exact hsp area pos _ _ _ _ chosen sb
    dsimp only
    rw [hphiFn]
    split
    · rw [hphiFn] at hsp'
      rw [hmk', hsp']
      rfl
    · rfl
  unfold stepLight step
  have hca : componentArea stage.up stage.f members =
      componentArea (restoreStage stage).up (restoreStage stage).f members := by
    unfold componentArea restoreStage; simp only [uprep_mk_prep, uprep_mk_opaq]
  have hls : ∀ area, localSearchOK (context stage members area) =
      localSearchOK (context (restoreStage stage) members area) := by
    intro area; unfold localSearchOK context restoreStage; simp only [uprep_mk_prep, uprep_mk_opaq]
  obtain ⟨⟨results, states, work⟩, areaPositions, closurePositions⟩ := acc
  dsimp only [Thunk.get]
  have hro : (restoreStage stage).up.opaq = stage.up.opaq := uprep_mk_opaq _ _ _
  have hrf : (restoreStage stage).f = stage.f := rfl
  simp only [hca, hls, hro, hrf]
  cases bump states (familyCalls cfg members.size) limits.maxStates .states with
  | error e => rfl
  | ok nextStates =>
    simp only [Bind.bind, Except.bind]
    split
    · split
      · generalize upWalk parents members closurePositions = walked
        obtain ⟨marks, found, stack⟩ := walked
        split
        · split
          · cases bump work (familyWork cfg members.size found.size) limits.maxCostEvals .costEvals with
            | error e => rfl
            | ok nextWork =>
              have hr := hrun (componentArea (restoreStage stage).up stage.f members)
                (setPositions areaPositions (componentArea (restoreStage stage).up stage.f members))
                found marks results.size
              rw [hr]
          · rfl
        · rfl
      · rfl
    · rfl

private theorem stepBatch32_eq_stepLight (cfg : Config) (limits : Limits) (ex : Expanded)
    (stage : UStage) (width : Nat) (base : TBase)
    (reach : Array UInt32) (cntBk inlBk : Array Nat) (r : Nat)
    (acc : MeterState) (members : Array Nat)
    (hspec :
      let (marks, found, stack) := upWalk (parentsOf ex.dag) members (Array.replicate ex.dag.size 0)
      stack.isEmpty = true ∧
      (∀ (u : Nat), ((((reach[u]! >>> r.toUInt32) &&& 1) != 0) = (marks[u]! != 0))) ∧
      batchUpBucketSum cntBk r = found.size ∧
      batchUpBucketSum inlBk r = found.foldl (fun s u => if stage.up.opaq[u]! then s + base.inl[u]! else s) 0) :
    stepBatch32 cfg limits ex stage (Thunk.mk fun _ => restoreStage stage) width (parentsOf ex.dag) base
        reach cntBk inlBk r
        (acc, Array.replicate ex.dag.size 0, Array.replicate ex.dag.size 0) members =
      stepLight cfg limits ex stage (Thunk.mk fun _ => restoreStage stage) width (parentsOf ex.dag) base
        (acc, Array.replicate ex.dag.size 0, Array.replicate ex.dag.size 0) members := by
  obtain ⟨results, states, work⟩ := acc
  cases huw : upWalk (parentsOf ex.dag) members (Array.replicate ex.dag.size 0) with
  | mk marks rest =>
    cases rest with
    | mk found stack =>
      rw [huw] at hspec
      obtain ⟨hemp, hbit, hcnt, hinl⟩ := hspec
      have hclearC : clearPositions marks found = Array.replicate ex.dag.size 0 :=
        clear_walk ex members marks found stack huw
      unfold stepBatch32
      cases hst : bump states (familyCalls cfg members.size) limits.maxStates .states with
      | error e =>
        unfold stepLight; simp [hst, Bind.bind, Except.bind]
      | ok nextStates =>
        simp only [Bind.bind, Except.bind]
        rw [hst]
        dsimp only
        by_cases hmem : members.all (fun m => decide (m < ex.dag.size) && !stage.up.opaq[m]!) = true
        · simp only [hmem, ↓reduceIte]
          try dsimp only
          let area := componentArea stage.up stage.f members
          let areaPos := setPositions (Array.replicate ex.dag.size 0) area
          by_cases haok : areaOK ex.dag.size stage.up.opaq (parentsOf ex.dag) members area areaPos = true
          · rw [ite_eq_left haok]
            have haok' := haok
            unfold Ix.Sharing.Exact.areaOK at haok'
            simp only [Bool.and_eq_true] at haok'
            obtain ⟨⟨⟨hinc, harea_all⟩, _⟩, _⟩ := haok'
            have hareaLt : ∀ i, i < area.size → area[i]! < ex.dag.size := by
              intro i hi
              exact of_decide_eq_true (Array.all_eq_true'.mp harea_all area[i]!
                (Array.mem_toList_iff.mp (LocalSearch.mem_of_getElem! hi)))
            have hclearA : clearPositions areaPos area = Array.replicate ex.dag.size 0 :=
              AreaProof.clear_set_any ex.dag.size area
            have hall_eq : area.all (fun y => ((reach[y]! >>> r.toUInt32) &&& 1) != 0) =
                area.all (fun y => marks[y]! != 0) := by
              have hfn : (fun (y : Nat) => ((reach[y]! >>> r.toUInt32) &&& 1) != 0) = (fun (y : Nat) => marks[y]! != 0) := by
                funext y; exact hbit y
              rw [hfn]
            by_cases hsub : area.all (fun y => ((reach[y]! >>> r.toUInt32) &&& 1) != 0) = true
            · try dsimp only
              rw [ite_eq_left hsub]
              by_cases hloc : localSearchOK (context stage members area) = true
              · try dsimp only
                rw [ite_eq_left hloc]
                have hposFn : LocalSearch.PosFn area.size (area[·]!) (posOf areaPos) :=
                  LocalSearch.setPositions_posFn area ex.dag.size hinc hareaLt
                have hpos_iff : ∀ t, (areaPos[t]! != 0) = true ↔ t ∈ area.toList := by
                  intro t; simp only [bne_iff_ne, ne_eq]; exact positioned hposFn t
                have harea_nd : area.toList.Nodup := (AreaProof.strictInc_pairwise hinc).imp Nat.ne_of_lt
                have hK : batchAreaK reach r base stage.up.opaq ex.roots area areaPos inlBk =
                    areaK base stage.up.opaq ex.roots found marks areaPos :=
                  batchAreaK_eq base stage.up.opaq ex.roots members area areaPos reach r inlBk
                    marks found stack huw hbit hinl harea_nd hpos_iff hsub
                unfold stepLight
                try dsimp only
                rw [hst]
                simp only [Bind.bind, Except.bind]
                rw [ite_eq_left hmem]
                try dsimp only
                rw [ite_eq_left haok, huw]
                try dsimp only
                rw [hemp, ← hall_eq, hsub, Bool.true_and, ite_eq_left rfl]
                try dsimp only
                rw [ite_eq_left hloc]
                try dsimp only
                rw [hcnt, hclearC]
                cases bump work (familyWork cfg members.size found.size) limits.maxCostEvals .costEvals with
                | error e => rfl
                | ok nextWork =>
                  unfold runStepTraceLight auxiliary
                  rw [hK]
              · try dsimp only
                rw [ite_eq_right hloc, hclearA]
            · try dsimp only
              rw [ite_eq_right hsub, hclearA]
          · rw [ite_eq_right haok]
            unfold stepLight
            try dsimp only
            rw [hst]
            simp only [Bind.bind, Except.bind]
            rw [ite_eq_left hmem]
            try dsimp only
            rw [ite_eq_right haok]
        · simp only [hmem, Bool.false_eq_true, ↓reduceIte]
          unfold stepLight
          simp only [hst, Bind.bind, Except.bind, hmem, Bool.false_eq_true, ↓reduceIte]

private theorem list_drop_take_split {α : Type} (l : List α) (b len : Nat) :
    l.drop b = (l.drop b).take len ++ l.drop (b + len) := by
  rw [← List.drop_drop, List.take_append_drop]

private theorem foldlM_append_except {α β ε : Type} (f : β → α → Except ε β)
    (l₁ l₂ : List α) (init : β) :
    (l₁ ++ l₂).foldlM f init = (l₁.foldlM f init).bind (fun b => l₂.foldlM f b) := by
  induction l₁ generalizing init with
  | nil => simp [Pure.pure, Except.pure, Except.bind]
  | cons a l₁ ih =>
    simp only [List.cons_append, List.foldlM_cons, Bind.bind, Except.bind]
    cases f init a with
    | error e => rfl
    | ok b => exact ih b

private theorem componentsBatchChunk_eq (cfg : Config) (limits : Limits) (ex : Expanded)
    (stage : UStage) (width : Nat) (base : TBase)
    (hcp : childrenPrecede ex.dag.nodes = true)
    (stageOK : AreaProof.StageOK ex (restoreStage stage).up (restoreStage stage).baseEv
      (restoreStage stage).widthCs (restoreStage stage).allTrue)
    (baseEq : base = TBase.ofPrep (restoreStage stage).up.prep (restoreStage stage).up.w (restoreStage stage).up.opaq)
    (baseOK : tStageOK (restoreStage stage).up.prep (restoreStage stage).up.w (restoreStage stage).up.opaq base = true)
    (reach : Array UInt32) (cntBk inlBk : Array Nat) (b len : Nat)
    (hspec : ∀ r, r < len →
      let (marks, found, stack) := upWalk (parentsOf ex.dag) stage.comps[b + r]! (Array.replicate ex.dag.size 0)
      stack.isEmpty = true ∧
      (∀ (u : Nat), ((((reach[u]! >>> r.toUInt32) &&& 1) != 0) = (marks[u]! != 0))) ∧
      batchUpBucketSum cntBk r = found.size ∧
      batchUpBucketSum inlBk r = found.foldl (fun s u => if stage.up.opaq[u]! then s + base.inl[u]! else s) 0) :
    ∀ (k r : Nat) (acc : MeterState),
      r + k = len → b + len ≤ stage.comps.size →
      componentsBatchChunk cfg limits ex stage (Thunk.mk fun _ => restoreStage stage) width
          (parentsOf ex.dag) base reach cntBk inlBk b k r
          (acc, Array.replicate ex.dag.size 0, Array.replicate ex.dag.size 0) =
        ((stage.comps.toList.drop (b + r)).take k).foldlM
          (step cfg limits ex (restoreStage stage) width (parentsOf ex.dag) base)
          (acc, Array.replicate ex.dag.size 0, Array.replicate ex.dag.size 0)
  | 0, r, acc, _, _ => by
    simp [componentsBatchChunk, Pure.pure, Except.pure]
  | k + 1, r, acc, hrk, hbl => by
    unfold componentsBatchChunk
    have hlt : b + r < stage.comps.size := by omega
    have hdrop : (stage.comps.toList.drop (b + r)).take (k + 1) =
        stage.comps[b + r]! :: (stage.comps.toList.drop (b + (r + 1))).take k := by
      have h1 : stage.comps.toList.drop (b + r) =
          stage.comps[b + r]! :: stage.comps.toList.drop (b + r + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hlt)]
        congr 1
        rw [getElem!_pos stage.comps (b + r) hlt]; rfl
      rw [h1, List.take_succ_cons, Nat.add_assoc b r 1]
    rw [hdrop, List.foldlM_cons]
    have hdag : stage.up.prep.dag = ex.dag := by
      have hp := stageOK.prep
      rw [show (restoreStage stage).up.prep = stage.up.prep from uprep_mk_prep _ _ _] at hp
      rw [hp]; rfl
    have hstep1 :
        stepBatch32 cfg limits ex stage (Thunk.mk fun _ => restoreStage stage) width (parentsOf ex.dag) base
          reach cntBk inlBk r
          (acc, Array.replicate ex.dag.size 0, Array.replicate ex.dag.size 0) stage.comps[b + r]! =
        step cfg limits ex (restoreStage stage) width (parentsOf ex.dag) base
          (acc, Array.replicate ex.dag.size 0, Array.replicate ex.dag.size 0) stage.comps[b + r]! := by
      rw [stepBatch32_eq_stepLight cfg limits ex stage width base reach cntBk inlBk r acc
            stage.comps[b + r]! (hspec r (by omega)),
          stepLight_eq]
    rw [hstep1]
    have href := (step_eq_area cfg limits ex (restoreStage stage) width stageOK base baseEq baseOK acc
      stage.comps[b + r]!).trans
      (familyStepArea_eq_reference cfg limits ex (restoreStage stage) width stageOK base baseEq baseOK acc
        stage.comps[b + r]!)
    have hsz_eq : (restoreStage stage).up.prep.dag.size = ex.dag.size := by
      rw [show (restoreStage stage).up.prep = stage.up.prep from uprep_mk_prep _ _ _, hdag]
    rw [hsz_eq] at href
    rw [href]
    cases familyReferenceStep cfg limits ex (restoreStage stage) width acc stage.comps[b + r]! with
    | error e => rfl
    | ok acc' =>
      simp only [Except.map, Bind.bind, Except.bind]
      exact componentsBatchChunk_eq cfg limits ex stage width base hcp stageOK baseEq baseOK
        reach cntBk inlBk b len hspec k (r + 1) acc' (by omega) hbl

private theorem componentsBatchLoop_eq (cfg : Config) (limits : Limits) (ex : Expanded)
    (stage : UStage) (width : Nat) (base : TBase)
    (hcp : childrenPrecede ex.dag.nodes = true)
    (stageOK : AreaProof.StageOK ex (restoreStage stage).up (restoreStage stage).baseEv
      (restoreStage stage).widthCs (restoreStage stage).allTrue)
    (baseEq : base = TBase.ofPrep (restoreStage stage).up.prep (restoreStage stage).up.w (restoreStage stage).up.opaq)
    (baseOK : tStageOK (restoreStage stage).up.prep (restoreStage stage).up.w (restoreStage stage).up.opaq base = true) :
    ∀ (fuel rem b : Nat) (acc : MeterState),
      rem ≤ fuel → b + rem = stage.comps.size →
      componentsBatchLoop cfg limits ex stage (Thunk.mk fun _ => restoreStage stage) width
          (parentsOf ex.dag) base fuel rem b
          (acc, Array.replicate ex.dag.size 0, Array.replicate ex.dag.size 0) =
        (stage.comps.toList.drop b).foldlM
          (step cfg limits ex (restoreStage stage) width (parentsOf ex.dag) base)
          (acc, Array.replicate ex.dag.size 0, Array.replicate ex.dag.size 0)
  | 0, rem, b, acc, hrf, hbr => by
    have hr0 : rem = 0 := by omega
    subst hr0
    have hdrop : stage.comps.toList.drop b = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp [componentsBatchLoop, hdrop, Pure.pure, Except.pure]
  | fuel + 1, rem, b, acc, hrf, hbr => by
    unfold componentsBatchLoop
    by_cases hr0 : (rem == 0) = true
    · have hrz : rem = 0 := beq_iff_eq.mp hr0
      subst hrz
      have hdrop : stage.comps.toList.drop b = [] := List.drop_eq_nil_of_le (by simp; omega)
      simp [hdrop, Pure.pure, Except.pure]
    · simp only [hr0, Bool.false_eq_true, ↓reduceIte]
      have hrpos : 0 < rem := by
        have hne : rem ≠ 0 := fun h => hr0 (by simp [h])
        omega
      let len := min 32 rem
      have hlen32 : len ≤ 32 := Nat.min_le_left _ _
      have hlen_le : len ≤ rem := Nat.min_le_right _ _
      have hlen_pos : 0 < len := by dsimp only [len]; omega
      have hbatch := batch32UpClosure_spec hcp stage.up.opaq base.inl stage.comps (b := b) hlen32
      cases hb : batch32UpClosure ex.dag stage.up.opaq base.inl stage.comps b len with
      | mk reach rest =>
        cases rest with
        | mk cntBk inlBk =>
          rw [hb] at hbatch
          dsimp only at hbatch ⊢
          rw [list_drop_take_split stage.comps.toList b len, foldlM_append_except]
          have hchunk := componentsBatchChunk_eq cfg limits ex stage width base hcp stageOK baseEq baseOK
            reach cntBk inlBk b len hbatch.2 len 0 acc (by omega) (by omega)
          rw [Nat.add_zero] at hchunk
          rw [hchunk]
          have hfold := fold_eq_reference cfg limits ex (restoreStage stage) width stageOK base baseEq baseOK
            ((stage.comps.toList.drop b).take len) acc
          have hsz_eq : (restoreStage stage).up.prep.dag.size = ex.dag.size := by
            have hp := stageOK.prep
            rw [hp]; rfl
          rw [hsz_eq] at hfold
          rw [hfold]
          cases ((stage.comps.toList.drop b).take len).foldlM
              (familyReferenceStep cfg limits ex (restoreStage stage) width) acc with
          | error e => rfl
          | ok acc' =>
            simp only [Except.map, Bind.bind, Except.bind]
            exact componentsBatchLoop_eq cfg limits ex stage width base hcp stageOK baseEq baseOK
              fuel (rem - len) (b + len) acc' (by omega) (by omega)

private theorem componentsLight_eq (cfg : Config) (limits : Limits) (ex : Expanded) (stage : UStage)
    (width : Nat)
    (stageOK : AreaProof.StageOK ex (restoreStage stage).up (restoreStage stage).baseEv
      (restoreStage stage).widthCs (restoreStage stage).allTrue) :
    componentsLight cfg limits ex stage width (parentsOf ex.dag) =
      components cfg limits ex (restoreStage stage) width (parentsOf ex.dag) := by
  unfold componentsLight components
  have hrp : (restoreStage stage).up.prep = stage.up.prep := uprep_mk_prep _ _ _
  have hrw : (restoreStage stage).up.w = stage.up.w := uprep_mk_w _ _ _
  have hro : (restoreStage stage).up.opaq = stage.up.opaq := uprep_mk_opaq _ _ _
  have hrc : (restoreStage stage).comps = stage.comps := rfl
  have hstepFn : stepLight cfg limits ex stage (Thunk.mk fun _ => restoreStage stage) width (parentsOf ex.dag)
        (TBase.ofPrep stage.up.prep stage.up.w stage.up.opaq) =
      step cfg limits ex (restoreStage stage) width (parentsOf ex.dag)
        (TBase.ofPrep stage.up.prep stage.up.w stage.up.opaq) := by
    funext acc members
    exact stepLight_eq cfg limits ex stage width (parentsOf ex.dag) _ acc members
  dsimp only [Thunk.get]
  simp only [hrp, hrw, hro, hrc]
  split
  · rfl
  · split
    · rename_i hbaseOK
      split
      · rw [hstepFn]
      · rename_i hcond
        have hcp : childrenPrecede ex.dag.nodes = true := by
          cases h : childrenPrecede ex.dag.nodes
          · simp [h] at hcond
          · rfl
        have hsz_eq : stage.up.prep.dag.size = ex.dag.size := by
          have hp := stageOK.prep
          rw [hrp] at hp; rw [hp]; rfl
        rw [hsz_eq, ← Array.foldlM_toList]
        have hbaseEq : TBase.ofPrep stage.up.prep stage.up.w stage.up.opaq =
            TBase.ofPrep (restoreStage stage).up.prep (restoreStage stage).up.w (restoreStage stage).up.opaq := by
          rw [hrp, hrw, hro]
        have hbaseOK' : tStageOK (restoreStage stage).up.prep (restoreStage stage).up.w
            (restoreStage stage).up.opaq (TBase.ofPrep stage.up.prep stage.up.w stage.up.opaq) = true := by
          rw [hrp, hrw, hro]; exact hbaseOK
        have hloop := componentsBatchLoop_eq cfg limits ex stage width
          (TBase.ofPrep stage.up.prep stage.up.w stage.up.opaq) hcp stageOK hbaseEq hbaseOK'
          stage.comps.size stage.comps.size 0 (#[], 0, 0) (Nat.le_refl _) (by omega)
        rw [List.drop_zero] at hloop
        rw [hloop]
    · rfl

def uniformCached (cfg : Config) (limits : Limits) (ex : Expanded) (prep : Prep)
    (facts : GraphFacts) (parents : Array (Array Nat)) (reIx : ReIndex)
    (cache : EmptyCache) (width : Nat) :
    Except SharingError UniformSharingResult := do
  let stage := uniformStageLight width ex prep facts cache
  let (results, states, costEvals) ← componentsLight cfg limits ex stage width parents
  let (delta, chosen, lowerBracket) ← uniformKnapsack limits stage.cs.size results
  let modelInt : _root_.Int := (csBase ex prep stage : Nat) + delta + tag0Size (stage.cs.size + chosen.size)
  let model := modelInt.toNat
  if model > limits.maxOutputBytes then throw (.resourceExhausted .outputBytes limits.maxOutputBytes)
  let choice : UniformChoice :=
    { facts, certainStored := stage.cs, certainExcluded := stage.ce, uncertain := stage.unc,
      lowDegree := stage.low, components := stage.comps, stored := mergeSorted stage.cs chosen,
      model, states, costEvals, lowerBracket }
  uniformFinishCached width limits ex prep facts.deg reIx stage cache choice

theorem uniformCached_eq (cfg : Config) (limits : Limits) (ex : Expanded) (facts : GraphFacts)
    (reIx : ReIndex) (width : Nat) (dagOK : AreaProof.DagOK ex.dag) :
    uniformCached cfg limits ex (Prep.ofDag ex.dag) facts (parentsOf ex.dag) reIx
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx) width =
      uniform cfg limits ex (Prep.ofDag ex.dag) facts (parentsOf ex.dag) reIx width := by
  unfold uniformCached uniform
  dsimp only
  have hstOK : AreaProof.StageOK ex
      (restoreStage (uniformStageLight width ex (Prep.ofDag ex.dag) facts
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx))).up
      (restoreStage (uniformStageLight width ex (Prep.ofDag ex.dag) facts
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx))).baseEv
      (restoreStage (uniformStageLight width ex (Prep.ofDag ex.dag) facts
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx))).widthCs
      (restoreStage (uniformStageLight width ex (Prep.ofDag ex.dag) facts
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx))).allTrue := by
    rw [restoreStage_light, uniformStageCached_eq_F]
    exact stageOK_F width ex facts dagOK
  rw [componentsLight_eq cfg limits ex _ width hstOK, restoreStage_light]
  have huf : ∀ choice,
      uniformFinishCached width limits ex (Prep.ofDag ex.dag) facts.deg reIx
        (uniformStageLight width ex (Prep.ofDag ex.dag) facts
          (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx))
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx) choice =
      uniformFinishCached width limits ex (Prep.ofDag ex.dag) facts.deg reIx
        (uniformStageCached width ex (Prep.ofDag ex.dag) facts
          (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx))
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx) choice := by
    intro choice
    unfold uniformFinishCached uniformStageLight uniformStageCached
    rfl
  have hcs : (uniformStageLight width ex (Prep.ofDag ex.dag) facts
      (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx)).cs =
    (uniformStageCached width ex (Prep.ofDag ex.dag) facts
      (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx)).cs := rfl
  have hce : (uniformStageLight width ex (Prep.ofDag ex.dag) facts
      (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx)).ce =
    (uniformStageCached width ex (Prep.ofDag ex.dag) facts
      (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx)).ce := rfl
  have hunc : (uniformStageLight width ex (Prep.ofDag ex.dag) facts
      (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx)).unc =
    (uniformStageCached width ex (Prep.ofDag ex.dag) facts
      (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx)).unc := rfl
  have hlow : (uniformStageLight width ex (Prep.ofDag ex.dag) facts
      (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx)).low =
    (uniformStageCached width ex (Prep.ofDag ex.dag) facts
      (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx)).low := rfl
  have hcomps : (uniformStageLight width ex (Prep.ofDag ex.dag) facts
      (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx)).comps =
    (uniformStageCached width ex (Prep.ofDag ex.dag) facts
      (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx)).comps := rfl
  have hbase : csBase ex (Prep.ofDag ex.dag)
      (uniformStageLight width ex (Prep.ofDag ex.dag) facts
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx)) =
    csBase ex (Prep.ofDag ex.dag)
      (uniformStageCached width ex (Prep.ofDag ex.dag) facts
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx)) := rfl
  simp only [huf, hcs, hce, hunc, hlow, hcomps, hbase, uniformStageCached_eq_F, uniformFinishCached_eq_Ix]

theorem uniform_eq (cfg : Config) (limits : Limits) (ex : Expanded) (facts : GraphFacts)
    (width : Nat) (dagOK : AreaProof.DagOK ex.dag) :
    uniform cfg limits ex (Prep.ofDag ex.dag) facts (parentsOf ex.dag)
        (ReIndex.ofDag ex.dag) width =
      familyUniformArea cfg limits ex (Prep.ofDag ex.dag) facts (parentsOf ex.dag) width := by
  unfold uniform familyUniformArea
  dsimp only
  rw [components_eq cfg limits ex _ width (stageOK_F width ex facts dagOK)]
  simp only [uniformFinishIx_eq_F]

private theorem familyUniformArea_layoutBytes (cfg : Config) (layout : ShareLayout)
    (limits : Limits) (ex : Expanded) (p : Prep) (facts : GraphFacts)
    (parents : Array (Array Nat)) (width : Nat) {u : UniformSharingResult}
    (hu : familyUniformArea cfg limits ex p facts parents width = .ok u) :
    u.result.variableBytes = layoutBytes layout u.result.sharing u.result.roots := by
  unfold familyUniformArea at hu
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hu
  split at hu <;> try cases hu
  split at hu <;> try cases hu
  split at hu <;> try cases hu
  exact uniformFinishF_layoutBytes layout width limits ex p facts.deg _ hu

def atWidth (cfg : Config) (layout : ShareLayout) (limits : Limits) (ex : Expanded)
    (prep : Prep) (facts : GraphFacts) (parents : Array (Array Nat))
    (reIx : ReIndex) (spines : Array (Array Nat)) (candidates width : Nat) :
    Except SharingError TieredSharingResult := do
  let uniform ← uniform cfg limits ex prep facts parents reIx width
  let allocation ← allocate layout limits ex.dag facts.deg uniform.result.tableTerms
    uniform.result.sharing uniform.result.roots
  let phase1 := uniform.result.variableBytes
  let materialized ← rematerializeIx prep reIx parents spines layout limits ex allocation.order phase1
  return tieredResultF layout width uniform allocation materialized candidates phase1

def atWidthCached (cfg : Config) (layout : ShareLayout) (limits : Limits) (ex : Expanded)
    (prep : Prep) (facts : GraphFacts) (parents : Array (Array Nat))
    (reIx : ReIndex) (spines : Array (Array Nat)) (cache : EmptyCache)
    (candidates width : Nat) :
    Except SharingError TieredSharingResult := do
  let uniform ← uniformCached cfg limits ex prep facts parents reIx cache width
  let allocation ← allocate layout limits ex.dag facts.deg uniform.result.tableTerms
    uniform.result.sharing uniform.result.roots
  let phase1 := uniform.result.variableBytes
  let materialized ← rematerializeCached prep reIx parents spines layout limits ex
    allocation.order phase1 cache
  return tieredResultF layout width uniform allocation materialized candidates phase1

theorem atWidthCached_eq (cfg : Config) (layout : ShareLayout) (limits : Limits) (ex : Expanded)
    (facts : GraphFacts) (reIx : ReIndex)
    (spines : Array (Array Nat)) (candidates width : Nat)
    (hchecks : uniformDagChecks ex = .ok ()) :
    atWidthCached cfg layout limits ex (Prep.ofDag ex.dag) facts (parentsOf ex.dag) reIx spines
        (mkEmptyCache (Prep.ofDag ex.dag) limits ex reIx) candidates width =
      atWidth cfg layout limits ex (Prep.ofDag ex.dag) facts (parentsOf ex.dag) reIx spines
        candidates width := by
  unfold atWidthCached atWidth
  rw [uniformCached_eq cfg limits ex facts reIx width (dagOK_of_checks hchecks)]
  cases uniform cfg limits ex (Prep.ofDag ex.dag) facts (parentsOf ex.dag) reIx width with
  | error e => rfl
  | ok u =>
    dsimp only [Bind.bind, Except.bind]
    cases allocate layout limits ex.dag facts.deg u.result.tableTerms u.result.sharing u.result.roots with
    | error e => rfl
    | ok a =>
      dsimp only []
      rw [rematerializeCached_eq_Ix layout limits ex reIx (parentsOf ex.dag) spines
        a.order u.result.variableBytes hchecks]

theorem atWidth_eq (cfg : Config) (layout : ShareLayout) (limits : Limits) (ex : Expanded)
    (facts : GraphFacts) (candidates width : Nat) (dagOK : AreaProof.DagOK ex.dag) :
    atWidth cfg layout limits ex (Prep.ofDag ex.dag) facts (parentsOf ex.dag)
        (ReIndex.ofDag ex.dag) (spineParentLists ex.dag (Prep.ofDag ex.dag).family)
        candidates width =
      familyAtWidthArea cfg layout limits ex (Prep.ofDag ex.dag) facts (parentsOf ex.dag)
        candidates width := by
  unfold atWidth familyAtWidthArea
  rw [uniform_eq cfg limits ex facts width dagOK]
  cases hu : familyUniformArea cfg limits ex (Prep.ofDag ex.dag) facts (parentsOf ex.dag) width with
  | error e => rfl
  | ok u =>
    have hpar : parentsOf ex.dag = parentEdgeLists (Prep.ofDag ex.dag).dag := by
      unfold parentsOf parentEdgeLists Prep.ofDag
      rfl
    have hsp : spineParentLists ex.dag (Prep.ofDag ex.dag).family =
        spineParentLists (Prep.ofDag ex.dag).dag (Prep.ofDag ex.dag).family := rfl
    simp only [Bind.bind, Except.bind,
      familyUniformArea_layoutBytes cfg layout limits ex (Prep.ofDag ex.dag) facts
        (parentsOf ex.dag) width hu,
      hpar, hsp, rematerializeIx_eq_P]

def expanded (cfg : Config) (layout : ShareLayout) (limits : Limits) (ex : Expanded) :
    Except SharingError TieredSharingResult := do
  uniformDagChecks ex
  let prep := Prep.ofDagFast ex.dag
  let facts := graphFacts ex.dag ex.roots
  let parents := parentsOf ex.dag
  let reIx : ReIndex := { parents, leaves := leafIndex ex.dag, nodes := Thunk.mk fun _ => nodeIndex ex.dag }
  let spines := spineParentLists ex.dag prep.family
  let cache := mkEmptyCache prep limits ex reIx
  let candidates := tieredCandidateCount ex.dag.size prep facts
  let result ← tieredCandidates ex.dag.size
    (atWidthCached cfg layout limits ex prep facts parents reIx spines cache candidates)
  return withExpansionStats ex result

theorem expanded_eq : @expanded = @familyExpandedArea := by
  funext cfg layout limits ex
  unfold expanded familyExpandedArea
  simp only [Prep.ofDagFast_eq]
  cases checks : uniformDagChecks ex with
  | error error => rfl
  | ok value =>
    cases value
    have hRe : ({ parents := parentsOf ex.dag, leaves := leafIndex ex.dag, nodes := Thunk.mk fun _ => nodeIndex ex.dag } : ReIndex) =
        ReIndex.ofDag ex.dag := by
      unfold ReIndex.ofDag parentsOf parentEdgeLists
      rfl
    have widths := fun facts candidates => funext fun width =>
      (atWidthCached_eq cfg layout limits ex facts
        (ReIndex.ofDag ex.dag) (spineParentLists ex.dag (Prep.ofDag ex.dag).family)
        candidates width checks).trans
      (atWidth_eq cfg layout limits ex facts candidates width (dagOK_of_checks checks))
    simp only [hRe, widths]

def normalize (cfg : Config) (layout : ShareLayout) (constant : Ixon.Constant)
    (limits : Limits := {}) : Except SharingError (Ixon.Constant × TieredSharingResult) := do
  let ex ← expand limits constant.sharing (constantInfoRoots constant.info) true
  let result ← expanded cfg layout limits ex
  let info ← withRoots constant.info result.result.roots
  return ({ constant with info, sharing := result.result.sharing, binders := #[] }, result)

theorem normalize_eq_area : @normalize = @normalizeFamilyArea := by
  funext cfg layout constant limits
  unfold normalize normalizeFamilyArea
  rw [expanded_eq]

end Ix.Sharing.Family.LightContext

namespace Ix.Sharing.Family

/-- The checked context preparation preserves the complete canonical result
and every refusal for every input, layout, family parameter and budget. -/
@[csimp] theorem familyExpandedArea_eq_lightContext :
    @familyExpandedArea = @LightContext.expanded := LightContext.expanded_eq.symm

/-- The parameterized API uses the same proved evaluator as the compiler. -/
@[csimp] theorem normalizeFamilyArea_eq_lightContext :
    @normalizeFamilyArea = @LightContext.normalize := LightContext.normalize_eq_area.symm

/-- Register the original entry directly: earlier compiler simplification
passes may already have collapsed its intermediate replacement chain. -/
@[csimp] theorem familyReferenceExpanded_eq_lightContext :
    @familyReferenceExpanded = @LightContext.expanded :=
  familyReferenceExpanded_eq_cached.trans
    (familyExpanded_eq_area.trans LightContext.expanded_eq.symm)

@[csimp] theorem familyExpanded_eq_lightContext :
    @familyExpanded = @LightContext.expanded :=
  familyExpanded_eq_area.trans LightContext.expanded_eq.symm

@[csimp] theorem normalizeFamily_eq_lightContext :
    @normalizeFamily = @LightContext.normalize :=
  normalizeFamily_eq_area.trans LightContext.normalize_eq_area.symm

end Ix.Sharing.Family
