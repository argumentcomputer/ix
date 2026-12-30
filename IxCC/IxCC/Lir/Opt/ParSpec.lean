import IxCC.Lir.Opt.Check
import IxCC.Lir.Opt.Unroll
import IxCC.Lir.WellFormed
import IxCC.Par.Buckets

/-!
# Deterministic Speculative-Parallel Execution Framework for `Lir.Opt`

Provides LPT-balanced `Task.spawn` primitives (`parMapRangeWeighted`), program-interface
and call-summary invariance predicates (`ProgIfaceEq`, `SumEnvEq`, `OnlyChangedAt`),
generic speculative-parallel combinators for all per-function `Lir.Opt` passes:

1. **`parAllPassWithSums`**: parallelizes whole-program per-function passes (`slowExitPass`,
   `tailLoopPass`) across all functions in `fis` with exact sequential replay (`parAllPassWithSums_eq`).
2. **`parOrderPassWithSums`**: two-phase parallelization (Phase 1 parallel `findSite` scan over
   all `n` functions, Phase 2 parallel transform over the `≤ fuel` matching sites in `order`,
   Phase 3 O(F) zero-recompute replay) for fuel-bounded single-visit passes (`mergeJumpPassLoop`,
   `versionOddLoop`, `unrollLoop`, `sinkLoadPassLoop`), with exact equivalence
   `parOrderPassWithSums_eq`.
3. **`parDrainOrderPassWithSums`**: two-phase parallel scan + parallel per-function drain loop
   for retrying fuel-bounded passes (`ifConvLoop`, `inlineSelfLoop`), with exact equivalence
   `parDrainOrderPassWithSums_eq`.
4. **`evenImmArgsMapPar`**: parallel O(∑|F|) precomputation of `callPassesEvenImm` with exact
   equivalence `evenImmMapHas_eq_callPassesEvenImm` and `findVersionOddFuncSiteWithMap_eq`,
   eliminating the `O(F^2 * B * S)` scan in `versionOddFuncLoop`.
5. **`stripMine4ProgramPar`**: parallel candidate scan + parallel 4× strip-mining + single
   parallel `Program.wellFormed` verification (`programWellFormedPar`), with exact equivalence
   `stripMine4Program_par_eq`.

Every theorem is proved strictly inside `[propext, Classical.choice, Quot.sound]`,
guaranteeing bit-exact determinism across any worker count (`1T == 4T == 8T == ...`).
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (FunId Label VReg Arg Func Program)

/-! ## Core helpers (`checkFuncWf`, `acceptFuncStep`, `localSums`) -/

/-- Single-function well-formedness check (`O(|F|)` instead of whole-program `Program.check`).
Sound when `p.wellFormed` held before updating function `fi` with an interface-preserving body. -/
def checkFuncWf (p : Program) (fi : FunId) : Bool :=
  match p.funcs[fi]? with
  | none => false
  | some F => (F.checkShape p fi).toBool && (F.checkSsa fi).toBool

/-- Accept an interface-preserving single-function transform at `fi` if `checkFuncWf q fi` holds. -/
def acceptFuncStep (p : Program) (fi : FunId) (q? : Option Program) : Program × Bool :=
  match q? with
  | none => (p, false)
  | some q => if checkFuncWf q fi then (q, true) else (p, false)

/-- Bounded call summaries for `runLocalAt`: skips whole-program `progSums`
when `sumCandidates` has `> 64` odd-entry candidates or any candidate exceeds
`512` blocks (matching `Lir.Opt.Producer.localSums`). -/
def localSums (p : Program) : Array (Option CallSummary) :=
  let cands := sumCandidates p
  if cands.length ≤ 64 && cands.all fun (fi, _) =>
      ((p.funcs[fi]?.map (·.blocks.size)).getD 0) ≤ 512 then
    progSums p
  else #[]

/-- `checkSummaries` accepts `localSums p`. -/
theorem checkSummaries_localSums (p : Program) : checkSummaries p (localSums p) = true := by
  unfold localSums
  dsimp only
  split
  · exact checkSummaries_progSums p
  · rfl

/-- `localSums` reads only the functions of the program. -/
theorem localSums_withMain (p : Program) (g : FunId) :
    localSums { p with main := g } = localSums p := by
  have hc : sumCandidates { p with main := g } = sumCandidates p := rfl
  unfold localSums
  simp only [hc, progSums_withMain]

/-! ## LPT-balanced parallel map (`parMapRangeWeighted`) -/

/-- Longest-processing-time-first (LPT) assignment of indices `0 .. n - 1` into
`w` worker buckets ordered by descending `weight` (shared `IxCC.Par.balanceBuckets`). -/
abbrev balanceBuckets := IxCC.Par.balanceBuckets

/-- Deterministic `workers`-way parallel map over `0 .. n - 1` using LPT-balanced
worker pools (`Task.spawn`). When `workers ≤ 1` or `n ≤ 1`, runs strictly in-thread
with zero task overhead. Provably equal to `(List.range n).toArray.map f`. -/
def parMapRangeWeighted {α : Type} (workers : Nat) (weight : Nat → Nat) (n : Nat) (f : Nat → α) :
    Array α :=
  if workers ≤ 1 || n ≤ 1 then
    (List.range n).toArray.map f
  else
    let w := min workers n
    let buckets := balanceBuckets w n weight
    let tasks : Array (Task (Array (Nat × α))) :=
      buckets.map fun idxs => Task.spawn fun _ => idxs.map fun i => (i, f i)
    let scattered : Array (Option α) :=
      tasks.foldl (init := Array.replicate n none) fun acc t =>
        t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)
    (List.range n).toArray.map fun i =>
      match scattered[i]? with
      | some (some v) => v
      | _ => f i

private def ValidScatter {α : Type} (f : Nat → α) (a : Array (Option α)) : Prop :=
  ∀ i v, a[i]? = some (some v) → v = f i

private theorem validScatter_replicate {α : Type} (f : Nat → α) (n : Nat) :
    ValidScatter f (Array.replicate n none) := by
  intro i v h
  rw [Array.getElem?_replicate] at h
  split at h <;> cases h

private theorem validScatter_set! {α : Type} (f : Nat → α) (a : Array (Option α))
    (ha : ValidScatter f a) (idx : Nat) :
    ValidScatter f (a.set! idx (some (f idx))) := by
  intro i v h
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h
  by_cases heq : idx = i
  · subst heq
    simp only [↓reduceIte] at h
    split at h
    · cases h; rfl
    · cases h
  · simp only [heq, ↓reduceIte] at h
    exact ha i v h

private theorem validScatter_foldl_pairs {α : Type} (f : Nat → α)
    (ps : List (Nat × α)) (hp : ∀ p ∈ ps, p.2 = f p.1)
    (init : Array (Option α)) (hinit : ValidScatter f init) :
    ValidScatter f (ps.foldl (fun a (i, v) => a.set! i (some v)) init) := by
  induction ps generalizing init with
  | nil => exact hinit
  | cons p rest ih =>
      simp only [List.foldl_cons]
      have hp0 : p.2 = f p.1 := hp p (List.mem_cons_self ..)
      have hnext : ValidScatter f (init.set! p.1 (some p.2)) := by
        rw [hp0]
        exact validScatter_set! f init hinit p.1
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) _ hnext

private theorem validScatter_foldl_tasks {α : Type} (f : Nat → α)
    (ts : List (Task (Array (Nat × α))))
    (ht : ∀ t ∈ ts, ∀ p ∈ t.get.toList, p.2 = f p.1)
    (init : Array (Option α)) (hinit : ValidScatter f init) :
    ValidScatter f (ts.foldl (fun acc t =>
      t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)) init) := by
  induction ts generalizing init with
  | nil => exact hinit
  | cons t rest ih =>
      rw [List.foldl_cons]
      have ht0 : ∀ p ∈ t.get.toList, p.2 = f p.1 := ht t (List.mem_cons_self ..)
      have hnext : ValidScatter f (t.get.foldl (init := init) fun a (i, v) => a.set! i (some v)) := by
        rw [← Array.foldl_toList]
        exact validScatter_foldl_pairs f t.get.toList ht0 init hinit
      exact ih (fun t' ht' => ht t' (List.mem_cons_of_mem _ ht')) _ hnext

/-- **Exact deterministic equivalence of `parMapRangeWeighted`**: for any worker
count `workers` and weight heuristic `weight`, parallel LPT worker-pool execution
returns the exact same array as sequential `(List.range n).toArray.map f`. -/
theorem parMapRangeWeighted_eq {α : Type} (workers : Nat) (weight : Nat → Nat) (n : Nat)
    (f : Nat → α) :
    parMapRangeWeighted workers weight n f = (List.range n).toArray.map f := by
  unfold parMapRangeWeighted
  split
  · rfl
  · dsimp only
    let buckets := balanceBuckets (min workers n) n weight
    let tasks := buckets.map fun idxs => Task.spawn fun _ => idxs.map fun i => (i, f i)
    let scattered := tasks.foldl (init := Array.replicate n none) fun acc t =>
      t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)
    have hvalid : ValidScatter f scattered := by
      change ValidScatter f (tasks.foldl (init := Array.replicate n none) fun acc t =>
        t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v))
      rw [← Array.foldl_toList]
      apply validScatter_foldl_tasks f tasks.toList _ _ (validScatter_replicate f n)
      intro t ht p hp
      have ht' : t ∈ (buckets.map fun idxs => Task.spawn fun _ => idxs.map fun i => (i, f i)).toList := ht
      rw [Array.toList_map] at ht'
      obtain ⟨idxs, _, rfl⟩ := List.mem_map.mp ht'
      change p ∈ (idxs.map fun i => (i, f i)).toList at hp
      rw [Array.toList_map] at hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      rfl
    change ((List.range n).toArray.map fun i =>
      match scattered[i]? with | some (some v) => v | _ => f i) = (List.range n).toArray.map f
    congr 1
    funext i
    cases h : scattered[i]? with
    | none => rfl
    | some o =>
        cases o with
        | none => rfl
        | some v => exact hvalid i v h

/-! ## Interface & call-summary invariance (`ProgIfaceEq`, `SumEnvEq`, `OnlyChangedAt`) -/

/-- Decidable function-interface equality (`params.length`, `results`, `conv`). -/
def funcIfaceEqB (F G : Func) : Bool :=
  F.params.length == G.params.length && F.results == G.results && F.conv == G.conv

/-- Prop-level function-interface equality. -/
def FuncIfaceEq (F G : Func) : Prop :=
  F.params.length = G.params.length ∧ F.results = G.results ∧ F.conv = G.conv

theorem funcIfaceEq_of_bool {F G : Func} (h : funcIfaceEqB F G = true) :
    FuncIfaceEq F G := by
  unfold funcIfaceEqB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Two programs share the same function count and every function's call interface. -/
def ProgIfaceEq (p q : Program) : Prop :=
  p.funcs.size = q.funcs.size ∧
  ∀ j : Nat, match p.funcs[j]?, q.funcs[j]? with
    | some F, some G => FuncIfaceEq F G
    | none, none => True
    | _, _ => False

theorem progIfaceEq_refl (p : Program) : ProgIfaceEq p p := by
  refine ⟨rfl, fun j => ?_⟩
  cases p.funcs[j]? with
  | none => trivial
  | some F => exact ⟨rfl, rfl, rfl⟩

theorem progIfaceEq_set! {p q : Program} (h : ProgIfaceEq p q) (fi : FunId)
    {F G : Func} (hF : q.funcs[fi]? = some F) (hif : FuncIfaceEq F G) :
    ProgIfaceEq p { q with funcs := q.funcs.set! fi G } := by
  have hlt : fi < q.funcs.size := (Array.getElem?_eq_some_iff.mp hF).1
  refine ⟨by simp [Array.set!_eq_setIfInBounds, h.1], fun j => ?_⟩
  by_cases hji : j = fi
  · subst hji
    have hj := h.2 j
    rw [hF] at hj
    cases hpj : p.funcs[j]? with
    | none => rw [hpj] at hj; exact False.elim hj
    | some P =>
        rw [hpj] at hj
        have hset : (q.funcs.set! j G)[j]? = some G := by
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
          simp [hlt]
        rw [hset]
        exact ⟨hj.1.trans hif.1, hj.2.1.trans hif.2.1, hj.2.2.trans hif.2.2⟩
  · have hset : (q.funcs.set! fi G)[j]? = q.funcs[j]? := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      simp [Ne.symm hji]
    rw [hset]
    exact h.2 j

theorem progIfaceEq_set!_both {p q : Program} (h : ProgIfaceEq p q) (fi : FunId)
    (G : Func) :
    ProgIfaceEq { p with funcs := p.funcs.set! fi G } { q with funcs := q.funcs.set! fi G } := by
  refine ⟨by simp [Array.set!_eq_setIfInBounds, h.1], fun j => ?_⟩
  by_cases hji : j = fi
  · subst hji
    by_cases hlt : j < p.funcs.size
    · have hltq : j < q.funcs.size := h.1 ▸ hlt
      simp [Array.set!_eq_setIfInBounds, hlt, hltq, FuncIfaceEq]
    · have hltq : ¬ j < q.funcs.size := h.1 ▸ hlt
      simp [Array.set!_eq_setIfInBounds, hlt, hltq]
  · have hsp : (p.funcs.set! fi G)[j]? = p.funcs[j]? := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
    have hsq : (q.funcs.set! fi G)[j]? = q.funcs[j]? := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
    rw [hsp, hsq]
    exact h.2 j

private theorem checkShape_call_eq_of_iface {p q : Program} (h : ProgIfaceEq p q)
    (siteStr : String) (i : Nat) (rs : List Lir.VReg) (g : FunId) (as : List Lir.Arg) :
    (match q.funcs[g]? with
     | none => do
         (throw s!"{siteStr} statement {i}: call to missing function {g}" : Except String Unit)
         pure (ForInStep.yield ())
     | some callee => do
         if (as.length == callee.params.length) = true then
           if (rs.length == callee.results) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr} statement {i}: call to {g} binds {rs.length} results of {callee.results}"
             pure (ForInStep.yield ())
         else do
           throw s!"{siteStr} statement {i}: call to {g} passes {as.length} arguments for {callee.params.length}"
           if (rs.length == callee.results) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr} statement {i}: call to {g} binds {rs.length} results of {callee.results}"
             pure (ForInStep.yield ())) =
    (match p.funcs[g]? with
     | none => do
         (throw s!"{siteStr} statement {i}: call to missing function {g}" : Except String Unit)
         pure (ForInStep.yield ())
     | some callee => do
         if (as.length == callee.params.length) = true then
           if (rs.length == callee.results) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr} statement {i}: call to {g} binds {rs.length} results of {callee.results}"
             pure (ForInStep.yield ())
         else do
           throw s!"{siteStr} statement {i}: call to {g} passes {as.length} arguments for {callee.params.length}"
           if (rs.length == callee.results) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr} statement {i}: call to {g} binds {rs.length} results of {callee.results}"
             pure (ForInStep.yield ())) := by
  have hg := h.2 g
  cases hp : p.funcs[g]? <;> cases hq : q.funcs[g]?
  · rfl
  · rw [hp, hq] at hg; exact False.elim hg
  · rw [hp, hq] at hg; exact False.elim hg
  · rw [hp, hq] at hg
    simp only [hg.1, hg.2.1]

private theorem checkShape_tail_eq_of_iface {p q : Program} (h : ProgIfaceEq p q)
    (siteStr : String) (fres : Nat) (g : FunId) (as : List Lir.Arg) :
    (match q.funcs[g]? with
     | none => do
         (throw s!"{siteStr}: tail call to missing function {g}" : Except String Unit)
         pure (ForInStep.yield ())
     | some callee => do
         if (as.length == callee.params.length) = true then
           if (callee.results == fres) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr}: tail call to {g} returns {callee.results} values of {fres}"
             pure (ForInStep.yield ())
         else do
           throw s!"{siteStr}: tail call to {g} passes {as.length} arguments for {callee.params.length}"
           if (callee.results == fres) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr}: tail call to {g} returns {callee.results} values of {fres}"
             pure (ForInStep.yield ())) =
    (match p.funcs[g]? with
     | none => do
         (throw s!"{siteStr}: tail call to missing function {g}" : Except String Unit)
         pure (ForInStep.yield ())
     | some callee => do
         if (as.length == callee.params.length) = true then
           if (callee.results == fres) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr}: tail call to {g} returns {callee.results} values of {fres}"
             pure (ForInStep.yield ())
         else do
           throw s!"{siteStr}: tail call to {g} passes {as.length} arguments for {callee.params.length}"
           if (callee.results == fres) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr}: tail call to {g} returns {callee.results} values of {fres}"
             pure (ForInStep.yield ())) := by
  have hg := h.2 g
  cases hp : p.funcs[g]? <;> cases hq : q.funcs[g]?
  · rfl
  · rw [hp, hq] at hg; exact False.elim hg
  · rw [hp, hq] at hg; exact False.elim hg
  · rw [hp, hq] at hg
    simp only [hg.1, hg.2.1]

theorem func_checkShape_eq_of_iface {p q : Program} (h : ProgIfaceEq p q)
    (fi : FunId) (f : Func) :
    f.checkShape q fi = f.checkShape p fi := by
  unfold Lir.Func.checkShape
  by_cases hn0 : f.blocks.size = 0
  · simp [hn0]
  · have hn0b : (f.blocks.size == 0) = false := beq_false_of_ne hn0
    dsimp only; rw [hn0b]
    by_cases hpe : f.blocks[0]!.params.isEmpty = true
    · rw [hpe]
      apply congrArg (fun x => x >>= fun _ => pure ())
      apply congrArg (fun fn => forIn' [:f.blocks.size] () fn)
      funext b hb _
      apply congrArg (fun k => bind _ k)
      funext _
      congr 1
      · congr 1
        funext i hi _
        apply congrArg (fun k => bind _ k)
        funext _
        cases f.blocks[b].body[i] with
        | call rs g as => exact checkShape_call_eq_of_iface h _ i rs g as
        | _ => rfl
      · funext _
        cases f.blocks[b].term with
        | tail g as => exact checkShape_tail_eq_of_iface h _ f.results g as
        | _ => rfl
    · have hpef : f.blocks[0]!.params.isEmpty = false := Bool.eq_false_iff.2 hpe
      rw [hpef]; rfl

theorem checkFuncWf_eq_of_iface {p q : Program} (h : ProgIfaceEq p q) {fi : FunId}
    (hfi : p.funcs[fi]? = q.funcs[fi]?) :
    checkFuncWf q fi = checkFuncWf p fi := by
  unfold checkFuncWf
  rw [← hfi]
  cases p.funcs[fi]? with
  | none => rfl
  | some F =>
      dsimp only
      rw [func_checkShape_eq_of_iface h fi F]

/-- Two programs agree on function count and on every function recognized by `oddDispatchIdxs`. -/
def ExactSumEnvEq (p q : Program) : Prop :=
  p.funcs.size = q.funcs.size ∧
  ∀ j : Nat, ((p.funcs[j]?.bind oddDispatchIdxs).isSome ∨ (q.funcs[j]?.bind oddDispatchIdxs).isSome) →
    p.funcs[j]? = q.funcs[j]?

/-- Whether function `F` is an odd-entry summary candidate (`oddDispatchIdxs F ≠ none`). -/
def isOddCand (F : Func) : Bool := (oddDispatchIdxs F).isSome

/-- Whether function `F` is an oversized (`> 512` blocks) odd-entry summary candidate. -/
def isBigOddCand (F : Func) : Bool := (oddDispatchIdxs F).isSome && decide (512 < F.blocks.size)

/-- Count of odd-entry summary candidates in `p`. -/
def oddCandCount (p : Program) : Nat :=
  (List.range p.funcs.size).countP fun j =>
    match p.funcs[j]? with | some F => isOddCand F | none => false

/-- Count of oversized (`> 512` blocks) odd-entry summary candidates in `p`. -/
def bigOddCandCount (p : Program) : Nat :=
  (List.range p.funcs.size).countP fun j =>
    match p.funcs[j]? with | some F => isBigOddCand F | none => false

/-- `p` exceeds `localSums`'s cap even excluding index `fi`, guaranteeing `localSums = #[]`
across arbitrarily many single-function updates at `fi`. -/
def OverCapExcept (p : Program) (fi : FunId) : Prop :=
  65 ≤ ((List.range p.funcs.size).countP fun j =>
    decide (j ≠ fi) && match p.funcs[j]? with | some F => isOddCand F | none => false) ∨
  1 ≤ ((List.range p.funcs.size).countP fun j =>
    decide (j ≠ fi) && match p.funcs[j]? with | some F => isBigOddCand F | none => false)

/-- `p` exceeds `localSums`'s cap with a margin of ≥ 1 function, implying `OverCapExcept p fi`
for every `fi`. -/
def SumsOverCap (p : Program) : Prop :=
  66 ≤ oddCandCount p ∨ 2 ≤ bigOddCandCount p

/-- Two programs share the same `localSums` environment (either both exceed `localSums`'s cap
with margin ≥ 1, or they agree on every odd-entry summary candidate). -/
def SumEnvEq (p q : Program) : Prop :=
  (SumsOverCap p ∧ SumsOverCap q) ∨ ExactSumEnvEq p q

/-- Pointwise `localSums` environment equivalence at index `fi` (preserved across arbitrarily
many `set! fi G` updates at `fi`). -/
def SumEnvEqAt (fi : FunId) (p q : Program) : Prop :=
  (OverCapExcept p fi ∧ OverCapExcept q fi) ∨ ExactSumEnvEq p q

private theorem countP_range_change_one (n fi : Nat) (f g : Nat → Bool)
    (hlt : fi < n) (hag : ∀ j, j < n → j ≠ fi → f j = g j) :
    (List.range n).countP g + (if f fi then 1 else 0) =
    (List.range n).countP f + (if g fi then 1 else 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [List.range_succ, List.countP_append, List.countP_append,
        List.countP_singleton, List.countP_singleton]
      by_cases hfn : fi = n
      · subst hfn
        have heq : (List.range fi).countP g = (List.range fi).countP f := by
          apply List.countP_congr
          intro j hj
          have hjlt := List.mem_range.mp hj
          rw [hag j (by omega) (by omega)]
        rw [heq]; omega
      · have hih := ih (by omega) (fun j hj hne => hag j (by omega) hne)
        have hn := hag n (by omega) (Ne.symm hfn)
        rw [hn]; omega

private theorem countP_range_except (n fi : Nat) (f : Nat → Bool) :
    ((List.range n).countP fun j => decide (j ≠ fi) && f j) +
      (if fi < n ∧ f fi = true then 1 else 0) = (List.range n).countP f := by
  by_cases hlt : fi < n
  · have h := countP_range_change_one n fi f (fun j => decide (j ≠ fi) && f j) hlt (fun j _ hne => by
      simp [hne])
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero] at h
    have hcond : (fi < n ∧ f fi = true) ↔ f fi = true := by simp [hlt]
    by_cases hff : f fi = true
    · simp [hlt, hff] at h ⊢; omega
    · simp [hlt, hff] at h ⊢; omega
  · have hcond : ¬ (fi < n ∧ f fi = true) := fun hc => hlt hc.1
    simp only [hcond, ↓reduceIte, Nat.add_zero]
    apply List.countP_congr
    intro j hj
    have hjlt := List.mem_range.mp hj
    have hne : j ≠ fi := by omega
    simp [hne]

private theorem countP_range_except_ge {n fi k : Nat} {f : Nat → Bool}
    (h : k + 1 ≤ (List.range n).countP f) :
    k ≤ (List.range n).countP fun j => decide (j ≠ fi) && f j := by
  have hce := countP_range_except n fi f
  split at hce <;> omega

private theorem countP_range_except_le {n fi : Nat} {f : Nat → Bool} :
    ((List.range n).countP fun j => decide (j ≠ fi) && f j) ≤ (List.range n).countP f := by
  have hce := countP_range_except n fi f
  omega

private theorem overCapExcept_of_sumsOverCap {p : Program} (h : SumsOverCap p) (fi : FunId) :
    OverCapExcept p fi := by
  unfold SumsOverCap oddCandCount bigOddCandCount at h
  unfold OverCapExcept
  rcases h with h1 | h2
  · left; exact countP_range_except_ge h1
  · right; exact countP_range_except_ge h2

private theorem overCapExcept_set! {p : Program} {fi : FunId} (h : OverCapExcept p fi) (G : Func) :
    OverCapExcept { p with funcs := p.funcs.set! fi G } fi := by
  unfold OverCapExcept at h ⊢
  have hsz : (p.funcs.set! fi G).size = p.funcs.size := by simp [Array.set!_eq_setIfInBounds]
  rw [hsz]
  have hc1 : ((List.range p.funcs.size).countP fun j =>
      decide (j ≠ fi) && match (p.funcs.set! fi G)[j]? with | some F => isOddCand F | none => false) =
    ((List.range p.funcs.size).countP fun j =>
      decide (j ≠ fi) && match p.funcs[j]? with | some F => isOddCand F | none => false) := by
    apply List.countP_congr
    intro j _
    by_cases hji : j = fi
    · simp [hji]
    · simp [hji, Array.set!_eq_setIfInBounds, Ne.symm hji]
  have hc2 : ((List.range p.funcs.size).countP fun j =>
      decide (j ≠ fi) && match (p.funcs.set! fi G)[j]? with | some F => isBigOddCand F | none => false) =
    ((List.range p.funcs.size).countP fun j =>
      decide (j ≠ fi) && match p.funcs[j]? with | some F => isBigOddCand F | none => false) := by
    apply List.countP_congr
    intro j _
    by_cases hji : j = fi
    · simp [hji]
    · simp [hji, Array.set!_eq_setIfInBounds, Ne.symm hji]
  rw [hc1, hc2]
  exact h

theorem sumEnvEq_refl (p : Program) : SumEnvEq p p :=
  .inr ⟨rfl, fun _ _ => rfl⟩

theorem sumEnvEqAt_of_sumEnvEq {p q : Program} (h : SumEnvEq p q) (fi : FunId) :
    SumEnvEqAt fi p q :=
  h.elim (fun ⟨hp, hq⟩ => .inl ⟨overCapExcept_of_sumsOverCap hp fi, overCapExcept_of_sumsOverCap hq fi⟩) .inr

private theorem exactSumEnvEq_set!_both {p q : Program} (h : ExactSumEnvEq p q) (fi : FunId)
    (G : Func) :
    ExactSumEnvEq { p with funcs := p.funcs.set! fi G } { q with funcs := q.funcs.set! fi G } := by
  refine ⟨by simp [Array.set!_eq_setIfInBounds, h.1], fun j hj => ?_⟩
  by_cases hji : j = fi
  · subst hji
    by_cases hlt : j < p.funcs.size
    · have hltq : j < q.funcs.size := h.1 ▸ hlt
      simp [Array.set!_eq_setIfInBounds, hlt, hltq]
    · have hltq : ¬ j < q.funcs.size := h.1 ▸ hlt
      simp [Array.set!_eq_setIfInBounds, hlt, hltq]
  · have hsp : (p.funcs.set! fi G)[j]? = p.funcs[j]? := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
    have hsq : (q.funcs.set! fi G)[j]? = q.funcs[j]? := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
    rw [hsp, hsq] at hj ⊢
    exact h.2 j hj

theorem sumEnvEqAt_set!_both {p q : Program} {fi : FunId} (h : SumEnvEqAt fi p q) (G : Func) :
    SumEnvEqAt fi { p with funcs := p.funcs.set! fi G } { q with funcs := q.funcs.set! fi G } :=
  h.elim (fun ⟨hp, hq⟩ => .inl ⟨overCapExcept_set! hp G, overCapExcept_set! hq G⟩)
    (fun he => .inr (exactSumEnvEq_set!_both he fi G))

private theorem exactSumEnvEq_set!_nonCand {p q : Program} (h : ExactSumEnvEq p q) {fi : FunId}
    {F G : Func} (hF : q.funcs[fi]? = some F)
    (hNoneF : (oddDispatchIdxs F).isNone = true)
    (hNoneG : (oddDispatchIdxs G).isNone = true) :
    ExactSumEnvEq p { q with funcs := q.funcs.set! fi G } := by
  have hlt : fi < q.funcs.size := (Array.getElem?_eq_some_iff.mp hF).1
  refine ⟨by simp [Array.set!_eq_setIfInBounds, h.1], fun j hj => ?_⟩
  by_cases hji : j = fi
  · subst hji
    have hset : (q.funcs.set! j G)[j]? = some G := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hlt]
    rw [hset] at hj
    rcases hj with hp | hq
    · have hpq := h.2 j (.inl hp)
      rw [hpq, hF] at hp
      cases hodd : oddDispatchIdxs F with
      | none => simp [hodd] at hp
      | some _ => simp [hodd] at hNoneF
    · cases hodd : oddDispatchIdxs G with
      | none => simp [hodd] at hq
      | some _ => simp [hodd] at hNoneG
  · have hset : (q.funcs.set! fi G)[j]? = q.funcs[j]? := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
    rw [hset] at hj ⊢
    exact h.2 j hj

theorem sumEnvEq_set!_nonCand {p q : Program} (h : SumEnvEq p q) {fi : FunId}
    {F G : Func} (hF : q.funcs[fi]? = some F)
    (hNoneF : (oddDispatchIdxs F).isNone = true)
    (hNoneG : (oddDispatchIdxs G).isNone = true) :
    SumEnvEq p { q with funcs := q.funcs.set! fi G } := by
  rcases h with ⟨hp, hq⟩ | he
  · left
    refine ⟨hp, ?_⟩
    have hlt : fi < q.funcs.size := (Array.getElem?_eq_some_iff.mp hF).1
    have hoddF : isOddCand F = false := by unfold isOddCand; cases h0 : oddDispatchIdxs F <;> simp [h0] at hNoneF ⊢
    have hoddG : isOddCand G = false := by unfold isOddCand; cases h0 : oddDispatchIdxs G <;> simp [h0] at hNoneG ⊢
    have hbigF : isBigOddCand F = false := by unfold isBigOddCand; cases h0 : oddDispatchIdxs F <;> simp [h0] at hNoneF ⊢
    have hbigG : isBigOddCand G = false := by unfold isBigOddCand; cases h0 : oddDispatchIdxs G <;> simp [h0] at hNoneG ⊢
    have hoc : oddCandCount { q with funcs := q.funcs.set! fi G } = oddCandCount q := by
      unfold oddCandCount
      simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      apply List.countP_congr
      intro j _
      by_cases hji : j = fi
      · subst hji; rw [hF, Array.getElem?_setIfInBounds]; simp [hlt, hoddF, hoddG]
      · rw [Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
    have hbc : bigOddCandCount { q with funcs := q.funcs.set! fi G } = bigOddCandCount q := by
      unfold bigOddCandCount
      simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      apply List.countP_congr
      intro j _
      by_cases hji : j = fi
      · subst hji; rw [hF, Array.getElem?_setIfInBounds]; simp [hlt, hbigF, hbigG]
      · rw [Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
    unfold SumsOverCap at hq ⊢; rw [hoc, hbc]; exact hq
  · exact .inr (exactSumEnvEq_set!_nonCand he hF hNoneF hNoneG)

private theorem sumCandidates_eq_of_sumEnvEq {p q : Program} (h : ExactSumEnvEq p q) :
    sumCandidates p = sumCandidates q ∧
    ∀ c ∈ sumCandidates p, p.funcs[c.1]? = q.funcs[c.1]? := by
  unfold sumCandidates
  rw [h.1]
  have hfn : ∀ (fi : Nat), (match p.funcs[fi]? with | some F => (oddDispatchIdxs F).map (fi, ·) | none => none) =
      (match q.funcs[fi]? with | some F => (oddDispatchIdxs F).map (fi, ·) | none => none) := by
    intro fi
    cases hp : p.funcs[fi]? with
    | none =>
        cases hq : q.funcs[fi]? with
        | none => rfl
        | some G =>
            cases hodd : oddDispatchIdxs G with
            | none => simp [hodd]
            | some idxs =>
                have heq := h.2 fi (.inr (by simp [hq, hodd]))
                rw [hp, hq] at heq; cases heq
    | some F =>
        cases hodd : oddDispatchIdxs F with
        | some idxs =>
            have heq := h.2 fi (.inl (by simp [hp, hodd]))
            rw [← heq, hp]
        | none =>
            cases hq : q.funcs[fi]? with
            | none => simp [hodd]
            | some G =>
                cases hoddG : oddDispatchIdxs G with
                | none => simp [hodd, hoddG]
                | some idxs =>
                    have heq := h.2 fi (.inr (by simp [hq, hoddG]))
                    have hFG : F = G := Option.some.inj (hp.symm.trans (heq.trans hq))
                    exact False.elim (by cases (hodd.symm.trans (hFG ▸ hoddG)))
  constructor
  · congr 1; funext fi; exact hfn fi
  · intro c hc
    rw [List.mem_filterMap] at hc
    obtain ⟨fi, _, hmap⟩ := hc
    cases hp : p.funcs[fi]? with
    | none => simp [hp] at hmap
    | some F =>
        simp only [hp] at hmap
        cases hodd : oddDispatchIdxs F with
        | none => simp [hodd] at hmap
        | some idxs =>
            simp only [hodd, Option.map_some, Option.some.injEq] at hmap
            subst hmap
            exact h.2 fi (.inl (by simp [hp, hodd]))

private theorem inferSumTable_eq {p q : Program} (hsz : p.funcs.size = q.funcs.size)
    (cands : List (FunId × List Nat)) (hc : ∀ c ∈ cands, p.funcs[c.1]? = q.funcs[c.1]?) :
    inferSumTable p cands = inferSumTable q cands ∧
    ∀ (g : Nat) (s : CallSummary), (inferSumTable p cands)[g]? = some (some s) → p.funcs[g]? = q.funcs[g]? := by
  unfold inferSumTable
  rw [hsz]
  let base : Array (Option CallSummary) :=
    cands.foldl (init := Array.replicate q.funcs.size none) fun t (fi, odd) =>
      t.set! fi (some { odd, blocks := #[] })
  have hbaseSome : ∀ (cs : List (FunId × List Nat)) (init : Array (Option CallSummary)),
      (∀ (g : Nat) (s : CallSummary), init[g]? = some (some s) → p.funcs[g]? = q.funcs[g]?) →
      (∀ c ∈ cs, p.funcs[c.1]? = q.funcs[c.1]?) →
      ∀ (g : Nat) (s : CallSummary), (cs.foldl (init := init) fun t (fi, odd) => t.set! fi (some { odd, blocks := #[] }))[g]? =
        some (some s) → p.funcs[g]? = q.funcs[g]? := by
    intro cs
    induction cs with
    | nil => intro init hi _ g s hgs; exact hi g s hgs
    | cons c rest ih =>
        intro init hi hcs g s hgs
        simp only [List.foldl_cons] at hgs
        apply ih _ _ (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) g s hgs
        intro g' s' hg'
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hg'
        by_cases hge : c.1 = g'
        · subst hge; exact hcs c (List.mem_cons_self ..)
        · simp only [hge, ↓reduceIte] at hg'; exact hi g' s' hg'
  have hstep : ∀ (cs : List (FunId × List Nat)) (init : Array (Option CallSummary)),
      (∀ (g : Nat) (s : CallSummary), init[g]? = some (some s) → p.funcs[g]? = q.funcs[g]?) →
      (∀ c ∈ cs, p.funcs[c.1]? = q.funcs[c.1]?) →
      cs.foldl (init := init) (fun t (fi, odd) =>
        match p.funcs[fi]? with | some F => t.set! fi (some { odd, blocks := inferSumBlocks base F odd }) | none => t) =
      cs.foldl (init := init) (fun t (fi, odd) =>
        match q.funcs[fi]? with | some F => t.set! fi (some { odd, blocks := inferSumBlocks base F odd }) | none => t) ∧
      ∀ (g : Nat) (s : CallSummary), (cs.foldl (init := init) fun t (fi, odd) =>
        match p.funcs[fi]? with | some F => t.set! fi (some { odd, blocks := inferSumBlocks base F odd }) | none => t)[g]? =
        some (some s) → p.funcs[g]? = q.funcs[g]? := by
    intro cs
    induction cs with
    | nil => intro init hi _; exact ⟨rfl, hi⟩
    | cons c rest ih =>
        intro init hi hcs
        have hc0 : p.funcs[c.1]? = q.funcs[c.1]? := hcs c (List.mem_cons_self ..)
        have hrest : ∀ x ∈ rest, p.funcs[x.1]? = q.funcs[x.1]? := fun x hx => hcs x (List.mem_cons_of_mem _ hx)
        simp only [List.foldl_cons, hc0]
        cases hqf : q.funcs[c.1]? with
        | none => exact ih init hi hrest
        | some F =>
            apply ih _ _ hrest
            intro g' s' hg'
            dsimp only at hg'
            rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hg'
            by_cases hge : c.1 = g'
            · subst hge; exact hc0
            · simp only [hge, ↓reduceIte] at hg'; exact hi g' s' hg'
  have hbaseValid : ∀ (g : Nat) (s : CallSummary), base[g]? = some (some s) → p.funcs[g]? = q.funcs[g]? :=
    hbaseSome cands (Array.replicate q.funcs.size none) (fun g s h => by
      rw [Array.getElem?_replicate] at h; split at h <;> cases h) hc
  exact hstep cands base hbaseValid hc

private theorem checkSummaries_eq_of_agree {p q : Program} (sums : Array (Option CallSummary))
    (h : ∀ (g : Nat) (s : CallSummary), sums[g]? = some (some s) → p.funcs[g]? = q.funcs[g]?) :
    checkSummaries p sums = checkSummaries q sums := by
  unfold checkSummaries
  congr 1
  funext g
  cases hsg : sums[g]? with
  | none => rfl
  | some o =>
      cases o with
      | none => rfl
      | some s =>
          unfold checkSummary
          rw [h g s hsg, hsg]

private theorem sumsFix_eq {p q : Program} (hsz : p.funcs.size = q.funcs.size) :
    ∀ (fuel : Nat) (cands : List (FunId × List Nat)),
      (∀ c ∈ cands, p.funcs[c.1]? = q.funcs[c.1]?) →
      sumsFix p cands fuel = sumsFix q cands fuel
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, c :: cs, hc => by
      unfold sumsFix
      obtain ⟨htab, hdom⟩ := inferSumTable_eq hsz (c :: cs) hc
      have hchk := checkSummaries_eq_of_agree (inferSumTable p (c :: cs)) hdom
      dsimp only
      rw [← htab, hchk]
      split
      · rfl
      · have hfilt : (c :: cs).filter (fun (fi, _) => checkSummary p (inferSumTable p (c :: cs)) fi) =
            (c :: cs).filter (fun (fi, _) => checkSummary q (inferSumTable p (c :: cs)) fi) := by
          apply List.filter_congr
          intro x hx
          rcases x with ⟨fi, odd⟩
          dsimp only
          have hfi : p.funcs[fi]? = q.funcs[fi]? := hc (fi, odd) hx
          unfold checkSummary
          rw [hfi]
        rw [hfilt]
        exact sumsFix_eq hsz fuel _ (fun x hx => hc x (List.mem_filter.mp hx).1)

theorem progSums_eq_of_sumEnvEq {p q : Program} (h : ExactSumEnvEq p q) :
    progSums p = progSums q := by
  unfold progSums
  obtain ⟨hcands, hagree⟩ := sumCandidates_eq_of_sumEnvEq h
  rw [← hcands]
  exact sumsFix_eq h.1 _ _ hagree

private theorem filterMap_length_eq_countP {α β : Type} (l : List α) (f : α → Option β) :
    (l.filterMap f).length = l.countP (fun x => (f x).isSome) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.filterMap_cons, List.countP_cons]
      cases f a with
      | none => simpa using ih
      | some b => simp [ih]

private theorem localSums_eq_empty_of_overCapExcept {p : Program} {fi : FunId}
    (h : OverCapExcept p fi) : localSums p = #[] := by
  unfold localSums
  dsimp only
  have hcondFalse : (decide ((sumCandidates p).length ≤ 64) &&
      (sumCandidates p).all fun (j, _) => decide (((p.funcs[j]?.map (·.blocks.size)).getD 0) ≤ 512)) = false := by
    rcases h with hodd | hbig
    · have hlen : (sumCandidates p).length = oddCandCount p := by
        unfold sumCandidates oddCandCount
        rw [filterMap_length_eq_countP]
        apply List.countP_congr
        intro j _
        cases p.funcs[j]? with
        | none => simp
        | some F => unfold isOddCand; cases oddDispatchIdxs F <;> simp
      have hge65 : 65 ≤ (sumCandidates p).length := by
        rw [hlen]; unfold oddCandCount
        exact Nat.le_trans hodd countP_range_except_le
      have hnotle : ¬ (sumCandidates p).length ≤ 64 := by omega
      simp [hnotle]
    · have hpos : 0 < bigOddCandCount p := by
        unfold bigOddCandCount
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hbig countP_range_except_le)
      obtain ⟨j, hj, hjb⟩ := List.countP_pos_iff.mp hpos
      cases hpj : p.funcs[j]? with
      | none => simp [hpj] at hjb
      | some F =>
          rw [hpj] at hjb
          unfold isBigOddCand at hjb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hjb
          cases hodd : oddDispatchIdxs F with
          | none => simp [hodd] at hjb
          | some idxs =>
              have hmem : (j, idxs) ∈ sumCandidates p := by
                unfold sumCandidates
                rw [List.mem_filterMap]
                exact ⟨j, hj, by simp [hpj, hodd]⟩
              have hallF : ((sumCandidates p).all fun (k, _) =>
                  decide (((p.funcs[k]?.map (·.blocks.size)).getD 0) ≤ 512)) = false := by
                cases hall : ((sumCandidates p).all fun (k, _) =>
                    decide (((p.funcs[k]?.map (·.blocks.size)).getD 0) ≤ 512)) with
                | false => rfl
                | true =>
                    have hk := List.all_eq_true.mp hall (j, idxs) hmem
                    simp only [hpj, Option.map_some, Option.getD_some, decide_eq_true_eq] at hk
                    omega
              simp [hallF]
  rw [hcondFalse]; rfl

theorem localSums_eq_of_sumEnvEqAt {p q : Program} {fi : FunId} (h : SumEnvEqAt fi p q) :
    localSums p = localSums q := by
  rcases h with ⟨hp, hq⟩ | he
  · rw [localSums_eq_empty_of_overCapExcept hp, localSums_eq_empty_of_overCapExcept hq]
  · unfold localSums
    dsimp only
    obtain ⟨hcands, hagree⟩ := sumCandidates_eq_of_sumEnvEq he
    rw [← hcands]
    have hall : (sumCandidates p).all (fun (fi, _) => ((p.funcs[fi]?.map (·.blocks.size)).getD 0) ≤ 512) =
        (sumCandidates p).all (fun (fi, _) => ((q.funcs[fi]?.map (·.blocks.size)).getD 0) ≤ 512) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor
      · intro hp ⟨fi, odd⟩ hx
        have hfi := hagree (fi, odd) hx
        have hp' := hp (fi, odd) hx
        dsimp only at hfi hp' ⊢
        rw [← hfi]; exact hp'
      · intro hq ⟨fi, odd⟩ hx
        have hfi := hagree (fi, odd) hx
        have hq' := hq (fi, odd) hx
        dsimp only at hfi hq' ⊢
        rw [hfi]; exact hq'
    rw [hall, progSums_eq_of_sumEnvEq he]

theorem localSums_eq_of_sumEnvEq {p q : Program} (h : SumEnvEq p q) :
    localSums p = localSums q :=
  localSums_eq_of_sumEnvEqAt (sumEnvEqAt_of_sumEnvEq h 0)

/-- `q` preserves `p.funcs.size` and every function index other than `fi`. -/
def OnlyChangedAt (p q : Program) (fi : FunId) : Prop :=
  p.funcs.size = q.funcs.size ∧ ∀ j, j ≠ fi → p.funcs[j]? = q.funcs[j]?

theorem onlyChangedAt_refl (p : Program) (fi : FunId) : OnlyChangedAt p p fi :=
  ⟨rfl, fun _ _ => rfl⟩

theorem onlyChangedAt_trans {p q r : Program} {fi : FunId}
    (h1 : OnlyChangedAt p q fi) (h2 : OnlyChangedAt q r fi) : OnlyChangedAt p r fi :=
  ⟨h1.1.trans h2.1, fun j hj => (h1.2 j hj).trans (h2.2 j hj)⟩

theorem onlyChangedAt_set! (p : Program) (fi : FunId) (G : Func) :
    OnlyChangedAt p { p with funcs := p.funcs.set! fi G } fi :=
  ⟨by simp [Array.set!_eq_setIfInBounds], fun j hj => by
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hj]⟩

/-- Refresh cached `sums` (invariant: `sums = localSums p`) after a single-function
update at `fi` producing `q`. O(1) whenever `q.funcs[fi] == p.funcs[fi]` or neither
has an odd-entry dispatch (`oddDispatchIdxs`); recomputes `localSums q` otherwise. -/
def refreshSums (p q : Program) (sums : Array (Option CallSummary)) (fi : FunId) :
    Array (Option CallSummary) :=
  if p.funcs.size != q.funcs.size then localSums q
  else match p.funcs[fi]?, q.funcs[fi]? with
  | some F, some G =>
      if G == F || ((oddDispatchIdxs F).isNone && (oddDispatchIdxs G).isNone) then sums
      else localSums q
  | _, _ => localSums q

theorem refreshSums_eq {p q : Program} {fi : FunId} (h : OnlyChangedAt p q fi) :
    refreshSums p q (localSums p) fi = localSums q := by
  unfold refreshSums
  have hsz : (p.funcs.size != q.funcs.size) = false := by simp [h.1]
  simp only [hsz, Bool.false_eq_true, ↓reduceIte]
  cases hp : p.funcs[fi]? with
  | none => rfl
  | some F =>
      cases hq : q.funcs[fi]? with
      | none => rfl
      | some G =>
          dsimp only
          split
          · rename_i hc
            apply localSums_eq_of_sumEnvEq
            right
            refine ⟨h.1, fun j hj => ?_⟩
            by_cases hji : j = fi
            · subst hji
              simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hc
              rcases hc with hGF | ⟨hNF, hNG⟩
              · rw [hp, hq, hGF]
              · rw [hp, hq] at hj
                rcases hj with h1 | h2
                · cases hodd : oddDispatchIdxs F <;> simp [hodd] at h1 hNF
                · cases hodd : oddDispatchIdxs G <;> simp [hodd] at h2 hNG
            · exact h.2 j hji
          · rfl

theorem array_set!_eq_self_iff {α : Type} [DecidableEq α] (a : Array α) {fi : Nat}
    {F G : α} (hF : a[fi]? = some F) :
    (a.set! fi G == a) = (G == F) := by
  have hlt : fi < a.size := (Array.getElem?_eq_some_iff.mp hF).1
  cases hgf : (G == F) with
  | true =>
      have heq : G = F := beq_iff_eq.mp hgf
      subst heq
      rw [beq_iff_eq]
      apply Array.ext
      · simp [Array.set!_eq_setIfInBounds]
      · intro i hi1 hi2
        have hget : (a.set! fi G)[i]? = a[i]? := by
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
          by_cases hfi : fi = i
          · subst hfi
            simp only [↓reduceIte, hlt]
            exact hF.symm
          · simp [hfi]
        rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2] at hget
        exact Option.some.inj hget
  | false =>
      have hne : G ≠ F := fun heq => by simp [heq] at hgf
      cases hset : (a.set! fi G == a) with
      | false => rfl
      | true =>
          exfalso
          have heq : a.set! fi G = a := beq_iff_eq.mp hset
          have h1 : (a.set! fi G)[fi]? = some G := by
            rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hlt]
          rw [heq, hF] at h1
          exact hne (Option.some.inj h1).symm

theorem prog_set!_eq_self_iff (p : Program) {fi : FunId} {F G : Func}
    (hF : p.funcs[fi]? = some F) :
    ({ p with funcs := p.funcs.set! fi G } == p) = (G == F) := by
  cases hgf : (G == F) with
  | true =>
      have h1 : p.funcs.set! fi G = p.funcs := beq_iff_eq.mp (by rw [array_set!_eq_self_iff p.funcs hF, hgf])
      rw [beq_iff_eq]
      cases p
      simp only [h1]
  | false =>
      have h1 : p.funcs.set! fi G ≠ p.funcs := by
        intro heq
        have := array_set!_eq_self_iff p.funcs (G := G) hF
        rw [heq, beq_self_eq_true] at this
        rw [hgf] at this
        cases this
      cases hpeq : ({ p with funcs := p.funcs.set! fi G } == p) with
      | false => rfl
      | true =>
          exfalso
          have heq : ({ p with funcs := p.funcs.set! fi G } : Program) = p := beq_iff_eq.mp hpeq
          exact h1 (congrArg Program.funcs heq)

theorem prog_set!_self (p : Program) {fi : FunId} {F : Func} (hF : p.funcs[fi]? = some F) :
    ({ p with funcs := p.funcs.set! fi F } : Program) = p :=
  beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hF]; exact beq_self_eq_true _)

theorem set!_set!_same {α : Type} (a : Array α) (fi : Nat) (x y : α) :
    (a.set! fi x).set! fi y = a.set! fi y := by
  apply Array.ext
  · simp [Array.set!_eq_setIfInBounds]
  · intro i hi1 hi2
    have hget : ((a.set! fi x).set! fi y)[i]? = (a.set! fi y)[i]? := by
      simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2] at hget
    exact Option.some.inj hget

theorem sumEnvEq_step_ok {p q : Program} (hsumP : SumEnvEq p q) {fi : FunId} {F G : Func}
    (hqfi : q.funcs[fi]? = some F)
    (hok : ((G == F) || ((oddDispatchIdxs F).isNone && (oddDispatchIdxs G).isNone)) = true) :
    SumEnvEq p { q with funcs := q.funcs.set! fi G } := by
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hok
  rcases hok with hGF | ⟨hNF, hNG⟩
  · rw [hGF, prog_set!_self q hqfi]; exact hsumP
  · exact sumEnvEq_set!_nonCand hsumP hqfi hNF hNG

/-- O(1)-maintained tracker of `SumEnvEq p q`: maintains both exact odd-candidate agreement AND
whether `p`/`q` stay strictly above `localSums`'s cap (`oddCnt ≥ 66 || bigOddCnt ≥ 2`), so
large closures never lose speculative parallel caches when an odd-dispatch function is edited. -/
structure SumTrack where
  exact : Bool
  initOver : Bool
  oddCnt : Nat
  bigOddCnt : Nat

def SumTrack.dirty : SumTrack :=
  { exact := false, initOver := false, oddCnt := 0, bigOddCnt := 0 }

def SumTrack.init (p : Program) : SumTrack :=
  let oc := oddCandCount p
  let bc := bigOddCandCount p
  { exact := true, initOver := decide (66 ≤ oc) || decide (2 ≤ bc), oddCnt := oc, bigOddCnt := bc }

def SumTrack.isClean (t : SumTrack) : Bool :=
  t.exact || (t.initOver && (decide (66 ≤ t.oddCnt) || decide (2 ≤ t.bigOddCnt)))

def SumTrack.step (t : SumTrack) (F G : Func) : SumTrack :=
  if G == F then t
  else
    let exact' := t.exact && ((oddDispatchIdxs F).isNone && (oddDispatchIdxs G).isNone)
    let oc' := if t.initOver then t.oddCnt - (if isOddCand F then 1 else 0) + (if isOddCand G then 1 else 0) else 0
    let bc' := if t.initOver then t.bigOddCnt - (if isBigOddCand F then 1 else 0) + (if isBigOddCand G then 1 else 0) else 0
    { exact := exact', initOver := t.initOver, oddCnt := oc', bigOddCnt := bc' }

def SumTrack.Valid (p q : Program) (t : SumTrack) : Prop :=
  (t.exact = true → ExactSumEnvEq p q) ∧
  (t.initOver = true → SumsOverCap p ∧ t.oddCnt = oddCandCount q ∧ t.bigOddCnt = bigOddCandCount q)

theorem SumTrack.valid_dirty (p q : Program) : SumTrack.Valid p q SumTrack.dirty :=
  ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem SumTrack.valid_init (p : Program) : SumTrack.Valid p p (SumTrack.init p) := by
  refine ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩, fun hi => ?_⟩
  unfold SumTrack.init at hi
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
  exact ⟨hi, rfl, rfl⟩

theorem SumTrack.sumEnvEq_of_clean {p q : Program} {t : SumTrack}
    (hv : SumTrack.Valid p q t) (hc : t.isClean = true) : SumEnvEq p q := by
  unfold SumTrack.isClean at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with hex | ⟨hio, hcap⟩
  · exact .inr (hv.1 hex)
  · obtain ⟨hp, hoc, hbc⟩ := hv.2 hio
    left
    refine ⟨hp, ?_⟩
    unfold SumsOverCap; rw [← hoc, ← hbc]; exact hcap

private theorem oddCandCount_set! {q : Program} {fi : FunId} {F G : Func}
    (hqfi : q.funcs[fi]? = some F) :
    oddCandCount { q with funcs := q.funcs.set! fi G } =
      oddCandCount q - (if isOddCand F then 1 else 0) + (if isOddCand G then 1 else 0) := by
  have hlt : fi < q.funcs.size := (Array.getElem?_eq_some_iff.mp hqfi).1
  unfold oddCandCount
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  have h := countP_range_change_one q.funcs.size fi
    (fun j => match q.funcs[j]? with | some H => isOddCand H | none => false)
    (fun j => match (q.funcs.setIfInBounds fi G)[j]? with | some H => isOddCand H | none => false)
    hlt (fun j _ hne => by rw [Array.getElem?_setIfInBounds]; simp [Ne.symm hne])
  have hge : (if isOddCand F then 1 else 0) ≤
      (List.range q.funcs.size).countP (fun j => match q.funcs[j]? with | some H => isOddCand H | none => false) := by
    cases ho : isOddCand F with
    | false => simp
    | true =>
        simp only [↓reduceIte]
        have hpos : 0 < (List.range q.funcs.size).countP (fun j => match q.funcs[j]? with | some H => isOddCand H | none => false) :=
          List.countP_pos_iff.mpr ⟨fi, List.mem_range.mpr hlt, by rw [hqfi]; exact ho⟩
        omega
  have hset : (q.funcs.setIfInBounds fi G)[fi]? = some G := by
    rw [Array.getElem?_setIfInBounds]; simp [hlt]
  rw [hqfi, hset] at h
  dsimp only at h
  omega

private theorem bigOddCandCount_set! {q : Program} {fi : FunId} {F G : Func}
    (hqfi : q.funcs[fi]? = some F) :
    bigOddCandCount { q with funcs := q.funcs.set! fi G } =
      bigOddCandCount q - (if isBigOddCand F then 1 else 0) + (if isBigOddCand G then 1 else 0) := by
  have hlt : fi < q.funcs.size := (Array.getElem?_eq_some_iff.mp hqfi).1
  unfold bigOddCandCount
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  have h := countP_range_change_one q.funcs.size fi
    (fun j => match q.funcs[j]? with | some H => isBigOddCand H | none => false)
    (fun j => match (q.funcs.setIfInBounds fi G)[j]? with | some H => isBigOddCand H | none => false)
    hlt (fun j _ hne => by rw [Array.getElem?_setIfInBounds]; simp [Ne.symm hne])
  have hge : (if isBigOddCand F then 1 else 0) ≤
      (List.range q.funcs.size).countP (fun j => match q.funcs[j]? with | some H => isBigOddCand H | none => false) := by
    cases ho : isBigOddCand F with
    | false => simp
    | true =>
        simp only [↓reduceIte]
        have hpos : 0 < (List.range q.funcs.size).countP (fun j => match q.funcs[j]? with | some H => isBigOddCand H | none => false) :=
          List.countP_pos_iff.mpr ⟨fi, List.mem_range.mpr hlt, by rw [hqfi]; exact ho⟩
        omega
  have hset : (q.funcs.setIfInBounds fi G)[fi]? = some G := by
    rw [Array.getElem?_setIfInBounds]; simp [hlt]
  rw [hqfi, hset] at h
  dsimp only at h
  omega

theorem SumTrack.valid_step {p q : Program} {t : SumTrack} {fi : FunId} {F G : Func}
    (hv : SumTrack.Valid p q t) (hqfi : q.funcs[fi]? = some F) :
    SumTrack.Valid p { q with funcs := q.funcs.set! fi G } (t.step F G) := by
  unfold SumTrack.step
  cases hgf : (G == F) with
  | true =>
      have heq : G = F := beq_iff_eq.mp hgf
      rw [heq, prog_set!_self q hqfi]
      exact hv
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hex => ?_, fun hio => ?_⟩
      · simp only [Bool.and_eq_true] at hex
        exact exactSumEnvEq_set!_nonCand (hv.1 hex.1) hqfi hex.2.1 hex.2.2
      · dsimp only at hio
        obtain ⟨hp, hoc, hbc⟩ := hv.2 hio
        refine ⟨hp, ?_, ?_⟩
        · dsimp only; simp only [hio, ↓reduceIte, hoc, oddCandCount_set! hqfi]
        · dsimp only; simp only [hio, ↓reduceIte, hbc, bigOddCandCount_set! hqfi]

/-! ## Generic Combinator 1: Parallel All-Function Pass (`parAllPassWithSums`)

Parallelizes `fis.foldl step p` (used by `slowExitPass` and `tailLoopPass`).
Tracks `SumTrack` (keeping large closures with ≥ 66 odd-dispatch candidates or ≥ 2 oversized
odd-dispatch candidates 100% cache-hot across every function) AND performs up to `reSpec = 4`
parallel re-speculation waves if `SumTrack` invalidates on a small/medium closure. -/

/-- Speculative wave-re-speculating replay for `parAllPassWithSums` (structural on `fis`). -/
def parAllReplay (workers : Nat) (weight : Nat → Nat)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → Program × Array (Option CallSummary)) :
    List FunId → Nat → Program → Array (Option Func) → Program → Array (Option CallSummary) →
    SumTrack → Bool → Program × Array (Option CallSummary)
  | [], _, _, _, q, sums, _, _ => (q, sums)
  | fi :: fis, reSpec, p, spec, q, sums, st, ifaceClean =>
      if st.isClean && ifaceClean && decide (fi < p.funcs.size) && (q.funcs[fi]? == p.funcs[fi]?) then
        match q.funcs[fi]?, spec[fi]? with
        | some F, some (some G) =>
            let q' : Program := if G == F then q else { q with funcs := q.funcs.set! fi G }
            let ifOk := G == F || funcIfaceEqB F G
            let st' := st.step F G
            let sums' := if st'.isClean then sums else localSums q'
            if !st'.isClean && reSpec > 0 && decide (2 * workers ≤ fis.length) && decide (1 < workers) then
              let fisArr := fis.toArray
              let computed := parMapRangeWeighted workers
                (fun k => weight (fisArr[k]?.getD 0)) fisArr.size fun k =>
                  match fisArr[k]? with
                  | some fj => (fj, (stepWithSums q' sums' fj).1.funcs[fj]?)
                  | none => (0, none)
              let spec' := computed.foldl (init := Array.replicate q'.funcs.size none) fun acc (fj, g?) =>
                match g? with | some G' => acc.set! fj (some G') | none => acc
              parAllReplay workers weight stepWithSums fis (reSpec - 1) q' spec' q' sums'
                (SumTrack.init q') true
            else
              parAllReplay workers weight stepWithSums fis reSpec p spec q' sums' st' ifOk
        | _, _ =>
            let (q', sums') := stepWithSums q sums fi
            parAllReplay workers weight stepWithSums fis reSpec p spec q' sums' SumTrack.dirty false
      else
        let (q', sums') := stepWithSums q sums fi
        parAllReplay workers weight stepWithSums fis reSpec p spec q' sums' SumTrack.dirty false

/-- Deterministic `workers`-way parallel execution of `fis.foldl step p`. -/
def parAllPassWithSums (workers : Nat) (weight : Nat → Nat)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → Program × Array (Option CallSummary))
    (fis : List FunId) (p : Program) (sums : Array (Option CallSummary)) :
    Program × Array (Option CallSummary) :=
  if workers ≤ 1 || p.funcs.size ≤ 1 || fis.isEmpty then
    parAllReplay workers weight stepWithSums fis 0 p #[] p sums SumTrack.dirty false
  else
    let spec : Array (Option Func) :=
      parMapRangeWeighted workers weight p.funcs.size fun fi =>
        (stepWithSums p sums fi).1.funcs[fi]?
    parAllReplay workers weight stepWithSums fis 4 p spec p sums (SumTrack.init p) true

private theorem validAllSpec_foldl (p : Program) (step : Program → FunId → Program)
    (ps : List (FunId × Option Func))
    (hp : ∀ x ∈ ps, ∀ G, x.2 = some G → (step p x.1).funcs[x.1]? = some G)
    (init : Array (Option Func))
    (hinit : ∀ fi G, init[fi]? = some (some G) → (step p fi).funcs[fi]? = some G) :
    ∀ fi G, (ps.foldl (fun acc (fj, g?) =>
      match g? with | some G' => acc.set! fj (some G') | none => acc) init)[fi]? = some (some G) →
      (step p fi).funcs[fi]? = some G := by
  induction ps generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
      simp only [List.foldl_cons]
      have hrest := fun y hy => hp y (List.mem_cons_of_mem _ hy)
      cases hx : x.2 with
      | none => exact ih hrest init hinit
      | some G' =>
          apply ih hrest _
          intro fi G hget
          dsimp only at hget
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hget
          by_cases heq : x.1 = fi
          · subst heq
            simp only [↓reduceIte] at hget
            split at hget
            · cases hget; exact hp x (List.mem_cons_self ..) G' hx
            · cases hget
          · simp only [heq, ↓reduceIte] at hget
            exact hinit fi G hget

private theorem parAllReplay_eq (workers : Nat) (weight : Nat → Nat)
    (step : Program → FunId → Program)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → Program × Array (Option CallSummary))
    (hws : ∀ q fi, stepWithSums q (localSums q) fi = (step q fi, localSums (step q fi)))
    (hloc : ∀ p q fi, ProgIfaceEq p q → SumEnvEqAt fi p q → p.funcs[fi]? = q.funcs[fi]? → fi < p.funcs.size →
      ∃ G, step p fi = { p with funcs := p.funcs.set! fi G } ∧
           step q fi = { q with funcs := q.funcs.set! fi G }) :
    ∀ (fis : List FunId) (reSpec : Nat) (p : Program) (spec : Array (Option Func))
      (q : Program) (sums : Array (Option CallSummary)) (st : SumTrack) (ifaceClean : Bool),
      (∀ fi G, spec[fi]? = some (some G) → (step p fi).funcs[fi]? = some G) →
      sums = localSums q →
      SumTrack.Valid p q st →
      (ifaceClean = true → ProgIfaceEq p q) →
      parAllReplay workers weight stepWithSums fis reSpec p spec q sums st ifaceClean =
        (fis.foldl step q, localSums (fis.foldl step q))
  | [], _, _, _, _, _, _, _, _, hsq, _, _ => Prod.ext rfl hsq
  | fi :: fis, reSpec, p, spec, q, sums, st, ifaceClean, hspec, hsq, hst, hif => by
      subst hsq
      unfold parAllReplay
      simp only [List.foldl_cons]
      by_cases hcond : (st.isClean && ifaceClean && decide (fi < p.funcs.size) &&
          (q.funcs[fi]? == p.funcs[fi]?)) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        obtain ⟨⟨⟨hs, hi⟩, hltp⟩, hfi⟩ := hcond
        have hfi' : p.funcs[fi]? = q.funcs[fi]? := hfi.symm
        cases hqfi : q.funcs[fi]? with
        | none =>
            rw [hws]
            exact parAllReplay_eq workers weight step stepWithSums hws hloc fis reSpec p spec _ _
              SumTrack.dirty false hspec rfl (SumTrack.valid_dirty p _) (fun h => by cases h)
        | some F =>
            cases hsp : spec[fi]? with
            | none =>
                rw [hws]
                exact parAllReplay_eq workers weight step stepWithSums hws hloc fis reSpec p spec _ _
                  SumTrack.dirty false hspec rfl (SumTrack.valid_dirty p _) (fun h => by cases h)
            | some o =>
                cases o with
                | none =>
                    rw [hws]
                    exact parAllReplay_eq workers weight step stepWithSums hws hloc fis reSpec p spec _ _
                      SumTrack.dirty false hspec rfl (SumTrack.valid_dirty p _) (fun h => by cases h)
                | some G =>
                    have hsumP := SumTrack.sumEnvEq_of_clean hst hs
                    have hifP := hif hi
                    obtain ⟨G', hGp, hGq⟩ := hloc p q fi hifP (sumEnvEqAt_of_sumEnvEq hsumP fi) hfi' hltp
                    have hGeq : G' = G := by
                      have h1 := hspec fi G hsp
                      rw [hGp] at h1
                      have h2 : (p.funcs.set! fi G')[fi]? = some G' := by
                        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hltp]
                      rw [h2] at h1
                      exact Option.some.inj h1
                    rw [hGeq] at hGq
                    have hq'eq : (if G == F then q else { q with funcs := q.funcs.set! fi G }) = step q fi := by
                      rw [hGq]
                      cases hgf : (G == F) with
                      | false => rfl
                      | true =>
                          have h1 : G = F := beq_iff_eq.mp hgf
                          subst h1
                          exact (prog_set!_self q hqfi).symm
                    dsimp only
                    rw [hq'eq]
                    have hst' : SumTrack.Valid p (step q fi) (st.step F G) := by
                      rw [hGq]; exact SumTrack.valid_step hst hqfi
                    have hsums' : (if (st.step F G).isClean = true then localSums q else localSums (step q fi)) =
                        localSums (step q fi) := by
                      split
                      · rename_i hok
                        rw [← localSums_eq_of_sumEnvEq hsumP,
                            localSums_eq_of_sumEnvEq (SumTrack.sumEnvEq_of_clean hst' hok)]
                      · rfl
                    split
                    · -- Re-speculation wave on `fis` from `step q fi`
                      rw [hsums']
                      apply parAllReplay_eq workers weight step stepWithSums hws hloc fis (reSpec - 1)
                        (step q fi) _ (step q fi) (localSums (step q fi)) (SumTrack.init (step q fi)) true _ rfl
                        (SumTrack.valid_init _) (fun _ => progIfaceEq_refl _)
                      rw [← Array.foldl_toList]
                      apply validAllSpec_foldl (step q fi) step _ _ _ (fun _ _ h => by
                        rw [Array.getElem?_replicate] at h; split at h <;> cases h)
                      intro x hx G2 hxG2
                      have hx' : x ∈ ((List.range fis.toArray.size).toArray.map fun k =>
                          match fis.toArray[k]? with
                          | some fj => (fj, (stepWithSums (step q fi) (localSums (step q fi)) fj).1.funcs[fj]?)
                          | none => (0, none)).toList := by
                        simpa only [parMapRangeWeighted_eq] using hx
                      rw [Array.toList_map] at hx'
                      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx'
                      cases hfk : fis.toArray[k]? with
                      | none => simp [hfk] at hxG2
                      | some fj =>
                          rw [hfk] at hxG2
                          dsimp only at hxG2 ⊢
                          rw [hws] at hxG2
                          exact hxG2
                    · apply parAllReplay_eq workers weight step stepWithSums hws hloc fis reSpec p spec
                        (step q fi) _ (st.step F G) _ hspec hsums' hst'
                      intro hok
                      rw [hGq]
                      simp only [Bool.or_eq_true, beq_iff_eq] at hok
                      rcases hok with hGF | hifb
                      · rw [hGF, prog_set!_self q hqfi]; exact hifP
                      · exact progIfaceEq_set! hifP fi hqfi (funcIfaceEq_of_bool hifb)
      · have hcondF : (st.isClean && ifaceClean && decide (fi < p.funcs.size) &&
            (q.funcs[fi]? == p.funcs[fi]?)) = false := Bool.eq_false_iff.mpr hcond
        rw [hcondF, hws]
        exact parAllReplay_eq workers weight step stepWithSums hws hloc fis reSpec p spec _ _
          SumTrack.dirty false hspec rfl (SumTrack.valid_dirty p _) (fun h => by cases h)

theorem parAllPassWithSums_eq (workers : Nat) (weight : Nat → Nat)
    (step : Program → FunId → Program)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → Program × Array (Option CallSummary))
    (hws : ∀ q fi, stepWithSums q (localSums q) fi = (step q fi, localSums (step q fi)))
    (hloc : ∀ p q fi, ProgIfaceEq p q → SumEnvEqAt fi p q → p.funcs[fi]? = q.funcs[fi]? → fi < p.funcs.size →
      ∃ G, step p fi = { p with funcs := p.funcs.set! fi G } ∧
           step q fi = { q with funcs := q.funcs.set! fi G })
    (fis : List FunId) (p : Program) :
    parAllPassWithSums workers weight stepWithSums fis p (localSums p) =
      (fis.foldl step p, localSums (fis.foldl step p)) := by
  unfold parAllPassWithSums
  split
  · exact parAllReplay_eq workers weight step stepWithSums hws hloc fis 0 p #[] p (localSums p)
      SumTrack.dirty false (fun _ _ h => by cases h) rfl (SumTrack.valid_dirty p p) (fun h => by cases h)
  · dsimp only
    let spec := parMapRangeWeighted workers weight p.funcs.size fun fi =>
      (stepWithSums p (localSums p) fi).1.funcs[fi]?
    have hspec : ∀ fi G, spec[fi]? = some (some G) → (step p fi).funcs[fi]? = some G := by
      intro fi G hget
      change (parMapRangeWeighted workers weight p.funcs.size fun fi =>
        (stepWithSums p (localSums p) fi).1.funcs[fi]?)[fi]? = some (some G) at hget
      rw [parMapRangeWeighted_eq] at hget
      have hlt : fi < p.funcs.size := by
        have h1 := (Array.getElem?_eq_some_iff.mp hget).1
        simp at h1; exact h1
      have hidx : ((List.range p.funcs.size).toArray.map fun fi =>
          (stepWithSums p (localSums p) fi).1.funcs[fi]?)[fi]? =
          some ((stepWithSums p (localSums p) fi).1.funcs[fi]?) := by simp [hlt]
      rw [hidx] at hget
      have h2 := Option.some.inj hget
      rw [hws] at h2
      exact h2
    exact parAllReplay_eq workers weight step stepWithSums hws hloc fis 4 p spec p (localSums p)
      (SumTrack.init p) true hspec rfl (SumTrack.valid_init p) (fun _ => progIfaceEq_refl p)

/-! ## Generic Combinator 2: Two-Phase Parallel Single-Visit Order Pass (`parOrderPassWithSums`)

Phase 1: parallel `findSite` over all `0 .. n - 1` (zero serial `findSite` on main thread).
Phase 2: parallel `stepWithSums` over ONLY the first `≤ fuel` matching `(fi, site)` in `order`.
Phase 3: O(F) zero-recompute replay over `order`, skipping proved `none` sites in O(1) and
installing proved `some G` results in O(1).

Instantiates `mergeJumpPassLoop`, `versionOddLoop`, `unrollLoop`, and `sinkLoadPassLoop`. -/

/-- Generic sequential spec for single-visit order loops (`mergeJump`, `versionOdd`, `unroll`,
`sinkLoad`). -/
def seqOrderLoop {α : Type} (findSite : Func → Option α)
    (step : Program → FunId → α → Program) :
    Nat → Src.NatSet → List FunId → Program → Program
  | _, _, [], p => p
  | 0, _, _ :: _, p => p
  | fuel + 1, doneFns, fi :: rest, p =>
      if doneFns.contains fi then seqOrderLoop findSite step (fuel + 1) doneFns rest p
      else match p.funcs[fi]? with
      | none => seqOrderLoop findSite step (fuel + 1) doneFns rest p
      | some F =>
          match findSite F with
          | none => seqOrderLoop findSite step (fuel + 1) doneFns rest p
          | some site =>
              seqOrderLoop findSite step fuel (doneFns.insert fi) rest (step p fi site)

/-- Zero-recompute speculative replay for `parOrderPassWithSums`. -/
def parOrderReplay {α : Type} (p : Program) (siteArr : Array (Option α)) (spec : Array (Option Func))
    (findSite : Func → Option α)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → α → Program × Array (Option CallSummary)) :
    Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) → SumTrack → Bool →
    Program × Array (Option CallSummary)
  | _, _, [], q, sums, _, _ => (q, sums)
  | 0, _, _ :: _, q, sums, _, _ => (q, sums)
  | fuel + 1, doneFns, fi :: rest, q, sums, st, ifaceClean =>
      if doneFns.contains fi then
        parOrderReplay p siteArr spec findSite stepWithSums (fuel + 1) doneFns rest q sums st ifaceClean
      else match q.funcs[fi]? with
      | none =>
          parOrderReplay p siteArr spec findSite stepWithSums (fuel + 1) doneFns rest q sums st ifaceClean
      | some F =>
          let sameAsP := decide (fi < p.funcs.size) && (some F == p.funcs[fi]?)
          let site? : Option α :=
            if sameAsP then
              match siteArr[fi]? with
              | some s? => s?
              | none => findSite F
            else findSite F
          match site? with
          | none =>
              parOrderReplay p siteArr spec findSite stepWithSums (fuel + 1) doneFns rest q sums st ifaceClean
          | some site =>
              if st.isClean && ifaceClean && sameAsP then
                match spec[fi]? with
                | some (some G) =>
                    let q' : Program := if G == F then q else { q with funcs := q.funcs.set! fi G }
                    let ifOk := G == F || funcIfaceEqB F G
                    let st' := st.step F G
                    let sums' := if st'.isClean then sums else localSums q'
                    parOrderReplay p siteArr spec findSite stepWithSums fuel (doneFns.insert fi) rest q' sums' st' ifOk
                | _ =>
                    let (q', sums') := stepWithSums q sums fi site
                    parOrderReplay p siteArr spec findSite stepWithSums fuel (doneFns.insert fi) rest q' sums' SumTrack.dirty false
              else
                let (q', sums') := stepWithSums q sums fi site
                parOrderReplay p siteArr spec findSite stepWithSums fuel (doneFns.insert fi) rest q' sums' SumTrack.dirty false

/-- Two-phase deterministic `workers`-way parallel `seqOrderLoop`. -/
def parOrderPassWithSums {α : Type} (workers : Nat) (weight : Nat → Nat)
    (findSite : Func → Option α)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → α → Program × Array (Option CallSummary))
    (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId)
    (p : Program) (sums : Array (Option CallSummary)) :
    Program × Array (Option CallSummary) :=
  if workers ≤ 1 || fuel == 0 || p.funcs.size ≤ 1 then
    parOrderReplay p #[] #[] findSite stepWithSums fuel doneFns order p sums SumTrack.dirty false
  else
    -- Phase 1: parallel site discovery across all `0 .. n - 1`
    let siteArr : Array (Option α) :=
      parMapRangeWeighted workers weight p.funcs.size fun fi =>
        if doneFns.contains fi then none
        else match p.funcs[fi]? with
        | some F => findSite F
        | none => none
    -- Main-thread selection: O(F) array lookups for the first `≤ fuel` sites in `order`
    let fis : Array (FunId × α) :=
      (order.filterMap fun fi =>
        if doneFns.contains fi then none
        else match siteArr[fi]? with
        | some (some site) => some (fi, site)
        | _ => none).take fuel |>.toArray
    if fis.size == 0 then
      parOrderReplay p siteArr #[] findSite stepWithSums fuel doneFns order p sums (SumTrack.init p) true
    else if fis.size == 1 then
      parOrderReplay p siteArr #[] findSite stepWithSums fuel doneFns order p sums SumTrack.dirty false
    else
      -- Phase 2: parallel transform across ONLY the `≤ fuel` selected functions
      let computed : Array (FunId × Option Func) :=
        parMapRangeWeighted workers (fun k => match fis[k]? with | some (fi, _) => weight fi | none => 0)
          fis.size fun k =>
            match fis[k]? with
            | some (fi, site) => (fi, (stepWithSums p sums fi site).1.funcs[fi]?)
            | none => (0, none)
      let spec : Array (Option Func) :=
        computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, g?) =>
          match g? with
          | some G => acc.set! fi (some G)
          | none => acc
      -- Phase 3: O(F) zero-recompute replay
      parOrderReplay p siteArr spec findSite stepWithSums fuel doneFns order p sums (SumTrack.init p) true

private def ValidOrderSiteArr {α : Type} (p : Program) (initDone : Src.NatSet)
    (findSite : Func → Option α) (siteArr : Array (Option α)) : Prop :=
  ∀ fi s?, !initDone.contains fi → siteArr[fi]? = some s? →
    s? = match p.funcs[fi]? with | some F => findSite F | none => none

private def ValidOrderSpec {α : Type} (p : Program) (findSite : Func → Option α)
    (step : Program → FunId → α → Program) (spec : Array (Option Func)) : Prop :=
  ∀ fi G, spec[fi]? = some (some G) →
    ∀ F site, p.funcs[fi]? = some F → findSite F = some site → (step p fi site).funcs[fi]? = some G

private theorem validOrderSpec_foldl {α : Type} (p : Program) (findSite : Func → Option α)
    (step : Program → FunId → α → Program)
    (ps : List (FunId × Option Func))
    (hp : ∀ x ∈ ps, ∀ G, x.2 = some G →
      ∀ F site, p.funcs[x.1]? = some F → findSite F = some site → (step p x.1 site).funcs[x.1]? = some G)
    (init : Array (Option Func)) (hinit : ValidOrderSpec p findSite step init) :
    ValidOrderSpec p findSite step (ps.foldl (fun acc (fi, g?) =>
      match g? with | some G => acc.set! fi (some G) | none => acc) init) := by
  induction ps generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
      simp only [List.foldl_cons]
      have hrest : ∀ y ∈ rest, ∀ G, y.2 = some G →
          ∀ F site, p.funcs[y.1]? = some F → findSite F = some site → (step p y.1 site).funcs[y.1]? = some G :=
        fun y hy => hp y (List.mem_cons_of_mem _ hy)
      cases hx : x.2 with
      | none => exact ih hrest init hinit
      | some G =>
          apply ih hrest _
          intro fi G' hget F site hF hsite
          dsimp only at hget
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hget
          by_cases heq : x.1 = fi
          · subst heq
            simp only [↓reduceIte] at hget
            split at hget
            · cases hget; exact hp x (List.mem_cons_self ..) G hx F site hF hsite
            · cases hget
          · simp only [heq, ↓reduceIte] at hget
            exact hinit fi G' hget F site hF hsite

private def NatSetSubset (a b : Src.NatSet) : Prop :=
  ∀ x, a.contains x = true → b.contains x = true

private theorem natSetSubset_refl (a : Src.NatSet) : NatSetSubset a a := fun _ h => h

private theorem natSetSubset_insert {a b : Src.NatSet} (h : NatSetSubset a b) (k : Nat) :
    NatSetSubset a (b.insert k) := by
  intro x hx
  have hbx : b.contains x = true := h x hx
  -- If `x = k` then `(b.insert k).contains k = true`, else preserved
  by_cases hxk : x = k
  · subst hxk
    unfold Src.NatSet.insert Src.NatMap.contains Src.NatMap.insert
    have hset : ∀ (fuel : Nat) (m : Src.NatMap Unit) (j : Nat),
        j < fuel → (Src.NatMap.setF fuel m j (some ())).get? j = some () := by
      intro fuel
      induction fuel with
      | zero => intro m j hj; omega
      | succ fuel ih =>
          intro m j hj
          rw [Src.NatMap.setF_succ_eq]
          by_cases hj0 : j = 0
          · subst hj0; simp [Src.NatMap.get?_node_eq]
          · have hj0b : (j == 0) = false := beq_false_of_ne hj0
            simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
            by_cases hj2 : j % 2 = 0
            · simp only [hj2, beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq, hj0b]
              exact ih m.parts.2.1 (j / 2) (by omega)
            · have hj2b : (j % 2 == 0) = false := beq_false_of_ne hj2
              simp only [hj2b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq, hj0b]
              exact ih m.parts.2.2 (j / 2) (by omega)
    rw [hset (x + 1) b x (Nat.lt_succ_self _)]
    rfl
  · unfold Src.NatSet.insert Src.NatMap.contains Src.NatMap.insert
    have hne : ∀ (fuel : Nat) (m : Src.NatMap Unit) (k' j : Nat) (v : Option Unit),
        k' < fuel → j ≠ k' → (Src.NatMap.setF fuel m k' v).get? j = m.get? j := by
      intro fuel
      induction fuel with
      | zero => intro _ _ _ _ hk _; omega
      | succ fuel ih =>
          intro m k' j v hk' hjk
          rw [Src.NatMap.setF_succ_eq]
          cases m with
          | leaf =>
              by_cases hk0 : k' = 0
              · subst hk0
                have hj0 : (j == 0) = false := beq_false_of_ne hjk
                simp only [beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq, Src.NatMap.parts, hj0,
                  Bool.false_eq_true]
                split <;> rfl
              · have hk0b : (k' == 0) = false := beq_false_of_ne hk0
                simp only [hk0b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.parts]
                by_cases hk2 : k' % 2 = 0
                · simp only [hk2, beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq]
                  by_cases hj0 : j = 0
                  · simp [hj0]; rfl
                  · have hj0b : (j == 0) = false := beq_false_of_ne hj0
                    simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
                    by_cases hj2 : j % 2 = 0
                    · simp only [hj2, beq_self_eq_true, ↓reduceIte]
                      exact ih .leaf (k' / 2) (j / 2) v (by omega) (by omega)
                    · have hj2b : (j % 2 == 0) = false := beq_false_of_ne hj2
                      simp only [hj2b, Bool.false_eq_true, ↓reduceIte]; rfl
                · have hk2b : (k' % 2 == 0) = false := beq_false_of_ne hk2
                  simp only [hk2b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq]
                  by_cases hj0 : j = 0
                  · simp [hj0]; rfl
                  · have hj0b : (j == 0) = false := beq_false_of_ne hj0
                    simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
                    by_cases hj2 : j % 2 = 0
                    · simp only [hj2, beq_self_eq_true, ↓reduceIte]; rfl
                    · have hj2b : (j % 2 == 0) = false := beq_false_of_ne hj2
                      simp only [hj2b, Bool.false_eq_true, ↓reduceIte]
                      exact ih .leaf (k' / 2) (j / 2) v (by omega) (by omega)
          | node v0 z o =>
              by_cases hk0 : k' = 0
              · subst hk0
                have hj0 : (j == 0) = false := beq_false_of_ne hjk
                simp only [beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq, Src.NatMap.parts, hj0,
                  Bool.false_eq_true]
              · have hk0b : (k' == 0) = false := beq_false_of_ne hk0
                simp only [hk0b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.parts]
                by_cases hk2 : k' % 2 = 0
                · simp only [hk2, beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq]
                  by_cases hj0 : j = 0
                  · simp [hj0]
                  · have hj0b : (j == 0) = false := beq_false_of_ne hj0
                    simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
                    by_cases hj2 : j % 2 = 0
                    · simp only [hj2, beq_self_eq_true, ↓reduceIte]
                      exact ih z (k' / 2) (j / 2) v (by omega) (by omega)
                    · have hj2b : (j % 2 == 0) = false := beq_false_of_ne hj2
                      simp only [hj2b, Bool.false_eq_true, ↓reduceIte]
                · have hk2b : (k' % 2 == 0) = false := beq_false_of_ne hk2
                  simp only [hk2b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq]
                  by_cases hj0 : j = 0
                  · simp [hj0]
                  · have hj0b : (j == 0) = false := beq_false_of_ne hj0
                    simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
                    by_cases hj2 : j % 2 = 0
                    · simp only [hj2, beq_self_eq_true, ↓reduceIte]
                    · have hj2b : (j % 2 == 0) = false := beq_false_of_ne hj2
                      simp only [hj2b, Bool.false_eq_true, ↓reduceIte]
                      exact ih o (k' / 2) (j / 2) v (by omega) (by omega)
    rw [hne (k + 1) b k x (some ()) (Nat.lt_succ_self _) hxk]
    exact hbx

private theorem parOrderReplay_eq {α : Type} (p : Program) (initDone : Src.NatSet)
    (siteArr : Array (Option α)) (spec : Array (Option Func))
    (findSite : Func → Option α) (step : Program → FunId → α → Program)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → α → Program × Array (Option CallSummary))
    (hws : ∀ q fi site, stepWithSums q (localSums q) fi site =
      (step q fi site, localSums (step q fi site)))
    (hloc : ∀ q fi site, ProgIfaceEq p q → SumEnvEqAt fi p q → p.funcs[fi]? = q.funcs[fi]? → fi < p.funcs.size →
      ∃ G, step p fi site = { p with funcs := p.funcs.set! fi G } ∧
           step q fi site = { q with funcs := q.funcs.set! fi G })
    (hsite : ValidOrderSiteArr p initDone findSite siteArr)
    (hspec : ValidOrderSpec p findSite step spec) :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (q : Program)
      (sums : Array (Option CallSummary)) (st : SumTrack) (ifaceClean : Bool),
      sums = localSums q →
      NatSetSubset initDone doneFns →
      SumTrack.Valid p q st →
      (ifaceClean = true → ProgIfaceEq p q) →
      parOrderReplay p siteArr spec findSite stepWithSums fuel doneFns order q sums st ifaceClean =
        (seqOrderLoop findSite step fuel doneFns order q,
         localSums (seqOrderLoop findSite step fuel doneFns order q))
  | _, _, [], _, _, _, _, hsq, _, _, _ => Prod.ext rfl hsq
  | 0, _, _ :: _, _, _, _, _, hsq, _, _, _ => Prod.ext rfl hsq
  | fuel + 1, doneFns, fi :: rest, q, sums, st, ifaceClean, hsq, hsub, hst, hif => by
      subst hsq
      unfold parOrderReplay seqOrderLoop
      cases hd : doneFns.contains fi with
      | true =>
          simp only [↓reduceIte]
          exact parOrderReplay_eq p initDone siteArr spec findSite step stepWithSums hws hloc hsite hspec
            (fuel + 1) doneFns rest q (localSums q) st ifaceClean rfl hsub hst hif
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnotInit : !initDone.contains fi = true := by
            cases hi0 : initDone.contains fi with
            | false => rfl
            | true =>
                have h1 := hsub fi hi0
                rw [hd] at h1; cases h1
          cases hqfi : q.funcs[fi]? with
          | none =>
              exact parOrderReplay_eq p initDone siteArr spec findSite step stepWithSums hws hloc hsite hspec
                (fuel + 1) doneFns rest q (localSums q) st ifaceClean rfl hsub hst hif
          | some F =>
              dsimp only
              have hsiteEq :
                  (if (decide (fi < p.funcs.size) && (some F == p.funcs[fi]?)) = true then
                     match siteArr[fi]? with | some s? => s? | none => findSite F
                   else findSite F) = findSite F := by
                split
                · rename_i hsame
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsame
                  cases hsa : siteArr[fi]? with
                  | none => rfl
                  | some s? =>
                      rw [hsite fi s? hnotInit hsa, ← hsame.2]
                · rfl
              rw [hsiteEq]
              cases hfs : findSite F with
              | none =>
                  exact parOrderReplay_eq p initDone siteArr spec findSite step stepWithSums hws hloc hsite hspec
                    (fuel + 1) doneFns rest q (localSums q) st ifaceClean rfl hsub hst hif
              | some site =>
                  dsimp only
                  by_cases hcond : (st.isClean && ifaceClean &&
                      (decide (fi < p.funcs.size) && (some F == p.funcs[fi]?))) = true
                  · rw [hcond]
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                    obtain ⟨⟨hs, hi⟩, ⟨hltp, hfi⟩⟩ := hcond
                    have hpf : p.funcs[fi]? = some F := hfi.symm
                    have hfi' : p.funcs[fi]? = q.funcs[fi]? := hpf.trans hqfi.symm
                    cases hsp : spec[fi]? with
                    | none =>
                        rw [hws]
                        exact parOrderReplay_eq p initDone siteArr spec findSite step stepWithSums hws hloc hsite hspec
                          fuel (doneFns.insert fi) rest _ _ SumTrack.dirty false rfl (natSetSubset_insert hsub fi)
                          (SumTrack.valid_dirty p _) (fun h => by cases h)
                    | some o =>
                        cases o with
                        | none =>
                            rw [hws]
                            exact parOrderReplay_eq p initDone siteArr spec findSite step stepWithSums hws hloc hsite hspec
                              fuel (doneFns.insert fi) rest _ _ SumTrack.dirty false rfl (natSetSubset_insert hsub fi)
                              (SumTrack.valid_dirty p _) (fun h => by cases h)
                        | some G =>
                            have hsumP := SumTrack.sumEnvEq_of_clean hst hs
                            have hifP := hif hi
                            obtain ⟨G', hGp, hGq⟩ := hloc q fi site hifP (sumEnvEqAt_of_sumEnvEq hsumP fi) hfi' hltp
                            have hGeq : G' = G := by
                              have h1 := hspec fi G hsp F site hpf hfs
                              rw [hGp] at h1
                              have h2 : (p.funcs.set! fi G')[fi]? = some G' := by
                                rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hltp]
                              rw [h2] at h1
                              exact Option.some.inj h1
                            rw [hGeq] at hGq
                            have hq'eq : (if G == F then q else { q with funcs := q.funcs.set! fi G }) = step q fi site := by
                              rw [hGq]
                              cases hgf : (G == F) with
                              | false => rfl
                              | true =>
                                  have h1 : G = F := beq_iff_eq.mp hgf
                                  subst h1
                                  exact (prog_set!_self q hqfi).symm
                            dsimp only
                            rw [hq'eq]
                            have hst' : SumTrack.Valid p (step q fi site) (st.step F G) := by
                              rw [hGq]; exact SumTrack.valid_step hst hqfi
                            apply parOrderReplay_eq p initDone siteArr spec findSite step stepWithSums hws hloc hsite hspec
                              fuel (doneFns.insert fi) rest (step q fi site) _ (st.step F G) _ _ (natSetSubset_insert hsub fi) hst'
                            · intro hok
                              rw [hGq]
                              simp only [Bool.or_eq_true, beq_iff_eq] at hok
                              rcases hok with hGF | hifb
                              · rw [hGF, prog_set!_self q hqfi]; exact hifP
                              · exact progIfaceEq_set! hifP fi hqfi (funcIfaceEq_of_bool hifb)
                            · split
                              · rename_i hok
                                rw [← localSums_eq_of_sumEnvEq hsumP,
                                    localSums_eq_of_sumEnvEq (SumTrack.sumEnvEq_of_clean hst' hok)]
                              · rfl
                  · have hcondF : (st.isClean && ifaceClean &&
                        (decide (fi < p.funcs.size) && (some F == p.funcs[fi]?))) = false :=
                      Bool.eq_false_iff.mpr hcond
                    rw [hcondF, hws]
                    exact parOrderReplay_eq p initDone siteArr spec findSite step stepWithSums hws hloc hsite hspec
                      fuel (doneFns.insert fi) rest _ _ SumTrack.dirty false rfl (natSetSubset_insert hsub fi)
                      (SumTrack.valid_dirty p _) (fun h => by cases h)

theorem parOrderPassWithSums_eq {α : Type} (workers : Nat) (weight : Nat → Nat)
    (findSite : Func → Option α) (step : Program → FunId → α → Program)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → α → Program × Array (Option CallSummary))
    (hws : ∀ q fi site, stepWithSums q (localSums q) fi site =
      (step q fi site, localSums (step q fi site)))
    (hloc : ∀ p q fi site, ProgIfaceEq p q → SumEnvEqAt fi p q → p.funcs[fi]? = q.funcs[fi]? → fi < p.funcs.size →
      ∃ G, step p fi site = { p with funcs := p.funcs.set! fi G } ∧
           step q fi site = { q with funcs := q.funcs.set! fi G })
    (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program) :
    parOrderPassWithSums workers weight findSite stepWithSums fuel doneFns order p (localSums p) =
      (seqOrderLoop findSite step fuel doneFns order p,
       localSums (seqOrderLoop findSite step fuel doneFns order p)) := by
  unfold parOrderPassWithSums
  split
  · exact parOrderReplay_eq p doneFns #[] #[] findSite step stepWithSums hws (hloc p)
      (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
      fuel doneFns order p (localSums p) SumTrack.dirty false rfl (natSetSubset_refl doneFns)
      (SumTrack.valid_dirty p p) (fun h => by cases h)
  · dsimp only
    let siteArr : Array (Option α) :=
      parMapRangeWeighted workers weight p.funcs.size fun fi =>
        if doneFns.contains fi then none
        else match p.funcs[fi]? with | some F => findSite F | none => none
    have hsiteArr : ValidOrderSiteArr p doneFns findSite siteArr := by
      intro fi s? hnot hget
      change (parMapRangeWeighted workers weight p.funcs.size fun fi =>
        if doneFns.contains fi then none
        else match p.funcs[fi]? with | some F => findSite F | none => none)[fi]? = some s? at hget
      rw [parMapRangeWeighted_eq] at hget
      have hlt : fi < p.funcs.size := by
        have h1 := (Array.getElem?_eq_some_iff.mp hget).1
        simp at h1; exact h1
      have hidx : ((List.range p.funcs.size).toArray.map fun fi =>
          if doneFns.contains fi then none
          else match p.funcs[fi]? with | some F => findSite F | none => none)[fi]? =
          some (if doneFns.contains fi then none
            else match p.funcs[fi]? with | some F => findSite F | none => none) := by simp [hlt]
      rw [hidx] at hget
      have h2 := Option.some.inj hget
      have hd : doneFns.contains fi = false := by
        cases h0 : doneFns.contains fi <;> simp [h0] at hnot ⊢
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at h2
      exact h2.symm
    let fis : Array (FunId × α) :=
      (order.filterMap fun fi =>
        if doneFns.contains fi then none
        else match siteArr[fi]? with | some (some site) => some (fi, site) | _ => none).take fuel |>.toArray
    split
    · exact parOrderReplay_eq p doneFns siteArr #[] findSite step stepWithSums hws (hloc p)
        hsiteArr (fun _ _ h => by cases h) fuel doneFns order p (localSums p) (SumTrack.init p) true rfl
        (natSetSubset_refl doneFns) (SumTrack.valid_init p) (fun _ => progIfaceEq_refl p)
    · split
      · exact parOrderReplay_eq p doneFns siteArr #[] findSite step stepWithSums hws (hloc p)
          hsiteArr (fun _ _ h => by cases h) fuel doneFns order p (localSums p) SumTrack.dirty false rfl
          (natSetSubset_refl doneFns) (SumTrack.valid_dirty p p) (fun h => by cases h)
      · let computed := parMapRangeWeighted workers
            (fun k => match fis[k]? with | some (fi, _) => weight fi | none => 0)
            fis.size fun k =>
              match fis[k]? with
              | some (fi, site) => (fi, (stepWithSums p (localSums p) fi site).1.funcs[fi]?)
              | none => (0, none)
        let spec := computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, g?) =>
          match g? with | some G => acc.set! fi (some G) | none => acc
        have hfisMem : ∀ (k : Nat) fi site, fis[k]? = some (fi, site) →
            !doneFns.contains fi = true ∧ siteArr[fi]? = some (some site) := by
          intro k fi site hfk
          have hmem : (fi, site) ∈ fis.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfk)
          have hmemTake : (fi, site) ∈ (order.filterMap fun fi =>
              if doneFns.contains fi then none
              else match siteArr[fi]? with | some (some s) => some (fi, s) | _ => none).take fuel := by
            simpa [fis] using hmem
          have hmemFilt := List.mem_of_mem_take hmemTake
          obtain ⟨fi', _, hmap⟩ := List.mem_filterMap.mp hmemFilt
          cases hd : doneFns.contains fi' with
          | true => simp [hd] at hmap
          | false =>
              simp only [hd, Bool.false_eq_true, ↓reduceIte] at hmap
              cases hsa : siteArr[fi']? with
              | none => simp [hsa] at hmap
              | some o =>
                  cases o with
                  | none => simp [hsa] at hmap
                  | some s' =>
                      simp only [hsa, Option.some.injEq, Prod.mk.injEq] at hmap
                      rcases hmap with ⟨rfl, rfl⟩
                      exact ⟨by simp [hd], hsa⟩
        have hspec : ValidOrderSpec p findSite step spec := by
          change ValidOrderSpec p findSite step
            (computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, g?) =>
              match g? with | some G => acc.set! fi (some G) | none => acc)
          rw [← Array.foldl_toList]
          apply validOrderSpec_foldl p findSite step computed.toList _ _ (fun _ _ h => by
            rw [Array.getElem?_replicate] at h; split at h <;> cases h)
          intro x hx G hxG F site hpf hfs
          have hx' : x ∈ ((List.range fis.size).toArray.map fun k =>
              match fis[k]? with
              | some (fi, site) => (fi, (stepWithSums p (localSums p) fi site).1.funcs[fi]?)
              | none => (0, none)).toList := by
            simpa only [computed, parMapRangeWeighted_eq] using hx
          rw [Array.toList_map] at hx'
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx'
          cases hfk : fis[k]? with
          | none => simp [hfk] at hxG
          | some pair =>
              rcases pair with ⟨fi, site0⟩
              rw [hfk] at hxG hpf
              dsimp only at hxG hpf ⊢
              obtain ⟨hnd, hsa⟩ := hfisMem k fi site0 hfk
              have hsiteEq0 := hsiteArr fi (some site0) hnd hsa
              rw [hpf] at hsiteEq0
              have hse : site0 = site := Option.some.inj (hsiteEq0.trans hfs)
              subst hse
              rw [hws] at hxG
              exact hxG
        exact parOrderReplay_eq p doneFns siteArr spec findSite step stepWithSums hws (hloc p)
          hsiteArr hspec fuel doneFns order p (localSums p) (SumTrack.init p) true rfl
          (natSetSubset_refl doneFns) (SumTrack.valid_init p) (fun _ => progIfaceEq_refl p)

/-! ## Generic Combinator 3: Parallel Retrying Drain Order Pass (`parDrainOrderPassWithSums`)

Handles passes that retry `fi` on success (`ifConvOrderLoop`, `inlineSelfOrderLoop`),
running Phase 1 parallel site discovery over all `0 .. n - 1` and Phase 2 parallel
per-function drain (`drainOneFuncWithSums`) on the `≤ fuel` candidate functions. -/

/-- Generic sequential spec for retrying order loops (`ifConv`, `inlineSelf`). -/
def nextDrainInOrder {α : Type} (findSite : Func → FunId → Nat → Option α)
    (p : Program) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) :
    List FunId → Option (FunId × α × List FunId)
  | [] => none
  | fi :: rest =>
      if skipFns.contains fi then nextDrainInOrder findSite p counts skipFns rest
      else match p.funcs[fi]? with
      | none => nextDrainInOrder findSite p counts skipFns rest
      | some F =>
          match findSite F fi (counts.getD fi 0) with
          | some site => some (fi, site, rest)
          | none => nextDrainInOrder findSite p counts skipFns rest

def seqDrainOrderLoop {α : Type} (findSite : Func → FunId → Nat → Option α)
    (step : Program → FunId → α → Program × Bool) :
    Nat → Src.NatMap Nat → Src.NatSet → List FunId → Program → Program
  | 0, _, _, _, p => p
  | fuel + 1, counts, skipFns, order, p =>
      match nextDrainInOrder findSite p counts skipFns order with
      | none => p
      | some (fi, site, rest) =>
          let (p1, ch) := step p fi site
          if ch then
            let counts' := counts.insert fi (counts.getD fi 0 + 1)
            seqDrainOrderLoop findSite step fuel counts' skipFns (fi :: rest) p1
          else
            seqDrainOrderLoop findSite step fuel counts (skipFns.insert fi) rest p

/-- Drain a single function `fi` up to `maxSteps` iterations in isolation (worker task).
Returns `(finalProg, finalSums, usedFuel, finalCount, terminated, rejected)`. -/
def drainOneFuncWithSums {α : Type} (findSite : Func → FunId → Nat → Option α)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → α →
      Program × Array (Option CallSummary) × Bool)
    (fi : FunId) :
    Nat → Nat → Nat → Program → Array (Option CallSummary) →
    Program × Array (Option CallSummary) × Nat × Nat × Bool × Bool
  | 0, used, cnt, q, sums => (q, sums, used, cnt, false, false)
  | rem + 1, used, cnt, q, sums =>
      match q.funcs[fi]? with
      | none => (q, sums, used, cnt, true, false)
      | some F =>
          match findSite F fi cnt with
          | none => (q, sums, used, cnt, true, false)
          | some site =>
              let (q1, sums1, ch) := stepWithSums q sums fi site
              if ch then
                drainOneFuncWithSums findSite stepWithSums fi rem (used + 1) (cnt + 1) q1 sums1
              else
                (q, sums, used + 1, cnt, true, true)

/-- Precomputed drain result for one function `fi`. -/
structure DrainSpecEntry where
  func : Func
  used : Nat
  finalCnt : Nat
  terminated : Bool
  rejected : Bool
  initCnt : Nat

/-- Sequential fallback for `seqDrainOrderLoop` threading cached `sums`. -/
def seqDrainOrderLoopWithSums {α : Type} (findSite : Func → FunId → Nat → Option α)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → α →
      Program × Array (Option CallSummary) × Bool) :
    Nat → Src.NatMap Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) →
    Program × Array (Option CallSummary)
  | 0, _, _, _, p, sums => (p, sums)
  | fuel + 1, counts, skipFns, order, p, sums =>
      match nextDrainInOrder findSite p counts skipFns order with
      | none => (p, sums)
      | some (fi, site, rest) =>
          let (p1, sums1, ch) := stepWithSums p sums fi site
          if ch then
            let counts' := counts.insert fi (counts.getD fi 0 + 1)
            seqDrainOrderLoopWithSums findSite stepWithSums fuel counts' skipFns (fi :: rest) p1 sums1
          else
            seqDrainOrderLoopWithSums findSite stepWithSums fuel counts (skipFns.insert fi) rest p sums

private theorem seqDrainOrderLoopWithSums_eq {α : Type}
    (findSite : Func → FunId → Nat → Option α)
    (step : Program → FunId → α → Program × Bool)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → α →
      Program × Array (Option CallSummary) × Bool)
    (hws : ∀ q fi site, stepWithSums q (localSums q) fi site =
      ((step q fi site).1, localSums (step q fi site).1, (step q fi site).2)) :
    ∀ (fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program),
      seqDrainOrderLoopWithSums findSite stepWithSums fuel counts skipFns order p (localSums p) =
        (seqDrainOrderLoop findSite step fuel counts skipFns order p,
         localSums (seqDrainOrderLoop findSite step fuel counts skipFns order p))
  | 0, _, _, _, _ => rfl
  | fuel + 1, counts, skipFns, order, p => by
      unfold seqDrainOrderLoopWithSums seqDrainOrderLoop
      cases nextDrainInOrder findSite p counts skipFns order with
      | none => rfl
      | some x =>
          rcases x with ⟨fi, site, rest⟩
          dsimp only
          rw [hws]
          dsimp only
          split
          · exact seqDrainOrderLoopWithSums_eq findSite step stepWithSums hws fuel
              (counts.insert fi (counts.getD fi 0 + 1)) skipFns (fi :: rest) _
          · exact seqDrainOrderLoopWithSums_eq findSite step stepWithSums hws fuel
              counts (skipFns.insert fi) rest p

/-- Pure sequential drain of `fi` (specification counterpart of `drainOneFuncWithSums`). -/
private def drainOneFuncSpec {α : Type} (findSite : Func → FunId → Nat → Option α)
    (step : Program → FunId → α → Program × Bool) (fi : FunId) :
    Nat → Nat → Nat → Program → Program × Nat × Nat × Bool × Bool
  | 0, used, cnt, q => (q, used, cnt, false, false)
  | rem + 1, used, cnt, q =>
      match q.funcs[fi]? with
      | none => (q, used, cnt, true, false)
      | some F =>
          match findSite F fi cnt with
          | none => (q, used, cnt, true, false)
          | some site =>
              let (q1, ch) := step q fi site
              if ch then
                drainOneFuncSpec findSite step fi rem (used + 1) (cnt + 1) q1
              else
                (q, used + 1, cnt, true, true)

private theorem drainOneFuncWithSums_eq {α : Type}
    (findSite : Func → FunId → Nat → Option α)
    (step : Program → FunId → α → Program × Bool)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → α →
      Program × Array (Option CallSummary) × Bool)
    (hws : ∀ q fi site, stepWithSums q (localSums q) fi site =
      ((step q fi site).1, localSums (step q fi site).1, (step q fi site).2))
    (fi : FunId) :
    ∀ (rem used cnt : Nat) (q : Program),
      let r := drainOneFuncSpec findSite step fi rem used cnt q
      drainOneFuncWithSums findSite stepWithSums fi rem used cnt q (localSums q) =
        (r.1, localSums r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)
  | 0, _, _, _ => rfl
  | rem + 1, used, cnt, q => by
      unfold drainOneFuncWithSums drainOneFuncSpec
      cases q.funcs[fi]? with
      | none => rfl
      | some F =>
          dsimp only
          cases findSite F fi cnt with
          | none => rfl
          | some site =>
              dsimp only
              rw [hws]
              dsimp only
              split
              · exact drainOneFuncWithSums_eq findSite step stepWithSums hws fi rem (used + 1) (cnt + 1) _
              · rfl

private theorem drainOneFuncSpec_local {α : Type}
    (findSite : Func → FunId → Nat → Option α)
    (step : Program → FunId → α → Program × Bool)
    (hloc : ∀ p q fi site, ProgIfaceEq p q → SumEnvEqAt fi p q → p.funcs[fi]? = q.funcs[fi]? → fi < p.funcs.size →
      ∃ G ch, step p fi site = ({ p with funcs := p.funcs.set! fi G }, ch) ∧
              step q fi site = ({ q with funcs := q.funcs.set! fi G }, ch))
    (fi : FunId) :
    ∀ (rem used cnt : Nat) (p q : Program),
      ProgIfaceEq p q → SumEnvEqAt fi p q → p.funcs[fi]? = q.funcs[fi]? → fi < p.funcs.size →
      ∃ G used' cnt' term rej,
        drainOneFuncSpec findSite step fi rem used cnt p =
          ({ p with funcs := p.funcs.set! fi G }, used', cnt', term, rej) ∧
        drainOneFuncSpec findSite step fi rem used cnt q =
          ({ q with funcs := q.funcs.set! fi G }, used', cnt', term, rej)
  | 0, used, cnt, p, q, hif, _, hfi, hltp => by
      have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
      have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
      exact ⟨p.funcs[fi], used, cnt, false, false,
        by rw [prog_set!_self p hp]; rfl,
        by rw [prog_set!_self q hq]; rfl⟩
  | rem + 1, used, cnt, p, q, hif, hsum, hfi, hltp => by
      have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
      have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
      unfold drainOneFuncSpec
      rw [hp, hq]
      dsimp only
      cases hsite : findSite p.funcs[fi] fi cnt with
      | none =>
          exact ⟨p.funcs[fi], used, cnt, true, false,
            by rw [prog_set!_self p hp], by rw [prog_set!_self q hq]⟩
      | some site =>
          dsimp only
          obtain ⟨G1, ch, hsp, hsq⟩ := hloc p q fi site hif hsum hfi hltp
          rw [hsp, hsq]
          dsimp only
          cases ch with
          | false =>
              exact ⟨p.funcs[fi], used + 1, cnt, true, true,
                by rw [prog_set!_self p hp]; rfl, by rw [prog_set!_self q hq]; rfl⟩
          | true =>
              have hltq : fi < q.funcs.size := hif.1 ▸ hltp
              have hif1 := progIfaceEq_set!_both hif fi G1
              have hsum1 := sumEnvEqAt_set!_both hsum G1
              have hfi1 : (p.funcs.set! fi G1)[fi]? = (q.funcs.set! fi G1)[fi]? := by
                simp [Array.set!_eq_setIfInBounds, hltp, hltq]
              obtain ⟨G, used', cnt', term, rej, hdp, hdq⟩ :=
                drainOneFuncSpec_local findSite step hloc fi rem (used + 1) (cnt + 1)
                  { p with funcs := p.funcs.set! fi G1 } { q with funcs := q.funcs.set! fi G1 }
                  hif1 hsum1 hfi1 (by simp [Array.set!_eq_setIfInBounds, hltp])
              refine ⟨G, used', cnt', term, rej, ?_, ?_⟩
              · rw [hdp]; simp only [↓reduceIte, set!_set!_same]
              · rw [hdq]; simp only [↓reduceIte, set!_set!_same]

private theorem natMap_getD_insert_self (m : Src.NatMap Nat) (k v : Nat) :
    (m.insert k v).getD k 0 = v := by
  unfold Src.NatMap.getD Src.NatMap.insert
  have hset : ∀ (fuel : Nat) (t : Src.NatMap Nat) (j : Nat),
      j < fuel → (Src.NatMap.setF fuel t j (some v)).get? j = some v := by
    intro fuel
    induction fuel with
    | zero => intro _ _ hj; omega
    | succ fuel ih =>
        intro t j hj
        rw [Src.NatMap.setF_succ_eq]
        by_cases hj0 : j = 0
        · subst hj0; simp [Src.NatMap.get?_node_eq]
        · have hj0b : (j == 0) = false := beq_false_of_ne hj0
          simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
          by_cases hj2 : j % 2 = 0
          · simp only [hj2, beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq, hj0b]
            exact ih t.parts.2.1 (j / 2) (by omega)
          · have hj2b : (j % 2 == 0) = false := beq_false_of_ne hj2
            simp only [hj2b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq, hj0b]
            exact ih t.parts.2.2 (j / 2) (by omega)
  rw [hset (k + 1) m k (Nat.lt_succ_self _)]
  rfl

private theorem natMap_insert_insert_self (m : Src.NatMap Nat) (k v1 v2 : Nat) :
    (m.insert k v1).insert k v2 = m.insert k v2 := by
  unfold Src.NatMap.insert
  have hset : ∀ (fuel : Nat) (t : Src.NatMap Nat) (j : Nat),
      j < fuel → Src.NatMap.setF fuel (Src.NatMap.setF fuel t j (some v1)) j (some v2) =
        Src.NatMap.setF fuel t j (some v2) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ hj; omega
    | succ fuel ih =>
        intro t j hj
        rw [Src.NatMap.setF_succ_eq, Src.NatMap.setF_succ_eq]
        rw [Src.NatMap.setF_succ_eq (m := t) (x := some v2)]
        cases t with
        | leaf =>
            by_cases hj0 : j = 0
            · subst hj0; simp [Src.NatMap.parts]
            · have hj0b : (j == 0) = false := beq_false_of_ne hj0
              simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
              by_cases hj2 : j % 2 = 0
              · simp only [hj2, beq_self_eq_true, ↓reduceIte, Src.NatMap.parts]
                congr 1; exact ih .leaf (j / 2) (by omega)
              · have hj2b : (j % 2 == 0) = false := beq_false_of_ne hj2
                simp only [hj2b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.parts]
                congr 1; exact ih .leaf (j / 2) (by omega)
        | node v0 z o =>
            by_cases hj0 : j = 0
            · subst hj0; simp [Src.NatMap.parts]
            · have hj0b : (j == 0) = false := beq_false_of_ne hj0
              simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
              by_cases hj2 : j % 2 = 0
              · simp only [hj2, beq_self_eq_true, ↓reduceIte, Src.NatMap.parts]
                congr 1; exact ih z (j / 2) (by omega)
              · have hj2b : (j % 2 == 0) = false := beq_false_of_ne hj2
                simp only [hj2b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.parts]
                congr 1; exact ih o (j / 2) (by omega)
  exact hset (k + 1) m k (Nat.lt_succ_self _)

private theorem seqDrainOrderLoop_skip_head {α : Type}
    (findSite : Func → FunId → Nat → Option α)
    (step : Program → FunId → α → Program × Bool)
    (fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet)
    (fi : FunId) (rest : List FunId) (q : Program)
    (hnext : nextDrainInOrder findSite q counts skipFns (fi :: rest) =
      nextDrainInOrder findSite q counts skipFns rest) :
    seqDrainOrderLoop findSite step fuel counts skipFns (fi :: rest) q =
      seqDrainOrderLoop findSite step fuel counts skipFns rest q := by
  cases fuel with
  | zero => rfl
  | succ fuel' =>
      show (match nextDrainInOrder findSite q counts skipFns (fi :: rest) with
        | none => q
        | some (fi, site, rest) =>
            let (p1, ch) := step q fi site
            if ch then seqDrainOrderLoop findSite step fuel' (counts.insert fi (counts.getD fi 0 + 1)) skipFns (fi :: rest) p1
            else seqDrainOrderLoop findSite step fuel' counts (skipFns.insert fi) rest q) =
        (match nextDrainInOrder findSite q counts skipFns rest with
        | none => q
        | some (fi, site, rest) =>
            let (p1, ch) := step q fi site
            if ch then seqDrainOrderLoop findSite step fuel' (counts.insert fi (counts.getD fi 0 + 1)) skipFns (fi :: rest) p1
            else seqDrainOrderLoop findSite step fuel' counts (skipFns.insert fi) rest q)
      rw [hnext]

private theorem drainOneFuncSpec_connect {α : Type}
    (findSite : Func → FunId → Nat → Option α)
    (step : Program → FunId → α → Program × Bool) (fi : FunId) :
    ∀ (rem fuel used cnt : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet)
      (rest : List FunId) (q : Program),
      skipFns.contains fi = false →
      counts.getD fi 0 = cnt →
      (drainOneFuncSpec findSite step fi rem used cnt q).2.2.2.1 = true →
      (drainOneFuncSpec findSite step fi rem used cnt q).2.1 - used ≤ fuel →
      seqDrainOrderLoop findSite step fuel counts skipFns (fi :: rest) q =
        seqDrainOrderLoop findSite step (fuel - ((drainOneFuncSpec findSite step fi rem used cnt q).2.1 - used))
          (if (drainOneFuncSpec findSite step fi rem used cnt q).2.2.1 == cnt then counts
           else counts.insert fi (drainOneFuncSpec findSite step fi rem used cnt q).2.2.1)
          (if (drainOneFuncSpec findSite step fi rem used cnt q).2.2.2.2 then skipFns.insert fi else skipFns)
          rest (drainOneFuncSpec findSite step fi rem used cnt q).1
  | 0, _, _, _, _, _, _, _, _, _, hterm, _ => by cases hterm
  | rem + 1, fuel, used, cnt, counts, skipFns, rest, q, hskip, hcnt, hterm, hle => by
      unfold drainOneFuncSpec at hterm hle ⊢
      cases hqfi : q.funcs[fi]? with
      | none =>
          simp only [Nat.sub_self, Nat.sub_zero, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
          exact seqDrainOrderLoop_skip_head findSite step fuel counts skipFns fi rest q (by
            rw [nextDrainInOrder]; simp [hskip, hqfi])
      | some F =>
          simp only [hqfi] at hterm hle ⊢
          obtain ⟨opt, hfs⟩ : ∃ opt, findSite F fi cnt = opt := ⟨_, rfl⟩
          simp only [hfs] at hterm hle ⊢
          cases opt with
          | none =>
              simp only [Nat.sub_self, Nat.sub_zero, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
              exact seqDrainOrderLoop_skip_head findSite step fuel counts skipFns fi rest q (by
                rw [nextDrainInOrder]; simp [hskip, hqfi, hcnt, hfs])
          | some site =>
              dsimp only at hterm hle ⊢
              obtain ⟨⟨q1, ch⟩, hst⟩ : ∃ r, step q fi site = r := ⟨_, rfl⟩
              simp only [hst] at hterm hle ⊢
              cases ch with
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hterm hle ⊢
                      have hpos : 1 ≤ fuel := by omega
                      obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' hpos
                      have hsub1 : fuel' + 1 - (used + 1 - used) = fuel' := by omega
                      rw [hsub1]
                      simp only [beq_self_eq_true, ↓reduceIte]
                      conv => lhs; unfold seqDrainOrderLoop nextDrainInOrder
                      simp only [hskip, Bool.false_eq_true, ↓reduceIte, hqfi, hcnt, hfs, hst]
                  | true =>
                      simp only [↓reduceIte] at hterm hle ⊢
                      -- `drainOneFuncSpec` monotonic in `used`: `used + 1 ≤ r'.2.1`
                      have hmono : ∀ (rem0 u0 c0 : Nat) (q0 : Program),
                          u0 ≤ (drainOneFuncSpec findSite step fi rem0 u0 c0 q0).2.1 := by
                        intro rem0
                        induction rem0 with
                        | zero => intro u0 _ _; exact Nat.le_refl _
                        | succ r0 ih0 =>
                            intro u0 c0 q0
                            unfold drainOneFuncSpec
                            cases q0.funcs[fi]? with
                            | none => exact Nat.le_refl _
                            | some F0 =>
                                dsimp only
                                cases findSite F0 fi c0 with
                                | none => exact Nat.le_refl _
                                | some s0 =>
                                    dsimp only
                                    split
                                    · exact Nat.le_trans (Nat.le_succ u0) (ih0 (u0 + 1) (c0 + 1) _)
                                    · exact Nat.le_succ u0
                      have hge : used + 1 ≤ (drainOneFuncSpec findSite step fi rem (used + 1) (cnt + 1) q1).2.1 :=
                        hmono rem (used + 1) (cnt + 1) q1
                      have hpos : 1 ≤ fuel := by omega
                      obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' hpos
                      have hstepUnfold : seqDrainOrderLoop findSite step (fuel' + 1) counts skipFns (fi :: rest) q =
                          seqDrainOrderLoop findSite step fuel' (counts.insert fi (cnt + 1)) skipFns (fi :: rest) q1 := by
                        conv => lhs; unfold seqDrainOrderLoop nextDrainInOrder
                        simp only [hskip, Bool.false_eq_true, ↓reduceIte, hqfi, hcnt, hfs, hst]
                      rw [hstepUnfold]
                      have hih := drainOneFuncSpec_connect findSite step fi rem fuel' (used + 1) (cnt + 1)
                        (counts.insert fi (cnt + 1)) skipFns rest q1 hskip
                        (natMap_getD_insert_self counts fi (cnt + 1)) hterm (by omega)
                      rw [hih]
                      have hfuelEq : fuel' - ((drainOneFuncSpec findSite step fi rem (used + 1) (cnt + 1) q1).2.1 - (used + 1)) =
                          fuel' + 1 - ((drainOneFuncSpec findSite step fi rem (used + 1) (cnt + 1) q1).2.1 - used) := by
                        omega
                      rw [hfuelEq]
                      -- Count monotonic too: `cnt + 1 ≤ r'.2.2.1`, so `r'.2.2.1 != cnt`
                      have hcMono : ∀ (rem0 u0 c0 : Nat) (q0 : Program),
                          c0 ≤ (drainOneFuncSpec findSite step fi rem0 u0 c0 q0).2.2.1 := by
                        intro rem0
                        induction rem0 with
                        | zero => intro _ c0 _; exact Nat.le_refl _
                        | succ r0 ih0 =>
                            intro u0 c0 q0
                            unfold drainOneFuncSpec
                            cases q0.funcs[fi]? with
                            | none => exact Nat.le_refl _
                            | some F0 =>
                                dsimp only
                                cases findSite F0 fi c0 with
                                | none => exact Nat.le_refl _
                                | some s0 =>
                                    dsimp only
                                    split
                                    · exact Nat.le_trans (Nat.le_succ c0) (ih0 (u0 + 1) (c0 + 1) _)
                                    · exact Nat.le_refl _
                      have hcGe := hcMono rem (used + 1) (cnt + 1) q1
                      have hne : ((drainOneFuncSpec findSite step fi rem (used + 1) (cnt + 1) q1).2.2.1 == cnt) = false :=
                        beq_false_of_ne (by omega)
                      rw [hne]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      split
                      · rename_i heq1
                        have h1 : (drainOneFuncSpec findSite step fi rem (used + 1) (cnt + 1) q1).2.2.1 = cnt + 1 :=
                          beq_iff_eq.mp heq1
                        rw [h1]
                      · rw [natMap_insert_insert_self]

/-- Zero-recompute speculative replay for `parDrainOrderPassWithSums`, calling `onMiss`
when `spec[fi]?` is absent so the wave driver can speculatively drain the next `≤ workers`
candidate functions without recomputing `siteArr`. -/
def parDrainOrderReplay {α : Type} (p : Program)
    (siteArr : Array (Option (Nat × Option α))) (spec : Array (Option DrainSpecEntry))
    (findSite : Func → FunId → Nat → Option α)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → α →
      Program × Array (Option CallSummary) × Bool)
    (onMiss : Nat → Src.NatMap Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) →
      SumTrack → Bool → Program × Array (Option CallSummary)) :
    Nat → Src.NatMap Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) →
    SumTrack → Bool → Program × Array (Option CallSummary)
  | 0, _, _, _, q, sums, _, _ => (q, sums)
  | _, _, _, [], q, sums, _, _ => (q, sums)
  | fuel + 1, counts, skipFns, fi :: rest, q, sums, st, ifaceClean =>
      if skipFns.contains fi then
        parDrainOrderReplay p siteArr spec findSite stepWithSums onMiss (fuel + 1) counts skipFns rest q sums st ifaceClean
      else match q.funcs[fi]? with
      | none =>
          parDrainOrderReplay p siteArr spec findSite stepWithSums onMiss (fuel + 1) counts skipFns rest q sums st ifaceClean
      | some F =>
          let curCnt := counts.getD fi 0
          let sameAsP := decide (fi < p.funcs.size) && (some F == p.funcs[fi]?)
          let cachedNone : Bool :=
            if sameAsP then
              match siteArr[fi]? with
              | some (some (c0, none)) => c0 == curCnt
              | _ => false
            else false
          if cachedNone then
            parDrainOrderReplay p siteArr spec findSite stepWithSums onMiss (fuel + 1) counts skipFns rest q sums st ifaceClean
          else if st.isClean && ifaceClean && sameAsP then
            match spec[fi]? with
            | some (some e) =>
                if e.terminated && e.initCnt == curCnt && decide (e.used ≤ fuel + 1) then
                  let G := e.func
                  let q' : Program := if G == F then q else { q with funcs := q.funcs.set! fi G }
                  let ifOk := G == F || funcIfaceEqB F G
                  let st' := st.step F G
                  let sums' := if st'.isClean then sums else localSums q'
                  let counts' := if e.finalCnt == curCnt then counts else counts.insert fi e.finalCnt
                  let skip' := if e.rejected then skipFns.insert fi else skipFns
                  parDrainOrderReplay p siteArr spec findSite stepWithSums onMiss
                    (fuel + 1 - e.used) counts' skip' rest q' sums' st' ifOk
                else
                  seqDrainOrderLoopWithSums findSite stepWithSums (fuel + 1) counts skipFns (fi :: rest) q sums
            | _ =>
                onMiss (fuel + 1) counts skipFns (fi :: rest) q sums st ifaceClean
          else
            seqDrainOrderLoopWithSums findSite stepWithSums (fuel + 1) counts skipFns (fi :: rest) q sums

/-- Wave-batched speculative parallel drain: drains at most `min fuel workers` candidate
functions per wave (1 per core), reusing `siteArr` across waves so passes whose functions
consume multiple fuel steps each never waste work draining beyond the fuel budget. -/
def parDrainOrderWaves {α : Type} (workers : Nat) (weight : Nat → Nat)
    (p : Program) (siteArr : Array (Option (Nat × Option α)))
    (findSite : Func → FunId → Nat → Option α)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → α →
      Program × Array (Option CallSummary) × Bool) :
    Nat → Nat → Src.NatMap Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) →
    SumTrack → Bool → Program × Array (Option CallSummary)
  | 0, fuel, counts, skipFns, order, q, sums, _, _ =>
      seqDrainOrderLoopWithSums findSite stepWithSums fuel counts skipFns order q sums
  | waves + 1, fuel, counts, skipFns, order, q, sums, st, ifaceClean =>
      let fallback := fun f c sk o q' s' (_ : SumTrack) (_ : Bool) =>
        seqDrainOrderLoopWithSums findSite stepWithSums f c sk o q' s'
      if fuel == 0 || !st.isClean || !ifaceClean then
        seqDrainOrderLoopWithSums findSite stepWithSums fuel counts skipFns order q sums
      else
        let fis : Array (FunId × Nat) :=
          (order.filterMap fun fi =>
            if skipFns.contains fi then none
            else match siteArr[fi]? with
            | some (some (c0, some _)) =>
                if c0 == counts.getD fi 0 then some (fi, c0) else none
            | _ => none).take (min fuel workers) |>.toArray
        if fis.size == 0 then
          parDrainOrderReplay p siteArr #[] findSite stepWithSums fallback
            fuel counts skipFns order q sums st ifaceClean
        else if fis.size == 1 then
          parDrainOrderReplay p siteArr #[] findSite stepWithSums fallback
            fuel counts skipFns order q sums SumTrack.dirty false
        else
          let computed : Array (FunId × Option DrainSpecEntry) :=
            parMapRangeWeighted workers (fun k => match fis[k]? with | some (fi, _) => weight fi | none => 0)
              fis.size fun k =>
                match fis[k]? with
                | some (fi, c0) =>
                    let (qFin, _, used, finalCnt, terminated, rejected) :=
                      drainOneFuncWithSums findSite stepWithSums fi fuel 0 c0 p sums
                    match qFin.funcs[fi]? with
                    | some G => (fi, some { func := G, used, finalCnt, terminated, rejected, initCnt := c0 })
                    | none => (fi, none)
                | none => (0, none)
          let spec : Array (Option DrainSpecEntry) :=
            computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, e?) =>
              match e? with | some e => acc.set! fi (some e) | none => acc
          parDrainOrderReplay p siteArr spec findSite stepWithSums
            (parDrainOrderWaves workers weight p siteArr findSite stepWithSums waves)
            fuel counts skipFns order q sums st ifaceClean

/-- Two-phase wave-batched deterministic `workers`-way parallel `seqDrainOrderLoop`. -/
def parDrainOrderPassWithSums {α : Type} (workers : Nat) (weight : Nat → Nat)
    (findSite : Func → FunId → Nat → Option α)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → α →
      Program × Array (Option CallSummary) × Bool)
    (fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) (order : List FunId)
    (p : Program) (sums : Array (Option CallSummary)) :
    Program × Array (Option CallSummary) :=
  if workers ≤ 1 || fuel == 0 || p.funcs.size ≤ 1 then
    seqDrainOrderLoopWithSums findSite stepWithSums fuel counts skipFns order p sums
  else
    -- Phase 1: parallel site discovery across all `0 .. n - 1`
    let siteArr : Array (Option (Nat × Option α)) :=
      parMapRangeWeighted workers weight p.funcs.size fun fi =>
        if skipFns.contains fi then none
        else match p.funcs[fi]? with
        | some F =>
            let c0 := counts.getD fi 0
            some (c0, findSite F fi c0)
        | none => none
    -- Phase 2 & 3: wave-batched parallel drain (`≤ workers` fns/wave) + O(F) replay
    parDrainOrderWaves workers weight p siteArr findSite stepWithSums fuel
      fuel counts skipFns order p sums (SumTrack.init p) true

private def ValidDrainSiteArr {α : Type} (p : Program) (findSite : Func → FunId → Nat → Option α)
    (siteArr : Array (Option (Nat × Option α))) : Prop :=
  ∀ fi c0 s?, siteArr[fi]? = some (some (c0, s?)) →
    ∀ F, p.funcs[fi]? = some F → findSite F fi c0 = s?

private def ValidDrainSpec {α : Type} (p : Program) (fuel0 : Nat)
    (findSite : Func → FunId → Nat → Option α) (step : Program → FunId → α → Program × Bool)
    (spec : Array (Option DrainSpecEntry)) : Prop :=
  ∀ fi e, spec[fi]? = some (some e) →
    let r := drainOneFuncSpec findSite step fi fuel0 0 e.initCnt p
    r.1.funcs[fi]? = some e.func ∧
    r.2.1 = e.used ∧ r.2.2.1 = e.finalCnt ∧ r.2.2.2.1 = e.terminated ∧ r.2.2.2.2 = e.rejected

private theorem validDrainSpec_foldl {α : Type} (p : Program) (fuel0 : Nat)
    (findSite : Func → FunId → Nat → Option α) (step : Program → FunId → α → Program × Bool)
    (ps : List (FunId × Option DrainSpecEntry))
    (hp : ∀ x ∈ ps, ∀ e, x.2 = some e →
      let r := drainOneFuncSpec findSite step x.1 fuel0 0 e.initCnt p
      r.1.funcs[x.1]? = some e.func ∧
      r.2.1 = e.used ∧ r.2.2.1 = e.finalCnt ∧ r.2.2.2.1 = e.terminated ∧ r.2.2.2.2 = e.rejected)
    (init : Array (Option DrainSpecEntry)) (hinit : ValidDrainSpec p fuel0 findSite step init) :
    ValidDrainSpec p fuel0 findSite step (ps.foldl (fun acc (fi, e?) =>
      match e? with | some e => acc.set! fi (some e) | none => acc) init) := by
  induction ps generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
      simp only [List.foldl_cons]
      have hrest := fun y hy => hp y (List.mem_cons_of_mem _ hy)
      cases hx : x.2 with
      | none => exact ih hrest init hinit
      | some e =>
          apply ih hrest _
          intro fi e' hget
          dsimp only at hget
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hget
          by_cases heq : x.1 = fi
          · subst heq
            simp only [↓reduceIte] at hget
            split at hget
            · cases hget; exact hp x (List.mem_cons_self ..) e hx
            · cases hget
          · simp only [heq, ↓reduceIte] at hget
            exact hinit fi e' hget

private theorem parDrainOrderReplay_eq {α : Type} (p : Program) (fuel0 : Nat)
    (siteArr : Array (Option (Nat × Option α))) (spec : Array (Option DrainSpecEntry))
    (findSite : Func → FunId → Nat → Option α)
    (step : Program → FunId → α → Program × Bool)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → α →
      Program × Array (Option CallSummary) × Bool)
    (onMiss : Nat → Src.NatMap Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) →
      SumTrack → Bool → Program × Array (Option CallSummary))
    (hws : ∀ q fi site, stepWithSums q (localSums q) fi site =
      ((step q fi site).1, localSums (step q fi site).1, (step q fi site).2))
    (hloc : ∀ p0 q0 fi site, ProgIfaceEq p0 q0 → SumEnvEqAt fi p0 q0 →
      p0.funcs[fi]? = q0.funcs[fi]? → fi < p0.funcs.size →
      ∃ G ch, step p0 fi site = ({ p0 with funcs := p0.funcs.set! fi G }, ch) ∧
              step q0 fi site = ({ q0 with funcs := q0.funcs.set! fi G }, ch))
    (hsite : ValidDrainSiteArr p findSite siteArr)
    (hspec : ValidDrainSpec p fuel0 findSite step spec)
    (hmiss : ∀ fuel' counts' skipFns' order' q' sums' st' ifaceClean',
      sums' = localSums q' →
      SumTrack.Valid p q' st' →
      (ifaceClean' = true → ProgIfaceEq p q') →
      onMiss fuel' counts' skipFns' order' q' sums' st' ifaceClean' =
        (seqDrainOrderLoop findSite step fuel' counts' skipFns' order' q',
         localSums (seqDrainOrderLoop findSite step fuel' counts' skipFns' order' q'))) :
    ∀ (fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) (order : List FunId)
      (q : Program) (sums : Array (Option CallSummary)) (st : SumTrack) (ifaceClean : Bool),
      sums = localSums q →
      SumTrack.Valid p q st →
      (ifaceClean = true → ProgIfaceEq p q) →
      parDrainOrderReplay p siteArr spec findSite stepWithSums onMiss fuel counts skipFns order q sums st ifaceClean =
        (seqDrainOrderLoop findSite step fuel counts skipFns order q,
         localSums (seqDrainOrderLoop findSite step fuel counts skipFns order q))
  | 0, _, _, order, _, _, _, _, hsq, _, _ => by
      cases order <;> exact Prod.ext rfl hsq
  | fuel + 1, _, _, [], _, _, _, _, hsq, _, _ => by
      subst hsq; rfl
  | fuel + 1, counts, skipFns, fi :: rest, q, sums, st, ifaceClean, hsq, hst, hif => by
      subst hsq
      unfold parDrainOrderReplay
      cases hsk : skipFns.contains fi with
      | true =>
          simp only [↓reduceIte]
          have hskipSeq := seqDrainOrderLoop_skip_head findSite step (fuel + 1) counts skipFns fi rest q (by
            rw [nextDrainInOrder]; simp [hsk])
          rw [hskipSeq]
          exact parDrainOrderReplay_eq p fuel0 siteArr spec findSite step stepWithSums onMiss hws hloc hsite hspec hmiss
            (fuel + 1) counts skipFns rest q (localSums q) st ifaceClean rfl hst hif
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hqfi : q.funcs[fi]? with
          | none =>
              have hskipSeq := seqDrainOrderLoop_skip_head findSite step (fuel + 1) counts skipFns fi rest q (by
                rw [nextDrainInOrder]; simp [hsk, hqfi])
              rw [hskipSeq]
              exact parDrainOrderReplay_eq p fuel0 siteArr spec findSite step stepWithSums onMiss hws hloc hsite hspec hmiss
                (fuel + 1) counts skipFns rest q (localSums q) st ifaceClean rfl hst hif
          | some F =>
              dsimp only
              by_cases hcn : (if (decide (fi < p.funcs.size) && (some F == p.funcs[fi]?)) = true then
                  match siteArr[fi]? with | some (some (c0, none)) => c0 == counts.getD fi 0 | _ => false
                  else false) = true
              · simp only [hcn, ↓reduceIte]
                have hfsNone : findSite F fi (counts.getD fi 0) = none := by
                  split at hcn
                  · rename_i hsame
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsame
                    cases hsa : siteArr[fi]? with
                    | none => simp [hsa] at hcn
                    | some o =>
                        cases o with
                        | none => simp [hsa] at hcn
                        | some pair =>
                            rcases pair with ⟨c0, s?⟩
                            cases s? with
                            | some _ => simp [hsa] at hcn
                            | none =>
                                simp only [hsa, beq_iff_eq] at hcn
                                rw [← hcn]
                                exact hsite fi c0 none hsa F hsame.2.symm
                  · cases hcn
                have hskipSeq := seqDrainOrderLoop_skip_head findSite step (fuel + 1) counts skipFns fi rest q (by
                  rw [nextDrainInOrder]; simp [hsk, hqfi, hfsNone])
                rw [hskipSeq]
                exact parDrainOrderReplay_eq p fuel0 siteArr spec findSite step stepWithSums onMiss hws hloc hsite hspec hmiss
                  (fuel + 1) counts skipFns rest q (localSums q) st ifaceClean rfl hst hif
              · have hcnF : (if (decide (fi < p.funcs.size) && (some F == p.funcs[fi]?)) = true then
                    match siteArr[fi]? with | some (some (c0, none)) => c0 == counts.getD fi 0 | _ => false
                    else false) = false := Bool.eq_false_iff.mpr hcn
                simp only [hcnF, Bool.false_eq_true, ↓reduceIte]
                by_cases hcond : (st.isClean && ifaceClean &&
                    (decide (fi < p.funcs.size) && (some F == p.funcs[fi]?))) = true
                · simp only [hcond, ↓reduceIte]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                  obtain ⟨⟨hs, hi⟩, ⟨hltp, hfi⟩⟩ := hcond
                  have hfi' : p.funcs[fi]? = q.funcs[fi]? := hfi.symm.trans hqfi.symm
                  cases hsp : spec[fi]? with
                  | none => exact hmiss _ _ _ _ _ _ st ifaceClean rfl hst hif
                  | some o =>
                      cases o with
                      | none => exact hmiss _ _ _ _ _ _ st ifaceClean rfl hst hif
                      | some e =>
                          dsimp only
                          by_cases he : (e.terminated && (e.initCnt == counts.getD fi 0) &&
                              decide (e.used ≤ fuel + 1)) = true
                          · simp only [he, ↓reduceIte]
                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
                            obtain ⟨⟨hterm, hcnt⟩, hle⟩ := he
                            have hsumP := SumTrack.sumEnvEq_of_clean hst hs
                            have hifP := hif hi
                            obtain ⟨G', used', cnt', term', rej', hdp, hdq⟩ :=
                              drainOneFuncSpec_local findSite step hloc fi fuel0 0 e.initCnt p q
                                hifP (sumEnvEqAt_of_sumEnvEq hsumP fi) hfi' hltp
                            obtain ⟨hGf, hused, hfcnt, htm, hrj⟩ := hspec fi e hsp
                            rw [hdp] at hGf hused hfcnt htm hrj
                            dsimp only at hGf hused hfcnt htm hrj
                            have hGeq : G' = e.func := by
                              have h2 : (p.funcs.set! fi G')[fi]? = some G' := by
                                rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hltp]
                              rw [h2] at hGf; exact Option.some.inj hGf
                            subst hGeq hused hfcnt htm hrj
                            have hconn := drainOneFuncSpec_connect findSite step fi fuel0 (fuel + 1) 0
                              (counts.getD fi 0) counts skipFns rest q hsk rfl
                            rw [← hcnt, hdq] at hconn
                            dsimp only at hconn
                            simp only [Nat.sub_zero] at hconn
                            have hseqEq := hconn hterm hle
                            rw [hcnt] at hseqEq
                            have hq'eq : (if e.func == F then q else { q with funcs := q.funcs.set! fi e.func }) =
                                { q with funcs := q.funcs.set! fi e.func } := by
                              cases hgf : (e.func == F) with
                              | false => rfl
                              | true =>
                                  have h1 : e.func = F := beq_iff_eq.mp hgf
                                  rw [h1, prog_set!_self q hqfi]
                                  rfl
                            rw [hq'eq, hseqEq]
                            have hst' : SumTrack.Valid p { q with funcs := q.funcs.set! fi e.func } (st.step F e.func) :=
                              SumTrack.valid_step hst hqfi
                            apply parDrainOrderReplay_eq p fuel0 siteArr spec findSite step stepWithSums onMiss
                              hws hloc hsite hspec hmiss (fuel + 1 - e.used)
                              (if e.finalCnt == counts.getD fi 0 then counts else counts.insert fi e.finalCnt)
                              (if e.rejected then skipFns.insert fi else skipFns)
                              rest { q with funcs := q.funcs.set! fi e.func } _ (st.step F e.func) _
                            · split
                              · rename_i hok
                                rw [← localSums_eq_of_sumEnvEq hsumP,
                                    localSums_eq_of_sumEnvEq (SumTrack.sumEnvEq_of_clean hst' hok)]
                              · rfl
                            · exact hst'
                            · intro hok
                              simp only [Bool.or_eq_true, beq_iff_eq] at hok
                              rcases hok with hGF | hifb
                              · rw [hGF, prog_set!_self q hqfi]; exact hifP
                              · exact progIfaceEq_set! hifP fi hqfi (funcIfaceEq_of_bool hifb)
                          · have heF : (e.terminated && (e.initCnt == counts.getD fi 0) &&
                                decide (e.used ≤ fuel + 1)) = false := Bool.eq_false_iff.mpr he
                            simp only [heF, Bool.false_eq_true, ↓reduceIte]
                            exact seqDrainOrderLoopWithSums_eq findSite step stepWithSums hws _ _ _ _ _
                · have hcondF : (st.isClean && ifaceClean &&
                      (decide (fi < p.funcs.size) && (some F == p.funcs[fi]?))) = false :=
                    Bool.eq_false_iff.mpr hcond
                  rw [hcondF]
                  exact seqDrainOrderLoopWithSums_eq findSite step stepWithSums hws _ _ _ _ _

private theorem parDrainOrderWaves_eq {α : Type} (workers : Nat) (weight : Nat → Nat)
    (p : Program) (siteArr : Array (Option (Nat × Option α)))
    (findSite : Func → FunId → Nat → Option α)
    (step : Program → FunId → α → Program × Bool)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → α →
      Program × Array (Option CallSummary) × Bool)
    (hws : ∀ q fi site, stepWithSums q (localSums q) fi site =
      ((step q fi site).1, localSums (step q fi site).1, (step q fi site).2))
    (hloc : ∀ p0 q0 fi site, ProgIfaceEq p0 q0 → SumEnvEqAt fi p0 q0 →
      p0.funcs[fi]? = q0.funcs[fi]? → fi < p0.funcs.size →
      ∃ G ch, step p0 fi site = ({ p0 with funcs := p0.funcs.set! fi G }, ch) ∧
              step q0 fi site = ({ q0 with funcs := q0.funcs.set! fi G }, ch))
    (hsite : ValidDrainSiteArr p findSite siteArr) :
    ∀ (waves fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) (order : List FunId)
      (q : Program) (sums : Array (Option CallSummary)) (st : SumTrack) (ifaceClean : Bool),
      sums = localSums q →
      SumTrack.Valid p q st →
      (ifaceClean = true → ProgIfaceEq p q) →
      parDrainOrderWaves workers weight p siteArr findSite stepWithSums waves
        fuel counts skipFns order q sums st ifaceClean =
        (seqDrainOrderLoop findSite step fuel counts skipFns order q,
         localSums (seqDrainOrderLoop findSite step fuel counts skipFns order q))
  | 0, fuel, counts, skipFns, order, q, sums, _, _, hsq, _, _ => by
      subst hsq
      exact seqDrainOrderLoopWithSums_eq findSite step stepWithSums hws fuel counts skipFns order q
  | waves + 1, fuel, counts, skipFns, order, q, sums, st, ifaceClean, hsq, hst, hif => by
      subst hsq
      unfold parDrainOrderWaves
      dsimp only
      have hfb : ∀ fuel' counts' skipFns' order' q' sums' (st' : SumTrack) (ic' : Bool),
          sums' = localSums q' → SumTrack.Valid p q' st' → (ic' = true → ProgIfaceEq p q') →
          seqDrainOrderLoopWithSums findSite stepWithSums fuel' counts' skipFns' order' q' sums' =
            (seqDrainOrderLoop findSite step fuel' counts' skipFns' order' q',
             localSums (seqDrainOrderLoop findSite step fuel' counts' skipFns' order' q')) := by
        intro fuel' counts' skipFns' order' q' sums' _ _ hsq' _ _
        subst hsq'
        exact seqDrainOrderLoopWithSums_eq findSite step stepWithSums hws fuel' counts' skipFns' order' q'
      split
      · exact seqDrainOrderLoopWithSums_eq findSite step stepWithSums hws fuel counts skipFns order q
      · rename_i hok
        have hclean : st.isClean = true := by
          cases hc : st.isClean <;> simp [hc] at hok ⊢
        have hsumP : localSums q = localSums p :=
          (localSums_eq_of_sumEnvEq (SumTrack.sumEnvEq_of_clean hst hclean)).symm
        let fis : Array (FunId × Nat) :=
          (order.filterMap fun fi =>
            if skipFns.contains fi then none
            else match siteArr[fi]? with
            | some (some (c0, some _)) =>
                if c0 == counts.getD fi 0 then some (fi, c0) else none
            | _ => none).take (min fuel workers) |>.toArray
        split
        · exact parDrainOrderReplay_eq p fuel siteArr #[] findSite step stepWithSums _ hws hloc
            hsite (fun _ _ h => by cases h) hfb fuel counts skipFns order q (localSums q) st ifaceClean rfl hst hif
        · split
          · exact parDrainOrderReplay_eq p fuel siteArr #[] findSite step stepWithSums _ hws hloc
              hsite (fun _ _ h => by cases h) hfb fuel counts skipFns order q (localSums q) SumTrack.dirty false rfl
              (SumTrack.valid_dirty p q) (fun h => by cases h)
          · let computed := parMapRangeWeighted workers
                (fun k => match fis[k]? with | some (fi, _) => weight fi | none => 0)
                fis.size fun k =>
                  match fis[k]? with
                  | some (fi, c0) =>
                      let (qFin, _, used, finalCnt, terminated, rejected) :=
                        drainOneFuncWithSums findSite stepWithSums fi fuel 0 c0 p (localSums q)
                      match qFin.funcs[fi]? with
                      | some G => (fi, some ({ func := G, used, finalCnt, terminated, rejected, initCnt := c0 } : DrainSpecEntry))
                      | none => (fi, none)
                  | none => (0, none)
            let spec := computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, e?) =>
              match e? with | some e => acc.set! fi (some e) | none => acc
            have hspec : ValidDrainSpec p fuel findSite step spec := by
              change ValidDrainSpec p fuel findSite step
                (computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, e?) =>
                  match e? with | some e => acc.set! fi (some e) | none => acc)
              rw [← Array.foldl_toList]
              apply validDrainSpec_foldl p fuel findSite step computed.toList _ _ (fun _ _ h => by
                rw [Array.getElem?_replicate] at h; split at h <;> cases h)
              intro x hx e hxe
              have hx' : x ∈ ((List.range fis.size).toArray.map fun k =>
                  match fis[k]? with
                  | some (fi, c0) =>
                      let (qFin, _, used, finalCnt, terminated, rejected) :=
                        drainOneFuncWithSums findSite stepWithSums fi fuel 0 c0 p (localSums q)
                      match qFin.funcs[fi]? with
                      | some G => (fi, some ({ func := G, used, finalCnt, terminated, rejected, initCnt := c0 } : DrainSpecEntry))
                      | none => (fi, none)
                  | none => (0, none)).toList := by
                simpa only [computed, parMapRangeWeighted_eq] using hx
              rw [Array.toList_map] at hx'
              obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx'
              cases hfk : fis[k]? with
              | none => simp [hfk] at hxe
              | some pair =>
                  rcases pair with ⟨fi, c0⟩
                  simp only [hfk] at hxe ⊢
                  rw [hsumP] at hxe ⊢
                  rw [drainOneFuncWithSums_eq findSite step stepWithSums hws fi fuel 0 c0 p] at hxe ⊢
                  dsimp only at hxe ⊢
                  cases hgf : (drainOneFuncSpec findSite step fi fuel 0 c0 p).1.funcs[fi]? with
                  | none => rw [hgf] at hxe; cases hxe
                  | some G =>
                      rw [hgf] at hxe
                      dsimp only at hxe ⊢
                      cases hxe
                      exact ⟨hgf, rfl, rfl, rfl, rfl⟩
            exact parDrainOrderReplay_eq p fuel siteArr spec findSite step stepWithSums _ hws hloc
              hsite hspec
              (parDrainOrderWaves_eq workers weight p siteArr findSite step stepWithSums hws hloc hsite waves)
              fuel counts skipFns order q (localSums q) st ifaceClean rfl hst hif

theorem parDrainOrderPassWithSums_eq {α : Type} (workers : Nat) (weight : Nat → Nat)
    (findSite : Func → FunId → Nat → Option α)
    (step : Program → FunId → α → Program × Bool)
    (stepWithSums : Program → Array (Option CallSummary) → FunId → α →
      Program × Array (Option CallSummary) × Bool)
    (hws : ∀ q fi site, stepWithSums q (localSums q) fi site =
      ((step q fi site).1, localSums (step q fi site).1, (step q fi site).2))
    (hloc : ∀ p0 q0 fi site, ProgIfaceEq p0 q0 → SumEnvEqAt fi p0 q0 →
      p0.funcs[fi]? = q0.funcs[fi]? → fi < p0.funcs.size →
      ∃ G ch, step p0 fi site = ({ p0 with funcs := p0.funcs.set! fi G }, ch) ∧
              step q0 fi site = ({ q0 with funcs := q0.funcs.set! fi G }, ch))
    (fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) (order : List FunId)
    (p : Program) :
    parDrainOrderPassWithSums workers weight findSite stepWithSums fuel counts skipFns order p (localSums p) =
      (seqDrainOrderLoop findSite step fuel counts skipFns order p,
       localSums (seqDrainOrderLoop findSite step fuel counts skipFns order p)) := by
  unfold parDrainOrderPassWithSums
  split
  · exact seqDrainOrderLoopWithSums_eq findSite step stepWithSums hws fuel counts skipFns order p
  · dsimp only
    let siteArr : Array (Option (Nat × Option α)) :=
      parMapRangeWeighted workers weight p.funcs.size fun fi =>
        if skipFns.contains fi then none
        else match p.funcs[fi]? with
        | some F => some (counts.getD fi 0, findSite F fi (counts.getD fi 0))
        | none => none
    have hsiteArr : ValidDrainSiteArr p findSite siteArr := by
      intro fi c0 s? hget F hpf
      change (parMapRangeWeighted workers weight p.funcs.size fun fi =>
        if skipFns.contains fi then none
        else match p.funcs[fi]? with
        | some F => some (counts.getD fi 0, findSite F fi (counts.getD fi 0))
        | none => none)[fi]? = some (some (c0, s?)) at hget
      rw [parMapRangeWeighted_eq] at hget
      have hlt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.mp hpf).1
      have hidx : ((List.range p.funcs.size).toArray.map fun fi =>
          if skipFns.contains fi then none
          else match p.funcs[fi]? with
          | some F => some (counts.getD fi 0, findSite F fi (counts.getD fi 0))
          | none => none)[fi]? =
          some (if skipFns.contains fi then none
            else match p.funcs[fi]? with
            | some F => some (counts.getD fi 0, findSite F fi (counts.getD fi 0))
            | none => none) := by simp [hlt]
      rw [hidx] at hget
      have h2 := Option.some.inj hget
      cases hsk : skipFns.contains fi with
      | true => simp [hsk] at h2
      | false =>
          simp only [hsk, Bool.false_eq_true, ↓reduceIte, hpf, Option.some.injEq, Prod.mk.injEq] at h2
          rw [← h2.1, h2.2]
    exact parDrainOrderWaves_eq workers weight p siteArr findSite step stepWithSums hws hloc
      hsiteArr fuel fuel counts skipFns order p (localSums p) (SumTrack.init p) true rfl
      (SumTrack.valid_init p) (fun _ => progIfaceEq_refl p)

/-! ## Parallel `evenImmArgsMapPar` + Exact Equivalence (`callPassesEvenImm`) -/

private theorem natMap_get?_insert_eq {α : Type} (m : Src.NatMap α) (k : Nat) (v : α) :
    (m.insert k v).get? k = some v := by
  unfold Src.NatMap.insert
  have hset : ∀ (fuel : Nat) (t : Src.NatMap α) (j : Nat),
      j < fuel → (Src.NatMap.setF fuel t j (some v)).get? j = some v := by
    intro fuel
    induction fuel with
    | zero => intro _ _ hj; omega
    | succ fuel ih =>
        intro t j hj
        rw [Src.NatMap.setF_succ_eq]
        by_cases hj0 : j = 0
        · subst hj0; simp [Src.NatMap.get?_node_eq]
        · have hj0b : (j == 0) = false := beq_false_of_ne hj0
          simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
          by_cases hj2 : j % 2 = 0
          · simp only [hj2, beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq, hj0b]
            exact ih t.parts.2.1 (j / 2) (by omega)
          · have hj2b : (j % 2 == 0) = false := beq_false_of_ne hj2
            simp only [hj2b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq, hj0b]
            exact ih t.parts.2.2 (j / 2) (by omega)
  exact hset (k + 1) m k (Nat.lt_succ_self _)

private theorem natMap_get?_insert_ne {α : Type} (m : Src.NatMap α) {k j : Nat} (v : α)
    (hne : j ≠ k) : (m.insert k v).get? j = m.get? j := by
  unfold Src.NatMap.insert
  have hset : ∀ (fuel : Nat) (t : Src.NatMap α) (k' j' : Nat),
      k' < fuel → j' ≠ k' → (Src.NatMap.setF fuel t k' (some v)).get? j' = t.get? j' := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ hk _; omega
    | succ fuel ih =>
        intro t k' j' hk' hjk
        rw [Src.NatMap.setF_succ_eq]
        cases t with
        | leaf =>
            by_cases hk0 : k' = 0
            · subst hk0
              have hj0 : (j' == 0) = false := beq_false_of_ne hjk
              simp only [beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq, Src.NatMap.parts, hj0,
                Bool.false_eq_true]
              split <;> rfl
            · have hk0b : (k' == 0) = false := beq_false_of_ne hk0
              simp only [hk0b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.parts]
              by_cases hk2 : k' % 2 = 0
              · simp only [hk2, beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq]
                by_cases hj0 : j' = 0
                · simp [hj0]; rfl
                · have hj0b : (j' == 0) = false := beq_false_of_ne hj0
                  simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
                  by_cases hj2 : j' % 2 = 0
                  · simp only [hj2, beq_self_eq_true, ↓reduceIte]
                    exact ih .leaf (k' / 2) (j' / 2) (by omega) (by omega)
                  · have hj2b : (j' % 2 == 0) = false := beq_false_of_ne hj2
                    simp only [hj2b, Bool.false_eq_true, ↓reduceIte]; rfl
              · have hk2b : (k' % 2 == 0) = false := beq_false_of_ne hk2
                simp only [hk2b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq]
                by_cases hj0 : j' = 0
                · simp [hj0]; rfl
                · have hj0b : (j' == 0) = false := beq_false_of_ne hj0
                  simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
                  by_cases hj2 : j' % 2 = 0
                  · simp only [hj2, beq_self_eq_true, ↓reduceIte]; rfl
                  · have hj2b : (j' % 2 == 0) = false := beq_false_of_ne hj2
                    simp only [hj2b, Bool.false_eq_true, ↓reduceIte]
                    exact ih .leaf (k' / 2) (j' / 2) (by omega) (by omega)
        | node v0 z o =>
            by_cases hk0 : k' = 0
            · subst hk0
              have hj0 : (j' == 0) = false := beq_false_of_ne hjk
              simp only [beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq, Src.NatMap.parts, hj0,
                Bool.false_eq_true]
            · have hk0b : (k' == 0) = false := beq_false_of_ne hk0
              simp only [hk0b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.parts]
              by_cases hk2 : k' % 2 = 0
              · simp only [hk2, beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq]
                by_cases hj0 : j' = 0
                · simp [hj0]
                · have hj0b : (j' == 0) = false := beq_false_of_ne hj0
                  simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
                  by_cases hj2 : j' % 2 = 0
                  · simp only [hj2, beq_self_eq_true, ↓reduceIte]
                    exact ih z (k' / 2) (j' / 2) (by omega) (by omega)
                  · have hj2b : (j' % 2 == 0) = false := beq_false_of_ne hj2
                    simp only [hj2b, Bool.false_eq_true, ↓reduceIte]
              · have hk2b : (k' % 2 == 0) = false := beq_false_of_ne hk2
                simp only [hk2b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq]
                by_cases hj0 : j' = 0
                · simp [hj0]
                · have hj0b : (j' == 0) = false := beq_false_of_ne hj0
                  simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
                  by_cases hj2 : j' % 2 = 0
                  · simp only [hj2, beq_self_eq_true, ↓reduceIte]
                  · have hj2b : (j' % 2 == 0) = false := beq_false_of_ne hj2
                    simp only [hj2b, Bool.false_eq_true, ↓reduceIte]
                    exact ih o (k' / 2) (j' / 2) (by omega) (by omega)
  exact hset (k + 1) m k j (Nat.lt_succ_self _) hne

private theorem evenImmMapHas_insert (m : Src.NatMap Src.NatSet) (f idx fi qidx : Nat) :
    evenImmMapHas (m.insert f ((m.getD f .leaf).insert idx)) fi qidx =
      ((fi == f && qidx == idx) || evenImmMapHas m fi qidx) := by
  unfold evenImmMapHas
  by_cases hf : fi = f
  · subst hf
    rw [natMap_get?_insert_eq]
    simp only [beq_self_eq_true, Bool.true_and]
    unfold Src.NatSet.insert Src.NatMap.contains Src.NatMap.getD
    by_cases hi : qidx = idx
    · subst hi
      rw [natMap_get?_insert_eq]; simp
    · rw [natMap_get?_insert_ne _ _ hi]
      have hib : (qidx == idx) = false := beq_false_of_ne hi
      simp only [hib, Bool.false_or]
      cases m.get? fi <;> rfl
  · rw [natMap_get?_insert_ne _ _ hf]
    have hfb : (fi == f) = false := beq_false_of_ne hf
    simp only [hfb, Bool.false_and, Bool.false_or]

private theorem evenImmMapHas_foldl_pairs (ps : List (FunId × Nat)) (m : Src.NatMap Src.NatSet)
    (fi idx : Nat) :
    evenImmMapHas (ps.foldl (fun acc (f, i) => acc.insert f ((acc.getD f .leaf).insert i)) m) fi idx =
      (ps.any (fun (f, i) => fi == f && idx == i) || evenImmMapHas m fi idx) := by
  induction ps generalizing m with
  | nil => simp
  | cons p rest ih =>
      rcases p with ⟨f, i⟩
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, evenImmMapHas_insert]
      cases (fi == f && idx == i) <;> cases (rest.any fun (f', i') => fi == f' && idx == i') <;> simp

private theorem zipIdx_filterMap_even_iff (f fi : FunId) (idx : Nat) :
    ∀ (as : List Arg) (base : Nat),
      ((as.zipIdx base).filterMap fun (a, i) =>
        match a with | .imm w => if w % 2 == 0 then some (f, i) else none | .v _ => none).any
          (fun (f', i') => fi == f' && idx == i') =
      (f == fi && decide (base ≤ idx) &&
        match as[idx - base]? with
        | some (.imm w) => w % 2 == 0
        | _ => false)
  | [], _ => by simp
  | a :: rest, base => by
      simp only [List.zipIdx_cons, List.filterMap_cons]
      have hih := zipIdx_filterMap_even_iff f fi idx rest (base + 1)
      by_cases hbase : idx = base
      · subst hbase
        simp only [Nat.le_refl, decide_true, Bool.and_true, Nat.sub_self, List.getElem?_cons_zero]
        have hgt : (decide (idx + 1 ≤ idx)) = false := by simp
        rw [hgt, Bool.and_false, Bool.false_and] at hih
        cases a with
        | v _ => simpa using hih
        | imm w =>
            cases hw : (w % 2 == 0) with
            | false => simpa [hw] using hih
            | true =>
                simp only [hw, ↓reduceIte, List.any_cons, beq_self_eq_true, Bool.and_true, hih,
                  Bool.or_false]
                by_cases hfe : fi = f
                · subst hfe; simp
                · have h1 : (fi == f) = false := beq_false_of_ne hfe
                  have h2 : (f == fi) = false := beq_false_of_ne (Ne.symm hfe)
                  rw [h1, h2]
      · have hne : (idx == base) = false := beq_false_of_ne hbase
        by_cases hlt : base < idx
        · have hge1 : base ≤ idx := Nat.le_of_lt hlt
          have hge2 : base + 1 ≤ idx := hlt
          have hidxSub : idx - base = (idx - (base + 1)) + 1 := by omega
          simp only [hge1, decide_true, Bool.and_true, hidxSub, List.getElem?_cons_succ]
          simp only [hge2, decide_true, Bool.and_true] at hih
          cases a with
          | v _ => simpa using hih
          | imm w =>
              cases hw : (w % 2 == 0) with
              | false => simpa [hw] using hih
              | true =>
                  simp only [hw, ↓reduceIte, List.any_cons, hne, Bool.and_false, Bool.false_or]
                  exact hih
        · have hnge1 : ¬ base ≤ idx := by omega
          have hnge2 : ¬ base + 1 ≤ idx := by omega
          simp only [hnge1, decide_false, Bool.and_false, Bool.false_and]
          simp only [hnge2, decide_false, Bool.and_false, Bool.false_and] at hih
          cases a with
          | v _ => simpa using hih
          | imm w =>
              cases hw : (w % 2 == 0) with
              | false => simpa [hw] using hih
              | true =>
                  simp only [hw, ↓reduceIte, List.any_cons, hne, Bool.and_false, Bool.false_or]
                  exact hih

private theorem funcEvenImmCalls_any_eq (G : Func) (fi : FunId) (idx : Nat) :
    (funcEvenImmCalls G).any (fun (f, i) => fi == f && idx == i) = funcPassesEvenImm G fi idx := by
  unfold funcEvenImmCalls funcPassesEvenImm
  dsimp only
  have hstmt : ∀ (sts : List Lir.Stmt) (acc : List (FunId × Nat)),
      (sts.foldl (fun a st =>
        match st with
        | .call _ f as =>
            (as.zipIdx.filterMap fun (a, i) =>
              match a with | .imm w => if w % 2 == 0 then some (f, i) else none | .v _ => none) ++ a
        | _ => a) acc).any (fun (f, i) => fi == f && idx == i) =
      (sts.any (fun st =>
        match st with
        | .call _ f as => f == fi && match as[idx]? with | some (.imm w) => w % 2 == 0 | _ => false
        | _ => false) || acc.any (fun (f, i) => fi == f && idx == i)) := by
    intro sts
    induction sts with
    | nil => intro acc; simp
    | cons st rest ih =>
        intro acc
        simp only [List.foldl_cons, List.any_cons]
        rw [ih]
        cases st with
        | call _ f as =>
            simp only [List.any_append]
            have hz := zipIdx_filterMap_even_iff f fi idx as 0
            simp only [Nat.zero_le, decide_true, Bool.and_true, Nat.sub_zero] at hz
            rw [hz]
            cases (f == fi && match as[idx]? with | some (.imm w) => w % 2 == 0 | _ => false) <;>
              cases (rest.any _) <;> simp
        | _ => simp
  have hblks : ∀ (bs : List Lir.Block) (acc : List (FunId × Nat)),
      (bs.foldl (fun acc blk =>
        let acc1 := blk.body.foldl (init := acc) fun a st =>
          match st with
          | .call _ f as =>
              (as.zipIdx.filterMap fun (a, i) =>
                match a with | .imm w => if w % 2 == 0 then some (f, i) else none | .v _ => none) ++ a
          | _ => a
        match blk.term with
        | .tail f as =>
            (as.zipIdx.filterMap fun (a, i) =>
              match a with | .imm w => if w % 2 == 0 then some (f, i) else none | .v _ => none) ++ acc1
        | _ => acc1) acc).any (fun (f, i) => fi == f && idx == i) =
      (bs.any (fun blk =>
        blk.body.any (fun st =>
          match st with
          | .call _ f as => f == fi && match as[idx]? with | some (.imm w) => w % 2 == 0 | _ => false
          | _ => false) ||
        match blk.term with
        | .tail f as => f == fi && match as[idx]? with | some (.imm w) => w % 2 == 0 | _ => false
        | _ => false) || acc.any (fun (f, i) => fi == f && idx == i)) := by
    intro bs
    induction bs with
    | nil => intro acc; simp
    | cons blk rest ih =>
        intro acc
        simp only [List.foldl_cons, List.any_cons]
        rw [ih]
        have hb : (blk.body.foldl (init := acc) fun a st =>
            match st with
            | .call _ f as =>
                (as.zipIdx.filterMap fun (a, i) =>
                  match a with | .imm w => if w % 2 == 0 then some (f, i) else none | .v _ => none) ++ a
            | _ => a).any (fun (f, i) => fi == f && idx == i) =
            (blk.body.any (fun st =>
              match st with
              | .call _ f as => f == fi && match as[idx]? with | some (.imm w) => w % 2 == 0 | _ => false
              | _ => false) || acc.any (fun (f, i) => fi == f && idx == i)) := by
          rw [← Array.foldl_toList, hstmt, Array.any_toList]
        cases blk.term with
        | tail f as =>
            simp only [List.any_append]
            have hz := zipIdx_filterMap_even_iff f fi idx as 0
            simp only [Nat.zero_le, decide_true, Bool.and_true, Nat.sub_zero] at hz
            rw [hz, hb]
            cases (blk.body.any _) <;>
              cases (f == fi && match as[idx]? with | some (.imm w) => w % 2 == 0 | _ => false) <;>
              cases (rest.any _) <;> simp
        | _ =>
            dsimp only
            rw [hb]
            cases (blk.body.any _) <;> cases (rest.any _) <;> simp
  change (G.blocks.foldl (init := []) fun acc blk =>
      let acc1 := blk.body.foldl (init := acc) fun a st =>
        match st with
        | .call _ f as =>
            (as.zipIdx.filterMap fun (a, i) =>
              match a with | .imm w => if w % 2 == 0 then some (f, i) else none | .v _ => none) ++ a
        | _ => a
      match blk.term with
      | .tail f as =>
          (as.zipIdx.filterMap fun (a, i) =>
            match a with | .imm w => if w % 2 == 0 then some (f, i) else none | .v _ => none) ++ acc1
      | _ => acc1).any (fun (f, i) => fi == f && idx == i) =
    G.blocks.any (fun blk =>
      blk.body.any (fun st =>
        match st with
        | .call _ f as => f == fi && match as[idx]? with | some (.imm w) => w % 2 == 0 | _ => false
        | _ => false) ||
      match blk.term with
      | .tail f as => f == fi && match as[idx]? with | some (.imm w) => w % 2 == 0 | _ => false
      | _ => false)
  rw [← Array.foldl_toList, hblks, Array.any_toList]
  simp

theorem evenImmMapHas_eq_callPassesEvenImm (p : Program) (fi : FunId) (idx : Nat) :
    evenImmMapHas (evenImmArgsMap p.funcs) fi idx = callPassesEvenImm p fi idx := by
  unfold evenImmArgsMap callPassesEvenImm
  have hgo : ∀ (gs : List Func) (m : Src.NatMap Src.NatSet),
      evenImmMapHas (gs.foldl (fun m G =>
        (funcEvenImmCalls G).foldl (init := m) fun acc (f, i) =>
          acc.insert f ((acc.getD f .leaf).insert i)) m) fi idx =
      (gs.any (fun G => funcPassesEvenImm G fi idx) || evenImmMapHas m fi idx) := by
    intro gs
    induction gs with
    | nil => intro m; simp
    | cons G rest ih =>
        intro m
        simp only [List.foldl_cons, List.any_cons]
        rw [ih, evenImmMapHas_foldl_pairs, funcEvenImmCalls_any_eq]
        cases funcPassesEvenImm G fi idx <;> cases (rest.any fun G => funcPassesEvenImm G fi idx) <;> simp
  rw [← Array.foldl_toList, hgo]
  have hleaf : evenImmMapHas .leaf fi idx = false := rfl
  rw [hleaf, Bool.or_false, ← Array.any_toList]
  rfl

theorem findVersionOddFuncSiteWithMap_eq (p : Program) (fi : FunId) (F : Func) :
    findVersionOddFuncSiteWithMap (evenImmArgsMap p.funcs) fi F =
      findVersionOddFuncSiteIn p fi F := by
  unfold findVersionOddFuncSiteWithMap findVersionOddFuncSiteIn
  cases findVersionOddFuncSite F with
  | none => rfl
  | some ps =>
      have hfilt : (ps.filter fun r =>
          match (F.params.zipIdx.find? (·.1 == r)).map (·.2) with
          | some i => !evenImmMapHas (evenImmArgsMap p.funcs) fi i
          | none => true) =
        (ps.filter fun r =>
          match (F.params.zipIdx.find? (·.1 == r)).map (·.2) with
          | some i => !callPassesEvenImm p fi i
          | none => true) := by
        apply List.filter_congr
        intro r _
        cases (F.params.zipIdx.find? (·.1 == r)).map (·.2) with
        | none => rfl
        | some i => dsimp only; rw [evenImmMapHas_eq_callPassesEvenImm]
      change (let ps' := ps.filter fun r =>
          match (F.params.zipIdx.find? (·.1 == r)).map (·.2) with
          | some i => !evenImmMapHas (evenImmArgsMap p.funcs) fi i
          | none => true
        if ps'.length == ps.length then some ps
        else if ps'.isEmpty then none
        else if versionOddFuncOk F ps' (nextFreshVReg F) then some ps'
        else none) = _
      rw [hfilt]; rfl

/-- Parallel `evenImmArgsMap`: extracts `funcEvenImmCalls` across `workers` LPT-balanced
tasks and folds into `Src.NatMap Src.NatSet`, provably equal to `evenImmArgsMap funcs`. -/
def evenImmArgsMapPar (workers : Nat) (weight : Nat → Nat) (funcs : Array Func) :
    Src.NatMap Src.NatSet :=
  if workers ≤ 1 || funcs.size ≤ 1 then evenImmArgsMap funcs
  else
    let calls : Array (List (FunId × Nat)) :=
      parMapRangeWeighted workers weight funcs.size fun fi =>
        match funcs[fi]? with
        | some G => funcEvenImmCalls G
        | none => []
    calls.foldl (init := .leaf) fun m ps =>
      ps.foldl (init := m) fun acc (f, idx) =>
        acc.insert f ((acc.getD f .leaf).insert idx)

theorem evenImmArgsMapPar_eq (workers : Nat) (weight : Nat → Nat) (funcs : Array Func) :
    evenImmArgsMapPar workers weight funcs = evenImmArgsMap funcs := by
  unfold evenImmArgsMapPar evenImmArgsMap
  split
  · rfl
  · dsimp only
    rw [parMapRangeWeighted_eq]
    have hfold : ∀ (l : List Func) (init : Src.NatMap Src.NatSet),
        (List.range l.length).foldl (fun m i =>
          (match l[i]? with | some G => funcEvenImmCalls G | none => []).foldl
            (init := m) fun acc (f, idx) => acc.insert f ((acc.getD f .leaf).insert idx)) init =
        l.foldl (fun m G =>
          (funcEvenImmCalls G).foldl (init := m) fun acc (f, idx) =>
            acc.insert f ((acc.getD f .leaf).insert idx)) init := by
      intro l
      induction l with
      | nil => intro init; rfl
      | cons G rest ih =>
          intro init
          rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
          exact ih _
    rw [← Array.foldl_toList, Array.toList_map, List.toList_toArray, List.foldl_map, ← Array.foldl_toList]
    have hlen : funcs.size = funcs.toList.length := by simp
    have hcongr : (List.range funcs.size).foldl (fun (m : Src.NatMap Src.NatSet) i =>
        (match funcs[i]? with | some G => funcEvenImmCalls G | none => []).foldl
          (init := m) fun (acc : Src.NatMap Src.NatSet) (f, idx) =>
            acc.insert f ((acc.getD f Src.NatMap.leaf).insert idx)) Src.NatMap.leaf =
        (List.range funcs.toList.length).foldl (fun (m : Src.NatMap Src.NatSet) i =>
        (match funcs.toList[i]? with | some G => funcEvenImmCalls G | none => []).foldl
          (init := m) fun (acc : Src.NatMap Src.NatSet) (f, idx) =>
            acc.insert f ((acc.getD f Src.NatMap.leaf).insert idx)) Src.NatMap.leaf := by
      rw [hlen]
      congr 1
      funext m i
      rw [← Array.getElem?_toList]
    rw [hcongr]
    exact hfold funcs.toList .leaf

/-- Two programs agree on `callPassesEvenImm` for every `(fi, idx)`. -/
def EvenMapEq (p q : Program) : Prop :=
  ∀ fi idx, callPassesEvenImm p fi idx = callPassesEvenImm q fi idx

theorem evenMapEq_refl (p : Program) : EvenMapEq p p := fun _ _ => rfl

/-- Whether `F` and `G` pass the exact same *set* of `(callee, argIdx)` even-immediate pairs
(ignoring duplicates introduced when versioning clones a function's blocks). -/
def funcEvenImmCallsSameSet (F G : Func) : Bool :=
  let csF := funcEvenImmCalls F
  let csG := funcEvenImmCalls G
  csG.all (fun p => csF.any (· == p)) && csF.all (fun p => csG.any (· == p))

theorem evenMapEq_set!_sameSet {p q : Program} (h : EvenMapEq p q) (fi : FunId) {F G : Func}
    (hqfi : q.funcs[fi]? = some F) (hcalls : funcEvenImmCallsSameSet F G = true) :
    EvenMapEq p { q with funcs := q.funcs.set! fi G } := by
  intro f idx
  rw [h f idx]
  have hlt : fi < q.funcs.size := (Array.getElem?_eq_some_iff.mp hqfi).1
  unfold funcEvenImmCallsSameSet at hcalls
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hcalls
  have hFG : funcPassesEvenImm G f idx = funcPassesEvenImm F f idx := by
    rw [← funcEvenImmCalls_any_eq, ← funcEvenImmCalls_any_eq, Bool.eq_iff_iff]
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hfx⟩
      obtain ⟨y, hy, rfl⟩ := hcalls.1 x hx
      exact ⟨y, hy, hfx⟩
    · rintro ⟨x, hx, hfx⟩
      obtain ⟨y, hy, rfl⟩ := hcalls.2 x hx
      exact ⟨y, hy, hfx⟩
  unfold callPassesEvenImm
  change q.funcs.any (fun H => funcPassesEvenImm H f idx) =
    (q.funcs.set! fi G).any (fun H => funcPassesEvenImm H f idx)
  rw [Bool.eq_iff_iff]
  simp only [← Array.any_toList, List.any_eq_true, Array.mem_toList_iff]
  constructor
  · rintro ⟨H, hH, hp⟩
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hH
    by_cases hji : j = fi
    · subst hji
      have hF' : q.funcs[j] = F := Option.some.inj (by rw [← Array.getElem?_eq_getElem hj]; exact hqfi)
      refine ⟨G, ?_, by rw [hFG, ← hF']; exact hp⟩
      have hget : (q.funcs.set! j G)[j]? = some G := by
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hlt]
      exact Array.mem_of_getElem? hget
    · refine ⟨q.funcs[j], ?_, hp⟩
      have hget : (q.funcs.set! fi G)[j]? = some q.funcs[j] := by
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        simp only [Ne.symm hji, ↓reduceIte]
        exact Array.getElem?_eq_getElem hj
      exact Array.mem_of_getElem? hget
  · rintro ⟨H, hH, hp⟩
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hH
    have hj' : j < q.funcs.size := by simpa [Array.set!_eq_setIfInBounds] using hj
    by_cases hji : j = fi
    · subst hji
      have hG' : (q.funcs.set! j G)[j] = G := by
        have hget : (q.funcs.set! j G)[j]? = some G := by
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hlt]
        exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hj]; exact hget)
      refine ⟨F, Array.mem_of_getElem? hqfi, ?_⟩
      rw [hG'] at hp; rw [← hFG]; exact hp
    · have hget : (q.funcs.set! fi G)[j] = q.funcs[j] := by
        have h1 : (q.funcs.set! fi G)[j]? = q.funcs[j]? := by
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
        rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hj'] at h1
        exact Option.some.inj h1
      rw [hget] at hp
      exact ⟨q.funcs[j], Array.mem_of_getElem? (Array.getElem?_eq_getElem hj'), hp⟩

theorem evenMapEq_set! {p q : Program} (h : EvenMapEq p q) (fi : FunId) {F G : Func}
    (hqfi : q.funcs[fi]? = some F) (hcalls : funcEvenImmCalls G = funcEvenImmCalls F) :
    EvenMapEq p { q with funcs := q.funcs.set! fi G } := by
  intro f idx
  rw [h f idx]
  have hlt : fi < q.funcs.size := (Array.getElem?_eq_some_iff.mp hqfi).1
  have hFG : funcPassesEvenImm G f idx = funcPassesEvenImm F f idx := by
    rw [← funcEvenImmCalls_any_eq, hcalls, funcEvenImmCalls_any_eq]
  unfold callPassesEvenImm
  change q.funcs.any (fun H => funcPassesEvenImm H f idx) =
    (q.funcs.set! fi G).any (fun H => funcPassesEvenImm H f idx)
  rw [Bool.eq_iff_iff]
  simp only [← Array.any_toList, List.any_eq_true, Array.mem_toList_iff]
  constructor
  · rintro ⟨H, hH, hp⟩
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hH
    by_cases hji : j = fi
    · subst hji
      have hF' : q.funcs[j] = F := Option.some.inj (by rw [← Array.getElem?_eq_getElem hj]; exact hqfi)
      refine ⟨G, ?_, by rw [hFG, ← hF']; exact hp⟩
      have hget : (q.funcs.set! j G)[j]? = some G := by
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hlt]
      exact Array.mem_of_getElem? hget
    · refine ⟨q.funcs[j], ?_, hp⟩
      have hget : (q.funcs.set! fi G)[j]? = some q.funcs[j] := by
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        simp only [Ne.symm hji, ↓reduceIte]
        exact Array.getElem?_eq_getElem hj
      exact Array.mem_of_getElem? hget
  · rintro ⟨H, hH, hp⟩
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hH
    have hj' : j < q.funcs.size := by simpa [Array.set!_eq_setIfInBounds] using hj
    by_cases hji : j = fi
    · subst hji
      have hG' : (q.funcs.set! j G)[j] = G := by
        have hget : (q.funcs.set! j G)[j]? = some G := by
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hlt]
        exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hj]; exact hget)
      refine ⟨F, Array.mem_of_getElem? hqfi, ?_⟩
      rw [hG'] at hp; rw [← hFG]; exact hp
    · have hget : (q.funcs.set! fi G)[j] = q.funcs[j] := by
        have h1 : (q.funcs.set! fi G)[j]? = q.funcs[j]? := by
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
        rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hj'] at h1
        exact Option.some.inj h1
      rw [hget] at hp
      exact ⟨q.funcs[j], Array.mem_of_getElem? (Array.getElem?_eq_getElem hj'), hp⟩

/-! ## Parallel `Program.wellFormed` & `stripMine4ProgramPar` -/

/-- Parallel whole-program well-formedness check (`Program.wellFormed`), checking every
function's `checkShape` and `checkSsa` in parallel across `workers` LPT-balanced tasks. -/
def programWellFormedPar (workers : Nat) (weight : Nat → Nat) (p : Program) : Bool :=
  if workers ≤ 1 || p.funcs.size ≤ 1 then p.wellFormed
  else if !(p.main < p.funcs.size) then false
  else
    let okArr : Array Bool :=
      parMapRangeWeighted workers weight p.funcs.size fun fi =>
        match p.funcs[fi]? with
        | some F => (F.checkShape p fi).toBool && (F.checkSsa fi).toBool
        | none => false
    okArr.all id

private theorem forIn'_range_unit_ok_iff {n : Nat}
    (body : (i : Nat) → i ∈ [:n] → Except String Unit) :
    (forIn' [:n] PUnit.unit (fun j hj _ => do body j hj; pure (.yield ())) : Except String Unit) = .ok () ↔
      ∀ (j : Nat) (hj : j < n), body j ⟨Nat.zero_le j, hj, by dsimp; omega⟩ = .ok () := by
  have hlist : ∀ (xs : List Nat) (b : (a : Nat) → a ∈ xs → Except String Unit),
      (forIn' xs PUnit.unit (fun a ha _ => do b a ha; pure (.yield ())) : Except String Unit) = .ok () ↔
        ∀ (a : Nat) (ha : a ∈ xs), b a ha = .ok () := by
    intro xs
    induction xs with
    | nil => intro _; simp [pure, Except.pure]
    | cons x rest ih =>
        intro b
        rw [List.forIn'_cons]
        have hstep : ∀ (e : Except String Unit) (k : ForInStep Unit → Except String Unit),
            ((do e; pure (ForInStep.yield ())) >>= k) =
            match e with | .error msg => .error msg | .ok () => k (.yield ()) := by
          intro e k; cases e with | error _ => rfl | ok u => cases u; rfl
        rw [hstep]
        cases hx : b x (List.mem_cons_self ..) with
        | error _ =>
            constructor
            · intro h; cases h
            · intro hall; have h0 := hall x (List.mem_cons_self ..); rw [hx] at h0; cases h0
        | ok u =>
            cases u; dsimp only
            rw [ih (fun a ha => b a (List.mem_cons_of_mem x ha))]
            constructor
            · intro hr a ha; cases ha with | head => exact hx | tail _ hm => exact hr a hm
            · intro hall a ha; exact hall a (List.mem_cons_of_mem x ha)
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range', hlist]
  have hsz : [:n].size = n := by simp [Std.Legacy.Range.size]
  constructor
  · intro h j hj
    have hmem : j ∈ List.range' [:n].start [:n].size [:n].step := by
      rw [hsz]; exact List.mem_range'.2 ⟨j, hj, by dsimp; omega⟩
    exact h j hmem
  · intro h j hmem
    have hlt : j < n := by
      rw [hsz] at hmem; obtain ⟨k, hk, heq⟩ := List.mem_range'.1 hmem; dsimp only at heq; omega
    exact h j hlt

private theorem program_wellFormed_iff_par (p : Program) :
    p.wellFormed = true ↔
      p.main < p.funcs.size ∧
      ∀ (fi : Nat) (hfi : fi < p.funcs.size),
        p.funcs[fi].checkShape p fi = .ok () ∧ p.funcs[fi].checkSsa fi = .ok () := by
  unfold Lir.Program.wellFormed Lir.Program.check
  dsimp only
  by_cases hm : p.main < p.funcs.size
  · simp only [hm, ↓reduceIte]
    have hbind : ∀ (e : Except String Unit), (e >>= fun _ => (pure () : Except String Unit)) = e := by
      intro e; cases e with | error _ => rfl | ok u => cases u; rfl
    rw [hbind]
    have htoBool : ∀ (e : Except String Unit), e.toBool = true ↔ e = .ok () := by
      intro e; cases e with | error _ => simp [Except.toBool] | ok u => cases u; simp [Except.toBool]
    rw [htoBool]
    have hstepEq : ∀ (fi : Nat) (hfi : fi ∈ [:p.funcs.size]),
        (do p.funcs[fi].checkShape p fi; p.funcs[fi].checkSsa fi : Except String Unit) = .ok () ↔
          p.funcs[fi].checkShape p fi = .ok () ∧ p.funcs[fi].checkSsa fi = .ok () := by
      intro fi _
      cases h1 : p.funcs[fi].checkShape p fi with
      | error _ => simp [bind, Except.bind]
      | ok u =>
          cases u; simp only [bind, Except.bind, true_and]
    have hassoc : (forIn' [:p.funcs.size] PUnit.unit (fun fi h _ => do
        p.funcs[fi].checkShape p fi
        p.funcs[fi].checkSsa fi
        pure (ForInStep.yield PUnit.unit)) : Except String Unit) =
      (forIn' [:p.funcs.size] PUnit.unit (fun fi h _ => do
        (do p.funcs[fi].checkShape p fi; p.funcs[fi].checkSsa fi : Except String Unit)
        pure (ForInStep.yield ())) : Except String Unit) := by
      congr 1; funext fi h _
      cases p.funcs[fi].checkShape p fi with
      | error _ => rfl
      | ok u => cases u; rfl
    rw [hassoc, forIn'_range_unit_ok_iff (n := p.funcs.size)
      (fun fi hfi => (do p.funcs[fi].checkShape p fi; p.funcs[fi].checkSsa fi : Except String Unit))]
    constructor
    · intro hall; exact ⟨trivial, fun fi hfi => (hstepEq fi ⟨Nat.zero_le fi, hfi, by dsimp; omega⟩).mp (hall fi hfi)⟩
    · rintro ⟨_, hall⟩ fi hfi; exact (hstepEq fi ⟨Nat.zero_le fi, hfi, by dsimp; omega⟩).mpr (hall fi hfi)
  · simp [hm, Except.toBool, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem programWellFormedPar_eq (workers : Nat) (weight : Nat → Nat) (p : Program) :
    programWellFormedPar workers weight p = p.wellFormed := by
  unfold programWellFormedPar
  split
  · rfl
  · by_cases hm : p.main < p.funcs.size
    · simp only [hm, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [parMapRangeWeighted_eq]
      rw [Bool.eq_iff_iff, program_wellFormed_iff_par]
      simp only [hm, true_and, ← Array.all_toList, Array.toList_map,
        List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply, id_eq]
      constructor
      · intro hall fi hfi
        have h1 := hall fi hfi
        rw [Array.getElem?_eq_getElem hfi] at h1
        simp only [Bool.and_eq_true] at h1
        constructor
        · cases hs : p.funcs[fi].checkShape p fi with
          | error _ => rw [hs] at h1; cases h1.1
          | ok u => cases u; rfl
        · cases hs : p.funcs[fi].checkSsa fi with
          | error _ => rw [hs] at h1; cases h1.2
          | ok u => cases u; rfl
      · intro hall fi hfi
        obtain ⟨h1, h2⟩ := hall fi hfi
        rw [Array.getElem?_eq_getElem hfi]
        simp [h1, h2, Except.toBool]
    · simp only [hm, decide_false, Bool.not_false, ↓reduceIte]
      symm
      rw [Bool.eq_false_iff]
      intro hwf
      exact hm ((program_wellFormed_iff_par p).mp hwf).1

/-- Updating function `fi` in an already well-formed program `p` with an interface-preserving
body `G` keeps `q.wellFormed = checkFuncWf q fi`. -/
theorem wellFormed_set!_eq_checkFuncWf {p : Program} (hp : p.wellFormed = true)
    (fi : FunId) {F G : Func} (hF : p.funcs[fi]? = some F) (hif : FuncIfaceEq F G) :
    ({ p with funcs := p.funcs.set! fi G } : Program).wellFormed =
      checkFuncWf { p with funcs := p.funcs.set! fi G } fi := by
  let q : Program := { p with funcs := p.funcs.set! fi G }
  have hlt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.mp hF).1
  have hsz : q.funcs.size = p.funcs.size := by simp [q, Array.set!_eq_setIfInBounds]
  have hpi : ProgIfaceEq p q := progIfaceEq_set! (progIfaceEq_refl p) fi hF hif
  obtain ⟨hm, hall⟩ := (program_wellFormed_iff_par p).mp hp
  have hqfi : q.funcs[fi]? = some G := by
    simp [q, Array.set!_eq_setIfInBounds, hlt]
  rw [Bool.eq_iff_iff, program_wellFormed_iff_par]
  unfold checkFuncWf
  rw [hqfi]
  dsimp only
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨_, hqall⟩
    obtain ⟨hs, hssa⟩ := hqall fi (hsz.symm ▸ hlt)
    have hqget : q.funcs[fi]'(hsz.symm ▸ hlt) = G :=
      Option.some.inj (by rw [← Array.getElem?_eq_getElem]; exact hqfi)
    rw [hqget] at hs hssa
    exact ⟨by rw [hs]; rfl, by rw [hssa]; rfl⟩
  · rintro ⟨hsB, hssaB⟩
    have hs : G.checkShape q fi = .ok () := by
      cases h : G.checkShape q fi with
      | error _ => rw [h] at hsB; cases hsB
      | ok u => cases u; rfl
    have hssa : G.checkSsa fi = .ok () := by
      cases h : G.checkSsa fi with
      | error _ => rw [h] at hssaB; cases hssaB
      | ok u => cases u; rfl
    refine ⟨by show p.main < q.funcs.size; rw [hsz]; exact hm, fun j hj => ?_⟩
    have hjp : j < p.funcs.size := hsz ▸ hj
    by_cases hji : j = fi
    · subst hji
      have hqget : q.funcs[j]'hj = G :=
        Option.some.inj (by rw [← Array.getElem?_eq_getElem]; exact hqfi)
      rw [hqget]
      exact ⟨hs, hssa⟩
    · have hqget : q.funcs[j]'hj = p.funcs[j]'hjp := by
        have h1 : q.funcs[j]? = p.funcs[j]? := by
          simp [q, Array.set!_eq_setIfInBounds, Ne.symm hji]
        rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hjp] at h1
        exact Option.some.inj h1
      rw [hqget]
      obtain ⟨hjs, hjssa⟩ := hall j hjp
      exact ⟨by rw [func_checkShape_eq_of_iface hpi j (p.funcs[j]'hjp)]; exact hjs, hjssa⟩

private theorem buildStripMine4Func_iface (F : Func) (site : StripMine4Site) :
    FuncIfaceEq F (buildStripMine4Func F site) := ⟨rfl, rfl, rfl⟩

/-- Precomputed strip-mining candidate for function `fi`. -/
private structure StripMineSpecEntry where
  site : Label × Label × Label × Nat × Nat
  func : Func
  wfOk : Bool

/-- Single-pass O(F) replay for `stripMine4ProgramPar` (structural on `order`). -/
private def stripMine4Replay (p : Program)
    (siteArr : Array (Option (Label × Label × Label × Nat × Nat)))
    (spec : Array (Option StripMineSpecEntry)) :
    Nat → Src.NatSet → List FunId → Program → Bool → Program
  | 0, _, _, q, _ => q
  | _ + 1, _, [], q, _ => q
  | fuel + 1, doneFns, lo :: rest, q, qWf =>
      if doneFns.contains lo then
        stripMine4Replay p siteArr spec (fuel + 1) doneFns rest q qWf
      else
        match siteArr[lo]? with
        | some none =>
            stripMine4Replay p siteArr spec (fuel + 1) doneFns rest q qWf
        | some (some (ph, h, b, ivIdx, step)) =>
            if qWf then
              match spec[lo]? with
              | some (some e) =>
                  if e.wfOk then
                    let q1 : Program := { q with funcs := q.funcs.set! lo e.func }
                    stripMine4Replay p siteArr spec fuel (doneFns.insert lo) rest q1 true
                  else q
              | _ =>
                  let (q1, ch) := stripMine4LoopSiteChecked q lo ph h b ivIdx step
                  if ch then stripMine4ProgramFuel fuel (doneFns.insert lo) q1 else q
            else
              let (q1, ch) := stripMine4LoopSiteChecked q lo ph h b ivIdx step
              if ch then stripMine4ProgramFuel fuel (doneFns.insert lo) q1 else q
        | none =>
            stripMine4ProgramFuel (fuel + 1) doneFns q

/-- Deterministic `workers`-way parallel `stripMine4Program`:
1. Phase 1: parallel `findStripMine4Site` scan across all `0 .. n - 1`.
2. Returns `p` immediately if zero functions qualify (avoiding `p.wellFormed`).
3. Phase 2: parallel `buildStripMine4Func` + `checkFuncWf` on the first `≤ stripMine4Fuel` sites,
   plus a single parallel `programWellFormedPar` check.
4. Phase 3: O(F) replay in exact ascending `FunId` order using `wellFormed_set!_eq_checkFuncWf`. -/
def stripMine4ProgramPar (workers : Nat) (weight : Nat → Nat) (p : Program) : Program :=
  if workers ≤ 1 || p.funcs.size ≤ 1 then stripMine4Program p
  else
    let siteArr : Array (Option (Label × Label × Label × Nat × Nat)) :=
      parMapRangeWeighted workers weight p.funcs.size fun fi =>
        match p.funcs[fi]? with
        | some F => findStripMine4Site F
        | none => none
    let fis : Array (FunId × Label × Label × Label × Nat × Nat) :=
      ((List.range p.funcs.size).filterMap fun fi =>
        match siteArr[fi]? with
        | some (some site) => some (fi, site)
        | _ => none).take stripMine4Fuel |>.toArray
    if fis.isEmpty then p
    else
      let pwf := programWellFormedPar workers weight p
      let computed : Array (FunId × Option StripMineSpecEntry) :=
        parMapRangeWeighted workers (fun k => match fis[k]? with | some (fi, _) => weight fi | none => 0)
          fis.size fun k =>
            match fis[k]? with
            | some (fi, site@(ph, h, b, ivIdx, step)) =>
                match p.funcs[fi]? with
                | some F =>
                    match checkStripMine4Site F ph h b ivIdx step with
                    | some smSite =>
                        let G := buildStripMine4Func F smSite
                        let wfOk := (G.checkShape p fi).toBool && (G.checkSsa fi).toBool
                        (fi, some { site, func := G, wfOk })
                    | none => (fi, none)
                | none => (fi, none)
            | none => (0, none)
      let spec : Array (Option StripMineSpecEntry) :=
        computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, e?) =>
          match e? with
          | some e => acc.set! fi (some e)
          | none => acc
      stripMine4Replay p siteArr spec stripMine4Fuel .leaf (List.range p.funcs.size) p pwf

private theorem list_findSome?_split_range (n lo : Nat) (hlo : lo ≤ n)
    {β : Type} (f : Nat → Option β) (hpre : ∀ j, j < lo → f j = none) :
    (List.range n).findSome? f = (List.range' lo (n - lo)).findSome? f := by
  have hcat : List.range n = List.range lo ++ List.range' lo (n - lo) := by
    rw [List.range_eq_range', List.range_eq_range']
    have h1 := List.range'_append (s := 0) (m := lo) (n := n - lo) (step := 1)
    simp only [Nat.zero_add, Nat.one_mul, Nat.add_sub_of_le hlo] at h1
    exact h1.symm
  rw [hcat, List.findSome?_append]
  have hnone : (List.range lo).findSome? f = none := by
    rw [List.findSome?_eq_none_iff]
    intro j hj
    exact hpre j (List.mem_range.mp hj)
  rw [hnone]
  rfl

private theorem stripMine4ProgramFuel_of_findNone (fuel : Nat) (doneFns : Src.NatSet) (q : Program)
    (h : ∀ j, j < q.funcs.size → doneFns.contains j = true ∨
      match q.funcs[j]? with | some F => findStripMine4Site F = none | none => True) :
    stripMine4ProgramFuel (fuel + 1) doneFns q = q := by
  unfold stripMine4ProgramFuel
  dsimp only
  split
  · rfl
  · rename_i fi ph hL b ivIdx step hfind
    exfalso
    obtain ⟨l1, a, l2, hcat, ha, _⟩ := List.findSome?_eq_some_iff.mp hfind
    have hlt : a < q.funcs.size := List.mem_range.mp (hcat ▸ List.mem_append_right l1 (List.mem_cons_self ..))
    rcases h a hlt with hd | hnf
    · simp [hd] at ha
    · cases hqa : q.funcs[a]? with
      | none => simp [hqa] at ha
      | some F => rw [hqa] at hnf; simp [hqa, hnf] at ha

private theorem stripMine4ProgramFuel_of_findSome (fuel : Nat) (doneFns : Src.NatSet) (q : Program)
    (lo : Nat) (F : Func) (ph hL b : Label) (ivIdx step : Nat)
    (hlt : lo < q.funcs.size)
    (hd : doneFns.contains lo = false)
    (hqlo : q.funcs[lo]? = some F)
    (hfs : findStripMine4Site F = some (ph, hL, b, ivIdx, step))
    (hpre : ∀ j, j < lo → doneFns.contains j = true ∨
      match q.funcs[j]? with | some F => findStripMine4Site F = none | none => True) :
    stripMine4ProgramFuel (fuel + 1) doneFns q =
      let (q1, ch) := stripMine4LoopSiteChecked q lo ph hL b ivIdx step
      if ch then stripMine4ProgramFuel fuel (doneFns.insert lo) q1 else q := by
  conv => lhs; unfold stripMine4ProgramFuel
  dsimp only
  have hsplit : ∀ (g : Nat → Option (Nat × Label × Label × Label × Nat × Nat)),
      (∀ j, j < lo → g j = none) →
      (List.range q.funcs.size).findSome? g = g lo ∨
      ∃ x, g lo = none ∧ (List.range q.funcs.size).findSome? g = x := by
    intro g hg
    rw [list_findSome?_split_range q.funcs.size lo (Nat.le_of_lt hlt) g hg]
    have hrem : q.funcs.size - lo = (q.funcs.size - lo - 1) + 1 := by omega
    rw [hrem, List.range'_succ, List.findSome?_cons]
    cases hglo : g lo with
    | none => right; exact ⟨_, rfl, rfl⟩
    | some v => left; rfl
  split
  · rename_i hfind
    have hloNone := List.findSome?_eq_none_iff.mp hfind lo (List.mem_range.mpr hlt)
    simp [hd, hqlo, hfs] at hloNone
  · rename_i fi' ph' hL' b' ivIdx' step' hfind
    have hpreNone : ∀ j, j < lo →
        (if doneFns.contains j = true then none
         else match q.funcs[j]? with
         | some F => (findStripMine4Site F).map fun (ph, h, b, ivIdx, step) => (j, ph, h, b, ivIdx, step)
         | none => none) = none := by
      intro j hj
      rcases hpre j hj with hdj | hnf
      · simp [hdj]
      · cases hqj : q.funcs[j]? with
        | none => simp
        | some F0 => rw [hqj] at hnf; simp [hnf]
    have hloVal :
        (if doneFns.contains lo = true then none
         else match q.funcs[lo]? with
         | some F => (findStripMine4Site F).map fun (ph, h, b, ivIdx, step) => (lo, ph, h, b, ivIdx, step)
         | none => none) = some (lo, ph, hL, b, ivIdx, step) := by
      simp [hd, hqlo, hfs]
    have hfindEq : (List.range q.funcs.size).findSome? (fun fi =>
        if doneFns.contains fi = true then none
        else match q.funcs[fi]? with
        | some F => (findStripMine4Site F).map fun (ph, h, b, ivIdx, step) => (fi, ph, h, b, ivIdx, step)
        | none => none) = some (lo, ph, hL, b, ivIdx, step) := by
      rcases hsplit _ hpreNone with heq | ⟨_, hcontra, _⟩
      · exact heq.trans hloVal
      · rw [hloVal] at hcontra; cases hcontra
    have hpair : (fi', ph', hL', b', ivIdx', step') = (lo, ph, hL, b, ivIdx, step) :=
      Option.some.inj (hfind.symm.trans hfindEq)
    rcases Prod.mk.inj hpair with ⟨rfl, h1⟩
    rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
    rcases Prod.mk.inj h3 with ⟨rfl, h4⟩
    rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
    rfl

private theorem stripMine4Replay_eq (p : Program)
    (siteArr : Array (Option (Label × Label × Label × Nat × Nat)))
    (spec : Array (Option StripMineSpecEntry))
    (hsite : ∀ fi, fi < p.funcs.size →
      siteArr[fi]? = some (match p.funcs[fi]? with | some F => findStripMine4Site F | none => none))
    (hspec : ∀ (fi : FunId) (e : StripMineSpecEntry), spec[fi]? = some (some e) →
      ∃ F smSite, p.funcs[fi]? = some F ∧
        checkStripMine4Site F e.site.1 e.site.2.1 e.site.2.2.1 e.site.2.2.2.1 e.site.2.2.2.2 = some smSite ∧
        e.func = buildStripMine4Func F smSite ∧
        e.wfOk = ((e.func.checkShape p fi).toBool && (e.func.checkSsa fi).toBool) ∧
        findStripMine4Site F = some e.site) :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (lo : Nat) (q : Program) (qWf : Bool),
      lo ≤ q.funcs.size →
      ProgIfaceEq p q →
      (∀ j, lo ≤ j → q.funcs[j]? = p.funcs[j]?) →
      (∀ j, j < lo → doneFns.contains j = true ∨
        match q.funcs[j]? with | some F => findStripMine4Site F = none | none => True) →
      (qWf = true → q.wellFormed = true) →
      stripMine4Replay p siteArr spec fuel doneFns (List.range' lo (q.funcs.size - lo)) q qWf =
        stripMine4ProgramFuel fuel doneFns q := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _; unfold stripMine4Replay stripMine4ProgramFuel; rfl
  | succ fuel ihFuel =>
      intro doneFns lo q qWf hle hif htail hpre hwf
      have hinner : ∀ (rem : Nat) (lo : Nat) (doneFns : Src.NatSet) (q : Program) (qWf : Bool),
          q.funcs.size - lo = rem →
          lo ≤ q.funcs.size →
          ProgIfaceEq p q →
          (∀ j, lo ≤ j → q.funcs[j]? = p.funcs[j]?) →
          (∀ j, j < lo → doneFns.contains j = true ∨
            match q.funcs[j]? with | some F => findStripMine4Site F = none | none => True) →
          (qWf = true → q.wellFormed = true) →
          stripMine4Replay p siteArr spec (fuel + 1) doneFns (List.range' lo rem) q qWf =
            stripMine4ProgramFuel (fuel + 1) doneFns q := by
        intro rem
        induction rem with
        | zero =>
            intro lo doneFns q qWf hrem hle hif htail hpre hwf
            simp only [List.range'_zero, stripMine4Replay]
            exact (stripMine4ProgramFuel_of_findNone fuel doneFns q fun j hlt =>
              hpre j (by omega)).symm
        | succ rem ihRem =>
            intro lo doneFns q qWf hrem hle hif htail hpre hwf
            have hltq : lo < q.funcs.size := by omega
            have hltp : lo < p.funcs.size := hif.1.symm ▸ hltq
            rw [List.range'_succ]
            unfold stripMine4Replay
            cases hd : doneFns.contains lo with
            | true =>
                simp only [↓reduceIte]
                exact ihRem (lo + 1) doneFns q qWf (by omega) (by omega) hif
                  (fun j hj => htail j (by omega))
                  (fun j hj => by
                    by_cases hje : j = lo
                    · subst hje; exact .inl hd
                    · exact hpre j (by omega)) hwf
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hsa := hsite lo hltp
                have hqlo : q.funcs[lo]? = p.funcs[lo]? := htail lo (Nat.le_refl _)
                have hplo : p.funcs[lo]? = some p.funcs[lo] := Array.getElem?_eq_getElem hltp
                rw [hplo] at hsa hqlo
                dsimp only at hsa
                rw [hsa]
                cases hfs : findStripMine4Site p.funcs[lo] with
                | none =>
                    dsimp only
                    exact ihRem (lo + 1) doneFns q qWf (by omega) (by omega) hif
                      (fun j hj => htail j (by omega))
                      (fun j hj => by
                        by_cases hje : j = lo
                        · subst hje; right; rw [hqlo]; exact hfs
                        · exact hpre j (by omega)) hwf
                | some site =>
                    rcases site with ⟨ph, h, b, ivIdx, step⟩
                    dsimp only
                    rw [stripMine4ProgramFuel_of_findSome fuel doneFns q lo p.funcs[lo] ph h b ivIdx step
                      hltq hd hqlo hfs hpre]
                    cases hqwf : qWf with
                    | false => rfl
                    | true =>
                        dsimp only
                        cases hsp : spec[lo]? with
                        | none => rfl
                        | some o =>
                            cases o with
                            | none => rfl
                            | some e =>
                                obtain ⟨F0, smSite, hpF0, hchk, hfunc, hwfOk, hfsE⟩ := hspec lo e hsp
                                have hF0eq : F0 = p.funcs[lo] := Option.some.inj (hpF0.symm.trans hplo)
                                subst hF0eq
                                have hsiteEq : e.site = (ph, h, b, ivIdx, step) :=
                                  Option.some.inj (hfsE.symm.trans hfs)
                                rw [hsiteEq] at hchk
                                dsimp only at hchk
                                have hqwfTrue : q.wellFormed = true := hwf hqwf
                                have hstepEq : stripMine4LoopSiteChecked q lo ph h b ivIdx step =
                                    let q1 : Program := { q with funcs := q.funcs.set! lo e.func }
                                    if e.wfOk then (q1, true) else (q, false) := by
                                  unfold stripMine4LoopSiteChecked stripMine4LoopSite
                                  rw [hqlo]
                                  dsimp only
                                  rw [hchk]
                                  dsimp only
                                  rw [← hfunc, hqwfTrue]
                                  simp only [Bool.not_true, Bool.false_or]
                                  have hq1If := buildStripMine4Func_iface p.funcs[lo] smSite
                                  rw [← hfunc] at hq1If
                                  rw [wellFormed_set!_eq_checkFuncWf hqwfTrue lo hqlo hq1If]
                                  have hq1Pif : ProgIfaceEq p { q with funcs := q.funcs.set! lo e.func } :=
                                    progIfaceEq_set! hif lo hqlo hq1If
                                  have hq1get : ({ q with funcs := q.funcs.set! lo e.func } : Program).funcs[lo]? = some e.func := by
                                    simp [Array.set!_eq_setIfInBounds, hltq]
                                  have hwfEq : checkFuncWf { q with funcs := q.funcs.set! lo e.func } lo = e.wfOk := by
                                    unfold checkFuncWf
                                    rw [hq1get, hwfOk]
                                    dsimp only
                                    rw [func_checkShape_eq_of_iface hq1Pif lo e.func]
                                  rw [hwfEq]
                                rw [hstepEq]
                                dsimp only
                                cases hew : e.wfOk with
                                | false => rfl
                                | true =>
                                    simp only [↓reduceIte]
                                    have hq1If : FuncIfaceEq p.funcs[lo] e.func := by
                                      rw [hfunc]; exact buildStripMine4Func_iface p.funcs[lo] smSite
                                    have hq1Pif := progIfaceEq_set! hif lo hqlo hq1If
                                    have hq1get : ({ q with funcs := q.funcs.set! lo e.func } : Program).funcs[lo]? = some e.func := by
                                      simp [Array.set!_eq_setIfInBounds, hltq]
                                    have hq1Wf : ({ q with funcs := q.funcs.set! lo e.func } : Program).wellFormed = true := by
                                      rw [wellFormed_set!_eq_checkFuncWf hqwfTrue lo hqlo hq1If]
                                      unfold checkFuncWf
                                      rw [hq1get]
                                      dsimp only
                                      rw [func_checkShape_eq_of_iface hq1Pif lo e.func, ← hwfOk, hew]
                                    have hsz1 : ({ q with funcs := q.funcs.set! lo e.func } : Program).funcs.size - (lo + 1) = rem := by
                                      simp [Array.set!_eq_setIfInBounds]; omega
                                    rw [← hsz1]
                                    exact ihFuel (doneFns.insert lo) (lo + 1)
                                      { q with funcs := q.funcs.set! lo e.func } true
                                      (by simp [Array.set!_eq_setIfInBounds]; omega)
                                      hq1Pif
                                      (fun j hj => by
                                        have hne : lo ≠ j := by omega
                                        simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
                                          hne, ↓reduceIte]
                                        exact htail j (by omega))
                                      (fun j hj => by
                                        by_cases hje : j = lo
                                        · subst hje
                                          left
                                          unfold Src.NatSet.insert Src.NatMap.contains
                                          rw [natMap_get?_insert_eq]; rfl
                                        · have hset : (q.funcs.set! lo e.func)[j]? = q.funcs[j]? := by
                                            simp [Array.set!_eq_setIfInBounds, Ne.symm hje]
                                          rcases hpre j (by omega) with hd0 | hnf0
                                          · left
                                            exact natSetSubset_insert (natSetSubset_refl doneFns) lo j hd0
                                          · right; rw [hset]; exact hnf0)
                                      (fun _ => hq1Wf)
      exact hinner (q.funcs.size - lo) lo doneFns q qWf rfl hle hif htail hpre hwf

private theorem validStripMineSpec_foldl (p : Program)
    (ps : List (FunId × Option StripMineSpecEntry))
    (hp : ∀ x ∈ ps, ∀ e, x.2 = some e →
      ∃ F smSite, p.funcs[x.1]? = some F ∧
        checkStripMine4Site F e.site.1 e.site.2.1 e.site.2.2.1 e.site.2.2.2.1 e.site.2.2.2.2 = some smSite ∧
        e.func = buildStripMine4Func F smSite ∧
        e.wfOk = ((e.func.checkShape p x.1).toBool && (e.func.checkSsa x.1).toBool) ∧
        findStripMine4Site F = some e.site)
    (init : Array (Option StripMineSpecEntry))
    (hinit : ∀ (fi : FunId) (e : StripMineSpecEntry), init[fi]? = some (some e) →
      ∃ F smSite, p.funcs[fi]? = some F ∧
        checkStripMine4Site F e.site.1 e.site.2.1 e.site.2.2.1 e.site.2.2.2.1 e.site.2.2.2.2 = some smSite ∧
        e.func = buildStripMine4Func F smSite ∧
        e.wfOk = ((e.func.checkShape p fi).toBool && (e.func.checkSsa fi).toBool) ∧
        findStripMine4Site F = some e.site) :
    ∀ (fi : FunId) (e : StripMineSpecEntry), (ps.foldl (fun acc (fi, e?) =>
      match e? with | some e => acc.set! fi (some e) | none => acc) init)[fi]? = some (some e) →
      ∃ F smSite, p.funcs[fi]? = some F ∧
        checkStripMine4Site F e.site.1 e.site.2.1 e.site.2.2.1 e.site.2.2.2.1 e.site.2.2.2.2 = some smSite ∧
        e.func = buildStripMine4Func F smSite ∧
        e.wfOk = ((e.func.checkShape p fi).toBool && (e.func.checkSsa fi).toBool) ∧
        findStripMine4Site F = some e.site := by
  induction ps generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
      simp only [List.foldl_cons]
      have hrest := fun y hy => hp y (List.mem_cons_of_mem _ hy)
      cases hx : x.2 with
      | none => exact ih hrest init hinit
      | some e0 =>
          apply ih hrest _
          intro fi e hget
          dsimp only at hget
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hget
          by_cases heq : x.1 = fi
          · subst heq
            simp only [↓reduceIte] at hget
            split at hget
            · cases hget; exact hp x (List.mem_cons_self ..) e0 hx
            · cases hget
          · simp only [heq, ↓reduceIte] at hget
            exact hinit fi e hget

/-- **Exact equivalence of `stripMine4ProgramPar`**: parallel 4× strip-mining produces the
exact same `Lir.Program` as sequential `stripMine4Program`. -/
theorem stripMine4Program_par_eq (workers : Nat) (weight : Nat → Nat) (p : Program) :
    stripMine4ProgramPar workers weight p = stripMine4Program p := by
  unfold stripMine4ProgramPar stripMine4Program
  split
  · rfl
  · dsimp only
    have hsite0 : ∀ fi, fi < p.funcs.size →
        (parMapRangeWeighted workers weight p.funcs.size fun fi =>
          match p.funcs[fi]? with | some F => findStripMine4Site F | none => none)[fi]? =
        some (match p.funcs[fi]? with | some F => findStripMine4Site F | none => none) := by
      intro fi hlt
      rw [parMapRangeWeighted_eq]
      simp [hlt]
    generalize hsiteArrDef : (parMapRangeWeighted workers weight p.funcs.size fun fi =>
      match p.funcs[fi]? with | some F => findStripMine4Site F | none => none) = siteArr at hsite0 ⊢
    let fis := ((List.range p.funcs.size).filterMap fun fi =>
      match siteArr[fi]? with | some (some site) => some (fi, site) | _ => none).take stripMine4Fuel |>.toArray
    have hsite := hsite0
    cases hemp : fis.isEmpty with
    | true =>
      simp only [↓reduceIte]
      have hsf7 : stripMine4Fuel = 7 + 1 := rfl
      rw [hsf7]
      exact (stripMine4ProgramFuel_of_findNone 7 .leaf p fun fi hlt => by
        right
        cases hpf : p.funcs[fi]? with
        | none => trivial
        | some F =>
            cases hfs : findStripMine4Site F with
            | none => exact hfs
            | some site =>
                exfalso
                have hmemF : (fi, site) ∈ (List.range p.funcs.size).filterMap (fun fi =>
                    match siteArr[fi]? with | some (some s) => some (fi, s) | _ => none) := by
                  rw [List.mem_filterMap]
                  refine ⟨fi, List.mem_range.mpr hlt, ?_⟩
                  rw [hsite fi hlt, hpf]
                  dsimp only
                  rw [hfs]
                have hne : ((List.range p.funcs.size).filterMap (fun fi =>
                    match siteArr[fi]? with | some (some s) => some (fi, s) | _ => none)).length > 0 :=
                  List.length_pos_of_mem hmemF
                have hlen : fis.size > 0 := by
                  show (((List.range p.funcs.size).filterMap _).take stripMine4Fuel).length > 0
                  rw [List.length_take]
                  have hsf : stripMine4Fuel > 0 := by decide
                  omega
                have h0 : fis.size = 0 := by simpa [fis, Array.isEmpty] using hemp
                omega).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let computed := parMapRangeWeighted workers
          (fun k => match fis[k]? with | some (fi, _) => weight fi | none => 0)
          fis.size fun k =>
            match fis[k]? with
            | some (fi, site@(ph, h, b, ivIdx, step)) =>
                match p.funcs[fi]? with
                | some F =>
                    match checkStripMine4Site F ph h b ivIdx step with
                    | some smSite =>
                        let G := buildStripMine4Func F smSite
                        let wfOk := (G.checkShape p fi).toBool && (G.checkSsa fi).toBool
                        (fi, some ({ site, func := G, wfOk } : StripMineSpecEntry))
                    | none => (fi, none)
                | none => (fi, none)
            | none => (0, none)
      let spec := computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, e?) =>
        match e? with | some e => acc.set! fi (some e) | none => acc
      have hfisSite : ∀ (k : Nat) fi site, fis[k]? = some (fi, site) →
          ∀ F, p.funcs[fi]? = some F → findStripMine4Site F = some site := by
        intro k fi site hfk F hpf
        have hmem : (fi, site) ∈ fis.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfk)
        have hmemTake : (fi, site) ∈ ((List.range p.funcs.size).filterMap fun fi =>
            match siteArr[fi]? with | some (some s) => some (fi, s) | _ => none).take stripMine4Fuel := by
          simpa [fis] using hmem
        have hmemFilt := List.mem_of_mem_take hmemTake
        obtain ⟨fi', hfi', hmap⟩ := List.mem_filterMap.mp hmemFilt
        have hlt := List.mem_range.mp hfi'
        rw [hsite fi' hlt] at hmap
        cases hp' : p.funcs[fi']? with
        | none => simp [hp'] at hmap
        | some F' =>
            cases hfs' : findStripMine4Site F' with
            | none => simp [hp', hfs'] at hmap
            | some s' =>
                simp only [hp', hfs', Option.some.injEq, Prod.mk.injEq] at hmap
                rcases hmap with ⟨rfl, rfl⟩
                have hFeq : F = F' := Option.some.inj (hpf.symm.trans hp')
                rw [hFeq, hfs']
      have hspec : ∀ (fi : FunId) (e : StripMineSpecEntry), spec[fi]? = some (some e) →
          ∃ F smSite, p.funcs[fi]? = some F ∧
            checkStripMine4Site F e.site.1 e.site.2.1 e.site.2.2.1 e.site.2.2.2.1 e.site.2.2.2.2 = some smSite ∧
            e.func = buildStripMine4Func F smSite ∧
            e.wfOk = ((e.func.checkShape p fi).toBool && (e.func.checkSsa fi).toBool) ∧
            findStripMine4Site F = some e.site := by
        change ∀ (fi : FunId) (e : StripMineSpecEntry), (computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, e?) =>
            match e? with | some e => acc.set! fi (some e) | none => acc)[fi]? = some (some e) → _
        rw [← Array.foldl_toList]
        apply validStripMineSpec_foldl p computed.toList _ _ (fun _ _ h => by
          rw [Array.getElem?_replicate] at h; split at h <;> cases h)
        intro x hx e hxe
        have hx' : x ∈ ((List.range fis.size).toArray.map fun k =>
            match fis[k]? with
            | some (fi, site@(ph, h, b, ivIdx, step)) =>
                match p.funcs[fi]? with
                | some F =>
                    match checkStripMine4Site F ph h b ivIdx step with
                    | some smSite =>
                        let G := buildStripMine4Func F smSite
                        let wfOk := (G.checkShape p fi).toBool && (G.checkSsa fi).toBool
                        (fi, some ({ site, func := G, wfOk } : StripMineSpecEntry))
                    | none => (fi, none)
                | none => (fi, none)
            | none => (0, none)).toList := by
          simpa only [computed, parMapRangeWeighted_eq] using hx
        rw [Array.toList_map] at hx'
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx'
        cases hfk : fis[k]? with
        | none => simp [hfk] at hxe
        | some pair =>
            rcases pair with ⟨fi, ph, h, b, ivIdx, step⟩
            rw [hfk] at hxe
            dsimp only at hxe ⊢
            cases hpf : p.funcs[fi]? with
            | none => simp [hpf] at hxe
            | some F =>
                rw [hpf] at hxe
                dsimp only at hxe ⊢
                cases hchk : checkStripMine4Site F ph h b ivIdx step with
                | none => simp [hchk] at hxe
                | some smSite =>
                    rw [hchk] at hxe
                    dsimp only at hxe ⊢
                    cases hxe
                    exact ⟨F, smSite, hpf, hchk, rfl, rfl, hfisSite k fi _ hfk F hpf⟩
      have hrg : stripMine4Replay p siteArr spec stripMine4Fuel .leaf (List.range p.funcs.size) p
            (programWellFormedPar workers weight p) =
          stripMine4Replay p siteArr spec stripMine4Fuel .leaf (List.range' 0 (p.funcs.size - 0)) p
            (programWellFormedPar workers weight p) := by
        rw [List.range_eq_range', Nat.sub_zero]
      change stripMine4Replay p siteArr spec stripMine4Fuel .leaf (List.range p.funcs.size) p
        (programWellFormedPar workers weight p) = stripMine4ProgramFuel stripMine4Fuel .leaf p
      rw [hrg]
      exact stripMine4Replay_eq p siteArr spec hsite hspec stripMine4Fuel .leaf 0 p
        (programWellFormedPar workers weight p) (Nat.zero_le _) (progIfaceEq_refl p)
        (fun _ _ => rfl) (fun _ h => by omega)
        (fun h => by rwa [programWellFormedPar_eq] at h)

end IxCC.Lir.Opt
