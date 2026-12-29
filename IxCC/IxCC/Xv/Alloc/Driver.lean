import IxCC.Xv.Alloc.GraphColor
import IxCC.Xv.Alloc.LinearScan
import IxCC.Xv.Alloc.AllSlots
import IxCC.Xv.Validate.Check
import IxCC.Xv.Alloc.Par

/-!
# Allocation with its checks

`Alloc.run` allocates each function of an Xv program by Chaitin-Briggs /
Iterated Register Coalescing graph coloring (`GraphColor.run`), validates the
result, falls back to linear scan (`LinearScan.run`) if graph coloring declines
(e.g. exceeds its compile-time node/edge budget) or is rejected, and finally
falls back to all slots (the CakeML pattern of a checker-gated oracle with a
fallback): a failure or rejection of both primary allocators is recorded and the
function is allocated again with `allSlots`, which must itself validate or the
program is declined (a compile error, never wrong code). The Xl program returned
is `Validate.run`'s: exactly the code the validator accepted.
-/

namespace IxCC.Xv.Alloc

/-- What happened to one function. -/
inductive Outcome where
  /-- Linear scan's allocation was accepted. -/
  | scan
  /-- Linear scan failed (a message); all slots was accepted. -/
  | declined (msg : String)
  /-- Linear scan's allocation was rejected (an allocator bug); all slots was
  accepted. -/
  | rejected (err : Validate.Err)
  deriving Inhabited

structure Result where
  program : LProgram
  outs : List Output
  outcomes : List Outcome

/-- The all-slots fallback (`Alloc.allSlots_valid` is stated of it). -/
def allSlots (f : Func Lir.VReg) : Except String Output := AllSlots.run f

/-- Allocate and validate one function: graph coloring first, then linear scan
fallback, then all-slots fallback of last resort. -/
def allocFunc (env : Xl.Env) (fi : Nat) (f : Func Lir.VReg) (chaos : Chaos)
    (externs : Array X86.ExternBlob := #[]) :
    Except String (Output × Outcome) := do
  let fallback (why : Outcome) : Except String (Output × Outcome) := do
    let o ← match AllSlots.run f with
      | .ok o => pure o
      | .error e => throw s!"function {fi}: all slots failed: {e}"
    match Validate.func env fi f o externs with
    | .ok () => pure (o, why)
    | .error e => throw s!"function {fi}: all slots rejected: {e.text}"
  let tryLinearScan : Except String (Output × Outcome) := do
    match LinearScan.run env f chaos with
    | .error msg => fallback (.declined msg)
    | .ok o =>
        match Validate.func env fi f o externs with
        | .ok () => pure (o, .scan)
        | .error e => fallback (.rejected e)
  match GraphColor.run env f chaos with
  | .error _ => tryLinearScan
  | .ok o =>
      match Validate.func env fi f o externs with
      | .ok () => pure (o, .scan)
      | .error e =>
          -- Record IRC validation failure instead of silently swallowing it into `.scan`
          let (o', _) ← tryLinearScan
          pure (o', .rejected e)

/-- Allocate every function with linear scan + all-slots fallback (for A/B comparison). -/
def runLinearScan (env : Xl.Env) (p : VProgram) (chaos : Chaos := {}) : Except String Result := do
  let mut outs := #[]
  let mut outcomes := #[]
  for h : fi in [:p.funcs.size] do
    let f := p.funcs[fi]
    let (o, why) ← match LinearScan.run env f chaos with
      | .error msg =>
          let o ← match AllSlots.run f with
            | .ok o => pure o
            | .error e => throw s!"function {fi}: all slots failed: {e}"
          match Validate.func env fi f o p.externs with
          | .ok () => pure (o, Outcome.declined msg)
          | .error e => throw s!"function {fi}: all slots rejected: {e.text}"
      | .ok o =>
          match Validate.func env fi f o p.externs with
          | .ok () => pure (o, Outcome.scan)
          | .error e =>
              let o' ← match AllSlots.run f with
                | .ok o' => pure o'
                | .error e' => throw s!"function {fi}: all slots failed: {e'}"
              match Validate.func env fi f o' p.externs with
              | .ok () => pure (o', Outcome.rejected e)
              | .error e' => throw s!"function {fi}: all slots rejected: {e'.text}"
    outs := outs.push o
    outcomes := outcomes.push why
  let program ← Validate.run env p outs.toList
  return { program, outs := outs.toList, outcomes := outcomes.toList }

/-- Allocate every function of `p`. -/
def run (env : Xl.Env) (p : VProgram) (chaos : Chaos := {}) : Except String Result := do
  let mut outs := #[]
  let mut outcomes := #[]
  for h : fi in [:p.funcs.size] do
    let (o, why) ← allocFunc env fi p.funcs[fi] chaos p.externs
    outs := outs.push o
    outcomes := outcomes.push why
  let program ← Validate.run env p outs.toList
  return { program, outs := outs.toList, outcomes := outcomes.toList }

/-- `run` as the producer calls it: the same allocations, outcomes and
program, without validating every function a second time. `allocFunc`
accepts an allocation only after `Validate.func` accepts it at its index,
and `Validate.run` checks exactly those again before it applies them, so the
program is `applyProgram`'s; `tests-recheck --producer` compares the two.
`run` keeps the closing check, which `Backend.alloc_validated` reads. -/
def runProducer (env : Xl.Env) (p : VProgram) (chaos : Chaos := {}) : Except String Result := do
  let tasks : Array (Task (Except String (Output × Outcome))) :=
    p.funcs.mapIdx fun fi f => Task.spawn fun _ => allocFunc env fi f chaos p.externs
  let mut outs := Array.mkEmpty p.funcs.size
  let mut outcomes := Array.mkEmpty p.funcs.size
  for t in tasks do
    let (o, why) ← t.get
    outs := outs.push o
    outcomes := outcomes.push why
  let program ← applyProgram p outs.toList
  return { program, outs := outs.toList, outcomes := outcomes.toList }

/-- All slots for every function, validated. -/
def runAllSlots (env : Xl.Env) (p : VProgram) : Except String Result := do
  let mut outs := #[]
  for h : fi in [:p.funcs.size] do
    let f := p.funcs[fi]
    let o ← match AllSlots.run f with
      | .ok o => pure o
      | .error e => throw s!"function {fi}: all slots failed: {e}"
    outs := outs.push o
  let program ← Validate.run env p outs.toList
  return { program, outs := outs.toList, outcomes := outs.toList.map fun _ => .scan }

/-! ## Deterministic LPT-Weighted Parallel Allocation (`runProducerPar`, `runPar`) -/

/-- Allocate, validate, and apply one function in a single parallel worker unit.
Preserves exact first-error precedence by returning `apply`'s `Except` inside the
outer `Except`: `allocFunc` errors are checked across all functions `0 .. n-1`
before any `apply` error is inspected. -/
def allocAndApplyOne (env : Xl.Env) (p : VProgram) (chaos : Chaos) (fi : Nat) :
    Except String (Output × Outcome × Except String (Func Loc)) :=
  match p.funcs[fi]? with
  | none => .error "function index out of range"
  | some f =>
      match allocFunc env fi f chaos p.externs with
      | .error e => .error e
      | .ok (o, why) => .ok (o, why, apply f o)

/-- Sequentially unwrap precomputed `(Output, Outcome, Except String (Func Loc))`
results in function index order `0 .. n-1`. -/
def collectAllocTriples :
    List (Except String (Output × Outcome × Except String (Func Loc))) →
    List Output → List Outcome → List (Except String (Func Loc)) →
    Except String (List Output × List Outcome × List (Except String (Func Loc)))
  | [], os, whys, apps => .ok (os.reverse, whys.reverse, apps.reverse)
  | .error e :: _, _, _, _ => .error e
  | .ok (o, why, app) :: rest, os, whys, apps =>
      collectAllocTriples rest (o :: os) (why :: whys) (app :: apps)

/-- **Deterministic LPT-weighted parallel register allocation (`runProducerPar`)**:
runs `allocFunc` (including `Validate.func`) AND `Alloc.apply` in parallel across
`workers` threads weighted by `vfuncWeight` (largest/highest-pressure functions
scheduled first), then deterministically collects outputs and builds the exact
same `LProgram`, `outs`, and `outcomes` as `runProducer` and `run`. -/
def runProducerPar (workers : Nat) (env : Xl.Env) (p : VProgram) (chaos : Chaos := {}) :
    Except String Result :=
  let results :=
    parMapRangeWeighted workers (vfuncWeight p) p.funcs.size (allocAndApplyOne env p chaos)
  match collectAllocTriples results.toList [] [] [] with
  | .error e => .error e
  | .ok (outs, outcomes, applied) =>
      match collectAppliedAux applied 0 [] with
      | .error e => .error e
      | .ok funcs =>
          .ok { program := { funcs := ⟨funcs⟩, main := p.main, externs := p.externs }
                outs, outcomes }

/-- Deterministic LPT-weighted parallel `Alloc.run` (`runPar_eq_run`). -/
abbrev runPar (workers : Nat) (env : Xl.Env) (p : VProgram) (chaos : Chaos := {}) :
    Except String Result :=
  runProducerPar workers env p chaos

/-! ## Kernel-Proved Equivalence (`runProducerPar_eq_runProducer`, `runPar_eq_run`) -/

/-- Every allocation accepted by `allocFunc` was explicitly accepted by `Validate.func`. -/
theorem allocFunc_valid (env : Xl.Env) (fi : Nat) (f : Func Lir.VReg) (chaos : Chaos)
    (externs : Array X86.ExternBlob) {o : Output} {why : Outcome}
    (h : allocFunc env fi f chaos externs = .ok (o, why)) :
    Validate.func env fi f o externs = .ok () := by
  unfold allocFunc at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExceptOf.throw, throwThe] at h
  cases hG : GraphColor.run env f chaos with
  | error _ =>
      rw [hG] at h; dsimp only at h
      cases hL : LinearScan.run env f chaos with
      | error _ =>
          rw [hL] at h; dsimp only at h
          cases hA : AllSlots.run f with
          | error _ => rw [hA] at h; cases h
          | ok oa =>
              rw [hA] at h; dsimp only at h
              cases hV : Validate.func env fi f oa externs with
              | error _ => rw [hV] at h; cases h
              | ok u => cases u; rw [hV] at h; cases h; exact hV
      | ok ol =>
          rw [hL] at h; dsimp only at h
          cases hV : Validate.func env fi f ol externs with
          | ok u => cases u; rw [hV] at h; cases h; exact hV
          | error _ =>
              rw [hV] at h; dsimp only at h
              cases hA : AllSlots.run f with
              | error _ => rw [hA] at h; cases h
              | ok oa =>
                  rw [hA] at h; dsimp only at h
                  cases hVa : Validate.func env fi f oa externs with
                  | error _ => rw [hVa] at h; cases h
                  | ok u => cases u; rw [hVa] at h; cases h; exact hVa
  | ok og =>
      rw [hG] at h; dsimp only at h
      cases hV : Validate.func env fi f og externs with
      | ok u => cases u; rw [hV] at h; cases h; exact hV
      | error _ =>
          rw [hV] at h; dsimp only at h
          cases hL : LinearScan.run env f chaos with
          | error _ =>
              rw [hL] at h; dsimp only at h
              cases hA : AllSlots.run f with
              | error _ => rw [hA] at h; cases h
              | ok oa =>
                  rw [hA] at h; dsimp only at h
                  cases hVa : Validate.func env fi f oa externs with
                  | error _ => rw [hVa] at h; cases h
                  | ok u => cases u; rw [hVa] at h; cases h; exact hVa
          | ok ol =>
              rw [hL] at h; dsimp only at h
              cases hVl : Validate.func env fi f ol externs with
              | ok u => cases u; rw [hVl] at h; cases h; exact hVl
              | error _ =>
                  rw [hVl] at h; dsimp only at h
                  cases hA : AllSlots.run f with
                  | error _ => rw [hA] at h; cases h
                  | ok oa =>
                      rw [hA] at h; dsimp only at h
                      cases hVa : Validate.func env fi f oa externs with
                      | error _ => rw [hVa] at h; cases h
                      | ok u => cases u; rw [hVa] at h; cases h; exact hVa

private theorem validate_program_go_ok (env : Xl.Env) (p : VProgram) :
    ∀ (fs : List (Func Lir.VReg)) (os : List Output) (base : Nat),
      fs.length = os.length →
      (∀ (j : Nat) (hj1 : j < fs.length) (hj2 : j < os.length),
        Validate.func env (base + j) fs[j] os[j] p.externs = .ok ()) →
      Validate.program.go env p fs os base = .ok ()
  | [], [], _, _, _ => rfl
  | f :: fs, o :: os, base, hlen, hvalid => by
      have h0 : Validate.func env base f o p.externs = .ok () := by
        simpa using hvalid 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      unfold Validate.program.go
      simp only [bind, Except.bind, h0]
      apply validate_program_go_ok env p fs os (base + 1) (Nat.succ.inj hlen)
      intro j hj1 hj2
      have := hvalid (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
  | [], _ :: _, _, hlen, _ => by cases hlen
  | _ :: _, [], _, hlen, _ => by cases hlen

private def taskPushStep (t : Task (Except String (Output × Outcome)))
    (r : Array Output × Array Outcome) : Except String (ForInStep (Array Output × Array Outcome)) :=
  match t.get with
  | .error err => .error err
  | .ok v => .ok (ForInStep.yield (r.1.push v.1, r.2.push v.2))

private theorem forIn_tasks_collect (env : Xl.Env) (p : VProgram) (chaos : Chaos) :
    ∀ (k : Nat) (_hk : k ≤ p.funcs.size)
      (outs : Array Output) (outcomes : Array Outcome)
      (apps : List (Except String (Func Loc))),
      outs.size = k →
      outcomes.size = k →
      apps.length = k →
      (∀ i (_hi : i < k) (h1 : i < p.funcs.size) (h2 : i < outs.size),
        apps[k - 1 - i]? = some (apply p.funcs[i] outs[i])) →
      (∀ i (_hi : i < k) (h1 : i < p.funcs.size) (h2 : i < outs.size),
        Validate.func env i p.funcs[i] outs[i] p.externs = .ok ()) →
      match collectAllocTriples
              ((List.range' k (p.funcs.size - k)).map (allocAndApplyOne env p chaos))
              outs.toList.reverse outcomes.toList.reverse apps,
            (forIn (m := Except String)
              ((p.funcs.mapIdx fun fi f => Task.spawn fun _ => allocFunc env fi f chaos p.externs).toList.drop k)
              (outs, outcomes) taskPushStep) with
      | .error e₁, .error e₂ => e₁ = e₂
      | .ok (os₁, whys₁, apps₁), .ok (os₂, whys₂) =>
          os₁ = os₂.toList ∧ whys₁ = whys₂.toList ∧
          os₂.size = p.funcs.size ∧
          apps₁ = (List.range' 0 p.funcs.size).map (applyOneAt p os₂) ∧
          ∀ i (h1 : i < p.funcs.size) (h2 : i < os₂.size),
            Validate.func env i p.funcs[i] os₂[i] p.externs = .ok ()
      | _, _ => False := by
  intro k _hk
  induction hrem : p.funcs.size - k generalizing k with
  | zero =>
      intro outs outcomes apps hos hwhys happs happsEq hval
      have hk : k = p.funcs.size := by omega
      subst hk
      rw [List.drop_eq_nil_of_le (by simp)]
      rw [List.range'_zero, List.map_nil]
      dsimp only [collectAllocTriples]
      rw [List.forIn_nil]
      dsimp only [pure, Except.pure]
      rw [List.reverse_reverse, List.reverse_reverse]
      refine ⟨rfl, rfl, hos, ?_, fun i h1 h2 => hval i h1 h1 h2⟩
      apply List.ext_getElem
      · simp [happs]
      · intro i hi1 hi2
        have hi : i < p.funcs.size := by simpa using hi2
        have hiO : i < outs.size := by omega
        have hget := happsEq i hi hi hiO
        have hrev : apps.reverse[i]? = apps[apps.length - 1 - i]? := by
          rw [List.getElem?_reverse (by omega)]
        rw [happs] at hrev
        have hrev' : apps.reverse[i]? = some (apply p.funcs[i] outs[i]) := hrev.trans hget
        rw [List.getElem?_eq_getElem hi1] at hrev'
        simp only [Option.some.injEq] at hrev'
        simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul,
          applyOneAt, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hiO]
        exact hrev'
  | succ rem ih =>
      intro outs outcomes apps hos hwhys happs happsEq hval
      have hlt : k < p.funcs.size := by omega
      have hdrop :
          (p.funcs.mapIdx fun fi f => Task.spawn fun _ => allocFunc env fi f chaos p.externs).toList.drop k =
            (Task.spawn fun _ => allocFunc env k p.funcs[k] chaos p.externs) ::
            (p.funcs.mapIdx fun fi f => Task.spawn fun _ => allocFunc env fi f chaos p.externs).toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      rw [List.range'_succ, List.map_cons, hdrop, List.forIn_cons]
      have hone : allocAndApplyOne env p chaos k =
          match allocFunc env k p.funcs[k] chaos p.externs with
          | .error e => .error e
          | .ok (o, why) => .ok (o, why, apply p.funcs[k] o) := by
        unfold allocAndApplyOne
        rw [Array.getElem?_eq_getElem hlt]
      rw [hone]
      have hsp : (Task.spawn fun _ => allocFunc env k p.funcs[k] chaos p.externs).get =
          allocFunc env k p.funcs[k] chaos p.externs := rfl
      dsimp only [taskPushStep, bind, Except.bind, pure, Except.pure]
      rw [hsp]
      cases hall : allocFunc env k p.funcs[k] chaos p.externs with
      | error e =>
          simp [collectAllocTriples]
      | ok res =>
          obtain ⟨o, why⟩ := res
          have hvalk : Validate.func env k p.funcs[k] o p.externs = .ok () :=
            allocFunc_valid env k p.funcs[k] chaos p.externs hall
          simp only [collectAllocTriples]
          have hrev1 : (outs.push o).toList.reverse = o :: outs.toList.reverse := by simp
          have hrev2 : (outcomes.push why).toList.reverse = why :: outcomes.toList.reverse := by simp
          rw [← hrev1, ← hrev2]
          apply ih (k + 1) (by omega) (by omega) (outs.push o) (outcomes.push why) (apply p.funcs[k] o :: apps)
          · simp [hos]
          · simp [hwhys]
          · simp [happs]
          · intro i hi h1 h2
            by_cases hik : i = k
            · rcases hik with rfl
              have hidx : i + 1 - 1 - i = 0 := by omega
              rw [hidx, List.getElem?_cons_zero]
              have ho : (outs.push o)[i] = o := by
                simp [Array.getElem_push, hos]
              rw [ho]
            · have hilt : i < k := by omega
              have hiO : i < outs.size := by omega
              have hidx : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
              rw [hidx, List.getElem?_cons_succ]
              have ho : (outs.push o)[i] = outs[i] := by
                rw [Array.getElem_push_lt hiO]
              rw [ho]
              exact happsEq i hilt h1 hiO
          · intro i hi h1 h2
            by_cases hik : i = k
            · rcases hik with rfl
              have ho : (outs.push o)[i] = o := by
                simp [Array.getElem_push, hos]
              rw [ho]
              exact hvalk
            · have hilt : i < k := by omega
              have hiO : i < outs.size := by omega
              have ho : (outs.push o)[i] = outs[i] := by
                rw [Array.getElem_push_lt hiO]
              rw [ho]
              exact hval i hilt h1 hiO

private theorem forIn'_range'_eq_forIn_tasks (env : Xl.Env) (p : VProgram) (chaos : Chaos) :
    ∀ (rem k : Nat) (hk : k + rem = p.funcs.size)
      (outs : Array Output) (outcomes : Array Outcome),
      forIn' (m := Except String) (List.range' k rem 1) (outs, outcomes)
        (fun fi (h : fi ∈ List.range' k rem 1) (r : Array Output × Array Outcome) =>
          have hlt : fi < p.funcs.size := by
            have hm := List.mem_range'.mp h; omega
          match allocFunc env fi p.funcs[fi] chaos p.externs with
          | .error err => .error err
          | .ok v => .ok (ForInStep.yield (r.1.push v.1, r.2.push v.2))) =
      forIn (m := Except String)
        ((p.funcs.mapIdx fun fi f => Task.spawn fun _ => allocFunc env fi f chaos p.externs).toList.drop k)
        (outs, outcomes) taskPushStep := by
  intro rem
  induction rem with
  | zero =>
      intro k hk outs outcomes
      have heq : k = p.funcs.size := by omega
      subst heq
      rw [List.drop_eq_nil_of_le (by simp)]
      simp only [List.range'_zero, List.forIn'_nil, List.forIn_nil]
  | succ rem ih =>
      intro k hk outs outcomes
      have hlt : k < p.funcs.size := by omega
      have hdrop :
          (p.funcs.mapIdx fun fi f => Task.spawn fun _ => allocFunc env fi f chaos p.externs).toList.drop k =
            (Task.spawn fun _ => allocFunc env k p.funcs[k] chaos p.externs) ::
            (p.funcs.mapIdx fun fi f => Task.spawn fun _ => allocFunc env fi f chaos p.externs).toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      rw [hdrop]
      simp only [List.range'_succ, List.forIn'_cons, List.forIn_cons]
      have hsp : (Task.spawn fun _ => allocFunc env k p.funcs[k] chaos p.externs).get =
          allocFunc env k p.funcs[k] chaos p.externs := rfl
      dsimp only [taskPushStep, bind, Except.bind, pure, Except.pure]
      rw [hsp]
      cases hall : allocFunc env k p.funcs[k] chaos p.externs with
      | error e => rfl
      | ok res =>
          obtain ⟨o, why⟩ := res
          exact ih (k + 1) (by omega) (outs.push o) (outcomes.push why)

private theorem mkEmpty_eq_empty {α : Type} (n : Nat) : (Array.mkEmpty n : Array α) = #[] := by
  apply Array.ext'
  simp [Array.mkEmpty]

private theorem list_forIn_congr_body {m : Type → Type} [Monad m] {α β : Type}
    (xs : List α) (init : β) (f g : α → β → m (ForInStep β)) (h : ∀ a b, f a b = g a b) :
    forIn xs init f = forIn xs init g := by
  congr 1; funext a b; exact h a b

private theorem list_forIn'_congr_body {m : Type → Type} [Monad m] {α β : Type}
    (xs : List α) (init : β) (f g : (a : α) → a ∈ xs → β → m (ForInStep β))
    (h : ∀ a ha b, f a ha b = g a ha b) :
    forIn' xs init f = forIn' xs init g := by
  congr 1; funext a ha b; exact h a ha b

private theorem runProducer_eval (env : Xl.Env) (p : VProgram) (chaos : Chaos) :
    runProducer env p chaos =
      match forIn (m := Except String)
          (p.funcs.mapIdx fun fi f => Task.spawn fun _ => allocFunc env fi f chaos p.externs).toList
          (#[], #[]) taskPushStep with
      | .error err => .error err
      | .ok v =>
          match applyProgram p v.1.toList with
          | .error err => .error err
          | .ok program => .ok { program, outs := v.1.toList, outcomes := v.2.toList } := by
  unfold runProducer
  dsimp only [bind, pure, Except.pure]
  rw [← Array.forIn_toList, mkEmpty_eq_empty, mkEmpty_eq_empty]
  rw [list_forIn_congr_body _ _ _ taskPushStep (fun t r => by
    unfold taskPushStep
    dsimp only [Except.bind]
    cases t.get <;> rfl)]
  cases forIn (m := Except String)
      (p.funcs.mapIdx fun fi f => Task.spawn fun _ => allocFunc env fi f chaos p.externs).toList
      (#[], #[]) taskPushStep with
  | error e => rfl
  | ok v =>
      dsimp only [Except.bind]
      cases applyProgram p v.1.toList <;> rfl

private theorem run_eval (env : Xl.Env) (p : VProgram) (chaos : Chaos) :
    run env p chaos =
      match forIn (m := Except String)
          (p.funcs.mapIdx fun fi f => Task.spawn fun _ => allocFunc env fi f chaos p.externs).toList
          (#[], #[]) taskPushStep with
      | .error err => .error err
      | .ok v =>
          match Validate.run env p v.1.toList with
          | .error err => .error err
          | .ok program => .ok { program, outs := v.1.toList, outcomes := v.2.toList } := by
  have hrange := forIn'_range'_eq_forIn_tasks env p chaos p.funcs.size 0 (Nat.zero_add _) #[] #[]
  simp only [List.drop_zero] at hrange
  unfold run
  dsimp only [bind, pure, Except.pure]
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [list_forIn'_congr_body _ _ _
    (fun fi (h : fi ∈ List.range' 0 p.funcs.size 1) (r : Array Output × Array Outcome) =>
      have hlt : fi < p.funcs.size := by have hm := List.mem_range'.mp h; omega
      match allocFunc env fi p.funcs[fi] chaos p.externs with
      | .error err => .error err
      | .ok v => .ok (ForInStep.yield (r.1.push v.1, r.2.push v.2)))
    (fun fi h r => by
      have hlt : fi < p.funcs.size := by have hm := List.mem_range'.mp h; omega
      dsimp only [Except.bind]
      cases allocFunc env fi p.funcs[fi] chaos p.externs <;> rfl)]
  rw [hrange]
  cases forIn (m := Except String)
      (p.funcs.mapIdx fun fi f => Task.spawn fun _ => allocFunc env fi f chaos p.externs).toList
      (#[], #[]) taskPushStep with
  | error e => rfl
  | ok v =>
      dsimp only [Except.bind]
      cases Validate.run env p v.1.toList <;> rfl

/-- **Kernel-proved propositional equality (`runProducerPar_eq_runProducer`)**: for
every worker count `workers`, environment `env`, `VProgram` `p`, and `chaos`,
LPT-weighted parallel `runProducerPar` returns the exact same `Except String Result`
as `runProducer`. -/
theorem runProducerPar_eq_runProducer (workers : Nat) (env : Xl.Env) (p : VProgram)
    (chaos : Chaos := {}) :
    runProducerPar workers env p chaos = runProducer env p chaos := by
  unfold runProducerPar
  rw [parMapRangeWeighted_eq]
  dsimp only
  rw [Array.toList_map, List.toList_toArray, List.range_eq_range', runProducer_eval]
  have hloop := forIn_tasks_collect env p chaos 0 (Nat.zero_le _) #[] #[] [] rfl rfl rfl
    (fun _ hi _ _ => absurd hi (Nat.not_lt_zero _))
    (fun _ hi _ _ => absurd hi (Nat.not_lt_zero _))
  simp only [Nat.sub_zero, List.reverse_nil, List.drop_zero] at hloop
  cases hc1 : collectAllocTriples ((List.range' 0 p.funcs.size).map (allocAndApplyOne env p chaos)) [] [] [] with
  | error e1 =>
      cases hc2 : forIn (m := Except String)
          (p.funcs.mapIdx fun fi f => Task.spawn fun _ => allocFunc env fi f chaos p.externs).toList
          (#[], #[]) taskPushStep with
      | error e2 =>
          rw [hc1, hc2] at hloop
          exact congrArg Except.error hloop
      | ok r2 => rw [hc1, hc2] at hloop; exact False.elim hloop
  | ok r1 =>
      cases hc2 : forIn (m := Except String)
          (p.funcs.mapIdx fun fi f => Task.spawn fun _ => allocFunc env fi f chaos p.externs).toList
          (#[], #[]) taskPushStep with
      | error e2 => rw [hc1, hc2] at hloop; exact False.elim hloop
      | ok r2 =>
          rw [hc1, hc2] at hloop
          obtain ⟨os1, whys1, apps1⟩ := r1
          obtain ⟨os2, whys2⟩ := r2
          obtain ⟨hos, hwhys, hsz, happs, _⟩ := hloop
          subst hos; subst hwhys; subst happs
          have happ := applyProgram_go_eq_collectApplied p os2 hsz 0 (Nat.zero_le _) []
          simp only [Nat.sub_zero, List.drop_zero, List.reverse_nil, List.nil_append] at happ
          dsimp only
          rw [happ]
          unfold applyProgram
          dsimp only [bind, Except.bind, pure, Except.pure]
          cases applyProgram.go p.funcs.toList os2.toList 0 <;> rfl

/-- **Kernel-proved propositional equality (`runProducer_eq_run`)**: `runProducer`
returns the exact same `Except String Result` as `run`, because every allocation
returned by `allocFunc` was already accepted by `Validate.func`. -/
theorem runProducer_eq_run (env : Xl.Env) (p : VProgram) (chaos : Chaos := {}) :
    runProducer env p chaos = run env p chaos := by
  have hloop := forIn_tasks_collect env p chaos 0 (Nat.zero_le _) #[] #[] [] rfl rfl rfl
    (fun _ hi _ _ => absurd hi (Nat.not_lt_zero _))
    (fun _ hi _ _ => absurd hi (Nat.not_lt_zero _))
  simp only [Nat.sub_zero, List.reverse_nil, List.drop_zero] at hloop
  rw [runProducer_eval, run_eval]
  cases hc2 : forIn (m := Except String)
      (p.funcs.mapIdx fun fi f => Task.spawn fun _ => allocFunc env fi f chaos p.externs).toList
      (#[], #[]) taskPushStep with
  | error e => rfl
  | ok r2 =>
      obtain ⟨os2, whys2⟩ := r2
      cases hc1 : collectAllocTriples ((List.range' 0 p.funcs.size).map (allocAndApplyOne env p chaos)) [] [] [] with
      | error e1 => rw [hc1, hc2] at hloop; exact False.elim hloop
      | ok r1 =>
          rw [hc1, hc2] at hloop
          obtain ⟨_, _, hsz, _, hval⟩ := hloop
          have hprog : Validate.program env p os2.toList = .ok () := by
            unfold Validate.program
            apply validate_program_go_ok env p p.funcs.toList os2.toList 0 (by simp [hsz])
            intro j hj1 hj2
            have hj : j < p.funcs.size := by simpa using hj1
            have hj' : j < os2.size := by simpa using hj2
            simpa using hval j hj hj'
          have hvrun : Validate.run env p os2.toList = applyProgram p os2.toList := by
            unfold Validate.run
            simp [hprog]
          dsimp only
          rw [hvrun]

/-- **Kernel-proved propositional equality (`runProducerPar_eq_run`)**: LPT-weighted
parallel `runProducerPar` returns the exact same `Except String Result` as `run`. -/
theorem runProducerPar_eq_run (workers : Nat) (env : Xl.Env) (p : VProgram)
    (chaos : Chaos := {}) :
    runProducerPar workers env p chaos = run env p chaos :=
  (runProducerPar_eq_runProducer workers env p chaos).trans (runProducer_eq_run env p chaos)

/-- **Kernel-proved propositional equality (`runPar_eq_run`)**: `runPar` returns
the exact same `Except String Result` as `run`. -/
theorem runPar_eq_run (workers : Nat) (env : Xl.Env) (p : VProgram) (chaos : Chaos := {}) :
    runPar workers env p chaos = run env p chaos :=
  runProducerPar_eq_run workers env p chaos

end IxCC.Xv.Alloc
