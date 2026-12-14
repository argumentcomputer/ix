import IxCC.Lir.Gc
import IxCC.Lir.Proof.Run
import IxCC.Sem.Forward

/-!
# Soundness of Certified Physical LIR Dead-Function Compaction (`IxCC.Lir.Proof.Gc`)

Proves that `Lir.Gc.compact roots P` preserves the exact clocked small-step
semantics of `P` with zero clock overhead (`Sem.Sim Eq id`):

- **`reachable_spec`**: kernel-reducible BFS over `P`'s call graph with fuel
  `P.funcs.size + 1` includes `P.main` and every in-bounds root in `roots`,
  stays in bounds, and is closed under all `.call` and `.tail` edges.
- **`buildRemap_spec`**: the single-pass compaction table establishes an exact
  order-preserving bijection between retained old `FunId`s and dense indices
  `0 .. kept.size - 1`.
- **`compact_sim`**: `Sem.Sim Eq id` between `Lir.eval P` and
  `Lir.eval (Lir.Gc.compact roots P).1` (plus `compact_sim_root` for any
  exported root `r ∈ roots`, `compact_funcs_le`, and `compact_preserves_exports`).
- **`eval_stubUnreachable`**: `Lir.Gc.stubUnreachable roots P` evaluates exactly like `P`
  (equal `Lir.eval` at every clock) from every reached entry. The invariant is that every frame
  runs a reached function, so no stub is ever stepped.
-/

set_option autoImplicit false

namespace IxCC.Lir.Gc

open IxCC.Lir

/-! ## `NatSet` cardinality bound -/

private theorem treeSet_size_le_of_lt :
    ∀ (N : Nat) (s : NatSet), (∀ x, s.contains x = true → x < N) → s.size ≤ N
  | 0, s, hlt => by
      cases hl : s.toList with
      | nil =>
          have hs := Std.TreeSet.length_toList (t := s)
          rw [hl] at hs
          simp only [List.length_nil] at hs
          omega
      | cons x xs =>
          have hmem : x ∈ s.toList := by rw [hl]; exact List.mem_cons_self
          have hcont : s.contains x = true := Std.TreeSet.mem_iff_contains.1 (Std.TreeSet.mem_toList.1 hmem)
          have := hlt x hcont
          omega
  | N + 1, s, hlt => by
      have hsub : ∀ x, (s.erase N).contains x = true → x < N := by
        intro x hx
        simp only [Std.TreeSet.contains_erase, Bool.and_eq_true, bne_iff_ne] at hx
        have hlt' := hlt x hx.2
        have hne : x ≠ N := by
          intro heq
          subst heq
          simp at hx
        omega
      have ih := treeSet_size_le_of_lt N (s.erase N) hsub
      have hsz := Std.TreeSet.size_erase (t := s) (k := N)
      split at hsz <;> omega

/-! ## BFS completeness and call-graph closure -/

private theorem bfsStep_fold_inv (P : Program) :
    ∀ (frontier : List FunId) (seen : NatSet) (acc : List FunId),
      (∀ f, seen.contains f = true → f < P.funcs.size) →
      (∀ f ∈ acc, seen.contains f = true) →
      let r := frontier.foldl (init := (seen, acc)) fun (s, acc) f =>
        if f < P.funcs.size && !s.contains f then (s.insert f, f :: acc) else (s, acc)
      (∀ f, seen.contains f = true → r.1.contains f = true) ∧
      (∀ f, r.1.contains f = true → f < P.funcs.size) ∧
      (∀ f ∈ frontier, f < P.funcs.size → r.1.contains f = true) ∧
      (∀ f, r.1.contains f = true → seen.contains f = true ∨ f ∈ r.2) ∧
      (∀ f ∈ acc, f ∈ r.2) ∧
      seen.size ≤ r.1.size ∧
      ((∀ f ∈ frontier, f < P.funcs.size → seen.contains f = true) ∨ seen.size < r.1.size)
  | [], seen, acc, hlt, _ => by
      dsimp only
      refine ⟨fun _ h => h, hlt, (fun _ h _ => by cases h), fun _ h => .inl h, fun _ h => h, Nat.le_refl _,
        .inl (fun _ h _ => by cases h)⟩
  | x :: xs, seen, acc, hlt, hacc => by
      simp only [List.foldl_cons]
      by_cases hx : x < P.funcs.size ∧ seen.contains x = false
      · have hcond : (x < P.funcs.size && !seen.contains x) = true := by
          simp [hx.1, hx.2]
        simp only [hcond, ↓reduceIte]
        have hlt' : ∀ f, (seen.insert x).contains f = true → f < P.funcs.size := by
          intro f hf
          rw [Std.TreeSet.contains_insert] at hf
          simp only [Bool.or_eq_true, beq_iff_eq, Nat.compare_eq_eq] at hf
          rcases hf with rfl | hf
          · exact hx.1
          · exact hlt f hf
        have hacc' : ∀ f ∈ x :: acc, (seen.insert x).contains f = true := by
          intro f hf
          rw [Std.TreeSet.contains_insert]
          simp only [Bool.or_eq_true, beq_iff_eq, Nat.compare_eq_eq]
          rcases List.mem_cons.1 hf with rfl | hf
          · exact .inl rfl
          · exact .inr (hacc f hf)
        have hsz : (seen.insert x).size = seen.size + 1 := by
          have := Std.TreeSet.size_insert (t := seen) (k := x)
          rw [hx.2] at this
          simpa using this
        obtain ⟨hmono, hltR, hfrontR, hnewR, haccR, hleR, _⟩ :=
          bfsStep_fold_inv P xs (seen.insert x) (x :: acc) hlt' hacc'
        refine ⟨?_, hltR, ?_, ?_, ?_,
          Nat.le_trans (Nat.le_of_lt (by omega)) hleR,
          .inr (Nat.lt_of_lt_of_le (by omega) hleR)⟩
        · intro f hf
          exact hmono f (by rw [Std.TreeSet.contains_insert]; simp [hf])
        · intro f hf hflt
          rcases List.mem_cons.1 hf with rfl | hf
          · exact hmono f (by rw [Std.TreeSet.contains_insert]; simp)
          · exact hfrontR f hf hflt
        · intro f hf
          rcases hnewR f hf with hins | hmem
          · rw [Std.TreeSet.contains_insert] at hins
            simp only [Bool.or_eq_true, beq_iff_eq, Nat.compare_eq_eq] at hins
            rcases hins with rfl | hseen
            · exact .inr (haccR x List.mem_cons_self)
            · exact .inl hseen
          · exact .inr hmem
        · intro f hf
          exact haccR f (List.mem_cons_of_mem _ hf)
      · have hcond : (x < P.funcs.size && !seen.contains x) = false := by
          by_cases h1 : x < P.funcs.size
          · have h2 : seen.contains x = true := by
              cases hc : seen.contains x
              · exact absurd ⟨h1, hc⟩ hx
              · rfl
            simp [h1, h2]
          · simp [h1]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hmono, hltR, hfrontR, hnewR, haccR, hleR, hprog⟩ :=
          bfsStep_fold_inv P xs seen acc hlt hacc
        have hxIn : x < P.funcs.size → seen.contains x = true := by
          intro h1
          cases hc : seen.contains x
          · exact absurd ⟨h1, hc⟩ hx
          · rfl
        refine ⟨hmono, hltR, ?_, hnewR, haccR, hleR, ?_⟩
        · intro f hf hflt
          rcases List.mem_cons.1 hf with rfl | hf
          · exact hmono f (hxIn hflt)
          · exact hfrontR f hf hflt
        · rcases hprog with hall | hgt
          · left
            intro f hf hflt
            rcases List.mem_cons.1 hf with rfl | hf
            · exact hxIn hflt
            · exact hall f hf hflt
          · exact .inr hgt

private theorem bfs_inv (P : Program) :
    ∀ (fuel : Nat) (seen : NatSet) (frontier : List FunId),
      (∀ f, seen.contains f = true → f < P.funcs.size) →
      (∀ f, seen.contains f = true → ∀ c ∈ calleesOf P f, c < P.funcs.size → seen.contains c = true ∨ c ∈ frontier) →
      P.funcs.size + 1 ≤ seen.size + fuel →
      let res := bfs P fuel seen frontier
      (∀ f, seen.contains f = true → res.contains f = true) ∧
      (∀ f ∈ frontier, f < P.funcs.size → res.contains f = true) ∧
      (∀ f, res.contains f = true → f < P.funcs.size) ∧
      (∀ f, res.contains f = true → ∀ c ∈ calleesOf P f, c < P.funcs.size → res.contains c = true)
  | 0, seen, _, hlt, _, hfuel => by
      have hle := treeSet_size_le_of_lt P.funcs.size seen hlt
      omega
  | fuel + 1, seen, [], hlt, hcl, _ => by
      unfold bfs
      refine ⟨fun _ h => h, (fun _ h _ => by cases h), hlt, ?_⟩
      intro f hf c hc hclt
      rcases hcl f hf c hc hclt with h | h
      · exact h
      · cases h
  | fuel + 1, seen, x :: xs, hlt, hcl, hfuel => by
      unfold bfs bfsStep
      dsimp only
      obtain ⟨hmono, hlt', hfront', hnew', _, hleSz, hprog⟩ :=
        bfsStep_fold_inv P (x :: xs) seen [] hlt (fun _ h => by cases h)
      let r := (x :: xs).foldl (init := (seen, ([] : List FunId))) fun (s, acc) f =>
        if f < P.funcs.size && !s.contains f then (s.insert f, f :: acc) else (s, acc)
      have hcl' : ∀ f, r.1.contains f = true → ∀ c ∈ calleesOf P f, c < P.funcs.size →
          r.1.contains c = true ∨ c ∈ r.2.reverse.flatMap (calleesOf P) := by
        intro f hf c hc hclt
        rcases hnew' f hf with hseen | hfresh
        · rcases hcl f hseen c hc hclt with hcseen | hcfront
          · exact .inl (hmono c hcseen)
          · exact .inl (hfront' c hcfront hclt)
        · right
          rw [List.mem_flatMap]
          exact ⟨f, List.mem_reverse.2 hfresh, hc⟩
      rcases hprog with hall | hgt
      · have hr2 : r.2 = [] := by
          have hfoldNil : ∀ (l : List FunId) (s : NatSet),
              (∀ f ∈ l, f < P.funcs.size → s.contains f = true) →
              l.foldl (init := (s, ([] : List FunId))) (fun (s, acc) f =>
                if f < P.funcs.size && !s.contains f then (s.insert f, f :: acc) else (s, acc)) = (s, []) := by
            intro l
            induction l with
            | nil => intro s _; rfl
            | cons a as ih =>
                intro s hl
                simp only [List.foldl_cons]
                have hcond : (a < P.funcs.size && !s.contains a) = false := by
                  by_cases h1 : a < P.funcs.size
                  · simp [h1, hl a List.mem_cons_self h1]
                  · simp [h1]
                simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                exact ih s (fun f hf => hl f (List.mem_cons_of_mem _ hf))
          exact congrArg Prod.snd (hfoldNil (x :: xs) seen hall)
        change (let res := bfs P fuel r.1 (r.2.reverse.flatMap (calleesOf P)); _)
        rw [hr2]
        simp only [List.reverse_nil, List.flatMap_nil]
        have hbfsNil : bfs P fuel r.1 [] = r.1 := by cases fuel <;> rfl
        rw [hbfsNil]
        refine ⟨hmono, hfront', hlt', ?_⟩
        intro f hf c hc hclt
        rcases hcl' f hf c hc hclt with h | h
        · exact h
        · rw [hr2] at h; simp at h
      · have hgt' : seen.size < r.1.size := hgt
        have hfuel' : P.funcs.size + 1 ≤ r.1.size + fuel := by omega
        obtain ⟨hmono2, _, hlt2, hcl2⟩ := bfs_inv P fuel r.1 (r.2.reverse.flatMap (calleesOf P)) hlt' hcl' hfuel'
        exact ⟨fun f hf => hmono2 f (hmono f hf), fun f hf hflt => hmono2 f (hfront' f hf hflt), hlt2, hcl2⟩

/-- **BFS reachability specification**: `reachable roots P` contains `P.main` and
every in-bounds root, contains only in-bounds `FunId`s, and is closed under all
`.call` and `.tail` edges of `P`. -/
theorem reachable_spec (roots : List FunId) (P : Program) :
    let seen := reachable roots P
    (P.main < P.funcs.size → seen.contains P.main = true) ∧
    (∀ r ∈ roots, r < P.funcs.size → seen.contains r = true) ∧
    (∀ f, seen.contains f = true → f < P.funcs.size) ∧
    (∀ f, seen.contains f = true → ∀ c ∈ calleesOf P f, c < P.funcs.size → seen.contains c = true) := by
  have ⟨_, hfront, hlt, hcl⟩ := bfs_inv P (P.funcs.size + 1) {} (P.main :: roots)
    (fun _ h => by simp at h)
    (fun _ h => by simp at h)
    (by simp)
  refine ⟨fun hm => hfront P.main List.mem_cons_self hm,
    fun r hr hlt' => hfront r (List.mem_cons_of_mem _ hr) hlt', hlt, hcl⟩

/-! ## Single-pass compaction table invariants -/

private theorem buildRemap_range_inv (seen : NatSet) :
    ∀ n : Nat,
      let r := buildRemap n seen
      r.1.size ≤ n ∧
      r.2.size = n ∧
      (∀ i < n,
        (seen.contains i = true → ∃ j < r.1.size, r.2[i]? = some (some j) ∧ r.1[j]? = some i) ∧
        (seen.contains i = false → r.2[i]? = some none)) ∧
      (∀ i j, r.2[i]? = some (some j) → i < n ∧ seen.contains i = true ∧ j < r.1.size ∧ r.1[j]? = some i)
  | 0 => by
      simp [buildRemap]
  | n + 1 => by
      have hstep : buildRemap (n + 1) seen =
          let (kept, map) := buildRemap n seen
          if seen.contains n then (kept.push n, map.push (some kept.size)) else (kept, map.push none) := by
        simp [buildRemap, List.range_succ, List.foldl_append]
      rw [hstep]
      obtain ⟨hkle, hmsz, hfwd, hbwd⟩ := buildRemap_range_inv seen n
      dsimp only
      by_cases hsn : seen.contains n = true
      · simp only [hsn, ↓reduceIte]
        refine ⟨by simp [Array.size_push]; omega, by simp [Array.size_push, hmsz], ?_, ?_⟩
        · intro i hi
          by_cases hin : i = n
          · subst hin
            refine ⟨fun _ => ⟨(buildRemap i seen).1.size, by simp [Array.size_push], ?_, ?_⟩,
              (fun hf => by rw [hsn] at hf; cases hf)⟩
            · have hpush : ((buildRemap i seen).2.push (some (buildRemap i seen).1.size))[(buildRemap i seen).2.size]? =
                  some (some (buildRemap i seen).1.size) := Array.getElem?_push_size
              rwa [hmsz] at hpush
            · exact Array.getElem?_push_size
          · have hilt : i < n := by omega
            obtain ⟨ht, hf⟩ := hfwd i hilt
            refine ⟨fun hsi => ?_, fun hsi => ?_⟩
            · obtain ⟨j, hj, hmj, hkj⟩ := ht hsi
              exact ⟨j, by simp [Array.size_push]; omega,
                by rw [Array.getElem?_push_lt (by omega), ← Array.getElem?_eq_getElem (by omega)]; exact hmj,
                by rw [Array.getElem?_push_lt hj, ← Array.getElem?_eq_getElem hj]; exact hkj⟩
            · rw [Array.getElem?_push_lt (by omega), ← Array.getElem?_eq_getElem (by omega)]
              exact hf hsi
        · intro i j hmj
          by_cases hilt : i < (buildRemap n seen).2.size
          · rw [Array.getElem?_push_lt hilt, ← Array.getElem?_eq_getElem hilt] at hmj
            obtain ⟨hin, hsi, hj, hkj⟩ := hbwd i j hmj
            exact ⟨by omega, hsi, by simp [Array.size_push]; omega,
              by rw [Array.getElem?_push_lt hj, ← Array.getElem?_eq_getElem hj]; exact hkj⟩
          · by_cases heq : i = (buildRemap n seen).2.size
            · rw [heq, Array.getElem?_push_size] at hmj
              simp only [Option.some.injEq] at hmj
              subst hmj
              rw [heq, hmsz]
              exact ⟨by omega, hsn, by simp [Array.size_push], Array.getElem?_push_size⟩
            · rw [Array.getElem?_eq_none (by simp [Array.size_push]; omega)] at hmj
              cases hmj
      · have hsnf : seen.contains n = false := by
          cases hc : seen.contains n
          · rfl
          · exact absurd hc hsn
        simp only [hsnf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by omega, by simp [Array.size_push, hmsz], ?_, ?_⟩
        · intro i hi
          by_cases hin : i = n
          · subst hin
            refine ⟨(fun ht => by rw [hsnf] at ht; cases ht), fun _ => ?_⟩
            have hpush : ((buildRemap i seen).2.push none)[(buildRemap i seen).2.size]? = some none :=
              Array.getElem?_push_size
            rwa [hmsz] at hpush
          · have hilt : i < n := by omega
            obtain ⟨ht, hf⟩ := hfwd i hilt
            refine ⟨fun hsi => ?_, fun hsi => ?_⟩
            · obtain ⟨j, hj, hmj, hkj⟩ := ht hsi
              exact ⟨j, hj,
                by rw [Array.getElem?_push_lt (by omega), ← Array.getElem?_eq_getElem (by omega)]; exact hmj, hkj⟩
            · rw [Array.getElem?_push_lt (by omega), ← Array.getElem?_eq_getElem (by omega)]
              exact hf hsi
        · intro i j hmj
          by_cases hilt : i < (buildRemap n seen).2.size
          · rw [Array.getElem?_push_lt hilt, ← Array.getElem?_eq_getElem hilt] at hmj
            obtain ⟨hin, hsi, hj, hkj⟩ := hbwd i j hmj
            exact ⟨by omega, hsi, hj, hkj⟩
          · by_cases heq : i = (buildRemap n seen).2.size
            · rw [heq, Array.getElem?_push_size] at hmj
              cases hmj
            · rw [Array.getElem?_eq_none (by simp [Array.size_push]; omega)] at hmj
              cases hmj

/-! ## Program compaction facts -/

/-- Compaction never increases the number of functions. -/
theorem compact_funcs_le (roots : List FunId) (P : Program) :
    (compact roots P).1.funcs.size ≤ P.funcs.size := by
  unfold compact
  dsimp only
  rw [Array.size_map]
  exact (buildRemap_range_inv (reachable roots P) P.funcs.size).1

/-- Every retained function in `(compact roots P).1` is the exact `remapFunc` image
of its original function in `P`, preserving `.name`, `.params`, `.results`, and `.conv`. -/
theorem compact_func_at {roots : List FunId} {P : Program} {oldId newId : FunId}
    (hmap : (compact roots P).2[oldId]? = some (some newId)) :
    (reachable roots P).contains oldId = true ∧
    oldId < P.funcs.size ∧
    ∃ F, P.funcs[oldId]? = some F ∧
      (compact roots P).1.funcs[newId]? =
        some (remapFunc (buildRemap P.funcs.size (reachable roots P)).2
          (buildRemap P.funcs.size (reachable roots P)).1.size F) := by
  have hspec := buildRemap_range_inv (reachable roots P) P.funcs.size
  dsimp only [compact] at hmap ⊢
  obtain ⟨hilt, hseen, hjlt, hkj⟩ := hspec.2.2.2 oldId newId hmap
  refine ⟨hseen, hilt, P.funcs[oldId], Array.getElem?_eq_getElem hilt, ?_⟩
  rw [Array.getElem?_map, hkj]
  simp [Array.getElem?_eq_getElem hilt]

/-- Every in-bounds root `r ∈ roots` is retained by `compact roots P`, preserving its
calling convention and name. -/
theorem compact_preserves_root {roots : List FunId} {P : Program} {r : FunId} {F : Func}
    (hr : r ∈ roots) (hF : P.funcs[r]? = some F) :
    ∃ r' F', (compact roots P).2[r]? = some (some r') ∧
      (compact roots P).1.funcs[r']? = some F' ∧
      F'.conv = F.conv ∧ F'.name = F.name ∧ F'.params = F.params ∧ F'.results = F.results := by
  have hlt : r < P.funcs.size := by
    cases h : P.funcs[r]? with
    | none => rw [h] at hF; cases hF
    | some _ => exact (Array.getElem?_eq_some_iff.1 hF).1
  have hseen := (reachable_spec roots P).2.1 r hr hlt
  have hspec := buildRemap_range_inv (reachable roots P) P.funcs.size
  obtain ⟨r', _, hmr, _⟩ := (hspec.2.2.1 r hlt).1 hseen
  have ⟨_, _, F₀, hF₀, hQ⟩ := compact_func_at (roots := roots) (P := P) hmr
  rw [hF] at hF₀
  cases hF₀
  exact ⟨r', _, hmr, hQ, rfl, rfl, rfl, rfl⟩

/-! ## Lock-step forward simulation (`Sem.Sim Eq id`) -/

/-- Frame correspondence: identical label, position, environment, and caller
destinations, with function ID remapped through `map`. -/
def FrameRel (map : Array (Option FunId)) (fr₁ fr₂ : Frame) : Prop :=
  ∃ j, map[fr₁.fn]? = some (some j) ∧ fr₂ = { fr₁ with fn := j }

/-- Pointwise frame correspondence on call stacks. -/
inductive StackRel (map : Array (Option FunId)) : List Frame → List Frame → Prop
  | nil : StackRel map [] []
  | cons {fr₁ fr₂ rest₁ rest₂} :
      FrameRel map fr₁ fr₂ → StackRel map rest₁ rest₂ → StackRel map (fr₁ :: rest₁) (fr₂ :: rest₂)

/-- State correspondence: identical memory and context, pointwise `StackRel` stacks. -/
def StateRel (map : Array (Option FunId)) (s₁ s₂ : State) : Prop :=
  s₂.mem = s₁.mem ∧ s₂.ctx = s₁.ctx ∧ StackRel map s₁.stack s₂.stack

private theorem callee_of_stmt_call {F : Func} {B : Block} {l pos : Nat} {rs : List VReg} {g : FunId} {as : List Arg}
    (hB : F.blocks[l]? = some B) (hpos : pos < B.body.size) (hs : B.body[pos] = .call rs g as) :
    g ∈ Func.callees F := by
  simp only [Func.callees, List.mem_flatMap]
  refine ⟨B, ?_, ?_⟩
  · have hlt := (Array.getElem?_eq_some_iff.1 hB).1
    have hEq := (Array.getElem?_eq_some_iff.1 hB).2
    rw [← hEq]
    exact Array.getElem_mem_toList hlt
  · simp only [Block.callees, List.mem_append, List.mem_flatMap]
    left
    refine ⟨B.body[pos], Array.getElem_mem_toList hpos, ?_⟩
    rw [hs]
    exact List.mem_cons_self

private theorem callee_of_term_tail {F : Func} {B : Block} {l : Nat} {g : FunId} {as : List Arg}
    (hB : F.blocks[l]? = some B) (ht : B.term = .tail g as) :
    g ∈ Func.callees F := by
  simp only [Func.callees, List.mem_flatMap]
  refine ⟨B, ?_, ?_⟩
  · have hlt := (Array.getElem?_eq_some_iff.1 hB).1
    have hEq := (Array.getElem?_eq_some_iff.1 hB).2
    rw [← hEq]
    exact Array.getElem_mem_toList hlt
  · simp only [Block.callees, List.mem_append]
    right
    rw [ht]
    exact List.mem_cons_self

private theorem enter_sim {roots : List FunId} {P : Program} {g : FunId} {vs : List Word} {callee : Frame}
    (hseen : (reachable roots P).contains g = true)
    (he : enter P g vs = some callee) :
    ∃ g' callee', (compact roots P).2[g]? = some (some g') ∧
      enter (compact roots P).1 g' vs = some callee' ∧
      FrameRel (compact roots P).2 callee callee' := by
  unfold enter at he
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
  obtain ⟨G, hG, ρ, hρ, rfl⟩ := he
  have hglt : g < P.funcs.size := (Array.getElem?_eq_some_iff.1 hG).1
  have hspec := buildRemap_range_inv (reachable roots P) P.funcs.size
  obtain ⟨g', _, hmg, _⟩ := (hspec.2.2.1 g hglt).1 hseen
  have ⟨_, _, G₀, hG₀, hQG⟩ := compact_func_at (roots := roots) (P := P) hmg
  rw [hG] at hG₀
  cases hG₀
  refine ⟨g', { fn := g', label := 0, pos := 0, env := ρ }, hmg, ?_, g', hmg, rfl⟩
  unfold enter
  simp only [hQG, Option.bind_eq_bind, Option.bind_some, remapFunc, hρ]

private theorem takeEdge_sim {F : Func} {map : Array (Option FunId)} {oob : FunId}
    {s₁ s₂ : State} {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame} {ρ : Env} {e : Edge}
    (hmem : s₂.mem = s₁.mem) (hctx : s₂.ctx = s₁.ctx)
    (hfr : FrameRel map fr₁ fr₂) (hrest : StackRel map rest₁ rest₂) :
    ∀ {s₁' : State} {b : Bool},
      takeEdge F s₁ fr₁ rest₁ ρ e = .next s₁' b →
      ∃ s₂', takeEdge (remapFunc map oob F) s₂ fr₂ rest₂ ρ e = .next s₂' b ∧ StateRel map s₁' s₂' := by
  intro s₁' b htake
  obtain ⟨j, hmj, rfl⟩ := hfr
  unfold takeEdge at htake ⊢
  cases hva : evalArgs ρ e.args with
  | none => simp [hva] at htake
  | some vals =>
      cases htb : F.blocks[e.target]? with
      | none => simp [hva, htb] at htake
      | some TB =>
          simp only [hva, htb] at htake
          have htb' : (remapFunc map oob F).blocks[e.target]? = some (remapBlock map oob TB) := by
            simp [remapFunc, htb]
          simp only [htb', remapBlock]
          cases hbp : bindParams ρ TB.params vals with
          | none => simp [hbp] at htake
          | some ρ' =>
              simp only [hbp, Step.next.injEq] at htake ⊢
              obtain ⟨rfl, rfl⟩ := htake
              refine ⟨_, ⟨rfl, rfl⟩, hmem, hctx, StackRel.cons ⟨j, hmj, rfl⟩ hrest⟩

private theorem step_next_sim {roots : List FunId} {P : Program} {s₁ s₂ s₁' : State} {b : Bool}
    (hrel : StateRel (compact roots P).2 s₁ s₂)
    (hstep : step P s₁ = .next s₁' b) :
    ∃ s₂', step (compact roots P).1 s₂ = .next s₂' b ∧ StateRel (compact roots P).2 s₁' s₂' := by
  cases s₁ with | mk mem₁ ctx₁ stk₁ =>
  cases s₂ with | mk mem₂ ctx₂ stk₂ =>
  obtain ⟨hmem, hctx, hstk⟩ := hrel
  dsimp only at hmem hctx hstk
  cases hstk with
  | nil => simp [step] at hstep
  | @cons fr₁ fr₂ rest₁ rest₂ hfr hrest =>
      obtain ⟨j, hmj, rfl⟩ := hfr
      have ⟨hseenFn, _, F, hF, hQF⟩ := compact_func_at (roots := roots) (P := P) hmj
      have hcl := (reachable_spec roots P).2.2.2 fr₁.fn hseenFn
      unfold step at hstep ⊢
      simp only [hF, hQF] at hstep ⊢
      cases hB : F.blocks[fr₁.label]? with
      | none => simp [hB] at hstep
      | some B =>
          simp only [hB] at hstep
          have hB' : (remapFunc (buildRemap P.funcs.size (reachable roots P)).2
              (buildRemap P.funcs.size (reachable roots P)).1.size F).blocks[fr₁.label]? =
              some (remapBlock (buildRemap P.funcs.size (reachable roots P)).2
                (buildRemap P.funcs.size (reachable roots P)).1.size B) := by
            simp [remapFunc, hB]
          simp only [hB']
          by_cases hpos : fr₁.pos < B.body.size
          · have hpos' : fr₁.pos < (remapBlock (buildRemap P.funcs.size (reachable roots P)).2
                (buildRemap P.funcs.size (reachable roots P)).1.size B).body.size := by
              simpa [remapBlock] using hpos
            simp only [hpos, hpos', ↓reduceDIte] at hstep ⊢
            have hstmt : (remapBlock (buildRemap P.funcs.size (reachable roots P)).2
                (buildRemap P.funcs.size (reachable roots P)).1.size B).body[fr₁.pos] =
                remapStmt (buildRemap P.funcs.size (reachable roots P)).2
                  (buildRemap P.funcs.size (reachable roots P)).1.size B.body[fr₁.pos] := by
              simp [remapBlock]
            rw [hstmt]
            cases hs : B.body[fr₁.pos] with
            | call rs g as =>
                simp only [hs] at hstep
                cases hva : evalArgs fr₁.env as with
                | none => simp [hva] at hstep
                | some vs =>
                    cases hen : enter P g vs with
                    | none => simp [hva, hen] at hstep
                    | some callee =>
                        simp only [hva, hen, Option.bind_eq_bind, Option.bind_some, Step.next.injEq] at hstep
                        obtain ⟨rfl, rfl⟩ := hstep
                        have hglt : g < P.funcs.size := by
                          unfold enter at hen
                          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hen
                          obtain ⟨_, hG, _⟩ := hen
                          exact (Array.getElem?_eq_some_iff.1 hG).1
                        have hgCal : g ∈ calleesOf P fr₁.fn := by
                          simp only [calleesOf, hF]
                          exact callee_of_stmt_call hB hpos hs
                        have hgSeen := hcl g hgCal hglt
                        obtain ⟨g', callee', hmg', hen', hfrC⟩ := enter_sim hgSeen hen
                        have hrm : remapFunId (buildRemap P.funcs.size (reachable roots P)).2
                            (buildRemap P.funcs.size (reachable roots P)).1.size g = g' := by
                          unfold remapFunId
                          dsimp only [compact] at hmg'
                          rw [hmg']
                        simp only [remapStmt, hrm, hva, hen', Option.bind_eq_bind, Option.bind_some]
                        refine ⟨_, rfl, hmem, hctx, StackRel.cons hfrC (StackRel.cons ⟨j, hmj, rfl⟩ hrest)⟩
            | assign x r =>
                simp only [hs, remapStmt] at hstep ⊢
                rw [hmem, hctx]
                cases hex : Stmt.exec fr₁.env mem₁ ctx₁ (.assign x r) with
                | none => simp [hex] at hstep
                | some pm =>
                    simp only [hex, Step.next.injEq] at hstep ⊢
                    obtain ⟨rfl, rfl⟩ := hstep
                    exact ⟨_, ⟨rfl, rfl⟩, rfl, rfl, StackRel.cons ⟨j, hmj, rfl⟩ hrest⟩
            | limb r1 r2 op =>
                simp only [hs, remapStmt] at hstep ⊢
                rw [hmem, hctx]
                cases hex : Stmt.exec fr₁.env mem₁ ctx₁ (.limb r1 r2 op) with
                | none => simp [hex] at hstep
                | some pm =>
                    simp only [hex, Step.next.injEq] at hstep ⊢
                    obtain ⟨rfl, rfl⟩ := hstep
                    exact ⟨_, ⟨rfl, rfl⟩, rfl, rfl, StackRel.cons ⟨j, hmj, rfl⟩ hrest⟩
            | store w m a =>
                simp only [hs, remapStmt] at hstep ⊢
                rw [hmem, hctx]
                cases hex : Stmt.exec fr₁.env mem₁ ctx₁ (.store w m a) with
                | none => simp [hex] at hstep
                | some pm =>
                    simp only [hex, Step.next.injEq] at hstep ⊢
                    obtain ⟨rfl, rfl⟩ := hstep
                    exact ⟨_, ⟨rfl, rfl⟩, rfl, rfl, StackRel.cons ⟨j, hmj, rfl⟩ hrest⟩
          · have hpos' : ¬ fr₁.pos < (remapBlock (buildRemap P.funcs.size (reachable roots P)).2
                (buildRemap P.funcs.size (reachable roots P)).1.size B).body.size := by
              simpa [remapBlock] using hpos
            simp only [hpos, hpos', ↓reduceDIte] at hstep ⊢
            simp only [remapBlock]
            cases ht : B.term with
            | jump e =>
                simp only [ht, remapTerm] at hstep ⊢
                exact takeEdge_sim hmem hctx ⟨j, hmj, rfl⟩ hrest hstep
            | br c w a b' t f =>
                simp only [ht, remapTerm] at hstep ⊢
                cases ha : a.eval fr₁.env with
                | none => simp [ha] at hstep
                | some va =>
                    cases hb' : b'.eval fr₁.env with
                    | none => simp [ha, hb'] at hstep
                    | some vb =>
                        simp only [ha, hb'] at hstep ⊢
                        exact takeEdge_sim hmem hctx ⟨j, hmj, rfl⟩ hrest hstep
            | brOvf o x a b' ok ovf =>
                simp only [ht, remapTerm] at hstep ⊢
                cases ha : a.eval fr₁.env with
                | none => simp [ha] at hstep
                | some va =>
                    cases hb' : b'.eval fr₁.env with
                    | none => simp [ha, hb'] at hstep
                    | some vb =>
                        simp only [ha, hb'] at hstep ⊢
                        exact takeEdge_sim hmem hctx ⟨j, hmj, rfl⟩ hrest hstep
            | ret as =>
                simp only [ht, remapTerm] at hstep ⊢
                cases hva : evalArgs fr₁.env as with
                | none => simp [hva] at hstep
                | some vals =>
                    simp only [hva] at hstep ⊢
                    cases hrest with
                    | nil => simp at hstep
                    | @cons c₁ c₂ rs₁ rs₂ hc hrs =>
                        obtain ⟨jc, hmc, rfl⟩ := hc
                        cases hbp : bindParams c₁.env c₁.dsts vals with
                        | none => simp [hbp] at hstep
                        | some ρ =>
                            simp only [hbp, Step.next.injEq] at hstep ⊢
                            obtain ⟨rfl, rfl⟩ := hstep
                            refine ⟨_, ⟨rfl, rfl⟩, hmem, hctx, StackRel.cons ⟨jc, hmc, rfl⟩ hrs⟩
            | tail g as =>
                simp only [ht] at hstep
                cases hva : evalArgs fr₁.env as with
                | none => simp [hva] at hstep
                | some vs =>
                    cases hen : enter P g vs with
                    | none => simp [hva, hen] at hstep
                    | some callee =>
                        simp only [hva, hen, Option.bind_eq_bind, Option.bind_some, Step.next.injEq] at hstep
                        obtain ⟨rfl, rfl⟩ := hstep
                        have hglt : g < P.funcs.size := by
                          unfold enter at hen
                          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hen
                          obtain ⟨_, hG, _⟩ := hen
                          exact (Array.getElem?_eq_some_iff.1 hG).1
                        have hgCal : g ∈ calleesOf P fr₁.fn := by
                          simp only [calleesOf, hF]
                          exact callee_of_term_tail hB ht
                        have hgSeen := hcl g hgCal hglt
                        obtain ⟨g', callee', hmg', hen', hfrC⟩ := enter_sim hgSeen hen
                        have hrm : remapFunId (buildRemap P.funcs.size (reachable roots P)).2
                            (buildRemap P.funcs.size (reachable roots P)).1.size g = g' := by
                          unfold remapFunId
                          dsimp only [compact] at hmg'
                          rw [hmg']
                        simp only [remapTerm, hrm, hva, hen', Option.bind_eq_bind, Option.bind_some]
                        exact ⟨_, rfl, hmem, hctx, StackRel.cons hfrC hrest⟩
            | fail r => simp [ht] at hstep
            | trap => simp [ht] at hstep

private theorem step_final_sim {roots : List FunId} {P : Program} {s₁ s₂ : State}
    {r : Sem.Result (List Word × X86.Memory)}
    (hrel : StateRel (compact roots P).2 s₁ s₂)
    (hfin : Sem.Final (semStep P s₁) r) (hne : r ≠ .stuck) :
    Sem.Final (semStep (compact roots P).1 s₂) r := by
  cases s₁ with | mk mem₁ ctx₁ stk₁ =>
  cases s₂ with | mk mem₂ ctx₂ stk₂ =>
  obtain ⟨hmem, hctx, hstk⟩ := hrel
  dsimp only at hmem hctx hstk
  cases hst : step P ⟨mem₁, ctx₁, stk₁⟩ with
  | next _ _ =>
      rw [semStep_next.2 hst] at hfin
      cases hfin
  | stuck =>
      have hst' : semStep P ⟨mem₁, ctx₁, stk₁⟩ = .stuck := by simp [semStep, hst, Step.toSem]
      rw [hst'] at hfin
      cases hfin
      exact absurd rfl hne
  | done vals mem =>
      have hst' : semStep P ⟨mem₁, ctx₁, stk₁⟩ = .done (vals, mem) := semStep_done.2 hst
      rw [hst'] at hfin
      cases hfin
      cases hstk with
      | nil => simp [step] at hst
      | @cons fr₁ fr₂ rest₁ rest₂ hfr hrest =>
          obtain ⟨j, hmj, rfl⟩ := hfr
          have ⟨_, _, F, hF, hQF⟩ := compact_func_at (roots := roots) (P := P) hmj
          unfold step at hst
          simp only [hF] at hst
          cases hB : F.blocks[fr₁.label]? with
          | none => simp [hB] at hst
          | some B =>
              simp only [hB] at hst
              by_cases hpos : fr₁.pos < B.body.size
              · simp only [hpos, ↓reduceDIte] at hst
                cases hs : B.body[fr₁.pos] <;> simp only [hs] at hst <;> (split at hst <;> cases hst)
              · simp only [hpos, ↓reduceDIte] at hst
                cases ht : B.term with
                | ret as =>
                    simp only [ht] at hst
                    cases hva : evalArgs fr₁.env as with
                    | none => simp [hva] at hst
                    | some vs =>
                        simp only [hva] at hst
                        cases hrest with
                        | nil =>
                            simp only [Step.done.injEq] at hst
                            obtain ⟨rfl, rfl⟩ := hst
                            have hQst : step (compact roots P).1 ⟨mem₂, ctx₂, [{ fr₁ with fn := j }]⟩ = .done vs mem₁ := by
                              unfold step
                              have hB' : (remapFunc (buildRemap P.funcs.size (reachable roots P)).2
                                  (buildRemap P.funcs.size (reachable roots P)).1.size F).blocks[fr₁.label]? =
                                  some (remapBlock (buildRemap P.funcs.size (reachable roots P)).2
                                    (buildRemap P.funcs.size (reachable roots P)).1.size B) := by
                                simp [remapFunc, hB]
                              have hpos' : ¬ fr₁.pos < (remapBlock (buildRemap P.funcs.size (reachable roots P)).2
                                  (buildRemap P.funcs.size (reachable roots P)).1.size B).body.size := by
                                simpa [remapBlock] using hpos
                              simp only [hQF, hB', hpos', ↓reduceDIte]
                              simp only [remapBlock, ht, remapTerm, hva, hmem]
                            rw [semStep_done.2 hQst]
                            exact .done
                        | @cons caller _ _ _ _ _ =>
                            cases hbp : bindParams caller.env caller.dsts vs <;> simp [hbp] at hst
                | jump e =>
                    simp only [ht] at hst
                    unfold takeEdge at hst
                    split at hst
                    · split at hst <;> cases hst
                    · cases hst
                | br _ _ _ _ _ _ =>
                    simp only [ht] at hst
                    split at hst
                    · unfold takeEdge at hst
                      split at hst
                      · split at hst <;> cases hst
                      · cases hst
                    · cases hst
                | brOvf _ _ _ _ _ _ =>
                    simp only [ht] at hst
                    split at hst
                    · unfold takeEdge at hst
                      split at hst
                      · split at hst <;> cases hst
                      · cases hst
                    · cases hst
                | tail _ _ =>
                    simp only [ht] at hst
                    split at hst <;> cases hst
                | fail _ => simp [ht] at hst
                | trap => simp [ht] at hst
  | fail res =>
      have hst' : semStep P ⟨mem₁, ctx₁, stk₁⟩ = .fail res := semStep_fail.2 hst
      rw [hst'] at hfin
      cases hfin
      cases hstk with
      | nil => simp [step] at hst
      | @cons fr₁ fr₂ rest₁ rest₂ hfr hrest =>
          obtain ⟨j, hmj, rfl⟩ := hfr
          have ⟨_, _, F, hF, hQF⟩ := compact_func_at (roots := roots) (P := P) hmj
          unfold step at hst
          simp only [hF] at hst
          cases hB : F.blocks[fr₁.label]? with
          | none => simp [hB] at hst
          | some B =>
              simp only [hB] at hst
              by_cases hpos : fr₁.pos < B.body.size
              · simp only [hpos, ↓reduceDIte] at hst
                cases hs : B.body[fr₁.pos] <;> simp only [hs] at hst <;> (split at hst <;> cases hst)
              · simp only [hpos, ↓reduceDIte] at hst
                cases ht : B.term with
                | fail r' =>
                    simp only [ht, Step.fail.injEq] at hst
                    subst hst
                    have hQst : step (compact roots P).1 ⟨mem₂, ctx₂, { fr₁ with fn := j } :: rest₂⟩ = .fail r' := by
                      unfold step
                      have hB' : (remapFunc (buildRemap P.funcs.size (reachable roots P)).2
                          (buildRemap P.funcs.size (reachable roots P)).1.size F).blocks[fr₁.label]? =
                          some (remapBlock (buildRemap P.funcs.size (reachable roots P)).2
                            (buildRemap P.funcs.size (reachable roots P)).1.size B) := by
                        simp [remapFunc, hB]
                      have hpos' : ¬ fr₁.pos < (remapBlock (buildRemap P.funcs.size (reachable roots P)).2
                          (buildRemap P.funcs.size (reachable roots P)).1.size B).body.size := by
                        simpa [remapBlock] using hpos
                      simp only [hQF, hB', hpos', ↓reduceDIte]
                      simp only [remapBlock, ht, remapTerm]
                    rw [semStep_fail.2 hQst]
                    exact .fail
                | jump _ =>
                    simp only [ht] at hst; unfold takeEdge at hst
                    split at hst
                    · split at hst <;> cases hst
                    · cases hst
                | br _ _ _ _ _ _ =>
                    simp only [ht] at hst
                    split at hst
                    · unfold takeEdge at hst; split at hst
                      · split at hst <;> cases hst
                      · cases hst
                    · cases hst
                | brOvf _ _ _ _ _ _ =>
                    simp only [ht] at hst
                    split at hst
                    · unfold takeEdge at hst; split at hst
                      · split at hst <;> cases hst
                      · cases hst
                    · cases hst
                | ret _ =>
                    simp only [ht] at hst
                    split at hst
                    · cases hst
                    · split at hst
                      · cases hst
                      · split at hst <;> cases hst
                | tail _ _ =>
                    simp only [ht] at hst; split at hst <;> cases hst
                | trap => simp [ht] at hst
  | trap =>
      have hst' : semStep P ⟨mem₁, ctx₁, stk₁⟩ = .trap := semStep_trap.2 hst
      rw [hst'] at hfin
      cases hfin
      cases hstk with
      | nil => simp [step] at hst
      | @cons fr₁ fr₂ rest₁ rest₂ hfr hrest =>
          obtain ⟨j, hmj, rfl⟩ := hfr
          have ⟨_, _, F, hF, hQF⟩ := compact_func_at (roots := roots) (P := P) hmj
          unfold step at hst
          simp only [hF] at hst
          cases hB : F.blocks[fr₁.label]? with
          | none => simp [hB] at hst
          | some B =>
              simp only [hB] at hst
              by_cases hpos : fr₁.pos < B.body.size
              · simp only [hpos, ↓reduceDIte] at hst
                cases hs : B.body[fr₁.pos] <;> simp only [hs] at hst <;> (split at hst <;> cases hst)
              · simp only [hpos, ↓reduceDIte] at hst
                cases ht : B.term with
                | trap =>
                    have hQst : step (compact roots P).1 ⟨mem₂, ctx₂, { fr₁ with fn := j } :: rest₂⟩ = .trap := by
                      unfold step
                      have hB' : (remapFunc (buildRemap P.funcs.size (reachable roots P)).2
                          (buildRemap P.funcs.size (reachable roots P)).1.size F).blocks[fr₁.label]? =
                          some (remapBlock (buildRemap P.funcs.size (reachable roots P)).2
                            (buildRemap P.funcs.size (reachable roots P)).1.size B) := by
                        simp [remapFunc, hB]
                      have hpos' : ¬ fr₁.pos < (remapBlock (buildRemap P.funcs.size (reachable roots P)).2
                          (buildRemap P.funcs.size (reachable roots P)).1.size B).body.size := by
                        simpa [remapBlock] using hpos
                      simp only [hQF, hB', hpos', ↓reduceDIte]
                      simp only [remapBlock, ht, remapTerm]
                    rw [semStep_trap.2 hQst]
                    exact .trap
                | jump _ =>
                    simp only [ht] at hst; unfold takeEdge at hst
                    split at hst
                    · split at hst <;> cases hst
                    · cases hst
                | br _ _ _ _ _ _ =>
                    simp only [ht] at hst
                    split at hst
                    · unfold takeEdge at hst; split at hst
                      · split at hst <;> cases hst
                      · cases hst
                    · cases hst
                | brOvf _ _ _ _ _ _ =>
                    simp only [ht] at hst
                    split at hst
                    · unfold takeEdge at hst; split at hst
                      · split at hst <;> cases hst
                      · cases hst
                    · cases hst
                | ret _ =>
                    simp only [ht] at hst
                    split at hst
                    · cases hst
                    · split at hst
                      · cases hst
                      · split at hst <;> cases hst
                | tail _ _ =>
                    simp only [ht] at hst; split at hst <;> cases hst
                | fail _ => simp [ht] at hst

/-- Forward lock-step diagram between `P` and `(compact roots P).1`. -/
theorem compact_forward (roots : List FunId) (P : Program) :
    Sem.Forward (semStep P) (semStep (compact roots P).1) Eq (StateRel (compact roots P).2) where
  next hrel hst := by
    obtain ⟨s₂', hst', hrel'⟩ := step_next_sim hrel (semStep_next.1 hst)
    left
    exact ⟨_, s₂', Sem.Star.single (semStep_next.2 hst'), Nat.le_refl _, hrel'⟩
  final hrel hfin hne := by
    left
    exact ⟨0, _, _, Sem.Star.refl _, step_final_sim hrel hfin hne, Sem.Result.Refines.refl (fun _ => rfl)⟩

/-- **Main certified compaction simulation theorem (`compact_sim`)**:
`Lir.Gc.compact roots P` simulates `P` with exact value/memory equality (`Eq`)
and identity clock map (`id`, zero clock overhead). -/
theorem compact_sim (roots : List FunId) (P : Program) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => Lir.eval P k args mem ctx)
      (fun k => Lir.eval (compact roots P).1 k args mem ctx) := by
  cases hinit : State.initial P args mem ctx with
  | none =>
      refine ⟨fun k _ => ⟨0, by simp [Lir.eval, hinit]; exact .stuck⟩,
        fun k hk => by simp [Lir.eval, hinit] at hk⟩
  | some s₁ =>
      have hinit' := hinit
      unfold State.initial at hinit'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hinit'
      obtain ⟨fr₁, hen₁, rfl⟩ := hinit'
      have hmlt : P.main < P.funcs.size := by
        unfold enter at hen₁
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hen₁
        obtain ⟨_, hF, _⟩ := hen₁
        exact (Array.getElem?_eq_some_iff.1 hF).1
      have hmSeen := (reachable_spec roots P).1 hmlt
      obtain ⟨m', fr₂, hmm', hen₂, hfr⟩ := enter_sim hmSeen hen₁
      have hQmain : (compact roots P).1.main = m' := by
        dsimp only [compact, remapFunId] at hmm' ⊢
        rw [hmm']
      have hinitQ : State.initial (compact roots P).1 args mem ctx = some { mem, ctx, stack := [fr₂] } := by
        unfold State.initial
        rw [hQmain, hen₂]
        rfl
      have hrel : StateRel (compact roots P).2 { mem, ctx, stack := [fr₁] } { mem, ctx, stack := [fr₂] } :=
        ⟨rfl, rfl, StackRel.cons hfr .nil⟩
      exact (compact_forward roots P).sim hrel (runs_eval hinit) (runs_eval hinitQ)

/-- Simulation starting from any retained root `r ∈ roots`, remapped to `r'`. -/
theorem compact_sim_root {roots : List FunId} {P : Program} {r r' : FunId}
    (hr : r ∈ roots) (hmr : (compact roots P).2[r]? = some (some r'))
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => Lir.eval { P with main := r } k args mem ctx)
      (fun k => Lir.eval { (compact roots P).1 with main := r' } k args mem ctx) := by
  have hstepP : semStep { P with main := r } = semStep P := rfl
  have hstepQ : semStep { (compact roots P).1 with main := r' } = semStep (compact roots P).1 := rfl
  cases hinit : State.initial { P with main := r } args mem ctx with
  | none =>
      refine ⟨fun k _ => ⟨0, by simp [Lir.eval, hinit]; exact .stuck⟩,
        fun k hk => by simp [Lir.eval, hinit] at hk⟩
  | some s₁ =>
      have hinit' := hinit
      unfold State.initial at hinit'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hinit'
      obtain ⟨fr₁, hen₁, rfl⟩ := hinit'
      have hen₁' : enter P r args = some fr₁ := hen₁
      have hrlt : r < P.funcs.size := by
        unfold enter at hen₁'
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hen₁'
        obtain ⟨_, hF, _⟩ := hen₁'
        exact (Array.getElem?_eq_some_iff.1 hF).1
      have hrSeen := (reachable_spec roots P).2.1 r hr hrlt
      obtain ⟨r'', fr₂, hmr'', hen₂, hfr⟩ := enter_sim hrSeen hen₁'
      rw [hmr] at hmr''
      simp only [Option.some.injEq] at hmr''
      subst hmr''
      have hinitQ : State.initial { (compact roots P).1 with main := r' } args mem ctx =
          some { mem, ctx, stack := [fr₂] } := by
        unfold State.initial
        have heq : enter { (compact roots P).1 with main := r' } r' args = some fr₂ := hen₂
        simp only [heq, Option.bind_eq_bind, Option.bind_some]
      have hrel : StateRel (compact roots P).2 { mem, ctx, stack := [fr₁] } { mem, ctx, stack := [fr₂] } :=
        ⟨rfl, rfl, StackRel.cons hfr .nil⟩
      have hfwd : Sem.Forward (semStep { P with main := r })
          (semStep { (compact roots P).1 with main := r' }) Eq (StateRel (compact roots P).2) := by
        rw [hstepP, hstepQ]
        exact compact_forward roots P
      exact hfwd.sim hrel (runs_eval hinit) (runs_eval hinitQ)

/-! ## Inverse mapping, metadata pullback, and `compactExports` lemmas -/

private theorem foldl_range_ext {α : Type} {f₁ f₂ : α → Nat → α} :
    ∀ k : Nat, ∀ init : α, (∀ acc i, i < k → f₁ acc i = f₂ acc i) →
    (List.range k).foldl f₁ init = (List.range k).foldl f₂ init
  | 0, _, _ => rfl
  | k + 1, init, h => by
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [foldl_range_ext k init (fun acc i hi => h acc i (by omega)), h _ k (by omega)]

/-- `invertMap` recovers the exact `kept` array of `buildRemap`. -/
theorem invertMap_buildRemap (seen : NatSet) :
    ∀ n : Nat, invertMap (buildRemap n seen).2 = (buildRemap n seen).1
  | 0 => rfl
  | n + 1 => by
      have hstep : buildRemap (n + 1) seen =
          let (kept, map) := buildRemap n seen
          if seen.contains n then (kept.push n, map.push (some kept.size)) else (kept, map.push none) := by
        simp [buildRemap, List.range_succ, List.foldl_append]
      rw [hstep]
      have hmsz : (buildRemap n seen).2.size = n := (buildRemap_range_inv seen n).2.1
      have ih := invertMap_buildRemap seen n
      dsimp only
      by_cases hsn : seen.contains n = true
      · simp only [hsn, ↓reduceIte]
        unfold invertMap at ih ⊢
        rw [Array.size_push, hmsz]
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hpush : ((buildRemap n seen).2.push (some (buildRemap n seen).1.size))[n]? =
            some (some (buildRemap n seen).1.size) := by
          simpa [hmsz] using
            (Array.getElem?_push_size (xs := (buildRemap n seen).2) (x := some (buildRemap n seen).1.size))
        rw [hpush]
        dsimp only
        have hfold :
            (List.range n).foldl (init := (#[] : Array FunId)) (fun inv oldId =>
              match ((buildRemap n seen).2.push (some (buildRemap n seen).1.size))[oldId]? with
              | some (some _) => inv.push oldId
              | _ => inv) =
            (List.range n).foldl (init := (#[] : Array FunId)) (fun inv oldId =>
              match (buildRemap n seen).2[oldId]? with
              | some (some _) => inv.push oldId
              | _ => inv) :=
          foldl_range_ext n #[] fun acc i hi => by
            have hlt : i < (buildRemap n seen).2.size := by omega
            rw [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt]
        rw [hmsz] at ih
        exact congrArg (fun a => a.push n) (hfold.trans ih)
      · have hsnf : seen.contains n = false := Bool.eq_false_iff.mpr hsn
        simp only [hsnf, Bool.false_eq_true, ↓reduceIte]
        unfold invertMap at ih ⊢
        rw [Array.size_push, hmsz]
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hpush : ((buildRemap n seen).2.push none)[n]? = some none := by
          simpa [hmsz] using
            (Array.getElem?_push_size (xs := (buildRemap n seen).2) (x := none))
        rw [hpush]
        dsimp only
        have hfold :
            (List.range n).foldl (init := (#[] : Array FunId)) (fun inv oldId =>
              match ((buildRemap n seen).2.push none)[oldId]? with
              | some (some _) => inv.push oldId
              | _ => inv) =
            (List.range n).foldl (init := (#[] : Array FunId)) (fun inv oldId =>
              match (buildRemap n seen).2[oldId]? with
              | some (some _) => inv.push oldId
              | _ => inv) :=
          foldl_range_ext n #[] fun acc i hi => by
            have hlt : i < (buildRemap n seen).2.size := by omega
            rw [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt]
        rw [hmsz] at ih
        exact hfold.trans ih

/-- For every retained function `oldId ↦ newId`, `invertMap` maps `newId` back to `oldId`. -/
theorem invertMap_compact_at {roots : List FunId} {P : Program} {oldId newId : FunId}
    (hmap : (compact roots P).2[oldId]? = some (some newId)) :
    (invertMap (compact roots P).2)[newId]? = some oldId := by
  dsimp only [compact] at hmap ⊢
  rw [invertMap_buildRemap]
  exact (buildRemap_range_inv (reachable roots P) P.funcs.size).2.2.2 oldId newId hmap |>.2.2.2

/-- Pulling back `env` via `remapEnv` preserves `env oldId` at `newId`. -/
theorem remapEnv_at {α : Type} {roots : List FunId} {P : Program} {oldId newId : FunId}
    {defaultVal : α} {env : FunId → α}
    (hmap : (compact roots P).2[oldId]? = some (some newId)) :
    remapEnv (compact roots P).2 defaultVal env newId = env oldId := by
  unfold remapEnv
  rw [invertMap_compact_at hmap]

/-- Pulling back `reps` via `remapReps` preserves `reps oldId` at `newId`. -/
theorem remapReps_at {α : Type} {roots : List FunId} {P : Program} {oldId newId : FunId}
    {reps : FunId → Option α}
    (hmap : (compact roots P).2[oldId]? = some (some newId)) :
    remapReps (compact roots P).2 reps newId = reps oldId :=
  remapEnv_at hmap

/-- Lifting compacted list entries via `unmapList` recovers `items[newId]` at `oldId`. -/
theorem unmapList_at {α : Type} {map : Array (Option FunId)} {oldId newId : FunId}
    {defaultVal : α} {items : List α} {x : α}
    (hmap : map[oldId]? = some (some newId))
    (hx : items[newId]? = some x) :
    (unmapList map defaultVal items)[oldId]? = some x := by
  unfold unmapList
  rw [List.getElem?_map]
  have htl : map.toList[oldId]? = some (some newId) := by simpa using hmap
  rw [htl]
  simp [hx]

/-- Any `.sysvExport` function in `P` is a member of `exportRoots P`. -/
theorem mem_exportRoots_of_sysvExport {P : Program} {g : FunId} {F : Func} {sym : String}
    (hF : P.funcs[g]? = some F) (hconv : F.conv = .sysvExport sym) :
    g ∈ exportRoots P := by
  unfold exportRoots
  rw [List.mem_cons]
  right
  rw [List.mem_filterMap]
  have hget : P.funcs.toList[g]? = some F := by simpa using hF
  refine ⟨(F, g), ?_, ?_⟩
  · have hzi : (P.funcs.toList.zipIdx)[g]? = some (F, g) := by
      simp [List.getElem?_zipIdx, hget]
    exact List.mem_of_getElem? hzi
  · simp [hconv]

/-- `compactExports` retains every `.sysvExport` function, preserving its calling
convention, name, parameters, and result count. -/
theorem compactExports_preserves_sysvExport {P : Program} {g : FunId} {F : Func} {sym : String}
    (hF : P.funcs[g]? = some F) (hconv : F.conv = .sysvExport sym) :
    ∃ g' F', (compactExports P).2[g]? = some (some g') ∧
      (compactExports P).1.funcs[g']? = some F' ∧
      F'.conv = .sysvExport sym ∧ F'.name = F.name ∧ F'.params = F.params ∧ F'.results = F.results := by
  obtain ⟨g', F', hmap, hF', hc, hn, hp, hr⟩ :=
    compact_preserves_root (mem_exportRoots_of_sysvExport hF hconv) hF
  exact ⟨g', F', hmap, hF', hc.trans hconv, hn, hp, hr⟩

/-- `compactExports` simulates `P` with exact value/memory equality and identity clock
starting from any `.sysvExport` function `g` remapped to `g'`. -/
theorem compactExports_sim_sysvExport {P : Program} {g g' : FunId} {F : Func} {sym : String}
    (hF : P.funcs[g]? = some F) (hconv : F.conv = .sysvExport sym)
    (hmap : (compactExports P).2[g]? = some (some g'))
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => Lir.eval { P with main := g } k args mem ctx)
      (fun k => Lir.eval { (compactExports P).1 with main := g' } k args mem ctx) :=
  compact_sim_root (mem_exportRoots_of_sysvExport hF hconv) hmap args mem ctx

/-! ## Index-preserving stubs (`stubUnreachable`) -/

theorem stubUnreachable_get (roots : List FunId) (P : Program) (g : FunId) :
    (stubUnreachable roots P).funcs[g]? =
      (P.funcs[g]?).map fun F => if (reachable roots P).contains g then F else trapStub F := by
  simp [stubUnreachable, Array.getElem?_mapIdx]

/-- A reached function is unchanged by `stubUnreachable`. -/
theorem stubUnreachable_get_of_reached {roots : List FunId} {P : Program} {g : FunId}
    (h : (reachable roots P).contains g = true) :
    (stubUnreachable roots P).funcs[g]? = P.funcs[g]? := by
  rw [stubUnreachable_get]
  cases P.funcs[g]? <;> simp [h]

@[simp] theorem stubUnreachable_size (roots : List FunId) (P : Program) :
    (stubUnreachable roots P).funcs.size = P.funcs.size := by
  simp [stubUnreachable]

@[simp] theorem stubUnreachable_main (roots : List FunId) (P : Program) :
    (stubUnreachable roots P).main = P.main := rfl

/-- Stubs keep every function's parameters, so activations are the same. -/
theorem enter_stubUnreachable (roots : List FunId) (P : Program) :
    enter (stubUnreachable roots P) = enter P := by
  funext g vs
  unfold enter
  rw [stubUnreachable_get]
  cases P.funcs[g]? with
  | none => rfl
  | some F =>
      by_cases h : (reachable roots P).contains g = true
      · simp [h]
      · simp [h, trapStub]

/-- Two programs step alike from a state whose running function they agree on and whose
activations agree. -/
theorem step_congr {p q : Program} {s : State}
    (hget : ∀ fr rest, s.stack = fr :: rest → q.funcs[fr.fn]? = p.funcs[fr.fn]?)
    (henter : enter q = enter p) : step q s = step p s := by
  unfold step
  cases hs : s.stack with
  | nil => rfl
  | cons fr rest =>
      simp only []
      rw [hget fr rest hs, henter]

/-- Every frame of `s` runs a function of `seen`. -/
def Reached (seen : NatSet) (s : State) : Prop :=
  ∀ fr ∈ s.stack, seen.contains fr.fn = true

private theorem enter_fn {p : Program} {g : FunId} {vs : List Word} {callee : Frame}
    (h : enter p g vs = some callee) : callee.fn = g ∧ g < p.funcs.size := by
  unfold enter at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨G, hG, ρ, _, rfl⟩ := h
  exact ⟨rfl, (Array.getElem?_eq_some_iff.1 hG).1⟩

/-- A step of `P` from a reached state reaches a reached state: the only new frames are
activations of callees, which `reachable` is closed under. -/
theorem step_reached {roots : List FunId} {P : Program} {s s' : State} {c : Bool}
    (hR : Reached (reachable roots P) s) (h : step P s = .next s' c) :
    Reached (reachable roots P) s' := by
  have hcl := (reachable_spec roots P).2.2.2
  unfold step at h
  cases hst : s.stack with
  | nil => simp [hst] at h
  | cons fr rest =>
  have hfr : (reachable roots P).contains fr.fn = true :=
    hR fr (by rw [hst]; exact List.mem_cons_self)
  have hrest : ∀ x ∈ rest, (reachable roots P).contains x.fn = true :=
    fun x hx => hR x (by rw [hst]; exact List.mem_cons_of_mem _ hx)
  simp only [hst] at h
  cases hf : P.funcs[fr.fn]? with
  | none => simp [hf] at h
  | some f =>
  simp only [hf] at h
  cases hb : f.blocks[fr.label]? with
  | none => simp [hb] at h
  | some blk =>
  simp only [hb] at h
  by_cases hpos : fr.pos < blk.body.size
  · simp only [hpos, ↓reduceDIte] at h
    cases hs : blk.body[fr.pos]
    case call rs g as =>
      simp only [hs] at h
      cases hva : evalArgs fr.env as with
      | none => simp [hva] at h
      | some vs =>
          cases hen : enter P g vs with
          | none => simp [hva, hen] at h
          | some callee =>
              simp only [hva, hen, Option.bind_eq_bind, Option.bind_some, Step.next.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hcf, hglt⟩ := enter_fn hen
              have hgCal : g ∈ calleesOf P fr.fn := by
                simp only [calleesOf, hf]
                exact callee_of_stmt_call hb hpos hs
              intro x hx
              rcases List.mem_cons.1 hx with rfl | hx
              · rw [hcf]; exact hcl fr.fn hfr g hgCal hglt
              · rcases List.mem_cons.1 hx with rfl | hx
                · exact hfr
                · exact hrest x hx
    all_goals
      simp only [hs] at h
      split at h
      · simp only [Step.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hfr
        · exact hrest x hx
      · simp at h
  · simp only [hpos, ↓reduceDIte] at h
    have hedge : ∀ {ρ : Env} {e : Edge}, takeEdge f s fr rest ρ e = .next s' c →
        Reached (reachable roots P) s' := by
      intro ρ e he
      obtain ⟨_, _, _, rfl, _⟩ := takeEdge_next he
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hfr
      · exact hrest x hx
    cases hT : blk.term with
    | jump e =>
        simp only [hT] at h
        exact hedge h
    | br c' w a b' t e =>
        simp only [hT] at h
        split at h
        · exact hedge h
        · simp at h
    | brOvf o x a b' ok ovf =>
        simp only [hT] at h
        split at h
        · exact hedge h
        · simp at h
    | ret as =>
        simp only [hT] at h
        cases hva : evalArgs fr.env as with
        | none => simp [hva] at h
        | some vals =>
            simp only [hva] at h
            cases rest with
            | nil => simp at h
            | cons caller rest' =>
                simp only [] at h
                cases hbp : bindParams caller.env caller.dsts vals with
                | none => simp [hbp] at h
                | some ρ =>
                    simp only [hbp, Step.next.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    intro x hx
                    rcases List.mem_cons.1 hx with rfl | hx
                    · exact hrest caller List.mem_cons_self
                    · exact hrest x (List.mem_cons_of_mem _ hx)
    | tail g as =>
        simp only [hT] at h
        cases hva : evalArgs fr.env as with
        | none => simp [hva] at h
        | some vs =>
            cases hen : enter P g vs with
            | none => simp [hva, hen] at h
            | some callee =>
                simp only [hva, hen, Option.bind_eq_bind, Option.bind_some, Step.next.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨hcf, hglt⟩ := enter_fn hen
                have hgCal : g ∈ calleesOf P fr.fn := by
                  simp only [calleesOf, hf]
                  exact callee_of_term_tail hb hT
                intro x hx
                rcases List.mem_cons.1 hx with rfl | hx
                · rw [hcf]; exact hcl fr.fn hfr g hgCal hglt
                · exact hrest x hx
    | fail r => simp [hT] at h
    | trap => simp [hT] at h

/-- From a reached state, `stubUnreachable` takes exactly `P`'s step. -/
theorem semStep_stubUnreachable {roots : List FunId} {P : Program} {s : State}
    (hR : Reached (reachable roots P) s) :
    semStep (stubUnreachable roots P) s = semStep P s := by
  unfold semStep
  rw [step_congr (fun fr rest hs => stubUnreachable_get_of_reached
    (hR fr (by rw [hs]; exact List.mem_cons_self))) (enter_stubUnreachable roots P)]

/-- Every clocked outcome of `P` from a reached state is an outcome of
`stubUnreachable roots P`: no unreached function, and so no stub, is ever entered. -/
theorem reaches_stubUnreachable {roots : List FunId} {P : Program} {s : State} {k : Nat}
    {r : Sem.Result (List Word × X86.Memory)}
    (h : Sem.Reaches (semStep P) s k r) (hR : Reached (reachable roots P) s) :
    Sem.Reaches (semStep (stubUnreachable roots P)) s k r := by
  induction h with
  | final hf => exact .final (by rw [semStep_stubUnreachable hR]; exact hf)
  | free hs _ ih =>
      exact .free (by rw [semStep_stubUnreachable hR]; exact hs)
        (ih (step_reached hR (semStep_next.1 hs)))
  | charge hs _ ih =>
      exact .charge (by rw [semStep_stubUnreachable hR]; exact hs)
        (ih (step_reached hR (semStep_next.1 hs)))
  | timeout hs => exact .timeout (by rw [semStep_stubUnreachable hR]; exact hs)

/-- **`stubUnreachable` preserves evaluation exactly** from any entry `g` that
`reachable roots P` contains whenever `g` names a function: the same outcome at every clock. -/
theorem eval_stubUnreachable {roots : List FunId} {P : Program} {g : FunId}
    (hg : g < P.funcs.size → (reachable roots P).contains g = true)
    (k : Nat) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Lir.eval { stubUnreachable roots P with main := g } k args mem ctx =
      Lir.eval { P with main := g } k args mem ctx := by
  have hen : enter { stubUnreachable roots P with main := g } g args =
      enter { P with main := g } g args :=
    congrFun (congrFun (enter_stubUnreachable roots P) g) args
  have hinit : State.initial { stubUnreachable roots P with main := g } args mem ctx =
      State.initial { P with main := g } args mem ctx := by
    unfold State.initial
    simp only [hen]
  cases hi : State.initial { P with main := g } args mem ctx with
  | none =>
      have hi' := hinit.trans hi
      simp [Lir.eval, hi, hi']
  | some s =>
      have hi' := hinit.trans hi
      have hR : Reached (reachable roots P) s := by
        have hi₀ := hi
        unfold State.initial at hi₀
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hi₀
        obtain ⟨fr, hfr, rfl⟩ := hi₀
        obtain ⟨hfn, hlt⟩ := enter_fn hfr
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [hfn]; exact hg hlt
        · cases hx
      have hstepP : semStep { P with main := g } = semStep P := rfl
      have hstepQ : semStep { stubUnreachable roots P with main := g } =
          semStep (stubUnreachable roots P) := rfl
      have hrunsP := Lir.runs_eval hi
      have hrunsQ := Lir.runs_eval hi'
      rw [hstepP] at hrunsP
      rw [hstepQ] at hrunsQ
      exact (hrunsQ k).det (reaches_stubUnreachable (hrunsP k) hR)

/-- `eval_stubUnreachable` at `P.main`. -/
theorem eval_stubUnreachable_main (roots : List FunId) (P : Program)
    (k : Nat) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Lir.eval (stubUnreachable roots P) k args mem ctx = Lir.eval P k args mem ctx :=
  eval_stubUnreachable (g := P.main) (reachable_spec roots P).1 k args mem ctx

/-- A `.sysvExport` function is reached from `exportRoots P ++ extra`. -/
theorem reached_of_sysvExport {P : Program} {extra : List FunId} {g : FunId} {F : Func}
    {sym : String} (hF : P.funcs[g]? = some F) (hconv : F.conv = .sysvExport sym) :
    (reachable (exportRoots P ++ extra) P).contains g = true :=
  (reachable_spec _ P).2.1 g (List.mem_append_left _ (mem_exportRoots_of_sysvExport hF hconv))
    (Array.getElem?_eq_some_iff.1 hF).1

/-- An in-bounds extra root is reached. -/
theorem reached_of_extra {P : Program} {extra : List FunId} {g : FunId} (hg : g ∈ extra)
    (hlt : g < P.funcs.size) :
    (reachable (exportRoots P ++ extra) P).contains g = true :=
  (reachable_spec _ P).2.1 g (List.mem_append_right _ hg) hlt

end IxCC.Lir.Gc
