module

public import IxCK.Kernel.Checker.LevelFast
public import IxCK.Kernel.Rules.Rel
public import IxCK.Kernel.Verify.IndexedEnv
import all IxCK.Kernel.Verify.Level

public section

/-!
# Soundness of `LevelFast` (`3.3`)

Proves semantic soundness of `Level.peelSucc`, `Level.evalOne`,
`Level.geranLeqFO`, `Level.leqCorePure`, `Level.leqPure`, `Level.isEquivPure`,
`Level.isEquivListPure`, `ProjEntry.fireOkPure`, and `andRescueSlotsPure`.
-/

namespace Ix.Kernel

namespace Level

theorem peelSucc_eval (φ : LevelParam → Nat) :
    ∀ (l : Level) (acc : Nat),
      eval φ (peelSucc l acc).1 + (peelSucc l acc).2 = eval φ l + acc
  | .zero, _ => rfl
  | .param _, _ => rfl
  | .max _ _, _ => rfl
  | .imax _ _, _ => rfl
  | .succ s, acc => by
    simp only [peelSucc, eval]
    have ih := peelSucc_eval φ s (acc + 1)
    omega

theorem evalOne_eq : ∀ l : Level, l.evalOne = eval (fun _ => 1) l
  | .zero => rfl
  | .param _ => rfl
  | .succ s => by simp only [evalOne, eval, evalOne_eq s]
  | .max a b => by simp only [evalOne, eval, evalOne_eq a, evalOne_eq b]
  | .imax a b => by
    simp only [evalOne, eval, evalOne_eq a, evalOne_eq b, natBeq_eq_true]

/-! ## Equivalence of first-order `geranLeqFO` with `Geran.leq` -/

private theorem geranSubIsZeroFO_eq (s : Geran.Sub) :
    geranSubIsZeroFO s = s.isZero := by
  cases s with
  | const _ c => cases c <;> rfl
  | var _ _ _ => rfl

private theorem geranDominatesFO_eq (a b : Geran.Sub) :
    geranDominatesFO a b = Geran.dominates a b := by
  cases a with
  | const p c =>
    cases b with
    | const q c' =>
      simp only [geranDominatesFO, Geran.dominates, Geran.subset, natListSubsetFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Nat.le_of_ble_eq_true h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, Nat.ble_eq_true_of_le h2⟩⟩
    | var q y k' =>
      simp only [geranDominatesFO, Geran.dominates, Geran.subset, natListSubsetFO_eq,
        natListContainsFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, Nat.le_of_ble_eq_true h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, Nat.ble_eq_true_of_le h3⟩⟩
  | var p x k =>
    cases b with
    | const _ _ => rfl
    | var q y k' =>
      simp only [geranDominatesFO, Geran.dominates, Geran.subset, natListSubsetFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, natBeq_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, Nat.le_of_ble_eq_true h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, Nat.ble_eq_true_of_le h3⟩⟩

private theorem geranAnyDominatesFO_eq (a : Geran.Sub) :
    ∀ t : List Geran.Sub, geranAnyDominatesFO a t = t.any (Geran.dominates a)
  | [] => rfl
  | b :: bs => by
    simp only [geranAnyDominatesFO, List.any_cons, geranDominatesFO_eq,
      geranAnyDominatesFO_eq a bs]

private theorem geranLeFO_eq (t : List Geran.Sub) :
    ∀ s : List Geran.Sub, geranLeFO t s = Geran.le s t
  | [] => rfl
  | a :: as => by
    simp only [geranLeFO, Geran.le, List.all_cons, geranSubIsZeroFO_eq, geranAnyDominatesFO_eq]
    rw [geranLeFO_eq t as]; rfl

private theorem geranLe_eq_of_mem_iff {s₁ s₂ t₁ t₂ : List Geran.Sub}
    (hs : ∀ x, x ∈ s₁ ↔ x ∈ s₂) (ht : ∀ y, y ∈ t₁ ↔ y ∈ t₂) :
    Geran.le s₁ t₁ = Geran.le s₂ t₂ := by
  rw [Bool.eq_iff_iff]
  simp only [Geran.le, List.all_eq_true, Bool.or_eq_true, List.any_eq_true]
  constructor
  · intro h a ha
    rcases h a ((hs a).mpr ha) with hz | ⟨b, hb, hd⟩
    · exact Or.inl hz
    · exact Or.inr ⟨b, (ht b).mp hb, hd⟩
  · intro h a ha
    rcases h a ((hs a).mp ha) with hz | ⟨b, hb, hd⟩
    · exact Or.inl hz
    · exact Or.inr ⟨b, (ht b).mpr hb, hd⟩

private theorem mem_foldl_decomposeAux (u : Level)
    (ih : ∀ path k acc s,
      s ∈ Geran.decomposeAux path k u acc ↔ s ∈ acc ∨ s ∈ Geran.decomposeAux path k u []) :
    ∀ (cs : List (List LevelParam)) (path : List LevelParam) (k : Nat)
      (acc : List Geran.Sub) (s : Geran.Sub),
      s ∈ cs.foldl (fun a c => Geran.decomposeAux (c ++ path) k u a) acc ↔
        s ∈ acc ∨ ∃ c ∈ cs, s ∈ Geran.decomposeAux (c ++ path) k u []
  | [], _, _, _, _ => by simp
  | c :: cs, path, k, acc, s => by
    rw [List.foldl_cons, mem_foldl_decomposeAux u ih cs path k _ s, ih (c ++ path) k acc s]
    simp only [List.mem_cons]
    constructor
    · rintro ((hs | hs) | ⟨c', hc', hs⟩)
      · exact Or.inl hs
      · exact Or.inr ⟨c, Or.inl rfl, hs⟩
      · exact Or.inr ⟨c', Or.inr hc', hs⟩
    · rintro (hs | ⟨c', rfl | hc', hs⟩)
      · exact Or.inl (Or.inl hs)
      · exact Or.inl (Or.inr hs)
      · exact Or.inr ⟨c', hc', hs⟩

private theorem mem_geranDecomposeAux :
    ∀ (l : Level) (path : List LevelParam) (k : Nat) (acc : List Geran.Sub) (s : Geran.Sub),
      s ∈ Geran.decomposeAux path k l acc ↔ s ∈ acc ∨ s ∈ Geran.decomposeAux path k l []
  | .zero, path, k, acc, s => by
    simp only [Geran.decomposeAux, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => h.elim (fun he => Or.inr he) Or.inl,
      fun h => h.elim Or.inr (fun he => Or.inl he)⟩
  | .succ u, path, k, acc, s => mem_geranDecomposeAux u path (k + 1) acc s
  | .max u v, path, k, acc, s => by
    simp only [Geran.decomposeAux]
    rw [mem_geranDecomposeAux v path k _ s, mem_geranDecomposeAux u path k acc s,
      mem_geranDecomposeAux v path k (Geran.decomposeAux path k u []) s]
    exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))
        (fun h2 => Or.inr (Or.inr h2)),
      fun h => h.elim (fun h1 => Or.inl (Or.inl h1))
        (fun h1 => h1.elim (fun h2 => Or.inl (Or.inr h2)) Or.inr)⟩
  | .imax u v, path, k, acc, s => by
    have ihu := mem_geranDecomposeAux u
    have ihv := mem_geranDecomposeAux v
    simp only [Geran.decomposeAux]
    rw [mem_foldl_decomposeAux u ihu (Geran.nzConds v) path k _ s,
      mem_foldl_decomposeAux u ihu (Geran.nzConds v) path k (Geran.decomposeAux path k v []) s,
      ihv path k acc s]
    exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))
        (fun h2 => Or.inr (Or.inr h2)),
      fun h => h.elim (fun h1 => Or.inl (Or.inl h1))
        (fun h1 => h1.elim (fun h2 => Or.inl (Or.inr h2)) Or.inr)⟩
  | .param x, path, k, acc, s => by
    simp only [Geran.decomposeAux]
    by_cases h : path.contains x = true
    · simp only [h, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun hm => hm.elim Or.inr Or.inl, fun hm => hm.elim Or.inr Or.inl⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun hm => hm.elim (fun h1 => Or.inr (Or.inl h1))
          (fun h1 => h1.elim (fun h2 => Or.inr (Or.inr h2)) Or.inl),
        fun hm => hm.elim (fun h1 => Or.inr (Or.inr h1))
          (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))⟩

private theorem mem_geranAddConstPaths (k : Nat) :
    ∀ (paths : List (List LevelParam)) (acc : List Geran.Sub) (s : Geran.Sub),
      s ∈ geranAddConstPaths k paths acc ↔ s ∈ acc ∨ ∃ p ∈ paths, s = .const p k
  | [], acc, s => by simp [geranAddConstPaths]
  | path :: paths, acc, s => by
    simp only [geranAddConstPaths, mem_geranAddConstPaths k paths _ s, List.mem_cons]
    constructor
    · rintro ((rfl | hs) | ⟨p, hp, rfl⟩)
      · exact Or.inr ⟨path, Or.inl rfl, rfl⟩
      · exact Or.inl hs
      · exact Or.inr ⟨p, Or.inr hp, rfl⟩
    · rintro (hs | ⟨p, rfl | hp, rfl⟩)
      · exact Or.inl (Or.inr hs)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨p, hp, rfl⟩

private theorem mem_geranAddParamPaths (x : LevelParam) (k : Nat) :
    ∀ (paths : List (List LevelParam)) (acc : List Geran.Sub) (s : Geran.Sub),
      s ∈ geranAddParamPaths x k paths acc ↔
        s ∈ acc ∨ ∃ p ∈ paths, s ∈ Geran.decomposeAux p k (.param x) []
  | [], acc, s => by simp [geranAddParamPaths]
  | path :: paths, acc, s => by
    simp only [geranAddParamPaths, mem_geranAddParamPaths x k paths _ s, natListContainsFO_eq,
      List.mem_cons]
    have hstep : s ∈ (if path.contains x then .var path x k :: acc
        else .var (x :: path) x k :: .const path k :: acc) ↔
        s ∈ acc ∨ s ∈ Geran.decomposeAux path k (.param x) [] := by
      simpa only [Geran.decomposeAux] using mem_geranDecomposeAux (.param x) path k acc s
    rw [hstep]
    constructor
    · rintro ((hs | hs) | ⟨p, hp, hs⟩)
      · exact Or.inl hs
      · exact Or.inr ⟨path, Or.inl rfl, hs⟩
      · exact Or.inr ⟨p, Or.inr hp, hs⟩
    · rintro (hs | ⟨p, rfl | hp, hs⟩)
      · exact Or.inl (Or.inl hs)
      · exact Or.inl (Or.inr hs)
      · exact Or.inr ⟨p, hp, hs⟩

private theorem mem_geranPrependConds (path : List LevelParam) :
    ∀ (cs acc : List (List LevelParam)) (q : List LevelParam),
      q ∈ geranPrependConds path cs acc ↔ q ∈ acc ∨ ∃ c ∈ cs, q = c ++ path
  | [], acc, q => by simp [geranPrependConds]
  | c :: cs, acc, q => by
    simp only [geranPrependConds, mem_geranPrependConds path cs _ q, List.mem_cons]
    constructor
    · rintro ((rfl | hq) | ⟨c', hc', rfl⟩)
      · exact Or.inr ⟨c, Or.inl rfl, rfl⟩
      · exact Or.inl hq
      · exact Or.inr ⟨c', Or.inr hc', rfl⟩
    · rintro (hq | ⟨c', rfl | hc', rfl⟩)
      · exact Or.inl (Or.inr hq)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨c', hc', rfl⟩

private theorem mem_geranCrossConds (cs : List (List LevelParam)) :
    ∀ (paths acc : List (List LevelParam)) (q : List LevelParam),
      q ∈ geranCrossConds cs paths acc ↔ q ∈ acc ∨ ∃ p ∈ paths, ∃ c ∈ cs, q = c ++ p
  | [], acc, q => by simp [geranCrossConds]
  | p :: ps, acc, q => by
    simp only [geranCrossConds, mem_geranCrossConds cs ps _ q, mem_geranPrependConds p cs acc q,
      List.mem_cons]
    constructor
    · rintro ((hq | ⟨c, hc, rfl⟩) | ⟨p', hp', c, hc, rfl⟩)
      · exact Or.inl hq
      · exact Or.inr ⟨p, Or.inl rfl, c, hc, rfl⟩
      · exact Or.inr ⟨p', Or.inr hp', c, hc, rfl⟩
    · rintro (hq | ⟨p', rfl | hp', c, hc, rfl⟩)
      · exact Or.inl (Or.inl hq)
      · exact Or.inl (Or.inr ⟨c, hc, rfl⟩)
      · exact Or.inr ⟨p', hp', c, hc, rfl⟩

private theorem mem_geranDecomposeAllFO :
    ∀ (l : Level) (k : Nat) (paths : List (List LevelParam)) (acc : List Geran.Sub) (s : Geran.Sub),
      s ∈ geranDecomposeAllFO k l paths acc ↔
        s ∈ acc ∨ ∃ p ∈ paths, s ∈ Geran.decomposeAux p k l []
  | .zero, k, paths, acc, s => by
    simpa only [geranDecomposeAllFO, Geran.decomposeAux, List.mem_cons, List.not_mem_nil, or_false]
      using mem_geranAddConstPaths k paths acc s
  | .succ u, k, paths, acc, s => mem_geranDecomposeAllFO u (k + 1) paths acc s
  | .max u v, k, paths, acc, s => by
    simp only [geranDecomposeAllFO]
    rw [mem_geranDecomposeAllFO v k paths _ s, mem_geranDecomposeAllFO u k paths acc s]
    constructor
    · rintro ((hs | ⟨p, hp, hu⟩) | ⟨p, hp, hv⟩)
      · exact Or.inl hs
      · refine Or.inr ⟨p, hp, ?_⟩
        rw [Geran.decomposeAux, mem_geranDecomposeAux v]
        exact Or.inl hu
      · refine Or.inr ⟨p, hp, ?_⟩
        rw [Geran.decomposeAux, mem_geranDecomposeAux v]
        exact Or.inr hv
    · rintro (hs | ⟨p, hp, huv⟩)
      · exact Or.inl (Or.inl hs)
      · rw [Geran.decomposeAux, mem_geranDecomposeAux v] at huv
        rcases huv with hu | hv
        · exact Or.inl (Or.inr ⟨p, hp, hu⟩)
        · exact Or.inr ⟨p, hp, hv⟩
  | .imax u v, k, paths, acc, s => by
    simp only [geranDecomposeAllFO]
    rw [mem_geranDecomposeAllFO u k _ _ s, mem_geranDecomposeAllFO v k paths acc s]
    constructor
    · rintro ((hs | ⟨p, hp, hv⟩) | ⟨q, hq, hu⟩)
      · exact Or.inl hs
      · refine Or.inr ⟨p, hp, ?_⟩
        rw [Geran.decomposeAux, mem_foldl_decomposeAux u (mem_geranDecomposeAux u)]
        exact Or.inl hv
      · rw [mem_geranCrossConds] at hq
        rcases hq with hnil | ⟨p, hp, c, hc, rfl⟩
        · exact nomatch hnil
        · refine Or.inr ⟨p, hp, ?_⟩
          rw [Geran.decomposeAux, mem_foldl_decomposeAux u (mem_geranDecomposeAux u)]
          exact Or.inr ⟨c, hc, hu⟩
    · rintro (hs | ⟨p, hp, huv⟩)
      · exact Or.inl (Or.inl hs)
      · rw [Geran.decomposeAux, mem_foldl_decomposeAux u (mem_geranDecomposeAux u)] at huv
        rcases huv with hv | ⟨c, hc, hu⟩
        · exact Or.inl (Or.inr ⟨p, hp, hv⟩)
        · refine Or.inr ⟨c ++ p, ?_, hu⟩
          rw [mem_geranCrossConds]
          exact Or.inr ⟨p, hp, c, hc, rfl⟩
  | .param x, k, paths, acc, s => mem_geranAddParamPaths x k paths acc s

theorem geranLeqFO_eq (l r : Level) (diff : Int) :
    geranLeqFO l r diff = Geran.leq l r diff := by
  unfold geranLeqFO Geran.leq
  have hmem : ∀ (u : Level) (k : Nat) (s : Geran.Sub),
      s ∈ geranDecomposeAllFO k u [[]] [] ↔ s ∈ Geran.decomposeAux [] k u [] := by
    intro u k s
    rw [mem_geranDecomposeAllFO]
    simp
  by_cases h : 0 ≤ diff
  · rw [if_pos h, if_pos h, geranLeFO_eq]
    exact geranLe_eq_of_mem_iff (hmem l 0) (hmem r diff.natAbs)
  · rw [if_neg h, if_neg h, geranLeFO_eq]
    exact geranLe_eq_of_mem_iff (hmem l diff.natAbs) (hmem r 0)

/-! ## Semantic soundness of `leqCorePure` and its mutual helpers -/

private def updF (φ : LevelParam → Nat) (p : LevelParam) (v : Nat) : LevelParam → Nat :=
  fun n => if p = n then v else φ n

private theorem eval_subst_single_f (φ : LevelParam → Nat) (p : LevelParam) (v l : Level) :
    eval φ (subst [p] [v] l) = eval (updF φ p (eval φ v)) l := by
  rw [eval_subst]
  have h : substFn φ [p] [v] = updF φ p (eval φ v) := by
    funext n; simp [substFn, updF]
  rw [h]

private theorem eval_imax_imax_f (φ : LevelParam → Nat) (a x y : Level) :
    eval φ (.imax a (.imax x y)) = eval φ (.max (.imax a y) (.imax x y)) := by
  simp only [eval]
  by_cases hy : eval φ y = 0 <;> by_cases hx : eval φ x = 0 <;> simp [hy, hx] <;> omega

private theorem eval_imax_max_f (φ : LevelParam → Nat) (a x y : Level) :
    eval φ (.imax a (.max x y)) = eval φ (.max (.imax a x) (.imax a y)) := by
  simp only [eval]
  by_cases hx : eval φ x = 0 <;> by_cases hy : eval φ y = 0 <;> simp [hx, hy] <;> omega

private theorem byCasesPure_sound {l r : Level} {diff : Int} {p : LevelParam}
    (h0 : Sem (simplify (subst [p] [.zero] l)) (simplify (subst [p] [.zero] r)) diff)
    (hs : Sem (simplify (subst [p] [.succ (.param p)] l))
      (simplify (subst [p] [.succ (.param p)] r)) diff) :
    Sem l r diff := by
  intro φ
  by_cases hp : φ p = 0
  · have h := h0 (updF φ p 0)
    rw [eval_simplify, eval_simplify, eval_subst_single_f, eval_subst_single_f] at h
    have hupd : updF (updF φ p 0) p (eval (updF φ p 0) .zero) = φ := by
      funext n; simp only [updF, eval]; split <;> simp_all
    rwa [hupd] at h
  · obtain ⟨k, hk⟩ : ∃ k, φ p = k + 1 := ⟨φ p - 1, by omega⟩
    have h := hs (updF φ p k)
    rw [eval_simplify, eval_simplify, eval_subst_single_f, eval_subst_single_f] at h
    have hupd : updF (updF φ p k) p (eval (updF φ p k) (.succ (.param p))) = φ := by
      funext n; simp only [updF, eval]; split <;> simp_all
    rwa [hupd] at h

private theorem leqCorePure_mutual_sound (fuel : Nat) :
    (∀ {l r : Level} {diff : Int}, leqCorePure fuel l r diff = some true → Sem l r diff) ∧
    (∀ {p : LevelParam} {l r : Level} {diff : Int},
      leqCoreByCases fuel p l r diff = some true → Sem l r diff) ∧
    (∀ {l x y : Level} {diff : Int},
      leqCoreRightImax fuel l x y diff = some true → Sem l (.imax x y) diff) ∧
    (∀ {a b r : Level} {diff : Int},
      leqCoreLeftImax fuel a b r diff = some true → Sem (.imax a b) r diff) ∧
    (∀ {a b x y : Level} {diff : Int},
      leqCoreImaxPair fuel a b x y diff = some true → Sem (.imax a b) (.imax x y) diff) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ h; unfold leqCorePure at h; exact nomatch h
    · intro _ _ _ _ h; unfold leqCoreByCases at h; exact nomatch h
    · intro _ _ _ _ h; unfold leqCoreRightImax at h; exact nomatch h
    · intro _ _ _ _ h; unfold leqCoreLeftImax at h; exact nomatch h
    · intro _ _ _ _ _ h; unfold leqCoreImaxPair at h; exact nomatch h
  | succ fuel ih =>
    obtain ⟨ihCore, ihBC, ihRight, ihLeft, ihPair⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro l r diff h
      unfold leqCorePure at h
      dsimp only at h
      have peelSem : ∀ (h' : Sem (peelSucc l 0).1 (peelSucc r 0).1
          (diff - ((peelSucc l 0).2 : Int) + ((peelSucc r 0).2 : Int))), Sem l r diff := by
        intro h' φ
        have hl := peelSucc_eval φ l 0
        have hr := peelSucc_eval φ r 0
        have hs := h' φ
        omega
      apply peelSem
      generalize (peelSucc l 0).1 = l' at h ⊢
      generalize (peelSucc r 0).1 = r' at h ⊢
      generalize (diff - ((peelSucc l 0).2 : Int) + ((peelSucc r 0).2 : Int)) = d at h ⊢
      by_cases h1 : (levelIsZeroLitFO l' && decide (d ≥ 0)) = true
      · simp only [Bool.and_eq_true, levelIsZeroLitFO_eq, decide_eq_true_eq] at h1
        obtain ⟨rfl, hd⟩ := h1
        intro φ; simp only [eval]; omega
      rw [if_neg h1] at h
      by_cases h2 : (levelIsZeroLitFO r' && decide (d < 0)) = true
      · rw [if_pos h2] at h; exact nomatch h
      rw [if_neg h2] at h
      cases l' with
      | zero =>
        cases r' with
        | zero | succ _ => exact nomatch h
        | param x =>
          simp only [Option.some.injEq, decide_eq_true_eq] at h
          intro φ; simp only [eval]; omega
        | max x y =>
          dsimp only at h
          cases hx : leqCorePure fuel .zero x d with
          | none => rw [hx] at h; exact nomatch h
          | some bx =>
            rw [hx] at h
            cases bx with
            | true => intro φ; have H := ihCore hx φ; simp only [eval] at H ⊢; omega
            | false => intro φ; have H := ihCore h φ; simp only [eval] at H ⊢; omega
        | imax x y => exact ihRight h
      | succ s =>
        cases r' with
        | zero | succ _ | max _ _ | param _ => exact nomatch h
        | imax x y => exact ihRight h
      | param a =>
        cases r' with
        | zero | succ _ => exact nomatch h
        | param x =>
          simp only [Option.some.injEq, Bool.and_eq_true, natBeq_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, hd⟩ := h
          intro φ; omega
        | max x y =>
          dsimp only at h
          cases hx : leqCorePure fuel (.param a) x d with
          | none => rw [hx] at h; exact nomatch h
          | some bx =>
            rw [hx] at h
            cases bx with
            | true => intro φ; have H := ihCore hx φ; simp only [eval] at H ⊢; omega
            | false =>
              cases hy : leqCorePure fuel (.param a) y d with
              | none => rw [hy] at h; exact nomatch h
              | some by_ =>
                rw [hy] at h
                cases by_ with
                | true => intro φ; have H := ihCore hy φ; simp only [eval] at H ⊢; omega
                | false =>
                  simp only [Option.some.injEq] at h
                  by_cases hwb : Geran.withinBudget (.param a) (.max x y) = true
                  · rw [if_pos hwb, geranLeqFO_eq] at h
                    intro φ
                    have H := Geran.leq_sound h φ
                    rw [eval_eq_levelEval, eval_eq_levelEval]; exact H
                  · rw [if_neg hwb] at h; exact nomatch h
        | imax x y => exact ihRight h
      | max a b =>
        dsimp only at h
        cases ha : leqCorePure fuel a r' d with
        | none => rw [ha] at h; exact nomatch h
        | some ba =>
          rw [ha] at h
          cases ba with
          | false => exact nomatch h
          | true =>
            intro φ
            have Ha := ihCore ha φ
            have Hb := ihCore h φ
            simp only [eval] at Ha Hb ⊢; omega
      | imax a b =>
        cases r' with
        | imax x y =>
          dsimp only at h
          by_cases hsame : (levelEqFO a x && levelEqFO b y && decide (d ≥ 0)) = true
          · simp only [Bool.and_eq_true, levelEqFO_eq, beq_iff_eq, decide_eq_true_eq] at hsame
            obtain ⟨⟨rfl, rfl⟩, hd⟩ := hsame
            intro φ; omega
          rw [if_neg hsame] at h
          exact ihPair h
        | zero | succ _ | max _ _ | param _ => exact ihLeft h
    · intro p l r diff h
      unfold leqCoreByCases at h
      simp only [levelSimplifyFO_eq, levelSubstFO_eq] at h
      cases h0 : leqCorePure fuel (simplify (subst [p] [.zero] l))
          (simplify (subst [p] [.zero] r)) diff with
      | none => rw [h0] at h; exact nomatch h
      | some b0 =>
        rw [h0] at h
        cases b0 with
        | false => exact nomatch h
        | true => exact byCasesPure_sound (ihCore h0) (ihCore h)
    · intro l x y diff h
      unfold leqCoreRightImax at h
      cases y with
      | zero | succ _ => exact nomatch h
      | param p => exact ihBC h
      | imax j k =>
        dsimp only at h
        intro φ; have H := ihCore h φ; rw [eval_imax_imax_f]; exact H
      | max j k =>
        simp only [levelSimplifyFO_eq] at h
        intro φ; have H := ihCore h φ; rw [eval_simplify] at H; rw [eval_imax_max_f]; exact H
    · intro a b r diff h
      unfold leqCoreLeftImax at h
      cases b with
      | zero | succ _ => exact nomatch h
      | param p => exact ihBC h
      | imax x₁ y₁ =>
        dsimp only at h
        intro φ; have H := ihCore h φ; rw [eval_imax_imax_f]; exact H
      | max x₁ y₁ =>
        simp only [levelSimplifyFO_eq] at h
        intro φ; have H := ihCore h φ; rw [eval_simplify] at H; rw [eval_imax_max_f]; exact H
    · intro a b x y diff h
      unfold leqCoreImaxPair at h
      cases b with
      | param p => exact ihBC h
      | zero => exact ihRight h
      | succ s => exact ihRight h
      | imax x₁ y₁ =>
        cases y with
        | param p => exact ihBC h
        | zero | succ _ | max _ _ | imax _ _ =>
          dsimp only at h
          intro φ; have H := ihCore h φ; rw [eval_imax_imax_f]; exact H
      | max x₁ y₁ =>
        cases y with
        | param p => exact ihBC h
        | zero | succ _ | max _ _ | imax _ _ =>
          simp only [levelSimplifyFO_eq] at h
          intro φ; have H := ihCore h φ; rw [eval_simplify] at H; rw [eval_imax_max_f]; exact H

/-- Soundness of `leqCorePure`: a `some true` verdict implies `eval φ l ≤ eval φ r + diff`
for every valuation `φ`. -/
theorem leqCorePure_sound {fuel : Nat} {l r : Level} {diff : Int}
    (h : leqCorePure fuel l r diff = some true) : Sem l r diff :=
  (leqCorePure_mutual_sound fuel).1 h

/-- Soundness of `leqPure`. -/
theorem leqPure_sound {fuel : Nat} {l r : Level}
    (h : leqPure fuel l r = some true) : ∀ φ : LevelParam → Nat, eval φ l ≤ eval φ r := by
  unfold leqPure at h
  simp only [levelSimplifyFO_eq] at h
  have hs := leqCorePure_sound h
  intro φ
  have H := hs φ
  rw [eval_simplify, eval_simplify] at H
  omega

/-- Soundness of `isEquivPure`. -/
theorem isEquivPure_sound {fuel : Nat} {l r : Level}
    (h : isEquivPure fuel l r = some true) : ∀ φ : LevelParam → Nat, eval φ l = eval φ r := by
  unfold isEquivPure at h
  simp only [levelEqFO_eq, levelSimplifyFO_eq] at h
  by_cases hbeq : (l == r) = true
  · obtain rfl := eq_of_beq hbeq
    intro φ; rfl
  rw [if_neg hbeq] at h
  by_cases hsbeq : (simplify l == simplify r) = true
  · have hseq := eq_of_beq hsbeq
    intro φ
    rw [← eval_simplify φ l, ← eval_simplify φ r, hseq]
  rw [if_neg hsbeq] at h
  cases hlr : leqCorePure fuel (simplify l) (simplify r) 0 with
  | none => rw [hlr] at h; exact nomatch h
  | some blr =>
    rw [hlr] at h
    cases blr with
    | false => exact nomatch h
    | true =>
      have h1 := leqCorePure_sound hlr
      have h2 := leqCorePure_sound h
      intro φ
      have H1 := h1 φ; have H2 := h2 φ
      rw [eval_simplify, eval_simplify] at H1 H2
      omega

/-- Soundness of zero-fuel `Level.isAlwaysZero`. -/
theorem isAlwaysZero_sound :
    ∀ {l : Level}, isAlwaysZero l = true → ∀ φ : LevelParam → Nat, eval φ l = 0
  | .zero, _, _ => rfl
  | .succ _, h, _ => nomatch h
  | .param _, h, _ => nomatch h
  | .max a b, h, φ => by
    obtain ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp h
    simp [eval, isAlwaysZero_sound ha φ, isAlwaysZero_sound hb φ]
  | .imax _ b, h, φ => by
    have h' : isAlwaysZero b = true := h
    have hb : eval φ b = 0 := isAlwaysZero_sound h' φ
    simp only [eval]
    rw [if_pos hb]

/-- Soundness of `isEquivPure fuel l .zero = some true`. -/
theorem isEquivPure_zero_sound {fuel : Nat} {l : Level}
    (h : isEquivPure fuel l .zero = some true) : ∀ φ : LevelParam → Nat, eval φ l = 0 := by
  intro φ
  simpa [eval] using isEquivPure_sound h φ

/-- Pointwise soundness of `isEquivListPure`, matching `Level.EvalEqList`. -/
theorem isEquivListPure_sound {fuel : Nat} :
    ∀ {ls rs : List Level},
      isEquivListPure fuel ls rs = some true →
      ∀ φ : LevelParam → Nat, EvalEqList φ ls rs
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | l :: ls, r :: rs, h, φ => by
    unfold isEquivListPure at h
    dsimp only at h
    cases h1 : isEquivPure fuel l r with
    | none => rw [h1] at h; exact nomatch h
    | some b1 =>
      rw [h1] at h
      cases b1 with
      | false => exact nomatch h
      | true => exact ⟨isEquivPure_sound h1 φ, isEquivListPure_sound h φ⟩

end Level

/-- `ProjEntry.fireOkPure` establishes `Rules.FireSem` (zero `HashMap`, zero fuel). -/
theorem fireOkPure_sem {fuel : Nat} {entry : ProjEntry md} {us : List Level}
    (h : entry.fireOkPure fuel us = true) : Rules.FireSem entry us := by
  intro hstruct
  unfold ProjEntry.fireOkPure at h
  simp only [levelSubstFO_eq] at h
  by_cases hnz : (!Nat.beq entry.structSort.evalOne 0) = true
  · have hne : entry.structSort.evalOne ≠ 0 := by
      intro hz; rw [hz] at hnz; simp at hnz
    have h0 := Level.isEquiv_sound hstruct (fun _ => 1)
    rw [← Level.evalOne_eq] at h0
    exact absurd h0 hne
  · rw [if_neg hnz] at h
    exact Level.isAlwaysZero_sound h

/-- `andRescueSlotsPure` establishes `Rules.AndRescueSlotsSem` under `EnvAgree`. -/
theorem andRescueSlotsPure_sem {fuel : Nat} {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) {ctor : Key md} {nP : Nat} {ust : List Level}
    (h : andRescueSlotsPure fuel final limit ctor nP ust = true) :
    Rules.AndRescueSlotsSem env ctor nP ust := by
  intro j hj
  unfold andRescueSlotsPure at h
  obtain ⟨h0, h1⟩ := Bool.and_eq_true _ _ |>.mp h
  have hslot : andRescueSlotOkPure fuel final limit ctor nP ust j = true := by
    cases j with
    | zero => exact h0
    | succ j' =>
      cases j' with
      | zero => exact h1
      | succ _ => omega
  unfold andRescueSlotOkPure at hslot
  rw [hag.findProj?_eq] at hslot
  cases hfp : env.findProj? andName j with
  | none => rw [hfp] at hslot; exact nomatch hslot
  | some e =>
    rw [hfp] at hslot
    simp only [Bool.and_eq_true, keyEqFO_eq, natBeq_eq_true, beq_iff_eq] at hslot
    obtain ⟨⟨⟨hc, hp⟩, hf⟩, hfire⟩ := hslot
    exact ⟨e, rfl, hc, hp, hf, fireOkPure_sem hfire⟩

end Ix.Kernel
