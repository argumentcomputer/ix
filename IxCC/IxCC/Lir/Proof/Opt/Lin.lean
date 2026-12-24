import IxCC.Lir.Opt.Lin
import IxCC.Lir.Proof.Opt.Arith

/-!
# Soundness of the difference-bound decision procedure (`linCond_sound`)

Every constraint `linEdges` builds holds (`LinEdge.Ok`) whenever the facts hold and the query's
two sides evaluate; the walk keeps the invariant that each recorded bound `(n, d)` satisfies
`a ≤ n + d`; so a recorded bound on `b` is a true inequality between the values of `a` and `b`.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (Cond Width Word Env)

/-- Constraint `e` holds: both ends evaluate and `u ≤ v + c`. -/
def LinEdge.Ok (ρ : Env) (ctx : Word) (snaps : MemSnaps) (e : LinEdge) : Prop :=
  ∃ vu vv : Word, e.u.eval ρ ctx snaps = some vu ∧ e.v.eval ρ ctx snaps = some vv ∧
    (vu.toNat : Int) ≤ vv.toNat + e.c

/-- Every recorded bound `(n, d)` has `n` evaluating to some `vn` with `va ≤ vn + d`. -/
def LinDistOk (ρ : Env) (ctx : Word) (snaps : MemSnaps) (va : Word)
    (dist : List (SymExpr × Int)) : Prop :=
  ∀ p ∈ dist, ∃ vn : Word, p.1.eval ρ ctx snaps = some vn ∧ (va.toNat : Int) ≤ vn.toNat + p.2

private theorem holds_ult (a b : Word) : Cond.ult.holds .w64 a b = decide (a.toNat < b.toNat) := by
  simp [Cond.holds, X86.Encode.truncate64, UInt64.lt_iff_toNat_lt]

private theorem holds_ule (a b : Word) : Cond.ule.holds .w64 a b = decide (a.toNat ≤ b.toNat) := by
  simp [Cond.holds, X86.Encode.truncate64, UInt64.le_iff_toNat_le]

private theorem holds_ugt (a b : Word) : Cond.ugt.holds .w64 a b = decide (b.toNat < a.toNat) := by
  simp [Cond.holds, X86.Encode.truncate64, UInt64.lt_iff_toNat_lt]

private theorem holds_uge (a b : Word) : Cond.uge.holds .w64 a b = decide (b.toNat ≤ a.toNat) := by
  simp [Cond.holds, X86.Encode.truncate64, UInt64.le_iff_toNat_le]

private theorem holds_eq (a b : Word) : Cond.eq.holds .w64 a b = decide (a.toNat = b.toNat) := by
  by_cases h : a = b <;> simp [Cond.holds, X86.Encode.truncate64, UInt64.toNat_inj, h]

private theorem holds_ne (a b : Word) : Cond.ne.holds .w64 a b = !decide (a.toNat = b.toNat) := by
  by_cases h : a = b <;> simp [Cond.holds, X86.Encode.truncate64, UInt64.toNat_inj, h]

theorem linFactEdges_ok {ρ : Env} {ctx : Word} {snaps : MemSnaps} {f : PFact}
    (hf : f.Holds ρ ctx snaps) : ∀ e ∈ linFactEdges f, e.Ok ρ ctx snaps := by
  rcases f with ⟨cond, width, lhs, rhs, result⟩
  obtain ⟨v1, v2, h1, h2, hc⟩ := hf
  simp only at h1 h2 hc
  intro e he
  cases width <;> simp [linFactEdges] at he
  cases cond <;> cases result <;> simp at he <;>
    simp [holds_ult, holds_ule, holds_ugt, holds_uge, holds_eq, holds_ne] at hc
  all_goals
    first
    | (subst he
       first
       | exact ⟨v1, v2, h1, h2, by dsimp only; omega⟩
       | exact ⟨v2, v1, h2, h1, by dsimp only; omega⟩)
    | (rcases he with rfl | rfl
       · exact ⟨v1, v2, h1, h2, by dsimp only; omega⟩
       · exact ⟨v2, v1, h2, h1, by dsimp only; omega⟩)

theorem linRangeEdges_ok {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) {e : SymExpr} {v : Word}
    (hv : e.eval ρ ctx snaps = some v) : ∀ x ∈ linRangeEdges facts e, x.Ok ρ ctx snaps := by
  have hc := rangeOf_sound hfacts hv
  unfold URange.Contains at hc
  have h0 : (0 : Word).toNat = 0 := rfl
  intro x hx
  unfold linRangeEdges at hx
  dsimp only at hx
  split at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨v, 0, hv, rfl, by dsimp only; omega⟩
    · exact ⟨0, v, rfl, hv, by dsimp only; omega⟩
  · simp at hx

private theorem eval_add_imm {ρ : Env} {ctx : Word} {snaps : MemSnaps} {y : SymExpr} {k v : Word}
    (h : (SymExpr.bin .add .w64 y (.imm k)).eval ρ ctx snaps = some v) :
    ∃ vy, y.eval ρ ctx snaps = some vy ∧ v = vy + k := by
  cases hy : y.eval ρ ctx snaps with
  | none => simp [SymExpr.eval, hy] at h
  | some vy =>
      refine ⟨vy, rfl, ?_⟩
      simp [SymExpr.eval, hy, BinOp.eval, X86.Encode.truncate64] at h
      exact h.symm

theorem linOffsetEdges_ok {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) {e : SymExpr} {v : Word}
    (hv : e.eval ρ ctx snaps = some v) : ∀ x ∈ linOffsetEdges facts e, x.Ok ρ ctx snaps := by
  intro x hx
  unfold linOffsetEdges at hx
  split at hx
  · rename_i y k
    dsimp only at hx
    obtain ⟨vy, hy, rfl⟩ := eval_add_imm hv
    have hc := rangeOf_sound hfacts hy
    unfold URange.Contains at hc
    have hlt := UInt64.toNat_lt vy
    have hklt := UInt64.toNat_lt k
    have hsum : (vy + k).toNat = (vy.toNat + k.toNat) % 2 ^ 64 := UInt64.toNat_add vy k
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨_, _, hv, hy, by dsimp only; omega⟩
      · exact ⟨_, _, hy, hv, by dsimp only; omega⟩
    · split at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨_, _, hv, hy, by dsimp only; omega⟩
        · exact ⟨_, _, hy, hv, by dsimp only; omega⟩
      · simp at hx
  · simp at hx

theorem linNodeEdges_ok {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) {e : SymExpr} {v : Word}
    (hv : e.eval ρ ctx snaps = some v) : ∀ x ∈ linNodeEdges facts e, x.Ok ρ ctx snaps := by
  intro x hx
  unfold linNodeEdges at hx
  simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact linRangeEdges_ok hfacts hv x hx
  · exact linOffsetEdges_ok hfacts hv x hx
  · split at hx
    · rename_i y k
      obtain ⟨vy, hy, _⟩ := eval_add_imm hv
      exact linRangeEdges_ok hfacts hy x hx
    · simp at hx

theorem linFacts_mem {facts : List PFact} {f : PFact} (hf : f ∈ linFacts facts) : f ∈ facts :=
  (List.mem_filter.mp (List.mem_of_mem_take hf)).1

theorem linEdges_ok {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) {a b : SymExpr} {va vb : Word}
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    ∀ x ∈ linEdges facts a b, x.Ok ρ ctx snaps := by
  intro x hx
  unfold linEdges at hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨f, hf, hxf⟩ := List.mem_flatMap.mp hx
    exact linFactEdges_ok (hfacts f (linFacts_mem hf)) x hxf
  · obtain ⟨n, hn, hxn⟩ := List.mem_flatMap.mp hx
    have hev : ∃ vn, n.eval ρ ctx snaps = some vn := by
      rcases List.mem_cons.mp hn with rfl | hn
      · exact ⟨va, ha⟩
      rcases List.mem_cons.mp hn with rfl | hn
      · exact ⟨vb, hb⟩
      obtain ⟨f, hf, hnf⟩ := List.mem_flatMap.mp hn
      obtain ⟨v1, v2, h1, h2, _⟩ := hfacts f (linFacts_mem hf)
      rcases List.mem_cons.mp hnf with rfl | hnf
      · exact ⟨v1, h1⟩
      rcases List.mem_cons.mp hnf with rfl | hnf
      · exact ⟨v2, h2⟩
      cases hnf
    obtain ⟨vn, hvn⟩ := hev
    exact linNodeEdges_ok hfacts hvn x hxn

theorem linGet_mem {n : SymExpr} :
    ∀ {dist : List (SymExpr × Int)} {d : Int}, linGet n dist = some d → (n, d) ∈ dist
  | [], _, h => by simp [linGet] at h
  | (m, d') :: rest, d, h => by
      unfold linGet at h
      split at h
      · rename_i hm
        simp only [beq_iff_eq] at hm
        cases h; subst hm; simp
      · exact List.mem_cons_of_mem _ (linGet_mem h)

theorem linRelax_ok {ρ : Env} {ctx : Word} {snaps : MemSnaps} {va : Word}
    {dist : List (SymExpr × Int)} {e : LinEdge}
    (hd : LinDistOk ρ ctx snaps va dist) (he : e.Ok ρ ctx snaps) :
    LinDistOk ρ ctx snaps va (linRelax dist e) := by
  unfold linRelax
  split
  · exact hd
  · rename_i d hu
    have hnew : ∃ vn : Word, e.v.eval ρ ctx snaps = some vn ∧
        (va.toNat : Int) ≤ vn.toNat + (d + e.c) := by
      obtain ⟨vn, hvn, hle⟩ := hd _ (linGet_mem hu)
      obtain ⟨vu, vv, hvu, hvv, hc⟩ := he
      rw [hvn] at hvu
      cases hvu
      exact ⟨vv, hvv, by dsimp only at hle; omega⟩
    have hcons : LinDistOk ρ ctx snaps va ((e.v, d + e.c) :: dist) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hnew
      · exact hd p hp
    split
    · split
      · exact hd
      · exact hcons
    · exact hcons

theorem linFold_ok {ρ : Env} {ctx : Word} {snaps : MemSnaps} {va : Word} :
    ∀ {es : List LinEdge}, (∀ e ∈ es, e.Ok ρ ctx snaps) →
    ∀ {dist : List (SymExpr × Int)}, LinDistOk ρ ctx snaps va dist →
      LinDistOk ρ ctx snaps va (es.foldl linRelax dist)
  | [], _, _, hd => hd
  | e :: _, hes, _, hd =>
      linFold_ok (fun x hx => hes x (List.mem_cons_of_mem _ hx))
        (linRelax_ok hd (hes e List.mem_cons_self))

theorem linWalk_ok {ρ : Env} {ctx : Word} {snaps : MemSnaps} {va : Word} {es : List LinEdge}
    (hes : ∀ e ∈ es, e.Ok ρ ctx snaps) :
    ∀ (n : Nat) {dist : List (SymExpr × Int)}, LinDistOk ρ ctx snaps va dist →
      LinDistOk ρ ctx snaps va (linWalk n es dist)
  | 0, _, hd => hd
  | n + 1, _, hd => linWalk_ok hes n (linFold_ok hes hd)

theorem linBound_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) {a b : SymExpr} {va vb : Word} {d : Int}
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb)
    (h : linBound facts a b = some d) : (va.toNat : Int) ≤ vb.toNat + d := by
  unfold linBound at h
  have hd0 : LinDistOk ρ ctx snaps va [(a, 0)] := by
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨va, ha, by show (va.toNat : Int) ≤ va.toNat + 0; omega⟩
  obtain ⟨vn, hvn, hle⟩ := linWalk_ok (linEdges_ok hfacts ha hb) linRounds hd0 _ (linGet_mem h)
  rw [hb] at hvn
  cases hvn
  exact hle

theorem linLe_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) {x y : SymExpr} {vx vy : Word} {k : Int}
    (h : linLe facts x y k = true)
    (hx : x.eval ρ ctx snaps = some vx) (hy : y.eval ρ ctx snaps = some vy) :
    (vx.toNat : Int) ≤ vy.toNat + k := by
  unfold linLe at h
  split at h
  · rename_i d hd
    have := linBound_sound hfacts hx hy hd
    have hdk : d ≤ k := of_decide_eq_true h
    omega
  · cases h

/-- **Soundness of `linCond`**: a decided unsigned 64-bit order holds of the values. -/
theorem linCond_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) {c : Cond} {a b : SymExpr} {va vb : Word} {r : Bool}
    (h : linCond facts c a b = some r)
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    c.holds .w64 va vb = r := by
  unfold linCond at h
  split at h
  · cases h
  · cases c
    case ult =>
      dsimp only at h
      split at h
      · rename_i h1; cases h; have := linLe_sound hfacts h1 ha hb; simp [holds_ult]; omega
      · split at h
        · rename_i h2; cases h; have := linLe_sound hfacts h2 hb ha; simp [holds_ult]; omega
        · cases h
    case ule =>
      dsimp only at h
      split at h
      · rename_i h1; cases h; have := linLe_sound hfacts h1 ha hb; simp [holds_ule]; omega
      · split at h
        · rename_i h2; cases h; have := linLe_sound hfacts h2 hb ha; simp [holds_ule]; omega
        · cases h
    case ugt =>
      dsimp only at h
      split at h
      · rename_i h1; cases h; have := linLe_sound hfacts h1 hb ha; simp [holds_ugt]; omega
      · split at h
        · rename_i h2; cases h; have := linLe_sound hfacts h2 ha hb; simp [holds_ugt]; omega
        · cases h
    case uge =>
      dsimp only at h
      split at h
      · rename_i h1; cases h; have := linLe_sound hfacts h1 hb ha; simp [holds_uge]; omega
      · split at h
        · rename_i h2; cases h; have := linLe_sound hfacts h2 ha hb; simp [holds_uge]; omega
        · cases h
    all_goals cases h

end IxCC.Lir.Opt
