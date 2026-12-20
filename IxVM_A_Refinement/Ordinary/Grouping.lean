import IxVM_A_Refinement.Ordinary.ReturnHead

namespace IxVM_A.Ordinary.Declared

open IxVM.Refinement.Core (KKey KExpr)
open Ix.Kernel

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

private theorem erasedApp {a b : KExpr} (eq : a.eraseMeta = b.eraseMeta) :
    ∀ k us, a.getAppFn = .const k us → b.getAppFn = .const k us := by
  induction a generalizing b with
  | app f x ih _ =>
    cases b <;> simp only [Expr.eraseMeta] at eq <;> try contradiction
    injection eq with h _
    simp only [Expr.getAppFn]
    exact ih h
  | const k us =>
    cases b <;> simp only [Expr.eraseMeta] at eq <;> try contradiction
    cases eq
    exact fun _ _ h => h
  | _ => intro k us head; simp [Expr.getAppFn] at head

theorem Returns.transfer {a b : KExpr} {k : KKey} {nl n : Nat}
    (same : a.eraseMeta = b.eraseMeta) (returned : Returns n a k nl) : Returns n b k nl := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨_, _, h, head⟩ := returned
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2] at head
    exact ⟨[], b, rfl, erasedApp same _ _ head⟩
  | succ n ih =>
    obtain ⟨_, _, strip, head⟩ := returned
    cases a <;> simp only [Expr.stripPis] at strip <;> try contradiction
    obtain ⟨⟨_, _⟩, rest, eq⟩ := Option.map_eq_some_iff.mp strip
    obtain ⟨_, rfl⟩ := Prod.mk.inj eq
    cases b <;> simp only [Expr.eraseMeta] at same <;> try contradiction
    injection same with _ body _
    obtain ⟨bs, value, ok, parent⟩ := ih body ⟨_, _, rest, head⟩
    exact ⟨_, value, by rw [Expr.stripPis, ok]; rfl, parent⟩

private theorem position {xs : List KKey} (distinct : xs.Nodup)
    {i : Nat} {k : KKey} (hit : xs[i]? = some k) :
    xs.findIdx? (· == k) = some i := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp distinct
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hit
      subst x
      simp [List.findIdx?_cons]
    | succ i =>
      rw [List.getElem?_cons_succ] at hit
      have other : x ≠ k := fun eq => fresh (eq.symm ▸ List.mem_of_getElem? hit)
      simp [List.findIdx?_cons, other, ih nd hit]

theorem Returns.member {type : KExpr} {key : KKey} {params fields nl i : Nat}
    {names : List KKey} {cv : CVal} (distinct : names.Nodup) (hit : names[i]? = some key)
    (returned : Returns (params + fields) type key nl) (declared : cv.type = type) :
    ctorMember? names (List.range nl) params (cv, fields) = some i := by
  obtain ⟨bs, body, strip, head⟩ := returned
  simp only [ctorMember?, declared, strip, head, memberIdxAt?, beq_self_eq_true, ↓reduceIte]
  exact position distinct hit

end IxVM_A.Ordinary.Declared
