import IxCC.Rt.Proof.Block
import IxCC.Own.Semantics
import IxCC.Cfg.Semantics

/-!
# Fused-block and `Own.evalArgs` helpers (`IxCC.Rt.Proof.Fused`)

Factored out of `Rt.Proof.StepInstr` above `Rt.Proof.Block` so
`Cfg.Rc.Proof.Array.RawLower` does not depend on the immortal-heap simulation
chain (`StepInstr` / `StepFrame` / `Rel`).
-/

set_option autoImplicit false

namespace IxCC.Rt.Proof

open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- An instruction's operands are live. -/
theorem instr_live {T : Tables} {fd : Cfg.Fun} {i : Nat} {b : Cfg.Block} (hb : fd.blocks[i]? = some b)
    {pre is : List Cfg.Instr} {x : Nat} {r : Own.Rhs} (hpre : pre ++ Cfg.Instr.bind x r :: is = b.body) :
    ∀ y ∈ Cfg.Check.rhsVars r, ¬ Fused T fd y := by
  intro y hy hD
  apply (fused_once hD hb).1
  simp only [otherUses, List.mem_append, List.mem_flatMap]
  left
  exact ⟨.bind x r, by rw [← hpre]; simp, hy⟩

/-- The body's last instruction of a fused block is its comparison. -/
theorem fused_last {T : Tables} {uses : NatMap Nat} {b : Cfg.Block} {init : List Cfg.Instr} {c : Lir.Cond}
    {a a' : Fir.Arg} (hf : fusable T uses b = some (init, c, a, a')) {pre : List Cfg.Instr} {i : Cfg.Instr}
    (hpre : pre ++ [i] = b.body) :
    ∃ x op alts d, i = .bind x (.fir (.prim op [a, a'])) ∧ pre = init ∧ compareOf op = some c ∧
      b.term = .switch x alts d := by
  obtain ⟨x, op, alts, d, hbody, hc, ht, -⟩ := fusable_some hf
  rw [hbody] at hpre
  obtain ⟨h1, h2⟩ := List.append_inj' hpre rfl
  simp only [List.cons.injEq, and_true] at h2
  exact ⟨x, op, alts, d, h2, h1, hc, ht⟩

theorem evalArg_insert_irrel {ρ : Own.Env} {x : Nat} {v : Own.RVal} {a : Fir.Arg}
    (h : ∀ y ∈ Cfg.Check.argVars [a], y ≠ x) : Own.evalArg (ρ.insert x v) a = Own.evalArg ρ a := by
  cases a with
  | var y =>
    simp only [Own.evalArg, NatMap.get?_insert]
    rw [ite_eq_right (h y (by simp [Cfg.Check.argVars]))]
  | lit l => rfl
  | erased => rfl

theorem evalArgs_insert_irrel {ρ : Own.Env} {x : Nat} {v : Own.RVal} :
    ∀ {as : List Fir.Arg}, (∀ y ∈ Cfg.Check.argVars as, y ≠ x) →
      Own.evalArgs (ρ.insert x v) as = Own.evalArgs ρ as
  | [], _ => rfl
  | a :: as, h => by
    simp only [Own.evalArgs]
    rw [evalArg_insert_irrel (fun y hy => h y ?_), evalArgs_insert_irrel (fun y hy => h y ?_)]
    · cases a <;> simp_all [Cfg.Check.argVars]
    · cases a <;> simp_all [Cfg.Check.argVars]

theorem evalArgs_two {ρ : Own.Env} {a a' : Fir.Arg} {vs : List Own.RVal} (h : Own.evalArgs ρ [a, a'] = some vs) :
    ∃ va vb, vs = [va, vb] := by
  cases ha : Own.evalArg ρ a <;> cases hb : Own.evalArg ρ a' <;> simp [Own.evalArgs, ha, hb] at h
  exact ⟨_, _, h.symm⟩

/-- In a fused block past its comparison: Cfg's comparison of the operands
is the scrutinee's value. -/
def FusedDone (T : Tables) (fd : Cfg.Fun) (b : Cfg.Block) (fr : Cfg.Frame) : Prop :=
  ∀ init c a a', fusable T (useCounts fd) b = some (init, c, a, a') → fr.rest = [] →
    ∃ x op va vb v, b.body = init ++ [.bind x (.fir (.prim op [a, a']))] ∧
      Own.evalArgs fr.env [a, a'] = some [va, vb] ∧ Own.primResult (ownTables T) op [va, vb] = .ok v ∧
      fr.env.get? x = some v

end IxCC.Rt.Proof
