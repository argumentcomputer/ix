import IxCC.Fir.Semantics

/-! # FIR execution is independent of the table of public exports -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StructuredEntry

open IxCC.Fir (Program FunId)

private theorem evalRhs_withExports (P : Program) (es : List FunId)
    (ρ : Fir.Env) (r : Fir.Rhs) :
    Fir.evalRhs { P with exports := es } ρ r = Fir.evalRhs P ρ r := by
  cases r <;> rfl

private theorem eval_withExports (P : Program) (es : List FunId) :
    ∀ k : Nat,
      (∀ ρ J c, Fir.eval { P with exports := es } k ρ J c = Fir.eval P k ρ J c) ∧
      (∀ f vs, Fir.evalCall { P with exports := es } k f vs = Fir.evalCall P k f vs) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihK =>
    let P' : Program := { P with exports := es }
    have hCall : ∀ f vs, Fir.evalCall P' k f vs = Fir.evalCall P k f vs := by
      intro f vs
      have hfunEq : P'.fun? f = P.fun? f := rfl
      rw [Fir.evalCall.eq_def, Fir.evalCall.eq_def, hfunEq]
      cases P.fun? f with
      | none => rfl
      | some fd =>
        dsimp only
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          cases k with
          | zero => rfl
          | succ k' => exact (ihK k' (Nat.lt_succ_self k')).1 _ [] fd.body
        · simp only [hlen, ↓reduceIte]
    have hEvalM : ∀ m : Nat,
        (∀ ρ J c, c.size + Fir.jweight J ≤ m →
          Fir.eval P' k ρ J c = Fir.eval P k ρ J c) ∧
        (∀ ρ J key alts d,
          Fir.Code.altsSize alts + Fir.Code.optSize d + Fir.jweight J + 1 ≤ m →
          Fir.evalAlts P' k ρ J key alts d = Fir.evalAlts P k ρ J key alts d) := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun _ _ c hle => ?_, fun _ _ _ _ _ hle => by omega⟩
        have := Fir.Code.size_pos c
        omega
      | succ m ihM =>
        refine ⟨?_, ?_⟩
        · intro ρ J c hle
          cases c with
          | bind x r c' =>
            have hsz : c'.size + Fir.jweight J ≤ m := by
              simp only [Fir.Code.size] at hle; omega
            cases r with
            | call f as =>
              rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
              cases Fir.evalArgs ρ as with
              | none => rfl
              | some vs =>
                dsimp only
                rw [hCall f vs]
                cases Fir.evalCall P k f vs with
                | ok _ => exact ihM.1 _ J c' hsz
                | timeout | resource _ | trap | stuck => rfl
            | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
              rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
              rw [evalRhs_withExports P es]
              cases Fir.evalRhs P ρ _ with
              | ok _ => exact ihM.1 _ J c' hsz
              | timeout | resource _ | trap | stuck => rfl
          | jp j ps isRec b c' =>
            rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
            have hsz : c'.size +
                Fir.jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec } :: J) ≤ m := by
              simp only [Fir.Code.size, Fir.jweight, Fir.JEntry.weight,
                Bool.false_eq_true, ↓reduceIte] at hle ⊢
              omega
            exact ihM.1 ρ _ c' hsz
          | jmp j as =>
            cases hl : Fir.lookupJ j J with
            | none =>
              rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
              rw [hl]
            | some er =>
              rcases er with ⟨e, rest⟩
              rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
              rw [hl]
              cases Fir.evalArgs ρ as with
              | none => rfl
              | some vs =>
                dsimp only
                split
                · split
                  · cases k with
                    | zero => rfl
                    | succ k' => exact (ihK k' (Nat.lt_succ_self k')).1 _ _ e.body
                  · rename_i hnc
                    have hcf : e.charged = false := Bool.eq_false_iff.mpr hnc
                    have hw := Fir.lookupJ_weight j hl
                    have hsz : e.body.size + Fir.jweight (e.after rest) ≤ m := by
                      rw [Fir.JEntry.jweight_after]
                      simp only [Fir.JEntry.weight, hcf, Bool.false_eq_true, ↓reduceIte] at hw
                      simp only [Fir.Code.size] at hle; omega
                    exact ihM.1 _ _ e.body hsz
                · rfl
          | case x alts d =>
            rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only [P']
            cases ρ.get? x with
            | none => rfl
            | some v =>
              dsimp only
              cases v.asCtor P.known with
              | none => rfl
              | some kc =>
                exact ihM.2 ρ J kc.1 alts d (by simp only [Fir.Code.size] at hle; omega)
          | ret _ | trap =>
            rw [Fir.eval.eq_def, Fir.eval.eq_def]
          | tcall f as =>
            rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
            cases Fir.evalArgs ρ as with
            | none => rfl
            | some vs => exact hCall f vs
        · intro ρ J key alts d hle
          cases alts with
          | nil =>
            rw [Fir.evalAlts.eq_def, Fir.evalAlts.eq_def]; dsimp only
            cases d with
            | none => rfl
            | some c =>
              exact ihM.1 ρ J c (by
                simp only [Fir.Code.altsSize, Fir.Code.optSize] at hle; omega)
          | cons hd tl =>
            rcases hd with ⟨key', body⟩
            rw [Fir.evalAlts.eq_def, Fir.evalAlts.eq_def]; dsimp only
            split
            · exact ihM.1 ρ J body (by
                simp only [Fir.Code.altsSize] at hle; omega)
            · exact ihM.2 ρ J key tl d (by
                simp only [Fir.Code.altsSize] at hle
                have := Fir.Code.size_pos body; omega)
    exact ⟨fun ρ J c => (hEvalM (c.size + Fir.jweight J)).1 ρ J c (Nat.le_refl _), hCall⟩

/-- Changing externally visible roots preserves every internal FIR call, including fuel. -/
theorem run_withExports (P : Program) (es : List FunId)
    (k : Nat) (f : FunId) (args : List Fir.Val) :
    Fir.run { P with exports := es } k f args = Fir.run P k f args :=
  (eval_withExports P es k).2 f args

end IxCC.AiurBackend.StructuredEntry
