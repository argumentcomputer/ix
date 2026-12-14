import IxCC.Cfg.Rc.Proof.Array.CellsHeapRel
import IxCC.Cfg.Rc.Proof.Array.CellsStored
import IxCC.Cfg.Rc.Proof.NatCells.BoxGate

/-! # No register holds a big literal (`IxCC.Cfg.Rc.Proof.Array.Cells`)

On the cells route a literal from `2^63` on (`BigLit`) is the one value whose cell word may be a
static leaf cell (`CellWord`), outside every field word of the heap relation (`valueWord`). The
frame invariant `EnvNoBigLit`: no register outside the word-defined ones holds such a literal.
With it, and with no literal from `2^63` on among the operands themselves (the big-literal gate,
`NatCells.bigLitRefusal`), every value a step stores into heap fields has a word under the
address map (`storedNotBigLit_of_frame`, the committed premise `StoredNotBigLit`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord)

/-- **A literal from `2^63` on**: a natural with no immediate word. -/
def BigLit (v : Own.RVal) : Prop := ∃ n, v = .lit (.nat n) ∧ Own.natCellMin ≤ n

/-- **No register of `f` outside the word-defined ones (`W`) holds a big literal.** -/
def EnvNoBigLit (W : WordDefs.WordDefs) (f : Fir.FunId) (env : Own.Env) : Prop :=
  ∀ x v, env.get? x = some v → W.mem f x = false → ¬ BigLit v

theorem not_bigLit_of_lt {n : Nat} (h : n < 2 ^ 63) : ¬ BigLit (.lit (.nat n)) := by
  rintro ⟨m, hm, hge⟩
  cases hm
  exact absurd h (Nat.not_lt.mpr hge)

/-- A natural literal that is not a big literal has its immediate word. -/
theorem valueWord_lit_of_not_bigLit {addresses : AddressMap} {n : Nat}
    (h : ¬ BigLit (.lit (.nat n))) : ∃ w, valueWord addresses (.lit (.nat n)) = some w := by
  have hn : n < 2 ^ 63 := Nat.lt_of_not_le fun hge => h ⟨n, rfl, hge⟩
  exact ⟨_, ite_eq_left hn⟩

/-- A cell word of a value that is not a big literal is its `valueWord`. -/
theorem CellWord.valueWord_of_not_bigLit {addresses : AddressMap} {S : StaticSet}
    {v : Own.RVal} {w : Lir.Word} (h : CellWord addresses S v w) (hv : ¬ BigLit v) :
    valueWord addresses v = some w := by
  rcases h with h | ⟨n, rfl, hge, _⟩
  · exact h
  · exact absurd ⟨n, rfl, hge⟩ hv

namespace EnvNoBigLit

variable {W : WordDefs.WordDefs} {f : Fir.FunId}

theorem leaf : EnvNoBigLit W f .leaf := by
  intro x v hx
  simp [Src.NatMap.get?] at hx

/-- A binding keeps the invariant when its value is not a big literal or its register is
word-defined. -/
theorem insert {env : Own.Env} (h : EnvNoBigLit W f env) {x : Fir.Var} {v : Own.RVal}
    (hv : W.mem f x = false → ¬ BigLit v) : EnvNoBigLit W f (env.insert x v) := by
  intro y u hy hw
  rw [Src.NatMap.get?_insert] at hy
  split at hy
  · rename_i e
    subst e
    cases hy
    exact hv hw
  · exact h y u hy hw

/-- **Binding parameters** (`Own.bindAll`, a block's or an entry's) keeps the invariant when no
value passed to a parameter outside `W` is a big literal. -/
theorem of_bindParams :
    ∀ {env : Own.Env} {xs : List Fir.Var} {vs : List Own.RVal}, EnvNoBigLit W f env →
      (∀ x v, (x, v) ∈ xs.zip vs → W.mem f x = false → ¬ BigLit v) →
      EnvNoBigLit W f (Own.bindAll env xs vs)
  | _, [], _, h, _ => by simpa [Own.bindAll] using h
  | _, _ :: _, [], h, _ => by simpa [Own.bindAll] using h
  | _, x :: xs, v :: vs, h, hv => by
    simp only [Own.bindAll]
    exact of_bindParams (h.insert (hv x v (by simp)))
      (fun y u hm => hv y u (List.mem_cons_of_mem _ hm))

end EnvNoBigLit

/-- **Stored values have words.** In a frame of `f` related to the machine (`CellsEnvRel`) and
holding no big literal outside `W` (`EnvNoBigLit`), the values of operands `as` have words under
the address map (`StoredNotBigLit`) when: no operand is a fused register (`LiveArg`) or a
word-defined one (`WordOperand`; `NatCells.wordBoxingRefusal` refuses those at tagged
positions), no natural literal among them is from `2^63` on (`NatCells.bigLitRefusal`), and none
is a string literal. -/
theorem storedNotBigLit_of_frame {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {fd : Cfg.Fun} {addresses : AddressMap} {S : StaticSet} {bound : Nat} {fr : Cfg.Frame}
    {target : Lir.Env} (env : CellsEnvRel R W fd addresses S bound fr target)
    (nb : EnvNoBigLit W fr.fn fr.env) :
    ∀ {as : List Fir.Arg} {vs : List Own.RVal},
      (∀ a ∈ as, Rt.Proof.LiveArg (Rt.Proof.Fused R.base fd) a) →
      (∀ a ∈ as, ¬ NatCells.WordOperand W fr.fn a) →
      (∀ k, Fir.Arg.lit (.nat k) ∈ as → k < 2 ^ 63) →
      (∀ s, Fir.Arg.lit (.str s) ∉ as) →
      Own.evalArgs fr.env as = some vs → StoredNotBigLit addresses vs
  | [], vs, _, _, _, _, hvs => by
    simp only [Own.evalArgs, Option.some.injEq] at hvs
    subst hvs
    intro v hv
    cases hv
  | a :: as, vs, hlive, hword, hsmall, hstr, hvs => by
    simp only [Own.evalArgs] at hvs
    cases ha : Own.evalArg fr.env a with
    | none => simp [ha] at hvs
    | some v =>
      cases has : Own.evalArgs fr.env as with
      | none => simp [ha, has] at hvs
      | some vs' =>
        simp only [ha, has, Option.some.injEq] at hvs
        subst hvs
        have rest := storedNotBigLit_of_frame env nb (as := as)
          (fun a h => hlive a (List.mem_cons_of_mem _ h))
          (fun a h => hword a (List.mem_cons_of_mem _ h))
          (fun k h => hsmall k (List.mem_cons_of_mem _ h))
          (fun s h => hstr s (List.mem_cons_of_mem _ h)) has
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · cases a with
          | var y =>
            simp only [Own.evalArg] at ha
            have hw : W.mem fr.fn y = false := by
              cases hm : W.mem fr.fn y
              · rfl
              · exact absurd ⟨y, rfl, hm⟩ (hword _ List.mem_cons_self)
            have hnb := nb y u ha hw
            cases hwid : R.varWidth fr.fn y with
            | none =>
              have hD : ¬ OmitW (R.varWidth fr.fn) (Rt.Proof.Fused R.base fd) y := by
                rintro (hf | hr)
                · exact hlive _ List.mem_cons_self y rfl hf
                · rw [hwid] at hr
                  cases hr
              obtain ⟨w, hcw, _⟩ := env.words.word ha hD
              exact ⟨w, hcw.valueWord_of_not_bigLit hnb⟩
            | some wd =>
              obtain ⟨word, _, hraw⟩ := env.raws.word ha hwid
              obtain ⟨n, rfl, _, _⟩ := hraw.lit
              exact valueWord_lit_of_not_bigLit hnb
          | lit l =>
            simp only [Own.evalArg, Option.some.injEq] at ha
            subst ha
            cases l with
            | nat k =>
              exact valueWord_lit_of_not_bigLit
                (not_bigLit_of_lt (hsmall k List.mem_cons_self))
            | str s => exact absurd List.mem_cons_self (hstr s)
          | erased =>
            simp only [Own.evalArg, Option.some.injEq] at ha
            subst ha
            exact ⟨1, rfl⟩
        · exact rest u hu

end IxCC.Cfg.Rc.Proof.Array.Cells
