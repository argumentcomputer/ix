import IxCC.Shape.Src.Hook
import IxCC.Lam.Erase.Proof.WordArgs

/-! # Functional progress at a root with word parameters

`run_ok_vals` on the arguments `argValsW` builds: a `Nat` parameter gets the literal (shape
`nat`), a word parameter of width `w` gets the tower of its number, which is a value of shape
`word w` when the certificate has an entry for the width and the number is below the width's
size (`SigOk.words`). Inputs with a number at or above the size are outside these lemmas
(`ArgsFitW`). -/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Sem (Result Lang)
open IxCC.Lam.Erase.Proof (CheckedProgramW argValW argValsW ArgsFitW)
open IxCC.Shape (Shape arrows)

/-- The shape of a parameter of kind `t`. -/
def paramShape : Option Width → Shape
  | none => .nat
  | some w => .word w

/-- The parameter shapes of a list of kinds. -/
def paramShapes (ts : List (Option Width)) : List Shape :=
  ts.map paramShape

variable {p : Program} {sig : Sig}

/-- The arguments `argValsW` builds have the parameter shapes. -/
theorem valsOk_argValsW (hsig : SigOk p sig) :
    ∀ (ts : List (Option Width)) (ms : List Nat), ms.length = ts.length →
      (∀ w, some w ∈ ts → (sig.words w).isSome) → ArgsFitW ts ms →
      ValsOk p sig (argValsW p ts ms) (paramShapes ts)
  | [], [], _, _, _ => .nil
  | t :: ts, m :: ms, hl, hw, hr => by
    have hl' : ms.length = ts.length := by simpa using hl
    have hw' : ∀ w, some w ∈ ts → (sig.words w).isSome :=
      fun w h => hw w (List.mem_cons_of_mem _ h)
    cases t with
    | none =>
      exact .cons .lit (valsOk_argValsW hsig ts ms hl' hw' hr)
    | some w =>
      obtain ⟨hm, hr'⟩ := hr
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hw w (List.mem_cons_self ..))
      obtain ⟨v, hv, has, hok⟩ := hsig.words w d hd m hm
      have e : argValW p (some w) m = v := by simp only [argValW, hv]
      refine .cons ?_ (valsOk_argValsW hsig ts ms hl' hw' hr')
      show ValOk p sig (argValW p (some w) m) (.word w)
      rw [e]
      exact .word has hd hok

/-- **Functional progress at a root with word parameters**: under the certificate's signature,
a root of instance `arrows (paramShapes ts) ρ`, whose view accepts every value of shape `ρ`, goes
wrong at no clock on numbers of the parameters' count that fit their widths. -/
theorem neverWrongW_of_shape_view {src : Program} {ch : Src.Relevance.Checked}
    {params : Nat → List (Option Width)} {view : Nat → Option Sem.Obs → Option (Option Sem.Obs)}
    (hsig : SigOk src sig) {r : Nat} {addr : Ixon.Address} {c : CId}
    (hroot : src.roots[r]? = some (addr, c)) (ns : List Nat) (hlen : ns.length = (params r).length)
    (hw : ∀ w, some w ∈ params r → (sig.words w).isSome) (hfit : ArgsFitW (params r) ns)
    {ρ : Shape} (hc : sig.inst c [] (arrows (paramShapes (params r)) ρ))
    (hview : ∀ v, ValOk src sig v ρ → view r (Lang.obs (S := CheckedProgramW)
      ((IxCC.Lam.Erase.Input.ofProgram src ch, v) : Lang.Val CheckedProgramW)) ≠ none) (k : Nat) :
    ¬ (Lang.run (⟨⟨src, ch, params⟩, view⟩ : Sem.Viewed CheckedProgramW) (r, ns) k).GoesWrong := by
  rw [Sem.Viewed.run_goesWrong]
  have e : Lang.run (⟨src, ch, params⟩ : CheckedProgramW) (r, ns) k =
      (Src.run src k c (argValsW src (params r) ns)).map
        fun v => (IxCC.Lam.Erase.Input.ofProgram src ch, v) := by
    show IxCC.Lam.Erase.Proof.srcRunW _ _ _ = _
    unfold IxCC.Lam.Erase.Proof.srcRunW
    simp only [hroot]
  rcases run_ok_vals hsig _ _ (valsOk_argValsW hsig _ ns hlen hw hfit) hc k with hr | ⟨v, hr, hv⟩
  · rw [hr] at e
    rintro (hg | ⟨v', hv', -⟩)
    · rw [e] at hg; exact hg
    · rw [e] at hv'; cases hv'
  · rw [hr] at e
    rintro (hg | ⟨v', hv', hn⟩)
    · rw [e] at hg; exact hg
    · rw [e] at hv'
      cases hv'
      exact hview v hv hn

end IxCC.SrcShape
