import IxCC.Cfg.Rc.Proof.Array.CellsStepCall
import IxCC.Cfg.Rc.Proof.Array.CellsValue
import IxCC.Cfg.Rc.Proof.NatCells.BoxGate

/-! # The ranges of a call's operands and result (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`CellsCursor.step_call` excludes the non-heap stops of a call's code by `ArgsFit` (operands) and
`RetFit` (result). Both follow from the layout keeping a register raw only when `keepsRaw` holds at
its certified shape, and from the word-boxing check:

* `rawFit`: a value at a shape `keepsRaw sw` keeps, word-defined values being words, is a natural
  literal below `sw.size` (below `2^63` when not word-defined);
* `argsFit_of_get`: `ArgsFit` position by position;
* `retFit_of`: `RetFit` from the destination's and the callee's widths. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW

private theorem keepsRaw_fit {cert : Fir.Shape.ShapeCert} {H : Own.Heap true} {v : Own.RVal}
    {wv : Fir.Val} {σ : Shape.Shape} {w : Src.Width}
    (hk : Cfg.Rc.NatCells.keepsRaw w σ false = true) (hden : Own.Proof.Den H v wv)
    (hv : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ wv) :
    ∀ k, v.natIn H = some k → k < 2 ^ 63 := by
  intro k hk'
  simp only [Cfg.Rc.NatCells.keepsRaw, Bool.and_eq_true, Bool.or_false, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hk
  obtain ⟨hle, hw⟩ := hk
  obtain ⟨n, hn, hin, -⟩ := ValOk_of_den_natLt_cells hden hv hle
  rw [hin] at hk'
  cases hk'
  rcases hw with hw | hw
  · cases w with
    | w64 => exact absurd rfl hw
    | _ => exact Nat.lt_of_lt_of_le hn (by decide)
  · obtain ⟨m, hm, hin', -⟩ := ValOk_of_den_natLt_cells hden hv hw
    rw [hin] at hin'
    cases hin'
    exact hm

/-- **A value at a shape the layout keeps raw** at width `sw` is a natural literal below
`sw.size`, given that a word-defined one is a word; one not word-defined is below `2^63`. -/
theorem rawFit {cert : Fir.Shape.ShapeCert} {H : Own.Heap true} {v : Own.RVal} {w : Fir.Val}
    {σ : Shape.Shape} {sw : Src.Width} {word : Bool}
    (hk : Cfg.Rc.NatCells.keepsRaw sw σ word = true) (hden : Own.Proof.Den H v w)
    (hv : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ w)
    (hword : word = true → Cfg.Rc.NatCells.WordLits.IsWord v) :
    ∃ n, v = .lit (.nat n) ∧ n < sw.size ∧ (word = false → n < 2 ^ 63) := by
  have hle : σ.le (.natLt sw.size) = true := by
    simp only [Cfg.Rc.NatCells.keepsRaw, Bool.and_eq_true] at hk
    exact hk.1
  obtain ⟨n, hn, hin, hcase⟩ := ValOk_of_den_natLt_cells hden hv hle
  cases word with
  | true =>
    obtain ⟨m, -, rfl⟩ := hword rfl
    rcases hcase with h | ⟨-, l, -, -, h, -⟩
    · exact ⟨n, h, hn, fun h => by cases h⟩
    · cases h
  | false =>
    have h63 := keepsRaw_fit hk hden hv n hin
    rcases hcase with h | ⟨hge, -⟩
    · exact ⟨n, h, hn, fun _ => h63⟩
    · unfold Own.natCellMin at hge
      omega

/-- `ArgsFit` position by position (a position past `ws` is tagged). -/
theorem argsFit_of_get {R : Rt.NatCells.CellTables} {f : Fir.FunId} :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {vs : List Own.RVal},
      as.length = vs.length →
      (∀ i a v, as[i]? = some a → vs[i]? = some v → ArgFit R f (ws.getD i none) a v) →
      ArgsFit R f ws as vs
  | ws, [], [], _, _ => .nil ws
  | _, [], _ :: _, h, _ => by simp at h
  | _, _ :: _, [], h, _ => by simp at h
  | ws, a :: as, v :: vs, h, hi => by
    refine .cons ?_ (argsFit_of_get (by simpa using h) fun i a' v' ha hv => ?_)
    · have := hi 0 a v rfl rfl
      cases ws <;> simpa using this
    · have := hi (i + 1) a' v' (by simpa using ha) (by simpa using hv)
      cases ws <;> simpa using this

/-- **`RetFit` from the layout**: a raw destination (`hx`: `keepsRaw` at its shape, `vx` the
result's certified shape there, a word-defined destination receiving a word); a tagged destination
of a raw `.w64` result (`hg`: `keepsRaw` at the callee's result shape, which the word-boxing check
makes not word-defined). -/
theorem retFit_of {cert : Fir.Shape.ShapeCert} {H : Own.Heap true} {res : Own.RVal}
    {w : Fir.Val} (hden : Own.Proof.Den H res w) {wx wg : Option Src.Width}
    {σx σg : Shape.Shape} {wordX wordG : Bool}
    (hx : ∀ sw, wx = some sw → Cfg.Rc.NatCells.keepsRaw sw σx wordX = true)
    (vx : Fir.Shape.ValOk cert Fir.Shape.arrEnc σx w)
    (wordRes : wordX = true → Cfg.Rc.NatCells.WordLits.IsWord res)
    (hg : ∀ sw, wg = some sw → Cfg.Rc.NatCells.keepsRaw sw σg wordG = true)
    (vg : Fir.Shape.ValOk cert Fir.Shape.arrEnc σg w)
    (box : wx = none → wordG = false) :
    RetFit wx wg res := by
  cases wx with
  | some sw =>
    obtain ⟨n, rfl, hn, -⟩ := rawFit (hx sw rfl) hden vx wordRes
    exact ⟨n, rfl, hn⟩
  | none =>
    cases wg with
    | none => trivial
    | some sg =>
      cases sg with
      | w64 =>
        have hb := box rfl
        obtain ⟨n, rfl, -, h63⟩ := rawFit (hg .w64 rfl) hden vg (fun h => by rw [hb] at h; cases h)
        exact ⟨n, rfl, h63 hb⟩
      | _ => trivial

end IxCC.Cfg.Rc.Proof.Array.Cells
