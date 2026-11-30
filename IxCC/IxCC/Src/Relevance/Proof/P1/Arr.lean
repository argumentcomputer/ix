import IxCC.Src.Relevance.Proof.P1.Delta
import IxCC.Src.Proof.ArrayFire

/-! # P1, relevance preservation: F6a (lane `src-prims`)

F6a forces the arguments at the bound constant's value positions, refuses a marker among them and
among the elements it reads, and returns the primitive's result in its family's value model
(`Program.arrValue_ok`). Its precondition gives each forced slot `LiveSlot` or a marker (a marker
only where the head ignores the position, `FireOk.live`). Its result is `Live` and `Whole`
(`case_arr`): by `Program.arrValue_keeps` at `Live ∧ Whole`, since a literal is, a constructor
value of `Live`, `Whole` fields is, and every field of a `Live` constructor value that is not a
marker is (`live_field`). No canonical fact about the tower's
constructors is needed: F6a never reads or builds a marker as an element. -/

set_option autoImplicit false

namespace IxCC.Src.Relevance.Proof.P1

open IxCC.Src
open Check Check.Canonical

variable {p : Program} {ann : Ann} {ch : Checked}

/-- A field of a `Live` constructor value that is not a marker is `Live` and `Whole`. -/
theorem live_field {c : CId} {ls : Levels} {ps : List Slot} {fs : List Value} {i : Nat}
    {x : Value} (h : Live p ann ch (.con c ls ps fs)) (hi : fs[i]? = some x)
    (hx : x.isIrr = false) : Live p ann ch x ∧ Whole p x := by
  cases h with
  | con hfs hwhole _ => exact ⟨hfs i x hi (.inr hx), hwhole i x hi⟩

/-- A special head `.arr c' b` is the one δ makes for a constant `c` only where `c`'s table entry
binds `b`. -/
theorem specialHead?_arr {c c' : CId} {b : ArrConst} (h : specialHead? p c = some (.arr c' b)) :
    ∃ thm, p.table.resolveOf c = some (.arr b thm) := by
  unfold specialHead? at h
  cases hr : p.table.resolveOf c with
  | none =>
    rw [hr] at h
    dsimp only at h
    split at h <;> cases h
  | some r =>
    rw [hr] at h
    cases r with
    | arr b' thm => cases h; exact ⟨thm, rfl⟩
    | _ => cases h

/-- At the `limbs` family F6a builds word towers (`toLimbs`'s limbs): they are `Live` and `Whole`,
the head's constant being reached with an entry that builds word towers (`live_mkWord`). -/
theorem arr_tower_live (hf : Facts p ann ch) {ls : Levels} {c : CId} {b : ArrConst}
    (hseen : HeadSeen p ch ls (.arr c b)) :
    b.family = .limbs → ∀ n t, p.mkWord? .w64 n = some t → Live p ann ch t ∧ Whole p t := by
  intro hfam n t hm
  obtain ⟨hsp, q, -, hq⟩ := hseen.1 c rfl
  obtain ⟨thm, hres⟩ := specialHead?_arr hsp
  exact live_mkWord hf (hf.reached (c, q) hq) hres (by simp [buildsWords, hfam]) .w64 n t hm

/-- F6a: the forced slots are `LiveSlot` or markers, and the result is `Live` and `Whole`. -/
theorem case_arr : CaseArr p ann ch := by
  intro k c b ls args hf hs hpre hcoh ih
  have hfire : FireOk p ann ch (.arr c b) ls args := hpre
  have hslots : ∀ s ∈ pickArgs b.vals args, LiveSlot p ann ch s ∨ MarkerSlot s := by
    intro s hs'
    simp only [pickArgs, List.mem_map] at hs'
    obtain ⟨i, hi, rfl⟩ := hs'
    have hlt : i < args.length := by
      rw [hfire.arity]
      exact b.vals_lt i hi
    have hget : args[i]? = some (args.getD i default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rfl
    by_cases hm : MarkerSlot (args.getD i default)
    · exact .inr hm
    · exact .inl (hfire.live i _ hget fun hh => hm hh.2)
  refine ⟨fun v hv => ?_, fun c' hst _ => ?_⟩
  · rw [fire_arr] at hv
    obtain ⟨vs, hvs, hv⟩ := bind_ok_inv hv
    have hpost := (ih _ (.single Step.arrArgs) hslots).1 vs hvs
    exact Program.arrValue_keeps (P := fun x => Live p ann ch x ∧ Whole p x)
      (fun _ _ _ _ hfs => ⟨live_con_of_fields hfs, whole_con⟩)
      (fun _ _ _ _ _ hv hmem hirr => by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
        exact live_field hv.1 hi hirr)
      (fun n => ⟨.lit n, whole_lit⟩) (arr_tower_live hf hfire.inst)
      (fun x hx hirr => ⟨(hpost x hx).1 hirr, (hpost x hx).2⟩) hv
  · cases hst with
    | arrArgs => exact hslots

end IxCC.Src.Relevance.Proof.P1
