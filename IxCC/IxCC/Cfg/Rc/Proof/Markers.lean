import IxCC.Cfg.Rc.Markers
import IxCC.Src.Proof.NatMap

set_option autoImplicit false
namespace IxCC.Cfg.Rc


theorem decode_marker (limit slot : Nat) (a : Action) : decode limit (marker limit slot a) = some (slot, a) := by
  cases a <;> simp [decode, marker]

theorem reserved_marker (limit slot : Nat) (a : Action) : reserved limit (marker limit slot a) = true := by
  cases a <;> simp [reserved, marker]

theorem isReuseOp_marker (limit slot : Nat) (a : Action) : isReuseOp limit (marker limit slot a) = false := by
  cases a <;> simp [isReuseOp, marker] <;> omega

theorem reserved_resetMarker (limit slotReg x ctorIdx mask : Nat) (uniq : Bool) :
    reserved limit (resetMarker limit slotReg x ctorIdx mask uniq) = false := by
  simp [reserved, resetMarker]

theorem reserved_reuseMarker (limit dst slotReg ctorIdx : Nat) (uniq : Bool) (args : List Fir.Arg) :
    reserved limit (reuseMarker limit dst slotReg ctorIdx uniq args) = false := by
  simp [reserved, reuseMarker]

theorem isReuseOp_resetMarker (limit slotReg x ctorIdx mask : Nat) (uniq : Bool) :
    isReuseOp limit (resetMarker limit slotReg x ctorIdx mask uniq) = true := by
  simp [isReuseOp, resetMarker]

theorem isReuseOp_reuseMarker (limit dst slotReg ctorIdx : Nat) (uniq : Bool) (args : List Fir.Arg) :
    isReuseOp limit (reuseMarker limit dst slotReg ctorIdx uniq args) = true := by
  simp [isReuseOp, reuseMarker]

theorem decodeReset_resetMarker (limit slotReg x ctorIdx mask : Nat) (uniq : Bool) :
    decodeReset limit (resetMarker limit slotReg x ctorIdx mask uniq) =
      some (slotReg, x, ctorIdx, mask, uniq) := by
  cases uniq <;> simp [decodeReset, resetMarker]

theorem decodeReuse_resetMarker (limit slotReg x ctorIdx mask : Nat) (uniq : Bool) :
    decodeReuse limit (resetMarker limit slotReg x ctorIdx mask uniq) = none := by
  simp [decodeReuse, resetMarker]

theorem decodeReset_reuseMarker (limit dst slotReg ctorIdx : Nat) (uniq : Bool) (args : List Fir.Arg) :
    decodeReset limit (reuseMarker limit dst slotReg ctorIdx uniq args) = none := by
  simp [decodeReset, reuseMarker]

theorem decodeReuse_reuseMarker (limit dst slotReg ctorIdx : Nat) (uniq : Bool) (args : List Fir.Arg) :
    decodeReuse limit (reuseMarker limit dst slotReg ctorIdx uniq args) =
      some (dst, slotReg, ctorIdx, uniq, args) := by
  cases uniq <;> simp [decodeReuse, reuseMarker]

theorem isEnsureUniqOp_marker (limit slot : Nat) (a : Action) :
    isEnsureUniqOp limit (marker limit slot a) = false := by
  cases a <;> simp [isEnsureUniqOp, marker] <;> omega

theorem isEnsureUniqOp_resetMarker (limit slotReg x ctorIdx mask : Nat) (uniq : Bool) :
    isEnsureUniqOp limit (resetMarker limit slotReg x ctorIdx mask uniq) = false := by
  simp [isEnsureUniqOp, resetMarker]

theorem isEnsureUniqOp_reuseMarker (limit dst slotReg ctorIdx : Nat) (uniq : Bool) (args : List Fir.Arg) :
    isEnsureUniqOp limit (reuseMarker limit dst slotReg ctorIdx uniq args) = false := by
  simp [isEnsureUniqOp, reuseMarker]

theorem reserved_ensureUniqMarker (limit dst src : Nat) :
    reserved limit (ensureUniqMarker limit dst src) = false := by
  simp [reserved, ensureUniqMarker]

theorem isReuseOp_ensureUniqMarker (limit dst src : Nat) :
    isReuseOp limit (ensureUniqMarker limit dst src) = false := by
  simp [isReuseOp, ensureUniqMarker]

theorem isEnsureUniqOp_ensureUniqMarker (limit dst src : Nat) :
    isEnsureUniqOp limit (ensureUniqMarker limit dst src) = true := by
  simp [isEnsureUniqOp, ensureUniqMarker]

theorem decodeEnsureUniq_ensureUniqMarker (limit dst src : Nat) :
    decodeEnsureUniq limit (ensureUniqMarker limit dst src) = some (dst, src) := by
  simp [decodeEnsureUniq, ensureUniqMarker]

theorem tableEq_iff (a b : ActionTable) : tableEq a b = true ↔ a = b := by
  induction a generalizing b with
  | leaf => cases b <;> simp [tableEq]
  | node v z o iz io => cases b <;> simp [tableEq, iz, io, and_assoc]

theorem checkMarkers_iff (limit first : Nat) (code : List Instr) (table : ActionTable) :
    checkMarkers limit first code table = true ↔ collect limit first code = some table := by
  unfold checkMarkers
  cases h : collect limit first code with
  | none => simp
  | some expected => simp [tableEq_iff]

theorem collect_reserved {limit first : Nat} {i : Instr} {rest : List Instr} {table : ActionTable}
    (hc : collect limit first (i :: rest) = some table) (hr : reserved limit i = true) :
    ∃ slot a tail, decode limit i = some (slot, a) ∧ first ≤ slot ∧
      collect limit first rest = some tail ∧ tail.contains slot = false ∧ table = tail.insert slot a := by
  cases ht : collect limit first rest with
  | none => simp [collect, ht] at hc
  | some tail =>
    cases hd : decode limit i with
    | none => simp [collect, ht, hr, hd] at hc
    | some pair =>
      obtain ⟨slot, a⟩ := pair
      simp only [collect, ht, hr, hd, bind, Option.bind, ↓reduceIte] at hc
      split at hc
      · cases hc
      · next hn =>
        have hs : first ≤ slot ∧ tail.contains slot = false := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hn
          exact ⟨by omega, by cases h : tail.contains slot <;> simp_all⟩
        cases hc
        exact ⟨slot, a, tail, rfl, hs.1, rfl, hs.2, rfl⟩

theorem checked_head_intercepts {limit first : Nat} {i : Instr} {rest : List Instr} {table : ActionTable}
    (hc : checkMarkers limit first (i :: rest) table = true) (hr : reserved limit i = true) :
    ∃ slot a, decode limit i = some (slot, a) ∧ first ≤ slot ∧ table.get? slot = some a := by
  obtain ⟨slot, a, tail, hd, hs, _, _, ht⟩ := collect_reserved ((checkMarkers_iff ..).mp hc) hr
  exact ⟨slot, a, hd, hs, by rw [ht, Src.NatMap.get?_insert_self]⟩

end IxCC.Cfg.Rc
