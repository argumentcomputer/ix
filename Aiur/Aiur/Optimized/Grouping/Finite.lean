import Aiur.Optimized.Grouping.Payload

namespace Aiur.Optimized.Grouping
open Circuit
variable {F : Type} [Field F] [DecidableEq F]

def restrict (width v : Nat) : Polynomial F :=
  if v < width then .var v else .const 0

omit [DecidableEq F] in
@[simp] theorem restrict_denote (width v : Nat) (a : Nat → F) (name : String) :
    (restrict width v).denote a = (Row.ofAssignment name width a).assignment v := by
  by_cases inside : v < width
  · simp [restrict, inside, Scalar.Circuit.ArithExpr.denote,
      Row.ofAssignment_agree _ _ _ _ inside]
  · simp [restrict, inside, Scalar.Circuit.ArithExpr.denote, Row.assignment,
      Scalar.Circuit.Row.assignment, Row.ofAssignment]

/-- Truncating the assignment to the actual exported row width must preserve
every equation and decoded payload. This prevents completeness from relying
on an infinite assignment with values outside the allocated columns. -/
def Layout.FiniteCertificate (g : Layout F) : Prop :=
  (∀ p ∈ g.constraints, (p.subst (restrict g.width)).Identical p) ∧
  (g.activation.subst (restrict g.width)).Identical g.activation ∧
  ∀ m ∈ g.members, m.selector < g.width ∧
    ((g.view m).subst (restrict g.width)).Identical (g.view m)

private theorem subst_restrict_of_inBounds (width : Nat) {p : Polynomial F}
    (h : p.inBounds width = true) : p.subst (restrict width) = p := by
  induction p with
  | const _ => rfl
  | var v =>
      simp [Scalar.Circuit.ArithExpr.inBounds] at h
      simp [Polynomial.subst, restrict, h]
  | add x y hx hy =>
      simp [Scalar.Circuit.ArithExpr.inBounds] at h
      simp [Polynomial.subst, hx h.1, hy h.2]
  | sub x y hx hy =>
      simp [Scalar.Circuit.ArithExpr.inBounds] at h
      simp [Polynomial.subst, hx h.1, hy h.2]
  | mul x y hx hy =>
      simp [Scalar.Circuit.ArithExpr.inBounds] at h
      simp [Polynomial.subst, hx h.1, hy h.2]

private def wireValueInBounds (width : Nat) (v : WireValue (Polynomial F)) : Bool :=
  v.words.all (·.inBounds width)

private def messageInBounds (width : Nat) (m : Message (Polynomial F)) : Bool :=
  m.args.all (wireValueInBounds width) && wireValueInBounds width m.result

private def payloadInBounds (width : Nat) (p : Payload (Polynomial F)) : Bool :=
  messageInBounds width p.root &&
  p.calls.all (fun (e, m) => e.inBounds width && messageInBounds width m) &&
  p.cells.all (fun (e, a, v) => e.inBounds width && a.inBounds width && wireValueInBounds width v)

private theorem list_map_id_of_eq {α : Type} {f : α → α} {xs : List α}
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem wireValue_subst_restrict (width : Nat) {v : WireValue (Polynomial F)}
    (h : wireValueInBounds width v = true) :
    v.map (Polynomial.subst (restrict width)) = v := by
  cases v with
  | mk ty words =>
      simp only [WireValue.map, WireValue.mk.injEq, true_and]
      have hall := List.all_eq_true.mp h
      exact list_map_id_of_eq (fun p hp => subst_restrict_of_inBounds width (hall p hp))

private theorem message_subst_restrict (width : Nat) {m : Message (Polynomial F)}
    (h : messageInBounds width m = true) :
    mapMessage (Polynomial.subst (restrict width)) m = m := by
  cases m with
  | mk ch args res =>
      simp only [messageInBounds, Bool.and_eq_true, List.all_eq_true] at h
      simp only [mapMessage, Message.mk.injEq, true_and]
      exact ⟨list_map_id_of_eq (fun v hv => wireValue_subst_restrict width (h.1 v hv)),
        wireValue_subst_restrict width h.2⟩

private theorem payload_subst_restrict (width : Nat) {p : Payload (Polynomial F)}
    (h : payloadInBounds width p = true) :
    p.subst (restrict width) = p := by
  cases p with
  | mk root calls cells =>
      simp only [payloadInBounds, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨hroot, hcalls⟩, hcells⟩ := h
      simp only [Payload.subst, Payload.map, Payload.mk.injEq]
      refine ⟨message_subst_restrict width hroot, ?_, ?_⟩
      · refine list_map_id_of_eq (fun c hc => ?_)
        rcases c with ⟨e, m⟩
        have hcm := hcalls (e, m) hc
        simp only [Bool.and_eq_true] at hcm
        exact Prod.ext (subst_restrict_of_inBounds width hcm.1) (message_subst_restrict width hcm.2)
      · refine list_map_id_of_eq (fun c hc => ?_)
        rcases c with ⟨e, a, v⟩
        have hcv := hcells (e, a, v) hc
        simp only [Bool.and_eq_true] at hcv
        exact Prod.ext (subst_restrict_of_inBounds width hcv.1.1)
          (Prod.ext (subst_restrict_of_inBounds width hcv.1.2) (wireValue_subst_restrict width hcv.2))

instance (g : Layout F) : Decidable g.FiniteCertificate := by
  let gcs := g.constraints
  let act := g.activation
  if hfast : (gcs.all (·.inBounds g.width) && act.inBounds g.width &&
      g.members.all (fun m => decide (m.selector < g.width) && payloadInBounds g.width (g.view m))) = true then
    refine isTrue ?_
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfast
    obtain ⟨⟨hcs, hact⟩, hmems⟩ := hfast
    refine ⟨fun p hp => ?_, ?_, fun m hm => ?_⟩
    · rw [subst_restrict_of_inBounds g.width (hcs p hp)]; rfl
    · rw [subst_restrict_of_inBounds g.width hact]; rfl
    · obtain ⟨hsel, hview⟩ := hmems m hm
      exact ⟨hsel, by rw [payload_subst_restrict g.width hview]; rfl⟩
  else
    exact decidable_of_iff
      ((∀ p ∈ gcs, (p.subst (restrict g.width)).Identical p) ∧
       (act.subst (restrict g.width)).Identical act ∧
       ∀ m ∈ g.members, m.selector < g.width ∧
         ((g.view m).subst (restrict g.width)).Identical (g.view m))
      Iff.rfl

theorem Layout.finiteAssignment (g : Layout F) (checked : g.FiniteCertificate)
    (a : Nat → F) (valid : g.ValidRow rom a) :
    let row := Row.ofAssignment g.name g.width a
    g.ValidRow rom row.assignment ∧
      ∀ m ∈ g.members, (g.view m).denote row.assignment = (g.view m).denote a := by
  have payload (m : Member F) (hm : m ∈ g.members) :
      (g.view m).denote (Row.ofAssignment g.name g.width a).assignment = (g.view m).denote a := by
    simpa only [Payload.denote_subst, restrict_denote g.width _ a g.name] using
      (checked.2.2 m hm).2.denote a
  refine ⟨⟨?_, ?_, ?_⟩, payload⟩
  · intro p hp
    have same := (checked.1 p hp).denote a
    simpa only [Polynomial.denote_subst, restrict_denote g.width _ a g.name, valid.1 p hp] using same
  · have same := checked.2.1.denote a
    simpa only [Polynomial.denote_subst, restrict_denote g.width _ a g.name, valid.2.1] using same
  · intro m hm on
    rw [payload m hm]
    apply valid.2.2 m hm
    simpa only [Row.ofAssignment_agree _ _ _ _ (checked.2.2 m hm).1] using on

/-- The physical rule uses a finite row with exactly the exported width. -/
def Layout.RowRule (g : Layout F) (rom : WireROM F) (root : Message F)
    (premises : List (Message F)) : Prop :=
  ∃ (row : Row F) (m : Member F), row.chip = g.name ∧ row.values.length = g.width ∧ m ∈ g.members ∧
    g.ValidRow rom row.assignment ∧ row.assignment m.selector = 1 ∧
    ((g.view m).denote row.assignment).root = root ∧
    ((g.view m).denote row.assignment).requirements = premises

theorem Layout.rowRule_iff (g : Layout F) (checked : g.FiniteCertificate)
    (rom : WireROM F) (root : Message F) (premises : List (Message F)) :
    g.RowRule rom root premises ↔ g.LocalRule rom root premises := by
  constructor
  · rintro ⟨row, m, _, _, hm, valid, active, rootEq, callsEq⟩
    exact ⟨row.assignment, m, hm, valid, active, rootEq, callsEq⟩
  · rintro ⟨a, m, hm, valid, active, rootEq, callsEq⟩
    have finite := g.finiteAssignment checked a valid
    refine ⟨Row.ofAssignment g.name g.width a, m, rfl, Row.ofAssignment_length _ _ _,
      hm, finite.1, ?_, ?_, ?_⟩
    · simpa only [Row.ofAssignment_agree _ _ _ _ (checked.2.2 m hm).1] using active
    · simpa only [finite.2 m hm] using rootEq
    · simpa only [finite.2 m hm] using callsEq

end Aiur.Optimized.Grouping
