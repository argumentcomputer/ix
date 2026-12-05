import IxCCAiur.Compression.Refine.StarkVerifier.BoundsBatch

/-! # Lookup totals and message lengths of a key (`Refine.StarkVerifier.BoundsBudget`)

The row budget of a key reads its total lookup count (`lookups_total`) and its longest lookup
message (`message_len_max`, `lookup_args_max`, the maximum by `field_max`); against the mirror's
`lookupsTotal`, `messageLenMax` and `lookupArgsMax`. The counts are read with `Lists::length`
as field elements, so they are taken as the key reader gives them: `u16` counts
(`LookupArgCountsOk`). -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Aiur.Library.List (RepList nodeEnumName)

/-- The argument counts of a key's lookups are `u16` counts. -/
def LookupArgCountsOk (C : SysCircuitList) : Prop :=
  ∀ c ∈ circuitsL C, ∀ lk ∈ lookupsL c.lookups, lk.args.toL.length < 2 ^ 16

theorem lookupsTotal_cons (c : SysCircuit) (rest : SysCircuitList) :
    lookupsTotal (.cons c rest) = sysLookupListLen c.lookups + lookupsTotal rest := by
  rw [lookupsTotal, budgetLookupLenAux_eq, Nat.add_zero]

/-- **`StarkVerifier::lookups_total(circuits)`** is `lookupsTotal circuits` as a field
element. -/
theorem lookups_total_refines (C : SysCircuitList) : ∀ {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepSysCircuits h C v →
    ObsFn W "StarkVerifier::lookups_total" [v] h r h' cs →
    h' = h ∧ r = .field ((lookupsTotal C : Nat) : F) := by
  induction C with
  | nil =>
    intro v r h h' cs hc ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookups_total».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · exact ⟨hh, by simp [hr, lookupsTotal]⟩
    · obtain ⟨_, _, he, -⟩ := circL_cons hc ld
      cases he
  | cons c0 rest0 ih =>
    intro v r h h' cs hc ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookups_total».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, len, rec, add⟩
    · cases circL_nil hc ld
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld
      cases he
      obtain ⟨-, hl, -, -, -, -⟩ := circuit_mk hcc
      rw [lookupsLength_name] at len
      obtain ⟨rfl, rfl⟩ := listLength_obs _ hl len
      obtain ⟨hh, rfl⟩ := ih hrest rec
      rw [add_field] at add
      cases add
      refine ⟨hh, ?_⟩
      rw [lookupsTotal_cons, sysLookupListLen_toL]
      push_cast
      rfl

theorem fieldLength_name' : «Lists::length<Field>» =
    (Instance.mk "Lists::length" [.field]).symbol := by
  decide +kernel

private theorem natListLen_toL' : ∀ l : NatList, natListLen l = l.toL.length
  | .nil => rfl
  | .cons _ rest => by simp [natListLen, NatList.toL, natListLen_toL' rest]; omega

/-- **`StarkVerifier::lookup_args_max(lookups, acc)`** is `lookupArgsMax lookups acc`. -/
theorem lookup_args_max_refines (lks : SysLookupList) : ∀ {acc : Nat} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, acc < 2 ^ 32 → RepSysLookups h lks v →
    (∀ lk ∈ lookupsL lks, lk.args.toL.length < 2 ^ 16) →
    ObsFn W "StarkVerifier::lookup_args_max" [v, natV acc] h r h' cs →
    h' = h ∧ r = natV (lookupArgsMax lks acc) ∧ lookupArgsMax lks acc < 2 ^ 32 := by
  induction lks with
  | nil =>
    intro acc v r h h' cs hacc hl _ ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookup_args_max».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ld, -⟩
    · subst hr
      exact ⟨hh, by simp [lookupArgsMax], by simpa [lookupArgsMax] using hacc⟩
    · obtain ⟨_, _, he, -⟩ := lkL_cons hl ld
      cases he
  | cons lk0 rest0 ih =>
    intro acc v r h h' cs hacc hl hargs ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookup_args_max».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ld, len, fm, rec⟩
    · cases lkL_nil hl ld
    · obtain ⟨lk, rest, he, ⟨av, hlv, -, ha⟩, hrest⟩ := lkL_cons hl ld
      cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨-, rfl⟩ := hlv
      rw [fieldLength_name'] at len
      obtain ⟨rfl, rfl⟩ := listLength_obs _ ha len
      have hn := hargs lk0 (by simp [lookupsL])
      rw [show (Value.field ((lk0.args.toL.length : Nat) : F) : SourceValue F) =
        natV lk0.args.toL.length from rfl] at fm
      obtain ⟨rfl, -, -, rfl⟩ := field_max_refines (canon_of_lt (by omega))
        (canon_of_lt (by omega)) fm.erase
      have hm : max2Nat acc lk0.args.toL.length < 2 ^ 32 := by
        unfold max2Nat; split_ifs <;> omega
      have hargs' : ∀ lk ∈ lookupsL rest0, lk.args.toL.length < 2 ^ 16 :=
        fun lk hm' => hargs lk (by simp [lookupsL, hm'])
      obtain ⟨hh, rfl, hlt⟩ := ih hm hrest hargs' rec
      refine ⟨hh, ?_, ?_⟩
      · simp [lookupArgsMax, budgetNatListLenAux_eq, natListLen_toL', max2Nat]
      · simpa [lookupArgsMax, budgetNatListLenAux_eq, natListLen_toL', max2Nat] using hlt

/-- **`StarkVerifier::message_len_max(circuits, acc)`** is `messageLenMax circuits acc`. -/
theorem message_len_max_refines (C : SysCircuitList) : ∀ {acc : Nat} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, acc < 2 ^ 32 → RepSysCircuits h C v →
    LookupArgCountsOk C →
    ObsFn W "StarkVerifier::message_len_max" [v, natV acc] h r h' cs →
    h' = h ∧ r = natV (messageLenMax C acc) ∧ messageLenMax C acc < 2 ^ 32 := by
  induction C with
  | nil =>
    intro acc v r h h' cs hacc hc _ ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::message_len_max».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · subst hr
      exact ⟨hh, by simp [messageLenMax], by simpa [messageLenMax] using hacc⟩
    · obtain ⟨_, _, he, -⟩ := circL_cons hc ld
      cases he
  | cons c0 rest0 ih =>
    intro acc v r h h' cs hacc hc hargs ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::message_len_max».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, lam, rec⟩
    · cases circL_nil hc ld
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld
      cases he
      obtain ⟨-, hl, -, -, -, -⟩ := circuit_mk hcc
      obtain ⟨rfl, rfl, hlt⟩ := lookup_args_max_refines _ hacc hl
        (hargs c0 (by simp [circuitsL])) lam
      have hargs' : LookupArgCountsOk rest0 := fun c hm => hargs c (by simp [circuitsL, hm])
      obtain ⟨hh, rfl, hlt'⟩ := ih hlt hrest hargs' rec
      exact ⟨hh, by simp [messageLenMax], by simpa [messageLenMax] using hlt'⟩

end Refine.StarkVerifier
