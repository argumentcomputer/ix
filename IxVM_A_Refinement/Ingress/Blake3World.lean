import IxVM_A_Refinement.Ingress.Blake3Program
import IxVM_A.Obs.UInt32
import Aiur.Generic.LookupFacts
import Aiur.Generic.Refinement.Obs

/-! # Lookup facts and path lemmas for the standalone 32-byte `Blake3` reference world

Derives lookup facts (`IxVM_A_Refinement.Blake3World.*`) and observed path lemmas
(`IxVM.Refinement.Blake3Obs.*`, with `Blake3Obs.W = IxVM_A_Refinement.Blake3World.source.world`),
and exports compatibility bridges `IxVM.Refinement.Obs.«Blake3::pack_word».obs` and
`IxVM.Refinement.Obs.«Blake3::pack_digest».obs` for legacy v6 `MultiStark` / `IxCCAiur`
world-transfer callers. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

open Lean Elab Command in
run_cmd do
  let t := IxVM_A_Refinement.Blake3World.Elab.target
  @Aiur.Generic.Derive.deriveLookup IxVM_A.F t IxVM_A_Refinement.Blake3World.program none
  @Aiur.Generic.Derive.deriveObsShared IxVM_A.F _ t IxVM_A_Refinement.Blake3World.source none
  let groups := ["UInt8", "UInt32", "UInt64", "Fields", "Lists", "Bytes", "Blake3"]
  @Aiur.Generic.Derive.deriveObs IxVM_A.F _ t IxVM_A_Refinement.Blake3World.source
    (fun name => groups.contains (Aiur.Generic.Derive.Obs.group name)) none

namespace IxVM.Refinement.Obs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)

/-- Construct an observed `UInt32::compact_field` derivation in `IxVM_A.source.world`
directly on any field value `.field u`. -/
private theorem obs_compact_field_ixvm (u : F) (h : Heap F) :
    ObsFn IxVM.Refinement.Obs.W "UInt32::compact_field" [.field u] h (.field u) h [] := by
  have hprep : IxVM.Refinement.Obs.W.prepare "UInt32::compact_field" [.field u] =
      .ok ([], [("word", .field u)], .var "word") := by
    change IxVM_A.source.world.prepare "UInt32::compact_field" [.field u] = _
    simp only [Source.world, sourceWorld, IxVM_A.source]
    rw [IxVM_A.UInt32.compact_field.lookup]
    simp [IxVM_A.UInt32.compact_field, SourceFunction.prepare, Value.type, wellFormed,
      Ty.subst, Ty.toCore]
  exact ObsFn.intro hprep (ObsExpr.var (by simp))

/-- Compatibility bridge for `Blake3::pack_word` from the standalone `Blake3World`
(`UInt32::compact` stays in `Blake3Obs.W`, while `UInt32::compact_field` is bridged to
`IxVM.Refinement.Obs.W` so existing callers using `Obs.«UInt32::compact_field».obs`
continue unchanged). -/
theorem «Blake3::pack_word».obs {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Blake3Obs.W "Blake3::pack_word" [x] h r h' cs) :
    ∃ (cs4 : List (Call F)) (v7 : SourceValue F) (m9 : Heap F) (cs17 : List (Call F)),
      ObsFn Blake3Obs.W "UInt32::compact" [x] h v7 m9 cs17 ∧
      ObsFn IxVM.Refinement.Obs.W "UInt32::compact_field" [v7] m9 r h' cs4 ∧
      True := by
  obtain ⟨_, v7, m9, cs17, ev19, ev6, _⟩ := Blake3Obs.«Blake3::pack_word».obs ev
  have hv_field : ∃ u : F, v7 = .field u := by
    have hprep : ∃ t l e, Blake3Obs.W.prepare "UInt32::compact_field" [v7] = .ok (t, l, e) := by
      cases ev6 with
      | intro p _ => exact ⟨_, _, _, p⟩
      | returned p _ => exact ⟨_, _, _, p⟩
    obtain ⟨t, l, e, p⟩ := hprep
    change IxVM_A_Refinement.Blake3World.source.world.prepare "UInt32::compact_field" [v7] = _ at p
    simp only [Source.world, sourceWorld, IxVM_A_Refinement.Blake3World.source] at p
    rw [IxVM_A_Refinement.Blake3World.UInt32.compact_field.lookup] at p
    simp only [IxVM_A_Refinement.Blake3World.UInt32.compact_field, SourceFunction.prepare,
      Ty.subst, Ty.toCore, List.map] at p
    split at p
    · rename_i hcond
      have hty : Value.type v7 = .field := (List.cons.inj hcond.1).1.symm
      cases v7 with
      | field u => exact ⟨u, rfl⟩
      | ptr _ _ => simp [Value.type] at hty
      | tuple _ => simp [Value.type] at hty
      | construct _ _ _ => simp [Value.type] at hty
    · cases p
  obtain ⟨rfl, rfl, _⟩ := Blake3Obs.«UInt32::compact_field».obs ev6
  obtain ⟨u, rfl⟩ := hv_field
  exact ⟨[], .field u, h', cs17, ev19, obs_compact_field_ixvm u h', trivial⟩

/-- Compatibility alias for `Blake3::pack_digest` in `Blake3World`. -/
abbrev «Blake3::pack_digest».obs := @Blake3Obs.«Blake3::pack_digest».obs

end IxVM.Refinement.Obs
