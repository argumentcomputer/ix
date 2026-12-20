import IxVM_A_Refinement.Ordinary.Trace
import IxVM_A_Refinement.Ingress.Hashed
import Aiur.Generic.Refinement.Stream

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue projectValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Generic.Refinement.Stream (loadValue_snoc loadValue_extend)
open IxVM.Refinement.Obs
open IxVM.Refinement.Ingress (bv load_verified_constant_spec)

set_option maxHeartbeats 3200000
set_option maxRecDepth 100000
set_option autoImplicit false

theorem locator_load {block locator : SV} {h m : Heap F} {cs : List (Call F)}
    (run : ObsFn W "KernelModeled::family_locator" [block] h locator m cs) :
    ∃ raw, loadValue m locator = .ok raw := by
  match «KernelModeled::family_locator».obs run with
  | .run (he_dylovizb := output) (hm_tddypvcm := final) .. =>
    rw [output, final]
    exact ⟨_, loadValue_snoc _ _⟩

theorem locator_read {rc block locator result : SV} {h h' : Heap F} {cs : List (Call F)}
    (run : ObsFn W "KernelModeled::check_family" [rc, block, locator] h result h' cs) :
    ∃ before after record sub, Heap.Extends h before ∧
      ObsFn W "Ingress::load_verified_constant" [locator] before record after sub ∧
      ∀ c ∈ sub, c ∈ cs := by
  match «KernelModeled::check_family».obs run with
  | .run (ev_spdgszmw := clean) (ev_yqjbwijz := order) (ev_tffdhkaf := read)
      (ev601 := length) (ev634 := count) (ev664 := params)
      (ev_fhwfbkbu := orig) (ev_srfmazjk := roles) (ev_khhwlndz := elim)
      (ev_gewhgzoi := first) (ev_yqufphbw := recs) (hc1474 := calls) .. =>
    have ext := clean.heap_extends.trans <| order.heap_extends.trans <| read.heap_extends.trans <|
      length.heap_extends.trans <| count.heap_extends.trans <| params.heap_extends.trans <|
      orig.heap_extends.trans <| roles.heap_extends.trans <| elim.heap_extends.trans first.heap_extends
    match «KernelModeled::family_recs».obs recs with
    | .Muts (ev14 := load) (hc165 := inside) .. =>
      exact ⟨_, _, _, _, ext, load, fun c mem => by rw [calls, inside]; simp [mem]⟩
    | .Recr (ev14 := load) .. =>
      refine ⟨_, _, _, _, ext, load, ?_⟩
      intro c mem
      rw [calls]
      simp_all

/-- The locator is only a candidate. Its authenticated bytes occur in
the same run and are consumed completely by the ordinary deserializer. -/
def Authenticated (calls : List (Call F)) (locator : SV) (atHint : Heap F) : Prop :=
  ∃ (raw : SV) (bytes : List UInt8) (input record rest : SV) (m after : Heap F)
      (sub : List (Call F)),
    loadValue atHint locator = .ok raw ∧ bytes.length < 4294967296 ∧
    IxVM.Refinement.Hashed calls ⟨bytes.toArray⟩ ∧
    (∀ i, (hi : i < 32) → projectValue raw i = .ok (bv (Blake3.Pure.digest bytes)[i])) ∧
    IxVM.Refinement.Ingress.Stream m bytes input ∧
    ObsFn W "IxonDeserialize::get_constant" [input] m (.tuple [record, rest]) after sub ∧
    loadValue after rest = .ok (.construct Names.«Lists::Node<Field>» "Nil" [])

theorem authenticated_family {digest result : SV} {h' : Heap F} {cs : List (Call F)}
    (run : ObsFn W "IxVM::verify_claim" [digest] [] result h' cs)
    {rc block : SV} {h : Heap F}
    (member : (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ cs) :
    ∃ locator mid after, Observed "KernelModeled::family_locator" [block] h locator mid ∧
      Authenticated cs locator mid ∧ CheckedFamily rc block locator mid after := by
  obtain ⟨value, after, calls, observed, inside⟩ := run.call_observed member
  change ObsFn W "KernelModeled::check_modeled_block" [rc, block] h value after calls at observed
  match «KernelModeled::check_modeled_block».obs observed with
  | .run (ev_wnggyske := hint) (ev55 := check) (hc80 := parts) .. =>
    obtain ⟨raw, ld⟩ := locator_load hint
    obtain ⟨_, _, _, _, ext, record, child⟩ := locator_read check
    obtain ⟨bytes, inp, rest, m, sub, small, _, stream, hashed, pinned, decoded, exhausted, _⟩ :=
      load_verified_constant_spec (loadValue_extend ext ld) record
    obtain ⟨cl, hit, eq, ptr, argsEq, rep⟩ := hashed
    have root : cl ∈ cs := inside cl (by rw [parts]; simp [child cl hit])
    exact ⟨_, _, _, ⟨_, hint⟩, ⟨_, _, _, _, _, _, _, _, ld, small,
      ⟨_, root, eq, ptr, argsEq, rep⟩, pinned, stream, decoded, exhausted⟩, family check⟩

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.authenticated_family [propext, Classical.choice, Quot.sound]
