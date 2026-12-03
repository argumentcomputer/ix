import Ix.Cert.MultiStark.IxVMKey

set_option autoImplicit false

/-! # The runnable root-message checks of `verify_claim`

The root message of `verify_claim(d)` and the checks `rootChecksB` on a certified compilation of
`IxVM.source`, evaluated at the zero digest. This module holds definitions only, so a runner can
evaluate the checks on the real compilation; `Ix.Cert.IxVMBridge.RootFacts` proves that they give
the root-message facts for every digest (`rootChecksB_spec`, `rootFacts_of_checks`).
-/

namespace Ix.Cert.IxVMBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.Tiling.Bridge (Shaped)
open Aiur.Tiling.Grouped (allChips)

/-- The type of a tuple of `n` fields. -/
abbrev fieldTupleTy (n : ℕ) : Ty := .tuple (List.replicate n .field)

/-- The argument of `verify_claim(d)`: the tuple of the eight words of `d`. -/
def digestWire (d : (Fin 8 → IxVM.F)) : WireValue IxVM.F := ⟨fieldTupleTy 8, List.ofFn d⟩

/-- The output of `verify_claim`: the unit tuple. -/
def unitWireFp : WireValue IxVM.F := ⟨fieldTupleTy 0, []⟩

/-- The source message of `verify_claim(d)`. -/
def entryMessage (d : (Fin 8 → IxVM.F)) : Message IxVM.F := ⟨IxVM.entry, [digestWire d], unitWireFp⟩

/-- The root message of `verify_claim(d)`: its message in the compiled system. -/
def rootMessage {id : String → Except String Nat} (cert : IxVM.CompiledCert id) (d : (Fin 8 → IxVM.F)) :
    Message IxVM.F :=
  Erasure.message cert.compiled.system (entryMessage d)

/-- The zero digest. -/
def zeroDigest : Fin 8 → IxVM.F := fun _ => 0

/-- **The checks of the root message, as one runnable test.** -/
def rootChecksB {id : String → Except String Nat} (cert : IxVM.CompiledCert id)
    (callableId : String → Nat) (idx : ℕ) : Bool :=
  !cert.cfg.recursive IxVM.entry &&
    !cert.cfg.names.contains IxVM.entry &&
    (match cert.compiled.system.findChip? IxVM.entry with
      | some target =>
        decide (Erasure.messageShape (entryMessage zeroDigest) = Erasure.signature target)
      | none => true) &&
    Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan) callableId
      (rootMessage cert zeroDigest) (2 ^ 63) &&
    (match (Depth.system cert.cfg cert.prepared.system).checkContext
        (Erasure.rawROM ⟨[]⟩) (rootMessage cert zeroDigest) with
      | .ok () => true
      | .error _ => false) &&
    callableId IxVM.entry == idx

/-! ## A callable numbering computed once

`Ix.Cert.MultiStark.FormalKey.callableIndexOf bc name` is the first position of `name` among the
callables of `bc`; partially applied, it recomputes the list of callables on every call. The
checks call the numbering once per pair of channel names, so the runner evaluates them with
`callableIndexFast bc`, a hash table built once, which `callableIndexFast_eq` shows is the same
function. -/

/-- Insert each name of `l` with its position, counted from `i`, unless it is already present. -/
def indexTable : List String → Nat → Std.HashMap String Nat → Std.HashMap String Nat
  | [], _, m => m
  | s :: rest, i, m => indexTable rest (i + 1) (m.insertIfNew s i)

theorem indexTable_spec (l : List String) (i : Nat) (m : Std.HashMap String Nat) (s : String)
    (fb : Nat) :
    (s ∈ indexTable l i m ↔ s ∈ m ∨ s ∈ l) ∧
    (indexTable l i m).getD s fb =
      if s ∈ m then m.getD s fb else if s ∈ l then i + l.idxOf s else fb := by
  induction l generalizing i m with
  | nil =>
    refine ⟨by simp [indexTable], ?_⟩
    simp only [indexTable, List.not_mem_nil, ite_false]
    split
    · rfl
    · exact Std.HashMap.getD_eq_fallback ‹_›
  | cons a rest ih =>
    obtain ⟨hmem, hget⟩ := ih (i + 1) (m.insertIfNew a i)
    refine ⟨?_, ?_⟩
    · rw [indexTable, hmem, Std.HashMap.mem_insertIfNew, beq_iff_eq, List.mem_cons]
      constructor
      · rintro ((rfl | h) | h) <;> simp_all
      · rintro (h | rfl | h) <;> simp_all
    · rw [indexTable, hget]
      simp only [Std.HashMap.mem_insertIfNew, Std.HashMap.getD_insertIfNew, List.idxOf_cons,
        List.mem_cons, beq_iff_eq]
      by_cases hm : s ∈ m <;> by_cases has : a = s <;> by_cases hr : s ∈ rest <;>
        simp_all [eq_comm (a := s)] <;> omega

/-- The callable numbering of `bc`, as a hash table built once. -/
def callableIndexFast {F : Type} (bc : Aiur.Execution.Bytecode F) : String → Nat :=
  let names := Ix.Cert.MultiStark.FormalKey.callableNamesOf bc
  let tbl := indexTable names 0 ∅
  fun s => tbl.getD s names.length

theorem callableIndexFast_eq {F : Type} (bc : Aiur.Execution.Bytecode F) :
    callableIndexFast bc = Ix.Cert.MultiStark.FormalKey.callableIndexOf bc := by
  funext s
  simp only [callableIndexFast, Ix.Cert.MultiStark.FormalKey.callableIndexOf]
  rw [(indexTable_spec _ 0 ∅ s _).2]
  simp only [Std.HashMap.not_mem_empty, ite_false, Nat.zero_add]
  split
  · rfl
  · exact (List.idxOf_eq_length ‹_›).symm

end Ix.Cert.IxVMBridge
