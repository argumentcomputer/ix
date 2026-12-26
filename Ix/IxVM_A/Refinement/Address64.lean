import Aiur.Library.U32.Goldilocks
import Aiur.Generic.Refinement.Obs

/-! # Native 64-byte `B2M16` address representation (`IxVM.Refinement.Address64`)

Shared low-level 64-byte `Bytes::Address` representation (`Address64 := Vector UInt8 64`,
`addrTy64`, `RepAddress64`, `RepAddress64Ref`, and heap/load/projection helpers) imported by
both `Ix.IxVM_A.Refinement.Deserialize` and `IxVM_A_Refinement.Lib.Bytes64`.

Imports `Aiur.Library.U32.Goldilocks` directly rather than `IxVM_A.Field` so modules that
only consume the wire-level `Deserialize` definitions do not acquire a transitive TCB edge
into `IxVM_A`. -/

namespace IxVM.Refinement

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library.U32.Goldilocks (F)

/-- Native 64-byte `B2M16` content address (`[UInt8::U8; 64]`). -/
abbrev Address64 := Vector UInt8 64

/-- Core type of a 64-byte `Bytes::Address` heap cell. -/
abbrev addrTy64 : Aiur.Ty := .tuple (List.replicate 64 .field)

/-- 64-byte address represented as a 64-tuple of byte-valued Goldilocks field elements. -/
def RepAddress64 (_h : Heap F) (a : Address64) (v : SourceValue F) : Prop :=
  v = .tuple (a.toList.map fun b => .field (b.toNat : F))

/-- Pointer in `h` to a 64-byte `Bytes::Address` cell. -/
def RepAddress64Ref (ty : Aiur.Ty) (h : Heap F) (a : Address64) (v : SourceValue F) : Prop :=
  ∃ (n : Nat) (cell : SourceValue F), v = .ptr ty n ∧ h[n]? = some cell ∧ RepAddress64 h a cell

theorem repAddress64_heapMono₂ : HeapMono₂ RepAddress64 :=
  fun _ _ _ _ _ hr => hr

theorem repAddress64Ref_heapMono₂ (ty : Aiur.Ty) : HeapMono₂ (RepAddress64Ref ty) := by
  intro _ _ _ _ ext hr
  obtain ⟨n, cell, rfl, hc, ha⟩ := hr
  exact ⟨n, cell, rfl, ext.getElem?_eq hc, ha⟩

/-- The 64 field values stored in a represented address cell. -/
def addrCell64 (a : Address64) : List (SourceValue F) :=
  a.toList.map fun b => .field (b.toNat : F)

theorem addrCell64_length (a : Address64) : (addrCell64 a).length = 64 := by
  simp [addrCell64]

theorem addrCell64_type (a : Address64) :
    (Value.tuple (addrCell64 a) : SourceValue F).type = addrTy64 := by
  rw [Value.type, addrTy64]
  congr 1
  apply List.ext_getElem (by simp [addrCell64])
  intro i h1 h2
  simp only [addrCell64, List.getElem_map, Value.type, List.getElem_replicate]

theorem load_addr64 {h : Heap F} {ty : Aiur.Ty} {a : Address64} {x : SourceValue F}
    (ha : RepAddress64Ref ty h a x) :
    ∀ v, loadValue h x = .ok v → v = .tuple (addrCell64 a) := by
  intro v hl
  obtain ⟨n, cell, rfl, hcell, hv⟩ := ha
  simp only [loadValue, hcell, bind, Except.bind] at hl
  split at hl
  · cases hl
  · injection hl with heq
    rw [← heq]
    exact hv

theorem projectValue_addrCell64 (a : Address64) (i : Nat) (hi : i < 64) :
    projectValue (.tuple (addrCell64 a) : SourceValue F) i = .ok (.field (a[i].toNat : F)) := by
  have hlen : i < (addrCell64 a).length := by simp [addrCell64, hi]
  rw [projectValue, List.getElem?_eq_getElem hlen]
  simp [addrCell64, pure, Except.pure]

end IxVM.Refinement
