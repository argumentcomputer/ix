import IxVM_A_Refinement.Ordinary.ElimStored
import IxVM_A_Refinement.Ordinary.DeclaredExport

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (ixAddr KExpr KLevel)
open IxVM.Refinement.Claim
open Ix.Kernel.Inductives.Gate (elimLevel kTarget RecRecord)
open Declared (Member Eliminator)

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 120000

private theorem rawRows :
    ∀ xs : List Ixon.MutConst, (∀ m ∈ xs, ∃ r, m = .recr r) →
    (recordRows xs).length = xs.length ∧
      ∀ rec ∈ recordRows xs, ∃ r, .recr r ∈ xs ∧ rec = Ix.Kernel.Reader.recRecordOf r
  | [], _ => ⟨rfl, by simp [recordRows]⟩
  | m :: ms, only => by
    obtain ⟨r, rfl⟩ := only m List.mem_cons_self
    obtain ⟨len, rest⟩ := rawRows ms (fun x hit => only x (List.mem_cons_of_mem _ hit))
    constructor
    · exact congrArg Nat.succ len
    intro rec mem
    change rec ∈ Ix.Kernel.Reader.recRecordOf r :: recordRows ms at mem
    rcases List.mem_cons.mp mem with rfl | hit
    · exact ⟨r, List.mem_cons_self, rfl⟩
    obtain ⟨r', hr', rfl⟩ := rest rec hit
    exact ⟨r', List.mem_cons_of_mem _ hr', rfl⟩

/-- The very first declaration determines the elimination level.
The count is the number of generated classes, including auxiliaries. -/
def DeclaredElimination (data : List Member) (es : List Eliminator) : Prop :=
  ∃ m u delta, data[0]? = some m ∧ 1 < es.length ∧ delta ≤ 1 ∧
    EndsAt (m.raw.params + m.raw.indices) m.type u ∧
    (delta == (1 : Nat)) = u.isNeverZero ∧
    (∀ e ∈ es, e.params.length = m.raw.lvls + delta ∧ e.raw.k = false) ∧
    ∀ (ctor : KExpr) (sorts : List KLevel),
      elimLevel (delta == 1) u es.length m.ctors.length m.raw.params ctor sorts = .ok ∧
      kTarget u es.length m.ctors.length m.raw.params ctor = false

theorem WireGateAt.declaredElimination {calls : List (Call F)} {t : Ix.Kernel.RoleTable} {env : Ixon.Env}
    {a b : ByteAddr} {block locator : SV} {h mid : Heap F} {data : List Member} {es : List Eliminator}
    (gate : WireGateAt calls block h a b locator mid)
    (ht : t.check = .ok ()) (store : LoadedReads.RunStore calls env) (bounded : Bounded calls)
    (checked : CheckedOriginals calls a block)
    (declarations : Declared.ReadsBlock calls t env a b block data es) :
    DeclaredElimination data es := by
  obtain ⟨source, members, first, inds, c, rs, delta, flat, _, _, _, owner, info, atZero, order,
    recAt, shape, large, only, bit, _, _, _, pins, _, declared, slots, _⟩ := declarations
  obtain ⟨ty, u, loaded, spine, choice, _⟩ :=
    gate.large ht store bounded checked owner info atZero recAt shape pins
  have firstAt : inds[0]? = some first := by
    rw [← Array.getElem?_toList, order, List.getElem?_map] at atZero
    obtain ⟨i, mem, eq⟩ := Option.map_eq_some_iff.mp atZero
    rw [Ixon.MutConst.indc.inj eq] at mem
    exact mem
  obtain ⟨declaredTy, fields, firstMember, read, _⟩ := declared.atMember firstAt
  have same := Except.ok.inj (read.symm.trans loaded)
  subst declaredTy
  obtain ⟨length, allRows⟩ := rawRows _ only
  have count : es.length = rs.size := by
    have eq := congrArg List.length slots.1
    rw [List.length_map, length, Array.length_toList] at eq
    exact eq
  have many : 1 < es.length := count.symm ▸ large
  refine ⟨_, u, delta, firstMember, many, bit, spine, choice, ?_, ?_⟩
  · intro e hit
    have mem : e.raw ∈ recordRows rs.toList := by
      rw [← slots.1]
      exact List.mem_map_of_mem hit
    obtain ⟨r, rmem, raw⟩ := allRows e.raw mem
    obtain ⟨i, atI⟩ := List.mem_iff_getElem?.mp rmem
    rw [Array.getElem?_toList] at atI
    obtain ⟨_, k, _, _, levels, _⟩ := pins.1 i r atI
    rw [← e.levels, raw]
    exact ⟨levels, k⟩
  · intro ctor sorts
    have multiple : es.length ≠ 1 := by omega
    cases z : u.isNeverZero <;>
      simp [elimLevel, Ix.Kernel.Inductives.Gate.elimOnlyAtZero, kTarget, z, choice, many, multiple]

end IxVM_A.Ordinary
