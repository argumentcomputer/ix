import IxCC.Cfg.Rc.Proof.Physical.AllocationFreeComplete
import IxCC.Cfg.Rc.Proof.Physical.AllocationBumpComplete
import IxCC.Rt.Rc.Gen.Proof.Scanned

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native

variable {nc : Bool}
open IxCC.Rt.Rc.Gen (fieldsClass)
open IxCC.Lir
open IxCC.Own IxCC.Own.Rc
open IxCC.Rt IxCC.Rt.Rc IxCC.Rt.Rc.Procs

/-- Select the actual allocator branch from its concrete free list. Available
space is required only if that class has no reusable slot. Both branches
establish the same complete ownership and ordinary caller-return contract. -/
theorem allocation_available {heap : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {body : Own.Body} {context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (ready : Gen.AllocatorReady maxClass heap addresses mem
      (fun location => external location + refsIn location body.fields)
      context base bump limit slots lists)
    (positive : 0 < body.fields.length) (small : body.fields.length ≤ maxFields)
    (tagBound : body.ctor.tag ≤ maxTag) (nobj : body.ctor.nobj = body.fields.length)
    (nscalar : body.ctor.nscalar = 0)
    (shared : body.ctor.fieldKinds = List.replicate body.fields.length .shared)
    (space : lists (fieldsClass body.fields.length) = [] →
      bump.toNat + classBytes (fieldsClass body.fields.length) ≤ limit.toNat)
    {P : Lir.Program} {wrapper procedure destination : Nat} {env : Lir.Env} (words : Nat → Word)
    (wrapperLookup : P.funcs[wrapper]? = some (allocationWrapper procedure body.fields.length))
    (procedureLookup : P.funcs[procedure]? = some (Gen.alloc (CellLayout.ofFields body.fields.length body.ctor.tag)))
    (registers : ∀ i < body.fields.length, env[i]? = some (words i))
    (values : ∀ j value, body.fields[j]? = some value → valueWord addresses value = some (words j))
    (caller : Lir.Frame) (callers : List Lir.Frame) (dest : caller.dsts = [destination]) :
    ∃ address next finalMem finalSlots finalLists,
      Gen.AllocatorReady maxClass (heap.alloc .rc body).2 (placeFresh addresses heap.size address)
        finalMem (fun location => external location + refsIn location [(heap.alloc .rc body).1])
        context base next limit finalSlots finalLists ∧
      Sem.Star (Lir.semStep P)
        {mem, ctx := context, stack := {fn := wrapper, label := 0, pos := 0, env} :: caller :: callers} 1
        {mem := finalMem, ctx := context,
          stack := {caller with env := caller.env.insert destination address, dsts := []} :: callers} := by
  cases head : lists (fieldsClass body.fields.length) with
  | nil =>
    have result := allocation_bump_complete ready positive small tagBound nobj nscalar shared
      head (space head) words wrapperLookup procedureLookup registers values caller callers dest
    exact ⟨bump, _, _, _, _, result⟩
  | cons address tail =>
    have present : address ∈ lists (fieldsClass body.fields.length) := by simp [head]
    obtain ⟨target, member, targetAddress, targetClass, _⟩ :=
      ready.idle.free_placed (fieldsClass body.fields.length) address present
    have selected : lists target.cls = target.address :: tail := by rw [targetClass, targetAddress, head]
    have result := allocation_free_complete ready member selected targetClass positive small
      tagBound nobj nscalar shared words wrapperLookup procedureLookup registers values caller callers dest
    exact ⟨target.address, bump, _, _, _, result⟩


end IxCC.Cfg.Rc.Native
