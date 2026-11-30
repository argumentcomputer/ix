import IxCC.Cfg.Rc.Proof.Array.Activation
import IxCC.Rt.Rc.Proof.InitPool

/-! # The counted heap's start with a literal pool (obligation O13 of lane nat-rc, option B)

A program whose initializer is `cxInitPool pool` starts the unified counted heap (`ArrHeapState`
over the empty heap, as `arr_public_init_heap` does for `cx_init`) with its literal pool in place:
every literal's static cell (`Pool.PoolAt`), between the context block and the arena
(`Pool.PoolBelow`), so apart from the allocator (`pool_staticApart`). Installing `cxInitPool` in
the lowering (for a program with literals at or above `2^63`) and the value relation of such a
literal are the bridge's. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec

/-- **Executing `cxInitPool pool`** initializes an `ArrHeapState` over the empty unified heap, with
the literal pool in place. -/
theorem ArrHeapState.initializePool {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {program : Lir.Program} {initializer : Lir.FunId} {pool : List Nat}
    (hpb : Rt.Rc.Pool.bytes pool ≤ Rt.Rc.Pool.maxBytes)
    (lookup : program.funcs[initializer]? = some (Rt.Rc.cxInitPool pool))
    (main : program.main = initializer)
    {size budget context : Lir.Word} {memory : X86.Memory}
    (region : Rt.Proof.RegionOk context size) (readable : Rt.Proof.LirRegion memory context size) :
    ∃ left initialized base limit,
      (∀ clock, Lir.eval program clock [size, budget] memory context = .ok ([left], initialized)) ∧
      Rt.Proof.InitPost context budget memory initialized ∧
      ArrHeapState P pairs {} (fun _ => none) initialized (fun _ => 0) []
        context base base limit size.toNat [] (fun _ => []) ∧
      Rt.Rc.Pool.PoolAt initialized context pool ∧ Rt.Rc.Pool.PoolBelow context base pool := by
  obtain ⟨left, initialized, base, limit, execution, post, ready, extent, hpool, hbelow⟩ :=
    Rt.Rc.Pool.cxInitPool_ready hpb lookup main region readable
  exact ⟨left, initialized, base, limit, execution, post,
    ⟨ready.toUnified (fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc), Own.Rc.heapOk_empty,
      arrHeapCtorOk_empty _, extent⟩, hpool, hbelow⟩

end IxCC.Cfg.Rc.Proof.Array
