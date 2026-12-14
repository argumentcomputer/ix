import IxCC.Cfg.Rc.Proof.Array.CellsResultAt

/-! # Results of the cells induction at another result (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`cellsResultAt_of_eq` rewrites the source result of a `CellsResultAt`; `CellsResultAt.retMap`
carries each returned state to another result position (other frames below, other result width,
shape, uniqueness), keeping traps, timeouts and heap exhaustion. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array

/-- One step of `Sem.later` at a clock whose computation is known, under a bind. -/
theorem later_succ_bind {α β : Type} {c : Nat} {g : Nat → Sem.Result α}
    {h : α → Sem.Result β} {r : Sem.Result α} (hr : g c = r) :
    (Sem.later (c + 1) g).bind h = r.bind h := by
  rw [Sem.later_succ, hr]

/-- A result equal to `r'` has the `CellsResultAt` of `r'`. -/
theorem cellsResultAt_of_eq {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes clock : Nat}
    {initial : Lir.State} {callers : List Lir.Frame} {r r' : Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop} {retW : Option Src.Width}
    {retWord : Bool} {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    (h : r = r')
    (result : CellsResultAt P pairs lp H addresses mem external context base limit regionBytes
      clock initial callers r' ctors retUniq priv retW retWord retShape strictCtor0 retDun) :
    CellsResultAt P pairs lp H addresses mem external context base limit regionBytes clock
      initial callers r ctors retUniq priv retW retWord retShape strictCtor0 retDun := by
  subst h
  exact result

/-- **A result carried to another result position**: each returned state of the first position
(with frames on `callers₁`) is followed by a run to a returned state of the second position (with
frames on `callers₂`), or by heap exhaustion. Traps, timeouts and heap exhaustion are kept. -/
theorem CellsResultAt.retMap {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes clock : Nat}
    {initial : Lir.State} {callers₁ callers₂ : List Lir.Frame} {result : Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {priv : Nat → Prop} {strictCtor0 : Bool}
    {retUniq₁ retUniq₂ retWord₁ retWord₂ retDun₁ retDun₂ : Bool}
    {retW₁ retW₂ : Option Src.Width} {retShape₁ retShape₂ : Fir.Shape.ShapeCert × Shape.Shape}
    (execution : CellsResultAt P pairs lp H addresses mem external context base limit
      regionBytes clock initial callers₁ result ctors retUniq₁ priv retW₁ retWord₁ retShape₁
      strictCtor0 retDun₁)
    (hret : ∀ logical (r : CellsReturned P pairs lp H addresses mem external context base limit
        regionBytes logical ctors retUniq₁ priv retW₁ retWord₁ retShape₁ strictCtor0 retDun₁),
      (∃ (r' : CellsReturned P pairs lp H addresses mem external context base limit
          regionBytes logical ctors retUniq₂ priv retW₂ retWord₂ retShape₂ strictCtor0 retDun₂)
          (cost : Nat),
        Sem.Star (Lir.semStep lp) { mem := r.memory, ctx := context, stack := r.frame :: callers₁ }
          cost { mem := r'.memory, ctx := context, stack := r'.frame :: callers₂ }) ∨
      FailsHeap lp { mem := r.memory, ctx := context, stack := r.frame :: callers₁ }) :
    CellsResultAt P pairs lp H addresses mem external context base limit regionBytes clock
      initial callers₂ result ctors retUniq₂ priv retW₂ retWord₂ retShape₂ strictCtor0
      retDun₂ := by
  cases result with
  | ok logical =>
    rcases execution with ⟨r, cost, trace⟩ | failed
    · rcases hret logical r with ⟨r', more, post⟩ | failed
      · exact .inl ⟨r', cost + more, trace.trans post⟩
      · exact .inr (failed.prefix trace)
    · exact .inr failed
  | trap => exact execution
  | timeout => exact execution
  | resource _ => exact execution
  | stuck => trivial

end IxCC.Cfg.Rc.Proof.Array.Cells
