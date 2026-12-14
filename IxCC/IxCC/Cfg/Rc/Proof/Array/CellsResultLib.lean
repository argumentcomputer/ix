import IxCC.Cfg.Rc.Proof.Array.CellsActivation
import IxCC.Cfg.Rc.Proof.Array.CellsLibraryTransfer

/-! # Results of the cell lowering under the library's stops (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`LibStopped lp' lp lib`: `lp` is `lp'` with the overflow stops of the functions of `lib` made heap
stops (`CellsLibraryTransfer.lean`). A result of a run of `lp'` is a result of the same run of
`lp` (`CellsResultAt.libStopped`): a return reaches the same frame at the same `ret` terminator
(`RetAt.libStopped`: `libStopBlock` keeps every block whose terminator is not the overflow stop),
a trap is the same trap, a timeout the same timeout, and a heap stop the same heap stop. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array

section
variable {lp' lp : Lir.Program} {lib : Nat → Bool}

/-- A frame at a `ret` terminator of `lp'` is at the same terminator in `lp`. -/
theorem RetAt.libStopped (h : LibStopped lp' lp lib) {frame : Lir.Frame} {word : Lir.Word}
    (ret : RetAt lp' frame word) : RetAt lp frame word := by
  obtain ⟨hdsts, F, lb, la, hF, hb, hpos, hterm, heval⟩ := ret
  have hf := h.funcs frame.fn
  rw [hF] at hf
  cases hl : lib frame.fn with
  | false =>
    simp only [hl, Option.map_some, Bool.false_eq_true, ↓reduceIte] at hf
    exact ⟨hdsts, F, lb, la, hf, hb, hpos, hterm, heval⟩
  | true =>
    simp only [hl, Option.map_some, ↓reduceIte] at hf
    have hkeep : libStopBlock lb = lb := by
      unfold libStopBlock
      rw [hterm]
    refine ⟨hdsts, libStopFunc F, lb, la, hf, ?_, hpos, hterm, heval⟩
    simp only [libStopFunc, Array.getElem?_map, hb, Option.map_some, hkeep]

/-- A trap of `lp'` is a trap of `lp`. -/
theorem step_trap_libStopped (h : LibStopped lp' lp lib) {s : Lir.State}
    (trap : Lir.step lp' s = .trap) : Lir.step lp s = .trap := by
  rw [step_libStopped h, trap]
  split <;> rfl

/-- **A result of `lp'` is a result of `lp`.** -/
theorem CellsResultAt.libStopped (h : LibStopped lp' lp lib) {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {origin : Own.Heap true} {originAddresses : AddressMap}
    {originMem : X86.Memory} {S : StaticSet} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock : Nat} {initial : Lir.State}
    {callers : List Lir.Frame} {result : Sem.Result Fir.Val} {ctors : List Lam.CtorInfo}
    {retUniq : Bool} {priv : Nat → Prop} {retW : Option Src.Width} {retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    (hr : CellsResultAt P pairs lp' origin originAddresses originMem S external context base
      limit regionBytes clock initial callers result ctors retUniq priv retW retWord retShape
      strictCtor0 retDun) :
    CellsResultAt P pairs lp origin originAddresses originMem S external context base limit
      regionBytes clock initial callers result ctors retUniq priv retW retWord retShape
      strictCtor0 retDun := by
  cases result with
  | ok logical =>
    rcases hr with ⟨after, cost, run⟩ | failure
    · exact .inl ⟨{ after with terminator := RetAt.libStopped h after.terminator }, cost,
        Star.libStopped h run⟩
    · exact .inr (FailsHeap.libStopped h failure)
  | trap =>
    rcases hr with ⟨cost, final, run, trap⟩ | failure
    · exact .inl ⟨cost, final, Star.libStopped h run, step_trap_libStopped h trap⟩
    · exact .inr (FailsHeap.libStopped h failure)
  | timeout =>
    rcases hr with timeout | heap
    · rcases Reaches.libStopped h timeout with timeout | ⟨absurd, -⟩
      · exact .inl timeout
      · cases absurd
    · exact .inr (Reaches.libStopped_heap h heap)
  | resource _ => exact FailsHeap.libStopped h hr
  | stuck => trivial

end

end IxCC.Cfg.Rc.Proof.Array.Cells
