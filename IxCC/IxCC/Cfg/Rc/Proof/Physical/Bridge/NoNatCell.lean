import IxCC.Cfg.Rc.Proof.Physical.Bridge.CtorInvariant
import IxCC.Rt.Rc.Proof.NoNatCell
import IxCC.Rt.Rc.Gen.Proof.LiveMemory
import IxCC.Own.Semantics

/-! # No natural's cell on the array-free route (lane N, R-2b-1)

`Own.NoNatCell` (`Rt/Rc/Proof/NoNatCell.lean`) says that no live cell of a heap is a natural's.
The array-free route's table invariant `HeapCtorOk`, which the simulation already carries
(`HeapState.compatible`), implies it in either mode (`HeapCtorOk.noNatCell`): a table constructor
has no scalar field, a natural's cell has one. -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Proof.Physical.Bridge

variable {nc : Bool}
open IxCC IxCC.Own

/-- The array-free route's table invariant excludes a natural's cell, in either mode. -/
theorem HeapCtorOk.noNatCell {T : Rt.Lower.Tables} {H : Heap nc} (h : HeapCtorOk T H) :
    NoNatCell H := fun l rc m b hc =>
  natCellAt_of_ctor_ne (ne_natInfo_of_nscalar (h l rc m b hc).1.scanned)

/-! ## The default reading of the machine-side heap facts

The counted runtime's heap relations read a heap only through its cells (`cell?`, `size`), with the
same text in either mode, so a fact about `H` is the same fact about its default reading
`H.toDefault`; and a right-hand side evaluated on a heap with no natural's cell has the same value
on the default reading (`NoNatCell.evalRhs_toDefault`). Machine-side lemmas stated over the default
heap then apply to `H.toDefault`. -/

theorem _root_.IxCC.Rt.Rc.Gen.HeapLive.toDefault {H : Heap nc}
    {addresses : Rt.Rc.Procs.AddressMap}
    {mem : X86.Memory} (h : Rt.Rc.Gen.HeapLive H addresses mem) :
    Rt.Rc.Gen.HeapLive H.toDefault addresses mem :=
  ⟨h.cell, h.fields_live, h.disjoint⟩

theorem HeapCtorOk.toDefault {T : Rt.Lower.Tables} {H : Heap nc} (h : HeapCtorOk T H) :
    HeapCtorOk T H.toDefault := h

theorem _root_.IxCC.Own.Rc.HeapOk.toDefault {H : Heap nc} (h : Own.Rc.HeapOk H) :
    Own.Rc.HeapOk H.toDefault := h

/-- A right-hand side evaluated on a heap with no natural's cell: the same value on the default
reading, whose result heap is the default reading of the result heap. -/
theorem _root_.IxCC.Own.NoNatCell.evalRhs_toDefault {H H' : Heap nc} (hno : NoNatCell H)
    {pol : AllocPol} {T : Own.Tables} {ρ : Own.Env} {rhs : Own.Rhs} {v : RVal}
    (h : Own.evalRhs pol T ρ H rhs = .ok (v, H')) :
    Own.evalRhs pol T ρ H.toDefault rhs = .ok (v, H'.toDefault) := by
  cases rhs with
  | fir r =>
    cases r with
    | arg a =>
      simp only [Own.evalRhs] at h ⊢
      split at h
      · simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp_all
      · cases h
    | prim op as =>
      cases ha : Own.evalArgs ρ as with
      | none => simp [Own.evalRhs, ha] at h
      | some vs =>
        cases hr : Own.primResult T op vs with
        | ok w =>
          simp [Own.evalRhs, ha, hr, Sem.Result.map, Sem.Result.bind] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [Own.evalRhs, ha, hr, Sem.Result.map, Sem.Result.bind]
        | _ => simp [Own.evalRhs, ha, hr, Sem.Result.map, Sem.Result.bind] at h
    | _ => simp [Own.evalRhs] at h
  | alloc c as _ =>
    cases ha : Own.evalArgs ρ as with
    | none => simp [Own.evalRhs, ha] at h
    | some vs =>
      by_cases hlen : vs.length = c.arity
      · cases hf : c.fieldless
        · simp [Own.evalRhs, ha, hlen, hf, Heap.alloc] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [Own.evalRhs, ha, hlen, hf, Heap.alloc, Heap.toDefault]
        · simp [Own.evalRhs, ha, hlen, hf] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [Own.evalRhs, ha, hlen, hf]
      · simp [Own.evalRhs, ha, hlen] at h
  | proj x c i =>
    cases hx : ρ.get? x with
    | none => simp [Own.evalRhs, hx] at h
    | some w =>
      cases hw : RVal.asCtor T.known H w with
      | none => simp [Own.evalRhs, hx, hw] at h
      | some p =>
        obtain ⟨c', fs⟩ := p
        have hw' : RVal.asCtor T.known H.toDefault w = some (c', fs) :=
          (hno.asCtor_eq _ _).symm.trans hw
        by_cases heq : c' = c
        · subst heq
          cases hf : fs[i]? with
          | none => simp [Own.evalRhs, hx, hw, hf, Sem.Result.ofOption,
              Sem.Result.map, Sem.Result.bind] at h
          | some u =>
            simp [Own.evalRhs, hx, hw, hf, Sem.Result.ofOption,
              Sem.Result.map, Sem.Result.bind] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [Own.evalRhs, hx, hw', hf, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind]
        · simp [Own.evalRhs, hx, hw, heq] at h

end IxCC.Cfg.Rc.Proof.Physical.Bridge
