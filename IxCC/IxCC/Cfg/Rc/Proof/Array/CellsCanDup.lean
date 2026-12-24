import IxCC.Cfg.Rc.Proof.Array.CellsActivation

/-! # Duplicable values of a cells activation

A value the owned state denotes is duplicable (`Own.Rc.CanDup`) in the allocator's heap, and so is
the frame's value of every available register. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-- **A denoted value is duplicable** in a big-`Nat` heap the allocator holds: a live cell is
placed in a slot with a positive count. -/
theorem canDup_of_den_cells {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {context base bump limit : Lir.Word} {slots : List Slot}
    {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {v : Own.RVal} {w : Fir.Val} (hd : Own.Proof.Den H v w) : Own.Rc.CanDup H v := by
  cases v with
  | lit _ | ctor0 _ | erased => trivial
  | loc l =>
    unfold Own.Proof.Den Own.Heap.value? at hd
    cases hcl : H.cell? l with
    | none => simp [Own.toFir, hcl] at hd
    | some c =>
      cases c with
      | dead => simp [Own.toFir, hcl] at hd
      | live rc m bd =>
        obtain ⟨rfl, _⟩ := ready.idle.placed l rc m bd hcl
        obtain ⟨_, _, _, _, _, hlc⟩ := ready.idle.live_slot hcl
        show 0 < Own.Rc.dynCount H l
        simp only [Own.Rc.dynCount, hcl]
        exact hlc.positive

/-- **An available register's value is duplicable**: the owned state denotes it (`den`), the
frame's environment holds the same value (`At`), and a denoted value is duplicable. -/
theorem CellsActivation.canDup_avail {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {lp : Lir.Program}
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry} {k : Own.Plain.Code}
    {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {sets : ArrayUniq.ProgramUniqSets} {uniqVars : Src.NatSet}
    {noEnsure : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins k bound function source target borrows uniqs
      retUniq priv rslots slotVals jUniqs sets uniqVars noEnsure duns retDun jDuns)
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses memory (Own.Rc.holdRoots external
      (roots ++ slotVals)) context base bump limit slots lists)
    {y : Fir.Var} (hy : Γ.avail y = true) {u : Own.RVal} (hu : source.env.get? y = some u) :
    Own.Rc.CanDup H u := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  obtain ⟨v, w, hv, -, hden⟩ := before.owned.den y hy
  have : u = v := Option.some.inj (hu.symm.trans (sub y v hv))
  subst this
  exact canDup_of_den_cells ready hden

end IxCC.Cfg.Rc.Proof.Array.Cells
