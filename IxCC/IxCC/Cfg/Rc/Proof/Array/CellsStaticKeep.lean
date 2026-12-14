import IxCC.Cfg.Rc.Proof.Array.CellsSlow
import IxCC.Rt.Rc.Array.Proof.DecArr

/-! # A counted release keeps the static leaf cells (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Static leaf cells of program literals sit in `.reserved` arena slots (`StaticHome`), below the
bump pointer. A release by `Rt.Rc.Gen.decArr` writes count words of live cells, the free-list
links of the cells it frees and the class heads; none of these bytes is in a reserved slot. The
release theorems (`decArr_release_unified_tags_kept`) state only `ProtectedFrame`, which says
nothing about bytes in `[base, bump)`. `DecArrKeepsStatics` is the missing frame fact, stated as a
proposition the release proofs can discharge once and every step that releases can assume. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (UnifiedAllocatorReady Returns0 decArrEnv)
open IxCC.Lir (Word)
open IxCC.X86 (Memory)

/-- **A release by `decArr` keeps every static leaf cell.** From an idle allocator state holding the
released value's reference outside the heap, with the static cells of `S` each in a reserved slot,
the memory `decArr` returns with still holds every static cell of `S`. -/
def DecArrKeepsStatics : Prop :=
  ∀ (lp : Lir.Program) (fn : Nat), lp.funcs[fn]? = some Rt.Rc.Gen.decArr →
    ∀ (H : Own.Heap true) (addresses : AddressMap) (mem : Memory) (ext : Nat → Nat)
      (ctx base bump limit : Word) (slots : List Slot) (lists : Nat → List Word)
      (S : StaticSet) (v : Own.RVal) (w : Word) (c : Nat) (mem' : Memory),
      UnifiedAllocatorReady H addresses mem (fun k => ext k + Own.Rc.refsIn k [v]) ctx base bump
        limit slots lists →
      StaticNatCells mem S → StaticHome slots S → valueWord addresses v = some w →
      Returns0 lp fn (decArrEnv w) mem ctx c mem' → StaticNatCells mem' S

end IxCC.Cfg.Rc.Proof.Array.Cells
