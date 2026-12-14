import IxCC.Cfg.Rc.Proof.Array.CellsRoot
import IxCC.Rt.Proof.LangBigReady

/-! # Entering a root with `Nat` arguments of any size (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Two harnesses place a root's `Nat` arguments before the root runs, and both leave the root's
entry in the same abstract state: the model's placement `placeNats H ns` (each natural by
`Own.Plain.placeNat`: the literal below `2^63`, a fresh counted leaf cell `natBody n` with one
reference from `2^63` on) on a ready unified heap, each placed value named by its argument word.

* `Rt.Loaded.callBig` places the arguments in memory with `Rt.placeNatArgs` (bump-allocated leaf
  cells, any size) and calls the root on the tagged words: `placeNatArgs_ready`.
* The cell layout's export `Rt.NatCells.rootWrapper` takes the arguments as untagged words
  (`< 2^64`) and allocates the cells with the array allocator: `rootWrapper_spec`.

The two memories are not claimed equal: both are ready for the same heap `placeNats H ns`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array
open IxCC.Lir (Word)
open IxCC.X86 (Memory)

/-- **`callBig`'s placement is the model's.** On a ready unified heap at `Heap true` with empty
free lists (as `cx_init` leaves it), `Rt.placeNatArgs ctx mem ns` placing the naturals `ns` as the
words `ws` in memory `mem'` realises the model's placement `placeNats H ns = (vs, H')`: each `vs`
value is named by its word, each placed cell is owned by the root (one external reference each),
the allocator stays ready with the free lists still empty, the heap keeps its counted shape, and
the addresses of `H`'s cells are kept. -/
theorem placeNatArgs_ready {ctx base limit : Word} {lists : Nat → List Word}
    (hempty : ∀ c, lists c = []) :
    ∀ {ns : List Nat} {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
      {ext : Nat → Nat} {bump : Word} {slots : List Slot} {ws : List Word} {mem' : Memory},
      UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists →
      Own.Rc.HeapOk H →
      Rt.placeNatArgs ctx mem ns = some (ws, mem') →
      ∃ (vs : List Own.RVal) (H' : Own.Heap true) (addresses' : AddressMap) (bump' : Word)
        (slots' : List Slot),
        placeNats H ns = (vs, H') ∧
        ListRel (fun v w => valueWord addresses' v = some w) vs ws ∧
        UnifiedAllocatorReady H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k vs) ctx base
          bump' limit slots' lists ∧
        Own.Rc.HeapOk H' ∧ (∀ l, l < H.size → addresses' l = addresses l)
  | [], H, addresses, mem, ext, bump, slots, ws, mem', ready, hHok, hp => by
    simp only [Rt.placeNatArgs, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨[], H, addresses, bump, slots, rfl, .nil,
      ready.congr_external (funext fun k => by simp [Own.Rc.refsIn]), hHok, fun _ _ => rfl⟩
  | n :: ns, H, addresses, mem, ext, bump, slots, ws, mem', ready, hHok, hp => by
    unfold Rt.placeNatArgs at hp
    cases h1 : Rt.placeNatArg ctx mem n with
    | none => rw [h1] at hp; cases hp
    | some p =>
      obtain ⟨w, m1⟩ := p
      rw [h1] at hp
      dsimp only at hp
      cases h2 : Rt.placeNatArgs ctx m1 ns with
      | none => rw [h2] at hp; cases hp
      | some q =>
        obtain ⟨ws', m2⟩ := q
        rw [h2] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        unfold Rt.placeNatArg at h1
        cases hw : natWord n with
        | some w0 =>
          rw [hw] at h1
          dsimp only at h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          have hlt := natWord_lt hw
          obtain ⟨vs, H', addresses', bump', slots', hplace, hwords, ready', hHok', hkept⟩ :=
            placeNatArgs_ready hempty ready hHok h2
          refine ⟨.lit (.nat n) :: vs, H', addresses', bump', slots', ?_, ?_, ?_, hHok', hkept⟩
          · simp only [placeNats, placeNat_small H hlt, hplace]
          · exact .cons (by simpa [valueWord] using hw) hwords
          · exact ready'.congr_external (funext fun k => by simp [Own.Rc.refsIn])
        | none =>
          rw [hw] at h1
          dsimp only at h1
          have hge : 2 ^ 63 ≤ n := Nat.le_of_not_lt fun hlt => by
            rw [natWord_of_lt hlt] at hw
            cases hw
          obtain ⟨cls, -, rfl, -, slots1, ready1⟩ :=
            Rt.placeLeaf_ready ready hHok hempty (n := n) hge h1
          have hHok1 := Rt.heapOk_alloc_natBody hHok n
          obtain ⟨vs, H', addresses', bump', slots', hplace, hwords, ready', hHok', hkept⟩ :=
            placeNatArgs_ready hempty ready1 hHok1 h2
          have hsize : (H.alloc .rc (Own.natBody n)).2.size = H.size + 1 := by
            simp [Own.Heap.alloc, Own.Heap.size]
          refine ⟨.loc H.size :: vs, H', addresses', bump', slots', ?_, ?_, ?_, hHok', ?_⟩
          · simp only [placeNats, placeNat_big H hge, hplace]
          · refine .cons ?_ hwords
            show addresses' H.size = some _
            rw [hkept H.size (by omega)]
            simp [placeAddr]
          · refine ready'.congr_external (funext fun k => ?_)
            simp only [Own.Rc.refsIn]
            omega
          · intro l hl
            rw [hkept l (by omega)]
            simp [placeAddr, Nat.ne_of_lt hl]

end IxCC.Cfg.Rc.Proof.Array.Cells
