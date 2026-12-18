import IxCC.Cfg.Rc.Proof.Array.CellsSlowEdge

/-! # The limb wrappers on the cell layout (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The `.packed .w64` `natToLimbs` and `natOfLimbs` wrappers (`Rt.Rc.Array.wrapToLimbs`,
`wrapOfLimbs`) read as statements about `NatRep`: `natOfLimbs` places its natural as the model
does (`Own.Plain.placeNat`), an immediate below `2^63` or a fresh leaf cell of one reference;
`natToLimbs` reads the word of its argument's natural. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot SlotKind)
open IxCC.Rt.Rc.Array
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)

/-- **The word of a placed natural**: under the allocator invariant, the word of the value the
model places for `n` (`Own.Plain.placeNat`) is `n`'s word, the immediate below `2^63` and a leaf
cell of one reference from `2^63` on. -/
theorem natRep_of_placeNat {H H' : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {ext : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot}
    {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H' addresses mem ext ctx base bump limit slots lists)
    {res : Own.RVal} {w : Word} {n : Nat} (hw : valueWord addresses res = some w)
    (hp : (res, H') = Own.Plain.placeNat H n) :
    res.natIn H' = some n ∧ NatRep mem n w ∧
      ((n < 2 ^ 63 ∧ w = UInt64.ofNat (2 * n + 1)) ∨
        ∃ cls cap limbs, NatCells.NatLeafCell mem w 1 cls cap limbs n) := by
  by_cases hlt : n < 2 ^ 63
  · rw [placeNat_small H hlt] at hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    rcases natIn_word h hw rfl with ⟨_, hw0⟩ | ⟨_, _, _, _, _, hv, -⟩
    · exact ⟨rfl, .inl ⟨hlt, hw0⟩, .inl ⟨hlt, hw0⟩⟩
    · cases hv
  · have hge : 2 ^ 63 ≤ n := by omega
    rw [placeNat_big H hge] at hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hcell : (H.alloc .rc (Own.natBody n)).2.cell? H.size =
        some (.live 1 .dyn (Own.natBody n)) := Own.Proof.alloc_cell .rc H _
    have hn : (Own.RVal.loc H.size).natIn (H.alloc .rc (Own.natBody n)).2 = some n := by
      simp only [Own.RVal.natIn, hcell]
      exact Own.natCell?_natBody hge
    rcases natIn_word h hw hn with ⟨hlt', _⟩ |
        ⟨l, refs, slot, cap, limbs, hv, hc, -, -, -, hwq, hleaf⟩
    · omega
    · cases hv
      rw [hcell] at hc
      cases hc
      subst hwq
      exact ⟨hn, .inr ⟨hge, _, NatLeafCell.view hleaf⟩, .inr ⟨_, _, _, hleaf⟩⟩

/-- **`natOfLimbs` places its natural** (`wrapOfLimbsK_spec` read through `NatRep`): the model's
result is `placeNat H n` for the natural `n` of the array's limbs, and the returned word is `n`'s
word, owned by the caller: the immediate below `2^63`, a leaf cell of one reference from `2^63`
on. Or the run stops for a resource. -/
theorem wrapOfLimbs_natRep {P : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : Nat}
    (hfn : P.funcs[fn]? = some (wrapOfLimbs (t.forKind (.packed .w64))))
    {H H' : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {ctx base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) {a : Own.RVal} {ws : List Word} {res : Own.RVal}
    (hc0 : ∀ v ∈ [a], ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed .w64) .ofLimbs) [a] ws)
    (hkIn : ∀ l, Own.RVal.loc l ∈ [a] → LiveArrKind addresses mem l (.packed .w64))
    (heval : Own.Plain.evalArr H .ofLimbs [a] none = .ok (res, H')) :
    ∃ w0 n, ws = [w0] ∧ (res, H') = Own.Plain.placeNat H n ∧
      ((∃ resW mem' bump' addresses' slots' lists' c,
        Returns1 P fn (env1 w0) mem ctx c resW mem' ∧
        UnifiedAllocatorReady H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [res]) ctx base
          bump' limit slots' lists' ∧
        valueWord addresses' res = some resW ∧
        (∀ l, l < H.size → addresses' l = addresses l) ∧
        NatRep mem' n resW ∧
        ((n < 2 ^ 63 ∧ resW = UInt64.ofNat (2 * n + 1)) ∨
          ∃ cls cap limbs, NatCells.NatLeafCell mem' resW 1 cls cap limbs n)) ∨
      ∃ r : Sem.Resource, ∀ rest, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep P)
        (Lir.State.mk mem ctx ({ fn, label := 0, pos := 0, env := env1 w0 } :: rest)) (clock + c)
        (.resource r)) := by
  obtain ⟨w0, hws, hout⟩ := wrapOfLimbsK_spec hok hfn h hHok hc0 hargs hkIn heval
  obtain ⟨fs, -, ls, -, hpl⟩ := evalArr_ofLimbs heval
  refine ⟨w0, _, hws, hpl, ?_⟩
  rcases hout with ⟨resW, mem', bump', addresses', slots', lists', c, hret, hready, -, hres,
    haddr, -⟩ | hstop
  · have hres' : valueWord addresses' res = some resW := hres
    obtain ⟨-, hrep, hshape⟩ := natRep_of_placeNat hready hres' hpl
    exact .inl ⟨resW, mem', bump', addresses', slots', lists', c, hret, hready,
      hres', haddr, hrep, hshape⟩
  · obtain ⟨r, -, hs⟩ := hstop; exact .inr ⟨r, hs⟩

/-- **`natToLimbs` reads its argument's natural** (`wrapToLimbsK_spec` with the argument read
through `NatRep`): the argument word `w0` is the word of the natural `n` the argument holds, and
the model's result is the empty array for `0` and otherwise a fresh array of `n`'s limbs. -/
theorem wrapToLimbs_natRep {P : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {fn : Nat}
    (hfn : P.funcs[fn]? = some (wrapToLimbs (t.forKind (.packed .w64))))
    {H H' : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {ctx base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) {v : Own.RVal} {ws : List Word} {res : Own.RVal}
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed .w64) .toLimbs) [v] ws)
    (heval : Own.Plain.evalArr H .toLimbs [v] = .ok (res, H')) :
    ∃ w0 n, ws = [w0] ∧ v.natIn H = some n ∧ NatRep mem n w0 ∧
      ((n = 0 ∧ res = .ctor0 (Fir.arrInfo 0) ∧ H' = H) ∨
        (0 < n ∧ res = .loc H.size ∧
          H' = (H.alloc .rc
            (Own.Plain.arrBody ((IxCC.NatRep.limbsOf n).map fun m => .lit (.nat m)))).2)) ∧
      ArrCallOutcomeK P fn (env1 w0) (.packed .w64) .toLimbs H H' res addresses mem
        (arrNextExternal ext .toLimbs [v] res) ctx base bump limit slots [v] := by
  obtain ⟨w0, hws, hout⟩ := wrapToLimbsK_spec hok hfn h hHok hargs heval
  subst hws
  obtain ⟨n, hn, hcase⟩ := evalArr_toLimbs heval
  have hw : valueWord addresses v = some w0 := by
    cases hargs with
    | cons hw _ => exact hw
  refine ⟨w0, n, rfl, hn, ?_, hcase, hout⟩
  rcases natIn_word h hw hn with ⟨hlt, rfl⟩ | ⟨_, _, _, _, _, -, -, -, -, -, rfl, hleaf⟩
  · exact .inl ⟨hlt, rfl⟩
  · exact .inr ⟨hleaf.ge, _, NatLeafCell.view hleaf⟩

end IxCC.Cfg.Rc.Proof.Array.Cells
