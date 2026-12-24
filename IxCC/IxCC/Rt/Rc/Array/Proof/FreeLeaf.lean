import IxCC.Rt.Rc.FreeLeaf
import IxCC.Rt.Rc.Array.Proof.UnifiedRelease
import IxCC.Rt.Rc.Array.Proof.UnifiedOpsHelpers

/-! # The static drop over the unified counted heap (`IxCC.Rt.Rc.Array.Proof.FreeLeaf`)

`freeLeaf_release_unified`: calling `Gen.freeLeaf` on the word of a value that is an immediate, or
the only reference to a live cell whose fields hold no reference, performs exactly
`Own.Rc.dropAll H [value]` (the same step of the owned semantics as `Gen.decArr`'s release, compare
`decArr_release_unified_tags`), keeps the allocator invariant and returns the marker's dummy `1`.
The hypothesis `hleaf` is what the release's classification provides (`Cfg.Rc.DropUniq`: the
released variable is statically unique, so its cell is `live 1 .dyn`; its shape is a packed array,
so its elements are raw words). The run reads no count word: `freeLeaf`'s text is two loads (class
byte, free-list head) and two stores (the cell's first word, the head). Lane D, D2. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

variable {nc : Bool}

open Lir
open IxCC.Own (RVal Heap Body)
open IxCC.Own.Rc (Balance refsIn setCell dropAll releaseOne balance_free)
open IxCC.Rt.Proof (WordAt addr_toNat)
open IxCC.Rt.Rc (maxClass classBytes)
open IxCC.Rt.Rc.Gen (freeLeaf ProtectedFrame)
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot freeHeadAddress recycleParent)
open IxCC.X86 (Memory)

/-- **Specification of the static drop.** On a value that is an immediate, or the only reference
(`live 1 .dyn`) to a cell whose fields hold no reference, `Gen.freeLeaf` performs
`dropAll H [value]`, keeps `UnifiedAllocatorReady` with the value's token gone, writes only the
cell's first word and its class's free-list head (`ProtectedFrame`, `LiveTagPreserved`), keeps every
reserved slot and every byte inside one (`ReservedKept`, `ReservedFrame`), charges nothing, and
returns `1`. -/
theorem freeLeaf_release_unified_kept {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some freeLeaf)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {value : RVal} {word context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem
      (fun location => external location + refsIn location [value])
      context base bump limit slots lists)
    (hw : valueWord addresses value = some word)
    (hleaf : ∀ l, value = .loc l → ∃ body, heap.cell? l = some (.live 1 .dyn body) ∧
      ∀ k, refsIn k body.fields = 0) :
    ∃ heap' mem' slots' lists', ReservedKept slots slots' ∧ ReservedFrame slots mem mem' ∧
      dropAll heap [value] = some heap' ∧
      UnifiedAllocatorReady heap' addresses mem' external context base bump limit slots' lists' ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved heap' addresses mem mem' ∧
      Returns1 P fn (decArrEnv word) mem context 0 1 mem' := by
  by_cases hloc : ∃ l, value = .loc l
  · obtain ⟨l, rfl⟩ := hloc
    obtain ⟨body, hc, hsc⟩ := hleaf l rfl
    have hbal : Balance heap external ((some (RVal.loc l)).toList ++ unifiedCursorTokens []) :=
      fun k => by
        have := h.idle.balance k
        simp only [Option.toList_none, Option.toList_some, unifiedCursorTokens, List.map_nil,
          List.flatten_nil, List.append_nil, refsIn] at this ⊢
        omega
    have hstart : UnifiedReleaseInvariant heap addresses mem external (some (.loc l)) []
        context base bump limit slots lists := { h.idle with balance := hbal }
    obtain ⟨_, slot, hsm, hsk, ha, hcell⟩ := hstart.live_slot hc
    have hweq : word = slot.address := by
      simp only [valueWord] at hw; exact Option.some.inj (hw.symm.trans ha)
    subst hweq
    obtain ⟨idx, hidxLt, rfl⟩ := List.getElem_of_mem hsm
    have hidx := List.getElem?_eq_getElem hidxLt
    -- The cell's first eight bytes, its class byte and its alignment, from either layout.
    have hparts : (∀ j < 8, mem.readable (slots[idx].address + UInt64.ofNat j) = true ∧
          mem.writable (slots[idx].address + UInt64.ofNat j) = true) ∧
        loadWord mem .w8 .zero (slots[idx].address + 1) = some (UInt64.ofNat slots[idx].cls) ∧
        slots[idx].address.toNat % 8 = 0 := by
      cases hcell with
      | ctor hkey hcls hgc =>
        have h16 : 16 ≤ classBytes slots[idx].cls := by rw [hcls]; exact hgc.bytes.1
        refine ⟨fun j hj => ?_, by rw [hcls]; exact hgc.class_load, hgc.aligned⟩
        have hcb : classBytes slots[idx].cls = Gen.cellBytesOf body.ctor := by rw [hcls]; rfl
        exact ⟨hgc.readable j (by omega), hgc.writable j (by omega)⟩
      | arr hctor hne k _ cap xs hac hwords =>
        have h24 : 24 ≤ classBytes slots[idx].cls := hac.shell.classBytes_ge_24
        exact ⟨fun j hj => hac.shell.access j (by omega), hac.shell.class_load, hac.shell.aligned⟩
      | nat _ _ _ _ hlc _ =>
        have h24 : 24 ≤ classBytes slots[idx].cls := hlc.cell.shell.classBytes_ge_24
        exact ⟨fun j hj => hlc.cell.shell.access j (by omega), hlc.cell.shell.class_load,
          hlc.cell.shell.aligned⟩
    obtain ⟨hacc, hclsLoad, hal⟩ := hparts
    obtain ⟨slots', lists', hkept, hinv, hprot, htag, hhead, hw1, hw2⟩ :=
      recycle_unique_leaf_kept hstart hc hidx hsk ha hacc hsc
    have hres : ReservedFrame slots mem (recycleParent mem context (UInt64.ofNat slots[idx].cls)
        slots[idx].address ((lists slots[idx].cls).headD 0)) := by
      have hsm' := List.getElem_mem hidxLt
      have hv := hstart.slot_valid _ hsm'
      have hb := hstart.bounds
      have h8 := hstart.slot_bytes_pos hsm'
      have f1 := MemFrame.write mem .w64 slots[idx].address ((lists slots[idx].cls).headD 0)
        (by simp [X86.Width.bytes]; omega)
      have f2 := MemFrame.write (mem.write .w64 slots[idx].address ((lists slots[idx].cls).headD 0))
        .w64 (freeHeadAddress context (UInt64.ofNat slots[idx].cls)) slots[idx].address
        (hstart.head_fit hv.2.1)
      exact hstart.reservedFrame_push hsm' (by rw [hsk]; intro h'; cases h')
        ((f1.mono (fun k hk => Or.inl (by unfold Span at hk; simpa [X86.Width.bytes] using hk))).trans
          (f2.mono (fun k hk => Or.inr (by unfold Span at hk; simpa [X86.Width.bytes] using hk))))
    have hptr : Cond.holds .tnz .w64 slots[idx].address (UInt64.ofNat 1) = false := by
      have hbit : (slots[idx].address &&& 1).toNat = 0 := by
        rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
        omega
      have hbit0 : (slots[idx].address &&& 1) = 0 := UInt64.toNat_inj.mp (by simpa using hbit)
      simp [Cond.holds, X86.Width.truncate, X86.Width.mask, hbit0]
    have hdrop : dropAll heap [.loc l] = some (setCell heap l .dead) := by
      have hrel : releaseOne heap (.loc l) [] = some (setCell heap l .dead, body.fields ++ []) := by
        simp [releaseOne, hc]
      have hdropEq : dropAll (setCell heap l .dead) (body.fields ++ []) =
          dropAll (setCell heap l .dead) [] := by
        apply dropAll_sameRefs (balance_free hc hstart.balance)
        intro k; simp [hsc k, refsIn, unifiedCursorTokens]
      rw [dropAll, hrel]
      dsimp only
      rw [hdropEq]
      simp [dropAll]
    refine ⟨setCell heap l .dead, _, slots', lists', hkept, hres, hdrop, h.after_protected hprot hinv, hprot,
      htag, ?_⟩
    let e2 := ((decArrEnv slots[idx].address).insert 1 (UInt64.ofNat slots[idx].cls)).insert 2
      ((lists slots[idx].cls).headD 0)
    refine returns1_of_star (lbl := 1) (env' := e2) hfn rfl rfl (by arg_eval) (fun rest => ?_)
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold decArrEnv; arg_eval) (by arg_eval) hptr
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by decide) rfl
      (rhs_load_eval (cellAddr_eval_1 (by unfold decArrEnv; env_lookup)) hclsLoad) ?_
    refine star_assign hfn rfl (by decide) rfl
      (rhs_load_eval (ctxHead_eval (by env_lookup)) hhead) ?_
    refine star_store hfn rfl (by decide) rfl (cellAddr0_eval (by unfold decArrEnv; env_lookup))
      (by arg_eval) hw1 ?_
    refine star_store hfn rfl (by decide) rfl (ctxHead_eval (by env_lookup))
      (by unfold decArrEnv; arg_eval) hw2 ?_
    exact .refl _
  · have hnonloc : ∀ l, value ≠ .loc l := fun l he => hloc ⟨l, he⟩
    have hodd : Cond.holds .tnz .w64 word (UInt64.ofNat 1) = true := valueWord_nonloc_odd hw hnonloc
    have hext : (fun location => external location + refsIn location [value]) = external := by
      funext k
      cases value with
      | loc l => exact absurd rfl (hnonloc l)
      | lit _ | ctor0 _ | erased => simp [refsIn]
    refine ⟨heap, mem, slots, lists, ReservedKept.refl slots, ReservedFrame.refl slots mem,
      dropAll_nonloc hnonloc, h.congr_external hext,
      ProtectedFrame.refl mem context base bump, LiveTagPreserved.refl heap addresses mem, ?_⟩
    refine returns1_of_star (lbl := 2) (env' := decArrEnv word) hfn rfl rfl (by arg_eval)
      (fun rest => ?_)
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold decArrEnv; arg_eval) (by arg_eval) hodd
      (evalArgs_nil _) rfl rfl ?_
    exact .refl _

/-- **Specification of the static drop** (`freeLeaf_release_unified_kept` without the reserved-slot
facts). -/
theorem freeLeaf_release_unified {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some freeLeaf)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {value : RVal} {word context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem
      (fun location => external location + refsIn location [value])
      context base bump limit slots lists)
    (hw : valueWord addresses value = some word)
    (hleaf : ∀ l, value = .loc l → ∃ body, heap.cell? l = some (.live 1 .dyn body) ∧
      ∀ k, refsIn k body.fields = 0) :
    ∃ heap' mem' slots' lists',
      dropAll heap [value] = some heap' ∧
      UnifiedAllocatorReady heap' addresses mem' external context base bump limit slots' lists' ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved heap' addresses mem mem' ∧
      Returns1 P fn (decArrEnv word) mem context 0 1 mem' := by
  obtain ⟨heap', mem', slots', lists', -, -, hrest⟩ := freeLeaf_release_unified_kept hfn h hw hleaf
  exact ⟨heap', mem', slots', lists', hrest⟩

end IxCC.Rt.Rc.Array
