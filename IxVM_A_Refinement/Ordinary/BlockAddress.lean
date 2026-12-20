import IxVM_A_Refinement.Ordinary.AddressProof

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM.Refinement IxVM.Consistency
open Aiur.Generic.Refinement.Stream (loadValue_extend)

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 100000

private theorem Width32.reverse {h m : Heap F} {p raw : SV}
    (ext : Heap.Extends h m) (load : loadValue h p = .ok raw) (later : Width32 m p) :
    Width32 h p := by
  obtain ⟨xs, loaded, size⟩ := later
  have same := Except.ok.inj ((loadValue_extend ext load).symm.trans loaded)
  exact ⟨xs, same ▸ load, size⟩

private theorem memberWidth {calls cs : List (Call F)} {rc block originals np nl output : SV}
    {h m : Heap F} {raw head tail : SV}
    (bound : Bounded calls) (sub : ∀ cl ∈ cs, cl ∈ calls)
    (loaded : loadValue h block = .ok raw)
    (list : loadValue h originals = .ok (.construct Core.addrListEnum "Cons" [head, tail]))
    (visit : ObsFn Obs.W "KernelModeled::check_originals"
      [rc, block, originals, np, nl, .field 0] h output m cs) : Width32 h block := by
  match Obs.«KernelModeled::check_originals».obs visit with
  | .Nil (ld_bolbylmd := nil) .. =>
    exact absurd (Value.construct.inj (Except.ok.inj (list.symm.trans nil))).2.1 (by decide)
  | .Cons (cs_dhuytgng := loads) (ev_fnvkiccg := load) (ld_gyhswifc := held)
      (ev_rvcqomfz := owner) (heq_jvyjquuw := correct) (hc_gtnunfxa := children) .. =>
    have inside : ∀ cl ∈ loads, cl ∈ calls := fun cl hit => sub cl (by rw [children]; simp [hit])
    obtain ⟨_, _, _, _, _, _, _, _, base, _⟩ :=
      targetParent (RomBound.bounded_mono bound inside) load held
    rw [correct] at owner
    obtain ⟨_, compare⟩ := comparedTail owner
    exact Width32.reverse load.heap_extends loaded (tailRight base compare)

/-- The address comparison on the first member fixes the exact width
of the input tuple. Its bytes are those checked at the loader. -/
theorem blockAddress {calls cs : List (Call F)} {rc block result : SV} {h m : Heap F}
    (bound : Bounded calls) (sub : ∀ cl ∈ cs, cl ∈ calls)
    (run : ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, block] h result m cs) :
    ∃ b, AddressRef h b block := by
  match Obs.«KernelModeled::check_modeled_block».obs run with
  | .run (ev_wnggyske := hint) (ev55 := check) (hc80 := parts) .. =>
    match Obs.«KernelModeled::family_locator».obs hint with
    | .run (ld_vmueoziv := loaded) .. =>
      match Obs.«KernelModeled::check_family».obs check with
      | .run (ev_spdgszmw := clean) (ev_yqjbwijz := order) (ev_tffdhkaf := load)
          (ev601 := length) (ev634 := count) (ev664 := params) (ev_fhwfbkbu := build)
          (ev_srfmazjk := roles) (ev_khhwlndz := elim) (ev_gewhgzoi := first)
          (hc1474 := children) .. =>
        have pre := hint.heap_extends.trans (clean.heap_extends.trans order.heap_extends)
        have after := load.heap_extends.trans <| length.heap_extends.trans <| count.heap_extends.trans <|
          params.heap_extends.trans <| build.heap_extends.trans <| roles.heap_extends.trans elim.heap_extends
        obtain ⟨bytes, _, _, _, _, _, _, _, _, pins, _⟩ :=
          Ingress.load_verified_constant_spec (loadValue_extend pre loaded) load
        have digest : DigestAt h block ⟨bytes.toArray⟩ := ⟨_, _, rfl, loaded, pins⟩
        match Obs.«KernelModeled::block_elim».obs elim with
        | .run (ld11 := cons) .. =>
          have ext := pre.trans after
          have wide := memberWidth bound (fun cl hit => sub cl (by rw [parts, children]; simp [hit]))
            (loadValue_extend ext loaded) (loadValue_extend elim.heap_extends cons) first
          obtain ⟨b, base, _⟩ := (Width32.reverse ext loaded wide).base (Heap.Extends.refl _) digest
          exact ⟨b, base⟩

end IxVM_A.Ordinary
