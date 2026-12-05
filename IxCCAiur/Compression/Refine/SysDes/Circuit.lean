import IxCCAiur.Compression.Refine.SysDes.CircuitRecord

/-! Parsing the circuit list and its canonical verifying-key material. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.SysDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV Stream)
open Aiur.Library.List (RepList repList_heapMono₂)

/-- **`read_sys_circuits_n(s, c)`** reads `c` circuits and their transcript limbs: the mirror's
`readSysCircuitsN`. -/
theorem read_sys_circuits_n_obs : ∀ (c : Nat) {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon c → Stream h l s →
    ObsFn W "SystemDeserialize::read_sys_circuits_n" [s, natV c] h r h' cs →
    Heap.Extends h h' ∧ ∃ cl lim l' cv lv q,
      readSysCircuitsN (ofBytes l) c = { ok := 1, val := cl, limbs := lim, rest := ofBytes l' } ∧
      r = .tuple [cv, lv, q] ∧ RepSysCircuitList h' cl cv ∧ RepU64List h' lim lv ∧
      Stream h' l' q := by
  intro c
  induction c with
  | zero =>
    intro l s r h h' cs _ hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_circuits_n».obs ev with
      ⟨m1, m2, _, h2, h3, h4, h5, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _⟩
    · subst h3 h4 h5
      have e1 := Heap.Extends.snoc h
        (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>»
          "Nil" [])
      have e2 := Heap.Extends.snoc (h ++ [.construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>» "Nil" []])
        (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>» "Nil" [])
      refine ⟨e1.trans e2, .nil, .nil, l, _, _, s, by simp [readSysCircuitsN], h2, ?_, ?_,
        stream_mono (e1.trans e2) hs⟩
      · unfold RepSysCircuitList
        rw [sysCircuitNodeEnum_eq]
        exact repList_heapMono₂ _ repSysCircuit_mono e2 (repList_nil_snoc _ _ h)
      · unfold RepU64List
        rw [u64NodeEnum_eq]
        exact repList_nil_snoc _ _ _
    · exact absurd (by simp) h1
  | succ c ih =>
    intro l s r h h' cs hc hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_circuits_n».obs ev with
      ⟨m1, m2, h1, _, _, _, _, _⟩ |
      ⟨m1, _, xx, xxl, xj, m2, _, vsub, xrest, xlrest, xj2, vr, m3, m4, _, _, h2, h3, h4, h5, h6, h7,
        h8, _⟩
    · exact absurd h1 (natV_succ_ne_zero hc)
    · obtain ⟨ext1, cc, w0, w1, w2, w3, w4, w5, w6, l1, hmc, hrepc, rfl, o0, o1, o2, o3, o4, o5,
        o6, q1⟩ := read_sys_circuit_step hs h2
      obtain rfl := natV_sub_one h3
      obtain ⟨ext2, cl, lim, l', cv, lv, q, hmir, hrr, hrepl, hrepw, hq⟩ :=
        ih (Nat.lt_of_succ_lt hc) q1 h4
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
      obtain ⟨rfl, rfl, rfl⟩ := hrr
      have e3 : Heap.Extends m2 m3 := ⟨_, h6⟩
      subst h6
      obtain ⟨e4, hw⟩ := cons_shape7_obs o0 o1 o2 o3 o4 o5 o6
        (repU64List_mono e3 hrepw) h7
      subst h8 h5
      refine ⟨ext1.trans (ext2.trans (e3.trans e4)), .cons cc cl,
        u64ListAppend (list7 w0 w1 w2 w3 w4 w5 w6) lim, l', _, vr, _, ?_, rfl, ?_, hw,
        stream_mono (e3.trans e4) hq⟩
      · simp [readSysCircuitsN, hmc, hmir]
      · unfold RepSysCircuitList at hrepl ⊢
        rw [sysCircuitNodeEnum_eq] at hrepl ⊢
        exact repList_heapMono₂ _ repSysCircuit_mono e4
          (repList_cons_snoc repSysCircuit_mono (repSysCircuit_mono ext2 hrepc) hrepl)

end Refine.SysDes
