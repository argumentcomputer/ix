import IxCCAiur.Compression.Refine.SysDes.CircuitRecord
import IxCCAiur.Compression.Refine.SysDes.VkCircuit
import IxCCAiur.Compression.Refine.SysDes.VkSize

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

/-- Parse the circuits together with the bytes accepted by the canonical key hash.
The size bound follows from the u16 counts in each dense circuit record. -/
theorem read_sys_circuits_n_obs : ∀ (c : Nat) {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon c → Stream h l s →
    ObsFn W "SystemDeserialize::read_sys_circuits_n" [s, natV c] h r h' cs →
    Heap.Extends h h' ∧ ∃ cl lim l' cv lv q material mp,
      readSysCircuitsN (ofBytes l) c =
        { ok := 1, val := cl, limbs := lim, rest := ofBytes l', material := ⟨true, material⟩ } ∧
      r = .tuple [cv, lv, q, mp] ∧ RepSysCircuitList h' cl cv ∧ RepU64List h' lim lv ∧
      Stream h' l' q ∧ RepBytes h' material mp ∧ byteListLen material ≤ c * 2^36 := by
  intro c
  induction c with
  | zero =>
    intro l s r h h' cs _ hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_circuits_n».obs ev with
      ⟨m1, m2, m3, _, hr, h1, h2, h3, hout, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nz, _⟩
    · subst h1 h2 h3 hout hr
      have e1 := Heap.Extends.snoc h
        (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>» "Nil" [])
      have e2 := Heap.Extends.snoc (h ++ [.construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>» "Nil" []])
        (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>» "Nil" [])
      have e3 := Heap.Extends.snoc _ (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" [])
      refine ⟨e1.trans (e2.trans e3), .nil, .nil, l, _, _, s, .nil, _,
        rfl, rfl, ?_, ?_, stream_mono (e1.trans (e2.trans e3)) hs, ?_, by decide⟩
      · unfold RepSysCircuitList
        rw [sysCircuitNodeEnum_eq]
        exact repList_heapMono₂ _ repSysCircuit_mono (e2.trans e3) (repList_nil_snoc _ _ h)
      · unfold RepU64List
        rw [u64NodeEnum_eq]
        exact repList_heapMono₂ _ repU64_mono e3 (repList_nil_snoc _ _ _)
      · exact Refine.StarkVerifier.repBytes_nil_snoc _
    · exact absurd (by simp) nz
  | succ c ih =>
    intro l s r h h' cs hc hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_circuits_n».obs ev with
      ⟨_, _, _, zero, _⟩ |
      ⟨m1, _, xx, xl, j, lpv, m2, _, sub, cr, lr, j2, tp, lv, mp, m3, m4, _, m5, _,
        _, readRec, subOne, readRest, hr, hcons, shape, encode, hout, _⟩
    · exact absurd zero (natV_succ_ne_zero hc)
    · obtain ⟨ext1, cc, w0, w1, w2, w3, w4, w5, w6, l1, lp, hread, hcc, rfl, hw0, hw1,
        hw2, hw3, hw4, hw5, hw6, hnext, rfl, hlp⟩ := read_sys_circuit_step hs readRec
      obtain rfl := natV_sub_one subOne
      obtain ⟨ext2, cl, lim, l', cv, lw, q, material, materialV, htail, hrTail, hcl, hlw,
        hq, hmaterial, hsize⟩ := ih (Nat.lt_of_succ_lt hc) hnext readRest
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrTail
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hrTail
      have grow3 : Heap.Extends m2 m3 := ⟨_, hcons⟩
      subst hcons
      obtain ⟨grow4, hshape⟩ := cons_shape7_obs hw0 hw1 hw2 hw3 hw4 hw5 hw6
        (repU64List_mono grow3 hlw) shape
      have grow34 := grow3.trans grow4
      have grow5 := encode.heap_extends
      have ⟨ok, bytes⟩ := Refine.VkDigest.circuit_onto hread hlp (repSysCircuit_mono (ext2.trans grow34) hcc)
        (RepBytes.mono grow34 hmaterial) encode
      have hlen := vkCircuitOnto_size (tail := material) hread
      subst hout hr
      refine ⟨ext1.trans (ext2.trans (grow34.trans grow5)), .cons cc cl,
        u64ListAppend (list7 w0 w1 w2 w3 w4 w5 w6) lim, l', _, _, _, _, _,
        ?_, rfl, ?_, repU64List_mono grow5 hshape, stream_mono (grow34.trans grow5) hq,
        bytes, ?_⟩
      · simp [readSysCircuitsN, hread, htail, ok]
      · unfold RepSysCircuitList at hcl ⊢
        rw [sysCircuitNodeEnum_eq] at hcl ⊢
        exact repList_heapMono₂ _ repSysCircuit_mono (grow4.trans grow5)
          (repList_cons_snoc repSysCircuit_mono (repSysCircuit_mono ext2 hcc) hcl)
      · rw [Nat.succ_mul]
        omega

end Refine.SysDes
