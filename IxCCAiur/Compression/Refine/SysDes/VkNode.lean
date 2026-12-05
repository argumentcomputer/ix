import IxCCAiur.Compression.Refine.SysDes.VkWords

/-! Canonical byte encoding of every node tag and of bounded graph-root lists. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.VkDigest

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV stream_cons_snoc)
open MultiStarkSource.Aggregate.Obs.Names («Lists::Node<Field>»)

theorem consByte {b : Nat} (hb : b < 256) {t : ByteList} {p : SourceValue F} {h : Heap F}
    (ht : RepBytes h t p) :
    RepBytes (h ++ [.construct «Lists::Node<Field>» "Cons" [natV b, p]]) (.cons b t)
      (.ptr (.enum «Lists::Node<Field>») h.length) := by
  obtain ⟨l, rfl, hs⟩ := ht
  have hv : byteV (UInt8.ofNat b) = natV b :=
    IxVM.Refinement.Ingress.bv_ofNat hb
  refine ⟨UInt8.ofNat b :: l, ?_, ?_⟩
  · simp [ofBytes, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb]
  · rw [← hv, MultiStarkSource.Aggregate.Sample.node_eq]
    exact stream_cons_snoc hs

theorem node_onto {nd : SysNode} {t : ByteList} {v p r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hnd : RepSysNode h nd v) (ht : RepBytes h t p)
    (ob : ObsFn W "VkDigest::node_onto" [v, p] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (vkNodeOnto nd t) r := by
  refine ⟨ob.heap_extends, ?_⟩
  obtain ⟨rfl, hc⟩ := hnd
  rcases MultiStarkSource.Aggregate.Obs.«VkDigest::node_onto».obs ob with
    ⟨x, _, _, _, htag, hr, hh, ew, _⟩ |
    ⟨src, off, col, m1, _, _, _, _, _, _, m4, _, _, _, _, htag, e1, eo, ec, e2, es, hr, hh, _⟩ |
    ⟨x, _, _, _, _, _, htag, hr, hh, ew, _⟩ |
    ⟨_, _, _, htag, hr, hh, _⟩ |
    ⟨_, _, _, _, htag, hr, hh, _⟩ |
    ⟨_, _, _, _, _, htag, hr, hh, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, htag, hr, hh, eb, ea, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, _, htag, hr, hh, eb, ea, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htag, hr, hh, eb, ea, _⟩ |
    ⟨a, _, _, _, _, _, _, _, _, _, _, _, _, htag, hr, hh, ea, _⟩
  all_goals subst hr hh
  all_goals cases nd <;> simp [sysNodeV] at htag
  · subst x
    exact consByte (b := 0) (by decide) (u64_onto hc ht ew).2
  · obtain ⟨rfl, rfl, rfl⟩ := htag
    obtain ⟨hs, ho, hi⟩ := hc
    obtain ⟨rfl, hob, rfl⟩ := checkedByte ho eo
    obtain ⟨_, hcBytes⟩ := u32_onto hi ht ec
    subst e1
    obtain ⟨rfl, hsb, rfl⟩ := checkedByte hs es
    subst e2
    exact consByte (b := 1) (by decide) (consByte hsb (consByte hob hcBytes))
  · subst x
    exact consByte (b := 2) (by decide) (u32_onto hc ht ew).2
  · exact consByte (b := 3) (by decide) ht
  · exact consByte (b := 4) (by decide) ht
  · exact consByte (b := 5) (by decide) ht
  · obtain ⟨rfl, rfl⟩ := htag
    have h2 := (u32_onto hc.2 ht eb).2
    exact consByte (b := 6) (by decide) (u32_onto hc.1 h2 ea).2
  · obtain ⟨rfl, rfl⟩ := htag
    have h2 := (u32_onto hc.2 ht eb).2
    exact consByte (b := 7) (by decide) (u32_onto hc.1 h2 ea).2
  · obtain ⟨rfl, rfl⟩ := htag
    have h2 := (u32_onto hc.2 ht eb).2
    exact consByte (b := 8) (by decide) (u32_onto hc.1 h2 ea).2
  · subst a
    exact consByte (b := 9) (by decide) (u32_onto hc ht ea).2

end Refine.VkDigest
