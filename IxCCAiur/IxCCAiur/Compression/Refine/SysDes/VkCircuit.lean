import IxCCAiur.Compression.Refine.SysDes.VkGraph
import IxCCAiur.Compression.Refine.SysDes.VkSize
import IxCCAiur.Compression.Refine.SysDes.CircuitRecord

/-! A successful deployed `circuit_onto` call prepends the canonical widths,
counts, nodes, roots and lookup arguments for the circuit it actually read. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.VkDigest

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs.Names («Lists::Node<Field>»)

private theorem decoded_stage2_lt {s : ByteList} {c : SysCircuit} {lp : Nat}
    {lim : U64List} {rest : ByteList}
    (hr : readSysCircuit s = { ok := 1, val := c, limbs := lim, rest, prefixLen := lp }) :
    c.stage2Width < 262144 := by
  have width (input : ByteList) (k : Nat) :
      let g := lookupGroupsCount (readU16LE input).val 0 k
      let slots := if g == 0 then 1 else g
      slots + slots + slots < 262144 := by
    have := SysDes.readU16LE_count_lt input
    have := SysDes.lookupGroupsCount_le (readU16LE input).val 0 k
    dsimp only
    split <;> omega
  unfold readSysCircuit at hr
  dsimp only at hr
  split at hr
  · cases hr
  · split at hr
    · cases hr
    · have hv := congrArg ParseCircuit.val hr
      dsimp only at hv
      rw [← hv]
      exact width _ _

private theorem lookupList_toL (ls : SysLookupList) : ls.toL = sysLookupListToList ls := by
  induction ls <;> simp [SysLookupList.toL, sysLookupListToList, *]

/-- Every field of the decoded record contributes its prescribed canonical
bytes, and both root-index checks and the degree sweep succeed. The input
read supplies the counts needed to interpret the field addition exactly. -/
theorem circuit_onto {s : ByteList} {c : SysCircuit} {lp : Nat} {lim : U64List}
    {rest tail : ByteList} {v p r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hr : readSysCircuit s = { ok := 1, val := c, limbs := lim, rest, prefixLen := lp })
    (hlp : Canon lp) (hc : RepSysCircuit h c v) (ht : RepBytes h tail p)
    (ev : ObsFn W "VkDigest::circuit_onto" [v, natV lp, p] h r h' cs) :
    (vkCircuitOnto c lp (sysLookupListLen c.lookups) tail).ok = true ∧
      RepBytes h' (vkCircuitOnto c lp (sysLookupListLen c.lookups) tail).bytes r := by
  obtain ⟨_, hzeroCount, hlookupCount, hargs⟩ := SysDes.readSysCircuit_count_bounds hr
  have argBounds : ∀ l ∈ c.lookups.toL, l.args.toL.length < 65536 := by
    simpa only [lookupList_toL, natListLength] using hargs
  have zeroCount := SysDes.canon_of_lt32 (n := natListLen c.zeros) (by omega)
  have lookupCount := SysDes.canon_of_lt32 (n := sysLookupListLen c.lookups) (by omega)
  have countSum := SysDes.canon_of_lt32 (n := natListLen c.zeros + c.stage2Width) (by
    have := decoded_stage2_lt hr
    omega)
  obtain ⟨_, _, _, rfl, hnodes, hzeros, hlookups, hcanon⟩ := hc
  obtain ⟨hn, hmd, hk, hmw, hpw, hph, hs2⟩ := hcanon
  cases MultiStarkSource.Aggregate.Obs.«VkDigest::circuit_onto».obs ev
  rename_i shape lenL lenZ look countL ids countZ alloc nodes degree countN wordD addCount
    countLp countMd countSumObs countK count12 countS2 countL2 countPh countPw countMw _
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at shape
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := shape
  have lookupLengthName : MultiStarkSource.Aggregate.Obs.Names.«Lists::length<SystemDeserialize::SysLookup>» =
      (Instance.mk "Lists::length" [.named "SystemDeserialize::SysLookup" []]).symbol := by decide +kernel
  have zeroLengthName : MultiStarkSource.Aggregate.Obs.Names.«Lists::length<Field>» =
      (Instance.mk "Lists::length" [.field]).symbol := by decide +kernel
  rw [lookupLengthName] at lenL
  rw [zeroLengthName] at lenZ
  obtain ⟨rfl, el⟩ := StarkVerifier.listLength_obs (.named "SystemDeserialize::SysLookup" []) hlookups lenL
  rw [lookupListLength] at el
  subst el
  obtain ⟨rfl, ez⟩ := StarkVerifier.listLength_obs .field hzeros lenZ
  rw [natListLength] at ez
  subst ez
  obtain ⟨lkOk, rLookup⟩ := lookups_onto c.lookups hlp argBounds hlookups ht look
  obtain ⟨_, rCountL⟩ := u64_onto lookupCount rLookup countL
  have toLookup := look.heap_extends.trans countL.heap_extends
  obtain ⟨zOk, rIds⟩ := ids_onto c.zeros hn (repNatList_mono toLookup hzeros) rCountL ids
  obtain ⟨_, rZeros⟩ := u64_onto zeroCount rIds countZ
  have toZeros := (toLookup.trans ids.heap_extends).trans countZ.heap_extends
  subst alloc
  have toAlloc := toZeros.trans (Heap.Extends.snoc _ (.construct «Lists::Node<Field>» "Nil" []))
  obtain ⟨nodesOk, _, _, pair, rNodes, rDegrees, small⟩ :=
    nodes_onto c.nodes (ds := .nil) (idx := 0) (SysDes.canon_of_lt32 (by decide)) hlp (by simp [DegreesSmall, NatList.toL])
      (repSysNodeList_mono toAlloc hnodes)
      (by unfold RepNatList; rw [fieldNodeEnum_eq]; exact SysDes.repList_nil_snoc _ _ _)
      (RepBytes.mono (Heap.Extends.snoc _ _) rZeros) nodes
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at pair
  obtain ⟨rfl, rfl⟩ := pair
  obtain ⟨rfl, degreeBound, rfl⟩ :=
    zero_degree c.zeros hn (by decide) small
      (repNatList_mono (toAlloc.trans nodes.heap_extends) hzeros) rDegrees degree
  obtain ⟨_, rCountN⟩ := u64_onto hn rNodes countN
  obtain ⟨_, rGraph⟩ := u32_onto (SysDes.canon_of_lt32 degreeBound) rCountN wordD
  simp only [natV, SysDes.add_field, Except.ok.injEq, ← Nat.cast_add] at addCount
  subst addCount
  obtain ⟨_, rLp⟩ := u64_onto hlp rGraph countLp
  obtain ⟨_, rMd⟩ := u64_onto hmd rLp countMd
  obtain ⟨_, rMeta⟩ := u64_onto countSum rMd countSumObs
  obtain ⟨_, rK⟩ := u64_onto hk rMeta countK
  obtain ⟨_, rPublics⟩ := u64_onto (n := 12) (SysDes.canon_of_lt32 (by decide)) rK count12
  obtain ⟨_, rS2⟩ := u64_onto hs2 rPublics countS2
  obtain ⟨_, rNl⟩ := u64_onto lookupCount rS2 countL2
  obtain ⟨_, rPh⟩ := u64_onto hph rNl countPh
  obtain ⟨_, rPw⟩ := u64_onto hpw rPh countPw
  obtain ⟨_, result⟩ := u64_onto hmw rPw countMw
  exact ⟨by simp only [vkCircuitOnto, nodesOk, zOk, lkOk, Bool.and_self], result⟩

end Refine.VkDigest
