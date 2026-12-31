import Ix.Cert.Aggr.V7QuadSource
import Ix.Cert.Aggr.V7QuadRows

/-! Binding of all four children in both v7 quad controllers. The proof
tracks the actual decoder arguments, loads, and output hash comparison.
It does not assume that all children have the same kind or claim, and
does not assert the set semantics of the subsequent fold. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (Digest16)
open IxVM.Refinement (digestValue)

def quadName (structural : Bool) : String :=
  if structural then "AggregationV7::aggr_quad_structural_v7" else "AggregationV7::aggr_quad_v7"

/-- The digest returned by a slot is used to load and parse a child claim.
The intermediate heaps are threaded through the four loads in call order. -/
def loadCheckEnv (s : Checked) (d : Val) (h h' : Heap F) : Prop :=
  ∃ bytes mid parsed a b,
    ObsFn (W s) "AggregationV7::aggr_load_preimage" [d] h bytes mid a ∧
    ObsFn (W s) "AggregationV7::aggr_parse_check_env" [bytes] mid parsed h' b

/-- The public output is compared with the packed hash of the byte stream
that the controller then sends to the CheckEnv parser. -/
def outputChecked (s : Checked) (out : Digest16) (h : Heap F) : Prop :=
  ∃ idx len bytes hash parsed m₁ m₂ m₃ m₄ a b c d,
    ObsFn (W s) "StarkIO::read_byte_stream" [.field 2, idx, len] h bytes m₁ a ∧
    ObsFn (W s) "ChallengerV7::b2m16_hash_v7" [bytes] m₁ hash m₂ b ∧
    ObsFn (W s) "AggregationV7::aggr_pack_digest" [hash] m₂ (digestValue out) m₃ c ∧
    ObsFn (W s) "AggregationV7::aggr_parse_check_env" [bytes] m₃ parsed m₄ d

/-- All four numbered slots are bound to the same two program keys,
entry indices and allowed digest. Each yields its own exact public row. -/
def FourSlots (s : Checked) (vmAddr selfAddr : Val) (vi ai : Nat)
    (allowed out : Digest16) (h : Heap F) : Prop :=
  ∃ k0 k1 k2 k3 d0 d1 d2 d3 m0 m1 m2 m3 m4 m5 m6 m7 m8 reads,
    ObsFn (W s) "AggregationV7::aggr_read_quad_kinds" [] h (.tuple [k0,k1,k2,k3]) m0 reads ∧
    BoundSlot s 0 vmAddr selfAddr vi ai allowed m0 k0 d0 m1 ∧
    BoundSlot s 1 vmAddr selfAddr vi ai allowed m1 k1 d1 m2 ∧
    BoundSlot s 2 vmAddr selfAddr vi ai allowed m2 k2 d2 m3 ∧
    BoundSlot s 3 vmAddr selfAddr vi ai allowed m3 k3 d3 m4 ∧
    loadCheckEnv s d0 m4 m5 ∧ loadCheckEnv s d1 m5 m6 ∧
    loadCheckEnv s d2 m6 m7 ∧ loadCheckEnv s d3 m7 m8 ∧ outputChecked s out m8

/-- Both observed controllers validate all four exact slot messages. The
heap control is local to these calls and can be checked on the enclosing
public entry trace. No call to the key-0 wrapper is substituted for a slot. -/
theorem quadSlots {s : Checked} {vmAddr selfAddr r : Val} {vi ai : Nat}
    {allowed out : Digest16} {h h' : Heap F} {cs calls : Calls} {structural : Bool}
    (checked : checkFns s.src Quad.program = true)
    (canon : canonicalDecoders calls = true) (sub : ∀ c ∈ cs, c ∈ calls)
    (ob : ObsFn (W s) (quadName structural)
      [vmAddr, selfAddr, natV vi, natV ai, digestValue allowed, digestValue out] h r h' cs) :
    r = .tuple [] ∧ FourSlots s vmAddr selfAddr vi ai allowed out h := by
  cases structural
  case' false =>
    cases QuadObs.«AggregationV7::aggr_quad_v7».obs checked ob
    rename_i kinds c0 c1 c2 c3 l0 p0 l1 p1 l2 p2 l3 p3 _ _ read hash pack eq parsed
      _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ ret _ trace
  case' true =>
    cases QuadObs.«AggregationV7::aggr_quad_structural_v7».obs checked ob
    rename_i kinds c0 c1 c2 c3 l0 p0 l1 p1 l2 p2 l3 p3 _ _ read hash pack eq parsed
      _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ ret _ trace
  all_goals
    rw [eq] at pack
    refine ⟨ret, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, kinds,
      boundSlot canon ?_ c0, boundSlot canon ?_ c1, boundSlot canon ?_ c2, boundSlot canon ?_ c3,
      ⟨_, _, _, _, _, l0, p0⟩, ⟨_, _, _, _, _, l1, p1⟩,
      ⟨_, _, _, _, _, l2, p2⟩, ⟨_, _, _, _, _, l3, p3⟩,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, read, hash, pack, parsed⟩⟩
  all_goals
    intro c hc
    apply sub
    rw [trace]
    repeat first
      | exact List.mem_append_left _ hc
      | apply List.mem_cons_of_mem
      | apply List.mem_append_right

end Ix.Cert.Aggr.V7Child
