import Ix.Cert.Aggr.V7Quad

/-! Data flow through the v7 binary join controllers. The successful checks
below are observed invocations on the actual parser results. This records
which checks ran and how their arguments were obtained. A set-theoretic
interpretation of the helpers is a separate refinement obligation. -/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (Digest16)
open IxVM.Refinement (digestValue)

namespace PairChecks

def returns (s : Checked) (name : String) (args : List Val) (h : Heap F) (r : Val) (h' : Heap F) : Prop :=
  ∃ cs, ObsFn (W s) name args h r h' cs

def runs (s : Checked) (name : String) (args : List Val) (h h' : Heap F) : Prop :=
  ∃ r cs, ObsFn (W s) name args h r h' cs

def parseChild (s : Checked) (digest ctx root asm : Val) (h h' : Heap F) : Prop :=
  ∃ bytes mid,
    returns s "AggregationV7::aggr_load_preimage" [digest] h bytes mid ∧
    returns s "AggregationV7::aggr_parse_check_env" [bytes] mid (.tuple [ctx, root, asm]) h'

def parseOutput (s : Checked) (out : Digest16) (ctx root asm : Val) (h h' : Heap F) : Prop :=
  ∃ idx len bytes hash m₁ m₂ m₃,
    returns s "StarkIO::read_byte_stream" [.field 2, idx, len] h bytes m₁ ∧
    returns s "ChallengerV7::b2m16_hash_v7" [bytes] m₁ hash m₂ ∧
    returns s "AggregationV7::aggr_pack_digest" [hash] m₂ (digestValue out) m₃ ∧
    returns s "AggregationV7::aggr_parse_check_env" [bytes] m₃ (.tuple [ctx, root, asm]) h'

def flat (s : Checked) (lr rr dst la ra da : Val) (h h' : Heap F) : Prop :=
  ∃ ls rs las ras ds das m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉,
    returns s "AggregationV7::aggr_load_canonical_tree" [lr] h ls m₁ ∧
    returns s "AggregationV7::aggr_load_canonical_tree" [rr] m₁ rs m₂ ∧
    returns s "AggregationV7::aggr_load_optional_tree" [la] m₂ las m₃ ∧
    returns s "AggregationV7::aggr_load_optional_tree" [ra] m₃ ras m₄ ∧
    returns s "AggregationV7::aggr_load_canonical_tree" [dst] m₄ ds m₅ ∧
    returns s "AggregationV7::aggr_load_optional_tree" [da] m₅ das m₆ ∧
    runs s "AggregationV7::aggr_assert_disjoint" [ls, las] m₆ m₇ ∧
    runs s "AggregationV7::aggr_assert_disjoint" [rs, ras] m₇ m₈ ∧
    runs s "AggregationV7::aggr_assert_disjoint_union" [ls, rs, ds] m₈ m₉ ∧
    runs s "AggregationV7::aggr_assert_difference" [las, ras, ls, das] m₉ h'

def structural (s : Checked) (lr rr dst la ra da : Val) (h h' : Heap F) : Prop :=
  ∃ expected las ras das m₁ m₂ m₃ m₄ m₅ m₆,
    returns s "B2M16::address64_eq" [lr, rr] h (.field 0) m₁ ∧
    returns s "AggregationV7::aggr_node_hash" [lr, rr] m₁ expected m₂ ∧
    returns s "B2M16::address64_eq" [dst, expected] m₂ (.field 1) m₃ ∧
    returns s "AggregationV7::aggr_load_optional_tree" [la] m₃ las m₄ ∧
    returns s "AggregationV7::aggr_load_optional_tree" [ra] m₄ ras m₅ ∧
    returns s "AggregationV7::aggr_load_optional_tree" [da] m₅ das m₆ ∧
    runs s "AggregationV7::aggr_assert_structural_difference" [las, ras, lr, rr, das] m₆ h'

end PairChecks

open PairChecks

/-- The two digest loads and the authenticated output feed the same context,
axiom and tree checks, with the actual heaps threaded up to the final return. -/
def PairJoin (s : Checked) (mode : Bool) (left right : Val) (out : Digest16) (h h' : Heap F) : Prop :=
  ∃ ls lb lx lv lr la rs rb rx rv rr ra ds db dx dv dst da m₁ m₂ m₃ m₄ m₅ m₆,
    parseChild s left (.tuple [ls, lb, lx, lv]) lr la h m₁ ∧
    parseChild s right (.tuple [rs, rb, rx, rv]) rr ra m₁ m₂ ∧
    parseOutput s out (.tuple [ds, db, dx, dv]) dst da m₂ m₃ ∧
    runs s "AggregationV7::aggr_assert_same_context_base"
      [.tuple [ls, lb, lx, lv], .tuple [rs, rb, rx, rv]] m₃ m₄ ∧
    runs s "AggregationV7::aggr_assert_same_context_base"
      [.tuple [ls, lb, lx, lv], .tuple [ds, db, dx, dv]] m₄ m₅ ∧
    runs s "AggregationV7::aggr_assert_axioms_merge" [lx, rx, dx] m₅ m₆ ∧
    (if mode then structural else flat) s lr rr dst la ra da m₆ h'

/-- Recover the same two child loads and packed output test as in the
four-child controller statement, with the remaining pair checks retained. -/
theorem PairJoin.loads {s : Checked} {mode : Bool} {left right : Val}
    {out : Digest16} {h h' : Heap F} (run : PairJoin s mode left right out h h') :
    ∃ p q, loadCheckEnv s left h p ∧ loadCheckEnv s right p q ∧ outputChecked s out q := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p, q, _, _, _, _,
    ⟨_, _, ⟨_, readL⟩, ⟨_, parseL⟩⟩, ⟨_, _, ⟨_, readR⟩, ⟨_, parseR⟩⟩,
    ⟨_, _, _, _, _, _, _, ⟨_, read⟩, ⟨_, hash⟩, ⟨_, pack⟩, ⟨_, parsed⟩⟩, _⟩ := run
  exact ⟨p, q, ⟨_, _, _, _, _, readL, parseL⟩, ⟨_, _, _, _, _, readR, parseR⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, read, hash, pack, parsed⟩⟩

end Ix.Cert.Aggr.V7Child
