import Ix.Cert.Aggr.V7DischargeDecls
import Ix.Cert.Aggr.V7PairChildren

/-! # Verified input slots for v7 binding discharge

The controller takes a CheckEnv child of either kind in slot zero and an
IxVM child in slot one. The traces below relate those separately verified
bodies to the actual preimage reads, parsers and output checks. Binding
the parsed bytes to a particular off-circuit preimage requires a separate
argument.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open _root_.Aggr (ChildKind)
open Ix.Cert.IxVMBridge (Digest16)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open IxVM.Refinement (packDigest digestValue)
open PairChecks

namespace DischargeChecks

/-- The channel-4 load, hash and packing comparison are performed on
the byte stream handed to the corresponding parser. -/
def preimage (s : Checked) (digest bytes : Val) (h h' : Heap F) : Prop :=
  ∃ cs, ObsFn (W s) "AggregationV7::aggr_load_preimage" [digest] h bytes h' cs ∧
    DischargeObs.«AggregationV7::aggr_load_preimage».Path s digest h bytes h' cs

def parsedEnv (s : Checked) (bytes ctx root asm : Val) (h h' : Heap F) : Prop :=
  ∃ cs, ObsFn (W s) "AggregationV7::aggr_parse_check_env" [bytes]
    h (.tuple [ctx, root, asm]) h' cs ∧
    DischargeObs.«AggregationV7::aggr_parse_check_env».Path s bytes
      h (.tuple [ctx, root, asm]) h' cs

def parsedBinding (s : Checked) (bytes spec binding : Val) (h h' : Heap F) : Prop :=
  ∃ cs, ObsFn (W s) "AggregationV7::aggr_parse_binding" [bytes]
    h (.tuple [spec, binding]) h' cs ∧
    DischargeObs.«AggregationV7::aggr_parse_binding».Path s bytes
      h (.tuple [spec, binding]) h' cs

def context (s : Checked) (child output : Val) (h h' : Heap F) : Prop :=
  ∃ cs, ObsFn (W s) "AggregationV7::aggr_assert_same_context" [child, output]
    h (.tuple []) h' cs ∧
    DischargeObs.«AggregationV7::aggr_assert_same_context».Path s child output
      h (.tuple []) h' cs

end DischargeChecks
open DischargeChecks

/-- Both child parses, all context and identity checks, and the comparison
of the packed output hash with the public input. The output parser consumes
the same stream as the hash call. -/
def DischargeJoin (s : Checked) (left right : Val) (out : Digest16) (h h' : Heap F) : Prop :=
  ∃ child proof spec binding axioms root asm bs bb os ob ox dst oa
      idx len bytes hash m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁ m₁₂,
    preimage s left child h m₁ ∧
    parsedEnv s child (.tuple [spec, binding, axioms, .field 4]) root asm m₁ m₂ ∧
    preimage s right proof m₂ m₃ ∧ parsedBinding s proof bs bb m₃ m₄ ∧
    returns s "B2M16::address64_eq" [spec, bs] m₄ (.field 1) m₅ ∧
    returns s "B2M16::address64_eq" [binding, bb] m₅ (.field 1) m₆ ∧
    returns s "StarkIO::read_byte_stream" [.field 2, idx, len] m₆ bytes m₇ ∧
    returns s "ChallengerV7::b2m16_hash_v7" [bytes] m₇ hash m₈ ∧
    returns s "AggregationV7::aggr_pack_digest" [hash] m₈ (digestValue out) m₉ ∧
    parsedEnv s bytes (.tuple [os, ob, ox, .field 3]) dst oa m₉ m₁₀ ∧
    context s (.tuple [spec, binding, axioms, .field 3])
      (.tuple [os, ob, ox, .field 3]) m₁₀ m₁₁ ∧
    returns s "B2M16::address64_eq" [root, dst] m₁₁ (.field 1) m₁₂ ∧
    returns s "AggregationV7::aggr_opt_address_eq" [asm, oa] m₁₂ (.field 1) h'

/-- The two numbered decoder invocations, tied to independently verified
transparent batches, followed by the checks on their exact commitments. -/
def DischargeInputs (s : Checked) (k : WrapKeys) (vm self : Val) (h h' : Heap F)
    (left right : PairChild) (out : Digest16) : Prop :=
  ∃ l r m n,
    bodyClaims false (left.envelope.extract 141 left.envelope.size) = some #[l] ∧
    bodyClaims false (right.envelope.extract 141 right.envelope.size) = some #[r] ∧
    SlotRow s 0 (left.kind.code : F) vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) h (digestValue left.digest) m (l.toList.map baseToFp) ∧
    SlotRow s 1 0 vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) m (digestValue right.digest) n (r.toList.map baseToFp) ∧
    DischargeJoin s (digestValue left.digest) (digestValue right.digest) out n h'

/-- The final validator really is 3. The context comparison checks the
specification, binding and optional axioms before comparing validators. -/
private theorem output_context {s : Checked} {spec binding axioms output r : Val}
    {h h' : Heap F} {cs : Calls} (checked : checkFns s.src Discharge.program = true)
    (ob : ObsFn (W s) "AggregationV7::aggr_assert_same_context"
      [.tuple [spec, binding, axioms, .field 3], output] h r h' cs) :
    ∃ os ob ox, output = .tuple [os, ob, ox, .field 3] ∧ r = .tuple [] := by
  cases DischargeObs.«AggregationV7::aggr_assert_same_context».obs checked ob
  rename_i lhs rhs _ _ _ _ _ _ validator ret _ _
  cases lhs
  rw [← validator] at rhs
  exact ⟨_, _, _, rhs, ret⟩

private theorem discharge_slot {s : Checked} {k : WrapKeys} {vm self d : Val} {slot : F}
    {h h' : Heap F} {kind : ChildKind} {child : PairChild} {words : List F}
    (actual : SlotRow s slot (kind.code : F) vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) h d h' words)
    (expected : ChildClaim (child.kind.code : F) k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) child.digest words) :
    kind = child.kind ∧ d = digestValue child.digest := by
  obtain ⟨_, _, _, _, _, _, typed, eq, _⟩ := actual
  obtain ⟨role, digest⟩ := childClaim_unique typed expected
  exact ⟨role, eq.trans (congrArg digestValue digest)⟩

/-- Shapes 13 and 14 use their selected child on the left and always
use the VM on the right. The two ordered decoder calls fix both digest
arguments, even when the child rows coincide. -/
theorem dischargeInputs {s : Checked} {k : WrapKeys} {vm self r : Val}
    {h h' : Heap F} {cs calls : Calls} {kind : ChildKind}
    {left right : PairChild} {out : Digest16}
    (checked : checkFns s.src Discharge.program = true)
    (leftOk : v7Backend.verifyV7Envelope false (left.key k) (left.wire k) left.envelope = .ok ())
    (rightOk : v7Backend.verifyV7Envelope false (right.key k) (right.wire k) right.envelope = .ok ())
    (wire : carriesPairBodies calls left.envelope right.envelope = true)
    (sub : cs.Sublist calls)
    (ob : ObsFn (W s) "AggregationV7::aggr_discharge_binding"
      [natV kind.code, vm, self, natV k.vmIdx.val, natV k.aggrIdx.val,
        digestValue (packDigest (Address.b2m16 k.allowed)), digestValue out] h r h' cs) :
    kind = left.kind ∧ right.kind = .ixvm ∧ DischargeInputs s k vm self h h' left right out := by
  obtain ⟨l, hl, claimL⟩ := PairChild.accepted leftOk
  obtain ⟨rrow, hr, claimR⟩ := PairChild.accepted rightOk
  unfold carriesPairBodies at wire
  rw [hl, hr] at wire
  have rows : pairRows calls = some (l.toList.map baseToFp, rrow.toList.map baseToFp) :=
    eq_of_beq wire
  cases DischargeObs.«AggregationV7::aggr_discharge_binding».obs checked ob
  rename_i c0 c1 loadL parseL validator loadR parseR spec specOk binding bindingOk _ _
    read hash pack eq parsed compare subject subjectOk assumptions asmOk ret heap trace
  obtain ⟨sl, sr⟩ := pairSlotRows rows (by
    apply List.Sublist.trans _ sub
    rw [trace]
    apply List.Sublist.cons
    apply List.Sublist.append_left
    apply List.Sublist.cons
    exact List.sublist_append_left _ _) c0 c1
  obtain ⟨rol, dl⟩ := discharge_slot (kind := kind) (k := k) (child := left) sl claimL
  obtain ⟨ror, dr⟩ := discharge_slot (kind := .ixvm) (k := k) (child := right) sr claimR
  rw [rol, dl] at sl
  rw [dr] at sr
  rw [dl] at loadL
  rw [dr] at loadR
  rw [validator] at parseL
  rw [specOk] at spec
  rw [bindingOk] at binding
  rw [subjectOk] at subject
  rw [asmOk] at assumptions
  rw [eq] at pack
  obtain ⟨_, _, _, ctx, unit⟩ := output_context checked compare
  rw [ctx] at parsed
  rw [ctx, unit] at compare
  subst h'
  exact ⟨rol, ror.symm, l, rrow, _, _, hl, hr, sl, sr,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, loadL, DischargeObs.«AggregationV7::aggr_load_preimage».obs checked loadL⟩,
    ⟨_, parseL, DischargeObs.«AggregationV7::aggr_parse_check_env».obs checked parseL⟩,
    ⟨_, loadR, DischargeObs.«AggregationV7::aggr_load_preimage».obs checked loadR⟩,
    ⟨_, parseR, DischargeObs.«AggregationV7::aggr_parse_binding».obs checked parseR⟩,
    ⟨_, spec⟩, ⟨_, binding⟩, ⟨_, read⟩, ⟨_, hash⟩, ⟨_, pack⟩,
    ⟨_, parsed, DischargeObs.«AggregationV7::aggr_parse_check_env».obs checked parsed⟩,
    ⟨_, compare, DischargeObs.«AggregationV7::aggr_assert_same_context».obs checked compare⟩,
    ⟨_, subject⟩, ⟨_, assumptions⟩⟩


namespace DischargeChecks

variable {s : Checked} {h h' : Heap F} {bytes spec binding : Val}

private theorem observedByte {byte rest value : Val} {mid : Heap F} {a b : Calls}
    (read : ObsFn (W s) "AggregationV7::aggr_read_byte" [bytes] h (.tuple [byte, rest]) mid a)
    (cast : ObsFn (W s) "UInt8::to_field" [byte] mid value h' b) :
    returns s "AggregationV7::aggr_read_byte" [bytes] h (.tuple [value, rest]) h' := by
  obtain ⟨rfl, rfl, _⟩ := Obs.«UInt8::to_field».obs cast
  exact ⟨_, read⟩

/-- Both child preimages are read on channel 4. The stream returned
to the caller is the one hashed before the digest comparison. -/
theorem preimage.stream {digest : Val} (loaded : preimage s digest bytes h h') :
    ∃ idx len hash m n,
      returns s "StarkIO::read_byte_stream" [.field 4, idx, len] h bytes m ∧
      returns s "ChallengerV7::b2m16_hash_v7" [bytes] m hash n ∧
      returns s "AggregationV7::aggr_pack_digest" [hash] n digest h' := by
  obtain ⟨_, _, path⟩ := loaded
  cases path
  rename_i read hash packed eq ret last trace
  rw [eq] at packed
  subst_vars
  exact ⟨_, _, _, _, _, ⟨_, read⟩, ⟨_, hash⟩, ⟨_, packed⟩⟩

/-- The right child's complete binding parse begins with the four
literal tag, format and validator bytes, then reads both addresses and
requires the terminating Nil. -/
theorem parsedBinding.fields (parsed : parsedBinding s bytes spec binding h h') :
    ∃ s₁ s₂ s₃ s₄ s₅ stop m₁ m₂ m₃ m₄ m₅,
      returns s "AggregationV7::aggr_read_byte" [bytes] h (.tuple [.field 232, s₁]) m₁ ∧
      returns s "AggregationV7::aggr_read_byte" [s₁] m₁ (.tuple [.field 2, s₂]) m₂ ∧
      returns s "AggregationV7::aggr_read_byte" [s₂] m₂ (.tuple [.field 4, s₃]) m₃ ∧
      returns s "AggregationV7::aggr_read_byte" [s₃] m₃ (.tuple [.field 3, s₄]) m₄ ∧
      returns s "AggregationV7::aggr_read_address" [s₄] m₄ (.tuple [spec, s₅]) m₅ ∧
      returns s "AggregationV7::aggr_read_address" [s₅] m₅ (.tuple [binding, stop]) h' ∧
      loadValue h' stop = .ok (.construct DischargeObs.Names.«Lists::Node<Field>» "Nil" []) := by
  obtain ⟨_, _, path⟩ := parsed
  cases path
  rename_i t₀ b₀ e₀ t₁ b₁ e₁ fmt b₂ e₂ val b₃ e₃ specRead bindingRead stop ret last trace
  cases ret
  subst_vars
  exact ⟨_, _, _, _, _, _, _, _, _, _, _,
    observedByte t₀ b₀, observedByte t₁ b₁, observedByte fmt b₂, observedByte val b₃,
    ⟨_, specRead⟩, ⟨_, bindingRead⟩, stop⟩

/-- The two CheckEnv parses expose their literal header and the very
validator used in the context comparison, followed by five fields and
the end of the stream. -/
theorem parsedEnv.fields {axioms validator root asm : Val}
    (parsed : parsedEnv s bytes (.tuple [spec, binding, axioms, validator]) root asm h h') :
    ∃ s₁ s₂ s₃ s₄ s₅ s₆ s₇ stop m₁ m₂ m₃ m₄ m₅ m₆ m₇,
      returns s "AggregationV7::aggr_read_byte" [bytes] h (.tuple [.field 229, s₁]) m₁ ∧
      returns s "AggregationV7::aggr_read_byte" [s₁] m₁ (.tuple [.field 4, s₂]) m₂ ∧
      returns s "AggregationV7::aggr_read_byte" [s₂] m₂ (.tuple [validator, s₃]) m₃ ∧
      returns s "AggregationV7::aggr_read_address" [s₃] m₃ (.tuple [spec, s₄]) m₄ ∧
      returns s "AggregationV7::aggr_read_address" [s₄] m₄ (.tuple [binding, s₅]) m₅ ∧
      returns s "AggregationV7::aggr_get_opt_address" [s₅] m₅ (.tuple [axioms, s₆]) m₆ ∧
      returns s "AggregationV7::aggr_read_address" [s₆] m₆ (.tuple [root, s₇]) m₇ ∧
      returns s "AggregationV7::aggr_get_opt_address" [s₇] m₇ (.tuple [asm, stop]) h' ∧
      loadValue h' stop = .ok (.construct DischargeObs.Names.«Lists::Node<Field>» "Nil" []) := by
  obtain ⟨_, _, path⟩ := parsed
  cases path
  rename_i tag b₀ e₀ fmt b₁ e₁ val b₂ _ _ _ _ _ _ specRead bindingRead ax rootRead asmRead stop ret last trace
  cases ret
  subst_vars
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    observedByte tag b₀, observedByte fmt b₁, observedByte val b₂,
    ⟨_, specRead⟩, ⟨_, bindingRead⟩, ⟨_, ax⟩, ⟨_, rootRead⟩, ⟨_, asmRead⟩, stop⟩

/-- The context check compares each address separately, preserves the
optional axioms and equates both validator values. -/
theorem context.fields {axioms validator os ob ox ov : Val}
    (ok : context s (.tuple [spec, binding, axioms, validator])
      (.tuple [os, ob, ox, ov]) h h') :
    validator = ov ∧ ∃ m n,
      returns s "B2M16::address64_eq" [spec, os] h (.field 1) m ∧
      returns s "B2M16::address64_eq" [binding, ob] m (.field 1) n ∧
      returns s "AggregationV7::aggr_opt_address_eq" [axioms, ox] n (.field 1) h' := by
  obtain ⟨_, _, path⟩ := ok
  cases path
  rename_i lhs rhs cmp₀ e₀ cmp₁ e₁ cmp₂ e₂ same _ last trace
  cases lhs
  cases rhs
  rw [e₀] at cmp₀
  rw [e₁] at cmp₁
  rw [e₂] at cmp₂
  subst h'
  exact ⟨same, _, _, ⟨_, cmp₀⟩, ⟨_, cmp₁⟩, ⟨_, cmp₂⟩⟩

end DischargeChecks

/-- info: 'Ix.Cert.Aggr.V7Child.DischargeChecks.preimage.stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DischargeChecks.preimage.stream

/-- info: 'Ix.Cert.Aggr.V7Child.DischargeChecks.parsedBinding.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DischargeChecks.parsedBinding.fields

/-- info: 'Ix.Cert.Aggr.V7Child.DischargeChecks.parsedEnv.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DischargeChecks.parsedEnv.fields

/-- info: 'Ix.Cert.Aggr.V7Child.DischargeChecks.context.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DischargeChecks.context.fields

/-- info: 'Ix.Cert.Aggr.V7Child.dischargeInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dischargeInputs

end Ix.Cert.Aggr.V7Child
