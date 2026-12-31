import Ix.Cert.Aggr.V7LinksDecls
import Ix.Cert.Aggr.V7RemainingDispatch
import Ix.Cert.Aggr.V7CatalogInputs

/-! # Dynamic linking and evaluation discharge in the v7 controllers

Check the compound constant in the actual world as well as the observed
functions. Preserve both optional bridge paths, both evaluation tags,
the ordered child decoders and the heap used by each invocation.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Ix.Cert.Aggr.V7Child.LinkChecks

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (Digest16 aggrClaimFp)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest digestValue)
open PairChecks
open private dispatchKind from Ix.Cert.Aggr.V7QuadRows
open private bindChild acceptedPairRows from Ix.Cert.Aggr.V7PairChildren

variable {s : Checked} {k : WrapKeys} {vm self r : Val}
  {h h' : Heap F} {cs calls : Calls} {out : Digest16}

/-- The statement names the digest of the same stream that supplied the
external key. The parser consumes the full stream. -/
def external (s : Checked) (vkAddr claim : Val) (h h' : Heap F) : Prop :=
  ∃ idx len stream key rest rows a b c,
    returns s "StarkIO::read_byte_stream" [.field 1,idx,len] h stream a ∧
    returns s "ChallengerV7::b2m16_bytes_to_addr_v7" [stream] a vkAddr b ∧
    returns s "SystemDeserializeV7::read_system" [stream] b (.tuple [key,rest]) c ∧
    loadValue c rest = .ok (.construct LinksObs.Names.«Lists::Node<Field>» "Nil" []) ∧
    returns s "AggregationV7::aggr_verify_child_v7" [key,.field 0] c rows h' ∧
    SoleRow h' rows claim

def parsed (s : Checked) (bytes addr idx xs ys bridge : Val) (h h' : Heap F) : Prop :=
  let fields := Value.tuple [addr,idx,xs,ys,bridge]
  ∃ cs, ObsFn (W s) "AggregationV7::aggr_parse_dynamic_link" [bytes] h fields h' cs ∧
    LinksObs.«AggregationV7::aggr_parse_dynamic_link».Path s bytes h fields h' cs

private def cons (x xs : Val) : Val :=
  .construct LinksObs.Names.«Lists::Node<[Field; 8]>» "Cons" [x,xs]

private def ptr (m : Heap F) : Val := .ptr (.enum LinksObs.Names.«Lists::Node<[Field; 8]>») m.length

private def wordOne : Val :=
  .tuple [.field 1,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0]

/-- The expected claim puts the single-channel marker first, followed
by the parsed entry index and the concatenation of inputs and outputs. -/
def sameLimbs (s : Checked) (claim idx xs ys : Val) (h h' : Heap F) : Prop :=
  ∃ tail a b c,
    returns s LinksObs.Names.«Lists::concat<[Field; 8]>» [xs,ys] h tail a ∧
    b = a ++ [cons idx tail] ∧ c = b ++ [cons wordOne (ptr a)] ∧
    returns s "BatchVerifierV7::assert_same_limbs" [claim,ptr b] c (.field 1) h'

/-- A bridge always runs the codec check and then the certificate check
on the very fields obtained from the statement. -/
def bridgeCheck (s : Checked) (k : WrapKeys) (vm self xs ys bridge : Val)
    (h : Heap F) (r : Val) (h' : Heap F) : Prop :=
  (bridge = .construct "AggregationV7::AggrOptBridge" "NoBridge" [] ∧
    r = .tuple [] ∧ h' = h) ∨
  ∃ spec binding target codec cert a result cs,
    bridge = .construct "AggregationV7::AggrOptBridge" "SomeBridge" [spec,binding,target,codec,cert] ∧
    returns s "AggregationV7::aggr_assert_codec_arity" [codec,xs,ys] h result a ∧
    ObsFn (W s) "AggregationV7::aggr_verify_bridge_cert" [spec,binding,cert,vm,self,
      natV k.vmIdx.val,natV k.aggrIdx.val,digestValue (packDigest (Address.b2m16 k.allowed))] a r h' cs ∧
    LinksObs.«AggregationV7::aggr_verify_bridge_cert».Path s spec binding cert vm self
      (natV k.vmIdx.val) (natV k.aggrIdx.val) (digestValue (packDigest (Address.b2m16 k.allowed)))
      a r h' cs

def Dynamic (s : Checked) (k : WrapKeys) (vm self : Val) (out : Digest16)
    (h : Heap F) (r : Val) (h' : Heap F) : Prop :=
  ∃ key claim bytes addr idx xs ys bridge a b c d e,
    external s key claim h a ∧ CatalogChecks.output s out bytes a b ∧
    parsed s bytes addr idx xs ys bridge b c ∧
    returns s "B2M16::address64_eq" [addr,key] c (.field 1) d ∧
    sameLimbs s claim idx xs ys d e ∧ bridgeCheck s k vm self xs ys bridge e r h'

theorem dynamic (checked : checkFns s.src Links.program = true) (one : linkOne s.src = true)
    (run : ObsFn (W s) "AggregationV7::aggr_dynamic_link" [vm,self,natV k.vmIdx.val,
      natV k.aggrIdx.val,digestValue (packDigest (Address.b2m16 k.allowed)),digestValue out] h r h' cs) :
    Dynamic s k vm self out h r h' := by
  cases LinksObs.«AggregationV7::aggr_dynamic_link».obs checked one run
  case' NoBridge =>
    rename_i _ _ read addr decode empty verify only _ _ output hash pack eq parse same keyEq
      push1 push2 concat limbs limbsEq ret heap _
  case' SomeBridge =>
    rename_i _ _ read addr decode empty verify only _ _ output hash pack eq parse same keyEq
      push1 push2 concat limbs limbsEq codec cert _
  all_goals
    obtain ⟨rfl,single⟩ := onlyClaim only
    rw [eq] at pack
    rw [keyEq] at same
    rw [limbsEq] at limbs
    refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,
      ⟨_,_,_,_,_,_,_,_,_,⟨_,read⟩,⟨_,addr⟩,⟨_,decode⟩,empty,⟨_,verify⟩,single⟩,
      ⟨_,_,_,_,_,⟨_,output⟩,⟨_,hash⟩,⟨_,pack⟩⟩,
      ⟨_,parse,LinksObs.«AggregationV7::aggr_parse_dynamic_link».obs checked parse⟩,
      ⟨_,same⟩,⟨_,_,_,_,⟨_,concat⟩,push2,push1,⟨_,limbs⟩⟩,?_⟩
  case NoBridge => exact .inl ⟨rfl,ret,heap⟩
  case SomeBridge =>
    exact .inr ⟨_,_,_,_,_,_,_,_,rfl,⟨_,codec⟩,cert,
      LinksObs.«AggregationV7::aggr_verify_bridge_cert».obs checked cert⟩

private theorem bind_slot {a b : Heap F} {kind slot : F} {child : PairChild}
    {words : List F} {d : Val}
    (read : SlotRow s slot kind vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) a d b words)
    (expected : ChildClaim (child.kind.code : F) k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) child.digest words) :
    kind = (child.kind.code : F) ∧ d = digestValue child.digest := by
  have oneOf : ∃ role : _root_.Aggr.ChildKind, kind = (role.code : F) := by
    obtain ⟨_,_,_,_,_,_,typed,_⟩ := read
    rcases typed with ⟨eq,_⟩ | ⟨eq,_⟩
    · exact ⟨.ixvm,by simpa [_root_.Aggr.ChildKind.code] using eq⟩
    · exact ⟨.aggr,by simpa [_root_.Aggr.ChildKind.code] using eq⟩
  obtain ⟨role,rfl⟩ := oneOf
  obtain ⟨eq,digest⟩ := bindChild (k := k) (child := child) read expected
  exact ⟨by rw [eq],digest⟩

private theorem skipCall {xs cs rest : Calls} {c : Call F}
    (sub : xs.Sublist rest) : xs.Sublist (c :: (cs ++ rest)) :=
  List.Sublist.cons _ (sub.trans (List.sublist_append_right _ _))

/-- Channel six supplies exactly the two bytes that determine the child
kinds. The loaded preimages are those of the ordered children. -/
def Evaluation (s : Checked) (k : WrapKeys) (vm self : Val) (l b : PairChild)
    (out : Digest16) (h : Heap F) (r : Val) (h' : Heap F) (cs : Calls) : Prop :=
  LinksObs.«AggregationV7::aggr_discharge_eval».Path s vm self (natV k.vmIdx.val)
    (natV k.aggrIdx.val) (digestValue (packDigest (Address.b2m16 k.allowed))) (digestValue out)
    h r h' cs ∧
  ∃ (wl wr : Array Cryptix.CertiFRI.P3.Goldilocks), ∃ i stream k0 k1 tail stop a c d e f g j
      leftBytes rightBytes leftHeap rightStart rightHeap,
    bodyClaims false (l.envelope.extract 141 l.envelope.size) = some #[wl] ∧
    bodyClaims false (b.envelope.extract 141 b.envelope.size) = some #[wr] ∧
    returns s "StarkIO::read_byte_stream" [.field 6,i,.field 2] h stream a ∧
    returns s "AggregationV7::aggr_read_byte" [stream] a (.tuple [k0,tail]) c ∧
    returns s "AggregationV7::aggr_read_byte" [tail] c (.tuple [k1,stop]) d ∧
    loadValue d stop = .ok (.construct LinksObs.Names.«Lists::Node<Field>» "Nil" []) ∧
    returns s "UInt8::to_field" [k0] d (.field (l.kind.code : F)) e ∧
    returns s "UInt8::to_field" [k1] e (.field (b.kind.code : F)) f ∧
    SlotRow s 0 (l.kind.code : F) vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) f (digestValue l.digest) g (wl.toList.map baseToFp) ∧
    SlotRow s 1 (b.kind.code : F) vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) g (digestValue b.digest) j (wr.toList.map baseToFp) ∧
    CatalogChecks.preimage s (digestValue l.digest) leftBytes j leftHeap ∧
    CatalogChecks.preimage s (digestValue b.digest) rightBytes rightStart rightHeap

private theorem slots {k0 k1 d0 d1 : Val} {m : Heap F} {cs0 cs1 : Calls}
    {l b : PairChild} {x y : List F}
    (left : ObsFn (W s) dispatch [k0,.field 0,vm,self,natV k.vmIdx.val,natV k.aggrIdx.val,
      digestValue (packDigest (Address.b2m16 k.allowed))] h d0 m cs0)
    (right : ObsFn (W s) dispatch [k1,.field 1,vm,self,natV k.vmIdx.val,natV k.aggrIdx.val,
      digestValue (packDigest (Address.b2m16 k.allowed))] m d1 h' cs1)
    (rows : pairRows calls = some (x,y)) (order : (cs0 ++ cs1).Sublist calls)
    (cl : ChildClaim (l.kind.code : F) k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) l.digest x)
    (cr : ChildClaim (b.kind.code : F) k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) b.digest y) :
    k0 = .field (l.kind.code : F) ∧ k1 = .field (b.kind.code : F) ∧
    d0 = digestValue l.digest ∧ d1 = digestValue b.digest ∧
    SlotRow s 0 (l.kind.code : F) vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) h (digestValue l.digest) m x ∧
    SlotRow s 1 (b.kind.code : F) vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) m (digestValue b.digest) h' y := by
  obtain ⟨a,rfl⟩ := dispatchKind left
  obtain ⟨c,rfl⟩ := dispatchKind right
  obtain ⟨sl,sr⟩ := pairSlotRows rows order left right
  obtain ⟨la,ld⟩ := bind_slot (k := k) (child := l) sl cl
  obtain ⟨rb,rd⟩ := bind_slot (k := k) (child := b) sr cr
  rw [la,ld] at sl
  rw [rb,rd] at sr
  exact ⟨congrArg _ la,congrArg _ rb,ld,rd,sl,sr⟩

theorem evaluation {l b : PairChild}
    (checked : checkFns s.src Links.program = true) (one : linkOne s.src = true)
    (helpers : checkFns s.src Catalog.program = true)
    (left : v7Backend.verifyV7Envelope false (l.key k) (l.wire k) l.envelope = .ok ())
    (right : v7Backend.verifyV7Envelope false (b.key k) (b.wire k) b.envelope = .ok ())
    (wire : carriesPairBodies calls l.envelope b.envelope = true)
    (sub : cs.Sublist calls)
    (run : ObsFn (W s) "AggregationV7::aggr_discharge_eval" [vm,self,natV k.vmIdx.val,
      natV k.aggrIdx.val,digestValue (packDigest (Address.b2m16 k.allowed)),digestValue out] h r h' cs) :
    Evaluation s k vm self l b out h r h' cs := by
  obtain ⟨wl,wr,hl,hr,cl,cr,rows⟩ := acceptedPairRows (k := k) (left := l) (right := b) left right wire
  have path := LinksObs.«AggregationV7::aggr_discharge_eval».obs checked one run
  refine ⟨path,?_⟩
  cases path
  case' n228 =>
    rename_i _ _ length read get0 get1 last cast0 cast1 _ _ _ _ _ _ c0 c1 load0
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ load1
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ trace
  case' n232 =>
    rename_i _ _ length read get0 get1 last cast0 cast1 _ _ _ _ _ _ c0 c1 load0
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ load1
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ trace
  all_goals
    obtain ⟨k0,k1,d0,d1,sl,sr⟩ :=
      slots (k := k) (l := l) (b := b) c0 c1 rows (by
        apply List.Sublist.trans _ sub
        rw [trace]
        iterate 5 apply skipCall
        apply List.Sublist.cons
        apply List.Sublist.append_left
        apply List.Sublist.cons
        exact List.sublist_append_left _ _) cl cr
    rw [k0] at cast0
    rw [k1] at cast1
    rw [d0] at load0
    rw [d1] at load1
    rw [length] at read
    exact ⟨wl,wr,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl,hr,
      ⟨_,read⟩,⟨_,get0⟩,⟨_,get1⟩,last,⟨_,cast0⟩,⟨_,cast1⟩,sl,sr,
      ⟨_,load0,CatalogObs.«AggregationV7::aggr_load_preimage».obs helpers load0⟩,
      ⟨_,load1,CatalogObs.«AggregationV7::aggr_load_preimage».obs helpers load1⟩⟩

theorem verified_dynamic {p : EntryReceipt} {zk : Bool} {zkKey : ByteArray}
    (dispatchOk : checkFns s.src PairDispatch.program = true)
    (checked : checkFns s.src Links.program = true) (one : linkOne s.src = true)
    (entry : p.observed s k)
    (identity : remainingSelection k p.statement p.calls = some .dynamicLink)
    (terminal : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val p.statement) p.envelope = .ok ()) :
    ReceiptTree.RootRow k zk p ∧
    ∃ vm self mid, ShapeRead s RemainingShape.dynamicLink.code mid ∧
      loadValue mid vm = .ok (keyCell k.vmKey) ∧ loadValue mid self = .ok (keyCell k.selfKey) ∧
      Dynamic s k vm self (packDigest (Address.b2m16 p.statement)) mid (.tuple []) p.heap := by
  obtain ⟨row,body,words,_⟩ := Ix.Cert.IxVMBridge.V7Envelope.root terminal
  obtain ⟨vm,self,mid,_,shape,hv,ha,_,run⟩ :=
    remainingDispatch_of_selected (s := s) (k := k) (statement := p.statement) dispatchOk entry identity
  exact ⟨⟨row,body,by simpa [aggrClaimFp] using congrArg List.length words,words⟩,
    vm,self,mid,shape,hv,ha,dynamic checked one run⟩

theorem verified_evaluation {p : EntryReceipt} {l b : PairChild} {zk : Bool} {zkKey : ByteArray}
    (dispatchOk : checkFns s.src PairDispatch.program = true)
    (checked : checkFns s.src Links.program = true) (one : linkOne s.src = true)
    (helpers : checkFns s.src Catalog.program = true)
    (entry : p.observed s k)
    (identity : remainingSelection k p.statement p.calls = some .dischargeEval)
    (wire : carriesPairBodies p.calls l.envelope b.envelope = true)
    (left : v7Backend.verifyV7Envelope false (l.key k) (l.wire k) l.envelope = .ok ())
    (right : v7Backend.verifyV7Envelope false (b.key k) (b.wire k) b.envelope = .ok ())
    (terminal : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val p.statement) p.envelope = .ok ()) :
    ReceiptTree.RootRow k zk p ∧
    ∃ vm self mid trace, ShapeRead s RemainingShape.dischargeEval.code mid ∧
      loadValue mid vm = .ok (keyCell k.vmKey) ∧ loadValue mid self = .ok (keyCell k.selfKey) ∧
      List.Sublist trace p.calls ∧
      Evaluation s k vm self l b (packDigest (Address.b2m16 p.statement)) mid (.tuple []) p.heap trace := by
  obtain ⟨row,body,words,_⟩ := Ix.Cert.IxVMBridge.V7Envelope.root terminal
  obtain ⟨vm,self,mid,trace,shape,hv,ha,sub,run⟩ :=
    remainingDispatch_of_selected (s := s) (k := k) (statement := p.statement) dispatchOk entry identity
  exact ⟨⟨row,body,by simpa [aggrClaimFp] using congrArg List.length words,words⟩,
    vm,self,mid,trace,shape,hv,ha,sub,evaluation (l := l) (b := b)
      checked one helpers left right wire sub run⟩

/-- info: 'Ix.Cert.Aggr.V7Child.LinkChecks.dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dynamic

/-- info: 'Ix.Cert.Aggr.V7Child.LinkChecks.evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evaluation

/-- info: 'Ix.Cert.Aggr.V7Child.LinkChecks.verified_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verified_dynamic

/-- info: 'Ix.Cert.Aggr.V7Child.LinkChecks.verified_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verified_evaluation

/-- info: 'Ix.Cert.Aggr.V7Child.linkOne_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linkOne_eq

end Ix.Cert.Aggr.V7Child.LinkChecks
