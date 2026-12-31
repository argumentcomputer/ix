import Ix.Cert.Aggr.V7RangesDecls
import Ix.Cert.Aggr.V7RemainingDispatch
import Ix.Cert.Aggr.V7CatalogInputs

/-! # Full-width v7 shard-range observations

A join reads each recursive child before looking up its range statement.
Their decoder calls are separated by the preimage and range parser. Recover
their order inside the entire entry trace, and preserve all the actual
comparisons, without assuming that the two digests differ.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (Digest16 aggrClaimFp)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest digestValue)
open private slotDecoder readDecoder pairRows_exact from Ix.Cert.Aggr.V7PairRows
open private catalog_slot from Ix.Cert.Aggr.V7CatalogInputs

namespace RangeChecks

variable {s : Checked} {k : WrapKeys} {vm self r : Val}
  {h m h' : Heap F} {cs calls : Calls} {out : Digest16} {slot : F}

/-- The first field identifies the batch. The middle pair is the half-open
shard interval, and the final field is the residual. -/
structure Range where
  batch : Val
  lo : Val
  hi : Val
  residual : Val

def Range.value (x : Range) : Val := .tuple [x.batch,x.lo,x.hi,x.residual]

def parsed (s : Checked) (bytes result : Val) (h h' : Heap F) : Prop :=
  ∃ path, ObsFn (W s) "AggregationV7::aggr_parse_range_v7" [bytes] h result h' path ∧
    RangesObs.«AggregationV7::aggr_parse_range_v7».Path s bytes h result h' path

def output (s : Checked) (out : Digest16) (result : Val) (h h' : Heap F) : Prop :=
  ∃ bytes mid, CatalogChecks.output s out bytes h mid ∧ parsed s bytes result mid h'

theorem output_of_obs (checked : checkFns s.src Ranges.program = true)
    (run : ObsFn (W s) "AggregationV7::aggr_output_range_v7" [digestValue out] h r h' cs) :
    output s out r h h' := by
  cases RangesObs.«AggregationV7::aggr_output_range_v7».obs checked run
  rename_i _ _ read hash pack eq parse _
  rw [eq] at pack
  exact ⟨_,_,⟨_,_,_,_,_,⟨_,read⟩,⟨_,hash⟩,⟨_,pack⟩⟩,
    ⟨_,parse,RangesObs.«AggregationV7::aggr_parse_range_v7».obs checked parse⟩⟩

def Child (s : Checked) (k : WrapKeys) (slot : F) (vm self r : Val) (h h' : Heap F)
    (d : Val) (words : List F) : Prop :=
  ∃ bytes a b,
    SlotRow s slot 1 vm self k.vmIdx.val k.aggrIdx.val (packDigest (Address.b2m16 k.allowed))
      h d a words ∧
    CatalogChecks.preimage s d bytes a b ∧ parsed s bytes r b h'

private theorem child_decoder (checked : checkFns s.src Ranges.program = true)
    (helpers : checkFns s.src Catalog.program = true)
    (run : ObsFn (W s) "AggregationV7::aggr_child_range_v7"
      [.field slot,vm,self,natV k.vmIdx.val,natV k.aggrIdx.val,
        digestValue (packDigest (Address.b2m16 k.allowed))] h r h' cs) :
    ∃ c ∈ cs, c.name = decoder ∧ ∀ words, readDecoder c = some words →
      ∃ d, Child s k slot vm self r h h' d words := by
  cases RangesObs.«AggregationV7::aggr_child_range_v7».obs checked run
  rename_i checkChild load parse trace
  obtain ⟨c,hc,name,bind⟩ := slotDecoder checkChild
  refine ⟨c,?_,name,fun words read => ⟨_,_,_,_,bind words read,
    ⟨_,load,CatalogObs.«AggregationV7::aggr_load_preimage».obs helpers load⟩,
    ⟨_,parse,RangesObs.«AggregationV7::aggr_parse_range_v7».obs checked parse⟩⟩⟩
  rw [trace]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ hc)

open PairChecks

/-- Consecutive comparisons in the observed controller. The same value
must be returned by both index conversions in each equality check. -/
def equalIndex (s : Checked) (x y : Val) (h h' : Heap F) : Prop :=
  ∃ value mid, returns s "UInt64::to_field" [x] h value mid ∧
    returns s "UInt64::to_field" [y] mid value h'

def comparisons (s : Checked) (left right result : Range) (h h' : Heap F) : Prop :=
  ∃ a b c d e f sum,
    returns s "B2M16::address64_eq" [left.batch,right.batch] h (.field 1) a ∧
    returns s "B2M16::address64_eq" [result.batch,left.batch] a (.field 1) b ∧
    equalIndex s left.hi right.lo b c ∧
    equalIndex s result.lo left.lo c d ∧
    equalIndex s result.hi right.hi d e ∧
    returns s "GoldilocksExt5::eg5_add" [left.residual,right.residual] e sum f ∧
    returns s "GoldilocksExt5::eg5_eq" [sum,result.residual] f (.field 1) h'

def Join (s : Checked) (k : WrapKeys) (vm self : Val) (h h' : Heap F)
    (l r : PairChild) (out : Digest16) : Prop :=
  ∃ (a b dst : Range) (x y z : Heap F) (wl wr : Array Cryptix.CertiFRI.P3.Goldilocks),
    bodyClaims false (l.envelope.extract 141 l.envelope.size) = some #[wl] ∧ bodyClaims false (r.envelope.extract 141 r.envelope.size) = some #[wr] ∧
    Child s k 0 vm self a.value h x (digestValue l.digest) (wl.toList.map baseToFp) ∧
    Child s k 1 vm self b.value x y (digestValue r.digest) (wr.toList.map baseToFp) ∧
    output s out dst.value y z ∧ comparisons s a b dst z h'

private theorem bind_child {p : PairChild} {d : Val} {words : List F}
    (c : Child s k slot vm self r h h' d words)
    (claim : ChildClaim (p.kind.code : F) k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) p.digest words) :
    p.kind = .aggr ∧ Child s k slot vm self r h h' (digestValue p.digest) words := by
  obtain ⟨bytes,x,y,slotRow,preimage,range⟩ := c
  obtain ⟨kind,eq⟩ := catalog_slot (k := k) (child := p) slotRow claim
  subst d
  exact ⟨kind,bytes,x,y,slotRow,preimage,range⟩

theorem join {l b : PairChild}
    (checked : checkFns s.src Ranges.program = true)
    (helpers : checkFns s.src Catalog.program = true)
    (left : v7Backend.verifyV7Envelope false (l.key k) (l.wire k) l.envelope = .ok ())
    (right : v7Backend.verifyV7Envelope false (b.key k) (b.wire k) b.envelope = .ok ())
    (wire : carriesPairBodies calls l.envelope b.envelope = true)
    (sub : cs.Sublist calls)
    (run : ObsFn (W s) "AggregationV7::aggr_range_join"
      [vm,self,natV k.vmIdx.val,natV k.aggrIdx.val,
        digestValue (packDigest (Address.b2m16 k.allowed)),digestValue out] h r h' cs) :
    l.kind = .aggr ∧ b.kind = .aggr ∧ Join s k vm self h h' l b out := by
  obtain ⟨wl,hl,cl⟩ := PairChild.accepted left
  obtain ⟨wr,hr,cr⟩ := PairChild.accepted right
  unfold carriesPairBodies at wire
  rw [hl,hr] at wire
  have rows : pairRows calls = some (wl.toList.map baseToFp,wr.toList.map baseToFp) :=
    eq_of_beq wire
  cases RangesObs.«AggregationV7::aggr_range_join».obs checked run
  rename_i c0 c1 cOut batch eq1 named eq2 adj adj' eq3 low low' eq4 high high' eq5 add same eq6 _ heap trace
  obtain ⟨u,hu,nu,bu⟩ := child_decoder checked helpers c0
  obtain ⟨v,hv,nv,bv⟩ := child_decoder checked helpers c1
  have order : [u,v].Sublist calls := by
    apply List.Sublist.trans _ sub
    rw [trace]
    apply List.Sublist.cons
    exact (List.singleton_sublist.mpr hu).append
      (List.Sublist.cons _ ((List.singleton_sublist.mpr hv).trans (List.sublist_append_left _ _)))
  obtain ⟨readL,readR⟩ := pairRows_exact rows order nu nv
  obtain ⟨_,s0⟩ := bu _ readL
  obtain ⟨_,s1⟩ := bv _ readR
  obtain ⟨role0,first⟩ := bind_child (p := l) s0 cl
  obtain ⟨role1,second⟩ := bind_child (p := b) s1 cr
  rw [eq1] at batch
  rw [eq2] at named
  rw [eq3] at adj
  rw [eq4] at low
  rw [eq5] at high
  rw [eq6] at same
  subst h'
  exact ⟨role0,role1,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,wl,wr,hl,hr,first,second,
    output_of_obs checked cOut,_,_,_,_,_,_,_,⟨_,batch⟩,⟨_,named⟩,
    ⟨_,_,⟨_,adj⟩,⟨_,adj'⟩⟩,⟨_,_,⟨_,low⟩,⟨_,low'⟩⟩,⟨_,_,⟨_,high⟩,⟨_,high'⟩⟩,
    ⟨_,add⟩,⟨_,same⟩⟩

/-- Link both ordered recursive proofs to the verified terminal claim. -/
theorem verified_join {p : EntryReceipt} {l b : PairChild} {zk : Bool} {zkKey : ByteArray}
    (dispatchOk : checkFns s.src PairDispatch.program = true)
    (checked : checkFns s.src Ranges.program = true)
    (helpers : checkFns s.src Catalog.program = true)
    (entry : p.observed s k)
    (identity : remainingSelection k p.statement p.calls = some .rangeJoin)
    (wire : carriesPairBodies p.calls l.envelope b.envelope = true)
    (left : v7Backend.verifyV7Envelope false (l.key k) (l.wire k) l.envelope = .ok ())
    (right : v7Backend.verifyV7Envelope false (b.key k) (b.wire k) b.envelope = .ok ())
    (terminal : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val p.statement) p.envelope = .ok ()) :
    ReceiptTree.RootRow k zk p ∧ l.kind = .aggr ∧ b.kind = .aggr ∧
    ∃ vm self mid, ShapeRead s RemainingShape.rangeJoin.code mid ∧
      loadValue mid vm = .ok (keyCell k.vmKey) ∧ loadValue mid self = .ok (keyCell k.selfKey) ∧
      Join s k vm self mid p.heap l b (packDigest (Address.b2m16 p.statement)) := by
  obtain ⟨row,body,words,_⟩ := Ix.Cert.IxVMBridge.V7Envelope.root terminal
  obtain ⟨vm,self,mid,cs,shape,hv,ha,sub,run⟩ :=
    remainingDispatch_of_selected (s := s) (k := k) (statement := p.statement) dispatchOk entry identity
  obtain ⟨kl,kb,path⟩ := join (vm := vm) (self := self) (l := l) (b := b) (k := k)
    (out := packDigest (Address.b2m16 p.statement)) checked helpers left right wire sub run
  exact ⟨⟨row,body,by simpa [aggrClaimFp] using congrArg List.length words,words⟩,
    kl,kb,vm,self,mid,shape,hv,ha,path⟩

def preamble (s : Checked) (slot : F) (d headers messages pinned : Val) (h h' : Heap F) : Prop :=
  ∃ path, ObsFn (W s) "AggregationV7::aggr_load_preamble_v7"
    [.field slot,d] h (.tuple [headers,messages,pinned]) h' path ∧
    RangesObs.«AggregationV7::aggr_load_preamble_v7».Path s (.field slot) d
      h (.tuple [headers,messages,pinned]) h' path

def Variant (s : Checked) : Prop :=
  checkFns s.src RangeDynamic.program = true ∨ checkFns s.src RangeFixed.program = true

def loaded (s : Checked) (vm self : Val) (sys : Option Val) (h h' : Heap F) : Prop :=
  match sys with
  | some key => returns s "AggregationV7::aggr_load_sys_v7" [.field 0,vm,self] h key h'
  | none => ∃ r, returns s "FixedIxvmKeyV7::assert_vk_digest" [vm] h r h'

def challenges (s : Checked) (sys : Option Val) (headers msgs pins z l f ch : Val)
    (h h' : Heap F) : Prop :=
  let args := [headers,msgs,pins]
  let res := Value.tuple [z,l,f,ch]
  match sys with
  | some key => returns s "BatchVerifierV7::batch_challenges_v7" (key :: args) h res h'
  | none => returns s "FixedIxvmKeyV7::batch_challenges_fixed" args h res h'

def slice (s : Checked) (sys : Option Val) (hs pins start lo count ch l f z total stop : Val)
    (h h' : Heap F) : Prop :=
  let args := [hs,pins,start,lo,count,ch,l,f,z,Value.tuple (List.replicate 5 (.field 0))]
  let res := Value.tuple [total,stop]
  match sys with
  | some key => returns s "AggregationV7::aggr_verify_range_v7" (key :: args) h res h'
  | none => returns s "AggregationV7::aggr_verify_range_fixed_v7" args h res h'

/-- Range length, proof count, starting proof offset, both list drops,
final proof cursor and the residual comparison are those of the same
observation. The key variant fixes both verifier and challenger. -/
def Leaf (s : Checked) (vm self : Val) (out : Digest16) (h h' : Heap F) : Prop :=
  ∃ (sys : Option Val) (x : Range), ∃ headers msgs pins z l f ch lo hi idx len n j ps hs total stop
    m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁,
    loaded s vm self sys h m₁ ∧ output s out x.value m₁ m₂ ∧
    preamble s 0 x.batch headers msgs pins m₂ m₃ ∧
    challenges s sys headers msgs pins z l f ch m₃ m₄ ∧
    returns s "BatchVerifierV7::bytes8_le" [x.lo,x.hi] m₄ (.field 1) m₅ ∧
    returns s "UInt64::to_field" [x.lo] m₅ lo m₆ ∧ returns s "UInt64::to_field" [x.hi] m₆ hi m₇ ∧
    evalBinOp .sub hi lo = .ok n ∧
    returns s "ProofDeserializeV7::read_count_at" [idx] m₇ (.tuple [n,j]) m₈ ∧
    returns s RangeDynamicObs.Names.«Lists::drop<&Lists::Node<&Lists::Node<[Field; 5]>>>»
      [pins,lo] m₈ ps m₉ ∧
    returns s RangeDynamicObs.Names.«Lists::drop<ProofDeserializeV7::ShardHeaderV7>»
      [headers,lo] m₉ hs m₁₀ ∧
    slice s sys hs ps j lo n ch l f z total stop m₁₀ m₁₁ ∧
    evalBinOp .add idx len = .ok stop ∧
    returns s "GoldilocksExt5::eg5_eq" [total,x.residual] m₁₁ (.field 1) h'

theorem leaf (checked : checkFns s.src Ranges.program = true) (variant : Variant s)
    (run : ObsFn (W s) "AggregationV7::aggr_range_leaf"
      [vm,self,digestValue out] h r h' cs) : Leaf s vm self out h h' := by
  rcases variant with dyn | fixed
  · cases RangeDynamicObs.«AggregationV7::aggr_range_leaf».obs dyn run
    rename_i sys outR pre challenge le eq lo hi delta _ _ read eqN pins headers verify add eqStop last eqLast _ heap _
    rw [eq] at le
    rw [eqN] at read
    rw [eqStop] at verify
    rw [eqLast] at last
    subst h'
    exact ⟨some _,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
      ⟨_,sys⟩,output_of_obs checked outR,
      ⟨_,pre,RangesObs.«AggregationV7::aggr_load_preamble_v7».obs checked pre⟩,⟨_,challenge⟩,
      ⟨_,le⟩,⟨_,lo⟩,⟨_,hi⟩,delta,⟨_,read⟩,⟨_,pins⟩,⟨_,headers⟩,⟨_,verify⟩,add,⟨_,last⟩⟩
  · cases RangeFixedObs.«AggregationV7::aggr_range_leaf».obs fixed run
    rename_i sys outR pre challenge le eq lo hi delta _ _ read eqN pins headers verify add eqStop last eqLast _ heap _
    rw [eq] at le
    rw [eqN] at read
    rw [eqStop] at verify
    rw [eqLast] at last
    subst h'
    exact ⟨none,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
      ⟨_,_,sys⟩,output_of_obs checked outR,
      ⟨_,pre,RangesObs.«AggregationV7::aggr_load_preamble_v7».obs checked pre⟩,⟨_,challenge⟩,
      ⟨_,le⟩,⟨_,lo⟩,⟨_,hi⟩,delta,⟨_,read⟩,⟨_,pins⟩,⟨_,headers⟩,⟨_,verify⟩,add,⟨_,last⟩⟩

open Ix.Cert.IxVMBridge (claimFp)

/-- The actual range root selects one row from the batch and compares
its full digest with the commitment in the public parent row. -/
def RootRow (s : Checked) (k : WrapKeys) (out : Digest16) (h : Heap F) : Prop :=
  ∃ headers rows claim prev,
    returns s "BatchVerifierV7::batch_claims" [headers] prev rows h ∧
    SoleRow h rows claim ∧ Row h (claimFp k.vmIdx.val out) claim ∧
    (∀ i, (out i).val < 2^32)

private theorem terminal_row {rows claim digest headers : Val} {p q : Heap F}
    {a b c d : Calls}
    (checked : canonicalDecoders calls = true)
    (get : ObsFn (W s) "BatchVerifierV7::batch_claims" [headers] p rows h a)
    (only : ObsFn (W s) "AggregationV7::aggr_only_claim" [rows] h claim m b)
    (child : ObsFn (W s) decoder [.field 0,claim,natV k.vmIdx.val,natV k.aggrIdx.val,
      digestValue (packDigest (Address.b2m16 k.allowed))] m digest q c)
    (compare : ObsFn (W s) "AggregationV7::aggr_assert_digest" [digest,digestValue out] q r h' d)
    (mem : (⟨decoder, [.field 0,claim,natV k.vmIdx.val,natV k.aggrIdx.val,
      digestValue (packDigest (Address.b2m16 k.allowed))],m⟩ : Call F) ∈ calls) :
    RootRow s k out h' := by
  obtain ⟨rfl,single⟩ := onlyClaim only
  obtain ⟨words,read⟩ := canonicalDecoders.read checked mem
  obtain ⟨rep,bound⟩ := decoderWords_sound read
  obtain ⟨rfl,actual,rfl,small,typed⟩ := checkedChildOfLength rep bound child
  obtain ⟨rfl,rfl,rfl⟩ := assertDigest compare
  rcases typed with ⟨_,rfl⟩ | ⟨eq,_⟩
  · exact ⟨headers,rows,claim,p,⟨_,get⟩,single,rep,small⟩
  · exact False.elim (zero_ne_one eq)

/-- The checked path retains the distinct admission tests, all zero and
upper-end comparisons, the balance test and the ordered call trace. -/
def RootPath (s : Checked) (k : WrapKeys) (vm self : Val) (out : Digest16)
    (h : Heap F) (r : Val) (h' : Heap F) (cs : Calls) : Prop :=
  RangeDynamicObs.«AggregationV7::aggr_range_root».Path s vm self
    (natV k.vmIdx.val) (natV k.aggrIdx.val) (digestValue (packDigest (Address.b2m16 k.allowed)))
    (digestValue out) h r h' cs ∨
  RangeFixedObs.«AggregationV7::aggr_range_root».Path s vm self
    (natV k.vmIdx.val) (natV k.aggrIdx.val) (digestValue (packDigest (Address.b2m16 k.allowed)))
    (digestValue out) h r h' cs

theorem root (variant : Variant s) (checked : canonicalDecoders calls = true)
    (sub : cs.Sublist calls)
    (run : ObsFn (W s) "AggregationV7::aggr_range_root"
      [vm,self,natV k.vmIdx.val,natV k.aggrIdx.val,
        digestValue (packDigest (Address.b2m16 k.allowed)),digestValue out] h r h' cs) :
    RootPath s k vm self out h r h' cs ∧ RootRow s k out h' := by
  have path : RootPath s k vm self out h r h' cs := by
    rcases variant with dyn | fixed
    · exact .inl (RangeDynamicObs.«AggregationV7::aggr_range_root».obs dyn run)
    · exact .inr (RangeFixedObs.«AggregationV7::aggr_range_root».obs fixed run)
  refine ⟨path,?_⟩
  rcases path with dyn | fixed
  · cases dyn
    rename_i get only child compare trace
    exact terminal_row (k := k) checked get only child compare (sub.subset (by
      rw [trace]
      simp [decoder]))
  · cases fixed
    rename_i get only child compare trace
    exact terminal_row (k := k) checked get only child compare (sub.subset (by
      rw [trace]
      simp [decoder]))

private theorem public_claim {p : EntryReceipt} {zk : Bool} {zkKey : ByteArray}
    (terminal : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val p.statement) p.envelope = .ok ()) :
    ReceiptTree.RootRow k zk p := by
  obtain ⟨row,body,words,_⟩ := Ix.Cert.IxVMBridge.V7Envelope.root terminal
  exact ⟨row,body,by simpa [aggrClaimFp] using congrArg List.length words,words⟩

theorem verified_leaf {p : EntryReceipt} {zk : Bool} {zkKey : ByteArray}
    (dispatchOk : checkFns s.src PairDispatch.program = true)
    (checked : checkFns s.src Ranges.program = true) (variant : Variant s)
    (entry : p.observed s k)
    (identity : remainingSelection k p.statement p.calls = some .rangeLeaf)
    (terminal : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val p.statement) p.envelope = .ok ()) :
    ReceiptTree.RootRow k zk p ∧
    ∃ vm self mid, ShapeRead s RemainingShape.rangeLeaf.code mid ∧
      loadValue mid vm = .ok (keyCell k.vmKey) ∧ loadValue mid self = .ok (keyCell k.selfKey) ∧
      Leaf s vm self (packDigest (Address.b2m16 p.statement)) mid p.heap := by
  obtain ⟨vm,self,mid,_,shape,hv,ha,_,run⟩ :=
    remainingDispatch_of_selected (s := s) (k := k) (statement := p.statement) dispatchOk entry identity
  exact ⟨public_claim (p := p) terminal,vm,self,mid,shape,hv,ha,leaf checked variant run⟩

theorem verified_root {p : EntryReceipt} {zk : Bool} {zkKey : ByteArray}
    (dispatchOk : checkFns s.src PairDispatch.program = true) (variant : Variant s)
    (entry : p.observed s k) (valid : canonicalDecoders p.calls = true)
    (identity : remainingSelection k p.statement p.calls = some .rangeRoot)
    (terminal : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val p.statement) p.envelope = .ok ()) :
    ReceiptTree.RootRow k zk p ∧ RootRow s k (packDigest (Address.b2m16 p.statement)) p.heap ∧
    ∃ vm self mid trace, ShapeRead s RemainingShape.rangeRoot.code mid ∧
      loadValue mid vm = .ok (keyCell k.vmKey) ∧ loadValue mid self = .ok (keyCell k.selfKey) ∧
      List.Sublist trace p.calls ∧
      RootPath s k vm self (packDigest (Address.b2m16 p.statement)) mid (.tuple []) p.heap trace := by
  obtain ⟨vm,self,mid,trace,shape,hv,ha,sub,run⟩ :=
    remainingDispatch_of_selected (s := s) (k := k) (statement := p.statement) dispatchOk entry identity
  obtain ⟨path,row⟩ :=
    root (k := k) (vm := vm) (self := self) (out := packDigest (Address.b2m16 p.statement))
      variant valid sub run
  exact ⟨public_claim (p := p) terminal,row,vm,self,mid,trace,shape,hv,ha,sub,path⟩

/-- info: 'Ix.Cert.Aggr.V7Child.RangeChecks.output_of_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms output_of_obs

/-- info: 'Ix.Cert.Aggr.V7Child.RangeChecks.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms join

/-- info: 'Ix.Cert.Aggr.V7Child.RangeChecks.verified_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verified_join

/-- info: 'Ix.Cert.Aggr.V7Child.RangeChecks.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leaf

/-- info: 'Ix.Cert.Aggr.V7Child.RangeChecks.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms root

/-- info: 'Ix.Cert.Aggr.V7Child.RangeChecks.verified_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verified_leaf

/-- info: 'Ix.Cert.Aggr.V7Child.RangeChecks.verified_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verified_root

end RangeChecks
end Ix.Cert.Aggr.V7Child
