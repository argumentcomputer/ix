import Ix.Cert.Aggr.V7Child

/-! # Verified v7 wrapper chains

A shape-0 wrap can be followed by arbitrarily many shape-1 wraps. Each
intermediate envelope is checked using the transparent self key. Only the final
envelope can be hiding. The statements at successive levels are independent.

Every step needs its own observed child call and checked row correspondence.
The proof does not infer the observations or child proofs from a root proof.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

open private MultiStark.V7.PureVerifierV7.verifyEnvelopeUsing
  from MultiStark.Modules.V7.PureVerifierV7

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge.V7Envelope
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest)

/-- Canonical function indices avoid identifying distinct naturals modulo the field. -/
abbrev EntryIndex := Fin _root_.MultiStark.modulus

/-- Both entry indices and both transparent keys stay fixed through the chain.
The possible terminal hiding key is separate from this identity. -/
structure WrapKeys where
  vmKey : ByteArray
  vmIdx : EntryIndex
  selfKey : ByteArray
  aggrIdx : EntryIndex

def WrapKeys.allowed (k : WrapKeys) : ByteArray :=
  _root_.Aggr.allowedBlob k.vmKey k.vmIdx.val k.selfKey k.aggrIdx.val

/-- Target of a typed 64-byte key-address pointer in the wrapper heap. -/
def keyCell (key : ByteArray) : Val :=
  .tuple ((Address.b2m16 key).hash.data.toList.map fun b => .field (b.toNat : F))

/-- The arguments of this actual wrap must point to the two exact key addresses.
The child row is compared at the decoder inside this call. -/
def ObservedWrap (s : Checked) (k : WrapKeys) (kind : F) (child statement : ByteArray) : Prop :=
  ∃ (h h' : Heap F) (vmAddr selfAddr result : Val) (cs : Calls),
    loadValue h vmAddr = .ok (keyCell k.vmKey) ∧
    loadValue h selfAddr = .ok (keyCell k.selfKey) ∧
    carriesBody cs child = true ∧
    ObsFn (W s) "AggregationV7::aggr_wrap"
      (wrapArgs kind vmAddr selfAddr k.vmIdx.val k.aggrIdx.val
        (packDigest (Address.b2m16 k.allowed))
        (packDigest (Address.b2m16 statement))) h result h' cs

def pointsToKey (h : Heap F) (v : Val) (key : ByteArray) : Bool :=
  match loadValue h v with
  | .ok cell => cell == keyCell key
  | .error _ => false

theorem pointsToKey_ok {h : Heap F} {v : Val} {key : ByteArray}
    (ok : pointsToKey h v key = true) : loadValue h v = .ok (keyCell key) := by
  unfold pointsToKey at ok
  cases ld : loadValue h v with
  | error e => simp [ld] at ok
  | ok cell => simpa [ld] using ok

/-- Check the exact call in the public entry trace, including both VK addresses
in the heap at call time. This is an observation check, not a proof verifier. -/
def matchesWrap (k : WrapKeys) (kind : F) (statement : ByteArray) (c : Call F) : Bool :=
  c.name == "AggregationV7::aggr_wrap" &&
    match c.args with
    | _ :: vmAddr :: selfAddr :: _ =>
      c.args == wrapArgs kind vmAddr selfAddr k.vmIdx.val k.aggrIdx.val
        (packDigest (Address.b2m16 k.allowed)) (packDigest (Address.b2m16 statement)) &&
      pointsToKey c.heap vmAddr k.vmKey && pointsToKey c.heap selfAddr k.selfKey
    | _ => false

private theorem matchedCall {k : WrapKeys} {kind : F} {statement : ByteArray} {c : Call F}
    (ok : matchesWrap k kind statement c = true) :
    ∃ vmAddr selfAddr, c.name = "AggregationV7::aggr_wrap" ∧
      c.args = wrapArgs kind vmAddr selfAddr k.vmIdx.val k.aggrIdx.val
        (packDigest (Address.b2m16 k.allowed)) (packDigest (Address.b2m16 statement)) ∧
      loadValue c.heap vmAddr = .ok (keyCell k.vmKey) ∧
      loadValue c.heap selfAddr = .ok (keyCell k.selfKey) := by
  simp only [matchesWrap, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨name, ok⟩ := ok
  split at ok
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨_, _, name, ok.1.1, pointsToKey_ok ok.1.2, pointsToKey_ok ok.2⟩
  · contradiction

private theorem carriesBody_sub {child : ByteArray} {calls cs : Calls}
    (whole : carriesBody calls child = true)
    (selected : cs.any (fun c => c.name == decoder) = true)
    (sub : ∀ c ∈ cs, c ∈ calls) : carriesBody cs child = true := by
  unfold carriesBody at whole ⊢
  generalize bodyClaims false (child.extract 141 child.size) = rows at whole ⊢
  cases rows with
  | none => cases whole
  | some rows =>
    dsimp only at whole ⊢
    generalize rows.toList = l at whole ⊢
    match l with
    | [] | _ :: _ :: _ => cases whole
    | [_] =>
      simp only [carriesRow, Bool.and_eq_true] at whole ⊢
      exact ⟨selected, List.all_eq_true.mpr fun c mem => List.all_eq_true.mp whole.2 c (sub c mem)⟩

private theorem bodyInWrap {s : Checked} {k : WrapKeys} {kind : F}
    {h h' : Heap F} {vmAddr selfAddr result : Val} {calls cs : Calls}
    {child statement : ByteArray}
    (whole : carriesBody calls child = true)
    (wrap : ObsFn (W s) "AggregationV7::aggr_wrap"
      (wrapArgs kind vmAddr selfAddr k.vmIdx.val k.aggrIdx.val
        (packDigest (Address.b2m16 k.allowed))
        (packDigest (Address.b2m16 statement))) h result h' cs)
    (sub : ∀ c ∈ cs, c ∈ calls) : carriesBody cs child = true := by
  unfold wrapArgs at wrap
  obtain ⟨_, _, _, _, dispatchCall, _, wrapCalls⟩ := Obs.«AggregationV7::aggr_wrap».obs wrap
  obtain ⟨_, claim, mid, _, _, _, _, decoderCall, _⟩ := observedChild dispatchCall
  have selected : cs.any (fun c => c.name == decoder) = true := by
    refine List.any_eq_true.mpr ⟨⟨decoder, [.field kind, claim, natV k.vmIdx.val, natV k.aggrIdx.val,
      IxVM.Refinement.digestValue (packDigest (Address.b2m16 k.allowed))], mid⟩, ?_, by simp⟩
    simp [wrapCalls, decoderCall]
  exact carriesBody_sub whole selected sub

/-- Start at the public v7 entry, with an empty heap and its two digest arguments.
The supplied observation must contain the selected wrapper and the actual
child decoder must read the independently verified body row. -/
def ObservedEntry (s : Checked) (k : WrapKeys) (kind : F) (child statement : ByteArray) : Prop :=
  ∃ (h : Heap F) (calls : Calls),
    ObsFn (W s) _root_.MultiStark.aggregateV7Entry
      [IxVM.Refinement.digestValue (packDigest (Address.b2m16 k.allowed)),
       IxVM.Refinement.digestValue (packDigest (Address.b2m16 statement))] [] (.tuple []) h calls ∧
    calls.any (matchesWrap k kind statement) = true ∧
    carriesBody calls child = true

theorem ObservedEntry.wrap {s : Checked} {k : WrapKeys} {kind : F} {child statement : ByteArray}
    (run : ObservedEntry s k kind child statement) : ObservedWrap s k kind child statement := by
  obtain ⟨_, _, entry, found, body⟩ := run
  obtain ⟨c, mem, isMatch⟩ := List.any_eq_true.mp found
  obtain ⟨v, a, name, args, hv, ha⟩ := matchedCall isMatch
  obtain ⟨r, h', cs, ob, sub⟩ := entry.call_observed mem
  rw [name, args] at ob
  exact ⟨c.heap, h', v, a, r, cs, hv, ha, bodyInWrap (k := k) body ob sub, ob⟩

/-- The count is the number of recursive wraps following the mandatory VM wrap.
The decoder in a parent must read the row from the exact previous envelope.
This checks public rows and does not identify the child proof byte string.
Leaf and terminal verification remain explicit at use sites. -/
inductive WrapTrace (s : Checked) (k : WrapKeys) (leafEnv : ByteArray) :
    Nat → ByteArray → Prop where
  | leaf {statement : ByteArray} (observed : ObservedEntry s k 0 leafEnv statement) :
      WrapTrace s k leafEnv 0 statement
  | step {n : Nat} {prior statement env : ByteArray}
      (prev : WrapTrace s k leafEnv n prior)
      (verified : v7Backend.verifyV7Envelope false k.selfKey
        (aggrClaimsBytes k.allowed k.aggrIdx.val prior) env = .ok ())
      (observed : ObservedEntry s k 1 env statement) :
      WrapTrace s k leafEnv (n + 1) statement

variable {s : Checked} {k : WrapKeys} {n : Nat} {zk : Bool}
    {leafEnv rootEnv zkKey statement : ByteArray} {claim : Ix.Claim}

/-- Transport the shape-0 observation to the terminal public digest. Only
the inner envelopes are needed for this argument. The terminal acceptance
is checked separately to link the result to the final proof body. -/
theorem WrapTrace.leafObservation (path : WrapTrace s k leafEnv n statement) :
    ObservedWrap s k 0 leafEnv statement := by
  induction path with
  | leaf observed => exact observed.wrap
  | step _ verified observed ih =>
    obtain ⟨_, _, _, _, _, _, _, _, wire, wrap⟩ := observed.wrap
    have same := (recursiveObservation verified wire wrap).2.1
    obtain ⟨h, h', v, a, r, cs, hv, ha, body, first⟩ := ih
    rw [same] at first
    exact ⟨h, h', v, a, r, cs, hv, ha, body, first⟩

/-- The exact output words in the terminal batch coincide with all sixteen
words of the separately verified VM leaf, at every recursion depth. -/
theorem WrapTrace.binding (path : WrapTrace s k leafEnv n statement)
    (leafOk : v7Backend.verifyV7Envelope false k.vmKey
      (Ix.Cli.FormalAiur.ixvmClaimsBytes k.vmIdx.val claim) leafEnv = .ok ())
    (rootOk : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val statement) rootEnv = .ok ()) :
    Address.b2m16 (Ix.Claim.ser claim) = Address.b2m16 statement ∧
      ∃ l r, bodyClaims false (leafEnv.extract 141 leafEnv.size) = some #[l] ∧
        bodyClaims zk (rootEnv.extract 141 rootEnv.size) = some #[r] ∧
        l.size = 18 ∧ r.size = 34 ∧
        (l.toList.map baseToFp).drop 2 = (r.toList.map baseToFp).drop 18 := by
  obtain ⟨_, _, _, _, _, _, _, _, wire, wrap⟩ := path.leafObservation
  exact leafWrap (zk := zk) (zkKey := zkKey) leafOk rootOk wire wrap

private theorem bind_error {α β : Type} (e : String) (f : α → Except String β) :
    (throw e >>= f) = (Except.error e : Except String β) := rfl

private theorem reject_or (p : Prop) [Decidable p] (e : String) (next : Except String Unit) :
    (if p then .error e else next) = .ok () ↔ ¬p ∧ next = .ok () := by
  split <;> simp_all

/-- The verifier checks the exact transparent or hiding tag in this envelope. -/
theorem acceptedTag {key wire env : ByteArray}
    (ok : v7Backend.verifyV7Envelope zk key wire env = .ok ()) :
    env.get! 1 = (if zk then 2 else 0) := by
  change Ix.Cert.MultiStark.V7PureVerifier.verifyV7EnvelopeBytes zk key wire env = .ok () at ok
  simp only [Ix.Cert.MultiStark.V7PureVerifier.verifyV7EnvelopeBytes,
    _root_.MultiStark.V7.PureVerifierV7.verifyV7EnvelopeBytesWith,
    MultiStark.V7.PureVerifierV7.verifyEnvelopeUsing, bind_error, reject_or] at ok
  obtain ⟨_, _, _, _, _, tag, _⟩ := ok
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at tag
  exact tag.1.1.2

/-- A hiding terminal envelope cannot be reused as an intermediate child.
Even a second key and public input cannot change the mode. -/
theorem acceptedMode {zk' : Bool} {key key' wire wire' env : ByteArray}
    (ok : v7Backend.verifyV7Envelope zk key wire env = .ok ())
    (other : v7Backend.verifyV7Envelope zk' key' wire' env = .ok ()) :
    zk = zk' := by
  have same := (acceptedTag ok).symm.trans (acceptedTag other)
  cases zk <;> cases zk' <;> first | rfl | contradiction

/-- Reusing a terminal proof preserves the mode, the exact entry index and
both complete addresses. This allows unrelated candidate key bytes. -/
theorem terminalBinding {zk' : Bool} {key' allowed' statement' : ByteArray} {idx' : EntryIndex}
    (ok : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val statement) rootEnv = .ok ())
    (other : v7Backend.verifyV7Envelope zk' key'
      (aggrClaimsBytes allowed' idx'.val statement') rootEnv = .ok ()) :
    zk = zk' ∧ k.aggrIdx = idx' ∧ Address.b2m16 k.allowed = Address.b2m16 allowed' ∧
      Address.b2m16 statement = Address.b2m16 statement' := by
  obtain rfl := acceptedMode ok other
  obtain ⟨c, hc, row, _⟩ := root ok
  obtain ⟨d, hd, row', _⟩ := root other
  have eq : c = d := by simpa using hc.symm.trans hd
  subst d
  have entry := (List.cons.inj (List.cons.inj (row.symm.trans row')).2).1
  have idx := congrArg ZMod.val entry
  rw [ZMod.val_natCast_of_lt k.aggrIdx.isLt, ZMod.val_natCast_of_lt idx'.isLt] at idx
  have same : k.aggrIdx = idx' := Fin.ext idx
  subst idx'
  exact ⟨rfl, rfl, Ix.Cert.IxVMBridge.aggrClaims_digest_eq (accepted_wire_unique ok other)⟩

end Ix.Cert.Aggr.V7Child
