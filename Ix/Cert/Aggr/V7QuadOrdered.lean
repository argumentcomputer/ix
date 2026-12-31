import Ix.Cert.Aggr.V7QuadBodyRows
import Ix.Cert.Aggr.V7QuadRows
import Ix.Cert.Aggr.V7PairRows
import Ix.Cert.Aggr.V7PairChildren
import Batteries.Tactic.OpenPrivate

/-! Identify the four decoder calls in an actual quad observation. The
sublist proof preserves execution order and multiplicity. In particular,
two slots with equal claims still need two calls. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open _root_.Aggr (ChildKind)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open IxVM.Refinement (packDigest digestValue)
open private dispatchKind from Ix.Cert.Aggr.V7QuadRows
open private readDecoder slotDecoder pairRows_exact from Ix.Cert.Aggr.V7PairRows
open private bindChild acceptedPairRows from Ix.Cert.Aggr.V7PairChildren

/-- The heap row at this slot is the single row read from this child
envelope. The exact dispatch kind and digest result agree with the child. -/
def QuadChildSlot (s : Checked) (k : WrapKeys) (slot : F) (vm self : Val)
    (h : Heap F) (kind result : Val) (h' : Heap F) (child : PairChild) : Prop :=
  kind = natV child.kind.code ∧ result = digestValue child.digest ∧
  ∃ row, bodyClaims false (child.envelope.extract 141 child.envelope.size) = some #[row] ∧
    SlotRow s slot (child.kind.code : F) vm self k.vmIdx.val k.aggrIdx.val
      (packDigest (Address.b2m16 k.allowed)) h (digestValue child.digest) h' (row.toList.map baseToFp)

variable {s : Checked} {k : WrapKeys} {vm self : Val}

private theorem quadSlotDecoder (child : PairChild) {kind result : Val} {slot : F}
    {h h' : Heap F} {cs : Calls}
    (ob : ObsFn (W s) dispatch [kind, .field slot, vm, self, natV k.vmIdx.val,
      natV k.aggrIdx.val, digestValue (packDigest (Address.b2m16 k.allowed))] h result h' cs) :
    ∃ c ∈ cs, c.name = decoder ∧
      ∀ row, bodyClaims false (child.envelope.extract 141 child.envelope.size) = some #[row] →
        ChildClaim (child.kind.code : F) k.vmIdx.val k.aggrIdx.val
          (packDigest (Address.b2m16 k.allowed)) child.digest (row.toList.map baseToFp) →
        readDecoder c = some (row.toList.map baseToFp) →
        QuadChildSlot s k slot vm self h kind result h' child := by
  obtain ⟨tag, rfl⟩ := dispatchKind ob
  obtain ⟨c, mem, name, read⟩ := slotDecoder ob
  refine ⟨c, mem, name, ?_⟩
  intro row body typed found
  have loaded := read _ found
  have role : ∃ r : ChildKind, tag = (r.code : F) := by
    obtain ⟨_, _, _, _, _, _, shape, _⟩ := loaded
    rcases shape with ⟨eq, _⟩ | ⟨eq, _⟩
    · exact ⟨.ixvm, by simpa [ChildKind.code] using eq⟩
    · exact ⟨.aggr, by simpa [ChildKind.code] using eq⟩
  obtain ⟨r, rfl⟩ := role
  obtain ⟨rfl, rfl⟩ := bindChild (k := k) (child := child) loaded typed
  exact ⟨rfl, rfl, row, body, loaded⟩

/-- The enclosing trace has four decoder calls. A call from each actual
slot appears in slot order, so these are precisely the four selected
calls, even when the two pairs of rows are identical. -/
theorem quadSlotRows {calls cs₀ cs₁ cs₂ cs₃ : Calls}
    {h₀ h₁ h₂ h₃ h₄ : Heap F} {k₀ k₁ k₂ k₃ d₀ d₁ d₂ d₃ : Val}
    {a b c d : PairChild}
    (okA : v7Backend.verifyV7Envelope false (a.key k) (a.wire k) a.envelope = .ok ())
    (okB : v7Backend.verifyV7Envelope false (b.key k) (b.wire k) b.envelope = .ok ())
    (okC : v7Backend.verifyV7Envelope false (c.key k) (c.wire k) c.envelope = .ok ())
    (okD : v7Backend.verifyV7Envelope false (d.key k) (d.wire k) d.envelope = .ok ())
    (wire : carriesQuadBodies calls a.envelope b.envelope c.envelope d.envelope = true)
    (sub : (cs₀ ++ (cs₁ ++ (cs₂ ++ cs₃))).Sublist calls)
    (child₀ : ObsFn (W s) dispatch [k₀, .field 0, vm, self, natV k.vmIdx.val, natV k.aggrIdx.val,
      digestValue (packDigest (Address.b2m16 k.allowed))] h₀ d₀ h₁ cs₀)
    (child₁ : ObsFn (W s) dispatch [k₁, .field 1, vm, self, natV k.vmIdx.val, natV k.aggrIdx.val,
      digestValue (packDigest (Address.b2m16 k.allowed))] h₁ d₁ h₂ cs₁)
    (child₂ : ObsFn (W s) dispatch [k₂, .field 2, vm, self, natV k.vmIdx.val, natV k.aggrIdx.val,
      digestValue (packDigest (Address.b2m16 k.allowed))] h₂ d₂ h₃ cs₂)
    (child₃ : ObsFn (W s) dispatch [k₃, .field 3, vm, self, natV k.vmIdx.val, natV k.aggrIdx.val,
      digestValue (packDigest (Address.b2m16 k.allowed))] h₃ d₃ h₄ cs₃) :
    QuadChildSlot s k 0 vm self h₀ k₀ d₀ h₁ a ∧
    QuadChildSlot s k 1 vm self h₁ k₁ d₁ h₂ b ∧
    QuadChildSlot s k 2 vm self h₂ k₂ d₂ h₃ c ∧
    QuadChildSlot s k 3 vm self h₃ k₃ d₃ h₄ d := by
  obtain ⟨x₀, mem₀, tag₀, bind₀⟩ := quadSlotDecoder (k := k) a child₀
  obtain ⟨x₁, mem₁, tag₁, bind₁⟩ := quadSlotDecoder (k := k) b child₁
  obtain ⟨x₂, mem₂, tag₂, bind₂⟩ := quadSlotDecoder (k := k) c child₂
  obtain ⟨x₃, mem₃, tag₃, bind₃⟩ := quadSlotDecoder (k := k) d child₃
  have order : [x₀, x₁, x₂, x₃].Sublist calls :=
    ((List.singleton_sublist.mpr mem₀).append ((List.singleton_sublist.mpr mem₁).append
      ((List.singleton_sublist.mpr mem₂).append (List.singleton_sublist.mpr mem₃)))).trans sub
  have picked := order.filter (fun call => call.name == decoder)
  simp only [List.filter_cons, tag₀, tag₁, tag₂, tag₃, beq_self_eq_true,
    ↓reduceIte, List.filter_nil] at picked
  obtain ⟨count, ab, cd⟩ := carriesQuadBodies_iff.mp wire
  have four : quadDecoders calls = [x₀, x₁, x₂, x₃] := (picked.eq_of_length count.symm).symm
  rw [four] at ab cd
  change carriesPairBodies [x₀, x₁] a.envelope b.envelope = true at ab
  change carriesPairBodies [x₂, x₃] c.envelope d.envelope = true at cd
  obtain ⟨ra, rb, ha, hb, ca, cb, front⟩ := acceptedPairRows okA okB ab
  obtain ⟨rc, rd, hc, hd, cc, cd', back⟩ := acceptedPairRows okC okD cd
  obtain ⟨fa, fb⟩ := pairRows_exact front (List.Sublist.refl _) tag₀ tag₁
  obtain ⟨fc, fd⟩ := pairRows_exact back (List.Sublist.refl _) tag₂ tag₃
  exact ⟨bind₀ ra ha ca fa, bind₁ rb hb cb fb, bind₂ rc hc cc fc, bind₃ rd hd cd' fd⟩

end Ix.Cert.Aggr.V7Child
