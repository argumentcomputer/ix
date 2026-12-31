import Ix.Cert.Aggr.AggregationV7Sound
import Ix.Cert.Aggr.V7PairChildren
import Ix.Cert.MultiStark.V7PureVerifierSound
import CryptixProofs.CertiFRI.P3.KeyCanonical
import Batteries.Tactic.OpenPrivate

/-! # Transparent v7 child proofs from the installed verifier

The child predicate uses the installed envelope verifier and Ix ROM
policy. The fixed-offset CLI header check follows from the key decoder
on that same invocation. The canonical VM and recursive child wires
supply the nonempty row check required by the aggregation tree.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Ix.Cert.Aggr.V7Child

open Cryptix.CertiFRI.P3 (Digest64 Goldilocks)
open Cryptix.CertiFRI.P3.Wire
open Ix.Cert.V7.KeyValidate (validateV7KeyHeader readU16LE)
open Ix.Cert.MultiStark.V7PureVerifier (decodeV7Key DecodedV7Key)
open Ix.Cert.MultiStark.V7PureVerifierSound
open Ix.Cert.IxVMBridge (aggrClaimFp claimFp)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open private decoder_runList_u16 decoder_runList_ensure decoder_runList_digest64 digest64DecPub
  from Ix.Cert.MultiStark.V7PureVerifierSound

/-- The witness is the envelope supplied to the installed transparent verifier. -/
def InstalledChild (vk wire : ByteArray) : Prop :=
  ∃ env, v7Backend.verifyV7Envelope false vk wire env = .ok ()

private theorem u16_at {vk : ByteArray} {i n : Nat} {bs rest : List UInt8}
    (pos : vk.data.toList.drop i = bs) (h : u16 bs = some (n, rest)) :
    readU16LE vk i = n ∧ vk.data.toList.drop (i + 2) = rest ∧ i + 2 ≤ vk.size := by
  rcases bs with _ | ⟨lo, _ | ⟨hi, tail⟩⟩ <;>
    simp only [u16, uLE, uLEAux, Nat.mul_zero, Nat.add_zero, Option.some.injEq,
      Prod.mk.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have len := congrArg List.length pos
  simp only [List.length_drop, Array.length_toList, List.length_cons] at len
  have enough : i + 2 ≤ vk.size := by change i + 2 ≤ vk.data.size; omega
  have first : vk.data.toList[i]? = some lo := by
    have e : (vk.data.toList.drop i)[0]? = some lo := by rw [pos]; rfl
    simpa only [List.getElem?_drop, Nat.add_zero] using e
  have second : vk.data.toList[i+1]? = some hi := by
    have e : (vk.data.toList.drop i)[1]? = some hi := by rw [pos]; rfl
    simpa only [List.getElem?_drop] using e
  refine ⟨?_, by rw [← List.drop_drop, pos]; rfl, enough⟩
  have loEq : vk[i]'(by omega) = lo := (List.getElem?_eq_some_iff.mp first).choose_spec
  have hiEq : vk[i+1]'(by omega) = hi := (List.getElem?_eq_some_iff.mp second).choose_spec
  unfold readU16LE
  rw [dite_eq_left (show i < vk.size by omega), dite_eq_left (show i + 1 < vk.size by omega),
    loEq, hiEq]
  dsimp only
  rw [Nat.shiftLeft_eq]
  omega

private theorem next_word {bs rest : List UInt8} {n : Nat}
    (h : u64 bs = some (n, rest)) : bs.drop 8 = rest := by
  rw [← (u64_reads h).2]
  rfl

private theorem digest_rest {bs rest : List UInt8} {d : Digest64}
    (h : digest64DecPub bs = some (d, rest)) : bs.drop 64 = rest := by
  unfold digest64DecPub at h
  obtain ⟨_, _, h0, h⟩ := bind_eq_some_inv h
  obtain ⟨_, _, h1, h⟩ := bind_eq_some_inv h
  obtain ⟨_, _, h2, h⟩ := bind_eq_some_inv h
  obtain ⟨_, _, h3, h⟩ := bind_eq_some_inv h
  obtain ⟨_, _, h4, h⟩ := bind_eq_some_inv h
  obtain ⟨_, _, h5, h⟩ := bind_eq_some_inv h
  obtain ⟨_, _, h6, h⟩ := bind_eq_some_inv h
  obtain ⟨_, _, h7, h⟩ := bind_eq_some_inv h
  have e := congrArg Prod.snd (pure_eq_some_inv h)
  have drops : bs.drop 64 =
      (((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8 := by
    simp only [List.drop_drop]
  rw [drops]
  rw [next_word h0, next_word h1, next_word h2, next_word h3, next_word h4,
    next_word h5, next_word h6, next_word h7]
  exact e.symm

private theorem transparent_header {vk : ByteArray}
    {lb lfp arity q cpow qpow count : Nat}
    (size : 88 ≤ vk.size)
    (v : readU16LE vk 0 = 8) (ext : readU16LE vk 2 = 5)
    (batch : readU16LE vk 4 = 1)
    (blow : readU16LE vk 70 = lb) (cap : readU16LE vk 72 = 0)
    (finalLen : readU16LE vk 74 = lfp) (ar : readU16LE vk 76 = arity)
    (queries : readU16LE vk 78 = q) (commit : readU16LE vk 80 = cpow)
    (query : readU16LE vk 82 = qpow) (pin : readU16LE vk 84 = 1)
    (circuits : readU16LE vk 86 = count) (positive : 0 < count)
    (floor : Ix.Cert.V7.meetsCdhz25Floor ⟨lb, q, cpow, qpow, arity, lfp, 0⟩ = true) :
    validateV7KeyHeader vk false = .ok () := by
  have guards : lb < 32 ∧ arity ≠ 1 := by
    simp only [Ix.Cert.V7.meetsCdhz25Floor, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at floor
    omega
  have badAr : (arity == 1) = false := beq_false_of_ne guards.2
  simp [validateV7KeyHeader, show ¬ vk.size < 6 by omega, Nat.not_lt.mpr size, v, ext, batch,
    blow, cap, finalLen, ar, queries, commit, query, pin, circuits, positive, badAr,
    guards.1, floor, bind, Except.bind, pure, Except.pure]

/-- Parse the admitted transparent key with the same reader as the
installed backend and locate every header word at its CLI byte offset. -/
theorem decoded_header {vk : ByteArray} {key : DecodedV7Key}
    (ok : decodeV7Key vk = some key) : validateV7KeyHeader vk false = .ok () := by
  unfold decodeV7Key _root_.MultiStark.V7.PureVerifierV7.decodeV7KeyWith Decoder.run at ok
  obtain ⟨_, r1, read1, ok⟩ := decoder_runList_u16 ok
  obtain ⟨v, ok⟩ := decoder_runList_ensure ok
  obtain ⟨_, r2, read2, ok⟩ := decoder_runList_u16 ok
  obtain ⟨ext, ok⟩ := decoder_runList_ensure ok
  obtain ⟨_, r3, read3, ok⟩ := decoder_runList_u16 ok
  obtain ⟨batch, ok⟩ := decoder_runList_ensure ok
  obtain ⟨_, r4, read4, ok⟩ := decoder_runList_digest64 ok
  obtain ⟨lb, r5, read5, ok⟩ := decoder_runList_u16 ok
  obtain ⟨cap, r6, read6, ok⟩ := decoder_runList_u16 ok
  obtain ⟨lfp, r7, read7, ok⟩ := decoder_runList_u16 ok
  obtain ⟨arity, r8, read8, ok⟩ := decoder_runList_u16 ok
  obtain ⟨q, r9, read9, ok⟩ := decoder_runList_u16 ok
  obtain ⟨cpow, r10, read10, ok⟩ := decoder_runList_u16 ok
  obtain ⟨qpow, r11, read11, ok⟩ := decoder_runList_u16 ok
  obtain ⟨pin, r12, read12, ok⟩ := decoder_runList_u16 ok
  obtain ⟨fri, ok⟩ := decoder_runList_ensure ok
  obtain ⟨count, _, read13, ok⟩ := decoder_runList_u16 ok
  obtain ⟨positive, _⟩ := decoder_runList_ensure ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at fri v ext batch positive
  obtain ⟨⟨⟨⟨⟨capOk, pinOk⟩, _⟩, _⟩, _⟩, floor⟩ := fri
  subst cap
  obtain ⟨h0, p1, _⟩ := u16_at (vk := vk) (i := 0) List.drop_zero read1
  obtain ⟨h2, p2, _⟩ := u16_at p1 read2
  obtain ⟨h4, p3, _⟩ := u16_at p2 read3
  have p4 : vk.data.toList.drop 70 = r4 := by
    rw [show 70 = (0+2+2+2)+64 from rfl, ← List.drop_drop, p3, digest_rest read4]
  obtain ⟨h70, p5, _⟩ := u16_at p4 read5
  obtain ⟨h72, p6, _⟩ := u16_at p5 read6
  obtain ⟨h74, p7, _⟩ := u16_at p6 read7
  obtain ⟨h76, p8, _⟩ := u16_at p7 read8
  obtain ⟨h78, p9, _⟩ := u16_at p8 read9
  obtain ⟨h80, p10, _⟩ := u16_at p9 read10
  obtain ⟨h82, p11, _⟩ := u16_at p10 read11
  obtain ⟨h84, p12, _⟩ := u16_at p11 read12
  obtain ⟨h86, _, size⟩ := u16_at p12 read13
  exact transparent_header size (h0.trans v) (h2.trans ext) (h4.trans batch)
    h70 h72 h74 h76 h78 h80 h82 (h84.trans pinOk) h86 positive floor

/-- The header is validated on the actual key supplied to this envelope. -/
theorem installed_header {vk wire env : ByteArray}
    (ok : v7Backend.verifyV7Envelope false vk wire env = .ok ()) :
    validateV7KeyHeader vk false = .ok () := by
  have key := (Ix.Cert.IxVMBridge.V7Envelope.accepted_parts ok).2.2
  simp only [Bool.false_eq_true, ↓reduceIte] at key
  obtain ⟨_, hk, _⟩ := key
  exact decoded_header hk

/-- Both installed child kinds carry a single, nonempty canonical row.
The row read from the host input also comes from the proof preamble. -/
theorem PairChild.accepted_frame {c : PairChild} {k : WrapKeys}
    (ok : v7Backend.verifyV7Envelope false (c.key k) (c.wire k) c.envelope = .ok ()) :
    validV7ClaimsBytes (c.wire k) = true ∧
    ∃ row, decodeClaims (c.wire k) = some #[row] ∧
      Ix.Cert.MultiStark.V7PureVerifier.bodyClaims false
        (c.envelope.extract 141 c.envelope.size) = some #[row] ∧
      ((c.kind = .ixvm ∧ row.size = 18) ∨ (c.kind = .aggr ∧ row.size = 34)) := by
  obtain ⟨row, body, typed⟩ := PairChild.accepted ok
  obtain ⟨_, wire, read, _⟩ := Ix.Cert.IxVMBridge.V7Envelope.accepted_rows ok
  have dec := wire.trans (read.symm.trans body)
  have shape : (c.kind = .ixvm ∧ row.size = 18) ∨ (c.kind = .aggr ∧ row.size = 34) := by
    rcases typed with ⟨tag, fields⟩ | ⟨tag, fields⟩
    · exact .inl ⟨by cases h : c.kind <;> simp [h, _root_.Aggr.ChildKind.code] at tag ⊢,
        by simpa [claimFp] using congrArg List.length fields⟩
    · exact .inr ⟨by cases h : c.kind <;> simp [h, _root_.Aggr.ChildKind.code] at tag ⊢,
        by simpa [aggrClaimFp] using congrArg List.length fields⟩
  refine ⟨?_, row, dec, body, shape⟩
  simp [validV7ClaimsBytes, dec]
  intro empty
  rcases shape with ⟨_, size⟩ | ⟨_, size⟩ <;> simp [empty] at size

/-- Preserve the exact key and public wire of this supplied envelope.
The witness for `InstalledChild` is the original child envelope itself. -/
def PairChild.verified (c : PairChild) (k : WrapKeys)
    (ok : v7Backend.verifyV7Envelope false (c.key k) (c.wire k) c.envelope = .ok ()) :
    VerifiedChildProofV7 InstalledChild where
  vkBytes := c.key k
  claimsBytes := c.wire k
  allowZk := false
  vkHeaderOk := by rw [installed_header ok]; rfl
  claimsFrameOk := (PairChild.accepted_frame ok).1
  verified := ⟨c.envelope, ok⟩

/-- info: 'Ix.Cert.Aggr.V7Child.PairChild.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PairChild.verified

/-- info: 'Ix.Cert.Aggr.V7Child.decoded_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decoded_header

/-- info: 'Ix.Cert.Aggr.V7Child.installed_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms installed_header

/-- info: 'Ix.Cert.Aggr.V7Child.PairChild.accepted_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PairChild.accepted_frame

end Ix.Cert.Aggr.V7Child
