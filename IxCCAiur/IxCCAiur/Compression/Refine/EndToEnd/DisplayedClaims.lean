import IxCCAiur.Compression.Refine.EndToEnd.CompiledConsumer
import Ix.Cli.ClaimPolicy

/-! # The displayed Check or CheckEnv and its Binding proof

The direct verifier hashes the serialization of the displayed claim. The
compiled verifier parses the frame stored under that digest. The two frames
are identical or their bytes give a collision. On equal frames, the two
parsers agree on the subject, binding, validator and optional roots.
-/

set_option autoImplicit false
universe u

namespace IxCC.AiurBackend.IxVMCertChain

open IxCCAiur.IxVM Wire IxonWire WireLift ClaimVerify AxiomsTreeSemantics
open Refine.EndToEnd.CompiledIxVMAggrE2E (IxVMVSetFullTwoRunConclusion)
open IxVM.Refinement (packDigest)
open Ix (Claim ClaimContext)

def TypingFrame (frame : ByteList) (c : Claim) (table : Address) : Prop :=
  let hdr := parseClaimHeader frame
  let pc := parseClaimContext hdr.rest
  let target := parseAddrWords pc.rest
  let asm := parseOptAddrWords target.rest
  ∃ ctx : ClaimContext, c.context? = some ctx ∧ ctx.literalClass = false ∧
    ctx.binding = table ∧ ctx.spec = addressOfDigestWords specDigestWords ∧
    hdr.ok = true ∧ hdr.validator = (if ctx.bindingAssumed then 4 else 3) ∧
    pc.ok = true ∧ addressOfDigestWords pc.bindingAddr = table ∧
    (if pc.hasAxioms then some (addressOfDigestWords pc.axiomsAddr) else none) = ctx.axioms ∧
    target.ok = true ∧ asm.ok = true ∧ asm.rest = .nil ∧
    let subject := addressOfDigestWords target.addr
    let assumed := if asm.hasAddr then some (addressOfDigestWords asm.addr) else none
    ((hdr.kind = .check ∧ c = .check ctx subject assumed) ∨
      (hdr.kind = .checkEnv ∧ c = .checkEnv ctx subject assumed))

def BindingFrame (frame : ByteList) (table : Address) : Prop :=
  let hdr := parseClaimHeader frame
  let spec := parseAddrWords hdr.rest
  let addr := parseAddrWords spec.rest
  hdr.ok = true ∧ hdr.kind = .binding ∧ hdr.validator = 3 ∧ spec.ok = true ∧
    digestWordsEq spec.addr specDigestWords = true ∧ addr.ok = true ∧
    addressOfDigestWords addr.addr = table ∧ addr.rest = .nil

theorem displayedTyping {c : Claim} {table : Address}
    (ok : c.WF) (pair : Ix.Cli.ClaimPolicy.bindingMatches table c = true)
    (build : Ix.Cli.ClaimPolicy.specOf? c = some (addressOfDigestWords specDigestWords)) :
    TypingFrame (byteListOfByteArray c.ser) c table := by
  obtain ⟨ctx, hc, literal, same⟩ := Ix.Cli.ClaimPolicy.bindingMatches_context pair
  cases c <;> try simp [Ix.Cli.ClaimPolicy.bindingMatches] at pair
  case check actual a asm =>
    have sameCtx : actual = ctx := Option.some.inj hc
    subst ctx
    have spec : actual.spec = addressOfDigestWords specDigestWords := Option.some.inj build
    obtain ⟨hdr, tag, v, context, binding, axioms, target, subject, opt, assumptions, rest⟩ :=
      claimDe_check_refines_wire spec (Claim.de_ser _ ok)
    refine ⟨actual, rfl, literal, same, spec, hdr, v, context, binding.trans same, axioms,
      target, opt, rest, .inl ⟨tag, ?_⟩⟩
    exact congrArg₂ (Claim.check actual) subject.symm assumptions.symm
  case checkEnv actual a asm =>
    have sameCtx : actual = ctx := Option.some.inj hc
    subst ctx
    have spec : actual.spec = addressOfDigestWords specDigestWords := Option.some.inj build
    obtain ⟨hdr, tag, v, context, binding, axioms, target, subject, opt, assumptions, rest⟩ :=
      claimDe_checkEnv_refines_wire spec literal (Claim.de_ser _ ok)
    refine ⟨actual, rfl, literal, same, spec, hdr, v, context, binding.trans same, axioms,
      target, opt, rest, .inr ⟨tag, ?_⟩⟩
    exact congrArg₂ (Claim.checkEnv actual) subject.symm assumptions.symm

theorem CompiledReceipt.displayed {p : VerifyParams} {raw : ByteArray}
    (run : CompiledReceipt p (digestWordsOfAddress (Address.blake3Pure raw))) :
    ClaimBytesCollision p raw ∨ p.claim = byteListOfByteArray raw := by
  rcases claim_eq_or_claimBytesCollision run.digest with same | collision
  · right
    rw [← same, byteListOfByteArray_ofByteList run.valid.1]
  · exact .inl collision

/-- Both accepted inputs in the two-run leaf conclusion are tied to the
same table selected by the CLI. This applies to shard claims too, without
asserting discharge of the assumptions named in a shard. -/
theorem fullClaimFrames {hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}} {c : Claim} {table : Address}
    (ok : c.WF) (bindingOk : (Claim.binding (addressOfDigestWords specDigestWords) table).WF)
    (pair : Ix.Cli.ClaimPolicy.bindingMatches table c = true)
    (build : Ix.Cli.ClaimPolicy.specOf? c = some (addressOfDigestWords specDigestWords))
    (h : IxVMVSetFullTwoRunConclusion hΩ
      (packDigest (Address.blake3Pure c.ser))
      (packDigest (Address.blake3Pure (Claim.binding (addressOfDigestWords specDigestWords) table).ser))) :
    let b := Claim.binding (addressOfDigestWords specDigestWords) table
    ∃ p q,
      CompiledReceipt p (digestWordsOfAddress (Address.blake3Pure c.ser)) ∧
      CompiledReceipt q (digestWordsOfAddress (Address.blake3Pure b.ser)) ∧
      (ClaimBytesCollision p c.ser ∨ ClaimBytesCollision q b.ser ∨
        (p.claim = byteListOfByteArray c.ser ∧ q.claim = byteListOfByteArray b.ser ∧
         TypingFrame p.claim c table ∧ BindingFrame q.claim table)) := by
  intro b
  obtain ⟨p, q, hp, hq⟩ := fullClaimReceipts (claim := c.ser) (binding := b.ser) h
  refine ⟨p, q, hp, hq, ?_⟩
  rcases hp.displayed with col | a
  · exact .inl col
  rcases hq.displayed with col | d
  · exact .inr (.inl col)
  refine .inr (.inr ⟨a, d, ?_, ?_⟩)
  · rw [a]; exact displayedTyping ok pair build
  · rw [d]; exact claimDe_binding_refines_wire (Claim.de_ser _ bindingOk)

end IxCC.AiurBackend.IxVMCertChain

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.fullClaimFrames [propext, Classical.choice, Quot.sound]
