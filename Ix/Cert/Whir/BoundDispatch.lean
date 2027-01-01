import Batteries.Tactic.OpenPrivate
import Ix.Cli.PureStarkVerifierKernel
import Ix.Cert.Whir.EnvelopeV2Pins

/-! The production WHIR envelope verifier connects a decoded v7 claim row
to the concrete Hop 4 verifier selected by the checked header. This result
concerns the executable dispatch and does not assume a trace or a random oracle. -/

set_option autoImplicit false

namespace Ix.Cert.Whir.BoundVerifier

open Ix.Cert.Whir
open private verifyEnvelopeCore from Ix.Cert.Whir.BoundVerifier
open Ix.Crypto.Blake2b512 (Digest64)
open Ix.Cert.MultiStark.V7PureVerifier (v7ClaimDigest64 v7ClaimDigest64OfBytes)
open Cryptix.CertiFRI.P3.Wire (decodeClaims)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)

/-- Shared dispatch proof for the installed hashes and for the single-digest
oracle. The selected program must pass the same pin check in both cases. -/
private theorem core_dispatch
    {hashClaims : ByteArray → Except String ByteArray}
    {derive3 : Hop3Tier → Digest64 → Digest64}
    {derive4a : Hop4Preset → Digest64 → Digest64 → Digest64}
    {backend : BoundHop4Backend} {vk wire env : ByteArray} {res : VerifiedWhirV2Envelope}
    (ok : verifyEnvelopeCore backend hashClaims derive3 derive4a vk wire env true = .ok res) :
    let hdr := res.header
    WhirEnvelopeHeaderV2.decode env true true = .ok hdr ∧
    Digest64.ofBytes? vk = some hdr.innerVkDigest64 ∧
    isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true ∧
    (∃ bytes, hashClaims wire = .ok bytes ∧
      Digest64.ofBytes? bytes = some hdr.claimDigest64) ∧
    (let hop3 := derive3 hdr.hop3Tier hdr.innerVkDigest64
     let hop4a := if hdr.viaM24Bridge then
       some (toCryptixDigest64 (derive4a hdr.preset hdr.innerVkDigest64 hop3))
       else none
     let verify := if hdr.zk then backend.verifyZk else backend.verifyTransparent
     verify hdr.hop3Tier hdr.preset (hop4WhirParamsForHeader hdr)
       (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
       (toCryptixDigest64 hop3) (env.extract whirHeaderV2Len env.size) hop4a = true) := by
  unfold verifyEnvelopeCore at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok; · cases ok
  split at ok; · cases ok
  cases hdec : WhirEnvelopeHeaderV2.decode env true true with
  | error _ => simp [WhirEnvelopeHeaderV2.decodeEnvelope, hdec, Except.mapError] at ok
  | ok hdr =>
    simp only [WhirEnvelopeHeaderV2.decodeEnvelope, hdec, Except.mapError] at ok
    cases hvk : Digest64.ofBytes? vk with
    | none => simp [hvk] at ok
    | some expected =>
      simp only [hvk] at ok
      split at ok; · cases ok
      rename_i hne
      have he : hdr.innerVkDigest64 = expected := Decidable.of_not_not hne
      subst expected
      split at ok; · cases ok
      rename_i pin
      have pinned : isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true := by
        unfold isPinnedAggrV7Vk64 PinnedAggrV7Program.isPinnedVk64
        cases h : PinnedAggrV7Program.ofVkDigest64? hdr.innerVkDigest64 with
        | none => simp [h] at pin
        | some _ => rfl
      cases hrows : hashClaims wire with
      | error _ => simp [hrows] at ok
      | ok bytes =>
        simp only [hrows] at ok
        cases hcl : Digest64.ofBytes? bytes with
        | none => simp [hcl] at ok
        | some claim =>
          simp only [hcl] at ok
          split at ok; · cases ok
          rename_i hne'
          have hc : hdr.claimDigest64 = claim := Decidable.of_not_not hne'
          subst claim
          let body := env.extract whirHeaderV2Len env.size
          cases hu : unpackHop4InnerEnvelope body hdr.zk (some body.size) with
          | error _ => simp [body] at hu; simp [hu] at ok
          | ok _ =>
            simp only [body] at hu
            simp only [hu] at ok
            split at ok
            · split at ok
              · cases hb : hdr.viaM24Bridge <;> cases hz : hdr.zk <;>
                  simp only [hb, hz, Bool.false_eq_true, ↓reduceIte] at ok <;> split at ok
                all_goals
                  rename_i hverified
                  cases ok
                all_goals
                  refine ⟨rfl, rfl, pinned, ⟨bytes, rfl, hcl⟩, ?_⟩
                  simp only [hb, hz, Bool.false_eq_true, ↓reduceIte]
                  exact hverified
              · cases ok
            · cases ok

/-- Acceptance fixes the expected VK, the digest of precisely the decoded public rows,
the body after the header and the optional derived Hop 4a key. -/
theorem verifyBoundWhirEnvelopeV2With_dispatch
    {backend : BoundHop4Backend} {vk wire env : ByteArray} {res : VerifiedWhirV2Envelope}
    (ok : verifyBoundWhirEnvelopeV2With backend vk wire env true = .ok res) :
    let hdr := res.header
    WhirEnvelopeHeaderV2.decode env true true = .ok hdr ∧
    Digest64.ofBytes? vk = some hdr.innerVkDigest64 ∧
    (∃ rows, decodeClaims wire = some rows ∧
      Digest64.ofBytes? (v7ClaimDigest64 rows) = some hdr.claimDigest64) ∧
    (let hop3 := deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64
     let hop4a := if hdr.viaM24Bridge then
       some (toCryptixDigest64 (deriveHop4aVkDigest64 hdr.preset hdr.innerVkDigest64 hop3))
       else none
     let verify := if hdr.zk then backend.verifyZk else backend.verifyTransparent
     verify hdr.hop3Tier hdr.preset (hop4WhirParamsForHeader hdr)
       (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
       (toCryptixDigest64 hop3) (env.extract whirHeaderV2Len env.size) hop4a = true) := by
  unfold verifyBoundWhirEnvelopeV2With at ok
  obtain ⟨decoded, key, _, ⟨bytes, read, digest⟩, dispatched⟩ := core_dispatch ok
  refine ⟨decoded, key, ?_, dispatched⟩
  unfold v7ClaimDigest64OfBytes _root_.MultiStark.V7.PureVerifierV7.v7ClaimDigest64OfBytes at read
  cases h : decodeClaims wire with
  | none => simp [h] at read
  | some rows =>
    simp only [h, Except.ok.injEq] at read
    subst bytes
    exact ⟨rows, rfl, digest⟩

open Cryptix.CertiWHIR (blake2bWhirOracle)
open Cryptix.CertiWHIR.WhirVerTables (prodWhirVerConfigFor)
open Cryptix.CertiWHIR.Hop4Air
  (verifyBoundHop4TransparentForWhirVerWith verifyBoundHop4ZkForWhirVerWith)

/-- The installed backend binds the pinned program and the digest of all
public rows to the concrete verifier for the selected production schedule.
This does not transfer an ideal-oracle theorem to the concrete hash. -/
theorem accepted_v2_dispatch {vk wire env : ByteArray} {hdr : WhirEnvelopeHeaderV2}
    (ok : v7Backend.verifyWhirV2Envelope vk wire env = .ok hdr) :
    WhirEnvelopeHeaderV2.decode env true true = .ok hdr ∧
    Digest64.ofBytes? vk = some hdr.innerVkDigest64 ∧
    isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true ∧
    (∃ rows, decodeClaims wire = some rows ∧
      Digest64.ofBytes? (v7ClaimDigest64 rows) = some hdr.claimDigest64) ∧
    (let hop3 := deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64
     let hop4a := if hdr.viaM24Bridge then
       some (toCryptixDigest64 (deriveHop4aVkDigest64 hdr.preset hdr.innerVkDigest64 hop3))
       else none
     let cfg := prodWhirVerConfigFor hdr.viaM24Bridge
       (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
     let key := toCryptixDigest64 hdr.innerVkDigest64
     let claim := toCryptixDigest64 hdr.claimDigest64
     let body := env.extract whirHeaderV2Len env.size
     let params := hop4WhirParamsForHeader hdr
     (if hdr.zk then
       verifyBoundHop4ZkForWhirVerWith blake2bWhirOracle cfg params key claim
         (toCryptixDigest64 hop3) body hop4a
      else
       verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg params key claim
         (toCryptixDigest64 hop3) body hop4a) = true) := by
  change verifyBoundWhirEnvelopeV2Bytes vk wire env = .ok hdr at ok
  have hp := (verifyBoundWhirEnvelopeV2Bytes_strict_cap_and_pinned ok).2
  unfold verifyBoundWhirEnvelopeV2Bytes at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  cases h : verifyBoundWhirEnvelopeV2With defaultBoundHop4Backend vk wire env true with
  | error _ => simp [h] at ok
  | ok res =>
    simp only [h, Except.ok.injEq] at ok
    subst hdr
    obtain ⟨hdec, hvk, hcl, hv⟩ := verifyBoundWhirEnvelopeV2With_dispatch h
    refine ⟨hdec, hvk, hp, hcl, ?_⟩
    cases hb : res.header.viaM24Bridge <;> cases hz : res.header.zk <;>
      simp only [hb, hz, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> exact hv

end Ix.Cert.Whir.BoundVerifier
