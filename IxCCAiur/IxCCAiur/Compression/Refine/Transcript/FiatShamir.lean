import IxCCAiur.Compression.Refine.Transcript.Absorb2
import Ix.Cert.MultiStarkSource.Obs.MTranscript

/-! # The shard transcript against the mirror (`Refine.Transcript`)

`Transcript::shard_fiat_shamir(input, shard, s2, q, accs)` forks the batch transcript for one
shard: it appends the shard index, the stage-2 cap and the accumulators, samples `α`, appends
the quotient cap and samples `ζ`. The mirror's `shardFiatShamir` does the same on `ByteList`s.

The mirror's sampler gives up after 64 rejected words in a row (`ok = 0`), the deployed one does
not; `shard_fiat_shamir_refines` therefore takes the mirror's acceptance as its side condition,
together with the shard index below `2^32` (the mirror writes it with `u64BytesOfU32`) and the
absorbed input below `2^64` bytes (`ShardInputOk`, the domain of the keyed BLAKE3 contract). -/

set_option autoImplicit false

namespace Refine.Transcript

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs.Names
open Refine.StarkVerifier (RepExt RepExtList RepDigestList repBytes_nil_snoc snoc_b8_refines
  snoc_cap_refines accs_onto_refines concat_refines val_natCast_canon u64BytesOfNat_u32
  repDigestList_mono repExtList_mono)
open Refine.Goldilocks (gl_to_bytes_refines gl_val_refines u64Ok_u64BytesOfNat)

/-! ## The mirror's samplers -/

/-- An accepted base sample is the value of its raw word, which is below the order. -/
theorem chSampleGlFuel_val : ∀ (fuel : Nat) (st : ChallengerState),
    (chSampleGlFuel fuel st).ok = 1 →
      glLtPBytes (chSampleGlFuel fuel st).raw = 1 ∧
        (chSampleGlFuel fuel st).val = glValBytes (chSampleGlFuel fuel st).raw
  | 0, _, hok => by simp [chSampleGlFuel] at hok
  | fuel + 1, st, hok => by
    unfold chSampleGlFuel at hok ⊢
    dsimp only at hok ⊢
    split
    · next hlt => exact ⟨by simpa using hlt, rfl⟩
    · next hlt =>
      simp only [hlt] at hok
      exact chSampleGlFuel_val fuel _ hok

/-- Sampling from a state whose input buffer is a digest, or whose output buffer is empty,
leaves a digest in the input buffer. -/
theorem chSample8_len {st : ChallengerState}
    (hs : st.output = .nil ∨ byteListLen st.input = 32) :
    byteListLen (chSample8 st).state.input = 32 := by
  unfold chSample8
  cases ho : st.output with
  | nil => simp [CompressWrapSpec.byteListLen_digest32Onto, byteListLen]
  | cons b rest =>
    rcases hs with hs | hs
    · rw [ho] at hs; cases hs
    · exact hs

theorem chSampleGlFuel_len : ∀ (fuel : Nat) (st : ChallengerState),
    (st.output = .nil ∨ byteListLen st.input = 32) → (chSampleGlFuel fuel st).ok = 1 →
      byteListLen (chSampleGlFuel fuel st).state.input = 32
  | 0, _, _, hok => by simp [chSampleGlFuel] at hok
  | fuel + 1, st, hs, hok => by
    unfold chSampleGlFuel at hok ⊢
    dsimp only at hok ⊢
    split
    · exact chSample8_len hs
    · next hlt =>
      simp only [hlt] at hok
      exact chSampleGlFuel_len fuel _ (.inr (chSample8_len hs)) hok

/-- An accepted extension sample from an empty output buffer leaves a digest in the input
buffer. -/
theorem chSampleExt_len {st : ChallengerState} (hs : st.output = .nil)
    (hok : (chSampleExt st).ok = 1) : byteListLen (chSampleExt st).state.input = 32 := by
  obtain ⟨k0, k1, k2, he⟩ := chSampleExt_ok hok
  rw [he]
  have l0 := chSampleGlFuel_len 64 st (.inl hs) k0
  have l1 := chSampleGlFuel_len 64 _ (.inr l0) k1
  exact chSampleGlFuel_len 64 _ (.inr l1) k2

/-- An accepted extension sample, as a representation of its value: the coordinates are the
values of the raw words. -/
theorem chSampleExt_vals {st : ChallengerState} (hok : (chSampleExt st).ok = 1) :
    glLtPBytes (chSampleExt st).r0 = 1 ∧ glLtPBytes (chSampleExt st).r1 = 1 ∧
      glLtPBytes (chSampleExt st).r2 = 1 ∧
      (chSampleExt st).val = ⟨glValBytes (chSampleExt st).r0, glValBytes (chSampleExt st).r1,
        glValBytes (chSampleExt st).r2⟩ := by
  obtain ⟨k0, k1, k2, he⟩ := chSampleExt_ok hok
  rw [he]
  obtain ⟨a0, b0⟩ := chSampleGlFuel_val 64 st k0
  obtain ⟨a1, b1⟩ := chSampleGlFuel_val 64 _ k1
  obtain ⟨a2, b2⟩ := chSampleGlFuel_val 64 _ k2
  exact ⟨a0, a1, a2, by simp only [chSampleGl] at b0 b1 b2 ⊢; rw [b0, b1, b2]⟩

/-- `Goldilocks::gl_val` of the three raw words of an accepted extension sample is its value. -/
theorem ext_vals_refines {o : SampleExtOut} {m0 m1 m2 m3 : Heap F}
    {c0 c1 c2 : SourceValue F} {cs0 cs1 cs2 : List (Call F)}
    (hv : glLtPBytes o.r0 = 1 ∧ glLtPBytes o.r1 = 1 ∧ glLtPBytes o.r2 = 1 ∧
      o.val = ⟨glValBytes o.r0, glValBytes o.r1, glValBytes o.r2⟩)
    (w0 : U64Ok o.r0) (w1 : U64Ok o.r1) (w2 : U64Ok o.r2)
    (g0 : ObsFn W "Goldilocks::gl_val" [u64V o.r0] m0 c0 m1 cs0)
    (g1 : ObsFn W "Goldilocks::gl_val" [u64V o.r1] m1 c1 m2 cs1)
    (g2 : ObsFn W "Goldilocks::gl_val" [u64V o.r2] m2 c2 m3 cs2) :
    m3 = m0 ∧ RepExt m3 o.val (.tuple [c0, c1, c2]) := by
  obtain ⟨rfl, rfl⟩ := gl_val_refines w0 g0.erase
  obtain ⟨rfl, rfl⟩ := gl_val_refines w1 g1.erase
  obtain ⟨rfl, rfl⟩ := gl_val_refines w2 g2.erase
  obtain ⟨l0, l1, l2, hval⟩ := hv
  have e0 := Refine.Goldilocks.glValBytes_eq w0 l0
  have e1 := Refine.Goldilocks.glValBytes_eq w1 l1
  have e2 := Refine.Goldilocks.glValBytes_eq w2 l2
  have p0 := (CompressWrapSpec.glLtPBytes_eq_one_iff w0).mp l0
  have p1 := (CompressWrapSpec.glLtPBytes_eq_one_iff w1).mp l1
  have p2 := (CompressWrapSpec.glLtPBytes_eq_one_iff w2).mp l2
  refine ⟨rfl, ?_, ?_⟩
  · rw [hval, e0, e1, e2]; rfl
  · rw [hval, e0, e1, e2]
    exact ⟨p0, p1, p2⟩

/-! ## `Transcript::shard_fiat_shamir` -/

/-- The bytes absorbed before `α` are fewer than `2^64`. -/
def ShardInputOk (input : ByteList) (shard : Nat) (s2 : DigestBytesList) (accs : ExtGlList) :
    Prop :=
  byteListLen (byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard)) s2)
    (accsOnto accs .nil)) < 2 ^ 64

theorem len_snocCap_le (a : ByteList) (cap : DigestBytesList) :
    byteListLen (snocCap a cap) ≤ byteListLen a + 32 := by
  cases cap with
  | nil => simp [snocCap, capOnto, CompressWrapSpec.byteListLen_append, byteListLen]
  | cons d rest =>
    simp [snocCap, capOnto, CompressWrapSpec.byteListLen_append,
      CompressWrapSpec.byteListLen_digestBytesOnto, byteListLen]

theorem chSampleExt_ok01 (st : ChallengerState) :
    (chSampleExt st).ok = 0 ∨ (chSampleExt st).ok = 1 := by
  unfold chSampleExt
  dsimp only
  split_ifs <;> simp

theorem shardFs_ok {input : ByteList} {shard : Nat} {s2 q : DigestBytesList} {accs : ExtGlList}
    (hok : (shardFiatShamir input shard s2 q accs).ok = 1) :
    (chSampleExt ⟨byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard)) s2)
        (accsOnto accs .nil), .nil⟩).ok = 1 ∧
      (chSampleExt ⟨snocCap (chSampleExt ⟨byteListAppend (snocCap (snocU64 input
        (u64BytesOfU32 shard)) s2) (accsOnto accs .nil), .nil⟩).state.input q, .nil⟩).ok = 1 ∧
      shardFiatShamir input shard s2 q accs =
        { ok := 1
          alpha := (chSampleExt ⟨byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard)) s2)
            (accsOnto accs .nil), .nil⟩).val
          zeta := (chSampleExt ⟨snocCap (chSampleExt ⟨byteListAppend (snocCap (snocU64 input
            (u64BytesOfU32 shard)) s2) (accsOnto accs .nil), .nil⟩).state.input q, .nil⟩).val
          postZetaInput := (chSampleExt ⟨snocCap (chSampleExt ⟨byteListAppend (snocCap
            (snocU64 input (u64BytesOfU32 shard)) s2) (accsOnto accs .nil), .nil⟩).state.input q,
            .nil⟩).state.input } := by
  unfold shardFiatShamir at hok ⊢
  dsimp only at hok ⊢
  generalize hsa : chSampleExt ⟨byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard)) s2)
    (accsOnto accs .nil), .nil⟩ = sa at hok ⊢
  generalize hsz : chSampleExt ⟨snocCap sa.state.input q, .nil⟩ = sz at hok ⊢
  have oa : sa.ok = 0 ∨ sa.ok = 1 := by rw [← hsa]; exact chSampleExt_ok01 _
  have oz : sz.ok = 0 ∨ sz.ok = 1 := by rw [← hsz]; exact chSampleExt_ok01 _
  rcases oa with ha | ha <;> rcases oz with hz | hz <;> simp [ha, hz] at hok ⊢

/-- **`Transcript::shard_fiat_shamir(input, shard, s2, q, accs)`** is the mirror's
`shardFiatShamir` when the mirror accepts: it returns `α`, `ζ` and the transcript after `ζ`. -/
theorem shard_fiat_shamir_refines {input : ByteList} {shard : Nat} {s2 q : DigestBytesList}
    {accs : ExtGlList} {ip sp qp ap r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hi : RepBytes h input ip) (hshard : shard < 2 ^ 32) (hs2 : RepDigestList h s2 sp)
    (hq : RepDigestList h q qp) (ha : RepExtList h accs ap)
    (hlen : ShardInputOk input shard s2 accs)
    (side : (shardFiatShamir input shard s2 q accs).ok = 1)
    (ob : ObsFn W "Transcript::shard_fiat_shamir" [ip, natV shard, sp, qp, ap] h r h' cs) :
    Heap.Extends h h' ∧ ∃ av zv iv, r = .tuple [av, zv, iv] ∧
      RepExt h' (shardFiatShamir input shard s2 q accs).alpha av ∧
      RepExt h' (shardFiatShamir input shard s2 q accs).zeta zv ∧
      RepBytes h' (shardFiatShamir input shard s2 q accs).postZetaInput iv := by
  obtain ⟨ka, kz, hfs⟩ := shardFs_ok side
  rw [hfs]
  obtain ⟨i1, m2, c1, sb, m1, c2, i2, m3, c3, i3, m5, c4, ab, m4, c5, mg, m6, c6, ma, a0, a1, a2,
    iA, oA, i4, m7, c7, m8, c8, mo, z0, z1, z2, zi, oz, f0, f1, f2, m9, c9, m10, c10, m11, c11,
    g0, g1, g2, m12, c12, m13, c13, m14, c14, egb, esb, esc, hmg, eac, ecc, hma, ex1, esq, hmo,
    ex2, hr, gv0, gv1, gv2, gz0, gz1, gz2, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«Transcript::shard_fiat_shamir».obs ob
  obtain ⟨rfl, rfl⟩ := gl_to_bytes_refines egb.erase
  have hc : Canon shard := by show _ < 18446744069414584321; omega
  rw [val_natCast_canon hc, u64BytesOfNat_u32 hshard] at esb
  have hw : U64Ok (u64BytesOfU32 shard) := by simp only [U64Ok, u64BytesOfU32, StarkWire.byteOf_eq]; omega
  obtain ⟨x1, r1⟩ := snoc_b8_refines hw hi esb
  obtain ⟨x2, r2⟩ := snoc_cap_refines (repDigestList_mono x1 hs2) r1 esc
  subst hmg
  have x3 := Heap.Extends.snoc m3 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨x4, r4⟩ := accs_onto_refines accs
    (repExtList_mono ((x1.trans x2).trans x3) ha) (repBytes_nil_snoc m3) eac
  obtain ⟨x5, r5⟩ := concat_refines ((r2.mono x3).mono x4) r4 ecc
  subst hma
  have x6 := Heap.Extends.snoc m5 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  have ch1 : ChRep (m5 ++ [.construct «Lists::Node<Field>» "Nil" []])
      ⟨byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard)) s2) (accsOnto accs .nil),
        .nil⟩ i3 (.ptr (.enum «Lists::Node<Field>») m5.length) :=
    ⟨r5.mono x6, repBytes_nil_snoc m5, hlen⟩
  obtain ⟨x7, w0, w1, w2, iA', oA', he1, hcA⟩ := ch_sample_ext_refines ch1 ka ex1.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he1
  obtain ⟨x8, r8⟩ := snoc_cap_refines
    (repDigestList_mono ((((((x1.trans x2).trans x3).trans x4).trans x5).trans x6).trans x7) hq)
    hcA.1 esq
  subst hmo
  have x9 := Heap.Extends.snoc m7 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  have hl32 := chSampleExt_len rfl ka
  have ch2 : ChRep (m7 ++ [.construct «Lists::Node<Field>» "Nil" []])
      ⟨snocCap (chSampleExt ⟨byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard)) s2)
        (accsOnto accs .nil), .nil⟩).state.input q, .nil⟩ i4
        (.ptr (.enum «Lists::Node<Field>») m7.length) := by
    refine ⟨r8.mono x9, repBytes_nil_snoc m7, ?_⟩
    have := len_snocCap_le (chSampleExt ⟨byteListAppend (snocCap (snocU64 input
      (u64BytesOfU32 shard)) s2) (accsOnto accs .nil), .nil⟩).state.input q
    dsimp only
    omega
  obtain ⟨x10, v0, v1, v2, zi', oz', he2, hcZ⟩ := ch_sample_ext_refines ch2 kz ex2.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he2
  obtain ⟨rfl, hA⟩ := ext_vals_refines (chSampleExt_vals ka) w0 w1 w2 gv0 gv1 gv2
  obtain ⟨rfl, hZ⟩ := ext_vals_refines (chSampleExt_vals kz) v0 v1 v2 gz0 gz1 gz2
  subst hr hh
  have xall := (((((((((x1.trans x2).trans x3).trans x4).trans x5).trans x6).trans x7).trans
    x8).trans x9).trans x10)
  refine ⟨xall, _, _, _, rfl, ?_, hZ, hcZ.1⟩
  exact ⟨hA.1, hA.2⟩

end Refine.Transcript
