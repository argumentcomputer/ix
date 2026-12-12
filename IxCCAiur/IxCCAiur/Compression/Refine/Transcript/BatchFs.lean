import IxCCAiur.Compression.Refine.Transcript.FiatShamir
import IxCCAiur.Compression.Refine.Transcript.Header

/-! # The batch transcript against the mirror (`Refine.Transcript`)

`Transcript::batch_fiat_shamir(tlimbs, prep, headers, messages)` absorbs the closure messages,
the shard headers, their count, the fixed-trace cap, the key's transcript limbs and the seed tag
`"multi-stark/v6"`, samples `β`, absorbs its raw words, samples `γ` and absorbs its raw words.
The mirror's `batchFiatShamir` does the same on `ByteList`s.

Side conditions of `batch_fiat_shamir_refines`:
* every absorbed length is below `2^32` (`MessagesOk`, `HeaderOk`, the header count), as the
  mirror writes lengths with `u64BytesOfU32`;
* the preamble is shorter than `2^64` bytes (`BatchInputOk`), the domain of the keyed BLAKE3
  contract;
* the mirror accepts, `(batchFiatShamir …).ok = 1`. Its only rejection is the sampler's fuel:
  64 words `≥ p` in a row while sampling `β` or `γ`. The deployed sampler has no fuel, so this
  is not implied by the deployed run. -/

set_option autoImplicit false

namespace Refine.Transcript

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs.Names
open Refine.ProofDes (headersL messagesL)
open Refine.StarkVerifier (RepExt RepDigestList RepHeaders RepMessages HeaderOk MessagesOk
  repBytes_nil_snoc b8_onto_refines concat_refines count_onto_refines cap_onto_refines
  limbs_onto_refines seed_tag_onto_refines headers_onto_refines messages_onto_refines
  length_refines repDigestList_mono repHeaders_mono repMessages_mono)

theorem len_header : «Lists::length<ProofDeserialize::ShardHeader>» =
    (Instance.mk "Lists::length" [.named "ProofDeserialize::ShardHeader" []]).symbol := by
  decide +kernel

theorem toL_length_headers : ∀ hs : ShardHeaderList, shardHeaderListLen hs = (headersL hs).length
  | .nil => rfl
  | .cons _ rest => by
    simp [shardHeaderListLen, headersL, toL_length_headers rest]; omega

/-- The transcript before `β`. -/
def batchPreamble (tlimbs : U64List) (prep : DigestBytesList) (headers : ShardHeaderList)
    (messages : BatchMessageList) : ByteList :=
  v6SeedTagOnto (u64ListOnto tlimbs (capOnto prep (countOnto (shardHeaderListLen headers)
    (headersOnto headers (messagesOnto messages .nil)))))

/-- The preamble is shorter than `2^64` bytes. -/
def BatchInputOk (tlimbs : U64List) (prep : DigestBytesList) (headers : ShardHeaderList)
    (messages : BatchMessageList) : Prop :=
  byteListLen (batchPreamble tlimbs prep headers messages) < 2 ^ 64

/-- The three raw words of a sample, as bytes. -/
abbrev rawBytes (o : SampleExtOut) : ByteList :=
  u64BytesOnto o.r0 (u64BytesOnto o.r1 (u64BytesOnto o.r2 .nil))

theorem batchFs_ok {tl : U64List} {prep : DigestBytesList} {hs : ShardHeaderList}
    {ms : BatchMessageList} (hok : (batchFiatShamir tl prep hs ms).ok = 1) :
    (chSampleExt ⟨batchPreamble tl prep hs ms, .nil⟩).ok = 1 ∧
      (chSampleExt ⟨byteListAppend (chSampleExt ⟨batchPreamble tl prep hs ms, .nil⟩).state.input
        (rawBytes (chSampleExt ⟨batchPreamble tl prep hs ms, .nil⟩)), .nil⟩).ok = 1 ∧
      batchFiatShamir tl prep hs ms =
        { ok := 1
          lch := (chSampleExt ⟨batchPreamble tl prep hs ms, .nil⟩).val
          fch := (chSampleExt ⟨byteListAppend (chSampleExt ⟨batchPreamble tl prep hs ms,
            .nil⟩).state.input (rawBytes (chSampleExt ⟨batchPreamble tl prep hs ms, .nil⟩)),
            .nil⟩).val
          input := byteListAppend (chSampleExt ⟨byteListAppend (chSampleExt
            ⟨batchPreamble tl prep hs ms, .nil⟩).state.input (rawBytes (chSampleExt
            ⟨batchPreamble tl prep hs ms, .nil⟩)), .nil⟩).state.input (rawBytes (chSampleExt
            ⟨byteListAppend (chSampleExt ⟨batchPreamble tl prep hs ms, .nil⟩).state.input
            (rawBytes (chSampleExt ⟨batchPreamble tl prep hs ms, .nil⟩)), .nil⟩)) } := by
  simp only [batchPreamble, rawBytes]
  unfold batchFiatShamir at hok ⊢
  dsimp only at hok ⊢
  generalize hsa : chSampleExt ⟨v6SeedTagOnto (u64ListOnto tl (capOnto prep (countOnto
    (shardHeaderListLen hs) (headersOnto hs (messagesOnto ms .nil))))), .nil⟩ = sa at hok ⊢
  generalize hsz : chSampleExt ⟨byteListAppend sa.state.input (u64BytesOnto sa.r0
    (u64BytesOnto sa.r1 (u64BytesOnto sa.r2 .nil))), .nil⟩ = sz at hok ⊢
  have oa : sa.ok = 0 ∨ sa.ok = 1 := by rw [← hsa]; exact chSampleExt_ok01 _
  have oz : sz.ok = 0 ∨ sz.ok = 1 := by rw [← hsz]; exact chSampleExt_ok01 _
  rcases oa with ha | ha <;> rcases oz with hz | hz <;> simp [ha, hz] at hok ⊢

theorem len_rawBytes (o : SampleExtOut) : byteListLen (rawBytes o) = 24 := by
  simp [rawBytes, CompressWrapSpec.byteListLen_u64BytesOnto, byteListLen]

/-- `b8_onto` three times onto a fresh empty stream: the raw words of a sample. -/
theorem raw_onto {o : SampleExtOut} {m0 m1 m2 m3 : Heap F} {v1 v2 r : SourceValue F}
    {cs1 cs2 cs3 : List (Call F)} (w0 : U64Ok o.r0) (w1 : U64Ok o.r1) (w2 : U64Ok o.r2)
    (e2 : ObsFn W "StarkVerifier::b8_onto"
      [u64V o.r2, .ptr (.enum «Lists::Node<Field>») m0.length]
      (m0 ++ [.construct «Lists::Node<Field>» "Nil" []]) v2 m1 cs1)
    (e1 : ObsFn W "StarkVerifier::b8_onto" [u64V o.r1, v2] m1 v1 m2 cs2)
    (e0 : ObsFn W "StarkVerifier::b8_onto" [u64V o.r0, v1] m2 r m3 cs3) :
    Heap.Extends (m0 ++ [.construct «Lists::Node<Field>» "Nil" []]) m3 ∧
      RepBytes m3 (rawBytes o) r := by
  obtain ⟨x2, r2⟩ := b8_onto_refines w2 (repBytes_nil_snoc m0) e2
  obtain ⟨x1, r1⟩ := b8_onto_refines w1 r2 e1
  obtain ⟨x0, r0⟩ := b8_onto_refines w0 r1 e0
  exact ⟨x2.trans (x1.trans x0), r0⟩

/-- **`Transcript::batch_fiat_shamir(tlimbs, prep, headers, messages)`** is the mirror's
`batchFiatShamir` when the mirror accepts: it returns `β`, `γ` and the transcript every shard
forks from. -/
theorem batch_fiat_shamir_refines {tl : U64List} {prep : DigestBytesList} {hs : ShardHeaderList}
    {ms : BatchMessageList} {tv cv hv mv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (htl : RepU64List h tl tv) (hcap : RepDigestList h prep cv) (hH : RepHeaders h hs hv)
    (hM : RepMessages h ms mv) (hHok : ∀ hd ∈ headersL hs, HeaderOk hd)
    (hHn : (headersL hs).length < 2 ^ 32) (hMok : MessagesOk ms)
    (hlen : BatchInputOk tl prep hs ms) (side : (batchFiatShamir tl prep hs ms).ok = 1)
    (ob : ObsFn W "Transcript::batch_fiat_shamir" [tv, cv, hv, mv] h r h' cs) :
    Heap.Extends h h' ∧ ∃ lv fv iv, r = .tuple [lv, fv, iv] ∧
      RepExt h' (batchFiatShamir tl prep hs ms).lch lv ∧
      RepExt h' (batchFiatShamir tl prep hs ms).fch fv ∧
      RepBytes h' (batchFiatShamir tl prep hs ms).input iv := by
  obtain ⟨ksl, ksf, hfs⟩ := batchFs_ok side
  rw [hfs]
  obtain ⟨i0, m1, c1, m0, i1, m2, c2, i2, m4, c4, ln, m3, c3, i3, m5, c5, i4, m6, c6, i5, m7, c7,
    m9, c9, m8, l0, l1, l2, iL, oL, i6, m14, c14, bL0, m13, c13, bL1, m12, c12, bL2, m11, c11,
    m10, m16, c16, m15, f0, f1, f2, iF, oF, i7, m21, c21, bF0, m20, c20, bF1, m19, c19, bF2, m18,
    c18, m17, g0v, g1v, g2v, n1, d1, n2, d2, n3, d3, g3v, g4v, g5v, n4, d4, n5, d5, n6, d6,
    hm0, emo, eho, elh, eco, eca, eli, est, hm1, ex1, hm2, eb2, eb1, eb0, ec1, hm3, ex2, hm4, ef2,
    ef1, ef0, ec2, hr, gl0, gl1, gl2, gf0, gf1, gf2, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«Transcript::batch_fiat_shamir».obs ob
  subst hm0
  have y0 := Heap.Extends.snoc h (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y1, R0⟩ := messages_onto_refines (repMessages_mono y0 hM) hMok (repBytes_nil_snoc h) emo
  obtain ⟨y2, R1⟩ := headers_onto_refines hs (repHeaders_mono (y0.trans y1) hH) hHok R0 eho
  rw [len_header] at elh
  obtain ⟨rfl, rfl⟩ := length_refines (headersL hs) (repHeaders_mono ((y0.trans y1).trans y2) hH)
    elh
  obtain ⟨y3, R2⟩ := count_onto_refines hHn R1 eco
  obtain ⟨y4, R3⟩ := cap_onto_refines
    (repDigestList_mono (((y0.trans y1).trans y2).trans y3) hcap) R2 eca
  obtain ⟨y5, R4⟩ := limbs_onto_refines tl
    (repU64List_mono ((((y0.trans y1).trans y2).trans y3).trans y4) htl) R3 eli
  obtain ⟨y6, R5⟩ := seed_tag_onto_refines R4 est
  subst hm1
  have y7 := Heap.Extends.snoc m7 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  have ch1 : ChRep (m7 ++ [.construct «Lists::Node<Field>» "Nil" []])
      ⟨batchPreamble tl prep hs ms, .nil⟩ i5 (.ptr (.enum «Lists::Node<Field>») m7.length) := by
    refine ⟨?_, repBytes_nil_snoc m7, hlen⟩
    have e : batchPreamble tl prep hs ms = v6SeedTagOnto (u64ListOnto tl (capOnto prep
        (countOnto (headersL hs).length (headersOnto hs (messagesOnto ms .nil))))) := by
      rw [batchPreamble, toL_length_headers]
    rw [e]
    exact R5.mono y7
  obtain ⟨y8, w0, w1, w2, iL', oL', he1, hcL⟩ := ch_sample_ext_refines ch1 ksl ex1.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he1
  subst hm2
  obtain ⟨y9, RB⟩ := raw_onto w0 w1 w2 eb2 eb1 eb0
  have y9' := Heap.Extends.snoc m9 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y10, R6⟩ := concat_refines ((hcL.1.mono y9').mono y9) RB ec1
  subst hm3
  have y11 := Heap.Extends.snoc m14 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  have hl32 := chSampleExt_len rfl ksl
  have ch2 : ChRep (m14 ++ [.construct «Lists::Node<Field>» "Nil" []])
      ⟨byteListAppend (chSampleExt ⟨batchPreamble tl prep hs ms, .nil⟩).state.input
        (rawBytes (chSampleExt ⟨batchPreamble tl prep hs ms, .nil⟩)), .nil⟩ i6
        (.ptr (.enum «Lists::Node<Field>») m14.length) := by
    refine ⟨R6.mono y11, repBytes_nil_snoc m14, ?_⟩
    dsimp only
    rw [CompressWrapSpec.byteListLen_append, len_rawBytes, hl32]
    norm_num
  obtain ⟨y12, v0, v1, v2, iF', oF', he2, hcF⟩ := ch_sample_ext_refines ch2 ksf ex2.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he2
  subst hm4
  obtain ⟨y13, RF⟩ := raw_onto v0 v1 v2 ef2 ef1 ef0
  have y13' := Heap.Extends.snoc m16 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y14, R7⟩ := concat_refines ((hcF.1.mono y13').mono y13) RF ec2
  obtain ⟨rfl, hL⟩ := ext_vals_refines (chSampleExt_vals ksl) w0 w1 w2 gl0 gl1 gl2
  obtain ⟨rfl, hF⟩ := ext_vals_refines (chSampleExt_vals ksf) v0 v1 v2 gf0 gf1 gf2
  subst hr hh
  have xall := y0.trans (y1.trans (y2.trans (y3.trans (y4.trans (y5.trans (y6.trans (y7.trans
    (y8.trans (y9'.trans (y9.trans (y10.trans (y11.trans (y12.trans (y13'.trans
    (y13.trans y14)))))))))))))))
  refine ⟨xall, _, _, _, rfl, ?_, ?_, R7⟩
  · exact ⟨hL.1, hL.2⟩
  · exact ⟨hF.1, hF.2⟩

end Refine.Transcript
