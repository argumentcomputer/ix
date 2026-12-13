import IxCCAiur.Compression.Refine.Lenient.SampleBound
import IxCCAiur.Compression.Refine.Transcript.BatchFs
import IxCCAiur.Compression.Refine.Transcript.Pins
import IxCCAiur.Compression.Refine.Pcs.OpenRound
import IxCCAiur.Compression.Refine.Pcs.OpenRow
import IxCCAiur.Compression.Refine.StarkVerifier.BatchRepBridge

/-! # Pinned and lenient Fiat–Shamir refinements (`Refine.Transcript.PinnedFs`)

Proves:
* `roundOntoLeaf_closed`: discharges `Refine.Transcript.RoundOntoLeaf` using `Refine.Pcs.roundOnto_leaf`
  and `Refine.Pcs.extRowOnto_leaf`.
* `batch_fiat_shamir_refinesF`: `Transcript::batch_fiat_shamir` refines `batchFiatShamirF fuel`
  under `SampleBound fuel cs`, and fixes `byteListLen input = 56`.
* `pinned_fiat_shamir_refinesF`: `Transcript::pinned_fiat_shamir` refines `pinnedFiatShamirF fuel`
  under `SampleBound fuel cs`, and fixes `byteListLen input = 56`.
* `shard_fiat_shamir_refinesF`: `Transcript::shard_fiat_shamir` refines `shardFiatShamirF fuel`
  under `SampleBound fuel cs`, and fixes `byteListLen postZetaInput = 32`. -/

set_option autoImplicit false

namespace Refine.Transcript

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs.Names
open Refine.ProofDes (headersL messagesL)
open Refine.StarkVerifier (RepExt RepExtList RepDigestList RepHeaders RepMessages RepRound
  HeaderOk MessagesOk repBytes_nil_snoc b8_onto_refines snoc_b8_refines snoc_cap_refines
  accs_onto_refines concat_refines count_onto_refines cap_onto_refines limbs_onto_refines
  seed_tag_onto_refines headers_onto_refines messages_onto_refines length_refines
  val_natCast_canon u64BytesOfNat_u32 repDigestList_mono repHeaders_mono repMessages_mono
  repExtList_mono repRound_mono repRound_iff_rep)
open Refine.Goldilocks (gl_to_bytes_refines)
open Refine.Lenient (SampleBound chSampleExtF chSampleExtF_len chSampleExtF_len_of chSampleExtF_vals
  batchFiatShamirF pinnedFiatShamirF shardFiatShamirF)

/-! ## Discharging `Transcript::pins_onto` -/

theorem roundOntoLeaf_closed : RoundOntoLeaf := by
  intro round tail vr vt r h h' cs hr ht ev hb
  exact Refine.Pcs.roundOnto_leaf Refine.Pcs.extRowOnto_leaf (repRound_iff_rep.1 hr) ht ev hb

/-! ## Byte stream nil/cons inversion for `RepBytes` -/

private theorem repBytes_nil_of_load {h : Heap F} {bs : ByteList} {v : SourceValue F}
    (hb : RepBytes h bs v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<Field>» "Nil" [])) : bs = .nil := by
  obtain ⟨l, rfl, hstr⟩ := hb
  cases hstr with
  | nil _ => rfl
  | cons cell _ _ =>
    simp [loadValue, cell] at ld

private theorem repBytes_cons_of_load {h : Heap F} {bs : ByteList} {v b rest : SourceValue F}
    (hb : RepBytes h bs v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<Field>» "Cons" [b, rest])) :
    ∃ x xs, bs = .cons x xs := by
  obtain ⟨l, rfl, hstr⟩ := hb
  cases hstr with
  | nil cell =>
    simp [loadValue, cell] at ld
  | cons _ _ _ =>
    exact ⟨_, _, rfl⟩

/-! ## Lenient `Transcript::batch_fiat_shamir` -/

/-- **`Transcript::batch_fiat_shamir` refines `batchFiatShamirF fuel`** under `SampleBound fuel cs`,
returning `(β, γ, input)` with `byteListLen input = 56`. -/
theorem batch_fiat_shamir_refinesF {fuel : Nat} {tl : U64List} {prep : DigestBytesList}
    {hs : ShardHeaderList} {ms : BatchMessageList} {tv cv hv mv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (htl : RepU64List h tl tv) (hcap : RepDigestList h prep cv) (hH : RepHeaders h hs hv)
    (hM : RepMessages h ms mv) (hHok : ∀ hd ∈ headersL hs, HeaderOk hd)
    (hHn : (headersL hs).length < 2 ^ 32) (hMok : MessagesOk ms)
    (hlen : BatchInputOk tl prep hs ms) (hsamp : SampleBound fuel cs)
    (ob : ObsFn W "Transcript::batch_fiat_shamir" [tv, cv, hv, mv] h r h' cs) :
    Heap.Extends h h' ∧ (batchFiatShamirF fuel tl prep hs ms).ok = 1 ∧
      byteListLen (batchFiatShamirF fuel tl prep hs ms).input = 56 ∧
      ∃ lv fv iv, r = .tuple [lv, fv, iv] ∧
        RepExt h' (batchFiatShamirF fuel tl prep hs ms).lch lv ∧
        RepExt h' (batchFiatShamirF fuel tl prep hs ms).fch fv ∧
        RepBytes h' (batchFiatShamirF fuel tl prep hs ms).input iv := by
  obtain ⟨i0, m1, c1, m0, i1, m2, c2, i2, m4, c4, ln, m3, c3, i3, m5, c5, i4, m6, c6, i5, m7, c7,
    m9, c9, m8, l0, l1, l2, iL, oL, i6, m14, c14, bL0, m13, c13, bL1, m12, c12, bL2, m11, c11,
    m10, m16, c16, m15, f0, f1, f2, iF, oF, i7, m21, c21, bF0, m20, c20, bF1, m19, c19, bF2, m18,
    c18, m17, g0v, g1v, g2v, n1, d1, n2, d2, n3, d3, g3v, g4v, g5v, n4, d4, n5, d5, n6, d6,
    hm0, emo, eho, elh, eco, eca, eli, est, hm1, ex1, hm2, eb2, eb1, eb0, ec1, hm3, ex2, hm4, ef2,
    ef1, ef0, ec2, hr, gl0, gl1, gl2, gf0, gf1, gf2, hh, hcalls⟩ :=
    MultiStarkSource.Aggregate.Obs.«Transcript::batch_fiat_shamir».obs ob
  subst hm0
  have y0 := Heap.Extends.snoc h (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y1, R0⟩ := messages_onto_refines (repMessages_mono y0 hM) hMok (repBytes_nil_snoc h) emo
  obtain ⟨y2, R1⟩ := headers_onto_refines hs (repHeaders_mono (y0.trans y1) hH) hHok R0 eho
  rw [len_header] at elh
  obtain ⟨rfl, rfl⟩ := length_refines (headersL hs) (repHeaders_mono ((y0.trans y1).trans y2) hH) elh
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
  obtain ⟨ksl, y8, w0, w1, w2, iL', oL', he1, hcL⟩ :=
    hsamp (fun c hc => by rw [hcalls]; simp [hc]) ch1 ex1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he1
  subst hm2
  obtain ⟨y9, RB⟩ := raw_onto w0 w1 w2 eb2 eb1 eb0
  have y9' := Heap.Extends.snoc m9 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y10, R6⟩ := concat_refines ((hcL.1.mono y9').mono y9) RB ec1
  subst hm3
  have y11 := Heap.Extends.snoc m14 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  have hl32 := chSampleExtF_len rfl ksl
  have ch2 : ChRep (m14 ++ [.construct «Lists::Node<Field>» "Nil" []])
      ⟨byteListAppend (chSampleExtF fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state.input
        (rawBytes (chSampleExtF fuel ⟨batchPreamble tl prep hs ms, .nil⟩)), .nil⟩ i6
        (.ptr (.enum «Lists::Node<Field>») m14.length) := by
    refine ⟨R6.mono y11, repBytes_nil_snoc m14, ?_⟩
    dsimp only
    rw [CompressWrapSpec.byteListLen_append, len_rawBytes, hl32]
    norm_num
  obtain ⟨ksf, y12, v0, v1, v2, iF', oF', he2, hcF⟩ :=
    hsamp (fun c hc => by rw [hcalls]; simp [hc]) ch2 ex2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he2
  subst hm4
  obtain ⟨y13, RF⟩ := raw_onto v0 v1 v2 ef2 ef1 ef0
  have y13' := Heap.Extends.snoc m16 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y14, R7⟩ := concat_refines ((hcF.1.mono y13').mono y13) RF ec2
  obtain ⟨rfl, hL⟩ := ext_vals_refines (chSampleExtF_vals ksl) w0 w1 w2 gl0 gl1 gl2
  obtain ⟨rfl, hF⟩ := ext_vals_refines (chSampleExtF_vals ksf) v0 v1 v2 gf0 gf1 gf2
  subst hr hh
  have hl32' := chSampleExtF_len rfl ksf
  have hfs : batchFiatShamirF fuel tl prep hs ms =
      { ok := 1
        lch := (chSampleExtF fuel ⟨batchPreamble tl prep hs ms, .nil⟩).val
        fch := (chSampleExtF fuel ⟨byteListAppend (chSampleExtF fuel ⟨batchPreamble tl prep hs ms,
          .nil⟩).state.input (rawBytes (chSampleExtF fuel ⟨batchPreamble tl prep hs ms, .nil⟩)),
          .nil⟩).val
        input := byteListAppend (chSampleExtF fuel ⟨byteListAppend (chSampleExtF fuel
          ⟨batchPreamble tl prep hs ms, .nil⟩).state.input (rawBytes (chSampleExtF fuel
          ⟨batchPreamble tl prep hs ms, .nil⟩)), .nil⟩).state.input (rawBytes (chSampleExtF fuel
          ⟨byteListAppend (chSampleExtF fuel ⟨batchPreamble tl prep hs ms, .nil⟩).state.input
          (rawBytes (chSampleExtF fuel ⟨batchPreamble tl prep hs ms, .nil⟩)), .nil⟩)) } := by
    unfold batchFiatShamirF
    simp only [batchPreamble, rawBytes] at ksl ksf ⊢
    simp [ksl, ksf]
  rw [hfs]
  have xall := y0.trans (y1.trans (y2.trans (y3.trans (y4.trans (y5.trans (y6.trans (y7.trans
    (y8.trans (y9'.trans (y9.trans (y10.trans (y11.trans (y12.trans (y13'.trans
    (y13.trans y14)))))))))))))))
  refine ⟨xall, rfl, ?_, _, _, _, rfl, ⟨hL.1, hL.2⟩, ⟨hF.1, hF.2⟩, R7⟩
  dsimp only
  rw [CompressWrapSpec.byteListLen_append, len_rawBytes, hl32']

/-! ## Lenient `Transcript::pinned_fiat_shamir` -/

/-- The pinned values fit in the keyed BLAKE3 input buffer together with the 32-byte digest after `z₀`. -/
def PinsInputOk (pinned : OpenedRound) : Prop :=
  32 + byteListLen (roundOnto pinned .nil) < 2 ^ 64

/-- **`Transcript::pinned_fiat_shamir` refines `pinnedFiatShamirF fuel`** under `SampleBound fuel cs`,
returning `(z₀, β, γ, input)` with `byteListLen input = 56`. -/
theorem pinned_fiat_shamir_refinesF {fuel : Nat} {tl : U64List} {prep : DigestBytesList}
    {hs : ShardHeaderList} {ms : BatchMessageList} {pinned : OpenedRound}
    {tv cv hv mv pv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (htl : RepU64List h tl tv) (hcap : RepDigestList h prep cv) (hH : RepHeaders h hs hv)
    (hM : RepMessages h ms mv) (hP : RepRound h pinned pv)
    (hHok : ∀ hd ∈ headersL hs, HeaderOk hd) (hHn : (headersL hs).length < 2 ^ 32)
    (hMok : MessagesOk ms) (hlen : BatchInputOk tl prep hs ms) (hplen : PinsInputOk pinned)
    (hb : FieldArgsBounded cs callBound) (hsamp : SampleBound fuel cs)
    (ob : ObsFn W "Transcript::pinned_fiat_shamir" [tv, cv, hv, mv, pv] h r h' cs) :
    Heap.Extends h h' ∧ (pinnedFiatShamirF fuel tl prep hs ms pinned).ok = 1 ∧
      byteListLen (pinnedFiatShamirF fuel tl prep hs ms pinned).input = 56 ∧
      ∃ zv lv fv iv, r = .tuple [zv, lv, fv, iv] ∧
        RepExt h' (pinnedFiatShamirF fuel tl prep hs ms pinned).z0 zv ∧
        RepExt h' (pinnedFiatShamirF fuel tl prep hs ms pinned).lch lv ∧
        RepExt h' (pinnedFiatShamirF fuel tl prep hs ms pinned).fch fv ∧
        RepBytes h' (pinnedFiatShamirF fuel tl prep hs ms pinned).input iv := by
  obtain ⟨i0, m1, c1, m0, i1, m2, c2, i2, m4, c4, ln, m3, c3, i3, m5, c5, i4, m6, c6, i5, m7, c7,
    m9, c9, m8, z0v, z1v, z2v, iZ, oZ, vpins, m10, c10, m10n, m11, c11, iSt, oSt, m12, c12,
    l0, l1, l2, iL, oL, i6, m17, c17, bL0, m16, c16, bL1, m15, c15, bL2, m14, c14, m13, m19, c19,
    m18, f0, f1, f2, iF, oF, i7, m24, c24, bF0, m23, c23, bF1, m22, c22, bF2, m21, c21, m20,
    gz0v, gz1v, gz2v, nz1, dz1, nz2, dz2, nz3, dz3, gl0v, gl1v, gl2v, nl1, dl1, nl2, dl2, nl3, dl3,
    gf0v, gf1v, gf2v, nf1, df1, nf2, df2, nf3, df3,
    hm0, emo, eho, elh, eco, eca, eli, est, hm8, exZ, hm10n, epins, seg, exL, hm13, eb2, eb1, eb0,
    ec1, hm18, exF, hm20, ef2, ef1, ef0, ec2, hr, gz0, gz1, gz2, gl0, gl1, gl2, gf0, gf1, gf2, hh,
    hcalls⟩ := MultiStarkSource.Aggregate.Obs.«Transcript::pinned_fiat_shamir».obs ob
  subst hm0
  have y0 := Heap.Extends.snoc h (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y1, R0⟩ := messages_onto_refines (repMessages_mono y0 hM) hMok (repBytes_nil_snoc h) emo
  obtain ⟨y2, R1⟩ := headers_onto_refines hs (repHeaders_mono (y0.trans y1) hH) hHok R0 eho
  rw [len_header] at elh
  obtain ⟨rfl, rfl⟩ := length_refines (headersL hs) (repHeaders_mono ((y0.trans y1).trans y2) hH) elh
  obtain ⟨y3, R2⟩ := count_onto_refines hHn R1 eco
  obtain ⟨y4, R3⟩ := cap_onto_refines
    (repDigestList_mono (((y0.trans y1).trans y2).trans y3) hcap) R2 eca
  obtain ⟨y5, R4⟩ := limbs_onto_refines tl
    (repU64List_mono ((((y0.trans y1).trans y2).trans y3).trans y4) htl) R3 eli
  obtain ⟨y6, R5⟩ := seed_tag_onto_refines R4 est
  subst hm8
  have y7 := Heap.Extends.snoc m7 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  have chZ : ChRep (m7 ++ [.construct «Lists::Node<Field>» "Nil" []])
      ⟨batchPreamble tl prep hs ms, .nil⟩ i5 (.ptr (.enum «Lists::Node<Field>») m7.length) := by
    refine ⟨?_, repBytes_nil_snoc m7, hlen⟩
    have e : batchPreamble tl prep hs ms = v6SeedTagOnto (u64ListOnto tl (capOnto prep
        (countOnto (headersL hs).length (headersOnto hs (messagesOnto ms .nil))))) := by
      rw [batchPreamble, toL_length_headers]
    rw [e]
    exact R5.mono y7
  obtain ⟨ksz, y8, uz0, uz1, uz2, iZ', oZ', heZ, hcZ⟩ :=
    hsamp (fun c hc => by rw [hcalls]; simp [hc]) chZ exZ
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heZ
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heZ
  have xTo9 : Heap.Extends h m9 :=
    y0.trans (y1.trans (y2.trans (y3.trans (y4.trans (y5.trans (y6.trans (y7.trans y8)))))))
  subst hm10n
  have y9n := Heap.Extends.snoc m9 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y10, Rpins⟩ := pins_onto_refines roundOntoLeaf_closed
    (repRound_mono (xTo9.trans y9n) hP) (repBytes_nil_snoc m9) epins
    (hb.mono fun c hc => by rw [hcalls]; simp [hc])
  have hlZ32 := chSampleExtF_len rfl ksz
  set sz := chSampleExtF fuel ⟨batchPreamble tl prep hs ms, .nil⟩
  set st : ChallengerState := match roundOnto pinned .nil with
    | .nil => sz.state
    | .cons _ _ => { input := byteListAppend sz.state.input (roundOnto pinned .nil), output := .nil }
  have hst : Heap.Extends m10 m11 ∧ ChRep m11 st iSt oSt ∧
      (st.output = .nil ∨ byteListLen st.input = 32) := by
    cases seg with
    | Nil ld hres hm11 _ =>
      have hnil := repBytes_nil_of_load Rpins ld
      subst hm11
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have hstEq : st = sz.state := by simp [st, hnil]
      rw [hstEq]
      refine ⟨Heap.Extends.refl _, ?_, .inr hlZ32⟩
      exact ⟨(hcZ.1.mono y9n).mono y10, (hcZ.2.1.mono y9n).mono y10, hcZ.2.2⟩
    | Cons _ _ vf mcat cscat _ ld hres ecat hm11' hm11 _ =>
      obtain ⟨bx, bxs, hcons⟩ := repBytes_cons_of_load Rpins ld
      subst hm11 hm11'
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      obtain ⟨ycat, Rcat⟩ := concat_refines ((hcZ.1.mono y9n).mono y10) Rpins ecat
      have ycatn := Heap.Extends.snoc mcat (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
      have hstEq : st = ⟨byteListAppend sz.state.input (roundOnto pinned .nil), .nil⟩ := by
        simp [st, hcons]
      rw [hstEq]
      refine ⟨ycat.trans ycatn, ⟨Rcat.mono ycatn, repBytes_nil_snoc mcat, ?_⟩, .inl rfl⟩
      dsimp only
      rw [CompressWrapSpec.byteListLen_append, hlZ32]
      exact hplen
  obtain ⟨y11, chL, hstOut⟩ := hst
  obtain ⟨ksl, y12, w0, w1, w2, iL', oL', heL, hcL⟩ :=
    hsamp (fun c hc => by rw [hcalls]; simp [hc]) chL exL
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heL
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heL
  subst hm13
  obtain ⟨y13, RB⟩ := raw_onto w0 w1 w2 eb2 eb1 eb0
  have y13' := Heap.Extends.snoc m12 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y14, R6⟩ := concat_refines ((hcL.1.mono y13').mono y13) RB ec1
  subst hm18
  have y15 := Heap.Extends.snoc m17 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  have hlL32 : byteListLen (chSampleExtF fuel st).state.input = 32 :=
    chSampleExtF_len_of hstOut ksl
  have chF : ChRep (m17 ++ [.construct «Lists::Node<Field>» "Nil" []])
      ⟨byteListAppend (chSampleExtF fuel st).state.input (rawBytes (chSampleExtF fuel st)), .nil⟩
      i6 (.ptr (.enum «Lists::Node<Field>») m17.length) := by
    refine ⟨R6.mono y15, repBytes_nil_snoc m17, ?_⟩
    dsimp only
    rw [CompressWrapSpec.byteListLen_append, len_rawBytes, hlL32]
    norm_num
  obtain ⟨ksf, y16, v0, v1, v2, iF', oF', heF, hcF⟩ :=
    hsamp (fun c hc => by rw [hcalls]; simp [hc]) chF exF
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heF
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heF
  subst hm20
  obtain ⟨y17, RF⟩ := raw_onto v0 v1 v2 ef2 ef1 ef0
  have y17' := Heap.Extends.snoc m19 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  obtain ⟨y18, R7⟩ := concat_refines ((hcF.1.mono y17').mono y17) RF ec2
  obtain ⟨rfl, hZ⟩ := ext_vals_refines (chSampleExtF_vals ksz) uz0 uz1 uz2 gz0 gz1 gz2
  obtain ⟨rfl, hL⟩ := ext_vals_refines (chSampleExtF_vals ksl) w0 w1 w2 gl0 gl1 gl2
  obtain ⟨rfl, hF⟩ := ext_vals_refines (chSampleExtF_vals ksf) v0 v1 v2 gf0 gf1 gf2
  subst hr hh
  have hlF32 := chSampleExtF_len rfl ksf
  have hfs : pinnedFiatShamirF fuel tl prep hs ms pinned =
      { ok := 1
        z0 := sz.val
        lch := (chSampleExtF fuel st).val
        fch := (chSampleExtF fuel ⟨byteListAppend (chSampleExtF fuel st).state.input
          (rawBytes (chSampleExtF fuel st)), .nil⟩).val
        input := byteListAppend (chSampleExtF fuel ⟨byteListAppend (chSampleExtF fuel st).state.input
          (rawBytes (chSampleExtF fuel st)), .nil⟩).state.input
          (rawBytes (chSampleExtF fuel ⟨byteListAppend (chSampleExtF fuel st).state.input
            (rawBytes (chSampleExtF fuel st)), .nil⟩)) } := by
    unfold pinnedFiatShamirF
    simp only [batchPreamble, rawBytes, sz, st] at ksz ksl ksf ⊢
    cases hp : roundOnto pinned .nil <;> simp only [hp] at ksl ksf ⊢ <;> simp [ksz, ksl, ksf]
  rw [hfs]
  have xall := xTo9.trans (y9n.trans (y10.trans (y11.trans (y12.trans (y13'.trans
    (y13.trans (y14.trans (y15.trans (y16.trans (y17'.trans (y17.trans y18)))))))))))
  refine ⟨xall, rfl, ?_, _, _, _, _, rfl, ⟨hZ.1, hZ.2⟩, ⟨hL.1, hL.2⟩, ⟨hF.1, hF.2⟩, R7⟩
  dsimp only
  rw [CompressWrapSpec.byteListLen_append, len_rawBytes, hlF32]

/-! ## Lenient `Transcript::shard_fiat_shamir` -/

/-- **`Transcript::shard_fiat_shamir` refines `shardFiatShamirF fuel`** under `SampleBound fuel cs`,
returning `(α, ζ, postZetaInput)` with `byteListLen postZetaInput = 32`. -/
theorem shard_fiat_shamir_refinesF {fuel : Nat} {input : ByteList} {shard : Nat}
    {s2 q : DigestBytesList} {accs : ExtGlList} {ip sp qp ap r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hi : RepBytes h input ip) (hshard : shard < 2 ^ 32) (hs2 : RepDigestList h s2 sp)
    (hq : RepDigestList h q qp) (ha : Refine.StarkVerifier.RepExtList h accs ap)
    (hlen : ShardInputOk input shard s2 accs) (hsamp : SampleBound fuel cs)
    (ob : ObsFn W "Transcript::shard_fiat_shamir" [ip, natV shard, sp, qp, ap] h r h' cs) :
    Heap.Extends h h' ∧ (shardFiatShamirF fuel input shard s2 q accs).ok = 1 ∧
      byteListLen (shardFiatShamirF fuel input shard s2 q accs).postZetaInput = 32 ∧
      ∃ av zv iv, r = .tuple [av, zv, iv] ∧
        RepExt h' (shardFiatShamirF fuel input shard s2 q accs).alpha av ∧
        RepExt h' (shardFiatShamirF fuel input shard s2 q accs).zeta zv ∧
        RepBytes h' (shardFiatShamirF fuel input shard s2 q accs).postZetaInput iv := by
  obtain ⟨i1, m2, c1, sb, m1, c2, i2, m3, c3, i3, m5, c4, ab, m4, c5, mg, m6, c6, ma, a0, a1, a2,
    iA, oA, i4, m7, c7, m8, c8, mo, z0, z1, z2, zi, oz, f0, f1, f2, m9, c9, m10, c10, m11, c11,
    g0, g1, g2, m12, c12, m13, c13, m14, c14, egb, esb, esc, hmg, eac, ecc, hma, ex1, esq, hmo,
    ex2, hr, gv0, gv1, gv2, gz0, gz1, gz2, hh, hcalls⟩ :=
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
    (Refine.StarkVerifier.repExtList_mono ((x1.trans x2).trans x3) ha) (repBytes_nil_snoc m3) eac
  obtain ⟨x5, r5⟩ := concat_refines ((r2.mono x3).mono x4) r4 ecc
  subst hma
  have x6 := Heap.Extends.snoc m5 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  have ch1 : ChRep (m5 ++ [.construct «Lists::Node<Field>» "Nil" []])
      ⟨byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard)) s2) (accsOnto accs .nil),
        .nil⟩ i3 (.ptr (.enum «Lists::Node<Field>») m5.length) :=
    ⟨r5.mono x6, repBytes_nil_snoc m5, hlen⟩
  obtain ⟨ka, x7, w0, w1, w2, iA', oA', he1, hcA⟩ :=
    hsamp (fun c hc => by rw [hcalls]; simp [hc]) ch1 ex1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he1
  obtain ⟨x8, r8⟩ := snoc_cap_refines
    (repDigestList_mono ((((((x1.trans x2).trans x3).trans x4).trans x5).trans x6).trans x7) hq)
    hcA.1 esq
  subst hmo
  have x9 := Heap.Extends.snoc m7 (.construct «Lists::Node<Field>» "Nil" [] : SourceValue F)
  have hl32 := chSampleExtF_len rfl ka
  have ch2 : ChRep (m7 ++ [.construct «Lists::Node<Field>» "Nil" []])
      ⟨snocCap (chSampleExtF fuel ⟨byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard)) s2)
        (accsOnto accs .nil), .nil⟩).state.input q, .nil⟩ i4
        (.ptr (.enum «Lists::Node<Field>») m7.length) := by
    refine ⟨r8.mono x9, repBytes_nil_snoc m7, ?_⟩
    have := len_snocCap_le (chSampleExtF fuel ⟨byteListAppend (snocCap (snocU64 input
      (u64BytesOfU32 shard)) s2) (accsOnto accs .nil), .nil⟩).state.input q
    dsimp only
    omega
  obtain ⟨kz, x10, v0, v1, v2, zi', oz', he2, hcZ⟩ :=
    hsamp (fun c hc => by rw [hcalls]; simp [hc]) ch2 ex2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he2
  obtain ⟨rfl, hA⟩ := ext_vals_refines (chSampleExtF_vals ka) w0 w1 w2 gv0 gv1 gv2
  obtain ⟨rfl, hZ⟩ := ext_vals_refines (chSampleExtF_vals kz) v0 v1 v2 gz0 gz1 gz2
  subst hr hh
  have hlZ32 := chSampleExtF_len rfl kz
  have hfs : shardFiatShamirF fuel input shard s2 q accs =
      { ok := 1
        alpha := (chSampleExtF fuel ⟨byteListAppend (snocCap (snocU64 input (u64BytesOfU32 shard))
          s2) (accsOnto accs .nil), .nil⟩).val
        zeta := (chSampleExtF fuel ⟨snocCap (chSampleExtF fuel ⟨byteListAppend (snocCap (snocU64
          input (u64BytesOfU32 shard)) s2) (accsOnto accs .nil), .nil⟩).state.input q, .nil⟩).val
        postZetaInput := (chSampleExtF fuel ⟨snocCap (chSampleExtF fuel ⟨byteListAppend (snocCap
          (snocU64 input (u64BytesOfU32 shard)) s2) (accsOnto accs .nil), .nil⟩).state.input q,
          .nil⟩).state.input } := by
    unfold shardFiatShamirF
    simp [ka, kz]
  rw [hfs]
  have xall := (((((((((x1.trans x2).trans x3).trans x4).trans x5).trans x6).trans x7).trans
    x8).trans x9).trans x10)
  exact ⟨xall, rfl, hlZ32, _, _, _, rfl, ⟨hA.1, hA.2⟩, hZ, hcZ.1⟩

/-- info: 'Refine.Transcript.pinned_fiat_shamir_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinned_fiat_shamir_refinesF

/-- info: 'Refine.Transcript.batch_fiat_shamir_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batch_fiat_shamir_refinesF

/-- info: 'Refine.Transcript.shard_fiat_shamir_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shard_fiat_shamir_refinesF

end Refine.Transcript
