import IxCCAiur.Compression.Refine.Core
import IxCCAiur.Compression.CompressWrapCoreSpec
import Ix.Cert.MultiStarkSource.SampleField

/-! # The transcript's samplers against the mirror (`Refine.Transcript`)

The deployed challenger is a pair of byte streams `(input, output)`: `input` the bytes absorbed
since the last hash, `output` the bytes of the last digest not yet sampled, the next one first.
The mirror's `CompressWrapPure.ChallengerState` holds the same two byte lists, so a challenger
state is represented by two `RepBytes` streams (`ChRep`). The input buffer is kept below `2^64`
bytes, the domain of the keyed BLAKE3 contract (`Keyed.hash_obs`, BLAKE3's 64-bit chunk counter).

* `ch_sample8_refines`: `Transcript::ch_sample8` is `chSample8`. With bytes left in `output` both
  take its first eight; with `output` empty both hash `input` under the `v6` transcript-batch key,
  reverse the 32 digest bytes and take the first eight, and the digest becomes `input`. The hash
  is joined through CertiFRI's `blake3Transcript .v6Batch` on both sides
  (`Sample.transcript_hash_bytes`, `CompressWrapSpec.v6TranscriptBatchHash_eq_pure`).
* `ch_sample_field_refines`: `Transcript::ch_sample_field` is `chSampleGl` whenever the mirror
  accepts. The deployed sampler rejects words `≥ p` without bound; the mirror gives up after 64
  rejected words in a row (`ok = 0`). The lemma is proved for every fuel at which the mirror
  accepts (`ch_sample_field_fuel`); its side condition `(chSampleGl st).ok = 1` is exactly
  "fewer than 64 consecutive rejected words", a property of the mirror state alone.
* `ch_sample_ext_refines`: `Transcript::ch_sample_ext` is `chSampleExt`, under
  `(chSampleExt st).ok = 1`. -/

set_option autoImplicit false

namespace Refine.Transcript

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open IxVM.Refinement.Ingress (bv stream_nil_snoc)
open MultiStarkSource.Aggregate.Sample (stream_mono stream_nil_inv stream_take8 node_eq
  flatten_onto_spec rev_onto_obs transcript_hash_bytes)
open WireBridge (ofBytes byteListLen_ofBytes)

/-! ## Byte lists -/

theorem validBytes_ofBytes : ∀ l : List UInt8, CompressWrapSpec.ValidBytes (ofBytes l)
  | [] => trivial
  | b :: l => ⟨b.toNat_lt, validBytes_ofBytes l⟩

theorem toUInt8List_ofBytes : ∀ l : List UInt8,
    CompressWrapSpec.byteListToUInt8List (ofBytes l) = l
  | [] => rfl
  | b :: l => by
    simp [ofBytes, CompressWrapSpec.byteListToUInt8List, toUInt8List_ofBytes l]

theorem ofBytes_toUInt8List : ∀ xs : ByteList, CompressWrapSpec.ValidBytes xs →
    ofBytes (CompressWrapSpec.byteListToUInt8List xs) = xs
  | .nil, _ => rfl
  | .cons b rest, ⟨hb, hr⟩ => by
    simp only [CompressWrapSpec.byteListToUInt8List, ofBytes, ofBytes_toUInt8List rest hr,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb]

theorem ofBytes_append : ∀ a b : List UInt8,
    byteListAppend (ofBytes a) (ofBytes b) = ofBytes (a ++ b)
  | [], b => by simp [ofBytes, byteListAppend]
  | x :: a, b => by
    simp only [ofBytes, List.cons_append]
    rw [byteListAppend, ofBytes_append a b]

theorem revOnto_ofBytes : ∀ a b : List UInt8,
    byteListRevOnto (ofBytes a) (ofBytes b) = ofBytes (a.reverse ++ b)
  | [], b => by simp [ofBytes, byteListRevOnto]
  | x :: a, b => by
    simp only [ofBytes, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [byteListRevOnto]
    exact revOnto_ofBytes a (x :: b)

theorem readU8_ofBytes (x : UInt8) (rest : List UInt8) :
    readU8 (ofBytes (x :: rest)) = { ok := 1, val := x.toNat, rest := ofBytes rest } := by
  simp [readU8, ofBytes, x.toNat_lt]

/-- The mirror's `pop8Bytes` takes the first eight bytes of a list. -/
theorem pop8_ofBytes (x0 x1 x2 x3 x4 x5 x6 x7 : UInt8) (rest : List UInt8) :
    pop8Bytes (ofBytes (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest)) =
      { word := u64OfBytes x0 x1 x2 x3 x4 x5 x6 x7
        state := { input := .nil, output := ofBytes rest } } := by
  simp only [pop8Bytes, readU8_ofBytes, u64OfBytes]

theorem list_eight {l : List UInt8} (h : 8 ≤ l.length) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 rest,
      l = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ |
    ⟨x7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rest, rfl⟩

/-- The mirror's transcript digest of a byte string, laid out as bytes, is CertiFRI's `v6` batch
transcript hash. -/
theorem transcriptHash_ofBytes (l : List UInt8) (hl : l.length < 2 ^ 64) :
    digest32Onto (v6TranscriptBatchHash (ofBytes l)) .nil =
      ofBytes (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch ⟨l.toArray⟩).data.toList := by
  have hlen : byteListLen (ofBytes l) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes]; omega
  have e := (CompressWrapSpec.v6TranscriptBatchHash_eq_p3 (validBytes_ofBytes l) hlen).2
  simp only [CompressWrapSpec.byteListToByteArray, toUInt8List_ofBytes] at e
  rw [← e]
  exact (ofBytes_toUInt8List _
    (CompressWrapSpec.validBytes_digest32Onto _ (tail := .nil) trivial)).symm

/-! ## The challenger state -/

/-- **A challenger state**: streams holding its input and output buffers; the input buffer is
shorter than `2^64` bytes. -/
def ChRep (h : Heap F) (st : ChallengerState) (ip op : SourceValue F) : Prop :=
  RepBytes h st.input ip ∧ RepBytes h st.output op ∧ byteListLen st.input < 2 ^ 64

theorem ChRep.mono {h₁ h₂ : Heap F} {st : ChallengerState} {ip op : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : ChRep h₁ st ip op) : ChRep h₂ st ip op :=
  ⟨r.1.mono ext, r.2.1.mono ext, r.2.2⟩

/-- A sampled word with the state after it: the result `(bytes, input, output)` of
`ch_sample8` and `ch_sample_field`. -/
def RepWordState (h : Heap F) (w : U64Bytes) (st : ChallengerState) (r : SourceValue F) :
    Prop :=
  U64Ok w ∧ ∃ i' o' : SourceValue F, r = .tuple [u64V w, i', o'] ∧ ChRep h st i' o'

theorem RepWordState.mono {h₁ h₂ : Heap F} {w : U64Bytes} {st : ChallengerState}
    {r : SourceValue F} (ext : Heap.Extends h₁ h₂) (rp : RepWordState h₁ w st r) :
    RepWordState h₂ w st r := by
  obtain ⟨hw, i', o', rfl, hc⟩ := rp
  exact ⟨hw, i', o', rfl, hc.mono ext⟩

theorem u64V_ofBytes_bv (x0 x1 x2 x3 x4 x5 x6 x7 : UInt8) :
    u64V (u64OfBytes x0 x1 x2 x3 x4 x5 x6 x7) =
      .tuple [bv x0, bv x1, bv x2, bv x3, bv x4, bv x5, bv x6, bv x7] := rfl

/-! ## `Transcript::ch_sample8` -/

/-- **`Transcript::ch_sample8(input, output)`** is the mirror's `chSample8`: it returns the word
`chSample8` samples and streams holding the state after it. -/
theorem ch_sample8_refines {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    (hs : ChRep h st ip op) (ev : EvalFn W "Transcript::ch_sample8" [ip, op] h r h') :
    Heap.Extends h h' ∧ RepWordState h' (chSample8 st).word (chSample8 st).state r := by
  obtain ⟨⟨li, hli, hi⟩, ⟨lo, hlo, ho⟩, hn⟩ := hs
  rcases st with ⟨inp, out⟩
  simp only at hli hlo hn
  subst hli hlo
  rw [byteListLen_ofBytes] at hn
  obtain ⟨_, ob⟩ := ev.observe
  rcases MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample8».obs ob with
    ⟨kv, m0, cs0, hv, m1, cs1, m2, fv, m3, cs2, m4, rv, m5, cs3, m6, b0, r1, b1, r2, b2, r3, b3,
      r4, b4, r5, b5, r6, b6, r7, b7, r8, lo', evk, hm2, evh, hm4, evf, hm6, evr, l0, l1, l2, l3,
      l4, l5, l6, l7, hr, hh, -⟩ |
    ⟨b0, r1, b1, r2, b2, r3, b3, r4, b4, r5, b5, r6, b6, r7, b7, r8, l0, l1, l2, l3, l4, l5, l6,
      l7, hr, hh, -⟩
  · -- the output buffer is empty: hash the input buffer
    simp only [node_eq] at lo' l0 l1 l2 l3 l4 l5 l6 l7 hm4 hm6 evf evr
    obtain rfl := stream_nil_inv ho lo'
    obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Keyed.transcript_batch_cv_spec evk
    subst hm2
    obtain ⟨-, rfl⟩ := MultiStarkSource.Aggregate.Keyed.hash_obs
      (Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.Blake3Domain.transcriptBatch.keyWords)
      (IxVM.Refinement.Ingress.loadValue_snoc _ _) (stream_mono (Heap.Extends.snoc _ _) hi) evh
    subst hm4
    obtain ⟨-, hfwd⟩ := flatten_onto_spec (stream_nil_snoc _) evf
    rw [List.append_nil] at hfwd
    subst hm6
    have ext5 := evr.heap_extends
    obtain ⟨-, hrev⟩ := rev_onto_obs _ (stream_mono (Heap.Extends.snoc _ _) hfwd)
      (stream_nil_snoc _) evr
    rw [List.append_nil] at hrev
    have hdig := transcript_hash_bytes li hn
    have hmir : digest32Onto (v6TranscriptBatchHash (ofBytes li)) .nil =
        ofBytes (_root_.Blake3.Pure.cvBytes (MultiStarkSource.Keyed.hashModelK
          (Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.Blake3Domain.transcriptBatch.keyWords)
          li)).toList := by
      rw [transcriptHash_ofBytes li hn, hdig]
      rfl
    have hDl : (_root_.Blake3.Pure.cvBytes (MultiStarkSource.Keyed.hashModelK
        (Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.Blake3Domain.transcriptBatch.keyWords)
        li)).toList.length = 32 := by simp
    generalize (_root_.Blake3.Pure.cvBytes (MultiStarkSource.Keyed.hashModelK
        (Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.Blake3Domain.transcriptBatch.keyWords)
        li)).toList = D at hfwd hrev hmir hDl
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rest, hrv⟩ :=
      list_eight (l := D.reverse) (by simp [hDl])
    obtain ⟨-, hbytes, htail⟩ := stream_take8 hrev l0 l1 l2 l3 l4 l5 l6 l7
    rw [hrv] at hbytes htail
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hbytes
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hbytes
    simp only [List.drop_succ_cons, List.drop_zero] at htail
    have ext := ob.heap_extends
    subst hr hh
    refine ⟨ext, ?_⟩
    have hc : chSample8 { input := ofBytes li, output := ofBytes [] } =
        { word := u64OfBytes x0 x1 x2 x3 x4 x5 x6 x7
          state := { input := ofBytes D, output := ofBytes rest } } := by
      show chSample8 { input := ofBytes li, output := .nil } = _
      simp only [chSample8]
      rw [hmir, show (ByteList.nil) = ofBytes [] from rfl, revOnto_ofBytes, List.append_nil,
        hrv, pop8_ofBytes]
    rw [hc]
    refine ⟨u64Ok_ofBytes _ _ _ _ _ _ _ _, fv, r8, rfl, ⟨D, rfl, ?_⟩, ⟨rest, rfl, htail⟩, ?_⟩
    · exact stream_mono ((Heap.Extends.snoc _ _).trans ext5) hfwd
    · simp only [byteListLen_ofBytes, hDl]; decide
  · -- bytes are left in the output buffer
    simp only [node_eq] at l0 l1 l2 l3 l4 l5 l6 l7
    obtain ⟨h8, hbytes, htail⟩ := stream_take8 ho l0 l1 l2 l3 l4 l5 l6 l7
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rest, rfl⟩ := list_eight h8
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hbytes
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hbytes
    simp only [List.drop_succ_cons, List.drop_zero] at htail
    subst hr hh
    refine ⟨Heap.Extends.refl _, ?_⟩
    have hc : chSample8 ⟨ofBytes li,
          ofBytes (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest)⟩ =
        { word := u64OfBytes x0 x1 x2 x3 x4 x5 x6 x7
          state := { input := ofBytes li, output := ofBytes rest } } := by
      show chSample8 { input := ofBytes li, output := .cons x0.toNat _ } = _
      simp only [chSample8]
      rw [show ByteList.cons x0.toNat _ =
        ofBytes (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest) from rfl, pop8_ofBytes]
    rw [hc]
    refine ⟨u64Ok_ofBytes _ _ _ _ _ _ _ _, ip, r8, rfl, ⟨li, rfl, hi⟩, ⟨rest, rfl, htail⟩, ?_⟩
    simpa [byteListLen_ofBytes] using hn

/-! ## `Goldilocks::gl_lt_p` on a mirror word -/

/-- A mirror word of eight bytes is the deployed value of the `UInt64` of its little-endian
value. -/
theorem u64V_eq_u64v {x : U64Bytes} (hx : U64Ok x) :
    ∃ w : UInt64, u64V x = IxVM.Refinement.Ingress.u64v w ∧
      w.toNat = CompressWrapSpec.u64BytesToNat x := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  let l : List UInt8 := [UInt8.ofNat x.b0, UInt8.ofNat x.b1, UInt8.ofNat x.b2, UInt8.ofNat x.b3,
    UInt8.ofNat x.b4, UInt8.ofNat x.b5, UInt8.ofNat x.b6, UInt8.ofNat x.b7]
  have hl : MultiStarkSource.Sample.leNat l = CompressWrapSpec.u64BytesToNat x := by
    simp only [l, MultiStarkSource.Sample.leNat, UInt8.toNat_ofNat', CompressWrapSpec.u64BytesToNat,
      Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5, Nat.mod_eq_of_lt h6, Nat.mod_eq_of_lt h7]
    omega
  have hlt : CompressWrapSpec.u64BytesToNat x < 2 ^ 64 := by
    simp only [CompressWrapSpec.u64BytesToNat]; omega
  refine ⟨UInt64.ofNat (CompressWrapSpec.u64BytesToNat x), ?_, ?_⟩
  · rw [MultiStarkSource.Sample.u64v_of_leNat (l := l) rfl
      (by rw [hl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt])]
    simp only [l, List.map_cons, List.map_nil, u64V, natV, bv, UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5, Nat.mod_eq_of_lt h6, Nat.mod_eq_of_lt h7]
  · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]

/-- **`Goldilocks::gl_lt_p(x)`** on a mirror word returns `1` exactly when the mirror's
`glLtPBytes` does, and leaves the heap. -/
theorem gl_lt_p_bytes {x : U64Bytes} (hx : U64Ok x) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_lt_p" [u64V x] h r h') :
    h' = h ∧ (r = .field 1 ↔ glLtPBytes x = 1) := by
  obtain ⟨w, hv, hw⟩ := u64V_eq_u64v hx
  rw [hv] at ev
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Rows.gl_lt_p_spec ev
  refine ⟨rfl, ?_⟩
  rw [CompressWrapSpec.glLtPBytes_eq_one_iff hx, ← hw, CompressWrapSpec.glPrime_eq_p3Order,
    ← MultiStarkSource.Aggregate.Rows.leBytes8Nat_u64b,
    ← Ix.Cert.MultiStarkRefinement.glLtPModel_eq_one_iff]
  exact ⟨fun e => Value.field.inj e, fun e => by rw [e]⟩

/-! ## `Transcript::ch_sample_field` -/

theorem chSampleGlFuel_ok01 : ∀ (fuel : Nat) (st : ChallengerState),
    (chSampleGlFuel fuel st).ok = 0 ∨ (chSampleGlFuel fuel st).ok = 1
  | 0, _ => Or.inl rfl
  | fuel + 1, st => by
    unfold chSampleGlFuel
    dsimp only
    split
    · exact Or.inr rfl
    · exact chSampleGlFuel_ok01 fuel _

/-- `Transcript::ch_sample_field` is the mirror's rejection sampler at every fuel at which the
mirror accepts. -/
theorem ch_sample_field_fuel : ∀ (fuel : Nat) {st : ChallengerState} {ip op r : SourceValue F}
    {h h' : Heap F}, ChRep h st ip op → (chSampleGlFuel fuel st).ok = 1 →
    EvalFn W "Transcript::ch_sample_field" [ip, op] h r h' →
    Heap.Extends h h' ∧
      RepWordState h' (chSampleGlFuel fuel st).raw (chSampleGlFuel fuel st).state r
  | 0, _, _, _, _, _, _, _, hok, _ => by simp [chSampleGlFuel] at hok
  | fuel + 1, st, ip, op, r, h, h', hs, hok, ev => by
    obtain ⟨_, ob⟩ := ev.observe
    rcases MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_field».obs ob with
      ⟨m, cs1, raw, i1, o1, m', cs2, ev8, evp, hr, hh, -⟩ |
      ⟨m, cs1, raw, i1, o1, v, m', cs2, cs3, ev8, evp, hv, evr, -⟩
    · obtain ⟨ext, hw, i', o', he, hc⟩ := ch_sample8_refines hs ev8.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨rfl, hacc⟩ := gl_lt_p_bytes hw evp.erase
      have hlt := hacc.mp rfl
      have hc' : chSampleGlFuel (fuel + 1) st =
          { ok := 1, raw := (chSample8 st).word, val := glValBytes (chSample8 st).word,
            state := (chSample8 st).state } := by
        simp only [chSampleGlFuel, hlt, beq_self_eq_true, ↓reduceIte]
      subst hr hh
      rw [hc']
      exact ⟨ext, hw, i1, o1, rfl, hc⟩
    · obtain ⟨ext, hw, i', o', he, hc⟩ := ch_sample8_refines hs ev8.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨rfl, hacc⟩ := gl_lt_p_bytes hw evp.erase
      have hge : glLtPBytes (chSample8 st).word ≠ 1 := fun e => hv (hacc.mpr e)
      have hc' : chSampleGlFuel (fuel + 1) st = chSampleGlFuel fuel (chSample8 st).state := by
        conv_lhs => unfold chSampleGlFuel
        simp only [show (glLtPBytes (chSample8 st).word == 1) = false from
          beq_false_of_ne hge, Bool.false_eq_true, ↓reduceIte]
      rw [hc'] at hok ⊢
      obtain ⟨ext1, hrest⟩ := ch_sample_field_fuel fuel hc hok evr.erase
      exact ⟨ext.trans ext1, hrest⟩

/-- **`Transcript::ch_sample_field(input, output)`** is the mirror's `chSampleGl` when the mirror
accepts, that is when fewer than 64 words in a row are rejected: it returns the raw word and
streams holding the state after it. -/
theorem ch_sample_field_refines {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    (hs : ChRep h st ip op) (side : (chSampleGl st).ok = 1)
    (ev : EvalFn W "Transcript::ch_sample_field" [ip, op] h r h') :
    Heap.Extends h h' ∧ RepWordState h' (chSampleGl st).raw (chSampleGl st).state r :=
  ch_sample_field_fuel 64 hs side ev

/-! ## `Transcript::ch_sample_ext` -/

/-- A sampled extension element with the state after it: the result
`(c0, c1, c2, input, output)` of `ch_sample_ext`, the coordinates as raw words. -/
def RepExtSample (h : Heap F) (o : SampleExtOut) (r : SourceValue F) : Prop :=
  U64Ok o.r0 ∧ U64Ok o.r1 ∧ U64Ok o.r2 ∧ ∃ i' o' : SourceValue F,
    r = .tuple [u64V o.r0, u64V o.r1, u64V o.r2, i', o'] ∧ ChRep h o.state i' o'

/-- The mirror's extension sampler, when it accepts, is three accepted base samples. -/
theorem chSampleExt_ok {st : ChallengerState} (hok : (chSampleExt st).ok = 1) :
    (chSampleGl st).ok = 1 ∧ (chSampleGl (chSampleGl st).state).ok = 1 ∧
      (chSampleGl (chSampleGl (chSampleGl st).state).state).ok = 1 ∧
      chSampleExt st =
        { ok := 1
          r0 := (chSampleGl st).raw
          r1 := (chSampleGl (chSampleGl st).state).raw
          r2 := (chSampleGl (chSampleGl (chSampleGl st).state).state).raw
          val := ⟨(chSampleGl st).val, (chSampleGl (chSampleGl st).state).val,
            (chSampleGl (chSampleGl (chSampleGl st).state).state).val⟩
          state := (chSampleGl (chSampleGl (chSampleGl st).state).state).state } := by
  have o0 : (chSampleGl st).ok = 0 ∨ (chSampleGl st).ok = 1 := chSampleGlFuel_ok01 64 st
  unfold chSampleExt at hok ⊢
  dsimp only at hok ⊢
  generalize chSampleGl st = s0 at hok o0 ⊢
  have o1 : (chSampleGl s0.state).ok = 0 ∨ (chSampleGl s0.state).ok = 1 :=
    chSampleGlFuel_ok01 64 _
  generalize chSampleGl s0.state = s1 at hok o1 ⊢
  have o2 : (chSampleGl s1.state).ok = 0 ∨ (chSampleGl s1.state).ok = 1 :=
    chSampleGlFuel_ok01 64 _
  generalize chSampleGl s1.state = s2 at hok o2 ⊢
  rcases o0 with e0 | e0 <;> rcases o1 with e1 | e1 <;> rcases o2 with e2 | e2 <;>
    simp [e0, e1, e2] at hok ⊢

/-- **`Transcript::ch_sample_ext(input, output)`** is the mirror's `chSampleExt` when the mirror
accepts: it returns the three raw coordinate words and streams holding the state after them. -/
theorem ch_sample_ext_refines {st : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    (hs : ChRep h st ip op) (side : (chSampleExt st).ok = 1)
    (ev : EvalFn W "Transcript::ch_sample_ext" [ip, op] h r h') :
    Heap.Extends h h' ∧ RepExtSample h' (chSampleExt st) r := by
  obtain ⟨k0, k1, k2, he⟩ := chSampleExt_ok side
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨m0, cs0, c0, i0, o0, m1, cs1, c1, i1, o1, m2, cs2, c2, i2, o2, e0, e1, e2, hr, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_ext».obs ob
  obtain ⟨x0, w0, i0', o0', he0, hc0⟩ := ch_sample_field_refines hs k0 e0.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he0
  obtain ⟨rfl, rfl, rfl⟩ := he0
  obtain ⟨x1, w1, i1', o1', he1, hc1⟩ := ch_sample_field_refines hc0 k1 e1.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl, rfl⟩ := he1
  obtain ⟨x2, w2, i2', o2', he2, hc2⟩ := ch_sample_field_refines hc1 k2 e2.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl, rfl⟩ := he2
  subst hr hh
  rw [he]
  exact ⟨x0.trans (x1.trans x2), w0, w1, w2, i2, o2, rfl, hc2⟩

end Refine.Transcript
