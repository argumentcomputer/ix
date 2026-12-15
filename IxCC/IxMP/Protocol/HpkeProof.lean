import IxMP.Protocol.Hpke
import IxMP.Sig.Bls12381SigProof
import IxMP.Cipher.ChaCha20Poly1305Proof

/-!
# Soundness & Nonce-Safety Proofs for RFC 9180 HPKE (`IxMP.Protocol.HpkeProof`)

Formal correctness and security proofs for `IxMP.Protocol.Hpke`:

- **Nonce schedule safety**: `computeNonce_size` (`= 12`) and `computeNonce_injective`
  (no nonce reuse across the entire `2^96` sequence-number space).
- **KeySchedule & Exporter sizes**: `keySchedule_sizes` (`key = 32`, `baseNonce = 12`,
  `exporterSecret = 32`) and `ctxExport_size`.
- **Context AEAD round-trip & rejection**: `ctxSeal_rejects_seq_overflow`,
  `ctxOpen_rejects_short_ct`, `ctxOpen_ctxSeal` (built directly on
  `ChaCha20Poly1305.aeadDecrypt_aeadEncrypt`), and `ctxOpen_rejects_bad_tag` (built directly on
  `ChaCha20Poly1305.aeadDecrypt_rejects_bad_tag`).
- **Single-shot Base-mode soundness**: `hpkeOpenBase_hpkeSealBase` (conditional on X25519 DH
  commutativity `x25519 skE pkR = x25519 skR pkE`).
-/

set_option autoImplicit false

namespace IxMP.Protocol.Hpke

open IxMP.Field.Curve25519
open IxMP.Sig.Bls12381Sig
open IxMP.Cipher.ChaCha20Poly1305

/-! ## `ByteArray`, `UInt8`, `appendBytes` & `sliceBytes` Helpers -/

private theorem ba_size_push (bs : ByteArray) (b : UInt8) :
    (bs.push b).size = bs.size + 1 :=
  Array.size_push b

private theorem ba_get_push_lt (bs : ByteArray) (b : UInt8) {i : Nat}
    (h : i < bs.size) (h' : i < (bs.push b).size) :
    (bs.push b).data[i]'h' = bs.data[i]'h :=
  Array.getElem_push_lt h

private theorem ba_get_push_eq (bs : ByteArray) (b : UInt8)
    (h : bs.size < (bs.push b).size) :
    (bs.push b).data[bs.size]'h = b :=
  Array.getElem_push_eq

private theorem ba_ext {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ (i : Nat) (h1 : i < a.size) (h2 : i < b.size), a.data[i]'h1 = b.data[i]'h2) :
    a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  exact Array.ext hsz (fun i h1 h2 => hget i h1 h2)

private theorem ba_data_get_eq {a b : ByteArray} (h : a = b) (i : Nat)
    (h1 : i < a.size) (h2 : i < b.size) :
    a.data[i]'h1 = b.data[i]'h2 := by
  subst h; rfl

private theorem pushBytesChunk_hpke_spec (src : ByteArray) :
    ∀ (rem j : Nat) (out : ByteArray),
      (pushBytesChunk src rem j out).size = out.size + rem ∧
      ∀ (i : Nat) (hi : i < (pushBytesChunk src rem j out).size),
        if h : i < out.size then
          (pushBytesChunk src rem j out).data[i]'hi = out.data[i]'h
        else
          (pushBytesChunk src rem j out).data[i]'hi =
            IxMP.Sig.Bls12381Sig.getByteD src (j + (i - out.size))
  | 0, j, out => by
    unfold pushBytesChunk
    refine ⟨by omega, fun i hi => ?_⟩
    rw [dite_eq_left hi]
  | rem + 1, j, out => by
    unfold pushBytesChunk
    let b := IxMP.Sig.Bls12381Sig.getByteD src j
    have ih := pushBytesChunk_hpke_spec src rem (j + 1) (out.push b)
    have hsz : (pushBytesChunk src rem (j + 1) (out.push b)).size = out.size + (rem + 1) := by
      rw [ih.1, ba_size_push]; omega
    refine ⟨hsz, fun i hi => ?_⟩
    have ihGet := ih.2 i hi
    by_cases hlt : i < out.size
    · rw [dite_eq_left hlt]
      have hlt' : i < (out.push b).size := by rw [ba_size_push]; omega
      rw [dite_eq_left hlt'] at ihGet
      exact ihGet.trans (ba_get_push_lt out b hlt hlt')
    · rw [dite_eq_right hlt]
      by_cases heq : i = out.size
      · subst i
        have hlt' : out.size < (out.push b).size := by rw [ba_size_push]; omega
        rw [dite_eq_left hlt'] at ihGet
        rw [ihGet, ba_get_push_eq out b hlt', Nat.sub_self, Nat.add_zero]
      · have hnot' : ¬ i < (out.push b).size := by rw [ba_size_push]; omega
        rw [dite_eq_right hnot'] at ihGet
        rw [ihGet, ba_size_push,
          show j + 1 + (i - (out.size + 1)) = j + (i - out.size) by omega]

theorem appendBytes_size (a b : ByteArray) :
    (appendBytes a b).size = a.size + b.size :=
  (pushBytesChunk_hpke_spec b b.size 0 a).1

theorem sliceBytes_size (bs : ByteArray) (off len : Nat) :
    (sliceBytes bs off len).size = len := by
  unfold sliceBytes
  have hempty : (ByteArray.emptyWithCapacity len).size = 0 := rfl
  rw [(pushBytesChunk_hpke_spec bs len off _).1, hempty, Nat.zero_add]

theorem sliceBytes_append_left (a b : ByteArray) :
    sliceBytes (appendBytes a b) 0 a.size = a := by
  have hs := pushBytesChunk_hpke_spec (appendBytes a b) a.size 0
    (ByteArray.emptyWithCapacity a.size)
  have ha := pushBytesChunk_hpke_spec b b.size 0 a
  have hempty : (ByteArray.emptyWithCapacity a.size).size = 0 := rfl
  apply ba_ext
  · rw [sliceBytes_size]
  · intro i h1 h2
    have hget := hs.2 i h1
    have hnot : ¬ i < (ByteArray.emptyWithCapacity a.size).size := by rw [hempty]; omega
    rw [dite_eq_right hnot] at hget
    have hiA : i < (appendBytes a b).size := by rw [appendBytes_size]; omega
    have hs1 : (sliceBytes (appendBytes a b) 0 a.size).data[i]'h1 =
        (appendBytes a b).data[i]'hiA := by
      unfold sliceBytes
      rw [hget, hempty, Nat.sub_zero, Nat.zero_add]
      unfold IxMP.Sig.Bls12381Sig.getByteD
      rw [dite_eq_left hiA]
    have ha1 := ha.2 i hiA
    rw [dite_eq_left h2] at ha1
    exact hs1.trans ha1

theorem sliceBytes_append_right (a b : ByteArray) :
    sliceBytes (appendBytes a b) a.size b.size = b := by
  have hs := pushBytesChunk_hpke_spec (appendBytes a b) b.size a.size
    (ByteArray.emptyWithCapacity b.size)
  have ha := pushBytesChunk_hpke_spec b b.size 0 a
  have hempty : (ByteArray.emptyWithCapacity b.size).size = 0 := rfl
  apply ba_ext
  · rw [sliceBytes_size]
  · intro i h1 h2
    have hget := hs.2 i h1
    have hnot : ¬ i < (ByteArray.emptyWithCapacity b.size).size := by rw [hempty]; omega
    rw [dite_eq_right hnot] at hget
    have hiAB : a.size + i < (appendBytes a b).size := by rw [appendBytes_size]; omega
    have hs1 : (sliceBytes (appendBytes a b) a.size b.size).data[i]'h1 =
        (appendBytes a b).data[a.size + i]'hiAB := by
      unfold sliceBytes
      rw [hget, hempty, Nat.sub_zero]
      unfold IxMP.Sig.Bls12381Sig.getByteD
      rw [dite_eq_left hiAB]
    have ha1 := ha.2 (a.size + i) hiAB
    have hnotA : ¬ a.size + i < a.size := by omega
    rw [dite_eq_right hnotA] at ha1
    rw [Nat.zero_add, Nat.add_sub_cancel_left] at ha1
    unfold IxMP.Sig.Bls12381Sig.getByteD at ha1
    rw [dite_eq_left h2] at ha1
    exact hs1.trans ha1

/-! ## RFC 9180 Nonce Schedule Size & Injectivity Proofs -/

private theorem u8_xor_left_inj {k a b : UInt8} (h : k ^^^ a = k ^^^ b) : a = b := by
  apply UInt8.toBitVec_inj.mp
  have hbv : k.toBitVec ^^^ a.toBitVec = k.toBitVec ^^^ b.toBitVec := by
    simpa only [UInt8.toBitVec_xor] using congrArg UInt8.toBitVec h
  have h1 := congrArg (fun v => k.toBitVec ^^^ v) hbv
  simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h1
  exact h1

private theorem nat_eq_of_be_bytes :
    ∀ (n a b : Nat), a < 256 ^ n → b < 256 ^ n →
      (∀ k < n, (a / 256 ^ (n - 1 - k)) % 256 = (b / 256 ^ (n - 1 - k)) % 256) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have hmod : a % 256 = b % 256 := by
      have hn := h n (Nat.lt_succ_self n)
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, Nat.div_one] at hn
      exact hn
    have hdiv : a / 256 = b / 256 := by
      apply nat_eq_of_be_bytes n (a / 256) (b / 256)
        (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at ha; omega))
        (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at hb; omega))
      intro k hk
      have hk' := h k (Nat.lt_succ_of_lt hk)
      have heq : 256 ^ (n + 1 - 1 - k) = 256 * 256 ^ (n - 1 - k) := by
        have hsub : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
        rw [hsub, Nat.pow_succ']
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← heq]
      exact hk'
    omega

private theorem computeNonceLoop_spec (baseNonce : ByteArray) (seq : Nat) :
    ∀ (rem j : Nat) (out : ByteArray),
      (computeNonceLoop baseNonce seq rem j out).size = out.size + rem ∧
      ∀ (i : Nat) (hi : i < (computeNonceLoop baseNonce seq rem j out).size),
        if h : i < out.size then
          (computeNonceLoop baseNonce seq rem j out).data[i]'hi = out.data[i]'h
        else
          (computeNonceLoop baseNonce seq rem j out).data[i]'hi =
            IxMP.Sig.Bls12381Sig.getByteD baseNonce (j + (i - out.size)) ^^^
              seqByteBE12 seq (j + (i - out.size))
  | 0, j, out => by
    unfold computeNonceLoop
    refine ⟨by omega, fun i hi => ?_⟩
    rw [dite_eq_left hi]
  | rem + 1, j, out => by
    unfold computeNonceLoop
    let b := IxMP.Sig.Bls12381Sig.getByteD baseNonce j ^^^ seqByteBE12 seq j
    have ih := computeNonceLoop_spec baseNonce seq rem (j + 1) (out.push b)
    have hsz : (computeNonceLoop baseNonce seq rem (j + 1) (out.push b)).size =
        out.size + (rem + 1) := by
      rw [ih.1, ba_size_push]; omega
    refine ⟨hsz, fun i hi => ?_⟩
    have ihGet := ih.2 i hi
    by_cases hlt : i < out.size
    · rw [dite_eq_left hlt]
      have hlt' : i < (out.push b).size := by rw [ba_size_push]; omega
      rw [dite_eq_left hlt'] at ihGet
      exact ihGet.trans (ba_get_push_lt out b hlt hlt')
    · rw [dite_eq_right hlt]
      by_cases heq : i = out.size
      · subst i
        have hlt' : out.size < (out.push b).size := by rw [ba_size_push]; omega
        rw [dite_eq_left hlt'] at ihGet
        rw [ihGet, ba_get_push_eq out b hlt', Nat.sub_self, Nat.add_zero]
      · have hnot' : ¬ i < (out.push b).size := by rw [ba_size_push]; omega
        rw [dite_eq_right hnot'] at ihGet
        rw [ihGet, ba_size_push,
          show j + 1 + (i - (out.size + 1)) = j + (i - out.size) by omega]

theorem computeNonce_size (baseNonce : ByteArray) (seq : Nat) :
    (computeNonce baseNonce seq).size = 12 := by
  unfold computeNonce
  have hempty : (ByteArray.emptyWithCapacity 12).size = 0 := rfl
  rw [(computeNonceLoop_spec baseNonce seq 12 0 _).1, hempty]

private theorem computeNonce_get (baseNonce : ByteArray) (seq : Nat)
    (i : Nat) (hi : i < (computeNonce baseNonce seq).size) :
    (computeNonce baseNonce seq).data[i]'hi =
      IxMP.Sig.Bls12381Sig.getByteD baseNonce i ^^^ seqByteBE12 seq i := by
  unfold computeNonce at hi ⊢
  have hempty : (ByteArray.emptyWithCapacity 12).size = 0 := rfl
  have hget := (computeNonceLoop_spec baseNonce seq 12 0 (ByteArray.emptyWithCapacity 12)).2 i hi
  have hnot : ¬ i < (ByteArray.emptyWithCapacity 12).size := by rw [hempty]; omega
  rw [dite_eq_right hnot, hempty, Nat.sub_zero, Nat.zero_add] at hget
  exact hget

/-- **RFC 9180 Nonce Uniqueness / No Nonce Reuse**: for any `baseNonce` and any two sequence
numbers `s1, s2 < 2^96`, equal derived nonces imply `s1 = s2`. -/
theorem computeNonce_injective (baseNonce : ByteArray) {s1 s2 : Nat}
    (hs1 : s1 < 2 ^ 96) (hs2 : s2 < 2 ^ 96)
    (heq : computeNonce baseNonce s1 = computeNonce baseNonce s2) :
    s1 = s2 := by
  have hpow : 2 ^ 96 = 256 ^ 12 := by decide
  apply nat_eq_of_be_bytes 12 s1 s2 (hpow ▸ hs1) (hpow ▸ hs2)
  intro k hk
  have h1 : k < (computeNonce baseNonce s1).size := by rw [computeNonce_size]; exact hk
  have h2 : k < (computeNonce baseNonce s2).size := by rw [computeNonce_size]; exact hk
  have hdata := ba_data_get_eq heq k h1 h2
  rw [computeNonce_get, computeNonce_get] at hdata
  have hbyte := u8_xor_left_inj hdata
  have hnat := congrArg UInt8.toNat hbyte
  unfold seqByteBE12 at hnat
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 256)),
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 256))] at hnat
  exact hnat

/-! ## KeySchedule, Exporter & Context AEAD Soundness Proofs -/

theorem keySchedule_sizes (mode : UInt8) (sharedSecret info psk pskId : ByteArray) :
    (keySchedule mode sharedSecret info psk pskId).key.size = 32 ∧
    (keySchedule mode sharedSecret info psk pskId).baseNonce.size = 12 ∧
    (keySchedule mode sharedSecret info psk pskId).exporterSecret.size = 32 := by
  unfold keySchedule labeledExpand
  exact ⟨hkdfExpand_size _ _ 32, hkdfExpand_size _ _ 12, hkdfExpand_size _ _ 32⟩

theorem ctxExport_size (ctx : HpkeContext) (exporterContext : ByteArray) (len : Nat) :
    (ctxExport ctx exporterContext len).size = len := by
  unfold ctxExport labeledExpand
  exact hkdfExpand_size _ _ len

/-- Sequence-overflow guard: `ctxSeal` returns `none` whenever `ctx.seq ≥ maxSeq`. -/
theorem ctxSeal_rejects_seq_overflow (ctx : HpkeContext) (aad pt : ByteArray)
    (hovf : ctx.seq ≥ maxSeq) :
    ctxSeal ctx aad pt = none := by
  unfold ctxSeal
  exact ite_eq_left hovf

/-- Short-ciphertext guard: `ctxOpen` returns `none` whenever `ctWithTag.size < 16`. -/
theorem ctxOpen_rejects_short_ct (ctx : HpkeContext) (aad ctWithTag : ByteArray)
    (hshort : ctWithTag.size < 16) :
    ctxOpen ctx aad ctWithTag = none := by
  unfold ctxOpen
  by_cases hovf : ctx.seq ≥ maxSeq
  · exact ite_eq_left hovf
  · rw [ite_eq_right hovf]
    exact ite_eq_left hshort

/-- **HPKE Context Round-Trip Soundness**: opening a sealed ciphertext under the same context
and AAD always recovers the exact plaintext and advances the sequence counter by 1. -/
theorem ctxOpen_ctxSeal (ctx : HpkeContext) (aad pt ctTag : ByteArray) (ctx' : HpkeContext)
    (hseal : ctxSeal ctx aad pt = some (ctTag, ctx')) :
    ctxOpen ctx aad ctTag = some (pt, ctx') ∧ ctx'.seq = ctx.seq + 1 := by
  unfold ctxSeal at hseal
  by_cases hovf : ctx.seq ≥ maxSeq
  · rw [ite_eq_left hovf] at hseal
    exact nomatch hseal
  · rw [ite_eq_right hovf] at hseal
    dsimp only at hseal
    have ⟨hctEq, hctxEq⟩ := Prod.mk.inj (Option.some.inj hseal)
    let nonce := computeNonce ctx.baseNonce ctx.seq
    let enc := aeadEncrypt ctx.key nonce aad pt
    have hsizes := aeadEncrypt_sizes ctx.key nonce aad pt
    have htagSz : enc.2.size = 16 := hsizes.2
    have hctTagSz : ctTag.size = enc.1.size + 16 := by
      rw [← hctEq, appendBytes_size, htagSz]
    have hnotShort : ¬ ctTag.size < 16 := by omega
    have hlenSub : ctTag.size - 16 = enc.1.size := by omega
    have hsliceCt : sliceBytes ctTag 0 (ctTag.size - 16) = enc.1 := by
      rw [hlenSub, ← hctEq]
      exact sliceBytes_append_left enc.1 enc.2
    have hsliceTag : sliceBytes ctTag (ctTag.size - 16) 16 = enc.2 := by
      rw [hlenSub, ← hctEq, ← htagSz]
      exact sliceBytes_append_right enc.1 enc.2
    have hdec :
        aeadDecrypt ctx.key (computeNonce ctx.baseNonce ctx.seq) aad enc.1 enc.2 = some pt :=
      aeadDecrypt_aeadEncrypt ctx.key nonce aad pt
    refine ⟨?_, ?_⟩
    · unfold ctxOpen
      rw [ite_eq_right hovf, ite_eq_right hnotShort]
      dsimp only
      rw [hsliceCt, hsliceTag, hdec, hctxEq]
    · rw [← hctxEq]

/-- **HPKE Context Tag Forgery Rejection**: tampering with any byte of the 16-byte authentication
tag causes `ctxOpen` to reject and return `none`. -/
theorem ctxOpen_rejects_bad_tag (ctx : HpkeContext) (aad pt badTag : ByteArray)
    (htagSz : badTag.size = 16)
    (hbad : badTag ≠ (aeadEncrypt ctx.key (computeNonce ctx.baseNonce ctx.seq) aad pt).2) :
    ctxOpen ctx aad
      (appendBytes (aeadEncrypt ctx.key (computeNonce ctx.baseNonce ctx.seq) aad pt).1 badTag) =
      none := by
  let nonce := computeNonce ctx.baseNonce ctx.seq
  let enc := aeadEncrypt ctx.key nonce aad pt
  unfold ctxOpen
  by_cases hovf : ctx.seq ≥ maxSeq
  · exact ite_eq_left hovf
  · have hsz : (appendBytes enc.1 badTag).size = enc.1.size + 16 := by
      rw [appendBytes_size, htagSz]
    have hnotShort : ¬ (appendBytes enc.1 badTag).size < 16 := by omega
    have hsub : (appendBytes enc.1 badTag).size - 16 = enc.1.size := by omega
    have hs1 : sliceBytes (appendBytes enc.1 badTag) 0 ((appendBytes enc.1 badTag).size - 16) =
        enc.1 := by
      rw [hsub]; exact sliceBytes_append_left enc.1 badTag
    have hs2 : sliceBytes (appendBytes enc.1 badTag) ((appendBytes enc.1 badTag).size - 16) 16 =
        badTag := by
      rw [hsub, ← htagSz]; exact sliceBytes_append_right enc.1 badTag
    dsimp only [enc, nonce] at hnotShort hs1 hs2
    rw [ite_eq_right hovf, ite_eq_right hnotShort]
    dsimp only
    rw [hs1, hs2, aeadDecrypt_rejects_bad_tag ctx.key (computeNonce ctx.baseNonce ctx.seq)
      aad pt badTag hbad]

private theorem decap_encap {skR skE ss enc : ByteArray}
    (hdh : x25519 skE (x25519Base skR) = x25519 skR (x25519Base skE))
    (henc : encap (x25519Base skR) skE = some (ss, enc)) :
    decap enc skR = some ss := by
  unfold encap at henc
  dsimp only at henc
  by_cases hz : isAllZero (x25519 skE (x25519Base skR)) = true
  · rw [ite_eq_left hz] at henc; exact nomatch henc
  · rw [ite_eq_right hz] at henc
    have ⟨hss, henc0⟩ := Prod.mk.inj (Option.some.inj henc)
    unfold decap
    dsimp only
    rw [← henc0, ← hdh, ite_eq_right hz, hss]

private theorem hpkeSealBase_some {pkR skE info aad pt enc ctTag : ByteArray}
    (h : hpkeSealBase pkR skE info aad pt = some (enc, ctTag)) :
    ∃ ss ctx', encap pkR skE = some (ss, enc) ∧
      ctxSeal (keySchedule modeBase ss info ByteArray.empty ByteArray.empty) aad pt =
        some (ctTag, ctx') := by
  unfold hpkeSealBase at h
  cases henc : encap pkR skE with
  | none => rw [henc, Option.bind_none] at h; exact nomatch h
  | some p =>
    rcases p with ⟨ss, enc0⟩
    rw [henc, Option.bind_some] at h
    cases hcs : ctxSeal (keySchedule modeBase ss info ByteArray.empty ByteArray.empty) aad pt with
    | none => rw [hcs, Option.map_none] at h; exact nomatch h
    | some u =>
      rcases u with ⟨ct0, ctx'⟩
      rw [hcs, Option.map_some] at h
      have ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
      subst h1; subst h2
      exact ⟨ss, ctx', rfl, hcs⟩

private theorem hpkeOpenBase_eq {enc skR info aad ctTag ss pt : ByteArray} {ctx' : HpkeContext}
    (hdecap : decap enc skR = some ss)
    (hopen : ctxOpen (keySchedule modeBase ss info ByteArray.empty ByteArray.empty) aad ctTag =
      some (pt, ctx')) :
    hpkeOpenBase enc skR info aad ctTag = some pt := by
  unfold hpkeOpenBase
  rw [hdecap, Option.bind_some, hopen, Option.map_some]

/-- **Single-shot HPKE Base-mode Round-Trip Soundness**: conditional on X25519 Diffie-Hellman
commutativity `x25519 skE (x25519Base skR) = x25519 skR (x25519Base skE)`, `hpkeOpenBase`
always recovers the exact plaintext sealed by `hpkeSealBase`. -/
theorem hpkeOpenBase_hpkeSealBase (skR skE info aad pt enc ctTag : ByteArray)
    (hdh : x25519 skE (x25519Base skR) = x25519 skR (x25519Base skE))
    (hseal : hpkeSealBase (x25519Base skR) skE info aad pt = some (enc, ctTag)) :
    hpkeOpenBase enc skR info aad ctTag = some pt := by
  have ⟨ss, ctx', henc, hcs⟩ := hpkeSealBase_some hseal
  exact hpkeOpenBase_eq (decap_encap hdh henc) (ctxOpen_ctxSeal _ aad pt ctTag ctx' hcs).1

end IxMP.Protocol.Hpke
