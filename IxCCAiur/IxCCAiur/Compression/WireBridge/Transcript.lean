import IxCCAiur.Compression.WireBridge.ComposePolicy
import CryptixProofs.CertiFRI.P3.EncodingInjective
import Ix.Cert.MultiStark.VerifierRefinement.Basic

/-! # The Fiat–Shamir transcripts (`WireBridge.Transcript`)

The mirror keeps its challenger as a byte list (`CompressWrapPure.ChallengerState`): absorbing
appends bytes to `input`, squeezing hashes `input` under the `v6` batch transcript key. CertiFRI's
`challenger3V6Batch` is the same byte challenger over `ByteArray`s, and absorbs an observation as
its bytes (`Encoding.obs3Bytes`: a base element as eight little-endian bytes, an extension element
as its three coordinates, a digest as its 32 bytes). `CompressWrapSpec.ChallengerRel` couples the
two states, and `chSampleExt_eq_sampleExtStrict` shows a squeeze of related states gives the same
element and related states. What remains is that both verifiers absorb the same bytes in the same
order.

## The key and the shape of the system

The mirror absorbs, after the tag `multi-stark/v6`, the limbs `readSystem` collects
(`SysKey.transcriptLimbs`): the seed `3, 2, 0, 1`, the seven parameters and the pinning flag, then
`3, 2`, the four words of the key digest, the number of circuits and seven sizes per circuit.
CertiFRI splits the same sequence in two: `v6BatchInit` absorbs the seed (`v6Seed`), `3`, `2` and
the key digest; the verifier then absorbs `shapeMessage` (the number of circuits and, per circuit,
constraint count, largest constraint degree, fixed height, fixed width, main width, lookup-trace
width and lookup group size) as the first part of `batchFirstMessage`. multi-stark's
`System::observe_shape` under protocol `v6` absorbs the extension degree, the modulus tag and the
key digest and then the same sizes. The circuit-shape limbs therefore sit at the same position of
the byte stream in all three: `readSystem_transcript` proves the mirror's bytes are the seed,
the `v6BatchInit` observations and `shapeMessage`.

## The batch

`onto_fixed` and `onto_preamble` prove the rest of the mirror's preamble (fixed commitment, headers,
messages) is the rest of `batchFirstMessage`. `pinnedFiatShamir_bridge` then derives `z₀`, `β`,
`γ` and the state every shard forks from, as `Stark.verifyBatchPinned` does, and
`shardFiatShamir_bridge` derives `α`, `ζ` and the state the opening proof starts from, as
`mainChallenges` does after the shard index. `pinnedFiatShamir_of_bytes` discharges the
hypotheses of `pinnedFiatShamir_bridge` from the key and batch bytes, except the buffer sizes.

The mirror samples a base element with at most `64` words, CertiFRI with `rejectionFuel = 256`; a
mirror squeeze that succeeds is CertiFRI's. A challenger input buffer longer than
`1024 * 2 ^ 64` bytes is outside `ChallengerRel` (BLAKE3's chunk counter); the theorems take the
length of each absorbed message as a hypothesis.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Cryptix.CertiFRI.P3.Encoding

/-! ## Bytes of words -/

/-- The eight bytes `u64BytesOnto` prepends, each reduced modulo `256`. -/
def w8 (x : U64Bytes) : List UInt8 :=
  [UInt8.ofNat x.b0, UInt8.ofNat x.b1, UInt8.ofNat x.b2, UInt8.ofNat x.b3,
    UInt8.ofNat x.b4, UInt8.ofNat x.b5, UInt8.ofNat x.b6, UInt8.ofNat x.b7]

theorem bytes_u64BytesOnto (x : U64Bytes) (t : ByteList) :
    byteListToUInt8List (u64BytesOnto x t) = w8 x ++ byteListToUInt8List t := rfl

theorem bytes_u64ListOnto : ∀ (xs : U64List) (t : ByteList),
    byteListToUInt8List (u64ListOnto xs t) =
      (u64ListToList xs).flatMap w8 ++ byteListToUInt8List t
  | .nil, t => by simp [u64ListOnto, u64ListToList]
  | .cons x rest, t => by
    simp only [u64ListOnto, bytes_u64BytesOnto, bytes_u64ListOnto rest t, u64ListToList,
      List.flatMap_cons, List.append_assoc]

theorem u8_ofNat_eq {a b : Nat} (h : a % 256 = b % 256) : UInt8.ofNat a = UInt8.ofNat b := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  omega

/-- A word whose bytes, reduced modulo `256`, are those of `n` is `encU64 n`. -/
theorem w8_eq_encU64 {x : U64Bytes} {n : Nat}
    (h0 : x.b0 % 256 = n % 256) (h1 : x.b1 % 256 = n / 256 % 256)
    (h2 : x.b2 % 256 = n / 256 / 256 % 256) (h3 : x.b3 % 256 = n / 256 / 256 / 256 % 256)
    (h4 : x.b4 % 256 = n / 256 / 256 / 256 / 256 % 256)
    (h5 : x.b5 % 256 = n / 256 / 256 / 256 / 256 / 256 % 256)
    (h6 : x.b6 % 256 = n / 256 / 256 / 256 / 256 / 256 / 256 % 256)
    (h7 : x.b7 % 256 = n / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256) :
    w8 x = encU64 n := by
  simp only [w8, encU64, encLE]
  rw [u8_ofNat_eq h0, u8_ofNat_eq h1, u8_ofNat_eq h2, u8_ofNat_eq h3, u8_ofNat_eq h4,
    u8_ofNat_eq h5, u8_ofNat_eq h6, u8_ofNat_eq h7]

theorem w8_u64BytesOfU32 {n : Nat} (hn : n < 2 ^ 32) : w8 (u64BytesOfU32 n) = encU64 n := by
  apply w8_eq_encU64 <;> simp only [u64BytesOfU32] <;> omega

/-- The limb `readU16Limb` builds for a value below `2 ^ 16`. -/
def limb16 (v : Nat) : U64Bytes :=
  { b0 := v % 256, b1 := v / 256, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }

theorem w8_limb16 {v : Nat} (hv : v < 2 ^ 16) : w8 (limb16 v) = encU64 v := by
  apply w8_eq_encU64 <;> simp only [limb16] <;> omega

theorem w8_of_byteW {x : U64Bytes} (hx : ByteW x) : w8 x = encU64 (u64Val x) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  apply w8_eq_encU64 <;> simp only [u64Val] <;> omega

theorem w8_u64BytesOfNat (n : Nat) : w8 (u64BytesOfNat n) = encU64 n := by
  apply w8_eq_encU64 <;> simp only [u64BytesOfNat] <;> omega

theorem w8_of_valid {x : U64Bytes} (hx : ValidU64Bytes x) : w8 x = encU64 (u64BytesToNat x) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  apply w8_eq_encU64 <;> simp only [u64BytesToNat] <;> omega

/-! ## Bytes of observations -/

theorem u64_byte_eq (w s : UInt64) (hs : s.toNat < 64) :
    (w >>> s).toUInt8 = UInt8.ofNat (w.toNat / 2 ^ s.toNat) := by
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt8.toNat_ofNat',
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hs]

theorem elemBytes_eq (a : Goldilocks) : elemBytes a = encU64 a.toNat := by
  simp only [elemBytes, encU64, encLE, Goldilocks.toNat]
  have e1 := u64_byte_eq a.val 8 (by decide)
  have e2 := u64_byte_eq a.val 16 (by decide)
  have e3 := u64_byte_eq a.val 24 (by decide)
  have e4 := u64_byte_eq a.val 32 (by decide)
  have e5 := u64_byte_eq a.val 40 (by decide)
  have e6 := u64_byte_eq a.val 48 (by decide)
  have e7 := u64_byte_eq a.val 56 (by decide)
  have e0 : a.val.toUInt8 = UInt8.ofNat a.val.toNat := by
    apply UInt8.toNat_inj.mp
    simp only [UInt64.toNat_toUInt8, UInt8.toNat_ofNat']
  simp only [UInt64.reduceToNat, Nat.reducePow] at e1 e2 e3 e4 e5 e6 e7
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  simp only [Nat.div_div_eq_div_mul, Nat.reduceMul]

theorem fieldOfNat_toNat {n : Nat} (hn : n < Goldilocks.order) :
    (fieldOfNat n : Goldilocks).toNat = n := by
  rw [Ix.Cert.MultiStark.goldilocks_fieldOfNat_eq_ofNat]
  have hmod : n % Goldilocks.order = n := Nat.mod_eq_of_lt hn
  have hord : Goldilocks.order = 18446744069414584321 := rfl
  have hsz : UInt64.size = 18446744073709551616 := rfl
  have hv : (n % Goldilocks.order).toUInt64.toNat = n := by
    rw [hmod]; exact UInt64.toNat_ofNat_of_lt' (by omega)
  have hlt : (n % Goldilocks.order).toUInt64 < (0xFFFFFFFF00000001 : UInt64) := by
    rw [UInt64.lt_iff_toNat_lt, hv]
    simp only [UInt64.reduceToNat]
    omega
  unfold Goldilocks.ofNat Goldilocks.ofUInt64 Goldilocks.toNat
  simp only [hlt, ↓reduceDIte]
  exact hv

theorem obs3Bytes_base (a : Goldilocks) :
    (obs3Bytes (.base a : Observation Goldilocks GoldilocksExt3 Digest)).data.toList =
      encU64 a.toNat := by
  show (a.pushBytes ByteArray.empty).data.toList = _
  rw [pushBytes_toList, elemBytes_eq]
  rfl

theorem obs3Bytes_observeNat {n : Nat} (hn : n < 2 ^ 32) :
    (obs3Bytes (observeNat n : Observation Goldilocks GoldilocksExt3 Digest)).data.toList =
      encU64 n := by
  have hord : Goldilocks.order = 18446744069414584321 := rfl
  unfold observeNat
  rw [obs3Bytes_base, fieldOfNat_toNat (by omega)]

theorem obs3Bytes_ext (e : GoldilocksExt3) :
    (obs3Bytes (.ext e : Observation Goldilocks GoldilocksExt3 Digest)).data.toList =
      encU64 e.c0.toNat ++ encU64 e.c1.toNat ++ encU64 e.c2.toNat := by
  show (e.pushBytes ByteArray.empty).data.toList = _
  simp only [GoldilocksExt3.pushBytes, pushBytes_toList, elemBytes_eq]
  rfl

theorem u32_byte_eq (w s : UInt32) (hs : s.toNat < 32) :
    (w >>> s).toUInt8 = UInt8.ofNat (w.toNat / 2 ^ s.toNat) := by
  apply UInt8.toNat_inj.mp
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt8.toNat_ofNat',
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hs]

theorem word32Bytes_eq (w : UInt32) :
    word32Bytes w = [UInt8.ofNat w.toNat, UInt8.ofNat (w.toNat / 256),
      UInt8.ofNat (w.toNat / 65536), UInt8.ofNat (w.toNat / 16777216)] := by
  have e1 := u32_byte_eq w 8 (by decide)
  have e2 := u32_byte_eq w 16 (by decide)
  have e3 := u32_byte_eq w 24 (by decide)
  have e0 : w.toUInt8 = UInt8.ofNat w.toNat := by
    apply UInt8.toNat_inj.mp
    simp only [UInt32.toNat_toUInt8, UInt8.toNat_ofNat']
  simp only [UInt32.reduceToNat, Nat.reducePow] at e1 e2 e3
  simp only [word32Bytes, e0, e1, e2, e3]

theorem w8_u64BytesOfPair (lo hi : UInt32) :
    w8 (u64BytesOfPair lo.toNat hi.toNat) = word32Bytes lo ++ word32Bytes hi := by
  have hlo := lo.toNat_lt
  have hhi := hi.toNat_lt
  rw [word32Bytes_eq, word32Bytes_eq]
  simp only [w8, u64BytesOfPair, u64BytesOfU32, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨u8_ofNat_eq ?_, u8_ofNat_eq ?_, u8_ofNat_eq ?_, u8_ofNat_eq ?_,
    u8_ofNat_eq ?_, u8_ofNat_eq ?_, u8_ofNat_eq ?_, u8_ofNat_eq ?_⟩ <;> omega

/-- The bytes of a digest's words in the mirror are the digest's bytes. -/
theorem bytes_digestBytesOnto (d : Digest) (t : ByteList) :
    byteListToUInt8List (digestBytesOnto (digestBytesOf d) t) =
      d.toBytes.data.toList ++ byteListToUInt8List t := by
  rw [digest_toBytes_toList]
  simp only [digestBytesOnto, bytes_u64BytesOnto, digestBytesOf, w8_u64BytesOfPair, digestWords,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem obs3Bytes_digest (d : Digest) :
    (obs3Bytes (.digest d : Observation Goldilocks GoldilocksExt3 Digest)).data.toList =
      d.toBytes.data.toList := rfl

theorem obs3ListBytes_toList : ∀ l : List (Observation Goldilocks GoldilocksExt3 Digest),
    (obs3ListBytes l).data.toList = l.flatMap fun o => (obs3Bytes o).data.toList
  | [] => rfl
  | o :: l => by
    simp only [obs3ListBytes, ByteArray.data_append, Array.toList_append, obs3ListBytes_toList l,
      List.flatMap_cons]


/-! ## Mirror byte lists of CertiFRI bytes -/

theorem ofUInt8List_append : ∀ (a b : List UInt8),
    ofUInt8List (a ++ b) = byteListAppend (ofUInt8List a) (ofUInt8List b)
  | [], _ => by simp [ofUInt8List, byteListAppend]
  | x :: a, b => by simp [ofUInt8List, byteListAppend, ofUInt8List_append a b]

theorem onto_w8 {x : U64Bytes} (hv : ValidU64Bytes x) (L : List UInt8) :
    u64BytesOnto x (ofUInt8List L) = ofUInt8List (w8 x ++ L) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hv
  simp only [u64BytesOnto, w8, List.cons_append, List.nil_append, ofUInt8List,
    UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5,
    Nat.mod_eq_of_lt h6, Nat.mod_eq_of_lt h7]

/-- Every word of the list has bytes below `256`. -/
def AllValid (l : List U64Bytes) : Prop := ∀ x ∈ l, ValidU64Bytes x

theorem allValid_nil : AllValid [] := fun _ h => by simp at h

theorem allValid_cons {x : U64Bytes} {l : List U64Bytes} (hx : ValidU64Bytes x)
    (hl : AllValid l) : AllValid (x :: l) := by
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact hx
  · exact hl y hy

theorem allValid_append {a b : List U64Bytes} (ha : AllValid a) (hb : AllValid b) :
    AllValid (a ++ b) := by
  intro y hy
  simp only [List.mem_append] at hy
  rcases hy with hy | hy
  · exact ha y hy
  · exact hb y hy

theorem onto_list : ∀ (xs : U64List) (L : List UInt8), AllValid (u64ListToList xs) →
    u64ListOnto xs (ofUInt8List L) = ofUInt8List ((u64ListToList xs).flatMap w8 ++ L)
  | .nil, L, _ => by simp [u64ListOnto, u64ListToList]
  | .cons x rest, L, h => by
    have hx : ValidU64Bytes x := h x (by simp [u64ListToList])
    have hr : AllValid (u64ListToList rest) := fun y hy => h y (by simp [u64ListToList, hy])
    simp only [u64ListOnto, u64ListToList, List.flatMap_cons, List.append_assoc]
    rw [onto_list rest L hr, onto_w8 hx]

/-- `n < 256` as a word of one byte. -/
def limbOf (n : Nat) : U64Bytes :=
  { b0 := n, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }

theorem w8_limbOf {n : Nat} (hn : n < 256) : w8 (limbOf n) = encU64 n := by
  apply w8_eq_encU64 <;> simp only [limbOf] <;> omega

theorem valid_limbOf {n : Nat} (hn : n < 256) : ValidU64Bytes (limbOf n) := by
  simp only [ValidU64Bytes, limbOf]; omega

theorem w8_u64Zero : w8 u64Zero = encU64 0 := by decide

theorem valid_limb16 {v : Nat} (hv : v < 2 ^ 16) : ValidU64Bytes (limb16 v) := by
  simp only [ValidU64Bytes, limb16]; omega

/-- The word `{b0 := n % 256}` of `activeOnto` and `logDegreesOnto`. -/
def byteWord (n : Nat) : U64Bytes :=
  { b0 := n % 256, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }

theorem w8_byteWord {n : Nat} (hn : n < 256) : w8 (byteWord n) = encU64 n := by
  apply w8_eq_encU64 <;> simp only [byteWord] <;> omega

theorem valid_byteWord (n : Nat) : ValidU64Bytes (byteWord n) := by
  simp only [ValidU64Bytes, byteWord]; omega

theorem valid_digest (d : Digest) :
    ValidU64Bytes (digestBytesOf d).d0 ∧ ValidU64Bytes (digestBytesOf d).d1 ∧
      ValidU64Bytes (digestBytesOf d).d2 ∧ ValidU64Bytes (digestBytesOf d).d3 := by
  simp only [ValidU64Bytes, digestBytesOf, u64BytesOfPair, u64BytesOfU32]
  omega

theorem digest_w8 (d : Digest) (rest : List UInt8) :
    w8 (digestBytesOf d).d0 ++ (w8 (digestBytesOf d).d1 ++ (w8 (digestBytesOf d).d2 ++
      (w8 (digestBytesOf d).d3 ++ rest))) = d.toBytes.data.toList ++ rest := by
  have := bytes_digestBytesOnto d (ofUInt8List rest)
  simpa only [digestBytesOnto, bytes_u64BytesOnto, byteListToUInt8List_ofUInt8List] using this

theorem onto_digest (d : Digest) (L : List UInt8) :
    digestBytesOnto (digestBytesOf d) (ofUInt8List L) =
      ofUInt8List (d.toBytes.data.toList ++ L) := by
  obtain ⟨v0, v1, v2, v3⟩ := valid_digest d
  simp only [digestBytesOnto]
  rw [onto_w8 v3, onto_w8 v2, onto_w8 v1, onto_w8 v0, digest_w8]

theorem onto_count {n : Nat} (hn : n < 2 ^ 32) (L : List UInt8) :
    countOnto n (ofUInt8List L) = ofUInt8List (encU64 n ++ L) := by
  unfold countOnto
  rw [onto_w8 (validBytes_u64BytesOfU32 n), w8_u64BytesOfU32 hn]

theorem onto_words : ∀ (xs : U64List) (as : List Goldilocks) (L : List UInt8),
    LRel U64Rel (u64ListToList xs) as → WordsB xs →
    u64ListOnto xs (ofUInt8List L) = ofUInt8List ((as.flatMap fun a => encU64 a.toNat) ++ L)
  | .nil, [], L, _, _ => by simp [u64ListOnto]
  | .nil, _ :: _, _, h, _ => by simp [u64ListToList, LRel] at h
  | .cons _ _, [], _, h, _ => by simp [u64ListToList, LRel] at h
  | .cons x rest, a :: as, L, h, hb => by
    simp only [u64ListToList, LRel] at h
    have hx : ByteW x := hb x (by simp [u64ListToList])
    have hr : WordsB rest := fun y hy => hb y (by simp [u64ListToList, hy])
    simp only [u64ListOnto, List.flatMap_cons, List.append_assoc]
    rw [onto_words rest as L h.2 hr, onto_w8 hx, w8_of_byteW hx]
    rw [show u64Val x = a.toNat from h.1]

theorem u64ListLen_eq : ∀ l : U64List, u64ListLen l = (u64ListToList l).length
  | .nil => rfl
  | .cons _ rest => by
    simp only [u64ListLen, u64ListToList, List.length_cons, u64ListLen_eq rest]; omega

theorem u64ListListLen_eq : ∀ l : U64ListList, u64ListListLen l = (u64ListListToList l).length
  | .nil => rfl
  | .cons _ rest => by
    simp only [u64ListListLen, u64ListListToList, List.length_cons, u64ListListLen_eq rest]
    omega

theorem batchMessageListLen_eq : ∀ l : BatchMessageList,
    batchMessageListLen l = (batchMessageListToList l).length
  | .nil => rfl
  | .cons _ rest => by
    simp only [batchMessageListLen, batchMessageListToList, List.length_cons,
      batchMessageListLen_eq rest]
    omega

theorem sysCircuitListLen_eq : ∀ l : SysCircuitList,
    sysCircuitListLen l = (sysCircuitListToList l).length
  | .nil => rfl
  | .cons _ rest => by
    simp only [sysCircuitListLen, sysCircuitListToList, List.length_cons,
      sysCircuitListLen_eq rest]
    omega

/-! ## CertiFRI's observations as bytes -/

theorem obs3ListBytes_append (l₁ l₂ : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    (obs3ListBytes (l₁ ++ l₂)).data.toList =
      (obs3ListBytes l₁).data.toList ++ (obs3ListBytes l₂).data.toList := by
  simp only [obs3ListBytes_toList, List.flatMap_append]

theorem obs3ListBytes_cons (o : Observation Goldilocks GoldilocksExt3 Digest)
    (l : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    (obs3ListBytes (o :: l)).data.toList =
      (obs3Bytes o).data.toList ++ (obs3ListBytes l).data.toList := by
  simp only [obs3ListBytes_toList, List.flatMap_cons]

theorem obs3ListBytes_flatMap {α : Type} (l : List α)
    (f : α → List (Observation Goldilocks GoldilocksExt3 Digest)) :
    (obs3ListBytes (l.flatMap f)).data.toList =
      l.flatMap fun a => (obs3ListBytes (f a)).data.toList := by
  simp only [obs3ListBytes_toList, List.flatMap_assoc]

theorem obs3ListBytes_base (l : List Goldilocks) :
    (obs3ListBytes (l.map Observation.base : List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList =
      l.flatMap fun a => encU64 a.toNat := by
  simp only [obs3ListBytes_toList, List.flatMap_map, obs3Bytes_base]

/-- The bytes of an extension element: its three coordinates as `u64`s. -/
def extBytes (e : GoldilocksExt3) : List UInt8 :=
  encU64 e.c0.toNat ++ encU64 e.c1.toNat ++ encU64 e.c2.toNat


theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem obs3ListBytes_ext (l : List GoldilocksExt3) :
    (obs3ListBytes (l.map Observation.ext :
      List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList = l.flatMap extBytes := by
  rw [obs3ListBytes_toList, List.flatMap_map]
  exact flatMap_congr_mem fun e _ => obs3Bytes_ext e

theorem observeAll_v6 (s : Cryptix.CertiFRI.P3.ChallengerState)
    (o : Observation Goldilocks GoldilocksExt3 Digest)
    (l : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    challenger3V6Batch.observeAll s (o :: l) = s.observeBytes (obs3ListBytes (o :: l)) :=
  observeAll3_eq (blake3Transcript .v6Batch) s o l

/-! ## The limbs of the key -/

theorem readLeNatAux_val_lt : ∀ (k : Nat) (s : ByteList) (shift acc : Nat), acc < shift →
    (readLeNatAux k s shift acc).val < shift * 256 ^ k
  | 0, s, shift, acc, h => by simp only [readLeNatAux, Nat.pow_zero, Nat.mul_one]; exact h
  | k + 1, .nil, shift, acc, h => by
    simp only [readLeNatAux]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  | k + 1, .cons b rest, shift, acc, h => by
    simp only [readLeNatAux]
    split
    · rename_i hb
      have hm : b * shift ≤ 255 * shift := Nat.mul_le_mul_right _ (by omega)
      have := readLeNatAux_val_lt k rest (shift * 256) (acc + b * shift) (by omega)
      calc _ < shift * 256 * 256 ^ k := this
        _ = shift * 256 ^ (k + 1) := by rw [Nat.pow_succ]; ring
    · exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

theorem readU16LE_lt (s : ByteList) : (readU16LE s).val < 2 ^ 16 := by
  have := readLeNatAux_val_lt 2 s 1 0 (by omega)
  simpa [readU16LE_eq_readLeNatAux] using this

theorem readU16Limb_lt (s : ByteList) : (readU16Limb s).val < 2 ^ 16 := by
  have := readLeNatAux_val_lt 2 s 1 0 (by omega)
  simpa [readU16Limb_eq_readLeNatAux] using this

theorem readU32Limb_lt (s : ByteList) : (readU32Limb s).val < 2 ^ 32 := by
  have := readLeNatAux_val_lt 4 s 1 0 (by omega)
  simpa [readU32Limb_eq_readLeNatAux] using this

theorem readU8_lt (s : ByteList) : (readU8 s).val < 256 := by
  have := readLeNatAux_val_lt 1 s 1 0 (by omega)
  simpa [readU8_eq_readLeNatAux] using this

theorem readU16Limb_limb (s : ByteList) : (readU16Limb s).limb = limb16 (readU16Limb s).val := by
  rw [readU16Limb_eq_readLeNatAux]; rfl

theorem readU32Limb_limb (s : ByteList) :
    (readU32Limb s).limb = u64BytesOfU32 (readU32Limb s).val := by
  rw [readU32Limb_eq_readLeNatAux]

theorem readNodeIdsN_len : ∀ (s : ByteList) (n : Nat), (readNodeIdsN s n).ok ≠ 0 →
    natListLen (readNodeIdsN s n).val = n
  | _, 0, _ => rfl
  | s, n + 1, h => by
    simp only [readNodeIdsN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, natListLen] at h ⊢
      rw [readNodeIdsN_len _ n h]
      omega

theorem lookupGroupsCount_le : ∀ (n rem k : Nat), lookupGroupsCount n rem k ≤ n
  | 0, _, _ => by simp [lookupGroupsCount]
  | n + 1, 0, k => by
    simp only [lookupGroupsCount]
    have := lookupGroupsCount_le n (k - 1) k
    omega
  | n + 1, rem + 1, k => by
    simp only [lookupGroupsCount]
    have := lookupGroupsCount_le n rem k
    omega

/-- The seven sizes of a circuit `readSysCircuit` collects as limbs, in the order of
`observe_shape`: constraint count, largest degree, fixed height, fixed width, main width,
lookup-trace width, lookup group size. -/
def shapeLimbsM (c : StarkWire.SysCircuit) : List U64Bytes :=
  [u64BytesOfU32 (natListLen c.zeros + c.stage2Width), limb16 c.maxDegree,
    u64BytesOfU32 c.prepHeight, limb16 c.prepWidth, limb16 c.mainWidth,
    u64BytesOfU32 c.stage2Width, u64BytesOfU32 c.lookupGroupSize]

/-- The ranges of the sizes `readSysCircuit` reads. -/
def ShapeBounds (c : StarkWire.SysCircuit) : Prop :=
  c.maxDegree < 2 ^ 16 ∧ c.prepHeight < 2 ^ 32 ∧ c.prepWidth < 2 ^ 16 ∧ c.mainWidth < 2 ^ 16 ∧
    natListLen c.zeros < 2 ^ 16 ∧ c.stage2Width ≤ 3 * 2 ^ 16 ∧ c.lookupGroupSize < 256

theorem readSysCircuit_limbs (s : ByteList) :
    (readSysCircuit s).ok ≠ 0 →
      u64ListToList (readSysCircuit s).limbs = shapeLimbsM (readSysCircuit s).val ∧
        ShapeBounds (readSysCircuit s).val := by
  unfold readSysCircuit
  dsimp only
  have b1 := readU16Limb_lt s
  have l1 := readU16Limb_limb s
  generalize readU16Limb s = rmw at b1 l1 ⊢
  have b2 := readU16Limb_lt rmw.rest
  have l2 := readU16Limb_limb rmw.rest
  generalize readU16Limb rmw.rest = rpw at b2 l2 ⊢
  have b3 := readU32Limb_lt rpw.rest
  have l3 := readU32Limb_limb rpw.rest
  generalize readU32Limb rpw.rest = rph at b3 l3 ⊢
  have b4 := readU16Limb_lt rph.rest
  have l4 := readU16Limb_limb rph.rest
  generalize readU16Limb rph.rest = rmd at b4 l4 ⊢
  have b5 := readU8_lt rmd.rest
  generalize readU8 rmd.rest = rk at b5 ⊢
  generalize readU16LE rk.rest = rnc
  generalize readU16LE rnc.rest = rlp
  generalize readSysNodesN rlp.rest rnc.val 0 = rnodes
  have b6 := readU16LE_lt rnodes.rest
  generalize readU16LE rnodes.rest = rzc at b6 ⊢
  have hz := readNodeIdsN_len rzc.rest rzc.val
  generalize readNodeIdsN rzc.rest rzc.val = rzeros at hz ⊢
  have b7 := readU16LE_lt rzeros.rest
  generalize readU16LE rzeros.rest = rlc at b7 ⊢
  generalize readSysLookupsN rlc.rest rlc.val = rlks
  split
  · intro h; exact absurd rfl h
  · split
    · intro h; exact absurd rfl h
    · rename_i hb
      intro _
      have hz' : natListLen rzeros.val = rzc.val := by
        apply hz
        intro h0
        apply hb
        simp [h0]
      refine ⟨?_, ?_⟩
      · simp only [u64ListToList, shapeLimbsM, l1, l2, l3, l4, hz']
      · refine ⟨b4, b3, b2, b1, by rw [hz']; exact b6, ?_, b5⟩
        have h1 := lookupGroupsCount_le rlc.val 0 rk.val
        dsimp only
        split <;> omega

theorem u64ListToList_append : ∀ (xs ys : U64List),
    u64ListToList (u64ListAppend xs ys) = u64ListToList xs ++ u64ListToList ys
  | .nil, ys => by simp [u64ListAppend, u64ListToList]
  | .cons x xs, ys => by
    simp [u64ListAppend, u64ListToList, u64ListToList_append xs ys]

theorem readSysCircuitsN_limbs : ∀ (s : ByteList) (n : Nat), (readSysCircuitsN s n).ok ≠ 0 →
    u64ListToList (readSysCircuitsN s n).limbs =
        (sysCircuitListToList (readSysCircuitsN s n).val).flatMap shapeLimbsM ∧
      (∀ c ∈ sysCircuitListToList (readSysCircuitsN s n).val, ShapeBounds c) ∧
      sysCircuitListLen (readSysCircuitsN s n).val = n
  | _, 0, _ => by
    simp [readSysCircuitsN, u64ListToList, sysCircuitListToList, sysCircuitListLen]
  | s, n + 1, h => by
    simp only [readSysCircuitsN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : (readSysCircuit s).ok ≠ 0 := by simpa using hc
      obtain ⟨l1, b1⟩ := readSysCircuit_limbs s hc'
      obtain ⟨l2, b2, n2⟩ := readSysCircuitsN_limbs _ n h
      refine ⟨?_, ?_, ?_⟩
      · rw [u64ListToList_append, l1, l2]
        simp [sysCircuitListToList]
      · intro c hcm
        simp only [sysCircuitListToList, List.mem_cons] at hcm
        rcases hcm with rfl | hcm
        · exact b1
        · exact b2 c hcm
      · simp only [sysCircuitListLen, n2]
        omega

/-- The parameter limbs `readSysParams` collects. -/
def paramsLimbsM (p : SysParams) : List U64Bytes :=
  [limb16 p.logBlowup, limb16 p.capHeight, limb16 p.logFinalPolyLen, limb16 p.maxLogArity,
    limb16 p.numQueries, limb16 p.commitPowBits, limb16 p.queryPowBits] ++
    u64ListToList (pinningSeedLimbs p.pinning)

/-- The ranges of the parameters `readSysParams` reads. -/
def ParamsBounds (p : SysParams) : Prop :=
  p.logBlowup < 2 ^ 16 ∧ p.capHeight < 2 ^ 16 ∧ p.logFinalPolyLen < 2 ^ 16 ∧
    p.maxLogArity < 2 ^ 16 ∧ p.numQueries < 2 ^ 16 ∧ p.commitPowBits < 2 ^ 16 ∧
    p.queryPowBits < 2 ^ 16

theorem readSysParams_limbs (s : ByteList) : (readSysParams s).ok ≠ 0 →
    u64ListToList (readSysParams s).limbs = paramsLimbsM (readSysParams s).val ∧
      ParamsBounds (readSysParams s).val := by
  unfold readSysParams
  dsimp only
  have b0 := readU16Limb_lt s
  have l0 := readU16Limb_limb s
  generalize readU16Limb s = r0 at b0 l0 ⊢
  have b1 := readU16Limb_lt r0.rest
  have l1 := readU16Limb_limb r0.rest
  generalize readU16Limb r0.rest = r1 at b1 l1 ⊢
  have b2 := readU16Limb_lt r1.rest
  have l2 := readU16Limb_limb r1.rest
  generalize readU16Limb r1.rest = r2 at b2 l2 ⊢
  have b3 := readU16Limb_lt r2.rest
  have l3 := readU16Limb_limb r2.rest
  generalize readU16Limb r2.rest = r3 at b3 l3 ⊢
  have b4 := readU16Limb_lt r3.rest
  have l4 := readU16Limb_limb r3.rest
  generalize readU16Limb r3.rest = r4 at b4 l4 ⊢
  have b5 := readU16Limb_lt r4.rest
  have l5 := readU16Limb_limb r4.rest
  generalize readU16Limb r4.rest = r5 at b5 l5 ⊢
  have b6 := readU16Limb_lt r5.rest
  have l6 := readU16Limb_limb r5.rest
  generalize readU16Limb r5.rest = r6 at b6 l6 ⊢
  generalize readU16LE r6.rest = r7
  intro h
  split_ifs at h ⊢ <;> first
    | exact absurd rfl h
    | exact ⟨by simp only [paramsLimbsM, l0, l1, l2, l3, l4, l5, l6, u64ListToList,
        List.cons_append, List.nil_append], b0, b1, b2, b3, b4, b5, b6⟩

/-- What `readSystem` collects as transcript limbs, given the key digest `D` it reads. -/
def KeyLimbs (D : DigestBytes) (r : ParseSysKey) : Prop :=
  r.ok = 1 →
    u64ListToList r.val.transcriptLimbs =
        [limbOf 3, limbOf 2, u64Zero, limbOf 1] ++ paramsLimbsM r.val.params ++
          [limbOf 3, limbOf 2, D.d0, D.d1, D.d2, D.d3,
            limb16 (sysCircuitListLen r.val.circuits)] ++
          (sysCircuitListToList r.val.circuits).flatMap shapeLimbsM ∧
      ParamsBounds r.val.params ∧ (∀ c ∈ sysCircuitListToList r.val.circuits, ShapeBounds c) ∧
      sysCircuitListLen r.val.circuits < 2 ^ 16

theorem readSystem_limbs (s : ByteList) :
    KeyLimbs (readDigest (readU16LE (readU16LE (readU16LE s).rest).rest).rest).val
      (readSystem s) := by
  unfold KeyLimbs readSystem
  dsimp only
  generalize readU16LE s = rProto
  generalize readU16LE rProto.rest = rExt
  generalize readU16LE rExt.rest = rBatch
  generalize readDigest rBatch.rest = rVk
  have hp := readSysParams_limbs rVk.rest
  generalize readSysParams rVk.rest = rParams at hp ⊢
  have bn := readU16Limb_lt rParams.rest
  have ln := readU16Limb_limb rParams.rest
  generalize readU16Limb rParams.rest = rn at bn ln ⊢
  have hc := readSysCircuitsN_limbs rn.rest rn.val
  generalize readSysCircuitsN rn.rest rn.val = rCircs at hc ⊢
  generalize readOptCommit rCircs.rest = rCommit
  generalize readOptIdxN rCommit.rest (match rCommit.val with
    | .noCommit => 0
    | .someCommit _ => 1) rn.val 0 = rIdxs
  split
  · intro h; simp at h
  · rename_i hc1
    split
    · intro h; simp at h
    · rename_i hc2
      split
      · intro h; simp at h
      · split
        · intro h; simp at h
        · intro _
          have hP : rParams.ok ≠ 0 := by
            intro h0; apply hc1; simp [h0]
          have hC : rCircs.ok ≠ 0 := by
            intro h0; apply hc2; simp [h0]
          obtain ⟨lp, bp⟩ := hp hP
          obtain ⟨lc, bc, nc⟩ := hc hC
          refine ⟨?_, bp, bc, by rw [nc]; exact bn⟩
          simp only [u64ListToList_append, u64ListToList, lp, lc, ln, nc, limbOf,
            List.cons_append, List.nil_append, List.append_assoc]

/-- `run key` decodes the key digest the mirror reads after the three `u16` header fields. -/
theorem readSystem_digest (b : ByteArray) {k : Key} (hk : run key b = some k) :
    (readDigest (readU16LE (readU16LE (readU16LE (ofBytes b.data.toList)).rest).rest).rest).val =
      digestBytesOf k.vkDigest := by
  generalize hbs : b.data.toList = bs
  have hk' : key bs = some (k, []) := by
    apply runList_some; rw [← hbs]; exact hk
  unfold key at hk'
  obtain ⟨ver, r1, hver, hk'⟩ := bind_some_inv hk'
  obtain ⟨_, r1', hv1, hk'⟩ := bind_some_inv hk'
  obtain ⟨ext, r2, hext, hk'⟩ := bind_some_inv hk'
  obtain ⟨_, r2', he2, hk'⟩ := bind_some_inv hk'
  obtain ⟨bat, r3, hbat, hk'⟩ := bind_some_inv hk'
  obtain ⟨_, r3', he3, hk'⟩ := bind_some_inv hk'
  have e1 : r1 = r1' := (ensure_some_inv hv1).2.symm
  have e2 : r2 = r2' := (ensure_some_inv he2).2.symm
  have e3 : r3 = r3' := (ensure_some_inv he3).2.symm
  rw [← e1] at hext
  rw [← e2] at hbat
  obtain ⟨vk, r4, hvk, hk'⟩ := bind_some_inv hk'
  rw [← e3] at hvk
  obtain ⟨params, r5, hparams, hk'⟩ := bind_some_inv hk'
  obtain ⟨n, r6, hn, hk'⟩ := bind_some_inv hk'
  obtain ⟨circuits, r7, hcircuits, hk'⟩ := bind_some_inv hk'
  obtain ⟨cm, r8, hcm, hk'⟩ := bind_some_inv hk'
  obtain ⟨idx, r9, hidx, hk'⟩ := bind_some_inv hk'
  cases pure_some_inv hk'
  have hd := readDigest_ofBytes r3
  rw [hvk] at hd
  obtain ⟨_, dval, _⟩ := hd
  simp only [readU16LE_of hver, readU16LE_of hext, readU16LE_of hbat]
  exact dval


/-! ## The key and the shape of the system as bytes -/

/-- The seven parameters of a key as `u64`s, then `1` if the key pins the stage-1 columns. -/
def paramsBytes (p : KeyParams) : List UInt8 :=
  encU64 p.logBlowup ++ encU64 p.capHeight ++ encU64 p.logFinalPolyLen ++
    encU64 p.maxLogArity ++ encU64 p.numQueries ++ encU64 p.commitPowBits ++
    encU64 p.queryPowBits ++ (if p.stage1Pinning then encU64 1 else [])

theorem pinningSeedLimbs_eq (b : Bool) :
    u64ListToList (pinningSeedLimbs (if b then 1 else 0)) = if b then [limbOf 1] else [] := by
  cases b <;> rfl

theorem paramsLimbs_bytes {m : SysParams} {p : KeyParams} (hrel : ParamsRel m p)
    (hb : ParamsBounds m) :
    (paramsLimbsM m).flatMap w8 = paramsBytes p ∧ AllValid (paramsLimbsM m) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hrel
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := hb
  have hpin : u64ListToList (pinningSeedLimbs m.pinning) =
      if p.stage1Pinning then [limbOf 1] else [] := by
    rw [e7, pinningSeedLimbs_eq]
  constructor
  · simp only [paramsLimbsM, hpin, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [w8_limb16 b0, w8_limb16 b1, w8_limb16 b2, w8_limb16 b3, w8_limb16 b4, w8_limb16 b5,
      w8_limb16 b6, e0, e1, e2, e3, e4, e5, e6]
    unfold paramsBytes
    cases hq : p.stage1Pinning
    · simp
    · simp [w8_limbOf]
  · simp only [paramsLimbsM, hpin]
    refine allValid_append (allValid_cons (valid_limb16 b0) (allValid_cons (valid_limb16 b1)
      (allValid_cons (valid_limb16 b2) (allValid_cons (valid_limb16 b3) (allValid_cons
      (valid_limb16 b4) (allValid_cons (valid_limb16 b5) (allValid_cons (valid_limb16 b6)
      allValid_nil))))))) ?_
    split
    · exact allValid_cons (valid_limbOf (by omega)) allValid_nil
    · exact allValid_nil

/-- The seven sizes `observe_shape` absorbs for a circuit of a key. -/
def shapeNats (c : KeyCircuit) : List Nat :=
  [c.constraintCount, c.maxConstraintDegree, c.preprocessedHeight, c.preprocessedWidth,
    c.mainWidth, c.stage2Width, c.lookupGroupSize]

theorem shapeLimbs_bytes {m : StarkWire.SysCircuit} {c : KeyCircuit} (hrel : CircuitRel m c)
    (hb : ShapeBounds m) :
    (shapeLimbsM m).flatMap w8 = (shapeNats c).flatMap encU64 ∧ AllValid (shapeLimbsM m) ∧
      ∀ x ∈ shapeNats c, x < 2 ^ 32 := by
  obtain ⟨hmw, hpw, hph, hmd, hk, -, -, hz, -, hs2⟩ := hrel
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  have hzl : natListLen m.zeros = c.graph.zeros.size := by
    rw [natListLen_eq, hz, Array.length_toList]
  have hcc : c.constraintCount = natListLen m.zeros + m.stage2Width := by
    rw [hzl, hs2]; rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [shapeLimbsM, shapeNats, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [w8_u64BytesOfU32 (by omega), w8_limb16 b1, w8_u64BytesOfU32 b2, w8_limb16 b3,
      w8_limb16 b4, w8_u64BytesOfU32 (by omega), w8_u64BytesOfU32 (by omega), hcc, hmd, hph,
      hpw, hmw, hk, hs2]
  · exact allValid_cons (validBytes_u64BytesOfU32 _) (allValid_cons (valid_limb16 b1)
      (allValid_cons (validBytes_u64BytesOfU32 _) (allValid_cons (valid_limb16 b3)
      (allValid_cons (valid_limb16 b4) (allValid_cons (validBytes_u64BytesOfU32 _)
      (allValid_cons (validBytes_u64BytesOfU32 _) allValid_nil))))))
  · intro x hx
    simp only [shapeNats, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem circuits_bytes : ∀ (ms : List StarkWire.SysCircuit) (cs : List KeyCircuit),
    LRel CircuitRel ms cs → (∀ m ∈ ms, ShapeBounds m) →
    (ms.flatMap shapeLimbsM).flatMap w8 = cs.flatMap (fun c => (shapeNats c).flatMap encU64) ∧
      AllValid (ms.flatMap shapeLimbsM) ∧ ∀ c ∈ cs, ∀ x ∈ shapeNats c, x < 2 ^ 32
  | [], [], _, _ => ⟨rfl, allValid_nil, fun _ h => by simp at h⟩
  | [], _ :: _, h, _ => by simp [LRel] at h
  | _ :: _, [], h, _ => by simp [LRel] at h
  | m :: ms, c :: cs, h, hb => by
    obtain ⟨e, v, bd⟩ := shapeLimbs_bytes h.1 (hb m (by simp))
    obtain ⟨e', v', bd'⟩ := circuits_bytes ms cs h.2 (fun x hx => hb x (by simp [hx]))
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.flatMap_append, e, e']
    · simp only [List.flatMap_cons]
      exact allValid_append v v'
    · intro c' hc'
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · exact bd
      · exact bd' c' hc'

/-- The tag `multi-stark/v6`. -/
def tagBytes : List UInt8 := [109, 117, 108, 116, 105, 45, 115, 116, 97, 114, 107, 47, 118, 54]

theorem tagOnto (L : List UInt8) : v6SeedTagOnto (ofUInt8List L) = ofUInt8List (tagBytes ++ L) :=
  rfl

theorem v6Seed_toList (p : KeyParams) :
    (v6Seed p).data.toList =
      tagBytes ++ encU64 3 ++ encU64 2 ++ encU64 0 ++ encU64 1 ++ paramsBytes p := by
  have ht : "multi-stark/v6".toUTF8.data.toList = tagBytes := by decide
  simp only [v6Seed, ByteArray.data_append, Array.toList_append, ht, paramsBytes,
    List.append_assoc]

theorem v6BatchInit_spec (k : Key) :
    (v6BatchInit k).input.data.toList =
        (v6Seed k.params).data.toList ++ encU64 3 ++ encU64 2 ++ k.vkDigest.toBytes.data.toList ∧
      (v6BatchInit k).output = [] ∧ (v6BatchInit k).exhausted = false := by
  unfold v6BatchInit
  rw [observeAll_v6]
  refine ⟨?_, rfl, rfl⟩
  simp only [ChallengerState.observeBytes, ChallengerState.new, ByteArray.data_append,
    Array.toList_append, obs3ListBytes_toList, List.flatMap_nil,
    List.append_nil, obs3Bytes_observeNat (show 3 < 2 ^ 32 by omega),
    obs3Bytes_observeNat (show 2 < 2 ^ 32 by omega), obs3Bytes_digest,
    List.flatMap_cons, List.append_assoc]

theorem shapeMessage_bytes {sys : System Goldilocks Digest} {k : Key}
    (hs : sys.circuits = k.circuits.map KeyCircuit.toCircuit) (hn : k.circuits.size < 2 ^ 32)
    (hb : ∀ c ∈ k.circuits.toList, ∀ x ∈ shapeNats c, x < 2 ^ 32) :
    (obs3ListBytes (shapeMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList =
      encU64 k.circuits.size ++ k.circuits.toList.flatMap fun c => (shapeNats c).flatMap encU64 := by
  unfold shapeMessage
  rw [obs3ListBytes_cons, obs3ListBytes_flatMap, hs, Array.size_map, obs3Bytes_observeNat (by
    simpa using hn), Array.toList_map, List.flatMap_map]
  congr 1
  apply flatMap_congr_mem
  intro c hc
  have hcb := hb c hc
  simp only [shapeNats, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hcb
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := hcb
  simp only [obs3ListBytes_toList, List.flatMap_nil, List.append_nil,
    KeyCircuit.toCircuit, shapeNats, List.flatMap_cons, obs3Bytes_observeNat c0,
    obs3Bytes_observeNat c1, obs3Bytes_observeNat c2, obs3Bytes_observeNat c3,
    obs3Bytes_observeNat c4, obs3Bytes_observeNat c5, obs3Bytes_observeNat c6]

/-- **The mirror's key limbs are CertiFRI's key transcript.** When the mirror accepts the key
bytes `b` and CertiFRI's raw decoder decodes them to `k`, the tag and the limbs the mirror
absorbs first (`SysKey.transcriptLimbs`) are the bytes of `v6BatchInit k` (the seed, the
extension degree, the modulus tag and the key digest) followed by those of `shapeMessage`, the
part of `batchFirstMessage` that comes first. -/
theorem readSystem_transcript (b : ByteArray) {k : Key} (hk : run key b = some k)
    (h : (readSystem (ofBytes b.data.toList)).ok = 1) {sys : System Goldilocks Digest}
    (hs : sys.circuits = k.circuits.map KeyCircuit.toCircuit) (L : List UInt8) :
    v6SeedTagOnto (u64ListOnto (readSystem (ofBytes b.data.toList)).val.transcriptLimbs
        (ofUInt8List L)) =
      ofUInt8List ((v6BatchInit k).input.data.toList ++
        (obs3ListBytes (shapeMessage sys :
          List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L) := by
  obtain ⟨hpr, hcr, -, -⟩ := readSystem_key b hk h
  have hl := readSystem_limbs (ofBytes b.data.toList) h
  rw [readSystem_digest b hk] at hl
  obtain ⟨hlimbs, bp, bc, bn⟩ := hl
  generalize (readSystem (ofBytes b.data.toList)).val = m at hpr hcr hlimbs bp bc bn ⊢
  have hn : sysCircuitListLen m.circuits = k.circuits.size := by
    rw [sysCircuitListLen_eq, hcr.length_eq, Array.length_toList]
  obtain ⟨pe, pv⟩ := paramsLimbs_bytes hpr bp
  obtain ⟨ce, cv, cb⟩ := circuits_bytes _ _ hcr bc
  obtain ⟨v0, v1, v2, v3⟩ := valid_digest k.vkDigest
  have bn' : k.circuits.size < 2 ^ 16 := hn ▸ bn
  have hv : AllValid (u64ListToList m.transcriptLimbs) := by
    rw [hlimbs]
    exact allValid_append (allValid_append (allValid_append
      (allValid_cons (valid_limbOf (by omega)) (allValid_cons (valid_limbOf (by omega))
        (allValid_cons validU64Bytes_u64Zero (allValid_cons (valid_limbOf (by omega))
          allValid_nil)))) pv)
      (allValid_cons (valid_limbOf (by omega)) (allValid_cons (valid_limbOf (by omega))
        (allValid_cons v0 (allValid_cons v1 (allValid_cons v2 (allValid_cons v3
          (allValid_cons (valid_limb16 bn) allValid_nil)))))))) cv
  rw [onto_list _ _ hv, tagOnto, (v6BatchInit_spec k).1, v6Seed_toList,
    shapeMessage_bytes hs (by rw [← hn]; omega) cb, hlimbs]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, pe, ce,
    w8_limbOf (show 3 < 256 by omega), w8_limbOf (show 2 < 256 by omega),
    w8_limbOf (show 1 < 256 by omega), w8_u64Zero, w8_limb16 bn', hn, List.append_assoc,
    digest_w8]

/-! ## The preamble of a batch -/

/-- What `batchFirstMessage` absorbs for one header. -/
def headerObs (h : Stark.ShardHeader Goldilocks Digest) :
    List (Observation Goldilocks GoldilocksExt3 Digest) :=
  activeMessage h.active ++ [.digest h.stage1Commit]
    ++ observeNat h.logDegrees.size :: h.logDegrees.toList.map observeNat
    ++ claimsMessage h.claims

/-- What `batchFirstMessage` absorbs for one message. -/
def messageObs (m : Stark.BatchMessage Goldilocks) :
    List (Observation Goldilocks GoldilocksExt3 Digest) :=
  observeNat m.args.size :: m.args.toList.map .base ++ [.base m.multiplicity]

/-- What `batchFirstMessage` absorbs after the shape and the fixed commitment. -/
def preambleObs (pre : BatchPreamble Goldilocks Digest) :
    List (Observation Goldilocks GoldilocksExt3 Digest) :=
  observeNat pre.headers.size :: pre.headers.toList.flatMap headerObs
    ++ observeNat pre.messages.size :: pre.messages.toList.flatMap messageObs

theorem batchFirstMessage_eq (sys : System Goldilocks Digest)
    (pre : BatchPreamble Goldilocks Digest) :
    (batchFirstMessage sys pre : List (Observation Goldilocks GoldilocksExt3 Digest)) =
      shapeMessage sys ++ fixedMessage sys ++ preambleObs pre := by
  unfold batchFirstMessage preambleObs headerObs messageObs
  simp only [List.append_assoc]

/-- The lengths and bytes of a decoded header: log heights are bytes, claim words are words of
bytes, and every length is below `2 ^ 32`. -/
def HeaderB (h : StarkWire.ShardHeader) : Prop :=
  (∀ ld ∈ natListToList h.logDegrees, ld < 256) ∧ natListLen h.logDegrees < 2 ^ 32 ∧
    u64ListListLen h.claims < 2 ^ 32 ∧
    ∀ c ∈ u64ListListToList h.claims, u64ListLen c < 2 ^ 32 ∧ WordsB c

/-- A decoded message has words of bytes and fewer than `2 ^ 32` arguments. -/
def MessageB (m : StarkWire.BatchMessage) : Prop := MsgB m ∧ u64ListLen m.args < 2 ^ 32

/-- The decoded headers and messages of a batch meet `HeaderB` and `MessageB`, and there are
fewer than `2 ^ 32` of each. -/
def PreambleB (hs : ShardHeaderList) (ms : BatchMessageList) : Prop :=
  shardHeaderListLen hs < 2 ^ 32 ∧ batchMessageListLen ms < 2 ^ 32 ∧
    (∀ h ∈ shardHeaderListToList hs, HeaderB h) ∧ ∀ m ∈ batchMessageListToList ms, MessageB m

theorem lrel_eq : ∀ {as bs : List Nat}, LRel Eq as bs → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [LRel] at h
  | _ :: _, [], h => by simp [LRel] at h
  | a :: as, b :: bs, h => by rw [h.1, lrel_eq h.2]

theorem lrel_forall {α β : Type} {R : α → β → Prop} {P : α → Prop} {Q : β → Prop}
    (hRQ : ∀ a b, R a b → P a → Q b) :
    ∀ {as : List α} {bs : List β}, LRel R as bs → (∀ a ∈ as, P a) → ∀ b ∈ bs, Q b
  | [], [], _, _, b, hb => by simp at hb
  | [], _ :: _, h, _, _, _ => by simp [LRel] at h
  | _ :: _, [], h, _, _, _ => by simp [LRel] at h
  | a :: as, b' :: bs, h, hP, b, hb => by
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hRQ a b h.1 (hP a (by simp))
    · exact lrel_forall hRQ h.2 (fun x hx => hP x (by simp [hx])) b hb

theorem activeOnto_cons (x : Nat) (rest : NatList) (t : ByteList) :
    activeOnto (.cons x rest) t = u64BytesOnto (byteWord x) (activeOnto rest t) := rfl

theorem logDegreesOnto_cons (x : Nat) (rest : NatList) (t : ByteList) :
    logDegreesOnto (.cons x rest) t = u64BytesOnto (byteWord x) (logDegreesOnto rest t) := rfl

theorem onto_active : ∀ (l : NatList) (bs : List Bool) (L : List UInt8),
    LRel BitRel (natListToList l) bs →
    activeOnto l (ofUInt8List L) =
      ofUInt8List ((bs.flatMap fun b => encU64 (if b then 1 else 0)) ++ L)
  | .nil, [], L, _ => by simp [activeOnto]
  | .nil, _ :: _, _, h => by simp [natListToList, LRel] at h
  | .cons _ _, [], _, h => by simp [natListToList, LRel] at h
  | .cons x rest, b :: bs, L, h => by
    simp only [natListToList, LRel, BitRel] at h
    obtain ⟨hx, hr⟩ := h
    subst hx
    rw [activeOnto_cons, List.flatMap_cons, List.append_assoc, onto_active rest bs L hr,
      onto_w8 (valid_byteWord _), w8_byteWord (by split <;> omega)]

theorem activeMessage_bytes (a : Array Bool) :
    (obs3ListBytes (activeMessage a :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList =
      a.toList.flatMap fun b => encU64 (if b then 1 else 0) := by
  unfold activeMessage
  rw [obs3ListBytes_toList, List.flatMap_map]
  apply flatMap_congr_mem
  intro b _
  rw [obs3Bytes_base]
  cases b <;> rfl

theorem onto_logDegrees : ∀ (l : NatList) (ns : List Nat) (L : List UInt8),
    LRel Eq (natListToList l) ns → (∀ x ∈ natListToList l, x < 256) →
    logDegreesOnto l (ofUInt8List L) = ofUInt8List ((ns.flatMap encU64) ++ L)
  | .nil, [], L, _, _ => by simp [logDegreesOnto]
  | .nil, _ :: _, _, h, _ => by simp [natListToList, LRel] at h
  | .cons _ _, [], _, h, _ => by simp [natListToList, LRel] at h
  | .cons x rest, n :: ns, L, h, hb => by
    simp only [natListToList, LRel] at h
    obtain ⟨hx, hr⟩ := h
    subst hx
    have hx : x < 256 := hb x (by simp [natListToList])
    rw [logDegreesOnto_cons, List.flatMap_cons, List.append_assoc,
      onto_logDegrees rest ns L hr (fun y hy => hb y (by simp [natListToList, hy])),
      onto_w8 (valid_byteWord _), w8_byteWord hx]

theorem obs3ListBytes_nats (ns : List Nat) (h : ∀ x ∈ ns, x < 2 ^ 32) :
    (obs3ListBytes (ns.map observeNat :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList = ns.flatMap encU64 := by
  rw [obs3ListBytes_toList, List.flatMap_map]
  exact flatMap_congr_mem fun x hx => obs3Bytes_observeNat (h x hx)

theorem onto_claimsEach : ∀ (cs : U64ListList) (as : List (Array Goldilocks)) (L : List UInt8),
    LRel WordsRel (u64ListListToList cs) as →
    (∀ c ∈ u64ListListToList cs, u64ListLen c < 2 ^ 32 ∧ WordsB c) →
    claimsOntoEach cs (ofUInt8List L) =
      ofUInt8List ((as.flatMap fun a =>
        encU64 a.size ++ a.toList.flatMap fun x => encU64 x.toNat) ++ L)
  | .nil, [], L, _, _ => by simp [claimsOntoEach]
  | .nil, _ :: _, _, h, _ => by simp [u64ListListToList, LRel] at h
  | .cons _ _, [], _, h, _ => by simp [u64ListListToList, LRel] at h
  | .cons c rest, a :: as, L, h, hb => by
    simp only [u64ListListToList, LRel] at h
    have hc := hb c (by simp [u64ListListToList])
    simp only [claimsOntoEach, List.flatMap_cons, List.append_assoc]
    rw [onto_claimsEach rest as L h.2 (fun y hy => hb y (by simp [u64ListListToList, hy])),
      onto_words c a.toList _ h.1 hc.2, onto_count hc.1, u64ListLen_eq, h.1.length_eq,
      Array.length_toList]

theorem claimsMessage_bytes (cl : Array (Array Goldilocks)) (hn : cl.size < 2 ^ 32)
    (hc : ∀ c ∈ cl.toList, c.size < 2 ^ 32) :
    (obs3ListBytes (claimsMessage cl :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList =
      encU64 cl.size ++ cl.toList.flatMap fun a =>
        encU64 a.size ++ a.toList.flatMap fun x => encU64 x.toNat := by
  unfold claimsMessage
  rw [obs3ListBytes_cons, obs3Bytes_observeNat hn, obs3ListBytes_flatMap]
  congr 1
  apply flatMap_congr_mem
  intro a ha
  rw [obs3ListBytes_cons, obs3Bytes_observeNat (hc a ha), obs3ListBytes_base]

theorem obs3ListBytes_nil :
    (obs3ListBytes ([] : List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList = [] :=
  rfl

theorem onto_header {h : StarkWire.ShardHeader} {a : Stark.ShardHeader Goldilocks Digest}
    (hrel : HeaderRel h a) (hb : HeaderB h) (L : List UInt8) :
    headerOnto h (ofUInt8List L) =
      ofUInt8List ((obs3ListBytes (headerObs a)).data.toList ++ L) := by
  obtain ⟨hact, hcap, hld, hcl⟩ := hrel
  obtain ⟨hldb, hldn, hcn, hcb⟩ := hb
  have hlde : natListToList h.logDegrees = a.logDegrees.toList := lrel_eq hld
  have hlds : natListLen h.logDegrees = a.logDegrees.size := by
    rw [natListLen_eq, hlde, Array.length_toList]
  have hcs : u64ListListLen h.claims = a.claims.size := by
    rw [u64ListListLen_eq, hcl.length_eq, Array.length_toList]
  have hcsz : ∀ c ∈ a.claims.toList, c.size < 2 ^ 32 :=
    lrel_forall (P := fun c => u64ListLen c < 2 ^ 32 ∧ WordsB c)
      (fun x y (hxy : WordsRel x y) hP => by
        rw [← Array.length_toList, ← hxy.length_eq, ← u64ListLen_eq]; exact hP.1) hcl hcb
  have hldsz : ∀ x ∈ a.logDegrees.toList, x < 2 ^ 32 := by
    intro x hx; rw [← hlde] at hx; have := hldb x hx; omega
  unfold headerObs
  simp only [obs3ListBytes_append, obs3ListBytes_cons, obs3ListBytes_nil, activeMessage_bytes,
    obs3Bytes_digest, obs3Bytes_observeNat (show a.logDegrees.size < 2 ^ 32 by omega),
    obs3ListBytes_nats _ hldsz, claimsMessage_bytes _ (show a.claims.size < 2 ^ 32 by omega) hcsz,
    List.append_nil]
  unfold headerOnto claimsOnto
  rw [onto_claimsEach _ _ _ hcl hcb, onto_count (n := u64ListListLen h.claims) hcn,
    onto_logDegrees _ _ _ hld hldb, onto_count (n := natListLen h.logDegrees) hldn, hcap,
    show ∀ t, capOnto (.cons (digestBytesOf a.stage1Commit) .nil) t =
      digestBytesOnto (digestBytesOf a.stage1Commit) t from fun _ => rfl,
    onto_digest, onto_active _ _ _ hact, hcs, hlds]
  simp only [List.append_assoc]

theorem onto_headers : ∀ (hs : ShardHeaderList) (as : List (Stark.ShardHeader Goldilocks Digest))
    (L : List UInt8), LRel HeaderRel (shardHeaderListToList hs) as →
    (∀ h ∈ shardHeaderListToList hs, HeaderB h) →
    headersOnto hs (ofUInt8List L) =
      ofUInt8List ((as.flatMap fun a => (obs3ListBytes (headerObs a)).data.toList) ++ L)
  | .nil, [], L, _, _ => by simp [headersOnto]
  | .nil, _ :: _, _, h, _ => by simp [shardHeaderListToList, LRel] at h
  | .cons _ _, [], _, h, _ => by simp [shardHeaderListToList, LRel] at h
  | .cons x rest, a :: as, L, h, hb => by
    simp only [shardHeaderListToList, LRel] at h
    simp only [headersOnto, List.flatMap_cons, List.append_assoc]
    rw [onto_headers rest as L h.2 (fun y hy => hb y (by simp [shardHeaderListToList, hy])),
      onto_header h.1 (hb x (by simp [shardHeaderListToList]))]

theorem messageObs_bytes (m : Stark.BatchMessage Goldilocks) (hn : m.args.size < 2 ^ 32) :
    (obs3ListBytes (messageObs m)).data.toList =
      encU64 m.args.size ++ m.args.toList.flatMap (fun x => encU64 x.toNat) ++
        encU64 m.multiplicity.toNat := by
  unfold messageObs
  simp only [obs3ListBytes_append, obs3ListBytes_cons, obs3ListBytes_nil, obs3Bytes_observeNat hn,
    obs3ListBytes_base, obs3Bytes_base, List.append_nil, List.cons_append]
  rw [List.append_assoc]

theorem onto_messagesEach : ∀ (ms : BatchMessageList) (as : List (Stark.BatchMessage Goldilocks))
    (L : List UInt8), LRel MessageRel (batchMessageListToList ms) as →
    (∀ m ∈ batchMessageListToList ms, MessageB m) →
    messagesOntoEach ms (ofUInt8List L) =
      ofUInt8List ((as.flatMap fun a => (obs3ListBytes (messageObs a)).data.toList) ++ L)
  | .nil, [], L, _, _ => by simp [messagesOntoEach]
  | .nil, _ :: _, _, h, _ => by simp [batchMessageListToList, LRel] at h
  | .cons _ _, [], _, h, _ => by simp [batchMessageListToList, LRel] at h
  | .cons x rest, a :: as, L, h, hb => by
    simp only [batchMessageListToList, LRel] at h
    obtain ⟨⟨hw, hmul⟩, hr⟩ := h
    obtain ⟨⟨bmul, bw⟩, blen⟩ := hb x (by simp [batchMessageListToList])
    have hsz : u64ListLen x.args = a.args.size := by
      rw [u64ListLen_eq, hw.length_eq, Array.length_toList]
    simp only [messagesOntoEach, List.flatMap_cons, List.append_assoc]
    rw [onto_messagesEach rest as L hr (fun y hy => hb y (by simp [batchMessageListToList, hy])),
      onto_w8 bmul, w8_of_byteW bmul, show u64Val x.multiplicity = a.multiplicity.toNat from hmul,
      onto_words _ _ _ hw bw, onto_count blen, hsz, messageObs_bytes a (by omega)]
    simp only [List.append_assoc]

theorem onto_preamble {hs : ShardHeaderList} {ms : BatchMessageList}
    {pre : BatchPreamble Goldilocks Digest}
    (hh : LRel HeaderRel (shardHeaderListToList hs) pre.headers.toList)
    (hm : LRel MessageRel (batchMessageListToList ms) pre.messages.toList)
    (hb : PreambleB hs ms) (L : List UInt8) :
    countOnto (shardHeaderListLen hs) (headersOnto hs (messagesOnto ms (ofUInt8List L))) =
      ofUInt8List ((obs3ListBytes (preambleObs pre)).data.toList ++ L) := by
  obtain ⟨hhn, hmn, hhb, hmb⟩ := hb
  have hhs : shardHeaderListLen hs = pre.headers.size := by
    rw [shardHeaderListLen_eq, hh.length_eq, Array.length_toList]
  have hms : batchMessageListLen ms = pre.messages.size := by
    rw [batchMessageListLen_eq, hm.length_eq, Array.length_toList]
  unfold messagesOnto preambleObs
  rw [onto_messagesEach _ _ _ hm hmb, onto_count hmn, onto_headers _ _ _ hh hhb, onto_count hhn,
    hhs, hms]
  simp only [obs3ListBytes_append, obs3ListBytes_cons, obs3ListBytes_flatMap,
    obs3Bytes_observeNat (show pre.headers.size < 2 ^ 32 by omega),
    obs3Bytes_observeNat (show pre.messages.size < 2 ^ 32 by omega), List.append_assoc]

/-! ## The fixed commitment -/

theorem pinnedSystem_spec {k : Key} {sys : System Goldilocks Digest}
    (hs : k.toPinnedSystem = some sys) :
    sys.circuits = k.circuits.map KeyCircuit.toCircuit ∧
      ((k.preprocessedCommit = none ∧ sys.preprocessedCommit = none) ∨
        ∃ cap d, k.preprocessedCommit = some cap ∧ cap.toList = [d] ∧
          sys.preprocessedCommit = some d) := by
  unfold Key.toPinnedSystem at hs
  split at hs
  · unfold Key.buildSystem at hs
    split at hs
    · simp at hs
    · dsimp only at hs
      obtain ⟨commit, hc, rfl⟩ := Option.map_eq_some_iff.mp hs
      refine ⟨rfl, ?_⟩
      revert hc
      cases hp : k.preprocessedCommit with
      | none =>
        intro hc
        simp only [Option.some.injEq] at hc
        subst hc
        exact Or.inl ⟨rfl, rfl⟩
      | some cap =>
        intro hc
        dsimp only at hc
        split at hc
        · rename_i d hd
          simp only [Option.some.injEq] at hc
          subst hc
          exact Or.inr ⟨cap, d, rfl, hd, rfl⟩
        · simp at hc
  · simp at hs

theorem onto_fixed {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : CommitRel m.prepCommit k.preprocessedCommit) (hs : k.toPinnedSystem = some sys)
    (L : List UInt8) :
    capOnto (optCommitCap m.prepCommit) (ofUInt8List L) =
      ofUInt8List ((obs3ListBytes (fixedMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L) := by
  rcases (pinnedSystem_spec hs).2 with ⟨hk, hsys⟩ | ⟨cap, d, hk, hcap, hsys⟩
  · rw [hk] at hrel
    cases hm : m.prepCommit with
    | noCommit => simp [optCommitCap, capOnto, fixedMessage, hsys, obs3ListBytes_nil]
    | someCommit c => rw [hm] at hrel; exact hrel.elim
  · rw [hk] at hrel
    cases hm : m.prepCommit with
    | noCommit => rw [hm] at hrel; exact hrel.elim
    | someCommit c =>
      rw [hm] at hrel
      simp only [CommitRel, hcap] at hrel
      cases c with
      | nil => simp [digestBytesListToList, LRel] at hrel
      | cons x rest =>
        cases rest with
        | cons _ _ => simp [digestBytesListToList, LRel] at hrel
        | nil =>
          simp only [digestBytesListToList, LRel, DigestRel, and_true] at hrel
          subst hrel
          simp only [optCommitCap, capOnto, fixedMessage, hsys, obs3ListBytes_cons,
            obs3ListBytes_nil, obs3Bytes_digest, List.append_nil]
          exact onto_digest d L

/-! ## Readers of the preamble -/

theorem readCount_lt (s : ByteList) : (readCount s).val < 2 ^ 32 := by
  obtain ⟨h0, h1, h2, h3, -, -, -, -⟩ := byteW_readU64LE s
  unfold readCount
  dsimp only
  repeat' split
  all_goals dsimp only
  all_goals omega

theorem readU8VecN_spec : ∀ (s : ByteList) (n : Nat), (readU8VecN s n).ok ≠ 0 →
    natListLen (readU8VecN s n).val = n ∧ ∀ x ∈ natListToList (readU8VecN s n).val, x < 256
  | _, 0, _ => by simp [readU8VecN, natListLen, natListToList]
  | s, n + 1, h => by
    simp only [readU8VecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hx⟩ := readU8VecN_spec _ n h
      refine ⟨by simp only [natListLen, hl]; omega, ?_⟩
      intro x hx'
      simp only [natListToList, List.mem_cons] at hx'
      rcases hx' with rfl | hx'
      · exact readU8_lt s
      · exact hx x hx'

theorem readU8Vec_spec (s : ByteList) (h : (readU8Vec s).ok ≠ 0) :
    natListLen (readU8Vec s).val < 2 ^ 32 ∧ ∀ x ∈ natListToList (readU8Vec s).val, x < 256 := by
  simp only [readU8Vec] at h ⊢
  split at h
  · exact absurd rfl h
  · rename_i hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨hl, hx⟩ := readU8VecN_spec _ _ h
    exact ⟨by rw [hl]; exact readCount_lt s, hx⟩

theorem readU64VecN_len : ∀ (s : ByteList) (n : Nat), (readU64VecN s n).ok ≠ 0 →
    u64ListLen (readU64VecN s n).val = n
  | _, 0, _ => rfl
  | s, n + 1, h => by
    simp only [readU64VecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, u64ListLen] at h ⊢
      rw [readU64VecN_len _ n h]
      omega

theorem readU64Vec_spec (s : ByteList) (h : (readU64Vec s).ok ≠ 0) :
    u64ListLen (readU64Vec s).val < 2 ^ 32 ∧ WordsB (readU64Vec s).val := by
  refine ⟨?_, readU64Vec_bytes s⟩
  simp only [readU64Vec] at h ⊢
  split at h
  · exact absurd rfl h
  · rename_i hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [readU64VecN_len _ _ h]
    exact readCount_lt s

theorem readU64VecVecN_spec : ∀ (s : ByteList) (n : Nat), (readU64VecVecN s n).ok ≠ 0 →
    u64ListListLen (readU64VecVecN s n).val = n ∧
      ∀ c ∈ u64ListListToList (readU64VecVecN s n).val, u64ListLen c < 2 ^ 32 ∧ WordsB c
  | _, 0, _ => by simp [readU64VecVecN, u64ListListLen, u64ListListToList]
  | s, n + 1, h => by
    simp only [readU64VecVecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hx⟩ := readU64VecVecN_spec _ n h
      refine ⟨by simp only [u64ListListLen, hl]; omega, ?_⟩
      intro c hc'
      simp only [u64ListListToList, List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · exact readU64Vec_spec s (by simpa using hc)
      · exact hx c hc'

theorem readU64VecVec_spec (s : ByteList) (h : (readU64VecVec s).ok ≠ 0) :
    u64ListListLen (readU64VecVec s).val < 2 ^ 32 ∧
      ∀ c ∈ u64ListListToList (readU64VecVec s).val, u64ListLen c < 2 ^ 32 ∧ WordsB c := by
  simp only [readU64VecVec] at h ⊢
  split at h
  · exact absurd rfl h
  · rename_i hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨hl, hx⟩ := readU64VecVecN_spec _ _ h
    exact ⟨by rw [hl]; exact readCount_lt s, hx⟩

theorem readShardHeader_spec (s : ByteList) :
    (readShardHeader s).ok ≠ 0 → HeaderB (readShardHeader s).val := by
  unfold readShardHeader
  dsimp only
  generalize readU8Vec s = r0
  generalize readMerkleCap r0.rest = r1
  have s2 := readU8Vec_spec r1.rest
  generalize readU8Vec r1.rest = r2 at s2 ⊢
  have s3 := readU64VecVec_spec r2.rest
  generalize readU64VecVec r2.rest = r3 at s3 ⊢
  split
  · intro h; exact absurd rfl h
  split
  · intro h; exact absurd rfl h
  split
  · intro h; exact absurd rfl h
  rename_i h2
  split
  · intro h; exact absurd rfl h
  rename_i h3
  split
  · intro h; exact absurd rfl h
  intro _
  obtain ⟨l2, b2⟩ := s2 (by simpa using h2)
  obtain ⟨l3, b3⟩ := s3 (by simpa using h3)
  exact ⟨b2, l2, l3, b3⟩

theorem readShardHeaderVecN_spec : ∀ (s : ByteList) (n : Nat), (readShardHeaderVecN s n).ok ≠ 0 →
    shardHeaderListLen (readShardHeaderVecN s n).val = n ∧
      ∀ h ∈ shardHeaderListToList (readShardHeaderVecN s n).val, HeaderB h
  | _, 0, _ => by simp [readShardHeaderVecN, shardHeaderListLen, shardHeaderListToList]
  | s, n + 1, h => by
    simp only [readShardHeaderVecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hx⟩ := readShardHeaderVecN_spec _ n h
      refine ⟨by simp only [shardHeaderListLen, hl]; omega, ?_⟩
      intro c hc'
      simp only [shardHeaderListToList, List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · exact readShardHeader_spec s (by simpa using hc)
      · exact hx c hc'

theorem readBatchMessage_len (s : ByteList) (h : (readBatchMessage s).ok ≠ 0) :
    u64ListLen (readBatchMessage s).val.args < 2 ^ 32 := by
  revert h
  unfold readBatchMessage
  dsimp only
  have hv := readU64Vec_spec s
  generalize readU64Vec s = r0 at hv ⊢
  generalize readU64LE r0.rest = r1
  split
  · intro h; exact absurd rfl h
  rename_i h0
  split
  · intro h; exact absurd rfl h
  intro _
  exact (hv (fun h' => h0 (by simp [h']))).1

theorem readBatchMessageVecN_spec : ∀ (s : ByteList) (n : Nat),
    (readBatchMessageVecN s n).ok ≠ 0 →
    batchMessageListLen (readBatchMessageVecN s n).val = n ∧
      ∀ m ∈ batchMessageListToList (readBatchMessageVecN s n).val, MessageB m
  | _, 0, _ => by simp [readBatchMessageVecN, batchMessageListLen, batchMessageListToList]
  | s, n + 1, h => by
    simp only [readBatchMessageVecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hx⟩ := readBatchMessageVecN_spec _ n h
      refine ⟨by simp only [batchMessageListLen, hl]; omega, ?_⟩
      intro c hc'
      simp only [batchMessageListToList, List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · exact ⟨readBatchMessage_bytes s, readBatchMessage_len s (by simpa using hc)⟩
      · exact hx c hc'

theorem readShardHeaderVec_spec (s : ByteList) (h : (readShardHeaderVec s).ok ≠ 0) :
    shardHeaderListLen (readShardHeaderVec s).val < 2 ^ 32 ∧
      ∀ x ∈ shardHeaderListToList (readShardHeaderVec s).val, HeaderB x := by
  simp only [readShardHeaderVec] at h ⊢
  split at h
  · exact absurd rfl h
  · rename_i hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨hl, hx⟩ := readShardHeaderVecN_spec _ _ h
    exact ⟨by rw [hl]; exact readCount_lt s, hx⟩

theorem readBatchMessageVec_spec (s : ByteList) (h : (readBatchMessageVec s).ok ≠ 0) :
    batchMessageListLen (readBatchMessageVec s).val < 2 ^ 32 ∧
      ∀ x ∈ batchMessageListToList (readBatchMessageVec s).val, MessageB x := by
  simp only [readBatchMessageVec] at h ⊢
  split at h
  · exact absurd rfl h
  · rename_i hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨hl, hx⟩ := readBatchMessageVecN_spec _ _ h
    exact ⟨by rw [hl]; exact readCount_lt s, hx⟩

/-- **The preamble the mirror decodes meets `PreambleB`.** -/
theorem readBatchProof_preambleB (pinning : Nat) (s : ByteList)
    (h : (readBatchProof pinning s).ok = 1) :
    PreambleB (readBatchProof pinning s).val.headers (readBatchProof pinning s).val.messages := by
  revert h
  unfold readBatchProof
  dsimp only
  have h0s := readShardHeaderVec_spec s
  generalize readShardHeaderVec s = r0 at h0s ⊢
  have h1s := readBatchMessageVec_spec r0.rest
  generalize readBatchMessageVec r0.rest = r1 at h1s ⊢
  generalize readShardProofVec r1.rest = r2
  generalize readPinnedValues pinning r2.rest = r3
  split
  · intro h; simp at h
  rename_i h0
  split
  · intro h; simp at h
  rename_i h1
  split
  · intro h; simp at h
  split
  · intro h; simp at h
  split
  · intro h; simp at h
  intro _
  obtain ⟨l0, b0⟩ := h0s (by simpa using h0)
  obtain ⟨l1, b1⟩ := h1s (by simpa using h1)
  exact ⟨l0, l1, b0, b1⟩

/-! ## Challenger states -/

theorem rel_bytes {st : CompressWrapPure.ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel st s) : s.input.data.toList = byteListToUInt8List st.input := by
  rw [hrel.inputEq]
  simp [byteListToByteArray]

theorem rel_size {st : CompressWrapPure.ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel st s) : s.input.size = byteListLen st.input := by
  rw [← byteListToUInt8List_length, ← rel_bytes hrel, ByteArray.size, Array.length_toList]

/-- A CertiFRI state with no output and input `L` is the mirror's state with input `L`. -/
theorem challengerRel_init {L : List UInt8} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hin : s.input.data.toList = L) (hout : s.output = []) (hex : s.exhausted = false)
    (hlen : s.input.size ≤ 1024 * 2 ^ 64) :
    ChallengerRel { input := ofUInt8List L, output := .nil } s where
  validInput := validBytes_ofUInt8List L
  validOutput := trivial
  inputBound := by
    rw [byteListLen_ofUInt8List, ← hin, Array.length_toList]
    exact hlen
  outputMod8 := rfl
  inputEq := by
    apply bytes_eq_of_toList
    simp [byteListToByteArray, byteListToUInt8List_ofUInt8List, hin]
  outputEq := by rw [hout]; rfl
  notExhausted := hex

/-- Absorbing the bytes `Y` into related states gives related states. -/
theorem challengerRel_absorb {st : CompressWrapPure.ChallengerState}
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hrel : ChallengerRel st s) (Y : ByteArray)
    (hlen : (s.observeBytes Y).input.size ≤ 1024 * 2 ^ 64) :
    ChallengerRel { input := byteListAppend st.input (ofUInt8List Y.data.toList), output := .nil }
      (s.observeBytes Y) := by
  have hB : byteListToUInt8List (byteListAppend st.input (ofUInt8List Y.data.toList)) =
      (s.observeBytes Y).input.data.toList := by
    simp only [byteListToUInt8List_append, byteListToUInt8List_ofUInt8List,
      ChallengerState.observeBytes, ByteArray.data_append, Array.toList_append, rel_bytes hrel]
  exact
    { validInput := validBytes_append.mpr ⟨hrel.validInput, validBytes_ofUInt8List _⟩
      validOutput := trivial
      inputBound := by
        rw [← byteListToUInt8List_length, hB, Array.length_toList]
        exact hlen
      outputMod8 := rfl
      inputEq := by
        apply bytes_eq_of_toList
        simp [byteListToByteArray, hB]
      outputEq := rfl
      notExhausted := hrel.notExhausted }

theorem observeBytes_size (s : Cryptix.CertiFRI.P3.ChallengerState) (Y : ByteArray) :
    (s.observeBytes Y).input.size = s.input.size + Y.size := by
  simp [ChallengerState.observeBytes, ByteArray.size_append]

theorem observeAll_ne_nil (s : Cryptix.CertiFRI.P3.ChallengerState)
    (l : List (Observation Goldilocks GoldilocksExt3 Digest)) (hl : l ≠ []) :
    challenger3V6Batch.observeAll s l = s.observeBytes (obs3ListBytes l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons o l => exact observeAll_v6 s o l

theorem observe_v6 (s : Cryptix.CertiFRI.P3.ChallengerState)
    (o : Observation Goldilocks GoldilocksExt3 Digest) :
    challenger3V6Batch.observe s o = s.observeBytes (obs3Bytes o) :=
  observe3_eq s o

/-! ## Squeezes -/

theorem chSampleGlFuel_ok01 : ∀ (k : Nat) (st : CompressWrapPure.ChallengerState),
    (chSampleGlFuel k st).ok = 0 ∨ (chSampleGlFuel k st).ok = 1
  | 0, _ => Or.inl rfl
  | k + 1, st => by
    unfold chSampleGlFuel
    dsimp only
    split
    · exact Or.inr rfl
    · exact chSampleGlFuel_ok01 k _

theorem chSampleGl_ok01 (st : CompressWrapPure.ChallengerState) :
    (chSampleGl st).ok = 0 ∨ (chSampleGl st).ok = 1 :=
  chSampleGlFuel_ok01 64 st

theorem chSample8_len (st : CompressWrapPure.ChallengerState)
    (h : st.output = .nil ∨ byteListLen st.input = 32) :
    byteListLen (chSample8 st).state.input = 32 := by
  cases ho : st.output with
  | nil =>
    simp only [chSample8, ho, byteListLen_digest32Onto, byteListLen]
  | cons b rest =>
    simp only [chSample8, ho]
    rcases h with h | h
    · rw [ho] at h; cases h
    · exact h

theorem chSampleGlFuel_len : ∀ (k : Nat) (st : CompressWrapPure.ChallengerState),
    (st.output = .nil ∨ byteListLen st.input = 32) → (chSampleGlFuel k st).ok = 1 →
    byteListLen (chSampleGlFuel k st).state.input = 32
  | 0, _, _, hok => by simp [chSampleGlFuel] at hok
  | k + 1, st, h, hok => by
    unfold chSampleGlFuel at hok ⊢
    dsimp only at hok ⊢
    have h8 := chSample8_len st h
    split
    · exact h8
    · rename_i hc
      rw [ite_eq_right hc] at hok
      exact chSampleGlFuel_len k _ (Or.inr h8) hok

/-- A squeeze from a state with no pending output, or with a digest as input, leaves a digest
as input. -/
theorem chSampleExt_len (st : CompressWrapPure.ChallengerState)
    (h : st.output = .nil ∨ byteListLen st.input = 32) (hok : (chSampleExt st).ok = 1) :
    byteListLen (chSampleExt st).state.input = 32 := by
  unfold chSampleExt at hok ⊢
  dsimp only at hok ⊢
  by_cases h0 : ((chSampleGl st).ok == 0) = true
  · rw [ite_eq_left h0] at hok; simp at hok
  rw [ite_eq_right h0] at hok ⊢
  have o0 : (chSampleGl st).ok = 1 := by
    have := chSampleGl_ok01 st; simp at h0; omega
  have l0 := chSampleGlFuel_len 64 st h o0
  by_cases h1 : ((chSampleGl (chSampleGl st).state).ok == 0) = true
  · rw [ite_eq_left h1] at hok; simp at hok
  rw [ite_eq_right h1] at hok ⊢
  have o1 : (chSampleGl (chSampleGl st).state).ok = 1 := by
    have := chSampleGl_ok01 (chSampleGl st).state; simp at h1; omega
  have l1 := chSampleGlFuel_len 64 _ (Or.inr l0) o1
  by_cases h2 : ((chSampleGl (chSampleGl (chSampleGl st).state).state).ok == 0) = true
  · rw [ite_eq_left h2] at hok; simp at hok
  rw [ite_eq_right h2]
  have o2 : (chSampleGl (chSampleGl (chSampleGl st).state).state).ok = 1 := by
    have := chSampleGl_ok01 (chSampleGl (chSampleGl st).state).state; simp at h2; omega
  exact chSampleGlFuel_len 64 _ (Or.inr l1) o2

theorem chSampleExt_raw {st : CompressWrapPure.ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel st s) (hok : (chSampleExt st).ok = 1) :
    ValidU64Bytes (chSampleExt st).r0 ∧ u64BytesToNat (chSampleExt st).r0 = (chSampleExt st).val.c0 ∧
      ValidU64Bytes (chSampleExt st).r1 ∧
        u64BytesToNat (chSampleExt st).r1 = (chSampleExt st).val.c1 ∧
      ValidU64Bytes (chSampleExt st).r2 ∧
        u64BytesToNat (chSampleExt st).r2 = (chSampleExt st).val.c2 := by
  unfold chSampleExt at hok ⊢
  dsimp only at hok ⊢
  by_cases h0 : ((chSampleGl st).ok == 0) = true
  · rw [ite_eq_left h0] at hok; simp at hok
  rw [ite_eq_right h0] at hok ⊢
  have o0 : (chSampleGl st).ok = 1 := by
    have := chSampleGl_ok01 st; simp at h0; omega
  obtain ⟨_, t1, _, v0, e0, _, _, r1⟩ := chSampleGl_eq_sampleBaseStrict hrel o0
  by_cases h1 : ((chSampleGl (chSampleGl st).state).ok == 0) = true
  · rw [ite_eq_left h1] at hok; simp at hok
  rw [ite_eq_right h1] at hok ⊢
  have o1 : (chSampleGl (chSampleGl st).state).ok = 1 := by
    have := chSampleGl_ok01 (chSampleGl st).state; simp at h1; omega
  obtain ⟨_, t2, _, v1, e1, _, _, r2⟩ := chSampleGl_eq_sampleBaseStrict r1 o1
  by_cases h2 : ((chSampleGl (chSampleGl (chSampleGl st).state).state).ok == 0) = true
  · rw [ite_eq_left h2] at hok; simp at hok
  rw [ite_eq_right h2]
  have o2 : (chSampleGl (chSampleGl (chSampleGl st).state).state).ok = 1 := by
    have := chSampleGl_ok01 (chSampleGl (chSampleGl st).state).state; simp at h2; omega
  obtain ⟨_, _, _, v2, e2, _, _, _⟩ := chSampleGl_eq_sampleBaseStrict r2 o2
  exact ⟨v0, e0.symm, v1, e1.symm, v2, e2.symm⟩

/-- **A squeeze of related states** gives CertiFRI's extension element, related states, and the
words the mirror absorbs back are the bytes of that element. -/
theorem chSampleExt_spec {st : CompressWrapPure.ChallengerState}
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hrel : ChallengerRel st s)
    (hok : (chSampleExt st).ok = 1) :
    ∃ (e : GoldilocksExt3) (s' : Cryptix.CertiFRI.P3.ChallengerState),
      challenger3V6Batch.sampleExt s = (e, s') ∧ (chSampleExt st).val = extGlOf e ∧
      (∀ L : List UInt8, u64BytesOnto (chSampleExt st).r0 (u64BytesOnto (chSampleExt st).r1
        (u64BytesOnto (chSampleExt st).r2 (ofUInt8List L))) =
          ofUInt8List ((obs3Bytes (.ext e :
            Observation Goldilocks GoldilocksExt3 Digest)).data.toList ++ L)) ∧
      ChallengerRel (chSampleExt st).state s' := by
  obtain ⟨e, s', he, hc0, hc1, hc2, -, -, -, hrel'⟩ := chSampleExt_eq_sampleExtStrict hrel hok
  obtain ⟨v0, n0, v1, n1, v2, n2⟩ := chSampleExt_raw hrel hok
  refine ⟨e, s', ?_, ?_, ?_, hrel'⟩
  · show ChallengerState.sampleExt3 (blake3Transcript .v6Batch) s = (e, s')
    simp only [ChallengerState.sampleExt3, he]
  · have hx : ∀ x : ExtGl, x = ⟨x.c0, x.c1, x.c2⟩ := fun _ => rfl
    rw [hx (chSampleExt st).val]
    simp only [extGlOf, Goldilocks.toNat, hc0, hc1, hc2]
  · intro L
    rw [onto_w8 v2, onto_w8 v1, onto_w8 v0, w8_of_valid v0, w8_of_valid v1, w8_of_valid v2,
      obs3Bytes_ext, n0, n1, n2, ← hc0, ← hc1, ← hc2]
    simp only [Goldilocks.toNat, List.append_assoc]

/-! ## The pinned batch transcript -/

theorem onto_ext (a : GoldilocksExt3) (L : List UInt8) :
    u64BytesOnto (u64BytesOfNat a.c0.toNat) (u64BytesOnto (u64BytesOfNat a.c1.toNat)
      (u64BytesOnto (u64BytesOfNat a.c2.toNat) (ofUInt8List L))) =
      ofUInt8List (extBytes a ++ L) := by
  rw [onto_w8 (validBytes_u64BytesOfNat _), onto_w8 (validBytes_u64BytesOfNat _),
    onto_w8 (validBytes_u64BytesOfNat _), w8_u64BytesOfNat, w8_u64BytesOfNat, w8_u64BytesOfNat]
  simp only [extBytes, List.append_assoc]

theorem onto_extRow : ∀ (x : ExtGlList) (as : List GoldilocksExt3) (L : List UInt8),
    LRel ExtRel (extGlListToList x) as →
    extRowOnto x (ofUInt8List L) = ofUInt8List (as.flatMap extBytes ++ L)
  | .nil, [], L, _ => by simp [extRowOnto]
  | .nil, _ :: _, _, h => by simp [extGlListToList, LRel] at h
  | .cons _ _, [], _, h => by simp [extGlListToList, LRel] at h
  | .cons x rest, a :: as, L, h => by
    simp only [extGlListToList, LRel, ExtRel] at h
    obtain ⟨hx, hr⟩ := h
    subst hx
    rw [show extRowOnto (.cons (extGlOf a) rest) (ofUInt8List L) =
      u64BytesOnto (u64BytesOfNat a.c0.toNat) (u64BytesOnto (u64BytesOfNat a.c1.toNat)
        (u64BytesOnto (u64BytesOfNat a.c2.toNat) (extRowOnto rest (ofUInt8List L)))) from rfl,
      onto_extRow rest as L hr, onto_ext, List.flatMap_cons, List.append_assoc]

theorem onto_accs : ∀ (x : ExtGlList) (as : List GoldilocksExt3) (L : List UInt8),
    LRel ExtRel (extGlListToList x) as →
    accsOnto x (ofUInt8List L) = ofUInt8List (as.flatMap extBytes ++ L)
  | .nil, [], L, _ => by simp [accsOnto]
  | .nil, _ :: _, _, h => by simp [extGlListToList, LRel] at h
  | .cons _ _, [], _, h => by simp [extGlListToList, LRel] at h
  | .cons x rest, a :: as, L, h => by
    simp only [extGlListToList, LRel, ExtRel] at h
    obtain ⟨hx, hr⟩ := h
    subst hx
    rw [show accsOnto (.cons (extGlOf a) rest) (ofUInt8List L) =
      u64BytesOnto (u64BytesOfNat a.c0.toNat) (u64BytesOnto (u64BytesOfNat a.c1.toNat)
        (u64BytesOnto (u64BytesOfNat a.c2.toNat) (accsOnto rest (ofUInt8List L)))) from rfl,
      onto_accs rest as L hr, onto_ext, List.flatMap_cons, List.append_assoc]

theorem onto_points : ∀ (x : ExtGlListList) (as : List (Array GoldilocksExt3)) (L : List UInt8),
    LRel ExtListRel (extGlListListToList x) as →
    pointsOnto x (ofUInt8List L) =
      ofUInt8List ((as.flatMap fun row => row.toList.flatMap extBytes) ++ L)
  | .nil, [], L, _ => by simp [pointsOnto]
  | .nil, _ :: _, _, h => by simp [extGlListListToList, LRel] at h
  | .cons _ _, [], _, h => by simp [extGlListListToList, LRel] at h
  | .cons x rest, a :: as, L, h => by
    simp only [extGlListListToList, LRel] at h
    rw [show pointsOnto (.cons x rest) (ofUInt8List L) =
      extRowOnto x (pointsOnto rest (ofUInt8List L)) from rfl,
      onto_points rest as L h.2, onto_extRow x a.toList _ h.1, List.flatMap_cons,
      List.append_assoc]

theorem onto_round : ∀ (x : OpenedRound) (as : List (Array (Array GoldilocksExt3)))
    (L : List UInt8), LRel ExtListListRel (openedRoundToList x) as →
    roundOnto x (ofUInt8List L) =
      ofUInt8List ((as.flatMap fun sh => sh.toList.flatMap fun row => row.toList.flatMap extBytes)
        ++ L)
  | .nil, [], L, _ => by simp [roundOnto]
  | .nil, _ :: _, _, h => by simp [openedRoundToList, LRel] at h
  | .cons _ _, [], _, h => by simp [openedRoundToList, LRel] at h
  | .cons x rest, a :: as, L, h => by
    simp only [openedRoundToList, LRel] at h
    rw [show roundOnto (.cons x rest) (ofUInt8List L) =
      pointsOnto x (roundOnto rest (ofUInt8List L)) from rfl,
      onto_round rest as L h.2, onto_points x a.toList _ h.1, List.flatMap_cons,
      List.append_assoc]

theorem pinnedMessage_bytes (pinned : Array (Array (Array GoldilocksExt3))) :
    (obs3ListBytes (pinnedMessage pinned :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList =
      pinned.toList.flatMap fun sh => sh.toList.flatMap fun row => row.toList.flatMap extBytes := by
  unfold pinnedMessage
  simp only [obs3ListBytes_flatMap, obs3ListBytes_ext]

theorem obs3ListBytes_ne_nil {o : Observation Goldilocks GoldilocksExt3 Digest}
    {l : List (Observation Goldilocks GoldilocksExt3 Digest)} :
    (obs3ListBytes (o :: l)).data.toList ≠ [] := by
  rw [obs3ListBytes_cons]
  intro h
  have h' := congrArg List.length h
  rw [List.length_append, Array.length_toList, List.length_nil] at h'
  have hs := obs3Bytes_size o
  have h8 : 8 ≤ obs3Width o := by cases o <;> simp [obs3Width]
  have hsz : (obs3Bytes o).size = (obs3Bytes o).data.size := rfl
  omega

theorem chSampleExt_ok01 (st : CompressWrapPure.ChallengerState) :
    (chSampleExt st).ok = 0 ∨ (chSampleExt st).ok = 1 := by
  unfold chSampleExt
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- The state `pinnedFiatShamir` squeezes `β` from: the state after `z₀` if there are no
claimed values, otherwise the claimed values absorbed into it. -/
def pinState (st : CompressWrapPure.ChallengerState) (pins : ByteList) :
    CompressWrapPure.ChallengerState :=
  match pins with
  | .nil => st
  | .cons _ _ => { input := byteListAppend st.input pins, output := .nil }

/-- `β`, `γ` and the forked transcript of `pinnedFiatShamir`, from the state `st` and `z₀`. -/
def lookupTail (z0 : ExtGl) (st : CompressWrapPure.ChallengerState) : BatchChOut :=
  let bad : BatchChOut := { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
  let sl := chSampleExt st
  if sl.ok == 0 then bad
  else
    let inp6 := byteListAppend sl.state.input
      (u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)))
    let sf := chSampleExt { input := inp6, output := .nil }
    if sf.ok == 0 then bad
    else
      let inp7 := byteListAppend sf.state.input
        (u64BytesOnto sf.r0 (u64BytesOnto sf.r1 (u64BytesOnto sf.r2 .nil)))
      { ok := 1, z0 := z0, lch := sl.val, fch := sf.val, input := inp7 }

/-- The bytes `pinnedFiatShamir` absorbs before `z₀`: the tag, the key limbs, the fixed
commitment, the headers and the messages. -/
def preambleInput (tl : U64List) (prep : DigestBytesList) (hs : ShardHeaderList)
    (ms : BatchMessageList) : ByteList :=
  v6SeedTagOnto (u64ListOnto tl (capOnto prep
    (countOnto (shardHeaderListLen hs) (headersOnto hs (messagesOnto ms .nil)))))

theorem pinnedFiatShamir_eq (tl : U64List) (prep : DigestBytesList) (hs : ShardHeaderList)
    (ms : BatchMessageList) (pinned : OpenedRound) :
    pinnedFiatShamir tl prep hs ms pinned =
      if (chSampleExt ⟨preambleInput tl prep hs ms, .nil⟩).ok == 0 then
        { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
      else
        lookupTail (chSampleExt ⟨preambleInput tl prep hs ms, .nil⟩).val
          (pinState (chSampleExt ⟨preambleInput tl prep hs ms, .nil⟩).state
            (roundOnto pinned .nil)) := by
  unfold pinnedFiatShamir lookupTail pinState preambleInput
  generalize roundOnto pinned ByteList.nil = r
  cases r <;> dsimp only

theorem pinState_rel {sz : CompressWrapPure.ChallengerState} {t0 : Cryptix.CertiFRI.P3.ChallengerState}
    (hr : ChallengerRel sz t0) (hl : byteListLen sz.input = 32)
    (l : List (Observation Goldilocks GoldilocksExt3 Digest))
    (hsz : (challenger3V6Batch.observeAll t0 l).input.size ≤ 1024 * 2 ^ 64) :
    ChallengerRel (pinState sz (ofUInt8List (obs3ListBytes l).data.toList))
        (challenger3V6Batch.observeAll t0 l) ∧
      ((pinState sz (ofUInt8List (obs3ListBytes l).data.toList)).output = .nil ∨
        byteListLen (pinState sz (ofUInt8List (obs3ListBytes l).data.toList)).input = 32) := by
  cases l with
  | nil => exact ⟨hr, Or.inr hl⟩
  | cons o l =>
    obtain ⟨b, rest, hbr⟩ : ∃ b rest, (obs3ListBytes (o :: l)).data.toList = b :: rest := by
      cases hx : (obs3ListBytes (o :: l)).data.toList with
      | nil => exact absurd hx obs3ListBytes_ne_nil
      | cons b rest => exact ⟨b, rest, rfl⟩
    rw [observeAll_v6] at hsz ⊢
    have ha := challengerRel_absorb hr _ hsz
    rw [hbr] at ha ⊢
    exact ⟨ha, Or.inl rfl⟩

theorem lookupTail_bridge {z0 : ExtGl} {st : CompressWrapPure.ChallengerState}
    {S : Cryptix.CertiFRI.P3.ChallengerState} (hrel : ChallengerRel st S)
    (hP : st.output = .nil ∨ byteListLen st.input = 32) (hok : (lookupTail z0 st).ok = 1) :
    (lookupTail z0 st).z0 = z0 ∧
      (lookupTail z0 st).lch = extGlOf (lookupChallenges challenger3V6Batch S).1 ∧
      (lookupTail z0 st).fch = extGlOf (lookupChallenges challenger3V6Batch S).2.1 ∧
      ChallengerRel { input := (lookupTail z0 st).input, output := .nil }
        (lookupChallenges challenger3V6Batch S).2.2 := by
  unfold lookupTail at hok ⊢
  dsimp only at hok ⊢
  generalize hSL : chSampleExt st = sl at hok ⊢
  have o1 : sl.ok = 1 := by
    rcases hSL ▸ chSampleExt_ok01 st with h | h
    · simp [h] at hok
    · exact h
  rw [ite_eq_right (show ¬((sl.ok == 0) = true) by simp [o1])] at hok ⊢
  obtain ⟨e1, t1, hbeta, hv1, hw1, hr1⟩ := chSampleExt_spec hrel (hSL ▸ o1)
  have hl1 := chSampleExt_len _ hP (hSL ▸ o1)
  rw [hSL] at hv1 hw1 hr1 hl1
  have hr1' := challengerRel_absorb hr1 (obs3Bytes (.ext e1 :
    Observation Goldilocks GoldilocksExt3 Digest)) (by
      rw [observeBytes_size, rel_size hr1, hl1, obs3Bytes_size]; simp [obs3Width])
  have hb1 : u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)) =
      ofUInt8List (obs3Bytes (.ext e1 :
        Observation Goldilocks GoldilocksExt3 Digest)).data.toList := by
    rw [show (ByteList.nil) = ofUInt8List [] from rfl, hw1, List.append_nil]
  rw [hb1] at hok ⊢
  generalize hSF : chSampleExt
      { input := byteListAppend sl.state.input
          (ofUInt8List (obs3Bytes (.ext e1 : Observation Goldilocks GoldilocksExt3 Digest)).data.toList)
        output := .nil } = sf at hok ⊢
  have o2 : sf.ok = 1 := by
    rcases hSF ▸ chSampleExt_ok01 _ with h | h
    · simp [h] at hok
    · exact h
  rw [ite_eq_right (show ¬((sf.ok == 0) = true) by simp [o2])]
  obtain ⟨e2, t2, hgamma, hv2, hw2, hr2⟩ := chSampleExt_spec hr1' (hSF ▸ o2)
  have hl2 := chSampleExt_len _ (Or.inl rfl) (hSF ▸ o2)
  rw [hSF] at hv2 hw2 hr2 hl2
  have hr2' := challengerRel_absorb hr2 (obs3Bytes (.ext e2 :
    Observation Goldilocks GoldilocksExt3 Digest)) (by
      rw [observeBytes_size, rel_size hr2, hl2, obs3Bytes_size]; simp [obs3Width])
  have hb2 : u64BytesOnto sf.r0 (u64BytesOnto sf.r1 (u64BytesOnto sf.r2 .nil)) =
      ofUInt8List (obs3Bytes (.ext e2 :
        Observation Goldilocks GoldilocksExt3 Digest)).data.toList := by
    rw [show (ByteList.nil) = ofUInt8List [] from rfl, hw2, List.append_nil]
  have hlc : lookupChallenges challenger3V6Batch S =
      (e1, e2, t2.observeBytes (obs3Bytes (.ext e2 :
        Observation Goldilocks GoldilocksExt3 Digest))) := by
    simp only [lookupChallenges, hbeta, observe_v6, hgamma]
  rw [hlc, hb2]
  exact ⟨rfl, hv1, hv2, hr2'⟩

/-- **The batch challenges under stage-1 pinning.** Suppose the mirror's key limbs are CertiFRI's
key transcript and shape (`readSystem_transcript`), its fixed commitment is CertiFRI's
(`onto_fixed`), and its headers, messages and claimed values at `z₀` are CertiFRI's. If
`pinnedFiatShamir` accepts, its `z₀`, `β` and `γ` are those `Stark.verifyBatchPinned` derives
(`batchFirstMessage`, squeeze `z₀`, `pinnedMessage`, `lookupChallenges`), and the transcript every
shard forks from is related to CertiFRI's. -/
theorem pinnedFiatShamir_bridge {k : Key} {sys : System Goldilocks Digest} {m : SysKey}
    {pre : BatchPreamble Goldilocks Digest} {pinned : Array (Array (Array GoldilocksExt3))}
    {hs : ShardHeaderList} {ms : BatchMessageList} {pins : OpenedRound}
    (hkey : ∀ L, v6SeedTagOnto (u64ListOnto m.transcriptLimbs (ofUInt8List L)) =
      ofUInt8List ((v6BatchInit k).input.data.toList ++ (obs3ListBytes (shapeMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hfix : ∀ L, capOnto (optCommitCap m.prepCommit) (ofUInt8List L) =
      ofUInt8List ((obs3ListBytes (fixedMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hh : LRel HeaderRel (shardHeaderListToList hs) pre.headers.toList)
    (hm : LRel MessageRel (batchMessageListToList ms) pre.messages.toList)
    (hb : PreambleB hs ms) (hp : RoundRel pins pinned)
    (hsz0 : (challenger3V6Batch.observeAll (v6BatchInit k)
      (batchFirstMessage sys pre)).input.size ≤ 1024 * 2 ^ 64)
    (hsz1 : (challenger3V6Batch.observeAll (challenger3V6Batch.sampleExt
      (challenger3V6Batch.observeAll (v6BatchInit k) (batchFirstMessage sys pre))).2
      (pinnedMessage pinned)).input.size ≤ 1024 * 2 ^ 64)
    (hok : (pinnedFiatShamir m.transcriptLimbs (optCommitCap m.prepCommit) hs ms pins).ok = 1) :
    (pinnedFiatShamir m.transcriptLimbs (optCommitCap m.prepCommit) hs ms pins).z0 =
        extGlOf (challenger3V6Batch.sampleExt (challenger3V6Batch.observeAll (v6BatchInit k)
          (batchFirstMessage sys pre))).1 ∧
      (pinnedFiatShamir m.transcriptLimbs (optCommitCap m.prepCommit) hs ms pins).lch =
        extGlOf (lookupChallenges challenger3V6Batch (challenger3V6Batch.observeAll
          (challenger3V6Batch.sampleExt (challenger3V6Batch.observeAll (v6BatchInit k)
            (batchFirstMessage sys pre))).2 (pinnedMessage pinned))).1 ∧
      (pinnedFiatShamir m.transcriptLimbs (optCommitCap m.prepCommit) hs ms pins).fch =
        extGlOf (lookupChallenges challenger3V6Batch (challenger3V6Batch.observeAll
          (challenger3V6Batch.sampleExt (challenger3V6Batch.observeAll (v6BatchInit k)
            (batchFirstMessage sys pre))).2 (pinnedMessage pinned))).2.1 ∧
      ChallengerRel
        { input := (pinnedFiatShamir m.transcriptLimbs (optCommitCap m.prepCommit) hs ms pins).input
          output := .nil }
        (lookupChallenges challenger3V6Batch (challenger3V6Batch.observeAll
          (challenger3V6Batch.sampleExt (challenger3V6Batch.observeAll (v6BatchInit k)
            (batchFirstMessage sys pre))).2 (pinnedMessage pinned))).2.2 := by
  generalize hS0 : challenger3V6Batch.observeAll (v6BatchInit k) (batchFirstMessage sys pre) = s0
    at hsz0 hsz1 ⊢
  obtain ⟨hinit, hiout, hiex⟩ := v6BatchInit_spec k
  have hbf : (batchFirstMessage sys pre : List (Observation Goldilocks GoldilocksExt3 Digest)) ≠
      [] := by
    rw [batchFirstMessage_eq]; simp [shapeMessage]
  have hs0 : s0 = (v6BatchInit k).observeBytes (obs3ListBytes (batchFirstMessage sys pre)) := by
    rw [← hS0, observeAll_ne_nil _ _ hbf]
  have hinp : preambleInput m.transcriptLimbs (optCommitCap m.prepCommit) hs ms =
      ofUInt8List s0.input.data.toList := by
    unfold preambleInput
    rw [show (ByteList.nil) = ofUInt8List [] from rfl, onto_preamble hh hm hb, hfix, hkey]
    apply congrArg ofUInt8List
    rw [hs0]
    simp only [ChallengerState.observeBytes, ByteArray.data_append, Array.toList_append,
      batchFirstMessage_eq, obs3ListBytes_append, List.append_nil, List.append_assoc]
  have hrel0 : ChallengerRel { input := ofUInt8List s0.input.data.toList, output := .nil } s0 :=
    challengerRel_init rfl (by rw [hs0]; rfl) (by rw [hs0]; exact hiex) hsz0
  have hpins : roundOnto pins .nil = ofUInt8List (obs3ListBytes (pinnedMessage pinned :
      List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList := by
    rw [show (ByteList.nil) = ofUInt8List [] from rfl, onto_round _ _ _ hp, pinnedMessage_bytes,
      List.append_nil]
  rw [pinnedFiatShamir_eq, hinp, hpins] at hok ⊢
  generalize hSZ : chSampleExt { input := ofUInt8List s0.input.data.toList, output := .nil } = sz
    at hok ⊢
  have o0 : sz.ok = 1 := by
    rcases hSZ ▸ chSampleExt_ok01 _ with h | h
    · simp [h] at hok
    · exact h
  rw [ite_eq_right (show ¬((sz.ok == 0) = true) by simp [o0])] at hok ⊢
  obtain ⟨e0, t0, hz, hv0, -, hr0⟩ := chSampleExt_spec hrel0 (hSZ ▸ o0)
  have hl0 := chSampleExt_len _ (Or.inl rfl) (hSZ ▸ o0)
  rw [hSZ] at hv0 hr0 hl0
  rw [hz] at hsz1 ⊢
  obtain ⟨hrst, hpst⟩ := pinState_rel hr0 hl0 (pinnedMessage pinned) hsz1
  obtain ⟨hz0, hb1, hb2, hb3⟩ := lookupTail_bridge hrst hpst hok
  exact ⟨by rw [hz0, hv0], hb1, hb2, hb3⟩

/-- **The batch challenges from the bytes of a pinned key and batch.** When the mirror accepts
the key bytes `b` and the batch bytes `p` under pinning, `decodeKey b = some k` with
`k.toPinnedSystem = some sys`, and CertiFRI decodes `p` to the related pinned batch `pb`, then the
mirror's batch challenges are CertiFRI's: `pinnedFiatShamir_bridge` with every hypothesis
discharged except the sizes of CertiFRI's two transcript buffers. -/
theorem pinnedFiatShamir_of_bytes (b p : ByteArray) {k : Key} {sys : System Goldilocks Digest}
    {pb : PinnedBatch} (hk : decodeKey b = some k) (hs : k.toPinnedSystem = some sys)
    (h : (readSystem (ofBytes b.data.toList)).ok = 1)
    (hp : (readBatchProof 1 (ofBytes p.data.toList)).ok = 1)
    (hrel : PinnedBatchRel (readBatchProof 1 (ofBytes p.data.toList)).val pb)
    (hsz0 : (challenger3V6Batch.observeAll (v6BatchInit k)
      (batchFirstMessage sys pb.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    (hsz1 : (challenger3V6Batch.observeAll (challenger3V6Batch.sampleExt
      (challenger3V6Batch.observeAll (v6BatchInit k) (batchFirstMessage sys pb.batch.preamble))).2
      (pinnedMessage pb.pinned)).input.size ≤ 1024 * 2 ^ 64)
    (hok : (pinnedFiatShamir (readSystem (ofBytes b.data.toList)).val.transcriptLimbs
      (optCommitCap (readSystem (ofBytes b.data.toList)).val.prepCommit)
      (readBatchProof 1 (ofBytes p.data.toList)).val.headers
      (readBatchProof 1 (ofBytes p.data.toList)).val.messages
      (readBatchProof 1 (ofBytes p.data.toList)).val.pinned).ok = 1) :
    let out := pinnedFiatShamir (readSystem (ofBytes b.data.toList)).val.transcriptLimbs
      (optCommitCap (readSystem (ofBytes b.data.toList)).val.prepCommit)
      (readBatchProof 1 (ofBytes p.data.toList)).val.headers
      (readBatchProof 1 (ofBytes p.data.toList)).val.messages
      (readBatchProof 1 (ofBytes p.data.toList)).val.pinned
    let z := challenger3V6Batch.sampleExt (challenger3V6Batch.observeAll (v6BatchInit k)
      (batchFirstMessage sys pb.batch.preamble))
    let lc := lookupChallenges challenger3V6Batch
      (challenger3V6Batch.observeAll z.2 (pinnedMessage pb.pinned))
    out.z0 = extGlOf z.1 ∧ out.lch = extGlOf lc.1 ∧ out.fch = extGlOf lc.2.1 ∧
      ChallengerRel { input := out.input, output := .nil } lc.2.2 := by
  have hk' : run key b = some k := by
    unfold decodeKey at hk
    split at hk
    · rename_i k' hk'
      split at hk
      · cases hk; exact hk'
      · cases hk
    · cases hk
  obtain ⟨-, -, hcm, -⟩ := readSystem_decodeKey b hk h
  obtain ⟨⟨hhr, hmr, -⟩, hpr⟩ := hrel
  exact pinnedFiatShamir_bridge
    (readSystem_transcript b hk' h (pinnedSystem_spec hs).1)
    (onto_fixed hcm hs) hhr hmr (readBatchProof_preambleB 1 _ hp) hpr hsz0 hsz1 hok

/-! ## The shard transcript -/

/-- **The shard challenges.** From related states with no pending output, the mirror's
`shardFiatShamir` derives CertiFRI's `α` and `ζ` (`mainChallenges` after the shard index is
absorbed, as `shardOkPinned` does), and its post-`ζ` input is CertiFRI's state up to output
bytes not yet squeezed, which the next absorption discards. -/
theorem shardFiatShamir_bridge {input : ByteList} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel { input := input, output := .nil } s) {shard : Nat}
    (hsh : shard < 2 ^ 32) {IP CP : Type}
    {proof : Stark.Proof Goldilocks GoldilocksExt3 Digest IP CP}
    {s2 q : DigestBytesList} {accs : ExtGlList}
    (hs2 : CapRel s2 proof.stage2Commit) (hq : CapRel q proof.quotientCommit)
    (hacc : ExtListRel accs proof.intermediateAccumulators)
    (hsz : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
      (secondMessage proof)).input.size ≤ 1024 * 2 ^ 64)
    (hok : (shardFiatShamir input shard s2 q accs).ok = 1) :
    (shardFiatShamir input shard s2 q accs).alpha = extGlOf (mainChallenges challenger3V6Batch
        (challenger3V6Batch.observe s (observeNat shard)) proof).alpha ∧
      (shardFiatShamir input shard s2 q accs).zeta = extGlOf (mainChallenges challenger3V6Batch
        (challenger3V6Batch.observe s (observeNat shard)) proof).zeta ∧
      ∃ o, ChallengerRel
        { input := (shardFiatShamir input shard s2 q accs).postZetaInput
          output := o }
        (mainChallenges challenger3V6Batch
          (challenger3V6Batch.observe s (observeNat shard)) proof).state := by
  have hobs : challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
      (secondMessage proof) = s.observeBytes (obs3ListBytes (observeNat shard ::
        secondMessage proof)) := by
    show challenger3V6Batch.observeAll s (observeNat shard :: secondMessage proof) = _
    exact observeAll_v6 s _ _
  have hX : (obs3ListBytes (observeNat shard :: secondMessage proof :
      List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList =
      encU64 shard ++ (proof.stage2Commit.toBytes.data.toList ++
        proof.intermediateAccumulators.toList.flatMap extBytes) := by
    unfold secondMessage
    rw [obs3ListBytes_cons, obs3Bytes_observeNat hsh, obs3ListBytes_cons, obs3Bytes_digest,
      obs3ListBytes_ext]
  have hinp3 : byteListAppend (byteListAppend (snocU64 input (u64BytesOfU32 shard))
      (capOnto s2 .nil)) (accsOnto accs .nil) =
      byteListAppend input (ofUInt8List (obs3ListBytes (observeNat shard ::
        secondMessage proof : List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList) := by
    rw [hX, hs2]
    unfold snocU64
    rw [show (ByteList.nil) = ofUInt8List [] from rfl, onto_w8 (validBytes_u64BytesOfU32 _),
      w8_u64BytesOfU32 hsh,
      show capOnto (.cons (digestBytesOf proof.stage2Commit) .nil) (ofUInt8List []) =
        digestBytesOnto (digestBytesOf proof.stage2Commit) (ofUInt8List []) from rfl,
      onto_digest, onto_accs _ _ _ hacc, byteListAppend_assoc, byteListAppend_assoc,
      ← ofUInt8List_append, ← ofUInt8List_append]
    simp only [List.append_nil]
  have hrelA := challengerRel_absorb hrel (obs3ListBytes (observeNat shard :: secondMessage proof))
    (by rw [← hobs]; exact hsz)
  rw [← hobs] at hrelA
  unfold shardFiatShamir at hok ⊢
  dsimp only at hok ⊢
  unfold snocCap at hok ⊢
  rw [hinp3] at hok ⊢
  generalize hSA : chSampleExt
      { input := byteListAppend input
          (ofUInt8List (obs3ListBytes (observeNat shard :: secondMessage proof :
            List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList)
        output := .nil } = sa at hok ⊢
  have o0 : sa.ok = 1 := by
    rcases hSA ▸ chSampleExt_ok01 _ with h | h
    · simp [h] at hok
    · exact h
  rw [ite_eq_right (show ¬((sa.ok == 0) = true) by simp [o0])] at hok ⊢
  obtain ⟨e0, t0, ha, hv0, -, hr0⟩ := chSampleExt_spec hrelA (hSA ▸ o0)
  have hl0 := chSampleExt_len _ (Or.inl rfl) (hSA ▸ o0)
  rw [hSA] at hv0 hr0 hl0
  have hqb : capOnto q .nil = ofUInt8List (obs3Bytes (.digest proof.quotientCommit :
      Observation Goldilocks GoldilocksExt3 Digest)).data.toList := by
    rw [hq, show (ByteList.nil) = ofUInt8List [] from rfl,
      show capOnto (.cons (digestBytesOf proof.quotientCommit) .nil) (ofUInt8List []) =
        digestBytesOnto (digestBytesOf proof.quotientCommit) (ofUInt8List []) from rfl,
      onto_digest, obs3Bytes_digest, List.append_nil]
  rw [hqb] at hok ⊢
  have hr0' := challengerRel_absorb hr0 (obs3Bytes (.digest proof.quotientCommit :
    Observation Goldilocks GoldilocksExt3 Digest)) (by
      rw [observeBytes_size, rel_size hr0, hl0, obs3Bytes_size]; simp [obs3Width])
  generalize hSZ : chSampleExt
      { input := byteListAppend sa.state.input
          (ofUInt8List (obs3Bytes (.digest proof.quotientCommit :
            Observation Goldilocks GoldilocksExt3 Digest)).data.toList)
        output := .nil } = sz at hok ⊢
  have o1 : sz.ok = 1 := by
    rcases hSZ ▸ chSampleExt_ok01 _ with h | h
    · simp [h] at hok
    · exact h
  rw [ite_eq_right (show ¬((sz.ok == 0) = true) by simp [o1])]
  obtain ⟨e1, t1, hzt, hv1, -, hr1⟩ := chSampleExt_spec hr0' (hSZ ▸ o1)
  rw [hSZ] at hv1 hr1
  have hmc : mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard))
      proof = { alpha := e0, zeta := e1, state := t1 } := by
    simp only [mainChallenges]
    rw [ha]
    dsimp only
    rw [observe_v6, hzt]
  rw [hmc]
  exact ⟨hv0, hv1, sz.state.output, hr1⟩

end WireBridge
