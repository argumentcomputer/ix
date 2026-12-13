import IxCCAiur.Compression.CompressWrapCoreSpec
import IxCCAiur.Compression.WireBridge.Batch
import CertiFriProofs.P3.EncodingInjective

/-! # The MMCS hashes of the two verifiers (`WireBridge.MmcsHash`)

The mirror hashes a Merkle node with `StarkWire.v6MerkleCompress` and the rows of a leaf or an
injection with `StarkWire.v6MerkleLeafHashChecked`; the pinned verifier's commitment schemes
(`v6InputMmcs`, `v6FriMmcs`) use the hasher `baseHasherSep .v6Batch` (and `ext3HasherSep .v6Batch`,
whose compression is the same function and whose leaf hash is the base hash of the coordinates,
`baseHasherSep_flatten3`). Digests are related by `digestBytesOf`.

* `v6MerkleCompress_eq`: for all digests `a b` of the mirror,
  `v6MerkleCompress a b = digestBytesOf (compress (digestBytesToP3 a) (digestBytesToP3 b))`. The
  mirror's compression reads a digest only through its eight `u32` words (`digestBytesToP3`), so no
  validity condition is needed.
* `v6MerkleLeafHashChecked_eq`: rows whose words are the bytes of Goldilocks elements `xs`
  (`LRel WRel`, every byte below `256`) are accepted by the leaf hash, and their digest is
  `digestBytesOf (hashRows xs)`, provided the hashed bytes stay within BLAKE3's counter range.
* `digestBytesOf_injective`, `digestBytesOf_digestBytesToP3`: `digestBytesOf` is injective and
  inverts `digestBytesToP3` on digests with bytes below `256`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open CertiFri CertiFri.P3

/-- The hasher of the pinned verifier's commitment schemes. -/
abbrev v6Hasher : MerkleHasher Goldilocks Digest := baseHasherSep .v6Batch

/-! ## Digests -/

theorem u32OfBytes_u64BytesOfU32 {n : Nat} (hn : n < 2 ^ 32) :
    u32OfBytes (u64BytesOfU32 n).b0 (u64BytesOfU32 n).b1 (u64BytesOfU32 n).b2
      (u64BytesOfU32 n).b3 = UInt32.ofNat n := by
  simp only [u32OfBytes, u32OfNatMod_eq, u64BytesOfU32, StarkWire.byteOf_eq]
  congr 1
  omega

theorem digestBytesToP3_digestBytesOf (d : Digest) : digestBytesToP3 (digestBytesOf d) = d := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := d
  simp only [digestBytesToP3, digestBytesOf, u64LoU32, u64HiU32, u64BytesOfPair,
    u32OfBytes_u64BytesOfU32 (UInt32.toNat_lt _), UInt32.ofNat_toNat]

theorem digestBytesOf_injective {a b : Digest} (h : digestBytesOf a = digestBytesOf b) : a = b := by
  rw [← digestBytesToP3_digestBytesOf a, h, digestBytesToP3_digestBytesOf]

theorem validU64Bytes_u64BytesOfPair (lo hi : Nat) : ValidU64Bytes (u64BytesOfPair lo hi) := by
  simp only [ValidU64Bytes, u64BytesOfPair, u64BytesOfU32, StarkWire.byteOf_eq]
  omega

theorem validDigestBytes_digestBytesOf (d : Digest) : ValidDigestBytes (digestBytesOf d) :=
  ⟨validU64Bytes_u64BytesOfPair _ _, validU64Bytes_u64BytesOfPair _ _,
    validU64Bytes_u64BytesOfPair _ _, validU64Bytes_u64BytesOfPair _ _⟩

theorem u64BytesOfPair_lo_hi {x : U64Bytes} (hx : ValidU64Bytes x) :
    u64BytesOfPair (u64LoU32 x).toNat (u64HiU32 x).toNat = x := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := x
  simp only at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [u64BytesOfPair, u64BytesOfU32, StarkWire.byteOf_eq, u64LoU32, u64HiU32, u32OfBytes, u32OfNatMod_eq,
    UInt32.toNat_ofNat', U64Bytes.mk.injEq]
  omega

theorem digestBytesOf_digestBytesToP3 {x : DigestBytes} (hx : ValidDigestBytes x) :
    digestBytesOf (digestBytesToP3 x) = x := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  obtain ⟨d0, d1, d2, d3⟩ := x
  simp only [digestBytesOf, digestBytesToP3, u64BytesOfPair_lo_hi h0, u64BytesOfPair_lo_hi h1,
    u64BytesOfPair_lo_hi h2, u64BytesOfPair_lo_hi h3]

/-- A digest of the mirror with bytes below `256` is determined by its 32 bytes. -/
theorem eq_digestBytesOf_of_bytes {x : DigestBytes} {d : Digest} (hx : ValidDigestBytes x)
    (h : digestBytesToUInt8List x = d.toBytes.data.toList) : x = digestBytesOf d := by
  rw [← digestBytesToP3_toBytes hx] at h
  have hd : digestBytesToP3 x = d :=
    DomainSep.digest_toBytes_injective (ByteArray.ext (Array.toList_inj.mp h))
  rw [← hd, digestBytesOf_digestBytesToP3 hx]

/-! ## Compression -/

/-- The mirror's compression reads its arguments through their `u32` words. -/
theorem v6MerkleCompress_toP3 (a b : DigestBytes) :
    v6MerkleCompress a b =
      v6MerkleCompress (digestBytesOf (digestBytesToP3 a)) (digestBytesOf (digestBytesToP3 b)) := by
  have hlo (x : DigestBytes) :
      u64LoU32 (digestBytesOf (digestBytesToP3 x)).d0 = u64LoU32 x.d0 ∧
      u64HiU32 (digestBytesOf (digestBytesToP3 x)).d0 = u64HiU32 x.d0 ∧
      u64LoU32 (digestBytesOf (digestBytesToP3 x)).d1 = u64LoU32 x.d1 ∧
      u64HiU32 (digestBytesOf (digestBytesToP3 x)).d1 = u64HiU32 x.d1 ∧
      u64LoU32 (digestBytesOf (digestBytesToP3 x)).d2 = u64LoU32 x.d2 ∧
      u64HiU32 (digestBytesOf (digestBytesToP3 x)).d2 = u64HiU32 x.d2 ∧
      u64LoU32 (digestBytesOf (digestBytesToP3 x)).d3 = u64LoU32 x.d3 ∧
      u64HiU32 (digestBytesOf (digestBytesToP3 x)).d3 = u64HiU32 x.d3 := by
    have h := digestBytesToP3_digestBytesOf (digestBytesToP3 x)
    simp only [digestBytesToP3, Digest.mk.injEq] at h
    exact h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hlo a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hlo b
  unfold v6MerkleCompress
  rw [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7]

/-- **The compressions agree**: the mirror's `v6MerkleCompress` is the pinned verifier's
compression on the `u32` words of its arguments. -/
theorem v6MerkleCompress_eq (a b : DigestBytes) :
    v6MerkleCompress a b =
      digestBytesOf (v6Hasher.compress (digestBytesToP3 a) (digestBytesToP3 b)) := by
  rw [v6MerkleCompress_toP3]
  have ha := validDigestBytes_digestBytesOf (digestBytesToP3 a)
  have hb := validDigestBytes_digestBytesOf (digestBytesToP3 b)
  obtain ⟨hv, -, hbytes⟩ := v6MerkleCompress_eq_p3 ha hb
  rw [digestBytesToP3_digestBytesOf, digestBytesToP3_digestBytesOf] at hbytes
  exact eq_digestBytesOf_of_bytes hv hbytes

theorem v6MerkleCompress_digestBytesOf (a b : Digest) :
    v6MerkleCompress (digestBytesOf a) (digestBytesOf b) =
      digestBytesOf (v6Hasher.compress a b) := by
  rw [v6MerkleCompress_eq, digestBytesToP3_digestBytesOf, digestBytesToP3_digestBytesOf]

/-! ## Leaf hash -/

/-- A word of the mirror and a Goldilocks element: the element's eight bytes. -/
def WRel (x : U64Bytes) (a : Goldilocks) : Prop := ValidU64Bytes x ∧ U64Rel x a

/-- The words of a list of rows, in order. -/
def flatWords (rows : U64ListList) : List U64Bytes :=
  (u64ListListToList rows).flatMap u64ListToList

/-- The eight bytes the mirror hashes for a word. -/
def wordU8s (x : U64Bytes) : List UInt8 :=
  [UInt8.ofNat x.b0, UInt8.ofNat x.b1, UInt8.ofNat x.b2, UInt8.ofNat x.b3,
    UInt8.ofNat x.b4, UInt8.ofNat x.b5, UInt8.ofNat x.b6, UInt8.ofNat x.b7]

theorem LRel.append {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List α} {ds : List β},
      LRel R as bs → LRel R cs ds → LRel R (as ++ cs) (bs ++ ds)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨h1, h2⟩, h => ⟨h1, LRel.append h2 h⟩

theorem byteListToUInt8List_flattenRowChecked :
    ∀ (row : U64List) (tail : ByteList),
      byteListToUInt8List (flattenRowChecked row tail).bytes =
        (u64ListToList row).flatMap wordU8s ++ byteListToUInt8List tail
  | .nil, _ => rfl
  | .cons x rest, tail => by
    simp only [flattenRowChecked, u64BytesOnto, byteListToUInt8List,
      byteListToUInt8List_flattenRowChecked rest tail, u64ListToList, List.flatMap_cons, wordU8s]
    rfl

theorem byteListToUInt8List_flattenRowsChecked :
    ∀ rows : U64ListList,
      byteListToUInt8List (flattenRowsChecked rows).bytes = (flatWords rows).flatMap wordU8s
  | .nil => rfl
  | .cons r rest => by
    simp only [flattenRowsChecked, byteListToUInt8List_flattenRowChecked,
      byteListToUInt8List_flattenRowsChecked rest, flatWords, u64ListListToList,
      List.flatMap_cons, List.flatMap_append]

theorem length_byteListToUInt8List : ∀ b : ByteList, (byteListToUInt8List b).length = byteListLen b
  | .nil => rfl
  | .cons _ rest => by
    simp only [byteListToUInt8List, List.length_cons, length_byteListToUInt8List rest, byteListLen]
    omega

theorem wordU8s_eq {x : U64Bytes} {a : Goldilocks} (h : WRel x a) :
    wordU8s x = Encoding.elemBytes a := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, hv⟩ := h
  have hv' : u64Val x = a.val.toNat := hv
  simp only [u64Val] at hv'
  simp only [wordU8s, Encoding.elemBytes, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow] <;> omega

theorem flatMap_wordU8s {ws : List U64Bytes} {xs : List Goldilocks} :
    LRel WRel ws xs → ws.flatMap wordU8s = xs.flatMap Encoding.elemBytes := by
  induction ws generalizing xs with
  | nil => cases xs <;> simp [LRel]
  | cons w ws ih =>
    cases xs with
    | nil => simp [LRel]
    | cons x xs =>
      intro h
      simp only [List.flatMap_cons, wordU8s_eq h.1, ih h.2]

theorem mem_flatWords_cons {x : U64Bytes} {r : U64List} {rest : U64ListList} :
    x ∈ flatWords (.cons r rest) ↔ x ∈ u64ListToList r ∨ x ∈ flatWords rest := by
  simp only [flatWords, u64ListListToList, List.flatMap_cons, List.mem_append]

theorem validU64ListListBytes_of {rows : U64ListList} (h : ∀ x ∈ flatWords rows, ValidU64Bytes x) :
    ValidU64ListListBytes rows := by
  induction rows with
  | nil => trivial
  | cons r rest ih =>
    refine ⟨?_, ih fun x hx => h x (mem_flatWords_cons.mpr (Or.inr hx))⟩
    have hr : ∀ x ∈ u64ListToList r, ValidU64Bytes x := fun x hx =>
      h x (mem_flatWords_cons.mpr (Or.inl hx))
    clear h ih
    induction r with
    | nil => trivial
    | cons x xs ihr =>
      exact ⟨hr x (by simp [u64ListToList]), ihr fun y hy => hr y (by simp [u64ListToList, hy])⟩

theorem validCanonicalU64ListList_of {rows : U64ListList}
    (h : ∀ x ∈ flatWords rows, ValidU64Bytes x ∧ u64BytesToNat x < glPrime) :
    ValidCanonicalU64ListList rows := by
  induction rows with
  | nil => trivial
  | cons r rest ih =>
    refine ⟨?_, ih fun x hx => h x (mem_flatWords_cons.mpr (Or.inr hx))⟩
    have hr : ∀ x ∈ u64ListToList r, ValidU64Bytes x ∧ u64BytesToNat x < glPrime := fun x hx =>
      h x (mem_flatWords_cons.mpr (Or.inl hx))
    clear h ih
    induction r with
    | nil => trivial
    | cons x xs ihr =>
      obtain ⟨h1, h2⟩ := hr x (by simp [u64ListToList])
      exact ⟨h1, h2, ihr fun y hy => hr y (by simp [u64ListToList, hy])⟩

theorem LRel.forall_left {α β : Type} {R : α → β → Prop} {P : α → Prop} (hR : ∀ a b, R a b → P a) :
    ∀ {as : List α} {bs : List β}, LRel R as bs → ∀ a ∈ as, P a
  | [], [], _, _, ha => by cases ha
  | x :: _, y :: _, ⟨h1, h2⟩, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hR _ _ h1
    · exact LRel.forall_left hR h2 a ha

/-- **The leaf hashes agree**: on rows whose words are the eight bytes of the Goldilocks elements
`xs`, the mirror's leaf hash accepts and its digest is the pinned verifier's hash of `xs`, as
long as the hashed bytes stay within BLAKE3's counter range. -/
theorem v6MerkleLeafHashChecked_eq {rows : U64ListList} {xs : List Goldilocks}
    (hrel : LRel WRel (flatWords rows) xs) (hlen : 8 * xs.length ≤ 1024 * 2 ^ 64) :
    (v6MerkleLeafHashChecked rows).ok = 1 ∧
      (v6MerkleLeafHashChecked rows).digest = digestBytesOf (v6Hasher.hashRows xs.toArray) := by
  have hvalid := validU64ListListBytes_of (LRel.forall_left (fun _ _ h => h.1) hrel)
  have hcan := validCanonicalU64ListList_of (LRel.forall_left (fun x a h =>
    ⟨h.1, by rw [show u64BytesToNat x = u64Val x from rfl, h.2]; exact a.toNat_lt_order⟩) hrel)
  have hbytes : byteListToUInt8List (flattenRowsChecked rows).bytes =
      (Hashers.rowBytes xs.toArray).data.toList := by
    rw [byteListToUInt8List_flattenRowsChecked, flatMap_wordU8s hrel, Encoding.rowBytes_toList]
  have hblen : byteListLen (flattenRowsChecked rows).bytes ≤ 1024 * 2 ^ 64 := by
    rw [← length_byteListToUInt8List, hbytes, Encoding.rowBytes_toList, List.length_flatMap]
    simp only [Encoding.elemBytes_length, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  obtain ⟨hok, hvd, hdig⟩ := v6MerkleLeafHashChecked_eq_multiStark hvalid hblen
  refine ⟨hok.mpr hcan, eq_digestBytesOf_of_bytes hvd ?_⟩
  rw [hdig, hbytes]
  show _ = ((baseHasherSep .v6Batch).hashRows xs.toArray).toBytes.data.toList
  rw [Ix.Cert.MultiStark.baseHasherSep_hashRows_eq_pure .v6Batch xs.toArray]
  rfl

end WireBridge
