import IxMP.Hash.Blake3

/-!
# Soundness, XOF Prefix, Domain Separation & Collision Reduction Proofs (`IxMP.Hash.Blake3Proof`)

Formal correctness and security reduction proofs for `IxMP.Hash.Blake3`:

- **Sizes & structural invariants**: `compress_size`, `first8Words_size`, `wordsToBytesLE_size`,
  `blake3Xof_size`, `blake3Hash_size`, `blake3KeyedHash_size`, `blake3DeriveKey_size`,
  `blake3Hash_eq_xof32`.
- **XOF prefix consistency**: `blake3Xof_prefix` and `blake3Xof_take_eq` (for `m ≤ n`, the first
  `m` bytes of `blake3Xof msg n` equal `blake3Xof msg m`).
- **Nothing-up-my-sleeve IV verification**: `blake3_iv_nothing_up_my_sleeve` proving all 8 IV words
  match `⌊frac(√pᵢ) · 2³²⌋` for the first 8 primes `[2, 3, 5, 7, 11, 13, 17, 19]`.
- **Domain separation**: `flag_disjointness`, `blake3_domain_separation` (standard hash, keyed
  hash, derive-key context, and derive-key material root compressions have pairwise distinct flag
  words), and `parent_vs_chunk_separation` (single-chunk vs multi-chunk root flag separation).
- **Merkle tree parent/leaf binding & collision reductions**: `parent_leaf_collision_reduction`,
  `singleChunk_collision_reduction`, and `twoChunk_collision_reduction` (purely constructive,
  never unfolding `compressWords`).
-/

set_option autoImplicit false

namespace IxMP.Hash.Blake3

/-! ## `ByteArray` & Little-Endian Helpers -/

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

private theorem pushLE32_size (out : ByteArray) (w : UInt32) :
    (pushLE32 out w).size = out.size + 4 := by
  unfold pushLE32
  simp only [ba_size_push]

private theorem wordsToBytesLELoop_size (ws : Array UInt32) :
    ∀ (rem i : Nat) (out : ByteArray),
      (wordsToBytesLELoop ws rem i out).size = out.size + rem * 4
  | 0, _, out => by unfold wordsToBytesLELoop; omega
  | rem + 1, i, out => by
    unfold wordsToBytesLELoop
    dsimp only
    rw [wordsToBytesLELoop_size ws rem (i + 1), pushLE32_size]
    omega

/-! ## Size & Structural Invariants -/

theorem compress_size (cv : CV8) (m : Words16) (ctr : UInt64) (blen flags : UInt32) :
    (compress cv m ctr blen flags).size = 16 := rfl

theorem first8Words_size (w : Words16) : (first8Words w).size = 8 := rfl

theorem wordsToBytesLE_size (ws : Array UInt32) :
    (wordsToBytesLE ws).size = ws.size * 4 := by
  unfold wordsToBytesLE
  rw [wordsToBytesLELoop_size]
  have hempty : (ByteArray.emptyWithCapacity (ws.size * 4)).size = 0 := rfl
  rw [hempty, Nat.zero_add]

private theorem rootOutputChunk_spec (blk : Words16) :
    ∀ (rem j : Nat) (out : ByteArray),
      (rootOutputChunk blk rem j out).size = out.size + rem ∧
      ∀ (i : Nat) (hi : i < (rootOutputChunk blk rem j out).size),
        if h : i < out.size then
          (rootOutputChunk blk rem j out).data[i]'hi = out.data[i]'h
        else
          (rootOutputChunk blk rem j out).data[i]'hi =
            words16Byte blk (j + (i - out.size))
  | 0, j, out => by
    unfold rootOutputChunk
    refine ⟨by omega, fun i hi => ?_⟩
    rw [dite_eq_left hi]
  | rem + 1, j, out => by
    unfold rootOutputChunk
    let b := words16Byte blk j
    have ih := rootOutputChunk_spec blk rem (j + 1) (out.push b)
    have hsz : (rootOutputChunk blk rem (j + 1) (out.push b)).size = out.size + (rem + 1) := by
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

private theorem rootOutputBlocks_spec (o : Output) (totalLen : Nat) :
    ∀ (rem blkIdx : Nat) (out : ByteArray),
      out.size = min (blkIdx * 64) totalLen →
      (∀ (i : Nat) (hi : i < out.size),
        out.data[i]'hi = words16Byte (o.rootBlock (UInt64.ofNat (i / 64))) (i % 64)) →
      (rootOutputBlocks o totalLen rem blkIdx out).size =
        min ((blkIdx + rem) * 64) totalLen ∧
      ∀ (i : Nat) (hi : i < (rootOutputBlocks o totalLen rem blkIdx out).size),
        (rootOutputBlocks o totalLen rem blkIdx out).data[i]'hi =
          words16Byte (o.rootBlock (UInt64.ofNat (i / 64))) (i % 64)
  | 0, blkIdx, out, hout, hinv => by
    unfold rootOutputBlocks
    rw [Nat.add_zero]
    exact ⟨hout, hinv⟩
  | rem + 1, blkIdx, out, hout, hinv => by
    unfold rootOutputBlocks
    dsimp only
    let off := blkIdx * 64
    let chunk := min 64 (totalLen - off)
    let blk := o.rootBlock (UInt64.ofNat blkIdx)
    let out' := rootOutputChunk blk chunk 0 out
    have hchk := rootOutputChunk_spec blk chunk 0 out
    have hout' : out'.size = min ((blkIdx + 1) * 64) totalLen := by
      dsimp only [out', chunk, off]
      rw [hchk.1, hout]
      omega
    have hinv' : ∀ (i : Nat) (hi : i < out'.size),
        out'.data[i]'hi = words16Byte (o.rootBlock (UInt64.ofNat (i / 64))) (i % 64) := by
      intro i hi
      have hget := hchk.2 i hi
      by_cases hlt : i < out.size
      · rw [dite_eq_left hlt] at hget
        exact hget.trans (hinv i hlt)
      · rw [dite_eq_right hlt] at hget
        have hpos : 0 < chunk := by rw [hchk.1] at hi; omega
        have hoffLt : off < totalLen := by dsimp only [chunk] at hpos; omega
        have houtEq : out.size = off := by rw [hout]; dsimp only [off]; omega
        have hremLt : i - out.size < 64 := by
          rw [hchk.1] at hi; dsimp only [chunk] at hi; omega
        have hdiv : i / 64 = blkIdx := by
          have : i = blkIdx * 64 + (i - out.size) := by omega
          rw [this, Nat.mul_comm blkIdx 64, Nat.mul_add_div (by decide : 0 < 64),
            Nat.div_eq_of_lt hremLt, Nat.add_zero]
        have hmod : i % 64 = i - out.size := by
          conv => lhs; rw [show i = 64 * blkIdx + (i - out.size) by omega]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hremLt]
        rw [hget, Nat.zero_add, hdiv, hmod]
    have ih := rootOutputBlocks_spec o totalLen rem (blkIdx + 1) out' hout' hinv'
    rw [show blkIdx + 1 + rem = blkIdx + (rem + 1) by omega] at ih
    exact ih

theorem rootOutputBytes_size (o : Output) (n : Nat) :
    (o.rootOutputBytes n).size = n := by
  unfold Output.rootOutputBytes
  have h0 : (ByteArray.emptyWithCapacity n).size = min (0 * 64) n := rfl
  have h := (rootOutputBlocks_spec o n ((n + 63) / 64) 0
    (ByteArray.emptyWithCapacity n) h0 (fun _ hi => by rw [h0] at hi; simp at hi)).1
  rw [h, Nat.zero_add]
  omega

theorem rootOutputBytes_get (o : Output) (n : Nat)
    (i : Nat) (hi : i < (o.rootOutputBytes n).size) :
    (o.rootOutputBytes n).data[i]'hi =
      words16Byte (o.rootBlock (UInt64.ofNat (i / 64))) (i % 64) := by
  unfold Output.rootOutputBytes at hi ⊢
  have h0 : (ByteArray.emptyWithCapacity n).size = min (0 * 64) n := rfl
  exact (rootOutputBlocks_spec o n ((n + 63) / 64) 0
    (ByteArray.emptyWithCapacity n) h0 (fun _ hi => by rw [h0] at hi; simp at hi)).2 i hi

theorem blake3Xof_size (msg : ByteArray) (n : Nat) : (blake3Xof msg n).size = n :=
  rootOutputBytes_size _ n

theorem blake3Hash_size (msg : ByteArray) : (blake3Hash msg).size = 32 :=
  blake3Xof_size msg 32

theorem blake3KeyedHash_size (key32 msg : ByteArray) :
    (blake3KeyedHash key32 msg).size = 32 :=
  rootOutputBytes_size _ 32

theorem blake3DeriveKey_size (context : String) (keyMaterial : ByteArray) :
    (blake3DeriveKey context keyMaterial).size = 32 :=
  rootOutputBytes_size _ 32

theorem blake3Hash_eq_xof32 (msg : ByteArray) : blake3Hash msg = blake3Xof msg 32 := rfl

/-! ## XOF Prefix Consistency (`blake3Xof_prefix`, `blake3Xof_take_eq`) -/

/-- **XOF prefix consistency (pointwise)**: for any `m ≤ n`, the first `m` bytes of
`blake3Xof msg n` agree byte-for-byte with `blake3Xof msg m`. -/
theorem blake3Xof_prefix (msg : ByteArray) {m n : Nat} (_hmn : m ≤ n)
    (i : Nat) (hm : i < (blake3Xof msg m).size) (hn : i < (blake3Xof msg n).size) :
    (blake3Xof msg n).data[i]'hn = (blake3Xof msg m).data[i]'hm := by
  unfold blake3Xof at hm hn ⊢
  rw [rootOutputBytes_get, rootOutputBytes_get]

private theorem takeBytesLoop_spec (bs : ByteArray) :
    ∀ (rem j : Nat) (out : ByteArray),
      (takeBytesLoop bs rem j out).size = out.size + rem ∧
      ∀ (i : Nat) (hi : i < (takeBytesLoop bs rem j out).size),
        if h : i < out.size then
          (takeBytesLoop bs rem j out).data[i]'hi = out.data[i]'h
        else
          (takeBytesLoop bs rem j out).data[i]'hi = getByteD bs (j + (i - out.size))
  | 0, j, out => by
    unfold takeBytesLoop
    refine ⟨by omega, fun i hi => ?_⟩
    rw [dite_eq_left hi]
  | rem + 1, j, out => by
    unfold takeBytesLoop
    let b := getByteD bs j
    have ih := takeBytesLoop_spec bs rem (j + 1) (out.push b)
    have hsz : (takeBytesLoop bs rem (j + 1) (out.push b)).size = out.size + (rem + 1) := by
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

/-- **XOF prefix consistency (`ByteArray` equality)**: taking the first `m` bytes of
`blake3Xof msg n` (for `m ≤ n`) produces `blake3Xof msg m`. -/
theorem blake3Xof_take_eq (msg : ByteArray) {m n : Nat} (hmn : m ≤ n) :
    takeBytes (blake3Xof msg n) m = blake3Xof msg m := by
  have hspec := takeBytesLoop_spec (blake3Xof msg n) m 0 (ByteArray.emptyWithCapacity m)
  have hempty : (ByteArray.emptyWithCapacity m).size = 0 := rfl
  apply ba_ext
  · unfold takeBytes
    rw [hspec.1, hempty, Nat.zero_add, blake3Xof_size]
  · intro i h1 h2
    have hget := hspec.2 i h1
    have hnot : ¬ i < (ByteArray.emptyWithCapacity m).size := by rw [hempty]; omega
    rw [dite_eq_right hnot] at hget
    have hiN : i < (blake3Xof msg n).size := by
      rw [blake3Xof_size]; rw [blake3Xof_size] at h2; omega
    have h1' : (takeBytes (blake3Xof msg n) m).data[i]'h1 =
        (blake3Xof msg n).data[i]'hiN := by
      unfold takeBytes
      rw [hget, hempty, Nat.sub_zero, Nat.zero_add]
      unfold getByteD
      rw [dite_eq_left hiN]
    exact h1'.trans (blake3Xof_prefix msg hmn i h2 hiN)

/-! ## Nothing-Up-My-Sleeve IV Verification -/

/-- Exact fractional-square-root specification for a 32-bit IV word:
`q = ⌊√p⌋` (`q² < p < (q + 1)²`) and `iv = ⌊frac(√p) · 2³²⌋`, equivalently
`(q · 2³² + iv)² < p · 2⁶⁴ < (q · 2³² + iv + 1)²`. -/
def isFracSqrtU32 (p q : Nat) (iv : UInt32) : Prop :=
  q * q < p ∧ p < (q + 1) * (q + 1) ∧
  (q * 2 ^ 32 + iv.toNat) ^ 2 < p * 2 ^ 64 ∧
  p * 2 ^ 64 < (q * 2 ^ 32 + iv.toNat + 1) ^ 2

private theorem mkIv {p q n : Nat} {iv : UInt32}
    (hiv : iv.toNat = n)
    (hq1 : q * q < p) (hq2 : p < (q + 1) * (q + 1))
    (h1 : (q * 2 ^ 32 + n) ^ 2 < p * 2 ^ 64)
    (h2 : p * 2 ^ 64 < (q * 2 ^ 32 + n + 1) ^ 2) :
    isFracSqrtU32 p q iv := by
  unfold isFracSqrtU32; rw [hiv]; exact ⟨hq1, hq2, h1, h2⟩

/-- **Nothing-up-my-sleeve IV verification**: all 8 BLAKE3 IV words equal `⌊frac(√pᵢ) · 2³²⌋`
for the first 8 primes `[2, 3, 5, 7, 11, 13, 17, 19]`. -/
theorem blake3_iv_nothing_up_my_sleeve :
    isFracSqrtU32 2 1 blake3IV.w0 ∧
    isFracSqrtU32 3 1 blake3IV.w1 ∧
    isFracSqrtU32 5 2 blake3IV.w2 ∧
    isFracSqrtU32 7 2 blake3IV.w3 ∧
    isFracSqrtU32 11 3 blake3IV.w4 ∧
    isFracSqrtU32 13 3 blake3IV.w5 ∧
    isFracSqrtU32 17 4 blake3IV.w6 ∧
    isFracSqrtU32 19 4 blake3IV.w7 :=
  ⟨mkIv (n := 0x6A09E667) (by decide) (by decide) (by decide) (by decide) (by decide),
   mkIv (n := 0xBB67AE85) (by decide) (by decide) (by decide) (by decide) (by decide),
   mkIv (n := 0x3C6EF372) (by decide) (by decide) (by decide) (by decide) (by decide),
   mkIv (n := 0xA54FF53A) (by decide) (by decide) (by decide) (by decide) (by decide),
   mkIv (n := 0x510E527F) (by decide) (by decide) (by decide) (by decide) (by decide),
   mkIv (n := 0x9B05688C) (by decide) (by decide) (by decide) (by decide) (by decide),
   mkIv (n := 0x1F83D9AB) (by decide) (by decide) (by decide) (by decide) (by decide),
   mkIv (n := 0x5BE0CD19) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-! ## Domain Separation Theorems -/

/-- Bitmask covering the 3 operating-mode flags (`KEYED_HASH`, `DERIVE_KEY_CONTEXT`,
`DERIVE_KEY_MATERIAL`). -/
def modeMask : UInt32 :=
  flagKeyedHash ||| flagDeriveKeyContext ||| flagDeriveKeyMaterial

/-- All 7 BLAKE3 domain separation flags are nonzero and occupy mutually disjoint bit positions. -/
theorem flag_disjointness :
    flagChunkStart ≠ 0 ∧ flagChunkEnd ≠ 0 ∧ flagParent ≠ 0 ∧ flagRoot ≠ 0 ∧
    flagKeyedHash ≠ 0 ∧ flagDeriveKeyContext ≠ 0 ∧ flagDeriveKeyMaterial ≠ 0 ∧
    (flagChunkStart &&& flagChunkEnd = 0) ∧
    (flagChunkStart &&& flagParent = 0) ∧
    (flagChunkStart &&& flagRoot = 0) ∧
    (flagChunkEnd &&& flagParent = 0) ∧
    (flagChunkEnd &&& flagRoot = 0) ∧
    (flagParent &&& flagRoot = 0) ∧
    (flagKeyedHash &&& flagDeriveKeyContext = 0) ∧
    (flagKeyedHash &&& flagDeriveKeyMaterial = 0) ∧
    (flagDeriveKeyContext &&& flagDeriveKeyMaterial = 0) ∧
    ((flagChunkStart ||| flagChunkEnd ||| flagParent ||| flagRoot) &&& modeMask = 0) := by
  unfold flagChunkStart flagChunkEnd flagParent flagRoot
    flagKeyedHash flagDeriveKeyContext flagDeriveKeyMaterial modeMask
  decide

private theorem u32_or_and_eq (a b m : UInt32) (hb : b &&& m = 0) :
    (a ||| b) &&& m = a &&& m := by
  apply UInt32.toBitVec_inj.mp
  have hbv : b.toBitVec &&& m.toBitVec = 0#32 := by
    simpa [UInt32.toBitVec_and] using congrArg UInt32.toBitVec hb
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.and_or_distrib_right, hbv,
    BitVec.or_zero]

private theorem u32_or_and_self (a b : UInt32) : (a ||| b) &&& b = b := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.and_or_distrib_right,
    BitVec.and_self]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> rfl

private theorem chunkOutput_flags_mode (kw : CV8) (msg : ByteArray) (off len : Nat)
    (ctr : UInt64) (bf : UInt32) :
    (chunkOutput kw msg off len ctr bf).flags &&& modeMask = bf &&& modeMask := by
  unfold chunkOutput; dsimp only
  by_cases hp : ((if len == 0 then 1 else (len + 63) / 64) - 1 == 0) = true
  · rw [ite_eq_left hp]
    rw [show bf ||| flagChunkStart ||| flagChunkEnd =
        bf ||| (flagChunkStart ||| flagChunkEnd) by
      apply UInt32.toBitVec_inj.mp; simp only [UInt32.toBitVec_or, BitVec.or_assoc]]
    exact u32_or_and_eq bf (flagChunkStart ||| flagChunkEnd) modeMask (by decide)
  · rw [ite_eq_right hp]
    exact u32_or_and_eq bf flagChunkEnd modeMask (by decide)

private theorem finalizeStack_flags_mode (kw : CV8) (bf : UInt32) :
    ∀ (stack : List CV8) (out : Output),
      out.flags &&& modeMask = bf &&& modeMask →
      (finalizeStack kw bf stack out).flags &&& modeMask = bf &&& modeMask
  | [], _, hout => hout
  | leftCV :: rest, out, _ => by
    unfold finalizeStack
    apply finalizeStack_flags_mode kw bf rest
    unfold parentOutput; dsimp only
    exact u32_or_and_eq bf flagParent modeMask (by decide)

theorem blake3RootOutput_rootFlags_mode (kw : CV8) (bf : UInt32) (msg : ByteArray) :
    ((blake3RootOutput kw bf msg).flags ||| flagRoot) &&& modeMask = bf &&& modeMask := by
  rw [u32_or_and_eq _ flagRoot modeMask (by decide)]
  unfold blake3RootOutput
  exact finalizeStack_flags_mode kw bf _ _ (chunkOutput_flags_mode _ _ _ _ _ _)

/-- **Operating-mode domain separation**: root compression flag words for standard hash,
keyed hash, derive-key context, and derive-key material are pairwise distinct for ALL inputs. -/
theorem blake3_domain_separation (key32 msg1 msg2 : ByteArray) (context : String) :
    let fStd := (blake3RootOutput blake3IV 0 msg1).flags ||| flagRoot
    let fKey := (blake3RootOutput (bytes32ToCV8 key32) flagKeyedHash msg2).flags ||| flagRoot
    let oCtx := blake3RootOutput blake3IV flagDeriveKeyContext context.toUTF8
    let fCtx := oCtx.flags ||| flagRoot
    let fMat := (blake3RootOutput oCtx.rootCV flagDeriveKeyMaterial msg2).flags ||| flagRoot
    fStd ≠ fKey ∧ fStd ≠ fCtx ∧ fStd ≠ fMat ∧
    fKey ≠ fCtx ∧ fKey ≠ fMat ∧ fCtx ≠ fMat := by
  dsimp only
  have hStd := blake3RootOutput_rootFlags_mode blake3IV 0 msg1
  have hKey := blake3RootOutput_rootFlags_mode (bytes32ToCV8 key32) flagKeyedHash msg2
  have hCtx := blake3RootOutput_rootFlags_mode blake3IV flagDeriveKeyContext context.toUTF8
  have hMat := blake3RootOutput_rootFlags_mode
    (blake3RootOutput blake3IV flagDeriveKeyContext context.toUTF8).rootCV
    flagDeriveKeyMaterial msg2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
    have h := congrArg (· &&& modeMask) heq
  · rw [hStd, hKey] at h; exact absurd h (by decide)
  · rw [hStd, hCtx] at h; exact absurd h (by decide)
  · rw [hStd, hMat] at h; exact absurd h (by decide)
  · rw [hKey, hCtx] at h; exact absurd h (by decide)
  · rw [hKey, hMat] at h; exact absurd h (by decide)
  · rw [hCtx, hMat] at h; exact absurd h (by decide)

private theorem mergeStack_nonempty (kw : CV8) (bf : UInt32) :
    ∀ (stack : List CV8) (cv : CV8) (tc : Nat), mergeStack kw bf stack cv tc ≠ []
  | [], _, _ => by unfold mergeStack; intro h; exact nomatch h
  | leftCV :: rest, cv, tc => by
    unfold mergeStack
    split
    · exact mergeStack_nonempty kw bf rest _ _
    · intro h; exact nomatch h

private theorem processPrefixChunks_nonempty (kw : CV8) (bf : UInt32) (msg : ByteArray) :
    ∀ (rem idx : Nat) (stack : List CV8),
      stack ≠ [] → processPrefixChunks kw bf msg rem idx stack ≠ []
  | 0, _, _, hne => hne
  | rem + 1, idx, stack, _ => by
    unfold processPrefixChunks
    exact processPrefixChunks_nonempty kw bf msg rem (idx + 1) _
      (mergeStack_nonempty kw bf stack _ _)

private theorem finalizeStack_parent_set (kw : CV8) (bf : UInt32) :
    ∀ (stack : List CV8) (out : Output),
      out.flags &&& flagParent = flagParent →
      (finalizeStack kw bf stack out).flags &&& flagParent = flagParent
  | [], _, h => h
  | leftCV :: rest, out, _ => by
    unfold finalizeStack
    apply finalizeStack_parent_set kw bf rest
    unfold parentOutput; dsimp only
    exact u32_or_and_self bf flagParent

private theorem chunkOutput_parent_clear (kw : CV8) (msg : ByteArray) (off len : Nat)
    (ctr : UInt64) (bf : UInt32) (hbf : bf &&& flagParent = 0) :
    (chunkOutput kw msg off len ctr bf).flags &&& flagParent = 0 := by
  unfold chunkOutput; dsimp only
  by_cases hp : ((if len == 0 then 1 else (len + 63) / 64) - 1 == 0) = true
  · rw [ite_eq_left hp]
    rw [show bf ||| flagChunkStart ||| flagChunkEnd =
        bf ||| (flagChunkStart ||| flagChunkEnd) by
      apply UInt32.toBitVec_inj.mp; simp only [UInt32.toBitVec_or, BitVec.or_assoc]]
    rw [u32_or_and_eq bf (flagChunkStart ||| flagChunkEnd) flagParent (by decide)]
    exact hbf
  · rw [ite_eq_right hp]
    rw [u32_or_and_eq bf flagChunkEnd flagParent (by decide)]
    exact hbf

/-- **Leaf-vs-parent root domain separation**: for any `bf` with `flagParent` clear, a
single-chunk message (`≤ 1024` bytes) has `flagParent` clear on its root compression, whereas any
multi-chunk message (`> 1024` bytes) has `flagParent` set on its root compression. -/
theorem parent_vs_chunk_separation (kw : CV8) (bf : UInt32) (hbf : bf &&& flagParent = 0)
    (m1 m2 : ByteArray) (h1 : m1.size ≤ 1024) (h2 : 1024 < m2.size) :
    ((blake3RootOutput kw bf m1).flags ||| flagRoot) &&& flagParent = 0 ∧
    ((blake3RootOutput kw bf m2).flags ||| flagRoot) &&& flagParent = flagParent := by
  constructor
  · rw [u32_or_and_eq _ flagRoot flagParent (by decide)]
    unfold blake3RootOutput; dsimp only
    have hp0 : (if m1.size == 0 then 1 else (m1.size + 1023) / 1024) - 1 = 0 := by
      split <;> rename_i h
      · rfl
      · have : m1.size ≠ 0 := fun h0 => h (beq_iff_eq.mpr h0)
        omega
    rw [hp0]
    unfold processPrefixChunks finalizeStack
    exact chunkOutput_parent_clear kw m1 0 _ 0 bf hbf
  · rw [u32_or_and_eq _ flagRoot flagParent (by decide)]
    unfold blake3RootOutput; dsimp only
    have hpos : 0 < (if m2.size == 0 then 1 else (m2.size + 1023) / 1024) - 1 := by
      have hne : (m2.size == 0) = false := by
        cases h : (m2.size == 0) with
        | false => rfl
        | true => have := beq_iff_eq.mp h; omega
      rw [hne, ite_eq_right (by decide : false ≠ true)]; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hk]
    unfold processPrefixChunks
    let cv0 := (chunkOutput kw m2 (0 * 1024) 1024 (UInt64.ofNat 0) bf).chainingValue
    let st0 := mergeStack kw bf [] cv0 1
    have hne := processPrefixChunks_nonempty kw bf m2 k 1 st0 (mergeStack_nonempty kw bf [] cv0 1)
    cases hst : processPrefixChunks kw bf m2 k 1 st0 with
    | nil => exact False.elim (hne hst)
    | cons leftCV rest =>
      unfold finalizeStack
      apply finalizeStack_parent_set kw bf rest
      unfold parentOutput; dsimp only
      exact u32_or_and_self bf flagParent

/-! ## Merkle Tree Parent/Leaf Binding & Compression Collision Reductions -/

/-- Complete input tuple to a single BLAKE3 compression producing an 8-word chaining value. -/
abbrev CompressInput := CV8 × Words16 × UInt64 × UInt32 × UInt32

/-- 8-word chaining value output of `compressWords` on a `CompressInput`. -/
def compressCV (x : CompressInput) : CV8 :=
  (compressWords x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).first8

private theorem nat_eq_of_le_bytes :
    ∀ (n a b : Nat), a < 256 ^ n → b < 256 ^ n →
      (∀ k < n, (a / 256 ^ k) % 256 = (b / 256 ^ k) % 256) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have hmod : a % 256 = b % 256 := by
      have h0 := h 0 (Nat.zero_lt_succ n)
      simp only [Nat.pow_zero, Nat.div_one] at h0
      exact h0
    have hdiv : a / 256 = b / 256 := by
      apply nat_eq_of_le_bytes n (a / 256) (b / 256)
        (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at ha; omega))
        (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at hb; omega))
      intro k hk
      have hk' := h (k + 1) (Nat.succ_lt_succ hk)
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      exact hk'
    omega

private theorem pow2_mul8_b3 (k : Nat) : 2 ^ (k * 8) = 256 ^ k := by
  rw [Nat.mul_comm, Nat.pow_mul]

private theorem u32_leByte_toNat (v : UInt32) (k : Nat) (hk : k < 4) :
    ((v >>> UInt32.ofNat (k * 8)).toUInt8).toNat = (v.toNat / 256 ^ k) % 256 := by
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hs : (UInt32.ofNat (k * 8)).toNat % 32 = k * 8 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  rw [hs, pow2_mul8_b3]

private theorem u32_eq_of_le_bytes (a b : UInt32)
    (h : ∀ k < 4, (a >>> UInt32.ofNat (k * 8)).toUInt8 =
      (b >>> UInt32.ofNat (k * 8)).toUInt8) : a = b := by
  apply UInt32.toNat_inj.mp
  apply nat_eq_of_le_bytes 4 a.toNat b.toNat a.toBitVec.isLt b.toBitVec.isLt
  intro k hk
  have hn := congrArg UInt8.toNat (h k hk)
  rwa [u32_leByte_toNat a k hk, u32_leByte_toNat b k hk] at hn

private theorem ba_data_get_eq {a b : ByteArray} (h : a = b) (j : Nat)
    (h1 : j < a.size) (h2 : j < b.size) :
    a.data[j]'h1 = b.data[j]'h2 := by
  subst h; rfl

private theorem words16_first8_eq {a b : Words16}
    (h : ∀ w < 8, getWord16 a w = getWord16 b w) : a.first8 = b.first8 := by
  have h0 : a.w0 = b.w0 := h 0 (by decide)
  have h1 : a.w1 = b.w1 := h 1 (by decide)
  have h2 : a.w2 = b.w2 := h 2 (by decide)
  have h3 : a.w3 = b.w3 := h 3 (by decide)
  have h4 : a.w4 = b.w4 := h 4 (by decide)
  have h5 : a.w5 = b.w5 := h 5 (by decide)
  have h6 : a.w6 = b.w6 := h 6 (by decide)
  have h7 : a.w7 = b.w7 := h 7 (by decide)
  unfold Words16.first8
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem rootOutputBytes32_eq_imp_rootCV_eq {o1 o2 : Output}
    (h : o1.rootOutputBytes 32 = o2.rootOutputBytes 32) : o1.rootCV = o2.rootCV := by
  have hbyte : ∀ j < 32, words16Byte (o1.rootBlock 0) j = words16Byte (o2.rootBlock 0) j := by
    intro j hj
    have h1 : j < (o1.rootOutputBytes 32).size := by rw [rootOutputBytes_size]; exact hj
    have h2 : j < (o2.rootOutputBytes 32).size := by rw [rootOutputBytes_size]; exact hj
    have hdata := ba_data_get_eq h j h1 h2
    rw [rootOutputBytes_get, rootOutputBytes_get] at hdata
    have hdiv : j / 64 = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : j % 64 = j := Nat.mod_eq_of_lt (by omega)
    rw [hdiv, hmod] at hdata
    exact hdata
  have hword : ∀ w < 8, getWord16 (o1.rootBlock 0) w = getWord16 (o2.rootBlock 0) w := by
    intro w hw
    apply u32_eq_of_le_bytes
    intro k hk
    have hb := hbyte (w * 4 + k) (by omega)
    unfold words16Byte at hb
    have hdiv : (w * 4 + k) / 4 = w := by
      rw [Nat.mul_comm w 4, Nat.mul_add_div (by decide : 0 < 4),
        Nat.div_eq_of_lt hk, Nat.add_zero]
    have hmod : (w * 4 + k) % 4 = k := by
      rw [Nat.mul_comm w 4, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    rw [hdiv, hmod] at hb
    exact hb
  exact words16_first8_eq hword

private theorem u8_toUInt32_toNat (b : UInt8) : b.toUInt32.toNat = b.toNat := by
  rw [UInt8.toNat_toUInt32]

private theorem u32_shl_testBit (x s : UInt32) (hs : s.toNat < 32) {i : Nat} (hi : i < 32) :
    (x <<< s).toNat.testBit i = (decide (s.toNat ≤ i) && x.toNat.testBit (i - s.toNat)) := by
  rw [UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hs, Nat.testBit_mod_two_pow,
    decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft]

private theorem u8_testBit_high (b : UInt8) {i : Nat} (hi : 8 ≤ i) :
    b.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) hi))

private theorem packLE32_injective {a0 a1 a2 a3 b0 b1 b2 b3 : UInt8}
    (h : packLE32 a0 a1 a2 a3 = packLE32 b0 b1 b2 b3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have htb : ∀ i < 32,
      (packLE32 a0 a1 a2 a3).toNat.testBit i = (packLE32 b0 b1 b2 b3).toNat.testBit i :=
    fun i _ => congrArg (fun x => x.toNat.testBit i) h
  have hbyte : ∀ (k : Nat) (hk : k < 8),
      a0.toNat.testBit k = b0.toNat.testBit k ∧
      a1.toNat.testBit k = b1.toNat.testBit k ∧
      a2.toNat.testBit k = b2.toNat.testBit k ∧
      a3.toNat.testBit k = b3.toNat.testBit k := by
    intro k hk
    have h0 := htb k (by omega)
    have h1 := htb (8 + k) (by omega)
    have h2 := htb (16 + k) (by omega)
    have h3 := htb (24 + k) (by omega)
    unfold packLE32 at h0 h1 h2 h3
    simp only [UInt32.toNat_or, Nat.testBit_or,
      u32_shl_testBit _ 8 (by decide) (by omega : k < 32),
      u32_shl_testBit _ 16 (by decide) (by omega : k < 32),
      u32_shl_testBit _ 24 (by decide) (by omega : k < 32),
      u32_shl_testBit _ 8 (by decide) (by omega : 8 + k < 32),
      u32_shl_testBit _ 16 (by decide) (by omega : 8 + k < 32),
      u32_shl_testBit _ 24 (by decide) (by omega : 8 + k < 32),
      u32_shl_testBit _ 8 (by decide) (by omega : 16 + k < 32),
      u32_shl_testBit _ 16 (by decide) (by omega : 16 + k < 32),
      u32_shl_testBit _ 24 (by decide) (by omega : 16 + k < 32),
      u32_shl_testBit _ 8 (by decide) (by omega : 24 + k < 32),
      u32_shl_testBit _ 16 (by decide) (by omega : 24 + k < 32),
      u32_shl_testBit _ 24 (by decide) (by omega : 24 + k < 32),
      u8_toUInt32_toNat] at h0 h1 h2 h3
    have d8 : (8 : UInt32).toNat = 8 := rfl
    have d16 : (16 : UInt32).toNat = 16 := rfl
    have d24 : (24 : UInt32).toNat = 24 := rfl
    rw [d8, d16, d24] at h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [decide_eq_false (by omega : ¬ 8 ≤ k),
        decide_eq_false (by omega : ¬ 16 ≤ k),
        decide_eq_false (by omega : ¬ 24 ≤ k),
        Bool.false_and, Bool.or_false] at h0
      exact h0
    · simp only [u8_testBit_high _ (by omega : 8 ≤ 8 + k),
        decide_eq_true (by omega : 8 ≤ 8 + k),
        decide_eq_false (by omega : ¬ 16 ≤ 8 + k),
        decide_eq_false (by omega : ¬ 24 ≤ 8 + k),
        show 8 + k - 8 = k by omega,
        Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false] at h1
      exact h1
    · simp only [u8_testBit_high _ (by omega : 8 ≤ 16 + k),
        u8_testBit_high _ (by omega : 8 ≤ 16 + k - 8),
        decide_eq_true (by omega : 8 ≤ 16 + k),
        decide_eq_true (by omega : 16 ≤ 16 + k),
        decide_eq_false (by omega : ¬ 24 ≤ 16 + k),
        show 16 + k - 16 = k by omega,
        Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false] at h2
      exact h2
    · simp only [u8_testBit_high _ (by omega : 8 ≤ 24 + k),
        u8_testBit_high _ (by omega : 8 ≤ 24 + k - 8),
        u8_testBit_high _ (by omega : 8 ≤ 24 + k - 16),
        decide_eq_true (by omega : 8 ≤ 24 + k),
        decide_eq_true (by omega : 16 ≤ 24 + k),
        decide_eq_true (by omega : 24 ≤ 24 + k),
        show 24 + k - 24 = k by omega,
        Bool.true_and, Bool.false_or] at h3
      exact h3
  have eqU8 : ∀ (x y : UInt8), (∀ k < 8, x.toNat.testBit k = y.toNat.testBit k) → x = y := by
    intro x y hxy
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · exact hxy i hi
    · rw [u8_testBit_high x (by omega), u8_testBit_high y (by omega)]
  exact ⟨eqU8 _ _ fun k hk => (hbyte k hk).1,
         eqU8 _ _ fun k hk => (hbyte k hk).2.1,
         eqU8 _ _ fun k hk => (hbyte k hk).2.2.1,
         eqU8 _ _ fun k hk => (hbyte k hk).2.2.2⟩

private theorem readBlockWords_injective {m1 m2 : ByteArray} {off1 off2 len : Nat}
    (hlen : len ≤ 64)
    (heq : readBlockWords m1 off1 len = readBlockWords m2 off2 len) :
    ∀ k < len, getByteD m1 (off1 + k) = getByteD m2 (off2 + k) := by
  intro k hk
  have hw : readBlockWord m1 off1 len (k / 4) = readBlockWord m2 off2 len (k / 4) := by
    have hdiv : k / 4 < 16 := by omega
    have hget := congrArg (fun w => getWord16 w (k / 4)) heq
    rcases (show k / 4 = 0 ∨ k / 4 = 1 ∨ k / 4 = 2 ∨ k / 4 = 3 ∨
        k / 4 = 4 ∨ k / 4 = 5 ∨ k / 4 = 6 ∨ k / 4 = 7 ∨
        k / 4 = 8 ∨ k / 4 = 9 ∨ k / 4 = 10 ∨ k / 4 = 11 ∨
        k / 4 = 12 ∨ k / 4 = 13 ∨ k / 4 = 14 ∨ k / 4 = 15 by omega) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      · rw [h] at hget ⊢; exact hget
  unfold readBlockWord at hw
  have ⟨h0, h1, h2, h3⟩ := packLE32_injective hw
  have hbb : blockByteU8 m1 off1 len k = blockByteU8 m2 off2 len k := by
    rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with
      hr | hr | hr | hr
    · rwa [show k / 4 * 4 = k by omega] at h0
    · rwa [show k / 4 * 4 + 1 = k by omega] at h1
    · rwa [show k / 4 * 4 + 2 = k by omega] at h2
    · rwa [show k / 4 * 4 + 3 = k by omega] at h3
  unfold blockByteU8 at hbb
  rwa [ite_eq_left hk, ite_eq_left hk] at hbb

/-- **Parent-vs-leaf Merkle binding reduction**: any collision between a single-chunk message
(`≤ 1024` bytes) and a multi-chunk message (`> 1024` bytes) directly yields a `compressCV`
collision with distinct domain flags (`flagParent` clear vs set). -/
theorem parent_leaf_collision_reduction (m1 m2 : ByteArray)
    (h1 : m1.size ≤ 1024) (h2 : 1024 < m2.size)
    (hcol : blake3Hash m1 = blake3Hash m2) :
    ∃ x1 x2 : CompressInput, x1 ≠ x2 ∧ compressCV x1 = compressCV x2 := by
  let o1 := blake3RootOutput blake3IV 0 m1
  let o2 := blake3RootOutput blake3IV 0 m2
  have hcv : o1.rootCV = o2.rootCV := rootOutputBytes32_eq_imp_rootCV_eq hcol
  have hsep := parent_vs_chunk_separation blake3IV 0 (by decide) m1 m2 h1 h2
  refine ⟨(o1.inputCV, o1.blockWords, 0, o1.blockLen, o1.flags ||| flagRoot),
          (o2.inputCV, o2.blockWords, 0, o2.blockLen, o2.flags ||| flagRoot), ?_, hcv⟩
  intro heq
  have hf : (o1.flags ||| flagRoot) = (o2.flags ||| flagRoot) :=
    congrArg (fun x : CompressInput => x.2.2.2.2) heq
  have hfp := congrArg (· &&& flagParent) hf
  rw [hsep.1, hsep.2] at hfp
  exact absurd hfp (by decide)

private def chunkChain (msg : ByteArray) (chunkOff : Nat) (chunkCtr : UInt64)
    (baseFlags : UInt32) (kw : CV8) : Nat → CV8
  | 0 => kw
  | k + 1 =>
    let blkFlags := if k == 0 then baseFlags ||| flagChunkStart else baseFlags
    let m := readBlockWords msg (chunkOff + k * 64) 64
    compressCV (chunkChain msg chunkOff chunkCtr baseFlags kw k, m, chunkCtr, 64, blkFlags)

private theorem chunkCompressBlocks_eq_chunkChain (msg : ByteArray) (chunkOff : Nat)
    (chunkCtr : UInt64) (baseFlags : UInt32) (kw : CV8) :
    ∀ (rem idx : Nat),
      chunkCompressBlocks msg chunkOff chunkCtr baseFlags rem idx
        (chunkChain msg chunkOff chunkCtr baseFlags kw idx) =
      chunkChain msg chunkOff chunkCtr baseFlags kw (idx + rem)
  | 0, idx => by unfold chunkCompressBlocks; rw [Nat.add_zero]
  | rem + 1, idx => by
    unfold chunkCompressBlocks
    have ih := chunkCompressBlocks_eq_chunkChain msg chunkOff chunkCtr baseFlags kw rem (idx + 1)
    rw [show idx + 1 + rem = idx + (rem + 1) by omega] at ih
    exact ih

private theorem chunkChain_collision (m1 m2 : ByteArray) (off1 off2 : Nat)
    (ctr : UInt64) (bf : UInt32) (hbf : bf &&& flagChunkStart = 0) (kw : CV8) :
    ∀ (p1 p2 : Nat), 0 < p1 → 0 < p2 →
      chunkChain m1 off1 ctr bf kw p1 = chunkChain m2 off2 ctr bf kw p2 →
      (p1 ≠ p2 ∨ ∃ b < p1, readBlockWords m1 (off1 + b * 64) 64 ≠
        readBlockWords m2 (off2 + b * 64) 64) →
      ∃ x1 x2 : CompressInput, x1 ≠ x2 ∧ compressCV x1 = compressCV x2
  | 0, _, h1, _, _, _ => by omega
  | _, 0, _, h2, _, _ => by omega
  | 1, 1, _, _, hcv, hdiff => by
    rcases hdiff with hne | ⟨b, hb, hblk⟩
    · exact False.elim (hne rfl)
    · have hb0 : b = 0 := by omega
      subst hb0
      refine ⟨(kw, readBlockWords m1 (off1 + 0 * 64) 64, ctr, 64, bf ||| flagChunkStart),
              (kw, readBlockWords m2 (off2 + 0 * 64) 64, ctr, 64, bf ||| flagChunkStart),
              ?_, hcv⟩
      intro heq
      exact hblk (congrArg (fun x : CompressInput => x.2.1) heq)
  | 1, q2 + 2, _, _, hcv, _ => by
    refine ⟨(kw, readBlockWords m1 (off1 + 0 * 64) 64, ctr, 64, bf ||| flagChunkStart),
            (chunkChain m2 off2 ctr bf kw (q2 + 1),
              readBlockWords m2 (off2 + (q2 + 1) * 64) 64, ctr, 64, bf),
            ?_, hcv⟩
    intro heq
    have hf : (bf ||| flagChunkStart) = bf := congrArg (fun x : CompressInput => x.2.2.2.2) heq
    have hcs := congrArg (· &&& flagChunkStart) hf
    rw [u32_or_and_self bf flagChunkStart, hbf] at hcs
    exact absurd hcs (by decide)
  | q1 + 2, 1, _, _, hcv, _ => by
    refine ⟨(chunkChain m1 off1 ctr bf kw (q1 + 1),
              readBlockWords m1 (off1 + (q1 + 1) * 64) 64, ctr, 64, bf),
            (kw, readBlockWords m2 (off2 + 0 * 64) 64, ctr, 64, bf ||| flagChunkStart),
            ?_, hcv⟩
    intro heq
    have hf : bf = (bf ||| flagChunkStart) := congrArg (fun x : CompressInput => x.2.2.2.2) heq
    have hcs := congrArg (· &&& flagChunkStart) hf
    rw [u32_or_and_self bf flagChunkStart, hbf] at hcs
    exact absurd hcs (by decide)
  | q1 + 2, q2 + 2, _, _, hcv, hdiff => by
    let x1 : CompressInput :=
      (chunkChain m1 off1 ctr bf kw (q1 + 1),
        readBlockWords m1 (off1 + (q1 + 1) * 64) 64, ctr, 64, bf)
    let x2 : CompressInput :=
      (chunkChain m2 off2 ctr bf kw (q2 + 1),
        readBlockWords m2 (off2 + (q2 + 1) * 64) 64, ctr, 64, bf)
    by_cases hx : x1 = x2
    · have hcvPrev : chunkChain m1 off1 ctr bf kw (q1 + 1) =
          chunkChain m2 off2 ctr bf kw (q2 + 1) := congrArg Prod.fst hx
      have hblkLast : readBlockWords m1 (off1 + (q1 + 1) * 64) 64 =
          readBlockWords m2 (off2 + (q2 + 1) * 64) 64 :=
        congrArg (fun x : CompressInput => x.2.1) hx
      apply chunkChain_collision m1 m2 off1 off2 ctr bf hbf kw (q1 + 1) (q2 + 1)
        (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hcvPrev
      rcases hdiff with hne | ⟨b, hb, hblk⟩
      · left; omega
      · by_cases hqeq : q1 = q2
        · subst hqeq
          by_cases hbl : b = q1 + 1
          · subst hbl; exact False.elim (hblk hblkLast)
          · right; exact ⟨b, by omega, hblk⟩
        · left; omega
    · exact ⟨x1, x2, hx, hcv⟩

private theorem chunk_output_collision {m1 m2 : ByteArray} {off1 off2 len1 len2 : Nat}
    {kw : CV8} {ctr : UInt64} {bf : UInt32} (hbf : bf &&& flagChunkStart = 0)
    (hl1 : len1 ≤ 1024) (hl2 : len2 ≤ 1024) (extraFlag : UInt32)
    (hef : extraFlag &&& flagChunkStart = 0) (outCtr : UInt64)
    (hcv : compressCV
      ((chunkOutput kw m1 off1 len1 ctr bf).inputCV,
       (chunkOutput kw m1 off1 len1 ctr bf).blockWords,
       outCtr,
       (chunkOutput kw m1 off1 len1 ctr bf).blockLen,
       (chunkOutput kw m1 off1 len1 ctr bf).flags ||| extraFlag) =
      compressCV
      ((chunkOutput kw m2 off2 len2 ctr bf).inputCV,
       (chunkOutput kw m2 off2 len2 ctr bf).blockWords,
       outCtr,
       (chunkOutput kw m2 off2 len2 ctr bf).blockLen,
       (chunkOutput kw m2 off2 len2 ctr bf).flags ||| extraFlag))
    (hdiff : len1 ≠ len2 ∨ ∃ k < len1, getByteD m1 (off1 + k) ≠ getByteD m2 (off2 + k)) :
    ∃ x1 x2 : CompressInput, x1 ≠ x2 ∧ compressCV x1 = compressCV x2 := by
  let o1 := chunkOutput kw m1 off1 len1 ctr bf
  let o2 := chunkOutput kw m2 off2 len2 ctr bf
  let x1 : CompressInput := (o1.inputCV, o1.blockWords, outCtr, o1.blockLen, o1.flags ||| extraFlag)
  let x2 : CompressInput := (o2.inputCV, o2.blockWords, outCtr, o2.blockLen, o2.flags ||| extraFlag)
  by_cases hx : x1 = x2
  · have hcvIn : o1.inputCV = o2.inputCV := congrArg Prod.fst hx
    have hblkIn : o1.blockWords = o2.blockWords := congrArg (fun x : CompressInput => x.2.1) hx
    have hblenIn : o1.blockLen = o2.blockLen :=
      congrArg (fun x : CompressInput => x.2.2.2.1) hx
    have hflgIn : (o1.flags ||| extraFlag) = (o2.flags ||| extraFlag) :=
      congrArg (fun x : CompressInput => x.2.2.2.2) hx
    let p1 := (if len1 == 0 then 1 else (len1 + 63) / 64) - 1
    let p2 := (if len2 == 0 then 1 else (len2 + 63) / 64) - 1
    have hp1Bound : len1 - p1 * 64 ≤ 64 := by
      dsimp only [p1]; split <;> rename_i h
      · have := beq_iff_eq.mp h; omega
      · have : len1 ≠ 0 := fun h0 => h (beq_iff_eq.mpr h0); omega
    have hp2Bound : len2 - p2 * 64 ≤ 64 := by
      dsimp only [p2]; split <;> rename_i h
      · have := beq_iff_eq.mp h; omega
      · have : len2 ≠ 0 := fun h0 => h (beq_iff_eq.mpr h0); omega
    have hlastLenEq : len1 - p1 * 64 = len2 - p2 * 64 := by
      have hblNat := congrArg UInt32.toNat hblenIn
      dsimp only [o1, o2, chunkOutput] at hblNat
      change (UInt32.ofNat (len1 - p1 * 64)).toNat =
        (UInt32.ofNat (len2 - p2 * 64)).toNat at hblNat
      rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp1Bound (by decide)),
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp2Bound (by decide))] at hblNat
      exact hblNat
    have hp12Zero : p1 = 0 ↔ p2 = 0 := by
      have hcsEq := congrArg (· &&& flagChunkStart) hflgIn
      rw [u32_or_and_eq _ extraFlag flagChunkStart hef,
        u32_or_and_eq _ extraFlag flagChunkStart hef] at hcsEq
      dsimp only [o1, o2, chunkOutput] at hcsEq
      have hset : (bf ||| flagChunkStart ||| flagChunkEnd) &&& flagChunkStart = flagChunkStart := by
        rw [u32_or_and_eq _ flagChunkEnd flagChunkStart (by decide)]
        exact u32_or_and_self bf flagChunkStart
      have hclr : (bf ||| flagChunkEnd) &&& flagChunkStart = 0 := by
        rw [u32_or_and_eq bf flagChunkEnd flagChunkStart (by decide)]
        exact hbf
      by_cases h1z : p1 = 0 <;> by_cases h2z : p2 = 0
      · exact ⟨fun _ => h2z, fun _ => h1z⟩
      · exfalso
        have b1 : (p1 == 0) = true := beq_iff_eq.mpr h1z
        have b2 : (p2 == 0) = false := by
          cases h : (p2 == 0) with
          | false => rfl
          | true => exact False.elim (h2z (beq_iff_eq.mp h))
        change (if p1 == 0 then bf ||| flagChunkStart ||| flagChunkEnd else bf ||| flagChunkEnd)
            &&& flagChunkStart =
          (if p2 == 0 then bf ||| flagChunkStart ||| flagChunkEnd else bf ||| flagChunkEnd)
            &&& flagChunkStart at hcsEq
        rw [b1, b2, ite_eq_left rfl, ite_eq_right (by decide : false ≠ true)] at hcsEq
        rw [hset, hclr] at hcsEq; exact absurd hcsEq (by decide)
      · exfalso
        have b1 : (p1 == 0) = false := by
          cases h : (p1 == 0) with
          | false => rfl
          | true => exact False.elim (h1z (beq_iff_eq.mp h))
        have b2 : (p2 == 0) = true := beq_iff_eq.mpr h2z
        change (if p1 == 0 then bf ||| flagChunkStart ||| flagChunkEnd else bf ||| flagChunkEnd)
            &&& flagChunkStart =
          (if p2 == 0 then bf ||| flagChunkStart ||| flagChunkEnd else bf ||| flagChunkEnd)
            &&& flagChunkStart at hcsEq
        rw [b1, b2, ite_eq_right (by decide : false ≠ true), ite_eq_left rfl] at hcsEq
        rw [hclr, hset] at hcsEq; exact absurd hcsEq (by decide)
      · exact ⟨fun h => False.elim (h1z h), fun h => False.elim (h2z h)⟩
    have hlastBytes : ∀ k < len1 - p1 * 64,
        getByteD m1 (off1 + p1 * 64 + k) = getByteD m2 (off2 + p2 * 64 + k) := by
      have hbw : readBlockWords m1 (off1 + p1 * 64) (len1 - p1 * 64) =
          readBlockWords m2 (off2 + p2 * 64) (len1 - p1 * 64) := by
        have hblk' : readBlockWords m1 (off1 + p1 * 64) (len1 - p1 * 64) =
            readBlockWords m2 (off2 + p2 * 64) (len2 - p2 * 64) := hblkIn
        rwa [← hlastLenEq] at hblk'
      exact readBlockWords_injective hp1Bound hbw
    by_cases hp1z : p1 = 0
    · have hp2z : p2 = 0 := hp12Zero.mp hp1z
      have hlenEq : len1 = len2 := by rw [hp1z, hp2z] at hlastLenEq; omega
      rcases hdiff with hne | ⟨k, hk, hkb⟩
      · exact False.elim (hne hlenEq)
      · exfalso
        have hkeq := hlastBytes k (by rw [hp1z]; omega)
        rw [hp1z, hp2z, Nat.zero_mul, Nat.add_zero, Nat.add_zero] at hkeq
        exact hkb hkeq
    · have hp2nz : p2 ≠ 0 := fun h => hp1z (hp12Zero.mpr h)
      have hcc : chunkChain m1 off1 ctr bf kw p1 = chunkChain m2 off2 ctr bf kw p2 := by
        have e1 := chunkCompressBlocks_eq_chunkChain m1 off1 ctr bf kw p1 0
        have e2 := chunkCompressBlocks_eq_chunkChain m2 off2 ctr bf kw p2 0
        rw [Nat.zero_add] at e1 e2
        rw [← e1, ← e2]
        exact hcvIn
      apply chunkChain_collision m1 m2 off1 off2 ctr bf hbf kw p1 p2
        (Nat.pos_of_ne_zero hp1z) (Nat.pos_of_ne_zero hp2nz) hcc
      by_cases hpeq : p1 = p2
      · right
        have hlenEq : len1 = len2 := by
          have hp1le : p1 * 64 ≤ len1 := by
            dsimp only [p1]; split <;> rename_i h
            · have := beq_iff_eq.mp h; omega
            · have : len1 ≠ 0 := fun h0 => h (beq_iff_eq.mpr h0); omega
          have hp2le : p2 * 64 ≤ len2 := by
            dsimp only [p2]; split <;> rename_i h
            · have := beq_iff_eq.mp h; omega
            · have : len2 ≠ 0 := fun h0 => h (beq_iff_eq.mpr h0); omega
          omega
        rcases hdiff with hne | ⟨k, hk, hkb⟩
        · exact False.elim (hne hlenEq)
        · by_cases hkin : k < p1 * 64
          · refine ⟨k / 64, by omega, fun heqb => ?_⟩
            have hbi := readBlockWords_injective (by decide : 64 ≤ 64) heqb (k % 64)
              (Nat.mod_lt _ (by decide))
            have hidx1 : off1 + k / 64 * 64 + k % 64 = off1 + k := by omega
            have hidx2 : off2 + k / 64 * 64 + k % 64 = off2 + k := by omega
            rw [hidx1, hidx2] at hbi
            exact hkb hbi
          · exfalso
            have hkl := hlastBytes (k - p1 * 64) (by omega)
            rw [show off1 + p1 * 64 + (k - p1 * 64) = off1 + k by omega,
              show off2 + p2 * 64 + (k - p1 * 64) = off2 + k by omega] at hkl
            exact hkb hkl
      · left; exact hpeq
  · exact ⟨x1, x2, hx, hcv⟩

private theorem exists_ne_byte :
    ∀ (n : Nat) (f g : Nat → UInt8),
      (¬ ∀ k < n, f k = g k) → ∃ k < n, f k ≠ g k
  | 0, _, _, h => False.elim (h fun _ hk => absurd hk (Nat.not_lt_zero _))
  | n + 1, f, g, h =>
    if hlast : f n = g n then
      let ⟨k, hk, hne⟩ := exists_ne_byte n f g fun hall =>
        h fun j hj => by
          by_cases hjn : j = n
          · subst hjn; exact hlast
          · exact hall j (by omega)
      ⟨k, Nat.lt_succ_of_lt hk, hne⟩
    else
      ⟨n, Nat.lt_succ_self n, hlast⟩

/-- **Single-chunk collision reduction**: any collision `blake3Hash m1 = blake3Hash m2` between
two distinct messages `m1 ≠ m2` of length `≤ 1024` bytes reduces constructively to a
`compressCV` collision on some block compression. -/
theorem singleChunk_collision_reduction (m1 m2 : ByteArray)
    (h1 : m1.size ≤ 1024) (h2 : m2.size ≤ 1024)
    (hne : m1 ≠ m2) (hcol : blake3Hash m1 = blake3Hash m2) :
    ∃ x1 x2 : CompressInput, x1 ≠ x2 ∧ compressCV x1 = compressCV x2 := by
  have hrootEq : ∀ m : ByteArray, m.size ≤ 1024 →
      blake3RootOutput blake3IV 0 m = chunkOutput blake3IV m 0 m.size 0 0 := by
    intro m hm
    unfold blake3RootOutput; dsimp only
    have hp0 : (if m.size == 0 then 1 else (m.size + 1023) / 1024) - 1 = 0 := by
      split <;> rename_i h
      · rfl
      · have : m.size ≠ 0 := fun h0 => h (beq_iff_eq.mpr h0); omega
    rw [hp0]; rfl
  have hcv : (chunkOutput blake3IV m1 0 m1.size 0 0).rootCV =
      (chunkOutput blake3IV m2 0 m2.size 0 0).rootCV := by
    have hr := rootOutputBytes32_eq_imp_rootCV_eq hcol
    rwa [hrootEq m1 h1, hrootEq m2 h2] at hr
  have hdiff : m1.size ≠ m2.size ∨
      ∃ k < m1.size, getByteD m1 (0 + k) ≠ getByteD m2 (0 + k) := by
    by_cases hsz : m1.size = m2.size
    · right
      apply exists_ne_byte m1.size (fun k => getByteD m1 (0 + k)) (fun k => getByteD m2 (0 + k))
      intro hall
      apply hne
      apply ba_ext hsz
      intro i hi1 hi2
      have hk := hall i hi1
      rw [Nat.zero_add] at hk
      unfold getByteD at hk
      rwa [dite_eq_left hi1, dite_eq_left hi2] at hk
    · left; exact hsz
  exact chunk_output_collision (by decide) h1 h2 flagRoot (by decide) 0 hcv hdiff

private theorem parentOutput_blockWords_inj {l1 r1 l2 r2 kw : CV8} {bf : UInt32}
    (h : (parentOutput l1 r1 kw bf).blockWords = (parentOutput l2 r2 kw bf).blockWords) :
    l1 = l2 ∧ r1 = r2 := by
  cases l1; cases r1; cases l2; cases r2
  unfold parentOutput at h; dsimp only at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem chunkOutput_compressCV_zero {kw : CV8} {m1 m2 : ByteArray}
    {off len1 len2 : Nat} {ctr : UInt64} {bf : UInt32}
    (h : (chunkOutput kw m1 off len1 ctr bf).chainingValue =
         (chunkOutput kw m2 off len2 ctr bf).chainingValue) :
    compressCV
      ((chunkOutput kw m1 off len1 ctr bf).inputCV,
       (chunkOutput kw m1 off len1 ctr bf).blockWords,
       ctr,
       (chunkOutput kw m1 off len1 ctr bf).blockLen,
       (chunkOutput kw m1 off len1 ctr bf).flags ||| 0) =
    compressCV
      ((chunkOutput kw m2 off len2 ctr bf).inputCV,
       (chunkOutput kw m2 off len2 ctr bf).blockWords,
       ctr,
       (chunkOutput kw m2 off len2 ctr bf).blockLen,
       (chunkOutput kw m2 off len2 ctr bf).flags ||| 0) := by
  have hz : ∀ u : UInt32, u ||| 0 = u := fun u => by
    apply UInt32.toBitVec_inj.mp; rw [UInt32.toBitVec_or]; exact BitVec.or_zero
  rw [hz, hz]
  obtain ⟨o1, ho1⟩ : ∃ o, o = chunkOutput kw m1 off len1 ctr bf := ⟨_, rfl⟩
  obtain ⟨o2, ho2⟩ : ∃ o, o = chunkOutput kw m2 off len2 ctr bf := ⟨_, rfl⟩
  have hc1 : o1.counter = ctr := by rw [ho1]; rfl
  have hc2 : o2.counter = ctr := by rw [ho2]; rfl
  rw [← ho1, ← ho2] at h ⊢
  unfold Output.chainingValue at h
  rw [hc1, hc2] at h
  exact h

/-- **Two-chunk Merkle tree collision reduction**: any collision `blake3Hash m1 = blake3Hash m2`
between two distinct 2-chunk messages (`1024 < size ≤ 2048`) reduces constructively to a
`compressCV` collision on either the root `PARENT` node or one of the two leaf chunks. -/
theorem twoChunk_collision_reduction (m1 m2 : ByteArray)
    (h1lo : 1024 < m1.size) (h1hi : m1.size ≤ 2048)
    (h2lo : 1024 < m2.size) (h2hi : m2.size ≤ 2048)
    (hne : m1 ≠ m2) (hcol : blake3Hash m1 = blake3Hash m2) :
    ∃ x1 x2 : CompressInput, x1 ≠ x2 ∧ compressCV x1 = compressCV x2 := by
  have hroot2 : ∀ m : ByteArray, 1024 < m.size → m.size ≤ 2048 →
      blake3RootOutput blake3IV 0 m =
        parentOutput
          (chunkOutput blake3IV m 0 1024 0 0).chainingValue
          (chunkOutput blake3IV m 1024 (m.size - 1024) 1 0).chainingValue
          blake3IV 0 := by
    intro m hlo hhi
    unfold blake3RootOutput; dsimp only
    have hne0 : (m.size == 0) = false := by
      cases h : (m.size == 0) with
      | false => rfl
      | true => have := beq_iff_eq.mp h; omega
    have hp1 : (if m.size == 0 then 1 else (m.size + 1023) / 1024) - 1 = 1 := by
      rw [hne0, ite_eq_right (by decide : false ≠ true)]; omega
    rw [hp1]; rfl
  let l1 := (chunkOutput blake3IV m1 0 1024 0 0).chainingValue
  let r1 := (chunkOutput blake3IV m1 1024 (m1.size - 1024) 1 0).chainingValue
  let l2 := (chunkOutput blake3IV m2 0 1024 0 0).chainingValue
  let r2 := (chunkOutput blake3IV m2 1024 (m2.size - 1024) 1 0).chainingValue
  have hcv : (parentOutput l1 r1 blake3IV 0).rootCV =
      (parentOutput l2 r2 blake3IV 0).rootCV := by
    have hr := rootOutputBytes32_eq_imp_rootCV_eq hcol
    rwa [hroot2 m1 h1lo h1hi, hroot2 m2 h2lo h2hi] at hr
  by_cases hlr : l1 = l2 ∧ r1 = r2
  · by_cases hc0 : ∀ k < 1024, getByteD m1 (0 + k) = getByteD m2 (0 + k)
    · have hdiff1 : m1.size - 1024 ≠ m2.size - 1024 ∨
          ∃ k < m1.size - 1024, getByteD m1 (1024 + k) ≠ getByteD m2 (1024 + k) := by
        by_cases hsz : m1.size = m2.size
        · right
          apply exists_ne_byte (m1.size - 1024)
            (fun k => getByteD m1 (1024 + k)) (fun k => getByteD m2 (1024 + k))
          intro hc1
          apply hne
          apply ba_ext hsz
          intro i hi1 hi2
          by_cases hi1024 : i < 1024
          · have hk := hc0 i hi1024
            rw [Nat.zero_add] at hk; unfold getByteD at hk
            rwa [dite_eq_left hi1, dite_eq_left hi2] at hk
          · have hk := hc1 (i - 1024) (by omega)
            rw [show 1024 + (i - 1024) = i by omega] at hk
            unfold getByteD at hk
            rwa [dite_eq_left hi1, dite_eq_left hi2] at hk
        · left; omega
      exact chunk_output_collision (by decide) (by omega) (by omega) 0 (by decide) 1
        (chunkOutput_compressCV_zero hlr.2) hdiff1
    · have hdiff0 : (1024 : Nat) ≠ 1024 ∨
          ∃ k < 1024, getByteD m1 (0 + k) ≠ getByteD m2 (0 + k) :=
        Or.inr (exists_ne_byte 1024
          (fun k => getByteD m1 (0 + k)) (fun k => getByteD m2 (0 + k)) hc0)
      exact chunk_output_collision (by decide) (by omega) (by omega) 0 (by decide) 0
        (chunkOutput_compressCV_zero hlr.1) hdiff0
  · refine ⟨(blake3IV, (parentOutput l1 r1 blake3IV 0).blockWords, 0, 64,
              (0 ||| flagParent) ||| flagRoot),
            (blake3IV, (parentOutput l2 r2 blake3IV 0).blockWords, 0, 64,
              (0 ||| flagParent) ||| flagRoot),
            ?_, hcv⟩
    intro heq
    have hbw : (parentOutput l1 r1 blake3IV 0).blockWords =
        (parentOutput l2 r2 blake3IV 0).blockWords :=
      congrArg (fun x : CompressInput => x.2.1) heq
    exact hlr (parentOutput_blockWords_inj hbw)

end IxMP.Hash.Blake3
