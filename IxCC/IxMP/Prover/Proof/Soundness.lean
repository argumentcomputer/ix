import IxMP.Prover.V7Zk

/-!
# Soundness & Completeness Theorems for `IxMP.Prover.V7Zk`

All theorems are proved with zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`
and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxMP.Prover.Proof.Soundness

open IxMP.Field IxMP.Prover.V7Zk

/-! ## Header Exactness -/

theorem f902Header_exact : f902Header = ByteArray.mk #[0xF9, 0x02, 0x01, 0x00] := rfl

theorem f902Header_size : f902Header.size = 4 := rfl

private theorem array_getElem?_push_lt' {α : Type} (arr : Array α) (x : α) {j : Nat}
    (hj : j < arr.size) : (arr.push x)[j]? = arr[j]? := by
  rw [Array.getElem?_push_lt hj, Array.getElem?_eq_getElem hj]

private theorem array_push_append_toArray {α : Type} (acc : Array α) (x : α) (xs : List α) :
    acc.push x ++ xs.toArray = acc ++ (x :: xs).toArray := by
  apply Array.ext
  · simp [Array.size_append]
  · intro i hi1 hi2
    by_cases hlt : i < acc.size
    · rw [Array.getElem_append_left (by simp [Array.size_push]; omega),
          Array.getElem_append_left hlt,
          Array.getElem_push_lt hlt]
    · by_cases heq : i = acc.size
      · subst heq
        rw [Array.getElem_append_left (by simp [Array.size_push]),
            Array.getElem_append_right (Nat.le_refl _)]
        simp [Array.getElem_push_eq]
      · rw [Array.getElem_append_right (by simp [Array.size_push]; omega),
            Array.getElem_append_right (by omega)]
        simp [Array.size_push, show i - acc.size = (i - (acc.size + 1)) + 1 by omega]

/-! ## ByteArray & Primitive Framing Lemmas -/

private abbrev ba_append_assoc {a b c : ByteArray} : (a ++ b) ++ c = a ++ (b ++ c) :=
  ByteArray.append_assoc

private abbrev ba_empty_append {a : ByteArray} : ByteArray.empty ++ a = a :=
  ByteArray.empty_append

private abbrev ba_append_empty {a : ByteArray} : a ++ ByteArray.empty = a :=
  ByteArray.append_empty

private abbrev ba_size_append {a b : ByteArray} : (a ++ b).size = a.size + b.size :=
  ByteArray.size_append

private theorem ba_data_append_getElem? (a b : ByteArray) (i : Nat) :
    (a ++ b).data[i]? = if i < a.size then a.data[i]? else b.data[i - a.size]? := by
  rw [ByteArray.data_append, Array.getElem?_append]
  rfl

private theorem ba_size_data (a : ByteArray) : a.data.size = a.size := rfl

private theorem ba_extract_frame (pre mid post : ByteArray) :
    (pre ++ mid ++ post).extract pre.size (pre.size + mid.size) = mid := by
  apply ByteArray.ext
  rw [ByteArray.data_extract, ByteArray.data_append, ByteArray.data_append]
  apply Array.ext
  · simp only [Array.size_extract, Array.size_append, ba_size_data]; omega
  · intro i hi1 hi2
    rw [Array.getElem_extract]
    rw [Array.getElem_append_left (by simp only [Array.size_append, ba_size_data]; simp only [Array.size_extract, Array.size_append, ba_size_data] at hi1; omega)]
    rw [Array.getElem_append_right (by simp only [ba_size_data]; omega)]
    congr 1
    simp only [ba_size_data]; omega

private theorem readU8?_frame (pre post : ByteArray) (b : UInt8) :
    readU8? (pre ++ encU8 b ++ post) pre.size = some (b, pre.size + 1) := by
  unfold readU8? encU8
  rw [ba_data_append_getElem?]
  have hlt : pre.size < (pre ++ ByteArray.mk #[b]).size := by
    rw [ba_size_append]; change pre.size < pre.size + 1; omega
  rw [ite_eq_left hlt, ba_data_append_getElem?]
  have hnlt : ¬ (pre.size < pre.size) := Nat.lt_irrefl _
  rw [ite_eq_right hnlt]
  simp

private theorem readU8?_frame_mid (pre mid post : ByteArray) (i : Nat) (b : UInt8)
    (hi : i < mid.size) (hb : mid.data[i]? = some b) :
    readU8? (pre ++ mid ++ post) (pre.size + i) = some (b, pre.size + i + 1) := by
  unfold readU8?
  rw [ba_data_append_getElem?]
  have hlt : pre.size + i < (pre ++ mid).size := by
    rw [ba_size_append]; omega
  rw [ite_eq_left hlt, ba_data_append_getElem?]
  have hnlt : ¬ (pre.size + i < pre.size) := by omega
  rw [ite_eq_right hnlt]
  have hsub : pre.size + i - pre.size = i := by omega
  rw [hsub, hb]

private theorem readBool?_frame (pre post : ByteArray) (flag : Bool) :
    readBool? (pre ++ encBool flag ++ post) pre.size = some (flag, pre.size + 1) := by
  cases flag <;> simp [readBool?, encBool, readU8?_frame]

private theorem readU32LE?_frame_mod (pre post : ByteArray) (n : Nat) :
    readU32LE? (pre ++ encU32LE n ++ post) pre.size = some (n % 4294967296, pre.size + 4) := by
  have hsz : (encU32LE n).size = 4 := rfl
  have h0 : readU8? (pre ++ encU32LE n ++ post) pre.size =
      some ((n % 256).toUInt8, pre.size + 1) := by
    simpa using readU8?_frame_mid pre (encU32LE n) post 0 (n % 256).toUInt8 (by rw [hsz]; omega) rfl
  have h1 : readU8? (pre ++ encU32LE n ++ post) (pre.size + 1) =
      some (((n / 256) % 256).toUInt8, pre.size + 2) := by
    simpa [Nat.add_assoc] using readU8?_frame_mid pre (encU32LE n) post 1 ((n / 256) % 256).toUInt8 (by rw [hsz]; omega) rfl
  have h2 : readU8? (pre ++ encU32LE n ++ post) (pre.size + 2) =
      some (((n / 65536) % 256).toUInt8, pre.size + 3) := by
    simpa [Nat.add_assoc] using readU8?_frame_mid pre (encU32LE n) post 2 ((n / 65536) % 256).toUInt8 (by rw [hsz]; omega) rfl
  have h3 : readU8? (pre ++ encU32LE n ++ post) (pre.size + 3) =
      some (((n / 16777216) % 256).toUInt8, pre.size + 4) := by
    simpa [Nat.add_assoc] using readU8?_frame_mid pre (encU32LE n) post 3 ((n / 16777216) % 256).toUInt8 (by rw [hsz]; omega) rfl
  unfold readU32LE?
  simp only [Option.bind_eq_bind, h0, Option.bind_some, h1, h2, h3]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  have ht : ∀ k, (k % 256).toUInt8.toNat = k % 256 := fun k => by
    change k % 256 % 256 = k % 256
    omega
  rw [ht, ht, ht, ht]
  omega

private theorem readU32LE?_frame (pre post : ByteArray) (n : Nat) (hn : n < 4294967296) :
    readU32LE? (pre ++ encU32LE n ++ post) pre.size = some (n, pre.size + 4) := by
  rw [readU32LE?_frame_mod, Nat.mod_eq_of_lt hn]

private theorem u64_byte_assemble (x : UInt64) :
    (x.toUInt8.toUInt64 |||
    ((x >>> 8).toUInt8.toUInt64 <<< 8) |||
    ((x >>> 16).toUInt8.toUInt64 <<< 16) |||
    ((x >>> 24).toUInt8.toUInt64 <<< 24) |||
    ((x >>> 32).toUInt8.toUInt64 <<< 32) |||
    ((x >>> 40).toUInt8.toUInt64 <<< 40) |||
    ((x >>> 48).toUInt8.toUInt64 <<< 48) |||
    ((x >>> 56).toUInt8.toUInt64 <<< 56)) = x := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_toUInt8,
    UInt8.toNat_toUInt64, UInt64.toNat_shiftRight]
  have hbit : ∀ k a : Nat, (a >>> k).testBit i = a.testBit (k + i) :=
    fun _ a => Nat.testBit_shiftRight a
  by_cases hi : i < 64
  · have hmod : ∀ n : Nat, (n % 2 ^ 64).testBit i = n.testBit i := fun n => by
      rw [Nat.testBit_mod_two_pow]; simp [hi]
    have hshl : ∀ (s a : Nat), ((a % 2 ^ 8) <<< s).testBit i =
        if s ≤ i ∧ i < s + 8 then a.testBit (i - s) else false := by
      intro s a
      rw [Nat.testBit_shiftLeft]
      by_cases hs : s ≤ i
      · simp only [hs, decide_true, Bool.true_and, Nat.testBit_mod_two_pow]
        by_cases h8 : i - s < 8
        · simp [h8, show i < s + 8 by omega]
        · simp [h8, show ¬ (i < s + 8) by omega]
      · simp [hs]
    have hmod8 : ∀ a : Nat, (a % 256).testBit i = if i < 8 then a.testBit i else false := by
      intro a
      change (a % 2 ^ 8).testBit i = _
      rw [Nat.testBit_mod_two_pow]
      by_cases h8 : i < 8 <;> simp [h8]
    simp only [Nat.testBit_or, hmod, hshl, hmod8]
    have hcase : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
        (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by
      omega
    rcases hcase with h | h | h | h | h | h | h | h
    · simp [show i < 8 by omega, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega,
        show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · simp [show ¬(i < 8) by omega, h, show ¬(16 ≤ i) by omega,
        show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega, show 8 + (i - 8) = i by omega]
    · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, h,
        show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega, show 16 + (i - 16) = i by omega]
    · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega, h,
        show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega, show 24 + (i - 24) = i by omega]
    · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega,
        show ¬(i < 32) by omega, h, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega, show 32 + (i - 32) = i by omega]
    · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega,
        show ¬(i < 32) by omega, show ¬(i < 40) by omega, h,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega, show 40 + (i - 40) = i by omega]
    · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega,
        show ¬(i < 32) by omega, show ¬(i < 40) by omega, show ¬(i < 48) by omega, h,
        show ¬(56 ≤ i) by omega, show 48 + (i - 48) = i by omega]
    · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega,
        show ¬(i < 32) by omega, show ¬(i < 40) by omega, show ¬(i < 48) by omega,
        show ¬(i < 56) by omega, h, show 56 + (i - 56) = i by omega]
  · have hlt : ∀ a : Nat, (a % 2 ^ 64).testBit i = false := fun a => by
      rw [Nat.testBit_mod_two_pow]; simp [hi]
    have hgt : x.toNat.testBit i = false := by
      have hxlt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
      rw [← Nat.mod_eq_of_lt hxlt, Nat.testBit_mod_two_pow]; simp [hi]
    simp only [Nat.testBit_or, hlt, hgt, Bool.or_false]
    change (x.toNat % 2 ^ 8).testBit i = false
    rw [Nat.testBit_mod_two_pow]; simp [show ¬(i < 8) by omega]

private theorem readU64LE?_frame (pre post : ByteArray) (x : UInt64) :
    readU64LE? (pre ++ encU64LE x ++ post) pre.size = some (x, pre.size + 8) := by
  have hsz : (encU64LE x).size = 8 := rfl
  have h0 : readU8? (pre ++ encU64LE x ++ post) pre.size = some (x.toUInt8, pre.size + 1) := by
    simpa using readU8?_frame_mid pre (encU64LE x) post 0 x.toUInt8 (by rw [hsz]; omega) rfl
  have h1 : readU8? (pre ++ encU64LE x ++ post) (pre.size + 1) = some ((x >>> 8).toUInt8, pre.size + 2) := by
    simpa [Nat.add_assoc] using readU8?_frame_mid pre (encU64LE x) post 1 (x >>> 8).toUInt8 (by rw [hsz]; omega) rfl
  have h2 : readU8? (pre ++ encU64LE x ++ post) (pre.size + 2) = some ((x >>> 16).toUInt8, pre.size + 3) := by
    simpa [Nat.add_assoc] using readU8?_frame_mid pre (encU64LE x) post 2 (x >>> 16).toUInt8 (by rw [hsz]; omega) rfl
  have h3 : readU8? (pre ++ encU64LE x ++ post) (pre.size + 3) = some ((x >>> 24).toUInt8, pre.size + 4) := by
    simpa [Nat.add_assoc] using readU8?_frame_mid pre (encU64LE x) post 3 (x >>> 24).toUInt8 (by rw [hsz]; omega) rfl
  have h4 : readU8? (pre ++ encU64LE x ++ post) (pre.size + 4) = some ((x >>> 32).toUInt8, pre.size + 5) := by
    simpa [Nat.add_assoc] using readU8?_frame_mid pre (encU64LE x) post 4 (x >>> 32).toUInt8 (by rw [hsz]; omega) rfl
  have h5 : readU8? (pre ++ encU64LE x ++ post) (pre.size + 5) = some ((x >>> 40).toUInt8, pre.size + 6) := by
    simpa [Nat.add_assoc] using readU8?_frame_mid pre (encU64LE x) post 5 (x >>> 40).toUInt8 (by rw [hsz]; omega) rfl
  have h6 : readU8? (pre ++ encU64LE x ++ post) (pre.size + 6) = some ((x >>> 48).toUInt8, pre.size + 7) := by
    simpa [Nat.add_assoc] using readU8?_frame_mid pre (encU64LE x) post 6 (x >>> 48).toUInt8 (by rw [hsz]; omega) rfl
  have h7 : readU8? (pre ++ encU64LE x ++ post) (pre.size + 7) = some ((x >>> 56).toUInt8, pre.size + 8) := by
    simpa [Nat.add_assoc] using readU8?_frame_mid pre (encU64LE x) post 7 (x >>> 56).toUInt8 (by rw [hsz]; omega) rfl
  unfold readU64LE?
  simp only [Option.bind_eq_bind, h0, Option.bind_some, h1, h2, h3, h4, h5, h6, h7]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  exact u64_byte_assemble x

private theorem readGoldilocks?_frame (pre post : ByteArray) (x : Goldilocks)
    (hx : isCanonicalGoldilocks x = true) :
    readGoldilocks? (pre ++ encGoldilocks x ++ post) pre.size = some (x, pre.size + 8) := by
  unfold readGoldilocks? encGoldilocks
  simp only [Option.bind_eq_bind, readU64LE?_frame, Option.bind_some]
  unfold isCanonicalGoldilocks at hx
  simp only [decide_eq_true_eq] at hx
  rw [ite_eq_left hx]

private theorem readFp5?_frame (pre post : ByteArray) (x : Fp5)
    (hx : isCanonicalFp5 x = true) :
    readFp5? (pre ++ encFp5 x ++ post) pre.size = some (x, pre.size + 40) := by
  unfold isCanonicalFp5 at hx
  simp only [Bool.and_eq_true] at hx
  rcases hx with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  have heq : encFp5 x = encGoldilocks x.c0 ++ encGoldilocks x.c1 ++ encGoldilocks x.c2 ++
      encGoldilocks x.c3 ++ encGoldilocks x.c4 := rfl
  have hs0 : (encGoldilocks x.c0).size = 8 := rfl
  have hs1 : (encGoldilocks x.c1).size = 8 := rfl
  have hs2 : (encGoldilocks x.c2).size = 8 := rfl
  have hs3 : (encGoldilocks x.c3).size = 8 := rfl
  unfold readFp5?
  rw [heq]
  have r0 : readGoldilocks? (pre ++ (encGoldilocks x.c0 ++ encGoldilocks x.c1 ++ encGoldilocks x.c2 ++
      encGoldilocks x.c3 ++ encGoldilocks x.c4) ++ post) pre.size = some (x.c0, pre.size + 8) := by
    simpa only [ba_append_assoc] using readGoldilocks?_frame pre
      (encGoldilocks x.c1 ++ encGoldilocks x.c2 ++ encGoldilocks x.c3 ++ encGoldilocks x.c4 ++ post) x.c0 h0
  have r1 : readGoldilocks? (pre ++ (encGoldilocks x.c0 ++ encGoldilocks x.c1 ++ encGoldilocks x.c2 ++
      encGoldilocks x.c3 ++ encGoldilocks x.c4) ++ post) (pre.size + 8) = some (x.c1, pre.size + 16) := by
    have := readGoldilocks?_frame (pre ++ encGoldilocks x.c0)
      (encGoldilocks x.c2 ++ encGoldilocks x.c3 ++ encGoldilocks x.c4 ++ post) x.c1 h1
    simpa only [ba_append_assoc, ba_size_append, hs0, Nat.add_assoc] using this
  have r2 : readGoldilocks? (pre ++ (encGoldilocks x.c0 ++ encGoldilocks x.c1 ++ encGoldilocks x.c2 ++
      encGoldilocks x.c3 ++ encGoldilocks x.c4) ++ post) (pre.size + 16) = some (x.c2, pre.size + 24) := by
    have := readGoldilocks?_frame (pre ++ encGoldilocks x.c0 ++ encGoldilocks x.c1)
      (encGoldilocks x.c3 ++ encGoldilocks x.c4 ++ post) x.c2 h2
    simpa only [ba_append_assoc, ba_size_append, hs0, hs1, Nat.add_assoc] using this
  have r3 : readGoldilocks? (pre ++ (encGoldilocks x.c0 ++ encGoldilocks x.c1 ++ encGoldilocks x.c2 ++
      encGoldilocks x.c3 ++ encGoldilocks x.c4) ++ post) (pre.size + 24) = some (x.c3, pre.size + 32) := by
    have := readGoldilocks?_frame (pre ++ encGoldilocks x.c0 ++ encGoldilocks x.c1 ++ encGoldilocks x.c2)
      (encGoldilocks x.c4 ++ post) x.c3 h3
    simpa only [ba_append_assoc, ba_size_append, hs0, hs1, hs2, Nat.add_assoc] using this
  have r4 : readGoldilocks? (pre ++ (encGoldilocks x.c0 ++ encGoldilocks x.c1 ++ encGoldilocks x.c2 ++
      encGoldilocks x.c3 ++ encGoldilocks x.c4) ++ post) (pre.size + 32) = some (x.c4, pre.size + 40) := by
    have := readGoldilocks?_frame (pre ++ encGoldilocks x.c0 ++ encGoldilocks x.c1 ++ encGoldilocks x.c2 ++ encGoldilocks x.c3)
      post x.c4 h4
    simpa only [ba_append_assoc, ba_size_append, hs0, hs1, hs2, hs3, Nat.add_assoc] using this
  simp only [Option.bind_eq_bind, r0, Option.bind_some, r1, r2, r3, r4]

private theorem encFp5_size (x : Fp5) : (encFp5 x).size = 40 := by
  unfold encFp5
  simp only [ba_size_append]
  rfl

private theorem readFixedBytes?_frame (pre mid post : ByteArray) (len : Nat) (hlen : mid.size = len) :
    readFixedBytes? (pre ++ mid ++ post) pre.size len = some (mid, pre.size + len) := by
  unfold readFixedBytes?
  have hle : pre.size + len ≤ (pre ++ mid ++ post).size := by
    rw [ba_size_append, ba_size_append, hlen]; omega
  rw [ite_eq_left hle, ← hlen, ba_extract_frame]

private theorem readDigest64?_frame (pre d post : ByteArray) (hd : d.size = digestSize) :
    readDigest64? (pre ++ d ++ post) pre.size = some (d, pre.size + digestSize) :=
  readFixedBytes?_frame pre d post digestSize hd

private theorem isCertified128_bounds (p : V7ZkParams) (hp : p.isCertified128 = true) :
    p.fixedOuterShape = true ∧
    p.logDegree + p.logBlowup ≤ 32 ∧
    1 ≤ p.logFoldArity ∧
    p.logFoldArity ≤ 8 ∧
    ((p.logBlowup = 3 ∧ 185 ≤ p.numQueries) ∨
     (p.logBlowup = 4 ∧ 136 ≤ p.numQueries)) := by
  unfold V7ZkParams.isCertified128 at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩

private theorem encParams_size (p : V7ZkParams) : (encParams p).size = 17 := by
  unfold encParams
  simp only [ba_size_append]
  rfl

private theorem readParams?_raw_mod (pre post : ByteArray) (p : V7ZkParams) :
    readParams? (pre ++ encParams p ++ post) pre.size =
      let p' : V7ZkParams :=
        { logBlowup := p.logBlowup % 4294967296
          numQueries := p.numQueries % 4294967296
          fixedOuterShape := p.fixedOuterShape
          logDegree := p.logDegree % 4294967296
          logFoldArity := p.logFoldArity % 4294967296 }
      if p'.isCertified128 then some (p', pre.size + 17) else none := by
  unfold readParams? encParams
  have hs4 : ∀ k, (encU32LE k).size = 4 := fun _ => rfl
  have hs1 : ∀ b, (encBool b).size = 1 := fun _ => rfl
  have r0 := readU32LE?_frame_mod pre
    (encU32LE p.numQueries ++ encBool p.fixedOuterShape ++ encU32LE p.logDegree ++ encU32LE p.logFoldArity ++ post)
    p.logBlowup
  have r1 := readU32LE?_frame_mod (pre ++ encU32LE p.logBlowup)
    (encBool p.fixedOuterShape ++ encU32LE p.logDegree ++ encU32LE p.logFoldArity ++ post)
    p.numQueries
  have r2 := readBool?_frame (pre ++ encU32LE p.logBlowup ++ encU32LE p.numQueries)
    (encU32LE p.logDegree ++ encU32LE p.logFoldArity ++ post)
    p.fixedOuterShape
  have r3 := readU32LE?_frame_mod (pre ++ encU32LE p.logBlowup ++ encU32LE p.numQueries ++ encBool p.fixedOuterShape)
    (encU32LE p.logFoldArity ++ post)
    p.logDegree
  have r4 := readU32LE?_frame_mod
    (pre ++ encU32LE p.logBlowup ++ encU32LE p.numQueries ++ encBool p.fixedOuterShape ++ encU32LE p.logDegree)
    post p.logFoldArity
  simp only [ba_append_assoc, ba_size_append, hs4, hs1, Nat.add_assoc] at r0 r1 r2 r3 r4
  simp only [ba_append_assoc]
  simp only [Option.bind_eq_bind, r0, Option.bind_some, r1, r2, r3, r4]

private theorem readParams?_frame (pre post : ByteArray) (p : V7ZkParams)
    (hp : p.isCertified128 = true) (hnq : p.numQueries < 4294967296) :
    readParams? (pre ++ encParams p ++ post) pre.size = some (p, pre.size + (encParams p).size) := by
  have hb := isCertified128_bounds p hp
  have hlb : p.logBlowup < 4294967296 := by rcases hb.2.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hld : p.logDegree < 4294967296 := by omega
  have hfa : p.logFoldArity < 4294967296 := by omega
  rw [readParams?_raw_mod, encParams_size]
  simp [Nat.mod_eq_of_lt hlb, Nat.mod_eq_of_lt hnq, Nat.mod_eq_of_lt hld, Nat.mod_eq_of_lt hfa, hp]

/-! ## Generic List/Array Codec Round-Trip Lemmas -/

private def encListBytes {α : Type} (enc1 : α → ByteArray) : List α → ByteArray
  | [] => ByteArray.empty
  | x :: xs => enc1 x ++ encListBytes enc1 xs

private theorem encArrayInto_eq {α : Type} (encElem : ByteArray → α → ByteArray)
    (enc1 : α → ByteArray) (hEnc : ∀ buf x, encElem buf x = buf ++ enc1 x)
    (arr : Array α) :
    ∀ (rem : Nat) (buf : ByteArray),
      rem ≤ arr.size →
      encArrayInto encElem arr rem buf = buf ++ encListBytes enc1 (arr.toList.drop (arr.size - rem)) := by
  intro rem
  induction rem with
  | zero =>
    intro buf _
    simp [encArrayInto, encListBytes, List.drop_of_length_le (by simp : arr.toList.length ≤ arr.size)]
  | succ rem ih =>
    intro buf hle
    have hidx : arr.size - (rem + 1) < arr.size := by omega
    have hdrop : arr.toList.drop (arr.size - (rem + 1)) =
        arr[arr.size - (rem + 1)] :: arr.toList.drop (arr.size - rem) := by
      have hlen : arr.size - (rem + 1) < arr.toList.length := by simp; omega
      rw [show arr.size - rem = arr.size - (rem + 1) + 1 by omega]
      rw [List.drop_eq_getElem_cons hlen]
      simp
    unfold encArrayInto
    simp only [Array.getElem?_eq_getElem hidx, hEnc]
    rw [ih (buf ++ enc1 arr[arr.size - (rem + 1)]) (by omega), hdrop, encListBytes, ba_append_assoc]

private theorem encArrayExact_eq {α : Type} (encElem : ByteArray → α → ByteArray)
    (enc1 : α → ByteArray) (hEnc : ∀ buf x, encElem buf x = buf ++ enc1 x)
    (buf : ByteArray) (arr : Array α) :
    encArrayExact encElem buf arr = buf ++ encListBytes enc1 arr.toList := by
  unfold encArrayExact
  rw [encArrayInto_eq encElem enc1 hEnc arr arr.size buf (Nat.le_refl _)]
  simp

private theorem encArrayU32_eq {α : Type} (encElem : ByteArray → α → ByteArray)
    (enc1 : α → ByteArray) (hEnc : ∀ buf x, encElem buf x = buf ++ enc1 x)
    (buf : ByteArray) (arr : Array α) :
    encArrayU32 encElem buf arr = buf ++ encU32LE arr.size ++ encListBytes enc1 arr.toList := by
  unfold encArrayU32
  exact encArrayExact_eq encElem enc1 hEnc _ arr

private theorem readExactLoop_list_frame {α : Type}
    (enc1 : α → ByteArray) (readElem : ByteArray → Nat → Option (α × Nat)) :
    ∀ (xs : List α) (pre post : ByteArray) (acc : Array α),
      (∀ (p s : ByteArray) (x : α), x ∈ xs →
        readElem (p ++ enc1 x ++ s) p.size = some (x, p.size + (enc1 x).size)) →
      readExactLoop readElem (pre ++ encListBytes enc1 xs ++ post) xs.length pre.size acc =
        some (acc ++ xs.toArray, pre.size + (encListBytes enc1 xs).size) := by
  intro xs
  induction xs with
  | nil =>
    intro pre post acc _
    simp [readExactLoop, encListBytes, ByteArray.size_empty]
  | cons x xs ih =>
    intro pre post acc hRead
    simp only [List.length_cons, readExactLoop, encListBytes]
    have hr1 := hRead pre (encListBytes enc1 xs ++ post) x List.mem_cons_self
    have hr2 := ih (pre ++ enc1 x) post (acc.push x)
      (fun p s y hy => hRead p s y (List.mem_cons_of_mem _ hy))
    simp only [ba_append_assoc] at hr1 ⊢
    rw [hr1]
    simp only [Option.bind_eq_bind, Option.bind_some]
    simp only [ba_append_assoc, ba_size_append, Nat.add_assoc] at hr2 ⊢
    rw [hr2]
    congr 1
    exact Prod.ext (array_push_append_toArray acc _ _) rfl

private theorem readArrayExact_frame {α : Type}
    (enc1 : α → ByteArray) (readElem : ByteArray → Nat → Option (α × Nat))
    (pre post : ByteArray) (arr : Array α)
    (hRead : ∀ (p s : ByteArray) (x : α), x ∈ arr.toList →
      readElem (p ++ enc1 x ++ s) p.size = some (x, p.size + (enc1 x).size)) :
    readArrayExact readElem (pre ++ encListBytes enc1 arr.toList ++ post) pre.size arr.size =
      some (arr, pre.size + (encListBytes enc1 arr.toList).size) := by
  unfold readArrayExact
  have := readExactLoop_list_frame enc1 readElem arr.toList pre post #[] hRead
  simpa using this

private theorem readArrayU32Exact_frame {α : Type}
    (enc1 : α → ByteArray) (readElem : ByteArray → Nat → Option (α × Nat))
    (pre post : ByteArray) (arr : Array α) (expected : Nat)
    (hsz : arr.size = expected) (hbound : arr.size < 4294967296)
    (hRead : ∀ (p s : ByteArray) (x : α), x ∈ arr.toList →
      readElem (p ++ enc1 x ++ s) p.size = some (x, p.size + (enc1 x).size)) :
    readArrayU32Exact readElem (pre ++ (encU32LE arr.size ++ encListBytes enc1 arr.toList) ++ post)
      pre.size expected =
      some (arr, pre.size + (encU32LE arr.size ++ encListBytes enc1 arr.toList).size) := by
  subst hsz
  unfold readArrayU32Exact
  have h1 := readU32LE?_frame pre (encListBytes enc1 arr.toList ++ post) arr.size hbound
  have h2 := readArrayExact_frame enc1 readElem (pre ++ encU32LE arr.size) post arr hRead
  have hlen : (encU32LE arr.size).size = 4 := rfl
  simp only [ba_append_assoc] at h1 h2 ⊢
  rw [show (readU32LE? (pre ++ (encU32LE arr.size ++ (encListBytes enc1 arr.toList ++ post))) pre.size) =
      some (arr.size, pre.size + 4) from h1]
  simp only [Option.bind_eq_bind, Option.bind_some, beq_self_eq_true, ↓reduceIte]
  simp only [ba_size_append, hlen, Nat.add_assoc] at h2 ⊢
  exact h2

private def encPath (path : Array ByteArray) : ByteArray :=
  encListBytes id path.toList

private theorem encPathInto_eq (buf : ByteArray) (path : Array ByteArray) :
    encPathInto buf path = buf ++ encPath path :=
  encArrayExact_eq encDigestInto id (fun _ _ => rfl) buf path

private theorem readPath?_frame (pre post : ByteArray) (path : Array ByteArray) (depth : Nat)
    (hsz : path.size = depth) (hd : allDigest64 path = true) :
    readPath? depth (pre ++ encPath path ++ post) pre.size =
      some (path, pre.size + (encPath path).size) := by
  rw [← hsz]
  unfold readPath? encPath
  apply readArrayExact_frame id readDigest64? pre post path
  intro p s x hx
  unfold allDigest64 at hd
  rw [Array.all_eq_true'] at hd
  have hxsz : x.size = digestSize := by simpa using hd x (by simpa using hx)
  simpa [hxsz] using readDigest64?_frame p x s hxsz

private def encLayer0Opening (op : Layer0Opening) : ByteArray :=
  encListBytes encGoldilocks op.values.toList ++
  encListBytes id op.salts.toList ++
  encListBytes encPath op.paths.toList

private theorem encLayer0OpeningInto_eq (buf : ByteArray) (op : Layer0Opening) :
    encLayer0OpeningInto buf op = buf ++ encLayer0Opening op := by
  unfold encLayer0OpeningInto encLayer0Opening; dsimp only
  rw [encArrayExact_eq encGoldilocksInto encGoldilocks (fun _ _ => rfl)]
  rw [encArrayExact_eq encDigestInto id (fun _ _ => rfl)]
  rw [encArrayExact_eq encPathInto encPath encPathInto_eq]
  simp only [ba_append_assoc]

private theorem readLayer0Opening?_frame (pre post : ByteArray) (op : Layer0Opening)
    (arity depth : Nat) (hwf : layer0OpeningWF arity depth op = true) :
    readLayer0Opening? arity depth (pre ++ encLayer0Opening op ++ post) pre.size =
      some (op, pre.size + (encLayer0Opening op).size) := by
  unfold layer0OpeningWF at hwf
  simp only [Bool.and_eq_true, beq_iff_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨hvSz, hvCan⟩, hsSz⟩, hsDig⟩, hpSz⟩, hpWF⟩
  unfold readLayer0Opening? encLayer0Opening
  have r1 := readArrayExact_frame encGoldilocks readGoldilocks? pre
    (encListBytes id op.salts.toList ++ encListBytes encPath op.paths.toList ++ post) op.values
    (fun p s x hx => by
      rw [Array.all_eq_true'] at hvCan
      have hxc := hvCan x (by simpa using hx)
      simpa [show (encGoldilocks x).size = 8 from rfl] using readGoldilocks?_frame p s x hxc)
  have r2 := readArrayExact_frame id readDigest64?
    (pre ++ encListBytes encGoldilocks op.values.toList)
    (encListBytes encPath op.paths.toList ++ post) op.salts
    (fun p s x hx => by
      unfold allDigest64 at hsDig
      rw [Array.all_eq_true'] at hsDig
      have hxs : x.size = digestSize := by simpa using hsDig x (by simpa using hx)
      simpa [hxs] using readDigest64?_frame p x s hxs)
  have r3 := readArrayExact_frame encPath (readPath? depth)
    (pre ++ encListBytes encGoldilocks op.values.toList ++ encListBytes id op.salts.toList)
    post op.paths
    (fun p s x hx => by
      unfold allPathsWF at hpWF
      rw [Array.all_eq_true'] at hpWF
      have hxwf := hpWF x (by simpa using hx)
      simp only [Bool.and_eq_true, beq_iff_eq] at hxwf
      exact readPath?_frame p s x depth hxwf.1 hxwf.2)
  rw [hvSz] at r1
  rw [hsSz] at r2
  rw [hpSz] at r3
  simp only [ba_append_assoc, ba_size_append, Nat.add_assoc] at r1 r2 r3 ⊢
  simp only [Option.bind_eq_bind, r1, Option.bind_some, r2, r3]

private def encFriLayerOpening (op : FriLayerOpening) : ByteArray :=
  encListBytes encFp5 op.values.toList ++
  encListBytes id op.salts.toList ++
  encListBytes encPath op.paths.toList

private theorem encFriLayerOpeningInto_eq (buf : ByteArray) (op : FriLayerOpening) :
    encFriLayerOpeningInto buf op = buf ++ encFriLayerOpening op := by
  unfold encFriLayerOpeningInto encFriLayerOpening; dsimp only
  rw [encArrayExact_eq encFp5Into encFp5 (fun _ _ => rfl)]
  rw [encArrayExact_eq encDigestInto id (fun _ _ => rfl)]
  rw [encArrayExact_eq encPathInto encPath encPathInto_eq]
  simp only [ba_append_assoc]

private theorem readFriLayerOpening?_frame (pre post : ByteArray) (op : FriLayerOpening)
    (arity depth : Nat) (hwf : friLayerOpeningWF arity depth op = true) :
    readFriLayerOpening? arity depth (pre ++ encFriLayerOpening op ++ post) pre.size =
      some (op, pre.size + (encFriLayerOpening op).size) := by
  unfold friLayerOpeningWF at hwf
  simp only [Bool.and_eq_true, beq_iff_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨hvSz, hvCan⟩, hsSz⟩, hsDig⟩, hpSz⟩, hpWF⟩
  unfold readFriLayerOpening? encFriLayerOpening
  have r1 := readArrayExact_frame encFp5 readFp5? pre
    (encListBytes id op.salts.toList ++ encListBytes encPath op.paths.toList ++ post) op.values
    (fun p s x hx => by
      rw [Array.all_eq_true'] at hvCan
      have hxc := hvCan x (by simpa using hx)
      simpa [encFp5_size] using readFp5?_frame p s x hxc)
  have r2 := readArrayExact_frame id readDigest64?
    (pre ++ encListBytes encFp5 op.values.toList)
    (encListBytes encPath op.paths.toList ++ post) op.salts
    (fun p s x hx => by
      unfold allDigest64 at hsDig
      rw [Array.all_eq_true'] at hsDig
      have hxs : x.size = digestSize := by simpa using hsDig x (by simpa using hx)
      simpa [hxs] using readDigest64?_frame p x s hxs)
  have r3 := readArrayExact_frame encPath (readPath? depth)
    (pre ++ encListBytes encFp5 op.values.toList ++ encListBytes id op.salts.toList)
    post op.paths
    (fun p s x hx => by
      unfold allPathsWF at hpWF
      rw [Array.all_eq_true'] at hpWF
      have hxwf := hpWF x (by simpa using hx)
      simp only [Bool.and_eq_true, beq_iff_eq] at hxwf
      exact readPath?_frame p s x depth hxwf.1 hxwf.2)
  rw [hvSz] at r1
  rw [hsSz] at r2
  rw [hpSz] at r3
  simp only [ba_append_assoc, ba_size_append, Nat.add_assoc] at r1 r2 r3 ⊢
  simp only [Option.bind_eq_bind, r1, Option.bind_some, r2, r3]

private theorem readFriLayersLoop_frame :
    ∀ (shapes : List (Nat × Nat)) (ops : List FriLayerOpening)
      (pre post : ByteArray) (acc : Array FriLayerOpening),
      checkFriOpeningsWF shapes ops = true →
      readFriLayersLoop (pre ++ encListBytes encFriLayerOpening ops ++ post) shapes pre.size acc =
        some (acc ++ ops.toArray, pre.size + (encListBytes encFriLayerOpening ops).size) := by
  intro shapes
  induction shapes with
  | nil =>
    intro ops pre post acc hwf
    cases ops with
    | nil => simp [readFriLayersLoop, encListBytes, ByteArray.size_empty]
    | cons _ _ => simp [checkFriOpeningsWF] at hwf
  | cons sh rest ih =>
    intro ops pre post acc hwf
    rcases sh with ⟨s, logN⟩
    cases ops with
    | nil => simp [checkFriOpeningsWF] at hwf
    | cons op restOps =>
      simp only [checkFriOpeningsWF, Bool.and_eq_true] at hwf
      unfold readFriLayersLoop encListBytes
      have r1 := readFriLayerOpening?_frame pre (encListBytes encFriLayerOpening restOps ++ post)
        op (2 ^ s) logN hwf.1
      have r2 := ih restOps (pre ++ encFriLayerOpening op) post (acc.push op) hwf.2
      simp only [ba_append_assoc] at r1 ⊢
      rw [r1]
      simp only [Option.bind_eq_bind, Option.bind_some]
      simp only [ba_append_assoc, ba_size_append, Nat.add_assoc] at r2 ⊢
      rw [r2]
      congr 1
      exact Prod.ext (array_push_append_toArray acc _ _) rfl

private def encQueryOpening (q : QueryOpening) : ByteArray :=
  encLayer0Opening q.layer0 ++ encListBytes encFriLayerOpening q.friLayers.toList

private theorem encQueryOpeningInto_eq (buf : ByteArray) (q : QueryOpening) :
    encQueryOpeningInto buf q = buf ++ encQueryOpening q := by
  unfold encQueryOpeningInto encQueryOpening; dsimp only
  rw [encLayer0OpeningInto_eq, encArrayExact_eq encFriLayerOpeningInto encFriLayerOpening encFriLayerOpeningInto_eq]
  simp only [ba_append_assoc]

private theorem readQueryOpening?_frame (pre post : ByteArray) (p : V7ZkParams) (q : QueryOpening)
    (hwf : queryOpeningWF p q = true) :
    readQueryOpening? p (pre ++ encQueryOpening q ++ post) pre.size =
      some (q, pre.size + (encQueryOpening q).size) := by
  unfold queryOpeningWF at hwf
  simp only [Bool.and_eq_true] at hwf
  unfold readQueryOpening? encQueryOpening
  have r1 := readLayer0Opening?_frame pre (encListBytes encFriLayerOpening q.friLayers.toList ++ post)
    q.layer0 (2 ^ layer0Step p) p.logDomain hwf.1
  have r2 := readFriLayersLoop_frame (friRestShapes p) q.friLayers.toList
    (pre ++ encLayer0Opening q.layer0) post #[] hwf.2
  simp only [ba_append_assoc, ba_size_append, Nat.add_assoc] at r1 r2 ⊢
  simp only [Option.bind_eq_bind, r1, Option.bind_some, r2]
  simp

private def encBody (p : V7ZkProof) : ByteArray :=
  encParams p.params ++
  p.traceRoot ++
  encU32LE p.friRoots.size ++
  encListBytes id p.friRoots.toList ++
  encFp5 p.finalConst ++
  encU32LE p.queries.size ++
  encListBytes encQueryOpening p.queries.toList

private theorem encodeF902_eq (p : V7ZkProof) :
    encodeF902 p = f902Header ++ encBody p := by
  unfold encodeF902 encBody encFp5Into; dsimp only
  rw [encArrayU32_eq encDigestInto id (fun _ _ => rfl)]
  rw [encArrayU32_eq encQueryOpeningInto encQueryOpening encQueryOpeningInto_eq]
  simp only [ba_append_assoc]

private theorem decodeF902_frame (p : V7ZkProof) (post : ByteArray) (hwf : p.wellFormed = true) :
    decodeF902? (encodeF902 p ++ post) =
      if post.size == 0 then some p else none := by
  unfold V7ZkProof.wellFormed at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨hpCert, hpNqLt⟩, htSz⟩, hfSz⟩, hfDig⟩, hcCan⟩, hqSz⟩, hqWF⟩
  rw [encodeF902_eq, ba_append_assoc]
  unfold decodeF902? encBody
  have hHdr0 : readFixedBytes? (f902Header ++ (encParams p.params ++ (p.traceRoot ++
      (encU32LE p.friRoots.size ++ (encListBytes id p.friRoots.toList ++
      (encFp5 p.finalConst ++ (encU32LE p.queries.size ++
      (encListBytes encQueryOpening p.queries.toList ++ post)))))))) 0 4 =
      some (f902Header, 4) := by
    have := readFixedBytes?_frame ByteArray.empty f902Header
      (encParams p.params ++ (p.traceRoot ++ (encU32LE p.friRoots.size ++
        (encListBytes id p.friRoots.toList ++ (encFp5 p.finalConst ++
        (encU32LE p.queries.size ++ (encListBytes encQueryOpening p.queries.toList ++ post)))))))
      4 f902Header_size
    simpa only [ba_empty_append, ba_append_assoc, ByteArray.size_empty] using this
  simp only [ba_append_assoc, Option.bind_eq_bind, hHdr0, Option.bind_some, bne_self_eq_false]
  have rP := readParams?_frame f902Header
    (p.traceRoot ++ encU32LE p.friRoots.size ++ encListBytes id p.friRoots.toList ++
      encFp5 p.finalConst ++ encU32LE p.queries.size ++
      encListBytes encQueryOpening p.queries.toList ++ post)
    p.params hpCert hpNqLt
  have rT := readDigest64?_frame (f902Header ++ encParams p.params) p.traceRoot
    (encU32LE p.friRoots.size ++ encListBytes id p.friRoots.toList ++
      encFp5 p.finalConst ++ encU32LE p.queries.size ++
      encListBytes encQueryOpening p.queries.toList ++ post)
    htSz
  have hfBound : p.friRoots.size < 4294967296 := by
    have hbounds := isCertified128_bounds p.params hpCert
    have aux : ∀ d a, (friFoldSteps d a).length ≤ d := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro a
        cases d with
        | zero => simp [friFoldSteps]
        | succ k =>
          unfold friFoldSteps
          have hpos : 0 < Nat.min (Nat.max 1 a) (k + 1) :=
            Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), Nat.succ_pos k⟩
          have hsub := ih ((k + 1) - Nat.min (Nat.max 1 a) (k + 1)) (Nat.sub_lt (Nat.succ_pos k) hpos)
            (Nat.max 1 a)
          simp only [List.length_cons]
          omega
    have hlen := aux p.params.logDegree p.params.logFoldArity
    unfold numIntermediateLayers at hfSz
    omega
  have rFR := readArrayU32Exact_frame id readDigest64?
    (f902Header ++ encParams p.params ++ p.traceRoot)
    (encFp5 p.finalConst ++ encU32LE p.queries.size ++
      encListBytes encQueryOpening p.queries.toList ++ post)
    p.friRoots (numIntermediateLayers p.params) hfSz hfBound
    (fun pre s x hx => by
      unfold allDigest64 at hfDig
      rw [Array.all_eq_true'] at hfDig
      have hxs : x.size = digestSize := by simpa using hfDig x (by simpa using hx)
      simpa [hxs] using readDigest64?_frame pre x s hxs)
  have rFC := readFp5?_frame
    (f902Header ++ encParams p.params ++ p.traceRoot ++
      (encU32LE p.friRoots.size ++ encListBytes id p.friRoots.toList))
    (encU32LE p.queries.size ++ encListBytes encQueryOpening p.queries.toList ++ post)
    p.finalConst hcCan
  have rQ := readArrayU32Exact_frame encQueryOpening (readQueryOpening? p.params)
    (f902Header ++ encParams p.params ++ p.traceRoot ++
      (encU32LE p.friRoots.size ++ encListBytes id p.friRoots.toList) ++ encFp5 p.finalConst)
    post p.queries p.params.numQueries hqSz (by omega)
    (fun pre s x hx => by
      rw [Array.all_eq_true'] at hqWF
      exact readQueryOpening?_frame pre s p.params x (hqWF x (by simpa using hx)))
  simp only [ba_append_assoc, ba_size_append, f902Header_size, htSz, encFp5_size, Nat.add_assoc] at rP rT rFR rFC rQ ⊢
  simp only [rP, Option.bind_some, rT, rFR, rFC, rQ]
  have htot :
      4 + ((encParams p.params).size + (digestSize +
        ((encU32LE p.friRoots.size).size + ((encListBytes id p.friRoots.toList).size +
        (40 + ((encU32LE p.queries.size).size + (encListBytes encQueryOpening p.queries.toList).size)))))) +
        post.size =
      (f902Header ++ (encParams p.params ++ (p.traceRoot ++ (encU32LE p.friRoots.size ++
        (encListBytes id p.friRoots.toList ++ (encFp5 p.finalConst ++ (encU32LE p.queries.size ++
        (encListBytes encQueryOpening p.queries.toList ++ post)))))))).size := by
    simp only [ba_size_append, f902Header_size, htSz, encFp5_size, Nat.add_assoc]
  have htot' :
      4 + (encParams p.params).size + digestSize + 4 + (encListBytes id p.friRoots.toList).size +
        40 + 4 + (encListBytes encQueryOpening p.queries.toList).size + post.size =
      (f902Header ++ (encParams p.params ++ (p.traceRoot ++ (encU32LE p.friRoots.size ++
        (encListBytes id p.friRoots.toList ++ (encFp5 p.finalConst ++ (encU32LE p.queries.size ++
        (encListBytes encQueryOpening p.queries.toList ++ post)))))))).size := by
    simp only [ba_size_append, f902Header_size, htSz, encFp5_size,
      show ∀ n, (encU32LE n).size = 4 from fun _ => rfl]
    omega
  have hsz4 : ∀ n, (encU32LE n).size = 4 := fun _ => rfl
  by_cases h0 : post.size = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    rw [ite_eq_right (by decide), ite_eq_left (by simp only [beq_iff_eq]; omega)]

  · have hF : (post.size == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    simp only [hF, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right (by simp only [beq_iff_eq]; omega)]

/-! ## Required Wire Codec Theorems -/

/-- Exact canonical `F9 02 [0x01, 0x00]` wire round-trip on every well-formed proof. -/
theorem decodeF902_encodeF902 (p : V7ZkProof) (hwf : p.wellFormed = true) :
    decodeF902? (encodeF902 p) = some p := by
  have := decodeF902_frame p ByteArray.empty hwf
  simpa [ba_append_empty, ByteArray.size] using this

/-- Rejects any non-empty trailing bytes appended to a valid encoded proof. -/
theorem decodeF902_rejects_trailing (p : V7ZkProof) (extra : ByteArray)
    (hwf : p.wellFormed = true) (hextra : 0 < extra.size) :
    decodeF902? (encodeF902 p ++ extra) = none := by
  rw [decodeF902_frame p extra hwf]
  have hne : (extra.size == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  simp [hne]

/-- Rejects any wire buffer shorter than 4 bytes or with magic bytes != `[0xF9, 0x02]`. -/
theorem decodeF902_rejects_bad_magic (wire : ByteArray)
    (h : wire.size < 4 ∨ wire.extract 0 2 ≠ ByteArray.mk #[0xF9, 0x02]) :
    decodeF902? wire = none := by
  unfold decodeF902? readFixedBytes?
  rcases h with hlt | hbad
  · have : ¬ (0 + 4 ≤ wire.size) := by omega
    simp [this]
  · by_cases hle : 0 + 4 ≤ wire.size
    · simp only [hle, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
      have hne : wire.extract 0 4 ≠ f902Header := by
        intro heq
        apply hbad
        have hsub : (wire.extract 0 4).extract 0 2 = wire.extract 0 2 := by
          apply ByteArray.ext
          apply Array.ext
          · simp [Array.size_extract]
          · intro i hi1 hi2
            simp [Array.getElem_extract]
        rw [← hsub, heq]
        rfl
      simp [hne]
    · simp [hle]

/-- Rejects any wire buffer with version bytes != `[0x01, 0x00]`. -/
theorem decodeF902_rejects_bad_version (wire : ByteArray)
    (h : wire.size ≥ 4 ∧ wire.extract 2 4 ≠ ByteArray.mk #[0x01, 0x00]) :
    decodeF902? wire = none := by
  unfold decodeF902? readFixedBytes?
  have hle : 0 + 4 ≤ wire.size := by omega
  simp only [hle, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
  have hne : wire.extract 0 4 ≠ f902Header := by
    intro heq
    apply h.2
    have hsub : (wire.extract 0 4).extract 2 4 = wire.extract 2 4 := by
      apply ByteArray.ext
      apply Array.ext
      · simp [Array.size_extract]
      · intro i hi1 hi2
        simp [Array.getElem_extract]
    rw [← hsub, heq]
    rfl
  simp [hne]

/-- Any proof accepted by `decodeF902?` satisfies `fixedOuterShape = true` and `isCertified128 = true`. -/
theorem decodeF902_implies_fixed_shape (wire : ByteArray) (p : V7ZkProof)
    (h : decodeF902? wire = some p) :
    p.params.fixedOuterShape = true ∧ p.params.isCertified128 = true := by
  unfold decodeF902? readFixedBytes? at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · contradiction
    · cases hp : readParams? wire 4 with
      | none => simp [hp] at h
      | some res =>
        rcases res with ⟨params, o1⟩
        simp only [hp, Option.bind_some] at h
        unfold readParams? at hp
        cases r0 : readU32LE? wire 4 with
        | none => simp [r0] at hp
        | some v0 =>
          cases r1 : readU32LE? wire v0.2 with
          | none => simp [r0, r1] at hp
          | some v1 =>
            cases r2 : readBool? wire v1.2 with
            | none => simp [r0, r1, r2] at hp
            | some v2 =>
              cases r3 : readU32LE? wire v2.2 with
              | none => simp [r0, r1, r2, r3] at hp
              | some v3 =>
                cases r4 : readU32LE? wire v3.2 with
                | none => simp [r0, r1, r2, r3, r4] at hp
                | some v4 =>
                  simp only [r0, r1, r2, r3, r4, Option.bind_eq_bind, Option.bind_some] at hp
                  split at hp
                  · next hcert =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hp
                    rcases hp with ⟨hpar, _⟩
                    cases rT : readDigest64? wire o1 with
                    | none => simp [rT] at h
                    | some vT =>
                      simp only [rT, Option.bind_some] at h
                      cases rFR : readArrayU32Exact readDigest64? wire vT.2 (numIntermediateLayers params) with
                      | none => simp [rFR] at h
                      | some vFR =>
                        simp only [rFR, Option.bind_some] at h
                        cases rFC : readFp5? wire vFR.2 with
                        | none => simp [rFC] at h
                        | some vFC =>
                          simp only [rFC, Option.bind_some] at h
                          cases rQ : readArrayU32Exact (readQueryOpening? params) wire vFC.2 params.numQueries with
                          | none => simp [rQ] at h
                          | some vQ =>
                            simp only [rQ, Option.bind_some] at h
                            split at h
                            · simp only [Option.some.injEq] at h
                              subst h
                              rw [← hpar]
                              exact ⟨(isCertified128_bounds _ hcert).1, hcert⟩
                            · contradiction
                  · contradiction
  · contradiction

private theorem decodeF902_encode_readParams_none (p : V7ZkProof)
    (hbad : readParams? (encodeF902 p) 4 = none) :
    decodeF902? (encodeF902 p) = none := by
  rw [encodeF902_eq] at hbad ⊢
  unfold decodeF902? encBody
  have hHdr : readFixedBytes? (f902Header ++ (encParams p.params ++ p.traceRoot ++
      encU32LE p.friRoots.size ++ encListBytes id p.friRoots.toList ++
      encFp5 p.finalConst ++ encU32LE p.queries.size ++
      encListBytes encQueryOpening p.queries.toList)) 0 4 =
      some (f902Header, 4) := by
    have := readFixedBytes?_frame ByteArray.empty f902Header
      (encParams p.params ++ p.traceRoot ++ encU32LE p.friRoots.size ++
        encListBytes id p.friRoots.toList ++ encFp5 p.finalConst ++
        encU32LE p.queries.size ++ encListBytes encQueryOpening p.queries.toList)
      4 f902Header_size
    simpa only [ba_empty_append, ByteArray.size_empty] using this
  simp only [Option.bind_eq_bind, hHdr, Option.bind_some, bne_self_eq_false]
  unfold encBody at hbad
  simp only [ba_append_assoc] at hbad ⊢
  rw [hbad]
  rfl

/-- Rejects any encoded proof whose `fixedOuterShape` is `false`. -/
theorem decodeF902_rejects_non_fixed_shape (p : V7ZkProof)
    (hfx : p.params.fixedOuterShape = false) :
    decodeF902? (encodeF902 p) = none := by
  apply decodeF902_encode_readParams_none
  rw [encodeF902_eq]
  unfold encBody
  have h := readParams?_raw_mod f902Header
    (p.traceRoot ++ encU32LE p.friRoots.size ++ encListBytes id p.friRoots.toList ++
      encFp5 p.finalConst ++ encU32LE p.queries.size ++
      encListBytes encQueryOpening p.queries.toList)
    p.params
  simp only [ba_append_assoc, f902Header_size] at h ⊢
  rw [h]
  simp [V7ZkParams.isCertified128, hfx]

/-- Rejects any encoded proof with uncertified parameters (for `u32`-range param fields). -/
theorem decodeF902_rejects_uncertified_params (p : V7ZkProof)
    (hunc : p.params.isCertified128 = false)
    (hlb : p.params.logBlowup < 4294967296)
    (hnq : p.params.numQueries < 4294967296)
    (hld : p.params.logDegree < 4294967296)
    (hfa : p.params.logFoldArity < 4294967296) :
    decodeF902? (encodeF902 p) = none := by
  apply decodeF902_encode_readParams_none
  rw [encodeF902_eq]
  unfold encBody
  have h := readParams?_raw_mod f902Header
    (p.traceRoot ++ encU32LE p.friRoots.size ++ encListBytes id p.friRoots.toList ++
      encFp5 p.finalConst ++ encU32LE p.queries.size ++
      encListBytes encQueryOpening p.queries.toList)
    p.params
  simp only [ba_append_assoc, f902Header_size] at h ⊢
  rw [h]
  simp [Nat.mod_eq_of_lt hlb, Nat.mod_eq_of_lt hnq, Nat.mod_eq_of_lt hld, Nat.mod_eq_of_lt hfa, hunc]

/-- Rejects `logBlowup = 3` with fewer than `185` queries. -/
theorem decodeF902_rejects_lb3_few_queries (p : V7ZkProof)
    (hlb : p.params.logBlowup = 3) (hnq : p.params.numQueries < 185) :
    decodeF902? (encodeF902 p) = none := by
  apply decodeF902_encode_readParams_none
  rw [encodeF902_eq]
  unfold encBody
  have h := readParams?_raw_mod f902Header
    (p.traceRoot ++ encU32LE p.friRoots.size ++ encListBytes id p.friRoots.toList ++
      encFp5 p.finalConst ++ encU32LE p.queries.size ++
      encListBytes encQueryOpening p.queries.toList)
    p.params
  simp only [ba_append_assoc, f902Header_size] at h ⊢
  rw [h]
  have hnqMod : p.params.numQueries % 4294967296 = p.params.numQueries := Nat.mod_eq_of_lt (by omega)
  simp only [hlb, hnqMod, V7ZkParams.isCertified128, show 3 % 4294967296 = 3 by omega,
    beq_self_eq_true, Bool.true_and]
  have hnot185 : ¬ (185 ≤ p.params.numQueries) := by omega
  simp [hnot185]

/-- Rejects `logBlowup = 4` with fewer than `136` queries. -/
theorem decodeF902_rejects_lb4_few_queries (p : V7ZkProof)
    (hlb : p.params.logBlowup = 4) (hnq : p.params.numQueries < 136) :
    decodeF902? (encodeF902 p) = none := by
  apply decodeF902_encode_readParams_none
  rw [encodeF902_eq]
  unfold encBody
  have h := readParams?_raw_mod f902Header
    (p.traceRoot ++ encU32LE p.friRoots.size ++ encListBytes id p.friRoots.toList ++
      encFp5 p.finalConst ++ encU32LE p.queries.size ++
      encListBytes encQueryOpening p.queries.toList)
    p.params
  simp only [ba_append_assoc, f902Header_size] at h ⊢
  rw [h]
  have hnqMod : p.params.numQueries % 4294967296 = p.params.numQueries := Nat.mod_eq_of_lt (by omega)
  simp only [hlb, hnqMod, V7ZkParams.isCertified128, show 4 % 4294967296 = 4 by omega,
    beq_self_eq_true, Bool.true_and]
  have hnot136 : ¬ (136 ≤ p.params.numQueries) := by omega
  simp [hnot136]

/-! ## Merkle Tree Completeness -/

private theorem hashBytesChecked_size (H : Hash64) (msg d : ByteArray)
    (h : hashBytesChecked H msg = some d) : d.size = digestSize := by
  unfold hashBytesChecked at h; dsimp only at h
  split at h
  · next hs => simp only [Option.some.injEq] at h; subst h; simpa using hs
  · contradiction

private theorem hashPairChecked_size (H : Hash64) (l r d : ByteArray)
    (h : hashPairChecked H l r = some d) : d.size = digestSize := by
  unfold hashPairChecked at h; dsimp only at h
  split at h
  · split at h
    · next hs => simp only [Option.some.injEq] at h; subst h; simpa using hs
    · contradiction
  · contradiction

private theorem hashLeavesLoop_spec (H : Hash64) (leaves : Array ByteArray) :
    ∀ (rem idx : Nat) (acc out : Array ByteArray),
      hashLeavesLoop H leaves rem idx acc = some out →
      out.size = acc.size + rem ∧
      (∀ j, j < acc.size → out[j]? = acc[j]?) ∧
      (∀ k, k < rem →
        ∃ leaf d, leaves[idx + k]? = some leaf ∧
          hashBytesChecked H leaf = some d ∧
          d.size = digestSize ∧
          out[acc.size + k]? = some d) := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc out h
    simp only [hashLeavesLoop, Option.some.injEq] at h
    subst h
    refine ⟨by omega, fun _ _ => rfl, fun _ hk => by omega⟩
  | succ rem ih =>
    intro idx acc out h
    unfold hashLeavesLoop at h
    cases hl : leaves[idx]? with
    | none => simp [hl] at h
    | some leaf =>
      cases hd : hashBytesChecked H leaf with
      | none => simp [hl, hd] at h
      | some d =>
        simp only [hl, hd, Option.bind_eq_bind, Option.bind_some] at h
        obtain ⟨hsz, hpre, hpost⟩ := ih (idx + 1) (acc.push d) out h
        refine ⟨by rw [hsz, Array.size_push]; omega, ?_, ?_⟩
        · intro j hj
          rw [hpre j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj]
        · intro k hk
          cases k with
          | zero =>
            refine ⟨leaf, d, by simpa using hl, hd, hashBytesChecked_size H leaf d hd, ?_⟩
            rw [Nat.add_zero, hpre acc.size (by rw [Array.size_push]; omega), Array.getElem?_push_size]
          | succ k' =>
            obtain ⟨lf, dg, hlf, hdg, hdgSz, ho⟩ := hpost k' (by omega)
            refine ⟨lf, dg, by simpa [show idx + 1 + k' = idx + (k' + 1) by omega] using hlf,
              hdg, hdgSz, ?_⟩
            rw [Array.size_push] at ho
            simpa [show acc.size + 1 + k' = acc.size + (k' + 1) by omega] using ho

private theorem hashLeaves_spec (H : Hash64) (leaves out : Array ByteArray)
    (h : hashLeaves H leaves = some out) :
    out.size = leaves.size ∧
    (∀ k, k < leaves.size →
      ∃ leaf d, leaves[k]? = some leaf ∧
        hashBytesChecked H leaf = some d ∧
        d.size = digestSize ∧
        out[k]? = some d) := by
  obtain ⟨hsz, _, hpost⟩ := hashLeavesLoop_spec H leaves leaves.size 0 #[] out h
  exact ⟨by simpa using hsz, fun k hk => by simpa using hpost k hk⟩

private theorem merklePairLoop_spec (H : Hash64) (nodes : Array ByteArray) :
    ∀ (rem idx : Nat) (acc out : Array ByteArray),
      merklePairLoop H nodes idx rem acc = some out →
      out.size = acc.size + rem ∧
      (∀ j, j < acc.size → out[j]? = acc[j]?) ∧
      (∀ k, k < rem →
        ∃ l r p, nodes[idx + 2 * k]? = some l ∧
          nodes[idx + 2 * k + 1]? = some r ∧
          hashPairChecked H l r = some p ∧
          p.size = digestSize ∧
          out[acc.size + k]? = some p) := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc out h
    simp only [merklePairLoop, Option.some.injEq] at h
    subst h
    refine ⟨by omega, fun _ _ => rfl, fun _ hk => by omega⟩
  | succ rem ih =>
    intro idx acc out h
    unfold merklePairLoop at h
    cases hl : nodes[idx]? with
    | none => simp [hl] at h
    | some l =>
      cases hr : nodes[idx + 1]? with
      | none => simp [hl, hr] at h
      | some r =>
        cases hp : hashPairChecked H l r with
        | none => simp [hl, hr, hp] at h
        | some p =>
          simp only [hl, hr, hp, Option.bind_eq_bind, Option.bind_some] at h
          obtain ⟨hsz, hpre, hpost⟩ := ih (idx + 2) (acc.push p) out h
          refine ⟨by rw [hsz, Array.size_push]; omega, ?_, ?_⟩
          · intro j hj
            rw [hpre j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj]
          · intro k hk
            cases k with
            | zero =>
              refine ⟨l, r, p, by simpa using hl, by simpa using hr, hp,
                hashPairChecked_size H l r p hp, ?_⟩
              rw [Nat.add_zero, hpre acc.size (by rw [Array.size_push]; omega), Array.getElem?_push_size]
            | succ k' =>
              obtain ⟨l', r', p', hl', hr', hp', hpSz, ho⟩ := hpost k' (by omega)
              refine ⟨l', r', p',
                by simpa [show idx + 2 + 2 * k' = idx + 2 * (k' + 1) by omega] using hl',
                by simpa [show idx + 2 + 2 * k' + 1 = idx + 2 * (k' + 1) + 1 by omega] using hr',
                hp', hpSz, ?_⟩
              rw [Array.size_push] at ho
              simpa [show acc.size + 1 + k' = acc.size + (k' + 1) by omega] using ho

private theorem merklePairLayer_spec (H : Hash64) (nodes next : Array ByteArray) (d : Nat)
    (hsz : nodes.size = 2 ^ (d + 1)) (h : merklePairLayer H nodes = some next) :
    next.size = 2 ^ d ∧
    (∀ k, k < 2 ^ d →
      ∃ l r p, nodes[2 * k]? = some l ∧
        nodes[2 * k + 1]? = some r ∧
        hashPairChecked H l r = some p ∧
        p.size = digestSize ∧
        next[k]? = some p) := by
  unfold merklePairLayer at h
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
  have heven : nodes.size % 2 = 0 := by omega
  have hdiv : nodes.size / 2 = 2 ^ d := by omega
  simp only [heven, beq_self_eq_true, ↓reduceIte, hdiv] at h
  obtain ⟨hnsz, _, hpost⟩ := merklePairLoop_spec H nodes (2 ^ d) 0 #[] next h
  exact ⟨by simpa using hnsz, fun k hk => by simpa using hpost k hk⟩

private theorem nat_xor_one (n : Nat) :
    Nat.xor n 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (n ^^^ 1).testBit i = _
  rw [Nat.testBit_xor]
  by_cases hi : i = 0
  · subst hi
    simp only [Nat.testBit_zero]
    by_cases he : n % 2 = 0
    · simp [he, Nat.add_mod]
    · have ho : n % 2 = 1 := by omega
      simp [ho, show (n - 1) % 2 = 0 by omega]
  · have h1 : (1 : Nat).testBit i = false := by
      cases i with
      | zero => contradiction
      | succ k => simp [Nat.testBit_succ]
    rw [h1, Bool.xor_false]
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte]
      have : (n + 1).testBit i = n.testBit i := by
        cases i with
        | zero => contradiction
        | succ k => rw [Nat.testBit_succ, Nat.testBit_succ]; congr 1; omega
      exact this.symm
    · simp only [he, ↓reduceIte]
      have : (n - 1).testBit i = n.testBit i := by
        cases i with
        | zero => contradiction
        | succ k => rw [Nat.testBit_succ, Nat.testBit_succ]; congr 1; omega
      exact this.symm

private theorem merkleRootNodes_size (H : Hash64) :
    ∀ (d : Nat) (nodes : Array ByteArray) (root : ByteArray),
      merkleRootNodes H d nodes = some root → root.size = digestSize := by
  intro d
  induction d with
  | zero =>
    intro nodes root h
    unfold merkleRootNodes at h
    cases h0 : nodes[0]? with
    | none => simp [h0] at h
    | some r =>
      simp only [h0] at h
      split at h
      · next hs => simp only [Bool.and_eq_true, beq_iff_eq] at hs; simp only [Option.some.injEq] at h; subst h; exact hs.2
      · contradiction
  | succ d ih =>
    intro nodes root h
    unfold merkleRootNodes at h
    split at h
    · cases hn : merklePairLayer H nodes with
      | none => simp [hn] at h
      | some next =>
        simp only [hn, Option.bind_eq_bind, Option.bind_some] at h
        exact ih next root h
    · contradiction

theorem merkleVerifyNode_merkleProveNodes (H : Hash64) :
    ∀ (d : Nat) (nodes : Array ByteArray) (idx : Nat) (acc path : Array ByteArray)
      (root : ByteArray),
      nodes.size = 2 ^ d →
      idx < 2 ^ d →
      merkleRootNodes H d nodes = some root →
      merkleProveNodes H d nodes idx acc = some path →
      ∃ cur, nodes[idx]? = some cur ∧
        cur.size = digestSize ∧
        path.size = acc.size + d ∧
        (∀ j, j < acc.size → path[j]? = acc[j]?) ∧
        merkleVerifyNode H root d idx cur path acc.size = true := by
  intro d
  induction d with
  | zero =>
    intro nodes idx acc path root hsz hidx hroot hprove
    have hidx0 : idx = 0 := by omega
    subst hidx0
    unfold merkleRootNodes at hroot
    unfold merkleProveNodes at hprove
    cases h0 : nodes[0]? with
    | none => simp [h0] at hroot
    | some r =>
      simp only [h0] at hroot
      have h1 : nodes.size = 1 := by simpa using hsz
      simp only [h1, beq_self_eq_true, Bool.true_and, ↓reduceIte, Option.some.injEq] at hprove hroot
      subst hprove
      split at hroot
      · next hrSz =>
        simp only [Option.some.injEq] at hroot
        subst hroot
        refine ⟨r, rfl, by simpa using hrSz, by omega, fun _ _ => rfl, ?_⟩
        simp [merkleVerifyNode, hrSz]
      · contradiction
  | succ d ih =>
    intro nodes idx acc path root hsz hidx hroot hprove
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    unfold merkleRootNodes at hroot
    unfold merkleProveNodes at hprove
    simp only [hsz, hidx, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hroot hprove
    cases hsib : nodes[idx.xor 1]? with
    | none =>
      rw [hsib] at hprove
      simp at hprove
    | some sib =>
      cases hnext : merklePairLayer H nodes with
      | none => simp [hnext, Option.bind_eq_bind] at hroot
      | some next =>
        simp only [hnext, Option.bind_eq_bind, Option.bind_some] at hroot
        rw [hsib] at hprove
        simp only [Option.bind_eq_bind, Option.bind_some, hnext] at hprove
        obtain ⟨hnsz, hnGet⟩ := merklePairLayer_spec H nodes next d hsz hnext
        obtain ⟨parent, hpGet, hpSz, hpathSz, hpathPre, hverify⟩ :=
          ih next (idx / 2) (acc.push sib) path root hnsz (by omega) hroot hprove
        obtain ⟨l, r, p, hl, hr, hhash, _, hnp⟩ := hnGet (idx / 2) (by omega)
        rw [hnp] at hpGet
        simp only [Option.some.injEq] at hpGet
        subst hpGet
        have hpathAtAcc : path[acc.size]? = some sib := by
          rw [hpathPre acc.size (by rw [Array.size_push]; omega), Array.getElem?_push_size]
        have hxor : idx.xor 1 = if idx % 2 = 0 then idx + 1 else idx - 1 := nat_xor_one idx
        by_cases heven : idx % 2 = 0
        · rw [hxor, ite_eq_left heven] at hsib
          rw [show 2 * (idx / 2) = idx by omega] at hl
          rw [show 2 * (idx / 2) + 1 = idx + 1 by omega, hsib] at hr
          simp only [Option.some.injEq] at hr
          subst hr
          have hlSz : l.size = digestSize := by
            unfold hashPairChecked at hhash
            split at hhash
            · next hs => simp only [Bool.and_eq_true, beq_iff_eq] at hs; exact hs.1
            · contradiction
          refine ⟨l, hl, hlSz, by rw [hpathSz, Array.size_push]; omega,
            fun j hj => by rw [hpathPre j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj], ?_⟩
          unfold merkleVerifyNode
          rw [hpathAtAcc]
          simp only [heven, beq_self_eq_true, ↓reduceIte, hhash]
          simpa [Array.size_push] using hverify
        · rw [hxor, ite_eq_right heven] at hsib
          rw [show 2 * (idx / 2) = idx - 1 by omega, hsib] at hl
          rw [show 2 * (idx / 2) + 1 = idx by omega] at hr
          simp only [Option.some.injEq] at hl
          subst hl
          have hrSz : r.size = digestSize := by
            unfold hashPairChecked at hhash
            split at hhash
            · next hs => simp only [Bool.and_eq_true, beq_iff_eq] at hs; exact hs.2
            · contradiction
          refine ⟨r, hr, hrSz, by rw [hpathSz, Array.size_push]; omega,
            fun j hj => by rw [hpathPre j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj], ?_⟩
          unfold merkleVerifyNode
          rw [hpathAtAcc]
          have hne : (idx % 2 == 0) = false := by simp only [beq_eq_false_iff_ne]; exact heven
          simp only [hne, Bool.false_eq_true, ↓reduceIte, hhash]
          simpa [Array.size_push] using hverify

/-- Merkle opening completeness from hashed leaf nodes. -/
theorem merkleVerify_merkleProveFromNodes (H : Hash64) (depth idx : Nat)
    (hashed : Array ByteArray) (root leaf : ByteArray) (path : Array ByteArray)
    (hsz : hashed.size = 2 ^ depth) (hidx : idx < 2 ^ depth)
    (hroot : merkleRootNodes H depth hashed = some root)
    (hleaf : hashBytesChecked H leaf = hashed[idx]?)
    (hprove : merkleProveFromNodes H depth hashed idx = some path) :
    merkleVerify H root depth idx leaf path = true := by
  obtain ⟨cur, hcur, _, hpathSz, _, hverify⟩ :=
    merkleVerifyNode_merkleProveNodes H depth hashed idx #[] path root hsz hidx hroot hprove
  have hrootSz := merkleRootNodes_size H depth hashed root hroot
  unfold merkleVerify
  simp only [hrootSz, show path.size = depth by simpa using hpathSz, hidx,
    beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]
  rw [hleaf, hcur]
  simpa using hverify

/-- Merkle opening completeness for any valid tree of size `2 ^ depth` and index `idx < 2 ^ depth`. -/
theorem merkleVerify_merkleProve (H : Hash64) (depth : Nat) (leaves : Array ByteArray)
    (idx : Nat) (root leaf : ByteArray) (path : Array ByteArray)
    (hsz : leaves.size = 2 ^ depth)
    (hidx : idx < 2 ^ depth)
    (hleaf : leaves[idx]? = some leaf)
    (hroot : merkleRoot H depth leaves = some root)
    (hprove : merkleProve H depth leaves idx = some path) :
    merkleVerify H root depth idx leaf path = true := by
  unfold merkleRoot at hroot
  unfold merkleProve at hprove
  simp only [hsz, hidx, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte] at hroot hprove
  cases hh : hashLeaves H leaves with
  | none => simp [hh] at hroot
  | some hashed =>
    simp only [hh, Option.bind_eq_bind, Option.bind_some] at hroot hprove
    obtain ⟨hhSz, hhGet⟩ := hashLeaves_spec H leaves hashed hh
    obtain ⟨lf, dg, hlf, hdg, _, hhd⟩ := hhGet idx (by omega)
    rw [hleaf] at hlf
    simp only [Option.some.injEq] at hlf
    subst hlf
    exact merkleVerify_merkleProveFromNodes H depth idx hashed root leaf path
      (by rw [hhSz, hsz]) hidx hroot (by rw [hdg, hhd]) hprove

/-! ## Prover-Verifier Completeness (`v7ZkVerify_v7ZkProve`) -/

private theorem canonical_isCanonicalGoldilocks (x : Goldilocks) (hx : x.Canonical) :
    isCanonicalGoldilocks x = true := by
  unfold isCanonicalGoldilocks
  simp only [decide_eq_true_eq]
  change x.val.toNat < Goldilocks.MOD_U64.toNat
  rw [Goldilocks.modU64_toNat]
  exact hx

private theorem canonical_isCanonicalFp5 (x : Fp5) (hx : x.Canonical) :
    isCanonicalFp5 x = true := by
  unfold isCanonicalFp5
  rcases hx with ⟨h0, h1, h2, h3, h4⟩
  simp [canonical_isCanonicalGoldilocks _ h0, canonical_isCanonicalGoldilocks _ h1,
    canonical_isCanonicalGoldilocks _ h2, canonical_isCanonicalGoldilocks _ h3,
    canonical_isCanonicalGoldilocks _ h4]

private theorem all_of_push {α : Type} (p : α → Bool) (arr : Array α) (x : α)
    (ha : arr.all p = true) (hx : p x = true) :
    (arr.push x).all p = true := by
  rw [Array.all_eq_true'] at ha ⊢
  intro y hy
  rw [Array.mem_push] at hy
  rcases hy with hy | rfl
  · exact ha y hy
  · exact hx

private theorem all_of_setIfInBounds {α : Type} (p : α → Bool) (arr : Array α) (i : Nat) (x : α)
    (ha : arr.all p = true) (hx : p x = true) :
    (arr.setIfInBounds i x).all p = true := by
  rw [Array.all_eq_true'] at ha ⊢
  intro y hy
  rw [Array.mem_iff_getElem] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  by_cases heq : j = i
  · subst heq
    have hlt : j < arr.size := by simpa [Array.size_setIfInBounds] using hj
    rw [Array.getElem_setIfInBounds_self hj]
    exact hx
  · rw [Array.getElem_setIfInBounds_ne (by simpa [Array.size_setIfInBounds] using hj) (Ne.symm heq)]
    exact ha _ (Array.getElem_mem _)

private theorem bitRevPermLoop_canon (src : Array Goldilocks) (logN : Nat)
    (hsrc : src.all isCanonicalGoldilocks = true) :
    ∀ rem i acc, acc.all isCanonicalGoldilocks = true →
      (bitRevPermLoop src logN rem i acc).size = acc.size + rem ∧
      (bitRevPermLoop src logN rem i acc).all isCanonicalGoldilocks = true := by
  intro rem
  induction rem with
  | zero => intro i acc ha; exact ⟨by simp [bitRevPermLoop], by simpa [bitRevPermLoop] using ha⟩
  | succ rem ih =>
    intro i acc ha
    unfold bitRevPermLoop
    have hv : isCanonicalGoldilocks (src[bitReverse logN i]?.getD Goldilocks.zero) = true := by
      cases hg : src[bitReverse logN i]? with
      | none =>
        simpa using canonical_isCanonicalGoldilocks Goldilocks.zero Goldilocks.canonical_zero
      | some v =>
        rw [Array.all_eq_true'] at hsrc
        simpa using hsrc v (Array.mem_of_getElem? hg)
    obtain ⟨hs, hc⟩ := ih (i + 1) (acc.push _) (all_of_push _ _ _ ha hv)
    exact ⟨by rw [hs, Array.size_push]; omega, hc⟩

private theorem butterflyInner_canon (start half : Nat) (wStep : Goldilocks) :
    ∀ rem j w arr, arr.all isCanonicalGoldilocks = true →
      (butterflyInner arr start half wStep rem j w).size = arr.size ∧
      (butterflyInner arr start half wStep rem j w).all isCanonicalGoldilocks = true := by
  intro rem
  induction rem with
  | zero => intro j w arr ha; exact ⟨rfl, ha⟩
  | succ rem ih =>
    intro j w arr ha
    unfold butterflyInner
    let u := arr[start + j]?.getD Goldilocks.zero
    let t := Goldilocks.mul (arr[start + j + half]?.getD Goldilocks.zero) w
    have h1 := all_of_setIfInBounds isCanonicalGoldilocks arr (start + j)
      (Goldilocks.add u t) ha (canonical_isCanonicalGoldilocks _ (Goldilocks.canonical_add u t))
    have h2 := all_of_setIfInBounds isCanonicalGoldilocks (arr.setIfInBounds (start + j) (Goldilocks.add u t)) (start + j + half)
      (Goldilocks.sub u t) h1 (canonical_isCanonicalGoldilocks _ (Goldilocks.canonical_sub u t))
    obtain ⟨hs, hc⟩ := ih (j + 1) (Goldilocks.mul w wStep) _ h2
    simp only [Array.size_setIfInBounds] at hs
    exact ⟨hs, hc⟩

private theorem butterflyBlocks_canon (half m : Nat) (wStep : Goldilocks) :
    ∀ rem start arr, arr.all isCanonicalGoldilocks = true →
      (butterflyBlocks arr half m wStep rem start).size = arr.size ∧
      (butterflyBlocks arr half m wStep rem start).all isCanonicalGoldilocks = true := by
  intro rem
  induction rem with
  | zero => intro start arr ha; exact ⟨rfl, ha⟩
  | succ rem ih =>
    intro start arr ha
    unfold butterflyBlocks
    obtain ⟨hs1, hc1⟩ := butterflyInner_canon start half wStep half 0 Goldilocks.one arr ha
    obtain ⟨hs2, hc2⟩ := ih (start + m) _ hc1
    exact ⟨by rw [hs2, hs1], hc2⟩

private theorem nttStages_canon (logN : Nat) (omega : Goldilocks) :
    ∀ rem s arr, arr.all isCanonicalGoldilocks = true →
      (nttStages logN omega rem s arr).size = arr.size ∧
      (nttStages logN omega rem s arr).all isCanonicalGoldilocks = true := by
  intro rem
  induction rem with
  | zero => intro s arr ha; exact ⟨rfl, ha⟩
  | succ rem ih =>
    intro s arr ha
    unfold nttStages
    obtain ⟨hs1, hc1⟩ := butterflyBlocks_canon (2 ^ s) (2 ^ s * 2) _ (2 ^ logN / (2 ^ s * 2)) 0 arr ha
    obtain ⟨hs2, hc2⟩ := ih (s + 1) _ hc1
    exact ⟨by rw [hs2, hs1], hc2⟩

private theorem nttForward_spec (a out : Array Goldilocks) (logN : Nat)
    (h : nttForward a logN = some out) :
    out.size = 2 ^ logN ∧ out.all isCanonicalGoldilocks = true := by
  unfold nttForward at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    unfold nttForwardWithRoot
    have hmap : (a.map Goldilocks.canonicalize).all isCanonicalGoldilocks = true := by
      rw [Array.all_eq_true']
      intro y hy
      rw [Array.mem_map] at hy
      obtain ⟨x, _, rfl⟩ := hy
      exact canonical_isCanonicalGoldilocks _ (Goldilocks.canonical_canonicalize x)
    obtain ⟨hbpSz, hbpCan⟩ := bitRevPermLoop_canon _ logN hmap (2 ^ logN) 0 #[] (by simp)
    obtain ⟨hs, hc⟩ := nttStages_canon logN (rootOfUnity logN) logN 0 _ hbpCan
    exact ⟨by simpa [hs] using hbpSz, hc⟩
  · contradiction

private theorem cosetLde_spec (trace out : Array Goldilocks) (logDegree logBlowup : Nat)
    (h : cosetLde trace logDegree logBlowup = some out) :
    out.size = 2 ^ (logDegree + logBlowup) ∧ out.all isCanonicalGoldilocks = true := by
  unfold cosetLde at h
  split at h
  · cases hc : nttInverse trace logDegree with
    | none => simp [hc] at h
    | some coeffs =>
      simp only [hc, Option.bind_eq_bind, Option.bind_some] at h
      exact nttForward_spec _ out (logDegree + logBlowup) h
  · contradiction

private theorem friFoldStepLoop_spec (vals : Array Fp5) (alpha : Fp5)
    (eta inv2 : Goldilocks) :
    ∀ rem t x acc out,
      friFoldStepLoop vals alpha eta inv2 rem t x acc = some out →
      out.size = acc.size + rem ∧
      (acc.all isCanonicalFp5 = true → out.all isCanonicalFp5 = true) := by
  intro rem
  induction rem with
  | zero =>
    intro t x acc out h
    simp only [friFoldStepLoop, Option.some.injEq] at h
    subst h
    exact ⟨by omega, id⟩
  | succ rem ih =>
    intro t x acc out h
    unfold friFoldStepLoop at h
    cases hv0 : vals[t]? with
    | none => simp [hv0] at h
    | some v0 =>
      cases hv1 : vals[t + vals.size / 2]? with
      | none => simp [hv0, hv1] at h
      | some v1 =>
        simp only [hv0, hv1, Option.bind_eq_bind, Option.bind_some] at h
        obtain ⟨hsz, hc⟩ := ih (t + 1) (Goldilocks.mul x eta) _ out h
        refine ⟨by rw [hsz, Array.size_push]; omega, fun ha => hc ?_⟩
        exact all_of_push _ _ _ ha (canonical_isCanonicalFp5 _ (Fp5.canonical_add _ _))

private theorem friFoldCoset_canon (vals : Array Fp5) (x0 etaBase : Goldilocks) (alpha : Fp5) :
    ∀ s out, friFoldCoset vals x0 etaBase alpha s = some out →
      isCanonicalFp5 out = true := by
  intro s
  induction s generalizing vals x0 etaBase alpha with
  | zero =>
    intro out h
    unfold friFoldCoset at h
    cases hv : vals[0]? with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        exact canonical_isCanonicalFp5 _ (Fp5.canonical_canonicalize v)
      · contradiction
  | succ s ih =>
    intro out h
    unfold friFoldCoset at h
    split at h
    · cases hn : friFoldStepLoop vals alpha etaBase goldilocksInv2 (2 ^ s) 0 x0 #[] with
      | none => simp [hn] at h
      | some next =>
        simp only [hn, Option.bind_eq_bind, Option.bind_some] at h
        exact ih next (Goldilocks.sqr x0) (Goldilocks.sqr etaBase) (Fp5.sqr alpha) out h
    · contradiction

private theorem gatherCosetLoop_spec (layer : Array Fp5) (bucket numBuckets : Nat) :
    ∀ rem t acc out,
      gatherCosetLoop layer bucket numBuckets rem t acc = some out →
      out.size = acc.size + rem ∧
      (∀ j, j < acc.size → out[j]? = acc[j]?) ∧
      (∀ k, k < rem → out[acc.size + k]? = layer[bucket + (t + k) * numBuckets]?) := by
  intro rem
  induction rem with
  | zero =>
    intro t acc out h
    simp only [gatherCosetLoop, Option.some.injEq] at h
    subst h
    exact ⟨by omega, fun _ _ => rfl, fun _ hk => by omega⟩
  | succ rem ih =>
    intro t acc out h
    unfold gatherCosetLoop at h
    cases hv : layer[bucket + t * numBuckets]? with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨hsz, hpre, hpost⟩ := ih (t + 1) (acc.push v) out h
      refine ⟨by rw [hsz, Array.size_push]; omega, ?_, ?_⟩
      · intro j hj
        rw [hpre j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj]
      · intro k hk
        cases k with
        | zero =>
          rw [Nat.add_zero, Nat.add_zero, hpre acc.size (by rw [Array.size_push]; omega),
            Array.getElem?_push_size, hv]
        | succ k' =>
          have := hpost k' (by omega)
          rw [Array.size_push] at this
          simpa [show acc.size + 1 + k' = acc.size + (k' + 1) by omega,
            show t + 1 + k' = t + (k' + 1) by omega] using this

private theorem friFoldLayerLoop_spec (layer : Array Fp5) (step numBuckets : Nat)
    (shift omega : Goldilocks) (alpha : Fp5) :
    ∀ rem b acc out,
      friFoldLayerLoop layer step numBuckets shift omega alpha rem b acc = some out →
      out.size = acc.size + rem ∧
      (∀ j, j < acc.size → out[j]? = acc[j]?) ∧
      (acc.all isCanonicalFp5 = true → out.all isCanonicalFp5 = true) ∧
      (∀ k, k < rem →
        ∃ coset folded,
          gatherCosetLoop layer (b + k) numBuckets (2 ^ step) 0 #[] = some coset ∧
          friFoldCoset coset (Goldilocks.mul shift (Goldilocks.pow omega (b + k)))
            (Goldilocks.pow omega numBuckets) alpha step = some folded ∧
          out[acc.size + k]? = some folded) := by
  intro rem
  induction rem with
  | zero =>
    intro b acc out h
    simp only [friFoldLayerLoop, Option.some.injEq] at h
    subst h
    exact ⟨by omega, fun _ _ => rfl, id, fun _ hk => by omega⟩
  | succ rem ih =>
    intro b acc out h
    unfold friFoldLayerLoop at h
    cases hc : gatherCosetLoop layer b numBuckets (2 ^ step) 0 #[] with
    | none => simp [hc] at h
    | some coset =>
      cases hf : friFoldCoset coset (Goldilocks.mul shift (Goldilocks.pow omega b))
          (Goldilocks.pow omega numBuckets) alpha step with
      | none => simp [hc, hf] at h
      | some folded =>
        simp only [hc, hf, Option.bind_eq_bind, Option.bind_some] at h
        obtain ⟨hsz, hpre, hcan, hpost⟩ := ih (b + 1) (acc.push folded) out h
        refine ⟨by rw [hsz, Array.size_push]; omega, ?_, ?_, ?_⟩
        · intro j hj
          rw [hpre j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj]
        · intro ha
          exact hcan (all_of_push _ _ _ ha (friFoldCoset_canon _ _ _ _ _ _ hf))
        · intro k hk
          cases k with
          | zero =>
            refine ⟨coset, folded, by simpa using hc, by simpa using hf, ?_⟩
            rw [Nat.add_zero, hpre acc.size (by rw [Array.size_push]; omega), Array.getElem?_push_size]
          | succ k' =>
            obtain ⟨cs, fd, hcs, hfd, ho⟩ := hpost k' (by omega)
            rw [Array.size_push] at ho
            refine ⟨cs, fd,
              by simpa [show b + 1 + k' = b + (k' + 1) by omega] using hcs,
              by simpa [show b + 1 + k' = b + (k' + 1) by omega] using hfd,
              by simpa [show acc.size + 1 + k' = acc.size + (k' + 1) by omega] using ho⟩

private theorem friFoldLayer_spec (layer out : Array Fp5) (logN step accum : Nat) (alpha : Fp5)
    (h : friFoldLayer layer logN step accum alpha = some out) :
    step ≤ logN ∧
    layer.size = 2 ^ logN ∧
    out.size = 2 ^ (logN - step) ∧
    out.all isCanonicalFp5 = true ∧
    (∀ b, b < 2 ^ (logN - step) →
      ∃ coset folded,
        coset.size = 2 ^ step ∧
        (∀ t, t < 2 ^ step → coset[t]? = layer[b + t * 2 ^ (logN - step)]?) ∧
        friFoldCoset coset
          (Goldilocks.mul (Goldilocks.pow goldilocksGen (2 ^ accum))
            (Goldilocks.pow (rootOfUnity logN) b))
          (Goldilocks.pow (rootOfUnity logN) (2 ^ (logN - step))) alpha step = some folded ∧
        out[b]? = some folded) := by
  unfold friFoldLayer at h
  split at h
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    have hstep : step ≤ logN := hcond.1
    have hlsz : layer.size = 2 ^ logN := hcond.2
    obtain ⟨hsz, _, hcan, hpost⟩ := friFoldLayerLoop_spec layer step (2 ^ (logN - step))
      (Goldilocks.pow goldilocksGen (2 ^ accum)) (rootOfUnity logN) alpha (2 ^ (logN - step)) 0 #[] out h
    refine ⟨hstep, hlsz, by simpa using hsz, hcan (by simp), ?_⟩
    intro b hb
    obtain ⟨coset, folded, hcg, hcf, ho⟩ := hpost b hb
    obtain ⟨hcsz, _, hcget⟩ := gatherCosetLoop_spec layer b (2 ^ (logN - step)) (2 ^ step) 0 #[] coset (by simpa using hcg)
    refine ⟨coset, folded, by simpa using hcsz, fun t ht => by simpa using hcget t ht,
      by simpa using hcf, by simpa using ho⟩
  · contradiction

private theorem buildLeaves0Loop_spec (evals : Array Goldilocks) (salts : Array ByteArray) :
    ∀ rem i acc out,
      buildLeaves0Loop evals salts rem i acc = some out →
      out.size = acc.size + rem ∧
      (∀ j, j < acc.size → out[j]? = acc[j]?) ∧
      (∀ k, k < rem →
        ∃ v s pre, evals[i + k]? = some v ∧
          salts[i + k]? = some s ∧
          leafPreimage0 v s = some pre ∧
          out[acc.size + k]? = some pre) := by
  intro rem
  induction rem with
  | zero =>
    intro i acc out h
    simp only [buildLeaves0Loop, Option.some.injEq] at h
    subst h
    exact ⟨by omega, fun _ _ => rfl, fun _ hk => by omega⟩
  | succ rem ih =>
    intro i acc out h
    unfold buildLeaves0Loop at h
    cases hv : evals[i]? with
    | none => simp [hv] at h
    | some v =>
      cases hs : salts[i]? with
      | none => simp [hv, hs] at h
      | some s =>
        cases hp : leafPreimage0 v s with
        | none => simp [hv, hs, hp] at h
        | some pre =>
          simp only [hv, hs, hp, Option.bind_eq_bind, Option.bind_some] at h
          obtain ⟨hsz, hpre, hpost⟩ := ih (i + 1) (acc.push pre) out h
          refine ⟨by rw [hsz, Array.size_push]; omega, ?_, ?_⟩
          · intro j hj
            rw [hpre j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj]
          · intro k hk
            cases k with
            | zero =>
              refine ⟨v, s, pre, by simpa using hv, by simpa using hs, hp, ?_⟩
              rw [Nat.add_zero, hpre acc.size (by rw [Array.size_push]; omega), Array.getElem?_push_size]
            | succ k' =>
              obtain ⟨v', s', pre', hv', hs', hp', ho⟩ := hpost k' (by omega)
              rw [Array.size_push] at ho
              refine ⟨v', s', pre',
                by simpa [show i + 1 + k' = i + (k' + 1) by omega] using hv',
                by simpa [show i + 1 + k' = i + (k' + 1) by omega] using hs',
                hp',
                by simpa [show acc.size + 1 + k' = acc.size + (k' + 1) by omega] using ho⟩

private theorem buildLeavesFriLoop_spec (H : Hash64) (layerIdx : Nat)
    (evals : Array Fp5) (baseSalts : Array ByteArray) :
    ∀ rem i accS accL outS outL,
      buildLeavesFriLoop H layerIdx evals baseSalts rem i accS accL = some (outS, outL) →
      outS.size = accS.size + rem ∧
      outL.size = accL.size + rem ∧
      (∀ j, j < accS.size → outS[j]? = accS[j]?) ∧
      (∀ j, j < accL.size → outL[j]? = accL[j]?) ∧
      (allDigest64 accS = true → allDigest64 outS = true) ∧
      (∀ k, k < rem →
        ∃ v s pre, evals[i + k]? = some v ∧
          s.size = digestSize ∧
          leafPreimageFri layerIdx v s = some pre ∧
          outS[accS.size + k]? = some s ∧
          outL[accL.size + k]? = some pre) := by
  intro rem
  induction rem with
  | zero =>
    intro i accS accL outS outL h
    simp only [buildLeavesFriLoop, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by omega, by omega, fun _ _ => rfl, fun _ _ => rfl, id, fun _ hk => by omega⟩
  | succ rem ih =>
    intro i accS accL outS outL h
    unfold buildLeavesFriLoop at h
    cases hv : evals[i]? with
    | none => simp [hv] at h
    | some v =>
      cases hbs : baseSalts[i]? with
      | none => simp [hv, hbs] at h
      | some bs =>
        cases hs : deriveLayerSalt H layerIdx i bs with
        | none => simp [hv, hbs, hs] at h
        | some s =>
          cases hp : leafPreimageFri layerIdx v s with
          | none => simp [hv, hbs, hs, hp] at h
          | some pre =>
            simp only [hv, hbs, hs, hp, Option.bind_eq_bind, Option.bind_some] at h
            have hsSz : s.size = digestSize := by
              unfold deriveLayerSalt at hs
              split at hs
              · exact hashBytesChecked_size H _ s hs
              · contradiction
            obtain ⟨hsS, hsL, hpreS, hpreL, hdigS, hpost⟩ := ih (i + 1) (accS.push s) (accL.push pre) outS outL h
            refine ⟨by rw [hsS, Array.size_push]; omega,
              by rw [hsL, Array.size_push]; omega,
              fun j hj => by rw [hpreS j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj],
              fun j hj => by rw [hpreL j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj],
              fun ha => hdigS (all_of_push _ _ _ ha (by simp [hsSz])), ?_⟩
            intro k hk
            cases k with
            | zero =>
              refine ⟨v, s, pre, by simpa using hv, hsSz, hp, ?_, ?_⟩
              · rw [Nat.add_zero, hpreS accS.size (by rw [Array.size_push]; omega), Array.getElem?_push_size]
              · rw [Nat.add_zero, hpreL accL.size (by rw [Array.size_push]; omega), Array.getElem?_push_size]
            | succ k' =>
              obtain ⟨v', s', pre', hv', hsSz', hp', hoS, hoL⟩ := hpost k' (by omega)
              rw [Array.size_push] at hoS hoL
              refine ⟨v', s', pre',
                by simpa [show i + 1 + k' = i + (k' + 1) by omega] using hv',
                hsSz', hp',
                by simpa [show accS.size + 1 + k' = accS.size + (k' + 1) by omega] using hoS,
                by simpa [show accL.size + 1 + k' = accL.size + (k' + 1) by omega] using hoL⟩

private def CommittedLayerValid (H : Hash64) (layerIdx : Nat) (cl : CommittedLayer) : Prop :=
  cl.evals.size = 2 ^ cl.logN ∧
  cl.evals.all isCanonicalFp5 = true ∧
  cl.salts.size = 2 ^ cl.logN ∧
  allDigest64 cl.salts = true ∧
  cl.hashed.size = 2 ^ cl.logN ∧
  cl.root.size = digestSize ∧
  merkleRootNodes H cl.logN cl.hashed = some cl.root ∧
  (∀ i, i < 2 ^ cl.logN →
    ∃ v s pre,
      cl.evals[i]? = some v ∧
      cl.salts[i]? = some s ∧
      s.size = digestSize ∧
      leafPreimageFri layerIdx v s = some pre ∧
      hashBytesChecked H pre = cl.hashed[i]?)

private theorem proveFriLoop_spec (H : Hash64) (baseSalts : Array ByteArray) :
    ∀ (steps : List Nat) (layerIdx logN accum : Nat) (curEvals : Array Fp5)
      (t : Transcript) (layers0 : Array CommittedLayer) (roots0 : Array ByteArray)
      (alphas0 : Array Fp5) (layers : Array CommittedLayer) (roots : Array ByteArray)
      (alphas : Array Fp5) (tEnd : Transcript) (finalEvals : Array Fp5),
      layers0.size = layerIdx →
      roots0.size = layerIdx →
      alphas0.size = layerIdx →
      curEvals.size = 2 ^ logN →
      curEvals.all isCanonicalFp5 = true →
      proveFriLoop H baseSalts steps layerIdx logN accum curEvals t layers0 roots0 alphas0 =
        some (layers, roots, alphas, tEnd, finalEvals) →
      layers.size = layerIdx + (steps.length - 1) ∧
      roots.size = layerIdx + (steps.length - 1) ∧
      alphas.size = layerIdx + steps.length ∧
      finalEvals.all isCanonicalFp5 = true ∧
      (∀ j, j < layerIdx → layers[j]? = layers0[j]?) ∧
      (∀ j, j < layerIdx → roots[j]? = roots0[j]?) ∧
      (∀ j, j < layerIdx → alphas[j]? = alphas0[j]?) ∧
      deriveChallengesLoop H roots steps.length layerIdx t alphas0 = some (alphas, tEnd) ∧
      (match steps with
        | [] => finalEvals = curEvals
        | s0 :: rest =>
          ∃ alpha0 next0,
            alphas[layerIdx]? = some alpha0 ∧
            friFoldLayer curEvals logN s0 accum alpha0 = some next0 ∧
            (match rest with
              | [] => finalEvals = next0
              | s1 :: _ =>
                ∃ cl0,
                  layers[layerIdx]? = some cl0 ∧
                  cl0.logN = logN - s0 ∧
                  cl0.step = s1 ∧
                  cl0.accum = accum + s0 ∧
                  cl0.evals = next0)) ∧
      (∀ k, k < steps.length - 1 →
        ∃ cl rt alpha,
          layers[layerIdx + k]? = some cl ∧
          roots[layerIdx + k]? = some rt ∧
          alphas[layerIdx + k + 1]? = some alpha ∧
          cl.root = rt ∧
          cl.logN = logN - (steps.take (k + 1)).sum ∧
          cl.step = steps[k + 1]?.getD 0 ∧
          cl.accum = accum + (steps.take (k + 1)).sum ∧
          CommittedLayerValid H (layerIdx + k + 1) cl ∧
          ∃ next,
            friFoldLayer cl.evals cl.logN cl.step cl.accum alpha = some next ∧
            (if k + 1 < steps.length - 1 then
              ∃ clNext,
                layers[layerIdx + k + 1]? = some clNext ∧
                clNext.logN = cl.logN - cl.step ∧
                clNext.evals = next
             else
              finalEvals = next)) := by
  intro steps
  induction steps with
  | nil =>
    intro layerIdx logN accum curEvals t layers0 roots0 alphas0 layers roots alphas tEnd finalEvals
      hL0 hR0 hA0 _ hcurCan h
    simp only [proveFriLoop, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨by omega, by omega, by omega, hcurCan, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      by simp [deriveChallengesLoop], rfl, fun _ hk => by simp at hk⟩
  | cons step rest ih =>
    intro layerIdx logN accum curEvals t layers0 roots0 alphas0 layers roots alphas tEnd finalEvals
      hL0 hR0 hA0 hcurSz _ h
    unfold proveFriLoop at h
    cases hsq : t.squeezeFp5 H (labelAlpha ++ encU32LE layerIdx) with
    | none => simp [hsq] at h
    | some sq =>
      rcases sq with ⟨alpha, t1⟩
      simp only [hsq, Option.bind_eq_bind, Option.bind_some] at h
      cases hfold : friFoldLayer curEvals logN step accum alpha with
      | none => rw [hfold] at h; contradiction
      | some nextEvals =>
        simp only [hfold, Option.bind_some] at h
        obtain ⟨_, _, hnextSz, hnextCan, _⟩ :=
          friFoldLayer_spec curEvals nextEvals logN step accum alpha hfold
        cases rest with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨by simp; omega, by simp; omega, by rw [Array.size_push]; simp; omega, hnextCan,
            fun _ _ => rfl, fun _ _ => rfl,
            fun j hj => by rw [array_getElem?_push_lt' _ _ (by omega)],
            by simp [deriveChallengesLoop, hsq],
            ⟨alpha, nextEvals, by rw [← hA0, Array.getElem?_push_size], hfold, rfl⟩,
            fun _ hk => by simp at hk⟩
        | cons nextStep restTail =>
          cases hbl : buildLeavesFriLoop H (layerIdx + 1) nextEvals baseSalts nextEvals.size 0 #[] #[] with
          | none => rw [hbl] at h; contradiction
          | some lPair =>
            rcases lPair with ⟨lSalts, lLeaves⟩
            simp only [hbl, Option.bind_some] at h
            cases hhl : hashLeaves H lLeaves with
            | none => rw [hhl] at h; contradiction
            | some hashed =>
              simp only [hhl, Option.bind_some] at h
              cases hmrt : merkleRootNodes H (logN - step) hashed with
              | none => rw [hmrt] at h; contradiction
              | some root =>
                simp only [hmrt, Option.bind_some] at h
                cases habs : t1.absorb H (labelFri ++ encU32LE layerIdx) root with
                | none => rw [habs] at h; contradiction
                | some t2 =>
                  simp only [habs, Option.bind_some] at h
                  obtain ⟨hlSSz, hlLSz, _, _, hlSDig, hlGet⟩ :=
                    buildLeavesFriLoop_spec H (layerIdx + 1) nextEvals baseSalts nextEvals.size 0 #[] #[]
                      lSalts lLeaves hbl
                  obtain ⟨hhSz, hhGet⟩ := hashLeaves_spec H lLeaves hashed hhl
                  have hrtSz := merkleRootNodes_size H (logN - step) hashed root hmrt
                  let cl : CommittedLayer :=
                    { logN := logN - step
                      step := nextStep
                      accum := accum + step
                      evals := nextEvals
                      salts := lSalts
                      hashed := hashed
                      root := root }
                  have hclValid : CommittedLayerValid H (layerIdx + 1) cl := by
                    refine ⟨hnextSz, hnextCan,
                      by simp only [cl, hlSSz, Array.size_empty, Nat.zero_add]; exact hnextSz,
                      hlSDig (by simp [allDigest64]),
                      by simp only [cl, hhSz, hlLSz, Array.size_empty, Nat.zero_add]; exact hnextSz,
                      hrtSz, hmrt, ?_⟩
                    intro i hi
                    simp only [cl] at hi
                    obtain ⟨v, s, pre, hv, hsSz, hpre, hoS, hoL⟩ := hlGet i (by omega)
                    obtain ⟨lf, dg, hlf, hdg, _, hhd⟩ :=
                      hhGet i (by rw [hlLSz, Array.size_empty, Nat.zero_add]; omega)
                    simp only [Nat.zero_add, Array.size_empty] at hv hoS hoL
                    rw [hoL] at hlf
                    simp only [Option.some.injEq] at hlf
                    subst hlf
                    exact ⟨v, s, pre, hv, hoS, hsSz, hpre, by rw [hdg, hhd]⟩
                  obtain ⟨hLSz, hRSz, hASz, hFinCan, hLPre, hRPre, hAPre, hDer, hHead, hAll⟩ :=
                    ih (layerIdx + 1) (logN - step) (accum + step) nextEvals t2
                      (layers0.push cl) (roots0.push root) (alphas0.push alpha)
                      layers roots alphas tEnd finalEvals
                      (by rw [Array.size_push]; omega)
                      (by rw [Array.size_push]; omega)
                      (by rw [Array.size_push]; omega)
                      hnextSz hnextCan h
                  have hClAt : layers[layerIdx]? = some cl := by
                    rw [hLPre layerIdx (by omega), ← hL0, Array.getElem?_push_size]
                  have hRtAt : roots[layerIdx]? = some root := by
                    rw [hRPre layerIdx (by omega), ← hR0, Array.getElem?_push_size]
                  have hAlAt : alphas[layerIdx]? = some alpha := by
                    rw [hAPre layerIdx (by omega), ← hA0, Array.getElem?_push_size]
                  have hlenRest : (nextStep :: restTail).length = restTail.length + 1 := rfl
                  refine ⟨by rw [hLSz, hlenRest]; simp; omega,
                    by rw [hRSz, hlenRest]; simp; omega,
                    by rw [hASz, hlenRest]; simp; omega,
                    hFinCan,
                    fun j hj => by
                      rw [hLPre j (by omega)]
                      exact array_getElem?_push_lt' layers0 cl (by omega),
                    fun j hj => by
                      rw [hRPre j (by omega)]
                      exact array_getElem?_push_lt' roots0 root (by omega),
                    fun j hj => by
                      rw [hAPre j (by omega)]
                      exact array_getElem?_push_lt' alphas0 alpha (by omega),
                    ?_, ?_, ?_⟩
                  · unfold deriveChallengesLoop
                    simp only [List.length_cons, hsq, Option.bind_eq_bind, Option.bind_some]
                    rw [hRtAt]
                    simp only [Option.bind_some, habs]
                    exact hDer
                  · exact ⟨alpha, nextEvals, hAlAt, hfold, cl, hClAt, rfl, rfl, rfl, rfl⟩
                  · intro k hk
                    cases k with
                    | zero =>
                      obtain ⟨a0, nxt0, ha0, hfl0, htail0⟩ := hHead
                      refine ⟨cl, root, a0, by simpa using hClAt, by simpa using hRtAt,
                        by simpa using ha0, rfl, by simp [cl], by simp [cl], by simp [cl],
                        by simpa using hclValid, nxt0, by simpa [cl] using hfl0, ?_⟩
                      cases restTail with
                      | nil =>
                        simp at htail0 ⊢
                        exact htail0
                      | cons s2 rt2 =>
                        simp only [List.length_cons] at htail0 ⊢
                        rw [ite_eq_left (by omega)]
                        obtain ⟨clN, hclN, hNlog, _, _, hNev⟩ := htail0
                        exact ⟨clN, by simpa using hclN, hNlog, hNev⟩
                    | succ k' =>
                      obtain ⟨clk, rtk, αk, h1, h2, h3, h4, h5, h6, h7, h8, nxtk, hflk, hnxk⟩ :=
                        hAll k' (by simp only [List.length_cons] at hk ⊢; omega)
                      refine ⟨clk, rtk, αk,
                        by simpa [show layerIdx + 1 + k' = layerIdx + (k' + 1) by omega] using h1,
                        by simpa [show layerIdx + 1 + k' = layerIdx + (k' + 1) by omega] using h2,
                        by simpa [show layerIdx + 1 + k' + 1 = layerIdx + (k' + 1) + 1 by omega] using h3,
                        h4,
                        by rw [h5]; simp only [List.take_succ_cons, List.sum_cons]; omega,
                        by simpa using h6,
                        by rw [h7]; simp only [List.take_succ_cons, List.sum_cons]; omega,
                        by simpa [show layerIdx + 1 + k' + 1 = layerIdx + (k' + 1) + 1 by omega] using h8,
                        nxtk, hflk,
                        by simpa [show layerIdx + 1 + k' + 1 = layerIdx + (k' + 1) + 1 by omega,
                          List.length_cons] using hnxk⟩

private theorem merkleProveNodes_allDigest64 (H : Hash64) :
    ∀ d (ns : Array ByteArray) ii aa pp rr,
      ns.size = 2 ^ d → ii < 2 ^ d →
      merkleRootNodes H d ns = some rr →
      (∀ x, x ∈ ns.toList → x.size = digestSize) →
      allDigest64 aa = true →
      merkleProveNodes H d ns ii aa = some pp →
      allDigest64 pp = true := by
  intro d
  induction d with
  | zero =>
    intro ns ii aa pp rr _ _ _ _ haa hpr
    unfold merkleProveNodes at hpr
    split at hpr
    · simp only [Option.some.injEq] at hpr; subst hpr; exact haa
    · contradiction
  | succ d ihd =>
    intro ns ii aa pp rr hns hii hrr hnsD haa hpr
    unfold merkleRootNodes at hrr
    unfold merkleProveNodes at hpr
    simp only [hns, hii, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hrr hpr
    cases hsb : ns[ii.xor 1]? with
    | none =>
      rw [hsb] at hpr
      simp at hpr
    | some sb =>
      cases hnx : merklePairLayer H ns with
      | none => simp [hnx, Option.bind_eq_bind] at hrr
      | some nx =>
        simp only [hnx, Option.bind_eq_bind, Option.bind_some] at hrr
        rw [hsb] at hpr
        simp only [Option.bind_eq_bind, Option.bind_some, hnx] at hpr
        obtain ⟨hnxSz, hnxGet⟩ := merklePairLayer_spec H ns nx d hns hnx
        have hsbD : sb.size = digestSize := hnsD sb (by simpa using Array.mem_of_getElem? hsb)
        have hnxD : ∀ x, x ∈ nx.toList → x.size = digestSize := by
          intro x hx
          have hx' := Array.mem_toList_iff.mp hx
          rw [Array.mem_iff_getElem] at hx'
          obtain ⟨m, hm, rfl⟩ := hx'
          obtain ⟨_, _, pm, _, _, _, hpmSz, hnxm⟩ := hnxGet m (by omega)
          simp only [Array.getElem?_eq_getElem hm, Option.some.injEq] at hnxm
          rw [hnxm, hpmSz]
        exact ihd nx (ii / 2) (aa.push sb) pp rr hnxSz (by omega) hrr hnxD
          (all_of_push _ _ _ haa (by simp [hsbD])) hpr

private theorem openLayer0Entries_spec (H : Hash64) (logN : Nat)
    (evals : Array Goldilocks) (salts hashed : Array ByteArray)
    (root : ByteArray) (bucket numBuckets : Nat)
    (heSz : evals.size = 2 ^ logN) (heCan : evals.all isCanonicalGoldilocks = true)
    (hsDig : allDigest64 salts = true)
    (hhSz : hashed.size = 2 ^ logN)
    (hroot : merkleRootNodes H logN hashed = some root)
    (hleaf : ∀ i, i < 2 ^ logN →
      ∃ v s pre, evals[i]? = some v ∧ salts[i]? = some s ∧
        leafPreimage0 v s = some pre ∧ hashBytesChecked H pre = hashed[i]?) :
    ∀ rem t vals ss ps op,
      openLayer0Entries H logN evals salts hashed bucket numBuckets rem t vals ss ps = some op →
      op.values.size = vals.size + rem ∧
      op.salts.size = ss.size + rem ∧
      op.paths.size = ps.size + rem ∧
      (∀ j, j < vals.size → op.values[j]? = vals[j]?) ∧
      (∀ j, j < ss.size → op.salts[j]? = ss[j]?) ∧
      (∀ j, j < ps.size → op.paths[j]? = ps[j]?) ∧
      (vals.all isCanonicalGoldilocks = true → op.values.all isCanonicalGoldilocks = true) ∧
      (allDigest64 ss = true → allDigest64 op.salts = true) ∧
      (allPathsWF logN ps = true → allPathsWF logN op.paths = true) ∧
      (∀ k, k < rem → op.values[vals.size + k]? = evals[bucket + (t + k) * numBuckets]?) ∧
      (∀ k, k < rem →
        ∃ v s path pre,
          op.values[vals.size + k]? = some v ∧
          op.salts[ss.size + k]? = some s ∧
          op.paths[ps.size + k]? = some path ∧
          leafPreimage0 v s = some pre ∧
          merkleVerify H root logN (bucket + (t + k) * numBuckets) pre path = true) := by
  intro rem
  induction rem with
  | zero =>
    intro t vals ss ps op h
    simp only [openLayer0Entries, Option.some.injEq] at h
    subst h
    exact ⟨by simp, by simp, by simp, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      id, id, id, fun _ hk => by omega, fun _ hk => by omega⟩
  | succ rem ih =>
    intro t vals ss ps op h
    unfold openLayer0Entries at h
    cases hv : evals[bucket + t * numBuckets]? with
    | none => simp [hv] at h
    | some v =>
      cases hs : salts[bucket + t * numBuckets]? with
      | none => simp [hv, hs] at h
      | some s =>
        cases hpath : merkleProveFromNodes H logN hashed (bucket + t * numBuckets) with
        | none => simp [hv, hs, hpath] at h
        | some path =>
          simp only [hv, hs, hpath, Option.bind_eq_bind, Option.bind_some] at h
          have hidxLt : bucket + t * numBuckets < 2 ^ logN := by
            rw [← heSz]; exact (Array.getElem?_eq_some_iff.mp hv).1
          obtain ⟨v', s', pre, hv', hs', hpre, hhash⟩ := hleaf (bucket + t * numBuckets) hidxLt
          rw [hv] at hv'; rw [hs] at hs'
          simp only [Option.some.injEq] at hv' hs'
          subst hv' hs'
          obtain ⟨_, _, _, hpathSz, _, _⟩ :=
            merkleVerifyNode_merkleProveNodes H logN hashed (bucket + t * numBuckets) #[] path root
              hhSz hidxLt hroot hpath
          have hhAll64 : ∀ x, x ∈ hashed.toList → x.size = digestSize := by
            intro x hx
            have hx' := Array.mem_toList_iff.mp hx
            rw [Array.mem_iff_getElem] at hx'
            obtain ⟨m, hm, rfl⟩ := hx'
            obtain ⟨_, _, prm, _, _, _, hprm⟩ := hleaf m (by omega)
            rw [Array.getElem?_eq_getElem hm] at hprm
            exact hashBytesChecked_size H prm _ hprm
          have hpathWF : (path.size == logN && allDigest64 path) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq]
            exact ⟨by simpa using hpathSz,
              merkleProveNodes_allDigest64 H logN hashed (bucket + t * numBuckets) #[] path root
                hhSz hidxLt hroot hhAll64 (by simp [allDigest64]) hpath⟩
          have hmv := merkleVerify_merkleProveFromNodes H logN (bucket + t * numBuckets)
            hashed root pre path hhSz hidxLt hroot hhash hpath
          have hvCan : isCanonicalGoldilocks v = true := by
            rw [Array.all_eq_true'] at heCan
            exact heCan v (Array.mem_of_getElem? hv)
          have hsD : (s.size == digestSize) = true := by
            unfold allDigest64 at hsDig
            rw [Array.all_eq_true'] at hsDig
            exact hsDig s (Array.mem_of_getElem? hs)
          obtain ⟨hvs, hss, hps, hpreV, hpreS, hpreP, hcanV, hdigS, hwfP, hvalEq, hmvAll⟩ :=
            ih (t + 1) (vals.push v) (ss.push s) (ps.push path) op h
          refine ⟨by rw [hvs, Array.size_push]; omega,
            by rw [hss, Array.size_push]; omega,
            by rw [hps, Array.size_push]; omega,
            fun j hj => by rw [hpreV j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj],
            fun j hj => by rw [hpreS j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj],
            fun j hj => by rw [hpreP j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj],
            fun ha => hcanV (all_of_push _ _ _ ha hvCan),
            fun ha => hdigS (all_of_push _ _ _ ha hsD),
            fun ha => hwfP (all_of_push _ _ _ ha hpathWF), ?_, ?_⟩
          · intro k hk
            cases k with
            | zero =>
              simp only [Nat.add_zero]
              rw [hpreV vals.size (by rw [Array.size_push]; omega), Array.getElem?_push_size, hv]
            | succ k' =>
              have := hvalEq k' (by omega)
              rw [Array.size_push] at this
              simpa [show vals.size + 1 + k' = vals.size + (k' + 1) by omega,
                show t + 1 + k' = t + (k' + 1) by omega] using this
          · intro k hk
            cases k with
            | zero =>
              refine ⟨v, s, path, pre,
                by simp only [Nat.add_zero]; rw [hpreV vals.size (by rw [Array.size_push]; omega), Array.getElem?_push_size],
                by simp only [Nat.add_zero]; rw [hpreS ss.size (by rw [Array.size_push]; omega), Array.getElem?_push_size],
                by simp only [Nat.add_zero]; rw [hpreP ps.size (by rw [Array.size_push]; omega), Array.getElem?_push_size],
                hpre, by simpa using hmv⟩
            | succ k' =>
              obtain ⟨vv, ss', pp, pr, h1, h2, h3, h4, h5⟩ := hmvAll k' (by omega)
              rw [Array.size_push] at h1 h2 h3
              refine ⟨vv, ss', pp, pr,
                by simpa [show vals.size + 1 + k' = vals.size + (k' + 1) by omega] using h1,
                by simpa [show ss.size + 1 + k' = ss.size + (k' + 1) by omega] using h2,
                by simpa [show ps.size + 1 + k' = ps.size + (k' + 1) by omega] using h3,
                h4,
                by simpa [show t + 1 + k' = t + (k' + 1) by omega] using h5⟩

private theorem openFriEntries_spec (H : Hash64) (layerIdx : Nat) (cl : CommittedLayer)
    (bucket numBuckets : Nat) (hcl : CommittedLayerValid H layerIdx cl) :
    ∀ rem t vals ss ps op,
      openFriEntries H cl bucket numBuckets rem t vals ss ps = some op →
      op.values.size = vals.size + rem ∧
      op.salts.size = ss.size + rem ∧
      op.paths.size = ps.size + rem ∧
      (∀ j, j < vals.size → op.values[j]? = vals[j]?) ∧
      (∀ j, j < ss.size → op.salts[j]? = ss[j]?) ∧
      (∀ j, j < ps.size → op.paths[j]? = ps[j]?) ∧
      (vals.all isCanonicalFp5 = true → op.values.all isCanonicalFp5 = true) ∧
      (allDigest64 ss = true → allDigest64 op.salts = true) ∧
      (allPathsWF cl.logN ps = true → allPathsWF cl.logN op.paths = true) ∧
      (∀ k, k < rem → op.values[vals.size + k]? = cl.evals[bucket + (t + k) * numBuckets]?) ∧
      (∀ k, k < rem →
        ∃ v s path pre,
          op.values[vals.size + k]? = some v ∧
          op.salts[ss.size + k]? = some s ∧
          op.paths[ps.size + k]? = some path ∧
          leafPreimageFri layerIdx v s = some pre ∧
          merkleVerify H cl.root cl.logN (bucket + (t + k) * numBuckets) pre path = true) := by
  rcases hcl with ⟨heSz, heCan, hsSz, hsDig, hhSz, _, hroot, hleaf⟩
  intro rem
  induction rem with
  | zero =>
    intro t vals ss ps op h
    simp only [openFriEntries, Option.some.injEq] at h
    subst h
    exact ⟨by simp, by simp, by simp, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      id, id, id, fun _ hk => by omega, fun _ hk => by omega⟩
  | succ rem ih =>
    intro t vals ss ps op h
    unfold openFriEntries at h
    cases hv : cl.evals[bucket + t * numBuckets]? with
    | none => simp [hv] at h
    | some v =>
      cases hs : cl.salts[bucket + t * numBuckets]? with
      | none => simp [hv, hs] at h
      | some s =>
        cases hpath : merkleProveFromNodes H cl.logN cl.hashed (bucket + t * numBuckets) with
        | none => simp [hv, hs, hpath] at h
        | some path =>
          simp only [hv, hs, hpath, Option.bind_eq_bind, Option.bind_some] at h
          have hidxLt : bucket + t * numBuckets < 2 ^ cl.logN := by
            rw [← heSz]; exact (Array.getElem?_eq_some_iff.mp hv).1
          obtain ⟨v', s', pre, hv', hs', _, hpre, hhash⟩ := hleaf (bucket + t * numBuckets) hidxLt
          rw [hv] at hv'; rw [hs] at hs'
          simp only [Option.some.injEq] at hv' hs'
          subst hv' hs'
          obtain ⟨_, _, _, hpathSz, _, _⟩ :=
            merkleVerifyNode_merkleProveNodes H cl.logN cl.hashed (bucket + t * numBuckets) #[] path cl.root
              hhSz hidxLt hroot hpath
          have hhAll64 : ∀ x, x ∈ cl.hashed.toList → x.size = digestSize := by
            intro x hx
            have hx' := Array.mem_toList_iff.mp hx
            rw [Array.mem_iff_getElem] at hx'
            obtain ⟨m, hm, rfl⟩ := hx'
            obtain ⟨_, _, _, _, _, _, _, hprm⟩ := hleaf m (by omega)
            rw [Array.getElem?_eq_getElem hm] at hprm
            exact hashBytesChecked_size H _ _ hprm
          have hpathWF : (path.size == cl.logN && allDigest64 path) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq]
            exact ⟨by simpa using hpathSz,
              merkleProveNodes_allDigest64 H cl.logN cl.hashed (bucket + t * numBuckets) #[] path cl.root
                hhSz hidxLt hroot hhAll64 (by simp [allDigest64]) hpath⟩
          have hmv := merkleVerify_merkleProveFromNodes H cl.logN (bucket + t * numBuckets)
            cl.hashed cl.root pre path hhSz hidxLt hroot hhash hpath
          have hvCan : isCanonicalFp5 v = true := by
            rw [Array.all_eq_true'] at heCan
            exact heCan v (Array.mem_of_getElem? hv)
          have hsD : (s.size == digestSize) = true := by
            unfold allDigest64 at hsDig
            rw [Array.all_eq_true'] at hsDig
            exact hsDig s (Array.mem_of_getElem? hs)
          obtain ⟨hvs, hss, hps, hpreV, hpreS, hpreP, hcanV, hdigS, hwfP, hvalEq, hmvAll⟩ :=
            ih (t + 1) (vals.push v) (ss.push s) (ps.push path) op h
          refine ⟨by rw [hvs, Array.size_push]; omega,
            by rw [hss, Array.size_push]; omega,
            by rw [hps, Array.size_push]; omega,
            fun j hj => by rw [hpreV j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj],
            fun j hj => by rw [hpreS j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj],
            fun j hj => by rw [hpreP j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj],
            fun ha => hcanV (all_of_push _ _ _ ha hvCan),
            fun ha => hdigS (all_of_push _ _ _ ha hsD),
            fun ha => hwfP (all_of_push _ _ _ ha hpathWF), ?_, ?_⟩
          · intro k hk
            cases k with
            | zero =>
              simp only [Nat.add_zero]
              rw [hpreV vals.size (by rw [Array.size_push]; omega), Array.getElem?_push_size, hv]
            | succ k' =>
              have := hvalEq k' (by omega)
              rw [Array.size_push] at this
              simpa [show vals.size + 1 + k' = vals.size + (k' + 1) by omega,
                show t + 1 + k' = t + (k' + 1) by omega] using this
          · intro k hk
            cases k with
            | zero =>
              refine ⟨v, s, path, pre,
                by simp only [Nat.add_zero]; rw [hpreV vals.size (by rw [Array.size_push]; omega), Array.getElem?_push_size],
                by simp only [Nat.add_zero]; rw [hpreS ss.size (by rw [Array.size_push]; omega), Array.getElem?_push_size],
                by simp only [Nat.add_zero]; rw [hpreP ps.size (by rw [Array.size_push]; omega), Array.getElem?_push_size],
                hpre, by simpa using hmv⟩
            | succ k' =>
              obtain ⟨vv, ss', pp, pr, h1, h2, h3, h4, h5⟩ := hmvAll k' (by omega)
              rw [Array.size_push] at h1 h2 h3
              refine ⟨vv, ss', pp, pr,
                by simpa [show vals.size + 1 + k' = vals.size + (k' + 1) by omega] using h1,
                by simpa [show ss.size + 1 + k' = ss.size + (k' + 1) by omega] using h2,
                by simpa [show ps.size + 1 + k' = ps.size + (k' + 1) by omega] using h3,
                h4,
                by simpa [show t + 1 + k' = t + (k' + 1) by omega] using h5⟩

private theorem verifyLayer0Merkle_of_spec (H : Hash64) (root : ByteArray)
    (logN bucket numBuckets : Nat) (op : Layer0Opening) :
    ∀ rem t,
      (∀ k, k < rem →
        ∃ v s path pre,
          op.values[t + k]? = some v ∧
          op.salts[t + k]? = some s ∧
          op.paths[t + k]? = some path ∧
          leafPreimage0 v s = some pre ∧
          merkleVerify H root logN (bucket + (t + k) * numBuckets) pre path = true) →
      verifyLayer0Merkle H root logN bucket numBuckets op rem t = true := by
  intro rem
  induction rem with
  | zero => intro t _; rfl
  | succ rem ih =>
    intro t hall
    obtain ⟨v, s, path, pre, hv, hs, hp, hpre, hmv⟩ := hall 0 (by omega)
    simp only [Nat.add_zero] at hv hs hp hmv
    unfold verifyLayer0Merkle
    rw [hv, hs, hp]; dsimp only; rw [hpre]; dsimp only; rw [hmv]
    simp only [Bool.true_and]
    exact ih (t + 1) (fun k hk => by simpa [show t + 1 + k = t + (k + 1) by omega] using hall (k + 1) (by omega))

private theorem verifyFriMerkle_of_spec (H : Hash64) (layerIdx : Nat) (root : ByteArray)
    (logN bucket numBuckets : Nat) (op : FriLayerOpening) :
    ∀ rem t,
      (∀ k, k < rem →
        ∃ v s path pre,
          op.values[t + k]? = some v ∧
          op.salts[t + k]? = some s ∧
          op.paths[t + k]? = some path ∧
          leafPreimageFri layerIdx v s = some pre ∧
          merkleVerify H root logN (bucket + (t + k) * numBuckets) pre path = true) →
      verifyFriMerkle H layerIdx root logN bucket numBuckets op rem t = true := by
  intro rem
  induction rem with
  | zero => intro t _; rfl
  | succ rem ih =>
    intro t hall
    obtain ⟨v, s, path, pre, hv, hs, hp, hpre, hmv⟩ := hall 0 (by omega)
    simp only [Nat.add_zero] at hv hs hp hmv
    unfold verifyFriMerkle
    rw [hv, hs, hp]; dsimp only; rw [hpre]; dsimp only; rw [hmv]
    simp only [Bool.true_and]
    exact ih (t + 1) (fun k hk => by simpa [show t + 1 + k = t + (k + 1) by omega] using hall (k + 1) (by omega))

private theorem array_eq_of_getElem? {α : Type} (a b : Array α)
    (hsz : a.size = b.size) (hget : ∀ i, i < a.size → a[i]? = b[i]?) : a = b := by
  apply Array.ext hsz
  intro i hi1 hi2
  have := hget i hi1
  simp only [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2, Option.some.injEq] at this
  exact this

private theorem openFriLayersLoop_wf (H : Hash64) (layers : Array CommittedLayer) :
    ∀ rem lIdx prevIdx acc fls (restSteps : List Nat) (logN : Nat),
      lIdx + rem = layers.size →
      restSteps.length = rem →
      (∀ k, k < rem →
        ∃ cl, layers[lIdx + k]? = some cl ∧
          CommittedLayerValid H (lIdx + k + 1) cl ∧
          (cl.step, cl.logN) = (friLayerShapes logN restSteps)[k]?) →
      openFriLayersLoop H layers rem lIdx prevIdx acc = some fls →
      fls.size = acc.size + rem ∧
      (∀ j, j < acc.size → fls[j]? = acc[j]?) ∧
      (checkFriOpeningsWF (friLayerShapes logN restSteps) (fls.toList.drop acc.size) = true) := by
  intro rem
  induction rem with
  | zero =>
    intro lIdx prevIdx acc fls restSteps logN _ hlen _ h
    simp only [openFriLayersLoop, Option.some.injEq] at h
    subst h
    cases restSteps with
    | nil => simp [checkFriOpeningsWF, friLayerShapes, List.drop_of_length_le (by simp : acc.toList.length ≤ acc.size)]
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro lIdx prevIdx acc fls restSteps logN hsum hlen hL h
    cases restSteps with
    | nil => simp at hlen
    | cons s rs =>
      unfold openFriLayersLoop at h
      obtain ⟨cl, hclAt, hclVal, hshape⟩ := hL 0 (by omega)
      simp only [Nat.add_zero, friLayerShapes, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hclAt hshape
      rcases hshape with ⟨hsEq, hlogEq⟩
      rw [hclAt] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases hop : openFriEntries H cl (prevIdx % 2 ^ (cl.logN - cl.step)) (2 ^ (cl.logN - cl.step))
          (2 ^ cl.step) 0 #[] #[] #[] with
      | none => simp [hop] at h
      | some op =>
        simp only [hop, Option.bind_some] at h
        obtain ⟨hvs, hss, hps, _, _, _, hcanV, hdigS, hwfP, _, _⟩ :=
          openFriEntries_spec H (lIdx + 1) cl _ _ (by simpa using hclVal) (2 ^ cl.step) 0 #[] #[] #[] op hop
        have hopWF : friLayerOpeningWF (2 ^ s) logN op = true := by
          rw [← hsEq, ← hlogEq]
          unfold friLayerOpeningWF
          have h1 : op.values.all isCanonicalFp5 = true := hcanV (by simp)
          have h2 : allDigest64 op.salts = true := hdigS (by simp [allDigest64])
          have h3 : allPathsWF cl.logN op.paths = true := hwfP (by simp [allPathsWF])
          rw [h1, h2, h3]
          simp only [hvs, hss, hps, Array.size_empty, Nat.zero_add, beq_self_eq_true, Bool.and_self]
        obtain ⟨hflSz, hflPre, hrestWF⟩ :=
          ih (lIdx + 1) (prevIdx % 2 ^ (cl.logN - cl.step)) (acc.push op) fls rs (logN - s)
            (by omega) (by simp at hlen; omega)
            (fun k hk => by
              obtain ⟨clk, hclk, hvalk, hshk⟩ := hL (k + 1) (by omega)
              refine ⟨clk, by simpa [show lIdx + 1 + k = lIdx + (k + 1) by omega] using hclk,
                by simpa [show lIdx + 1 + k + 1 = lIdx + (k + 1) + 1 by omega] using hvalk, ?_⟩
              simpa [friLayerShapes] using hshk)
            h
        have hflAt : fls[acc.size]? = some op := by
          rw [hflPre acc.size (by rw [Array.size_push]; omega), Array.getElem?_push_size]
        have hdrop : fls.toList.drop acc.size = op :: fls.toList.drop (acc.size + 1) := by
          have hlt : acc.size < fls.toList.length := by simp; rw [hflSz, Array.size_push]; omega
          rw [List.drop_eq_getElem_cons hlt]
          congr 1
          have := hflAt
          have haccLt : acc.size < fls.size := by rw [hflSz, Array.size_push]; omega
          simp only [Array.getElem?_eq_getElem haccLt, Option.some.injEq] at this
          exact this
        refine ⟨by rw [hflSz, Array.size_push]; omega,
          fun j hj => by rw [hflPre j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj], ?_⟩
        rw [hdrop, friLayerShapes, checkFriOpeningsWF]
        simp only [Bool.and_eq_true]
        rw [Array.size_push] at hrestWF
        exact ⟨hopWF, hrestWF⟩

private theorem friLayerShapes_getElem? (logN : Nat) :
    ∀ (steps : List Nat) (k : Nat), k < steps.length →
      (friLayerShapes logN steps)[k]? = some (steps[k]?.getD 0, logN - (steps.take k).sum) := by
  intro steps
  induction steps generalizing logN with
  | nil => intro k hk; simp at hk
  | cons s rest ih =>
    intro k hk
    cases k with
    | zero => simp [friLayerShapes]
    | succ k' =>
      simp only [friLayerShapes, List.getElem?_cons_succ, List.take_succ_cons, List.sum_cons]
      have := ih (logN - s) k' (by simp at hk; omega)
      simpa [Nat.sub_sub] using this

private theorem openFriLayersLoop_mono (H : Hash64) (layers : Array CommittedLayer) :
    ∀ r l p a res,
      openFriLayersLoop H layers r l p a = some res →
      a.size ≤ res.size ∧ (∀ j, j < a.size → res[j]? = a[j]?) := by
  intro r
  induction r with
  | zero =>
    intro l p a res hh
    simp only [openFriLayersLoop, Option.some.injEq] at hh
    subst hh; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | succ r ihr =>
    intro l p a res hh
    unfold openFriLayersLoop at hh
    cases hc : layers[l]? with
    | none => simp [hc] at hh
    | some c =>
      simp only [hc, Option.bind_eq_bind, Option.bind_some] at hh
      cases ho : openFriEntries H c (p % 2 ^ (c.logN - c.step)) (2 ^ (c.logN - c.step))
          (2 ^ c.step) 0 #[] #[] #[] with
      | none => simp [ho] at hh
      | some o =>
        simp only [ho, Option.bind_some] at hh
        obtain ⟨hsz, hpre⟩ := ihr (l + 1) (p % 2 ^ (c.logN - c.step)) (a.push o) res hh
        rw [Array.size_push] at hsz
        exact ⟨by omega, fun j hj => by rw [hpre j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj]⟩

private theorem goldilocks_beq_self (x : Goldilocks) : (x == x) = true := by
  cases x with
  | mk v =>
    change (v == v) = true
    exact beq_self_eq_true v

private theorem fp5_beq_self (x : Fp5) : (x == x) = true := by
  cases x with
  | mk c0 c1 c2 c3 c4 =>
    change IxMP.Field.instBEqFp5.beq ⟨c0, c1, c2, c3, c4⟩ ⟨c0, c1, c2, c3, c4⟩ = true
    unfold IxMP.Field.instBEqFp5.beq
    simp [goldilocks_beq_self]

private theorem verifyFriLayers_sound_open (H : Hash64) (layers : Array CommittedLayer)
    (friRoots : Array ByteArray) (alphas : Array Fp5)
    (finalEvals : Array Fp5) (finalConst : Fp5)
    (hAllEq : allEqualFp5 finalConst finalEvals = true) :
    ∀ (restSteps : List Nat) (oIdx lIdx logN accum prevIdx : Nat) (prevFolded : Fp5)
      (acc ops : Array FriLayerOpening),
      oIdx = acc.size →
      oIdx + restSteps.length = layers.size →
      oIdx + restSteps.length = friRoots.size →
      prevIdx < 2 ^ logN →
      (match restSteps with
        | [] => finalEvals[prevIdx]? = some prevFolded
        | _ =>
          ∃ cl0, layers[oIdx]? = some cl0 ∧
            cl0.logN = logN ∧
            cl0.evals[prevIdx]? = some prevFolded) →
      (∀ k, k < restSteps.length →
        ∃ cl rt alpha,
          layers[oIdx + k]? = some cl ∧
          friRoots[oIdx + k]? = some rt ∧
          alphas[lIdx + k]? = some alpha ∧
          cl.root = rt ∧
          cl.logN = logN - (restSteps.take k).sum ∧
          cl.step = restSteps[k]?.getD 0 ∧
          cl.accum = accum + (restSteps.take k).sum ∧
          CommittedLayerValid H (lIdx + k) cl ∧
          ∃ next,
            friFoldLayer cl.evals cl.logN cl.step cl.accum alpha = some next ∧
            (if k + 1 < restSteps.length then
              ∃ clNext,
                layers[oIdx + k + 1]? = some clNext ∧
                clNext.logN = cl.logN - cl.step ∧
                clNext.evals = next
             else
              finalEvals = next)) →
      openFriLayersLoop H layers restSteps.length oIdx prevIdx acc = some ops →
      verifyFriLayersLoop H friRoots alphas finalConst
        (friLayerShapes logN restSteps) lIdx accum prevIdx prevFolded ops oIdx = true := by
  intro restSteps
  induction restSteps with
  | nil =>
    intro oIdx lIdx logN accum prevIdx prevFolded acc ops hO hL _ _ hPrev _ hOpen
    simp only [List.length_nil, openFriLayersLoop, Option.some.injEq] at hOpen
    subst hOpen
    simp only [friLayerShapes, verifyFriLayersLoop, Bool.and_eq_true, beq_iff_eq]
    refine ⟨hO, ?_⟩
    unfold allEqualFp5 at hAllEq
    rw [Array.all_eq_true'] at hAllEq
    simpa using hAllEq prevFolded (Array.mem_of_getElem? hPrev)
  | cons step rs ih =>
    intro oIdx lIdx logN accum prevIdx prevFolded acc ops hO hL hR hPrevLt hPrev hSpec hOpen
    simp only [List.length_cons, openFriLayersLoop] at hOpen
    obtain ⟨cl, rt, alpha, hclAt, hrtAt, hαAt, hrtEq, hclLog, hclSt, hclAcc, hclVal, next, hfold, hnextEq⟩ :=
      hSpec 0 (by simp)
    simp only [Nat.add_zero, List.take_zero, List.sum_nil, Nat.sub_zero,
      List.getElem?_cons_zero, Option.getD_some] at hclAt hrtAt hαAt hclLog hclSt hclAcc
    rcases hPrev with ⟨cl0, hcl0At, _, hcl0Ev⟩
    rw [hclAt] at hcl0At
    simp only [Option.some.injEq] at hcl0At
    subst hcl0At
    rw [hclAt] at hOpen
    simp only [Option.bind_eq_bind, Option.bind_some] at hOpen
    let nb := 2 ^ (logN - step)
    let bucket := prevIdx % nb
    let slot := prevIdx / nb
    have hnbEq : 2 ^ (cl.logN - cl.step) = nb := by rw [hclLog, hclSt]
    cases hop : openFriEntries H cl bucket nb (2 ^ step) 0 #[] #[] #[] with
    | none =>
      rw [hnbEq, hclSt, hop] at hOpen
      simp at hOpen
    | some op =>
      rw [hnbEq, hclSt, hop] at hOpen
      simp only [Option.bind_some] at hOpen
      obtain ⟨hvs, hss, hps, _, _, _, _, _, _, hvalAt, hmvAll⟩ :=
        openFriEntries_spec H lIdx cl bucket nb hclVal (2 ^ step) 0 #[] #[] #[] op hop
      simp only [Array.size_empty, Nat.zero_add] at hvs hss hps hvalAt hmvAll
      obtain ⟨hstepLe, _, _, _, hfoldSpec⟩ :=
        friFoldLayer_spec cl.evals next cl.logN cl.step cl.accum alpha hfold
      have hnbPos : 0 < nb := Nat.pow_pos (by omega)
      have hbucketLt : bucket < nb := Nat.mod_lt _ hnbPos
      have hpowEq : 2 ^ logN = nb * 2 ^ step := by
        rw [← Nat.pow_add, show logN - step + step = logN by omega]
      have hslotLt : slot < 2 ^ step := by
        exact Nat.div_lt_of_lt_mul (by rwa [← hpowEq])
      have hprevReconstruct : bucket + slot * nb = prevIdx := by
        have hdm := Nat.div_add_mod prevIdx nb
        rw [Nat.mul_comm slot nb]
        change prevIdx % nb + nb * (prevIdx / nb) = prevIdx
        omega
      have hlinked : op.values[slot]? = some prevFolded := by
        have := hvalAt slot hslotLt
        simp only [hprevReconstruct] at this
        rw [this, hcl0Ev]
      obtain ⟨coset, folded, hcosetSz, hcosetGet, hcosetFold, hnextAt⟩ :=
        hfoldSpec bucket (by rw [hclLog, hclSt]; exact hbucketLt)
      have hcosetEq : coset = op.values := by
        apply array_eq_of_getElem? coset op.values (by rw [hcosetSz, hclSt]; exact hvs.symm)
        intro t ht
        have ht' : t < 2 ^ step := by rw [← hclSt, ← hcosetSz]; exact ht
        have hg := hcosetGet t (by rw [hclSt]; exact ht')
        rw [hg, hclLog, hclSt]
        have hv := hvalAt t ht'
        exact hv.symm
      rw [hcosetEq, hclLog, hclSt, hclAcc] at hcosetFold
      have hmvOk : verifyFriMerkle H lIdx rt logN bucket nb op (2 ^ step) 0 = true := by
        apply verifyFriMerkle_of_spec H lIdx rt logN bucket nb op (2 ^ step) 0
        intro k hk
        simpa [hrtEq, hclLog] using hmvAll k hk
      have hopAt : ops[oIdx]? = some op := by
        obtain ⟨_, hpre⟩ := openFriLayersLoop_mono H layers rs.length (oIdx + 1) bucket (acc.push op) ops hOpen
        rw [hpre oIdx (by rw [Array.size_push, hO]; omega), hO, Array.getElem?_push_size]
      unfold friLayerShapes verifyFriLayersLoop
      rw [hrtAt, hαAt, hopAt]
      simp only [hvs, hss, hps,
        beq_self_eq_true, Bool.and_self, ↓reduceIte]
      change (if verifyFriMerkle H lIdx rt logN bucket nb op (2 ^ step) 0 then
          match op.values[slot]? with
          | some linked =>
            if linked == prevFolded then
              match friFoldCoset op.values
                  (Goldilocks.mul (Goldilocks.pow goldilocksGen (2 ^ accum))
                    (Goldilocks.pow (rootOfUnity logN) bucket))
                  (Goldilocks.pow (rootOfUnity logN) nb) alpha step with
              | some f =>
                verifyFriLayersLoop H friRoots alphas finalConst
                  (friLayerShapes (logN - step) rs) (lIdx + 1) (accum + step) bucket f ops (oIdx + 1)
              | none => false
            else false
          | none => false
        else false) = true
      rw [hmvOk, hlinked]; dsimp only; rw [fp5_beq_self]; simp only [↓reduceIte]
      have hcf : friFoldCoset op.values ((goldilocksGen.pow (2 ^ accum)).mul ((rootOfUnity logN).pow bucket)) ((rootOfUnity logN).pow nb) alpha step = some folded := hcosetFold
      rw [hcf]; dsimp only
      have hSpecTail : ∀ k, k < rs.length →
          ∃ clk rtk αk,
            layers[oIdx + 1 + k]? = some clk ∧
            friRoots[oIdx + 1 + k]? = some rtk ∧
            alphas[lIdx + 1 + k]? = some αk ∧
            clk.root = rtk ∧
            clk.logN = logN - step - (rs.take k).sum ∧
            clk.step = rs[k]?.getD 0 ∧
            clk.accum = accum + step + (rs.take k).sum ∧
            CommittedLayerValid H (lIdx + 1 + k) clk ∧
            ∃ nxtk,
              friFoldLayer clk.evals clk.logN clk.step clk.accum αk = some nxtk ∧
              (if k + 1 < rs.length then
                ∃ clNext,
                  layers[oIdx + 1 + k + 1]? = some clNext ∧
                  clNext.logN = clk.logN - clk.step ∧
                  clNext.evals = nxtk
               else
                finalEvals = nxtk) := by
        intro k hk
        obtain ⟨clk, rtk, αk, h1, h2, h3, h4, h5, h6, h7, h8, nxtk, hflk, hnxk⟩ :=
          hSpec (k + 1) (by simp only [List.length_cons]; omega)
        exact ⟨clk, rtk, αk,
          by simpa [show oIdx + 1 + k = oIdx + (k + 1) by omega] using h1,
          by simpa [show oIdx + 1 + k = oIdx + (k + 1) by omega] using h2,
          by simpa [show lIdx + 1 + k = lIdx + (k + 1) by omega] using h3,
          h4,
          by rw [h5]; simp only [List.take_succ_cons, List.sum_cons]; omega,
          by simpa using h6,
          by rw [h7]; simp only [List.take_succ_cons, List.sum_cons]; omega,
          by simpa [show lIdx + 1 + k = lIdx + (k + 1) by omega] using h8,
          nxtk, hflk,
          by simpa [show oIdx + 1 + k + 1 = oIdx + (k + 1) + 1 by omega, List.length_cons] using hnxk⟩
      cases rs with
      | nil =>
        simp only [List.length_cons, List.length_nil, show ¬(0 + 1 < 1) by omega, ↓reduceIte] at hnextEq
        have hnp : finalEvals[bucket]? = some folded := by rw [hnextEq]; simpa [hclLog, hclSt] using hnextAt
        exact ih (oIdx + 1) (lIdx + 1) (logN - step) (accum + step) bucket folded (acc.push op) ops
          (by rw [Array.size_push, hO])
          (by simp only [List.length_cons, List.length_nil] at hL ⊢; omega)
          (by simp only [List.length_cons, List.length_nil] at hR ⊢; omega)
          hbucketLt hnp hSpecTail hOpen
      | cons s2 rt2 =>
        simp only [List.length_cons, show 0 + 1 < rt2.length + 1 + 1 by omega, ↓reduceIte] at hnextEq
        obtain ⟨clN, hclN, hNlog, hNev⟩ := hnextEq
        have hnp : ∃ cl0, layers[oIdx + 1]? = some cl0 ∧ cl0.logN = logN - step ∧ cl0.evals[bucket]? = some folded :=
          ⟨clN, hclN, by rw [hNlog, hclLog, hclSt], by rw [hNev]; simpa [hclLog, hclSt] using hnextAt⟩
        exact ih (oIdx + 1) (lIdx + 1) (logN - step) (accum + step) bucket folded (acc.push op) ops
          (by rw [Array.size_push, hO])
          (by simp only [List.length_cons] at hL ⊢; omega)
          (by simp only [List.length_cons] at hR ⊢; omega)
          hbucketLt hnp hSpecTail hOpen

private theorem goldilocks_pow_one_gen : Goldilocks.pow goldilocksGen (2 ^ 0) = goldilocksGen := by
  have h1 : Goldilocks.pow goldilocksGen 1 = Goldilocks.mul Goldilocks.one goldilocksGen := by
    unfold Goldilocks.pow
    rw [Goldilocks.powLoop]
    simp [Goldilocks.powLoop]
  change Goldilocks.pow goldilocksGen 1 = goldilocksGen
  rw [h1, Goldilocks.one_mul]
  exact Goldilocks.eq_of_toNat_eq (Goldilocks.canonical_canonicalize _)
    (by change 7 < Goldilocks.modulus; decide) (Goldilocks.toNat_canonicalize _)

private theorem buildQueriesLoop_spec (H : Hash64) (p : V7ZkParams)
    (evals0 : Array Goldilocks) (salts0 hashed0 : Array ByteArray)
    (traceRoot : ByteArray) (layers : Array CommittedLayer)
    (friRoots : Array ByteArray) (alphas : Array Fp5)
    (finalEvals : Array Fp5) (finalConst : Fp5)
    (qIdxs : Array Nat)
    (he0Sz : evals0.size = 2 ^ p.logDomain)
    (he0Can : evals0.all isCanonicalGoldilocks = true)
    (hs0Dig : allDigest64 salts0 = true)
    (hh0Sz : hashed0.size = 2 ^ p.logDomain)
    (hRoot0 : merkleRootNodes H p.logDomain hashed0 = some traceRoot)
    (hLeaf0 : ∀ i, i < 2 ^ p.logDomain →
      ∃ v s pre, evals0[i]? = some v ∧ salts0[i]? = some s ∧
        leafPreimage0 v s = some pre ∧ hashBytesChecked H pre = hashed0[i]?)
    (hAllEq : allEqualFp5 finalConst finalEvals = true)
    (hLayersSz : layers.size = (friFoldSteps p.logDegree p.logFoldArity).length - 1)
    (hRootsSz : friRoots.size = (friFoldSteps p.logDegree p.logFoldArity).length - 1)
    (hQBound : ∀ q, q < qIdxs.size → ∀ qi, qIdxs[q]? = some qi → qi < numBuckets0 p)
    (hHead : match friFoldSteps p.logDegree p.logFoldArity with
      | [] => finalEvals = evals0.map Fp5.ofBase
      | s0 :: rest =>
        ∃ alpha0 next0,
          alphas[0]? = some alpha0 ∧
          friFoldLayer (evals0.map Fp5.ofBase) p.logDomain s0 0 alpha0 = some next0 ∧
          (match rest with
            | [] => finalEvals = next0
            | s1 :: _ =>
              ∃ cl0, layers[0]? = some cl0 ∧ cl0.logN = p.logDomain - s0 ∧
                cl0.step = s1 ∧ cl0.accum = s0 ∧ cl0.evals = next0))
    (hLayerSpec : ∀ k, k < (friFoldSteps p.logDegree p.logFoldArity).length - 1 →
      ∃ cl rt alpha,
        layers[k]? = some cl ∧
        friRoots[k]? = some rt ∧
        alphas[k + 1]? = some alpha ∧
        cl.root = rt ∧
        cl.logN = p.logDomain - layer0Step p - ((friRestSteps p).take k).sum ∧
        cl.step = (friRestSteps p)[k]?.getD 0 ∧
        cl.accum = layer0Step p + ((friRestSteps p).take k).sum ∧
        CommittedLayerValid H (k + 1) cl ∧
        ∃ next,
          friFoldLayer cl.evals cl.logN cl.step cl.accum alpha = some next ∧
          (if k + 1 < (friRestSteps p).length then
            ∃ clNext, layers[k + 1]? = some clNext ∧
              clNext.logN = cl.logN - cl.step ∧ clNext.evals = next
           else
            finalEvals = next)) :
    ∀ rem q acc out,
      acc.size = q →
      q + rem = qIdxs.size →
      buildQueriesLoop H p evals0 salts0 hashed0 layers qIdxs rem q acc = some out →
      out.size = acc.size + rem ∧
      (∀ j, j < acc.size → out[j]? = acc[j]?) ∧
      (acc.all (queryOpeningWF p) = true → out.all (queryOpeningWF p) = true) ∧
      verifyQueriesLoop H p traceRoot friRoots alphas finalConst qIdxs out rem q = true := by
  intro rem
  induction rem with
  | zero =>
    intro q acc out _ _ h
    simp only [buildQueriesLoop, Option.some.injEq] at h
    subst h
    exact ⟨by omega, fun _ _ => rfl, id, rfl⟩
  | succ rem ih =>
    intro q acc out haccSz hsum h
    unfold buildQueriesLoop at h
    cases hqi : qIdxs[q]? with
    | none => simp [hqi] at h
    | some idx0 =>
      simp only [hqi, Option.bind_eq_bind, Option.bind_some] at h
      let s0 := layer0Step p
      let nb0 := 2 ^ (p.logDomain - s0)
      cases hl0 : openLayer0Entries H p.logDomain evals0 salts0 hashed0 idx0 nb0 (2 ^ s0) 0 #[] #[] #[] with
      | none =>
        have hl0' : openLayer0Entries H p.logDomain evals0 salts0 hashed0 idx0 (2 ^ (p.logDomain - layer0Step p)) (2 ^ layer0Step p) 0 #[] #[] #[] = none := hl0
        rw [hl0'] at h; contradiction
      | some l0 =>
        have hl0' : openLayer0Entries H p.logDomain evals0 salts0 hashed0 idx0 (2 ^ (p.logDomain - layer0Step p)) (2 ^ layer0Step p) 0 #[] #[] #[] = some l0 := hl0
        rw [hl0'] at h; simp only [Option.bind_some] at h
        cases hfls : openFriLayersLoop H layers layers.size 0 idx0 #[] with
        | none => simp [hfls] at h
        | some fls =>
          simp only [hfls, Option.bind_some] at h
          have hqLt : idx0 < numBuckets0 p := hQBound q (by omega) idx0 hqi
          obtain ⟨hl0VS, hl0SS, hl0PS, _, _, _, hl0CanV, hl0DigS, hl0WfP, hl0ValAt, hl0MvAll⟩ :=
            openLayer0Entries_spec H p.logDomain evals0 salts0 hashed0 traceRoot idx0 nb0
              he0Sz he0Can hs0Dig hh0Sz hRoot0 hLeaf0 (2 ^ s0) 0 #[] #[] #[] l0 hl0
          have hl0WF : layer0OpeningWF (2 ^ s0) p.logDomain l0 = true := by
            unfold layer0OpeningWF
            have h1 : l0.values.all isCanonicalGoldilocks = true := hl0CanV (by simp)
            have h2 : allDigest64 l0.salts = true := hl0DigS (by simp [allDigest64])
            have h3 : allPathsWF p.logDomain l0.paths = true := hl0WfP (by simp [allPathsWF])
            rw [h1, h2, h3]
            simp only [hl0VS, hl0SS, hl0PS, Array.size_empty, Nat.zero_add, beq_self_eq_true, Bool.and_self]
          have hflsWF : checkFriOpeningsWF (friRestShapes p) fls.toList = true := by
            have hrestLen : (friRestSteps p).length = layers.size := by
              unfold friRestSteps
              rw [hLayersSz]
              cases friFoldSteps p.logDegree p.logFoldArity <;> simp
            obtain ⟨_, _, hwf⟩ :=
              openFriLayersLoop_wf H layers layers.size 0 idx0 #[] fls (friRestSteps p)
                (p.logDomain - s0) (by omega) hrestLen
                (fun k hk => by
                  obtain ⟨cl, _, _, hclAt, _, _, _, hclLog, hclSt, _, hclVal, _, _, _⟩ :=
                    hLayerSpec k (by omega)
                  have hshk := friLayerShapes_getElem? (p.logDomain - s0) (friRestSteps p) k (by omega)
                  refine ⟨cl, by simpa using hclAt, by simpa using hclVal, ?_⟩
                  rw [hshk, hclSt, hclLog])
                hfls
            simpa [friRestShapes] using hwf
          have hqWF : queryOpeningWF p { layer0 := l0, friLayers := fls } = true := by
            unfold queryOpeningWF; dsimp only
            change layer0OpeningWF (2 ^ s0) p.logDomain l0 && checkFriOpeningsWF (friRestShapes p) fls.toList = true
            rw [hl0WF, hflsWF]; rfl
          have honeOk : verifyOneQuery H p traceRoot friRoots alphas finalConst idx0
              { layer0 := l0, friLayers := fls } = true := by
            unfold verifyOneQuery
            cases hsteps : friFoldSteps p.logDegree p.logFoldArity with
            | nil =>
              rw [hsteps] at hHead hLayersSz
              have hls0 : layers.size = 0 := by rw [hLayersSz]; rfl
              have hfls0 : fls.size = 0 := by
                rw [hls0] at hfls
                simp only [openFriLayersLoop, Option.some.injEq] at hfls
                subst hfls; rfl
              have hs00 : s0 = 0 := by simp [s0, layer0Step, hsteps]
              have hld : p.logDegree = 0 := by
                cases hd : p.logDegree with
                | zero => rfl
                | succ k => simp [friFoldSteps, hd] at hsteps
              have hnbEq : 2 ^ p.logBlowup = nb0 := by
                simp [nb0, hs00, V7ZkParams.logDomain, hld]
              have hmv0 : verifyLayer0Merkle H traceRoot p.logDomain idx0 (2 ^ p.logBlowup) l0 1 0 = true := by
                rw [hnbEq]
                apply verifyLayer0Merkle_of_spec H traceRoot p.logDomain idx0 nb0 l0 1 0
                intro k hk
                simpa [hs00] using hl0MvAll k (by simpa [hs00] using hk)
              have hval0 : l0.values[0]? = evals0[idx0]? := by
                have := hl0ValAt 0 (by simp [hs00])
                simpa [hs00] using this
              have hidxLt0 : idx0 < evals0.size := by
                have hld : p.logDegree = 0 := by
                  cases hd : p.logDegree with
                  | zero => rfl
                  | succ k => simp [friFoldSteps, hd] at hsteps
                rw [he0Sz, V7ZkParams.logDomain, hld, Nat.zero_add]
                simpa [numBuckets0, hld, friFoldSteps] using hqLt
              have hfcEq : (match l0.values[0]? with | some v => Fp5.ofBase v == finalConst | none => false) = true := by
                rw [hval0, Array.getElem?_eq_getElem hidxLt0]
                have hfAt : finalEvals[idx0]? = some (Fp5.ofBase evals0[idx0]) := by
                  rw [hHead, Array.getElem?_map, Array.getElem?_eq_getElem hidxLt0]
                  rfl
                unfold allEqualFp5 at hAllEq
                rw [Array.all_eq_true'] at hAllEq
                exact hAllEq _ (Array.mem_of_getElem? hfAt)
              simp only [show l0.values.size = 1 by simpa [hs00] using hl0VS,
                show l0.salts.size = 1 by simpa [hs00] using hl0SS,
                show l0.paths.size = 1 by simpa [hs00] using hl0PS,
                hfls0, beq_self_eq_true, Bool.true_and, hmv0]
              exact hfcEq
            | cons step0 restSteps =>
              rw [hsteps] at hHead hLayersSz hRootsSz
              obtain ⟨alpha0, next0, hα0, hfold0, htail0⟩ := hHead
              have hs0Eq : s0 = step0 := by simp [s0, layer0Step, hsteps]
              have hnb0Lt : idx0 < nb0 := by
                simpa [nb0, hs0Eq, numBuckets0, hsteps] using hqLt
              obtain ⟨_, _, _, _, hfold0Spec⟩ :=
                friFoldLayer_spec (evals0.map Fp5.ofBase) next0 p.logDomain step0 0 alpha0 hfold0
              obtain ⟨coset0, folded0, hcoset0Sz, hcoset0Get, hcoset0Fold, hnext0At⟩ :=
                hfold0Spec idx0 (by simpa [nb0, hs0Eq] using hnb0Lt)
              have hcoset0Eq : coset0 = l0.values.map Fp5.ofBase := by
                apply array_eq_of_getElem? coset0 (l0.values.map Fp5.ofBase)
                  (by rw [hcoset0Sz, Array.size_map, hl0VS, Array.size_empty, Nat.zero_add, hs0Eq])
                intro t ht
                have ht' : t < 2 ^ step0 := by rwa [← hcoset0Sz]
                rw [hcoset0Get t ht', Array.getElem?_map, Array.getElem?_map]
                have := hl0ValAt t (by rw [hs0Eq]; exact ht')
                simp only [Nat.zero_add, Array.size_empty, nb0, hs0Eq] at this
                rw [this]
              rw [hcoset0Eq] at hcoset0Fold
              have hmv0 : verifyLayer0Merkle H traceRoot p.logDomain idx0 (2 ^ (p.logDomain - step0)) l0
                  (2 ^ step0) 0 = true := by
                apply verifyLayer0Merkle_of_spec H traceRoot p.logDomain idx0 (2 ^ (p.logDomain - step0)) l0
                  (2 ^ step0) 0
                intro k hk
                simpa [nb0, hs0Eq] using hl0MvAll k (by rwa [hs0Eq])
              simp only [show l0.values.size = 2 ^ step0 by simpa [hs0Eq] using hl0VS,
                show l0.salts.size = 2 ^ step0 by simpa [hs0Eq] using hl0SS,
                show l0.paths.size = 2 ^ step0 by simpa [hs0Eq] using hl0PS,
                beq_self_eq_true, Bool.and_self, ↓reduceIte, hmv0, hα0]
              have hfold0' : friFoldCoset (l0.values.map Fp5.ofBase)
                  (Goldilocks.mul goldilocksGen (Goldilocks.pow (rootOfUnity p.logDomain) idx0))
                  (Goldilocks.pow (rootOfUnity p.logDomain) (2 ^ (p.logDomain - step0)))
                  alpha0 step0 = some folded0 := by
                rw [goldilocks_pow_one_gen] at hcoset0Fold
                exact hcoset0Fold
              rw [hfold0']
              have hRestLen : restSteps.length = layers.size := by
                simp only [List.length_cons] at hLayersSz; omega
              have hRestRoots : restSteps.length = friRoots.size := by
                simp only [List.length_cons] at hRootsSz; omega
              have hRestSpec : ∀ k, k < restSteps.length →
                  ∃ cl rt α,
                    layers[0 + k]? = some cl ∧
                    friRoots[0 + k]? = some rt ∧
                    alphas[1 + k]? = some α ∧
                    cl.root = rt ∧
                    cl.logN = p.logDomain - step0 - (restSteps.take k).sum ∧
                    cl.step = restSteps[k]?.getD 0 ∧
                    cl.accum = step0 + (restSteps.take k).sum ∧
                    CommittedLayerValid H (1 + k) cl ∧
                    ∃ nxt,
                      friFoldLayer cl.evals cl.logN cl.step cl.accum α = some nxt ∧
                      (if k + 1 < restSteps.length then
                        ∃ clNext, layers[0 + k + 1]? = some clNext ∧
                          clNext.logN = cl.logN - cl.step ∧ clNext.evals = nxt
                       else
                        finalEvals = nxt) := by
                intro k hk
                have hk' : k < (friFoldSteps p.logDegree p.logFoldArity).length - 1 := by
                  rw [hsteps]; simp; omega
                obtain ⟨cl, rt, α, h1, h2, h3, h4, h5, h6, h7, h8, nxt, hfl, hnx⟩ := hLayerSpec k hk'
                have hfrEq : friRestSteps p = restSteps := by simp [friRestSteps, hsteps]
                have hl0Eq : layer0Step p = step0 := by simp [layer0Step, hsteps]
                rw [hl0Eq] at h5 h7
                rw [hfrEq] at h5 h6 h7 hnx
                exact ⟨cl, rt, α, by simpa using h1, by simpa using h2,
                  by simpa [Nat.add_comm] using h3, h4, h5, h6, h7,
                  by simpa [Nat.add_comm] using h8, nxt, hfl, by simpa using hnx⟩
              cases restSteps with
              | nil =>
                have hnp : finalEvals[idx0]? = some folded0 := by rw [htail0]; exact hnext0At
                exact verifyFriLayers_sound_open H layers friRoots alphas finalEvals finalConst hAllEq
                  [] 0 1 (p.logDomain - step0) step0 idx0 folded0 #[] fls
                  rfl (by omega) (by omega) (by simpa [nb0, hs0Eq] using hnb0Lt) hnp hRestSpec
                  (by rw [← hRestLen] at hfls; exact hfls)
              | cons s1 rt1 =>
                obtain ⟨cl0, hcl0, hcl0Log, _, _, hcl0Ev⟩ := htail0
                have hnp : ∃ cl1, layers[0]? = some cl1 ∧ cl1.logN = p.logDomain - step0 ∧
                    cl1.evals[idx0]? = some folded0 :=
                  ⟨cl0, hcl0, hcl0Log, by rw [hcl0Ev]; exact hnext0At⟩
                exact verifyFriLayers_sound_open H layers friRoots alphas finalEvals finalConst hAllEq
                  (s1 :: rt1) 0 1 (p.logDomain - step0) step0 idx0 folded0 #[] fls
                  rfl (by omega) (by omega) (by simpa [nb0, hs0Eq] using hnb0Lt) hnp hRestSpec
                  (by rw [← hRestLen] at hfls; exact hfls)
          obtain ⟨houtSz, houtPre, houtAll, houtVer⟩ :=
            ih (q + 1) (acc.push { layer0 := l0, friLayers := fls }) out
              (by rw [Array.size_push, haccSz]) (by omega) h
          have hqOutAt : out[q]? = some { layer0 := l0, friLayers := fls } := by
            rw [houtPre q (by rw [Array.size_push, haccSz]; omega), ← haccSz, Array.getElem?_push_size]
          refine ⟨by rw [houtSz, Array.size_push]; omega,
            fun j hj => by rw [houtPre j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj],
            fun ha => houtAll (all_of_push _ _ _ ha hqWF),
            by unfold verifyQueriesLoop; rw [hqi, hqOutAt]; dsimp only; rw [honeOk]; simpa using houtVer⟩

private theorem squeezeQueryIndices_spec (H : Hash64) (numBuckets : Nat) :
    ∀ rem t qIdx acc out,
      squeezeQueryIndices H t numBuckets rem qIdx acc = some out →
      out.size = acc.size + rem ∧
      (∀ j, j < acc.size → out[j]? = acc[j]?) ∧
      (∀ k, k < rem → ∀ qi, out[acc.size + k]? = some qi → qi < numBuckets) := by
  intro rem
  induction rem with
  | zero =>
    intro t qIdx acc out h
    simp only [squeezeQueryIndices, Option.some.injEq] at h
    subst h
    exact ⟨by omega, fun _ _ => rfl, fun _ hk => by omega⟩
  | succ rem ih =>
    intro t qIdx acc out h
    unfold squeezeQueryIndices at h
    split at h
    · contradiction
    · next hne =>
      have hpos : 0 < numBuckets := by simp only [Bool.not_eq_true, beq_eq_false_iff_ne] at hne; omega
      cases hsq : t.squeezeDigest H (labelQuery ++ encU32LE qIdx) with
      | none => simp [hsq, Option.bind_eq_bind] at h
      | some res =>
        rcases res with ⟨d, t'⟩
        simp only [hsq, Option.bind_eq_bind, Option.bind_some] at h
        cases hr : readU64LE? d 0 with
        | none => simp [hr] at h
        | some vr =>
          rcases vr with ⟨raw, _⟩
          simp only [hr, Option.bind_some] at h
          obtain ⟨hsz, hpre, hpost⟩ := ih t' (qIdx + 1) (acc.push (raw.toNat % numBuckets)) out h
          refine ⟨by rw [hsz, Array.size_push]; omega,
            fun j hj => by rw [hpre j (by rw [Array.size_push]; omega), array_getElem?_push_lt' _ _ hj],
            fun k hk qi hqi => ?_⟩
          cases k with
          | zero =>
            rw [Nat.add_zero, hpre acc.size (by rw [Array.size_push]; omega), Array.getElem?_push_size] at hqi
            simp only [Option.some.injEq] at hqi
            subst hqi
            exact Nat.mod_lt _ hpos
          | succ k' =>
            rw [Array.size_push] at hpost
            exact hpost k' (by omega) qi (by simpa [show acc.size + 1 + k' = acc.size + (k' + 1) by omega] using hqi)

/-- Honest prover completeness on the decoded proof structure. -/
theorem v7ZkVerifyProof_v7ZkProve (H : Hash64) (params : V7ZkParams)
    (trace : Array Goldilocks) (salts : Array ByteArray) (pubInput : ByteArray)
    (proof : V7ZkProof)
    (h : v7ZkProve H params trace salts pubInput = some proof) :
    proof.wellFormed = true ∧ v7ZkVerifyProof H pubInput proof = true := by
  unfold v7ZkProve at h
  split at h
  · next hcond =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hpCert, hpNqLt⟩, htrSz⟩, hsaltsSz⟩, hsaltsDig⟩
    cases hlde : cosetLde trace params.logDegree params.logBlowup with
    | none => simp [hlde] at h
    | some evals0 =>
      simp only [hlde, Option.bind_eq_bind, Option.bind_some] at h
      cases hbl0 : buildLeaves0Loop evals0 salts evals0.size 0 #[] with
      | none => simp [hbl0] at h
      | some leaves0 =>
        simp only [hbl0, Option.bind_some] at h
        cases hhl0 : hashLeaves H leaves0 with
        | none => simp [hhl0] at h
        | some hashed0 =>
          simp only [hhl0, Option.bind_some] at h
          cases hmrt0 : merkleRootNodes H params.logDomain hashed0 with
          | none => simp [hmrt0] at h
          | some traceRoot =>
            simp only [hmrt0, Option.bind_some] at h
            cases hti : initChallengeTranscript H params pubInput traceRoot with
            | none => simp [hti] at h
            | some tInit =>
              simp only [hti, Option.bind_some] at h
              cases hpf : proveFriLoop H salts (friFoldSteps params.logDegree params.logFoldArity)
                  0 params.logDomain 0 (evals0.map Fp5.ofBase) tInit #[] #[] #[] with
              | none => simp [hpf] at h
              | some fres =>
                rcases fres with ⟨layers, friRoots, alphas, tAfterFri, finalEvals⟩
                simp only [hpf, Option.bind_some] at h
                cases hfc : finalEvals[0]? with
                | none => simp [hfc] at h
                | some finalConst =>
                  simp only [hfc, Option.bind_some] at h
                  split at h
                  · next hAllEq =>
                    cases htf : tAfterFri.absorb H labelFinal (encFp5 finalConst) with
                    | none => simp [htf] at h
                    | some tFinal =>
                      simp only [htf, Option.bind_some] at h
                      cases hqi : squeezeQueryIndices H tFinal (numBuckets0 params) params.numQueries 0 #[] with
                      | none => simp [hqi] at h
                      | some qIdxs =>
                        simp only [hqi, Option.bind_some] at h
                        cases hbq : buildQueriesLoop H params evals0 salts hashed0 layers qIdxs qIdxs.size 0 #[] with
                        | none => simp [hbq] at h
                        | some queries =>
                          simp only [hbq, Option.bind_some, Option.some.injEq] at h
                          subst h
                          obtain ⟨he0Sz, he0Can⟩ := cosetLde_spec trace evals0 params.logDegree params.logBlowup hlde
                          have he0ExtCan : (evals0.map Fp5.ofBase).all isCanonicalFp5 = true := by
                            rw [Array.all_eq_true']
                            intro y hy
                            rw [Array.mem_map] at hy
                            obtain ⟨x, _, rfl⟩ := hy
                            exact canonical_isCanonicalFp5 _ (Fp5.canonical_ofBase x)
                          obtain ⟨hl0Sz, _, hl0Get⟩ :=
                            buildLeaves0Loop_spec evals0 salts evals0.size 0 #[] leaves0 hbl0
                          obtain ⟨hh0Sz, hh0Get⟩ := hashLeaves_spec H leaves0 hashed0 hhl0
                          have hrt0Sz := merkleRootNodes_size H params.logDomain hashed0 traceRoot hmrt0
                          have hLeaf0 : ∀ i, i < 2 ^ params.logDomain →
                              ∃ v s pre, evals0[i]? = some v ∧ salts[i]? = some s ∧
                                leafPreimage0 v s = some pre ∧ hashBytesChecked H pre = hashed0[i]? := by
                            intro i hi
                            obtain ⟨v, s, pre, hv, hs, hp, hl⟩ := hl0Get i (by rw [he0Sz]; exact hi)
                            obtain ⟨lf, dg, hlf, hdg, _, hhd⟩ := hh0Get i (by rw [hl0Sz, Array.size_empty, Nat.zero_add, he0Sz]; exact hi)
                            simp only [Nat.zero_add, Array.size_empty] at hv hs hl
                            rw [hl] at hlf
                            simp only [Option.some.injEq] at hlf
                            subst hlf
                            exact ⟨v, s, pre, hv, hs, hp, by rw [hdg, hhd]⟩
                          obtain ⟨hLSz, hRSz, hASz, hFinCan, _, _, _, hDer, hHead, hAll⟩ :=
                            proveFriLoop_spec H salts (friFoldSteps params.logDegree params.logFoldArity)
                              0 params.logDomain 0 (evals0.map Fp5.ofBase) tInit #[] #[] #[] layers friRoots alphas
                              tAfterFri finalEvals rfl rfl rfl (by simpa [V7ZkParams.logDomain] using he0Sz)
                              he0ExtCan hpf
                          obtain ⟨hqiSz, _, hqiBd⟩ :=
                            squeezeQueryIndices_spec H (numBuckets0 params) params.numQueries tFinal 0 #[] qIdxs hqi
                          have hLayersSpec : ∀ k, k < (friFoldSteps params.logDegree params.logFoldArity).length - 1 →
                              ∃ cl rt alpha,
                                layers[k]? = some cl ∧
                                friRoots[k]? = some rt ∧
                                alphas[k + 1]? = some alpha ∧
                                cl.root = rt ∧
                                cl.logN = params.logDomain - layer0Step params - ((friRestSteps params).take k).sum ∧
                                cl.step = (friRestSteps params)[k]?.getD 0 ∧
                                cl.accum = layer0Step params + ((friRestSteps params).take k).sum ∧
                                CommittedLayerValid H (k + 1) cl ∧
                                ∃ next,
                                  friFoldLayer cl.evals cl.logN cl.step cl.accum alpha = some next ∧
                                  (if k + 1 < (friRestSteps params).length then
                                    ∃ clNext, layers[k + 1]? = some clNext ∧
                                      clNext.logN = cl.logN - cl.step ∧ clNext.evals = next
                                   else
                                    finalEvals = next) := by
                            intro k hk
                            obtain ⟨cl, rt, α, hclAt, hrtAt, hαAt, hrtEq, hclLog, hclSt, hclAcc, hclVal,
                              nxt, hfl, hnx⟩ := hAll k hk
                            simp only [Nat.zero_add] at hclAt hrtAt hαAt hclLog hclAcc hclVal hnx
                            have hTakeEq : ((friFoldSteps params.logDegree params.logFoldArity).take (k + 1)).sum =
                                layer0Step params + ((friRestSteps params).take k).sum := by
                              unfold layer0Step friRestSteps
                              cases hst : friFoldSteps params.logDegree params.logFoldArity with
                              | nil => simp [hst] at hk
                              | cons s0 rs => simp [List.take_succ_cons, List.sum_cons]
                            have hStepEq : (friFoldSteps params.logDegree params.logFoldArity)[k + 1]? =
                                (friRestSteps params)[k]? := by
                              unfold friRestSteps
                              cases hst : friFoldSteps params.logDegree params.logFoldArity with
                              | nil => simp [hst] at hk
                              | cons s0 rs => simp
                            have hLenEq : (friFoldSteps params.logDegree params.logFoldArity).length - 1 =
                                (friRestSteps params).length := by
                              unfold friRestSteps
                              cases friFoldSteps params.logDegree params.logFoldArity <;> simp
                            refine ⟨cl, rt, α, hclAt, hrtAt, hαAt, hrtEq,
                              by rw [hclLog, hTakeEq]; omega,
                              by rw [hclSt, hStepEq],
                              by rw [hclAcc, hTakeEq],
                              hclVal, nxt, hfl, by rw [← hLenEq]; exact hnx⟩
                          obtain ⟨hqSz, _, hqWF, hqVer⟩ :=
                            buildQueriesLoop_spec H params evals0 salts hashed0 traceRoot layers friRoots alphas
                              finalEvals finalConst qIdxs
                              (by simpa [V7ZkParams.logDomain] using he0Sz) he0Can hsaltsDig
                              (by rw [hh0Sz, hl0Sz, Array.size_empty, Nat.zero_add]; simpa [V7ZkParams.logDomain] using he0Sz)
                              hmrt0 hLeaf0 hAllEq (by omega) (by omega)
                              (fun q hq qi hqi' => by simp only [Array.size_empty, Nat.zero_add] at hqiSz; exact hqiBd q (by omega) qi (by simpa using hqi'))
                              (by simpa only [Nat.zero_add] using hHead) hLayersSpec qIdxs.size 0 #[] queries rfl (by omega) hbq
                          have hfcCan : isCanonicalFp5 finalConst = true := by
                            rw [Array.all_eq_true'] at hFinCan
                            exact hFinCan finalConst (Array.mem_of_getElem? hfc)
                          have hRootsDig : allDigest64 friRoots = true := by
                            unfold allDigest64
                            rw [Array.all_eq_true']
                            intro rt hrt
                            rw [Array.mem_iff_getElem] at hrt
                            obtain ⟨k, hk, rfl⟩ := hrt
                            obtain ⟨cl, rt', _, _, hrtAt, _, hrtEq, _, _, _, hclVal, _⟩ := hAll k (by omega)
                            simp only [Nat.zero_add, Array.getElem?_eq_getElem hk, Option.some.injEq] at hrtAt
                            rw [hrtAt, ← hrtEq]
                            simp [hclVal.2.2.2.2.2.1]
                          have hwf : V7ZkProof.wellFormed
                              { params := params, traceRoot := traceRoot, friRoots := friRoots,
                                finalConst := finalConst, queries := queries } = true := by
                            unfold V7ZkProof.wellFormed
                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                            exact ⟨⟨⟨⟨⟨⟨⟨hpCert, hpNqLt⟩, hrt0Sz⟩, by simpa [numIntermediateLayers] using hRSz⟩,
                              hRootsDig⟩, hfcCan⟩, by simpa [hqSz] using hqiSz⟩, hqWF (by simp)⟩
                          refine ⟨hwf, ?_⟩
                          unfold v7ZkVerifyProof
                          simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          rw [hti]; dsimp only; rw [hDer]; dsimp only; rw [htf]; dsimp only; rw [hqi]; exact hqVer
                  · contradiction
  · contradiction

/-- End-to-end prover/verifier completeness over canonical `F9 02 [0x01, 0x00]` wire bytes. -/
theorem v7ZkVerify_v7ZkProve (H : Hash64) (params : V7ZkParams)
    (trace : Array Goldilocks) (salts : Array ByteArray) (pubInput : ByteArray)
    (proof : V7ZkProof)
    (h : v7ZkProve H params trace salts pubInput = some proof) :
    v7ZkVerify H pubInput (encodeF902 proof) = true := by
  obtain ⟨hwf, hvp⟩ := v7ZkVerifyProof_v7ZkProve H params trace salts pubInput proof h
  unfold v7ZkVerify
  rw [decodeF902_encodeF902 proof hwf]
  exact hvp

/-! ## Certified Parameter Soundness -/

/-- Any wire proof accepted by `v7ZkVerify` carries header `F9 02 [0x01, 0x00]`,
`fixedOuterShape = true`, and certified 128-bit parameters (`(3, >=185)` or `(4, >=136)`). -/
theorem v7ZkVerify_implies_certified_params
    (H : Hash64) (pubInput wire : ByteArray)
    (h : v7ZkVerify H pubInput wire = true) :
    ∃ p : V7ZkParams,
      wire.extract 0 4 = f902Header ∧
      p.fixedOuterShape = true ∧
      p.isCertified128 = true ∧
      ((p.logBlowup = 3 ∧ 185 ≤ p.numQueries) ∨
       (p.logBlowup = 4 ∧ 136 ≤ p.numQueries)) ∧
      ∃ proof : V7ZkProof, decodeF902? wire = some proof ∧ proof.params = p := by
  unfold v7ZkVerify at h
  cases hd : decodeF902? wire with
  | none => simp [hd] at h
  | some proof =>
    have ⟨hfx, hcert⟩ := decodeF902_implies_fixed_shape wire proof hd
    have hbounds := isCertified128_bounds proof.params hcert
    have hhdr : wire.extract 0 4 = f902Header := by
      unfold decodeF902? readFixedBytes? at hd
      split at hd
      · simp only [Option.bind_eq_bind, Option.bind_some] at hd
        split at hd
        · contradiction
        · next hne => simpa using hne
      · contradiction
    exact ⟨proof.params, hhdr, hfx, hcert, hbounds.2.2.2.2, proof, rfl, rfl⟩

end IxMP.Prover.Proof.Soundness
