import IxCCAiur.Compression.CompressWrapPure
import IxCCAiur.Compression.WireBridge.Batch
import Ix.Cert.MultiStark.PinnedVerifier
import CryptixProofs.CertiFRI.P3.GoldilocksWord

/-! # The closure pairs of the two verifiers (`WireBridge.ClosurePairs`)

The mirror checks the messages of a batch with `assertClosurePairs`, on 8-byte words; CertiFRI
checks them with `checkClosurePairs` (the first conjunct of `Pinned.messagesOk`), on field
elements. `checkClosurePairs_of_assert` shows that the mirror's acceptance gives CertiFRI's, for
messages related by `MessageRel` whose words are words of bytes (`ByteW`).

Every word the mirror's wire reader produces is a word of bytes (`readU64LE` splits two `u32`
values into bytes), so `readBatchProof_messagesBytes` discharges the side condition for every
batch the mirror decodes.

* `u64BytesLe_eq_one_iff`: on words of bytes the mirror's byte comparison is `≤` of the values.
* `glValBytes_of_rel`: the mirror's field value of a word related to `a` is `a.toNat`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI.P3

/-! ## Words of bytes -/

/-- Every byte of the word is below `256`. -/
def ByteW (x : U64Bytes) : Prop :=
  x.b0 < 256 ∧ x.b1 < 256 ∧ x.b2 < 256 ∧ x.b3 < 256 ∧
    x.b4 < 256 ∧ x.b5 < 256 ∧ x.b6 < 256 ∧ x.b7 < 256

/-- Every word of the list is a word of bytes. -/
def WordsB (l : U64List) : Prop := ∀ w ∈ u64ListToList l, ByteW w

/-- The words of a message are words of bytes. -/
def MsgB (m : StarkWire.BatchMessage) : Prop := ByteW m.multiplicity ∧ WordsB m.args

theorem byteW_u64Zero : ByteW u64Zero := by
  unfold ByteW
  decide

theorem byteW_readU64LE (s : ByteList) : ByteW (readU64LE s).val := by
  unfold ByteW
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [readU64LE, u64Zero]
  all_goals try decide
  split_ifs with h
  · exact (div256_sum8_eq_zero_iff b0 b1 b2 b3 b4 b5 b6 b7).mp (by simpa using h)
  · decide

theorem wordsB_nil : WordsB .nil := by
  intro w h
  simp [u64ListToList] at h

theorem readU64VecN_bytes : ∀ (s : ByteList) (n : Nat), WordsB (readU64VecN s n).val
  | _, 0 => wordsB_nil
  | s, n + 1 => by
    simp only [readU64VecN]
    split
    · exact wordsB_nil
    · intro w hw
      simp only [u64ListToList, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact byteW_readU64LE s
      · exact readU64VecN_bytes _ n w hw

theorem readU64Vec_bytes (s : ByteList) : WordsB (readU64Vec s).val := by
  simp only [readU64Vec]
  split
  · exact wordsB_nil
  · exact readU64VecN_bytes _ _

theorem readBatchMessage_bytes (s : ByteList) : MsgB (readBatchMessage s).val := by
  simp only [readBatchMessage]
  split
  · exact And.intro byteW_u64Zero wordsB_nil
  · split
    · exact And.intro byteW_u64Zero wordsB_nil
    · exact And.intro (byteW_readU64LE _) (readU64Vec_bytes s)

theorem readBatchMessageVecN_bytes : ∀ (s : ByteList) (n : Nat),
    ∀ m ∈ batchMessageListToList (readBatchMessageVecN s n).val, MsgB m
  | _, 0, _, hm => by simp [readBatchMessageVecN, batchMessageListToList] at hm
  | s, n + 1, m, hm => by
    simp only [readBatchMessageVecN] at hm
    split at hm
    · simp [batchMessageListToList] at hm
    · simp only [batchMessageListToList, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readBatchMessage_bytes s
      · exact readBatchMessageVecN_bytes _ n m hm

theorem readBatchMessageVec_bytes (s : ByteList) :
    ∀ m ∈ batchMessageListToList (readBatchMessageVec s).val, MsgB m := by
  simp only [readBatchMessageVec]
  split
  · intro m hm; simp [batchMessageListToList] at hm
  · exact readBatchMessageVecN_bytes _ _

/-- **The messages the mirror decodes are words of bytes.** -/
theorem readBatchProof_messagesBytes (pinning : Nat) (s : ByteList) :
    ∀ m ∈ batchMessageListToList (readBatchProof pinning s).val.messages, MsgB m := by
  simp only [readBatchProof]
  split
  · intro m hm; simp [dummyBatchProof, batchMessageListToList] at hm
  split
  · intro m hm; simp [dummyBatchProof, batchMessageListToList] at hm
  split
  · intro m hm; simp [dummyBatchProof, batchMessageListToList] at hm
  split
  · intro m hm; simp [dummyBatchProof, batchMessageListToList] at hm
  split
  · intro m hm; simp [dummyBatchProof, batchMessageListToList] at hm
  · exact readBatchMessageVec_bytes _

/-! ## Comparisons and values on words of bytes -/

theorem u64BytesLe_zero_or_one (x y : U64Bytes) : u64BytesLe x y = 0 ∨ u64BytesLe x y = 1 := by
  unfold u64BytesLe
  split_ifs <;> simp

theorem u64BytesEq_zero_or_one (x y : U64Bytes) : u64BytesEq x y = 0 ∨ u64BytesEq x y = 1 := by
  unfold u64BytesEq
  split_ifs <;> simp

/-- On words of bytes, `u64BytesLe` is `≤` of the little-endian values. -/
theorem u64BytesLe_eq_one_iff {x y : U64Bytes} (hx : ByteW x) (hy : ByteW y) :
    u64BytesLe x y = 1 ↔ u64Val x ≤ u64Val y := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := y
  simp only [ByteW] at hx hy
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := hy
  simp only [u64BytesLe, u64Val, bne_iff_ne, ne_eq]
  split_ifs <;> simp_all <;> omega

theorem eq_of_u64BytesEq {x y : U64Bytes} (h : u64BytesEq x y = 1) : x = y := by
  unfold u64BytesEq at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
    cases x
    cases y
    simp only at h0 h1 h2 h3 h4 h5 h6 h7
    subst h0 h1 h2 h3 h4 h5 h6 h7
    rfl
  · exact absurd h (by decide)

/-- The mirror's field value of a word related to `a` is `a`. -/
theorem glValBytes_of_rel {x : U64Bytes} {a : Goldilocks} (h : U64Rel x a) :
    glValBytes x = a.toNat := by
  have hp : u64Val x < Goldilocks.order := by
    rw [show u64Val x = a.toNat from h]; exact a.toNat_lt_order
  rw [← show u64Val x = a.toNat from h]
  simp only [u64Val] at hp ⊢
  simp only [glValBytes, glOfU32Pair, glAdd, glMul]
  rw [show glPrime = Goldilocks.order from rfl]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_comm _ 4294967296]
  exact Nat.mod_eq_of_lt hp

theorem gl_add_one_eq_zero {a : Goldilocks} (h : (a.toNat + 1) % Goldilocks.order = 0) :
    a.add Goldilocks.one = Goldilocks.zero := by
  apply Goldilocks.toNat_injective
  show (a + 1).toNat = (0 : Goldilocks).toNat
  rw [Goldilocks.toNat_add, Goldilocks.toNat_one, Goldilocks.toNat_zero]
  exact h

theorem gl_eq_one {a : Goldilocks} (h : a.toNat = 1) : a = Goldilocks.one := by
  apply Goldilocks.toNat_injective
  show a.toNat = (1 : Goldilocks).toNat
  rw [Goldilocks.toNat_one]
  exact h

/-! ## One pair -/

theorem ite_beq_one {c : Bool} {t : Nat} (h : (if c = true then t else 0) = 1) :
    c = true ∧ t = 1 := by
  cases c <;> simp_all

/-- The mirror's check of one pair, inverted. -/
theorem assertClosurePairs_cons_inv {pull push : StarkWire.BatchMessage} {rest : BatchMessageList}
    {prevW prevB : U64Bytes} {count : Nat}
    (h : assertClosurePairs (.cons pull (.cons push rest)) prevW prevB count = 1) :
    count < 65536 ∧ glAdd (glValBytes pull.multiplicity) 1 = 0 ∧
      glValBytes push.multiplicity = 1 ∧
      ∃ pc pw pa qc qb, pull.args = .cons pc (.cons pw (.cons pa .nil)) ∧
        push.args = .cons qc (.cons pw (.cons qb .nil)) ∧
        glValBytes pc = 16 ∧ glValBytes qc = 16 ∧ u64BytesLe qb pa ≠ 1 ∧
        (if u64BytesLe pw prevW == 0 then 1 else 0) + u64BytesEq pw prevW * u64BytesLe prevB pa
          = 1 ∧
        assertClosurePairs rest pw qb (count + 1) = 1 := by
  simp only [assertClosurePairs] at h
  split at h
  · exact absurd h (by decide)
  rename_i hcount
  split at h
  · exact absurd h (by decide)
  rename_i hmult
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hmult
  split at h
  next pc pw pa qc qw qb hpa hqa =>
    split at h
    · exact absurd h (by decide)
    rename_i hch
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hch
    split at h
    · exact absurd h (by decide)
    rename_i hw
    simp only [beq_iff_eq] at hw
    have hw' : qw = pw :=
      eq_of_u64BytesEq ((u64BytesEq_zero_or_one qw pw).resolve_left hw)
    rw [hw'] at hqa
    split at h
    · exact absurd h (by decide)
    rename_i hab
    simp only [beq_iff_eq] at hab
    obtain ⟨hord, h⟩ := ite_beq_one h
    exact ⟨by omega, hmult.1, hmult.2, pc, pw, pa, qc, qb, hpa, hqa, hch.1, hch.2, hab,
      eq_of_beq hord, h⟩
  next => exact absurd h (by decide)

/-- The messages of `ix`'s closure-pair check, from CertiFRI's. -/
def toIxMessage (m : Cryptix.CertiFRI.Stark.BatchMessage Goldilocks) : Ix.Cert.MultiStark.BatchMessage :=
  { args := m.args, multiplicity := m.multiplicity }

/-- A message of the mirror and a message of `ix`'s closure-pair check, field by field. -/
def IxMessageRel (m : StarkWire.BatchMessage) (b : Ix.Cert.MultiStark.BatchMessage) : Prop :=
  WordsRel m.args b.args ∧ U64Rel m.multiplicity b.multiplicity

theorem words3_of {pc pw pa : U64Bytes} {xs : Array Goldilocks}
    (h : WordsRel (.cons pc (.cons pw (.cons pa .nil))) xs) :
    ∃ c w a, xs = #[c, w, a] ∧ U64Rel pc c ∧ U64Rel pw w ∧ U64Rel pa a := by
  obtain ⟨l⟩ := xs
  match l, h with
  | [c, w, a], h => exact ⟨c, w, a, rfl, h.1, h.2.1, h.2.2.1⟩
  | [], h => exact absurd h id
  | [_], h => exact absurd h.2 id
  | [_, _], h => exact absurd h.2.2 id
  | _ :: _ :: _ :: _ :: _, h => exact absurd h.2.2.2 id

/-- `closurePairStep` accepts a pair from its conditions. -/
theorem closurePairStep_of {pull push : Ix.Cert.MultiStark.BatchMessage}
    {c w a c' w' b : Goldilocks} {prevW prevB : Nat} (hasPrev : Bool)
    (hm1 : pull.multiplicity.add Goldilocks.one = Goldilocks.zero)
    (hm2 : push.multiplicity = Goldilocks.one)
    (ha1 : pull.args = #[c, w, a]) (ha2 : push.args = #[c', w', b])
    (hc : c.toNat = 16) (hc' : c'.toNat = 16) (hw : w'.toNat = w.toNat) (hab : a.toNat < b.toNat)
    (hw1 : prevW ≤ w.toNat) (hw2 : w.toNat = prevW → prevB ≤ a.toNat) :
    Ix.Cert.MultiStark.closurePairStep pull push prevW prevB hasPrev = some (w.toNat, b.toNat) := by
  have hn3 : ¬ b.toNat ≤ a.toNat := Nat.not_le.mpr hab
  cases hasPrev
  · simp [Ix.Cert.MultiStark.closurePairStep, hm1, hm2, ha1, ha2, hc, hc', hw, hn3,
      Ix.Cert.MultiStark.MEMSEG_CHANNEL]
  · have hn1 : ¬ w.toNat < prevW := Nat.not_lt.mpr hw1
    by_cases hwe : w.toNat = prevW
    · have hn2 : ¬ a.toNat < prevB := Nat.not_lt.mpr (hw2 hwe)
      simp [Ix.Cert.MultiStark.closurePairStep, hm1, hm2, ha1, ha2, hc, hc', hw, hn2, hn3, hw1,
        Ix.Cert.MultiStark.MEMSEG_CHANNEL]
    · simp [Ix.Cert.MultiStark.closurePairStep, hm1, hm2, ha1, ha2, hc, hc', hw, hn1, hwe, hn3,
        Ix.Cert.MultiStark.MEMSEG_CHANNEL]

theorem getElem?_of_drop {α : Type} :
    ∀ (n : Nat) {l : List α} {x y : α} {r : List α}, l.drop n = x :: y :: r →
      l[n]? = some x ∧ l[n + 1]? = some y ∧ l.drop (n + 2) = r
  | 0, l, x, y, r, h => by
    have h' : l = x :: y :: r := h
    subst h'
    simp
  | n + 1, [], _, _, _, h => by simp at h
  | n + 1, _ :: l, _, _, _, h => by
    have := getElem?_of_drop n (l := l) h
    simpa using this

/-! ## All pairs -/

/-- The length conditions of an accepted run: an even number of messages, at most `65536 - count`
pairs. -/
theorem assertClosurePairs_len : ∀ (ms : BatchMessageList) (pW pB : U64Bytes) (count : Nat),
    count ≤ 65536 → assertClosurePairs ms pW pB count = 1 →
      (batchMessageListToList ms).length % 2 = 0 ∧
        count + (batchMessageListToList ms).length / 2 ≤ 65536
  | .nil, _, _, _, hc, _ => ⟨rfl, hc⟩
  | .cons _ .nil, _, _, _, _, h => by
    simp only [assertClosurePairs] at h
    split at h <;> exact absurd h (by decide)
  | .cons _ (.cons _ rest), _, _, count, _, h => by
    obtain ⟨hcount, -, -, pc, pw, pa, qc, qb, -, -, -, -, -, -, hrest⟩ :=
      assertClosurePairs_cons_inv h
    have ih := assertClosurePairs_len rest pw qb (count + 1) (by omega) hrest
    simp only [batchMessageListToList, List.length_cons]
    omega

/-- **The pairs**: a run of the mirror's `assertClosurePairs` over messages related to the
messages from position `2 i` of `msgs` accepts only if `closurePairsFrom` accepts them, after a
pair of width `u64Val prevW` ending at `u64Val prevB`. -/
theorem closurePairsFrom_of_assert {msgs : Array Ix.Cert.MultiStark.BatchMessage} :
    ∀ (ms : BatchMessageList) (i : Nat) (prevW prevB : U64Bytes) (count : Nat) (hasPrev : Bool),
      LRel IxMessageRel (batchMessageListToList ms) (msgs.toList.drop (2 * i)) →
      (∀ m ∈ batchMessageListToList ms, MsgB m) → ByteW prevW → ByteW prevB →
      assertClosurePairs ms prevW prevB count = 1 →
      Ix.Cert.MultiStark.closurePairsFrom msgs ((batchMessageListToList ms).length / 2) i
        (u64Val prevW) (u64Val prevB) hasPrev = true
  | .nil, _, _, _, _, _, _, _, _, _, _ => rfl
  | .cons _ .nil, _, _, _, _, _, _, _, _, _, h => by
    simp only [assertClosurePairs] at h
    split at h <;> exact absurd h (by decide)
  | .cons pull (.cons push rest), i, prevW, prevB, count, hasPrev, hrel, hB, hpW, hpB, h => by
    obtain ⟨-, hm1, hm2, pc, pw, pa, qc, qb, hpa, hqa, hc, hc', hab, hord, hrest⟩ :=
      assertClosurePairs_cons_inv h
    generalize hd : msgs.toList.drop (2 * i) = L at hrel
    rcases L with _ | ⟨b1, _ | ⟨b2, bs⟩⟩
    · exact absurd hrel id
    · exact absurd hrel.2 id
    obtain ⟨⟨hra1, hrm1⟩, ⟨hra2, hrm2⟩, hrr⟩ := hrel
    obtain ⟨g1, g2, gd⟩ := getElem?_of_drop (2 * i) hd
    rw [Array.getElem?_toList] at g1 g2
    have hBpull := hB pull (by simp [batchMessageListToList])
    have hBpush := hB push (by simp [batchMessageListToList])
    have hBrest : ∀ m ∈ batchMessageListToList rest, MsgB m :=
      fun m hm => hB m (by simp [batchMessageListToList, hm])
    rw [hpa] at hra1
    rw [hqa] at hra2
    obtain ⟨c, w, a, hb1, rc, rww, ra⟩ := words3_of hra1
    obtain ⟨c', w', b, hb2, rc', rww', rb⟩ := words3_of hra2
    have bpw : ByteW pw := hBpull.2 pw (by rw [hpa]; simp [u64ListToList])
    have bpa : ByteW pa := hBpull.2 pa (by rw [hpa]; simp [u64ListToList])
    have bqb : ByteW qb := hBpush.2 qb (by rw [hqa]; simp [u64ListToList])
    -- the values of the mirror's words
    have vw : u64Val pw = w.toNat := rww
    have vw' : u64Val pw = w'.toNat := rww'
    have va : u64Val pa = a.toNat := ra
    have vb : u64Val qb = b.toNat := rb
    rw [glValBytes_of_rel rc] at hc
    rw [glValBytes_of_rel rc'] at hc'
    rw [glValBytes_of_rel hrm1] at hm1
    rw [glValBytes_of_rel hrm2] at hm2
    have hlt : a.toNat < b.toNat := by
      have := (u64BytesLe_zero_or_one qb pa).resolve_right hab
      have hn : ¬ u64Val qb ≤ u64Val pa := fun hle =>
        absurd ((u64BytesLe_eq_one_iff bqb bpa).mpr hle) (by rw [this]; decide)
      omega
    have hordW : u64Val prevW ≤ w.toNat ∧ (w.toNat = u64Val prevW → u64Val prevB ≤ a.toNat) := by
      rcases u64BytesLe_zero_or_one pw prevW with hle | hle
      · have hn : ¬ u64Val pw ≤ u64Val prevW := fun h' =>
          absurd ((u64BytesLe_eq_one_iff bpw hpW).mpr h') (by rw [hle]; decide)
        omega
      · rw [hle, show (if (1 : Nat) == 0 then 1 else 0) = 0 from rfl, Nat.zero_add] at hord
        have hle' := (u64BytesLe_eq_one_iff bpw hpW).mp hle
        rcases u64BytesEq_zero_or_one pw prevW with he | he
        · rw [he, Nat.zero_mul] at hord; exact absurd hord (by decide)
        · rw [he, Nat.one_mul] at hord
          have := eq_of_u64BytesEq he
          subst this
          have := (u64BytesLe_eq_one_iff hpB bpa).mp hord
          omega
    have hstep := closurePairStep_of (pull := b1) (push := b2) (prevW := u64Val prevW)
      (prevB := u64Val prevB) hasPrev (gl_add_one_eq_zero hm1) (gl_eq_one hm2) hb1 hb2 hc hc'
      (by omega) hlt hordW.1 hordW.2
    have ih := closurePairsFrom_of_assert rest (i + 1) pw qb (count + 1) true
      (by rw [show 2 * (i + 1) = 2 * i + 2 by omega, gd]; exact hrr) hBrest bpw bqb hrest
    rw [vw, vb] at ih
    have hlen : (batchMessageListToList (.cons pull (.cons push rest))).length / 2 =
        (batchMessageListToList rest).length / 2 + 1 := by
      simp only [batchMessageListToList, List.length_cons]; omega
    rw [hlen]
    simp only [Ix.Cert.MultiStark.closurePairsFrom, g1, g2, hstep]
    exact ih

/-- **The closure-pair check**: the mirror's `assertClosurePairs` from the zero word accepts
messages related to `msgs` (with words of bytes) only if CertiFRI's `checkClosurePairs` accepts
`msgs`. -/
theorem checkClosurePairs_of_assert {ms : BatchMessageList}
    {msgs : Array Ix.Cert.MultiStark.BatchMessage}
    (hrel : LRel IxMessageRel (batchMessageListToList ms) msgs.toList)
    (hB : ∀ m ∈ batchMessageListToList ms, MsgB m)
    (h : assertClosurePairs ms u64Zero u64Zero 0 = 1) :
    Ix.Cert.MultiStark.checkClosurePairs msgs = true := by
  have hlen : (batchMessageListToList ms).length = msgs.size := hrel.length_eq
  obtain ⟨heven, hmax⟩ := assertClosurePairs_len ms u64Zero u64Zero 0 (by decide) h
  have hrun := closurePairsFrom_of_assert ms 0 u64Zero u64Zero 0 false
    (by simpa using hrel) hB byteW_u64Zero byteW_u64Zero h
  rw [hlen] at heven hmax hrun
  unfold Ix.Cert.MultiStark.checkClosurePairs
  have h1 : (msgs.size % 2 != 0 || decide (msgs.size > 2 * Ix.Cert.MultiStark.MAX_CLOSURE_PAIRS))
      = false := by
    simp only [Ix.Cert.MultiStark.MAX_CLOSURE_PAIRS, Bool.or_eq_false_iff, bne_eq_false_iff_eq]
    refine ⟨heven, decide_eq_false ?_⟩
    show ¬ msgs.size > 2 * 65536
    omega
  rw [h1]
  exact hrun

/-- **The closure pairs of a batch**: under the relation of the two decoders' batches, the
mirror's check of the batch's messages gives CertiFRI's `checkClosurePairs` of the messages of the
decoded preamble, as `Pinned.messagesOk` runs it. -/
theorem checkClosurePairs_of_batch {pinning : Nat} {s : ByteList} {a : Cryptix.CertiFRI.P3.Wire.Batch}
    (hrel : BatchRel (readBatchProof pinning s).val a)
    (h : assertClosurePairs (readBatchProof pinning s).val.messages u64Zero u64Zero 0 = 1) :
    Ix.Cert.MultiStark.checkClosurePairs (a.preamble.messages.map toIxMessage) = true := by
  refine checkClosurePairs_of_assert ?_ (readBatchProof_messagesBytes pinning s) h
  rw [Array.toList_map]
  have hm := hrel.2.1
  generalize batchMessageListToList (readBatchProof pinning s).val.messages = l at hm ⊢
  generalize a.preamble.messages.toList = l' at hm ⊢
  induction l generalizing l' with
  | nil => cases l' with
    | nil => trivial
    | cons _ _ => exact absurd hm id
  | cons x xs ih => cases l' with
    | nil => exact absurd hm id
    | cons y ys => exact ⟨hm.1, ih ys hm.2⟩

end WireBridge
