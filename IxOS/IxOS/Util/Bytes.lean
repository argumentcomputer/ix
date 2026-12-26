import IxOS.Util.Common

/-!
# `IxOS.Util.Bytes` — Pure-Ix O(1)-State Streaming Byte-Range Extractor (`ix-bytes`)

Provides the 2-arg `StreamIn + StreamConfig.pair <offset> <length> → StreamOut` transform
(`capStreamXformPair`) that extracts `length` bytes starting at 0-indexed byte offset `offset`
across arbitrary 4,093-byte `PF_R` chunk boundaries in **strictly O(1) persistent state** and
**O(n) streaming time**, with zero `NatLib` dependencies and zero silent truncation:

- **Overflow-checked `< 2^63` config parser (`parseBytesRange`):**
  - Parses `offStr` (0-indexed byte offset) and `lenStr` (byte count; `0` is valid and emits an
    empty stream) via `IxOS.Util.parseU64StrBound63` (guaranteeing both `< 2^63`).
  - Verifies `endOff := startOff + len` satisfies `u64Eq (endOff >>> 63) 0`
    (`startOff + len < 2^63`, zero wraparound).
  - Fails closed with `errInval` (`22`) on non-`okCfg`, non-`.pair`, parse failure, or
    `startOff + len ≥ 2^63`.
- **Strictly O(1) persistent state & zero-alloc fast drain (`bytesStepChunk`, `bytesAll`):**
  - `BytesState.waitIn` stores `(startOff, endOff, pos, outBytes, outChunks : UInt64)` with
    `0 ≤ pos ≤ endOff < 2^63` across all chunks (zero cross-chunk byte buffer).
  - When `len = 0` (`!u64Lt startOff endOff`) or `pos = endOff` (`!u64Lt pos endOff`), all
    remaining incoming chunks are drained immediately via `recv 0` with zero scanning and
    zero allocation until `StreamMsg.eof` or `StreamMsg.err`.
  - Otherwise steps byte-by-byte: skips while `u64Lt pos startOff`, emits while
    `u64Lt pos endOff`, and stops immediately once `pos` reaches `endOff` (never overflowing).
- **Truncation-free lazy output slicing (`IxOS.Util.splitBytesSlice maxChunkBytes`):**
  - Slices emitted byte lists lazily per `sendFrozen` step via `splitBytesSlice maxChunkBytes`
    (never `IxOS.Fs.splitChunks`), skipping empty outputs and guaranteeing
    `1 ≤ data.size ≤ 4,093` on every emitted `StreamMsg.chunk` with zero 64-chunk cap.
- **Machine-checked soundness theorems (standard Lean axioms only):**
  - `parseBytesRange_bounds`, `parseBytesRange_overflow_none`
  - `bytesStep_pos_le` — monotone `pos ≤ endOff < 2^63` across arbitrary chunks
  - `bytesStep_append`, `bytesAll_chunk_invariant` — exact chunk-boundary invariance
  - `bytesAll_zero_len`, `bytesAll_eq_extract`, `bytesAll_eq_extract_of_parsed`
  - `bytesAll_length_le`, `bytesAll_length_le_input`
  - `runStreamBytesPair_rejects_bad_cfg`, `runStreamBytesPair_drain_at_end`,
    `runStreamBytesPair_drain_zero_len`, `runStreamBytesPair_err_propagates`,
    `runStreamBytesPair_epipe`, `runStreamBytesPair_chunk_bounded`.
- **Actor driver:** `runStreamBytesPair` (`BytesState.init` is nullary constructor tag 0;
  `ch0 = StreamIn`, `ch1 = StreamOut`), logging `tag=730 (outBytes, outChunks)` on clean `eof`,
  `tag=709 (errno, 0)` on `StreamMsg.err`, exiting `32` (`EPIPE`) on downstream close or
  upstream receive error, and exiting `22` (`errInval`) on invalid startup config.
-/

set_option autoImplicit false

namespace IxOS.Util.Bytes

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Overflow-Checked `< 2^63` Offset + Length Config Parser -/

/-- Parse 0-indexed byte offset `offStr` and byte count `lenStr` (`0` is valid) via
`IxOS.Util.parseU64StrBound63` (both `< 2^63`) and verify `startOff + len < 2^63`
(`u64Eq ((startOff + len) >>> 63) 0`, zero overflow). Returns `some (startOff, endOff)`
where `endOff = startOff + len`, or `none` on any invalid or overflowed input. -/
def parseBytesRange (offStr lenStr : String) : Option (UInt64 × UInt64) :=
  match parseU64StrBound63 offStr, parseU64StrBound63 lenStr with
  | some startOff, some len =>
    let endOff := startOff + len
    if u64Eq (endOff >>> (63 : UInt64)) 0 then
      some (startOff, endOff)
    else
      none
  | _, _ => none

/-! ## 2. Strictly O(1)-State Streaming Byte-Range Core -/

private def bytesStepRev (startOff endOff pos : UInt64) (outRev : List UInt8) :
    List UInt8 → List UInt8 × UInt64
  | [] => (revAcc [] outRev, pos)
  | b :: rest =>
    if u64Lt pos endOff then
      if u64Lt pos startOff then
        bytesStepRev startOff endOff (pos + 1) outRev rest
      else
        bytesStepRev startOff endOff (pos + 1) (b :: outRev) rest
    else
      (revAcc [] outRev, pos)

/-- Tail-recursive O(1)-stack, O(1)-state streaming byte-range step (`ix-bytes`):
consumes `bs` starting at 0-indexed byte position `pos`, extracting bytes in
`[startOff, endOff)` and returning `(emittedBytes, pos')`.
- When `!u64Lt startOff endOff` (e.g. `len = 0`) or `!u64Lt pos endOff` (already reached
  `endOff`), returns `([], pos)` immediately with zero scanning or allocation.
- Otherwise skips bytes while `u64Lt pos startOff`, emits bytes while `u64Lt pos endOff`,
  and stops scanning as soon as `pos` reaches `endOff`. -/
def bytesStepChunk (startOff endOff pos : UInt64) (bs : List UInt8) :
    List UInt8 × UInt64 :=
  if u64Lt startOff endOff && u64Lt pos endOff then
    bytesStepRev startOff endOff pos [] bs
  else
    ([], pos)

/-- Single-pass full-stream 0-indexed byte-range extractor (`ix-bytes`):
extracts `len` bytes starting at `startOff` from `bs`. -/
def bytesAll (startOff len : UInt64) (bs : List UInt8) : List UInt8 :=
  (bytesStepChunk startOff (startOff + len) 0 bs).1

/-! ## 3. Pure-Ix O(1)-State Streaming Actor State Machine & Driver (`runStreamBytesPair`) -/

/-- State machine for `runStreamBytesPair` (`init` MUST remain nullary constructor tag 0).
`waitIn` holds strictly O(1) persistent state `(startOff, endOff, pos, outBytes, outChunks)`
with `0 ≤ pos ≤ endOff < 2^63`; `sendPending` lazily drains `pending : List UInt8` via
`IxOS.Util.splitBytesSlice maxChunkBytes` with zero 64-chunk truncation cap. -/
inductive BytesState where
  | init
  | waitIn      (startOff endOff pos outBytes outChunks : UInt64)
  | sendPending (startOff endOff pos : UInt64) (pending : List UInt8)
                (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **O(1)-State 0-Indexed Byte-Range Extractor** actor driver
(`ix-bytes`, `capStreamXformPair`):
- Starts on `okCfg (StreamConfig.pair offStr lenStr) _`, validates both `offStr` and `lenStr`
  via `parseBytesRange` (`startOff < 2^63`, `len < 2^63`, `startOff + len < 2^63`), and exits
  fail-closed with `errInval` (`22`) on non-`okCfg`, non-`.pair`, parse failure, or overflow.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- When `len = 0` (`!u64Lt startOff endOff`) or `pos = endOff` (`!u64Lt pos endOff`), drains
  remaining incoming chunks immediately via `recv 0` with zero scanning and zero allocation.
- Slices emitted output lazily into `1..4093`-byte `PF_R` chunks via
  `IxOS.Util.splitBytesSlice maxChunkBytes` (never `IxOS.Fs.splitChunks`), skipping empty chunks.
- Logs `tag=730 (outBytes, outChunks)` on clean `eof`, `tag=709 (errno, 0)` on `StreamMsg.err`,
  and exits `32` (`EPIPE`) on downstream close or upstream receive error. -/
def runStreamBytesPair (st : BytesState) (ev : StreamActorEvent) :
    StreamActorStep BytesState :=
  match st with
  | BytesState.init =>
    match ev with
    | StreamActorEvent.okCfg (StreamConfig.pair offStr lenStr) _ =>
      match parseBytesRange offStr lenStr with
      | some (startOff, endOff) =>
        StreamActorStep.recv 0 (BytesState.waitIn startOff endOff 0 0 0)
      | none => StreamActorStep.exit errInval
    | _ => StreamActorStep.exit errInval
  | BytesState.waitIn startOff endOff pos outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        if u64Lt startOff endOff && u64Lt pos endOff then
          let (outList, pos') := bytesStepChunk startOff endOff pos data.data.toList
          match outList with
          | [] =>
            StreamActorStep.recv 0
              (BytesState.waitIn startOff endOff pos' outBytes outChunks)
          | _ :: _ =>
            let (head, tail) := splitBytesSlice maxChunkBytes outList
            let n := listLenU64 head
            StreamActorStep.sendFrozen 1
              (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
              (BytesState.sendPending startOff endOff pos' tail
                (outBytes + n) (outChunks + 1))
        else
          StreamActorStep.recv 0
            (BytesState.waitIn startOff endOff pos outBytes outChunks)
      | StreamMsg.eof _ _ =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (BytesState.afterEof outBytes outChunks)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (BytesState.afterErr e)
    | _ => StreamActorStep.exit 32
  | BytesState.sendPending startOff endOff pos pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0
          (BytesState.waitIn startOff endOff pos outBytes outChunks)
      | _ :: _ =>
        let (head, tail) := splitBytesSlice maxChunkBytes pending
        let n := listLenU64 head
        StreamActorStep.sendFrozen 1
          (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
          (BytesState.sendPending startOff endOff pos tail
            (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | BytesState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 730 outBytes outChunks (BytesState.done 0)
    | _ => StreamActorStep.exit 32
  | BytesState.afterErr e =>
    StreamActorStep.log 709 e 0 (BytesState.done e)
  | BytesState.done code =>
    StreamActorStep.exit code

/-! ## 4. Machine-Checked Soundness Proofs -/

private theorem u64Eq_eq_decide (a b : UInt64) : u64Eq a b = decide (a = b) := by
  unfold u64Eq
  by_cases h : a = b
  · subst h
    have hz : (a ^^^ a).toNat = 0 := by
      rw [UInt64.toNat_xor]
      apply Nat.eq_of_testBit_eq
      intro i
      simp
    simp
  · have hne : (a ^^^ b).toNat ≠ 0 := by
      intro hz
      apply h
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      have htb : (a ^^^ b).toNat.testBit i = false := by simp [hz]
      rw [UInt64.toNat_xor, Nat.testBit_xor] at htb
      cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp_all
    cases hx : (a ^^^ b).toNat with
    | zero => exact absurd hx hne
    | succ _ => simp [h]

private theorem u64Lt_irrefl (a : UInt64) : u64Lt a a = false := by
  unfold u64Lt
  simp [u64Eq_eq_decide]

private theorem u64_shift63_eq_zero_iff (x : UInt64) :
    u64Eq (x >>> (63 : UInt64)) 0 = true ↔ x.toNat < 2 ^ 63 := by
  rw [u64Eq_eq_decide, decide_eq_true_eq]
  have hshift : (x >>> (63 : UInt64)).toNat = x.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight]
    have h63 : (63 : UInt64).toNat % 64 = 63 := by decide
    rw [h63, Nat.shiftRight_eq_div_pow]
  constructor
  · intro hz
    have h0 : (x >>> (63 : UInt64)).toNat = 0 := by rw [hz]; rfl
    rw [hshift] at h0
    have hpos : 0 < 2 ^ 63 := by decide
    have hlt := (Nat.div_eq_zero_iff.mp h0)
    rcases hlt with hzero | hlt
    · omega
    · exact hlt
  · intro hlt
    apply UInt64.toNat_inj.mp
    rw [hshift, Nat.div_eq_of_lt hlt]
    rfl

private theorem u64Lt_true_iff_sub (a b : UInt64) :
    u64Lt a b = true ↔ 0 < (b - a).toNat ∧ (b - a).toNat < 2 ^ 63 := by
  unfold u64Lt
  rw [Bool.and_eq_true, Bool.not_eq_true', u64_shift63_eq_zero_iff, u64Eq_eq_decide,
    decide_eq_false_iff_not]
  constructor
  · intro ⟨hlt, hne⟩
    refine ⟨?_, hlt⟩
    by_cases h0 : (b - a).toNat = 0
    · exfalso
      apply hne
      apply UInt64.toNat_inj.mp
      have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
      have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
      by_cases hle : a.toNat ≤ b.toNat
      · have hsub : (b - a).toNat = b.toNat - a.toNat :=
          UInt64.toNat_sub_of_le b a (UInt64.le_iff_toNat_le.mpr hle)
        omega
      · rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)] at h0
        omega
    · omega
  · intro ⟨hpos, hlt⟩
    refine ⟨hlt, ?_⟩
    intro heq
    subst heq
    have h0 : (a - a).toNat = 0 := by
      rw [UInt64.toNat_sub_of_le a a (UInt64.le_iff_toNat_le.mpr (Nat.le_refl _))]
      exact Nat.sub_self _
    omega

private theorem u64_add_sub_left (a b : UInt64) : (a + b) - a = b := by
  apply UInt64.toNat_inj.mp
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  rw [UInt64.toNat_sub, UInt64.toNat_add]
  omega

/-! ### Config Parser Soundness (`parseBytesRange`) -/

/-- **Config parser soundness:** every `(startOff, endOff)` accepted by `parseBytesRange`
arises from `startOff < 2^63`, `len < 2^63` with `startOff.toNat + len.toNat < 2^63`
and exact non-wrapping `endOff = startOff + len`. -/
theorem parseBytesRange_bounds {offStr lenStr : String} {startOff endOff : UInt64}
    (h : parseBytesRange offStr lenStr = some (startOff, endOff)) :
    ∃ len : UInt64,
      parseU64StrBound63 offStr = some startOff ∧
      parseU64StrBound63 lenStr = some len ∧
      endOff = startOff + len ∧
      startOff.toNat + len.toNat < 2 ^ 63 ∧
      endOff.toNat = startOff.toNat + len.toNat := by
  unfold parseBytesRange at h
  cases ho : parseU64StrBound63 offStr with
  | none => simp [ho] at h
  | some s =>
    cases hl : parseU64StrBound63 lenStr with
    | none => simp [ho, hl] at h
    | some l =>
      simp only [ho, hl] at h
      have hsLt : s.toNat < 2 ^ 63 := parseU64Bound63_lt _ s ho
      have hlLt : l.toNat < 2 ^ 63 := parseU64Bound63_lt _ l hl
      by_cases hchk : u64Eq ((s + l) >>> (63 : UInt64)) 0 = true
      · simp only [hchk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hAddNat : (s + l).toNat = s.toNat + l.toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have hEndLt : (s + l).toNat < 2 ^ 63 := (u64_shift63_eq_zero_iff (s + l)).mp hchk
        exact ⟨l, rfl, rfl, rfl, by omega, hAddNat⟩
      · simp [hchk] at h

/-- **Sum-overflow rejection:** whenever `parseU64StrBound63` parses `startOff` and `len`
whose exact sum satisfies `startOff.toNat + len.toNat ≥ 2^63`, `parseBytesRange` fails
closed with `none`. -/
theorem parseBytesRange_overflow_none {offStr lenStr : String} {startOff len : UInt64}
    (ho : parseU64StrBound63 offStr = some startOff)
    (hl : parseU64StrBound63 lenStr = some len)
    (hovf : 2 ^ 63 ≤ startOff.toNat + len.toNat) :
    parseBytesRange offStr lenStr = none := by
  have hsLt : startOff.toNat < 2 ^ 63 := parseU64Bound63_lt _ startOff ho
  have hlLt : len.toNat < 2 ^ 63 := parseU64Bound63_lt _ len hl
  have hAddNat : (startOff + len).toNat = startOff.toNat + len.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hChkF : u64Eq ((startOff + len) >>> (63 : UInt64)) 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro hT
    have hlt := (u64_shift63_eq_zero_iff (startOff + len)).mp hT
    omega
  simp [parseBytesRange, ho, hl, hChkF]

/-! ### Streaming Core Invariants & Exact Specification -/

private theorem bytesStepRev_pos_le (startOff endOff pos : UInt64)
    (hEndLt : endOff.toNat < 2 ^ 63) (hPosLe : pos.toNat ≤ endOff.toNat)
    (outRev bs : List UInt8) :
    pos.toNat ≤ (bytesStepRev startOff endOff pos outRev bs).2.toNat ∧
    (bytesStepRev startOff endOff pos outRev bs).2.toNat ≤ endOff.toNat := by
  induction bs generalizing pos outRev with
  | nil =>
    simp [bytesStepRev, hPosLe]
  | cons b rest ih =>
    unfold bytesStepRev
    by_cases hpe : u64Lt pos endOff = true
    · simp only [hpe, ↓reduceIte]
      have hPosLtEnd : pos.toNat < endOff.toNat := by
        rw [u64Lt_eq_decide (by omega) hEndLt] at hpe
        exact of_decide_eq_true hpe
      have hIncNat : (pos + 1).toNat = pos.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hPos'Le : (pos + 1).toNat ≤ endOff.toNat := by omega
      by_cases hps : u64Lt pos startOff = true
      · simp only [hps, ↓reduceIte]
        have ⟨h1, h2⟩ := ih (pos + 1) hPos'Le outRev
        omega
      · simp only [hps, Bool.false_eq_true, ↓reduceIte]
        have ⟨h1, h2⟩ := ih (pos + 1) hPos'Le (b :: outRev)
        omega
    · simp [hpe, hPosLe]

/-- **Position monotonicity & `< 2^63` bound:** if `pos ≤ endOff < 2^63`, stepping any chunk
keeps `pos ≤ pos' ≤ endOff < 2^63` (zero wraparound across arbitrarily long streams). -/
theorem bytesStep_pos_le (startOff endOff pos : UInt64) (bs : List UInt8)
    (hEndLt : endOff.toNat < 2 ^ 63) (hPosLe : pos.toNat ≤ endOff.toNat) :
    let (_, pos') := bytesStepChunk startOff endOff pos bs
    pos.toNat ≤ pos'.toNat ∧ pos'.toNat ≤ endOff.toNat := by
  dsimp only
  unfold bytesStepChunk
  split
  · exact bytesStepRev_pos_le startOff endOff pos hEndLt hPosLe [] bs
  · exact ⟨Nat.le_refl _, hPosLe⟩

-- `AutoHints`-safe orientation: `bytesStepRev` on RHS!
private theorem bytesStepRev_outRev (startOff endOff pos : UInt64)
    (outRev bs : List UInt8) :
    (let r := bytesStepRev startOff endOff pos [] bs
     (outRev.reverse ++ r.1, r.2)) =
      bytesStepRev startOff endOff pos outRev bs := by
  induction bs generalizing pos outRev with
  | nil =>
    simp [bytesStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold bytesStepRev
    by_cases hpe : u64Lt pos endOff = true
    · simp only [hpe, ↓reduceIte]
      by_cases hps : u64Lt pos startOff = true
      · simp only [hps, ↓reduceIte]
        exact ih (pos + 1) outRev
      · simp only [hps, Bool.false_eq_true, ↓reduceIte]
        rw [← ih (pos + 1) (b :: outRev), ← ih (pos + 1) [b]]
        simp [List.reverse_cons, List.append_assoc]
    · simp [hpe, revAcc_eq]

-- `AutoHints`-safe orientation: `bytesStepRev` on RHS!
private theorem bytesStepRev_past_end (startOff endOff pos : UInt64)
    (outRev bs : List UInt8) (h : u64Lt pos endOff = false) :
    (outRev.reverse, pos) = bytesStepRev startOff endOff pos outRev bs := by
  cases bs <;> simp [bytesStepRev, h, revAcc_eq]

-- `AutoHints`-safe orientation: `bytesStepRev` on RHS!
private theorem bytesStepRev_append (startOff endOff pos : UInt64)
    (hse : u64Lt startOff endOff = true) (outRev bs1 bs2 : List UInt8) :
    let r1 := bytesStepRev startOff endOff pos outRev bs1
    let r2 := bytesStepChunk startOff endOff r1.2 bs2
    (r1.1 ++ r2.1, r2.2) = bytesStepRev startOff endOff pos outRev (bs1 ++ bs2) := by
  induction bs1 generalizing pos outRev with
  | nil =>
    simp only [List.nil_append, bytesStepRev, revAcc_eq, List.append_nil]
    by_cases hpe : u64Lt pos endOff = true
    · simp only [bytesStepChunk, hse, hpe, Bool.and_self, ↓reduceIte]
      exact bytesStepRev_outRev startOff endOff pos outRev bs2
    · have hpeF : u64Lt pos endOff = false := Bool.eq_false_iff.mpr hpe
      simp only [bytesStepChunk, hse, hpeF, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
      exact bytesStepRev_past_end startOff endOff pos outRev bs2 hpeF
  | cons b rest ih =>
    simp only [List.cons_append, bytesStepRev]
    by_cases hpe : u64Lt pos endOff = true
    · simp only [hpe, ↓reduceIte]
      by_cases hps : u64Lt pos startOff = true
      · simp only [hps, ↓reduceIte]
        exact ih (pos + 1) outRev
      · simp only [hps, Bool.false_eq_true, ↓reduceIte]
        exact ih (pos + 1) (b :: outRev)
    · have hpeF : u64Lt pos endOff = false := Bool.eq_false_iff.mpr hpe
      simp [bytesStepChunk, hse, hpeF, revAcc_eq]

/-- **Chunk-boundary invariance of streaming `bytesStepChunk`:** splitting a byte stream across
arbitrary chunk boundaries `bs1 ++ bs2` produces the exact same `(emittedBytes, pos)` as
processing `bs1 ++ bs2` in one step. -/
theorem bytesStep_append (startOff endOff pos : UInt64) (bs1 bs2 : List UInt8) :
    let (out1, pos1) := bytesStepChunk startOff endOff pos bs1
    let (out2, pos2) := bytesStepChunk startOff endOff pos1 bs2
    (out1 ++ out2, pos2) = bytesStepChunk startOff endOff pos (bs1 ++ bs2) := by
  by_cases hse : u64Lt startOff endOff = true
  · by_cases hpe : u64Lt pos endOff = true
    · unfold bytesStepChunk
      simp only [hse, hpe, Bool.and_self, ↓reduceIte]
      simpa [bytesStepChunk, hse] using bytesStepRev_append startOff endOff pos hse [] bs1 bs2
    · have hpeF : u64Lt pos endOff = false := Bool.eq_false_iff.mpr hpe
      simp [bytesStepChunk, hse, hpeF]
  · have hseF : u64Lt startOff endOff = false := Bool.eq_false_iff.mpr hse
    simp [bytesStepChunk, hseF]

/-- **End-to-end streaming chunk invariance:** streaming `bs1` then `bs2` from byte position
`0` produces the exact same output bytes as `bytesAll startOff len (bs1 ++ bs2)`. -/
theorem bytesAll_chunk_invariant (startOff len : UInt64) (bs1 bs2 : List UInt8) :
    let (out1, pos1) := bytesStepChunk startOff (startOff + len) 0 bs1
    let (out2, _) := bytesStepChunk startOff (startOff + len) pos1 bs2
    out1 ++ out2 = bytesAll startOff len (bs1 ++ bs2) :=
  congrArg Prod.fst (bytesStep_append startOff (startOff + len) 0 bs1 bs2)

/-- **Zero-length extraction:** requesting `len = 0` emits `[]` for any `startOff` and input. -/
theorem bytesAll_zero_len (startOff : UInt64) (bs : List UInt8) :
    bytesAll startOff 0 bs = [] := by
  unfold bytesAll bytesStepChunk
  have h0 : startOff + (0 : UInt64) = startOff := by
    apply UInt64.toNat_inj.mp
    have hlt : startOff.toNat < 2 ^ 64 := startOff.toBitVec.isLt
    rw [UInt64.toNat_add]
    have hz : (0 : UInt64).toNat = 0 := rfl
    rw [hz, Nat.add_zero, Nat.mod_eq_of_lt hlt]
  rw [h0, u64Lt_irrefl]
  rfl

-- `AutoHints`-safe orientation: `bytesStepRev` on RHS!
private theorem bytesStepRev_eq_extract (startOff endOff pos : UInt64)
    (hStartLeEnd : startOff.toNat ≤ endOff.toNat)
    (hEndLt : endOff.toNat < 2 ^ 63)
    (hPosLe : pos.toNat ≤ endOff.toNat)
    (outRev bs : List UInt8) :
    outRev.reverse ++
      (bs.drop (startOff.toNat - pos.toNat)).take (endOff.toNat - max startOff.toNat pos.toNat) =
      (bytesStepRev startOff endOff pos outRev bs).1 := by
  induction bs generalizing pos outRev with
  | nil =>
    simp [bytesStepRev, revAcc_eq]
  | cons b rest ih =>
    have hStartLt : startOff.toNat < 2 ^ 63 := by omega
    have hPosLt63 : pos.toNat < 2 ^ 63 := by omega
    unfold bytesStepRev
    by_cases hltEnd : pos.toNat < endOff.toNat
    · have hpeT : u64Lt pos endOff = true := by
        rw [u64Lt_eq_decide hPosLt63 hEndLt]; exact decide_eq_true hltEnd
      have hIncNat : (pos + 1).toNat = pos.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hPos'Le : (pos + 1).toNat ≤ endOff.toNat := by omega
      simp only [hpeT, ↓reduceIte]
      by_cases hltStart : pos.toNat < startOff.toNat
      · have hpsT : u64Lt pos startOff = true := by
          rw [u64Lt_eq_decide hPosLt63 hStartLt]; exact decide_eq_true hltStart
        simp only [hpsT, ↓reduceIte]
        have hih := ih (pos + 1) hPos'Le outRev
        rw [hIncNat] at hih
        have hdrop : (b :: rest).drop (startOff.toNat - pos.toNat) =
            rest.drop (startOff.toNat - (pos.toNat + 1)) := by
          have hsub : startOff.toNat - pos.toNat = (startOff.toNat - (pos.toNat + 1)) + 1 := by
            omega
          rw [hsub, List.drop_succ_cons]
        have hmax : max startOff.toNat pos.toNat = max startOff.toNat (pos.toNat + 1) := by
          omega
        rw [hdrop, hmax]
        exact hih
      · have hpsF : u64Lt pos startOff = false := by
          rw [u64Lt_eq_decide hPosLt63 hStartLt]; exact decide_eq_false hltStart
        simp only [hpsF, Bool.false_eq_true, ↓reduceIte]
        have hih := ih (pos + 1) hPos'Le (b :: outRev)
        rw [hIncNat] at hih
        have hd0 : startOff.toNat - pos.toNat = 0 := by omega
        have hd1 : startOff.toNat - (pos.toNat + 1) = 0 := by omega
        have htake : ((b :: rest).drop 0).take (endOff.toNat - max startOff.toNat pos.toNat) =
            b :: rest.take (endOff.toNat - max startOff.toNat (pos.toNat + 1)) := by
          have hsub : endOff.toNat - max startOff.toNat pos.toNat =
              (endOff.toNat - max startOff.toNat (pos.toNat + 1)) + 1 := by omega
          rw [List.drop_zero, hsub, List.take_succ_cons]
        rw [hd0, htake]
        rw [hd1, List.drop_zero] at hih
        simpa [List.reverse_cons, List.append_assoc] using hih
    · have hpeF : u64Lt pos endOff = false := by
        rw [u64Lt_eq_decide hPosLt63 hEndLt]; exact decide_eq_false hltEnd
      have htake0 : endOff.toNat - max startOff.toNat pos.toNat = 0 := by omega
      simp [hpeF, htake0, revAcc_eq]

/-- **Exact functional specification of `bytesAll`:** whenever `startOff + len < 2^63`,
streaming `bytesAll startOff len bs` produces the exact byte slice
`(bs.drop startOff.toNat).take len.toNat`. -/
theorem bytesAll_eq_extract (startOff len : UInt64) (bs : List UInt8)
    (h : startOff.toNat + len.toNat < 2 ^ 63) :
    bytesAll startOff len bs = (bs.drop startOff.toNat).take len.toNat := by
  by_cases hlen0 : len.toNat = 0
  · have hl0 : len = 0 := UInt64.toNat_inj.mp hlen0
    subst hl0
    rw [bytesAll_zero_len]
    simp
  · have hAddNat : (startOff + len).toNat = startOff.toNat + len.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hStartLt : startOff.toNat < 2 ^ 63 := by omega
    have hEndLt : (startOff + len).toNat < 2 ^ 63 := by omega
    have hseT : u64Lt startOff (startOff + len) = true := by
      rw [u64Lt_eq_decide hStartLt hEndLt, hAddNat]
      exact decide_eq_true (by omega)
    have h0eT : u64Lt 0 (startOff + len) = true := by
      rw [u64Lt_eq_decide (by decide) hEndLt, hAddNat]
      exact decide_eq_true (by have h0n : (0 : UInt64).toNat = 0 := rfl; omega)
    unfold bytesAll bytesStepChunk
    simp only [hseT, h0eT, Bool.and_self, ↓reduceIte]
    have hspec := bytesStepRev_eq_extract startOff (startOff + len) 0
      (by omega) hEndLt (by have h0n : (0 : UInt64).toNat = 0 := rfl; omega) [] bs
    have h0n : (0 : UInt64).toNat = 0 := rfl
    rw [h0n, hAddNat, Nat.sub_zero,
      show max startOff.toNat 0 = startOff.toNat by omega,
      show startOff.toNat + len.toNat - startOff.toNat = len.toNat by omega] at hspec
    simpa using hspec.symm

/-- **End-to-end parsed-config specification:** directly bridges the executed startup parser
`parseBytesRange` in `runStreamBytesPair` to `(bs.drop startOff.toNat).take (endOff.toNat - startOff.toNat)`
with zero unchecked bounds hypotheses. -/
theorem bytesAll_eq_extract_of_parsed {offStr lenStr : String} {startOff endOff : UInt64}
    (h : parseBytesRange offStr lenStr = some (startOff, endOff)) (bs : List UInt8) :
    (bytesStepChunk startOff endOff 0 bs).1 =
      (bs.drop startOff.toNat).take (endOff.toNat - startOff.toNat) := by
  rcases parseBytesRange_bounds h with ⟨len, _, _, rfl, hsum, hAddNat⟩
  have hsub : (startOff + len).toNat - startOff.toNat = len.toNat := by omega
  rw [hsub]
  exact bytesAll_eq_extract startOff len bs hsum

private theorem bytesStepRev_length_le_rem (startOff endOff pos : UInt64)
    (hEndLt : endOff.toNat < 2 ^ 63) (hPosLe : pos.toNat ≤ endOff.toNat)
    (outRev bs : List UInt8) :
    (bytesStepRev startOff endOff pos outRev bs).1.length ≤
      outRev.length + (endOff.toNat - pos.toNat) := by
  induction bs generalizing pos outRev with
  | nil =>
    simp [bytesStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold bytesStepRev
    by_cases hpe : u64Lt pos endOff = true
    · simp only [hpe, ↓reduceIte]
      have hPosLtEnd : pos.toNat < endOff.toNat := by
        rw [u64Lt_eq_decide (by omega) hEndLt] at hpe
        exact of_decide_eq_true hpe
      have hIncNat : (pos + 1).toNat = pos.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hPos'Le : (pos + 1).toNat ≤ endOff.toNat := by omega
      by_cases hps : u64Lt pos startOff = true
      · simp only [hps, ↓reduceIte]
        have hih := ih (pos + 1) hPos'Le outRev
        omega
      · simp only [hps, Bool.false_eq_true, ↓reduceIte]
        have hih := ih (pos + 1) hPos'Le (b :: outRev)
        simp only [List.length_cons] at hih
        omega
    · simp [hpe, revAcc_eq]

private theorem bytesStepRev_length_le_input (startOff endOff pos : UInt64)
    (outRev bs : List UInt8) :
    (bytesStepRev startOff endOff pos outRev bs).1.length ≤ outRev.length + bs.length := by
  induction bs generalizing pos outRev with
  | nil =>
    simp [bytesStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold bytesStepRev
    by_cases hpe : u64Lt pos endOff = true
    · simp only [hpe, ↓reduceIte]
      by_cases hps : u64Lt pos startOff = true
      · simp only [hps, ↓reduceIte]
        have hih := ih (pos + 1) outRev
        simp only [List.length_cons]
        omega
      · simp only [hps, Bool.false_eq_true, ↓reduceIte]
        have hih := ih (pos + 1) (b :: outRev)
        simp only [List.length_cons] at hih ⊢
        omega
    · simp only [hpe, Bool.false_eq_true, ↓reduceIte, revAcc_eq, List.append_nil,
        List.length_reverse, List.length_cons]
      omega

/-- **Unconditional output length bound (`≤ len`):** `bytesAll startOff len bs` never emits
more than `len.toNat` bytes for any `startOff`, `len`, and `bs`. -/
theorem bytesAll_length_le (startOff len : UInt64) (bs : List UInt8) :
    (bytesAll startOff len bs).length ≤ len.toNat := by
  by_cases hcond : (u64Lt startOff (startOff + len) && u64Lt 0 (startOff + len)) = true
  · rw [Bool.and_eq_true] at hcond
    rcases hcond with ⟨hse, h0e⟩
    have hLenBounds : 0 < len.toNat ∧ len.toNat < 2 ^ 63 := by
      have hsub := (u64Lt_true_iff_sub startOff (startOff + len)).mp hse
      rw [u64_add_sub_left] at hsub
      exact hsub
    have hEndBounds : 0 < (startOff + len).toNat ∧ (startOff + len).toNat < 2 ^ 63 := by
      have hsub := (u64Lt_true_iff_sub 0 (startOff + len)).mp h0e
      have hz : (startOff + len) - (0 : UInt64) = startOff + len := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ 0 (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))]
        exact Nat.sub_zero _
      rw [hz] at hsub
      exact hsub
    by_cases hnowrap : startOff.toNat + len.toNat < 2 ^ 64
    · have hAddNat : (startOff + len).toNat = startOff.toNat + len.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hnowrap]
      have hsum : startOff.toNat + len.toNat < 2 ^ 63 := by omega
      rw [bytesAll_eq_extract startOff len bs hsum, List.length_take]
      exact Nat.min_le_left _ _
    · have hStartLt64 : startOff.toNat < 2 ^ 64 := startOff.toBitVec.isLt
      have hAddNat : (startOff + len).toNat = startOff.toNat + len.toNat - 2 ^ 64 := by
        rw [UInt64.toNat_add]
        omega
      unfold bytesAll bytesStepChunk
      simp only [hse, h0e, Bool.and_self, ↓reduceIte]
      have hrem := bytesStepRev_length_le_rem startOff (startOff + len) 0
        hEndBounds.2 (by have h0n : (0 : UInt64).toNat = 0 := rfl; omega) [] bs
      have h0n : (0 : UInt64).toNat = 0 := rfl
      simp only [List.length_nil, h0n, Nat.zero_add, Nat.sub_zero] at hrem
      omega
  · unfold bytesAll bytesStepChunk
    simp [hcond]

/-- **Unconditional input length bound (`≤ bs.length`):** `bytesAll` never emits more bytes
than exist in the input stream. -/
theorem bytesAll_length_le_input (startOff len : UInt64) (bs : List UInt8) :
    (bytesAll startOff len bs).length ≤ bs.length := by
  unfold bytesAll bytesStepChunk
  split
  · simpa using bytesStepRev_length_le_input startOff (startOff + len) 0 [] bs
  · simp

/-! ### Actor Soundness Theorems (`runStreamBytesPair`) -/

/-- **Fail-closed startup (`runStreamBytesPair`):** exits immediately with `errInval` (`22`)
on any invalid `offStr` or `lenStr` (empty, non-digits, `≥ 2^63`), any sum overflow
`startOff + len ≥ 2^63`, any non-`.pair` `StreamConfig` (`.file`, `.pattern`), or any
non-`okCfg` startup event (`init`, `okWord`, `okObj`, `err`, `okReply`). -/
theorem runStreamBytesPair_rejects_bad_cfg :
    (∀ offStr lenStr info, parseU64StrBound63 offStr = none →
      runStreamBytesPair BytesState.init
        (StreamActorEvent.okCfg (StreamConfig.pair offStr lenStr) info) =
      StreamActorStep.exit errInval) ∧
    (∀ offStr lenStr info, parseU64StrBound63 lenStr = none →
      runStreamBytesPair BytesState.init
        (StreamActorEvent.okCfg (StreamConfig.pair offStr lenStr) info) =
      StreamActorStep.exit errInval) ∧
    (∀ offStr lenStr startOff len info,
      parseU64StrBound63 offStr = some startOff →
      parseU64StrBound63 lenStr = some len →
      2 ^ 63 ≤ startOff.toNat + len.toNat →
      runStreamBytesPair BytesState.init
        (StreamActorEvent.okCfg (StreamConfig.pair offStr lenStr) info) =
      StreamActorStep.exit errInval) ∧
    (∀ s info,
      runStreamBytesPair BytesState.init
        (StreamActorEvent.okCfg (StreamConfig.file s) info) =
      StreamActorStep.exit errInval ∧
      runStreamBytesPair BytesState.init
        (StreamActorEvent.okCfg (StreamConfig.pattern s) info) =
      StreamActorStep.exit errInval) ∧
    (∀ ev, (∀ cfg info, ev ≠ StreamActorEvent.okCfg cfg info) →
      runStreamBytesPair BytesState.init ev =
      StreamActorStep.exit errInval) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro offStr lenStr info h
    simp [runStreamBytesPair, parseBytesRange, h]
  · intro offStr lenStr info h
    cases ho : parseU64StrBound63 offStr <;> simp [runStreamBytesPair, parseBytesRange, ho, h]
  · intro offStr lenStr startOff len info ho hl hovf
    rw [runStreamBytesPair, parseBytesRange_overflow_none ho hl hovf]
  · intro s info
    exact ⟨rfl, rfl⟩
  · intro ev hne
    cases ev with
    | okCfg cfg info => exact absurd rfl (hne cfg info)
    | init => rfl
    | okWord _ => rfl
    | okObj _ _ => rfl
    | err _ => rfl
    | okReply _ _ => rfl

/-- **Zero-allocation fast drain at `endOff`:** whenever `u64Lt pos endOff = false` (in
particular whenever `pos = endOff`), incoming `StreamMsg.chunk` is ignored immediately via
`recv 0` with unchanged state and zero scanning/allocation. -/
theorem runStreamBytesPair_drain_at_end
    (startOff endOff pos outBytes outChunks seq info : UInt64) (data : ByteArray)
    (h : u64Lt pos endOff = false) :
    runStreamBytesPair (BytesState.waitIn startOff endOff pos outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq data) info) =
    StreamActorStep.recv 0
      (BytesState.waitIn startOff endOff pos outBytes outChunks) := by
  simp [runStreamBytesPair, h]

/-- **Zero-allocation fast drain on `len = 0` (`startOff = endOff`):** incoming
`StreamMsg.chunk` is ignored immediately via `recv 0` from byte `0` with unchanged state
and zero scanning/allocation. -/
theorem runStreamBytesPair_drain_zero_len
    (startOff pos outBytes outChunks seq info : UInt64) (data : ByteArray) :
    runStreamBytesPair (BytesState.waitIn startOff startOff pos outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq data) info) =
    StreamActorStep.recv 0
      (BytesState.waitIn startOff startOff pos outBytes outChunks) := by
  simp [runStreamBytesPair, u64Lt_irrefl]

/-- Upstream `StreamMsg.err e` is forwarded downstream on `ch1` and transitions to
`BytesState.afterErr e` (which logs `tag=709 (e, 0)` and exits `e`). -/
theorem runStreamBytesPair_err_propagates
    (startOff endOff pos outBytes outChunks e info : UInt64) :
    runStreamBytesPair (BytesState.waitIn startOff endOff pos outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.err e) info) =
    StreamActorStep.sendFrozen 1 (StreamMsg.err e) (BytesState.afterErr e) := rfl

/-- Downstream `EPIPE` / receive errors in `waitIn`, `sendPending`, and `afterEof` exit
immediately with `32`. -/
theorem runStreamBytesPair_epipe
    (startOff endOff pos : UInt64) (pending : List UInt8) (outBytes outChunks code : UInt64) :
    runStreamBytesPair (BytesState.waitIn startOff endOff pos outBytes outChunks)
      (StreamActorEvent.err code) = StreamActorStep.exit 32 ∧
    runStreamBytesPair (BytesState.sendPending startOff endOff pos pending outBytes outChunks)
      (StreamActorEvent.err code) = StreamActorStep.exit 32 ∧
    runStreamBytesPair (BytesState.afterEof outBytes outChunks)
      (StreamActorEvent.err code) = StreamActorStep.exit 32 :=
  ⟨rfl, rfl, rfl⟩

/-- **Bounded non-empty chunk invariant on the executed `runStreamBytesPair`:** every
`StreamMsg.chunk seq data` emitted by `runStreamBytesPair` (across all states and events,
including multi-chunk lazy slicing via `sendPending`) satisfies
`1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat` (`1..4093` bytes), guaranteeing class-57
slab safety and zero empty chunks. -/
theorem runStreamBytesPair_chunk_bounded (st : BytesState) (ev : StreamActorEvent)
    (ch seq : UInt64) (data : ByteArray) (next : BytesState)
    (h : runStreamBytesPair st ev =
      StreamActorStep.sendFrozen ch (StreamMsg.chunk seq data) next) :
    1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat := by
  have hCapPos : 0 < maxChunkBytes.toNat := by decide
  have hSliceBounds : ∀ (b : UInt8) (bs : List UInt8),
      1 ≤ (ByteArray.mk (splitBytesSlice maxChunkBytes (b :: bs)).1.toArray).size ∧
      (ByteArray.mk (splitBytesSlice maxChunkBytes (b :: bs)).1.toArray).size ≤
        maxChunkBytes.toNat := by
    intro b bs
    have hsz : (ByteArray.mk (splitBytesSlice maxChunkBytes (b :: bs)).1.toArray).size =
        (splitBytesSlice maxChunkBytes (b :: bs)).1.length := by
      simp [ByteArray.size]
    rw [hsz]
    refine ⟨?_, splitBytesSlice_fst_length_le maxChunkBytes (b :: bs)⟩
    have hne := splitBytesSlice_fst_ne_nil maxChunkBytes hCapPos (b :: bs) (List.cons_ne_nil _ _)
    cases hhd : (splitBytesSlice maxChunkBytes (b :: bs)).1 with
    | nil => exact absurd hhd hne
    | cons _ _ => simp
  cases st with
  | init =>
    cases ev with
    | okCfg cfg _ =>
      cases cfg with
      | pair offStr lenStr =>
        dsimp only [runStreamBytesPair] at h
        cases hr : parseBytesRange offStr lenStr <;> simp [hr] at h
      | file _ => simp [runStreamBytesPair] at h
      | pattern _ => simp [runStreamBytesPair] at h
    | _ => simp [runStreamBytesPair] at h
  | waitIn startOff endOff pos outBytes outChunks =>
    cases ev with
    | okObj msg _ =>
      cases msg with
      | chunk _ inData =>
        dsimp only [runStreamBytesPair] at h
        by_cases hact : (u64Lt startOff endOff && u64Lt pos endOff) = true
        · simp only [hact, ↓reduceIte] at h
          cases hout : (bytesStepChunk startOff endOff pos inData.data.toList).1 with
          | nil => simp [hout] at h
          | cons b bs =>
            simp only [hout] at h
            injection h with _ hmsg _
            injection hmsg with _ hdata
            subst hdata
            exact hSliceBounds b bs
        · simp [hact] at h
      | eof _ _ => simp [runStreamBytesPair] at h
      | err _ => simp [runStreamBytesPair] at h
    | _ => simp [runStreamBytesPair] at h
  | sendPending startOff endOff pos pending outBytes outChunks =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamBytesPair] at h
      cases pending with
      | nil => cases h
      | cons b bs =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hSliceBounds b bs
    | _ => simp [runStreamBytesPair] at h
  | afterEof _ _ =>
    cases ev <;> simp [runStreamBytesPair] at h
  | afterErr _ => simp [runStreamBytesPair] at h
  | done _ => simp [runStreamBytesPair] at h

end IxOS.Util.Bytes
