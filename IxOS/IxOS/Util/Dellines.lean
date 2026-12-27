import IxOS.Util.Common
import IxOS.Util.Lines

/-!
# `IxOS.Util.Dellines` — Pure-Ix O(1)-State Streaming Line-Range Deleter (`ix-dellines`)

Provides the 2-arg `StreamIn + StreamConfig.pair <start> <end> → StreamOut` transform
(`capStreamXformPair`) that deletes the inclusive 1-indexed line range `[startLine, endLine]`
across arbitrary 4,093-byte `PF_R` chunk boundaries in **strict O(1) persistent state** and
**strict O(N) time** — the exact byte-for-byte complement of `ix-lines` (`IxOS.Util.Lines`):

- **Carry-free O(1)-state streaming core (`dellinesStepChunk`, `dellinesAll`):**
  - Persistent cross-chunk state tracks only `(startLine endLine curLine : UInt64)` and
    `pastEnd : Bool` (starting at `curLine = 1`, `pastEnd = false`), with zero line buffering
    so arbitrarily long lines (`> 270 KB`) stream in constant memory.
  - Every byte `b` with `curLine < startLine` or `pastEnd = true` is kept immediately; every
    byte with `startLine ≤ curLine ≤ endLine` (when `pastEnd = false`) is dropped immediately.
  - On `\n` (`isNewlineByte b`): if `u64Eq curLine endLine` (or `u64Lt endLine (curLine + 1)`),
    sets `pastEnd = true` without incrementing `curLine` past `endLine` and appends the rest of
    the chunk immediately via tail-recursive `appRev`, handling every `1 ≤ startLine ≤ endLine < 2^63`
    including the exact boundary `endLine = 2^63 - 1` (`9223372036854775807`) with zero overflow.
- **Unbounded lazy chunk slicing (`IxOS.Util.splitBytesSlice maxChunkBytes`):**
  - Never uses `IxOS.Fs.splitChunks` (no 64-chunk truncation cap).
  - Skips empty output chunks and slices non-empty output lazily into `1..4,093B` slabs.
- **Fail-closed startup config parser (`parseDellinesRange`):**
  - Uses `IxOS.Util.parseU64StrBound63` (zero `NatLib`, guarantees `< 2^63`) and rejects
    non-`okCfg`, non-`.pair`, empty/non-digit/overflow `≥ 2^63`, `startLine = 0`, and
    `endLine < startLine` with `exit errInval` (`22`).
- **Machine-checked soundness theorems (standard Lean axioms only):**
  - `parseDellinesRange_bounds`
  - `dellinesStep_pastEnd`, `dellinesStep_length_le`, `dellinesAll_nil`, `dellinesAll_length_le`
  - `dellinesStep_append` & `dellinesAll_chunk_invariant` (arbitrary chunk-split invariance)
  - `dellines_lines_partition_exact`, `dellines_lines_partition_length`,
    `dellines_lines_partition_of_parsed`, `dellinesAll_delete_all`, `dellinesAll_past_eof`
    (exact complement conservation against `IxOS.Util.Lines.linesAll` for arbitrary `bs`!)
  - `runStreamDellinesPair_chunk_bounded` (`1 ≤ data.size ≤ maxChunkBytes.toNat` on every
    emitted `StreamMsg.chunk`)
  - `runStreamDellinesPair_rejects_bad_cfg`, `runStreamDellinesPair_epipe`,
    `runStreamDellinesPair_stream_err`, `runStreamDellinesPair_clean_eof`.
- **Actor ABI & log tags (`runStreamDellinesPair`):**
  - `DellinesState.init` is nullary constructor tag 0.
  - `ch0 = StreamIn`, `ch1 = StreamOut`.
  - Logs `tag=729 (outBytes, outChunks)` on clean `eof`, `tag=709 (errno, 0)` on `StreamMsg.err`,
    exits `errInval` (`22`) on invalid config/startup, and exits `32` (`EPIPE`) on downstream close.
-/

set_option autoImplicit false

namespace IxOS.Util.Dellines

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Fail-Closed 1-Indexed Range Parser (`1 ≤ startLine ≤ endLine < 2^63`, Zero `NatLib`) -/

/-- Parse `(startStr, endStr)` for `ix-dellines` using `IxOS.Util.parseU64StrBound63`
(guaranteeing `< 2^63`, zero `NatLib`). Fails closed (`none`) if either fails to parse,
`startLine = 0`, or `endLine < startLine`. -/
def parseDellinesRange (startStr endStr : String) : Option (UInt64 × UInt64) :=
  match parseU64StrBound63 startStr, parseU64StrBound63 endStr with
  | some startLine, some endLine =>
    if u64Eq startLine 0 || u64Lt endLine startLine then none
    else some (startLine, endLine)
  | _, _ => none

/-! ## 2. Carry-Free O(1)-State Streaming `dellines` Core -/

private def dellinesStepRev (startLine endLine curLine : UInt64)
    (outRev : List UInt8) : List UInt8 → List UInt8 × UInt64 × Bool
  | [] => (revAcc [] outRev, curLine, false)
  | b :: rest =>
    let outRev' := if u64Lt curLine startLine then b :: outRev else outRev
    if isNewlineByte b then
      if u64Eq curLine endLine then
        (appRev outRev' rest, curLine, true)
      else
        let curLine' := curLine + 1
        if u64Lt endLine curLine' then
          (appRev outRev' rest, curLine', true)
        else
          dellinesStepRev startLine endLine curLine' outRev' rest
    else
      dellinesStepRev startLine endLine curLine outRev' rest

/-- Tail-recursive O(1)-stack, carry-free streaming 1-indexed inclusive line-range deleter
(`ix-dellines`): consumes `chunk` starting at cursor `(curLine, pastEnd)`, returning
`(emittedBytes, newCurLine, newPastEnd)`.
- Once `pastEnd = true` (or `endLine < startLine` or `endLine < curLine`), returns
  `(chunk, curLine, true)` immediately in O(1) time without scanning.
- Keeps every byte on lines `< startLine` and `> endLine`, dropping every byte on
  `[startLine, endLine]` without buffering lines across chunks. -/
def dellinesStepChunk (startLine endLine curLine : UInt64) (pastEnd : Bool)
    (chunk : List UInt8) : List UInt8 × UInt64 × Bool :=
  if pastEnd || u64Lt endLine startLine || u64Lt endLine curLine then
    (chunk, curLine, true)
  else
    dellinesStepRev startLine endLine curLine [] chunk

/-- Single-pass full-stream 1-indexed inclusive line-range deleter (`ix-dellines`). -/
def dellinesAll (startLine endLine : UInt64) (bs : List UInt8) : List UInt8 :=
  (dellinesStepChunk startLine endLine 1 false bs).1

/-! ## 3. Pure-Ix O(1)-State Streaming Actor State Machine & Driver (`runStreamDellinesPair`) -/

/-- State machine for `runStreamDellinesPair` (`init` is nullary constructor tag 0; persistent
`waitIn` state is strictly O(1) words with zero cross-chunk line buffering). -/
inductive DellinesState where
  | init
  | waitIn      (startLine endLine curLine : UInt64) (pastEnd : Bool)
                (outBytes outChunks : UInt64)
  | sendPending (startLine endLine curLine : UInt64) (pastEnd : Bool)
                (pending : List UInt8) (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **O(1)-State Streaming Line-Range Deleter** actor driver
(`ix-dellines`, `capStreamXformPair`):
- Starts on `okCfg (StreamConfig.pair startStr endStr) _`, validates `1 ≤ startLine ≤ endLine < 2^63`
  via `parseDellinesRange` (`parseU64StrBound63`), and exits fail-closed with `errInval` (`22`)
  on non-`okCfg`, non-`.pair`, unparseable/overflowed bounds, `startLine = 0`, or `endLine < startLine`.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Runs carry-free `dellinesStepChunk` across incoming chunks, skips empty output chunks, and
  lazily slices non-empty output into `1..4,093B` slabs via `IxOS.Util.splitBytesSlice maxChunkBytes`.
- Logs `tag=729 (outBytes, outChunks)` on clean `eof`, `tag=709 (errno, 0)` on `StreamMsg.err`,
  and exits `32` (`EPIPE`) on downstream close. -/
def runStreamDellinesPair (st : DellinesState) (ev : StreamActorEvent) :
    StreamActorStep DellinesState :=
  match st with
  | DellinesState.init =>
    match ev with
    | StreamActorEvent.okCfg (StreamConfig.pair startStr endStr) _ =>
      match parseDellinesRange startStr endStr with
      | some (startLine, endLine) =>
        StreamActorStep.recv 0 (DellinesState.waitIn startLine endLine 1 false 0 0)
      | none => StreamActorStep.exit errInval
    | _ => StreamActorStep.exit errInval
  | DellinesState.waitIn startLine endLine curLine pastEnd outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        let (outList, curLine', pastEnd') :=
          dellinesStepChunk startLine endLine curLine pastEnd data.data.toList
        match outList with
        | [] =>
          StreamActorStep.recv 0
            (DellinesState.waitIn startLine endLine curLine' pastEnd' outBytes outChunks)
        | b :: bs =>
          let (firstList, rest) := splitBytesSlice maxChunkBytes (b :: bs)
          let first := ByteArray.mk firstList.toArray
          let n := byteArrayLenU64 first
          StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks first)
            (DellinesState.sendPending startLine endLine curLine' pastEnd' rest
              (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (DellinesState.afterEof outBytes outChunks)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (DellinesState.afterErr e)
    | _ => StreamActorStep.exit 32
  | DellinesState.sendPending startLine endLine curLine pastEnd pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0
          (DellinesState.waitIn startLine endLine curLine pastEnd outBytes outChunks)
      | b :: bs =>
        let (nextList, rest) := splitBytesSlice maxChunkBytes (b :: bs)
        let nextChunk := ByteArray.mk nextList.toArray
        let n := byteArrayLenU64 nextChunk
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks nextChunk)
          (DellinesState.sendPending startLine endLine curLine pastEnd rest
            (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | DellinesState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 729 outBytes outChunks (DellinesState.done 0)
    | _ => StreamActorStep.exit 32
  | DellinesState.afterErr e =>
    StreamActorStep.log 709 e 0 (DellinesState.done e)
  | DellinesState.done code =>
    StreamActorStep.exit code

/-! ## 4. Machine-Checked Soundness Proofs -/

private theorem decide_eq_u64Eq (a b : UInt64) : decide (a = b) = u64Eq a b := by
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

private theorem u64Lt_succ_self (x : UInt64) (hx : x.toNat < 2 ^ 63) :
    u64Lt x (x + 1) = true := by
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have hinc : (x + 1).toNat = x.toNat + 1 := by
    rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
  have hle : x ≤ x + 1 := UInt64.le_iff_toNat_le.mpr (by omega)
  have hsub : ((x + 1) - x).toNat = 1 := by
    rw [UInt64.toNat_sub_of_le (x + 1) x hle, hinc]
    omega
  have hshrNat : (((x + 1) - x) >>> (63 : UInt64)).toNat = 0 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
      hsub, Nat.shiftRight_eq_div_pow]
  have hshr0 : ((x + 1) - x) >>> (63 : UInt64) = 0 := UInt64.toNat_inj.mp hshrNat
  have hne : x ≠ x + 1 := fun heq => by
    have := congrArg UInt64.toNat heq
    omega
  unfold u64Lt
  rw [← decide_eq_u64Eq, ← decide_eq_u64Eq, hshr0]
  simp [hne]

/-- **Strict range-parser soundness:** every accepted `(startLine, endLine)` from
`parseDellinesRange` satisfies `1 ≤ startLine ≤ endLine < 2^63` with zero wraparound. -/
theorem parseDellinesRange_bounds {startStr endStr : String} {startLine endLine : UInt64}
    (h : parseDellinesRange startStr endStr = some (startLine, endLine)) :
    1 ≤ startLine.toNat ∧ startLine.toNat ≤ endLine.toNat ∧ endLine.toNat < 2 ^ 63 := by
  unfold parseDellinesRange at h
  cases hs : parseU64StrBound63 startStr with
  | none => simp [hs] at h
  | some s =>
    cases he : parseU64StrBound63 endStr with
    | none => simp [hs, he] at h
    | some e =>
      simp only [hs, he] at h
      have hsLt : s.toNat < 2 ^ 63 := parseU64Bound63_lt _ s hs
      have heLt : e.toNat < 2 ^ 63 := parseU64Bound63_lt _ e he
      rw [← decide_eq_u64Eq, u64Lt_eq_decide heLt hsLt] at h
      by_cases hbad : (decide (s = 0) || decide (e.toNat < s.toNat)) = true
      · simp [hbad] at h
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hnz : s ≠ 0 := by
          intro h0
          apply hbad
          simp [h0]
        have hpos : 1 ≤ s.toNat := by
          by_cases h0 : s.toNat = 0
          · exact absurd (UInt64.toNat_inj.mp h0) hnz
          · omega
        have hle : s.toNat ≤ e.toNat := by
          by_cases hlt : e.toNat < s.toNat
          · exfalso
            apply hbad
            simp [hlt]
          · omega
        exact ⟨hpos, hle, heLt⟩

/-! ### Streaming `dellinesStepChunk` & `dellinesAll` Core Theorems -/

/-- Once `pastEnd = true`, `dellinesStepChunk` passes every byte through verbatim in O(1) time. -/
theorem dellinesStep_pastEnd (startLine endLine curLine : UInt64) (chunk : List UInt8) :
    dellinesStepChunk startLine endLine curLine true chunk = (chunk, curLine, true) := by
  simp [dellinesStepChunk]

private theorem dellinesStepRev_length_le (startLine endLine curLine : UInt64)
    (outRev chunk : List UInt8) :
    (dellinesStepRev startLine endLine curLine outRev chunk).1.length ≤
      outRev.length + chunk.length := by
  induction chunk generalizing curLine outRev with
  | nil =>
    simp [dellinesStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold dellinesStepRev
    dsimp only
    have hOutLe : (if u64Lt curLine startLine = true then b :: outRev else outRev).length ≤
        outRev.length + 1 := by
      split <;> simp
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      by_cases heq : u64Eq curLine endLine = true
      · simp only [heq, ↓reduceIte, appRev_eq, List.length_append, List.length_reverse,
          List.length_cons]
        omega
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : u64Lt endLine (curLine + 1) = true
        · simp only [hlt, ↓reduceIte, appRev_eq, List.length_append, List.length_reverse,
            List.length_cons]
          omega
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
          have hrec := ih (curLine + 1)
            (if u64Lt curLine startLine = true then b :: outRev else outRev)
          simp only [List.length_cons]
          omega
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih curLine
        (if u64Lt curLine startLine = true then b :: outRev else outRev)
      simp only [List.length_cons]
      omega

/-- **Per-chunk output length bound:** `dellinesStepChunk` never emits more bytes than its
incoming `chunk` (so every normal `≤ 4,093B` `PF_R` slab fits in a single output slab). -/
theorem dellinesStep_length_le (startLine endLine curLine : UInt64) (pastEnd : Bool)
    (chunk : List UInt8) :
    (dellinesStepChunk startLine endLine curLine pastEnd chunk).1.length ≤ chunk.length := by
  unfold dellinesStepChunk
  split
  · exact Nat.le_refl _
  · simpa using dellinesStepRev_length_le startLine endLine curLine [] chunk

/-- Empty input always emits `[]` for any `(startLine, endLine)`. -/
theorem dellinesAll_nil (startLine endLine : UInt64) :
    dellinesAll startLine endLine [] = [] := by
  unfold dellinesAll dellinesStepChunk
  split
  · rfl
  · simp [dellinesStepRev, revAcc_eq]

/-- **Length bound:** `dellinesAll startLine endLine bs` never exceeds the input byte length. -/
theorem dellinesAll_length_le (startLine endLine : UInt64) (bs : List UInt8) :
    (dellinesAll startLine endLine bs).length ≤ bs.length :=
  dellinesStep_length_le startLine endLine 1 false bs

private theorem dellinesStepRev_outRev (startLine endLine curLine : UInt64)
    (outRev chunk : List UInt8) :
    (let r := dellinesStepRev startLine endLine curLine [] chunk
     (outRev.reverse ++ r.1, r.2)) =
      dellinesStepRev startLine endLine curLine outRev chunk := by
  induction chunk generalizing curLine outRev with
  | nil =>
    simp [dellinesStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold dellinesStepRev
    dsimp only
    by_cases hltStart : u64Lt curLine startLine = true
    · simp only [hltStart, ↓reduceIte]
      by_cases hnl : isNewlineByte b = true
      · simp only [hnl, ↓reduceIte]
        by_cases heq : u64Eq curLine endLine = true
        · simp [heq, appRev_eq, List.reverse_cons, List.append_assoc]
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]
          by_cases hgt : u64Lt endLine (curLine + 1) = true
          · simp [hgt, appRev_eq, List.reverse_cons, List.append_assoc]
          · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
            rw [← ih (curLine + 1) (b :: outRev), ← ih (curLine + 1) [b]]
            simp [List.reverse_cons, List.append_assoc]
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        rw [← ih curLine (b :: outRev), ← ih curLine [b]]
        simp [List.reverse_cons, List.append_assoc]
    · simp only [hltStart, Bool.false_eq_true, ↓reduceIte]
      by_cases hnl : isNewlineByte b = true
      · simp only [hnl, ↓reduceIte]
        by_cases heq : u64Eq curLine endLine = true
        · simp [heq, appRev_eq]
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]
          by_cases hgt : u64Lt endLine (curLine + 1) = true
          · simp [hgt, appRev_eq]
          · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
            exact ih (curLine + 1) outRev
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        exact ih curLine outRev

private theorem dellinesStepRev_append (startLine endLine curLine : UInt64)
    (hge : u64Lt endLine startLine = false)
    (hle : u64Lt endLine curLine = false)
    (outRev c1 c2 : List UInt8) :
    let r1 := dellinesStepRev startLine endLine curLine outRev c1
    let r2 := dellinesStepChunk startLine endLine r1.2.1 r1.2.2 c2
    (r1.1 ++ r2.1, r2.2) =
      dellinesStepRev startLine endLine curLine outRev (c1 ++ c2) := by
  induction c1 generalizing curLine outRev with
  | nil =>
    simp only [List.nil_append, dellinesStepRev, revAcc_eq, List.append_nil,
      dellinesStepChunk, hge, hle, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact dellinesStepRev_outRev startLine endLine curLine outRev c2
  | cons b rest ih =>
    simp only [List.cons_append, dellinesStepRev]
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      by_cases heq : u64Eq curLine endLine = true
      · simp [heq, dellinesStep_pastEnd, appRev_eq, List.append_assoc]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        by_cases hgt : u64Lt endLine (curLine + 1) = true
        · simp [hgt, dellinesStep_pastEnd, appRev_eq, List.append_assoc]
        · have hgtF : u64Lt endLine (curLine + 1) = false := Bool.eq_false_iff.mpr hgt
          simp only [hgtF, Bool.false_eq_true, ↓reduceIte]
          exact ih (curLine + 1) hgtF
            (if u64Lt curLine startLine = true then b :: outRev else outRev)
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      exact ih curLine hle
        (if u64Lt curLine startLine = true then b :: outRev else outRev)

/-- **Chunk-boundary invariance of streaming `ix-dellines`:** splitting a byte stream across
arbitrary chunk boundaries `c1 ++ c2` (such as 4,093-byte `PF_R` slabs or 1-byte chunks)
produces the exact same `(emittedBytes, curLine, pastEnd)` as stepping over `c1 ++ c2` at once. -/
theorem dellinesStep_append (startLine endLine curLine : UInt64) (pastEnd : Bool)
    (c1 c2 : List UInt8) :
    let (out1, cur1, past1) := dellinesStepChunk startLine endLine curLine pastEnd c1
    let (out2, cur2, past2) := dellinesStepChunk startLine endLine cur1 past1 c2
    (out1 ++ out2, cur2, past2) =
      dellinesStepChunk startLine endLine curLine pastEnd (c1 ++ c2) := by
  by_cases hfast : (pastEnd || u64Lt endLine startLine || u64Lt endLine curLine) = true
  · simp [dellinesStepChunk, hfast]
  · have hpF : pastEnd = false := by
      cases pastEnd
      · rfl
      · simp at hfast
    have hgeF : u64Lt endLine startLine = false := by
      cases h : u64Lt endLine startLine
      · rfl
      · simp [h] at hfast
    have hleF : u64Lt endLine curLine = false := by
      cases h : u64Lt endLine curLine
      · rfl
      · simp [h] at hfast
    subst hpF
    unfold dellinesStepChunk
    simp only [hgeF, hleF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simpa [dellinesStepChunk, hgeF] using
      dellinesStepRev_append startLine endLine curLine hgeF hleF [] c1 c2

/-- **End-to-end 2-chunk streaming `ix-dellines` equivalence:** streaming `c1` then `c2`
produces the exact same bytes as `dellinesAll startLine endLine (c1 ++ c2)`. -/
theorem dellinesAll_chunk_invariant (startLine endLine : UInt64) (c1 c2 : List UInt8) :
    let (out1, cur1, past1) := dellinesStepChunk startLine endLine 1 false c1
    let (out2, _, _) := dellinesStepChunk startLine endLine cur1 past1 c2
    out1 ++ out2 = dellinesAll startLine endLine (c1 ++ c2) := by
  exact congrArg Prod.fst (dellinesStep_append startLine endLine 1 false c1 c2)

/-! ### Exact Complement Partition Against `IxOS.Util.Lines.linesAll` -/

private theorem linesStepChunk_singleton (s e k : UInt64) (b : UInt8) :
    IxOS.Util.Lines.linesStepChunk s e k [b] =
      if u64Eq k 0 || u64Lt e s || u64Lt e k then ([], k)
      else if u64Eq k 0 || u64Lt e k then ([], k)
      else if u64Lt k s then
        if isNewlineByte b then
          if u64Eq k e then ([], 0)
          else if u64Lt e (k + 1) then ([], 0) else ([], k + 1)
        else ([], k)
      else
        if isNewlineByte b then
          if u64Eq k e then ([b], 0)
          else if u64Lt e (k + 1) then ([b], 0) else ([b], k + 1)
        else ([b], k) := rfl

private theorem dellinesStepChunk_singleton (s e k : UInt64) (p : Bool) (b : UInt8) :
    dellinesStepChunk s e k p [b] =
      if p || u64Lt e s || u64Lt e k then ([b], k, true)
      else
        let out := if u64Lt k s then [b] else []
        if isNewlineByte b then
          if u64Eq k e then (out, k, true)
          else if u64Lt e (k + 1) then (out, k + 1, true)
          else (out, k + 1, false)
        else (out, k, false) := by
  unfold dellinesStepChunk
  split
  · rfl
  · unfold dellinesStepRev
    cases u64Lt k s <;> cases isNewlineByte b <;>
      simp [dellinesStepRev, revAcc_eq, appRev_eq]

private theorem linesStepChunk_nil (s e k : UInt64) :
    IxOS.Util.Lines.linesStepChunk s e k [] = ([], k) := by
  unfold IxOS.Util.Lines.linesStepChunk
  split <;> rfl

private theorem dellinesStepChunk_nil_fst (s e k : UInt64) (p : Bool) :
    (dellinesStepChunk s e k p []).1 = [] := by
  unfold dellinesStepChunk
  split
  · rfl
  · simp [dellinesStepRev, revAcc_eq]

private theorem dellines_lines_from_in_range
    (startLine endLine lineNo curLine : UInt64) (pastEnd : Bool) (bs : List UInt8)
    (hs : startLine.toNat < 2 ^ 63)
    (he : endLine.toNat < 2 ^ 63)
    (hse : startLine.toNat ≤ endLine.toNat)
    (hStartPos : 1 ≤ startLine.toNat)
    (hinv : (pastEnd = true ∧ (lineNo = 0 ∨ u64Lt endLine lineNo = true)) ∨
      (pastEnd = false ∧ lineNo = curLine ∧
        startLine.toNat ≤ curLine.toNat ∧ curLine.toNat ≤ endLine.toNat)) :
    (IxOS.Util.Lines.linesStepChunk startLine endLine lineNo bs).1 ++
      (dellinesStepChunk startLine endLine curLine pastEnd bs).1 = bs := by
  induction bs generalizing lineNo curLine pastEnd with
  | nil =>
    rw [linesStepChunk_nil, dellinesStepChunk_nil_fst]
    rfl
  | cons b rest ih =>
    rcases hinv with ⟨hpT, hPastL⟩ | ⟨hpF, rfl, hgeS, hleE⟩
    · subst hpT
      rcases hPastL with rfl | hLt
      · rw [IxOS.Util.Lines.linesStepChunk_done, dellinesStep_pastEnd]; rfl
      · rw [IxOS.Util.Lines.linesStepChunk_past_end startLine endLine lineNo (b :: rest) hLt,
          dellinesStep_pastEnd]
        rfl
    · subst hpF
      have hgeF : u64Lt endLine startLine = false := by
        rw [u64Lt_eq_decide he hs]; exact decide_eq_false (by omega)
      have hkLt : lineNo.toNat < 2 ^ 63 := by omega
      have hk0F : u64Eq lineNo 0 = false := by
        rw [← decide_eq_u64Eq]
        have hne : lineNo ≠ 0 := fun hz => by subst hz; simp at hgeS; omega
        simp [hne]
      have hleF : u64Lt endLine lineNo = false := by
        rw [u64Lt_eq_decide he hkLt]; exact decide_eq_false (by omega)
      have hltSF : u64Lt lineNo startLine = false := by
        rw [u64Lt_eq_decide hkLt hs]; exact decide_eq_false (by omega)
      have hLapp := IxOS.Util.Lines.linesStepChunk_append startLine endLine lineNo [b] rest
      have hDapp := dellinesStep_append startLine endLine lineNo false [b] rest
      have hL1 := linesStepChunk_singleton startLine endLine lineNo b
      simp only [hk0F, hgeF, hleF, hltSF, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hL1
      have hD1 := dellinesStepChunk_singleton startLine endLine lineNo false b
      simp only [hgeF, hleF, hltSF, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hD1
      rw [hL1] at hLapp
      rw [hD1] at hDapp
      by_cases hnl : isNewlineByte b = true
      · simp only [hnl, ↓reduceIte] at hLapp hDapp
        by_cases heqE : lineNo = endLine
        · subst heqE
          have heqT : u64Eq lineNo lineNo = true := by rw [← decide_eq_u64Eq]; simp
          simp only [heqT, ↓reduceIte] at hLapp hDapp
          have hLfst : [b] ++ (IxOS.Util.Lines.linesStepChunk startLine lineNo 0 rest).1 =
              (IxOS.Util.Lines.linesStepChunk startLine lineNo lineNo (b :: rest)).1 :=
            congrArg Prod.fst hLapp
          have hDfst : [] ++ (dellinesStepChunk startLine lineNo lineNo true rest).1 =
              (dellinesStepChunk startLine lineNo lineNo false (b :: rest)).1 :=
            congrArg Prod.fst hDapp
          rw [← hLfst, ← hDfst]
          have hRest := ih 0 lineNo true (Or.inl ⟨rfl, Or.inl rfl⟩)
          simpa using congrArg (List.cons b) hRest
        · have heqF : u64Eq lineNo endLine = false := by
            rw [← decide_eq_u64Eq]; exact decide_eq_false heqE
          have hltE : lineNo.toNat < endLine.toNat := by
            have hneNat : lineNo.toNat ≠ endLine.toNat := fun h => heqE (UInt64.toNat_inj.mp h)
            omega
          have hinc : (lineNo + 1).toNat = lineNo.toNat + 1 := by
            rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hleNext : (lineNo + 1).toNat ≤ endLine.toNat := by omega
          have hNextLt : (lineNo + 1).toNat < 2 ^ 63 := by omega
          have hgtF : u64Lt endLine (lineNo + 1) = false := by
            rw [u64Lt_eq_decide he hNextLt]; exact decide_eq_false (by omega)
          simp only [heqF, hgtF, Bool.false_eq_true, ↓reduceIte] at hLapp hDapp
          have hLfst : [b] ++ (IxOS.Util.Lines.linesStepChunk startLine endLine (lineNo + 1) rest).1 =
              (IxOS.Util.Lines.linesStepChunk startLine endLine lineNo (b :: rest)).1 :=
            congrArg Prod.fst hLapp
          have hDfst : [] ++ (dellinesStepChunk startLine endLine (lineNo + 1) false rest).1 =
              (dellinesStepChunk startLine endLine lineNo false (b :: rest)).1 :=
            congrArg Prod.fst hDapp
          rw [← hLfst, ← hDfst]
          have hRest := ih (lineNo + 1) (lineNo + 1) false
            (Or.inr ⟨rfl, rfl, by omega, hleNext⟩)
          simpa using congrArg (List.cons b) hRest
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hLapp hDapp
        have hLfst : [b] ++ (IxOS.Util.Lines.linesStepChunk startLine endLine lineNo rest).1 =
            (IxOS.Util.Lines.linesStepChunk startLine endLine lineNo (b :: rest)).1 :=
          congrArg Prod.fst hLapp
        have hDfst : [] ++ (dellinesStepChunk startLine endLine lineNo false rest).1 =
            (dellinesStepChunk startLine endLine lineNo false (b :: rest)).1 :=
          congrArg Prod.fst hDapp
        rw [← hLfst, ← hDfst]
        have hRest := ih lineNo lineNo false (Or.inr ⟨rfl, rfl, hgeS, hleE⟩)
        simpa using congrArg (List.cons b) hRest

private theorem dellines_lines_partition_step
    (startLine endLine curLine : UInt64) (bs : List UInt8)
    (hs : startLine.toNat < 2 ^ 63)
    (he : endLine.toNat < 2 ^ 63)
    (hStartPos : 1 ≤ startLine.toNat)
    (hCurPos : 1 ≤ curLine.toNat)
    (hse : startLine.toNat ≤ endLine.toNat)
    (hleE : curLine.toNat ≤ endLine.toNat) :
    ∃ pre suf,
      (dellinesStepChunk startLine endLine curLine false bs).1 = pre ++ suf ∧
      pre ++ (IxOS.Util.Lines.linesStepChunk startLine endLine curLine bs).1 ++ suf = bs := by
  induction bs generalizing curLine with
  | nil =>
    refine ⟨[], [], ?_, ?_⟩
    · rw [dellinesStepChunk_nil_fst]; rfl
    · rw [linesStepChunk_nil]; rfl
  | cons b rest ih =>
    by_cases hltS : curLine.toNat < startLine.toNat
    · have hkLt : curLine.toNat < 2 ^ 63 := by omega
      have hk0F : u64Eq curLine 0 = false := by
        rw [← decide_eq_u64Eq]
        have hne : curLine ≠ 0 := fun hz => by subst hz; simp at hCurPos
        simp [hne]
      have hgeF : u64Lt endLine startLine = false := by
        rw [u64Lt_eq_decide he hs]; exact decide_eq_false (by omega)
      have hleF : u64Lt endLine curLine = false := by
        rw [u64Lt_eq_decide he hkLt]; exact decide_eq_false (by omega)
      have hltST : u64Lt curLine startLine = true := by
        rw [u64Lt_eq_decide hkLt hs]; exact decide_eq_true hltS
      have hLapp := IxOS.Util.Lines.linesStepChunk_append startLine endLine curLine [b] rest
      have hDapp := dellinesStep_append startLine endLine curLine false [b] rest
      have hL1 := linesStepChunk_singleton startLine endLine curLine b
      simp only [hk0F, hgeF, hleF, hltST, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hL1
      have hD1 := dellinesStepChunk_singleton startLine endLine curLine false b
      simp only [hgeF, hleF, hltST, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hD1
      rw [hL1] at hLapp
      rw [hD1] at hDapp
      by_cases hnl : isNewlineByte b = true
      · have hneE : curLine ≠ endLine := fun h => by
          have := congrArg UInt64.toNat h; omega
        have heqF : u64Eq curLine endLine = false := by
          rw [← decide_eq_u64Eq]; exact decide_eq_false hneE
        have hinc : (curLine + 1).toNat = curLine.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hleNext : (curLine + 1).toNat ≤ endLine.toNat := by omega
        have hNextLt : (curLine + 1).toNat < 2 ^ 63 := by omega
        have hgtF : u64Lt endLine (curLine + 1) = false := by
          rw [u64Lt_eq_decide he hNextLt]; exact decide_eq_false (by omega)
        simp only [hnl, heqF, hgtF, Bool.false_eq_true, ↓reduceIte] at hLapp hDapp
        have hLfst : [] ++ (IxOS.Util.Lines.linesStepChunk startLine endLine (curLine + 1) rest).1 =
            (IxOS.Util.Lines.linesStepChunk startLine endLine curLine (b :: rest)).1 :=
          congrArg Prod.fst hLapp
        have hDfst : [b] ++ (dellinesStepChunk startLine endLine (curLine + 1) false rest).1 =
            (dellinesStepChunk startLine endLine curLine false (b :: rest)).1 :=
          congrArg Prod.fst hDapp
        obtain ⟨pre, suf, hDrest, hLrest⟩ := ih (curLine + 1) (by omega) hleNext
        refine ⟨b :: pre, suf, ?_, ?_⟩
        · rw [← hDfst]
          simpa using congrArg (List.cons b) hDrest
        · rw [← hLfst]
          simpa using congrArg (List.cons b) hLrest
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hLapp hDapp
        have hLfst : [] ++ (IxOS.Util.Lines.linesStepChunk startLine endLine curLine rest).1 =
            (IxOS.Util.Lines.linesStepChunk startLine endLine curLine (b :: rest)).1 :=
          congrArg Prod.fst hLapp
        have hDfst : [b] ++ (dellinesStepChunk startLine endLine curLine false rest).1 =
            (dellinesStepChunk startLine endLine curLine false (b :: rest)).1 :=
          congrArg Prod.fst hDapp
        obtain ⟨pre, suf, hDrest, hLrest⟩ := ih curLine hCurPos hleE
        refine ⟨b :: pre, suf, ?_, ?_⟩
        · rw [← hDfst]
          simpa using congrArg (List.cons b) hDrest
        · rw [← hLfst]
          simpa using congrArg (List.cons b) hLrest
    · refine ⟨[], (dellinesStepChunk startLine endLine curLine false (b :: rest)).1, rfl, ?_⟩
      simpa using dellines_lines_from_in_range startLine endLine curLine curLine false (b :: rest)
        hs he hse hStartPos (Or.inr ⟨rfl, rfl, by omega, hleE⟩)

/-- **Exact byte-for-byte 3-way partition against `IxOS.Util.Lines.linesAll`:** for every
`1 ≤ startLine ≤ endLine < 2^63` and **arbitrary** `bs : List UInt8` (including `endLine = 2^63 - 1`
and arbitrarily long streams), `bs` decomposes as `pre ++ mid ++ suf` where `ix-lines` emits
`mid` and `ix-dellines` emits `pre ++ suf`. -/
theorem dellines_lines_partition_exact (startLine endLine : UInt64) (bs : List UInt8)
    (hStartPos : 1 ≤ startLine.toNat)
    (hLe : startLine.toNat ≤ endLine.toNat)
    (hEndLt : endLine.toNat < 2 ^ 63) :
    ∃ pre suf,
      dellinesAll startLine endLine bs = pre ++ suf ∧
      pre ++ IxOS.Util.Lines.linesAll startLine endLine bs ++ suf = bs := by
  have hsLt : startLine.toNat < 2 ^ 63 := by omega
  have h1pos : 1 ≤ (1 : UInt64).toNat := by decide
  have h1le : (1 : UInt64).toNat ≤ endLine.toNat := by
    have h1n : (1 : UInt64).toNat = 1 := rfl
    omega
  exact dellines_lines_partition_step startLine endLine 1 bs hsLt hEndLt hStartPos h1pos hLe h1le

/-- **Exact complement conservation against `ix-lines` (`IxOS.Util.Lines.linesAll`):** for every
`1 ≤ startLine ≤ endLine < 2^63` and **arbitrary** `bs : List UInt8`, the byte lengths of
`ix-lines` and `ix-dellines` sum to the exact input byte length `bs.length`. -/
theorem dellines_lines_partition_length (startLine endLine : UInt64) (bs : List UInt8)
    (hStartPos : 1 ≤ startLine.toNat)
    (hLe : startLine.toNat ≤ endLine.toNat)
    (hEndLt : endLine.toNat < 2 ^ 63) :
    (IxOS.Util.Lines.linesAll startLine endLine bs).length +
      (dellinesAll startLine endLine bs).length = bs.length := by
  obtain ⟨pre, suf, hDel, hAll⟩ :=
    dellines_lines_partition_exact startLine endLine bs hStartPos hLe hEndLt
  have hLenAll := congrArg List.length hAll
  have hLenDel := congrArg List.length hDel
  simp only [List.length_append] at hLenAll hLenDel
  omega

/-- **End-to-end parsed-config partition conservation:** directly bridges the executed startup
parser `parseDellinesRange` in `runStreamDellinesPair` to exact length conservation against
`IxOS.Util.Lines.linesAll` with zero unchecked caller hypotheses. -/
theorem dellines_lines_partition_of_parsed (startStr endStr : String)
    (startLine endLine : UInt64) (bs : List UInt8)
    (h : parseDellinesRange startStr endStr = some (startLine, endLine)) :
    (IxOS.Util.Lines.linesAll startLine endLine bs).length +
      (dellinesAll startLine endLine bs).length = bs.length := by
  obtain ⟨hPos, hLe, hEndLt⟩ := parseDellinesRange_bounds h
  exact dellines_lines_partition_length startLine endLine bs hPos hLe hEndLt

/-- **Full-range deletion:** whenever `ix-lines` selects the entire stream `bs`, `ix-dellines`
emits `[]`. -/
theorem dellinesAll_delete_all (startLine endLine : UInt64) (bs : List UInt8)
    (hStartPos : 1 ≤ startLine.toNat)
    (hLe : startLine.toNat ≤ endLine.toNat)
    (hEndLt : endLine.toNat < 2 ^ 63)
    (hFull : IxOS.Util.Lines.linesAll startLine endLine bs = bs) :
    dellinesAll startLine endLine bs = [] := by
  have hlen := dellines_lines_partition_length startLine endLine bs hStartPos hLe hEndLt
  rw [hFull] at hlen
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- **Past-EOF deletion:** whenever `ix-lines` selects `[]` (e.g. `startLine` is past EOF),
`ix-dellines` reproduces `bs` verbatim. -/
theorem dellinesAll_past_eof (startLine endLine : UInt64) (bs : List UInt8)
    (hStartPos : 1 ≤ startLine.toNat)
    (hLe : startLine.toNat ≤ endLine.toNat)
    (hEndLt : endLine.toNat < 2 ^ 63)
    (hEmpty : IxOS.Util.Lines.linesAll startLine endLine bs = []) :
    dellinesAll startLine endLine bs = bs := by
  obtain ⟨pre, suf, hDel, hAll⟩ :=
    dellines_lines_partition_exact startLine endLine bs hStartPos hLe hEndLt
  rw [hEmpty, List.append_nil] at hAll
  rw [hDel, hAll]

/-! ### Actor ABI Soundness Theorems (`runStreamDellinesPair`) -/

/-- **Bounded non-empty chunk invariant on the executed `runStreamDellinesPair`:** every
`StreamMsg.chunk seq data` emitted by `runStreamDellinesPair` (across all states and events,
including arbitrarily oversized incoming chunks) satisfies
`1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat` (`1..4,093` bytes), guaranteeing class-57
slab safety and zero empty chunks. -/
theorem runStreamDellinesPair_chunk_bounded (st : DellinesState) (ev : StreamActorEvent)
    (ch seq : UInt64) (data : ByteArray) (next : DellinesState)
    (h : runStreamDellinesPair st ev =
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
    have hne := splitBytesSlice_fst_ne_nil maxChunkBytes hCapPos (b :: bs) (by simp)
    cases hhd : (splitBytesSlice maxChunkBytes (b :: bs)).1 with
    | nil => exact absurd hhd hne
    | cons _ _ => simp
  cases st with
  | init =>
    cases ev with
    | okCfg cfg info =>
      cases cfg with
      | pair startStr endStr =>
        dsimp only [runStreamDellinesPair] at h
        cases hcfg : parseDellinesRange startStr endStr <;> simp [hcfg] at h
      | _ => simp [runStreamDellinesPair] at h
    | _ => simp [runStreamDellinesPair] at h
  | waitIn startLine endLine curLine pastEnd outBytes outChunks =>
    cases ev with
    | okObj msg info =>
      cases msg with
      | chunk inSeq inData =>
        dsimp only [runStreamDellinesPair] at h
        cases hout : (dellinesStepChunk startLine endLine curLine pastEnd inData.data.toList).1 with
        | nil => simp [hout] at h
        | cons b bs =>
          simp only [hout] at h
          injection h with _ hmsg _
          injection hmsg with _ hdata
          subst hdata
          exact hSliceBounds b bs
      | eof _ _ => simp [runStreamDellinesPair] at h
      | err _ => simp [runStreamDellinesPair] at h
    | _ => simp [runStreamDellinesPair] at h
  | sendPending startLine endLine curLine pastEnd pending outBytes outChunks =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamDellinesPair] at h
      cases pending with
      | nil => cases h
      | cons b bs =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hSliceBounds b bs
    | _ => simp [runStreamDellinesPair] at h
  | afterEof _ _ =>
    cases ev <;> simp [runStreamDellinesPair] at h
  | afterErr _ => simp [runStreamDellinesPair] at h
  | done _ => simp [runStreamDellinesPair] at h

/-- **Fail-closed startup:** `runStreamDellinesPair DellinesState.init ev` exits immediately
with `errInval` (`22`) on any non-`okCfg` event, non-`.pair` `StreamConfig`, unparseable or
overflowed (`≥ 2^63`) bound, `startLine = 0`, or `endLine < startLine`. -/
theorem runStreamDellinesPair_rejects_bad_cfg (ev : StreamActorEvent)
    (hBad : match ev with
      | StreamActorEvent.okCfg (StreamConfig.pair startStr endStr) _ =>
        match parseU64StrBound63 startStr, parseU64StrBound63 endStr with
        | some s, some e => s.toNat = 0 ∨ e.toNat < s.toNat
        | _, _ => True
      | _ => True) :
    runStreamDellinesPair DellinesState.init ev = StreamActorStep.exit errInval := by
  cases ev with
  | okCfg cfg info =>
    cases cfg with
    | pair startStr endStr =>
      dsimp only [runStreamDellinesPair, parseDellinesRange]
      dsimp only at hBad
      cases hs : parseU64StrBound63 startStr with
      | none => rfl
      | some s =>
        cases he : parseU64StrBound63 endStr with
        | none => rfl
        | some e =>
          simp only [hs, he] at hBad
          have hsLt : s.toNat < 2 ^ 63 := parseU64Bound63_lt _ s hs
          have heLt : e.toNat < 2 ^ 63 := parseU64Bound63_lt _ e he
          have hcond : (u64Eq s 0 || u64Lt e s) = true := by
            rw [← decide_eq_u64Eq, u64Lt_eq_decide heLt hsLt]
            rcases hBad with h0 | hlt
            · have hs0 : s = 0 := UInt64.toNat_inj.mp h0
              simp [hs0]
            · simp [hlt]
          simp [hcond]
    | file _ => rfl
    | pattern _ => rfl
  | init | okWord _ | okObj _ _ | err _ | okReply _ _ => rfl

/-- **Fail-closed downstream `EPIPE`:** receiving `StreamActorEvent.err 32` in any active
streaming state (`waitIn`, `sendPending`, `afterEof`) exits immediately with `32`. -/
theorem runStreamDellinesPair_epipe
    (startLine endLine curLine outBytes outChunks : UInt64) (pastEnd : Bool)
    (pending : List UInt8) :
    runStreamDellinesPair
      (DellinesState.waitIn startLine endLine curLine pastEnd outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 ∧
    runStreamDellinesPair
      (DellinesState.sendPending startLine endLine curLine pastEnd pending outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 ∧
    runStreamDellinesPair
      (DellinesState.afterEof outBytes outChunks)
      (StreamActorEvent.err 32) = StreamActorStep.exit 32 :=
  ⟨rfl, rfl, rfl⟩

/-- **Fail-closed upstream error propagation:** `StreamMsg.err e` forwards `StreamMsg.err e`
on `ch1`, logs `tag=709 (e, 0)`, and exits `e`. -/
theorem runStreamDellinesPair_stream_err
    (startLine endLine curLine outBytes outChunks e info : UInt64) (pastEnd : Bool)
    (evAfter evDone : StreamActorEvent) :
    runStreamDellinesPair
      (DellinesState.waitIn startLine endLine curLine pastEnd outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.err e) info) =
      StreamActorStep.sendFrozen 1 (StreamMsg.err e) (DellinesState.afterErr e) ∧
    runStreamDellinesPair (DellinesState.afterErr e) evAfter =
      StreamActorStep.log 709 e 0 (DellinesState.done e) ∧
    runStreamDellinesPair (DellinesState.done e) evDone =
      StreamActorStep.exit e :=
  ⟨rfl, rfl, rfl⟩

/-- **Clean `eof` completion:** upstream `StreamMsg.eof` immediately emits
`StreamMsg.eof outBytes outChunks` on `ch1` (zero carry flush), logs `tag=729 (outBytes, outChunks)`,
and exits `0`. -/
theorem runStreamDellinesPair_clean_eof
    (startLine endLine curLine outBytes outChunks totB totC info w : UInt64) (pastEnd : Bool)
    (evDone : StreamActorEvent) :
    runStreamDellinesPair
      (DellinesState.waitIn startLine endLine curLine pastEnd outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.eof totB totC) info) =
      StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
        (DellinesState.afterEof outBytes outChunks) ∧
    runStreamDellinesPair (DellinesState.afterEof outBytes outChunks) (StreamActorEvent.okWord w) =
      StreamActorStep.log 729 outBytes outChunks (DellinesState.done 0) ∧
    runStreamDellinesPair (DellinesState.done 0) evDone =
      StreamActorStep.exit 0 :=
  ⟨rfl, rfl, rfl⟩

end IxOS.Util.Dellines
