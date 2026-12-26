import IxOS.Util.Common

/-!
# `IxOS.Util.Tr` — Pure-Ix Streaming Single-Pass Byte Transliterator (`ix-tr`)

Provides the tail-recursive, O(1)-stack, zero-`NatLib`, `Init`-only streaming byte
transliterator (`ix-tr`, `capStreamXformPair`), together with machine-checked soundness,
length-preservation, chunk-boundary invariance, identity, slab-cap safety, and fail-closed
configuration proofs, plus its native `IxCC` actor driver:

- **Config parsing & fail-closed validation (`maxTrPairs`, `zipTrPairs`, `parseTrPairs`):**
  Decodes both `fromStr` and `toStr` from `StreamConfig.pair fromStr toStr` via
  `IxOS.Util.unescapeBytes` (supporting `\n`, `\r`, `\t`, `\s`, `\0`, `\\`; failing closed on
  unknown escapes or trailing `\`), then zips `fromBs` and `toBs` structurally with a
  wrap-free `UInt64` countdown enforcing `fromBs ≠ []`, `fromBs.length = toBs.length`, and
  `fromBs.length ≤ maxTrPairs` (`256`). Any validation failure, non-`.pair` config, or
  non-`okCfg` startup event immediately returns `StreamActorStep.exit errInval` (`22`) with
  zero sends.
- **Strictly O(1)-state single-pass byte transliteration (`trByte`, `trList`):**
  `trByte pairs b` returns `t` for the first `(f, t)` in `pairs` where `u8Eq b f`, otherwise
  leaves `b` unchanged. `trList pairs bs` applies `trByte pairs` tail-recursively.
- **Truncation-free lazy chunk slicing:**
  `runStreamTrPair` slices incoming non-empty byte lists lazily per `sendFrozen` transition
  via `IxOS.Util.splitBytesSlice maxChunkBytes` (never `IxOS.Fs.splitChunks`), translating
  each `≤ 4,093B` slice on demand and skipping empty incoming chunks cleanly, with no upper
  limit on chunk count.
- **Wire protocol & logging (`capStreamXformPair`):**
  - `ch0 = StreamIn (StreamMsg)`, `ch1 = StreamOut (StreamMsg)`
  - `TrState.init` is nullary constructor 0 (`ctor0Word 0 = 1`)
  - Logs `tag=731 (outBytes, outChunks)` on clean `eof` and exits `0`
  - Propagates `StreamMsg.err e`, logs `tag=709 (e, 0)`, and exits `e`
  - Exits `32` (`EPIPE`) on downstream close or upstream receive error
  - Exits `22` (`errInval`) on invalid config or unexpected startup event.
-/

set_option autoImplicit false

namespace IxOS.Util.Tr

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Configuration Cap, Pair Validation & Pure Byte Transliteration -/

/-- Maximum number of `(from, to)` byte transliteration pairs accepted by `ix-tr`. -/
def maxTrPairs : UInt64 := 256

private def zipTrPairsRev (rem : UInt64) (acc : List (UInt8 × UInt8)) :
    List UInt8 → List UInt8 → Option (List (UInt8 × UInt8))
  | [], [] => some (revAcc [] acc)
  | f :: fs, t :: ts =>
    if u64Eq rem 0 then none
    else zipTrPairsRev (rem - 1) ((f, t) :: acc) fs ts
  | _, _ => none

/-- Structurally zip `fromBs` and `toBs` into transliteration pairs, enforcing:
1. `fromBs ≠ []`,
2. `fromBs.length = toBs.length`, and
3. `fromBs.length ≤ maxTrPairs` (`256`, wrap-free countdown).
Tail-recursive, structurally recursive, zero `NatLib`. -/
def zipTrPairs (fromBs toBs : List UInt8) : Option (List (UInt8 × UInt8)) :=
  match fromBs with
  | [] => none
  | _ :: _ => zipTrPairsRev maxTrPairs [] fromBs toBs

/-- Decode `fromStr` and `toStr` with `IxOS.Util.unescapeBytes` (`\n`, `\r`, `\t`, `\s`, `\0`,
`\\`) and validate via `zipTrPairs` (non-empty, equal decoded lengths, `≤ maxTrPairs`).
Fails closed (`none`) on invalid escape, trailing `\`, empty input, length mismatch, or
`> 256` pairs. -/
def parseTrPairs (fromStr toStr : String) : Option (List (UInt8 × UInt8)) :=
  match unescapeBytes fromStr.toByteArray.data.toList with
  | none => none
  | some fromBs =>
    match unescapeBytes toStr.toByteArray.data.toList with
    | none => none
    | some toBs => zipTrPairs fromBs toBs

/-- Single-byte transliteration: returns `t` for the first `(f, t)` in `pairs` where
`u8Eq b f`, otherwise returns `b` unchanged. Tail-recursive, structurally recursive,
zero `NatLib`. -/
def trByte (pairs : List (UInt8 × UInt8)) (b : UInt8) : UInt8 :=
  match pairs with
  | [] => b
  | (f, t) :: rest =>
    if u8Eq b f then t else trByte rest b

private def trListRev (pairs : List (UInt8 × UInt8)) (acc : List UInt8) :
    List UInt8 → List UInt8
  | [] => acc
  | b :: rest => trListRev pairs (trByte pairs b :: acc) rest

/-- Tail-recursive O(1)-stack byte-list transliteration via `trByte pairs`. -/
def trList (pairs : List (UInt8 × UInt8)) (bs : List UInt8) : List UInt8 :=
  revAcc [] (trListRev pairs [] bs)

/-! ## 2. Pure-Ix Actor State Machine & Driver (`runStreamTrPair`) -/

/-- State machine for `runStreamTrPair` (`init` MUST remain nullary constructor 0).
`waitIn` holds only the validated immediate `(UInt8 × UInt8)` table and scalar counters;
`sendPending` drains arbitrary incoming chunk sizes lazily via `splitBytesSlice maxChunkBytes`
without any fixed chunk-count cap. -/
inductive TrState where
  | init
  | waitIn      (pairs : List (UInt8 × UInt8)) (outBytes outChunks : UInt64)
  | sendPending (pairs : List (UInt8 × UInt8)) (pending : List UInt8)
                (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **Streaming Single-Pass Byte Transliterator** actor driver (`ix-tr`,
`capStreamXformPair`):
- Starts on `StreamActorEvent.okCfg (StreamConfig.pair fromStr toStr) _`, parses and validates
  the pair table via `parseTrPairs`, and fails closed with `StreamActorStep.exit errInval`
  (`22`, zero sends) on any invalid config, non-`.pair` variant, or non-`okCfg` event.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Skips empty incoming chunks cleanly, slices non-empty incoming chunks lazily via
  `IxOS.Util.splitBytesSlice maxChunkBytes`, transliterates each `≤ 4,093B` slice with
  `trList pairs`, and emits strictly non-empty `≤ maxChunkBytes` chunks.
- Logs `tag=731 (outBytes, outChunks)` on clean `eof` and exits `0`; forwards
  `StreamMsg.err e`, logs `tag=709 (e, 0)`, and exits `e`; exits `32` on `EPIPE`. -/
def runStreamTrPair (st : TrState) (ev : StreamActorEvent) :
    StreamActorStep TrState :=
  match st with
  | TrState.init =>
    match ev with
    | StreamActorEvent.okCfg (StreamConfig.pair fromStr toStr) _ =>
      match parseTrPairs fromStr toStr with
      | some pairs => StreamActorStep.recv 0 (TrState.waitIn pairs 0 0)
      | none => StreamActorStep.exit errInval
    | _ => StreamActorStep.exit errInval
  | TrState.waitIn pairs outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        let bs := data.data.toList
        match bs with
        | [] =>
          StreamActorStep.recv 0 (TrState.waitIn pairs outBytes outChunks)
        | _ :: _ =>
          let (rawHead, rawTail) := splitBytesSlice maxChunkBytes bs
          let outHead := trList pairs rawHead
          let n := listLenU64 outHead
          StreamActorStep.sendFrozen 1
            (StreamMsg.chunk outChunks (ByteArray.mk outHead.toArray))
            (TrState.sendPending pairs rawTail (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (TrState.afterEof outBytes outChunks)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (TrState.afterErr e)
    | _ => StreamActorStep.exit 32
  | TrState.sendPending pairs pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0 (TrState.waitIn pairs outBytes outChunks)
      | _ :: _ =>
        let (rawHead, rawTail) := splitBytesSlice maxChunkBytes pending
        let outHead := trList pairs rawHead
        let n := listLenU64 outHead
        StreamActorStep.sendFrozen 1
          (StreamMsg.chunk outChunks (ByteArray.mk outHead.toArray))
          (TrState.sendPending pairs rawTail (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | TrState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 731 outBytes outChunks (TrState.done 0)
    | _ => StreamActorStep.exit 32
  | TrState.afterErr e =>
    StreamActorStep.log 709 e 0 (TrState.done e)
  | TrState.done code =>
    StreamActorStep.exit code

/-! ## 3. Machine-Checked Formal Soundness, Chunk-Invariance, Bounds & Validation Proofs -/

private theorem u64Eq_zero_iff (a : UInt64) : u64Eq a 0 = true ↔ a = 0 := by
  unfold u64Eq
  have hxor : a ^^^ (0 : UInt64) = a := by simp
  rw [hxor]
  cases h : a.toNat with
  | zero =>
    have ha : a = 0 := UInt64.toNat_inj.mp h
    simp [ha]
  | succ _ =>
    have ha : a ≠ 0 := fun hz => by subst hz; simp at h
    simp [ha]

private theorem zipTrPairsRev_some_iff (rem : UInt64) (acc : List (UInt8 × UInt8))
    (fromBs toBs : List UInt8) (pairs : List (UInt8 × UInt8)) :
    zipTrPairsRev rem acc fromBs toBs = some pairs ↔
      fromBs.length = toBs.length ∧
      fromBs.length ≤ rem.toNat ∧
      pairs = acc.reverse ++ fromBs.zip toBs := by
  induction fromBs generalizing rem acc toBs with
  | nil =>
    cases toBs with
    | nil =>
      simp [zipTrPairsRev, revAcc_eq, eq_comm]
    | cons _ _ =>
      simp [zipTrPairsRev]
  | cons f fs ih =>
    cases toBs with
    | nil =>
      simp [zipTrPairsRev]
    | cons t ts =>
      unfold zipTrPairsRev
      by_cases hr : u64Eq rem 0 = true
      · have hrem0 : rem = 0 := (u64Eq_zero_iff rem).mp hr
        subst hrem0
        simp [hr]
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        have hremNe : rem ≠ 0 := fun hz => hr ((u64Eq_zero_iff rem).mpr hz)
        have hremPos : 0 < rem.toNat := by
          cases h : rem.toNat with
          | zero => exact absurd (UInt64.toNat_inj.mp h) hremNe
          | succ _ => omega
        have hsub : (rem - 1).toNat = rem.toNat - 1 := by
          have hle : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr hremPos
          rw [UInt64.toNat_sub_of_le rem 1 hle]
          rfl
        rw [ih (rem - 1) ((f, t) :: acc) ts, hsub]
        simp only [List.length_cons, List.zip_cons_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        constructor
        · rintro ⟨hlen, hle, rfl⟩
          exact ⟨by omega, by omega, rfl⟩
        · rintro ⟨hlen, hle, rfl⟩
          exact ⟨by omega, by omega, rfl⟩

/-- **Exact specification of `zipTrPairs`:** succeeds with `some pairs` iff `fromBs` is
non-empty, has the exact same length as `toBs`, has length `≤ maxTrPairs` (`256`), and
`pairs = fromBs.zip toBs` (preserving original order for first-match semantics). -/
theorem zipTrPairs_some_iff (fromBs toBs : List UInt8) (pairs : List (UInt8 × UInt8)) :
    zipTrPairs fromBs toBs = some pairs ↔
      fromBs ≠ [] ∧
      fromBs.length = toBs.length ∧
      fromBs.length ≤ maxTrPairs.toNat ∧
      pairs = fromBs.zip toBs := by
  cases fromBs with
  | nil =>
    simp [zipTrPairs]
  | cons f fs =>
    simp only [zipTrPairs, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    simpa using zipTrPairsRev_some_iff maxTrPairs [] (f :: fs) toBs pairs

/-- `zipTrPairs` rejects empty `fromBs`. -/
theorem zipTrPairs_none_of_nil (toBs : List UInt8) :
    zipTrPairs [] toBs = none := rfl

/-- `zipTrPairs` rejects mismatched lengths. -/
theorem zipTrPairs_none_of_len_ne (fromBs toBs : List UInt8)
    (hne : fromBs.length ≠ toBs.length) :
    zipTrPairs fromBs toBs = none := by
  cases h : zipTrPairs fromBs toBs with
  | none => rfl
  | some pairs =>
    have hspec := (zipTrPairs_some_iff fromBs toBs pairs).mp h
    exact absurd hspec.2.1 hne

/-- `zipTrPairs` rejects tables strictly exceeding `maxTrPairs` (`256`). -/
theorem zipTrPairs_none_of_gt_max (fromBs toBs : List UInt8)
    (hgt : maxTrPairs.toNat < fromBs.length) :
    zipTrPairs fromBs toBs = none := by
  cases h : zipTrPairs fromBs toBs with
  | none => rfl
  | some pairs =>
    have hspec := (zipTrPairs_some_iff fromBs toBs pairs).mp h
    omega

/-- `parseTrPairs` fails closed whenever `unescapeBytes` rejects `fromStr`. -/
theorem parseTrPairs_none_of_bad_from (fromStr toStr : String)
    (h : unescapeBytes fromStr.toByteArray.data.toList = none) :
    parseTrPairs fromStr toStr = none := by
  simp [parseTrPairs, h]

/-- `parseTrPairs` fails closed whenever `unescapeBytes` rejects `toStr`. -/
theorem parseTrPairs_none_of_bad_to (fromStr toStr : String)
    (h : unescapeBytes toStr.toByteArray.data.toList = none) :
    parseTrPairs fromStr toStr = none := by
  unfold parseTrPairs
  cases unescapeBytes fromStr.toByteArray.data.toList with
  | none => rfl
  | some _ => simp [h]

/-- **Exact specification of `parseTrPairs`:** succeeds with `some pairs` iff both `fromStr`
and `toStr` decode cleanly via `unescapeBytes` into non-empty equal-length byte lists of
length `≤ maxTrPairs` (`256`), with `pairs = fromBs.zip toBs`. -/
theorem parseTrPairs_some_iff (fromStr toStr : String) (pairs : List (UInt8 × UInt8)) :
    parseTrPairs fromStr toStr = some pairs ↔
      ∃ fromBs toBs,
        unescapeBytes fromStr.toByteArray.data.toList = some fromBs ∧
        unescapeBytes toStr.toByteArray.data.toList = some toBs ∧
        fromBs ≠ [] ∧
        fromBs.length = toBs.length ∧
        fromBs.length ≤ maxTrPairs.toNat ∧
        pairs = fromBs.zip toBs := by
  unfold parseTrPairs
  cases hfrom : unescapeBytes fromStr.toByteArray.data.toList with
  | none => simp
  | some fromBs =>
    cases hto : unescapeBytes toStr.toByteArray.data.toList with
    | none => simp
    | some toBs =>
      constructor
      · intro h
        exact ⟨fromBs, toBs, rfl, rfl, (zipTrPairs_some_iff fromBs toBs pairs).mp h⟩
      · rintro ⟨_, _, h1, h2, h⟩
        injection h1 with h1
        injection h2 with h2
        subst h1; subst h2
        exact (zipTrPairs_some_iff fromBs toBs pairs).mpr h

/-- Empty pair table leaves every byte unchanged. -/
theorem trByte_nil (b : UInt8) : trByte [] b = b := rfl

/-- First-match hit specification: a leading `(f, t)` pair maps `f` directly to `t`,
shadowing any duplicate `f` entry later in `rest`. -/
theorem trByte_cons_hit (f t : UInt8) (rest : List (UInt8 × UInt8)) :
    trByte ((f, t) :: rest) f = t := by
  simp [trByte, u8Eq_eq_decide]

/-- Non-matching head skips directly to `rest`. -/
theorem trByte_cons_miss (f t b : UInt8) (rest : List (UInt8 × UInt8)) (hne : b ≠ f) :
    trByte ((f, t) :: rest) b = trByte rest b := by
  simp [trByte, u8Eq_eq_decide, hne]

/-- Any byte absent from all source keys in `pairs` is preserved verbatim. -/
theorem trByte_not_mem (pairs : List (UInt8 × UInt8)) (b : UInt8)
    (h : ∀ p ∈ pairs, p.1 ≠ b) :
    trByte pairs b = b := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨f, t⟩
    have hf : f ≠ b := h (f, t) (List.mem_cons_self ..)
    have hne : b ≠ f := Ne.symm hf
    rw [trByte_cons_miss f t b rest hne]
    exact ih (fun q hq => h q (List.mem_cons_of_mem (f, t) hq))

/-- **Single-byte identity:** if every pair `(f, t) ∈ pairs` satisfies `f = t`, then
`trByte pairs b = b` for all `b`. -/
theorem trByte_identity (pairs : List (UInt8 × UInt8))
    (hid : ∀ p ∈ pairs, p.1 = p.2) (b : UInt8) :
    trByte pairs b = b := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨f, t⟩
    have hft : f = t := hid (f, t) (List.mem_cons_self ..)
    unfold trByte
    rw [u8Eq_eq_decide]
    by_cases hbf : b = f
    · simp [hbf, hft]
    · simp only [hbf, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q hq => hid q (List.mem_cons_of_mem (f, t) hq))

private theorem trListRev_eq (pairs : List (UInt8 × UInt8)) (acc bs : List UInt8) :
    (bs.map (trByte pairs)).reverse ++ acc = trListRev pairs acc bs := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    simpa [trListRev, List.map_cons, List.reverse_cons, List.append_assoc] using
      ih (trByte pairs b :: acc)

/-- **Specification theorem:** tail-recursive `trList pairs` equals `List.map (trByte pairs)`. -/
theorem trList_eq_map (pairs : List (UInt8 × UInt8)) (bs : List UInt8) :
    trList pairs bs = bs.map (trByte pairs) := by
  unfold trList
  rw [← trListRev_eq, revAcc_eq]
  simp

/-- **Strict length preservation:** `trList pairs` preserves exact byte length for all inputs. -/
theorem trList_length (pairs : List (UInt8 × UInt8)) (bs : List UInt8) :
    (trList pairs bs).length = bs.length := by
  rw [trList_eq_map, List.length_map]

/-- **Chunk-boundary invariance:** transliterating `bs1 ++ bs2` across any chunk split yields
the exact same bytes as transliterating `bs1` and `bs2` separately and concatenating. -/
theorem trList_append (pairs : List (UInt8 × UInt8)) (bs1 bs2 : List UInt8) :
    trList pairs (bs1 ++ bs2) = trList pairs bs1 ++ trList pairs bs2 := by
  rw [trList_eq_map, trList_eq_map, trList_eq_map, List.map_append]

/-- **Identity mapping theorem:** whenever every pair `(f, t) ∈ pairs` satisfies `f = t`,
`trList pairs bs = bs` for every byte list `bs`. -/
theorem trList_identity (pairs : List (UInt8 × UInt8))
    (hid : ∀ p ∈ pairs, p.1 = p.2) (bs : List UInt8) :
    trList pairs bs = bs := by
  rw [trList_eq_map]
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp [trByte_identity pairs hid b, ih]

/-- **Self-zip identity corollary:** `trList (fromBs.zip fromBs) bs = bs` for all `fromBs`, `bs`. -/
theorem trList_zip_self (fromBs bs : List UInt8) :
    trList (fromBs.zip fromBs) bs = bs := by
  apply trList_identity
  intro p hp
  induction fromBs with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · rfl
    · exact ih hmem

/-- **Lossless lazy slicing:** splitting any byte list with `splitBytesSlice maxChunkBytes`
and transliterating the head and tail separately reconstructs `trList pairs bs` with zero
truncation and keeps the head slice `≤ maxChunkBytes.toNat` (`4,093B`). -/
theorem trList_splitBytesSlice_lossless (pairs : List (UInt8 × UInt8)) (bs : List UInt8) :
    let (hd, tl) := splitBytesSlice maxChunkBytes bs
    trList pairs hd ++ trList pairs tl = trList pairs bs ∧
    (trList pairs hd).length ≤ maxChunkBytes.toNat := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [← trList_append, splitBytesSlice_append]
  · rw [trList_length]
    exact splitBytesSlice_fst_length_le maxChunkBytes bs

/-- **Bounded non-empty chunk invariant on the executed `runStreamTrPair`:** every
`StreamMsg.chunk seq data` emitted by `runStreamTrPair` (across all states and events,
regardless of incoming chunk size) satisfies `1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat`
(`1..4093` bytes), guaranteeing class-57 slab safety and zero empty emitted chunks. -/
theorem runStreamTrPair_chunk_bounded (st : TrState) (ev : StreamActorEvent)
    (ch seq : UInt64) (data : ByteArray) (next : TrState)
    (h : runStreamTrPair st ev =
      StreamActorStep.sendFrozen ch (StreamMsg.chunk seq data) next) :
    1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat := by
  have hCapPos : 0 < maxChunkBytes.toNat := by decide
  have hSliceBounds : ∀ (pairs : List (UInt8 × UInt8)) (b : UInt8) (bs : List UInt8),
      1 ≤ (ByteArray.mk (trList pairs (splitBytesSlice maxChunkBytes (b :: bs)).1).toArray).size ∧
      (ByteArray.mk (trList pairs (splitBytesSlice maxChunkBytes (b :: bs)).1).toArray).size ≤
        maxChunkBytes.toNat := by
    intro pairs b bs
    have hsz : (ByteArray.mk (trList pairs (splitBytesSlice maxChunkBytes (b :: bs)).1).toArray).size =
        (splitBytesSlice maxChunkBytes (b :: bs)).1.length := by
      simp [ByteArray.size, trList_length]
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
      | pair fromStr toStr =>
        dsimp only [runStreamTrPair] at h
        cases hp : parseTrPairs fromStr toStr <;> simp [hp] at h
      | _ => simp [runStreamTrPair] at h
    | _ => simp [runStreamTrPair] at h
  | waitIn pairs outBytes outChunks =>
    cases ev with
    | okObj msg info =>
      cases msg with
      | chunk inSeq inData =>
        dsimp only [runStreamTrPair] at h
        cases hbs : inData.data.toList with
        | nil => simp [hbs] at h
        | cons b bs =>
          simp only [hbs] at h
          injection h with _ hmsg _
          injection hmsg with _ hdata
          subst hdata
          exact hSliceBounds pairs b bs
      | eof _ _ => simp [runStreamTrPair] at h
      | err _ => simp [runStreamTrPair] at h
    | _ => simp [runStreamTrPair] at h
  | sendPending pairs pending outBytes outChunks =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamTrPair] at h
      cases pending with
      | nil => cases h
      | cons b bs =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hSliceBounds pairs b bs
    | _ => simp [runStreamTrPair] at h
  | afterEof _ _ =>
    cases ev <;> simp [runStreamTrPair] at h
  | afterErr _ => simp [runStreamTrPair] at h
  | done _ => simp [runStreamTrPair] at h

/-- **Fail-closed configuration & startup validation on `runStreamTrPair`:**
exits immediately with `StreamActorStep.exit errInval` (`22`, zero sends) on:
1. any `StreamConfig.pair fromStr toStr` failing `parseTrPairs`,
2. empty decoded `fromBs`, `> maxTrPairs` (`256`) pairs, or mismatched decoded lengths,
3. invalid escape sequences or trailing `\` in `fromStr` or `toStr`,
4. non-`.pair` `StreamConfig` (`file` or `pattern`), and
5. any non-`okCfg` startup event (`init`, `okWord`, `okObj`, `err`, `okReply`). -/
theorem runStreamTrPair_rejects_bad_cfg :
    (∀ (fromStr toStr : String) (info : UInt64),
      parseTrPairs fromStr toStr = none →
      runStreamTrPair TrState.init
        (StreamActorEvent.okCfg (StreamConfig.pair fromStr toStr) info) =
        StreamActorStep.exit errInval) ∧
    (∀ (fromStr toStr : String) (fromBs : List UInt8) (info : UInt64),
      unescapeBytes fromStr.toByteArray.data.toList = some fromBs →
      (fromBs = [] ∨ maxTrPairs.toNat < fromBs.length ∨
        ∀ toBs, unescapeBytes toStr.toByteArray.data.toList = some toBs →
          fromBs.length ≠ toBs.length) →
      runStreamTrPair TrState.init
        (StreamActorEvent.okCfg (StreamConfig.pair fromStr toStr) info) =
        StreamActorStep.exit errInval) ∧
    (∀ (fromStr toStr : String) (info : UInt64),
      (unescapeBytes fromStr.toByteArray.data.toList = none ∨
       unescapeBytes toStr.toByteArray.data.toList = none) →
      runStreamTrPair TrState.init
        (StreamActorEvent.okCfg (StreamConfig.pair fromStr toStr) info) =
        StreamActorStep.exit errInval) ∧
    (∀ (path : String) (info : UInt64),
      runStreamTrPair TrState.init
        (StreamActorEvent.okCfg (StreamConfig.file path) info) =
        StreamActorStep.exit errInval) ∧
    (∀ (needle : String) (info : UInt64),
      runStreamTrPair TrState.init
        (StreamActorEvent.okCfg (StreamConfig.pattern needle) info) =
        StreamActorStep.exit errInval) ∧
    (∀ (ev : StreamActorEvent),
      (∀ cfg info, ev ≠ StreamActorEvent.okCfg cfg info) →
      runStreamTrPair TrState.init ev = StreamActorStep.exit errInval) := by
  have hNone : ∀ (fromStr toStr : String) (info : UInt64),
      parseTrPairs fromStr toStr = none →
      runStreamTrPair TrState.init
        (StreamActorEvent.okCfg (StreamConfig.pair fromStr toStr) info) =
        StreamActorStep.exit errInval := by
    intro fromStr toStr info hp
    simp [runStreamTrPair, hp]
  refine ⟨hNone, ?_, ?_, ?_, ?_, ?_⟩
  · intro fromStr toStr fromBs info hfrom hbad
    apply hNone
    unfold parseTrPairs
    rw [hfrom]
    cases hto : unescapeBytes toStr.toByteArray.data.toList with
    | none => rfl
    | some toBs =>
      rcases hbad with rfl | hgt | hlen
      · exact zipTrPairs_none_of_nil toBs
      · exact zipTrPairs_none_of_gt_max fromBs toBs hgt
      · exact zipTrPairs_none_of_len_ne fromBs toBs (hlen toBs hto)
  · intro fromStr toStr info hbad
    apply hNone
    rcases hbad with hfrom | hto
    · exact parseTrPairs_none_of_bad_from fromStr toStr hfrom
    · exact parseTrPairs_none_of_bad_to fromStr toStr hto
  · intro path info; rfl
  · intro needle info; rfl
  · intro ev hne
    cases ev with
    | okCfg cfg info => exact absurd rfl (hne cfg info)
    | init => rfl
    | okWord _ => rfl
    | okObj _ _ => rfl
    | err _ => rfl
    | okReply _ _ => rfl

/-- Concrete fail-closed witness: empty `fromStr` (`""`) always exits `errInval` (`22`). -/
theorem runStreamTrPair_rejects_empty_from (toStr : String) (info : UInt64) :
    runStreamTrPair TrState.init
      (StreamActorEvent.okCfg (StreamConfig.pair "" toStr) info) =
    StreamActorStep.exit errInval := by
  apply runStreamTrPair_rejects_bad_cfg.2.1 "" toStr [] info
  · decide
  · exact Or.inl rfl

/-- Concrete fail-closed witness: unknown escape `\z` in `fromStr` exits `errInval` (`22`). -/
theorem runStreamTrPair_rejects_bad_escape_z (toStr : String) (info : UInt64) :
    runStreamTrPair TrState.init
      (StreamActorEvent.okCfg (StreamConfig.pair "\\z" toStr) info) =
    StreamActorStep.exit errInval := by
  apply runStreamTrPair_rejects_bad_cfg.2.2.1 "\\z" toStr info
  exact Or.inl (by decide)

/-- Concrete fail-closed witness: trailing `\` in `fromStr` exits `errInval` (`22`). -/
theorem runStreamTrPair_rejects_trailing_backslash (toStr : String) (info : UInt64) :
    runStreamTrPair TrState.init
      (StreamActorEvent.okCfg (StreamConfig.pair "a\\" toStr) info) =
    StreamActorStep.exit errInval := by
  apply runStreamTrPair_rejects_bad_cfg.2.2.1 "a\\" toStr info
  exact Or.inl (by decide)

/-- Empty incoming `StreamMsg.chunk` is skipped via `recv 0` with unchanged counters. -/
theorem runStreamTrPair_empty_chunk (pairs : List (UInt8 × UInt8))
    (outBytes outChunks seq info : UInt64) :
    runStreamTrPair (TrState.waitIn pairs outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq ByteArray.empty) info) =
    StreamActorStep.recv 0 (TrState.waitIn pairs outBytes outChunks) := rfl

/-- Clean `eof` emission: `StreamMsg.eof` emits exact accumulated `(outBytes, outChunks)` counts. -/
theorem runStreamTrPair_eof_emits_counts (pairs : List (UInt8 × UInt8))
    (outBytes outChunks totB totC info : UInt64) :
    runStreamTrPair (TrState.waitIn pairs outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.eof totB totC) info) =
    StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
      (TrState.afterEof outBytes outChunks) := rfl

/-- Upstream error propagation: `StreamMsg.err e` forwards downstream and logs `tag=709`. -/
theorem runStreamTrPair_err_propagates (pairs : List (UInt8 × UInt8))
    (outBytes outChunks e info : UInt64) :
    runStreamTrPair (TrState.waitIn pairs outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.err e) info) =
    StreamActorStep.sendFrozen 1 (StreamMsg.err e) (TrState.afterErr e) := rfl

/-- **Strict progress on `sendPending`:** draining any non-empty `pending` list via
`runStreamTrPair` strictly decreases the remaining `pending` length, guaranteeing finite
termination without any upper bound on incoming chunk size. -/
theorem runStreamTrPair_sendPending_progress (pairs : List (UInt8 × UInt8))
    (b : UInt8) (rest : List UInt8) (outBytes outChunks w : UInt64) :
    let (rawHead, rawTail) := splitBytesSlice maxChunkBytes (b :: rest)
    let outHead := trList pairs rawHead
    let n := listLenU64 outHead
    runStreamTrPair (TrState.sendPending pairs (b :: rest) outBytes outChunks)
      (StreamActorEvent.okWord w) =
    StreamActorStep.sendFrozen 1
      (StreamMsg.chunk outChunks (ByteArray.mk outHead.toArray))
      (TrState.sendPending pairs rawTail (outBytes + n) (outChunks + 1)) ∧
    rawTail.length < (b :: rest).length := by
  exact ⟨rfl, splitBytesSlice_snd_length_lt maxChunkBytes (by decide) (b :: rest) (by simp)⟩

/-- `EPIPE` handling: receive/send errors in `waitIn`, `sendPending`, and `afterEof` exit `32`. -/
theorem runStreamTrPair_epipe (pairs : List (UInt8 × UInt8)) (pending : List UInt8)
    (outBytes outChunks code : UInt64) :
    runStreamTrPair (TrState.waitIn pairs outBytes outChunks) (StreamActorEvent.err code) =
      StreamActorStep.exit 32 ∧
    runStreamTrPair (TrState.sendPending pairs pending outBytes outChunks)
      (StreamActorEvent.err code) =
      StreamActorStep.exit 32 ∧
    runStreamTrPair (TrState.afterEof outBytes outChunks) (StreamActorEvent.err code) =
      StreamActorStep.exit 32 := ⟨rfl, rfl, rfl⟩

end IxOS.Util.Tr
