import IxOS.Util.Common

/-!
# `IxOS.Util.Hexdump` — Pure-Ix Streaming Canonical Hex+ASCII Dump Utility (`ix-hexdump`)

0-arg `StreamIn → StreamOut` transform (`capStreamXform`) formatting arbitrary byte streams in
canonical 16-byte/line `hexdump -C` layout across arbitrary 4,093-byte `PF_R` chunk boundaries
in **strictly O(1) persistent state** (`carryRev.length < 16`) and **O(n) streaming time**, with
zero `NatLib` dependencies and zero silent truncation:

- **Canonical 16-byte/line layout (`formatHexRow`):**
  - 8 lowercase ASCII hex digits of `off` (`u32ToHex8Bytes off`) + `"  "` (10 bytes)
  - Slots `0..7` (each `"HH "` or `"   "`, 24 bytes) + `" "` (1 byte)
  - Slots `8..15` (each `"HH "` or `"   "`, 24 bytes) + `" "` (1 byte)
  - ASCII column: `"|"` + for each present byte `b`, `b` if `32 ≤ b ≤ 126` else `'.'` (`46`) +
    `"|\n"` (`63 + row.length` bytes; exact `79` bytes for a full 16-byte row)
- **Strictly O(1) persistent state (`hexdumpStepChunk` / `hexdumpFlushCarry` / `hexdumpAll`):**
  Carries `(off : UInt64, carryRev : List UInt8, carryLen : UInt64)` where
  `carryRev.length < 16` and `carryLen.toNat = carryRev.length` across every chunk.
  Empty input (`0` bytes) emits 0 chunks and `StreamMsg.eof 0 0`.
- **Truncation-free lazy output chunking (`IxOS.Util.splitBytesSlice maxChunkBytes`):**
  Every 16 bytes expand to 79 bytes (`~4.94×` expansion; a 4,093B chunk expands to 20,145B =
  5 chunks, and a 60,000B stream expands to 296,250B = 73 chunks). Output lists are sliced
  lazily per `sendFrozen` step via `splitBytesSlice maxChunkBytes` (never `splitChunks`),
  guaranteeing `1 ≤ data.size ≤ 4,093` on every emitted chunk with zero 64-chunk cap.
- **Machine-checked formal theorems (standard Lean axioms only):**
  - `asciiPrintByte_printable`, `asciiPrintByte_nonprintable`
  - `formatHexRow_length`, `formatHexRow_full_length`
  - `hexdumpFlushCarry_nil`, `hexdumpStepChunk_nil`, `hexdumpAll_nil`
  - `hexdumpStep_carry_lt_16` — exact O(1) carry bound (`< 16` bytes) & length sync across chunks
  - `hexdumpStep_append`, `hexdumpAll_chunk_invariant` — exact chunk-boundary invariance
  - `runStreamHexdump_init`, `runStreamHexdump_rejects_cfg`, `runStreamHexdump_err_propagates`,
    `runStreamHexdump_epipe_waitIn`, `runStreamHexdump_epipe_sendPending`,
    `runStreamHexdump_epipe_sendFlush`, `runStreamHexdump_epipe_afterEof`,
    `runStreamHexdump_chunk_bounded` — fail-closed startup, error/EPIPE handling, and
    unconditional `1..4093`B slab-cap safety directly on the executed actor driver.
- **Actor driver:** `runStreamHexdump` (`HexdumpState.init` at nullary constructor tag 0;
  `ch0 = StreamIn`, `ch1 = StreamOut`), logging `tag=722 (outBytes, outChunks)` on clean `eof`,
  `tag=709 (errno, 0)` on upstream `StreamMsg.err`, exiting `32` (`EPIPE`) on downstream close
  or upstream receive error, and failing closed (`errInval = 22`) on non-`init` startup events.
-/

set_option autoImplicit false

namespace IxOS.Util.Hexdump

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Pure Tail-Recursive `IxCC`-Safe Canonical `hexdump -C` Formatter & Stream Step -/

/-- Convert a 4-bit nibble (`0..15`) to its lowercase ASCII hex byte (`'0'..'9'`, `'a'..'f'`). -/
private def hexNibbleByte (nib : UInt64) : UInt8 :=
  if u64Lt nib 10 then (48 : UInt8) + nib.toUInt8
  else (87 : UInt8) + nib.toUInt8

/-- Map printable ASCII bytes (`32..126`, `' '..'~'`) verbatim and all other bytes to
`'.'` (`46`), matching `hexdump -C`. Uses branchless `IxOS.Fs.u64Lt` (zero `NatLib`). -/
def asciiPrintByte (b : UInt8) : UInt8 :=
  let n := b.toUInt64
  if u64Lt 31 n && u64Lt n 127 then b else 46

private def hexSlot1Rev (acc : List UInt8) : List UInt8 → List UInt8 × List UInt8
  | [] => (32 :: 32 :: 32 :: acc, [])
  | b :: rest =>
    let n := b.toUInt64
    let hi := hexNibbleByte ((n >>> 4) &&& 15)
    let lo := hexNibbleByte (n &&& 15)
    (32 :: lo :: hi :: acc, rest)

private def hexSlots2Rev (acc bs : List UInt8) : List UInt8 × List UInt8 :=
  let (a1, r1) := hexSlot1Rev acc bs
  hexSlot1Rev a1 r1

private def hexSlots4Rev (acc bs : List UInt8) : List UInt8 × List UInt8 :=
  let (a1, r1) := hexSlots2Rev acc bs
  hexSlots2Rev a1 r1

private def hexSlots8Rev (acc bs : List UInt8) : List UInt8 × List UInt8 :=
  let (a1, r1) := hexSlots4Rev acc bs
  hexSlots4Rev a1 r1

private def asciiColRev (acc : List UInt8) : List UInt8 → List UInt8
  | [] => acc
  | b :: rest => asciiColRev (asciiPrintByte b :: acc) rest

private def formatHexRowRev (outRev : List UInt8) (off : UInt64) (row : List UInt8) :
    List UInt8 :=
  let a0 := 32 :: 32 :: revAcc outRev (u32ToHex8Bytes off)
  let (a1, rest1) := hexSlots8Rev a0 row
  let (a2, _) := hexSlots8Rev (32 :: a1) rest1
  let a3 := asciiColRev (124 :: 32 :: a2) row
  10 :: 124 :: a3

/-- Format a canonical `hexdump -C` row (`≤ 16` bytes) at byte offset `off`:
- 8 lowercase hex digits of `off` (`u32ToHex8Bytes off`) + `"  "` (10B)
- 8 byte slots (`"HH "` or `"   "`, 24B) + `" "` (1B) + 8 byte slots (24B) + `" "` (1B)
- `"|"` + ASCII printable column (`32 ≤ b ≤ 126` else `'.'`) + `"|\n"` -/
def formatHexRow (off : UInt64) (row : List UInt8) : List UInt8 :=
  revAcc [] (formatHexRowRev [] off row)

private def hexdumpStepRev (outRev : List UInt8) (off : UInt64)
    (carryRev : List UInt8) (carryLen : UInt64) :
    List UInt8 → List UInt8 × UInt64 × List UInt8 × UInt64
  | [] => (revAcc [] outRev, off, carryRev, carryLen)
  | b :: rest =>
    let carryRev' := b :: carryRev
    let carryLen' := carryLen + 1
    if u64Eq carryLen' 16 then
      let row := revAcc [] carryRev'
      let outRev' := formatHexRowRev outRev off row
      hexdumpStepRev outRev' (off + 16) [] 0 rest
    else
      hexdumpStepRev outRev off carryRev' carryLen' rest

/-- Tail-recursive O(1)-stack, O(1)-state streaming `hexdump -C` step:
buffers up to 15 bytes in `carryRev` (reversed, with `carryLen` tracking its length), emitting
a full 79-byte `hexdump -C` row and advancing `off` by `16` whenever 16 bytes accumulate.
Returns `(emittedBytes, off', carryRev', carryLen')`. -/
def hexdumpStepChunk (off : UInt64) (carryRev : List UInt8) (carryLen : UInt64)
    (bs : List UInt8) : List UInt8 × UInt64 × List UInt8 × UInt64 :=
  hexdumpStepRev [] off carryRev carryLen bs

/-- Flush any trailing partial row (`1..15` bytes) remaining in `carryRev` at `eof`:
emits `[]` when `carryRev = []`, otherwise `formatHexRow off (revAcc [] carryRev)`. -/
def hexdumpFlushCarry (off : UInt64) (carryRev : List UInt8) : List UInt8 :=
  match carryRev with
  | [] => []
  | _ :: _ => formatHexRow off (revAcc [] carryRev)

/-- Single-pass full-stream canonical `hexdump -C` encoding: steps `bs` from offset `0` with
empty carry and flushes any final partial row. -/
def hexdumpAll (bs : List UInt8) : List UInt8 :=
  let (out, off, carryRev, _) := hexdumpStepChunk 0 [] 0 bs
  listApp out (hexdumpFlushCarry off carryRev)

/-! ## 2. Pure-Ix O(1)-State Streaming Actor State Machine & Driver (`runStreamHexdump`) -/

/-- State machine for `runStreamHexdump` (`init` MUST remain nullary constructor tag 0).
`waitIn` holds strictly O(1) persistent state `(off, carryRev, carryLen)` with
`carryRev.length < 16`; `sendPending` and `sendFlush` lazily drain `pending : List UInt8` via
`IxOS.Util.splitBytesSlice maxChunkBytes` with zero 64-chunk truncation cap. -/
inductive HexdumpState where
  | init
  | waitIn      (off : UInt64) (carryRev : List UInt8) (carryLen : UInt64)
                (outBytes outChunks : UInt64)
  | sendPending (off : UInt64) (carryRev : List UInt8) (carryLen : UInt64)
                (pending : List UInt8) (outBytes outChunks : UInt64)
  | sendFlush   (pending : List UInt8) (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **0-Arg O(1)-State Streaming Canonical `hexdump -C`** actor driver
(`ix-hexdump`, `capStreamXform`):
- Expects startup `StreamActorEvent.init` (fails closed with `errInval = 22` on any other
  startup event, including unexpected `StreamConfig`).
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Feeds each incoming `StreamMsg.chunk` through `hexdumpStepChunk`, slicing emitted rows
  lazily via `IxOS.Util.splitBytesSlice maxChunkBytes` (guaranteeing `1..4093`B per `PF_R`
  chunk with zero 64-chunk cap).
- On `StreamMsg.eof`, flushes any non-empty partial row via `hexdumpFlushCarry`, slices lazily
  if needed, sends `StreamMsg.eof outBytes outChunks`, logs `tag=722 (outBytes, outChunks)`,
  and exits `0`.
- On `StreamMsg.err e`, forwards `StreamMsg.err e` on `ch1`, logs `tag=709 (e, 0)`, and exits
  `e`. On downstream `EPIPE` or upstream receive error, exits `32`. -/
def runStreamHexdump (st : HexdumpState) (ev : StreamActorEvent) :
    StreamActorStep HexdumpState :=
  match st with
  | HexdumpState.init =>
    match ev with
    | StreamActorEvent.init =>
      StreamActorStep.recv 0 (HexdumpState.waitIn 0 [] 0 0 0)
    | _ => StreamActorStep.exit errInval
  | HexdumpState.waitIn off carryRev carryLen outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        let (outList, off', carryRev', carryLen') :=
          hexdumpStepChunk off carryRev carryLen data.data.toList
        match outList with
        | [] =>
          StreamActorStep.recv 0
            (HexdumpState.waitIn off' carryRev' carryLen' outBytes outChunks)
        | _ :: _ =>
          let (head, tail) := splitBytesSlice maxChunkBytes outList
          let n := listLenU64 head
          StreamActorStep.sendFrozen 1
            (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
            (HexdumpState.sendPending off' carryRev' carryLen' tail (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        let flushed := hexdumpFlushCarry off carryRev
        match flushed with
        | [] =>
          StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
            (HexdumpState.afterEof outBytes outChunks)
        | _ :: _ =>
          let (head, tail) := splitBytesSlice maxChunkBytes flushed
          let n := listLenU64 head
          StreamActorStep.sendFrozen 1
            (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
            (HexdumpState.sendFlush tail (outBytes + n) (outChunks + 1))
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (HexdumpState.afterErr e)
    | _ => StreamActorStep.exit 32
  | HexdumpState.sendPending off carryRev carryLen pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0
          (HexdumpState.waitIn off carryRev carryLen outBytes outChunks)
      | _ :: _ =>
        let (head, tail) := splitBytesSlice maxChunkBytes pending
        let n := listLenU64 head
        StreamActorStep.sendFrozen 1
          (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
          (HexdumpState.sendPending off carryRev carryLen tail (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | HexdumpState.sendFlush pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (HexdumpState.afterEof outBytes outChunks)
      | _ :: _ =>
        let (head, tail) := splitBytesSlice maxChunkBytes pending
        let n := listLenU64 head
        StreamActorStep.sendFrozen 1
          (StreamMsg.chunk outChunks (ByteArray.mk head.toArray))
          (HexdumpState.sendFlush tail (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | HexdumpState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 722 outBytes outChunks (HexdumpState.done 0)
    | _ => StreamActorStep.exit 32
  | HexdumpState.afterErr e =>
    StreamActorStep.log 709 e 0 (HexdumpState.done e)
  | HexdumpState.done code =>
    StreamActorStep.exit code

/-! ## 3. Machine-Checked Formal Soundness, O(1)-Carry, Chunk-Invariance & Bounds Proofs -/

private theorem u64Eq_iff (a b : UInt64) : u64Eq a b = true ↔ a = b := by
  unfold u64Eq
  by_cases h : a = b
  · subst h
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

private theorem asciiPrintByte_spec (b : UInt8) :
    asciiPrintByte b = if 31 < b.toNat ∧ b.toNat < 127 then b else 46 := by
  have hb256 : b.toNat < 256 := b.toBitVec.isLt
  have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have h1 : u64Lt 31 b.toUInt64 = decide (31 < b.toNat) := by
    rw [u64Lt_eq_decide (by decide) (by omega), hb64]; rfl
  have h2 : u64Lt b.toUInt64 127 = decide (b.toNat < 127) := by
    rw [u64Lt_eq_decide (by omega) (by decide), hb64]; rfl
  unfold asciiPrintByte
  simp [h1, h2]

/-- Exact specification on printable ASCII (`' '..'~'`, `32..126`): preserved verbatim. -/
theorem asciiPrintByte_printable (b : UInt8) (hlo : 32 ≤ b.toNat) (hhi : b.toNat ≤ 126) :
    asciiPrintByte b = b := by
  rw [asciiPrintByte_spec]
  have hr : 31 < b.toNat ∧ b.toNat < 127 := ⟨by omega, by omega⟩
  simp [hr]

/-- Exact specification on non-printable bytes (`< 32` or `> 126`): mapped to `'.'` (`46`). -/
theorem asciiPrintByte_nonprintable (b : UInt8) (h : b.toNat < 32 ∨ 126 < b.toNat) :
    asciiPrintByte b = 46 := by
  rw [asciiPrintByte_spec]
  have hnot : ¬ (31 < b.toNat ∧ b.toNat < 127) := by omega
  simp [hnot]

private theorem hexSlot1Rev_acc (acc bs : List UInt8) :
    ((hexSlot1Rev [] bs).1 ++ acc, (hexSlot1Rev [] bs).2) = hexSlot1Rev acc bs := by
  cases bs <;> rfl

private theorem hexSlot1Rev_len (acc bs : List UInt8) :
    (hexSlot1Rev acc bs).1.length = acc.length + 3 := by
  cases bs <;> simp [hexSlot1Rev]

private theorem hexSlots2Rev_acc (acc bs : List UInt8) :
    ((hexSlots2Rev [] bs).1 ++ acc, (hexSlots2Rev [] bs).2) = hexSlots2Rev acc bs := by
  unfold hexSlots2Rev
  rw [← hexSlot1Rev_acc acc bs]
  dsimp only
  rw [← hexSlot1Rev_acc ((hexSlot1Rev [] bs).1 ++ acc) (hexSlot1Rev [] bs).2]
  rw [← hexSlot1Rev_acc (hexSlot1Rev [] bs).1 (hexSlot1Rev [] bs).2]
  simp [List.append_assoc]

private theorem hexSlots2Rev_len (acc bs : List UInt8) :
    (hexSlots2Rev acc bs).1.length = acc.length + 6 := by
  unfold hexSlots2Rev
  rw [hexSlot1Rev_len, hexSlot1Rev_len]

private theorem hexSlots4Rev_acc (acc bs : List UInt8) :
    ((hexSlots4Rev [] bs).1 ++ acc, (hexSlots4Rev [] bs).2) = hexSlots4Rev acc bs := by
  unfold hexSlots4Rev
  rw [← hexSlots2Rev_acc acc bs]
  dsimp only
  rw [← hexSlots2Rev_acc ((hexSlots2Rev [] bs).1 ++ acc) (hexSlots2Rev [] bs).2]
  rw [← hexSlots2Rev_acc (hexSlots2Rev [] bs).1 (hexSlots2Rev [] bs).2]
  simp [List.append_assoc]

private theorem hexSlots4Rev_len (acc bs : List UInt8) :
    (hexSlots4Rev acc bs).1.length = acc.length + 12 := by
  unfold hexSlots4Rev
  rw [hexSlots2Rev_len, hexSlots2Rev_len]

private theorem hexSlots8Rev_acc (acc bs : List UInt8) :
    ((hexSlots8Rev [] bs).1 ++ acc, (hexSlots8Rev [] bs).2) = hexSlots8Rev acc bs := by
  unfold hexSlots8Rev
  rw [← hexSlots4Rev_acc acc bs]
  dsimp only
  rw [← hexSlots4Rev_acc ((hexSlots4Rev [] bs).1 ++ acc) (hexSlots4Rev [] bs).2]
  rw [← hexSlots4Rev_acc (hexSlots4Rev [] bs).1 (hexSlots4Rev [] bs).2]
  simp [List.append_assoc]

private theorem hexSlots8Rev_len (acc bs : List UInt8) :
    (hexSlots8Rev acc bs).1.length = acc.length + 24 := by
  unfold hexSlots8Rev
  rw [hexSlots4Rev_len, hexSlots4Rev_len]

private theorem asciiColRev_acc (acc bs : List UInt8) :
    (bs.map asciiPrintByte).reverse ++ acc = asciiColRev acc bs := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    simp only [asciiColRev, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact ih (asciiPrintByte b :: acc)

private theorem asciiColRev_len (acc bs : List UInt8) :
    (asciiColRev acc bs).length = acc.length + bs.length := by
  rw [← asciiColRev_acc, List.length_append, List.length_reverse, List.length_map]
  omega

private theorem formatHexRowRev_acc (outRev : List UInt8) (off : UInt64) (row : List UInt8) :
    (formatHexRow off row).reverse ++ outRev = formatHexRowRev outRev off row := by
  have hrev : (formatHexRow off row).reverse = formatHexRowRev [] off row := by
    simp [formatHexRow, revAcc_eq]
  rw [hrev]
  unfold formatHexRowRev
  dsimp only
  have ha0 : 32 :: 32 :: revAcc outRev (u32ToHex8Bytes off) =
      (32 :: 32 :: revAcc [] (u32ToHex8Bytes off)) ++ outRev := by
    simp [revAcc_eq]
  rw [ha0]
  rw [← hexSlots8Rev_acc ((32 :: 32 :: revAcc [] (u32ToHex8Bytes off)) ++ outRev) row]
  rw [← hexSlots8Rev_acc (32 :: 32 :: revAcc [] (u32ToHex8Bytes off)) row]
  dsimp only
  have hmid :
      32 :: ((hexSlots8Rev [] row).1 ++ ((32 :: 32 :: revAcc [] (u32ToHex8Bytes off)) ++ outRev)) =
      (32 :: ((hexSlots8Rev [] row).1 ++ (32 :: 32 :: revAcc [] (u32ToHex8Bytes off)))) ++ outRev := by
    simp [List.append_assoc]
  rw [hmid]
  rw [← hexSlots8Rev_acc
    ((32 :: ((hexSlots8Rev [] row).1 ++ (32 :: 32 :: revAcc [] (u32ToHex8Bytes off)))) ++ outRev)
    (hexSlots8Rev [] row).2]
  rw [← hexSlots8Rev_acc
    (32 :: ((hexSlots8Rev [] row).1 ++ (32 :: 32 :: revAcc [] (u32ToHex8Bytes off))))
    (hexSlots8Rev [] row).2]
  dsimp only
  rw [← asciiColRev_acc _ row, ← asciiColRev_acc _ row]
  simp [List.append_assoc]

/-- Exact row byte length: every formatted `hexdump -C` row has length `63 + row.length`. -/
theorem formatHexRow_length (off : UInt64) (row : List UInt8) :
    (formatHexRow off row).length = 63 + row.length := by
  unfold formatHexRow formatHexRowRev
  rw [revAcc_eq, List.append_nil, List.length_reverse]
  simp only [List.length_cons]
  rw [asciiColRev_len]
  simp only [List.length_cons]
  rw [hexSlots8Rev_len]
  simp only [List.length_cons]
  rw [hexSlots8Rev_len]
  simp only [List.length_cons, revAcc_eq, List.append_nil, List.length_reverse,
    u32ToHex8Bytes_length]
  omega

/-- Full 16-byte rows always format to exact length `79` bytes (`hexdump -C` canonical width). -/
theorem formatHexRow_full_length (off : UInt64) (row : List UInt8) (h : row.length = 16) :
    (formatHexRow off row).length = 79 := by
  rw [formatHexRow_length, h]

/-- Flushing an empty carry emits `[]`. -/
theorem hexdumpFlushCarry_nil (off : UInt64) : hexdumpFlushCarry off [] = [] := rfl

/-- Stepping an empty chunk emits `[]` and preserves `(off, carryRev, carryLen)`. -/
theorem hexdumpStepChunk_nil (off : UInt64) (carryRev : List UInt8) (carryLen : UInt64) :
    hexdumpStepChunk off carryRev carryLen [] = ([], off, carryRev, carryLen) := rfl

/-- Empty input produces empty output. -/
theorem hexdumpAll_nil : hexdumpAll [] = [] := rfl

private theorem hexdumpStepRev_carry_lt_16 (outRev : List UInt8) (off : UInt64)
    (carryRev : List UInt8) (carryLen : UInt64) (bs : List UInt8)
    (hlt : carryRev.length < 16) (hlen : carryLen.toNat = carryRev.length) :
    let r := hexdumpStepRev outRev off carryRev carryLen bs
    r.2.2.1.length < 16 ∧ r.2.2.2.toNat = r.2.2.1.length := by
  induction bs generalizing outRev off carryRev carryLen with
  | nil =>
    simp [hexdumpStepRev]
    exact ⟨hlt, hlen⟩
  | cons b rest ih =>
    unfold hexdumpStepRev
    by_cases h16 : u64Eq (carryLen + 1) 16 = true
    · simp only [h16, ↓reduceIte]
      exact ih (formatHexRowRev outRev off (revAcc [] (b :: carryRev))) (off + 16) [] 0
        (by decide) rfl
    · simp only [h16, Bool.false_eq_true, ↓reduceIte]
      have hne : carryLen + 1 ≠ 16 := fun heq => h16 ((u64Eq_iff (carryLen + 1) 16).mpr heq)
      have hadd : (carryLen + 1).toNat = carryLen.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hneNat : (carryLen + 1).toNat ≠ 16 := fun h =>
        hne (UInt64.toNat_inj.mp h)
      have hlt' : (b :: carryRev).length < 16 := by
        simp only [List.length_cons]
        omega
      have hlen' : (carryLen + 1).toNat = (b :: carryRev).length := by
        simp only [List.length_cons]
        omega
      exact ih outRev off (b :: carryRev) (carryLen + 1) hlt' hlen'

/-- **O(1) persistent carry invariant:** if `carryRev.length < 16` and
`carryLen.toNat = carryRev.length`, then after stepping any chunk `bs` of arbitrary length,
`carryRev'.length < 16` and `carryLen'.toNat = carryRev'.length`. -/
theorem hexdumpStep_carry_lt_16 (off : UInt64) (carryRev : List UInt8) (carryLen : UInt64)
    (bs : List UInt8) (hlt : carryRev.length < 16) (hlen : carryLen.toNat = carryRev.length) :
    let (_, _, carryRev', carryLen') := hexdumpStepChunk off carryRev carryLen bs
    carryRev'.length < 16 ∧ carryLen'.toNat = carryRev'.length :=
  hexdumpStepRev_carry_lt_16 [] off carryRev carryLen bs hlt hlen

private theorem hexdumpStepRev_outRev (outRev : List UInt8) (off : UInt64)
    (carryRev : List UInt8) (carryLen : UInt64) (bs : List UInt8) :
    (let r := hexdumpStepRev [] off carryRev carryLen bs
     (outRev.reverse ++ r.1, r.2.1, r.2.2.1, r.2.2.2)) =
      hexdumpStepRev outRev off carryRev carryLen bs := by
  induction bs generalizing outRev off carryRev carryLen with
  | nil =>
    simp [hexdumpStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold hexdumpStepRev
    by_cases h16 : u64Eq (carryLen + 1) 16 = true
    · simp only [h16, ↓reduceIte]
      let row := revAcc [] (b :: carryRev)
      rw [← ih (formatHexRowRev outRev off row) (off + 16) [] 0]
      rw [← ih (formatHexRowRev [] off row) (off + 16) [] 0]
      have h1 : (formatHexRowRev outRev off row).reverse =
          outRev.reverse ++ formatHexRow off row := by
        rw [← formatHexRowRev_acc outRev off row, List.reverse_append, List.reverse_reverse]
      have h2 : (formatHexRowRev [] off row).reverse = formatHexRow off row := by
        simp [formatHexRow, revAcc_eq]
      dsimp only
      rw [h1, h2, List.append_assoc]
    · simp only [h16, Bool.false_eq_true, ↓reduceIte]
      exact ih outRev off (b :: carryRev) (carryLen + 1)

private theorem hexdumpStepRev_append (outRev : List UInt8) (off : UInt64)
    (carryRev : List UInt8) (carryLen : UInt64) (bs1 bs2 : List UInt8) :
    let r1 := hexdumpStepRev outRev off carryRev carryLen bs1
    let r2 := hexdumpStepRev [] r1.2.1 r1.2.2.1 r1.2.2.2 bs2
    (r1.1 ++ r2.1, r2.2.1, r2.2.2.1, r2.2.2.2) =
      hexdumpStepRev outRev off carryRev carryLen (bs1 ++ bs2) := by
  induction bs1 generalizing outRev off carryRev carryLen with
  | nil =>
    simp only [List.nil_append, hexdumpStepRev, revAcc_eq, List.append_nil]
    exact hexdumpStepRev_outRev outRev off carryRev carryLen bs2
  | cons b rest ih =>
    simp only [List.cons_append, hexdumpStepRev]
    by_cases h16 : u64Eq (carryLen + 1) 16 = true
    · simp only [h16, ↓reduceIte]
      exact ih (formatHexRowRev outRev off (revAcc [] (b :: carryRev))) (off + 16) [] 0
    · simp only [h16, Bool.false_eq_true, ↓reduceIte]
      exact ih outRev off (b :: carryRev) (carryLen + 1)

/-- **Chunk-boundary invariance of streaming `hexdumpStepChunk`:** splitting any byte stream
across arbitrary chunk boundaries `bs1 ++ bs2` produces the exact same emitted bytes, offset,
carry buffer, and carry length as processing `bs1 ++ bs2` in one step. -/
theorem hexdumpStep_append (off : UInt64) (carryRev : List UInt8) (carryLen : UInt64)
    (bs1 bs2 : List UInt8) :
    let (out1, off1, carry1, len1) := hexdumpStepChunk off carryRev carryLen bs1
    let (out2, off2, carry2, len2) := hexdumpStepChunk off1 carry1 len1 bs2
    (out1 ++ out2, off2, carry2, len2) =
      hexdumpStepChunk off carryRev carryLen (bs1 ++ bs2) :=
  hexdumpStepRev_append [] off carryRev carryLen bs1 bs2

/-- **End-to-end streaming chunk invariance:** streaming `bs1` then `bs2` and flushing the
final carry produces the exact same output bytes as `hexdumpAll (bs1 ++ bs2)`. -/
theorem hexdumpAll_chunk_invariant (bs1 bs2 : List UInt8) :
    let (out1, off1, carry1, len1) := hexdumpStepChunk 0 [] 0 bs1
    let (out2, off2, carry2, _) := hexdumpStepChunk off1 carry1 len1 bs2
    out1 ++ out2 ++ hexdumpFlushCarry off2 carry2 = hexdumpAll (bs1 ++ bs2) := by
  unfold hexdumpAll
  have h := hexdumpStep_append 0 [] 0 bs1 bs2
  dsimp only at h ⊢
  rw [← h, listApp_eq]

/-- Startup transition: on `StreamActorEvent.init`, `runStreamHexdump` immediately begins
receiving on `ch0` with offset `0`, empty carry, and zero counters. -/
theorem runStreamHexdump_init :
    runStreamHexdump HexdumpState.init StreamActorEvent.init =
    StreamActorStep.recv 0 (HexdumpState.waitIn 0 [] 0 0 0) := rfl

/-- Fail-closed startup: passing an unexpected `StreamConfig` to the 0-arg `ix-hexdump` actor
exits immediately with `errInval` (`22`). -/
theorem runStreamHexdump_rejects_cfg (cfg : StreamConfig) (info : UInt64) :
    runStreamHexdump HexdumpState.init (StreamActorEvent.okCfg cfg info) =
    StreamActorStep.exit errInval := rfl

/-- Upstream error propagation: `StreamMsg.err e` is forwarded downstream on `ch1` and
transitions to `afterErr e`. -/
theorem runStreamHexdump_err_propagates (off : UInt64) (carryRev : List UInt8)
    (carryLen outBytes outChunks e info : UInt64) :
    runStreamHexdump (HexdumpState.waitIn off carryRev carryLen outBytes outChunks)
      (StreamActorEvent.okObj (StreamMsg.err e) info) =
    StreamActorStep.sendFrozen 1 (StreamMsg.err e) (HexdumpState.afterErr e) := rfl

/-- Upstream receive error during `waitIn` exits immediately with `32`. -/
theorem runStreamHexdump_epipe_waitIn (off : UInt64) (carryRev : List UInt8)
    (carryLen outBytes outChunks code : UInt64) :
    runStreamHexdump (HexdumpState.waitIn off carryRev carryLen outBytes outChunks)
      (StreamActorEvent.err code) =
    StreamActorStep.exit 32 := rfl

/-- Downstream `EPIPE` during `sendPending` exits immediately with `32`. -/
theorem runStreamHexdump_epipe_sendPending (off : UInt64) (carryRev : List UInt8)
    (carryLen : UInt64) (pending : List UInt8) (outBytes outChunks code : UInt64) :
    runStreamHexdump (HexdumpState.sendPending off carryRev carryLen pending outBytes outChunks)
      (StreamActorEvent.err code) =
    StreamActorStep.exit 32 := rfl

/-- Downstream `EPIPE` during `sendFlush` exits immediately with `32`. -/
theorem runStreamHexdump_epipe_sendFlush (pending : List UInt8)
    (outBytes outChunks code : UInt64) :
    runStreamHexdump (HexdumpState.sendFlush pending outBytes outChunks)
      (StreamActorEvent.err code) =
    StreamActorStep.exit 32 := rfl

/-- Downstream `EPIPE` during `afterEof` exits immediately with `32`. -/
theorem runStreamHexdump_epipe_afterEof (outBytes outChunks code : UInt64) :
    runStreamHexdump (HexdumpState.afterEof outBytes outChunks)
      (StreamActorEvent.err code) =
    StreamActorStep.exit 32 := rfl

/-- **Bounded non-empty chunk invariant on the executed `runStreamHexdump`:** every
`StreamMsg.chunk seq data` emitted by `runStreamHexdump` (across all states and events,
including arbitrary expansion across `sendPending` and `sendFlush`) satisfies
`1 ≤ data.size ∧ data.size ≤ maxChunkBytes.toNat` (`1..4093` bytes), guaranteeing class-57
slab safety and zero empty chunks. -/
theorem runStreamHexdump_chunk_bounded (st : HexdumpState) (ev : StreamActorEvent)
    (ch seq : UInt64) (data : ByteArray) (next : HexdumpState)
    (h : runStreamHexdump st ev =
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
    cases ev <;> simp [runStreamHexdump] at h
  | waitIn off carryRev carryLen outBytes outChunks =>
    cases ev with
    | okObj msg info =>
      cases msg with
      | chunk inSeq inData =>
        dsimp only [runStreamHexdump] at h
        cases hout : (hexdumpStepChunk off carryRev carryLen inData.data.toList).1 with
        | nil => simp [hout] at h
        | cons b bs =>
          simp only [hout] at h
          injection h with _ hmsg _
          injection hmsg with _ hdata
          subst hdata
          exact hSliceBounds b bs
      | eof _ _ =>
        dsimp only [runStreamHexdump] at h
        cases hfl : hexdumpFlushCarry off carryRev with
        | nil => simp [hfl] at h
        | cons b bs =>
          simp only [hfl] at h
          injection h with _ hmsg _
          injection hmsg with _ hdata
          subst hdata
          exact hSliceBounds b bs
      | err _ => simp [runStreamHexdump] at h
    | _ => simp [runStreamHexdump] at h
  | sendPending off carryRev carryLen pending outBytes outChunks =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamHexdump] at h
      cases pending with
      | nil => cases h
      | cons b bs =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hSliceBounds b bs
    | _ => simp [runStreamHexdump] at h
  | sendFlush pending outBytes outChunks =>
    cases ev with
    | okWord _ =>
      dsimp only [runStreamHexdump] at h
      cases pending with
      | nil => cases h
      | cons b bs =>
        injection h with _ hmsg _
        injection hmsg with _ hdata
        subst hdata
        exact hSliceBounds b bs
    | _ => simp [runStreamHexdump] at h
  | afterEof _ _ =>
    cases ev <;> simp [runStreamHexdump] at h
  | afterErr _ => simp [runStreamHexdump] at h
  | done _ => simp [runStreamHexdump] at h

end IxOS.Util.Hexdump
