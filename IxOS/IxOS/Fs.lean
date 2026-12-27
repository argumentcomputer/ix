import IxOS.Types

/-!
# `IxOS.Fs` — Reusable Pure-Ix Capability Filesystem Client Library

Provides the canonical native-`IxCC` filesystem wire protocol (`FsReq` / `FsResp`), explicit
directory capabilities (`DirCap`), streaming `PF_R` text/byte statistics (`TextStats`),
chunked multi-slab file helpers (`splitChunks`, `repeatBytes`), and a reusable actor driver
(`runFsActor`) so 100% pure Ix SIPs can read, write, stream > 4 KiB multi-chunk files, and
forward zero-copy `PF_R` page-cache responses to `EntryKind.pure` functions without writing
any C or repeating low-level IPC send/recv state machines.

## Design Properties
- **FS-agnostic & zero ambient authority:** Every operation targets an explicit `DirCap`
  (naming the actor's Monitor-bound `(reqChan, respChan)` channel pair). The exact same
  compiled Ix SIP works unchanged against `linux_fs_sip` (`--mount`), an attenuated read-only
  subdirectory `DirCap`, an in-memory `MockFS` SIP, or a Stage 3 VirtIO-blk FS SIP.
- **Native `IxCC` ABI & α-invariant Ixon v5 type pins:** `FsReq` and `FsResp` carry zero
  nullary constructors (every message is a uniform heap cell at slab offset `640`), match
  `IxOS/tender/ixos_fs_abi.h` bit-for-bit, and pin the exact 256-bit Ixon v5 hashes
  `fsReqTypeHash` and `fsRespTypeHash`.
- **`IxCC`-friendly pure `Init` subset:** Uses `UInt64`/`UInt8` branchless comparisons
  (`u8Eq`/`u64Eq`) and structural recursion so `ix` -> `ixcc --ixos` compiles every helper
  directly to trap-free x86-64 with zero `NatLib` requirements.
- **Machine-checked chunk invariance (`TextStats.updateList_append`) & bit-packing roundtrip
  (`TextStats.unpack_pack`):** Proves that streaming chunk-by-chunk across `maxChunkBytes`
  (4,093-byte) `PF_R` slabs produces the exact same `(bytes, words, lines, byteSum)` as
  scanning the entire file at once.
-/

namespace IxOS.Fs

/-! ## 1. Canonical Wire Protocol (`FsReq` / `FsResp`) & Pinned Ixon v5 Type Hashes -/

/-- Canonical IxOS filesystem request ADT (tags `0..8`; no nullary constructors so every
request is a uniform `IxCC` heap cell at slab offset `640`).
Real α-invariant 256-bit Ixon v5 hash:
`0f22d48242134e756cd13da950e3dd121464c03bff1d9573bf884d990321a644`. -/
inductive FsReq where
  | stat       (path : String)
  | read       (path : String) (offset len : UInt64)
  | write      (path : String) (offset flags : UInt64) (data : ByteArray)
  | readdir    (path : String)
  | mkdir      (path : String)
  | unlink     (path : String) (isDir : UInt64)
  | rename     (oldPath newPath : String)
  | mintSubdir (path : String) (writable : UInt64)
  | quit       (code : UInt64)

/-- Canonical IxOS filesystem response ADT (tags `0..5`; no nullary constructors so every
response is a uniform `PF_R` `IxCC` heap cell at slab offset `640`).
Real α-invariant 256-bit Ixon v5 hash:
`cf4df866a540dd59515d77fa53174b505d133c0dd60d5a052e2e609b9e5bcd45`. -/
inductive FsResp where
  | okStat   (kind size mtime : UInt64)
  | okBytes  (size mtime : UInt64) (data : ByteArray)
  | okWrite  (written : UInt64)
  | okUnit   (code : UInt64)
  | okSubdir (subReqCid subRespCid : UInt64)
  | err      (errno : UInt64)

/-- Pinned α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `FsReq` (matches `IXOS_FS_REQ_TYPE`). -/
def fsReqTypeHash : Digest :=
  { w0 := 0x1cfa2f781a7bf192
    w1 := 0x05370d8303a0c079
    w2 := 0x4306d6294b9cc4ee
    w3 := 0x8e58e2b487d65935 }

/-- Pinned α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `FsResp` (matches `IXOS_FS_RESP_TYPE`). -/
def fsRespTypeHash : Digest :=
  { w0 := 0x46155eca05af60ed
    w1 := 0x123f23ddddcd2762
    w2 := 0xabcf0decfb826702
    w3 := 0xb028a62dbfc42cf4 }

/-! ## 2. Protocol Constants & Explicit `DirCap` Handle -/

/-- Maximum single-slab `ByteArray` payload (`IxCC` size class 57: 4,096 words − 3 header words).
Files larger than `maxChunkBytes` are read/written automatically in multi-chunk loops by
`FsAction.readStatsAll` and `FsAction.writeAll`. -/
def maxChunkBytes : UInt64 := 4093

/-- Write open flags matching `IxOS/tender/ixos_abi.h` (`IXOS_FS_O_*`). -/
def openCreate      : UInt64 := 1
def openTrunc       : UInt64 := 2
def openCreateTrunc : UInt64 := 3
def openAtomic      : UInt64 := 4

/-- Node kinds returned by `FsResp.okStat` (matching `IXOS_FS_KIND_*`). -/
def kindFile : UInt64 := 1
def kindDir  : UInt64 := 2

/-- Positive POSIX error numbers returned in `FsResp.err`. -/
def errPerm   : UInt64 := 1
def errNoEnt  : UInt64 := 2
def errNoMem  : UInt64 := 12
def errAcces  : UInt64 := 13
def errExist  : UInt64 := 17
def errNotDir : UInt64 := 20
def errIsDir  : UInt64 := 21
def errInval  : UInt64 := 22
def errLoop   : UInt64 := 40

/-- Explicit directory capability handle naming an actor's Monitor-bound `(reqChan, respChan)`
channel pair. Carries zero ambient authority: an Ix program can only access files beneath the
attenuated FS SIP endpoint wired to these channels. -/
structure DirCap where
  reqChan  : UInt64
  respChan : UInt64

namespace DirCap

/-- Standard primary `DirCap` bound on actor channels `(0, 1)`. -/
def root : DirCap := { reqChan := 0, respChan := 1 }

/-- Build a `stat` request relative to this `DirCap`. -/
def statReq (path : String) : FsReq := FsReq.stat path

/-- Build a chunked `read` request at `offset` for up to `len` bytes. -/
def readReq (path : String) (offset : UInt64 := 0) (len : UInt64 := maxChunkBytes) : FsReq :=
  FsReq.read path offset len

/-- Build an atomic copy-on-write single-chunk `write` request (`IXOS_FS_O_ATOMIC`). -/
def writeAtomicReq (path : String) (data : ByteArray) : FsReq :=
  FsReq.write path 0 openAtomic data

/-- Build a positional `write` chunk request: chunk 0 creates/truncates (`openCreateTrunc`),
subsequent chunks (`isFirst = false`) `pwrite` in place at `offset` with flags `0`. -/
def writeChunkReq (path : String) (offset : UInt64) (data : ByteArray) (isFirst : Bool) : FsReq :=
  FsReq.write path offset (if isFirst then openCreateTrunc else 0) data

/-- Build a sorted `readdir` request. -/
def readdirReq (path : String := ".") : FsReq := FsReq.readdir path

/-- Build a `mkdir` request. -/
def mkdirReq (path : String) : FsReq := FsReq.mkdir path

/-- Build a file `unlink` request (`isDir = 0`). -/
def unlinkFileReq (path : String) : FsReq := FsReq.unlink path 0

/-- Build an empty-directory `rmdir` request (`isDir = 1`). -/
def rmdirReq (path : String) : FsReq := FsReq.unlink path 1

/-- Build an atomic `rename` request. -/
def renameReq (oldPath newPath : String) : FsReq := FsReq.rename oldPath newPath

/-- Build an attenuated `mintSubdir` request (`writable = false` for read-only). -/
def mintSubdirReq (path : String) (writable : Bool) : FsReq :=
  FsReq.mintSubdir path (if writable then 1 else 0)

/-- Build a clean FS driver `quit` request (honored only on the root `DirCap`). -/
def quitReq : FsReq := FsReq.quit 0

end DirCap

/-! ## 3. Branchless Word Predicates, Chunk Builders & Streaming `TextStats` -/

/-- Branchless `UInt8` equality avoiding `Nat.beq` lowering in `IxCC`. -/
def u8Eq (a b : UInt8) : Bool :=
  match (a ^^^ b).toNat with
  | 0 => true
  | _ + 1 => false

/-- Branchless `UInt64` equality avoiding `Nat.beq` lowering in `IxCC`. -/
def u64Eq (a b : UInt64) : Bool :=
  match (a ^^^ b).toNat with
  | 0 => true
  | _ + 1 => false

/-- Branchless `UInt64` strict less-than for `< 2^63` values (avoids `Nat.blt` lowering in `IxCC`). -/
def u64Lt (a b : UInt64) : Bool :=
  u64Eq ((b - a) >>> (63 : UInt64)) 0 && !u64Eq a b

/-- ASCII whitespace predicate (`' '`, `\t`, `\n`, `\r`). -/
def isSpaceByte (b : UInt8) : Bool :=
  u8Eq b 32 || u8Eq b 9 || u8Eq b 10 || u8Eq b 13

/-- ASCII line-feed (`\n`) predicate. -/
def isNewlineByte (b : UInt8) : Bool :=
  u8Eq b 10

/-- Streaming file statistics accumulated across one or many zero-copy `PF_R` chunks. -/
structure TextStats where
  bytes : UInt64
  words : UInt64
  lines : UInt64
  bsum  : UInt64
  inW   : Bool

namespace TextStats

/-- Initial zero statistics before scanning any bytes. -/
def empty : TextStats :=
  { bytes := 0, words := 0, lines := 0, bsum := 0, inW := false }

/-- Advance `TextStats` by one byte. -/
def stepByte (st : TextStats) (b : UInt8) : TextStats :=
  let bytes' := st.bytes + 1
  let bsum'  := st.bsum + b.toUInt64
  let lines' := if isNewlineByte b then st.lines + 1 else st.lines
  if isSpaceByte b then
    { bytes := bytes', words := st.words, lines := lines', bsum := bsum', inW := false }
  else
    let words' := if st.inW then st.words else st.words + 1
    { bytes := bytes', words := words', lines := lines', bsum := bsum', inW := true }

/-- Advance `TextStats` across a list of bytes. -/
def updateList (st : TextStats) : List UInt8 → TextStats
  | [] => st
  | b :: rest => updateList (stepByte st b) rest

/-- Advance `TextStats` across a `ByteArray` chunk (zero-copy over `PF_R` slabs). -/
def updateBytes (st : TextStats) (bs : ByteArray) : TextStats :=
  updateList st bs.data.toList

/-- Compute `TextStats` for a single `ByteArray`. -/
def ofBytes (bs : ByteArray) : TextStats :=
  updateBytes empty bs

/-- Pack `(bytes, words, lines, bsum)` into a 63-bit immediate `UInt64` (`< 2^63`, bit 62 = 0):
- bits `0..23`:  `bsum  &&& 0xFFFFFF`
- bits `24..39`: `bytes &&& 0xFFFF`
- bits `40..51`: `words &&& 0xFFF`
- bits `52..61`: `lines &&& 0x3FF` -/
def pack (st : TextStats) : UInt64 :=
  (st.bsum &&& (0xFFFFFF : UInt64)) |||
  ((st.bytes &&& (0xFFFF : UInt64)) <<< (24 : UInt64)) |||
  ((st.words &&& (0xFFF : UInt64)) <<< (40 : UInt64)) |||
  ((st.lines &&& (0x3FF : UInt64)) <<< (52 : UInt64))

/-- Pack a positive error number into the bit-62 error sentinel word. -/
def packErr (e : UInt64) : UInt64 :=
  ((1 : UInt64) <<< (62 : UInt64)) ||| (e &&& (0xFFFF : UInt64))

def unpackSum   (packed : UInt64) : UInt64 := packed &&& (0xFFFFFF : UInt64)
def unpackBytes (packed : UInt64) : UInt64 := (packed >>> (24 : UInt64)) &&& (0xFFFF : UInt64)
def unpackWords (packed : UInt64) : UInt64 := (packed >>> (40 : UInt64)) &&& (0xFFF : UInt64)
def unpackLines (packed : UInt64) : UInt64 := (packed >>> (52 : UInt64)) &&& (0x3FF : UInt64)

/-- **Chunk-boundary invariance theorem:** streaming `TextStats` across any split `bs₁ ++ bs₂`
(such as 4,093-byte `PF_R` slabs from `FsAction.readStatsAll`) produces the exact same
`(bytes, words, lines, bsum, inW)` as scanning the whole concatenated file at once. -/
theorem updateList_append (st : TextStats) (bs₁ bs₂ : List UInt8) :
    updateList (updateList st bs₁) bs₂ = updateList st (bs₁ ++ bs₂) := by
  induction bs₁ generalizing st with
  | nil => rfl
  | cons b rest ih => exact ih (stepByte st b)

private theorem testBit_eq_false_of_lt {n k i : Nat} (hn : n < 2 ^ k) (hki : k ≤ i) :
    n.testBit i = false := by
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hki
  have hlt : n < 2 ^ i := Nat.lt_of_lt_of_le hn hpow
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  rfl

/-- **Bit-packing roundtrip theorem:** `pack` / `unpack*` recover every field losslessly
whenever `(bsum, bytes, words, lines)` fit in `(24, 16, 12, 10)` bits. -/
theorem unpack_pack (st : TextStats)
    (hSum : st.bsum.toNat < 2 ^ 24)
    (hBytes : st.bytes.toNat < 2 ^ 16)
    (hWords : st.words.toNat < 2 ^ 12)
    (hLines : st.lines.toNat < 2 ^ 10) :
    unpackSum (pack st) = st.bsum ∧
    unpackBytes (pack st) = st.bytes ∧
    unpackWords (pack st) = st.words ∧
    unpackLines (pack st) = st.lines := by
  have hM24 : (0xFFFFFF : UInt64).toNat = 2 ^ 24 - 1 := by decide
  have hM16 : (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 := by decide
  have hM12 : (0xFFF : UInt64).toNat = 2 ^ 12 - 1 := by decide
  have hM10 : (0x3FF : UInt64).toNat = 2 ^ 10 - 1 := by decide
  have hPackTb : ∀ j < 64, (pack st).toNat.testBit j =
      ((st.bsum.toNat.testBit j && decide (j < 24)) ||
       (decide (24 ≤ j) && (st.bytes.toNat.testBit (j - 24) && decide (j - 24 < 16))) ||
       (decide (40 ≤ j) && (st.words.toNat.testBit (j - 40) && decide (j - 40 < 12))) ||
       (decide (52 ≤ j) && (st.lines.toNat.testBit (j - 52) && decide (j - 52 < 10)))) := by
    intro j hj
    unfold pack
    simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      hM24, hM16, hM12, hM10, Nat.testBit_two_pow_sub_one,
      show (24 : UInt64).toNat % 64 = 24 by decide,
      show (40 : UInt64).toNat % 64 = 40 by decide,
      show (52 : UInt64).toNat % 64 = 52 by decide,
      hj, decide_true, Bool.true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    unfold unpackSum
    rw [UInt64.toNat_and, Nat.testBit_and, hM24, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 24
    · rw [hPackTb i (by omega)]
      simp [hi, decide_eq_false (by omega : ¬ 24 ≤ i),
        decide_eq_false (by omega : ¬ 40 ≤ i), decide_eq_false (by omega : ¬ 52 ≤ i)]
    · rw [decide_eq_false hi, Bool.and_false]
      exact (testBit_eq_false_of_lt hSum (k := 24) (by omega)).symm
  · apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    unfold unpackBytes
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight,
      hM16, Nat.testBit_two_pow_sub_one, show (24 : UInt64).toNat % 64 = 24 by decide]
    by_cases hi : i < 16
    · rw [hPackTb (24 + i) (by omega)]
      simp [hi, decide_eq_false (by omega : ¬ 24 + i < 24), (by omega : 24 ≤ 24 + i),
        (by omega : 24 + i - 24 = i), decide_eq_false (by omega : ¬ 40 ≤ 24 + i),
        decide_eq_false (by omega : ¬ 52 ≤ 24 + i)]
    · rw [decide_eq_false hi, Bool.and_false]
      exact (testBit_eq_false_of_lt hBytes (k := 16) (by omega)).symm
  · apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    unfold unpackWords
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight,
      hM12, Nat.testBit_two_pow_sub_one, show (40 : UInt64).toNat % 64 = 40 by decide]
    by_cases hi : i < 12
    · rw [hPackTb (40 + i) (by omega)]
      simp [hi, decide_eq_false (by omega : ¬ 40 + i < 24), (by omega : 24 ≤ 40 + i),
        decide_eq_false (by omega : ¬ 40 + i - 24 < 16), (by omega : 40 ≤ 40 + i),
        (by omega : 40 + i - 40 = i), decide_eq_false (by omega : ¬ 52 ≤ 40 + i)]
    · rw [decide_eq_false hi, Bool.and_false]
      exact (testBit_eq_false_of_lt hWords (k := 12) (by omega)).symm
  · apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    unfold unpackLines
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight,
      hM10, Nat.testBit_two_pow_sub_one, show (52 : UInt64).toNat % 64 = 52 by decide]
    by_cases hi : i < 10
    · rw [hPackTb (52 + i) (by omega)]
      simp [hi, decide_eq_false (by omega : ¬ 52 + i < 24), (by omega : 24 ≤ 52 + i),
        decide_eq_false (by omega : ¬ 52 + i - 24 < 16), (by omega : 40 ≤ 52 + i),
        decide_eq_false (by omega : ¬ 52 + i - 40 < 12), (by omega : 52 ≤ 52 + i),
        (by omega : 52 + i - 52 = i)]
    · rw [decide_eq_false hi, Bool.and_false]
      exact (testBit_eq_false_of_lt hLines (k := 10) (by omega)).symm

end TextStats

/-- **Pure zero-copy `PF_R` file analyzer (`EntryKind.pure`)**:
Accepts a raw `PF_R` `FsResp` pointer directly from the FS SIP's page cache and returns
packed `(bytes, words, lines, byteSum)` as an immediate `Nat`. -/
def analyzeResp (r : FsResp) : Nat :=
  match r with
  | FsResp.okBytes _ _ data => (TextStats.pack (TextStats.ofBytes data)).toNat
  | FsResp.err e => (TextStats.packErr e).toNat
  | _ => (TextStats.packErr errInval).toNat

/-! ### Multi-Chunk Byte Helpers (Pure `UInt64` Counters, Zero `NatLib`) -/

private def reverseAcc {α : Type} (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => reverseAcc (x :: acc) xs

private def appendRev {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => appendRev xs (x :: ys)

private theorem u64_sub_one_lt {x : UInt64} (h : 0 < x.toNat) : (x - 1).toNat < x.toNat := by
  have hle : (1 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr h
  rw [UInt64.toNat_sub_of_le x 1 hle]
  simp
  omega

private def repeatBytesGo (patRev : List UInt8) (rem : UInt64) (acc : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => acc
  | _ + 1 => repeatBytesGo patRev (rem - 1) (appendRev patRev acc)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Repeat `pat` `count` times (pure `UInt64` counter, zero `NatLib` primitives). -/
def repeatBytes (count : UInt64) (pat : List UInt8) : List UInt8 :=
  repeatBytesGo (reverseAcc [] pat) count []

private def takeChunkRev (rem : UInt64) (acc : List UInt8) :
    List UInt8 → List UInt8 × List UInt8
  | [] => (acc, [])
  | b :: bs =>
    match rem.toNat with
    | 0 => (acc, b :: bs)
    | _ + 1 => takeChunkRev (rem - 1) (b :: acc) bs

private def splitChunksGo (chunkCap fuel : UInt64) (rest : List UInt8)
    (acc : List ByteArray) : List ByteArray :=
  match rest with
  | [] => reverseAcc [] acc
  | b :: bs =>
    match _h : fuel.toNat with
    | 0 => reverseAcc [] acc
    | _ + 1 =>
      let (chunkRev, tail) := takeChunkRev chunkCap [] (b :: bs)
      let chunk := ByteArray.mk (reverseAcc [] chunkRev).toArray
      splitChunksGo chunkCap (fuel - 1) tail (chunk :: acc)
termination_by fuel.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Split a `List UInt8` into chunks of at most `chunkCap` bytes (default `maxChunkBytes` = 4,093)
as `List ByteArray`, ready for `FsAction.writeAll`. Uses a pure `UInt64` `maxChunks` counter
(default `512`, up to ~2 MiB) so `IxCC` emits zero `NatLib` calls. -/
def splitChunks (bs : List UInt8) (chunkCap : UInt64 := maxChunkBytes)
    (maxChunks : UInt64 := 512) : List ByteArray :=
  splitChunksGo chunkCap maxChunks bs []

/-- Repack a `PF_R` `ByteArray` chunk (`≤ maxChunkBytes`) into a fresh actor-owned `ByteArray`
so the incoming `PF_R` arena can be dropped immediately at the next actor step boundary
(`held_arenas ≤ 1` regardless of file size). Zero `NatLib`. -/
def cloneBytes (bs : ByteArray) : ByteArray :=
  ByteArray.mk bs.data.toList.toArray

private def concatChunksRev (accRev : List UInt8) : List ByteArray → List UInt8
  | [] => reverseAcc [] accRev
  | c :: rest => concatChunksRev (reverseAcc accRev c.data.toList) rest

/-- Flatten a list of `ByteArray` chunks (e.g. from `FsClientEvent.readBytesDone`) into a
single `List UInt8` in `O(N)` time and `O(1)` stack with zero single-cell size cap and zero
`NatLib` primitives. -/
def concatChunksBytes (chunks : List ByteArray) : List UInt8 :=
  concatChunksRev [] chunks

/-- Measure a `ByteArray`'s length as `UInt64` via structural list traversal (zero `NatLib`). -/
def byteArrayLenU64 (bs : ByteArray) : UInt64 :=
  let rec go (acc : UInt64) : List UInt8 → UInt64
    | [] => acc
    | _ :: rest => go (acc + 1) rest
  go 0 bs.data.toList

/-! ## 4. Reusable Pure-Ix FS Actor Driver (`runFsActor`) -/

/-- Low-level actor event matching `IxOS/tender/tender.c` `ixos_actor_entry` tags (`0..4`). -/
inductive FsActorEvent where
  | init
  | okWord  (val : UInt64)
  | okObj   (obj : FsReq) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : FsResp) (info : UInt64)

/-- Low-level actor step matching `IxOS/tender/tender.c` `ixos_actor_entry` tags (`0..8`). -/
inductive FsActorStep (S : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFrozen (chanIdx : UInt64) (val : FsReq) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : FsReq) (next : S)
  | recv       (chanIdx : UInt64) (next : S)
  | callWord   (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen (slotIdx : UInt64) (val : FsResp) (retOwned : UInt64) (next : S)
  | callOwned  (slotIdx : UInt64) (val : FsResp) (retOwned : UInt64) (next : S)

/-- High-level event delivered to user FS actors driven by `runFsActor` (hides low-level IPC
send-acknowledgment states and multi-chunk read/write loops). -/
inductive FsClientEvent where
  | start
  | resp          (r : FsResp)
  | writeDone     (totalWritten : UInt64)
  | readStatsDone (totalSize chunks : UInt64) (stats : TextStats)
  | pureWord      (val : UInt64)
  | fsErr         (errno : UInt64)
  | readBytesDone (totalSize chunks : UInt64) (data : List ByteArray)

/-- High-level action returned by a user FS actor step function. -/
inductive FsAction (S : Type) where
  | exit         (code : UInt64)
  | yield        (next : S)
  | log          (tag v0 v1 : UInt64) (next : S)
  | rpc          (cap : DirCap) (req : FsReq) (next : S)
  | writeAll     (cap : DirCap) (path : String) (chunks : List ByteArray) (next : S)
  | readStatsAll (cap : DirCap) (path : String) (next : S)
  | callPure     (slotIdx : UInt64) (resp : FsResp) (next : S)
  | readBytesAll (cap : DirCap) (path : String) (next : S)

/-- Driver state wrapping user state `S`. Constructor 0 (`init`) is nullary (`ctor0Word 0 = 1`),
matching `ixos_actor_entry`'s startup state word! -/
inductive FsDriverState (S : Type) where
  | init
  | ready        (user : S)
  | waitSend     (respChan : UInt64) (user : S)
  | waitResp     (user : S)
  | waitPure     (user : S)
  | writeSend    (cap : DirCap) (path : String) (offset written : UInt64)
                 (rest : List ByteArray) (user : S)
  | writeResp    (cap : DirCap) (path : String) (offset written : UInt64)
                 (rest : List ByteArray) (user : S)
  | streamSend   (cap : DirCap) (path : String) (offset chunks : UInt64)
                 (stats : TextStats) (user : S)
  | streamResp   (cap : DirCap) (path : String) (offset chunks : UInt64)
                 (stats : TextStats) (user : S)
  | bytesSend    (cap : DirCap) (path : String) (offset chunks : UInt64)
                 (accRev : List ByteArray) (user : S)
  | bytesResp    (cap : DirCap) (path : String) (offset chunks : UInt64)
                 (accRev : List ByteArray) (user : S)

/-- Dispatch one high-level `FsAction S` into the low-level `FsActorStep (FsDriverState S)`. -/
def dispatchAction {S : Type} : FsAction S → FsActorStep (FsDriverState S)
  | FsAction.exit code =>
    FsActorStep.exit code
  | FsAction.yield next =>
    FsActorStep.yield (FsDriverState.ready next)
  | FsAction.log tag v0 v1 next =>
    FsActorStep.log tag v0 v1 (FsDriverState.ready next)
  | FsAction.rpc cap req next =>
    FsActorStep.sendFrozen cap.reqChan req (FsDriverState.waitSend cap.respChan next)
  | FsAction.writeAll cap path chunks next =>
    match chunks with
    | [] =>
      FsActorStep.sendFrozen cap.reqChan (DirCap.writeAtomicReq path ByteArray.empty)
        (FsDriverState.writeSend cap path 0 0 [] next)
    | [only] =>
      -- Single chunk fits in one slab: use atomic copy-on-write replacement!
      FsActorStep.sendFrozen cap.reqChan (DirCap.writeAtomicReq path only)
        (FsDriverState.writeSend cap path 0 0 [] next)
    | first :: rest =>
      -- Multi-chunk write: chunk 0 creates/truncates, remaining chunks `pwrite` at offset!
      FsActorStep.sendFrozen cap.reqChan (DirCap.writeChunkReq path 0 first true)
        (FsDriverState.writeSend cap path 0 0 rest next)
  | FsAction.readStatsAll cap path next =>
    FsActorStep.sendFrozen cap.reqChan (DirCap.readReq path 0 maxChunkBytes)
      (FsDriverState.streamSend cap path 0 0 TextStats.empty next)
  | FsAction.callPure slotIdx resp next =>
    FsActorStep.callFrozen slotIdx resp 0 (FsDriverState.waitPure next)
  | FsAction.readBytesAll cap path next =>
    FsActorStep.sendFrozen cap.reqChan (DirCap.readReq path 0 maxChunkBytes)
      (FsDriverState.bytesSend cap path 0 0 [] next)

/-- Internal result of one first-order driver transition: either an immediate low-level
`FsActorStep` (such as `recv` or the next multi-chunk read/write) or a high-level
`(user, FsClientEvent)` ready for the single `handler` + `dispatchAction` call site. -/
private inductive DriverRes (S : Type) where
  | step    (s : FsActorStep (FsDriverState S))
  | deliver (user : S) (cev : FsClientEvent)

/-- First-order driver transition shared across all actors without duplicating `handler`. -/
private def stepDriver {S : Type} (initUser : S)
    (st : FsDriverState S) (ev : FsActorEvent) : DriverRes S :=
  match st with
  | FsDriverState.init =>
    DriverRes.deliver initUser FsClientEvent.start
  | FsDriverState.ready user =>
    DriverRes.deliver user FsClientEvent.start
  | FsDriverState.waitSend respChan user =>
    match ev with
    | FsActorEvent.okWord _ => DriverRes.step (FsActorStep.recv respChan (FsDriverState.waitResp user))
    | _ => DriverRes.step (FsActorStep.exit 90)
  | FsDriverState.waitResp user =>
    match ev with
    | FsActorEvent.okReply r _ => DriverRes.deliver user (FsClientEvent.resp r)
    | _ => DriverRes.step (FsActorStep.exit 91)
  | FsDriverState.waitPure user =>
    match ev with
    | FsActorEvent.okWord v => DriverRes.deliver user (FsClientEvent.pureWord v)
    | _ => DriverRes.step (FsActorStep.exit 92)
  | FsDriverState.writeSend cap path off written rest user =>
    match ev with
    | FsActorEvent.okWord _ =>
      DriverRes.step (FsActorStep.recv cap.respChan
        (FsDriverState.writeResp cap path off written rest user))
    | _ => DriverRes.step (FsActorStep.exit 93)
  | FsDriverState.writeResp cap path off written rest user =>
    match ev with
    | FsActorEvent.okReply r _ =>
      match r with
      | FsResp.okWrite n =>
        let written' := written + n
        let off'     := off + n
        match rest with
        | [] => DriverRes.deliver user (FsClientEvent.writeDone written')
        | nextChunk :: more =>
          DriverRes.step (FsActorStep.sendFrozen cap.reqChan
            (DirCap.writeChunkReq path off' nextChunk false)
            (FsDriverState.writeSend cap path off' written' more user))
      | FsResp.err e =>
        DriverRes.deliver user (FsClientEvent.fsErr e)
      | _ => DriverRes.step (FsActorStep.exit 94)
    | _ => DriverRes.step (FsActorStep.exit 95)
  | FsDriverState.streamSend cap path off chunks stats user =>
    match ev with
    | FsActorEvent.okWord _ =>
      DriverRes.step (FsActorStep.recv cap.respChan
        (FsDriverState.streamResp cap path off chunks stats user))
    | _ => DriverRes.step (FsActorStep.exit 96)
  | FsDriverState.streamResp cap path off chunks stats user =>
    match ev with
    | FsActorEvent.okReply r _ =>
      match r with
      | FsResp.okBytes totalSize _ data =>
        let chunkLen := byteArrayLenU64 data
        let stats'   := TextStats.updateBytes stats data
        let off'     := off + chunkLen
        let chunks'  := chunks + 1
        if u64Eq chunkLen 0 then
          DriverRes.deliver user (FsClientEvent.readStatsDone totalSize chunks' stats')
        else if u64Lt off' totalSize then
          DriverRes.step (FsActorStep.sendFrozen cap.reqChan
            (DirCap.readReq path off' maxChunkBytes)
            (FsDriverState.streamSend cap path off' chunks' stats' user))
        else
          DriverRes.deliver user (FsClientEvent.readStatsDone totalSize chunks' stats')
      | FsResp.err e =>
        DriverRes.deliver user (FsClientEvent.fsErr e)
      | _ => DriverRes.step (FsActorStep.exit 97)
    | _ => DriverRes.step (FsActorStep.exit 98)
  | FsDriverState.bytesSend cap path off chunks accRev user =>
    match ev with
    | FsActorEvent.okWord _ =>
      DriverRes.step (FsActorStep.recv cap.respChan
        (FsDriverState.bytesResp cap path off chunks accRev user))
    | _ => DriverRes.step (FsActorStep.exit 99)
  | FsDriverState.bytesResp cap path off chunks accRev user =>
    match ev with
    | FsActorEvent.okReply r _ =>
      match r with
      | FsResp.okBytes totalSize _ data =>
        let chunkLen := byteArrayLenU64 data
        if u64Eq chunkLen 0 then
          DriverRes.deliver user
            (FsClientEvent.readBytesDone totalSize chunks (reverseAcc [] accRev))
        else
          let ownedChunk := cloneBytes data
          let accRev'    := ownedChunk :: accRev
          let off'       := off + chunkLen
          let chunks'    := chunks + 1
          if u64Lt off' totalSize then
            DriverRes.step (FsActorStep.sendFrozen cap.reqChan
              (DirCap.readReq path off' maxChunkBytes)
              (FsDriverState.bytesSend cap path off' chunks' accRev' user))
          else
            DriverRes.deliver user
              (FsClientEvent.readBytesDone totalSize chunks' (reverseAcc [] accRev'))
      | FsResp.err e =>
        DriverRes.deliver user (FsClientEvent.fsErr e)
      | _ => DriverRes.step (FsActorStep.exit 100)
    | _ => DriverRes.step (FsActorStep.exit 101)

/-- Reusable driver turning a clean high-level `(S → FsClientEvent → FsAction S)` program into
a native `EntryKind.actor` entrypoint runnable directly by `ixosd`. Handles:
- single-RPC send/recv plumbing (`FsAction.rpc`),
- automatic atomic or multi-chunk positional writes (`FsAction.writeAll`),
- automatic multi-chunk zero-copy `PF_R` streaming reads (`FsAction.readStatsAll`), and
- zero-copy `PF_R` calls into `EntryKind.pure` functions (`FsAction.callPure`). -/
def runFsActor {S : Type} (initUser : S) (handler : S → FsClientEvent → FsAction S)
    (st : FsDriverState S) (ev : FsActorEvent) : FsActorStep (FsDriverState S) :=
  match stepDriver initUser st ev with
  | DriverRes.step s => s
  | DriverRes.deliver user cev => dispatchAction (handler user cev)

end IxOS.Fs
