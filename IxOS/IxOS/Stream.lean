import IxOS.Fs
import IxOS.Abi
import IxOS.Net

/-!
# `IxOS.Stream` — Typed Zero-Copy Streams & Concurrent Pipelines

Provides the canonical Monitor-typed IxOS stream protocol (`StreamMsg`), explicit typed
stream endpoints (`StreamIn`, `StreamOut`), tail-recursive O(1)-stack byte transforms and
streaming line grep with machine-checked chunk-invariance and idempotence proofs, and
reusable pure-Ix pipeline actor drivers:

- `runStreamMap`        — `StreamIn` → pure `ByteArray → ByteArray` transform → `StreamOut`
- `runStreamPass`       — `StreamIn` → **zero-copy `PF_R` forwarding** → `StreamOut` (0 bytes copied!)
- `runStreamStatsSink`  — `StreamIn` → streaming `TextStats` verifier (`eof` byte & chunk check)
- `runFsSource`         — attenuated `DirCap` → multi-chunk `StreamOut` producer
- `runFsSink`           — `StreamIn` → attenuated `DirCap` multi-chunk writer (`EACCES` on RO!)
- `runFsSourceDyn`      — `okCfg (StreamConfig.file path)` → attenuated `DirCap` → `StreamOut`
- `runFsSinkDyn`        — `okCfg (StreamConfig.file path)` → `StreamIn` → attenuated `DirCap`
- `runStreamGrepDyn`    — `okCfg (StreamConfig.pattern needle)` → chunk-invariant streaming line grep
- `runStreamTee`        — `StreamIn` → **zero-copy `PF_R` 1→2 fan-out** (`ch1` & `ch2`, exact `ArenaId`!)
- `runNetTcpSource`     — attenuated `NetCap` (`ch0`/`ch1`) TCP socket → `StreamOut` (`ch2`)
- `runNetTcpSourceSock` — already-connected `NetCap` `sockId` → `StreamOut` (`ch2`)
- `runNetTcpSink`       — `StreamIn` (`ch2`) → attenuated `NetCap` (`ch0`/`ch1`) TCP writer
- `runNetTcpSinkSock`   — `StreamIn` (`ch2`) → already-connected `NetCap` `sockId` TCP writer

## Why Typed Zero-Copy Streams Instead of Untyped Unix Pipes?
- **Hardware-enforced `PF_R` zero-copy sharing:** Every `StreamMsg.chunk` lives in a single
  frozen immutable arena (`rc = INT32_MIN`, `PROT_READ`). Forwarding and fan-out stages
  (`runStreamPass`, `runStreamTee`) pass the exact `PF_R` `ArenaId` downstream with **zero
  byte copies** and **zero slab allocations**.
- **256-bit Ixon v5 type enforcement:** Channels carrying `StreamMsg` are pinned by the real
  α-invariant Ixon v5 hash `streamMsgTypeHash` (`eab94a63..3c70`); the Monitor refuses any
  mismatched message or channel binding.
- **Cooperative bounded-channel backpressure & O(1) slabs:** Bounded stream channels (e.g.
  `cap = 4`) yield cooperatively on `-EAGAIN` when full, abort cleanly on `-EPIPE` when a
  downstream stage fails closed (e.g. `EACCES`), and drop consumed `PF_R` arenas automatically
  at every `recv` boundary so arbitrarily long streams run in constant slabs.
-/

namespace IxOS.Stream

open IxOS.Fs
open IxOS.Abi

/-! ## 1. Canonical Stream Protocol (`StreamMsg`) & Pinned Ixon v5 Type Hash -/

/-- Canonical Monitor-typed stream message ADT (tags `0..2`; zero nullary constructors so
every message is a uniform `PF_R` `IxCC` heap cell at slab offset `640`).
Real α-invariant 256-bit Ixon v5 hash:
`eab94a63694bc85d240ece19ee722e0605ab8620a55a0536eaa18a70c5ae3c70`. -/
inductive StreamMsg where
  | chunk (seq : UInt64) (data : ByteArray)
  | eof   (totalBytes totalChunks : UInt64)
  | err   (errno : UInt64)

/-- Pinned α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `StreamMsg` (matches `IXOS_STREAM_MSG_TYPE`). -/
def streamMsgTypeHash : Digest :=
  { w0 := 0xc65c047146d953c8
    w1 := 0x43359237a630fad3
    w2 := 0xe3d8f21b65641f64
    w3 := 0xefb4ee26fd04b024 }

/-- Explicit receive endpoint capability for a `Chan StreamMsg`. -/
structure StreamIn where
  chan : UInt64

/-- Explicit send endpoint capability for a `Chan StreamMsg`. -/
structure StreamOut where
  chan : UInt64

/-! ## 2. Tail-Recursive `IxCC`-Friendly Byte Transforms & Soundness Proofs -/

/-- Convert lowercase ASCII `'a'..'z'` (`97..122`) to uppercase `'A'..'Z'` (`65..90`),
leaving all other bytes unchanged. Uses `IxOS.Fs.u64Lt` so `IxCC` emits zero `NatLib` calls. -/
def asciiUpperByte (b : UInt8) : UInt8 :=
  let n := b.toUInt64
  if u64Lt 96 n && u64Lt n 123 then b - 32 else b

private def reverseAcc {α : Type} (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => reverseAcc (x :: acc) xs

private def asciiUpperListRev (acc : List UInt8) : List UInt8 → List UInt8
  | [] => acc
  | b :: rest => asciiUpperListRev (asciiUpperByte b :: acc) rest

/-- Tail-recursive O(1)-stack ASCII uppercase over a byte list (safe on 4,093-byte chunks!). -/
def asciiUpperList (bs : List UInt8) : List UInt8 :=
  reverseAcc [] (asciiUpperListRev [] bs)

/-- Tail-recursive O(1)-stack ASCII uppercase over a `ByteArray` chunk. -/
def asciiUpperBytes (bs : ByteArray) : ByteArray :=
  ByteArray.mk (asciiUpperList bs.data.toList).toArray

private theorem reverseAcc_eq {α : Type} (acc xs : List α) :
    reverseAcc acc xs = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [reverseAcc]
  | cons x rest ih =>
    simp [reverseAcc, ih, List.reverse_cons, List.append_assoc]

private theorem asciiUpperListRev_eq (acc xs : List UInt8) :
    asciiUpperListRev acc xs = (xs.map asciiUpperByte).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [asciiUpperListRev]
  | cons b rest ih =>
    simp [asciiUpperListRev, ih, List.map_cons, List.reverse_cons, List.append_assoc]

/-- Specification theorem: tail-recursive `asciiUpperList` equals `List.map asciiUpperByte`. -/
theorem asciiUpperList_eq_map (bs : List UInt8) :
    asciiUpperList bs = bs.map asciiUpperByte := by
  simp [asciiUpperList, reverseAcc_eq, asciiUpperListRev_eq]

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
    | succ k => simp [h]

/-- Exact specification of branchless `IxOS.Fs.u64Lt` on `< 2^63` words. -/
theorem u64Lt_eq_decide {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    u64Lt a b = decide (a.toNat < b.toNat) := by
  unfold u64Lt
  rw [u64Eq_eq_decide, u64Eq_eq_decide]
  have hshift : ∀ x : UInt64, (x >>> (63 : UInt64)).toNat = x.toNat / 2 ^ 63 := by
    intro x
    rw [UInt64.toNat_shiftRight]
    have h63 : (63 : UInt64).toNat % 64 = 63 := by decide
    rw [h63, Nat.shiftRight_eq_div_pow]
  by_cases heq : a = b
  · subst heq; simp
  · have hneNat : a.toNat ≠ b.toNat := fun h => heq (UInt64.toNat_inj.mp h)
    by_cases hlt : a.toNat < b.toNat
    · have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt)
      have hsub : (b - a).toNat = b.toNat - a.toNat := UInt64.toNat_sub_of_le b a hle
      have hdiv : ((b - a) >>> (63 : UInt64)).toNat = 0 := by
        rw [hshift, hsub]; exact Nat.div_eq_of_lt (by omega)
      have hzero : (b - a) >>> (63 : UInt64) = 0 := UInt64.toNat_inj.mp hdiv
      simp [heq, hlt, hzero]
    · have hgt : b.toNat < a.toNat := by omega
      have hsub : (b - a).toNat = 2 ^ 64 - a.toNat + b.toNat := by
        rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      have hdiv : ((b - a) >>> (63 : UInt64)).toNat ≠ 0 := by
        rw [hshift, hsub]
        have hpos : 1 ≤ (2 ^ 64 - a.toNat + b.toNat) / 2 ^ 63 :=
          Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 63) |>.mpr (by omega)
        omega
      have hnz : (b - a) >>> (63 : UInt64) ≠ 0 := fun hz => hdiv (by rw [hz]; rfl)
      simp [heq, hlt, hnz]

private theorem asciiUpperByte_spec (b : UInt8) :
    asciiUpperByte b = if 96 < b.toNat ∧ b.toNat < 123 then b - 32 else b := by
  have hb256 : b.toNat < 256 := b.toBitVec.isLt
  have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have h1 : u64Lt 96 b.toUInt64 = decide (96 < b.toNat) := by
    rw [u64Lt_eq_decide (by decide) (by omega), hb64]; rfl
  have h2 : u64Lt b.toUInt64 123 = decide (b.toNat < 123) := by
    rw [u64Lt_eq_decide (by omega) (by decide), hb64]; rfl
  unfold asciiUpperByte
  simp [h1, h2]

/-- **Idempotence theorem:** uppercasing a byte twice equals uppercasing it once. -/
theorem asciiUpperByte_idem (b : UInt8) :
    asciiUpperByte (asciiUpperByte b) = asciiUpperByte b := by
  rw [asciiUpperByte_spec b]
  split
  · rename_i hrange
    rw [asciiUpperByte_spec (b - 32)]
    have hle : (32 : UInt8) ≤ b := UInt8.le_iff_toNat_le.mpr (by show 32 ≤ b.toNat; omega)
    have hsub : (b - 32).toNat = b.toNat - 32 := UInt8.toNat_sub_of_le b 32 hle
    have hnot : ¬ (96 < (b - 32).toNat ∧ (b - 32).toNat < 123) := by omega
    simp [hnot]
  · rename_i hnot
    rw [asciiUpperByte_spec b]
    simp [hnot]

/-- **Length preservation:** `asciiUpperList` never alters chunk length. -/
theorem asciiUpperList_length (bs : List UInt8) :
    (asciiUpperList bs).length = bs.length := by
  rw [asciiUpperList_eq_map, List.length_map]

/-- **Chunk-boundary invariance theorem:** streaming `asciiUpperList` across any chunk split
`bs₁ ++ bs₂` yields the exact same output bytes as transforming the whole file at once. -/
theorem asciiUpperList_append (bs₁ bs₂ : List UInt8) :
    asciiUpperList (bs₁ ++ bs₂) = asciiUpperList bs₁ ++ asciiUpperList bs₂ := by
  rw [asciiUpperList_eq_map, asciiUpperList_eq_map, asciiUpperList_eq_map, List.map_append]

/-- **List idempotence:** applying `asciiUpperList` twice is identical to applying it once. -/
theorem asciiUpperList_idem (bs : List UInt8) :
    asciiUpperList (asciiUpperList bs) = asciiUpperList bs := by
  rw [asciiUpperList_eq_map, asciiUpperList_eq_map, List.map_map]
  exact List.map_congr_left fun b _ => asciiUpperByte_idem b

/-! ### Streaming Line Grep (`listHasPrefix`, `listContains`, `grepStepChunk`, `grepFlushCarry`) -/

/-- Exact specification of branchless `IxOS.Fs.u8Eq`. -/
theorem u8Eq_eq_decide (a b : UInt8) : u8Eq a b = decide (a = b) := by
  unfold u8Eq
  by_cases h : a = b
  · subst h
    simp
  · have hne : (a ^^^ b).toNat ≠ 0 := by
      intro hz
      apply h
      apply UInt8.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      have htb : (a ^^^ b).toNat.testBit i = false := by simp [hz]
      rw [UInt8.toNat_xor, Nat.testBit_xor] at htb
      cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp_all
    cases hx : (a ^^^ b).toNat with
    | zero => exact absurd hx hne
    | succ k => simp [h]

/-- Tail-recursive prefix test on byte lists using branchless `IxOS.Fs.u8Eq` (O(1) stack,
zero `NatLib`). -/
def listHasPrefix : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | n :: ns, h :: hs =>
    if u8Eq n h then listHasPrefix ns hs else false

/-- Tail-recursive substring search (`needle` inside `hay`) using `listHasPrefix` (O(1) stack,
zero `NatLib`). Returns `true` whenever `needle = []`. -/
def listContains (needle : List UInt8) : List UInt8 → Bool
  | [] => listHasPrefix needle []
  | h :: hs =>
    if listHasPrefix needle (h :: hs) then true else listContains needle hs

private def grepStepRev (needle : List UInt8) (outRev lineRev : List UInt8) :
    List UInt8 → List UInt8 × List UInt8
  | [] => (reverseAcc [] outRev, reverseAcc [] lineRev)
  | b :: rest =>
    let lineRev' := b :: lineRev
    if isNewlineByte b then
      let line := reverseAcc [] lineRev'
      let outRev' := if listContains needle line then reverseAcc outRev line else outRev
      grepStepRev needle outRev' [] rest
    else
      grepStepRev needle outRev lineRev' rest

/-- Tail-recursive O(1)-stack streaming line splitter & substring filter (`ix-grep`):
processes `chunk` continuing from partial line `carry`, returning `(emittedBytes, newCarry)`
where every `\n`-terminated line is tested with `listContains needle line` and any trailing
partial line without `\n` is held in `newCarry` for the next chunk. -/
def grepStepChunk (needle carry chunk : List UInt8) : List UInt8 × List UInt8 :=
  grepStepRev needle [] (reverseAcc [] carry) chunk

/-- Flush any trailing partial line remaining in `carry` at `eof`: emits `carry` iff it is
non-empty and matches `needle`, otherwise `[]`. -/
def grepFlushCarry (needle carry : List UInt8) : List UInt8 :=
  match carry with
  | [] => []
  | _ :: _ => if listContains needle carry then carry else []

/-- Single-pass full-file streaming grep (run `grepStepChunk` from empty carry then flush). -/
def grepAll (needle bs : List UInt8) : List UInt8 :=
  let (out, carry) := grepStepChunk needle [] bs
  out ++ grepFlushCarry needle carry

/-- Empty needle is a prefix of every byte list. -/
theorem listHasPrefix_nil (hay : List UInt8) : listHasPrefix [] hay = true := rfl

/-- Empty needle occurs in every byte list (including `[]`). -/
theorem listContains_nil (hay : List UInt8) : listContains [] hay = true := by
  cases hay <;> rfl

/-- Exact specification of `listHasPrefix`: matches iff `hay` starts with `needle`. -/
theorem listHasPrefix_iff (needle hay : List UInt8) :
    listHasPrefix needle hay = true ↔ ∃ tail, hay = needle ++ tail := by
  induction needle generalizing hay with
  | nil => simp [listHasPrefix]
  | cons n ns ih =>
    cases hay with
    | nil => simp [listHasPrefix]
    | cons h hs =>
      simp only [listHasPrefix, u8Eq_eq_decide]
      by_cases hnh : n = h
      · subst hnh
        simp [ih]
      · simp [hnh, Ne.symm hnh]

/-- Exact specification of `listContains`: matches iff `needle` occurs contiguously in `hay`. -/
theorem listContains_iff (needle hay : List UInt8) :
    listContains needle hay = true ↔ ∃ pre suf, hay = pre ++ needle ++ suf := by
  induction hay with
  | nil =>
    simp only [listContains, listHasPrefix_iff]
    constructor
    · rintro ⟨tail, h⟩
      exact ⟨[], tail, by simpa using h⟩
    · rintro ⟨pre, suf, h⟩
      cases pre with
      | nil => exact ⟨suf, by simpa using h⟩
      | cons _ _ => simp at h
  | cons h hs ih =>
    simp only [listContains]
    cases hp : listHasPrefix needle (h :: hs) with
    | true =>
      simp only [↓reduceIte, true_iff]
      obtain ⟨tail, ht⟩ := (listHasPrefix_iff needle (h :: hs)).mp hp
      exact ⟨[], tail, by simpa using ht⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨pre, suf, hhs⟩
        exact ⟨h :: pre, suf, by simp [hhs]⟩
      · rintro ⟨pre, suf, hhs⟩
        cases pre with
        | nil =>
          have htrue : listHasPrefix needle (h :: hs) = true :=
            (listHasPrefix_iff needle (h :: hs)).mpr ⟨suf, by simpa using hhs⟩
          simp [hp] at htrue
        | cons p ps =>
          simp only [List.cons_append, List.cons.injEq] at hhs
          exact ⟨ps, suf, hhs.2⟩

/-- Flushing an empty trailing carry always emits `[]`. -/
theorem grepFlushCarry_nil (needle : List UInt8) : grepFlushCarry needle [] = [] := rfl

private theorem grepStepRev_outRev (needle outRev lineRev chunk : List UInt8) :
    grepStepRev needle outRev lineRev chunk =
      let r := grepStepRev needle [] lineRev chunk
      (outRev.reverse ++ r.1, r.2) := by
  induction chunk generalizing outRev lineRev with
  | nil =>
    simp [grepStepRev, reverseAcc_eq]
  | cons b rest ih =>
    unfold grepStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      by_cases hmatch : listContains needle (reverseAcc [] (b :: lineRev)) = true
      · simp only [hmatch, ↓reduceIte]
        rw [ih (reverseAcc outRev (reverseAcc [] (b :: lineRev))) []]
        rw [ih (reverseAcc [] (reverseAcc [] (b :: lineRev))) []]
        simp [reverseAcc_eq, List.append_assoc]
      · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
        exact ih outRev []
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      exact ih outRev (b :: lineRev)

private theorem grepStepRev_append (needle outRev lineRev c1 c2 : List UInt8) :
    let r1 := grepStepRev needle outRev lineRev c1
    let r2 := grepStepRev needle [] (reverseAcc [] r1.2) c2
    (r1.1 ++ r2.1, r2.2) = grepStepRev needle outRev lineRev (c1 ++ c2) := by
  induction c1 generalizing outRev lineRev with
  | nil =>
    simp only [List.nil_append, grepStepRev, reverseAcc_eq, List.append_nil, List.reverse_reverse]
    exact (grepStepRev_outRev needle outRev lineRev c2).symm
  | cons b rest ih =>
    simp only [List.cons_append, grepStepRev]
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      by_cases hmatch : listContains needle (reverseAcc [] (b :: lineRev)) = true
      · simp only [hmatch, ↓reduceIte]
        exact ih (reverseAcc outRev (reverseAcc [] (b :: lineRev))) []
      · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
        exact ih outRev []
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      exact ih outRev (b :: lineRev)

/-- **Chunk-boundary invariance of streaming `ix-grep`:** splitting a byte stream across
arbitrary chunk boundaries `c1 ++ c2` (such as 4,093-byte `PF_R` slabs) produces the exact
same emitted bytes and trailing carry as grepping `c1 ++ c2` at once. -/
theorem grepStepChunk_append (needle carry c1 c2 : List UInt8) :
    let (out1, carry1) := grepStepChunk needle carry c1
    let (out2, carry2) := grepStepChunk needle carry1 c2
    (out1 ++ out2, carry2) = grepStepChunk needle carry (c1 ++ c2) := by
  simpa [grepStepChunk] using grepStepRev_append needle [] (reverseAcc [] carry) c1 c2

/-- **End-to-end 2-chunk streaming grep equivalence:** streaming `c1` then `c2` and flushing
the final carry yields the exact same output bytes as `grepAll needle (c1 ++ c2)`. -/
theorem grepAll_append (needle c1 c2 : List UInt8) :
    let (out1, carry1) := grepStepChunk needle [] c1
    let (out2, carry2) := grepStepChunk needle carry1 c2
    out1 ++ out2 ++ grepFlushCarry needle carry2 = grepAll needle (c1 ++ c2) := by
  have h := grepStepChunk_append needle [] c1 c2
  dsimp only [grepAll] at h ⊢
  rw [← h]

/-! ## 3. Actor ABI Types for Pure-Stream & FS-Bridge Pipeline Stages -/

/-- Low-level actor event for pure `StreamMsg` pipeline stages (`ixos_actor_entry` tags `0..5`). -/
inductive StreamActorEvent where
  | init
  | okWord  (val : UInt64)
  | okObj   (msg : StreamMsg) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : StreamMsg) (info : UInt64)
  | okCfg   (cfg : IxOS.Abi.StreamConfig) (info : UInt64)

/-- Low-level actor step for pure `StreamMsg` pipeline stages (`ixos_actor_entry` tags `0..8`). -/
inductive StreamActorStep (S : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFrozen (chanIdx : UInt64) (val : StreamMsg) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : StreamMsg) (next : S)
  | recv       (chanIdx : UInt64) (next : S)
  | callWord   (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen (slotIdx : UInt64) (val : StreamMsg) (retOwned : UInt64) (next : S)
  | callOwned  (slotIdx : UInt64) (val : StreamMsg) (retOwned : UInt64) (next : S)

/-- Dual-type actor event for FS ↔ Stream bridge stages (`runFsSource`, `runFsSink`,
`runFsSourceDyn`, `runFsSinkDyn`; `ixos_actor_entry` tags `0..5`):
- `recv 0` delivers `okObj (msg : StreamMsg)` (`tag 2`)
- `recv 1` delivers `okReply (rep : FsResp)` (`tag 4`)
- startup `SpawnArg.frozen StreamConfig` delivers `okCfg (cfg : StreamConfig)` (`tag 5`) -/
inductive BridgeActorEvent where
  | init
  | okWord  (val : UInt64)
  | okObj   (msg : StreamMsg) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : FsResp) (info : UInt64)
  | okCfg   (cfg : IxOS.Abi.StreamConfig) (info : UInt64)

/-- Dual-type actor step for FS ↔ Stream bridge stages (`ixos_actor_entry` tags `0..9`):
- `sendFs` (`tag 3`): sends `FsReq` over a `DirCap` request channel
- `sendStream` (`tag 9`): sends `StreamMsg` over a `StreamOut` channel -/
inductive BridgeActorStep (S : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFs     (chanIdx : UInt64) (val : FsReq) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : FsReq) (next : S)
  | recv       (chanIdx : UInt64) (next : S)
  | callWord   (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen (slotIdx : UInt64) (val : FsResp) (retOwned : UInt64) (next : S)
  | callOwned  (slotIdx : UInt64) (val : FsResp) (retOwned : UInt64) (next : S)
  | sendStream (chanIdx : UInt64) (val : StreamMsg) (next : S)

/-! ## 4. Reusable Pure-Ix Pipeline Stage Drivers -/

/-- State machine for `runStreamMap` (`init` is nullary tag 0). -/
inductive MapState where
  | init
  | waitIn    (outBytes outChunks : UInt64)
  | afterSend (outBytes outChunks : UInt64)
  | afterEof  (outBytes outChunks : UInt64)
  | afterErr  (errno : UInt64)
  | done      (code : UInt64)

/-- Reusable pure-Ix **Stream → Stream Transform** actor driver:
- `ch0` (`StreamIn`): receives `PF_R` `StreamMsg` chunks
- `ch1` (`StreamOut`): emits transformed `PF_R` `StreamMsg` chunks with cooperative backpressure
- Logs `actor-log tag=620 v0=<outBytes> v1=<outChunks>` on clean `eof`, or `tag=629` on error. -/
def runStreamMap (f : ByteArray → ByteArray) (st : MapState) (ev : StreamActorEvent) :
    StreamActorStep MapState :=
  match st with
  | MapState.init =>
    StreamActorStep.recv 0 (MapState.waitIn 0 0)
  | MapState.waitIn outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk seq data =>
        let data' := f data
        let n := byteArrayLenU64 data'
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk seq data')
          (MapState.afterSend (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (MapState.afterEof outBytes outChunks)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (MapState.afterErr e)
    | _ => StreamActorStep.exit 32
  | MapState.afterSend outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.recv 0 (MapState.waitIn outBytes outChunks)
    | _ => StreamActorStep.exit 32 -- EPIPE: downstream closed early
  | MapState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 620 outBytes outChunks (MapState.done 0)
    | _ => StreamActorStep.exit 32
  | MapState.afterErr e =>
    StreamActorStep.log 629 e 0 (MapState.done e)
  | MapState.done code =>
    StreamActorStep.exit code

/-- State machine for `runStreamPass` (`init` is nullary tag 0). -/
inductive PassState where
  | init
  | waitIn    (chunks : UInt64)
  | afterSend (chunks : UInt64)
  | afterEof  (totalBytes totalChunks : UInt64)
  | afterErr  (errno : UInt64)
  | done      (code : UInt64)

/-- Reusable pure-Ix **Zero-Copy `PF_R` Passthrough** actor driver:
Forwards every received `StreamMsg` `PF_R` arena directly from `ch0` to `ch1` without
copying or reallocating the payload (`ixos_actor_entry` detects `held_arenas[ai]` with
matching `IXOS_STREAM_MSG_TYPE` and forwards the exact `ArenaId` zero-copy!).
Logs `actor-log tag=621 v0=<totalBytes> v1=<totalChunks>` on clean `eof`. -/
def runStreamPass (st : PassState) (ev : StreamActorEvent) : StreamActorStep PassState :=
  match st with
  | PassState.init =>
    StreamActorStep.recv 0 (PassState.waitIn 0)
  | PassState.waitIn chunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ _ =>
        StreamActorStep.sendFrozen 1 msg (PassState.afterSend (chunks + 1))
      | StreamMsg.eof totalBytes totalChunks =>
        StreamActorStep.sendFrozen 1 msg (PassState.afterEof totalBytes totalChunks)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 msg (PassState.afterErr e)
    | _ => StreamActorStep.exit 32
  | PassState.afterSend chunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.recv 0 (PassState.waitIn chunks)
    | _ => StreamActorStep.exit 32
  | PassState.afterEof totalBytes totalChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 621 totalBytes totalChunks (PassState.done 0)
    | _ => StreamActorStep.exit 32
  | PassState.afterErr e =>
    StreamActorStep.log 629 e 0 (PassState.done e)
  | PassState.done code =>
    StreamActorStep.exit code

/-- State machine for `runStreamStatsSink` (`init` is nullary tag 0). -/
inductive StatsSinkState where
  | init
  | waitIn (stats : TextStats) (chunks : UInt64)
  | log2   (words lines chunks okFlag : UInt64)
  | log3   (chunks okFlag : UInt64)
  | done   (code : UInt64)

/-- Reusable pure-Ix **Streaming `TextStats` Sink** actor driver:
- `ch0` (`StreamIn`): consumes `PF_R` `StreamMsg` chunks in O(1) slabs (each `PF_R` arena
  is automatically released before the next `recv`).
- Verifies `eof.totalBytes == stats.bytes` and `eof.totalChunks == chunks`.
- Logs `tag=631 (bytes, sum)`, `tag=632 (words, lines)`, `tag=633 (chunks, okFlag)`. -/
def runStreamStatsSink (st : StatsSinkState) (ev : StreamActorEvent) :
    StreamActorStep StatsSinkState :=
  match st with
  | StatsSinkState.init =>
    StreamActorStep.recv 0 (StatsSinkState.waitIn TextStats.empty 0)
  | StatsSinkState.waitIn stats chunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        StreamActorStep.recv 0 (StatsSinkState.waitIn (TextStats.updateBytes stats data) (chunks + 1))
      | StreamMsg.eof totalBytes totalChunks =>
        let okFlag : UInt64 :=
          if u64Eq stats.bytes totalBytes && u64Eq chunks totalChunks then 1 else 0
        StreamActorStep.log 631 stats.bytes stats.bsum
          (StatsSinkState.log2 stats.words stats.lines chunks okFlag)
      | StreamMsg.err e =>
        StreamActorStep.log 639 e 0 (StatsSinkState.done e)
    | _ => StreamActorStep.exit 91
  | StatsSinkState.log2 words lines chunks okFlag =>
    StreamActorStep.log 632 words lines (StatsSinkState.log3 chunks okFlag)
  | StatsSinkState.log3 chunks okFlag =>
    StreamActorStep.log 633 chunks okFlag (StatsSinkState.done (if u64Eq okFlag 1 then 0 else 5))
  | StatsSinkState.done code =>
    StreamActorStep.exit code

/-- State machine for `runFsSource` (`init` is nullary tag 0). -/
inductive FsSrcState where
  | init
  | waitFsSend    (off seq : UInt64)
  | waitFsResp    (off seq : UInt64)
  | waitChunkSend (off seq : UInt64) (more : Bool)
  | waitEofSend   (totalBytes totalChunks : UInt64)
  | waitErrSend   (errno : UInt64)
  | done          (code : UInt64)

/-- Reusable pure-Ix **FS `DirCap` → `StreamOut` Source** bridge actor driver:
- `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`), `ch2` = `StreamOut` (`StreamMsg`)
- Reads `path` in `maxChunkBytes` (4,093-byte) chunks and streams `StreamMsg.chunk` + `StreamMsg.eof`
  (or propagates `StreamMsg.err` on FS errors). Logs `tag=610 (totalBytes, totalChunks)`. -/
def runFsSource (path : String) (st : FsSrcState) (ev : BridgeActorEvent) :
    BridgeActorStep FsSrcState :=
  match st with
  | FsSrcState.init =>
    BridgeActorStep.sendFs 0 (DirCap.readReq path 0 maxChunkBytes) (FsSrcState.waitFsSend 0 0)
  | FsSrcState.waitFsSend off seq =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      BridgeActorStep.recv 1 (FsSrcState.waitFsResp off seq)
    | _ => BridgeActorStep.exit 81
  | FsSrcState.waitFsResp off seq =>
    match ev with
    | BridgeActorEvent.okReply r _ =>
      match r with
      | FsResp.okBytes totalSize _ data =>
        let got := byteArrayLenU64 data
        if u64Eq got 0 then
          BridgeActorStep.sendStream 2 (StreamMsg.eof off seq) (FsSrcState.waitEofSend off seq)
        else
          let off' := off + got
          let seq' := seq + 1
          let more := u64Lt off' totalSize
          BridgeActorStep.sendStream 2 (StreamMsg.chunk seq data)
            (FsSrcState.waitChunkSend off' seq' more)
      | FsResp.err e =>
        BridgeActorStep.sendStream 2 (StreamMsg.err e) (FsSrcState.waitErrSend e)
      | _ => BridgeActorStep.exit 82
    | _ => BridgeActorStep.exit 83
  | FsSrcState.waitChunkSend off seq more =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      if more then
        BridgeActorStep.sendFs 0 (DirCap.readReq path off maxChunkBytes)
          (FsSrcState.waitFsSend off seq)
      else
        BridgeActorStep.sendStream 2 (StreamMsg.eof off seq) (FsSrcState.waitEofSend off seq)
    | _ => BridgeActorStep.exit 32 -- EPIPE: downstream closed early
  | FsSrcState.waitEofSend totalBytes totalChunks =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      BridgeActorStep.log 610 totalBytes totalChunks (FsSrcState.done 0)
    | _ => BridgeActorStep.exit 32
  | FsSrcState.waitErrSend e =>
    BridgeActorStep.log 619 e 0 (FsSrcState.done e)
  | FsSrcState.done code =>
    BridgeActorStep.exit code

/-- State machine for `runFsSink` (`init` is nullary tag 0). -/
inductive FsSinkState where
  | init
  | waitStream    (off chunks : UInt64)
  | waitFsSend    (off chunks : UInt64)
  | waitFsResp    (off chunks : UInt64)
  | waitEmptySend
  | waitEmptyResp
  | done          (code : UInt64)

/-- Reusable pure-Ix **`StreamIn` → FS `DirCap` Writer Sink** bridge actor driver:
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `DirCap.respChan` (`FsResp`), `ch2` = `DirCap.reqChan` (`FsReq`)
- Writes chunk 0 with `openCreateTrunc` and chunks `1..k` with positional `pwrite` (`flags = 0`).
- Logs `tag=640 (writtenBytes, chunks)` on success, or `tag=643 (errno, 0)` and exits `errno`
  (e.g. `13 EACCES` when confined to a read-only `DirCap`!). -/
def runFsSink (path : String) (st : FsSinkState) (ev : BridgeActorEvent) :
    BridgeActorStep FsSinkState :=
  match st with
  | FsSinkState.init =>
    BridgeActorStep.recv 0 (FsSinkState.waitStream 0 0)
  | FsSinkState.waitStream off chunks =>
    match ev with
    | BridgeActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        BridgeActorStep.sendFs 2 (DirCap.writeChunkReq path off data (u64Eq chunks 0))
          (FsSinkState.waitFsSend off chunks)
      | StreamMsg.eof _ _ =>
        if u64Eq chunks 0 then
          BridgeActorStep.sendFs 2 (DirCap.writeAtomicReq path ByteArray.empty)
            FsSinkState.waitEmptySend
        else
          BridgeActorStep.log 640 off chunks (FsSinkState.done 0)
      | StreamMsg.err e =>
        BridgeActorStep.log 649 e 0 (FsSinkState.done e)
    | _ => BridgeActorStep.exit 85
  | FsSinkState.waitFsSend off chunks =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      BridgeActorStep.recv 1 (FsSinkState.waitFsResp off chunks)
    | _ => BridgeActorStep.exit 86
  | FsSinkState.waitFsResp off chunks =>
    match ev with
    | BridgeActorEvent.okReply r _ =>
      match r with
      | FsResp.okWrite n =>
        BridgeActorStep.recv 0 (FsSinkState.waitStream (off + n) (chunks + 1))
      | FsResp.err e =>
        BridgeActorStep.log 643 e 0 (FsSinkState.done e)
      | _ => BridgeActorStep.exit 87
    | _ => BridgeActorStep.exit 88
  | FsSinkState.waitEmptySend =>
    match ev with
    | BridgeActorEvent.okWord _ => BridgeActorStep.recv 1 FsSinkState.waitEmptyResp
    | _ => BridgeActorStep.exit 86
  | FsSinkState.waitEmptyResp =>
    match ev with
    | BridgeActorEvent.okReply r _ =>
      match r with
      | FsResp.okWrite _ => BridgeActorStep.log 640 0 0 (FsSinkState.done 0)
      | FsResp.err e => BridgeActorStep.log 643 e 0 (FsSinkState.done e)
      | _ => BridgeActorStep.exit 87
    | _ => BridgeActorStep.exit 88
  | FsSinkState.done code =>
    BridgeActorStep.exit code

/-! ### Parameterized & Fan-Out Pure-Ix Stream Drivers (`StreamConfig` / Zero-Copy Tee) -/

/-- State machine for `runFsSourceDyn` (`init` is nullary tag 0). -/
inductive FsSrcDynState where
  | init
  | waitFsSend    (path : String) (off seq : UInt64)
  | waitFsResp    (path : String) (off seq : UInt64)
  | waitChunkSend (path : String) (off seq : UInt64) (more : Bool)
  | waitEofSend   (totalBytes totalChunks : UInt64)
  | waitErrSend   (errno : UInt64)
  | done          (code : UInt64)

/-- Reusable pure-Ix **Parameterized FS `DirCap` → `StreamOut` Source** actor driver (`ix-cat`):
- Starts on `okCfg (StreamConfig.file path) _`, storing `path` in state (zero-copy `PF_R` ref).
- `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`), `ch2` = `StreamOut` (`StreamMsg`)
- Streams `path` in `maxChunkBytes` (4,093-byte) chunks, emitting `StreamMsg.chunk` + `StreamMsg.eof`
  (or `StreamMsg.err` on FS error). Logs `tag=610 (totalBytes, totalChunks)` or `tag=619 (errno, 0)`. -/
def runFsSourceDyn (st : FsSrcDynState) (ev : BridgeActorEvent) :
    BridgeActorStep FsSrcDynState :=
  match st with
  | FsSrcDynState.init =>
    match ev with
    | BridgeActorEvent.okCfg (StreamConfig.file path) _ =>
      BridgeActorStep.sendFs 0 (DirCap.readReq path 0 maxChunkBytes)
        (FsSrcDynState.waitFsSend path 0 0)
    | _ => BridgeActorStep.exit errInval
  | FsSrcDynState.waitFsSend path off seq =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      BridgeActorStep.recv 1 (FsSrcDynState.waitFsResp path off seq)
    | _ => BridgeActorStep.exit 81
  | FsSrcDynState.waitFsResp path off seq =>
    match ev with
    | BridgeActorEvent.okReply r _ =>
      match r with
      | FsResp.okBytes totalSize _ data =>
        let got := byteArrayLenU64 data
        if u64Eq got 0 then
          BridgeActorStep.sendStream 2 (StreamMsg.eof off seq)
            (FsSrcDynState.waitEofSend off seq)
        else
          let off' := off + got
          let seq' := seq + 1
          let more := u64Lt off' totalSize
          BridgeActorStep.sendStream 2 (StreamMsg.chunk seq data)
            (FsSrcDynState.waitChunkSend path off' seq' more)
      | FsResp.err e =>
        BridgeActorStep.sendStream 2 (StreamMsg.err e) (FsSrcDynState.waitErrSend e)
      | _ => BridgeActorStep.exit 82
    | _ => BridgeActorStep.exit 83
  | FsSrcDynState.waitChunkSend path off seq more =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      if more then
        BridgeActorStep.sendFs 0 (DirCap.readReq path off maxChunkBytes)
          (FsSrcDynState.waitFsSend path off seq)
      else
        BridgeActorStep.sendStream 2 (StreamMsg.eof off seq)
          (FsSrcDynState.waitEofSend off seq)
    | _ => BridgeActorStep.exit 32 -- EPIPE: downstream closed early
  | FsSrcDynState.waitEofSend totalBytes totalChunks =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      BridgeActorStep.log 610 totalBytes totalChunks (FsSrcDynState.done 0)
    | _ => BridgeActorStep.exit 32
  | FsSrcDynState.waitErrSend e =>
    BridgeActorStep.log 619 e 0 (FsSrcDynState.done e)
  | FsSrcDynState.done code =>
    BridgeActorStep.exit code

/-- State machine for `runFsSinkDyn` (`init` is nullary tag 0). -/
inductive FsSinkDynState where
  | init
  | waitStream    (path : String) (off chunks : UInt64)
  | waitFsSend    (path : String) (off chunks : UInt64)
  | waitFsResp    (path : String) (off chunks : UInt64)
  | waitEmptySend
  | waitEmptyResp
  | done          (code : UInt64)

/-- Reusable pure-Ix **Parameterized `StreamIn` → FS `DirCap` Writer Sink** driver (`ix-save-to`):
- Starts on `okCfg (StreamConfig.file path) _`, storing `path` in state and immediately `recv 0`.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `DirCap.respChan` (`FsResp`), `ch2` = `DirCap.reqChan` (`FsReq`)
- Writes chunk 0 with `openCreateTrunc` and chunks `1..k` with positional `pwrite` (`flags = 0`).
- Logs `tag=640 (written, chunks)` on success, `tag=643 (errno, 0)` on `FsResp.err` (e.g. `13 EACCES`),
  or `tag=649 (errno, 0)` on upstream `StreamMsg.err`. -/
def runFsSinkDyn (st : FsSinkDynState) (ev : BridgeActorEvent) :
    BridgeActorStep FsSinkDynState :=
  match st with
  | FsSinkDynState.init =>
    match ev with
    | BridgeActorEvent.okCfg (StreamConfig.file path) _ =>
      BridgeActorStep.recv 0 (FsSinkDynState.waitStream path 0 0)
    | _ => BridgeActorStep.exit errInval
  | FsSinkDynState.waitStream path off chunks =>
    match ev with
    | BridgeActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        BridgeActorStep.sendFs 2 (DirCap.writeChunkReq path off data (u64Eq chunks 0))
          (FsSinkDynState.waitFsSend path off chunks)
      | StreamMsg.eof _ _ =>
        if u64Eq chunks 0 then
          BridgeActorStep.sendFs 2 (DirCap.writeAtomicReq path ByteArray.empty)
            FsSinkDynState.waitEmptySend
        else
          BridgeActorStep.log 640 off chunks (FsSinkDynState.done 0)
      | StreamMsg.err e =>
        BridgeActorStep.log 649 e 0 (FsSinkDynState.done e)
    | _ => BridgeActorStep.exit 85
  | FsSinkDynState.waitFsSend path off chunks =>
    match ev with
    | BridgeActorEvent.okWord _ =>
      BridgeActorStep.recv 1 (FsSinkDynState.waitFsResp path off chunks)
    | _ => BridgeActorStep.exit 86
  | FsSinkDynState.waitFsResp path off chunks =>
    match ev with
    | BridgeActorEvent.okReply r _ =>
      match r with
      | FsResp.okWrite n =>
        BridgeActorStep.recv 0 (FsSinkDynState.waitStream path (off + n) (chunks + 1))
      | FsResp.err e =>
        BridgeActorStep.log 643 e 0 (FsSinkDynState.done e)
      | _ => BridgeActorStep.exit 87
    | _ => BridgeActorStep.exit 88
  | FsSinkDynState.waitEmptySend =>
    match ev with
    | BridgeActorEvent.okWord _ => BridgeActorStep.recv 1 FsSinkDynState.waitEmptyResp
    | _ => BridgeActorStep.exit 86
  | FsSinkDynState.waitEmptyResp =>
    match ev with
    | BridgeActorEvent.okReply r _ =>
      match r with
      | FsResp.okWrite _ => BridgeActorStep.log 640 0 0 (FsSinkDynState.done 0)
      | FsResp.err e => BridgeActorStep.log 643 e 0 (FsSinkDynState.done e)
      | _ => BridgeActorStep.exit 87
    | _ => BridgeActorStep.exit 88
  | FsSinkDynState.done code =>
    BridgeActorStep.exit code

/-- State machine for `runStreamGrepDyn` (`init` is nullary tag 0). -/
inductive GrepDynState where
  | init
  | waitIn      (needle carry : List UInt8) (outBytes outChunks : UInt64)
  | sendPending (needle carry : List UInt8) (pending : List ByteArray)
                (outBytes outChunks : UInt64)
  | sendFlush   (pending : List ByteArray) (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **Parameterized Chunk-Invariant Streaming Line Grep** driver (`ix-grep`):
- Starts on `okCfg (StreamConfig.pattern needle) _`, converts `needle` once to `List UInt8`,
  and maintains the cross-chunk partial-line `carry : List UInt8`.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`)
- Runs `grepStepChunk` on every incoming chunk, splits emitted bytes via `splitChunks` (so
  arbitrary `carry + chunk` sizes stay within `maxChunkBytes` = 4,093B slabs), flushes
  `grepFlushCarry` on `eof`, and logs `tag=622 (outBytes, outChunks)` or `tag=629 (errno, 0)`. -/
def runStreamGrepDyn (st : GrepDynState) (ev : StreamActorEvent) :
    StreamActorStep GrepDynState :=
  match st with
  | GrepDynState.init =>
    match ev with
    | StreamActorEvent.okCfg (StreamConfig.pattern needle) _ =>
      StreamActorStep.recv 0 (GrepDynState.waitIn needle.toByteArray.data.toList [] 0 0)
    | _ => StreamActorStep.exit errInval
  | GrepDynState.waitIn needle carry outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        let (outList, carry') := grepStepChunk needle carry data.data.toList
        match splitChunks outList with
        | [] =>
          StreamActorStep.recv 0 (GrepDynState.waitIn needle carry' outBytes outChunks)
        | first :: rest =>
          let n := byteArrayLenU64 first
          StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks first)
            (GrepDynState.sendPending needle carry' rest (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        let flushed := grepFlushCarry needle carry
        match splitChunks flushed with
        | [] =>
          StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
            (GrepDynState.afterEof outBytes outChunks)
        | first :: rest =>
          let n := byteArrayLenU64 first
          StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks first)
            (GrepDynState.sendFlush rest (outBytes + n) (outChunks + 1))
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (GrepDynState.afterErr e)
    | _ => StreamActorStep.exit 32
  | GrepDynState.sendPending needle carry pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0 (GrepDynState.waitIn needle carry outBytes outChunks)
      | nextChunk :: rest =>
        let n := byteArrayLenU64 nextChunk
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks nextChunk)
          (GrepDynState.sendPending needle carry rest (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32 -- EPIPE: downstream closed early
  | GrepDynState.sendFlush pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (GrepDynState.afterEof outBytes outChunks)
      | nextChunk :: rest =>
        let n := byteArrayLenU64 nextChunk
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks nextChunk)
          (GrepDynState.sendFlush rest (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | GrepDynState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 622 outBytes outChunks (GrepDynState.done 0)
    | _ => StreamActorStep.exit 32
  | GrepDynState.afterErr e =>
    StreamActorStep.log 629 e 0 (GrepDynState.done e)
  | GrepDynState.done code =>
    StreamActorStep.exit code

/-- State machine for `runStreamTee` (`init` is nullary tag 0). -/
inductive TeeState where
  | init
  | waitIn        (chunks : UInt64)
  | sendSecond    (msg : StreamMsg) (chunks : UInt64)
  | afterBoth     (chunks : UInt64)
  | sendEofSecond (msg : StreamMsg) (totalBytes totalChunks : UInt64)
  | afterEof      (totalBytes totalChunks : UInt64)
  | sendErrSecond (msg : StreamMsg) (errno : UInt64)
  | afterErr      (errno : UInt64)
  | done          (code : UInt64)

/-- Reusable pure-Ix **Zero-Copy `PF_R` 1→2 Stream Fan-Out** actor driver (`ix-tee`):
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut A`, `ch2` = `StreamOut B`
- Retains `msg` in state across the first `sendFrozen 1` so `ixos_actor_entry` keeps the
  `PF_R` `StreamMsg` arena alive and sends the **exact same `ArenaId`** zero-copy to BOTH
  `ch1` and `ch2`, then drops the local ref automatically on `recv 0`.
- Logs `actor-log tag=625 v0=<totalBytes> v1=<totalChunks>` on clean `eof`, or `tag=629` on error. -/
def runStreamTee (st : TeeState) (ev : StreamActorEvent) : StreamActorStep TeeState :=
  match st with
  | TeeState.init =>
    StreamActorStep.recv 0 (TeeState.waitIn 0)
  | TeeState.waitIn chunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ _ =>
        StreamActorStep.sendFrozen 1 msg (TeeState.sendSecond msg (chunks + 1))
      | StreamMsg.eof totalBytes totalChunks =>
        StreamActorStep.sendFrozen 1 msg (TeeState.sendEofSecond msg totalBytes totalChunks)
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 msg (TeeState.sendErrSecond msg e)
    | _ => StreamActorStep.exit 32
  | TeeState.sendSecond msg chunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.sendFrozen 2 msg (TeeState.afterBoth chunks)
    | _ => StreamActorStep.exit 32
  | TeeState.afterBoth chunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.recv 0 (TeeState.waitIn chunks)
    | _ => StreamActorStep.exit 32
  | TeeState.sendEofSecond msg totalBytes totalChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.sendFrozen 2 msg (TeeState.afterEof totalBytes totalChunks)
    | _ => StreamActorStep.exit 32
  | TeeState.afterEof totalBytes totalChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 625 totalBytes totalChunks (TeeState.done 0)
    | _ => StreamActorStep.exit 32
  | TeeState.sendErrSecond msg e =>
    StreamActorStep.sendFrozen 2 msg (TeeState.afterErr e)
  | TeeState.afterErr e =>
    StreamActorStep.log 629 e 0 (TeeState.done e)
  | TeeState.done code =>
    StreamActorStep.exit code

/-! ## 5. Pure-Ix Network ↔ Stream Bridge Drivers (Zero `NatLib`) -/

/-- Dual-type actor event for Net ↔ Stream bridge stages (`runNetTcpSource`,
`runNetTcpSourceSock`, `runNetTcpSink`, `runNetTcpSinkSock`; `ixos_actor_entry` tags `0..5`):
- `recv 0` or `recv 2` delivers `okObj (msg : StreamMsg)` (`tag 2`)
- `recv 1` delivers `okReply (rep : IxOS.Net.NetResp)` (`tag 4`)
- startup `SpawnArg.frozen StreamConfig` delivers `okCfg (cfg : StreamConfig)` (`tag 5`) -/
inductive NetBridgeActorEvent where
  | init
  | okWord  (val : UInt64)
  | okObj   (msg : StreamMsg) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : IxOS.Net.NetResp) (info : UInt64)
  | okCfg   (cfg : IxOS.Abi.StreamConfig) (info : UInt64)

/-- Dual-type actor step for Net ↔ Stream bridge stages (`ixos_actor_entry` tags `0..9`):
- `sendNet` (`tag 3`): sends `IxOS.Net.NetReq` over a `NetCap` request channel (`ch0`)
- `sendStream` (`tag 9`): sends `StreamMsg` over a `StreamOut` channel (`ch2`) -/
inductive NetBridgeActorStep (S : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendNet    (chanIdx : UInt64) (val : IxOS.Net.NetReq) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : IxOS.Net.NetReq) (next : S)
  | recv       (chanIdx : UInt64) (next : S)
  | callWord   (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen (slotIdx : UInt64) (val : IxOS.Net.NetResp) (retOwned : UInt64) (next : S)
  | callOwned  (slotIdx : UInt64) (val : IxOS.Net.NetResp) (retOwned : UInt64) (next : S)
  | sendStream (chanIdx : UInt64) (val : StreamMsg) (next : S)

private def parsePortDecGo (acc : UInt64) : List UInt8 → Option UInt64
  | [] => if u64Lt 0 acc then some acc else none
  | b :: rest =>
    let n := b.toUInt64
    if u64Lt 47 n && u64Lt n 58 then
      let next := acc * 10 + (n - 48)
      if u64Lt next 65536 then parsePortDecGo next rest else none
    else none

/-- Parse a non-empty ASCII decimal TCP/UDP port strictly in `1..65535` (overflow-safe on
every digit step, zero `NatLib`). Rejects empty input, non-digits, `0`, and any value `≥ 65536`. -/
def parsePortDecStr (s : String) : Option UInt64 :=
  match s.toByteArray.data.toList with
  | [] => none
  | bs => parsePortDecGo 0 bs

private def dropBytesU64 (n : UInt64) : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
    if u64Eq n 0 then b :: rest else dropBytesU64 (n - 1) rest

/-- State machine for `runNetTcpSource` and `runNetTcpSourceSock` (`init` is nullary tag 0). -/
inductive NetTcpSrcState where
  | init
  | waitConnectSend
  | waitConnectResp
  | waitRecvSend     (sockId totalBytes totalChunks : UInt64)
  | waitRecvResp     (sockId totalBytes totalChunks : UInt64)
  | waitRecvYield    (sockId totalBytes totalChunks : UInt64)
  | waitChunkSend    (sockId totalBytes totalChunks : UInt64) (isEof : Bool)
  | waitCloseSend    (totalBytes totalChunks : UInt64)
  | waitCloseResp    (totalBytes totalChunks : UInt64)
  | waitEofSend      (totalBytes totalChunks : UInt64)
  | waitErrCloseSend (errno : UInt64)
  | waitErrCloseResp (errno : UInt64)
  | waitErrSend      (errno : UInt64)
  | done             (code : UInt64)

private def runNetTcpSourceStep (st : NetTcpSrcState) (ev : NetBridgeActorEvent) :
    NetBridgeActorStep NetTcpSrcState :=
  match st with
  | NetTcpSrcState.init =>
    NetBridgeActorStep.exit errInval
  | NetTcpSrcState.waitConnectSend =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 NetTcpSrcState.waitConnectResp
    | _ => NetBridgeActorStep.exit 81
  | NetTcpSrcState.waitConnectResp =>
    match ev with
    | NetBridgeActorEvent.okReply r _ =>
      match r with
      | IxOS.Net.NetResp.okSocket sockId _ _ =>
        NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.recvReq sockId IxOS.Net.maxNetChunkBytes)
          (NetTcpSrcState.waitRecvSend sockId 0 0)
      | IxOS.Net.NetResp.err e =>
        NetBridgeActorStep.sendStream 2 (StreamMsg.err e) (NetTcpSrcState.waitErrSend e)
      | _ => NetBridgeActorStep.exit 82
    | _ => NetBridgeActorStep.exit 83
  | NetTcpSrcState.waitRecvSend sockId totalBytes totalChunks =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (NetTcpSrcState.waitRecvResp sockId totalBytes totalChunks)
    | _ => NetBridgeActorStep.exit 84
  | NetTcpSrcState.waitRecvResp sockId totalBytes totalChunks =>
    match ev with
    | NetBridgeActorEvent.okReply r _ =>
      match r with
      | IxOS.Net.NetResp.okBytes eof data =>
        let got := byteArrayLenU64 data
        if u64Eq got 0 then
          if u64Eq eof 1 then
            NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.closeReq sockId)
              (NetTcpSrcState.waitCloseSend totalBytes totalChunks)
          else
            NetBridgeActorStep.yield (NetTcpSrcState.waitRecvYield sockId totalBytes totalChunks)
        else
          let totalBytes' := totalBytes + got
          let totalChunks' := totalChunks + 1
          let isEof := u64Eq eof 1
          NetBridgeActorStep.sendStream 2 (StreamMsg.chunk totalChunks data)
            (NetTcpSrcState.waitChunkSend sockId totalBytes' totalChunks' isEof)
      | IxOS.Net.NetResp.err e =>
        if u64Eq e IxOS.Net.errAgain then
          NetBridgeActorStep.yield (NetTcpSrcState.waitRecvYield sockId totalBytes totalChunks)
        else
          NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.closeReq sockId)
            (NetTcpSrcState.waitErrCloseSend e)
      | _ => NetBridgeActorStep.exit 85
    | _ => NetBridgeActorStep.exit 86
  | NetTcpSrcState.waitRecvYield sockId totalBytes totalChunks =>
    NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.recvReq sockId IxOS.Net.maxNetChunkBytes)
      (NetTcpSrcState.waitRecvSend sockId totalBytes totalChunks)
  | NetTcpSrcState.waitChunkSend sockId totalBytes totalChunks isEof =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      if isEof then
        NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.closeReq sockId)
          (NetTcpSrcState.waitCloseSend totalBytes totalChunks)
      else
        NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.recvReq sockId IxOS.Net.maxNetChunkBytes)
          (NetTcpSrcState.waitRecvSend sockId totalBytes totalChunks)
    | _ => NetBridgeActorStep.exit 32 -- EPIPE: downstream closed early
  | NetTcpSrcState.waitCloseSend totalBytes totalChunks =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (NetTcpSrcState.waitCloseResp totalBytes totalChunks)
    | _ =>
      NetBridgeActorStep.sendStream 2 (StreamMsg.eof totalBytes totalChunks)
        (NetTcpSrcState.waitEofSend totalBytes totalChunks)
  | NetTcpSrcState.waitCloseResp totalBytes totalChunks =>
    NetBridgeActorStep.sendStream 2 (StreamMsg.eof totalBytes totalChunks)
      (NetTcpSrcState.waitEofSend totalBytes totalChunks)
  | NetTcpSrcState.waitEofSend totalBytes totalChunks =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.log 650 totalBytes totalChunks (NetTcpSrcState.done 0)
    | _ => NetBridgeActorStep.exit 32
  | NetTcpSrcState.waitErrCloseSend e =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (NetTcpSrcState.waitErrCloseResp e)
    | _ =>
      NetBridgeActorStep.sendStream 2 (StreamMsg.err e) (NetTcpSrcState.waitErrSend e)
  | NetTcpSrcState.waitErrCloseResp e =>
    NetBridgeActorStep.sendStream 2 (StreamMsg.err e) (NetTcpSrcState.waitErrSend e)
  | NetTcpSrcState.waitErrSend e =>
    NetBridgeActorStep.log 659 e 0 (NetTcpSrcState.done e)
  | NetTcpSrcState.done code =>
    NetBridgeActorStep.exit code

/-- Reusable pure-Ix **`NetCap` TCP → `StreamOut` Source** bridge actor driver (zero `NatLib`):
- `ch0` = `NetCap.reqChan` (`NetReq`), `ch1` = `NetCap.respChan` (`NetResp`),
  `ch2` = `StreamOut` (`StreamMsg`)
- Connects to `(ip4, port)` (when `port == 0`, reads a decimal port from startup
  `okCfg (StreamConfig.file portStr)`), streams `NetResp.okBytes` chunks out as Monitor-typed
  `PF_R` `StreamMsg.chunk` on `ch2`, yields cooperatively on `-EAGAIN (11)`, closes cleanly on
  peer FIN (`eof == 1`), emits `StreamMsg.eof totalBytes totalChunks`, and logs
  `tag=650 (totalBytes, totalChunks)` (or `tag=659 (errno, 0)` on error). -/
def runNetTcpSource (ip4 port : UInt64) (st : NetTcpSrcState) (ev : NetBridgeActorEvent) :
    NetBridgeActorStep NetTcpSrcState :=
  match st with
  | NetTcpSrcState.init =>
    if u64Eq port 0 then
      match ev with
      | NetBridgeActorEvent.okCfg (StreamConfig.file portStr) _ =>
        match parsePortDecStr portStr with
        | some p =>
          NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.tcpConnectReq ip4 p)
            NetTcpSrcState.waitConnectSend
        | none => NetBridgeActorStep.exit errInval
      | _ => NetBridgeActorStep.exit errInval
    else
      NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.tcpConnectReq ip4 port)
        NetTcpSrcState.waitConnectSend
  | _ => runNetTcpSourceStep st ev

/-- Reusable pure-Ix **`NetCap` Pre-Connected TCP `sockId` → `StreamOut` Source** bridge driver:
same streaming loop as `runNetTcpSource`, starting directly from an already-connected `sockId`
over `NetCap` (`ch0`, `ch1`) and emitting `StreamMsg.chunk` + `StreamMsg.eof` on `ch2`. -/
def runNetTcpSourceSock (sockId : UInt64) (st : NetTcpSrcState) (ev : NetBridgeActorEvent) :
    NetBridgeActorStep NetTcpSrcState :=
  match st with
  | NetTcpSrcState.init =>
    NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.recvReq sockId IxOS.Net.maxNetChunkBytes)
      (NetTcpSrcState.waitRecvSend sockId 0 0)
  | _ => runNetTcpSourceStep st ev

/-- State machine for `runNetTcpSink` and `runNetTcpSinkSock` (`init` is nullary tag 0). -/
inductive NetTcpSinkState where
  | init
  | waitConnectSend
  | waitConnectResp
  | waitStream          (sockId totalBytes totalChunks : UInt64)
  | waitSendReq         (sockId : UInt64) (cur : ByteArray) (totalBytes totalChunks : UInt64)
  | waitSendResp        (sockId : UInt64) (cur : ByteArray) (totalBytes totalChunks : UInt64)
  | waitSendYield       (sockId : UInt64) (cur : ByteArray) (totalBytes totalChunks : UInt64)
  | waitCloseSend       (totalBytes totalChunks : UInt64)
  | waitCloseResp       (totalBytes totalChunks : UInt64)
  | waitNetErrCloseSend (errno : UInt64)
  | waitNetErrCloseResp (errno : UInt64)
  | waitErrCloseSend    (errno : UInt64)
  | waitErrCloseResp    (errno : UInt64)
  | done                (code : UInt64)

private def runNetTcpSinkStep (st : NetTcpSinkState) (ev : NetBridgeActorEvent) :
    NetBridgeActorStep NetTcpSinkState :=
  match st with
  | NetTcpSinkState.init =>
    NetBridgeActorStep.exit errInval
  | NetTcpSinkState.waitConnectSend =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 NetTcpSinkState.waitConnectResp
    | _ => NetBridgeActorStep.exit 81
  | NetTcpSinkState.waitConnectResp =>
    match ev with
    | NetBridgeActorEvent.okReply r _ =>
      match r with
      | IxOS.Net.NetResp.okSocket sockId _ _ =>
        NetBridgeActorStep.recv 2 (NetTcpSinkState.waitStream sockId 0 0)
      | IxOS.Net.NetResp.err e =>
        NetBridgeActorStep.log 663 e 0 (NetTcpSinkState.done e)
      | _ => NetBridgeActorStep.exit 82
    | _ => NetBridgeActorStep.exit 83
  | NetTcpSinkState.waitStream sockId totalBytes totalChunks =>
    match ev with
    | NetBridgeActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.sendReq sockId data)
          (NetTcpSinkState.waitSendReq sockId data totalBytes totalChunks)
      | StreamMsg.eof _ _ =>
        NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.closeReq sockId)
          (NetTcpSinkState.waitCloseSend totalBytes totalChunks)
      | StreamMsg.err e =>
        NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.closeReq sockId)
          (NetTcpSinkState.waitErrCloseSend e)
    | _ => NetBridgeActorStep.exit 85
  | NetTcpSinkState.waitSendReq sockId cur totalBytes totalChunks =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (NetTcpSinkState.waitSendResp sockId cur totalBytes totalChunks)
    | _ => NetBridgeActorStep.exit 86
  | NetTcpSinkState.waitSendResp sockId cur totalBytes totalChunks =>
    match ev with
    | NetBridgeActorEvent.okReply r _ =>
      match r with
      | IxOS.Net.NetResp.okSent n =>
        let curLen := byteArrayLenU64 cur
        if u64Lt n curLen then
          let rem := ByteArray.mk (dropBytesU64 n cur.data.toList).toArray
          NetBridgeActorStep.yield
            (NetTcpSinkState.waitSendYield sockId rem (totalBytes + n) totalChunks)
        else
          NetBridgeActorStep.recv 2
            (NetTcpSinkState.waitStream sockId (totalBytes + n) (totalChunks + 1))
      | IxOS.Net.NetResp.err e =>
        if u64Eq e IxOS.Net.errAgain then
          NetBridgeActorStep.yield
            (NetTcpSinkState.waitSendYield sockId cur totalBytes totalChunks)
        else
          NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.closeReq sockId)
            (NetTcpSinkState.waitNetErrCloseSend e)
      | _ => NetBridgeActorStep.exit 87
    | _ => NetBridgeActorStep.exit 88
  | NetTcpSinkState.waitSendYield sockId cur totalBytes totalChunks =>
    NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.sendReq sockId cur)
      (NetTcpSinkState.waitSendReq sockId cur totalBytes totalChunks)
  | NetTcpSinkState.waitCloseSend totalBytes totalChunks =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (NetTcpSinkState.waitCloseResp totalBytes totalChunks)
    | _ => NetBridgeActorStep.log 660 totalBytes totalChunks (NetTcpSinkState.done 0)
  | NetTcpSinkState.waitCloseResp totalBytes totalChunks =>
    NetBridgeActorStep.log 660 totalBytes totalChunks (NetTcpSinkState.done 0)
  | NetTcpSinkState.waitNetErrCloseSend e =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (NetTcpSinkState.waitNetErrCloseResp e)
    | _ => NetBridgeActorStep.log 663 e 0 (NetTcpSinkState.done e)
  | NetTcpSinkState.waitNetErrCloseResp e =>
    NetBridgeActorStep.log 663 e 0 (NetTcpSinkState.done e)
  | NetTcpSinkState.waitErrCloseSend e =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (NetTcpSinkState.waitErrCloseResp e)
    | _ => NetBridgeActorStep.log 669 e 0 (NetTcpSinkState.done e)
  | NetTcpSinkState.waitErrCloseResp e =>
    NetBridgeActorStep.log 669 e 0 (NetTcpSinkState.done e)
  | NetTcpSinkState.done code =>
    NetBridgeActorStep.exit code

/-- Reusable pure-Ix **`StreamIn` → `NetCap` TCP Writer Sink** bridge actor driver (zero `NatLib`):
- `ch0` = `NetCap.reqChan` (`NetReq`), `ch1` = `NetCap.respChan` (`NetResp`),
  `ch2` = `StreamIn` (`StreamMsg`, delivered as `okObj`)
- Connects to `(ip4, port)` (when `port == 0`, reads a decimal port from startup
  `okCfg (StreamConfig.file portStr)`), writes every `StreamMsg.chunk` over `NetCap` via
  `NetReq.send` (handling partial TCP writes and `-EAGAIN (11)` via cooperative `yield`),
  closes cleanly on `StreamMsg.eof`, and logs `tag=660 (totalBytes, totalChunks)` (or
  `tag=663` on net error / `tag=669` on upstream `StreamMsg.err`). -/
def runNetTcpSink (ip4 port : UInt64) (st : NetTcpSinkState) (ev : NetBridgeActorEvent) :
    NetBridgeActorStep NetTcpSinkState :=
  match st with
  | NetTcpSinkState.init =>
    if u64Eq port 0 then
      match ev with
      | NetBridgeActorEvent.okCfg (StreamConfig.file portStr) _ =>
        match parsePortDecStr portStr with
        | some p =>
          NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.tcpConnectReq ip4 p)
            NetTcpSinkState.waitConnectSend
        | none => NetBridgeActorStep.exit errInval
      | _ => NetBridgeActorStep.exit errInval
    else
      NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.tcpConnectReq ip4 port)
        NetTcpSinkState.waitConnectSend
  | _ => runNetTcpSinkStep st ev

/-- Reusable pure-Ix **`StreamIn` → Pre-Connected `NetCap` TCP `sockId` Sink** bridge driver:
reads `StreamMsg.chunk` from `StreamIn` (`ch2`) and writes every chunk over `NetCap` (`ch0`,
`ch1`) via `NetReq.send` to an already-connected `sockId`, closing cleanly on `StreamMsg.eof`
and logging `tag=660 (totalBytes, totalChunks)`. -/
def runNetTcpSinkSock (sockId : UInt64) (st : NetTcpSinkState) (ev : NetBridgeActorEvent) :
    NetBridgeActorStep NetTcpSinkState :=
  match st with
  | NetTcpSinkState.init =>
    NetBridgeActorStep.recv 2 (NetTcpSinkState.waitStream sockId 0 0)
  | _ => runNetTcpSinkStep st ev

/-! ### Protocol Pin Agreement & Net ↔ Stream Bridge Proofs -/

/-- `IxOS.Abi.netReqHash` matches `IxOS.Net.netReqTypeHash` bit-for-bit. -/
theorem netReqHash_toDigest : IxOS.Abi.netReqHash.toDigest = IxOS.Net.netReqTypeHash := rfl

/-- `IxOS.Abi.netRespHash` matches `IxOS.Net.netRespTypeHash` bit-for-bit. -/
theorem netRespHash_toDigest : IxOS.Abi.netRespHash.toDigest = IxOS.Net.netRespTypeHash := rfl

/-- `parsePortDecStr` rejects malformed huge inputs (zero `UInt64` wraparound), out-of-range
`65536`, and `0`, while accepting valid ports `1..65535`. -/
theorem parsePortDecStr_rejects_overflow_and_bounds :
    parsePortDecStr "99999999999999999999" = none ∧
    parsePortDecStr "65536" = none ∧
    parsePortDecStr "0" = none ∧
    parsePortDecStr "" = none ∧
    parsePortDecStr "65535" = some 65535 ∧
    parsePortDecStr "18088" = some 18088 := by
  decide

/-- Receiving `-EAGAIN` (`11`) in `runNetTcpSource` yields cooperatively with preserved state. -/
theorem runNetTcpSource_eagain_yields (ip4 port sockId totalBytes totalChunks info : UInt64) :
    runNetTcpSource ip4 port
      (NetTcpSrcState.waitRecvResp sockId totalBytes totalChunks)
      (NetBridgeActorEvent.okReply (IxOS.Net.NetResp.err IxOS.Net.errAgain) info) =
    NetBridgeActorStep.yield
      (NetTcpSrcState.waitRecvYield sockId totalBytes totalChunks) := rfl

/-- Peer FIN (`eof = 1`, empty chunk) in `runNetTcpSource` closes the socket and then emits
`StreamMsg.eof totalBytes totalChunks` on `StreamOut` (`ch2`). -/
theorem runNetTcpSource_eof_closes_and_emits (ip4 port sockId totalBytes totalChunks info : UInt64) :
    runNetTcpSource ip4 port
      (NetTcpSrcState.waitRecvResp sockId totalBytes totalChunks)
      (NetBridgeActorEvent.okReply (IxOS.Net.NetResp.okBytes 1 ByteArray.empty) info) =
    NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.closeReq sockId)
      (NetTcpSrcState.waitCloseSend totalBytes totalChunks) ∧
    runNetTcpSource ip4 port
      (NetTcpSrcState.waitCloseResp totalBytes totalChunks)
      (NetBridgeActorEvent.okReply (IxOS.Net.NetResp.okUnit 0) info) =
    NetBridgeActorStep.sendStream 2 (StreamMsg.eof totalBytes totalChunks)
      (NetTcpSrcState.waitEofSend totalBytes totalChunks) := ⟨rfl, rfl⟩

/-- Receiving a `StreamMsg.chunk` on `StreamIn` (`ch2`) in `runNetTcpSink` sends that exact
`ByteArray` over `NetCap` (`ch0`) via `NetReq.send`. -/
theorem runNetTcpSink_chunk_sends_over_net
    (ip4 port sockId seq totalBytes totalChunks info : UInt64) (data : ByteArray) :
    runNetTcpSink ip4 port
      (NetTcpSinkState.waitStream sockId totalBytes totalChunks)
      (NetBridgeActorEvent.okObj (StreamMsg.chunk seq data) info) =
    NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.sendReq sockId data)
      (NetTcpSinkState.waitSendReq sockId data totalBytes totalChunks) := rfl

/-- Receiving `-EAGAIN` (`11`) on `NetReq.send` in `runNetTcpSink` yields cooperatively while
retaining the unsent chunk `cur` for retry. -/
theorem runNetTcpSink_eagain_yields
    (ip4 port sockId totalBytes totalChunks info : UInt64) (cur : ByteArray) :
    runNetTcpSink ip4 port
      (NetTcpSinkState.waitSendResp sockId cur totalBytes totalChunks)
      (NetBridgeActorEvent.okReply (IxOS.Net.NetResp.err IxOS.Net.errAgain) info) =
    NetBridgeActorStep.yield
      (NetTcpSinkState.waitSendYield sockId cur totalBytes totalChunks) := rfl

/-- Receiving `StreamMsg.eof` in `runNetTcpSink` closes `sockId` cleanly and logs
`(totalBytes, totalChunks)` with `tag=660`. -/
theorem runNetTcpSink_eof_closes_and_logs
    (ip4 port sockId eofBytes eofChunks totalBytes totalChunks info : UInt64) :
    runNetTcpSink ip4 port
      (NetTcpSinkState.waitStream sockId totalBytes totalChunks)
      (NetBridgeActorEvent.okObj (StreamMsg.eof eofBytes eofChunks) info) =
    NetBridgeActorStep.sendNet 0 (IxOS.Net.NetCap.closeReq sockId)
      (NetTcpSinkState.waitCloseSend totalBytes totalChunks) ∧
    runNetTcpSink ip4 port
      (NetTcpSinkState.waitCloseResp totalBytes totalChunks)
      (NetBridgeActorEvent.okReply (IxOS.Net.NetResp.okUnit 0) info) =
    NetBridgeActorStep.log 660 totalBytes totalChunks (NetTcpSinkState.done 0) := ⟨rfl, rfl⟩

end IxOS.Stream
