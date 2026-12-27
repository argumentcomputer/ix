import IxOS.Util.Common

/-!
# `IxOS.Util.Cp` — Pure-Ix Capability-Scoped Multi-Chunk File Copy (`ix-cp`)

Capability-scoped, zero-ambient-authority file copy utility (`capFsActorPair`,
`ch0 = DirCap.reqChan` (`FsReq`), `ch1 = DirCap.respChan` (`FsResp`)) that copies a regular
file `src` to `dst` inside an attenuated `DirCap` in bounded `maxChunkBytes` (4,093-byte)
`PF_R` chunks and prints a bounded summary line to stdout via `ConsoleFsStep.consoleWrite`
(`tag 11`).

## Design & Machine-Checked Guarantees
- **Startup fail-closed validation (`validCpPaths`, `maxCpPathBytes = 249`):** Rejects
  non-`okCfg` events, non-`StreamConfig.pair` configs, empty `src`/`dst`, paths strictly
  longer than `249` bytes (matching `linux_fs_sip.c`'s `< 250` limit via exact wrap-free
  `bytesLenGt`), any path failing `IxOS.Util.validRelPathBytes maxCpPathBytes` (rejecting
  `.`, `..`, leading/trailing `/`, `//`, `\`, NUL/`\r`/`\n`/control bytes, and non-ASCII
  `≥ 128`, closing `src="a"`, `dst="./a"` bypasses), and `src = dst` (preventing
  self-overwrite truncation!) immediately with `ConsoleFsStep.exit errInval` (`22`) before
  issuing any FS RPC.
- **Directory & special-file protection (`waitStatResp`):** Queries `DirCap.statReq src`
  first; refuses directories (`kindDir`) with `log 709 errIsDir 0` -> `exit 21` (`EISDIR`)
  and refuses any non-regular node (`kind ≠ kindFile`, e.g., `kind = 0` for FIFO/socket/device)
  with `log 709 errInval 0` -> `exit 22` (`EINVAL`) without reading `src` or touching `dst`.
  Any `FsResp.err e` (e.g., `ENOENT = 2`, `EACCES = 13` on RO `DirCap`, `EISDIR = 21` if
  `dst` is a directory) logs `tag=709 v0=e v1=0` and exits `e`.
- **Atomic 0B files & chunked multi-slab copy in O(1) `PF_R` arenas:**
  - Empty regular files (`sz = 0`, or shrunk to `0B` before chunk 0) write `ByteArray.empty`
    via `DirCap.writeAtomicReq dst ByteArray.empty`.
  - Non-empty files copy in `maxChunkBytes` (4,093-byte) chunks: chunk 0 creates/truncates
    with `openCreateTrunc` (`3`), and chunks `1..k` perform positional `pwrite` (`flags = 0`)
    at exact cumulative offset `off`.
  - In `waitWriteResp`, a zero-byte write (`FsResp.okWrite 0`) or any pre-addition `< 2^63`
    overflow on `off + n` (checked via `IxOS.Util.u64AddChecked63 off n`) or `totalSz ≥ 2^63`
    (checked via `IxOS.Util.u64Fits63 totalSz`) fails closed with `log 709 errInval 0` -> `exit 22`.
  - No state retains a `PF_R` `FsResp` `ByteArray`, so `tender.c` reclaims every consumed
    `PF_R` arena at each `recv 1` boundary (O(1) slabs for arbitrarily large files).
- **Bounded `consoleWrite` (`≤ 4,093B`):** Summary output `"copied <bytes>B: <src> -> <dst>\n"`
  is sliced lazily via `IxOS.Util.splitBytesSlice maxChunkBytes` and `IxOS.Util.strOfBytes`,
  with machine-checked theorem `runFsCpPair_consoleWrite_bounded` proving
  `text.toByteArray.size ≤ maxChunkBytes.toNat` unconditionally for every state and event.
- **Zero-`NatLib`, `Init`-only pure Lean 4:** Uses branchless `IxOS.Fs.{u8Eq, u64Eq, u64Lt}`,
  tail-recursive `IxOS.Util.{listApp, bytesEq, u64ToDecBytes, strOfBytes, splitBytesSlice}`,
  zero `sorry`/`axiom`/`native_decide`/`bv_decide`/`partial`/`unsafe`.
-/

set_option autoImplicit false

namespace IxOS.Util.Cp

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Path Limits, State Machine & Pure `IxCC`-Safe Helpers -/

/-- Maximum permitted byte length of `src` or `dst` relative path (`maxSafeFsPathBytes = 249`). -/
def maxCpPathBytes : UInt64 := maxSafeFsPathBytes

/-- State machine for `runFsCpPair` (`init` MUST remain nullary constructor 0 / tag 0). -/
inductive CpState where
  | init
  | waitStatSend  (src dst : String)
  | waitStatResp  (src dst : String)
  | waitEmptySend (src dst : String)
  | waitEmptyResp (src dst : String)
  | waitReadSend  (src dst : String) (off chunks : UInt64)
  | waitReadResp  (src dst : String) (off chunks : UInt64)
  | waitWriteSend (src dst : String) (off chunks totalSz : UInt64)
  | waitWriteResp (src dst : String) (off chunks totalSz : UInt64)
  | afterWrite    (pending : List UInt8) (totalBytes totalChunks : UInt64)
  | done          (code : UInt64)

/-- Tail-recursive, structurally recursive exact length bound check (zero `NatLib`, never wraps):
returns `true` iff `bs` has strictly more than `cap.toNat` bytes. -/
def bytesLenGt (cap : UInt64) : List UInt8 → Bool
  | [] => false
  | _ :: rest =>
    if u64Eq cap 0 then true
    else bytesLenGt (cap - 1) rest

/-- Validate `(srcBs, dstBs)` for `ix-cp`: both paths must be non-empty, neither may exceed
`maxCpPathBytes` (`249`), both must pass `validRelPathBytes maxCpPathBytes` (printable ASCII,
no `.`/`..`, no leading/trailing `/` or `//`, no `\`, no control or non-ASCII bytes), and
`srcBs ≠ dstBs` (preventing self-overwrite truncation). -/
def validCpPaths (srcBs dstBs : List UInt8) : Bool :=
  match srcBs, dstBs with
  | [], _ => false
  | _, [] => false
  | _ :: _, _ :: _ =>
    !bytesLenGt maxCpPathBytes srcBs &&
    !bytesLenGt maxCpPathBytes dstBs &&
    validRelPathBytes maxCpPathBytes srcBs &&
    validRelPathBytes maxCpPathBytes dstBs &&
    !bytesEq srcBs dstBs

/-- Format the copy completion summary line `"copied <bytes>B: <src> -> <dst>\n"` as pure
`List UInt8` (tail-recursive, zero `NatLib`). -/
def formatCopySummary (bytes : UInt64) (src dst : List UInt8) : List UInt8 :=
  listApp [99, 111, 112, 105, 101, 100, 32]
    (listApp (u64ToDecBytes bytes)
      (listApp [66, 58, 32]
        (listApp src
          (listApp [32, 45, 62, 32]
            (listApp dst [10])))))

private def emitSlice (bytes : List UInt8) (totalBytes totalChunks : UInt64) :
    ConsoleFsStep CpState :=
  let (head, tail) := splitBytesSlice maxChunkBytes bytes
  ConsoleFsStep.consoleWrite (strOfBytes head)
    (CpState.afterWrite tail totalBytes totalChunks)

private def emitSummary (src dst : String) (totalBytes totalChunks : UInt64) :
    ConsoleFsStep CpState :=
  emitSlice
    (formatCopySummary totalBytes src.toByteArray.data.toList dst.toByteArray.data.toList)
    totalBytes totalChunks

/-! ## 2. Pure-Ix `ix-cp` Actor Driver (`runFsCpPair`) -/

/-- Pure-Ix **`ix-cp` Capability-Scoped Multi-Chunk File Copy** actor driver (`capFsActorPair`):
- `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`, delivered as
  `ConsoleFsEvent.okReply` tag 4 by `tender.c`).
- Starts on `ConsoleFsEvent.okCfg (StreamConfig.pair src dst) _`; rejects empty paths,
  paths `> maxCpPathBytes` (`255`), `src = dst`, non-`.pair` configs, and non-`okCfg` events
  immediately with `ConsoleFsStep.exit errInval` (`22`).
- Stats `src` first: refuses directories (`kindDir`) with `log 709 errIsDir 0` -> `exit 21`,
  and refuses any other non-regular file (`kind ≠ kindFile`, e.g., FIFO/socket/device with
  `kind = 0`) with `log 709 errInval 0` -> `exit 22` without touching `dst`.
- Writes 0-byte regular files atomically (`DirCap.writeAtomicReq dst ByteArray.empty`); copies
  non-empty files in `maxChunkBytes` (4,093-byte) chunks with `openCreateTrunc` on chunk 0
  and positional `pwrite` (`flags = 0`) on chunks `1..k`.
- Fails closed with `log 709 errInval 0` -> `exit 22` on zero-byte chunk writes
  (`FsResp.okWrite 0`) or if `off`, `n`, `off + n`, or `totalSz` has bit 63 set (`≥ 2^63`)
  before comparing `u64Lt off' totalSz`.
- Emits `"copied <bytes>B: <src> -> <dst>\n"` via lazily sliced `splitBytesSlice maxChunkBytes`
  + `strOfBytes`, logs `tag=719 v0=bytes v1=chunks`, and exits `0`.
- On any `FsResp.err e`, logs `tag=709 v0=e v1=0` and exits `e`. Exits `32` (`EPIPE`) on FS
  IPC channel errors and `91` on unexpected events, unexpected `FsResp` variants, or
  `consoleWrite` failures. -/
def runFsCpPair (st : CpState) (ev : ConsoleFsEvent) : ConsoleFsStep CpState :=
  match st with
  | CpState.init =>
    match ev with
    | ConsoleFsEvent.okCfg (StreamConfig.pair src dst) _ =>
      let srcBs := src.toByteArray.data.toList
      let dstBs := dst.toByteArray.data.toList
      if validCpPaths srcBs dstBs then
        ConsoleFsStep.sendFrozen 0 (DirCap.statReq src) (CpState.waitStatSend src dst)
      else
        ConsoleFsStep.exit errInval
    | _ => ConsoleFsStep.exit errInval
  | CpState.waitStatSend src dst =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (CpState.waitStatResp src dst)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CpState.waitStatResp src dst =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okStat kind sz _ =>
        if u64Eq kind kindDir then
          ConsoleFsStep.log 709 errIsDir 0 (CpState.done errIsDir)
        else if !u64Eq kind kindFile then
          ConsoleFsStep.log 709 errInval 0 (CpState.done errInval)
        else if u64Eq sz 0 then
          ConsoleFsStep.sendFrozen 0 (DirCap.writeAtomicReq dst ByteArray.empty)
            (CpState.waitEmptySend src dst)
        else
          ConsoleFsStep.sendFrozen 0 (DirCap.readReq src 0 maxChunkBytes)
            (CpState.waitReadSend src dst 0 0)
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (CpState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CpState.waitEmptySend src dst =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (CpState.waitEmptyResp src dst)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CpState.waitEmptyResp src dst =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okWrite _ =>
        emitSummary src dst 0 0
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (CpState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CpState.waitReadSend src dst off chunks =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (CpState.waitReadResp src dst off chunks)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CpState.waitReadResp src dst off chunks =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okBytes totalSz _ data =>
        let got := byteArrayLenU64 data
        if u64Eq got 0 then
          if u64Eq chunks 0 then
            ConsoleFsStep.sendFrozen 0 (DirCap.writeAtomicReq dst ByteArray.empty)
              (CpState.waitEmptySend src dst)
          else
            emitSummary src dst off chunks
        else
          ConsoleFsStep.sendFrozen 0 (DirCap.writeChunkReq dst off data (u64Eq chunks 0))
            (CpState.waitWriteSend src dst off chunks totalSz)
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (CpState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CpState.waitWriteSend src dst off chunks totalSz =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (CpState.waitWriteResp src dst off chunks totalSz)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CpState.waitWriteResp src dst off chunks totalSz =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okWrite n =>
        if u64Eq n 0 then
          ConsoleFsStep.log 709 errInval 0 (CpState.done errInval)
        else
          match u64AddChecked63 off n with
          | none =>
            ConsoleFsStep.log 709 errInval 0 (CpState.done errInval)
          | some off' =>
            if !u64Fits63 totalSz then
              ConsoleFsStep.log 709 errInval 0 (CpState.done errInval)
            else
              let chunks' := chunks + 1
              if u64Lt off' totalSz then
                ConsoleFsStep.sendFrozen 0 (DirCap.readReq src off' maxChunkBytes)
                  (CpState.waitReadSend src dst off' chunks')
              else
                emitSummary src dst off' chunks'
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (CpState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CpState.afterWrite pending totalBytes totalChunks =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      match pending with
      | [] =>
        ConsoleFsStep.log 719 totalBytes totalChunks (CpState.done 0)
      | _ :: _ =>
        emitSlice pending totalBytes totalChunks
    | _ => ConsoleFsStep.exit 91
  | CpState.done code =>
    ConsoleFsStep.exit code

/-! ## 3. Machine-Checked Formal Soundness, Bounds & Fail-Closed Proofs -/

private theorem u64Eq_iff (a b : UInt64) : u64Eq a b = true ↔ a = b := by
  unfold u64Eq
  constructor
  · intro h
    cases hx : (a ^^^ b).toNat with
    | zero =>
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      have htb : (a ^^^ b).toNat.testBit i = false := by simp [hx]
      rw [UInt64.toNat_xor, Nat.testBit_xor] at htb
      cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp_all
    | succ _ =>
      rw [hx] at h
      cases h
  · intro h
    subst h
    simp

private theorem u64Eq_false_of_ne {a b : UInt64} (h : a ≠ b) : u64Eq a b = false := by
  cases heq : u64Eq a b with
  | false => rfl
  | true => exact absurd ((u64Eq_iff a b).mp heq) h

private theorem u64Fits63_false_of_ge {x : UInt64} (h : 2 ^ 63 ≤ x.toNat) :
    u64Fits63 x = false := by
  cases hf : u64Fits63 x with
  | false => rfl
  | true =>
    have hlt := (u64Fits63_iff x).mp hf
    omega

private theorem strOfBytes_size (bs : List UInt8) :
    bs.length = (strOfBytes bs).toByteArray.size := by
  have h := congrArg List.length (strOfBytes_toByteArray bs)
  rw [Array.length_toList, sanitizeAscii_length] at h
  exact h.symm

private theorem byteArrayLenU64_go_toNat (acc : UInt64) (xs : List UInt8)
    (hFit : acc.toNat + xs.length < 2 ^ 64) :
    acc.toNat + xs.length = (byteArrayLenU64.go acc xs).toNat := by
  induction xs generalizing acc with
  | nil =>
    simp [byteArrayLenU64.go]
  | cons _ rest ih =>
    simp only [byteArrayLenU64.go, List.length_cons] at hFit ⊢
    have hadd : (acc + 1).toNat = acc.toNat + 1 := by
      rw [UInt64.toNat_add]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have hrec := ih (acc + 1) (by rw [hadd]; omega)
    rw [hadd] at hrec
    omega

private theorem byteArrayLenU64_ne_zero (data : ByteArray)
    (hNonEmpty : 0 < data.size) (hFit : data.size < 2 ^ 64) :
    u64Eq (byteArrayLenU64 data) 0 = false := by
  have hlen : data.data.toList.length = data.size := Array.length_toList
  have hnat : data.size = (byteArrayLenU64 data).toNat := by
    unfold byteArrayLenU64
    have hgo := byteArrayLenU64_go_toNat 0 data.data.toList (by simp [hlen]; exact hFit)
    simpa [hlen] using hgo
  apply u64Eq_false_of_ne
  intro hz
  rw [hz] at hnat
  have h0 : (0 : UInt64).toNat = 0 := rfl
  omega

/-- Exact specification of `bytesLenGt`: returns `true` iff `bs` has strictly more than
`cap.toNat` bytes (exact for all `UInt64` and all lists, never wraps). -/
theorem bytesLenGt_iff (cap : UInt64) (bs : List UInt8) :
    bytesLenGt cap bs = true ↔ cap.toNat < bs.length := by
  induction bs generalizing cap with
  | nil =>
    simp [bytesLenGt]
  | cons _ rest ih =>
    unfold bytesLenGt
    by_cases hz : cap = 0
    · subst hz
      have heq : u64Eq 0 0 = true := (u64Eq_iff 0 0).mpr rfl
      simp [heq]
    · have hne : u64Eq cap 0 = false := u64Eq_false_of_ne hz
      have hpos : 0 < cap.toNat := by
        cases h : cap.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp h) hz
        | succ _ => omega
      have hsub : (cap - 1).toNat = cap.toNat - 1 := by
        have hle : (1 : UInt64) ≤ cap := UInt64.le_iff_toNat_le.mpr hpos
        rw [UInt64.toNat_sub_of_le cap 1 hle]
        rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte, ih (cap - 1), hsub, List.length_cons]
      omega

/-- Exact specification of `validCpPaths`: accepts `(srcBs, dstBs)` iff both are non-empty,
neither exceeds `maxCpPathBytes` (`249`), both satisfy `validRelPathBytes maxCpPathBytes`,
and `srcBs ≠ dstBs`. -/
theorem validCpPaths_iff (srcBs dstBs : List UInt8) :
    validCpPaths srcBs dstBs = true ↔
      srcBs ≠ [] ∧ dstBs ≠ [] ∧
      srcBs.length ≤ maxCpPathBytes.toNat ∧ dstBs.length ≤ maxCpPathBytes.toNat ∧
      validRelPathBytes maxCpPathBytes srcBs = true ∧
      validRelPathBytes maxCpPathBytes dstBs = true ∧
      srcBs ≠ dstBs := by
  cases srcBs with
  | nil =>
    simp [validCpPaths]
  | cons s ss =>
    cases dstBs with
    | nil =>
      simp [validCpPaths]
    | cons d ds =>
      unfold validCpPaths
      simp only [Bool.and_eq_true, Bool.not_eq_true', ne_eq, reduceCtorEq, not_false_eq_true,
        true_and]
      have h1 : bytesLenGt maxCpPathBytes (s :: ss) = false ↔
          (s :: ss).length ≤ maxCpPathBytes.toNat := by
        cases h : bytesLenGt maxCpPathBytes (s :: ss) with
        | false =>
          have hnot : ¬ (maxCpPathBytes.toNat < (s :: ss).length) := by
            intro hlt
            have ht := (bytesLenGt_iff maxCpPathBytes (s :: ss)).mpr hlt
            rw [h] at ht
            cases ht
          exact ⟨fun _ => Nat.le_of_not_lt hnot, fun _ => rfl⟩
        | true =>
          have hlt := (bytesLenGt_iff maxCpPathBytes (s :: ss)).mp h
          exact ⟨(fun hf => nomatch hf), fun hle => absurd hle (Nat.not_le_of_gt hlt)⟩
      have h2 : bytesLenGt maxCpPathBytes (d :: ds) = false ↔
          (d :: ds).length ≤ maxCpPathBytes.toNat := by
        cases h : bytesLenGt maxCpPathBytes (d :: ds) with
        | false =>
          have hnot : ¬ (maxCpPathBytes.toNat < (d :: ds).length) := by
            intro hlt
            have ht := (bytesLenGt_iff maxCpPathBytes (d :: ds)).mpr hlt
            rw [h] at ht
            cases ht
          exact ⟨fun _ => Nat.le_of_not_lt hnot, fun _ => rfl⟩
        | true =>
          have hlt := (bytesLenGt_iff maxCpPathBytes (d :: ds)).mp h
          exact ⟨(fun hf => nomatch hf), fun hle => absurd hle (Nat.not_le_of_gt hlt)⟩
      have h3 : bytesEq (s :: ss) (d :: ds) = false ↔ (s :: ss) ≠ (d :: ds) := by
        cases h : bytesEq (s :: ss) (d :: ds) with
        | false =>
          have hne : (s :: ss) ≠ (d :: ds) := fun heq => by
            have ht := (bytesEq_iff (s :: ss) (d :: ds)).mpr heq
            rw [h] at ht
            cases ht
          simp [hne]
        | true =>
          have heq := (bytesEq_iff (s :: ss) (d :: ds)).mp h
          simp [heq]
      rw [h1, h2, h3]
      simp only [and_assoc]

/-- Exact byte specification of `formatCopySummary` (tail-recursive RHS for `AutoHints` safety). -/
theorem formatCopySummary_eq (bytes : UInt64) (src dst : List UInt8) :
    [99, 111, 112, 105, 101, 100, 32] ++
    u64ToDecBytes bytes ++
    [66, 58, 32] ++ src ++ [32, 45, 62, 32] ++ dst ++ [10] =
      formatCopySummary bytes src dst := by
  simp [formatCopySummary, listApp_eq, List.append_assoc]

private theorem emitSlice_consoleWrite_bounded (bytes : List UInt8) (totalBytes totalChunks : UInt64)
    (text : String) (next : CpState)
    (h : emitSlice bytes totalBytes totalChunks = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold emitSlice at h
  injection h with htext _
  subst htext
  rw [← strOfBytes_size]
  exact splitBytesSlice_fst_length_le maxChunkBytes bytes

/-- **Bounded `consoleWrite` invariant on the executed `runFsCpPair`:** every
`ConsoleFsStep.consoleWrite text next` emitted by `runFsCpPair` (across all states and events,
including arbitrarily long `src`, `dst`, or `pending`) satisfies
`text.toByteArray.size ≤ maxChunkBytes.toNat` (`4,093` bytes), preventing both `IxCC` class-58
slab OOM and `tender.c`'s 8,192B buffer truncation. -/
theorem runFsCpPair_consoleWrite_bounded (st : CpState) (ev : ConsoleFsEvent)
    (text : String) (next : CpState)
    (h : runFsCpPair st ev = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg info =>
      cases cfg with
      | pair src dst =>
        dsimp only [runFsCpPair] at h
        split at h <;> cases h
      | _ => simp [runFsCpPair] at h
    | _ => simp [runFsCpPair] at h
  | waitStatSend src dst =>
    cases ev <;> simp [runFsCpPair] at h
  | waitStatResp src dst =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okStat kind sz mtime =>
        dsimp only [runFsCpPair] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h <;> cases h
      | err e => simp [runFsCpPair] at h
      | _ => simp [runFsCpPair] at h
    | _ => simp [runFsCpPair] at h
  | waitEmptySend src dst =>
    cases ev <;> simp [runFsCpPair] at h
  | waitEmptyResp src dst =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okWrite n =>
        dsimp only [runFsCpPair, emitSummary] at h
        exact emitSlice_consoleWrite_bounded _ 0 0 text next h
      | err e => simp [runFsCpPair] at h
      | _ => simp [runFsCpPair] at h
    | _ => simp [runFsCpPair] at h
  | waitReadSend src dst off chunks =>
    cases ev <;> simp [runFsCpPair] at h
  | waitReadResp src dst off chunks =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okBytes totalSz mtime data =>
        dsimp only [runFsCpPair] at h
        split at h
        · split at h
          · cases h
          · exact emitSlice_consoleWrite_bounded _ off chunks text next h
        · cases h
      | err e => simp [runFsCpPair] at h
      | _ => simp [runFsCpPair] at h
    | _ => simp [runFsCpPair] at h
  | waitWriteSend src dst off chunks totalSz =>
    cases ev <;> simp [runFsCpPair] at h
  | waitWriteResp src dst off chunks totalSz =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okWrite n =>
        dsimp only [runFsCpPair] at h
        split at h
        · cases h
        · cases hadd : u64AddChecked63 off n with
          | none => rw [hadd] at h; cases h
          | some off' =>
            rw [hadd] at h
            dsimp only at h
            split at h
            · cases h
            · split at h
              · cases h
              · exact emitSlice_consoleWrite_bounded _ off' (chunks + 1) text next h
      | err e => simp [runFsCpPair] at h
      | _ => simp [runFsCpPair] at h
    | _ => simp [runFsCpPair] at h
  | afterWrite pending totalBytes totalChunks =>
    cases ev with
    | okWord w =>
      dsimp only [runFsCpPair] at h
      cases pending with
      | nil => cases h
      | cons b rest =>
        exact emitSlice_consoleWrite_bounded (b :: rest) totalBytes totalChunks text next h
    | _ => simp [runFsCpPair] at h
  | done code =>
    simp [runFsCpPair] at h

/-- **Fail-closed startup validation on the executed `runFsCpPair`:** `runFsCpPair` immediately
exits `errInval` (`22`) without issuing any FS RPC on any invalid startup event:
- non-`okCfg` events (`init`, `okWord`, `okObj`, `err`, `okReply`),
- non-`StreamConfig.pair` configs (`StreamConfig.file`, `StreamConfig.pattern`),
- empty `src` or `dst` (`size = 0`),
- oversized `src` or `dst` (`size > maxCpPathBytes.toNat = 249`),
- unsafe `src` or `dst` (`validRelPathBytes maxCpPathBytes _ = false`: `.`, `..`, leading/trailing
  `/`, `//`, `\`, control bytes, or non-ASCII `≥ 128`), or
- identical paths (`src.toByteArray = dst.toByteArray`). -/
theorem runFsCpPair_rejects_bad_cfg (ev : ConsoleFsEvent)
    (hBad : match ev with
      | ConsoleFsEvent.okCfg (StreamConfig.pair src dst) _ =>
        src.toByteArray.size = 0 ∨
        dst.toByteArray.size = 0 ∨
        maxCpPathBytes.toNat < src.toByteArray.size ∨
        maxCpPathBytes.toNat < dst.toByteArray.size ∨
        validRelPathBytes maxCpPathBytes src.toByteArray.data.toList = false ∨
        validRelPathBytes maxCpPathBytes dst.toByteArray.data.toList = false ∨
        src.toByteArray = dst.toByteArray
      | _ => True) :
    runFsCpPair CpState.init ev = ConsoleFsStep.exit errInval := by
  cases ev with
  | init => rfl
  | okWord _ => rfl
  | okObj _ _ => rfl
  | err _ => rfl
  | okReply _ _ => rfl
  | okCfg cfg info =>
    cases cfg with
    | file _ => rfl
    | pattern _ => rfl
    | pair src dst =>
      dsimp only [runFsCpPair]
      have hfalse : validCpPaths src.toByteArray.data.toList dst.toByteArray.data.toList = false := by
        cases hv : validCpPaths src.toByteArray.data.toList dst.toByteArray.data.toList with
        | false => rfl
        | true =>
          have ⟨hsNe, hdNe, hsLe, hdLe, hsVal, hdVal, hNe⟩ := (validCpPaths_iff _ _).mp hv
          have hsLen : src.toByteArray.data.toList.length = src.toByteArray.size := Array.length_toList
          have hdLen : dst.toByteArray.data.toList.length = dst.toByteArray.size := Array.length_toList
          rcases hBad with h0 | h0 | hgt | hgt | hinv | hinv | heq
          · exact absurd (List.eq_nil_of_length_eq_zero (by rw [hsLen, h0])) hsNe
          · exact absurd (List.eq_nil_of_length_eq_zero (by rw [hdLen, h0])) hdNe
          · omega
          · omega
          · rw [hsVal] at hinv; cases hinv
          · rw [hdVal] at hinv; cases hinv
          · exact absurd (congrArg (fun ba => ba.data.toList) heq) hNe
      simp [hfalse]

/-- **Self-overwrite protection on the executed `runFsCpPair`:** copying a path onto itself
(`src = dst`) immediately exits `errInval` (`22`) without issuing any FS RPC (preventing
`openCreateTrunc` truncation of the source file). -/
theorem runFsCpPair_rejects_same_path (path : String) (info : UInt64) :
    runFsCpPair CpState.init (ConsoleFsEvent.okCfg (StreamConfig.pair path path) info) =
      ConsoleFsStep.exit errInval :=
  runFsCpPair_rejects_bad_cfg _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- **Valid startup transition:** when `src` and `dst` are non-empty, `≤ 249` bytes, valid
under `validRelPathBytes maxCpPathBytes`, and distinct, `runFsCpPair` issues `DirCap.statReq src`
on channel `0`. -/
theorem runFsCpPair_valid_cfg_stats (src dst : String) (info : UInt64)
    (hSrcNe : 0 < src.toByteArray.size)
    (hDstNe : 0 < dst.toByteArray.size)
    (hSrcLe : src.toByteArray.size ≤ maxCpPathBytes.toNat)
    (hDstLe : dst.toByteArray.size ≤ maxCpPathBytes.toNat)
    (hSrcVal : validRelPathBytes maxCpPathBytes src.toByteArray.data.toList = true)
    (hDstVal : validRelPathBytes maxCpPathBytes dst.toByteArray.data.toList = true)
    (hDiff : src.toByteArray.data.toList ≠ dst.toByteArray.data.toList) :
    runFsCpPair CpState.init (ConsoleFsEvent.okCfg (StreamConfig.pair src dst) info) =
      ConsoleFsStep.sendFrozen 0 (DirCap.statReq src) (CpState.waitStatSend src dst) := by
  have hsLen : src.toByteArray.data.toList.length = src.toByteArray.size := Array.length_toList
  have hdLen : dst.toByteArray.data.toList.length = dst.toByteArray.size := Array.length_toList
  have hsNil : src.toByteArray.data.toList ≠ [] := fun h => by
    have : src.toByteArray.data.toList.length = 0 := by rw [h]; rfl
    omega
  have hdNil : dst.toByteArray.data.toList ≠ [] := fun h => by
    have : dst.toByteArray.data.toList.length = 0 := by rw [h]; rfl
    omega
  have hval : validCpPaths src.toByteArray.data.toList dst.toByteArray.data.toList = true :=
    (validCpPaths_iff _ _).mpr ⟨hsNil, hdNil, by omega, by omega, hSrcVal, hDstVal, hDiff⟩
  simp [runFsCpPair, hval]

/-- **Directory source fail-closed guarantee on the executed `runFsCpPair`:** when `stat src`
returns `FsResp.okStat kindDir sz mtime`, `runFsCpPair` refuses to read `src` or touch `dst`,
logs `tag=709 v0=errIsDir v1=0`, and on the next step exits `errIsDir` (`21`). -/
theorem runFsCpPair_dir_src_fails_closed (src dst : String) (sz mtime info : UInt64)
    (evNext : ConsoleFsEvent) :
    runFsCpPair (CpState.waitStatResp src dst)
      (ConsoleFsEvent.okReply (FsResp.okStat kindDir sz mtime) info) =
      ConsoleFsStep.log 709 errIsDir 0 (CpState.done errIsDir) ∧
    runFsCpPair (CpState.done errIsDir) evNext =
      ConsoleFsStep.exit errIsDir := by
  have hk : u64Eq kindDir kindDir = true := (u64Eq_iff kindDir kindDir).mpr rfl
  exact ⟨by simp [runFsCpPair, hk], rfl⟩

/-- **Non-regular source fail-closed guarantee on the executed `runFsCpPair`:** when `stat src`
returns any `kind` other than `kindFile` (`1`) or `kindDir` (`2`) (such as `kind = 0` for a
FIFO, socket, or device node, even with `sz = 0`), `runFsCpPair` refuses to read `src` or touch
`dst`, logs `tag=709 v0=errInval v1=0`, and exits `errInval` (`22`) on the next step. -/
theorem runFsCpPair_non_regular_src_fails_closed (src dst : String)
    (kind sz mtime info : UInt64) (evNext : ConsoleFsEvent)
    (hNotDir : kind ≠ kindDir) (hNotFile : kind ≠ kindFile) :
    runFsCpPair (CpState.waitStatResp src dst)
      (ConsoleFsEvent.okReply (FsResp.okStat kind sz mtime) info) =
      ConsoleFsStep.log 709 errInval 0 (CpState.done errInval) ∧
    runFsCpPair (CpState.done errInval) evNext =
      ConsoleFsStep.exit errInval := by
  have hnd : u64Eq kind kindDir = false := u64Eq_false_of_ne hNotDir
  have hnf : u64Eq kind kindFile = false := u64Eq_false_of_ne hNotFile
  exact ⟨by simp [runFsCpPair, hnd, hnf], rfl⟩

/-- **Empty-file atomic write guarantee:** when `stat src` returns `FsResp.okStat kindFile 0 mtime`,
`runFsCpPair` immediately issues `DirCap.writeAtomicReq dst ByteArray.empty` without reading. -/
theorem runFsCpPair_empty_file_atomic (src dst : String) (mtime info : UInt64) :
    runFsCpPair (CpState.waitStatResp src dst)
      (ConsoleFsEvent.okReply (FsResp.okStat kindFile 0 mtime) info) =
      ConsoleFsStep.sendFrozen 0 (DirCap.writeAtomicReq dst ByteArray.empty)
        (CpState.waitEmptySend src dst) := by
  have hk : u64Eq kindFile kindDir = false := u64Eq_false_of_ne (by decide)
  have hf : u64Eq kindFile kindFile = true := (u64Eq_iff kindFile kindFile).mpr rfl
  have hz : u64Eq 0 0 = true := (u64Eq_iff 0 0).mpr rfl
  simp [runFsCpPair, hk, hf, hz]

/-- **Chunk-0 create/truncate vs. chunk `> 0` positional `pwrite` guarantee on the executed
`runFsCpPair`:** for any non-empty read chunk (`0 < data.size ∧ data.size < 2 ^ 64`):
- at `chunks = 0`, `runFsCpPair` writes with `openCreateTrunc` (`3`), and
- at any `chunks ≠ 0`, `runFsCpPair` writes with `flags = 0` (`pwrite` at `off`). -/
theorem runFsCpPair_first_chunk_trunc_rest_pwrite (src dst : String)
    (off chunks totalSz mtime info : UInt64) (data : ByteArray)
    (hNonEmpty : 0 < data.size) (hFit : data.size < 2 ^ 64) :
    runFsCpPair (CpState.waitReadResp src dst off 0)
      (ConsoleFsEvent.okReply (FsResp.okBytes totalSz mtime data) info) =
      ConsoleFsStep.sendFrozen 0 (FsReq.write dst off openCreateTrunc data)
        (CpState.waitWriteSend src dst off 0 totalSz) ∧
    (chunks ≠ 0 →
      runFsCpPair (CpState.waitReadResp src dst off chunks)
        (ConsoleFsEvent.okReply (FsResp.okBytes totalSz mtime data) info) =
        ConsoleFsStep.sendFrozen 0 (FsReq.write dst off 0 data)
          (CpState.waitWriteSend src dst off chunks totalSz)) := by
  have hgot : u64Eq (byteArrayLenU64 data) 0 = false :=
    byteArrayLenU64_ne_zero data hNonEmpty hFit
  constructor
  · have hz : u64Eq 0 0 = true := (u64Eq_iff 0 0).mpr rfl
    simp [runFsCpPair, hgot, hz, DirCap.writeChunkReq]
  · intro hne
    have hc : u64Eq chunks 0 = false := u64Eq_false_of_ne hne
    simp [runFsCpPair, hgot, hc, DirCap.writeChunkReq]

/-- **Zero-byte chunk write fail-closed guarantee on the executed `runFsCpPair`:** because
`waitWriteResp` is only reached after sending a non-empty chunk, receiving `FsResp.okWrite 0`
fails closed with `log 709 errInval 0 (CpState.done errInval)` -> `exit errInval` (`22`) rather
than falsely reporting copy completion. -/
theorem runFsCpPair_zero_write_fails_closed (src dst : String)
    (off chunks totalSz info : UInt64) (evNext : ConsoleFsEvent) :
    runFsCpPair (CpState.waitWriteResp src dst off chunks totalSz)
      (ConsoleFsEvent.okReply (FsResp.okWrite 0) info) =
      ConsoleFsStep.log 709 errInval 0 (CpState.done errInval) ∧
    runFsCpPair (CpState.done errInval) evNext =
      ConsoleFsStep.exit errInval := by
  have hz : u64Eq 0 0 = true := (u64Eq_iff 0 0).mpr rfl
  exact ⟨by simp [runFsCpPair, hz], rfl⟩

/-- **63-bit offset/size guard fail-closed guarantee on the executed `runFsCpPair`:** if any of
`off`, `n`, `off.toNat + n.toNat`, or `totalSz` is `≥ 2 ^ 63`, `runFsCpPair` fails closed in
`waitWriteResp` with `log 709 errInval 0 (CpState.done errInval)` -> `exit errInval` (`22`)
before evaluating `u64Lt` or advancing the copy loop. -/
theorem runFsCpPair_u63_overflow_fails_closed (src dst : String)
    (off chunks totalSz n info : UInt64) (evNext : ConsoleFsEvent)
    (hOver : 2 ^ 63 ≤ off.toNat ∨ 2 ^ 63 ≤ n.toNat ∨
             2 ^ 63 ≤ off.toNat + n.toNat ∨ 2 ^ 63 ≤ totalSz.toNat) :
    runFsCpPair (CpState.waitWriteResp src dst off chunks totalSz)
      (ConsoleFsEvent.okReply (FsResp.okWrite n) info) =
      ConsoleFsStep.log 709 errInval 0 (CpState.done errInval) ∧
    runFsCpPair (CpState.done errInval) evNext =
      ConsoleFsStep.exit errInval := by
  refine ⟨?_, rfl⟩
  dsimp only [runFsCpPair]
  cases hn0 : u64Eq n 0 with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hOver with hoff | hn | hsum | htot
    · rw [u64AddChecked63_eq_none_of_ge off n (by omega)]
    · rw [u64AddChecked63_eq_none_of_ge off n (by omega)]
    · rw [u64AddChecked63_eq_none_of_ge off n hsum]
    · cases hadd : u64AddChecked63 off n with
      | none => rfl
      | some off' => simp [u64Fits63_false_of_ge htot]

/-- **Filesystem error fail-closed propagation on the executed `runFsCpPair`:** any
`FsResp.err e` returned at `stat`, empty-file write, chunk `read`, or chunk `write`
immediately logs `tag=709 v0=e v1=0` and exits `e` on the next step. -/
theorem runFsCpPair_fs_err_fails_closed (src dst : String)
    (off chunks totalSz e info : UInt64) (evNext : ConsoleFsEvent) :
    runFsCpPair (CpState.waitStatResp src dst) (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (CpState.done e) ∧
    runFsCpPair (CpState.waitEmptyResp src dst) (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (CpState.done e) ∧
    runFsCpPair (CpState.waitReadResp src dst off chunks) (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (CpState.done e) ∧
    runFsCpPair (CpState.waitWriteResp src dst off chunks totalSz) (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (CpState.done e) ∧
    runFsCpPair (CpState.done e) evNext =
      ConsoleFsStep.exit e :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end IxOS.Util.Cp
