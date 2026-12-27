import IxOS.Util.Common

/-!
# `IxOS.Util.Cmp` — Pure-Ix Capability-Scoped Lockstep Streaming File Comparison (`ix-cmp`)

Capability-scoped, read-only lockstep streaming byte-by-byte file comparison utility
(`capFsActorPair`, `ch0 = DirCap.reqChan` (`FsReq`), `ch1 = DirCap.respChan` (`FsResp`)) that
compares two regular files `pathA` and `pathB` inside an attenuated `DirCap` in bounded
`maxChunkBytes` (4,093-byte) `PF_R` chunks and prints the comparison verdict to stdout via
`ConsoleFsStep.consoleWrite` (`tag 11`). Works unchanged under default RO, `--ro`, `--rw`, and
`--mock` capability mounts.

## Design & Machine-Checked Guarantees
- **Startup fail-closed validation (`validCmpPaths`, `maxCmpPathBytes = 249`):** Rejects
  non-`okCfg` events, non-`StreamConfig.pair` configs, empty `pathA`/`pathB`, paths strictly
  longer than `249` bytes (matching `linux_fs_sip.c`'s `< 250` limit via exact wrap-free
  `bytesLenGt`), and any path failing `IxOS.Util.validRelPathBytes maxCmpPathBytes` (rejecting
  `.`, `..`, leading/trailing `/`, `//`, `\`, NUL/`\r`/`\n`/control bytes, and non-ASCII
  `≥ 128`) immediately with `ConsoleFsStep.exit errInval` (`22`) before issuing any FS RPC.
  Self-comparison (`pathA = pathB`) is permitted and reports `"identical (<bytes>B)\n"` with
  exit `0`.
- **Directory, special-file & `< 2^63` size protection (`waitStatAResp`, `waitStatBResp`):**
  Queries `DirCap.statReq pathA` then `DirCap.statReq pathB`; refuses directories (`kindDir`)
  with `log 709 errIsDir 0` -> `exit 21` (`EISDIR`), refuses any non-regular node
  (`kind ≠ kindFile`, e.g., FIFO/socket/device with `kind = 0`) with `log 709 errInval 0` ->
  `exit 22` (`EINVAL`), and refuses `sz ≥ 2^63` (`!u64Fits63 sz`) with `log 709 errInval 0` ->
  `exit 22`. Any `FsResp.err e` logs `tag=709 v0=e v1=0` and exits `e`.
- **Lockstep streaming comparison in O(1) `PF_R` arenas (`cmpChunkPair`):**
  - Reads `DirCap.readReq pathA off maxChunkBytes`, then `DirCap.readReq pathB off maxChunkBytes`,
    retaining `chunkA : List UInt8` only transiently while awaiting `chunkB` and dropping both
    immediately after comparison so `tender.c` reclaims `PF_R` arenas in O(1) space.
  - Tracks 1-indexed `(bytePos, lineNo)` across arbitrary chunk boundaries (`cmpChunkPair_eq_iff`,
    `cmpChunkPair_append`):
    - On `CmpRes.diff dByte dLine` (byte mismatch or EOF/length mismatch): emits
      `"differ: byte <dByte>, line <dLine>\n"`, logs `tag=727 v0=dByte v1=dLine`, exits `1`.
    - On `CmpRes.eq nextBytePos nextLineNo`:
      - When `chunkA = []` (both reached EOF identically): emits `"identical (<off>B)\n"`,
        logs `tag=727 v0=off v1=0`, exits `0`.
      - Otherwise computes `gotA := listLenU64 chunkA`, advances via pre-addition
        `IxOS.Util.u64AddChecked63 off gotA` (failing closed with `log 709 errInval 0` ->
        `exit 22` on `gotA = 0`, 63-bit overflow, or `totalSz ≥ 2^63`), and loops while
        `u64Lt off' totalSzA || u64Lt off' totalSzB` using the fresh `totalSize` returned in
        `FsResp.okBytes` (so TOCTOU file growth past initial `stat` is detected instead of
        falsely reporting `"identical"`!).
- **Bounded `consoleWrite` (`≤ 4,093B`):** All stdout output is sliced lazily via
  `IxOS.Util.splitBytesSlice maxChunkBytes` and `IxOS.Util.strOfBytes`, with machine-checked
  theorem `runFsCmpPair_consoleWrite_bounded` proving `text.toByteArray.size ≤ maxChunkBytes.toNat`
  unconditionally across all states and events.
- **Zero-`NatLib`, `Init`-only pure Lean 4:** Uses branchless `IxOS.Fs.{u8Eq, u64Eq, u64Lt,
  isNewlineByte}`, tail-recursive `IxOS.Util.{listApp, listLenU64, u64ToDecBytes, strOfBytes,
  splitBytesSlice}`, zero `sorry`/`axiom`/`native_decide`/`bv_decide`/`partial`/`unsafe`.
-/

set_option autoImplicit false

namespace IxOS.Util.Cmp

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Path Limits, Comparison Result, State Machine & Pure `IxCC`-Safe Helpers -/

/-- Maximum permitted byte length of `pathA` or `pathB` relative path (`maxSafeFsPathBytes = 249`). -/
def maxCmpPathBytes : UInt64 := maxSafeFsPathBytes

/-- Result of lockstep byte-by-byte comparison of two chunks starting at 1-indexed
`(bytePos, lineNo)`. -/
inductive CmpRes where
  | eq   (nextBytePos nextLineNo : UInt64)
  | diff (bytePos lineNo : UInt64)

/-- State machine for `runFsCmpPair` (`init` MUST remain nullary constructor 0 / tag 0 so
`ctor0Word 0 = 1` matches `tender.c` `ixos_actor_entry`). -/
inductive CmpState where
  | init
  | waitStatASend (pathA pathB : String)
  | waitStatAResp (pathA pathB : String)
  | waitStatBSend (pathA pathB : String) (szA : UInt64)
  | waitStatBResp (pathA pathB : String) (szA : UInt64)
  | waitReadASend (pathA pathB : String) (szA szB off bytePos lineNo : UInt64)
  | waitReadAResp (pathA pathB : String) (szA szB off bytePos lineNo : UInt64)
  | waitReadBSend (pathA pathB : String) (szA szB off bytePos lineNo : UInt64)
                  (chunkA : List UInt8)
  | waitReadBResp (pathA pathB : String) (szA szB off bytePos lineNo : UInt64)
                  (chunkA : List UInt8)
  | afterWrite    (pending : List UInt8) (logV0 logV1 exitCode : UInt64)
  | done          (code : UInt64)

/-- Tail-recursive, structurally recursive exact length bound check (zero `NatLib`, never wraps):
returns `true` iff `bs` has strictly more than `cap.toNat` bytes. -/
def bytesLenGt (cap : UInt64) : List UInt8 → Bool
  | [] => false
  | _ :: rest =>
    if u64Eq cap 0 then true
    else bytesLenGt (cap - 1) rest

/-- Validate `(pathABs, pathBBs)` for `ix-cmp`: both paths must be non-empty, neither may
exceed `maxCmpPathBytes` (`249`), and both must satisfy `validRelPathBytes maxCmpPathBytes`
(printable ASCII, no `.`/`..`, no leading/trailing `/` or `//`, no `\`, no control or non-ASCII
bytes). Equal paths (`pathA = pathB`) are permitted. -/
def validCmpPaths (pathABs pathBBs : List UInt8) : Bool :=
  match pathABs, pathBBs with
  | [], _ => false
  | _, [] => false
  | _ :: _, _ :: _ =>
    !bytesLenGt maxCmpPathBytes pathABs &&
    !bytesLenGt maxCmpPathBytes pathBBs &&
    validRelPathBytes maxCmpPathBytes pathABs &&
    validRelPathBytes maxCmpPathBytes pathBBs

/-- Tail-recursive, structurally recursive lockstep byte-list comparator (zero `NatLib`).
Advances 1-indexed `bytePos` by `1` on each matching byte and `lineNo` by `1` on each matching
ASCII newline (`10`). Returns `CmpRes.eq nextBytePos nextLineNo` iff `as = bs`, or
`CmpRes.diff bytePos lineNo` at the exact first differing byte or length-mismatch boundary. -/
def cmpChunkPair (bytePos lineNo : UInt64) : List UInt8 → List UInt8 → CmpRes
  | [], [] => CmpRes.eq bytePos lineNo
  | a :: as', b :: bs' =>
    if u8Eq a b then
      let lineNo' := if isNewlineByte a then lineNo + 1 else lineNo
      cmpChunkPair (bytePos + 1) lineNo' as' bs'
    else
      CmpRes.diff bytePos lineNo
  | [], _ :: _ => CmpRes.diff bytePos lineNo
  | _ :: _, [] => CmpRes.diff bytePos lineNo

/-- Format mismatch output `"differ: byte <bytePos>, line <lineNo>\n"` as pure `List UInt8`
(tail-recursive, zero `NatLib`). -/
def formatDiffer (bytePos lineNo : UInt64) : List UInt8 :=
  listApp [100, 105, 102, 102, 101, 114, 58, 32, 98, 121, 116, 101, 32]
    (listApp (u64ToDecBytes bytePos)
      (listApp [44, 32, 108, 105, 110, 101, 32]
        (listApp (u64ToDecBytes lineNo) [10])))

/-- Format identical-file summary `"identical (<totalBytes>B)\n"` as pure `List UInt8`
(tail-recursive, zero `NatLib`). -/
def formatIdentical (totalBytes : UInt64) : List UInt8 :=
  listApp [105, 100, 101, 110, 116, 105, 99, 97, 108, 32, 40]
    (listApp (u64ToDecBytes totalBytes) [66, 41, 10])

private def emitSlice (bytes : List UInt8) (logV0 logV1 exitCode : UInt64) :
    ConsoleFsStep CmpState :=
  let (head, tail) := splitBytesSlice maxChunkBytes bytes
  ConsoleFsStep.consoleWrite (strOfBytes head)
    (CmpState.afterWrite tail logV0 logV1 exitCode)

/-! ## 2. Pure-Ix `ix-cmp` Actor Driver (`runFsCmpPair`) -/

/-- Pure-Ix **`ix-cmp` Capability-Scoped Lockstep File Comparison** actor driver
(`capFsActorPair`):
- `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`, delivered as
  `ConsoleFsEvent.okReply` tag 4 by `tender.c`).
- Starts on `ConsoleFsEvent.okCfg (StreamConfig.pair pathA pathB) _`; rejects non-`okCfg`,
  non-`.pair`, empty paths, or paths `> maxCmpPathBytes` (`255`) immediately with
  `ConsoleFsStep.exit errInval` (`22`) and zero FS RPCs. Allows `pathA = pathB`.
- Stats `pathA` then `pathB`: rejects directories (`kindDir`) with `log 709 errIsDir 0` ->
  `exit 21`, non-regular nodes (`kind ≠ kindFile`) with `log 709 errInval 0` -> `exit 22`,
  and sizes `≥ 2^63` (`!u64Fits63 sz`) with `log 709 errInval 0` -> `exit 22`.
- Streams `pathA` and `pathB` in lockstep `maxChunkBytes` (4,093-byte) chunks at offset `off`
  (initially `0`), tracking 1-indexed `(bytePos, lineNo)` (initially `(1, 1)`):
  - On first difference or length mismatch (`CmpRes.diff dByte dLine`), emits
    `"differ: byte <dByte>, line <dLine>\n"` via lazy `splitBytesSlice maxChunkBytes` +
    `strOfBytes`, logs `tag=727 v0=dByte v1=dLine`, and exits `1`.
  - On matching EOF (`chunkA = []`) or reaching `off' ≥ szA ∧ off' ≥ szB`, emits
    `"identical (<bytes>B)\n"`, logs `tag=727 v0=bytes v1=0`, and exits `0`.
  - Fails closed with `log 709 errInval 0` -> `exit 22` if `gotA = 0` on a non-empty chunk or
    any of `off`, `gotA`, `off + gotA`, `szA`, `szB` has bit 63 set (`≥ 2^63`).
- On any `FsResp.err e`, logs `tag=709 v0=e v1=0` and exits `e`. Exits `32` (`EPIPE`) on FS
  IPC channel errors and `91` on unexpected events, unexpected `FsResp` variants, or
  `consoleWrite` failures. -/
def runFsCmpPair (st : CmpState) (ev : ConsoleFsEvent) : ConsoleFsStep CmpState :=
  match st with
  | CmpState.init =>
    match ev with
    | ConsoleFsEvent.okCfg (StreamConfig.pair pathA pathB) _ =>
      let pathABs := pathA.toByteArray.data.toList
      let pathBBs := pathB.toByteArray.data.toList
      if validCmpPaths pathABs pathBBs then
        ConsoleFsStep.sendFrozen 0 (DirCap.statReq pathA) (CmpState.waitStatASend pathA pathB)
      else
        ConsoleFsStep.exit errInval
    | _ => ConsoleFsStep.exit errInval
  | CmpState.waitStatASend pathA pathB =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (CmpState.waitStatAResp pathA pathB)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CmpState.waitStatAResp pathA pathB =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okStat kind szA _ =>
        if u64Eq kind kindDir then
          ConsoleFsStep.log 709 errIsDir 0 (CmpState.done errIsDir)
        else if !u64Eq kind kindFile then
          ConsoleFsStep.log 709 errInval 0 (CmpState.done errInval)
        else if !u64Fits63 szA then
          ConsoleFsStep.log 709 errInval 0 (CmpState.done errInval)
        else
          ConsoleFsStep.sendFrozen 0 (DirCap.statReq pathB) (CmpState.waitStatBSend pathA pathB szA)
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (CmpState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CmpState.waitStatBSend pathA pathB szA =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (CmpState.waitStatBResp pathA pathB szA)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CmpState.waitStatBResp pathA pathB szA =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okStat kind szB _ =>
        if u64Eq kind kindDir then
          ConsoleFsStep.log 709 errIsDir 0 (CmpState.done errIsDir)
        else if !u64Eq kind kindFile then
          ConsoleFsStep.log 709 errInval 0 (CmpState.done errInval)
        else if !u64Fits63 szB then
          ConsoleFsStep.log 709 errInval 0 (CmpState.done errInval)
        else
          ConsoleFsStep.sendFrozen 0 (DirCap.readReq pathA 0 maxChunkBytes)
            (CmpState.waitReadASend pathA pathB szA szB 0 1 1)
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (CmpState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CmpState.waitReadASend pathA pathB szA szB off bytePos lineNo =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (CmpState.waitReadAResp pathA pathB szA szB off bytePos lineNo)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CmpState.waitReadAResp pathA pathB _szA szB off bytePos lineNo =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okBytes totalSzA _ dataA =>
        if !u64Fits63 totalSzA then
          ConsoleFsStep.log 709 errInval 0 (CmpState.done errInval)
        else
          let chunkA := dataA.data.toList
          ConsoleFsStep.sendFrozen 0 (DirCap.readReq pathB off maxChunkBytes)
            (CmpState.waitReadBSend pathA pathB totalSzA szB off bytePos lineNo chunkA)
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (CmpState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CmpState.waitReadBSend pathA pathB szA szB off bytePos lineNo chunkA =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (CmpState.waitReadBResp pathA pathB szA szB off bytePos lineNo chunkA)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CmpState.waitReadBResp pathA pathB szA _szB off bytePos lineNo chunkA =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okBytes totalSzB _ dataB =>
        let chunkB := dataB.data.toList
        match cmpChunkPair bytePos lineNo chunkA chunkB with
        | CmpRes.diff dByte dLine =>
          emitSlice (formatDiffer dByte dLine) dByte dLine 1
        | CmpRes.eq nextBytePos nextLineNo =>
          match chunkA with
          | [] =>
            emitSlice (formatIdentical off) off 0 0
          | _ :: _ =>
            let gotA := listLenU64 chunkA
            if u64Eq gotA 0 then
              ConsoleFsStep.log 709 errInval 0 (CmpState.done errInval)
            else
              match u64AddChecked63 off gotA with
              | none =>
                ConsoleFsStep.log 709 errInval 0 (CmpState.done errInval)
              | some off' =>
                if !(u64Fits63 szA && u64Fits63 totalSzB) then
                  ConsoleFsStep.log 709 errInval 0 (CmpState.done errInval)
                else if u64Lt off' szA || u64Lt off' totalSzB then
                  ConsoleFsStep.sendFrozen 0 (DirCap.readReq pathA off' maxChunkBytes)
                    (CmpState.waitReadASend pathA pathB szA totalSzB off' nextBytePos nextLineNo)
                else
                  emitSlice (formatIdentical off') off' 0 0
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (CmpState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | CmpState.afterWrite pending logV0 logV1 exitCode =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      match pending with
      | [] =>
        ConsoleFsStep.log 727 logV0 logV1 (CmpState.done exitCode)
      | _ :: _ =>
        emitSlice pending logV0 logV1 exitCode
    | _ => ConsoleFsStep.exit 91
  | CmpState.done code =>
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

/-- Exact specification of `validCmpPaths`: accepts `(pathABs, pathBBs)` iff both are non-empty,
neither exceeds `maxCmpPathBytes` (`249`), and both satisfy `validRelPathBytes maxCmpPathBytes`. -/
theorem validCmpPaths_iff (pathABs pathBBs : List UInt8) :
    validCmpPaths pathABs pathBBs = true ↔
      pathABs ≠ [] ∧ pathBBs ≠ [] ∧
      pathABs.length ≤ maxCmpPathBytes.toNat ∧ pathBBs.length ≤ maxCmpPathBytes.toNat ∧
      validRelPathBytes maxCmpPathBytes pathABs = true ∧
      validRelPathBytes maxCmpPathBytes pathBBs = true := by
  cases pathABs with
  | nil =>
    simp [validCmpPaths]
  | cons a as =>
    cases pathBBs with
    | nil =>
      simp [validCmpPaths]
    | cons b bs =>
      unfold validCmpPaths
      simp only [Bool.and_eq_true, Bool.not_eq_true', ne_eq, reduceCtorEq, not_false_eq_true,
        true_and]
      have h1 : bytesLenGt maxCmpPathBytes (a :: as) = false ↔
          (a :: as).length ≤ maxCmpPathBytes.toNat := by
        cases h : bytesLenGt maxCmpPathBytes (a :: as) with
        | false =>
          have hnot : ¬ (maxCmpPathBytes.toNat < (a :: as).length) := by
            intro hlt
            have ht := (bytesLenGt_iff maxCmpPathBytes (a :: as)).mpr hlt
            rw [h] at ht
            cases ht
          exact ⟨fun _ => Nat.le_of_not_lt hnot, fun _ => rfl⟩
        | true =>
          have hlt := (bytesLenGt_iff maxCmpPathBytes (a :: as)).mp h
          exact ⟨(fun hf => nomatch hf), fun hle => absurd hle (Nat.not_le_of_gt hlt)⟩
      have h2 : bytesLenGt maxCmpPathBytes (b :: bs) = false ↔
          (b :: bs).length ≤ maxCmpPathBytes.toNat := by
        cases h : bytesLenGt maxCmpPathBytes (b :: bs) with
        | false =>
          have hnot : ¬ (maxCmpPathBytes.toNat < (b :: bs).length) := by
            intro hlt
            have ht := (bytesLenGt_iff maxCmpPathBytes (b :: bs)).mpr hlt
            rw [h] at ht
            cases ht
          exact ⟨fun _ => Nat.le_of_not_lt hnot, fun _ => rfl⟩
        | true =>
          have hlt := (bytesLenGt_iff maxCmpPathBytes (b :: bs)).mp h
          exact ⟨(fun hf => nomatch hf), fun hle => absurd hle (Nat.not_le_of_gt hlt)⟩
      rw [h1, h2]
      simp only [and_assoc]

/-- Exact byte specification of `formatDiffer` (tail-recursive RHS for `AutoHints` safety). -/
theorem formatDiffer_eq (bytePos lineNo : UInt64) :
    [100, 105, 102, 102, 101, 114, 58, 32, 98, 121, 116, 101, 32] ++
    u64ToDecBytes bytePos ++
    [44, 32, 108, 105, 110, 101, 32] ++
    u64ToDecBytes lineNo ++ [10] =
      formatDiffer bytePos lineNo := by
  simp [formatDiffer, listApp_eq, List.append_assoc]

/-- Exact byte specification of `formatIdentical` (tail-recursive RHS for `AutoHints` safety). -/
theorem formatIdentical_eq (totalBytes : UInt64) :
    [105, 100, 101, 110, 116, 105, 99, 97, 108, 32, 40] ++
    u64ToDecBytes totalBytes ++ [66, 41, 10] =
      formatIdentical totalBytes := by
  simp [formatIdentical, listApp_eq]

/-- **Sound & complete byte-equality characterization of `cmpChunkPair`:**
`cmpChunkPair b0 l0 as bs` returns `CmpRes.eq bp ln` for some `(bp, ln)` if and only if
`as = bs`. -/
theorem cmpChunkPair_eq_iff (b0 l0 : UInt64) (as bs : List UInt8) :
    (∃ bp ln, cmpChunkPair b0 l0 as bs = CmpRes.eq bp ln) ↔ as = bs := by
  induction as generalizing b0 l0 bs with
  | nil =>
    cases bs with
    | nil => exact ⟨fun _ => rfl, fun _ => ⟨b0, l0, rfl⟩⟩
    | cons b bs' => simp [cmpChunkPair]
  | cons a as' ih =>
    cases bs with
    | nil => simp [cmpChunkPair]
    | cons b bs' =>
      simp only [cmpChunkPair, u8Eq_eq_decide]
      by_cases hab : a = b
      · subst hab
        simp only [decide_true, ↓reduceIte]
        rw [ih]
        simp
      · simp [hab]

/-- **Lockstep chunk-boundary invariance of `cmpChunkPair`:**
whenever `as1.length = bs1.length`, stepping `cmpChunkPair` across `(as1, bs1)` and then
continuing on `(as2, bs2)` (short-circuiting on `CmpRes.diff`) produces the exact same `CmpRes`
(including exact 1-indexed `(bytePos, lineNo)`) as comparing `(as1 ++ as2)` against
`(bs1 ++ bs2)` in one pass. -/
theorem cmpChunkPair_append (b0 l0 : UInt64) (as1 as2 bs1 bs2 : List UInt8)
    (hLen : as1.length = bs1.length) :
    (match cmpChunkPair b0 l0 as1 bs1 with
     | CmpRes.eq bp ln => cmpChunkPair bp ln as2 bs2
     | CmpRes.diff bp ln => CmpRes.diff bp ln) =
      cmpChunkPair b0 l0 (as1 ++ as2) (bs1 ++ bs2) := by
  induction as1 generalizing b0 l0 bs1 with
  | nil =>
    cases bs1 with
    | nil => rfl
    | cons _ _ => simp at hLen
  | cons a as1' ih =>
    cases bs1 with
    | nil => simp at hLen
    | cons b bs1' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
      simp only [List.cons_append, cmpChunkPair]
      by_cases hab : u8Eq a b = true
      · simp only [hab, ↓reduceIte]
        exact ih (b0 + 1) (if isNewlineByte a then l0 + 1 else l0) bs1' hLen
      · simp only [hab, Bool.false_eq_true, ↓reduceIte]

private theorem emitSlice_consoleWrite_bounded (bytes : List UInt8)
    (logV0 logV1 exitCode : UInt64) (text : String) (next : CmpState)
    (h : emitSlice bytes logV0 logV1 exitCode = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold emitSlice at h
  injection h with htext _
  subst htext
  rw [← strOfBytes_size]
  exact splitBytesSlice_fst_length_le maxChunkBytes bytes

/-- **Bounded `consoleWrite` invariant on the executed `runFsCmpPair`:** every
`ConsoleFsStep.consoleWrite text next` emitted by `runFsCmpPair` (across all states and events,
including arbitrarily long `pending`) satisfies `text.toByteArray.size ≤ maxChunkBytes.toNat`
(`4,093` bytes), preventing both `IxCC` class-58 slab OOM and `tender.c`'s 8,192B buffer
truncation. -/
theorem runFsCmpPair_consoleWrite_bounded (st : CmpState) (ev : ConsoleFsEvent)
    (text : String) (next : CmpState)
    (h : runFsCmpPair st ev = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg info =>
      cases cfg with
      | pair pathA pathB =>
        dsimp only [runFsCmpPair] at h
        split at h <;> cases h
      | _ => simp [runFsCmpPair] at h
    | _ => simp [runFsCmpPair] at h
  | waitStatASend pathA pathB =>
    cases ev <;> simp [runFsCmpPair] at h
  | waitStatAResp pathA pathB =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okStat kind szA mtime =>
        dsimp only [runFsCmpPair] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h <;> cases h
      | err e => simp [runFsCmpPair] at h
      | _ => simp [runFsCmpPair] at h
    | _ => simp [runFsCmpPair] at h
  | waitStatBSend pathA pathB szA =>
    cases ev <;> simp [runFsCmpPair] at h
  | waitStatBResp pathA pathB szA =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okStat kind szB mtime =>
        dsimp only [runFsCmpPair] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h <;> cases h
      | err e => simp [runFsCmpPair] at h
      | _ => simp [runFsCmpPair] at h
    | _ => simp [runFsCmpPair] at h
  | waitReadASend pathA pathB szA szB off bytePos lineNo =>
    cases ev <;> simp [runFsCmpPair] at h
  | waitReadAResp pathA pathB szA szB off bytePos lineNo =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okBytes totalSzA mtime dataA =>
        dsimp only [runFsCmpPair] at h
        split at h <;> cases h
      | _ => simp [runFsCmpPair] at h
    | _ => simp [runFsCmpPair] at h
  | waitReadBSend pathA pathB szA szB off bytePos lineNo chunkA =>
    cases ev <;> simp [runFsCmpPair] at h
  | waitReadBResp pathA pathB szA szB off bytePos lineNo chunkA =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okBytes totalSzB mtime dataB =>
        dsimp only [runFsCmpPair] at h
        cases hcmp : cmpChunkPair bytePos lineNo chunkA dataB.data.toList with
        | diff dByte dLine =>
          rw [hcmp] at h
          exact emitSlice_consoleWrite_bounded _ dByte dLine 1 text next h
        | eq nextBytePos nextLineNo =>
          rw [hcmp] at h
          cases chunkA with
          | nil =>
            exact emitSlice_consoleWrite_bounded _ off 0 0 text next h
          | cons b rest =>
            dsimp only at h
            split at h
            · cases h
            · cases hadd : u64AddChecked63 off (listLenU64 (b :: rest)) with
              | none => rw [hadd] at h; cases h
              | some off' =>
                rw [hadd] at h
                dsimp only at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · exact emitSlice_consoleWrite_bounded _ off' 0 0 text next h
      | err e => simp [runFsCmpPair] at h
      | _ => simp [runFsCmpPair] at h
    | _ => simp [runFsCmpPair] at h
  | afterWrite pending logV0 logV1 exitCode =>
    cases ev with
    | okWord w =>
      dsimp only [runFsCmpPair] at h
      cases pending with
      | nil => cases h
      | cons b rest =>
        exact emitSlice_consoleWrite_bounded (b :: rest) logV0 logV1 exitCode text next h
    | _ => simp [runFsCmpPair] at h
  | done code =>
    simp [runFsCmpPair] at h

/-- **Fail-closed startup validation on the executed `runFsCmpPair`:** `runFsCmpPair` immediately
exits `errInval` (`22`) without issuing any FS RPC on any invalid startup event:
- non-`okCfg` events (`init`, `okWord`, `okObj`, `err`, `okReply`),
- non-`StreamConfig.pair` configs (`StreamConfig.file`, `StreamConfig.pattern`),
- empty `pathA` or `pathB` (`size = 0`),
- oversized `pathA` or `pathB` (`size > maxCmpPathBytes.toNat = 249`), or
- unsafe `pathA` or `pathB` (`validRelPathBytes maxCmpPathBytes _ = false`). -/
theorem runFsCmpPair_rejects_bad_cfg (ev : ConsoleFsEvent)
    (hBad : match ev with
      | ConsoleFsEvent.okCfg (StreamConfig.pair pathA pathB) _ =>
        pathA.toByteArray.size = 0 ∨
        pathB.toByteArray.size = 0 ∨
        maxCmpPathBytes.toNat < pathA.toByteArray.size ∨
        maxCmpPathBytes.toNat < pathB.toByteArray.size ∨
        validRelPathBytes maxCmpPathBytes pathA.toByteArray.data.toList = false ∨
        validRelPathBytes maxCmpPathBytes pathB.toByteArray.data.toList = false
      | _ => True) :
    runFsCmpPair CmpState.init ev = ConsoleFsStep.exit errInval := by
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
    | pair pathA pathB =>
      dsimp only [runFsCmpPair]
      have hfalse : validCmpPaths pathA.toByteArray.data.toList pathB.toByteArray.data.toList = false := by
        cases hv : validCmpPaths pathA.toByteArray.data.toList pathB.toByteArray.data.toList with
        | false => rfl
        | true =>
          have ⟨haNe, hbNe, haLe, hbLe, haVal, hbVal⟩ := (validCmpPaths_iff _ _).mp hv
          have haLen : pathA.toByteArray.data.toList.length = pathA.toByteArray.size := Array.length_toList
          have hbLen : pathB.toByteArray.data.toList.length = pathB.toByteArray.size := Array.length_toList
          rcases hBad with h0 | h0 | hgt | hgt | hinv | hinv
          · exact absurd (List.eq_nil_of_length_eq_zero (by rw [haLen, h0])) haNe
          · exact absurd (List.eq_nil_of_length_eq_zero (by rw [hbLen, h0])) hbNe
          · omega
          · omega
          · rw [haVal] at hinv; cases hinv
          · rw [hbVal] at hinv; cases hinv
      simp [hfalse]

/-- **Valid startup transition (including self-compare `pathA = pathB`):** when `pathA` and
`pathB` are non-empty, `≤ 249` bytes, and pass `validRelPathBytes maxCmpPathBytes`,
`runFsCmpPair` issues `DirCap.statReq pathA` on channel `0`. -/
theorem runFsCmpPair_valid_cfg_stats (pathA pathB : String) (info : UInt64)
    (hANe : 0 < pathA.toByteArray.size)
    (hBNe : 0 < pathB.toByteArray.size)
    (hALe : pathA.toByteArray.size ≤ maxCmpPathBytes.toNat)
    (hBLe : pathB.toByteArray.size ≤ maxCmpPathBytes.toNat)
    (hAVal : validRelPathBytes maxCmpPathBytes pathA.toByteArray.data.toList = true)
    (hBVal : validRelPathBytes maxCmpPathBytes pathB.toByteArray.data.toList = true) :
    runFsCmpPair CmpState.init (ConsoleFsEvent.okCfg (StreamConfig.pair pathA pathB) info) =
      ConsoleFsStep.sendFrozen 0 (DirCap.statReq pathA) (CmpState.waitStatASend pathA pathB) := by
  have haLen : pathA.toByteArray.data.toList.length = pathA.toByteArray.size := Array.length_toList
  have hbLen : pathB.toByteArray.data.toList.length = pathB.toByteArray.size := Array.length_toList
  have haNil : pathA.toByteArray.data.toList ≠ [] := fun h => by
    have : pathA.toByteArray.data.toList.length = 0 := by rw [h]; rfl
    omega
  have hbNil : pathB.toByteArray.data.toList ≠ [] := fun h => by
    have : pathB.toByteArray.data.toList.length = 0 := by rw [h]; rfl
    omega
  have hval : validCmpPaths pathA.toByteArray.data.toList pathB.toByteArray.data.toList = true :=
    (validCmpPaths_iff _ _).mpr ⟨haNil, hbNil, by omega, by omega, hAVal, hBVal⟩
  simp [runFsCmpPair, hval]

/-- **Directory & non-regular node fail-closed guarantee on the executed `runFsCmpPair`:**
for both `pathA` (`waitStatAResp`) and `pathB` (`waitStatBResp`):
- `kindDir` immediately emits `log 709 errIsDir 0 (done errIsDir)` -> `exit errIsDir` (`21`);
- any `kind` other than `kindDir` or `kindFile` (e.g., `kind = 0` for FIFO/socket/device)
  immediately emits `log 709 errInval 0 (done errInval)` -> `exit errInval` (`22`). -/
theorem runFsCmpPair_non_regular_fails_closed (pathA pathB : String)
    (szA kind sz mtime info : UInt64) (evNext : ConsoleFsEvent) :
    (runFsCmpPair (CmpState.waitStatAResp pathA pathB)
       (ConsoleFsEvent.okReply (FsResp.okStat kindDir sz mtime) info) =
       ConsoleFsStep.log 709 errIsDir 0 (CmpState.done errIsDir) ∧
     runFsCmpPair (CmpState.waitStatBResp pathA pathB szA)
       (ConsoleFsEvent.okReply (FsResp.okStat kindDir sz mtime) info) =
       ConsoleFsStep.log 709 errIsDir 0 (CmpState.done errIsDir) ∧
     runFsCmpPair (CmpState.done errIsDir) evNext =
       ConsoleFsStep.exit errIsDir) ∧
    (kind ≠ kindDir → kind ≠ kindFile →
     runFsCmpPair (CmpState.waitStatAResp pathA pathB)
       (ConsoleFsEvent.okReply (FsResp.okStat kind sz mtime) info) =
       ConsoleFsStep.log 709 errInval 0 (CmpState.done errInval) ∧
     runFsCmpPair (CmpState.waitStatBResp pathA pathB szA)
       (ConsoleFsEvent.okReply (FsResp.okStat kind sz mtime) info) =
       ConsoleFsStep.log 709 errInval 0 (CmpState.done errInval) ∧
     runFsCmpPair (CmpState.done errInval) evNext =
       ConsoleFsStep.exit errInval) := by
  have hd : u64Eq kindDir kindDir = true := (u64Eq_iff kindDir kindDir).mpr rfl
  refine ⟨⟨by simp [runFsCmpPair, hd], by simp [runFsCmpPair, hd], rfl⟩, ?_⟩
  intro hNotDir hNotFile
  have hnd : u64Eq kind kindDir = false := u64Eq_false_of_ne hNotDir
  have hnf : u64Eq kind kindFile = false := u64Eq_false_of_ne hNotFile
  exact ⟨by simp [runFsCmpPair, hnd, hnf], by simp [runFsCmpPair, hnd, hnf], rfl⟩

/-- **63-bit size & offset guard fail-closed guarantee on the executed `runFsCmpPair`:**
1. On `stat` of either `pathA` or `pathB`, any regular file reporting `sz ≥ 2^63` fails closed
   with `log 709 errInval 0 (done errInval)` -> `exit errInval` (`22`).
2. In `waitReadAResp`, any `totalSzA ≥ 2^63` fails closed with `log 709 errInval 0 (done errInval)`.
3. In `waitReadBResp`, when two non-empty chunks compare equal (`CmpRes.eq`), if `listLenU64 chunkA = 0`
   or any of `off`, `listLenU64 chunkA`, `off + listLenU64 chunkA`, `szA`, or `totalSzB` is `≥ 2^63`,
   `runFsCmpPair` fails closed with `log 709 errInval 0 (done errInval)` -> `exit errInval` (`22`)
   before evaluating `u64Lt`. -/
theorem runFsCmpPair_u63_overflow_fails_closed (pathA pathB : String)
    (szA szB off bytePos lineNo totalSz mtime info bp ln : UInt64)
    (chunkA : List UInt8) (dataA dataB : ByteArray) (evNext : ConsoleFsEvent) :
    ((2 ^ 63 ≤ szA.toNat →
        runFsCmpPair (CmpState.waitStatAResp pathA pathB)
          (ConsoleFsEvent.okReply (FsResp.okStat kindFile szA mtime) info) =
          ConsoleFsStep.log 709 errInval 0 (CmpState.done errInval)) ∧
     (2 ^ 63 ≤ szB.toNat →
        runFsCmpPair (CmpState.waitStatBResp pathA pathB szA)
          (ConsoleFsEvent.okReply (FsResp.okStat kindFile szB mtime) info) =
          ConsoleFsStep.log 709 errInval 0 (CmpState.done errInval)) ∧
     (2 ^ 63 ≤ totalSz.toNat →
        runFsCmpPair (CmpState.waitReadAResp pathA pathB szA szB off bytePos lineNo)
          (ConsoleFsEvent.okReply (FsResp.okBytes totalSz mtime dataA) info) =
          ConsoleFsStep.log 709 errInval 0 (CmpState.done errInval)) ∧
     (chunkA ≠ [] →
      cmpChunkPair bytePos lineNo chunkA dataB.data.toList = CmpRes.eq bp ln →
      (listLenU64 chunkA = 0 ∨
       2 ^ 63 ≤ off.toNat ∨
       2 ^ 63 ≤ (listLenU64 chunkA).toNat ∨
       2 ^ 63 ≤ off.toNat + (listLenU64 chunkA).toNat ∨
       2 ^ 63 ≤ szA.toNat ∨
       2 ^ 63 ≤ totalSz.toNat) →
        runFsCmpPair (CmpState.waitReadBResp pathA pathB szA szB off bytePos lineNo chunkA)
          (ConsoleFsEvent.okReply (FsResp.okBytes totalSz mtime dataB) info) =
          ConsoleFsStep.log 709 errInval 0 (CmpState.done errInval)) ∧
     runFsCmpPair (CmpState.done errInval) evNext =
       ConsoleFsStep.exit errInval) := by
  have hnd : u64Eq kindFile kindDir = false := u64Eq_false_of_ne (by decide)
  have hf : u64Eq kindFile kindFile = true := (u64Eq_iff kindFile kindFile).mpr rfl
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro hge
    simp [runFsCmpPair, hnd, hf, u64Fits63_false_of_ge hge]
  · intro hge
    simp [runFsCmpPair, hnd, hf, u64Fits63_false_of_ge hge]
  · intro hge
    simp [runFsCmpPair, u64Fits63_false_of_ge hge]
  · intro hne hcmp hOver
    cases chunkA with
    | nil => exact absurd rfl hne
    | cons b rest =>
      dsimp only [runFsCmpPair]
      rw [hcmp]
      dsimp only
      cases hg0 : u64Eq (listLenU64 (b :: rest)) 0 with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hOver with h0 | hoff | hgot | hsum | hA | hB
        · exact absurd ((u64Eq_iff _ 0).mpr h0) (by rw [hg0]; decide)
        · rw [u64AddChecked63_eq_none_of_ge off (listLenU64 (b :: rest)) (by omega)]
        · rw [u64AddChecked63_eq_none_of_ge off (listLenU64 (b :: rest)) (by omega)]
        · rw [u64AddChecked63_eq_none_of_ge off (listLenU64 (b :: rest)) hsum]
        · cases hadd : u64AddChecked63 off (listLenU64 (b :: rest)) with
          | none => rfl
          | some off' => simp [u64Fits63_false_of_ge hA]
        · cases hadd : u64AddChecked63 off (listLenU64 (b :: rest)) with
          | none => rfl
          | some off' => simp [u64Fits63_false_of_ge hB]

/-- **Filesystem error fail-closed propagation on the executed `runFsCmpPair`:** any
`FsResp.err e` returned at `stat` or `read` of either `pathA` or `pathB` immediately logs
`tag=709 v0=e v1=0` and exits `e` on the next step. -/
theorem runFsCmpPair_fs_err_fails_closed (pathA pathB : String)
    (szA szB off bytePos lineNo e info : UInt64) (chunkA : List UInt8)
    (evNext : ConsoleFsEvent) :
    runFsCmpPair (CmpState.waitStatAResp pathA pathB) (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (CmpState.done e) ∧
    runFsCmpPair (CmpState.waitStatBResp pathA pathB szA) (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (CmpState.done e) ∧
    runFsCmpPair (CmpState.waitReadAResp pathA pathB szA szB off bytePos lineNo)
      (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (CmpState.done e) ∧
    runFsCmpPair (CmpState.waitReadBResp pathA pathB szA szB off bytePos lineNo chunkA)
      (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (CmpState.done e) ∧
    runFsCmpPair (CmpState.done e) evNext =
      ConsoleFsStep.exit e :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end IxOS.Util.Cmp
