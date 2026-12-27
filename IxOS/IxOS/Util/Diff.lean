import IxOS.Util.Common

/-!
# `IxOS.Util.Diff` — Pure-Ix Capability-Scoped Bounded Line Diff (`ix-diff`)

Capability-scoped, zero-ambient-authority line diff utility (`capFsActorPair`,
`ch0 = DirCap.reqChan` (`FsReq`), `ch1 = DirCap.respChan` (`FsResp`)) that reads two regular
files `pathA` and `pathB` inside an attenuated `DirCap` (works with default RO, `--ro`, `--rw`,
and `--mock`), splits them into lines under strict memory bounds, computes a bounded
lookahead-sync line diff (`maxLookahead = 32`), and emits the result lazily via
`ConsoleFsStep.consoleWrite` (`tag 11`).

## Design & Machine-Checked Guarantees
- **Bounded caps (`maxDiffBytes = 65536`, `maxDiffLines = 512`, `maxDiffPathBytes = 249`,
  `maxLookahead = 32`):**
  - Startup fail-closed validation (`validDiffPaths`): rejects non-`okCfg` events,
    non-`StreamConfig.pair` configs, empty `pathA`/`pathB`, either path strictly longer
    than `249` bytes (matching `linux_fs_sip.c`'s `< 250` limit via exact wrap-free
    `listLenGt`), and any path failing `IxOS.Util.validRelPathBytes maxDiffPathBytes`
    (rejecting `.`, `..`, leading/trailing `/`, `//`, `\`, NUL/`\r`/`\n`/control bytes, and
    non-ASCII `≥ 128`) immediately with `exit errInval` (`22`) and 0 FS RPCs.
  - Regular-file & byte-size validation on both `pathA` and `pathB`: rejects directories
    (`kindDir`) with `log 709 errIsDir 0` -> `exit 21`, non-regular nodes (`kind ≠ kindFile`)
    with `log 709 errInval 0` -> `exit 22`, and oversized files (`sz ≥ 2^63` or
    `sz > maxDiffBytes`) with `log 709 errNoMem 0` -> `exit 12`.
  - Multi-chunk `maxChunkBytes` (4,093B) reading enforces cumulative bytes `≤ maxDiffBytes`
    and `totalSz ≤ maxDiffBytes` on every read response (TOCTOU file-growth defense),
    failing closed with `log 709 errNoMem 0` -> `exit 12`.
  - Line-count validation via wrap-free `listLenGt maxDiffLines`: rejects either file with
    `> 512` lines with `log 709 errNoMem 0` -> `exit 12`.
- **Pure bounded lookahead-sync diff engine (`diffLines`):**
  - Tail-recursive, O(1)-stack, terminating on `as.length + bs.length`, zero `NatLib`.
  - Equal head lines advance both sides emitting nothing; mismatches scan up to
    `maxLookahead = 32` lines ahead in both streams to resync cleanly on insertions and
    deletions without cascading diffs, falling back to `del` + `add` when neither resyncs.
  - Machine-checked soundness & completeness: `diffLines_eq_nil_iff : diffLines as bs = [] ↔ as = bs`
    and `diffLines_refl : diffLines xs xs = []`.
- **Lazy `≤ 4,093B` `consoleWrite` output & exact exit codes / log tags:**
  - 0 diffs (`ops = []`): prints `"identical (<nLines> lines)\n"` via `splitBytesSlice maxChunkBytes`
    + `strOfBytes`, logs `tag=728 v0=0 v1=nLines`, exits `0`.
  - Non-empty diffs (`ops ≠ []`): formats each `del ln line` as `"-<ln>:<line>\n"` and each
    `add ln line` as `"+<ln>:<line>\n"` lazily per op via `splitBytesSlice maxChunkBytes` +
    `strOfBytes`, logs `tag=728 v0=delCount v1=addCount`, exits `1`.
  - Machine-checked `runFsDiffPair_consoleWrite_bounded`: every `consoleWrite text _`
    satisfies `text.toByteArray.size ≤ maxChunkBytes.toNat` (`4,093` bytes).
- **Zero-`NatLib`, `Init`-only pure Lean 4:** standard axioms only, zero `sorry`/`axiom`/
  `native_decide`/`bv_decide`/`partial`/`unsafe`.
-/

set_option autoImplicit false

namespace IxOS.Util.Diff

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Bounded Caps, Types & Pure `IxCC`-Safe Helpers -/

/-- Maximum permitted file size per input file (`65,536` bytes = 64 KiB). -/
def maxDiffBytes : UInt64 := 65536

/-- Maximum permitted line count per input file (`512` lines). -/
def maxDiffLines : UInt64 := 512

/-- Maximum permitted relative path length (`maxSafeFsPathBytes = 249`). -/
def maxDiffPathBytes : UInt64 := maxSafeFsPathBytes

/-- Maximum lookahead window (`32` lines) used to resync after a mismatch. -/
def maxLookahead : UInt64 := 32

/-- Single line-level diff operation with 1-indexed line number. -/
inductive DiffOp where
  | del (lineNo : UInt64) (line : List UInt8)
  | add (lineNo : UInt64) (line : List UInt8)

/-- State machine for `runFsDiffPair` (`init` MUST remain nullary constructor 0 / tag 0). -/
inductive DiffState where
  | init
  | waitStatSendA (pathA pathB : String)
  | waitStatRespA (pathA pathB : String)
  | waitReadSendA (pathA pathB : String) (off : UInt64) (accRevA : List UInt8)
  | waitReadRespA (pathA pathB : String) (off : UInt64) (accRevA : List UInt8)
  | waitStatSendB (pathB : String) (bytesA : List UInt8)
  | waitStatRespB (pathB : String) (bytesA : List UInt8)
  | waitReadSendB (pathB : String) (bytesA : List UInt8) (off : UInt64) (accRevB : List UInt8)
  | waitReadRespB (pathB : String) (bytesA : List UInt8) (off : UInt64) (accRevB : List UInt8)
  | afterWrite    (pending : List UInt8) (remOps : List DiffOp)
                  (logV0 logV1 exitCode : UInt64)
  | done          (code : UInt64)

/-- Tail-recursive, structurally recursive exact length bound check (zero `NatLib`, never wraps):
returns `true` iff `xs` has strictly more than `cap.toNat` elements. -/
def listLenGt {α : Type} (cap : UInt64) : List α → Bool
  | [] => false
  | _ :: rest =>
    if u64Eq cap 0 then true
    else listLenGt (cap - 1) rest

/-- Validate `(bsA, bsB)` for `ix-diff`: both paths must be non-empty, neither may exceed
`maxDiffPathBytes` (`249`) bytes, and both must satisfy `validRelPathBytes maxDiffPathBytes`
(printable ASCII, no `.`/`..`, no leading/trailing `/` or `//`, no `\`, no control or non-ASCII
bytes). -/
def validDiffPaths (bsA bsB : List UInt8) : Bool :=
  match bsA, bsB with
  | [], _ => false
  | _, [] => false
  | _ :: _, _ :: _ =>
    !listLenGt maxDiffPathBytes bsA &&
    !listLenGt maxDiffPathBytes bsB &&
    validRelPathBytes maxDiffPathBytes bsA &&
    validRelPathBytes maxDiffPathBytes bsB

/-- Tail-recursive check returning `true` iff `bs` ends with an ASCII newline (`10`). -/
def endsWithNewline : List UInt8 → Bool
  | [] => false
  | [b] => isNewlineByte b
  | _ :: rest => endsWithNewline rest

/-- Marker emitted when two files have identical lines but differ in trailing newline presence
(`"\\ No newline at end of file"`). -/
def noTrailNewlineMarker : List UInt8 :=
  [92, 32, 78, 111, 32, 110, 101, 119, 108, 105, 110, 101, 32,
   97, 116, 32, 101, 110, 100, 32, 111, 102, 32, 102, 105, 108, 101]

private def splitDiffLinesRev (curRev : List UInt8) (linesRev : List (List UInt8)) :
    List UInt8 → List (List UInt8)
  | [] =>
    match curRev with
    | [] => linesRev
    | _ :: _ => revAcc [] curRev :: linesRev
  | b :: rest =>
    if isNewlineByte b then
      splitDiffLinesRev [] (revAcc [] curRev :: linesRev) rest
    else
      splitDiffLinesRev (b :: curRev) linesRev rest

/-- Tail-recursive line splitter over raw file bytes (`\n` terminates lines; empty input yields
`[]`, and a final line without trailing `\n` is preserved). Zero `NatLib`. -/
def splitDiffLines (bs : List UInt8) : List (List UInt8) :=
  revAcc [] (splitDiffLinesRev [] [] bs)

/-! ## 2. Bounded Lookahead-Sync Line Diff Engine (`diffLines`) -/

private def findMatchIdxGo (rem idx : UInt64) (target : List UInt8) :
    List (List UInt8) → Option UInt64
  | [] => none
  | x :: xs =>
    if u64Eq rem 0 then none
    else if bytesEq target x then some idx
    else findMatchIdxGo (rem - 1) (idx + 1) target xs

/-- Search the first `window` lines of `xs` for an exact byte match against `target`, returning
its 1-indexed offset (`1..window`) or `none`. Tail-recursive, structurally recursive on `xs`,
zero `NatLib`. -/
def findMatchIdx (window : UInt64) (target : List UInt8) (xs : List (List UInt8)) :
    Option UInt64 :=
  findMatchIdxGo window 1 target xs

private def diffLinesRev (lineA lineB : UInt64) (accRev : List DiffOp)
    (as bs : List (List UInt8)) : List DiffOp :=
  match as, bs with
  | [], [] => accRev
  | a :: as', [] =>
    diffLinesRev (lineA + 1) lineB (DiffOp.del lineA a :: accRev) as' []
  | [], b :: bs' =>
    diffLinesRev lineA (lineB + 1) (DiffOp.add lineB b :: accRev) [] bs'
  | a :: as', b :: bs' =>
    if bytesEq a b then
      diffLinesRev (lineA + 1) (lineB + 1) accRev as' bs'
    else
      match findMatchIdx maxLookahead a bs', findMatchIdx maxLookahead b as' with
      | some _, none =>
        diffLinesRev lineA (lineB + 1) (DiffOp.add lineB b :: accRev) (a :: as') bs'
      | some idxA, some idxB =>
        if !u64Lt idxB idxA then
          diffLinesRev lineA (lineB + 1) (DiffOp.add lineB b :: accRev) (a :: as') bs'
        else
          diffLinesRev (lineA + 1) lineB (DiffOp.del lineA a :: accRev) as' (b :: bs')
      | none, some _ =>
        diffLinesRev (lineA + 1) lineB (DiffOp.del lineA a :: accRev) as' (b :: bs')
      | none, none =>
        diffLinesRev (lineA + 1) (lineB + 1)
          (DiffOp.add lineB b :: DiffOp.del lineA a :: accRev) as' bs'
termination_by as.length + bs.length

/-- Pure bounded lookahead-sync line diff (`maxLookahead = 32`):
- Equal heads advance both streams with no diff op.
- Mismatches scan up to `32` lines ahead in `bs'` and `as'` to resync cleanly on insertions
  and deletions; when neither matches within window, emits `del` then `add` and advances both.
- Tail-recursive, O(1)-stack, terminating on `as.length + bs.length`, zero `NatLib`. -/
def diffLines (as bs : List (List UInt8)) : List DiffOp :=
  revAcc [] (diffLinesRev 1 1 [] as bs)

/-! ## 3. Output Formatters & Lazy `≤ maxChunkBytes` Emitter -/

/-- Format `"identical (<nLines> lines)\n"` as pure `List UInt8` (zero `NatLib`). -/
def formatIdentical (nLines : UInt64) : List UInt8 :=
  listApp [105, 100, 101, 110, 116, 105, 99, 97, 108, 32, 40]
    (listApp (u64ToDecBytes nLines) [32, 108, 105, 110, 101, 115, 41, 10])

/-- Format one `DiffOp` as `"-<ln>:<line>\n"` or `"+<ln>:<line>\n"` (zero `NatLib`). -/
def formatDiffOp : DiffOp → List UInt8
  | DiffOp.del ln line =>
    45 :: listApp (u64ToDecBytes ln) (58 :: listApp line [10])
  | DiffOp.add ln line =>
    43 :: listApp (u64ToDecBytes ln) (58 :: listApp line [10])

private def emitSlice (bytes : List UInt8) (remOps : List DiffOp)
    (logV0 logV1 exitCode : UInt64) : ConsoleFsStep DiffState :=
  let (head, tail) := splitBytesSlice maxChunkBytes bytes
  ConsoleFsStep.consoleWrite (strOfBytes head)
    (DiffState.afterWrite tail remOps logV0 logV1 exitCode)

private def emitOp (op : DiffOp) (more : List DiffOp)
    (delCount addCount exitCode : UInt64) : ConsoleFsStep DiffState :=
  match op with
  | DiffOp.del ln line =>
    emitSlice (formatDiffOp (DiffOp.del ln line)) more (delCount + 1) addCount exitCode
  | DiffOp.add ln line =>
    emitSlice (formatDiffOp (DiffOp.add ln line)) more delCount (addCount + 1) exitCode

private def finishDiff (bytesA bytesB : List UInt8) : ConsoleFsStep DiffState :=
  let linesA := splitDiffLines bytesA
  if listLenGt maxDiffLines linesA then
    ConsoleFsStep.log 709 errNoMem 0 (DiffState.done errNoMem)
  else
    let linesB := splitDiffLines bytesB
    if listLenGt maxDiffLines linesB then
      ConsoleFsStep.log 709 errNoMem 0 (DiffState.done errNoMem)
    else
      match diffLines linesA linesB with
      | [] =>
        let nLines := listLenU64 linesA
        if bytesEq bytesA bytesB then
          emitSlice (formatIdentical nLines) [] 0 nLines 0
        else if endsWithNewline bytesA then
          emitOp (DiffOp.add nLines noTrailNewlineMarker) [] 0 0 1
        else
          emitOp (DiffOp.del nLines noTrailNewlineMarker) [] 0 0 1
      | op :: more =>
        emitOp op more 0 0 1

/-! ## 4. Pure-Ix `ix-diff` Actor Driver (`runFsDiffPair`) -/

/-- Pure-Ix **`ix-diff` Capability-Scoped Bounded Line Diff** actor driver (`capFsActorPair`):
- `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`, delivered as
  `ConsoleFsEvent.okReply` tag 4 by `tender.c`).
- Starts on `ConsoleFsEvent.okCfg (StreamConfig.pair pathA pathB) _`; rejects empty paths,
  paths `> maxDiffPathBytes` (`255`), non-`.pair` configs, and non-`okCfg` events immediately
  with `ConsoleFsStep.exit errInval` (`22`) and 0 FS RPCs.
- Stats and reads `pathA`, then `pathB`, enforcing:
  - `kindDir` -> `log 709 errIsDir 0` -> `exit 21`,
  - `kind ≠ kindFile` -> `log 709 errInval 0` -> `exit 22`,
  - `sz ≥ 2^63` or `sz > maxDiffBytes` (or cumulative read bytes / `totalSz > maxDiffBytes`)
    -> `log 709 errNoMem 0` -> `exit 12`,
  - `FsResp.err e` -> `log 709 e 0` -> `exit e`.
- Splits both files via `splitDiffLines`, rejecting `> maxDiffLines` (`512`) lines on either
  file with `log 709 errNoMem 0` -> `exit 12`.
- Emits `"identical (<nLines> lines)\n"` -> `log 728 0 nLines` -> `exit 0` when equal, or
  `"-<ln>:<line>\n"` / `"+<ln>:<line>\n"` lazily sliced `≤ 4,093B` -> `log 728 delCount addCount`
  -> `exit 1` when different.
- Exits `32` (`EPIPE`) on FS IPC channel errors and `91` on unexpected events, unexpected
  `FsResp` variants, or `consoleWrite` failures. -/
def runFsDiffPair (st : DiffState) (ev : ConsoleFsEvent) : ConsoleFsStep DiffState :=
  match st with
  | DiffState.init =>
    match ev with
    | ConsoleFsEvent.okCfg (StreamConfig.pair pathA pathB) _ =>
      let bsA := pathA.toByteArray.data.toList
      let bsB := pathB.toByteArray.data.toList
      if validDiffPaths bsA bsB then
        ConsoleFsStep.sendFrozen 0 (DirCap.statReq pathA) (DiffState.waitStatSendA pathA pathB)
      else
        ConsoleFsStep.exit errInval
    | _ => ConsoleFsStep.exit errInval
  | DiffState.waitStatSendA pathA pathB =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (DiffState.waitStatRespA pathA pathB)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | DiffState.waitStatRespA pathA pathB =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okStat kind sz _ =>
        if u64Eq kind kindDir then
          ConsoleFsStep.log 709 errIsDir 0 (DiffState.done errIsDir)
        else if !u64Eq kind kindFile then
          ConsoleFsStep.log 709 errInval 0 (DiffState.done errInval)
        else if !u64Fits63 sz || u64Lt maxDiffBytes sz then
          ConsoleFsStep.log 709 errNoMem 0 (DiffState.done errNoMem)
        else if u64Eq sz 0 then
          ConsoleFsStep.sendFrozen 0 (DirCap.statReq pathB) (DiffState.waitStatSendB pathB [])
        else
          ConsoleFsStep.sendFrozen 0 (DirCap.readReq pathA 0 maxChunkBytes)
            (DiffState.waitReadSendA pathA pathB 0 [])
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (DiffState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | DiffState.waitReadSendA pathA pathB off accRevA =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (DiffState.waitReadRespA pathA pathB off accRevA)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | DiffState.waitReadRespA pathA pathB off accRevA =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okBytes totalSz _ data =>
        if !u64Fits63 off || u64Lt maxDiffBytes off then
          ConsoleFsStep.log 709 errNoMem 0 (DiffState.done errNoMem)
        else if !u64Fits63 totalSz || u64Lt maxDiffBytes totalSz then
          ConsoleFsStep.log 709 errNoMem 0 (DiffState.done errNoMem)
        else
          let chunk := data.data.toList
          match chunk with
          | [] =>
            ConsoleFsStep.sendFrozen 0 (DirCap.statReq pathB)
              (DiffState.waitStatSendB pathB (revAcc [] accRevA))
          | _ :: _ =>
            let rem := maxDiffBytes - off
            if listLenGt rem chunk then
              ConsoleFsStep.log 709 errNoMem 0 (DiffState.done errNoMem)
            else
              let got := listLenU64 chunk
              let off' := off + got
              let accRevA' := revAcc accRevA chunk
              if u64Lt off' totalSz then
                ConsoleFsStep.sendFrozen 0 (DirCap.readReq pathA off' maxChunkBytes)
                  (DiffState.waitReadSendA pathA pathB off' accRevA')
              else
                ConsoleFsStep.sendFrozen 0 (DirCap.statReq pathB)
                  (DiffState.waitStatSendB pathB (revAcc [] accRevA'))
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (DiffState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | DiffState.waitStatSendB pathB bytesA =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (DiffState.waitStatRespB pathB bytesA)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | DiffState.waitStatRespB pathB bytesA =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okStat kind sz _ =>
        if u64Eq kind kindDir then
          ConsoleFsStep.log 709 errIsDir 0 (DiffState.done errIsDir)
        else if !u64Eq kind kindFile then
          ConsoleFsStep.log 709 errInval 0 (DiffState.done errInval)
        else if !u64Fits63 sz || u64Lt maxDiffBytes sz then
          ConsoleFsStep.log 709 errNoMem 0 (DiffState.done errNoMem)
        else if u64Eq sz 0 then
          finishDiff bytesA []
        else
          ConsoleFsStep.sendFrozen 0 (DirCap.readReq pathB 0 maxChunkBytes)
            (DiffState.waitReadSendB pathB bytesA 0 [])
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (DiffState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | DiffState.waitReadSendB pathB bytesA off accRevB =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (DiffState.waitReadRespB pathB bytesA off accRevB)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | DiffState.waitReadRespB pathB bytesA off accRevB =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okBytes totalSz _ data =>
        if !u64Fits63 off || u64Lt maxDiffBytes off then
          ConsoleFsStep.log 709 errNoMem 0 (DiffState.done errNoMem)
        else if !u64Fits63 totalSz || u64Lt maxDiffBytes totalSz then
          ConsoleFsStep.log 709 errNoMem 0 (DiffState.done errNoMem)
        else
          let chunk := data.data.toList
          match chunk with
          | [] =>
            finishDiff bytesA (revAcc [] accRevB)
          | _ :: _ =>
            let rem := maxDiffBytes - off
            if listLenGt rem chunk then
              ConsoleFsStep.log 709 errNoMem 0 (DiffState.done errNoMem)
            else
              let got := listLenU64 chunk
              let off' := off + got
              let accRevB' := revAcc accRevB chunk
              if u64Lt off' totalSz then
                ConsoleFsStep.sendFrozen 0 (DirCap.readReq pathB off' maxChunkBytes)
                  (DiffState.waitReadSendB pathB bytesA off' accRevB')
              else
                finishDiff bytesA (revAcc [] accRevB')
      | FsResp.err e =>
        ConsoleFsStep.log 709 e 0 (DiffState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | DiffState.afterWrite pending remOps logV0 logV1 exitCode =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      match pending with
      | _ :: _ =>
        emitSlice pending remOps logV0 logV1 exitCode
      | [] =>
        match remOps with
        | [] =>
          ConsoleFsStep.log 728 logV0 logV1 (DiffState.done exitCode)
        | op :: more =>
          emitOp op more logV0 logV1 exitCode
    | _ => ConsoleFsStep.exit 91
  | DiffState.done code =>
    ConsoleFsStep.exit code

/-! ## 5. Machine-Checked Formal Soundness, Bounds & Fail-Closed Proofs -/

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

private theorem oversizeGuard_true {x : UInt64} (h : maxDiffBytes.toNat < x.toNat) :
    (!u64Fits63 x || u64Lt maxDiffBytes x) = true := by
  by_cases h63 : x.toNat < 2 ^ 63
  · have hlt : u64Lt maxDiffBytes x = true := by
      rw [u64Lt_eq_decide (by decide) h63]
      exact decide_eq_true h
    simp [hlt]
  · have hge : 2 ^ 63 ≤ x.toNat := by omega
    simp [u64Fits63_false_of_ge hge]

private theorem strOfBytes_size (bs : List UInt8) :
    bs.length = (strOfBytes bs).toByteArray.size := by
  have h := congrArg List.length (strOfBytes_toByteArray bs)
  rw [Array.length_toList, sanitizeAscii_length] at h
  exact h.symm

/-- Exact specification of `listLenGt`: returns `true` iff `xs` has strictly more than
`cap.toNat` elements (exact for all `UInt64` and all lists, never wraps). -/
theorem listLenGt_iff {α : Type} (cap : UInt64) (xs : List α) :
    listLenGt cap xs = true ↔ cap.toNat < xs.length := by
  induction xs generalizing cap with
  | nil =>
    simp [listLenGt]
  | cons _ rest ih =>
    unfold listLenGt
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

/-- Exact specification of `validDiffPaths`: accepts `(bsA, bsB)` iff both are non-empty,
neither exceeds `maxDiffPathBytes` (`249`) bytes, and both satisfy
`validRelPathBytes maxDiffPathBytes`. -/
theorem validDiffPaths_iff (bsA bsB : List UInt8) :
    validDiffPaths bsA bsB = true ↔
      bsA ≠ [] ∧ bsB ≠ [] ∧
      bsA.length ≤ maxDiffPathBytes.toNat ∧ bsB.length ≤ maxDiffPathBytes.toNat ∧
      validRelPathBytes maxDiffPathBytes bsA = true ∧
      validRelPathBytes maxDiffPathBytes bsB = true := by
  cases bsA with
  | nil =>
    simp [validDiffPaths]
  | cons a as =>
    cases bsB with
    | nil =>
      simp [validDiffPaths]
    | cons b bs =>
      unfold validDiffPaths
      simp only [Bool.and_eq_true, Bool.not_eq_true', ne_eq, reduceCtorEq, not_false_eq_true,
        true_and]
      have h1 : listLenGt maxDiffPathBytes (a :: as) = false ↔
          (a :: as).length ≤ maxDiffPathBytes.toNat := by
        cases h : listLenGt maxDiffPathBytes (a :: as) with
        | false =>
          have hnot : ¬ (maxDiffPathBytes.toNat < (a :: as).length) := by
            intro hlt
            have ht := (listLenGt_iff maxDiffPathBytes (a :: as)).mpr hlt
            rw [h] at ht
            cases ht
          exact ⟨fun _ => Nat.le_of_not_lt hnot, fun _ => rfl⟩
        | true =>
          have hlt := (listLenGt_iff maxDiffPathBytes (a :: as)).mp h
          exact ⟨(fun hf => nomatch hf), fun hle => absurd hle (Nat.not_le_of_gt hlt)⟩
      have h2 : listLenGt maxDiffPathBytes (b :: bs) = false ↔
          (b :: bs).length ≤ maxDiffPathBytes.toNat := by
        cases h : listLenGt maxDiffPathBytes (b :: bs) with
        | false =>
          have hnot : ¬ (maxDiffPathBytes.toNat < (b :: bs).length) := by
            intro hlt
            have ht := (listLenGt_iff maxDiffPathBytes (b :: bs)).mpr hlt
            rw [h] at ht
            cases ht
          exact ⟨fun _ => Nat.le_of_not_lt hnot, fun _ => rfl⟩
        | true =>
          have hlt := (listLenGt_iff maxDiffPathBytes (b :: bs)).mp h
          exact ⟨(fun hf => nomatch hf), fun hle => absurd hle (Nat.not_le_of_gt hlt)⟩
      rw [h1, h2]
      simp only [and_assoc]

/-- Empty byte input splits into 0 lines. -/
theorem splitDiffLines_nil : splitDiffLines [] = [] := rfl

private theorem diffLinesRev_length_ge (n : Nat) (lineA lineB : UInt64)
    (accRev : List DiffOp) (as bs : List (List UInt8))
    (hLen : as.length + bs.length ≤ n) :
    accRev.length ≤ (diffLinesRev lineA lineB accRev as bs).length := by
  induction n generalizing lineA lineB accRev as bs with
  | zero =>
    cases as with
    | nil =>
      cases bs with
      | nil =>
        unfold diffLinesRev
        exact Nat.le_refl _
      | cons _ _ => simp at hLen
    | cons _ _ => simp at hLen
  | succ k ih =>
    cases as with
    | nil =>
      cases bs with
      | nil =>
        unfold diffLinesRev
        exact Nat.le_refl _
      | cons b bs' =>
        unfold diffLinesRev
        have hrec := ih lineA (lineB + 1) (DiffOp.add lineB b :: accRev) [] bs'
          (by simp at hLen ⊢; omega)
        simp only [List.length_cons] at hrec
        omega
    | cons a as' =>
      cases bs with
      | nil =>
        unfold diffLinesRev
        have hrec := ih (lineA + 1) lineB (DiffOp.del lineA a :: accRev) as' []
          (by simp at hLen ⊢; omega)
        simp only [List.length_cons] at hrec
        omega
      | cons b bs' =>
        unfold diffLinesRev
        cases heq : bytesEq a b with
        | true =>
          simp only [↓reduceIte]
          exact ih (lineA + 1) (lineB + 1) accRev as' bs' (by simp at hLen ⊢; omega)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases ha : findMatchIdx maxLookahead a bs' with
          | none =>
            cases hb : findMatchIdx maxLookahead b as' with
            | none =>
              dsimp only
              have hrec := ih (lineA + 1) (lineB + 1)
                (DiffOp.add lineB b :: DiffOp.del lineA a :: accRev) as' bs'
                (by simp at hLen ⊢; omega)
              simp only [List.length_cons] at hrec
              omega
            | some _ =>
              dsimp only
              have hrec := ih (lineA + 1) lineB (DiffOp.del lineA a :: accRev) as' (b :: bs')
                (by simp at hLen ⊢; omega)
              simp only [List.length_cons] at hrec
              omega
          | some idxA =>
            cases hb : findMatchIdx maxLookahead b as' with
            | none =>
              dsimp only
              have hrec := ih lineA (lineB + 1) (DiffOp.add lineB b :: accRev) (a :: as') bs'
                (by simp at hLen ⊢; omega)
              simp only [List.length_cons] at hrec
              omega
            | some idxB =>
              dsimp only
              cases hcmp : !u64Lt idxB idxA with
              | true =>
                simp only [↓reduceIte]
                have hrec := ih lineA (lineB + 1) (DiffOp.add lineB b :: accRev) (a :: as') bs'
                  (by simp at hLen ⊢; omega)
                simp only [List.length_cons] at hrec
                omega
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hrec := ih (lineA + 1) lineB (DiffOp.del lineA a :: accRev) as' (b :: bs')
                  (by simp at hLen ⊢; omega)
                simp only [List.length_cons] at hrec
                omega

private theorem diffLinesRev_refl (lineA lineB : UInt64) (accRev : List DiffOp)
    (xs : List (List UInt8)) :
    accRev = diffLinesRev lineA lineB accRev xs xs := by
  induction xs generalizing lineA lineB accRev with
  | nil =>
    unfold diffLinesRev
    rfl
  | cons x rest ih =>
    unfold diffLinesRev
    simp only [bytesEq_refl, ↓reduceIte]
    exact ih (lineA + 1) (lineB + 1) accRev

private theorem diffLinesRev_eq_nil_imp (n : Nat) (lineA lineB : UInt64)
    (as bs : List (List UInt8))
    (hLen : as.length + bs.length ≤ n)
    (hNil : diffLinesRev lineA lineB [] as bs = []) :
    as = bs := by
  induction n generalizing lineA lineB as bs with
  | zero =>
    cases as with
    | nil =>
      cases bs with
      | nil => rfl
      | cons _ _ => simp at hLen
    | cons _ _ => simp at hLen
  | succ k ih =>
    cases as with
    | nil =>
      cases bs with
      | nil => rfl
      | cons b bs' =>
        unfold diffLinesRev at hNil
        have hge := diffLinesRev_length_ge (bs'.length) lineA (lineB + 1)
          [DiffOp.add lineB b] [] bs' (by simp)
        rw [hNil] at hge
        simp at hge
    | cons a as' =>
      cases bs with
      | nil =>
        unfold diffLinesRev at hNil
        have hge := diffLinesRev_length_ge (as'.length) (lineA + 1) lineB
          [DiffOp.del lineA a] as' [] (by simp)
        rw [hNil] at hge
        simp at hge
      | cons b bs' =>
        unfold diffLinesRev at hNil
        cases heq : bytesEq a b with
        | true =>
          simp only [heq, ↓reduceIte] at hNil
          have hab : a = b := (bytesEq_iff a b).mp heq
          have htail : as' = bs' :=
            ih (lineA + 1) (lineB + 1) as' bs' (by simp at hLen ⊢; omega) hNil
          rw [hab, htail]
        | false =>
          simp only [heq, Bool.false_eq_true, ↓reduceIte] at hNil
          cases ha : findMatchIdx maxLookahead a bs' with
          | none =>
            rw [ha] at hNil
            cases hb : findMatchIdx maxLookahead b as' with
            | none =>
              rw [hb] at hNil
              dsimp only at hNil
              have hge := diffLinesRev_length_ge (as'.length + bs'.length)
                (lineA + 1) (lineB + 1) [DiffOp.add lineB b, DiffOp.del lineA a] as' bs'
                (Nat.le_refl _)
              rw [hNil] at hge
              simp at hge
            | some _ =>
              rw [hb] at hNil
              dsimp only at hNil
              have hge := diffLinesRev_length_ge (as'.length + (b :: bs').length)
                (lineA + 1) lineB [DiffOp.del lineA a] as' (b :: bs') (Nat.le_refl _)
              rw [hNil] at hge
              simp at hge
          | some idxA =>
            rw [ha] at hNil
            cases hb : findMatchIdx maxLookahead b as' with
            | none =>
              rw [hb] at hNil
              dsimp only at hNil
              have hge := diffLinesRev_length_ge ((a :: as').length + bs'.length)
                lineA (lineB + 1) [DiffOp.add lineB b] (a :: as') bs' (Nat.le_refl _)
              rw [hNil] at hge
              simp at hge
            | some idxB =>
              rw [hb] at hNil
              dsimp only at hNil
              cases hcmp : !u64Lt idxB idxA with
              | true =>
                simp only [hcmp, ↓reduceIte] at hNil
                have hge := diffLinesRev_length_ge ((a :: as').length + bs'.length)
                  lineA (lineB + 1) [DiffOp.add lineB b] (a :: as') bs' (Nat.le_refl _)
                rw [hNil] at hge
                simp at hge
              | false =>
                simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at hNil
                have hge := diffLinesRev_length_ge (as'.length + (b :: bs').length)
                  (lineA + 1) lineB [DiffOp.del lineA a] as' (b :: bs') (Nat.le_refl _)
                rw [hNil] at hge
                simp at hge

/-- **Reflexivity of the executed `diffLines` engine:** diffing any line list against itself
produces zero diff operations (`[]`). -/
theorem diffLines_refl (xs : List (List UInt8)) :
    diffLines xs xs = [] := by
  unfold diffLines
  rw [← diffLinesRev_refl 1 1 [] xs]
  rfl

/-- **Sound & complete equality characterization of the executed `diffLines` engine:**
`diffLines as bs` emits zero diff operations (`[]`) if and only if `as = bs`. -/
theorem diffLines_eq_nil_iff (as bs : List (List UInt8)) :
    diffLines as bs = [] ↔ as = bs := by
  constructor
  · intro h
    unfold diffLines at h
    rw [revAcc_eq, List.append_nil] at h
    have hrev : diffLinesRev 1 1 [] as bs = [] := by
      have hlen := congrArg List.length h
      rw [List.length_reverse] at hlen
      exact List.eq_nil_of_length_eq_zero hlen
    exact diffLinesRev_eq_nil_imp (as.length + bs.length) 1 1 as bs (Nat.le_refl _) hrev
  · intro h
    subst h
    exact diffLines_refl as

/-- Exact byte specification of `formatIdentical` (flipped RHS for `AutoHints` safety). -/
theorem formatIdentical_eq (nLines : UInt64) :
    [105, 100, 101, 110, 116, 105, 99, 97, 108, 32, 40] ++
    u64ToDecBytes nLines ++
    [32, 108, 105, 110, 101, 115, 41, 10] =
      formatIdentical nLines := by
  simp [formatIdentical, listApp_eq]

/-- Exact byte specification of `formatDiffOp` for deletions (`"-<ln>:<line>\n"`). -/
theorem formatDiffOp_del_eq (ln : UInt64) (line : List UInt8) :
    [45] ++ u64ToDecBytes ln ++ [58] ++ line ++ [10] =
      formatDiffOp (DiffOp.del ln line) := by
  simp [formatDiffOp, listApp_eq, List.append_assoc]

/-- Exact byte specification of `formatDiffOp` for additions (`"+<ln>:<line>\n"`). -/
theorem formatDiffOp_add_eq (ln : UInt64) (line : List UInt8) :
    [43] ++ u64ToDecBytes ln ++ [58] ++ line ++ [10] =
      formatDiffOp (DiffOp.add ln line) := by
  simp [formatDiffOp, listApp_eq, List.append_assoc]

private theorem emitSlice_consoleWrite_bounded (bytes : List UInt8) (remOps : List DiffOp)
    (logV0 logV1 exitCode : UInt64) (text : String) (next : DiffState)
    (h : emitSlice bytes remOps logV0 logV1 exitCode = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold emitSlice at h
  injection h with htext _
  subst htext
  rw [← strOfBytes_size]
  exact splitBytesSlice_fst_length_le maxChunkBytes bytes

private theorem emitOp_consoleWrite_bounded (op : DiffOp) (more : List DiffOp)
    (delCount addCount exitCode : UInt64) (text : String) (next : DiffState)
    (h : emitOp op more delCount addCount exitCode = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases op with
  | del ln line =>
    dsimp only [emitOp] at h
    exact emitSlice_consoleWrite_bounded _ more (delCount + 1) addCount exitCode text next h
  | add ln line =>
    dsimp only [emitOp] at h
    exact emitSlice_consoleWrite_bounded _ more delCount (addCount + 1) exitCode text next h

private theorem finishDiff_consoleWrite_bounded (bytesA bytesB : List UInt8)
    (text : String) (next : DiffState)
    (h : finishDiff bytesA bytesB = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold finishDiff at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · exact emitSlice_consoleWrite_bounded _ [] 0 _ 0 text next h
        · split at h
          · exact emitOp_consoleWrite_bounded _ [] 0 0 1 text next h
          · exact emitOp_consoleWrite_bounded _ [] 0 0 1 text next h
      · exact emitOp_consoleWrite_bounded _ _ 0 0 1 text next h

/-- **Trailing-newline / raw-byte fidelity on `runFsDiffPair`:** finishing a diff on two
byte-unequal files (`bytesA ≠ bytesB`, including `"foo\n"` vs `"foo"`) NEVER reports
`"identical"` with `exitCode = 0`. -/
theorem runFsDiffPair_ne_bytes_not_identical (pathB : String) (bytesA : List UInt8)
    (mtime info : UInt64) (text : String) (pending : List UInt8) (remOps : List DiffOp)
    (logV0 logV1 : UInt64)
    (hNe : bytesA ≠ []) :
    runFsDiffPair (DiffState.waitStatRespB pathB bytesA)
      (ConsoleFsEvent.okReply (FsResp.okStat kindFile 0 mtime) info) ≠
      ConsoleFsStep.consoleWrite text (DiffState.afterWrite pending remOps logV0 logV1 0) := by
  have hkd : u64Eq kindFile kindDir = false := u64Eq_false_of_ne (by decide)
  have hkf : u64Eq kindFile kindFile = true := (u64Eq_iff kindFile kindFile).mpr rfl
  have hfit : u64Fits63 0 = true := by decide
  have hlt : u64Lt maxDiffBytes 0 = false := by decide
  have hz : u64Eq 0 0 = true := (u64Eq_iff 0 0).mpr rfl
  have hbeq : bytesEq bytesA [] = false := by
    cases h : bytesEq bytesA [] with
    | false => rfl
    | true => exact absurd ((bytesEq_iff bytesA []).mp h) hNe
  intro h
  simp only [runFsDiffPair, hkd, hkf, hfit, hlt, hz, Bool.not_true, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, finishDiff] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        split at h <;> (simp [emitOp, emitSlice] at h)
      · rename_i op more _
        cases op <;> simp [emitOp, emitSlice] at h

/-- **Exact byte-equality soundness of `runFsDiffPair` completion:** when `waitReadRespB`
completes on an empty final chunk (`data = ByteArray.empty`) with `bytesA ≠ bytesB`
(for example `"foo\n"` vs `"foo"`), it NEVER enters an `exitCode = 0` (`"identical"`) state. -/
theorem runFsDiffPair_readB_ne_bytes_not_identical (pathB : String)
    (bytesA accRevB : List UInt8) (off totalSz mtime info : UInt64)
    (text : String) (pending : List UInt8) (remOps : List DiffOp) (logV0 logV1 : UInt64)
    (hNe : bytesA ≠ accRevB.reverse) :
    runFsDiffPair (DiffState.waitReadRespB pathB bytesA off accRevB)
      (ConsoleFsEvent.okReply (FsResp.okBytes totalSz mtime ByteArray.empty) info) ≠
      ConsoleFsStep.consoleWrite text (DiffState.afterWrite pending remOps logV0 logV1 0) := by
  have hbeq : bytesEq bytesA (revAcc [] accRevB) = false := by
    rw [revAcc_eq, List.append_nil]
    cases h : bytesEq bytesA accRevB.reverse with
    | false => rfl
    | true => exact absurd ((bytesEq_iff bytesA accRevB.reverse).mp h) hNe
  have hEmpty : ByteArray.empty.data.toList = [] := rfl
  intro h
  dsimp only [runFsDiffPair] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rw [hEmpty] at h
      dsimp only [finishDiff] at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
            split at h <;> simp [emitOp, emitSlice] at h
          · rename_i op more _
            cases op <;> simp [emitOp, emitSlice] at h

/-- **Bounded `consoleWrite` invariant on the executed `runFsDiffPair`:** every
`ConsoleFsStep.consoleWrite text next` emitted by `runFsDiffPair` (across all states and events,
including arbitrarily long lines, diff outputs, or pending buffers) satisfies
`text.toByteArray.size ≤ maxChunkBytes.toNat` (`4,093` bytes). -/
theorem runFsDiffPair_consoleWrite_bounded (st : DiffState) (ev : ConsoleFsEvent)
    (text : String) (next : DiffState)
    (h : runFsDiffPair st ev = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg info =>
      cases cfg with
      | pair pathA pathB =>
        dsimp only [runFsDiffPair] at h
        split at h <;> cases h
      | _ => simp [runFsDiffPair] at h
    | _ => simp [runFsDiffPair] at h
  | waitStatSendA pathA pathB =>
    cases ev <;> simp [runFsDiffPair] at h
  | waitStatRespA pathA pathB =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okStat kind sz mtime =>
        dsimp only [runFsDiffPair] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h <;> cases h
      | err e => simp [runFsDiffPair] at h
      | _ => simp [runFsDiffPair] at h
    | _ => simp [runFsDiffPair] at h
  | waitReadSendA pathA pathB off accRevA =>
    cases ev <;> simp [runFsDiffPair] at h
  | waitReadRespA pathA pathB off accRevA =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okBytes totalSz mtime data =>
        dsimp only [runFsDiffPair] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h <;> cases h
      | err e => simp [runFsDiffPair] at h
      | _ => simp [runFsDiffPair] at h
    | _ => simp [runFsDiffPair] at h
  | waitStatSendB pathB bytesA =>
    cases ev <;> simp [runFsDiffPair] at h
  | waitStatRespB pathB bytesA =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okStat kind sz mtime =>
        dsimp only [runFsDiffPair] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · exact finishDiff_consoleWrite_bounded bytesA [] text next h
              · cases h
      | err e => simp [runFsDiffPair] at h
      | _ => simp [runFsDiffPair] at h
    | _ => simp [runFsDiffPair] at h
  | waitReadSendB pathB bytesA off accRevB =>
    cases ev <;> simp [runFsDiffPair] at h
  | waitReadRespB pathB bytesA off accRevB =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okBytes totalSz mtime data =>
        dsimp only [runFsDiffPair] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · exact finishDiff_consoleWrite_bounded bytesA _ text next h
            · split at h
              · cases h
              · split at h
                · cases h
                · exact finishDiff_consoleWrite_bounded bytesA _ text next h
      | err e => simp [runFsDiffPair] at h
      | _ => simp [runFsDiffPair] at h
    | _ => simp [runFsDiffPair] at h
  | afterWrite pending remOps logV0 logV1 exitCode =>
    cases ev with
    | okWord w =>
      dsimp only [runFsDiffPair] at h
      cases pending with
      | cons b rest =>
        exact emitSlice_consoleWrite_bounded (b :: rest) remOps logV0 logV1 exitCode text next h
      | nil =>
        cases remOps with
        | nil => cases h
        | cons op more =>
          exact emitOp_consoleWrite_bounded op more logV0 logV1 exitCode text next h
    | _ => simp [runFsDiffPair] at h
  | done code =>
    simp [runFsDiffPair] at h

/-- **Fail-closed startup validation on the executed `runFsDiffPair`:** `runFsDiffPair`
immediately exits `errInval` (`22`) without issuing any FS RPC on any invalid startup event:
- non-`okCfg` events (`init`, `okWord`, `okObj`, `err`, `okReply`),
- non-`StreamConfig.pair` configs (`StreamConfig.file`, `StreamConfig.pattern`),
- empty `pathA` or `pathB` (`size = 0`),
- oversized `pathA` or `pathB` (`size > maxDiffPathBytes.toNat = 249`), or
- unsafe `pathA` or `pathB` (`validRelPathBytes maxDiffPathBytes _ = false`). -/
theorem runFsDiffPair_rejects_bad_cfg (ev : ConsoleFsEvent)
    (hBad : match ev with
      | ConsoleFsEvent.okCfg (StreamConfig.pair pathA pathB) _ =>
        pathA.toByteArray.size = 0 ∨
        pathB.toByteArray.size = 0 ∨
        maxDiffPathBytes.toNat < pathA.toByteArray.size ∨
        maxDiffPathBytes.toNat < pathB.toByteArray.size ∨
        validRelPathBytes maxDiffPathBytes pathA.toByteArray.data.toList = false ∨
        validRelPathBytes maxDiffPathBytes pathB.toByteArray.data.toList = false
      | _ => True) :
    runFsDiffPair DiffState.init ev = ConsoleFsStep.exit errInval := by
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
      dsimp only [runFsDiffPair]
      have hfalse : validDiffPaths pathA.toByteArray.data.toList pathB.toByteArray.data.toList = false := by
        cases hv : validDiffPaths pathA.toByteArray.data.toList pathB.toByteArray.data.toList with
        | false => rfl
        | true =>
          have ⟨haNe, hbNe, haLe, hbLe, haVal, hbVal⟩ := (validDiffPaths_iff _ _).mp hv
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

/-- **Valid startup transition:** when `pathA` and `pathB` are non-empty, `≤ 249` bytes, and
pass `validRelPathBytes maxDiffPathBytes`, `runFsDiffPair` issues `DirCap.statReq pathA` on
channel `0`. -/
theorem runFsDiffPair_valid_cfg_stats (pathA pathB : String) (info : UInt64)
    (hANe : 0 < pathA.toByteArray.size)
    (hBNe : 0 < pathB.toByteArray.size)
    (hALe : pathA.toByteArray.size ≤ maxDiffPathBytes.toNat)
    (hBLe : pathB.toByteArray.size ≤ maxDiffPathBytes.toNat)
    (hAVal : validRelPathBytes maxDiffPathBytes pathA.toByteArray.data.toList = true)
    (hBVal : validRelPathBytes maxDiffPathBytes pathB.toByteArray.data.toList = true) :
    runFsDiffPair DiffState.init (ConsoleFsEvent.okCfg (StreamConfig.pair pathA pathB) info) =
      ConsoleFsStep.sendFrozen 0 (DirCap.statReq pathA) (DiffState.waitStatSendA pathA pathB) := by
  have haLen : pathA.toByteArray.data.toList.length = pathA.toByteArray.size := Array.length_toList
  have hbLen : pathB.toByteArray.data.toList.length = pathB.toByteArray.size := Array.length_toList
  have haNil : pathA.toByteArray.data.toList ≠ [] := fun h => by
    have : pathA.toByteArray.data.toList.length = 0 := by rw [h]; rfl
    omega
  have hbNil : pathB.toByteArray.data.toList ≠ [] := fun h => by
    have : pathB.toByteArray.data.toList.length = 0 := by rw [h]; rfl
    omega
  have hval : validDiffPaths pathA.toByteArray.data.toList pathB.toByteArray.data.toList = true :=
    (validDiffPaths_iff _ _).mpr ⟨haNil, hbNil, by omega, by omega, hAVal, hBVal⟩
  simp [runFsDiffPair, hval]

/-- **Oversize `stat` fail-closed guarantee on the executed `runFsDiffPair`:** when `stat` on
either `pathA` or `pathB` reports `sz > maxDiffBytes` (`65,536`, including `sz ≥ 2^63`),
`runFsDiffPair` refuses to read the file, logs `tag=709 v0=errNoMem v1=0`, and exits
`errNoMem` (`12`) on the next step. -/
theorem runFsDiffPair_oversize_fails_closed (pathA pathB : String) (bytesA : List UInt8)
    (sz mtime info : UInt64) (evNext : ConsoleFsEvent)
    (hOver : maxDiffBytes.toNat < sz.toNat) :
    runFsDiffPair (DiffState.waitStatRespA pathA pathB)
      (ConsoleFsEvent.okReply (FsResp.okStat kindFile sz mtime) info) =
      ConsoleFsStep.log 709 errNoMem 0 (DiffState.done errNoMem) ∧
    runFsDiffPair (DiffState.waitStatRespB pathB bytesA)
      (ConsoleFsEvent.okReply (FsResp.okStat kindFile sz mtime) info) =
      ConsoleFsStep.log 709 errNoMem 0 (DiffState.done errNoMem) ∧
    runFsDiffPair (DiffState.done errNoMem) evNext =
      ConsoleFsStep.exit errNoMem := by
  have hnd : u64Eq kindFile kindDir = false := u64Eq_false_of_ne (by decide)
  have hkf : u64Eq kindFile kindFile = true := (u64Eq_iff kindFile kindFile).mpr rfl
  have hov : (!u64Fits63 sz || u64Lt maxDiffBytes sz) = true := oversizeGuard_true hOver
  exact ⟨by simp [runFsDiffPair, hnd, hkf, hov], by simp [runFsDiffPair, hnd, hkf, hov], rfl⟩

/-- **Directory & non-regular node fail-closed guarantee on the executed `runFsDiffPair`:**
- `kindDir` on either `pathA` or `pathB` logs `tag=709 v0=errIsDir v1=0` -> `exit errIsDir` (`21`).
- Any other non-regular node (`kind ≠ kindDir ∧ kind ≠ kindFile`, e.g., FIFO/socket/device)
  logs `tag=709 v0=errInval v1=0` -> `exit errInval` (`22`). -/
theorem runFsDiffPair_non_regular_fails_closed (pathA pathB : String) (bytesA : List UInt8)
    (kind sz mtime info : UInt64) (evNext : ConsoleFsEvent) :
    (runFsDiffPair (DiffState.waitStatRespA pathA pathB)
       (ConsoleFsEvent.okReply (FsResp.okStat kindDir sz mtime) info) =
       ConsoleFsStep.log 709 errIsDir 0 (DiffState.done errIsDir) ∧
     runFsDiffPair (DiffState.waitStatRespB pathB bytesA)
       (ConsoleFsEvent.okReply (FsResp.okStat kindDir sz mtime) info) =
       ConsoleFsStep.log 709 errIsDir 0 (DiffState.done errIsDir) ∧
     runFsDiffPair (DiffState.done errIsDir) evNext =
       ConsoleFsStep.exit errIsDir) ∧
    (kind ≠ kindDir → kind ≠ kindFile →
     runFsDiffPair (DiffState.waitStatRespA pathA pathB)
       (ConsoleFsEvent.okReply (FsResp.okStat kind sz mtime) info) =
       ConsoleFsStep.log 709 errInval 0 (DiffState.done errInval) ∧
     runFsDiffPair (DiffState.waitStatRespB pathB bytesA)
       (ConsoleFsEvent.okReply (FsResp.okStat kind sz mtime) info) =
       ConsoleFsStep.log 709 errInval 0 (DiffState.done errInval) ∧
     runFsDiffPair (DiffState.done errInval) evNext =
       ConsoleFsStep.exit errInval) := by
  constructor
  · have hkd : u64Eq kindDir kindDir = true := (u64Eq_iff kindDir kindDir).mpr rfl
    exact ⟨by simp [runFsDiffPair, hkd], by simp [runFsDiffPair, hkd], rfl⟩
  · intro hNotDir hNotFile
    have hnd : u64Eq kind kindDir = false := u64Eq_false_of_ne hNotDir
    have hnf : u64Eq kind kindFile = false := u64Eq_false_of_ne hNotFile
    exact ⟨by simp [runFsDiffPair, hnd, hnf], by simp [runFsDiffPair, hnd, hnf], rfl⟩

/-- **TOCTOU read-growth fail-closed guarantee on the executed `runFsDiffPair`:** during
multi-chunk reads of either `pathA` or `pathB`, if `totalSz > maxDiffBytes` or cumulative
bytes `off + data.size > maxDiffBytes`, `runFsDiffPair` immediately logs
`tag=709 v0=errNoMem v1=0` and exits `errNoMem` (`12`) on the next step. -/
theorem runFsDiffPair_read_growth_fails_closed (pathA pathB : String)
    (bytesA accRevA accRevB : List UInt8) (off totalSz mtime info : UInt64)
    (data : ByteArray) (evNext : ConsoleFsEvent)
    (hOver : maxDiffBytes.toNat < totalSz.toNat ∨
             maxDiffBytes.toNat < off.toNat + data.size) :
    runFsDiffPair (DiffState.waitReadRespA pathA pathB off accRevA)
      (ConsoleFsEvent.okReply (FsResp.okBytes totalSz mtime data) info) =
      ConsoleFsStep.log 709 errNoMem 0 (DiffState.done errNoMem) ∧
    runFsDiffPair (DiffState.waitReadRespB pathB bytesA off accRevB)
      (ConsoleFsEvent.okReply (FsResp.okBytes totalSz mtime data) info) =
      ConsoleFsStep.log 709 errNoMem 0 (DiffState.done errNoMem) ∧
    runFsDiffPair (DiffState.done errNoMem) evNext =
      ConsoleFsStep.exit errNoMem := by
  have hcheck :
      (!u64Fits63 off || u64Lt maxDiffBytes off) = true ∨
      (!u64Fits63 totalSz || u64Lt maxDiffBytes totalSz) = true ∨
      (data.data.toList ≠ [] ∧ listLenGt (maxDiffBytes - off) data.data.toList = true) := by
    by_cases hoff : maxDiffBytes.toNat < off.toNat
    · exact Or.inl (oversizeGuard_true hoff)
    · by_cases htot : maxDiffBytes.toNat < totalSz.toNat
      · exact Or.inr (Or.inl (oversizeGuard_true htot))
      · rcases hOver with htot' | hsum
        · exact absurd htot' htot
        · have hlen : data.data.toList.length = data.size := Array.length_toList
          have hpos : 0 < data.size := by omega
          have hne : data.data.toList ≠ [] := fun h => by
            have : data.data.toList.length = 0 := by rw [h]; rfl
            omega
          have hle : off ≤ maxDiffBytes := UInt64.le_iff_toNat_le.mpr (by omega)
          have hrem : (maxDiffBytes - off).toNat = maxDiffBytes.toNat - off.toNat :=
            UInt64.toNat_sub_of_le maxDiffBytes off hle
          have hgt : listLenGt (maxDiffBytes - off) data.data.toList = true :=
            (listLenGt_iff (maxDiffBytes - off) data.data.toList).mpr (by omega)
          exact Or.inr (Or.inr ⟨hne, hgt⟩)
  refine ⟨?_, ?_, rfl⟩
  · dsimp only [runFsDiffPair]
    rcases hcheck with h1 | h2 | ⟨hne, hgt⟩
    · simp [h1]
    · by_cases h1 : (!u64Fits63 off || u64Lt maxDiffBytes off) = true
      · simp [h1]
      · simp [h1, h2]
    · by_cases h1 : (!u64Fits63 off || u64Lt maxDiffBytes off) = true
      · simp [h1]
      · by_cases h2 : (!u64Fits63 totalSz || u64Lt maxDiffBytes totalSz) = true
        · simp [h1, h2]
        · cases hcl : data.data.toList with
          | nil => exact absurd hcl hne
          | cons b rest =>
            rw [hcl] at hgt
            simp [h1, h2, hgt]
  · dsimp only [runFsDiffPair]
    rcases hcheck with h1 | h2 | ⟨hne, hgt⟩
    · simp [h1]
    · by_cases h1 : (!u64Fits63 off || u64Lt maxDiffBytes off) = true
      · simp [h1]
      · simp [h1, h2]
    · by_cases h1 : (!u64Fits63 off || u64Lt maxDiffBytes off) = true
      · simp [h1]
      · by_cases h2 : (!u64Fits63 totalSz || u64Lt maxDiffBytes totalSz) = true
        · simp [h1, h2]
        · cases hcl : data.data.toList with
          | nil => exact absurd hcl hne
          | cons b rest =>
            rw [hcl] at hgt
            simp [h1, h2, hgt]

/-- **Filesystem error fail-closed propagation on the executed `runFsDiffPair`:** any
`FsResp.err e` returned during `stat` or `read` of either `pathA` or `pathB` immediately logs
`tag=709 v0=e v1=0` and exits `e` on the next step. -/
theorem runFsDiffPair_fs_err_fails_closed (pathA pathB : String)
    (bytesA accRevA accRevB : List UInt8) (off e info : UInt64) (evNext : ConsoleFsEvent) :
    runFsDiffPair (DiffState.waitStatRespA pathA pathB) (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (DiffState.done e) ∧
    runFsDiffPair (DiffState.waitReadRespA pathA pathB off accRevA) (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (DiffState.done e) ∧
    runFsDiffPair (DiffState.waitStatRespB pathB bytesA) (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (DiffState.done e) ∧
    runFsDiffPair (DiffState.waitReadRespB pathB bytesA off accRevB) (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (DiffState.done e) ∧
    runFsDiffPair (DiffState.done e) evNext =
      ConsoleFsStep.exit e :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end IxOS.Util.Diff
