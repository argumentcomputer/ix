import IxOS.Util.Common

/-!
# `IxOS.Util.Find` — Pure-Ix Capability-Scoped Bounded Recursive Filename Search (`ix-find`)

Capability-scoped, read-only recursive filename search utility (`capFsActorDyn`,
`ch0 = DirCap.reqChan` (`FsReq`), `ch1 = DirCap.respChan` (`FsResp`), startup event
`ConsoleFsEvent.okCfg (StreamConfig.pattern substr) _`) that traverses an attenuated `DirCap`
(host default RO, `--ro`, `--rw`, or in-memory `--mock` MockFS) in deterministic sorted
pre-order DFS and prints matching relative paths to stdout via `ConsoleFsStep.consoleWrite`
(`tag 11`).

## Design & Machine-Checked Guarantees
- **Zero ambient authority & O(1) `PF_R` arenas:** All directory queries flow through
  `ch0`/`ch1` (`DirCap.readdirReq`), immediately parsing each `FsResp.okBytes` payload into
  owned `FindEntry` / `FindWork` cells so `tender.c` reclaims every consumed `PF_R` `FsResp`
  arena at the next `recv 1` boundary.
- **Deterministic sorted pre-order matching:**
  - Parses `"<F|D> <size> <name>"` lines (skipping `"."`, `".."`, blank, and malformed lines)
    and sorts entries deterministically via `sortFindEntries` (directories before files,
    ascending lexicographical byte order via `IxOS.Util.bytesLexLt`, matching `ix-tree`).
  - Matches `entry.name` against `needle := substr.toByteArray.data.toList` using
    `IxOS.Stream.listContains` (empty `substr = ""` matches every file and directory).
  - Emits `"<relPath>/\n"` for matching directories and `"<relPath>\n"` for matching files
    lazily via `IxOS.Util.splitBytesSlice maxChunkBytes` + `strOfBytes`.
- **Bounded DFS caps, lossless non-aliasing & unconditional slab safety:**
  - `maxFindDepth = 16`: deepest scanned subdirectory depth is `16` (entries at depth `16`
    are checked/emitted without further descent).
  - `maxFindDirs = 128`: caps total `readdir` RPCs (including root `"."`) across a run.
  - `maxFindPathBytes = 255`: enforced via non-wrapping `pathBytesExceed` before every
    `FsReq.readdir` (`runFsFindDyn_readdir_path_bounded`).
  - `isSafeSubdirPath`: restricts every descended subdirectory path to printable ASCII
    excluding backslash (`32 ≤ b < 127 ∧ b ≠ 92`, matching `tender.c`'s `fs_validate_relpath`),
    guaranteeing lossless `strOfBytes` roundtrip (`strOfBytes_lossless_of_safe`) and ruling
    out both non-ASCII `'?'`-aliasing (e.g. `"café"` aliasing `"caf??"`) and C NUL truncation
    (e.g. `"sub\0x"` aliasing `"sub"`) unconditionally (`runFsFindDyn_readdir_path_safe`).
    Unsafe matching directory names are still emitted to stdout without descending into them.
  - Every `consoleWrite` slices lazily through `splitBytesSlice maxChunkBytes`, proving
    `text.toByteArray.size ≤ maxChunkBytes.toNat` (4,093 bytes) unconditionally across all
    states and events (`runFsFindDyn_consoleWrite_bounded`).
- **Fail-closed error handling:**
  - Any non-`okCfg` or non-`StreamConfig.pattern` startup event fails closed immediately with
    `ConsoleFsStep.exit errInval` (`22`) and zero FS RPCs (`runFsFindDyn_rejects_bad_cfg`).
  - Root `FsResp.err e` emits no stdout, logs `tag=709 v0=e v1=0`, and exits `e`
    (`runFsFindDyn_root_err_fails_closed`).
  - Subdirectory `FsResp.err _` skips cleanly and continues the remaining worklist.
  - On completion, logs `tag=726 v0=matchCount v1=dirsVisited` and exits `0`.
  - Exits `32` (`EPIPE`) on FS IPC channel errors and `91` on unexpected `FsResp` variants,
    unexpected events, or `consoleWrite` failures.
- **Zero-`NatLib`, `Init`-only pure Lean 4:** Uses `IxOS.Fs.{u8Eq, u64Eq, u64Lt, maxChunkBytes,
  errInval}`, `IxOS.Stream.listContains`, and `IxOS.Util.{revAcc, listApp, bytesEq, strOfBytes,
  splitBytesSlice, bytesLexLt}`, with zero `sorry`, `axiom`, `native_decide`, `bv_decide`,
  `partial`, or `unsafe`.
-/

set_option autoImplicit false

namespace IxOS.Util.Find

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Traversal Caps & Data Types -/

/-- Maximum recursive subdirectory depth (`0..16` scanned; depth `16` entries are matched
without further descent). -/
def maxFindDepth : UInt64 := 16

/-- Maximum total `readdir` RPCs (including root `"."`) permitted in a single `ix-find` run. -/
def maxFindDirs : UInt64 := 128

/-- Maximum relative path byte length sent in a `DirCap.readdirReq` (`255` bytes). -/
def maxFindPathBytes : UInt64 := 255

/-- Parsed directory entry from an `FsReq.readdir` response line `"<F|D> <size> <name>"`. -/
structure FindEntry where
  isDir : Bool
  name  : List UInt8
  deriving BEq, Repr

/-- Bounded pre-order DFS worklist item. -/
inductive FindWork where
  | emitMatch (relPath : List UInt8) (isDir : Bool)
  | scanDir   (depth : UInt64) (relPath : List UInt8)

/-- State machine for `runFsFindDyn` (`init` MUST remain nullary constructor 0 / tag 0 so
`ctor0Word 0 = 1` matches `tender.c` `ixos_actor_entry`). -/
inductive FindState where
  | init
  | waitSend    (needle : List UInt8) (depth : UInt64) (isRoot : Bool)
                (dirPath : List UInt8) (dirsVisited matchCount : UInt64)
                (work : List FindWork)
  | waitReaddir (needle : List UInt8) (depth : UInt64) (isRoot : Bool)
                (dirPath : List UInt8) (dirsVisited matchCount : UInt64)
                (work : List FindWork)
  | afterWrite  (pending : List UInt8) (needle : List UInt8)
                (dirsVisited matchCount : UInt64) (work : List FindWork)
  | done        (code : UInt64)

/-! ## 2. Pure `IxCC`-Safe Helpers (`readdir` Parser, Sorter, Matcher, Path Guards & Formatter) -/

/-- Tail-recursive, structurally recursive O(`cap`) check returning `true` iff
`bs.length > cap.toNat` (zero `NatLib`, zero `UInt64` wraparound). -/
def pathBytesExceed (cap : UInt64) : List UInt8 → Bool
  | [] => false
  | _ :: rest =>
    if u64Eq cap 0 then true
    else pathBytesExceed (cap - 1) rest

/-- Check whether a byte is printable ASCII excluding backslash (`32 ≤ b < 127 ∧ b ≠ 92`),
matching `tender.c`'s `fs_validate_relpath` and guaranteeing lossless `strOfBytes` roundtrip
with zero `'?'`-aliasing and zero C NUL truncation. Zero `NatLib`. -/
def isSafePathByte (b : UInt8) : Bool :=
  !u64Lt b.toUInt64 32 && u64Lt b.toUInt64 127 && !u8Eq b 92

/-- Tail-recursive, structurally recursive guard checking that every byte in `bs` satisfies
`isSafePathByte` (`32 ≤ b < 127 ∧ b ≠ 92`). Zero `NatLib`. -/
def isSafeSubdirPath : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if isSafePathByte b then isSafeSubdirPath rest else false

private def stripTrailCrLfRev : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
    if u8Eq b 10 || u8Eq b 13 then stripTrailCrLfRev rest else b :: rest

private def stripTrailCrLf (bs : List UInt8) : List UInt8 :=
  revAcc [] (stripTrailCrLfRev (revAcc [] bs))

private def splitAtSpaceRev (acc : List UInt8) :
    List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if u8Eq b 32 then some (revAcc [] acc, rest)
    else splitAtSpaceRev (b :: acc) rest

/-- Parse a single `FsReq.readdir` line `"<F|D> <size> <name>"` (tolerating trailing `\r`/`\n`).
Fails closed (`none`) on empty lines, unknown kind bytes (anything other than `'D'` = 68 or
`'F'` = 70), missing spaces, empty size or name fields, and `"."` / `".."` entries. -/
def parseReaddirLine (line : List UInt8) : Option FindEntry :=
  let clean := stripTrailCrLf line
  match clean with
  | kind :: sp1 :: rest1 =>
    if !u8Eq sp1 32 then none
    else
      let isDirOpt : Option Bool :=
        if u8Eq kind 68 then some true
        else if u8Eq kind 70 then some false
        else none
      match isDirOpt with
      | none => none
      | some isDir =>
        match splitAtSpaceRev [] rest1 with
        | none => none
        | some (szBytes, nameBytes) =>
          match szBytes, nameBytes with
          | [], _ => none
          | _, [] => none
          | _ :: _, _ :: _ =>
            if bytesEq nameBytes [46] || bytesEq nameBytes [46, 46] then none
            else some { isDir := isDir, name := nameBytes }
  | _ => none

private def parseReaddirPayloadGo (curRev : List UInt8) (acc : List FindEntry) :
    List UInt8 → List FindEntry
  | [] =>
    let acc' :=
      match curRev with
      | [] => acc
      | _ :: _ =>
        match parseReaddirLine (revAcc [] curRev) with
        | some e => e :: acc
        | none => acc
    revAcc [] acc'
  | b :: rest =>
    if u8Eq b 10 then
      let acc' :=
        match parseReaddirLine (revAcc [] curRev) with
        | some e => e :: acc
        | none => acc
      parseReaddirPayloadGo [] acc' rest
    else
      parseReaddirPayloadGo (b :: curRev) acc rest

/-- Tail-recursive O(1)-stack parser for an entire `\n`-delimited `FsReq.readdir` payload
(also handling a final line without trailing `\n`, skipping blank/malformed/`"."`/`".."` lines). -/
def parseReaddirPayload (bs : List UInt8) : List FindEntry :=
  parseReaddirPayloadGo [] [] bs

/-- Deterministic entry ordering (matching `ix-tree`): directories before files, then
ascending lexicographical byte order on `name` via `IxOS.Util.bytesLexLt`. -/
def findEntryLt (a b : FindEntry) : Bool :=
  match a.isDir, b.isDir with
  | true, false => true
  | false, true => false
  | _, _ => bytesLexLt a.name b.name

private def insertFindEntryRev (x : FindEntry) (preRev : List FindEntry) :
    List FindEntry → List FindEntry
  | [] => revAcc [x] preRev
  | y :: ys =>
    if findEntryLt x y then revAcc (x :: y :: ys) preRev
    else insertFindEntryRev x (y :: preRev) ys

/-- Tail-recursive O(1)-stack insertion of `x` into a sorted `List FindEntry`. -/
def insertFindEntry (x : FindEntry) (xs : List FindEntry) : List FindEntry :=
  insertFindEntryRev x [] xs

private def sortFindEntriesGo (acc : List FindEntry) : List FindEntry → List FindEntry
  | [] => acc
  | x :: xs => sortFindEntriesGo (insertFindEntry x acc) xs

/-- Tail-recursive O(1)-stack deterministic insertion sort on `List FindEntry`
(directories first, then files; ascending lexicographical byte order on `name`). -/
def sortFindEntries (es : List FindEntry) : List FindEntry :=
  sortFindEntriesGo [] es

/-- Test whether `e.name` contains substring `needle` via `IxOS.Stream.listContains`
(returns `true` for every entry when `needle = []`). -/
def entryMatches (needle : List UInt8) (e : FindEntry) : Bool :=
  listContains needle e.name

/-- Join a relative directory path and child entry name (`""` or `"."` collapses to `name`;
otherwise `dir ++ "/" ++ name`). -/
def joinRelPath (dir name : List UInt8) : List UInt8 :=
  match dir with
  | [] => name
  | _ :: _ =>
    if bytesEq dir [46] then name
    else listApp dir (47 :: name)

/-- Format a matching entry output line:
- Directory: `"<relPath>/\n"` (`'/'` = `47`, `'\n'` = `10`)
- File:      `"<relPath>\n"` (`'\n'` = `10`) -/
def formatMatchLine (relPath : List UInt8) (isDir : Bool) : List UInt8 :=
  if isDir then listApp relPath [47, 10]
  else listApp relPath [10]

/-! ## 3. Bounded Pre-Order DFS Worklist & `runFsFindDyn` Actor Driver (`ix-find`) -/

private def expandEntriesRev (needle : List UInt8) (childDepth : UInt64)
    (canDescend : Bool) (dirPath : List UInt8) (accRev : List FindWork) :
    List FindEntry → List FindWork
  | [] => accRev
  | e :: rest =>
    let relPath := joinRelPath dirPath e.name
    let acc1 :=
      if entryMatches needle e then
        FindWork.emitMatch relPath e.isDir :: accRev
      else
        accRev
    let acc2 :=
      if e.isDir && canDescend &&
          !pathBytesExceed maxFindPathBytes relPath &&
          isSafeSubdirPath relPath then
        FindWork.scanDir childDepth relPath :: acc1
      else
        acc1
    expandEntriesRev needle childDepth canDescend dirPath acc2 rest

/-- Prepend matched emissions and bounded, safe subdirectory scans onto `work` in deterministic
pre-order DFS order (tail-recursive, zero `NatLib`).
Only enqueues `FindWork.scanDir (depth + 1) relPath` when `e.isDir = true`,
`u64Lt depth maxFindDepth`, `u64Lt dirsVisited maxFindDirs`,
`!pathBytesExceed maxFindPathBytes relPath`, and `isSafeSubdirPath relPath`. -/
def prependDirWork (needle : List UInt8) (depth dirsVisited : UInt64)
    (dirPath : List UInt8) (entries : List FindEntry) (work : List FindWork) :
    List FindWork :=
  let canDescend := u64Lt depth maxFindDepth && u64Lt dirsVisited maxFindDirs
  revAcc work (expandEntriesRev needle (depth + 1) canDescend dirPath [] entries)

private def nextActionableWork (dirsVisited : UInt64) : List FindWork → List FindWork
  | [] => []
  | item :: rest =>
    match item with
    | FindWork.emitMatch _ _ => item :: rest
    | FindWork.scanDir _ relPath =>
      if u64Lt dirsVisited maxFindDirs &&
          !pathBytesExceed maxFindPathBytes relPath &&
          isSafeSubdirPath relPath then
        item :: rest
      else
        nextActionableWork dirsVisited rest

private def emitLine (bytes : List UInt8) (needle : List UInt8)
    (dirsVisited matchCount : UInt64) (work : List FindWork) : ConsoleFsStep FindState :=
  let (head, tail) := splitBytesSlice maxChunkBytes bytes
  ConsoleFsStep.consoleWrite (strOfBytes head)
    (FindState.afterWrite tail needle dirsVisited matchCount work)

private def stepWork (needle : List UInt8) (dirsVisited matchCount : UInt64)
    (work : List FindWork) : ConsoleFsStep FindState :=
  match nextActionableWork dirsVisited work with
  | [] =>
    ConsoleFsStep.log 726 matchCount dirsVisited (FindState.done 0)
  | FindWork.emitMatch relPath isDir :: rest =>
    emitLine (formatMatchLine relPath isDir) needle dirsVisited (matchCount + 1) rest
  | FindWork.scanDir depth relPath :: rest =>
    ConsoleFsStep.sendFrozen 0 (DirCap.readdirReq (strOfBytes relPath))
      (FindState.waitSend needle depth false relPath (dirsVisited + 1) matchCount rest)

/-- Pure-Ix **`ix-find` Capability-Scoped Bounded Recursive Filename Search** actor driver
(`capFsActorDyn`):
- `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`, delivered as
  `ConsoleFsEvent.okReply` tag 4 by `tender.c`).
- Starts on `ConsoleFsEvent.okCfg (StreamConfig.pattern substr) _` by scanning root `"."`
  at depth `0` (empty `substr` is allowed and matches every file and directory); any other
  startup event fails closed with `ConsoleFsStep.exit errInval` (`22`) and zero FS RPCs.
- Traverses subdirectories in deterministic sorted pre-order (`sortFindEntries`: dirs before
  files, ascending `bytesLexLt` on `name`; bounded by `maxFindDepth = 16`,
  `maxFindDirs = 128`, `maxFindPathBytes = 255`, and `isSafeSubdirPath`).
- Matches each entry's `name` via `IxOS.Stream.listContains` and emits `"<relPath>/\n"` (dirs)
  or `"<relPath>\n"` (files) lazily via `splitBytesSlice maxChunkBytes` (`≤ 4,093B`).
- Root `FsResp.err e` emits no stdout, logs `tag=709 v0=e v1=0`, and exits `e`.
- Subdirectory `FsResp.err _` skips cleanly and continues the remaining worklist.
- On empty worklist, logs `tag=726 v0=matchCount v1=dirsVisited` and exits `0`.
- Exits `32` (`EPIPE`) on FS IPC channel errors and `91` on unexpected `FsResp` variants,
  unexpected events, or `consoleWrite` failures. -/
def runFsFindDyn (st : FindState) (ev : ConsoleFsEvent) : ConsoleFsStep FindState :=
  match st with
  | FindState.init =>
    match ev with
    | ConsoleFsEvent.okCfg (StreamConfig.pattern substr) _ =>
      let needle := substr.toByteArray.data.toList
      ConsoleFsStep.sendFrozen 0 (DirCap.readdirReq ".")
        (FindState.waitSend needle 0 true [46] 1 0 [])
    | _ => ConsoleFsStep.exit errInval
  | FindState.waitSend needle depth isRoot dirPath dirsVisited matchCount work =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1
        (FindState.waitReaddir needle depth isRoot dirPath dirsVisited matchCount work)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | FindState.waitReaddir needle depth isRoot dirPath dirsVisited matchCount work =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okBytes _ _ data =>
        let entries := sortFindEntries (parseReaddirPayload data.data.toList)
        let work' := prependDirWork needle depth dirsVisited dirPath entries work
        stepWork needle dirsVisited matchCount work'
      | FsResp.err e =>
        if isRoot then
          ConsoleFsStep.log 709 e 0 (FindState.done e)
        else
          stepWork needle dirsVisited matchCount work
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | FindState.afterWrite pending needle dirsVisited matchCount work =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      match pending with
      | [] =>
        stepWork needle dirsVisited matchCount work
      | _ :: _ =>
        emitLine pending needle dirsVisited matchCount work
    | _ => ConsoleFsStep.exit 91
  | FindState.done code =>
    ConsoleFsStep.exit code

/-! ## 4. Formal Soundness, Bounds, Non-Aliasing & Fail-Closed Proofs -/

private theorem u64Eq_iff (a b : UInt64) : u64Eq a b = true ↔ a = b := by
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

private theorem strOfBytes_size (bs : List UInt8) :
    (strOfBytes bs).toByteArray.size = bs.length := by
  have h := congrArg List.length (strOfBytes_toByteArray bs)
  rw [Array.length_toList, sanitizeAscii_length] at h
  exact h

/-- **Exact non-wrapping length bound:** `pathBytesExceed cap bs = false` iff `bs.length ≤ cap.toNat`. -/
theorem pathBytesExceed_false_iff (cap : UInt64) (bs : List UInt8) :
    pathBytesExceed cap bs = false ↔ bs.length ≤ cap.toNat := by
  induction bs generalizing cap with
  | nil =>
    simp [pathBytesExceed]
  | cons _ rest ih =>
    unfold pathBytesExceed
    by_cases hz : cap = 0
    · subst hz
      have htrue : u64Eq 0 0 = true := (u64Eq_iff 0 0).mpr rfl
      simp [htrue]
    · have hfalse : u64Eq cap 0 = false := by
        cases h : u64Eq cap 0 with
        | false => rfl
        | true => exact absurd ((u64Eq_iff cap 0).mp h) hz
      have hpos : 0 < cap.toNat := by
        cases h : cap.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp h) hz
        | succ _ => omega
      have hsub : (cap - 1).toNat = cap.toNat - 1 := by
        have hle : (1 : UInt64) ≤ cap := UInt64.le_iff_toNat_le.mpr hpos
        rw [UInt64.toNat_sub_of_le cap 1 hle]
        rfl
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rw [ih (cap - 1), hsub]
      omega

private theorem isSafePathByte_true_iff (b : UInt8) :
    isSafePathByte b = true ↔ 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92 := by
  have hb256 : b.toNat < 256 := b.toBitVec.isLt
  have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have h32 : u64Lt b.toUInt64 32 = decide (b.toNat < 32) := by
    rw [u64Lt_eq_decide (by omega) (by decide), hb64]; rfl
  have h127 : u64Lt b.toUInt64 127 = decide (b.toNat < 127) := by
    rw [u64Lt_eq_decide (by omega) (by decide), hb64]; rfl
  unfold isSafePathByte
  rw [h32, h127, u8Eq_eq_decide]
  by_cases h1 : b.toNat < 32 <;> by_cases h2 : b.toNat < 127 <;> by_cases h3 : b = 92 <;>
    simp_all <;> omega

/-- **Exact specification of `isSafeSubdirPath`:** returns `true` iff every byte is printable
ASCII excluding backslash (`32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92`), ruling out NUL (`0`),
control bytes, `'\\'`, and non-ASCII bytes (`≥ 128`). -/
theorem isSafeSubdirPath_true_iff (bs : List UInt8) :
    isSafeSubdirPath bs = true ↔ ∀ b ∈ bs, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92 := by
  induction bs with
  | nil => simp [isSafeSubdirPath]
  | cons b rest ih =>
    unfold isSafeSubdirPath
    cases hb : isSafePathByte b with
    | true =>
      have hsafe := (isSafePathByte_true_iff b).mp hb
      simp only [↓reduceIte, ih, List.mem_cons]
      constructor
      · intro h x hx
        rcases hx with rfl | hmem
        · exact hsafe
        · exact h x hmem
      · intro h x hx
        exact h x (Or.inr hx)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro h
      have hsafe := h b (List.mem_cons_self ..)
      have htrue := (isSafePathByte_true_iff b).mpr hsafe
      rw [hb] at htrue
      cases htrue

/-- **Lossless `strOfBytes` non-aliasing:** whenever `isSafeSubdirPath bs = true`,
`strOfBytes bs` preserves every byte verbatim with zero `'?'`-sanitization. -/
theorem strOfBytes_lossless_of_safe (bs : List UInt8)
    (hsafe : isSafeSubdirPath bs = true) :
    (strOfBytes bs).toByteArray.data.toList = bs := by
  rw [strOfBytes_toByteArray, sanitizeAscii_eq]
  have hall := (isSafeSubdirPath_true_iff bs).mp hsafe
  have hmap : bs.map sanitizeAsciiByte = bs.map id := by
    apply List.map_congr_left
    intro b hb
    have ⟨_, hlt, _⟩ := hall b hb
    exact sanitizeAsciiByte_ascii (by omega)
  rw [hmap, List.map_id]

private theorem stripTrailCrLfRev_suffix (xs : List UInt8) :
    ∃ pre, xs = pre ++ stripTrailCrLfRev xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons b rest ih =>
    unfold stripTrailCrLfRev
    split
    · rcases ih with ⟨pre, hpre⟩
      exact ⟨b :: pre, by rw [List.cons_append, ← hpre]⟩
    · exact ⟨[], rfl⟩

private theorem stripTrailCrLf_prefix (bs : List UInt8) :
    ∃ suf, bs = stripTrailCrLf bs ++ suf := by
  rcases stripTrailCrLfRev_suffix bs.reverse with ⟨pre, hpre⟩
  refine ⟨pre.reverse, ?_⟩
  unfold stripTrailCrLf
  simp only [revAcc_eq, List.append_nil]
  have hrev := congrArg List.reverse hpre
  simp only [List.reverse_reverse, List.reverse_append] at hrev
  exact hrev

private theorem stripTrailCrLf_of_last_ne (pre : List UInt8) (b : UInt8)
    (h10 : b ≠ 10) (h13 : b ≠ 13) :
    stripTrailCrLf (pre ++ [b]) = pre ++ [b] := by
  unfold stripTrailCrLf
  simp only [revAcc_eq, List.append_nil, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append]
  unfold stripTrailCrLfRev
  simp [u8Eq_eq_decide, h10, h13]

private theorem stripTrailCrLf_of_suffix_noCrLf (pre suf : List UInt8)
    (hsufNe : suf ≠ []) (hNoCrLf : ∀ b ∈ suf, b ≠ 10 ∧ b ≠ 13) :
    stripTrailCrLf (pre ++ suf) = pre ++ suf := by
  rcases List.eq_nil_or_concat suf with rfl | ⟨init, last, rfl⟩
  · exact absurd rfl hsufNe
  · rw [List.concat_eq_append] at hNoCrLf ⊢
    have hmem : last ∈ init ++ [last] := by simp
    have ⟨h10, h13⟩ := hNoCrLf last hmem
    rw [← List.append_assoc]
    exact stripTrailCrLf_of_last_ne (pre ++ init) last h10 h13

private theorem splitAtSpaceRev_spec (acc sz rest : List UInt8)
    (hNoSp : ∀ b ∈ sz, b ≠ 32) :
    some (acc.reverse ++ sz, rest) = splitAtSpaceRev acc (sz ++ 32 :: rest) := by
  induction sz generalizing acc with
  | nil =>
    simp [splitAtSpaceRev, u8Eq_eq_decide, revAcc_eq]
  | cons b bs ih =>
    have hb : b ≠ 32 := hNoSp b (List.mem_cons_self ..)
    have hbs : ∀ x ∈ bs, x ≠ 32 := fun x hx => hNoSp x (List.mem_cons_of_mem b hx)
    simp only [List.cons_append, splitAtSpaceRev, u8Eq_eq_decide, hb, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [← ih (b :: acc) hbs]
    simp [List.reverse_cons, List.append_assoc]

/-- Empty line parses to `none`. -/
theorem parseReaddirLine_nil : parseReaddirLine [] = none := rfl

/-- Fail-closed kind validation: any line starting with a byte other than `'D'` (`68`) or
`'F'` (`70`) parses to `none`. -/
theorem parseReaddirLine_invalid_kind (k : UInt8) (rest : List UInt8)
    (hNotD : k ≠ 68) (hNotF : k ≠ 70) :
    parseReaddirLine (k :: rest) = none := by
  unfold parseReaddirLine
  rcases stripTrailCrLf_prefix (k :: rest) with ⟨suf, hsuf⟩
  cases hc : stripTrailCrLf (k :: rest) with
  | nil => rfl
  | cons k' tl =>
    rw [hc, List.cons_append] at hsuf
    injection hsuf with hk _
    subst hk
    cases tl with
    | nil => rfl
    | cons sp1 rest1 =>
      simp [u8Eq_eq_decide, hNotD, hNotF]

private theorem parseReaddirLine_valid (k : UInt8) (isDir : Bool) (sz name : List UInt8)
    (hk : (k = 68 ∧ isDir = true) ∨ (k = 70 ∧ isDir = false))
    (hszNe : sz ≠ []) (hszNoSp : ∀ b ∈ sz, b ≠ 32)
    (hnameNe : name ≠ []) (hnameNoCrLf : ∀ b ∈ name, b ≠ 10 ∧ b ≠ 13)
    (hNotDot : name ≠ [46]) (hNotDotDot : name ≠ [46, 46]) :
    parseReaddirLine (k :: 32 :: (sz ++ 32 :: name)) =
      some { isDir := isDir, name := name } := by
  have hclean :
      stripTrailCrLf (k :: 32 :: (sz ++ 32 :: name)) = k :: 32 :: (sz ++ 32 :: name) := by
    have heq : k :: 32 :: (sz ++ 32 :: name) = (k :: 32 :: sz ++ [32]) ++ name := by
      simp [List.append_assoc]
    rw [heq]
    exact stripTrailCrLf_of_suffix_noCrLf (k :: 32 :: sz ++ [32]) name hnameNe hnameNoCrLf
  have hsp : splitAtSpaceRev [] (sz ++ 32 :: name) = some (sz, name) := by
    simpa using (splitAtSpaceRev_spec [] sz name hszNoSp).symm
  have hnd1 : bytesEq name [46] = false := by
    cases h : bytesEq name [46] with
    | false => rfl
    | true => exact absurd ((bytesEq_iff name [46]).mp h) hNotDot
  have hnd2 : bytesEq name [46, 46] = false := by
    cases h : bytesEq name [46, 46] with
    | false => rfl
    | true => exact absurd ((bytesEq_iff name [46, 46]).mp h) hNotDotDot
  unfold parseReaddirLine
  rw [hclean]
  cases sz with
  | nil => exact absurd rfl hszNe
  | cons _ _ =>
    cases name with
    | nil => exact absurd rfl hnameNe
    | cons _ _ =>
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hsp, hnd1, hnd2, Bool.or_false]
      · simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          show (70 : UInt8) ≠ 68 by decide, decide_false, hsp, hnd1, hnd2, Bool.or_false]

/-- Exact roundtrip specification on valid directory `readdir` lines `"D <sz> <name>"`. -/
theorem parseReaddirLine_dir (sz name : List UInt8)
    (hszNe : sz ≠ []) (hszNoSp : ∀ b ∈ sz, b ≠ 32)
    (hnameNe : name ≠ []) (hnameNoCrLf : ∀ b ∈ name, b ≠ 10 ∧ b ≠ 13)
    (hNotDot : name ≠ [46]) (hNotDotDot : name ≠ [46, 46]) :
    parseReaddirLine (68 :: 32 :: (sz ++ 32 :: name)) =
      some { isDir := true, name := name } :=
  parseReaddirLine_valid 68 true sz name (Or.inl ⟨rfl, rfl⟩)
    hszNe hszNoSp hnameNe hnameNoCrLf hNotDot hNotDotDot

/-- Exact roundtrip specification on valid file `readdir` lines `"F <sz> <name>"`. -/
theorem parseReaddirLine_file (sz name : List UInt8)
    (hszNe : sz ≠ []) (hszNoSp : ∀ b ∈ sz, b ≠ 32)
    (hnameNe : name ≠ []) (hnameNoCrLf : ∀ b ∈ name, b ≠ 10 ∧ b ≠ 13)
    (hNotDot : name ≠ [46]) (hNotDotDot : name ≠ [46, 46]) :
    parseReaddirLine (70 :: 32 :: (sz ++ 32 :: name)) =
      some { isDir := false, name := name } :=
  parseReaddirLine_valid 70 false sz name (Or.inr ⟨rfl, rfl⟩)
    hszNe hszNoSp hnameNe hnameNoCrLf hNotDot hNotDotDot

/-- Defensively skips `"."` directory self-entries. -/
theorem parseReaddirLine_dot (k : UInt8) (sz : List UInt8)
    (hszNoSp : ∀ b ∈ sz, b ≠ 32) :
    parseReaddirLine (k :: 32 :: (sz ++ 32 :: [46])) = none := by
  have hclean :
      stripTrailCrLf (k :: 32 :: (sz ++ 32 :: [46])) = k :: 32 :: (sz ++ 32 :: [46]) := by
    have heq : k :: 32 :: (sz ++ 32 :: [46]) = (k :: 32 :: sz ++ [32]) ++ [46] := by
      simp [List.append_assoc]
    rw [heq]
    exact stripTrailCrLf_of_last_ne (k :: 32 :: sz ++ [32]) 46 (by decide) (by decide)
  have hsp : splitAtSpaceRev [] (sz ++ 32 :: [46]) = some (sz, [46]) := by
    simpa using (splitAtSpaceRev_spec [] sz [46] hszNoSp).symm
  unfold parseReaddirLine
  rw [hclean]
  by_cases hD : k = 68
  · subst hD
    simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp]
    cases sz with
    | nil => rfl
    | cons _ _ => simp [bytesEq, u8Eq_eq_decide]
  · by_cases hF : k = 70
    · subst hF
      simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (70 : UInt8) ≠ 68 by decide, decide_false, hsp]
      cases sz with
      | nil => rfl
      | cons _ _ => simp [bytesEq, u8Eq_eq_decide]
    · simp [u8Eq_eq_decide, hD, hF]

/-- Defensively skips `".."` parent-directory entries. -/
theorem parseReaddirLine_dotdot (k : UInt8) (sz : List UInt8)
    (hszNoSp : ∀ b ∈ sz, b ≠ 32) :
    parseReaddirLine (k :: 32 :: (sz ++ 32 :: [46, 46])) = none := by
  have hclean :
      stripTrailCrLf (k :: 32 :: (sz ++ 32 :: [46, 46])) = k :: 32 :: (sz ++ 32 :: [46, 46]) := by
    have heq : k :: 32 :: (sz ++ 32 :: [46, 46]) = (k :: 32 :: sz ++ [32, 46]) ++ [46] := by
      simp [List.append_assoc]
    rw [heq]
    exact stripTrailCrLf_of_last_ne (k :: 32 :: sz ++ [32, 46]) 46 (by decide) (by decide)
  have hsp : splitAtSpaceRev [] (sz ++ 32 :: [46, 46]) = some (sz, [46, 46]) := by
    simpa using (splitAtSpaceRev_spec [] sz [46, 46] hszNoSp).symm
  unfold parseReaddirLine
  rw [hclean]
  by_cases hD : k = 68
  · subst hD
    simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp]
    cases sz with
    | nil => rfl
    | cons _ _ => simp [bytesEq, u8Eq_eq_decide]
  · by_cases hF : k = 70
    · subst hF
      simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (70 : UInt8) ≠ 68 by decide, decide_false, hsp]
      cases sz with
      | nil => rfl
      | cons _ _ => simp [bytesEq, u8Eq_eq_decide]
    · simp [u8Eq_eq_decide, hD, hF]

/-- Empty payload parses to `[]`. -/
theorem parseReaddirPayload_nil : parseReaddirPayload [] = [] := rfl

/-- Joining an empty directory path with `name` yields `name`. -/
theorem joinRelPath_empty (name : List UInt8) :
    joinRelPath [] name = name := rfl

/-- Joining root `"."` (`[46]`) with `name` yields `name`. -/
theorem joinRelPath_dot (name : List UInt8) :
    joinRelPath [46] name = name := rfl

/-- Joining a non-empty, non-`"."` subdirectory path with `name` inserts `'/'` (`47`). -/
theorem joinRelPath_subdir (dir name : List UInt8)
    (hne : dir ≠ []) (hndot : dir ≠ [46]) :
    joinRelPath dir name = dir ++ [47] ++ name := by
  cases dir with
  | nil => exact absurd rfl hne
  | cons b rest =>
    have hneq : bytesEq (b :: rest) [46] = false := by
      cases h : bytesEq (b :: rest) [46] with
      | false => rfl
      | true => exact absurd ((bytesEq_iff (b :: rest) [46]).mp h) hndot
    simp [joinRelPath, hneq, listApp_eq]

/-- **Empty-needle completeness:** when `needle = []`, `entryMatches [] e = true` for every entry. -/
theorem findMatches_empty_needle (e : FindEntry) :
    entryMatches [] e = true :=
  listContains_nil e.name

/-- Exact substring specification for `entryMatches`. -/
theorem entryMatches_iff (needle : List UInt8) (e : FindEntry) :
    entryMatches needle e = true ↔ ∃ pre suf, e.name = pre ++ needle ++ suf :=
  listContains_iff needle e.name

private theorem insertFindEntryRev_length (x : FindEntry) (preRev ys : List FindEntry) :
    (insertFindEntryRev x preRev ys).length = preRev.length + ys.length + 1 := by
  induction ys generalizing preRev with
  | nil =>
    simp [insertFindEntryRev, revAcc_eq]
  | cons y ys ih =>
    unfold insertFindEntryRev
    split
    · simp [revAcc_eq]
      omega
    · rw [ih (y :: preRev)]
      simp
      omega

private theorem insertFindEntry_length (x : FindEntry) (xs : List FindEntry) :
    (insertFindEntry x xs).length = xs.length + 1 := by
  simpa [insertFindEntry] using insertFindEntryRev_length x [] xs

private theorem sortFindEntriesGo_length (acc es : List FindEntry) :
    (sortFindEntriesGo acc es).length = acc.length + es.length := by
  induction es generalizing acc with
  | nil => simp [sortFindEntriesGo]
  | cons x xs ih =>
    simp only [sortFindEntriesGo]
    rw [ih (insertFindEntry x acc), insertFindEntry_length]
    simp
    omega

/-- **Exact length preservation of `sortFindEntries`:** sorting never drops or duplicates entries. -/
theorem sortFindEntries_length (es : List FindEntry) :
    (sortFindEntries es).length = es.length := by
  simpa [sortFindEntries] using sortFindEntriesGo_length [] es

private theorem mem_insertFindEntryRev (e x : FindEntry) (preRev ys : List FindEntry) :
    e ∈ insertFindEntryRev x preRev ys ↔ e = x ∨ e ∈ preRev ∨ e ∈ ys := by
  induction ys generalizing preRev with
  | nil =>
    simp [insertFindEntryRev, revAcc_eq, or_comm]
  | cons y ys ih =>
    unfold insertFindEntryRev
    split
    · simp only [revAcc_eq, List.mem_append, List.mem_reverse, List.mem_cons]
      constructor
      · intro h
        rcases h with h1 | h2 | h3 | h4
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h4))
      · intro h
        rcases h with h1 | h2 | h3 | h4
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h4))
    · rw [ih (y :: preRev)]
      simp only [List.mem_cons]
      constructor
      · intro h
        rcases h with h1 | (h2 | h3) | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (Or.inr h4))
      · intro h
        rcases h with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl (Or.inr h2))
        · exact Or.inr (Or.inl (Or.inl h3))
        · exact Or.inr (Or.inr h4)

private theorem mem_sortFindEntriesGo (e : FindEntry) (acc es : List FindEntry) :
    e ∈ sortFindEntriesGo acc es ↔ e ∈ acc ∨ e ∈ es := by
  induction es generalizing acc with
  | nil => simp [sortFindEntriesGo]
  | cons x xs ih =>
    simp only [sortFindEntriesGo]
    rw [ih (insertFindEntry x acc)]
    unfold insertFindEntry
    rw [mem_insertFindEntryRev]
    simp only [List.not_mem_nil, false_or, List.mem_cons]
    constructor
    · intro h
      rcases h with (h1 | h2) | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr h3)
    · intro h
      rcases h with h1 | h2 | h3
      · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl h2)
      · exact Or.inr h3

/-- **Exact membership preservation of `sortFindEntries`:** sorting preserves the exact entry set. -/
theorem mem_sortFindEntries (e : FindEntry) (es : List FindEntry) :
    e ∈ sortFindEntries es ↔ e ∈ es := by
  simpa [sortFindEntries] using mem_sortFindEntriesGo e [] es

private theorem bytesLexLt_asymm (xs ys : List UInt8) :
    bytesLexLt xs ys = true → bytesLexLt ys xs = false := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => intro h; cases h
    | cons _ _ => intro _; rfl
  | cons a as ih =>
    cases ys with
    | nil => intro h; cases h
    | cons b bs =>
      unfold bytesLexLt
      have ha : a.toUInt64.toNat < 2 ^ 63 := by
        rw [UInt8.toNat_toUInt64]; have hlt : a.toNat < 256 := a.toBitVec.isLt; omega
      have hb : b.toUInt64.toNat < 2 ^ 63 := by
        rw [UInt8.toNat_toUInt64]; have hlt : b.toNat < 256 := b.toBitVec.isLt; omega
      by_cases hab : a = b
      · subst hab
        simp only [u8Eq_eq_decide, decide_true, ↓reduceIte]
        exact ih bs
      · have hba : b ≠ a := Ne.symm hab
        simp only [u8Eq_eq_decide, hab, hba, decide_false, Bool.false_eq_true, ↓reduceIte,
          u64Lt_eq_decide ha hb, u64Lt_eq_decide hb ha, UInt8.toNat_toUInt64]
        intro hlt
        have hltNat : a.toNat < b.toNat := of_decide_eq_true hlt
        exact decide_eq_false (by omega)

private theorem bytesLexLt_neg_trans (xs ys zs : List UInt8) :
    bytesLexLt xs ys = false → bytesLexLt ys zs = false → bytesLexLt xs zs = false := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => intro _ h2; exact h2
    | cons _ _ => intro h1; cases h1
  | cons a as ih =>
    cases ys with
    | nil =>
      cases zs with
      | nil => intro _ _; rfl
      | cons _ _ => intro _ h2; cases h2
    | cons b bs =>
      cases zs with
      | nil => intro _ _; rfl
      | cons c cs =>
        unfold bytesLexLt
        have ha : a.toUInt64.toNat < 2 ^ 63 := by
          rw [UInt8.toNat_toUInt64]; have hlt : a.toNat < 256 := a.toBitVec.isLt; omega
        have hb : b.toUInt64.toNat < 2 ^ 63 := by
          rw [UInt8.toNat_toUInt64]; have hlt : b.toNat < 256 := b.toBitVec.isLt; omega
        have hc : c.toUInt64.toNat < 2 ^ 63 := by
          rw [UInt8.toNat_toUInt64]; have hlt : c.toNat < 256 := c.toBitVec.isLt; omega
        by_cases hab : a = b
        · subst hab
          simp only [u8Eq_eq_decide, decide_true, ↓reduceIte]
          by_cases hbc : a = c
          · subst hbc
            simp only [decide_true, ↓reduceIte]
            exact ih bs cs
          · simp only [hbc, decide_false, Bool.false_eq_true, ↓reduceIte]
            intro _ h2; exact h2
        · by_cases hbc : b = c
          · subst hbc
            simp only [u8Eq_eq_decide, hab, decide_false, Bool.false_eq_true, ↓reduceIte,
              decide_true]
            intro h1 _; exact h1
          · simp only [u8Eq_eq_decide, hab, hbc, decide_false, Bool.false_eq_true, ↓reduceIte,
              u64Lt_eq_decide ha hb, u64Lt_eq_decide hb hc, UInt8.toNat_toUInt64]
            intro h1 h2
            have h1' : ¬ a.toNat < b.toNat := of_decide_eq_false h1
            have h2' : ¬ b.toNat < c.toNat := of_decide_eq_false h2
            have hne1 : a.toNat ≠ b.toNat := fun h => hab (UInt8.toNat_inj.mp h)
            have hne2 : b.toNat ≠ c.toNat := fun h => hbc (UInt8.toNat_inj.mp h)
            have hgt : c.toNat < a.toNat := by omega
            have hac : a ≠ c := fun h => by subst h; omega
            simp only [hac, decide_false, Bool.false_eq_true, ↓reduceIte,
              u64Lt_eq_decide ha hc, UInt8.toNat_toUInt64]
            exact decide_eq_false (by omega)

/-- Strict asymmetry of `findEntryLt`. -/
theorem findEntryLt_asymm (a b : FindEntry) :
    findEntryLt a b = true → findEntryLt b a = false := by
  unfold findEntryLt
  cases a.isDir <;> cases b.isDir
  · exact bytesLexLt_asymm a.name b.name
  · intro h; cases h
  · intro _; rfl
  · exact bytesLexLt_asymm a.name b.name

private theorem findEntryLt_neg_trans (a b c : FindEntry) :
    findEntryLt a b = false → findEntryLt b c = false → findEntryLt a c = false := by
  unfold findEntryLt
  cases a.isDir <;> cases b.isDir <;> cases c.isDir
  · exact bytesLexLt_neg_trans a.name b.name c.name
  · intro _ _; rfl
  · intro _ h2; cases h2
  · intro _ _; rfl
  · intro h1 _; cases h1
  · intro h1 _; cases h1
  · intro _ h2; cases h2
  · exact bytesLexLt_neg_trans a.name b.name c.name

private theorem insertFindEntryRev_pairwise (x : FindEntry) (preRev ys : List FindEntry)
    (hSorted : List.Pairwise (fun a b => findEntryLt b a = false) (preRev.reverse ++ ys))
    (hPre : ∀ p ∈ preRev, findEntryLt x p = false) :
    List.Pairwise (fun a b => findEntryLt b a = false) (insertFindEntryRev x preRev ys) := by
  induction ys generalizing preRev with
  | nil =>
    simp only [insertFindEntryRev, revAcc_eq, List.append_nil] at hSorted ⊢
    rw [List.pairwise_append]
    refine ⟨hSorted, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_reverse] at ha
    rw [List.mem_singleton] at hb
    subst hb
    exact hPre a ha
  | cons y ys ih =>
    unfold insertFindEntryRev
    by_cases hxy : findEntryLt x y = true
    · simp only [hxy, ↓reduceIte, revAcc_eq]
      rw [List.pairwise_append] at hSorted ⊢
      rcases hSorted with ⟨hP, hY, hPY⟩
      refine ⟨hP, ?_, ?_⟩
      · rw [List.pairwise_cons] at hY ⊢
        rcases hY with ⟨hYrel, hYs⟩
        refine ⟨?_, List.pairwise_cons.mpr ⟨hYrel, hYs⟩⟩
        intro z hz
        cases hz with
        | head => exact findEntryLt_asymm x y hxy
        | tail _ hzm =>
          exact findEntryLt_neg_trans z y x (hYrel z hzm) (findEntryLt_asymm x y hxy)
      · intro a ha b hb
        rw [List.mem_reverse] at ha
        cases hb with
        | head => exact hPre a ha
        | tail _ hbm => exact hPY a (List.mem_reverse.mpr ha) b hbm
    · simp only [hxy]
      have hxyF : findEntryLt x y = false := Bool.eq_false_iff.mpr hxy
      apply ih (y :: preRev)
      · simpa [List.reverse_cons, List.append_assoc] using hSorted
      · intro p hp
        cases hp with
        | head => exact hxyF
        | tail _ hpm => exact hPre p hpm

private theorem sortFindEntriesGo_pairwise (acc es : List FindEntry)
    (hAcc : List.Pairwise (fun a b => findEntryLt b a = false) acc) :
    List.Pairwise (fun a b => findEntryLt b a = false) (sortFindEntriesGo acc es) := by
  induction es generalizing acc with
  | nil => exact hAcc
  | cons x xs ih =>
    apply ih
    exact insertFindEntryRev_pairwise x [] acc hAcc (fun _ h => nomatch h)

/-- **Deterministic sorting soundness of `sortFindEntries`:** output entries are pairwise
ordered under `findEntryLt` (directories before files, ascending `bytesLexLt` on `name`). -/
theorem sortFindEntries_sorted (es : List FindEntry) :
    List.Pairwise (fun a b => findEntryLt b a = false) (sortFindEntries es) :=
  sortFindEntriesGo_pairwise [] es List.Pairwise.nil

/-- Sorting `[]` yields `[]`. -/
theorem sortFindEntries_nil : sortFindEntries [] = [] := rfl

private theorem expandEntriesRev_no_scanDir (needle : List UInt8) (childDepth : UInt64)
    (dirPath : List UInt8) (accRev : List FindWork) (entries : List FindEntry)
    (hacc : ∀ w ∈ accRev, ∀ d p, w ≠ FindWork.scanDir d p) :
    ∀ w ∈ expandEntriesRev needle childDepth false dirPath accRev entries,
      ∀ d p, w ≠ FindWork.scanDir d p := by
  induction entries generalizing accRev with
  | nil => exact hacc
  | cons e rest ih =>
    unfold expandEntriesRev
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    apply ih
    intro w hw d p
    by_cases hm : entryMatches needle e = true
    · simp only [hm, ↓reduceIte] at hw
      cases hw with
      | head => intro h; cases h
      | tail _ hmem => exact hacc w hmem d p
    · simp only [hm] at hw
      exact hacc w hw d p

/-- **Depth-cap guarantee:** at `depth = maxFindDepth`, `prependDirWork` enqueues zero new
`FindWork.scanDir` items (preventing descent past `maxFindDepth`). -/
theorem prependDirWork_depthCap (needle dirPath : List UInt8) (dirsVisited : UInt64)
    (entries : List FindEntry) (work : List FindWork)
    (hwork : ∀ w ∈ work, ∀ d p, w ≠ FindWork.scanDir d p) :
    ∀ w ∈ prependDirWork needle maxFindDepth dirsVisited dirPath entries work,
      ∀ d p, w ≠ FindWork.scanDir d p := by
  dsimp only [prependDirWork]
  have hlt : u64Lt maxFindDepth maxFindDepth = false := by
    rw [u64Lt_eq_decide (by decide) (by decide)]
    decide
  rw [hlt, Bool.false_and, revAcc_eq]
  intro w hw d p
  rw [List.mem_append, List.mem_reverse] at hw
  rcases hw with h1 | h2
  · exact expandEntriesRev_no_scanDir needle (maxFindDepth + 1) dirPath [] entries
      (fun _ h => nomatch h) w h1 d p
  · exact hwork w h2 d p

private theorem nextActionableWork_visitCap_no_scanDir (work : List FindWork) :
    ∀ d p rest, nextActionableWork maxFindDirs work ≠ FindWork.scanDir d p :: rest := by
  have hlt : u64Lt maxFindDirs maxFindDirs = false := by
    rw [u64Lt_eq_decide (by decide) (by decide)]
    decide
  induction work with
  | nil =>
    intro d p rest h
    cases h
  | cons item tail ih =>
    intro d p rest h
    unfold nextActionableWork at h
    cases item with
    | emitMatch _ _ => cases h
    | scanDir _ _ =>
      simp only [hlt, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      exact ih d p rest h

private theorem nextActionableWork_scanDir_inv (dirsVisited : UInt64)
    (work : List FindWork) (depth : UInt64) (relPath : List UInt8) (rest : List FindWork)
    (h : nextActionableWork dirsVisited work = FindWork.scanDir depth relPath :: rest) :
    pathBytesExceed maxFindPathBytes relPath = false ∧ isSafeSubdirPath relPath = true := by
  induction work with
  | nil =>
    simp [nextActionableWork] at h
  | cons item tail ih =>
    unfold nextActionableWork at h
    cases item with
    | emitMatch _ _ => cases h
    | scanDir d p =>
      cases hc : (u64Lt dirsVisited maxFindDirs &&
          !pathBytesExceed maxFindPathBytes p &&
          isSafeSubdirPath p) with
      | true =>
        simp only [hc, ↓reduceIte, List.cons.injEq, FindWork.scanDir.injEq] at h
        rcases h with ⟨⟨_, rfl⟩, _⟩
        have h12 := (Bool.and_eq_true _ _).mp hc
        have hnot : (!pathBytesExceed maxFindPathBytes p) = true := ((Bool.and_eq_true _ _).mp h12.1).2
        refine ⟨?_, h12.2⟩
        cases hp : pathBytesExceed maxFindPathBytes p with
        | false => rfl
        | true => simp [hp] at hnot
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        exact ih h

private theorem emitLine_consoleWrite_bounded (bytes needle : List UInt8)
    (dirsVisited matchCount : UInt64) (work : List FindWork)
    (text : String) (next : FindState)
    (h : emitLine bytes needle dirsVisited matchCount work =
      ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold emitLine at h
  injection h with htext _
  subst htext
  rw [strOfBytes_size]
  exact splitBytesSlice_fst_length_le maxChunkBytes bytes

private theorem stepWork_consoleWrite_bounded (needle : List UInt8)
    (dirsVisited matchCount : UInt64) (work : List FindWork)
    (text : String) (next : FindState)
    (h : stepWork needle dirsVisited matchCount work =
      ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold stepWork at h
  cases hnext : nextActionableWork dirsVisited work with
  | nil =>
    rw [hnext] at h
    cases h
  | cons item rest =>
    rw [hnext] at h
    cases item with
    | emitMatch relPath isDir =>
      exact emitLine_consoleWrite_bounded _ needle dirsVisited (matchCount + 1) rest text next h
    | scanDir _ _ => cases h

/-- **Bounded `consoleWrite` invariant on the executed `runFsFindDyn`:** every
`ConsoleFsStep.consoleWrite text next` emitted by `runFsFindDyn` (across all states and
events, including oversized matching filenames) satisfies
`text.toByteArray.size ≤ maxChunkBytes.toNat` (4,093 bytes), unconditionally preventing both
`IxCC` class-58 slab OOM and `tender.c`'s 8,192B buffer truncation. -/
theorem runFsFindDyn_consoleWrite_bounded (st : FindState) (ev : ConsoleFsEvent)
    (text : String) (next : FindState)
    (h : runFsFindDyn st ev = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg _ =>
      cases cfg <;> simp [runFsFindDyn] at h
    | _ => simp [runFsFindDyn] at h
  | waitSend needle depth isRoot dirPath dirsVisited matchCount work =>
    cases ev <;> simp [runFsFindDyn] at h
  | waitReaddir needle depth isRoot dirPath dirsVisited matchCount work =>
    cases ev with
    | okReply rep _ =>
      cases rep with
      | okBytes _ _ data =>
        dsimp only [runFsFindDyn] at h
        exact stepWork_consoleWrite_bounded needle dirsVisited matchCount _ text next h
      | err e =>
        dsimp only [runFsFindDyn] at h
        cases isRoot <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · exact stepWork_consoleWrite_bounded needle dirsVisited matchCount work text next h
        · cases h
      | _ => simp [runFsFindDyn] at h
    | _ => simp [runFsFindDyn] at h
  | afterWrite pending needle dirsVisited matchCount work =>
    cases ev with
    | okWord _ =>
      dsimp only [runFsFindDyn] at h
      cases pending with
      | nil =>
        exact stepWork_consoleWrite_bounded needle dirsVisited matchCount work text next h
      | cons b rest =>
        exact emitLine_consoleWrite_bounded (b :: rest) needle dirsVisited matchCount work text next h
    | _ => simp [runFsFindDyn] at h
  | done code =>
    simp [runFsFindDyn] at h

private theorem stepWork_readdir_path_bounded (needle : List UInt8)
    (dirsVisited matchCount : UInt64) (work : List FindWork)
    (ch : UInt64) (path : String) (next : FindState)
    (h : stepWork needle dirsVisited matchCount work =
      ConsoleFsStep.sendFrozen ch (FsReq.readdir path) next) :
    path.toByteArray.size ≤ maxFindPathBytes.toNat := by
  unfold stepWork at h
  cases hnext : nextActionableWork dirsVisited work with
  | nil =>
    rw [hnext] at h
    cases h
  | cons item rest =>
    rw [hnext] at h
    cases item with
    | emitMatch relPath isDir =>
      simp [emitLine] at h
    | scanDir depth relPath =>
      dsimp only [DirCap.readdirReq] at h
      injection h with _ hreq _
      injection hreq with hpath
      subst hpath
      rw [strOfBytes_size]
      have hok := (nextActionableWork_scanDir_inv dirsVisited work depth relPath rest hnext).1
      exact (pathBytesExceed_false_iff maxFindPathBytes relPath).mp hok

/-- **Bounded `readdir` path invariant on the executed `runFsFindDyn`:** every
`FsReq.readdir path` issued by `runFsFindDyn` (root `"."` or any subdirectory, across all
states and events) satisfies `path.toByteArray.size ≤ maxFindPathBytes.toNat` (`255` bytes). -/
theorem runFsFindDyn_readdir_path_bounded (st : FindState) (ev : ConsoleFsEvent)
    (ch : UInt64) (path : String) (next : FindState)
    (h : runFsFindDyn st ev = ConsoleFsStep.sendFrozen ch (FsReq.readdir path) next) :
    path.toByteArray.size ≤ maxFindPathBytes.toNat := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg _ =>
      cases cfg with
      | pattern substr =>
        dsimp only [runFsFindDyn, DirCap.readdirReq] at h
        injection h with _ hreq _
        injection hreq with hpath
        subst hpath
        decide
      | file _ => simp [runFsFindDyn] at h
      | pair _ _ => simp [runFsFindDyn] at h
    | _ => simp [runFsFindDyn] at h
  | waitSend needle depth isRoot dirPath dirsVisited matchCount work =>
    cases ev <;> simp [runFsFindDyn] at h
  | waitReaddir needle depth isRoot dirPath dirsVisited matchCount work =>
    cases ev with
    | okReply rep _ =>
      cases rep with
      | okBytes _ _ data =>
        dsimp only [runFsFindDyn] at h
        exact stepWork_readdir_path_bounded needle dirsVisited matchCount _ ch path next h
      | err e =>
        dsimp only [runFsFindDyn] at h
        cases isRoot <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · exact stepWork_readdir_path_bounded needle dirsVisited matchCount work ch path next h
        · cases h
      | _ => simp [runFsFindDyn] at h
    | _ => simp [runFsFindDyn] at h
  | afterWrite pending needle dirsVisited matchCount work =>
    cases ev with
    | okWord _ =>
      dsimp only [runFsFindDyn] at h
      cases pending with
      | nil =>
        exact stepWork_readdir_path_bounded needle dirsVisited matchCount work ch path next h
      | cons b rest =>
        simp [emitLine] at h
    | _ => simp [runFsFindDyn] at h
  | done code =>
    simp [runFsFindDyn] at h

private theorem stepWork_readdir_path_safe (needle : List UInt8)
    (dirsVisited matchCount : UInt64) (work : List FindWork)
    (ch : UInt64) (path : String) (next : FindState)
    (h : stepWork needle dirsVisited matchCount work =
      ConsoleFsStep.sendFrozen ch (FsReq.readdir path) next) :
    ∀ b ∈ path.toByteArray.data.toList, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92 := by
  unfold stepWork at h
  cases hnext : nextActionableWork dirsVisited work with
  | nil =>
    rw [hnext] at h
    cases h
  | cons item rest =>
    rw [hnext] at h
    cases item with
    | emitMatch relPath isDir =>
      simp [emitLine] at h
    | scanDir depth relPath =>
      dsimp only [DirCap.readdirReq] at h
      injection h with _ hreq _
      injection hreq with hpath
      subst hpath
      have hsafe := (nextActionableWork_scanDir_inv dirsVisited work depth relPath rest hnext).2
      rw [strOfBytes_lossless_of_safe relPath hsafe]
      exact (isSafeSubdirPath_true_iff relPath).mp hsafe

/-- **Lossless safe-path non-aliasing invariant on the executed `runFsFindDyn`:** every
`FsReq.readdir path` emitted by `runFsFindDyn` (root `"."` or any subdirectory, across all
states and events) consists exclusively of printable ASCII bytes excluding backslash
(`32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92`, hence `0 < b.toNat ∧ b.toNat < 128`), ruling out
both non-ASCII `'?'`-aliasing and C NUL truncation unconditionally. -/
theorem runFsFindDyn_readdir_path_safe (st : FindState) (ev : ConsoleFsEvent)
    (ch : UInt64) (path : String) (next : FindState)
    (h : runFsFindDyn st ev = ConsoleFsStep.sendFrozen ch (FsReq.readdir path) next) :
    ∀ b ∈ path.toByteArray.data.toList, 32 ≤ b.toNat ∧ b.toNat < 127 ∧ b ≠ 92 := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg _ =>
      cases cfg with
      | pattern substr =>
        dsimp only [runFsFindDyn, DirCap.readdirReq] at h
        injection h with _ hreq _
        injection hreq with hpath
        subst hpath
        intro b hb
        have hdot : (".").toByteArray.data.toList = [46] := by decide
        rw [hdot, List.mem_singleton] at hb
        subst hb
        decide
      | file _ => simp [runFsFindDyn] at h
      | pair _ _ => simp [runFsFindDyn] at h
    | _ => simp [runFsFindDyn] at h
  | waitSend needle depth isRoot dirPath dirsVisited matchCount work =>
    cases ev <;> simp [runFsFindDyn] at h
  | waitReaddir needle depth isRoot dirPath dirsVisited matchCount work =>
    cases ev with
    | okReply rep _ =>
      cases rep with
      | okBytes _ _ data =>
        dsimp only [runFsFindDyn] at h
        exact stepWork_readdir_path_safe needle dirsVisited matchCount _ ch path next h
      | err e =>
        dsimp only [runFsFindDyn] at h
        cases isRoot <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · exact stepWork_readdir_path_safe needle dirsVisited matchCount work ch path next h
        · cases h
      | _ => simp [runFsFindDyn] at h
    | _ => simp [runFsFindDyn] at h
  | afterWrite pending needle dirsVisited matchCount work =>
    cases ev with
    | okWord _ =>
      dsimp only [runFsFindDyn] at h
      cases pending with
      | nil =>
        exact stepWork_readdir_path_safe needle dirsVisited matchCount work ch path next h
      | cons b rest =>
        simp [emitLine] at h
    | _ => simp [runFsFindDyn] at h
  | done code =>
    simp [runFsFindDyn] at h

/-- **Visit-cap guarantee on the executed `runFsFindDyn`:** once `dirsVisited = maxFindDirs`,
continuing work after a `consoleWrite` never issues another `ConsoleFsStep.sendFrozen` RPC. -/
theorem runFsFindDyn_visitCap_no_send (needle : List UInt8) (matchCount w ch : UInt64)
    (work : List FindWork) (req : FsReq) (next : FindState) :
    runFsFindDyn (FindState.afterWrite [] needle maxFindDirs matchCount work)
      (ConsoleFsEvent.okWord w) ≠ ConsoleFsStep.sendFrozen ch req next := by
  intro h
  dsimp only [runFsFindDyn, stepWork] at h
  cases hnext : nextActionableWork maxFindDirs work with
  | nil =>
    rw [hnext] at h
    cases h
  | cons item rest =>
    rw [hnext] at h
    cases item with
    | emitMatch _ _ =>
      simp [emitLine] at h
    | scanDir d p =>
      exact nextActionableWork_visitCap_no_scanDir work d p rest hnext

/-- **Fail-closed startup:** `runFsFindDyn` rejects any non-`okCfg` or non-`StreamConfig.pattern`
startup event immediately with `ConsoleFsStep.exit errInval` (`22`) and zero FS RPCs. -/
theorem runFsFindDyn_rejects_bad_cfg (ev : ConsoleFsEvent)
    (hBad : ∀ substr info, ev ≠ ConsoleFsEvent.okCfg (StreamConfig.pattern substr) info) :
    runFsFindDyn FindState.init ev = ConsoleFsStep.exit errInval := by
  cases ev with
  | init => rfl
  | okWord _ => rfl
  | okObj _ _ => rfl
  | err _ => rfl
  | okReply _ _ => rfl
  | okCfg cfg info =>
    cases cfg with
    | file _ => rfl
    | pattern substr => exact absurd rfl (hBad substr info)
    | pair _ _ => rfl

/-- **Root error fail-closed propagation:** if root `"."` fails with `FsResp.err e`,
`runFsFindDyn` emits no stdout, logs `tag=709 v0=e v1=0` into `FindState.done e`, and exits
`e` on the next step. -/
theorem runFsFindDyn_root_err_fails_closed
    (needle dirPath : List UInt8) (depth dirsVisited matchCount e info : UInt64)
    (work : List FindWork) (evAfterLog : ConsoleFsEvent) :
    runFsFindDyn (FindState.waitReaddir needle depth true dirPath dirsVisited matchCount work)
      (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (FindState.done e) ∧
    runFsFindDyn (FindState.done e) evAfterLog = ConsoleFsStep.exit e :=
  ⟨rfl, rfl⟩

end IxOS.Util.Find
