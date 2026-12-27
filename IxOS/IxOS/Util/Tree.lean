import IxOS.Util.Common

/-!
# `IxOS.Util.Tree` — Pure-Ix Capability-Scoped Recursive Directory Tree Discovery (`ix-tree`)

Capability-scoped, read-only recursive directory tree discovery utility (`capFsActor`,
`ch0 = DirCap.reqChan` (`FsReq`), `ch1 = DirCap.respChan` (`FsResp`), `ch2 = doneChan` (`Nat`))
that traverses an attenuated `DirCap` (host `--ro`/`--rw` mount or in-memory `--mock` MockFS)
via deterministic pre-order DFS and prints a clean indented directory tree to stdout via
`ConsoleFsStep.consoleWrite` (`tag 11`).

## Design & Machine-Checked Guarantees
- **Zero ambient authority & O(1) `PF_R` arenas:** All directory queries go through `ch0`/`ch1`
  (`DirCap.readdirReq`), parsing each `FsResp.okBytes` payload immediately into owned `List WorkItem`
  cells so `tender.c` reclaims every consumed `PF_R` `FsResp` arena at the next `recv 1` boundary.
- **Bounded DFS termination & slab safety:**
  - `maxTreeDepth = 16`: limits directory descent depth (entries at depth `16` are displayed
    without further `readdir` expansion).
  - `maxTreeDirs = 128`: caps total `readdir` RPCs across the entire traversal (including root)
    so huge host trees can never hang or exhaust slabs.
  - `maxTreePathBytes = 249`: refuses oversized or unsafe relative paths via wrap-free
    `pathBytesExceed` + `validRelPathBytes` before `sendFrozen` so `FsReq.readdir` always
    fits strictly `< 250` bytes (matching `linux_fs_sip`) with lossless ASCII `strOfBytes`
    roundtrip (`runFsTree_readdir_path_bounded`, `runFsTree_readdir_path_safe`).
  - `validChildNameAscii` validates every `readdir` child name (rejecting non-ASCII `≥ 128`,
    control bytes `< 32` including trailing `\r` (`13`), `\n`, NUL, DEL `127`, `\`, `/`,
    `.`, `..`) with lossless `strOfBytes` roundtrip (`parseReaddirLine_ascii`).
  - Every `consoleWrite` passes through `Common.splitBytesSlice maxChunkBytes`, guaranteeing
    `text.toByteArray.size ≤ maxChunkBytes.toNat` (4,093B) unconditionally.
- **Deterministic output across filesystems:** `sortTreeEntries` performs a tail-recursive
  O(1)-stack insertion sort (directories before files, ascending lexicographical byte order on
  `name`), ensuring reproducible tree output across ext4, tmpfs, btrfs, and MockFS.
- **Zero-`NatLib`, `Init`-only pure Lean 4:** Uses branchless `IxOS.Fs.{u8Eq, u64Eq, u64Lt}`,
  tail-recursive `IxOS.Util.{revAcc, listApp, listLenU64, bytesEq, u64ToDecBytes, strOfBytes}`,
  zero `sorry`/`axiom`/`native_decide`/`bv_decide`/`partial`/`unsafe`.
-/

set_option autoImplicit false

namespace IxOS.Util.Tree

open IxOS.Fs
open IxOS.Stream
open IxOS.Util

/-! ## 1. Traversal Caps & Data Types -/

/-- Maximum recursive directory depth (`0..15` scanned, depth `16` entries printed without descent). -/
def maxTreeDepth : UInt64 := 16

/-- Maximum total `readdir` RPCs (including root `"."`) permitted in a single `ix-tree` run. -/
def maxTreeDirs : UInt64 := 128

/-- Maximum relative path byte length sent in a `DirCap.readdirReq` (`249` bytes, strictly
`< 250` matching `linux_fs_sip`'s `rlen >= 250` guard). -/
def maxTreePathBytes : UInt64 := maxSafeFsPathBytes

/-- Parsed directory entry from an `FsReq.readdir` response line `"<F|D> <size> <name>"`. -/
structure TreeEntry where
  isDir     : Bool
  sizeBytes : List UInt8
  name      : List UInt8
  deriving BEq, Repr

/-- Pre-order DFS worklist item. -/
inductive WorkItem where
  | printEntry (depth : UInt64) (entry : TreeEntry)
  | scanDir    (depth : UInt64) (relPath : List UInt8)

/-- Continuation executed once a bounded `consoleWrite` slice sequence finishes draining. -/
inductive WriteCont where
  | continueWork (dirsVisited dirCount fileCount : UInt64) (work : List WorkItem)
  | finishLog    (dirCount fileCount : UInt64)

/-- State machine for `runFsTree` (`init` MUST remain nullary constructor 0 / tag 0). -/
inductive TreeState where
  | init
  | waitSend    (depth : UInt64) (isRoot : Bool) (dirPath : List UInt8)
                (dirsVisited dirCount fileCount : UInt64) (work : List WorkItem)
  | waitReaddir (depth : UInt64) (isRoot : Bool) (dirPath : List UInt8)
                (dirsVisited dirCount fileCount : UInt64) (work : List WorkItem)
  | afterWrite  (pending : List UInt8) (cont : WriteCont)
  | done        (code : UInt64)

/-! ## 2. Pure `IxCC`-Safe `readdir` Parser, Sorter, Path Joiner, Formatter & Slicer -/

/-- Tail-recursive, structurally recursive O(`cap`) check returning `true` iff
`bs.length > cap.toNat` (zero `NatLib`, zero `UInt64` wraparound). -/
def pathBytesExceed (cap : UInt64) : List UInt8 → Bool
  | [] => false
  | _ :: rest =>
    if u64Eq cap 0 then true
    else pathBytesExceed (cap - 1) rest

private def splitAtSpaceRev (acc : List UInt8) :
    List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if u8Eq b 32 then some (revAcc [] acc, rest)
    else splitAtSpaceRev (b :: acc) rest

/-- Parse a single `\n`-delimited `FsReq.readdir` line `"<F|D> <size> <name>"`.
Does NOT strip trailing `\r` (`13`) because `tender.c` formats `readdir` entries with `\n` only.
Fails closed (`none`) on empty lines, unknown kind bytes (anything other than `'D'` = 68 or
`'F'` = 70), missing spaces, empty size or name fields, `"."` / `".."` entries, and any name
failing `IxOS.Util.validChildNameAscii` (rejecting trailing `\r`, control bytes `< 32`/NUL,
DEL `127`, non-ASCII `≥ 128`, `/`, and `\`, eliminating `'?'` path aliasing). -/
def parseReaddirLine (line : List UInt8) : Option TreeEntry :=
  match line with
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
            if !validChildNameAscii nameBytes then none
            else some { isDir := isDir, sizeBytes := szBytes, name := nameBytes }
  | _ => none

private def parseReaddirPayloadGo (curRev : List UInt8) (acc : List TreeEntry) :
    List UInt8 → List TreeEntry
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
def parseReaddirPayload (bs : List UInt8) : List TreeEntry :=
  parseReaddirPayloadGo [] [] bs

/-- Tail-recursive lexicographical strict `<` on `List UInt8` using branchless `u8Eq`/`u64Lt`. -/
def bytesLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if u8Eq a b then bytesLt as bs
    else u64Lt a.toUInt64 b.toUInt64

/-- Deterministic entry ordering: directories before files, then ascending byte order on `name`. -/
def treeEntryLt (a b : TreeEntry) : Bool :=
  match a.isDir, b.isDir with
  | true, false => true
  | false, true => false
  | _, _ => bytesLt a.name b.name

private def insertTreeEntryRev (x : TreeEntry) (preRev : List TreeEntry) :
    List TreeEntry → List TreeEntry
  | [] => revAcc [x] preRev
  | y :: ys =>
    if treeEntryLt x y then revAcc (x :: y :: ys) preRev
    else insertTreeEntryRev x (y :: preRev) ys

/-- Tail-recursive O(1)-stack insertion of `x` into a sorted `List TreeEntry`. -/
def insertTreeEntry (x : TreeEntry) (xs : List TreeEntry) : List TreeEntry :=
  insertTreeEntryRev x [] xs

private def sortTreeEntriesGo (acc : List TreeEntry) : List TreeEntry → List TreeEntry
  | [] => acc
  | x :: xs => sortTreeEntriesGo (insertTreeEntry x acc) xs

/-- Tail-recursive O(1)-stack deterministic insertion sort on `List TreeEntry`
(directories first, then files; ascending lexicographical byte order on `name`). -/
def sortTreeEntries (es : List TreeEntry) : List TreeEntry :=
  sortTreeEntriesGo [] es

/-- Join a relative directory path and child entry name (`""` or `"."` collapses to `name`;
otherwise `dir ++ "/" ++ name`). -/
def joinRelPath (dir name : List UInt8) : List UInt8 :=
  match dir with
  | [] => name
  | _ :: _ =>
    if bytesEq dir [46] then name
    else listApp dir (47 :: name)

private def indentSpacesGo (fuel rem : UInt64) (acc : List UInt8) : List UInt8 :=
  if h : u64Eq fuel 0 then acc
  else if u64Eq rem 0 then acc
  else indentSpacesGo (fuel - 1) (rem - 1) (32 :: 32 :: acc)
termination_by fuel.toNat
decreasing_by
  apply u64_sub_one_lt
  cases h0 : fuel.toNat with
  | zero =>
    have hf0 : fuel = 0 := UInt64.toNat_inj.mp h0
    subst hf0
    exact absurd (by decide : u64Eq 0 0 = true) h
  | succ _ => omega

/-- Build `2 * min(depth, maxTreeDepth)` ASCII space bytes (tail-recursive, O(1) bounded work). -/
def indentSpaces (depth : UInt64) : List UInt8 :=
  indentSpacesGo maxTreeDepth depth []

/-- Format one indented tree entry line:
- Directory: `"<2*depth spaces>+- <name>/\n"`
- File:      `"<2*depth spaces>+- <name> (<size>B)\n"` -/
def formatTreeLine (depth : UInt64) (e : TreeEntry) : List UInt8 :=
  let ind := indentSpaces depth
  let body :=
    if e.isDir then
      listApp e.name [47, 10]
    else
      listApp e.name (32 :: 40 :: listApp e.sizeBytes [66, 41, 10])
  listApp ind (43 :: 45 :: 32 :: body)

/-- Format an indented subdirectory error line: `"<2*depth spaces>[err <errno>]\n"`. -/
def formatErrLine (depth errCode : UInt64) : List UInt8 :=
  let ind := indentSpaces depth
  listApp ind (91 :: 101 :: 114 :: 114 :: 32 :: listApp (u64ToDecBytes errCode) [93, 10])

/-- Format the final summary line: `"<dirs> dirs, <files> files\n"`. -/
def formatSummaryLine (dirs files : UInt64) : List UInt8 :=
  listApp (u64ToDecBytes dirs)
    (listApp [32, 100, 105, 114, 115, 44, 32]
      (listApp (u64ToDecBytes files) [32, 102, 105, 108, 101, 115, 10]))

/-- Tail-recursive, structurally recursive O(1)-stack byte-list slicer (zero `NatLib`):
delegates directly to `IxOS.Util.splitBytesSlice`, splitting `bs` into `(hd, tl)` with
`hd ++ tl = bs` and `hd.length ≤ cap.toNat`. -/
def splitSlice (cap : UInt64) (bs : List UInt8) : List UInt8 × List UInt8 :=
  splitBytesSlice cap bs

/-! ## 3. Bounded Pre-Order DFS Worklist & `runFsTree` Actor Driver (`ix-tree`) -/

private def expandEntriesRev (childDepth : UInt64) (canDescend : Bool)
    (dirPath : List UInt8) (accRev : List WorkItem) :
    List TreeEntry → List WorkItem
  | [] => accRev
  | e :: rest =>
    let acc1 := WorkItem.printEntry childDepth e :: accRev
    let acc2 :=
      if e.isDir && canDescend then
        WorkItem.scanDir childDepth (joinRelPath dirPath e.name) :: acc1
      else acc1
    expandEntriesRev childDepth canDescend dirPath acc2 rest

/-- Prepend sorted directory entries onto `work` in pre-order DFS order (tail-recursive).
Only pushes `WorkItem.scanDir` when `e.isDir = true` and `depth + 1 < maxTreeDepth`. -/
def prependDirWork (depth : UInt64) (dirPath : List UInt8)
    (entries : List TreeEntry) (work : List WorkItem) : List WorkItem :=
  let childDepth := depth + 1
  let canDescend := u64Lt childDepth maxTreeDepth
  revAcc work (expandEntriesRev childDepth canDescend dirPath [] entries)

private def nextActionableWork (dirsVisited : UInt64) : List WorkItem → List WorkItem
  | [] => []
  | item :: rest =>
    match item with
    | WorkItem.scanDir _ _ =>
      if u64Lt dirsVisited maxTreeDirs then item :: rest
      else nextActionableWork dirsVisited rest
    | WorkItem.printEntry _ _ => item :: rest

private def emitLine (bytes : List UInt8) (cont : WriteCont) : ConsoleFsStep TreeState :=
  let (head, tail) := splitSlice maxChunkBytes bytes
  ConsoleFsStep.consoleWrite (strOfBytes head) (TreeState.afterWrite tail cont)

private def stepWork (dirsVisited dirCount fileCount : UInt64) (work : List WorkItem) :
    ConsoleFsStep TreeState :=
  match nextActionableWork dirsVisited work with
  | [] =>
    emitLine (formatSummaryLine dirCount fileCount)
      (WriteCont.finishLog dirCount fileCount)
  | WorkItem.printEntry depth e :: rest =>
    let dirCount'  := if e.isDir then dirCount + 1 else dirCount
    let fileCount' := if e.isDir then fileCount else fileCount + 1
    emitLine (formatTreeLine depth e)
      (WriteCont.continueWork dirsVisited dirCount' fileCount' rest)
  | WorkItem.scanDir depth relPath :: rest =>
    if !pathBytesExceed maxTreePathBytes relPath && validRelPathBytes maxTreePathBytes relPath then
      ConsoleFsStep.sendFrozen 0 (DirCap.readdirReq (strOfBytes relPath))
        (TreeState.waitSend depth false relPath (dirsVisited + 1) dirCount fileCount rest)
    else
      emitLine (formatErrLine (depth + 1) errInval)
        (WriteCont.continueWork dirsVisited dirCount fileCount rest)

/-- Pure-Ix **`ix-tree` Capability-Scoped Recursive Directory Tree** actor driver (`capFsActor`):
- `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`, delivered as
  `ConsoleFsEvent.okReply` tag 4 by `tender.c`).
- Fails closed (`exit 91`) if started with any non-`init` event.
- Queries root `"."` first: on `FsResp.err e`, logs `tag=709 v0=e v1=0` and exits `e` without
  writing spurious output; on `FsResp.okBytes`, prints `"./\n"` and traverses sorted entries in
  bounded pre-order DFS (`maxTreeDepth = 16`, `maxTreeDirs = 128`).
- Subdirectory `FsResp.err e` prints an indented `"[err <e>]\n"` note and continues remaining work.
- Every `consoleWrite` is strictly sliced to `≤ maxChunkBytes` (4,093B) via `splitSlice`.
- On completion, prints `"<dirs> dirs, <files> files\n"`, logs `tag=714 v0=dirs v1=files`, and
  exits `0`. Exits `32` (`EPIPE`) on FS IPC channel errors and `91` on unexpected events or
  `consoleWrite` failure. -/
def runFsTree (st : TreeState) (ev : ConsoleFsEvent) : ConsoleFsStep TreeState :=
  match st with
  | TreeState.init =>
    match ev with
    | ConsoleFsEvent.init =>
      ConsoleFsStep.sendFrozen 0 (DirCap.readdirReq ".")
        (TreeState.waitSend 0 true [46] 1 0 0 [])
    | _ => ConsoleFsStep.exit 91
  | TreeState.waitSend depth isRoot dirPath dirsVisited dirCount fileCount work =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1
        (TreeState.waitReaddir depth isRoot dirPath dirsVisited dirCount fileCount work)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | TreeState.waitReaddir depth isRoot dirPath dirsVisited dirCount fileCount work =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okBytes _ _ data =>
        let entries := sortTreeEntries (parseReaddirPayload data.data.toList)
        let work' := prependDirWork depth dirPath entries work
        if isRoot then
          emitLine [46, 47, 10]
            (WriteCont.continueWork dirsVisited dirCount fileCount work')
        else
          stepWork dirsVisited dirCount fileCount work'
      | FsResp.err e =>
        if isRoot then
          ConsoleFsStep.log 709 e 0 (TreeState.done e)
        else
          emitLine (formatErrLine (depth + 1) e)
            (WriteCont.continueWork dirsVisited dirCount fileCount work)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | TreeState.afterWrite pending cont =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      match pending with
      | [] =>
        match cont with
        | WriteCont.continueWork dirsVisited dirCount fileCount work =>
          stepWork dirsVisited dirCount fileCount work
        | WriteCont.finishLog dirCount fileCount =>
          ConsoleFsStep.log 714 dirCount fileCount (TreeState.done 0)
      | _ :: _ =>
        emitLine pending cont
    | _ => ConsoleFsStep.exit 91
  | TreeState.done code =>
    ConsoleFsStep.exit code

/-! ## 4. Formal Soundness, Bounds & Fail-Closed Proofs -/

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

private theorem u64_pred_toNat {x : UInt64} {k : Nat} (h : x.toNat = k + 1) :
    (x - 1).toNat = k := by
  have hle : (1 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr (by show 1 ≤ x.toNat; omega)
  rw [UInt64.toNat_sub_of_le x 1 hle]
  simp
  omega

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
    rw [u64Eq_eq_decide]
    by_cases hz : cap = 0
    · subst hz
      simp
    · have hpos : 0 < cap.toNat := by
        cases h : cap.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp h) hz
        | succ _ => omega
      have hsub : (cap - 1).toNat = cap.toNat - 1 := by
        have hle : (1 : UInt64) ≤ cap := UInt64.le_iff_toNat_le.mpr hpos
        rw [UInt64.toNat_sub_of_le cap 1 hle]
        rfl
      simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rw [ih (cap - 1), hsub]
      omega

private theorem splitAtSpaceRev_spec (acc sz rest : List UInt8)
    (hNoSp : ∀ b ∈ sz, b ≠ 32) :
    splitAtSpaceRev acc (sz ++ 32 :: rest) = some (acc.reverse ++ sz, rest) := by
  induction sz generalizing acc with
  | nil =>
    simp [splitAtSpaceRev, u8Eq_eq_decide, revAcc_eq]
  | cons b bs ih =>
    have hb : b ≠ 32 := hNoSp b (List.mem_cons_self ..)
    have hbs : ∀ x ∈ bs, x ≠ 32 := fun x hx => hNoSp x (List.mem_cons_of_mem b hx)
    simp only [List.cons_append, splitAtSpaceRev, u8Eq_eq_decide, hb, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [ih (b :: acc) hbs]
    simp [List.reverse_cons, List.append_assoc]

/-- Empty line parses to `none`. -/
theorem parseReaddirLine_nil : parseReaddirLine [] = none := rfl

/-- Fail-closed kind validation: any line starting with a byte other than `'D'` (`68`) or
`'F'` (`70`) parses to `none`. -/
theorem parseReaddirLine_invalid_kind (k : UInt8) (rest : List UInt8)
    (hNotD : k ≠ 68) (hNotF : k ≠ 70) :
    parseReaddirLine (k :: rest) = none := by
  unfold parseReaddirLine
  cases rest with
  | nil => rfl
  | cons sp1 rest1 =>
    simp [u8Eq_eq_decide, hNotD, hNotF]

private theorem parseReaddirLine_valid (k : UInt8) (isDir : Bool) (sz name : List UInt8)
    (hk : (k = 68 ∧ isDir = true) ∨ (k = 70 ∧ isDir = false))
    (hszNe : sz ≠ []) (hszNoSp : ∀ b ∈ sz, b ≠ 32)
    (hValid : validChildNameAscii name = true) :
    parseReaddirLine (k :: 32 :: (sz ++ 32 :: name)) =
      some { isDir := isDir, sizeBytes := sz, name := name } := by
  have hsp : splitAtSpaceRev [] (sz ++ 32 :: name) = some (sz, name) := by
    simpa using splitAtSpaceRev_spec [] sz name hszNoSp
  unfold parseReaddirLine
  cases sz with
  | nil => exact absurd rfl hszNe
  | cons _ _ =>
    cases name with
    | nil => cases hValid
    | cons _ _ =>
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hsp, hValid]
      · simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          show (70 : UInt8) ≠ 68 by decide, decide_false, hsp, hValid]

/-- Exact roundtrip specification on valid directory `readdir` lines `"D <sz> <name>"`. -/
theorem parseReaddirLine_dir (sz name : List UInt8)
    (hszNe : sz ≠ []) (hszNoSp : ∀ b ∈ sz, b ≠ 32)
    (hValid : validChildNameAscii name = true) :
    parseReaddirLine (68 :: 32 :: (sz ++ 32 :: name)) =
      some { isDir := true, sizeBytes := sz, name := name } :=
  parseReaddirLine_valid 68 true sz name (Or.inl ⟨rfl, rfl⟩)
    hszNe hszNoSp hValid

/-- Exact roundtrip specification on valid file `readdir` lines `"F <sz> <name>"`. -/
theorem parseReaddirLine_file (sz name : List UInt8)
    (hszNe : sz ≠ []) (hszNoSp : ∀ b ∈ sz, b ≠ 32)
    (hValid : validChildNameAscii name = true) :
    parseReaddirLine (70 :: 32 :: (sz ++ 32 :: name)) =
      some { isDir := false, sizeBytes := sz, name := name } :=
  parseReaddirLine_valid 70 false sz name (Or.inr ⟨rfl, rfl⟩)
    hszNe hszNoSp hValid

/-- **ASCII & lossless roundtrip guarantee of `parseReaddirLine`:** every entry accepted by
`parseReaddirLine` satisfies `validChildNameAscii e.name = true`, every byte is strictly
`< 128`, and `strOfBytes e.name` roundtrips verbatim with zero `'?'` aliasing. -/
theorem parseReaddirLine_ascii (line : List UInt8) (e : TreeEntry)
    (h : parseReaddirLine line = some e) :
    validChildNameAscii e.name = true ∧
    (∀ b ∈ e.name, b.toNat < 128) ∧
    (strOfBytes e.name).toByteArray.data.toList = e.name := by
  unfold parseReaddirLine at h
  cases line with
  | nil => cases h
  | cons kind tl =>
    cases tl with
    | nil => cases h
    | cons sp1 rest1 =>
      dsimp only at h
      split at h
      · cases h
      · cases hisDir : (if u8Eq kind 68 then some true else if u8Eq kind 70 then some false else none) with
        | none => rw [hisDir] at h; cases h
        | some isDir =>
          rw [hisDir] at h
          cases hsp : splitAtSpaceRev [] rest1 with
          | none => rw [hsp] at h; cases h
          | some pair =>
            rw [hsp] at h
            rcases pair with ⟨szBytes, nameBytes⟩
            cases szBytes with
            | nil => cases h
            | cons _ _ =>
              cases nameBytes with
              | nil => cases h
              | cons n0 nrest =>
                dsimp only at h
                cases hv : validChildNameAscii (n0 :: nrest) with
                | false => rw [hv] at h; simp at h
                | true =>
                  rw [hv] at h
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  have hlt := validChildNameAscii_lt128 (n0 :: nrest) hv
                  refine ⟨hv, hlt, ?_⟩
                  rw [strOfBytes_toByteArray, sanitizeAscii_eq]
                  have hmap : (n0 :: nrest).map sanitizeAsciiByte = (n0 :: nrest).map id :=
                    List.map_congr_left fun b hb => sanitizeAsciiByte_ascii (hlt b hb)
                  simpa using hmap

/-- Defensively skips `"."` directory self-entries. -/
theorem parseReaddirLine_dot (k : UInt8) (sz : List UInt8)
    (hszNoSp : ∀ b ∈ sz, b ≠ 32) :
    parseReaddirLine (k :: 32 :: (sz ++ 32 :: [46])) = none := by
  have hsp : splitAtSpaceRev [] (sz ++ 32 :: [46]) = some (sz, [46]) := by
    simpa using splitAtSpaceRev_spec [] sz [46] hszNoSp
  unfold parseReaddirLine
  by_cases hD : k = 68
  · subst hD
    simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp]
    cases sz with
    | nil => rfl
    | cons _ _ => rfl
  · by_cases hF : k = 70
    · subst hF
      simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (70 : UInt8) ≠ 68 by decide, decide_false, hsp]
      cases sz with
      | nil => rfl
      | cons _ _ => rfl
    · simp [u8Eq_eq_decide, hD, hF]

/-- Defensively skips `".."` parent-directory entries. -/
theorem parseReaddirLine_dotdot (k : UInt8) (sz : List UInt8)
    (hszNoSp : ∀ b ∈ sz, b ≠ 32) :
    parseReaddirLine (k :: 32 :: (sz ++ 32 :: [46, 46])) = none := by
  have hsp : splitAtSpaceRev [] (sz ++ 32 :: [46, 46]) = some (sz, [46, 46]) := by
    simpa using splitAtSpaceRev_spec [] sz [46, 46] hszNoSp
  unfold parseReaddirLine
  by_cases hD : k = 68
  · subst hD
    simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp]
    cases sz with
    | nil => rfl
    | cons _ _ => rfl
  · by_cases hF : k = 70
    · subst hF
      simp only [u8Eq_eq_decide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (70 : UInt8) ≠ 68 by decide, decide_false, hsp]
      cases sz with
      | nil => rfl
      | cons _ _ => rfl
    · simp [u8Eq_eq_decide, hD, hF]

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

private theorem insertTreeEntryRev_length (x : TreeEntry) (preRev ys : List TreeEntry) :
    (insertTreeEntryRev x preRev ys).length = preRev.length + ys.length + 1 := by
  induction ys generalizing preRev with
  | nil =>
    simp [insertTreeEntryRev, revAcc_eq]
  | cons y ys ih =>
    unfold insertTreeEntryRev
    split
    · simp [revAcc_eq]
      omega
    · rw [ih (y :: preRev)]
      simp
      omega

private theorem insertTreeEntry_length (x : TreeEntry) (xs : List TreeEntry) :
    (insertTreeEntry x xs).length = xs.length + 1 := by
  simpa [insertTreeEntry] using insertTreeEntryRev_length x [] xs

private theorem sortTreeEntriesGo_length (acc es : List TreeEntry) :
    (sortTreeEntriesGo acc es).length = acc.length + es.length := by
  induction es generalizing acc with
  | nil => simp [sortTreeEntriesGo]
  | cons x xs ih =>
    simp only [sortTreeEntriesGo]
    rw [ih (insertTreeEntry x acc), insertTreeEntry_length]
    simp
    omega

/-- **Exact length preservation of `sortTreeEntries`:** sorting never drops or duplicates entries. -/
theorem sortTreeEntries_length (es : List TreeEntry) :
    (sortTreeEntries es).length = es.length := by
  simpa [sortTreeEntries] using sortTreeEntriesGo_length [] es

private theorem mem_insertTreeEntryRev (e x : TreeEntry) (preRev ys : List TreeEntry) :
    e ∈ insertTreeEntryRev x preRev ys ↔ e = x ∨ e ∈ preRev ∨ e ∈ ys := by
  induction ys generalizing preRev with
  | nil =>
    simp [insertTreeEntryRev, revAcc_eq, or_comm]
  | cons y ys ih =>
    unfold insertTreeEntryRev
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

private theorem mem_sortTreeEntriesGo (e : TreeEntry) (acc es : List TreeEntry) :
    e ∈ sortTreeEntriesGo acc es ↔ e ∈ acc ∨ e ∈ es := by
  induction es generalizing acc with
  | nil => simp [sortTreeEntriesGo]
  | cons x xs ih =>
    simp only [sortTreeEntriesGo]
    rw [ih (insertTreeEntry x acc)]
    unfold insertTreeEntry
    rw [mem_insertTreeEntryRev]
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

/-- **Exact membership preservation of `sortTreeEntries`:** sorting preserves the exact set of entries. -/
theorem mem_sortTreeEntries (e : TreeEntry) (es : List TreeEntry) :
    e ∈ sortTreeEntries es ↔ e ∈ es := by
  simpa [sortTreeEntries] using mem_sortTreeEntriesGo e [] es

private theorem bytesLt_asymm (xs ys : List UInt8) :
    bytesLt xs ys = true → bytesLt ys xs = false := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => intro h; cases h
    | cons _ _ => intro _; rfl
  | cons a as ih =>
    cases ys with
    | nil => intro h; cases h
    | cons b bs =>
      unfold bytesLt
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

private theorem bytesLt_neg_trans (xs ys zs : List UInt8) :
    bytesLt xs ys = false → bytesLt ys zs = false → bytesLt xs zs = false := by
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
        unfold bytesLt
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

/-- Strict asymmetry of `treeEntryLt`. -/
theorem treeEntryLt_asymm (a b : TreeEntry) :
    treeEntryLt a b = true → treeEntryLt b a = false := by
  unfold treeEntryLt
  cases a.isDir <;> cases b.isDir
  · exact bytesLt_asymm a.name b.name
  · intro h; cases h
  · intro _; rfl
  · exact bytesLt_asymm a.name b.name

private theorem treeEntryLt_neg_trans (a b c : TreeEntry) :
    treeEntryLt a b = false → treeEntryLt b c = false → treeEntryLt a c = false := by
  unfold treeEntryLt
  cases a.isDir <;> cases b.isDir <;> cases c.isDir
  · exact bytesLt_neg_trans a.name b.name c.name
  · intro _ _; rfl
  · intro _ h2; cases h2
  · intro _ _; rfl
  · intro h1 _; cases h1
  · intro h1 _; cases h1
  · intro _ h2; cases h2
  · exact bytesLt_neg_trans a.name b.name c.name

private theorem insertTreeEntryRev_pairwise (x : TreeEntry) (preRev ys : List TreeEntry)
    (hSorted : List.Pairwise (fun a b => treeEntryLt b a = false) (preRev.reverse ++ ys))
    (hPre : ∀ p ∈ preRev, treeEntryLt x p = false) :
    List.Pairwise (fun a b => treeEntryLt b a = false) (insertTreeEntryRev x preRev ys) := by
  induction ys generalizing preRev with
  | nil =>
    simp only [insertTreeEntryRev, revAcc_eq, List.append_nil] at hSorted ⊢
    rw [List.pairwise_append]
    refine ⟨hSorted, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_reverse] at ha
    rw [List.mem_singleton] at hb
    subst hb
    exact hPre a ha
  | cons y ys ih =>
    unfold insertTreeEntryRev
    by_cases hxy : treeEntryLt x y = true
    · simp only [hxy, ↓reduceIte, revAcc_eq]
      rw [List.pairwise_append] at hSorted ⊢
      rcases hSorted with ⟨hP, hY, hPY⟩
      refine ⟨hP, ?_, ?_⟩
      · rw [List.pairwise_cons] at hY ⊢
        rcases hY with ⟨hYrel, hYs⟩
        refine ⟨?_, List.pairwise_cons.mpr ⟨hYrel, hYs⟩⟩
        intro z hz
        cases hz with
        | head => exact treeEntryLt_asymm x y hxy
        | tail _ hzm =>
          exact treeEntryLt_neg_trans z y x (hYrel z hzm) (treeEntryLt_asymm x y hxy)
      · intro a ha b hb
        rw [List.mem_reverse] at ha
        cases hb with
        | head => exact hPre a ha
        | tail _ hbm => exact hPY a (List.mem_reverse.mpr ha) b hbm
    · simp only [hxy]
      have hxyF : treeEntryLt x y = false := Bool.eq_false_iff.mpr hxy
      apply ih (y :: preRev)
      · simpa [List.reverse_cons, List.append_assoc] using hSorted
      · intro p hp
        cases hp with
        | head => exact hxyF
        | tail _ hpm => exact hPre p hpm

private theorem sortTreeEntriesGo_pairwise (acc es : List TreeEntry)
    (hAcc : List.Pairwise (fun a b => treeEntryLt b a = false) acc) :
    List.Pairwise (fun a b => treeEntryLt b a = false) (sortTreeEntriesGo acc es) := by
  induction es generalizing acc with
  | nil => exact hAcc
  | cons x xs ih =>
    apply ih
    exact insertTreeEntryRev_pairwise x [] acc hAcc (fun _ h => nomatch h)

/-- **Full sorting soundness of `sortTreeEntries`:** the output list is pairwise ordered
under `treeEntryLt` (directories before files, ascending lexicographical byte order on `name`). -/
theorem sortTreeEntries_sorted (es : List TreeEntry) :
    List.Pairwise (fun a b => treeEntryLt b a = false) (sortTreeEntries es) :=
  sortTreeEntriesGo_pairwise [] es List.Pairwise.nil

/-- Empty payload parses to `[]`. -/
theorem parseReaddirPayload_nil : parseReaddirPayload [] = [] := rfl

/-- Sorting `[]` yields `[]`. -/
theorem sortTreeEntries_nil : sortTreeEntries [] = [] := rfl

private theorem indentSpacesGo_length (fuel rem : UInt64) (acc : List UInt8) :
    (indentSpacesGo fuel rem acc).length = acc.length + 2 * Nat.min fuel.toNat rem.toNat := by
  induction h : fuel.toNat generalizing fuel rem acc with
  | zero =>
    have hf0 : fuel = 0 := UInt64.toNat_inj.mp h
    subst hf0
    unfold indentSpacesGo
    have htrue : u64Eq 0 0 = true := by decide
    simp [htrue]
  | succ k ih =>
    unfold indentSpacesGo
    have hfNe : fuel ≠ 0 := fun h0 => by subst h0; cases h
    have hfFalse : u64Eq fuel 0 = false := by rw [u64Eq_eq_decide]; simp [hfNe]
    simp only [hfFalse, Bool.false_eq_true, ↓reduceDIte]
    by_cases hz : u64Eq rem 0 = true
    · simp only [hz, ↓reduceIte]
      have hrem0 : rem = 0 := of_decide_eq_true (by rw [← u64Eq_eq_decide]; exact hz)
      subst hrem0
      simp
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hremNe : rem ≠ 0 := fun h0 => hz (by rw [u64Eq_eq_decide, h0]; rfl)
      have hremPos : 0 < rem.toNat := by
        cases hr : rem.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp hr) hremNe
        | succ m => omega
      have hfSub : (fuel - 1).toNat = k := u64_pred_toNat h
      have hrSub : (rem - 1).toNat = rem.toNat - 1 := by
        have hle : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr hremPos
        rw [UInt64.toNat_sub_of_le rem 1 hle]
        simp
      rw [ih (fuel - 1) (rem - 1) (32 :: 32 :: acc) hfSub, hrSub]
      simp only [List.length_cons, Nat.min_def]
      split <;> split <;> omega

/-- `indentSpaces depth` produces exactly `2 * min(depth, maxTreeDepth)` ASCII spaces. -/
theorem indentSpaces_length (depth : UInt64) :
    (indentSpaces depth).length = 2 * Nat.min maxTreeDepth.toNat depth.toNat := by
  simpa [indentSpaces] using indentSpacesGo_length maxTreeDepth depth []

/-- **Exactness of `splitSlice`:** concatenating the head slice and remaining tail
reconstructs `bs` verbatim. -/
theorem splitSlice_append (cap : UInt64) (bs : List UInt8) :
    (splitSlice cap bs).1 ++ (splitSlice cap bs).2 = bs :=
  splitBytesSlice_append cap bs

/-- **Length bound of `splitSlice`:** the emitted head slice never exceeds `cap.toNat` bytes. -/
theorem splitSlice_fst_le (cap : UInt64) (bs : List UInt8) :
    (splitSlice cap bs).1.length ≤ cap.toNat :=
  splitBytesSlice_fst_length_le cap bs

/-- **Progress guarantee of `splitSlice`:** whenever `bs ≠ []` and `0 < cap.toNat`, the
emitted head slice is non-empty. -/
theorem splitSlice_fst_ne_nil (cap : UInt64) (bs : List UInt8)
    (hbs : bs ≠ []) (hcap : 0 < cap.toNat) :
    (splitSlice cap bs).1 ≠ [] :=
  splitBytesSlice_fst_ne_nil cap hcap bs hbs

/-- **Strict tail decrease:** slicing a non-empty byte list with positive `cap` strictly shrinks
the remaining tail (guaranteeing finite drain of `pending` in `TreeState.afterWrite`). -/
theorem splitSlice_snd_lt (cap : UInt64) (bs : List UInt8)
    (hbs : bs ≠ []) (hcap : 0 < cap.toNat) :
    (splitSlice cap bs).2.length < bs.length :=
  splitBytesSlice_snd_length_lt cap hcap bs hbs

private theorem expandEntriesRev_no_scanDir (childDepth : UInt64) (dirPath : List UInt8)
    (accRev : List WorkItem) (entries : List TreeEntry)
    (hacc : ∀ w ∈ accRev, ∀ d p, w ≠ WorkItem.scanDir d p) :
    ∀ w ∈ expandEntriesRev childDepth false dirPath accRev entries,
      ∀ d p, w ≠ WorkItem.scanDir d p := by
  induction entries generalizing accRev with
  | nil => exact hacc
  | cons e rest ih =>
    unfold expandEntriesRev
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    apply ih
    intro w hw d p
    cases hw with
    | head => intro h; cases h
    | tail _ hm => exact hacc w hm d p

/-- **Depth-cap guarantee:** when `depth + 1 = maxTreeDepth`, `prependDirWork` enqueues zero
new `WorkItem.scanDir` items (preventing descent past `maxTreeDepth`). -/
theorem prependDirWork_depthCap (depth : UInt64) (dirPath : List UInt8)
    (entries : List TreeEntry) (work : List WorkItem)
    (hCap : depth + 1 = maxTreeDepth)
    (hwork : ∀ w ∈ work, ∀ d p, w ≠ WorkItem.scanDir d p) :
    ∀ w ∈ prependDirWork depth dirPath entries work, ∀ d p, w ≠ WorkItem.scanDir d p := by
  dsimp only [prependDirWork]
  rw [hCap]
  have hlt : u64Lt maxTreeDepth maxTreeDepth = false := by
    rw [u64Lt_eq_decide (by decide) (by decide)]
    decide
  rw [hlt, revAcc_eq]
  intro w hw d p
  rw [List.mem_append, List.mem_reverse] at hw
  rcases hw with h1 | h2
  · exact expandEntriesRev_no_scanDir maxTreeDepth dirPath [] entries
      (fun _ h => nomatch h) w h1 d p
  · exact hwork w h2 d p

private theorem nextActionableWork_visitCap_no_scanDir (work : List WorkItem) :
    ∀ d p rest, nextActionableWork maxTreeDirs work ≠ WorkItem.scanDir d p :: rest := by
  have hlt : u64Lt maxTreeDirs maxTreeDirs = false := by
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
    | printEntry _ _ => cases h
    | scanDir _ _ =>
      simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
      exact ih d p rest h

private theorem emitLine_consoleWrite_bounded (bytes : List UInt8) (cont : WriteCont)
    (text : String) (next : TreeState)
    (h : emitLine bytes cont = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold emitLine at h
  injection h with htext _
  subst htext
  rw [strOfBytes_size]
  exact splitSlice_fst_le maxChunkBytes bytes

private theorem stepWork_consoleWrite_bounded (dirsVisited dirCount fileCount : UInt64)
    (work : List WorkItem) (text : String) (next : TreeState)
    (h : stepWork dirsVisited dirCount fileCount work = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold stepWork at h
  cases hnext : nextActionableWork dirsVisited work with
  | nil =>
    rw [hnext] at h
    exact emitLine_consoleWrite_bounded _ _ text next h
  | cons item rest =>
    rw [hnext] at h
    cases item with
    | printEntry depth e =>
      exact emitLine_consoleWrite_bounded _ _ text next h
    | scanDir depth relPath =>
      by_cases hok : (!pathBytesExceed maxTreePathBytes relPath && validRelPathBytes maxTreePathBytes relPath) = true
      · simp only [hok, ↓reduceIte] at h
        cases h
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
        exact emitLine_consoleWrite_bounded _ _ text next h

/-- **Bounded `consoleWrite` invariant on the executed `runFsTree`:** every
`ConsoleFsStep.consoleWrite text next` emitted by `runFsTree` (across all states and events,
including oversized filenames, root header, error notes, and summary line) has
`text.toByteArray.size ≤ maxChunkBytes.toNat` (4,093 bytes), unconditionally preventing both
`IxCC` class-58 slab OOM and `tender.c`'s 8,192B buffer truncation. -/
theorem runFsTree_consoleWrite_bounded (st : TreeState) (ev : ConsoleFsEvent)
    (text : String) (next : TreeState)
    (h : runFsTree st ev = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases st with
  | init =>
    cases ev <;> simp [runFsTree] at h
  | waitSend depth isRoot dirPath dirsVisited dirCount fileCount work =>
    cases ev <;> simp [runFsTree] at h
  | waitReaddir depth isRoot dirPath dirsVisited dirCount fileCount work =>
    cases ev with
    | okReply rep info =>
      cases rep with
      | okBytes sz mtime data =>
        dsimp only [runFsTree] at h
        cases isRoot <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · exact stepWork_consoleWrite_bounded dirsVisited dirCount fileCount _ text next h
        · exact emitLine_consoleWrite_bounded _ _ text next h
      | err e =>
        dsimp only [runFsTree] at h
        cases isRoot <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · exact emitLine_consoleWrite_bounded _ _ text next h
        · cases h
      | _ => simp [runFsTree] at h
    | _ => simp [runFsTree] at h
  | afterWrite pending cont =>
    cases ev with
    | okWord w =>
      dsimp only [runFsTree] at h
      cases pending with
      | nil =>
        cases cont with
        | continueWork dirsVisited dirCount fileCount work =>
          exact stepWork_consoleWrite_bounded dirsVisited dirCount fileCount work text next h
        | finishLog dirCount fileCount => cases h
      | cons b rest =>
        exact emitLine_consoleWrite_bounded (b :: rest) cont text next h
    | _ => simp [runFsTree] at h
  | done code =>
    simp [runFsTree] at h

/-- **Visit-cap guarantee on the executed `runFsTree`:** once `dirsVisited = maxTreeDirs`,
continuing work after a `consoleWrite` never issues another `ConsoleFsStep.sendFrozen` RPC. -/
theorem runFsTree_visitCap_no_send (dirCount fileCount w ch : UInt64) (work : List WorkItem)
    (req : FsReq) (next : TreeState) :
    runFsTree (TreeState.afterWrite [] (WriteCont.continueWork maxTreeDirs dirCount fileCount work))
      (ConsoleFsEvent.okWord w) ≠ ConsoleFsStep.sendFrozen ch req next := by
  intro h
  dsimp only [runFsTree, stepWork] at h
  cases hnext : nextActionableWork maxTreeDirs work with
  | nil =>
    rw [hnext] at h
    cases h
  | cons item rest =>
    rw [hnext] at h
    cases item with
    | printEntry _ _ => cases h
    | scanDir d p => exact nextActionableWork_visitCap_no_scanDir work d p rest hnext

/-- **Fail-closed startup:** `runFsTree` rejects any non-`init` startup event with `exit 91`. -/
theorem runFsTree_rejects_non_init (ev : ConsoleFsEvent) (h : ev ≠ ConsoleFsEvent.init) :
    runFsTree TreeState.init ev = ConsoleFsStep.exit 91 := by
  cases ev with
  | init => exact absurd rfl h
  | okWord _ => rfl
  | okObj _ _ => rfl
  | err _ => rfl
  | okReply _ _ => rfl
  | okCfg _ _ => rfl

/-- **Root error propagation:** if the root `readdir` fails with `FsResp.err e`, `runFsTree`
logs `tag=709 v0=e v1=0` and transitions to `TreeState.done e` (exiting with `e`). -/
theorem runFsTree_root_err (depth dirsVisited dirCount fileCount e info : UInt64)
    (dirPath : List UInt8) (work : List WorkItem) :
    runFsTree (TreeState.waitReaddir depth true dirPath dirsVisited dirCount fileCount work)
      (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (TreeState.done e) :=
  rfl

private theorem dot_eq_strOfBytes_tree : "." = strOfBytes [46] := by
  apply String.ext
  decide

private theorem stepWork_readdir_path_inv (dirsVisited dirCount fileCount : UInt64)
    (work : List WorkItem) (ch : UInt64) (path : String) (next : TreeState)
    (h : stepWork dirsVisited dirCount fileCount work =
      ConsoleFsStep.sendFrozen ch (FsReq.readdir path) next) :
    path.toByteArray.size ≤ maxTreePathBytes.toNat ∧
    (∃ relPath, path = strOfBytes relPath ∧
      (strOfBytes relPath).toByteArray.data.toList = relPath) ∧
    (∀ b ∈ path.toByteArray.data.toList, b.toNat < 128) := by
  unfold stepWork at h
  cases hnext : nextActionableWork dirsVisited work with
  | nil => rw [hnext] at h; simp [emitLine] at h
  | cons item rest =>
    rw [hnext] at h
    cases item with
    | printEntry _ _ => simp [emitLine] at h
    | scanDir depth relPath =>
      cases hok : (!pathBytesExceed maxTreePathBytes relPath && validRelPathBytes maxTreePathBytes relPath) with
      | false => simp [hok, emitLine] at h
      | true =>
        simp only [hok, ↓reduceIte, DirCap.readdirReq] at h
        injection h with _ hreq _
        injection hreq with hpath
        subst hpath
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        have hlen := (pathBytesExceed_false_iff maxTreePathBytes relPath).mp hok.1
        have hrt := validRelPathBytes_strOfBytes_exact maxTreePathBytes relPath hok.2
        refine ⟨by rw [strOfBytes_size]; exact hlen, ⟨relPath, rfl, hrt⟩, ?_⟩
        rw [hrt]
        exact validRelPathBytes_lt128 maxTreePathBytes relPath hok.2

/-- **Bounded & lossless-ASCII `readdir` path invariant on the executed `runFsTree`:**
every `FsReq.readdir path` emitted by `runFsTree` (root `"."` or any subdirectory, across
all states and events) satisfies `path.toByteArray.size ≤ maxTreePathBytes.toNat` (`249`
bytes), lossless `strOfBytes` roundtrip, and strictly ASCII bytes (`< 128`), ruling out
both oversized host paths and non-ASCII `'?'` path aliasing unconditionally. -/
theorem runFsTree_readdir_path_safe (st : TreeState) (ev : ConsoleFsEvent)
    (ch : UInt64) (path : String) (next : TreeState)
    (h : runFsTree st ev = ConsoleFsStep.sendFrozen ch (FsReq.readdir path) next) :
    path.toByteArray.size ≤ maxTreePathBytes.toNat ∧
    (∃ relPath, path = strOfBytes relPath ∧
      (strOfBytes relPath).toByteArray.data.toList = relPath) ∧
    (∀ b ∈ path.toByteArray.data.toList, b.toNat < 128) := by
  cases st with
  | init =>
    cases ev with
    | init =>
      dsimp only [runFsTree, DirCap.readdirReq] at h
      injection h with _ hreq _
      injection hreq with hpath
      subst hpath
      have hdot : (strOfBytes [46]).toByteArray.data.toList = [46] := by decide
      refine ⟨by decide, ⟨[46], dot_eq_strOfBytes_tree, hdot⟩, ?_⟩
      rw [dot_eq_strOfBytes_tree, hdot]
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      decide
    | _ => simp [runFsTree] at h
  | waitSend _ _ _ _ _ _ _ =>
    cases ev <;> simp [runFsTree] at h
  | waitReaddir depth isRoot dirPath dirsVisited dirCount fileCount work =>
    cases ev with
    | okReply rep _ =>
      cases rep with
      | okBytes _ _ _ =>
        dsimp only [runFsTree] at h
        cases isRoot <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · exact stepWork_readdir_path_inv dirsVisited dirCount fileCount _ ch path next h
        · simp [emitLine] at h
      | err _ =>
        dsimp only [runFsTree] at h
        cases isRoot <;> simp [emitLine] at h
      | _ => simp [runFsTree] at h
    | _ => simp [runFsTree] at h
  | afterWrite pending cont =>
    cases ev with
    | okWord _ =>
      dsimp only [runFsTree] at h
      cases pending with
      | nil =>
        cases cont with
        | continueWork dirsVisited dirCount fileCount work =>
          exact stepWork_readdir_path_inv dirsVisited dirCount fileCount work ch path next h
        | finishLog _ _ => cases h
      | cons _ _ => simp [emitLine] at h
    | _ => simp [runFsTree] at h
  | done _ =>
    simp [runFsTree] at h

end IxOS.Util.Tree
