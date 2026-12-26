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
  - `maxTreePathBytes = 512`: refuses oversized relative paths before `sendFrozen` so `FsReq.readdir`
    always fits in a single class-57 slab.
  - Every `consoleWrite` passes through `splitSlice maxChunkBytes`, guaranteeing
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

/-- Maximum relative path byte length sent in a `DirCap.readdirReq` (fits well inside class-57 slab). -/
def maxTreePathBytes : UInt64 := 512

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
def parseReaddirLine (line : List UInt8) : Option TreeEntry :=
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
  match _hf : fuel.toNat with
  | 0 => acc
  | _ + 1 =>
    if u64Eq rem 0 then acc
    else indentSpacesGo (fuel - 1) (rem - 1) (32 :: 32 :: acc)
termination_by fuel.toNat
decreasing_by exact u64_sub_one_lt (by omega)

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

private def takeSliceRev (rem : UInt64) (acc : List UInt8) :
    List UInt8 → List UInt8 × List UInt8
  | [] => (acc, [])
  | b :: bs =>
    match rem.toNat with
    | 0 => (acc, b :: bs)
    | _ + 1 => takeSliceRev (rem - 1) (b :: acc) bs

/-- Tail-recursive, structurally recursive O(1)-stack byte-list slicer (zero `NatLib`):
splits `bs` into `(hd, tl)` with `hd ++ tl = bs` and `hd.length ≤ cap.toNat`. -/
def splitSlice (cap : UInt64) (bs : List UInt8) : List UInt8 × List UInt8 :=
  let (hdRev, tl) := takeSliceRev cap [] bs
  (revAcc [] hdRev, tl)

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
    if u64Lt (listLenU64 relPath) maxTreePathBytes then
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
      some { isDir := isDir, sizeBytes := sz, name := name } := by
  have hclean :
      stripTrailCrLf (k :: 32 :: (sz ++ 32 :: name)) = k :: 32 :: (sz ++ 32 :: name) := by
    have heq : k :: 32 :: (sz ++ 32 :: name) = (k :: 32 :: sz ++ [32]) ++ name := by
      simp [List.append_assoc]
    rw [heq]
    exact stripTrailCrLf_of_suffix_noCrLf (k :: 32 :: sz ++ [32]) name hnameNe hnameNoCrLf
  have hsp : splitAtSpaceRev [] (sz ++ 32 :: name) = some (sz, name) := by
    simpa using splitAtSpaceRev_spec [] sz name hszNoSp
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
  | cons s0 srest =>
    cases name with
    | nil => exact absurd rfl hnameNe
    | cons n0 nrest =>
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
      some { isDir := true, sizeBytes := sz, name := name } :=
  parseReaddirLine_valid 68 true sz name (Or.inl ⟨rfl, rfl⟩)
    hszNe hszNoSp hnameNe hnameNoCrLf hNotDot hNotDotDot

/-- Exact roundtrip specification on valid file `readdir` lines `"F <sz> <name>"`. -/
theorem parseReaddirLine_file (sz name : List UInt8)
    (hszNe : sz ≠ []) (hszNoSp : ∀ b ∈ sz, b ≠ 32)
    (hnameNe : name ≠ []) (hnameNoCrLf : ∀ b ∈ name, b ≠ 10 ∧ b ≠ 13)
    (hNotDot : name ≠ [46]) (hNotDotDot : name ≠ [46, 46]) :
    parseReaddirLine (70 :: 32 :: (sz ++ 32 :: name)) =
      some { isDir := false, sizeBytes := sz, name := name } :=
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
    simpa using splitAtSpaceRev_spec [] sz [46] hszNoSp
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
    simpa using splitAtSpaceRev_spec [] sz [46, 46] hszNoSp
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
    unfold indentSpacesGo
    split
    · simp
    · omega
  | succ k ih =>
    unfold indentSpacesGo
    split
    · omega
    · by_cases hz : u64Eq rem 0 = true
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

private theorem takeSliceRev_append (rem : UInt64) (acc bs : List UInt8) :
    (takeSliceRev rem acc bs).1.reverse ++ (takeSliceRev rem acc bs).2 =
      acc.reverse ++ bs := by
  induction bs generalizing rem acc with
  | nil => simp [takeSliceRev]
  | cons b rest ih =>
    unfold takeSliceRev
    split
    · rfl
    · rw [ih (rem - 1) (b :: acc)]
      simp [List.reverse_cons, List.append_assoc]

/-- **Exactness of `splitSlice`:** concatenating the head slice and remaining tail
reconstructs `bs` verbatim. -/
theorem splitSlice_append (cap : UInt64) (bs : List UInt8) :
    (splitSlice cap bs).1 ++ (splitSlice cap bs).2 = bs := by
  unfold splitSlice
  simp only [revAcc_eq, List.append_nil]
  simpa using takeSliceRev_append cap [] bs

private theorem takeSliceRev_fst_length_le (rem : UInt64) (acc bs : List UInt8) :
    (takeSliceRev rem acc bs).1.length ≤ acc.length + rem.toNat := by
  induction bs generalizing rem acc with
  | nil => simp [takeSliceRev]
  | cons b rest ih =>
    unfold takeSliceRev
    split
    · simp
    · rename_i k hk
      have hsub : (rem - 1).toNat = k := u64_pred_toNat hk
      have h := ih (rem - 1) (b :: acc)
      simp only [List.length_cons, hsub] at h
      omega

/-- **Length bound of `splitSlice`:** the emitted head slice never exceeds `cap.toNat` bytes. -/
theorem splitSlice_fst_le (cap : UInt64) (bs : List UInt8) :
    (splitSlice cap bs).1.length ≤ cap.toNat := by
  unfold splitSlice
  simp only [revAcc_eq, List.append_nil, List.length_reverse]
  simpa using takeSliceRev_fst_length_le cap [] bs

private theorem takeSliceRev_fst_length_ge (rem : UInt64) (acc bs : List UInt8) :
    acc.length ≤ (takeSliceRev rem acc bs).1.length := by
  induction bs generalizing rem acc with
  | nil => simp [takeSliceRev]
  | cons b rest ih =>
    unfold takeSliceRev
    split
    · exact Nat.le_refl _
    · have h := ih (rem - 1) (b :: acc)
      simp only [List.length_cons] at h
      omega

/-- **Progress guarantee of `splitSlice`:** whenever `bs ≠ []` and `0 < cap.toNat`, the
emitted head slice is non-empty. -/
theorem splitSlice_fst_ne_nil (cap : UInt64) (bs : List UInt8)
    (hbs : bs ≠ []) (hcap : 0 < cap.toNat) :
    (splitSlice cap bs).1 ≠ [] := by
  cases bs with
  | nil => exact absurd rfl hbs
  | cons b rest =>
    intro hnil
    have hlen0 : (splitSlice cap (b :: rest)).1.length = 0 := by simp [hnil]
    unfold splitSlice at hlen0
    simp only [revAcc_eq, List.append_nil, List.length_reverse] at hlen0
    unfold takeSliceRev at hlen0
    cases hcapNat : cap.toNat with
    | zero => omega
    | succ k =>
      simp only [hcapNat] at hlen0
      have hge := takeSliceRev_fst_length_ge (cap - 1) [b] rest
      simp only [List.length_cons, List.length_nil] at hge
      omega

/-- **Strict tail decrease:** slicing a non-empty byte list with positive `cap` strictly shrinks
the remaining tail (guaranteeing finite drain of `pending` in `TreeState.afterWrite`). -/
theorem splitSlice_snd_lt (cap : UInt64) (bs : List UInt8)
    (hbs : bs ≠ []) (hcap : 0 < cap.toNat) :
    (splitSlice cap bs).2.length < bs.length := by
  have happ := congrArg List.length (splitSlice_append cap bs)
  rw [List.length_append] at happ
  have hne := splitSlice_fst_ne_nil cap bs hbs hcap
  cases hhd : (splitSlice cap bs).1 with
  | nil => exact absurd hhd hne
  | cons _ _ =>
    rw [hhd, List.length_cons] at happ
    omega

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
      by_cases hlen : u64Lt (listLenU64 relPath) maxTreePathBytes = true
      · simp only [hlen, ↓reduceIte] at h
        cases h
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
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

end IxOS.Util.Tree
