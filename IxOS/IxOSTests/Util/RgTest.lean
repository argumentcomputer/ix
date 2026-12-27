import IxOS.Util.Rg

/-!
# `IxOSTests.Util.RgTest` — Axiom Fences & Execution Tests for `ix-rg` (`IxOS.Util.Rg`)

1. **Exact `#guard_msgs in #print axioms` fences** for `IxOS.Util.Rg.runFsRgDyn` and every
   public theorem in `IxOS.Util.Rg` (standard Lean axioms only; zero `sorry`, zero
   `native_decide`, zero `bv_decide`, zero custom axioms).
2. **Positive & adversarial virtual-FS actor-driver tests** simulating `tender.c`
   `ixos_actor_entry` verbatim (`ch0` = `FsReq`, `ch1` = `FsResp` delivered as
   `ConsoleFsEvent.okReply` tag 4, `consoleWrite` tag 11 enforcing
   `text.toByteArray.size ≤ maxChunkBytes`, `log` tag 2 delivering `ConsoleFsEvent.init`)
   across:
   - multi-file nested directory search (deterministic files-first-then-dirs + `bytesLexLt`
     order, exact `"<relPath>:<lineNo>:<line>\n"` output, `tag=725 (matches, files)`),
   - MockFS search (`"F 21 hello.txt\n"`),
   - multi-chunk (> 10 KB) file with pattern split directly across the 4,093B boundary,
   - trailing line without `\n` (appends `\n` on match) & empty 0-byte files,
   - zero matches (`exit 0`, 0 stdout, `tag=725 (0, N)`) & empty root directory,
   - depth cap (`maxRgDepth = 16`), dir cap (`maxRgDirs = 128`), file cap (`maxRgFiles = 256`),
     and exact 255B vs 256B path cap (`maxRgPathBytes = 255`),
   - root `FsResp.err` propagation (`tag=709`, exit `e`, 0 stdout),
   - unreadable subdirectory, unreadable file, and mid-file chunk error skipped cleanly,
   - > 4,093B match line lazy slicing (`≤ 4,093B` per `consoleWrite`) & non-ASCII sanitization,
   - adversarial `totalSize ≥ 2^63` guard and zero-byte (`got = 0`) read termination,
   - adversarial `readdir` wire edge cases (CRLF, missing trailing `\n`, blank, `.`/`..`,
     unknown kinds, filenames with spaces),
   - adversarial non-ASCII / NUL / `'/'` / `'\\'` / control-char path-aliasing tests
     (`"café"` vs `"caf??"`, `"diré"` vs `"dir??"`, embedded `'/'`, embedded NUL `0`, plus
     crafted arbitrary-state unsafe `relPath` bypass checks),
   - adversarial bad startup configs (empty needle, `.file`, `.pair`, bare `init` -> `exit 22`,
     0 FS RPCs), IPC `EPIPE` (`exit 32`), unexpected `FsResp`, and `consoleWrite` failure
     (`exit 91`).
-/

set_option autoImplicit false

namespace IxOSTests.Util.RgTest

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util
open IxOS.Util.Rg

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.Util.Rg.runFsRgDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.runFsRgDyn

/-- info: 'IxOS.Util.Rg.pathBytesExceed_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.pathBytesExceed_false_iff

/-- info: 'IxOS.Util.Rg.pathHasUnsafeByte_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.pathHasUnsafeByte_false_iff

/-- info: 'IxOS.Util.Rg.nameHasUnsafeByte_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.nameHasUnsafeByte_false_iff

/-- info: 'IxOS.Util.Rg.strOfBytes_lossless_of_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.strOfBytes_lossless_of_safe

/-- info: 'IxOS.Util.Rg.parseReaddirLine_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.parseReaddirLine_nil

/-- info: 'IxOS.Util.Rg.parseReaddirLine_invalid_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.parseReaddirLine_invalid_kind

/-- info: 'IxOS.Util.Rg.parseReaddirLine_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.parseReaddirLine_dir

/-- info: 'IxOS.Util.Rg.parseReaddirLine_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.parseReaddirLine_file

/-- info: 'IxOS.Util.Rg.parseReaddirLine_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.parseReaddirLine_ascii

/-- info: 'IxOS.Util.Rg.parseReaddirLine_rejects_unsafe_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.parseReaddirLine_rejects_unsafe_name

/-- info: 'IxOS.Util.Rg.parseReaddirLine_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.parseReaddirLine_dot

/-- info: 'IxOS.Util.Rg.parseReaddirLine_dotdot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.parseReaddirLine_dotdot

/-- info: 'IxOS.Util.Rg.parseReaddirPayload_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.parseReaddirPayload_nil

/-- info: 'IxOS.Util.Rg.sortRgEntries_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.sortRgEntries_length

/-- info: 'IxOS.Util.Rg.mem_sortRgEntries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.mem_sortRgEntries

/-- info: 'IxOS.Util.Rg.sortRgEntries_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.sortRgEntries_sorted

/-- info: 'IxOS.Util.Rg.prependDirWork_depthCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.prependDirWork_depthCap

/-- info: 'IxOS.Util.Rg.rgFlushCarry_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.rgFlushCarry_nil

/-- info: 'IxOS.Util.Rg.rgFlushCarry_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.rgFlushCarry_match

/-- info: 'IxOS.Util.Rg.rgFlushCarry_nomatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.rgFlushCarry_nomatch

/-- info: 'IxOS.Util.Rg.rgStepChunk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.rgStepChunk_append

/-- info: 'IxOS.Util.Rg.rgAll_chunk_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.rgAll_chunk_invariant

/-- info: 'IxOS.Util.Rg.rgStepChunk_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.rgStepChunk_line

/-- info: 'IxOS.Util.Rg.runFsRgDyn_consoleWrite_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.runFsRgDyn_consoleWrite_bounded

/-- info: 'IxOS.Util.Rg.runFsRgDyn_rejects_bad_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.runFsRgDyn_rejects_bad_cfg

/-- info: 'IxOS.Util.Rg.runFsRgDyn_root_err_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.runFsRgDyn_root_err_fails_closed

/-- info: 'IxOS.Util.Rg.runFsRgDyn_path_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.runFsRgDyn_path_bounded

/-- info: 'IxOS.Util.Rg.runFsRgDyn_path_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.runFsRgDyn_path_safe

/-- info: 'IxOS.Util.Rg.runFsRgDyn_caps_enforced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.runFsRgDyn_caps_enforced

/-- info: 'IxOS.Util.Rg.runFsRgDyn_u63_overflow_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.runFsRgDyn_u63_overflow_fails_closed

/-- info: 'IxOS.Util.Rg.runFsRgDyn_carry_cap_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.Rg.runFsRgDyn_carry_cap_fails_closed

/-! ## 2. Faithful `tender.c` `ConsoleFsStep` Virtual-FS Actor Harness -/

private structure RgTrace where
  printed      : List String
  readdirPaths : List String
  readReqs     : List (String × UInt64 × UInt64)
  logs         : List (UInt64 × UInt64 × UInt64)
  exitCode     : Option UInt64
  maxWriteSize : Nat
  maxPathSize  : Nat
  deriving BEq, Repr

private def RgTrace.stdout (t : RgTrace) : String :=
  t.printed.foldl (· ++ ·) ""

/-- Slice a `ByteArray` like `linux_fs_sip` (`FsReq.read path off len`). -/
private def sliceFileResp (ba : ByteArray) (off len : UInt64) : FsResp :=
  let total := ba.size
  let o := off.toNat
  let l := len.toNat
  if o ≥ total then
    FsResp.okBytes (UInt64.ofNat total) 0 ByteArray.empty
  else
    let stop := min total (o + l)
    let slice := ba.extract o stop
    FsResp.okBytes (UInt64.ofNat total) 0 slice

private def okDir (s : String) : FsResp :=
  let ba := s.toByteArray
  FsResp.okBytes (UInt64.ofNat ba.size) 0 ba

private def okDirBytes (bs : List UInt8) : FsResp :=
  let ba := ByteArray.mk bs.toArray
  FsResp.okBytes (UInt64.ofNat ba.size) 0 ba

private def fileRespOfStr (s : String) (off len : UInt64) : FsResp :=
  sliceFileResp s.toByteArray off len

/-- Simulate `ixos_actor_entry` driving `runFsRgDyn` against virtual `(dirFs, readFs)` handlers.
- Enforces `path.toByteArray.size ≤ maxRgPathBytes.toNat` on every `FsReq.readdir` and
  `FsReq.read` (aborts with `exitCode = none` if exceeded).
- Enforces `text.toByteArray.size ≤ maxChunkBytes.toNat` on every `consoleWrite` (aborts with
  `exitCode = none` if exceeded).
- `recv 1` delivers **`ConsoleFsEvent.okReply rep 0` (tag 4)** matching `tender.c`.
- `log tag v0 v1` records `(tag, v0, v1)` and delivers `ConsoleFsEvent.init`. -/
private def driveRg
    (dirFs : String → FsResp)
    (readFs : String → UInt64 → UInt64 → FsResp)
    (initEv : ConsoleFsEvent)
    (failSendAt? : Option Nat := none)
    (failRecvAt? : Option Nat := none)
    (failWriteAt? : Option Nat := none)
    (fuel : Nat := 16384) : RgTrace :=
  let rec go (rem : Nat) (st : RgState) (ev : ConsoleFsEvent)
      (pendingResp? : Option FsResp) (sIdx rIdx wIdx : Nat)
      (outRev : List String) (dRev : List String)
      (rdRev : List (String × UInt64 × UInt64))
      (logRev : List (UInt64 × UInt64 × UInt64)) (maxW maxP : Nat) : RgTrace :=
    match rem with
    | 0 =>
      { printed := outRev.reverse, readdirPaths := dRev.reverse,
        readReqs := rdRev.reverse, logs := logRev.reverse,
        exitCode := none, maxWriteSize := maxW, maxPathSize := maxP }
    | k + 1 =>
      match runFsRgDyn st ev with
      | ConsoleFsStep.exit code =>
        { printed := outRev.reverse, readdirPaths := dRev.reverse,
          readReqs := rdRev.reverse, logs := logRev.reverse,
          exitCode := some code, maxWriteSize := maxW, maxPathSize := maxP }
      | ConsoleFsStep.yield next =>
        go k next ConsoleFsEvent.init pendingResp? sIdx rIdx wIdx
          outRev dRev rdRev logRev maxW maxP
      | ConsoleFsStep.log tag v0 v1 next =>
        go k next ConsoleFsEvent.init pendingResp? sIdx rIdx wIdx
          outRev dRev rdRev ((tag, v0, v1) :: logRev) maxW maxP
      | ConsoleFsStep.sendFrozen ch req next =>
        if ch != 0 then
          { printed := outRev.reverse, readdirPaths := dRev.reverse,
            readReqs := rdRev.reverse, logs := logRev.reverse,
            exitCode := none, maxWriteSize := maxW, maxPathSize := maxP }
        else if failSendAt? == some sIdx then
          go k next (ConsoleFsEvent.err 1) pendingResp? (sIdx + 1) rIdx wIdx
            outRev dRev rdRev logRev maxW maxP
        else
          match req with
          | FsReq.readdir path =>
            let psz := path.toByteArray.size
            if psz > maxRgPathBytes.toNat || pathHasUnsafeByte path.toByteArray.data.toList then
              { printed := outRev.reverse, readdirPaths := dRev.reverse,
                readReqs := rdRev.reverse, logs := logRev.reverse,
                exitCode := none, maxWriteSize := maxW, maxPathSize := max maxP psz }
            else
              let rep := dirFs path
              go k next (ConsoleFsEvent.okWord 0) (some rep) (sIdx + 1) rIdx wIdx
                outRev (path :: dRev) rdRev logRev maxW (max maxP psz)
          | FsReq.read path off len =>
            let psz := path.toByteArray.size
            if psz > maxRgPathBytes.toNat || pathHasUnsafeByte path.toByteArray.data.toList then
              { printed := outRev.reverse, readdirPaths := dRev.reverse,
                readReqs := rdRev.reverse, logs := logRev.reverse,
                exitCode := none, maxWriteSize := maxW, maxPathSize := max maxP psz }
            else
              let rep := readFs path off len
              go k next (ConsoleFsEvent.okWord 0) (some rep) (sIdx + 1) rIdx wIdx
                outRev dRev ((path, off, len) :: rdRev) logRev maxW (max maxP psz)
          | _ =>
            { printed := outRev.reverse, readdirPaths := dRev.reverse,
              readReqs := rdRev.reverse, logs := logRev.reverse,
              exitCode := none, maxWriteSize := maxW, maxPathSize := maxP }
      | ConsoleFsStep.recv ch next =>
        if ch != 1 then
          { printed := outRev.reverse, readdirPaths := dRev.reverse,
            readReqs := rdRev.reverse, logs := logRev.reverse,
            exitCode := none, maxWriteSize := maxW, maxPathSize := maxP }
        else if failRecvAt? == some rIdx then
          go k next (ConsoleFsEvent.err 1) none sIdx (rIdx + 1) wIdx
            outRev dRev rdRev logRev maxW maxP
        else
          match pendingResp? with
          | some rep =>
            go k next (ConsoleFsEvent.okReply rep 0) none sIdx (rIdx + 1) wIdx
              outRev dRev rdRev logRev maxW maxP
          | none =>
            go k next (ConsoleFsEvent.err 1) none sIdx (rIdx + 1) wIdx
              outRev dRev rdRev logRev maxW maxP
      | ConsoleFsStep.consoleWrite text next =>
        let sz := text.toByteArray.size
        if sz > maxChunkBytes.toNat then
          { printed := outRev.reverse, readdirPaths := dRev.reverse,
            readReqs := rdRev.reverse, logs := logRev.reverse,
            exitCode := none, maxWriteSize := max maxW sz, maxPathSize := maxP }
        else if failWriteAt? == some wIdx then
          go k next (ConsoleFsEvent.err 1) pendingResp? sIdx rIdx (wIdx + 1)
            outRev dRev rdRev logRev (max maxW sz) maxP
        else
          go k next (ConsoleFsEvent.okWord 0) pendingResp? sIdx rIdx (wIdx + 1)
            (text :: outRev) dRev rdRev logRev (max maxW sz) maxP
      | _ =>
        { printed := outRev.reverse, readdirPaths := dRev.reverse,
          readReqs := rdRev.reverse, logs := logRev.reverse,
          exitCode := none, maxWriteSize := maxW, maxPathSize := maxP }
  go fuel RgState.init initEv none 0 0 0 [] [] [] [] 0 0

private def patEv (needle : String) : ConsoleFsEvent :=
  ConsoleFsEvent.okCfg (StreamConfig.pattern needle) 0

private def repeatChar (c : Char) (n : Nat) : String :=
  String.ofList (List.replicate n c)

private def pad3 (n : Nat) : String :=
  let s := toString n
  if s.length == 1 then "00" ++ s
  else if s.length == 2 then "0" ++ s
  else s

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ix-rg]: {name}")
  IO.println s!"PASS [ix-rg]: {name}"

/-! ## 3. Positive & Adversarial Executable Test Suite -/

def runTests : IO Unit := do
  -- 1. Multi-file nested directory search (unsorted readdir -> files first, then dirs,
  --    ascending bytesLexLt; exact "<relPath>:<lineNo>:<line>\n" formatting).
  let nestedDirs : String → FsResp
    | "."        => okDir "D 0 sub_b\nF 30 z.txt\nD 0 sub_a\nF 20 a.txt\n"
    | "sub_a"    => okDir "D 0 deep\nF 15 note.txt\n"
    | "sub_a/deep" => okDir "F 12 leaf.txt\n"
    | "sub_b"    => okDir "F 18 beta.txt\n"
    | _          => FsResp.err errNoEnt
  let nestedFiles : String → UInt64 → UInt64 → FsResp
    | "a.txt", off, len =>
      fileRespOfStr "alpha foo\nno match\nsecond foo line\n" off len
    | "z.txt", off, len =>
      fileRespOfStr "nothing here\nfoo at line 2\n" off len
    | "sub_a/note.txt", off, len =>
      fileRespOfStr "foo in sub_a\n" off len
    | "sub_a/deep/leaf.txt", off, len =>
      fileRespOfStr "line1\nline2\ndeep foo!\n" off len
    | "sub_b/beta.txt", off, len =>
      fileRespOfStr "unrelated text\n" off len
    | _, _, _ => FsResp.err errNoEnt
  let tNested := driveRg nestedDirs nestedFiles (patEv "foo")
  let expectedNested :=
    "a.txt:1:alpha foo\n" ++
    "a.txt:3:second foo line\n" ++
    "z.txt:2:foo at line 2\n" ++
    "sub_a/note.txt:1:foo in sub_a\n" ++
    "sub_a/deep/leaf.txt:3:deep foo!\n"
  check "nested multi-file search renders deterministic files-first sorted matches, logs (725,5,5), exits 0"
    (tNested.stdout == expectedNested &&
     tNested.readdirPaths == [".", "sub_a", "sub_a/deep", "sub_b"] &&
     tNested.logs == [(725, 5, 5)] &&
     tNested.exitCode == some 0 &&
     tNested.maxWriteSize ≤ maxChunkBytes.toNat &&
     tNested.maxPathSize ≤ maxRgPathBytes.toNat)

  -- 2. MockFS single-file search (`"F 21 hello.txt\n"`).
  let mockDirs : String → FsResp
    | _ => okDir "F 21 hello.txt\n"
  let mockFiles : String → UInt64 → UInt64 → FsResp
    | "hello.txt", off, len => fileRespOfStr "Hello from IxOS Mock!\n" off len
    | _, _, _ => FsResp.err errNoEnt
  let tMock := driveRg mockDirs mockFiles (patEv "IxOS")
  check "MockFS search matches hello.txt line 1, logs (725,1,1), exits 0"
    (tMock.stdout == "hello.txt:1:Hello from IxOS Mock!\n" &&
     tMock.logs == [(725, 1, 1)] &&
     tMock.exitCode == some 0)

  -- 3. Multi-chunk (> 10 KB) file with needle split RIGHT ACROSS the 4,093B chunk boundary!
  --    Line 1: 4,000 'x' + "\n" (4,001 bytes: offsets 0..4000)
  --    Line 2: 87 'y' + "BOUNDARY_HIT" + " end\n"
  --            "BOUND" sits at offsets 4088..4092 (end of chunk 0: 0..4092)
  --            "ARY_HIT" sits at offsets 4093..4099 (start of chunk 1: 4093..8185)
  --    Line 3: 5,000 'z' + "\n" (spans chunk 1 -> chunk 2)
  --    Line 4: "tail BOUNDARY_HIT" (in chunk 2, NO trailing newline!)
  let line1 := repeatChar 'x' 4000 ++ "\n"
  let line2 := repeatChar 'y' 87 ++ "BOUNDARY_HIT end\n"
  let line3 := repeatChar 'z' 5000 ++ "\n"
  let line4 := "tail BOUNDARY_HIT"
  let bigContent := line1 ++ line2 ++ line3 ++ line4
  let bigDirs : String → FsResp
    | "." => okDir s!"F {bigContent.toByteArray.size} big.log\n"
    | _   => FsResp.err errNoEnt
  let bigFiles : String → UInt64 → UInt64 → FsResp
    | "big.log", off, len => fileRespOfStr bigContent off len
    | _, _, _ => FsResp.err errNoEnt
  let tBig := driveRg bigDirs bigFiles (patEv "BOUNDARY_HIT")
  let expectedBig :=
    "big.log:2:" ++ line2 ++
    "big.log:4:" ++ line4 ++ "\n"
  let (specOut, specMatches) :=
    rgAll "big.log".toByteArray.data.toList "BOUNDARY_HIT".toByteArray.data.toList
      bigContent.toByteArray.data.toList
  check "multi-chunk (>10KB) file with needle split across 4,093B boundary + trailing no-NL matches rgAll exactly"
    (bigContent.toByteArray.size > 9000 &&
     tBig.readReqs == [("big.log", 0, 4093), ("big.log", 4093, 4093), ("big.log", 8186, 4093)] &&
     tBig.stdout == expectedBig &&
     tBig.stdout == strOfBytes specOut &&
     specMatches == 2 &&
     tBig.logs == [(725, 2, 1)] &&
     tBig.exitCode == some 0 &&
     tBig.maxWriteSize ≤ maxChunkBytes.toNat)

  -- 4. Trailing line without `\n` (matching vs non-matching) & empty 0-byte file.
  let trailDirs : String → FsResp
    | "." => okDir "F 0 empty.txt\nF 11 match_nonl\nF 10 miss_nonl\n"
    | _   => FsResp.err errNoEnt
  let trailFiles : String → UInt64 → UInt64 → FsResp
    | "empty.txt", off, len  => fileRespOfStr "" off len
    | "match_nonl", off, len => fileRespOfStr "a\nhit_no_nl" off len
    | "miss_nonl", off, len  => fileRespOfStr "a\nplain_end" off len
    | _, _, _ => FsResp.err errNoEnt
  let tTrail := driveRg trailDirs trailFiles (patEv "hit")
  check "trailing line without \\n appends \\n on match; empty 0B file counted in filesSearched"
    (tTrail.stdout == "match_nonl:2:hit_no_nl\n" &&
     tTrail.logs == [(725, 1, 3)] &&
     tTrail.exitCode == some 0)

  -- 5. Zero matches (`exit 0`, 0 stdout, `tag=725 (0, N)`).
  let tZero := driveRg nestedDirs nestedFiles (patEv "NONEXISTENT_NEEDLE")
  check "zero matches emits 0 stdout, logs (725,0,5), exits 0"
    (tZero.printed == [] &&
     tZero.stdout == "" &&
     tZero.logs == [(725, 0, 5)] &&
     tZero.exitCode == some 0)

  -- 6. Empty root directory (`exit 0`, 0 stdout, `tag=725 (0, 0)`).
  let emptyDirs : String → FsResp
    | "." => okDir ""
    | _   => FsResp.err errNoEnt
  let tEmpty := driveRg emptyDirs (fun _ _ _ => FsResp.err errNoEnt) (patEv "abc")
  check "empty root dir emits 0 stdout, logs (725,0,0), exits 0"
    (tEmpty.printed == [] &&
     tEmpty.readdirPaths == ["."] &&
     tEmpty.logs == [(725, 0, 0)] &&
     tEmpty.exitCode == some 0)

  -- 7. Depth cap (`maxRgDepth = 16`): 20-deep chain scans depths 0..16 (17 dirs, 17 files)
  --    and refuses to descend to depth 17.
  let mkDeepPath (n : Nat) : String :=
    if n == 0 then "."
    else String.intercalate "/" (List.replicate n "d")
  let deepDirs (p : String) : FsResp :=
    let depth := if p == "." then 0 else (p.splitOn "/").length
    if depth < 20 then okDir "F 4 f.txt\nD 0 d\n"
    else okDir "F 4 f.txt\n"
  let deepFiles (_p : String) (off len : UInt64) : FsResp :=
    fileRespOfStr "hit\n" off len
  let tDeep := driveRg deepDirs deepFiles (patEv "hit")
  check "depth cap (maxRgDepth=16) scans depths 0..16 (17 dirs, 17 files) and stops before depth 17"
    (tDeep.readdirPaths.length == 17 &&
     !(tDeep.readdirPaths.contains (mkDeepPath 17)) &&
     tDeep.logs == [(725, 17, 17)] &&
     tDeep.exitCode == some 0)

  -- 8. Dir cap (`maxRgDirs = 128`): root + 140 subdirs caps total `readdir` RPCs at 128.
  let manyDirListing : String :=
    ((List.range 140).map fun i => s!"D 0 d{pad3 i}\n").foldl (· ++ ·) ""
  let manyDirs : String → FsResp
    | "." => okDir manyDirListing
    | _   => okDir "F 4 h.txt\n"
  let manyDirFiles (_p : String) (off len : UInt64) : FsResp :=
    fileRespOfStr "hit\n" off len
  let tManyDirs := driveRg manyDirs manyDirFiles (patEv "hit")
  check "dir cap (maxRgDirs=128) caps total readdir RPCs at 128 (root + 127 subdirs)"
    (tManyDirs.readdirPaths.length == 128 &&
     tManyDirs.logs == [(725, 127, 127)] &&
     tManyDirs.exitCode == some 0)

  -- 9. File cap (`maxRgFiles = 256`): 270 matching files in root + extra subdir caps
  --    searched files at 256 and skips extra subdir cleanly.
  let manyFileListing : String :=
    (((List.range 270).map fun i => s!"F 4 f{pad3 i}\n").foldl (· ++ ·) "") ++ "D 0 extra\n"
  let manyFilesDir : String → FsResp
    | "." => okDir manyFileListing
    | _   => okDir "F 4 never.txt\n"
  let manyFilesRead (_p : String) (off len : UInt64) : FsResp :=
    fileRespOfStr "hit\n" off len
  let tManyFiles := driveRg manyFilesDir manyFilesRead (patEv "hit")
  check "file cap (maxRgFiles=256) caps searched files at 256 and skips remaining files/subdirs"
    (tManyFiles.readdirPaths == ["."] &&
     tManyFiles.readReqs.length == 256 &&
     tManyFiles.logs == [(725, 256, 256)] &&
     tManyFiles.exitCode == some 0)

  -- 10. Exact path cap (`maxRgPathBytes = 249`): 249B file & 249B dir accepted; 250B file
  --     & 250B dir skipped cleanly without sending > 249B FsReq.
  let f249 := repeatChar 'a' 249
  let f250 := repeatChar 'b' 250
  let d249 := repeatChar 'c' 249
  let d250 := repeatChar 'd' 250
  let capDirs : String → FsResp
    | "." => okDir s!"F 4 {f249}\nF 4 {f250}\nD 0 {d249}\nD 0 {d250}\n"
    | p =>
      if p == d249 then okDir "F 4 too_long_child\n"
      else FsResp.err errNoEnt
  let capFiles (p : String) (off len : UInt64) : FsResp :=
    if p == f249 then fileRespOfStr "hit\n" off len
    else FsResp.err errNoEnt
  let tCap := driveRg capDirs capFiles (patEv "hit")
  check "path cap accepts exact 249B file/dir and skips 250B file/dir and >249B child cleanly"
    (tCap.readdirPaths == [".", d249] &&
     tCap.readReqs == [(f249, 0, 4093)] &&
     tCap.stdout == s!"{f249}:1:hit\n" &&
     tCap.maxPathSize == 249 &&
     tCap.logs == [(725, 1, 1)] &&
     tCap.exitCode == some 0)

  -- 11. Root `FsResp.err` propagation (`tag=709`, exit `e`, zero stdout).
  let errRootDirs : String → FsResp
    | _ => FsResp.err errAcces
  let tRootErr := driveRg errRootDirs (fun _ _ _ => FsResp.err errAcces) (patEv "x")
  check "root FsResp.err (EACCES=13) emits 0 stdout, logs (709,13,0), exits 13"
    (tRootErr.printed == [] &&
     tRootErr.logs == [(709, errAcces, 0)] &&
     tRootErr.exitCode == some errAcces)

  -- 12. Unreadable subdir, unreadable file, and mid-file chunk error skipped cleanly.
  let skipDirs : String → FsResp
    | "."      => okDir "F 5 a.txt\nF 5 bad.txt\nF 5000 miderr.txt\nD 0 secret\nD 0 okdir\n"
    | "secret" => FsResp.err errAcces
    | "okdir"  => okDir "F 5 c.txt\n"
    | _        => FsResp.err errNoEnt
  let midChunk0 := "hit_chunk0\n" ++ repeatChar 'm' 4082
  let skipFiles : String → UInt64 → UInt64 → FsResp
    | "a.txt", off, len      => fileRespOfStr "hit_a\n" off len
    | "bad.txt", _, _        => FsResp.err errAcces
    | "miderr.txt", off, _   =>
      if off == 0 then FsResp.okBytes 5000 0 midChunk0.toByteArray
      else FsResp.err errAcces
    | "okdir/c.txt", off, len => fileRespOfStr "hit_c\n" off len
    | _, _, _                => FsResp.err errNoEnt
  let tSkip := driveRg skipDirs skipFiles (patEv "hit")
  check "unreadable subdir/file and mid-file chunk error skipped cleanly; remaining files searched"
    (tSkip.stdout == "a.txt:1:hit_a\nmiderr.txt:1:hit_chunk0\nokdir/c.txt:1:hit_c\n" &&
     tSkip.logs == [(725, 3, 3)] &&
     tSkip.exitCode == some 0)

  -- 13. Oversized > 4,093B match line lazy slicing (every `consoleWrite` ≤ 4,093B) +
  --     non-ASCII byte (`0xFF`) sanitization to `'?'`.
  let longPrefix := repeatChar 'p' 2500
  let longSuffix := repeatChar 'q' 3000
  let longLineBytes : List UInt8 :=
    longPrefix.toByteArray.data.toList ++
    "MEGA_HIT".toByteArray.data.toList ++
    [255] ++
    longSuffix.toByteArray.data.toList ++
    [10]
  let longLineBa := ByteArray.mk longLineBytes.toArray
  let longDirs : String → FsResp
    | "." => okDir s!"F {longLineBa.size} wide.txt\n"
    | _   => FsResp.err errNoEnt
  let longFiles : String → UInt64 → UInt64 → FsResp
    | "wide.txt", off, len => sliceFileResp longLineBa off len
    | _, _, _ => FsResp.err errNoEnt
  let tWide := driveRg longDirs longFiles (patEv "MEGA_HIT")
  let expectedWide :=
    "wide.txt:1:" ++ longPrefix ++ "MEGA_HIT?" ++ longSuffix ++ "\n"
  check ">4,093B match line lazily sliced into ≤4,093B consoleWrites with non-ASCII sanitized"
    (tWide.printed.length == 2 &&
     tWide.maxWriteSize == maxChunkBytes.toNat &&
     tWide.stdout == expectedWide &&
     tWide.logs == [(725, 1, 1)] &&
     tWide.exitCode == some 0)

  -- 14. Adversarial `totalSize ≥ 2^63` & `off + got ≥ 2^63` overflow fail closed with
  --     `log (709, 22, 0)`, `exit 22` (NOT silent EOF!); zero-byte `got = 0` mid-read
  --     terminates cleanly and flushes carry.
  let bigBit63 : UInt64 := ((1 : UInt64) <<< (63 : UInt64)) + 100
  let u63Bit : UInt64 := (1 : UInt64) <<< (63 : UInt64)
  let tHuge63 := driveRg (fun _ => okDir "F 10 huge63.txt\n")
    (fun _ _ _ => FsResp.okBytes bigBit63 0 "hit_63".toByteArray) (patEv "hit")
  let shrunkDirs : String → FsResp
    | "." => okDir "F 5000 shrunk.txt\n"
    | _   => FsResp.err errNoEnt
  let shrunkFiles : String → UInt64 → UInt64 → FsResp
    | "shrunk.txt", off, _ =>
      if off == 0 then FsResp.okBytes 5000 0 "hit_shrunk".toByteArray
      else FsResp.okBytes 5000 0 ByteArray.empty
    | _, _, _ => FsResp.err errNoEnt
  let tShrunk := driveRg shrunkDirs shrunkFiles (patEv "hit")
  -- Direct step-level sum-overflow check: `f.off = 2^63 - 5`, `got = 10` -> `u64AddChecked63` = none -> log 709 22 0!
  let overCtx : RgCtx :=
    { needle := [104, 105, 116], dirsVisited := 1, filesVisited := 1,
      filesSearched := 1, totalMatches := 0, work := [] }
  let overFile : RgFile :=
    { relPath := "a.txt".toByteArray.data.toList, off := u63Bit - 5, lineNo := 1,
      carry := [], started := true }
  let stepOverSum := runFsRgDyn (RgState.waitReadResp overCtx overFile)
    (ConsoleFsEvent.okReply (FsResp.okBytes (u63Bit - 1) 0 "0123456789".toByteArray) 0)
  let isLog709Inval : ConsoleFsStep RgState → Bool
    | ConsoleFsStep.log 709 22 0 (RgState.done 22) => true
    | _ => false
  let fiveE18 : UInt64 := 5000000000000000000
  check "adversarial >= 2^63 totalSize/sum overflow fails closed (exit 22); got=0 terminates cleanly"
    (tHuge63.exitCode == some errInval &&
     tHuge63.logs == [(709, errInval, 0)] &&
     tHuge63.printed == [] &&
     isLog709Inval stepOverSum &&
     u64AddChecked63 fiveE18 fiveE18 == none &&
     tShrunk.readReqs == [("shrunk.txt", 0, 4093), ("shrunk.txt", 10, 4093)] &&
     tShrunk.stdout == "shrunk.txt:1:hit_shrunk\n" &&
     tShrunk.logs == [(725, 1, 1)] &&
     tShrunk.exitCode == some 0)

  -- 15. Adversarial `readdir` wire edge cases (missing trailing `\n`, blank, `.`/`..`,
  --     unknown kind `'L'`, malformed lines, filename with spaces).
  let weirdDirs : String → FsResp
    | "." =>
      okDirBytes
        ("\nD 0 .\nD 0 ..\nL 10 sym\nX bad\nF  noname\nF 5 my file.txt\nF 4 tail.txt").toByteArray.data.toList
    | _ => FsResp.err errNoEnt
  let weirdFiles : String → UInt64 → UInt64 → FsResp
    | "my file.txt", off, len => fileRespOfStr "hit space\n" off len
    | "tail.txt", off, len    => fileRespOfStr "hit tail" off len
    | _, _, _                 => FsResp.err errNoEnt
  let tWeird := driveRg weirdDirs weirdFiles (patEv "hit")
  check "readdir wire edge cases (no trailing \\n, ./.., unknown kinds, spaces in names)"
    (tWeird.stdout == "my file.txt:1:hit space\ntail.txt:1:hit tail\n" &&
     tWeird.logs == [(725, 2, 2)] &&
     tWeird.exitCode == some 0)

  -- 16. Adversarial bad startup configs (empty needle, `.file`, `.pair`, bare `init`, `okWord`).
  let badEvents : List ConsoleFsEvent :=
    [ patEv "",
      ConsoleFsEvent.okCfg (StreamConfig.file "a.txt") 0,
      ConsoleFsEvent.okCfg (StreamConfig.pair "a" "b") 0,
      ConsoleFsEvent.init,
      ConsoleFsEvent.okWord 0 ]
  let allBadOk := badEvents.all fun ev =>
    let t := driveRg nestedDirs nestedFiles ev
    t.exitCode == some errInval &&
    t.readdirPaths == [] &&
    t.readReqs == [] &&
    t.printed == [] &&
    t.logs == []
  check "bad startup configs (empty needle, .file, .pair, init, okWord) exit 22 with 0 FS RPCs"
    allBadOk

  -- 17. Adversarial IPC errors (`EPIPE = 32`), unexpected `FsResp` (`91`), and
  --     `consoleWrite` error (`91`).
  let tSendErr := driveRg nestedDirs nestedFiles (patEv "foo") (failSendAt? := some 0)
  let tRecvDirErr := driveRg nestedDirs nestedFiles (patEv "foo") (failRecvAt? := some 0)
  let tRecvFileErr := driveRg nestedDirs nestedFiles (patEv "foo") (failRecvAt? := some 1)
  let tBadDirResp := driveRg (fun _ => FsResp.okUnit 0) nestedFiles (patEv "foo")
  let tBadFileResp := driveRg mockDirs (fun _ _ _ => FsResp.okUnit 0) (patEv "IxOS")
  let tWriteErr := driveRg mockDirs mockFiles (patEv "IxOS") (failWriteAt? := some 0)
  check "IPC send/recv errors exit 32; unexpected FsResp and consoleWrite errors exit 91"
    (tSendErr.exitCode == some 32 &&
     tRecvDirErr.exitCode == some 32 &&
     tRecvFileErr.exitCode == some 32 &&
     tBadDirResp.exitCode == some 91 &&
     tBadFileResp.exitCode == some 91 &&
     tWriteErr.exitCode == some 91)

  -- 18. Adversarial path-aliasing & malformed entry-name test:
  --     Directory contains BOTH non-ASCII "café" ([99,97,102,0xC3,0xA9]) + sibling "caf??"
  --     AND non-ASCII subdir "diré" ([100,105,114,0xC3,0xA9]) + sibling "dir??", plus
  --     malformed entries containing embedded '/', NUL 0, '\\', DEL 127, and TAB 9.
  --     Verifies "café", "diré", and malformed entries are skipped cleanly, "caf??" is read
  --     EXACTLY once, "dir??" is scanned EXACTLY once, and totalMatches/filesSearched have
  --     zero aliasing or duplication.
  let cafeNonAscii : List UInt8 := [99, 97, 102, 0xC3, 0xA9]
  let direNonAscii : List UInt8 := [100, 105, 114, 0xC3, 0xA9]
  let nulName      : List UInt8 := [99, 97, 102, 0, 120]
  let bsName       : List UInt8 := [98, 97, 100, 92, 110]
  let delName      : List UInt8 := [98, 97, 100, 127, 120]
  let tabName      : List UInt8 := [98, 97, 100, 9, 120]
  let aliasRootBytes : List UInt8 :=
    ("F 8 ").toByteArray.data.toList ++ cafeNonAscii ++ [10] ++
    ("F 8 caf??\n").toByteArray.data.toList ++
    ("D 0 ").toByteArray.data.toList ++ direNonAscii ++ [10] ++
    ("D 0 dir??\n").toByteArray.data.toList ++
    ("F 8 sub/evil.txt\n").toByteArray.data.toList ++
    ("D 0 nested/dir\n").toByteArray.data.toList ++
    ("F 8 ").toByteArray.data.toList ++ nulName ++ [10] ++
    ("F 8 ").toByteArray.data.toList ++ bsName ++ [10] ++
    ("F 8 ").toByteArray.data.toList ++ delName ++ [10] ++
    ("F 8 ").toByteArray.data.toList ++ tabName ++ [10]
  let aliasDirs : String → FsResp
    | "."     => okDirBytes aliasRootBytes
    | "dir??" => okDir "F 8 inside.txt\n"
    | _       => okDir "F 15 SHOULD_NOT_SCAN\n"
  let aliasFiles : String → UInt64 → UInt64 → FsResp
    | "caf??", off, len            => fileRespOfStr "hit caf\n" off len
    | "dir??/inside.txt", off, len => fileRespOfStr "hit dir\n" off len
    | _, off, len                  => fileRespOfStr "SHOULD_NOT_READ hit\n" off len
  let tAlias := driveRg aliasDirs aliasFiles (patEv "hit")
  check "non-ASCII café/diré and NUL/'/'/'\\'/ctrl entries skipped; caf?? read once, dir?? scanned once"
    (tAlias.readdirPaths == [".", "dir??"] &&
     tAlias.readReqs == [("caf??", 0, 4093), ("dir??/inside.txt", 0, 4093)] &&
     tAlias.stdout == "caf??:1:hit caf\ndir??/inside.txt:1:hit dir\n" &&
     tAlias.logs == [(725, 2, 2)] &&
     tAlias.exitCode == some 0)

  -- 19. Direct arbitrary-state guard check: even if crafted states contain non-ASCII or NUL
  --     relPaths in worklist or continueRead, `runFsRgDyn` skips them with zero FS RPCs.
  let craftedCtx : RgCtx :=
    { needle := [104, 105, 116]
      dirsVisited := 1
      filesVisited := 0
      filesSearched := 0
      totalMatches := 0
      work := [RgWork.searchFile cafeNonAscii, RgWork.scanDir 1 direNonAscii,
               RgWork.searchFile nulName] }
  let craftedFile : RgFile :=
    { relPath := cafeNonAscii, off := 4093, lineNo := 2, carry := [], started := true }
  let stepCraftedWork :=
    runFsRgDyn (RgState.afterWrite [] (RgWriteCont.finishFile craftedCtx)) (ConsoleFsEvent.okWord 0)
  let stepCraftedCont :=
    runFsRgDyn (RgState.afterWrite [] (RgWriteCont.continueRead craftedCtx craftedFile))
      (ConsoleFsEvent.okWord 0)
  let isLog725 : ConsoleFsStep RgState → Bool
    | ConsoleFsStep.log 725 0 0 (RgState.done 0) => true
    | _ => false
  check "arbitrary-state unsafe relPaths skipped by stepWork & issueRead with zero FS RPCs"
    (isLog725 stepCraftedWork && isLog725 stepCraftedCont)

  -- 20. Adversarial `\r`-aliasing attack (`"F 5 secret\r\n"` & `"f 5 secret\r\n"` alongside
  --     `"F 5 secret\n"`, and `"D 0 dir\r\n"` alongside `"D 0 dir\n"`):
  --     trailing `\r` entries rejected fail-closed so `"secret"` is read ONCE and `"dir"` scanned ONCE!
  let crDirs : String → FsResp
    | "."   => okDir "F 5 secret\r\nf 5 secret\r\nF 5 secret\nD 0 dir\r\nD 0 dir\n"
    | "dir" => okDir "F 5 inner.txt\n"
    | _     => FsResp.err errNoEnt
  let crFiles : String → UInt64 → UInt64 → FsResp
    | "secret", off, len        => fileRespOfStr "hit secret\n" off len
    | "dir/inner.txt", off, len => fileRespOfStr "hit inner\n" off len
    | _, _, _                   => FsResp.err errNoEnt
  let tCr := driveRg crDirs crFiles (patEv "hit")
  check "adversarial \\r-aliasing entries rejected fail-closed (secret read once, dir scanned once)"
    (tCr.readdirPaths == [".", "dir"] &&
     tCr.readReqs == [("secret", 0, 4093), ("dir/inner.txt", 0, 4093)] &&
     tCr.stdout == "secret:1:hit secret\ndir/inner.txt:1:hit inner\n" &&
     tCr.logs == [(725, 2, 2)] &&
     tCr.exitCode == some 0 &&
     parseReaddirLine "F 5 secret\r".toByteArray.data.toList == none &&
     parseReaddirLine "D 0 dir\r".toByteArray.data.toList == none)

  -- 21. Runaway single-line carry cap (`maxRgLineBytes = 65536`):
  --     - 65,536B newline-free file succeeds cleanly at exact boundary (`exit 0`),
  --     - 100,000B newline-free file fails closed cleanly with `log (709, 12, 0)`, `exit 12`
  --       (`errNoMem`) as soon as `carry > 65,536` (at chunk 17, without reading chunks 18..25)!
  let exact64kStr := "HIT" ++ repeatChar 'a' (65536 - 3)
  let tExact64k := driveRg
    (fun _ => okDir "F 65536 ok64k.txt\n")
    (fun p off len => if p == "ok64k.txt" then fileRespOfStr exact64kStr off len else FsResp.err errNoEnt)
    (patEv "HIT")
  let runawayStr := repeatChar 'x' 100000
  let tRunaway := driveRg
    (fun _ => okDir "F 100000 huge_nonl.bin\n")
    (fun p off len => if p == "huge_nonl.bin" then fileRespOfStr runawayStr off len else FsResp.err errNoEnt)
    (patEv "HIT")
  check "single-line carry cap (maxRgLineBytes=65536): 65,536B ok; 100,000B newline-free exits 12 (ENOMEM)"
    (tExact64k.exitCode == some 0 &&
     tExact64k.logs == [(725, 1, 1)] &&
     tExact64k.stdout == "ok64k.txt:1:" ++ exact64kStr ++ "\n" &&
     tExact64k.maxWriteSize ≤ maxChunkBytes.toNat &&
     tRunaway.exitCode == some errNoMem &&
     tRunaway.logs == [(709, errNoMem, 0)] &&
     tRunaway.printed == [] &&
     tRunaway.readReqs.length == 17)

end IxOSTests.Util.RgTest
