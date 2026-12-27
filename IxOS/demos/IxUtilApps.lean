import IxOS.Util.Print
import IxOS.Util.Nl
import IxOS.Util.Head
import IxOS.Util.Tail
import IxOS.Util.Lines
import IxOS.Util.Grepn
import IxOS.Util.Grepv
import IxOS.Util.Lower
import IxOS.Util.Replace
import IxOS.Util.Cut
import IxOS.Util.Uniq
import IxOS.Util.Cksum
import IxOS.Util.Tree
import IxOS.Util.Append
import IxOS.Util.Concat
import IxOS.Util.Echo
import IxOS.Util.Touch
import IxOS.Util.Cp
import IxOS.Util.Hexdump
import IxOS.Util.Mkdirp
import IxOS.Util.Du
import IxOS.Util.Count
import IxOS.Util.Rmr
import IxOS.Util.Cmp
import IxOS.Util.Diff
import IxOS.Util.Find
import IxOS.Util.Rg
import IxOS.Util.Dellines
import IxOS.Util.Tr
import IxOS.Util.Sort
import IxOS.Util.Bytes

/-!
# 100% Pure-Ix Shell Utility SIP Entrypoints (`IxUtilApps.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `lake -d IxOS env ix compile` ->
`ixcc compile --ixos --replay-only` -> `ixos-compile pack` (**ZERO C in any utility!**).
Each utility is packed into its own compact `.ixsip` in Store for on-demand Shell loading.
-/

set_option autoImplicit false

namespace IxUtilMod

open IxOS.Stream
open IxOS.Util
open IxOS.Util.Print
open IxOS.Util.Nl
open IxOS.Util.Head
open IxOS.Util.Tail
open IxOS.Util.Lines
open IxOS.Util.Grepn
open IxOS.Util.Grepv
open IxOS.Util.Lower
open IxOS.Util.Replace
open IxOS.Util.Cut
open IxOS.Util.Uniq
open IxOS.Util.Cksum
open IxOS.Util.Tree
open IxOS.Util.Append
open IxOS.Util.Concat
open IxOS.Util.Echo
open IxOS.Util.Touch
open IxOS.Util.Cp
open IxOS.Util.Hexdump
open IxOS.Util.Mkdirp
open IxOS.Util.Du
open IxOS.Util.Count
open IxOS.Util.Rmr
open IxOS.Util.Cmp
open IxOS.Util.Diff
open IxOS.Util.Find
open IxOS.Util.Rg
open IxOS.Util.Dellines
open IxOS.Util.Tr
open IxOS.Util.Sort
open IxOS.Util.Bytes

/-- `ix-print`: zero-FS streaming console stdout sink (`capStreamWc`). -/
def printStep (st : PrintState) (ev : StreamActorEvent) : ConsoleStreamStep PrintState :=
  runStreamPrint st ev

/-- `ix-nl`: O(1)-state 1-indexed streaming line-numbering transform (`capStreamXform`). -/
def nlStep (st : NlState) (ev : StreamActorEvent) : StreamActorStep NlState :=
  runStreamNl st ev

/-- `ix-head`: parameterized first-`<N>`-lines streaming filter (`capStreamXformDyn`). -/
def headStep (st : HeadState) (ev : StreamActorEvent) : StreamActorStep HeadState :=
  runStreamHeadDyn st ev

/-- `ix-tail`: parameterized last-`<N>`-lines streaming filter (`capStreamXformDyn`). -/
def tailStep (st : TailState) (ev : StreamActorEvent) : StreamActorStep TailState :=
  runStreamTailDyn st ev

/-- `ix-lines`: O(1)-state 1-indexed inclusive line-range extractor (`capStreamXformPair`). -/
def linesStep (st : LinesState) (ev : StreamActorEvent) : StreamActorStep LinesState :=
  runStreamLinesPair st ev

/-- `ix-grepn`: parameterized line-numbered pattern filter (`capStreamXformDyn`). -/
def grepnStep (st : GrepnState) (ev : StreamActorEvent) : StreamActorStep GrepnState :=
  runStreamGrepnDyn st ev

/-- `ix-grepv`: parameterized inverted pattern filter (`capStreamXformDyn`). -/
def grepvStep (st : GrepvState) (ev : StreamActorEvent) : StreamActorStep GrepvState :=
  runStreamGrepvDyn st ev

/-- `ix-lower`: lossless streaming ASCII lowercase transform (`capStreamXform`). -/
def lowerStep (st : LowerState) (ev : StreamActorEvent) : StreamActorStep LowerState :=
  runStreamLower st ev

/-- `ix-replace`: streaming literal substring find-and-replace (`capStreamXformPair`). -/
def replaceStep (st : ReplaceState) (ev : StreamActorEvent) : StreamActorStep ReplaceState :=
  runStreamReplacePair st ev

/-- `ix-cut`: O(1)-state delimiter-based 1-indexed field extractor (`capStreamXformPair`). -/
def cutStep (st : CutState) (ev : StreamActorEvent) : StreamActorStep CutState :=
  runStreamCutPair st ev

/-- `ix-uniq`: streaming consecutive duplicate-line deduplicator (`capStreamXform`). -/
def uniqStep (st : UniqState) (ev : StreamActorEvent) : StreamActorStep UniqState :=
  runStreamUniq st ev

/-- `ix-cksum`: zero-FS streaming 64-bit FNV-1a checksum console sink (`capStreamWc`). -/
def cksumStep (st : CksumState) (ev : StreamActorEvent) : ConsoleStreamStep CksumState :=
  runStreamCksum st ev

/-- `ix-tree`: capability-scoped recursive directory tree actor (`capFsActor`). -/
def treeStep (st : TreeState) (ev : ConsoleFsEvent) : ConsoleFsStep TreeState :=
  runFsTree st ev

/-- `ix-append`: parameterized non-truncating file append sink (`capStreamSinkDyn`). -/
def appendStep (st : AppendState) (ev : BridgeActorEvent) : BridgeActorStep AppendState :=
  runFsAppendDyn st ev

/-- `ix-concat`: parameterized two-file concatenation stream source (`capStreamSrcPair`). -/
def concatStep (st : ConcatState) (ev : BridgeActorEvent) : BridgeActorStep ConcatState :=
  runFsConcatPair st ev

/-- `ix-echo`: zero-FS literal byte stream source (`capStreamSrcLit`). -/
def echoStep (st : EchoState) (ev : StreamActorEvent) : StreamActorStep EchoState :=
  runStreamEchoLit st ev

/-- `ix-touch`: capability-scoped non-destructive file creation actor (`capFsActorDyn`). -/
def touchStep (st : TouchState) (ev : ConsoleFsEvent) : ConsoleFsStep TouchState :=
  runFsTouchDyn st ev

/-- `ix-cp`: capability-scoped multi-chunk file copy actor (`capFsActorPair`). -/
def cpStep (st : CpState) (ev : ConsoleFsEvent) : ConsoleFsStep CpState :=
  runFsCpPair st ev

/-- `ix-hexdump`: O(1)-carry canonical 16-byte/line hex+ASCII stream transform (`capStreamXform`). -/
def hexdumpStep (st : HexdumpState) (ev : StreamActorEvent) : StreamActorStep HexdumpState :=
  runStreamHexdump st ev

/-- `ix-mkdirp`: capability-scoped nested directory creation actor (`capFsActorDyn`). -/
def mkdirpStep (st : MkdirpState) (ev : ConsoleFsEvent) : ConsoleFsStep MkdirpState :=
  runFsMkdirpDyn st ev

/-- `ix-du`: capability-scoped post-order cumulative directory usage actor (`capFsActor`). -/
def duStep (st : DuState) (ev : ConsoleFsEvent) : ConsoleFsStep DuState :=
  runFsDu st ev

/-- `ix-count`: zero-FS streaming lines/words/bytes stdout sink (`capStreamWc`). -/
def countStep (st : CountState) (ev : StreamActorEvent) : ConsoleStreamStep CountState :=
  runStreamCount st ev

/-- `ix-rmr`: capability-scoped bounded post-order recursive delete actor (`capFsActorDyn`). -/
def rmrStep (st : RmrState) (ev : ConsoleFsEvent) : ConsoleFsStep RmrState :=
  runFsRmrDyn st ev

/-- `ix-cmp`: capability-scoped streaming byte-by-byte comparison actor (`capFsActorPair`). -/
def cmpStep (st : CmpState) (ev : ConsoleFsEvent) : ConsoleFsStep CmpState :=
  runFsCmpPair st ev

/-- `ix-diff`: capability-scoped bounded line-by-line diff actor (`capFsActorPair`). -/
def diffStep (st : DiffState) (ev : ConsoleFsEvent) : ConsoleFsStep DiffState :=
  runFsDiffPair st ev

/-- `ix-find`: capability-scoped recursive filename search actor (`capFsActorDyn`). -/
def findStep (st : FindState) (ev : ConsoleFsEvent) : ConsoleFsStep FindState :=
  runFsFindDyn st ev

/-- `ix-rg`: capability-scoped bounded recursive multi-file grep actor (`capFsActorDyn`). -/
def rgStep (st : RgState) (ev : ConsoleFsEvent) : ConsoleFsStep RgState :=
  runFsRgDyn st ev

/-- `ix-dellines`: O(1)-state 1-indexed inclusive line-range deletion filter (`capStreamXformPair`). -/
def dellinesStep (st : DellinesState) (ev : StreamActorEvent) : StreamActorStep DellinesState :=
  runStreamDellinesPair st ev

/-- `ix-tr`: O(1)-state single-pass byte transliteration transform (`capStreamXformPair`). -/
def trStep (st : TrState) (ev : StreamActorEvent) : StreamActorStep TrState :=
  runStreamTrPair st ev

/-- `ix-sort`: bounded O(1)-stack lexicographical line sort transform (`capStreamXform`). -/
def sortStep (st : SortState) (ev : StreamActorEvent) : StreamActorStep SortState :=
  runStreamSort st ev

/-- `ix-bytes`: O(1)-state 0-indexed byte-range extractor (`capStreamXformPair`). -/
def bytesStep (st : BytesState) (ev : StreamActorEvent) : StreamActorStep BytesState :=
  runStreamBytesPair st ev

end IxUtilMod
