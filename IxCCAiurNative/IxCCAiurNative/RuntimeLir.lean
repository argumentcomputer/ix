import IxCC.Lir.Syntax
import IxCC.Lir.SplitEdges
import IxCC.X86.Exe.Layout
import IxCC.X86.Exe.Thread.ProverShell
import IxCCAiurNative.GoldilocksLir

/-!
# `IxCCAiurNative.RuntimeLir`: Zero-Libc `AiurThreadCtx` (`r15`) Runtime Procedures in Pure `IxCC.Lir`

Implements the complete zero-libc, zero-Rust `Aiur` runtime directly as standard `IxCC.Lir.Func`
procedures operating over the `r15`-pinned `AiurThreadCtx` (`[r15 + 0x000 .. +0xFFF]`):
- **Arena bump allocator (`fn_arena_alloc`)**: 64B-aligned bump allocation inside the worker's
  `ProverShell` RW slab (`0` `malloc`/`free`, fail-closed `Sem.Resource.heap`).
- **`O(1)` Zero-`memset` `(epoch12, row20)` `RowIndex` `QueryTable` (`fn_memo_lookup`, `fn_memo_insert`)**:
  64-byte cache-line buckets `[tag0..tag7: u32 | (epoch12<<20 | row20)0..7: u32]`, lazy per-function
  slab allocation, exact per-row multiplicity tracking, and `O(1)` epoch-bump eviction for
  `MemoAdaptive` tables (zero bytes cleared until 12-bit epoch wrap at 4,095 evictions!).
- **Width-Bucketed Interned `Memory` ROM (`fn_rom_store`, `fn_rom_load`)**:
  content-addressed deduplication with a `1,024`-entry (`8 KiB`) direct-mapped L1 hot cache,
  64B cache-line `RowIndex`, and exact per-row multiplicity tracking.
- **Zero-Copy `PF_R` `.rodata` `IOBuffer` & Static Hint Readers (`fn_io_read`, `fn_io_write`, `fn_hint_lookup`)**:
  reads directly from `rodataBase = 0x0800_0000` (`PF_R`) and logs `IOBuffer` writes into the
  second half of `proverSharedArenaBase`.
- **RFC 7693 `BLAKE2b-512` / `B2M16` Compression Engine (`fn_b2m16_compress`)**:
  full 12-round compression over 32-bit Goldilocks limb pairs (50 words in → 16 words out,
  exact on all 512 digest bits) matching `IxCC.Crypto.B2M16.compress` bit-for-bit!
-/

set_option autoImplicit false

namespace IxCCAiurNative

open IxCC.Lir

/-! ## `AiurThreadCtx` (`r15`) Offsets & Fixed Runtime `FunId` Table -/

namespace CtxOff
  def instrCount    : Int := 0x000
  def frameDepth    : Int := 0x008
  def maxFrameDepth : Int := 0x010
  def modeFlags     : Int := 0x018
  def errCode       : Int := 0x020
  def errFnId       : Int := 0x028
  def errPc         : Int := 0x030
  def bumpPtr       : Int := 0x038
  def bumpLimit     : Int := 0x040
  def qtableDirPtr  : Int := 0x048
  def romDirPtr     : Int := 0x050
  def ioOutPtr      : Int := 0x058
  def ioOutBase     : Int := 0x060
  def ioOutCount    : Int := 0x068
  def totalQueries  : Int := 0x070
  def memoHits      : Int := 0x078
  def memoEvictions : Int := 0x080
  def romStores     : Int := 0x088
  def b2m16Calls    : Int := 0x090
  def ioCursorsPtr  : Int := 0x098
  def numFnsSlot    : Int := 0x0A0
  def numRomSlot    : Int := 0x0A8
  /-- Overflow argument, wide-edge transfer & transient key buffer:
  `[r15 + 0x100 .. +0x1FFF]` (992 u64 words; accommodates `Blake2b512::blake2b_round` `in=256`). -/
  def argBuf        : Int := 0x100
  /-- Word capacity of `argBuf`: `(0x2000 - 0x100) / 8 = 992` `u64` words. -/
  def argBufWords   : Nat := 992
  /-- L1D-pinned 256 B scratch (e.g. `BLAKE2b-512` `v[0..15]`): `[r15 + 0x2000 .. +0x20FF]`. -/
  def scratchBuf    : Int := 0x2000
  /-- Overflow return & transient output buffer: `[r15 + 0x2100 .. +0x3FFF]` (992 u64 words). -/
  def retBuf        : Int := 0x2100
  /-- Word capacity of `retBuf`: `(0x4000 - 0x2100) / 8 = 992` `u64` words. -/
  def retBufWords   : Nat := 992
  /-- First byte of worker bump arena right after the 16 KiB `AiurThreadCtx` region. -/
  def arenaStart    : Int := 0x4000
end CtxOff

/- 64-byte `QueryTableHeader` field offsets. -/
namespace QTblOff
  def rowsPtr    : Int := 0x00
  def metaPtr    : Int := 0x08
  def indexPtr   : Int := 0x10
  def len        : Int := 0x18
  def cap        : Int := 0x20
  def bucketMask : Int := 0x28
  def epoch      : Int := 0x30
  def hits       : Int := 0x38
  def stride     : Nat := 64
end QTblOff

/- 64-byte `RomBucketHeader` field offsets. -/
namespace RomOff
  def rowsPtr    : Int := 0x00
  def multPtr    : Int := 0x08
  def indexPtr   : Int := 0x10
  def hotPtr     : Int := 0x18
  def len        : Int := 0x20
  def cap        : Int := 0x28
  def bucketMask : Int := 0x30
  def width      : Int := 0x38
  def stride     : Nat := 64
end RomOff

/- Fixed `Lir.FunId` assignments for the runtime prelude; user `Aiur` function `i`
lives at `FunId = RuntimeIds.userBase + i`. -/
namespace RuntimeIds
  def cxInit        : FunId := 0
  def aiurEntry     : FunId := 1
  def glSqrN        : FunId := 2
  def glInv         : FunId := 3
  def arenaAlloc    : FunId := 4
  def hashWords     : FunId := 5
  def wordsEq       : FunId := 6
  def memoLookup    : FunId := 7
  def memoInsert    : FunId := 8
  def romStore      : FunId := 9
  def romLoad       : FunId := 10
  def ioRead        : FunId := 11
  def ioWrite       : FunId := 12
  def hintLookup    : FunId := 13
  def b2m16Compress : FunId := 14
  def ioReadAt      : FunId := 15
  def glInvZeroSafe : FunId := 16
  def glExt5Inv     : FunId := 17
  def userBase      : FunId := 18
end RuntimeIds

/- Error codes stored in `[r15 + CtxOff.errCode]`. -/
namespace ErrCode
  def assertEq   : UInt64 := 1
  def guardFail  : UInt64 := 2
  def explicit   : UInt64 := 3
  def divZero    : UInt64 := 4
  def romOob     : UInt64 := 5
  def mapRange   : UInt64 := 6
  def stackDepth : UInt64 := 7
  def oom        : UInt64 := 8
  def ioOrHint   : UInt64 := 9
end ErrCode

/-- Binary stdout magic (`"AIURNAT1"`). -/
def nativeOutMagic : UInt64 := 0x3154414E52554941

/-- `IOBuffer` write staging base inside `proverSharedArenaBase` (+1 MiB offset, leaving
the first 1 MiB for the output header + return words + per-function memo stats). -/
def ioOutStagingAddr : UInt64 :=
  UInt64.ofNat (IxCC.X86.Exe.Thread.ProverShell.proverSharedArenaBase + 0x100000)

/-- `PF_R` `.rodata` virtual address (`0x0800_0000`, mapped read-only by `ProverShell`). -/
def rodataBaseU64 : UInt64 := UInt64.ofNat IxCC.X86.Exe.rodataBase

/-! ## Multi-Block `Lir` Function Builder (`FB`) -/

structure FuncBuild where
  nextVReg : VReg := 0
  blocks : Array Block := #[]
  curParams : List VReg := []
  curStmts : Array Stmt := #[]
  curCold : Bool := false
  deriving Inhabited

abbrev FB := StateM FuncBuild

@[inline] def fbFresh : FB VReg := do
  let s ← get
  set { s with nextVReg := s.nextVReg + 1 }
  pure s.nextVReg

@[inline] def fbEmit (st : Stmt) : FB Unit :=
  modify fun s => { s with curStmts := s.curStmts.push st }

@[inline] def fbAssign (r : Rhs) : FB VReg := do
  let v ← fbFresh
  fbEmit (.assign v r)
  pure v

@[inline] def fbLoadCtx (off : Int) : FB VReg :=
  fbAssign (.load .w64 .zero { base := some .ctx, disp := off })

@[inline] def fbStoreCtx (off : Int) (a : Arg) : FB Unit :=
  fbEmit (.store .w64 { base := some .ctx, disp := off } a)

@[inline] def fbLoadMem (base : VReg) (disp : Int := 0) (w : Width := .w64) : FB VReg :=
  fbAssign (.load w .zero { base := some (.v base), disp })

@[inline] def fbStoreMem (base : VReg) (a : Arg) (disp : Int := 0) (w : Width := .w64) : FB Unit :=
  fbEmit (.store w { base := some (.v base), disp } a)

@[inline] def fbCall (rs : List VReg) (f : FunId) (as : List Arg) : FB Unit :=
  fbEmit (.call rs f as)

@[inline] def fbCall1 (f : FunId) (as : List Arg) : FB VReg := do
  let r ← fbFresh
  fbEmit (.call [r] f as)
  pure r

@[inline] def fbCall2 (f : FunId) (as : List Arg) : FB (VReg × VReg) := do
  let r1 ← fbFresh
  let r2 ← fbFresh
  fbEmit (.call [r1, r2] f as)
  pure (r1, r2)

/-- Run a `LirB` straight-line builder inside `FB`. -/
def fbLiftLirB {α : Type} (m : LirB α) : FB α := do
  let s ← get
  let (a, sb) := m.run { nextVReg := s.nextVReg, stmts := s.curStmts }
  set { s with nextVReg := sb.nextVReg, curStmts := sb.stmts }
  pure a

/-- Close the currently accumulating block with terminator `t`, returning its `Label`. -/
def fbClose (t : Term) : FB Label := do
  let s ← get
  let lbl := s.blocks.size
  let blk : Block := { params := s.curParams, body := s.curStmts, term := t, cold := s.curCold }
  set { s with blocks := s.blocks.push blk, curParams := [], curStmts := #[], curCold := false }
  pure lbl

/-- Begin a new block with optional parameters and coldness hint. -/
def fbBegin (params : List VReg := []) (cold : Bool := false) : FB Unit :=
  modify fun s => { s with curParams := params, curStmts := #[], curCold := cold }

/-- Patch the terminator of an already-closed block `lbl`. -/
def fbPatchTerm (lbl : Label) (t : Term) : FB Unit :=
  modify fun s =>
    if h : lbl < s.blocks.size then
      let b := s.blocks[lbl]
      { s with blocks := s.blocks.set! lbl { b with term := t } }
    else s

/-- Finalize a `Func` and split any critical edges automatically. -/
def buildFunc (name : String) (params : List VReg) (results : Nat)
    (conv : Conv := .internal) (body : FB Unit) : Func :=
  let initNext := params.foldl (fun m r => max m (r + 1)) 0
  let (_, st) := body.run { nextVReg := initNext }
  Func.splitCriticalEdges { name, params, results, blocks := st.blocks, conv }

/-! ## Runtime Procedures (`FunId` `0`, `4..14`) -/

/-- `FunId 0`: `cx_init(regionSize, budget) -> 0` (`.sysvExport "cx_init"`).
Initializes `AiurThreadCtx` at `[r15 + 0x000 .. +0xFFF]`, allocates `QueryTableHeader`
directory (`numFunctions × 64 B`), `RomBucketHeader` directory (`numRomBuckets × 64 B`),
and `ioCursors` (`16 × 8 B`) inside the zero-initialized worker RW slab. -/
def buildCxInitFunc (numFunctions numRomBuckets : Nat) : Func :=
  buildFunc "cx_init" [0, 1] 1 (.sysvExport "cx_init") do
    -- Compute arena base = r15 + 0x1000 and arena limit = r15 + regionSize - 64
    let arenaBase ← fbAssign (.addr { base := some .ctx, disp := CtxOff.arenaStart })
    let regionBase ← fbAssign (.addr { base := some .ctx, disp := -64 })
    let arenaLimit ← fbAssign (.bin .add .w64 (.v regionBase) (.v 0))
    fbStoreCtx CtxOff.instrCount (.imm 0)
    fbStoreCtx CtxOff.frameDepth (.imm 0)
    fbStoreCtx CtxOff.maxFrameDepth (.imm ((1 : UInt64) <<< 24))
    fbStoreCtx CtxOff.modeFlags (.imm 0)
    fbStoreCtx CtxOff.errCode (.imm 0)
    fbStoreCtx CtxOff.errFnId (.imm 0)
    fbStoreCtx CtxOff.errPc (.imm 0)
    fbStoreCtx CtxOff.ioOutPtr (.imm ioOutStagingAddr)
    fbStoreCtx CtxOff.ioOutBase (.imm ioOutStagingAddr)
    fbStoreCtx CtxOff.ioOutCount (.imm 0)
    fbStoreCtx CtxOff.totalQueries (.imm 0)
    fbStoreCtx CtxOff.memoHits (.imm 0)
    fbStoreCtx CtxOff.memoEvictions (.imm 0)
    fbStoreCtx CtxOff.romStores (.imm 0)
    fbStoreCtx CtxOff.b2m16Calls (.imm 0)
    fbStoreCtx CtxOff.numFnsSlot (.imm (UInt64.ofNat numFunctions))
    fbStoreCtx CtxOff.numRomSlot (.imm (UInt64.ofNat numRomBuckets))
    -- Allocate directories statically right at arenaBase (64B aligned, already zeroed by OS!)
    let qtblBytes : Nat := max 64 (numFunctions * QTblOff.stride)
    let romBytes : Nat := max 64 (numRomBuckets * RomOff.stride)
    let ioCurBytes : Nat := 256 -- 32 * 8 B
    let qtblPtr := arenaBase
    let romPtr ← fbAssign (.bin .add .w64 (.v qtblPtr) (.imm (UInt64.ofNat qtblBytes)))
    let ioCurPtr ← fbAssign (.bin .add .w64 (.v romPtr) (.imm (UInt64.ofNat romBytes)))
    let bumpStart ← fbAssign (.bin .add .w64 (.v ioCurPtr) (.imm (UInt64.ofNat ioCurBytes)))
    fbStoreCtx CtxOff.qtableDirPtr (.v qtblPtr)
    fbStoreCtx CtxOff.romDirPtr (.v romPtr)
    fbStoreCtx CtxOff.ioCursorsPtr (.v ioCurPtr)
    fbStoreCtx CtxOff.bumpPtr (.v bumpStart)
    fbStoreCtx CtxOff.bumpLimit (.v arenaLimit)
    let _ ← fbClose (.ret [.imm 0])

/-- `FunId 4`: `fn_arena_alloc(bytes) -> ptr` (`results = 1`).
64-byte aligned bump allocation inside `[r15 + CtxOff.bumpPtr .. bumpLimit)`.
Fails closed via `Lir.Term.fail .heap` on exhaustion. -/
def buildArenaAllocFunc : Func :=
  buildFunc "aiur_arena_alloc" [0] 1 .internal do
    let add63 ← fbAssign (.bin .add .w64 (.v 0) (.imm 63))
    let aligned ← fbAssign (.bin .and .w64 (.v add63) (.imm 0xFFFFFFFFFFFFFFC0))
    let cur ← fbLoadCtx CtxOff.bumpPtr
    let lim ← fbLoadCtx CtxOff.bumpLimit
    let next ← fbAssign (.bin .add .w64 (.v cur) (.v aligned))
    let b0 ← fbClose (.br .ugt .w64 (.v next) (.v lim) { target := 2 } { target := 1 })
    let _ := b0
    -- block 1: ok
    fbBegin
    fbStoreCtx CtxOff.bumpPtr (.v next)
    let _ ← fbClose (.ret [.v cur])
    -- block 2: oom (cold)
    fbBegin [] true
    fbStoreCtx CtxOff.errCode (.imm ErrCode.oom)
    let _ ← fbClose (.fail .heap)

/-- `FunId 5`: `fn_hash_words(ptr, count) -> hash` (`results = 1`).
Fast SplitMix64/FxHash word-slice hash. -/
def buildHashWordsFunc : Func :=
  buildFunc "aiur_hash_words" [0, 1] 1 .internal do
    let initH : UInt64 := 0x517CC1B727220A95
    let _ ← fbClose (.jump { target := 1, args := [.imm 0, .imm initH] })
    -- block 1 (loop header): params [i, h]
    let vi ← fbFresh
    let vh ← fbFresh
    fbBegin [vi, vh]
    let _ ← fbClose (.br .uge .w64 (.v vi) (.v 1) { target := 3, args := [.v vh] } { target := 2 })
    -- block 2 (body)
    fbBegin
    let w ← fbAssign (.load .w64 .zero { base := some (.v 0), index := some (vi, .eight), disp := 0 })
    let x1 ← fbAssign (.bin .xor .w64 (.v vh) (.v w))
    let m1 ← fbAssign (.bin .mul .w64 (.v x1) (.imm 0x9E3779B97F4A7C15))
    let s1 ← fbAssign (.bin .shr .w64 (.v m1) (.imm 30))
    let x2 ← fbAssign (.bin .xor .w64 (.v m1) (.v s1))
    let m2 ← fbAssign (.bin .mul .w64 (.v x2) (.imm 0xBF58476D1CE4E5B9))
    let s2 ← fbAssign (.bin .shr .w64 (.v m2) (.imm 27))
    let h' ← fbAssign (.bin .xor .w64 (.v m2) (.v s2))
    let i' ← fbAssign (.bin .add .w64 (.v vi) (.imm 1))
    let _ ← fbClose (.jump { target := 1, args := [.v i', .v h'] })
    -- block 3 (done)
    let vOut ← fbFresh
    fbBegin [vOut]
    let _ ← fbClose (.ret [.v vOut])

/-- `FunId 6`: `fn_words_eq(p1, p2, count) -> eq_0_or_1` (`results = 1`). -/
def buildWordsEqFunc : Func :=
  buildFunc "aiur_words_eq" [0, 1, 2] 1 .internal do
    let _ ← fbClose (.jump { target := 1, args := [.imm 0] })
    -- block 1: loop header [i]
    let vi ← fbFresh
    fbBegin [vi]
    let _ ← fbClose (.br .uge .w64 (.v vi) (.v 2) { target := 4 } { target := 2 })
    -- block 2: compare word i
    fbBegin
    let w1 ← fbAssign (.load .w64 .zero { base := some (.v 0), index := some (vi, .eight), disp := 0 })
    let w2 ← fbAssign (.load .w64 .zero { base := some (.v 1), index := some (vi, .eight), disp := 0 })
    let _ ← fbClose (.br .ne .w64 (.v w1) (.v w2) { target := 5 } { target := 3 })
    -- block 3: step
    fbBegin
    let i' ← fbAssign (.bin .add .w64 (.v vi) (.imm 1))
    let _ ← fbClose (.jump { target := 1, args := [.v i'] })
    -- block 4: equal
    fbBegin
    let _ ← fbClose (.ret [.imm 1])
    -- block 5: not equal
    fbBegin
    let _ ← fbClose (.ret [.imm 0])

/-- `FunId 7`: `fn_memo_lookup(fnId, inWords, outWords) -> (found, rowPtr)` (`results = 2`).
Reads key words from `[r15 + CtxOff.argBuf]`.
Probes 64-byte cache-line `RowIndex` buckets with `(epoch12, row20)` packed slots:
- `slot32 = (epoch12 << 20) | row20`; any slot whose `epoch12 != hdr.epoch` is immediately EMPTY!
- On hit: bumps `meta[row].mult += 1`, `hdr.hits += 1`, `r15.memoHits += 1`, returns `(1, rowPtr)`. -/
def buildMemoLookupFunc : Func :=
  buildFunc "aiur_memo_lookup" [0, 1, 2] 2 .internal do
    -- block 0: load QueryTableHeader pointer
    let qdir ← fbLoadCtx CtxOff.qtableDirPtr
    let fnOff ← fbAssign (.bin .shl .w64 (.v 0) (.imm 6)) -- fnId * 64
    let hdr ← fbAssign (.bin .add .w64 (.v qdir) (.v fnOff))
    let rowsPtr ← fbLoadMem hdr QTblOff.rowsPtr
    let b0 ← fbClose (.br .eq .w64 (.v rowsPtr) (.imm 0) { target := 0 } { target := 0 })
    -- block 1: table initialized — hash key and prepare probe
    fbBegin
    let keyPtr ← fbAssign (.addr { base := some .ctx, disp := CtxOff.argBuf })
    let h ← fbCall1 RuntimeIds.hashWords [.v keyPtr, .v 1]
    let tagShr ← fbAssign (.bin .shr .w64 (.v h) (.imm 32))
    let tagOr ← fbAssign (.bin .or .w64 (.v tagShr) (.imm 1))
    let tag32 ← fbAssign (.bin .and .w64 (.v tagOr) (.imm 0xFFFFFFFF))
    let idxPtr ← fbLoadMem hdr QTblOff.indexPtr
    let metaPtr ← fbLoadMem hdr QTblOff.metaPtr
    let mask ← fbLoadMem hdr QTblOff.bucketMask
    let curEpoch ← fbLoadMem hdr QTblOff.epoch
    let totalW ← fbAssign (.bin .add .w64 (.v 1) (.v 2))
    let rowStride ← fbAssign (.bin .shl .w64 (.v totalW) (.imm 3))
    let startB ← fbAssign (.bin .and .w64 (.v h) (.v mask))
    let bInit ← fbClose (.jump { target := 0 })
    -- block 2: outer bucket loop [step, bidx]
    let vStep ← fbFresh
    let vBidx ← fbFresh
    fbBegin [vStep, vBidx]
    let bOuter ← fbClose (.br .ugt .w64 (.v vStep) (.v mask) { target := 0 } { target := 0 })
    -- block 3: compute bucketBase = idxPtr + bidx * 64, enter lane loop
    fbBegin
    let bOff ← fbAssign (.bin .shl .w64 (.v vBidx) (.imm 6))
    let bBase ← fbAssign (.bin .add .w64 (.v idxPtr) (.v bOff))
    let bLaneStart ← fbClose (.jump { target := 0 })
    -- block 4: inner lane loop [lane]
    let vLane ← fbFresh
    fbBegin [vLane]
    let bLaneHead ← fbClose (.br .uge .w64 (.v vLane) (.imm 8) { target := 0 } { target := 0 })
    -- block 5: check slot epoch
    fbBegin
    let slot32 ← fbAssign (.load .w32 .zero { base := some (.v bBase), index := some (vLane, .four), disp := 32 })
    let sEpoch ← fbAssign (.bin .shr .w64 (.v slot32) (.imm 20))
    let bEpoch ← fbClose (.br .ne .w64 (.v sEpoch) (.v curEpoch) { target := 0 } { target := 0 })
    -- block 6: check tag32
    fbBegin
    let t32 ← fbAssign (.load .w32 .zero { base := some (.v bBase), index := some (vLane, .four), disp := 0 })
    let bTag ← fbClose (.br .ne .w64 (.v t32) (.v tag32) { target := 0 } { target := 0 })
    -- block 7: compare full key words
    fbBegin
    let sRow ← fbAssign (.bin .and .w64 (.v slot32) (.imm 0xFFFFF))
    let rOff ← fbAssign (.bin .mul .w64 (.v sRow) (.v rowStride))
    let rowPtr ← fbAssign (.bin .add .w64 (.v rowsPtr) (.v rOff))
    let isEq ← fbCall1 RuntimeIds.wordsEq [.v keyPtr, .v rowPtr, .v 1]
    let bCmp ← fbClose (.br .eq .w64 (.v isEq) (.imm 0) { target := 0 } { target := 0 })
    -- block 8: HIT! bump mult, hdr.hits, ctx.memoHits, return (1, rowPtr)
    fbBegin
    let mOff ← fbAssign (.bin .shl .w64 (.v sRow) (.imm 4)) -- row * 16
    let mAddr ← fbAssign (.bin .add .w64 (.v metaPtr) (.v mOff))
    let oldM ← fbLoadMem mAddr 0
    let newM ← fbAssign (.bin .add .w64 (.v oldM) (.imm 1))
    fbStoreMem mAddr (.v newM) 0
    let oldH ← fbLoadMem hdr QTblOff.hits
    let newH ← fbAssign (.bin .add .w64 (.v oldH) (.imm 1))
    fbStoreMem hdr (.v newH) QTblOff.hits
    let totH ← fbLoadCtx CtxOff.memoHits
    let totH' ← fbAssign (.bin .add .w64 (.v totH) (.imm 1))
    fbStoreCtx CtxOff.memoHits (.v totH')
    let bHit ← fbClose (.ret [.imm 1, .v rowPtr])
    -- block 9: next lane
    fbBegin
    let lane' ← fbAssign (.bin .add .w64 (.v vLane) (.imm 1))
    let bNextLane ← fbClose (.jump { target := bLaneHead, args := [.v lane'] })
    -- block 10: next bucket
    fbBegin
    let step' ← fbAssign (.bin .add .w64 (.v vStep) (.imm 1))
    let b1 ← fbAssign (.bin .add .w64 (.v vBidx) (.imm 1))
    let bidx' ← fbAssign (.bin .and .w64 (.v b1) (.v mask))
    let bNextBucket ← fbClose (.jump { target := bOuter, args := [.v step', .v bidx'] })
    -- block 11: MISS! return (0, 0)
    fbBegin
    let bMiss ← fbClose (.ret [.imm 0, .imm 0])
    -- Patch all forward branches cleanly
    fbPatchTerm b0 (.br .eq .w64 (.v rowsPtr) (.imm 0) { target := bMiss } { target := bInit })
    fbPatchTerm bInit (.jump { target := bOuter, args := [.imm 0, .v startB] })
    fbPatchTerm bOuter (.br .ugt .w64 (.v vStep) (.v mask) { target := bMiss } { target := bLaneStart })
    fbPatchTerm bLaneStart (.jump { target := bLaneHead, args := [.imm 0] })
    fbPatchTerm bLaneHead (.br .uge .w64 (.v vLane) (.imm 8) { target := bNextBucket } { target := bEpoch })
    fbPatchTerm bEpoch (.br .ne .w64 (.v sEpoch) (.v curEpoch) { target := bMiss } { target := bTag })
    fbPatchTerm bTag (.br .ne .w64 (.v t32) (.v tag32) { target := bNextLane } { target := bCmp })
    fbPatchTerm bCmp (.br .eq .w64 (.v isEq) (.imm 0) { target := bNextLane } { target := bHit })

/-- Compute next power-of-two bucket count `≥ max 16 (cap / 4)` (guaranteeing `≤ 50%` load
factor across 8 slots/bucket = `8 * numBuckets >= 2 * cap`). -/
private def memoBucketCount (cap : Nat) : Nat :=
  let rec go (fuel p : Nat) : Nat :=
    match fuel with
    | 0 => p
    | fuel' + 1 => if p * 4 ≥ cap then p else go fuel' (p * 2)
  go 20 16

/-- `FunId 8`: `fn_memo_insert(fnId, inWords, outWords, isAdaptive) -> rowIdx` (`results = 1`).
Reads key words from `[r15 + CtxOff.argBuf]` and output words from `[r15 + CtxOff.retBuf]`.
Lazily initializes table slabs on first insert, performs **`O(1)` zero-`memset` `(epoch12, row20)`
eviction** when `isAdaptive != 0` and `(len >= evictRows && hits * 32 < len) || len >= cap`,
and inserts `(tag32, (epoch12 << 20) | rowIdx)` into the 64B cache-line `RowIndex`. -/
def buildMemoInsertFunc (memoCap adaptiveEvictRows : Nat) : Func :=
  let cap := min (max memoCap 64) 524288 -- strictly < 2^20 for row20 packing!
  let nBuckets := memoBucketCount cap
  let bucketMask := nBuckets - 1
  let indexBytes := nBuckets * 64
  let evictThresh := min (max adaptiveEvictRows 16) cap
  buildFunc "aiur_memo_insert" [0, 1, 2, 3] 1 .internal do
    -- block 0: locate QueryTableHeader
    let qdir ← fbLoadCtx CtxOff.qtableDirPtr
    let fnOff ← fbAssign (.bin .shl .w64 (.v 0) (.imm 6))
    let hdr ← fbAssign (.bin .add .w64 (.v qdir) (.v fnOff))
    let totalW ← fbAssign (.bin .add .w64 (.v 1) (.v 2))
    let rowStride ← fbAssign (.bin .shl .w64 (.v totalW) (.imm 3))
    let rows0 ← fbLoadMem hdr QTblOff.rowsPtr
    let b0 ← fbClose (.br .ne .w64 (.v rows0) (.imm 0) { target := 0 } { target := 0 })
    -- block 1: lazy init slabs via fn_arena_alloc
    fbBegin
    let rowsBytes ← fbAssign (.bin .mul .w64 (.v rowStride) (.imm (UInt64.ofNat cap)))
    let newRows ← fbCall1 RuntimeIds.arenaAlloc [.v rowsBytes]
    let newMeta ← fbCall1 RuntimeIds.arenaAlloc [.imm (UInt64.ofNat (cap * 16))]
    let newIdx ← fbCall1 RuntimeIds.arenaAlloc [.imm (UInt64.ofNat indexBytes)]
    fbStoreMem hdr (.v newRows) QTblOff.rowsPtr
    fbStoreMem hdr (.v newMeta) QTblOff.metaPtr
    fbStoreMem hdr (.v newIdx) QTblOff.indexPtr
    fbStoreMem hdr (.imm 0) QTblOff.len
    fbStoreMem hdr (.imm (UInt64.ofNat cap)) QTblOff.cap
    fbStoreMem hdr (.imm (UInt64.ofNat bucketMask)) QTblOff.bucketMask
    fbStoreMem hdr (.imm 1) QTblOff.epoch
    fbStoreMem hdr (.imm 0) QTblOff.hits
    let bInitDone ← fbClose (.jump { target := 0 })
    -- block 2: check adaptive eviction condition
    fbBegin
    let len0 ← fbLoadMem hdr QTblOff.len
    let cap0 ← fbLoadMem hdr QTblOff.cap
    let bCheckAdapt ← fbClose (.br .eq .w64 (.v 3) (.imm 0) { target := 0 } { target := 0 })
    -- block 3: adaptive check: len >= cap OR (len >= evictThresh && hits * 32 < len)
    fbBegin
    let bAdaptCap ← fbClose (.br .uge .w64 (.v len0) (.v cap0) { target := 0 } { target := 0 })
    -- block 4: check len >= evictThresh
    fbBegin
    let bAdaptLen ← fbClose (.br .ult .w64 (.v len0) (.imm (UInt64.ofNat evictThresh)) { target := 0 } { target := 0 })
    -- block 5: check hits * 32 < len
    fbBegin
    let hits0 ← fbLoadMem hdr QTblOff.hits
    let hits32 ← fbAssign (.bin .shl .w64 (.v hits0) (.imm 5))
    let bAdaptRate ← fbClose (.br .ult .w64 (.v hits32) (.v len0) { target := 0 } { target := 0 })
    -- block 6: O(1) zero-memset epoch bump!
    fbBegin
    let ep0 ← fbLoadMem hdr QTblOff.epoch
    let epNext ← fbAssign (.bin .add .w64 (.v ep0) (.imm 1))
    let bWrapChk ← fbClose (.br .uge .w64 (.v epNext) (.imm 4096) { target := 0 } { target := 0 })
    -- block 7: cold wrap-around (1 in 4095 evictions): zero index_ptr once
    fbBegin [] true
    let idxWrap ← fbLoadMem hdr QTblOff.indexPtr
    let bZeroInit ← fbClose (.jump { target := 0 })
    let vZi ← fbFresh
    fbBegin [vZi] true
    let bZeroHead ← fbClose (.br .uge .w64 (.v vZi) (.imm (UInt64.ofNat (indexBytes / 8))) { target := 0 } { target := 0 })
    fbBegin [] true
    fbEmit (.store .w64 { base := some (.v idxWrap), index := some (vZi, .eight), disp := 0 } (.imm 0))
    let zi' ← fbAssign (.bin .add .w64 (.v vZi) (.imm 1))
    let _ ← fbClose (.jump { target := bZeroHead, args := [.v zi'] })
    -- block 10: commit evicted epoch [finalEp]
    let vFinalEp ← fbFresh
    fbBegin [vFinalEp]
    fbStoreMem hdr (.imm 0) QTblOff.len
    fbStoreMem hdr (.imm 0) QTblOff.hits
    fbStoreMem hdr (.v vFinalEp) QTblOff.epoch
    let ev0 ← fbLoadCtx CtxOff.memoEvictions
    let ev1 ← fbAssign (.bin .add .w64 (.v ev0) (.imm 1))
    fbStoreCtx CtxOff.memoEvictions (.v ev1)
    let bEvictDone ← fbClose (.jump { target := 0 })
    -- block 11: allocate row slot
    fbBegin
    let curLen ← fbLoadMem hdr QTblOff.len
    let curCap ← fbLoadMem hdr QTblOff.cap
    let bCapCheck ← fbClose (.br .uge .w64 (.v curLen) (.v curCap) { target := 0 } { target := 0 })
    -- block 12: OOM / table full (cold)
    fbBegin [] true
    fbStoreCtx CtxOff.errCode (.imm ErrCode.oom)
    let bFull ← fbClose (.fail .heap)
    -- block 13: write row [inWords..., outWords...] and meta.mult = 1
    fbBegin
    let rowsPtr ← fbLoadMem hdr QTblOff.rowsPtr
    let metaPtr ← fbLoadMem hdr QTblOff.metaPtr
    let idxPtr ← fbLoadMem hdr QTblOff.indexPtr
    let mask ← fbLoadMem hdr QTblOff.bucketMask
    let curEpoch ← fbLoadMem hdr QTblOff.epoch
    let newLen ← fbAssign (.bin .add .w64 (.v curLen) (.imm 1))
    fbStoreMem hdr (.v newLen) QTblOff.len
    let tq0 ← fbLoadCtx CtxOff.totalQueries
    let tq1 ← fbAssign (.bin .add .w64 (.v tq0) (.imm 1))
    fbStoreCtx CtxOff.totalQueries (.v tq1)
    let rOff ← fbAssign (.bin .mul .w64 (.v curLen) (.v rowStride))
    let rowPtr ← fbAssign (.bin .add .w64 (.v rowsPtr) (.v rOff))
    let keyPtr ← fbAssign (.addr { base := some .ctx, disp := CtxOff.argBuf })
    let outPtr ← fbAssign (.addr { base := some .ctx, disp := CtxOff.retBuf })
    let mOff ← fbAssign (.bin .shl .w64 (.v curLen) (.imm 4))
    let mAddr ← fbAssign (.bin .add .w64 (.v metaPtr) (.v mOff))
    fbStoreMem mAddr (.imm 1) 0
    fbStoreMem mAddr (.v curEpoch) 8
    let bCopyInStart ← fbClose (.jump { target := 0 })
    -- Copy inWords loop
    let vCi ← fbFresh
    fbBegin [vCi]
    let bCopyInHead ← fbClose (.br .uge .w64 (.v vCi) (.v 1) { target := 0 } { target := 0 })
    fbBegin
    let kw ← fbAssign (.load .w64 .zero { base := some (.v keyPtr), index := some (vCi, .eight), disp := 0 })
    fbEmit (.store .w64 { base := some (.v rowPtr), index := some (vCi, .eight), disp := 0 } (.v kw))
    let ci' ← fbAssign (.bin .add .w64 (.v vCi) (.imm 1))
    let _ ← fbClose (.jump { target := bCopyInHead, args := [.v ci'] })
    -- Copy outWords loop
    fbBegin
    let outDstOff ← fbAssign (.bin .shl .w64 (.v 1) (.imm 3))
    let outDst ← fbAssign (.bin .add .w64 (.v rowPtr) (.v outDstOff))
    let bCopyOutStart ← fbClose (.jump { target := 0 })
    let vCo ← fbFresh
    fbBegin [vCo]
    let bCopyOutHead ← fbClose (.br .uge .w64 (.v vCo) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    let ow ← fbAssign (.load .w64 .zero { base := some (.v outPtr), index := some (vCo, .eight), disp := 0 })
    fbEmit (.store .w64 { base := some (.v outDst), index := some (vCo, .eight), disp := 0 } (.v ow))
    let co' ← fbAssign (.bin .add .w64 (.v vCo) (.imm 1))
    let _ ← fbClose (.jump { target := bCopyOutHead, args := [.v co'] })
    -- Insert (tag32, (curEpoch << 20) | curLen) into RowIndex
    fbBegin
    let h ← fbCall1 RuntimeIds.hashWords [.v keyPtr, .v 1]
    let tagShr ← fbAssign (.bin .shr .w64 (.v h) (.imm 32))
    let tagOr ← fbAssign (.bin .or .w64 (.v tagShr) (.imm 1))
    let tag32 ← fbAssign (.bin .and .w64 (.v tagOr) (.imm 0xFFFFFFFF))
    let epShl ← fbAssign (.bin .shl .w64 (.v curEpoch) (.imm 20))
    let packedSlot ← fbAssign (.bin .or .w64 (.v epShl) (.v curLen))
    let startB ← fbAssign (.bin .and .w64 (.v h) (.v mask))
    let bProbeStart ← fbClose (.jump { target := 0 })
    let vBidx ← fbFresh
    fbBegin [vBidx]
    let bOff ← fbAssign (.bin .shl .w64 (.v vBidx) (.imm 6))
    let bBase ← fbAssign (.bin .add .w64 (.v idxPtr) (.v bOff))
    let bProbeOuter ← fbClose (.jump { target := 0 })
    let vLane ← fbFresh
    fbBegin [vLane]
    let bLaneHead ← fbClose (.br .uge .w64 (.v vLane) (.imm 8) { target := 0 } { target := 0 })
    fbBegin
    let slot32 ← fbAssign (.load .w32 .zero { base := some (.v bBase), index := some (vLane, .four), disp := 32 })
    let sEpoch ← fbAssign (.bin .shr .w64 (.v slot32) (.imm 20))
    let bCheckFree ← fbClose (.br .ne .w64 (.v sEpoch) (.v curEpoch) { target := 0 } { target := 0 })
    -- Free slot found! write tag32 & packedSlot
    fbBegin
    fbEmit (.store .w32 { base := some (.v bBase), index := some (vLane, .four), disp := 0 } (.v tag32))
    fbEmit (.store .w32 { base := some (.v bBase), index := some (vLane, .four), disp := 32 } (.v packedSlot))
    let bDone ← fbClose (.ret [.v curLen])
    -- Next lane
    fbBegin
    let lane' ← fbAssign (.bin .add .w64 (.v vLane) (.imm 1))
    let bNextLane ← fbClose (.jump { target := bLaneHead, args := [.v lane'] })
    -- Next bucket
    fbBegin
    let b1 ← fbAssign (.bin .add .w64 (.v vBidx) (.imm 1))
    let bidx' ← fbAssign (.bin .and .w64 (.v b1) (.v mask))
    let bNextBucket ← fbClose (.jump { target := bProbeOuter, args := [.v bidx'] })
    -- Patch all forward edges
    fbPatchTerm b0 (.br .ne .w64 (.v rows0) (.imm 0) { target := bCheckAdapt } { target := bInitDone })
    fbPatchTerm bInitDone (.jump { target := bCheckAdapt })
    fbPatchTerm bCheckAdapt (.br .eq .w64 (.v 3) (.imm 0) { target := bCapCheck } { target := bAdaptCap })
    fbPatchTerm bAdaptCap (.br .uge .w64 (.v len0) (.v cap0) { target := bWrapChk } { target := bAdaptLen })
    fbPatchTerm bAdaptLen (.br .ult .w64 (.v len0) (.imm (UInt64.ofNat evictThresh)) { target := bCapCheck } { target := bAdaptRate })
    fbPatchTerm bAdaptRate (.br .ult .w64 (.v hits32) (.v len0) { target := bWrapChk } { target := bCapCheck })
    fbPatchTerm bWrapChk (.br .uge .w64 (.v epNext) (.imm 4096) { target := bZeroInit } { target := bEvictDone, args := [.v epNext] })
    fbPatchTerm bZeroInit (.jump { target := bZeroHead, args := [.imm 0] })
    fbPatchTerm bZeroHead (.br .uge .w64 (.v vZi) (.imm (UInt64.ofNat (indexBytes / 8))) { target := bEvictDone, args := [.imm 1] } { target := bZeroHead + 1 })
    fbPatchTerm bEvictDone (.jump { target := bCapCheck })
    fbPatchTerm bCapCheck (.br .uge .w64 (.v curLen) (.v curCap) { target := bFull } { target := bCopyInStart })
    fbPatchTerm bCopyInStart (.jump { target := bCopyInHead, args := [.imm 0] })
    fbPatchTerm bCopyInHead (.br .uge .w64 (.v vCi) (.v 1) { target := bCopyOutStart } { target := bCopyInHead + 1 })
    fbPatchTerm bCopyOutStart (.jump { target := bCopyOutHead, args := [.imm 0] })
    fbPatchTerm bCopyOutHead (.br .uge .w64 (.v vCo) (.v 2) { target := bProbeStart } { target := bCopyOutHead + 1 })
    fbPatchTerm bProbeStart (.jump { target := bProbeOuter, args := [.v startB] })
    fbPatchTerm bProbeOuter (.jump { target := bLaneHead, args := [.imm 0] })
    fbPatchTerm bLaneHead (.br .uge .w64 (.v vLane) (.imm 8) { target := bNextBucket } { target := bCheckFree })
    fbPatchTerm bCheckFree (.br .ne .w64 (.v sEpoch) (.v curEpoch) { target := bDone } { target := bNextLane })

/-- `FunId 9`: `fn_rom_store(bucketIdx, width) -> ptr` (`results = 1`).
Width-bucketed content-addressed interned `Memory` ROM with `1,024`-entry (`8 KiB`) L1 hot cache
and 64B cache-line `RowIndex`. Reads `width` words from `[r15 + CtxOff.argBuf]`. -/
def buildRomStoreFunc (romCap : Nat := 16384) : Func :=
  let cap := min (max romCap 64) 524288
  let nBuckets := memoBucketCount cap
  let bucketMask := nBuckets - 1
  let indexBytes := nBuckets * 64
  buildFunc "aiur_rom_store" [0, 1] 1 .internal do
    let rdir ← fbLoadCtx CtxOff.romDirPtr
    let bOff ← fbAssign (.bin .shl .w64 (.v 0) (.imm 6))
    let hdr ← fbAssign (.bin .add .w64 (.v rdir) (.v bOff))
    let stride ← fbAssign (.bin .shl .w64 (.v 1) (.imm 3))
    let rows0 ← fbLoadMem hdr RomOff.rowsPtr
    let b0 ← fbClose (.br .ne .w64 (.v rows0) (.imm 0) { target := 0 } { target := 0 })
    -- Lazy init bucket
    fbBegin
    let rowsBytes ← fbAssign (.bin .mul .w64 (.v stride) (.imm (UInt64.ofNat cap)))
    let newRows ← fbCall1 RuntimeIds.arenaAlloc [.v rowsBytes]
    let newMult ← fbCall1 RuntimeIds.arenaAlloc [.imm (UInt64.ofNat (cap * 8))]
    let newIdx ← fbCall1 RuntimeIds.arenaAlloc [.imm (UInt64.ofNat indexBytes)]
    let newHot ← fbCall1 RuntimeIds.arenaAlloc [.imm 8192] -- 1024 * 8 B L1 hot cache
    fbStoreMem hdr (.v newRows) RomOff.rowsPtr
    fbStoreMem hdr (.v newMult) RomOff.multPtr
    fbStoreMem hdr (.v newIdx) RomOff.indexPtr
    fbStoreMem hdr (.v newHot) RomOff.hotPtr
    fbStoreMem hdr (.imm 0) RomOff.len
    fbStoreMem hdr (.imm (UInt64.ofNat cap)) RomOff.cap
    fbStoreMem hdr (.imm (UInt64.ofNat bucketMask)) RomOff.bucketMask
    fbStoreMem hdr (.v 1) RomOff.width
    let bInitDone ← fbClose (.jump { target := 0 })
    -- Hash and check L1 hot cache first!
    fbBegin
    let rowsPtr ← fbLoadMem hdr RomOff.rowsPtr
    let multPtr ← fbLoadMem hdr RomOff.multPtr
    let idxPtr ← fbLoadMem hdr RomOff.indexPtr
    let hotPtr ← fbLoadMem hdr RomOff.hotPtr
    let mask ← fbLoadMem hdr RomOff.bucketMask
    let valPtr ← fbAssign (.addr { base := some .ctx, disp := CtxOff.argBuf })
    let h ← fbCall1 RuntimeIds.hashWords [.v valPtr, .v 1]
    let hotShr ← fbAssign (.bin .shr .w64 (.v h) (.imm 12))
    let hotIdx ← fbAssign (.bin .and .w64 (.v hotShr) (.imm 1023))
    let hotEntry ← fbAssign (.load .w64 .zero { base := some (.v hotPtr), index := some (hotIdx, .eight), disp := 0 })
    let bHotChk ← fbClose (.br .eq .w64 (.v hotEntry) (.imm 0) { target := 0 } { target := 0 })
    -- L1 hot candidate verification
    fbBegin
    let hotRow ← fbAssign (.bin .sub .w64 (.v hotEntry) (.imm 1))
    let hOff ← fbAssign (.bin .mul .w64 (.v hotRow) (.v stride))
    let hRowPtr ← fbAssign (.bin .add .w64 (.v rowsPtr) (.v hOff))
    let hEq ← fbCall1 RuntimeIds.wordsEq [.v valPtr, .v hRowPtr, .v 1]
    let bHotEq ← fbClose (.br .eq .w64 (.v hEq) (.imm 0) { target := 0 } { target := 0 })
    -- L1 hot HIT!
    fbBegin
    let hm ← fbAssign (.load .w64 .zero { base := some (.v multPtr), index := some (hotRow, .eight), disp := 0 })
    let hm' ← fbAssign (.bin .add .w64 (.v hm) (.imm 1))
    fbEmit (.store .w64 { base := some (.v multPtr), index := some (hotRow, .eight), disp := 0 } (.v hm'))
    let bHotHit ← fbClose (.ret [.v hotRow])
    -- RowIndex probe / insert
    fbBegin
    let tagShr ← fbAssign (.bin .shr .w64 (.v h) (.imm 32))
    let tagOr ← fbAssign (.bin .or .w64 (.v tagShr) (.imm 1))
    let tag32 ← fbAssign (.bin .and .w64 (.v tagOr) (.imm 0xFFFFFFFF))
    let startB ← fbAssign (.bin .and .w64 (.v h) (.v mask))
    let bProbeInit ← fbClose (.jump { target := 0 })
    let vBidx ← fbFresh
    fbBegin [vBidx]
    let bkOff ← fbAssign (.bin .shl .w64 (.v vBidx) (.imm 6))
    let bBase ← fbAssign (.bin .add .w64 (.v idxPtr) (.v bkOff))
    let bProbeOuter ← fbClose (.jump { target := 0 })
    let vLane ← fbFresh
    fbBegin [vLane]
    let bLaneHead ← fbClose (.br .uge .w64 (.v vLane) (.imm 8) { target := 0 } { target := 0 })
    fbBegin
    let slot32 ← fbAssign (.load .w32 .zero { base := some (.v bBase), index := some (vLane, .four), disp := 32 })
    let bEmptyChk ← fbClose (.br .eq .w64 (.v slot32) (.imm 0) { target := 0 } { target := 0 })
    -- Non-empty slot: check tag32
    fbBegin
    let t32 ← fbAssign (.load .w32 .zero { base := some (.v bBase), index := some (vLane, .four), disp := 0 })
    let bTagChk ← fbClose (.br .ne .w64 (.v t32) (.v tag32) { target := 0 } { target := 0 })
    -- Tag match: compare words
    fbBegin
    let sRow ← fbAssign (.bin .and .w64 (.v slot32) (.imm 0xFFFFF))
    let rOff ← fbAssign (.bin .mul .w64 (.v sRow) (.v stride))
    let rowPtr ← fbAssign (.bin .add .w64 (.v rowsPtr) (.v rOff))
    let isEq ← fbCall1 RuntimeIds.wordsEq [.v valPtr, .v rowPtr, .v 1]
    let bCmpChk ← fbClose (.br .eq .w64 (.v isEq) (.imm 0) { target := 0 } { target := 0 })
    -- RowIndex HIT! bump mult, populate L1 hot cache, return sRow
    fbBegin
    let rm ← fbAssign (.load .w64 .zero { base := some (.v multPtr), index := some (sRow, .eight), disp := 0 })
    let rm' ← fbAssign (.bin .add .w64 (.v rm) (.imm 1))
    fbEmit (.store .w64 { base := some (.v multPtr), index := some (sRow, .eight), disp := 0 } (.v rm'))
    let sRowP1 ← fbAssign (.bin .add .w64 (.v sRow) (.imm 1))
    fbEmit (.store .w64 { base := some (.v hotPtr), index := some (hotIdx, .eight), disp := 0 } (.v sRowP1))
    let bIdxHit ← fbClose (.ret [.v sRow])
    -- Next lane
    fbBegin
    let lane' ← fbAssign (.bin .add .w64 (.v vLane) (.imm 1))
    let bNextLane ← fbClose (.jump { target := bLaneHead, args := [.v lane'] })
    -- Next bucket
    fbBegin
    let b1 ← fbAssign (.bin .add .w64 (.v vBidx) (.imm 1))
    let bidx' ← fbAssign (.bin .and .w64 (.v b1) (.v mask))
    let bNextBucket ← fbClose (.jump { target := bProbeOuter, args := [.v bidx'] })
    -- Empty slot found: insert new ROM entry at curLen
    fbBegin
    let curLen ← fbLoadMem hdr RomOff.len
    let curCap ← fbLoadMem hdr RomOff.cap
    let bCapChk ← fbClose (.br .uge .w64 (.v curLen) (.v curCap) { target := 0 } { target := 0 })
    fbBegin [] true
    fbStoreCtx CtxOff.errCode (.imm ErrCode.oom)
    let bRomFull ← fbClose (.fail .heap)
    fbBegin
    let newLen ← fbAssign (.bin .add .w64 (.v curLen) (.imm 1))
    fbStoreMem hdr (.v newLen) RomOff.len
    let rs0 ← fbLoadCtx CtxOff.romStores
    let rs1 ← fbAssign (.bin .add .w64 (.v rs0) (.imm 1))
    fbStoreCtx CtxOff.romStores (.v rs1)
    fbEmit (.store .w64 { base := some (.v multPtr), index := some (curLen, .eight), disp := 0 } (.imm 1))
    let dstOff ← fbAssign (.bin .mul .w64 (.v curLen) (.v stride))
    let dstPtr ← fbAssign (.bin .add .w64 (.v rowsPtr) (.v dstOff))
    let bCopyStart ← fbClose (.jump { target := 0 })
    let vCi ← fbFresh
    fbBegin [vCi]
    let bCopyHead ← fbClose (.br .uge .w64 (.v vCi) (.v 1) { target := 0 } { target := 0 })
    fbBegin
    let w ← fbAssign (.load .w64 .zero { base := some (.v valPtr), index := some (vCi, .eight), disp := 0 })
    fbEmit (.store .w64 { base := some (.v dstPtr), index := some (vCi, .eight), disp := 0 } (.v w))
    let ci' ← fbAssign (.bin .add .w64 (.v vCi) (.imm 1))
    let _ ← fbClose (.jump { target := bCopyHead, args := [.v ci'] })
    -- Write RowIndex slot (epoch=1 << 20 | curLen) and L1 hot cache
    fbBegin
    let packedSlot ← fbAssign (.bin .or .w64 (.imm ((1 : UInt64) <<< 20)) (.v curLen))
    fbEmit (.store .w32 { base := some (.v bBase), index := some (vLane, .four), disp := 0 } (.v tag32))
    fbEmit (.store .w32 { base := some (.v bBase), index := some (vLane, .four), disp := 32 } (.v packedSlot))
    let hotVal ← fbAssign (.bin .add .w64 (.v curLen) (.imm 1))
    fbEmit (.store .w64 { base := some (.v hotPtr), index := some (hotIdx, .eight), disp := 0 } (.v hotVal))
    let bInsertDone ← fbClose (.ret [.v curLen])
    -- Patch edges
    fbPatchTerm b0 (.br .ne .w64 (.v rows0) (.imm 0) { target := bHotChk } { target := bInitDone })
    fbPatchTerm bInitDone (.jump { target := bHotChk })
    fbPatchTerm bHotChk (.br .eq .w64 (.v hotEntry) (.imm 0) { target := bProbeInit } { target := bHotEq })
    fbPatchTerm bHotEq (.br .eq .w64 (.v hEq) (.imm 0) { target := bProbeInit } { target := bHotHit })
    fbPatchTerm bProbeInit (.jump { target := bProbeOuter, args := [.v startB] })
    fbPatchTerm bProbeOuter (.jump { target := bLaneHead, args := [.imm 0] })
    fbPatchTerm bLaneHead (.br .uge .w64 (.v vLane) (.imm 8) { target := bNextBucket } { target := bEmptyChk })
    fbPatchTerm bEmptyChk (.br .eq .w64 (.v slot32) (.imm 0) { target := bCapChk } { target := bTagChk })
    fbPatchTerm bTagChk (.br .ne .w64 (.v t32) (.v tag32) { target := bNextLane } { target := bCmpChk })
    fbPatchTerm bCmpChk (.br .eq .w64 (.v isEq) (.imm 0) { target := bNextLane } { target := bIdxHit })
    fbPatchTerm bCapChk (.br .uge .w64 (.v curLen) (.v curCap) { target := bRomFull } { target := bCopyStart })
    fbPatchTerm bCopyStart (.jump { target := bCopyHead, args := [.imm 0] })
    fbPatchTerm bCopyHead (.br .uge .w64 (.v vCi) (.v 1) { target := bInsertDone } { target := bCopyHead + 1 })

/-- `FunId 10`: `fn_rom_load(bucketIdx, ptr, width) -> status` (`results = 1`).
Checks `width <= CtxOff.retBufWords` (992) and `ptr < hdr.len`, bumps `mult[ptr] += 1`,
and copies `width` words to `[r15 + CtxOff.retBuf]`. -/
def buildRomLoadFunc : Func :=
  buildFunc "aiur_rom_load" [0, 1, 2] 1 .internal do
    let bCapChk ← fbClose (.br .ugt .w64 (.v 2) (.imm (UInt64.ofNat CtxOff.retBufWords)) { target := 0 } { target := 0 })
    let bHdr := (← get).blocks.size
    fbBegin
    let rdir ← fbLoadCtx CtxOff.romDirPtr
    let bOff ← fbAssign (.bin .shl .w64 (.v 0) (.imm 6))
    let hdr ← fbAssign (.bin .add .w64 (.v rdir) (.v bOff))
    let rowsPtr ← fbLoadMem hdr RomOff.rowsPtr
    let curLen ← fbLoadMem hdr RomOff.len
    let b0 ← fbClose (.br .eq .w64 (.v rowsPtr) (.imm 0) { target := 0 } { target := 0 })
    fbBegin
    let bBounds ← fbClose (.br .uge .w64 (.v 1) (.v curLen) { target := 0 } { target := 0 })
    fbBegin
    let multPtr ← fbLoadMem hdr RomOff.multPtr
    let rm ← fbAssign (.load .w64 .zero { base := some (.v multPtr), index := some (1, .eight), disp := 0 })
    let rm' ← fbAssign (.bin .add .w64 (.v rm) (.imm 1))
    fbEmit (.store .w64 { base := some (.v multPtr), index := some (1, .eight), disp := 0 } (.v rm'))
    let stride ← fbAssign (.bin .shl .w64 (.v 2) (.imm 3))
    let sOff ← fbAssign (.bin .mul .w64 (.v 1) (.v stride))
    let srcPtr ← fbAssign (.bin .add .w64 (.v rowsPtr) (.v sOff))
    let dstPtr ← fbAssign (.addr { base := some .ctx, disp := CtxOff.retBuf })
    let bCopyStart ← fbClose (.jump { target := 0 })
    let vCi ← fbFresh
    fbBegin [vCi]
    let bCopyHead ← fbClose (.br .uge .w64 (.v vCi) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    let w ← fbAssign (.load .w64 .zero { base := some (.v srcPtr), index := some (vCi, .eight), disp := 0 })
    fbEmit (.store .w64 { base := some (.v dstPtr), index := some (vCi, .eight), disp := 0 } (.v w))
    let ci' ← fbAssign (.bin .add .w64 (.v vCi) (.imm 1))
    let _ ← fbClose (.jump { target := bCopyHead, args := [.v ci'] })
    fbBegin
    let bOk ← fbClose (.ret [.imm 0])
    fbBegin [] true
    fbStoreCtx CtxOff.errCode (.imm ErrCode.romOob)
    let bErr ← fbClose (.ret [.imm 1])
    fbPatchTerm bCapChk (.br .ugt .w64 (.v 2) (.imm (UInt64.ofNat CtxOff.retBufWords)) { target := bErr } { target := bHdr })
    fbPatchTerm b0 (.br .eq .w64 (.v rowsPtr) (.imm 0) { target := bErr } { target := bBounds })
    fbPatchTerm bBounds (.br .uge .w64 (.v 1) (.v curLen) { target := bErr } { target := bCopyStart })
    fbPatchTerm bCopyStart (.jump { target := bCopyHead, args := [.imm 0] })
    fbPatchTerm bCopyHead (.br .uge .w64 (.v vCi) (.v 2) { target := bOk } { target := bCopyHead + 1 })

/-- `FunId 11`: `fn_io_read(channelId, count) -> status` (`results = 1`).
Zero-copy read of `count` Goldilocks words from `PF_R` `.rodata` `IOBuffer` channel `channelId`
into `[r15 + CtxOff.retBuf]`, advancing per-channel cursor. Enforces fail-closed
`count <= CtxOff.retBufWords` (992) and overflow-safe `cur <= wordLen && count <= wordLen - cur`. -/
def buildIoReadFunc : Func :=
  buildFunc "aiur_io_read" [0, 1] 1 .internal do
    let bCapChk ← fbClose (.br .ugt .w64 (.v 1) (.imm (UInt64.ofNat CtxOff.retBufWords)) { target := 0 } { target := 0 })
    let bMagicBlk := (← get).blocks.size
    fbBegin
    let ro ← fbAssign (.arg (.imm rodataBaseU64))
    let magic ← fbLoadMem ro 0x00
    let bMagic ← fbClose (.br .ne .w64 (.v magic) (.imm ioArenaMagic) { target := 0 } { target := 0 })
    fbBegin
    let numCh ← fbLoadMem ro 0x10
    let dirOff ← fbLoadMem ro 0x20
    let dirBase ← fbAssign (.bin .add .w64 (.v ro) (.v dirOff))
    let bScanStart ← fbClose (.jump { target := 0 })
    let vIdx ← fbFresh
    fbBegin [vIdx]
    let bScanHead ← fbClose (.br .uge .w64 (.v vIdx) (.v numCh) { target := 0 } { target := 0 })
    fbBegin
    let off24 ← fbAssign (.bin .mul .w64 (.v vIdx) (.imm 24))
    let entryPtr ← fbAssign (.bin .add .w64 (.v dirBase) (.v off24))
    let cid ← fbLoadMem entryPtr 0
    let bMatch ← fbClose (.br .eq .w64 (.v cid) (.v 0) { target := 0 } { target := 0 })
    fbBegin
    let idx' ← fbAssign (.bin .add .w64 (.v vIdx) (.imm 1))
    let bNextCh ← fbClose (.jump { target := bScanHead, args := [.v idx'] })
    -- Channel matched! Overflow-safe bounds check: cur <= wordLen && count <= wordLen - cur
    let bCurChkBlk := (← get).blocks.size
    fbBegin
    let dataOff ← fbLoadMem entryPtr 8
    let wordLen ← fbLoadMem entryPtr 16
    let curArr ← fbLoadCtx CtxOff.ioCursorsPtr
    let cur ← fbAssign (.load .w64 .zero { base := some (.v curArr), index := some (vIdx, .eight), disp := 0 })
    let bCurChk ← fbClose (.br .ugt .w64 (.v cur) (.v wordLen) { target := 0 } { target := 0 })
    fbBegin
    let rem ← fbAssign (.bin .sub .w64 (.v wordLen) (.v cur))
    let bBounds ← fbClose (.br .ugt .w64 (.v 1) (.v rem) { target := 0 } { target := 0 })
    fbBegin
    let endPos ← fbAssign (.bin .add .w64 (.v cur) (.v 1))
    fbEmit (.store .w64 { base := some (.v curArr), index := some (vIdx, .eight), disp := 0 } (.v endPos))
    let dataBase ← fbAssign (.bin .add .w64 (.v ro) (.v dataOff))
    let curBytes ← fbAssign (.bin .shl .w64 (.v cur) (.imm 3))
    let srcPtr ← fbAssign (.bin .add .w64 (.v dataBase) (.v curBytes))
    let dstPtr ← fbAssign (.addr { base := some .ctx, disp := CtxOff.retBuf })
    let bCopyStart ← fbClose (.jump { target := 0 })
    let vCi ← fbFresh
    fbBegin [vCi]
    let bCopyHead ← fbClose (.br .uge .w64 (.v vCi) (.v 1) { target := 0 } { target := 0 })
    fbBegin
    let w ← fbAssign (.load .w64 .zero { base := some (.v srcPtr), index := some (vCi, .eight), disp := 0 })
    fbEmit (.store .w64 { base := some (.v dstPtr), index := some (vCi, .eight), disp := 0 } (.v w))
    let ci' ← fbAssign (.bin .add .w64 (.v vCi) (.imm 1))
    let _ ← fbClose (.jump { target := bCopyHead, args := [.v ci'] })
    fbBegin
    let bOk ← fbClose (.ret [.imm 0])
    fbBegin [] true
    fbStoreCtx CtxOff.errCode (.imm ErrCode.ioOrHint)
    let bErr ← fbClose (.ret [.imm 1])
    fbPatchTerm bCapChk (.br .ugt .w64 (.v 1) (.imm (UInt64.ofNat CtxOff.retBufWords)) { target := bErr } { target := bMagicBlk })
    fbPatchTerm bMagic (.br .ne .w64 (.v magic) (.imm ioArenaMagic) { target := bErr } { target := bScanStart })
    fbPatchTerm bScanStart (.jump { target := bScanHead, args := [.imm 0] })
    fbPatchTerm bScanHead (.br .uge .w64 (.v vIdx) (.v numCh) { target := bErr } { target := bMatch })
    fbPatchTerm bMatch (.br .eq .w64 (.v cid) (.v 0) { target := bCurChkBlk } { target := bNextCh })
    fbPatchTerm bCurChk (.br .ugt .w64 (.v cur) (.v wordLen) { target := bErr } { target := bBounds })
    fbPatchTerm bBounds (.br .ugt .w64 (.v 1) (.v rem) { target := bErr } { target := bCopyStart })
    fbPatchTerm bCopyStart (.jump { target := bCopyHead, args := [.imm 0] })
    fbPatchTerm bCopyHead (.br .uge .w64 (.v vCi) (.v 1) { target := bOk } { target := bCopyHead + 1 })

/-- `FunId 12`: `fn_io_write(count) -> status` (`results = 1`).
Appends `count` words (`count <= CtxOff.argBufWords = 992`) from `[r15 + CtxOff.argBuf]` into
the `IOBuffer` write stream in `proverSharedArenaBase + 0x100000`. -/
def buildIoWriteFunc : Func :=
  buildFunc "aiur_io_write" [0] 1 .internal do
    let bCapChk ← fbClose (.br .ugt .w64 (.v 0) (.imm (UInt64.ofNat CtxOff.argBufWords)) { target := 0 } { target := 0 })
    let bStartBlk := (← get).blocks.size
    fbBegin
    let dstPtr ← fbLoadCtx CtxOff.ioOutPtr
    let srcPtr ← fbAssign (.addr { base := some .ctx, disp := CtxOff.argBuf })
    let bStart ← fbClose (.jump { target := 0 })
    let vCi ← fbFresh
    fbBegin [vCi]
    let bHead ← fbClose (.br .uge .w64 (.v vCi) (.v 0) { target := 0 } { target := 0 })
    fbBegin
    let w ← fbAssign (.load .w64 .zero { base := some (.v srcPtr), index := some (vCi, .eight), disp := 0 })
    fbEmit (.store .w64 { base := some (.v dstPtr), index := some (vCi, .eight), disp := 0 } (.v w))
    let ci' ← fbAssign (.bin .add .w64 (.v vCi) (.imm 1))
    let _ ← fbClose (.jump { target := bHead, args := [.v ci'] })
    fbBegin
    let deltaBytes ← fbAssign (.bin .shl .w64 (.v 0) (.imm 3))
    let newPtr ← fbAssign (.bin .add .w64 (.v dstPtr) (.v deltaBytes))
    fbStoreCtx CtxOff.ioOutPtr (.v newPtr)
    let cnt0 ← fbLoadCtx CtxOff.ioOutCount
    let cnt1 ← fbAssign (.bin .add .w64 (.v cnt0) (.v 0))
    fbStoreCtx CtxOff.ioOutCount (.v cnt1)
    let bDone ← fbClose (.ret [.imm 0])
    fbBegin [] true
    fbStoreCtx CtxOff.errCode (.imm ErrCode.ioOrHint)
    let bErr ← fbClose (.ret [.imm 1])
    fbPatchTerm bCapChk (.br .ugt .w64 (.v 0) (.imm (UInt64.ofNat CtxOff.argBufWords)) { target := bErr } { target := bStartBlk })
    fbPatchTerm bStart (.jump { target := bHead, args := [.imm 0] })
    fbPatchTerm bHead (.br .uge .w64 (.v vCi) (.v 0) { target := bDone } { target := bHead + 1 })

/-- `FunId 13`: `fn_hint_lookup(chHash, keyLen, outLen) -> status` (`results = 1`).
Scans static hint table in `PF_R` `.rodata` for `(chHash, key[0..keyLen-1])`, copying
`outLen` words into `[r15 + CtxOff.retBuf]`. Enforces `keyLen <= 992` and `outLen <= 992`. -/
def buildHintLookupFunc : Func :=
  buildFunc "aiur_hint_lookup" [0, 1, 2] 1 .internal do
    let bKCapChk ← fbClose (.br .ugt .w64 (.v 1) (.imm (UInt64.ofNat CtxOff.argBufWords)) { target := 0 } { target := 0 })
    let bOCapBlk := (← get).blocks.size
    fbBegin
    let bOCapChk ← fbClose (.br .ugt .w64 (.v 2) (.imm (UInt64.ofNat CtxOff.retBufWords)) { target := 0 } { target := 0 })
    let bMagicBlk := (← get).blocks.size
    fbBegin
    let ro ← fbAssign (.arg (.imm rodataBaseU64))
    let magic ← fbLoadMem ro 0x00
    let bMagic ← fbClose (.br .ne .w64 (.v magic) (.imm ioArenaMagic) { target := 0 } { target := 0 })
    fbBegin
    let hintsOff ← fbLoadMem ro 0x28
    let hBase ← fbAssign (.bin .add .w64 (.v ro) (.v hintsOff))
    let hCount ← fbLoadMem hBase 0
    let firstRec ← fbAssign (.bin .add .w64 (.v hBase) (.imm 8))
    let keyPtr ← fbAssign (.addr { base := some .ctx, disp := CtxOff.argBuf })
    let dstPtr ← fbAssign (.addr { base := some .ctx, disp := CtxOff.retBuf })
    let bStart ← fbClose (.jump { target := 0 })
    let vIdx ← fbFresh
    let vCur ← fbFresh
    fbBegin [vIdx, vCur]
    let bHead ← fbClose (.br .uge .w64 (.v vIdx) (.v hCount) { target := 0 } { target := 0 })
    fbBegin
    let rHash ← fbLoadMem vCur 0
    let rKLen ← fbLoadMem vCur 8
    let rOLen ← fbLoadMem vCur 16
    let totWords ← fbAssign (.bin .add .w64 (.v rKLen) (.v rOLen))
    let recWords ← fbAssign (.bin .add .w64 (.v totWords) (.imm 3))
    let recBytes ← fbAssign (.bin .shl .w64 (.v recWords) (.imm 3))
    let nextRec ← fbAssign (.bin .add .w64 (.v vCur) (.v recBytes))
    let bHashChk ← fbClose (.br .ne .w64 (.v rHash) (.v 0) { target := 0 } { target := 0 })
    fbBegin
    let bKLenChk ← fbClose (.br .ne .w64 (.v rKLen) (.v 1) { target := 0 } { target := 0 })
    fbBegin
    let bOLenChk ← fbClose (.br .ne .w64 (.v rOLen) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    let recKeyPtr ← fbAssign (.bin .add .w64 (.v vCur) (.imm 24))
    let isEq ← fbCall1 RuntimeIds.wordsEq [.v keyPtr, .v recKeyPtr, .v 1]
    let bEqChk ← fbClose (.br .eq .w64 (.v isEq) (.imm 0) { target := 0 } { target := 0 })
    -- Match! Copy outLen words
    fbBegin
    let kBytes ← fbAssign (.bin .shl .w64 (.v 1) (.imm 3))
    let recOutPtr ← fbAssign (.bin .add .w64 (.v recKeyPtr) (.v kBytes))
    let bCopyStart ← fbClose (.jump { target := 0 })
    let vCi ← fbFresh
    fbBegin [vCi]
    let bCopyHead ← fbClose (.br .uge .w64 (.v vCi) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    let w ← fbAssign (.load .w64 .zero { base := some (.v recOutPtr), index := some (vCi, .eight), disp := 0 })
    fbEmit (.store .w64 { base := some (.v dstPtr), index := some (vCi, .eight), disp := 0 } (.v w))
    let ci' ← fbAssign (.bin .add .w64 (.v vCi) (.imm 1))
    let _ ← fbClose (.jump { target := bCopyHead, args := [.v ci'] })
    fbBegin
    let bOk ← fbClose (.ret [.imm 0])
    -- Next hint record
    fbBegin
    let idx' ← fbAssign (.bin .add .w64 (.v vIdx) (.imm 1))
    let bNext ← fbClose (.jump { target := bHead, args := [.v idx', .v nextRec] })
    -- Not found
    fbBegin [] true
    fbStoreCtx CtxOff.errCode (.imm ErrCode.ioOrHint)
    let bErr ← fbClose (.ret [.imm 1])
    fbPatchTerm bKCapChk (.br .ugt .w64 (.v 1) (.imm (UInt64.ofNat CtxOff.argBufWords)) { target := bErr } { target := bOCapBlk })
    fbPatchTerm bOCapChk (.br .ugt .w64 (.v 2) (.imm (UInt64.ofNat CtxOff.retBufWords)) { target := bErr } { target := bMagicBlk })
    fbPatchTerm bMagic (.br .ne .w64 (.v magic) (.imm ioArenaMagic) { target := bErr } { target := bStart })
    fbPatchTerm bStart (.jump { target := bHead, args := [.imm 0, .v firstRec] })
    fbPatchTerm bHead (.br .uge .w64 (.v vIdx) (.v hCount) { target := bErr } { target := bHashChk })
    fbPatchTerm bHashChk (.br .ne .w64 (.v rHash) (.v 0) { target := bNext } { target := bKLenChk })
    fbPatchTerm bKLenChk (.br .ne .w64 (.v rKLen) (.v 1) { target := bNext } { target := bOLenChk })
    fbPatchTerm bOLenChk (.br .ne .w64 (.v rOLen) (.v 2) { target := bNext } { target := bEqChk })
    fbPatchTerm bEqChk (.br .eq .w64 (.v isEq) (.imm 0) { target := bNext } { target := bCopyStart })
    fbPatchTerm bCopyStart (.jump { target := bCopyHead, args := [.imm 0] })
    fbPatchTerm bCopyHead (.br .uge .w64 (.v vCi) (.v 2) { target := bOk } { target := bCopyHead + 1 })

/-- Emit one RFC 7693 §3.1 quarter-round `G(ia, ib, ic, id, m_x, m_y)` operating on `v[0..15]`
stored at `[r15 + CtxOff.scratchBuf]` and `m[0..15]` at `[r15 + CtxOff.scratchBuf + 128]`. -/
private def emitBlake2bG (ia ib ic id : Int) (mx my : VReg) : FB Unit := do
  let a0 ← fbLoadCtx (CtxOff.scratchBuf + ia * 8)
  let b0 ← fbLoadCtx (CtxOff.scratchBuf + ib * 8)
  let c0 ← fbLoadCtx (CtxOff.scratchBuf + ic * 8)
  let d0 ← fbLoadCtx (CtxOff.scratchBuf + id * 8)
  -- a = a + b + mx; d = ror(d ^ a, 32)
  let a1 ← fbAssign (.bin .add .w64 (.v a0) (.v b0))
  let a2 ← fbAssign (.bin .add .w64 (.v a1) (.v mx))
  let d1 ← fbAssign (.bin .xor .w64 (.v d0) (.v a2))
  let d2 ← fbAssign (.bin .ror .w64 (.v d1) (.imm 32))
  -- c = c + d; b = ror(b ^ c, 24)
  let c1 ← fbAssign (.bin .add .w64 (.v c0) (.v d2))
  let b1 ← fbAssign (.bin .xor .w64 (.v b0) (.v c1))
  let b2 ← fbAssign (.bin .ror .w64 (.v b1) (.imm 24))
  -- a = a + b + my; d = ror(d ^ a, 16)
  let a3 ← fbAssign (.bin .add .w64 (.v a2) (.v b2))
  let a4 ← fbAssign (.bin .add .w64 (.v a3) (.v my))
  let d3 ← fbAssign (.bin .xor .w64 (.v d2) (.v a4))
  let d4 ← fbAssign (.bin .ror .w64 (.v d3) (.imm 16))
  -- c = c + d; b = ror(b ^ c, 63)
  let c2 ← fbAssign (.bin .add .w64 (.v c1) (.v d4))
  let b3 ← fbAssign (.bin .xor .w64 (.v b2) (.v c2))
  let b4 ← fbAssign (.bin .ror .w64 (.v b3) (.imm 63))
  fbStoreCtx (CtxOff.scratchBuf + ia * 8) (.v a4)
  fbStoreCtx (CtxOff.scratchBuf + ib * 8) (.v b4)
  fbStoreCtx (CtxOff.scratchBuf + ic * 8) (.v c2)
  fbStoreCtx (CtxOff.scratchBuf + id * 8) (.v d4)

/-- `FunId 14`: `fn_b2m16_compress() -> status` (`results = 1`).
Full RFC 7693 12-round `BLAKE2b-512` compression function matching `IxCC.Crypto.B2M16.compress`
bit-for-bit! Reads 50 Goldilocks words from `[r15 + CtxOff.argBuf]`:
- `h[0..7]` as 16×32-bit limbs `(lo32, hi32)` at `argBuf[0..15]`;
- `m[0..15]` as 32×32-bit limbs `(lo32, hi32)` at `argBuf[16..47]`;
- `t_lo` at `argBuf[48]`, `is_final` (`0`/`1`) at `argBuf[49]`.
Writes finalized 512-bit digest `h_out[0..7]` as 16×32-bit limbs `(lo32, hi32)` into
`[r15 + CtxOff.retBuf .. +120]` and increments `r15.b2m16Calls += 1`! -/
def buildB2M16CompressFunc : Func :=
  buildFunc "aiur_b2m16_compress" [] 1 .internal do
    let ro ← fbAssign (.arg (.imm rodataBaseU64))
    let ivOff ← fbLoadMem ro 0x30
    let ivBase ← fbAssign (.bin .add .w64 (.v ro) (.v ivOff))
    let sigmaBase ← fbAssign (.bin .add .w64 (.v ivBase) (.imm 64))
    -- Pack h[0..7] from argBuf[0..15] into scratchBuf[0..56] (v[0..7])
    for i in [:8] do
      let lo ← fbLoadCtx (CtxOff.argBuf + Int.ofNat ((2 * i) * 8))
      let hi ← fbLoadCtx (CtxOff.argBuf + Int.ofNat ((2 * i + 1) * 8))
      let hiS ← fbAssign (.bin .shl .w64 (.v hi) (.imm 32))
      let w ← fbAssign (.bin .or .w64 (.v lo) (.v hiS))
      fbStoreCtx (CtxOff.scratchBuf + Int.ofNat (i * 8)) (.v w)
    -- Pack m[0..15] from argBuf[16..47] into scratchBuf[128..248]
    for i in [:16] do
      let lo ← fbLoadCtx (CtxOff.argBuf + Int.ofNat ((16 + 2 * i) * 8))
      let hi ← fbLoadCtx (CtxOff.argBuf + Int.ofNat ((16 + 2 * i + 1) * 8))
      let hiS ← fbAssign (.bin .shl .w64 (.v hi) (.imm 32))
      let w ← fbAssign (.bin .or .w64 (.v lo) (.v hiS))
      fbStoreCtx (CtxOff.scratchBuf + 128 + Int.ofNat (i * 8)) (.v w)
    -- Initialize v[8..15] from IV[0..7], XORing t_lo into v[12] and f0 into v[14]
    let tLo ← fbLoadCtx (CtxOff.argBuf + 48 * 8)
    let isFin ← fbLoadCtx (CtxOff.argBuf + 49 * 8)
    let f0Mask ← fbAssign (.select .ne .w64 (.v isFin) (.imm 0) (.imm 0xFFFFFFFFFFFFFFFF) (.imm 0))
    for i in [:8] do
      let iv ← fbLoadMem ivBase (Int.ofNat (i * 8))
      let vInit ←
        if i == 4 then fbAssign (.bin .xor .w64 (.v iv) (.v tLo))
        else if i == 6 then fbAssign (.bin .xor .w64 (.v iv) (.v f0Mask))
        else pure iv
      fbStoreCtx (CtxOff.scratchBuf + Int.ofNat ((8 + i) * 8)) (.v vInit)
    let mBase ← fbAssign (.addr { base := some .ctx, disp := CtxOff.scratchBuf + 128 })
    let bLoopStart ← fbClose (.jump { target := 0 })
    -- Round loop: r = 0..11
    let vR ← fbFresh
    fbBegin [vR]
    let bLoopHead ← fbClose (.br .uge .w64 (.v vR) (.imm 12) { target := 0 } { target := 0 })
    fbBegin
    let rOff ← fbAssign (.bin .shl .w64 (.v vR) (.imm 4)) -- r * 16 bytes
    let rowPtr ← fbAssign (.bin .add .w64 (.v sigmaBase) (.v rOff))
    let loadM (k : Nat) : FB VReg := do
      let byteOff ← fbLoadMem rowPtr (Int.ofNat k) .w8
      fbAssign (.load .w64 .zero { base := some (.v mBase), index := some (byteOff, .one), disp := 0 })
    -- 4 column Gs
    let m0 ← loadM 0; let m1 ← loadM 1; emitBlake2bG 0 4 8 12 m0 m1
    let m2 ← loadM 2; let m3 ← loadM 3; emitBlake2bG 1 5 9 13 m2 m3
    let m4 ← loadM 4; let m5 ← loadM 5; emitBlake2bG 2 6 10 14 m4 m5
    let m6 ← loadM 6; let m7 ← loadM 7; emitBlake2bG 3 7 11 15 m6 m7
    -- 4 diagonal Gs
    let m8 ← loadM 8; let m9 ← loadM 9; emitBlake2bG 0 5 10 15 m8 m9
    let m10 ← loadM 10; let m11 ← loadM 11; emitBlake2bG 1 6 11 12 m10 m11
    let m12 ← loadM 12; let m13 ← loadM 13; emitBlake2bG 2 7 8 13 m12 m13
    let m14 ← loadM 14; let m15 ← loadM 15; emitBlake2bG 3 4 9 14 m14 m15
    let r' ← fbAssign (.bin .add .w64 (.v vR) (.imm 1))
    let _ ← fbClose (.jump { target := bLoopHead, args := [.v r'] })
    -- Finalize: h_out[i] = h_in[i] ^ v[i] ^ v[i+8], unpack into 16×32-bit limbs in retBuf
    fbBegin
    for i in [:8] do
      let hLo ← fbLoadCtx (CtxOff.argBuf + Int.ofNat ((2 * i) * 8))
      let hHi ← fbLoadCtx (CtxOff.argBuf + Int.ofNat ((2 * i + 1) * 8))
      let hHiS ← fbAssign (.bin .shl .w64 (.v hHi) (.imm 32))
      let hIn ← fbAssign (.bin .or .w64 (.v hLo) (.v hHiS))
      let vi ← fbLoadCtx (CtxOff.scratchBuf + Int.ofNat (i * 8))
      let vi8 ← fbLoadCtx (CtxOff.scratchBuf + Int.ofNat ((8 + i) * 8))
      let x1 ← fbAssign (.bin .xor .w64 (.v hIn) (.v vi))
      let hOut ← fbAssign (.bin .xor .w64 (.v x1) (.v vi8))
      let oLo ← fbAssign (.bin .and .w64 (.v hOut) (.imm 0xFFFFFFFF))
      let oHi ← fbAssign (.bin .shr .w64 (.v hOut) (.imm 32))
      fbStoreCtx (CtxOff.retBuf + Int.ofNat ((2 * i) * 8)) (.v oLo)
      fbStoreCtx (CtxOff.retBuf + Int.ofNat ((2 * i + 1) * 8)) (.v oHi)
    let bc0 ← fbLoadCtx CtxOff.b2m16Calls
    let bc1 ← fbAssign (.bin .add .w64 (.v bc0) (.imm 1))
    fbStoreCtx CtxOff.b2m16Calls (.v bc1)
    let bDone ← fbClose (.ret [.imm 0])
    fbPatchTerm bLoopStart (.jump { target := bLoopHead, args := [.imm 0] })
    fbPatchTerm bLoopHead (.br .uge .w64 (.v vR) (.imm 12) { target := bDone } { target := bLoopHead + 1 })

/-- `FunId 15`: `fn_io_read_at(channelId, offset, count) -> status` (`results = 1`).
Zero-copy random-access read of `count` Goldilocks words at `[offset .. offset + count)` from
`PF_R` `.rodata` `IOBuffer` channel `channelId` into `[r15 + CtxOff.retBuf]`.
Enforces fail-closed `count <= CtxOff.retBufWords` (992, `retBuf` capacity `0x2100..0x3FFF`)
alongside overflow-safe `offset <= wordLen && count <= wordLen - offset`, preventing any write
into the worker bump arena at `0x4000`. -/
def buildIoReadAtFunc : Func :=
  buildFunc "aiur_io_read_at" [0, 1, 2] 1 .internal do
    let bCapChk ← fbClose (.br .ugt .w64 (.v 2) (.imm (UInt64.ofNat CtxOff.retBufWords)) { target := 0 } { target := 0 })
    let bMagicBlk := (← get).blocks.size
    fbBegin
    let ro ← fbAssign (.arg (.imm rodataBaseU64))
    let magic ← fbLoadMem ro 0x00
    let bMagic ← fbClose (.br .ne .w64 (.v magic) (.imm ioArenaMagic) { target := 0 } { target := 0 })
    fbBegin
    let numCh ← fbLoadMem ro 0x10
    let dirOff ← fbLoadMem ro 0x20
    let dirBase ← fbAssign (.bin .add .w64 (.v ro) (.v dirOff))
    let bScanStart ← fbClose (.jump { target := 0 })
    let vIdx ← fbFresh
    fbBegin [vIdx]
    let bScanHead ← fbClose (.br .uge .w64 (.v vIdx) (.v numCh) { target := 0 } { target := 0 })
    fbBegin
    let off24 ← fbAssign (.bin .mul .w64 (.v vIdx) (.imm 24))
    let entryPtr ← fbAssign (.bin .add .w64 (.v dirBase) (.v off24))
    let cid ← fbLoadMem entryPtr 0
    let bMatch ← fbClose (.br .eq .w64 (.v cid) (.v 0) { target := 0 } { target := 0 })
    fbBegin
    let idx' ← fbAssign (.bin .add .w64 (.v vIdx) (.imm 1))
    let bNextCh ← fbClose (.jump { target := bScanHead, args := [.v idx'] })
    -- Channel matched! Overflow-safe bounds check: offset <= wordLen && count <= wordLen - offset
    fbBegin
    let dataOff ← fbLoadMem entryPtr 8
    let wordLen ← fbLoadMem entryPtr 16
    let bOffChk ← fbClose (.br .ugt .w64 (.v 1) (.v wordLen) { target := 0 } { target := 0 })
    fbBegin
    let rem ← fbAssign (.bin .sub .w64 (.v wordLen) (.v 1))
    let bCntChk ← fbClose (.br .ugt .w64 (.v 2) (.v rem) { target := 0 } { target := 0 })
    fbBegin
    let dataBase ← fbAssign (.bin .add .w64 (.v ro) (.v dataOff))
    let offBytes ← fbAssign (.bin .shl .w64 (.v 1) (.imm 3))
    let srcPtr ← fbAssign (.bin .add .w64 (.v dataBase) (.v offBytes))
    let dstPtr ← fbAssign (.addr { base := some .ctx, disp := CtxOff.retBuf })
    let bCopyStart ← fbClose (.jump { target := 0 })
    let vCi ← fbFresh
    fbBegin [vCi]
    let bCopyHead ← fbClose (.br .uge .w64 (.v vCi) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    let w ← fbAssign (.load .w64 .zero { base := some (.v srcPtr), index := some (vCi, .eight), disp := 0 })
    fbEmit (.store .w64 { base := some (.v dstPtr), index := some (vCi, .eight), disp := 0 } (.v w))
    let ci' ← fbAssign (.bin .add .w64 (.v vCi) (.imm 1))
    let _ ← fbClose (.jump { target := bCopyHead, args := [.v ci'] })
    fbBegin
    let bOk ← fbClose (.ret [.imm 0])
    fbBegin [] true
    fbStoreCtx CtxOff.errCode (.imm ErrCode.ioOrHint)
    let bErr ← fbClose (.ret [.imm 1])
    fbPatchTerm bCapChk (.br .ugt .w64 (.v 2) (.imm (UInt64.ofNat CtxOff.retBufWords)) { target := bErr } { target := bMagicBlk })
    fbPatchTerm bMagic (.br .ne .w64 (.v magic) (.imm ioArenaMagic) { target := bErr } { target := bScanStart })
    fbPatchTerm bScanStart (.jump { target := bScanHead, args := [.imm 0] })
    fbPatchTerm bScanHead (.br .uge .w64 (.v vIdx) (.v numCh) { target := bErr } { target := bMatch })
    fbPatchTerm bMatch (.br .eq .w64 (.v cid) (.v 0) { target := bOffChk } { target := bNextCh })
    fbPatchTerm bOffChk (.br .ugt .w64 (.v 1) (.v wordLen) { target := bErr } { target := bCntChk })
    fbPatchTerm bCntChk (.br .ugt .w64 (.v 2) (.v rem) { target := bErr } { target := bCopyStart })
    fbPatchTerm bCopyStart (.jump { target := bCopyHead, args := [.imm 0] })
    fbPatchTerm bCopyHead (.br .uge .w64 (.v vCi) (.v 2) { target := bOk } { target := bCopyHead + 1 })

/-- `FunId 16`: `fn_gl_inv_zero_safe(a) -> inv` (`results = 1`).
Total Goldilocks inverse hint (`goldilocks.inverse`): returns `0` for `a == 0`, else `a^(p-2) mod p`. -/
def buildGlInvZeroSafeFunc : Func :=
  buildFunc "aiur_gl_inv_zero_safe" [0] 1 .internal do
    let _ ← fbClose (.br .eq .w64 (.v 0) (.imm 0) { target := 1 } { target := 2 })
    fbBegin
    let _ ← fbClose (.ret [.imm 0])
    fbBegin
    let (_, inv) ← fbCall2 RuntimeIds.glInv [.v 0]
    let _ ← fbClose (.ret [.v inv])

/-- `FunId 17`: `fn_gl_ext5_inv() -> status` (`results = 1`).
Exact Frobenius inversion in `Fp5 = Fp[X] / (X^5 - 3)` (`goldilocks.ext5_inverse`, `0 ↦ 0`):
reads `a[0..4]` from `argBuf[0..4]`, computes `t1 = φ(a)·φ²(a)`, `t2 = φ²(t1)`, `adj = t1·t2`,
`norm = (a·adj).c0`, `inv = glInvZeroSafe(norm) · adj`, writes `inv[0..4]` to `retBuf[0..4]`. -/
def buildGlExt5InvFunc : Func :=
  buildFunc "aiur_gl_ext5_inv" [] 1 .internal do
    let mut a : Array VReg := Array.mkEmpty 5
    for i in [:5] do
      a := a.push (← fbLoadCtx (CtxOff.argBuf + Int.ofNat (i * 8)))
    let scaleFrob1 (xs : Array VReg) : FB (Array VReg) := do
      let x1 ← fbLiftLirB (emitGlMul (.v xs[1]!) (.imm fp5Zeta1))
      let x2 ← fbLiftLirB (emitGlMul (.v xs[2]!) (.imm fp5Zeta2))
      let x3 ← fbLiftLirB (emitGlMul (.v xs[3]!) (.imm fp5Zeta3))
      let x4 ← fbLiftLirB (emitGlMul (.v xs[4]!) (.imm fp5Zeta4))
      pure #[xs[0]!, x1, x2, x3, x4]
    let scaleFrob2 (xs : Array VReg) : FB (Array VReg) := do
      let x1 ← fbLiftLirB (emitGlMul (.v xs[1]!) (.imm fp5Zeta2))
      let x2 ← fbLiftLirB (emitGlMul (.v xs[2]!) (.imm fp5Zeta4))
      let x3 ← fbLiftLirB (emitGlMul (.v xs[3]!) (.imm fp5Zeta1))
      let x4 ← fbLiftLirB (emitGlMul (.v xs[4]!) (.imm fp5Zeta3))
      pure #[xs[0]!, x1, x2, x3, x4]
    let f1 ← scaleFrob1 a
    let f2 ← scaleFrob2 a
    let t1 ← fbLiftLirB (emitFp5MulLir f1 f2)
    let t2 ← scaleFrob2 t1
    let adj ← fbLiftLirB (emitFp5MulLir t1 t2)
    -- norm = a0*adj0 + 3*(a1*adj4 + a2*adj3 + a3*adj2 + a4*adj1)
    let n0 ← fbLiftLirB (emitGlMul (.v a[0]!) (.v adj[0]!))
    let p1 ← fbLiftLirB (emitGlMul (.v a[1]!) (.v adj[4]!))
    let p2 ← fbLiftLirB (emitGlMul (.v a[2]!) (.v adj[3]!))
    let p3 ← fbLiftLirB (emitGlMul (.v a[3]!) (.v adj[2]!))
    let p4 ← fbLiftLirB (emitGlMul (.v a[4]!) (.v adj[1]!))
    let s12 ← fbLiftLirB (emitGlAdd (.v p1) (.v p2))
    let s34 ← fbLiftLirB (emitGlAdd (.v p3) (.v p4))
    let sAll ← fbLiftLirB (emitGlAdd (.v s12) (.v s34))
    let s3 ← fbLiftLirB (emitGlMul (.v sAll) (.imm 3))
    let norm ← fbLiftLirB (emitGlAdd (.v n0) (.v s3))
    let invNorm ← fbCall1 RuntimeIds.glInvZeroSafe [.v norm]
    for i in [:5] do
      let outI ← fbLiftLirB (emitGlMul (.v adj[i]!) (.v invNorm))
      fbStoreCtx (CtxOff.retBuf + Int.ofNat (i * 8)) (.v outI)
    let _ ← fbClose (.ret [.imm 0])

/-- Assemble the 16 internal runtime helper functions (`FunId 2..17`) for an `ExecProgram`. -/
def buildRuntimeHelpers (cfg : ExecConfig) : Array Func :=
  #[buildGlSqrNFunc,
    buildGlInvFunc RuntimeIds.glSqrN,
    buildArenaAllocFunc,
    buildHashWordsFunc,
    buildWordsEqFunc,
    buildMemoLookupFunc,
    buildMemoInsertFunc cfg.memoTableCap cfg.adaptiveEvictRows,
    buildRomStoreFunc cfg.romTableCap,
    buildRomLoadFunc,
    buildIoReadFunc,
    buildIoWriteFunc,
    buildHintLookupFunc,
    buildB2M16CompressFunc,
    buildIoReadAtFunc,
    buildGlInvZeroSafeFunc,
    buildGlExt5InvFunc]

end IxCCAiurNative
