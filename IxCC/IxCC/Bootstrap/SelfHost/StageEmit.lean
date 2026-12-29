import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.XlCodec
import IxCC.Bootstrap.SelfHost.StackingClean
import IxCC.Src.NatMap
import IxCC.X86.Layout.Tunnel
import IxCC.X86.Layout.Order
import IxCC.X86.Layout.Linearize
import IxCC.X86.FuelSafepoint
import IxCC.X86.ELF

/-!
# Self-Hosted Compiler Stage 19: Stacking, Layout, Block Sharing, Compact Encoding & Validated ELF64 Emission

100% pure, first-order, linear-time `ByteArray` concatenation (`WireBuf.wEmpty` / `WireBuf.wAppend`,
zero `ByteArray.emptyWithCapacity` / `ByteArray.append` reallocation loops, zero `Id.run do` /
`Option` `do` / `for`-loop / `instBEqMnemonic` closures), `orderCheckClean` O(B log B) layout
validation, hash-free certified bottom-up block sharing (`shareProgramCheckedClean`), compact
`rel8` relaxation + 16-byte loop alignment (`planForProgramK` + `encodeCompactClean`), first-order
retry + direct-continuation multi-slab refill analysis, and fail-closed readback ELF64 object
validation (`checkElfClean`, zero `List UInt8` / chained-`&&` blowup).
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageEmit

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.XlCodec
open IxCC.Bootstrap.SelfHost.StackingClean
open IxCC.X86.Encode (Chunk Fixup Relocation fitsSigned32 patchSigned32 intrinsicSymbol
  encodeOp encodeInstr encodeBlock rel32)
open IxCC.X86.FuelSafepoint (FuelStats SlabRefillSite DirectSlabRefillSite RefillPatchKind
  TrackLoc BumpTag clampCost slowStubTemplate slowStubLen yieldSymbol slabRefillTemplate
  slabAllocSymbol bumpCell limitCell entrySpCell fastHeaderBytesFor buildDirectSlabRefillStub)
open IxCC.X86.ELF (alignUp validName runtimeSymbols listIndex? relocationEntry
  nullSymbol textSectionSymbol functionSymbol undefinedFunctionSymbol
  buildStringTable sectionNames requireOffset provenanceNote nullSectionHeader
  SectionHeader elfHeader)

private def patchSigned8Clean (input : ByteArray) (offset : Nat) (value : Int) :
    Except IxCC.X86.Encode.Error ByteArray :=
  if offset + 1 ≤ input.size then
    .ok (input.set! offset (IxCC.X86.Encode.signed8Byte value))
  else
    .error (.invalidPatch offset input.size)

private def patchSigned32Clean (input : ByteArray) (offset : Nat) (value : Int) :
    Except IxCC.X86.Encode.Error ByteArray :=
  if offset + 4 ≤ input.size then
    let u := (Int32.ofInt value).toUInt32
    let b0 := (u &&& 0xFF).toUInt8
    let b1 := ((u >>> 8) &&& 0xFF).toUInt8
    let b2 := ((u >>> 16) &&& 0xFF).toUInt8
    let b3 := ((u >>> 24) &&& 0xFF).toUInt8
    let t0 := input.set! offset b0
    let t1 := t0.set! (offset + 1) b1
    let t2 := t1.set! (offset + 2) b2
    .ok (t2.set! (offset + 3) b3)
  else
    .error (.invalidPatch offset input.size)

private def renderEncodeError : IxCC.X86.Encode.Error → String
  | .malformedControl => "x86 encode: malformed control"
  | .missingBlock b => s!"x86 encode: missing block {b.toNat}"
  | .displacementOutOfRange src dst => s!"x86 encode: displacement out of range ({src} -> {dst})"
  | .invalidPatch off sz => s!"x86 encode: invalid patch at {off} (size {sz})"

private def totalChunkBytes (chunks : Array Chunk) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < chunks.size then totalChunkBytes chunks fuel (i + 1) (acc + chunks[i].bytes.size)
    else acc

private def concatChunksLoop (chunks : Array Chunk) : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < chunks.size then concatChunksLoop chunks fuel (i + 1) (wAppend acc chunks[i].bytes)
    else acc

private def applyFixupsLoop (fixups : Array Fixup) (offsets : Array Nat) :
    Nat → Nat → ByteArray → Array Relocation →
    Except IxCC.X86.Encode.Error (ByteArray × Array Relocation)
  | 0, _, text, rels => .ok (text, rels)
  | fuel + 1, i, text, rels =>
    if h : i < fixups.size then
      let fixup := fixups[i]
      match fixup.target with
      | .intrinsic intr =>
        let rels' := rels.push
          { offset := fixup.offset, symbol := intrinsicSymbol intr, addend := -4 }
        applyFixupsLoop fixups offsets fuel (i + 1) text rels'
      | .block target =>
        match offsets[target.toNat]? with
        | none => .error (.missingBlock target)
        | some targetOffset =>
          let afterPatch := fixup.offset + 4
          let disp := Int.ofNat targetOffset - Int.ofNat afterPatch
          if fitsSigned32 disp then
            match patchSigned32Clean text fixup.offset disp with
            | .error e => .error e
            | .ok text' => applyFixupsLoop fixups offsets fuel (i + 1) text' rels
          else .error (.displacementOutOfRange afterPatch targetOffset)
    else .ok (text, rels)

private def appendFuelStubsLoop (mask : Array Bool) (costs : Array Nat)
    (offsets hdrLens : Array Nat) :
    Nat → Nat → ByteArray → Array Relocation → Nat → Nat → Nat → Nat →
    Except IxCC.X86.Encode.Error (ByteArray × Array Relocation × Nat × Nat × Nat × Nat)
  | 0, _, text, rels, sp, mn, mx, tot => .ok (text, rels, sp, mn, mx, tot)
  | fuel + 1, i, text, rels, sp, mn, mx, tot =>
    if i < offsets.size then
      if mask[i]?.getD false then
        let cost := clampCost (costs[i]?.getD 1)
        let hdrLen := hdrLens[i]?.getD 0
        let blockOff := offsets[i]?.getD 0
        let bodyOff := blockOff + hdrLen
        let stubOff := text.size
        let jbeDelta := Int.ofNat stubOff - Int.ofNat bodyOff
        if !fitsSigned32 jbeDelta then .error (.displacementOutOfRange bodyOff stubOff)
        else
          match patchSigned32Clean text (bodyOff - 4) jbeDelta with
          | .error e => .error e
          | .ok text1 =>
            let text2 := wAppend text1 slowStubTemplate
            let jmpDelta := Int.ofNat bodyOff - Int.ofNat (stubOff + slowStubLen)
            if !fitsSigned32 jmpDelta then
              .error (.displacementOutOfRange (stubOff + slowStubLen) bodyOff)
            else
              match patchSigned32Clean text2 (stubOff + 8) jmpDelta with
              | .error e => .error e
              | .ok text3 =>
                let rels' := rels.push
                  { offset := stubOff + 2, symbol := yieldSymbol, addend := -4 }
                let mn' := if sp == 0 then cost else min mn cost
                let mx' := if sp == 0 then cost else max mx cost
                appendFuelStubsLoop mask costs offsets hdrLens fuel (i + 1)
                  text3 rels' (sp + 1) mn' mx' (tot + cost)
      else
        appendFuelStubsLoop mask costs offsets hdrLens fuel (i + 1) text rels sp mn mx tot
    else .ok (text, rels, sp, mn, mx, tot)

private def patchSlabStubOne (text : ByteArray) (rels : Array Relocation)
    (patchOff : Nat) (stubBytes : ByteArray) (targetOff targetJmpOff oomOff oomJmpOff callRelocOff : Nat) :
    Except IxCC.X86.Encode.Error (ByteArray × Array Relocation) :=
  let stubOff := text.size
  let brDelta := Int.ofNat stubOff - Int.ofNat (patchOff + 4)
  if !fitsSigned32 brDelta then .error (.displacementOutOfRange (patchOff + 4) stubOff)
  else
    match patchSigned32Clean text patchOff brDelta with
    | .error e => .error e
    | .ok text1 =>
      let text2 := wAppend text1 stubBytes
      let tDispOff := stubOff + targetJmpOff
      let tDelta := Int.ofNat targetOff - Int.ofNat (tDispOff + 4)
      if !fitsSigned32 tDelta then .error (.displacementOutOfRange (tDispOff + 4) targetOff)
      else
        match patchSigned32Clean text2 tDispOff tDelta with
        | .error e => .error e
        | .ok text3 =>
          let oDispOff := stubOff + oomJmpOff
          let oDelta := Int.ofNat oomOff - Int.ofNat (oDispOff + 4)
          if !fitsSigned32 oDelta then .error (.displacementOutOfRange (oDispOff + 4) oomOff)
          else
            match patchSigned32Clean text3 oDispOff oDelta with
            | .error e => .error e
            | .ok text4 =>
              .ok (text4, rels.push { offset := stubOff + callRelocOff, symbol := slabAllocSymbol, addend := -4 })

private def appendSlabStubsLoop (refillPatches : Array (Option (RefillPatchKind × Nat)))
    (offsets hdrLens : Array Nat) (failHeapOff : Nat) :
    Nat → Nat → ByteArray → Array Relocation → Nat →
    Except IxCC.X86.Encode.Error (ByteArray × Array Relocation × Nat)
  | 0, _, text, rels, cnt => .ok (text, rels, cnt)
  | fuel + 1, bIdx, text, rels, cnt =>
    if bIdx < refillPatches.size then
      match refillPatches[bIdx]?.join with
      | none =>
        appendSlabStubsLoop refillPatches offsets hdrLens failHeapOff fuel (bIdx + 1) text rels cnt
      | some (.retry site, dispInBlock) =>
        let tmpl := slabRefillTemplate
        let patchOff := offsets[bIdx]?.getD 0 + dispInBlock
        let retryTarget := offsets[site.blockA]?.getD 0 + hdrLens[site.blockA]?.getD 0
        match patchSlabStubOne text rels patchOff tmpl.bytes
            retryTarget tmpl.retryJmpOff failHeapOff tmpl.oomJmpOff tmpl.callRelocOff with
        | .error e => .error e
        | .ok (text', rels') =>
          appendSlabStubsLoop refillPatches offsets hdrLens failHeapOff fuel (bIdx + 1)
            text' rels' (cnt + 1)
      | some (.direct site, dispInBlock) =>
        let dstub := buildDirectSlabRefillStub site
        let patchOff := offsets[bIdx]?.getD 0 + dispInBlock
        let succTarget := offsets[site.succBlock]?.getD 0
        match patchSlabStubOne text rels patchOff dstub.bytes
            succTarget dstub.succJmpOff failHeapOff dstub.oomJmpOff dstub.callRelocOff with
        | .error e => .error e
        | .ok (text', rels') =>
          appendSlabStubsLoop refillPatches offsets hdrLens failHeapOff fuel (bIdx + 1)
            text' rels' (cnt + 1)
    else .ok (text, rels, cnt)

/-! ## First-Order Multi-Slab Refill Site Discovery (Retry + Direct Continuation) -/

private def isMovEax1Clean : IxCC.X86.Instr → Bool
  | .op o [.reg .rax, .imm 1] =>
    match o.mn, o.w, o.form, o.src with
    | .mov, .w32, .OI, .w32 => true
    | _, _, _, _ => false
  | _ => false

private def isUnwindEntrySpClean : IxCC.X86.Instr → Bool
  | .unwind m => m == entrySpCell
  | _ => false

private def failHeapBlockLoop (blocks : Array IxCC.X86.Block) :
    Nat → Nat → Option IxCC.X86.BlockId
  | 0, _ => none
  | fuel + 1, i =>
    if h : i < blocks.size then
      let blk := blocks[i]
      let ok :=
        if h1 : blk.instructions.size = 1 then
          if isMovEax1Clean blk.instructions[0] then
            match blk.terminator with
            | .jump exitBlk =>
              match blocks[exitBlk.toNat]? with
              | some eblk =>
                match eblk.instructions[0]? with
                | some ins0 => isUnwindEntrySpClean ins0
                | none => false
              | none => false
            | _ => false
          else false
        else false
      if ok then some (UInt32.ofNat i)
      else failHeapBlockLoop blocks fuel (i + 1)
    else none

private def failHeapBlockClean? (prog : IxCC.X86.Program) : Option IxCC.X86.BlockId :=
  failHeapBlockLoop prog.blocks prog.blocks.size 0

private def bumpDeg (arr : Array Nat) (t : IxCC.X86.BlockId) : Array Nat :=
  let idx := t.toNat
  if h : idx < arr.size then arr.set idx (arr[idx] + 1) h else arr

private def blockInDegInstrs (ins : Array IxCC.X86.Instr) : Nat → Nat → Array Nat → Array Nat
  | 0, _, deg => deg
  | fuel + 1, i, deg =>
    if h : i < ins.size then
      let deg' := match ins[i] with
        | .call t => bumpDeg deg t
        | _ => deg
      blockInDegInstrs ins fuel (i + 1) deg'
    else deg

private def blockInDegreesLoop (blocks : Array IxCC.X86.Block) : Nat → Nat → Array Nat → Array Nat
  | 0, _, deg => deg
  | fuel + 1, i, deg =>
    if h : i < blocks.size then
      let blk := blocks[i]
      let deg1 := blockInDegInstrs blk.instructions blk.instructions.size 0 deg
      let deg2 := match blk.terminator with
        | .jump t | .tailCall t => bumpDeg deg1 t
        | .branch _ _ _ t f _ => bumpDeg (bumpDeg deg1 t) f
        | .ret | .externBlob _ => deg1
      blockInDegreesLoop blocks fuel (i + 1) deg2
    else deg

private def blockInDegreesClean (prog : IxCC.X86.Program) : Array Nat :=
  let n := prog.blocks.size
  blockInDegreesLoop prog.blocks n 0 (Array.replicate n 0)

private structure IdempState where
  defined      : List IxCC.X86.GPR := []
  extRead      : List IxCC.X86.GPR := []
  writtenSlots : List UInt32 := []
  extSlots     : List UInt32 := []
  sawBump      : Bool := false
  sawLimit     : Bool := false

private def memAddrRegsClean (m : IxCC.X86.MemAddr) : List IxCC.X86.GPR :=
  match m.base, m.index with
  | some r, some ix => [r, ix.gpr]
  | some r, none => [r]
  | none, some ix => [ix.gpr]
  | none, none => []

private def roleReads (r : IxCC.X86.Role) : Bool :=
  match r with
  | .read | .readWrite => true
  | _ => false

private def roleWrites (r : IxCC.X86.Role) : Bool :=
  match r with
  | .write | .readWrite => true
  | _ => false

private def scanIdempSlots :
    List IxCC.X86.Slot → List IxCC.X86.Arg →
    List IxCC.X86.GPR → List IxCC.X86.GPR → List UInt32 → List UInt32 → Bool → Bool →
    Option (List IxCC.X86.GPR × List IxCC.X86.GPR × List UInt32 × List UInt32 × Bool × Bool)
  | slot :: ss, arg :: as, uses, defs, rSlots, wSlots, sb, sl =>
    let reads := roleReads slot.role
    let writes := roleWrites slot.role
    match arg with
    | .mem m =>
      let uses' := uses ++ memAddrRegsClean m
      if slot.role == .address then
        scanIdempSlots ss as uses' defs rSlots wSlots sb sl
      else if m == bumpCell then
        if writes then none
        else scanIdempSlots ss as uses' defs rSlots wSlots true sl
      else if m == limitCell then
        if writes then none
        else scanIdempSlots ss as uses' defs rSlots wSlots sb true
      else if m.base == some .rsp && m.index.isNone then
        let rSlots' := if reads then m.displacement :: rSlots else rSlots
        let wSlots' := if writes then m.displacement :: wSlots else wSlots
        scanIdempSlots ss as uses' defs rSlots' wSlots' sb sl
      else none
    | .reg r =>
      let uses' := if reads then r :: uses else uses
      let defs' := if writes then r :: defs else defs
      scanIdempSlots ss as uses' defs' rSlots wSlots sb sl
    | .xmm _ => none
    | .imm _ => scanIdempSlots ss as uses defs rSlots wSlots sb sl
  | _, _, uses, defs, rSlots, wSlots, sb, sl =>
    some (uses, defs, rSlots, wSlots, sb, sl)

private def scanIdempImplicit :
    List IxCC.X86.Implicit → List IxCC.X86.GPR → List IxCC.X86.GPR →
    List IxCC.X86.GPR × List IxCC.X86.GPR
  | [], uses, defs => (uses, defs)
  | imp :: rest, uses, defs =>
    let uses' := if roleReads imp.role then imp.reg :: uses else uses
    let defs' := if roleWrites imp.role then imp.reg :: defs else defs
    scanIdempImplicit rest uses' defs'

private def addExtGprs (defined : List IxCC.X86.GPR) :
    List IxCC.X86.GPR → List IxCC.X86.GPR → List IxCC.X86.GPR
  | [], ext => ext
  | r :: rest, ext =>
    let ext' := if !defined.contains r && !ext.contains r then r :: ext else ext
    addExtGprs defined rest ext'

private def checkDefsClean (ext : List IxCC.X86.GPR) : List IxCC.X86.GPR → Bool
  | [] => true
  | r :: rest =>
    if ext.contains r || r == .r15 || r == .rsp then false else checkDefsClean ext rest

private def unionGprs : List IxCC.X86.GPR → List IxCC.X86.GPR → List IxCC.X86.GPR
  | [], acc => acc
  | r :: rest, acc => unionGprs rest (if acc.contains r then acc else r :: acc)

private def addExtU32 (written : List UInt32) : List UInt32 → List UInt32 → List UInt32
  | [], ext => ext
  | d :: rest, ext =>
    let ext' := if !written.contains d && !ext.contains d then d :: ext else ext
    addExtU32 written rest ext'

private def checkWSlotsClean (ext : List UInt32) : List UInt32 → Bool
  | [] => true
  | d :: rest => if ext.contains d then false else checkWSlotsClean ext rest

private def unionU32 : List UInt32 → List UInt32 → List UInt32
  | [], acc => acc
  | d :: rest, acc => unionU32 rest (if acc.contains d then acc else d :: acc)

private def checkIdempotentOpClean (o : IxCC.X86.Op) (args : List IxCC.X86.Arg)
    (st : IdempState) : Option IdempState :=
  let d := IxCC.X86.desc o
  if d.stack != .none || d.vecSem.isSome then none
  else
    match scanIdempSlots d.slots args [] [] [] [] st.sawBump st.sawLimit with
    | none => none
    | some (uses0, defs0, rSlots, wSlots, sb, sl) =>
      let (uses, defs) := scanIdempImplicit d.implicit uses0 defs0
      let ext := addExtGprs st.defined uses st.extRead
      if !checkDefsClean ext defs then none
      else
        let def' := unionGprs defs st.defined
        let extS := addExtU32 st.writtenSlots rSlots st.extSlots
        if !checkWSlotsClean extS wSlots then none
        else
          let wrS := unionU32 wSlots st.writtenSlots
          some { defined := def', extRead := ext, writtenSlots := wrS, extSlots := extS,
                 sawBump := sb, sawLimit := sl }

private def checkInstrsIdempotent (ins : Array IxCC.X86.Instr) :
    Nat → Nat → IdempState → Option IdempState
  | 0, _, st => some st
  | fuel + 1, i, st =>
    if h : i < ins.size then
      match ins[i] with
      | .op o args =>
        match checkIdempotentOpClean o args st with
        | none => none
        | some st' => checkInstrsIdempotent ins fuel (i + 1) st'
      | _ => none
    else some st

private def matchIdempotentBumpBlockClean? (failHeap : IxCC.X86.BlockId) (blkA : IxCC.X86.Block) :
    Option (Nat × IdempState) :=
  match checkInstrsIdempotent blkA.instructions blkA.instructions.size 0 {} with
  | none => none
  | some st =>
    if !st.sawBump || !st.sawLimit then none
    else match blkA.terminator with
      | .branch addOp addArgs cond tA fA _ =>
        match addOp.mn with
        | .add =>
          match checkIdempotentOpClean addOp addArgs st with
          | none => none
          | some st' =>
            if cond == .unsignedLt && tA == failHeap then some (fA.toNat, st')
            else if cond == .unsignedGe && fA == failHeap then some (tA.toNat, st')
            else none
        | _ => none
      | _ => none

private def findSlabRefillLoop (blocks : Array IxCC.X86.Block) (deg : Array Nat)
    (failHeap : IxCC.X86.BlockId) :
    Nat → Nat → List SlabRefillSite → List SlabRefillSite
  | 0, _, acc => acc.reverse
  | fuel + 1, aIdx, acc =>
    if h : aIdx < blocks.size then
      let acc' :=
        match matchIdempotentBumpBlockClean? failHeap blocks[aIdx] with
        | none => acc
        | some (bIdx, stA) =>
          if bIdx == aIdx || deg[bIdx]?.getD 0 != 1 then acc
          else match blocks[bIdx]? with
            | none => acc
            | some blkB =>
              match checkInstrsIdempotent blkB.instructions blkB.instructions.size 0 stA with
              | none => acc
              | some stB =>
                match blkB.terminator with
                | .branch cmpOp cmpArgs condB tB fB _ =>
                  match cmpOp.mn with
                  | .cmp =>
                    match checkIdempotentOpClean cmpOp cmpArgs stB with
                    | none => acc
                    | some _ =>
                      if condB == .unsignedGt && tB == failHeap then
                        { blockA := aIdx, blockB := bIdx, trueIsOom := true } :: acc
                      else if condB == .unsignedLe && fB == failHeap then
                        { blockA := aIdx, blockB := bIdx, trueIsOom := false } :: acc
                      else acc
                  | _ => acc
                | _ => acc
      findSlabRefillLoop blocks deg failHeap fuel (aIdx + 1) acc'
    else acc.reverse

private def findSlabRefillSitesClean (prog : IxCC.X86.Program) :
    Option (IxCC.X86.BlockId × List SlabRefillSite) :=
  match failHeapBlockClean? prog with
  | none => none
  | some failHeap =>
    let deg := blockInDegreesClean prog
    some (failHeap, findSlabRefillLoop prog.blocks deg failHeap prog.blocks.size 0 [])

/-! ## First-Order Direct-Continuation Multi-Slab Refill Discovery -/

private abbrev TagEnvClean := List (TrackLoc × BumpTag)

private def envGetClean : TagEnvClean → TrackLoc → Option BumpTag
  | [], _ => none
  | (l, t) :: rest, loc => if l == loc then some t else envGetClean rest loc

private def envFilterNe (loc : TrackLoc) : TagEnvClean → TagEnvClean
  | [] => []
  | p :: rest => if p.1 == loc then envFilterNe loc rest else p :: envFilterNe loc rest

private def envSetClean (env : TagEnvClean) (loc : TrackLoc) (t? : Option BumpTag) : TagEnvClean :=
  let rest := envFilterNe loc env
  match t? with
  | some t => (loc, t) :: rest
  | none => rest

private def argTrackLocClean? : IxCC.X86.Arg → Option TrackLoc
  | .reg r =>
    if r == .r15 || r == .rsp then none else some (.reg r)
  | .mem m =>
    if m.base == some .rsp && m.index.isNone && m.displacement.toNat + 24 < 0x7FFFFFFF then
      some (.slot m.displacement)
    else none
  | _ => none

private def isTrackableMemClean (m : IxCC.X86.MemAddr) : Bool :=
  m == bumpCell || m == limitCell ||
  (m.base == some .rsp && m.index.isNone && m.displacement.toNat + 24 < 0x7FFFFFFF)

private def isSafeRegClean (r : IxCC.X86.GPR) : Bool :=
  r != .r15 && r != .rsp

private def regsUntracked (env : TagEnvClean) : List IxCC.X86.GPR → Bool
  | [] => true
  | r :: rest =>
    if (envGetClean env (.reg r)).isSome then false else regsUntracked env rest

private def checkBumpImplicits (env : TagEnvClean) : List IxCC.X86.Implicit → Bool
  | [] => true
  | imp :: rest =>
    if roleReads imp.role && (envGetClean env (.reg imp.reg)).isSome then false
    else if roleWrites imp.role && !isSafeRegClean imp.reg then false
    else checkBumpImplicits env rest

private def clearBumpImplicits (env : TagEnvClean) : List IxCC.X86.Implicit → TagEnvClean
  | [] => env
  | imp :: rest =>
    let env' := if roleWrites imp.role then envSetClean env (.reg imp.reg) none else env
    clearBumpImplicits env' rest

private def stepOtherBumpSlots (env : TagEnvClean) :
    List IxCC.X86.Slot → List IxCC.X86.Arg → TagEnvClean → Option TagEnvClean
  | slot :: ss, arg :: as, env' =>
    let reads := roleReads slot.role
    let writes := roleWrites slot.role
    match arg with
    | .mem m =>
      if writes then
        match argTrackLocClean? (.mem m) with
        | some ml =>
          if reads && (envGetClean env ml).isSome then none
          else stepOtherBumpSlots env ss as (envSetClean env' ml none)
        | none => none
      else if slot.role != .address then
        if !regsUntracked env (memAddrRegsClean m) then none
        else
          match argTrackLocClean? (.mem m) with
          | some ml =>
            if (envGetClean env ml).isSome then none
            else stepOtherBumpSlots env ss as env'
          | none => stepOtherBumpSlots env ss as env'
      else
        if !regsUntracked env (memAddrRegsClean m) then none
        else stepOtherBumpSlots env ss as env'
    | .reg r =>
      if reads && (envGetClean env (.reg r)).isSome then none
      else if writes then
        if !isSafeRegClean r then none
        else stepOtherBumpSlots env ss as (envSetClean env' (.reg r) none)
      else stepOtherBumpSlots env ss as env'
    | .xmm _ => none
    | .imm _ => stepOtherBumpSlots env ss as env'
  | _, _, env' => some env'

private def stepBumpAddOperand (env : TagEnvClean) (dl : TrackLoc)
    (dv sv : Option BumpTag) : Option TagEnvClean :=
  if dv == some .bump && sv.isNone then some (envSetClean env dl (some .next))
  else if sv == some .bump && dv.isNone then some (envSetClean env dl (some .next))
  else if dv.isNone && sv.isNone then some (envSetClean env dl none)
  else none

private def stepBumpOpClean (o : IxCC.X86.Op) (args : List IxCC.X86.Arg)
    (env : TagEnvClean) : Option TagEnvClean :=
  let d := IxCC.X86.desc o
  if d.stack != .none || d.vecSem.isSome || !checkBumpImplicits env d.implicit then none
  else
    match o.mn, o.w, args with
    | .mov, .w64, [dst, src] =>
      match argTrackLocClean? dst with
      | none => none
      | some dl =>
        match src with
        | .mem m =>
          if m == bumpCell then some (envSetClean env dl (some .bump))
          else if m == limitCell then some (envSetClean env dl (some .limit))
          else if !isTrackableMemClean m then
            if regsUntracked env (memAddrRegsClean m) then some (envSetClean env dl none) else none
          else
            let sv := match argTrackLocClean? src with | some sl => envGetClean env sl | none => none
            some (envSetClean env dl sv)
        | .reg _ =>
          let sv := match argTrackLocClean? src with | some sl => envGetClean env sl | none => none
          some (envSetClean env dl sv)
        | .imm _ => some (envSetClean env dl none)
        | .xmm _ => none
    | .add, .w64, [dst, src] =>
      match argTrackLocClean? dst with
      | none => none
      | some dl =>
        let dv := envGetClean env dl
        match src with
        | .mem m =>
          if !isTrackableMemClean m then none
          else
            let sv := match argTrackLocClean? src with | some sl => envGetClean env sl | none => none
            stepBumpAddOperand env dl dv sv
        | .reg _ =>
          let sv := match argTrackLocClean? src with | some sl => envGetClean env sl | none => none
          stepBumpAddOperand env dl dv sv
        | .imm _ =>
          if dv == some .bump then some (envSetClean env dl (some .next))
          else if dv.isNone then some (envSetClean env dl none)
          else none
        | .xmm _ => none
    | _, _, _ =>
      match stepOtherBumpSlots env d.slots args env with
      | none => none
      | some env' => some (clearBumpImplicits env' d.implicit)

private def stepBumpInstrsClean (ins : Array IxCC.X86.Instr) :
    Nat → Nat → TagEnvClean → Option TagEnvClean
  | 0, _, env => some env
  | fuel + 1, i, env =>
    if h : i < ins.size then
      match ins[i] with
      | .op o args =>
        match stepBumpOpClean o args env with
        | none => none
        | some env' => stepBumpInstrsClean ins fuel (i + 1) env'
      | _ => none
    else some env

private def gprKeyClean : IxCC.X86.GPR → Nat
  | .rax => 0  | .rcx => 1  | .rdx => 2  | .rbx => 3
  | .rsp => 4  | .rbp => 5  | .rsi => 6  | .rdi => 7
  | .r8  => 8  | .r9  => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

private def trackLocKeyClean : TrackLoc → Nat
  | .reg r => gprKeyClean r
  | .slot d => 100 + d.toNat

private def insertTrackLoc (x : TrackLoc) : List TrackLoc → List TrackLoc
  | [] => [x]
  | y :: ys => if trackLocKeyClean x < trackLocKeyClean y then x :: y :: ys else y :: insertTrackLoc x ys

private def sortTrackLocsLoop : List TrackLoc → List TrackLoc → List TrackLoc
  | [], acc => acc
  | x :: rest, acc =>
    let acc' := if acc.contains x then acc else insertTrackLoc x acc
    sortTrackLocsLoop rest acc'

private def extractEnvLocsLoop (tag : BumpTag) : TagEnvClean → List TrackLoc → List TrackLoc
  | [], acc => sortTrackLocsLoop acc.reverse []
  | (l, t) :: rest, acc =>
    extractEnvLocsLoop tag rest (if t == tag then l :: acc else acc)

private def markCallTarget (arr : Array Bool) (t : IxCC.X86.BlockId) : Array Bool :=
  let idx := t.toNat
  if h : idx < arr.size then arr.set idx true h else arr

private def markExportsCall : List (String × IxCC.X86.BlockId) → Array Bool → Array Bool
  | [], arr => arr
  | (_, blk) :: rest, arr => markExportsCall rest (markCallTarget arr blk)

private def addPredClean (ps : Array (List Nat)) (src : Nat) (dst : IxCC.X86.BlockId) :
    Array (List Nat) :=
  let idx := dst.toNat
  if h : idx < ps.size then
    let cur := ps[idx]
    if cur.contains src then ps else ps.set idx (src :: cur) h
  else ps

private def scanCallInstrsPred (ins : Array IxCC.X86.Instr) : Nat → Nat → Array Bool → Array Bool
  | 0, _, hasCall => hasCall
  | fuel + 1, i, hasCall =>
    if h : i < ins.size then
      let hasCall' := match ins[i] with
        | .call t => markCallTarget hasCall t
        | _ => hasCall
      scanCallInstrsPred ins fuel (i + 1) hasCall'
    else hasCall

private def blockPredsLoop (blocks : Array IxCC.X86.Block) :
    Nat → Nat → Array (List Nat) → Array Bool → Array (List Nat) × Array Bool
  | 0, _, preds, hasCall => (preds, hasCall)
  | fuel + 1, i, preds, hasCall =>
    if h : i < blocks.size then
      let blk := blocks[i]
      let hasCall' := scanCallInstrsPred blk.instructions blk.instructions.size 0 hasCall
      let preds' := match blk.terminator with
        | .jump t | .tailCall t => addPredClean preds i t
        | .branch _ _ _ t f _ => addPredClean (addPredClean preds i t) i f
        | .ret | .externBlob _ => preds
      blockPredsLoop blocks fuel (i + 1) preds' hasCall'
    else (preds, hasCall)

private def blockPredsClean (prog : IxCC.X86.Program) (exports : List (String × IxCC.X86.BlockId)) :
    Array (List Nat) × Array Bool :=
  let n := prog.blocks.size
  let hc0 := markExportsCall exports (markCallTarget (Array.replicate n false) prog.entry)
  blockPredsLoop prog.blocks n 0 (Array.replicate n []) hc0

private def analyzeDirectBumpEdgeClean (prog : IxCC.X86.Program) (failHeap : IxCC.X86.BlockId)
    (aIdx bIdx : Nat) (cmpArgs : List IxCC.X86.Arg) (nextFirst : Bool) :
    Option (TrackLoc × List TrackLoc × List TrackLoc × List TrackLoc) :=
  if aIdx == bIdx then none
  else match prog.blocks[aIdx]?, prog.blocks[bIdx]? with
  | some blkA, some blkB =>
    match stepBumpInstrsClean blkA.instructions blkA.instructions.size 0 [] with
    | none => none
    | some env1 =>
      let env2? := match blkA.terminator with
        | .branch addOp addArgs condA tA fA _ =>
          match addOp.mn with
          | .add =>
            let okEdge :=
              (condA == IxCC.X86.Condition.unsignedLt && tA == failHeap && fA.toNat == bIdx) ||
              (condA == IxCC.X86.Condition.unsignedGe && fA == failHeap && tA.toNat == bIdx)
            if !okEdge then none else stepBumpOpClean addOp addArgs env1
          | _ => none
        | _ => none
      match env2? with
      | none => none
      | some env2 =>
        match stepBumpInstrsClean blkB.instructions blkB.instructions.size 0 env2, cmpArgs with
        | some env3, [a0, a1] =>
          let nextArg := if nextFirst then a0 else a1
          let limArg  := if nextFirst then a1 else a0
          match argTrackLocClean? nextArg, argTrackLocClean? limArg with
          | some nextLoc, some limLoc =>
            if envGetClean env3 nextLoc != some BumpTag.next then none
            else if envGetClean env3 limLoc != some BumpTag.limit then none
            else
              let bumpLocs  := extractEnvLocsLoop .bump env3 []
              let nextLocs  := extractEnvLocsLoop .next env3 []
              let limitLocs := extractEnvLocsLoop .limit env3 []
              if bumpLocs.isEmpty || nextLocs.isEmpty then none
              else some (nextLoc, bumpLocs, nextLocs, limitLocs)
          | _, _ => none
        | _, _ => none
  | _, _ => none

private def allDirectPredsAgreeClean (prog : IxCC.X86.Program) (failHeap : IxCC.X86.BlockId)
    (bIdx : Nat) (cmpArgs : List IxCC.X86.Arg) (nextFirst : Bool)
    (sig0 : TrackLoc × List TrackLoc × List TrackLoc × List TrackLoc) : List Nat → Bool
  | [] => true
  | p :: rest =>
    match analyzeDirectBumpEdgeClean prog failHeap p bIdx cmpArgs nextFirst with
    | some sig => sig == sig0 && allDirectPredsAgreeClean prog failHeap bIdx cmpArgs nextFirst sig0 rest
    | none => false

private def markCoveredSites : List SlabRefillSite → Array Bool → Array Bool
  | [], arr => arr
  | s :: rest, arr =>
    let arr' := if h : s.blockB < arr.size then arr.set s.blockB true h else arr
    markCoveredSites rest arr'

private def findDirectSitesLoop (prog : IxCC.X86.Program) (failHeap : IxCC.X86.BlockId)
    (covered hasCall : Array Bool) (preds : Array (List Nat)) (n : Nat) :
    Nat → Nat → List DirectSlabRefillSite → List DirectSlabRefillSite
  | 0, _, acc => acc.reverse
  | fuel + 1, bIdx, acc =>
    if h : bIdx < prog.blocks.size then
      let acc' :=
        if covered[bIdx]?.getD false || hasCall[bIdx]?.getD true then acc
        else match prog.blocks[bIdx].terminator with
          | .branch cmpOp cmpArgs condB tB fB _ =>
            match cmpOp.mn with
            | .cmp =>
              let branchOpt :=
                if condB == .unsignedGt && tB == failHeap then some (true, fB.toNat, true)
                else if condB == .unsignedLe && fB == failHeap then some (false, tB.toNat, true)
                else if condB == .unsignedLt && tB == failHeap then some (true, fB.toNat, false)
                else if condB == .unsignedGe && fB == failHeap then some (false, tB.toNat, false)
                else none
              match branchOpt with
              | none => acc
              | some (trueIsOom, succBlk, nextFirst) =>
                if succBlk >= n || succBlk == bIdx then acc
                else match preds[bIdx]?.getD [] with
                  | [] => acc
                  | p0 :: prest =>
                    match analyzeDirectBumpEdgeClean prog failHeap p0 bIdx cmpArgs nextFirst with
                    | none => acc
                    | some sig0 =>
                      if !allDirectPredsAgreeClean prog failHeap bIdx cmpArgs nextFirst sig0 prest then acc
                      else
                        let (nextSrc, bumpLocs, nextLocs, limitLocs) := sig0
                        { blockB := bIdx, succBlock := succBlk, trueIsOom,
                          nextSrc, bumpLocs, nextLocs, limitLocs } :: acc
            | _ => acc
          | _ => acc
      findDirectSitesLoop prog failHeap covered hasCall preds n fuel (bIdx + 1) acc'
    else acc.reverse

private def findDirectSlabRefillSitesClean (prog : IxCC.X86.Program)
    (failHeap : IxCC.X86.BlockId) (alreadyCovered : List SlabRefillSite)
    (exports : List (String × IxCC.X86.BlockId)) : List DirectSlabRefillSite :=
  let n := prog.blocks.size
  let covered := markCoveredSites alreadyCovered (Array.replicate n false)
  let (preds, hasCall) := blockPredsClean prog exports
  findDirectSitesLoop prog failHeap covered hasCall preds n n 0 []

/-! ## First-Order Chunk Assembly & Linear Encoding -/

private def encodeInstrsPrefix (ins : Array IxCC.X86.Instr) : Nat → Nat → Chunk → Chunk
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < ins.size then
      encodeInstrsPrefix ins fuel (i + 1) (acc.append (encodeInstr ins[i]))
    else acc

private def encodeRefillBranchBlockClean (blkB : IxCC.X86.Block) (trueIsOom : Bool) :
    Option (Chunk × Nat) :=
  match blkB.terminator with
  | .branch producer args cond tB fB reach =>
    let pfx := encodeInstrsPrefix blkB.instructions blkB.instructions.size 0 (Chunk.raw ByteArray.empty)
    let pBytes := encodeOp producer args
    if trueIsOom then
      let jccBytes := encodeOp (IxCC.X86.Op.jccRel32 cond) [.imm 0]
      let refillDispOff := pfx.bytes.size + pBytes.size + jccBytes.size - 4
      let base := pfx.append (Chunk.raw (wAppend pBytes jccBytes))
      match reach with
      | .fall => some (base, refillDispOff)
      | .rel32 => some (base.append (rel32 IxCC.X86.Op.jmpRel32 (.block fB)), refillDispOff)
    else
      let c0 := (pfx.append (Chunk.raw pBytes)).append (rel32 (IxCC.X86.Op.jccRel32 cond) (.block tB))
      let jmpBytes := encodeOp IxCC.X86.Op.jmpRel32 [.imm 0]
      let refillDispOff := c0.bytes.size + jmpBytes.size - 4
      some ({ bytes := wAppend c0.bytes jmpBytes, fixups := c0.fixups }, refillDispOff)
  | _ => none

private def markRetryRefills :
    List SlabRefillSite → Array (Option RefillPatchKind) → Array (Option RefillPatchKind)
  | [], arr => arr
  | s :: rest, arr =>
    let arr' :=
      if h : s.blockB < arr.size then
        if arr[s.blockB].isNone then arr.set s.blockB (some (.retry s)) h else arr
      else arr
    markRetryRefills rest arr'

private def markDirectRefills :
    List DirectSlabRefillSite → Array (Option RefillPatchKind) → Array (Option RefillPatchKind)
  | [], arr => arr
  | s :: rest, arr =>
    let arr' :=
      if h : s.blockB < arr.size then
        if arr[s.blockB].isNone then arr.set s.blockB (some (.direct s)) h else arr
      else arr
    markDirectRefills rest arr'

private def buildBlockChunksLoop (blocks : Array IxCC.X86.Block) (mask : Array Bool)
    (costs : Array Nat) (refillByBlock : Array (Option RefillPatchKind)) :
    Nat → Nat → Array Chunk → Array Nat → Array (Option (RefillPatchKind × Nat)) →
    Array Chunk × Array Nat × Array (Option (RefillPatchKind × Nat))
  | 0, _, chunks, hdrLens, patches => (chunks, hdrLens, patches)
  | fuel + 1, i, chunks, hdrLens, patches =>
    if h : i < blocks.size then
      let blk := blocks[i]
      let hdr := if mask[i]?.getD false then fastHeaderBytesFor (costs[i]?.getD 1) else ByteArray.empty
      let hLen := hdr.size
      let (chunk, patch) :=
        match refillByBlock[i]?.join with
        | some kind =>
          let trueIsOom := match kind with | .retry s => s.trueIsOom | .direct s => s.trueIsOom
          match encodeRefillBranchBlockClean blk trueIsOom with
          | some (bChunk, dispInOrig) =>
            let full := if hLen > 0 then (Chunk.raw hdr).append bChunk else bChunk
            (full, some (kind, hLen + dispInOrig))
          | none =>
            let orig := encodeBlock blk
            (if hLen > 0 then (Chunk.raw hdr).append orig else orig, none)
        | none =>
          let orig := encodeBlock blk
          (if hLen > 0 then (Chunk.raw hdr).append orig else orig, none)
      buildBlockChunksLoop blocks mask costs refillByBlock fuel (i + 1)
        (chunks.push chunk) (hdrLens.push hLen) (patches.push patch)
    else (chunks, hdrLens, patches)

private def buildBlockChunksClean (prog : IxCC.X86.Program) (mask : Array Bool)
    (costs : Array Nat) (refillSites : List SlabRefillSite)
    (directSites : List DirectSlabRefillSite) :
    Array Chunk × Array Nat × Array (Option (RefillPatchKind × Nat)) :=
  let n := prog.blocks.size
  let r1 := markRetryRefills refillSites (Array.replicate n none)
  let r2 := markDirectRefills directSites r1
  buildBlockChunksLoop prog.blocks mask costs r2 n 0
    (Array.mkEmpty n) (Array.mkEmpty n) (Array.mkEmpty n)

private def encodeWithOptionsClean (prog : IxCC.X86.Program) (mask : Array Bool)
    (costs : Array Nat) (failHeap? : Option IxCC.X86.BlockId)
    (refillSites : List SlabRefillSite) (directSites : List DirectSlabRefillSite) :
    Except IxCC.X86.Encode.Error (IxCC.X86.Encode.Output × FuelStats) :=
  let (chunks, hdrLens, refillPatches) :=
    buildBlockChunksClean prog mask costs refillSites directSites
  let offsets := IxCC.X86.Encode.layout chunks
  let baseBytes := totalChunkBytes chunks chunks.size 0 0
  let stubReserve := mask.size * 4 + (refillSites.length + directSites.length) * 96 + 256
  let text0 := concatChunksLoop chunks chunks.size 0 (wEmpty (baseBytes + stubReserve))
  let fixups := IxCC.X86.Encode.locatedFixups chunks offsets
  match applyFixupsLoop fixups offsets fixups.size 0 text0 #[] with
  | .error e => .error e
  | .ok (text1, rels1) =>
    match appendFuelStubsLoop mask costs offsets hdrLens prog.blocks.size 0 text1 rels1 0 0 0 0 with
    | .error e => .error e
    | .ok (text2, rels2, safepoints, minCost, maxCost, totalCost) =>
      match failHeap? with
      | none =>
        .ok ({ text := text2, blockOffsets := offsets, relocations := rels2 },
             { safepoints, minCost, maxCost, totalCost, slabSites := 0 })
      | some failHeap =>
        match offsets[failHeap.toNat]? with
        | none => .error (.missingBlock failHeap)
        | some failHeapOff =>
          match appendSlabStubsLoop refillPatches offsets hdrLens failHeapOff
              prog.blocks.size 0 text2 rels2 0 with
          | .error e => .error e
          | .ok (text3, rels3, slabSites) =>
            .ok ({ text := text3, blockOffsets := offsets, relocations := rels3 },
                 { safepoints, minCost, maxCost, totalCost, slabSites })

/-! ## First-Order O(B log B) Layout Order Validator (Exact Parity with `Order.check`) -/

private def insertNatList : List Nat → IxCC.X86.Layout.NatSet → IxCC.X86.Layout.NatSet
  | [], s => s
  | b :: rest, s => insertNatList rest (s.insert b)

private def addGroupCold (g : IxCC.X86.Layout.Group) :
    List Nat → IxCC.X86.Layout.NatSet → IxCC.X86.Layout.NatSet
  | [], s => s
  | b :: rest, s =>
    let s' := if g.contains b && g.entry != some b then s.insert b else s
    addGroupCold g rest s'

private def buildColdSet :
    List IxCC.X86.Layout.Group → IxCC.X86.Layout.NatSet → IxCC.X86.Layout.NatSet
  | [], s => s
  | g :: rest, s => buildColdSet rest (addGroupCold g g.cold s)

private def allInNatSet (s : IxCC.X86.Layout.NatSet) : List Nat → Bool
  | [] => true
  | b :: rest => if s.contains b then allInNatSet s rest else false

private def allLtNat (bound : Nat) : List Nat → Bool
  | [] => true
  | b :: rest => if b < bound then allLtNat bound rest else false

private def allInGroup (g : IxCC.X86.Layout.Group) : List Nat → Bool
  | [] => true
  | b :: rest => if g.contains b then allInGroup g rest else false

private def checkGroupsOrder (seen : IxCC.X86.Layout.NatSet) :
    List IxCC.X86.Layout.Group → List (List Nat) → Bool
  | g :: gs, bs :: bss =>
    let entryOk := match g.entry with
      | some e => !seen.contains e || bs.head? == some e
      | none => true
    if allInGroup g bs && entryOk then checkGroupsOrder seen gs bss else false
  | _, _ => true

private def callTargetsInSet (placed : IxCC.X86.Layout.NatSet) (ins : Array IxCC.X86.Instr) :
    Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    if h : i < ins.size then
      match ins[i] with
      | .call t =>
        if placed.contains t.toNat then callTargetsInSet placed ins fuel (i + 1) else false
      | _ => callTargetsInSet placed ins fuel (i + 1)
    else true

private def blockTargetsInSet (placed : IxCC.X86.Layout.NatSet) (blk : IxCC.X86.Block) : Bool :=
  if !callTargetsInSet placed blk.instructions blk.instructions.size 0 then false
  else match blk.terminator with
    | .jump t | .tailCall t => placed.contains t.toNat
    | .branch _ _ _ yes no _ => placed.contains yes.toNat && placed.contains no.toNat
    | .ret | .externBlob _ => true

private def placedClosedLoop (blocks : Array IxCC.X86.Block) (placed : IxCC.X86.Layout.NatSet) :
    Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    if h : i < blocks.size then
      if !placed.contains i || blockTargetsInSet placed blocks[i] then
        placedClosedLoop blocks placed fuel (i + 1)
      else false
    else true

private def orderCheckClean (p : IxCC.X86.Program) (s : IxCC.X86.Layout.Shape)
    (o : IxCC.X86.Layout.Order) : Bool :=
  let seen := IxCC.X86.Layout.reachable p s.roots
  let flat := o.flatten
  let placed := insertNatList flat {}
  let tailOk :=
    match o.drop s.groups.length with
    | [] => o.length == s.groups.length
    | [coldTail] => allInNatSet (buildColdSet s.groups {}) coldTail
    | _ => false
  tailOk &&
  placed.size == flat.length &&
  allLtNat p.blocks.size flat &&
  checkGroupsOrder seen s.groups o &&
  allInNatSet placed seen.toList &&
  placed.contains p.entry.toNat &&
  placedClosedLoop p.blocks placed p.blocks.size 0

/-! ## First-Order Validated ELF64 Emission -/

private def pushZeros (w : ByteArray) : Nat → ByteArray
  | 0 => w
  | n + 1 => pushZeros (w.push 0) n

private def padToClean (w : ByteArray) (target : Nat) : ByteArray :=
  pushZeros w (target - w.size)

private def relocBytesLoop (rels : Array Relocation) (textSize first : Nat)
    (symbols : List String) : Nat → Nat → ByteArray → Except String ByteArray
  | 0, _, out => .ok out
  | fuel + 1, i, out =>
    if h : i < rels.size then
      let r := rels[i]
      if textSize < r.offset + 4 then .error "ELF: invalid relocation offset"
      else if r.addend != -4 then .error "ELF: invalid relocation addend"
      else match listIndex? r.symbol symbols with
        | none => .error s!"ELF: missing symbol {r.symbol}"
        | some idx =>
          relocBytesLoop rels textSize first symbols fuel (i + 1)
            (wAppend out (relocationEntry r.offset (first + idx) r.addend))
    else .ok out

private def exportOffsetsLoop (encoded : IxCC.X86.Encode.Output) (symbols names : List String) :
    List (String × IxCC.X86.BlockId) → List (String × Nat) → Except String (List (String × Nat))
  | [], acc => .ok acc.reverse
  | (name, blk) :: rest, acc =>
    if !validName name then .error "ELF: invalid export name"
    else if symbols.contains name || names.count name != 1 then .error s!"ELF: duplicate symbol {name}"
    else match encoded.blockOffsets[blk.toNat]? with
      | none => .error "ELF: missing export block"
      | some off =>
        if encoded.text.size ≤ off then .error "ELF: invalid export offset"
        else exportOffsetsLoop encoded symbols names rest ((name, off) :: acc)

private def writeExportSymsLoop (textSize : Nat) (strings : IxCC.X86.ELF.StringTable) :
    List (String × Nat) → ByteArray → Except String ByteArray
  | [], out => .ok out
  | (name, off) :: rest, out =>
    match strings.offset? name with
    | none => .error s!"ELF: missing string {name}"
    | some nameOff =>
      writeExportSymsLoop textSize strings rest
        (wAppend out (functionSymbol nameOff (UInt64.ofNat off) (UInt64.ofNat (textSize - off))))

private def writeUndefSymsLoop (strings : IxCC.X86.ELF.StringTable) :
    List String → ByteArray → Except String ByteArray
  | [], out => .ok out
  | name :: rest, out =>
    match strings.offset? name with
    | none => .error s!"ELF: missing string {name}"
    | some nameOff =>
      writeUndefSymsLoop strings rest (wAppend out (undefinedFunctionSymbol nameOff))

private def bytesMatchRangeLoop (out expected : ByteArray) (off : Nat) :
    Nat → Nat → Except String Unit
  | 0, _ => .ok ()
  | fuel + 1, i =>
    if h1 : i < expected.size then
      if h2 : off + i < out.size then
        if out[off + i] != expected[i] then .error "ELF check: .text mismatch"
        else bytesMatchRangeLoop out expected off fuel (i + 1)
      else .error "ELF check: .text out of bounds"
    else .ok ()

private def checkElfClean (out expectedText : ByteArray) (textOff shOff relCount symCount : Nat) :
    Except String Unit :=
  if out.size < 64 + 8 * 64 then .error "ELF check: truncated object"
  else if out.get! 0 != 0x7f || out.get! 1 != 0x45 || out.get! 2 != 0x4c || out.get! 3 != 0x46 then
    .error "ELF check: bad magic"
  else if readU16LE out 16 != some 1 then .error "ELF check: not ET_REL"
  else if readU16LE out 18 != some 62 then .error "ELF check: not EM_X86_64"
  else if readU64LE out 40 != some (UInt64.ofNat shOff) then .error "ELF check: bad shoff"
  else if readU16LE out 60 != some 8 then .error "ELF check: bad shnum"
  else if readU16LE out 62 != some 7 then .error "ELF check: bad shstrndx"
  else if shOff + 8 * 64 != out.size then .error "ELF check: trailing bytes after shdrs"
  else if readU64LE out (shOff + 64 + 24) != some (UInt64.ofNat textOff) then
    .error "ELF check: bad .text sh_offset"
  else if readU64LE out (shOff + 64 + 32) != some (UInt64.ofNat expectedText.size) then
    .error "ELF check: bad .text sh_size"
  else if readU64LE out (shOff + 2 * 64 + 32) != some (UInt64.ofNat (relCount * 24)) then
    .error "ELF check: bad .rela.text sh_size"
  else if readU64LE out (shOff + 4 * 64 + 32) != some (UInt64.ofNat (symCount * 24)) then
    .error "ELF check: bad .symtab sh_size"
  else bytesMatchRangeLoop out expectedText textOff expectedText.size 0

private def reqSecName (table : IxCC.X86.ELF.StringTable) (s : String) : Except String Nat :=
  match requireOffset table s with
  | .ok o => .ok o
  | .error _ => .error s!"ELF: missing section string {s}"

private def allValidNames : List String → Bool
  | [] => true
  | s :: rest => if validName s then allValidNames rest else false

private def exportFirstNames : List (String × IxCC.X86.BlockId) → List String
  | [] => []
  | (n, _) :: rest => n :: exportFirstNames rest

private def buildElfHeaders (sectionStrings : IxCC.X86.ELF.StringTable)
    (textOffset textSize relocationOffset relocsSize noteOffset noteSize
     symbolOffset symSize stringOffset strSize sectionStringOffset shstrSize : Nat) :
    Except String ByteArray :=
  match reqSecName sectionStrings ".text",
        reqSecName sectionStrings ".rela.text",
        reqSecName sectionStrings ".note.ixcc",
        reqSecName sectionStrings ".symtab",
        reqSecName sectionStrings ".strtab",
        reqSecName sectionStrings ".note.GNU-stack",
        reqSecName sectionStrings ".shstrtab" with
  | .ok textName, .ok relocationName, .ok noteSectionName, .ok symbolName,
    .ok stringName, .ok stackNoteName, .ok sectionStringName =>
    let h0 := wAppend (wEmpty 512) nullSectionHeader
    let h1 := wAppend h0 (SectionHeader.bytes
      { name := textName, sectionType := 1, flags := 0x6,
        offset := textOffset, size := textSize, alignment := 16 })
    let h2 := wAppend h1 (SectionHeader.bytes
      { name := relocationName, sectionType := 4,
        offset := relocationOffset, size := relocsSize,
        link := 4, info := 1, alignment := 8, entrySize := 24 })
    let h3 := wAppend h2 (SectionHeader.bytes
      { name := noteSectionName, sectionType := 7,
        offset := noteOffset, size := noteSize, alignment := 4 })
    let h4 := wAppend h3 (SectionHeader.bytes
      { name := symbolName, sectionType := 2,
        offset := symbolOffset, size := symSize,
        link := 5, info := 2, alignment := 8, entrySize := 24 })
    let h5 := wAppend h4 (SectionHeader.bytes
      { name := stringName, sectionType := 3,
        offset := stringOffset, size := strSize, alignment := 1 })
    let h6 := wAppend h5 (SectionHeader.bytes
      { name := stackNoteName, sectionType := 1,
        offset := sectionStringOffset, size := 0, alignment := 1 })
    let h7 := wAppend h6 (SectionHeader.bytes
      { name := sectionStringName, sectionType := 3,
        offset := sectionStringOffset, size := shstrSize, alignment := 1 })
    .ok h7
  | .error e, _, _, _, _, _, _ | _, .error e, _, _, _, _, _ | _, _, .error e, _, _, _, _
  | _, _, _, .error e, _, _, _ | _, _, _, _, .error e, _, _ | _, _, _, _, _, .error e, _
  | _, _, _, _, _, _, .error e => .error e

private def assembleElfSections (encoded : IxCC.X86.Encode.Output)
    (relocs note symbolTable : ByteArray) (strings sectionStrings : IxCC.X86.ELF.StringTable)
    (symCount : Nat) : Except String ByteArray :=
  let textOffset := alignUp 64 16
  let relocationOffset := alignUp (textOffset + encoded.text.size) 8
  let noteOffset := alignUp (relocationOffset + relocs.size) 4
  let symbolOffset := alignUp (noteOffset + note.size) 8
  let stringOffset := symbolOffset + symbolTable.size
  let sectionStringOffset := stringOffset + strings.bytes.size
  let sectionHeadersOffset := alignUp (sectionStringOffset + sectionStrings.bytes.size) 8
  match buildElfHeaders sectionStrings textOffset encoded.text.size
      relocationOffset relocs.size noteOffset note.size
      symbolOffset symbolTable.size stringOffset strings.bytes.size
      sectionStringOffset sectionStrings.bytes.size with
  | .error e => .error e
  | .ok headers =>
    let totalSize := sectionHeadersOffset + headers.size
    let o0 := wAppend (wEmpty totalSize) (elfHeader sectionHeadersOffset 8 7)
    let o1 := wAppend (padToClean o0 textOffset) encoded.text
    let o2 := wAppend (padToClean o1 relocationOffset) relocs
    let o3 := wAppend (padToClean o2 noteOffset) note
    let o4 := wAppend (padToClean o3 symbolOffset) symbolTable
    let o5 := wAppend (padToClean o4 stringOffset) strings.bytes
    let o6 := wAppend (padToClean o5 sectionStringOffset) sectionStrings.bytes
    let out := wAppend (padToClean o6 sectionHeadersOffset) headers
    match checkElfClean out encoded.text textOffset sectionHeadersOffset
        encoded.relocations.size symCount with
    | .error e => .error e
    | .ok () => .ok out

private def writeElfCheckedClean (input : IxCC.X86.ELF.Input) : Except String ByteArray :=
  if !validName input.exportName then .error "ELF: invalid export name"
  else match input.encoded.blockOffsets[input.entryBlock.toNat]? with
    | none => .error "ELF: missing entry block"
    | some entryOffset =>
      if input.encoded.text.size ≤ entryOffset then .error "ELF: invalid entry offset"
      else
        let symbols := runtimeSymbols input.encoded
        if !allValidNames symbols then .error "ELF: invalid runtime symbol name"
        else if symbols.contains input.exportName then .error "ELF: duplicate export symbol"
        else
          let names := input.exportName :: exportFirstNames input.exports
          match exportOffsetsLoop input.encoded symbols names input.exports [] with
          | .error e => .error e
          | .ok exports =>
            let strings := buildStringTable (names ++ symbols)
            match strings.offset? input.exportName with
            | none => .error "ELF: missing export string"
            | some exportOff =>
              let sym0 := wAppend
                (wAppend (wAppend (wEmpty 512) nullSymbol) textSectionSymbol)
                (functionSymbol exportOff (UInt64.ofNat entryOffset)
                  (UInt64.ofNat (input.encoded.text.size - entryOffset)))
              match writeExportSymsLoop input.encoded.text.size strings exports sym0 with
              | .error e => .error e
              | .ok sym1 =>
                match writeUndefSymsLoop strings symbols sym1 with
                | .error e => .error e
                | .ok symbolTable =>
                  match relocBytesLoop input.encoded.relocations input.encoded.text.size
                      (3 + exports.length) symbols input.encoded.relocations.size 0
                      (wEmpty (input.encoded.relocations.size * 24)) with
                  | .error e => .error e
                  | .ok relocs =>
                    let note := provenanceNote input.provenance
                    let sectionStrings := buildStringTable sectionNames
                    let symCount := 3 + exports.length + symbols.length
                    assembleElfSections input.encoded relocs note symbolTable
                      strings sectionStrings symCount

/-! ## First-Order Certified Bottom-Up Block Sharing (Zero `instBEqMnemonic`) -/

private def condCodeClean : IxCC.X86.Condition → Nat
  | .eq => 0 | .ne => 1 | .unsignedLt => 2 | .unsignedLe => 3
  | .unsignedGt => 4 | .unsignedGe => 5 | .signedLt => 6 | .signedLe => 7
  | .signedGt => 8 | .signedGe => 9

private def mnCodeClean : IxCC.X86.Mnemonic → Nat
  | .add => 0 | .adc => 1 | .or => 2 | .and => 3 | .sub => 4 | .sbb => 5
  | .xor => 6 | .cmp => 7 | .test => 8 | .not => 9 | .neg => 10 | .dec => 11
  | .shl => 12 | .shr => 13 | .sar => 14 | .rol => 15 | .ror => 16
  | .bswap => 17 | .bsr => 18 | .lzcnt => 19 | .tzcnt => 20
  | .mov => 21 | .movzx => 22 | .movsx => 23 | .movsxd => 24 | .lea => 25
  | .imul => 26 | .mul => 27 | .div => 28 | .idiv => 29 | .cdq => 30 | .cqo => 31
  | .push => 32 | .pop => 33 | .call => 34 | .jmp => 35 | .ret => 36
  | .movdqu => 37 | .movdqa => 38 | .pxor => 39 | .por => 40 | .pand => 41
  | .paddb => 42 | .paddd => 43 | .paddq => 44 | .psubb => 45 | .psubd => 46
  | .pslld => 47 | .psrld => 48 | .punpckldq => 49 | .punpckhdq => 50
  | .pshufd => 51 | .pcmpeqb => 52 | .pcmpeqd => 53 | .pmovmskb => 54
  | .movd => 55 | .movq => 56 | .pshufb => 57 | .popcnt => 58
  | .aesenc => 59 | .aesenclast => 60 | .aesdec => 61 | .aesdeclast => 62
  | .aesimc => 63 | .aeskeygenassist => 64 | .pclmulqdq => 65
  | .rorx => 66 | .shlx => 67 | .shrx => 68 | .sarx => 69 | .mulx => 70
  | .adcx => 71 | .adox => 72
  | .setcc c => 100 + condCodeClean c
  | .cmovcc c => 120 + condCodeClean c
  | .jcc c => 140 + condCodeClean c

private def widthCodeClean : IxCC.X86.Width → Nat
  | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 => 3

private def opEnCodeClean : IxCC.X86.OpEn → Nat
  | .MR => 0 | .RM => 1 | .MI => 2 | .MI8 => 3 | .M => 4 | .MC => 5
  | .OI => 6 | .O => 7 | .RMI => 8 | .RMI8 => 9 | .RMV => 10 | .VRM => 11
  | .D32 => 12 | .ZO => 13

private def scaleCodeClean : IxCC.X86.Scale → Nat
  | .one => 0 | .two => 1 | .four => 2 | .eight => 3

private def xmmCodeClean : IxCC.X86.XMM → Nat
  | .xmm0 => 0 | .xmm1 => 1 | .xmm2 => 2 | .xmm3 => 3
  | .xmm4 => 4 | .xmm5 => 5 | .xmm6 => 6 | .xmm7 => 7
  | .xmm8 => 8 | .xmm9 => 9 | .xmm10 => 10 | .xmm11 => 11
  | .xmm12 => 12 | .xmm13 => 13 | .xmm14 => 14 | .xmm15 => 15

private def intrCodeClean : IxCC.X86.Intrinsic → Nat
  | .allocate => 0 | .reserve => 1 | .reuse => 2 | .releaseReservation => 3
  | .retainShared => 4 | .releaseShared => 5 | .memcpy => 6 | .unsignedDiv => 7

private def opEqClean (a b : IxCC.X86.Op) : Bool :=
  mnCodeClean a.mn == mnCodeClean b.mn &&
  widthCodeClean a.w == widthCodeClean b.w &&
  opEnCodeClean a.form == opEnCodeClean b.form &&
  widthCodeClean a.src == widthCodeClean b.src

private def optGprEqClean : Option IxCC.X86.GPR → Option IxCC.X86.GPR → Bool
  | none, none => true
  | some x, some y => gprKeyClean x == gprKeyClean y
  | _, _ => false

private def optIndexEqClean : Option IxCC.X86.IndexReg → Option IxCC.X86.IndexReg → Bool
  | none, none => true
  | some x, some y => gprKeyClean x.gpr == gprKeyClean y.gpr
  | _, _ => false

private def memAddrEqClean (a b : IxCC.X86.MemAddr) : Bool :=
  optGprEqClean a.base b.base &&
  optIndexEqClean a.index b.index &&
  scaleCodeClean a.scale == scaleCodeClean b.scale &&
  a.displacement == b.displacement

private def argEqClean : IxCC.X86.Arg → IxCC.X86.Arg → Bool
  | .reg a, .reg b => gprKeyClean a == gprKeyClean b
  | .xmm a, .xmm b => xmmCodeClean a == xmmCodeClean b
  | .mem a, .mem b => memAddrEqClean a b
  | .imm a, .imm b => a == b
  | _, _ => false

private def argsEqClean : List IxCC.X86.Arg → List IxCC.X86.Arg → Bool
  | [], [] => true
  | a :: as, b :: bs => if argEqClean a b then argsEqClean as bs else false
  | _, _ => false

private def chainPartsEqClean :
    List (IxCC.X86.Op × List IxCC.X86.Arg) → List (IxCC.X86.Op × List IxCC.X86.Arg) → Bool
  | [], [] => true
  | (o1, a1) :: r1, (o2, a2) :: r2 =>
    if opEqClean o1 o2 && argsEqClean a1 a2 then chainPartsEqClean r1 r2 else false
  | _, _ => false

private def instrEqClean : IxCC.X86.Instr → IxCC.X86.Instr → Bool
  | .op o1 a1, .op o2 a2 => opEqClean o1 o2 && argsEqClean a1 a2
  | .fused p1 pa1 c1 ca1, .fused p2 pa2 c2 ca2 =>
    opEqClean p1 p2 && argsEqClean pa1 pa2 && opEqClean c1 c2 && argsEqClean ca1 ca2
  | .chain f1 r1, .chain f2 r2 =>
    opEqClean f1.1 f2.1 && argsEqClean f1.2 f2.2 && chainPartsEqClean r1 r2
  | .call t1, .call t2 => t1 == t2
  | .callRuntime i1, .callRuntime i2 => intrCodeClean i1 == intrCodeClean i2
  | .unwind m1, .unwind m2 => memAddrEqClean m1 m2
  | _, _ => false

private def instrsArrEqLoop (a b : Array IxCC.X86.Instr) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    if h1 : i < a.size then
      if h2 : i < b.size then
        if instrEqClean a[i] b[i] then instrsArrEqLoop a b fuel (i + 1) else false
      else false
    else true

private def reachEqClean : IxCC.X86.Reach → IxCC.X86.Reach → Bool
  | .fall, .fall => true
  | .rel32, .rel32 => true
  | _, _ => false

private def termEqClean : IxCC.X86.Terminator → IxCC.X86.Terminator → Bool
  | .jump t1, .jump t2 => t1 == t2
  | .tailCall t1, .tailCall t2 => t1 == t2
  | .ret, .ret => true
  | .externBlob b1, .externBlob b2 => b1.codeHash64 == b2.codeHash64 && b1.codeHead == b2.codeHead && b1.codeTail == b2.codeTail
  | .branch p1 a1 c1 y1 n1 r1, .branch p2 a2 c2 y2 n2 r2 =>
    opEqClean p1 p2 && argsEqClean a1 a2 && condCodeClean c1 == condCodeClean c2 &&
    y1 == y2 && n1 == n2 && reachEqClean r1 r2
  | _, _ => false

private def blockEqClean (a b : IxCC.X86.Block) : Bool :=
  a.instructions.size == b.instructions.size &&
  instrsArrEqLoop a.instructions b.instructions a.instructions.size 0 &&
  termEqClean a.terminator b.terminator

private def remapBlockIdClean (map : Array Nat) (t : IxCC.X86.BlockId) : IxCC.X86.BlockId :=
  UInt32.ofNat (map[t.toNat]?.getD t.toNat)

private def remapInstrClean (map : Array Nat) : IxCC.X86.Instr → IxCC.X86.Instr
  | .call t => .call (remapBlockIdClean map t)
  | i => i

private def clearReachTermClean : IxCC.X86.Terminator → IxCC.X86.Terminator
  | .branch p a c y n _ => .branch p a c y n .rel32
  | t => t

private def remapTermClean (map : Array Nat) : IxCC.X86.Terminator → IxCC.X86.Terminator
  | .jump t => .jump (remapBlockIdClean map t)
  | .tailCall t => .tailCall (remapBlockIdClean map t)
  | .ret => .ret
  | .externBlob b => .externBlob b
  | .branch p a c y n _ =>
    .branch p a c (remapBlockIdClean map y) (remapBlockIdClean map n) .rel32

private def clearReachBlockClean (b : IxCC.X86.Block) : IxCC.X86.Block :=
  { b with terminator := clearReachTermClean b.terminator }

private def remapInstrsLoop (map : Array Nat) (ins : Array IxCC.X86.Instr) :
    Nat → Nat → Array IxCC.X86.Instr → Array IxCC.X86.Instr
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < ins.size then
      remapInstrsLoop map ins fuel (i + 1) (acc.push (remapInstrClean map ins[i]))
    else acc

private def remapBlockClean (map : Array Nat) (b : IxCC.X86.Block) : IxCC.X86.Block :=
  { instructions := remapInstrsLoop map b.instructions b.instructions.size 0 (Array.mkEmpty b.instructions.size)
    terminator := remapTermClean map b.terminator }

private def markFallthroughLoop (blks : Array IxCC.X86.Block) :
    Nat → Nat → Array IxCC.X86.Block → Array IxCC.X86.Block
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < blks.size then
      let b := blks[i]
      let b' := match b.terminator with
        | .branch p a c y n _ =>
          let reach : IxCC.X86.Reach := if n.toNat == i + 1 then .fall else .rel32
          { b with terminator := .branch p a c y n reach }
        | _ => b
      markFallthroughLoop blks fuel (i + 1) (acc.push b')
    else acc

private def markFallthroughClean (p : IxCC.X86.Program) : IxCC.X86.Program :=
  { p with blocks := markFallthroughLoop p.blocks p.blocks.size 0 (Array.mkEmpty p.blocks.size) }

private def idMapLoop : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | fuel + 1, i, acc => idMapLoop fuel (i + 1) (acc.push i)

private def idMapClean (n : Nat) : Array Nat :=
  idMapLoop n 0 (Array.mkEmpty n)

private def composeMapLoop (m1 m2 : Array Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < m1.size then
      let idx := m1[i]
      composeMapLoop m1 m2 fuel (i + 1) (acc.push (m2[idx]?.getD idx))
    else acc

private def composeMapClean (m1 m2 : Array Nat) : Array Nat :=
  composeMapLoop m1 m2 m1.size 0 (Array.mkEmpty m1.size)

private def findBucketClean : List (IxCC.X86.Block × Nat) → IxCC.X86.Block → Option Nat
  | [], _ => none
  | (b, idx) :: rest, key =>
    if blockEqClean b key then some idx else findBucketClean rest key

private def bucketOfClean (b : IxCC.X86.Block) : Nat :=
  let t := match b.terminator with
    | .jump t => 1 + 4 * t.toNat
    | .tailCall t => 2 + 4 * t.toNat
    | .ret => 3
    | .externBlob blob => 5 + 4 * blob.size
    | .branch _ _ _ yes no _ => 4 * (yes.toNat + 4099 * no.toNat)
  (b.instructions.size + 97 * t) % 4096

private def shareStepArrLoop (blks : Array IxCC.X86.Block) :
    Nat → Nat → IxCC.Src.NatMap (List (IxCC.X86.Block × Nat)) →
    Array IxCC.X86.Block → Array Nat →
    Array IxCC.X86.Block × Array Nat
  | 0, _, _, unique, stepMap => (unique, stepMap)
  | fuel + 1, i, seen, unique, stepMap =>
    if h : i < blks.size then
      let key := clearReachBlockClean blks[i]
      let hv := bucketOfClean key
      let bucket := (seen.get? hv).getD []
      match findBucketClean bucket key with
      | some canonical =>
        shareStepArrLoop blks fuel (i + 1) seen unique (stepMap.push canonical)
      | none =>
        let idx := unique.size
        let seen' := IxCC.Src.NatMap.setF 13 seen hv (some ((key, idx) :: bucket))
        shareStepArrLoop blks fuel (i + 1) seen' (unique.push key) (stepMap.push idx)
    else (unique, stepMap)

private def remapBlocksArrLoop (map : Array Nat) (blks : Array IxCC.X86.Block) :
    Nat → Nat → Array IxCC.X86.Block → Array IxCC.X86.Block
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < blks.size then
      remapBlocksArrLoop map blks fuel (i + 1) (acc.push (remapBlockClean map blks[i]))
    else acc

private def shareStepClean (p : IxCC.X86.Program) : IxCC.X86.Program × Array Nat :=
  let (unique, stepMap) :=
    shareStepArrLoop p.blocks p.blocks.size 0 .leaf (Array.mkEmpty p.blocks.size) (Array.mkEmpty p.blocks.size)
  let remapped := remapBlocksArrLoop stepMap unique unique.size 0 (Array.mkEmpty unique.size)
  ({ blocks := remapped, entry := remapBlockIdClean stepMap p.entry }, stepMap)

private def shareLoopClean : Nat → IxCC.X86.Program → Array Nat → IxCC.X86.Program × Array Nat
  | 0, cur, acc => (markFallthroughClean cur, acc)
  | fuel + 1, cur, acc =>
    let (next, stepMap) := shareStepClean cur
    if next.blocks.size == cur.blocks.size then
      (markFallthroughClean cur, acc)
    else
      shareLoopClean fuel next (composeMapClean acc stepMap)

private def instrsMatchRemappedLoop (map : Array Nat) (src dst : Array IxCC.X86.Instr) :
    Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    if h1 : i < src.size then
      if h2 : i < dst.size then
        if instrEqClean dst[i] (remapInstrClean map src[i]) then
          instrsMatchRemappedLoop map src dst fuel (i + 1)
        else false
      else false
    else true

private def blockMatchesClean (map : Array Nat) (src dst : IxCC.X86.Block) : Bool :=
  dst.instructions.size == src.instructions.size &&
  instrsMatchRemappedLoop map src.instructions dst.instructions src.instructions.size 0 &&
  termEqClean (clearReachTermClean dst.terminator) (remapTermClean map src.terminator)

private def checkSharingLoop (p q : IxCC.X86.Program) (map : Array Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    match p.blocks[i]?, map[i]? with
    | some src, some j =>
      match q.blocks[j]? with
      | some dst =>
        if blockMatchesClean map src dst then
          checkSharingLoop p q map fuel (i + 1)
        else false
      | none => false
    | none, _ => true
    | some _, none => false

private def checkSharingClean (p q : IxCC.X86.Program) (map : Array Nat) : Bool :=
  map.size == p.blocks.size &&
  decide (q.blocks.size < UInt32.size) &&
  decide (p.entry.toNat < map.size) &&
  q.entry == remapBlockIdClean map p.entry &&
  checkSharingLoop p q map p.blocks.size 0

private def remapExportsShare (map : Array Nat) :
    List (String × IxCC.X86.BlockId) → List (String × IxCC.X86.BlockId) →
    List (String × IxCC.X86.BlockId)
  | [], acc => acc.reverse
  | (sym, blk) :: rest, acc =>
    remapExportsShare map rest ((sym, remapBlockIdClean map blk) :: acc)

/-- Certified bottom-up block sharing & tail-merging matching `IxCC.Backend.shareChecked`
bit-for-bit without `instBEqMnemonic` closures. -/
def shareCheckedClean (program : IxCC.X86.Program) (exports : List (String × IxCC.X86.BlockId)) :
    IxCC.X86.Program × List (String × IxCC.X86.BlockId) :=
  let (shared, map) := shareLoopClean 8 program (idMapClean program.blocks.size)
  if checkSharingClean program shared map &&
     shared.blocks.size < program.blocks.size &&
     programWellFormedClean shared then
    (shared, remapExportsShare map exports [])
  else
    (program, exports)

/-! ## First-Order Compact Encoding (`rel8` + `jmpFall` + 16B Loop Alignment + Multi-Byte NOPs) -/

private structure BlockEncClean where
  jccShort  : Bool := false
  jmpShort  : Bool := false
  jmpFall   : Bool := false
  padBefore : Nat := 0

private def blockEncEqClean (a b : BlockEncClean) : Bool :=
  a.jccShort == b.jccShort && a.jmpShort == b.jmpShort &&
  a.jmpFall == b.jmpFall && a.padBefore == b.padBefore

private def blockEncArrEqLoop (a b : Array BlockEncClean) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    if h1 : i < a.size then
      if h2 : i < b.size then
        if blockEncEqClean a[i] b[i] then blockEncArrEqLoop a b fuel (i + 1) else false
      else false
    else true

private def blockEncArrEqClean (a b : Array BlockEncClean) : Bool :=
  a.size == b.size && blockEncArrEqLoop a b a.size 0

private def padForAlignClean (cursor align : Nat) : Nat :=
  if align ≤ 1 then 0
  else
    let rem := (align - cursor % align) % align
    if rem == 1 then align + 1 else rem

private def appendNopOneClean (w : ByteArray) (len : Nat) : ByteArray :=
  match len with
  | 2 => wAppend w (encodeOp IxCC.X86.Op.nop2 [])
  | 3 => wAppend w (encodeOp IxCC.X86.Op.nopM32 [.mem { base := some .rax }])
  | 4 => wAppend w (encodeOp IxCC.X86.Op.nopM16 [.mem { base := some .rax }])
  | 5 => wAppend w (encodeOp IxCC.X86.Op.nopM16 [.mem { base := some .rax, index := some .rax, scale := .one }])
  | 6 => wAppend w (encodeOp IxCC.X86.Op.nopM16 [.mem { base := some .rbp, index := some .rax, scale := .one }])
  | 7 => wAppend w (encodeOp IxCC.X86.Op.nopM32 [.mem { base := some .rax, displacement := 128 }])
  | 8 => wAppend w (encodeOp IxCC.X86.Op.nopM32 [.mem { base := some .rax, index := some .rax, scale := .one, displacement := 128 }])
  | _ => wAppend w (encodeOp IxCC.X86.Op.nopM16 [.mem { base := some .rax, index := some .rax, scale := .one, displacement := 128 }])

private def appendNopPadLoop : Nat → Nat → ByteArray → ByteArray
  | 0, _, w => w
  | fuel + 1, k, w =>
    if k < 2 then w
    else if k ≤ 9 then appendNopOneClean w k
    else if k == 10 then appendNopOneClean (appendNopOneClean w 7) 3
    else appendNopPadLoop fuel (k - 9) (appendNopOneClean w 9)

private def appendNopPadClean (w : ByteArray) (k : Nat) : ByteArray :=
  appendNopPadLoop (k + 1) k w

private structure BlockMetaClean where
  bodySize : Nat
  term     : IxCC.X86.Terminator
  prodSize : Nat
  canFall  : Bool

private def instrsByteSizeLoop (ins : Array IxCC.X86.Instr) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < ins.size then
      instrsByteSizeLoop ins fuel (i + 1) (acc + (encodeInstr ins[i]).bytes.size)
    else acc

private def termProdSizeClean : IxCC.X86.Terminator → Nat
  | .branch producer args _ _ _ _ => (encodeOp producer args).size
  | _ => 0

private def termSizeFastClean (enc : BlockEncClean) (prodSize : Nat) : IxCC.X86.Terminator → Nat
  | .jump _ => if enc.jmpFall then 0 else if enc.jmpShort then 2 else 5
  | .tailCall _ => if enc.jmpShort then 2 else 5
  | .branch _ _ _ _ _ .rel32 =>
    prodSize + (if enc.jccShort then 2 else 6) + (if enc.jmpShort then 2 else 5)
  | .branch _ _ _ _ _ .fall =>
    prodSize + (if enc.jccShort then 2 else 6)
  | .ret => 1
  | .externBlob blob => blob.size

private def precomputeMetaLoop (blks : Array IxCC.X86.Block) :
    Nat → Nat → Array BlockMetaClean → Array BlockMetaClean
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < blks.size then
      let b := blks[i]
      let canFall := match b.terminator with
        | .jump target => !b.instructions.isEmpty && target.toNat == i + 1 && target.toNat < blks.size
        | _ => false
      let m : BlockMetaClean :=
        { bodySize := instrsByteSizeLoop b.instructions b.instructions.size 0 0
          term := b.terminator
          prodSize := termProdSizeClean b.terminator
          canFall }
      precomputeMetaLoop blks fuel (i + 1) (acc.push m)
    else acc

private def layoutDfsSuccsClean (b : IxCC.X86.Block) : List Nat :=
  match b.terminator with
  | .jump t | .tailCall t => [t.toNat]
  | .branch _ _ _ yes no .fall => [no.toNat, yes.toNat]
  | .branch _ _ _ yes no .rel32 =>
    if no.toNat ≤ yes.toNat then [no.toNat, yes.toNat] else [yes.toNat, no.toNat]
  | .ret | .externBlob _ => []

private def markCallEntriesLoop (n : Nat) (ins : Array IxCC.X86.Instr) :
    Nat → Nat → Array Bool → Array Bool
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < ins.size then
      let acc' := match ins[i] with
        | .call t => if t.toNat < n then acc.set! t.toNat true else acc
        | _ => acc
      markCallEntriesLoop n ins fuel (i + 1) acc'
    else acc

private def buildDfsGraphLoop (blks : Array IxCC.X86.Block) :
    Nat → Nat → Array (List Nat) → Array Bool → Array (List Nat) × Array Bool
  | 0, _, succs, entries => (succs, entries)
  | fuel + 1, i, succs, entries =>
    if h : i < blks.size then
      let b := blks[i]
      let entries' := markCallEntriesLoop blks.size b.instructions b.instructions.size 0 entries
      buildDfsGraphLoop blks fuel (i + 1) (succs.push (layoutDfsSuccsClean b)) entries'
    else (succs, entries)

private def dfsLoopHeadersClean (n : Nat) (succs : Array (List Nat)) :
    Nat → List (Nat × List Nat) → Array Bool → Array Bool → Array Bool →
    Array Bool × Array Bool × Array Bool
  | 0, _, onPath, seen, headers => (onPath, seen, headers)
  | _, [], onPath, seen, headers => (onPath, seen, headers)
  | fuel + 1, (b, []) :: rest, onPath, seen, headers =>
    dfsLoopHeadersClean n succs fuel rest (onPath.set! b false) seen headers
  | fuel + 1, (b, t :: ts) :: rest, onPath, seen, headers =>
    if t < n then
      if onPath[t]?.getD false then
        let headers' := if t ≤ b then headers.set! t true else headers
        dfsLoopHeadersClean n succs fuel ((b, ts) :: rest) onPath seen headers'
      else if seen[t]?.getD false then
        dfsLoopHeadersClean n succs fuel ((b, ts) :: rest) onPath seen headers
      else
        let tSuccs := succs[t]?.getD []
        dfsLoopHeadersClean n succs fuel ((t, tSuccs) :: (b, ts) :: rest)
          (onPath.set! t true) (seen.set! t true) headers
    else
      dfsLoopHeadersClean n succs fuel ((b, ts) :: rest) onPath seen headers

private def dfsScanRootsLoop (n dfsFuel : Nat) (succs : Array (List Nat)) (filterEntries : Bool)
    (entries : Array Bool) :
    Nat → Nat → Array Bool → Array Bool → Array Bool →
    Array Bool × Array Bool × Array Bool
  | 0, _, onPath, seen, headers => (onPath, seen, headers)
  | fuel + 1, r, onPath, seen, headers =>
    if r < n then
      let want := if filterEntries then entries[r]?.getD false else true
      if want && !(seen[r]?.getD false) then
        let rSuccs := succs[r]?.getD []
        let (onPath', seen', headers') :=
          dfsLoopHeadersClean n succs dfsFuel [(r, rSuccs)]
            (onPath.set! r true) (seen.set! r true) headers
        dfsScanRootsLoop n dfsFuel succs filterEntries entries fuel (r + 1) onPath' seen' headers'
      else
        dfsScanRootsLoop n dfsFuel succs filterEntries entries fuel (r + 1) onPath seen headers
    else (onPath, seen, headers)

private def loopHeaderFlagsClean (prog : IxCC.X86.Program) : Array Bool :=
  let n := prog.blocks.size
  let entries0 :=
    let a := Array.replicate n false
    if prog.entry.toNat < n then a.set! prog.entry.toNat true else a
  let (succs, entries) := buildDfsGraphLoop prog.blocks n 0 (Array.mkEmpty n) entries0
  let dfsFuel := 3 * n + 2
  let onPath0 := Array.replicate n false
  let seen0 := Array.replicate n false
  let hdrs0 := Array.replicate n false
  let (onPath1, seen1, hdrs1) := dfsScanRootsLoop n dfsFuel succs true entries n 0 onPath0 seen0 hdrs0
  let (_, _, hdrs2) := dfsScanRootsLoop n dfsFuel succs false entries n 0 onPath1 seen1 hdrs1
  hdrs2

private def fits8AtClean (nextOff targetOff : Nat) : Bool :=
  IxCC.X86.Encode.fitsSigned8 ((targetOff : Int) - (nextOff : Int))

private def scanPlanLoop (metas : Array BlockMetaClean) (encs : Array BlockEncClean) :
    Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, starts => starts
  | fuel + 1, i, cursor, starts =>
    if h : i < metas.size then
      let m := metas[i]
      let enc := encs[i]?.getD {}
      let start := cursor + enc.padBefore
      let slotSz := enc.padBefore + m.bodySize + termSizeFastClean enc m.prodSize m.term
      scanPlanLoop metas encs fuel (i + 1) (cursor + slotSz) (starts.push start)
    else starts

private def shrinkBlockNoAlignClean (starts : Array Nat) (m : BlockMetaClean)
    (enc : BlockEncClean) (start : Nat) : BlockEncClean :=
  let termOff := start + m.bodySize
  match m.term with
  | .jump target =>
    let jmpF := m.canFall
    let jmpS :=
      if jmpF then false
      else if enc.jmpShort then true
      else match starts[target.toNat]? with
        | some tgt => fits8AtClean (termOff + 2) tgt
        | none => false
    { jccShort := false, jmpShort := jmpS, jmpFall := jmpF, padBefore := 0 }
  | .tailCall target =>
    let jmpS :=
      if enc.jmpShort then true
      else match starts[target.toNat]? with
        | some tgt => fits8AtClean (termOff + 2) tgt
        | none => false
    { jccShort := false, jmpShort := jmpS, jmpFall := false, padBefore := 0 }
  | .branch _ _ _ yes no .rel32 =>
    let pSize := m.prodSize
    let jccS :=
      if enc.jccShort then true
      else match starts[yes.toNat]? with
        | some tgt => fits8AtClean (termOff + pSize + 2) tgt
        | none => false
    let jccLen := if jccS then 2 else 6
    let jmpS :=
      if enc.jmpShort then true
      else match starts[no.toNat]? with
        | some tgt => fits8AtClean (termOff + pSize + jccLen + 2) tgt
        | none => false
    { jccShort := jccS, jmpShort := jmpS, jmpFall := false, padBefore := 0 }
  | .branch _ _ _ yes _ .fall =>
    let pSize := m.prodSize
    let jccS :=
      if enc.jccShort then true
      else match starts[yes.toNat]? with
        | some tgt => fits8AtClean (termOff + pSize + 2) tgt
        | none => false
    { jccShort := jccS, jmpShort := false, jmpFall := false, padBefore := 0 }
  | .ret | .externBlob _ => {}

private def shrinkNoAlignStepLoop (metas : Array BlockMetaClean) (encs : Array BlockEncClean)
    (starts : Array Nat) : Nat → Nat → Bool → Array BlockEncClean → Array BlockEncClean × Bool
  | 0, _, changed, acc => (acc, changed)
  | fuel + 1, i, changed, acc =>
    if h : i < metas.size then
      let enc := encs[i]?.getD {}
      let start := starts[i]?.getD 0
      let enc' := shrinkBlockNoAlignClean starts metas[i] enc start
      let ch := changed || !blockEncEqClean enc' enc
      shrinkNoAlignStepLoop metas encs starts fuel (i + 1) ch (acc.push enc')
    else (acc, changed)

private def relaxShortNoAlignClean (metas : Array BlockMetaClean) :
    Nat → Array BlockEncClean → Array BlockEncClean
  | 0, encs => encs
  | fuel + 1, encs =>
    let starts := scanPlanLoop metas encs metas.size 0 0 (Array.mkEmpty metas.size)
    let (encs', changed) := shrinkNoAlignStepLoop metas encs starts metas.size 0 false (Array.mkEmpty metas.size)
    if changed then relaxShortNoAlignClean metas fuel encs' else encs'

private def computeAlignLoop (metas : Array BlockMetaClean) (aligned : Array Bool)
    (alignBytes : Nat) (encs : Array BlockEncClean) :
    Nat → Nat → Nat → Array BlockEncClean → Array BlockEncClean
  | 0, _, _, acc => acc
  | fuel + 1, i, cursor, acc =>
    if h : i < metas.size then
      let m := metas[i]
      let enc := encs[i]?.getD {}
      let pad := if aligned[i]?.getD false then padForAlignClean cursor alignBytes else 0
      let enc' : BlockEncClean := { enc with padBefore := pad }
      let nextCursor := cursor + pad + m.bodySize + termSizeFastClean enc' m.prodSize m.term
      computeAlignLoop metas aligned alignBytes encs fuel (i + 1) nextCursor (acc.push enc')
    else acc

private def computeAlignmentClean (metas : Array BlockMetaClean) (aligned : Array Bool)
    (alignBytes : Nat) (encs : Array BlockEncClean) : Array BlockEncClean :=
  computeAlignLoop metas aligned alignBytes encs metas.size 0 0 (Array.mkEmpty metas.size)

private def skipFallForAlignClean (aligned : Array Bool) (alignBytes nextBlock termOff : Nat) : Bool :=
  aligned[nextBlock]?.getD false && decide (10 ≤ padForAlignClean termOff alignBytes)

private def relaxBlockGeneralClean (aligned : Array Bool) (alignBytes : Nat) (starts : Array Nat)
    (i : Nat) (m : BlockMetaClean) (enc : BlockEncClean) (start : Nat) : BlockEncClean :=
  let termOff := start + m.bodySize
  match m.term with
  | .jump target =>
    let jmpF := m.canFall && !skipFallForAlignClean aligned alignBytes (i + 1) termOff
    let jmpS :=
      if jmpF then false
      else match starts[target.toNat]? with
        | some tgt => fits8AtClean (termOff + 2) tgt
        | none => false
    { enc with jccShort := false, jmpShort := jmpS, jmpFall := jmpF }
  | .tailCall target =>
    let jmpS := match starts[target.toNat]? with
      | some tgt => fits8AtClean (termOff + 2) tgt
      | none => false
    { enc with jccShort := false, jmpShort := jmpS, jmpFall := false }
  | .branch _ _ _ yes no .rel32 =>
    let pSize := m.prodSize
    let jccS := match starts[yes.toNat]? with
      | some tgt => fits8AtClean (termOff + pSize + 2) tgt
      | none => false
    let jccLen := if jccS then 2 else 6
    let jmpS := match starts[no.toNat]? with
      | some tgt => fits8AtClean (termOff + pSize + jccLen + 2) tgt
      | none => false
    { enc with jccShort := jccS, jmpShort := jmpS }
  | .branch _ _ _ yes _ .fall =>
    let pSize := m.prodSize
    let jccS := match starts[yes.toNat]? with
      | some tgt => fits8AtClean (termOff + pSize + 2) tgt
      | none => false
    { enc with jccShort := jccS, jmpShort := false }
  | .ret | .externBlob _ => { enc with jccShort := false, jmpShort := false }

private def relaxGeneralLoop (metas : Array BlockMetaClean) (aligned : Array Bool)
    (alignBytes : Nat) (encs : Array BlockEncClean) (starts : Array Nat) :
    Nat → Nat → Array BlockEncClean → Array BlockEncClean
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < metas.size then
      let enc := encs[i]?.getD {}
      let start := starts[i]?.getD 0
      let enc' := relaxBlockGeneralClean aligned alignBytes starts i metas[i] enc start
      relaxGeneralLoop metas aligned alignBytes encs starts fuel (i + 1) (acc.push enc')
    else acc

private def widenBlockClean (starts : Array Nat) (m : BlockMetaClean)
    (enc : BlockEncClean) (start : Nat) : BlockEncClean :=
  let termOff := start + m.bodySize
  match m.term with
  | .jump target =>
    if enc.jmpFall then enc
    else
      let jmpS := enc.jmpShort && match starts[target.toNat]? with
        | some tgt => fits8AtClean (termOff + 2) tgt
        | none => false
      { enc with jmpShort := jmpS }
  | .tailCall target =>
    let jmpS := enc.jmpShort && match starts[target.toNat]? with
      | some tgt => fits8AtClean (termOff + 2) tgt
      | none => false
    { enc with jmpShort := jmpS }
  | .branch _ _ _ yes no .rel32 =>
    let pSize := m.prodSize
    let jccS := enc.jccShort && match starts[yes.toNat]? with
      | some tgt => fits8AtClean (termOff + pSize + 2) tgt
      | none => false
    let jccLen := if jccS then 2 else 6
    let jmpS := enc.jmpShort && match starts[no.toNat]? with
      | some tgt => fits8AtClean (termOff + pSize + jccLen + 2) tgt
      | none => false
    { enc with jccShort := jccS, jmpShort := jmpS }
  | .branch _ _ _ yes _ .fall =>
    let pSize := m.prodSize
    let jccS := enc.jccShort && match starts[yes.toNat]? with
      | some tgt => fits8AtClean (termOff + pSize + 2) tgt
      | none => false
    { enc with jccShort := jccS }
  | .ret | .externBlob _ => enc

private def widenStepLoop (metas : Array BlockMetaClean) (encs : Array BlockEncClean)
    (starts : Array Nat) : Nat → Nat → Bool → Array BlockEncClean → Array BlockEncClean × Bool
  | 0, _, changed, acc => (acc, changed)
  | fuel + 1, i, changed, acc =>
    if h : i < metas.size then
      let enc := encs[i]?.getD {}
      let start := starts[i]?.getD 0
      let enc' := widenBlockClean starts metas[i] enc start
      let ch := changed || !blockEncEqClean enc' enc
      widenStepLoop metas encs starts fuel (i + 1) ch (acc.push enc')
    else (acc, changed)

private def relaxAlignPhase1Clean (metas : Array BlockMetaClean) (aligned : Array Bool)
    (alignBytes : Nat) : Nat → Array BlockEncClean → Array BlockEncClean
  | 0, encs => encs
  | fuel + 1, encs =>
    let starts := scanPlanLoop metas encs metas.size 0 0 (Array.mkEmpty metas.size)
    let shrunk := relaxGeneralLoop metas aligned alignBytes encs starts metas.size 0 (Array.mkEmpty metas.size)
    let next := computeAlignmentClean metas aligned alignBytes shrunk
    if blockEncArrEqClean next encs then next
    else relaxAlignPhase1Clean metas aligned alignBytes fuel next

private def relaxAlignPhase2Clean (metas : Array BlockMetaClean) (aligned : Array Bool)
    (alignBytes : Nat) : Nat → Array BlockEncClean → Array BlockEncClean
  | 0, encs => encs
  | fuel + 1, encs =>
    let starts := scanPlanLoop metas encs metas.size 0 0 (Array.mkEmpty metas.size)
    let (widened, changed) := widenStepLoop metas encs starts metas.size 0 false (Array.mkEmpty metas.size)
    if changed then
      let next := computeAlignmentClean metas aligned alignBytes widened
      relaxAlignPhase2Clean metas aligned alignBytes fuel next
    else encs

/-- Exact first-order array-backed twin of `IxCC.X86.Layout.planForProgramK` with
`{ relaxShort := true, alignLoops := true, alignEntries := false, alignBytes := 16 }`. -/
def planForProgramClean (prog : IxCC.X86.Program) : Array BlockEncClean :=
  let n := prog.blocks.size
  let metas := precomputeMetaLoop prog.blocks n 0 (Array.mkEmpty n)
  let aligned := loopHeaderFlagsClean prog
  let base := relaxShortNoAlignClean metas 16 (Array.replicate n {})
  let init := computeAlignmentClean metas aligned 16 base
  let p1 := relaxAlignPhase1Clean metas aligned 16 8 init
  let p2 := relaxAlignPhase2Clean metas aligned 16 (2 * n + 1) p1
  computeAlignmentClean metas aligned 16 p2

private structure CompactFixupClean where
  offset : Nat
  isRel8 : Bool
  target : IxCC.X86.Encode.FixupTarget

private structure CompactChunkClean where
  bytes  : ByteArray
  fixups : Array CompactFixupClean

private def pushShiftedFixups32 (base : Nat) (fs : Array Fixup) :
    Nat → Nat → Array CompactFixupClean → Array CompactFixupClean
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < fs.size then
      let f := fs[i]
      pushShiftedFixups32 base fs fuel (i + 1)
        (acc.push { offset := base + f.offset, isRel8 := false, target := f.target })
    else acc

private def encodeCompactInstrsLoop (ins : Array IxCC.X86.Instr) :
    Nat → Nat → ByteArray → Array CompactFixupClean →
    ByteArray × Array CompactFixupClean
  | 0, _, bytes, fixups => (bytes, fixups)
  | fuel + 1, i, bytes, fixups =>
    if h : i < ins.size then
      let c := encodeInstr ins[i]
      let base := bytes.size
      let bytes' := wAppend bytes c.bytes
      let fixups' := pushShiftedFixups32 base c.fixups c.fixups.size 0 fixups
      encodeCompactInstrsLoop ins fuel (i + 1) bytes' fixups'
    else (bytes, fixups)

private def pushRel8Clean (bytes : ByteArray) (fixups : Array CompactFixupClean)
    (o : IxCC.X86.Op) (target : IxCC.X86.Encode.FixupTarget) :
    ByteArray × Array CompactFixupClean :=
  let enc := encodeOp o [.imm 0]
  let base := bytes.size
  (wAppend bytes enc, fixups.push { offset := base + enc.size - 1, isRel8 := true, target })

private def pushRel32Clean (bytes : ByteArray) (fixups : Array CompactFixupClean)
    (o : IxCC.X86.Op) (target : IxCC.X86.Encode.FixupTarget) :
    ByteArray × Array CompactFixupClean :=
  let enc := encodeOp o [.imm 0]
  let base := bytes.size
  (wAppend bytes enc, fixups.push { offset := base + enc.size - 4, isRel8 := false, target })

private def encodeCompactBlockClean (enc : BlockEncClean) (blk : IxCC.X86.Block) :
    CompactChunkClean :=
  let b0 := appendNopPadClean (wEmpty (enc.padBefore + blk.instructions.size * 6 + 16)) enc.padBefore
  let (b1, f1) := encodeCompactInstrsLoop blk.instructions blk.instructions.size 0 b0 #[]
  let (b2, f2) := match blk.terminator with
    | .jump target =>
      if enc.jmpFall then (b1, f1)
      else if enc.jmpShort then pushRel8Clean b1 f1 IxCC.X86.Op.jmpRel8 (.block target)
      else pushRel32Clean b1 f1 IxCC.X86.Op.jmpRel32 (.block target)
    | .tailCall target =>
      if enc.jmpShort then pushRel8Clean b1 f1 IxCC.X86.Op.jmpRel8 (.block target)
      else pushRel32Clean b1 f1 IxCC.X86.Op.jmpRel32 (.block target)
    | .branch producer args cond ifTrue ifFalse .rel32 =>
      let b1p := wAppend b1 (encodeOp producer args)
      let (b1j, f1j) :=
        if enc.jccShort then pushRel8Clean b1p f1 (IxCC.X86.Op.jccRel8 cond) (.block ifTrue)
        else pushRel32Clean b1p f1 (IxCC.X86.Op.jccRel32 cond) (.block ifTrue)
      if enc.jmpShort then pushRel8Clean b1j f1j IxCC.X86.Op.jmpRel8 (.block ifFalse)
      else pushRel32Clean b1j f1j IxCC.X86.Op.jmpRel32 (.block ifFalse)
    | .branch producer args cond ifTrue _ .fall =>
      let b1p := wAppend b1 (encodeOp producer args)
      if enc.jccShort then pushRel8Clean b1p f1 (IxCC.X86.Op.jccRel8 cond) (.block ifTrue)
      else pushRel32Clean b1p f1 (IxCC.X86.Op.jccRel32 cond) (.block ifTrue)
    | .ret => (wAppend b1 (encodeOp IxCC.X86.Op.retZO []), f1)
    | .externBlob blob => (wAppend b1 blob.bytes, f1)
  { bytes := b2, fixups := f2 }

private def buildCompactChunksLoop (blocks : Array IxCC.X86.Block)
    (plan : Array BlockEncClean) :
    Nat → Nat → Nat → Array CompactChunkClean → Array Nat → Array Nat →
    Except IxCC.X86.Encode.Error (Array CompactChunkClean × Array Nat × Array Nat × Nat)
  | 0, _, cursor, chunks, slotOffs, blkOffs => .ok (chunks, slotOffs, blkOffs, cursor)
  | fuel + 1, i, cursor, chunks, slotOffs, blkOffs =>
    if h : i < blocks.size then
      let enc := plan[i]?.getD {}
      if enc.padBefore == 1 then .error .malformedControl
      else
        let chunk := encodeCompactBlockClean enc blocks[i]
        buildCompactChunksLoop blocks plan fuel (i + 1) (cursor + chunk.bytes.size)
          (chunks.push chunk) (slotOffs.push cursor) (blkOffs.push (cursor + enc.padBefore))
    else .ok (chunks, slotOffs, blkOffs, cursor)

private def concatCompactChunksLoop (chunks : Array CompactChunkClean) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < chunks.size then
      concatCompactChunksLoop chunks fuel (i + 1) (wAppend acc chunks[i].bytes)
    else acc

private def applyCompactBlockFixupsLoop (base : Nat) (fs : Array CompactFixupClean)
    (blockOffsets : Array Nat) :
    Nat → Nat → ByteArray → Array Relocation →
    Except IxCC.X86.Encode.Error (ByteArray × Array Relocation)
  | 0, _, text, rels => .ok (text, rels)
  | fuel + 1, j, text, rels =>
    if h : j < fs.size then
      let f := fs[j]
      let absOff := base + f.offset
      match f.target with
      | .intrinsic intr =>
        applyCompactBlockFixupsLoop base fs blockOffsets fuel (j + 1) text
          (rels.push { offset := absOff, symbol := intrinsicSymbol intr, addend := -4 })
      | .block target =>
        match blockOffsets[target.toNat]? with
        | none => .error (.missingBlock target)
        | some targetOffset =>
          if f.isRel8 then
            let afterPatch := absOff + 1
            let disp := Int.ofNat targetOffset - Int.ofNat afterPatch
            if IxCC.X86.Encode.fitsSigned8 disp then
              match patchSigned8Clean text absOff disp with
              | .error e => .error e
              | .ok text' => applyCompactBlockFixupsLoop base fs blockOffsets fuel (j + 1) text' rels
            else .error (.displacementOutOfRange afterPatch targetOffset)
          else
            let afterPatch := absOff + 4
            let disp := Int.ofNat targetOffset - Int.ofNat afterPatch
            if fitsSigned32 disp then
              match patchSigned32Clean text absOff disp with
              | .error e => .error e
              | .ok text' => applyCompactBlockFixupsLoop base fs blockOffsets fuel (j + 1) text' rels
            else .error (.displacementOutOfRange afterPatch targetOffset)
    else .ok (text, rels)

private def applyAllCompactFixupsLoop (chunks : Array CompactChunkClean)
    (slotOffsets blockOffsets : Array Nat) :
    Nat → Nat → ByteArray → Array Relocation →
    Except IxCC.X86.Encode.Error (ByteArray × Array Relocation)
  | 0, _, text, rels => .ok (text, rels)
  | fuel + 1, i, text, rels =>
    if h : i < chunks.size then
      let base := slotOffsets[i]?.getD 0
      let fs := chunks[i].fixups
      match applyCompactBlockFixupsLoop base fs blockOffsets fs.size 0 text rels with
      | .error e => .error e
      | .ok (text', rels') =>
        applyAllCompactFixupsLoop chunks slotOffsets blockOffsets fuel (i + 1) text' rels'
    else .ok (text, rels)

/-- First-order linear-time compact encoder matching `IxCC.X86.EncodeCompact.encodeKWith`
bit-for-bit using packed `WireBuf.wEmpty` / `wAppend`. -/
def encodeCompactClean (prog : IxCC.X86.Program) (plan : Array BlockEncClean) :
    Except IxCC.X86.Encode.Error IxCC.X86.Encode.Output :=
  let n := prog.blocks.size
  match buildCompactChunksLoop prog.blocks plan n 0 0
      (Array.mkEmpty n) (Array.mkEmpty n) (Array.mkEmpty n) with
  | .error e => .error e
  | .ok (chunks, slotOffsets, blockOffsets, totalBytes) =>
    let text0 := concatCompactChunksLoop chunks chunks.size 0 (wEmpty (totalBytes + 16))
    match applyAllCompactFixupsLoop chunks slotOffsets blockOffsets chunks.size 0 text0 #[] with
    | .error e => .error e
    | .ok (text, relocations) =>
      .ok { text, blockOffsets, relocations }

/-! ## First-Order Required ISA Profile Detection (`Exe.Cert.requiredIsaOf`) -/

private def opIsaRankClean (o : IxCC.X86.Op) : Nat :=
  match o.isaTier with
  | .base => 0
  | .ssse3 | .sse42 | .aesni | .pclmulqdq | .abm | .bmi1 | .bmi2 | .adx | .avx2 => 1
  | _ => 2

private def chainIsaRankClean : List (IxCC.X86.Op × List IxCC.X86.Arg) → Nat → Nat
  | [], acc => acc
  | (o, _) :: rest, acc => chainIsaRankClean rest (max acc (opIsaRankClean o))

private def instrIsaRankClean : IxCC.X86.Instr → Nat
  | .op o _ => opIsaRankClean o
  | .fused p _ c _ => max (opIsaRankClean p) (opIsaRankClean c)
  | .chain first rest => chainIsaRankClean rest (opIsaRankClean first.1)
  | .call _ | .callRuntime _ | .unwind _ => 0

private def instrsIsaRankLoop (ins : Array IxCC.X86.Instr) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < ins.size then
      let acc' := max acc (instrIsaRankClean ins[i])
      if acc' >= 2 then 2 else instrsIsaRankLoop ins fuel (i + 1) acc'
    else acc

private def blocksIsaRankLoop (blks : Array IxCC.X86.Block) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if h : i < blks.size then
      let b := blks[i]
      let a1 := instrsIsaRankLoop b.instructions b.instructions.size 0 acc
      let a2 := match b.terminator with
        | .branch p .. => max a1 (opIsaRankClean p)
        | _ => a1
      if a2 >= 2 then 2 else blocksIsaRankLoop blks fuel (i + 1) a2
    else acc

def requiredIsaStrClean (program : IxCC.X86.Program) : String :=
  match blocksIsaRankLoop program.blocks program.blocks.size 0 0 with
  | 0 => "x86_64-base"
  | 1 => "x86_64-modern"
  | _ => "x86_64-avx512"

/-! ## Top-Level Stage 19 Pipeline -/

private def hasExportSymbol (sym : String) : List IxCC.Xv.Stacking.Export → Bool
  | [] => false
  | e :: rest => if e.symbol == sym then true else hasExportSymbol sym rest

private def sharedSymbolClean? : List IxCC.Xv.Stacking.Export → Option String
  | [] => none
  | e :: rest => if hasExportSymbol e.symbol rest then some e.symbol else sharedSymbolClean? rest

private def remapExportsLoop (pos : IxCC.X86.Layout.NatMap Nat) :
    List IxCC.Xv.Stacking.Export → List (String × IxCC.X86.BlockId) → List (String × IxCC.X86.BlockId)
  | [], acc => acc.reverse
  | e :: rest, acc =>
    remapExportsLoop pos rest ((e.symbol, UInt32.ofNat ((pos.get? e.block).getD e.block)) :: acc)

private def findMainExport (main : IxCC.Lir.FunId) :
    List IxCC.Xv.Stacking.Export → Option IxCC.Xv.Stacking.Export
  | [] => none
  | e :: rest => if e.fn == main then some e else findMainExport main rest

private def filterOtherExports (entrySym : String) :
    List (String × IxCC.X86.BlockId) → List (String × IxCC.X86.BlockId)
  | [] => []
  | e :: rest =>
    if e.1 != entrySym then e :: filterOtherExports entrySym rest
    else filterOtherExports entrySym rest

private def emitStacked (inp : XlOut) (stacked : IxCC.Xv.Stacking.Stacked) : ByteArray :=
  match sharedSymbolClean? stacked.exports with
  | some dup => encodeError 1 s!"stacking: two exports share the symbol {dup}"
  | none =>
    let enableFuel := (inp.flags &&& 0x01) != 0
    let enableSlab := (inp.flags &&& 0x02) != 0
    let tunnelled := IxCC.X86.Layout.tunnel stacked.program
    let order := IxCC.X86.Layout.Order.produce tunnelled stacked.shape
    if !orderCheckClean tunnelled stacked.shape order then
      encodeError 1 "layout: the block order fails its check"
    else
      let (program0, pos) := IxCC.X86.Layout.linearize tunnelled order.flatten
      let exports0 := remapExportsLoop pos stacked.exports []
      let (program, exports) := shareCheckedClean program0 exports0
      match findMainExport inp.xl.main stacked.exports with
      | none => encodeError 1 "stacking: main is not a SysV export"
      | some entryExport =>
        let encRes : Except IxCC.X86.Encode.Error (IxCC.X86.Encode.Output × FuelStats) :=
          if !enableFuel && !enableSlab then
            let plan := planForProgramClean program
            match encodeCompactClean program plan with
            | .error e => .error e
            | .ok encoded =>
              .ok (encoded, { safepoints := 0, minCost := 0, maxCost := 0, totalCost := 0, slabSites := 0 })
          else
            let mask :=
              if enableFuel then
                IxCC.X86.FuelSafepoint.meteredMask program entryExport.symbol exports
              else
                Array.replicate program.blocks.size false
            let costs :=
              if enableFuel then
                IxCC.X86.FuelSafepoint.regionCosts program mask
              else
                Array.replicate program.blocks.size 1
            let (failHeap?, sites, directSites) :=
              if enableSlab then
                match findSlabRefillSitesClean program with
                | some (fh, ss) => (some fh, ss, findDirectSlabRefillSitesClean program fh ss exports)
                | none => (none, [], [])
              else
                (none, [], [])
            encodeWithOptionsClean program mask costs failHeap? sites directSites
        match encRes with
        | .error e => encodeError 1 (renderEncodeError e)
        | .ok (encoded, fstats) =>
          let rootAddr := (IxCC.Ixon.Address.ofBytes? inp.rootAddr).getD default
          let provenance : IxCC.X86.ELF.Provenance := .ixir1Policy rootAddr 3 1
          match writeElfCheckedClean
            { encoded
              entryBlock := program.entry
              exportName := entryExport.symbol
              exports := filterOtherExports entryExport.symbol exports
              provenance } with
          | .error e => encodeError 1 e
          | .ok elfBytes =>
            let modeStr := if inp.useCells then "counted-cells" else "plain-rc"
            let reqStr := requiredIsaStrClean program
            let baseLine :=
              s!"ixcc-native ({modeStr}): reached={inp.reachedCount} funcs={inp.xl.funcs.size} blocks={program.blocks.size} obj={elfBytes.size}B"
            let fuelLine :=
              if enableFuel then
                s!"\nixos-fuel: instrumented {fstats.safepoints} safepoints (ixos_yield, cost min={fstats.minCost} max={fstats.maxCost})"
              else ""
            let slabLine :=
              if enableSlab then
                s!"\nixos-slab: instrumented {fstats.slabSites} multi-slab refill sites (ixos_slab_alloc)"
              else ""
            let stats := baseLine ++ fuelLine ++ slabLine ++ s!"\nrequires: {reqStr}"
            if inp.cmd == 0 then
              encodeResponse 0 stats elfBytes
            else if inp.cmd == 1 || inp.cmd == 2 || inp.cmd == 3 then
              let framed := wBytes (wBytes (wEmpty (inp.packTail.size + elfBytes.size + 16))
                inp.packTail) elfBytes
              encodeResponse 0 stats framed
            else
              encodeError 2 s!"unknown command id {inp.cmd}"

def stageEmitRun (req : ByteArray) : ByteArray :=
  match decodeXlOut req with
  | .error e => encodeError 2 e
  | .ok inp =>
    let frames := IxCC.Xv.Stacking.produce inp.xl
    match StackingClean.runArraysStr inp.xl frames inp.reps inp.envClobbers inp.envAllowRbp with
    | .error e => encodeError 1 e
    | .ok stacked => emitStacked inp stacked

end IxCC.Bootstrap.SelfHost.StageEmit
