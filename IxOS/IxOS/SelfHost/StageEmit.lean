import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.XlCodec
import IxOS.SelfHost.StackingClean
import IxCC.X86.Layout.Tunnel
import IxCC.X86.Layout.Order
import IxCC.X86.Layout.Linearize
import IxCC.X86.FuelSafepoint
import IxCC.X86.ELF

/-!
# Self-Hosted Compiler Stage 19: Stacking, Layout, Linear Encoding & Validated ELF64 Emission

100% pure, first-order, linear-time `ByteArray` concatenation (`WireBuf.wAppend`, zero
`ByteArray.append` reallocation loops, zero `Id.run do` / `Option` `do` / `for`-loop /
`instBEqMnemonic` closures), `orderCheckClean` O(B log B) layout validation, first-order
retry + direct-continuation multi-slab refill analysis, and fail-closed readback ELF64
object validation (`checkElfClean`, zero `List UInt8` / chained-`&&` blowup).
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageEmit

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.XlCodec
open IxOS.SelfHost.StackingClean
open IxCC.X86.Encode (Chunk Fixup Relocation fitsSigned32 patchSigned32 intrinsicSymbol
  encodeOp encodeInstr encodeBlock rel32)
open IxCC.X86.FuelSafepoint (FuelStats SlabRefillSite DirectSlabRefillSite RefillPatchKind
  TrackLoc BumpTag clampCost slowStubTemplate slowStubLen yieldSymbol slabRefillTemplate
  slabAllocSymbol bumpCell limitCell entrySpCell fastHeaderBytesFor buildDirectSlabRefillStub)
open IxCC.X86.ELF (alignUp validName runtimeSymbols listIndex? relocationEntry
  nullSymbol textSectionSymbol functionSymbol undefinedFunctionSymbol
  buildStringTable sectionNames requireOffset provenanceNote nullSectionHeader
  SectionHeader elfHeader)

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
            match patchSigned32 text fixup.offset disp with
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
          match patchSigned32 text (bodyOff - 4) jbeDelta with
          | .error e => .error e
          | .ok text1 =>
            let text2 := wAppend text1 slowStubTemplate
            let jmpDelta := Int.ofNat bodyOff - Int.ofNat (stubOff + slowStubLen)
            if !fitsSigned32 jmpDelta then
              .error (.displacementOutOfRange (stubOff + slowStubLen) bodyOff)
            else
              match patchSigned32 text2 (stubOff + 8) jmpDelta with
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
    match patchSigned32 text patchOff brDelta with
    | .error e => .error e
    | .ok text1 =>
      let text2 := wAppend text1 stubBytes
      let tDispOff := stubOff + targetJmpOff
      let tDelta := Int.ofNat targetOff - Int.ofNat (tDispOff + 4)
      if !fitsSigned32 tDelta then .error (.displacementOutOfRange (tDispOff + 4) targetOff)
      else
        match patchSigned32 text2 tDispOff tDelta with
        | .error e => .error e
        | .ok text3 =>
          let oDispOff := stubOff + oomJmpOff
          let oDelta := Int.ofNat oomOff - Int.ofNat (oDispOff + 4)
          if !fitsSigned32 oDelta then .error (.displacementOutOfRange (oDispOff + 4) oomOff)
          else
            match patchSigned32 text3 oDispOff oDelta with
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
        | .ret => deg1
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
        | .ret => preds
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
  let text0 := concatChunksLoop chunks chunks.size 0 (ByteArray.emptyWithCapacity (baseBytes + stubReserve))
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
    | .ret => true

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
    let h0 := wAppend (ByteArray.emptyWithCapacity 512) nullSectionHeader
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
    let o0 := wAppend (ByteArray.emptyWithCapacity totalSize) (elfHeader sectionHeadersOffset 8 7)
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
                (wAppend (wAppend (ByteArray.emptyWithCapacity 512) nullSymbol) textSectionSymbol)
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
                      (ByteArray.emptyWithCapacity (input.encoded.relocations.size * 24)) with
                  | .error e => .error e
                  | .ok relocs =>
                    let note := provenanceNote input.provenance
                    let sectionStrings := buildStringTable sectionNames
                    let symCount := 3 + exports.length + symbols.length
                    assembleElfSections input.encoded relocs note symbolTable
                      strings sectionStrings symCount

/-! ## Top-Level Stage 19 Pipeline -/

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

private def emitStacked (inp : XlOut) (stacked : IxCC.Xv.Stacking.Stacked) :
    Except (UInt8 × String) (String × ByteArray) :=
  let enableFuel := (inp.flags &&& 0x01) != 0
  let enableSlab := (inp.flags &&& 0x02) != 0
  let tunnelled := IxCC.X86.Layout.tunnel stacked.program
  let order := IxCC.X86.Layout.Order.produce tunnelled stacked.shape
  if !orderCheckClean tunnelled stacked.shape order then
    .error (1, "layout: the block order fails its check")
  else
    let (program, pos) := IxCC.X86.Layout.linearize tunnelled order.flatten
    let exports := remapExportsLoop pos stacked.exports []
    match findMainExport inp.xl.main stacked.exports with
    | none => .error (1, "stacking: main is not a SysV export")
    | some entryExport =>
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
      match encodeWithOptionsClean program mask costs failHeap? sites directSites with
      | .error e => .error (1, renderEncodeError e)
      | .ok (encoded, fstats) =>
        let rootAddr := (IxCC.Ixon.Address.ofBytes? inp.rootAddr).getD default
        let provenance : IxCC.X86.ELF.Provenance := .ixir1Policy rootAddr 3 1
        match writeElfCheckedClean
          { encoded
            entryBlock := program.entry
            exportName := entryExport.symbol
            exports := filterOtherExports entryExport.symbol exports
            provenance } with
        | .error e => .error (1, e)
        | .ok elfBytes =>
          let modeStr := if inp.useCells then "counted-cells" else "plain-rc"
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
          let stats := baseLine ++ fuelLine ++ slabLine
          if inp.cmd == 0 then
            .ok (stats, elfBytes)
          else if inp.cmd == 1 then
            let framed := wBytes (wBytes (wEmpty (inp.packTail.size + elfBytes.size + 16))
              inp.packTail) elfBytes
            .ok (stats, framed)
          else
            .error (2, s!"unknown command id {inp.cmd}")

private def handleEmit (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeXlOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let frames := IxCC.Xv.Stacking.produce inp.xl
    match StackingClean.runArraysStr inp.xl frames inp.reps inp.envClobbers inp.envAllowRbp with
    | .error e => .error (1, e)
    | .ok stacked => emitStacked inp stacked

def stageEmitRun (req : ByteArray) : ByteArray :=
  match handleEmit req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxOS.SelfHost.StageEmit
