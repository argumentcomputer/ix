import IxCC.Xv.Syntax
import IxCC.Xv.WellFormed
import IxCC.Xv.Select.IsaTarget
import IxCC.X86.ExternBlob
import IxCC.X86.ExternStep
import IxCC.Fir.Syntax
import IxCC.Src.Syntax
import IxCC.Cfg.Rc.NatCells
import IxCC.Cfg.Rc.NatCells.Box
import IxCC.Rt.Layout
import Std.Data.HashMap

/-!
# Generic `@[extern_certified]` Lowering Pass (`IxCC.Xv.ExternLower`)

Clean, direct, function-level lowering pass over `Xv.VProgram` replacing the legacy
`IxmpMatch*` IR loop pattern matcher with an open, enum-free external-call mechanism:

- Resolves each `Xv.Func`'s origin `(Src.CId, Ixon.Address, List String)` from `Fir.Program`
  (decoding `Key.GKey.const`, `byName`, `spec`, and `worker` directly to recover both runtime
  parameters and compile-time specialized constants with zero IR pattern matching!).
- Queries the supplied open `X86.ExternTable` under `allowedMask` (derived from `IsaTarget`:
  `.base` → `0`, `.modern` → `0x1FF`, `.avx512` → `0xFFFFFF`), admitting only blobs passing
  `ExternBlob.wellFormed`, `X86.Stream.checkBlobSafe`, and the ISA feature mask.
- Emits a lightweight, 100% critical-edge-free, SSA-valid guard prefix checking the exact
  `Xv.ExternSpec` memory/uniqueness/disjointness/bounds preconditions, followed by
  `Xv.Inst.externCall extId args rets`; any guard failure falls straight through to the
  untouched pure Lean body (`fallback`).
- Supports `"direct"` lowering for arbitrary user `--extern-ffi <path.ixffi>` blobs and
  checked array-window adapters for the 10 certified `IxMP` multi-precision / NTT operations
  (16 Stage-1 proved blobs: 10 `--isa modern` + 6 `--isa avx512`).
-/

set_option autoImplicit false

namespace IxCC.Xv.ExternLower

open IxCC.Lir (VReg Label FunId)
open IxCC.Xv
open IxCC.X86

/-! ## ISA Feature Mask Helper -/

/-- Hardware ISA feature bitmask admitted by `isa? : Option Xv.Select.IsaTarget`. -/
def allowedIsaMask : Option Xv.Select.IsaTarget → UInt64
  | none | some .base => isaMaskBase
  | some .modern => isaMaskModern
  | some .avx512 => isaMaskAvx512

/-! ## Logical Parameter Resolution (`Key.GKey.spec` / `worker`) -/

/-- Resolved logical parameter of a `Fir.Fun` back at its root `Src.CId` declaration. -/
inductive ParamVal where
  /-- Runtime register in `xvFn.params`; `isRaw = true` iff `cellsLayout` keeps it raw. -/
  | reg (v : VReg) (isRaw : Bool)
  /-- Compile-time constant literal recovered from `Key.GKey.spec`. -/
  | lit (n : Nat)
  /-- Erased / dropped parameter (from `Key.GKey.worker` or `ArgKey` `.box`). -/
  | dead
  /-- Other specialized value not needed as a numeric/pointer operand. -/
  | other
  deriving Repr, Inhabited

/-- Extract a constant `Nat` from an `ArgKey` (unwrapping `UIntN`/`BitVec`/`Fin` single-field
wrapper constructors and recognizing `Bool.false`/`Bool.true` when `known` provides them). -/
def resolveArgKey (known : Lam.Known) (cur : List ParamVal) : Key.ArgKey → ParamVal
  | .hole i => cur.getD i .other
  | .lit n => .lit n
  | .con (.src c) [] =>
      if c == 0 then .dead
      else if known.boolFalse == some (.src c) then .lit 0
      else if known.boolTrue == some (.src c) then .lit 1
      else .other
  | .con (.src _) [inner] => resolveArgKey known cur inner
  | .con _ _ | .glob _ => .other

/-- Scatter kept parameters back into the full pre-worker parameter list using `keep`. -/
def scatterWorker : List Bool → List ParamVal → List ParamVal
  | [], _ => []
  | true :: bs, p :: ps => p :: scatterWorker bs ps
  | true :: bs, [] => .other :: scatterWorker bs []
  | false :: bs, ps => .dead :: scatterWorker bs ps

/-- Unwind `Key.GKey` (`const`, `byName`, `spec`, `worker`) back to the root `Src.CId` and its
full declaration-order logical parameter list. -/
def resolveKeyArgs (known : Lam.Known) :
    Key.GKey → List ParamVal → Option (Src.CId × List ParamVal)
  | .const cid _, cur => some (cid, cur)
  | .byName cid _, cur => some (cid, cur)
  | .worker inner keep, cur =>
      resolveKeyArgs known inner (scatterWorker keep cur)
  | .spec inner argKeys, cur =>
      resolveKeyArgs known inner (argKeys.map (resolveArgKey known cur))
  | _, _ => none

/-! ## Critical-Edge-Free SSA `Xv` Prefix Builder (`LowM`) -/

private def fallbackSentinel : Label := 0xFFFFFFFF

private def row (mn : X86.Mnemonic) (w : X86.Width) (form : X86.OpEn)
    (src : X86.Width := w) : X86.Op :=
  { mn, w, form, src }

private def opMovRM64 : X86.Op := row .mov .w64 .RM
private def opMovMR64 : X86.Op := row .mov .w64 .MR
private def opLea64 : X86.Op := row .lea .w64 .RM
private def opImul64 : X86.Op := row .imul .w64 .RM
private def opAnd64MI : X86.Op := row .and .w64 .MI
private def opShr64MI : X86.Op := row .shr .w64 .MI
private def opTest64MR : X86.Op := row .test .w64 .MR
private def opTest8MI : X86.Op := row .test .w8 .MI
private def opCmp64MR : X86.Op := row .cmp .w64 .MR
private def opCmp64MI : X86.Op := row .cmp .w64 .MI
private def opCmp64MI8 : X86.Op := row .cmp .w64 .MI8

private structure LowSt where
  nextReg : VReg
  blocks : Array (Block VReg) := #[]
  cur : Array (Inst VReg) := #[]
  hasFail : Bool := false

private abbrev LowM := StateM LowSt

private def freshReg : LowM VReg :=
  modifyGet fun s => (s.nextReg, { s with nextReg := s.nextReg + 1 })

private def emit (inst : Inst VReg) : LowM Unit :=
  modify fun s => { s with cur := s.cur.push inst }

private def emitZero : LowM VReg := do
  let r ← freshReg
  emit (.zero r)
  return r

private def emitMovImm (k : Word) : LowM VReg := do
  if k == 0 then
    emitZero
  else
    let r ← freshReg
    if k.toNat < 2 ^ 32 then
      emit (.op (row .mov .w32 .OI) [r] [.i (X86.ImmKind.imm32.norm k)])
    else if X86.ImmKind.imm32.norm k == k then
      emit (.op (row .mov .w64 .MI) [r] [.i k])
    else
      emit (.op (row .mov .w64 .OI) [r] [.i k])
    return r

private def emitLoad64 (base : VReg) (disp : Int32) : LowM VReg := do
  let r ← freshReg
  emit (.op opMovRM64 [r] [.m { base := some (.r base), disp }])
  return r

private def emitStore64 (base : VReg) (index : Option (VReg × X86.Scale))
    (disp : Int32) (val : VReg) : LowM Unit :=
  emit (.op opMovMR64 [] [.m { base := some (.r base), index, disp }, .r val])

private def emitLea (am : Amode VReg) : LowM VReg := do
  let r ← freshReg
  emit (.op opLea64 [r] [.m am])
  return r

private def emitAdd64 (a b : VReg) : LowM VReg :=
  emitLea { base := some (.r a), index := some (b, .one), disp := 0 }

private def emitAddImm (a : VReg) (d : Int32) : LowM VReg :=
  emitLea { base := some (.r a), disp := d }

private def emitScale2 (a : VReg) : LowM VReg :=
  emitLea { index := some (a, .two), disp := 0 }

private def emitScale3 (a : VReg) : LowM VReg :=
  emitLea { base := some (.r a), index := some (a, .two), disp := 0 }

private def emitScale4 (a : VReg) : LowM VReg :=
  emitLea { index := some (a, .four), disp := 0 }

private def emitMul64 (a b : VReg) : LowM VReg := do
  let r ← freshReg
  emit (.op opImul64 [r] [.r a, .r b])
  return r

private def emitShr64 (x : VReg) (k : UInt8) : LowM VReg := do
  let r ← freshReg
  emit (.op opShr64MI [r] [.r x, .i (X86.ImmKind.imm8.norm k.toUInt64)])
  return r

private def emitAndImm32 (x : VReg) (mask : Word) : LowM VReg := do
  let r ← freshReg
  emit (.op opAnd64MI [r] [.r x, .i (X86.ImmKind.imm32.norm mask)])
  return r

private def emitElemPtr (arr off : VReg) : LowM VReg :=
  emitLea { base := some (.r arr), index := some (off, .eight), disp := 24 }

private def emitElemPtr0 (arr : VReg) : LowM VReg :=
  emitLea { base := some (.r arr), disp := 24 }

/-- Close the current block with a `jcc` that jumps to a dedicated 1-edge cold trampoline to
`fallbackSentinel` when `failCond` holds, and falls through to the next fresh block otherwise.
Guarantees zero critical edges (`preds[tramp] = 1`, `preds[next] = 1`). -/
private def failIf (prod : X86.Op) (pargs : List (XArg VReg)) (failCond : X86.Condition) :
    LowM Unit := do
  let s ← get
  let curId := s.blocks.size
  let trampId := curId + 1
  let nextId := curId + 2
  let curBlk : Block VReg := {
    params := []
    body := s.cur
    term := .jcc prod pargs [] failCond { target := trampId } { target := nextId }
  }
  let trampBlk : Block VReg := {
    params := []
    body := #[]
    term := .jmp { target := fallbackSentinel }
    cold := true
  }
  set { s with blocks := (s.blocks.push curBlk).push trampBlk, cur := #[], hasFail := true }

private def guardZero (x : VReg) : LowM Unit :=
  failIf opTest64MR [.r x, .r x] .ne

private def guardNonZero (x : VReg) : LowM Unit :=
  failIf opTest64MR [.r x, .r x] .eq

private def guardEq (a b : VReg) : LowM Unit :=
  failIf opCmp64MR [.r a, .r b] .ne

private def guardNe (a b : VReg) : LowM Unit :=
  failIf opCmp64MR [.r a, .r b] .eq

private def guardLt (a b : VReg) : LowM Unit :=
  failIf opCmp64MR [.r a, .r b] .unsignedGe

private def guardLe (a b : VReg) : LowM Unit :=
  failIf opCmp64MR [.r a, .r b] .unsignedGt

private def guardGeImm8 (a : VReg) (k : UInt8) : LowM Unit :=
  failIf opCmp64MI8 [.r a, .i (X86.ImmKind.imm8.norm k.toUInt64)] .unsignedLt

private def guardEqImm8 (a : VReg) (k : UInt8) : LowM Unit :=
  failIf opCmp64MI8 [.r a, .i (X86.ImmKind.imm8.norm k.toUInt64)] .ne

private def guardEqImm32 (a : VReg) (k : Word) : LowM Unit :=
  failIf opCmp64MI [.r a, .i (X86.ImmKind.imm32.norm k)] .ne

private def guardLtPow2 (a : VReg) (bits : UInt8) : LowM Unit := do
  let hi ← emitShr64 a bits
  guardZero hi

/-- Object-kind tag for unboxed `Array UInt64` (`LimbArray`, `scan = 0`, `tag = 0x7F03`),
matching `Rt.Rc.Array.ArrayKind.limbs` / `X86.ELFRodata.tagLimbArray`. -/
private def limbArrayTagWord : Word := 0x7F03

/-- Guard `(p &&& 1) == 0 && p != 0` (non-empty heap array cell pointer). -/
private def guardArrayPtr (p : VReg) : LowM Unit := do
  failIf opTest8MI [.r p, .i (X86.ImmKind.imm8.norm 1)] .ne
  guardNonZero p

/-- Guard `p` is a uniquely-owned (`rc == 0`, `cls ≠ 0`, non-immortal) unboxed `Array UInt64`
(`LimbArray`: `scan == 0`, `tag == 0x7F03`) heap array cell and return `p.size` (`P0-1`).
Rejects boxed `Array Nat` (`scan = 0xFF`, `tag = 0x7F01`), `ByteArray` (`tag = 0x7F02`),
`Array UInt32/UInt16`, closures, constructors (`tag ≤ 0x7EFF`), and shared/immortal cells. -/
private def guardUniqueArray (p : VReg) : LowM VReg := do
  guardArrayPtr p
  let hdr ← emitLoad64 p 0
  let scan ← emitAndImm32 hdr 0xFF
  guardZero scan
  let clsShifted ← emitShr64 hdr 8
  let cls ← emitAndImm32 clsShifted 0xFF
  guardNonZero cls
  let tagAndRc ← emitShr64 hdr 16
  guardEqImm32 tagAndRc limbArrayTagWord
  emitLoad64 p 8

/-- Guard `p` is a non-empty unboxed `Array UInt64` (`LimbArray`: `scan == 0`, `tag == 0x7F03`)
array cell (mutable or immortal `.rodata`) and return `p.size` (`P0-1`). -/
private def guardReadArray (p : VReg) : LowM VReg := do
  guardArrayPtr p
  let hdr ← emitLoad64 p 0
  let scan ← emitAndImm32 hdr 0xFF
  guardZero scan
  let tagAndRc ← emitShr64 hdr 16
  let tag ← emitAndImm32 tagAndRc 0xFFFF
  guardEqImm32 tag limbArrayTagWord
  emitLoad64 p 8

/-- Guard `(dst ≠ src) ∨ (dOff + dLen ≤ sOff) ∨ (sOff + sLen ≤ dOff)` using 1-edge trampolines
into a shared `passJoin` block (zero critical edges, strict SSA dominance). -/
private def guardDisjointWindows (dst src dOff dLen sOff sLen : VReg) : LowM Unit := do
  let s0 ← get
  let b0 := s0.blocks.size
  let pass1 := b0 + 1
  let chk2 := b0 + 2
  let pass2 := b0 + 3
  let chk3 := b0 + 4
  let pass3 := b0 + 5
  let failT := b0 + 6
  let passJoin := b0 + 7
  -- Pre-allocate fresh VRegs for chk2 and chk3
  let dEnd := s0.nextReg
  let sEnd := s0.nextReg + 1
  let blk0 : Block VReg := {
    params := [], body := s0.cur
    term := .jcc opCmp64MR [.r dst, .r src] [] .ne { target := pass1 } { target := chk2 }
  }
  let blkPass1 : Block VReg := {
    params := [], body := #[], term := .jmp { target := passJoin }
  }
  let blkChk2 : Block VReg := {
    params := []
    body := #[.op opLea64 [dEnd] [.m { base := some (.r dOff), index := some (dLen, .one), disp := 0 }]]
    term := .jcc opCmp64MR [.r dEnd, .r sOff] [] .unsignedLe { target := pass2 } { target := chk3 }
  }
  let blkPass2 : Block VReg := {
    params := [], body := #[], term := .jmp { target := passJoin }
  }
  let blkChk3 : Block VReg := {
    params := []
    body := #[.op opLea64 [sEnd] [.m { base := some (.r sOff), index := some (sLen, .one), disp := 0 }]]
    term := .jcc opCmp64MR [.r sEnd, .r dOff] [] .unsignedLe { target := pass3 } { target := failT }
  }
  let blkPass3 : Block VReg := {
    params := [], body := #[], term := .jmp { target := passJoin }
  }
  let blkFail : Block VReg := {
    params := [], body := #[], term := .jmp { target := fallbackSentinel }, cold := true
  }
  set ({
    nextReg := s0.nextReg + 2
    blocks := s0.blocks ++ #[blk0, blkPass1, blkChk2, blkPass2, blkChk3, blkPass3, blkFail]
    cur := #[]
    hasFail := true
  } : LowSt)

/-- Guard `(dOff + dLen ≤ sOff) ∨ (sOff + sLen ≤ dOff)` within the same work array (zero
critical edges, strict SSA dominance). -/
private def guardSameArrDisjoint (dOff dLen sOff sLen : VReg) : LowM Unit := do
  let s0 ← get
  let b0 := s0.blocks.size
  let pass1 := b0 + 1
  let chk2 := b0 + 2
  let pass2 := b0 + 3
  let failT := b0 + 4
  let passJoin := b0 + 5
  let dEnd := s0.nextReg
  let sEnd := s0.nextReg + 1
  let blk0 : Block VReg := {
    params := []
    body := s0.cur.push (.op opLea64 [dEnd] [.m { base := some (.r dOff), index := some (dLen, .one), disp := 0 }])
    term := .jcc opCmp64MR [.r dEnd, .r sOff] [] .unsignedLe { target := pass1 } { target := chk2 }
  }
  let blkPass1 : Block VReg := {
    params := [], body := #[], term := .jmp { target := passJoin }
  }
  let blkChk2 : Block VReg := {
    params := []
    body := #[.op opLea64 [sEnd] [.m { base := some (.r sOff), index := some (sLen, .one), disp := 0 }]]
    term := .jcc opCmp64MR [.r sEnd, .r dOff] [] .unsignedLe { target := pass2 } { target := failT }
  }
  let blkPass2 : Block VReg := {
    params := [], body := #[], term := .jmp { target := passJoin }
  }
  let blkFail : Block VReg := {
    params := [], body := #[], term := .jmp { target := fallbackSentinel }, cold := true
  }
  set ({
    nextReg := s0.nextReg + 2
    blocks := s0.blocks ++ #[blk0, blkPass1, blkChk2, blkPass2, blkFail]
    cur := #[]
    hasFail := true
  } : LowSt)

/-! ## Extracting / Checking Logical Parameters -/

private def expectArray : ParamVal → Option VReg
  | .reg v _ => some v
  | _ => none

/-- Materialize an arbitrary 64-bit word parameter (`UInt64` or `UInt32`). -/
private def needWord64 : ParamVal → LowM (Option VReg)
  | .reg v true => return some v
  | .reg v false => do
      -- Tagged small Nat < 2^63: check odd tag bit 0, then untag
      failIf opTest8MI [.r v, .i (X86.ImmKind.imm8.norm 1)] .eq
      let r ← emitShr64 v 1
      return some r
  | .lit n =>
      if n < 2 ^ 64 then some <$> emitMovImm (UInt64.ofNat n)
      else return none
  | _ => return none

/-- Materialize a bounded `< 2^bits` `Nat` / `UInt32` index or length parameter. -/
private def needBoundedIndex (bits : UInt8) : ParamVal → LowM (Option VReg)
  | .reg v true => do
      guardLtPow2 v bits
      return some v
  | .reg v false => do
      failIf opTest8MI [.r v, .i (X86.ImmKind.imm8.norm 1)] .eq
      let r ← emitShr64 v 1
      guardLtPow2 r bits
      return some r
  | .lit n =>
      if n < 2 ^ bits.toNat then some <$> emitMovImm (UInt64.ofNat n)
      else return none
  | _ => return none

/-- Guard that a `UInt64` or `Nat` parameter equals `0` (emitting zero instructions when
statically `.lit 0`). Returns `false` if statically impossible. -/
private def needZero : ParamVal → LowM Bool
  | .lit 0 => return true
  | .lit _ => return false
  | .reg v true => do guardZero v; return true
  | .reg v false => do
      -- Tagged `Nat` 0 is immediate `(0 <<< 1) ||| 1 = 1`
      guardEqImm8 v 1
      return true
  | _ => return false

/-- Guard that a `Bool` parameter equals `Bool.false` (emitting zero instructions when
statically `.lit 0`). -/
private def needBoolFalse (boolFalseWord? : Option Word) : ParamVal → LowM Bool
  | .lit 0 => return true
  | .lit _ => return false
  | .reg v _ =>
      match boolFalseWord? with
      | none => return false
      | some w => do
          let bf ← emitMovImm w
          guardEq v bf
          return true
  | _ => return false

/-! ## Maximum `VReg` Scan & Original Block Shifting -/

private def maxRegList (acc : VReg) (rs : List VReg) : VReg :=
  rs.foldl max acc

private def maxRegFunc (f : Func VReg) : VReg := Id.run do
  let mut m := maxRegList 0 f.params
  for b in f.blocks do
    m := maxRegList m b.params
    for i in b.body do
      m := maxRegList (maxRegList m i.uses) i.defs
    m := maxRegList (maxRegList (maxRegList m b.term.uses) b.term.defs) b.term.edgeUses
  return m

private def shiftEdge (delta : Label) (e : Edge VReg) : Edge VReg :=
  { e with target := e.target + delta }

private def shiftTerm (delta : Label) : Term VReg → Term VReg
  | .jmp e => .jmp (shiftEdge delta e)
  | .jcc p pa ds c t f => .jcc p pa ds c (shiftEdge delta t) (shiftEdge delta f)
  | t => t

private def shiftBlock (delta : Label) (b : Block VReg) : Block VReg :=
  { b with term := shiftTerm delta b.term }

private def patchSentinelEdge (fb : Label) (e : Edge VReg) : Edge VReg :=
  if e.target == fallbackSentinel then { e with target := fb } else e

private def patchSentinelTerm (fb : Label) : Term VReg → Term VReg
  | .jmp e => .jmp (patchSentinelEdge fb e)
  | .jcc p pa ds c t f => .jcc p pa ds c (patchSentinelEdge fb t) (patchSentinelEdge fb f)
  | t => t

private def finishFunc (fn : Func VReg) (retVals : List VReg) (st : LowSt) : Func VReg :=
  let finalBlk : Block VReg := { params := [], body := st.cur, term := .ret retVals }
  let prefixBlocks := st.blocks.push finalBlk
  if !st.hasFail then
    { fn with blocks := prefixBlocks }
  else
    let fb := prefixBlocks.size
    let patchedPrefix := prefixBlocks.map fun b => { b with term := patchSentinelTerm fb b.term }
    let shiftedOrig := fn.blocks.map (shiftBlock fb)
    { fn with blocks := patchedPrefix ++ shiftedOrig }

/-! ## Per-Adapter Lowerings -/

/-- Helper: finalize `LowM` returning `some (finishFunc fn [retReg] st)` or `none`. -/
private def runBuilder (fn : Func VReg) (m : LowM (Option (List VReg))) : Option (Func VReg) :=
  let init : LowSt := { nextReg := maxRegFunc fn + 1 }
  let (res, st) := m.run init
  res.map fun rets => finishFunc fn rets st

/-- Generic `"direct"` adapter for arbitrary user `--extern-ffi` blobs: invokes
`Inst.externCall extId fn.params rets` directly when `stackParamWords == 0` and
arity / result count match. -/
private def lowerDirect (fn : Func VReg) (extId : Nat) (blob : ExternBlob) :
    Option (Func VReg) :=
  if blob.abi.stackParamWords != 0 || fn.params.length != blob.arity ||
      fn.results != blob.results || fn.results > 2 then
    none
  else
    runBuilder fn do
      let mut rets : List VReg := []
      for _ in [0:fn.results] do
        let r ← freshReg
        rets := rets ++ [r]
      emit (.externCall extId fn.params rets)
      return some rets

/-- `add_n` / `sub_n` adapter for `addNLoop`/`subNLoop` (12 params), `addN`/`subN` (11 params),
and `addWFastFuel`/`subWFastFuel` (11 params, single work array `w`). -/
private def lowerAddSub (fn : Func VReg) (extId : Nat) (declName : String)
    (args : List ParamVal) (boolFalseWord? : Option Word) : Option (Func VReg) :=
  if fn.results != 1 then none
  else if declName == "IxMP.Mpn.addNLoop" || declName == "IxMP.Mpn.subNLoop" then
    match args with
    | [pDst, pDOff, pA, pAOff, pB, pBOff, pN, _, _, _, pI, pC] =>
      match expectArray pDst, expectArray pA, expectArray pB with
      | some dst, some a, some b =>
        runBuilder fn do
          unless ← needZero pI do return none
          unless ← needZero pC do return none
          let some dOff ← needBoundedIndex 30 pDOff | return none
          let some aOff ← needBoundedIndex 30 pAOff | return none
          let some bOff ← needBoundedIndex 30 pBOff | return none
          let some n ← needBoundedIndex 30 pN | return none
          guardNonZero n
          let dstSz ← guardUniqueArray dst
          let aSz ← guardReadArray a
          let bSz ← guardReadArray b
          let dEnd ← emitAdd64 dOff n
          guardLt dEnd dstSz
          let aEnd ← emitAdd64 aOff n
          guardLe aEnd aSz
          let bEnd ← emitAdd64 bOff n
          guardLe bEnd bSz
          let dLen ← emitAddImm n 1
          guardDisjointWindows dst a dOff dLen aOff n
          guardDisjointWindows dst b dOff dLen bOff n
          let dstPtr ← emitElemPtr dst dOff
          let aPtr ← emitElemPtr a aOff
          let bPtr ← emitElemPtr b bOff
          let carry ← freshReg
          emit (.externCall extId [dstPtr, aPtr, bPtr, n] [carry])
          emitStore64 dstPtr (some (n, .eight)) 0 carry
          return some [dst]
      | _, _, _ => none
    | _ => none
  else if declName == "IxMP.Mpn.addN" || declName == "IxMP.Mpn.subN" then
    match args with
    | [pDst, pDOff, pA, pAOff, pB, pBOff, pN, pCin, _, _, _] =>
      match expectArray pDst, expectArray pA, expectArray pB with
      | some dst, some a, some b =>
        runBuilder fn do
          unless ← needBoolFalse boolFalseWord? pCin do return none
          let some dOff ← needBoundedIndex 30 pDOff | return none
          let some aOff ← needBoundedIndex 30 pAOff | return none
          let some bOff ← needBoundedIndex 30 pBOff | return none
          let some n ← needBoundedIndex 30 pN | return none
          guardNonZero n
          let dstSz ← guardUniqueArray dst
          let aSz ← guardReadArray a
          let bSz ← guardReadArray b
          let dEnd ← emitAdd64 dOff n
          guardLt dEnd dstSz
          let aEnd ← emitAdd64 aOff n
          guardLe aEnd aSz
          let bEnd ← emitAdd64 bOff n
          guardLe bEnd bSz
          let dLen ← emitAddImm n 1
          guardDisjointWindows dst a dOff dLen aOff n
          guardDisjointWindows dst b dOff dLen bOff n
          let dstPtr ← emitElemPtr dst dOff
          let aPtr ← emitElemPtr a aOff
          let bPtr ← emitElemPtr b bOff
          let carry ← freshReg
          emit (.externCall extId [dstPtr, aPtr, bPtr, n] [carry])
          emitStore64 dstPtr (some (n, .eight)) 0 carry
          return some [dst]
      | _, _, _ => none
    | _ => none
  else if declName == "IxMP.Mpn.addWFastFuel" || declName == "IxMP.Mpn.subWFastFuel" then
    match args with
    | [pW, pD, pA, pB, pN, _, _, _, pI, pC, pRem] =>
      match expectArray pW with
      | some w =>
        runBuilder fn do
          unless ← needZero pI do return none
          unless ← needZero pC do return none
          let some dOff ← needBoundedIndex 30 pD | return none
          let some aOff ← needBoundedIndex 30 pA | return none
          let some bOff ← needBoundedIndex 30 pB | return none
          let some n ← needBoundedIndex 30 pN | return none
          let some rem ← needBoundedIndex 30 pRem | return none
          guardEq rem n
          guardNonZero n
          let wSz ← guardUniqueArray w
          let dEnd ← emitAdd64 dOff n
          guardLt dEnd wSz
          let aEnd ← emitAdd64 aOff n
          guardLe aEnd wSz
          let bEnd ← emitAdd64 bOff n
          guardLe bEnd wSz
          let dLen ← emitAddImm n 1
          guardSameArrDisjoint dOff dLen aOff n
          guardSameArrDisjoint dOff dLen bOff n
          let dstPtr ← emitElemPtr w dOff
          let aPtr ← emitElemPtr w aOff
          let bPtr ← emitElemPtr w bOff
          let carry ← freshReg
          emit (.externCall extId [dstPtr, aPtr, bPtr, n] [carry])
          emitStore64 dstPtr (some (n, .eight)) 0 carry
          return some [w]
      | none => none
    | _ => none
  else none

/-- `addmul1` adapter for `IxMP.Mpn.addMulRowFastU32` (11 params) and
`IxMP.Mpn.addMulRowWFastU32` (10 params, single work array). -/
private def lowerAddMul1 (fn : Func VReg) (extId : Nat) (declName : String)
    (args : List ParamVal) : Option (Func VReg) :=
  if fn.results != 1 then none
  else if declName == "IxMP.Mpn.addMulRowFastU32" then
    match args with
    | [pDst, pA, pJ, pI, pM, pC, pRem, _, _, _, _] =>
      match expectArray pDst, expectArray pA with
      | some dst, some a =>
        runBuilder fn do
          unless ← needZero pC do return none
          let some j ← needBoundedIndex 30 pJ | return none
          let some i ← needBoundedIndex 30 pI | return none
          let some m ← needWord64 pM | return none
          let some rem ← needBoundedIndex 30 pRem | return none
          guardNonZero rem
          let dstSz ← guardUniqueArray dst
          let aSz ← guardReadArray a
          let dEnd ← emitAdd64 j rem
          guardLt dEnd dstSz
          let aEnd ← emitAdd64 i rem
          guardLe aEnd aSz
          let dLen ← emitAddImm rem 1
          guardDisjointWindows dst a j dLen i rem
          let dstPtr ← emitElemPtr dst j
          let aPtr ← emitElemPtr a i
          let carry ← freshReg
          emit (.externCall extId [dstPtr, aPtr, rem, m] [carry])
          emitStore64 dstPtr (some (rem, .eight)) 0 carry
          return some [dst]
      | _, _ => none
    | _ => none
  else if declName == "IxMP.Mpn.addMulRowWFastU32" then
    match args with
    | [pW, pD, pA, pM, pC, pRem, _, _, _, _] =>
      match expectArray pW with
      | some w =>
        runBuilder fn do
          unless ← needZero pC do return none
          let some dOff ← needBoundedIndex 30 pD | return none
          let some aOff ← needBoundedIndex 30 pA | return none
          let some m ← needWord64 pM | return none
          let some rem ← needBoundedIndex 30 pRem | return none
          guardNonZero rem
          let wSz ← guardUniqueArray w
          let dEnd ← emitAdd64 dOff rem
          guardLt dEnd wSz
          let aEnd ← emitAdd64 aOff rem
          guardLe aEnd wSz
          let dLen ← emitAddImm rem 1
          guardSameArrDisjoint dOff dLen aOff rem
          let dstPtr ← emitElemPtr w dOff
          let aPtr ← emitElemPtr w aOff
          let carry ← freshReg
          emit (.externCall extId [dstPtr, aPtr, rem, m] [carry])
          emitStore64 dstPtr (some (rem, .eight)) 0 carry
          return some [w]
      | none => none
    | _ => none
  else none

/-- `addmul2` adapter for `IxMP.Mpn.addMul2RowFastU32` (13 params) and
`IxMP.Mpn.addMul2RowWFast2U32` (12 params, single work array with `n = 2 * pairs`). -/
private def lowerAddMul2 (fn : Func VReg) (extId : Nat) (declName : String)
    (args : List ParamVal) : Option (Func VReg) :=
  if fn.results != 1 then none
  else if declName == "IxMP.Mpn.addMul2RowFastU32" then
    match args with
    | [pDst, pA, pJ, pI, pM0, pM1, pC0, pC1, pRem, _, _, _, _] =>
      match expectArray pDst, expectArray pA with
      | some dst, some a =>
        runBuilder fn do
          unless ← needZero pC0 do return none
          unless ← needZero pC1 do return none
          let some j ← needBoundedIndex 30 pJ | return none
          let some i ← needBoundedIndex 30 pI | return none
          let some m0 ← needWord64 pM0 | return none
          let some m1 ← needWord64 pM1 | return none
          let some rem ← needBoundedIndex 30 pRem | return none
          guardNonZero rem
          let dstSz ← guardUniqueArray dst
          let aSz ← guardReadArray a
          let dEnd0 ← emitAdd64 j rem
          let dEnd1 ← emitAddImm dEnd0 1
          guardLt dEnd1 dstSz
          let aEnd ← emitAdd64 i rem
          guardLe aEnd aSz
          let dLen ← emitAddImm rem 2
          guardDisjointWindows dst a j dLen i rem
          let dstPtr ← emitElemPtr dst j
          let aPtr ← emitElemPtr a i
          let carry1 ← freshReg
          emit (.externCall extId [dstPtr, aPtr, rem, m0, m1] [carry1])
          return some [dst]
      | _, _ => none
    | _ => none
  else if declName == "IxMP.Mpn.addMul2RowWFast2U32" then
    match args with
    | [pW, pD, pA, pM0, pM1, pC0, pC1, pPairs, _, _, _, _] =>
      match expectArray pW with
      | some w =>
        runBuilder fn do
          unless ← needZero pC0 do return none
          unless ← needZero pC1 do return none
          let some dOff ← needBoundedIndex 30 pD | return none
          let some aOff ← needBoundedIndex 30 pA | return none
          let some m0 ← needWord64 pM0 | return none
          let some m1 ← needWord64 pM1 | return none
          let some pairs ← needBoundedIndex 29 pPairs | return none
          guardNonZero pairs
          let n ← emitScale2 pairs
          let wSz ← guardUniqueArray w
          let dEnd0 ← emitAdd64 dOff n
          let dEnd1 ← emitAddImm dEnd0 1
          guardLt dEnd1 wSz
          let aEnd ← emitAdd64 aOff n
          guardLe aEnd wSz
          let dLen ← emitAddImm n 2
          guardSameArrDisjoint dOff dLen aOff n
          let dstPtr ← emitElemPtr w dOff
          let aPtr ← emitElemPtr w aOff
          let carry1 ← freshReg
          emit (.externCall extId [dstPtr, aPtr, n, m0, m1] [carry1])
          return some [w]
      | none => none
    | _ => none
  else none

/-- `pointwise_mul` adapter for `pointwiseMulQLoopU32` (9 params) & `pointwiseMulQLoop` (8 params). -/
private def lowerPointwiseMul (fn : Func VReg) (extId : Nat) (args : List ParamVal) :
    Option (Func VReg) :=
  if fn.results != 1 then none
  else
    let unpacked? := match args with
      | [pQ, pQInv, pB1, pB2, pI, pRem, _, _, _] => some (pQ, pQInv, pB1, pB2, pI, pRem)
      | [pQ, pQInv, pB1, pB2, pI, pRem, _, _] => some (pQ, pQInv, pB1, pB2, pI, pRem)
      | _ => none
    match unpacked? with
    | none => none
    | some (pQ, pQInv, pB1, pB2, pI, pRem) =>
      match expectArray pB1, expectArray pB2 with
      | some b1, some b2 =>
        runBuilder fn do
          let some q ← needWord64 pQ | return none
          let some qInv ← needWord64 pQInv | return none
          let some i ← needBoundedIndex 30 pI | return none
          let some rem ← needBoundedIndex 30 pRem | return none
          guardNonZero rem
          guardNe b1 b2
          let sz1 ← guardUniqueArray b1
          let sz2 ← guardReadArray b2
          let endIdx ← emitAdd64 i rem
          guardLe endIdx sz1
          guardLe endIdx sz2
          let p1 ← emitElemPtr b1 i
          let p2 ← emitElemPtr b2 i
          emit (.externCall extId [p1, p2, rem, q, qInv] [])
          return some [b1]
      | _, _ => none

/-- `pointwise_sqr` adapter for `pointwiseSqrQLoopU32` (7 params) & `pointwiseSqrQLoop` (6 params). -/
private def lowerPointwiseSqr (fn : Func VReg) (extId : Nat) (args : List ParamVal) :
    Option (Func VReg) :=
  if fn.results != 1 then none
  else
    let unpacked? := match args with
      | [pQ, pQInv, pBuf, pI, pRem, _, _] => some (pQ, pQInv, pBuf, pI, pRem)
      | [pQ, pQInv, pBuf, pI, pRem, _] => some (pQ, pQInv, pBuf, pI, pRem)
      | _ => none
    match unpacked? with
    | none => none
    | some (pQ, pQInv, pBuf, pI, pRem) =>
      match expectArray pBuf with
      | some buf =>
        runBuilder fn do
          let some q ← needWord64 pQ | return none
          let some qInv ← needWord64 pQInv | return none
          let some i ← needBoundedIndex 30 pI | return none
          let some rem ← needBoundedIndex 30 pRem | return none
          guardNonZero rem
          let sz ← guardUniqueArray buf
          let endIdx ← emitAdd64 i rem
          guardLe endIdx sz
          let ptr ← emitElemPtr buf i
          emit (.externCall extId [ptr, rem, q, qInv] [])
          return some [buf]
      | none => none

/-- `dif_last2` / `dit_first2` adapter for `*U32` (9 params) & non-`U32` (8 params). -/
private def lowerLastFirst2 (fn : Func VReg) (extId : Nat) (args : List ParamVal) :
    Option (Func VReg) :=
  if fn.results != 1 then none
  else
    let unpacked? := match args with
      | [pQ, pQ2, pJ, pJq, pBuf, pOff, pRem, _, _] => some (pQ, pQ2, pJ, pJq, pBuf, pOff, pRem)
      | [pQ, pQ2, pJ, pJq, pBuf, pOff, pRem, _] => some (pQ, pQ2, pJ, pJq, pBuf, pOff, pRem)
      | _ => none
    match unpacked? with
    | none => none
    | some (pQ, pQ2, pJ, pJq, pBuf, pOff, pRem) =>
      match expectArray pBuf with
      | some buf =>
        runBuilder fn do
          let some q ← needWord64 pQ | return none
          let some q2 ← needWord64 pQ2 | return none
          let some jw ← needWord64 pJ | return none
          let some jq ← needWord64 pJq | return none
          let some off ← needBoundedIndex 30 pOff | return none
          let some rem ← needBoundedIndex 29 pRem | return none
          guardNonZero rem
          guardNonZero q2
          let sz ← guardUniqueArray buf
          let rem4 ← emitScale4 rem
          let endIdx ← emitAdd64 off rem4
          guardLe endIdx sz
          let ptr ← emitElemPtr buf off
          emit (.externCall extId [ptr, rem, q, q2, jw, jq] [])
          return some [buf]
      | none => none

/-- `dif_r4` adapter for `difFwdR4InnerU32` (16 params) & `difFwdR4Inner` (14 params). -/
private def lowerDifR4 (fn : Func VReg) (extId : Nat) (args : List ParamVal) :
    Option (Func VReg) :=
  if fn.results != 1 then none
  else
    let unpacked? := match args with
      | [pQ, pQ2, pJ, pJq, pBuf, pPows, pM, pJ0, pIdx, pStep2, pRem, _, _, _, _, _] =>
          some (pQ, pQ2, pJ, pJq, pBuf, pPows, pM, pJ0, pIdx, pStep2, pRem)
      | [pQ, pQ2, pJ, pJq, pBuf, pPows, pM, pJ0, pIdx, pStep2, pRem, _, _, _] =>
          some (pQ, pQ2, pJ, pJq, pBuf, pPows, pM, pJ0, pIdx, pStep2, pRem)
      | _ => none
    match unpacked? with
    | none => none
    | some (pQ, pQ2, pJ, pJq, pBuf, pPows, pM, pJ0, pIdx, pStep2, pRem) =>
      match expectArray pBuf, expectArray pPows with
      | some buf, some pows =>
        runBuilder fn do
          let some q ← needWord64 pQ | return none
          let some q2 ← needWord64 pQ2 | return none
          let some jw ← needWord64 pJ | return none
          let some jq ← needWord64 pJq | return none
          let some m ← needBoundedIndex 29 pM | return none
          let some j0 ← needBoundedIndex 29 pJ0 | return none
          let some idx ← needBoundedIndex 29 pIdx | return none
          let some step2 ← needBoundedIndex 29 pStep2 | return none
          let some rem ← needBoundedIndex 29 pRem | return none
          guardNonZero m
          guardNonZero rem
          guardLe rem m
          guardGeImm8 step2 2
          guardNonZero q2
          guardNe buf pows
          let bufSz ← guardUniqueArray buf
          let powsSz ← guardReadArray pows
          let m3 ← emitScale3 m
          let bEnd0 ← emitAdd64 j0 m3
          let bEnd ← emitAdd64 bEnd0 rem
          guardLe bEnd bufSz
          let prod ← emitMul64 rem step2
          guardLtPow2 prod 29
          let idxEnd ← emitAdd64 idx prod
          guardLtPow2 idxEnd 29
          let pEnd ← emitScale3 idxEnd
          guardLe pEnd powsSz
          let bPtr ← emitElemPtr buf j0
          let pPtr ← emitElemPtr0 pows
          let z0 ← emitZero
          let z1 ← emitZero
          emit (.externCall extId [bPtr, pPtr, m, idx, rem, z0, z1, q, q2, jw, jq, step2] [])
          return some [buf]
      | _, _ => none

/-- `dit_r4` adapter for `ditInvR4InnerU32` (18 params) & `ditInvR4Inner` (15 params). -/
private def lowerDitR4 (fn : Func VReg) (extId : Nat) (args : List ParamVal) :
    Option (Func VReg) :=
  if fn.results != 1 then none
  else
    let unpacked? := match args with
      | [pQ, pQ2, pIJ, pIJq, pBuf, pPows, pTwoN, pM, pJ0, pIdx, pStep2, pRem, _, _, _, _, _, _] =>
          some (pQ, pQ2, pIJ, pIJq, pBuf, pPows, pTwoN, pM, pJ0, pIdx, pStep2, pRem)
      | [pQ, pQ2, pIJ, pIJq, pBuf, pPows, pTwoN, pM, pJ0, pIdx, pStep2, pRem, _, _, _] =>
          some (pQ, pQ2, pIJ, pIJq, pBuf, pPows, pTwoN, pM, pJ0, pIdx, pStep2, pRem)
      | _ => none
    match unpacked? with
    | none => none
    | some (pQ, pQ2, pIJ, pIJq, pBuf, pPows, pTwoN, pM, pJ0, pIdx, pStep2, pRem) =>
      match expectArray pBuf, expectArray pPows with
      | some buf, some pows =>
        runBuilder fn do
          let some q ← needWord64 pQ | return none
          let some q2 ← needWord64 pQ2 | return none
          let some ijw ← needWord64 pIJ | return none
          let some ijq ← needWord64 pIJq | return none
          let some twoN ← needBoundedIndex 30 pTwoN | return none
          let some m ← needBoundedIndex 29 pM | return none
          let some j0 ← needBoundedIndex 29 pJ0 | return none
          let some idx ← needBoundedIndex 29 pIdx | return none
          let some step2 ← needBoundedIndex 29 pStep2 | return none
          let some rem ← needBoundedIndex 29 pRem | return none
          guardNonZero m
          guardNonZero rem
          guardLe rem m
          guardGeImm8 idx 2
          guardGeImm8 step2 1
          guardNonZero q2
          guardNe buf pows
          let bufSz ← guardUniqueArray buf
          let powsSz ← guardReadArray pows
          let m3 ← emitScale3 m
          let bEnd0 ← emitAdd64 j0 m3
          let bEnd ← emitAdd64 bEnd0 rem
          guardLe bEnd bufSz
          guardLe twoN powsSz
          let prod ← emitMul64 rem step2
          guardLtPow2 prod 29
          let idxEnd ← emitAdd64 idx prod
          guardLtPow2 idxEnd 29
          let pEnd ← emitScale3 idxEnd
          guardLe pEnd twoN
          let bPtr ← emitElemPtr buf j0
          let pPtr ← emitElemPtr0 pows
          let z0 ← emitZero
          let z1 ← emitZero
          emit (.externCall extId [bPtr, pPtr, m, idx, rem, z0, z1, q, q2, ijw, ijq, step2, twoN] [])
          return some [buf]
      | _, _ => none

/-! ## Top-Level `Xv.VProgram` Extern Lowering Pass -/

/-- Build an `Ixon.Address → List String` inverse lookup table from a `Src.AutoHints.extractNamedMap`
result (sorted deterministically so lookup order is independent of `HashMap` iteration). -/
def invertNamedMap (namedMap : Std.HashMap String Ixon.Address) :
    Std.HashMap Ixon.Address (List String) :=
  let raw := namedMap.fold (init := Std.HashMap.emptyWithCapacity namedMap.size) fun acc nm addr =>
    let cur := acc.getD addr []
    if cur.contains nm then acc else acc.insert addr (nm :: cur)
  raw.fold (init := Std.HashMap.emptyWithCapacity raw.size) fun acc addr nms =>
    acc.insert addr (nms.mergeSort (· ≤ ·))

/-- Compute the `Bool.false` tagged immediate word for `fir`, if `Bool.false` is in `fir.ctors`. -/
private def boolFalseWordOf (fir : Fir.Program) : Option Word :=
  fir.known.boolFalse.bind fun k =>
    if fir.known.natZero == some k || fir.known.natSucc == some k then none
    else (Fir.CtorInfo.ofKey fir.ctors k).bind fun c =>
      if c.tag ≤ Rt.maxTag then some (Rt.ctor0Word c.tag) else none

/-- Find the highest-specificity pre-validated `ExternEntry` matching `addr` (strict 64-byte
`B2M16` `specConstAddr` content-address equality) or — ONLY when `allowNameMatch = true`
(explicit opt-in ungrounded/dev mode) — any name in `declNames`.
Callers must supply entries already filtered by `allowedMask`, `wellFormed`, and
`X86.Stream.checkBlobSafe`. Uses strict bitmask subset dominance
`(prev &&& cur) == prev && prev != cur` (`P0-1` + `P2-10`). -/
def findBestEntry (validEntries : Array ExternEntry)
    (addr : Ixon.Address) (declNames : List String)
    (allowNameMatch : Bool := false) : Option (ExternEntry × String) := Id.run do
  let mut best : Option (ExternEntry × String) := none
  for i in [0:validEntries.size] do
    let e := validEntries[i]!
    let addrMatch := match e.specConstAddr with
      | some a => a.size == 64 && a == addr.hash
      | none => false
    let matchedName? : Option String :=
      if allowNameMatch then
        declNames.find? fun nm => e.declNames.contains nm
      else none
    if addrMatch || matchedName?.isSome then
      let chosenName :=
        if allowNameMatch then matchedName?.getD (declNames.headD e.blob.symbolName)
        else e.declNames.headD e.blob.symbolName
      match best with
      | none => best := some (e, chosenName)
      | some (prev, _) =>
          let prevMask := prev.blob.abi.isaFeatureMask
          let curMask := e.blob.abi.isaFeatureMask
          if (prevMask &&& curMask) == prevMask && prevMask != curMask then
            best := some (e, chosenName)
  return best

/-- Intern `blob` into `externs` (deduplicating identical blobs), returning `(id, externs')`. -/
private def internBlob (externs : Array ExternBlob) (blob : ExternBlob) :
    Nat × Array ExternBlob :=
  match externs.findIdx? (· == blob) with
  | some id => (id, externs)
  | none => (externs.size, externs.push blob)

/-- **Run `@[extern_certified]` lowering on `xv`**.
Returns `xv` unchanged when `externTable.isEmpty`, when `externTable` has duplicate keys,
or when no eligible function matches.
Every rewritten function is self-checked with `Xv.Func.checkShape` and `Xv.Func.checkSsa`
(failing closed back to the pure Lean body on any unexpected shape mismatch).

**SECURITY (`P0-1`):** `allowNameMatch` defaults to `false`: on ALL grounded Mode `0x03`/`0x04`
compilation and verification routes, ONLY 64-byte `B2M16` `specConstAddr` content-address
matching is permitted, completely ignoring unauthenticated `env.metadata` (`addrNames`). -/
def run (isa? : Option Xv.Select.IsaTarget) (externTable : ExternTable)
    (src : Src.Program) (fir : Fir.Program) (gcMap : Array (Option Lir.FunId))
    (addrNames : Std.HashMap Ixon.Address (List String)) (xv : VProgram)
    (allowNameMatch : Bool := false) : VProgram := Id.run do
  if externTable.isEmpty || !externTable.noDuplicateKeys then
    return xv
  let allowedMask := allowedIsaMask isa?
  let validEntries := externTable.entries.filter fun e =>
    (allowNameMatch || match e.specConstAddr with | some a => a.size == 64 | none => false) &&
    (e.blob.abi.isaFeatureMask &&& (~~~allowedMask)) == 0 &&
    e.blob.wellFormed &&
    X86.Stream.checkBlobSafe e.blob
  if validEntries.isEmpty then
    return xv
  -- Build inverse map: compacted Xv FunId → pre-GC Fir.FunId
  let mut xvToFir : Std.HashMap FunId Fir.FunId := {}
  for fid in [0:min fir.size gcMap.size] do
    if let some newFid := gcMap[fid]! then
      xvToFir := xvToFir.insert newFid fid
  -- Compute exact raw-word layout matching `Cfg.Rc.NatCells.lowerFunctions`
  let L := Cfg.Rc.ArrayNative.verifiedArrLayoutCells fir
  let W := Cfg.Rc.NatCells.Box.wordDefs fir L
  let C := Cfg.Rc.NatCells.cellsLayout W L
  let bfWord? := boolFalseWordOf fir
  let mut funcs := xv.funcs
  let mut externs := xv.externs
  for fi in [0:funcs.size] do
    if let some fid := xvToFir[fi]? then
      if let some fd := fir.fun? fid then
        let fn := funcs[fi]!
        if fn.params.length == fd.params.length then
          let rawVars := C.vars.getD fid .leaf
          let curParams : List ParamVal := (fn.params.zip fd.params).map fun (vreg, (fvar, _)) =>
            .reg vreg ((rawVars.get? fvar).isSome)
          if let some (cid, logicalArgs) := resolveKeyArgs fir.known fd.key curParams then
            if let some entry := src.entry? cid then
              let declNames := if allowNameMatch then addrNames.getD entry.addr [] else []
              if let some (extEntry, matchedName) :=
                  findBestEntry validEntries entry.addr declNames allowNameMatch then
                let (extId, externs') := internBlob externs extEntry.blob
                let lowered? : Option (Func VReg) :=
                  match extEntry.adapterTag with
                  | "direct" => lowerDirect fn extId extEntry.blob
                  | "add_n" | "sub_n" => lowerAddSub fn extId matchedName logicalArgs bfWord?
                  | "addmul1" => lowerAddMul1 fn extId matchedName logicalArgs
                  | "addmul2" => lowerAddMul2 fn extId matchedName logicalArgs
                  | "pointwise_mul" => lowerPointwiseMul fn extId logicalArgs
                  | "pointwise_sqr" => lowerPointwiseSqr fn extId logicalArgs
                  | "dif_last2" | "dit_first2" => lowerLastFirst2 fn extId logicalArgs
                  | "dif_r4" => lowerDifR4 fn extId logicalArgs
                  | "dit_r4" => lowerDitR4 fn extId logicalArgs
                  | _ => none
                if let some fn' := lowered? then
                  let candProg : VProgram := { funcs := funcs.set! fi fn', main := xv.main, externs := externs' }
                  match Func.checkShape candProg fi fn', Func.checkSsa fi fn' with
                  | .ok (), .ok () =>
                      funcs := funcs.set! fi fn'
                      externs := externs'
                  | _, _ => pure ()
  return { xv with funcs, externs }

/-- Soundness lemma (`P0-1`): with default `allowNameMatch := false` (grounded mode),
`Xv.ExternLower.run` is completely independent of unauthenticated `env.metadata` `addrNames`. -/
theorem run_grounded_ignores_addrNames (isa? : Option Xv.Select.IsaTarget)
    (externTable : ExternTable) (src : Src.Program) (fir : Fir.Program)
    (gcMap : Array (Option Lir.FunId))
    (addrNames₁ addrNames₂ : Std.HashMap Ixon.Address (List String)) (xv : VProgram) :
    run isa? externTable src fir gcMap addrNames₁ xv false =
    run isa? externTable src fir gcMap addrNames₂ xv false := by
  simp [run]

end IxCC.Xv.ExternLower
