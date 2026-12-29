import IxOS.DevCompiler.Abi
import IxOS.DevCompiler.X86Emit
import IxOS.DevCompiler.IxonDecode

/-!
# `IxOS.DevCompiler.UnitCompile` — Pure-`Init` Zero-`NatLib` Per-Ixon-Definition Native Compiler

Compiles ONE self-contained Ixon v6 constant (`.defn`, `.muts`, `.recr`, `.cPrj`, `.quot`,
`.axio`) at a concrete universe-zero profile `univZeroProf` into a relocatable `.ixobj`
(`"IXDO"\x01`) in a single linear pass — ZERO whole-program analysis, ZERO `NatLib`,
ZERO indirect calls (100% D20 compliant!).

## Runtime & Calling Convention (Exact `IxCC` / `IxOS` Uniform ABI)
- `r15` = `ctx` (never clobbered; bump at `[r15-40]`, limit at `[r15-32]`, fuel at `[r15-16]`).
- `rbp` = frame pointer; 16-byte aligned stack before every `call`.
- Uniform SysV arguments: `arg 0..5` in `rdi, rsi, rdx, rcx, r8, r9`, `arg 6+` on stack.
- Return value in `rax` (64-bit uniform `Word`: odd `2n+1` immediate or 8-aligned heap ptr).
- Self-tail-recursion lowers to O(1)-stack in-place loop (`jmp tailLoopLbl`).
- `ite`/`dite`/`cond`/`Bool.and`/`Bool.or`/`Option.getD`/`casesOn`/`Nat.casesOn` lower
  inline as direct conditional branches (zero closures, 100% lazy!).
- Nested lambdas & partial applications share one uniform position-independent closure cell
  (`tag = 0x7F10`, `fnId`, `arity`, `nCap`, `captured...`) dispatched via a link-time
  D20 binary-search `ixdev_dispatch` (ZERO `call *%reg`).
-/

set_option autoImplicit false

namespace IxOS.DevCompiler.UnitCompile

open IxOS.Fs
open IxOS.FsAbi
open IxOS.FsCore
open IxOS.DevCompiler.Abi
open IxOS.DevCompiler.X86Emit
open IxOS.DevCompiler.IxonDecode

/-! ## 1. Compilation State & Helper Data Structures -/

/-- Runtime location of a de Bruijn variable in the current function frame. -/
inductive VarLoc where
  | erased
  | slot     (idx : UInt64) -- `[rbp - 8 * (idx + 1)]`
  | stackArg (off : UInt64) -- `[rbp + off]` (formal param >= 6)

/-- A lambda lifted out of an expression body to be compiled as a local `.ixobj` entry. -/
structure PendingLam where
  entryIdx    : UInt64
  labelId     : UInt64
  capCount    : UInt64
  lamBinders  : List Bool     -- `true` = erased binder, `false` = kept binder
  outerMap    : List (UInt64 × UInt64) -- `(outerDbIdx, capSlotIdx)`
  body        : CExpr

/-- Metadata for a member of a `.muts` block. -/
structure MutMemberInfo where
  mutIdx      : UInt64
  entryIdx    : UInt64
  labelId     : UInt64
  arity       : UInt64
  totalParams : UInt64
  paramMask   : UInt64

/-- Mutable accumulator threaded purely through single-unit compilation. -/
structure UnitState where
  asm         : AsmBuf
  rodataRev   : List UInt8 -- reversed rodata bytes
  rodataLen   : UInt64
  entriesRev  : List UnitEntry
  nextEntry   : UInt64
  pendingLams : List PendingLam
  -- Per-function frame state:
  nextSlot    : UInt64
  maxSlot     : UInt64
  curMutIdx   : Option UInt64 -- `some i` when compiling `muts[i]` for self-tail-call loop
  selfRefIdx? : Option UInt64 -- `some rIdx` when compiling an `.eq_def` for self-tail-call loop
  curArity    : UInt64
  tailLoopLbl : UInt64
  -- Read-only unit context:
  flags       : UInt64
  selfProf    : UInt64
  calleeSigs  : List CalleeSig
  blobs       : List UnitBlob
  mutMembers  : List MutMemberInfo

private def slotDisp (slotIdx : UInt64) : UInt64 :=
  (0 : UInt64) - (8 * (slotIdx + 1))

private def argRegOf (i : UInt64) : UInt64 :=
  if u64Eq i 0 then rRDI
  else if u64Eq i 1 then rRSI
  else if u64Eq i 2 then rRDX
  else if u64Eq i 3 then rRCX
  else if u64Eq i 4 then rR8
  else rR9

private def allocSlot (st : UnitState) : UInt64 × UnitState :=
  let s := st.nextSlot
  let ns := s + 1
  let ms := if u64LtFull st.maxSlot ns then ns else st.maxSlot
  (s, { st with nextSlot := ns, maxSlot := ms })

private def allocNSlotsGo (n : UInt64) (acc : List UInt64) (st : UnitState) :
    List UInt64 × UnitState :=
  match _h : n.toNat with
  | 0 => (revAcc [] acc, st)
  | _ + 1 =>
    let (s, st1) := allocSlot st
    allocNSlotsGo (n - 1) (s :: acc) st1
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

private def restoreSlotWater (st : UnitState) (saved : UInt64) : UnitState :=
  { st with nextSlot := saved }

private def getCalleeSig (st : UnitState) (refIdx : UInt64) : CalleeSig :=
  match nthOpt st.calleeSigs refIdx with
  | some s => s
  | none => erasedSig

private def findBlobBytes (refIdx : UInt64) : List UnitBlob → Option (List UInt8)
  | [] => none
  | b :: rest => if u64Eq b.refIdx refIdx then some b.bytes else findBlobBytes refIdx rest

private def findMutMember (mutIdx : UInt64) : List MutMemberInfo → Option MutMemberInfo
  | [] => none
  | m :: rest => if u64Eq m.mutIdx mutIdx then some m else findMutMember mutIdx rest

private def lookupVarLoc : List VarLoc → UInt64 → VarLoc
  | [], _ => .erased
  | v :: rest, i => if u64Eq i 0 then v else lookupVarLoc rest (i - 1)

private def emitLoadVar (a : AsmBuf) (dst : UInt64) : VarLoc → AsmBuf
  | .erased => movImm64 a dst 1
  | .slot s => load64 a dst rRBP (slotDisp s)
  | .stackArg off => load64 a dst rRBP off

private def emitLoadSlot (a : AsmBuf) (dst slot : UInt64) : AsmBuf :=
  load64 a dst rRBP (slotDisp slot)

private def emitStoreSlot (a : AsmBuf) (slot src : UInt64) : AsmBuf :=
  store64 a rRBP (slotDisp slot) src

/-! ## 2. Immortal `.rodata` Literal Builders (`BigNat` `0x7F03` & `String` `0x7F02`) -/

private def pushRodataBytesGo (rev : List UInt8) (len : UInt64) : List UInt8 → List UInt8 × UInt64
  | [] => (rev, len)
  | b :: rest => pushRodataBytesGo (b :: rev) (len + 1) rest

private def padRodata8 (st : UnitState) : UnitState :=
  let rem := st.rodataLen &&& 7
  if u64Eq rem 0 then st
  else
    let need := 8 - rem
    let zeros := repeatByteU64 0 need []
    let (r1, l1) := pushRodataBytesGo st.rodataRev st.rodataLen zeros
    { st with rodataRev := r1, rodataLen := l1 }

private def appendRodata (st : UnitState) (bs : List UInt8) : UInt64 × UnitState :=
  let st0 := padRodata8 st
  let off := st0.rodataLen
  let (r1, l1) := pushRodataBytesGo st0.rodataRev st0.rodataLen bs
  (off, { st0 with rodataRev := r1, rodataLen := l1 })

/-- Decode little-endian unsigned bytes of a `.nat` blob; returns `some w` if `< 2^63`. -/
private def decodeSmallNatGo (shift acc : UInt64) : List UInt8 → Option UInt64
  | [] =>
    if u64Eq (acc >>> 63) 0 then some acc else none
  | b :: rest =>
    if u64LtFull shift 64 then
      let acc1 := acc ||| (b.toUInt64 <<< shift)
      decodeSmallNatGo (shift + 8) acc1 rest
    else
      if u8Eq b 0 then decodeSmallNatGo shift acc rest else none

private def stripTrailingZeroBytes (bs : List UInt8) : List UInt8 :=
  let rec go : List UInt8 → List UInt8
    | [] => []
    | 0 :: rest => go rest
    | xs => revAcc [] xs
  go (revAcc [] bs)

private def packLimbs8Go (fuel : UInt64) (bs : List UInt8) (acc : List UInt8) (nLimbs : UInt64) :
    UInt64 × List UInt8 :=
  match _h : fuel.toNat with
  | 0 => (nLimbs, revAcc [] acc)
  | _ + 1 =>
    match bs with
    | [] => (nLimbs, revAcc [] acc)
    | b0 :: r0 =>
      let (b1, r1) := match r0 with | x :: t => (x, t) | [] => (0, [])
      let (b2, r2) := match r1 with | x :: t => (x, t) | [] => (0, [])
      let (b3, r3) := match r2 with | x :: t => (x, t) | [] => (0, [])
      let (b4, r4) := match r3 with | x :: t => (x, t) | [] => (0, [])
      let (b5, r5) := match r4 with | x :: t => (x, t) | [] => (0, [])
      let (b6, r6) := match r5 with | x :: t => (x, t) | [] => (0, [])
      let (b7, r7) := match r6 with | x :: t => (x, t) | [] => (0, [])
      packLimbs8Go (fuel - 1) r7 (b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: acc) (nLimbs + 1)
termination_by fuel.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Emit a `.nat` literal into `rax`: odd immediate `(n << 1) | 1` if `< 2^63`, else
immortal `BigNat` limb cell (`tag = 0x7F03`) in `.rodata`. -/
private def emitNatBlob (st : UnitState) (blobRefIdx : UInt64) : UnitState :=
  let bs := (findBlobBytes blobRefIdx st.blobs).getD []
  match decodeSmallNatGo 0 0 bs with
  | some n =>
    let w := (n <<< 1) ||| 1
    { st with asm := movImm64 st.asm rRAX w }
  | none =>
    let trimmed := stripTrailingZeroBytes bs
    let (nLimbs, limbBytes) := packLimbs8Go (listLenU64 trimmed + 1) trimmed [] 0
    -- Immortal `LimbArray` header: `scan = 0, cls = 0, tag = 0x7F03, rc = 0x80000000`
    let hdr : UInt64 := 0x800000007F030000
    let cell := listApp (encU64LE hdr) (listApp (encU64LE nLimbs) (listApp (encU64LE nLimbs) limbBytes))
    let (off, st1) := appendRodata st cell
    { st1 with asm := leaRodata st1.asm rRAX off }

/-- Emit a `.str` literal into `rax` as an immortal `0x7F02` UTF-8 `ByteArray` cell in `.rodata`. -/
private def emitStrBlob (st : UnitState) (blobRefIdx : UInt64) : UnitState :=
  let bs := (findBlobBytes blobRefIdx st.blobs).getD []
  let sz := listLenU64 bs
  let hdr : UInt64 := 0x800000007F020000
  let cell := listApp (encU64LE hdr) (listApp (encU64LE sz) (listApp (encU64LE sz) bs))
  let (off, st1) := appendRodata st cell
  { st1 with asm := leaRodata st1.asm rRAX off }

/-! ## 3. Inline Bump Allocator Fast Path & Closure PAP Allocation -/

/-- Emit inline bump allocation of `totalBytes` (multiple of 8) with 64-bit `headerWord`
into `rax`, falling back to `rtAllocSlow(rdi = totalBytes, rsi = headerWord)` on OOM / `--ixos-slab`. -/
private def emitAllocCell (st : UnitState) (totalBytes headerWord : UInt64) : UnitState :=
  let (slowLbl, a0) := st.asm.freshLabel
  let (doneLbl, a1) := a0.freshLabel
  -- `rax = bump = [r15 - 40]`, `rdx = rax + totalBytes`, `cmp rdx, [r15 - 32]`, `ja slow`
  let a2 := load64 a1 rRAX rR15 ((0 : UInt64) - 40)
  let a3 := leaDisp a2 rRDX rRAX totalBytes
  let a4 := load64 a3 rRCX rR15 ((0 : UInt64) - 32)
  let a5 := cmpReg a4 rRDX rRCX
  let a6 := jccLabel a5 ccA slowLbl
  let a7 := store64 a6 rR15 ((0 : UInt64) - 40) rRDX
  let a8 := movImm64 a7 rRCX headerWord
  let a9 := store64 a8 rRAX 0 rRCX
  let a10 := jmpLabel a9 doneLbl
  -- Slow path: `rtAllocSlow(totalBytes, headerWord)`
  let a11 := a10.bindLabel slowLbl
  let a12 := movImm64 a11 rRDI totalBytes
  let a13 := movImm64 a12 rRSI headerWord
  let a14 := callRt a13 rtAllocSlow
  let a15 := a14.bindLabel doneLbl
  { st with asm := a15 }

/-- Store evaluated field slots `[s0, s1, ...]` into `[rax + baseOff + 8*i]`. -/
private def storeSlotsToCellGo (a : AsmBuf) (baseOff : UInt64) : List UInt64 → AsmBuf
  | [] => a
  | s :: rest =>
    let a1 := emitLoadSlot a rRCX s
    let a2 := store64 a1 rRAX baseOff rRCX
    storeSlotsToCellGo a2 (baseOff + 8) rest

/-- Allocate a `k`-field constructor cell (`cidx`, immortal header) and populate its fields from `slots`. -/
private def emitCtorAlloc (st : UnitState) (cidx : UInt64) (slots : List UInt64) : UnitState :=
  let k := listLenU64 slots
  if u64Eq k 0 then
    { st with asm := movImm64 st.asm rRAX ((cidx <<< 1) ||| 1) }
  else
    let totalBytes := 8 * (1 + k)
    -- `immortalHeader k cidx`: `scan = k, cls = 0, tag = cidx, rc = 0x80000000`
    let hdr : UInt64 := (k &&& (0xFF : UInt64)) ||| ((cidx &&& (0xFFFF : UInt64)) <<< 16) ||| (0x8000000000000000 : UInt64)
    let st1 := emitAllocCell st totalBytes hdr
    { st1 with asm := storeSlotsToCellGo st1.asm 8 slots }

/-- Allocate a uniform PAP / lifted-lambda closure cell (`tag = 0x7F10, scan = 0xFE`)!
Layout: `[+0]=hdr, [+8]=fnId, [+16]=arity, [+24]=nCap, [+32..]=capSlots`. -/
private def emitPapAlloc (st : UnitState) (isLocal : Bool) (targetIdx calleeProf arity : UInt64)
    (capSlots : List UInt64) : UnitState :=
  let nCap := listLenU64 capSlots
  let totalBytes := 8 * (4 + nCap)
  let hdr : UInt64 := 0x800000007F1000FE
  let st1 := emitAllocCell st totalBytes hdr
  let a1 :=
    if isLocal then movLocalFnId st1.asm rRCX targetIdx
    else movFnIdRef st1.asm rRCX targetIdx calleeProf
  let a2 := store64 a1 rRAX 8 rRCX
  let a3 := movImm64 a2 rRCX arity
  let a4 := store64 a3 rRAX 16 rRCX
  let a5 := movImm64 a4 rRCX nCap
  let a6 := store64 a5 rRAX 24 rRCX
  let a7 := storeSlotsToCellGo a6 32 capSlots
  { st1 with asm := a7 }

/-! ## 4. Free-Variable Collection for Local Lambda Lifting -/

private def insertU64Unique (x : UInt64) : List UInt64 → List UInt64
  | [] => [x]
  | y :: rest => if u64Eq x y then y :: rest else y :: insertU64Unique x rest

private def collectFreeVarsGo (fuel depth : UInt64) (env : List VarLoc) (e : CExpr)
    (acc : List UInt64) : List UInt64 :=
  match _h : fuel.toNat with
  | 0 => acc
  | _ + 1 =>
    match e with
    | .var i =>
      if u64LtFull i depth then acc
      else
        let outerIdx := i - depth
        match lookupVarLoc env outerIdx with
        | .erased => acc
        | .slot _ | .stackArg _ => insertU64Unique outerIdx acc
    | .app f a =>
      let acc1 := collectFreeVarsGo (fuel - 1) depth env f acc
      collectFreeVarsGo (fuel - 1) depth env a acc1
    | .lam _ body =>
      collectFreeVarsGo (fuel - 1) (depth + 1) env body acc
    | .letE _ val body =>
      let acc1 := collectFreeVarsGo (fuel - 1) depth env val acc
      collectFreeVarsGo (fuel - 1) (depth + 1) env body acc1
    | .prj _ _ inner =>
      collectFreeVarsGo (fuel - 1) depth env inner acc
    | _ => acc
termination_by fuel.toNat
decreasing_by all_goals exact u64_sub_one_lt (by omega)

private def peelLamsGo (acc : List Bool) : CExpr → List Bool × CExpr
  | .lam er body => peelLamsGo (er :: acc) body
  | other => (revAcc [] acc, other)

private def countKeptBools : List Bool → UInt64
  | [] => 0
  | b :: rest => (if b then 0 else 1) + countKeptBools rest

private def buildOuterMapGo (slotIdx : UInt64) : List UInt64 → List (UInt64 × UInt64)
  | [] => []
  | oIdx :: rest => (oIdx, slotIdx) :: buildOuterMapGo (slotIdx + 1) rest

private def findCapLoc (idx : UInt64) : List (UInt64 × UInt64) → VarLoc
  | [] => .erased
  | (o, s) :: r =>
    if u64Eq o idx then
      if u64LtFull s 6 then .slot s else .stackArg (16 + 8 * (s - 6))
    else findCapLoc idx r

private def buildCapEnv (outerMap : List (UInt64 × UInt64)) (rem idx : UInt64) : List VarLoc :=
  match _h : rem.toNat with
  | 0 => []
  | _ + 1 => findCapLoc idx outerMap :: buildCapEnv outerMap (rem - 1) (idx + 1)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

private def maxU64List (acc : UInt64) : List UInt64 → UInt64
  | [] => acc
  | x :: rest => maxU64List (if u64LtFull acc x then x else acc) rest

private def buildLamOuterEnv (outerMap : List (UInt64 × UInt64)) : List VarLoc :=
  match outerMap with
  | [] => []
  | _ :: _ =>
    let maxIdx := maxU64List 0 (outerMap.map Prod.fst)
    if u64LtFull maxIdx 4096 then buildCapEnv outerMap (maxIdx + 1) 0 else []

/-! ## 5. Spine Collection, Argument Filtering & SysV Call Emission -/

private def collectSpineGo (acc : List CExpr) : CExpr → CExpr × List CExpr
  | .app f a => collectSpineGo (a :: acc) f
  | head => (head, acc)

private def isParamKept (mask idx : UInt64) : Bool :=
  if u64LtFull idx 64 then !u64Eq ((mask >>> idx) &&& 1) 0 else true

private def isErasedArg (st : UnitState) (env : List VarLoc) (e : CExpr) : Bool :=
  match e with
  | .erased => true
  | .var db => match lookupVarLoc env db with | .erased => true | _ => false
  | .ref rIdx _ => u64Eq (getCalleeSig st rIdx).kind sigKindErased
  | .app _ _ =>
    match (collectSpineGo [] e).1 with
    | .ref rIdx _ => u64Eq (getCalleeSig st rIdx).kind sigKindErased
    | .var db => match lookupVarLoc env db with | .erased => true | _ => false
    | .erased => true
    | _ => false
  | _ => false

private def filterArgsByMaskGo (st : UnitState) (env : List VarLoc)
    (mask totalParams idx : UInt64) (acc : List CExpr) : List CExpr → List CExpr
  | [] => revAcc [] acc
  | a :: rest =>
    let keep :=
      if u64LtFull idx totalParams then isParamKept mask idx
      else !isErasedArg st env a
    let acc1 := if keep then a :: acc else acc
    filterArgsByMaskGo st env mask totalParams (idx + 1) acc1 rest

private def dropCExprU64 (n : UInt64) : List CExpr → List CExpr
  | xs =>
    match _h : n.toNat with
    | 0 => xs
    | _ + 1 =>
      match xs with
      | [] => []
      | _ :: rest => dropCExprU64 (n - 1) rest
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

private def takeCExprU64Go (n : UInt64) (acc : List CExpr) (xs : List CExpr) :
    List CExpr × List CExpr :=
  match _h : n.toNat with
  | 0 => (revAcc [] acc, xs)
  | _ + 1 =>
    match xs with
    | [] => (revAcc [] acc, [])
    | a :: rest => takeCExprU64Go (n - 1) (a :: acc) rest
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Load up to 6 arg slots into SysV `rdi, rsi, rdx, rcx, r8, r9`, pushing extra args `6+`
in reverse onto the stack with 16-byte stack alignment; returns `(asm', stackBytesToPop)`. -/
private def emitLoadCallArgs (a : AsmBuf) (argSlots : List UInt64) : AsmBuf × UInt64 :=
  let n := listLenU64 argSlots
  let extra := if u64LtFull 6 n then n - 6 else 0
  let pad := if !u64Eq (extra &&& 1) 0 then (1 : UInt64) else 0
  let stackBytes := (extra + pad) * 8
  let a0 := if !u64Eq pad 0 then subImm a rRSP 8 else a
  -- Push extra args `n-1 .. 6` in reverse
  let rec dropSlots (k : UInt64) (xs : List UInt64) : List UInt64 :=
    match _h : k.toNat with
    | 0 => xs
    | _ + 1 => match xs with | [] => [] | _ :: r => dropSlots (k - 1) r
  termination_by k.toNat
  decreasing_by exact u64_sub_one_lt (by omega)
  let extraRev := revAcc [] (dropSlots 6 argSlots)
  let rec pushExtra (ab : AsmBuf) : List UInt64 → AsmBuf
    | [] => ab
    | s :: r =>
      let ab1 := emitLoadSlot ab rRAX s
      pushExtra (pushReg ab1 rRAX) r
  let a1 := pushExtra a0 extraRev
  let rec loadRegs (ab : AsmBuf) (i : UInt64) : List UInt64 → AsmBuf
    | [] => ab
    | s :: r =>
      if u64LtFull i 6 then
        loadRegs (emitLoadSlot ab (argRegOf i) s) (i + 1) r
      else ab
  (loadRegs a1 0 argSlots, stackBytes)

/-- Apply dynamic closure in `clsSlot` to already-evaluated argument slots `remSlots`. -/
private def emitApplyChain (st : UnitState) (clsSlot : UInt64) (remSlots : List UInt64) :
    UnitState :=
  match remSlots with
  | [] => { st with asm := emitLoadSlot st.asm rRAX clsSlot }
  | [s0] =>
    let a1 := emitLoadSlot st.asm rRDI clsSlot
    let a2 := emitLoadSlot a1 rRSI s0
    { st with asm := callRt a2 rtApply1 }
  | [s0, s1] =>
    let a1 := emitLoadSlot st.asm rRDI clsSlot
    let a2 := emitLoadSlot a1 rRSI s0
    let a3 := emitLoadSlot a2 rRDX s1
    { st with asm := callRt a3 rtApply2 }
  | [s0, s1, s2] =>
    let a1 := emitLoadSlot st.asm rRDI clsSlot
    let a2 := emitLoadSlot a1 rRSI s0
    let a3 := emitLoadSlot a2 rRDX s1
    let a4 := emitLoadSlot a3 rRCX s2
    { st with asm := callRt a4 rtApply3 }
  | [s0, s1, s2, s3] =>
    let a1 := emitLoadSlot st.asm rRDI clsSlot
    let a2 := emitLoadSlot a1 rRSI s0
    let a3 := emitLoadSlot a2 rRDX s1
    let a4 := emitLoadSlot a3 rRCX s2
    let a5 := emitLoadSlot a4 rR8 s3
    { st with asm := callRt a5 rtApply4 }
  | s0 :: s1 :: s2 :: s3 :: rest =>
    let a1 := emitLoadSlot st.asm rRDI clsSlot
    let a2 := emitLoadSlot a1 rRSI s0
    let a3 := emitLoadSlot a2 rRDX s1
    let a4 := emitLoadSlot a3 rRCX s2
    let a5 := emitLoadSlot a4 rR8 s3
    let a6 := callRt a5 rtApply4
    let a7 := emitStoreSlot a6 clsSlot rRAX
    emitApplyChain { st with asm := a7 } clsSlot rest

/-! ## 6. Expression Code Generator (`compileExprGo`) -/

private def pushManySlots (env : List VarLoc) : List UInt64 → List VarLoc
  | [] => env
  | s :: rest => pushManySlots (.slot s :: env) rest

private def peelNBindersBind (fuel : UInt64) (env : List VarLoc) (fieldSlots : List UInt64)
    (e : CExpr) : List VarLoc × List UInt64 × CExpr :=
  match _h : fuel.toNat with
  | 0 => (env, fieldSlots, e)
  | _ + 1 =>
    match e with
    | .lam true body => peelNBindersBind (fuel - 1) (.erased :: env) fieldSlots body
    | .lam false body =>
      match fieldSlots with
      | s :: rest => peelNBindersBind (fuel - 1) (.slot s :: env) rest body
      | [] => (env, [], .lam false body)
    | other => (env, fieldSlots, other)
termination_by fuel.toNat
decreasing_by all_goals exact u64_sub_one_lt (by omega)

private def isErasedCExpr : CExpr → Bool
  | .erased => true
  | _ => false

private def countKeptBefore (mask i acc : UInt64) : UInt64 :=
  match _hk : i.toNat with
  | 0 => acc
  | _ + 1 =>
    let idx := i - 1
    let add := if isParamKept mask idx then (1 : UInt64) else 0
    countKeptBefore mask idx (acc + add)
termination_by i.toNat
decreasing_by exact u64_sub_one_lt (by omega)

private def pushErasedEnv (ev : List VarLoc) : List Bool → List VarLoc
  | [] => ev
  | _ :: r => pushErasedEnv (.erased :: ev) r

private def evalCapsGo (env : List VarLoc) (os : List UInt64) (acc : List UInt64)
    (cur : UnitState) : List UInt64 × UnitState :=
  match os with
  | [] => (revAcc [] acc, cur)
  | o :: r =>
    let (sl, cur1) := allocSlot cur
    let a1 := emitLoadVar cur1.asm rRAX (lookupVarLoc env o)
    let a2 := emitStoreSlot a1 sl rRAX
    evalCapsGo env r (sl :: acc) { cur1 with asm := a2 }

private def unpackSlotsGo (ab : AsmBuf) (fi : UInt64) : List UInt64 → AsmBuf
  | [] => ab
  | fs :: fr =>
    let ab1 := load64 ab rRAX rR10 (8 + 8 * fi)
    unpackSlotsGo (emitStoreSlot ab1 fs rRAX) (fi + 1) fr

private def copyToParamSlots (ab : AsmBuf) (pi : UInt64) : List UInt64 → AsmBuf
  | [] => ab
  | s :: sr =>
    let ab1 := emitLoadSlot ab rRAX s
    copyToParamSlots (emitStoreSlot ab1 pi rRAX) (pi + 1) sr

private def keepNonErased (st : UnitState) (env : List VarLoc) : List CExpr → List CExpr
  | [] => []
  | a :: r =>
    if isErasedArg st env a then keepNonErased st env r
    else a :: keepNonErased st env r

private def compilePrjPost (st1 : UnitState) (indRefIdx fieldIdx : UInt64) : UnitState :=
  let sig := getCalleeSig st1 indRefIdx
  let isUnboxed := !u64Eq (sig.aux0 &&& 1) 0
  let isArray   := !u64Eq (sig.aux0 &&& 8) 0
  let isBytes   := !u64Eq (sig.aux0 &&& 16) 0
  let isStr     := !u64Eq (sig.aux0 &&& 32) 0
  if isArray then
    { st1 with asm := callRt (movReg st1.asm rRDI rRAX) rtArrToList }
  else if isBytes then
    { st1 with asm := callRt (movReg st1.asm rRDI rRAX) rtBytesData }
  else if isStr then
    { st1 with asm := callRt (movReg st1.asm rRDI rRAX) rtStrToByteArray }
  else if isUnboxed then st1
  else
    let keptIdx := countKeptBefore sig.paramMask fieldIdx 0
    { st1 with asm := load64 st1.asm rRAX rRAX (8 + 8 * keptIdx) }

private def compileRefBare (st : UnitState) (refIdx calleeProf : UInt64) : UnitState :=
  let sig := getCalleeSig st refIdx
  if u64Eq sig.kind sigKindErased then
    { st with asm := movImm64 st.asm rRAX 1 }
  else if u64Eq sig.kind sigKindCtor then
    if u64Eq sig.arity 0 then
      { st with asm := movImm64 st.asm rRAX ((sig.aux0 <<< 1) ||| 1) }
    else
      emitPapAlloc st false refIdx calleeProf sig.arity []
  else if u64Eq sig.kind sigKindPrim then
    if u64Eq sig.arity 0 then
      { st with asm := callRt st.asm sig.aux0 }
    else
      emitPapAlloc st false refIdx calleeProf sig.arity []
  else if u64Eq sig.kind sigKindFn || u64Eq sig.kind sigKindRecr || u64Eq sig.kind sigKindLazy then
    if u64Eq sig.arity 0 then
      { st with asm := callRef st.asm refIdx calleeProf }
    else
      emitPapAlloc st false refIdx calleeProf sig.arity []
  else
    { st with asm := movImm64 st.asm rRAX 1 }

private def compileRecurBare (st : UnitState) (mutIdx calleeProf : UInt64) : UnitState :=
  match findMutMember mutIdx st.mutMembers with
  | none => { st with asm := movImm64 st.asm rRAX 1 }
  | some m =>
    if u64Eq m.arity 0 then
      { st with asm := callLocalLabel st.asm m.labelId }
    else
      emitPapAlloc st true m.entryIdx calleeProf m.arity []

/-- Compile a list of argument expressions left-to-right into fresh local stack slots. -/
private def compileExprListWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (env : List VarLoc) (es : List CExpr) (acc : List UInt64) (st : UnitState) :
    List UInt64 × UnitState :=
  match es with
  | [] => (revAcc [] acc, st)
  | arg :: rest =>
    let st1 := go false env arg st
    let (sl, st2) := allocSlot st1
    let st3 := { st2 with asm := emitStoreSlot st2.asm sl rRAX }
    compileExprListWith go env rest (sl :: acc) st3

/-- Apply any trailing over-saturated arguments to the closure currently in `rax`. -/
private def compileApplyExtraWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (env : List VarLoc) (extraArgs : List CExpr) (st : UnitState) : UnitState :=
  match extraArgs with
  | [] => st
  | _ :: _ =>
    let (clsSl, stA) := allocSlot st
    let stB := { stA with asm := emitStoreSlot stA.asm clsSl rRAX }
    let (remSlots, stC) := compileExprListWith go env extraArgs [] stB
    emitApplyChain stC clsSl remSlots

/-- Compile a direct beta-redex `(λ x₀ ... => body) arg₀ ...` without allocating closures. -/
private def compileBetaWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (inTail : Bool) (argEnv curEnv : List VarLoc)
    (hd : CExpr) (as_ : List CExpr) (st : UnitState) : UnitState :=
  match hd, as_ with
  | .lam true bd, _ :: rest =>
    compileBetaWith go inTail argEnv (.erased :: curEnv) bd rest st
  | .lam false bd, arg :: rest =>
    let st1 := go false argEnv arg st
    let (sl, st2) := allocSlot st1
    let st3 := { st2 with asm := emitStoreSlot st2.asm sl rRAX }
    compileBetaWith go inTail argEnv (.slot sl :: curEnv) bd rest st3
  | remHead, [] =>
    go inTail curEnv remHead st
  | remHead, remArgs =>
    let st1 := go false curEnv remHead st
    compileApplyExtraWith go argEnv remArgs st1

/-- Compile a single branch arm for `ite`/`dite`/`cond`/`Bool.dcond`. -/
private def compileCondArmWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (armTail diteBeta : Bool) (env : List VarLoc) (armE : CExpr) (cur : UnitState) : UnitState :=
  if diteBeta then
    match armE with
    | .lam _ body => go armTail (.erased :: env) body cur
    | _ =>
      let c1 := go false env armE cur
      let (cs, c2) := allocSlot c1
      let c3 := { c2 with asm := emitStoreSlot c2.asm cs rRAX }
      let a_ := movImm64 (emitLoadSlot c3.asm rRDI cs) rRSI 1
      { c3 with asm := callRt a_ rtApply1 }
  else
    go armTail env armE cur

/-- Compile lazy conditional (`ite`/`dite`/`cond`/`Bool.dcond`). -/
private def compileCondBranchWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (inTail diteBeta : Bool) (env : List VarLoc)
    (condExpr thenExpr elseExpr : CExpr) (extraArgs : List CExpr) (st : UnitState) : UnitState :=
  let st1 := go false env condExpr st
  let (elseLbl, a0) := st1.asm.freshLabel
  let (endLbl, a1) := a0.freshLabel
  let a2 := cmpImm a1 rRAX 3
  let a3 := jccLabel a2 ccNE elseLbl
  let armTail := inTail && extraArgs.isEmpty
  let stT := compileCondArmWith go armTail diteBeta env thenExpr { st1 with asm := a3 }
  let a4 := (jmpLabel stT.asm endLbl).bindLabel elseLbl
  let stE := compileCondArmWith go armTail diteBeta env elseExpr { stT with asm := a4 }
  let stDone := { stE with asm := stE.asm.bindLabel endLbl }
  compileApplyExtraWith go env extraArgs stDone

/-- Compile short-circuit `Bool.and` (`shortOnTrue = false`) or `Bool.or` (`shortOnTrue = true`). -/
private def compileBoolShortWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (inTail shortOnTrue : Bool) (env : List VarLoc)
    (aE bE : CExpr) (rest : List CExpr) (st : UnitState) : UnitState :=
  let st1 := go false env aE st
  let (endLbl, a0) := st1.asm.freshLabel
  let a1 := cmpImm a0 rRAX 3
  let cc := if shortOnTrue then ccE else ccNE
  let a2 := jccLabel a1 cc endLbl
  let st2 := go (inTail && rest.isEmpty) env bE { st1 with asm := a2 }
  let stDone := { st2 with asm := st2.asm.bindLabel endLbl }
  compileApplyExtraWith go env rest stDone

/-- Compile lazy `Option.getD`. -/
private def compileOptionGetDWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (inTail : Bool) (env : List VarLoc)
    (optE dfltE : CExpr) (rest : List CExpr) (st : UnitState) : UnitState :=
  let st1 := go false env optE st
  let (noneLbl, a0) := st1.asm.freshLabel
  let (endLbl, a1) := a0.freshLabel
  let a2 := cmpImm a1 rRAX 1
  let a3 := jccLabel a2 ccE noneLbl
  let a4 := load64 a3 rRAX rRAX 8
  let a5 := (jmpLabel a4 endLbl).bindLabel noneLbl
  let st2 := go (inTail && rest.isEmpty) env dfltE { st1 with asm := a5 }
  let stDone := { st2 with asm := st2.asm.bindLabel endLbl }
  compileApplyExtraWith go env rest stDone

/-- Compile lazy `Nat.casesOn`. -/
private def compileNatCasesWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (inTail : Bool) (env : List VarLoc)
    (tE zE sE : CExpr) (rest : List CExpr) (st : UnitState) : UnitState :=
  let st1 := go false env tE st
  let (majSl, st2) := allocSlot st1
  let st3 := { st2 with asm := emitStoreSlot st2.asm majSl rRAX }
  let (succLbl, a0) := st3.asm.freshLabel
  let (endLbl, a1) := a0.freshLabel
  let a2 := cmpImm a1 rRAX 1
  let a3 := jccLabel a2 ccNE succLbl
  let armTail := inTail && rest.isEmpty
  let stZ := go armTail env zE { st3 with asm := a3 }
  let a4 := (jmpLabel stZ.asm endLbl).bindLabel succLbl
  let a5 := emitLoadSlot a4 rRDI majSl
  let a6 := callRt a5 rtNatPred
  let (nSl, st4) := allocSlot { stZ with asm := a6 }
  let st5 := { st4 with asm := emitStoreSlot st4.asm nSl rRAX }
  let (armEnv, remF, armBody) := peelNBindersBind 16 env [nSl] sE
  let stS :=
    if remF.isEmpty then
      go armTail armEnv armBody st5
    else
      let c1 := go false env sE st5
      let (cs, c2) := allocSlot c1
      let c3 := { c2 with asm := emitStoreSlot c2.asm cs rRAX }
      emitApplyChain c3 cs [nSl]
  let stDone := { stS with asm := stS.asm.bindLabel endLbl }
  compileApplyExtraWith go env rest stDone

/-- Compile one minor arm of a general `T.casesOn`. -/
private def compileMinorArmWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (armTail : Bool) (env : List VarLoc)
    (extraMeta : List UInt8) (majSl indMode cidx : UInt64) (minorE : CExpr)
    (cur : UnitState) : UnitState :=
  let nKeptFields := match nthOpt extraMeta cidx with
    | some b => b.toUInt64
    | none => 0
  let (fSlots, cur1) := allocNSlotsGo nKeptFields [] cur
  let cur2 :=
    if u64Eq nKeptFields 0 then cur1
    else if !u64Eq indMode 0 && u64Eq nKeptFields 1 then
      match fSlots with
      | [fs0] =>
        let aLoad := emitLoadSlot cur1.asm rRDI majSl
        let aConv :=
          if u64Eq indMode 1 then movReg aLoad rRAX rRDI
          else if u64Eq indMode 2 then callRt aLoad rtArrToList
          else if u64Eq indMode 3 then callRt aLoad rtBytesData
          else callRt aLoad rtStrToByteArray
        { cur1 with asm := emitStoreSlot aConv fs0 rRAX }
      | _ => cur1
    else
      let a0 := emitLoadSlot cur1.asm rR10 majSl
      { cur1 with asm := unpackSlotsGo a0 0 fSlots }
  let (armEnv, remF, armBody) := peelNBindersBind 64 env fSlots minorE
  if remF.isEmpty then
    go armTail armEnv armBody cur2
  else
    let c1 := go false env minorE cur2
    let (cs, c2) := allocSlot c1
    let c3 := { c2 with asm := emitStoreSlot c2.asm cs rRAX }
    emitApplyChain c3 cs fSlots

/-- Emit tag-dispatch chain across minor arms `cidx ..`. -/
private def compileCasesArmsWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (armTail : Bool) (env : List VarLoc)
    (extraMeta : List UInt8) (majSl tagSl indMode endLbl cidx : UInt64)
    (ms : List CExpr) (cur : UnitState) : UnitState :=
  match ms with
  | [] => { cur with asm := callRt cur.asm rtTrap }
  | [mLast] =>
    let cur1 := compileMinorArmWith go armTail env extraMeta majSl indMode cidx mLast cur
    { cur1 with asm := cur1.asm.bindLabel endLbl }
  | mCur :: mRest =>
    let (nextLbl, b0) := cur.asm.freshLabel
    let b1 := emitLoadSlot b0 rRDX tagSl
    let b2 := cmpImm b1 rRDX cidx
    let b3 := jccLabel b2 ccNE nextLbl
    let cur1 := compileMinorArmWith go armTail env extraMeta majSl indMode cidx mCur { cur with asm := b3 }
    let b4 := (jmpLabel cur1.asm endLbl).bindLabel nextLbl
    compileCasesArmsWith go armTail env extraMeta majSl tagSl indMode endLbl (cidx + 1) mRest { cur1 with asm := b4 }

/-- Compile saturated `T.casesOn`. -/
private def compileCasesOnWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (inTail : Bool) (env : List VarLoc)
    (sig : CalleeSig) (args : List CExpr) (st : UnitState) : UnitState :=
  let majorIdx := sig.aux1
  let numCtors := sig.aux2
  let majorE := (nthOpt args majorIdx).getD .erased
  let minorsAndRest := dropCExprU64 (majorIdx + 1) args
  let (minors, rest) := takeCExprU64Go numCtors [] minorsAndRest
  let st1 := go false env majorE st
  let (majSl, st2) := allocSlot st1
  let st3 := { st2 with asm := emitStoreSlot st2.asm majSl rRAX }
  let indMode : UInt64 := match nthOpt sig.extraMeta numCtors with
    | some b => b.toUInt64
    | none => 0
  let armTail := inTail && rest.isEmpty
  let stDone :=
    if u64Eq numCtors 0 then
      { st3 with asm := callRt st3.asm rtTrap }
    else if u64Eq numCtors 1 then
      match minors with
      | [m0] => compileMinorArmWith go armTail env sig.extraMeta majSl indMode 0 m0 st3
      | _ => { st3 with asm := callRt st3.asm rtTrap }
    else
      let (isPtrLbl, a0) := st3.asm.freshLabel
      let (tagDoneLbl, a1) := a0.freshLabel
      let (endLbl, a2) := a1.freshLabel
      let a3 := testImm a2 rRAX 1
      let a4 := jccLabel a3 ccE isPtrLbl
      let a5 := shrImm (movReg a4 rRDX rRAX) rRDX 1
      let a6 := (jmpLabel a5 tagDoneLbl).bindLabel isPtrLbl
      let a7 := (loadU16 a6 rRDX rRAX 2).bindLabel tagDoneLbl
      let (tagSl, st4) := allocSlot { st3 with asm := a7 }
      let st5 := { st4 with asm := emitStoreSlot st4.asm tagSl rRDX }
      compileCasesArmsWith go armTail env sig.extraMeta majSl tagSl indMode endLbl 0 minors st5
  compileApplyExtraWith go env rest stDone

/-- Fallback call / PAP for under-applied lazy heads. -/
private def compileLazyFallbackWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (env : List VarLoc) (refIdx calleeProf : UInt64) (sig : CalleeSig)
    (args : List CExpr) (st : UnitState) : UnitState :=
  let keptArgs := filterArgsByMaskGo st env sig.paramMask sig.totalParams 0 [] args
  let nKept := listLenU64 keptArgs
  if u64LtFull nKept sig.arity then
    let (argSlots, st1) := compileExprListWith go env keptArgs [] st
    emitPapAlloc st1 false refIdx calleeProf sig.arity argSlots
  else
    let (satArgs, extraArgs) := takeCExprU64Go sig.arity [] keptArgs
    let (argSlots, st1) := compileExprListWith go env satArgs [] st
    let (a1, popB) := emitLoadCallArgs st1.asm argSlots
    let stCall := { st1 with asm := addImm (callRef a1 refIdx calleeProf) rRSP popB }
    compileApplyExtraWith go env extraArgs stCall

/-- Dispatch inline lazy head applications (`sigKindLazy`). -/
private def compileAppLazyWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (inTail : Bool) (env : List VarLoc)
    (refIdx calleeProf : UInt64) (sig : CalleeSig) (args : List CExpr) (st : UnitState) : UnitState :=
  let lk := sig.aux0
  let nArgs := listLenU64 args
  if u64Eq lk lazyIte && !u64LtFull nArgs 5 then
    match args with
    | _ :: _ :: instE :: tE :: eE :: rest => compileCondBranchWith go inTail false env instE tE eE rest st
    | _ => { st with asm := movImm64 st.asm rRAX 1 }
  else if (u64Eq lk lazyDite || u64Eq lk lazyDecByCases) && !u64LtFull nArgs 5 then
    match args with
    | _ :: _ :: instE :: tE :: eE :: rest => compileCondBranchWith go inTail true env instE tE eE rest st
    | _ => { st with asm := movImm64 st.asm rRAX 1 }
  else if u64Eq lk lazyCond && !u64LtFull nArgs 4 then
    match args with
    | _ :: bE :: tE :: eE :: rest => compileCondBranchWith go inTail false env bE tE eE rest st
    | _ => { st with asm := movImm64 st.asm rRAX 1 }
  else if u64Eq lk lazyBoolDcond && !u64LtFull nArgs 4 then
    match args with
    | _ :: bE :: tE :: eE :: rest => compileCondBranchWith go inTail true env bE tE eE rest st
    | _ => { st with asm := movImm64 st.asm rRAX 1 }
  else if u64Eq lk lazyBoolAnd && !u64LtFull nArgs 2 then
    match args with
    | aE :: bE :: rest => compileBoolShortWith go inTail false env aE bE rest st
    | _ => { st with asm := movImm64 st.asm rRAX 1 }
  else if u64Eq lk lazyBoolOr && !u64LtFull nArgs 2 then
    match args with
    | aE :: bE :: rest => compileBoolShortWith go inTail true env aE bE rest st
    | _ => { st with asm := movImm64 st.asm rRAX 1 }
  else if u64Eq lk lazyOptionGetD && !u64LtFull nArgs 3 then
    match args with
    | _ :: optE :: dfltE :: rest => compileOptionGetDWith go inTail env optE dfltE rest st
    | _ => { st with asm := movImm64 st.asm rRAX 1 }
  else if u64Eq lk lazyAbsurd then
    { st with asm := callRt st.asm rtTrap }
  else if u64Eq lk lazyEqCast && !u64LtFull nArgs 4 then
    match args with
    | _ :: _ :: _ :: aE :: rest =>
      let st1 := go (inTail && rest.isEmpty) env aE st
      compileApplyExtraWith go env rest st1
    | _ => { st with asm := movImm64 st.asm rRAX 1 }
  else if u64Eq lk lazyEagerRed && !u64LtFull nArgs 2 then
    match args with
    | _ :: aE :: rest =>
      let st1 := go (inTail && rest.isEmpty) env aE st
      compileApplyExtraWith go env rest st1
    | _ => { st with asm := movImm64 st.asm rRAX 1 }
  else if u64Eq lk lazyNatCasesOn && !u64LtFull nArgs 4 then
    match args with
    | _ :: tE :: zE :: sE :: rest => compileNatCasesWith go inTail env tE zE sE rest st
    | _ => { st with asm := movImm64 st.asm rRAX 1 }
  else if u64Eq lk lazyCasesOn && !u64LtFull nArgs (sig.aux1 + 1 + sig.aux2) then
    compileCasesOnWith go inTail env sig args st
  else
    compileLazyFallbackWith go env refIdx calleeProf sig args st

/-- Dispatch known constant application (`head = .ref refIdx calleeProf`). -/
private def compileAppRefWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (inTail : Bool) (env : List VarLoc)
    (refIdx calleeProf : UInt64) (args : List CExpr) (st : UnitState) : UnitState :=
  let sig := getCalleeSig st refIdx
  if u64Eq sig.kind sigKindErased then
    { st with asm := movImm64 st.asm rRAX 1 }
  else if u64Eq sig.kind sigKindLazy then
    compileAppLazyWith go inTail env refIdx calleeProf sig args st
  else if u64Eq sig.kind sigKindCtor then
    let fieldArgsAll := dropCExprU64 sig.aux1 args
    let fieldTotal := if u64LtFull sig.aux1 sig.totalParams then sig.totalParams - sig.aux1 else 0
    let keptFields := filterArgsByMaskGo st env sig.paramMask fieldTotal 0 [] fieldArgsAll
    let nKept := listLenU64 keptFields
    let isUnboxed := !u64Eq sig.aux2 0
    if u64Eq nKept sig.arity then
      if isUnboxed then
        match keptFields with
        | [f0] => go inTail env f0 st
        | _ => { st with asm := movImm64 st.asm rRAX 1 }
      else
        let (fSlots, st1) := compileExprListWith go env keptFields [] st
        emitCtorAlloc st1 sig.aux0 fSlots
    else if u64LtFull nKept sig.arity then
      let (fSlots, st1) := compileExprListWith go env keptFields [] st
      emitPapAlloc st1 false refIdx calleeProf sig.arity fSlots
    else
      { st with asm := callRt st.asm rtTrap }
  else if u64Eq sig.kind sigKindPrim then
    let keptArgs := filterArgsByMaskGo st env sig.paramMask sig.totalParams 0 [] args
    let nKept := listLenU64 keptArgs
    if u64LtFull nKept sig.arity then
      let (argSlots, st1) := compileExprListWith go env keptArgs [] st
      emitPapAlloc st1 false refIdx calleeProf sig.arity argSlots
    else
      let (satArgs, extraArgs) := takeCExprU64Go sig.arity [] keptArgs
      let (argSlots, st1) := compileExprListWith go env satArgs [] st
      let stCall :=
        if !u64Eq sig.aux1 0 then
          let (wbSl, stW0) := allocSlot st1
          let stW1 := { stW0 with asm := emitStoreSlot (movImm64 stW0.asm rRAX sig.aux1) wbSl rRAX }
          let (a1, popB) := emitLoadCallArgs stW1.asm (wbSl :: argSlots)
          { stW1 with asm := addImm (callRt a1 sig.aux0) rRSP popB }
        else
          let (a1, popB) := emitLoadCallArgs st1.asm argSlots
          { st1 with asm := addImm (callRt a1 sig.aux0) rRSP popB }
      compileApplyExtraWith go env extraArgs stCall
  else
    let keptArgs := filterArgsByMaskGo st env sig.paramMask sig.totalParams 0 [] args
    let nKept := listLenU64 keptArgs
    if u64LtFull nKept sig.arity then
      let (argSlots, st1) := compileExprListWith go env keptArgs [] st
      emitPapAlloc st1 false refIdx calleeProf sig.arity argSlots
    else
      let (satArgs, extraArgs) := takeCExprU64Go sig.arity [] keptArgs
      let (argSlots, st1) := compileExprListWith go env satArgs [] st
      let isSelfRefTail :=
        inTail && extraArgs.isEmpty && u64Eq calleeProf st.selfProf &&
        (match st.selfRefIdx? with | some sr => u64Eq sr refIdx | none => false) &&
        u64LeFull sig.arity 6
      if isSelfRefTail then
        let a1 := copyToParamSlots st1.asm 0 argSlots
        { st1 with asm := jmpLabel a1 st1.tailLoopLbl }
      else
        let (a1, popB) := emitLoadCallArgs st1.asm argSlots
        let stCall := { st1 with asm := addImm (callRef a1 refIdx calleeProf) rRSP popB }
        compileApplyExtraWith go env extraArgs stCall

/-- Dispatch mutual/self recursive application (`head = .recur mutIdx calleeProf`). -/
private def compileAppRecurWith (go : Bool → List VarLoc → CExpr → UnitState → UnitState)
    (inTail : Bool) (env : List VarLoc)
    (mutIdx calleeProf : UInt64) (args : List CExpr) (st : UnitState) : UnitState :=
  match findMutMember mutIdx st.mutMembers with
  | none => { st with asm := movImm64 st.asm rRAX 1 }
  | some m =>
    let keptArgs := filterArgsByMaskGo st env m.paramMask m.totalParams 0 [] args
    let nKept := listLenU64 keptArgs
    if u64LtFull nKept m.arity then
      let (argSlots, st1) := compileExprListWith go env keptArgs [] st
      emitPapAlloc st1 true m.entryIdx calleeProf m.arity argSlots
    else
      let (satArgs, extraArgs) := takeCExprU64Go m.arity [] keptArgs
      let (argSlots, st1) := compileExprListWith go env satArgs [] st
      let isSelfTail :=
        inTail && extraArgs.isEmpty && u64Eq calleeProf st.selfProf &&
        (match st.curMutIdx with | some cm => u64Eq cm mutIdx | none => false) &&
        u64LeFull m.arity 6
      if isSelfTail then
        let a1 := copyToParamSlots st1.asm 0 argSlots
        { st1 with asm := jmpLabel a1 st1.tailLoopLbl }
      else
        let (a1, popB) := emitLoadCallArgs st1.asm argSlots
        let stCall := { st1 with asm := addImm (callLocalLabel a1 m.labelId) rRSP popB }
        compileApplyExtraWith go env extraArgs stCall

/-- Main single-function non-mutual expression compiler emitting code whose result lands in `rax`. -/
def compileExprGo : Nat → Bool → List VarLoc → CExpr → UnitState → UnitState
  | 0, _, _, _, st => { st with asm := callRt st.asm rtTrap }
  | fuel' + 1, inTail, env, e, st =>
    let go := compileExprGo fuel'
    let savedWater := st.nextSlot
    let stRes :=
      match e with
      | .erased => { st with asm := movImm64 st.asm rRAX 1 }
      | .var db => { st with asm := emitLoadVar st.asm rRAX (lookupVarLoc env db) }
      | .nat blobIdx => emitNatBlob st blobIdx
      | .str blobIdx => emitStrBlob st blobIdx
      | .prj indRefIdx fieldIdx inner =>
        let st1 := go false env inner st
        compilePrjPost st1 indRefIdx fieldIdx
      | .letE valErased val body =>
        if valErased || isErasedCExpr val then
          go inTail (.erased :: env) body st
        else
          let st1 := go false env val st
          let (s, st2) := allocSlot st1
          let st3 := { st2 with asm := emitStoreSlot st2.asm s rRAX }
          go inTail (.slot s :: env) body st3
      | .lam _ _ =>
        let (bs, lbody) := peelLamsGo [] e
        let pKept := countKeptBools bs
        if u64Eq pKept 0 then
          go inTail (pushErasedEnv env bs) lbody st
        else
          let freeOuters := collectFreeVarsGo 4096 (listLenU64 bs) env lbody []
          let nCap := listLenU64 freeOuters
          let (capSlots, st1) := evalCapsGo env freeOuters [] st
          let entryIdx := st1.nextEntry
          let (lbl, a1) := st1.asm.freshLabel
          let pend : PendingLam :=
            { entryIdx, labelId := lbl, capCount := nCap, lamBinders := bs
              outerMap := buildOuterMapGo 0 freeOuters, body := lbody }
          let st2 := { st1 with asm := a1, nextEntry := entryIdx + 1,
                                pendingLams := pend :: st1.pendingLams }
          emitPapAlloc st2 true entryIdx 0 (nCap + pKept) capSlots
      | .ref refIdx calleeProf => compileRefBare st refIdx calleeProf
      | .recur mutIdx calleeProf => compileRecurBare st mutIdx calleeProf
      | .app _ _ =>
        let (head, args) := collectSpineGo [] e
        match head with
        | .lam _ _ => compileBetaWith go inTail env env head args st
        | .ref refIdx calleeProf => compileAppRefWith go inTail env refIdx calleeProf args st
        | .recur mutIdx calleeProf => compileAppRecurWith go inTail env mutIdx calleeProf args st
        | _ =>
          let st1 := go false env head st
          compileApplyExtraWith go env (keepNonErased st1 env args) st1
    restoreSlotWater stRes savedWater

/-! ## 7. Function Frame Emitter & Pending Lambda Draining -/

private def alignUp16 (n : UInt64) : UInt64 :=
  ((n + 15) >>> 4) <<< 4

/-- Emit prologue (`push rbp; mov rbp, rsp; sub rsp, <patched>`), optional `--ixos-fuel` check,
and spill incoming SysV args `0..arity-1` into slots `0..arity-1` (plus stack args `[rbp+16]..`). -/
private def emitFnPrologue (st : UnitState) (arity : UInt64) :
    UInt64 × UInt64 × UnitState :=
  let a0 := movReg (pushReg st.asm rRBP) rRBP rRSP
  let (subPatchOff, a1) := subRspPatchable a0
  -- Spill incoming register args `0..min(6, arity)-1` into local slots `0..`
  let nRegArgs := if u64LtFull arity 6 then arity else 6
  let rec spillRegArgs (ab : AsmBuf) (rem i : UInt64) : AsmBuf :=
    match _hs : rem.toNat with
    | 0 => ab
    | _ + 1 => spillRegArgs (emitStoreSlot ab i (argRegOf i)) (rem - 1) (i + 1)
  termination_by rem.toNat
  decreasing_by exact u64_sub_one_lt (by omega)
  let a2 := spillRegArgs a1 nRegArgs 0
  let (loopLbl, a3) := a2.freshLabel
  let a4 := a3.bindLabel loopLbl
  -- Optional `--ixos-fuel` safepoint at function/loop entry!
  let a5 :=
    if !u64Eq (st.flags &&& flagIxosFuel) 0 then
      let (okLbl, b0) := a4.freshLabel
      let b1 := subMemImm8 b0 rR15 ((0 : UInt64) - 16) 1
      let b2 := jccLabel b1 ccG okLbl
      let b3 := callRt b2 rtIxosYield
      b3.bindLabel okLbl
    else a4
  let initSlots := if u64LtFull arity 6 then arity else 6
  (subPatchOff, loopLbl, { st with asm := a5, nextSlot := initSlots, maxSlot := initSlots,
                                   curArity := arity, tailLoopLbl := loopLbl })

private def emitFnEpilogue (st : UnitState) (subPatchOff : UInt64) : UnitState :=
  let frameBytes := alignUp16 (st.maxSlot * 8)
  let a1 := st.asm.addImm32Patch subPatchOff frameBytes
  let a2 := ret (popReg (movReg a1 rRSP rRBP) rRBP)
  { st with asm := a2 }

private def buildParamEnvGo (keptIdx : UInt64) (env : List VarLoc) : List Bool → List VarLoc
  | [] => env
  | true :: rest => buildParamEnvGo keptIdx (.erased :: env) rest
  | false :: rest =>
    let loc :=
      if u64LtFull keptIdx 6 then VarLoc.slot keptIdx
      else VarLoc.stackArg (16 + 8 * (keptIdx - 6))
    buildParamEnvGo (keptIdx + 1) (loc :: env) rest

/-- Compile a single definition body (peeling top-level lambdas as formal parameters,
and eta-expanding automatically if `expectedArity > lamKeptCount`, e.g. `def f := Nat.add`). -/
private def compileDefnBody (st : UnitState) (subIdx expectedArity : UInt64)
    (mutIdx? : Option UInt64) (lbl? : Option UInt64) (bodyExpr : CExpr) : UnitState :=
  let (bs, innerBody) := peelLamsGo [] bodyExpr
  let lamKept := countKeptBools bs
  let arity := if u64LtFull lamKept expectedArity then expectedArity else lamKept
  let st0 := match lbl? with
    | some l => { st with asm := st.asm.bindLabel l }
    | none => st
  let textOff := st0.asm.pos
  let ent : UnitEntry := { subIdx, arity, textOff, isLocalClosure := 0 }
  let (subPatchOff, _, st1) := emitFnPrologue { st0 with entriesRev := ent :: st0.entriesRev,
                                                         curMutIdx := mutIdx? } arity
  let paramEnv := buildParamEnvGo 0 [] bs
  let st2 :=
    if u64LtFull lamKept arity then
      -- Eta-contracted body: evaluate `innerBody` to a closure, then apply extra params `lamKept..arity-1`!
      let c1 := compileExprGo 65536 false paramEnv innerBody st1
      let (clsSl, c2) := allocSlot c1
      let c3 := { c2 with asm := emitStoreSlot c2.asm clsSl rRAX }
      let rec collectExtraParams (rem i : UInt64) (acc : List UInt64) (cur : UnitState) :
          List UInt64 × UnitState :=
        match _he : rem.toNat with
        | 0 => (revAcc [] acc, cur)
        | _ + 1 =>
          if u64LtFull i 6 then collectExtraParams (rem - 1) (i + 1) (i :: acc) cur
          else
            let (sl, cur1) := allocSlot cur
            let a_ := emitStoreSlot (load64 cur1.asm rRAX rRBP (16 + 8 * (i - 6))) sl rRAX
            collectExtraParams (rem - 1) (i + 1) (sl :: acc) { cur1 with asm := a_ }
      termination_by rem.toNat
      decreasing_by all_goals exact u64_sub_one_lt (by omega)
      let (extraSlots, c4) := collectExtraParams (arity - lamKept) lamKept [] c3
      emitApplyChain c4 clsSl extraSlots
    else
      compileExprGo 65536 true paramEnv innerBody st1
  emitFnEpilogue st2 subPatchOff

/-- Compile a generic Ixon `.recr` (handles `Nat.rec`, unboxed/Array/ByteArray/String, and general inductives!).
`recMode`: `0` = boxed, `1` = `Nat.rec`, `2` = unboxed 1-field, `3` = `Array.rec`, `4` = `ByteArray.rec`, `5` = `String.rec`. -/
private def compileRecrBody (st : UnitState) (subIdx : UInt64) (lbl? : Option UInt64)
    (c : DevConstant) (r : DevRecr) (recMode : UInt64) : UnitState :=
  let isNatRec := u64Eq recMode 1
  let (keptCount, totalParams, paramMask) := extractTypeParamMask st.selfProf c st.calleeSigs r.typ
  -- `major` is the last kept parameter (slot `keptCount - 1`).
  let arity := keptCount
  let st0 := match lbl? with
    | some l => { st with asm := st.asm.bindLabel l }
    | none => st
  let textOff := st0.asm.pos
  let ent : UnitEntry := { subIdx, arity, textOff, isLocalClosure := 0 }
  let (subPatchOff, _, st1) := emitFnPrologue { st0 with entriesRev := ent :: st0.entriesRev,
                                                         curMutIdx := none,
                                                         selfRefIdx? := none } arity
  let majorLoc : VarLoc :=
    if u64Eq arity 0 then .erased
    else if u64LtFull (arity - 1) 6 then .slot (arity - 1)
    else .stackArg (16 + 8 * (arity - 7))
  -- Build prefix `VarLoc` list for `(params, motives, minors)` (first `r.params + r.motives + r.minors` binders)
  let prefixCount := r.params + r.motives + r.minors
  let rec buildPrefixLocs (rem idx keptIdx : UInt64) (acc : List VarLoc) : List VarLoc :=
    match _hp : rem.toNat with
    | 0 => acc -- already reversed (head = newest binder!)
    | _ + 1 =>
      if isParamKept paramMask idx then
        let loc := if u64LtFull keptIdx 6 then VarLoc.slot keptIdx
                   else VarLoc.stackArg (16 + 8 * (keptIdx - 6))
        buildPrefixLocs (rem - 1) (idx + 1) (keptIdx + 1) (loc :: acc)
      else
        buildPrefixLocs (rem - 1) (idx + 1) keptIdx (.erased :: acc)
  termination_by rem.toNat
  decreasing_by all_goals exact u64_sub_one_lt (by omega)
  let prefixEnv := buildPrefixLocs prefixCount 0 0 []
  let _ := totalParams
  let (majSl, st2) := allocSlot st1
  let st3 := { st2 with asm := emitStoreSlot (emitLoadVar st2.asm rRAX majorLoc) majSl rRAX }
  let (endLbl, aEnd) := st3.asm.freshLabel
  let st4 := { st3 with asm := aEnd }
  let compileRuleArm (ruleIdx : UInt64) (rule : DevRecrRule) (cur : UnitState) : UnitState :=
    let rhsC := expandRootExpr cur.selfProf c cur.calleeSigs rule.rhs
    -- Peel `(params + motives + minors)` lams, then `rule.fields` field lams!
    let (allBs, rhsBody) := peelLamsGo [] rhsC
    let rec dropBoolU64 (k : UInt64) (xs : List Bool) : List Bool :=
      match _hd : k.toNat with
      | 0 => xs
      | _ + 1 => match xs with | [] => [] | _ :: r => dropBoolU64 (k - 1) r
    termination_by k.toNat
    decreasing_by exact u64_sub_one_lt (by omega)
    let fieldBs := dropBoolU64 prefixCount allBs
    let nKeptF := countKeptBools fieldBs
    let (fSlots, cur1) := allocNSlotsGo nKeptF [] cur
    let cur2 :=
      if u64Eq nKeptF 0 then cur1
      else if isNatRec && u64Eq ruleIdx 1 then
        match fSlots with
        | [fs0] =>
          let a1 := emitLoadSlot cur1.asm rRDI majSl
          let a2 := callRt a1 rtNatPred
          { cur1 with asm := emitStoreSlot a2 fs0 rRAX }
        | _ => cur1
      else if u64LtFull 1 recMode && u64Eq nKeptF 1 then
        match fSlots with
        | [fs0] =>
          let a1 := emitLoadSlot cur1.asm rRDI majSl
          let a2 :=
            if u64Eq recMode 2 then movReg a1 rRAX rRDI
            else if u64Eq recMode 3 then callRt a1 rtArrToList
            else if u64Eq recMode 4 then callRt a1 rtBytesData
            else callRt a1 rtStrToByteArray
          { cur1 with asm := emitStoreSlot a2 fs0 rRAX }
        | _ => cur1
      else
        let a0 := emitLoadSlot cur1.asm rR10 majSl
        let rec unpackGo (ab : AsmBuf) (fi : UInt64) : List UInt64 → AsmBuf
          | [] => ab
          | fs :: fr =>
            let ab1 := load64 ab rRAX rR10 (8 + 8 * fi)
            unpackGo (emitStoreSlot ab1 fs rRAX) (fi + 1) fr
        { cur1 with asm := unpackGo a0 0 fSlots }
    let rec bindFieldBs (ev : List VarLoc) (fs : List UInt64) : List Bool → List VarLoc
      | [] => ev
      | true :: br => bindFieldBs (.erased :: ev) fs br
      | false :: br =>
        match fs with
        | s :: sr => bindFieldBs (.slot s :: ev) sr br
        | [] => bindFieldBs (.erased :: ev) [] br
    let armEnv := bindFieldBs prefixEnv fSlots fieldBs
    compileExprGo 65536 true armEnv rhsBody cur2
  let stDone :=
    if isNatRec then
      match r.rules with
      | [r0, r1] =>
        let (succLbl, b0) := st4.asm.freshLabel
        let b1 := emitLoadSlot b0 rRAX majSl
        let b2 := cmpImm b1 rRAX 1
        let b3 := jccLabel b2 ccNE succLbl
        let stZ := compileRuleArm 0 r0 { st4 with asm := b3 }
        let b4 := (jmpLabel stZ.asm endLbl).bindLabel succLbl
        let stS := compileRuleArm 1 r1 { stZ with asm := b4 }
        { stS with asm := stS.asm.bindLabel endLbl }
      | _ => { st4 with asm := callRt st4.asm rtTrap }
    else
      match r.rules with
      | [] => { st4 with asm := callRt st4.asm rtTrap }
      | [r0] => compileRuleArm 0 r0 st4
      | _ :: _ =>
        -- Extract constructor tag into `tagSl`
        let (isPtrLbl, b0) := st4.asm.freshLabel
        let (tagDoneLbl, b1) := b0.freshLabel
        let b2 := emitLoadSlot b1 rRAX majSl
        let b3 := testImm b2 rRAX 1
        let b4 := jccLabel b3 ccE isPtrLbl
        let b5 := shrImm (movReg b4 rRDX rRAX) rRDX 1
        let b6 := (jmpLabel b5 tagDoneLbl).bindLabel isPtrLbl
        let b7 := (loadU16 b6 rRDX rRAX 2).bindLabel tagDoneLbl
        let (tagSl, st5) := allocSlot { st4 with asm := b7 }
        let st6 := { st5 with asm := emitStoreSlot st5.asm tagSl rRDX }
        let rec emitRuleArms (rIdx : UInt64) (rs : List DevRecrRule) (cur : UnitState) : UnitState :=
          match rs with
          | [] => { cur with asm := callRt cur.asm rtTrap }
          | [rLast] =>
            let cur1 := compileRuleArm rIdx rLast cur
            { cur1 with asm := cur1.asm.bindLabel endLbl }
          | rCur :: rRest =>
            let (nextLbl, c0) := cur.asm.freshLabel
            let c1 := cmpImm (emitLoadSlot c0 rRDX tagSl) rRDX rIdx
            let c2 := jccLabel c1 ccNE nextLbl
            let cur1 := compileRuleArm rIdx rCur { cur with asm := c2 }
            let c3 := (jmpLabel cur1.asm endLbl).bindLabel nextLbl
            emitRuleArms (rIdx + 1) rRest { cur1 with asm := c3 }
        emitRuleArms 0 r.rules st6
  emitFnEpilogue stDone subPatchOff

/-- Drain all queued lambda-lifted local closures into `entriesRev` + `asm`. -/
private def drainPendingLamsGo (fuel : UInt64) (st : UnitState) : UnitState :=
  match _h : fuel.toNat with
  | 0 => st
  | _ + 1 =>
    match st.pendingLams with
    | [] => st
    | lam :: rest =>
      let st0 := { st with pendingLams := rest, asm := st.asm.bindLabel lam.labelId }
      let pKept := countKeptBools lam.lamBinders
      let totalArity := lam.capCount + pKept
      let textOff := st0.asm.pos
      let ent : UnitEntry :=
        { subIdx := lam.entryIdx, arity := totalArity, textOff, isLocalClosure := 1 }
      let (subPatchOff, _, st1) := emitFnPrologue
        { st0 with entriesRev := ent :: st0.entriesRev, curMutIdx := none, selfRefIdx? := none } totalArity
      let outerEnv := buildLamOuterEnv lam.outerMap
      let fullEnv := buildParamEnvGo lam.capCount outerEnv lam.lamBinders
      let st2 := compileExprGo 65536 true fullEnv lam.body st1
      let st3 := emitFnEpilogue st2 subPatchOff
      drainPendingLamsGo (fuel - 1) st3
termination_by fuel.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-! ## 8. Top-Level Single-Constant Compilation Entry Point -/

private def emitStubReturn1 (st : UnitState) (subIdx : UInt64) : UnitState :=
  let textOff := st.asm.pos
  let ent : UnitEntry := { subIdx, arity := 0, textOff, isLocalClosure := 0 }
  let a1 := ret (movImm64 st.asm rRAX 1)
  { st with asm := a1, entriesRev := ent :: st.entriesRev }

private def countRootsOfMut : DevMutConst → UInt64
  | .defn _ => 2
  | .indc ind => 1 + listLenU64 ind.ctors
  | .recr r => 1 + listLenU64 r.rules

private def wrapLamsGo : List Bool → CExpr → CExpr
  | [], body => body
  | b :: rest, body => .lam b (wrapLamsGo rest body)

private def maskOfBoolsGo (i m : UInt64) : List Bool → UInt64
  | [] => m
  | er :: r =>
    let m1 := if !er && u64LtFull i 64 then m ||| ((1 : UInt64) <<< i) else m
    maskOfBoolsGo (i + 1) m1 r

private def compileUnitFromReq (req : UnitReq) : Except String UnitObj :=
  match decodeDevConstant req.rawConst with
  | .error e => .error e
  | .ok c =>
    let initSt : UnitState :=
      { asm := AsmBuf.empty, rodataRev := [], rodataLen := 0
        entriesRev := [], nextEntry := 1, pendingLams := []
        nextSlot := 0, maxSlot := 0, curMutIdx := none, selfRefIdx? := none,
        curArity := 0, tailLoopLbl := 0
        flags := req.flags, selfProf := req.univZeroProf
        calleeSigs := req.calleeSigs, blobs := req.blobs, mutMembers := [] }
    let recMode := (req.flags >>> 2) &&& 7
    let useEqnDef := !u64Eq (req.flags &&& flagEqnDef) 0
    let stAfterTop :=
      match c.info with
      | .defn d =>
        if useEqnDef then
          match extractEqnDef req.univZeroProf c req.calleeSigs d.typ with
          | none => emitStubReturn1 initSt 0
          | some (bs, selfRef?, rhsC) =>
            let bodyC := wrapLamsGo bs rhsC
            let (selfLbl, a1) := initSt.asm.freshLabel
            let stE := { initSt with asm := a1, selfRefIdx? := selfRef? }
            compileDefnBody stE 0 req.selfArity none (some selfLbl) bodyC
        else if u64Eq d.kind 2 then
          emitStubReturn1 initSt 0
        else
          let (typeKept, typeTot, typeMask) := extractTypeParamMask req.univZeroProf c req.calleeSigs d.typ
          let bodyC := expandRootExpr req.univZeroProf c req.calleeSigs d.value
          let (bs, _) := peelLamsGo [] bodyC
          let lamKept := countKeptBools bs
          let expArity := if u64LtFull req.selfArity typeKept then typeKept else req.selfArity
          let arity := if u64LtFull lamKept expArity then expArity else lamKept
          let (totP, mask) :=
            if u64LtFull typeKept lamKept then (listLenU64 bs, maskOfBoolsGo 0 0 bs)
            else (typeTot, typeMask)
          let (selfLbl, a1) := initSt.asm.freshLabel
          let stD := { initSt with asm := a1,
                                   mutMembers := [{ mutIdx := 0, entryIdx := 0, labelId := selfLbl,
                                                    arity, totalParams := totP, paramMask := mask }] }
          compileDefnBody stD 0 expArity (some 0) (some selfLbl) bodyC
      | .recr r =>
        let (arity, totP, paramMask) := extractTypeParamMask req.univZeroProf c req.calleeSigs r.typ
        let (selfLbl, a1) := initSt.asm.freshLabel
        let stR := { initSt with asm := a1,
                                 mutMembers := [{ mutIdx := 0, entryIdx := 0, labelId := selfLbl,
                                                  arity, totalParams := totP, paramMask }] }
        compileRecrBody stR 0 (some selfLbl) c r recMode
      | .cPrj _ cidx =>
        -- Standalone constructor wrapper (`arity = req.selfArity`, `selfParamMask` bit 0 = unboxed)
        let arity := req.selfArity
        let isUnboxed := !u64Eq (req.selfParamMask &&& 1) 0
        let textOff := initSt.asm.pos
        let ent : UnitEntry := { subIdx := 0, arity, textOff, isLocalClosure := 0 }
        let (subPatchOff, _, st1) := emitFnPrologue
          { initSt with entriesRev := ent :: initSt.entriesRev } arity
        let st2 :=
          if isUnboxed && u64Eq arity 1 then
            { st1 with asm := emitLoadSlot st1.asm rRAX 0 }
          else if u64Eq arity 0 then
            { st1 with asm := movImm64 st1.asm rRAX ((cidx <<< 1) ||| 1) }
          else
            -- For arity > 6, copy stack args into slots first
            let rec loadArgSlots (rem i : UInt64) (acc : List UInt64) (cur : UnitState) :
                List UInt64 × UnitState :=
              match _hl : rem.toNat with
              | 0 => (revAcc [] acc, cur)
              | _ + 1 =>
                if u64LtFull i 6 then loadArgSlots (rem - 1) (i + 1) (i :: acc) cur
                else
                  let (sl, cur1) := allocSlot cur
                  let a1 := load64 cur1.asm rRAX rRBP (16 + 8 * (i - 6))
                  loadArgSlots (rem - 1) (i + 1) (sl :: acc) { cur1 with asm := emitStoreSlot a1 sl rRAX }
            termination_by rem.toNat
            decreasing_by all_goals exact u64_sub_one_lt (by omega)
            let (fSlots, st1b) := loadArgSlots arity 0 [] st1
            emitCtorAlloc st1b cidx fSlots
        emitFnEpilogue st2 subPatchOff
      | .quot qk _ _ =>
        if u64Eq qk 1 then -- `Quot.mk`: arity 1, identity
          let textOff := initSt.asm.pos
          let ent : UnitEntry := { subIdx := 0, arity := 1, textOff, isLocalClosure := 0 }
          let a1 := ret (movReg initSt.asm rRAX rRDI)
          { initSt with asm := a1, entriesRev := ent :: initSt.entriesRev }
        else if u64Eq qk 2 then -- `Quot.lift`: arity 2 (`f`, `q`) -> `rtApply1(f, q)`
          let textOff := initSt.asm.pos
          let ent : UnitEntry := { subIdx := 0, arity := 2, textOff, isLocalClosure := 0 }
          let a1 := jmpRt initSt.asm rtApply1
          { initSt with asm := a1, entriesRev := ent :: initSt.entriesRev }
        else emitStubReturn1 initSt 0
      | .axio _ _ => emitStubReturn1 initSt 0
      | .rPrj _ | .iPrj _ | .dPrj _ => emitStubReturn1 initSt 0
      | .muts ms =>
        -- Pass 1: allocate labels & compute arities/masks for all mutual members
        let rec buildMutInfos (idx rootOff entIdx : UInt64) (a : AsmBuf)
            (acc : List MutMemberInfo) : List DevMutConst → List MutMemberInfo × AsmBuf × UInt64
          | [] => (revAcc [] acc, a, entIdx)
          | m :: rest =>
            let rNext := rootOff + countRootsOfMut m
            match m with
            | .defn d =>
              let (typeArity, typeTot, typeMask) := extractTypeParamMask req.univZeroProf c req.calleeSigs d.typ
              let bodyC := expandRootExpr req.univZeroProf c req.calleeSigs d.value
              let (bs, _) := peelLamsGo [] bodyC
              let lamArity := countKeptBools bs
              let (arity, totP, mask) :=
                if u64LtFull typeArity lamArity then
                  (lamArity, listLenU64 bs, maskOfBoolsGo 0 0 bs)
                else (typeArity, typeTot, typeMask)
              let (lbl, a1) := a.freshLabel
              buildMutInfos (idx + 1) rNext (entIdx + 1) a1
                ({ mutIdx := idx, entryIdx := entIdx, labelId := lbl, arity, totalParams := totP, paramMask := mask } :: acc) rest
            | .recr r =>
              let (arity, totP, mask) := extractTypeParamMask req.univZeroProf c req.calleeSigs r.typ
              let (lbl, a1) := a.freshLabel
              buildMutInfos (idx + 1) rNext (entIdx + 1) a1
                ({ mutIdx := idx, entryIdx := entIdx, labelId := lbl, arity, totalParams := totP, paramMask := mask } :: acc) rest
            | .indc _ =>
              buildMutInfos (idx + 1) rNext entIdx a acc rest
        let (mInfos, a1, nextEnt) := buildMutInfos 0 0 0 initSt.asm [] ms
        let stM0 := { initSt with asm := a1, mutMembers := mInfos, nextEntry := nextEnt }
        -- Pass 2: compile each mutual member in order
        let rec compileMuts (idx rootOff : UInt64) (cur : UnitState) : List DevMutConst → UnitState
          | [] => cur
          | m :: rest =>
            let rNext := rootOff + countRootsOfMut m
            let cur1 :=
              match m with
              | .defn d =>
                let lbl? := (findMutMember idx mInfos).map (·.labelId)
                if u64Eq d.kind 2 then
                  let c0 := match lbl? with | some l => { cur with asm := cur.asm.bindLabel l } | none => cur
                  emitStubReturn1 c0 idx
                else
                  let expArity := ((findMutMember idx mInfos).map (·.arity)).getD 0
                  let bodyC := expandRootExpr req.univZeroProf c req.calleeSigs d.value
                  compileDefnBody cur idx expArity (some idx) lbl? bodyC
              | .recr r =>
                let lbl? := (findMutMember idx mInfos).map (·.labelId)
                compileRecrBody cur idx lbl? c r recMode
              | .indc _ => cur
            compileMuts (idx + 1) rNext cur1 rest
        compileMuts 0 0 stM0 ms
    let stFinal := drainPendingLamsGo 4096 stAfterTop
    match stFinal.asm.finish with
    | none => .error "dev-compile: unresolved local label"
    | some (textBytes, fixups) =>
      .ok { abiVer := devAbiVersion
            flags := req.flags
            entries := revAcc [] stFinal.entriesRev
            text := textBytes
            rodata := revAcc [] stFinal.rodataRev
            fixups }

/-- Top-level pure-Ix entry point invoked by each parallel worker thread in `ixcc-dev`!
Returns `[0] ++ encodeUnitObj obj` on success, or `[1] ++ utf8(errMsg)` on failure. -/
def devCompileUnitRun (reqBytes : ByteArray) : ByteArray :=
  match decodeUnitReq (listOfByteArray reqBytes) with
  | none => byteArrayOfList (1 :: bytesOfStr "dev-compile: malformed UnitReq")
  | some req =>
    match compileUnitFromReq req with
    | .ok obj => byteArrayOfList (0 :: encodeUnitObj obj)
    | .error e => byteArrayOfList (1 :: bytesOfStr e)

end IxOS.DevCompiler.UnitCompile
