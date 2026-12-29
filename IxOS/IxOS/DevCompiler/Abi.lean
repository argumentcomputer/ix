import IxOS.Blake3
import IxOS.FsAbi
import IxOS.FsCore

/-!
# `IxOS.DevCompiler.Abi` — Per-Ixon-Definition Relocatable Object & Template-Hash ABI

Defines the canonical, 100% pure-`Init`, zero-`NatLib` wire structures and codecs shared
between the pure-Ix per-definition compiler (`IxOS.DevCompiler.UnitCompile`) and the
freestanding zero-libc parallel cache/linker host (`IxOS/tender/ixcc_dev_cli.c`):

1. **`CalleeSig`**: Body-independent interface signature of a referenced Ixon constant
   (erased vs. regular function vs. constructor vs. inductive vs. primitive vs. lazy head
   vs. recursor). Contains ZERO implementation bytes or callee content addresses.
2. **`computeTemplateHash`**: Canonical BLAKE3-256 cache key over
   `(abiVer, flags, univZeroProfile, rawConstBodySlice, calleeSigs, directBlobs)` —
   deliberately **excluding** `c.refs : Array Address` so editing a leaf function's body
   (preserving its `CalleeSig`) yields a 100% cache hit on every caller!
3. **`UnitObj` (`.ixobj`, magic `"IXDO"\x01`)**: Self-contained relocatable per-definition
   x86-64 machine-code object with `.text`, `.rodata`, exported/local entrypoints, and
   explicit `UnitFixup`s (`callRef`, `jmpRef`, `fnIdRef`, `localFnId`, `rodataRel`, `rtCall`).
4. **`UnitReq`**: Compact single-definition request framed by `ixcc_dev_cli.c` to each
   parallel worker thread invoking `devCompileUnitRun`.
-/

set_option autoImplicit false

namespace IxOS.DevCompiler.Abi

open IxOS.Fs
open IxOS.Abi
open IxOS.FsAbi
open IxOS.FsCore
open IxOS.Blake3

def u64LeFull (a b : UInt64) : Bool := !u64LtFull b a

def repeatByteU64 (b : UInt8) (rem : UInt64) (acc : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => acc
  | _ + 1 => repeatByteU64 b (rem - 1) (b :: acc)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Current `ixcc-dev` ABI version baked into `templateHash` and `.ixobj` headers. -/
def devAbiVersion : UInt64 := 1

/-- Feature flags carried in `UnitReq.flags` and `templateHash`. -/
def flagIxosFuel : UInt64 := 1
def flagIxosSlab : UInt64 := 2
/-- Bit 5: `rawConst` is an `.eq_def` theorem (`∀ x.., Eq α (f x..) rhs`) compiled as `f`'s body. -/
def flagEqnDef   : UInt64 := 32

/-! ## 1. Built-In Uniform Runtime Function IDs (`RtCallId`)

Must match the runtime export table in `IxOS/tender/ixdev_rt.c` and `ixcc_dev_cli.c`! -/

def rtAllocSlow     : UInt64 := 0
def rtTrap          : UInt64 := 1
def rtMkPap         : UInt64 := 2
def rtApply1        : UInt64 := 3
def rtApply2        : UInt64 := 4
def rtApply3        : UInt64 := 5
def rtApply4        : UInt64 := 6
def rtApplyN        : UInt64 := 7
def rtNatAdd        : UInt64 := 8
def rtNatSub        : UInt64 := 9
def rtNatMul        : UInt64 := 10
def rtNatDiv        : UInt64 := 11
def rtNatMod        : UInt64 := 12
def rtNatPow        : UInt64 := 13
def rtNatGcd        : UInt64 := 14
def rtNatBeq        : UInt64 := 15
def rtNatBle        : UInt64 := 16
def rtNatBlt        : UInt64 := 17
def rtNatLand       : UInt64 := 18
def rtNatLor        : UInt64 := 19
def rtNatXor        : UInt64 := 20
def rtNatShl        : UInt64 := 21
def rtNatShr        : UInt64 := 22
def rtNatPred       : UInt64 := 23
def rtNatSucc       : UInt64 := 24
def rtWordOfNat     : UInt64 := 25 -- (bits:u64, x:Word) -> Word
def rtWordToNat     : UInt64 := 26 -- (bits:u64, x:Word) -> Word
def rtWordAdd       : UInt64 := 27 -- (bits:u64, a:Word, b:Word) -> Word
def rtWordSub       : UInt64 := 28
def rtWordMul       : UInt64 := 29
def rtWordDiv       : UInt64 := 30
def rtWordMod       : UInt64 := 31
def rtWordLand      : UInt64 := 32
def rtWordLor       : UInt64 := 33
def rtWordXor       : UInt64 := 34
def rtWordShl       : UInt64 := 35
def rtWordShr       : UInt64 := 36
def rtWordComp      : UInt64 := 37
def rtWordNeg       : UInt64 := 38
def rtWordBeq       : UInt64 := 39
def rtWordBlt       : UInt64 := 40
def rtWordBle       : UInt64 := 41
def rtArrMk         : UInt64 := 42 -- List α -> Array α (0x7F01)
def rtArrToList     : UInt64 := 43 -- Array α -> List α
def rtArrEmptyCap   : UInt64 := 44 -- Nat -> Array α
def rtArrSize       : UInt64 := 45 -- Array α -> Nat
def rtArrGet        : UInt64 := 46 -- (arr, idx) -> Word
def rtArrGetD       : UInt64 := 47 -- (arr, idx, dflt) -> Word
def rtArrSet        : UInt64 := 48 -- (arr, idx, val) -> Array α
def rtArrPush       : UInt64 := 49 -- (arr, val) -> Array α
def rtArrPop        : UInt64 := 50 -- Array α -> Array α
def rtArrExtract    : UInt64 := 51 -- (arr, start, stop) -> Array α
def rtArrSwap       : UInt64 := 52 -- (arr, i, j) -> Array α
def rtBytesMk       : UInt64 := 53 -- Array UInt8 -> ByteArray (0x7F02)
def rtBytesData     : UInt64 := 54 -- ByteArray -> Array UInt8
def rtBytesEmptyCap : UInt64 := 55 -- Nat -> ByteArray
def rtBytesSize     : UInt64 := 56 -- ByteArray -> Nat
def rtBytesGet      : UInt64 := 57 -- (ba, idx) -> UInt8
def rtBytesSet      : UInt64 := 58 -- (ba, idx, b) -> ByteArray
def rtBytesPush     : UInt64 := 59 -- (ba, b) -> ByteArray
def rtBytesExtract  : UInt64 := 60 -- (ba, b, e) -> ByteArray
def rtBytesCopySlice : UInt64 := 61 -- (src, sOff, dst, dOff, len) -> ByteArray
def rtStrOfList     : UInt64 := 62 -- List Char -> String (0x7F02)
def rtStrToList     : UInt64 := 63 -- String -> List Char
def rtStrUtf8Size   : UInt64 := 64 -- String -> Nat
def rtStrGetUtf8    : UInt64 := 65 -- (s, idx) -> UInt8
def rtStrPush       : UInt64 := 66 -- (s, c) -> String
def rtStrAppend     : UInt64 := 67 -- (a, b) -> String
def rtStrBeq        : UInt64 := 68 -- (a, b) -> Bool
def rtCharOfNat     : UInt64 := 69 -- Nat -> Char
def rtIxosYield     : UInt64 := 70 -- external `ixos_yield` (for --ixos-fuel)
def rtIxosSlabAlloc : UInt64 := 71 -- external `ixos_slab_alloc` (for --ixos-slab)
def rtNatDecEq      : UInt64 := 72 -- alias -> rtNatBeq
def rtNatDecLe      : UInt64 := 73 -- alias -> rtNatBle
def rtNatDecLt      : UInt64 := 74 -- alias -> rtNatBlt
def rtStrOfByteArray : UInt64 := 75 -- identity (0x7F02)
def rtStrToByteArray : UInt64 := 76 -- identity (0x7F02)
def rtByteArrayEmpty : UInt64 := 77 -- () -> empty ByteArray
def rtListLength     : UInt64 := 78 -- optional fast path
def rtCount          : UInt64 := 79

/-! ## 2. Callee Interface Signatures (`CalleeSig`, Zero Implementation Bytes!) -/

/-- Classification of a referenced constant (`c.refs[i]`) for isolated compilation. -/
def sigKindErased : UInt64 := 0
def sigKindFn     : UInt64 := 1
def sigKindCtor   : UInt64 := 2
def sigKindInd    : UInt64 := 3
def sigKindPrim   : UInt64 := 4
def sigKindLazy   : UInt64 := 5
def sigKindRecr   : UInt64 := 6

/-- Inline lazy-head tags (`CalleeSig.kind == sigKindLazy`). -/
def lazyIte        : UInt64 := 1
def lazyDite       : UInt64 := 2
def lazyCond       : UInt64 := 3
def lazyBoolAnd    : UInt64 := 4
def lazyBoolOr     : UInt64 := 5
def lazyOptionGetD : UInt64 := 6
def lazyAbsurd     : UInt64 := 7
def lazyEqCast     : UInt64 := 8
def lazyEagerRed   : UInt64 := 9
def lazyCasesOn    : UInt64 := 10
def lazyNatCasesOn : UInt64 := 11
def lazyBoolDcond  : UInt64 := 12
def lazyDecByCases : UInt64 := 13
def lazyOrdThen    : UInt64 := 14

/-- Body-independent interface signature of a referenced Ixon constant.
- `kind`: one of `sigKind*` (`0..6`).
- `arity`: erased runtime parameter count (for `fn`/`prim`/`lazy`/`recr`), OR kept field count (for `ctor`), OR ctor count (for `ind`).
- `totalParams`: total source telescope parameters (kept + erased) for `fn`/`ctor`/`prim`/`lazy`/`recr`; `ind.params` for `ind`.
- `aux0`: `cidx` (for `ctor`), `rtId` (for `prim`), `lazyKind` (for `lazy`), `numMotives` (for `recr`), `flags` (for `ind`: bit0=unboxed, bit1=isNat, bit2=isBool, bit3=isArray, bit4=isByteArray, bit5=isString).
- `aux1`: `wordBits` (`8|16|32|64`) for word `prim`, `ctor.numParams` for `ctor`, `numMinors` for `recr`, `casesOn` major-arg-index for `lazyCasesOn`.
- `aux2`: `ctor.numFields` for `ctor`, `numIndices` for `recr`, `unboxed` flag (`0|1`) for `ctor`, `casesOn` numCtors for `lazyCasesOn`.
- `paramMask`: bit `i` (`0..63`) = `1` iff source param `i` (or field `i` for `ctor`/`ind` ctor 0) is kept at runtime.
- `extraMeta`: optional extra bytes (e.g. `fieldMap` for `ind` > 64 fields, or per-minor kept field counts `[k_0, k_1, ...]` for `lazyCasesOn` / `recr`). -/
structure CalleeSig where
  kind        : UInt64
  arity       : UInt64
  totalParams : UInt64
  aux0        : UInt64
  aux1        : UInt64
  aux2        : UInt64
  paramMask   : UInt64
  extraMeta   : List UInt8
  returnsProp : Bool := false

def erasedSig : CalleeSig :=
  { kind := sigKindErased, arity := 0, totalParams := 0
    aux0 := 0, aux1 := 0, aux2 := 0, paramMask := 0, extraMeta := [], returnsProp := false }

/-! ## 3. Relocatable `.ixobj` Structures (`UnitEntry`, `UnitFixup`, `UnitObj`) -/

/-- Entrypoint exported by a single compiled unit (`subIdx` matches `muts` index, or `0` for standalone). -/
structure UnitEntry where
  subIdx         : UInt64
  arity          : UInt64
  textOff        : UInt64
  isLocalClosure : UInt64 -- 0 = public unit entry, 1 = internal lambda-lifted closure

/-- Fixup kinds inside a relocatable `.ixobj`. -/
def fixCallRef    : UInt64 := 0 -- 4B `call rel32` to `c.refs[refIdx]` at `calleeProf`
def fixJmpRef     : UInt64 := 1 -- 4B `jmp rel32` tail-call to `c.refs[refIdx]` at `calleeProf`
def fixFnIdRef    : UInt64 := 2 -- 4B `mov imm32` patched with `fnId` of `c.refs[refIdx]` at `calleeProf`
def fixLocalFnId  : UInt64 := 3 -- 4B `mov imm32` patched with `fnId` of `entries[refIdx]`
def fixRodataRel  : UInt64 := 4 -- 4B RIP-relative disp32 to unit `.rodata + refIdx`
def fixRtCall     : UInt64 := 5 -- 4B `call rel32` to built-in runtime `rtId = refIdx`
def fixRtJmp      : UInt64 := 6 -- 4B `jmp rel32` to built-in runtime `rtId = refIdx`

structure UnitFixup where
  kind       : UInt64
  patchOff   : UInt64
  targetIdx  : UInt64 -- `refIdx`, `entryIdx`, `rodataOff`, or `rtId`
  calleeProf : UInt64 -- universe-zero profile for `fixCallRef`/`fixJmpRef`/`fixFnIdRef`

/-- Complete self-contained per-definition relocatable machine-code object (`"IXDO"\x01`). -/
structure UnitObj where
  abiVer  : UInt64
  flags   : UInt64
  entries : List UnitEntry
  text    : List UInt8
  rodata  : List UInt8
  fixups  : List UnitFixup

/-- Directly referenced `.nat` or `.str` blob attached to a single-unit compile request. -/
structure UnitBlob where
  refIdx : UInt64 -- index in `c.refs`
  bytes  : List UInt8

/-- Single-definition compilation request passed from `ixcc_dev_cli.c` to `devCompileUnitRun`. -/
structure UnitReq where
  flags        : UInt64
  univZeroProf : UInt64
  selfSubIdx   : UInt64 -- `0` for standalone/muts; specific projection index if needed
  selfArity    : UInt64 -- precomputed erased arity (0 if unknown / computed internally)
  selfParamMask : UInt64
  rawConst     : List UInt8 -- raw Ixon v6 constant bytes (starting at `0xC` or `0xD` tag)
  calleeSigs   : List CalleeSig -- 1-to-1 with `c.refs`
  blobs        : List UnitBlob  -- directly referenced `.nat`/`.str` blobs

/-! ## 4. Zero-`NatLib` Little-Endian Binary Codecs & `templateHash` -/

def encU32LE (v : UInt64) : List UInt8 :=
  [ (v &&& 0xFF).toUInt8,
    ((v >>> 8) &&& 0xFF).toUInt8,
    ((v >>> 16) &&& 0xFF).toUInt8,
    ((v >>> 24) &&& 0xFF).toUInt8 ]

def encU64LE (v : UInt64) : List UInt8 :=
  [ (v &&& 0xFF).toUInt8,
    ((v >>> 8) &&& 0xFF).toUInt8,
    ((v >>> 16) &&& 0xFF).toUInt8,
    ((v >>> 24) &&& 0xFF).toUInt8,
    ((v >>> 32) &&& 0xFF).toUInt8,
    ((v >>> 40) &&& 0xFF).toUInt8,
    ((v >>> 48) &&& 0xFF).toUInt8,
    ((v >>> 56) &&& 0xFF).toUInt8 ]

def decU32LE : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let v := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)
    some (v, rest)
  | _ => none

def decU64LE : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let v :=
      b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
    some (v, rest)
  | _ => none

def takeExactU64Go (n : UInt64) (acc : List UInt8) (bs : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  match _h : n.toNat with
  | 0 => some (revAcc [] acc, bs)
  | _ + 1 =>
    match bs with
    | [] => none
    | b :: rest => takeExactU64Go (n - 1) (b :: acc) rest
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

def takeExactU64 (n : UInt64) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  takeExactU64Go n [] bs

/-- Encode a single `CalleeSig` canonically (49 + `extraMeta.length` bytes; bit 7 of byte 0 = `returnsProp`). -/
def encodeCalleeSig (s : CalleeSig) : List UInt8 :=
  let kb : UInt8 := ((s.kind &&& 0x7F) ||| (if s.returnsProp then 0x80 else 0)).toUInt8
  kb ::
    listApp (encU32LE s.arity)
      (listApp (encU32LE s.totalParams)
        (listApp (encU32LE s.aux0)
          (listApp (encU32LE s.aux1)
            (listApp (encU32LE s.aux2)
              (listApp (encU64LE s.paramMask)
                (listApp (encU32LE (listLenU64 s.extraMeta)) s.extraMeta))))))

def decodeCalleeSig : List UInt8 → Option (CalleeSig × List UInt8)
  | kindB :: r0 =>
    match decU32LE r0 with
    | none => none
    | some (arity, r1) =>
      match decU32LE r1 with
      | none => none
      | some (totalParams, r2) =>
        match decU32LE r2 with
        | none => none
        | some (aux0, r3) =>
          match decU32LE r3 with
          | none => none
          | some (aux1, r4) =>
            match decU32LE r4 with
            | none => none
            | some (aux2, r5) =>
              match decU64LE r5 with
              | none => none
              | some (paramMask, r6) =>
                match decU32LE r6 with
                | none => none
                | some (exLen, r7) =>
                  match takeExactU64 exLen r7 with
                  | none => none
                  | some (extraMeta, r8) =>
                    some ({ kind := (kindB &&& 0x7F).toUInt64, arity, totalParams, aux0, aux1, aux2,
                            paramMask, extraMeta, returnsProp := !u8Eq (kindB &&& 0x80) 0 }, r8)
  | [] => none

def encodeCalleeSigItems : List CalleeSig → List UInt8
  | [] => []
  | s :: rest => listApp (encodeCalleeSig s) (encodeCalleeSigItems rest)

def encodeCalleeSigList (xs : List CalleeSig) : List UInt8 :=
  listApp (encU32LE (listLenU64 xs)) (encodeCalleeSigItems xs)

def decodeCalleeSigListGo (n : UInt64) (acc : List CalleeSig) (bs : List UInt8) :
    Option (List CalleeSig × List UInt8) :=
  match _h : n.toNat with
  | 0 => some (revAcc [] acc, bs)
  | _ + 1 =>
    match decodeCalleeSig bs with
    | none => none
    | some (s, rest) => decodeCalleeSigListGo (n - 1) (s :: acc) rest
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

def encodeUnitBlob (b : UnitBlob) : List UInt8 :=
  listApp (encU32LE b.refIdx) (listApp (encU32LE (listLenU64 b.bytes)) b.bytes)

def encodeUnitBlobItems : List UnitBlob → List UInt8
  | [] => []
  | b :: rest => listApp (encodeUnitBlob b) (encodeUnitBlobItems rest)

def encodeUnitBlobList (xs : List UnitBlob) : List UInt8 :=
  listApp (encU32LE (listLenU64 xs)) (encodeUnitBlobItems xs)

def decodeUnitBlob (bs : List UInt8) : Option (UnitBlob × List UInt8) :=
  match decU32LE bs with
  | none => none
  | some (refIdx, r1) =>
    match decU32LE r1 with
    | none => none
    | some (len, r2) =>
      match takeExactU64 len r2 with
      | none => none
      | some (bytes, r3) => some ({ refIdx, bytes }, r3)

def decodeUnitBlobListGo (n : UInt64) (acc : List UnitBlob) (bs : List UInt8) :
    Option (List UnitBlob × List UInt8) :=
  match _h : n.toNat with
  | 0 => some (revAcc [] acc, bs)
  | _ + 1 =>
    match decodeUnitBlob bs with
    | none => none
    | some (b, rest) => decodeUnitBlobListGo (n - 1) (b :: acc) rest
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

def encodeUnitEntry (e : UnitEntry) : List UInt8 :=
  listApp (encU32LE e.subIdx)
    (listApp (encU32LE e.arity)
      (listApp (encU32LE e.textOff) [(e.isLocalClosure &&& 1).toUInt8]))

def decodeUnitEntry (bs : List UInt8) : Option (UnitEntry × List UInt8) :=
  match decU32LE bs with
  | none => none
  | some (subIdx, r1) =>
    match decU32LE r1 with
    | none => none
    | some (arity, r2) =>
      match decU32LE r2 with
      | none => none
      | some (textOff, r3) =>
        match r3 with
        | b :: r4 => some ({ subIdx, arity, textOff, isLocalClosure := b.toUInt64 }, r4)
        | [] => none

def encodeUnitEntryItems : List UnitEntry → List UInt8
  | [] => []
  | e :: rest => listApp (encodeUnitEntry e) (encodeUnitEntryItems rest)

def decodeUnitEntryListGo (n : UInt64) (acc : List UnitEntry) (bs : List UInt8) :
    Option (List UnitEntry × List UInt8) :=
  match _h : n.toNat with
  | 0 => some (revAcc [] acc, bs)
  | _ + 1 =>
    match decodeUnitEntry bs with
    | none => none
    | some (e, rest) => decodeUnitEntryListGo (n - 1) (e :: acc) rest
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

def encodeUnitFixup (f : UnitFixup) : List UInt8 :=
  (f.kind &&& 0xFF).toUInt8 ::
    listApp (encU32LE f.patchOff) (listApp (encU32LE f.targetIdx) (encU64LE f.calleeProf))

def decodeUnitFixup : List UInt8 → Option (UnitFixup × List UInt8)
  | k :: r0 =>
    match decU32LE r0 with
    | none => none
    | some (patchOff, r1) =>
      match decU32LE r1 with
      | none => none
      | some (targetIdx, r2) =>
        match decU64LE r2 with
        | none => none
        | some (calleeProf, r3) =>
          some ({ kind := k.toUInt64, patchOff, targetIdx, calleeProf }, r3)
  | [] => none

def encodeUnitFixupItems : List UnitFixup → List UInt8
  | [] => []
  | f :: rest => listApp (encodeUnitFixup f) (encodeUnitFixupItems rest)

def decodeUnitFixupListGo (n : UInt64) (acc : List UnitFixup) (bs : List UInt8) :
    Option (List UnitFixup × List UInt8) :=
  match _h : n.toNat with
  | 0 => some (revAcc [] acc, bs)
  | _ + 1 =>
    match decodeUnitFixup bs with
    | none => none
    | some (f, rest) => decodeUnitFixupListGo (n - 1) (f :: acc) rest
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Encode a relocatable `.ixobj` (`"IXDO"\x01`). -/
def encodeUnitObj (o : UnitObj) : List UInt8 :=
  0x49 :: 0x58 :: 0x44 :: 0x4F :: 0x01 ::
    listApp (encU32LE o.abiVer)
      (listApp (encU32LE o.flags)
        (listApp (encU32LE (listLenU64 o.entries))
          (listApp (encU32LE (listLenU64 o.text))
            (listApp (encU32LE (listLenU64 o.rodata))
              (listApp (encU32LE (listLenU64 o.fixups))
                (listApp (encodeUnitEntryItems o.entries)
                  (listApp o.text (listApp o.rodata (encodeUnitFixupItems o.fixups)))))))))

/-- Decode a relocatable `.ixobj` (`"IXDO"\x01`), failing closed on malformed input or trailing bytes. -/
def decodeUnitObj : List UInt8 → Option UnitObj
  | 0x49 :: 0x58 :: 0x44 :: 0x4F :: 0x01 :: r0 =>
    match decU32LE r0 with
    | none => none
    | some (abiVer, r1) =>
      match decU32LE r1 with
      | none => none
      | some (flags, r2) =>
        match decU32LE r2 with
        | none => none
        | some (nEnt, r3) =>
          match decU32LE r3 with
          | none => none
          | some (textLen, r4) =>
            match decU32LE r4 with
            | none => none
            | some (roLen, r5) =>
              match decU32LE r5 with
              | none => none
              | some (nFix, r6) =>
                match decodeUnitEntryListGo nEnt [] r6 with
                | none => none
                | some (entries, r7) =>
                  match takeExactU64 textLen r7 with
                  | none => none
                  | some (text, r8) =>
                    match takeExactU64 roLen r8 with
                    | none => none
                    | some (rodata, r9) =>
                      match decodeUnitFixupListGo nFix [] r9 with
                      | none => none
                      | some (fixups, []) =>
                        some { abiVer, flags, entries, text, rodata, fixups }
                      | some (_, _ :: _) => none
  | _ => none

/-- Decode a single-definition `UnitReq` sent from `ixcc_dev_cli.c`. -/
def decodeUnitReq (bs : List UInt8) : Option UnitReq :=
  match decU32LE bs with
  | none => none
  | some (flags, r1) =>
    match decU64LE r1 with
    | none => none
    | some (univZeroProf, r2) =>
      match decU32LE r2 with
      | none => none
      | some (selfSubIdx, r3) =>
        match decU32LE r3 with
        | none => none
        | some (selfArity, r4) =>
          match decU64LE r4 with
          | none => none
          | some (selfParamMask, r5) =>
            match decU32LE r5 with
            | none => none
            | some (constLen, r6) =>
              match takeExactU64 constLen r6 with
              | none => none
              | some (rawConst, r7) =>
                match decU32LE r7 with
                | none => none
                | some (nSigs, r8) =>
                  match decodeCalleeSigListGo nSigs [] r8 with
                  | none => none
                  | some (calleeSigs, r9) =>
                    match decU32LE r9 with
                    | none => none
                    | some (nBlobs, r10) =>
                      match decodeUnitBlobListGo nBlobs [] r10 with
                      | none => none
                      | some (blobs, []) =>
                        some { flags, univZeroProf, selfSubIdx, selfArity, selfParamMask,
                               rawConst, calleeSigs, blobs }
                      | some (_, _ :: _) => none

/-- Canonical **Template Hash** for per-Ixon-definition content caching!
Hashes `(domain, abiVer, flags, univZeroProf, rawBodyWithoutRefs, calleeSigs, blobs)` via
pure-Ix BLAKE3-256. Deliberately omits `c.refs : Array Address` so changing a callee's
implementation (while preserving its `CalleeSig`) produces the **exact same `templateHash`**
and hits the cache without recompiling callers. -/
def computeTemplateHash (flags univZeroProf : UInt64) (rawBodyWithoutRefs : List UInt8)
    (calleeSigs : List CalleeSig) (blobs : List UnitBlob) : Hash256 :=
  blake3Bytes
    (listApp (bytesOfStr "IXDEV-OBJ-V1")
      (listApp (encU32LE devAbiVersion)
        (listApp (encU32LE flags)
          (listApp (encU64LE univZeroProf)
            (listApp (encU32LE (listLenU64 rawBodyWithoutRefs))
              (listApp rawBodyWithoutRefs
                (listApp (encodeCalleeSigList calleeSigs) (encodeUnitBlobList blobs))))))))

end IxOS.DevCompiler.Abi
