import IxOS.Format
import IxOS.ElfPack
import IxOS.StandaloneElf

/-!
# Self-Hosted Pure-Ix `.ixsip` / Standalone ELF64 Compiler Entrypoint (`IxOS.NativeCompile`)

Single pure-Ix, zero-`NatLib`, panic-free `.placed` entrypoint (`nativeCompileRun`) wrapping
`IxOS.ElfPack.packElfObject`, `IxOS.ElfPack.encodeImageFast`, `IxOS.ElfPack.validateImageFast`,
and `IxOS.StandaloneElf.emitStandaloneElf` together with a zero-`NatLib` `.ixsip` wire decoder
(`decodeImageFast`) behind a canonical little-endian binary request/response envelope.

Compiled directly to freestanding x86-64 machine code by plain `ixcc compile --replay-only`
(no `--ixos-slab`, no `--ixos-fuel`, zero `NatLib`, zero undefined symbols) and linked into the
100% static zero-libc CLI `IxOS/.lake/build/bin/ixos-compile-native`.

## Binary Request Envelope (Little-Endian, Zero Trailing Bytes)

- `u8  cmd`: `0 = pack`, `1 = elf`, `2 = inspect`
- `u32 flags`: bit 0 = `--no-init` (`initSymbol? := none`), bit 1 = emit standalone ELF
- `u32 minStackBytes`
- `u32 entryIdx` (for `elf`)
- `u8  isaTag`: `0 = base`, `1 = sse42`, `2 = avx2`, `3 = scalar`
- `u8  policyTag`: `0 = immortal`, `1 = zero-rc`, `2 = plain-rc`
- `u32 initSymLen` + `initSymLen` UTF-8 bytes (0 bytes without `--no-init` => `some "cx_init"`)
- `u32 numExports` + repeated export entries:
  - `u32 symLen` + `symLen` UTF-8 bytes
  - `4 × u64` `targetAddr` (`w0..w3`)
  - `u8 kindByte`: low 7 bits = `EntryKind` (`0=pure, 1=monadic, 2=monadicStep, 3=actor`);
    bit 7 (`0x80`) = derive `targetAddr` via `IxOS.ElfPack.devDigestOfName`
  - `4 × u64` `retType` (`w0..w3`)
  - `u32 numParams` + repeated `(u8 paramKindTag, 4 × u64 typeAddr)`
- `u32 payloadLen` + `payloadLen` raw input bytes (`.o` for `pack`, `.ixsip` for `elf`/`inspect`)

## Binary Response Envelope (Little-Endian)

- `u8  status`: `0 = ok`, `1 = error`
- `u32 msgLen` + UTF-8 diagnostic or error message bytes
- `u32 primaryLen` + primary output bytes (`.ixsip` for `pack`, `.elf` for `elf`, empty for `inspect`)
- `u32 secondaryLen` + optional standalone `.elf` bytes (for `pack` with bit 1 set)
-/

set_option autoImplicit false

namespace IxOS.NativeCompile

open IxOS
open IxOS.Format
open IxOS.ElfPack
open IxOS.StandaloneElf

/-- 2-constructor non-Nat-shaped tag keeping multi-call helpers out-of-line in `IxCC`
so `IxCC` lowers each decoder/dispatcher stage as a compact standalone function. -/
private inductive Step2 where
  | stop
  | go (dummy : UInt64) (next : Step2)

/-! ## Pure `UInt64` / `UInt8` Sequential Readers & Tag Decoders (Zero `NatLib`) -/

private def readU8 : List UInt8 → Option (UInt8 × List UInt8)
  | b :: rest => some (b, rest)
  | [] => none

private def readU16Go (f : Step2) (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  match f with
  | .stop =>
    match bs with
    | b0 :: b1 :: rest => some (b0.toUInt64 ||| (b1.toUInt64 <<< 8), rest)
    | _ => none
  | .go _ s => readU16Go s bs

private def readU16 (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  readU16Go .stop bs

private def readU32Go (f : Step2) (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  match f with
  | .stop =>
    match bs with
    | b0 :: b1 :: b2 :: b3 :: rest =>
      some (
        b0.toUInt64 |||
        (b1.toUInt64 <<< 8) |||
        (b2.toUInt64 <<< 16) |||
        (b3.toUInt64 <<< 24),
        rest)
    | _ => none
  | .go _ s => readU32Go s bs

private def readU32 (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  readU32Go .stop bs

private def readU64Go (f : Step2) (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  match f with
  | .stop =>
    match readU32 bs with
    | none => none
    | some (lo, r1) =>
      match readU32 r1 with
      | none => none
      | some (hi, r2) => some (lo ||| (hi <<< 32), r2)
  | .go _ s => readU64Go s bs

private def readU64 (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  readU64Go .stop bs

private def readDigestGo (f : Step2) (bs : List UInt8) : Option (Digest × List UInt8) :=
  match f with
  | .stop =>
    match readU64 bs with
    | none => none
    | some (w0, r1) =>
      match readU64 r1 with
      | none => none
      | some (w1, r2) =>
        match readU64 r2 with
        | none => none
        | some (w2, r3) =>
          match readU64 r3 with
          | none => none
          | some (w3, r4) => some ({ w0, w1, w2, w3 }, r4)
  | .go _ s => readDigestGo s bs

private def readDigest (bs : List UInt8) : Option (Digest × List UInt8) :=
  readDigestGo .stop bs

private def readBytesGo (f : Step2) (n : UInt64) (bs : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  match f with
  | .stop =>
    match takeU64Rev n [] bs with
    | none => none
    | some (rev, rem) => some (listRev rev, rem)
  | .go _ s => readBytesGo s n bs

private def readBytes (n : UInt64) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  readBytesGo .stop n bs

private def readManyGo {α : Type} (dec : List UInt8 → Option (α × List UInt8))
    (rem : UInt64) (accRev : List α) (bs : List UInt8) : Option (List α × List UInt8) :=
  match _h : rem.toNat with
  | 0 => some (listRev accRev, bs)
  | _ + 1 =>
    match dec bs with
    | none => none
    | some (x, rest) => readManyGo dec (rem - 1) (x :: accRev) rest
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by rw [_h]; exact Nat.succ_pos _)

private def isaOfU8Go (f : Step2) (b : UInt8) : Option IsaTier :=
  match f with
  | .stop =>
    if u8Eq b 0 then some .x86_64_base
    else if u8Eq b 1 then some .x86_64_sse42
    else if u8Eq b 2 then some .x86_64_avx2
    else if u8Eq b 3 then some .x86_64_scalarOnly
    else none
  | .go _ s => isaOfU8Go s b

private def isaOfU8? (b : UInt8) : Option IsaTier :=
  isaOfU8Go .stop b

private def policyOfU8Go (f : Step2) (b : UInt8) : Option CompilePolicyTag :=
  match f with
  | .stop =>
    if u8Eq b 0 then some .immortal
    else if u8Eq b 1 then some .zeroRc
    else if u8Eq b 2 then some .plainRc
    else none
  | .go _ s => policyOfU8Go s b

private def policyOfU8? (b : UInt8) : Option CompilePolicyTag :=
  policyOfU8Go .stop b

private def entryKindOfU8Go (f : Step2) (b : UInt8) : Option EntryKind :=
  match f with
  | .stop =>
    if u8Eq b 0 then some .pure
    else if u8Eq b 1 then some .monadic
    else if u8Eq b 2 then some .monadicStep
    else if u8Eq b 3 then some .actor
    else none
  | .go _ s => entryKindOfU8Go s b

private def entryKindOfU8? (b : UInt8) : Option EntryKind :=
  entryKindOfU8Go .stop b

private def paramSpecOfU8Go (f : Step2) (tag : UInt8) (ta : Digest) : Option ParamSpec :=
  match f with
  | .stop =>
    if u8Eq tag 0 then some (.inlineWord ta)
    else if u8Eq tag 1 then some (.frozen ta)
    else if u8Eq tag 2 then some (.owned ta)
    else if u8Eq tag 3 then some (.chanSend ta)
    else if u8Eq tag 4 then some (.chanRecv ta)
    else none
  | .go _ s => paramSpecOfU8Go s tag ta

private def paramSpecOfU8? (tag : UInt8) (ta : Digest) : Option ParamSpec :=
  paramSpecOfU8Go .stop tag ta

private def stubOfU8Go (f : Step2) (b : UInt8) : Option StubId :=
  match f with
  | .stop =>
    if u8Eq b 0 then some .yield
    else if u8Eq b 1 then some .slabAlloc
    else if u8Eq b 2 then some .slabFree
    else if u8Eq b 3 then some .ipcSend
    else if u8Eq b 4 then some .ipcRecv
    else if u8Eq b 5 then some .freezeArena
    else if u8Eq b 6 then some .dropArena
    else if u8Eq b 7 then some .io
    else if u8Eq b 8 then some .exit
    else if u8Eq b 9 then some .lookupEntry
    else if u8Eq b 10 then some .spawn
    else if u8Eq b 11 then some .kill
    else if u8Eq b 12 then some .loadCode
    else if u8Eq b 13 then some .openChan
    else if u8Eq b 14 then some .spawnTyped
    else if u8Eq b 15 then some .ipcRecvAny
    else if u8Eq b 16 then some .openChanPeer
    else none
  | .go _ s => stubOfU8Go s b

private def stubOfU8? (b : UInt8) : Option StubId :=
  stubOfU8Go .stop b

/-! ## Zero-`NatLib` Formatting Helpers (Exact Parity with `IxOSCompile.Main`) -/

private def hexNibByte (nib : UInt64) : UInt8 :=
  let n := nib &&& 0xF
  if u64Lt n 10 then (48 : UInt8) + n.toUInt8 else (87 : UInt8) + n.toUInt8

private def pushU64Hex16Go (rem shift v : UInt64) (accRev : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => accRev
  | _ + 1 =>
    let b := hexNibByte (v >>> shift)
    pushU64Hex16Go (rem - 1) (shift - 4) v (b :: accRev)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by rw [_h]; exact Nat.succ_pos _)

private def digestToHexGo (f : Step2) (d : Digest) : String :=
  match f with
  | .stop =>
    let a0 := pushU64Hex16Go 16 60 d.w0 []
    let a1 := pushU64Hex16Go 16 60 d.w1 a0
    let a2 := pushU64Hex16Go 16 60 d.w2 a1
    let a3 := pushU64Hex16Go 16 60 d.w3 a2
    strOfBytes (listRev a3)
  | .go _ s => digestToHexGo s d

private def digestToHexStr (d : Digest) : String :=
  digestToHexGo .stop d

private def boolStr : Bool → String
  | true => "true"
  | false => "false"

private def isaReprStr : IsaTier → String
  | .x86_64_base       => "IxOS.Format.IsaTier.x86_64_base"
  | .x86_64_sse42      => "IxOS.Format.IsaTier.x86_64_sse42"
  | .x86_64_avx2       => "IxOS.Format.IsaTier.x86_64_avx2"
  | .x86_64_scalarOnly => "IxOS.Format.IsaTier.x86_64_scalarOnly"

private def policyReprStr : CompilePolicyTag → String
  | .immortal => "IxOS.Format.CompilePolicyTag.immortal"
  | .zeroRc   => "IxOS.Format.CompilePolicyTag.zeroRc"
  | .plainRc  => "IxOS.Format.CompilePolicyTag.plainRc"

private def entryKindReprStr : EntryKind → String
  | .pure        => "IxOS.EntryKind.pure"
  | .monadic     => "IxOS.EntryKind.monadic"
  | .monadicStep => "IxOS.EntryKind.monadicStep"
  | .actor       => "IxOS.EntryKind.actor"

/-! ## Zero-`NatLib` `.ixsip` Wire Decoder (`decodeImageFast`) -/

private def readRelocFast (bs : List UInt8) : Option (StubReloc × List UInt8) :=
  match readU32 bs with
  | none => none
  | some (off, r1) =>
    match readU8 r1 with
    | none => none
    | some (sb, r2) =>
      match stubOfU8? sb with
      | none => none
      | some stub => some ({ textOffset := off.toUInt32, stub := stub }, r2)

private def readBoundaryTypeFast (bs : List UInt8) : Option (CanonicalTypeAbi × List UInt8) :=
  match readDigest bs with
  | none => none
  | some (ta, r1) =>
    match readU8 r1 with
    | none => none
    | some (fb, r2) =>
      if !u8Eq fb 0 && !u8Eq fb 1 then none
      else
        match readU32 r2 with
        | none => none
        | some (ver, r3) =>
          some ({ typeAddr := ta, firstOrder := u8Eq fb 1, abiVersion := ver.toUInt32.toNat }, r3)

private def readParamSpecFast (bs : List UInt8) : Option (ParamSpec × List UInt8) :=
  match readU8 bs with
  | none => none
  | some (tag, r1) =>
    match readDigest r1 with
    | none => none
    | some (ta, r2) =>
      match paramSpecOfU8? tag ta with
      | none => none
      | some p => some (p, r2)

private def readEntrySpecFast (bs : List UInt8) : Option (EntrySpec × List UInt8) :=
  match readDigest bs with
  | none => none
  | some (ta, r1) =>
    match readU32 r1 with
    | none => none
    | some (off, r2) =>
      match readU8 r2 with
      | none => none
      | some (kb, r3) =>
        match entryKindOfU8? kb with
        | none => none
        | some kind =>
          match readU32 r3 with
          | none => none
          | some (pCnt, r4) =>
            match readManyGo readParamSpecFast pCnt [] r4 with
            | none => none
            | some (params, r5) =>
              match readDigest r5 with
              | none => none
              | some (retTy, r6) =>
                some ({ targetAddr := ta
                        textOffset := off.toUInt32
                        kind := kind
                        params := params
                        retType := retTy }, r6)

private def readProofBodyGo (f : Step2) (tag : UInt8) (bs : List UInt8) :
    Option (AdmissionProof × List UInt8) :=
  match f with
  | .stop =>
    if u8Eq tag 0 then
      some (.devUnsigned, bs)
    else if u8Eq tag 1 then
      match readU32 bs with
      | none => none
      | some (claimLen, r1) =>
        match readBytes claimLen r1 with
        | none => none
        | some (claim, r2) =>
          match readU32 r2 with
          | none => none
          | some (certLen, r3) =>
            match readBytes certLen r3 with
            | none => none
            | some (cert, r4) => some (.recheckCert claim cert, r4)
    else if u8Eq tag 2 then
      match readU32 bs with
      | none => none
      | some (claimLen, r1) =>
        match readBytes claimLen r1 with
        | none => none
        | some (claim, r2) =>
          match readDigest r2 with
          | none => none
          | some (vk, r3) =>
            match readU32 r3 with
            | none => none
            | some (proofLen, r4) =>
              match readBytes proofLen r4 with
              | none => none
              | some (proof, r5) => some (.starkProof claim vk proof, r5)
    else none
  | .go _ s => readProofBodyGo s tag bs

private structure IxSipHeader where
  version       : UInt16
  isa           : IsaTier
  policy        : CompilePolicyTag
  initOffset    : UInt32
  minStackBytes : UInt32
  envRoot       : Digest
  entryCnt      : UInt64
  textLen       : UInt64
  rodataLen     : UInt64
  relocCnt      : UInt64
  btCnt         : UInt64
  proofTag      : UInt8

private def checkZeroBytes (n : UInt64) (bs : List UInt8) : Option (List UInt8) :=
  match _h : n.toNat with
  | 0 => some bs
  | _ + 1 =>
    match bs with
    | b :: rest => if u8Eq b 0 then checkZeroBytes (n - 1) rest else none
    | [] => none
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by rw [_h]; exact Nat.succ_pos _)

private def decodeHeader1Go (f : Step2) (bs : List UInt8) :
    Option (UInt16 × IsaTier × CompilePolicyTag × UInt32 × UInt32 × Digest × List UInt8) :=
  match f with
  | .stop =>
    match readU32 bs with
    | none => none
    | some (magicW, r0) =>
      -- "IXSP" LE = 0x50535849
      if !u64Eq magicW 0x50535849 then none
      else
        match readU16 r0 with
        | none => none
        | some (ver, r1) =>
          match readU8 r1 with
          | none => none
          | some (isaB, r2) =>
            match isaOfU8? isaB with
            | none => none
            | some isa =>
              match readU8 r2 with
              | none => none
              | some (polB, r3) =>
                match policyOfU8? polB with
                | none => none
                | some pol =>
                  match readU32 r3 with
                  | none => none
                  | some (initOff, r4) =>
                    match readU32 r4 with
                    | none => none
                    | some (minStack, r5) =>
                      match readDigest r5 with
                      | none => none
                      | some (envRoot, r6) =>
                        some (ver.toUInt16, isa, pol, initOff.toUInt32, minStack.toUInt32, envRoot, r6)
  | .go _ s => decodeHeader1Go s bs

private def decodeHeader2Go (f : Step2) (bs : List UInt8) :
    Option (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt8 × List UInt8) :=
  match f with
  | .stop =>
    match readU32 bs with
    | none => none
    | some (entryCnt, r7) =>
      match readU32 r7 with
      | none => none
      | some (textLen, r8) =>
        match readU32 r8 with
        | none => none
        | some (rodataLen, r9) =>
          match readU32 r9 with
          | none => none
          | some (relocCnt, r10) =>
            match readU32 r10 with
            | none => none
            | some (btCnt, r11) =>
              match readU8 r11 with
              | none => none
              | some (proofTag, r12) =>
                match checkZeroBytes 7 r12 with
                | none => none
                | some r13 =>
                  some (entryCnt, textLen, rodataLen, relocCnt, btCnt, proofTag, r13)
  | .go _ s => decodeHeader2Go s bs

private def decodeImageBodyGo (f : Step2) (hdr : IxSipHeader) (r13 : List UInt8) :
    Option IxSipImage :=
  match f with
  | .stop =>
    match readBytes hdr.textLen r13 with
    | none => none
    | some (text, r14) =>
      match readBytes hdr.rodataLen r14 with
      | none => none
      | some (rodata, r15) =>
        match readManyGo readRelocFast hdr.relocCnt [] r15 with
        | none => none
        | some (relocs, r16) =>
          match readManyGo readBoundaryTypeFast hdr.btCnt [] r16 with
          | none => none
          | some (bts, r17) =>
            match readManyGo readEntrySpecFast hdr.entryCnt [] r17 with
            | none => none
            | some (entries, r18) =>
              match readProofBodyGo .stop hdr.proofTag r18 with
              | none => none
              | some (proof, rest) =>
                match rest with
                | [] =>
                  some
                    { version := hdr.version
                      isa := hdr.isa
                      policy := hdr.policy
                      initOffset := hdr.initOffset
                      minStackBytes := hdr.minStackBytes
                      envRoot := hdr.envRoot
                      entries := entries
                      text := text
                      rodata := rodata
                      relocs := relocs
                      boundaryTypes := bts
                      proof := proof }
                | _ :: _ => none
  | .go _ s => decodeImageBodyGo s hdr r13

/-- Strict `O(N)`, `O(1)`-stack, zero-`NatLib` `.ixsip` wire decoder matching
`IxOS.Format.decodeImage` byte-for-byte. -/
def decodeImageFast (bs : List UInt8) : Option IxSipImage :=
  match decodeHeader1Go .stop bs with
  | none => none
  | some (ver, isa, pol, initOff, minStack, envRoot, r6) =>
    match decodeHeader2Go .stop r6 with
    | none => none
    | some (entryCnt, textLen, rodataLen, relocCnt, btCnt, proofTag, r13) =>
      let hdr : IxSipHeader :=
        { version := ver
          isa := isa
          policy := pol
          initOffset := initOff
          minStackBytes := minStack
          envRoot := envRoot
          entryCnt := entryCnt
          textLen := textLen
          rodataLen := rodataLen
          relocCnt := relocCnt
          btCnt := btCnt
          proofTag := proofTag }
      decodeImageBodyGo .stop hdr r13

/-! ## Binary Request & Response Envelope Framing -/

private structure NativeCompileReq where
  cmd           : UInt8
  flags         : UInt64
  minStackBytes : UInt32
  entryIdx      : UInt64
  isa           : IsaTier
  policy        : CompilePolicyTag
  initSymbol?   : Option String
  exports       : List ExportRequest
  payload       : List UInt8

private def readExportReq (bs : List UInt8) : Option (ExportRequest × List UInt8) :=
  match readU32 bs with
  | none => none
  | some (symLen, r1) =>
    match readBytes symLen r1 with
    | none => none
    | some (symBytes, r2) =>
      let sym := strOfBytes symBytes
      match readDigest r2 with
      | none => none
      | some (targetRaw, r3) =>
        match readU8 r3 with
        | none => none
        | some (kindByte, r4) =>
          match entryKindOfU8? (kindByte &&& 0x7F) with
          | none => none
          | some kind =>
            let target :=
              if u8Eq (kindByte &&& 0x80) 0 then targetRaw else devDigestOfName sym
            match readDigest r4 with
            | none => none
            | some (retType, r5) =>
              match readU32 r5 with
              | none => none
              | some (numParams, r6) =>
                match readManyGo readParamSpecFast numParams [] r6 with
                | none => none
                | some (params, r7) =>
                  some ({ symbol := sym
                          targetAddr := target
                          kind := kind
                          params := params
                          retType := retType }, r7)

private def decodeReqHeadGo (f : Step2) (bs : List UInt8) :
    Option (UInt8 × UInt64 × UInt32 × UInt64 × IsaTier × CompilePolicyTag × List UInt8) :=
  match f with
  | .stop =>
    match readU8 bs with
    | none => none
    | some (cmd, r1) =>
      match readU32 r1 with
      | none => none
      | some (flags, r2) =>
        match readU32 r2 with
        | none => none
        | some (minStack, r3) =>
          match readU32 r3 with
          | none => none
          | some (entryIdx, r4) =>
            match readU8 r4 with
            | none => none
            | some (isaTag, r5) =>
              match isaOfU8? isaTag with
              | none => none
              | some isa =>
                match readU8 r5 with
                | none => none
                | some (policyTag, r6) =>
                  match policyOfU8? policyTag with
                  | none => none
                  | some policy =>
                    some (cmd, flags, minStack.toUInt32, entryIdx, isa, policy, r6)
  | .go _ s => decodeReqHeadGo s bs

private def decodeRequestGo (f : Step2) (bs : List UInt8) : Option NativeCompileReq :=
  match f with
  | .stop =>
    match decodeReqHeadGo .stop bs with
    | none => none
    | some (cmd, flags, minStack, entryIdx, isa, policy, r6) =>
      match readU32 r6 with
      | none => none
      | some (initSymLen, r7) =>
        match readBytes initSymLen r7 with
        | none => none
        | some (initSymBytes, r8) =>
          let initSymbol? : Option String :=
            if !u64Eq (flags &&& 1) 0 then none
            else if u64Eq initSymLen 0 then some "cx_init"
            else some (strOfBytes initSymBytes)
          match readU32 r8 with
          | none => none
          | some (numExports, r9) =>
            match readManyGo readExportReq numExports [] r9 with
            | none => none
            | some (exports, r10) =>
              match readU32 r10 with
              | none => none
              | some (payloadLen, r11) =>
                if u64Eq (listLenU64 r11) payloadLen then
                  some
                    { cmd := cmd
                      flags := flags
                      minStackBytes := minStack
                      entryIdx := entryIdx
                      isa := isa
                      policy := policy
                      initSymbol? := initSymbol?
                      exports := exports
                      payload := r11 }
                else none
  | .go _ s => decodeRequestGo s bs

private def encodeResponseGo (f : Step2) (status : UInt8) (msg : String)
    (primary secondary : List UInt8) : ByteArray :=
  match f with
  | .stop =>
    let msgBytes := bytesOfStr msg
    let a0 : List UInt8 := [status]
    let a1 := pushU32LERev (listLenU64 msgBytes).toUInt32 a0
    let a2 := revAcc a1 msgBytes
    let a3 := pushU32LERev (listLenU64 primary).toUInt32 a2
    let a4 := revAcc a3 primary
    let a5 := pushU32LERev (listLenU64 secondary).toUInt32 a4
    let a6 := revAcc a5 secondary
    ByteArray.mk (listRev a6).toArray
  | .go _ s => encodeResponseGo s status msg primary secondary

private def encodeResponse (status : UInt8) (msg : String)
    (primary secondary : List UInt8) : ByteArray :=
  encodeResponseGo .stop status msg primary secondary

/-! ## Command Dispatch (`pack`, `elf`, `inspect`) -/

private def formatPackEntriesGo (accRev : List String) : List (String × Digest) → List String
  | [] => listRev accRev
  | (sym, ta) :: rest =>
    let line := strConcat ["  entry ", sym, " -> ", digestToHexStr ta, "\n"]
    formatPackEntriesGo (line :: accRev) rest

private def formatInspectEntriesGo (accRev : List String) : List EntrySpec → List String
  | [] => listRev accRev
  | e :: rest =>
    let line := strConcat [
      "  entry target=", digestToHexStr e.targetAddr,
      " off=", u64ToDecStr e.textOffset.toUInt64,
      " kind=", entryKindReprStr e.kind,
      " params=", u64ToDecStr (listLenU64 e.params), "\n"]
    formatInspectEntriesGo (line :: accRev) rest

private def runPackGo (f : Step2) (r : NativeCompileReq) : ByteArray :=
  match f with
  | .stop =>
    let opts : PackOptions :=
      { envRoot := { w0 := 0xE0, w1 := 0xE1, w2 := 0xE2, w3 := 0xE3 }
        isa := r.isa
        policy := r.policy
        minStackBytes := r.minStackBytes
        initSymbol? := r.initSymbol?
        exports := r.exports
        boundaryTypes := []
        proof := .devUnsigned }
    match packElfObject (ByteArray.mk r.payload.toArray) opts with
    | .error e =>
      encodeResponse 1 (strConcat ["pack failed: ", e]) [] []
    | .ok (img, names) =>
      let encoded := encodeImageFast img
      let headerLine := strConcat [
        "(", u64ToDecStr (listLenU64 encoded), " bytes, .text=",
        u64ToDecStr (listLenU64 img.text), "B, .rodata=",
        u64ToDecStr (listLenU64 img.rodata), "B, relocs=",
        u64ToDecStr (listLenU64 img.relocs), ", entries=",
        u64ToDecStr (listLenU64 img.entries), ")\n"]
      let msg := strConcat (headerLine :: formatPackEntriesGo [] names)
      let wantElf := !u64Eq (r.flags &&& 2) 0
      if !wantElf then
        encodeResponse 0 msg encoded []
      else
        match emitStandaloneElf img 0 with
        | .error e =>
          encodeResponse 1 (strConcat ["standalone ELF emit failed: ", e]) [] []
        | .ok elfBa =>
          encodeResponse 0 msg encoded elfBa.data.toList
  | .go _ s => runPackGo s r

private def runElfGo (f : Step2) (r : NativeCompileReq) : ByteArray :=
  match f with
  | .stop =>
    match decodeImageFast r.payload with
    | none =>
      encodeResponse 1 "error: failed to decode .ixsip" [] []
    | some img =>
      match emitStandaloneElf img r.entryIdx.toNat with
      | .error e =>
        encodeResponse 1 (strConcat ["error: ", e]) [] []
      | .ok elfBa =>
        encodeResponse 0 "" elfBa.data.toList []
  | .go _ s => runElfGo s r

private def runInspectGo (f : Step2) (r : NativeCompileReq) : ByteArray :=
  match f with
  | .stop =>
    match decodeImageFast r.payload with
    | none =>
      encodeResponse 1 "invalid .ixsip wire format" [] []
    | some img =>
      let valid := validateImageFast img
      let l1 := strConcat [
        "  valid=", boolStr valid,
        " version=", u64ToDecStr img.version.toUInt64,
        " isa=", isaReprStr img.isa,
        " policy=", policyReprStr img.policy, "\n"]
      let l2 := strConcat [
        "  initOffset=", u64ToDecStr img.initOffset.toUInt64,
        " minStack=", u64ToDecStr img.minStackBytes.toUInt64,
        " .text=", u64ToDecStr (listLenU64 img.text),
        "B .rodata=", u64ToDecStr (listLenU64 img.rodata), "B\n"]
      let l3 := strConcat [
        "  relocs=", u64ToDecStr (listLenU64 img.relocs),
        " boundaryTypes=", u64ToDecStr (listLenU64 img.boundaryTypes),
        " proofTag=", u64ToDecStr img.proof.tag.toUInt64, "\n"]
      let msg := strConcat (l1 :: l2 :: l3 :: formatInspectEntriesGo [] img.entries)
      encodeResponse 0 msg [] []
  | .go _ s => runInspectGo s r

/-- Top-level pure-Ix entrypoint compiled by `IxCC` into `compile_core.o`
(`cx_IxOS_NativeCompile_nativeCompileRun.placed`, zero `NatLib`, zero externs). -/
def nativeCompileRun (req : ByteArray) : ByteArray :=
  match decodeRequestGo .stop req.data.toList with
  | none =>
    encodeResponse 1 "error: malformed native compile request envelope" [] []
  | some r =>
    if u8Eq r.cmd 0 then runPackGo .stop r
    else if u8Eq r.cmd 1 then runElfGo .stop r
    else if u8Eq r.cmd 2 then runInspectGo .stop r
    else encodeResponse 1 "error: unknown native compile command" [] []

end IxOS.NativeCompile
