import IxOS.Types

/-!
# IxOS Binary Image Format (`.ixsip`), Stub Relocation Patcher & Admission Cache (`IxOS.Format`)

Specifies and implements the custom position-independent binary format for IxOS Software-Isolated
Processes (SIPs), replacing Linux ELF64 wrappers and `syscall` shells:

- **Zero ELF / `syscall` baggage**: `.ixsip` ships raw verified `.text` and `.rodata` produced by
  `IxCC`'s shell-less object backend (`IxCC.Ring0`), with zero `0F 05` (`syscall`) instructions,
  zero indirect `jmp`/`call r/m64`, and no dynamic linker / PLT / GOT.
- **Position-independent `codeHash`**: Every runtime service call (`ixos_yield`, `ixos_slab_alloc`,
  `ixos_slab_free`, `ixos_ipc_send`, `ixos_ipc_recv`, `ixos_freeze_arena`, `ixos_drop_arena`,
  `ixos_io`, `ixos_exit`) is encoded in `.text` as a canonical 5-byte `call rel32` placeholder
  `E8 00 00 00 00` listed in the strictly sorted `relocs` table. A proof of compilation commits to
  `canonicalImageBytes` (all pre-relocation bytes, excluding the `AdmissionProof` envelope), so a
  single proof is valid at *any* `loadBase` inside the 2 GiB W^X code window.
- **Load-time `rel32` patching**: While `.text` is mapped RW (before `mprotect` to `RX`), the
  tender validates every relocation offset, verifies `E8 00 00 00 00` at each site, checks that
  the signed displacement fits in `Int32`, and writes **only** the 4 displacement bytes
  `[off + 1 .. off + 4]`.
- **Tagged `AdmissionProof` & Content-Addressed Cache**:
  - `.devUnsigned` (Stage 1 prototyping only; unconditionally refused when `allowDevUnsigned = false`)
  - `.recheckCert` (fast native `IxCC.CompileClaim` / `Ring0Sip` deterministic recheck)
  - `.starkProof` (succinct pinned EP1 STARK proof for untrusted remote binaries)
  - `AdmissionCache` memoizes verified `(codeHash, verifierKeyHash, isa, policy)` tuples so a
    checked binary is never re-verified on subsequent spawns (in-RAM cache across spawns;
    authenticated persistent cache across reboots in Stage 3).

## Binary Wire Layout (Little-Endian, Canonical, Zero Trailing Bytes)

```
Offset   Size   Field
──────   ────   ─────
0        4      magic = "IXSP" (0x49 0x58 0x53 0x50)
4        2      version : u16 (= 1)
6        1      isa : u8 (0=base, 1=sse42, 2=avx2, 3=scalarOnly)
7        1      policy : u8 (0=immortal, 1=zeroRc, 2=plainRc)
8        4      initOffset : u32 (`cx_init` byte offset in .text, < textLen)
12       4      minStackBytes : u32 (> 0, 16-byte aligned)
16       32     envRoot : Digest (4 × u64 LE)
48       4      entryCount : u32 (> 0)
52       4      textLen : u32
56       4      rodataLen : u32
60       4      relocCount : u32
64       4      boundaryTypeCount : u32
68       1      proofTag : u8 (0=devUnsigned, 1=recheckCert, 2=starkProof)
69       7      reserved (must be 0x00 × 7)
──────
76       textLen                .text (canonical pre-relocation bytes)
...      rodataLen              .rodata
...      relocCount × 5         relocs: (textOffset : u32 LE, stubId : u8)
...      boundaryTypeCount × 37 boundaryTypes: (typeAddr : 32B, firstOrder : u8, abiVersion : u32)
...      entryCount × variable  entries: (targetAddr : 32B, textOffset : u32, kind : u8,
                                          paramCount : u32, params : paramCount × 33B, retType : 32B)
...      variable               proof payload (omitted from `canonicalImageBytes`)
```
-/

set_option autoImplicit false

namespace IxOS.Format

open IxOS

/-! ## 1. Constants, ISA Tiers, Policies & Runtime Service Stubs -/

/-- 4-byte `.ixsip` magic header: ASCII `"IXSP"`. -/
def magicBytes : List UInt8 := [0x49, 0x58, 0x53, 0x50]

/-- Current canonical `.ixsip` format version. -/
def currentVersion : UInt16 := 1

/-- Fixed header byte length (`76` bytes). -/
def headerBytes : Nat := 76

/-- x86-64 `call rel32` opcode byte (`0xE8`). -/
def callRel32Opcode : UInt8 := 0xE8

/-- CPU ISA tier required by a compiled SIP (matches `IxCC.Ring0`'s ISA tiers). -/
inductive IsaTier where
  | x86_64_base
  | x86_64_sse42
  | x86_64_avx2
  | x86_64_scalarOnly
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def IsaTier.toUInt8 : IsaTier → UInt8
  | .x86_64_base       => 0
  | .x86_64_sse42      => 1
  | .x86_64_avx2       => 2
  | .x86_64_scalarOnly => 3

def IsaTier.ofUInt8? : UInt8 → Option IsaTier
  | 0 => some .x86_64_base
  | 1 => some .x86_64_sse42
  | 2 => some .x86_64_avx2
  | 3 => some .x86_64_scalarOnly
  | _ => none

/-- Whether a host CPU supporting `host` can execute a SIP compiled for `req`.
`.x86_64_scalarOnly` (zero XMM instructions) runs on every x86-64 host; otherwise
the host must support at least the requested SSE/AVX tier. -/
def IsaTier.compatible (host req : IsaTier) : Bool :=
  match req with
  | .x86_64_scalarOnly => true
  | .x86_64_base       => host != .x86_64_scalarOnly
  | .x86_64_sse42      => host == .x86_64_sse42 || host == .x86_64_avx2
  | .x86_64_avx2       => host == .x86_64_avx2

/-- Memory-management policy tag matching `IxCC.CompilePolicy.toUInt8` byte-for-byte. -/
inductive CompilePolicyTag where
  | immortal
  | zeroRc
  | plainRc
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def CompilePolicyTag.toUInt8 : CompilePolicyTag → UInt8
  | .immortal => 0
  | .zeroRc   => 1
  | .plainRc  => 2

def CompilePolicyTag.ofUInt8? : UInt8 → Option CompilePolicyTag
  | 0 => some .immortal
  | 1 => some .zeroRc
  | 2 => some .plainRc
  | _ => none

/-- The 17 fixed IxOS living-runtime service stubs callable via direct `call rel32`. -/
inductive StubId where
  | yield        -- 0: cooperative fuel safepoint / voluntary yield
  | slabAlloc    -- 1: acquire private slab for size class `cls`
  | slabFree     -- 2: return empty private slab to global `.free` pool
  | ipcSend      -- 3: send `.inlineWord` / `.frozen` / `.owned` over `Chan a_T`
  | ipcRecv      -- 4: receive (or block-recv) from `Chan a_T`
  | freezeArena  -- 5: seal private slab into `PF_R` frozen arena (`rc < 0`)
  | dropArena    -- 6: release SIP's reference on a frozen arena
  | io           -- 7: capability-checked I/O bridge (Stage 1 Linux → Stage 3 VirtIO)
  | exit         -- 8: clean SIP exit with status code
  | lookupEntry  -- 9: query the Monitor Function Registry by 256-bit `targetAddr`
  | spawn        -- 10: spawn a child SIP by 256-bit `targetAddr` via `MonitorState.step (.spawnEntry ...)`
  | kill         -- 11: terminate a SIP by `SipId` via `MonitorState.step (.killSip ...)`
  | loadCode     -- 12: admit a `.ixsip` byte image into the Monitor Function Registry
  | openChan     -- 13: open a typed `Chan a_T` from caller SIP to a live receiver SIP
  | spawnTyped   -- 14: spawn a child SIP with typed zero-copy `SpawnArg`s (`applySpawnArgs`)
  | ipcRecvAny   -- 15: multi-channel receive/multiplex across a list of owned `ChanId`s
  | openChanPeer -- 16: open a typed `Chan a_T` to the peer of an existing channel (zero `SipId` leak)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def StubId.toUInt8 : StubId → UInt8
  | .yield        => 0
  | .slabAlloc    => 1
  | .slabFree     => 2
  | .ipcSend      => 3
  | .ipcRecv      => 4
  | .freezeArena  => 5
  | .dropArena    => 6
  | .io           => 7
  | .exit         => 8
  | .lookupEntry  => 9
  | .spawn        => 10
  | .kill         => 11
  | .loadCode     => 12
  | .openChan     => 13
  | .spawnTyped   => 14
  | .ipcRecvAny   => 15
  | .openChanPeer => 16

def StubId.ofUInt8? : UInt8 → Option StubId
  | 0 => some .yield
  | 1 => some .slabAlloc
  | 2 => some .slabFree
  | 3 => some .ipcSend
  | 4 => some .ipcRecv
  | 5 => some .freezeArena
  | 6 => some .dropArena
  | 7 => some .io
  | 8 => some .exit
  | 9 => some .lookupEntry
  | 10 => some .spawn
  | 11 => some .kill
  | 12 => some .loadCode
  | 13 => some .openChan
  | 14 => some .spawnTyped
  | 15 => some .ipcRecvAny
  | 16 => some .openChanPeer
  | _ => none

/-- Whether a stub is permitted inside a `.pure`-only `.ixsip` module: only cooperative
fuel yields and allocator slab acquisition/release (`yield`, `slabAlloc`, `slabFree`).
Pure modules can never invoke IPC, arena freezing/dropping, or host I/O. -/
def StubId.isPureAllowed : StubId → Bool
  | .yield | .slabAlloc | .slabFree => true
  | _ => false

/-! ## 2. Relocations, Admission Proofs & `IxSipImage` -/

/-- A direct `call rel32` relocation site inside `.text`.
`textOffset` points to the `0xE8` opcode byte of a 5-byte `E8 00 00 00 00` placeholder. -/
structure StubReloc where
  textOffset : UInt32
  stub       : StubId
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Tagged proof-of-compilation envelope carried by an `.ixsip` image. -/
inductive AdmissionProof where
  /-- Stage 1 development-only unsigned image (rejected in production). -/
  | devUnsigned
  /-- Native deterministic `IxCC.CompileClaim` / `Ring0Sip` recheck certificate. -/
  | recheckCert (claimBytes : List UInt8) (certBytes : List UInt8)
  /-- Succinct pinned EP1 STARK proof of compilation for untrusted remote binaries. -/
  | starkProof (claimBytes : List UInt8) (vkHash : Digest) (proofBytes : List UInt8)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def AdmissionProof.tag : AdmissionProof → UInt8
  | .devUnsigned       => 0
  | .recheckCert _ _   => 1
  | .starkProof _ _ _  => 2

/-- A complete decoded `.ixsip` binary image exporting one or more typed functions (`entries`)
registered into the living runtime's Function Registry on `load`. Byte sections use `List UInt8`
so roundtrip and patching proofs stay cleanly in pure `Init` Lean without `ByteArray` FFI. -/
structure IxSipImage where
  version       : UInt16 := currentVersion
  isa           : IsaTier := .x86_64_base
  policy        : CompilePolicyTag := .plainRc
  initOffset    : UInt32 := 0
  minStackBytes : UInt32
  envRoot       : Digest
  entries       : List EntrySpec
  text          : List UInt8
  rodata        : List UInt8
  relocs        : List StubReloc
  boundaryTypes : List CanonicalTypeAbi
  proof         : AdmissionProof
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-! ## 3. Canonical Little-Endian Codec (`encodeImage` / `decodeImage`) -/

def putU16LE (v : UInt16) : List UInt8 :=
  [ UInt8.ofNat (v.toNat % 256)
  , UInt8.ofNat ((v.toNat / 256) % 256) ]

def putU32LE (v : UInt32) : List UInt8 :=
  [ UInt8.ofNat (v.toNat % 256)
  , UInt8.ofNat ((v.toNat / 256) % 256)
  , UInt8.ofNat ((v.toNat / 65536) % 256)
  , UInt8.ofNat ((v.toNat / 16777216) % 256) ]

def putU64LE (v : UInt64) : List UInt8 :=
  putU32LE (UInt32.ofNat (v.toNat % (2 ^ 32))) ++
  putU32LE (UInt32.ofNat (v.toNat / (2 ^ 32)))

def putDigest (d : Digest) : List UInt8 :=
  putU64LE d.w0 ++ putU64LE d.w1 ++ putU64LE d.w2 ++ putU64LE d.w3

def putReloc (r : StubReloc) : List UInt8 :=
  putU32LE r.textOffset ++ [r.stub.toUInt8]

def putBoundaryType (t : CanonicalTypeAbi) : List UInt8 :=
  putDigest t.typeAddr ++
  [if t.firstOrder then 1 else 0] ++
  putU32LE (UInt32.ofNat t.abiVersion)

def putParamSpec (p : ParamSpec) : List UInt8 :=
  [p.tag] ++ putDigest p.typeAddr

def putEntrySpec (e : EntrySpec) : List UInt8 :=
  putDigest e.targetAddr ++
  putU32LE e.textOffset ++
  [e.kind.toUInt8] ++
  putU32LE (UInt32.ofNat e.params.length) ++
  (e.params.map putParamSpec).flatten ++
  putDigest e.retType

def putProofBody : AdmissionProof → List UInt8
  | .devUnsigned => []
  | .recheckCert claim cert =>
    putU32LE (UInt32.ofNat claim.length) ++ claim ++
    putU32LE (UInt32.ofNat cert.length) ++ cert
  | .starkProof claim vk proof =>
    putU32LE (UInt32.ofNat claim.length) ++ claim ++
    putDigest vk ++
    putU32LE (UInt32.ofNat proof.length) ++ proof

/-- Canonical pre-relocation byte representation covered by `codeHash = BLAKE3(canonicalImageBytes)`.
Deliberately omits the `proofTag` and `proof` payload so the exact same `codeHash` is shared
across `.devUnsigned`, `.recheckCert`, and `.starkProof` envelopes and across every `loadBase`. -/
def canonicalImageBytes (img : IxSipImage) : List UInt8 :=
  magicBytes ++
  putU16LE img.version ++
  [img.isa.toUInt8, img.policy.toUInt8] ++
  putU32LE img.initOffset ++
  putU32LE img.minStackBytes ++
  putDigest img.envRoot ++
  putU32LE (UInt32.ofNat img.entries.length) ++
  putU32LE (UInt32.ofNat img.text.length) ++
  putU32LE (UInt32.ofNat img.rodata.length) ++
  putU32LE (UInt32.ofNat img.relocs.length) ++
  putU32LE (UInt32.ofNat img.boundaryTypes.length) ++
  img.text ++
  img.rodata ++
  (img.relocs.map putReloc).flatten ++
  (img.boundaryTypes.map putBoundaryType).flatten ++
  (img.entries.map putEntrySpec).flatten

/-- Encode an `IxSipImage` to its complete canonical `.ixsip` wire byte stream. -/
def encodeImage (img : IxSipImage) : List UInt8 :=
  magicBytes ++
  putU16LE img.version ++
  [img.isa.toUInt8, img.policy.toUInt8] ++
  putU32LE img.initOffset ++
  putU32LE img.minStackBytes ++
  putDigest img.envRoot ++
  putU32LE (UInt32.ofNat img.entries.length) ++
  putU32LE (UInt32.ofNat img.text.length) ++
  putU32LE (UInt32.ofNat img.rodata.length) ++
  putU32LE (UInt32.ofNat img.relocs.length) ++
  putU32LE (UInt32.ofNat img.boundaryTypes.length) ++
  [img.proof.tag, 0, 0, 0, 0, 0, 0, 0] ++
  img.text ++
  img.rodata ++
  (img.relocs.map putReloc).flatten ++
  (img.boundaryTypes.map putBoundaryType).flatten ++
  (img.entries.map putEntrySpec).flatten ++
  putProofBody img.proof

/-- Pure byte-stream decoder monad (`List UInt8 → Option (α × List UInt8)`). -/
abbrev Decoder (α : Type) := List UInt8 → Option (α × List UInt8)

def getByte : Decoder UInt8
  | b :: rest => some (b, rest)
  | []        => none

def takeBytes : Nat → Decoder (List UInt8)
  | 0,     bs => some ([], bs)
  | n + 1, b :: rest =>
    match takeBytes n rest with
    | some (xs, rem) => some (b :: xs, rem)
    | none           => none
  | _ + 1, [] => none

def getU16LE : Decoder UInt16
  | b0 :: b1 :: rest =>
    some (UInt16.ofNat (b0.toNat + 256 * b1.toNat), rest)
  | _ => none

def getU32LE : Decoder UInt32
  | b0 :: b1 :: b2 :: b3 :: rest =>
    some (UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat), rest)
  | _ => none

def getU64LE (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  match getU32LE bs with
  | none => none
  | some (lo, r1) =>
    match getU32LE r1 with
    | none => none
    | some (hi, r2) =>
      some (UInt64.ofNat (lo.toNat + 2 ^ 32 * hi.toNat), r2)

def getDigest (bs : List UInt8) : Option (Digest × List UInt8) :=
  match getU64LE bs with
  | none => none
  | some (w0, r1) =>
    match getU64LE r1 with
    | none => none
    | some (w1, r2) =>
      match getU64LE r2 with
      | none => none
      | some (w2, r3) =>
        match getU64LE r3 with
        | none => none
        | some (w3, r4) => some ({ w0, w1, w2, w3 }, r4)

def getReloc (bs : List UInt8) : Option (StubReloc × List UInt8) :=
  match getU32LE bs with
  | none => none
  | some (off, r1) =>
    match getByte r1 with
    | none => none
    | some (sb, r2) =>
      match StubId.ofUInt8? sb with
      | none => none
      | some stub => some ({ textOffset := off, stub := stub }, r2)

def getBoundaryType (bs : List UInt8) : Option (CanonicalTypeAbi × List UInt8) :=
  match getDigest bs with
  | none => none
  | some (ta, r1) =>
    match getByte r1 with
    | none => none
    | some (fb, r2) =>
      if fb != 0 && fb != 1 then none
      else
        match getU32LE r2 with
        | none => none
        | some (ver, r3) =>
          some ({ typeAddr := ta, firstOrder := fb == 1, abiVersion := ver.toNat }, r3)

def getMany {α : Type} (dec : Decoder α) : Nat → Decoder (List α)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match dec bs with
    | none => none
    | some (x, r1) =>
      match getMany dec n r1 with
      | none => none
      | some (xs, r2) => some (x :: xs, r2)

def getParamSpec (bs : List UInt8) : Option (ParamSpec × List UInt8) :=
  match getByte bs with
  | none => none
  | some (tag, r1) =>
    match getDigest r1 with
    | none => none
    | some (ta, r2) =>
      match ParamSpec.ofTag? tag ta with
      | none => none
      | some p => some (p, r2)

def getEntrySpec (bs : List UInt8) : Option (EntrySpec × List UInt8) :=
  match getDigest bs with
  | none => none
  | some (ta, r1) =>
    match getU32LE r1 with
    | none => none
    | some (off, r2) =>
      match getByte r2 with
      | none => none
      | some (kb, r3) =>
        match EntryKind.ofUInt8? kb with
        | none => none
        | some kind =>
          match getU32LE r3 with
          | none => none
          | some (pCnt, r4) =>
            match getMany getParamSpec pCnt.toNat r4 with
            | none => none
            | some (params, r5) =>
              match getDigest r5 with
              | none => none
              | some (retTy, r6) =>
                some ({ targetAddr := ta, textOffset := off, kind := kind,
                        params := params, retType := retTy }, r6)

def getProofBody (tag : UInt8) (bs : List UInt8) : Option (AdmissionProof × List UInt8) :=
  match tag with
  | 0 => some (.devUnsigned, bs)
  | 1 =>
    match getU32LE bs with
    | none => none
    | some (claimLen, r1) =>
      match takeBytes claimLen.toNat r1 with
      | none => none
      | some (claim, r2) =>
        match getU32LE r2 with
        | none => none
        | some (certLen, r3) =>
          match takeBytes certLen.toNat r3 with
          | none => none
          | some (cert, r4) => some (.recheckCert claim cert, r4)
  | 2 =>
    match getU32LE bs with
    | none => none
    | some (claimLen, r1) =>
      match takeBytes claimLen.toNat r1 with
      | none => none
      | some (claim, r2) =>
        match getDigest r2 with
        | none => none
        | some (vk, r3) =>
          match getU32LE r3 with
          | none => none
          | some (proofLen, r4) =>
            match takeBytes proofLen.toNat r4 with
            | none => none
            | some (proof, r5) => some (.starkProof claim vk proof, r5)
  | _ => none

/-- Decode an `.ixsip` byte stream strictly (checking magic bytes, reserved zeros,
valid enum tags, and rejecting any trailing bytes). -/
def decodeImage (bs : List UInt8) : Option IxSipImage :=
  match takeBytes 4 bs with
  | none => none
  | some (mg, r0) =>
    if mg != magicBytes then none else
    match getU16LE r0 with
    | none => none
    | some (ver, r1) =>
      match getByte r1 with
      | none => none
      | some (isaB, r2) =>
        match IsaTier.ofUInt8? isaB with
        | none => none
        | some isa =>
          match getByte r2 with
          | none => none
          | some (polB, r3) =>
            match CompilePolicyTag.ofUInt8? polB with
            | none => none
            | some pol =>
              match getU32LE r3 with
              | none => none
              | some (initOff, r4) =>
                match getU32LE r4 with
                | none => none
                | some (minStack, r5) =>
                  match getDigest r5 with
                  | none => none
                  | some (envRoot, r6) =>
                    match getU32LE r6 with
                    | none => none
                    | some (entryCnt, r7) =>
                      match getU32LE r7 with
                      | none => none
                      | some (textLen, r8) =>
                        match getU32LE r8 with
                        | none => none
                        | some (rodataLen, r9) =>
                          match getU32LE r9 with
                          | none => none
                          | some (relocCnt, r10) =>
                            match getU32LE r10 with
                            | none => none
                            | some (btCnt, r11) =>
                              match getByte r11 with
                              | none => none
                              | some (proofTag, r12) =>
                                match takeBytes 7 r12 with
                                | none => none
                                | some (rsv, r13) =>
                                  if rsv != [0, 0, 0, 0, 0, 0, 0] then none else
                                  match takeBytes textLen.toNat r13 with
                                  | none => none
                                  | some (text, r14) =>
                                    match takeBytes rodataLen.toNat r14 with
                                    | none => none
                                    | some (rodata, r15) =>
                                      match getMany getReloc relocCnt.toNat r15 with
                                      | none => none
                                      | some (relocs, r16) =>
                                        match getMany getBoundaryType btCnt.toNat r16 with
                                        | none => none
                                        | some (bts, r17) =>
                                          match getMany getEntrySpec entryCnt.toNat r17 with
                                          | none => none
                                          | some (entries, r18) =>
                                            match getProofBody proofTag r18 with
                                            | none => none
                                            | some (proof, rest) =>
                                              if rest.isEmpty then
                                                some
                                                  { version := ver
                                                    isa := isa
                                                    policy := pol
                                                    initOffset := initOff
                                                    minStackBytes := minStack
                                                    envRoot := envRoot
                                                    entries := entries
                                                    text := text
                                                    rodata := rodata
                                                    relocs := relocs
                                                    boundaryTypes := bts
                                                    proof := proof }
                                              else none

/-! ## 4. Structural Validation & Load-Time `call rel32` Patching -/

/-- Check that `.text` contains the canonical 5-byte `call rel32` placeholder
`E8 00 00 00 00` starting at `reloc.textOffset`. -/
def relocSiteCanonical (text : List UInt8) (reloc : StubReloc) : Bool :=
  let off := reloc.textOffset.toNat
  match text[off]?, text[off + 1]?, text[off + 2]?, text[off + 3]?, text[off + 4]? with
  | some b0, some b1, some b2, some b3, some b4 =>
    b0 == callRel32Opcode && b1 == 0 && b2 == 0 && b3 == 0 && b4 == 0
  | _, _, _, _, _ => false

/-- Check that `relocs` are strictly increasing and pairwise non-overlapping
(at least 5 bytes apart: `r₁.textOffset + 5 ≤ r₂.textOffset`). -/
def relocsStrictlyDisjoint : List StubReloc → Bool
  | [] => true
  | [_] => true
  | r1 :: r2 :: rest =>
    decide (r1.textOffset.toNat + 5 ≤ r2.textOffset.toNat) &&
    relocsStrictlyDisjoint (r2 :: rest)

/-- Check that all exported `EntrySpec`s in a module have distinct 256-bit `targetAddr`s. -/
def entriesDistinctAddrs : List EntrySpec → Bool
  | [] => true
  | e :: rest =>
    !(rest.any fun e' => e'.targetAddr == e.targetAddr) &&
    entriesDistinctAddrs rest

/-- Fail-closed structural validator for an `.ixsip` image (checked before patching or
admission):
- `version == currentVersion` (`1`),
- non-empty `.text` fitting in the 2 GiB code window (`≤ 2^30`),
- `initOffset < text.length`,
- non-empty `entries` with distinct `targetAddr`s and every `e.textOffset < text.length`,
- `minStackBytes > 0` and 16-byte aligned,
- every declared `boundaryType` is first-order (no closures across SIPs),
- if all exported entries are `.pure`, every relocation targets only pure-safe stubs
  (`yield`, `slabAlloc`, `slabFree` — zero IPC, arena, or host I/O stubs),
- every `StubReloc` sits at a canonical `E8 00 00 00 00` placeholder in `.text`,
- `relocs` are strictly sorted and non-overlapping. -/
def validateImage (img : IxSipImage) : Bool :=
  img.version == currentVersion &&
  decide (0 < img.text.length) &&
  decide (img.text.length ≤ 2 ^ 30) &&
  decide (img.initOffset.toNat < img.text.length) &&
  decide (0 < img.entries.length) &&
  entriesDistinctAddrs img.entries &&
  img.entries.all (fun e => decide (e.textOffset.toNat < img.text.length)) &&
  decide (0 < img.minStackBytes.toNat) &&
  decide (img.minStackBytes.toNat % 16 == 0) &&
  img.boundaryTypes.all (fun t => t.firstOrder) &&
  (if img.entries.all (fun e => e.kind == .pure)
    then img.relocs.all (fun r => r.stub.isPureAllowed)
    else true) &&
  relocsStrictlyDisjoint img.relocs &&
  img.relocs.all (relocSiteCanonical img.text)

/-- Whether signed displacement `delta = stubAddr - nextRip` fits in x86-64 `rel32`
(`[-2^31, 2^31 - 1]`). -/
def fitsInt32 (delta : Int) : Bool :=
  decide (-(2 ^ 31 : Int) ≤ delta) && decide (delta < (2 ^ 31 : Int))

/-- Encode a signed `Int` in `[-2^31, 2^31 - 1]` as 4 two's-complement little-endian bytes. -/
def int32ToU32 (delta : Int) : UInt32 :=
  let n : Nat :=
    if delta ≥ 0 then delta.toNat
    else (2 ^ 32 : Int).toNat - (-delta).toNat
  UInt32.ofNat n

/-- Overwrite 4 bytes starting at index `idx` inside `bs` (pure functional model of the
tender's RW pre-`mprotect` patch pass). -/
def write4 (bs : List UInt8) (idx : Nat) (b0 b1 b2 b3 : UInt8) : List UInt8 :=
  bs.set idx b0 |>.set (idx + 1) b1 |>.set (idx + 2) b2 |>.set (idx + 3) b3

/-- Patch a single `StubReloc` inside `.text` loaded at `loadBase`, targeting `stubTable r.stub`.
Checks `relocSiteCanonical` and `fitsInt32`, and writes ONLY bytes `[off+1 .. off+4]`. -/
def patchOneReloc (loadBase : UInt64) (stubTable : StubId → UInt64)
    (text : List UInt8) (r : StubReloc) : Option (List UInt8) :=
  if !relocSiteCanonical text r then none
  else
    let off := r.textOffset.toNat
    let nextRip : Int := (loadBase.toNat + off + 5 : Nat)
    let target : Int := (stubTable r.stub).toNat
    let delta : Int := target - nextRip
    if !fitsInt32 delta then none
    else
      let w := int32ToU32 delta
      let b0 := UInt8.ofNat (w.toNat % 256)
      let b1 := UInt8.ofNat ((w.toNat / 256) % 256)
      let b2 := UInt8.ofNat ((w.toNat / 65536) % 256)
      let b3 := UInt8.ofNat ((w.toNat / 16777216) % 256)
      some (write4 text (off + 1) b0 b1 b2 b3)

/-- Apply all stub relocations in order, failing closed on the first invalid site or
out-of-range 32-bit displacement. -/
def patchRelocsList (loadBase : UInt64) (stubTable : StubId → UInt64)
    (text : List UInt8) : List StubReloc → Option (List UInt8)
  | [] => some text
  | r :: rs =>
    match patchOneReloc loadBase stubTable text r with
    | none => none
    | some text' => patchRelocsList loadBase stubTable text' rs

/-- Full load-time relocation pass for a validated `IxSipImage`.
Rejects any image that fails `validateImage` or whose stub displacements overflow `Int32`. -/
def patchImageText (loadBase : UInt64) (stubTable : StubId → UInt64)
    (img : IxSipImage) : Option (List UInt8) :=
  if !validateImage img then none
  else patchRelocsList loadBase stubTable img.text img.relocs

/-! ## 5. Content-Addressed Admission Cache & Fail-Closed Loader Gate -/

/-- Content-addressed cache key for an already-verified `.ixsip` program.
Binds the pre-relocation `codeHash`, the pinned verifier key hash (`verifierKeyHash`),
the ISA tier, and the compilation policy so a cached entry is never reused under a
different verifier key or incompatible ISA. -/
structure AdmissionCacheKey where
  codeHash        : Digest
  verifierKeyHash : Digest
  isa             : IsaTier
  policy          : CompilePolicyTag
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Runtime admission policy governing which `AdmissionProof` envelopes are accepted.
`allowDevUnsigned` defaults to `false` (fail-closed production mode). -/
structure AdmissionPolicy where
  allowDevUnsigned : Bool := false
  pinnedVkHash     : Digest
  hostIsa          : IsaTier := .x86_64_base
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Pluggable proof verifiers invoked only on cache misses:
- `verifyRecheck codeHash claimBytes certBytes`: native `IxCC.CompileClaim` / `Ring0Sip` check.
- `verifyStark codeHash claimBytes vkHash proofBytes`: pinned EP1 STARK verifier check. -/
structure AdmissionVerifiers where
  verifyRecheck : Digest → List UInt8 → List UInt8 → Bool
  verifyStark   : Digest → List UInt8 → Digest → List UInt8 → Bool

/-- In-memory (or authenticated persistent) cache of already-verified `AdmissionCacheKey`s. -/
structure AdmissionCache where
  entries : List AdmissionCacheKey := []
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def AdmissionCache.empty : AdmissionCache := { entries := [] }

def AdmissionCache.contains (cache : AdmissionCache) (key : AdmissionCacheKey) : Bool :=
  cache.entries.contains key

def AdmissionCache.insert (cache : AdmissionCache) (key : AdmissionCacheKey) : AdmissionCache :=
  if cache.contains key then cache else { entries := key :: cache.entries }

/-- Outcome of running the `.ixsip` admission gate. -/
inductive AdmitOutcome where
  /-- Program was already verified under the same `(codeHash, pinnedVkHash, isa, policy)`. -/
  | admittedFromCache (mod : CodeModule) (cache : AdmissionCache)
  /-- Program passed fresh proof verification and was inserted into `cache`. -/
  | admittedVerified (mod : CodeModule) (cache : AdmissionCache)
  /-- Program was rejected (invalid format, ISA mismatch, unsigned in prod, or bad proof). -/
  | rejected (reason : String)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Build the `CodeModule` descriptor passed to `MonitorReq.admitCode` once an `.ixsip`
has passed structural validation and proof/cache admission. Registers all `img.entries`
into the living runtime's Function Registry. -/
def toAdmittedCodeModule (codeHash : Digest) (loadBase : UInt64) (img : IxSipImage) : CodeModule :=
  { id := 0
    elfHash := codeHash
    envRoot := img.envRoot
    targetAddr := (img.entries.head?.map (·.targetAddr)).getD img.envRoot
    codeBase := loadBase
    textSize := img.text.length
    ring0Admitted := true
    boundaryTypes := img.boundaryTypes
    entries := img.entries }

/-- **Fail-closed `.ixsip` Admission Gate (`admitImage`)**:
Given a caller-supplied pre-relocation `codeHash` (`BLAKE3(canonicalImageBytes img)`),
`loadBase`, `AdmissionPolicy`, `AdmissionVerifiers`, and `AdmissionCache`:
1. Validates `.ixsip` structural integrity (`validateImage img`),
2. Checks host ISA compatibility (`policy.hostIsa.compatible img.isa`),
3. Checks `AdmissionCache` for `(codeHash, policy.pinnedVkHash, img.isa, img.policy)` —
   on a hit, returns `.admittedFromCache` immediately with zero STARK/recheck cost,
4. On a miss, verifies `img.proof`:
   - `.devUnsigned`: accepted iff `policy.allowDevUnsigned = true` (NEVER cached into
     the verified cache unless explicit dev mode is enabled; here we intentionally do NOT
     insert `.devUnsigned` into the verified cache so toggling dev mode off never inherits
     an unsigned entry!),
   - `.recheckCert claim cert`: runs `verifiers.verifyRecheck codeHash claim cert` and caches,
   - `.starkProof claim vk proof`: checks `vk == policy.pinnedVkHash`, runs
     `verifiers.verifyStark codeHash claim vk proof`, and caches. -/
def admitImage (pol : AdmissionPolicy) (verifiers : AdmissionVerifiers)
    (cache : AdmissionCache) (codeHash : Digest) (loadBase : UInt64)
    (img : IxSipImage) : AdmitOutcome :=
  if !validateImage img then
    .rejected "invalid .ixsip image structure or relocations"
  else if !pol.hostIsa.compatible img.isa then
    .rejected "host ISA incompatible with .ixsip tier"
  else
    let key : AdmissionCacheKey :=
      { codeHash := codeHash
        verifierKeyHash := pol.pinnedVkHash
        isa := img.isa
        policy := img.policy }
    if cache.contains key then
      .admittedFromCache (toAdmittedCodeModule codeHash loadBase img) cache
    else
      match img.proof with
      | .devUnsigned =>
        if pol.allowDevUnsigned then
          -- Intentionally do not persist unsigned dev images into the verified cache.
          .admittedVerified (toAdmittedCodeModule codeHash loadBase img) cache
        else
          .rejected "unsigned .ixsip refused under production admission policy"
      | .recheckCert claim cert =>
        if verifiers.verifyRecheck codeHash claim cert then
          .admittedVerified (toAdmittedCodeModule codeHash loadBase img) (cache.insert key)
        else
          .rejected "recheck certificate verification failed"
      | .starkProof claim vk proof =>
        if vk != pol.pinnedVkHash then
          .rejected "STARK verifier key hash mismatch"
        else if verifiers.verifyStark codeHash claim vk proof then
          .admittedVerified (toAdmittedCodeModule codeHash loadBase img) (cache.insert key)
        else
          .rejected "STARK proof verification failed"

end IxOS.Format
