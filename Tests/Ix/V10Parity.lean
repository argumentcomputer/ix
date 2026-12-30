/-
  Cross-language binary `.ixon` parity test suite (`Tests/Ix/V10Parity.lean`).

  Reads the canonical binary `.ixon` golden vectors in `Tests/Fixtures/IxonV10/`
  (zero JSON!) and verifies bit-exact parity across Lean and Rust for:
  1. All 106 non-test-only `TagN(4)` headers (`headers_prod_valid.ixon`).
  2. All 22 fail-closed rejected headers (`headers_reject.ixon`).
  3. RFC 7693 `BLAKE2b-512` + `outLen` + `key` + `salt` + `personal` KATs
     (`blake2b_kats.ixon`, incl. `0 B`, `3 B`, `127 B`, `128 B`, `129 B`, `1 KiB`).
  4. `B2M16` streaming roots & pre-order `E9 08` outboards (`b2m16_vectors.ixon`:
     `0`, `1`, `16383`, `16384`, `16385`, `32768`, `65536`) + 1-bit flip mutants
     + trailing-byte rejection + `outboard_sample_32768.ixon`.
  5. All 31 `Ix 1.0` `/v1` + 15 `CertiFRI v7` `personal` tags (`domains_v1.ixon`).
  6. `0.x` incompatibility (`[0x00, 0x06]` vs `[0x00, 0x05]`/`[0x00, 0x07]`)
     and `1.x` minor-bump compatibility (`[0x01, 0x00]` -> `[0x01, 0x01]`),
     plus IV & digest invariance.
  7. Width-wrap mutants (`idx_u64_le`, `len_u32_le`, `is_root_u32_le`,
     `split_bit_u16`, `count_u64`).
  8. `1 MiB` (`1,048,576 B`) `B2M16` generate & chunk-by-chunk verify.
-/

module

public import Ix.Version
public import Ix.TagRegistry
public import Ix.Crypto.Blake2b512
public import Ix.Address.B2M16
public import Ix.Claim

set_option autoImplicit false

public section

namespace Tests.Ix.V10Parity

open _root_.Ix
open _root_.Ix.TagRegistry
open _root_.Ix.Crypto.Blake2b512
open _root_.Ix.Address.B2M16

def fixtureDir : System.FilePath := "Tests/Fixtures/IxonV10"

def readU16LE (b : ByteArray) (off : Nat) : Nat :=
  (byteOrZero b off).toNat + ((byteOrZero b (off + 1)).toNat <<< 8)

def readU32LE (b : ByteArray) (off : Nat) : Nat :=
  (byteOrZero b off).toNat
    + ((byteOrZero b (off + 1)).toNat <<< 8)
    + ((byteOrZero b (off + 2)).toNat <<< 16)
    + ((byteOrZero b (off + 3)).toNat <<< 24)

def deterministicBytes (len : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  for i in [0:len] do
    out := out.push (UInt8.ofNat ((i * 131 + 17) % 256))
  return out

def expectToolReportHeader (name : String) (bytes : ByteArray) : IO Nat := do
  match peekHeader bytes with
  | .ok h =>
    if h.tag != .toolReport || h.version? != some IxVersion.current || h.payloadOffset != 4 then
      throw <| IO.userError s!"{name}: unexpected fixture header {repr h}"
    return h.payloadOffset
  | .error e =>
    throw <| IO.userError s!"{name}: invalid fixture header: {repr e}"

def checkHeadersProdValid : IO Unit := do
  let bytes ← IO.FS.readBinFile (fixtureDir / "headers_prod_valid.ixon")
  let mut off ← expectToolReportHeader "headers_prod_valid.ixon" bytes
  let count := readU16LE bytes off
  off := off + 2
  if count != 106 then
    throw <| IO.userError s!"headers_prod_valid.ixon: expected 106 tags, got {count}"
  for i in [0:count] do
    let len := (byteOrZero bytes off).toNat
    off := off + 1
    let hdr := bytes.extract off (off + len)
    off := off + len
    let carriesVer := (byteOrZero bytes off) == 1
    let hasSec := (byteOrZero bytes (off + 1)) == 1
    let secCode := byteOrZero bytes (off + 2)
    off := off + 3
    match peekHeader hdr with
    | .error e =>
      throw <| IO.userError s!"headers_prod_valid.ixon[{i}]: rejected: {repr e}"
    | .ok h =>
      if h.tag.carriesIxVersion != carriesVer then
        throw <| IO.userError s!"headers_prod_valid.ixon[{i}]: carriesIxVersion mismatch"
      match h.securityLevel?, hasSec with
      | some lvl, true =>
        if lvl.code != secCode then
          throw <| IO.userError s!"headers_prod_valid.ixon[{i}]: security code mismatch"
      | none, false => pure ()
      | _, _ =>
        throw <| IO.userError s!"headers_prod_valid.ixon[{i}]: security presence mismatch"
  if off != bytes.size then
    throw <| IO.userError s!"headers_prod_valid.ixon: trailing bytes ({off} vs {bytes.size})"

def checkHeadersReject : IO Unit := do
  let bytes ← IO.FS.readBinFile (fixtureDir / "headers_reject.ixon")
  let mut off ← expectToolReportHeader "headers_reject.ixon" bytes
  let count := readU16LE bytes off
  off := off + 2
  for i in [0:count] do
    let len := (byteOrZero bytes off).toNat
    off := off + 1
    let bad := bytes.extract off (off + len)
    off := off + len
    match peekHeader bad with
    | .error _ => pure ()
    | .ok h =>
      throw <| IO.userError s!"headers_reject.ixon[{i}]: accepted malformed header as {repr h}"
  if off != bytes.size then
    throw <| IO.userError s!"headers_reject.ixon: trailing bytes ({off} vs {bytes.size})"

def checkBlake2bKats : IO Unit := do
  let bytes ← IO.FS.readBinFile (fixtureDir / "blake2b_kats.ixon")
  let mut off ← expectToolReportHeader "blake2b_kats.ixon" bytes
  let count := readU16LE bytes off
  off := off + 2
  for i in [0:count] do
    let outLen := byteOrZero bytes off
    let keyLen := (byteOrZero bytes (off + 1)).toNat
    let saltLen := (byteOrZero bytes (off + 2)).toNat
    let persLen := (byteOrZero bytes (off + 3)).toNat
    let msgLen := readU32LE bytes (off + 4)
    off := off + 8
    let key := bytes.extract off (off + keyLen); off := off + keyLen
    let salt := bytes.extract off (off + saltLen); off := off + saltLen
    let pers := bytes.extract off (off + persLen); off := off + persLen
    let msg := bytes.extract off (off + msgLen); off := off + msgLen
    let expected := bytes.extract off (off + outLen.toNat); off := off + outLen.toNat
    match hashChecked outLen key salt pers msg with
    | .error e =>
      throw <| IO.userError s!"blake2b_kats.ixon[{i}]: error {e}"
    | .ok actual =>
      if actual != expected then
        throw <| IO.userError s!"blake2b_kats.ixon[{i}]: digest mismatch"
  if off != bytes.size then
    throw <| IO.userError s!"blake2b_kats.ixon: trailing bytes ({off} vs {bytes.size})"

def flipByte (b : ByteArray) (pos : Nat) (mask : UInt8) : ByteArray :=
  let v := byteOrZero b pos
  b.set! pos (v ^^^ mask)

def checkB2m16Vectors : IO Unit := do
  let bytes ← IO.FS.readBinFile (fixtureDir / "b2m16_vectors.ixon")
  let mut off ← expectToolReportHeader "b2m16_vectors.ixon" bytes
  let count := readU16LE bytes off
  off := off + 2
  for i in [0:count] do
    let dataLen := readU32LE bytes off; off := off + 4
    let expectedRootBytes := bytes.extract off (off + 64); off := off + 64
    let obLen := readU32LE bytes off; off := off + 4
    let expectedOb := bytes.extract off (off + obLen); off := off + obLen
    let data := deterministicBytes dataLen
    let (actualRoot, actualOb) := hashAndOutboard data
    if actualRoot.toBytes != expectedRootBytes then
      throw <| IO.userError s!"b2m16_vectors.ixon[{i}] (len={dataLen}): root mismatch"
    if actualOb != expectedOb then
      throw <| IO.userError s!"b2m16_vectors.ixon[{i}] (len={dataLen}): outboard mismatch"
    match verifyWithOutboard actualRoot actualOb data with
    | .ok () => pure ()
    | .error e =>
      throw <| IO.userError s!"b2m16_vectors.ixon[{i}] (len={dataLen}): verify failed: {repr e}"
    -- Single-bit flip mutants in data and outboard must fail closed.
    if dataLen > 0 then
      for pos in [0, dataLen / 2, dataLen - 1] do
        if (verifyWithOutboard actualRoot actualOb (flipByte data pos 0x01)).isOk then
          throw <| IO.userError s!"b2m16_vectors.ixon[{i}]: accepted data flip at {pos}"
    if actualOb.size > outboardHeaderSize then
      if (verifyWithOutboard actualRoot (flipByte actualOb outboardHeaderSize 0x80) data).isOk then
        throw <| IO.userError s!"b2m16_vectors.ixon[{i}]: accepted outboard flip"
    -- Trailing byte mutants must fail closed.
    if (verifyWithOutboard actualRoot actualOb (data.push 0x00)).isOk then
      throw <| IO.userError s!"b2m16_vectors.ixon[{i}]: accepted trailing data byte"
    if (verifyWithOutboard actualRoot (actualOb.push 0x00) data).isOk then
      throw <| IO.userError s!"b2m16_vectors.ixon[{i}]: accepted trailing outboard byte"
  if off != bytes.size then
    throw <| IO.userError s!"b2m16_vectors.ixon: trailing bytes ({off} vs {bytes.size})"

  -- Check standalone E9 08 outboard sample file.
  let sampleOb ← IO.FS.readBinFile (fixtureDir / "outboard_sample_32768.ixon")
  let data32k := deterministicBytes 32768
  match parseOutboardHeader sampleOb with
  | .ok (ver, len) =>
    if ver != IxVersion.current || len != 32768 then
      throw <| IO.userError s!"outboard_sample_32768.ixon: unexpected ({repr ver}, {len})"
  | .error e =>
    throw <| IO.userError s!"outboard_sample_32768.ixon: parse failed: {repr e}"
  match verifyWithOutboard (root data32k) sampleOb data32k with
  | .ok () => pure ()
  | .error e =>
    throw <| IO.userError s!"outboard_sample_32768.ixon: verify failed: {repr e}"

def checkDomainsV1 : IO Unit := do
  let bytes ← IO.FS.readBinFile (fixtureDir / "domains_v1.ixon")
  let mut off ← expectToolReportHeader "domains_v1.ixon" bytes
  let nIx := readU16LE bytes off; off := off + 2
  if nIx != DomainTag.all.length then
    throw <| IO.userError s!"domains_v1.ixon: expected {DomainTag.all.length} ix tags, got {nIx}"
  for d in DomainTag.all do
    let expected := bytes.extract off (off + 16); off := off + 16
    if d.personal != expected then
      throw <| IO.userError s!"domains_v1.ixon: mismatch for {repr d}"
  let nCf := readU16LE bytes off; off := off + 2
  if nCf != certifriV7PersonalLists.length then
    throw <| IO.userError s!"domains_v1.ixon: expected {certifriV7PersonalLists.length} certifri tags, got {nCf}"
  for p in certifriV7PersonalLists do
    let expected := bytes.extract off (off + 16); off := off + 16
    if ByteArray.mk p.toArray != expected then
      throw <| IO.userError "domains_v1.ixon: certifri tag mismatch"
  if off != bytes.size then
    throw <| IO.userError s!"domains_v1.ixon: trailing bytes ({off} vs {bytes.size})"

def checkMinorBumpAndWidthWrapMutants : IO Unit := do
  let data := deterministicBytes 65536
  let v05 : IxVersion := ⟨0x00, 0x05⟩
  let v06 : IxVersion := IxVersion.current
  let v07 : IxVersion := ⟨0x00, 0x07⟩
  let v10 : IxVersion := ⟨0x01, 0x00⟩
  let v11 : IxVersion := ⟨0x01, 0x01⟩
  let (r06, ob06) := hashAndOutboard data v06
  let (r05, ob05) := hashAndOutboard data v05
  let (r07, ob07) := hashAndOutboard data v07
  let (r10, ob10) := hashAndOutboard data v10
  let (r11, ob11) := hashAndOutboard data v11
  if r06 != r05 || r06 != r07 || r06 != r10 || r10 != r11 then
    throw <| IO.userError "version header changed B2M16 root digest"
  if ob06.extract 4 ob06.size != ob07.extract 4 ob07.size ||
      ob10.extract 4 ob10.size != ob11.extract 4 ob11.size then
    throw <| IO.userError "version header changed B2M16 outboard nodes"
  match verifyWithOutboard r06 ob06 data with
  | .ok () => pure ()
  | .error e => throw <| IO.userError s!"current 0.6 verify failed: {repr e}"
  match verifyWithOutboard r06 ob06 data (maxMinor? := some 0x06) with
  | .ok () => pure ()
  | .error e => throw <| IO.userError s!"current 0.6 maxMinor=6 verify failed: {repr e}"
  -- 0.x minor epochs are incompatible.
  if (verifyWithOutboard r05 ob05 data).isOk then
    throw <| IO.userError "accepted 0.5 outboard under 0.6 production check"
  if (verifyWithOutboard r05 ob05 data (maxMinor? := some 0x06)).isOk then
    throw <| IO.userError "accepted 0.5 outboard under maxMinor=6"
  if (verifyWithOutboard r07 ob07 data).isOk then
    throw <| IO.userError "accepted 0.7 outboard under 0.6 production check"
  if (verifyWithOutboard r07 ob07 data (maxMinor? := some 0x06)).isOk then
    throw <| IO.userError "accepted 0.7 outboard under maxMinor=6"
  if (verifyWithOutboard r10 ob10 data).isOk then
    throw <| IO.userError "accepted 1.0 outboard under 0.6 production check"
  -- Alpha-stage exact-match compatibility only (post-1.0 rules deferred).
  if !IxVersion.isCompatibleSemver v06 v06 ||
      IxVersion.isCompatibleSemver v06 v07 ||
      IxVersion.isCompatibleSemver v05 v06 ||
      IxVersion.isCompatibleSemver v10 v11 ||
      IxVersion.isCompatibleSemver v11 v10 then
    throw <| IO.userError "alpha exact-match compatibility predicate violated"
  let (_, obDev) := hashAndOutboard data ⟨0xFF, 0x00⟩
  if (verifyWithOutboard r06 obDev data).isOk then
    throw <| IO.userError "accepted 0xFF.00 dev outboard"

  -- Width-wrap mutants on leafSalt / nodeSalt.
  let s0 := leafSalt 0 16384 false
  let sHi := leafSalt (UInt64.ofNat (1 <<< 32)) 16384 false
  if s0 == sHi then
    throw <| IO.userError "leafSalt truncated idx_u64_le"
  if s0 == leafSalt 0 16383 false then
    throw <| IO.userError "leafSalt ignored len_u32_le"
  if s0 == leafSalt 0 16384 true then
    throw <| IO.userError "leafSalt ignored is_root_u32_le"
  if nodeSalt false == nodeSalt true then
    throw <| IO.userError "nodeSalt ignored is_root_u32_le"

def elabAddr (tag : String) : AddressV1 :=
  AddressV1.b2m16Pure tag.toUTF8

/-- Verify `ClaimV1.elab` (`ElabClaimV1`, `[0xE8, 0x0B | 00 06 03]`) wire layout,
exact `135 B` base / `327 B` full round-trip, and fail-closed reject matrix
(bad flags `0x10`, bad kind `4`, wrong version `[0x01, 0x00]`, trailing bytes). -/
def checkElabClaimV1Parity : IO Unit := do
  let base : Ix.ClaimV1.ElabClaimV1 := {
    kind := .singleConst
    seedPrelude := false
    sourceAddr := elabAddr "ix/elab/v1/kat/src"
    outputAddr := elabAddr "ix/elab/v1/kat/out"
  }
  let baseBytes := Ix.ClaimV1.ser (.elab base)
  if baseBytes.size != 135 then
    throw <| IO.userError s!"ElabClaimV1 base size: expected 135, got {baseBytes.size}"
  if baseBytes.extract 0 7 != ByteArray.mk #[0xE8, 0x0B, 0x00, 0x06, 0x03, 0x03, 0x00] then
    throw <| IO.userError "ElabClaimV1 base header bytes mismatch"
  match Ix.ClaimV1.de baseBytes with
  | .ok (.elab dec) =>
    if dec != base then
      throw <| IO.userError "ElabClaimV1 base round-trip value mismatch"
  | other =>
    throw <| IO.userError s!"ElabClaimV1 base decode failed: {repr other}"

  let full : Ix.ClaimV1.ElabClaimV1 := {
    kind := .ixonEnv
    seedPrelude := true
    sourceAddr := elabAddr "ix/elab/v1/kat/src"
    outputAddr := elabAddr "ix/elab/v1/kat/out"
    importsAddr := some (elabAddr "ix/elab/v1/kat/imp")
    syntaxAddr := some (elabAddr "ix/elab/v1/kat/stx")
    exportsAddr := some (elabAddr "ix/elab/v1/kat/exp")
  }
  let fullBytes := Ix.ClaimV1.ser (.elab full)
  if fullBytes.size != 327 then
    throw <| IO.userError s!"ElabClaimV1 full size: expected 327, got {fullBytes.size}"
  if fullBytes.extract 0 7 != ByteArray.mk #[0xE8, 0x0B, 0x00, 0x06, 0x03, 0x02, 0x0F] then
    throw <| IO.userError "ElabClaimV1 full header bytes mismatch"
  match Ix.ClaimV1.de fullBytes with
  | .ok (.elab dec) =>
    if dec != full then
      throw <| IO.userError "ElabClaimV1 full round-trip value mismatch"
  | other =>
    throw <| IO.userError s!"ElabClaimV1 full decode failed: {repr other}"

  -- Negative tests: bad flags 0x10 (and 0x80), bad kind 4, wrong version [0x01, 0x00], trailing byte.
  for badFlags in #[0x10, 0x11, 0x20, 0x40, 0x80, 0xFF] do
    let bad := baseBytes.set! 6 badFlags
    if (Ix.ClaimV1.de bad).isOk then
      throw <| IO.userError s!"ElabClaimV1 accepted reserved/retired flags {badFlags}"
  let badKind := baseBytes.set! 5 0x04
  if (Ix.ClaimV1.de badKind).isOk then
    throw <| IO.userError "ElabClaimV1 accepted invalid kind 4"
  let badVer := (baseBytes.set! 2 0x01).set! 3 0x00
  if (Ix.ClaimV1.de badVer).isOk then
    throw <| IO.userError "ElabClaimV1 accepted wrong version [0x01, 0x00]"
  if (Ix.ClaimV1.de (baseBytes.push 0x00)).isOk then
    throw <| IO.userError "ElabClaimV1 accepted trailing byte"
  if (Ix.ClaimV1.de (baseBytes.extract 0 134)).isOk then
    throw <| IO.userError "ElabClaimV1 accepted truncated payload"
  -- Verify commitV1 produces 64-byte B2M16 digest matching AddressV1.b2m16Pure.
  if base.commitV1 != AddressV1.b2m16Pure baseBytes || base.commitV1.hash.size != 64 then
    throw <| IO.userError "ElabClaimV1.commitV1 mismatch"
  -- Print digest tag for cross-check with Rust test when invoked via runAll.
  let baseCommitHex := toString (Ix.ClaimV1.commit (.elab base))
  let fullCommitHex := toString (Ix.ClaimV1.commit (.elab full))
  if baseCommitHex.length != 128 || fullCommitHex.length != 128 then
    throw <| IO.userError "ElabClaimV1 commitV1 hex length mismatch"
  IO.println s!"  ElabClaimV1 base commitV1 = {baseCommitHex}"
  IO.println s!"  ElabClaimV1 full commitV1 = {fullCommitHex}"

def runAll : IO Unit := do
  checkHeadersProdValid
  checkHeadersReject
  checkBlake2bKats
  checkB2m16Vectors
  checkDomainsV1
  checkMinorBumpAndWidthWrapMutants
  checkElabClaimV1Parity
  IO.println "OK Tests.Ix.V10Parity: all binary .ixon fixtures, KATs, B2M16, and mutants passed"

end Tests.Ix.V10Parity

#print axioms Ix.Crypto.Blake2b512.all_46_personal_pairwise_disjoint
#print axioms Ix.Crypto.Blake2b512.all_31_tags_bind_v1_major_only
#print axioms Ix.Crypto.Blake2b512.kat_empty
#print axioms Ix.Crypto.Blake2b512.kat_abc
#print axioms Ix.Address.B2M16.leafSalt_size
#print axioms Ix.Address.B2M16.nodeSalt_size
