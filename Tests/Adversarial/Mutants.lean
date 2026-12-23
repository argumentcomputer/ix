import Ix.Diagnostics.Report
import Ix.TagRegistry
import Ix.Cert.MultiStark.OuterTiling2Meta
import Ix.Version

/-!
# Edge & `J4`/`J5` Mutation Kill-Rate Harness (`Tests/Adversarial/Mutants.lean`)

Runs real malformed wire bytes and planted semantic/width-wrap mutants against:
1. `Ix.TagRegistry.peekHeader` & `Ix.Version.IxVersion` (`TagN(4)` headers,
   retired/legacy/unallocated slots, `LegacyAkitaCat1` production ban,
   dev `0xFF.*` rejection, major bumps, truncation).
2. `Ix.Cert.MultiStark.OuterTiling2Meta` (`E9 12 00 06` `ArtifactPin` &
   `StarkShrinker` pin validation: header flips, trailing bytes, truncation,
   entrypoint downgrade on `>= 2` hops, `shardWidth = 0`, mismatched row widths,
   `> 8` hops, `vkDigest` corruption, unsafe path names).
3. `Ix.Diagnostics.VerifyReport` (`E9 0F 00 06` wire codec: header flips,
   unknown outcome/severity tags, invalid bool/option tags, invalid UTF-8,
   oversized lengths/counts, truncation, trailing bytes).
4. `BinaryCert` (`E9 09 00 06`) bit-flip & semantic checksum mutations (mirrors
   `IxCC.Recheck.BinaryCert` wire framing).
5. `UInt8`/`UInt16`/`UInt32`/`UInt64` width-wrap & `J4`/`J5` boundary mutants
   (`0`, `1`, `2^31-1`, `2^31`, `2^32-1`, `2^32`, `2^63-1`, `2^63`, `2^64-1`).

Verifies kill rate `>= 95%` and emits a canonical `IxON` `E9 0F 00 06`
`VerifyReport` via `Ix.Diagnostics.VerifyReport.encode` (zero JSON).
-/

set_option autoImplicit false

namespace Tests.Adversarial.Mutants

open Ix
open Ix.TagRegistry
open Ix.Diagnostics
open Ix.Cert.MultiStark.OuterTiling2Meta

structure Tally where
  killed : Nat := 0
  survived : Nat := 0
  survivors : Array String := #[]

def Tally.record (t : Tally) (name : String) (wasKilled : Bool) : Tally :=
  if wasKilled then { t with killed := t.killed + 1 }
  else { t with survived := t.survived + 1, survivors := t.survivors.push name }

def Tally.total (t : Tally) : Nat := t.killed + t.survived

def flipByte (b : ByteArray) (idx : Nat) (mask : UInt8 := 0x01) : ByteArray :=
  if h : idx < b.size then
    b.set idx ((b[idx]'h) ^^^ mask) h
  else b

/-! ## Minimal `BinaryCert` (`E9 09 00 06`) Reference Checker for Bit-Flip Tests -/

private def fnvOffsetBasis : UInt64 := 0xcbf29ce484222325
private def fnvPrime : UInt64 := 0x100000001b3

private def fnv1a (bs : ByteArray) (start len : Nat) : UInt64 := Id.run do
  let mut h := fnvOffsetBasis
  for i in [0:len] do
    let b := if start + i < bs.size then bs[start + i]! else 0
    h := (h ^^^ b.toUInt64) * fnvPrime
  return h

private def pushU64LE (buf : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut out := buf
  for i in [0:8] do
    out := out.push (v >>> (UInt64.ofNat (8 * i))).toUInt8
  return out

private def getU64LE? (bs : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 > bs.size then none
  else Id.run do
    let mut v : UInt64 := 0
    for i in [0:8] do
      v := v ||| (bs[off + i]!.toUInt64 <<< UInt64.ofNat (8 * i))
    return some v

private def sampleBinaryCertBody : ByteArray :=
  -- targetClass=0(native), ctVerified=1, allowRbp=1, numFuncs=1,
  -- recLen=8, rec={funId=0, allowRbp=1, ctVerified=1, alloc=none, frame=none, pad? no=5}
  -- order=[[0]]
  ⟨#[0x00, 0x01, 0x01,
     0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x00, 0x01, 0x01, 0x00, 0x00,
     0x01, 0x01, 0x00]⟩

private def encodeSampleBinaryCert : ByteArray :=
  let body := sampleBinaryCertBody
  let hdr := pushU64LE (pushU64LE ⟨#[0xE9, 0x09, 0x00, 0x06]⟩ (UInt64.ofNat body.size))
    (fnv1a body 0 body.size)
  hdr ++ body

private def checkSampleBinaryCert (bs : ByteArray) : Bool :=
  if bs.size < 20 then false
  else if bs[0]! != 0xE9 || bs[1]! != 0x09 || bs[2]! != 0x00 || bs[3]! != 0x06 then false
  else match getU64LE? bs 4, getU64LE? bs 12 with
    | some plen, some wantHash =>
      if bs.size != 20 + plen.toNat then false
      else if fnv1a bs 20 plen.toNat != wantHash then false
      else
        let tc := bs[20]!
        let ct := bs[21]!
        let rbp := bs[22]!
        if tc > 1 || ct > 1 || rbp > 1 then false
        else match getU64LE? bs 23, getU64LE? bs 31 with
          | some 1, some 5 =>
            let fid := bs[39]!; let frbp := bs[40]!; let fct := bs[41]!
            let falloc := bs[42]!; let fframe := bs[43]!
            fid == 0 && frbp == rbp && (ct == 0 || fct == 1) &&
            frbp ≤ 1 && fct ≤ 1 && falloc == 0 && fframe == 0 &&
            bs.size == 47 && bs[44]! == 1 && bs[45]! == 1 && bs[46]! == 0
          | _, _ => false
    | _, _ => false

/-! ## Mutation Families -/

def runTagN4Mutants (t0 : Tally) : Tally := Id.run do
  let mut t := t0
  let malformed : List (String × ByteArray) := [
    ("tag.empty", ByteArray.empty),
    ("tag.legacy_obj_fmt4", ⟨#[0x04, 0x00]⟩),
    ("tag.expr_nibble", ⟨#[0x02, 0x00]⟩),
    ("tag.muts_nibble", ⟨#[0xC0]⟩),
    ("tag.const_nibble", ⟨#[0xD0]⟩),
    ("tag.unalloc_e0", ⟨#[0xE0]⟩),
    ("tag.retired_e8_01", ⟨#[0xE8, 0x01]⟩),
    ("tag.legacy_e8_06", ⟨#[0xE8, 0x06]⟩),
    ("tag.legacy_e8_0c", ⟨#[0xE8, 0x0C]⟩),
    ("tag.trunc_e9", ⟨#[0xE9]⟩),
    ("tag.trunc_e9_0f", ⟨#[0xE9, 0x0F, 0x00]⟩),
    ("tag.bad_major_01", ⟨#[0xE9, 0x0F, 0x01, 0x00]⟩),
    ("tag.bad_minor_00", ⟨#[0xE9, 0x0F, 0x00, 0x00]⟩),
    ("tag.bad_minor_05", ⟨#[0xE9, 0x0F, 0x00, 0x05]⟩),
    ("tag.bad_minor_07", ⟨#[0xE9, 0x0F, 0x00, 0x07]⟩),
    ("tag.bad_major_02", ⟨#[0xE9, 0x0F, 0x02, 0x00]⟩),
    ("tag.bad_major_04", ⟨#[0xE9, 0x12, 0x04, 0x00]⟩),
    ("tag.dev_ff_00", ⟨#[0xE9, 0x00, 0xFF, 0x00]⟩),
    ("tag.dev_ff_42", ⟨#[0xE9, 0x08, 0xFF, 0x42]⟩),
    ("tag.retired_f6", ⟨#[0xF6]⟩),
    ("tag.akita_banned_prod", ⟨#[0xF9, 0x11, 0x00, 0x06]⟩),
    ("tag.unalloc_f9_23", ⟨#[0xF9, 0x23, 0x00, 0x06]⟩),
    ("tag.unalloc_f9_30", ⟨#[0xF9, 0x30, 0x00, 0x06]⟩),
    ("tag.reserved_ec", ⟨#[0xEC, 0x00, 0x00]⟩)
  ]
  for (name, bytes) in malformed do
    t := t.record name (peekHeader bytes).isOk.not
  -- Minor-version drift guard when maxMinor? = some current.minor.
  t := t.record "tag.minor_above_max"
    (peekHeader ⟨#[0xE9, 0x0F, 0x00, 0x07]⟩ (maxMinor? := some IxVersion.current.minor)).isOk.not
  -- Dev and incompatible epoch checks.
  t := t.record "ver.dev_rejected" (IxVersion.validateProduction ⟨0xFF, 0x00⟩).isOk.not
  t := t.record "ver.major_zero_old_minor" (IxVersion.validateProduction ⟨0x00, 0x00⟩).isOk.not
  t := t.record "ver.major_one" (IxVersion.validateProduction ⟨0x01, 0x00⟩).isOk.not
  t := t.record "ver.major_two" (IxVersion.validateProduction ⟨0x02, 0x00⟩).isOk.not
  t := t.record "ver.akita_not_prod" (SecurityLevel.legacyAkitaCat1.isProductionAllowed == false)
  return t

def runStarkShrinkerPinMutants (t0 : Tally) : Tally := Id.run do
  let mut t := t0
  let validBytes := match encodeTiling2Meta committedOuterMeta with
    | .ok bs => bs
    | .error _ => ByteArray.empty
  if validBytes.isEmpty then
    return t.record "pin.encode_valid" false
  -- Structural header / framing byte flips (byte 5 flips `1=fixedHopVerifyRoot` -> `3=fixedHopVerifyPinned`, non-root).
  for idx in [0, 1, 2, 3, 4, 5, 6, 10, 14] do
    let mask : UInt8 := if idx == 5 then 0x02 else 0x01
    let m := flipByte validBytes idx mask
    t := t.record s!"pin.header_flip_{idx}" (decodeTiling2Meta m).isOk.not
  t := t.record "pin.trailing_byte" (decodeTiling2Meta (validBytes.push 0x00)).isOk.not
  t := t.record "pin.truncated" (decodeTiling2Meta (validBytes.extract 0 (validBytes.size - 1))).isOk.not
  t := t.record "pin.wrong_tag_e9_11" (decodeArtifactPin ⟨#[0xE9, 0x11, 0x00, 0x06]⟩).isOk.not
  -- Semantic OuterTiling2Meta mutations.
  let nonRootMulti := { committedOuterMeta with entrypoint := .multiStarkVerifyProof }
  t := t.record "pin.non_root_multihop" nonRootMulti.validate.isOk.not
  let zeroWidth := { committedOuterMeta with spec := { shardWidth := 0, requestTemplate := #[] } }
  t := t.record "pin.zero_shard_width" zeroWidth.validate.isOk.not
  let emptyRows := { committedOuterMeta with spec := { shardWidth := 4, requestTemplate := #[] } }
  t := t.record "pin.empty_template" emptyRows.validate.isOk.not
  let badRow := { committedOuterMeta with spec := { shardWidth := 4, requestTemplate := #[#[1, 2]] } }
  t := t.record "pin.row_width_mismatch" badRow.validate.isOk.not
  let tooManyHops := { committedOuterMeta with
    hopPins := committedOuterMeta.hopPins ++ committedOuterMeta.hopPins ++ committedOuterMeta.hopPins }
  t := t.record "pin.exceeds_max_hops" tooManyHops.validate.isOk.not
  let badVkLen := { committedOuterMeta with
    hopPins := committedOuterMeta.hopPins.set! 0 { committedOuterMeta.hopPins[0]! with vkDigest := ⟨#[0x01]⟩ } }
  t := t.record "pin.short_vk_digest" badVkLen.validate.isOk.not
  -- Manifest traversal / digest / version mutations.
  let badMetaFile := { committedManifest with metaFile := "../evil.ixon" }
  t := t.record "pin.manifest_traversal" badMetaFile.validate.isOk.not
  let badVer := { committedManifest with version := 2 }
  t := t.record "pin.manifest_version" badVer.validate.isOk.not
  let badHops := { committedManifest with hops := 0 }
  t := t.record "pin.manifest_zero_hops" badHops.validate.isOk.not
  let badEntryFile := { committedManifest with
    entries := #[{ key := "k", vkFile := "sub/vk", vkDigest := ByteArray.mk (Array.replicate 32 0) }] }
  t := t.record "pin.manifest_slash_vk" badEntryFile.validate.isOk.not
  let badEntryDigest := { committedManifest with
    entries := #[{ key := "k", vkFile := "a.vk", vkDigest := ByteArray.mk (Array.replicate 31 0) }] }
  t := t.record "pin.manifest_short_vk" badEntryDigest.validate.isOk.not
  return t

def runVerifyReportMutants (t0 : Tally) : Tally := Id.run do
  let mut t := t0
  let base := VerifyReport.mkCapped .accepted 0 "mutants" "target" (some "abcd") "ok" #[
    Diagnostic.mkCapped .info .ok "sub" "msg" (some "hint")
  ]
  let enc := base.encode
  -- Header & tag mutations.
  for idx in [0, 1, 2, 3, 4] do
    t := t.record s!"report.flip_{idx}" (VerifyReport.decode (flipByte enc idx 0x05)).isOk.not
  -- Trailing byte and truncation.
  t := t.record "report.trailing" (VerifyReport.decode (enc.push 0x42)).isOk.not
  t := t.record "report.truncated" (VerifyReport.decode (enc.extract 0 (enc.size - 1))).isOk.not
  -- Invalid outcome tag (0x04) at byte 5 (byte 4 is ToolReportKind.verifyReport = 0x00).
  t := t.record "report.bad_outcome" (VerifyReport.decode (flipByte enc 5 0x04)).isOk.not
  -- Invalid UTF-8 in tool string (first byte after header+kind+outcome+exit+u32 len = offset 11).
  t := t.record "report.bad_utf8" (VerifyReport.decode (flipByte enc 11 0xFF)).isOk.not
  -- Cap enforcement guard: oversized report rejected by encodeChecked.
  let huge := VerifyReport.mkCapped .accepted 0 "t" "x" none "" #[]
  let tooBig : VerifyReport := { huge with tool := String.ofList (List.replicate (SHOWN_CAP + 5) 'z') }
  t := t.record "report.encodeChecked_cap" tooBig.encodeChecked.isOk.not
  return t

def runBinaryCertMutants (t0 : Tally) : Tally := Id.run do
  let mut t := t0
  let cert := encodeSampleBinaryCert
  if !checkSampleBinaryCert cert then
    return t.record "bcert.valid_baseline" false
  -- Flip every single byte of header and body!
  for idx in [0:cert.size] do
    t := t.record s!"bcert.flip_{idx}" (!checkSampleBinaryCert (flipByte cert idx 0x01))
  t := t.record "bcert.truncated" (!checkSampleBinaryCert (cert.extract 0 (cert.size - 1)))
  t := t.record "bcert.trailing" (!checkSampleBinaryCert (cert.push 0x00))
  -- Re-signed semantic mutation: ctVerified header=1 while func ctVerified=0.
  let badCt := flipByte cert 41 0x01
  let badCtSigned := pushU64LE (pushU64LE (badCt.extract 0 4) (UInt64.ofNat (badCt.size - 20)))
    (fnv1a badCt 20 (badCt.size - 20)) ++ badCt.extract 20 badCt.size
  t := t.record "bcert.resigned_ct_mismatch" (!checkSampleBinaryCert badCtSigned)
  return t

def runWidthWrapMutants (t0 : Tally) : Tally := Id.run do
  let mut t := t0
  let edges : Array UInt64 := #[
    0, 1, 127, 128, 255, 256, 32767, 32768, 65535, 65536,
    2147483647, 2147483648, 4294967295, 4294967296,
    9223372036854775807, 9223372036854775808, 18446744073709551615
  ]
  -- Planted buggy width predicates: every single one MUST be killed by `edges`.
  let preds : List (String × (UInt64 → Bool)) := [
    ("w8.sign_mask_7f", fun x => x.toUInt8.toUInt64 == (x &&& 0x7F)),
    ("w16.trunc_to_ff", fun x => x.toUInt16.toUInt64 == (x &&& 0xFF)),
    ("w32.signed_clamp", fun x => x.toUInt32.toUInt64 == (x &&& 0x7FFFFFFF)),
    ("w64.fixnum_63bit", fun x => x == (x &&& 0x7FFFFFFFFFFFFFFF)),
    ("w32.lossless_cast", fun x => x.toUInt32.toUInt64 == x),
    ("w64.add1_no_wrap", fun x => x + 1 > x),
    ("w64.sub1_no_wrap", fun x => x - 1 < x),
    ("w64.neg_nonzero", fun x => x == 0 || (-x) != x),
    ("w64.shl_unmasked", fun x => (x <<< 64) == (x <<< 0) && (x <<< 65) == (x <<< 0))
  ]
  for (name, p) in preds do
    t := t.record name (edges.any fun v => !p v)
  return t

def runAll : Tally :=
  let t : Tally := {}
  let t := runTagN4Mutants t
  let t := runStarkShrinkerPinMutants t
  let t := runVerifyReportMutants t
  let t := runBinaryCertMutants t
  runWidthWrapMutants t

def parseOut (args : List String) : Except String (Option System.FilePath) :=
  match args with
  | [] => .ok none
  | ["--out", p] => .ok (some p)
  | _ => .error "usage: mutants [--out PATH]"

end Tests.Adversarial.Mutants

open Tests.Adversarial.Mutants Ix.Diagnostics in
def main (args : List String) : IO UInt32 := do
  let out? ← match parseOut args with
    | .ok v => pure v
    | .error e => IO.eprintln s!"mutants: {e}"; return 2
  let tally := runAll
  let total := tally.total
  let pct100 := if total == 0 then 0 else (tally.killed * 10000) / total
  let pctWhole := pct100 / 100
  let pctFrac := pct100 % 100
  let ok := total > 0 && tally.killed * 100 >= total * 95
  let outcome : VerifyOutcome := if ok then .accepted else .rejected
  let exitCode : UInt8 := if ok then 0 else 1
  let mut diags : Array Diagnostic := #[
    Diagnostic.mkCapped (if ok then .info else .error)
      (if ok then .ok else .verifierRejected)
      "mutation-kill"
      s!"killed={tally.killed}/{total} ({pctWhole}.{if pctFrac < 10 then "0" else ""}{pctFrac}%), survived={tally.survived}"
  ]
  for s in tally.survivors do
    diags := diags.push (Diagnostic.mkCapped .warning .verifierDisagreement s "mutant survived")
  let report := VerifyReport.mkCapped outcome exitCode "w2f-mutants"
    "TagN+OuterTiling2Meta+VerifyReport+BinaryCert+WidthWrap"
    none
    s!"killed={tally.killed}; survived={tally.survived}; total={total}; kill_rate_bp={pct100}"
    diags
  let encoded := report.encode
  match VerifyReport.decode encoded with
  | .error e => IO.eprintln s!"mutants: E9 0F self-decode failed: {e}"; return 1
  | .ok r => if r != report then IO.eprintln "mutants: E9 0F round-trip mismatch"; return 1
  if let some outPath := out? then
    if let some parent := outPath.parent then
      if !parent.toString.isEmpty then IO.FS.createDirAll parent
    IO.FS.writeBinFile outPath encoded
  IO.println report.formatText
  return exitCode.toUInt32
