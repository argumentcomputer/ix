import Ix.Diagnostics.Report
import Ix.TagRegistry
import Ix.Address.B2M16
import Ix.Claim

/-!
# Gate-5 Real Production Lean Codec Fuzz Harness (`Tests/Adversarial/Gate5RealCodecsFuzz.lean`)

Exercises real production Lean codecs (no local reference copies):
1. `Ix.TagRegistry`: all `ObjectTag.all` headers, `minor`-bump invariance,
   `major`/dev/test-only rejection, malformed prefixes, and `validateValidatorId`
   across all `0..255`.
2. `Ix.Address.B2M16`: `hashAndOutboard` + `verifyWithOutboard` across edge sizes
   (`0`, `1`, `127`, `128`, `16383`, `16384`, `16385`, `32769`) + 1-bit data/outboard
   tamper, truncation, and dev-version `0xFF.00` rejection.
3. `Ix.ClaimV1`: `ser` / `de` round-trips across `eval`, `check`, `checkEnv`,
   `contains`, `catalog`, `binding`, and `compile` (`E8 05 01 00 07`) with
   boundary `abiArity` values, plus truncation, trailing bytes, legacy `0x04` and
   dev `0xFF` version rejection, and 1-bit tamper checks.
4. Optional `--ixcc-report PATH`: cross-decodes a canonical `E9 0F 01 00` report
   produced by an `IxCC` real-codec fuzz run covering `UnifiedBinaryCertV1` and
   `CompileClaimV1`.

Emits a canonical `IxON` `E9 0F 01 00` (`VerifyReport`) envelope (zero JSON).
-/

set_option autoImplicit false

namespace Tests.Adversarial.Gate5RealCodecsFuzz

open Ix.Diagnostics

@[inline] def sm64Next (s : UInt64) : UInt64 × UInt64 :=
  let s' := s + 0x9e3779b97f4a7c15
  let z := (s' ^^^ (s' >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s')

def addrV1FromU64 (x : UInt64) : AddressV1 := Id.run do
  let mut bs := ByteArray.emptyWithCapacity 64
  for i in [0:64] do
    let shift := UInt64.ofNat ((i % 8) * 8)
    let mix : UInt8 := ((x >>> shift).toUInt8) ^^^ UInt8.ofNat (i * 19 + 7)
    bs := bs.push mix
  return ⟨bs⟩

def edgesU64 : Array UInt64 := #[
  0, 1, 2, 127, 128, 255, 256, 16511, 16512,
  65535, 65536, 2147483647, 4294967295, 4294967296,
  9223372036854775807, 9223372036854775808,
  18446744073709551614, 18446744073709551615
]

def flipByte (bs : ByteArray) (idx : Nat) (mask : UInt8) : ByteArray :=
  if idx < bs.size then bs.set! idx (bs[idx]! ^^^ mask) else bs

def checkTagRegistry (iters : Nat) (seed : UInt64) : Nat × Nat := Id.run do
  let mut ok := 0
  let mut bad := 0
  -- All 85 ObjectTag entries.
  for tag in Ix.TagRegistry.ObjectTag.all do
    let hdr := Ix.TagRegistry.encodeHeader tag Ix.IxVersion.current
    if tag.isTestOnly then
      if (Ix.TagRegistry.peekHeader hdr false).isOk then bad := bad + 1 else ok := ok + 1
      match Ix.TagRegistry.peekHeader hdr true with
      | .ok p => if p.tag == tag then ok := ok + 1 else bad := bad + 1
      | .error _ => bad := bad + 1
    else
      match Ix.TagRegistry.peekHeader hdr false with
      | .ok p => if p.tag == tag then ok := ok + 1 else bad := bad + 1
      | .error _ => bad := bad + 1
    if tag.carriesIxVersion && hdr.size == 4 then
      let minorBump := hdr.set! 3 1
      match Ix.TagRegistry.peekHeader minorBump tag.isTestOnly none with
      | .ok p => if p.tag == tag then ok := ok + 1 else bad := bad + 1
      | .error _ => bad := bad + 1
      if (Ix.TagRegistry.peekHeader minorBump tag.isTestOnly (some 0)).isOk then
        bad := bad + 1
      else
        ok := ok + 1
      let majBad := hdr.set! 2 0x02
      if (Ix.TagRegistry.peekHeader majBad true).isOk then bad := bad + 1 else ok := ok + 1
      let devBad := hdr.set! 2 0xFF
      if (Ix.TagRegistry.peekHeader devBad true).isOk then bad := bad + 1 else ok := ok + 1
      if (Ix.TagRegistry.peekHeader (hdr.extract 0 3) true).isOk then bad := bad + 1 else ok := ok + 1
  -- All 256 validator IDs.
  for v in [0:256] do
    let vid := UInt8.ofNat v
    let want := v == 0 || v == 3 || v == 4 || v == 5 || (10 ≤ v && v ≤ 17)
    if (Ix.TagRegistry.validateValidatorId vid).isOk == want then ok := ok + 1 else bad := bad + 1
  -- Randomized header fuzz.
  let mut st := seed
  for _ in [0:iters] do
    let (r, st1) := sm64Next st
    st := st1
    let len := (r % 5).toNat
    let mut bs := ByteArray.emptyWithCapacity len
    for j in [0:len] do
      bs := bs.push ((r >>> UInt64.ofNat (j * 8)).toUInt8)
    match Ix.TagRegistry.peekHeader bs false with
    | .ok p =>
      if !p.tag.isTestOnly && p.payloadOffset ≤ len then ok := ok + 1 else bad := bad + 1
    | .error _ =>
      ok := ok + 1
  return (ok, bad)

def checkB2M16 (iters : Nat) (seed : UInt64) : Nat × Nat := Id.run do
  let mut ok := 0
  let mut bad := 0
  let sizes : Array Nat := #[0, 1, 63, 127, 128, 1024, 16383, 16384, 16385, 32769]
  for sz in sizes do
    let mut data := ByteArray.emptyWithCapacity sz
    for i in [0:sz] do
      data := data.push (UInt8.ofNat ((i * 131 + 17) % 256))
    let (rt, ob) := Ix.Address.B2M16.hashAndOutboard data Ix.IxVersion.current
    if (Ix.Address.B2M16.verifyWithOutboard rt ob data none).isOk then ok := ok + 1 else bad := bad + 1
    if sz > 0 then
      let tam := flipByte data (sz / 2) 0x01
      if (Ix.Address.B2M16.verifyWithOutboard rt ob tam none).isOk then bad := bad + 1 else ok := ok + 1
    if ob.size > 0 then
      let obTrunc := ob.extract 0 (ob.size - 1)
      if (Ix.Address.B2M16.verifyWithOutboard rt obTrunc data none).isOk then bad := bad + 1 else ok := ok + 1
      let obDev := flipByte ob 2 (ob[2]! ^^^ 0xFF)
      if (Ix.Address.B2M16.verifyWithOutboard rt obDev data none).isOk then bad := bad + 1 else ok := ok + 1
    -- Minor bump invariance.
    let (rt11, ob11) := Ix.Address.B2M16.hashAndOutboard data ⟨0x01, 0x01⟩
    if rt == rt11 && ob.extract 4 ob.size == ob11.extract 4 ob11.size &&
       (Ix.Address.B2M16.verifyWithOutboard rt11 ob11 data none).isOk &&
       !(Ix.Address.B2M16.verifyWithOutboard rt11 ob11 data (some 0x00)).isOk then
      ok := ok + 1
    else
      bad := bad + 1
  let mut st := seed
  for _ in [0:iters] do
    let (r, st1) := sm64Next st
    st := st1
    let len := (r % 257).toNat
    let mut data := ByteArray.emptyWithCapacity len
    for i in [0:len] do
      data := data.push (UInt8.ofNat ((r.toNat + i * 37) % 256))
    let (rt, ob) := Ix.Address.B2M16.hashAndOutboard data Ix.IxVersion.current
    if (Ix.Address.B2M16.verifyWithOutboard rt ob data none).isOk then ok := ok + 1 else bad := bad + 1
    if len > 0 then
      let tam := flipByte data (r.toNat % len) 0x01
      if (Ix.Address.B2M16.verifyWithOutboard rt ob tam none).isOk then bad := bad + 1 else ok := ok + 1
  return (ok, bad)

def checkClaimV1 (iters : Nat) (seed : UInt64) : Nat × Nat := Id.run do
  let mut ok := 0
  let mut bad := 0
  let mut st := seed
  for i in [0:iters] do
    let (r, st1) := sm64Next st
    st := st1
    let a := addrV1FromU64 r
    let b := addrV1FromU64 (r * 3 + 1)
    let c := addrV1FromU64 (r * 7 + 2)
    let opt := if (r &&& 1) == 0 then none else some c
    let ctx : Ix.ClaimV1.ClaimContextV1 := { spec := a, binding := b, axioms := opt }
    let arity := edgesU64[(r >>> 16).toNat % edgesU64.size]!
    let pol : Ix.CompilePolicy :=
      match ((r >>> 8) % 3).toNat with
      | 0 => .immortal
      | 1 => .zeroRc
      | _ => .plainRc
    let claim : Ix.ClaimV1.ClaimV1 :=
      match i % 7 with
      | 0 => .eval ctx a b none
      | 1 => .check ctx b opt
      | 2 => .checkEnv ctx a opt
      | 3 => .contains a b
      | 4 => .catalog a
      | 5 => .binding a b
      | _ => .compile { env := a, roleTable := opt, target := b, policy := pol, abiArity := arity, elfHash := c }
    let bs := Ix.ClaimV1.ser claim
    match Ix.ClaimV1.de bs with
    | .ok dec => if dec == claim then ok := ok + 1 else bad := bad + 1
    | .error _ => bad := bad + 1
    if (Ix.ClaimV1.de (bs.extract 0 (bs.size - 1))).isOk then bad := bad + 1 else ok := ok + 1
    if (Ix.ClaimV1.de (bs.push 0x00)).isOk then bad := bad + 1 else ok := ok + 1
    let verOff := if bs[0]! == 0xE8 then 2 else 1
    let badVer := bs.set! verOff (if i % 2 == 0 then 0x04 else 0xFF)
    if (Ix.ClaimV1.de badVer).isOk then bad := bad + 1 else ok := ok + 1
    -- Minor bump accepted with maxMinor?=none, rejected with maxMinor?=some 0.
    let minorBs := bs.set! (verOff + 1) 0x01
    match Ix.ClaimV1.de minorBs none, Ix.ClaimV1.de minorBs (some 0x00) with
    | .ok dec, .error _ => if dec == claim then ok := ok + 1 else bad := bad + 1
    | _, _ => bad := bad + 1
  return (ok, bad)

def parseCli (args : List String) : Except String (Option System.FilePath × Option System.FilePath) :=
  match args with
  | [] => .ok (none, none)
  | ["--out", p] => .ok (some p, none)
  | ["--ixcc-report", r] => .ok (none, some r)
  | ["--ixcc-report", r, "--out", p] => .ok (some p, some r)
  | ["--out", p, "--ixcc-report", r] => .ok (some p, some r)
  | _ => .error "usage: gate5-real-codecs-fuzz [--ixcc-report PATH] [--out PATH]"

end Tests.Adversarial.Gate5RealCodecsFuzz

open Tests.Adversarial.Gate5RealCodecsFuzz Ix.Diagnostics in
def main (args : List String) : IO UInt32 := do
  let (out?, ixccPath?) ← match parseCli args with
    | .ok v => pure v
    | .error e => IO.eprintln s!"gate5-real-codecs-fuzz: {e}"; return 2
  let t0 ← IO.monoMsNow
  let (trOk, trBad) := checkTagRegistry 100000 0xA1B2C3D4E5F60718
  let (bmOk, bmBad) := checkB2M16 4000 0xB2C3D4E5F6071829
  let (clOk, clBad) := checkClaimV1 20000 0xC3D4E5F60718293A
  let mut ixccStatus := "skipped"
  let mut ixccOk := 0
  let mut ixccBad := 0
  if let some p := ixccPath? then
    let bs ← IO.FS.readBinFile p
    match VerifyReport.decode bs with
    | .ok rep =>
      if rep.outcome == .accepted && rep.exitCode == 0 then
        ixccStatus := s!"verified({rep.statement})"
        ixccOk := 1
      else
        ixccStatus := s!"rejected({rep.statement})"
        ixccBad := 1
    | .error e =>
      ixccStatus := s!"decode_error({e})"
      ixccBad := 1
  let ms := (← IO.monoMsNow) - t0
  let ok := trOk + bmOk + clOk + ixccOk
  let bad := trBad + bmBad + clBad + ixccBad
  let outcome : VerifyOutcome := if bad == 0 then .accepted else .rejected
  let exitCode : UInt8 := if bad == 0 then 0 else 1
  let stmt :=
    s!"passed={ok}; failed={bad}; tag_registry={trOk}; b2m16={bmOk}; claim_v1={clOk}; ixcc_report={ixccStatus}; elapsed_ms={ms}"
  let diag : Diagnostic :=
    if bad == 0 then
      Diagnostic.mkCapped .info .ok "gate5-lean-real-codecs" s!"passed={ok}, failed=0, elapsed_ms={ms}"
    else
      Diagnostic.mkCapped .error .verifierDisagreement "gate5-lean-real-codecs" stmt
  let report : VerifyReport :=
    VerifyReport.mkCapped outcome exitCode "gate5-lean-real-codecs"
      "Ix.TagRegistry+Ix.Address.B2M16+Ix.ClaimV1+IxCC.V1"
      none stmt #[diag]
  let encoded := report.encode
  match VerifyReport.decode encoded with
  | .ok decoded =>
    unless decoded == report do
      IO.eprintln "gate5-real-codecs-fuzz: internal E9 0F round-trip mismatch"
      return 1
  | .error e =>
    IO.eprintln s!"gate5-real-codecs-fuzz: internal E9 0F self-decode failed: {e}"
    return 1
  if let some outPath := out? then
    if let some parent := outPath.parent then
      if !parent.toString.isEmpty then IO.FS.createDirAll parent
    IO.FS.writeBinFile outPath encoded
  IO.println report.formatText
  return exitCode.toUInt32
