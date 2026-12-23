import Ix.Diagnostics.Report
import Ix.TagRegistry

/-!
# Edge & `J4`/`J5` Width-Wrap Smoke Fuzzer (`Tests/Adversarial/WidthWrapFuzz.lean`)

Executes `>= 10,000,000` (`10^7`) deterministic SplitMix64 + boundary checks across:
- `UInt8`, `UInt16`, `UInt32`, `UInt64` wrap, truncation, sign/zero extension,
  shift-mask, and unsigned/signed comparison invariants at exact edge values
  (`0`, `1`, `2^7-1`, `2^7`, `2^8-1`, `2^8`, `2^15-1`, `2^15`, `2^16-1`, `2^16`,
   `2^31-1`, `2^31`, `2^32-1`, `2^32`, `2^63-1`, `2^63`, `2^64-1`).
- Little-endian `u16`/`u32`/`u64` and `TagN(0/2/4)` canonical encoding/decoding
  round-trips and overflow / non-canonical rung rejection.

Emits a canonical `IxON` `E9 0F 00 06` (`VerifyReport`) `.ixon` envelope via
`Ix.Diagnostics.VerifyReport.encode` (zero JSON).

Usage:
  `width-wrap-fuzz [--count N] [--seed S] [--out PATH]`
  (default `--count 10000000`, `--seed 0x1020304050607080`)
-/

set_option autoImplicit false

namespace Tests.Adversarial.WidthWrapFuzz

open Ix.Diagnostics

/-! ## Deterministic SplitMix64 PRNG -/

@[inline] def sm64Next (s : UInt64) : UInt64 × UInt64 :=
  let s' := s + 0x9e3779b97f4a7c15
  let z := (s' ^^^ (s' >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s')

/-! ## Exact Boundary Corpus (`UInt8` / `UInt16` / `UInt32` / `UInt64`) -/

def edges : Array UInt64 := #[
  0,
  1,
  2,
  126,
  127,          -- 2^7 - 1 (Int8.max)
  128,          -- 2^7     (Int8.min unsigned)
  254,
  255,          -- 2^8 - 1 (UInt8.max)
  256,          -- 2^8
  257,
  32767,        -- 2^15 - 1 (Int16.max)
  32768,        -- 2^15
  65535,        -- 2^16 - 1 (UInt16.max)
  65536,        -- 2^16
  65537,
  2147483647,   -- 2^31 - 1 (Int32.max)
  2147483648,   -- 2^31
  4294967295,   -- 2^32 - 1 (UInt32.max)
  4294967296,   -- 2^32
  4294967297,
  9223372036854775806,  -- 2^63 - 2
  9223372036854775807,  -- 2^63 - 1 (Int64.max / pre-W2 fixnum max)
  9223372036854775808,  -- 2^63     (Int64.min unsigned)
  9223372036854775809,  -- 2^63 + 1
  18446744073709551614, -- 2^64 - 2
  18446744073709551615  -- 2^64 - 1 (UInt64.max)
]

/-! ## `TagN(0/2/4)` Reference Codec for Edge & Overflow Checks -/

private def tagNEnd1 (f : Nat) : UInt64 := (1 : UInt64) <<< (UInt64.ofNat (8 - f - 1))
private def tagNEnd2 (f : Nat) : UInt64 := tagNEnd1 f + ((1 : UInt64) <<< (UInt64.ofNat (8 - f - 2 + 8)))
private def tagNEnd3 (f : Nat) : UInt64 := tagNEnd2 f + ((1 : UInt64) <<< (16 : UInt64))
private def tagNEnd4 (f : Nat) : UInt64 := tagNEnd3 f + ((1 : UInt64) <<< (24 : UInt64))
private def tagNEnd5 (f : Nat) : UInt64 := tagNEnd4 f + ((1 : UInt64) <<< (32 : UInt64))

private def pushLE (buf : ByteArray) (v : UInt64) (n : Nat) : ByteArray :=
  match n with
  | 0 => buf
  | k + 1 => pushLE (buf.push v.toUInt8) (v >>> 8) k

private def readLE (buf : ByteArray) (off n : Nat) : Option UInt64 :=
  if off + n > buf.size then none
  else
    let rec go (i : Nat) (acc : UInt64) : UInt64 :=
      match i with
      | 0 => acc
      | k + 1 =>
        let idx := off + k
        go k ((acc <<< 8) ||| buf[idx]!.toUInt64)
    some (go n 0)

def tagNEncode (f : Nat) (flag : UInt8) (val : UInt64) : ByteArray :=
  let lead := UInt8.ofNat (1 <<< (8 - f - 1))
  let mbit := UInt8.ofNat (1 <<< (8 - f - 2))
  let hdr (payload : UInt8) : UInt8 :=
    if f == 0 then payload else (flag <<< (UInt8.ofNat (8 - f))) ||| payload
  let e1 := tagNEnd1 f
  let e2 := tagNEnd2 f
  let e3 := tagNEnd3 f
  let e4 := tagNEnd4 f
  let e5 := tagNEnd5 f
  if val < e1 then
    ByteArray.empty.push (hdr val.toUInt8)
  else if val < e2 then
    let v := val - e1
    (ByteArray.empty.push (hdr (lead ||| (v >>> 8).toUInt8))).push v.toUInt8
  else if val < e3 then
    pushLE (ByteArray.empty.push (hdr (lead ||| mbit))) (val - e2) 2
  else if val < e4 then
    pushLE (ByteArray.empty.push (hdr (lead ||| mbit ||| 1))) (val - e3) 3
  else if val < e5 then
    pushLE (ByteArray.empty.push (hdr (lead ||| mbit ||| 2))) (val - e4) 4
  else
    pushLE (ByteArray.empty.push (hdr (lead ||| mbit ||| 3))) (val - e5) 8

def tagNDecodeExact (f : Nat) (buf : ByteArray) : Option (UInt8 × UInt64) :=
  if buf.size == 0 then none
  else
    let b0 := buf[0]!
    let shift := UInt8.ofNat (8 - f)
    let mask := UInt8.ofNat ((1 <<< (8 - f)) - 1)
    let flag := if f == 0 then 0 else b0 >>> shift
    let payload := b0 &&& mask
    let lead := UInt8.ofNat (1 <<< (8 - f - 1))
    let mbit := UInt8.ofNat (1 <<< (8 - f - 2))
    let e1 := tagNEnd1 f
    let e2 := tagNEnd2 f
    let e3 := tagNEnd3 f
    let e4 := tagNEnd4 f
    let e5 := tagNEnd5 f
    if (payload &&& lead) == 0 then
      if buf.size != 1 then none else some (flag, payload.toUInt64)
    else if (payload &&& mbit) == 0 then
      if buf.size != 2 then none
      else
        let hi := (payload &&& (mbit - 1)).toUInt64
        let lo := buf[1]!.toUInt64
        some (flag, e1 + (hi <<< 8) + lo)
    else
      let code := (payload &&& (mbit - 1)).toNat
      match code with
      | 0 =>
        if buf.size != 3 then none
        else (readLE buf 1 2).map fun v => (flag, e2 + v)
      | 1 =>
        if buf.size != 4 then none
        else (readLE buf 1 3).map fun v => (flag, e3 + v)
      | 2 =>
        if buf.size != 5 then none
        else (readLE buf 1 4).map fun v => (flag, e4 + v)
      | 3 =>
        if buf.size != 9 then none
        else match readLE buf 1 8 with
          | none => none
          | some v =>
            -- Reject 8-byte rung overflow where `e5 + v >= 2^64`.
            if v > UInt64.ofNat (UInt64.size - 1) - e5 then none
            else some (flag, e5 + v)
      | _ => none

/-! ## Fast Scalar Width-Wrap Check Kernel (Zero Allocation per Iteration) -/

/-- Check one `(a, b)` pair across `UInt8`/`UInt16`/`UInt32`/`UInt64` truncation,
wrap arithmetic, shift-masking, sign-extension, and comparison boundaries.
Returns `(passedChecks, failedChecks)`. -/
@[inline] def checkWidthPair (a b : UInt64) : Nat × Nat :=
  let a8 := a.toUInt8; let b8 := b.toUInt8
  let a16 := a.toUInt16; let b16 := b.toUInt16
  let a32 := a.toUInt32; let b32 := b.toUInt32
  -- 1. Narrowing truncations agree with explicit bitmasks.
  let c1 := (a8.toUInt64 == (a &&& 0xFF)) && (b8.toUInt64 == (b &&& 0xFF))
  let c2 := (a16.toUInt64 == (a &&& 0xFFFF)) && (b16.toUInt64 == (b &&& 0xFFFF))
  let c3 := (a32.toUInt64 == (a &&& 0xFFFFFFFF)) && (b32.toUInt64 == (b &&& 0xFFFFFFFF))
  -- 2. Wrap-around add/sub/mul match masked 64-bit arithmetic identically.
  let c4 := ((a8 + b8).toUInt64 == ((a + b) &&& 0xFF)) &&
            ((a8 - b8).toUInt64 == ((a - b) &&& 0xFF)) &&
            ((a8 * b8).toUInt64 == ((a * b) &&& 0xFF))
  let c5 := ((a16 + b16).toUInt64 == ((a + b) &&& 0xFFFF)) &&
            ((a16 - b16).toUInt64 == ((a - b) &&& 0xFFFF)) &&
            ((a16 * b16).toUInt64 == ((a * b) &&& 0xFFFF))
  let c6 := ((a32 + b32).toUInt64 == ((a + b) &&& 0xFFFFFFFF)) &&
            ((a32 - b32).toUInt64 == ((a - b) &&& 0xFFFFFFFF)) &&
            ((a32 * b32).toUInt64 == ((a * b) &&& 0xFFFFFFFF))
  -- 3. Two's complement negation & complement involution at exact wrap boundaries.
  let c7 := ((~~~(~~~a8)) == a8) && ((a8 + (-a8)) == 0) &&
            ((~~~(~~~a16)) == a16) && ((a16 + (-a16)) == 0) &&
            ((~~~(~~~a32)) == a32) && ((a32 + (-a32)) == 0) &&
            ((~~~(~~~a)) == a) && ((a + (-a)) == 0)
  -- 4. Shift-count masking (`mod 8/16/32/64`) and division/remainder invariant.
  let s8 := b8 &&& 7
  let s16 := b16 &&& 15
  let s32 := b32 &&& 31
  let s64 := b &&& 63
  let c8 := ((a8 <<< b8) == (a8 <<< s8)) && ((a8 >>> b8) == (a8 >>> s8)) &&
            ((a16 <<< b16) == (a16 <<< s16)) && ((a16 >>> b16) == (a16 >>> s16)) &&
            ((a32 <<< b32) == (a32 <<< s32)) && ((a32 >>> b32) == (a32 >>> s32)) &&
            ((a <<< b) == (a <<< s64)) && ((a >>> b) == (a >>> s64))
  -- 5. Zero-extension monotonicity & signed round-trip (`UIntN -> IntN -> UIntN`).
  let c9 := (a8.toUInt16.toUInt32.toUInt64 == a8.toUInt64) &&
            (a16.toUInt32.toUInt64 == a16.toUInt64) &&
            (a8.toInt8.toUInt8 == a8) &&
            (a16.toInt16.toUInt16 == a16) &&
            (a32.toInt32.toUInt32 == a32) &&
            (a.toInt64.toUInt64 == a)
  -- 6. Unsigned subtraction wrap symmetry & div/rem identity (`d != 0`).
  let c10 := ((a - b) + b == a) && ((a + b) - b == a) &&
             ((a ^^^ b) ^^^ b == a) &&
             (if b == 0 then true else (a / b) * b + (a % b) == a)
  let okCount :=
    (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0) +
    (if c4 then 1 else 0) + (if c5 then 1 else 0) + (if c6 then 1 else 0) +
    (if c7 then 1 else 0) + (if c8 then 1 else 0) + (if c9 then 1 else 0) +
    (if c10 then 1 else 0)
  (okCount, 10 - okCount)

/-- Check `TagN(f)` round-trip across every edge + rung transition boundary and verify
8-byte overflow values fail closed. -/
def checkTagNRungs : Nat × Nat := Id.run do
  let mut ok := 0
  let mut bad := 0
  for f in [0, 2, 4] do
    let maxFlag : UInt8 := UInt8.ofNat ((1 <<< f) - 1)
    let e1 := tagNEnd1 f
    let e2 := tagNEnd2 f
    let e3 := tagNEnd3 f
    let e4 := tagNEnd4 f
    let e5 := tagNEnd5 f
    let rungEdges : Array UInt64 := #[
      0, 1, e1 - 1, e1, e1 + 1,
      e2 - 1, e2, e2 + 1,
      e3 - 1, e3, e3 + 1,
      e4 - 1, e4, e4 + 1,
      e5 - 1, e5, e5 + 1,
      0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF
    ]
    for v in rungEdges ++ edges do
      for flag in ([0, maxFlag] : List UInt8) do
        let enc := tagNEncode f flag v
        match tagNDecodeExact f enc with
        | some (df, dv) =>
          if df == flag && dv == v then ok := ok + 1 else bad := bad + 1
        | none => bad := bad + 1
        -- Trailing byte must fail closed.
        if (tagNDecodeExact f (enc.push 0x00)).isNone then ok := ok + 1 else bad := bad + 1
    -- 8-byte rung overflow (`e5 + (u64::MAX - e5 + 1) >= 2^64`) must reject.
    let ovfPayload := (UInt64.ofNat (UInt64.size - 1) - e5) + 1
    let lead := UInt8.ofNat (1 <<< (8 - f - 1))
    let mbit := UInt8.ofNat (1 <<< (8 - f - 2))
    let ovfBuf := pushLE (ByteArray.empty.push (lead ||| mbit ||| 3)) ovfPayload 8
    if (tagNDecodeExact f ovfBuf).isNone then ok := ok + 1 else bad := bad + 1
    let maxBuf := pushLE (ByteArray.empty.push (lead ||| mbit ||| 3)) 0xFFFFFFFFFFFFFFFF 8
    if (tagNDecodeExact f maxBuf).isNone then ok := ok + 1 else bad := bad + 1
  return (ok, bad)

/-- Check `UInt16`/`UInt32`/`UInt64` little-endian round-trips on `edges`. -/
def checkLeCodecs : Nat × Nat := Id.run do
  let mut ok := 0
  let mut bad := 0
  for v in edges do
    let b2 := pushLE ByteArray.empty v 2
    if readLE b2 0 2 == some (v &&& 0xFFFF) then ok := ok + 1 else bad := bad + 1
    let b4 := pushLE ByteArray.empty v 4
    if readLE b4 0 4 == some (v &&& 0xFFFFFFFF) then ok := ok + 1 else bad := bad + 1
    let b8 := pushLE ByteArray.empty v 8
    if readLE b8 0 8 == some v then ok := ok + 1 else bad := bad + 1
    if (readLE b8 0 9).isNone then ok := ok + 1 else bad := bad + 1
  return (ok, bad)

/-- Check `Ix.TagRegistry` header decoding rejects malformed/truncated/wrong-version inputs. -/
def checkHeaderEdges : Nat × Nat := Id.run do
  let mut ok := 0
  let mut bad := 0
  for b in #[0x00, 0x04, 0xB0, 0xC0, 0xD0, 0xE0, 0xEC, 0xF6] do
    if (Ix.TagRegistry.peekHeader ⟨#[b]⟩).isOk then bad := bad + 1 else ok := ok + 1
  for sub in #[0x00, 0x09, 0x0F, 0x10, 0x12] do
    -- Valid 0.6.0 header
    if (Ix.TagRegistry.peekHeader ⟨#[0xE9, sub, 0x00, 0x06]⟩).isOk then ok := ok + 1 else bad := bad + 1
    -- Truncated header
    if (Ix.TagRegistry.peekHeader ⟨#[0xE9, sub, 0x00]⟩).isOk then bad := bad + 1 else ok := ok + 1
    -- Unsupported major versions
    for maj in #[0x01, 0x02, 0x04, 0xFF] do
      if (Ix.TagRegistry.peekHeader ⟨#[0xE9, sub, maj, 0x06]⟩).isOk then bad := bad + 1 else ok := ok + 1
    -- Unsupported 0.x minor versions
    for min in #[0x00, 0x05, 0x07] do
      if (Ix.TagRegistry.peekHeader ⟨#[0xE9, sub, 0x00, min]⟩).isOk then bad := bad + 1 else ok := ok + 1
  return (ok, bad)

/-- Run the complete edge + SplitMix64 width-wrap smoke fuzz suite (`>= totalTarget` checks). -/
def runFuzz (totalTarget : Nat) (seed : UInt64) : Nat × Nat × Nat × Nat × String := Id.run do
  let mut ok := 0
  let mut bad := 0
  -- 1. Exhaustive edge x edge Cartesian product.
  let nEdges := edges.size
  for i in [0:nEdges] do
    let a := edges[i]!
    for j in [0:nEdges] do
      let b := edges[j]!
      let (p, f) := checkWidthPair a b
      ok := ok + p
      bad := bad + f
  let edgeBad := bad
  -- 2. TagN rung boundaries, LE codecs, and header edges.
  let (tp, tf) := checkTagNRungs
  ok := ok + tp; bad := bad + tf
  let (lp, lf) := checkLeCodecs
  ok := ok + lp; bad := bad + lf
  let (hp, hf) := checkHeaderEdges
  ok := ok + hp; bad := bad + hf
  -- 3. Deterministic SplitMix64 loop until `ok + bad >= totalTarget` (10 checks per iteration).
  let mut st := seed
  let mut rngIters := 0
  let mut rngBad := 0
  while ok + bad < totalTarget do
    let (a, st1) := sm64Next st
    let (b, st2) := sm64Next st1
    st := st2
    let (p, f) := checkWidthPair a b
    ok := ok + p
    bad := bad + f
    rngBad := rngBad + f
    rngIters := rngIters + 1
  let breakdown := s!"edge_bad={edgeBad}; tagn_bad={tf}; le_bad={lf}; hdr_bad={hf}; rng_bad={rngBad}"
  return (ok, bad, nEdges * nEdges, rngIters, breakdown)

def parseCli (args : List String) : Except String (Nat × UInt64 × Option System.FilePath) := do
  let rec go (xs : List String) (count : Nat) (seed : UInt64) (out? : Option System.FilePath) := do
    match xs with
    | [] => pure (count, seed, out?)
    | "--count" :: n :: rest =>
      let some c := n.toNat? | throw s!"bad --count {n}"
      go rest c seed out?
    | "--seed" :: s :: rest =>
      let some v := s.toNat? | throw s!"bad --seed {s}"
      go rest count (UInt64.ofNat v) out?
    | "--out" :: p :: rest =>
      go rest count seed (some p)
    | arg :: _ => throw s!"unknown argument {arg}"
  go args 10000000 0x1020304050607080 none

end Tests.Adversarial.WidthWrapFuzz

open Tests.Adversarial.WidthWrapFuzz Ix.Diagnostics in
def main (args : List String) : IO UInt32 := do
  let (target, seed, out?) ← match parseCli args with
    | .ok v => pure v
    | .error e =>
      IO.eprintln s!"width-wrap-fuzz: {e}"
      return 2
  let t0 ← IO.monoMsNow
  let (ok, bad, edgePairs, rngIters, breakdown) := runFuzz target seed
  let ms := (← IO.monoMsNow) - t0
  let total := ok + bad
  let outcome : VerifyOutcome := if bad == 0 && total >= target then .accepted else .rejected
  let exitCode : UInt8 := if outcome == .accepted then 0 else 1
  let diag : Diagnostic :=
    if bad == 0 && total >= target then
      Diagnostic.mkCapped .info .ok "width-wrap-fuzz"
        s!"passed {ok}/{total} checks (edge_pairs={edgePairs}, rng_iters={rngIters}, ms={ms}, seed={seed.toNat})"
    else
      Diagnostic.mkCapped .error .verifierDisagreement "width-wrap-fuzz"
        s!"failed={bad}, passed={ok}, total={total}, target={target}, {breakdown}, ms={ms}"
  let report : VerifyReport :=
    VerifyReport.mkCapped outcome exitCode "width-wrap-fuzz"
      "UInt8/UInt16/UInt32/UInt64+TagN+Header"
      none
      s!"total_checks={total}; passed={ok}; failed={bad}; edge_pairs={edgePairs}; rng_iters={rngIters}; {breakdown}; elapsed_ms={ms}"
      #[diag]
  let encoded := report.encode
  match VerifyReport.decode encoded with
  | .error e =>
    IO.eprintln s!"width-wrap-fuzz: internal E9 0F self-decode failed: {e}"
    return 1
  | .ok decoded =>
    if decoded != report then
      IO.eprintln "width-wrap-fuzz: internal E9 0F round-trip mismatch"
      return 1
  if let some outPath := out? then
    if let some parent := outPath.parent then
      if !parent.toString.isEmpty then IO.FS.createDirAll parent
    IO.FS.writeBinFile outPath encoded
  IO.println report.formatText
  return exitCode.toUInt32
