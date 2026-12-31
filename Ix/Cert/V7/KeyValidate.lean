/-
  Pure-Lean, Zero-FFI Protocol `v7` Dense Verifying-Key Header Validator
  (`Ix.Cert.V7.KeyValidate`).

  Module-compatible validator used by CLI key loaders (`Ix.Cli.FormalAiur`) to:
  1. Reject retired Protocol `v6` verifying keys (layout version `6` or `7`,
     `extDegree = 3`, `Fp^3` BLAKE3) fail-closed with an explicit retirement error.
  2. Reject retired non-contractive binary folding (`maxLogArity = 1`) fail-closed.
  3. Enforce canonical Protocol `v7` (`layout 8`, transparent) and optional `v7-zk`
     (`layout 9`, hiding) header invariants (`extDegree = 5`, `friBatching = 1`,
     `capHeight = 0`, `stage1Pinning = 1`, `CDHZ25` query floor, non-empty circuit list).
-/

module

public import Ix.Cert.V7.Params

set_option autoImplicit false

@[expose] public section

namespace Ix.Cert.V7.KeyValidate

def readU16LE (bs : ByteArray) (off : Nat) : Nat :=
  let b0 := if h : off < bs.size then (bs[off]'h).toNat else 0
  let b1 := if h : off + 1 < bs.size then (bs[off + 1]'h).toNat else 0
  b0 + (b1 <<< 8)

def pushU16LE (bs : ByteArray) (v : Nat) : ByteArray :=
  (bs.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat ((v >>> 8) % 256))

/-- Minimum admissible trace log-height blinding lower bound for Protocol `v7-zk` (`extDegree = 5`),
matching `Cryptix.CertiFRI.Stark.minZkLogDegree numQueries 5 maxLogArity` and Rust
`multi_stark::p3_adapter::zk::min_zk_log_degree(numQueries, 5, maxLogArity)`:
enforces `minLogDegree ≤ 31` and `numQueries * 2 ^ max maxLogArity 1 + 2 * 5 ≤ 2 ^ minLogDegree`
(giving floor `12` at `q = 187, mla = 4`, rejecting `0..11` fail-closed). -/
def v7ZkMinLogDegreeOk (numQueries maxLogArity minLogDegree : Nat) : Bool :=
  let effLogArity := max maxLogArity 1
  let reqRows := numQueries * (1 <<< effLogArity) + 2 * 5
  decide (minLogDegree ≤ 31) && decide (reqRows ≤ (1 <<< minLogDegree))

/-- Validate dense Protocol `v7` (`layout 8`, or `layout 9` when `allowZk = true`) verifying-key
header bytes fail-closed. Explicitly rejects retired Protocol `v6` (`layout 6`/`7`, `extDegree = 3`)
and non-contractive binary folding (`maxLogArity = 1`). -/
def validateV7KeyHeader (bytes : ByteArray) (allowZk : Bool := false) : Except String Unit := do
  if bytes.size < 6 then
    throw s!"verifying key truncated ({bytes.size} bytes < 6)"
  let version := readU16LE bytes 0
  let extDeg := readU16LE bytes 2
  let batching := readU16LE bytes 4
  if version == 7 || version == 6 || extDeg == 3 then
    throw s!"Protocol v6 (Fp^3 BLAKE3, layout {version}, extDegree={extDeg}) verifying keys \
      were retired in Ix 0.6.0; Pure Protocol v7 requires Fp^5 layout 8 (mla=4, lfp=8)"
  let isZk ← match version with
    | 8 => pure false
    | 9 =>
      if allowZk then pure true
      else throw "expected transparent Protocol v7 verifying key (layout 8), got v7-zk (layout 9)"
    | v =>
      throw s!"unsupported verifying key layout version {v} (expected 8 for Pure Protocol v7)"
  unless extDeg == 5 do
    throw s!"Protocol v7 verifying key requires extDegree=5 (Fp^5), got {extDeg}"
  unless batching == 1 do
    throw s!"Protocol v7 verifying key requires FriBatching::Tensor (1), got {batching}"
  let minHeaderBytes := if isZk then 94 else 88
  if bytes.size < minHeaderBytes then
    throw s!"Protocol v7 verifying key truncated ({bytes.size} < {minHeaderBytes} bytes)"
  -- [6..70) = 64-byte BLAKE2b-512 vkDigest64
  -- [70..86) = 8 u16 FRI parameters: lb, cap, lfp, mla, q, cpow, qpow, pinning
  let logBlowup := readU16LE bytes 70
  let capHeight := readU16LE bytes 72
  let logFinalPolyLen := readU16LE bytes 74
  let maxLogArity := readU16LE bytes 76
  let numQueries := readU16LE bytes 78
  let commitPowBits := readU16LE bytes 80
  let queryPowBits := readU16LE bytes 82
  let pinning := readU16LE bytes 84
  if maxLogArity == 1 then
    throw "legacy non-contractive binary folding (mla=1) was retired in Ix 0.6.0; \
      Pure Protocol v7 requires mla=4, lfp=8 (or mla=3, lfp=8)"
  unless capHeight == 0 do
    throw s!"Protocol v7 verifying key requires capHeight=0, got {capHeight}"
  unless logBlowup < 32 do
    throw s!"Protocol v7 verifying key logBlowup {logBlowup} >= 32"
  unless pinning == 1 do
    throw s!"Protocol v7 verifying key requires stage_1_pinning=1, got {pinning}"
  let params : V7Params := {
    logBlowup, numQueries, commitPowBits, queryPowBits, maxLogArity, logFinalPolyLen, capHeight
  }
  unless meetsCdhz25Floor params do
    throw s!"Protocol v7 verifying key FRI parameters (lb={logBlowup}, q={numQueries}, \
      qpow={queryPowBits}, mla={maxLogArity}, lfp={logFinalPolyLen}, cpow={commitPowBits}) \
      do not meet the CDHZ25 128-bit PQ floor"
  let numCircuitsOff := if isZk then 92 else 86
  if isZk then
    let fixedOuter := readU16LE bytes 86
    let randomizerW := readU16LE bytes 88
    let minLogDegree := readU16LE bytes 90
    unless fixedOuter == 1 do
      throw s!"Protocol v7-zk verifying key requires fixed_outer_shape=1, got {fixedOuter}"
    unless randomizerW ≥ 8 do
      throw s!"Protocol v7-zk verifying key requires randomizer_width>=8, got {randomizerW}"
    let maxZkLogDeg := 32 - logBlowup - 1
    unless minLogDegree ≤ maxZkLogDeg do
      throw s!"Protocol v7-zk verifying key minLogDegree {minLogDegree} exceeds max {maxZkLogDeg}"
    unless v7ZkMinLogDegreeOk numQueries maxLogArity minLogDegree do
      let reqRows := numQueries * (1 <<< max maxLogArity 1) + 2 * 5
      throw s!"Protocol v7-zk verifying key minLogDegree {minLogDegree} below blinding lower bound \
        (need {reqRows} <= 2^{minLogDegree} for q={numQueries}, mla={maxLogArity})"
  let numCircuits := readU16LE bytes numCircuitsOff
  unless numCircuits > 0 do
    throw "Protocol v7 verifying key contains 0 circuits"

/-- Minimal syntactically valid Pure Protocol `v7` (`layout 8`, `Fp^5`, `lb=3, mla=4, lfp=8,
q=187, qpow=28, pinning=1`, 1 circuit) verifying-key header fixture for unit tests. -/
def sampleValidV7Vk : ByteArray :=
  let hdr :=
    pushU16LE ByteArray.empty 8   -- layout 8 (Protocol v7)
    |> (pushU16LE · 5)            -- extDegree = 5 (Fp^5)
    |> (pushU16LE · 1)            -- FriBatching::Tensor
  let digest64 := ByteArray.mk (Array.replicate 64 0x42)
  let fri :=
    pushU16LE ByteArray.empty 3   -- logBlowup = 3
    |> (pushU16LE · 0)            -- capHeight = 0
    |> (pushU16LE · 8)            -- logFinalPolyLen = 8
    |> (pushU16LE · 4)            -- maxLogArity = 4
    |> (pushU16LE · 187)          -- numQueries = 187
    |> (pushU16LE · 0)            -- commitPowBits = 0
    |> (pushU16LE · 28)           -- queryPowBits = 28
    |> (pushU16LE · 1)            -- stage_1_pinning = 1
    |> (pushU16LE · 1)            -- numCircuits = 1
  hdr ++ digest64 ++ fri

theorem sampleValidV7Vk_valid : (validateV7KeyHeader sampleValidV7Vk).isOk = true := by
  decide

theorem retired_v6_layout7_rejected :
    (validateV7KeyHeader (pushU16LE (pushU16LE (pushU16LE ByteArray.empty 7) 3) 1)).isOk = false := by
  decide

theorem retired_mla1_rejected :
    let v7Mla1 :=
      pushU16LE (pushU16LE (pushU16LE ByteArray.empty 8) 5) 1 ++
      ByteArray.mk (Array.replicate 64 0x11) ++
      (pushU16LE ByteArray.empty 3 |> (pushU16LE · 0) |> (pushU16LE · 0) |> (pushU16LE · 1)
        |> (pushU16LE · 187) |> (pushU16LE · 0) |> (pushU16LE · 28) |> (pushU16LE · 1)
        |> (pushU16LE · 1))
    (validateV7KeyHeader v7Mla1).isOk = false := by
  decide

/-- Minimal syntactically valid Pure Protocol `v7-zk` (`layout 9`, `Fp^5`, `lb=3, mla=4, lfp=8,
q=187, qpow=28, pinning=1, fixedOuterShape=1, randomizerWidth=8`, 1 circuit) verifying-key header
fixture parameterized by `minLogDegree` for unit tests. -/
def sampleValidV7ZkVk (minLogDegree : Nat := 12) : ByteArray :=
  let hdr :=
    pushU16LE ByteArray.empty 9   -- layout 9 (Protocol v7-zk)
    |> (pushU16LE · 5)            -- extDegree = 5 (Fp^5)
    |> (pushU16LE · 1)            -- FriBatching::Tensor
  let digest64 := ByteArray.mk (Array.replicate 64 0x42)
  let fri :=
    pushU16LE ByteArray.empty 3   -- logBlowup = 3
    |> (pushU16LE · 0)            -- capHeight = 0
    |> (pushU16LE · 8)            -- logFinalPolyLen = 8
    |> (pushU16LE · 4)            -- maxLogArity = 4
    |> (pushU16LE · 187)          -- numQueries = 187
    |> (pushU16LE · 0)            -- commitPowBits = 0
    |> (pushU16LE · 28)           -- queryPowBits = 28
    |> (pushU16LE · 1)            -- stage_1_pinning = 1
    |> (pushU16LE · 1)            -- fixed_outer_shape = 1
    |> (pushU16LE · 8)            -- randomizer_width = 8
    |> (pushU16LE · minLogDegree) -- min_log_degree
    |> (pushU16LE · 1)            -- numCircuits = 1
  hdr ++ digest64 ++ fri

theorem sampleValidV7ZkVk_valid_twelve :
    (validateV7KeyHeader (sampleValidV7ZkVk 12) (allowZk := true)).isOk = true := by
  decide

theorem v7Zk_minLogDegree_zero_rejected :
    (validateV7KeyHeader (sampleValidV7ZkVk 0) (allowZk := true)).isOk = false := by
  decide

theorem v7Zk_minLogDegree_eleven_rejected :
    (validateV7KeyHeader (sampleValidV7ZkVk 11) (allowZk := true)).isOk = false := by
  decide

end Ix.Cert.V7.KeyValidate
