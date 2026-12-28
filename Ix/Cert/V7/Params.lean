/-
  `CertiFRI v7-128` (`F9 00`) & `v7-128-zk` (`F9 02`) CDHZ25 Parameters &
  Extension-Field Registry (`Ix.Cert.V7.Params`).

  Locks:
  - Goldilocks `p = 2^64 - 2^32 + 1` extensions:
    - Degree 5: `Fp[X] / (X^5 - 3)` (`p^5 ≈ 2^320`)
    - Degree 6: `Fp[X] / (X^6 - 7)` (`p^6 ≈ 2^384`, `7` primitive root of `Fp*`)
  - Hash: RFC 7693 `BLAKE2b-512` (`64` B digests & `64` B keyed ZK salts)
  - `CDHZ25` retuned QROM-Q1 contractive parameter tuples (binary `mla = 1` retired in `0.6.0`):
    - Inner `lb = 3` (16-ary default): `(log_blowup = 3, num_queries = 187, qpow = 28, mla = 4, lfp = 8)` (`≤ 4,096` shards, `+2`-bit union bound)
    - Inner `lb = 3` (8-ary):          `(log_blowup = 3, num_queries = 187, qpow = 28, mla = 3, lfp = 8)` (`≤ 4,096` shards, `+2`-bit union bound)
    - Inner `lb = 4` (16-ary / 8-ary): `(log_blowup = 4, num_queries = 142, qpow = 28, mla ∈ {3, 4}, lfp = 8)` (`≤ 4,096` shards, `+2`-bit union bound)
    - EP-1  `lb = 4` (8-ary):          `(log_blowup = 4, num_queries = 136, qpow = 28, mla = 3, lfp = 8)` (1-shard)
  - Mandatory `num_shards <= 4,096` (`Fp^5` & `Fp^6`), `stage_1_pinning = true`,
    `fixed_outer_shape = true` (for `v7-128-zk`), and `salt_bytes = 64` (for `v7-128-zk`).
-/

module

set_option autoImplicit false

@[expose] public section

namespace Ix.Cert.V7

/-- Goldilocks prime `p = 2^64 - 2^32 + 1`. -/
def goldilocksOrder : Nat := 0xFFFFFFFF00000001

/-- Supported `CertiFRI v7-128` Goldilocks extension degrees (`Fp^5` / `Fp^6`). -/
inductive ExtDegree where
  | fp5  -- Fp[X] / (X^5 - 3)
  | fp6  -- Fp[X] / (X^6 - 7)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ExtDegree

def degree : ExtDegree → Nat
  | .fp5 => 5
  | .fp6 => 6

def byte : ExtDegree → UInt8
  | .fp5 => 5
  | .fp6 => 6

/-- Strict Protocol `v7` wire decoder (`P1-2.3`): `multi-stark` `v7` implements
quintic `Goldilocks^5` (`Fp[X] / (X^5 - 3)`) only, so wire byte `6` (`fp6`) is
rejected fail-closed until `Fp^6` is implemented end-to-end. -/
def ofByte? : UInt8 → Option ExtDegree
  | 5 => some .fp5
  | _ => none

/-- Binomial constant `w` in `Fp[X] / (X^d - w)`. -/
def binomialW : ExtDegree → Nat
  | .fp5 => 3
  | .fp6 => 7

theorem ofByte_fp5 : ofByte? ExtDegree.fp5.byte = some .fp5 := rfl

theorem ofByte_fp6_rejected : ofByte? ExtDegree.fp6.byte = none := rfl

end ExtDegree

/-- Exact `CDHZ25` Protocol `v7-128` / `v7-128-zk` FRI parameter tuple. -/
structure V7Params where
  logBlowup : Nat
  numQueries : Nat
  commitPowBits : Nat
  queryPowBits : Nat
  maxLogArity : Nat
  logFinalPolyLen : Nat
  capHeight : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Inner 16-ary contractive preset `(lb=3, q=187, cpow=0, qpow=28, mla=4, lfp=8, cap=0)` (`≤ 4,096` shards).
Default production Protocol `v7` inner preset (binary `mla=1` retired in `0.6.0`). -/
def innerLb3Params : V7Params :=
  { logBlowup := 3, numQueries := 187, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 4, logFinalPolyLen := 8, capHeight := 0 }

/-- Inner 8-ary contractive preset `(lb=3, q=187, cpow=0, qpow=28, mla=3, lfp=8, cap=0)` (`≤ 4,096` shards). -/
def innerLb3HighArityParams : V7Params :=
  { logBlowup := 3, numQueries := 187, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 3, logFinalPolyLen := 8, capHeight := 0 }

/-- Inner 16-ary contractive preset `(lb=3, q=187, cpow=0, qpow=28, mla=4, lfp=8, cap=0)` (`≤ 4,096` shards). -/
def innerLb3Arity16Params : V7Params :=
  { logBlowup := 3, numQueries := 187, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 4, logFinalPolyLen := 8, capHeight := 0 }

/-- Inner 16-ary contractive `lb=4` preset `(lb=4, q=142, cpow=0, qpow=28, mla=4, lfp=8, cap=0)` (`≤ 4,096` shards). -/
def innerLb4Params : V7Params :=
  { logBlowup := 4, numQueries := 142, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 4, logFinalPolyLen := 8, capHeight := 0 }

/-- Inner 8-ary contractive `lb=4` preset `(lb=4, q=142, cpow=0, qpow=28, mla=3, lfp=8, cap=0)` (`≤ 4,096` shards). -/
def innerLb4HighArityParams : V7Params :=
  { logBlowup := 4, numQueries := 142, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 3, logFinalPolyLen := 8, capHeight := 0 }

/-- Endpoint 1 8-ary preset `(lb=4, q=136, cpow=0, qpow=28, mla=3, lfp=8, cap=0)` (1-shard). -/
def ep1Lb4Params : V7Params :=
  { logBlowup := 4, numQueries := 136, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 3, logFinalPolyLen := 8, capHeight := 0 }

/-- Maximum admitted batch shard count for `CertiFRI v7-128` / `v7-128-zk` on `Fp^5`
(harmonized to `4,096` with the `+2`-bit multi-target union bound: inner `q = 187 / 142`). -/
def maxBatchShardsFp5 : Nat := 4096

/-- Maximum admitted batch shard count for `CertiFRI v7-128` / `v7-128-zk` on `Fp^6`. -/
def maxBatchShardsFp6 : Nat := 4096

/-- Maximum admitted batch shard count for a given extension degree. -/
def maxBatchShards : ExtDegree → Nat
  | .fp5 => maxBatchShardsFp5
  | .fp6 => maxBatchShardsFp6

/-- Keyed `BLAKE2b-512` ZK leaf salt length in bytes (`64 B` = 512 bits). -/
def zkLeafSaltBytes : Nat := 64

/-- Default `fixed_outer_shape` policy for `v7-128-zk` (`F9 02`). -/
def zkFixedOuterShape : Bool := true

/-- True iff `p` is one of the locked `CDHZ25` `CertiFRI v7-128` presets. -/
def isLockedPreset (p : V7Params) : Bool :=
  p == innerLb3Params || p == innerLb3HighArityParams || p == innerLb3Arity16Params ||
  p == innerLb4Params || p == innerLb4HighArityParams || p == ep1Lb4Params

/-- Check whether `p` satisfies the strict contractive `CDHZ25` policy (exact Lean↔Rust parity
with `crates/stark-shrinker/src/v7.rs::check_cdhz25_params`, rejecting retired binary `mla = 1`):
- `capHeight == 0`, `commitPowBits == 0`, `queryPowBits == 28`,
- inner `lb = 3`: `mla ∈ {3, 4}, lfp = 8, q ≥ 187`,
- inner `lb = 4`: `mla ∈ {3, 4}, lfp = 8, q ≥ 142`,
- Endpoint 1 `lb = 4`: `mla = 3, lfp = 8, q == 136`. -/
def meetsCdhz25Floor (p : V7Params) : Bool :=
  p.capHeight == 0 &&
  p.commitPowBits == 0 &&
  p.queryPowBits == 28 &&
  ((p.logBlowup == 3 && (p.maxLogArity == 3 || p.maxLogArity == 4) && p.logFinalPolyLen == 8 && p.numQueries ≥ 187) ||
   (p.logBlowup == 4 && (p.maxLogArity == 3 || p.maxLogArity == 4) && p.logFinalPolyLen == 8 && p.numQueries ≥ 142) ||
   (p.logBlowup == 4 && p.maxLogArity == 3 && p.logFinalPolyLen == 8 && p.numQueries == 136))

/-- Validate a batch shard count against the `CDHZ25` cap (`1..4096` on `Fp^5` & `Fp^6`). -/
def validBatchShards (ext : ExtDegree) (shards : Nat) : Bool :=
  0 < shards && shards ≤ maxBatchShards ext

/-- Kernel-checked: all locked `CDHZ25` presets satisfy `meetsCdhz25Floor`. -/
theorem locked_presets_meet_cdhz25_floor :
    meetsCdhz25Floor innerLb3Params = true ∧
    meetsCdhz25Floor innerLb3HighArityParams = true ∧
    meetsCdhz25Floor innerLb3Arity16Params = true ∧
    meetsCdhz25Floor innerLb4Params = true ∧
    meetsCdhz25Floor innerLb4HighArityParams = true ∧
    meetsCdhz25Floor ep1Lb4Params = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-checked: retired binary `mla = 1, lfp = 0` presets are rejected fail-closed and
contractive `lb = 4, mla ∈ {3, 4}, lfp = 8, q ≥ 142` presets are admitted (Lean↔Rust parity). -/
theorem retired_mla1_rejected_and_lb4_contractive_admitted :
    meetsCdhz25Floor { innerLb3Params with maxLogArity := 1, logFinalPolyLen := 0 } = false ∧
    meetsCdhz25Floor { innerLb4Params with maxLogArity := 1, logFinalPolyLen := 0 } = false ∧
    meetsCdhz25Floor { innerLb3Params with maxLogArity := 1 } = false ∧
    meetsCdhz25Floor { innerLb4Params with maxLogArity := 1 } = false ∧
    meetsCdhz25Floor innerLb4Params = true ∧
    meetsCdhz25Floor innerLb4HighArityParams = true ∧
    meetsCdhz25Floor { innerLb4Params with numQueries := 141 } = false ∧
    meetsCdhz25Floor { innerLb4Params with logFinalPolyLen := 0 } = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-checked: contractive `lb = 3` high-arity presets accept `q ≥ 187` with
`mla ∈ {3, 4}, lfp = 8` and reject sub-floor queries, wrong `lfp`, or out-of-range `mla`. -/
theorem inner_lb3_high_arity_cdhz25_controls :
    meetsCdhz25Floor innerLb3HighArityParams = true ∧
    meetsCdhz25Floor innerLb3Arity16Params = true ∧
    meetsCdhz25Floor { innerLb3HighArityParams with numQueries := 186 } = false ∧
    meetsCdhz25Floor { innerLb3Arity16Params with numQueries := 186 } = false ∧
    meetsCdhz25Floor { innerLb3HighArityParams with logFinalPolyLen := 0 } = false ∧
    meetsCdhz25Floor { innerLb3HighArityParams with maxLogArity := 2 } = false ∧
    meetsCdhz25Floor { innerLb3Arity16Params with maxLogArity := 5 } = false ∧
    meetsCdhz25Floor { innerLb3HighArityParams with commitPowBits := 1 } = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-checked: pre-retune `v7` presets `(3, 174)`, `(4, 130)`, and pre-union-bound
`1,000`-shard inner presets `(3, 185)`, `(3, 186)`, `(4, 140)`, `(4, 141)` are rejected. -/
theorem legacy_v7_queries_rejected :
    meetsCdhz25Floor { innerLb3Params with numQueries := 174 } = false ∧
    meetsCdhz25Floor { innerLb3Params with numQueries := 185 } = false ∧
    meetsCdhz25Floor { innerLb3Params with numQueries := 186 } = false ∧
    meetsCdhz25Floor { ep1Lb4Params with numQueries := 130 } = false ∧
    meetsCdhz25Floor { innerLb4Params with numQueries := 139 } = false ∧
    meetsCdhz25Floor { innerLb4Params with numQueries := 140 } = false ∧
    meetsCdhz25Floor { innerLb4Params with numQueries := 141 } = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-checked: `CDHZ25` shard caps accept `1..4096` and reject `0` and `4097` on `Fp^5` & `Fp^6`. -/
theorem batch_shard_bounds :
    validBatchShards .fp5 0 = false ∧
    validBatchShards .fp5 1 = true ∧
    validBatchShards .fp5 4096 = true ∧
    validBatchShards .fp5 4097 = false ∧
    validBatchShards .fp6 4096 = true ∧
    validBatchShards .fp6 4097 = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-checked `P1-2.3` strict parity controls: rejects `extDegree = 6` on the wire,
nonzero `commitPowBits` on inner presets, and off-preset `numQueries ≠ 136` on EP-1. -/
theorem cdhz25_strict_policy_controls :
    ExtDegree.ofByte? 5 = some .fp5 ∧
    ExtDegree.ofByte? 6 = none ∧
    meetsCdhz25Floor { innerLb3Params with commitPowBits := 1 } = false ∧
    meetsCdhz25Floor { innerLb4Params with commitPowBits := 16 } = false ∧
    meetsCdhz25Floor { ep1Lb4Params with numQueries := 135 } = false ∧
    meetsCdhz25Floor { ep1Lb4Params with numQueries := 137 } = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! Axiom audit fence. -/
/-- info: 'Ix.Cert.V7.locked_presets_meet_cdhz25_floor' does not depend on any axioms -/
#guard_msgs in #print axioms Ix.Cert.V7.locked_presets_meet_cdhz25_floor

end Ix.Cert.V7
