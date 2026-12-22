/-
  `CertiFRI v7-128` (`F9 00`) & `v7-128-zk` (`F9 02`) CDHZ25 Parameters &
  Extension-Field Registry (`Ix.Cert.V7.Params`).

  Locks:
  - Goldilocks `p = 2^64 - 2^32 + 1` extensions:
    - Degree 5: `Fp[X] / (X^5 - 3)` (`p^5 ≈ 2^320`)
    - Degree 6: `Fp[X] / (X^6 - 7)` (`p^6 ≈ 2^384`, `7` primitive root of `Fp*`)
  - Hash: RFC 7693 `BLAKE2b-512` (`64` B digests & `64` B keyed ZK salts)
  - `CDHZ25` retuned QROM-Q1 parameter tuples:
    - Inner `lb = 3`: `(log_blowup = 3, num_queries = 185, qpow = 28, mla = 1, lfp = 0)`
    - Inner `lb = 4`: `(log_blowup = 4, num_queries = 140, qpow = 28, mla = 1, lfp = 0)`
    - EP-1  `lb = 4`: `(log_blowup = 4, num_queries = 136, qpow = 28, mla = 3, lfp = 8)`
  - Mandatory `num_shards <= 1,000` (`Fp^5`) / `<= 4,096` (`Fp^6`), `stage_1_pinning = true`,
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

def ofByte? : UInt8 → Option ExtDegree
  | 5 => some .fp5
  | 6 => some .fp6
  | _ => none

/-- Binomial constant `w` in `Fp[X] / (X^d - w)`. -/
def binomialW : ExtDegree → Nat
  | .fp5 => 3
  | .fp6 => 7

theorem ofByte_byte (e : ExtDegree) : ofByte? e.byte = some e := by
  cases e <;> rfl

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

/-- Inner binary-folding preset `(lb=3, q=185, cpow=0, qpow=28, mla=1, lfp=0, cap=0)`. -/
def innerLb3Params : V7Params :=
  { logBlowup := 3, numQueries := 185, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 1, logFinalPolyLen := 0, capHeight := 0 }

/-- Inner binary-folding preset `(lb=4, q=140, cpow=0, qpow=28, mla=1, lfp=0, cap=0)`. -/
def innerLb4Params : V7Params :=
  { logBlowup := 4, numQueries := 140, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 1, logFinalPolyLen := 0, capHeight := 0 }

/-- Endpoint 1 8-ary preset `(lb=4, q=136, cpow=0, qpow=28, mla=3, lfp=8, cap=0)`. -/
def ep1Lb4Params : V7Params :=
  { logBlowup := 4, numQueries := 136, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 3, logFinalPolyLen := 8, capHeight := 0 }

/-- Maximum admitted batch shard count for `CertiFRI v7-128` / `v7-128-zk` on `Fp^5`. -/
def maxBatchShardsFp5 : Nat := 1000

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
  p == innerLb3Params || p == innerLb4Params || p == ep1Lb4Params

/-- Check whether `p` satisfies the `CDHZ25` query floor for its `logBlowup`. -/
def meetsCdhz25Floor (p : V7Params) : Bool :=
  p.capHeight == 0 &&
  p.commitPowBits == 0 &&
  p.queryPowBits == 28 &&
  ((p.logBlowup == 3 && p.maxLogArity == 1 && p.logFinalPolyLen == 0 && p.numQueries ≥ 185) ||
   (p.logBlowup == 4 && p.maxLogArity == 1 && p.logFinalPolyLen == 0 && p.numQueries ≥ 140) ||
   (p.logBlowup == 4 && p.maxLogArity == 3 && p.logFinalPolyLen == 8 && p.numQueries ≥ 136))

/-- Validate a batch shard count against the `CDHZ25` cap (`1..1000` on `Fp^5`, `1..4096` on `Fp^6`). -/
def validBatchShards (ext : ExtDegree) (shards : Nat) : Bool :=
  0 < shards && shards ≤ maxBatchShards ext

/-- Kernel-checked: all three locked `CDHZ25` presets satisfy `meetsCdhz25Floor`. -/
theorem locked_presets_meet_cdhz25_floor :
    meetsCdhz25Floor innerLb3Params = true ∧
    meetsCdhz25Floor innerLb4Params = true ∧
    meetsCdhz25Floor ep1Lb4Params = true := by
  exact ⟨rfl, rfl, rfl⟩

/-- Kernel-checked: pre-retune `v7` presets `(3, 174)` and `(4, 130)` are rejected. -/
theorem legacy_v7_queries_rejected :
    meetsCdhz25Floor { innerLb3Params with numQueries := 174 } = false ∧
    meetsCdhz25Floor { ep1Lb4Params with numQueries := 130 } = false ∧
    meetsCdhz25Floor { innerLb4Params with numQueries := 139 } = false := by
  exact ⟨rfl, rfl, rfl⟩

/-- Kernel-checked: `CDHZ25` shard caps reject `0`, `1001` (`Fp^5`), and `4097` (`Fp^6`). -/
theorem batch_shard_bounds :
    validBatchShards .fp5 0 = false ∧
    validBatchShards .fp5 1 = true ∧
    validBatchShards .fp5 1000 = true ∧
    validBatchShards .fp5 1001 = false ∧
    validBatchShards .fp6 4096 = true ∧
    validBatchShards .fp6 4097 = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! Axiom audit fence. -/
/-- info: 'Ix.Cert.V7.locked_presets_meet_cdhz25_floor' does not depend on any axioms -/
#guard_msgs in #print axioms Ix.Cert.V7.locked_presets_meet_cdhz25_floor

end Ix.Cert.V7
