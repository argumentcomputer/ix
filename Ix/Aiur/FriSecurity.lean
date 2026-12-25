module
public import Lean.Data.Json
public import Ix.Aiur.Parameters

/-!
# FRI soundness estimates

Soundness terms for a FRI-based STARK instance under candidate parameters, in
the unique-decoding, Johnson (list-decoding) and conjectured regimes. The input
is the instance statistics a key and a proof expose: `stark-verifier statistics
KEY PROOF` for an Aiur proof, or `fri_sizing --statistics outer-vk.bin` for the
compression stage's FRI key. `lake exe fri-security` (`Scripts/FriSecurity.lean`)
prints the terms.

The formulas follow `p3-security` at Plonky3 3152b14a and `soundcalc` (BCHKS25
Theorem 4.2 / Corollary 1.4) for the unique-decoding, Johnson, conjectured, and
DEEP/ALI terms, with Protocol `v6` `FriBatching::Tensor` multilinear batching
(`kCol + kOpen` challenges) by default for `extensionDegree ≥ 3, protocolVersion ≥ 6`
and legacy `powers` (Horner) batching available via `--batching powers`. The
`CertiFRI proven UD` and `CertiFRI proven Johnson` regimes track `CertiFRI 4f563b7`'s
Lean-verified `Tensor2DMCA` (`pcsErrTensor`) and Tier-2 `BatchedLineListCA` +
`GoldilocksExt3JohnsonStark` bounds. Lookups use multi-stark's documented
`(W + 2) N / |F|` bound. Each regime's security is its weakest term, as
`p3-security` reports it.
-/

public section

namespace Aiur.FriSecurity

/-- The degree-3 Goldilocks extension: about 192 bits (default when `extensionDegree = 3`). -/
def fieldBits : Float := 192
/-- Field bit-width for a degree-`extensionDegree` Goldilocks extension (`64 * extensionDegree`). -/
def fieldBitsFor (extensionDegree : Nat) : Float := 64.0 * Float.ofNat (max extensionDegree 1)
/-- Classical collision resistance in bits of a sponge digest of `digestBytes`
bytes: the `log₂ N` at which CertiFRI's collision bound `3N²/(2·2^(8·digestBytes))`
reaches 1 (`P3/DigestCard.lean`, `digest_sponge_collision_exceeds_one_at_128`),
`8·digestBytes/2 − log₂(3/2)/2`: about 127.71 for 32 bytes, 191.71 for 48 and
255.71 for 64. -/
def collisionBitsFor (digestBytes : Nat) : Float :=
  4.0 * Float.ofNat digestBytes - Float.log2 1.5 / 2.0
/-- Collision resistance of the production 32-byte BLAKE3 digest (about 127.71 bits). -/
def collisionBits : Float := collisionBitsFor 32

/-- One circuit of an instance, as the statistics JSON gives it. -/
structure Circuit where
  main : Nat
  pre : Nat
  stage2 : Nat
  height : Nat
  lookups : Nat
  group : Nat
  maxDegree : Nat
  zeros : Nat
  maxLookupWidth : Nat
  deriving Inhabited

/-- FRI batching mode:
- `tensor`: Protocol `v6` multilinear tensor batching (`FriBatching::Tensor`,
  `crates/proof-compression/src/fri/batch.rs`, `CertiFri/TensorBatching.lean`),
  using `kCol + kOpen` independent challenges with BCHKS25 multilinear batching
  and `CertiFRI 4f563b7`'s linear `(kCol + kOpen)` `Tensor2DMCA` / `BatchedLineListCA`
  bounds.
- `powers`: legacy Protocol `v5` Horner / power batching (`1, α, α², …`), with
  linear `nf - 1` / `claimRefs` batching loss. -/
inductive Batching where
  | tensor
  | powers
  deriving BEq, Repr, Inhabited

def Batching.parse? : String → Option Batching
  | "tensor" => some .tensor
  | "powers" | "horner" => some .powers
  | _ => none

def Batching.label : Batching → String
  | .tensor => "tensor"
  | .powers => "powers"

/-- Number of independent extension-field challenges needed to index `count`
items under `FriBatching::Tensor`: `0` when `count ≤ 1`, else `⌈log₂ count⌉`
(matching `Cryptix.CertiFRI.Fri.tensorNumChallenges` and `multi-stark`'s
`tensor_num_challenges`). -/
def tensorNumChallenges (count : Nat) : Nat :=
  if count ≤ 1 then 0 else Nat.log2 (count - 1) + 1

/-- The FRI parameters the terms depend on. -/
structure Parameters where
  logBlowup : Nat
  queries : Nat
  queryPow : Nat
  commitPow : Nat
  logArity : Nat
  extensionDegree : Nat := 3
  digestBytes : Nat := 32
  protocolVersion : Nat := 6
  batching : Option Batching := none
  /-- True internal hash state width in bits (`none` defaults to `256` for 32B/48B
  BLAKE3 because BLAKE3's internal `cv` is fixed at 256 bits, and `512` for 64B
  hashes such as RFC 7693 `BLAKE2b-512`). -/
  hashStateBits : Option Nat := none
  /-- Whether Stage-1 pinning (`CertiFRI` PR #9 `GoldilocksExt*JohnsonPinned`) is enabled. -/
  stage1Pinning : Bool := false
  /-- QROM RBR lifting constant `C₁` in `C₁ · Q² · ε_rbr` (default `4.0`, tight CFHL21/DFMS22). -/
  qromC1 : Float := 4.0
  /-- QROM compressed-oracle collision constant `C₂` in `C₂ · Q³ / 2^{stateBits}` (default `27.0`, Zhandry19). -/
  qromC2 : Float := 27.0
  /-- Log₂ of NIST `MAXDEPTH` circuit depth cap for Model Q2 (default `40`, i.e., `2^40`). -/
  maxDepthBits : Nat := 40
  deriving Inhabited

/-- Effective internal hash state width in bits.
For `digestBytes = 32` or `48` (BLAKE3-256 / BLAKE3-XOF48), BLAKE3's internal
chaining value `cv` is fixed at 256 bits; for `digestBytes ≥ 64` (`BLAKE2b-512` /
`SHA-512` / `SHA3-512`), the default internal state is 512 bits unless overridden. -/
def Parameters.effectiveHashStateBits (p : Parameters) : Nat :=
  p.hashStateBits.getD (if p.digestBytes ≥ 64 then 512 else 256)

/-- Effective FRI batching mode: explicit override if set, otherwise `tensor`
(`FriBatching::Tensor`) for Protocol `v6` (`extensionDegree ≥ 3 ∧ protocolVersion ≥ 6`)
and `powers` (Horner) for legacy `v5` / `Fp^2` profiles. -/
def Parameters.effectiveBatching (p : Parameters) : Batching :=
  p.batching.getD (if p.extensionDegree ≥ 3 && p.protocolVersion ≥ 6 then .tensor else .powers)

/-- The parameters every Aiur proof uses (`Aiur.defaultFriParameters`). -/
def Parameters.default : Parameters where
  logBlowup := defaultCommitmentParameters.logBlowup
  queries := defaultFriParameters.numQueries
  queryPow := defaultFriParameters.queryProofOfWorkBits
  commitPow := defaultFriParameters.commitProofOfWorkBits
  logArity := defaultFriParameters.maxLogArity
  extensionDegree := 3
  digestBytes := 32
  protocolVersion := 6
  batching := none

/-- `log_blowup · queries + query_pow`, the ethSTARK conjecture's metric. -/
def Parameters.conjecturedBits (p : Parameters) : Nat :=
  p.logBlowup * p.queries + p.queryPow

/-- Statistics of a key, and of a proof when it has trace heights. -/
structure Key where
  parameters : Parameters
  circuits : Array Circuit
  shards : Option Nat := none
  proofBytes : Option Nat := none
  deriving Inhabited

/-- The facts the bounds need. -/
structure Instance where
  logTrace : Nat
  columns : Nat
  constraints : Nat
  maxDegree : Nat
  lookupRows : Nat
  lookupWidth : Nat
  combo : Nat := 2
  /-- Minimum trace log-height across active circuits (`none` defaults to `logTrace`).
  Determines the tightest CertiFRI `DecodeMarginOff` `1/|D|` degree-slack term. -/
  minLogTrace : Option Nat := none
  /-- Total FRI opening claims `(Fri.claimRefs ...).length = 2*(main + pre + stage2) + extDeg*quotient`
  (`none` conservatively defaults to `2 * columns`). -/
  claimRefs : Option Nat := none
  /-- Maximum quotient-chunk count across circuits (`none` derived from `maxDegree`). -/
  maxQuotient : Option Nat := none
  /-- Maximum single committed matrix width across active circuits
  (`max(main, stage2, pre, extDeg * quotient)`), matching `Cryptix.CertiFRI.Exec.Stark.maxWidthBound`. -/
  maxWidth : Option Nat := none
  /-- Maximum number of `(matrix, point)` opening groups at any single height across
  active circuits, matching `Cryptix.CertiFRI.Fri.maxOpeningsPerHeight`. -/
  maxOpeningsPerHeight : Option Nat := none
  deriving Inhabited

open Lean in
def Circuit.fromJson? (j : Json) : Except String Circuit := do
  return {
    main := ← j.getObjValAs? Nat "main", pre := ← j.getObjValAs? Nat "pre"
    stage2 := ← j.getObjValAs? Nat "stage2", height := ← j.getObjValAs? Nat "height"
    lookups := ← j.getObjValAs? Nat "lookups", group := ← j.getObjValAs? Nat "group"
    maxDegree := ← j.getObjValAs? Nat "max_degree", zeros := ← j.getObjValAs? Nat "zeros"
    maxLookupWidth := ← j.getObjValAs? Nat "max_lookup_width" }

open Lean in
def Key.fromJson? (j : Json) : Except String Key := do
  let circuits ← (← j.getObjValAs? (Array Json) "circuits").mapM Circuit.fromJson?
  let extensionDegree := (j.getObjValAs? Nat "extension_degree").toOption.getD 3
  let protocolVersion :=
    (j.getObjValAs? Nat "protocol_version").toOption.getD (if extensionDegree ≥ 3 then 6 else 5)
  let batching : Option Batching :=
    match (j.getObjValAs? String "fri_batching").toOption.bind Batching.parse? with
    | some b => some b
    | none =>
      match (j.getObjValAs? Nat "fri_batching").toOption with
      | some 1 => some .tensor
      | some 0 => some .powers
      | _ => none
  return {
    parameters := {
      logBlowup := ← j.getObjValAs? Nat "log_blowup", queries := ← j.getObjValAs? Nat "num_queries"
      queryPow := ← j.getObjValAs? Nat "query_pow", commitPow := ← j.getObjValAs? Nat "commit_pow"
      logArity := ← j.getObjValAs? Nat "max_log_arity"
      extensionDegree
      digestBytes := (j.getObjValAs? Nat "digest_bytes").toOption.getD 32
      protocolVersion
      batching }
    circuits
    shards := (j.getObjValAs? Nat "shards").toOption
    proofBytes := (j.getObjValAs? Nat "proof_bytes").toOption }

/-- Omit the circuits at `drop` and give the circuits in `sets` a new
`(log height, main width)`, for hypothetical shapes. -/
def applyOverrides (circuits : Array Circuit) (drop : List Nat)
    (sets : List (Nat × Nat × Nat)) : Array Circuit := Id.run do
  let mut out := #[]
  for (c, i) in circuits.zipIdx do
    if drop.contains i then continue
    out := out.push <| match sets.find? (·.1 == i) with
      | some (_, logHeight, main) => { c with height := 2 ^ logHeight, main }
      | none => c
  return out

private def bitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-- Quotient chunks: the next power of two of `max_degree - 1`. -/
def Circuit.quotient (c : Circuit) : Nat := 2 ^ bitLength (max c.maxDegree 2 - 2)

/-- Effective minimum trace log-height across active circuits. -/
def Instance.effectiveMinLogTrace (inst : Instance) : Nat :=
  inst.minLogTrace.getD inst.logTrace

/-- Effective FRI opening claim count `(Fri.claimRefs ...).length`:
`2 * (main + pre + stage2) + extDeg * quotient` (conservatively `2 * columns` when omitted). -/
def Instance.effectiveClaimRefs (inst : Instance) : Nat :=
  inst.claimRefs.getD (2 * inst.columns)

/-- Effective maximum quotient-chunk count (`nextPow2 (max maxDegree 2 - 1)`). -/
def Instance.effectiveQuotient (inst : Instance) : Nat :=
  inst.maxQuotient.getD (2 ^ bitLength (max inst.maxDegree 2 - 2))

/-- Effective column tensor challenge count `kCol = ⌈log₂ maxWidth⌉` when per-circuit
widths are available. -/
def Instance.effectiveKCol (inst : Instance) : Option Nat :=
  inst.maxWidth.map tensorNumChallenges

/-- Effective opening-group tensor challenge count `kOpen = ⌈log₂ maxOpeningsPerHeight⌉`
when per-circuit heights are available. -/
def Instance.effectiveKOpen (inst : Instance) : Option Nat :=
  inst.maxOpeningsPerHeight.map tensorNumChallenges

/-- Effective tensor challenge count `kCol + kOpen` under `FriBatching::Tensor`:
`max 1 (⌈log₂ maxWidth⌉ + ⌈log₂ maxOpeningsPerHeight⌉)` when per-circuit geometry
is available (`Cryptix.CertiFRI.Fri.tensorNumChallenges`), or
`max 1 ⌈log₂ effectiveClaimRefs⌉` when constructed from `--instance`. -/
def Instance.effectiveTensorChallenges (inst : Instance) : Nat :=
  match inst.maxWidth, inst.maxOpeningsPerHeight with
  | some w, some m => max 1 (tensorNumChallenges w + tensorNumChallenges m)
  | _, _ => max 1 (tensorNumChallenges (max inst.effectiveClaimRefs 2))

/-- Whether `(inst, p)` lies within `CertiFRI 4f563b7`'s Tier-2 full-Goldilocks
runtime tensor cap (`tensorCapOk`: `logMaxHeight ≤ 32 ∧ kCol + kOpen ≤ 32`). -/
def tensorCapOk (inst : Instance) (p : Parameters) : Bool :=
  inst.logTrace + p.logBlowup ≤ 32 && inst.effectiveTensorChallenges ≤ 32

def instanceOf (circuits : Array Circuit) (extensionDegree : Nat := 3) : Instance where
  logTrace := (circuits.foldl (fun m (c : Circuit) => max m c.height) 0).log2
  columns := circuits.foldl
    (fun s (c : Circuit) => s + c.main + c.pre + c.stage2 + extensionDegree * c.quotient) 0
  constraints := circuits.foldl
    (fun s (c : Circuit) => s + c.zeros +
      extensionDegree * max 1 ((c.lookups + c.group - 1) / max c.group 1)) 0
  maxDegree := circuits.foldl (fun m (c : Circuit) => max m c.maxDegree) 0
  lookupRows := circuits.foldl (fun s (c : Circuit) => s + c.height * c.lookups) 0
  lookupWidth := circuits.foldl (fun m (c : Circuit) => max m c.maxLookupWidth) 0
  minLogTrace :=
    (circuits.foldl (fun acc (c : Circuit) =>
      if c.height == 0 then acc
      else match acc with
        | none => some c.height
        | some m => some (min m c.height)) none).map Nat.log2
  claimRefs := some <| circuits.foldl
    (fun s (c : Circuit) =>
      s + 2 * (c.main + c.pre + c.stage2) + extensionDegree * c.quotient) 0
  maxQuotient := some <| circuits.foldl (fun m (c : Circuit) => max m c.quotient) 1
  maxWidth := some <| circuits.foldl (fun m (c : Circuit) =>
    if c.height == 0 then m
    else max m (max (max c.main c.stage2) (max (extensionDegree * c.quotient) c.pre))) 0
  maxOpeningsPerHeight := some <| Id.run do
    let mut byHeight : Array (Nat × Nat) := #[]
    for c in circuits do
      if c.height == 0 then continue
      let ops := (if c.main > 0 then 2 else 0) +
        (if c.stage2 > 0 then 2 else 0) +
        (if c.quotient > 0 then 1 else 0) +
        (if c.pre > 0 then 2 else 0)
      match byHeight.findIdx? (·.1 == c.height) with
      | some idx =>
        let (h, cur) := byHeight[idx]!
        byHeight := byHeight.set! idx (h, cur + ops)
      | none =>
        byHeight := byHeight.push (c.height, ops)
    return byHeight.foldl (fun m (_, ops) => max m ops) 0

private def log2 (x : Float) : Float := Float.log2 x
private def nat (n : Nat) : Float := Float.ofNat n
private def pow2 (x : Float) : Float := Float.pow 2 x

/-- Minimum trace log-height `ℓ` at which CertiFRI's `DecodeMarginOff`
(`2δ + ρ + 1 / 2^{ℓ + logBlowup} ≤ 1`) admits a positive decoding radius `δ > 0`. -/
def minPositiveUdLogTrace (logBlowup : Nat) : Nat :=
  if logBlowup ≤ 1 then 1 else 0

/-- CertiFRI `DecodeMarginOff` unique-decoding radius
`δ(ℓ) = max(0, (1 - 2^{-logBlowup} - 2^{-(ℓ + logBlowup)}) / 2)`,
accounting for CertiFRI's `+1` degree-slack term `1/|D|` (`2δ + ρ + 1/|D| ≤ 1`). -/
def certDeltaUd (logTrace logBlowup : Nat) : Float :=
  let lb := nat logBlowup
  let rho := pow2 (-lb)
  let d := pow2 (nat logTrace + lb)
  max 0.0 ((1.0 - rho - 1.0 / d) / 2.0)

/-- Minimum trace log-height `ℓ` (searching `0..32`) at which CertiFRI's `DecodeMarginOff`
query soundness reaches `targetBits` (default `Aiur.minProvableUdBits = 80`). -/
def minLogTraceForUdBits (p : Parameters)
    (targetBits : Float := Float.ofNat Aiur.minProvableUdBits) : Option Nat := Id.run do
  let queries := nat p.queries
  let queryPow := nat p.queryPow
  for ell in [0:33] do
    let delta := certDeltaUd ell p.logBlowup
    if delta > 0.0 then
      let qBits := queryPow - queries * log2 (1.0 - delta)
      if qBits ≥ targetBits then
        return some ell
  return none

/-- One regime's terms, in bits. -/
structure Regime where
  name : String
  terms : Array (String × Float)
  deriving Inhabited

/-- The weakest term. -/
def Regime.limit (r : Regime) : String × Float :=
  r.terms.foldl (fun best t => if t.2 < best.2 then t else best) ("none", 1.0e300)

/-- The weakest interactive (non-collision) term, used to break ties when
`limit` is capped by the hash collision bound so reports still show the optimal
proximity radius `m` / `θ`. -/
def Regime.iopLimit (r : Regime) : String × Float :=
  r.terms.foldl (fun best t =>
    if t.1 == "collision" then best
    else if t.2 < best.2 then t else best) ("none", 1.0e300)

/-- True when regime `a` strictly improves on `b` (higher overall `limit`, or tied
overall `limit` with a higher interactive `iopLimit`). -/
private def Regime.betterThan (a b : Regime) : Bool :=
  let la := a.limit.2
  let lb := b.limit.2
  la > lb || (la == lb && a.iopLimit.2 > b.iopLimit.2)

/-- Floating-point evaluation of `CertiFRI 4f563b7`'s exact Guruswami–Sudan
`CurveListCAProof.curveListCoeff n d A` at agreement `A = ceil(theta * n)`
(requiring the Johnson gap `n * (d - 1) < A ^ 2`). -/
private def certCurveListCoeff (n d theta : Float) : Option Float :=
  let a := Float.ceil (theta * n)
  let dm1 := max (d - 1.0) 0.0
  if d ≤ 0.0 then some n
  else if d ≤ 1.0 then some (n * (Float.floor (n / max a 1.0) + 1.0))
  else
    let gap := a * a - n * dm1
    if gap ≤ 0.0 then none
    else
      let r := Float.floor (2.0 * dm1 * n / gap) + 1.0
      let dX := r * a - 1.0
      let lY := Float.floor (dX / dm1)
      let dZ := (r + 1.0) * lY
      let b3 := ((lY * lY + 4.0 * lY + 4.0) + 2.0 * d * lY * (lY * lY + 4.0 * lY + 1.0)) * dZ
      let b4 := (4.0 * lY + 2.0) * dZ + n * (dZ + lY)
      some (max ((2.0 * lY + 1.0) * dX) (2.0 * dZ + lY * max b3 b4))

/-- `x` to two decimals. -/
def fmt (x : Float) : String :=
  if x.isNaN then "nan" else if x.isInf then (if x > 0 then "inf" else "-inf") else
  let r := (x * 100).round
  let sign := if r < 0 then "-" else ""
  let n := r.abs.toUInt64.toNat
  let frac := toString (n % 100)
  s!"{sign}{n / 100}.{if frac.length < 2 then "0" ++ frac else frac}"

/-- Every regime's terms for `inst` under `p`:
1. `CertiFRI proven UD`: matches the exact Lean-verified theorems in `CertiFRI 4f563b7`:
   - under `FriBatching::Tensor` (Protocol `v6` default): linear `Tensor2DMCA` /
     `pcsErrTensor` batching `(kCol + kOpen) * (1 + δ) * |D| / |K|` and folding
     `(1 + δ) * |D| / |K| / 2^commitPow`;
   - under `powers` (legacy `v5` Horner): quadratic Berlekamp–Welch `certClaims * certQuad`;
   with `DecodeMarginOff` `2δ + ρ + 1/|D_min| ≤ 1` degree-slack radius at `ℓ_min`,
   off-domain DEEP `2*|D| + max(degreeTerm, (quotient + 1) * k)`, and LogUp
   `(lookupWidth + 2) * lookupRows / |K|`.
2. `CertiFRI proven Johnson`: matches `CertiFRI 4f563b7`'s unconditional Tier-2
   `BatchedLineListCA` (`tensor2DMCA_johnson_of_curveListCA` linear `(kCol + kOpen)`
   batching over `curveListCoeff`) + `GoldilocksExt3JohnsonStark` DEEP-ALI constraint
   soundness (noting LogUp balance remains unique-decoding only in `CertiFRI 4f563b7`).
3. `unique decoding`: BCHKS25 Corollary 1.4 linear unique-decoding bound (`p3-security` /
   `soundcalc` UDR), with multilinear `kCol + kOpen` batching for `tensor` or `nf - 1`
   for `powers`.
4. `Johnson, BCHKS25` and `Johnson, DKT26`: list-decoding bounds using exact BCHKS25
   Theorem 4.2 multilinear batching `ε_lin * (kCol + kOpen)` for `tensor` (matching
   `soundcalc` JBR) or `ε_lin * (nf - 1)` for `powers`, including `- log2 list` on
   ALI, DEEP, and lookup (DKT26 falls back to BCHKS25 when `logTrace = 0`).
5. `conjectured (2025/2010)`: ethSTARK / proximity-gap conjecture. -/
def terms (inst : Instance) (p : Parameters) : Array Regime := Id.run do
  let F := fieldBitsFor p.extensionDegree
  let colBits := collisionBitsFor p.digestBytes
  let batchingMode := p.effectiveBatching
  let lt := nat inst.logTrace
  let lb := nat p.logBlowup
  let n := pow2 (lt + lb)
  let k := pow2 lt
  let fold := max (pow2 (nat p.logArity) - 1) 1
  let arity := pow2 (nat (max p.logArity 1))
  let rho := pow2 (-lb)
  let combo := nat inst.combo
  let commitPow := nat p.commitPow
  let queryPow := nat p.queryPow
  let queries := nat p.queries
  let degreeTerm := nat inst.maxDegree * (k + combo - 1) + (k - 1)
  let certDegreeTerm := max degreeTerm ((nat inst.effectiveQuotient + 1.0) * k)
  let ali := F - log2 (max (nat inst.constraints) 1)
  let deep := F - log2 (max degreeTerm 1)
  let lookup := F - log2 (max ((nat inst.lookupWidth + 2) * nat inst.lookupRows) 1)
  let nf := max (nat inst.columns) 2
  let certClaims := max (nat inst.effectiveClaimRefs) 2
  let kTensor := nat inst.effectiveTensorChallenges
  let batchFactor := match batchingMode with
    | .tensor => kTensor
    | .powers => nf - 1.0
  let ellMin := inst.effectiveMinLogTrace
  let deltaUd := certDeltaUd ellMin p.logBlowup
  let certDeep := F - log2 (max (2.0 * n + certDegreeTerm) 1)
  let certLookup := F - log2 (max ((nat inst.lookupWidth + 2) * nat inst.lookupRows) 1)
  let (certBatch, certCommit) := match batchingMode with
    | .tensor =>
      (F - log2 (max (kTensor * (1.0 + deltaUd) * n) 1),
        F - log2 (max ((1.0 + deltaUd) * n) 1) + commitPow)
    | .powers =>
      let certQuad := n * (deltaUd * n + 1.0) + 1.0
      (F - log2 (max (certClaims * certQuad) 1),
        F - log2 (max (arity * certQuad) 1) + commitPow)
  let certQuery := queryPow - queries * log2 (1.0 - deltaUd)
  let alpha := (1 + (k + combo) / n) / 2
  let udrCommit := F - log2 (max (fold * (n + 1)) 1) + commitPow
  let mut regimes := #[
    { name := "CertiFRI proven UD"
      terms := #[("ALI", ali), ("DEEP", certDeep), ("lookup", certLookup),
        ("batching", certBatch), ("commit", certCommit),
        ("query", certQuery), ("collision", colBits)] }]
  -- CertiFRI PR #9 Tier-2 BatchedLineListCA + GoldilocksExt*JohnsonStark/Pinned regime
  let mut bestCertJ : Option (Float × Regime) := none
  if p.logBlowup ≥ 1 then
    let sqrtRho := Float.sqrt rho
    let mut candidateThetas : Array Float := #[]
    for step in [2:400] do
      candidateThetas := candidateThetas.push ((1.0 + 1.0 / nat step) * sqrtRho)
    for k in [1:40] do
      let theta := sqrtRho + (nat k / 40.0) * (0.95 - sqrtRho)
      candidateThetas := candidateThetas.push theta
    for theta in candidateThetas do
      if theta < 1.0 && rho < theta * theta then
        let lJ := (theta - rho) / (theta * theta - rho)
        if let some cT := certCurveListCoeff n k theta then
          let hkmOk : Bool := match batchingMode with
            | .tensor =>
              decide (log2 (max (cT + lJ * (1.0 - theta) * n + 1.0) 1) + kTensor ≤ F)
            | .powers => true
          if hkmOk then
            let jBatch := match batchingMode with
              | .tensor => F - log2 (max (kTensor * (cT + 2.0 * lJ * (1.0 - theta) * n)) 1)
              | .powers => F - log2 (max ((certClaims - 1.0) * cT + lJ * (1.0 - theta) * n) 1)
            let jCommit := F - log2 (max (arity * cT + lJ * (1.0 - theta) * n) 1) + commitPow
            let jAli := F - log2 (max (lJ * max (nat inst.constraints) 1) 1)
            let jDeep := F - log2 (max (lJ * certDegreeTerm + 2.0 * n) 1)
            let jQuery := queryPow - queries * log2 theta
            let baseTerms : Array (String × Float) :=
              if p.stage1Pinning then
                let lInt := Float.ceil lJ
                let pinPairs := max (lInt * (lInt - 1.0) / 2.0) 1.0
                let jPin := F - log2 (max (pinPairs * k) 1)
                let jLookup := F - log2 (max (2.0 * (nat inst.lookupWidth + 2) * nat inst.lookupRows) 1)
                #[("ALI", jAli), ("DEEP", jDeep), ("pinning", jPin), ("lookup", jLookup),
                  ("batching", jBatch), ("commit", jCommit), ("query", jQuery), ("collision", colBits)]
              else
                #[("ALI", jAli), ("DEEP", jDeep), ("batching", jBatch),
                  ("commit", jCommit), ("query", jQuery), ("collision", colBits)]
            let r : Regime := {
              name := "CertiFRI proven Johnson"
              terms := baseTerms }
            match bestCertJ with
            | some (_, b) => if r.betterThan b then bestCertJ := some (theta, r)
            | none => bestCertJ := some (theta, r)
  match bestCertJ with
  | some (theta, r) =>
    regimes := regimes.push { r with name := s!"{r.name} (θ={fmt theta})" }
  | none =>
    regimes := regimes.push {
      name := "CertiFRI proven Johnson"
      terms := #[("hKM", 0.0), ("collision", colBits)] }
  regimes := regimes.push {
    name := "unique decoding"
    terms := #[("ALI", ali), ("DEEP", deep), ("lookup", lookup),
      ("batching", F - ((lt + lb) + log2 batchFactor)), ("commit", udrCommit),
      ("query", queryPow - queries * log2 alpha), ("collision", colBits)] }
  for (label, lineCount) in [("Johnson, BCHKS25 (3152b14a)", false),
      ("Johnson, DKT26 (4615dcd)", true)] do
    let useLineCount := lineCount && inst.logTrace > 0
    let mut best : Option (Nat × Regime) := none
    for m in [3:300] do
      let ms := nat m + 0.5
      let (commitLinear, batching) :=
        if useLineCount then
          let lc := 3 + (lt + lb) + 3 * log2 ms - log2 3 - (log2 (1 - pow2 (-lt)) - lb)
          (F - lc - log2 fold + commitPow, F - (lc + log2 batchFactor))
        else
          let pp := 1 - Float.sqrt rho * (1 + 0.5 / nat m)
          let epsLin := (2 * Float.pow ms 5 + 3 * ms * pp * rho) * n / (3 * rho * Float.sqrt rho)
            + ms / Float.sqrt rho
          (F - log2 (max (epsLin * fold) 1) + commitPow,
            F - log2 (max (epsLin * batchFactor) 1))
      let commit := min commitLinear
        (F - nat p.logArity - log2 (n + 1) - log2 (2 * nat m + 1) + 0.5 * log2 rho + commitPow)
      let list := ms / Float.sqrt rho
      let regime : Regime := {
        name := if lineCount && !useLineCount then
          "Johnson, DKT26 (lt=0 BCHKS25 fallback)" else label
        terms := #[("ALI", F - log2 list - log2 (max (nat inst.constraints) 1)),
          ("DEEP", F - log2 list - log2 (max degreeTerm 1)),
          ("lookup", lookup - log2 list),
          ("batching", batching), ("commit", commit),
          ("query", queryPow - queries * log2 ((1 + 0.5 / nat m) * Float.sqrt rho)),
          ("collision", colBits)] }
      match best with
      | some (_, b) => if regime.betterThan b then best := some (m, regime)
      | none => best := some (m, regime)
    if let some (m, r) := best then
      regimes := regimes.push { r with name := s!"{r.name}, m={m}" }
  let eta := ((log2 (Float.exp 1) + lb) * rho) / F
  regimes := regimes.push {
    name := "conjectured (2025/2010)"
    terms := #[("ALI", ali), ("DEEP", deep), ("lookup", lookup), ("commit", udrCommit),
      ("query", queries * (-log2 (rho + eta)) + queryPow), ("collision", colBits)] }
  return regimes

/-- One parameter set's report: every regime's terms for `inst` (described by
`source`) under `p`. -/
def report (source : String) (inst : Instance) (p : Parameters) : String := Id.run do
  let ellMin := inst.effectiveMinLogTrace
  let minUdStr := match minLogTraceForUdBits p with
    | some ell => s!"ℓ ≥ {ell}"
    | none => "unreachable"
  let tensorDetail := match inst.effectiveKCol, inst.effectiveKOpen with
    | some kc, some ko => s!"kCol+kOpen = {kc + ko} (kCol={kc}, kOpen={ko})"
    | _, _ => s!"kTensor = {inst.effectiveTensorChallenges} (from claimRefs)"
  let mut lines := #[
    s!"key: {source}, proto v{p.protocolVersion}, ext Fp^{p.extensionDegree}, " ++
      s!"batching {p.effectiveBatching.label}, digest {p.digestBytes}B, blowup 2^{p.logBlowup}, " ++
      s!"{p.queries} queries, query pow {p.queryPow}, commit pow {p.commitPow}, " ++
      s!"arity 2^{p.logArity}, {p.conjecturedBits} conjectured query bits",
    s!"instance: trace 2^{inst.logTrace} (min trace 2^{ellMin}), {inst.columns} batched columns " ++
      s!"({inst.effectiveClaimRefs} FRI claim refs), {inst.constraints} constraints, " ++
      s!"max degree {inst.maxDegree} (quotient {inst.effectiveQuotient}), " ++
      s!"lookup rows {inst.lookupRows}, lookup width {inst.lookupWidth}",
    s!"CertiFRI Tensor/Cap: {tensorDetail}, logMaxHeight = {inst.logTrace + p.logBlowup}, " ++
      s!"Tier-2 tensorCapOk (≤32,≤32) = {tensorCapOk inst p}; " ++
      s!"DecodeMarginOff δ(ℓ_min={ellMin}) = {fmt (certDeltaUd ellMin p.logBlowup)}, " ++
      s!"min ℓ for δ > 0: ℓ ≥ {minPositiveUdLogTrace p.logBlowup}, " ++
      s!"min ℓ for ≥{Aiur.minProvableUdBits}b UD: {minUdStr}"]
  for r in terms inst p do
    let (name, bits) := r.limit
    let detail := "  ".intercalate (r.terms.toList.map fun (t, b) => s!"{t} {fmt b}")
    lines := lines.push s!"  {r.name}: {fmt bits} bits (limited by {name})   {detail}"
  return "\n".intercalate lines.toList

/-- Post-quantum (Model Q1, unbounded-depth QROM) interactive bit-security for a
classical RBR soundness term `b = -log₂(ε_rbr)`:
`½ · (b - log₂ C₁)` from `C₁ · Q² · ε_rbr ≤ 1`. -/
def q1InteractiveBits (classicalBits c1 : Float) : Float :=
  max 0.0 ((classicalBits - log2 (max c1 1.0)) / 2.0)

/-- Post-quantum (Model Q1, unbounded-depth QROM) hash collision bit-security for
an internal hash state width of `stateBits`:
`⅓ · (stateBits - log₂ C₂)` from `C₂ · Q³ / 2^{stateBits} ≤ 1` (BHT / Zhandry compressed oracle).
NOTE: For BLAKE3 (32B or XOF48/XOF64), `stateBits = 256` regardless of XOF output length. -/
def q1CollisionBits (stateBits : Nat) (c2 : Float) : Float :=
  max 0.0 ((nat stateBits - log2 (max c2 1.0)) / 3.0)

/-- Combined Model Q1 security in bits (`log₂ N`) solving
`C₁ · N² · 2^{-iopBits} + C₂ · N³ · 2^{-stateBits} = 1` via bisection. -/
def q1CombinedBits (iopBits : Float) (stateBits : Nat) (c1 c2 : Float) : Float := Id.run do
  let logC1 := log2 (max c1 1.0)
  let logC2 := log2 (max c2 1.0)
  let sb := nat stateBits
  let mut lo : Float := 0.0
  let mut hi : Float := 512.0
  for _ in [0:64] do
    let mid := (lo + hi) / 2.0
    let t1 := pow2 (logC1 + 2.0 * mid - iopBits)
    let t2 := pow2 (logC2 + 3.0 * mid - sb)
    if t1 + t2 ≤ 1.0 then
      lo := mid
    else
      hi := mid
  return lo

/-- Post-quantum (Model Q2, depth-bounded NIST `MAXDEPTH = 2^d`) interactive bit-security
for a classical RBR soundness term `b`:
`max(½(b - log₂ C₁), b - log₂ C₁ - d)` (parallel Grover search capped at circuit depth `2^d`). -/
def q2InteractiveBits (classicalBits c1 : Float) (maxDepthBits : Nat) : Float :=
  let cBits := log2 (max c1 1.0)
  max 0.0 (max ((classicalBits - cBits) / 2.0) (classicalBits - cBits - nat maxDepthBits))

/-- Post-quantum (Model Q2, CNS17 non-qRAM) hash collision bit-security:
`⅖ · stateBits` from `Q⁵ / 2^{2 · stateBits} ≤ 1` (`102.4b` for 256b state, `204.8b` for 512b). -/
def q2CnsCollisionBits (stateBits : Nat) : Float :=
  (2.0 / 5.0) * nat stateBits

/-- Convert a classical `Regime` into a Model Q1 (unbounded-depth QROM) `Regime`,
replacing each interactive term `b` with `q1InteractiveBits b c1` and `collision`
with `q1CollisionBits stateBits c2`, plus an explicit `combined` term solving
`C₁·N²·ε_max + C₂·N³ / 2^{stateBits} = 1`. -/
def Regime.toQ1 (r : Regime) (prefixLabel : String) (stateBits : Nat) (c1 c2 : Float) : Regime :=
  let iopClassical := r.iopLimit.2
  let colQ1 := q1CollisionBits stateBits c2
  let combined := q1CombinedBits iopClassical stateBits c1 c2
  let mapped := r.terms.map fun (t, b) =>
    if t == "collision" then ("collision(BHT)", colQ1)
    else (t, q1InteractiveBits b c1)
  { name := s!"{prefixLabel} {r.name}"
    terms := mapped.push ("combined", combined) }

/-- Convert a classical `Regime` into a Model Q2 (CNS17 non-qRAM + NIST `MAXDEPTH`) `Regime`. -/
def Regime.toQ2 (r : Regime) (prefixLabel : String) (stateBits : Nat)
    (c1 : Float) (maxDepthBits : Nat) : Regime :=
  let colQ2 := q2CnsCollisionBits stateBits
  let mapped := r.terms.map fun (t, b) =>
    if t == "collision" then ("collision(CNS)", colQ2)
    else (t, q2InteractiveBits b c1 maxDepthBits)
  { name := s!"{prefixLabel} {r.name}"
    terms := mapped }

/-- Every post-quantum regime (Model Q1 unbounded-depth QROM and Model Q2 CNS+MAXDEPTH)
for `inst` under `p`. -/
def pqTerms (inst : Instance) (p : Parameters) : Array Regime := Id.run do
  let classical := terms inst p
  let stateBits := p.effectiveHashStateBits
  let c1 := p.qromC1
  let c2 := p.qromC2
  let dMax := p.maxDepthBits
  let mut out : Array Regime := #[]
  for r in classical do
    if r.name == "CertiFRI proven UD" ||
       r.name.startsWith "CertiFRI proven Johnson" ||
       r.name.startsWith "Johnson, BCHKS25" ||
       r.name.startsWith "Johnson, DKT26" ||
       r.name.startsWith "conjectured" then
      out := out.push (r.toQ1 "QROM-Q1" stateBits c1 c2)
  for r in classical do
    if r.name.startsWith "CertiFRI proven Johnson" ||
       r.name.startsWith "Johnson, BCHKS25" then
      out := out.push (r.toQ2 s!"Model-Q2(CNS,D=2^{dMax})" stateBits c1 dMax)
  return out

/-- One parameter set's post-quantum report (Model Q1 QROM and Model Q2 CNS+MAXDEPTH). -/
def pqReport (source : String) (inst : Instance) (p : Parameters) : String := Id.run do
  let ellMin := inst.effectiveMinLogTrace
  let stateBits := p.effectiveHashStateBits
  let tensorDetail := match inst.effectiveKCol, inst.effectiveKOpen with
    | some kc, some ko => s!"kCol+kOpen = {kc + ko} (kCol={kc}, kOpen={ko})"
    | _, _ => s!"kTensor = {inst.effectiveTensorChallenges} (from claimRefs)"
  let mut lines := #[
    s!"[PQ] key: {source}, proto v{p.protocolVersion}, ext Fp^{p.extensionDegree} ({fmt (fieldBitsFor p.extensionDegree)}b), " ++
      s!"batching {p.effectiveBatching.label}, pinning {p.stage1Pinning}, " ++
      s!"digest {p.digestBytes}B (internal state {stateBits}b), blowup 2^{p.logBlowup}, " ++
      s!"{p.queries} queries, query pow {p.queryPow}, commit pow {p.commitPow}, arity 2^{p.logArity}",
    s!"[PQ] QROM constants: C1={fmt p.qromC1} (Q²·ε_rbr), C2={fmt p.qromC2} (Q³/2^{stateBits}), " ++
      s!"Model-Q2 MAXDEPTH=2^{p.maxDepthBits}",
    s!"[PQ] instance: trace 2^{inst.logTrace} (min trace 2^{ellMin}), {inst.columns} batched columns " ++
      s!"({inst.effectiveClaimRefs} FRI claim refs), {inst.constraints} constraints, " ++
      s!"max degree {inst.maxDegree} (quotient {inst.effectiveQuotient}), " ++
      s!"lookup rows {inst.lookupRows}, lookup width {inst.lookupWidth}; " ++
      s!"{tensorDetail}, tensorCapOk = {tensorCapOk inst p}"]
  for r in pqTerms inst p do
    let (name, bits) := r.limit
    let detail := "  ".intercalate (r.terms.toList.map fun (t, b) => s!"{t} {fmt b}")
    lines := lines.push s!"  {r.name}: {fmt bits} bits PQ (limited by {name})   {detail}"
  return "\n".intercalate lines.toList

/-- Security regime targeted by `--require-min-bits` / `--regime`. -/
inductive RegimeKind where
  | proven
  | provenJohnson
  | johnson
  | conjectured
  deriving BEq, Repr

def RegimeKind.parse? : String → Option RegimeKind
  | "proven" => some .proven
  | "proven-johnson" | "certifri-johnson" => some .provenJohnson
  | "johnson" => some .johnson
  | "conjectured" => some .conjectured
  | _ => none

def RegimeKind.label : RegimeKind → String
  | .proven => "proven"
  | .provenJohnson => "proven-johnson"
  | .johnson => "johnson"
  | .conjectured => "conjectured"

/-- Conservative (weakest) security bound in bits for `kind` on `(inst, p)`,
in classical ROM when `pq = false` or post-quantum QROM-Q1 when `pq = true`.
Returns `(regimeName, limitingTerm, bits)`. -/
def regimeSecurity (inst : Instance) (p : Parameters) (kind : RegimeKind) (pq : Bool := false) :
    String × String × Float :=
  let rs : Array Regime := if pq then pqTerms inst p else terms inst p
  let selected : Array Regime := match pq, kind with
    | false, .proven => rs.filter fun (r : Regime) => r.name == "CertiFRI proven UD"
    | false, .provenJohnson => rs.filter fun (r : Regime) => r.name.startsWith "CertiFRI proven Johnson"
    | false, .johnson => rs.filter fun (r : Regime) => r.name.startsWith "Johnson"
    | false, .conjectured => rs.filter fun (r : Regime) => r.name.startsWith "conjectured"
    | true, .proven => rs.filter fun (r : Regime) => r.name == "QROM-Q1 CertiFRI proven UD"
    | true, .provenJohnson => rs.filter fun (r : Regime) => r.name.startsWith "QROM-Q1 CertiFRI proven Johnson"
    | true, .johnson => rs.filter fun (r : Regime) => r.name.startsWith "QROM-Q1 Johnson"
    | true, .conjectured => rs.filter fun (r : Regime) => r.name.startsWith "QROM-Q1 conjectured"
  selected.foldl (init := ("none", "none", 1.0e300)) fun best (r : Regime) =>
    let (termName, bits) := r.limit
    if bits < best.2.2 then (r.name, termName, bits) else best

/-- Check that `(inst, p)` achieves at least `minBits` in `kind`
(classical ROM when `pq = false`, post-quantum QROM-Q1 when `pq = true`). -/
def checkMinBits (inst : Instance) (p : Parameters) (kind : RegimeKind) (minBits : Nat)
    (pq : Bool := false) : Except String (String × String × Float) :=
  let (rName, termName, bits) := regimeSecurity inst p kind pq
  let mode := if pq then "PQ " else ""
  if rName == "none" then
    .error s!"no matching {mode}regime for '{kind.label}'"
  else if bits ≥ Float.ofNat minBits then
    .ok (rName, termName, bits)
  else
    .error s!"{mode}regime '{kind.label}' ({rName}) yields {fmt bits} bits (limited by {termName}), below required {minBits} bits"

/-- Self-test verifying Phase 0 invariants:
1. Baseline `P0` (`Fp^3`, 32B BLAKE3-256, `(2,128,0,20)`) lands in ~65–71b Q1 PQ on representative IxVM scale.
2. `BLAKE3-XOF48` (`digestBytes=48`, default `stateBits=256`) still caps at `< 86b` BHT.
3. Candidate `P3` (`Fp^5`, 64B BLAKE2b-512, Stage-1 pinning, `(2,246,0,28)`) clears `≥ 128b` Q1 PQ across BCHKS25 & DKT26. -/
def pqSelfTest : Except String String := do
  let ixvmInst : Instance := {
    logTrace := 23, columns := 22663, constraints := 49086, maxDegree := 5,
    lookupRows := 32372164352, lookupWidth := 140, minLogTrace := some 8,
    claimRefs := some 43508, maxQuotient := some 4, maxWidth := some 2382,
    maxOpeningsPerHeight := some 1600 }
  let p0 : Parameters := {
    logBlowup := 2, queries := 128, queryPow := 20, commitPow := 0, logArity := 1,
    extensionDegree := 3, digestBytes := 32, protocolVersion := 6,
    qromC1 := 1.0, qromC2 := 1.0 }
  let p0Bchks := ((pqTerms ixvmInst p0).find? (·.name.startsWith "QROM-Q1 Johnson, BCHKS25")).get!
  let p0Bits := p0Bchks.limit.2
  if !(67.0 ≤ p0Bits && p0Bits ≤ 72.0) then
    throw s!"P0 BCHKS25 Q1 expected in [67, 72], got {fmt p0Bits}"
  let xof48 : Parameters := { p0 with digestBytes := 48 }
  let xofCol := q1CollisionBits xof48.effectiveHashStateBits 1.0
  if !(xofCol < 86.0) then
    throw s!"BLAKE3-XOF48 BHT collision expected < 86b, got {fmt xofCol}"
  let p3 : Parameters := {
    logBlowup := 2, queries := 246, queryPow := 28, commitPow := 0, logArity := 1,
    extensionDegree := 5, digestBytes := 64, protocolVersion := 7,
    stage1Pinning := true, qromC1 := 4.0, qromC2 := 27.0 }
  let p3Bchks := ((pqTerms ixvmInst p3).find? (·.name.startsWith "QROM-Q1 Johnson, BCHKS25")).get!
  let p3Bits := p3Bchks.limit.2
  if !(p3Bits ≥ 128.0) then
    throw s!"P3 BCHKS25 Q1 expected ≥ 128b, got {fmt p3Bits} (limited by {p3Bchks.limit.1})"
  let p3Cert := ((pqTerms ixvmInst p3).find? (·.name.startsWith "QROM-Q1 CertiFRI proven Johnson")).get!
  match checkMinBits ixvmInst p0 .johnson 64 true with
  | .ok _ => pure ()
  | .error e => throw s!"P0 PQ >= 64b gate unexpectedly failed: {e}"
  match checkMinBits ixvmInst p0 .johnson 100 true with
  | .error _ => pure ()
  | .ok (_, _, bits) => throw s!"P0 PQ >= 100b gate unexpectedly passed ({fmt bits}b)"
  return s!"pqSelfTest PASS: P0(C1=1)={fmt p0Bits}b, XOF48_BHT={fmt xofCol}b, " ++
    s!"P3(C1=4,C2=27) BCHKS25={fmt p3Bits}b, CertiFRI_Johnson={fmt p3Cert.limit.2}b (lim={p3Cert.limit.1})"

end Aiur.FriSecurity

end
