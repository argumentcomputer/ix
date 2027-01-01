import Cryptix.CertiFRI.P3.GoldilocksExt5
import Cryptix.CertiFRI.P3.V7Transcript
import Cryptix.CertiFRI.P3.Wire
import Cryptix.CertiFRI.Stark.Admissible
import Cryptix.CertiFRI.Stark.Pinned
import Cryptix.CertiFRI.Stark.VerifierZk
import Cryptix.Merkle.Blake2b8Way

/-! # Canonical Pure-Lean Protocol `v7` (`F9 00`) & `v7-zk` (`F9 02`) STARK Verifier (`MultiStark.V7.PureVerifierV7`)

Single canonical zero-FFI, Mathlib-free pure-Lean verifier shared by both `MultiStark`
(`stark-export verify-v7`) and root `Ix` (`Ix.Cert.MultiStark.V7PureVerifier`):
1. Transparent Protocol `v7` (`F9 00`, `GoldilocksExt5 = Fp[X]/(X^5 - 3)` + RFC 7693
   `BLAKE2b-512` + `FriBatching::Tensor` + Stage-1 pinning `z0`), directly calling
   `Cryptix.CertiFRI.Stark.verifyBatchPinned` with `v7InputMmcs` / `v7FriMmcs`.
2. Hiding Protocol `v7-zk` (`F9 02`, `64 B` keyed `BLAKE2b-512` leaf salts + `W_R = 8`
   randomizer + `fixed_outer_shape = true` + 2× odd-coset hiding + Stage-1 pinning `z0`),
   using `Cryptix.Merkle.Blake2b8Way.v7ZkInputMmcs` / `v7ZkFriMmcs` and
   `Cryptix.CertiFRI.Stark.VerifierZk`.
3. Full fail-closed key admission & runtime batch guards matching `StarkKey.validateV7` and
   Rust `crates/aiur/src/trace/stark/v7.rs` 1:1:
   - `MAX_PROOF_BYTES = 256 MiB` pre-decode size cap,
   - `h > 0 → preprocessedWidth > 0`, `lookups.size < 2^24`, `quotientFitsWithQd`,
     `constraintsPlainOk`, `v7MaxLogDegree` (`25`/`24` for `lb=3`, `23`/`22` for `lb=4`),
     ZK `v7ZkMinLogDegreeOk` blinding lower bound, `minLogDegree ≤ v7MaxLogDegree`, &
     `preprocessedHeight ≥ 2 ^ minLogDegree`,
     `pinningOkV7` (`V7_ROUND_BUDGET`, `L = 14`, `C(14,2) = 91`), and `!hasForbiddenMemseg`,
   - `fixedActiveOk` on every shard header, `MEMSEG = 16` `checkClosurePairs` over `romWidths`,
     single-shard restriction on unsegmented ROM, weighted `MAX_BATCH_ROWS = 2^39`,
     `V7_ROUND_BUDGET` batch row/lookup-row/rectangular item-len caps (`headers.size * max 1 maxShardClaims`),
     LogUp `< Goldilocks.order` caps,
     shard linear tensor cap `(kCol + kOpen) * 2^logMaxHeight ≤ 2^33 (lb=3) / 2^32 (lb=4)`,
     and explicit challenger health checks `z0.2.ok && lc.2.2.ok && ch.state.ok`.
-/

namespace MultiStark.V7.PureVerifierV7

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.Wire.Decoder
open Cryptix.Merkle.Blake2b8Way

/-! ## 1. Protocol `v7` / `v7-zk` Security Constants & Admission Policy Hooks -/

/-- Maximum serialized proof payload size accepted before decoding (`256 MiB`). -/
def MAX_PROOF_BYTES : Nat := 256 * 1024 * 1024

/-- Maximum per-circuit lookup count (`2^24`). -/
def MAX_CIRCUIT_LOOKUPS : Nat := 1 <<< 24

/-- Maximum weighted logical rows across all shards of a batch (`2^39`). -/
def MAX_BATCH_ROWS : Nat := 1 <<< 39

/-- Maximum `MEMSEG = 16` closure pairs per batch (`2^16`). -/
def MAX_CLOSURE_PAIRS : Nat := 65536

/-- Maximum shards in a Protocol `v7` / `v7-zk` batch (`4,096`). -/
def V7_MAX_BATCH_SHARDS : Nat := 4096

/-- `⌊3 * p^5 / (4 * 2^261)⌋` for Goldilocks `p`: QROM-Q1 per-round budget `(3/4) / 2^261`. -/
def V7_ROUND_BUDGET : Nat := 432345563724251136

/-- Conservative Protocol `v7` / `v7-zk` Johnson list size `L = 14` and pair count `C(14,2) = 91`. -/
def V7_MAX_LIST_SIZE : Nat := 14
def V7_MAX_PINNED_PAIRS : Nat := 91

/-- Aiur admission fixed items (`MAX_BATCH_SHARDS_ADMISSION * 1 + 2 * MAX_CLOSURE_PAIRS`). -/
def V7_ADMISSION_SHARDS : Nat := 65536
def V7_FIXED_ITEMS : Nat := V7_ADMISSION_SHARDS + 2 * MAX_CLOSURE_PAIRS
def V7_MIN_MESSAGE_LEN : Nat := 3

/-- Aiur LogUp channel tags (`ROM = 2`, `MEMSEG = 16`). -/
def ROM_CHANNEL : Nat := 2
def MEMSEG_CHANNEL : Nat := 16

/-- Sharp QROM-Q1 `max_log_degree` cap for Protocol `v7` / `v7-zk`:
- `lb = 3`: `25` transparent, `24` ZK;
- `lb = 4`: `23` transparent, `22` ZK;
- otherwise `0`. -/
def v7MaxLogDegree (logBlowup : Nat) (isZk : Bool) : Nat :=
  match logBlowup with
  | 3 => if isZk then 24 else 25
  | 4 => if isZk then 22 else 23
  | _ => 0

/-- Protocol `v7` / `v7-zk` Johnson list size `L` (`14` for `lb ∈ {3, 4}`, `0` otherwise). -/
def v7ListSize (logBlowup : Nat) : Nat :=
  if logBlowup == 3 || logBlowup == 4 then V7_MAX_LIST_SIZE else 0

/-- Protocol `v7` / `v7-zk` pinned Johnson pair count `C(L, 2)` (`91` for `lb ∈ {3, 4}`, `0` otherwise). -/
def v7Pairs (logBlowup : Nat) : Nat :=
  if logBlowup == 3 || logBlowup == 4 then V7_MAX_PINNED_PAIRS else 0

/-- Sharp QROM-Q1 linear tensor-PCS cap `(kCol + kOpen) * 2^logMaxHeight`
(`2^33` for `lb = 3`, `2^32` for `lb = 4`, `0` otherwise). -/
def v7LinearTensorCap (logBlowup : Nat) : Nat :=
  match logBlowup with
  | 3 => 1 <<< 33
  | 4 => 1 <<< 32
  | _ => 0

/-- Pluggable ROM / `MEMSEG` / row-weight admission hooks. Root `Ix` instantiates this with
the proved `Ix.Cert.MultiStark.AdmissionSpec`; standalone `MultiStark` (`stark-export verify-v7`)
uses `defaultV7RomPolicy` below. -/
structure V7RomPolicy where
  hasForbiddenMemseg : Array (Circuit Goldilocks) → Bool
  hasUnsegmentedRom : Array (Circuit Goldilocks) → Bool
  romWidths : Array (Circuit Goldilocks) → Array Nat
  circuitRowWeight : Circuit Goldilocks → Nat

private def defaultRomLanes (w : Nat) : Nat :=
  if w ≤ 4 then 8
  else if w ≤ 12 then 4
  else 1

private def evalConstNodes (nodes : Array (Node Goldilocks)) : Array (Option Nat) := Id.run do
  let p := Goldilocks.order
  let mut vals : Array (Option Nat) := Array.mkEmpty nodes.size
  for i in [0:nodes.size] do
    let v : Option Nat := match nodes[i]! with
      | .const a => some a.val.toNat
      | .neg x =>
        if x < i then
          (vals[x]!).map fun a => if a == 0 then 0 else p - a
        else none
      | .add x y =>
        if x < i && y < i then
          match vals[x]!, vals[y]! with
          | some a, some b => some ((a + b) % p)
          | _, _ => none
        else none
      | .sub x y =>
        if x < i && y < i then
          match vals[x]!, vals[y]! with
          | some a, some b => some ((a + (if b == 0 then 0 else p - b)) % p)
          | _, _ => none
        else none
      | .mul x y =>
        if x < i && y < i then
          match vals[x]!, vals[y]! with
          | some a, some b => some ((a * b) % p)
          | _, _ => none
        else none
      | _ => none
    vals := vals.push v
  return vals

private def nodesRefMain (nodes : Array (Node Goldilocks)) : Array Bool := Id.run do
  let mut refs : Array Bool := Array.mkEmpty nodes.size
  for i in [0:nodes.size] do
    let r : Bool := match nodes[i]! with
      | .var col => col.source == .main
      | .neg x => if x < i then refs[x]! else false
      | .add x y | .sub x y | .mul x y =>
        (if x < i then refs[x]! else false) || (if y < i then refs[y]! else false)
      | _ => false
    refs := refs.push r
  return refs

private def isMainCurVar (nodes : Array (Node Goldilocks)) (idx : Nat) : Bool :=
  match nodes[idx]? with
  | some (.var col) => col.source == .main && !col.next
  | _ => false

private def isNegMainCurVar (nodes : Array (Node Goldilocks)) (idx : Nat) : Bool :=
  match nodes[idx]? with
  | some (.neg inner) => isMainCurVar nodes inner
  | _ => false

/-- Standalone canonical segmented-`<ROM:w>` circuit detector for `MultiStark` without `Ix`.
(Root `Ix` overrides this via `Ix.Cert.MultiStark.AdmissionSpec`.) -/
private def defaultCircuitMemsegWidth? (c : Circuit Goldilocks) : Option Nat := Id.run do
  if c.preprocessedHeight != 0 || c.graph.zeros.isEmpty || c.graph.lookups.size < 3 then
    return none
  let consts := evalConstNodes c.graph.nodes
  let mut candW : Option Nat := none
  for lk in c.graph.lookups do
    if lk.args.size == 3 then
      if consts.getD (lk.args.getD 0 0) none == some MEMSEG_CHANNEL then
        if let some w := consts.getD (lk.args.getD 1 0) none then
          candW := some w
          break
  let some w := candW | return none
  let lanes := if c.graph.lookups.size == 3 then 1 else defaultRomLanes w
  if c.graph.lookups.size != lanes + 2 then return none
  if c.mainWidth != 1 + lanes * (w + 2) then return none
  let mut memPos := 0
  let mut memNeg := 0
  let mut romPulls := 0
  for lk in c.graph.lookups do
    let ch := consts.getD (lk.args.getD 0 0) none
    let lw := consts.getD (lk.args.getD 1 0) none
    if ch == some MEMSEG_CHANNEL && lk.args.size == 3 && lw == some w then
      if isMainCurVar c.graph.nodes lk.multiplicity then
        memPos := memPos + 1
      else if isNegMainCurVar c.graph.nodes lk.multiplicity then
        memNeg := memNeg + 1
      else
        return none
    else if ch == some ROM_CHANNEL && lk.args.size == w + 3 && lw == some w &&
        isNegMainCurVar c.graph.nodes lk.multiplicity then
      romPulls := romPulls + 1
    else
      return none
  if memPos == 1 && memNeg == 1 && romPulls == lanes then some w else none

/-- Default standalone `V7RomPolicy` for `MultiStark` (`stark-export verify-v7`). -/
def defaultV7RomPolicy : V7RomPolicy where
  hasForbiddenMemseg cs :=
    cs.any fun c =>
      if (defaultCircuitMemsegWidth? c).isSome then false
      else
        let consts := evalConstNodes c.graph.nodes
        c.graph.lookups.any fun lk =>
          consts.getD (lk.args.getD 0 0) none == some MEMSEG_CHANNEL
  hasUnsegmentedRom cs :=
    cs.any fun c =>
      if (defaultCircuitMemsegWidth? c).isSome then false
      else
        let consts := evalConstNodes c.graph.nodes
        let refsMain := nodesRefMain c.graph.nodes
        let hasPrepMainArg := c.preprocessedHeight > 0 &&
          c.graph.lookups.any fun lk => lk.args.any fun a => refsMain.getD a false
        let hasRomPull := c.graph.lookups.any fun lk =>
          consts.getD (lk.args.getD 0 0) none == some ROM_CHANNEL &&
            isNegMainCurVar c.graph.nodes lk.multiplicity
        hasPrepMainArg || hasRomPull
  romWidths cs := Id.run do
    let mut out : Array Nat := #[]
    for c in cs do
      if let some w := defaultCircuitMemsegWidth? c then
        if !out.contains w then
          out := out.push w
    return out
  circuitRowWeight c :=
    match defaultCircuitMemsegWidth? c with
    | some w => if c.graph.lookups.size == 3 then 1 else defaultRomLanes w
    | none => 1

/-! ## 2. Transcript Challenger & Wire Decoders -/

/-- The four row codecs stay fixed. A batch changes only its transcript
and the hash functions used to evaluate its encoded Merkle openings.
The installed path uses the existing optimized hashers in both modes. -/
private structure BatchHashes where
  init : ByteArray → Blake2bDomain → Blake2bDomain → V7Challenger
  sampleExt : Nat → V7Challenger → V7Challenger × Option GoldilocksExt5
  sampleBits : V7Challenger → Nat → V7Challenger × UInt64
  base : MerkleHasher Goldilocks Digest64
  ext : MerkleHasher GoldilocksExt5 Digest64
  zkBase : MerkleHasher (Goldilocks ⊕ Salt64) Digest64
  zkExt : MerkleHasher (GoldilocksExt5 ⊕ Salt64) Digest64

private def productionHashes : BatchHashes :=
  ⟨V7Challenger.init, V7Challenger.sampleExt5Aux, V7Challenger.sampleBits,
    v7BaseHasher, v7Ext5Hasher, v7ZkBaseHasher, v7ZkExt5Hasher⟩

private structure V7ChState where
  inner : V7Challenger
  ok : Bool := true

private def v7Challenger (hashes : BatchHashes) :
    Challenger V7ChState Goldilocks GoldilocksExt5 Digest64 where
  observe s o :=
    if !s.ok then s
    else
      match o with
      | .base a => { s with inner := s.inner.observeBase a }
      | .ext e => { s with inner := s.inner.observeExt5 e }
      | .digest d => { s with inner := s.inner.observeDigest64 d }
  sampleExt s :=
    if !s.ok then (0, s)
    else
      match hashes.sampleExt 64 s.inner with
      | (c', some e) => (e, { inner := c', ok := true })
      | (c', none) => (0, { inner := c', ok := false })
  sampleBits s bits :=
    if !s.ok then (0, s)
    else
      let (c', w) := hashes.sampleBits s.inner bits
      (w.toNat, { inner := c', ok := true })
  ok s := s.ok

private def digest64Dec : Decoder Digest64 := do
  let w0 ← u64; let w1 ← u64; let w2 ← u64; let w3 ← u64
  let w4 ← u64; let w5 ← u64; let w6 ← u64; let w7 ← u64
  pure ⟨UInt64.ofNat w0, UInt64.ofNat w1, UInt64.ofNat w2, UInt64.ofNat w3,
    UInt64.ofNat w4, UInt64.ofNat w5, UInt64.ofNat w6, UInt64.ofNat w7⟩

private def salt64Dec : Decoder Salt64 := do
  let n ← u64
  ensure (n == 64)
  let d ← digest64Dec
  pure ⟨d⟩

private def ext5Dec : Decoder GoldilocksExt5 := do
  let c0 ← felt; let c1 ← felt; let c2 ← felt; let c3 ← felt; let c4 ← felt
  pure ⟨c0, c1, c2, c3, c4⟩

private def cap64_1 : Decoder Digest64 := do
  let n ← u64
  ensure (n == 1)
  digest64Dec

private def prunedPaths64Dec : Decoder (PrunedPaths Digest64) := do
  let siblingHashes ← vec digest64Dec
  pure { siblingHashes }

private def hidingPaths64Dec : Decoder (HidingMultiProof Salt64 (PrunedPaths Digest64)) := do
  let salts ← vec (vec salt64Dec)
  let pruned ← prunedPaths64Dec
  pure { salts, pruned }

private def batchOpening64With {P : Type} (proof : Decoder P) :
    Decoder (BatchOpening Goldilocks P) := do
  let openedValues ← vec (vec (vec felt))
  let openingProof ← proof
  pure { openedValues, openingProof }

private def commitPhaseStep64With {P : Type} (proof : Decoder P) :
    Decoder (CommitPhaseStep GoldilocksExt5 P) := do
  let logArity ← u8
  let siblingValues ← vec (vec ext5Dec)
  let openingProof ← proof
  pure { logArity, siblingValues, openingProof }

private def friProof64With {P : Type} (proof : Decoder P) :
    Decoder (FriProof Goldilocks GoldilocksExt5 Digest64 P P) := do
  let commitPhaseCommits ← vec cap64_1
  let commitPowWitnesses ← vec felt
  let inputOpenings ← vec (batchOpening64With proof)
  let commitPhaseOpenings ← vec (commitPhaseStep64With proof)
  let finalPoly ← vec ext5Dec
  let queryPowWitness ← felt
  pure ⟨commitPhaseCommits, commitPowWitnesses, inputOpenings, commitPhaseOpenings, finalPoly,
    queryPowWitness⟩

private def openedRound5Dec : Decoder (Array (Array (Array GoldilocksExt5))) :=
  vec (vec (vec ext5Dec))

private def preprocessedRound5Dec : Decoder (Array (Array (Array GoldilocksExt5))) := do
  let tag ← u8
  if tag == 0 then pure #[]
  else if tag == 1 then do
    let r ← openedRound5Dec
    ensure (!r.isEmpty)
    pure r
  else fail

private def shardProof64With {P : Type} (proof : Decoder P) :
    Decoder (Proof Goldilocks GoldilocksExt5 Digest64 P P) := do
  let active ← vec bool
  let stage1Commit ← cap64_1
  let stage2Commit ← cap64_1
  let quotientCommit ← cap64_1
  let intermediateAccumulators ← vec ext5Dec
  let logDegrees ← vec u8
  let openingProof ← friProof64With proof
  let quotientOpened ← openedRound5Dec
  let preprocessedOpened ← preprocessedRound5Dec
  let stage1Opened ← openedRound5Dec
  let stage2Opened ← openedRound5Dec
  pure ⟨active, stage1Commit, stage2Commit, quotientCommit, intermediateAccumulators, logDegrees,
    quotientOpened, preprocessedOpened, stage1Opened, stage2Opened, openingProof⟩

private def shardHeader64Dec : Decoder (ShardHeader Goldilocks Digest64) := do
  let active ← vec bool
  let stage1Commit ← cap64_1
  let logDegrees ← vec u8
  let claims ← vec (vec felt)
  pure ⟨active, stage1Commit, logDegrees, claims⟩

private def batchMessage64Dec : Decoder (BatchMessage Goldilocks) := do
  let args ← vec felt
  let multiplicity ← felt
  pure ⟨args, multiplicity⟩

private def pinnedBatch64With {P : Type} (proof : Decoder P) :
    Decoder (PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) := do
  let headers ← vec shardHeader64Dec
  let messages ← vec batchMessage64Dec
  let proofs ← vec (shardProof64With proof)
  let pinned ← vec (vec (vec ext5Dec))
  pure ⟨⟨⟨headers, messages⟩, proofs⟩, pinned⟩

/-! ## 3. Key Validation, `quotientFitsWithQd`, & QROM-Q1 `pinningOkV7` -/

private def v7NumPublics : Nat := 20
private def v7Stage2Width (c : KeyCircuit) : Nat := c.lookupGroups * 5
private def v7ConstraintCount (c : KeyCircuit) : Nat := c.graph.zeros.size + c.lookupGroups * 5

private def v7NodeBoundsOk (c : KeyCircuit) : Bool :=
  let s2w := v7Stage2Width c
  c.graph.nodes.all fun nd =>
    match nd with
    | .pub i => decide (i < v7NumPublics)
    | .var col =>
      let w := match col.source with
        | .preprocessed => c.preprocessedWidth
        | .main => c.mainWidth
        | .stage2 => s2w
      decide (col.index < w)
    | _ => true

/-- Capped degree sweep over `Node Goldilocks` with true `.isTransition` degree `1`,
preventing exponential `Nat` blowup on adversarial `isTransition^(2^64)` DAGs while
preserving exact `< cap` decisions. -/
private def sweepDegCappedV7 (cap dcol dsel : Nat) (nodes : Array (Node Goldilocks)) :
    Array Nat := Id.run do
  let mut degs : Array Nat := Array.mkEmpty nodes.size
  for node in nodes do
    let d := match node with
      | .const _ | .pub _ => 0
      | .var _ => min cap dcol
      | .isFirstRow | .isLastRow => min cap dsel
      | .isTransition => min cap 1
      | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
      | .mul a b => min cap (degs.getD a 0 + degs.getD b 0)
      | .neg a => degs.getD a 0
    degs := degs.push d
  return degs

private def quotientFitsAtWithQdV7 (qd : Nat) (c : KeyCircuit) (k : Nat) : Bool := Id.run do
  let n := 2 ^ k
  let cap := (qd + 1) * n
  let degs := sweepDegCappedV7 cap (n - 1) (n - 1) c.graph.nodes
  for z in c.graph.zeros do
    if !(degs.getD z 0 < cap) then
      return false
  let size := max c.lookupGroupSize 1
  let groups := max ((c.graph.lookups.size + (size - 1)) / size) 1
  for g in [0:groups] do
    let start := min (g * size) c.graph.lookups.size
    let stop := min (start + size) c.graph.lookups.size
    let mut argDegs : Array Nat := Array.mkEmpty (stop - start)
    let mut s := 0
    for idx in [start:stop] do
      let l := c.graph.lookups.getD idx default
      let md := l.args.foldl (fun acc a => max acc (degs.getD a 0)) 0
      argDegs := argDegs.push md
      s := min cap (s + md)
    if !(s + (n - 1) < cap) then
      return false
    for off in [0:(stop - start)] do
      let l := c.graph.lookups.getD (start + off) default
      let md := argDegs.getD off 0
      if !(degs.getD l.multiplicity 0 + (s - md) < cap) then
        return false
  return true

/-- Overflow-safe `Graph.quotientFits` for an explicit quotient chunk count `qd` across
all Goldilocks trace heights `2^k` (`k ∈ 0..=32`). -/
def quotientFitsWithQd (qd : Nat) (c : KeyCircuit) : Bool := Id.run do
  for k in [0:twoAdicity + 1] do
    if !quotientFitsAtWithQdV7 qd c k then
      return false
  return true

private def validateV7Circuit (logBlowup : Nat) (isZk : Bool) (c : KeyCircuit) : Option Nat := do
  if c.mainWidth == 0 then none
  let h := c.preprocessedHeight
  if h == 0 then
    if c.preprocessedWidth != 0 then none
  else if c.preprocessedWidth == 0 || h &&& (h - 1) != 0 then none
  if !(c.graph.lookups.size < MAX_CIRCUIT_LOOKUPS) then none
  if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ maxLookupGroup) then none
  if !(c.lookupPrefixLen ≤ c.graph.nodes.size) then none
  let degrees ← recomputeDegrees? c.graph.nodes
  if !v7NodeBoundsOk c then none
  if !c.graph.zeros.all (· < c.graph.nodes.size) then none
  if !c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) then none
  if !c.contextsOk then none
  -- Exact `Admissible.constraintsPlainOk` & `Admissible.lookupsPlainOk`:
  -- rejects `.pub` in `zeros` and any non-plain node (`.pub` or `.stage2`) before a zero/lookup root.
  let plain := Admissible.plainPrefixLen c.graph.nodes
  if !c.graph.zeros.all (fun z => decide (z < plain)) then none
  if !c.graph.lookups.all (fun l =>
      decide (l.multiplicity < plain) && l.args.all (fun a => decide (a < plain))) then none
  let userMax := c.graph.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
  if max userMax (c.lookupDegree degrees) != c.maxConstraintDegree then none
  let qd := if isZk then (max c.maxConstraintDegree 1).nextPowerOfTwo else c.quotientDegree
  if !decide (qd ≤ 2 ^ logBlowup) then none
  if !quotientFitsWithQd qd c then none
  some userMax

private def v7VkDigestPreimage (circuits : Array KeyCircuit) (userMax : Array Nat) : ByteArray :=
  let bytes : List UInt8 :=
    encU64 5 ++ encU8 1 ++ encU64 3 ++ encU64 circuits.size
      ++ (circuits.toList.zipIdx.flatMap fun (c, i) =>
        encU64 c.mainWidth ++ encU64 c.preprocessedWidth ++ encU64 c.preprocessedHeight
          ++ encU64 c.graph.lookups.size ++ encU64 (v7Stage2Width c) ++ encU64 v7NumPublics
          ++ encU64 c.lookupGroupSize ++ encU64 (v7ConstraintCount c) ++ encU64 c.maxConstraintDegree
          ++ encU64 c.lookupPrefixLen ++ encU32 (userMax.getD i 0)
          ++ encU64 c.graph.nodes.size
          ++ (c.graph.nodes.toList.flatMap fun
            | .const a => encU8 0 ++ encFelt a
            | .var col => encU8 1 ++ encU8 (sourceCode col.source)
                ++ encU8 (if col.next then 1 else 0) ++ encU32 col.index
            | .pub i => encU8 2 ++ encU32 i
            | .isFirstRow => encU8 3
            | .isLastRow => encU8 4
            | .isTransition => encU8 5
            | .add a b => encU8 6 ++ encU32 a ++ encU32 b
            | .sub a b => encU8 7 ++ encU32 a ++ encU32 b
            | .mul a b => encU8 8 ++ encU32 a ++ encU32 b
            | .neg a => encU8 9 ++ encU32 a)
          ++ encU64 c.graph.zeros.size ++ encMany encU32 c.graph.zeros
          ++ encU64 c.graph.lookups.size
          ++ (c.graph.lookups.toList.flatMap fun l =>
            encU32 l.multiplicity ++ encU64 l.args.size ++ encMany encU32 l.args))
  ⟨bytes.toArray⟩

private def keyCommit64Dec : Decoder (Option Digest64) := do
  let tag ← u8
  if tag == 0 then pure none
  else if tag == 1 then do
    let n ← u16
    ensure (n == 1)
    let d ← digest64Dec
    pure (some d)
  else fail

private def trailer64Ok (circuits : Array KeyCircuit) (commit : Option Digest64)
    (indices : Array (Option Nat)) : Bool := Id.run do
  if indices.size != circuits.size then return false
  let mut ranked := 0
  for ci in [0:circuits.size] do
    let hasPrep := (circuits.getD ci default).preprocessedHeight != 0
    match indices.getD ci none with
    | none => if hasPrep then return false
    | some v =>
      if !hasPrep || v != ranked then return false
      ranked := ranked + 1
  return commit.isSome == (ranked > 0)

private def v7KeyCircuitToCircuit (c : KeyCircuit) : Circuit Goldilocks where
  graph := c.graph
  mainWidth := c.mainWidth
  preprocessedWidth := c.preprocessedWidth
  preprocessedHeight := c.preprocessedHeight
  stage2Width := v7Stage2Width c
  lookupGroupSize := c.lookupGroupSize
  constraintCount := v7ConstraintCount c
  maxConstraintDegree := c.maxConstraintDegree

private def zetaDegreeV7 (isZk : Bool) (c : Circuit Goldilocks) (n : Nat) : Nat :=
  let dcol := if isZk then 2 * n else n
  let dmask := if isZk then 2 * n else 0
  let dsel := n - 1
  let factors := max c.lookupGroupSize 1 + 1
  let maxNode := (sweepDegCappedV7 (V7_ROUND_BUDGET + 1) dcol dsel c.graph.nodes).foldl max 0
  let boundary := max dcol (dsel + dmask)
  let folded := factors * max maxNode boundary
  let qdEff := if isZk then 2 * c.zkQuotientDegree else c.quotientDegree
  max folded (n * qdEff + dcol)

private def v7MaxLookupLen (sys : System Goldilocks Digest64) : Nat :=
  sys.circuits.foldl (fun acc c =>
    c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0

/-- Protocol `v7` / `v7-zk` height admissibility (`v7MaxLogDegree`, and ZK `preprocessedHeight ≥ 2^minLogDegree`). -/
def admissibleHeightOkV7 (isZk : Bool) (minLogDegree : Nat)
    (sys : System Goldilocks Digest64) : Bool :=
  let maxLogDeg := v7MaxLogDegree sys.fri.logBlowup isZk
  decide (0 < maxLogDeg) &&
    decide (sys.maxLogDegree == maxLogDeg) &&
    (!isZk || decide (minLogDegree ≤ maxLogDeg)) &&
    sys.circuits.all fun c =>
      decide (Nat.log2 c.preprocessedHeight ≤ maxLogDeg) &&
      (!isZk || c.preprocessedHeight == 0 ||
        decide (2 ^ minLogDegree ≤ c.preprocessedHeight))

/-- Protocol `v7` / `v7-zk` QROM-Q1 `pinningOkV7` over `Goldilocks^5`, matching
`Ix.Cert.MultiStark.StarkKey.pinningOkV7` and Rust `crates/aiur/src/trace/stark/v7.rs` 1:1. -/
def pinningOkV7 (isZk : Bool) (sys : System Goldilocks Digest64) : Bool :=
  let listSize := v7ListSize sys.fri.logBlowup
  let pairs := v7Pairs sys.fri.logBlowup
  let maxLogDeg := v7MaxLogDegree sys.fri.logBlowup isZk
  if listSize < 2 || pairs == 0 || maxLogDeg == 0 then false
  else
    let lenBound := max V7_MIN_MESSAGE_LEN (v7MaxLookupLen sys)
    let rowsBudget := min (V7_ROUND_BUDGET / pairs) MAX_BATCH_ROWS
    let maxItems := min (V7_ROUND_BUDGET / (2 * lenBound)) (Goldilocks.order - 1)
    let lookupRowsBudget := maxItems - V7_FIXED_ITEMS
    let rowItemBound := V7_FIXED_ITEMS + lookupRowsBudget
    let constraintBound := sys.circuits.foldl (fun acc c => max acc c.constraintCount) 0
    let nMax := 2 ^ maxLogDeg
    let zb := sys.circuits.foldl (fun acc c => max acc (zetaDegreeV7 isZk c nMax)) 0
    let cb :=
      if isZk then 8 * (sys.circuits.size + 1) * 2 ^ (maxLogDeg + 1 + sys.fri.logBlowup)
      else 8 * sys.circuits.size * 2 ^ (maxLogDeg + sys.fri.logBlowup)
    let boundsMax :=
      max (max (max sys.circuits.size maxLogDeg) (max V7_ADMISSION_SHARDS 1))
        (max (2 * MAX_CLOSURE_PAIRS) lenBound)
    decide (0 < lookupRowsBudget) &&
    decide (listSize * (constraintBound - 1) ≤ V7_ROUND_BUDGET) &&
    decide (listSize * zb + cb ≤ V7_ROUND_BUDGET) &&
    decide (pairs * rowsBudget ≤ V7_ROUND_BUDGET) &&
    decide (2 * rowItemBound ≤ V7_ROUND_BUDGET) &&
    decide (2 * rowItemBound * lenBound ≤ V7_ROUND_BUDGET) &&
    decide (rowItemBound < Goldilocks.order) &&
    decide (boundsMax < Goldilocks.order)

structure DecodedV7Key where
  sys : System Goldilocks Digest64
  vkDigest64 : Digest64
  seed : ByteArray

/-- Strict contractive `CDHZ25` 128-bit PQ floor over `FriParams` + `capHeight`,
matching `Ix.Cert.V7.meetsCdhz25Floor` and Rust `check_cdhz25_params` 100%
(rejects retired binary `maxLogArity = 1` fail-closed). -/
def meetsCdhz25FloorFri (capHeight : Nat) (fri : FriParams) : Bool :=
  capHeight == 0 &&
  fri.commitPowBits == 0 &&
  fri.queryPowBits == 28 &&
  ((fri.logBlowup == 3 && (fri.maxLogArity == 3 || fri.maxLogArity == 4) &&
      fri.logFinalPolyLen == 8 && fri.numQueries ≥ 187) ||
   (fri.logBlowup == 4 && (fri.maxLogArity == 3 || fri.maxLogArity == 4) &&
      fri.logFinalPolyLen == 8 && fri.numQueries ≥ 142) ||
   (fri.logBlowup == 4 && fri.maxLogArity == 3 &&
      fri.logFinalPolyLen == 8 && fri.numQueries == 136))

/-- Decode and fully validate a transparent Protocol `v7` (layout `8`) verifying key under
an explicit `V7RomPolicy`. -/
private def decodeV7KeyReader (policy : V7RomPolicy) (digest : ByteArray → Digest64) :
    Decoder DecodedV7Key := do
    let version ← u16; ensure (version == 8)
    let extDeg ← u16; ensure (extDeg == 5)
    let batching ← u16; ensure (batching == 1)
    let vkDigest64 ← digest64Dec
    let logBlowup ← u16
    let capHeight ← u16
    let logFinalPolyLen ← u16
    let maxLogArity ← u16
    let numQueries ← u16
    let commitPowBits ← u16
    let queryPowBits ← u16
    let pinning ← u16
    let fri : FriParams := {
      logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits
    }
    let maxLogDeg := v7MaxLogDegree logBlowup false
    ensure (capHeight == 0 && pinning == 1 && maxLogDeg > 0
      && commitPowBits ≤ maxPowBits && queryPowBits ≤ maxPowBits
      && meetsCdhz25FloorFri capHeight fri)
    let n ← u16
    ensure (n > 0)
    let circuits ← many keyCircuit n
    let prepCommit ← keyCommit64Dec
    let prepIndices ← many prepIndex n
    match circuits.mapM (validateV7Circuit logBlowup false) with
    | none => fail
    | some userMax =>
      let computed := digest (v7VkDigestPreimage circuits userMax)
      ensure (computed == vkDigest64 && trailer64Ok circuits prepCommit prepIndices)
      let sys : System Goldilocks Digest64 := {
        circuits := circuits.map v7KeyCircuitToCircuit
        preprocessedCommit := prepCommit
        preprocessedIndices := prepIndices
        fri := fri
        maxLogDegree := maxLogDeg
      }
      ensure (Admissible.fixedOk sys
        && admissibleHeightOkV7 false 0 sys
        && pinningOkV7 false sys
        && !policy.hasForbiddenMemseg sys.circuits)
      let seedBytes : ByteArray :=
        "multi-stark/v7".toUTF8 ++
          ⟨(encU8 1 ++ encU64 5 ++ encU8 1 ++ encU64 3 ++ encU8 1
            ++ encU64 logBlowup ++ encU64 capHeight ++ encU64 logFinalPolyLen
            ++ encU64 maxLogArity ++ encU64 numQueries ++ encU64 commitPowBits
            ++ encU64 queryPowBits).toArray⟩
      pure ⟨sys, vkDigest64, seedBytes⟩

def decodeV7KeyWith (policy : V7RomPolicy) (bytes : ByteArray) : Option DecodedV7Key :=
  run (decodeV7KeyReader policy Blake2bDomain.v7VerifyingKey.hashBytes) bytes

def decodeV7Key (bytes : ByteArray) : Option DecodedV7Key :=
  decodeV7KeyWith defaultV7RomPolicy bytes

structure DecodedV7ZkKey where
  sys : System Goldilocks Digest64
  hidingParams : HidingParams
  vkDigest64 : Digest64
  seed : ByteArray

/-- Minimum admissible trace log-height blinding lower bound for Protocol `v7-zk` (`extDegree = 5`),
matching `Cryptix.CertiFRI.Stark.minZkLogDegree numQueries 5 maxLogArity` and Rust
`multi_stark::p3_adapter::zk::min_zk_log_degree(numQueries, 5, maxLogArity)`:
enforces `minLogDegree ≤ 31` and `numQueries * 2 ^ max maxLogArity 1 + 2 * 5 ≤ 2 ^ minLogDegree`
(giving floor `12` at `q = 187, mla = 4`, rejecting `0..11` fail-closed). -/
def v7ZkMinLogDegreeOk (numQueries maxLogArity minLogDegree : Nat) : Bool :=
  let effLogArity := max maxLogArity 1
  let reqRows := numQueries * (1 <<< effLogArity) + 2 * 5
  decide (minLogDegree ≤ 31) && decide (reqRows ≤ (1 <<< minLogDegree))

/-- Decode and fully validate a hiding Protocol `v7-zk` (layout `9`) verifying key under
an explicit `V7RomPolicy`. -/
private def decodeV7ZkKeyReader (policy : V7RomPolicy) (digest : ByteArray → Digest64) :
    Decoder DecodedV7ZkKey := do
    let version ← u16; ensure (version == 9)
    let extDeg ← u16; ensure (extDeg == 5)
    let batching ← u16; ensure (batching == 1)
    let vkDigest64 ← digest64Dec
    let logBlowup ← u16
    let capHeight ← u16
    let logFinalPolyLen ← u16
    let maxLogArity ← u16
    let numQueries ← u16
    let commitPowBits ← u16
    let queryPowBits ← u16
    let pinning ← u16
    let fixedOuterShape ← u16
    let randomizerWidth ← u16
    let minLogDegree ← u16
    let fri : FriParams := {
      logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits
    }
    let maxLogDeg := v7MaxLogDegree logBlowup true
    ensure (capHeight == 0 && pinning == 1 && fixedOuterShape == 1
      && 8 ≤ randomizerWidth && maxLogDeg > 0
      && minLogDegree ≤ maxLogDeg
      && commitPowBits ≤ maxPowBits && queryPowBits ≤ maxPowBits
      && meetsCdhz25FloorFri capHeight fri
      && v7ZkMinLogDegreeOk numQueries maxLogArity minLogDegree)
    let n ← u16
    ensure (n > 0)
    let circuits ← many keyCircuit n
    let prepCommit ← keyCommit64Dec
    let prepIndices ← many prepIndex n
    match circuits.mapM (validateV7Circuit logBlowup true) with
    | none => fail
    | some userMax =>
      let computed := digest (v7VkDigestPreimage circuits userMax)
      ensure (computed == vkDigest64 && trailer64Ok circuits prepCommit prepIndices)
      let sys : System Goldilocks Digest64 := {
        circuits := circuits.map v7KeyCircuitToCircuit
        preprocessedCommit := prepCommit
        preprocessedIndices := prepIndices
        fri := fri
        maxLogDegree := maxLogDeg
      }
      ensure (Admissible.fixedOk sys
        && admissibleHeightOkV7 true minLogDegree sys
        && pinningOkV7 true sys
        && !policy.hasForbiddenMemseg sys.circuits)
      let hidingParams : HidingParams := {
        randomizerWidth := randomizerWidth
        minLogDegree := minLogDegree
        maxLogQuotientDomain := twoAdicity
      }
      let seedBytes : ByteArray :=
        "multi-stark/v7-zk".toUTF8 ++
          ⟨(encU8 1 ++ encU64 5 ++ encU8 1 ++ encU64 3 ++ encU8 1 ++ encU8 1
            ++ encU64 logBlowup ++ encU64 capHeight ++ encU64 logFinalPolyLen
            ++ encU64 maxLogArity ++ encU64 numQueries ++ encU64 commitPowBits
            ++ encU64 queryPowBits ++ encU64 randomizerWidth ++ encU64 minLogDegree).toArray⟩
      pure ⟨sys, hidingParams, vkDigest64, seedBytes⟩

def decodeV7ZkKeyWith (policy : V7RomPolicy) (bytes : ByteArray) : Option DecodedV7ZkKey :=
  run (decodeV7ZkKeyReader policy Blake2bDomain.v7ZkVerifyingKey.hashBytes) bytes

def decodeV7ZkKey (bytes : ByteArray) : Option DecodedV7ZkKey :=
  decodeV7ZkKeyWith defaultV7RomPolicy bytes

/-! ## 4. Batch Preamble, Closure Pairs, Row/LogUp Budgets & Linear Tensor-PCS Guards -/

/-- Validate `MEMSEG = 16` closure pairs over `messages` against the key's declared `romWidths`:
even length, `numPairs ≤ min MAX_CLOSURE_PAIRS (shards * romWidths.size)`, pairs of
`(-1, [16, w, a])` and `(+1, [16, w, b])` with `romWidths.contains w`, strict `a < b`, and
strictly ascending `(w, [a, b))` ordering. Rejects ANY non-empty `messages` on a no-ROM VK. -/
def checkClosurePairsV7 (romWidths : Array Nat) (shards : Nat)
    (messages : Array (BatchMessage Goldilocks)) : Bool :=
  if messages.size % 2 != 0 then false
  else
    let numPairs := messages.size / 2
    if numPairs > min MAX_CLOSURE_PAIRS (shards * romWidths.size) then false
    else Id.run do
      let mut prevW : Nat := 0
      let mut prevB : Nat := 0
      let mut hasPrev := false
      for i in [0:numPairs] do
        let some pull := messages[2 * i]? | return false
        let some push := messages[2 * i + 1]? | return false
        if pull.multiplicity.add Goldilocks.one != Goldilocks.zero then return false
        if push.multiplicity != Goldilocks.one then return false
        if pull.args.size != 3 || push.args.size != 3 then return false
        let some pullCh := pull.args[0]? | return false
        let some pushCh := push.args[0]? | return false
        if pullCh.val.toNat != MEMSEG_CHANNEL || pushCh.val.toNat != MEMSEG_CHANNEL then
          return false
        let some pullW := pull.args[1]? | return false
        let some pushW := push.args[1]? | return false
        let w := pullW.val.toNat
        if pushW.val.toNat != w || !romWidths.contains w then return false
        let some pullA := pull.args[2]? | return false
        let some pushB := push.args[2]? | return false
        let a := pullA.val.toNat
        let b := pushB.val.toNat
        if a ≥ b then return false
        if hasPrev then
          if w < prevW then return false
          if w == prevW && a < prevB then return false
        prevW := w
        prevB := b
        hasPrev := true
      return true

/-- Build the conservative opening `ClaimShape` of a shard header and check CertiFRI's
Protocol `v7` / `v7-zk` QROM-Q1 linear tensor-PCS cap:
- `kCol + kOpen ≤ 32` and `logMaxHeight ≤ 32`, and
- `(kCol + kOpen) * 2 ^ logMaxHeight ≤ 2^33` (`lb = 3`) / `2^32` (`lb = 4`). -/
def v7ShardLinearTensorCapOk (isZk : Bool) (randomizerWidth : Nat)
    (sys : System Goldilocks Digest64) (h : ShardHeader Goldilocks Digest64) : Bool :=
  let linearCap := v7LinearTensorCap sys.fri.logBlowup
  if linearCap == 0 then false
  else
    let act := activeIndices h.active
    let n := act.length
    if n == 0 || h.logDegrees.size != n then false
    else
      let extra := if isZk then 1 else 0
      let qColMult := if isZk then 10 else 5
      let minLd := h.logDegrees.foldl min (h.logDegrees.getD 0 0)
      let maxLd := h.logDegrees.foldl max 0
      let s1 := act.zipIdx.map fun (ci, pos) =>
        let c := sys.circuits.getD ci default
        { logDegree := h.logDegrees.getD pos 0 + extra, width := c.mainWidth, numPoints := 3 }
      let s2Base := act.zipIdx.map fun (ci, pos) =>
        let c := sys.circuits.getD ci default
        { logDegree := h.logDegrees.getD pos 0 + extra, width := c.stage2Width, numPoints := 2 }
      let s2 :=
        if isZk && n > 1 then
          s2Base ++ [{ logDegree := minLd + extra, width := (n - 1) * 5, numPoints := 1 }]
        else s2Base
      let qBase := act.zipIdx.map fun (ci, pos) =>
        let c := sys.circuits.getD ci default
        let qd := if isZk then c.zkQuotientDegree else c.quotientDegree
        { logDegree := h.logDegrees.getD pos 0 + extra, width := qd * qColMult, numPoints := 1 }
      let q :=
        if isZk then
          qBase ++ [{ logDegree := maxLd + extra, width := randomizerWidth, numPoints := 1 }]
        else qBase
      let base : ClaimShape := [s1, s2, q]
      let shape := match sys.preprocessedCommit with
        | none => base
        | some _ =>
          let prep := (List.range sys.circuits.size).filterMap fun ci =>
            if (sys.preprocessedIndices.getD ci none).isNone then none
            else
              let c := sys.circuits.getD ci default
              match act.idxOf? ci with
              | some pos =>
                some { logDegree := h.logDegrees.getD pos 0 + extra,
                       width := c.preprocessedWidth, numPoints := 3 }
              | none =>
                some { logDegree := Nat.log2 c.preprocessedHeight + extra,
                       width := c.preprocessedWidth, numPoints := 1 }
          base ++ [prep]
      let kCol := Fri.tensorNumChallenges (Fri.maxWidth shape)
      let kOpen := Fri.tensorNumChallenges (Fri.maxOpeningsPerHeight sys.fri.logBlowup shape)
      let lmh := Fri.logMaxHeight sys.fri.logBlowup shape
      decide (kCol + kOpen ≤ 32) &&
        decide (lmh ≤ 32) &&
        decide ((kCol + kOpen) * (1 <<< lmh) ≤ linearCap)

/-- Full Protocol `v7` / `v7-zk` batch-preamble runtime guard matching
`crates/aiur/src/trace/stark/v7.rs::validate_v7_preamble_with_admission`:
- `1 ≤ shards ≤ 4096` and `proofs.size == shards`,
- `!hasForbiddenMemseg` and `shards == 1 || !hasUnsegmentedRom`,
- `Admissible.fixedActiveOk` on every shard header,
- `checkClosurePairsV7` over `preamble.messages` using `policy.romWidths`,
- per-shard `minLogDeg ≤ ld ≤ v7MaxLogDegree`, preprocessed height match,
- weighted `MAX_BATCH_ROWS = 2^39`, `V7_ROUND_BUDGET` row/lookup-row/rectangular item-len caps
  (`headers.size * max 1 maxShardClaims + messages.size + unweightedLookupRows`),
- LogUp `< Goldilocks.order` caps, and per-shard linear tensor cap. -/
def v7BatchPreambleOkWith {P : Type} (policy : V7RomPolicy) (isZk : Bool)
    (minLogDegree randomizerWidth : Nat) (sys : System Goldilocks Digest64)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) : Bool :=
  let pre := pb.batch.preamble
  let headers := pre.headers
  let messages := pre.messages
  let shards := headers.size
  let maxLogDeg := v7MaxLogDegree sys.fri.logBlowup isZk
  let pairs := v7Pairs sys.fri.logBlowup
  if shards == 0 || shards > V7_MAX_BATCH_SHARDS || pb.batch.proofs.size != shards then false
  else if maxLogDeg == 0 || pairs == 0 then false
  else if policy.hasForbiddenMemseg sys.circuits then false
  else if shards != 1 && policy.hasUnsegmentedRom sys.circuits then false
  else if !Admissible.fixedActiveOk sys pre then false
  else if !checkClosurePairsV7 (policy.romWidths sys.circuits) shards messages then false
  else Id.run do
    let totalClaims := headers.foldl (fun acc h => acc + h.claims.size) 0
    let mut fieldLookupBudget := totalClaims + messages.size
    if fieldLookupBudget ≥ Goldilocks.order then return false
    let mut weightedRows : Nat := 0
    let mut unweightedRows : Nat := 0
    let mut unweightedLookupRows : Nat := 0
    for h in headers do
      if h.active.size != sys.circuits.size then return false
      let act := activeIndices h.active
      if act.isEmpty || h.logDegrees.size != act.length then return false
      for (ci, pos) in act.zipIdx do
        let ld := h.logDegrees.getD pos 0
        if ld < minLogDegree || ld > maxLogDeg then return false
        let c := sys.circuits.getD ci default
        let height := 1 <<< ld
        if c.preprocessedHeight != 0 && c.preprocessedHeight != height then return false
        let w := max 1 (policy.circuitRowWeight c)
        weightedRows := weightedRows + height * w
        if weightedRows > MAX_BATCH_ROWS then return false
        unweightedRows := unweightedRows + height
        unweightedLookupRows := unweightedLookupRows + height * c.graph.lookups.size
        fieldLookupBudget := fieldLookupBudget + height * max c.graph.lookups.size 1
        if fieldLookupBudget ≥ Goldilocks.order then return false
      if !v7ShardLinearTensorCapOk isZk randomizerWidth sys h then return false
    let rowsCap := min (V7_ROUND_BUDGET / pairs) MAX_BATCH_ROWS
    let lenKey := max V7_MIN_MESSAGE_LEN (v7MaxLookupLen sys)
    let maxItems := min (V7_ROUND_BUDGET / (2 * lenKey)) (Goldilocks.order - 1)
    let lookupRowsCap := maxItems - V7_FIXED_ITEMS
    if lookupRowsCap == 0 || unweightedRows > rowsCap || unweightedLookupRows > lookupRowsCap then
      return false
    let maxShardClaims := headers.foldl (fun acc h => max acc h.claims.size) 0
    let maxClaimLen := headers.foldl (fun acc h =>
      h.claims.foldl (fun a cl => max a cl.size) acc) 0
    let maxLen := max lenKey maxClaimLen
    let rectItems := headers.size * max 1 maxShardClaims + messages.size + unweightedLookupRows
    if rectItems ≥ Goldilocks.order then return false
    if 2 * rectItems * maxLen > V7_ROUND_BUDGET then return false
    return true

/-! ## 5. Pinned Batch Verification (`v7` Transparent & `v7-zk` Hiding) -/

private def v7BatchInit (hashes : BatchHashes) (seed : ByteArray) (vkDigest64 : Digest64)
    (absDom sqzDom : Blake2bDomain) : V7ChState :=
  let init0 : V7ChState := { inner := hashes.init seed absDom sqzDom, ok := true }
  (v7Challenger hashes).observeAll init0 [observeNat 5, observeNat 1, observeNat 3, .digest vkDigest64]

private def openingClaimsPinnedZk
    (sys : System Goldilocks Digest64)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64
      v7ZkInputMmcs.MultiProof v7ZkFriMmcs.MultiProof)
    (zeta z0 : GoldilocksExt5) (pins : Array (Array GoldilocksExt5)) :
    Array (CommitmentOpening GoldilocksExt5 Digest64) :=
  let act := activeIndices proof.active
  let n := act.length
  let twoPoints (k : Nat) : List GoldilocksExt5 := [zeta, nextPoint (F := Goldilocks) k zeta]
  let threePoints (k : Nat) : List GoldilocksExt5 := [zeta, nextPoint (F := Goldilocks) k zeta, z0]
  let fixedPins (ci pos : Nat) : Array GoldilocksExt5 :=
    (pins.getD pos #[]).extract 0 (pinnedFixedWidth sys ci)
  let mainPins (ci pos : Nat) : Array GoldilocksExt5 :=
    (pins.getD pos #[]).extract (pinnedFixedWidth sys ci) (pins.getD pos #[]).size
  let traces (opened : Array (Array (Array GoldilocksExt5)))
      (points : Nat → List GoldilocksExt5) : Array (MatrixOpening GoldilocksExt5) :=
    (act.zipIdx.map fun (_, pos) =>
      let k := proof.logDegrees.getD pos 0
      matrixOpening (k + 1) (points k) (opened.getD pos #[])).toArray
  let stage1 : Array (MatrixOpening GoldilocksExt5) :=
    (act.zipIdx.map fun (ci, pos) =>
      let k := proof.logDegrees.getD pos 0
      matrixOpening (k + 1) (threePoints k)
        ((proof.stage1Opened.getD pos #[]).push (mainPins ci pos))).toArray
  let fixed : Array (MatrixOpening GoldilocksExt5) :=
    ((List.range sys.circuits.size).filterMap fun ci =>
      if (sys.preprocessedIndices.getD ci none).isNone then none
      else
        let rows := preprocessedRows sys proof ci
        match act.idxOf? ci with
        | some pos =>
          let k := proof.logDegrees.getD pos 0
          some (matrixOpening (k + 1) (threePoints k) (rows.push (fixedPins ci pos)))
        | none =>
          some (matrixOpening (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight + 1)
            [zeta] rows)).toArray
  let mask : Array (MatrixOpening GoldilocksExt5) :=
    if usesAccMask n then
      #[matrixOpening (minLogTraceHeight proof + 1) [zeta] (proof.stage2Opened.getD n #[])]
    else #[]
  let randomizer : Array (MatrixOpening GoldilocksExt5) :=
    #[matrixOpening (maxLogTraceHeight proof + 1) [zeta] (proof.quotientOpened.getD n #[])]
  #[{ commitment := proof.stage1Commit, matrices := stage1 },
    { commitment := proof.stage2Commit, matrices := traces proof.stage2Opened twoPoints ++ mask },
    { commitment := proof.quotientCommit,
      matrices := traces proof.quotientOpened (fun _ => [zeta]) ++ randomizer }]
    ++ match sys.preprocessedCommit with
      | some c => #[{ commitment := c, matrices := fixed }]
      | none => #[]

private def pinningPointOkZk (logBlowup : Nat)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64
      v7ZkInputMmcs.MultiProof v7ZkFriMmcs.MultiProof)
    (z0 : GoldilocksExt5) : Bool :=
  let unshifted := z0 * ExtensionOps.embed (TwoAdicOps.cosetShift (F := Goldilocks))⁻¹
  !(z0 == 0)
    && (List.range (activeIndices proof.active).length).all fun pos =>
      let k := proof.logDegrees.getD pos 0
      !(fieldPowTwo z0 k == 1) && !(fieldPowTwo unshifted (k + 1 + logBlowup) == 1)

private def verifyBatchPinnedZk (hashes : BatchHashes) (multiArity : Bool) (hp : HidingParams)
    (init : V7ChState) (sys : System Goldilocks Digest64)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
      v7ZkInputMmcs.MultiProof v7ZkFriMmcs.MultiProof) : Bool :=
  let chal := v7Challenger hashes
  let input := hidingMmcs (prunedMmcs hashes.zkBase)
  let fri := hidingMmcs (prunedMmcs hashes.zkExt)
  let batch := pb.batch
  let headers := batch.preamble.headers
  headers.size != 0
    && headers.size == batch.proofs.size
    && pinsOk sys batch.preamble pb.pinned
    &&
      let z0 := chal.sampleExt
        (chal.observeAll init (batchFirstMessage sys batch.preamble))
      let lc := lookupChallenges chal
        (chal.observeAll z0.2 (pinnedMessage pb.pinned))
      z0.2.ok && lc.2.2.ok &&
        let messages := messagesAccumulator lc.1 lc.2.1
          (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
        messages.1
          && (headers.toList.zip batch.proofs.toList).zipIdx.all (fun (pair, shard) =>
            let header := pair.1
            let proof := pair.2
            let pins := pb.pinned.getD shard #[]
            shapeOkZk hp sys proof
              && header.active == proof.active
              && header.stage1Commit == proof.stage1Commit
              && header.logDegrees == proof.logDegrees
              &&
                let acc := claimsAccumulator lc.1 lc.2.1 header.claims
                acc.1 &&
                  let ch := mainChallenges chal
                    (chal.observe lc.2.2 (observeNat shard)) proof
                  let claims := openingClaimsPinnedZk sys proof ch.zeta z0.1 pins
                  -- Spell out the wire type so both the deployed and the oracle
                  -- hashers share the same decoded proof without unfolding MMCS.
                  let opening : FriProof Goldilocks GoldilocksExt5 Digest64
                      (HidingMultiProof Salt64 (PrunedPaths Digest64))
                      (HidingMultiProof Salt64 (PrunedPaths Digest64)) := proof.openingProof
                  ch.state.ok
                    && zetaOkZk sys proof ch.zeta
                    && pinningPointOkZk sys.fri.logBlowup proof z0.1
                    && tensorCapOk sys.fri (claimShape claims)
                    && (if multiArity then
                          verifyClaimsFromTensorMultiArity input fri
                            chal ch.state sys.fri claims opening
                        else
                          verifyClaimsFromTensor input fri
                            chal ch.state sys.fri claims opening)
                    && constraintsOkZk sys proof lc.1 lc.2.1 acc.2 ch.alpha ch.zeta)
          && batch.proofs.foldl (fun total proof => total + residual proof) messages.2 == 0

private def v7BatchClaims {P : Type}
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) :
    Array (Array Goldilocks) :=
  pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[]

private def v7PowWitnessesCanonical {P : Type} (fri : FriParams)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) : Bool :=
  pb.batch.proofs.all fun p =>
    (fri.commitPowBits != 0 || p.openingProof.commitPowWitnesses.all (· == 0))
      && (fri.queryPowBits != 0 || p.openingProof.queryPowWitness == 0)

/-- Decode a raw transparent Protocol `v7` `PinnedBatchProof` from bytes (enforcing
`MAX_PROOF_BYTES` before decoding). -/
def decodeV7ProofBytes (proofBytes : ByteArray) :
    Option (PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
      v7InputMmcs.MultiProof v7FriMmcs.MultiProof) :=
  if proofBytes.size > MAX_PROOF_BYTES then none
  else run (pinnedBatch64With prunedPaths64Dec) proofBytes

/-- Decode a raw hiding Protocol `v7-zk` `PinnedBatchProof` from bytes (enforcing
`MAX_PROOF_BYTES` before decoding). -/
def decodeV7ZkProofBytes (proofBytes : ByteArray) :
    Option (PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
      v7ZkInputMmcs.MultiProof v7ZkFriMmcs.MultiProof) :=
  if proofBytes.size > MAX_PROOF_BYTES then none
  else run (pinnedBatch64With hidingPaths64Dec) proofBytes

private def verifyProtocolV7DecodedWith (hashes : BatchHashes) (policy : V7RomPolicy)
    (k : DecodedV7Key) (expected : Array (Array Goldilocks)) (proofBytes : ByteArray) : Bool :=
  -- The pruned wire is independent of the row hasher.
  match (decodeV7ProofBytes proofBytes : Option (PinnedBatchProof Goldilocks GoldilocksExt5
      Digest64 (PrunedPaths Digest64) (PrunedPaths Digest64))) with
  | some pb =>
    let multiArity := decide (1 < k.sys.fri.maxLogArity)
    let init := v7BatchInit hashes k.seed k.vkDigest64
      .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch
    v7BatchPreambleOkWith policy false 0 0 k.sys pb
      && decide (v7BatchClaims pb = expected)
      && v7PowWitnessesCanonical k.sys.fri pb
      && verifyBatchPinned multiArity (prunedMmcs hashes.base) (prunedMmcs hashes.ext)
        (v7Challenger hashes) init k.sys pb
  | none => false

private def verifyProtocolV7ZkDecodedWith (hashes : BatchHashes) (policy : V7RomPolicy)
    (k : DecodedV7ZkKey) (expected : Array (Array Goldilocks)) (proofBytes : ByteArray) : Bool :=
  match decodeV7ZkProofBytes proofBytes with
  | some pb =>
    let multiArity := decide (1 < k.sys.fri.maxLogArity)
    let init := v7BatchInit hashes k.seed k.vkDigest64
      .v7ZkTranscriptAbsorbBatch .v7ZkTranscriptSqueezeBatch
    v7BatchPreambleOkWith policy true k.hidingParams.minLogDegree k.hidingParams.randomizerWidth
        k.sys pb
      && decide (v7BatchClaims pb = expected)
      && v7PowWitnessesCanonical k.sys.fri pb
      && verifyBatchPinnedZk hashes multiArity k.hidingParams init k.sys pb
  | none => false

/-- Pure-Lean verification of raw transparent Protocol `v7` (`F9 00`) batch-proof bytes
under an explicit `V7RomPolicy`. Enforces `MAX_PROOF_BYTES` before decoding, full key
admission (`decodeV7KeyWith`), `v7BatchPreambleOkWith`, and `verifyBatchPinned`. -/
def verifyProtocolV7BytesWith (policy : V7RomPolicy)
    (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  if proofBytes.size > MAX_PROOF_BYTES then false
  else
    match decodeV7KeyWith policy vkBytes, decodeClaims claimsBytes with
    | some k, some expected => verifyProtocolV7DecodedWith productionHashes policy k expected proofBytes
    | _, _ => false

/-- Pure-Lean verification of raw hiding Protocol `v7-zk` (`F9 02`) batch-proof bytes
under an explicit `V7RomPolicy`. Enforces `MAX_PROOF_BYTES` before decoding, full ZK key
admission (`decodeV7ZkKeyWith`), `v7BatchPreambleOkWith`, and `verifyBatchPinnedZk`. -/
def verifyProtocolV7ZkBytesWith (policy : V7RomPolicy)
    (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  if proofBytes.size > MAX_PROOF_BYTES then false
  else
    match decodeV7ZkKeyWith policy vkBytes, decodeClaims claimsBytes with
    | some k, some expected => verifyProtocolV7ZkDecodedWith productionHashes policy k expected proofBytes
    | _, _ => false

/-- Recover public rows using the exact bounded body decoder and shard order
used by verification. The envelope header is excluded. -/
def bodyClaims (zk : Bool) (body : ByteArray) : Option (Array (Array Goldilocks)) :=
  if zk then (decodeV7ZkProofBytes body).map v7BatchClaims
  else (decodeV7ProofBytes body).map v7BatchClaims

theorem verifyProtocolV7BytesWith_claims (policy : V7RomPolicy) {vk wire body : ByteArray}
    (ok : verifyProtocolV7BytesWith policy vk wire body = true) :
    ∃ rows, decodeClaims wire = some rows ∧ bodyClaims false body = some rows := by
  unfold verifyProtocolV7BytesWith at ok
  split at ok
  · cases ok
  split at ok
  · rename_i k expected hk hc
    unfold verifyProtocolV7DecodedWith at ok
    split at ok
    · rename_i pb hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      refine ⟨expected, hc, ?_⟩
      simp only [bodyClaims, Bool.false_eq_true, ↓reduceIte, hp]
      exact congrArg some ok.1.1.2
    · cases ok
  · cases ok

theorem verifyProtocolV7ZkBytesWith_claims (policy : V7RomPolicy) {vk wire body : ByteArray}
    (ok : verifyProtocolV7ZkBytesWith policy vk wire body = true) :
    ∃ rows, decodeClaims wire = some rows ∧ bodyClaims true body = some rows := by
  unfold verifyProtocolV7ZkBytesWith at ok
  split at ok
  · cases ok
  split at ok
  · rename_i k expected hk hc
    unfold verifyProtocolV7ZkDecodedWith at ok
    split at ok
    · rename_i pb hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      refine ⟨expected, hc, ?_⟩
      simp only [bodyClaims, ↓reduceIte, hp]
      exact congrArg some ok.1.1.2
    · cases ok
  · cases ok

def verifyProtocolV7Bytes (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  verifyProtocolV7BytesWith defaultV7RomPolicy vkBytes claimsBytes proofBytes

def verifyProtocolV7ZkBytes (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  verifyProtocolV7ZkBytesWith defaultV7RomPolicy vkBytes claimsBytes proofBytes

/-- Canonical framed `BLAKE2b-512("ix/v7/claim/dig\0", encodeClaims claims)` 64-byte claim digest
(`u64le(claims.size) || concat_{row} (u64le(row.size) || concat_{v} u64le(v))`),
matching `Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64` and Rust
`v7_wire::v7_claim_digest_64_from_claims` bit-for-bit. -/
def v7ClaimDigest64 (claims : Array (Array Goldilocks)) : ByteArray :=
  (Blake2bDomain.v7Claim.hashBytes (encodeClaims claims)).toBytes

/-- Compute the canonical 64-byte claim digest directly from bincode-encoded `claimsBytes`. -/
def v7ClaimDigest64OfBytes (claimsBytes : ByteArray) : Except String ByteArray :=
  match decodeClaims claimsBytes with
  | some expected => .ok (v7ClaimDigest64 expected)
  | none => .error "invalid bincode claims bytes"

/-- Compute the Option 1A `Hop 3` authenticated verifying-key digest (`DOM_V7_VK_AUTH`,
`"ix/v7/vk/auth\0\0\0"`) directly from dense layout-8 Pure Protocol `v7` verifying-key bytes. -/
private def vkAuthUsing (decode : ByteArray → Option DecodedV7Key)
    (digest : ByteArray → Digest64) (vkBytes : ByteArray) : Except String Digest64 := do
  let some decoded := decode vkBytes
    | throw "invalid or off-floor Pure Protocol v7 layout-8 verifying key"
  let sys := decoded.sys
  let preimageBytes : List UInt8 :=
    decoded.vkDigest64.toBytes.data.toList ++
    encU8 1 ++
    encU64 0 ++
    encU64 sys.fri.logBlowup ++
    encU64 sys.fri.logFinalPolyLen ++
    encU64 sys.fri.maxLogArity ++
    encU64 sys.fri.numQueries ++
    encU64 sys.fri.commitPowBits ++
    encU64 sys.fri.queryPowBits ++
    encU64 sys.circuits.size ++
    (sys.circuits.toList.zipIdx.flatMap fun (c, i) =>
      let prepIdx := match sys.preprocessedIndices.getD i none with
        | some idx => idx
        | none     => 0xFFFF
      encU64 c.preprocessedHeight ++ encU64 prepIdx ++ encU64 v7NumPublics) ++
    (match sys.preprocessedCommit with
     | none    => encU8 0
     | some pc => encU8 1 ++ pc.toBytes.data.toList)
  pure (digest ⟨preimageBytes.toArray⟩)

def v7VkAuthDigest64OfKeyBytesWith (policy : V7RomPolicy) (vkBytes : ByteArray) :
    Except String Digest64 :=
  vkAuthUsing (decodeV7KeyWith policy) Blake2bDomain.v7VkAuth.hashBytes vkBytes

/-- Check a 141-byte `F9 00 00 06` (`zk = false`) or `F9 02 00 06` (`zk = true`) wire
envelope header and verify its full STARK proof body purely in Lean under `policy`. Rejects
retired Protocol `v6` wire envelopes (`IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06`,
`extDegree = 3`), legacy `mla = 1`, sub-floor `CDHZ25` parameters, and oversized payloads
(`> 141 + MAX_PROOF_BYTES`) fail-closed, binding `hdr.shrinkerVkDigest64`,
`hdr.claimDigest64`, and `hdr.params` strictly to `(vkBytes, claimsBytes)`. -/
private def verifyEnvelopeUsing (hashes : BatchHashes) (policy : V7RomPolicy)
    (readKey : ByteArray → Option DecodedV7Key) (readZkKey : ByteArray → Option DecodedV7ZkKey)
    (claimDigest : Array (Array Goldilocks) → ByteArray) (expectZk : Bool)
    (vkBytes claimsBytes envelope : ByteArray) : Except String Unit := do
  if envelope.extract 0 9 == "IXSTARK6\x00".toUTF8 then
    throw "Protocol v6 (IXSTARK6) was retired in Ix 0.6.0; use Pure v7 (F9 00 / F9 02) + CertiWHIR"
  if envelope.extract 0 8 == "IXAIUR2\x00".toUTF8 || envelope.extract 0 8 == "IXAGGR2\x00".toUTF8 then
    throw "Protocol v6 (IXAIUR2/IXAGGR2) was retired in Ix 0.6.0; use Pure v7 (F9 00 / F9 02)"
  if envelope.extract 0 4 == ByteArray.mk #[0xF8, 0x00, 0x00, 0x06] then
    throw "Protocol v6 (F8) wire format was retired in Ix 0.6.0; use Pure v7 (F9 00 / F9 02)"
  if envelope.size < 141 then
    throw s!"v7 envelope truncated ({envelope.size} < 141)"
  if envelope.size > 141 + MAX_PROOF_BYTES then
    throw s!"v7 envelope exceeds MAX_PROOF_BYTES ({envelope.size} > {141 + MAX_PROOF_BYTES})"
  let b0 := envelope.get! 0
  let b1 := envelope.get! 1
  let b2 := envelope.get! 2
  let b3 := envelope.get! 3
  let expectedTag1 : UInt8 := if expectZk then 0x02 else 0x00
  if b0 != 0xF9 || b1 != expectedTag1 || b2 != 0x00 || b3 != 0x06 then
    throw s!"v7 envelope bad prefix [{b0}, {b1}, {b2}, {b3}]"
  let extDeg := (envelope.get! 4).toNat
  let logBlowup := (envelope.get! 5).toNat
  let numQueries := (envelope.get! 6).toNat + 256 * (envelope.get! 7).toNat
  let queryPowBits := (envelope.get! 8).toNat
  let maxLogArity := (envelope.get! 9).toNat
  let logFinalPolyLen := (envelope.get! 10).toNat
  let flags := envelope.get! 11
  let saltBytes := (envelope.get! 12).toNat
  if extDeg == 3 then
    throw "Protocol v6 (Fp^3) was retired in Ix 0.6.0; Pure v7 requires Fp^5 (extDegree=5)"
  if extDeg != 5 then throw s!"v7 envelope unsupported extDegree {extDeg}"
  if maxLogArity == 1 then
    throw "legacy non-contractive binary folding (mla=1) was retired in Ix 0.6.0; use mla=4, lfp=8 (or mla=3, lfp=8)"
  let hdrFri : FriParams := {
    logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits := 0, queryPowBits
  }
  unless meetsCdhz25FloorFri 0 hdrFri do
    throw s!"v7 envelope FRI parameters (lb={logBlowup}, q={numQueries}, qpow={queryPowBits}, mla={maxLogArity}, lfp={logFinalPolyLen}) fail the CDHZ25 128-bit PQ floor"
  if expectZk && (flags != 1 || saltBytes != 64) then
    throw s!"v7-zk envelope invalid flags={flags} saltBytes={saltBytes}"
  if !expectZk && (flags > 1 || saltBytes != 0) then
    throw s!"v7 envelope invalid flags={flags} saltBytes={saltBytes}"
  let hdrVk := envelope.extract 13 77
  let hdrClaim := envelope.extract 77 141
  let some expected := decodeClaims claimsBytes
    | throw "invalid bincode claims bytes"
  if hdrClaim != claimDigest expected then
    throw "v7 envelope claim_digest_64 mismatch"
  let body := envelope.extract 141 envelope.size
  if expectZk then
    let some k := readZkKey vkBytes
      | throw "invalid dense Protocol v7-zk verifying key (layout 9)"
    if hdrVk != k.vkDigest64.toBytes then
      throw "v7-zk envelope vk_digest_64 mismatch"
    if logBlowup != k.sys.fri.logBlowup || numQueries != k.sys.fri.numQueries
        || queryPowBits != k.sys.fri.queryPowBits
        || maxLogArity != k.sys.fri.maxLogArity
        || logFinalPolyLen != k.sys.fri.logFinalPolyLen
        || k.sys.fri.commitPowBits != 0 then
      throw "v7-zk envelope FRI parameters differ from verifying key"
    unless verifyProtocolV7ZkDecodedWith hashes policy k expected body do
      throw "pure-Lean Protocol v7-zk STARK batch proof verification failed"
  else
    let some k := readKey vkBytes
      | throw "invalid dense Protocol v7 verifying key (layout 8)"
    if hdrVk != k.vkDigest64.toBytes then
      throw "v7 envelope vk_digest_64 mismatch"
    if logBlowup != k.sys.fri.logBlowup || numQueries != k.sys.fri.numQueries
        || queryPowBits != k.sys.fri.queryPowBits
        || maxLogArity != k.sys.fri.maxLogArity
        || logFinalPolyLen != k.sys.fri.logFinalPolyLen
        || k.sys.fri.commitPowBits != 0 then
      throw "v7 envelope FRI parameters differ from verifying key"
    unless verifyProtocolV7DecodedWith hashes policy k expected body do
      throw "pure-Lean Protocol v7 STARK batch proof verification failed"

/-- Production envelope verifier with the transparent or hiding decoder,
framed claim digest and batch hashes selected by the deployed mode. -/
def verifyV7EnvelopeBytesWith (policy : V7RomPolicy) (expectZk : Bool)
    (vkBytes claimsBytes envelope : ByteArray) : Except String Unit :=
  verifyEnvelopeUsing productionHashes policy (decodeV7KeyWith policy) (decodeV7ZkKeyWith policy)
    v7ClaimDigest64 expectZk vkBytes claimsBytes envelope

def verifyV7EnvelopeBytes (expectZk : Bool) (vkBytes claimsBytes envelope : ByteArray) :
    Except String Unit :=
  verifyV7EnvelopeBytesWith defaultV7RomPolicy expectZk vkBytes claimsBytes envelope

end MultiStark.V7.PureVerifierV7
