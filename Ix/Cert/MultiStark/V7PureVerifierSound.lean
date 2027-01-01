import Ix.Cert.MultiStark.V7PureVerifier
import Ix.Cert.V7.Envelope
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinnedInnerMulti
import CryptixProofs.CertiFRI.Exec.Zk.V7ZkFp5Hvzk
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound

/-! # Executed Pure-Lean Protocol `v7` & `v7-zk` Verifier Soundness (`Ix.Cert.MultiStark.V7PureVerifierSound`)

Directly certifies the shipped zero-FFI pure-Lean Protocol `v7` (`F9 00 00 06`) and `v7-zk`
(`F9 02 00 06`) STARK verifier in `Ix.Cert.MultiStark.V7PureVerifier`:

1. **Executed Runtime Guard Extraction (`verifyProtocolV7Bytes_sound_guards`,
   `verifyProtocolV7ZkBytes_sound_guards`):**
   Unpacks EVERY key, preamble, claim-binding, PoW, challenger-health, and STARK check actually
   executed by `V7PureVerifier.verifyProtocolV7Bytes` and `V7PureVerifier.verifyProtocolV7ZkBytes`:
   - `proofBytes.size ≤ MAX_PROOF_BYTES` (`256 MiB`),
   - layout `8` (`v7`) / layout `9` (`v7-zk`, `fixedOuterShape = 1`, `8 ≤ randomizerWidth`,
     `minZkLogDegree ≤ minLogDegree ≤ v7MaxLogDegree`),
   - `meetsCdhz25FloorFri` (`mla ∈ {3, 4}, lfp = 8, cpow = 0, qpow = 28`, `lb=3 q≥187` or
     `lb=4 q≥142` or `lb=4 mla=3 q=136`),
   - `pinningOkV7`, `quotientFitsWithQd`, `constraintsPlainOk`, `lookupsPlainOk`,
     `Admissible.fixedOk`, `admissibleHeightOkV7`, `!ixV7RomPolicy.hasForbiddenMemseg`,
   - `decodeClaims`, `1 ≤ shards ≤ 4096`, `Admissible.fixedActiveOk`, `checkClosurePairsV7`,
     weighted `MAX_BATCH_ROWS = 2^39`, `V7_ROUND_BUDGET` row/lookup-row/rectangular item-len caps
     (`v7BatchPreambleOkWith_rectBudget`),
     LogUp `< Goldilocks.order`, per-shard `v7ShardLinearTensorCapOk`, canonical PoW,
   - `Cryptix.CertiFRI.Stark.verifyBatchPinned true v7InputMmcs v7FriMmcs ... = true` (`v7`), and
     the full unfolded `verifyBatchPinnedZk = true` with `v7Challenger.ok = true` (`v7-zk`).
2. **Envelope Framing & Digest-Binding Soundness (`verifyV7EnvelopeBytes_sound_guards`,
   `verifyV7ZkEnvelopeBytes_sound_guards`):**
   Connects `V7PureVerifier.verifyV7EnvelopeBytes` directly to `Ix.Cert.V7.V7Header.decode`,
   exposing `hdr.shrinkerVkDigest64.toBytes = k.vkDigest64.toBytes`,
   `hdr.claimDigest64.toBytes = v7ClaimDigest64 expected`, FRI parameter parity, and
   `verifyProtocolV7{,Zk}Bytes ... = true`.
3. **Multi-Arity QROM-Q1 128-Bit PQ Composition (`verifyProtocolV7Bytes_qrom128_multi_conditional_uncond`,
   `verifyProtocolV7Bytes_qrom128_multi_conditional`):**
   Discharges ALL five `GoldilocksExt5JohnsonPinnedInnerMulti` numeric bounds (`hC`, `hZ`, `hβ`,
   `hγ`, `hpin`) unconditionally from `pinningOkV7 false k.sys = true` and
   `v7BatchPreambleOkWith_rectBudget` (no `hRectBudget` hypothesis in `_uncond`, including uncapped
   `Admissible.zetaBound ≤ zb`), and dispatches directly across the exact 3 contractive `CDHZ25`
   branches to `qrom_soundness_v7_inner_lb3_multi_128`, `qrom_soundness_v7_inner_lb4_multi_128`,
   and `qrom_soundness_v7_ep1_q136_128`.
4. **Full Protocol `v7-zk` ROM HVZK Composition (Indexed & Shipped Unindexed-Leaf):**
   Composes executed `V7PureVerifier.verifyProtocolV7ZkBytes` directly with BOTH the indexed-leaf
   theorems (`verifyProtocolV7ZkBytes{,_lb3,_lb4_ep1}_hvzk_salt64`) AND the shipped unindexed-leaf
   (`UnindexedSaltedAns`, `RO(payload || salt_64B)`) theorems
   (`verifyProtocolV7ZkBytes_unindexed_hvzk_salt64`,
   `verifyProtocolV7ZkBytes_lb3_unindexed_hvzk_salt64`,
   `verifyProtocolV7ZkBytes_lb4_ep1_unindexed_hvzk_salt64`).

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`; standard axioms
`[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

open private MultiStark.V7.PureVerifierV7.verifyEnvelopeUsing
  from MultiStark.Modules.V7.PureVerifierV7

namespace Ix.Cert.MultiStark.V7PureVerifierSound

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.Wire.Decoder
open Cryptix.CertiFRI.P3.GoldilocksExt5
open Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Zk
open Cryptix.Merkle.Blake2b8Way
open MultiStark.V7.PureVerifierV7

/-! ## 1. Decoder & Loop Extraction Helpers -/

private theorem decoder_runList_bind {α β : Type} {p : Decoder α} {f : α → Decoder β}
    {bs : List UInt8} {r : β}
    (h : Decoder.runList (p >>= f) bs = some r) :
    ∃ a rest, p bs = some (a, rest) ∧ Decoder.runList (f a) rest = some r := by
  change (match (match p bs with | some (a, rest) => f a rest | none => none) with
    | some (a, []) => some a | _ => none) = some r at h
  cases hp : p bs with
  | none => simp [hp] at h
  | some pair =>
    rcases pair with ⟨a, rest⟩
    simp only [hp] at h
    exact ⟨a, rest, rfl, h⟩

private theorem decoder_runList_u16 {β : Type} {f : Nat → Decoder β}
    {bs : List UInt8} {r : β}
    (h : Decoder.runList (u16 >>= f) bs = some r) :
    ∃ a rest, u16 bs = some (a, rest) ∧ Decoder.runList (f a) rest = some r :=
  decoder_runList_bind h

private theorem decoder_runList_many {α β : Type} (d : Decoder α) (n : Nat) {f : Array α → Decoder β}
    {bs : List UInt8} {r : β}
    (h : Decoder.runList (many d n >>= f) bs = some r) :
    ∃ a rest, many d n bs = some (a, rest) ∧ Decoder.runList (f a) rest = some r :=
  decoder_runList_bind h

private def digest64DecPub : Decoder Digest64 := do
  let w0 ← u64; let w1 ← u64; let w2 ← u64; let w3 ← u64
  let w4 ← u64; let w5 ← u64; let w6 ← u64; let w7 ← u64
  pure ⟨UInt64.ofNat w0, UInt64.ofNat w1, UInt64.ofNat w2, UInt64.ofNat w3,
    UInt64.ofNat w4, UInt64.ofNat w5, UInt64.ofNat w6, UInt64.ofNat w7⟩

private def keyCommit64DecPub : Decoder (Option Digest64) := do
  let tag ← u8
  if tag == 0 then pure none
  else if tag == 1 then do
    let n ← u16
    ensure (n == 1)
    let d ← digest64DecPub
    pure (some d)
  else fail

private theorem decoder_runList_digest64 {β : Type} {f : Digest64 → Decoder β}
    {bs : List UInt8} {r : β}
    (h : Decoder.runList (digest64DecPub >>= f) bs = some r) :
    ∃ a rest, digest64DecPub bs = some (a, rest) ∧ Decoder.runList (f a) rest = some r :=
  decoder_runList_bind h

private theorem decoder_runList_keyCommit64 {β : Type} {f : Option Digest64 → Decoder β}
    {bs : List UInt8} {r : β}
    (h : Decoder.runList (keyCommit64DecPub >>= f) bs = some r) :
    ∃ a rest, keyCommit64DecPub bs = some (a, rest) ∧ Decoder.runList (f a) rest = some r :=
  decoder_runList_bind h

private theorem decoder_runList_ensure {β : Type} {b : Bool} {f : Unit → Decoder β}
    {bs : List UInt8} {r : β}
    (h : Decoder.runList (Decoder.ensure b >>= f) bs = some r) :
    b = true ∧ Decoder.runList (f ()) bs = some r := by
  obtain ⟨u, rest, hens, hrest⟩ := decoder_runList_bind h
  unfold Decoder.ensure at hens
  cases hb : b with
  | false => simp [hb] at hens
  | true =>
    cases u
    simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and] at hens
    subst hens
    exact ⟨rfl, hrest⟩

private theorem decoder_runList_pure {α : Type} {a r : α} {bs : List UInt8}
    (h : Decoder.runList (pure a) bs = some r) : a = r ∧ bs = [] := by
  change (match some (a, bs) with | some (x, []) => some x | _ => none) = some r at h
  cases bs with
  | nil =>
    simp only [Option.some.injEq] at h
    exact ⟨h, rfl⟩
  | cons _ _ => cases h

private theorem decoder_runList_fail {α : Type} {bs : List UInt8} {r : α}
    (h : Decoder.runList Decoder.fail bs = some r) : False := by
  unfold Decoder.runList Decoder.fail at h
  cases h

private theorem array_mapM_option_some {α β : Type} {f : α → Option β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = some ys) :
    ∃ hsz : ys.size = xs.size,
      ∀ i (hi : i < xs.size), f (xs[i]'hi) = some (ys[i]'(hsz.symm ▸ hi)) := by
  have hlist : xs.toList.mapM f = some ys.toList := by
    have hmap : (Array.mapM f xs) = (xs.toList.mapM f).map List.toArray := by
      simp [Array.mapM_eq_mapM_toList]
    rw [hmap] at h
    cases hl : xs.toList.mapM f with
    | none => simp [hl] at h
    | some l =>
      simp only [hl, Option.map_some, Option.some.injEq] at h
      subst h
      rfl
  have hgo : ∀ (l : List α) (l' : List β), l.mapM f = some l' →
      ∃ hlen : l'.length = l.length,
        ∀ i (hi : i < l.length), f (l[i]'hi) = some (l'[i]'(hlen.symm ▸ hi)) := by
    intro l
    induction l with
    | nil =>
      intro l' hl
      simp only [List.mapM_nil, pure, Option.some.injEq] at hl
      subst hl
      exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | cons a tl ih =>
      intro l' hl
      simp only [List.mapM_cons, bind] at hl
      cases hfa : f a with
      | none => simp [hfa] at hl
      | some b =>
        simp only [hfa, Option.bind_some] at hl
        cases htl : tl.mapM f with
        | none => simp [htl] at hl
        | some tl' =>
          simp only [htl, Option.bind_some, pure, Option.some.injEq] at hl
          subst hl
          obtain ⟨hlen, hall⟩ := ih tl' htl
          refine ⟨by simp [hlen], fun i hi => ?_⟩
          cases i with
          | zero => simpa using hfa
          | succ j => simpa using hall j (by simpa using hi)
  obtain ⟨hlen, hall⟩ := hgo xs.toList ys.toList hlist
  refine ⟨by simpa using hlen, fun i hi => ?_⟩
  change f (xs.toList[i]'hi) = some (ys.toList[i]'_)
  exact hall i hi

/-- Explicit public characterization of the per-circuit validation checks enforced by
`decodeV7KeyWith` / `decodeV7ZkKeyWith` on each `KeyCircuit`. -/
def v7KeyCircuitValidated (logBlowup : Nat) (isZk : Bool) (c : KeyCircuit) : Prop :=
  0 < c.mainWidth ∧
  (c.preprocessedHeight = 0 → c.preprocessedWidth = 0) ∧
  (c.preprocessedHeight ≠ 0 → 0 < c.preprocessedWidth ∧ (c.preprocessedHeight &&& (c.preprocessedHeight - 1)) = 0) ∧
  c.graph.lookups.size < MAX_CIRCUIT_LOOKUPS ∧
  1 ≤ c.lookupGroupSize ∧ c.lookupGroupSize ≤ maxLookupGroup ∧
  c.lookupPrefixLen ≤ c.graph.nodes.size ∧
  c.contextsOk = true ∧
  c.graph.zeros.all (fun z => decide (z < Admissible.plainPrefixLen c.graph.nodes)) = true ∧
  c.graph.lookups.all (fun l =>
    decide (l.multiplicity < Admissible.plainPrefixLen c.graph.nodes) &&
    l.args.all (fun a => decide (a < Admissible.plainPrefixLen c.graph.nodes))) = true ∧
  let qd := if isZk then (max c.maxConstraintDegree 1).nextPowerOfTwo else c.quotientDegree
  qd ≤ 2 ^ logBlowup ∧ quotientFitsWithQd qd c = true

/-- Convert `FriParams` (with `capHeight = 0`) to `Ix.Cert.V7.V7Params`. -/
def friToV7Params (fri : FriParams) : Ix.Cert.V7.V7Params where
  logBlowup := fri.logBlowup
  numQueries := fri.numQueries
  commitPowBits := fri.commitPowBits
  queryPowBits := fri.queryPowBits
  maxLogArity := fri.maxLogArity
  logFinalPolyLen := fri.logFinalPolyLen
  capHeight := 0

/-- Exact parity between `MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri 0` and
`Ix.Cert.V7.meetsCdhz25Floor`. -/
theorem meetsCdhz25FloorFri_iff_v7Params (fri : FriParams) :
    meetsCdhz25FloorFri 0 fri = Ix.Cert.V7.meetsCdhz25Floor (friToV7Params fri) := rfl

/-- Exact 3-way contractive `CDHZ25` branch classification of `meetsCdhz25FloorFri 0 fri = true`. -/
theorem meetsCdhz25FloorFri_cases {fri : FriParams} (h : meetsCdhz25FloorFri 0 fri = true) :
    fri.commitPowBits = 0 ∧
    fri.queryPowBits = 28 ∧
    fri.logFinalPolyLen = 8 ∧
    (fri.maxLogArity = 3 ∨ fri.maxLogArity = 4) ∧
    1 < fri.maxLogArity ∧
    ((fri.logBlowup = 3 ∧ 187 ≤ fri.numQueries) ∨
     (fri.logBlowup = 4 ∧ 142 ≤ fri.numQueries) ∨
     (fri = v7Ep1Q136MultiFriParams)) := by
  unfold meetsCdhz25FloorFri at h
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hcpow, hqpow⟩, hbranch⟩ := h
  rcases hbranch with (⟨⟨⟨hlb, hmla⟩, hlfp⟩, hq⟩ | ⟨⟨⟨hlb, hmla⟩, hlfp⟩, hq⟩) | ⟨⟨⟨hlb, hmla⟩, hlfp⟩, hq⟩
  · refine ⟨hcpow, hqpow, hlfp, hmla, by rcases hmla with h3 | h4 <;> omega, Or.inl ⟨hlb, hq⟩⟩
  · refine ⟨hcpow, hqpow, hlfp, hmla, by rcases hmla with h3 | h4 <;> omega, Or.inr (Or.inl ⟨hlb, hq⟩)⟩
  · refine ⟨hcpow, hqpow, hlfp, Or.inl hmla, by omega, Or.inr (Or.inr ?_)⟩
    cases fri
    simp only [v7Ep1Q136MultiFriParams] at *
    subst hlb hlfp hmla hq hcpow hqpow
    rfl

/-! ## 2. Executed Key-Decoding Guard Theorems (`decodeV7KeyWith` & `decodeV7ZkKeyWith`) -/

private theorem validateV7Circuit_unpack {logBlowup : Nat} {isZk : Bool} {c : KeyCircuit} {um : Nat}
    (hv :
      (do
        if c.mainWidth == 0 then none
        let h := c.preprocessedHeight
        if h == 0 then
          if c.preprocessedWidth != 0 then none
        else if c.preprocessedWidth == 0 || h &&& (h - 1) != 0 then none
        if !(c.graph.lookups.size < MAX_CIRCUIT_LOOKUPS) then none
        if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ maxLookupGroup) then none
        if !(c.lookupPrefixLen ≤ c.graph.nodes.size) then none
        let degrees ← recomputeDegrees? c.graph.nodes
        if !(let s2w := c.lookupGroups * 5
            c.graph.nodes.all fun nd =>
              match nd with
              | .pub i => decide (i < 20)
              | .var col =>
                let w := match col.source with
                  | .preprocessed => c.preprocessedWidth
                  | .main => c.mainWidth
                  | .stage2 => s2w
                decide (col.index < w)
              | _ => true) then none
        if !c.graph.zeros.all (· < c.graph.nodes.size) then none
        if !c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) then none
        if !c.contextsOk then none
        let plain := Admissible.plainPrefixLen c.graph.nodes
        if !c.graph.zeros.all (fun z => decide (z < plain)) then none
        if !c.graph.lookups.all (fun l =>
            decide (l.multiplicity < plain) && l.args.all (fun a => decide (a < plain))) then none
        let userMax := c.graph.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
        if max userMax (c.lookupDegree degrees) != c.maxConstraintDegree then none
        let qd := if isZk then (max c.maxConstraintDegree 1).nextPowerOfTwo else c.quotientDegree
        if !decide (qd ≤ 2 ^ logBlowup) then none
        if !quotientFitsWithQd qd c then none
        some userMax) = some um) :
    v7KeyCircuitValidated logBlowup isZk c := by
  have hmwPos : 0 < c.mainWidth := by
    by_cases h0 : c.mainWidth = 0
    · simp [h0] at hv
    · omega
  have hmwF : (c.mainWidth == 0) = false := beq_false_of_ne (by omega)
  simp only [hmwF, Bool.false_eq_true, ↓reduceIte] at hv
  have hprepAndRest : (c.preprocessedHeight = 0 → c.preprocessedWidth = 0) ∧
      (c.preprocessedHeight ≠ 0 → 0 < c.preprocessedWidth ∧ (c.preprocessedHeight &&& (c.preprocessedHeight - 1)) = 0) ∧
      (do
        if !(c.graph.lookups.size < MAX_CIRCUIT_LOOKUPS) then none
        if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ maxLookupGroup) then none
        if !(c.lookupPrefixLen ≤ c.graph.nodes.size) then none
        let degrees ← recomputeDegrees? c.graph.nodes
        if !(let s2w := c.lookupGroups * 5
            c.graph.nodes.all fun nd =>
              match nd with
              | .pub i => decide (i < 20)
              | .var col =>
                let w := match col.source with
                  | .preprocessed => c.preprocessedWidth
                  | .main => c.mainWidth
                  | .stage2 => s2w
                decide (col.index < w)
              | _ => true) then none
        if !c.graph.zeros.all (· < c.graph.nodes.size) then none
        if !c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) then none
        if !c.contextsOk then none
        let plain := Admissible.plainPrefixLen c.graph.nodes
        if !c.graph.zeros.all (fun z => decide (z < plain)) then none
        if !c.graph.lookups.all (fun l =>
            decide (l.multiplicity < plain) && l.args.all (fun a => decide (a < plain))) then none
        let userMax := c.graph.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
        if max userMax (c.lookupDegree degrees) != c.maxConstraintDegree then none
        let qd := if isZk then (max c.maxConstraintDegree 1).nextPowerOfTwo else c.quotientDegree
        if !decide (qd ≤ 2 ^ logBlowup) then none
        if !quotientFitsWithQd qd c then none
        some userMax) = some um := by
    by_cases hh0 : c.preprocessedHeight = 0
    · have hh0T : (c.preprocessedHeight == 0) = true := beq_iff_eq.mpr hh0
      simp only [hh0T, ↓reduceIte] at hv
      by_cases hpw0 : c.preprocessedWidth = 0
      · have hpwF : (c.preprocessedWidth != 0) = false := by simp [hpw0]
        simp only [hpwF, Bool.false_eq_true, ↓reduceIte] at hv
        exact ⟨fun _ => hpw0, fun hne => absurd hh0 hne, hv⟩
      · have hpwT : (c.preprocessedWidth != 0) = true := by simp [bne_iff_ne, hpw0]
        simp [hpwT] at hv
    · have hhF : (c.preprocessedHeight == 0) = false := beq_false_of_ne hh0
      simp only [hhF, Bool.false_eq_true, ↓reduceIte] at hv
      by_cases hbad : (c.preprocessedWidth == 0 ||
          (c.preprocessedHeight &&& (c.preprocessedHeight - 1)) != 0) = true
      · simp [hbad] at hv
      · simp only [hbad] at hv
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or] at hbad
        exact ⟨fun h0 => absurd h0 hh0, fun _ => ⟨by omega, Decidable.of_not_not hbad.2⟩, hv⟩
  obtain ⟨hprep0, hprepNe, hv⟩ := hprepAndRest
  have hlkCap : c.graph.lookups.size < MAX_CIRCUIT_LOOKUPS := by
    by_contra hge
    have hT : (!(decide (c.graph.lookups.size < MAX_CIRCUIT_LOOKUPS))) = true := by simp [hge]
    simp [hT] at hv
  have hlkF : (!(decide (c.graph.lookups.size < MAX_CIRCUIT_LOOKUPS))) = false := by simp [hlkCap]
  simp only [hlkF, Bool.false_eq_true, ↓reduceIte] at hv
  have hlg : 1 ≤ c.lookupGroupSize ∧ c.lookupGroupSize ≤ maxLookupGroup := by
    constructor
    · by_contra hbad
      have hT : (!(decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup))) = true := by
        simp [hbad]
      simp [hT] at hv
    · by_contra hbad
      have hT : (!(decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup))) = true := by
        simp [hbad]
      simp [hT] at hv
  have hlgF : (!(decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup))) = false := by
    simp [hlg.1, hlg.2]
  simp only [hlgF, Bool.false_eq_true, ↓reduceIte] at hv
  have hlpre : c.lookupPrefixLen ≤ c.graph.nodes.size := by
    by_contra hbad
    have hT : (!(decide (c.lookupPrefixLen ≤ c.graph.nodes.size))) = true := by simp [hbad]
    simp [hT] at hv
  have hlpreF : (!(decide (c.lookupPrefixLen ≤ c.graph.nodes.size))) = false := by simp [hlpre]
  simp only [hlpreF, Bool.false_eq_true, ↓reduceIte] at hv
  cases hdeg : recomputeDegrees? c.graph.nodes with
  | none => simp [hdeg] at hv
  | some degrees =>
    simp only [hdeg, bind, Option.bind_some] at hv
    by_cases h1 : (!(let s2w := c.lookupGroups * 5
        c.graph.nodes.all fun nd =>
          match nd with
          | .pub i => decide (i < 20)
          | .var col =>
            let w := match col.source with
              | .preprocessed => c.preprocessedWidth
              | .main => c.mainWidth
              | .stage2 => s2w
            decide (col.index < w)
          | _ => true)) = true
    · simp [h1] at hv
    simp only [h1] at hv
    by_cases h2 : (!c.graph.zeros.all (· < c.graph.nodes.size)) = true
    · simp [h2] at hv
    simp only [h2] at hv
    by_cases h3 : (!c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen))) = true
    · simp [h3] at hv
    simp only [h3] at hv
    have hctxT : c.contextsOk = true := by
      cases hc : c.contextsOk
      · simp [hc] at hv
      · rfl
    simp only [hctxT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
    have hzPlainT : c.graph.zeros.all (fun z => decide (z < Admissible.plainPrefixLen c.graph.nodes)) = true := by
      cases hz : c.graph.zeros.all (fun z => decide (z < Admissible.plainPrefixLen c.graph.nodes))
      · simp [hz] at hv
      · rfl
    simp only [hzPlainT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
    have hlkPlainT : c.graph.lookups.all (fun l =>
        decide (l.multiplicity < Admissible.plainPrefixLen c.graph.nodes) &&
        l.args.all (fun a => decide (a < Admissible.plainPrefixLen c.graph.nodes))) = true := by
      cases hl : c.graph.lookups.all (fun l =>
          decide (l.multiplicity < Admissible.plainPrefixLen c.graph.nodes) &&
          l.args.all (fun a => decide (a < Admissible.plainPrefixLen c.graph.nodes)))
      · simp [hl] at hv
      · rfl
    simp only [hlkPlainT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
    by_cases h4 : (max (c.graph.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0)
        (c.lookupDegree degrees) != c.maxConstraintDegree) = true
    · simp only [h4, ↓reduceIte, Option.bind_none] at hv
      cases hv
    simp only [h4] at hv
    have hqdLe : (if isZk then (max c.maxConstraintDegree 1).nextPowerOfTwo else c.quotientDegree) ≤
        2 ^ logBlowup := by
      by_contra hbad
      have hT : (!(decide ((if isZk then (max c.maxConstraintDegree 1).nextPowerOfTwo else c.quotientDegree) ≤
          2 ^ logBlowup))) = true := by simp [hbad]
      simp [hT] at hv
    have hqdLeF : (!(decide ((if isZk then (max c.maxConstraintDegree 1).nextPowerOfTwo else c.quotientDegree) ≤
        2 ^ logBlowup))) = false := by simp [hqdLe]
    simp only [hqdLeF, Bool.false_eq_true, ↓reduceIte] at hv
    have hqdFitsT : quotientFitsWithQd
        (if isZk then (max c.maxConstraintDegree 1).nextPowerOfTwo else c.quotientDegree) c = true := by
      cases hf : quotientFitsWithQd
          (if isZk then (max c.maxConstraintDegree 1).nextPowerOfTwo else c.quotientDegree) c
      · simp [hf] at hv
      · rfl
    exact ⟨hmwPos, hprep0, hprepNe, hlkCap, hlg.1, hlg.2, hlpre, hctxT, hzPlainT, hlkPlainT, hqdLe, hqdFitsT⟩

/-- Extract EVERY key-admission guard enforced by `decodeV7KeyWith policy bytes = some k` (layout `8`). -/
theorem decodeV7KeyWith_sound_guards {policy : V7RomPolicy} {bytes : ByteArray} {k : DecodedV7Key}
    (h : decodeV7KeyWith policy bytes = some k) :
    (∃ rest, u16 bytes.data.toList = some (8, rest)) ∧
    meetsCdhz25FloorFri 0 k.sys.fri = true ∧
    Ix.Cert.V7.meetsCdhz25Floor (friToV7Params k.sys.fri) = true ∧
    k.sys.maxLogDegree = v7MaxLogDegree k.sys.fri.logBlowup false ∧
    0 < k.sys.maxLogDegree ∧
    0 < k.sys.circuits.size ∧
    Admissible.fixedOk k.sys = true ∧
    admissibleHeightOkV7 false 0 k.sys = true ∧
    Admissible.heightOk k.sys = true ∧
    Admissible.mainWidthOk k.sys = true ∧
    Admissible.lookupsPlainOk k.sys = true ∧
    k.sys.admissible = true ∧
    pinningOkV7 false k.sys = true ∧
    policy.hasForbiddenMemseg k.sys.circuits = false ∧
    (∀ c ∈ k.sys.circuits,
      c.graph.zeros.all (fun z => decide (z < Admissible.plainPrefixLen c.graph.nodes)) = true) ∧
    (∃ circuits : Array KeyCircuit,
      ∃ hcsz : circuits.size = k.sys.circuits.size,
      ∀ i (hi : i < circuits.size),
        let kc := circuits[i]'hi
        let sc := k.sys.circuits[i]'(hcsz ▸ hi)
        sc.graph = kc.graph ∧
        sc.mainWidth = kc.mainWidth ∧
        sc.preprocessedWidth = kc.preprocessedWidth ∧
        sc.preprocessedHeight = kc.preprocessedHeight ∧
        sc.lookupGroupSize = kc.lookupGroupSize ∧
        sc.constraintCount = kc.graph.zeros.size + kc.lookupGroups * 5 ∧
        sc.maxConstraintDegree = kc.maxConstraintDegree ∧
        v7KeyCircuitValidated k.sys.fri.logBlowup false kc) := by
  unfold decodeV7KeyWith Decoder.run at h
  obtain ⟨version, r1, hv1, h⟩ := decoder_runList_u16 h
  obtain ⟨hver8, h⟩ := decoder_runList_ensure h
  simp only [beq_iff_eq] at hver8
  subst hver8
  obtain ⟨extDeg, r2, _, h⟩ := decoder_runList_u16 h
  obtain ⟨_, h⟩ := decoder_runList_ensure h
  obtain ⟨batching, r3, _, h⟩ := decoder_runList_u16 h
  obtain ⟨_, h⟩ := decoder_runList_ensure h
  obtain ⟨vkDigest64, r4, _, h⟩ := decoder_runList_digest64 h
  obtain ⟨logBlowup, r5, _, h⟩ := decoder_runList_u16 h
  obtain ⟨capHeight, r6, _, h⟩ := decoder_runList_u16 h
  obtain ⟨logFinalPolyLen, r7, _, h⟩ := decoder_runList_u16 h
  obtain ⟨maxLogArity, r8, _, h⟩ := decoder_runList_u16 h
  obtain ⟨numQueries, r9, _, h⟩ := decoder_runList_u16 h
  obtain ⟨commitPowBits, r10, _, h⟩ := decoder_runList_u16 h
  obtain ⟨queryPowBits, r11, _, h⟩ := decoder_runList_u16 h
  obtain ⟨pinning, r12, _, h⟩ := decoder_runList_u16 h
  obtain ⟨hfriAll, h⟩ := decoder_runList_ensure h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfriAll
  obtain ⟨⟨⟨⟨⟨hcap0, _⟩, hmaxPos⟩, _⟩, _⟩, hcdhz⟩ := hfriAll
  subst hcap0
  obtain ⟨n, r13, _, h⟩ := decoder_runList_u16 h
  obtain ⟨hnPos, h⟩ := decoder_runList_ensure h
  simp only [decide_eq_true_eq] at hnPos
  obtain ⟨circuits, r14, hcircsDec, h⟩ := decoder_runList_many keyCircuit n h
  obtain ⟨prepCommit, r15, _, h⟩ := decoder_runList_keyCommit64 h
  obtain ⟨prepIndices, r16, _, h⟩ := decoder_runList_many prepIndex n h
  -- Unpack `circuits.mapM (validateV7Circuit logBlowup false)`
  let vcirc : KeyCircuit → Option Nat := fun c =>
    (do
      if c.mainWidth == 0 then none
      let h := c.preprocessedHeight
      if h == 0 then
        if c.preprocessedWidth != 0 then none
      else if c.preprocessedWidth == 0 || h &&& (h - 1) != 0 then none
      if !(c.graph.lookups.size < MAX_CIRCUIT_LOOKUPS) then none
      if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ maxLookupGroup) then none
      if !(c.lookupPrefixLen ≤ c.graph.nodes.size) then none
      let degrees ← recomputeDegrees? c.graph.nodes
      if !(let s2w := c.lookupGroups * 5
          c.graph.nodes.all fun nd =>
            match nd with
            | .pub i => decide (i < 20)
            | .var col =>
              let w := match col.source with
                | .preprocessed => c.preprocessedWidth
                | .main => c.mainWidth
                | .stage2 => s2w
              decide (col.index < w)
            | _ => true) then none
      if !c.graph.zeros.all (· < c.graph.nodes.size) then none
      if !c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) then none
      if !c.contextsOk then none
      let plain := Admissible.plainPrefixLen c.graph.nodes
      if !c.graph.zeros.all (fun z => decide (z < plain)) then none
      if !c.graph.lookups.all (fun l =>
          decide (l.multiplicity < plain) && l.args.all (fun a => decide (a < plain))) then none
      let userMax := c.graph.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
      if max userMax (c.lookupDegree degrees) != c.maxConstraintDegree then none
      let qd := c.quotientDegree
      if !decide (qd ≤ 2 ^ logBlowup) then none
      if !quotientFitsWithQd qd c then none
      some userMax)
  cases hmap : circuits.mapM vcirc with
  | none =>
    have hfail : Decoder.runList Decoder.fail r16 = some k := by
      have h' : Decoder.runList (match circuits.mapM vcirc with | none => Decoder.fail | some _ => _) r16 = some k := h
      rw [hmap] at h'
      exact h'
    exact False.elim (decoder_runList_fail hfail)
  | some userMax =>
    have hstep : ∃ (bchk : Bool) (seed : ByteArray),
      Decoder.runList (do
        ensure bchk
        let sys : System Goldilocks Digest64 := {
          circuits := circuits.map fun c => {
            graph := c.graph
            mainWidth := c.mainWidth
            preprocessedWidth := c.preprocessedWidth
            preprocessedHeight := c.preprocessedHeight
            stage2Width := c.lookupGroups * 5
            lookupGroupSize := c.lookupGroupSize
            constraintCount := c.graph.zeros.size + c.lookupGroups * 5
            maxConstraintDegree := c.maxConstraintDegree
          }
          preprocessedCommit := prepCommit
          preprocessedIndices := prepIndices
          fri := { logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits }
          maxLogDegree := v7MaxLogDegree logBlowup false
        }
        ensure (Admissible.fixedOk sys
          && admissibleHeightOkV7 false 0 sys
          && pinningOkV7 false sys
          && !policy.hasForbiddenMemseg sys.circuits)
        pure ⟨sys, vkDigest64, seed⟩) r16 = some k := by
      have h' : Decoder.runList (match circuits.mapM vcirc with | none => Decoder.fail | some _ => _) r16 = some k := h
      rw [hmap] at h'
      exact ⟨_, _, h'⟩
    obtain ⟨_, _, hstep⟩ := hstep
    obtain ⟨_, hstep⟩ := decoder_runList_ensure hstep
    obtain ⟨hsysAll, hstep⟩ := decoder_runList_ensure hstep
    obtain ⟨hkEq, _⟩ := decoder_runList_pure hstep
    subst hkEq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsysAll
    obtain ⟨⟨⟨hfixed, hadmH⟩, hpin⟩, hnoForb⟩ := hsysAll
    obtain ⟨_, hvalEach⟩ := array_mapM_option_some hmap
    have hvalC : ∀ i (hi : i < circuits.size), v7KeyCircuitValidated logBlowup false (circuits[i]'hi) :=
      fun i hi => validateV7Circuit_unpack (hvalEach i hi)
    have hcircsSz : circuits.size = n := by
      have hgo : ∀ (m : Nat) (acc : Array KeyCircuit) (bs rest : List UInt8) (out : Array KeyCircuit),
          manyAux keyCircuit m acc bs = some (out, rest) → out.size = acc.size + m := by
        intro m
        induction m with
        | zero =>
          intro acc bs rest out hm
          unfold manyAux at hm
          cases hm; simp
        | succ m ih =>
          intro acc bs rest out hm
          unfold manyAux at hm
          cases hk0 : keyCircuit bs with
          | none => simp [hk0] at hm
          | some pair =>
            simp only [hk0] at hm
            have h1 := ih (acc.push pair.1) pair.2 rest out hm
            simp only [Array.size_push] at h1
            omega
      have hsz := hgo n #[] r13 r14 circuits hcircsDec
      simpa using hsz
    have hheightOk : Admissible.heightOk {
        circuits := circuits.map fun c => {
          graph := c.graph, mainWidth := c.mainWidth, preprocessedWidth := c.preprocessedWidth,
          preprocessedHeight := c.preprocessedHeight, stage2Width := c.lookupGroups * 5,
          lookupGroupSize := c.lookupGroupSize,
          constraintCount := c.graph.zeros.size + c.lookupGroups * 5,
          maxConstraintDegree := c.maxConstraintDegree }
        preprocessedCommit := prepCommit
        preprocessedIndices := prepIndices
        fri := { logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits }
        maxLogDegree := v7MaxLogDegree logBlowup false } = true := by
      unfold admissibleHeightOkV7 at hadmH
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_false, Bool.true_or, Bool.and_true] at hadmH
      unfold Admissible.heightOk
      rw [List.all_eq_true]
      intro ci hci
      rw [List.mem_range] at hci
      have hmem : (circuits.map _)[ci]'hci ∈ circuits.map _ := Array.getElem_mem hci
      have hciOk := Array.all_eq_true_iff_forall_mem.mp hadmH.2 _ hmem
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci, Option.getD_some]
      exact hciOk
    have hmainW : Admissible.mainWidthOk {
        circuits := circuits.map fun c => {
          graph := c.graph, mainWidth := c.mainWidth, preprocessedWidth := c.preprocessedWidth,
          preprocessedHeight := c.preprocessedHeight, stage2Width := c.lookupGroups * 5,
          lookupGroupSize := c.lookupGroupSize,
          constraintCount := c.graph.zeros.size + c.lookupGroups * 5,
          maxConstraintDegree := c.maxConstraintDegree }
        preprocessedCommit := prepCommit
        preprocessedIndices := prepIndices
        fri := { logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits }
        maxLogDegree := v7MaxLogDegree logBlowup false } = true := by
      unfold Admissible.mainWidthOk
      rw [Array.all_eq_true]
      intro i hi
      simp only [Array.getElem_map, decide_eq_true_eq]
      exact (hvalC i (by simpa using hi)).1
    have hlookupsP : Admissible.lookupsPlainOk {
        circuits := circuits.map fun c => {
          graph := c.graph, mainWidth := c.mainWidth, preprocessedWidth := c.preprocessedWidth,
          preprocessedHeight := c.preprocessedHeight, stage2Width := c.lookupGroups * 5,
          lookupGroupSize := c.lookupGroupSize,
          constraintCount := c.graph.zeros.size + c.lookupGroups * 5,
          maxConstraintDegree := c.maxConstraintDegree }
        preprocessedCommit := prepCommit
        preprocessedIndices := prepIndices
        fri := { logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits }
        maxLogDegree := v7MaxLogDegree logBlowup false } = true := by
      unfold Admissible.lookupsPlainOk Admissible.circuitLookupsPlainOk
      rw [Array.all_eq_true]
      intro i hi
      simp only [Array.getElem_map]
      exact (hvalC i (by simpa using hi)).2.2.2.2.2.2.2.2.2.1
    have hadmSys : ({
        circuits := circuits.map fun c => {
          graph := c.graph, mainWidth := c.mainWidth, preprocessedWidth := c.preprocessedWidth,
          preprocessedHeight := c.preprocessedHeight, stage2Width := c.lookupGroups * 5,
          lookupGroupSize := c.lookupGroupSize,
          constraintCount := c.graph.zeros.size + c.lookupGroups * 5,
          maxConstraintDegree := c.maxConstraintDegree }
        preprocessedCommit := prepCommit
        preprocessedIndices := prepIndices
        fri := { logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits }
        maxLogDegree := v7MaxLogDegree logBlowup false } : System Goldilocks Digest64).admissible = true := by
      simp [System.admissible, hfixed, hheightOk, hlookupsP]
    refine ⟨⟨r1, hv1⟩, hcdhz, by rwa [← meetsCdhz25FloorFri_iff_v7Params], rfl, hmaxPos,
      by simp [hcircsSz]; exact hnPos, hfixed, hadmH, hheightOk, hmainW, hlookupsP, hadmSys,
      hpin, hnoForb, ?_, ⟨circuits, by simp, fun i hi => ?_⟩⟩
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hc
      simp only [Array.getElem_map]
      exact (hvalC i (by simpa using hi)).2.2.2.2.2.2.2.2.1
    · simp only [Array.getElem_map]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, hvalC i hi⟩

/-- Exact equivalence between the executable blinding lower bound
`v7ZkMinLogDegreeOk numQueries maxLogArity minLogDegree` and
`minLogDegree ≤ 31 ∧ Cryptix.CertiFRI.Stark.minZkLogDegree numQueries 5 maxLogArity ≤ minLogDegree`. -/
theorem v7ZkMinLogDegreeOk_iff_minZkLogDegree (numQueries maxLogArity minLogDegree : Nat) :
    v7ZkMinLogDegreeOk numQueries maxLogArity minLogDegree = true ↔
      minLogDegree ≤ 31 ∧ Stark.minZkLogDegree numQueries 5 maxLogArity ≤ minLogDegree := by
  unfold v7ZkMinLogDegreeOk Stark.minZkLogDegree
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul]
  set r := numQueries * 2 ^ max maxLogArity 1 + 2 * 5
  obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo r
  have hlog : Nat.log2 r.nextPowerOfTwo = k := by
    rw [hk, Nat.log2_two_pow]
  rw [hlog]
  constructor
  · rintro ⟨hle31, hreq⟩
    refine ⟨hle31, ?_⟩
    have hle : r.nextPowerOfTwo ≤ 2 ^ minLogDegree :=
      Nat.nextPowerOfTwo_le hreq ⟨minLogDegree, rfl⟩
    rw [hk] at hle
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  · rintro ⟨hle31, hkLe⟩
    have hle : r ≤ 2 ^ k := hk ▸ Nat.le_nextPowerOfTwo r
    exact ⟨hle31, hle.trans (Nat.pow_le_pow_right (by decide) hkLe)⟩

/-- Extract EVERY key-admission guard enforced by `decodeV7ZkKeyWith policy bytes = some k` (layout `9`). -/
theorem decodeV7ZkKeyWith_sound_guards {policy : V7RomPolicy} {bytes : ByteArray} {k : DecodedV7ZkKey}
    (h : decodeV7ZkKeyWith policy bytes = some k) :
    (∃ rest, u16 bytes.data.toList = some (9, rest)) ∧
    meetsCdhz25FloorFri 0 k.sys.fri = true ∧
    Ix.Cert.V7.meetsCdhz25Floor (friToV7Params k.sys.fri) = true ∧
    8 ≤ k.hidingParams.randomizerWidth ∧
    k.hidingParams.minLogDegree ≤ v7MaxLogDegree k.sys.fri.logBlowup true ∧
    k.sys.maxLogDegree = v7MaxLogDegree k.sys.fri.logBlowup true ∧
    0 < k.sys.maxLogDegree ∧
    0 < k.sys.circuits.size ∧
    Admissible.fixedOk k.sys = true ∧
    admissibleHeightOkV7 true k.hidingParams.minLogDegree k.sys = true ∧
    Admissible.mainWidthOk k.sys = true ∧
    Admissible.lookupsPlainOk k.sys = true ∧
    pinningOkV7 true k.sys = true ∧
    policy.hasForbiddenMemseg k.sys.circuits = false ∧
    (∀ c ∈ k.sys.circuits,
      c.graph.zeros.all (fun z => decide (z < Admissible.plainPrefixLen c.graph.nodes)) = true) ∧
    (∃ circuits : Array KeyCircuit,
      ∃ hcsz : circuits.size = k.sys.circuits.size,
      ∀ i (hi : i < circuits.size),
        let kc := circuits[i]'hi
        let sc := k.sys.circuits[i]'(hcsz ▸ hi)
        sc.graph = kc.graph ∧
        sc.mainWidth = kc.mainWidth ∧
        sc.preprocessedWidth = kc.preprocessedWidth ∧
        sc.preprocessedHeight = kc.preprocessedHeight ∧
        sc.lookupGroupSize = kc.lookupGroupSize ∧
        sc.constraintCount = kc.graph.zeros.size + kc.lookupGroups * 5 ∧
        sc.maxConstraintDegree = kc.maxConstraintDegree ∧
        v7KeyCircuitValidated k.sys.fri.logBlowup true kc) ∧
    v7ZkMinLogDegreeOk k.sys.fri.numQueries k.sys.fri.maxLogArity k.hidingParams.minLogDegree = true ∧
    Stark.minZkLogDegree k.sys.fri.numQueries 5 k.sys.fri.maxLogArity ≤ k.hidingParams.minLogDegree := by
  unfold decodeV7ZkKeyWith Decoder.run at h
  obtain ⟨version, r1, hv1, h⟩ := decoder_runList_u16 h
  obtain ⟨hver9, h⟩ := decoder_runList_ensure h
  simp only [beq_iff_eq] at hver9
  subst hver9
  obtain ⟨extDeg, r2, _, h⟩ := decoder_runList_u16 h
  obtain ⟨_, h⟩ := decoder_runList_ensure h
  obtain ⟨batching, r3, _, h⟩ := decoder_runList_u16 h
  obtain ⟨_, h⟩ := decoder_runList_ensure h
  obtain ⟨vkDigest64, r4, _, h⟩ := decoder_runList_digest64 h
  obtain ⟨logBlowup, r5, _, h⟩ := decoder_runList_u16 h
  obtain ⟨capHeight, r6, _, h⟩ := decoder_runList_u16 h
  obtain ⟨logFinalPolyLen, r7, _, h⟩ := decoder_runList_u16 h
  obtain ⟨maxLogArity, r8, _, h⟩ := decoder_runList_u16 h
  obtain ⟨numQueries, r9, _, h⟩ := decoder_runList_u16 h
  obtain ⟨commitPowBits, r10, _, h⟩ := decoder_runList_u16 h
  obtain ⟨queryPowBits, r11, _, h⟩ := decoder_runList_u16 h
  obtain ⟨pinning, r12, _, h⟩ := decoder_runList_u16 h
  obtain ⟨fixedOuterShape, r12a, _, h⟩ := decoder_runList_u16 h
  obtain ⟨randomizerWidth, r12b, _, h⟩ := decoder_runList_u16 h
  obtain ⟨minLogDegree, r12c, _, h⟩ := decoder_runList_u16 h
  obtain ⟨hfriAll, h⟩ := decoder_runList_ensure h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfriAll
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcap0, _⟩, _⟩, hrandW⟩, hmaxPos⟩, hminLe⟩, _⟩, _⟩, hcdhz⟩, hminOk⟩ := hfriAll
  subst hcap0
  obtain ⟨n, r13, _, h⟩ := decoder_runList_u16 h
  obtain ⟨hnPos, h⟩ := decoder_runList_ensure h
  simp only [decide_eq_true_eq] at hnPos
  obtain ⟨circuits, r14, hcircsDec, h⟩ := decoder_runList_many keyCircuit n h
  obtain ⟨prepCommit, r15, _, h⟩ := decoder_runList_keyCommit64 h
  obtain ⟨prepIndices, r16, _, h⟩ := decoder_runList_many prepIndex n h
  let vcirc : KeyCircuit → Option Nat := fun c =>
    (do
      if c.mainWidth == 0 then none
      let h := c.preprocessedHeight
      if h == 0 then
        if c.preprocessedWidth != 0 then none
      else if c.preprocessedWidth == 0 || h &&& (h - 1) != 0 then none
      if !(c.graph.lookups.size < MAX_CIRCUIT_LOOKUPS) then none
      if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ maxLookupGroup) then none
      if !(c.lookupPrefixLen ≤ c.graph.nodes.size) then none
      let degrees ← recomputeDegrees? c.graph.nodes
      if !(let s2w := c.lookupGroups * 5
          c.graph.nodes.all fun nd =>
            match nd with
            | .pub i => decide (i < 20)
            | .var col =>
              let w := match col.source with
                | .preprocessed => c.preprocessedWidth
                | .main => c.mainWidth
                | .stage2 => s2w
              decide (col.index < w)
            | _ => true) then none
      if !c.graph.zeros.all (· < c.graph.nodes.size) then none
      if !c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) then none
      if !c.contextsOk then none
      let plain := Admissible.plainPrefixLen c.graph.nodes
      if !c.graph.zeros.all (fun z => decide (z < plain)) then none
      if !c.graph.lookups.all (fun l =>
          decide (l.multiplicity < plain) && l.args.all (fun a => decide (a < plain))) then none
      let userMax := c.graph.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
      if max userMax (c.lookupDegree degrees) != c.maxConstraintDegree then none
      let qd := (max c.maxConstraintDegree 1).nextPowerOfTwo
      if !decide (qd ≤ 2 ^ logBlowup) then none
      if !quotientFitsWithQd qd c then none
      some userMax)
  cases hmap : circuits.mapM vcirc with
  | none =>
    have hfail : Decoder.runList Decoder.fail r16 = some k := by
      have h' : Decoder.runList (match circuits.mapM vcirc with | none => Decoder.fail | some _ => _) r16 = some k := h
      rw [hmap] at h'
      exact h'
    exact False.elim (decoder_runList_fail hfail)
  | some userMax =>
    have hstep : ∃ (bchk : Bool) (seed : ByteArray),
      Decoder.runList (do
        ensure bchk
        let sys : System Goldilocks Digest64 := {
          circuits := circuits.map fun c => {
            graph := c.graph
            mainWidth := c.mainWidth
            preprocessedWidth := c.preprocessedWidth
            preprocessedHeight := c.preprocessedHeight
            stage2Width := c.lookupGroups * 5
            lookupGroupSize := c.lookupGroupSize
            constraintCount := c.graph.zeros.size + c.lookupGroups * 5
            maxConstraintDegree := c.maxConstraintDegree
          }
          preprocessedCommit := prepCommit
          preprocessedIndices := prepIndices
          fri := { logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits }
          maxLogDegree := v7MaxLogDegree logBlowup true
        }
        ensure (Admissible.fixedOk sys
          && admissibleHeightOkV7 true minLogDegree sys
          && pinningOkV7 true sys
          && !policy.hasForbiddenMemseg sys.circuits)
        pure ⟨sys, { randomizerWidth, minLogDegree, maxLogQuotientDomain := twoAdicity }, vkDigest64, seed⟩) r16 = some k := by
      have h' : Decoder.runList (match circuits.mapM vcirc with | none => Decoder.fail | some _ => _) r16 = some k := h
      rw [hmap] at h'
      exact ⟨_, _, h'⟩
    obtain ⟨_, _, hstep⟩ := hstep
    obtain ⟨_, hstep⟩ := decoder_runList_ensure hstep
    obtain ⟨hsysAll, hstep⟩ := decoder_runList_ensure hstep
    obtain ⟨hkEq, _⟩ := decoder_runList_pure hstep
    subst hkEq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsysAll
    obtain ⟨⟨⟨hfixed, hadmH⟩, hpin⟩, hnoForb⟩ := hsysAll
    obtain ⟨_, hvalEach⟩ := array_mapM_option_some hmap
    have hvalC : ∀ i (hi : i < circuits.size), v7KeyCircuitValidated logBlowup true (circuits[i]'hi) :=
      fun i hi => validateV7Circuit_unpack (hvalEach i hi)
    have hcircsSz : circuits.size = n := by
      have hgo : ∀ (m : Nat) (acc : Array KeyCircuit) (bs rest : List UInt8) (out : Array KeyCircuit),
          manyAux keyCircuit m acc bs = some (out, rest) → out.size = acc.size + m := by
        intro m
        induction m with
        | zero =>
          intro acc bs rest out hm
          unfold manyAux at hm
          cases hm; simp
        | succ m ih =>
          intro acc bs rest out hm
          unfold manyAux at hm
          cases hk0 : keyCircuit bs with
          | none => simp [hk0] at hm
          | some pair =>
            simp only [hk0] at hm
            have h1 := ih (acc.push pair.1) pair.2 rest out hm
            simp only [Array.size_push] at h1
            omega
      have hsz := hgo n #[] r13 r14 circuits hcircsDec
      simpa using hsz
    have hmainW : Admissible.mainWidthOk {
        circuits := circuits.map fun c => {
          graph := c.graph, mainWidth := c.mainWidth, preprocessedWidth := c.preprocessedWidth,
          preprocessedHeight := c.preprocessedHeight, stage2Width := c.lookupGroups * 5,
          lookupGroupSize := c.lookupGroupSize,
          constraintCount := c.graph.zeros.size + c.lookupGroups * 5,
          maxConstraintDegree := c.maxConstraintDegree }
        preprocessedCommit := prepCommit
        preprocessedIndices := prepIndices
        fri := { logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits }
        maxLogDegree := v7MaxLogDegree logBlowup true } = true := by
      unfold Admissible.mainWidthOk
      rw [Array.all_eq_true]
      intro i hi
      simp only [Array.getElem_map, decide_eq_true_eq]
      exact (hvalC i (by simpa using hi)).1
    have hlookupsP : Admissible.lookupsPlainOk {
        circuits := circuits.map fun c => {
          graph := c.graph, mainWidth := c.mainWidth, preprocessedWidth := c.preprocessedWidth,
          preprocessedHeight := c.preprocessedHeight, stage2Width := c.lookupGroups * 5,
          lookupGroupSize := c.lookupGroupSize,
          constraintCount := c.graph.zeros.size + c.lookupGroups * 5,
          maxConstraintDegree := c.maxConstraintDegree }
        preprocessedCommit := prepCommit
        preprocessedIndices := prepIndices
        fri := { logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits }
        maxLogDegree := v7MaxLogDegree logBlowup true } = true := by
      unfold Admissible.lookupsPlainOk Admissible.circuitLookupsPlainOk
      rw [Array.all_eq_true]
      intro i hi
      simp only [Array.getElem_map]
      exact (hvalC i (by simpa using hi)).2.2.2.2.2.2.2.2.2.1
    refine ⟨⟨r1, hv1⟩, hcdhz, by rwa [← meetsCdhz25FloorFri_iff_v7Params], hrandW, hminLe, rfl,
      hmaxPos, by simp [hcircsSz]; exact hnPos, hfixed, hadmH, hmainW, hlookupsP, hpin, hnoForb,
      ?_, ⟨circuits, by simp, fun i hi => ?_⟩, hminOk,
      ((v7ZkMinLogDegreeOk_iff_minZkLogDegree numQueries maxLogArity minLogDegree).mp hminOk).2⟩
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hc
      simp only [Array.getElem_map]
      exact (hvalC i (by simpa using hi)).2.2.2.2.2.2.2.2.1
    · simp only [Array.getElem_map]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, hvalC i hi⟩

/-! ## 3. Executed Batch-Preamble Guard Extraction (`v7BatchPreambleOkWith`) -/

/-- Pure functional version of the inner per-shard accumulation loop in `v7BatchPreambleOkWith`,
proved equivalent to the `Id.run do` loop below. -/
private def v7ShardLoopSpec (policy : V7RomPolicy) (minLogDegree maxLogDeg : Nat)
    (sys : System Goldilocks Digest64) (h : ShardHeader Goldilocks Digest64) :
    List (Nat × Nat) → Nat × Nat × Nat × Nat → Option (Nat × Nat × Nat × Nat)
  | [], st => some st
  | (ci, pos) :: rest, (flb, wr, ur, ulr) =>
    let ld := h.logDegrees.getD pos 0
    if ld < minLogDegree || ld > maxLogDeg then none
    else
      let c := sys.circuits.getD ci default
      let height := 1 <<< ld
      if c.preprocessedHeight != 0 && c.preprocessedHeight != height then none
      else
        let w := max 1 (policy.circuitRowWeight c)
        let wr1 := wr + height * w
        if wr1 > MAX_BATCH_ROWS then none
        else
          let ur1 := ur + height
          let ulr1 := ulr + height * c.graph.lookups.size
          let flb1 := flb + height * max c.graph.lookups.size 1
          if flb1 ≥ Goldilocks.order then none
          else v7ShardLoopSpec policy minLogDegree maxLogDeg sys h rest (flb1, wr1, ur1, ulr1)

private theorem v7ShardLoopSpec_sound (policy : V7RomPolicy) (minLogDegree maxLogDeg : Nat)
    (sys : System Goldilocks Digest64) (h : ShardHeader Goldilocks Digest64)
    (xs : List (Nat × Nat)) (flb wr ur ulr flb' wr' ur' ulr' : Nat)
    (hspec : v7ShardLoopSpec policy minLogDegree maxLogDeg sys h xs (flb, wr, ur, ulr) =
      some (flb', wr', ur', ulr')) :
    (∀ p ∈ xs,
      minLogDegree ≤ h.logDegrees.getD p.2 0 ∧
      h.logDegrees.getD p.2 0 ≤ maxLogDeg ∧
      ((sys.circuits.getD p.1 default).preprocessedHeight = 0 ∨
       (sys.circuits.getD p.1 default).preprocessedHeight = 2 ^ h.logDegrees.getD p.2 0)) ∧
    flb' = flb + (xs.map fun p =>
      2 ^ h.logDegrees.getD p.2 0 * max (sys.circuits.getD p.1 default).graph.lookups.size 1).sum ∧
    wr' = wr + (xs.map fun p =>
      2 ^ h.logDegrees.getD p.2 0 * max 1 (policy.circuitRowWeight (sys.circuits.getD p.1 default))).sum ∧
    ur' = ur + (xs.map fun p => 2 ^ h.logDegrees.getD p.2 0 * 1).sum ∧
    ulr' = ulr + (xs.map fun p =>
      2 ^ h.logDegrees.getD p.2 0 * (sys.circuits.getD p.1 default).graph.lookups.size).sum ∧
    (xs ≠ [] → wr' ≤ MAX_BATCH_ROWS ∧ flb' < Goldilocks.order) := by
  induction xs generalizing flb wr ur ulr with
  | nil =>
    cases hspec
    exact ⟨(fun _ hp => nomatch hp), by simp, by simp, by simp, by simp, (fun hne => absurd rfl hne)⟩
  | cons p rest ih =>
    rcases p with ⟨ci, pos⟩
    unfold v7ShardLoopSpec at hspec
    dsimp only at hspec
    split at hspec; · cases hspec
    rename_i hldBad
    split at hspec; · cases hspec
    rename_i hprepBad
    split at hspec; · cases hspec
    rename_i hwrBad
    split at hspec; · cases hspec
    rename_i hflbBad
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_and,
      Decidable.not_not] at hldBad hprepBad
    have hpow : 1 <<< h.logDegrees.getD pos 0 = 2 ^ h.logDegrees.getD pos 0 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
    obtain ⟨hrestAll, hflbEq, hwrEq, hurEq, hulrEq, hrestEnd⟩ := ih _ _ _ _ hspec
    refine ⟨fun q hq => ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hmem
      · dsimp only
        refine ⟨by omega, by omega, ?_⟩
        by_cases hp0 : (sys.circuits.getD ci default).preprocessedHeight = 0
        · exact Or.inl hp0
        · exact Or.inr (by rw [← hpow]; exact hprepBad hp0)
      · exact hrestAll q hmem
    · simp only [List.map_cons, List.sum_cons, hflbEq, hpow]; omega
    · simp only [List.map_cons, List.sum_cons, hwrEq, hpow]; omega
    · simp only [List.map_cons, List.sum_cons, hurEq, hpow, Nat.mul_one]; omega
    · simp only [List.map_cons, List.sum_cons, hulrEq, hpow]; omega
    · cases rest with
      | nil =>
        cases hspec
        exact ⟨by omega, by omega⟩
      | cons _ _ => exact hrestEnd (by simp)

private theorem forIn_shard_loop_eq (policy : V7RomPolicy) (minLogDegree maxLogDeg : Nat)
    (sys : System Goldilocks Digest64) (h : ShardHeader Goldilocks Digest64)
    (xs : List (Nat × Nat)) (flb wr ur ulr : Nat) :
    (forIn (m := Id) xs (none, flb, wr, ur, ulr) fun (ci, pos) st =>
      let ld := h.logDegrees.getD pos 0
      if ld < minLogDegree || ld > maxLogDeg then pure (ForInStep.done (some false, st.2))
      else
        let c := sys.circuits.getD ci default
        let height := 1 <<< ld
        if c.preprocessedHeight != 0 && c.preprocessedHeight != height then
          pure (ForInStep.done (some false, st.2))
        else
          let w := max 1 (policy.circuitRowWeight c)
          let wr1 := st.2.2.1 + height * w
          if wr1 > MAX_BATCH_ROWS then pure (ForInStep.done (some false, st.2.1, wr1, st.2.2.2.1, st.2.2.2.2))
          else
            let ur1 := st.2.2.2.1 + height
            let ulr1 := st.2.2.2.2 + height * c.graph.lookups.size
            let flb1 := st.2.1 + height * max c.graph.lookups.size 1
            if flb1 ≥ Goldilocks.order then pure (ForInStep.done (some false, flb1, wr1, ur1, ulr1))
            else pure (ForInStep.yield (none, flb1, wr1, ur1, ulr1))).run.1 = none →
    ∃ flb' wr' ur' ulr',
      v7ShardLoopSpec policy minLogDegree maxLogDeg sys h xs (flb, wr, ur, ulr) =
        some (flb', wr', ur', ulr') ∧
      (forIn (m := Id) xs (none, flb, wr, ur, ulr) fun (ci, pos) st =>
        let ld := h.logDegrees.getD pos 0
        if ld < minLogDegree || ld > maxLogDeg then pure (ForInStep.done (some false, st.2))
        else
          let c := sys.circuits.getD ci default
          let height := 1 <<< ld
          if c.preprocessedHeight != 0 && c.preprocessedHeight != height then
            pure (ForInStep.done (some false, st.2))
          else
            let w := max 1 (policy.circuitRowWeight c)
            let wr1 := st.2.2.1 + height * w
            if wr1 > MAX_BATCH_ROWS then pure (ForInStep.done (some false, st.2.1, wr1, st.2.2.2.1, st.2.2.2.2))
            else
              let ur1 := st.2.2.2.1 + height
              let ulr1 := st.2.2.2.2 + height * c.graph.lookups.size
              let flb1 := st.2.1 + height * max c.graph.lookups.size 1
              if flb1 ≥ Goldilocks.order then pure (ForInStep.done (some false, flb1, wr1, ur1, ulr1))
              else pure (ForInStep.yield (none, flb1, wr1, ur1, ulr1))).run =
        (none, flb', wr', ur', ulr') := by
  induction xs generalizing flb wr ur ulr with
  | nil =>
    intro _
    exact ⟨flb, wr, ur, ulr, rfl, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨ci, pos⟩
    intro hnone
    rw [List.forIn_cons] at hnone ⊢
    simp only [Id.run_bind] at hnone ⊢
    unfold v7ShardLoopSpec
    dsimp only at hnone ⊢
    by_cases h1 : (decide (h.logDegrees.getD pos 0 < minLogDegree) ||
        decide (h.logDegrees.getD pos 0 > maxLogDeg)) = true
    · simp only [h1, ↓reduceIte, Id.run_pure] at hnone; cases hnone
    simp only [h1] at hnone ⊢
    by_cases h2 : ((sys.circuits.getD ci default).preprocessedHeight != 0 &&
        (sys.circuits.getD ci default).preprocessedHeight != 1 <<< h.logDegrees.getD pos 0) = true
    · simp only [h2, ↓reduceIte] at hnone; cases hnone
    simp only [h2] at hnone ⊢
    by_cases h3 : wr + 1 <<< h.logDegrees.getD pos 0 *
        max 1 (policy.circuitRowWeight (sys.circuits.getD ci default)) > MAX_BATCH_ROWS
    · simp only [h3, ↓reduceIte] at hnone; cases hnone
    simp only [h3, ↓reduceIte] at hnone ⊢
    by_cases h4 : flb + 1 <<< h.logDegrees.getD pos 0 *
        max (sys.circuits.getD ci default).graph.lookups.size 1 ≥ Goldilocks.order
    · simp only [h4, ↓reduceIte] at hnone; cases hnone
    simp only [h4, ↓reduceIte] at hnone ⊢
    exact ih _ _ _ _ hnone

private theorem list_forIn_congr {α β : Type} (l : List α) (init : β)
    (f g : α → β → Id (ForInStep β)) (hfg : ∀ a b, (f a b).run = (g a b).run) :
    (forIn (m := Id) l init f) = (forIn (m := Id) l init g) := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    have hfx : f x init = g x init := hfg x init
    rw [hfx]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => exact ih b

private theorem totalClaims_le_rectClaims (headers : Array (ShardHeader Goldilocks Digest64)) :
    headers.foldl (fun acc h => acc + h.claims.size) 0 ≤
      headers.size * max 1 (headers.foldl (fun acc h => max acc h.claims.size) 0) := by
  have hmaxMem : ∀ (l : List (ShardHeader Goldilocks Digest64)) (init : Nat)
      (h : ShardHeader Goldilocks Digest64), h ∈ l →
      h.claims.size ≤ l.foldl (fun acc x => max acc x.claims.size) init := by
    intro l
    induction l with
    | nil => intro _ _ hm; cases hm
    | cons a tl ih =>
      intro init h hm
      simp only [List.foldl_cons]
      have hmono : ∀ (xs : List (ShardHeader Goldilocks Digest64)) (b : Nat),
          b ≤ xs.foldl (fun acc x => max acc x.claims.size) b := by
        intro xs
        induction xs with
        | nil => intro b; exact Nat.le_refl b
        | cons y ys ihy =>
          intro b
          simp only [List.foldl_cons]
          exact (Nat.le_max_left b y.claims.size).trans (ihy _)
      rcases List.mem_cons.mp hm with rfl | htl
      · exact (Nat.le_max_right init h.claims.size).trans (hmono tl _)
      · exact ih _ h htl
  have hsum : ∀ (l : List (ShardHeader Goldilocks Digest64)) (M init : Nat),
      (∀ h ∈ l, h.claims.size ≤ M) →
      l.foldl (fun acc h => acc + h.claims.size) init ≤ init + l.length * M := by
    intro l
    induction l with
    | nil => intro _ init _; simp
    | cons a tl ih =>
      intro M init hall
      simp only [List.foldl_cons, List.length_cons]
      have ha : a.claims.size ≤ M := hall a List.mem_cons_self
      have htl := ih M (init + a.claims.size) (fun x hx => hall x (List.mem_cons_of_mem a hx))
      rw [Nat.succ_mul]
      omega
  rw [← Array.foldl_toList]
  have hall : ∀ h ∈ headers.toList,
      h.claims.size ≤ max 1 (headers.foldl (fun acc x => max acc x.claims.size) 0) := by
    intro h hm
    rw [← Array.foldl_toList]
    exact (hmaxMem headers.toList 0 h hm).trans (Nat.le_max_right 1 _)
  have h := hsum headers.toList (max 1 (headers.foldl (fun acc x => max acc x.claims.size) 0)) 0 hall
  simpa using h

set_option maxHeartbeats 800000 in
private theorem v7BatchPreambleOkWith_sound_core {P : Type} {policy : V7RomPolicy} {isZk : Bool}
    {minLogDegree randomizerWidth : Nat} {sys : System Goldilocks Digest64}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (h : v7BatchPreambleOkWith policy isZk minLogDegree randomizerWidth sys pb = true) :
    let pre := pb.batch.preamble
    let headers := pre.headers
    let messages := pre.messages
    let shards := headers.size
    let maxLogDeg := v7MaxLogDegree sys.fri.logBlowup isZk
    let pairs := v7Pairs sys.fri.logBlowup
    let totalClaims := headers.foldl (fun acc h => acc + h.claims.size) 0
    let maxShardClaims := headers.foldl (fun acc h => max acc h.claims.size) 0
    let weightedRows := Admissible.preambleRows (fun c => max 1 (policy.circuitRowWeight c)) sys pre
    let unweightedRows := Admissible.preambleRows (fun _ => 1) sys pre
    let unweightedLookupRows := Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre
    let fieldLookupBudget := totalClaims + messages.size +
      Admissible.preambleRows (fun c => max c.graph.lookups.size 1) sys pre
    let lenKey := max V7_MIN_MESSAGE_LEN (sys.circuits.foldl (fun acc c =>
      c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0)
    let maxItems := min (V7_ROUND_BUDGET / (2 * lenKey)) (Goldilocks.order - 1)
    let lookupRowsCap := maxItems - V7_FIXED_ITEMS
    let maxClaimLen := headers.foldl (fun acc h =>
      h.claims.foldl (fun a cl => max a cl.size) acc) 0
    let maxLen := max lenKey maxClaimLen
    let rectItems := headers.size * max 1 maxShardClaims + messages.size + unweightedLookupRows
    1 ≤ shards ∧ shards ≤ V7_MAX_BATCH_SHARDS ∧
    pb.batch.proofs.size = shards ∧
    0 < maxLogDeg ∧ 0 < pairs ∧
    policy.hasForbiddenMemseg sys.circuits = false ∧
    (shards = 1 ∨ policy.hasUnsegmentedRom sys.circuits = false) ∧
    Admissible.fixedActiveOk sys pre = true ∧
    checkClosurePairsV7 (policy.romWidths sys.circuits) shards messages = true ∧
    weightedRows ≤ MAX_BATCH_ROWS ∧
    0 < lookupRowsCap ∧
    unweightedRows ≤ min (V7_ROUND_BUDGET / pairs) MAX_BATCH_ROWS ∧
    unweightedLookupRows ≤ lookupRowsCap ∧
    fieldLookupBudget < Goldilocks.order ∧
    rectItems < Goldilocks.order ∧
    2 * rectItems * maxLen ≤ V7_ROUND_BUDGET ∧
    (∀ hdr ∈ headers,
      hdr.active.size = sys.circuits.size ∧
      !(activeIndices hdr.active).isEmpty ∧
      hdr.logDegrees.size = (activeIndices hdr.active).length ∧
      v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr = true ∧
      ∀ p ∈ (activeIndices hdr.active).zipIdx,
        minLogDegree ≤ hdr.logDegrees.getD p.2 0 ∧
        hdr.logDegrees.getD p.2 0 ≤ maxLogDeg ∧
        ((sys.circuits.getD p.1 default).preprocessedHeight = 0 ∨
         (sys.circuits.getD p.1 default).preprocessedHeight = 2 ^ hdr.logDegrees.getD p.2 0)) := by
  unfold v7BatchPreambleOkWith at h
  have hpeel : ∀ {c : Prop} [Decidable c] {k : Bool}, (if c then false else k) = true → ¬ c ∧ k = true := by
    intro c _ k hk
    by_cases hc : c
    · simp [hc] at hk
    · simp [hc] at hk; exact ⟨hc, hk⟩
  obtain ⟨hshBad, h⟩ := hpeel h
  obtain ⟨hdegBad, h⟩ := hpeel h
  obtain ⟨hforbBad, h⟩ := hpeel h
  obtain ⟨hunsegBad, h⟩ := hpeel h
  obtain ⟨hfixActBad, h⟩ := hpeel h
  obtain ⟨hclosBad, h⟩ := hpeel h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq, not_or, not_and, Decidable.not_not] at hshBad hdegBad hforbBad hunsegBad hfixActBad hclosBad
  have hshPos : 1 ≤ pb.batch.preamble.headers.size := by omega
  have hshLe : pb.batch.preamble.headers.size ≤ V7_MAX_BATCH_SHARDS := by omega
  have hprfEq : pb.batch.proofs.size = pb.batch.preamble.headers.size := hshBad.2
  have hmaxPos : 0 < v7MaxLogDegree sys.fri.logBlowup isZk := by omega
  have hpairsPos : 0 < v7Pairs sys.fri.logBlowup := by omega
  have hforbF : policy.hasForbiddenMemseg sys.circuits = false := Bool.eq_false_iff.mpr hforbBad
  have hunseg : pb.batch.preamble.headers.size = 1 ∨ policy.hasUnsegmentedRom sys.circuits = false := by
    by_cases h1 : pb.batch.preamble.headers.size = 1
    · exact Or.inl h1
    · exact Or.inr (Bool.eq_false_iff.mpr (hunsegBad h1))
  have hfixAct : Admissible.fixedActiveOk sys pb.batch.preamble = true := by
    cases hf : Admissible.fixedActiveOk sys pb.batch.preamble
    · simp [hf] at hfixActBad
    · rfl
  have hclos : checkClosurePairsV7 (policy.romWidths sys.circuits) pb.batch.preamble.headers.size
      pb.batch.preamble.messages = true := by
    cases hc : checkClosurePairsV7 (policy.romWidths sys.circuits) pb.batch.preamble.headers.size
        pb.batch.preamble.messages
    · simp [hc] at hclosBad
    · rfl
  -- Unpack the `Id.run do` body
  let totalClaims := pb.batch.preamble.headers.foldl (fun acc hdr => acc + hdr.claims.size) 0
  let maxLogDeg := v7MaxLogDegree sys.fri.logBlowup isZk
  let pairs := v7Pairs sys.fri.logBlowup
  dsimp only [Id.run] at h
  obtain ⟨hflbInit, h⟩ := hpeel h
  let ourInner : ShardHeader Goldilocks Digest64 → (Nat × Nat) →
      Option Bool × Nat × Nat × Nat × Nat → Id (ForInStep (Option Bool × Nat × Nat × Nat × Nat)) :=
    fun hdr (ci, pos) st2 =>
      let ld := hdr.logDegrees.getD pos 0
      if ld < minLogDegree || ld > maxLogDeg then pure (ForInStep.done (some false, st2.2))
      else
        let c := sys.circuits.getD ci default
        let height := 1 <<< ld
        if c.preprocessedHeight != 0 && c.preprocessedHeight != height then
          pure (ForInStep.done (some false, st2.2))
        else
          let w := max 1 (policy.circuitRowWeight c)
          let wr1 := st2.2.2.1 + height * w
          if wr1 > MAX_BATCH_ROWS then pure (ForInStep.done (some false, st2.2.1, wr1, st2.2.2.2.1, st2.2.2.2.2))
          else
            let ur1 := st2.2.2.2.1 + height
            let ulr1 := st2.2.2.2.2 + height * c.graph.lookups.size
            let flb1 := st2.2.1 + height * max c.graph.lookups.size 1
            if flb1 ≥ Goldilocks.order then pure (ForInStep.done (some false, flb1, wr1, ur1, ulr1))
            else pure (ForInStep.yield (none, flb1, wr1, ur1, ulr1))
  let ourOuter : ShardHeader Goldilocks Digest64 →
      Option Bool × Nat × Nat × Nat × Nat → Id (ForInStep (Option Bool × Nat × Nat × Nat × Nat)) :=
    fun hdr st =>
      if hdr.active.size != sys.circuits.size then pure (ForInStep.done (some false, st.2))
      else
        let act := activeIndices hdr.active
        if act.isEmpty || hdr.logDegrees.size != act.length then
          pure (ForInStep.done (some false, st.2))
        else
          let r := (forIn (m := Id) act.zipIdx (none, st.2) (ourInner hdr)).run
          match r.1 with
          | some b => pure (ForInStep.done (some b, r.2))
          | none =>
            if !v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr then
              pure (ForInStep.done (some false, r.2))
            else pure (ForInStep.yield (none, r.2))
  -- Prove the outer `for hdr in headers` loop invariant by induction on `headers.toList`
  have houter : ∀ (hs : List (ShardHeader Goldilocks Digest64)) (flb wr ur ulr : Nat),
      flb < Goldilocks.order → wr ≤ MAX_BATCH_ROWS →
      (forIn (m := Id) hs (none, flb, wr, ur, ulr) ourOuter).run.1 = none →
      ∃ flb' wr' ur' ulr',
        (forIn (m := Id) hs (none, flb, wr, ur, ulr) ourOuter).run = (none, flb', wr', ur', ulr') ∧
        flb' = flb + (hs.map (Admissible.headerRows (fun c => max c.graph.lookups.size 1) sys)).sum ∧
        wr' = wr + (hs.map (Admissible.headerRows (fun c => max 1 (policy.circuitRowWeight c)) sys)).sum ∧
        ur' = ur + (hs.map (Admissible.headerRows (fun _ => 1) sys)).sum ∧
        ulr' = ulr + (hs.map (Admissible.headerRows (fun c => c.graph.lookups.size) sys)).sum ∧
        wr' ≤ MAX_BATCH_ROWS ∧
        flb' < Goldilocks.order ∧
        ∀ hdr ∈ hs,
          hdr.active.size = sys.circuits.size ∧
          !(activeIndices hdr.active).isEmpty ∧
          hdr.logDegrees.size = (activeIndices hdr.active).length ∧
          v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr = true ∧
          ∀ p ∈ (activeIndices hdr.active).zipIdx,
            minLogDegree ≤ hdr.logDegrees.getD p.2 0 ∧
            hdr.logDegrees.getD p.2 0 ≤ maxLogDeg ∧
            ((sys.circuits.getD p.1 default).preprocessedHeight = 0 ∨
             (sys.circuits.getD p.1 default).preprocessedHeight = 2 ^ hdr.logDegrees.getD p.2 0) := by
    intro hs
    induction hs with
    | nil =>
      intro flb wr ur ulr hflb hwr _
      exact ⟨flb, wr, ur, ulr, rfl, by simp, by simp, by simp, by simp, hwr, hflb,
        fun _ hmem => by cases hmem⟩
    | cons hdr rest ih =>
      intro flb wr ur ulr hflb hwr hnone
      rw [List.forIn_cons] at hnone ⊢
      simp only [Id.run_bind, ourOuter] at hnone ⊢
      by_cases hactSz : (hdr.active.size != sys.circuits.size) = true
      · simp only [hactSz, ↓reduceIte, Id.run_pure] at hnone; cases hnone
      · simp only [hactSz] at hnone
        by_cases hactOk : ((activeIndices hdr.active).isEmpty ||
            hdr.logDegrees.size != (activeIndices hdr.active).length) = true
        · simp only [hactOk, ↓reduceIte] at hnone; cases hnone
        · simp only [hactOk] at hnone
          simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hactSz hactOk
          cases hr1 : (forIn (m := Id) (activeIndices hdr.active).zipIdx (none, flb, wr, ur, ulr) _).run.1 with
          | some b =>
            simp only [hr1] at hnone
            cases hnone
          | none =>
            simp only [hr1] at hnone
            by_cases htensorBad : (!v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr) = true
            · simp only [htensorBad, ↓reduceIte] at hnone; cases hnone
            · simp only [htensorBad] at hnone
              have htensor : v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr = true := by
                cases ht : v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr
                · exact absurd (by simp [ht]) htensorBad
                · rfl
              obtain ⟨flb1, wr1, ur1, ulr1, hspec, hrun1⟩ :=
                forIn_shard_loop_eq policy minLogDegree maxLogDeg sys hdr
                  (activeIndices hdr.active).zipIdx flb wr ur ulr hr1
              rw [hrun1] at hnone
              obtain ⟨hpAll, hflb1, hwr1, hur1, hulr1, hneEnd⟩ :=
                v7ShardLoopSpec_sound policy minLogDegree maxLogDeg sys hdr
                  (activeIndices hdr.active).zipIdx flb wr ur ulr flb1 wr1 ur1 ulr1 hspec
              have hzipNe : (activeIndices hdr.active).zipIdx ≠ [] := by
                intro hnil
                have hlen : (activeIndices hdr.active).zipIdx.length = 0 := by rw [hnil]; rfl
                rw [List.length_zipIdx] at hlen
                have hempty : (activeIndices hdr.active).isEmpty = true := by
                  cases ha : activeIndices hdr.active with
                  | nil => rfl
                  | cons _ _ => simp [ha] at hlen
                exact hactOk.1 hempty
              obtain ⟨hwr1Le, hflb1Lt⟩ := hneEnd hzipNe
              obtain ⟨flb', wr', ur', ulr', hrunRest, hflb', hwr', hur', hulr', hwr'Le, hflb'Lt, hrestAll⟩ :=
                ih flb1 wr1 ur1 ulr1 hflb1Lt hwr1Le hnone
              refine ⟨flb', wr', ur', ulr', ?_, ?_, ?_, ?_, ?_, hwr'Le, hflb'Lt, fun hdr' hmem => ?_⟩
              · have hactSzF : (hdr.active.size != sys.circuits.size) = false := by simp [hactSz]
                have hactOkF : ((activeIndices hdr.active).isEmpty ||
                    hdr.logDegrees.size != (activeIndices hdr.active).length) = false := by
                  have heF : (activeIndices hdr.active).isEmpty = false := Bool.eq_false_iff.mpr hactOk.1
                  simp [heF, hactOk.2]
                have hrun1' : (forIn (m := Id) (activeIndices hdr.active).zipIdx
                    (none, flb, wr, ur, ulr) (ourInner hdr)).run = (none, flb1, wr1, ur1, ulr1) := hrun1
                simp only [hactSzF, hactOkF, htensor, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
                  hrun1', Id.run_pure]
                exact hrunRest
              · simp only [List.map_cons, List.sum_cons, hflb', hflb1, Admissible.headerRows]; omega
              · simp only [List.map_cons, List.sum_cons, hwr', hwr1, Admissible.headerRows]; omega
              · simp only [List.map_cons, List.sum_cons, hur', hur1, Admissible.headerRows]; omega
              · simp only [List.map_cons, List.sum_cons, hulr', hulr1, Admissible.headerRows]; omega
              · rcases List.mem_cons.mp hmem with rfl | htl
                · exact ⟨hactSz, by simp [Bool.eq_false_iff.mpr hactOk.1], hactOk.2, htensor, hpAll⟩
                · exact hrestAll hdr' htl
  -- Connect `Array.forIn` in `h` to `List.forIn` on `headers.toList` and normalize the loop body via `list_forIn_congr`
  rw [← Array.forIn_toList] at h
  rw [list_forIn_congr pb.batch.preamble.headers.toList
      (none, totalClaims + pb.batch.preamble.messages.size, 0, 0, 0) _ ourOuter (by
        intro hdr st
        dsimp only [ourOuter, ourInner]
        by_cases h1 : (hdr.active.size != sys.circuits.size) = true
        · simp only [h1, ↓reduceIte]
        simp only [h1]
        by_cases h2 : ((activeIndices hdr.active).isEmpty ||
            hdr.logDegrees.size != (activeIndices hdr.active).length) = true
        · simp only [h2, ↓reduceIte]
        simp only [h2]
        have hinnerEq :
            (forIn (m := Id) (activeIndices hdr.active).zipIdx
              (none, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2) fun x __s =>
              if (decide (hdr.logDegrees.getD x.2 0 < minLogDegree) ||
                  decide (hdr.logDegrees.getD x.2 0 > maxLogDeg)) = true then
                pure (ForInStep.done (some false, __s.2.1, __s.2.2.1, __s.2.2.2.1, __s.2.2.2.2))
              else
                let c := sys.circuits.getD x.1 default
                let height := 1 <<< hdr.logDegrees.getD x.2 0
                if (c.preprocessedHeight != 0 && c.preprocessedHeight != height) = true then
                  pure (ForInStep.done (some false, __s.2.1, __s.2.2.1, __s.2.2.2.1, __s.2.2.2.2))
                else
                  let wr1 := __s.2.2.1 + height * max 1 (policy.circuitRowWeight c)
                  if wr1 > MAX_BATCH_ROWS then
                    pure (ForInStep.done (some false, __s.2.1, wr1, __s.2.2.2.1, __s.2.2.2.2))
                  else
                    let ur1 := __s.2.2.2.1 + height
                    let ulr1 := __s.2.2.2.2 + height * c.graph.lookups.size
                    let flb1 := __s.2.1 + height * max c.graph.lookups.size 1
                    if flb1 ≥ Goldilocks.order then
                      pure (ForInStep.done (some false, flb1, wr1, ur1, ulr1))
                    else pure (ForInStep.yield (none, flb1, wr1, ur1, ulr1))) =
            forIn (m := Id) (activeIndices hdr.active).zipIdx (none, st.2) (ourInner hdr) :=
          list_forIn_congr _ _ _ _ (fun ⟨ci, pos⟩ st2 => rfl)
        rw [hinnerEq]
        simp only [Bool.false_eq_true, ↓reduceIte, Id.run_bind]
        cases (forIn (m := Id) (activeIndices hdr.active).zipIdx (none, st.2) (ourInner hdr)).run.1 <;> rfl)] at h
  dsimp only [Bind.bind, Pure.pure, Id.run] at h
  cases hloopRes : (forIn (m := Id) pb.batch.preamble.headers.toList
      (none, totalClaims + pb.batch.preamble.messages.size, 0, 0, 0) ourOuter).run.1 with
  | some b =>
    have hfalseOnly : ∀ (hs : List (ShardHeader Goldilocks Digest64)) (flb wr ur ulr : Nat) (b : Bool),
        (forIn (m := Id) hs (none, flb, wr, ur, ulr) ourOuter).run.1 = some b → b = false := by
      intro hs
      induction hs with
      | nil => intro _ _ _ _ _ h1; cases h1
      | cons hdr rest ih =>
        intro flb wr ur ulr b h1
        rw [List.forIn_cons] at h1
        simp only [Id.run_bind, ourOuter] at h1
        by_cases hc1 : (hdr.active.size != sys.circuits.size) = true
        · simp only [hc1, ↓reduceIte, Id.run_pure] at h1; exact (Option.some.inj h1).symm
        simp only [hc1] at h1
        by_cases hc2 : ((activeIndices hdr.active).isEmpty ||
            hdr.logDegrees.size != (activeIndices hdr.active).length) = true
        · simp only [hc2, ↓reduceIte] at h1; exact (Option.some.inj h1).symm
        simp only [hc2] at h1
        have hinnerF : ∀ (xs : List (Nat × Nat)) (a1 a2 a3 a4 : Nat) (b0 : Bool),
            (forIn (m := Id) xs (none, a1, a2, a3, a4) (ourInner hdr)).run.1 = some b0 → b0 = false := by
          intro xs
          induction xs with
          | nil => intro _ _ _ _ _ h2; cases h2
          | cons p tl ih2 =>
            rcases p with ⟨ci, pos⟩
            intro a1 a2 a3 a4 b0 h2
            rw [List.forIn_cons] at h2
            simp only [Id.run_bind, ourInner] at h2
            by_cases hi1 : (decide (hdr.logDegrees.getD pos 0 < minLogDegree) ||
                decide (hdr.logDegrees.getD pos 0 > maxLogDeg)) = true
            · simp only [hi1, ↓reduceIte, Id.run_pure] at h2; exact (Option.some.inj h2).symm
            simp only [hi1] at h2
            by_cases hi2 : ((sys.circuits.getD ci default).preprocessedHeight != 0 &&
                (sys.circuits.getD ci default).preprocessedHeight != 1 <<< hdr.logDegrees.getD pos 0) = true
            · simp only [hi2, ↓reduceIte] at h2; exact (Option.some.inj h2).symm
            simp only [hi2] at h2
            by_cases hi3 : a2 + (1 <<< hdr.logDegrees.getD pos 0) *
                max 1 (policy.circuitRowWeight (sys.circuits.getD ci default)) > MAX_BATCH_ROWS
            · simp only [hi3, ↓reduceIte] at h2; exact (Option.some.inj h2).symm
            simp only [hi3, ↓reduceIte] at h2
            by_cases hi4 : a1 + (1 <<< hdr.logDegrees.getD pos 0) *
                max (sys.circuits.getD ci default).graph.lookups.size 1 ≥ Goldilocks.order
            · simp only [hi4, ↓reduceIte] at h2; exact (Option.some.inj h2).symm
            simp only [hi4, ↓reduceIte] at h2
            exact ih2 _ _ _ _ b0 h2
        cases hr0 : (forIn (m := Id) (activeIndices hdr.active).zipIdx (none, flb, wr, ur, ulr) (ourInner hdr)).run.1 with
        | some b0 =>
          simp only [hr0] at h1
          have hb0 := hinnerF _ _ _ _ _ b0 hr0
          rw [← Option.some.inj h1, hb0]
        | none =>
          simp only [hr0] at h1
          by_cases hc3 : (!v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr) = true
          · simp only [hc3, ↓reduceIte] at h1; exact (Option.some.inj h1).symm
          simp only [hc3] at h1
          exact ih _ _ _ _ b h1
    have hbf : b = false := hfalseOnly _ _ _ _ _ b hloopRes
    subst hbf
    dsimp only [Id.run] at hloopRes
    rw [hloopRes] at h
    cases h
  | none =>
    obtain ⟨flb', wr', ur', ulr', hrunAll, hflb', hwr', hur', hulr', hwr'Le, hflb'Lt, hhdrAll⟩ :=
      houter pb.batch.preamble.headers.toList (totalClaims + pb.batch.preamble.messages.size) 0 0 0
        (by omega) (Nat.zero_le _) hloopRes
    dsimp only [Id.run] at hrunAll
    rw [hrunAll] at h
    dsimp only at h
    obtain ⟨hcapsBad, h⟩ := hpeel h
    obtain ⟨hactOrd, h⟩ := hpeel h
    obtain ⟨hactBud, _⟩ := hpeel h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hcapsBad
    rw [Nat.zero_add] at hwr' hur' hulr'
    have hpreW : Admissible.preambleRows (fun c => max 1 (policy.circuitRowWeight c)) sys pb.batch.preamble = wr' :=
      hwr'.symm
    have hpreU : Admissible.preambleRows (fun _ => 1) sys pb.batch.preamble = ur' := hur'.symm
    have hpreL : Admissible.preambleRows (fun c => c.graph.lookups.size) sys pb.batch.preamble = ulr' := hulr'.symm
    have hpreF : totalClaims + pb.batch.preamble.messages.size +
        Admissible.preambleRows (fun c => max c.graph.lookups.size 1) sys pb.batch.preamble = flb' := hflb'.symm
    refine ⟨hshPos, hshLe, hprfEq, hmaxPos, hpairsPos, hforbF, hunseg, hfixAct, hclos,
      by rw [hpreW]; exact hwr'Le,
      Nat.pos_of_ne_zero hcapsBad.1.1,
      by rw [hpreU]; exact Nat.le_of_not_lt hcapsBad.1.2,
      by rw [hpreL]; exact Nat.le_of_not_lt hcapsBad.2,
      by rw [hpreF]; exact hflb'Lt,
      by rw [hpreL]; exact Nat.lt_of_not_ge hactOrd,
      by rw [hpreL]; exact Nat.le_of_not_lt hactBud,
      fun hdr hmem => hhdrAll hdr (Array.mem_toList_iff.mpr hmem)⟩

/-- Unpack EVERY runtime guard checked by `v7BatchPreambleOkWith` (`1 ≤ shards ≤ 4096`,
`Admissible.fixedActiveOk`, `checkClosurePairsV7`, weighted `MAX_BATCH_ROWS`, `V7_ROUND_BUDGET`
row / lookup-row / item-len budgets, LogUp `< Goldilocks.order`, and per-shard
`v7ShardLinearTensorCapOk`). -/
theorem v7BatchPreambleOkWith_sound {P : Type} {policy : V7RomPolicy} {isZk : Bool}
    {minLogDegree randomizerWidth : Nat} {sys : System Goldilocks Digest64}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (h : v7BatchPreambleOkWith policy isZk minLogDegree randomizerWidth sys pb = true) :
    let pre := pb.batch.preamble
    let headers := pre.headers
    let messages := pre.messages
    let shards := headers.size
    let maxLogDeg := v7MaxLogDegree sys.fri.logBlowup isZk
    let pairs := v7Pairs sys.fri.logBlowup
    let totalClaims := headers.foldl (fun acc h => acc + h.claims.size) 0
    let weightedRows := Admissible.preambleRows (fun c => max 1 (policy.circuitRowWeight c)) sys pre
    let unweightedRows := Admissible.preambleRows (fun _ => 1) sys pre
    let unweightedLookupRows := Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre
    let fieldLookupBudget := totalClaims + messages.size +
      Admissible.preambleRows (fun c => max c.graph.lookups.size 1) sys pre
    let lenKey := max V7_MIN_MESSAGE_LEN (sys.circuits.foldl (fun acc c =>
      c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0)
    let maxItems := min (V7_ROUND_BUDGET / (2 * lenKey)) (Goldilocks.order - 1)
    let lookupRowsCap := maxItems - V7_FIXED_ITEMS
    let maxClaimLen := headers.foldl (fun acc h =>
      h.claims.foldl (fun a cl => max a cl.size) acc) 0
    let maxLen := max lenKey maxClaimLen
    let actualItems := totalClaims + messages.size + unweightedLookupRows
    1 ≤ shards ∧ shards ≤ V7_MAX_BATCH_SHARDS ∧
    pb.batch.proofs.size = shards ∧
    0 < maxLogDeg ∧ 0 < pairs ∧
    policy.hasForbiddenMemseg sys.circuits = false ∧
    (shards = 1 ∨ policy.hasUnsegmentedRom sys.circuits = false) ∧
    Admissible.fixedActiveOk sys pre = true ∧
    checkClosurePairsV7 (policy.romWidths sys.circuits) shards messages = true ∧
    weightedRows ≤ MAX_BATCH_ROWS ∧
    0 < lookupRowsCap ∧
    unweightedRows ≤ min (V7_ROUND_BUDGET / pairs) MAX_BATCH_ROWS ∧
    unweightedLookupRows ≤ lookupRowsCap ∧
    fieldLookupBudget < Goldilocks.order ∧
    actualItems < Goldilocks.order ∧
    2 * actualItems * maxLen ≤ V7_ROUND_BUDGET ∧
    (∀ hdr ∈ headers,
      hdr.active.size = sys.circuits.size ∧
      !(activeIndices hdr.active).isEmpty ∧
      hdr.logDegrees.size = (activeIndices hdr.active).length ∧
      v7ShardLinearTensorCapOk isZk randomizerWidth sys hdr = true ∧
      ∀ p ∈ (activeIndices hdr.active).zipIdx,
        minLogDegree ≤ hdr.logDegrees.getD p.2 0 ∧
        hdr.logDegrees.getD p.2 0 ≤ maxLogDeg ∧
        ((sys.circuits.getD p.1 default).preprocessedHeight = 0 ∨
         (sys.circuits.getD p.1 default).preprocessedHeight = 2 ^ hdr.logDegrees.getD p.2 0)) := by
  have hc := v7BatchPreambleOkWith_sound_core h
  have hclLe := totalClaims_le_rectClaims pb.batch.preamble.headers
  have hactLe : pb.batch.preamble.headers.foldl (fun acc h => acc + h.claims.size) 0 +
      pb.batch.preamble.messages.size +
      Admissible.preambleRows (fun c => c.graph.lookups.size) sys pb.batch.preamble ≤
      pb.batch.preamble.headers.size *
        max 1 (pb.batch.preamble.headers.foldl (fun acc h => max acc h.claims.size) 0) +
      pb.batch.preamble.messages.size +
      Admissible.preambleRows (fun c => c.graph.lookups.size) sys pb.batch.preamble := by omega
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    lt_of_le_of_lt hactLe hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hactLe)).trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## 4. Executed Verifier Guard Theorems (`verifyProtocolV7Bytes`, `verifyProtocolV7ZkBytes`, `verifyV7EnvelopeBytes`) -/

/-- **Executed Transparent `v7` Verifier Guard Theorem (`verifyProtocolV7Bytes_sound_guards`):**
From `V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true`, extracts EVERY
key, preamble, claim-binding, PoW, and pinned STARK check executed by the shipped verifier,
including `Cryptix.CertiFRI.Stark.verifyBatchPinned true v7InputMmcs v7FriMmcs ... = true`. -/
theorem verifyProtocolV7Bytes_sound_guards {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    ∃ (k : DecodedV7Key) (expected : Array (Array Goldilocks))
      (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
        v7InputMmcs.MultiProof v7FriMmcs.MultiProof),
      V7PureVerifier.decodeV7Key vkBytes = some k ∧
      decodeClaims claimsBytes = some expected ∧
      decodeV7ProofBytes proofBytes = some pb ∧
      -- Key guards
      meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      Ix.Cert.V7.meetsCdhz25Floor (friToV7Params k.sys.fri) = true ∧
      1 < k.sys.fri.maxLogArity ∧
      k.sys.maxLogDegree = v7MaxLogDegree k.sys.fri.logBlowup false ∧
      Admissible.fixedOk k.sys = true ∧
      admissibleHeightOkV7 false 0 k.sys = true ∧
      Admissible.mainWidthOk k.sys = true ∧
      Admissible.lookupsPlainOk k.sys = true ∧
      k.sys.admissible = true ∧
      pinningOkV7 false k.sys = true ∧
      V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      (∀ c ∈ k.sys.circuits,
        c.graph.zeros.all (fun z => decide (z < Admissible.plainPrefixLen c.graph.nodes)) = true) ∧
      (∃ circuits : Array KeyCircuit,
        ∃ hcsz : circuits.size = k.sys.circuits.size,
        ∀ i (hi : i < circuits.size),
          (k.sys.circuits[i]'(hcsz ▸ hi)).graph = (circuits[i]'hi).graph ∧
          v7KeyCircuitValidated k.sys.fri.logBlowup false (circuits[i]'hi)) ∧
      -- Preamble guards
      V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pb = true ∧
      1 ≤ pb.batch.preamble.headers.size ∧
      pb.batch.preamble.headers.size ≤ V7_MAX_BATCH_SHARDS ∧
      pb.batch.proofs.size = pb.batch.preamble.headers.size ∧
      Admissible.fixedActiveOk k.sys pb.batch.preamble = true ∧
      checkClosurePairsV7 (V7PureVerifier.ixV7RomPolicy.romWidths k.sys.circuits)
        pb.batch.preamble.headers.size pb.batch.preamble.messages = true ∧
      Admissible.preambleRows (fun c => max 1 (V7PureVerifier.ixV7RomPolicy.circuitRowWeight c)) k.sys pb.batch.preamble ≤
        MAX_BATCH_ROWS ∧
      (∀ hdr ∈ pb.batch.preamble.headers, v7ShardLinearTensorCapOk false 0 k.sys hdr = true) ∧
      -- Claim binding & canonical PoW
      pb.batch.preamble.headers.foldl (fun acc hdr => acc ++ hdr.claims) #[] = expected ∧
      (pb.batch.proofs.all fun p =>
        (k.sys.fri.commitPowBits != 0 || p.openingProof.commitPowWitnesses.all (· == 0)) &&
        (k.sys.fri.queryPowBits != 0 || p.openingProof.queryPowWitness == 0)) = true ∧
      -- Executed multi-arity pinned batch STARK verifier acceptance
      (∃ (σ : Type) (chal : Challenger σ Goldilocks GoldilocksExt5 Digest64) (init : σ),
        Cryptix.CertiFRI.Stark.verifyBatchPinned true v7InputMmcs v7FriMmcs chal init k.sys pb = true) := by
  unfold V7PureVerifier.verifyProtocolV7Bytes verifyProtocolV7BytesWith at hacc
  split at hacc; · cases hacc
  rename_i hle
  cases hvk : decodeV7KeyWith V7PureVerifier.ixV7RomPolicy vkBytes with
  | none => simp [hvk] at hacc
  | some k =>
    cases hcl : decodeClaims claimsBytes with
    | none => simp [hvk, hcl] at hacc
    | some expected =>
      simp only [hvk, hcl] at hacc
      have hkey := decodeV7KeyWith_sound_guards hvk
      have hmla : 1 < k.sys.fri.maxLogArity := (meetsCdhz25FloorFri_cases hkey.2.1).2.2.2.2.1
      cases hpb : decodeV7ProofBytes proofBytes with
      | none =>
        have h' : (match decodeV7ProofBytes proofBytes with | some _ => _ | none => false) = true := hacc
        rw [hpb] at h'
        cases h'
      | some pb =>
        have h' :
          (match decodeV7ProofBytes proofBytes with
           | some pb =>
             v7BatchPreambleOkWith V7PureVerifier.ixV7RomPolicy false 0 0 k.sys pb
               && decide (pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = expected)
               && (pb.batch.proofs.all fun p =>
                    (k.sys.fri.commitPowBits != 0 || p.openingProof.commitPowWitnesses.all (· == 0))
                      && (k.sys.fri.queryPowBits != 0 || p.openingProof.queryPowWitness == 0))
               && verifyBatchPinned (decide (1 < k.sys.fri.maxLogArity)) v7InputMmcs v7FriMmcs _ _ k.sys pb
           | none => false) = true := hacc
        rw [hpb] at h'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
        obtain ⟨⟨⟨hpre, hclaimsEq⟩, hpow⟩, hbatch⟩ := h'
        have hpreG := v7BatchPreambleOkWith_sound hpre
        have hmaEq : decide (1 < k.sys.fri.maxLogArity) = true := decide_eq_true hmla
        rw [hmaEq] at hbatch
        obtain ⟨circuits, hcsz, hcAll⟩ := hkey.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨Nat.le_of_not_lt hle, k, expected, pb, hvk, rfl, rfl,
          hkey.2.1, hkey.2.2.1, hmla, hkey.2.2.2.1,
          hkey.2.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.2.2.1,
          hkey.2.2.2.2.2.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.2.2.2.2.1,
          hkey.2.2.2.2.2.2.2.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hkey.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ⟨circuits, hcsz, fun i hi => ⟨(hcAll i hi).1, (hcAll i hi).2.2.2.2.2.2.2⟩⟩,
          hpre, hpreG.1, hpreG.2.1, hpreG.2.2.1,
          hpreG.2.2.2.2.2.2.2.1, hpreG.2.2.2.2.2.2.2.2.1, hpreG.2.2.2.2.2.2.2.2.2.1,
          fun hdr hmem => (hpreG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hdr hmem).2.2.2.1,
          hclaimsEq, hpow, _, _, _, hbatch⟩

private theorem and4_bool_true {a b c d : Bool} (h : (a && b && c && d) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem pack_zk_chal_guards {σ : Type}
    {chal : Challenger σ Goldilocks GoldilocksExt5 Digest64} {init : σ}
    {hp : HidingParams} {sys : System Goldilocks Digest64}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
      v7ZkInputMmcs.MultiProof v7ZkFriMmcs.MultiProof}
    (hmsgOk :
      let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage sys pb.batch.preamble))
      let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
      (messagesAccumulator lc.1 lc.2.1
        (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hz0Ok : chal.ok (chal.sampleExt (chal.observeAll init (batchFirstMessage sys pb.batch.preamble))).2 = true)
    (hlcOk : chal.ok (lookupChallenges chal (chal.observeAll
      (chal.sampleExt (chal.observeAll init (batchFirstMessage sys pb.batch.preamble))).2
      (pinnedMessage pb.pinned))).2.2 = true)
    (hresZero :
      let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage sys pb.batch.preamble))
      let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
      let messages := messagesAccumulator lc.1 lc.2.1
        (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
      pb.batch.proofs.foldl (fun total proof => total + residual proof) messages.2 = 0)
    (hshardsClean :
      let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage sys pb.batch.preamble))
      let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
      (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all (fun (pair, shard) =>
        let header := pair.1
        let proof := pair.2
        let acc := claimsAccumulator lc.1 lc.2.1 header.claims
        let ch := mainChallenges chal (chal.observe lc.2.2 (observeNat shard)) proof
        shapeOkZk hp sys proof &&
        header.active == proof.active &&
        header.stage1Commit == proof.stage1Commit &&
        header.logDegrees == proof.logDegrees &&
        acc.1 &&
        chal.ok ch.state &&
        zetaOkZk sys proof ch.zeta &&
        constraintsOkZk sys proof lc.1 lc.2.1 acc.2 ch.alpha ch.zeta) = true)
    (hshardsFri :
      let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage sys pb.batch.preamble))
      let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
      ∀ pair shard, (pair, shard) ∈ (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx →
        let proof := pair.2
        let ch := mainChallenges chal (chal.observe lc.2.2 (observeNat shard)) proof
        ∃ claims : Array (CommitmentOpening GoldilocksExt5 Digest64),
          tensorCapOk sys.fri (claimShape claims) = true ∧
          verifyClaimsFromTensorMultiArity v7ZkInputMmcs v7ZkFriMmcs chal
            ch.state sys.fri claims proof.openingProof = true) :
    ∃ (σ' : Type) (chal' : Challenger σ' Goldilocks GoldilocksExt5 Digest64) (init' : σ'),
      let z0 := chal'.sampleExt (chal'.observeAll init' (batchFirstMessage sys pb.batch.preamble))
      let lc := lookupChallenges chal' (chal'.observeAll z0.2 (pinnedMessage pb.pinned))
      let messages := messagesAccumulator lc.1 lc.2.1
        (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
      chal'.ok z0.2 = true ∧
      chal'.ok lc.2.2 = true ∧
      messages.1 = true ∧
      pb.batch.proofs.foldl (fun total proof => total + residual proof) messages.2 = 0 ∧
      (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all (fun (pair, shard) =>
        let header := pair.1
        let proof := pair.2
        let acc := claimsAccumulator lc.1 lc.2.1 header.claims
        let ch := mainChallenges chal' (chal'.observe lc.2.2 (observeNat shard)) proof
        shapeOkZk hp sys proof &&
        header.active == proof.active &&
        header.stage1Commit == proof.stage1Commit &&
        header.logDegrees == proof.logDegrees &&
        acc.1 &&
        chal'.ok ch.state &&
        zetaOkZk sys proof ch.zeta &&
        constraintsOkZk sys proof lc.1 lc.2.1 acc.2 ch.alpha ch.zeta) = true ∧
      (∀ pair shard, (pair, shard) ∈ (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx →
        let proof := pair.2
        let ch := mainChallenges chal' (chal'.observe lc.2.2 (observeNat shard)) proof
        ∃ claims : Array (CommitmentOpening GoldilocksExt5 Digest64),
          tensorCapOk sys.fri (claimShape claims) = true ∧
          verifyClaimsFromTensorMultiArity v7ZkInputMmcs v7ZkFriMmcs chal'
            ch.state sys.fri claims proof.openingProof = true) :=
  ⟨σ, chal, init, hz0Ok, hlcOk, hmsgOk, hresZero, hshardsClean, hshardsFri⟩

/-- **Executed Hiding `v7-zk` Verifier Guard Theorem (`verifyProtocolV7ZkBytes_sound_guards`):**
From `V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true`, extracts EVERY
ZK key (layout `9`, `fixedOuterShape = 1`, `8 ≤ randomizerWidth`, `minLogDegree ≤ v7MaxLogDegree`),
preamble, claim-binding, PoW, AND unfolded `verifyBatchPinnedZk` guard including explicit
challenger health (`z0.2.ok = true`, `lc.2.2.ok = true`, `∀ shard, ch.state.ok = true`), per-shard
`tensorCapOk`, and executed `verifyClaimsFromTensorMultiArity v7ZkInputMmcs v7ZkFriMmcs ... = true`. -/
theorem verifyProtocolV7ZkBytes_sound_guards {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    ∃ (k : DecodedV7ZkKey) (expected : Array (Array Goldilocks))
      (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
        v7ZkInputMmcs.MultiProof v7ZkFriMmcs.MultiProof),
      V7PureVerifier.decodeV7ZkKey vkBytes = some k ∧
      decodeClaims claimsBytes = some expected ∧
      decodeV7ZkProofBytes proofBytes = some pb ∧
      -- Layout 9 & ZK key guards
      (∃ rest, u16 vkBytes.data.toList = some (9, rest)) ∧
      meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      Ix.Cert.V7.meetsCdhz25Floor (friToV7Params k.sys.fri) = true ∧
      1 < k.sys.fri.maxLogArity ∧
      8 ≤ k.hidingParams.randomizerWidth ∧
      k.hidingParams.minLogDegree ≤ v7MaxLogDegree k.sys.fri.logBlowup true ∧
      k.sys.maxLogDegree = v7MaxLogDegree k.sys.fri.logBlowup true ∧
      Admissible.fixedOk k.sys = true ∧
      admissibleHeightOkV7 true k.hidingParams.minLogDegree k.sys = true ∧
      Admissible.mainWidthOk k.sys = true ∧
      Admissible.lookupsPlainOk k.sys = true ∧
      pinningOkV7 true k.sys = true ∧
      V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      (∀ c ∈ k.sys.circuits,
        c.graph.zeros.all (fun z => decide (z < Admissible.plainPrefixLen c.graph.nodes)) = true) ∧
      (∃ circuits : Array KeyCircuit,
        ∃ hcsz : circuits.size = k.sys.circuits.size,
        ∀ i (hi : i < circuits.size),
          (k.sys.circuits[i]'(hcsz ▸ hi)).graph = (circuits[i]'hi).graph ∧
          v7KeyCircuitValidated k.sys.fri.logBlowup true (circuits[i]'hi)) ∧
      -- Preamble guards
      V7PureVerifier.v7BatchPreambleOk true k.hidingParams.minLogDegree
        k.hidingParams.randomizerWidth k.sys pb = true ∧
      1 ≤ pb.batch.preamble.headers.size ∧
      pb.batch.preamble.headers.size ≤ V7_MAX_BATCH_SHARDS ∧
      pb.batch.proofs.size = pb.batch.preamble.headers.size ∧
      Admissible.fixedActiveOk k.sys pb.batch.preamble = true ∧
      checkClosurePairsV7 (V7PureVerifier.ixV7RomPolicy.romWidths k.sys.circuits)
        pb.batch.preamble.headers.size pb.batch.preamble.messages = true ∧
      Admissible.preambleRows (fun c => max 1 (V7PureVerifier.ixV7RomPolicy.circuitRowWeight c)) k.sys pb.batch.preamble ≤
        MAX_BATCH_ROWS ∧
      (∀ hdr ∈ pb.batch.preamble.headers,
        v7ShardLinearTensorCapOk true k.hidingParams.randomizerWidth k.sys hdr = true) ∧
      -- Claim binding & canonical PoW
      pb.batch.preamble.headers.foldl (fun acc hdr => acc ++ hdr.claims) #[] = expected ∧
      (pb.batch.proofs.all fun p =>
        (k.sys.fri.commitPowBits != 0 || p.openingProof.commitPowWitnesses.all (· == 0)) &&
        (k.sys.fri.queryPowBits != 0 || p.openingProof.queryPowWitness == 0)) = true ∧
      -- Executed `verifyBatchPinnedZk` guards + `v7Challenger.ok = true` + multi-arity FRI check
      pinsOk k.sys pb.batch.preamble pb.pinned = true ∧
      (∃ (σ : Type) (chal : Challenger σ Goldilocks GoldilocksExt5 Digest64) (init : σ),
        let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage k.sys pb.batch.preamble))
        let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
        let messages := messagesAccumulator lc.1 lc.2.1
          (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
        chal.ok z0.2 = true ∧
        chal.ok lc.2.2 = true ∧
        messages.1 = true ∧
        pb.batch.proofs.foldl (fun total proof => total + residual proof) messages.2 = 0 ∧
        (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all (fun (pair, shard) =>
          let header := pair.1
          let proof := pair.2
          let acc := claimsAccumulator lc.1 lc.2.1 header.claims
          let ch := mainChallenges chal (chal.observe lc.2.2 (observeNat shard)) proof
          shapeOkZk k.hidingParams k.sys proof &&
          header.active == proof.active &&
          header.stage1Commit == proof.stage1Commit &&
          header.logDegrees == proof.logDegrees &&
          acc.1 &&
          chal.ok ch.state &&
          zetaOkZk k.sys proof ch.zeta &&
          constraintsOkZk k.sys proof lc.1 lc.2.1 acc.2 ch.alpha ch.zeta) = true ∧
        (∀ pair shard, (pair, shard) ∈ (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx →
          let proof := pair.2
          let ch := mainChallenges chal (chal.observe lc.2.2 (observeNat shard)) proof
          ∃ claims : Array (CommitmentOpening GoldilocksExt5 Digest64),
            tensorCapOk k.sys.fri (claimShape claims) = true ∧
            verifyClaimsFromTensorMultiArity v7ZkInputMmcs v7ZkFriMmcs chal
              ch.state k.sys.fri claims proof.openingProof = true)) ∧
      -- Blinding lower bound (`v7ZkMinLogDegreeOk` / `Stark.minZkLogDegree`)
      v7ZkMinLogDegreeOk k.sys.fri.numQueries k.sys.fri.maxLogArity k.hidingParams.minLogDegree = true ∧
      Stark.minZkLogDegree k.sys.fri.numQueries 5 k.sys.fri.maxLogArity ≤ k.hidingParams.minLogDegree := by
  unfold V7PureVerifier.verifyProtocolV7ZkBytes verifyProtocolV7ZkBytesWith at hacc
  split at hacc; · cases hacc
  rename_i hle
  cases hvk : decodeV7ZkKeyWith V7PureVerifier.ixV7RomPolicy vkBytes with
  | none => simp [hvk] at hacc
  | some k =>
    cases hcl : decodeClaims claimsBytes with
    | none => simp [hvk, hcl] at hacc
    | some expected =>
      simp only [hvk, hcl] at hacc
      have hkey := decodeV7ZkKeyWith_sound_guards hvk
      have hmla : 1 < k.sys.fri.maxLogArity := (meetsCdhz25FloorFri_cases hkey.2.1).2.2.2.2.1
      have hmaTrue : decide (1 < k.sys.fri.maxLogArity) = true := decide_eq_true hmla
      cases hpb : decodeV7ZkProofBytes proofBytes with
      | none =>
        have h' : (match decodeV7ZkProofBytes proofBytes with | some _ => _ | none => false) = true := hacc
        rw [hpb] at h'
        cases h'
      | some pb =>
        have h' : (match decodeV7ZkProofBytes proofBytes with | some x => _ | none => false) = true := hacc
        rw [hpb] at h'
        obtain ⟨hpre, hclaimsEqB, hpow, hbatch⟩ := and4_bool_true h'
        have hclaimsEq : pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = expected :=
          of_decide_eq_true hclaimsEqB
        have hbatch' :
            (pb.batch.preamble.headers.size != 0 &&
             pb.batch.preamble.headers.size == pb.batch.proofs.size &&
             pinsOk k.sys pb.batch.preamble pb.pinned && _) = true := hbatch
        obtain ⟨_, _, hpins, hrest⟩ := and4_bool_true hbatch'
        dsimp only at hrest
        simp only [Bool.and_eq_true, beq_iff_eq] at hrest
        obtain ⟨⟨hz0Ok, hlcOk⟩, ⟨⟨hmsgOk, hshardsAll⟩, hresZero⟩⟩ := hrest
        rw [List.all_eq_true] at hshardsAll
        have hpreG := v7BatchPreambleOkWith_sound hpre
        obtain ⟨⟨circuits, hcsz, hcAll⟩, hminOk, hminGe⟩ := hkey.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨Nat.le_of_not_lt hle, k, expected, pb, hvk, rfl, rfl,
          hkey.1, hkey.2.1, hkey.2.2.1, hmla, hkey.2.2.2.1, hkey.2.2.2.2.1,
          hkey.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.2.2.1,
          hkey.2.2.2.2.2.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.2.2.2.2.1,
          hkey.2.2.2.2.2.2.2.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hkey.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ⟨circuits, hcsz, fun i hi => ⟨(hcAll i hi).1, (hcAll i hi).2.2.2.2.2.2.2⟩⟩,
          hpre, hpreG.1, hpreG.2.1, hpreG.2.2.1,
          hpreG.2.2.2.2.2.2.2.1, hpreG.2.2.2.2.2.2.2.2.1, hpreG.2.2.2.2.2.2.2.2.2.1,
          fun hdr hmem => (hpreG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hdr hmem).2.2.2.1,
          hclaimsEq, hpow, hpins,
          pack_zk_chal_guards (hp := k.hidingParams) hmsgOk hz0Ok hlcOk hresZero
            (List.all_eq_true.mpr (fun ⟨⟨header, proof⟩, shard⟩ hx => by
              have hx' := hshardsAll ((header, proof), shard) hx
              simp only [Bool.and_eq_true] at hx' ⊢
              exact ⟨⟨⟨⟨⟨⟨⟨hx'.1.1.1.1, hx'.1.1.1.2⟩, hx'.1.1.2⟩, hx'.1.2⟩, hx'.2.1⟩,
                hx'.2.2.1.1.1.1.1⟩, hx'.2.2.1.1.1.1.2⟩, hx'.2.2.2⟩))
            (fun pair shard hx => by
              have hx' := hshardsAll (pair, shard) hx
              simp only [Bool.and_eq_true] at hx'
              have hfri := hx'.2.2.1.2
              simp only [hmaTrue, ↓reduceIte] at hfri
              exact ⟨_, hx'.2.2.1.1.2, hfri⟩),
          hminOk, hminGe⟩

/-! ### Envelope Header Parity (`V7Header.decode` ↔ `verifyV7EnvelopeBytes`) -/

private theorem byteOrZero_eq_getBang {bs : ByteArray} {i : Nat} (hi : i < bs.size) :
    Ix.Crypto.Blake2b512.byteOrZero bs i = bs.get! i := by
  unfold Ix.Crypto.Blake2b512.byteOrZero
  simp only [hi, ↓reduceDIte]
  cases bs with
  | mk data =>
    exact (getElem!_pos data i hi).symm

private theorem readU16LE_toNat_eq {bs : ByteArray} (hsz : 8 ≤ bs.size) :
    (Ix.Cert.V7.readU16LE bs 6).toNat = (bs.get! 6).toNat + 256 * (bs.get! 7).toNat := by
  unfold Ix.Cert.V7.readU16LE
  rw [byteOrZero_eq_getBang (by omega), byteOrZero_eq_getBang (by omega)]
  have hpair : ∀ (x y : UInt8), (x.toUInt16 ||| (y.toUInt16 <<< 8)).toNat = x.toNat + 256 * y.toNat := by
    intro x y
    have hx : x.toNat < 256 := x.toBitVec.isLt
    have hy : y.toNat < 256 := y.toBitVec.isLt
    have hbv : (x.toUInt16 ||| (y.toUInt16 <<< 8)).toBitVec = BitVec.ofNat 16 (x.toNat + 256 * y.toNat) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi16
      have hsh8 : (y.toUInt16 <<< 8).toBitVec = BitVec.setWidth 16 y.toBitVec <<< (8 : Nat) := by
        rw [UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16]
        rfl
      rw [UInt16.toBitVec_or, hsh8, UInt8.toBitVec_toUInt16, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_ofNat]
      simp only [hi16, decide_true, Bool.true_and]
      by_cases hi8 : i < 8
      · simp only [hi8, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
        change x.toNat.testBit i = (x.toNat + 256 * y.toNat).testBit i
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h28 : 256 = 2 ^ i * 2 ^ (8 - i) := by
          rw [← pow_add, show i + (8 - i) = 8 by omega]; decide
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
        have hdiv : (x.toNat + 256 * y.toNat) / 2 ^ i = x.toNat / 2 ^ i + 2 ^ (8 - i) * y.toNat := by
          rw [h28, mul_assoc, Nat.add_mul_div_left _ _ hpos]
        have heven : 2 ^ (8 - i) % 2 = 0 := by
          rw [show 8 - i = (8 - i - 1) + 1 by omega, pow_succ]; omega
        rw [hdiv]
        have hmod : (x.toNat / 2 ^ i + 2 ^ (8 - i) * y.toNat) % 2 = (x.toNat / 2 ^ i) % 2 := by
          rw [Nat.add_mod, Nat.mul_mod, heven]; simp
        simp [hmod]
      · have hxF : x.toBitVec.getLsbD i = false := by
          change x.toNat.testBit i = false
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
        have hi8lt : i - 8 < 16 := by omega
        simp only [hi8, decide_false, Bool.not_false, hi8lt, decide_true, hxF,
          Bool.true_and, Bool.false_or]
        change y.toNat.testBit (i - 8) = (x.toNat + 256 * y.toNat).testBit i
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ i = 2 ^ 8 * 2 ^ (i - 8) := by
          rw [← pow_add, show 8 + (i - 8) = i by omega]
        rw [hpow, ← Nat.div_div_eq_div_mul, show (2 ^ 8 : Nat) = 256 by decide,
          Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [← UInt16.toNat_toBitVec, hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hpair (bs.get! 6) (bs.get! 7)

private theorem word64_shift_byte (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (k : Fin 8) :
    ((b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) |||
      (b7.toUInt64 <<< 56)) >>> (8 * k.val).toUInt64).toUInt8 =
    match k.val with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
    | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  have hge8 : ∀ (b : UInt8) (i : Nat), 8 ≤ i → b.toBitVec.getLsbD i = false := fun b i hi => by
    change b.toNat.testBit i = false
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by decide) hi))
  fin_cases k <;>
    (apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro bit;
     by_cases hbit : bit < 8
     · interval_cases bit <;>
         simp [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
           UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
     · simp [UInt64.toBitVec_toUInt8, hbit, hge8 _ bit (by omega)])

private theorem pushWord64_size (a : ByteArray) (w : UInt64) :
    (Ix.Crypto.Blake2b512.pushWord64 a w).size = a.size + 8 := by
  simp [Ix.Crypto.Blake2b512.pushWord64, ByteArray.size_push]

private theorem ba_getElem_push_lt (a : ByteArray) (b : UInt8) (idx : Nat) (h1 : idx < a.size) :
    (a.push b)[idx]'(by simp [ByteArray.size_push]; omega) = a[idx]'h1 := by
  cases a; exact Array.getElem_push_lt h1

private theorem ba_getElem_push_eq (a : ByteArray) (b : UInt8) (idx : Nat) (hEq : idx = a.size) :
    (a.push b)[idx]'(by simp [ByteArray.size_push, hEq]) = b := by
  subst hEq; cases a; exact Array.getElem_push_eq

private theorem pushWord64_getElem_lt (a : ByteArray) (w : UInt64) (idx : Nat) (h1 : idx < a.size) :
    (Ix.Crypto.Blake2b512.pushWord64 a w)[idx]'(by rw [pushWord64_size]; omega) = a[idx]'h1 := by
  unfold Ix.Crypto.Blake2b512.pushWord64
  rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
      ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
      ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
      ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
      ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
      ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
      ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
      ba_getElem_push_lt _ _ idx h1]

private theorem pushWord64_getElem_add (a : ByteArray) (w : UInt64) (idx : Nat) (k : Fin 8)
    (hidx : idx = a.size + k.val) :
    (Ix.Crypto.Blake2b512.pushWord64 a w)[idx]'(by rw [pushWord64_size]; omega) =
    (w >>> (8 * k.val).toUInt64).toUInt8 := by
  unfold Ix.Crypto.Blake2b512.pushWord64
  fin_cases k <;> dsimp only [Fin.val_mk, Fin.mk_zero, Fin.mk_one, Fin.val_zero, Fin.val_one, Fin.val_two] at hidx
  · rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_eq _ _ idx (by omega)]; rfl
  · rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_eq _ _ idx (by simp [ByteArray.size_push]; omega)]; rfl
  · rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_eq _ _ idx (by simp [ByteArray.size_push]; omega)]; rfl
  · rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_eq _ _ idx (by simp [ByteArray.size_push]; omega)]; rfl
  · rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_eq _ _ idx (by simp [ByteArray.size_push]; omega)]; rfl
  · rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_eq _ _ idx (by simp [ByteArray.size_push]; omega)]; rfl
  · rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_eq _ _ idx (by simp [ByteArray.size_push]; omega)]; rfl
  · rw [ba_getElem_push_eq _ _ idx (by simp [ByteArray.size_push]; omega)]; rfl

private theorem push8Words_getElem (a0 : ByteArray) (s0 : a0.size = 0)
    (w0 w1 w2 w3 w4 w5 w6 w7 : UInt64) (i : Nat) (hi : i < 64) :
    let a1 := Ix.Crypto.Blake2b512.pushWord64 a0 w0
    let a2 := Ix.Crypto.Blake2b512.pushWord64 a1 w1
    let a3 := Ix.Crypto.Blake2b512.pushWord64 a2 w2
    let a4 := Ix.Crypto.Blake2b512.pushWord64 a3 w3
    let a5 := Ix.Crypto.Blake2b512.pushWord64 a4 w4
    let a6 := Ix.Crypto.Blake2b512.pushWord64 a5 w5
    let a7 := Ix.Crypto.Blake2b512.pushWord64 a6 w6
    let a8 := Ix.Crypto.Blake2b512.pushWord64 a7 w7
    a8[i]'(by simp only [a8, a7, a6, a5, a4, a3, a2, a1, pushWord64_size, s0]; omega) =
    ((match i / 8 with
      | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3
      | 4 => w4 | 5 => w5 | 6 => w6 | _ => w7) >>> (8 * (i % 8)).toUInt64).toUInt8 := by
  intro a1 a2 a3 a4 a5 a6 a7 a8
  have s1 : a1.size = 8 := by rw [pushWord64_size, s0]
  have s2 : a2.size = 16 := by rw [pushWord64_size, s1]
  have s3 : a3.size = 24 := by rw [pushWord64_size, s2]
  have s4 : a4.size = 32 := by rw [pushWord64_size, s3]
  have s5 : a5.size = 40 := by rw [pushWord64_size, s4]
  have s6 : a6.size = 48 := by rw [pushWord64_size, s5]
  have s7 : a7.size = 56 := by rw [pushWord64_size, s6]
  have hq : i / 8 < 8 := by omega
  have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
  cases hdiv : i / 8 with
  | zero =>
    have h7 : a8[i]'(by rw [pushWord64_size, s7]; omega) = a7[i]'(by omega) := pushWord64_getElem_lt a7 w7 i (by omega)
    have h6 : a7[i]'(by omega) = a6[i]'(by omega) := pushWord64_getElem_lt a6 w6 i (by omega)
    have h5 : a6[i]'(by omega) = a5[i]'(by omega) := pushWord64_getElem_lt a5 w5 i (by omega)
    have h4 : a5[i]'(by omega) = a4[i]'(by omega) := pushWord64_getElem_lt a4 w4 i (by omega)
    have h3 : a4[i]'(by omega) = a3[i]'(by omega) := pushWord64_getElem_lt a3 w3 i (by omega)
    have h2 : a3[i]'(by omega) = a2[i]'(by omega) := pushWord64_getElem_lt a2 w2 i (by omega)
    have h1 : a2[i]'(by omega) = a1[i]'(by omega) := pushWord64_getElem_lt a1 w1 i (by omega)
    have h0 := pushWord64_getElem_add a0 w0 i ⟨i % 8, hr⟩ (by show i = a0.size + i % 8; omega)
    exact h7.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans (h1.trans h0))))))
  | succ q1 =>
    cases q1 with
    | zero =>
      have h7 : a8[i]'(by rw [pushWord64_size, s7]; omega) = a7[i]'(by omega) := pushWord64_getElem_lt a7 w7 i (by omega)
      have h6 : a7[i]'(by omega) = a6[i]'(by omega) := pushWord64_getElem_lt a6 w6 i (by omega)
      have h5 : a6[i]'(by omega) = a5[i]'(by omega) := pushWord64_getElem_lt a5 w5 i (by omega)
      have h4 : a5[i]'(by omega) = a4[i]'(by omega) := pushWord64_getElem_lt a4 w4 i (by omega)
      have h3 : a4[i]'(by omega) = a3[i]'(by omega) := pushWord64_getElem_lt a3 w3 i (by omega)
      have h2 : a3[i]'(by omega) = a2[i]'(by omega) := pushWord64_getElem_lt a2 w2 i (by omega)
      have h1 := pushWord64_getElem_add a1 w1 i ⟨i % 8, hr⟩ (by show i = a1.size + i % 8; omega)
      exact h7.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans h1)))))
    | succ q2 =>
      cases q2 with
      | zero =>
        have h7 : a8[i]'(by rw [pushWord64_size, s7]; omega) = a7[i]'(by omega) := pushWord64_getElem_lt a7 w7 i (by omega)
        have h6 : a7[i]'(by omega) = a6[i]'(by omega) := pushWord64_getElem_lt a6 w6 i (by omega)
        have h5 : a6[i]'(by omega) = a5[i]'(by omega) := pushWord64_getElem_lt a5 w5 i (by omega)
        have h4 : a5[i]'(by omega) = a4[i]'(by omega) := pushWord64_getElem_lt a4 w4 i (by omega)
        have h3 : a4[i]'(by omega) = a3[i]'(by omega) := pushWord64_getElem_lt a3 w3 i (by omega)
        have h2 := pushWord64_getElem_add a2 w2 i ⟨i % 8, hr⟩ (by show i = a2.size + i % 8; omega)
        exact h7.trans (h6.trans (h5.trans (h4.trans (h3.trans h2))))
      | succ q3 =>
        cases q3 with
        | zero =>
          have h7 : a8[i]'(by rw [pushWord64_size, s7]; omega) = a7[i]'(by omega) := pushWord64_getElem_lt a7 w7 i (by omega)
          have h6 : a7[i]'(by omega) = a6[i]'(by omega) := pushWord64_getElem_lt a6 w6 i (by omega)
          have h5 : a6[i]'(by omega) = a5[i]'(by omega) := pushWord64_getElem_lt a5 w5 i (by omega)
          have h4 : a5[i]'(by omega) = a4[i]'(by omega) := pushWord64_getElem_lt a4 w4 i (by omega)
          have h3 := pushWord64_getElem_add a3 w3 i ⟨i % 8, hr⟩ (by show i = a3.size + i % 8; omega)
          exact h7.trans (h6.trans (h5.trans (h4.trans h3)))
        | succ q4 =>
          cases q4 with
          | zero =>
            have h7 : a8[i]'(by rw [pushWord64_size, s7]; omega) = a7[i]'(by omega) := pushWord64_getElem_lt a7 w7 i (by omega)
            have h6 : a7[i]'(by omega) = a6[i]'(by omega) := pushWord64_getElem_lt a6 w6 i (by omega)
            have h5 : a6[i]'(by omega) = a5[i]'(by omega) := pushWord64_getElem_lt a5 w5 i (by omega)
            have h4 := pushWord64_getElem_add a4 w4 i ⟨i % 8, hr⟩ (by show i = a4.size + i % 8; omega)
            exact h7.trans (h6.trans (h5.trans h4))
          | succ q5 =>
            cases q5 with
            | zero =>
              have h7 : a8[i]'(by rw [pushWord64_size, s7]; omega) = a7[i]'(by omega) := pushWord64_getElem_lt a7 w7 i (by omega)
              have h6 : a7[i]'(by omega) = a6[i]'(by omega) := pushWord64_getElem_lt a6 w6 i (by omega)
              have h5 := pushWord64_getElem_add a5 w5 i ⟨i % 8, hr⟩ (by show i = a5.size + i % 8; omega)
              exact h7.trans (h6.trans h5)
            | succ q6 =>
              cases q6 with
              | zero =>
                have h7 : a8[i]'(by rw [pushWord64_size, s7]; omega) = a7[i]'(by omega) := pushWord64_getElem_lt a7 w7 i (by omega)
                have h6 := pushWord64_getElem_add a6 w6 i ⟨i % 8, hr⟩ (by show i = a6.size + i % 8; omega)
                exact h7.trans h6
              | succ q7 =>
                have hq7 : q7 = 0 := by omega
                subst hq7
                exact pushWord64_getElem_add a7 w7 i ⟨i % 8, hr⟩ (by show i = a7.size + i % 8; omega)

private theorem digest64_toBytes_getElem (d : Ix.Crypto.Blake2b512.Digest64) (i : Nat) (hi : i < 64) :
    d.toBytes[i]'(by rw [Ix.Crypto.Blake2b512.Digest64.toBytes_size]; exact hi) =
    ((match i / 8 with
      | 0 => d.w0 | 1 => d.w1 | 2 => d.w2 | 3 => d.w3
      | 4 => d.w4 | 5 => d.w5 | 6 => d.w6 | _ => d.w7) >>> (8 * (i % 8)).toUInt64).toUInt8 :=
  push8Words_getElem (ByteArray.emptyWithCapacity 64) rfl d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 i hi

private theorem digest64_ofBytesAt_toBytes_extract {bs : ByteArray} {off : Nat}
    (hoff : off + 64 ≤ bs.size) :
    ∃ d : Ix.Crypto.Blake2b512.Digest64,
      Ix.Crypto.Blake2b512.Digest64.ofBytesAt? bs off = some d ∧
      d.toBytes = bs.extract off (off + 64) := by
  unfold Ix.Crypto.Blake2b512.Digest64.ofBytesAt?
  simp only [hoff, ↓reduceIte]
  let d : Ix.Crypto.Blake2b512.Digest64 := {
    w0 := Ix.Crypto.Blake2b512.word64 bs off
    w1 := Ix.Crypto.Blake2b512.word64 bs (off + 8)
    w2 := Ix.Crypto.Blake2b512.word64 bs (off + 16)
    w3 := Ix.Crypto.Blake2b512.word64 bs (off + 24)
    w4 := Ix.Crypto.Blake2b512.word64 bs (off + 32)
    w5 := Ix.Crypto.Blake2b512.word64 bs (off + 40)
    w6 := Ix.Crypto.Blake2b512.word64 bs (off + 48)
    w7 := Ix.Crypto.Blake2b512.word64 bs (off + 56) }
  refine ⟨d, rfl, ?_⟩
  apply ByteArray.ext
  apply Array.ext
  · have hsz1 : d.toBytes.size = 64 := Ix.Crypto.Blake2b512.Digest64.toBytes_size d
    have hsz2 : (bs.extract off (off + 64)).size = 64 := by
      simp [ByteArray.size_extract]; omega
    exact hsz1.trans hsz2.symm
  · intro i hi1 hi2
    have hi64 : i < 64 := by
      have hsz2 : (bs.extract off (off + 64)).size = 64 := by
        simp [ByteArray.size_extract]; omega
      exact lt_of_lt_of_eq hi2 hsz2
    have hgetExt : (bs.extract off (off + 64)).data[i]'hi2 = bs[off + i]'(by omega) := by
      change (bs.extract off (off + 64))[i]'hi2 = bs[off + i]'(by omega)
      simp
    rw [hgetExt]
    exact (digest64_toBytes_getElem d i hi64).trans (by
      have hword64Byte : ∀ (base : Nat) (k : Fin 8) (hbase : base + 7 < bs.size),
          ((Ix.Crypto.Blake2b512.word64 bs base) >>> (8 * k.val).toUInt64).toUInt8 =
          bs[base + k.val]'(by omega) := by
        intro base k hbase
        unfold Ix.Crypto.Blake2b512.word64
        have hb0 : Ix.Crypto.Blake2b512.byteOrZero bs base = bs[base]'(by omega) := by
          unfold Ix.Crypto.Blake2b512.byteOrZero
          have hlt : base < bs.size := by omega
          simp only [hlt, ↓reduceDIte]
        have hb : ∀ (j : Nat) (hj : j < 8),
            Ix.Crypto.Blake2b512.byteOrZero bs (base + j) = bs[base + j]'(by omega) := by
          intro j hj
          unfold Ix.Crypto.Blake2b512.byteOrZero
          have hlt : base + j < bs.size := by omega
          simp only [hlt, ↓reduceDIte]
        rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
            hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega),
            word64_shift_byte]
        fin_cases k <;> rfl
      have hq : i / 8 < 8 := by omega
      have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
      cases hdiv : i / 8 with
      | zero =>
        have h1 := hword64Byte off ⟨i % 8, hr⟩ (by omega)
        simpa [d, show off + i % 8 = off + i by omega] using h1
      | succ q1 =>
        cases q1 with
        | zero =>
          have h1 := hword64Byte (off + 8) ⟨i % 8, hr⟩ (by omega)
          simpa [d, show off + 8 + i % 8 = off + i by omega] using h1
        | succ q2 =>
          cases q2 with
          | zero =>
            have h1 := hword64Byte (off + 16) ⟨i % 8, hr⟩ (by omega)
            simpa [d, show off + 16 + i % 8 = off + i by omega] using h1
          | succ q3 =>
            cases q3 with
            | zero =>
              have h1 := hword64Byte (off + 24) ⟨i % 8, hr⟩ (by omega)
              simpa [d, show off + 24 + i % 8 = off + i by omega] using h1
            | succ q4 =>
              cases q4 with
              | zero =>
                have h1 := hword64Byte (off + 32) ⟨i % 8, hr⟩ (by omega)
                simpa [d, show off + 32 + i % 8 = off + i by omega] using h1
              | succ q5 =>
                cases q5 with
                | zero =>
                  have h1 := hword64Byte (off + 40) ⟨i % 8, hr⟩ (by omega)
                  simpa [d, show off + 40 + i % 8 = off + i by omega] using h1
                | succ q6 =>
                  cases q6 with
                  | zero =>
                    have h1 := hword64Byte (off + 48) ⟨i % 8, hr⟩ (by omega)
                    simpa [d, show off + 48 + i % 8 = off + i by omega] using h1
                  | succ q7 =>
                    have hq7 : q7 = 0 := by omega
                    subst hq7
                    have h1 := hword64Byte (off + 56) ⟨i % 8, hr⟩ (by omega)
                    simpa [d, show off + 56 + i % 8 = off + i by omega] using h1)

private theorem except_if_throw {α : Type} {c : Prop} [Decidable c] {e : String}
    {k : Except String α} {r : α}
    (h : (if c then throw e else k) = .ok r) : ¬ c ∧ k = .ok r := by
  by_cases hc : c
  · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hc] at h; exact ⟨hc, h⟩

private theorem except_if_else_throw {α : Type} {c : Prop} [Decidable c] {e : String}
    {k : Except String α} {r : α}
    (h : (if c then k else throw e) = .ok r) : c ∧ k = .ok r := by
  by_cases hc : c
  · simp [hc] at h; exact ⟨hc, h⟩
  · simp [hc, throw, throwThe, MonadExceptOf.throw] at h

/-- **Executed Transparent `v7` (`F9 00 00 06`) Envelope Guard Theorem (`verifyV7EnvelopeBytes_sound_guards`):**
From `V7PureVerifier.verifyV7EnvelopeBytes false vkBytes claimsBytes envelope = .ok ()`, extracts:
- `141 ≤ envelope.size ≤ 141 + MAX_PROOF_BYTES`,
- `Ix.Cert.V7.V7Header.decode envelope = .ok hdr` (`hdr.zk = false`, `hdr.extDegree = .fp5`, `hdr.saltBytes = 0`),
- `V7PureVerifier.decodeV7Key vkBytes = some k` and `decodeClaims claimsBytes = some expected`,
- `hdr.shrinkerVkDigest64.toBytes = k.vkDigest64.toBytes`,
- `hdr.claimDigest64.toBytes = v7ClaimDigest64 expected`,
- exact FRI parameter equality between `hdr.params` and `k.sys.fri`, AND
- `V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes (envelope.extract 141 envelope.size) = true`! -/
theorem verifyV7EnvelopeBytes_sound_guards {vkBytes claimsBytes envelope : ByteArray}
    (hacc : V7PureVerifier.verifyV7EnvelopeBytes false vkBytes claimsBytes envelope = .ok ()) :
    141 ≤ envelope.size ∧
    envelope.size ≤ 141 + MAX_PROOF_BYTES ∧
    ∃ (hdr : Ix.Cert.V7.V7Header) (k : DecodedV7Key) (expected : Array (Array Goldilocks)),
      Ix.Cert.V7.V7Header.decode envelope = .ok hdr ∧
      hdr.zk = false ∧
      hdr.extDegree = .fp5 ∧
      hdr.saltBytes = 0 ∧
      V7PureVerifier.decodeV7Key vkBytes = some k ∧
      decodeClaims claimsBytes = some expected ∧
      hdr.shrinkerVkDigest64.toBytes = k.vkDigest64.toBytes ∧
      hdr.claimDigest64.toBytes = v7ClaimDigest64 expected ∧
      hdr.params = friToV7Params k.sys.fri ∧
      V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes (envelope.extract 141 envelope.size) = true := by
  unfold V7PureVerifier.verifyV7EnvelopeBytes verifyV7EnvelopeBytesWith
    MultiStark.V7.PureVerifierV7.verifyEnvelopeUsing at hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨hge141, hacc⟩ := except_if_throw hacc
  obtain ⟨hleMax, hacc⟩ := except_if_throw hacc
  obtain ⟨hpfx, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨hext5, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨hcdhz, hacc⟩ := except_if_else_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨hflSalt, hacc⟩ := except_if_throw hacc
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at hpfx hflSalt hacc
  cases hcl : decodeClaims claimsBytes with
  | none => simp [hcl, throw, throwThe, MonadExceptOf.throw] at hacc
  | some expected =>
    simp only [hcl] at hacc
    obtain ⟨hclEq, hacc⟩ := except_if_throw hacc
    cases hvk : decodeV7KeyWith V7PureVerifier.ixV7RomPolicy vkBytes with
    | none => simp [hvk, throw, throwThe, MonadExceptOf.throw] at hacc
    | some k =>
      simp only [hvk] at hacc
      obtain ⟨hvkEq, hacc⟩ := except_if_throw hacc
      obtain ⟨hfriEq, hacc⟩ := except_if_throw hacc
      obtain ⟨hdecVer, _⟩ := except_if_else_throw hacc
      have hge : 141 ≤ envelope.size := by omega
      have hle : envelope.size ≤ 141 + MAX_PROOF_BYTES := by omega
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Decidable.not_not] at hpfx hext5 hflSalt hclEq hvkEq hfriEq
      obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hpfx
      obtain ⟨hflLe1, hsalt0⟩ := hflSalt
      obtain ⟨⟨⟨⟨⟨hlb, hnq⟩, hqp⟩, hmla⟩, hlfp⟩, hcp0⟩ := hfriEq
      have hbodySz : (envelope.extract 141 envelope.size).size ≤ MAX_PROOF_BYTES := by
        simp only [ByteArray.size_extract]; omega
      have hbodyVer : V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes
          (envelope.extract 141 envelope.size) = true := by
        unfold V7PureVerifier.verifyProtocolV7Bytes verifyProtocolV7BytesWith
        have hnotGt : ¬ (envelope.extract 141 envelope.size).size > MAX_PROOF_BYTES := by omega
        simp only [hnotGt, ↓reduceIte, hvk, hcl]
        exact hdecVer
      obtain ⟨vkD, hvkAt, hvkBytes⟩ := digest64_ofBytesAt_toBytes_extract (bs := envelope) (off := 13) (by omega)
      obtain ⟨clD, hclAt, hclBytes⟩ := digest64_ofBytesAt_toBytes_extract (bs := envelope) (off := 77) (by omega)
      have hnoLeg : Ix.Cert.V7.isLegacyIxStark7 envelope = false := by
        unfold Ix.Cert.V7.isLegacyIxStark7
        rw [byteOrZero_eq_getBang (by omega), hb0]
        simp [Bool.and_false, Bool.false_and]
      have hflMask : (envelope.get! 11 &&& ~~~Ix.Cert.V7.flagFixedOuterShape) = 0 := by
        have hlt2 : (envelope.get! 11).toNat ≤ 1 := by
          simp only [GT.gt, UInt8.lt_iff_toNat_lt] at hflLe1
          have h1nat : (1 : UInt8).toNat = 1 := rfl
          omega
        have hcases : envelope.get! 11 = 0 ∨ envelope.get! 11 = 1 := by
          have h01 : (envelope.get! 11).toNat = 0 ∨ (envelope.get! 11).toNat = 1 := by omega
          rcases h01 with hz | ho
          · left; exact UInt8.toNat_inj.mp hz
          · right; exact UInt8.toNat_inj.mp ho
        rcases hcases with hz | ho
        · rw [hz]; rfl
        · rw [ho]; rfl
      have hsaltU8 : envelope.get! 12 = 0 := UInt8.toNat_inj.mp hsalt0
      have hextU8 : envelope.get! 4 = 5 := UInt8.toNat_inj.mp hext5
      have hfriV7Eq : {
          logBlowup := (envelope.get! 5).toNat
          numQueries := (envelope.get! 6).toNat + 256 * (envelope.get! 7).toNat
          commitPowBits := 0
          queryPowBits := (envelope.get! 8).toNat
          maxLogArity := (envelope.get! 9).toNat
          logFinalPolyLen := (envelope.get! 10).toNat
          capHeight := 0 : Ix.Cert.V7.V7Params } = friToV7Params k.sys.fri := by
        simp only [friToV7Params, Ix.Cert.V7.V7Params.mk.injEq]
        exact ⟨hlb, by omega, hcp0.symm, hqp, hmla, hlfp, trivial⟩
      have hcdhzV7 : Ix.Cert.V7.meetsCdhz25Floor (friToV7Params k.sys.fri) = true := by
        rw [← hfriV7Eq]
        exact hcdhz
      have hdecHdr : Ix.Cert.V7.V7Header.decode envelope = .ok {
          zk := false
          extDegree := .fp5
          params := friToV7Params k.sys.fri
          fixedOuterShape := (envelope.get! 11 &&& Ix.Cert.V7.flagFixedOuterShape) != 0
          saltBytes := 0
          shrinkerVkDigest64 := vkD
          claimDigest64 := clD } := by
        unfold Ix.Cert.V7.V7Header.decode
        have hnotLt : ¬ envelope.size < Ix.Cert.V7.v7HeaderLen := by
          unfold Ix.Cert.V7.v7HeaderLen; omega
        rw [hnoLeg,
            byteOrZero_eq_getBang (by omega : 0 < envelope.size),
            byteOrZero_eq_getBang (by omega : 1 < envelope.size),
            byteOrZero_eq_getBang (by omega : 2 < envelope.size),
            byteOrZero_eq_getBang (by omega : 3 < envelope.size),
            byteOrZero_eq_getBang (by omega : 4 < envelope.size),
            byteOrZero_eq_getBang (by omega : 5 < envelope.size),
            byteOrZero_eq_getBang (by omega : 8 < envelope.size),
            byteOrZero_eq_getBang (by omega : 9 < envelope.size),
            byteOrZero_eq_getBang (by omega : 10 < envelope.size),
            byteOrZero_eq_getBang (by omega : 11 < envelope.size),
            byteOrZero_eq_getBang (by omega : 12 < envelope.size),
            hb0, hb1, hb2, hb3, hextU8, hsaltU8,
            readU16LE_toNat_eq (by omega : 8 ≤ envelope.size)]
        dsimp only
        rw [hflMask, hfriV7Eq, hcdhzV7, hvkAt, hclAt]
        simp only [hnotLt, Bool.false_eq_true, ↓reduceIte, Ix.Cert.V7.ExtDegree.ofByte?,
          IxVersion.current, bne_self_eq_false, Bool.not_true, Bool.and_false]
        rfl
      refine ⟨hge, hle, _, k, expected, hdecHdr, rfl, rfl, rfl, hvk, rfl,
        hvkBytes.trans hvkEq, hclBytes.trans hclEq, rfl, hbodyVer⟩

/-- **Executed Hiding `v7-zk` (`F9 02 00 06`) Envelope Guard Theorem (`verifyV7ZkEnvelopeBytes_sound_guards`):**
Symmetric theorem for `V7PureVerifier.verifyV7EnvelopeBytes true vkBytes claimsBytes envelope = .ok ()`,
exposing `hdr.zk = true`, `hdr.fixedOuterShape = true`, `hdr.saltBytes = 64`,
`hdr.shrinkerVkDigest64.toBytes = k.vkDigest64.toBytes`,
`hdr.claimDigest64.toBytes = v7ClaimDigest64 expected`, FRI parameter parity, AND
`V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes (envelope.extract 141 envelope.size) = true`! -/
theorem verifyV7ZkEnvelopeBytes_sound_guards {vkBytes claimsBytes envelope : ByteArray}
    (hacc : V7PureVerifier.verifyV7EnvelopeBytes true vkBytes claimsBytes envelope = .ok ()) :
    141 ≤ envelope.size ∧
    envelope.size ≤ 141 + MAX_PROOF_BYTES ∧
    ∃ (hdr : Ix.Cert.V7.V7Header) (k : DecodedV7ZkKey) (expected : Array (Array Goldilocks)),
      Ix.Cert.V7.V7Header.decode envelope = .ok hdr ∧
      hdr.zk = true ∧
      hdr.extDegree = .fp5 ∧
      hdr.fixedOuterShape = true ∧
      hdr.saltBytes = 64 ∧
      V7PureVerifier.decodeV7ZkKey vkBytes = some k ∧
      decodeClaims claimsBytes = some expected ∧
      hdr.shrinkerVkDigest64.toBytes = k.vkDigest64.toBytes ∧
      hdr.claimDigest64.toBytes = v7ClaimDigest64 expected ∧
      hdr.params = friToV7Params k.sys.fri ∧
      V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes (envelope.extract 141 envelope.size) = true := by
  unfold V7PureVerifier.verifyV7EnvelopeBytes verifyV7EnvelopeBytesWith
    MultiStark.V7.PureVerifierV7.verifyEnvelopeUsing at hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨hge141, hacc⟩ := except_if_throw hacc
  obtain ⟨hleMax, hacc⟩ := except_if_throw hacc
  obtain ⟨hpfx, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨hext5, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨hcdhz, hacc⟩ := except_if_else_throw hacc
  obtain ⟨hflSalt, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  simp only [↓reduceIte, Bool.true_and] at hpfx hflSalt hacc
  cases hcl : decodeClaims claimsBytes with
  | none => simp [hcl, throw, throwThe, MonadExceptOf.throw] at hacc
  | some expected =>
    simp only [hcl] at hacc
    obtain ⟨hclEq, hacc⟩ := except_if_throw hacc
    cases hvk : decodeV7ZkKeyWith V7PureVerifier.ixV7RomPolicy vkBytes with
    | none => simp [hvk, throw, throwThe, MonadExceptOf.throw] at hacc
    | some k =>
      simp only [hvk] at hacc
      obtain ⟨hvkEq, hacc⟩ := except_if_throw hacc
      obtain ⟨hfriEq, hacc⟩ := except_if_throw hacc
      obtain ⟨hdecVer, _⟩ := except_if_else_throw hacc
      have hge : 141 ≤ envelope.size := by omega
      have hle : envelope.size ≤ 141 + MAX_PROOF_BYTES := by omega
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hpfx hext5 hflSalt hclEq hvkEq hfriEq
      obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hpfx
      obtain ⟨hfl1, hsalt64⟩ := hflSalt
      obtain ⟨⟨⟨⟨⟨hlb, hnq⟩, hqp⟩, hmla⟩, hlfp⟩, hcp0⟩ := hfriEq
      have hbodySz : (envelope.extract 141 envelope.size).size ≤ MAX_PROOF_BYTES := by
        simp only [ByteArray.size_extract]; omega
      have hbodyVer : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes
          (envelope.extract 141 envelope.size) = true := by
        unfold V7PureVerifier.verifyProtocolV7ZkBytes verifyProtocolV7ZkBytesWith
        have hnotGt : ¬ (envelope.extract 141 envelope.size).size > MAX_PROOF_BYTES := by omega
        simp only [hnotGt, ↓reduceIte, hvk, hcl]
        exact hdecVer
      obtain ⟨vkD, hvkAt, hvkBytes⟩ := digest64_ofBytesAt_toBytes_extract (bs := envelope) (off := 13) (by omega)
      obtain ⟨clD, hclAt, hclBytes⟩ := digest64_ofBytesAt_toBytes_extract (bs := envelope) (off := 77) (by omega)
      have hnoLeg : Ix.Cert.V7.isLegacyIxStark7 envelope = false := by
        unfold Ix.Cert.V7.isLegacyIxStark7
        rw [byteOrZero_eq_getBang (by omega), hb0]
        simp [Bool.and_false, Bool.false_and]
      have hsaltU8 : envelope.get! 12 = 64 := UInt8.toNat_inj.mp hsalt64
      have hextU8 : envelope.get! 4 = 5 := UInt8.toNat_inj.mp hext5
      have hfriV7Eq : {
          logBlowup := (envelope.get! 5).toNat
          numQueries := (envelope.get! 6).toNat + 256 * (envelope.get! 7).toNat
          commitPowBits := 0
          queryPowBits := (envelope.get! 8).toNat
          maxLogArity := (envelope.get! 9).toNat
          logFinalPolyLen := (envelope.get! 10).toNat
          capHeight := 0 : Ix.Cert.V7.V7Params } = friToV7Params k.sys.fri := by
        simp only [friToV7Params, Ix.Cert.V7.V7Params.mk.injEq]
        exact ⟨hlb, by omega, hcp0.symm, hqp, hmla, hlfp, trivial⟩
      have hcdhzV7 : Ix.Cert.V7.meetsCdhz25Floor (friToV7Params k.sys.fri) = true := by
        rw [← hfriV7Eq]
        exact hcdhz
      have hdecHdr : Ix.Cert.V7.V7Header.decode envelope = .ok {
          zk := true
          extDegree := .fp5
          params := friToV7Params k.sys.fri
          fixedOuterShape := true
          saltBytes := 64
          shrinkerVkDigest64 := vkD
          claimDigest64 := clD } := by
        unfold Ix.Cert.V7.V7Header.decode
        have hnotLt : ¬ envelope.size < Ix.Cert.V7.v7HeaderLen := by
          unfold Ix.Cert.V7.v7HeaderLen; omega
        rw [hnoLeg,
            byteOrZero_eq_getBang (by omega : 0 < envelope.size),
            byteOrZero_eq_getBang (by omega : 1 < envelope.size),
            byteOrZero_eq_getBang (by omega : 2 < envelope.size),
            byteOrZero_eq_getBang (by omega : 3 < envelope.size),
            byteOrZero_eq_getBang (by omega : 4 < envelope.size),
            byteOrZero_eq_getBang (by omega : 5 < envelope.size),
            byteOrZero_eq_getBang (by omega : 8 < envelope.size),
            byteOrZero_eq_getBang (by omega : 9 < envelope.size),
            byteOrZero_eq_getBang (by omega : 10 < envelope.size),
            byteOrZero_eq_getBang (by omega : 11 < envelope.size),
            byteOrZero_eq_getBang (by omega : 12 < envelope.size),
            hb0, hb1, hb2, hb3, hextU8, hfl1, hsaltU8,
            readU16LE_toNat_eq (by omega : 8 ≤ envelope.size)]
        dsimp only
        rw [hfriV7Eq, hcdhzV7, hvkAt, hclAt]
        simp only [hnotLt, Bool.false_eq_true, ↓reduceIte, Ix.Cert.V7.ExtDegree.ofByte?,
          IxVersion.current, Ix.Cert.V7.flagFixedOuterShape, Ix.Cert.V7.zkLeafSaltBytes,
          Bool.not_true]
        rfl
      refine ⟨hge, hle, _, k, expected, hdecHdr, rfl, rfl, rfl, rfl, hvk, rfl,
        hvkBytes.trans hvkEq, hclBytes.trans hclEq, rfl, hbodyVer⟩

/-! ## 5. Multi-Arity QROM-Q1 128-Bit PQ Soundness Bridge (`GoldilocksExt5JohnsonPinnedInnerMulti`) -/

set_option exponentiation.threshold 512 in
/-- Exact arithmetic certification of `V7_ROUND_BUDGET = ⌊3 * p^5 / (4 * 2^261)⌋`. -/
theorem v7_round_budget_le_261 :
    4 * 2 ^ 261 * V7_ROUND_BUDGET ≤ 3 * Goldilocks.order ^ 5 := by
  unfold V7_ROUND_BUDGET Goldilocks.order
  decide

/-- Canonical `Bounds` corresponding to `pinningOkV7` for a decoded transparent `v7` key.
Hardcodes `claims := 1` and `len := max V7_MIN_MESSAGE_LEN maxLk`; for concrete verified batches
(including multi-claim shards `h.claims.size > 1` or long claims `c.size > lenB`), use
`v7BatchBounds` instead. -/
def v7CanonicalBounds (sys : System Goldilocks Digest64) : Bounds :=
  let maxLk := sys.circuits.foldl (fun acc c =>
    c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0
  let lenB := max V7_MIN_MESSAGE_LEN maxLk
  let rowsB := min (V7_ROUND_BUDGET / v7Pairs sys.fri.logBlowup) MAX_BATCH_ROWS
  let maxItems := min (V7_ROUND_BUDGET / (2 * lenB)) (Goldilocks.order - 1)
  { shards := V7_ADMISSION_SHARDS
    claims := 1
    messages := 2 * MAX_CLOSURE_PAIRS
    len := lenB
    rows := rowsB
    lookupRows := maxItems - V7_FIXED_ITEMS }

/-- Maximum number of public claims in any single shard header of `pre`. -/
def v7PreambleMaxShardClaims (pre : BatchPreamble Goldilocks Digest64) : Nat :=
  pre.headers.foldl (fun acc h => max acc h.claims.size) 0

/-- Maximum length (in Goldilocks base-field elements) of any public claim in `pre`. -/
def v7PreambleMaxClaimLen (pre : BatchPreamble Goldilocks Digest64) : Nat :=
  pre.headers.foldl (fun acc h =>
    h.claims.foldl (fun a cl => max a cl.size) acc) 0

/-- Per-batch `Bounds` derived directly from a verified transparent `v7` key `sys` and the
actual decoded batch preamble `pre` (`pb.batch.preamble`):
- `shards := pre.headers.size`,
- `claims := max 1 (v7PreambleMaxShardClaims pre)` (covers multi-claim shards `h.claims.size > 1`),
- `messages := pre.messages.size`,
- `len := max V7_MIN_MESSAGE_LEN (max maxLk (v7PreambleMaxClaimLen pre))` (covers long claims
  `c.size > max V7_MIN_MESSAGE_LEN maxLk`),
- `rows := Admissible.preambleRows (fun _ => 1) sys pre`,
- `lookupRows := Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre`.

Unconditionally covers EVERY batch preamble admitted by `v7BatchPreambleOkWith`
(`v7BatchPreambleOkWith_within_v7BatchBounds`). -/
def v7BatchBounds (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) : Bounds :=
  let maxLk := sys.circuits.foldl (fun acc c =>
    c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0
  let lenB := max V7_MIN_MESSAGE_LEN (max maxLk (v7PreambleMaxClaimLen pre))
  { shards := pre.headers.size
    claims := max 1 (v7PreambleMaxShardClaims pre)
    messages := pre.messages.size
    len := lenB
    rows := Admissible.preambleRows (fun _ => 1) sys pre
    lookupRows := Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre }

/-- `Array.foldl max init` is monotone and dominates `List.foldr max 0`. -/
private theorem list_foldl_max_eq_foldr_max {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => max acc (f x)) init = max init ((l.map f).foldr max 0) := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.foldr_cons, ih]
    omega

private theorem array_foldl_max_eq {α : Type} (f : α → Nat) (arr : Array α) :
    arr.foldl (fun acc x => max acc (f x)) 0 = (arr.toList.map f).foldr max 0 := by
  rw [← Array.foldl_toList, list_foldl_max_eq_foldr_max]
  simp

private theorem array_foldl_max_ge_elem (arr : Array Nat) (i : Nat) (hi : i < arr.size) :
    arr[i]'hi ≤ arr.foldl max 0 := by
  have h1 : arr.foldl max 0 = (arr.toList.map id).foldr max 0 := array_foldl_max_eq id arr
  rw [h1]
  have hmem : arr[i]'hi ∈ arr.toList := Array.getElem_mem_toList hi
  clear h1
  generalize arr.toList = l at hmem ⊢
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    simp only [List.map_cons, id_eq, List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact (ih htl).trans (Nat.le_max_right _ _)

private theorem array_foldl_max_ge_getD (arr : Array Nat) (i : Nat) :
    arr.getD i 0 ≤ arr.foldl max 0 := by
  by_cases hi : i < arr.size
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact array_foldl_max_ge_elem arr i hi
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    exact Nat.zero_le _

private def v7CapNodeDeg (cap dcol₂ dsel₂ : Nat) (degs : Array Nat) (node : Node Goldilocks) : Nat :=
  match node with
  | .const _ | .pub _ => 0
  | .var _ => min cap dcol₂
  | .isFirstRow | .isLastRow => min cap dsel₂
  | .isTransition => min cap 1
  | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
  | .mul a b => min cap (degs.getD a 0 + degs.getD b 0)
  | .neg a => degs.getD a 0

/-- Uncapped `Admissible.sweepDeg dcol₁ dsel₁ nodes` is pointwise bounded by capped `sweepDegCappedV7`
whenever `dcol₁ ≤ dcol₂`, `dsel₁ ≤ dsel₂`, and no element of the capped sweep hits `cap`! -/
private theorem sweepDeg_le_capped (cap dcol₁ dsel₁ dcol₂ dsel₂ : Nat)
    (hdcol : dcol₁ ≤ dcol₂) (hdsel : dsel₁ ≤ dsel₂) (nodes : Array (Node Goldilocks)) :
    let uncapped := Admissible.sweepDeg dcol₁ dsel₁ nodes
    let capped := (nodes.toList.foldl (fun degs node =>
      let d := match node with
        | .const _ | .pub _ => 0
        | .var _ => min cap dcol₂
        | .isFirstRow | .isLastRow => min cap dsel₂
        | .isTransition => min cap 1
        | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
        | .mul a b => min cap (degs.getD a 0 + degs.getD b 0)
        | .neg a => degs.getD a 0
      degs.push d) #[])
    capped.foldl max 0 < cap →
    uncapped.size = capped.size ∧
    ∀ i, uncapped.getD i 0 ≤ capped.getD i 0 := by
  have hgo : ∀ (l : List (Node Goldilocks)) (b1 b2 : Array Nat),
      b1.size = b2.size →
      (∀ i, b1.getD i 0 ≤ b2.getD i 0) →
      (l.foldl (fun degs node => degs.push (v7CapNodeDeg cap dcol₂ dsel₂ degs node)) b2).foldl max 0 < cap →
      (l.foldl (fun buf node => buf.push (Admissible.nodeDeg dcol₁ dsel₁ buf node)) b1).size =
        (l.foldl (fun degs node => degs.push (v7CapNodeDeg cap dcol₂ dsel₂ degs node)) b2).size ∧
      ∀ i, (l.foldl (fun buf node => buf.push (Admissible.nodeDeg dcol₁ dsel₁ buf node)) b1).getD i 0 ≤
        (l.foldl (fun degs node => degs.push (v7CapNodeDeg cap dcol₂ dsel₂ degs node)) b2).getD i 0 := by
    intro l
    induction l with
    | nil => intro b1 b2 hsz hle _; exact ⟨hsz, hle⟩
    | cons nd tl ih =>
      intro b1 b2 hsz hle hlt
      simp only [List.foldl_cons] at hlt ⊢
      let d2 := v7CapNodeDeg cap dcol₂ dsel₂ b2 nd
      have hd2Lt : d2 < cap := by
        have hpushMono : ∀ (xs : List (Node Goldilocks)) (acc : Array Nat) (idx : Nat) (hidx : idx < acc.size),
            acc[idx]'hidx ≤ (xs.foldl (fun degs node =>
              degs.push (v7CapNodeDeg cap dcol₂ dsel₂ degs node)) acc).foldl max 0 := by
          intro xs
          induction xs with
          | nil => intro acc idx hidx; exact array_foldl_max_ge_elem acc idx hidx
          | cons y ys ihy =>
            intro acc idx hidx
            simp only [List.foldl_cons]
            have h1 := ihy (acc.push (v7CapNodeDeg cap dcol₂ dsel₂ acc y)) idx (by simp [Array.size_push]; omega)
            rw [Array.getElem_push_lt hidx] at h1
            exact h1
        have hleMax := hpushMono tl (b2.push d2) b2.size (by simp [Array.size_push])
        rw [Array.getElem_push_eq] at hleMax
        exact lt_of_le_of_lt hleMax hlt
      have hdLe : Admissible.nodeDeg dcol₁ dsel₁ b1 nd ≤ d2 := by
        cases nd with
        | const _ => simp [Admissible.nodeDeg, d2, v7CapNodeDeg]
        | pub _ => simp [Admissible.nodeDeg, d2, v7CapNodeDeg]
        | var _ => simp only [Admissible.nodeDeg, d2, v7CapNodeDeg] at hd2Lt ⊢; omega
        | isFirstRow => simp only [Admissible.nodeDeg, d2, v7CapNodeDeg] at hd2Lt ⊢; omega
        | isLastRow => simp only [Admissible.nodeDeg, d2, v7CapNodeDeg] at hd2Lt ⊢; omega
        | isTransition => simp only [Admissible.nodeDeg, d2, v7CapNodeDeg] at hd2Lt ⊢; omega
        | add a b =>
          simp only [Admissible.nodeDeg, d2, v7CapNodeDeg]
          exact max_le_max (hle a) (hle b)
        | sub a b =>
          simp only [Admissible.nodeDeg, d2, v7CapNodeDeg]
          exact max_le_max (hle a) (hle b)
        | mul a b =>
          simp only [Admissible.nodeDeg, d2, v7CapNodeDeg] at hd2Lt ⊢
          have h1 := hle a; have h2 := hle b; omega
        | neg a =>
          simp only [Admissible.nodeDeg, d2, v7CapNodeDeg]
          exact hle a
      refine ih (b1.push (Admissible.nodeDeg dcol₁ dsel₁ b1 nd)) (b2.push d2)
        (by simp [Array.size_push, hsz]) (fun i => ?_) hlt
      by_cases hi : i < b1.size
      · have hi2 : i < b2.size := hsz ▸ hi
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hi,
          Array.getElem?_push_lt hi2, Option.getD_some]
        have := hle i
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
          Array.getElem?_eq_getElem hi2, Option.getD_some] at this
        exact this
      · by_cases heq : i = b1.size
        · subst heq
          have h1 : (b1.push (Admissible.nodeDeg dcol₁ dsel₁ b1 nd)).getD b1.size 0 =
              Admissible.nodeDeg dcol₁ dsel₁ b1 nd := by
            simp [Array.getD_eq_getD_getElem?]
          have h2 : (b2.push d2).getD b1.size 0 = d2 := by
            rw [hsz]; simp [Array.getD_eq_getD_getElem?]
          rw [h1, h2]
          exact hdLe
        · have hge1 : (b1.push (Admissible.nodeDeg dcol₁ dsel₁ b1 nd)).size ≤ i := by
            simp [Array.size_push]; omega
          have hge2 : (b2.push d2).size ≤ i := by simp [Array.size_push]; omega
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge1,
            Array.getElem?_eq_none hge2, Option.getD_none, Nat.le_refl]
  unfold Admissible.sweepDeg
  rw [← Array.foldl_toList]
  exact hgo nodes.toList #[] #[] rfl (fun _ => Nat.le_refl 0)

/-- `pinningOkV7 false k.sys = true` (from `decodeV7Key vkBytes = some k`) unconditionally
discharges ALL five `GoldilocksExt5JohnsonPinnedInnerMulti` numeric bounds (`hC`, `hZ`, `hβ`,
`hγ`, `hpin`) for `B := v7CanonicalBounds k.sys` — for BOTH `L = 14, C(14,2) = 91` (`lb = 4`)
AND `L = 10, C(10,2) = 45` (`lb = 3`)! -/
theorem decodeV7Key_implies_qrom_bounds {vkBytes : ByteArray} {k : DecodedV7Key}
    (hvk : V7PureVerifier.decodeV7Key vkBytes = some k) :
    let sys := k.sys
    let B := v7CanonicalBounds sys
    4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5 := by
  have hg := decodeV7KeyWith_sound_guards hvk
  have hcdhz := meetsCdhz25FloorFri_cases hg.2.1
  have hlb34 : k.sys.fri.logBlowup = 3 ∨ k.sys.fri.logBlowup = 4 := by
    rcases hcdhz.2.2.2.2.2 with ⟨h3, _⟩ | ⟨h4, _⟩ | h136
    · exact Or.inl h3
    · exact Or.inr h4
    · rw [h136]; exact Or.inr rfl
  have hL14 : v7ListSize k.sys.fri.logBlowup = 14 := by
    unfold v7ListSize V7_MAX_LIST_SIZE
    rcases hlb34 with h3 | h4
    · simp [h3]
    · simp [h4]
  have hP91 : v7Pairs k.sys.fri.logBlowup = 91 := by
    unfold v7Pairs V7_MAX_PINNED_PAIRS
    rcases hlb34 with h3 | h4
    · simp [h3]
    · simp [h4]
  have hmaxEq : k.sys.maxLogDegree = v7MaxLogDegree k.sys.fri.logBlowup false := hg.2.2.2.1
  have hmaxPos : 0 < v7MaxLogDegree k.sys.fri.logBlowup false := by rw [← hmaxEq]; exact hg.2.2.2.2.1
  have hpin := hg.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold pinningOkV7 at hpin
  dsimp only at hpin
  rw [hL14, hP91] at hpin
  have hnotBad : (14 < 2 || 91 == 0 || v7MaxLogDegree k.sys.fri.logBlowup false == 0) = false := by
    have hne : v7MaxLogDegree k.sys.fri.logBlowup false ≠ 0 := by omega
    simp [beq_false_of_ne hne]
  simp only [hnotBad, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpin
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hC_bud⟩, hZ_bud⟩, hR_bud⟩, hβ_bud⟩, hγ_bud⟩, _⟩, _⟩ := hpin
  -- 1. `constraintBound k.sys 5` equals `k.sys.circuits.foldl (fun acc c => max acc c.constraintCount) 0`
  obtain ⟨circuits, hcsz, hcAll⟩ := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hccEq : ∀ i (hi : i < k.sys.circuits.size),
      (k.sys.circuits[i]'hi).constraintCount =
        (k.sys.circuits[i]'hi).graph.zeros.size +
          lookupGroups (k.sys.circuits[i]'hi).graph.lookups.size (k.sys.circuits[i]'hi).lookupGroupSize * 5 := by
    intro i hi
    have hi' : i < circuits.size := by omega
    obtain ⟨hgr, _, _, _, hlg, hcc, _, _⟩ := hcAll i hi'
    rw [hcc, hgr, hlg]
    unfold KeyCircuit.lookupGroups lookupGroups
    dsimp only
    have h1 : 1 ≤ max (circuits[i]'hi').lookupGroupSize 1 := Nat.le_max_right _ _
    have heq : (circuits[i]'hi').graph.lookups.size + max (circuits[i]'hi').lookupGroupSize 1 - 1 =
        (circuits[i]'hi').graph.lookups.size + (max (circuits[i]'hi').lookupGroupSize 1 - 1) := by omega
    rw [heq]
  have hCB_eq : constraintBound k.sys 5 =
      k.sys.circuits.foldl (fun acc c => max acc c.constraintCount) 0 := by
    rw [← Admissible.constraintBound_eq]
    unfold Admissible.constraintBound
    rw [array_foldl_max_eq]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, Array.getElem_toList]
      exact (hccEq i (by simpa using hi1)).symm
  -- 2. `zetaBound k.sys ≤ zb` (using `sweepDeg_le_capped`)
  have hzbLe : zetaBound k.sys ≤
      k.sys.circuits.foldl (fun acc c => max acc (
        let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
        let dcol := nMax
        let dsel := nMax - 1
        let factors := max c.lookupGroupSize 1 + 1
        let maxNode := (c.graph.nodes.toList.foldl (fun degs node =>
          let d := match node with
            | .const _ | .pub _ => 0
            | .var _ => min (V7_ROUND_BUDGET + 1) dcol
            | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
            | .isTransition => min (V7_ROUND_BUDGET + 1) 1
            | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
            | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
            | .neg a => degs.getD a 0
          degs.push d) #[]).foldl max 0
        let boundary := max dcol (dsel + 0)
        let folded := factors * max maxNode boundary
        max folded (nMax * c.quotientDegree + dcol))) 0 := by
    rw [← Admissible.zetaBound_eq]
    unfold Admissible.zetaBound
    rw [array_foldl_max_eq]
    -- Show each circuit's `zetaDegree` over `k ≤ maxLogDegree` is ≤ `zetaDegreeV7 false c (2 ^ maxLogDeg)`
    have hfoldr_le : ∀ {α : Type} (l : List α) (f g : α → Nat),
        (∀ x ∈ l, f x ≤ g x) → (l.map f).foldr max 0 ≤ (l.map g).foldr max 0 := by
      intro _ l f g hfg
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.foldr_cons]
        exact max_le_max (hfg a List.mem_cons_self) (ih fun x hx => hfg x (List.mem_cons_of_mem a hx))
    refine hfoldr_le k.sys.circuits.toList _ _ fun c hc => ?_
    have hcZLe : (let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
        let dcol := nMax; let dsel := nMax - 1
        let factors := max c.lookupGroupSize 1 + 1
        let maxNode := (c.graph.nodes.toList.foldl (fun degs node =>
          let d := match node with
            | .const _ | .pub _ => 0
            | .var _ => min (V7_ROUND_BUDGET + 1) dcol
            | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
            | .isTransition => min (V7_ROUND_BUDGET + 1) 1
            | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
            | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
            | .neg a => degs.getD a 0
          degs.push d) #[]).foldl max 0
        let boundary := max dcol (dsel + 0)
        max (factors * max maxNode boundary) (nMax * c.quotientDegree + dcol)) ≤ V7_ROUND_BUDGET := by
      have hcapEq : ∀ (nodes : Array (Node Goldilocks)) (dcol dsel : Nat),
          (nodes.toList.foldl (fun degs node =>
            let d := match node with
              | .const _ | .pub _ => 0
              | .var _ => min (V7_ROUND_BUDGET + 1) dcol
              | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
              | .isTransition => min (V7_ROUND_BUDGET + 1) 1
              | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
              | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
              | .neg a => degs.getD a 0
            degs.push d) #[]) =
          (Id.run do
            let mut degs : Array Nat := Array.mkEmpty nodes.size
            for node in nodes do
              let d := match node with
                | .const _ | .pub _ => 0
                | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                | .neg a => degs.getD a 0
              degs := degs.push d
            return degs) := by
        intro nodes dcol dsel
        have hmk : (Array.mkEmpty nodes.size : Array Nat) = #[] := rfl
        rw [hmk]
        simp only [Id.run, ← Array.forIn_toList]
        generalize nodes.toList = nl
        have hfl : ∀ (l : List (Node Goldilocks)) (acc : Array Nat),
            l.foldl (fun degs node =>
              let d := match node with
                | .const _ | .pub _ => 0
                | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                | .neg a => degs.getD a 0
              degs.push d) acc =
            (forIn (m := Id) l acc fun node degs =>
              let d := match node with
                | .const _ | .pub _ => 0
                | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                | .neg a => degs.getD a 0
              pure (ForInStep.yield (degs.push d))).run := by
          intro l
          induction l with
          | nil => intro acc; rfl
          | cons a tl ih => intro acc; simp only [List.foldl_cons, List.forIn_cons, Id.run_bind, Id.run_pure]; exact ih _
        exact hfl nl #[]
      have hmemFold : ∀ (f : Circuit Goldilocks → Nat),
          f c ≤ k.sys.circuits.foldl (fun acc x => max acc (f x)) 0 := by
        intro f
        rw [array_foldl_max_eq]
        clear hZ_bud
        generalize k.sys.circuits.toList = cs at hc ⊢
        induction cs with
        | nil => cases hc
        | cons a tl ih =>
          simp only [List.map_cons, List.foldr_cons]
          rcases List.mem_cons.mp hc with rfl | htl
          · exact Nat.le_max_left _ _
          · exact (ih htl).trans (Nat.le_max_right _ _)
      have h1 := hmemFold (fun x =>
        let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
        let dcol := nMax; let dsel := nMax - 1
        let factors := max x.lookupGroupSize 1 + 1
        let maxNode := (x.graph.nodes.toList.foldl (fun degs node =>
          let d := match node with
            | .const _ | .pub _ => 0
            | .var _ => min (V7_ROUND_BUDGET + 1) dcol
            | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
            | .isTransition => min (V7_ROUND_BUDGET + 1) 1
            | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
            | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
            | .neg a => degs.getD a 0
          degs.push d) #[]).foldl max 0
        let boundary := max dcol (dsel + 0)
        max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))
      have hZ_bud' : 14 * (k.sys.circuits.foldl (fun acc x => max acc (
        let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
        let dcol := nMax; let dsel := nMax - 1
        let factors := max x.lookupGroupSize 1 + 1
        let maxNode := (x.graph.nodes.toList.foldl (fun degs node =>
          let d := match node with
            | .const _ | .pub _ => 0
            | .var _ => min (V7_ROUND_BUDGET + 1) dcol
            | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
            | .isTransition => min (V7_ROUND_BUDGET + 1) 1
            | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
            | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
            | .neg a => degs.getD a 0
          degs.push d) #[]).foldl max 0
        let boundary := max dcol (dsel + 0)
        max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))) 0) ≤ V7_ROUND_BUDGET := by
        have hfoldEq : k.sys.circuits.foldl (fun acc x => max acc (
            let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
            let dcol := nMax; let dsel := nMax - 1
            let factors := max x.lookupGroupSize 1 + 1
            let maxNode := (x.graph.nodes.toList.foldl (fun degs node =>
              let d := match node with
                | .const _ | .pub _ => 0
                | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                | .neg a => degs.getD a 0
              degs.push d) #[]).foldl max 0
            let boundary := max dcol (dsel + 0)
            max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))) 0 =
          k.sys.circuits.foldl (fun acc x => max acc (
            let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
            let dcol := nMax; let dsel := nMax - 1
            let factors := max x.lookupGroupSize 1 + 1
            let maxNode := (Id.run do
              let mut degs : Array Nat := Array.mkEmpty x.graph.nodes.size
              for node in x.graph.nodes do
                let d := match node with
                  | .const _ | .pub _ => 0
                  | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                  | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                  | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                  | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                  | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                  | .neg a => degs.getD a 0
                degs := degs.push d
              return degs).foldl max 0
            let boundary := max dcol (dsel + 0)
            max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))) 0 := by
          congr 1; funext acc x; dsimp only; rw [hcapEq]
        rw [hfoldEq]
        have hZ_bud_pub : 14 * (k.sys.circuits.foldl (fun acc x => max acc (
            let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
            let dcol := nMax; let dsel := nMax - 1
            let factors := max x.lookupGroupSize 1 + 1
            let maxNode := (Id.run do
              let mut degs : Array Nat := Array.mkEmpty x.graph.nodes.size
              for node in x.graph.nodes do
                let d := match node with
                  | .const _ | .pub _ => 0
                  | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                  | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                  | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                  | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                  | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                  | .neg a => degs.getD a 0
                degs := degs.push d
              return degs).foldl max 0
            let boundary := max dcol (dsel + 0)
            max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))) 0) +
          8 * k.sys.circuits.size * 2 ^ (v7MaxLogDegree k.sys.fri.logBlowup false + k.sys.fri.logBlowup) ≤
          V7_ROUND_BUDGET := hZ_bud
        omega
      omega
    have hmaxNodeLt : (c.graph.nodes.toList.foldl (fun degs node =>
        let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
        let d := match node with
          | .const _ | .pub _ => 0
          | .var _ => min (V7_ROUND_BUDGET + 1) nMax
          | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) (nMax - 1)
          | .isTransition => min (V7_ROUND_BUDGET + 1) 1
          | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
          | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
          | .neg a => degs.getD a 0
        degs.push d) #[]).foldl max 0 < V7_ROUND_BUDGET + 1 := by
      let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
      let maxNode := (c.graph.nodes.toList.foldl (fun degs node =>
        let d := match node with
          | .const _ | .pub _ => 0
          | .var _ => min (V7_ROUND_BUDGET + 1) nMax
          | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) (nMax - 1)
          | .isTransition => min (V7_ROUND_BUDGET + 1) 1
          | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
          | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
          | .neg a => degs.getD a 0
        degs.push d) #[]).foldl max 0
      let boundary := max nMax (nMax - 1 + 0)
      have hfac2 : 2 ≤ max c.lookupGroupSize 1 + 1 := by omega
      have h1 : (max c.lookupGroupSize 1 + 1) * max maxNode boundary ≤ V7_ROUND_BUDGET :=
        (Nat.le_max_left _ _).trans hcZLe
      have h2 : maxNode ≤ (max c.lookupGroupSize 1 + 1) * max maxNode boundary :=
        (Nat.le_max_left maxNode boundary).trans (Nat.le_mul_of_pos_left _ (by omega))
      exact Nat.lt_succ_of_le (h2.trans h1)
    -- Show every `j ∈ List.range (k.sys.maxLogDegree + 1)` has `zetaDegree c (2^j) (2^j) ≤ ...`
    have hrangeLe : ∀ (l : List Nat) (M : Nat), (∀ j ∈ l, Admissible.zetaDegree c (2 ^ j) (2 ^ j) ≤ M) →
        (l.map fun j => Admissible.zetaDegree c (2 ^ j) (2 ^ j)).foldr max 0 ≤ M := by
      intro l M hall
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.foldr_cons]
        exact max_le (hall a List.mem_cons_self) (ih fun x hx => hall x (List.mem_cons_of_mem a hx))
    refine hrangeLe _ _ fun j hj => ?_
    rw [List.mem_range, hmaxEq] at hj
    have hpowLe : 2 ^ j ≤ 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false :=
      Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨hszEq, hptLe⟩ := sweepDeg_le_capped (V7_ROUND_BUDGET + 1) (2 ^ j) (2 ^ j - 1)
      (2 ^ v7MaxLogDegree k.sys.fri.logBlowup false)
      (2 ^ v7MaxLogDegree k.sys.fri.logBlowup false - 1)
      hpowLe (by omega) c.graph.nodes hmaxNodeLt
    have hmaxUncapped : Admissible.maxNodeDeg (2 ^ j) (2 ^ j - 1) c.graph.nodes ≤
        (c.graph.nodes.toList.foldl (fun degs node =>
          let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
          let d := match node with
            | .const _ | .pub _ => 0
            | .var _ => min (V7_ROUND_BUDGET + 1) nMax
            | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) (nMax - 1)
            | .isTransition => min (V7_ROUND_BUDGET + 1) 1
            | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
            | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
            | .neg a => degs.getD a 0
          degs.push d) #[]).foldl max 0 := by
      unfold Admissible.maxNodeDeg
      have hleAll : ∀ (arr1 arr2 : Array Nat),
          arr1.size = arr2.size → (∀ i, arr1.getD i 0 ≤ arr2.getD i 0) →
          arr1.foldl max 0 ≤ arr2.foldl max 0 := by
        intro a1 a2 hsz hpt
        change a1.foldl (fun acc x => max acc (id x)) 0 ≤ a2.foldl max 0
        rw [array_foldl_max_eq id a1]
        have hgo : ∀ (l : List Nat), (∀ x ∈ l, x ≤ a2.foldl max 0) →
            (l.map id).foldr max 0 ≤ a2.foldl max 0 := by
          intro l hl
          induction l with
          | nil => simp
          | cons a tl ih =>
            simp only [List.map_cons, id_eq, List.foldr_cons]
            exact max_le (hl a List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem a hx))
        refine hgo a1.toList fun x hx => ?_
        obtain ⟨idx, hidx, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hx)
        have h1 := hpt idx
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some] at h1
        exact h1.trans (array_foldl_max_ge_getD a2 idx)
      exact hleAll _ _ hszEq hptLe
    unfold Admissible.zetaDegree
    refine max_le_max ?_ ?_
    · exact Nat.mul_le_mul_left _ (max_le_max hmaxUncapped (max_le_max hpowLe (by omega)))
    · exact Nat.add_le_add (Nat.mul_le_mul_right _ hpowLe) hpowLe
  -- 3. `cosetBound`, `rowItemBound`, `lenBound`, `B.rows` parity
  have hcosetEq : cosetBound k.sys =
      8 * k.sys.circuits.size * 2 ^ (v7MaxLogDegree k.sys.fri.logBlowup false + k.sys.fri.logBlowup) := by
    rw [← Admissible.cosetBound_eq]
    unfold Admissible.cosetBound
    rw [hmaxEq]
  have hrowItemEq : rowItemBound (v7CanonicalBounds k.sys) =
      V7_FIXED_ITEMS + (min (V7_ROUND_BUDGET / (2 * max V7_MIN_MESSAGE_LEN
        (k.sys.circuits.foldl (fun acc c => c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0)))
        (Goldilocks.order - 1) - V7_FIXED_ITEMS) := by
    unfold rowItemBound v7CanonicalBounds V7_FIXED_ITEMS
    dsimp only
    omega
  have hlenEq : lenBound k.sys (v7CanonicalBounds k.sys) =
      max V7_MIN_MESSAGE_LEN
        (k.sys.circuits.foldl (fun acc c => c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0) := by
    unfold lenBound v7CanonicalBounds
    dsimp only
    have hmaxLkEq :
        (k.sys.circuits.toList.map fun c =>
          (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0).foldr max 0 =
        k.sys.circuits.foldl (fun acc c => c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0 := by
      have hnest : ∀ (l : List (Circuit Goldilocks)) (init : Nat),
          l.foldl (fun acc c => c.graph.lookups.foldl (fun a l => max a l.args.size) acc) init =
          max init ((l.map fun c => (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0).foldr max 0) := by
        intro l
        induction l with
        | nil => intro init; simp
        | cons a tl ih =>
          intro init
          simp only [List.foldl_cons, List.map_cons, List.foldr_cons, ih]
          rw [← Array.foldl_toList, list_foldl_max_eq_foldr_max]
          omega
      rw [← Array.foldl_toList, hnest]
      simp
    rw [hmaxLkEq]
    omega
  have hrowsEq : (v7CanonicalBounds k.sys).rows = min (V7_ROUND_BUDGET / 91) MAX_BATCH_ROWS := by
    unfold v7CanonicalBounds
    rw [hP91]
  -- Combine with `v7_round_budget_le_261`
  have hmulBud : ∀ x : Nat, x ≤ V7_ROUND_BUDGET → 4 * 2 ^ 261 * x ≤ 3 * Goldilocks.order ^ 5 :=
    fun x hx => (Nat.mul_le_mul_left _ hx).trans v7_round_budget_le_261
  have hZ14 : 14 * zetaBound k.sys + cosetBound k.sys ≤ V7_ROUND_BUDGET := by
    have hcapEq2 : ∀ (nodes : Array (Node Goldilocks)) (dcol dsel : Nat),
        (nodes.toList.foldl (fun degs node =>
          let d := match node with
            | .const _ | .pub _ => 0
            | .var _ => min (V7_ROUND_BUDGET + 1) dcol
            | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
            | .isTransition => min (V7_ROUND_BUDGET + 1) 1
            | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
            | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
            | .neg a => degs.getD a 0
          degs.push d) #[]) =
        (Id.run do
          let mut degs : Array Nat := Array.mkEmpty nodes.size
          for node in nodes do
            let d := match node with
              | .const _ | .pub _ => 0
              | .var _ => min (V7_ROUND_BUDGET + 1) dcol
              | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
              | .isTransition => min (V7_ROUND_BUDGET + 1) 1
              | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
              | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
              | .neg a => degs.getD a 0
            degs := degs.push d
          return degs) := by
      intro nodes dcol dsel
      have hmk : (Array.mkEmpty nodes.size : Array Nat) = #[] := rfl
      rw [hmk]
      simp only [Id.run, ← Array.forIn_toList]
      generalize nodes.toList = nl
      induction nl with
      | nil => rfl
      | cons a tl ih =>
        have hstep : ∀ (l : List (Node Goldilocks)) (acc : Array Nat),
            l.foldl (fun degs node =>
              let d := match node with
                | .const _ | .pub _ => 0
                | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                | .neg a => degs.getD a 0
              degs.push d) acc =
            (forIn (m := Id) l acc fun node degs =>
              let d := match node with
                | .const _ | .pub _ => 0
                | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                | .neg a => degs.getD a 0
              pure (ForInStep.yield (degs.push d))).run := by
          intro l
          induction l with
          | nil => intro acc; rfl
          | cons hd rest ihr =>
            intro acc
            simp only [List.foldl_cons, List.forIn_cons, Id.run_bind, Id.run_pure]
            exact ihr _
        exact hstep (a :: tl) #[]
    have hZ_bud' : 14 * (k.sys.circuits.foldl (fun acc x => max acc (
        let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
        let dcol := nMax; let dsel := nMax - 1
        let factors := max x.lookupGroupSize 1 + 1
        let maxNode := (x.graph.nodes.toList.foldl (fun degs node =>
          let d := match node with
            | .const _ | .pub _ => 0
            | .var _ => min (V7_ROUND_BUDGET + 1) dcol
            | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
            | .isTransition => min (V7_ROUND_BUDGET + 1) 1
            | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
            | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
            | .neg a => degs.getD a 0
          degs.push d) #[]).foldl max 0
        let boundary := max dcol (dsel + 0)
        max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))) 0) +
        cosetBound k.sys ≤ V7_ROUND_BUDGET := by
      rw [hcosetEq]
      have hfoldEq : k.sys.circuits.foldl (fun acc x => max acc (
          let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
          let dcol := nMax; let dsel := nMax - 1
          let factors := max x.lookupGroupSize 1 + 1
          let maxNode := (x.graph.nodes.toList.foldl (fun degs node =>
            let d := match node with
              | .const _ | .pub _ => 0
              | .var _ => min (V7_ROUND_BUDGET + 1) dcol
              | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
              | .isTransition => min (V7_ROUND_BUDGET + 1) 1
              | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
              | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
              | .neg a => degs.getD a 0
            degs.push d) #[]).foldl max 0
          let boundary := max dcol (dsel + 0)
          max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))) 0 =
        k.sys.circuits.foldl (fun acc x => max acc (
          let nMax := 2 ^ v7MaxLogDegree k.sys.fri.logBlowup false
          let dcol := nMax; let dsel := nMax - 1
          let factors := max x.lookupGroupSize 1 + 1
          let maxNode := (Id.run do
            let mut degs : Array Nat := Array.mkEmpty x.graph.nodes.size
            for node in x.graph.nodes do
              let d := match node with
                | .const _ | .pub _ => 0
                | .var _ => min (V7_ROUND_BUDGET + 1) dcol
                | .isFirstRow | .isLastRow => min (V7_ROUND_BUDGET + 1) dsel
                | .isTransition => min (V7_ROUND_BUDGET + 1) 1
                | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
                | .mul a b => min (V7_ROUND_BUDGET + 1) (degs.getD a 0 + degs.getD b 0)
                | .neg a => degs.getD a 0
              degs := degs.push d
            return degs).foldl max 0
          let boundary := max dcol (dsel + 0)
          max (factors * max maxNode boundary) (nMax * x.quotientDegree + dcol))) 0 := by
        congr 1; funext acc x; dsimp only; rw [hcapEq2]
      rw [hfoldEq]
      exact hZ_bud
    have h14 := Nat.mul_le_mul_left 14 hzbLe
    exact (Nat.add_le_add_right h14 (cosetBound k.sys)).trans hZ_bud'
  have hC14 : 14 * (constraintBound k.sys 5 - 1) ≤ V7_ROUND_BUDGET := by
    rw [hCB_eq]; exact hC_bud
  have hβ : 2 * rowItemBound (v7CanonicalBounds k.sys) ≤ V7_ROUND_BUDGET := by
    rw [hrowItemEq]; exact hβ_bud
  have hγ : 2 * rowItemBound (v7CanonicalBounds k.sys) * lenBound k.sys (v7CanonicalBounds k.sys) ≤
      V7_ROUND_BUDGET := by
    rw [hrowItemEq, hlenEq]; exact hγ_bud
  have hR91 : 91 * (v7CanonicalBounds k.sys).rows ≤ V7_ROUND_BUDGET := by
    rw [hrowsEq]; exact hR_bud
  exact ⟨hmulBud _ hC14, hmulBud _ hZ14, hmulBud _ hβ, hmulBud _ hγ, hmulBud _ hR91,
    hmulBud _ (by omega), hmulBud _ (by omega), hmulBud _ (by omega)⟩

private theorem array_foldl_max_ge_mem {α : Type} (f : α → Nat) (arr : Array α)
    {x : α} (hx : x ∈ arr) :
    f x ≤ arr.foldl (fun acc a => max acc (f a)) 0 := by
  rw [array_foldl_max_eq]
  have hmem : x ∈ arr.toList := Array.mem_toList_iff.mpr hx
  clear hx
  generalize arr.toList = l at hmem ⊢
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact (ih htl).trans (Nat.le_max_right _ _)

private theorem array_foldl_nested_max_ge_mem {α β : Type} (g : α → Array β) (f : β → Nat)
    (arr : Array α) {x : α} (hx : x ∈ arr) {y : β} (hy : y ∈ g x) :
    f y ≤ arr.foldl (fun acc a => (g a).foldl (fun b c => max b (f c)) acc) 0 := by
  have hnest : ∀ (l : List α) (init : Nat),
      l.foldl (fun acc a => (g a).foldl (fun b c => max b (f c)) acc) init =
      max init ((l.map fun a => ((g a).toList.map f).foldr max 0).foldr max 0) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.foldr_cons, ih]
      rw [← Array.foldl_toList, list_foldl_max_eq_foldr_max]
      omega
  rw [← Array.foldl_toList, hnest, Nat.zero_max]
  have hx' : x ∈ arr.toList := Array.mem_toList_iff.mpr hx
  have hy' : y ∈ (g x).toList := Array.mem_toList_iff.mpr hy
  have hinner : f y ≤ ((g x).toList.map f).foldr max 0 := by
    clear hx hx' hy hnest
    generalize (g x).toList = ys at hy' ⊢
    induction ys with
    | nil => cases hy'
    | cons b tl ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hy' with rfl | htl
      · exact Nat.le_max_left _ _
      · exact (ih htl).trans (Nat.le_max_right _ _)
  have houter : ((g x).toList.map f).foldr max 0 ≤
      (arr.toList.map fun a => ((g a).toList.map f).foldr max 0).foldr max 0 := by
    clear hx hy hy' hinner hnest
    generalize arr.toList = xs at hx' ⊢
    induction xs with
    | nil => cases hx'
    | cons a tl ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hx' with rfl | htl
      · exact Nat.le_max_left _ _
      · exact (ih htl).trans (Nat.le_max_right _ _)
  exact hinner.trans houter

/-- Unpack `checkClosurePairsV7 romWidths shards messages = true`: even message count,
`messages.size ≤ 2 * MAX_CLOSURE_PAIRS`, and every closure message has exact length `3`
(`= V7_MIN_MESSAGE_LEN`). -/
theorem checkClosurePairsV7_sound {romWidths : Array Nat} {shards : Nat}
    {messages : Array (BatchMessage Goldilocks)}
    (h : checkClosurePairsV7 romWidths shards messages = true) :
    messages.size % 2 = 0 ∧
    messages.size ≤ 2 * MAX_CLOSURE_PAIRS ∧
    ∀ m ∈ messages, m.args.size = 3 := by
  unfold checkClosurePairsV7 at h
  by_cases hmod : (messages.size % 2 != 0) = true
  · simp [hmod] at h
  simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
  have heven : messages.size % 2 = 0 := by
    simp only [bne_iff_ne, Decidable.not_not] at hmod
    exact hmod
  by_cases hcap : messages.size / 2 > min MAX_CLOSURE_PAIRS (shards * romWidths.size)
  · simp [hcap] at h
  simp only [hcap, ↓reduceIte] at h
  have hmax : messages.size ≤ 2 * MAX_CLOSURE_PAIRS := by omega
  have hloop : ∀ {f : Nat → Option Bool × Nat × Nat × Bool → Id (ForInStep (Option Bool × Nat × Nat × Bool))}
      {xs : List Nat} {st : Option Bool × Nat × Nat × Bool},
      (forIn (m := Id) xs st f).run.1 ≠ some false →
      st.1 = none →
      (∀ i st st', (f i st).run = ForInStep.done st' → st'.1 = some false) →
      (∀ i st st', (f i st).run = ForInStep.yield st' →
        st'.1 = none ∧
        ∃ pull push, messages[2 * i]? = some pull ∧ messages[2 * i + 1]? = some push ∧
          pull.args.size = 3 ∧ push.args.size = 3) →
      ∀ j ∈ xs,
        ∃ pull push, messages[2 * j]? = some pull ∧ messages[2 * j + 1]? = some push ∧
          pull.args.size = 3 ∧ push.args.size = 3 := by
    intro f xs
    induction xs with
    | nil => intro _ _ _ _ _ j hj; cases hj
    | cons i tl ih =>
      intro st hok hstNone hfDone hfYield j hj
      rw [List.forIn_cons] at hok
      simp only [Id.run_bind] at hok
      cases hbi : (f i st).run with
      | done st' =>
        have hf := hfDone i st st' hbi
        simp only [hbi, Id.run_pure, hf] at hok
        exact absurd rfl hok
      | yield st' =>
        simp only [hbi] at hok
        obtain ⟨hst'None, hpair⟩ := hfYield i st st' hbi
        rcases List.mem_cons.mp hj with rfl | htl
        · exact hpair
        · exact ih hok hst'None hfDone hfYield j htl
  rw [Id.run_bind, Std.Legacy.Range.forIn_eq_forIn_range'] at h
  have hallPairs : ∀ j ∈ List.range' ([:messages.size / 2] : Std.Legacy.Range).start
      ([:messages.size / 2] : Std.Legacy.Range).size ([:messages.size / 2] : Std.Legacy.Range).step,
      ∃ pull push, messages[2 * j]? = some pull ∧ messages[2 * j + 1]? = some push ∧
        pull.args.size = 3 ∧ push.args.size = 3 := by
    have hdone : ∀ (f : Nat → Option Bool × Nat × Nat × Bool → Id (ForInStep (Option Bool × Nat × Nat × Bool)))
        (xs : List Nat) (st : Option Bool × Nat × Nat × Bool),
        (forIn (m := Id) xs st f).run.1 ≠ some false →
        st.1 = none →
        (∀ i st st', (f i st).run = ForInStep.done st' → st'.1 = some false) →
        (∀ i st st', (f i st).run = ForInStep.yield st' →
          st'.1 = none ∧
          ∃ pull push, messages[2 * i]? = some pull ∧ messages[2 * i + 1]? = some push ∧
            pull.args.size = 3 ∧ push.args.size = 3) →
        ∀ j ∈ xs,
          ∃ pull push, messages[2 * j]? = some pull ∧ messages[2 * j + 1]? = some push ∧
            pull.args.size = 3 ∧ push.args.size = 3 :=
      fun _ _ _ h1 h2 h3 h4 => hloop h1 h2 h3 h4
    clear hloop
    split at h
    · rename_i r heq
      simp only [Id.run_pure] at h
      subst h
      have hne' := ne_of_eq_of_ne heq (by decide : some true ≠ some false)
      clear heq
      refine hdone _ _ _ hne' rfl ?_ ?_
      · clear hne' hdone
        intro i st st' hrun
        cases hp1 : messages[2 * i]? with
        | none => rw [hp1] at hrun; cases hrun; rfl
        | some pull =>
          rw [hp1] at hrun; dsimp only at hrun
          cases hp2 : messages[2 * i + 1]? with
          | none => rw [hp2] at hrun; cases hrun; rfl
          | some push =>
            rw [hp2] at hrun; dsimp only at hrun
            by_cases hc1 : (pull.multiplicity.add Goldilocks.one != Goldilocks.zero) = true
            · rw [ite_eq_left hc1] at hrun; cases hrun; rfl
            rw [ite_eq_right hc1] at hrun
            by_cases hc2 : (push.multiplicity != Goldilocks.one) = true
            · rw [ite_eq_left hc2] at hrun; cases hrun; rfl
            rw [ite_eq_right hc2] at hrun
            by_cases hc3 : (pull.args.size != 3 || push.args.size != 3) = true
            · rw [ite_eq_left hc3] at hrun; cases hrun; rfl
            rw [ite_eq_right hc3] at hrun
            cases ha0 : pull.args[0]? with
            | none => rw [ha0] at hrun; cases hrun; rfl
            | some pullCh =>
              rw [ha0] at hrun; dsimp only at hrun
              cases hb0 : push.args[0]? with
              | none => rw [hb0] at hrun; cases hrun; rfl
              | some pushCh =>
                rw [hb0] at hrun; dsimp only at hrun
                by_cases hc4 : (pullCh.val.toNat != MEMSEG_CHANNEL || pushCh.val.toNat != MEMSEG_CHANNEL) = true
                · rw [ite_eq_left hc4] at hrun; cases hrun; rfl
                rw [ite_eq_right hc4] at hrun
                cases ha1 : pull.args[1]? with
                | none => rw [ha1] at hrun; cases hrun; rfl
                | some pullW =>
                  rw [ha1] at hrun; dsimp only at hrun
                  cases hb1 : push.args[1]? with
                  | none => rw [hb1] at hrun; cases hrun; rfl
                  | some pushW =>
                    rw [hb1] at hrun; dsimp only at hrun
                    by_cases hc5 : (pushW.val.toNat != pullW.val.toNat || !romWidths.contains pullW.val.toNat) = true
                    · rw [ite_eq_left hc5] at hrun; cases hrun; rfl
                    rw [ite_eq_right hc5] at hrun
                    cases ha2 : pull.args[2]? with
                    | none => rw [ha2] at hrun; cases hrun; rfl
                    | some pullA =>
                      rw [ha2] at hrun; dsimp only at hrun
                      cases hb2 : push.args[2]? with
                      | none => rw [hb2] at hrun; cases hrun; rfl
                      | some pushB =>
                        rw [hb2] at hrun; dsimp only at hrun
                        by_cases hc6 : pullA.val.toNat ≥ pushB.val.toNat
                        · rw [ite_eq_left hc6] at hrun; cases hrun; rfl
                        rw [ite_eq_right hc6] at hrun
                        by_cases hc7 : st.2.2.2 = true
                        · rw [ite_eq_left hc7] at hrun
                          by_cases hc8 : pullW.val.toNat < st.2.1
                          · rw [ite_eq_left hc8] at hrun; cases hrun; rfl
                          rw [ite_eq_right hc8] at hrun
                          by_cases hc9 : (pullW.val.toNat == st.2.1 && decide (pullA.val.toNat < st.2.2.1)) = true
                          · rw [ite_eq_left hc9] at hrun; cases hrun; rfl
                          rw [ite_eq_right hc9] at hrun; cases hrun
                        · rw [ite_eq_right hc7] at hrun; cases hrun
      · clear hne' hdone
        intro i st st' hrun
        cases hp1 : messages[2 * i]? with
        | none => rw [hp1] at hrun; cases hrun
        | some pull =>
          rw [hp1] at hrun; dsimp only at hrun
          cases hp2 : messages[2 * i + 1]? with
          | none => rw [hp2] at hrun; cases hrun
          | some push =>
            rw [hp2] at hrun; dsimp only at hrun
            by_cases hc1 : (pull.multiplicity.add Goldilocks.one != Goldilocks.zero) = true
            · rw [ite_eq_left hc1] at hrun; cases hrun
            rw [ite_eq_right hc1] at hrun
            by_cases hc2 : (push.multiplicity != Goldilocks.one) = true
            · rw [ite_eq_left hc2] at hrun; cases hrun
            rw [ite_eq_right hc2] at hrun
            by_cases hc3 : (pull.args.size != 3 || push.args.size != 3) = true
            · rw [ite_eq_left hc3] at hrun; cases hrun
            rw [ite_eq_right hc3] at hrun
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hc3
            have hst1 : st'.1 = none := by
              cases ha0 : pull.args[0]? with
              | none => rw [ha0] at hrun; cases hrun
              | some pullCh =>
                rw [ha0] at hrun; dsimp only at hrun
                cases hb0 : push.args[0]? with
                | none => rw [hb0] at hrun; cases hrun
                | some pushCh =>
                  rw [hb0] at hrun; dsimp only at hrun
                  by_cases hc4 : (pullCh.val.toNat != MEMSEG_CHANNEL || pushCh.val.toNat != MEMSEG_CHANNEL) = true
                  · rw [ite_eq_left hc4] at hrun; cases hrun
                  rw [ite_eq_right hc4] at hrun
                  cases ha1 : pull.args[1]? with
                  | none => rw [ha1] at hrun; cases hrun
                  | some pullW =>
                    rw [ha1] at hrun; dsimp only at hrun
                    cases hb1 : push.args[1]? with
                    | none => rw [hb1] at hrun; cases hrun
                    | some pushW =>
                      rw [hb1] at hrun; dsimp only at hrun
                      by_cases hc5 : (pushW.val.toNat != pullW.val.toNat || !romWidths.contains pullW.val.toNat) = true
                      · rw [ite_eq_left hc5] at hrun; cases hrun
                      rw [ite_eq_right hc5] at hrun
                      cases ha2 : pull.args[2]? with
                      | none => rw [ha2] at hrun; cases hrun
                      | some pullA =>
                        rw [ha2] at hrun; dsimp only at hrun
                        cases hb2 : push.args[2]? with
                        | none => rw [hb2] at hrun; cases hrun
                        | some pushB =>
                          rw [hb2] at hrun; dsimp only at hrun
                          by_cases hc6 : pullA.val.toNat ≥ pushB.val.toNat
                          · rw [ite_eq_left hc6] at hrun; cases hrun
                          rw [ite_eq_right hc6] at hrun
                          by_cases hc7 : st.2.2.2 = true
                          · rw [ite_eq_left hc7] at hrun
                            by_cases hc8 : pullW.val.toNat < st.2.1
                            · rw [ite_eq_left hc8] at hrun; cases hrun
                            rw [ite_eq_right hc8] at hrun
                            by_cases hc9 : (pullW.val.toNat == st.2.1 && decide (pullA.val.toNat < st.2.2.1)) = true
                            · rw [ite_eq_left hc9] at hrun; cases hrun
                            rw [ite_eq_right hc9] at hrun; cases hrun; rfl
                          · rw [ite_eq_right hc7] at hrun; cases hrun; rfl
            exact ⟨hst1, pull, push, rfl, rfl, hc3.1, hc3.2⟩
    · rename_i heq
      have hne' := ne_of_eq_of_ne heq (by decide : none ≠ some false)
      clear h heq
      refine hdone _ _ _ hne' rfl ?_ ?_
      · clear hne' hdone
        intro i st st' hrun
        cases hp1 : messages[2 * i]? with
        | none => rw [hp1] at hrun; cases hrun; rfl
        | some pull =>
          rw [hp1] at hrun; dsimp only at hrun
          cases hp2 : messages[2 * i + 1]? with
          | none => rw [hp2] at hrun; cases hrun; rfl
          | some push =>
            rw [hp2] at hrun; dsimp only at hrun
            by_cases hc1 : (pull.multiplicity.add Goldilocks.one != Goldilocks.zero) = true
            · rw [ite_eq_left hc1] at hrun; cases hrun; rfl
            rw [ite_eq_right hc1] at hrun
            by_cases hc2 : (push.multiplicity != Goldilocks.one) = true
            · rw [ite_eq_left hc2] at hrun; cases hrun; rfl
            rw [ite_eq_right hc2] at hrun
            by_cases hc3 : (pull.args.size != 3 || push.args.size != 3) = true
            · rw [ite_eq_left hc3] at hrun; cases hrun; rfl
            rw [ite_eq_right hc3] at hrun
            cases ha0 : pull.args[0]? with
            | none => rw [ha0] at hrun; cases hrun; rfl
            | some pullCh =>
              rw [ha0] at hrun; dsimp only at hrun
              cases hb0 : push.args[0]? with
              | none => rw [hb0] at hrun; cases hrun; rfl
              | some pushCh =>
                rw [hb0] at hrun; dsimp only at hrun
                by_cases hc4 : (pullCh.val.toNat != MEMSEG_CHANNEL || pushCh.val.toNat != MEMSEG_CHANNEL) = true
                · rw [ite_eq_left hc4] at hrun; cases hrun; rfl
                rw [ite_eq_right hc4] at hrun
                cases ha1 : pull.args[1]? with
                | none => rw [ha1] at hrun; cases hrun; rfl
                | some pullW =>
                  rw [ha1] at hrun; dsimp only at hrun
                  cases hb1 : push.args[1]? with
                  | none => rw [hb1] at hrun; cases hrun; rfl
                  | some pushW =>
                    rw [hb1] at hrun; dsimp only at hrun
                    by_cases hc5 : (pushW.val.toNat != pullW.val.toNat || !romWidths.contains pullW.val.toNat) = true
                    · rw [ite_eq_left hc5] at hrun; cases hrun; rfl
                    rw [ite_eq_right hc5] at hrun
                    cases ha2 : pull.args[2]? with
                    | none => rw [ha2] at hrun; cases hrun; rfl
                    | some pullA =>
                      rw [ha2] at hrun; dsimp only at hrun
                      cases hb2 : push.args[2]? with
                      | none => rw [hb2] at hrun; cases hrun; rfl
                      | some pushB =>
                        rw [hb2] at hrun; dsimp only at hrun
                        by_cases hc6 : pullA.val.toNat ≥ pushB.val.toNat
                        · rw [ite_eq_left hc6] at hrun; cases hrun; rfl
                        rw [ite_eq_right hc6] at hrun
                        by_cases hc7 : st.2.2.2 = true
                        · rw [ite_eq_left hc7] at hrun
                          by_cases hc8 : pullW.val.toNat < st.2.1
                          · rw [ite_eq_left hc8] at hrun; cases hrun; rfl
                          rw [ite_eq_right hc8] at hrun
                          by_cases hc9 : (pullW.val.toNat == st.2.1 && decide (pullA.val.toNat < st.2.2.1)) = true
                          · rw [ite_eq_left hc9] at hrun; cases hrun; rfl
                          rw [ite_eq_right hc9] at hrun; cases hrun
                        · rw [ite_eq_right hc7] at hrun; cases hrun
      · clear hne' hdone
        intro i st st' hrun
        cases hp1 : messages[2 * i]? with
        | none => rw [hp1] at hrun; cases hrun
        | some pull =>
          rw [hp1] at hrun; dsimp only at hrun
          cases hp2 : messages[2 * i + 1]? with
          | none => rw [hp2] at hrun; cases hrun
          | some push =>
            rw [hp2] at hrun; dsimp only at hrun
            by_cases hc1 : (pull.multiplicity.add Goldilocks.one != Goldilocks.zero) = true
            · rw [ite_eq_left hc1] at hrun; cases hrun
            rw [ite_eq_right hc1] at hrun
            by_cases hc2 : (push.multiplicity != Goldilocks.one) = true
            · rw [ite_eq_left hc2] at hrun; cases hrun
            rw [ite_eq_right hc2] at hrun
            by_cases hc3 : (pull.args.size != 3 || push.args.size != 3) = true
            · rw [ite_eq_left hc3] at hrun; cases hrun
            rw [ite_eq_right hc3] at hrun
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hc3
            have hst1 : st'.1 = none := by
              cases ha0 : pull.args[0]? with
              | none => rw [ha0] at hrun; cases hrun
              | some pullCh =>
                rw [ha0] at hrun; dsimp only at hrun
                cases hb0 : push.args[0]? with
                | none => rw [hb0] at hrun; cases hrun
                | some pushCh =>
                  rw [hb0] at hrun; dsimp only at hrun
                  by_cases hc4 : (pullCh.val.toNat != MEMSEG_CHANNEL || pushCh.val.toNat != MEMSEG_CHANNEL) = true
                  · rw [ite_eq_left hc4] at hrun; cases hrun
                  rw [ite_eq_right hc4] at hrun
                  cases ha1 : pull.args[1]? with
                  | none => rw [ha1] at hrun; cases hrun
                  | some pullW =>
                    rw [ha1] at hrun; dsimp only at hrun
                    cases hb1 : push.args[1]? with
                    | none => rw [hb1] at hrun; cases hrun
                    | some pushW =>
                      rw [hb1] at hrun; dsimp only at hrun
                      by_cases hc5 : (pushW.val.toNat != pullW.val.toNat || !romWidths.contains pullW.val.toNat) = true
                      · rw [ite_eq_left hc5] at hrun; cases hrun
                      rw [ite_eq_right hc5] at hrun
                      cases ha2 : pull.args[2]? with
                      | none => rw [ha2] at hrun; cases hrun
                      | some pullA =>
                        rw [ha2] at hrun; dsimp only at hrun
                        cases hb2 : push.args[2]? with
                        | none => rw [hb2] at hrun; cases hrun
                        | some pushB =>
                          rw [hb2] at hrun; dsimp only at hrun
                          by_cases hc6 : pullA.val.toNat ≥ pushB.val.toNat
                          · rw [ite_eq_left hc6] at hrun; cases hrun
                          rw [ite_eq_right hc6] at hrun
                          by_cases hc7 : st.2.2.2 = true
                          · rw [ite_eq_left hc7] at hrun
                            by_cases hc8 : pullW.val.toNat < st.2.1
                            · rw [ite_eq_left hc8] at hrun; cases hrun
                            rw [ite_eq_right hc8] at hrun
                            by_cases hc9 : (pullW.val.toNat == st.2.1 && decide (pullA.val.toNat < st.2.2.1)) = true
                            · rw [ite_eq_left hc9] at hrun; cases hrun
                            rw [ite_eq_right hc9] at hrun; cases hrun; rfl
                          · rw [ite_eq_right hc7] at hrun; cases hrun; rfl
            exact ⟨hst1, pull, push, rfl, rfl, hc3.1, hc3.2⟩
  refine ⟨heven, hmax, fun m hm => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := Array.getElem_of_mem hm
  have hjmem : idx / 2 ∈ List.range' ([:messages.size / 2] : Std.Legacy.Range).start
      ([:messages.size / 2] : Std.Legacy.Range).size ([:messages.size / 2] : Std.Legacy.Range).step := by
    simp only [List.mem_range', Std.Legacy.Range.size]
    exact ⟨idx / 2, by omega, by omega⟩
  obtain ⟨pull, push, hpull, hpush, hpull3, hpush3⟩ := hallPairs (idx / 2) hjmem
  by_cases hpar : idx % 2 = 0
  · have heq : 2 * (idx / 2) = idx := by omega
    rw [heq, Array.getElem?_eq_getElem hidx] at hpull
    cases Option.some.inj hpull
    exact hpull3
  · have heq : 2 * (idx / 2) + 1 = idx := by omega
    rw [heq, Array.getElem?_eq_getElem hidx] at hpush
    cases Option.some.inj hpush
    exact hpush3

/-- **Unconditional Batch Coverage under `v7BatchBounds` (`v7BatchPreambleOkWith_within_v7BatchBounds`):**
Every batch preamble admitted by `v7BatchPreambleOkWith policy false 0 0 sys pb = true`
(with `sys.maxLogDegree = v7MaxLogDegree sys.fri.logBlowup false`) satisfies BOTH
`PreOk sys (v7BatchBounds sys pb.batch.preamble) pb.batch.preamble` AND
`RowBudgetOk sys (v7BatchBounds sys pb.batch.preamble) pb.batch.preamble`, including
multi-claim shards (`hdr.claims.size > 1`) and long claims (`c.size > lenKey`). -/
theorem v7BatchPreambleOkWith_within_v7BatchBounds {P : Type} {policy : V7RomPolicy}
    {sys : System Goldilocks Digest64}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (hmaxEq : sys.maxLogDegree = v7MaxLogDegree sys.fri.logBlowup false)
    (hpre : v7BatchPreambleOkWith policy false 0 0 sys pb = true) :
    let B := v7BatchBounds sys pb.batch.preamble
    PreOk sys B pb.batch.preamble ∧
    RowBudgetOk sys B pb.batch.preamble ∧
    (∀ hdr ∈ pb.batch.preamble.headers,
      hdr.claims.size ≤ B.claims ∧
      ∀ c ∈ hdr.claims, c.size ≤ B.len) ∧
    (∀ m ∈ pb.batch.preamble.messages, m.args.size ≤ B.len) := by
  have hg := v7BatchPreambleOkWith_sound hpre
  have hclos := checkClosurePairsV7_sound hg.2.2.2.2.2.2.2.2.1
  have hhdrAll := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hclaimsLe : ∀ hdr ∈ pb.batch.preamble.headers,
      hdr.claims.size ≤ (v7BatchBounds sys pb.batch.preamble).claims := fun hdr hmem => by
    unfold v7BatchBounds v7PreambleMaxShardClaims
    exact (array_foldl_max_ge_mem (fun h : ShardHeader Goldilocks Digest64 => h.claims.size)
      pb.batch.preamble.headers hmem).trans (Nat.le_max_right _ _)
  have hclaimLenLe : ∀ hdr ∈ pb.batch.preamble.headers, ∀ c ∈ hdr.claims,
      c.size ≤ (v7BatchBounds sys pb.batch.preamble).len := fun hdr hmem c hc => by
    unfold v7BatchBounds v7PreambleMaxClaimLen
    dsimp only
    have h1 := array_foldl_nested_max_ge_mem (fun h : ShardHeader Goldilocks Digest64 => h.claims)
      (fun cl : Array Goldilocks => cl.size) pb.batch.preamble.headers hmem hc
    exact h1.trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hmsgLenLe : ∀ m ∈ pb.batch.preamble.messages,
      m.args.size ≤ (v7BatchBounds sys pb.batch.preamble).len := fun m hm => by
    have h3 : m.args.size = 3 := hclos.2.2 m hm
    unfold v7BatchBounds V7_MIN_MESSAGE_LEN
    dsimp only
    omega
  have hPreOk : PreOk sys (v7BatchBounds sys pb.batch.preamble) pb.batch.preamble := {
    shards := Nat.le_refl _
    header := fun hdr hmem => {
      active := (hhdrAll hdr hmem).1
      logDegrees := (hhdrAll hdr hmem).2.2.1
      logDegree_le := fun pos => by
        by_cases hpos : pos < hdr.logDegrees.size
        · have hlt : pos < (activeIndices hdr.active).length := by
            rw [← (hhdrAll hdr hmem).2.2.1]; exact hpos
          have hpMem : ((activeIndices hdr.active)[pos]'hlt, pos) ∈ (activeIndices hdr.active).zipIdx :=
            List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hlt)
          have hle := ((hhdrAll hdr hmem).2.2.2.2 _ hpMem).2.1
          rw [hmaxEq]; exact hle
        · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hpos),
            Option.getD_none]
          exact Nat.zero_le _
      claims := hclaimsLe hdr hmem
      claim_len := hclaimLenLe hdr hmem }
    messages := Nat.le_refl _
    message_len := hmsgLenLe }
  have hRowOk : RowBudgetOk sys (v7BatchBounds sys pb.batch.preamble) pb.batch.preamble := {
    rows := Nat.le_refl _
    lookupRows := Nat.le_refl _ }
  exact ⟨hPreOk, hRowOk, fun hdr hmem => ⟨hclaimsLe hdr hmem, hclaimLenLe hdr hmem⟩, hmsgLenLe⟩

/-- Exact equality between `lenBound sys (v7BatchBounds sys pre)` and `v7BatchPreambleOkWith`'s
`maxLen = max (max V7_MIN_MESSAGE_LEN maxLk) (v7PreambleMaxClaimLen pre)`. -/
theorem lenBound_v7BatchBounds_eq (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) :
    lenBound sys (v7BatchBounds sys pre) =
      max (max V7_MIN_MESSAGE_LEN (sys.circuits.foldl (fun acc c =>
        c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0))
        (v7PreambleMaxClaimLen pre) := by
  unfold lenBound v7BatchBounds
  dsimp only
  have hmaxLkEq :
      (sys.circuits.toList.map fun c =>
        (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0).foldr max 0 =
      sys.circuits.foldl (fun acc c => c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0 := by
    have hnest : ∀ (l : List (Circuit Goldilocks)) (init : Nat),
        l.foldl (fun acc c => c.graph.lookups.foldl (fun a l => max a l.args.size) acc) init =
        max init ((l.map fun c => (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0).foldr max 0) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a tl ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.foldr_cons, ih]
        rw [← Array.foldl_toList, list_foldl_max_eq_foldr_max]
        omega
    rw [← Array.foldl_toList, hnest]
    simp
  rw [hmaxLkEq]
  omega

/-- **Unconditional Rectangular Item-Length Budget (`v7BatchPreambleOkWith_rectBudget`):**
Because `v7BatchPreambleOkWith` directly enforces `2 * rectItems * maxLen ≤ V7_ROUND_BUDGET`
for `rectItems = headers.size * max 1 maxShardClaims + messages.size + unweightedLookupRows`,
`2 * rowItemBound (v7BatchBounds sys pb.batch.preamble) * lenBound sys (v7BatchBounds sys pb.batch.preamble) ≤ V7_ROUND_BUDGET`
holds **unconditionally** for EVERY batch preamble accepted by `v7BatchPreambleOkWith`
(including arbitrary heterogeneous multi-shard claim shapes). -/
theorem v7BatchPreambleOkWith_rectBudget {P : Type} {policy : V7RomPolicy} {isZk : Bool}
    {minLogDegree randomizerWidth : Nat} {sys : System Goldilocks Digest64}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (hpre : v7BatchPreambleOkWith policy isZk minLogDegree randomizerWidth sys pb = true) :
    2 * rowItemBound (v7BatchBounds sys pb.batch.preamble) *
      lenBound sys (v7BatchBounds sys pb.batch.preamble) ≤ V7_ROUND_BUDGET := by
  have hc := v7BatchPreambleOkWith_sound_core hpre
  rw [lenBound_v7BatchBounds_eq]
  have hrowEq : rowItemBound (v7BatchBounds sys pb.batch.preamble) =
      pb.batch.preamble.headers.size *
        max 1 (pb.batch.preamble.headers.foldl (fun acc h => max acc h.claims.size) 0) +
        pb.batch.preamble.messages.size +
        Admissible.preambleRows (fun c => c.graph.lookups.size) sys pb.batch.preamble := by
    unfold rowItemBound v7BatchBounds v7PreambleMaxShardClaims
    dsimp only
    omega
  rw [hrowEq]
  exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- All five `GoldilocksExt5JohnsonPinnedInnerMulti` numeric bounds (`hC`, `hZ`, `hβ`, `hγ`, `hpin`)
for `B := v7BatchBounds k.sys pb.batch.preamble`, discharged from `decodeV7Key vkBytes = some k`,
`v7BatchPreambleOkWith policy false 0 0 k.sys pb = true`, and the rectangular item-length budget
`2 * rowItemBound B * lenBound k.sys B ≤ V7_ROUND_BUDGET`.
Note: `hC`, `hZ`, and `hpin` hold unconditionally from `(hvk, hpre)`; the rectangular budget
`hRectBudget` is automatically discharged for all single-shard batches
(`v7BatchBounds_rectBudget_of_single_shard`), all uniform-claim-count multi-shard batches
(`v7BatchBounds_rectBudget_of_uniform_claims`), and all canonical `≤ 1`-claim batches
(`v7BatchBounds_rectBudget_of_canonical_claims`). -/
theorem decodeV7Key_v7BatchBounds_implies_qrom_bounds {P : Type} {policy : V7RomPolicy}
    {vkBytes : ByteArray} {k : DecodedV7Key}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    (hpre : v7BatchPreambleOkWith policy false 0 0 k.sys pb = true)
    (hRectBudget : 2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) *
      lenBound k.sys (v7BatchBounds k.sys pb.batch.preamble) ≤ V7_ROUND_BUDGET) :
    let sys := k.sys
    let B := v7BatchBounds sys pb.batch.preamble
    4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5 := by
  have hcan := decodeV7Key_implies_qrom_bounds hvk
  have hpg := v7BatchPreambleOkWith_sound hpre
  have hrowsLe : (v7BatchBounds k.sys pb.batch.preamble).rows ≤ (v7CanonicalBounds k.sys).rows := by
    unfold v7BatchBounds v7CanonicalBounds
    exact hpg.2.2.2.2.2.2.2.2.2.2.2.1
  have hlenPos : 1 ≤ lenBound k.sys (v7BatchBounds k.sys pb.batch.preamble) := by
    rw [lenBound_v7BatchBounds_eq]
    unfold V7_MIN_MESSAGE_LEN
    omega
  have hβBud : 2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) ≤ V7_ROUND_BUDGET :=
    (Nat.le_mul_of_pos_right _ hlenPos).trans hRectBudget
  have hmulBud : ∀ x : Nat, x ≤ V7_ROUND_BUDGET → 4 * 2 ^ 261 * x ≤ 3 * Goldilocks.order ^ 5 :=
    fun x hx => (Nat.mul_le_mul_left _ hx).trans v7_round_budget_le_261
  exact ⟨hcan.1, hcan.2.1, hmulBud _ hβBud, hmulBud _ hRectBudget,
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 91 hrowsLe)).trans hcan.2.2.2.2.1,
    hcan.2.2.2.2.2.1, hcan.2.2.2.2.2.2.1,
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 45 hrowsLe)).trans hcan.2.2.2.2.2.2.2⟩

/-- Automatic discharge of `hRectBudget` for ANY batch whose shards have uniform claim count
(including ALL single-shard batches with arbitrary claim counts and lengths, and ALL multi-shard
batches where every shard carries the same number of claims `0`, `1`, or `c`). -/
theorem v7BatchBounds_rectBudget_of_uniform_claims {P : Type} {policy : V7RomPolicy}
    {vkBytes : ByteArray} {k : DecodedV7Key}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    (hpre : v7BatchPreambleOkWith policy false 0 0 k.sys pb = true)
    (hUniform : ∀ hdr ∈ pb.batch.preamble.headers,
      hdr.claims.size = v7PreambleMaxShardClaims pb.batch.preamble) :
    2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) *
      lenBound k.sys (v7BatchBounds k.sys pb.batch.preamble) ≤ V7_ROUND_BUDGET := by
  have _ := hvk
  have hpg := v7BatchPreambleOkWith_sound hpre
  have hclos := checkClosurePairsV7_sound hpg.2.2.2.2.2.2.2.2.1
  rw [lenBound_v7BatchBounds_eq]
  by_cases hzero : v7PreambleMaxShardClaims pb.batch.preamble = 0
  · have hmaxLen0 : v7PreambleMaxClaimLen pb.batch.preamble = 0 := by
      unfold v7PreambleMaxClaimLen
      have hfold : ∀ (hs : List (ShardHeader Goldilocks Digest64)) (init : Nat),
          (∀ h ∈ hs, h.claims.size = 0) →
          hs.foldl (fun acc h => h.claims.foldl (fun a cl => max a cl.size) acc) init = init := by
        intro hs
        induction hs with
        | nil => intro init _; rfl
        | cons hd tl ih =>
          intro init hall
          have hhd0 : hd.claims.size = 0 := hall hd List.mem_cons_self
          have hhdNil : hd.claims.toList = [] := by
            cases hcl : hd.claims.toList with
            | nil => rfl
            | cons _ _ =>
              have := Array.length_toList (xs := hd.claims)
              rw [hcl] at this; simp at this; omega
          simp only [List.foldl_cons]
          rw [← Array.foldl_toList, hhdNil, List.foldl_nil]
          exact ih init fun x hx => hall x (List.mem_cons_of_mem hd hx)
      rw [← Array.foldl_toList]
      exact hfold pb.batch.preamble.headers.toList 0 fun h hm =>
        (hUniform h (Array.mem_toList_iff.mp hm)).trans hzero
    rw [hmaxLen0, Nat.max_zero]
    let lenKey := max V7_MIN_MESSAGE_LEN (k.sys.circuits.foldl (fun acc c =>
      c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0)
    let maxItems := min (V7_ROUND_BUDGET / (2 * lenKey)) (Goldilocks.order - 1)
    have hshLe : pb.batch.preamble.headers.size ≤ V7_ADMISSION_SHARDS := by
      have := hpg.2.1; unfold V7_MAX_BATCH_SHARDS V7_ADMISSION_SHARDS at *; omega
    have hmsgLe : pb.batch.preamble.messages.size ≤ 2 * MAX_CLOSURE_PAIRS := hclos.2.1
    have hlrLe : Admissible.preambleRows (fun c => c.graph.lookups.size) k.sys pb.batch.preamble ≤
        maxItems - V7_FIXED_ITEMS := hpg.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlrPos : 0 < maxItems - V7_FIXED_ITEMS := hpg.2.2.2.2.2.2.2.2.2.2.1
    have hitemLe : rowItemBound (v7BatchBounds k.sys pb.batch.preamble) ≤ maxItems := by
      unfold rowItemBound v7BatchBounds V7_FIXED_ITEMS at *
      dsimp only
      rw [hzero]
      simp only [Nat.max_zero, Nat.mul_one]
      omega
    have hmaxItemsLe : 2 * maxItems * lenKey ≤ V7_ROUND_BUDGET := by
      have h1 : maxItems ≤ V7_ROUND_BUDGET / (2 * lenKey) := Nat.min_le_left _ _
      have h2 := Nat.mul_le_mul_left (2 * lenKey) h1
      have h3 := Nat.mul_div_le V7_ROUND_BUDGET (2 * lenKey)
      have hcomm : 2 * maxItems * lenKey = 2 * lenKey * maxItems := by ring
      rw [hcomm]
      exact h2.trans h3
    exact (Nat.mul_le_mul_right lenKey (Nat.mul_le_mul_left 2 hitemLe)).trans hmaxItemsLe
  · have htotEq : pb.batch.preamble.headers.foldl (fun acc h => acc + h.claims.size) 0 =
        pb.batch.preamble.headers.size * v7PreambleMaxShardClaims pb.batch.preamble := by
      have hsum : ∀ (hs : List (ShardHeader Goldilocks Digest64)) (c init : Nat),
          (∀ h ∈ hs, h.claims.size = c) →
          hs.foldl (fun acc h => acc + h.claims.size) init = init + hs.length * c := by
        intro hs
        induction hs with
        | nil => intro c init _; simp
        | cons hd tl ih =>
          intro c init hall
          simp only [List.foldl_cons, List.length_cons, hall hd List.mem_cons_self]
          rw [ih c (init + c) (fun x hx => hall x (List.mem_cons_of_mem hd hx))]
          rw [Nat.succ_mul]
          omega
      rw [← Array.foldl_toList, hsum _ _ 0 (fun h hm => hUniform h (Array.mem_toList_iff.mp hm))]
      simp
    have hrowEq : rowItemBound (v7BatchBounds k.sys pb.batch.preamble) =
        pb.batch.preamble.headers.foldl (fun acc h => acc + h.claims.size) 0 +
          pb.batch.preamble.messages.size +
          Admissible.preambleRows (fun c => c.graph.lookups.size) k.sys pb.batch.preamble := by
      unfold rowItemBound v7BatchBounds
      dsimp only
      have hmax1 : max 1 (v7PreambleMaxShardClaims pb.batch.preamble) =
          v7PreambleMaxShardClaims pb.batch.preamble := by omega
      rw [hmax1, htotEq]
      omega
    rw [hrowEq]
    exact hpg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Automatic discharge of `hRectBudget` for ANY single-shard batch (`headers.size = 1`),
with arbitrary claim count and arbitrary claim length. -/
theorem v7BatchBounds_rectBudget_of_single_shard {P : Type} {policy : V7RomPolicy}
    {vkBytes : ByteArray} {k : DecodedV7Key}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    (hpre : v7BatchPreambleOkWith policy false 0 0 k.sys pb = true)
    (h1 : pb.batch.preamble.headers.size = 1) :
    2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) *
      lenBound k.sys (v7BatchBounds k.sys pb.batch.preamble) ≤ V7_ROUND_BUDGET := by
  refine v7BatchBounds_rectBudget_of_uniform_claims hvk hpre fun hdr hmem => ?_
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hmem
  have hi0 : i = 0 := by omega
  subst hi0
  unfold v7PreambleMaxShardClaims
  have htl : pb.batch.preamble.headers.toList = [pb.batch.preamble.headers[0]'hi] := by
    cases hl : pb.batch.preamble.headers.toList with
    | nil => have := Array.length_toList (xs := pb.batch.preamble.headers); rw [hl] at this; simp at this; omega
    | cons a tl =>
      cases tl with
      | nil =>
        have h0 : a = pb.batch.preamble.headers[0]'hi := by
          have := congrArg (fun l => l[0]?) hl
          simp only [Array.getElem?_toList, Array.getElem?_eq_getElem hi, List.getElem?_cons_zero] at this
          exact Option.some.inj this.symm
        rw [h0]
      | cons _ _ =>
        have := Array.length_toList (xs := pb.batch.preamble.headers)
        rw [hl] at this; simp at this; omega
  rw [← Array.foldl_toList, htl]
  simp

/-- Automatic discharge of `hRectBudget` for ANY batch in the canonical single-or-zero-claim
short-claim regime (`maxShardClaims ≤ 1` and `maxClaimLen ≤ max V7_MIN_MESSAGE_LEN maxLk`),
even with heterogeneous `0`/`1` claims across up to `4,096` shards. -/
theorem v7BatchBounds_rectBudget_of_canonical_claims {P : Type} {policy : V7RomPolicy}
    {vkBytes : ByteArray} {k : DecodedV7Key}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    (hpre : v7BatchPreambleOkWith policy false 0 0 k.sys pb = true)
    (hclLe1 : v7PreambleMaxShardClaims pb.batch.preamble ≤ 1)
    (hlenLe : v7PreambleMaxClaimLen pb.batch.preamble ≤
      max V7_MIN_MESSAGE_LEN (k.sys.circuits.foldl (fun acc c =>
        c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0)) :
    2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) *
      lenBound k.sys (v7BatchBounds k.sys pb.batch.preamble) ≤ V7_ROUND_BUDGET := by
  have _ := hvk
  have hpg := v7BatchPreambleOkWith_sound hpre
  have hclos := checkClosurePairsV7_sound hpg.2.2.2.2.2.2.2.2.1
  rw [lenBound_v7BatchBounds_eq]
  let lenKey := max V7_MIN_MESSAGE_LEN (k.sys.circuits.foldl (fun acc c =>
    c.graph.lookups.foldl (fun a l => max a l.args.size) acc) 0)
  have hmaxEq : max lenKey (v7PreambleMaxClaimLen pb.batch.preamble) = lenKey :=
    Nat.max_eq_left hlenLe
  change 2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) *
      max lenKey (v7PreambleMaxClaimLen pb.batch.preamble) ≤ V7_ROUND_BUDGET
  rw [hmaxEq]
  let maxItems := min (V7_ROUND_BUDGET / (2 * lenKey)) (Goldilocks.order - 1)
  have hshLe : pb.batch.preamble.headers.size ≤ V7_ADMISSION_SHARDS := by
    have := hpg.2.1; unfold V7_MAX_BATCH_SHARDS V7_ADMISSION_SHARDS at *; omega
  have hmsgLe : pb.batch.preamble.messages.size ≤ 2 * MAX_CLOSURE_PAIRS := hclos.2.1
  have hlrLe : Admissible.preambleRows (fun c => c.graph.lookups.size) k.sys pb.batch.preamble ≤
      maxItems - V7_FIXED_ITEMS := hpg.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlrPos : 0 < maxItems - V7_FIXED_ITEMS := hpg.2.2.2.2.2.2.2.2.2.2.1
  have hitemLe : rowItemBound (v7BatchBounds k.sys pb.batch.preamble) ≤ maxItems := by
    unfold rowItemBound v7BatchBounds V7_FIXED_ITEMS at *
    dsimp only
    have hcl1 : max 1 (v7PreambleMaxShardClaims pb.batch.preamble) = 1 := by omega
    rw [hcl1, Nat.mul_one]
    omega
  have hmaxItemsLe : 2 * maxItems * lenKey ≤ V7_ROUND_BUDGET := by
    have h1 : maxItems ≤ V7_ROUND_BUDGET / (2 * lenKey) := Nat.min_le_left _ _
    have h2 := Nat.mul_le_mul_left (2 * lenKey) h1
    have h3 := Nat.mul_div_le V7_ROUND_BUDGET (2 * lenKey)
    have hcomm : 2 * maxItems * lenKey = 2 * lenKey * maxItems := by ring
    rw [hcomm]
    exact h2.trans h3
  exact (Nat.mul_le_mul_right lenKey (Nat.mul_le_mul_left 2 hitemLe)).trans hmaxItemsLe

/-- Exact multi-arity pinned-batch doomed predicate selected by `sys.fri.logBlowup`:
`sdoomedPinnedMultiV7InnerLb3` (`θ = 401/1024, L = 10`) for `lb = 3` and
`sdoomedPinnedMultiV7Lb4` (= `sdoomedPinnedMultiV7Ep1`, `θ = 287/1024, L = 14`) for `lb = 4`. -/
def v7SdoomedForSys {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds) :
    (i : ℕ) →
    Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
      (fun _ => UTensorAns Fp5Model fslots slots width) i → Prop :=
  if sys.fri.logBlowup = 3 then
    sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width) sys V B
  else
    sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width) sys V B

/-- **Unconditional Multi-Arity IOP `RbrSound` (`(3/4)/2^261`) for ANY Key Accepted by
`V7PureVerifier.decodeV7Key` (Key-Only `v7CanonicalBounds`):**
dispatches across all 3 contractive `CDHZ25` branches directly to
`rbrSound_sdoomedPinnedMulti_v7_inner_lb3`, `rbrSound_sdoomedPinnedMulti_v7_inner_lb4`, and
`rbrSound_sdoomedPinnedMulti_v7_ep1_q136`. -/
theorem decodeV7Key_rbrSound_multi {fslots slots width : ℕ}
    {vkBytes : ByteArray} {k : DecodedV7Key}
    (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    (V : Variant Goldilocks GoldilocksExt5 Digest64)
    (hfslots : 32 ≤ fslots) (hslots : k.sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (v7SdoomedForSys (fslots := fslots) (slots := slots) (width := width)
        k.sys V (v7CanonicalBounds k.sys))
      (fun _ => (3 / 4 : ℝ) / 2 ^ 261) := by
  have hg := decodeV7KeyWith_sound_guards hvk
  have hcdhz := meetsCdhz25FloorFri_cases hg.2.1
  have hqrom := decodeV7Key_implies_qrom_bounds hvk
  obtain ⟨hcpow, hqpow, hlfp, hmla, hmlaGt1, hbranch⟩ := hcdhz
  have hcap : 0 < k.sys.fri.maxLogArity := by omega
  have hcommit : k.sys.fri.commitPowBits ≤ width := by omega
  have hquery : k.sys.fri.queryPowBits ≤ width := by omega
  rcases hbranch with ⟨hbl3, hq187⟩ | ⟨hbl4, hq142⟩ | hep1
  · unfold v7SdoomedForSys
    simp only [hbl3, ↓reduceIte]
    have hdeg : k.sys.maxLogDegree ≤ 25 := by rw [hg.2.2.2.1, hbl3]; decide
    exact rbrSound_sdoomedPinnedMulti_v7_inner_lb3 k.sys V (v7CanonicalBounds k.sys)
      hbl3 (by omega) hqpow hdeg hcap hqrom.2.2.2.2.2.1 hqrom.2.2.2.2.2.2.1
      hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.2.2.2 hfslots hslots hcommit hquery hwidth r
  · unfold v7SdoomedForSys
    simp only [show k.sys.fri.logBlowup ≠ 3 by omega, ↓reduceIte]
    have hdeg : k.sys.maxLogDegree ≤ 23 := by rw [hg.2.2.2.1, hbl4]; decide
    exact rbrSound_sdoomedPinnedMulti_v7_inner_lb4 k.sys V (v7CanonicalBounds k.sys)
      hbl4 (by omega) (by omega) hqpow hdeg hcap hqrom.1 hqrom.2.1
      hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1 hfslots hslots hcommit hquery hwidth r
  · unfold v7SdoomedForSys
    simp only [show k.sys.fri.logBlowup ≠ 3 by rw [hep1]; decide, ↓reduceIte]
    have hdeg : k.sys.maxLogDegree ≤ 23 := by rw [hg.2.2.2.1, hep1]; decide
    have hsl137 : 137 ≤ slots := by rw [hep1] at hslots; exact hslots
    exact rbrSound_sdoomedPinnedMulti_v7_ep1_q136 k.sys V (v7CanonicalBounds k.sys)
      hep1 hdeg hqrom.1 hqrom.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1
      hfslots hsl137 hwidth r

/-- **Multi-Arity IOP `RbrSound` (`(3/4)/2^261`) for Per-Batch `v7BatchBounds k.sys pb.batch.preamble`:**
binds the IOP state function directly to the actual verified batch `pb` (covering multi-claim
shards and long claims via `v7BatchPreambleOkWith_within_v7BatchBounds`). -/
theorem v7BatchBounds_rbrSound_multi {P : Type} {policy : V7RomPolicy} {fslots slots width : ℕ}
    {vkBytes : ByteArray} {k : DecodedV7Key}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P}
    (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    (hpre : v7BatchPreambleOkWith policy false 0 0 k.sys pb = true)
    (hRectBudget : 2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) *
      lenBound k.sys (v7BatchBounds k.sys pb.batch.preamble) ≤ V7_ROUND_BUDGET)
    (V : Variant Goldilocks GoldilocksExt5 Digest64)
    (hfslots : 32 ≤ fslots) (hslots : k.sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (v7SdoomedForSys (fslots := fslots) (slots := slots) (width := width)
        k.sys V (v7BatchBounds k.sys pb.batch.preamble))
      (fun _ => (3 / 4 : ℝ) / 2 ^ 261) := by
  have hg := decodeV7KeyWith_sound_guards hvk
  have hcdhz := meetsCdhz25FloorFri_cases hg.2.1
  have hqrom := decodeV7Key_v7BatchBounds_implies_qrom_bounds hvk hpre hRectBudget
  obtain ⟨hcpow, hqpow, hlfp, hmla, hmlaGt1, hbranch⟩ := hcdhz
  have hcap : 0 < k.sys.fri.maxLogArity := by omega
  have hcommit : k.sys.fri.commitPowBits ≤ width := by omega
  have hquery : k.sys.fri.queryPowBits ≤ width := by omega
  rcases hbranch with ⟨hbl3, hq187⟩ | ⟨hbl4, hq142⟩ | hep1
  · unfold v7SdoomedForSys
    simp only [hbl3, ↓reduceIte]
    have hdeg : k.sys.maxLogDegree ≤ 25 := by rw [hg.2.2.2.1, hbl3]; decide
    exact rbrSound_sdoomedPinnedMulti_v7_inner_lb3 k.sys V (v7BatchBounds k.sys pb.batch.preamble)
      hbl3 (by omega) hqpow hdeg hcap hqrom.2.2.2.2.2.1 hqrom.2.2.2.2.2.2.1
      hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.2.2.2 hfslots hslots hcommit hquery hwidth r
  · unfold v7SdoomedForSys
    simp only [show k.sys.fri.logBlowup ≠ 3 by omega, ↓reduceIte]
    have hdeg : k.sys.maxLogDegree ≤ 23 := by rw [hg.2.2.2.1, hbl4]; decide
    exact rbrSound_sdoomedPinnedMulti_v7_inner_lb4 k.sys V (v7BatchBounds k.sys pb.batch.preamble)
      hbl4 (by omega) (by omega) hqpow hdeg hcap hqrom.1 hqrom.2.1
      hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1 hfslots hslots hcommit hquery hwidth r
  · unfold v7SdoomedForSys
    simp only [show k.sys.fri.logBlowup ≠ 3 by rw [hep1]; decide, ↓reduceIte]
    have hdeg : k.sys.maxLogDegree ≤ 23 := by rw [hg.2.2.2.1, hep1]; decide
    have hsl137 : 137 ≤ slots := by rw [hep1] at hslots; exact hslots
    exact rbrSound_sdoomedPinnedMulti_v7_ep1_q136 k.sys V (v7BatchBounds k.sys pb.batch.preamble)
      hep1 hdeg hqrom.1 hqrom.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1
      hfslots hsl137 hwidth r

/-- **Executed Transparent `v7` Multi-Arity 128-Bit PQ QROM-Q1 Composition
(`verifyProtocolV7Bytes_qrom128_multi_conditional`):**
Directly links an accepted `V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true`
verifying key `k` and actual decoded batch `pb` (`decodeV7ProofBytes proofBytes = some pb`) via
per-batch bounds `B := v7BatchBounds k.sys pb.batch.preamble` (certifying both `PreOk k.sys B
pb.batch.preamble` and `RowBudgetOk k.sys B pb.batch.preamble`, including multi-claim shards
`h.claims.size > 1` and long claims `c.size > lenKey`) to the exact multi-arity
(`mla ∈ {3, 4}, lfp = 8`) 128-bit PQ QROM-Q1 theorems in
`CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinnedInnerMulti`:
- `lb = 3, mla ∈ {3, 4}, lfp = 8, q ≥ 187, maxLogDegree = 25` → `qrom_soundness_v7_inner_lb3_multi_128`,
- `lb = 4, mla ∈ {3, 4}, lfp = 8, q ≥ 142, maxLogDegree = 23` → `qrom_soundness_v7_inner_lb4_multi_128`,
- `lb = 4, mla = 3, lfp = 8, q = 136, maxLogDegree = 23` → `qrom_soundness_v7_ep1_q136_128`.

**Honest scope:**
- `hRectBudget` (`2 * rowItemBound B * lenBound k.sys B ≤ V7_ROUND_BUDGET`) is discharged
  automatically for all single-shard batches (`v7BatchBounds_rectBudget_of_single_shard`), all
  uniform-claim-count multi-shard batches (`v7BatchBounds_rectBudget_of_uniform_claims`), and all
  canonical `≤ 1`-claim batches (`v7BatchBounds_rectBudget_of_canonical_claims`); for general
  heterogeneous multi-shard batches, `v7BatchPreambleOkWith` checks `totalClaims` rather than
  `shards * maxShardClaims`, so `hRectBudget` is exposed explicitly rather than assumed away.
- The byte-to-IOP compressed-oracle bridge `(decodeChal, extractChal, hExtract, obs, hObs, hForge)`
  remains an explicit conditional interface connecting the concrete `BLAKE2b-512` byte-level
  verifier event `Forge` to the idealized compressed-oracle flip/collision event on `v7SdoomedForSys`. -/
theorem verifyProtocolV7Bytes_qrom128_multi_conditional
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7Key} (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
      v7InputMmcs.MultiProof v7FriMmcs.MultiProof}
    (hpb : decodeV7ProofBytes proofBytes = some pb)
    (hRectBudget : 2 * rowItemBound (v7BatchBounds k.sys pb.batch.preamble) *
      lenBound k.sys (v7BatchBounds k.sys pb.batch.preamble) ≤ V7_ROUND_BUDGET)
    {fslots slots width : ℕ}
    (V : Variant Goldilocks GoldilocksExt5 Digest64)
    (hfslots : 32 ≤ fslots) (hslots : k.sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (v7SdoomedForSys (fslots := fslots) (slots := slots) (width := width)
        k.sys V (v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    let B := v7BatchBounds k.sys pb.batch.preamble
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    PreOk k.sys B pb.batch.preamble ∧
    RowBudgetOk k.sys B pb.batch.preamble ∧
    ((k.sys.fri.logBlowup = 3 ∧ (k.sys.fri.maxLogArity = 3 ∨ k.sys.fri.maxLogArity = 4) ∧
        k.sys.fri.logFinalPolyLen = 8 ∧ 187 ≤ k.sys.fri.numQueries ∧ k.sys.maxLogDegree = 25) ∨
     (k.sys.fri.logBlowup = 4 ∧ (k.sys.fri.maxLogArity = 3 ∨ k.sys.fri.maxLogArity = 4) ∧
        k.sys.fri.logFinalPolyLen = 8 ∧ 142 ≤ k.sys.fri.numQueries ∧ k.sys.maxLogDegree = 23) ∨
     (k.sys.fri = v7Ep1Q136MultiFriParams ∧ k.sys.maxLogDegree = 23)) ∧
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  have hguards := verifyProtocolV7Bytes_sound_guards hacc
  obtain ⟨hszLe, k', _, pb', hvk', _, hpb', _, _, _, _, _, _, _, _, _, _, _, _, _, hpre', _⟩ := hguards
  rw [hvk] at hvk'
  injection hvk' with hkEq
  subst hkEq
  rw [hpb] at hpb'
  injection hpb' with hpbEq
  subst hpbEq
  have hg := decodeV7KeyWith_sound_guards hvk
  have hwithin := v7BatchPreambleOkWith_within_v7BatchBounds hg.2.2.2.1 hpre'
  have hcdhz := meetsCdhz25FloorFri_cases hg.2.1
  have hqrom := decodeV7Key_v7BatchBounds_implies_qrom_bounds hvk hpre' hRectBudget
  obtain ⟨hcpow, hqpow, hlfp, hmla, hmlaGt1, hbranch⟩ := hcdhz
  have hcap : 0 < k.sys.fri.maxLogArity := by omega
  have hcommit : k.sys.fri.commitPowBits ≤ width := by omega
  have hquery : k.sys.fri.queryPowBits ≤ width := by omega
  rcases hbranch with ⟨hbl3, hq187⟩ | ⟨hbl4, hq142⟩ | hep1
  · have hdegEq : k.sys.maxLogDegree = 25 := by rw [hg.2.2.2.1, hbl3]; rfl
    have hForge' : ∀ s, Forge s →
        DbHasFlip r (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
          k.sys V (v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨
        DbHasCollision obs s.2 := by
      intro s hs
      have hf := hForge s hs
      unfold v7SdoomedForSys at hf
      simpa only [hbl3, ↓reduceIte] using hf
    exact ⟨hszLe, hwithin.1, hwithin.2.1, Or.inl ⟨hbl3, hmla, hlfp, hq187, hdegEq⟩,
      qrom_soundness_v7_inner_lb3_multi_128 k.sys V (v7BatchBounds k.sys pb.batch.preamble)
        hbl3 (by omega) hqpow (by omega) hcap
        hqrom.2.2.2.2.2.1 hqrom.2.2.2.2.2.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.2.2.2
        hfslots hslots hcommit hquery hwidth r
        decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge',
      qrom_soundness_v7_inner_lb3_multi_128_sub_one k.sys V (v7BatchBounds k.sys pb.batch.preamble)
        hbl3 (by omega) hqpow (by omega) hcap
        hqrom.2.2.2.2.2.1 hqrom.2.2.2.2.2.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.2.2.2
        hfslots hslots hcommit hquery hwidth r
        decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge'⟩
  · have hdegEq : k.sys.maxLogDegree = 23 := by rw [hg.2.2.2.1, hbl4]; rfl
    have hForge' : ∀ s, Forge s →
        DbHasFlip r (sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width)
          k.sys V (v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨
        DbHasCollision obs s.2 := by
      intro s hs
      have hf := hForge s hs
      unfold v7SdoomedForSys at hf
      simpa only [show k.sys.fri.logBlowup ≠ 3 by omega, ↓reduceIte] using hf
    exact ⟨hszLe, hwithin.1, hwithin.2.1, Or.inr (Or.inl ⟨hbl4, hmla, hlfp, hq142, hdegEq⟩),
      qrom_soundness_v7_inner_lb4_multi_128 k.sys V (v7BatchBounds k.sys pb.batch.preamble)
        hbl4 (by omega) (by omega) hqpow (by omega) hcap
        hqrom.1 hqrom.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1
        hfslots hslots hcommit hquery hwidth r
        decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge',
      qrom_soundness_v7_inner_lb4_multi_128_sub_one k.sys V (v7BatchBounds k.sys pb.batch.preamble)
        hbl4 (by omega) (by omega) hqpow (by omega) hcap
        hqrom.1 hqrom.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1
        hfslots hslots hcommit hquery hwidth r
        decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge'⟩
  · have hdegEq : k.sys.maxLogDegree = 23 := by rw [hg.2.2.2.1, hep1]; rfl
    have hsl137 : 137 ≤ slots := by rw [hep1] at hslots; exact hslots
    have hForge' : ∀ s, Forge s →
        DbHasFlip r (sdoomedPinnedMultiV7Ep1 (fslots := fslots) (slots := slots) (width := width)
          k.sys V (v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨
        DbHasCollision obs s.2 := by
      intro s hs
      have hf := hForge s hs
      unfold v7SdoomedForSys at hf
      simpa only [show k.sys.fri.logBlowup ≠ 3 by rw [hep1]; decide, ↓reduceIte] using hf
    exact ⟨hszLe, hwithin.1, hwithin.2.1, Or.inr (Or.inr ⟨hep1, hdegEq⟩),
      qrom_soundness_v7_ep1_q136_128 k.sys V (v7BatchBounds k.sys pb.batch.preamble)
        hep1 (by omega)
        hqrom.1 hqrom.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1
        hfslots hsl137 hwidth r
        decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge',
      qrom_soundness_v7_ep1_q136_128_sub_one k.sys V (v7BatchBounds k.sys pb.batch.preamble)
        hep1 (by omega)
        hqrom.1 hqrom.2.1 hqrom.2.2.1 hqrom.2.2.2.1 hqrom.2.2.2.2.1
        hfslots hsl137 hwidth r
        decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge'⟩

/-- **Unconditional Executed Transparent `v7` Multi-Arity 128-Bit PQ QROM-Q1 Composition
(`verifyProtocolV7Bytes_qrom128_multi_conditional_uncond`):**
Identical to `verifyProtocolV7Bytes_qrom128_multi_conditional` WITHOUT the `hRectBudget`
hypothesis — discharged unconditionally for EVERY accepted batch (including arbitrary
heterogeneous multi-shard claim shapes) via `v7BatchPreambleOkWith_rectBudget`! -/
theorem verifyProtocolV7Bytes_qrom128_multi_conditional_uncond
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7Key} (hvk : V7PureVerifier.decodeV7Key vkBytes = some k)
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
      v7InputMmcs.MultiProof v7FriMmcs.MultiProof}
    (hpb : decodeV7ProofBytes proofBytes = some pb)
    {fslots slots width : ℕ}
    (V : Variant Goldilocks GoldilocksExt5 Digest64)
    (hfslots : 32 ≤ fslots) (hslots : k.sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (v7SdoomedForSys (fslots := fslots) (slots := slots) (width := width)
        k.sys V (v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    let B := v7BatchBounds k.sys pb.batch.preamble
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    PreOk k.sys B pb.batch.preamble ∧
    RowBudgetOk k.sys B pb.batch.preamble ∧
    ((k.sys.fri.logBlowup = 3 ∧ (k.sys.fri.maxLogArity = 3 ∨ k.sys.fri.maxLogArity = 4) ∧
        k.sys.fri.logFinalPolyLen = 8 ∧ 187 ≤ k.sys.fri.numQueries ∧ k.sys.maxLogDegree = 25) ∨
     (k.sys.fri.logBlowup = 4 ∧ (k.sys.fri.maxLogArity = 3 ∨ k.sys.fri.maxLogArity = 4) ∧
        k.sys.fri.logFinalPolyLen = 8 ∧ 142 ≤ k.sys.fri.numQueries ∧ k.sys.maxLogDegree = 23) ∨
     (k.sys.fri = v7Ep1Q136MultiFriParams ∧ k.sys.maxLogDegree = 23)) ∧
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  have hguards := verifyProtocolV7Bytes_sound_guards hacc
  obtain ⟨_, k', _, pb', hvk', _, hpb', _, _, _, _, _, _, _, _, _, _, _, _, _, hpre', _⟩ := hguards
  rw [hvk] at hvk'
  injection hvk' with hkEq
  subst hkEq
  rw [hpb] at hpb'
  injection hpb' with hpbEq
  subst hpbEq
  exact verifyProtocolV7Bytes_qrom128_multi_conditional hacc hvk hpb
    (v7BatchPreambleOkWith_rectBudget hpre') V hfslots hslots hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-! ## 6. Protocol `v7-zk` ROM HVZK Composition (`V7ZkFp5Hvzk`) -/

/-- **Executed Hiding `v7-zk` ROM HVZK Theorem (`verifyProtocolV7ZkBytes_hvzk_salt64`):**
Composes an accepted `V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true`
(layout `9`, `8 ≤ randomizerWidth`, `minLogDegree ≤ v7MaxLogDegree`, `meetsCdhz25FloorFri`)
directly with `Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_hvzk_salt64` over `Fp5Model`,
64-byte leaf salts `Salt64` (`|Salt64| = 2^512`), and `Digest64`:
exact perfect algebraic HVZK (`tvDist = 0`), full ROM bound `≤ N_RO * L_unopened / 2^512`, and
concrete `≤ 1 / 2^355` distinguishing advantage for `N_RO ≤ 2^128` and `L_unopened ≤ 2^29`! -/
theorem verifyProtocolV7ZkBytes_hvzk_salt64
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7ZkKey} (hvk : V7PureVerifier.decodeV7ZkKey vkBytes = some k)
    {P : V6ZkParams} {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model P) (ch : V6ZkChallenges Fp5Model P)
    (hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card) (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model P pub ch) (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model P → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model P ch → {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model P) (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model P ch L_total Row Salt64 Digest64 opened →
      OracleComp (SaltedMerkleAns L_total Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    8 ≤ k.hidingParams.randomizerWidth ∧
    k.hidingParams.minLogDegree ≤ v7MaxLogDegree k.sys.fri.logBlowup true ∧
    meetsCdhz25FloorFri 0 k.sys.fri = true ∧
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hB.1) = 0 ∧
    |v6ZkRealGame pub ch w depth opened leafRows D -
      v6ZkSimulator pub ch hB.1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → (Finset.univ \ opened).card ≤ 2 ^ 29 →
      |v6ZkRealGame pub ch w depth opened leafRows D -
        v6ZkSimulator pub ch hB.1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 355) := by
  have hg := verifyProtocolV7ZkBytes_sound_guards hacc
  have hk := decodeV7ZkKeyWith_sound_guards hvk
  have ⟨htv, hrom⟩ :=
    goldilocksExt5_v7Zk_hvzk_salt64 pub ch hB hch w depth opened leafRows openedRowsOf
      hOpenedMatch D hD
  exact ⟨hg.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.1, htv, hrom,
    fun hN hUn => hrom.trans (v7Zk_salt64_advantage_le_two_neg_355 hN hUn)⟩

/-- Concrete `v7-zk` `lb = 3` (`mla = 4, lfp = 8, q = 187`, `logTraceHeight ≥ 13`) HVZK corollary
delegating directly to `Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_lb3_hvzk_salt64`. -/
theorem verifyProtocolV7ZkBytes_lb3_hvzk_salt64
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7ZkKey} (hvk : V7PureVerifier.decodeV7ZkKey vkBytes = some k)
    (hfri : k.sys.fri = v7ZkLb3FriParams)
    (logTraceHeight : ℕ) (hlogN : 13 ≤ logTraceHeight) (arities : List ℕ)
    (numMainCols numLogupCols numCircuits halfQuotientSlices : ℕ)
    (hq1 : 1 ≤ halfQuotientSlices)
    {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (ch : V6ZkChallenges Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (hopen : ch.numOpenings ≤ (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).numQueries *
      (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).maxArity)
    (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) pub ch)
    (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch →
      {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
      (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch
      L_total Row Salt64 Digest64 opened →
      OracleComp (SaltedMerkleAns L_total Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    k.sys.fri = v7ZkLb3FriParams ∧
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hq1) = 0 ∧
    |v6ZkRealGame pub ch w depth opened leafRows D -
      v6ZkSimulator pub ch hq1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → (Finset.univ \ opened).card ≤ 2 ^ 29 →
      |v6ZkRealGame pub ch w depth opened leafRows D -
        v6ZkSimulator pub ch hq1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 355) := by
  have hg := verifyProtocolV7ZkBytes_sound_guards hacc
  have _ := decodeV7ZkKeyWith_sound_guards hvk
  have ⟨htv, hrom, h355⟩ := goldilocksExt5_v7Zk_lb3_hvzk_salt64 logTraceHeight hlogN arities
    numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth
    hq1 pub ch hopen hch w depth opened leafRows openedRowsOf hOpenedMatch D hD
  exact ⟨hg.1, hfri, htv, hrom, h355⟩

/-- Concrete `v7-zk` Endpoint-1 `lb = 4` (`mla = 3, lfp = 8, q = 136`, `logTraceHeight ≥ 12`) HVZK
corollary delegating directly to `Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_lb4_ep1_hvzk_salt64`. -/
theorem verifyProtocolV7ZkBytes_lb4_ep1_hvzk_salt64
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7ZkKey} (hvk : V7PureVerifier.decodeV7ZkKey vkBytes = some k)
    (hfri : k.sys.fri = v7ZkLb4Ep1FriParams)
    (logTraceHeight : ℕ) (hlogN : 12 ≤ logTraceHeight) (arities : List ℕ)
    (numMainCols numLogupCols numCircuits halfQuotientSlices : ℕ)
    (hq1 : 1 ≤ halfQuotientSlices)
    {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (ch : V6ZkChallenges Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (hopen : ch.numOpenings ≤ (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).numQueries *
      (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).maxArity)
    (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) pub ch)
    (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch →
      {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
      (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch
      L_total Row Salt64 Digest64 opened →
      OracleComp (SaltedMerkleAns L_total Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    k.sys.fri = v7ZkLb4Ep1FriParams ∧
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hq1) = 0 ∧
    |v6ZkRealGame pub ch w depth opened leafRows D -
      v6ZkSimulator pub ch hq1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → (Finset.univ \ opened).card ≤ 2 ^ 29 →
      |v6ZkRealGame pub ch w depth opened leafRows D -
        v6ZkSimulator pub ch hq1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 355) := by
  have hg := verifyProtocolV7ZkBytes_sound_guards hacc
  have _ := decodeV7ZkKeyWith_sound_guards hvk
  have ⟨htv, hrom, h355⟩ := goldilocksExt5_v7Zk_lb4_ep1_hvzk_salt64 logTraceHeight hlogN arities
    numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth
    hq1 pub ch hopen hch w depth opened leafRows openedRowsOf hOpenedMatch D hD
  exact ⟨hg.1, hfri, htv, hrom, h355⟩

/-- **Executed Hiding `v7-zk` Shipped Unindexed-Leaf (`UnindexedSaltedAns`, `RO(payload || salt_64B)`)
ROM HVZK Theorem (`verifyProtocolV7ZkBytes_unindexed_hvzk_salt64`):**
Composes an accepted `V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true`
(layout `9`, `8 ≤ randomizerWidth`, `minZkLogDegree ≤ minLogDegree ≤ v7MaxLogDegree`,
`meetsCdhz25FloorFri`) directly with `Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_unindexed_hvzk_salt64`
matching `Blake2b8Way.v7ZkInputMmcs` (`v7ZkBaseHasher` / `v7ZkExt5Hasher` hash Merkle leaves
without a leaf index): exact algebraic `tvDist = 0`, explicit two-term ROM advantage
`N_RO * L_unopened / 2^512 + L_unopened * (L_total - 1) / 2^512`, and concrete `≤ 1 / 2^354`
distinguishing advantage for `N_RO ≤ 2^128` and `L_total ≤ 2^29`! -/
theorem verifyProtocolV7ZkBytes_unindexed_hvzk_salt64
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7ZkKey} (hvk : V7PureVerifier.decodeV7ZkKey vkBytes = some k)
    {P : V6ZkParams} {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model P) (ch : V6ZkChallenges Fp5Model P)
    (hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card) (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model P pub ch) (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model P → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model P ch → {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model P) (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model P ch L_total Row Salt64 Digest64 opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    8 ≤ k.hidingParams.randomizerWidth ∧
    Stark.minZkLogDegree k.sys.fri.numQueries 5 k.sys.fri.maxLogArity ≤ k.hidingParams.minLogDegree ∧
    k.hidingParams.minLogDegree ≤ v7MaxLogDegree k.sys.fri.logBlowup true ∧
    meetsCdhz25FloorFri 0 k.sys.fri = true ∧
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hB.1) = 0 ∧
    |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
      v6ZkSimulatorUnindexed pub ch hB.1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → L_total ≤ 2 ^ 29 →
      |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
        v6ZkSimulatorUnindexed pub ch hB.1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 354) := by
  have hg := verifyProtocolV7ZkBytes_sound_guards hacc
  have hk := decodeV7ZkKeyWith_sound_guards hvk
  have ⟨htv, hrom⟩ :=
    goldilocksExt5_v7Zk_unindexed_hvzk_salt64 pub ch hB hch w depth opened leafRows openedRowsOf
      hOpenedMatch D hD
  exact ⟨hg.1, hk.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hk.2.2.2.2.1, hk.2.1, htv, hrom,
    fun hN hL => hrom.trans (v7Zk_salt64_unindexed_advantage_le_two_neg_354 hN hL)⟩

/-- Concrete `v7-zk` `lb = 3` (`mla = 4, lfp = 8, q = 187`, `logTraceHeight ≥ 13`) shipped
unindexed-leaf (`UnindexedSaltedAns`) HVZK corollary delegating directly to
`Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_lb3_unindexed_hvzk_salt64`. -/
theorem verifyProtocolV7ZkBytes_lb3_unindexed_hvzk_salt64
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7ZkKey} (hvk : V7PureVerifier.decodeV7ZkKey vkBytes = some k)
    (hfri : k.sys.fri = v7ZkLb3FriParams)
    (logTraceHeight : ℕ) (hlogN : 13 ≤ logTraceHeight) (arities : List ℕ)
    (numMainCols numLogupCols numCircuits halfQuotientSlices : ℕ)
    (hq1 : 1 ≤ halfQuotientSlices)
    {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (ch : V6ZkChallenges Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (hopen : ch.numOpenings ≤ (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).numQueries *
      (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).maxArity)
    (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) pub ch)
    (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch →
      {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
      (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch
      L_total Row Salt64 Digest64 opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    k.sys.fri = v7ZkLb3FriParams ∧
    12 ≤ k.hidingParams.minLogDegree ∧
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hq1) = 0 ∧
    |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
      v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → L_total ≤ 2 ^ 29 →
      |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
        v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 354) := by
  have hg := verifyProtocolV7ZkBytes_sound_guards hacc
  have hk := decodeV7ZkKeyWith_sound_guards hvk
  have hmin12 : 12 ≤ k.hidingParams.minLogDegree := by
    have hok := hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hfri] at hok
    unfold v7ZkMinLogDegreeOk v7ZkLb3FriParams at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
    have h16 : 2 ^ max 4 1 = 16 := by decide
    rw [h16] at hok
    by_contra hlt
    have h11 : k.hidingParams.minLogDegree ≤ 11 := by omega
    have hpow : 2 ^ k.hidingParams.minLogDegree ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) h11
    omega
  have ⟨htv, hrom, h354⟩ := goldilocksExt5_v7Zk_lb3_unindexed_hvzk_salt64 logTraceHeight hlogN arities
    numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth
    hq1 pub ch hopen hch w depth opened leafRows openedRowsOf hOpenedMatch D hD
  exact ⟨hg.1, hfri, hmin12, htv, hrom, h354⟩

/-- Concrete `v7-zk` Endpoint-1 `lb = 4` (`mla = 3, lfp = 8, q = 136`, `logTraceHeight ≥ 12`)
shipped unindexed-leaf (`UnindexedSaltedAns`) HVZK corollary delegating directly to
`Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_lb4_ep1_unindexed_hvzk_salt64`. -/
theorem verifyProtocolV7ZkBytes_lb4_ep1_unindexed_hvzk_salt64
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7ZkKey} (hvk : V7PureVerifier.decodeV7ZkKey vkBytes = some k)
    (hfri : k.sys.fri = v7ZkLb4Ep1FriParams)
    (logTraceHeight : ℕ) (hlogN : 12 ≤ logTraceHeight) (arities : List ℕ)
    (numMainCols numLogupCols numCircuits halfQuotientSlices : ℕ)
    (hq1 : 1 ≤ halfQuotientSlices)
    {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (ch : V6ZkChallenges Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (hopen : ch.numOpenings ≤ (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).numQueries *
      (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).maxArity)
    (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) pub ch)
    (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch →
      {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
      (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch
      L_total Row Salt64 Digest64 opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    k.sys.fri = v7ZkLb4Ep1FriParams ∧
    11 ≤ k.hidingParams.minLogDegree ∧
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hq1) = 0 ∧
    |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
      v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → L_total ≤ 2 ^ 29 →
      |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
        v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 354) := by
  have hg := verifyProtocolV7ZkBytes_sound_guards hacc
  have hk := decodeV7ZkKeyWith_sound_guards hvk
  have hmin11 : 11 ≤ k.hidingParams.minLogDegree := by
    have hok := hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hfri] at hok
    unfold v7ZkMinLogDegreeOk v7ZkLb4Ep1FriParams at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
    have h8 : 2 ^ max 3 1 = 8 := by decide
    rw [h8] at hok
    by_contra hlt
    have h10 : k.hidingParams.minLogDegree ≤ 10 := by omega
    have hpow : 2 ^ k.hidingParams.minLogDegree ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h10
    omega
  have ⟨htv, hrom, h354⟩ := goldilocksExt5_v7Zk_lb4_ep1_unindexed_hvzk_salt64 logTraceHeight hlogN arities
    numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth
    hq1 pub ch hopen hch w depth opened leafRows openedRowsOf hOpenedMatch D hD
  exact ⟨hg.1, hfri, hmin11, htv, hrom, h354⟩

/-! ## 7. Strict Axiom Audit Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7KeyWith_sound_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7KeyWith_sound_guards

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7ZkKeyWith_sound_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7ZkKeyWith_sound_guards

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_sound

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_sound_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_sound_guards

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_sound_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_sound_guards

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7EnvelopeBytes_sound_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7EnvelopeBytes_sound_guards

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7ZkEnvelopeBytes_sound_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7ZkEnvelopeBytes_sound_guards

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7Key_implies_qrom_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7Key_implies_qrom_bounds

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.checkClosurePairsV7_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.checkClosurePairsV7_sound

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_within_v7BatchBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_within_v7BatchBounds

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7Key_v7BatchBounds_implies_qrom_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7Key_v7BatchBounds_implies_qrom_bounds

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rectBudget_of_uniform_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rectBudget_of_uniform_claims

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rectBudget_of_single_shard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rectBudget_of_single_shard

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rectBudget_of_canonical_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rectBudget_of_canonical_claims

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7Key_rbrSound_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7Key_rbrSound_multi

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rbrSound_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds_rbrSound_multi

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_hvzk_salt64

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb3_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb3_hvzk_salt64

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb4_ep1_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb4_ep1_hvzk_salt64

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7ZkMinLogDegreeOk_iff_minZkLogDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7ZkMinLogDegreeOk_iff_minZkLogDegree

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_rectBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_rectBudget

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional_uncond

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_unindexed_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_unindexed_hvzk_salt64

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb3_unindexed_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb3_unindexed_hvzk_salt64

/-- info: 'Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb4_ep1_unindexed_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb4_ep1_unindexed_hvzk_salt64

end Ix.Cert.MultiStark.V7PureVerifierSound
