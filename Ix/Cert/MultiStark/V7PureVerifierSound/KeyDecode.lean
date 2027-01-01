import Ix.Cert.MultiStark.V7PureVerifier
import Ix.Cert.V7.Params

/-! # Protocol `v7` & `v7-zk` Key-Decoding Guard Theorems (`Ix.Cert.MultiStark.V7PureVerifierSound.KeyDecode`)

Decoder combinator extraction helpers and executed key-decoding soundness theorems
(`decodeV7KeyWith_sound_guards`, `v7ZkMinLogDegreeOk_iff_minZkLogDegree`,
`decodeV7ZkKeyWith_sound_guards`) for the zero-FFI pure-Lean Protocol `v7` (`F9 00`) and
`v7-zk` (`F9 02`) verifiers.
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.V7PureVerifierSound

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.Wire.Decoder
open Cryptix.CertiFRI.P3.GoldilocksExt5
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
  have hlkCap : c.graph.lookups.size < MAX_CIRCUIT_LOOKUPS :=
    Decidable.byContradiction fun hge => by
      have hT : (!(decide (c.graph.lookups.size < MAX_CIRCUIT_LOOKUPS))) = true := by simp [hge]
      simp [hT] at hv
  have hlkF : (!(decide (c.graph.lookups.size < MAX_CIRCUIT_LOOKUPS))) = false := by simp [hlkCap]
  simp only [hlkF, Bool.false_eq_true, ↓reduceIte] at hv
  have hlg : 1 ≤ c.lookupGroupSize ∧ c.lookupGroupSize ≤ maxLookupGroup := by
    constructor
    · exact Decidable.byContradiction fun hbad => by
        have hT : (!(decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup))) = true := by
          simp [hbad]
        simp [hT] at hv
    · exact Decidable.byContradiction fun hbad => by
        have hT : (!(decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup))) = true := by
          simp [hbad]
        simp [hT] at hv
  have hlgF : (!(decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup))) = false := by
    simp [hlg.1, hlg.2]
  simp only [hlgF, Bool.false_eq_true, ↓reduceIte] at hv
  have hlpre : c.lookupPrefixLen ≤ c.graph.nodes.size :=
    Decidable.byContradiction fun hbad => by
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
        2 ^ logBlowup :=
      Decidable.byContradiction fun hbad => by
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
  generalize (numQueries * 2 ^ max maxLogArity 1 + 2 * 5) = r
  obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo r
  have hlog : Nat.log2 r.nextPowerOfTwo = k := by
    rw [hk, Nat.log2_two_pow]
  rw [hlog]
  constructor
  · intro ⟨hle31, hreq⟩
    refine ⟨hle31, ?_⟩
    have hle : r.nextPowerOfTwo ≤ 2 ^ minLogDegree :=
      Nat.nextPowerOfTwo_le hreq ⟨minLogDegree, rfl⟩
    rw [hk] at hle
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  · intro ⟨hle31, hkLe⟩
    have hle : r ≤ 2 ^ k := hk ▸ Nat.le_nextPowerOfTwo r
    exact ⟨hle31, Nat.le_trans hle (Nat.pow_le_pow_right (by decide) hkLe)⟩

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

end Ix.Cert.MultiStark.V7PureVerifierSound
