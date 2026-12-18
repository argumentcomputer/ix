import IxCCAiur.Compression.WireBridge.BatchRows
import Ix.Cert.Aggr.FixedIxvmKey

/-! # Native ⇒ In-Circuit Unsegmented-ROM Differential Gate (`WireBridge.UnsegRomMirror`)

Closes D3 §2 item 2b / L14: relates the native `AdmissionSpec` unsegmented-ROM detector
(`Pinned.keyCircuitHasUnsegmentedRomPull` / `Pinned.keyHasUnsegmentedRom`) to the in-circuit
generic detector mirror (`CompressWrapPure.circuitHasUnsegmentedRom` /
`CompressWrapPure.sysHasUnsegmentedRom`, refined by
`Refine.StarkVerifier.assert_unsegmented_rom_shards_ok_refines`).

1. **Computable differential checks (`keyCircuitUnsegRomMirrorOk`, `keyUnsegRomMirrorOk`):**
   - `mirrorKeyCircuitHasUnsegmentedRom kc`: evaluates `CompressWrapPure.circuitHasUnsegmentedRom`
     directly on `keyCircuitToSysCircuit kc`.
   - `keyCircuitUnsegRomMirrorOk k`: per-circuit domination
     `∀ kc ∈ k.circuits, Pinned.keyCircuitHasUnsegmentedRomPull kc → mirrorKeyCircuitHasUnsegmentedRom kc`.
   - `keyUnsegRomMirrorOk k`: key-level domination
     `Pinned.keyHasUnsegmentedRom k → mirrorKeyHasUnsegmentedRom k`.
2. **Mirror & single-shard enforcement bridges:**
   - `sysHasUnsegmentedRom_eq_mirror`: under `LRel CircuitRel (sysCircuitListToList cs) k.circuits.toList`,
     `CompressWrapPure.sysHasUnsegmentedRom cs = mirrorKeyHasUnsegmentedRom k`.
   - `single_shard_of_keyUnsegRomMirrorOk`: if `keyUnsegRomMirrorOk k = true` and native
     `Pinned.keyHasUnsegmentedRom k = true`, then `assertUnsegmentedRomShardsOk cs headers = 1`
     forces `shardHeaderListLen headers = 1`.
3. **Adversarial native-true fixture suite (`D3` §6 item 2a/2b):**
   Covers all six native `AdmissionSpec` triggers (`prepMainArg`, `forbiddenMemseg`, `emptyArgs`,
   `nonBoolChannel`, `unboundedMult`, `romRowSendSumOverflow`) plus a clean control key, verifying
   both native ⇒ generic agreement and `Ix.Cert.Aggr.fixedIxvmKeyAdmissible` keygen refusal.

Zero `sorry`, zero `native_decide`, standard axioms only. -/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open CertiFri CertiFri.P3 CertiFri.P3.Wire

/-- Generic in-circuit unsegmented-ROM detector (`CompressWrapPure.circuitHasUnsegmentedRom`,
refined by `Refine.StarkVerifier.circuit_has_unsegmented_rom_refines`) evaluated directly on a
CertiFRI `KeyCircuit`. -/
def mirrorKeyCircuitHasUnsegmentedRom (kc : KeyCircuit) : Bool :=
  CompressWrapPure.circuitHasUnsegmentedRom (keyCircuitToSysCircuit kc)

/-- Generic in-circuit unsegmented-ROM detector (`CompressWrapPure.sysHasUnsegmentedRom`)
evaluated on a CertiFRI `Key`. -/
def mirrorKeyHasUnsegmentedRom (k : Key) : Bool :=
  k.circuits.any mirrorKeyCircuitHasUnsegmentedRom

/-- Per-circuit native ⇒ generic unsegmented-ROM differential check (`D3` §2 item 2b / L14):
every circuit flagged by native `Pinned.keyCircuitHasUnsegmentedRomPull` is also flagged by
`CompressWrapPure.circuitHasUnsegmentedRom`. -/
def keyCircuitUnsegRomMirrorOk (k : Key) : Bool :=
  k.circuits.all fun kc =>
    !Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull kc ||
      mirrorKeyCircuitHasUnsegmentedRom kc

/-- Key-level native ⇒ generic unsegmented-ROM differential check (`D3` §2 item 2b / L14):
whenever native `Pinned.keyHasUnsegmentedRom k` is true, the in-circuit mirror
`mirrorKeyHasUnsegmentedRom k` is also true. -/
def keyUnsegRomMirrorOk (k : Key) : Bool :=
  !Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k || mirrorKeyHasUnsegmentedRom k

/-- `keyCircuitUnsegRomMirrorOk` does not read `preprocessedCommit` (in particular, `keyWith k d`). -/
theorem keyCircuitUnsegRomMirrorOk_with_commit (k : Key) (pc : Option (Array Digest)) :
    keyCircuitUnsegRomMirrorOk { k with preprocessedCommit := pc } =
      keyCircuitUnsegRomMirrorOk k := rfl

/-- `keyUnsegRomMirrorOk` does not read `preprocessedCommit` (in particular, `keyWith k d`). -/
theorem keyUnsegRomMirrorOk_with_commit (k : Key) (pc : Option (Array Digest)) :
    keyUnsegRomMirrorOk { k with preprocessedCommit := pc } = keyUnsegRomMirrorOk k := rfl

/-- Per-circuit domination implies key-level domination. -/
theorem keyUnsegRomMirrorOk_of_circuitOk {k : Key}
    (h : keyCircuitUnsegRomMirrorOk k = true) :
    keyUnsegRomMirrorOk k = true := by
  unfold keyUnsegRomMirrorOk Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom mirrorKeyHasUnsegmentedRom
  by_cases hnat : k.circuits.any Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull = true
  · simp only [hnat, Bool.not_true, Bool.false_or]
    rw [Array.any_eq_true'] at hnat ⊢
    obtain ⟨kc, hmem, hkc⟩ := hnat
    unfold keyCircuitUnsegRomMirrorOk at h
    rw [Array.all_eq_true'] at h
    have himp := h kc hmem
    simp only [hkc, Bool.not_true, Bool.false_or] at himp
    exact ⟨kc, hmem, himp⟩
  · simp [hnat]

/-- List-level parity between `CompressWrapPure.sysHasUnsegmentedRom` and
`mirrorKeyCircuitHasUnsegmentedRom` under `LRel CircuitRel`. -/
theorem sysHasUnsegmentedRom_eq_any :
    ∀ (cs : SysCircuitList) (kcs : List KeyCircuit),
      LRel CircuitRel (sysCircuitListToList cs) kcs →
      CompressWrapPure.sysHasUnsegmentedRom cs = kcs.any mirrorKeyCircuitHasUnsegmentedRom
  | .nil, [], _ => rfl
  | .nil, _ :: _, hr => absurd hr id
  | .cons _ _, [], hr => absurd hr id
  | .cons c rest, kc :: krest, ⟨hc, hr⟩ => by
    simp only [CompressWrapPure.sysHasUnsegmentedRom, List.any_cons,
      mirrorKeyCircuitHasUnsegmentedRom]
    rw [sysCircuit_eq_of_circuitRel hc, sysHasUnsegmentedRom_eq_any rest krest hr]

/-- Under `LRel CircuitRel`, `CompressWrapPure.sysHasUnsegmentedRom cs` agrees identically with
`mirrorKeyHasUnsegmentedRom k`. -/
theorem sysHasUnsegmentedRom_eq_mirror {cs : SysCircuitList} {k : Key}
    (hrel : LRel CircuitRel (sysCircuitListToList cs) k.circuits.toList) :
    CompressWrapPure.sysHasUnsegmentedRom cs = mirrorKeyHasUnsegmentedRom k := by
  rw [sysHasUnsegmentedRom_eq_any cs k.circuits.toList hrel]
  unfold mirrorKeyHasUnsegmentedRom
  exact Array.any_toList

/-- **Single-shard enforcement bridge**: whenever `keyUnsegRomMirrorOk k = true` and native
`Pinned.keyHasUnsegmentedRom k = true`, an accepting mirror unsegmented-ROM gate
(`assertUnsegmentedRomShardsOk cs headers = 1`) forces a single shard
(`shardHeaderListLen headers = 1`). -/
theorem single_shard_of_keyUnsegRomMirrorOk {cs : SysCircuitList} {k : Key}
    {headers : ShardHeaderList}
    (hrel : LRel CircuitRel (sysCircuitListToList cs) k.circuits.toList)
    (hmir : keyUnsegRomMirrorOk k = true)
    (hnat : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = true)
    (hok : CompressWrapPure.assertUnsegmentedRomShardsOk cs headers = 1) :
    shardHeaderListLen headers = 1 := by
  unfold keyUnsegRomMirrorOk at hmir
  simp only [hnat, Bool.not_true, Bool.false_or] at hmir
  have hsys : CompressWrapPure.sysHasUnsegmentedRom cs = true := by
    rw [sysHasUnsegmentedRom_eq_mirror hrel]
    exact hmir
  unfold CompressWrapPure.assertUnsegmentedRomShardsOk at hok
  by_cases hlen : shardHeaderListLen headers = 1
  · exact hlen
  · simp [hlen, hsys] at hok

/-! ## Adversarial Native-True Fixtures & Keygen-Refusal Controls (`D3` §6 items 2a & 2b)

Each fixture builds a valid v6 `Key` whose circuits trigger one of the six `AdmissionSpec`
unsegmented-ROM cases, plus a clean key negative control. -/

private def mkFixtureKey (kc : KeyCircuit) (hasPrep : Bool := false) : Key :=
  let prepCommit : Option (Array Digest) :=
    if hasPrep then some #[default] else none
  let prepIdx : Option Nat := if hasPrep then some 0 else none
  { params :=
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
        numQueries := 128, commitPowBits := 0, queryPowBits := 20, stage1Pinning := true }
    circuits := #[kc]
    preprocessedCommit := prepCommit
    preprocessedIndices := #[prepIdx]
    vkDigest := vkDigestOf #[kc] #[0] }

/-- Fixture 1 (`prepMainArg`): preprocessed circuit (`preprocessedHeight = 4`) with a lookup
whose argument references a `Main` column. -/
def unsegRomFixturePrepMainArg : Key :=
  mkFixtureKey
    { graph :=
        { nodes := #[.const ⟨1, by decide⟩,
                     .var { source := .main, next := false, index := 0 }]
          zeros := #[]
          lookups := #[{ multiplicity := 0, args := #[0, 1] }] }
      lookupPrefixLen := 2, maxConstraintDegree := 2, lookupGroupSize := 1,
      mainWidth := 1, preprocessedWidth := 1, preprocessedHeight := 4 }
    (hasPrep := true)

/-- Fixture 2 (`forbiddenMemseg`): non-canonical `MEMSEG = 16` lookup (wrong arity 2). -/
def unsegRomFixtureForbiddenMemseg : Key :=
  mkFixtureKey
    { graph :=
        { nodes := #[.const ⟨1, by decide⟩, .const ⟨16, by decide⟩, .const ⟨0, by decide⟩]
          zeros := #[]
          lookups := #[{ multiplicity := 0, args := #[1, 2] }] }
      lookupPrefixLen := 3, maxConstraintDegree := 1, lookupGroupSize := 1,
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0 }

/-- Fixture 3 (`emptyArgs`): lookup with empty `args = #[]` and nonzero constant multiplicity. -/
def unsegRomFixtureEmptyArgs : Key :=
  mkFixtureKey
    { graph :=
        { nodes := #[.const ⟨1, by decide⟩]
          zeros := #[]
          lookups := #[{ multiplicity := 0, args := #[] }] }
      lookupPrefixLen := 1, maxConstraintDegree := 1, lookupGroupSize := 1,
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0 }

/-- Fixture 4 (`nonBoolChannel`): lookup whose channel `args[0]` is an unconstrained `Main`
variable (not statically proven boolean `∈ {0, 1}`). -/
def unsegRomFixtureNonBoolChannel : Key :=
  mkFixtureKey
    { graph :=
        { nodes := #[.var { source := .main, next := false, index := 0 },
                     .var { source := .main, next := false, index := 1 }]
          zeros := #[]
          lookups := #[{ multiplicity := 1, args := #[0, 1] }] }
      lookupPrefixLen := 2, maxConstraintDegree := 2, lookupGroupSize := 1,
      mainWidth := 2, preprocessedWidth := 0, preprocessedHeight := 0 }

/-- Fixture 5 (`unboundedMult`): lookup on `ROM = 2` whose multiplicity is an unconstrained
`Main` variable (not proven non-negative bounded). -/
def unsegRomFixtureUnboundedMult : Key :=
  mkFixtureKey
    { graph :=
        { nodes := #[.const ⟨2, by decide⟩,
                     .var { source := .main, next := false, index := 0 }]
          zeros := #[]
          lookups := #[{ multiplicity := 1, args := #[0, 1] }] }
      lookupPrefixLen := 2, maxConstraintDegree := 2, lookupGroupSize := 1,
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0 }

/-- Fixture 6 (`romRowSendSumOverflow`): lookup on `ROM = 2` with constant multiplicity
`2^24 + 1` exceeding `MAX_ROW_SEND_SUM = 2^24`. -/
def unsegRomFixtureRomSendSumOverflow : Key :=
  mkFixtureKey
    { graph :=
        { nodes := #[.const ⟨2, by decide⟩,
                     .const ⟨16777217, by decide⟩,
                     .const ⟨0, by decide⟩]
          zeros := #[]
          lookups := #[{ multiplicity := 1, args := #[0, 2] }] }
      lookupPrefixLen := 3, maxConstraintDegree := 1, lookupGroupSize := 1,
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0 }

/-- Negative control (clean key): single `CALL = 1` constant-1 send with no ROM/MEMSEG. -/
def unsegRomFixtureClean : Key :=
  mkFixtureKey
    { graph :=
        { nodes := #[.const ⟨1, by decide⟩, .const ⟨0, by decide⟩]
          zeros := #[]
          lookups := #[{ multiplicity := 0, args := #[0, 1] }] }
      lookupPrefixLen := 2, maxConstraintDegree := 1, lookupGroupSize := 1,
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0 }

/-- All six adversarial native-true unsegmented-ROM fixtures (`D3` §6 item 2b). -/
def unsegRomAdversarialFixtures : List (String × Key) :=
  [("prepMainArg", unsegRomFixturePrepMainArg),
   ("forbiddenMemseg", unsegRomFixtureForbiddenMemseg),
   ("emptyArgs", unsegRomFixtureEmptyArgs),
   ("nonBoolChannel", unsegRomFixtureNonBoolChannel),
   ("unboundedMult", unsegRomFixtureUnboundedMult),
   ("romRowSendSumOverflow", unsegRomFixtureRomSendSumOverflow)]

#guard unsegRomAdversarialFixtures.all fun (_, k) =>
  Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k &&
    mirrorKeyHasUnsegmentedRom k &&
    keyCircuitUnsegRomMirrorOk k &&
    keyUnsegRomMirrorOk k

#guard !Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom unsegRomFixtureClean &&
  !mirrorKeyHasUnsegmentedRom unsegRomFixtureClean &&
  keyCircuitUnsegRomMirrorOk unsegRomFixtureClean &&
  keyUnsegRomMirrorOk unsegRomFixtureClean

#guard unsegRomAdversarialFixtures.all fun (_, k) =>
  (decodeKey (encodeKey k)).isSome &&
    !Ix.Cert.Aggr.fixedIxvmKeyAdmissible (encodeKey k) &&
    !(Ix.Cert.Aggr.checkFixedIxvmKeyAdmissible (encodeKey k)).isOk

#guard (decodeKey (encodeKey unsegRomFixtureClean)).isSome &&
  Ix.Cert.Aggr.fixedIxvmKeyAdmissible (encodeKey unsegRomFixtureClean) &&
  (Ix.Cert.Aggr.checkFixedIxvmKeyAdmissible (encodeKey unsegRomFixtureClean)).isOk

/-! ## Axiom Audit Fences -/

/-- info: 'WireBridge.keyUnsegRomMirrorOk_of_circuitOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyUnsegRomMirrorOk_of_circuitOk

/-- info: 'WireBridge.sysHasUnsegmentedRom_eq_mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sysHasUnsegmentedRom_eq_mirror

/-- info: 'WireBridge.single_shard_of_keyUnsegRomMirrorOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_shard_of_keyUnsegRomMirrorOk

end WireBridge
