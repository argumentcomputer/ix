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
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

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

/-- info: 'WireBridge.keyUnsegRomMirrorOk_of_circuitOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyUnsegRomMirrorOk_of_circuitOk

/-- info: 'WireBridge.sysHasUnsegmentedRom_eq_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sysHasUnsegmentedRom_eq_mirror

/-- info: 'WireBridge.single_shard_of_keyUnsegRomMirrorOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_shard_of_keyUnsegRomMirrorOk

/-! ## Richer `SysKeyRel`, `AdmissionSpec`, and Raw-Byte Differential Proofs -/

/-- Convert a `List StarkWire.SysCircuit` to `SysCircuitList`. -/
def listToSysCircuitList : List StarkWire.SysCircuit → SysCircuitList
  | [] => .nil
  | c :: cs => .cons c (listToSysCircuitList cs)

/-- Convert the circuits of a CertiFRI `Key` to the unique `SysCircuitList` related by
`LRel CircuitRel`. -/
def keyToSysCircuits (k : Key) : SysCircuitList :=
  listToSysCircuitList (k.circuits.toList.map keyCircuitToSysCircuit)

/-- `LRel CircuitRel` uniquely determines a `SysCircuitList` from its `List KeyCircuit`. -/
theorem sysCircuitList_eq_of_lrel :
    ∀ (cs : SysCircuitList) (kcs : List KeyCircuit),
      LRel CircuitRel (sysCircuitListToList cs) kcs →
      cs = listToSysCircuitList (kcs.map keyCircuitToSysCircuit)
  | .nil, [], _ => rfl
  | .nil, _ :: _, hr => absurd hr id
  | .cons _ _, [], hr => absurd hr id
  | .cons c rest, kc :: kcs, ⟨hc, hr⟩ => by
    simp only [List.map_cons, listToSysCircuitList]
    rw [sysCircuit_eq_of_circuitRel hc, sysCircuitList_eq_of_lrel rest kcs hr]

/-- `SysKeyRel sys k` uniquely determines `sys.circuits` as `keyToSysCircuits k`. -/
theorem sysCircuits_eq_of_rel {sys : SysKey} {k : Key} (hrel : SysKeyRel sys k) :
    sys.circuits = keyToSysCircuits k :=
  sysCircuitList_eq_of_lrel sys.circuits k.circuits.toList hrel.2.1

/-- `sysHasUnsegmentedRom` on a `listToSysCircuitList` agrees with `List.any`. -/
theorem sysHasUnsegmentedRom_listToSysCircuitList : ∀ cs : List StarkWire.SysCircuit,
    sysHasUnsegmentedRom (listToSysCircuitList cs) = cs.any circuitHasUnsegmentedRom
  | [] => rfl
  | c :: cs => by
    simp only [listToSysCircuitList, sysHasUnsegmentedRom, List.any_cons,
      sysHasUnsegmentedRom_listToSysCircuitList cs]

/-- `mirrorKeyHasUnsegmentedRom` agrees with `sysHasUnsegmentedRom (keyToSysCircuits k)`. -/
theorem mirrorKeyHasUnsegmentedRom_eq_sys (k : Key) :
    sysHasUnsegmentedRom (keyToSysCircuits k) = mirrorKeyHasUnsegmentedRom k := by
  unfold keyToSysCircuits mirrorKeyHasUnsegmentedRom mirrorKeyCircuitHasUnsegmentedRom
  rw [sysHasUnsegmentedRom_listToSysCircuitList, List.any_map, ← Array.any_toList]
  rfl

/-- `mirrorKeyHasUnsegmentedRom` agrees with `Array.any` over `mirrorKeyCircuitHasUnsegmentedRom`. -/
theorem mirrorKeyHasUnsegmentedRom_eq_any (k : Key) :
    mirrorKeyHasUnsegmentedRom k = k.circuits.any mirrorKeyCircuitHasUnsegmentedRom := rfl

/-- Under `SysKeyRel sys k`, `sysHasUnsegmentedRom sys.circuits` equals
`mirrorKeyHasUnsegmentedRom k`. -/
theorem sysHasUnsegmentedRom_eq_of_rel {sys : SysKey} {k : Key} (hrel : SysKeyRel sys k) :
    sysHasUnsegmentedRom sys.circuits = mirrorKeyHasUnsegmentedRom k := by
  rw [sysCircuits_eq_of_rel hrel, mirrorKeyHasUnsegmentedRom_eq_sys]

/-- `Pinned.keyHasUnsegmentedRom` agrees with `AdmissionSpec.systemHasUnsegmentedRom` on the
key's circuit admission views. -/
theorem keyHasUnsegmentedRom_eq_admissionSpec (k : Key) :
    Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k =
      Ix.Cert.MultiStark.AdmissionSpec.systemHasUnsegmentedRom
        (k.circuits.map Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView) := by
  unfold Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom
    Ix.Cert.MultiStark.AdmissionSpec.systemHasUnsegmentedRom
    Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull
  rw [← Array.any_toList, ← Array.any_toList, Array.toList_map, List.any_map]
  rfl

/-- Tail-recursive conversion of raw bytes to `StarkWire.ByteList` (equal to `ofBytes`). -/
private def ofBytesFast (xs : List UInt8) : ByteList :=
  xs.reverse.foldl (fun acc b => .cons b.toNat acc) .nil

private theorem ofBytesFast_eq (xs : List UInt8) : ofBytesFast xs = ofBytes xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [ofBytesFast, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ofBytes] at *
    rw [ih]

/-- Lockstep per-circuit check that `Pinned.keyCircuitHasUnsegmentedRomPull` implies
`CompressWrapPure.circuitHasUnsegmentedRom`. Returns `.ok nativeAny` when every circuit passes,
or `.error msg` naming the first failing circuit index (or circuit-count mismatch). -/
def checkCircuitsUnsegRomMirror (idx : Nat) :
    List KeyCircuit → SysCircuitList → Bool → Except String Bool
  | [], .nil, nativeAny => .ok nativeAny
  | [], .cons _ _, _ =>
    .error s!"unsegmented-ROM mirror: circuit count mismatch at index {idx} (mirror has extra circuits)"
  | _ :: _, .nil, _ =>
    .error s!"unsegmented-ROM mirror: circuit count mismatch at index {idx} (native key has extra circuits)"
  | kc :: kcs, .cons mc mcs, nativeAny =>
    let nat := Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull kc
    if nat && !circuitHasUnsegmentedRom mc then
      .error s!"unsegmented-ROM mirror mismatch at circuit {idx}: native=true, mirror=false"
    else
      checkCircuitsUnsegRomMirror (idx + 1) kcs mcs (nativeAny || nat)

/-- Diagnostic differential check on a decoded native `Key` and mirror `SysKey`. -/
def checkKeyUnsegRomMirror_key (k : Key) (sys : SysKey) : Except String Bool :=
  checkCircuitsUnsegRomMirror 0 k.circuits.toList sys.circuits false

/-- Boolean differential check on a decoded native `Key` and mirror `SysKey`. -/
def keyUnsegRomMirrorOk_key (k : Key) (sys : SysKey) : Bool :=
  (checkKeyUnsegRomMirror_key k sys).isOk

/-- `Key`-only differential check constructing the mirror circuits via `keyCircuitToSysCircuit`.
Matches `keyUnsegRomMirrorOk_key k sys` whenever `SysKeyRel sys k` and is `rfl`-invariant under
changing `preprocessedCommit` (including `keyWith k d`). -/
def keyUnsegRomMirrorOkOfKey (k : Key) : Bool :=
  (checkCircuitsUnsegRomMirror 0 k.circuits.toList (keyToSysCircuits k) false).isOk

/-- Diagnostic differential check on raw key bytes `kb`. Decodes `kb` with both `decodeKey` and
`StarkWire.readSystem`, then checks per-circuit `native = true → mirror = true`. -/
def checkKeyUnsegRomMirror (kb : ByteArray) : Except String Bool :=
  match decodeKey kb with
  | none => .error "unsegmented-ROM mirror: native decodeKey rejected key bytes"
  | some k =>
    let parsed := readSystem (ofBytesFast kb.data.toList)
    if parsed.ok == 1 then
      checkKeyUnsegRomMirror_key k parsed.val
    else
      .error "unsegmented-ROM mirror: StarkWire.readSystem rejected key bytes"

/-- Boolean differential gate on raw key bytes `kb`: `true` iff `kb` decodes under both
`decodeKey` and `StarkWire.readSystem` and every circuit satisfies
`Pinned.keyCircuitHasUnsegmentedRomPull kc = true →
  CompressWrapPure.circuitHasUnsegmentedRom mc = true`. -/
def keyUnsegRomMirrorOkBytes (kb : ByteArray) : Bool :=
  (checkKeyUnsegRomMirror kb).isOk

private theorem checkCircuitsUnsegRomMirror_ok :
    ∀ (idx : Nat) (kcs : List KeyCircuit) (mcs : SysCircuitList) (acc res : Bool),
      checkCircuitsUnsegRomMirror idx kcs mcs acc = .ok res →
      kcs.length = (sysCircuitListToList mcs).length ∧
      res = (acc || kcs.any Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull) ∧
      (∀ (i : Nat) (kc : KeyCircuit) (mc : StarkWire.SysCircuit),
        kcs[i]? = some kc →
        (sysCircuitListToList mcs)[i]? = some mc →
        Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull kc = true →
        circuitHasUnsegmentedRom mc = true) ∧
      (kcs.any Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull = true →
        sysHasUnsegmentedRom mcs = true)
  | _, [], .nil, _, _, h => by
    cases h
    refine ⟨rfl, by simp, fun i _ _ hi => by simp at hi, fun h => by simp at h⟩
  | _, [], .cons _ _, _, _, h => by cases h
  | _, _ :: _, .nil, _, _, h => by cases h
  | idx, kc :: kcs, .cons mc mcs, acc, res, h => by
    unfold checkCircuitsUnsegRomMirror at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false] at hok
      obtain ⟨hlen, hres, hper, hsys⟩ :=
        checkCircuitsUnsegRomMirror_ok (idx + 1) kcs mcs _ res h
      refine ⟨by simp [sysCircuitListToList, hlen], ?_, ?_, ?_⟩
      · simpa [List.any_cons, Bool.or_assoc] using hres
      · intro i kc' mc' hkc hmc hnat
        cases i with
        | zero =>
          simp only [sysCircuitListToList, List.getElem?_cons_zero, Option.some.injEq] at hkc hmc
          subst hkc; subst hmc
          exact hok hnat
        | succ i =>
          simp only [sysCircuitListToList, List.getElem?_cons_succ] at hkc hmc
          exact hper i kc' mc' hkc hmc hnat
      · intro hany
        simp only [List.any_cons, Bool.or_eq_true] at hany
        simp only [sysHasUnsegmentedRom, Bool.or_eq_true]
        rcases hany with hhead | htail
        · exact Or.inl (hok hhead)
        · exact Or.inr (hsys htail)

/-- If `checkKeyUnsegRomMirror_key k sys = .ok nativeVal`, the circuit counts match,
`nativeVal = Pinned.keyHasUnsegmentedRom k`, every native-true circuit is flagged by
`CompressWrapPure.circuitHasUnsegmentedRom`, and `Pinned.keyHasUnsegmentedRom k = true` implies
`CompressWrapPure.sysHasUnsegmentedRom sys.circuits = true`. -/
theorem checkKeyUnsegRomMirror_key_eq_ok_implies {k : Key} {sys : SysKey} {nativeVal : Bool}
    (h : checkKeyUnsegRomMirror_key k sys = .ok nativeVal) :
    k.circuits.size = (sysCircuitListToList sys.circuits).length ∧
    nativeVal = Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k ∧
    (∀ (i : Nat) (kc : KeyCircuit) (mc : StarkWire.SysCircuit),
      k.circuits[i]? = some kc →
      (sysCircuitListToList sys.circuits)[i]? = some mc →
      Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull kc = true →
      circuitHasUnsegmentedRom mc = true) ∧
    (Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = true →
      sysHasUnsegmentedRom sys.circuits = true) := by
  obtain ⟨hlen, hres, hper, hsys⟩ :=
    checkCircuitsUnsegRomMirror_ok 0 k.circuits.toList sys.circuits false nativeVal h
  have hany :
      k.circuits.toList.any Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull =
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k := by
    simp [Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom]
  refine ⟨by simpa using hlen, by simpa [hany] using hres, fun i kc mc hkc => ?_, ?_⟩
  · exact hper i kc mc (by simpa [Array.getElem?_toList] using hkc)
  · intro hnat
    exact hsys (hany.symm ▸ hnat)

/-- Specification of `keyUnsegRomMirrorOk_key` on a decoded `Key` and mirror `SysKey`. -/
theorem keyUnsegRomMirrorOk_key_spec {k : Key} {sys : SysKey}
    (h : keyUnsegRomMirrorOk_key k sys = true) :
    k.circuits.size = (sysCircuitListToList sys.circuits).length ∧
    (∀ (i : Nat) (kc : KeyCircuit) (mc : StarkWire.SysCircuit),
      k.circuits[i]? = some kc →
      (sysCircuitListToList sys.circuits)[i]? = some mc →
      Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull kc = true →
      circuitHasUnsegmentedRom mc = true) ∧
    (Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = true →
      sysHasUnsegmentedRom sys.circuits = true) := by
  unfold keyUnsegRomMirrorOk_key at h
  cases hc : checkKeyUnsegRomMirror_key k sys with
  | error e => simp [hc, Except.isOk, Except.toBool] at h
  | ok b =>
    obtain ⟨hlen, -, hper, hsys⟩ := checkKeyUnsegRomMirror_key_eq_ok_implies hc
    exact ⟨hlen, hper, hsys⟩

/-- `keyUnsegRomMirrorOkOfKey` is `rfl`-invariant under changing `preprocessedCommit`
(in particular, `keyWith k d`). -/
theorem keyUnsegRomMirrorOkOfKey_with_commit (k : Key) (pc : Option (Array Digest)) :
    keyUnsegRomMirrorOkOfKey { k with preprocessedCommit := pc } = keyUnsegRomMirrorOkOfKey k :=
  rfl

/-- Under `SysKeyRel sys k`, `keyUnsegRomMirrorOk_key k sys` agrees with
`keyUnsegRomMirrorOkOfKey k`. -/
theorem keyUnsegRomMirrorOk_key_eq_of_rel {sys : SysKey} {k : Key} (hrel : SysKeyRel sys k) :
    keyUnsegRomMirrorOk_key k sys = keyUnsegRomMirrorOkOfKey k := by
  unfold keyUnsegRomMirrorOk_key checkKeyUnsegRomMirror_key keyUnsegRomMirrorOkOfKey
  rw [sysCircuits_eq_of_rel hrel]

/-- If `checkKeyUnsegRomMirror kb = .ok nativeVal`, then `keyUnsegRomMirrorOkBytes kb = true`, `kb`
decodes under both `decodeKey` and `StarkWire.readSystem` to related `k` and `sys`,
`nativeVal = Pinned.keyHasUnsegmentedRom k`, and `native ⇒ mirror` holds both per circuit and at
the system level. -/
theorem checkKeyUnsegRomMirror_eq_ok_implies {kb : ByteArray} {nativeVal : Bool}
    (h : checkKeyUnsegRomMirror kb = .ok nativeVal) :
    keyUnsegRomMirrorOkBytes kb = true ∧
    ∃ k sys,
      decodeKey kb = some k ∧
      (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
      (readSystem (ofBytes kb.data.toList)).val = sys ∧
      SysKeyRel sys k ∧
      nativeVal = Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k ∧
      (∀ (i : Nat) (kc : KeyCircuit) (mc : StarkWire.SysCircuit),
        k.circuits[i]? = some kc →
        (sysCircuitListToList sys.circuits)[i]? = some mc →
        Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull kc = true →
        circuitHasUnsegmentedRom mc = true) ∧
      (Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = true →
        sysHasUnsegmentedRom sys.circuits = true) := by
  refine ⟨by simp [keyUnsegRomMirrorOkBytes, h, Except.isOk, Except.toBool], ?_⟩
  unfold checkKeyUnsegRomMirror at h
  cases hk : decodeKey kb with
  | none => simp [hk] at h
  | some k =>
    simp only [hk, ofBytesFast_eq] at h
    split at h
    · rename_i hok
      simp only [beq_iff_eq] at hok
      obtain ⟨-, hres, hper, hsys⟩ := checkKeyUnsegRomMirror_key_eq_ok_implies h
      exact ⟨k, (readSystem (ofBytes kb.data.toList)).val, rfl, hok, rfl,
        readSystem_decodeKey kb hk hok, hres, hper, hsys⟩
    · cases h

/-- **Main byte-level specification**: whenever `keyUnsegRomMirrorOkBytes kb = true`, `kb` decodes
under `decodeKey` to `k` and under `StarkWire.readSystem` to `sys` with `SysKeyRel sys k`,
and `Pinned.keyHasUnsegmentedRom k = true` implies
`CompressWrapPure.sysHasUnsegmentedRom sys.circuits = true`. -/
theorem keyUnsegRomMirrorOkBytes_spec {kb : ByteArray} (h : keyUnsegRomMirrorOkBytes kb = true) :
    ∃ k sys,
      decodeKey kb = some k ∧
      (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
      (readSystem (ofBytes kb.data.toList)).val = sys ∧
      SysKeyRel sys k ∧
      (Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = true →
        sysHasUnsegmentedRom sys.circuits = true) := by
  unfold keyUnsegRomMirrorOkBytes at h
  cases hc : checkKeyUnsegRomMirror kb with
  | error e => simp [hc, Except.isOk, Except.toBool] at h
  | ok b =>
    obtain ⟨-, k, sys, hk, hok, hval, hrel, -, -, hsys⟩ := checkKeyUnsegRomMirror_eq_ok_implies hc
    exact ⟨k, sys, hk, hok, hval, hrel, hsys⟩

/-- Per-circuit corollary of `keyUnsegRomMirrorOkBytes`: for any circuit index `i`, if the native
circuit `kc` is flagged by `Pinned.keyCircuitHasUnsegmentedRomPull`, the corresponding mirror
circuit `mc` is flagged by `CompressWrapPure.circuitHasUnsegmentedRom`. -/
theorem keyUnsegRomMirrorOkBytes_circuit_implies {kb : ByteArray} {k : Key} {sys : SysKey}
    (h : keyUnsegRomMirrorOkBytes kb = true)
    (hk : decodeKey kb = some k)
    (hrel : SysKeyRel sys k)
    {i : Nat} {kc : KeyCircuit} {mc : StarkWire.SysCircuit}
    (hkc : k.circuits[i]? = some kc)
    (hmc : (sysCircuitListToList sys.circuits)[i]? = some mc)
    (hnat : Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull kc = true) :
    circuitHasUnsegmentedRom mc = true := by
  unfold keyUnsegRomMirrorOkBytes at h
  cases hc : checkKeyUnsegRomMirror kb with
  | error e => simp [hc, Except.isOk, Except.toBool] at h
  | ok b =>
    obtain ⟨-, k', sys', hk', -, -, hrel', -, hper, -⟩ := checkKeyUnsegRomMirror_eq_ok_implies hc
    cases Option.some.inj (hk'.symm.trans hk)
    have hceq : sys.circuits = sys'.circuits := by
      rw [sysCircuits_eq_of_rel hrel, sysCircuits_eq_of_rel hrel']
    rw [hceq] at hmc
    exact hper i kc mc hkc hmc hnat

/-- Bridge to `CompressWrapPure.assertUnsegmentedRomShardsOk`: when `keyUnsegRomMirrorOk_key k sys`
holds and the mirror's shard guard accepts `headers`, any natively flagged unsegmented-ROM key is
restricted to a single shard. -/
theorem assertUnsegmentedRomShardsOk_one_shard_of_mirror {k : Key} {sys : SysKey}
    {headers : ShardHeaderList}
    (h : keyUnsegRomMirrorOk_key k sys = true)
    (hguard : assertUnsegmentedRomShardsOk sys.circuits headers = 1)
    (hnat : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = true) :
    shardHeaderListLen headers = 1 := by
  have hmir := (keyUnsegRomMirrorOk_key_spec h).2.2 hnat
  unfold assertUnsegmentedRomShardsOk at hguard
  by_cases h1 : shardHeaderListLen headers = 1
  · exact h1
  · simp [h1, hmir] at hguard

/-- Specification of the `Key`-only gate `keyUnsegRomMirrorOkOfKey`: every native-true circuit
satisfies `mirrorKeyCircuitHasUnsegmentedRom`, and `Pinned.keyHasUnsegmentedRom k = true` implies
`mirrorKeyHasUnsegmentedRom k = true`. -/
theorem keyUnsegRomMirrorOkOfKey_spec {k : Key} (h : keyUnsegRomMirrorOkOfKey k = true) :
    (∀ (i : Nat) (kc : KeyCircuit),
      k.circuits[i]? = some kc →
      Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull kc = true →
      mirrorKeyCircuitHasUnsegmentedRom kc = true) ∧
    (Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = true →
      mirrorKeyHasUnsegmentedRom k = true) := by
  unfold keyUnsegRomMirrorOkOfKey at h
  cases hc : checkCircuitsUnsegRomMirror 0 k.circuits.toList (keyToSysCircuits k) false with
  | error e => simp [hc, Except.isOk, Except.toBool] at h
  | ok b =>
    obtain ⟨-, -, hper, hsys⟩ := checkCircuitsUnsegRomMirror_ok _ _ _ _ _ hc
    have hto : ∀ cs : List StarkWire.SysCircuit,
        sysCircuitListToList (listToSysCircuitList cs) = cs := by
      intro cs
      induction cs with
      | nil => rfl
      | cons c rest ih => simp [listToSysCircuitList, sysCircuitListToList, ih]
    refine ⟨fun i kc hkc hnat => ?_, fun hnat => ?_⟩
    · have hmc :
          (sysCircuitListToList (keyToSysCircuits k))[i]? = some (keyCircuitToSysCircuit kc) := by
        rw [keyToSysCircuits, hto, List.getElem?_map, Array.getElem?_toList, hkc]
        rfl
      exact hper i kc (keyCircuitToSysCircuit kc) (by simpa [Array.getElem?_toList] using hkc)
        hmc hnat
    · rw [← mirrorKeyHasUnsegmentedRom_eq_sys]
      exact hsys (by simpa [Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom, Array.any_toList] using hnat)

/-- info: 'WireBridge.keyHasUnsegmentedRom_eq_admissionSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyHasUnsegmentedRom_eq_admissionSpec

/-- info: 'WireBridge.keyUnsegRomMirrorOkBytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyUnsegRomMirrorOkBytes_spec

/-- info: 'WireBridge.checkKeyUnsegRomMirror_eq_ok_implies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkKeyUnsegRomMirror_eq_ok_implies

/-- info: 'WireBridge.keyUnsegRomMirrorOkBytes_circuit_implies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyUnsegRomMirrorOkBytes_circuit_implies

/-- info: 'WireBridge.assertUnsegmentedRomShardsOk_one_shard_of_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assertUnsegmentedRomShardsOk_one_shard_of_mirror

private def mkFixtureKeyMulti (circuits : Array KeyCircuit) (pinning : Bool := true) : Key :=
  let lb := 2
  let userMax := circuits.map fun c => (c.validate lb).getD c.maxConstraintDegree
  let (prepIdxs, ranked) := circuits.foldl (init := (#[], 0)) fun (acc, r) c =>
    if c.preprocessedHeight != 0 then (acc.push (some r), r + 1) else (acc.push none, r)
  { params :=
      { logBlowup := lb, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
        numQueries := 64, commitPowBits := 0, queryPowBits := 0, stage1Pinning := pinning }
    circuits := circuits
    preprocessedCommit := if ranked == 0 then none else some #[default]
    preprocessedIndices := prepIdxs
    vkDigest := vkDigestOf circuits userMax }

private def emptyCircuit : KeyCircuit :=
  { graph := { nodes := #[.const ⟨0, by decide⟩], zeros := #[0], lookups := #[] }
    lookupPrefixLen := 1, maxConstraintDegree := 1, lookupGroupSize := 1,
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0 }

private def unsegRomPullCircuit : KeyCircuit :=
  { graph :=
      { nodes := #[.const ⟨2, by decide⟩,
                   .const ⟨1, by decide⟩,
                   .var { source := .main, next := false, index := 0 },
                   .var { source := .main, next := false, index := 1 },
                   .var { source := .main, next := false, index := 2 },
                   .neg 4]
        zeros := #[]
        lookups := #[{ multiplicity := 5, args := #[0, 1, 2, 3] }] }
    lookupPrefixLen := 6, maxConstraintDegree := 2, lookupGroupSize := 1,
    mainWidth := 3, preprocessedWidth := 0, preprocessedHeight := 0 }

private def const100RomCircuit : KeyCircuit :=
  { graph :=
      { nodes := #[.const ⟨2, by decide⟩, .const ⟨100, by decide⟩]
        zeros := #[]
        lookups := #[{ multiplicity := 1, args := #[0] }] }
    lookupPrefixLen := 2, maxConstraintDegree := 1, lookupGroupSize := 1,
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0 }

private def dummySysKeyWith (cs : SysCircuitList) : SysKey :=
  { params :=
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
        numQueries := 64, commitPowBits := 0, queryPowBits := 0, pinning := 1 }
    transcriptLimbs := .nil
    circuits := cs
    prepCommit := .noCommit
    prepIndices := .nil }

#guard checkKeyUnsegRomMirror (encodeKey (mkFixtureKeyMulti #[emptyCircuit])) == .ok false
#guard keyUnsegRomMirrorOkBytes (encodeKey (mkFixtureKeyMulti #[emptyCircuit])) == true
#guard checkKeyUnsegRomMirror (encodeKey (mkFixtureKeyMulti #[unsegRomPullCircuit])) == .ok true
#guard checkKeyUnsegRomMirror_key (mkFixtureKeyMulti #[emptyCircuit])
    (dummySysKeyWith (.cons (keyCircuitToSysCircuit unsegRomPullCircuit) .nil)) == .ok false
#guard checkKeyUnsegRomMirror_key (mkFixtureKeyMulti #[emptyCircuit, unsegRomPullCircuit])
    (dummySysKeyWith (listToSysCircuitList
      [keyCircuitToSysCircuit emptyCircuit, keyCircuitToSysCircuit emptyCircuit])) ==
  .error "unsegmented-ROM mirror mismatch at circuit 1: native=true, mirror=false"
#guard Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull const100RomCircuit == true
#guard mirrorKeyCircuitHasUnsegmentedRom const100RomCircuit == false
#guard checkKeyUnsegRomMirror (encodeKey (mkFixtureKeyMulti #[const100RomCircuit])) ==
  .error "unsegmented-ROM mirror mismatch at circuit 0: native=true, mirror=false"
#guard keyUnsegRomMirrorOkBytes (encodeKey (mkFixtureKeyMulti #[const100RomCircuit])) == false
#guard (checkKeyUnsegRomMirror ByteArray.empty).isOk == false
#guard (checkKeyUnsegRomMirror (encodeKey (mkFixtureKeyMulti #[emptyCircuit] (pinning := false)))).isOk == false

end WireBridge
