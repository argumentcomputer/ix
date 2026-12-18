import IxCCAiur.Compression.WireBridge.MessagePolicy

/-! # Unsegmented-ROM detector mirror gate (`WireBridge.UnsegRomMirror`)

Compares the native unsegmented-ROM detector
`Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom` (which delegates per circuit to
`Ix.Cert.MultiStark.AdmissionSpec.circuitHasUnsegmentedRomPull`) against the in-circuit pure
mirror `CompressWrapPure.sysHasUnsegmentedRom` (which delegates per circuit to
`CompressWrapPure.circuitHasUnsegmentedRom`, mirroring
`StarkVerifier::circuit_has_unsegmented_rom` / `assert_unsegmented_rom_shards_ok`).

For soundness of the generic verifier's single-shard restriction, the mirror must conservatively
over-approximate the native predicate: `native = true → mirror = true` (the mirror may be
stricter, flagging a circuit with `native = false` as `mirror = true`). Because the two static
analyzers differ on synthetic keys (for example, `AdmissionSpec.BoolAnalysis` caps unpeeled
constant terms at `64`, whereas `CompressWrapPure.affNonnegUb` accepts constants up to `2^24` via
`fieldLeU24`), dominance is checked per key as a computable executable gate alongside
`WireBridge.BatchRows.keyRowWeightsMirrorOk`:

* `keyUnsegRomMirrorOk_key k sys` / `checkKeyUnsegRomMirror_key k sys`: lockstep per-circuit check
  that `k.circuits` and `sys.circuits` have equal length and satisfy
  `keyCircuitHasUnsegmentedRomPull kc = true → circuitHasUnsegmentedRom mc = true`, returning
  `.ok (Pinned.keyHasUnsegmentedRom k)` on success or `.error msg` naming the first failing
  circuit index.
* `keyUnsegRomMirrorOk kb` / `checkKeyUnsegRomMirror kb`: decodes `kb` with both `decodeKey` and
  `StarkWire.readSystem` (via the tail-recursive `ofBytesFast`, proved equal to `ofBytes`) and
  runs `checkKeyUnsegRomMirror_key`.
* `keyUnsegRomMirrorOkOfKey k` / `mirrorKeyHasUnsegmentedRom k`: `Key`-only variant using
  `keyCircuitToSysCircuit`, matching `keyUnsegRomMirrorOk_key k sys` whenever `SysKeyRel sys k`
  and `rfl`-invariant under replacing `preprocessedCommit` (including `keyWith k d`).
* `keyUnsegRomMirrorOk_spec`, `checkKeyUnsegRomMirror_eq_ok_implies`,
  `keyUnsegRomMirrorOk_circuit_implies`, and `assertUnsegmentedRomShardsOk_one_shard_of_mirror`:
  extract the decoded `Key` and `SysKey`, `SysKeyRel sys k`, the per-circuit and system-level
  implications, and the single-shard bound when `assertUnsegmentedRomShardsOk` accepts.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open CertiFri CertiFri.P3 CertiFri.P3.Wire

/-! ## Conversion helpers and native/mirror equivalences -/

/-- Convert a `List StarkWire.SysCircuit` to `SysCircuitList`. -/
def listToSysCircuitList : List StarkWire.SysCircuit → SysCircuitList
  | [] => .nil
  | c :: cs => .cons c (listToSysCircuitList cs)

/-- Convert the circuits of a CertiFRI `Key` to the unique `SysCircuitList` related by
`LRel CircuitRel`. -/
def keyToSysCircuits (k : Key) : SysCircuitList :=
  listToSysCircuitList (k.circuits.toList.map keyCircuitToSysCircuit)

/-- Per-circuit in-circuit mirror unsegmented-ROM predicate evaluated on a `KeyCircuit`. -/
def mirrorKeyCircuitHasUnsegmentedRom (kc : KeyCircuit) : Bool :=
  circuitHasUnsegmentedRom (keyCircuitToSysCircuit kc)

/-- System-level in-circuit mirror unsegmented-ROM predicate evaluated on a `Key`. -/
def mirrorKeyHasUnsegmentedRom (k : Key) : Bool :=
  sysHasUnsegmentedRom (keyToSysCircuits k)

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

/-- `mirrorKeyHasUnsegmentedRom` agrees with `Array.any` over `mirrorKeyCircuitHasUnsegmentedRom`. -/
theorem mirrorKeyHasUnsegmentedRom_eq_any (k : Key) :
    mirrorKeyHasUnsegmentedRom k = k.circuits.any mirrorKeyCircuitHasUnsegmentedRom := by
  unfold mirrorKeyHasUnsegmentedRom keyToSysCircuits mirrorKeyCircuitHasUnsegmentedRom
  rw [sysHasUnsegmentedRom_listToSysCircuitList, List.any_map, ← Array.any_toList]
  rfl

/-- Under `SysKeyRel sys k`, `sysHasUnsegmentedRom sys.circuits` equals
`mirrorKeyHasUnsegmentedRom k`. -/
theorem sysHasUnsegmentedRom_eq_of_rel {sys : SysKey} {k : Key} (hrel : SysKeyRel sys k) :
    sysHasUnsegmentedRom sys.circuits = mirrorKeyHasUnsegmentedRom k := by
  rw [sysCircuits_eq_of_rel hrel]
  rfl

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

/-! ## Executable differential gate -/

/-- Lockstep per-circuit check that `Pinned.keyCircuitHasUnsegmentedRomPull` implies
`CompressWrapPure.circuitHasUnsegmentedRom`. Returns `.ok nativeAny` (accumulating whether any
circuit matched the native predicate) when every circuit passes, or `.error msg` naming the first
failing circuit index (or circuit-count mismatch). -/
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

/-- Diagnostic differential check on a decoded native `Key` and mirror `SysKey`. Returns
`.ok (Pinned.keyHasUnsegmentedRom k)` when the lists align and every native-true circuit is also
flagged by `CompressWrapPure.circuitHasUnsegmentedRom`, or `.error msg` on mismatch. -/
def checkKeyUnsegRomMirror_key (k : Key) (sys : SysKey) : Except String Bool :=
  checkCircuitsUnsegRomMirror 0 k.circuits.toList sys.circuits false

/-- Boolean differential check on a decoded native `Key` and mirror `SysKey`: `true` iff
`checkKeyUnsegRomMirror_key k sys` succeeds. -/
def keyUnsegRomMirrorOk_key (k : Key) (sys : SysKey) : Bool :=
  (checkKeyUnsegRomMirror_key k sys).isOk

/-- `Key`-only differential check constructing the mirror circuits via `keyCircuitToSysCircuit`.
Matches `keyUnsegRomMirrorOk_key k sys` whenever `SysKeyRel sys k` and is `rfl`-invariant under
changing `preprocessedCommit` (including `keyWith k d`). -/
def keyUnsegRomMirrorOkOfKey (k : Key) : Bool :=
  (checkCircuitsUnsegRomMirror 0 k.circuits.toList (keyToSysCircuits k) false).isOk

/-- Diagnostic differential check on raw key bytes `kb`. Decodes `kb` with both `decodeKey` and
`StarkWire.readSystem`, then checks per-circuit `native = true → mirror = true`. Returns
`.ok (Pinned.keyHasUnsegmentedRom k)` on success, or `.error msg` naming the decode failure or the
first counterexample circuit index. -/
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
def keyUnsegRomMirrorOk (kb : ByteArray) : Bool :=
  (checkKeyUnsegRomMirror kb).isOk

/-! ## Specification lemmas -/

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

/-- If `checkKeyUnsegRomMirror kb = .ok nativeVal`, then `keyUnsegRomMirrorOk kb = true`, `kb`
decodes under both `decodeKey` and `StarkWire.readSystem` to related `k` and `sys`,
`nativeVal = Pinned.keyHasUnsegmentedRom k`, and `native ⇒ mirror` holds both per circuit and at
the system level. -/
theorem checkKeyUnsegRomMirror_eq_ok_implies {kb : ByteArray} {nativeVal : Bool}
    (h : checkKeyUnsegRomMirror kb = .ok nativeVal) :
    keyUnsegRomMirrorOk kb = true ∧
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
  refine ⟨by simp [keyUnsegRomMirrorOk, h, Except.isOk, Except.toBool], ?_⟩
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

/-- **Main byte-level specification**: whenever `keyUnsegRomMirrorOk kb = true`, `kb` decodes
under `decodeKey` to `k` and under `StarkWire.readSystem` to `sys` with `SysKeyRel sys k`,
and `Pinned.keyHasUnsegmentedRom k = true` implies
`CompressWrapPure.sysHasUnsegmentedRom sys.circuits = true`. -/
theorem keyUnsegRomMirrorOk_spec {kb : ByteArray} (h : keyUnsegRomMirrorOk kb = true) :
    ∃ k sys,
      decodeKey kb = some k ∧
      (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
      (readSystem (ofBytes kb.data.toList)).val = sys ∧
      SysKeyRel sys k ∧
      (Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = true →
        sysHasUnsegmentedRom sys.circuits = true) := by
  unfold keyUnsegRomMirrorOk at h
  cases hc : checkKeyUnsegRomMirror kb with
  | error e => simp [hc, Except.isOk, Except.toBool] at h
  | ok b =>
    obtain ⟨-, k, sys, hk, hok, hval, hrel, -, -, hsys⟩ := checkKeyUnsegRomMirror_eq_ok_implies hc
    exact ⟨k, sys, hk, hok, hval, hrel, hsys⟩

/-- Per-circuit corollary of `keyUnsegRomMirrorOk`: for any circuit index `i`, if the native
circuit `kc` is flagged by `Pinned.keyCircuitHasUnsegmentedRomPull`, the corresponding mirror
circuit `mc` is flagged by `CompressWrapPure.circuitHasUnsegmentedRom`. -/
theorem keyUnsegRomMirrorOk_circuit_implies {kb : ByteArray} {k : Key} {sys : SysKey}
    (h : keyUnsegRomMirrorOk kb = true)
    (hk : decodeKey kb = some k)
    (hrel : SysKeyRel sys k)
    {i : Nat} {kc : KeyCircuit} {mc : StarkWire.SysCircuit}
    (hkc : k.circuits[i]? = some kc)
    (hmc : (sysCircuitListToList sys.circuits)[i]? = some mc)
    (hnat : Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull kc = true) :
    circuitHasUnsegmentedRom mc = true := by
  unfold keyUnsegRomMirrorOk at h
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
    · exact hsys (by simpa [Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom, Array.any_toList] using hnat)

/-! ## Axiom fences -/

/-- info: 'WireBridge.keyUnsegRomMirrorOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyUnsegRomMirrorOk_spec

/-- info: 'WireBridge.checkKeyUnsegRomMirror_eq_ok_implies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkKeyUnsegRomMirror_eq_ok_implies

/-- info: 'WireBridge.keyUnsegRomMirrorOk_circuit_implies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyUnsegRomMirrorOk_circuit_implies

/-- info: 'WireBridge.assertUnsegmentedRomShardsOk_one_shard_of_mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assertUnsegmentedRomShardsOk_one_shard_of_mirror

/-! ## Non-vacuity witnesses and negative controls -/

private def mkFixtureKey (circuits : Array KeyCircuit) (pinning : Bool := true) : Key :=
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

private def emptyArgsCircuit : KeyCircuit :=
  { graph :=
      { nodes := #[.const ⟨1, by decide⟩]
        zeros := #[]
        lookups := #[{ multiplicity := 0, args := #[] }] }
    lookupPrefixLen := 1, maxConstraintDegree := 1, lookupGroupSize := 1,
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0 }

private def prepMainArgCircuit : KeyCircuit :=
  { graph :=
      { nodes := #[.const ⟨1, by decide⟩,
                   .var { source := .main, next := false, index := 0 }]
        zeros := #[]
        lookups := #[{ multiplicity := 0, args := #[0, 1] }] }
    lookupPrefixLen := 2, maxConstraintDegree := 2, lookupGroupSize := 1,
    mainWidth := 1, preprocessedWidth := 1, preprocessedHeight := 2 }

private def forbiddenMemsegCircuit : KeyCircuit :=
  { graph :=
      { nodes := #[.const ⟨16, by decide⟩, .const ⟨1, by decide⟩]
        zeros := #[]
        lookups := #[{ multiplicity := 1, args := #[0] }] }
    lookupPrefixLen := 2, maxConstraintDegree := 1, lookupGroupSize := 1,
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0 }

private def nonBoolChannelCircuit : KeyCircuit :=
  { graph :=
      { nodes := #[.var { source := .main, next := false, index := 0 },
                   .var { source := .main, next := false, index := 1 }]
        zeros := #[]
        lookups := #[{ multiplicity := 1, args := #[0] }] }
    lookupPrefixLen := 2, maxConstraintDegree := 2, lookupGroupSize := 1,
    mainWidth := 2, preprocessedWidth := 0, preprocessedHeight := 0 }

private def unboundedMultRomCircuit : KeyCircuit :=
  { graph :=
      { nodes := #[.const ⟨2, by decide⟩,
                   .var { source := .main, next := false, index := 0 }]
        zeros := #[]
        lookups := #[{ multiplicity := 1, args := #[0] }] }
    lookupPrefixLen := 2, maxConstraintDegree := 1, lookupGroupSize := 1,
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0 }

private def overU24RomCircuit : KeyCircuit :=
  { graph :=
      { nodes := #[.const ⟨2, by decide⟩, .const ⟨16777217, by decide⟩]
        zeros := #[]
        lookups := #[{ multiplicity := 1, args := #[0] }] }
    lookupPrefixLen := 2, maxConstraintDegree := 1, lookupGroupSize := 1,
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0 }

/-- Synthetic `Const 100` send on `ROM = 2`: `AdmissionSpec` caps unpeeled constants at `64`
(`native = true`), while `CompressWrapPure.affNonnegUb` accepts `100 ≤ 2^24` (`mirror = false`). -/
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

-- Native-false, mirror-false (empty lookups) on encoded bytes
#guard checkKeyUnsegRomMirror (encodeKey (mkFixtureKey #[emptyCircuit])) == .ok false
#guard keyUnsegRomMirrorOk (encodeKey (mkFixtureKey #[emptyCircuit])) == true

-- Native-true, mirror-true cases from AdmissionSpec on encoded bytes
#guard checkKeyUnsegRomMirror (encodeKey (mkFixtureKey #[unsegRomPullCircuit])) == .ok true
#guard checkKeyUnsegRomMirror (encodeKey (mkFixtureKey #[emptyArgsCircuit])) == .ok true
#guard checkKeyUnsegRomMirror (encodeKey (mkFixtureKey #[prepMainArgCircuit])) == .ok true
#guard checkKeyUnsegRomMirror (encodeKey (mkFixtureKey #[forbiddenMemsegCircuit])) == .ok true
#guard checkKeyUnsegRomMirror (encodeKey (mkFixtureKey #[nonBoolChannelCircuit])) == .ok true
#guard checkKeyUnsegRomMirror (encodeKey (mkFixtureKey #[unboundedMultRomCircuit])) == .ok true
#guard checkKeyUnsegRomMirror (encodeKey (mkFixtureKey #[overU24RomCircuit])) == .ok true

-- Stricter mirror (native-false, mirror-true) is accepted with `.ok false`
#guard checkKeyUnsegRomMirror_key (mkFixtureKey #[emptyCircuit])
    (dummySysKeyWith (.cons (keyCircuitToSysCircuit unsegRomPullCircuit) .nil)) == .ok false

-- Counterexample reporting on circuit index 1 (native-true, mirror-false)
#guard checkKeyUnsegRomMirror_key (mkFixtureKey #[emptyCircuit, unsegRomPullCircuit])
    (dummySysKeyWith (listToSysCircuitList
      [keyCircuitToSysCircuit emptyCircuit, keyCircuitToSysCircuit emptyCircuit])) ==
  .error "unsegmented-ROM mirror mismatch at circuit 1: native=true, mirror=false"

-- Const 100 on ROM = 2 counterexample on a single encoded key
#guard Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull const100RomCircuit == true
#guard mirrorKeyCircuitHasUnsegmentedRom const100RomCircuit == false
#guard checkKeyUnsegRomMirror (encodeKey (mkFixtureKey #[const100RomCircuit])) ==
  .error "unsegmented-ROM mirror mismatch at circuit 0: native=true, mirror=false"
#guard keyUnsegRomMirrorOk (encodeKey (mkFixtureKey #[const100RomCircuit])) == false

-- Decode failure negative controls
#guard (checkKeyUnsegRomMirror ByteArray.empty).isOk == false
#guard (checkKeyUnsegRomMirror (encodeKey (mkFixtureKey #[emptyCircuit] (pinning := false)))).isOk == false

end WireBridge
