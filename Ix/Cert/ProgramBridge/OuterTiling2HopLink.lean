import Ix.Cert.ProgramBridge.Tiling2Run.Link
import Ix.Cert.ProgramBridge.OuterTiling2Layout
import Ix.Cert.ProgramBridge.OuterTiling2LinkCheck

set_option autoImplicit false

/-! # The mixed link of a tiling2 hop from runnable checks

`OuterTiling2MixedLink sys T` has three kinds of fields:

* the certified compilation (`Tiling2ExportBase.source` … `hbits`), supplied by the caller;
* the layout fields that do not mention the key, decided by `Tiling2Layout.layoutChecksB` on a
  layout rebuilt from the plan's single chips (`Tiling2ExportBase.ofLayout`);
* the fields about the key `sys` and its fixed traces `T`: two-adicity, the circuit count, and
  per circuit `TilingCircuitSem` and `TilingFixedMatch`.

`keySideB` decides the third kind, circuit by circuit in the layout's order (shards, wide units,
compact tables), with `Tiling2Check.tilingCircuitSemB` and the fixed-trace checks
`shardFixedMatchB`, `tilingFixedMatchB` and `compactFixedMatchB`. `keySide_of_check` turns it into
`KeySide`, and `linkOfChecks` assembles the link, whose base is the given compilation
(`linkOfChecks_base`). -/

namespace Ix.Cert.ProgramBridge.Tiling2HopLink

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Exec.Stark
open Ix.Cert.MultiStark (Fp)
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.Tiling.Periodic
open Tiling2Check (allFrom allFrom_spec tilingCircuitSemB tilingCircuitSem_of_check
  tilingFixedMatchB tilingFixedMatch_of_check shardFixedMatchB shardFixedMatch_of_check
  compactFixedMatchB compactFixedMatch_of_check)
open Tiling2Layout

section KeySide

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (S : Sharded Fp)
  (H : ℕ → ℕ) (wus : List (WideUnit Fp)) (idOf : String → ℕ) (tables : List (Compact Fp))
  (HT : ℕ → ℕ)

/-- The fields of `OuterTiling2MixedLink` about the key `sys` and the fixed traces `T`. -/
structure KeySide : Prop where
  twoMax : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks)
  size_eq : sys.circuits.size = S.shards.length + wus.length + tables.length
  shardSem : ∀ k < S.shards.length, TilingCircuitSem (sys.circuits.getD k default) (S.circuit k)
  shardFixed : ∀ k < S.shards.length, TilingFixedMatch sys T k (H k) (S.fixedAt (S.layout k))
  wideSem : ∀ t (ht : t < wus.length),
    TilingCircuitSem (sys.circuits.getD (S.shards.length + t) default)
      ((wus[t]'ht).circuit idOf S.buses S.width)
  wideFixed : ∀ t (ht : t < wus.length),
    TilingFixedMatch sys T (S.shards.length + t) (wus[t]'ht).rows
      (fun r j => if j = 0 then (((wus[t]'ht).keyBase + r : ℕ) : Fp) else 0)
  tableSem : ∀ t (ht : t < tables.length),
    TilingCircuitSem (sys.circuits.getD (S.shards.length + wus.length + t) default)
      ((tables[t]'ht).circuit S.width)
  tableFixed : ∀ t (ht : t < tables.length),
    TilingFixedMatch sys T (S.shards.length + wus.length + t) (HT t)
      ((tables[t]'ht).fixedAt S.buses)

variable {sys T S H wus idOf tables HT}

/-- **`keySideB` decides `KeySide`.** -/
theorem keySide_of_check (h : keySideB sys T S H wus idOf tables HT = true) :
    KeySide sys T S H wus idOf tables HT := by
  simp only [keySideB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨htwo, hsize⟩, hsh⟩, hwide⟩, htab⟩ := h
  have hshk : ∀ k < S.shards.length,
      tilingCircuitSemB (sys.circuits.getD k default) (S.circuit k) = true ∧
        shardFixedMatchB sys T k S (S.layout k) (H k) = true := fun k hk => by
    have := allFrom_spec hsh k (Nat.zero_le k) (by omega)
    simpa only [Bool.and_eq_true] using this
  have hwt : ∀ t (ht : t < wus.length),
      tilingCircuitSemB (sys.circuits.getD (S.shards.length + t) default)
          ((wus[t]'ht).circuit idOf S.buses S.width) = true ∧
        tilingFixedMatchB sys T (S.shards.length + t) (wus[t]'ht).rows
          (fun r j => if j = 0 then (((wus[t]'ht).keyBase + r : ℕ) : Fp) else 0) = true :=
    fun t ht => by
      have := allFrom_spec hwide t (Nat.zero_le t) (by omega)
      simpa only [wideB, List.getElem?_eq_getElem ht, Bool.and_eq_true] using this
  have htt : ∀ t (ht : t < tables.length),
      tilingCircuitSemB (sys.circuits.getD (S.shards.length + wus.length + t) default)
          ((tables[t]'ht).circuit S.width) = true ∧
        compactFixedMatchB sys T (S.shards.length + wus.length + t) S.buses (tables[t]'ht)
          (HT t) = true :=
    fun t ht => by
      have := allFrom_spec htab t (Nat.zero_le t) (by omega)
      simpa only [tableB, List.getElem?_eq_getElem ht, Bool.and_eq_true] using this
  exact {
    twoMax := htwo
    size_eq := hsize
    shardSem := fun k hk => tilingCircuitSem_of_check (hshk k hk).1
    shardFixed := fun k hk => shardFixedMatch_of_check (hshk k hk).2
    wideSem := fun t ht => tilingCircuitSem_of_check (hwt t ht).1
    wideFixed := fun t ht => tilingFixedMatch_of_check (hwt t ht).2
    tableSem := fun t ht => tilingCircuitSem_of_check (htt t ht).1
    tableFixed := fun t ht => compactFixedMatch_of_check (htt t ht).2 }

end KeySide

section Link

variable {source : Generic.Source Fp} {entries : List String}
  {specialized : Generic.Specialized source entries} {compiled : GenericArtifact specialized}
  {prepared : Physical.Prepared compiled.artifact} {cfg : Depth.Config}
  (certified : Depth.Certified cfg prepared.system ∨ Physical.Prepared.DepthCertified compiled prepared cfg) {id : String → Except String Nat}
  (plan : Grouping.Plan (Depth.system cfg prepared.system) id)
  (activated : plan.WellFormedActivation) (hbits : cfg.bits ≤ 24) (callables : List String)
  (idOf : String → ℕ) (hid : idOf = callables.idxOf) (B : Built Fp)
  (h : layoutChecksB B plan.singles (Depth.system cfg prepared.system).mapClaims idOf
    ZMod.val = true)
  {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}

/-- **The mixed link of a checked layout and a checked key.** -/
def linkOfChecks (hk : layoutKeySideB plan idOf B sys T = true) : OuterTiling2MixedLink sys T :=
  have K := keySide_of_check hk
  OuterTiling2MixedLink.ofLayout certified plan activated hbits callables idOf hid B h
    K.twoMax K.size_eq K.shardSem K.shardFixed K.wideSem K.wideFixed K.tableSem K.tableFixed

/-- The base of `linkOfChecks` is the given compilation and its plan. -/
theorem linkOfChecks_base (hk : layoutKeySideB plan idOf B sys T = true) :
    (linkOfChecks certified plan activated hbits callables idOf hid B h hk).base =
      Tiling2ExportBase.ofLayout certified plan activated hbits callables idOf hid B h :=
  rfl

/-- The source, compilation, depth configuration and plan of the base of `linkOfChecks`. -/
theorem linkOfChecks_compiled (hk : layoutKeySideB plan idOf B sys T = true) :
    let L := linkOfChecks certified plan activated hbits callables idOf hid B h hk
    L.base.source = source ∧ L.base.entries = entries ∧ HEq L.base.specialized specialized ∧
      HEq L.base.compiled compiled ∧ HEq L.base.prepared prepared ∧ L.base.cfg = cfg ∧
      HEq L.base.plan plan ∧ L.base.idOf = idOf ∧ L.base.callables = callables :=
  ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, HEq.rfl, rfl, rfl⟩

end Link

section Bytes

variable (toSys : CertiFri.P3.Wire.Key → Option (System Goldilocks Digest))
  {source : Generic.Source Fp} {entries : List String}
  {specialized : Generic.Specialized source entries} {compiled : GenericArtifact specialized}
  {prepared : Physical.Prepared compiled.artifact} {cfg : Depth.Config}
  {id : String → Except String Nat}
  (plan : Grouping.Plan (Depth.system cfg prepared.system) id) (idOf : String → ℕ) (B : Built Fp)

/-- What `keyBytesB` accepts: the decoded key, its selected system and the decoded fixed traces,
with the key-side checks passing. -/
theorem keyBytesB_spec {vkBytes fixedBytes : ByteArray}
    (h : keyBytesB toSys plan idOf B vkBytes fixedBytes = true) :
    ∃ key sys T, CertiFri.P3.Wire.decodeKey vkBytes = some key ∧
      Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixedBytes = some T ∧
      toSys key = some sys ∧ layoutKeySideB plan idOf B sys T = true := by
  unfold keyBytesB at h
  split at h
  · rename_i key T hk hT
    split at h
    · rename_i sys hs
      exact ⟨key, sys, T, hk, hT, hs, h⟩
    · cases h
  · cases h

/-- **The mixed link of a tiling2 hop from runnable checks.** If the layout checks and the
key-side checks against the serialized key `vkBytes` and fixed traces `fixedBytes` pass, then the
key decodes to `key` with system `sys` under `toSys`, the fixed traces decode to `T`, and there is an
`OuterTiling2MixedLink sys T` whose base is the given compilation, plan and layout. -/
theorem hopTiling2Link_of_layoutChecks
    (certified : Depth.Certified cfg prepared.system ∨ Physical.Prepared.DepthCertified compiled prepared cfg) (activated : plan.WellFormedActivation)
    (hbits : cfg.bits ≤ 24) (callables : List String) (hid : idOf = callables.idxOf)
    (h : layoutChecksB B plan.singles (Depth.system cfg prepared.system).mapClaims idOf
      ZMod.val = true)
    {vkBytes fixedBytes : ByteArray} (hk : keyBytesB toSys plan idOf B vkBytes fixedBytes = true) :
    ∃ key sys T, CertiFri.P3.Wire.decodeKey vkBytes = some key ∧
      Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixedBytes = some T ∧
      toSys key = some sys ∧
      ∃ L : OuterTiling2MixedLink sys T,
        L.base = Tiling2ExportBase.ofLayout certified plan activated hbits callables idOf hid B h ∧
        L.base.source = source ∧ HEq L.base.compiled compiled ∧
        HEq L.base.prepared prepared ∧ L.base.cfg = cfg ∧ HEq L.base.plan plan := by
  obtain ⟨key, sys, T, hkey, hT, hs, hside⟩ := keyBytesB_spec toSys plan idOf B hk
  exact ⟨key, sys, T, hkey, hT, hs,
    linkOfChecks certified plan activated hbits callables idOf hid B h hside,
    rfl, rfl, HEq.rfl, HEq.rfl, rfl, HEq.rfl⟩

end Bytes

end Ix.Cert.ProgramBridge.Tiling2HopLink
