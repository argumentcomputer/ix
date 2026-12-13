import Ix.Cert.ProgramBridge.OuterTiling2Base
import Ix.Cert.ProgramBridge.Tiling2Run.Layout
import Ix.Cert.ProgramBridge.Tiling2Run.Check

set_option autoImplicit false

namespace Ix.Cert.ProgramBridge.Tiling2HopLink

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Exec.Stark
open Ix.Cert.MultiStark (Fp)
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.Tiling.Periodic
open Tiling2Check (allFrom tilingCircuitSemB shardFixedMatchB tilingFixedMatchB compactFixedMatchB)
open Tiling2Layout

section KeySide

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (S : Sharded Fp)
  (H : ℕ → ℕ) (wus : List (WideUnit Fp)) (idOf : String → ℕ) (tables : List (Compact Fp))
  (HT : ℕ → ℕ)

/-- The checks of wide unit `t`, placed after the shards. -/
def wideB (t : ℕ) : Bool :=
  match wus[t]? with
  | some u =>
    tilingCircuitSemB (sys.circuits.getD (S.shards.length + t) default)
        (u.circuit idOf S.buses S.width) &&
      tilingFixedMatchB sys T (S.shards.length + t) u.rows
        (fun r j => if j = 0 then ((u.keyBase + r : ℕ) : Fp) else 0)
  | none => false

/-- The checks of compact table `t`, placed after the shards and the wide units. -/
def tableB (t : ℕ) : Bool :=
  match tables[t]? with
  | some Tb =>
    tilingCircuitSemB (sys.circuits.getD (S.shards.length + wus.length + t) default)
        (Tb.circuit S.width) &&
      compactFixedMatchB sys T (S.shards.length + wus.length + t) S.buses Tb (HT t)
  | none => false

/-- **The key-side checks of a mixed layout**: two-adicity of the key's degrees, the circuit
count, and for every circuit of the layout, in order, `tilingCircuitSemB` against the key's
circuit and the matching fixed-trace check against `T`. -/
def keySideB : Bool :=
  decide (sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) &&
    decide (sys.circuits.size = S.shards.length + wus.length + tables.length) &&
    allFrom (fun k => tilingCircuitSemB (sys.circuits.getD k default) (S.circuit k) &&
      shardFixedMatchB sys T k S (S.layout k) (H k)) 0 S.shards.length &&
    allFrom (wideB sys T S wus idOf) 0 wus.length &&
    allFrom (tableB sys T S wus tables HT) 0 tables.length

end KeySide

section Link

variable {source : Generic.Source Fp} {entries : List String}
  {specialized : Generic.Specialized source entries} {compiled : GenericArtifact specialized}
  {prepared : Physical.Prepared compiled.artifact} {cfg : Depth.Config}
  {id : String → Except String Nat}
  (plan : Grouping.Plan (Depth.system cfg prepared.system) id)
  (idOf : String → ℕ) (B : Built Fp)

/-- The key-side checks of the layout `B` over the plan's single chips. -/
abbrev layoutKeySideB (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) : Bool :=
  let tables := B.tables plan.singles (Depth.system cfg prepared.system).mapClaims idOf
  keySideB sys T (B.S plan.singles idOf ZMod.val) (B.H plan.singles idOf)
    (B.wideUnits plan.singles) idOf tables (B.tableHeights tables)

end Link

section Bytes

variable (toSys : CertiFri.P3.Wire.Key → Option (System Goldilocks Digest))
  {source : Generic.Source Fp} {entries : List String}
  {specialized : Generic.Specialized source entries} {compiled : GenericArtifact specialized}
  {prepared : Physical.Prepared compiled.artifact} {cfg : Depth.Config}
  {id : String → Except String Nat}
  (plan : Grouping.Plan (Depth.system cfg prepared.system) id) (idOf : String → ℕ) (B : Built Fp)

/-- The key-side checks against a serialized verifying key and fixed traces: the key decodes, its
system under `toSys` exists, the fixed traces decode, and `layoutKeySideB` accepts them. -/
def keyBytesB (vkBytes fixedBytes : ByteArray) : Bool :=
  match CertiFri.P3.Wire.decodeKey vkBytes, Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes
      fixedBytes with
  | some key, some T =>
    match toSys key with
    | some sys => layoutKeySideB plan idOf B sys T
    | none => false
  | _, _ => false

end Bytes

def layoutForKey (toSys : CertiFri.P3.Wire.Key → Option (System Goldilocks Digest))
    {source : Generic.Source Fp} {entries : List String} (core : Tiling2BaseCore source entries)
    (callables : List String) (params : Params) (vk : ByteArray) : Except String (Built Fp) := do
  let some key := CertiFri.P3.Wire.decodeKey vk | throw "invalid verifier key"
  let some sys := toSys key | throw "incompatible verifier key mode"
  let mapClaims := (Depth.system core.cfg core.prepared.system).mapClaims
  buildInputLayout core.plan.singles mapClaims callables.idxOf ZMod.val
    { params with fixedHeights := sys.circuits.map (·.preprocessedHeight) }

/-- **The runnable check of a tiling2 hop link.** Fails closed on any error of the certified
compilation, the plan, the layout construction, or any check. -/
def hopTiling2LinkCheck (toSys : CertiFri.P3.Wire.Key → Option (System Goldilocks Digest))
    {program : Modules.Program Fp} (prepared : Modules.Prepared program)
    (config : Optimized.Config) (perChipDegreeBudget : Bool) (logBlowup : Nat)
    (planner : Tiling2Planner prepared) (callables : List String) (params : Params)
    (vkBytes fixedBytes : ByteArray) : Bool :=
  match buildTiling2CoreWith prepared config perChipDegreeBudget logBlowup planner with
  | .error _ => false
  | .ok core =>
    let mapClaims := (Depth.system core.cfg core.prepared.system).mapClaims
    match layoutForKey toSys core callables params vkBytes with
    | .error _ => false
    | .ok B =>
      layoutChecksB B core.plan.singles mapClaims callables.idxOf ZMod.val &&
        keyBytesB toSys core.plan callables.idxOf B vkBytes fixedBytes

end Ix.Cert.ProgramBridge.Tiling2HopLink
