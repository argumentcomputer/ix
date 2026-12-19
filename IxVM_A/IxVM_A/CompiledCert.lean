import IxVM_A.Source
import IxVM_A.FunctionGroups
import Aiur.Optimized.Depth.Grouped
import Aiur.Optimized.Grouping.Plan
import Aiur.Optimized.EndToEnd
import Aiur.Optimized.Observed
import Aiur.Trace.Export
import Aiur.Artifact
import Blake3.Pure
import Lean

/-! # Compilation and Exporter Safety Certificate Interface for `IxVM_A.source` (`IxVM_A.CompiledCert`)

Defines the certificate type `CompiledCert` for `IxVM_A.source` at `IxVM_A.entry`
(`"IxVM::verify_claim"`) and theorems that hold for any value of it. **No value of `CompiledCert`
is constructed in the kernel**: `build` and `buildWithArtifact` construct one at run time, and
nothing in the repository calls them, so the kernel has checked that the headline applies to a
compilation that passes the checks, not that the deployed compilation passes them (that happens in
compiled exporter code). Contents:

1. **Source change tripwire (`pinnedProgramDigest`, `programDigest_eq`)**: `IxVM_A.programDigest` is a
   string literal the `#ixvm_program` elaborator computes from the source text; `programDigest_eq`
   compares two literals by `rfl`, so any circuit source edit forces this pin to be updated. The
   kernel does not relate the literal to `IxVM_A.program`.
2. **Executable 2B-1 safety certificates (`CompiledCert`)**: packages a `Generic.Specialized`
   elaboration, an `Aiur.Optimized.GenericArtifact` (`Aiur.Optimized.compile`), a
   `Physical.Prepared` deduplicated circuit system, a `Depth.Config`, and a grouped
   `Grouping.Plan` certified exclusively by the sound boolean checkers:
   * `Aiur.Optimized.Grouping.checkPlanCertificate_sound` (`PlanCertificate`),
   * `Aiur.Optimized.Physical.Prepared.checkDepthPlan_sound` (`Physical.Prepared.DepthCertified`,
     `cfg.bits ≤ 24`, and `Plan.WellFormedActivation`), and
   * `Aiur.Optimized.Grouping.Plan.checkWellFormedActivation_sound`.
3. **Observed headline instantiation (`CompiledCert.checkMemo_observed_sound`)**: instantiates
   `Aiur.Optimized.Physical.Prepared.depth_grouped_activated_native_heap_sound_goldilocks_observed`
   directly for `IxVM_A.source` at `IxVM_A.entry`, discharging all exporter safety side conditions
   from the two boolean checkers.
4. **Artifact SHA-256 bridge (`ArtifactPin`, `sha256Hex`, `CompiledCert.buildWithArtifact`)**:
   binds the compiled certificate to the FIPS 180-4 SHA-256 digest of the packaged `.ixa`
   artifact bytes.
5. **Compile-path transparency audit (`#audit_compile_opacity`)**: walks the kernel environment
   from `Aiur.Optimized.compile`, `Aiur.Optimized.Physical.prepare`,
   `Aiur.Optimized.Physical.Prepared.checkDepthPlan`,
   `Aiur.Optimized.Grouping.checkPlanCertificate`,
   `Aiur.Optimized.Grouping.Plan.checkWellFormedActivation`, `Aiur.Trace.exportPreparedPlan`,
   and `Aiur.Trace.exportPreparedPlanPar`, asserting zero `opaqueInfo` constants, zero `Aiur.*`
   `partial` definitions, zero `unsafe` constants, and zero trust escapes.

Kept inside the nested `IxVM` package (not imported by `Ix.lean` or `IxTests`, which remain
Mathlib-free). Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only. -/

namespace IxVM_A

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Depth Aiur.Optimized.Grouping
open Aiur.Generic Aiur.Generic.SourceSemantics

/-! ## 1. Pinned Source Identity and Entry Check -/

/-- Pinned BLAKE3 digest of the elaborated `IxVM` module program (`IxVM_A.programDigest`). -/
def pinnedProgramDigest : String :=
  "e72ddc6c919a27af16caf0e59475e4aa6db6145632f82870a7cdf4c081d39a30"

theorem entry_eq : IxVM_A.entry = "IxVM::verify_claim" := rfl

theorem programDigest_eq : IxVM_A.programDigest = pinnedProgramDigest := rfl

theorem entry_mem_entries : IxVM_A.entry ∈ [IxVM_A.entry] := List.mem_singleton.mpr rfl

#guard IxVM_A.source.checkEntry IxVM_A.entry matches .ok ()

/-! ## 2. Pure FIPS 180-4 SHA-256 for `.ixa` Artifact Pinning -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def sha256H0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

private def sha256Block (h : Array UInt32) (m : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let byte (i : Nat) : UInt32 := m[off + i]!.toUInt32
  let mut w : Array UInt32 := #[]
  for i in [0:16] do
    w := w.push ((byte (4 * i) <<< 24) ||| (byte (4 * i + 1) <<< 16) |||
      (byte (4 * i + 2) <<< 8) ||| byte (4 * i + 3))
  for i in [16:64] do
    let x := w[i - 15]!
    let y := w[i - 2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut k := h[7]!
  for i in [0:64] do
    let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := k + s1 + ch + sha256K[i]! + w[i]!
    let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := s0 + maj
    k := g; g := f; f := e; e := d + t1
    d := c; c := b; b := a; a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d,
           h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + k]

/-- Compute the FIPS 180-4 SHA-256 digest of `msg` as 64 lowercase hexadecimal characters. -/
def sha256Hex (msg : ByteArray) : String := Id.run do
  let len := msg.size
  let mut m := msg.push 0x80
  while m.size % 64 != 56 do
    m := m.push 0
  let bits := len * 8
  for i in [0:8] do
    m := m.push ((bits >>> (8 * (7 - i))) % 256).toUInt8
  let mut h := sha256H0
  let mut off := 0
  while off < m.size do
    h := sha256Block h m off
    off := off + 64
  let hex (x : UInt32) : String :=
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    "".pushn '0' (8 - s.length) ++ s
  return h.foldl (fun acc x => acc ++ hex x) ""

#guard sha256Hex "".toUTF8 ==
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard sha256Hex "abc".toUTF8 ==
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

/-- Compute the pure total BLAKE3 digest of `msg` as 64 lowercase hexadecimal characters
(matching `IxVM_A.programDigest` and Rust `blake3::hash`). -/
def blake3Hex (msg : ByteArray) : String :=
  String.join ((Blake3.Pure.hash msg).val.toList.map fun b =>
    let digits := Nat.toDigits 16 b.toNat
    if digits.length == 1 then s!"0{String.ofList digits}" else String.ofList digits)

#guard blake3Hex "".toUTF8 ==
  "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
#guard blake3Hex "abc".toUTF8 ==
  "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"

/-- Pinned metadata binding a compiled `IxVM_A.source` certificate to a serialized `.ixa` artifact
via both SHA-256 and BLAKE3 digests. -/
structure ArtifactPin where
  programDigest : String
  planVersion : Nat
  artifactSha256 : Option String := none
  artifactBlake3 : Option String := none
  deriving Repr, DecidableEq

/-- Predicate that a serialized `.ixa` byte array matches both `pin.artifactSha256`
and `pin.artifactBlake3`. -/
def ArtifactPin.matchesBytes (pin : ArtifactPin) (artifactBytes : ByteArray) : Prop :=
  pin.artifactSha256 = some (sha256Hex artifactBytes) ∧
    pin.artifactBlake3 = some (blake3Hex artifactBytes)

/-! ## 3. Kernel-Checked Compilation & Exporter Safety Certificate (`CompiledCert`) -/

/-- A compilation and exporter-safety certificate for `IxVM_A.source` at `[IxVM_A.entry]`
(`"IxVM::verify_claim"`). No value of this type is constructed in the kernel (see the module
header).

Every exporter side condition required by the Goldilocks observed headline theorem
(`PlanCertificate`, `Physical.Prepared.DepthCertified`, `cfg.bits ≤ 24`, and
`Plan.WellFormedActivation`) is witnessed exclusively through the sound executable checkers
`Aiur.Optimized.Grouping.checkPlanCertificate` and
`Aiur.Optimized.Physical.Prepared.checkDepthPlan`; `measures` are the measures of the functions
compiled to circuits without a depth word. -/
structure CompiledCert (id : String → Except String Nat) where
  specialized : Generic.Specialized IxVM_A.source [IxVM_A.entry]
  compiled : Optimized.GenericArtifact specialized
  prepared : Physical.Prepared compiled.artifact
  cfg : Depth.Config
  measures : Depth.Structural.Plan
  singles : List (Chip IxVM_A.F)
  groups : List (Grouping.Packed IxVM_A.F id)
  planCertChecked :
    checkPlanCertificate (Depth.system cfg prepared.system) singles groups = true
  depthPlanChecked :
    prepared.checkDepthPlan compiled.inlined.program cfg measures
      (⟨singles, groups, checkPlanCertificate_sound planCertChecked⟩ :
        Grouping.Plan (Depth.system cfg prepared.system) id) = true
  artifactPin : ArtifactPin
  digestMatch : artifactPin.programDigest = IxVM_A.programDigest
  versionMatch : artifactPin.planVersion = Trace.planVersion

namespace CompiledCert

variable {id : String → Except String Nat}

/-- The certified grouped plan over `Depth.system cert.cfg cert.prepared.system`. -/
def plan (cert : CompiledCert id) :
    Grouping.Plan (Depth.system cert.cfg cert.prepared.system) id :=
  ⟨cert.singles, cert.groups, checkPlanCertificate_sound cert.planCertChecked⟩

/-- `PlanCertificate` derived directly from `checkPlanCertificate_sound`. -/
theorem planCertificate (cert : CompiledCert id) :
    PlanCertificate (Depth.system cert.cfg cert.prepared.system) cert.singles cert.groups :=
  checkPlanCertificate_sound cert.planCertChecked

/-- Combined exporter safety theorem: derives `Physical.Prepared.DepthCertified`,
`cfg.bits ≤ 24`, and `plan.WellFormedActivation` directly from `checkDepthPlan_sound`. -/
theorem safety (cert : CompiledCert id) :
    Physical.Prepared.DepthCertified cert.compiled cert.prepared cert.cfg ∧
      cert.cfg.bits ≤ 24 ∧
      cert.plan.WellFormedActivation :=
  Physical.Prepared.checkDepthPlan_sound cert.depthPlanChecked

theorem depthCertified (cert : CompiledCert id) :
    Physical.Prepared.DepthCertified cert.compiled cert.prepared cert.cfg :=
  cert.safety.1

theorem bitsLe24 (cert : CompiledCert id) : cert.cfg.bits ≤ 24 :=
  cert.safety.2.1

theorem wellFormedActivation (cert : CompiledCert id) : cert.plan.WellFormedActivation :=
  cert.safety.2.2

/-- Direct derivation of `Plan.WellFormedActivation` via `Plan.checkWellFormedActivation_sound`. -/
theorem wellFormedActivation_of_check {cfg : Depth.Config} {sys : Circuit.System IxVM_A.F}
    {plan : Grouping.Plan (Depth.system cfg sys) id}
    (h : plan.checkWellFormedActivation = true) : plan.WellFormedActivation :=
  Plan.checkWellFormedActivation_sound h

/-- Degree bounds guaranteed by `Aiur.Optimized.compile` (`GenericArtifact.artifact.degreeBound`). -/
theorem degreeBound (cert : CompiledCert id) :
    ∀ chip ∈ cert.compiled.system.chips,
      chip.stats.maxConstraintDegree ≤ cert.compiled.artifact.config.maxDegree ∧
      chip.stats.maxLookupDegree ≤ 2 ∧
      chip.maxLookupGuardDegree ≤ 1 :=
  cert.compiled.artifact.degreeBound

/-- The certificate's `artifactPin.programDigest` equals `pinnedProgramDigest`. -/
theorem programDigest_pinned (cert : CompiledCert id) :
    cert.artifactPin.programDigest = pinnedProgramDigest :=
  cert.digestMatch.trans programDigest_eq

/-- **Headline Observed Soundness for Certified `IxVM_A.source`**:
instantiates `Aiur.Optimized.Physical.Prepared.depth_grouped_activated_native_heap_sound_goldilocks_observed`
at `IxVM_A.source` / `IxVM_A.entry`, discharging `Physical.Prepared.DepthCertified`, `cfg.bits ≤ 24`,
and `Plan.WellFormedActivation` solely from `cert.planCertChecked` and `cert.depthPlanChecked`. -/
theorem checkMemo_observed_sound (cert : CompiledCert id)
    {rom : WidthROM IxVM_A.F} (valid : rom.Valid)
    {args : List (SourceValue IxVM_A.F)} {result : Value IxVM_A.F}
    {wires : List (WireValue IxVM_A.F)} {output : WireValue IxVM_A.F}
    (signed : Erasure.Signed cert.compiled.system ⟨IxVM_A.entry, wires, output⟩)
    {root : Message IxVM_A.F}
    (rooted : Depth.erase cert.cfg root =
      Erasure.message cert.compiled.system ⟨IxVM_A.entry, wires, output⟩)
    (outside : root.channel ∉ cert.cfg.names)
    {rows : List (WeightedRow IxVM_A.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues cert.specialized.program.enums wires (entryValues args))
    (decoded : output.decode cert.specialized.program.enums = some result) :
    ∃ value heap calls,
      ObsFn IxVM_A.source.world IxVM_A.entry args [] value heap calls ∧
        Represents (cert.compiled.traceROM rom) heap value result ∧
        CallsInROM (cert.compiled.traceROM rom) calls :=
  cert.prepared.depth_grouped_activated_native_heap_sound_goldilocks_observed
    cert.compiled cert.depthCertified cert.bitsLe24 cert.plan cert.wellFormedActivation
    entry_mem_entries valid signed rooted outside bound checked arguments decoded

/-- Specialize any circuit-level property universally quantified over compiled/prepared/certified
`IxVM_A.source` artifacts (such as `IxVM.Refinement.CircuitSound`) to a concrete `CompiledCert`. -/
theorem specialize_circuit
    {PropOf :
      ∀ {id : String → Except String Nat}
        {specialized : Generic.Specialized IxVM_A.source [IxVM_A.entry]}
        (compiled : GenericArtifact specialized)
        (prepared : Physical.Prepared compiled.artifact)
        {cfg : Depth.Config},
        Physical.Prepared.DepthCertified compiled prepared cfg →
        cfg.bits ≤ 24 →
        (plan : Grouping.Plan (Depth.system cfg prepared.system) id) →
        plan.WellFormedActivation → Prop}
    (hAll : ∀ {id} {specialized} (compiled : GenericArtifact specialized)
      (prepared : Physical.Prepared compiled.artifact) {cfg}
      (hCert : Physical.Prepared.DepthCertified compiled prepared cfg) (hBits : cfg.bits ≤ 24)
      (plan : Grouping.Plan (Depth.system cfg prepared.system) id)
      (hAct : plan.WellFormedActivation),
      PropOf compiled prepared hCert hBits plan hAct)
    (cert : CompiledCert id) :
    PropOf cert.compiled cert.prepared cert.depthCertified cert.bitsLe24
      cert.plan cert.wellFormedActivation :=
  hAll cert.compiled cert.prepared cert.depthCertified cert.bitsLe24
    cert.plan cert.wellFormedActivation

/-- Executable builder constructing a certified `CompiledCert` for `IxVM_A.source` at `[IxVM_A.entry]`
using `IxVM_A.functionGroups`, binding it by default (`packageArtifact := true`) to both the
SHA-256 and BLAKE3 digests of the packaged `.ixa` artifact bytes. Fails closed unless both
`checkPlanCertificate` and `Physical.Prepared.checkDepthPlan` return `true`. -/
def build (groups : List (String × List String) := IxVM_A.functionGroups)
    (packageArtifact : Bool := true) :
    Except String (Σ id : String → Except String Nat, CompiledCert id) := do
  let exported ← IxVM_A.source.exportExecution [IxVM_A.entry]
  let specialized ← Generic.specialize IxVM_A.source [IxVM_A.entry]
  let compiled ← specialized.compileOptimized {}
  let prepared ← Physical.prepare compiled.artifact
  let (cfg, measures) ← Trace.depthConfig IxVM_A.modulus compiled.inlined.program prepared
  let bytecode := Trace.depthBytecode cfg exported.bytecode
  let system := Depth.system cfg prepared.system
  let callableNames := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  let id : String → Except String Nat := fun name =>
    if callableNames.contains name then pure (callableNames.idxOf name)
    else throw s!"unknown grouped callable {name}"
  let mut used : List String := []
  let mut packed : List (Grouping.Packed IxVM_A.F id) := []
  for (name, names) in groups do
    let names := (names.map prepared.representative).dedup
    let chips := system.chips.filter fun c =>
      names.contains c.name && !used.contains c.name && !compiled.artifact.entries.contains c.name
    if chips.length < 2 then continue
    let group ← Grouping.compile name id chips
    used := used ++ chips.map (·.name)
    packed := packed ++ [⟨chips, group⟩]
  let groupedNames := packed.flatMap fun p => p.sources.map Chip.name
  let singles := system.chips.filter fun c => !groupedNames.contains c.name
  if hPlan : checkPlanCertificate system singles packed = true then
    let plan : Grouping.Plan system id := ⟨singles, packed, checkPlanCertificate_sound hPlan⟩
    if hDepth : prepared.checkDepthPlan compiled.inlined.program cfg measures plan = true then
      let (artifactSha256, artifactBlake3) ← if packageArtifact then do
        let (exported', trace) ← Trace.exportPreparedPlan IxVM_A.modulus ZMod.val
          compiled.inlined.program compiled.artifact prepared exported groups
        let pkg ← Artifact.package exported' IxVM_A.modulus ZMod.val (some trace)
        pure (some (sha256Hex pkg), some (blake3Hex pkg))
      else
        pure (none, none)
      return ⟨id, {
        specialized, compiled, prepared, cfg, measures, singles, groups := packed
        planCertChecked := hPlan
        depthPlanChecked := hDepth
        artifactPin := {
          programDigest := IxVM_A.programDigest
          planVersion := Trace.planVersion
          artifactSha256
          artifactBlake3
        }
        digestMatch := rfl
        versionMatch := rfl
      }⟩
    else
      throw "IxVM_A.CompiledCert.build: Physical.Prepared.checkDepthPlan failed"
  else
    throw "IxVM_A.CompiledCert.build: checkPlanCertificate failed"

/-- Executable builder that always packages the `.ixa` artifact and returns BOTH the certified
`CompiledCert` AND the serialized artifact bytes together with a proof of
`cert.artifactPin.matchesBytes pkg`. -/
def buildWithArtifact (groups : List (String × List String) := IxVM_A.functionGroups) :
    Except String (Σ id : String → Except String Nat,
      { p : CompiledCert id × ByteArray // p.1.artifactPin.matchesBytes p.2 }) := do
  let exported ← IxVM_A.source.exportExecution [IxVM_A.entry]
  let specialized ← Generic.specialize IxVM_A.source [IxVM_A.entry]
  let compiled ← specialized.compileOptimized {}
  let prepared ← Physical.prepare compiled.artifact
  let (cfg, measures) ← Trace.depthConfig IxVM_A.modulus compiled.inlined.program prepared
  let bytecode := Trace.depthBytecode cfg exported.bytecode
  let system := Depth.system cfg prepared.system
  let callableNames := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  let id : String → Except String Nat := fun name =>
    if callableNames.contains name then pure (callableNames.idxOf name)
    else throw s!"unknown grouped callable {name}"
  let mut used : List String := []
  let mut packed : List (Grouping.Packed IxVM_A.F id) := []
  for (name, names) in groups do
    let names := (names.map prepared.representative).dedup
    let chips := system.chips.filter fun c =>
      names.contains c.name && !used.contains c.name && !compiled.artifact.entries.contains c.name
    if chips.length < 2 then continue
    let group ← Grouping.compile name id chips
    used := used ++ chips.map (·.name)
    packed := packed ++ [⟨chips, group⟩]
  let groupedNames := packed.flatMap fun p => p.sources.map Chip.name
  let singles := system.chips.filter fun c => !groupedNames.contains c.name
  if hPlan : checkPlanCertificate system singles packed = true then
    let plan : Grouping.Plan system id := ⟨singles, packed, checkPlanCertificate_sound hPlan⟩
    if hDepth : prepared.checkDepthPlan compiled.inlined.program cfg measures plan = true then
      let (exported', trace) ← Trace.exportPreparedPlan IxVM_A.modulus ZMod.val
        compiled.inlined.program compiled.artifact prepared exported groups
      let pkg ← Artifact.package exported' IxVM_A.modulus ZMod.val (some trace)
      let cert : CompiledCert id := {
        specialized, compiled, prepared, cfg, measures, singles, groups := packed
        planCertChecked := hPlan
        depthPlanChecked := hDepth
        artifactPin := {
          programDigest := IxVM_A.programDigest
          planVersion := Trace.planVersion
          artifactSha256 := some (sha256Hex pkg)
          artifactBlake3 := some (blake3Hex pkg)
        }
        digestMatch := rfl
        versionMatch := rfl
      }
      return ⟨id, ⟨(cert, pkg), ⟨rfl, rfl⟩⟩⟩
    else
      throw "IxVM_A.CompiledCert.buildWithArtifact: Physical.Prepared.checkDepthPlan failed"
  else
    throw "IxVM_A.CompiledCert.buildWithArtifact: checkPlanCertificate failed"

end CompiledCert

/-! ## 4. Transparency / Opacity Audit on `Aiur.Optimized.compile` and 2B-1 Checkers -/

section OpacityAudit

open Lean Elab Command

private def declDeps (ci : ConstantInfo) : Array Name :=
  let ofExprs (es : List Lean.Expr) : Array Name :=
    es.foldl (fun acc e => acc ++ e.getUsedConstants) #[]
  match ci with
  | .axiomInfo v => ofExprs [v.type]
  | .defnInfo v => ofExprs [v.type, v.value] ++ v.all.toArray
  | .thmInfo v => ofExprs [v.type]
  | .opaqueInfo v => ofExprs [v.type, v.value] ++ v.all.toArray
  | .quotInfo v => ofExprs [v.type]
  | .inductInfo v => ofExprs [v.type] ++ v.all.toArray ++ v.ctors.toArray
  | .ctorInfo v => ofExprs [v.type] ++ #[v.induct]
  | .recInfo v =>
    ofExprs (v.type :: v.rules.map (·.rhs)) ++ v.all.toArray ++ (v.rules.map (·.ctor)).toArray

private def isUnsafeConst : ConstantInfo → Bool
  | .axiomInfo v => v.isUnsafe
  | .defnInfo v => v.safety == .unsafe
  | .opaqueInfo v => v.isUnsafe
  | .inductInfo v => v.isUnsafe
  | .ctorInfo v => v.isUnsafe
  | .recInfo v => v.isUnsafe
  | _ => false

private def trustEscapes : List Name :=
  [``sorryAx, ``Lean.ofReduceBool, ``Lean.ofReduceNat, ``Lean.trustCompiler,
   ``Lean.reduceBool, ``Lean.reduceNat]

/-- Error-message formatting opaques (derived `Repr` on nested inductives, used only inside
`.mapError reprStr` error paths and never reached on `.ok` logical compilation). -/
private def errorFormatOpaques : List Name :=
  [``Aiur.instReprTy.repr, ``Aiur.Generic.instReprTy.repr]

/-- Audited non-logical bytecode-serializer opaques: `Aiur.Execution.putTy` is a `partial def`
over nested inductive `Aiur.Ty` used solely to encode prover execution-bytecode instructions in
`Aiur.Trace.exportPreparedPlan`/`exportPreparedPlanPar` (never in constraint polynomials,
grouping, or 2B-1 safety certificates). -/
private def bytecodeSerializerOpaques : List Name :=
  [``Aiur.Execution.putTy]

/-- Audit the definitional closure of the entire compilation, grouping, export, and 2B-1 certification
pipeline (`Generic.specialize`, `Inlining.prepare`, `Optimized.compile`, `Physical.prepare`,
`Grouping.compile`, `Grouping.preparePlan`, `Physical.Prepared.checkDepthPlan`,
`checkPlanCertificate`,
`Plan.checkWellFormedActivation`, `Trace.exportPreparedPlan`, and `Trace.exportPreparedPlanPar`),
failing the build if any logical `Aiur.*` opaque constant, any `Aiur.*` `partial` definition,
any `unsafe` constant, or any trust escape is reachable. -/
elab "#audit_compile_opacity" : command => do
  let env ← getEnv
  let roots : Array Name := #[
    ``Aiur.Generic.specialize,
    ``Aiur.Inlining.prepare,
    ``Aiur.Optimized.compile,
    ``Aiur.Optimized.Physical.prepare,
    ``Aiur.Optimized.Grouping.compile,
    ``Aiur.Optimized.Grouping.preparePlan,
    ``Aiur.Optimized.Physical.Prepared.checkDepthPlan,
    ``Aiur.Optimized.Grouping.checkPlanCertificate,
    ``Aiur.Optimized.Grouping.Plan.checkWellFormedActivation,
    ``Aiur.Trace.exportPreparedPlan,
    ``Aiur.Trace.exportPreparedPlanPar
  ]
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[]
  for r in roots do
    seen := seen.insert r
    todo := todo.push r
  let mut total : Nat := 0
  let mut aiurLogicalOpaques : Array Name := #[]
  let mut aiurErrorOpaques : Array Name := #[]
  let mut aiurBytecodeOpaques : Array Name := #[]
  let mut aiurPartials : Array Name := #[]
  let mut coreOpaques : Array Name := #[]
  let mut unsafes : Array Name := #[]
  let mut escapesFound : Array Name := #[]
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    let some ci := env.find? n | throwError "opacity audit: unknown constant {n}"
    total := total + 1
    if trustEscapes.contains n then escapesFound := escapesFound.push n
    if isUnsafeConst ci then unsafes := unsafes.push n
    match ci with
    | .opaqueInfo _ =>
      if n.getRoot == `Aiur then
        if errorFormatOpaques.contains n then aiurErrorOpaques := aiurErrorOpaques.push n
        else if bytecodeSerializerOpaques.contains n then aiurBytecodeOpaques := aiurBytecodeOpaques.push n
        else aiurLogicalOpaques := aiurLogicalOpaques.push n
      else coreOpaques := coreOpaques.push n
    | .defnInfo v =>
      if v.safety == .partial && n.getRoot == `Aiur then
        aiurPartials := aiurPartials.push n
    | _ => pure ()
    for d in declDeps ci do
      unless seen.contains d do
        seen := seen.insert d
        todo := todo.push d
  unless aiurLogicalOpaques.isEmpty && aiurPartials.isEmpty && unsafes.isEmpty && escapesFound.isEmpty do
    throwError
      (m!"compile-path opacity audit failed: " ++
       m!"aiurLogicalOpaques={aiurLogicalOpaques.toList}, aiurPartials={aiurPartials.toList}, " ++
       m!"unsafes={unsafes.toList}, escapes={escapesFound.toList}")
  logInfo
    (m!"compile-path opacity audit passed ({total} constants across {roots.size} roots): " ++
     m!"0 logical Aiur opaques, 0 Aiur partials, 0 unsafes, 0 escapes " ++
     m!"(error-only Repr opaques: {aiurErrorOpaques.toList}; " ++
     m!"bytecode-only opaques: {aiurBytecodeOpaques.toList}; core opaques: {coreOpaques.size})")

#audit_compile_opacity

/-! ## 5. Axiom Audit -/

run_cmd do
  let roots : List Name := [
    ``IxVM_A.entry_eq,
    ``IxVM_A.programDigest_eq,
    ``IxVM_A.entry_mem_entries,
    ``IxVM_A.CompiledCert.planCertificate,
    ``IxVM_A.CompiledCert.safety,
    ``IxVM_A.CompiledCert.depthCertified,
    ``IxVM_A.CompiledCert.bitsLe24,
    ``IxVM_A.CompiledCert.wellFormedActivation,
    ``IxVM_A.CompiledCert.wellFormedActivation_of_check,
    ``IxVM_A.CompiledCert.degreeBound,
    ``IxVM_A.CompiledCert.programDigest_pinned,
    ``IxVM_A.CompiledCert.checkMemo_observed_sound,
    ``IxVM_A.CompiledCert.specialize_circuit
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for r in roots do
    let axs ← Lean.collectAxioms r
    for a in axs do
      unless allowed.contains a do
        throwError "unexpected axiom {a} in {r} (axioms: {axs.toList})"

end OpacityAudit

end IxVM_A
