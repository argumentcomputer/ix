module

public import Ix.Ixon
public import LSpec

/-!
  Unit, golden-vector, cross-language (Lean ↔ Rust), backwards-compatibility,
  and fail-closed rejection tests for Ixon §7 binary circuit metadata.
-/

set_option autoImplicit false

namespace Tests.Ix.CircuitMeta

open Ixon LSpec

set_option compiler.extract_closed false

private def repAddr (b : UInt8) : Address :=
  ⟨⟨(List.replicate 64 b).toArray⟩⟩

/-- Golden `CircuitMeta` exercising every field, repr tag, budget ceiling,
    fuel/noFuel option, and Tier-2 `guess` entry. Bit-identical to Rust
    `crates/ixon/src/circuit_meta.rs` and `IxCCAiur/IxCCAiur/IxonSchedule.lean`. -/
def goldenMeta : CircuitMeta :=
  { rangeCheck := .pairTable
    autoInline := false
    inlineMaxNodes := 64
    filterJpCaptures := true
    demandLink := true
    byAddress := #[
      (repAddr 0x01,
        { inline := .always
          group := some "g"
          unroll := some 4
          lanes := some 2
          isStatic := true
          repr := some (.limbs 4 64)
          intrinsic := some "op"
          splitFastpath := true
          fuelParam := some "n"
          noFuel := false }),
      (repAddr 0x02,
        { inline := .never
          repr := some (.flatArray 8)
          noFuel := true })
    ]
    byFun := #[(0, { inline := .never })]
    groups := #[("g", #["c0"])]
    aiurConfig :=
      { maxDegree := 4
        shareAuxiliaries := true
        eliminateSelectors := false
        propagateScopes := true
        simplifyConstraints := true
        propagateValues := false
        mergeLookups := true
        deduplicate := true }
    budget :=
      { maxChips := some 16
        maxCallsPerChip := some 64
        maxTotalColumns := some 200 }
    guesses := #[
      { subject := repAddr 0x10
        checker := repAddr 0x20
        theoremAddr := repAddr 0x30
        compAddr := some (repAddr 0x40)
        name := some "f" }
    ] }

/-- Exact 431-byte cross-language golden §7 section wire vector. -/
def expectedGoldenSectionBytes : ByteArray :=
  let rep (b : UInt8) : ByteArray := ⟨(List.replicate 64 b).toArray⟩
  ByteArray.mk #[
    -- Outer §7 header: TagN(4, 0xE, 24) + TagN0(427) = [0x81, 0x2B]
    0xE8, 0x10, 0x81, 0x2B,
    -- Header + aiurConfig + budget
    0x01, 0x1A, 0x40, 0x04, 0x6D, 0x15, 0x10, 0x40, 0x80, 0x48,
    -- byAddress count = 2
    0x02
  ] ++
  rep 0x01 ++
  ByteArray.mk #[
    0x83, 0x7D, 0x01, 0x67, 0x04, 0x02, 0x03, 0x04, 0x40, 0x02, 0x6F, 0x70, 0x01, 0x6E
  ] ++
  rep 0x02 ++
  ByteArray.mk #[
    0x83, 0xC2, 0x04, 0x08,
    -- byFun: count=1, (0, never)
    0x01, 0x00, 0x02,
    -- groups: count=1, ("g", ["c0"])
    0x01, 0x01, 0x67, 0x01, 0x02, 0x63, 0x30,
    -- guesses: count=1, flags=0x03 (hasComp | hasName)
    0x01, 0x03
  ] ++
  rep 0x10 ++ rep 0x20 ++ rep 0x30 ++ rep 0x40 ++
  ByteArray.mk #[0x01, 0x66]

private def patchByte (ba : ByteArray) (idx : Nat) (val : UInt8) : ByteArray :=
  ⟨ba.data.set! idx val⟩

private def mkSampleEnv (_ : Unit) : Env := Id.run do
  let defn : Definition := {
    kind := .defn, safety := .safe, lvls := 0, typ := .sort 0, value := .sort 0
  }
  let c : Constant := { info := .defn defn, sharing := #[], refs := #[], univs := #[] }
  let cAddr := Address.blake3 (serConstant c)
  let nm := Ix.Name.mkStr Ix.Name.mkAnon "circuitMetaSample"
  let mut env : Env := {}
  env := env.storeConst cAddr c
  env := { env with names := RawEnv.addNameComponents env.names nm }
  env := env.registerName nm { addr := cAddr, constMeta := .empty }
  return env

private def allFullReadersReject (bytes : ByteArray) : Bool :=
  (deEnvWithCircuitMeta bytes).toOption.isNone &&
  (deEnvVerifiedLazy bytes).toOption.isNone &&
  (rsDeEnv bytes).toOption.isNone &&
  (deEnvAnon bytes).toOption.isNone

public def units : LSpec.Spec := do
  itBool "circuit_meta: cross-language 431-byte golden vector matches"
    (match CircuitMeta.serSection goldenMeta with
     | .ok b => b == expectedGoldenSectionBytes && b.size == 431
     | .error _ => false)
  itBool "circuit_meta: golden section roundtrips"
    (match runGetExact CircuitMeta.getSection expectedGoldenSectionBytes with
     | .ok cm => cm == goldenMeta
     | .error _ => false)
  itBool "circuit_meta: writer canonicalizes unsorted keys"
    (let reversed : CircuitMeta := { goldenMeta with byAddress := goldenMeta.byAddress.reverse }
     match CircuitMeta.serSection reversed with
     | .ok b => b == expectedGoldenSectionBytes
     | .error _ => false)
  itBool "circuit_meta: writer rejects duplicate keys"
    (let dupAddr : CircuitMeta := { goldenMeta with byAddress := goldenMeta.byAddress.push goldenMeta.byAddress[0]! }
     let dupFun : CircuitMeta := { goldenMeta with byFun := goldenMeta.byFun.push goldenMeta.byFun[0]! }
     let dupGroup : CircuitMeta := { goldenMeta with groups := goldenMeta.groups.push goldenMeta.groups[0]! }
     let dupGuess : CircuitMeta := { goldenMeta with guesses := goldenMeta.guesses.push goldenMeta.guesses[0]! }
     (CircuitMeta.serSection dupAddr).toOption.isNone &&
     (CircuitMeta.serSection dupFun).toOption.isNone &&
     (CircuitMeta.serSection dupGroup).toOption.isNone &&
     (CircuitMeta.serSection dupGuess).toOption.isNone)
  itBool "circuit_meta: writer enforces field invariants"
    (let conflictFuel : CircuitMeta := {
       byAddress := #[(repAddr 0x01, { fuelParam := some "n", noFuel := true })]
     }
     let zeroUnroll : CircuitMeta := {
       byAddress := #[(repAddr 0x01, { unroll := some 0 })]
     }
     let zeroLanes : CircuitMeta := {
       byAddress := #[(repAddr 0x01, { lanes := some 0 })]
     }
     let emptyGroup : CircuitMeta := {
       byAddress := #[(repAddr 0x01, { group := some "" })]
     }
     let zeroLimbs : CircuitMeta := {
       byAddress := #[(repAddr 0x01, { repr := some (.limbs 0 64) })]
     }
     let zeroFlat : CircuitMeta := {
       byAddress := #[(repAddr 0x01, { repr := some (.flatArray 0) })]
     }
     [conflictFuel, zeroUnroll, zeroLanes, emptyGroup, zeroLimbs, zeroFlat].all fun cm =>
       (CircuitMeta.serSection cm).toOption.isNone)
  it "circuit_meta: §7 appends cleanly with byte-identical header/Merkle root/§1..§6 prefix" do
    let env := mkSampleEnv ()
    let plainBytes := (serEnv env).toOption.getD ByteArray.empty
    let withMetaBytes := (serEnvWithCircuitMeta env (some goldenMeta)).toOption.getD ByteArray.empty
    let appendedBytes := (appendCircuitMetaSection plainBytes goldenMeta).toOption.getD ByteArray.empty
    expect (!plainBytes.isEmpty &&
      withMetaBytes == appendedBytes &&
      withMetaBytes.size == plainBytes.size + expectedGoldenSectionBytes.size &&
      withMetaBytes.extract 0 plainBytes.size == plainBytes)
  it "circuit_meta: Lean deEnv / deEnvWithCircuitMeta / deEnvVerifiedLazy decode §7" do
    let env := mkSampleEnv ()
    let withMetaBytes := (serEnvWithCircuitMeta env (some goldenMeta)).toOption.getD ByteArray.empty
    let fullDecodeOk :=
      match deEnvWithCircuitMeta withMetaBytes, deEnv withMetaBytes, deEnvVerifiedLazy withMetaBytes with
      | .ok (e1, some cm1), .ok e2, .ok parts =>
        cm1 == goldenMeta &&
        parts.circuitMeta == some goldenMeta &&
        e1.merkleRoot == env.merkleRoot &&
        e2.merkleRoot == env.merkleRoot &&
        parts.env.merkleRoot == env.merkleRoot
      | _, _, _ => false
    expect fullDecodeOk
  it "circuit_meta: legacy .ixe without §7 decodes to none" do
    let env := mkSampleEnv ()
    let plainBytes := (serEnv env).toOption.getD ByteArray.empty
    let legacyDecodeNone :=
      match deEnvWithCircuitMeta plainBytes, deEnvVerifiedLazy plainBytes with
      | .ok (e1, none), .ok parts =>
        parts.circuitMeta.isNone && e1.merkleRoot == env.merkleRoot
      | _, _ => false
    expect legacyDecodeNone
  it "circuit_meta: Rust rsDeEnv / deEnvAnon / rsDeEnvAnon accept .ixe with §7" do
    let env := mkSampleEnv ()
    let withMetaBytes := (serEnvWithCircuitMeta env (some goldenMeta)).toOption.getD ByteArray.empty
    let rustReadersOk :=
      match rsDeEnv withMetaBytes, deEnvAnon withMetaBytes, rsDeEnvAnon withMetaBytes with
      | .ok eFull, .ok eLazy, .ok eAnon =>
        eFull.merkleRoot == env.merkleRoot &&
        eLazy.merkleRoot == env.merkleRoot &&
        eAnon.merkleRoot == env.merkleRoot
      | _, _, _ => false
    expect rustReadersOk
  it "circuit_meta: Lean+Rust reject bad version in §7" do
    let plainBytes := (serEnv (mkSampleEnv ())).toOption.getD ByteArray.empty
    expect (allFullReadersReject (plainBytes ++ patchByte expectedGoldenSectionBytes 4 2))
  it "circuit_meta: Lean+Rust reject reserved header flag in §7" do
    let plainBytes := (serEnv (mkSampleEnv ())).toOption.getD ByteArray.empty
    expect (allFullReadersReject (plainBytes ++ patchByte expectedGoldenSectionBytes 5 0x20))
  it "circuit_meta: Lean+Rust reject invalid rangeCheck tag in §7" do
    let plainBytes := (serEnv (mkSampleEnv ())).toOption.getD ByteArray.empty
    expect (allFullReadersReject (plainBytes ++ patchByte expectedGoldenSectionBytes 5 0x03))
  it "circuit_meta: Lean+Rust reject reserved aiurConfig bit in §7" do
    let plainBytes := (serEnv (mkSampleEnv ())).toOption.getD ByteArray.empty
    expect (allFullReadersReject (plainBytes ++ patchByte expectedGoldenSectionBytes 8 0x80))
  it "circuit_meta: Lean+Rust reject reserved budget bit in §7" do
    let plainBytes := (serEnv (mkSampleEnv ())).toOption.getD ByteArray.empty
    expect (allFullReadersReject (plainBytes ++ patchByte expectedGoldenSectionBytes 9 0x20))
  it "circuit_meta: Lean+Rust reject truncated §7 section" do
    let plainBytes := (serEnv (mkSampleEnv ())).toOption.getD ByteArray.empty
    let truncatedSec := plainBytes ++ expectedGoldenSectionBytes.extract 0 (expectedGoldenSectionBytes.size - 1)
    expect (allFullReadersReject truncatedSec)
  it "circuit_meta: Lean+Rust reject trailing bytes after §7" do
    let withMetaBytes := (serEnvWithCircuitMeta (mkSampleEnv ()) (some goldenMeta)).toOption.getD ByteArray.empty
    expect (allFullReadersReject (withMetaBytes ++ ByteArray.mk #[0x00]))
  it "circuit_meta: legacy trailing garbage still rejected by Lean+Rust" do
    let plainBytes := (serEnv (mkSampleEnv ())).toOption.getD ByteArray.empty
    expect (allFullReadersReject (plainBytes ++ ByteArray.mk #[0x00]) &&
      allFullReadersReject (plainBytes ++ ByteArray.mk #[0x00, 0x00]))

end Tests.Ix.CircuitMeta
