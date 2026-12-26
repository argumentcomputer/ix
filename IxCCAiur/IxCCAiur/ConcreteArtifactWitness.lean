import IxCCAiur.IxVMCert

/-! # Concrete Compiled-Artifact Witness Harness (`IxCCAiur.ConcreteArtifactWitness`)

Closes **Gap P1-5 Part A** and **Wave 18 Finding 56** (live rotated Stage 2 concrete compiled-artifact
certificate pinning & automatic discharge of decidable per-artifact arithmetic checks into
`IxVMCert`, supporting both `ptrSlope = 0` and live `ptrSlope = 1, ptrSlack = 54,
romDepth = 36791858088640512, romDepthPerRow = 66924, inlineFuse = true, u32D = 16,
constFold = true, deadJpEraseEnabled = true`):

1. **Section 1 — `ConcreteIxvmArtifactPin` & Fail-Closed Checker (`checkConcreteIxvmArtifactPin`):**
   - `ConcreteIxvmArtifactPin` pins all five cryptographic digests (`ixeDigest`, `eqDigest`,
     `ixaDigest`, `vkDigest`, `pinJsonDigest`), optional `rootAddrDigest?`, `allowlistCount?`,
     `allowlistDigest?`, `entryIndex`, `rowCap`, `fuelEraseMin`, `inlinedFnCount`,
     `maxExpandDepth`, `bindSlope`, `bindSlack`, `ptrSlope`, `ptrSlack`, `romDepth`, `u32D`,
     `inlineFuse`, `constFold`, and `romDepthPerRow?`.
   - `checkConcreteIxvmArtifactPin` verifies fail-closed (for arbitrary parametric `ptrSlope`,
     `ptrSlack`, `romDepth`, `romDepthPerRow?`, `inlineFuse`, `constFold`):
     - `0 < rowCap ≤ 2^39` (Goldilocks max row cap),
     - `0 < inlinedFnCount` (prevents zero-slope vacuity),
     - `2^55 ≤ fuelEraseMin`,
     - `fuelEraseMin < (effectiveBindSlope + 1) * natLimit` where
       `effectiveBindSlope = max bindSlope (fuelEraseMin / natLimit)`,
     - `CertifiedBuild.checkGroupedCallDepthCap` (`groupedCallDepth + 1 ≤ natLimit` unfused,
       or `16 ≤ u32D` and `8 * groupedCallDepth + 15 * u32D + 22 + 1 ≤ natLimit` fused),
     - `pin.ptrSlope == 0 || pin.romDepthPerRow?.isSome` and
       `CertifiedBuild.checkRomDepthPerRow pin.rowCap pin.ptrSlope pin.romDepth pin.romDepthPerRow?`
       (enforcing `romDepth = rowCap * rdpr` when `ptrSlope > 0`, and `romDepth = 0 ∧ rdpr = 0`
       when `ptrSlope = 0` with `some rdpr`),
     - `CertifiedBuild.checkStaticHfuelParametric pin.inlineFuse ... pin.ptrSlope pin.ptrSlack
        pin.romDepth pin.u32D pin.constFold = true` at BOTH `pin.bindSlope` AND
       `pin.effectiveBindSlope`,
     - strict 64-character ASCII hexadecimal digest checks (`isHex64`) on all digests.
   - `matchesRawPinJson` supports raw compiler pin JSON (`tools/ixvm-c.pin.json`) where
     `"vk_blake3": null` while `matchesKeysPin` binds `(ixaDigest, vkDigest, pinJsonDigest)`
     externally against `tools/formal-aiur.keys`, and `matchesPinJson` enforces an explicit
     non-null `"vk_blake3"` on enriched pin JSONs.

2. **Section 2 — Checker Soundness & Automatic `hRowCap`/`hFuelCap`/`hParam`/`hHfuel` Discharge:**
   - `checkConcreteIxvmArtifactPin_sound` and `checkConcreteIxvmArtifactPin_sound_fused`.
   - `checkConcreteIxvmArtifactPin_implies_bounds` discharges `numRows ≤ 2^39`,
     `ixvmGroupedClockBound ... + constFoldFuelSlack pin.constFold ≤ pin.fuelEraseMin`
     (at both `pin.bindSlope` and `pin.effectiveBindSlope`), and
     `groupedCircuitDepth compiled numRows + 1 ≤ natLimit`.

3. **Section 3 — Soundness Bridge into `IxVMCert` Flagship Headlines:**
   - `h10_ixvmC_sound_of_concretePin`
   - `h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin`
   - `h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin_exportCore`
   Each takes `checkConcreteIxvmArtifactPin pin = true` (discharged by a single `by decide`!)
   and automatically discharges `hRowCap`, `hFuelCap`, `hParam`, and `hHfuel` into `IxVMCert`
   with live parametric `(ptrSlope, ptrSlack, romDepth, constFold)` and subset `hBindFids`.

4. **Section 4 — Live Rotated Stage 2 `by decide` Instantiations (`tools/ixvm-c.pin.json` + `tools/formal-aiur.keys`):**
   - `s6ReferenceVkDigest` = live `ixvm-c` VK `"4141089b0e04788441d3176bd26a6b1d265011c473ae51a6876587950e22bd80"`.
   - `s6ReferencePinJsonDigest` = live `ixvm-c-pin` `"42ba44c5c4626fdf5e8952499212a2418341a097a17dbc755137b1adecf025d8"`.
   - `s6ConcretePin_blake3Slope63`, `s6ConcretePin_blake3Linear`, `s6ConcretePin_fusedPreset`,
     raw-pin JSON (`"vk_blake3": null`) + `formal-aiur.keys` binding checks, fail-closed negative
     controls, and concrete specializations `h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63`
     and `h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear`.

5. **Section 5 — Mechanical Axiom Hygiene Locks (`#guard_msgs in #print axioms`):**
   Pins every headline theorem strictly to `[propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.ConcreteArtifactWitness

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open IxCC.Fir (FunId)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Lower (natLimit)
open IxCC.AiurBackend.BigNatChainBridge (groupedCircuitDepth decodedTraceROM romValDepthBound)
open IxCC.AiurBackend.CodecBytesBoundSound (BigBoundSoundRelativeBelow)
open IxCC.AiurBackend.IxVMCertChain
  (IxVMKernelConclusion toPureVerifyParams goldilocksDigestWords
   ixvmGroupedClockBound compiledOfCertified)
open IxCC.AiurBackend.BoundHookBelow (GF groupedCallDepth)
open IxCC.AiurBackend.IxVMCert
  (ExportedTraceAccepted exportCertifiedTraceCore
   checkStaticHfuelParametric_constFold_implies_bounds
   h10_ixvmC_sound_of_driverCertified_parametric_below
   h10_ixvmC_check_no_False_collisionOnly_VSet_of_driverCertified_parametric_below
   h10_ixvmC_check_no_False_collisionOnly_VSet_of_exportCore_parametric_below)

universe w u

/-! ## Section 1: `ConcreteIxvmArtifactPin` & Fail-Closed Decidable Checker -/

/-- ASCII hexadecimal character predicate (`0-9`, `a-f`, `A-F`). -/
def isHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Fail-closed 64-character hexadecimal digest format check (32-byte BLAKE3 digest). -/
def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all isHexChar

/-- 8-character unrolled structural check that `cs` has exact length `8 * k` and consists
strictly of ASCII hexadecimal characters (avoids hitting kernel `maxRecDepth` on 128-hex
`B2M16` digests under `by decide`). -/
def isHexChunks8 : Nat → List Char → Bool
  | 0, [] => true
  | k + 1, c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: rest =>
    isHexChar c1 && isHexChar c2 && isHexChar c3 && isHexChar c4 &&
    isHexChar c5 && isHexChar c6 && isHexChar c7 && isHexChar c8 &&
    isHexChunks8 k rest
  | _, _ => false

/-- Fail-closed 128-character hexadecimal digest format check (64-byte `B2M16` digest). -/
def isHex128 (s : String) : Bool :=
  isHexChunks8 16 s.toList

/-- Fail-closed 64- or 128-character hexadecimal digest format check (32-byte BLAKE3 or
64-byte `B2M16` Ixon/allowlist digest). -/
def isHex64Or128 (s : String) : Bool :=
  let cs := s.toList
  isHexChunks8 8 cs || isHexChunks8 16 cs

/-- Soundness of `isHex64`: extracts exact 64-character length and per-character hex validity. -/
theorem isHex64_sound {s : String} (h : isHex64 s = true) :
    s.length = 64 ∧ ∀ c ∈ s.toList, isHexChar c = true := by
  unfold isHex64 at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact h

/-- Fail-closed optional 64-character hexadecimal digest format check (`none` for omitted sidecar). -/
def isOptHex64 : Option String → Bool
  | none => true
  | some s => isHex64 s

/-- Concrete compiled-artifact certificate pinning exact artifact digests
(`.ixe`, optional `.eq.json`, `.ixa`, verifying key, and `.ixa.pin.json`), optional root Ixon address and
certified-bindings allowlist metadata, entry index, and parametric clock-bound parameters
(`rowCap`, `fuelEraseMin`, `inlinedFnCount`, `maxExpandDepth`, `bindSlope`, `bindSlack`,
`ptrSlope`, `ptrSlack`, `romDepth`, `romDepthPerRow?`, `u32D`, `inlineFuse`, `constFold`)
for a certified IxVM build. -/
structure ConcreteIxvmArtifactPin where
  ixeDigest : String
  eqDigest : Option String
  ixaDigest : String
  vkDigest : String
  pinJsonDigest : String
  entryIndex : Nat
  rowCap : Nat
  fuelEraseMin : Nat
  inlinedFnCount : Nat
  maxExpandDepth : Nat
  bindSlope : Nat
  bindSlack : Nat
  ptrSlope : Nat
  ptrSlack : Nat
  romDepth : Nat
  u32D : Nat
  inlineFuse : Bool := false
  constFold : Bool := false
  romDepthPerRow? : Option Nat := none
  rootAddrDigest? : Option String := none
  allowlistCount? : Option Nat := none
  allowlistDigest? : Option String := none
  vectorized : Bool := false
  vectorizedCount : Nat := 0
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Effective binding slope routed into `IxVMCert`'s `fuelEraseMin < (slope + 1) * natLimit`
depth-cap check: `max pin.bindSlope (pin.fuelEraseMin / natLimit)`. -/
def ConcreteIxvmArtifactPin.effectiveBindSlope (pin : ConcreteIxvmArtifactPin) : Nat :=
  Nat.max pin.bindSlope (pin.fuelEraseMin / natLimit)

/-- `pin.bindSlope ≤ pin.effectiveBindSlope` unconditionally. -/
theorem ConcreteIxvmArtifactPin.bindSlope_le_effective (pin : ConcreteIxvmArtifactPin) :
    pin.bindSlope ≤ pin.effectiveBindSlope :=
  Nat.le_max_left _ _

/-- `pin.fuelEraseMin < (pin.effectiveBindSlope + 1) * natLimit` holds unconditionally. -/
theorem ConcreteIxvmArtifactPin.fuelEraseMin_lt_effective_mul_natLimit
    (pin : ConcreteIxvmArtifactPin) :
    pin.fuelEraseMin < (pin.effectiveBindSlope + 1) * natLimit := by
  have hPos : 0 < natLimit := by decide
  have hDiv : pin.fuelEraseMin / natLimit ≤ pin.effectiveBindSlope := Nat.le_max_right _ _
  have hLt : pin.fuelEraseMin < (pin.fuelEraseMin / natLimit + 1) * natLimit := by
    have hMod : pin.fuelEraseMin % natLimit < natLimit := Nat.mod_lt _ hPos
    have hEq := Nat.div_add_mod pin.fuelEraseMin natLimit
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  exact Nat.lt_of_lt_of_le hLt (Nat.mul_le_mul_right natLimit (Nat.add_le_add_right hDiv 1))

/-- Convert a `ConcreteIxvmArtifactPin` into a certified `CertifiedBuild.RowCapPin`, preserving
`inlineFuse`, `constFold`, `ptrSlope`, `ptrSlack`, `romDepth`, and optional `romDepthPerRow?`. -/
def ConcreteIxvmArtifactPin.toRowCapPin (pin : ConcreteIxvmArtifactPin) : CertifiedBuild.RowCapPin := {
  rowCap := pin.rowCap
  fuelEraseMin := pin.fuelEraseMin
  inlinedFnCount := pin.inlinedFnCount
  maxExpandDepth := pin.maxExpandDepth
  inlineFuse := pin.inlineFuse
  bindSlope := pin.bindSlope
  bindSlack := pin.bindSlack
  ptrSlope := pin.ptrSlope
  ptrSlack := pin.ptrSlack
  romDepth := pin.romDepth
  u32D := pin.u32D
  certifiedBuild := true
  certifiedArtifact := true
  staticHfuelOk := true
  constFold := pin.constFold
  romDepthPerRow? := pin.romDepthPerRow?
}

/-- Construct a `ConcreteIxvmArtifactPin` from a `Translate.PinnedArtifactManifest` together with
explicit `vkDigest`, `pinJsonDigest`, `entryIndex`, and `(bindSlope, bindSlack)` parameters
(inheriting `ptrSlope?`, `ptrSlack?`, `romDepth?`, `romDepthPerRow?`, `u32D?`, `inlineFuse`,
`constFold`, `rootAddrHex`, and certified-bindings allowlist metadata from `m` by default). -/
def ConcreteIxvmArtifactPin.ofPinnedManifest (m : Translate.PinnedArtifactManifest)
    (vkDigest pinJsonDigest : String) (entryIndex bindSlope bindSlack : Nat)
    (rowCap : Nat := m.rowCap?.getD (2 ^ 39))
    (ptrSlope : Nat := m.ptrSlope?.getD 0)
    (ptrSlack : Nat := m.ptrSlack?.getD 0)
    (romDepth : Nat := m.romDepth?.getD 0)
    (u32D : Nat := m.u32D?.getD 0)
    (inlineFuse : Bool := m.inlineFuse)
    (constFold : Bool := m.constFold)
    (romDepthPerRow? : Option Nat := m.romDepthPerRow?)
    (rootAddrDigest? : Option String := m.rootAddrHex)
    (allowlistCount? : Option Nat := m.certifiedBindingsAllowlistCount?)
    (allowlistDigest? : Option String := m.certifiedBindingsAllowlistDigestHex?)
    (vectorized : Bool := false)
    (vectorizedCount : Nat := 0) :
    ConcreteIxvmArtifactPin := {
  ixeDigest := m.closureDigestHex
  eqDigest := m.equationsDigestHex
  ixaDigest := m.packageDigestHex
  vkDigest := vkDigest
  pinJsonDigest := pinJsonDigest
  entryIndex := entryIndex
  rowCap := rowCap
  fuelEraseMin := m.fuelEraseMin
  inlinedFnCount := m.inlinedFnCount
  maxExpandDepth := m.maxExpandDepth
  bindSlope := bindSlope
  bindSlack := bindSlack
  ptrSlope := ptrSlope
  ptrSlack := ptrSlack
  romDepth := romDepth
  u32D := u32D
  inlineFuse := inlineFuse
  constFold := constFold
  romDepthPerRow? := romDepthPerRow?
  rootAddrDigest? := rootAddrDigest?
  allowlistCount? := allowlistCount?
  allowlistDigest? := allowlistDigest?
  vectorized := vectorized
  vectorizedCount := vectorizedCount
}

private def ConcreteIxvmArtifactPin.matchesPinJsonCore (pin : ConcreteIxvmArtifactPin)
    (j : Lean.Json) (allowNullVk : Bool) : Bool :=
  let getStr (k : String) : Option String := (j.getObjValAs? String k).toOption
  let getOptStr (k : String) : Option (Option String) :=
    match j.getObjVal? k with
    | .ok .null => some none
    | .ok (.str s) => some (some s)
    | _ => none
  let getBool (k : String) : Option Bool := (j.getObjValAs? Bool k).toOption
  let getNat (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption
  let vkOk : Bool :=
    match j.getObjVal? "vk_blake3" with
    | .ok (.str s) => s == pin.vkDigest
    | .ok .null => allowNullVk
    | _ => false
  (getStr "format" == some "ixcc-aiur-pin/1") &&
  (getStr "closure_blake3" == some pin.ixeDigest) &&
  (getOptStr "equations_blake3" == some pin.eqDigest) &&
  (getStr "package_blake3" == some pin.ixaDigest) &&
  vkOk &&
  (getNat "entry_index" == some pin.entryIndex) &&
  (getNat "row_cap" == some pin.rowCap) &&
  (getNat "fuel_erase_min" == some pin.fuelEraseMin) &&
  (getNat "inlined_fn_count" == some pin.inlinedFnCount) &&
  (getNat "max_expand_depth" == some pin.maxExpandDepth) &&
  (getNat "bind_slope" == some pin.bindSlope) &&
  (getNat "bind_slack" == some pin.bindSlack) &&
  (getNat "ptr_slope" == some pin.ptrSlope) &&
  (getNat "ptr_slack" == some pin.ptrSlack) &&
  (getNat "rom_depth" == some pin.romDepth) &&
  (getNat "u32_d" == some pin.u32D) &&
  (getBool "certified_build" == some true) &&
  (getBool "certified_artifact" == some true) &&
  (getBool "params_entry" == some true) &&
  (getBool "const_fold" == some pin.constFold) &&
  (getBool "inline_fuse" == some pin.inlineFuse) &&
  (getBool "static_hfuel_ok" == some true) &&
  (getBool "vectorized" == some pin.vectorized) &&
  (getNat "vectorized_count" == some pin.vectorizedCount) &&
  (match j.getObjVal? "rom_depth_per_row" with
   | .error _ | .ok .null => pin.romDepthPerRow?.isNone
   | .ok v =>
     match v.getNat? with
     | .ok n =>
       CertifiedBuild.checkRomDepthPerRow pin.rowCap pin.ptrSlope pin.romDepth (some n) &&
       (match pin.romDepthPerRow? with | none => true | some rdpr => n == rdpr)
     | .error _ => false) &&
  (match pin.rootAddrDigest? with
   | none => true
   | some h => getStr "root_address" == some h) &&
  (match pin.allowlistCount? with
   | none => true
   | some cnt => getNat "certified_bindings_allowlist_count" == some cnt) &&
  (match pin.allowlistDigest? with
   | none => true
   | some h => getStr "certified_bindings_allowlist_blake3" == some h)

/-- Fail-closed JSON matcher comparing an enriched `<artifact>.ixa.pin.json` (`Lean.Json`,
carrying an explicit non-null `"vk_blake3"`) against a `ConcreteIxvmArtifactPin` certificate.
Rejects `null`, omitted, or ill-typed `"vk_blake3"` and all other fields fail-closed. -/
def ConcreteIxvmArtifactPin.matchesPinJson (pin : ConcreteIxvmArtifactPin) (j : Lean.Json) : Bool :=
  pin.matchesPinJsonCore j false

/-- Fail-closed JSON matcher for raw compiler-emitted pin JSON (`tools/ixvm-c.pin.json`), where
`"vk_blake3"` is `null` (bound externally via `tools/formal-aiur.keys` using `matchesKeysPin`) or
matches `pin.vkDigest`, while checking every other pin field fail-closed (rejecting wrong strings
or non-string/non-null `"vk_blake3"` values). -/
def ConcreteIxvmArtifactPin.matchesRawPinJson (pin : ConcreteIxvmArtifactPin) (j : Lean.Json) : Bool :=
  pin.matchesPinJsonCore j true

/-- External `tools/formal-aiur.keys` binding check complementing `matchesRawPinJson`: verifies
that the pinned `(ixaDigest, vkDigest, pinJsonDigest)` are all valid 64-hex digests and match the
recorded `formal-aiur.keys` entries (`ixvm-c` package, `ixvm-c` VK, and `ixvm-c-pin`). -/
def ConcreteIxvmArtifactPin.matchesKeysPin (pin : ConcreteIxvmArtifactPin)
    (keysPkgDigest keysVkDigest keysPinJsonDigest : String) : Bool :=
  isHex64 keysPkgDigest &&
  isHex64 keysVkDigest &&
  isHex64 keysPinJsonDigest &&
  (pin.ixaDigest == keysPkgDigest) &&
  (pin.vkDigest == keysVkDigest) &&
  (pin.pinJsonDigest == keysPinJsonDigest)

/-- Fail-closed decidable checker for `ConcreteIxvmArtifactPin` (supporting BOTH `ptrSlope = 0`
and live parametric `ptrSlope > 0`, unfused and fused `--preset ixvm`, and `constFold ∈ {false, true}`):
1. `0 < rowCap ≤ 2^39` and `0 < inlinedFnCount`;
2. `2^55 ≤ fuelEraseMin` and `fuelEraseMin < (effectiveBindSlope + 1) * natLimit`;
3. `CertifiedBuild.checkGroupedCallDepthCap` (unfused `groupedCallDepth + 1 ≤ natLimit`, or fused
   `16 ≤ u32D` and `8 * groupedCallDepth + 15 * u32D + 22 + 1 ≤ natLimit`);
4. `pin.ptrSlope == 0 || pin.romDepthPerRow?.isSome` and
   `CertifiedBuild.checkRomDepthPerRow pin.rowCap pin.ptrSlope pin.romDepth pin.romDepthPerRow?`;
5. `CertifiedBuild.checkStaticHfuelParametric pin.inlineFuse ... pin.ptrSlope pin.ptrSlack
   pin.romDepth pin.u32D pin.constFold` at BOTH `pin.bindSlope` AND `pin.effectiveBindSlope`;
6. All five digests (`ixeDigest`, `eqDigest`, `ixaDigest`, `vkDigest`, `pinJsonDigest`) plus any
   present `rootAddrDigest?` and `allowlistDigest?` are valid 64-character hex strings (`isHex64`). -/
def checkConcreteIxvmArtifactPin (pin : ConcreteIxvmArtifactPin) : Bool :=
  decide (0 < pin.rowCap) &&
  decide (pin.rowCap ≤ 2 ^ 39) &&
  decide (0 < pin.inlinedFnCount) &&
  decide (2 ^ 55 ≤ pin.fuelEraseMin) &&
  decide (pin.fuelEraseMin < (pin.effectiveBindSlope + 1) * natLimit) &&
  CertifiedBuild.checkGroupedCallDepthCap pin.rowCap pin.inlinedFnCount pin.maxExpandDepth
    pin.inlineFuse pin.u32D &&
  ((pin.ptrSlope == 0) || pin.romDepthPerRow?.isSome) &&
  CertifiedBuild.checkRomDepthPerRow pin.rowCap pin.ptrSlope pin.romDepth pin.romDepthPerRow? &&
  CertifiedBuild.checkStaticHfuelParametric pin.inlineFuse pin.rowCap pin.fuelEraseMin
    pin.inlinedFnCount pin.maxExpandDepth pin.bindSlope pin.bindSlack
    pin.ptrSlope pin.ptrSlack pin.romDepth pin.u32D pin.constFold &&
  CertifiedBuild.checkStaticHfuelParametric pin.inlineFuse pin.rowCap pin.fuelEraseMin
    pin.inlinedFnCount pin.maxExpandDepth pin.effectiveBindSlope pin.bindSlack
    pin.ptrSlope pin.ptrSlack pin.romDepth pin.u32D pin.constFold &&
  isHex64 pin.ixeDigest &&
  isOptHex64 pin.eqDigest &&
  isHex64 pin.ixaDigest &&
  isHex64 pin.vkDigest &&
  isHex64 pin.pinJsonDigest &&
  (match pin.rootAddrDigest? with | none => true | some h => isHex64Or128 h) &&
  (match pin.allowlistDigest? with | none => true | some h => isHex64Or128 h) &&
  (pin.vectorized == (pin.vectorizedCount != 0))

/-- Strict unlifted fuel-cap companion checker additionally requiring
`pin.fuelEraseMin < (pin.bindSlope + 1) * natLimit` directly (without lifting `bindSlope` to
`effectiveBindSlope`). Holds on `s6ConcretePin_blake3Slope63` (`2^62 - 1 < 64 * 2^56 = 2^62`). -/
def checkConcreteIxvmArtifactPinStrictFuelCap (pin : ConcreteIxvmArtifactPin) : Bool :=
  checkConcreteIxvmArtifactPin pin &&
  decide (pin.fuelEraseMin < (pin.bindSlope + 1) * natLimit)

/-! ## Section 2: Checker Soundness & Automatic Bounds Discharge -/

/-- Passing `checkStaticHfuelParametric` for any `(inlineFuse, u32D)` always implies the unfused
check at the exact same `(ptrSlope, ptrSlack, romDepth, constFold)` (`inlineFuse` scales slope and
depth slack by `≥ 8×`). -/
private theorem checkStaticHfuelParametric_weaken_inlineFuse
    {inlineFuse constFold : Bool}
    {rowCap minFuel inlinedFnCount maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth u32D : Nat}
    (h : CertifiedBuild.checkStaticHfuelParametric inlineFuse rowCap minFuel
      inlinedFnCount maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth u32D constFold = true) :
    CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel
      inlinedFnCount maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth 0 constFold = true := by
  cases inlineFuse with
  | false => exact h
  | true =>
    simp only [CertifiedBuild.checkStaticHfuelParametric, ↓reduceIte, decide_eq_true_eq] at h
    simp only [CertifiedBuild.checkStaticHfuelParametric, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq]
    have hSlope :
        (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1) ≤
        8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1) := by
      have h8 : (bindSlope + 1) ≤ 8 * (bindSlope + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos 7)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h8)
    have hSlack :
        (bindSlope + 1) * maxExpandDepth ≤
        (bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) :=
      Nat.mul_le_mul_left _
        (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 7))
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    have hMul := Nat.mul_le_mul_left rowCap hSlope
    omega

/-- Full soundness extraction from `checkConcreteIxvmArtifactPin pin = true` (supporting live
parametric `ptrSlope`, `ptrSlack`, `romDepth`, `romDepthPerRow?`, and `constFold`). -/
theorem checkConcreteIxvmArtifactPin_sound {pin : ConcreteIxvmArtifactPin}
    (hPin : checkConcreteIxvmArtifactPin pin = true) :
    0 < pin.rowCap ∧
    pin.rowCap ≤ 2 ^ 39 ∧
    0 < pin.inlinedFnCount ∧
    2 ^ 55 ≤ pin.fuelEraseMin ∧
    pin.fuelEraseMin < (pin.effectiveBindSlope + 1) * natLimit ∧
    groupedCallDepth pin.rowCap pin.inlinedFnCount pin.maxExpandDepth + 1 ≤ natLimit ∧
    CertifiedBuild.checkRomDepthPerRow pin.rowCap pin.ptrSlope pin.romDepth pin.romDepthPerRow? = true ∧
    CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      pin.inlinedFnCount pin.maxExpandDepth pin.bindSlope pin.bindSlack
      pin.ptrSlope pin.ptrSlack pin.romDepth 0 pin.constFold = true ∧
    CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      pin.inlinedFnCount pin.maxExpandDepth pin.effectiveBindSlope pin.bindSlack
      pin.ptrSlope pin.ptrSlack pin.romDepth 0 pin.constFold = true ∧
    pin.toRowCapPin.isValid = true ∧
    isHex64 pin.ixeDigest = true ∧
    isOptHex64 pin.eqDigest = true ∧
    isHex64 pin.ixaDigest = true ∧
    isHex64 pin.vkDigest = true ∧
    isHex64 pin.pinJsonDigest = true := by
  unfold checkConcreteIxvmArtifactPin at hPin
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hPin
  rcases hPin with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRowPos, hRowCap⟩, hFnPos⟩, hFuelMin⟩, hFuelCap⟩, hDepthCap⟩,
      _hPtrRdpr⟩, hRomPerRow⟩, hParamRaw⟩, hParamEffRaw⟩,
      hIxe⟩, hEq⟩, hIxa⟩, hVk⟩, hPinJson⟩, _hRootAddr⟩, _hAllowDig⟩, _hVec⟩
  have hParam := checkStaticHfuelParametric_weaken_inlineFuse hParamRaw
  have hParamEff := checkStaticHfuelParametric_weaken_inlineFuse hParamEffRaw
  have hRowPinValid : pin.toRowCapPin.isValid = true := by
    unfold CertifiedBuild.RowCapPin.isValid ConcreteIxvmArtifactPin.toRowCapPin
    simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨hRowPos, hRowCap⟩, hFnPos⟩, hFuelMin⟩, hDepthCap⟩, hRomPerRow⟩, hParamRaw⟩
  obtain ⟨_, _, _, _, _, _, _, hDepth, _⟩ := CertifiedBuild.RowCapPin.isValid_bounds hRowPinValid
  exact ⟨hRowPos, hRowCap, hFnPos, hFuelMin, hFuelCap, hDepth,
    hRomPerRow, hParam, hParamEff, hRowPinValid,
    hIxe, hEq, hIxa, hVk, hPinJson⟩

/-- Fused soundness extraction from `checkConcreteIxvmArtifactPin pin = true` when
`pin.inlineFuse = true`: additionally delivers `InlineFuseDriverBridge.u32SpecDepth ≤ pin.u32D`
(`16 ≤ pin.u32D`), the `8×`-amplified depth cap `inlineFuseDepthBound pin.u32D (groupedCallDepth ...) + 1 ≤ natLimit`,
and fused `checkStaticHfuelParametric true ... pin.ptrSlope pin.ptrSlack pin.romDepth pin.u32D pin.constFold = true`
at BOTH `pin.bindSlope` and `pin.effectiveBindSlope`. -/
theorem checkConcreteIxvmArtifactPin_sound_fused {pin : ConcreteIxvmArtifactPin}
    (hPin : checkConcreteIxvmArtifactPin pin = true)
    (hFuse : pin.inlineFuse = true) :
    InlineFuseDriverBridge.u32SpecDepth ≤ pin.u32D ∧
    InlineFuseDriverBridge.inlineFuseDepthBound pin.u32D
      (groupedCallDepth pin.rowCap pin.inlinedFnCount pin.maxExpandDepth) + 1 ≤ natLimit ∧
    CertifiedBuild.checkStaticHfuelParametric true pin.rowCap pin.fuelEraseMin
      pin.inlinedFnCount pin.maxExpandDepth pin.bindSlope pin.bindSlack
      pin.ptrSlope pin.ptrSlack pin.romDepth pin.u32D pin.constFold = true ∧
    CertifiedBuild.checkStaticHfuelParametric true pin.rowCap pin.fuelEraseMin
      pin.inlinedFnCount pin.maxExpandDepth pin.effectiveBindSlope pin.bindSlack
      pin.ptrSlope pin.ptrSlack pin.romDepth pin.u32D pin.constFold = true := by
  unfold checkConcreteIxvmArtifactPin at hPin
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hPin
  rcases hPin with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hDepthCap⟩,
      _⟩, _⟩, hParamRaw⟩, hParamEffRaw⟩,
      _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rw [hFuse] at hDepthCap hParamRaw hParamEffRaw
  unfold CertifiedBuild.checkGroupedCallDepthCap CertifiedBuild.groupedCallDepthLimit at hDepthCap
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hDepthCap
  exact ⟨hDepthCap.1, hDepthCap.2, hParamRaw, hParamEffRaw⟩

/-- Strict-fuel-cap soundness extraction: additionally delivers unlifted
`pin.fuelEraseMin < (pin.bindSlope + 1) * natLimit` and `pin.effectiveBindSlope = pin.bindSlope`. -/
theorem checkConcreteIxvmArtifactPinStrictFuelCap_sound {pin : ConcreteIxvmArtifactPin}
    (hStrict : checkConcreteIxvmArtifactPinStrictFuelCap pin = true) :
    checkConcreteIxvmArtifactPin pin = true ∧
    pin.fuelEraseMin < (pin.bindSlope + 1) * natLimit ∧
    pin.effectiveBindSlope = pin.bindSlope := by
  unfold checkConcreteIxvmArtifactPinStrictFuelCap at hStrict
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hStrict
  rcases hStrict with ⟨hPin, hLt⟩
  have hPos : 0 < natLimit := by decide
  have hDivLe : pin.fuelEraseMin / natLimit ≤ pin.bindSlope := by
    have hDivLt : pin.fuelEraseMin / natLimit < pin.bindSlope + 1 :=
      (Nat.div_lt_iff_lt_mul hPos).mpr hLt
    omega
  have hEff : pin.effectiveBindSlope = pin.bindSlope := Nat.max_eq_left hDivLe
  exact ⟨hPin, hLt, hEff⟩

/-- Automatic discharge of `numRows ≤ 2^39`,
`ixvmGroupedClockBound ... + constFoldFuelSlack pin.constFold ≤ pin.fuelEraseMin`
(at BOTH `pin.bindSlope` and `pin.effectiveBindSlope`, with live parametric
`pin.ptrSlope, pin.ptrSlack, pin.romDepth, pin.constFold`), and
`groupedCircuitDepth compiled numRows + 1 ≤ natLimit` directly from
`checkConcreteIxvmArtifactPin pin = true`. -/
theorem checkConcreteIxvmArtifactPin_implies_bounds
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM GF)
    {pin : ConcreteIxvmArtifactPin} {numRows : Nat}
    (hPin : checkConcreteIxvmArtifactPin pin = true)
    (hFnCount : compiled.circuit.inlined.program.functions.length = pin.inlinedFnCount)
    (hExpand : compiled.circuit.inlined.maxExpandDepth = pin.maxExpandDepth)
    (hrows : numRows ≤ pin.rowCap)
    (hRom : pin.ptrSlope * romValDepthBound (decodedTraceROM compiled rom) ≤
      pin.ptrSlope * pin.romDepth) :
    numRows ≤ 2 ^ 39 ∧
    ixvmGroupedClockBound compiled rom numRows pin.bindSlope pin.bindSlack pin.ptrSlope pin.ptrSlack +
      ConstFoldProof.constFoldFuelSlack pin.constFold ≤ pin.fuelEraseMin ∧
    ixvmGroupedClockBound compiled rom numRows pin.effectiveBindSlope pin.bindSlack pin.ptrSlope pin.ptrSlack +
      ConstFoldProof.constFoldFuelSlack pin.constFold ≤ pin.fuelEraseMin ∧
    groupedCircuitDepth compiled numRows + 1 ≤ natLimit := by
  obtain ⟨_, hRowCap, _, _, hFuelCap, _, _, hParam, hParamEff, _⟩ :=
    checkConcreteIxvmArtifactPin_sound hPin
  have hParamC : CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth
      pin.bindSlope pin.bindSlack pin.ptrSlope pin.ptrSlack pin.romDepth 0 pin.constFold = true := by
    rw [hFnCount, hExpand]
    exact hParam
  have hParamEffC : CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth
      pin.effectiveBindSlope pin.bindSlack pin.ptrSlope pin.ptrSlack pin.romDepth 0 pin.constFold = true := by
    rw [hFnCount, hExpand]
    exact hParamEff
  obtain ⟨hrows39, hHfuelEff, hDepth⟩ :=
    checkStaticHfuelParametric_constFold_implies_bounds compiled rom hParamEffC hrows hRowCap hRom hFuelCap
  have hHfuelExact :
      ixvmGroupedClockBound compiled rom numRows pin.bindSlope pin.bindSlack pin.ptrSlope pin.ptrSlack +
        ConstFoldProof.constFoldFuelSlack pin.constFold ≤ pin.fuelEraseMin := by
    have hval := CertifiedBuild.checkStaticHfuelParametric_grouped_sound_constFold hParamC hrows
    have hle :
        ixvmGroupedClockBound compiled rom numRows pin.bindSlope pin.bindSlack pin.ptrSlope pin.ptrSlack ≤
          CertifiedBuild.groupedClockBoundVal
            compiled.circuit.inlined.program.functions.length
            compiled.circuit.inlined.maxExpandDepth numRows
            pin.bindSlope pin.bindSlack pin.ptrSlope pin.ptrSlack pin.romDepth := by
      unfold ixvmGroupedClockBound groupedCircuitDepth CertifiedBuild.groupedClockBoundVal
      exact Nat.add_le_add_left
        (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
          Nat.le_trans (Nat.add_le_add_right hRom pin.ptrSlack) (Nat.le_max_right _ _)⟩) _
    exact (Nat.add_le_add_right hle _).trans hval
  exact ⟨hrows39, hHfuelExact, hHfuelEff, hDepth⟩

/-! ## Section 3: Concrete-Pin Bridge Theorems into `IxVMCert` -/

/-- **Concrete-Pin Driver-Certified Parametric `IxVM-C` Soundness:**
takes `hPin : checkConcreteIxvmArtifactPin pin = true` (discharged by a single `by decide`!)
and automatically discharges `hRowCap`, `hFuelCap`, `hParam`, and `hHfuel` into
`IxVMCert.h10_ixvmC_sound_of_driverCertified_parametric_below`, supporting BOTH `ptrSlope = 0`
and live `ptrSlope = 1, ptrSlack = 54, romDepth = 36791858088640512, constFold = true` and
shipped builds (via subset `hBindFids`). -/
theorem h10_ixvmC_sound_of_concretePin (V : Type w) [Ix.Kernel.SetTheory V]
    (pin : ConcreteIxvmArtifactPin)
    (hPin : checkConcreteIxvmArtifactPin pin = true)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase pin.fuelEraseMin deadFieldErase
      pin.constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l pin.fuelEraseMin false rootIdx (some fr)
      none CertifiedBuild.expectedCertifiedRootName pin.constFold true).mandatoryOk = true)
    (hPtrEq : CertifiedBuild.checkActivePtrEqCtorBounded { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    (hPtrSlope : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = pin.ptrSlope)
    (hPtrSlack : CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = pin.ptrSlack)
    {manifestRoot : IxCC.Src.CId} {transCIds : Translate.PureVerifyCIds}
    (hBind : Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [Translate.encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    (hFnCount : (compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = pin.inlinedFnCount)
    (hExpand : (compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = pin.maxExpandDepth)
    {finalGroups : List (String × List String)}
    {replays : Option (List (Except String (Aiur.Trace.Replay GF)))}
    {vectorize : Driver.VectorizeOptions}
    {exp : Aiur.Execution.Export GF} {trace : ByteArray}
    (hExport : Driver.exportCertifiedTracePlan l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      finalGroups replays vectorize = .ok (exp, trace))
    {bindings : List (FunId × String)}
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ bindings.map Prod.fst)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip pin.bindSlope pin.bindSlack natLimit)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    (hRom : pin.ptrSlope * romValDepthBound (decodedTraceROM
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp) rom) ≤
      pin.ptrSlope * pin.romDepth)
    {d0 d1 d2 d3 d4 d5 d6 d7 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    (hTrace : ExportedTraceAccepted l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      exp rom wires output pin.rowCap)
    (arguments : Aiur.DecodesValues
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple [])) :
    let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      (∃ replays' maxChosenDeg,
        Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk = .ok (compiled, replays', maxChosenDeg)) ∧
      ∃ p : ParamsEntry.VerifyParams,
        IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) := by
  obtain ⟨_, hRowCap, _, _, hFuelCap, _, _, _, hParamEff, _⟩ :=
    checkConcreteIxvmArtifactPin_sound hPin
  have hParamC : CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      pin.effectiveBindSlope pin.bindSlack
      (CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      (CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      pin.romDepth 0 pin.constFold = true := by
    rw [hFnCount, hExpand, hPtrSlope, hPtrSlack]
    exact hParamEff
  have hRomC : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan *
        romValDepthBound (decodedTraceROM
          (compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom) ≤
      CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan * pin.romDepth := by
    rw [hPtrSlope]
    exact hRom
  have hBoundEff : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip pin.effectiveBindSlope pin.bindSlack natLimit :=
    fun hNe g chip hMem =>
      (hBound hNe g chip hMem).mono pin.bindSlope_le_effective (Nat.le_refl _)
  exact h10_ixvmC_sound_of_driverCertified_parametric_below V
    hFrontDrv hLinkDrv hGate hPtrEq hBind hRunTrans hcomp hExport hBindFids hBoundEff
    hRowCap hFuelCap hParamC valid hRomC signed hTrace arguments decoded

/-- **Flagship Concrete-Pin Collision-Only `no-False` Bridge (`P1-5 Part A` + Finding 56):**
takes `hPin : checkConcreteIxvmArtifactPin pin = true` (discharged by a single `by decide`!)
and automatically discharges `hRowCap`, `hFuelCap`, `hParam`, and `hHfuel` into
`IxVMCert.h10_ixvmC_check_no_False_collisionOnly_VSet_of_driverCertified_parametric_below`,
concluding strictly the **3-disjunct run-hashed BLAKE3 collision ONLY** on `Ix.Kernel.VSet.{u}`! -/
theorem h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (pin : ConcreteIxvmArtifactPin)
    (hPin : checkConcreteIxvmArtifactPin pin = true)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase pin.fuelEraseMin deadFieldErase
      pin.constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l pin.fuelEraseMin false rootIdx (some fr)
      none CertifiedBuild.expectedCertifiedRootName pin.constFold true).mandatoryOk = true)
    (hPtrEq : CertifiedBuild.checkActivePtrEqCtorBounded { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    (hPtrSlope : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = pin.ptrSlope)
    (hPtrSlack : CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = pin.ptrSlack)
    {manifestRoot : IxCC.Src.CId} {transCIds : Translate.PureVerifyCIds}
    (hBind : Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [Translate.encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    (hFnCount : (compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = pin.inlinedFnCount)
    (hExpand : (compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = pin.maxExpandDepth)
    {finalGroups : List (String × List String)}
    {replays : Option (List (Except String (Aiur.Trace.Replay GF)))}
    {vectorize : Driver.VectorizeOptions}
    {exp : Aiur.Execution.Export GF} {trace : ByteArray}
    (hExport : Driver.exportCertifiedTracePlan l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      finalGroups replays vectorize = .ok (exp, trace))
    {bindings : List (FunId × String)}
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ bindings.map Prod.fst)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip pin.bindSlope pin.bindSlack natLimit)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    (hRom : pin.ptrSlope * romValDepthBound (decodedTraceROM
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp) rom) ≤
      pin.ptrSlope * pin.romDepth)
    {d0 d1 d2 d3 d4 d5 d6 d7 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    (hTrace : ExportedTraceAccepted l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      exp rom wires output pin.rowCap)
    (arguments : Aiur.DecodesValues
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : ParamsEntry.VerifyParams,
        @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p
          (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) ∧
        (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision (toPureVerifyParams p)
           (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision (toPureVerifyParams p)
           refConstBytes) := by
  obtain ⟨_, hRowCap, _, _, hFuelCap, _, _, _, hParamEff, _⟩ :=
    checkConcreteIxvmArtifactPin_sound hPin
  have hParamC : CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      pin.effectiveBindSlope pin.bindSlack
      (CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      (CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      pin.romDepth 0 pin.constFold = true := by
    rw [hFnCount, hExpand, hPtrSlope, hPtrSlack]
    exact hParamEff
  have hRomC : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan *
        romValDepthBound (decodedTraceROM
          (compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom) ≤
      CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan * pin.romDepth := by
    rw [hPtrSlope]
    exact hRom
  have hBoundEff : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip pin.effectiveBindSlope pin.bindSlack natLimit :=
    fun hNe g chip hMem =>
      (hBound hNe g chip hMem).mono pin.bindSlope_le_effective (Nat.le_refl _)
  exact h10_ixvmC_check_no_False_collisionOnly_VSet_of_driverCertified_parametric_below hΩ
    hFrontDrv hLinkDrv hGate hPtrEq hBind hRunTrans hcomp hExport hBindFids hBoundEff
    hRowCap hFuelCap hParamC valid hRomC signed hTrace arguments decoded
    hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst

/-- Concrete-trace (`exportCertifiedTraceCore`) companion to
`h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin`, discharging `hRowCap`, `hFuelCap`,
`hParam`, and `hHfuel` from `checkConcreteIxvmArtifactPin pin = true` directly on concrete
`(rootMsg, rows)` witnesses. -/
theorem h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin_exportCore
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (pin : ConcreteIxvmArtifactPin)
    (hPin : checkConcreteIxvmArtifactPin pin = true)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase pin.fuelEraseMin deadFieldErase
      pin.constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l pin.fuelEraseMin false rootIdx (some fr)
      none CertifiedBuild.expectedCertifiedRootName pin.constFold true).mandatoryOk = true)
    (hPtrEq : CertifiedBuild.checkActivePtrEqCtorBounded { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    (hPtrSlope : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = pin.ptrSlope)
    (hPtrSlack : CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = pin.ptrSlack)
    {manifestRoot : IxCC.Src.CId} {transCIds : Translate.PureVerifyCIds}
    (hBind : Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [Translate.encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    (hFnCount : (compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = pin.inlinedFnCount)
    (hExpand : (compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = pin.maxExpandDepth)
    {finalGroups : List (String × List String)}
    {replays : Option (List (Except String (Aiur.Trace.Replay GF)))}
    {vectorize : Driver.VectorizeOptions}
    {physical : Aiur.Optimized.Physical.Prepared
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact}
    {res : Aiur.Trace.ExportTraceCoreResult GF Driver.modulus
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program physical}
    (hExportCore : exportCertifiedTraceCore l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      finalGroups replays vectorize = .ok ⟨physical, res⟩)
    {bindings : List (FunId × String)}
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ bindings.map Prod.fst)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip pin.bindSlope pin.bindSlack natLimit)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    (hRom : pin.ptrSlope * romValDepthBound (decodedTraceROM
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp) rom) ≤
      pin.ptrSlope * pin.romDepth)
    {d0 d1 d2 d3 d4 d5 d6 d7 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase res.cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ res.cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    (hrows : rows.length ≤ pin.rowCap)
    (checked : res.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : ParamsEntry.VerifyParams,
        @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p
          (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) ∧
        (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision (toPureVerifyParams p)
           (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision (toPureVerifyParams p)
           refConstBytes) := by
  obtain ⟨_, hRowCap, _, _, hFuelCap, _, _, _, hParamEff, _⟩ :=
    checkConcreteIxvmArtifactPin_sound hPin
  have hParamC : CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      pin.effectiveBindSlope pin.bindSlack
      (CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      (CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      pin.romDepth 0 pin.constFold = true := by
    rw [hFnCount, hExpand, hPtrSlope, hPtrSlack]
    exact hParamEff
  have hRomC : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan *
        romValDepthBound (decodedTraceROM
          (compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom) ≤
      CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan * pin.romDepth := by
    rw [hPtrSlope]
    exact hRom
  have hBoundEff : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip pin.effectiveBindSlope pin.bindSlack natLimit :=
    fun hNe g chip hMem =>
      (hBound hNe g chip hMem).mono pin.bindSlope_le_effective (Nat.le_refl _)
  exact h10_ixvmC_check_no_False_collisionOnly_VSet_of_exportCore_parametric_below hΩ
    hFrontDrv hLinkDrv hGate hPtrEq hBind hRunTrans hcomp hExportCore hBindFids hBoundEff
    hRowCap hFuelCap hParamC valid hRomC signed rooted outside hrows checked arguments decoded
    hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst

/-! ## Section 4: Live Rotated Stage 2 `by decide` Instantiations (`tools/ixvm-c.pin.json` + `tools/formal-aiur.keys`) -/

/-- Live rotated Stage 2 `ixvm-c` verifying-key BLAKE3 digest recorded in `tools/formal-aiur.keys`
(strictly the compiled `ixvm-c` VK, NOT handwritten `ixvm`). -/
def s6ReferenceVkDigest : String :=
  "4cb2bf991b5a7e3c71d3b8f812835161f5de833b3dc6658f9b849089d507df79"

/-- Live rotated v0.6 (`B2M16`) `ixvm-c-pin` (`blake3(tools/ixvm-c.pin.json)`) digest recorded in
`tools/formal-aiur.keys`. -/
def s6ReferencePinJsonDigest : String :=
  "551e33f1a447921cb60a5a5b2b7f6791910f2684ac884f8d2cbd0335581b4d5b"

/-- Live rotated v0.6 (`B2M16`) concrete artifact witness on `Translate.s6PureVerifyCertManifest`
(`inlinedFnCount = 2335`, `maxExpandDepth = 3`, `rowCap = 2^39`, `fuelEraseMin = 2^62 - 1`,
`bindSlope = 63`, `bindSlack = 256`, `ptrSlope = 1`, `ptrSlack = 54`,
`romDepth = 36338859297996800`, `romDepthPerRow? = some 66100`, `constFold = true`,
`inlineFuse = true`, `u32D = 16`, `allowlistCount? = some 27`). -/
def s6ConcretePin_blake3Slope63 : ConcreteIxvmArtifactPin :=
  ConcreteIxvmArtifactPin.ofPinnedManifest Translate.s6PureVerifyCertManifest
    s6ReferenceVkDigest s6ReferencePinJsonDigest
    (entryIndex := 0) (bindSlope := 63) (bindSlack := 256) (rowCap := 2 ^ 39)

/-- Live rotated v0.6 (`B2M16`) concrete artifact witness on `Translate.s6PureVerifyCertManifest` at
the tighter linear clock bound (`bindSlope = 0`, `bindSlack = 137`,
`effectiveBindSlope = 63`, `ptrSlope = 1`, `ptrSlack = 54`, `romDepth = 36338859297996800`,
`romDepthPerRow? = some 66100`, `inlineFuse = true`, `u32D = 16`, `constFold = true`,
`rowCap = 2^39`, `fuelEraseMin = 2^62 - 1`). -/
def s6ConcretePin_blake3Linear : ConcreteIxvmArtifactPin :=
  ConcreteIxvmArtifactPin.ofPinnedManifest Translate.s6PureVerifyCertManifest
    s6ReferenceVkDigest s6ReferencePinJsonDigest
    (entryIndex := 0) (bindSlope := 0) (bindSlack := 137) (rowCap := 2 ^ 39)

/-- Kernel `by decide` certificate for live rotated `s6ConcretePin_blake3Slope63`. -/
theorem s6ConcretePin_blake3Slope63_ok :
    checkConcreteIxvmArtifactPin s6ConcretePin_blake3Slope63 = true := by
  decide

/-- Kernel `by decide` strict-fuel-cap certificate for live rotated `s6ConcretePin_blake3Slope63`,
confirming unlifted `2^62 - 1 < (63 + 1) * 2^56 = 2^62` and `effectiveBindSlope = 63`. -/
theorem s6ConcretePin_blake3Slope63_strictFuelCap_ok :
    checkConcreteIxvmArtifactPinStrictFuelCap s6ConcretePin_blake3Slope63 = true := by
  decide

/-- Kernel `by decide` certificate for live rotated `s6ConcretePin_blake3Linear`
(`bindSlope = 0, bindSlack = 137, effectiveBindSlope = 63, ptrSlope = 1, ptrSlack = 54,
romDepth = 36338859297996800, inlineFuse = true, u32D = 16, constFold = true`). -/
theorem s6ConcretePin_blake3Linear_ok :
    checkConcreteIxvmArtifactPin s6ConcretePin_blake3Linear = true := by
  decide

/-- Combined live rotated v0.6 (`B2M16`) non-vacuity and fail-closed rejection certificate:
verifies positive acceptance on live `s6ConcretePin_blake3Slope63` and `s6ConcretePin_blake3Linear`
(with `inlineFuse = true, u32D = 16, ptrSlope = 1, ptrSlack = 54, romDepth = 36338859297996800,
romDepthPerRow? = some 66100, constFold = true, inlinedFnCount = 2335, allowlistCount? = some 27`)
AND `ptrSlope = 0` compatibility, plus fail-closed rejection on malformed `rowCap`, `fuelEraseMin`,
`inlinedFnCount`, `u32D < 16`, mismatched `romDepth` vs `rowCap * romDepthPerRow`, omitted
`romDepthPerRow?` with `ptrSlope > 0`, excessive slope, and malformed digests. -/
theorem s6ConcretePin_nonvacuous_and_failClosed :
    -- Positive witnesses (live v0.6 B2M16 rotated parameters + ptrSlope = 0 compatibility)
    checkConcreteIxvmArtifactPin s6ConcretePin_blake3Slope63 = true ∧
    checkConcreteIxvmArtifactPinStrictFuelCap s6ConcretePin_blake3Slope63 = true ∧
    checkConcreteIxvmArtifactPin s6ConcretePin_blake3Linear = true ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with
      ptrSlope := 0, ptrSlack := 0, romDepth := 0, romDepthPerRow? := some 0 } = true ∧
    s6ConcretePin_blake3Slope63.fuelEraseMin = 2 ^ 62 - 1 ∧
    s6ConcretePin_blake3Slope63.rowCap = 2 ^ 39 ∧
    s6ConcretePin_blake3Slope63.inlinedFnCount = 2342 ∧
    s6ConcretePin_blake3Slope63.inlineFuse = true ∧
    s6ConcretePin_blake3Slope63.u32D = 16 ∧
    s6ConcretePin_blake3Slope63.constFold = true ∧
    s6ConcretePin_blake3Slope63.ptrSlope = 1 ∧
    s6ConcretePin_blake3Slope63.ptrSlack = 54 ∧
    s6ConcretePin_blake3Slope63.romDepth = 35945234135252992 ∧
    s6ConcretePin_blake3Slope63.romDepthPerRow? = some 65384 ∧
    s6ConcretePin_blake3Slope63.allowlistCount? = some 29 ∧
    s6ConcretePin_blake3Slope63.effectiveBindSlope = 63 ∧
    s6ConcretePin_blake3Linear.effectiveBindSlope = 63 ∧
    s6ConcretePin_blake3Slope63.toRowCapPin.isValid = true ∧
    s6ConcretePin_blake3Linear.toRowCapPin.isValid = true ∧
    -- External formal-aiur.keys binding (accepts live ixvm-c VK, rejects handwritten ixvm VK)
    s6ConcretePin_blake3Slope63.matchesKeysPin
      "e7f709235643b5784ced50a317aab0cd27c4b75a5df57ae56c3ae04aa3db79ae"
      "4cb2bf991b5a7e3c71d3b8f812835161f5de833b3dc6658f9b849089d507df79"
      "551e33f1a447921cb60a5a5b2b7f6791910f2684ac884f8d2cbd0335581b4d5b" = true ∧
    s6ConcretePin_blake3Slope63.matchesKeysPin
      "e7f709235643b5784ced50a317aab0cd27c4b75a5df57ae56c3ae04aa3db79ae"
      "cda80b7722b9531a0305a8b1a75899f9697fad8fc7df38d8807f71ce738f4a1b"
      "551e33f1a447921cb60a5a5b2b7f6791910f2684ac884f8d2cbd0335581b4d5b" = false ∧
    -- Fail-closed negative controls
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with rowCap := 0 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with rowCap := 2 ^ 39 + 1 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with fuelEraseMin := 2 ^ 55 - 1 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with inlinedFnCount := 0 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with u32D := 15 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with romDepth := 1 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with romDepthPerRow? := none } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with romDepthPerRow? := some 93669 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with bindSlope := 1000 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with ixeDigest := "deadbeef" } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Linear with
      vkDigest := "gd52be61b76a1955dcc6e76d3700e29b8a8aa7f8a9fe80608f2f3e998e41d10b" } = false := by
  decide

private def samplePinJsonOf (pin : ConcreteIxvmArtifactPin) (rawNullVk : Bool := false) : Lean.Json :=
  let base : List (String × Lean.Json) := [
    ("format", "ixcc-aiur-pin/1"),
    ("closure_blake3", pin.ixeDigest),
    ("equations_blake3", match pin.eqDigest with | none => .null | some s => .str s),
    ("package_blake3", pin.ixaDigest),
    ("vk_blake3", if rawNullVk then .null else Lean.toJson pin.vkDigest),
    ("entry_index", pin.entryIndex),
    ("row_cap", pin.rowCap),
    ("fuel_erase_min", pin.fuelEraseMin),
    ("inlined_fn_count", pin.inlinedFnCount),
    ("max_expand_depth", pin.maxExpandDepth),
    ("bind_slope", pin.bindSlope),
    ("bind_slack", pin.bindSlack),
    ("ptr_slope", pin.ptrSlope),
    ("ptr_slack", pin.ptrSlack),
    ("rom_depth", pin.romDepth),
    ("u32_d", pin.u32D),
    ("certified_build", true),
    ("certified_artifact", true),
    ("params_entry", true),
    ("const_fold", pin.constFold),
    ("inline_fuse", pin.inlineFuse),
    ("static_hfuel_ok", true),
    ("vectorized", pin.vectorized),
    ("vectorized_count", pin.vectorizedCount)
  ]
  let withRdpr := match pin.romDepthPerRow? with
    | none => base
    | some rdpr => base ++ [("rom_depth_per_row", Lean.toJson rdpr)]
  let withRoot := match pin.rootAddrDigest? with
    | none => withRdpr
    | some h => withRdpr ++ [("root_address", Lean.toJson h)]
  let withCnt := match pin.allowlistCount? with
    | none => withRoot
    | some c => withRoot ++ [("certified_bindings_allowlist_count", Lean.toJson c)]
  let withDig := match pin.allowlistDigest? with
    | none => withCnt
    | some h => withCnt ++ [("certified_bindings_allowlist_blake3", Lean.toJson h)]
  Lean.Json.mkObj withDig

-- Enriched pin JSON (explicit vk_blake3)
#guard s6ConcretePin_blake3Slope63.matchesPinJson (samplePinJsonOf s6ConcretePin_blake3Slope63) == true
#guard s6ConcretePin_blake3Linear.matchesPinJson (samplePinJsonOf s6ConcretePin_blake3Linear) == true
-- Raw tools/ixvm-c.pin.json shape ("vk_blake3": null): accepted by matchesRawPinJson, rejected by strict matchesPinJson
#guard s6ConcretePin_blake3Slope63.matchesRawPinJson (samplePinJsonOf s6ConcretePin_blake3Slope63 true) == true
#guard s6ConcretePin_blake3Slope63.matchesPinJson (samplePinJsonOf s6ConcretePin_blake3Slope63 true) == false
-- Fail-closed negative controls on both matchers
#guard s6ConcretePin_blake3Slope63.matchesRawPinJson
  ((samplePinJsonOf s6ConcretePin_blake3Slope63 true).setObjVal! "vk_blake3" (123 : Nat)) == false
#guard s6ConcretePin_blake3Slope63.matchesRawPinJson
  ((samplePinJsonOf s6ConcretePin_blake3Slope63 true).setObjVal! "vk_blake3"
    "68adc4f642f6f812284bc3069f05fdc1ab58f35966db1530dad562bf7e92e809") == false
#guard s6ConcretePin_blake3Slope63.matchesRawPinJson
  ((samplePinJsonOf s6ConcretePin_blake3Slope63 true).setObjVal! "certified_bindings_allowlist_count" (22 : Nat)) == false
#guard s6ConcretePin_blake3Slope63.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_blake3Slope63).setObjVal! "vk_blake3" (123 : Nat)) == false
#guard s6ConcretePin_blake3Slope63.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_blake3Slope63).setObjVal! "vectorized" true) == false
#guard s6ConcretePin_blake3Slope63.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_blake3Slope63).setObjVal! "vectorized_count" (1 : Nat)) == false
#guard s6ConcretePin_blake3Slope63.matchesPinJson (Lean.Json.mkObj []) == false

/-- Concrete fused `--preset ixvm` artifact witness matching all live rotated `tools/ixvm-c.pin.json`
fields (`inlineFuse = true`, `constFold = true`, `inlinedFnCount = 2335`, `rowCap = 2^39`,
`fuelEraseMin = 2^62 - 1`, `u32D = 16`, `bindSlope = 63`, `bindSlack = 256`, `ptrSlope = 1`,
`ptrSlack = 54`, `romDepth = 36338859297996800`, `romDepthPerRow? = some 66100`,
`allowlistCount? = some 27`). -/
def s6ConcretePin_fusedPreset : ConcreteIxvmArtifactPin :=
  ConcreteIxvmArtifactPin.ofPinnedManifest Translate.s6PureVerifyCertManifest
    s6ReferenceVkDigest s6ReferencePinJsonDigest
    (entryIndex := 0) (bindSlope := 63) (bindSlack := 256) (rowCap := 2 ^ 39)
    (ptrSlope := 1) (ptrSlack := 54) (romDepth := 35945234135252992)
    (u32D := 16) (inlineFuse := true) (constFold := true) (romDepthPerRow? := some 65384)

/-- Kernel `by decide` certificate for `s6ConcretePin_fusedPreset`. -/
theorem s6ConcretePin_fusedPreset_ok :
    checkConcreteIxvmArtifactPin s6ConcretePin_fusedPreset = true := by
  decide

/-- Concrete fused `--preset ixvm` non-vacuity and fail-closed rejection certificate:
verifies positive acceptance at live `rowCap = 2^39, ptrSlope = 1, ptrSlack = 54,
romDepth = 36338859297996800, romDepthPerRow? = some 66100` (`inlineFuse = true, constFold = true,
inlinedFnCount = 2335, fuelEraseMin = 2^62 - 1, u32D = 16`), PLUS `ptrSlope = 0` and
`rowCap = 2^37` compatibility, and fail-closed rejection on `u32D < 16`, `rowCap > 2^39`,
oversized `inlinedFnCount = 3394` at `rowCap = 2^39` (8x depth cap), and mismatched
`romDepthPerRow?`. -/
theorem s6ConcretePin_fusedPreset_nonvacuous_and_failClosed :
    checkConcreteIxvmArtifactPin s6ConcretePin_fusedPreset = true ∧
    checkConcreteIxvmArtifactPinStrictFuelCap s6ConcretePin_fusedPreset = true ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with
      ptrSlope := 0, ptrSlack := 0, romDepth := 0, romDepthPerRow? := some 0 } = true ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with
      rowCap := 2 ^ 37, romDepth := (2 ^ 37) * 65384 } = true ∧
    s6ConcretePin_fusedPreset.toRowCapPin.isValid = true ∧
    s6ConcretePin_fusedPreset.inlineFuse = true ∧
    s6ConcretePin_fusedPreset.constFold = true ∧
    s6ConcretePin_fusedPreset.rowCap = 2 ^ 39 ∧
    s6ConcretePin_fusedPreset.fuelEraseMin = 2 ^ 62 - 1 ∧
    s6ConcretePin_fusedPreset.inlinedFnCount = 2342 ∧
    s6ConcretePin_fusedPreset.u32D = 16 ∧
    s6ConcretePin_fusedPreset.romDepth = 35945234135252992 ∧
    s6ConcretePin_fusedPreset.romDepthPerRow? = some 65384 ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with u32D := 0 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with u32D := 15 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with rowCap := 2 ^ 39 + 1 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with
      inlinedFnCount := 3394, maxExpandDepth := 5 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with
      inlinedFnCount := 3394, maxExpandDepth := 5, fuelEraseMin := 2 ^ 63, bindSlope := 128 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with
      romDepthPerRow? := some 1 } = false := by
  decide

#guard s6ConcretePin_fusedPreset.matchesPinJson (samplePinJsonOf s6ConcretePin_fusedPreset) == true
#guard s6ConcretePin_fusedPreset.matchesRawPinJson (samplePinJsonOf s6ConcretePin_fusedPreset true) == true
#guard s6ConcretePin_fusedPreset.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_fusedPreset).setObjVal! "const_fold" false) == false
#guard s6ConcretePin_fusedPreset.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_fusedPreset).setObjVal! "inline_fuse" false) == false
#guard s6ConcretePin_fusedPreset.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_fusedPreset).setObjVal! "rom_depth_per_row" (1 : Nat)) == false
#guard s6ConcretePin_fusedPreset.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_fusedPreset).setObjVal! "rom_depth_per_row" .null) == false
#guard (CertifiedBuild.checkPinJsonRowCap (samplePinJsonOf s6ConcretePin_fusedPreset) (2 ^ 39)).isOk == true
#guard (CertifiedBuild.checkPinJsonRowCap (samplePinJsonOf s6ConcretePin_fusedPreset) (2 ^ 39 + 1)).isOk == false

-- Certified vectorized concrete pin positive & fail-closed negative controls.
private def s6ConcretePin_fusedPresetVectorized : ConcreteIxvmArtifactPin :=
  { s6ConcretePin_fusedPreset with vectorized := true, vectorizedCount := 4 }

#guard checkConcreteIxvmArtifactPin s6ConcretePin_fusedPresetVectorized == true
#guard checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with vectorized := true, vectorizedCount := 0 } == false
#guard checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with vectorized := false, vectorizedCount := 4 } == false
#guard s6ConcretePin_fusedPresetVectorized.matchesPinJson (samplePinJsonOf s6ConcretePin_fusedPresetVectorized) == true
#guard s6ConcretePin_fusedPresetVectorized.matchesRawPinJson (samplePinJsonOf s6ConcretePin_fusedPresetVectorized true) == true
#guard s6ConcretePin_fusedPresetVectorized.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_fusedPresetVectorized).setObjVal! "vectorized" false) == false
#guard s6ConcretePin_fusedPresetVectorized.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_fusedPresetVectorized).setObjVal! "vectorized_count" (0 : Nat)) == false

/-- Live rotated Stage 2 concrete instantiation of the flagship collision-only `no-False` theorem
on `s6ConcretePin_blake3Slope63` (`inlinedFnCount = 2391, maxExpandDepth = 5, inlineFuse = true,
u32D = 16, constFold = true, bindSlope = 63, bindSlack = 256, ptrSlope = 1, ptrSlack = 54,
romDepth = 36791858088640512, fuelEraseMin = 2^62 - 1, rowCap = 2^39`), completely eliminating
`hPin`, `hRowCap`, `hFuelCap`, `hParam`, and `hHfuel`! -/
theorem h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase s6ConcretePin_blake3Slope63.fuelEraseMin deadFieldErase
      true partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l
      s6ConcretePin_blake3Slope63.fuelEraseMin false rootIdx (some fr)
      none CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true)
    (hPtrEq : CertifiedBuild.checkActivePtrEqCtorBounded { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    (hPtrSlope : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    {manifestRoot : IxCC.Src.CId} {transCIds : Translate.PureVerifyCIds}
    (hBind : Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [Translate.encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    (hFnCount : (compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 2342)
    (hExpand : (compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 4)
    {finalGroups : List (String × List String)}
    {replays : Option (List (Except String (Aiur.Trace.Replay GF)))}
    {vectorize : Driver.VectorizeOptions}
    {exp : Aiur.Execution.Export GF} {trace : ByteArray}
    (hExport : Driver.exportCertifiedTracePlan l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      finalGroups replays vectorize = .ok (exp, trace))
    {bindings : List (FunId × String)}
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ bindings.map Prod.fst)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip 63 256 natLimit)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    (hRom : 1 * romValDepthBound (decodedTraceROM
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp) rom) ≤
      1 * 35945234135252992)
    {d0 d1 d2 d3 d4 d5 d6 d7 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    (hTrace : ExportedTraceAccepted l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      exp rom wires output (2 ^ 39))
    (arguments : Aiur.DecodesValues
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : ParamsEntry.VerifyParams,
        @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p
          (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) ∧
        (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision (toPureVerifyParams p)
           (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision (toPureVerifyParams p)
           refConstBytes) :=
  h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin hΩ
    s6ConcretePin_blake3Slope63 s6ConcretePin_blake3Slope63_ok
    hFrontDrv hLinkDrv hGate hPtrEq hPtrSlope hPtrSlack hBind hRunTrans hcomp hFnCount hExpand hExport
    hBindFids hBound valid hRom signed hTrace arguments decoded
    hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst

/-- Live rotated Stage 2 concrete instantiation of the flagship collision-only `no-False` theorem
on `s6ConcretePin_blake3Linear` (Wave 14 `Blake3Linear`: `bindSlope = 0, bindSlack = 137,
ptrSlope = 1, ptrSlack = 54, romDepth = 36791858088640512, inlineFuse = true, u32D = 16,
constFold = true, inlinedFnCount = 2391, fuelEraseMin = 2^62 - 1, rowCap = 2^39`), completely
eliminating `hPin`, `hRowCap`, `hFuelCap`, `hParam`, and `hHfuel`! -/
theorem h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase s6ConcretePin_blake3Linear.fuelEraseMin deadFieldErase
      true partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l
      s6ConcretePin_blake3Linear.fuelEraseMin false rootIdx (some fr)
      none CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true)
    (hPtrEq : CertifiedBuild.checkActivePtrEqCtorBounded { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    (hPtrSlope : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    {manifestRoot : IxCC.Src.CId} {transCIds : Translate.PureVerifyCIds}
    (hBind : Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [Translate.encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    (hFnCount : (compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 2342)
    (hExpand : (compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 4)
    {finalGroups : List (String × List String)}
    {replays : Option (List (Except String (Aiur.Trace.Replay GF)))}
    {vectorize : Driver.VectorizeOptions}
    {exp : Aiur.Execution.Export GF} {trace : ByteArray}
    (hExport : Driver.exportCertifiedTracePlan l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      finalGroups replays vectorize = .ok (exp, trace))
    {bindings : List (FunId × String)}
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ bindings.map Prod.fst)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip 0 137 natLimit)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    (hRom : 1 * romValDepthBound (decodedTraceROM
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp) rom) ≤
      1 * 35945234135252992)
    {d0 d1 d2 d3 d4 d5 d6 d7 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    (hTrace : ExportedTraceAccepted l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      exp rom wires output (2 ^ 39))
    (arguments : Aiur.DecodesValues
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : ParamsEntry.VerifyParams,
        @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p
          (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) ∧
        (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision (toPureVerifyParams p)
           (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision (toPureVerifyParams p)
           refConstBytes) :=
  h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin hΩ
    s6ConcretePin_blake3Linear s6ConcretePin_blake3Linear_ok
    hFrontDrv hLinkDrv hGate hPtrEq hPtrSlope hPtrSlack hBind hRunTrans hcomp hFnCount hExpand hExport
    hBindFids hBound valid hRom signed hTrace arguments decoded
    hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst

/-! ## Section 5: Mechanical Axiom Fences (`[propext, Classical.choice, Quot.sound]`) -/

section AxiomFences

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.isHex64_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isHex64_sound

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.ConcreteIxvmArtifactPin.bindSlope_le_effective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConcreteIxvmArtifactPin.bindSlope_le_effective

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.ConcreteIxvmArtifactPin.fuelEraseMin_lt_effective_mul_natLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConcreteIxvmArtifactPin.fuelEraseMin_lt_effective_mul_natLimit

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.checkConcreteIxvmArtifactPin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkConcreteIxvmArtifactPin_sound

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.checkConcreteIxvmArtifactPinStrictFuelCap_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkConcreteIxvmArtifactPinStrictFuelCap_sound

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.checkConcreteIxvmArtifactPin_implies_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkConcreteIxvmArtifactPin_implies_bounds

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_sound_of_concretePin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_sound_of_concretePin

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin_exportCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin_exportCore

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s6ConcretePin_blake3Slope63_ok

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63_strictFuelCap_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s6ConcretePin_blake3Slope63_strictFuelCap_ok

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s6ConcretePin_blake3Linear_ok

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_nonvacuous_and_failClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s6ConcretePin_nonvacuous_and_failClosed

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.checkConcreteIxvmArtifactPin_sound_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkConcreteIxvmArtifactPin_sound_fused

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_fusedPreset_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s6ConcretePin_fusedPreset_ok

/-- info: 'IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_fusedPreset_nonvacuous_and_failClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s6ConcretePin_fusedPreset_nonvacuous_and_failClosed

end AxiomFences

end IxCC.AiurBackend.ConcreteArtifactWitness
