import IxCCAiur.Sq8IxVMCert

/-! # Concrete Compiled-Artifact Witness Harness (`IxCCAiur.Sq8ConcreteArtifactWitness`)

Closes **Gap P1-5 Part A** (concrete compiled-artifact certificate pinning & automatic
discharge of decidable per-artifact arithmetic checks into `Sq8IxVMCert`):

1. **Section 1 — `ConcreteIxvmArtifactPin` & Fail-Closed Checker (`checkConcreteIxvmArtifactPin`):**
   - `ConcreteIxvmArtifactPin` pins all five cryptographic digests (`ixeDigest`, `eqDigest`,
     `ixaDigest`, `vkDigest`, `pinJsonDigest`), `entryIndex`, `rowCap`, `fuelEraseMin`,
     `inlinedFnCount`, `maxExpandDepth`, `bindSlope`, `bindSlack`, `ptrSlope`, `ptrSlack`,
     `romDepth`, and `u32D`.
   - `checkConcreteIxvmArtifactPin` verifies fail-closed:
     - `0 < rowCap ≤ 2^39` (Goldilocks max row cap),
     - `0 < inlinedFnCount` (prevents zero-slope vacuity),
     - `2^55 ≤ fuelEraseMin`,
     - `fuelEraseMin < (effectiveBindSlope + 1) * natLimit` where
       `effectiveBindSlope = max bindSlope (fuelEraseMin / natLimit)` (matching
       `pin.fuelEraseMin < (pin.bindSlope + 1) * natLimit` verbatim whenever
       `fuelEraseMin / natLimit ≤ bindSlope`, e.g. `bindSlope = 63, fuelEraseMin = 2^61`,
       and lifting cleanly via `BigBoundSoundRelativeBelow.mono` when `bindSlope < 32`,
       e.g. Wave 14 `Blake3Linear`'s `bindSlope = 0, bindSlack = 137, fuelEraseMin = 2^61`),
     - `groupedCallDepth rowCap inlinedFnCount maxExpandDepth + 1 ≤ natLimit` (`= 2^56`),
     - `ptrSlope = 0`, `ptrSlack = 0`, `romDepth = 0`,
     - `CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin inlinedFnCount
        maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth u32D = true`
       AND at `effectiveBindSlope`,
     - all five digests are strict 64-character ASCII hexadecimal strings (`isHex64`).
   - `checkConcreteIxvmArtifactPinStrictFuelCap` additionally verifies the unlifted strict
     headroom inequality `fuelEraseMin < (bindSlope + 1) * natLimit` directly.
   - `ConcreteIxvmArtifactPin.toRowCapPin` and `ConcreteIxvmArtifactPin.matchesPinJson` connect
     to `CertifiedBuild.RowCapPin` and `<artifact>.ixa.pin.json` (`format = "ixcc-aiur-pin/1"`).

2. **Section 2 — Checker Soundness & Automatic `hRowCap`/`hFuelCap`/`hParam`/`hHfuel` Discharge:**
   - `checkConcreteIxvmArtifactPin_sound` extracts every verified invariant from
     `checkConcreteIxvmArtifactPin pin = true`.
   - `checkConcreteIxvmArtifactPin_implies_bounds` discharges `numRows ≤ 2^39`,
     `ixvmGroupedClockBound ... ≤ pin.fuelEraseMin` (at both `pin.bindSlope` and
     `pin.effectiveBindSlope`), and `groupedCircuitDepth compiled numRows + 1 ≤ natLimit`.

3. **Section 3 — Soundness Bridge into `Sq8IxVMCert` Flagship Headlines:**
   - `h10_ixvmC_sound_of_concretePin`
   - `h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin`
   - `h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin_exportCore`
   Each takes `checkConcreteIxvmArtifactPin pin = true` (discharged by a single `by decide`!)
   and automatically discharges `hRowCap`, `hFuelCap`, `hParam`, and `hHfuel` into
   `Sq8IxVMCert` with zero extra axioms.

4. **Section 4 — Concrete `by decide` Instantiations on `Translate.s6PureVerifyCertManifest`:**
   - `s6ConcretePin_blake3Slope63` (`bindSlope = 63, bindSlack = 256, fuelEraseMin = 2^61,
     rowCap = 2^39`) and `s6ConcretePin_blake3Linear` (Wave 14 `Blake3Linear`:
     `bindSlope = 0, bindSlack = 137, fuelEraseMin = 2^61, rowCap = 2^39`), both discharged
     by `by decide`, together with fail-closed negative witness theorems and direct concrete
     specializations `h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63` and
     `h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear` eliminating all four
     symbolic arithmetic hypotheses (`hRowCap`, `hFuelCap`, `hParam`, `hHfuel`).

5. **Section 5 — Mechanical Axiom Hygiene Locks (`#guard_msgs in #print axioms`):**
   Pins every headline theorem strictly to `[propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Sq8ConcreteArtifactWitness

open IxCC.Fir (FunId)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Lower (natLimit)
open IxCC.AiurBackend.BigNatChainBridge (groupedCircuitDepth)
open IxCC.AiurBackend.CodecBytesBoundSound (BigBoundSoundRelativeBelow)
open IxCC.AiurBackend.IxVMCertChain
  (IxVMKernelConclusion toPureVerifyParams goldilocksDigestWords
   ixvmGroupedClockBound compiledOfCertified)
open IxCC.AiurBackend.Sq5BoundHookBelow (GF groupedCallDepth)
open IxCC.AiurBackend.Sq8IxVMCert
  (ExportedTraceAccepted exportCertifiedTraceCore
   checkStaticHfuelParametric_ptrZero_implies_bounds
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

/-- Soundness of `isHex64`: extracts exact 64-character length and per-character hex validity. -/
theorem isHex64_sound {s : String} (h : isHex64 s = true) :
    s.length = 64 ∧ ∀ c ∈ s.toList, isHexChar c = true := by
  unfold isHex64 at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact h

/-- Concrete compiled-artifact certificate pinning exact artifact digests
(`.ixe`, `.eq.json`, `.ixa`, verifying key, and `.ixa.pin.json`), entry index, and
`S8-04` parametric clock-bound parameters for a certified IxVM build. -/
structure ConcreteIxvmArtifactPin where
  ixeDigest : String
  eqDigest : String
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
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Effective binding slope routed into `Sq8IxVMCert`'s `fuelEraseMin < (slope + 1) * natLimit`
depth-cap check: `max pin.bindSlope (pin.fuelEraseMin / natLimit)`.

- Whenever `pin.fuelEraseMin < (pin.bindSlope + 1) * natLimit` already holds (e.g.
  `bindSlope = 63, fuelEraseMin = 2^61` since `2^61 / 2^56 = 32 ≤ 63`),
  `pin.effectiveBindSlope = pin.bindSlope` identically.
- When `pin.bindSlope < pin.fuelEraseMin / natLimit` (e.g. Wave 14 `Blake3Linear`'s
  `bindSlope = 0, bindSlack = 137` at `fuelEraseMin = 2^61`, where `effectiveBindSlope = 32`),
  `BigBoundSoundRelativeBelow.mono` soundly lifts `hBound` from `pin.bindSlope` to
  `pin.effectiveBindSlope`, discharging `hFuelCap` without modifying `Sq8IxVMCert.lean`. -/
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
`inlineFuse`, `constFold`, and optional `romDepthPerRow?`. -/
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
explicit `vkDigest`, `pinJsonDigest`, `entryIndex`, and `(bindSlope, bindSlack)` parameters. -/
def ConcreteIxvmArtifactPin.ofPinnedManifest (m : Translate.PinnedArtifactManifest)
    (vkDigest pinJsonDigest : String) (entryIndex bindSlope bindSlack : Nat)
    (rowCap : Nat := m.rowCap?.getD (2 ^ 39))
    (ptrSlope ptrSlack romDepth u32D : Nat := 0)
    (inlineFuse : Bool := m.inlineFuse)
    (constFold : Bool := m.constFold)
    (romDepthPerRow? : Option Nat := none) : ConcreteIxvmArtifactPin := {
  ixeDigest := m.closureDigestHex
  eqDigest := m.equationsDigestHex.getD ""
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
}

/-- Fail-closed JSON matcher comparing a parsed `<artifact>.ixa.pin.json` (`Lean.Json`) against
a `ConcreteIxvmArtifactPin` certificate. Requires exact string digests (`closure_blake3`,
`equations_blake3`, `package_blake3`, `vk_blake3`), exact `S8-04` arithmetic parameters,
exact `const_fold` and `inline_fuse` flags, optional `rom_depth_per_row` consistency, certified
build flags, and non-vectorized proof-plan flags (`vectorized = false`, `vectorized_count = 0`);
rejects omitted, `null`, or ill-typed fields fail-closed. -/
def ConcreteIxvmArtifactPin.matchesPinJson (pin : ConcreteIxvmArtifactPin) (j : Lean.Json) : Bool :=
  let getStr (k : String) : Option String := (j.getObjValAs? String k).toOption
  let getBool (k : String) : Option Bool := (j.getObjValAs? Bool k).toOption
  let getNat (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption
  (getStr "format" == some "ixcc-aiur-pin/1") &&
  (getStr "closure_blake3" == some pin.ixeDigest) &&
  (getStr "equations_blake3" == some pin.eqDigest) &&
  (getStr "package_blake3" == some pin.ixaDigest) &&
  (getStr "vk_blake3" == some pin.vkDigest) &&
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
  (getBool "vectorized" == some false) &&
  (getNat "vectorized_count" == some 0) &&
  (match j.getObjVal? "rom_depth_per_row" with
   | .error _ | .ok .null => pin.romDepthPerRow?.isNone
   | .ok v =>
     match v.getNat? with
     | .ok n =>
       CertifiedBuild.checkRomDepthPerRow pin.rowCap pin.ptrSlope pin.romDepth (some n) &&
       (match pin.romDepthPerRow? with | none => true | some rdpr => n == rdpr)
     | .error _ => false)

/-- Fail-closed decidable checker for `ConcreteIxvmArtifactPin` (both unfused and fused `--preset ixvm`),
verifying:
1. `0 < rowCap ≤ 2^39` and `0 < inlinedFnCount`;
2. `2^55 ≤ fuelEraseMin` and `fuelEraseMin < (effectiveBindSlope + 1) * natLimit`;
3. `CertifiedBuild.checkGroupedCallDepthCap` (unfused `groupedCallDepth + 1 ≤ natLimit`, or fused
   `16 ≤ u32D` and `8 * groupedCallDepth + 15 * u32D + 22 + 1 ≤ natLimit`);
4. `ptrSlope = 0`, `ptrSlack = 0`, `romDepth = 0`, and optional `romDepthPerRow?` consistency;
5. `CertifiedBuild.checkStaticHfuelParametric pin.inlineFuse ... pin.u32D pin.constFold` at BOTH
   `pin.bindSlope` AND `pin.effectiveBindSlope`;
6. All five digests (`ixeDigest`, `eqDigest`, `ixaDigest`, `vkDigest`, `pinJsonDigest`) are
   valid 64-character hexadecimal strings (`isHex64`). -/
def checkConcreteIxvmArtifactPin (pin : ConcreteIxvmArtifactPin) : Bool :=
  decide (0 < pin.rowCap) &&
  decide (pin.rowCap ≤ 2 ^ 39) &&
  decide (0 < pin.inlinedFnCount) &&
  decide (2 ^ 55 ≤ pin.fuelEraseMin) &&
  decide (pin.fuelEraseMin < (pin.effectiveBindSlope + 1) * natLimit) &&
  CertifiedBuild.checkGroupedCallDepthCap pin.rowCap pin.inlinedFnCount pin.maxExpandDepth
    pin.inlineFuse pin.u32D &&
  (pin.ptrSlope == 0) &&
  (pin.ptrSlack == 0) &&
  (pin.romDepth == 0) &&
  CertifiedBuild.checkRomDepthPerRow pin.rowCap pin.ptrSlope pin.romDepth pin.romDepthPerRow? &&
  CertifiedBuild.checkStaticHfuelParametric pin.inlineFuse pin.rowCap pin.fuelEraseMin
    pin.inlinedFnCount pin.maxExpandDepth pin.bindSlope pin.bindSlack
    pin.ptrSlope pin.ptrSlack pin.romDepth pin.u32D pin.constFold &&
  CertifiedBuild.checkStaticHfuelParametric pin.inlineFuse pin.rowCap pin.fuelEraseMin
    pin.inlinedFnCount pin.maxExpandDepth pin.effectiveBindSlope pin.bindSlack
    pin.ptrSlope pin.ptrSlack pin.romDepth pin.u32D pin.constFold &&
  isHex64 pin.ixeDigest &&
  isHex64 pin.eqDigest &&
  isHex64 pin.ixaDigest &&
  isHex64 pin.vkDigest &&
  isHex64 pin.pinJsonDigest

/-- Strict unlifted fuel-cap companion checker additionally requiring
`pin.fuelEraseMin < (pin.bindSlope + 1) * natLimit` directly (without lifting `bindSlope` to
`effectiveBindSlope`). Holds on `s6ConcretePin_blake3Slope63` (`2^61 < 64 * 2^56 = 2^62`). -/
def checkConcreteIxvmArtifactPinStrictFuelCap (pin : ConcreteIxvmArtifactPin) : Bool :=
  checkConcreteIxvmArtifactPin pin &&
  decide (pin.fuelEraseMin < (pin.bindSlope + 1) * natLimit)

/-! ## Section 2: Checker Soundness & Automatic Bounds Discharge -/

/-- Passing `checkStaticHfuelParametric` for any `(inlineFuse, constFold, u32D)` always implies
the weaker unfused `constFold = false` check (`inlineFuse` scales slope/slack by `≥ 8×` and
`constFold` adds `+1024`). -/
private theorem checkStaticHfuelParametric_weaken_inlineFuse_constFold
    {inlineFuse constFold : Bool}
    {rowCap minFuel inlinedFnCount maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth u32D : Nat}
    (h : CertifiedBuild.checkStaticHfuelParametric inlineFuse rowCap minFuel
      inlinedFnCount maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth u32D constFold = true) :
    CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel
      inlinedFnCount maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth 0 false = true := by
  have h1 := CertifiedBuild.checkStaticHfuelParametric_weaken_constFold h
  cases inlineFuse with
  | false => exact h1
  | true =>
    simp only [CertifiedBuild.checkStaticHfuelParametric, ↓reduceIte,
      ConstFoldProof.constFoldFuelSlack, Nat.add_zero, decide_eq_true_eq] at h1
    simp only [CertifiedBuild.checkStaticHfuelParametric, Bool.false_eq_true, ↓reduceIte,
      ConstFoldProof.constFoldFuelSlack, Nat.add_zero, decide_eq_true_eq]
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
    exact Nat.le_trans (Nat.add_le_add hMul (Nat.add_le_add_right hSlack _)) h1

/-- Full soundness extraction from `checkConcreteIxvmArtifactPin pin = true`. -/
theorem checkConcreteIxvmArtifactPin_sound {pin : ConcreteIxvmArtifactPin}
    (hPin : checkConcreteIxvmArtifactPin pin = true) :
    0 < pin.rowCap ∧
    pin.rowCap ≤ 2 ^ 39 ∧
    0 < pin.inlinedFnCount ∧
    2 ^ 55 ≤ pin.fuelEraseMin ∧
    pin.fuelEraseMin < (pin.effectiveBindSlope + 1) * natLimit ∧
    groupedCallDepth pin.rowCap pin.inlinedFnCount pin.maxExpandDepth + 1 ≤ natLimit ∧
    pin.ptrSlope = 0 ∧
    pin.ptrSlack = 0 ∧
    pin.romDepth = 0 ∧
    CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      pin.inlinedFnCount pin.maxExpandDepth pin.bindSlope pin.bindSlack 0 0 0 = true ∧
    CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      pin.inlinedFnCount pin.maxExpandDepth pin.effectiveBindSlope pin.bindSlack 0 0 0 = true ∧
    pin.toRowCapPin.isValid = true ∧
    isHex64 pin.ixeDigest = true ∧
    isHex64 pin.eqDigest = true ∧
    isHex64 pin.ixaDigest = true ∧
    isHex64 pin.vkDigest = true ∧
    isHex64 pin.pinJsonDigest = true := by
  unfold checkConcreteIxvmArtifactPin at hPin
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hPin
  rcases hPin with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRowPos, hRowCap⟩, hFnPos⟩, hFuelMin⟩, hFuelCap⟩, hDepthCap⟩,
      hPtrSlope⟩, hPtrSlack⟩, hRomDepth⟩, hRomPerRow⟩, hParamRaw⟩, hParamEffRaw⟩,
      hIxe⟩, hEq⟩, hIxa⟩, hVk⟩, hPinJson⟩
  have hParam : CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      pin.inlinedFnCount pin.maxExpandDepth pin.bindSlope pin.bindSlack 0 0 0 = true := by
    have hW := checkStaticHfuelParametric_weaken_inlineFuse_constFold hParamRaw
    rw [hPtrSlope, hPtrSlack, hRomDepth] at hW
    exact hW
  have hParamEff : CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      pin.inlinedFnCount pin.maxExpandDepth pin.effectiveBindSlope pin.bindSlack 0 0 0 = true := by
    have hW := checkStaticHfuelParametric_weaken_inlineFuse_constFold hParamEffRaw
    rw [hPtrSlope, hPtrSlack, hRomDepth] at hW
    exact hW
  have hRowPinValid : pin.toRowCapPin.isValid = true := by
    unfold CertifiedBuild.RowCapPin.isValid ConcreteIxvmArtifactPin.toRowCapPin
    simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨hRowPos, hRowCap⟩, hFnPos⟩, hFuelMin⟩, hDepthCap⟩, hRomPerRow⟩, hParamRaw⟩
  obtain ⟨_, _, _, _, _, _, _, hDepth, _⟩ := CertifiedBuild.RowCapPin.isValid_bounds hRowPinValid
  exact ⟨hRowPos, hRowCap, hFnPos, hFuelMin, hFuelCap, hDepth,
    hPtrSlope, hPtrSlack, hRomDepth, hParam, hParamEff, hRowPinValid,
    hIxe, hEq, hIxa, hVk, hPinJson⟩

/-- Fused soundness extraction from `checkConcreteIxvmArtifactPin pin = true` when
`pin.inlineFuse = true`: additionally delivers `InlineFuseDriverBridge.u32SpecDepth ≤ pin.u32D`
(`16 ≤ pin.u32D`), the `8×`-amplified depth cap `inlineFuseDepthBound pin.u32D (groupedCallDepth ...) + 1 ≤ natLimit`,
and fused `checkStaticHfuelParametric true ... pin.u32D pin.constFold = true` at BOTH
`pin.bindSlope` and `pin.effectiveBindSlope`. -/
theorem checkConcreteIxvmArtifactPin_sound_fused {pin : ConcreteIxvmArtifactPin}
    (hPin : checkConcreteIxvmArtifactPin pin = true)
    (hFuse : pin.inlineFuse = true) :
    InlineFuseDriverBridge.u32SpecDepth ≤ pin.u32D ∧
    InlineFuseDriverBridge.inlineFuseDepthBound pin.u32D
      (groupedCallDepth pin.rowCap pin.inlinedFnCount pin.maxExpandDepth) + 1 ≤ natLimit ∧
    CertifiedBuild.checkStaticHfuelParametric true pin.rowCap pin.fuelEraseMin
      pin.inlinedFnCount pin.maxExpandDepth pin.bindSlope pin.bindSlack
      0 0 0 pin.u32D pin.constFold = true ∧
    CertifiedBuild.checkStaticHfuelParametric true pin.rowCap pin.fuelEraseMin
      pin.inlinedFnCount pin.maxExpandDepth pin.effectiveBindSlope pin.bindSlack
      0 0 0 pin.u32D pin.constFold = true := by
  unfold checkConcreteIxvmArtifactPin at hPin
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hPin
  rcases hPin with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hDepthCap⟩,
      hPtrSlope⟩, hPtrSlack⟩, hRomDepth⟩, _⟩, hParamRaw⟩, hParamEffRaw⟩,
      _⟩, _⟩, _⟩, _⟩, _⟩
  rw [hFuse] at hDepthCap hParamRaw hParamEffRaw
  unfold CertifiedBuild.checkGroupedCallDepthCap CertifiedBuild.groupedCallDepthLimit at hDepthCap
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hDepthCap
  rw [hPtrSlope, hPtrSlack, hRomDepth] at hParamRaw hParamEffRaw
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

/-- Automatic discharge of `numRows ≤ 2^39`, `ixvmGroupedClockBound ≤ pin.fuelEraseMin`
(at BOTH `pin.bindSlope` and `pin.effectiveBindSlope`), and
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
    (hrows : numRows ≤ pin.rowCap) :
    numRows ≤ 2 ^ 39 ∧
    ixvmGroupedClockBound compiled rom numRows pin.bindSlope pin.bindSlack 0 0 ≤ pin.fuelEraseMin ∧
    ixvmGroupedClockBound compiled rom numRows pin.effectiveBindSlope pin.bindSlack 0 0 ≤ pin.fuelEraseMin ∧
    groupedCircuitDepth compiled numRows + 1 ≤ natLimit := by
  obtain ⟨_, hRowCap, _, _, hFuelCap, _, _, _, _, hParam, hParamEff, _⟩ :=
    checkConcreteIxvmArtifactPin_sound hPin
  have hParamC : CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth
      pin.bindSlope pin.bindSlack 0 0 0 = true := by
    rw [hFnCount, hExpand]
    exact hParam
  have hParamEffC : CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth
      pin.effectiveBindSlope pin.bindSlack 0 0 0 = true := by
    rw [hFnCount, hExpand]
    exact hParamEff
  obtain ⟨hrows39, hHfuelEff, hDepth⟩ :=
    checkStaticHfuelParametric_ptrZero_implies_bounds compiled rom hParamEffC hrows hRowCap hFuelCap
  have hHfuelExact :
      ixvmGroupedClockBound compiled rom numRows pin.bindSlope pin.bindSlack 0 0 ≤ pin.fuelEraseMin := by
    rw [Sq8IxVMCert.ixvmGroupedClockBound_ptrZero_eq]
    exact CertifiedBuild.checkStaticHfuelParametric_grouped_sound hParamC hrows
  exact ⟨hrows39, hHfuelExact, hHfuelEff, hDepth⟩

/-! ## Section 3: Concrete-Pin Bridge Theorems into `Sq8IxVMCert` -/

/-- **Concrete-Pin Driver-Certified Parametric `IxVM-C` Soundness:**
takes `hPin : checkConcreteIxvmArtifactPin pin = true` (discharged by a single `by decide`!)
and automatically discharges `hRowCap`, `hFuelCap`, `hParam`, and `hHfuel` into
`Sq8IxVMCert.h10_ixvmC_sound_of_driverCertified_parametric_below`. -/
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
      false partialEvalTargeted true true = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l pin.fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    (hPtrZero : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = 0)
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
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip pin.bindSlope pin.bindSlack natLimit)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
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
  obtain ⟨_, hRowCap, _, _, hFuelCap, _, _, _, _, _, hParamEff, _⟩ :=
    checkConcreteIxvmArtifactPin_sound hPin
  have hParamC : CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      pin.effectiveBindSlope pin.bindSlack 0 0 0 = true := by
    rw [hFnCount, hExpand]
    exact hParamEff
  have hBoundEff : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip pin.effectiveBindSlope pin.bindSlack natLimit :=
    fun hNe g chip hMem =>
      (hBound hNe g chip hMem).mono pin.bindSlope_le_effective (Nat.le_refl _)
  exact h10_ixvmC_sound_of_driverCertified_parametric_below V
    hFrontDrv hLinkDrv hGate hPtrZero hBind hRunTrans hcomp hExport hBindFids hBoundEff
    hRowCap hFuelCap hParamC valid signed hTrace arguments decoded

/-- **Flagship Concrete-Pin Collision-Only `no-False` Bridge (`P1-5 Part A`):**
takes `hPin : checkConcreteIxvmArtifactPin pin = true` (discharged by a single `by decide`!)
and automatically discharges `hRowCap`, `hFuelCap`, `hParam`, and `hHfuel` into
`Sq8IxVMCert.h10_ixvmC_check_no_False_collisionOnly_VSet_of_driverCertified_parametric_below`,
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
      false partialEvalTargeted true true = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l pin.fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    (hPtrZero : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = 0)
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
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip pin.bindSlope pin.bindSlack natLimit)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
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
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.DigestWords}
    (hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddrWords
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
  obtain ⟨_, hRowCap, _, _, hFuelCap, _, _, _, _, _, hParamEff, _⟩ :=
    checkConcreteIxvmArtifactPin_sound hPin
  have hParamC : CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      pin.effectiveBindSlope pin.bindSlack 0 0 0 = true := by
    rw [hFnCount, hExpand]
    exact hParamEff
  have hBoundEff : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip pin.effectiveBindSlope pin.bindSlack natLimit :=
    fun hNe g chip hMem =>
      (hBound hNe g chip hMem).mono pin.bindSlope_le_effective (Nat.le_refl _)
  exact h10_ixvmC_check_no_False_collisionOnly_VSet_of_driverCertified_parametric_below hΩ
    hFrontDrv hLinkDrv hGate hPtrZero hBind hRunTrans hcomp hExport hBindFids hBoundEff
    hRowCap hFuelCap hParamC valid signed hTrace arguments decoded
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
      false partialEvalTargeted true true = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l pin.fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    (hPtrZero : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = 0)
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
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip pin.bindSlope pin.bindSlack natLimit)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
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
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.DigestWords}
    (hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddrWords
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
  obtain ⟨_, hRowCap, _, _, hFuelCap, _, _, _, _, _, hParamEff, _⟩ :=
    checkConcreteIxvmArtifactPin_sound hPin
  have hParamC : CertifiedBuild.checkStaticHfuelParametric false pin.rowCap pin.fuelEraseMin
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      pin.effectiveBindSlope pin.bindSlack 0 0 0 = true := by
    rw [hFnCount, hExpand]
    exact hParamEff
  have hBoundEff : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip pin.effectiveBindSlope pin.bindSlack natLimit :=
    fun hNe g chip hMem =>
      (hBound hNe g chip hMem).mono pin.bindSlope_le_effective (Nat.le_refl _)
  exact h10_ixvmC_check_no_False_collisionOnly_VSet_of_exportCore_parametric_below hΩ
    hFrontDrv hLinkDrv hGate hPtrZero hBind hRunTrans hcomp hExportCore hBindFids hBoundEff
    hRowCap hFuelCap hParamC valid signed rooted outside hrows checked arguments decoded
    hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst

/-! ## Section 4: Concrete `by decide` Instantiations on `Translate.s6PureVerifyCertManifest` -/

/-- Reference IxVM verifying-key BLAKE3 digest recorded in `tools/formal-aiur.keys`
(refresh alongside `Translate.s6PureVerifyCertManifest` whenever the compiled artifact changes). -/
def s6ReferenceVkDigest : String :=
  "d8d4aa1dcf0313383e85f7b05bf5b77687fb713a0df31debb5ec35dac43f32e3"

/-- Reference 64-hex pin-JSON digest bound to `Translate.s6PureVerifyCertManifest.programDigestHex`
(refresh with the exact `blake3(ixvm.ixa.pin.json)` upon live release pinning). -/
def s6ReferencePinJsonDigest : String :=
  Translate.s6PureVerifyCertManifest.programDigestHex

/-- Concrete artifact witness on `Translate.s6PureVerifyCertManifest` at
`(bindSlope = 63, bindSlack = 256, fuelEraseMin = 2^61, rowCap = 2^39)`. -/
def s6ConcretePin_blake3Slope63 : ConcreteIxvmArtifactPin :=
  ConcreteIxvmArtifactPin.ofPinnedManifest Translate.s6PureVerifyCertManifest
    s6ReferenceVkDigest s6ReferencePinJsonDigest
    (entryIndex := 0) (bindSlope := 63) (bindSlack := 256) (rowCap := 2 ^ 39)

/-- Concrete artifact witness on `Translate.s6PureVerifyCertManifest` at Wave 14
`Blake3Linear`'s tighter linear clock bound
`(bindSlope = 0, bindSlack = 137, fuelEraseMin = 2^61, rowCap = 2^39)`. -/
def s6ConcretePin_blake3Linear : ConcreteIxvmArtifactPin :=
  ConcreteIxvmArtifactPin.ofPinnedManifest Translate.s6PureVerifyCertManifest
    s6ReferenceVkDigest s6ReferencePinJsonDigest
    (entryIndex := 0) (bindSlope := 0) (bindSlack := 137) (rowCap := 2 ^ 39)

/-- Kernel `by decide` certificate for `s6ConcretePin_blake3Slope63`
(`bindSlope = 63, bindSlack = 256, fuelEraseMin = 2^61, rowCap = 2^39`). -/
theorem s6ConcretePin_blake3Slope63_ok :
    checkConcreteIxvmArtifactPin s6ConcretePin_blake3Slope63 = true := by
  decide

/-- Kernel `by decide` strict-fuel-cap certificate for `s6ConcretePin_blake3Slope63`,
confirming unlifted `2^61 < (63 + 1) * 2^56 = 2^62` and `effectiveBindSlope = 63`. -/
theorem s6ConcretePin_blake3Slope63_strictFuelCap_ok :
    checkConcreteIxvmArtifactPinStrictFuelCap s6ConcretePin_blake3Slope63 = true := by
  decide

/-- Kernel `by decide` certificate for `s6ConcretePin_blake3Linear` (Wave 14 `Blake3Linear`:
`bindSlope = 0, bindSlack = 137, fuelEraseMin = 2^61, rowCap = 2^39`,
`effectiveBindSlope = 32`). -/
theorem s6ConcretePin_blake3Linear_ok :
    checkConcreteIxvmArtifactPin s6ConcretePin_blake3Linear = true := by
  decide

/-- Combined concrete non-vacuity certificate on `Translate.s6PureVerifyCertManifest` at BOTH
`(bindSlope = 63, bindSlack = 256, fuelEraseMin = 2^61, rowCap = 2^39)` AND Wave 14
`Blake3Linear` `(bindSlope = 0, bindSlack = 137, fuelEraseMin = 2^61, rowCap = 2^39)`,
plus fail-closed rejection witnesses on malformed rowCap, fuelEraseMin, ptrSlope, ptrSlack,
romDepth, inlinedFnCount, digest length/charset, and excessive slope. -/
theorem s6ConcretePin_nonvacuous_and_failClosed :
    -- Positive witnesses (both parameter sets on Translate.s6PureVerifyCertManifest)
    checkConcreteIxvmArtifactPin s6ConcretePin_blake3Slope63 = true ∧
    checkConcreteIxvmArtifactPinStrictFuelCap s6ConcretePin_blake3Slope63 = true ∧
    checkConcreteIxvmArtifactPin s6ConcretePin_blake3Linear = true ∧
    s6ConcretePin_blake3Slope63.fuelEraseMin = 2 ^ 61 ∧
    s6ConcretePin_blake3Slope63.rowCap = 2 ^ 39 ∧
    s6ConcretePin_blake3Slope63.effectiveBindSlope = 63 ∧
    s6ConcretePin_blake3Linear.fuelEraseMin = 2 ^ 61 ∧
    s6ConcretePin_blake3Linear.rowCap = 2 ^ 39 ∧
    s6ConcretePin_blake3Linear.effectiveBindSlope = 32 ∧
    s6ConcretePin_blake3Slope63.toRowCapPin.isValid = true ∧
    s6ConcretePin_blake3Linear.toRowCapPin.isValid = true ∧
    -- Fail-closed negative controls
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with rowCap := 0 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with rowCap := 2 ^ 39 + 1 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with fuelEraseMin := 2 ^ 55 - 1 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with inlinedFnCount := 0 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with ptrSlope := 1 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with ptrSlack := 1 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with romDepth := 1 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with bindSlope := 1000 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Slope63 with ixeDigest := "deadbeef" } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_blake3Linear with
      vkDigest := "g8d4aa1dcf0313383e85f7b05bf5b77687fb713a0df31debb5ec35dac43f32e3" } = false := by
  decide

private def samplePinJsonOf (pin : ConcreteIxvmArtifactPin) : Lean.Json :=
  let base : List (String × Lean.Json) := [
    ("format", "ixcc-aiur-pin/1"),
    ("closure_blake3", pin.ixeDigest),
    ("equations_blake3", pin.eqDigest),
    ("package_blake3", pin.ixaDigest),
    ("vk_blake3", pin.vkDigest),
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
    ("vectorized", false),
    ("vectorized_count", 0)
  ]
  Lean.Json.mkObj (match pin.romDepthPerRow? with
    | none => base
    | some rdpr => base ++ [("rom_depth_per_row", Lean.toJson rdpr)])

#guard s6ConcretePin_blake3Slope63.matchesPinJson (samplePinJsonOf s6ConcretePin_blake3Slope63) == true
#guard s6ConcretePin_blake3Linear.matchesPinJson (samplePinJsonOf s6ConcretePin_blake3Linear) == true
#guard s6ConcretePin_blake3Slope63.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_blake3Slope63).setObjVal! "vk_blake3" .null) == false
#guard s6ConcretePin_blake3Slope63.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_blake3Slope63).setObjVal! "vk_blake3" (123 : Nat)) == false
#guard s6ConcretePin_blake3Slope63.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_blake3Slope63).setObjVal! "vectorized" true) == false
#guard s6ConcretePin_blake3Slope63.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_blake3Slope63).setObjVal! "vectorized_count" (1 : Nat)) == false
#guard s6ConcretePin_blake3Slope63.matchesPinJson (Lean.Json.mkObj []) == false

/-- Concrete fused `--preset ixvm` artifact witness (`inlineFuse = true`, `constFold = true`,
`rowCap = 2^37`, `fuelEraseMin = 2^61`, `u32D = 16`, `bindSlope = 63`, `bindSlack = 256`,
`romDepthPerRow? = some 0`). -/
def s6ConcretePin_fusedPreset : ConcreteIxvmArtifactPin :=
  ConcreteIxvmArtifactPin.ofPinnedManifest Translate.s6PureVerifyCertManifest
    s6ReferenceVkDigest s6ReferencePinJsonDigest
    (entryIndex := 0) (bindSlope := 63) (bindSlack := 256) (rowCap := 2 ^ 37)
    (u32D := 16) (inlineFuse := true) (constFold := true) (romDepthPerRow? := some 0)

/-- Kernel `by decide` certificate for `s6ConcretePin_fusedPreset`. -/
theorem s6ConcretePin_fusedPreset_ok :
    checkConcreteIxvmArtifactPin s6ConcretePin_fusedPreset = true := by
  decide

/-- Concrete fused `--preset ixvm` non-vacuity and fail-closed rejection certificate:
verifies positive acceptance at `(inlineFuse = true, constFold = true, rowCap = 2^37,
fuelEraseMin = 2^61, u32D = 16, romDepthPerRow? = some 0)` and fail-closed rejection on
`u32D < 16`, `rowCap = 2^39` (8x depth cap), and mismatched `romDepthPerRow?`. -/
theorem s6ConcretePin_fusedPreset_nonvacuous_and_failClosed :
    checkConcreteIxvmArtifactPin s6ConcretePin_fusedPreset = true ∧
    checkConcreteIxvmArtifactPinStrictFuelCap s6ConcretePin_fusedPreset = true ∧
    s6ConcretePin_fusedPreset.toRowCapPin.isValid = true ∧
    s6ConcretePin_fusedPreset.inlineFuse = true ∧
    s6ConcretePin_fusedPreset.constFold = true ∧
    s6ConcretePin_fusedPreset.rowCap = 2 ^ 37 ∧
    s6ConcretePin_fusedPreset.fuelEraseMin = 2 ^ 61 ∧
    s6ConcretePin_fusedPreset.u32D = 16 ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with u32D := 0 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with u32D := 15 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with rowCap := 2 ^ 39 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with
      rowCap := 2 ^ 39, fuelEraseMin := 2 ^ 63, bindSlope := 128 } = false ∧
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with
      romDepthPerRow? := some 1 } = false := by
  decide

#guard s6ConcretePin_fusedPreset.matchesPinJson (samplePinJsonOf s6ConcretePin_fusedPreset) == true
#guard s6ConcretePin_fusedPreset.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_fusedPreset).setObjVal! "const_fold" false) == false
#guard s6ConcretePin_fusedPreset.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_fusedPreset).setObjVal! "inline_fuse" false) == false
#guard s6ConcretePin_fusedPreset.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_fusedPreset).setObjVal! "rom_depth_per_row" (1 : Nat)) == false
#guard s6ConcretePin_fusedPreset.matchesPinJson
  ((samplePinJsonOf s6ConcretePin_fusedPreset).setObjVal! "rom_depth_per_row" .null) == false
#guard (CertifiedBuild.checkPinJsonRowCap (samplePinJsonOf s6ConcretePin_fusedPreset) (2 ^ 37)).isOk == true
#guard (CertifiedBuild.checkPinJsonRowCap (samplePinJsonOf s6ConcretePin_fusedPreset) (2 ^ 37 + 1)).isOk == false

/-- Concrete instantiation of the flagship collision-only `no-False` theorem on
`s6ConcretePin_blake3Slope63` (`bindSlope = 63, bindSlack = 256, fuelEraseMin = 2^61,
rowCap = 2^39`), completely eliminating `hPin`, `hRowCap`, `hFuelCap`, `hParam`, and `hHfuel`! -/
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
      false partialEvalTargeted true true = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l
      s6ConcretePin_blake3Slope63.fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    (hPtrZero : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = 0)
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
      logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 3394)
    (hExpand : (compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 5)
    {finalGroups : List (String × List String)}
    {replays : Option (List (Except String (Aiur.Trace.Replay GF)))}
    {vectorize : Driver.VectorizeOptions}
    {exp : Aiur.Execution.Export GF} {trace : ByteArray}
    (hExport : Driver.exportCertifiedTracePlan l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      finalGroups replays vectorize = .ok (exp, trace))
    {bindings : List (FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip 63 256 natLimit)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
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
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.DigestWords}
    (hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddrWords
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
    hFrontDrv hLinkDrv hGate hPtrZero hBind hRunTrans hcomp hFnCount hExpand hExport
    hBindFids hBound valid signed hTrace arguments decoded
    hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst

/-- Concrete instantiation of the flagship collision-only `no-False` theorem on
`s6ConcretePin_blake3Linear` (Wave 14 `Blake3Linear`: `bindSlope = 0, bindSlack = 137,
fuelEraseMin = 2^61, rowCap = 2^39`), completely eliminating `hPin`, `hRowCap`, `hFuelCap`,
`hParam`, and `hHfuel`! -/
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
      false partialEvalTargeted true true = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l
      s6ConcretePin_blake3Linear.fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    (hPtrZero : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = 0)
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
      logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 3394)
    (hExpand : (compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 5)
    {finalGroups : List (String × List String)}
    {replays : Option (List (Except String (Aiur.Trace.Replay GF)))}
    {vectorize : Driver.VectorizeOptions}
    {exp : Aiur.Execution.Export GF} {trace : ByteArray}
    (hExport : Driver.exportCertifiedTracePlan l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      finalGroups replays vectorize = .ok (exp, trace))
    {bindings : List (FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip 0 137 natLimit)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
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
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.DigestWords}
    (hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddrWords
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
    hFrontDrv hLinkDrv hGate hPtrZero hBind hRunTrans hcomp hFnCount hExpand hExport
    hBindFids hBound valid signed hTrace arguments decoded
    hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst

/-! ## Section 5: Mechanical Axiom Fences (`[propext, Classical.choice, Quot.sound]`) -/

section AxiomFences

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.isHex64_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isHex64_sound

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.ConcreteIxvmArtifactPin.bindSlope_le_effective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConcreteIxvmArtifactPin.bindSlope_le_effective

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.ConcreteIxvmArtifactPin.fuelEraseMin_lt_effective_mul_natLimit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConcreteIxvmArtifactPin.fuelEraseMin_lt_effective_mul_natLimit

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.checkConcreteIxvmArtifactPin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkConcreteIxvmArtifactPin_sound

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.checkConcreteIxvmArtifactPinStrictFuelCap_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkConcreteIxvmArtifactPinStrictFuelCap_sound

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.checkConcreteIxvmArtifactPin_implies_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkConcreteIxvmArtifactPin_implies_bounds

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.h10_ixvmC_sound_of_concretePin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_sound_of_concretePin

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin_exportCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_collisionOnly_VSet_of_concretePin_exportCore

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.s6ConcretePin_blake3Slope63_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s6ConcretePin_blake3Slope63_ok

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.s6ConcretePin_blake3Slope63_strictFuelCap_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s6ConcretePin_blake3Slope63_strictFuelCap_ok

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.s6ConcretePin_blake3Linear_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s6ConcretePin_blake3Linear_ok

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.s6ConcretePin_nonvacuous_and_failClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s6ConcretePin_nonvacuous_and_failClosed

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.checkConcreteIxvmArtifactPin_sound_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkConcreteIxvmArtifactPin_sound_fused

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.s6ConcretePin_fusedPreset_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s6ConcretePin_fusedPreset_ok

/-- info: 'IxCC.AiurBackend.Sq8ConcreteArtifactWitness.s6ConcretePin_fusedPreset_nonvacuous_and_failClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s6ConcretePin_fusedPreset_nonvacuous_and_failClosed

end AxiomFences

end IxCC.AiurBackend.Sq8ConcreteArtifactWitness
