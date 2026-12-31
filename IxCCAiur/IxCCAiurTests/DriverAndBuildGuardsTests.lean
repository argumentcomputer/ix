import LSpec
import Batteries.Tactic.OpenPrivate
import IxCCAiur.FieldLower
import IxCCAiur.IxonSchedule
import IxCCAiur.CertifiedBindings23
import IxCCAiur.Driver
import IxCCAiur.CertifiedBuild
import IxCCAiur.Cli
import IxCCAiur.ConcreteArtifactWitness

/-! # Compiled LSpec Suite for Driver, CLI, Schedule, Lowering, and Certified Build Guards

Migrated verbatim from inline `#guard` assertions across 7 production modules:
* `IxCCAiur.FieldLower` (27 checks)
* `IxCCAiur.IxonSchedule` (34 checks)
* `IxCCAiur.CertifiedBindings23` (34 checks)
* `IxCCAiur.Driver` (43 checks)
* `IxCCAiur.CertifiedBuild` (89 checks)
* `IxCCAiur.Cli` / `IxCCAiur.Main` (84 checks)
* `IxCCAiur.ConcreteArtifactWitness` (26 checks) -/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCCAiurTests.DriverAndBuildGuardsTests

/-! ## 1. `IxCCAiur.FieldLower` (27 checks) -/

namespace FieldLowerSection
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.FieldLower
open private toSymExpr SymExpr SymExpr.var SymExpr.other from IxCCAiur.FieldLower

def suite : LSpec.Spec := LSpec.describe "FieldLower" do
  -- 1. Default fail-closed `Config` flags (`stripCheckU56`, `recognizeConstMod`, `recognizeParamMod`).
  LSpec.itCheck "guard_001: default stripCheckU56 is false" (fun () =>
    ({} : Config).stripCheckU56 == false
  )
  LSpec.itCheck "guard_002: default recognizeConstMod is false" (fun () =>
    ({} : Config).recognizeConstMod == false
  )
  LSpec.itCheck "guard_003: default recognizeParamMod is false" (fun () =>
    ({} : Config).recognizeParamMod == false
  )
  LSpec.itCheck "guard_004: lowerLetValue preserves check_u56" (fun () =>
    lowerLetValue true true .wildcard (callE "check_u56" [vE "x"]) (callE "check_u56" [vE "x"]) (vE "x") ==
      .letValue .wildcard (callE "check_u56" [vE "x"]) (vE "x")
  )
  -- 2. Finding 13A negative controls: `check_u56` is NEVER silently stripped by `toSymExpr` /
  -- `recognizeFieldOpFn`, and entrypoint `main0` is NEVER rewritten or marked `isInline := true`.
  LSpec.itCheck "guard_005: checked_is_zero not recognized" (fun () =>
    recognizeFieldOpFn goldilocksModulus true false
        { name := "checked_is_zero", params := [("x", .field)], result := .field,
          body := .letValue .wildcard (callE "check_u56" [vE "x"])
            (matchE (vE "x") [(.literal 0, litE 1), (.wildcard, litE 0)]) } == none
  )
  LSpec.itCheck "guard_006: checked_let_is_zero not recognized" (fun () =>
    recognizeFieldOpFn goldilocksModulus true false
        { name := "checked_let_is_zero", params := [("x0", .field)], result := .field,
          body := .letValue (.bind "_i0_a")
            (.letValue .wildcard (callE "check_u56" [vE "x0"]) (vE "x0"))
            (matchE (vE "_i0_a") [(.literal 0, litE 1), (.wildcard, litE 0)]) } == none
  )
  LSpec.itCheck "guard_007: main0 never recognized" (fun () =>
    recognizeFieldOpFn goldilocksModulus true false
        { name := "main0", params := [("x0", .field)], result := .field,
          body := matchE (vE "x0") [(.literal 0, litE 1), (.wildcard, litE 0)] } == none
  )
  LSpec.itCheck "guard_008: main0 never rewritten or marked isInline" (fun () =>
    let mainWithCheck : Fn :=
      { name := "main0", params := [("x0", .field)], result := .field, isInline := false,
        body := .letValue .wildcard (callE "check_u56" [vE "x0"])
          (matchE (vE "x0") [(.literal 0, litE 1), (.wildcard, litE 0)]) }
    let cfg : Config :=
      { ambientModulus := goldilocksModulus
        bindings := [{ fnName := "main0", op := .isZero, dropFirstParam := false }]
        recognizeConstMod := true }
    let out := lowerFieldOps cfg [mainWithCheck]
    out == [mainWithCheck] && (out.all fun f => !f.isInline)
  )
  LSpec.itCheck "guard_009: custom pruneRoot never rewritten or marked isInline" (fun () =>
    let customRoot : Fn :=
      { name := "custom_entry", params := [("x", .field)], result := .field, isInline := false,
        body := matchE (vE "x") [(.literal 0, litE 1), (.wildcard, litE 0)] }
    let cfg : Config :=
      { ambientModulus := goldilocksModulus
        recognizeConstMod := true
        pruneRoots := some ["custom_entry"] }
    let out := lowerFieldOps cfg [customRoot]
    out == [customRoot] && (out.all fun f => !f.isInline)
  )
  -- 3. Finding 13B negative controls: impure / partial `let`-bound RHS expressions fail closed.
  LSpec.itCheck "guard_010: guarded_eq_assert fails closed" (fun () =>
    recognizeFieldOpFn goldilocksModulus true false
        { name := "guarded_eq_assert", params := [("a", .field), ("b", .field)], result := .field,
          body := .letValue (.bind "u")
            (.builtin (.assertEq { message := "a == 5" }) [vE "a", litE 5])
            (matchE (.binary .sub (vE "a") (vE "b")) [(.literal 0, litE 1), (.wildcard, litE 0)]) } == none
  )
  LSpec.itCheck "guard_011: guarded_eq_mul56 fails closed" (fun () =>
    recognizeFieldOpFn goldilocksModulus true false
        { name := "guarded_eq_mul56", params := [("a", .field), ("b", .field)], result := .field,
          body := .letValue (.bind "u") (callE "mul_56" [vE "a", vE "b"])
            (matchE (.binary .sub (vE "a") (vE "b")) [(.literal 0, litE 1), (.wildcard, litE 0)]) } == none
  )
  LSpec.itCheck "guard_012: guarded_eq_div0 fails closed" (fun () =>
    recognizeFieldOpFn goldilocksModulus true false
        { name := "guarded_eq_div0", params := [("a", .field), ("b", .field)], result := .field,
          body := .letValue (.bind "u") (.binary .div (vE "a") (litE 0))
            (matchE (.binary .sub (vE "a") (vE "b")) [(.literal 0, litE 1), (.wildcard, litE 0)]) } == none
  )
  LSpec.itCheck "guard_013: guarded_eq_unbound fails closed" (fun () =>
    recognizeFieldOpFn goldilocksModulus true false
        { name := "guarded_eq_unbound", params := [("a", .field), ("b", .field)], result := .field,
          body := .letValue (.bind "u") (vE "unbound_var")
            (matchE (.binary .sub (vE "a") (vE "b")) [(.literal 0, litE 1), (.wildcard, litE 0)]) } == none
  )
  -- 4. Finding 13C negative controls: `< 2^56` / unsat helpers are NEVER recognized.
  LSpec.itCheck "guard_014: toSymExpr on sub_borrow_56 fails closed to .other" (fun () =>
    toSymExpr [("a", SymExpr.var "a"), ("b", SymExpr.var "b")]
        (matchE (.project (callE "sub_borrow_56" [vE "a", vE "b"]) 0)
          [(.literal 0, litE 1), (.wildcard, litE 0)]) == SymExpr.other
  )
  LSpec.itCheck "guard_015: nat_le via sub_borrow_56 not recognized" (fun () =>
    recognizeFieldOpFn goldilocksModulus true false
        { name := "nat_le", params := [("a", .field), ("b", .field)], result := .field,
          body := matchE (.project (callE "sub_borrow_56" [vE "a", vE "b"]) 0)
            [(.literal 0, litE 1), (.wildcard, litE 0)] } == none
  )
  LSpec.itCheck "guard_016: checked_zero_sub_borrow not recognized" (fun () =>
    recognizeFieldOpFn goldilocksModulus true false
        { name := "checked_zero_sub_borrow", params := [("a", .field)], result := .field,
          body := matchE (.project (callE "sub_borrow_56" [vE "a", litE 0]) 0)
            [(.literal 0, litE 1), (.wildcard, litE 0)] } == none
  )
  LSpec.itCheck "guard_017: mod_add_const via divmod_56 not recognized" (fun () =>
    recognizeFieldOpFn goldilocksModulus true true
        { name := "mod_add_const", params := [("a", .field), ("b", .field)], result := .field,
          body := .project (callE "divmod_56" [.binary .add (vE "a") (vE "b"), litE goldilocksModulus]) 1 } == none
  )
  LSpec.itCheck "guard_018: mod_add_param via divmod_56 not recognized" (fun () =>
    recognizeFieldOpFn goldilocksModulus true true
        { name := "mod_add_param", params := [("p", .field), ("a", .field), ("b", .field)], result := .field,
          body := .project (callE "divmod_56" [.binary .add (vE "a") (vE "b"), vE "p"]) 1 } == none
  )
  LSpec.itCheck "guard_019: mod_neg_sub_borrow not recognized" (fun () =>
    recognizeFieldOpFn goldilocksModulus true false
        { name := "mod_neg_sub_borrow", params := [("a", .field)], result := .field,
          body := matchE (vE "a")
            [(.literal 0, litE 0),
             (.wildcard, .project (callE "sub_borrow_56" [litE goldilocksModulus, vE "a"]) 0)] } == none
  )
  -- 5. Positive controls: pure exact-field zero/equality predicates with opt-in `recognizeConstMod = true`.
  LSpec.itCheck "guard_020: field_is_zero recognized when recognizeConstMod = true" (fun () =>
    recognizeFieldOpFn goldilocksModulus true false
        { name := "field_is_zero", params := [("a", .field)], result := .field,
          body := matchE (vE "a") [(.literal 0, litE 1), (.wildcard, litE 0)] } ==
      some { fnName := "field_is_zero", op := .isZero, dropFirstParam := false }
  )
  LSpec.itCheck "guard_021: nat_eq recognized when recognizeConstMod = true" (fun () =>
    recognizeFieldOpFn goldilocksModulus true false
        { name := "nat_eq", params := [("a", .field), ("b", .field)], result := .field,
          body := matchE (.binary .sub (vE "a") (vE "b"))
            [(.literal 0, litE 1), (.wildcard, litE 0)] } ==
      some { fnName := "nat_eq", op := .eq, dropFirstParam := false }
  )
  LSpec.itCheck "guard_022: nat_eq_pure_let recognized when recognizeConstMod = true" (fun () =>
    recognizeFieldOpFn goldilocksModulus true false
        { name := "nat_eq_pure_let", params := [("a", .field), ("b", .field)], result := .field,
          body := .letValue (.bind "d") (.binary .sub (vE "a") (vE "b"))
            (matchE (vE "d") [(.literal 0, litE 1), (.wildcard, litE 0)]) } ==
      some { fnName := "nat_eq_pure_let", op := .eq, dropFirstParam := false }
  )
  LSpec.itCheck "guard_023: effectiveBindings stays empty under default Config" (fun () =>
    effectiveBindings {}
        [{ name := "nat_eq", params := [("a", .field), ("b", .field)], result := .field,
           body := matchE (.binary .sub (vE "a") (vE "b"))
             [(.literal 0, litE 1), (.wildcard, litE 0)] }] == []
  )
  -- 6. Negative & positive controls for `dropFirstParam` modulus guard at call sites and bodies.
  LSpec.itCheck "guard_024: dropFirstParam refuses mismatched literal modulus" (fun () =>
    lowerCall goldilocksModulus
        [{ fnName := "addMod", op := .add, dropFirstParam := true }] true false
        "addMod" (some []) [litE 97, vE "a", vE "b"] [litE 97, vE "a", vE "b"] ==
      callE "addMod" [litE 97, vE "a", vE "b"]
  )
  LSpec.itCheck "guard_025: dropFirstParam refuses symbolic modulus" (fun () =>
    lowerCall goldilocksModulus
        [{ fnName := "addMod", op := .add, dropFirstParam := true }] true false
        "addMod" (some []) [vE "m", vE "a", vE "b"] [vE "m", vE "a", vE "b"] ==
      callE "addMod" [vE "m", vE "a", vE "b"]
  )
  LSpec.itCheck "guard_026: dropFirstParam lowers matching Goldilocks literal modulus" (fun () =>
    lowerCall goldilocksModulus
        [{ fnName := "addMod", op := .add, dropFirstParam := true }] true false
        "addMod" (some []) [litE goldilocksModulus, vE "a", vE "b"]
        [litE goldilocksModulus, vE "a", vE "b"] ==
      fieldAddE (vE "a") (vE "b")
  )
  LSpec.itCheck "guard_027: lowerFieldFn preserves body when dropFirstParam = true" (fun () =>
    (lowerFieldFn goldilocksModulus
        [{ fnName := "addMod", op := .add, dropFirstParam := true }] true false false
        { name := "addMod", params := [("m", .field), ("a", .field), ("b", .field)],
          result := .field,
          body := .project (callE "divmod_56" [.binary .add (vE "a") (vE "b"), vE "m"]) 1 }).body ==
      .project (callE "divmod_56" [.binary .add (vE "a") (vE "b"), vE "m"]) 1
  )

end FieldLowerSection

/-! ## 2. `IxCCAiur.IxonSchedule` (34 checks) -/

namespace IxonScheduleSection
open IxCC
open IxCC.Ixon
open IxCC.AiurBackend
open IxCC.AiurBackend.Schedule
open IxCC.AiurBackend.IxonSchedule

private def beqProposals : List Src.Proposal → List Src.Proposal → Bool
  | [], [] => true
  | x :: xs, y :: ys => beqProposal x y && beqProposals xs ys
  | _, _ => false

private def roundTripsBoth (s : CircuitSchedule) (gs : List Src.Proposal) : Bool :=
  match encodeSection s gs >>= decodeSection with
  | .ok (s', gs') => ScheduleJson.beqSchedule s' s && beqProposals gs' gs
  | .error _ => false

private def matchesScheduleJson (s : CircuitSchedule) : Bool :=
  match encodePayload s [] >>= decodePayload, ScheduleJson.fromJson (ScheduleJson.toJson s) with
  | .ok (sBin, gs), .ok sJson =>
    gs.isEmpty && ScheduleJson.beqSchedule sBin sJson
  | _, _ => false

private def sampleFuelAndGuessesSched : CircuitSchedule :=
  { rangeCheck := .pairTable
    autoInline := false
    inlineMaxNodes := 64
    filterJpCaptures := true
    demandLink := true
    byAddress :=
      [ (Address.replicate 0x01,
          { «inline» := .always
            group := some "g"
            unroll := some 4
            lanes := some 2
            isStatic := true
            repr := some (.limbs 4 64)
            intrinsic := some "op"
            splitFastpath := true
            fuelParam := some "n"
            noFuel := false })
      , (Address.replicate 0x02,
          { «inline» := .never
            repr := some (.flatArray 8)
            noFuel := true }) ]
    byFun := [(0, { «inline» := .never })]
    groups := [("g", ["c0"])]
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
        maxTotalColumns := some 200 } }

private def sampleGoldenGuesses : List Src.Proposal :=
  [ { kind := .guess
      subject := Address.replicate 0x10
      checker? := some (Address.replicate 0x20)
      theorem? := some (Address.replicate 0x30)
      comp? := some (Address.replicate 0x40)
      name? := some "f" } ]

private def sampleTwoGuesses : List Src.Proposal :=
  sampleGoldenGuesses ++
  [ { kind := .guess
      subject := Address.replicate 0x50
      checker? := some (Address.replicate 0x60)
      theorem? := some (Address.replicate 0x70)
      comp? := none
      name? := none } ]

private def sampleGuessJsonMatches : Bool :=
  let k1 := Lean.Json.mkObj [
    ("format", .str "ixcc/k1-equations/1"),
    ("roots", .arr #[]),
    ("equations", .arr #[]),
    ("guesses", .arr #[
      Lean.Json.mkObj [
        ("subject", .str "f"),
        ("subject_address", .str (Address.replicate 0x10).toHex),
        ("checker_address", .str (Address.replicate 0x20).toHex),
        ("theorem_address", .str (Address.replicate 0x30).toHex),
        ("completeness_address", .str (Address.replicate 0x40).toHex)
      ]
    ])
  ]
  match decodeSection expectedGoldenSectionBytes, Src.Hints.ofK1Json k1 with
  | .ok (_, gsBin), .ok hJson => beqProposals gsBin hJson.proposals.toList
  | _, _ => false

private def sampleLegacyMetadata : ByteArray :=
  let rep (b : UInt8) : ByteArray := ⟨(List.replicate 64 b).toArray⟩
  -- §4: 2 names: anon (tag 0) and Str "foo" (tag 1)
  ByteArray.mk #[0x02] ++
  rep 0x00 ++ ByteArray.mk #[0x00] ++
  rep 0xAA ++ ByteArray.mk #[0x01] ++ rep 0x00 ++ ByteArray.mk #[0x03, 0x66, 0x6F, 0x6F] ++
  -- §5: 1 named entry with 2-byte opaque metadata blob
  ByteArray.mk #[0x01, 0x01, 0x00, 0x00, 0x02, 0xDE, 0xAD] ++
  -- §6: 1 comm (192 bytes)
  ByteArray.mk #[0x01] ++ rep 0x11 ++ rep 0x22 ++ rep 0x33

private def synthIxe (v5 : Bool) (metaBytes : ByteArray) : ByteArray :=
  let rep (b : UInt8) : ByteArray := ⟨(List.replicate 64 b).toArray⟩
  let hdr :=
    ByteArray.mk #[if v5 then 0xE5 else 0xE4] ++
    rep 0x00 ++ -- root
    ByteArray.mk #[0x00, 0x00] ++ -- main = none, 0 assumptions
    (if v5 then rep 0xBB ++ ByteArray.mk #[0x02, 0x01, 0x02] else ByteArray.empty)
  -- §1: 1 blob (2 bytes), §2: 1 const (3 bytes), §3: 1 hint (delta=1, hint=0)
  let body :=
    ByteArray.mk #[0x01] ++ rep 0x01 ++ ByteArray.mk #[0x02, 0xCA, 0xFE] ++
    ByteArray.mk #[0x01] ++ rep 0x02 ++ ByteArray.mk #[0x03, 0xD0, 0x01, 0x00] ++
    ByteArray.mk #[0x01, 0x01, 0x00]
  hdr ++ body ++ metaBytes

private def patchByte (ba : ByteArray) (idx : Nat) (val : UInt8) : ByteArray :=
  ⟨ba.data.set! idx val⟩

def suite : LSpec.Spec := LSpec.describe "IxonSchedule" do
  LSpec.itCheck "guard_001: roundTripsBoth default" (fun () =>
    roundTripsBoth CircuitSchedule.default []
  )
  LSpec.itCheck "guard_002: matchesScheduleJson default" (fun () =>
    matchesScheduleJson CircuitSchedule.default
  )
  LSpec.itCheck "guard_003: roundTripsBoth sampleSchedule" (fun () =>
    roundTripsBoth ScheduleJson.sampleSchedule []
  )
  LSpec.itCheck "guard_004: matchesScheduleJson sampleSchedule" (fun () =>
    matchesScheduleJson ScheduleJson.sampleSchedule
  )
  LSpec.itCheck "guard_005: roundTripsBoth sampleExtendedSchedule" (fun () =>
    roundTripsBoth ScheduleJson.sampleExtendedSchedule []
  )
  LSpec.itCheck "guard_006: matchesScheduleJson sampleExtendedSchedule" (fun () =>
    matchesScheduleJson ScheduleJson.sampleExtendedSchedule
  )
  LSpec.itCheck "guard_007: roundTripsBoth sampleFuelAndGuessesSched sampleGoldenGuesses" (fun () =>
    roundTripsBoth sampleFuelAndGuessesSched sampleGoldenGuesses
  )
  LSpec.itCheck "guard_008: roundTripsBoth sampleFuelAndGuessesSched sampleTwoGuesses" (fun () =>
    roundTripsBoth sampleFuelAndGuessesSched sampleTwoGuesses
  )
  LSpec.itCheck "guard_009: matchesScheduleJson sampleFuelAndGuessesSched" (fun () =>
    matchesScheduleJson sampleFuelAndGuessesSched
  )
  LSpec.itCheck "guard_010: expectedGoldenSectionBytes size == 431" (fun () =>
    expectedGoldenSectionBytes.size == 431
  )
  LSpec.itCheck "guard_011: encodeSection matches expectedGoldenSectionBytes" (fun () =>
    match encodeSection sampleFuelAndGuessesSched sampleGoldenGuesses with
    | .ok bytes => bytes == expectedGoldenSectionBytes
    | .error _ => false
  )
  LSpec.itCheck "guard_012: sampleGuessJsonMatches parity with Src.Hints.ofK1Json" (fun () =>
    sampleGuessJsonMatches
  )
  LSpec.itCheck "guard_013: decodeMetadata empty isOk" (fun () =>
    (decodeMetadata ByteArray.empty).isOk
  )
  LSpec.itCheck "guard_014: decodeMetadata empty is ok none" (fun () =>
    match decodeMetadata ByteArray.empty with | .ok none => true | _ => false
  )
  LSpec.itCheck "guard_015: decodeMetadata legacy metadata is ok none" (fun () =>
    match decodeMetadata sampleLegacyMetadata with | .ok none => true | _ => false
  )
  LSpec.itCheck "guard_016: decodeMetadata legacy + golden section decodes" (fun () =>
    match decodeMetadata (sampleLegacyMetadata ++ expectedGoldenSectionBytes) with
    | .ok (some (s, gs)) =>
      ScheduleJson.beqSchedule s sampleFuelAndGuessesSched && beqProposals gs sampleGoldenGuesses
    | _ => false
  )
  LSpec.itCheck "guard_017: decodeMetadata rejects unknown trailing byte" (fun () =>
    (decodeMetadata (sampleLegacyMetadata ++ ByteArray.mk #[0xAB])).isOk == false
  )
  LSpec.itCheck "guard_018: decodeMetadata rejects trailing byte after golden section" (fun () =>
    (decodeMetadata (sampleLegacyMetadata ++ expectedGoldenSectionBytes ++ ByteArray.mk #[0x00])).isOk == false
  )
  LSpec.itCheck "guard_019: fromIxeBytesFast v4 legacy metadata returns ok none" (fun () =>
    match fromIxeBytesFast (synthIxe false sampleLegacyMetadata) with | .ok none => true | _ => false
  )
  LSpec.itCheck "guard_020: fromIxeBytesFast v5 legacy + golden section decodes" (fun () =>
    match fromIxeBytesFast (synthIxe true (sampleLegacyMetadata ++ expectedGoldenSectionBytes)) with
    | .ok (some (s, gs)) =>
      ScheduleJson.beqSchedule s sampleFuelAndGuessesSched && beqProposals gs sampleGoldenGuesses
    | _ => false
  )
  LSpec.itCheck "guard_021: fromIxeBytesFast anonymous v5 + golden section decodes" (fun () =>
    match fromIxeBytesFast (synthIxe true (ByteArray.mk #[0x00, 0x00, 0x00] ++ expectedGoldenSectionBytes)) with
    | .ok (some (s, gs)) =>
      ScheduleJson.beqSchedule s sampleFuelAndGuessesSched && beqProposals gs sampleGoldenGuesses
    | _ => false
  )
  LSpec.itCheck "guard_022: decodeSection rejects bad version" (fun () =>
    (decodeSection (patchByte expectedGoldenSectionBytes 4 2)).isOk == false
  )
  LSpec.itCheck "guard_023: decodeSection rejects reserved header flag" (fun () =>
    (decodeSection (patchByte expectedGoldenSectionBytes 5 0x20)).isOk == false
  )
  LSpec.itCheck "guard_024: decodeSection rejects rangeCheck = 3" (fun () =>
    (decodeSection (patchByte expectedGoldenSectionBytes 5 0x03)).isOk == false
  )
  LSpec.itCheck "guard_025: decodeSection rejects reserved aiurConfig bit" (fun () =>
    (decodeSection (patchByte expectedGoldenSectionBytes 8 0x80)).isOk == false
  )
  LSpec.itCheck "guard_026: decodeSection rejects reserved budget mask" (fun () =>
    (decodeSection (patchByte expectedGoldenSectionBytes 9 0x20)).isOk == false
  )
  LSpec.itCheck "guard_027: decodeSection rejects truncated section" (fun () =>
    (decodeSection (expectedGoldenSectionBytes.extract 0 (expectedGoldenSectionBytes.size - 1))).isOk == false
  )
  LSpec.itCheck "guard_028: encodeSection rejects fuelParam + noFuel conflict" (fun () =>
    (encodeSection { byAddress := [(Address.replicate 0x01, { fuelParam := some "n", noFuel := true })] } []).isOk == false
  )
  LSpec.itCheck "guard_029: encodeSection rejects unroll = 0" (fun () =>
    (encodeSection { byAddress := [(Address.replicate 0x01, { unroll := some 0 })] } []).isOk == false
  )
  LSpec.itCheck "guard_030: encodeSection rejects lanes = 0" (fun () =>
    (encodeSection { byAddress := [(Address.replicate 0x01, { lanes := some 0 })] } []).isOk == false
  )
  LSpec.itCheck "guard_031: encodeSection rejects empty group" (fun () =>
    (encodeSection { byAddress := [(Address.replicate 0x01, { group := some "" })] } []).isOk == false
  )
  LSpec.itCheck "guard_032: encodeSection rejects empty intrinsic" (fun () =>
    (encodeSection { byAddress := [(Address.replicate 0x01, { intrinsic := some "" })] } []).isOk == false
  )
  LSpec.itCheck "guard_033: encodeSection rejects limbs 0" (fun () =>
    (encodeSection { byAddress := [(Address.replicate 0x01, { repr := some (.limbs 0 64) })] } []).isOk == false
  )
  LSpec.itCheck "guard_034: encodeSection rejects flatArray 0" (fun () =>
    (encodeSection { byAddress := [(Address.replicate 0x01, { repr := some (.flatArray 0) })] } []).isOk == false
  )

end IxonScheduleSection

/-! ## 3. `IxCCAiur.CertifiedBindings23` (34 checks) -/

namespace CertifiedBindings23Section
open IxCC.Fir (FunId)
open IxCC.AiurBackend.Lower (funName)
open IxCC.AiurBackend.CertifiedBindings23

private def testAddrA : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "s8-02-addr-a".toUTF8
private def testAddrB : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "s8-02-addr-b".toUTF8

private def mkEntryStubFn (g : FunId) (ps : List String)
    (body : IxCC.AiurBackend.Lower.Expr) : IxCC.AiurBackend.Lower.Fn where
  name := funName g
  params := ps.map (·, .field)
  result := .field
  body := body

def suite : LSpec.Spec := LSpec.describe "CertifiedBindings23" do
  -- Binding count checks
  LSpec.itCheck "guard_001: all23CertifiedBindings.length == 23" (fun () =>
    all23CertifiedBindings.length == 23
  )
  LSpec.itCheck "guard_002: allStageBCertifiedBindings.length == 9" (fun () =>
    allStageBCertifiedBindings.length == 9
  )
  LSpec.itCheck "guard_003: all32CertifiedBindings.length == 32" (fun () =>
    all32CertifiedBindings.length == 32
  )
  LSpec.itCheck "guard_004: allB2M16CertifiedBindings.length == 2" (fun () =>
    allB2M16CertifiedBindings.length == 2
  )
  LSpec.itCheck "guard_005: all34CertifiedBindings.length == 34" (fun () =>
    all34CertifiedBindings.length == 34
  )
  LSpec.itCheck "guard_006: shipped22CertifiedBindings.length == 22" (fun () =>
    shipped22CertifiedBindings.length == 22
  )
  LSpec.itCheck "guard_007: shipped31CertifiedBindings.length == 31" (fun () =>
    shipped31CertifiedBindings.length == 31
  )
  -- Allowlist self-tests
  LSpec.itCheck "guard_008: empty schedule + empty allowlist accepted" (fun () =>
    checkScheduleBindingsAllowlist {} [] == true
  )
  LSpec.itCheck "guard_009: empty external schedule accepted" (fun () =>
    checkCertifiedExternalSchedule {} == true
  )
  LSpec.itCheck "guard_010: groups + budget external schedule accepted" (fun () =>
    checkCertifiedExternalSchedule { groups := [("g0", ["Prog::f0"])], budget := { maxChips := some 8 } } == true
  )
  LSpec.itCheck "guard_011: unauthenticated §7 binding fails closed on empty allowlist" (fun () =>
    checkScheduleBindingsAllowlist
      { byAddress := [(testAddrA, { intrinsic := some "blake3.hash" })] } [] == false
  )
  LSpec.itCheck "guard_012: wrong address in allowlist fails closed" (fun () =>
    checkScheduleBindingsAllowlist
      { byAddress := [(testAddrA, { intrinsic := some "blake3.hash" })] }
      [{ addr := testAddrB, kind := .blake3Hash }] == false
  )
  LSpec.itCheck "guard_013: exact content-address pin succeeds" (fun () =>
    checkScheduleBindingsAllowlist
      { byAddress := [(testAddrA, { intrinsic := some "blake3.hash" })] }
      [{ addr := testAddrA, kind := .blake3Hash }] == true
  )
  LSpec.itCheck "guard_014: non-certified intrinsic fails closed even with populated allowlist" (fun () =>
    checkScheduleBindingsAllowlist
      { byAddress := [(testAddrA, { intrinsic := some "ixvm.io.read_claim" })] }
      [{ addr := testAddrA, kind := .blake3Hash }] == false
  )
  LSpec.itCheck "guard_015: ixvm.io.read_claim not certified" (fun () =>
    isCertifiedBinding23Symbol "ixvm.io.read_claim" == false
  )
  LSpec.itCheck "guard_016: blake3.hash_proj not certified" (fun () =>
    isCertifiedBinding23Symbol "blake3.hash_proj" == false
  )
  LSpec.itCheck "guard_017: ixvm.codec.write_tag0 not certified" (fun () =>
    isCertifiedBinding23Symbol "ixvm.codec.write_tag0" == false
  )
  LSpec.itCheck "guard_018: ixvm.codec.write_tag4 not certified" (fun () =>
    isCertifiedBinding23Symbol "ixvm.codec.write_tag4" == false
  )
  LSpec.itCheck "guard_019: ixvm.codec.read_u64_le not certified" (fun () =>
    isCertifiedBinding23Symbol "ixvm.codec.read_u64_le" == false
  )
  LSpec.itCheck "guard_020: all 9 Stage B codec/bytes intrinsics recognized" (fun () =>
    allStageBCertifiedBindings.all (fun k => isCertifiedBinding23Symbol k.symbol) == true
  )
  LSpec.itCheck "guard_021: raw byFun intrinsic always fails closed" (fun () =>
    checkScheduleBindingsAllowlist
      { byFun := [(0, { intrinsic := some "blake3.hash" })] }
      [{ addr := testAddrA, kind := .blake3Hash }] == false
  )
  LSpec.itCheck "guard_022: external schedule with byAddress fails closed" (fun () =>
    checkCertifiedExternalSchedule
      { byAddress := [(testAddrA, { group := some "g" })] } == false
  )
  LSpec.itCheck "guard_023: external schedule with byFun fails closed" (fun () =>
    checkCertifiedExternalSchedule
      { byFun := [(0, { group := some "g" })] } == false
  )
  LSpec.itCheck "guard_024: external schedule with non-default aiurConfig fails closed" (fun () =>
    checkCertifiedExternalSchedule
      { aiurConfig := { maxDegree := 5 } } == false
  )
  LSpec.itCheck "guard_025: JSON allowlist round-trip succeeds" (fun () =>
    (match parseCertifiedBindingsAllowlistJson
        (CertifiedBindingAllowlist.toJson [{ addr := testAddrA, kind := .blake3Hash }]) with
      | .ok [p] => p.addr == testAddrA && p.kind == .blake3Hash
      | _ => false) == true
  )
  LSpec.itCheck "guard_026: JSON allowlist rejects non-certified symbol" (fun () =>
    (parseCertifiedBindingsAllowlistJson (Lean.Json.mkObj [
      ("format", .str certifiedBindingsAllowlistFormat),
      ("bindings", Lean.Json.arr #[Lean.Json.mkObj [
        ("address", .str testAddrA.toHex),
        ("intrinsic", .str "ixvm.io.read_claim")
      ]])
    ])).isOk == false
  )
  -- Entry stub check self-tests
  LSpec.itCheck "guard_027: entry stub Blake3::hash (some []) accepted" (fun () =>
    checkCertifiedBindings23EntryStubs
      [mkEntryStubFn 0 ["x"] (.call "Blake3::hash" (some []) [.var "x"])]
      [(0, "Blake3::hash")] == true
  )
  LSpec.itCheck "guard_028: entry stub KernelPrim::int_add none accepted" (fun () =>
    checkCertifiedBindings23EntryStubs
      [mkEntryStubFn 1 ["a", "b"] (.call "KernelPrim::int_add" none [.var "a", .var "b"])]
      [(1, "KernelPrim::int_add")] == true
  )
  LSpec.itCheck "guard_029: entry stub Prog::foo rejected" (fun () =>
    checkCertifiedBindings23EntryStubs
      [mkEntryStubFn 0 ["x"] (.call "Prog::foo" (some []) [.var "x"])]
      [(0, "Prog::foo")] == false
  )
  LSpec.itCheck "guard_030: entry stub swapped args rejected" (fun () =>
    checkCertifiedBindings23EntryStubs
      [mkEntryStubFn 1 ["a", "b"] (.call "KernelPrim::int_add" (some []) [.var "b", .var "a"])]
      [(1, "KernelPrim::int_add")] == false
  )
  LSpec.itCheck "guard_031: entry stub duplicate param names rejected" (fun () =>
    checkCertifiedBindings23EntryStubs
      [mkEntryStubFn 1 ["a", "a"] (.call "KernelPrim::int_add" (some []) [.var "a", .var "a"])]
      [(1, "KernelPrim::int_add")] == false
  )
  LSpec.itCheck "guard_032: entry stub non-empty type args rejected" (fun () =>
    checkCertifiedBindings23EntryStubs
      [mkEntryStubFn 0 ["x"] (.call "Blake3::hash" (some [.field]) [.var "x"])]
      [(0, "Blake3::hash")] == false
  )
  LSpec.itCheck "guard_033: entry stub duplicate fn definition rejected" (fun () =>
    checkCertifiedBindings23EntryStubs
      [mkEntryStubFn 0 ["x"] (.call "Blake3::hash" (some []) [.var "x"]),
       mkEntryStubFn 0 ["x"] (.call "Blake3::hash" (some []) [.var "x"])]
      [(0, "Blake3::hash")] == false
  )
  LSpec.itCheck "guard_034: entry stub missing fn rejected" (fun () =>
    checkCertifiedBindings23EntryStubs [] [(0, "Blake3::hash")] == false
  )

end CertifiedBindings23Section

/-! ## 4. `IxCCAiur.Driver` (43 checks) -/

namespace DriverSection
open IxCC.AiurBackend.Driver

def suite : LSpec.Spec := LSpec.describe "Driver" do
  LSpec.itCheck "guard_001: AutoGroupPolicy conservative" (fun () =>
    AutoGroupPolicy.ofString? "conservative" == some .conservative
  )
  LSpec.itCheck "guard_002: AutoGroupPolicy balanced" (fun () =>
    AutoGroupPolicy.ofString? "balanced" == some .balanced
  )
  LSpec.itCheck "guard_003: AutoGroupPolicy shrink" (fun () =>
    AutoGroupPolicy.ofString? "shrink" == some .shrink
  )
  LSpec.itCheck "guard_004: AutoGroupPolicy gpu" (fun () =>
    AutoGroupPolicy.ofString? "gpu" == some .gpu
  )
  LSpec.itCheck "guard_005: AutoGroupPolicy unknown" (fun () =>
    AutoGroupPolicy.ofString? "unknown" == none
  )
  LSpec.itCheck "guard_006: autoGroupLibraryEligible Blake3::hash_blocks" (fun () =>
    autoGroupLibraryEligible "Blake3::hash_blocks" == false
  )
  LSpec.itCheck "guard_007: autoGroupLibraryEligible Blake3::take_block" (fun () =>
    autoGroupLibraryEligible "Blake3::take_block" == false
  )
  LSpec.itCheck "guard_008: autoGroupLibraryEligible KernelPrim::klimbs_add" (fun () =>
    autoGroupLibraryEligible "KernelPrim::klimbs_add" == true
  )
  LSpec.itCheck "guard_009: autoGroupLibraryEligible Blake3::compress" (fun () =>
    autoGroupLibraryEligible "Blake3::compress" == false
  )
  LSpec.itCheck "guard_010: autoGroupLibraryEligible StarkIO::read_byte_stream" (fun () =>
    autoGroupLibraryEligible "StarkIO::read_byte_stream" == false
  )
  LSpec.itCheck "guard_011: autoGroupLibraryEligible IxVMIO::read_claim" (fun () =>
    autoGroupLibraryEligible "IxVMIO::read_claim" == false
  )
  LSpec.itCheck "guard_012: autoGroupLibraryEligible KzgIO::read_proof" (fun () =>
    autoGroupLibraryEligible "KzgIO::read_proof" == false
  )
  LSpec.itCheck "guard_013: AutoGroupProfile.foldRepresentatives" (fun () =>
    let rows : Std.HashMap String Nat :=
      (({} : Std.HashMap String Nat).insert "Prog::rep" 1000).insert "Prog::dup" 600
        |>.insert "Prog::a1" 50 |>.insert "Prog::a2" 60
    let repOf : String → String
      | "Prog::dup" => "Prog::rep"
      | "Prog::a1" => "Prog::rep2"
      | "Prog::a2" => "Prog::rep2"
      | s => s
    let folded := ({ rows? := some rows } : AutoGroupProfile).foldRepresentatives repOf
    match folded.rows? with
    | some m => m.getD "Prog::rep" 0 == 1000 && m.getD "Prog::rep2" 0 == 110
    | none => false
  )
  LSpec.itCheck "guard_014: buildAutoGroupsWithPolicy across conservative/balanced/shrink" (fun () =>
    let chips : List (String × Nat × Nat × Nat) :=
      [ ("Prog::main0", 16, 1, 0)
      , ("Blake3::compress", 803, 417, 0)
      , ("Blake3::hash_blocks", 192, 8, 8)
      , ("StarkIO::read_byte_stream", 36, 7, 8)
      , ("KernelPrim::klimbs_add", 192, 8, 8)
      , ("KernelPrim::klimbs_sub", 164, 9, 4)
      , ("Prog::f1", 40, 2, 0)
      , ("Prog::f2", 95, 3, 0)
      , ("Prog::f3", 120, 0, 0)
      , ("Prog::f4", 180, 10, 0) ]
    let entries := ["Prog::main0"]
    let gCons := buildAutoGroupsWithPolicy .conservative entries chips []
    let gBal := buildAutoGroupsWithPolicy .balanced entries chips []
    let gShr := buildAutoGroupsWithPolicy .shrink entries chips []
    let allMembers (gs : List (String × List String)) : List String := gs.flatMap Prod.snd
    let noForbidden (gs : List (String × List String)) : Bool :=
      let ms := allMembers gs
      !ms.contains "Prog::main0" && !ms.contains "Blake3::compress" &&
        !ms.contains "Blake3::hash_blocks" && !ms.contains "StarkIO::read_byte_stream"
    noForbidden gCons && noForbidden gBal && noForbidden gShr &&
      !(allMembers gCons).contains "KernelPrim::klimbs_add" &&
      (allMembers gBal).contains "KernelPrim::klimbs_add" &&
      (allMembers gShr).contains "KernelPrim::klimbs_add" &&
      (allMembers gShr).contains "Prog::f3" &&
      gShr.length == 1 && (allMembers gShr).length == 6
  )
  LSpec.itCheck "guard_015: mismatched maxDeg chips stay ungrouped unprofiled" (fun () =>
    let chips : List (String × Nat × Nat × Nat) :=
      [("Prog::a", 40, 2, 0), ("Prog::b", 40, 2, 0)]
    let metrics : Std.HashMap String ChipGroupMetrics :=
      ({} : Std.HashMap String ChipGroupMetrics)
        |>.insert "Prog::a" { maxDeg := 3, shared := 40 }
        |>.insert "Prog::b" { maxDeg := 5, shared := 40 }
    let gBal := buildAutoGroupsWithPolicy .balanced [] chips [] (chipMetrics := metrics)
    let gShr := buildAutoGroupsWithPolicy .shrink [] chips [] (chipMetrics := metrics)
    gBal.all (fun (_, ms) => ms.length < 2) && gShr.all (fun (_, ms) => ms.length < 2)
  )
  LSpec.itCheck "guard_016: estW1=750 rejected by balanced, accepted by shrink" (fun () =>
    let chips : List (String × Nat × Nat × Nat) :=
      [("Prog::w1", 500, 4, 0), ("Prog::w2", 500, 4, 0)]
    let metrics : Std.HashMap String ChipGroupMetrics :=
      ({} : Std.HashMap String ChipGroupMetrics)
        |>.insert "Prog::w1" { maxDeg := 3, shared := 200, privLifted := 275 }
        |>.insert "Prog::w2" { maxDeg := 3, shared := 200, privLifted := 275 }
    let gBal := buildAutoGroupsWithPolicy .balanced [] chips [] (chipMetrics := metrics)
    let gShr := buildAutoGroupsWithPolicy .shrink [] chips [] (chipMetrics := metrics)
    gBal.all (fun (_, ms) => ms.length < 2) && gShr.any (fun (_, ms) => ms.length == 2)
  )
  LSpec.itCheck "guard_017: jpParentFunChip? Prog::j7_34" (fun () =>
    jpParentFunChip? "Prog::j7_34" == some "Prog::f7"
  )
  LSpec.itCheck "guard_018: jpParentFunChip? Prog::j245_551" (fun () =>
    jpParentFunChip? "Prog::j245_551" == some "Prog::f245"
  )
  LSpec.itCheck "guard_019: jpParentFunChip? Prog::f7" (fun () =>
    jpParentFunChip? "Prog::f7" == none
  )
  LSpec.itCheck "guard_020: jpParentFunChip? Blake3::compress" (fun () =>
    jpParentFunChip? "Blake3::compress" == none
  )
  LSpec.itCheck "guard_021: isProgRuntimeHelper Prog::check_u56" (fun () =>
    isProgRuntimeHelper "Prog::check_u56" == true
  )
  LSpec.itCheck "guard_022: isProgRuntimeHelper Prog::divmod_256_56" (fun () =>
    isProgRuntimeHelper "Prog::divmod_256_56" == true
  )
  LSpec.itCheck "guard_023: isProgRuntimeHelper Prog::_ixvm_stream_to_D3" (fun () =>
    isProgRuntimeHelper "Prog::_ixvm_stream_to_D3" == true
  )
  LSpec.itCheck "guard_024: isProgRuntimeHelper Prog::f7" (fun () =>
    isProgRuntimeHelper "Prog::f7" == false
  )
  LSpec.itCheck "guard_025: isProgRuntimeHelper Prog::j7_34" (fun () =>
    isProgRuntimeHelper "Prog::j7_34" == false
  )
  LSpec.itCheck "guard_026: isProgRuntimeHelper Prog::main0" (fun () =>
    isProgRuntimeHelper "Prog::main0" == false
  )
  LSpec.itCheck "guard_027: isProgRuntimeHelper Prog::_aggregation_range_inputs" (fun () =>
    isProgRuntimeHelper "Prog::_aggregation_range_inputs" == false
  )
  LSpec.itCheck "guard_028: staticHotChipsOf classifies recursive/helper chips" (fun () =>
    let mkChip (nm : String) (cols : Nat) (callees : List String) : Aiur.Circuit.Chip F :=
      { name := nm, inputs := [], output := .field (.const 0), numVars := cols
        constraints := [], memory := []
        sends := callees.map fun dst =>
          { channel := dst, args := [], result := .field 0, enable := .const 1 } }
    let sysChips : List (Aiur.Circuit.Chip F) :=
      [ mkChip "Prog::f1" 20 ["Prog::f1", "Prog::f2"]
      , mkChip "Prog::f2" 30 []
      , mkChip "Prog::j2_0" 28 []
      , mkChip "Prog::check_u56" 9 []
      , mkChip "Prog::f50" 120 ["Prog::f50", "Prog::f99"]
      , mkChip "Prog::f99" 200 [] ]
    let hot := staticHotChipsOf sysChips
    hot.contains "Prog::f1" &&
      hot.contains "Prog::f2" &&
      hot.contains "Prog::j2_0" &&
      hot.contains "Prog::check_u56" &&
      !hot.contains "Prog::f50" &&
      !hot.contains "Prog::f99"
  )
  LSpec.itCheck "guard_029: balanced isolates hot chips while shrink segregates hot/cold" (fun () =>
    let chips : List (String × Nat × Nat × Nat) :=
      [ ("Prog::hot1", 28, 2, 0)
      , ("Prog::hot2", 30, 2, 0)
      , ("Prog::cold1", 30, 2, 0)
      , ("Prog::cold2", 32, 2, 0) ]
    let hot : Std.HashSet String := ({} : Std.HashSet String) |>.insert "Prog::hot1" |>.insert "Prog::hot2"
    let gBal := buildAutoGroupsWithPolicy .balanced [] chips [] (hotChips := hot)
    let gShr := buildAutoGroupsWithPolicy .shrink [] chips [] (hotChips := hot)
    let balMembers := gBal.flatMap Prod.snd
    !balMembers.contains "Prog::hot1" && !balMembers.contains "Prog::hot2" &&
      balMembers.contains "Prog::cold1" && balMembers.contains "Prog::cold2" &&
      gShr.length == 2 &&
      gShr.all (fun (_, ms) =>
        (ms.all (hot.contains ·)) || (ms.all (!hot.contains ·)))
  )
  LSpec.itCheck "guard_030: parseProfileRowsJson callables format" (fun () =>
    match parseProfileRowsJson
        "{\"callables\":[{\"callable\":\"Prog::f3\",\"rows\":33230},{\"callable\":\"Prog::f9\",\"rows\":12}]}" with
    | .ok m => m.getD "Prog::f3" 0 == 33230 && m.getD "Prog::f9" 0 == 12 && m.getD "Prog::missing" 0 == 0
    | .error _ => false
  )
  LSpec.itCheck "guard_031: parseProfileRowsJson circuits format" (fun () =>
    match parseProfileRowsJson
        "{\"circuits\":[{\"name\":\"Prog::f4\",\"real_rows\":48000}]}" with
    | .ok m => m.getD "Prog::f4" 0 == 48000
    | .error _ => false
  )
  LSpec.itCheck "guard_032: parseProfileRowsJson flat map format" (fun () =>
    match parseProfileRowsJson "{\"Prog::f7\":4114}" with
    | .ok m => m.getD "Prog::f7" 0 == 4114
    | .error _ => false
  )
  LSpec.itCheck "guard_033: parseProfileRowsJson rejects empty object" (fun () =>
    (parseProfileRowsJson "{}").isOk == false
  )
  LSpec.itCheck "guard_034: parseProfileRowsJson rejects malformed JSON" (fun () =>
    (parseProfileRowsJson "not json").isOk == false
  )
  LSpec.itCheck "guard_035: profile-guided cold/warm packing and ultra-hot isolation" (fun () =>
    let chips : List (String × Nat × Nat × Nat) :=
      [ ("Prog::c1", 50, 2, 0), ("Prog::c2", 50, 2, 0), ("Prog::c3", 50, 2, 0)
      , ("Prog::w1", 50, 2, 0), ("Prog::w2", 52, 2, 0)
      , ("Prog::h_fast", 30, 2, 0), ("Prog::h_mid1", 30, 2, 0), ("Prog::h_mid2", 31, 2, 0) ]
    let metrics : Std.HashMap String ChipGroupMetrics :=
      ({} : Std.HashMap String ChipGroupMetrics)
        |>.insert "Prog::c1" { maxDeg := 3, shared := 35, privLifted := 25 }
        |>.insert "Prog::c2" { maxDeg := 3, shared := 35, privLifted := 25 }
        |>.insert "Prog::c3" { maxDeg := 3, shared := 35, privLifted := 25 }
    let rowMap : Std.HashMap String Nat :=
      ({} : Std.HashMap String Nat)
        |>.insert "Prog::c1" 1 |>.insert "Prog::c2" 2 |>.insert "Prog::c3" 3
        |>.insert "Prog::w1" 100 |>.insert "Prog::w2" 120
        |>.insert "Prog::h_fast" 200000 |>.insert "Prog::h_mid1" 1000 |>.insert "Prog::h_mid2" 1200
    let prof : AutoGroupProfile := { rows? := some rowMap }
    let gBal := buildAutoGroupsWithPolicy .balanced [] chips [] (chipMetrics := metrics) (profile := prof)
    let gShr := buildAutoGroupsWithPolicy .shrink [] chips [] (chipMetrics := metrics) (profile := prof)
    let balColdGrouped := gBal.any fun (_, ms) =>
      ms.contains "Prog::c1" && ms.contains "Prog::c2" && ms.contains "Prog::c3"
    let balWarmGrouped := gBal.any fun (_, ms) =>
      ms.contains "Prog::w1" && ms.contains "Prog::w2"
    let balNoUltraHot := (gBal.flatMap Prod.snd).all fun nm => nm != "Prog::h_fast"
    let shrMidHotPaired := gShr.any fun (_, ms) =>
      ms.contains "Prog::h_mid1" && ms.contains "Prog::h_mid2" && !ms.contains "Prog::h_fast"
    balColdGrouped && balWarmGrouped && balNoUltraHot && shrMidHotPaired
  )
  LSpec.itCheck "guard_036: parseProfileRowsJson function_rows aggregation" (fun () =>
    match parseProfileRowsJson
        "{\"function_rows\":[{\"name\":\"Prog::f153\",\"chip\":\"Prog::f153\",\"rows\":120000},{\"name\":\"Prog::j68_279\",\"chip\":\"Prog::j68_279\",\"rows\":5000},{\"name\":\"Prog::j68_280\",\"chip\":\"Prog::j68_279\",\"rows\":167340},{\"name\":\"Prog::f10\",\"rows\":40}]}" with
    | .ok m => m.getD "Prog::f153" 0 == 120000 && m.getD "Prog::j68_279" 0 == 172340 &&
        m.getD "Prog::j68_280" 0 == 167340 && m.getD "Prog::f10" 0 == 40
    | .error _ => false
  )
  LSpec.itCheck "guard_037: profile-guided grouping releases non-host schedule groups" (fun () =>
    let chips : List (String × Nat × Nat × Nat) :=
      [ ("Prog::_ixvm_read_params_D6", 20, 4, 0)
      , ("Prog::_ixvm_read_digest_D0", 20, 4, 0)
      , ("Prog::hot_wire", 40, 4, 0)
      , ("Prog::cold_wire", 40, 4, 0)
      , ("Prog::cold_trie", 42, 4, 0)
      , ("Prog::solo_warm", 300, 4, 0) ]
    let existing : List (String × List String) :=
      [ ("ixvm_params_host", ["Prog::_ixvm_read_params_D6", "Prog::_ixvm_read_digest_D0"])
      , ("ixvm_wire", ["Prog::hot_wire", "Prog::cold_wire"])
      , ("ixvm_trie", ["Prog::cold_trie"]) ]
    let rowMap : Std.HashMap String Nat :=
      ({} : Std.HashMap String Nat)
        |>.insert "Prog::_ixvm_read_params_D6" 19
        |>.insert "Prog::_ixvm_read_digest_D0" 60000
        |>.insert "Prog::hot_wire" 120000
        |>.insert "Prog::cold_wire" 100
        |>.insert "Prog::cold_trie" 200
        |>.insert "Prog::solo_warm" 20000
    let prof : AutoGroupProfile :=
      { rows? := some rowMap, hotRowThreshold := 80000, coldRowThreshold := 10000 }
    let gs := buildAutoGroupsWithPolicy .balanced [] chips existing (profile := prof)
    let allMembers := gs.flatMap Prod.snd
    let keepsHost := gs.any fun (nm, ms) =>
      nm == "ixvm_params_host" && ms == ["Prog::_ixvm_read_params_D6", "Prog::_ixvm_read_digest_D0"]
    let coldPacked := gs.any fun (_, ms) =>
      ms.contains "Prog::cold_wire" && ms.contains "Prog::cold_trie" && ms.length == 2
    let hotIsolated := !allMembers.contains "Prog::hot_wire"
    let noDummyC2 := !allMembers.contains "Prog::solo_warm"
    keepsHost && coldPacked && hotIsolated && noDummyC2
  )
  LSpec.itCheck "guard_038: profile-guided grouping isolates uninvoked chips" (fun () =>
    let chips : List (String × Nat × Nat × Nat) :=
      [ ("Prog::u1", 50, 2, 0), ("Prog::u2", 55, 3, 0)
      , ("Prog::c1", 50, 2, 0), ("Prog::c2", 52, 2, 0) ]
    let rowMap : Std.HashMap String Nat :=
      ({} : Std.HashMap String Nat)
        |>.insert "Prog::c1" 10 |>.insert "Prog::c2" 20
    let prof : AutoGroupProfile := { rows? := some rowMap }
    let gs := buildAutoGroupsWithPolicy .balanced [] chips [] (profile := prof)
    let uninvIsolated := gs.any fun (_, ms) =>
      ms.contains "Prog::u1" && ms.contains "Prog::u2" && ms.length == 2
    let coldIsolated := gs.any fun (_, ms) =>
      ms.contains "Prog::c1" && ms.contains "Prog::c2" && ms.length == 2
    uninvIsolated && coldIsolated
  )
  LSpec.itCheck "guard_039: per-shard ixvm-grouping-profile/1 parsing and hot slack-filling" (fun () =>
    let shardJson :=
      "{\"format\":\"ixvm-grouping-profile/1\"," ++
      "\"chip_names\":[\"Prog::hotA\",\"Prog::hotB\",\"Prog::hotNarrow\",\"Prog::hotWide\"]," ++
      "\"shards\":[" ++
        "{\"shard_id\":0,\"chip_rows\":[[0,9000],[1,6000],[2,9000],[3,9000]]}," ++
        "{\"shard_id\":1,\"chip_rows\":[[0,6000],[1,9000],[2,6000],[3,6000]]}]}"
    match parseProfileShardsJson shardJson with
    | .error _ => false
    | .ok (rows, some (nShards, sMap)) =>
      let chips : List (String × Nat × Nat × Nat) :=
        [ ("Prog::hotA", 80, 2, 0)
        , ("Prog::hotB", 84, 2, 0)
        , ("Prog::hotNarrow", 32, 2, 0)
        , ("Prog::hotWide", 200, 2, 0) ]
      let metrics : Std.HashMap String ChipGroupMetrics :=
        ({} : Std.HashMap String ChipGroupMetrics)
          |>.insert "Prog::hotA" { maxDeg := 3, shared := 74, privLifted := 6 }
          |>.insert "Prog::hotB" { maxDeg := 3, shared := 78, privLifted := 6 }
          |>.insert "Prog::hotNarrow" { maxDeg := 3, shared := 28, privLifted := 4 }
          |>.insert "Prog::hotWide" { maxDeg := 3, shared := 190, privLifted := 10 }
      let prof : AutoGroupProfile :=
        { rows? := some rows, shardRows? := some sMap, numShards := nShards }
      let gs := buildAutoGroupsWithPolicy .balanced [] chips [] (chipMetrics := metrics) (profile := prof)
      let allMembers := gs.flatMap Prod.snd
      let hotPaired := gs.any fun (_, ms) =>
        ms.contains "Prog::hotA" && ms.contains "Prog::hotB" && ms.length == 2
      nShards == 2 &&
        rows.getD "Prog::hotA" 0 == 15000 &&
        hotPaired &&
        !allMembers.contains "Prog::hotNarrow" &&
        !allMembers.contains "Prog::hotWide"
    | .ok (_, none) => false
  )
  LSpec.itCheck "guard_039b: non-Po2 candidate lanes and per-shard multiShardFftCost" (fun () =>
    let all8 := Aiur.Optimized.Vectorize.allCandidateLanesForMax 8
    let pow8 := Aiur.Optimized.Vectorize.candidateLanesForMax 8
    let shards : Array Nat := #[100000, 100000, 0, 50000]
    let c1 := Aiur.Optimized.Vectorize.multiShardFftCost 40 15 2 shards 1 2 5
    let c3 := Aiur.Optimized.Vectorize.multiShardFftCost 120 45 2 shards 3 2 5
    let c4 := Aiur.Optimized.Vectorize.multiShardFftCost 160 60 2 shards 4 2 5
    -- For raw = 100k (padded 131072), K=3 gives ceil(100k/3) = 33334 -> padded 65536 (wait: 32768 < 33334);
    -- for raw = 96000, K=3 gives 32000 -> padded 32768 (4x height drop for 3x width!), strictly beating K=4!
    let shards3 : Array Nat := #[96000, 96000]
    let k3 := Aiur.Optimized.Vectorize.multiShardFftCost 120 45 2 shards3 3 2 5
    let k4 := Aiur.Optimized.Vectorize.multiShardFftCost 160 60 2 shards3 4 2 5
    all8 == [8, 7, 6, 5, 4, 3, 2] &&
      pow8 == [8, 4, 2] &&
      c1 > 0 && c3 > 0 && c4 > 0 &&
      k3 < k4
  )
  LSpec.itCheck "guard_040: selector-free 1-member C2 candidates for branching solo chips" (fun () =>
    let chips : List (String × Nat × Nat × Nat) :=
      [ ("Prog::branch_solo", 200, 6, 0)
      , ("Prog::straight_solo", 200, 6, 0)
      , ("Prog::pinned_solo", 200, 6, 0) ]
    let metrics : Std.HashMap String ChipGroupMetrics :=
      ({} : Std.HashMap String ChipGroupMetrics)
        |>.insert "Prog::branch_solo" { maxDeg := 3, shared := 180, privLifted := 20, nodes := 400, zeros := 30 }
        |>.insert "Prog::straight_solo" { maxDeg := 3, shared := 180, privLifted := 20, nodes := 400, zeros := 0 }
        |>.insert "Prog::pinned_solo" { maxDeg := 3, shared := 180, privLifted := 20, nodes := 400, zeros := 30 }
    let rowMap : Std.HashMap String Nat :=
      ({} : Std.HashMap String Nat)
        |>.insert "Prog::branch_solo" 400000
        |>.insert "Prog::straight_solo" 400000
        |>.insert "Prog::pinned_solo" 400000
    let pinned : Std.HashSet String := ({} : Std.HashSet String).insert "Prog::pinned_solo"
    let prof : AutoGroupProfile := { rows? := some rowMap }
    let gs := buildAutoGroupsWithPolicy .balanced [] chips [] (chipMetrics := metrics)
      (pinnedSingletons := pinned) (profile := prof)
    gs.any (fun (g, ms) => g.startsWith "Prog::auto_balanced_c2_" && ms == ["Prog::branch_solo"]) &&
      !(gs.flatMap Prod.snd).contains "Prog::straight_solo" &&
      !(gs.flatMap Prod.snd).contains "Prog::pinned_solo"
  )
  LSpec.itCheck "guard_041: profiled balanced unifies cold deg<=3/deg>3 under cap5 while isolating hot" (fun () =>
    let chips : List (String × Nat × Nat × Nat) :=
      [ ("Prog::cold_d3", 65, 8, 0)
      , ("Prog::cold_d5", 63, 8, 0)
      , ("Prog::hot_d3", 65, 8, 0)
      , ("Prog::hot_d5", 63, 8, 0) ]
    let metrics : Std.HashMap String ChipGroupMetrics :=
      ({} : Std.HashMap String ChipGroupMetrics)
        |>.insert "Prog::cold_d3"
            { maxDeg := 3, shared := 40, privLifted := 25, shared5 := 63, privLifted5 := 2, hasCap5 := true, nodes := 400, zeros := 20 }
        |>.insert "Prog::cold_d5"
            { maxDeg := 5, shared := 60, privLifted := 3, shared5 := 60, privLifted5 := 3, hasCap5 := true, nodes := 400, zeros := 20 }
        |>.insert "Prog::hot_d3"
            { maxDeg := 3, shared := 40, privLifted := 25, shared5 := 63, privLifted5 := 2, hasCap5 := true, nodes := 400, zeros := 20 }
        |>.insert "Prog::hot_d5"
            { maxDeg := 5, shared := 60, privLifted := 3, shared5 := 60, privLifted5 := 3, hasCap5 := true, nodes := 400, zeros := 20 }
    let rows : Std.HashMap String Nat :=
      ({} : Std.HashMap String Nat)
        |>.insert "Prog::cold_d3" 160
        |>.insert "Prog::cold_d5" 160
        |>.insert "Prog::hot_d3" 640000
        |>.insert "Prog::hot_d5" 640000
    let sMap : Std.HashMap String (Array Nat) :=
      ({} : Std.HashMap String (Array Nat))
        |>.insert "Prog::cold_d3" #[20, 20, 20, 20, 20, 20, 20, 20]
        |>.insert "Prog::cold_d5" #[20, 20, 20, 20, 20, 20, 20, 20]
        |>.insert "Prog::hot_d3" #[80000, 80000, 80000, 80000, 80000, 80000, 80000, 80000]
        |>.insert "Prog::hot_d5" #[80000, 80000, 80000, 80000, 80000, 80000, 80000, 80000]
    let prof : AutoGroupProfile := { rows? := some rows, shardRows? := some sMap, numShards := 8 }
    let gs := buildAutoGroupsWithPolicy .balanced [] chips [] (chipMetrics := metrics) (profile := prof)
    let coldMerged := gs.any fun (_, ms) =>
      ms.contains "Prog::cold_d3" && ms.contains "Prog::cold_d5" && ms.length == 2
    let hotMerged := gs.any fun (_, ms) =>
      ms.contains "Prog::hot_d3" && ms.contains "Prog::hot_d5"
    coldMerged && !hotMerged
  )
  LSpec.itCheck "guard_042: checkIxvmProfile accepts known chip names" (fun () =>
    (checkIxvmProfile ["a", "b"] (Std.HashMap.ofList [("b", 12)])).isOk
  )
  LSpec.itCheck "guard_043: checkIxvmProfile rejects stale chip names" (fun () =>
    !(checkIxvmProfile ["a"] (Std.HashMap.ofList [("b", 12)])).isOk
  )

end DriverSection

/-! ## 5. `IxCCAiur.CertifiedBuild` (89 checks) -/

namespace CertifiedBuildSection
open IxCC.AiurBackend
open IxCC.AiurBackend.CertifiedBuild

private def ixvmBlake3RowCapPin : RowCapPin := {
  rowCap := 2 ^ 30
  fuelEraseMin := 2 ^ 55
  inlinedFnCount := 3394
  maxExpandDepth := 5
  inlineFuse := false
  bindSlope := 63
  bindSlack := 256
  certifiedBuild := true
  certifiedArtifact := true
  staticHfuelOk := true
}

private def depthOverflowPin : RowCapPin := {
  rowCap := 2 ^ 39
  fuelEraseMin := 2 ^ 63
  inlinedFnCount := 16384
  maxExpandDepth := 8
  inlineFuse := false
  bindSlope := 63
  bindSlack := 256
  certifiedBuild := true
  certifiedArtifact := true
  staticHfuelOk := true
}

private def validRowCapPinFields : List (String × Lean.Json) := [
  ("format", Lean.toJson "ixcc-aiur-pin/1"),
  ("certified_build", Lean.toJson true),
  ("certified_artifact", Lean.toJson true),
  ("const_fold", Lean.toJson false),
  ("inline_fuse", Lean.toJson false),
  ("fuel_erase_min", Lean.toJson (2 ^ 55 : Nat)),
  ("inlined_fn_count", Lean.toJson (3394 : Nat)),
  ("max_expand_depth", Lean.toJson (5 : Nat)),
  ("row_cap", Lean.toJson (2 ^ 30 : Nat)),
  ("static_hfuel_ok", Lean.toJson true),
  ("bind_slope", Lean.toJson (63 : Nat)),
  ("bind_slack", Lean.toJson (256 : Nat)),
  ("ptr_slope", Lean.toJson (0 : Nat)),
  ("ptr_slack", Lean.toJson (0 : Nat)),
  ("rom_depth", Lean.toJson (0 : Nat)),
  ("u32_d", Lean.toJson (0 : Nat))
]

private def ixvmFusedRowCapPin : RowCapPin := {
  rowCap := 2 ^ 37
  fuelEraseMin := 2 ^ 61
  inlinedFnCount := 3394
  maxExpandDepth := 5
  inlineFuse := true
  bindSlope := 63
  bindSlack := 256
  u32D := 16
  certifiedBuild := true
  certifiedArtifact := true
  staticHfuelOk := true
  constFold := true
}

private def p12AddrA : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "p12-addr-a".toUTF8
private def p12AddrB : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "p12-addr-b".toUTF8

private def mkSingleNameMeta (nm : String) : ByteArray :=
  let z64 : ByteArray := ByteArray.mk (Array.replicate 64 0)
  let sBytes := nm.toUTF8
  ByteArray.mk #[1] ++ z64 ++ ByteArray.mk #[1] ++ z64 ++
    ByteArray.mk #[UInt8.ofNat sBytes.size] ++ sBytes ++
    ByteArray.mk #[1, 0, 0, 0, 0]

private def mkSingleConstEnv (addr : IxCC.Ixon.Address) (nm? : Option String) : IxCC.Ixon.V3.Env :=
  { consts := ({} : IxCC.Src.AddrMap ByteArray).insert addr ByteArray.empty
    metadata := match nm? with | some nm => mkSingleNameMeta nm | none => ByteArray.empty }

private def mkArity2Src (addr : IxCC.Ixon.Address) : IxCC.Src.Program :=
  { IxCC.Src.Program.ofConsts [
      { ref := default
        addr := addr
        decl := .axio true 0 (.pi {} (.sort .zero) (.pi {} (.sort .zero) (.sort .zero))) }
    ] with roots := [(addr, 0)] }

private def mkArity2Fir : IxCC.Fir.Program :=
  { funs := IxCC.Src.NatMap.ofDense [
      { key := .const 0 []
        params := [(0, default), (1, default)]
        body := .ret .erased }
    ]
    size := 1
    exports := [0]
    ctors := []
    known := default }

private def mkArity1Src (addr : IxCC.Ixon.Address) : IxCC.Src.Program :=
  { IxCC.Src.Program.ofConsts [
      { ref := default
        addr := addr
        decl := .axio true 0 (.pi {} (.sort .zero) (.sort .zero)) }
    ] with roots := [(addr, 0)] }

private def mkArity1Fir : IxCC.Fir.Program :=
  { funs := IxCC.Src.NatMap.ofDense [
      { key := .const 0 []
        params := [(0, default)]
        body := .ret .erased }
    ]
    size := 1
    exports := [0]
    ctors := []
    known := default }

private def f47CanonPrimIntAddAddr : IxCC.Ixon.Address :=
  (certifiedBindingCanonicalAddress? .primIntAdd).getD default

private def f47CanonPrimIntAddPin : CertifiedBindings23.CertifiedBindingPin :=
  { addr := f47CanonPrimIntAddAddr, kind := .primIntAdd }

private def f47EvilAddAddr : IxCC.Ixon.Address :=
  IxCC.Ixon.Address.blake3Pure "f47-evil-add-body".toUTF8

private def f47EvilAddPin : CertifiedBindings23.CertifiedBindingPin :=
  { addr := f47EvilAddAddr, kind := .primIntAdd }

private def f47UnpinnedBlake3Pin : CertifiedBindings23.CertifiedBindingPin :=
  { addr := p12AddrA, kind := .blake3Hash }

private def f47CanonAddEnvNamed : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv f47CanonPrimIntAddAddr (some "Ix.Kernel.primIntAdd")

private def f47CanonAddEnvAnon : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv f47CanonPrimIntAddAddr none

private def f47EvilAddEnvSpoofed : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv f47EvilAddAddr (some "Ix.Kernel.primIntAdd")

private def f47UnpinnedBlake3EnvSpoofed : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv p12AddrA (some "IxCCAiur.IxVM.blake3PureBytes")

private def f47CanonAddNamedMap : Std.HashMap String IxCC.Ixon.Address :=
  (({} : Std.HashMap String IxCC.Ixon.Address).insert "Ix.Kernel.primIntAdd" f47CanonPrimIntAddAddr)

private def f47CanonAddAddrToNames : Std.HashMap IxCC.Ixon.Address (List String) :=
  (({} : Std.HashMap IxCC.Ixon.Address (List String)).insert f47CanonPrimIntAddAddr ["Ix.Kernel.primIntAdd"])

private def f47EvilNameNamedMap : Std.HashMap String IxCC.Ixon.Address :=
  (({} : Std.HashMap String IxCC.Ixon.Address).insert "Evil.spoofed" f47CanonPrimIntAddAddr)

private def f47EvilNameAddrToNames : Std.HashMap IxCC.Ixon.Address (List String) :=
  (({} : Std.HashMap IxCC.Ixon.Address (List String)).insert f47CanonPrimIntAddAddr ["Evil.spoofed"])

private def f47CanonCodecAddr32Addr : IxCC.Ixon.Address :=
  (certifiedBindingCanonicalAddress? .codecReadAddr32).getD default

private def f47CanonCodecAddr32Pin : CertifiedBindings23.CertifiedBindingPin :=
  { addr := f47CanonCodecAddr32Addr, kind := .codecReadAddr32 }

private def f47CanonCodecAddr32EnvNamed : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv f47CanonCodecAddr32Addr (some "IxCCAiur.IxVM.Wire.parseAddrWords")

private def f47EvilCodecAddr32EnvSpoofed : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv f47EvilAddAddr (some "IxCCAiur.IxVM.Wire.parseAddrWords")

private def f47AcceptAllAddr : IxCC.Ixon.Address :=
  IxCC.Ixon.Address.blake3Pure "f47-trivial-acceptAll".toUTF8

private def f47FrontendParseAddr : IxCC.Ixon.Address :=
  IxCC.Ixon.Address.blake3Pure "f47-frontend-verifyParsePure".toUTF8

private def f47CanonVerifyEnv : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv canonicalIxvmVerifyRootAddress (some expectedCertifiedRootName)

private def f47AcceptAllSpoofedEnv : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv f47AcceptAllAddr (some expectedCertifiedRootName)

private def f47FrontendParseEnv : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv f47FrontendParseAddr (some "IxCCAiur.Frontend.verifyParsePure")

private def f5bPassingGeneral : GeneralCertifiedReport :=
  { shapeCheckCanonOk := true, noOpaqueOk := true, noGuessesOk := true, noCsimpOk := true,
    noArrayLimbOk := true, frontFirMatchesInputOk := true, noConstFoldOk := true,
    fuelEraseOk := true, deadFieldEraseOk := true, polyCloneOk := true, splitProgramOk := true,
    worldOk := true, unfusedOnlyOk := true, unfusedBigLoweredWorldOk := true, rootExportOk := true,
    ptrEqCtorBoundedOk := true, guessesCompleteOk := true, bigCoreOk := true,
    exportParamsOk := true, emptyBindingsOk := true, p4RootOk := true,
    certifiedBindingsAllowlistOk := true, fuelFloor55Ok := true }

private def mkPiType : Nat → IxCC.Src.Term
  | 0 => .sort .zero
  | n + 1 => .pi {} (.sort .zero) (mkPiType n)

private def mkArityNFrontFir (addr : IxCC.Ixon.Address) (arity : Nat) : IxCC.Recheck.FrontFir :=
  { src :=
      { IxCC.Src.Program.ofConsts [
          { ref := default
            addr := addr
            decl := .axio true 0 (mkPiType arity) }
        ] with roots := [(addr, 0)] }
    checked := default
    lam := default
    anf := default
    fir := mkArity1Fir }

private theorem checkFrontPureVerifyArity_17_ok :
    checkFrontPureVerifyArity (mkArityNFrontFir default 17) 0 0 = true := rfl

private theorem checkFrontPureVerifyArity_9_rejected :
    checkFrontPureVerifyArity (mkArityNFrontFir default 9) 0 0 = false := rfl

private theorem checkFrontPureVerifyArity_wrongRoot_rejected :
    checkFrontPureVerifyArity (mkArityNFrontFir default 17) 0 1 = false := rfl

def suite : LSpec.Spec := LSpec.describe "CertifiedBuild" do
  -- RowCapPin self-tests (40 checks)
  LSpec.itCheck "guard_001: ixvmBlake3RowCapPin.isValid" (fun () =>
    ixvmBlake3RowCapPin.isValid == true
  )
  LSpec.itCheck "guard_002: admitsLogicalRows 2^30" (fun () =>
    ixvmBlake3RowCapPin.admitsLogicalRows (2 ^ 30) == true
  )
  LSpec.itCheck "guard_003: refuses rows exceeding pinned row_cap" (fun () =>
    ixvmBlake3RowCapPin.admitsLogicalRows (2 ^ 30 + 1) == false
  )
  LSpec.itCheck "guard_004: admitsWeightedChipRows 4*2^28" (fun () =>
    ixvmBlake3RowCapPin.admitsWeightedChipRows [(2 ^ 28, 4)] == true
  )
  LSpec.itCheck "guard_005: refuses weighted chip rows 5*2^28" (fun () =>
    ixvmBlake3RowCapPin.admitsWeightedChipRows [(2 ^ 28, 5)] == false
  )
  LSpec.itCheck "guard_006: admitsStarkLogDegrees (29, 2)" (fun () =>
    ixvmBlake3RowCapPin.admitsStarkLogDegrees [(29, 2)] == true
  )
  LSpec.itCheck "guard_007: refuses STARK log-degrees (30, 2)" (fun () =>
    ixvmBlake3RowCapPin.admitsStarkLogDegrees [(30, 2)] == false
  )
  LSpec.itCheck "guard_008: forged rowCap 2^39 with blake3 bindSlope fails" (fun () =>
    ({ ixvmBlake3RowCapPin with rowCap := 2 ^ 39 }).isValid == false
  )
  LSpec.itCheck "guard_009: forged rowCap > 2^39 fails closed" (fun () =>
    ({ ixvmBlake3RowCapPin with rowCap := 2 ^ 39 + 1, bindSlope := 0, bindSlack := 0 }).isValid == false
  )
  LSpec.itCheck "guard_010: zero rowCap fails closed" (fun () =>
    ({ ixvmBlake3RowCapPin with rowCap := 0 }).isValid == false
  )
  LSpec.itCheck "guard_011: zero inlinedFnCount fails closed" (fun () =>
    ({ ixvmBlake3RowCapPin with inlinedFnCount := 0 }).isValid == false
  )
  LSpec.itCheck "guard_012: below-floor fuelEraseMin < 2^55 fails closed" (fun () =>
    ({ ixvmBlake3RowCapPin with fuelEraseMin := 2 ^ 55 - 1, bindSlope := 0, bindSlack := 0 }).isValid == false
  )
  LSpec.itCheck "guard_013: depthOverflowPin passes checkStaticHfuelParametric" (fun () =>
    checkStaticHfuelParametric false depthOverflowPin.rowCap depthOverflowPin.fuelEraseMin
      depthOverflowPin.inlinedFnCount depthOverflowPin.maxExpandDepth depthOverflowPin.bindSlope
      depthOverflowPin.bindSlack 0 0 0 0 == true
  )
  LSpec.itCheck "guard_014: depthOverflowPin rejected by RowCapPin.isValid" (fun () =>
    depthOverflowPin.isValid == false
  )
  LSpec.itCheck "guard_015: RowCapPin.fromPinJson accepts valid fields" (fun () =>
    (RowCapPin.fromPinJson (Lean.Json.mkObj validRowCapPinFields)).isOk == true
  )
  LSpec.itCheck "guard_016: RowCapPin.fromPinJson fails closed on omitted/null/bad clock fields" (fun () =>
    (["const_fold", "bind_slope", "bind_slack", "ptr_slope", "ptr_slack", "rom_depth", "u32_d"].all fun k =>
      !(RowCapPin.fromPinJson (Lean.Json.mkObj (validRowCapPinFields.filter (·.1 != k)))).isOk &&
      !(RowCapPin.fromPinJson (Lean.Json.mkObj ((validRowCapPinFields.filter (·.1 != k)) ++ [(k, .null)]))).isOk &&
      !(RowCapPin.fromPinJson (Lean.Json.mkObj ((validRowCapPinFields.filter (·.1 != k)) ++ [(k, Lean.toJson "bad")]))).isOk) == true
  )
  LSpec.itCheck "guard_017: constFold := true valid on ixvmBlake3RowCapPin" (fun () =>
    ({ ixvmBlake3RowCapPin with constFold := true }).isValid == true
  )
  LSpec.itCheck "guard_018: RowCapPin.fromPinJson accepts const_fold true" (fun () =>
    (RowCapPin.fromPinJson (Lean.Json.mkObj ((validRowCapPinFields.filter (·.1 != "const_fold")) ++ [("const_fold", Lean.toJson true)]))).isOk == true
  )
  LSpec.itCheck "guard_019: RowCapPin.fromPinJson accepts rom_depth_per_row 0" (fun () =>
    (RowCapPin.fromPinJson (Lean.Json.mkObj (validRowCapPinFields ++ [("rom_depth_per_row", Lean.toJson (0 : Nat))]))).isOk == true
  )
  LSpec.itCheck "guard_020: RowCapPin.fromPinJson rejects rom_depth_per_row 1" (fun () =>
    !(RowCapPin.fromPinJson (Lean.Json.mkObj (validRowCapPinFields ++ [("rom_depth_per_row", Lean.toJson (1 : Nat))]))).isOk == true
  )
  LSpec.itCheck "guard_021: RowCapPin.fromPinJson rejects bad rom_depth_per_row" (fun () =>
    !(RowCapPin.fromPinJson (Lean.Json.mkObj (validRowCapPinFields ++ [("rom_depth_per_row", Lean.toJson "bad")]))).isOk == true
  )
  LSpec.itCheck "guard_022: checkRomDepthPerRow zero ok" (fun () =>
    checkRomDepthPerRow (2 ^ 30) 0 0 (some 0) == true
  )
  LSpec.itCheck "guard_023: checkRomDepthPerRow zero mismatch" (fun () =>
    checkRomDepthPerRow (2 ^ 30) 0 0 (some 1) == false
  )
  LSpec.itCheck "guard_024: checkRomDepthPerRow 7 ok" (fun () =>
    checkRomDepthPerRow (2 ^ 30) 4 (2 ^ 30 * 7) (some 7) == true
  )
  LSpec.itCheck "guard_025: checkRomDepthPerRow 6 mismatch" (fun () =>
    checkRomDepthPerRow (2 ^ 30) 4 (2 ^ 30 * 7) (some 6) == false
  )
  LSpec.itCheck "guard_026: ixvmBlake3RowCapPin with romDepthPerRow? := some 0 valid" (fun () =>
    ({ ixvmBlake3RowCapPin with romDepthPerRow? := some 0 }).isValid == true
  )
  LSpec.itCheck "guard_027: ixvmBlake3RowCapPin with romDepthPerRow? := some 1 invalid" (fun () =>
    ({ ixvmBlake3RowCapPin with romDepthPerRow? := some 1 }).isValid == false
  )
  LSpec.itCheck "guard_028: checkStaticHfuelParametric constFold +1024 passes" (fun () =>
    checkStaticHfuelParametric false (2 ^ 30)
        (groupedClockBoundVal 3394 5 (2 ^ 30) 63 256 0 0 0 + 1024) 3394 5 63 256 0 0 0 0 true == true
  )
  LSpec.itCheck "guard_029: checkStaticHfuelParametric constFold +1023 fails" (fun () =>
    checkStaticHfuelParametric false (2 ^ 30)
        (groupedClockBoundVal 3394 5 (2 ^ 30) 63 256 0 0 0 + 1023) 3394 5 63 256 0 0 0 0 true == false
  )
  LSpec.itCheck "guard_030: ixvmFusedRowCapPin.isValid" (fun () =>
    ixvmFusedRowCapPin.isValid == true
  )
  LSpec.itCheck "guard_031: ixvmFusedRowCapPin admits 2^37" (fun () =>
    ixvmFusedRowCapPin.admitsLogicalRows (2 ^ 37) == true
  )
  LSpec.itCheck "guard_032: ixvmFusedRowCapPin refuses 2^37 + 1" (fun () =>
    ixvmFusedRowCapPin.admitsLogicalRows (2 ^ 37 + 1) == false
  )
  LSpec.itCheck "guard_033: checkGroupedCallDepthCap u32D = 16 ok" (fun () =>
    checkGroupedCallDepthCap (2 ^ 37) 3394 5 true 16 == true
  )
  LSpec.itCheck "guard_034: checkGroupedCallDepthCap u32D = 15 fails" (fun () =>
    checkGroupedCallDepthCap (2 ^ 37) 3394 5 true 15 == false
  )
  LSpec.itCheck "guard_035: checkGroupedCallDepthCap u32D = 0 fails" (fun () =>
    checkGroupedCallDepthCap (2 ^ 37) 3394 5 true 0 == false
  )
  LSpec.itCheck "guard_036: ixvmFusedRowCapPin u32D = 15 invalid" (fun () =>
    ({ ixvmFusedRowCapPin with u32D := 15 }).isValid == false
  )
  LSpec.itCheck "guard_037: ixvmFusedRowCapPin u32D = 0 invalid" (fun () =>
    ({ ixvmFusedRowCapPin with u32D := 0 }).isValid == false
  )
  LSpec.itCheck "guard_038: fused 2^39 passes checkStaticHfuelParametric at 2^63" (fun () =>
    checkStaticHfuelParametric true (2 ^ 39) (2 ^ 63) 3394 5 63 256 0 0 0 16 true == true
  )
  LSpec.itCheck "guard_039: fused 2^39 fails checkGroupedCallDepthCap (8x depth cap)" (fun () =>
    checkGroupedCallDepthCap (2 ^ 39) 3394 5 true 16 == false
  )
  LSpec.itCheck "guard_040: ixvmFusedRowCapPin 2^39 rejected by isValid" (fun () =>
    ({ ixvmFusedRowCapPin with rowCap := 2 ^ 39, fuelEraseMin := 2 ^ 63 }).isValid == false
  )
  -- Canonical address pin checks (5 checks)
  LSpec.itCheck "guard_041: canonicalIxvmVerifyRootAddressHex parses" (fun () =>
    (IxCC.Ixon.Address.fromString canonicalIxvmVerifyRootAddressHex).isSome
  )
  LSpec.itCheck "guard_042: canonicalIxvmVerifyRootAddress hex round-trip" (fun () =>
    canonicalIxvmVerifyRootAddress.toHex == canonicalIxvmVerifyRootAddressHex
  )
  LSpec.itCheck "guard_043: canonicalIxvmAllowlistDigestHex parses" (fun () =>
    (IxCC.Ixon.Address.fromString canonicalIxvmAllowlistDigestHex).isSome
  )
  LSpec.itCheck "guard_044: blake3Hash has no canonical address" (fun () =>
    certifiedBindingCanonicalAddress? .blake3Hash == none
  )
  LSpec.itCheck "guard_045: canonical allowlist addresses count, uniqueness, and hex round-trip" (fun () =>
    let parsed := CertifiedBindings23.all34CertifiedBindings.filterMap certifiedBindingCanonicalAddress?
    parsed.length == canonicalIxvmAllowlistCount &&
    parsed.eraseDups.length == canonicalIxvmAllowlistCount &&
    CertifiedBindings23.all34CertifiedBindings.all fun k =>
      match certifiedBindingCanonicalAddressHex? k, certifiedBindingCanonicalAddress? k with
      | none, none => true
      | some hex, some a => a.toHex == hex
      | _, _ => false
  )
  -- Allowlist hardening tests (41 checks)
  LSpec.itCheck "guard_046: strict allowlist accepts valid canonical lean_name entries" (fun () =>
    (parseCertifiedBindingsAllowlistStrictJson (Lean.Json.mkObj [
      ("format", .str CertifiedBindings23.certifiedBindingsAllowlistFormat),
      ("bindings", Lean.Json.arr #[
        Lean.Json.mkObj [
          ("address", .str p12AddrA.toHex),
          ("intrinsic", .str "blake3.hash"),
          ("lean_name", .str "IxCCAiur.IxVM.blake3PureBytes")
        ],
        Lean.Json.mkObj [
          ("address", .str p12AddrB.toHex),
          ("intrinsic", .str "blake3.hash_words"),
          ("lean_name", .str "IxCCAiur.IxVM.blake3PureWords")
        ]
      ])
    ])).isOk == true
  )
  LSpec.itCheck "guard_047: strict allowlist rejects identical duplicate address" (fun () =>
    (parseCertifiedBindingsAllowlistStrictJson (Lean.Json.mkObj [
      ("format", .str CertifiedBindings23.certifiedBindingsAllowlistFormat),
      ("bindings", Lean.Json.arr #[
        Lean.Json.mkObj [("address", .str p12AddrA.toHex), ("intrinsic", .str "blake3.hash")],
        Lean.Json.mkObj [("address", .str p12AddrA.toHex), ("intrinsic", .str "blake3.hash")]
      ])
    ])).isOk == false
  )
  LSpec.itCheck "guard_048: strict allowlist rejects conflicting duplicate address" (fun () =>
    (parseCertifiedBindingsAllowlistStrictJson (Lean.Json.mkObj [
      ("format", .str CertifiedBindings23.certifiedBindingsAllowlistFormat),
      ("bindings", Lean.Json.arr #[
        Lean.Json.mkObj [("address", .str p12AddrA.toHex), ("intrinsic", .str "blake3.hash")],
        Lean.Json.mkObj [("address", .str p12AddrA.toHex), ("intrinsic", .str "blake3.hash_words")]
      ])
    ])).isOk == false
  )
  LSpec.itCheck "guard_049: strict allowlist rejects duplicate symbol across addresses" (fun () =>
    (parseCertifiedBindingsAllowlistStrictJson (Lean.Json.mkObj [
      ("format", .str CertifiedBindings23.certifiedBindingsAllowlistFormat),
      ("bindings", Lean.Json.arr #[
        Lean.Json.mkObj [("address", .str p12AddrA.toHex), ("intrinsic", .str "blake3.hash")],
        Lean.Json.mkObj [("address", .str p12AddrB.toHex), ("intrinsic", .str "blake3.hash")]
      ])
    ])).isOk == false
  )
  LSpec.itCheck "guard_050: strict allowlist rejects unknown symbol" (fun () =>
    (parseCertifiedBindingsAllowlistStrictJson (Lean.Json.mkObj [
      ("format", .str CertifiedBindings23.certifiedBindingsAllowlistFormat),
      ("bindings", Lean.Json.arr #[
        Lean.Json.mkObj [("address", .str p12AddrA.toHex), ("intrinsic", .str "blake3.hash_proj")]
      ])
    ])).isOk == false
  )
  LSpec.itCheck "guard_051: strict allowlist rejects placeholder stub lean_name" (fun () =>
    (parseCertifiedBindingsAllowlistStrictJson (Lean.Json.mkObj [
      ("format", .str CertifiedBindings23.certifiedBindingsAllowlistFormat),
      ("bindings", Lean.Json.arr #[
        Lean.Json.mkObj [
          ("address", .str p12AddrA.toHex),
          ("intrinsic", .str "blake3.hash"),
          ("lean_name", .str "IxCCAiur.IxVM.Wire.blake3Hash")
        ]
      ])
    ])).isOk == false
  )
  LSpec.itCheck "guard_052: checkAllowlistDigest matching digest ok" (fun () =>
    (checkAllowlistDigest "p12-allowlist-bytes".toUTF8
      (some (IxCC.Ixon.Address.blake3Pure "p12-allowlist-bytes".toUTF8))).isOk == true
  )
  LSpec.itCheck "guard_053: checkAllowlistDigest mismatch fails" (fun () =>
    (checkAllowlistDigest "p12-allowlist-bytes".toUTF8 (some p12AddrA)).isOk == false
  )
  LSpec.itCheck "guard_054: parseHexDigest64 accepts a 128-hex address" (fun () =>
    p12AddrA.toHex.length == 128 &&
      (parseHexDigest64 "--certified-bindings-allowlist-digest" p12AddrA.toHex).isOk == true
  )
  LSpec.itCheck "guard_055: parseHexDigest64 rejects short and truncated addresses" (fun () =>
    let rejects := fun hex => (parseHexDigest64 "--certified-bindings-allowlist-digest" hex).isOk == false
    rejects "deadbeef" && rejects (p12AddrA.toHex.take 64).toString &&
      rejects (p12AddrA.toHex.take 127).toString
  )
  LSpec.itCheck "guard_056: synthetic metadata decodes canonical add name" (fun () =>
    ((IxCC.Src.AutoHints.extractNamedMap f47CanonAddEnvNamed).toOption.bind (·["Ix.Kernel.primIntAdd"]?)) ==
      some f47CanonPrimIntAddAddr
  )
  LSpec.itCheck "guard_057: synthetic metadata decodes spoofed evil add name" (fun () =>
    ((IxCC.Src.AutoHints.extractNamedMap f47EvilAddEnvSpoofed).toOption.bind (·["Ix.Kernel.primIntAdd"]?)) ==
      some f47EvilAddAddr
  )
  LSpec.itCheck "guard_058: wrong-bodied evilAdd rejected by validateAllowlistAgainstFront" (fun () =>
    (validateAllowlistAgainstFront [f47EvilAddPin] f47EvilAddEnvSpoofed
      (mkArity2Src f47EvilAddAddr) mkArity2Fir).isOk == false
  )
  LSpec.itCheck "guard_059: isCanonicalCertifiedBindingPin rejects evilAdd" (fun () =>
    (isCanonicalCertifiedBindingPin f47EvilAddAddr .primIntAdd) == false
  )
  LSpec.itCheck "guard_060: unpinned blake3Hash rejected by validateAllowlistAgainstFront" (fun () =>
    (validateAllowlistAgainstFront [f47UnpinnedBlake3Pin] f47UnpinnedBlake3EnvSpoofed
      (mkArity1Src p12AddrA) mkArity1Fir).isOk == false
  )
  LSpec.itCheck "guard_061: isCanonicalCertifiedBindingPin rejects blake3Hash" (fun () =>
    (isCanonicalCertifiedBindingPin p12AddrA .blake3Hash) == false
  )
  LSpec.itCheck "guard_062: canonical primIntAdd accepted by validateAllowlistAgainstFront" (fun () =>
    (validateAllowlistAgainstFront [f47CanonPrimIntAddPin] f47CanonAddEnvNamed
      (mkArity2Src f47CanonPrimIntAddAddr) mkArity2Fir).isOk == true
  )
  LSpec.itCheck "guard_063: canonical primIntAdd accepted by validateAllowlistPinAgainstFront" (fun () =>
    (validateAllowlistPinAgainstFront f47CanonAddEnvNamed
      (mkArity2Src f47CanonPrimIntAddAddr) mkArity2Fir f47CanonAddNamedMap f47CanonAddAddrToNames true
      f47CanonPrimIntAddPin).isOk == true
  )
  LSpec.itCheck "guard_064: canonical primIntAdd rejected when absent from env.consts" (fun () =>
    (validateAllowlistPinAgainstFront {} (mkArity2Src f47CanonPrimIntAddAddr) mkArity2Fir
      f47CanonAddNamedMap f47CanonAddAddrToNames true f47CanonPrimIntAddPin).isOk == false
  )
  LSpec.itCheck "guard_065: Stage B canonical codecReadAddr32 accepted" (fun () =>
    (validateAllowlistAgainstFront [f47CanonCodecAddr32Pin] f47CanonCodecAddr32EnvNamed
      (mkArity1Src f47CanonCodecAddr32Addr) mkArity1Fir).isOk == true
  )
  LSpec.itCheck "guard_066: Stage B spoofed codecReadAddr32 rejected" (fun () =>
    (validateAllowlistAgainstFront [{ addr := f47EvilAddAddr, kind := .codecReadAddr32 }]
      f47EvilCodecAddr32EnvSpoofed (mkArity1Src f47EvilAddAddr) mkArity1Fir).isOk == false
  )
  LSpec.itCheck "guard_067: anonymous env rejected by validateAllowlistPinAgainstFront" (fun () =>
    (validateAllowlistPinAgainstFront f47CanonAddEnvAnon
      (mkArity2Src f47CanonPrimIntAddAddr) mkArity2Fir {} {} false f47CanonPrimIntAddPin).isOk == false
  )
  LSpec.itCheck "guard_068: anonymous env rejected by validateAllowlistAgainstFront" (fun () =>
    (validateAllowlistAgainstFront [f47CanonPrimIntAddPin] f47CanonAddEnvAnon
      (mkArity2Src f47CanonPrimIntAddAddr) mkArity2Fir).isOk == false
  )
  LSpec.itCheck "guard_069: spoofed name map rejected by validateAllowlistPinAgainstFront" (fun () =>
    (validateAllowlistPinAgainstFront f47CanonAddEnvNamed
      (mkArity2Src f47CanonPrimIntAddAddr) mkArity2Fir f47EvilNameNamedMap f47EvilNameAddrToNames true
      f47CanonPrimIntAddPin).isOk == false
  )
  LSpec.itCheck "guard_070: spoofed acceptAll rejected by checkSrcEnvRootAddress" (fun () =>
    checkSrcEnvRootAddress f47AcceptAllSpoofedEnv (mkArity1Src f47AcceptAllAddr) 0
      (some canonicalIxvmVerifyRootAddress) == false
  )
  LSpec.itCheck "guard_071: spoofed acceptAll rejected by checkSrcEnvRootIdentity" (fun () =>
    checkSrcEnvRootIdentity f47AcceptAllSpoofedEnv [expectedCertifiedRootName]
      (mkArity1Src f47AcceptAllAddr) 0 expectedCertifiedRootName none == false
  )
  LSpec.itCheck "guard_072: non-default cutover root without explicit address resolves none" (fun () =>
    resolveExpectedCutoverRootAddress "IxCCAiur.Frontend.verifyParsePure" none == none
  )
  LSpec.itCheck "guard_073: non-default cutover root without explicit address rejected" (fun () =>
    checkSrcEnvRootIdentity f47FrontendParseEnv ["IxCCAiur.Frontend.verifyParsePure"]
      (mkArity1Src f47FrontendParseAddr) 0 "IxCCAiur.Frontend.verifyParsePure" none == false
  )
  LSpec.itCheck "guard_074: checkSrcEnvRootAddress none rejected" (fun () =>
    checkSrcEnvRootAddress f47CanonVerifyEnv (mkArity1Src canonicalIxvmVerifyRootAddress) 0 none == false
  )
  LSpec.itCheck "guard_075: default expectedCertifiedRootName resolves canonical address" (fun () =>
    resolveExpectedCutoverRootAddress expectedCertifiedRootName none == some canonicalIxvmVerifyRootAddress
  )
  LSpec.itCheck "guard_076: canonical root accepted by checkSrcEnvRootAddress" (fun () =>
    checkSrcEnvRootAddress f47CanonVerifyEnv (mkArity1Src canonicalIxvmVerifyRootAddress) 0
      (some canonicalIxvmVerifyRootAddress) == true
  )
  LSpec.itCheck "guard_077: canonical root accepted by default checkSrcEnvRootIdentity" (fun () =>
    checkSrcEnvRootIdentity f47CanonVerifyEnv [expectedCertifiedRootName]
      (mkArity1Src canonicalIxvmVerifyRootAddress) 0 expectedCertifiedRootName none == true
  )
  LSpec.itCheck "guard_078: canonical root accepted with explicit override" (fun () =>
    checkSrcEnvRootIdentity f47CanonVerifyEnv [expectedCertifiedRootName]
      (mkArity1Src canonicalIxvmVerifyRootAddress) 0 expectedCertifiedRootName
      (some canonicalIxvmVerifyRootAddress) == true
  )
  LSpec.itCheck "guard_079: non-default root accepted with matching override" (fun () =>
    checkSrcEnvRootIdentity f47FrontendParseEnv ["IxCCAiur.Frontend.verifyParsePure"]
      (mkArity1Src f47FrontendParseAddr) 0 "IxCCAiur.Frontend.verifyParsePure"
      (some f47FrontendParseAddr) == true
  )
  LSpec.itCheck "guard_080: canonical root rejected on mismatching override" (fun () =>
    checkSrcEnvRootIdentity f47CanonVerifyEnv [expectedCertifiedRootName]
      (mkArity1Src canonicalIxvmVerifyRootAddress) 0 expectedCertifiedRootName
      (some f47AcceptAllAddr) == false
  )
  LSpec.itCheck "guard_081: non-default root rejected on mismatching override" (fun () =>
    checkSrcEnvRootIdentity f47FrontendParseEnv ["IxCCAiur.Frontend.verifyParsePure"]
      (mkArity1Src f47FrontendParseAddr) 0 "IxCCAiur.Frontend.verifyParsePure"
      (some f47AcceptAllAddr) == false
  )
  LSpec.itCheck "guard_082: canonical root absent from env.consts rejected by checkSrcEnvRootAddress" (fun () =>
    checkSrcEnvRootAddress {} (mkArity1Src canonicalIxvmVerifyRootAddress) 0
      (some canonicalIxvmVerifyRootAddress) == false
  )
  LSpec.itCheck "guard_083: canonical root absent from env.consts rejected by checkSrcEnvRootIdentity" (fun () =>
    checkSrcEnvRootIdentity { metadata := mkSingleNameMeta expectedCertifiedRootName }
      [expectedCertifiedRootName] (mkArity1Src canonicalIxvmVerifyRootAddress) 0
      expectedCertifiedRootName none == false
  )
  LSpec.itCheck "guard_084: f5bPassingGeneral.mandatoryOk == true" (fun () =>
    f5bPassingGeneral.mandatoryOk == true
  )
  LSpec.itCheck "guard_085: fuelFloor55Ok := false fails mandatoryOk" (fun () =>
    ({ f5bPassingGeneral with fuelFloor55Ok := false }).mandatoryOk == false
  )
  LSpec.itCheck "guard_086: fuelFloor55Ok := false reported in failedMandatory" (fun () =>
    ({ f5bPassingGeneral with fuelFloor55Ok := false }).failedMandatory == ["fuelFloor>=2^55"]
  )
  LSpec.itCheck "guard_087: checkFrontPureVerifyArity accepts declared arity 17 (B2M16 16-word digest + VerifyParams)" (fun () =>
    checkFrontPureVerifyArity (mkArityNFrontFir p12AddrA 17) 0 0 == true
  )
  LSpec.itCheck "guard_088: checkFrontPureVerifyArity rejects legacy declared arity 9" (fun () =>
    checkFrontPureVerifyArity (mkArityNFrontFir p12AddrA 9) 0 0 == false
  )
  LSpec.itCheck "guard_089: checkFrontPureVerifyArity rejects mismatched srcRoot at arity 17" (fun () =>
    checkFrontPureVerifyArity (mkArityNFrontFir p12AddrA 17) 0 1 == false
  )

end CertifiedBuildSection

/-! ## 6. `IxCCAiur.Cli` / `IxCCAiur.Main` (84 checks) -/

namespace CliSection
open IxCC IxCC.AiurBackend
open IxCC.AiurBackend.Main
open private digestBytesToHex from IxCCAiur.Cli

private def parseSummary (argv : List String) :
    Option (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  match parse argv {} with
  | .ok o =>
    some (o.certifiedBuild, o.paramsEntry, o.constFold, o.inlineFuse,
      o.assertOk, o.certifiedWordPrimsOnly, o.paramsStreamEntry,
      (certifiedPolicyError? o).isSome)
  | .error _ => none

private def parseFuelEraseMin (argv : List String) : Option Nat :=
  match parse argv {} with
  | .ok o => some o.fuelEraseMin
  | .error _ => none

private def testAllowlistDigestHex : String :=
  (Ixon.Address.blake3Pure "allowlist-cli-test".toUTF8).toHex

private def testVkBlake3Hex : String :=
  digestBytesToHex (Blake3.Pure.hash "vk-cli-test".toUTF8).val

def suite : LSpec.Spec := LSpec.describe "Cli" do
  -- `parsePairEntry?` checks (7 checks)
  LSpec.itCheck "guard_001: parsePairEntry? flat-ixvm-ixvm" (fun () =>
    parsePairEntry? "flat-ixvm-ixvm" == some (.pairFlat false false)
  )
  LSpec.itCheck "guard_002: parsePairEntry? flat-ixvm-aggr" (fun () =>
    parsePairEntry? "flat-ixvm-aggr" == some (.pairFlat false true)
  )
  LSpec.itCheck "guard_003: parsePairEntry? tree-aggr-ixvm" (fun () =>
    parsePairEntry? "tree-aggr-ixvm" == some (.pairTree true false)
  )
  LSpec.itCheck "guard_004: parsePairEntry? tree-aggr-aggr" (fun () =>
    parsePairEntry? "tree-aggr-aggr" == some (.pairTree true true)
  )
  LSpec.itCheck "guard_005: parsePairEntry? tree-aggr rejected" (fun () =>
    parsePairEntry? "tree-aggr" == none
  )
  LSpec.itCheck "guard_006: parsePairEntry? wide-ixvm-ixvm rejected" (fun () =>
    parsePairEntry? "wide-ixvm-ixvm" == none
  )
  LSpec.itCheck "guard_007: parsePairEntry? flat-ixvm-range rejected" (fun () =>
    parsePairEntry? "flat-ixvm-range" == none
  )
  -- Profile-rows and threshold flag checks (4 checks)
  LSpec.itCheck "guard_008: parse --profile-rows defaults to balanced autoGroup" (fun () =>
    match parse ["--profile-rows", "prof.json"] {} with
    | .ok o => o.autoGroup && o.autoGroupPolicy == .balanced && o.profileRows == some "prof.json"
    | .error _ => false
  )
  LSpec.itCheck "guard_009: parse --auto-group-policy shrink with thresholds" (fun () =>
    match parse ["--auto-group-policy", "shrink", "--profile-rows", "prof.json",
                 "--hot-row-threshold", "512", "--cold-row-threshold", "32"] {} with
    | .ok o => o.autoGroup && o.autoGroupPolicy == .shrink &&
        o.hotRowThreshold == 512 && o.coldRowThreshold == 32
    | .error _ => false
  )
  LSpec.itCheck "guard_010: parse rejects --hot-row-threshold 0" (fun () =>
    (parse ["--hot-row-threshold", "0"] {}).isOk == false
  )
  LSpec.itCheck "guard_011: parse rejects --cold-row-threshold abc" (fun () =>
    (parse ["--cold-row-threshold", "abc"] {}).isOk == false
  )
  -- `encodeFixedSource` round-trip check (1 check)
  LSpec.itCheck "guard_012: encodeFixedSource round-trips via FixedTables.Source.ofBytes" (fun () =>
    let sample : Ix.Cert.MultiStark.FixedTables.Source :=
      { tables := #[#[#[1, 2], #[3, 4]], #[#[5]]], maps := #[(0, 1)] }
    match Ix.Cert.MultiStark.FixedTables.Source.ofBytes (encodeFixedSource sample) with
    | some decoded => decoded.tables == sample.tables && decoded.maps == sample.maps
    | none => false
  )
  -- CLI policy checks (71 checks)
  LSpec.itCheck "guard_013: parseSummary default" (fun () =>
    parseSummary ["a.ixe"] == some (true, false, false, false, false, true, false, false)
  )
  LSpec.itCheck "guard_014: parseSummary --certified-build --no-params-entry" (fun () =>
    parseSummary ["a.ixe", "--certified-build", "--no-params-entry"] ==
      some (true, false, false, false, false, true, false, false)
  )
  LSpec.itCheck "guard_015: parseSummary --certified-build --no-params-entry --const-fold rejected" (fun () =>
    parseSummary ["a.ixe", "--certified-build", "--no-params-entry", "--const-fold"] ==
      some (true, false, true, false, false, true, false, true)
  )
  LSpec.itCheck "guard_016: parseSummary --certified-build --no-params-entry --inline-fuse rejected" (fun () =>
    parseSummary ["a.ixe", "--certified-build", "--no-params-entry", "--inline-fuse"] ==
      some (true, false, false, true, false, true, false, true)
  )
  LSpec.itCheck "guard_017: parseSummary --preset ixvm" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm"] ==
      some (true, true, true, true, false, true, false, false)
  )
  LSpec.itCheck "guard_018: parseSummary --certified-build --preset ixvm" (fun () =>
    parseSummary ["a.ixe", "--certified-build", "--preset", "ixvm"] ==
      some (true, true, true, true, false, true, false, false)
  )
  LSpec.itCheck "guard_019: parseSummary --preset ixvm --no-const-fold" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--no-const-fold"] ==
      some (true, true, false, true, false, true, false, false)
  )
  LSpec.itCheck "guard_020: parseSummary --preset ixvm --no-inline-fuse" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--no-inline-fuse"] ==
      some (true, true, true, false, false, true, false, false)
  )
  LSpec.itCheck "guard_021: parseSummary --preset ixvm --uncertified" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--uncertified"] ==
      some (false, false, true, true, true, false, false, false)
  )
  LSpec.itCheck "guard_022: parseSummary --uncertified --preset ixvm" (fun () =>
    parseSummary ["a.ixe", "--uncertified", "--preset", "ixvm"] ==
      some (false, false, true, true, true, false, false, false)
  )
  LSpec.itCheck "guard_023: parseSummary --uncertified" (fun () =>
    parseSummary ["a.ixe", "--uncertified"] ==
      some (false, false, false, false, false, false, false, false)
  )
  LSpec.itCheck "guard_024: parseSummary --preset ixvm --const-fold" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--const-fold"] ==
      some (true, true, true, true, false, true, false, false)
  )
  LSpec.itCheck "guard_025: parseSummary --const-fold --certified-build" (fun () =>
    parseSummary ["a.ixe", "--const-fold", "--certified-build"] ==
      some (true, true, true, false, false, true, false, false)
  )
  LSpec.itCheck "guard_026: parseSummary --preset ixvm --inline-fuse" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--inline-fuse"] ==
      some (true, true, true, true, false, true, false, false)
  )
  LSpec.itCheck "guard_027: parseSummary --preset ixvm --fuel-erase-min 100 rejected" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--fuel-erase-min", "100"] ==
      some (true, true, true, true, false, true, false, true)
  )
  LSpec.itCheck "guard_028: parseSummary --preset ixvm --goldilocks-limb-add rejected" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--goldilocks-limb-add"] ==
      some (true, true, true, true, false, true, false, true)
  )
  LSpec.itCheck "guard_029: parseSummary --params-stream-entry" (fun () =>
    parseSummary ["a.ixe", "--params-stream-entry"] ==
      some (true, false, false, false, false, true, true, false)
  )
  LSpec.itCheck "guard_030: parseSummary --preset ixvm --fuel-erase-min 2^55" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--fuel-erase-min", toString (2 ^ 55)] ==
      some (true, true, true, true, false, true, false, false)
  )
  LSpec.itCheck "guard_031: parseSummary --preset ixvm --row-cap 2^39" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--row-cap", toString (2 ^ 39)] ==
      some (true, true, true, true, false, true, false, false)
  )
  LSpec.itCheck "guard_032: parseSummary --preset ixvm --row-cap 2^39+1 rejected" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--row-cap", toString (2 ^ 39 + 1)] ==
      some (true, true, true, true, false, true, false, true)
  )
  LSpec.itCheck "guard_033: parseSummary --preset ixvm --row-cap 0 rejected" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--row-cap", "0"] ==
      some (true, true, true, true, false, true, false, true)
  )
  LSpec.itCheck "guard_034: parse --preset ixvm autoGroup/balanced/inlineFuse/rowCap" (fun () =>
    match parse ["a.ixe", "--preset", "ixvm"] {} with
    | .ok o => o.autoGroup && o.autoGroupPolicy == .balanced && o.inlineFuse == true && o.rowCap == none
    | .error _ => false
  )
  LSpec.itCheck "guard_035: parse --preset ixvm --fuel-erase-min 2^61 sets rowCap 2^37" (fun () =>
    match parse ["a.ixe", "--preset", "ixvm", "--fuel-erase-min", toString (2 ^ 61)] {} with
    | .ok o => o.autoGroup && o.autoGroupPolicy == .balanced && o.inlineFuse == true && o.rowCap == some (2 ^ 37)
    | .error _ => false
  )
  LSpec.itCheck "guard_036: parse --preset ixvm --row-cap 2^39" (fun () =>
    match parse ["a.ixe", "--preset", "ixvm", "--row-cap", toString (2 ^ 39)] {} with
    | .ok o => o.rowCap == some (2 ^ 39)
    | .error _ => false
  )
  LSpec.itCheck "guard_037: parse --preset ixvm --no-inline-fuse disables streamElim" (fun () =>
    match parse ["a.ixe", "--preset", "ixvm", "--no-inline-fuse"] {} with
    | .ok o => o.inlineFuse == false && o.streamElim == false && o.rowCap == none
    | .error _ => false
  )
  LSpec.itCheck "guard_038: parse --preset ixvm enables streamElim" (fun () =>
    match parse ["a.ixe", "--preset", "ixvm"] {} with
    | .ok o => o.streamElim == true && (certifiedPolicyError? o).isNone
    | .error _ => false
  )
  LSpec.itCheck "guard_039: parse --preset ixvm --no-stream-elim keeps inlineFuse" (fun () =>
    match parse ["a.ixe", "--preset", "ixvm", "--no-stream-elim"] {} with
    | .ok o => o.streamElim == false && o.inlineFuse == true && (certifiedPolicyError? o).isNone
    | .error _ => false
  )
  LSpec.itCheck "guard_040: parse --certified-build --stream-elim rejected" (fun () =>
    match parse ["a.ixe", "--certified-build", "--stream-elim"] {} with
    | .ok o => o.streamElim == true && (certifiedPolicyError? o).isSome
    | .error _ => false
  )
  LSpec.itCheck "guard_041: parse --certified-build --no-params-entry --stream-elim rejected" (fun () =>
    match parse ["a.ixe", "--certified-build", "--no-params-entry", "--stream-elim"] {} with
    | .ok o => o.streamElim == true && (certifiedPolicyError? o).isSome
    | .error _ => false
  )
  LSpec.itCheck "guard_042: parseFuelEraseMin --preset ixvm" (fun () =>
    parseFuelEraseMin ["a.ixe", "--preset", "ixvm"] == some (2 ^ 62 - 1)
  )
  LSpec.itCheck "guard_043: parseFuelEraseMin --certified-build --preset ixvm" (fun () =>
    parseFuelEraseMin ["a.ixe", "--certified-build", "--preset", "ixvm"] == some (2 ^ 62 - 1)
  )
  LSpec.itCheck "guard_044: parseFuelEraseMin --preset ixvm --certified-build" (fun () =>
    parseFuelEraseMin ["a.ixe", "--preset", "ixvm", "--certified-build"] == some (2 ^ 62 - 1)
  )
  LSpec.itCheck "guard_045: parseFuelEraseMin --certified-build --no-params-entry" (fun () =>
    parseFuelEraseMin ["a.ixe", "--certified-build", "--no-params-entry"] == some (2 ^ 55)
  )
  LSpec.itCheck "guard_046: parseFuelEraseMin default" (fun () =>
    parseFuelEraseMin ["a.ixe"] == some (2 ^ 55)
  )
  LSpec.itCheck "guard_047: parseFuelEraseMin --certified-build" (fun () =>
    parseFuelEraseMin ["a.ixe", "--certified-build"] == some (2 ^ 55)
  )
  LSpec.itCheck "guard_048: parseFuelEraseMin --preset ixvm --fuel-erase-min 2^55" (fun () =>
    parseFuelEraseMin ["a.ixe", "--preset", "ixvm", "--fuel-erase-min", toString (2 ^ 55)] ==
      some (2 ^ 55)
  )
  LSpec.itCheck "guard_049: parseFuelEraseMin --preset ixvm --uncertified" (fun () =>
    parseFuelEraseMin ["a.ixe", "--preset", "ixvm", "--uncertified"] ==
      some FuelErase.depthRowBound
  )
  LSpec.itCheck "guard_050: parseFuelEraseMin --uncertified --preset ixvm" (fun () =>
    parseFuelEraseMin ["a.ixe", "--uncertified", "--preset", "ixvm"] ==
      some FuelErase.depthRowBound
  )
  LSpec.itCheck "guard_051: parseFuelEraseMin --uncertified" (fun () =>
    parseFuelEraseMin ["a.ixe", "--uncertified"] == some FuelErase.depthRowBound
  )
  LSpec.itCheck "guard_052: allowlist + digest accepted" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm",
        "--certified-bindings-allowlist", "allowlist.json",
        "--certified-bindings-allowlist-digest", testAllowlistDigestHex] ==
      some (true, true, true, true, false, true, false, false)
  )
  LSpec.itCheck "guard_053: digest without allowlist rejected" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm",
        "--certified-bindings-allowlist-digest", testAllowlistDigestHex] ==
      some (true, true, true, true, false, true, false, true)
  )
  LSpec.itCheck "guard_054: malformed allowlist digest rejected" (fun () =>
    (parse ["a.ixe", "--certified-bindings-allowlist-digest", "not-64-hex"] {}).isOk == false
  )
  LSpec.itCheck "guard_055: --expected-root-address with --preset ixvm" (fun () =>
    match parse ["a.ixe", "--preset", "ixvm",
        "--expected-root-address", CertifiedBuild.canonicalIxvmVerifyRootAddressHex] {} with
    | .ok o =>
      o.expectedRootAddress == some CertifiedBuild.canonicalIxvmVerifyRootAddress &&
      (certifiedPolicyError? o).isNone
    | .error _ => false
  )
  LSpec.itCheck "guard_056: --expected-root-address with --certified-build --no-params-entry" (fun () =>
    match parse ["a.ixe", "--certified-build", "--no-params-entry",
        "--expected-root-address", CertifiedBuild.canonicalIxvmVerifyRootAddressHex] {} with
    | .ok o =>
      o.expectedRootAddress == some CertifiedBuild.canonicalIxvmVerifyRootAddress &&
      (certifiedPolicyError? o).isNone
    | .error _ => false
  )
  LSpec.itCheck "guard_057: --expected-root-address rejects non-hex" (fun () =>
    (parse ["a.ixe", "--expected-root-address", "not-64-hex"] {}).isOk == false
  )
  LSpec.itCheck "guard_058: --expected-root-address rejects 63-char hex" (fun () =>
    (parse ["a.ixe", "--expected-root-address", String.ofList (List.replicate 63 'a')] {}).isOk == false
  )
  LSpec.itCheck "guard_059: --expected-root-address rejects invalid hex char 'g'" (fun () =>
    (parse ["a.ixe", "--expected-root-address", String.ofList (List.replicate 64 'g')] {}).isOk == false
  )
  LSpec.itCheck "guard_060: default certified rejects --assert-ok" (fun () =>
    parseSummary ["a.ixe", "--assert-ok"] ==
      some (true, false, false, false, true, true, false, true)
  )
  LSpec.itCheck "guard_061: --certified-build --no-params-entry rejects --assert-ok" (fun () =>
    parseSummary ["a.ixe", "--certified-build", "--no-params-entry", "--assert-ok"] ==
      some (true, false, false, false, true, true, false, true)
  )
  LSpec.itCheck "guard_062: --preset ixvm rejects --assert-ok" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--assert-ok"] ==
      some (true, true, true, true, true, true, false, true)
  )
  LSpec.itCheck "guard_063: default certified rejects --entry-name Foo::bar" (fun () =>
    parseSummary ["a.ixe", "--entry-name", "Foo::bar"] ==
      some (true, false, false, false, false, true, false, true)
  )
  LSpec.itCheck "guard_064: default certified rejects --entry-name IxVM::verify_claim" (fun () =>
    parseSummary ["a.ixe", "--entry-name", "IxVM::verify_claim"] ==
      some (true, false, false, false, false, true, false, true)
  )
  LSpec.itCheck "guard_065: default certified accepts --entry-name Prog::main0" (fun () =>
    parseSummary ["a.ixe", "--entry-name", "Prog::main0"] ==
      some (true, false, false, false, false, true, false, false)
  )
  LSpec.itCheck "guard_066: --preset ixvm rejects --entry-name Foo::bar" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--entry-name", "Foo::bar"] ==
      some (true, true, true, true, false, true, false, true)
  )
  LSpec.itCheck "guard_067: --preset ixvm accepts --entry-name IxVM::verify_claim" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--entry-name", "IxVM::verify_claim"] ==
      some (true, true, true, true, false, true, false, false)
  )
  LSpec.itCheck "guard_068: default certified rejects --bignat-proof-fragment" (fun () =>
    parseSummary ["a.ixe", "--bignat-proof-fragment"] ==
      some (true, false, false, false, false, true, false, true)
  )
  LSpec.itCheck "guard_069: --preset ixvm rejects --bignat-proof-fragment" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--bignat-proof-fragment"] ==
      some (true, true, true, true, false, true, false, true)
  )
  LSpec.itCheck "guard_070: default certified rejects --emulate-goldilocks" (fun () =>
    parseSummary ["a.ixe", "--emulate-goldilocks"] ==
      some (true, false, false, false, false, true, false, true)
  )
  LSpec.itCheck "guard_071: --preset ixvm rejects --emulate-goldilocks" (fun () =>
    parseSummary ["a.ixe", "--preset", "ixvm", "--emulate-goldilocks"] ==
      some (true, true, true, true, false, true, false, true)
  )
  LSpec.itCheck "guard_072: --uncertified allows assert-ok, entry-name, bignat-proof-fragment, emulate-goldilocks" (fun () =>
    parseSummary ["a.ixe", "--uncertified", "--assert-ok", "--entry-name", "Foo::bar",
        "--bignat-proof-fragment", "--emulate-goldilocks"] ==
      some (false, false, false, false, true, false, false, false)
  )
  LSpec.itCheck "guard_073: verify-ixvm-pin full CLI flags" (fun () =>
    match parse ["verify-ixvm-pin", "a.ixe", "--verify-pin", "ixvm-c.ixa",
        "--pin-json", "ixvm-c.pin.json", "--vk-file", "ixvm-c.vk",
        "--vk-blake3", testVkBlake3Hex] {} with
    | .ok o =>
      o.preset? == some "ixvm" &&
      o.certifiedBuild == true &&
      o.paramsEntry == true &&
      o.inlineFuse == true &&
      o.streamElim == true &&
      o.constFold == true &&
      o.verifyPin == some "ixvm-c.ixa" &&
      o.pinJson == some "ixvm-c.pin.json" &&
      o.vkFile == some "ixvm-c.vk" &&
      o.vkBlake3.isSome &&
      (certifiedPolicyError? o).isNone
    | .error _ => false
  )
  LSpec.itCheck "guard_074: --vk-blake3 rejects non-64-hex" (fun () =>
    (parse ["a.ixe", "--vk-blake3", "not-64-hex"] {}).isOk == false
  )
  LSpec.itCheck "guard_075: --auto-vectorize defaults to 4 lanes" (fun () =>
    match parse ["a.ixe", "--preset", "ixvm", "--auto-vectorize"] {} with
    | .ok o => o.autoVectorize && o.vecMaxLanes == 4 && (certifiedPolicyError? o).isNone
    | .error _ => false
  )
  LSpec.itCheck "guard_076: --auto-vectorize --vec-max-lanes 16 --vec-aggr-col-ops" (fun () =>
    match parse ["a.ixe", "--preset", "ixvm", "--auto-vectorize",
        "--vec-max-lanes", "16", "--vec-aggr-col-ops", "12000000"] {} with
    | .ok o => o.autoVectorize && o.vecMaxLanes == 16 && o.vecAggrColOps == 12000000 &&
        (certifiedPolicyError? o).isNone
    | .error _ => false
  )
  LSpec.itCheck "guard_077: certified --auto-vectorize rejects --vec-max-lanes 32" (fun () =>
    match parse ["a.ixe", "--preset", "ixvm", "--auto-vectorize",
        "--vec-max-lanes", "32"] {} with
    | .ok o => o.vecMaxLanes == 32 && (certifiedPolicyError? o).isSome
    | .error _ => false
  )
  LSpec.itCheck "guard_078: certified --vectorize-plan --vec-max-lanes 8 accepted" (fun () =>
    match parse ["a.ixe", "--preset", "ixvm", "--vectorize-plan", "plan.json",
        "--vec-max-lanes", "8"] {} with
    | .ok o => o.vectorizePlan == some "plan.json" && (certifiedPolicyError? o).isNone
    | .error _ => false
  )
  LSpec.itCheck "guard_079: certified --vectorize-plan --vec-max-lanes 32 rejected" (fun () =>
    match parse ["a.ixe", "--preset", "ixvm", "--vectorize-plan", "plan.json",
        "--vec-max-lanes", "32"] {} with
    | .ok o => (certifiedPolicyError? o).isSome
    | .error _ => false
  )
  LSpec.itCheck "guard_080: uncertified --auto-vectorize --vec-max-lanes 32 accepted" (fun () =>
    match parse ["a.ixe", "--uncertified", "--auto-vectorize",
        "--vec-max-lanes", "32"] {} with
    | .ok o => o.vecMaxLanes == 32 && (certifiedPolicyError? o).isNone
    | .error _ => false
  )
  LSpec.itCheck "guard_081: --vec-aggr-col-ops rejects non-numeric" (fun () =>
    (parse ["--vec-aggr-col-ops", "abc"] {}).isOk == false
  )
  LSpec.itCheck "guard_082: retired --equations flag refused" (fun () =>
    (parse ["a.ixe", "--equations", "a.equations.json"] {}).isOk == false
  )
  LSpec.itCheck "guard_083: legacy second positional sidecar refused" (fun () =>
    (parse ["a.ixe", "a.equations.json"] {}).isOk == false
  )
  LSpec.itCheck "guard_084: effectiveVecProfilePath falls back to --profile-rows for auto-vectorize / dense" (fun () =>
    effectiveVecProfilePath { autoVectorize := true, profileRows := some "pgo.json" } == some "pgo.json" &&
    effectiveVecProfilePath { autoVectorize := true, profileRows := some "pgo.json", vecProfile := some "vec.json" } == some "vec.json" &&
    effectiveVecProfilePath { autoGroupDense := true, profileRows := some "pgo.json" } == some "pgo.json" &&
    effectiveVecProfilePath { autoVectorize := false, autoGroupDense := false, profileRows := some "pgo.json" } == none
  )
  LSpec.itCheck "guard_085: --vec-ext-degree accepts positive integers and rejects 0/non-numeric" (fun () =>
    (match parse ["a.ixe", "--preset", "ixvm", "--auto-vectorize", "--vec-ext-degree", "5"] {} with
      | .ok o => o.vecExtDegree == 5 && (certifiedPolicyError? o).isNone
      | .error _ => false) &&
    (parse ["--vec-ext-degree", "0"] {}).isOk == false &&
    (parse ["--vec-ext-degree", "abc"] {}).isOk == false
  )

end CliSection

/-! ## 7. `IxCCAiur.ConcreteArtifactWitness` (26 checks) -/

namespace ConcreteArtifactWitnessSection
open IxCC.AiurBackend
open IxCC.AiurBackend.ConcreteArtifactWitness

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

private def s6ConcretePin_fusedPresetVectorized : ConcreteIxvmArtifactPin :=
  { s6ConcretePin_fusedPreset with vectorized := true, vectorizedCount := 4 }

def suite : LSpec.Spec := LSpec.describe "ConcreteArtifactWitness" do
  -- Enriched and raw pin JSON checks (11 checks)
  LSpec.itCheck "guard_001: blake3Slope63 matchesPinJson" (fun () =>
    s6ConcretePin_blake3Slope63.matchesPinJson (samplePinJsonOf s6ConcretePin_blake3Slope63) == true
  )
  LSpec.itCheck "guard_002: blake3Linear matchesPinJson" (fun () =>
    s6ConcretePin_blake3Linear.matchesPinJson (samplePinJsonOf s6ConcretePin_blake3Linear) == true
  )
  LSpec.itCheck "guard_003: blake3Slope63 matchesRawPinJson on null vk_blake3" (fun () =>
    s6ConcretePin_blake3Slope63.matchesRawPinJson (samplePinJsonOf s6ConcretePin_blake3Slope63 true) == true
  )
  LSpec.itCheck "guard_004: blake3Slope63 strict matchesPinJson rejects null vk_blake3" (fun () =>
    s6ConcretePin_blake3Slope63.matchesPinJson (samplePinJsonOf s6ConcretePin_blake3Slope63 true) == false
  )
  LSpec.itCheck "guard_005: matchesRawPinJson rejects numeric vk_blake3" (fun () =>
    s6ConcretePin_blake3Slope63.matchesRawPinJson
      ((samplePinJsonOf s6ConcretePin_blake3Slope63 true).setObjVal! "vk_blake3" (123 : Nat)) == false
  )
  LSpec.itCheck "guard_006: matchesRawPinJson rejects mismatched string vk_blake3" (fun () =>
    s6ConcretePin_blake3Slope63.matchesRawPinJson
      ((samplePinJsonOf s6ConcretePin_blake3Slope63 true).setObjVal! "vk_blake3"
        "68adc4f642f6f812284bc3069f05fdc1ab58f35966db1530dad562bf7e92e809") == false
  )
  LSpec.itCheck "guard_007: matchesRawPinJson rejects allowlist_count mismatch" (fun () =>
    s6ConcretePin_blake3Slope63.matchesRawPinJson
      ((samplePinJsonOf s6ConcretePin_blake3Slope63 true).setObjVal! "certified_bindings_allowlist_count" (22 : Nat)) == false
  )
  LSpec.itCheck "guard_008: matchesPinJson rejects numeric vk_blake3" (fun () =>
    s6ConcretePin_blake3Slope63.matchesPinJson
      ((samplePinJsonOf s6ConcretePin_blake3Slope63).setObjVal! "vk_blake3" (123 : Nat)) == false
  )
  LSpec.itCheck "guard_009: matchesPinJson rejects vectorized flip" (fun () =>
    s6ConcretePin_blake3Slope63.matchesPinJson
      ((samplePinJsonOf s6ConcretePin_blake3Slope63).setObjVal! "vectorized"
        (!s6ConcretePin_blake3Slope63.vectorized)) == false
  )
  LSpec.itCheck "guard_010: matchesPinJson rejects vectorized_count flip" (fun () =>
    s6ConcretePin_blake3Slope63.matchesPinJson
      ((samplePinJsonOf s6ConcretePin_blake3Slope63).setObjVal! "vectorized_count"
        (s6ConcretePin_blake3Slope63.vectorizedCount + 1 : Nat)) == false
  )
  LSpec.itCheck "guard_011: matchesPinJson rejects empty object" (fun () =>
    s6ConcretePin_blake3Slope63.matchesPinJson (Lean.Json.mkObj []) == false
  )
  -- Fused preset pin JSON & row-cap checks (8 checks)
  LSpec.itCheck "guard_012: fusedPreset matchesPinJson" (fun () =>
    s6ConcretePin_fusedPreset.matchesPinJson (samplePinJsonOf s6ConcretePin_fusedPreset) == true
  )
  LSpec.itCheck "guard_013: fusedPreset matchesRawPinJson" (fun () =>
    s6ConcretePin_fusedPreset.matchesRawPinJson (samplePinJsonOf s6ConcretePin_fusedPreset true) == true
  )
  LSpec.itCheck "guard_014: fusedPreset rejects const_fold false" (fun () =>
    s6ConcretePin_fusedPreset.matchesPinJson
      ((samplePinJsonOf s6ConcretePin_fusedPreset).setObjVal! "const_fold" false) == false
  )
  LSpec.itCheck "guard_015: fusedPreset rejects inline_fuse false" (fun () =>
    s6ConcretePin_fusedPreset.matchesPinJson
      ((samplePinJsonOf s6ConcretePin_fusedPreset).setObjVal! "inline_fuse" false) == false
  )
  LSpec.itCheck "guard_016: fusedPreset rejects rom_depth_per_row 1" (fun () =>
    s6ConcretePin_fusedPreset.matchesPinJson
      ((samplePinJsonOf s6ConcretePin_fusedPreset).setObjVal! "rom_depth_per_row" (1 : Nat)) == false
  )
  LSpec.itCheck "guard_017: fusedPreset rejects null rom_depth_per_row" (fun () =>
    s6ConcretePin_fusedPreset.matchesPinJson
      ((samplePinJsonOf s6ConcretePin_fusedPreset).setObjVal! "rom_depth_per_row" .null) == false
  )
  LSpec.itCheck "guard_018: checkPinJsonRowCap admits 2^39" (fun () =>
    (CertifiedBuild.checkPinJsonRowCap (samplePinJsonOf s6ConcretePin_fusedPreset) (2 ^ 39)).isOk == true
  )
  LSpec.itCheck "guard_019: checkPinJsonRowCap rejects 2^39 + 1" (fun () =>
    (CertifiedBuild.checkPinJsonRowCap (samplePinJsonOf s6ConcretePin_fusedPreset) (2 ^ 39 + 1)).isOk == false
  )
  -- Vectorized concrete pin checks (7 checks)
  LSpec.itCheck "guard_020: checkConcreteIxvmArtifactPin fusedPresetVectorized ok" (fun () =>
    checkConcreteIxvmArtifactPin s6ConcretePin_fusedPresetVectorized == true
  )
  LSpec.itCheck "guard_021: vectorized=true with vectorizedCount=0 rejected" (fun () =>
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with vectorized := true, vectorizedCount := 0 } == false
  )
  LSpec.itCheck "guard_022: vectorized=false with vectorizedCount=4 rejected" (fun () =>
    checkConcreteIxvmArtifactPin { s6ConcretePin_fusedPreset with vectorized := false, vectorizedCount := 4 } == false
  )
  LSpec.itCheck "guard_023: fusedPresetVectorized matchesPinJson" (fun () =>
    s6ConcretePin_fusedPresetVectorized.matchesPinJson (samplePinJsonOf s6ConcretePin_fusedPresetVectorized) == true
  )
  LSpec.itCheck "guard_024: fusedPresetVectorized matchesRawPinJson" (fun () =>
    s6ConcretePin_fusedPresetVectorized.matchesRawPinJson (samplePinJsonOf s6ConcretePin_fusedPresetVectorized true) == true
  )
  LSpec.itCheck "guard_025: fusedPresetVectorized rejects vectorized false" (fun () =>
    s6ConcretePin_fusedPresetVectorized.matchesPinJson
      ((samplePinJsonOf s6ConcretePin_fusedPresetVectorized).setObjVal! "vectorized" false) == false
  )
  LSpec.itCheck "guard_026: fusedPresetVectorized rejects vectorized_count 0" (fun () =>
    s6ConcretePin_fusedPresetVectorized.matchesPinJson
      ((samplePinJsonOf s6ConcretePin_fusedPresetVectorized).setObjVal! "vectorized_count" (0 : Nat)) == false
  )

end ConcreteArtifactWitnessSection

def suite : LSpec.Spec := LSpec.describe "DriverAndBuildGuards" do
  FieldLowerSection.suite
  IxonScheduleSection.suite
  CertifiedBindings23Section.suite
  DriverSection.suite
  CertifiedBuildSection.suite
  CliSection.suite
  ConcreteArtifactWitnessSection.suite

end IxCCAiurTests.DriverAndBuildGuardsTests
