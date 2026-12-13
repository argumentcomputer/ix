import IxCCAiur.CertifiedBindings23

/-! # Certified schedule sidecar

A `--schedule` sidecar is as unauthenticated as the §7 metadata embedded in the closure, so
under `--certified-build` it may only carry directives whose effect is confined to the shape
of the circuit, plus intrinsic bindings that pass `checkScheduleBindingsAllowlist`.

Permitted, per content address:
* `inline` (`auto` / `always` / `never`). In the front half the policy only selects which
  addresses the ANF inliner unfolds or keeps (`Driver.inlineAddresses`,
  `Driver.noInlineAddresses`); the inlined program is rechecked by `Recheck.runFir` either
  way. In the back half it sets the Aiur `isInline` flag, which Formal Aiur's inliner
  resolves by substitution and rejects on recursive cycles.
* `group`. Chip co-packing (`Driver.resolveSchedule`, `propagateGroupsToLiftedJps`) only
  partitions already-compiled functions into chips; it changes no function body.
* `intrinsic`, gated separately by the content-address-pinned allowlist.
* `splitFastpath`. It only selects which functions `SplitFastpath.runSplitFastpath` splits;
  every certified gate checks the split program against its input
  (`SplitFastpath.checkSplitProgram` in `CertifiedEntryGate.checkFirChain` and in the general
  certified checks), whichever functions were selected.

Permitted globally (as `checkCertifiedExternalSchedule` already admits): `groups`, `budget`
(a fail-closed ceiling that can only reject a build), `rangeCheck`, `autoInline`,
`inlineMaxNodes`, `filterJpCaptures` and `demandLink`.

Rejected:
* every `byFun` entry: `FunId`s are compiler-internal and not content-addressed, and raw
  `byFun` intrinsics are refused by `checkScheduleBindingsAllowlist` anyway;
* a non-default `aiurConfig`, which changes the Aiur optimizer's degree and propagation
  settings;
* `unroll` and `lanes`, which request loop and vectorization transformations;
* `isStatic`, which nominates functions for partial evaluation;
* `repr`, which requests a value representation;
* `fuelParam` and `noFuel`, which steer fuel erasure.

A sidecar directive that changes the program the backend compiles is admitted only when a
certified check re-checks that change on the compiled program itself, whatever the directive
selected: `inline` (`Recheck.runFir`, Formal Aiur's inliner) and `splitFastpath`
(`SplitFastpath.checkSplitProgram`). This is necessary, not sufficient: the rejected directives
stay out of sidecars whatever checks later apply to their output. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedBindings23

/-- Per-function schedule directives that leave only `inline`, `group`, `intrinsic` and
`splitFastpath` possibly non-default. -/
def fnScheduleShapeOnly (fs : Schedule.FnSchedule) : Bool :=
  fs.unroll.isNone && fs.lanes.isNone && !fs.isStatic && fs.repr.isNone &&
  fs.fuelParam.isNone && !fs.noFuel

/-- Structural half of the certified sidecar check: no `byFun` entries, default
`aiurConfig`, and only `inline` / `group` / `intrinsic` / `splitFastpath` directives per
address. -/
def checkCertifiedScheduleSidecarShape (sched : Schedule.CircuitSchedule) : Bool :=
  sched.byFun.isEmpty && (sched.aiurConfig == {}) &&
  sched.byAddress.all fun p => fnScheduleShapeOnly p.2

/-- Certified `--schedule` sidecar check: the structural half and the intrinsic allowlist. -/
def checkCertifiedScheduleSidecar (sched : Schedule.CircuitSchedule)
    (allowlist : CertifiedBindingAllowlist) : Bool :=
  checkCertifiedScheduleSidecarShape sched && checkScheduleBindingsAllowlist sched allowlist

/-- Diagnostics naming the fields of a sidecar that violate
`checkCertifiedScheduleSidecarShape`. -/
def diagnoseCertifiedScheduleSidecarShape (sched : Schedule.CircuitSchedule) : List String :=
  let bad := sched.byAddress.filterMap fun (addr, fs) =>
    let fields :=
      (if fs.unroll.isNone then [] else ["unroll"]) ++
      (if fs.lanes.isNone then [] else ["lanes"]) ++
      (if fs.isStatic then ["isStatic"] else []) ++
      (if fs.repr.isNone then [] else ["repr"]) ++
      (if fs.fuelParam.isNone then [] else ["fuelParam"]) ++
      (if fs.noFuel then ["noFuel"] else [])
    if fields.isEmpty then none
    else some s!"byAddress[{addr.toHex}] ({", ".intercalate fields})"
  (if sched.byFun.isEmpty then [] else [s!"byFun ({sched.byFun.length} entries)"]) ++
  (if sched.aiurConfig == {} then [] else ["non-default aiurConfig"]) ++ bad

theorem checkCertifiedScheduleSidecarShape_sound {sched : Schedule.CircuitSchedule}
    (h : checkCertifiedScheduleSidecarShape sched = true) :
    sched.byFun = [] ∧ (sched.aiurConfig == {}) = true ∧
    ∀ p ∈ sched.byAddress,
      p.2.unroll = none ∧ p.2.lanes = none ∧ p.2.isStatic = false ∧ p.2.repr = none ∧
      p.2.fuelParam = none ∧ p.2.noFuel = false := by
  unfold checkCertifiedScheduleSidecarShape at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hFun, hCfg⟩, hAddr⟩ := h
  refine ⟨List.isEmpty_iff.mp hFun, hCfg, fun p hp => ?_⟩
  have hp' := hAddr p hp
  simp only [fnScheduleShapeOnly, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at hp'
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hp'
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem checkCertifiedScheduleSidecar_sound {sched : Schedule.CircuitSchedule}
    {allowlist : CertifiedBindingAllowlist}
    (h : checkCertifiedScheduleSidecar sched allowlist = true) :
    (sched.byFun = [] ∧ (sched.aiurConfig == {}) = true ∧
      ∀ p ∈ sched.byAddress,
        p.2.unroll = none ∧ p.2.lanes = none ∧ p.2.isStatic = false ∧ p.2.repr = none ∧
        p.2.fuelParam = none ∧ p.2.noFuel = false) ∧
    (∀ p ∈ sched.byAddress, ∀ sym, p.2.intrinsic = some sym →
      ∃ k : CertifiedBindingKind, { addr := p.1, kind := k } ∈ allowlist ∧ k.symbol = sym) := by
  unfold checkCertifiedScheduleSidecar at h
  obtain ⟨hShape, hAllow⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨checkCertifiedScheduleSidecarShape_sound hShape,
    (checkScheduleBindingsAllowlist_sound hAllow).2⟩

/-- Every schedule admitted by `checkCertifiedExternalSchedule` passes the sidecar check
under every allowlist. -/
theorem checkCertifiedScheduleSidecar_of_external {sched : Schedule.CircuitSchedule}
    (h : checkCertifiedExternalSchedule sched = true) (allowlist : CertifiedBindingAllowlist) :
    checkCertifiedScheduleSidecar sched allowlist = true := by
  obtain ⟨hAddr, hFun, hCfg, hAllow⟩ := checkCertifiedExternalSchedule_sound h
  simp only [checkCertifiedScheduleSidecar, checkCertifiedScheduleSidecarShape, hAllow allowlist,
    hFun, hAddr, hCfg, List.isEmpty_nil, List.all_nil, Bool.and_true]


section SidecarSelfTests

private def sidecarAddrA : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "sidecar-addr-a".toUTF8
private def sidecarAddrB : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "sidecar-addr-b".toUTF8

-- Grouping, inline policy and pinned intrinsics pass
#guard checkCertifiedScheduleSidecar {} [] == true
#guard checkCertifiedScheduleSidecar
  { byAddress := [(sidecarAddrA, { group := some "g", «inline» := .never }),
                  (sidecarAddrB, { «inline» := .always })],
    groups := [("g", ["Prog::f0"])], budget := { maxChips := some 8 } } [] == true
#guard checkCertifiedScheduleSidecar
  { byAddress := [(sidecarAddrA, { intrinsic := some "blake3.hash", group := some "g" })] }
  [{ addr := sidecarAddrA, kind := .blake3Hash }] == true

-- Unpinned or uncertified intrinsics, byFun, aiurConfig and program-changing directives
-- fail closed
#guard checkCertifiedScheduleSidecar
  { byAddress := [(sidecarAddrA, { intrinsic := some "blake3.hash" })] } [] == false
#guard checkCertifiedScheduleSidecar
  { byAddress := [(sidecarAddrA, { intrinsic := some "blake3.compress" })] }
  [{ addr := sidecarAddrA, kind := .blake3Hash }] == false
#guard checkCertifiedScheduleSidecar { byFun := [(0, { group := some "g" })] } [] == false
#guard checkCertifiedScheduleSidecar { aiurConfig := { maxDegree := 5 } } [] == false
#guard checkCertifiedScheduleSidecar
  { byAddress := [(sidecarAddrA, { unroll := some 2 })] } [] == false
#guard checkCertifiedScheduleSidecar
  { byAddress := [(sidecarAddrA, { lanes := some 2 })] } [] == false
#guard checkCertifiedScheduleSidecar
  { byAddress := [(sidecarAddrA, { isStatic := true })] } [] == false
#guard checkCertifiedScheduleSidecar
  { byAddress := [(sidecarAddrA, { repr := some .u32 })] } [] == false
#guard checkCertifiedScheduleSidecar
  { byAddress := [(sidecarAddrA, { splitFastpath := true })] } [] == true
#guard checkCertifiedScheduleSidecar
  { byAddress := [(sidecarAddrA, { fuelParam := some "fuel" })] } [] == false
#guard checkCertifiedScheduleSidecar
  { byAddress := [(sidecarAddrA, { noFuel := true })] } [] == false

end SidecarSelfTests

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.checkCertifiedScheduleSidecar_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkCertifiedScheduleSidecar_sound

end IxCC.AiurBackend.CertifiedBindings23
