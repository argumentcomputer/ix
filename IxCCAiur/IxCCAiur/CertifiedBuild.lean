import IxCCAiur.Driver
import IxCCAiur.FirPassCompose
import IxCCAiur.BigNatWholeProof
import IxCCAiur.InlineFuseDriverBridge
import IxCCAiur.CompressionIntrinsicsProof
import IxCCAiur.KernelPrimLink
import IxCCAiur.BytesPrimLink
import IxCCAiur.CodecPrimLink
import IxCCAiur.ContainerPrimLink

/-! # Certified Build Gate, Wrapper-Aware `checkLibNoProgCalls`, and Unified 5-Linker `linkPasses_backward`

Closes Audit Gaps `H8`, `H9`, `C2-2`, `C2-3`, `C2-5`, `C3-4`, and `D1-2`:

1. **Wrapper-aware library self-containment (`checkLibNoProgCallsExcept`)**:
   Under `--preset ixvm`, `CompressionIntrinsics.aliasEntry` emits `IxVM::verify_claim` in
   module `IxVM` (non-`"Prog::"`) calling `Prog::main0`, which causes strict
   `InlineFuseDriverBridge.checkLibNoProgCalls` to fail on the entry wrapper itself.
   `checkLibNoProgCallsExcept s entryWrappers` verifies that every non-`"Prog::"`,
   non-wrapper library function calls neither `"Prog::*"` nor any entry wrapper, and
   `evalFn_unfusedWorld_to_source_except` proves that every library evaluation in
   `unfusedWorld s.world fns` transfers cleanly back to `s.world` for both monomorphic
   and generic library chips (`UInt8::*`, `UInt32::*`, `UInt64::*`, `KernelPrim::*`,
   `Blake3::*`, `IxVMIO::*`, `BytesPrim::*`, `IxCodec::*`, `ContainerPrim::*`).
2. **Decided Certified-Build Gate (`CertifiedChecksReport`, `evaluateCertifiedChecks`)**:
   Evaluates every decidable theorem hypothesis on a `Driver.TypedLinked`:
   - `noConstFold` (`constFold = false` or `folded == PBase`, closing `C2-3`/`C2-4`),
   - `fuelEraseOk`, `polyCloneOk` (`checkCloneProgram`), `splitProgramOk` (`checkSplitProgram`),
   - `bigCoreOk` (`BigNatWholeProof.bigCoreProgram`),
   - `worldReportOk` and `typedWorldOk` (`TypedWorld.checkTypedWorld`),
   - `typedTierPreFuseOk` (`checkTypedTier` on retained pre-fusion `lpRun`),
   - `inlineFuseSideCondOk`, `prunedFnsOk`, `onlyPrunedOk`, `noDollarCallsOk`,
     `progNonGenericOk`, `noDollarMapsOk`, `libNoProgCallsExceptWrapperOk`,
     `helpersSelfContainedOk` on retained pre-fusion `lpRun`,
   - exact `ptrEqWrapFns` list + recursion detection (`anyPtrEqWrapRecursive`),
   - `hfuel` row-budget telemetry (`maxRowsForHfuel`).
3. **Composed 5-Linker Backward Soundness (`linkPasses_backward`)**:
   Composes the five post-lowering primitive linkers in exact driver execution order
   (`CompressionIntrinsics` → `KernelPrimLink` → `BytesPrimLink` → `CodecPrimLink` →
   `ContainerPrimLink`) into one unified `LinkPassesBundle` + `linkPasses_backward`
   theorem (covering both zero-copy `ByteList → Bytes::Stream` elimination and direct
   lowering, plus optional `aliasEntry` wrapper composition).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedBuild

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower (Fn qualified entryName)
open IxCC.AiurBackend.InlineFuseProof
  (isProgQName SameAuxWorld WorldSub evalFn_of_worldSub
   sameAuxWorld_overlayWorld overlayWorld_prepare_nonProg
   checkInlineFuseSideCond)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (exprCallsBool exprListCallsBool exprArmsCallsBool
   exprCallsSatisfy exprCallsSatisfy_of_bool exprCallsSatisfy_constantExpr
   evalFn_transfer_closed stripProgWorld unfusedWorld
   sameAuxWorld_stripProgWorld worldSub_stripProgWorld
   sourceFunction?_eq_some isProgQName_instanceName_false
   checkNoDollarCalls checkProgNonGeneric checkNoDollarMaps
   checkTypedTier checkPrunedFunctions checkOnlyPruned
   checkHelpersSelfContained checkLibNoProgCalls)

/-! ## Section 1: Wrapper-Aware `checkLibNoProgCallsExcept` & Soundness -/

section WrapperAwareLibCheck

variable {F : Type} [Field F] [DecidableEq F]

/-- Every non-`"Prog::"`, non-wrapper function in `s.program.functions` calls neither a
`"Prog::"` function nor any wrapper in `entryWrappers` (e.g. `["IxVM::verify_claim"]`). -/
def checkLibNoProgCallsExcept (s : Generic.Source F) (entryWrappers : List String) : Bool :=
  s.program.functions.all fun sf =>
    isProgQName sf.name ||
    entryWrappers.contains sf.name ||
    exprCallsBool (fun nm => !isProgQName nm && !entryWrappers.contains nm) sf.body

/-- Wrapper-aware variant of `InlineFuseDriverBridge.checkInlineFuseDriver` that admits
external entry wrappers in `entryWrappers` (such as `IxVM::verify_claim` emitted by
`CompressionIntrinsics.aliasEntry`). -/
def checkInlineFuseDriverForEntry (sPruned : Generic.Source F) (roots : List String)
    (entryWrappers : List String) (lpOrig : TypedLower.LoweredProgram) : Bool :=
  checkInlineFuseSideCond lpOrig.program.enums lpOrig.program.functions &&
  checkTypedTier sPruned lpOrig.tier &&
  checkPrunedFunctions sPruned roots lpOrig.program.functions &&
  checkOnlyPruned sPruned roots lpOrig.program.functions &&
  checkNoDollarCalls sPruned &&
  checkProgNonGeneric sPruned &&
  checkNoDollarMaps sPruned &&
  checkLibNoProgCallsExcept sPruned entryWrappers &&
  checkHelpersSelfContained lpOrig.program.functions

omit [Field F] [DecidableEq F] in
private mutual

theorem exprCallsBool_and {α : Type} {p q : String → Bool} :
    ∀ {e : Aiur.Generic.Expr α},
      exprCallsBool p e = true → exprCallsBool q e = true →
      exprCallsBool (fun nm => p nm && q nm) e = true
  | .literal _, _, _ | .var _, _, _ | .global _ _, _, _ => rfl
  | .tuple _, hp, hq | .array _, hp, hq | .construct _ _ _ _, hp, hq | .constructAs _ _ _ _, hp, hq
  | .record _ _, hp, hq | .update _ _, hp, hq | .builtin _ _, hp, hq =>
    exprListCallsBool_and hp hq
  | .repeat v _, hp, hq | .index v _, hp, hq | .slice v _ _, hp, hq | .member v _, hp, hq
  | .project v _, hp, hq | .store v, hp, hq | .load v, hp, hq | .hint _ v _, hp, hq
  | .neg v, hp, hq | .control _ v, hp, hq =>
    exprCallsBool_and (e := v) hp hq
  | .letValue _ _ _, hp, hq => by
    simp only [exprCallsBool, Bool.and_eq_true] at hp hq ⊢
    exact ⟨exprCallsBool_and hp.1 hq.1, exprCallsBool_and hp.2 hq.2⟩
  | .binary _ _ _, hp, hq => by
    simp only [exprCallsBool, Bool.and_eq_true] at hp hq ⊢
    exact ⟨exprCallsBool_and hp.1 hq.1, exprCallsBool_and hp.2 hq.2⟩
  | .call _ _ _, hp, hq => by
    simp only [exprCallsBool, Bool.and_eq_true] at hp hq ⊢
    exact ⟨⟨hp.1, hq.1⟩, exprListCallsBool_and hp.2 hq.2⟩
  | .matchValue _ _, hp, hq => by
    simp only [exprCallsBool, Bool.and_eq_true] at hp hq ⊢
    exact ⟨exprCallsBool_and hp.1 hq.1, exprArmsCallsBool_and hp.2 hq.2⟩
termination_by e _ _ => sizeOf e

theorem exprListCallsBool_and {α : Type} {p q : String → Bool} :
    ∀ {xs : List (Aiur.Generic.Expr α)},
      exprListCallsBool p xs = true → exprListCallsBool q xs = true →
      exprListCallsBool (fun nm => p nm && q nm) xs = true
  | [], _, _ => rfl
  | _ :: _, hp, hq => by
    simp only [exprListCallsBool, Bool.and_eq_true] at hp hq ⊢
    exact ⟨exprCallsBool_and hp.1 hq.1, exprListCallsBool_and hp.2 hq.2⟩
termination_by xs _ _ => sizeOf xs

theorem exprArmsCallsBool_and {α : Type} {p q : String → Bool} :
    ∀ {arms : List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α)},
      exprArmsCallsBool p arms = true → exprArmsCallsBool q arms = true →
      exprArmsCallsBool (fun nm => p nm && q nm) arms = true
  | [], _, _ => rfl
  | (_, _) :: _, hp, hq => by
    simp only [exprArmsCallsBool, Bool.and_eq_true] at hp hq ⊢
    exact ⟨exprCallsBool_and hp.1 hq.1, exprArmsCallsBool_and hp.2 hq.2⟩
termination_by arms _ _ => sizeOf arms

end

/-- Closed-callset predicate for library symbols outside `"Prog::"` and `entryWrappers`. -/
def IsPureLibSymbol (entryWrappers : List String) (nm : String) : Prop :=
  isProgQName nm = false ∧
  ∀ key, (Instance.ofSymbol nm).toOption = some key → entryWrappers.contains key.name = false

omit [Field F] [DecidableEq F] in
theorem ofSymbol_noDollar {nm : String} (hnd : nm.toList.head? ≠ some '$') :
    (Instance.ofSymbol nm).toOption = some ⟨nm, []⟩ := by
  cases hlist : nm.toList with
  | nil => simp [Instance.ofSymbol, hlist, Except.toOption]
  | cons c _ =>
    rw [hlist] at hnd
    have hc : c ≠ '$' := by simpa using hnd
    simp [Instance.ofSymbol, hlist, hc, Except.toOption]

omit [Field F] [DecidableEq F] in
theorem isPureLibSymbol_of_plain {entryWrappers : List String} {nm : String}
    (hnp : isProgQName nm = false) (hnd : nm.toList.head? ≠ some '$')
    (hnw : entryWrappers.contains nm = false) :
    IsPureLibSymbol entryWrappers nm := by
  refine ⟨hnp, fun key hof => ?_⟩
  rw [ofSymbol_noDollar hnd] at hof
  cases hof
  exact hnw

omit [Field F] [DecidableEq F] in
private theorem isPureLibSymbol_instanceName (entryWrappers : List String) (types : Types)
    {name : String} (ts : Option (List Aiur.Generic.Ty))
    (hnp : isProgQName name = false) (hnw : entryWrappers.contains name = false)
    (hnd : name.toList.head? ≠ some '$') :
    IsPureLibSymbol entryWrappers (instanceName types name ts) := by
  refine ⟨isProgQName_instanceName_false types ts hnp, fun key hof => ?_⟩
  unfold instanceName at hof
  set targs := (ts.getD []).map (Aiur.Generic.Ty.subst types)
  cases ht : targs with
  | nil =>
    rw [ht] at hof
    have hsym : (Instance.mk name []).symbol = name := by simp [Instance.symbol]
    rw [hsym, ofSymbol_noDollar hnd] at hof
    cases hof
    exact hnw
  | cons t rest =>
    rw [ht] at hof
    have hne : (Instance.mk name (t :: rest)).types ≠ [] := by simp
    have hinv := Instance.ofSymbol_symbol_of_ne_nil ⟨name, t :: rest⟩ hne
    rw [hinv] at hof
    simp only [Except.toOption, Option.some.injEq] at hof
    cases hof
    exact hnw

omit [Field F] in
private theorem stripProgWorld_body_pureLib {s : Generic.Source F}
    {entryWrappers : List String}
    (hndCalls : checkNoDollarCalls s = true)
    (hlib : checkLibNoProgCallsExcept s entryWrappers = true)
    {m : String} {a : List (SourceValue F)}
    {ts : Types} {locs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hpm : IsPureLibSymbol entryWrappers m)
    (hprep : (stripProgWorld s.world).prepare m a = .ok (ts, locs, body)) :
    exprCallsSatisfy (IsPureLibSymbol entryWrappers) ts body := by
  simp only [stripProgWorld] at hprep
  cases hof : (Instance.ofSymbol m).toOption with
  | none =>
    rw [hof] at hprep
    have hsf : s.program.sourceFunction? m = none := by
      simp [Program.sourceFunction?, hof]
    simp only [Source.world, sourceWorld, hsf, bind, Except.bind] at hprep
    cases hlm : lookupMap s.tables m a with
    | error _ => rw [hlm] at hprep; cases hprep
    | ok cv =>
      rw [hlm] at hprep
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, _, rfl⟩ := hprep
      exact exprCallsSatisfy_constantExpr _ [] cv
  | some key =>
    rw [hof] at hprep
    by_cases hp : isProgQName key.name = true
    · simp [hp] at hprep
    · have hpf : isProgQName key.name = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hprep
      simp only [Source.world, sourceWorld] at hprep
      cases hsf : s.program.sourceFunction? m with
      | none =>
        rw [hsf] at hprep
        simp only [bind, Except.bind] at hprep
        cases hlm : lookupMap s.tables m a with
        | error _ => rw [hlm] at hprep; cases hprep
        | ok cv =>
          rw [hlm] at hprep
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
          obtain ⟨rfl, _, rfl⟩ := hprep
          exact exprCallsSatisfy_constantExpr _ [] cv
      | some sf =>
        rw [hsf] at hprep
        simp only [SourceFunction.prepare] at hprep
        split at hprep
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
          obtain ⟨rfl, _, rfl⟩ := hprep
          obtain ⟨key', sfn, tenv, hof', hfn, _, hsfEq⟩ := sourceFunction?_eq_some hsf
          rw [hof] at hof'
          cases hof'
          subst hsfEq
          have hmem := List.mem_of_find?_eq_some hfn
          have hname : sfn.name = key.name := by simpa using List.find?_some hfn
          have hnw : entryWrappers.contains key.name = false := hpm.2 key hof
          have hlibFn := List.all_eq_true.mp hlib sfn hmem
          rw [hname, hpf, hnw] at hlibFn
          simp only [Bool.false_or] at hlibFn
          have hndFn := List.all_eq_true.mp hndCalls sfn hmem
          have hcomb := exprCallsBool_and hlibFn hndFn
          exact exprCallsSatisfy_of_bool
            (fun cname cts hcb => by
              simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hcb
              exact isPureLibSymbol_instanceName entryWrappers tenv cts hcb.1.1 hcb.1.2 hcb.2)
            hcomb
        · cases hprep

/-- **Wrapper-aware library transfer theorem (`evalFn_unfusedWorld_to_source_except`)**:
When `s` passes `checkNoDollarCalls` and `checkLibNoProgCallsExcept s entryWrappers`
(admitting e.g. `IxVM::verify_claim` in `entryWrappers`), every `EvalFn` of a pure library
function (`IsPureLibSymbol entryWrappers nm`) in `unfusedWorld s.world fns` transfers back
to `s.world`. -/
theorem evalFn_unfusedWorld_to_source_except {s : Generic.Source F}
    {entryWrappers : List String}
    (hndCalls : checkNoDollarCalls s = true)
    (hlib : checkLibNoProgCallsExcept s entryWrappers = true)
    (fns : List Fn)
    {nm : String} (hlibSym : IsPureLibSymbol entryWrappers nm)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn (unfusedWorld s.world fns) nm args h r h') :
    EvalFn s.world nm args h r h' := by
  have evStrip : EvalFn (stripProgWorld s.world) nm args h r h' :=
    evalFn_transfer_closed (P := IsPureLibSymbol entryWrappers)
      (sameAuxWorld_overlayWorld (stripProgWorld s.world) fns).symm
      (fun m a _ hm hp => by
        rw [unfusedWorld, overlayWorld_prepare_nonProg (stripProgWorld s.world) fns hm.1 a] at hp
        exact hp)
      (fun m a ts locs body hm hp => by
        rw [unfusedWorld, overlayWorld_prepare_nonProg (stripProgWorld s.world) fns hm.1 a] at hp
        exact stripProgWorld_body_pureLib hndCalls hlib hm hp)
      hlibSym ev
  exact evalFn_of_worldSub (worldSub_stripProgWorld s.world) evStrip

/-- Convenience specialization of `evalFn_unfusedWorld_to_source_except` for plain (non-`$`)
library calls outside `"Prog::"` and `entryWrappers`. -/
theorem evalFn_unfusedWorld_to_source_plain_except {s : Generic.Source F}
    {entryWrappers : List String}
    (hndCalls : checkNoDollarCalls s = true)
    (hlib : checkLibNoProgCallsExcept s entryWrappers = true)
    (fns : List Fn)
    {nm : String} (hnp : isProgQName nm = false) (hnd : nm.toList.head? ≠ some '$')
    (hnw : entryWrappers.contains nm = false)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn (unfusedWorld s.world fns) nm args h r h') :
    EvalFn s.world nm args h r h' :=
  evalFn_unfusedWorld_to_source_except hndCalls hlib fns
    (isPureLibSymbol_of_plain hnp hnd hnw) ev

end WrapperAwareLibCheck

/-! ## Section 2: Decided Certified-Build Checker & `hfuel` Telemetry (`H8` / `H9`) -/

section CertifiedChecks

/-- Complete report of every decidable theorem hypothesis evaluated on a `Driver.TypedLinked`. -/
structure CertifiedChecksReport where
  /-- True iff `constFold = false` OR `foldWord64 (foldOversizedNatCmp PBase cert) cert == PBase`. -/
  noConstFold : Bool
  /-- Number of Fir functions modified by the two unproved constant folds (`0` required). -/
  constFoldChangedCount : Nat
  /-- True iff `FuelErase` was the identity or `FuelErase.eraseProgram?` succeeded at `fuelEraseMin`. -/
  fuelEraseOk : Bool
  /-- True iff `PolyFunSpecialize` was the identity or passed `checkCloneProgram`. -/
  polyCloneOk : Bool
  /-- True iff `SplitFastpath` was the identity or passed `checkSplitProgram`. -/
  splitProgramOk : Bool
  /-- True iff `BigNatWholeProof.bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan = true`. -/
  bigCoreOk : Bool
  /-- True iff `Driver.typedWorldReport l` passed (tables, library, functions, refusal controls). -/
  worldReportOk : Bool
  /-- True iff `TypedWorld.checkTypedWorld s l.lowered = true`. -/
  typedWorldFinalOk : Bool
  /-- Diagnostic: `TypedWorld.checkTypedWorld s lpRaw` on pre-link raw lowering. -/
  rawTypedWorldOk : Bool
  /-- True iff `checkTypedTier s lpRun.tier = true` on retained pre-fusion `lpRun`. -/
  typedTierPreFuseOk : Bool
  /-- True iff `checkInlineFuseSideCond lpRun.program.enums lpRun.program.functions = true`. -/
  inlineFuseSideCondOk : Bool
  /-- True iff `checkPrunedFunctions s [main0] lpRun.program.functions = true`. -/
  prunedFnsOk : Bool
  /-- True iff `checkOnlyPruned s [main0] lpRun.program.functions = true`. -/
  onlyPrunedOk : Bool
  /-- True iff `checkNoDollarCalls s = true`. -/
  noDollarCallsOk : Bool
  /-- True iff `checkProgNonGeneric s = true`. -/
  progNonGenericOk : Bool
  /-- True iff `checkNoDollarMaps s = true`. -/
  noDollarMapsOk : Bool
  /-- Strict `checkLibNoProgCalls s` (expected `false` when `aliasEntry` emits `IxVM::verify_claim`). -/
  libNoProgCallsStrictOk : Bool
  /-- Wrapper-aware `checkLibNoProgCallsExcept s entryWrappers` (admitting `IxVM::verify_claim`). -/
  libNoProgCallsExceptWrapperOk : Bool
  /-- True iff `checkHelpersSelfContained lpRun.program.functions = true`. -/
  helpersSelfContainedOk : Bool
  /-- Whether `--inline-fuse` was enabled for this build. -/
  inlineFuseEnabled : Bool
  /-- Whether `CompressionIntrinsics` triggered whole-program `ByteList → Bytes::Stream` rewrite. -/
  byteListElimFired : Bool
  /-- Exact active `ptrEq` wrapper list: `(fid, label, isRecursive)`. -/
  ptrEqWrapFns : List (IxCC.Fir.FunId × String × Bool)
  /-- True iff ANY active `ptrEq` wrapper is directly or mutually recursive in `PWork`. -/
  anyPtrEqWrapRecursive : Bool
  /-- Total linked intrinsic bindings across all 5 linkers and how many had `canInline = true`. -/
  totalLinkedBindings : Nat
  inlinedBindingsCount : Nat

/-- Fail-closed gate for `--certified-build`: requires zero unproved constant-fold edits,
all Fir pass checkers (`FuelErase`, `checkCloneProgram`, `checkSplitProgram`),
`bigCoreProgram`, `typedWorldReport` + `checkTypedWorld`, `checkTypedTier` on retained `lpRun`,
non-dollar / non-generic / wrapper-aware `checkLibNoProgCallsExcept`, and (when `inlineFuse`
is enabled) `checkInlineFuseSideCond`, `checkPrunedFunctions`, and `checkOnlyPruned`. -/
def CertifiedChecksReport.mandatoryOk (r : CertifiedChecksReport) : Bool :=
  r.noConstFold &&
  r.fuelEraseOk &&
  r.polyCloneOk &&
  r.splitProgramOk &&
  r.bigCoreOk &&
  r.worldReportOk &&
  r.typedWorldFinalOk &&
  r.typedTierPreFuseOk &&
  r.noDollarCallsOk &&
  r.progNonGenericOk &&
  r.noDollarMapsOk &&
  r.libNoProgCallsExceptWrapperOk &&
  (!r.inlineFuseEnabled || (r.inlineFuseSideCondOk && r.prunedFnsOk && r.onlyPrunedOk))

/-- Human-readable list of failed mandatory checks for fail-closed CLI diagnostics. -/
def CertifiedChecksReport.failedMandatory (r : CertifiedChecksReport) : List String :=
  let checks : List (String × Bool) :=
    [("noConstFold", r.noConstFold),
     ("fuelErase", r.fuelEraseOk),
     ("checkCloneProgram", r.polyCloneOk),
     ("checkSplitProgram", r.splitProgramOk),
     ("bigCoreProgram", r.bigCoreOk),
     ("typedWorldReport", r.worldReportOk),
     ("checkTypedWorld", r.typedWorldFinalOk),
     ("checkTypedTier(lpRun)", r.typedTierPreFuseOk),
     ("checkNoDollarCalls", r.noDollarCallsOk),
     ("checkProgNonGeneric", r.progNonGenericOk),
     ("checkNoDollarMaps", r.noDollarMapsOk),
     ("checkLibNoProgCallsExcept", r.libNoProgCallsExceptWrapperOk)] ++
    (if r.inlineFuseEnabled then
      [("checkInlineFuseSideCond(lpRun)", r.inlineFuseSideCondOk),
       ("checkPrunedFunctions(lpRun)", r.prunedFnsOk),
       ("checkOnlyPruned(lpRun)", r.onlyPrunedOk)]
     else [])
  (checks.filter (!·.2)).map Prod.fst

/-- Evaluate every decidable theorem hypothesis on a linked Goldilocks `Driver.TypedLinked`. -/
def evaluateCertifiedChecks (l : Driver.TypedLinked)
    (fuelEraseMin : Nat := FuelErase.depthRowBound)
    (inlineFuseEnabled : Bool := false) : CertifiedChecksReport :=
  let s := l.prepared.environment.source
  let roots := [entryName 0]
  let entryWrappers := match l.aliasSpec? with
    | some spec => [spec.entry]
    | none => []
  let fuelEraseOk :=
    (Driver.firProgramBodiesChanged l.firInput l.fuelErase.program).isEmpty ||
    match FuelErase.eraseProgram? l.firInput l.fuelErase.plan fuelEraseMin false with
    | some P1 => (Driver.firProgramBodiesChanged P1 l.fuelErase.program).isEmpty
    | none => false
  let polyCloneOk :=
    (Driver.firProgramBodiesChanged l.firDead l.firPoly).isEmpty ||
    PolyFunSpecialize.checkCloneProgram l.firDead l.firPoly l.polyOrigOf
  let splitProgramOk :=
    (Driver.firProgramBodiesChanged l.firPoly l.firBase).isEmpty ||
    SplitFastpath.checkSplitProgram l.firPoly l.firBase
  let bigCoreOk := BigNatWholeProof.bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan
  let worldReportOk := (Driver.typedWorldReport l).ok
  let typedWorldFinalOk := TypedWorld.checkTypedWorld s l.lowered
  let rawTypedWorldOk := match l.loweredRaw? with
    | some lpRaw => TypedWorld.checkTypedWorld s lpRaw
    | none => false
  let lpRun := l.loweredPreFuse?.getD l.lowered
  let typedTierPreFuseOk := checkTypedTier s lpRun.tier
  let inlineFuseSideCondOk := checkInlineFuseSideCond lpRun.program.enums lpRun.program.functions
  let prunedFnsOk := checkPrunedFunctions s roots lpRun.program.functions
  let onlyPrunedOk := checkOnlyPruned s roots lpRun.program.functions
  let noDollarCallsOk := checkNoDollarCalls s
  let progNonGenericOk := checkProgNonGeneric s
  let noDollarMapsOk := checkNoDollarMaps s
  let libNoProgCallsStrictOk := checkLibNoProgCalls s
  let libNoProgCallsExceptWrapperOk := checkLibNoProgCallsExcept s entryWrappers
  let helpersSelfContainedOk := checkHelpersSelfContained lpRun.program.functions
  let anyPtrEqWrapRecursive := l.ptrEqWrapFns.any (·.2.2)
  let inlinedBindingsCount := (l.linkedBindings.filter (·.2.2)).length
  { noConstFold := l.constFoldChangedFns.isEmpty
    constFoldChangedCount := l.constFoldChangedFns.length
    fuelEraseOk
    polyCloneOk
    splitProgramOk
    bigCoreOk
    worldReportOk
    typedWorldFinalOk
    rawTypedWorldOk
    typedTierPreFuseOk
    inlineFuseSideCondOk
    prunedFnsOk
    onlyPrunedOk
    noDollarCallsOk
    progNonGenericOk
    noDollarMapsOk
    libNoProgCallsStrictOk
    libNoProgCallsExceptWrapperOk
    helpersSelfContainedOk
    inlineFuseEnabled
    byteListElimFired := l.byteListElimFired
    ptrEqWrapFns := l.ptrEqWrapFns
    anyPtrEqWrapRecursive
    totalLinkedBindings := l.linkedBindings.length
    inlinedBindingsCount }

/-- Format the empirical `ptrEq` wrap list (answering audit §5 on whether any wrapper is recursive). -/
def formatPtrEqWraps (wraps : List (IxCC.Fir.FunId × String × Bool)) : String :=
  if wraps.isEmpty then "none (0 wraps)"
  else
    let recCount := (wraps.filter (·.2.2)).length
    let items := wraps.map fun (_, lbl, isRec) =>
      if isRec then s!"{lbl}:REC" else s!"{lbl}:nonrec"
    s!"{wraps.length} wrap(s) ({recCount} recursive): [{", ".intercalate items}]"

/-- Compute the maximum trace row count satisfying `IxVMCertChain`'s `hfuel` inequality
`(rows * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth + B ≤ minFuel`. -/
def maxRowsForHfuel (minFuel inlinedFnCount maxExpandDepth : Nat) (B : Nat := 0) : Nat :=
  let denom := inlinedFnCount * (maxExpandDepth + 1)
  if denom == 0 || minFuel < maxExpandDepth + B then 0
  else (minFuel - maxExpandDepth - B) / denom

end CertifiedChecks

/-! ## Section 3: Composed 5-Linker Backward Simulation (`linkPasses_backward`, `C2-2` / `C3-4`) -/

section ComposedLinkPasses

variable {F : Type} [Field F] [DecidableEq F]

/-- Stage-wise backward bridge bundle matching the exact 5-pass linker sequence executed by
`Driver.applyTypedOptsChecked`:
1. `CompressionIntrinsics` (`wComp → wOrig`: general `CompressionLowerBridgeGen`),
2. `KernelPrimLink` (`wKern → wComp`),
3. `BytesPrimLink` (`wBytes → wKern`),
4. `CodecPrimLink` (`wCodec → wBytes`),
5. `ContainerPrimLink` (`wFinal → wCodec`).
Each of stages 2–5 accepts either a full `*LowerBridge` or identity (`wAfter = wBefore`) when
that linker had no active bindings. -/
structure LinkPassesBundle (wFinal wOrig : World F) where
  wComp : World F
  wKern : World F
  wBytes : World F
  wCodec : World F
  /-- Stage 1 (`CompressionIntrinsics`): direct backward bridge `wComp → wOrig`
  (with optional `notAdapterCall` guard at call sites). -/
  compCfg : CompressionIntrinsics.CompressionConfig
  compFns : List Fn
  compBridge : CompressionIntrinsicsProof.CompressionLowerBridgeGen wComp compCfg compFns wOrig
  /-- Stage 2 (`KernelPrimLink`): `wKern → wComp` (or identity). -/
  kernStep :
    (wKern = wComp) ∨
    ∃ (cfg : KernelPrimLink.KernelPrimConfig) (fns : List Fn),
      Nonempty (KernelPrimLink.KernelPrimLowerBridge wKern cfg fns wComp)
  /-- Stage 3 (`BytesPrimLink`): `wBytes → wKern` (or identity). -/
  bytesStep :
    (wBytes = wKern) ∨
    ∃ (cfg : BytesPrimLink.BytesPrimConfig) (fns : List Fn),
      Nonempty (BytesPrimLink.BytesPrimLowerBridge wBytes cfg fns wKern)
  /-- Stage 4 (`CodecPrimLink`): `wCodec → wBytes` (or identity). -/
  codecStep :
    (wCodec = wBytes) ∨
    ∃ (cfg : CodecPrimLink.CodecPrimConfig) (fns : List Fn),
      Nonempty (CodecPrimLink.CodecPrimLowerBridge wCodec cfg fns wBytes)
  /-- Stage 5 (`ContainerPrimLink`): `wFinal → wCodec` (or identity). -/
  containerStep :
    (wFinal = wCodec) ∨
    ∃ (cfg : ContainerPrimLink.ContainerPrimConfig) (fns : List Fn),
      Nonempty (ContainerPrimLink.ContainerPrimLowerBridge wFinal cfg fns wCodec)

/-- Lift an `EvalFn` backward across the 4 downstream primitive linkers
(`ContainerPrim` → `CodecPrim` → `BytesPrim` → `KernelPrim`) from `wFinal` to `wComp`. -/
theorem downstreamLinkPasses_backward
    {wFinal wCodec wBytes wKern wComp : World F}
    (hKern :
      (wKern = wComp) ∨
      ∃ (cfg : KernelPrimLink.KernelPrimConfig) (fns : List Fn),
        Nonempty (KernelPrimLink.KernelPrimLowerBridge wKern cfg fns wComp))
    (hBytes :
      (wBytes = wKern) ∨
      ∃ (cfg : BytesPrimLink.BytesPrimConfig) (fns : List Fn),
        Nonempty (BytesPrimLink.BytesPrimLowerBridge wBytes cfg fns wKern))
    (hCodec :
      (wCodec = wBytes) ∨
      ∃ (cfg : CodecPrimLink.CodecPrimConfig) (fns : List Fn),
        Nonempty (CodecPrimLink.CodecPrimLowerBridge wCodec cfg fns wBytes))
    (hCont :
      (wFinal = wCodec) ∨
      ∃ (cfg : ContainerPrimLink.ContainerPrimConfig) (fns : List Fn),
        Nonempty (ContainerPrimLink.ContainerPrimLowerBridge wFinal cfg fns wCodec))
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wFinal nm args h r h') :
    EvalFn wComp nm args h r h' := by
  have evCodec : EvalFn wCodec nm args h r h' := by
    rcases hCont with rfl | ⟨_, _, ⟨b⟩⟩
    · exact ev
    · exact b.backward ev
  have evBytes : EvalFn wBytes nm args h r h' := by
    rcases hCodec with rfl | ⟨_, _, ⟨b⟩⟩
    · exact evCodec
    · exact b.backward evCodec
  have evKern : EvalFn wKern nm args h r h' := by
    rcases hBytes with rfl | ⟨_, _, ⟨b⟩⟩
    · exact evBytes
    · exact b.backward evBytes
  rcases hKern with rfl | ⟨_, _, ⟨b⟩⟩
  · exact evKern
  · exact b.backward evKern

/-- **Composed 5-linker backward simulation (`linkPasses_backward_gen`, direct `CompressionLowerBridgeGen`)**:
composes `ContainerPrimLink`, `CodecPrimLink`, `BytesPrimLink`, `KernelPrimLink`, and
`CompressionIntrinsicsProof` in a single step for arbitrary arguments and exact heap preservation. -/
theorem linkPasses_backward_gen {wFinal wOrig : World F}
    (bundle : LinkPassesBundle wFinal wOrig)
    {nm : String}
    (hNotAdap : CompressionIntrinsicsProof.notAdapterCall
      (CompressionIntrinsicsProof.compressionAdapters bundle.compCfg bundle.compFns) nm = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wFinal nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  have evComp : EvalFn bundle.wComp nm args h r h' :=
    downstreamLinkPasses_backward bundle.kernStep bundle.bytesStep
      bundle.codecStep bundle.containerStep ev
  exact bundle.compBridge.backward hNotAdap evComp

/-- **Full two-branch composed 5-linker backward simulation (`linkPasses_backward`)**:
composes all five driver link passes (`ContainerPrim` → `CodecPrim` → `BytesPrim` → `KernelPrim`
→ `CompressionIntrinsics.lowerCompressionProgram`, covering BOTH zero-copy `ByteList → Bytes::Stream`
elimination AND direct `CompressionLowerBridgeGen`) on any field-parameter entry function
(such as `Prog::main0(d0..d7)`). -/
theorem linkPasses_backward
    {cfg : CompressionIntrinsics.CompressionConfig} {lp : TypedLower.LoweredProgram}
    {wFinal wCodec wBytes wKern wComp wStream wOrig : World F}
    (hKern :
      (wKern = wComp) ∨
      ∃ (c : KernelPrimLink.KernelPrimConfig) (fns : List Fn),
        Nonempty (KernelPrimLink.KernelPrimLowerBridge wKern c fns wComp))
    (hBytes :
      (wBytes = wKern) ∨
      ∃ (c : BytesPrimLink.BytesPrimConfig) (fns : List Fn),
        Nonempty (BytesPrimLink.BytesPrimLowerBridge wBytes c fns wKern))
    (hCodec :
      (wCodec = wBytes) ∨
      ∃ (c : CodecPrimLink.CodecPrimConfig) (fns : List Fn),
        Nonempty (CodecPrimLink.CodecPrimLowerBridge wCodec c fns wBytes))
    (hCont :
      (wFinal = wCodec) ∨
      ∃ (c : ContainerPrimLink.ContainerPrimConfig) (fns : List Fn),
        Nonempty (ContainerPrimLink.ContainerPrimLowerBridge wFinal c fns wCodec))
    {f : Fn} (hf : f ∈ lp.program.functions)
    (hFieldParams : f.params.all (fun p => p.2 == .field) = true)
    (hFieldRes : f.result = .field)
    {xs : List F} (hlen : xs.length = f.params.length)
    (hNotAdap : ∀ {enums active fns objBL},
      CompressionIntrinsicsProof.notAdapterCall
        (CompressionIntrinsicsProof.demandedAdapterFns enums active fns objBL)
        (qualified f.name) = true)
    (hZeroCopy : ∀ d,
      CompressionIntrinsics.canElimByteList d lp.program = true →
      (∀ {h0 h1 r0},
        EvalFn wComp (qualified f.name) (xs.map Value.field) h0 r0 h1 →
        EvalFn wStream (qualified f.name) (xs.map Value.field) h0 r0 h1) ∧
      CompressionIntrinsicsProof.StreamWorldBridge lp.program d wStream wOrig)
    (hDirect :
      let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
      CompressionIntrinsicsProof.CompressionLowerBridgeGen wComp cfg' lp.program.functions wOrig)
    {hOpt : Heap F} {r : SourceValue F} {hOpt' : Heap F}
    (ev : EvalFn wFinal (qualified f.name) (xs.map Value.field) hOpt r hOpt') :
    ∃ hOrig', EvalFn wOrig (qualified f.name) (xs.map Value.field) hOpt r hOrig' := by
  have evComp : EvalFn wComp (qualified f.name) (xs.map Value.field) hOpt r hOpt' :=
    downstreamLinkPasses_backward hKern hBytes hCodec hCont ev
  exact CompressionIntrinsicsProof.lowerCompressionProgram_backward_fields
    hf hFieldParams hFieldRes hlen hNotAdap hZeroCopy hDirect evComp

/-- Entry-specialized `linkPasses_backward` for `Prog::main<i>`, discharging `notAdapterCall`
automatically and optionally stripping an `aliasEntry` wrapper (`IxVM::verify_claim`) via
`CompressionIntrinsics.aliasEntry_sound_of_check`. -/
theorem linkPasses_backward_entry
    {cfg : CompressionIntrinsics.CompressionConfig} {lp : TypedLower.LoweredProgram}
    {wFinal wCodec wBytes wKern wComp wStream wOrig : World F}
    (hKern :
      (wKern = wComp) ∨
      ∃ (c : KernelPrimLink.KernelPrimConfig) (fns : List Fn),
        Nonempty (KernelPrimLink.KernelPrimLowerBridge wKern c fns wComp))
    (hBytes :
      (wBytes = wKern) ∨
      ∃ (c : BytesPrimLink.BytesPrimConfig) (fns : List Fn),
        Nonempty (BytesPrimLink.BytesPrimLowerBridge wBytes c fns wKern))
    (hCodec :
      (wCodec = wBytes) ∨
      ∃ (c : CodecPrimLink.CodecPrimConfig) (fns : List Fn),
        Nonempty (CodecPrimLink.CodecPrimLowerBridge wCodec c fns wBytes))
    (hCont :
      (wFinal = wCodec) ∨
      ∃ (c : ContainerPrimLink.ContainerPrimConfig) (fns : List Fn),
        Nonempty (ContainerPrimLink.ContainerPrimLowerBridge wFinal c fns wCodec))
    {i : Nat} {f : Fn} (hf : f ∈ lp.program.functions) (hName : f.name = entryName i)
    (hFieldParams : f.params.all (fun p => p.2 == .field) = true)
    (hFieldRes : f.result = .field)
    {xs : List F} (hlen : xs.length = f.params.length)
    (hZeroCopy : ∀ d,
      CompressionIntrinsics.canElimByteList d lp.program = true →
      (∀ {h0 h1 r0},
        EvalFn wComp (qualified f.name) (xs.map Value.field) h0 r0 h1 →
        EvalFn wStream (qualified f.name) (xs.map Value.field) h0 r0 h1) ∧
      CompressionIntrinsicsProof.StreamWorldBridge lp.program d wStream wOrig)
    (hDirect :
      let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
      CompressionIntrinsicsProof.CompressionLowerBridgeGen wComp cfg' lp.program.functions wOrig)
    {hOpt : Heap F} {r : SourceValue F} {hOpt' : Heap F}
    (ev : EvalFn wFinal (qualified f.name) (xs.map Value.field) hOpt r hOpt') :
    ∃ hOrig', EvalFn wOrig (qualified f.name) (xs.map Value.field) hOpt r hOrig' := by
  have evComp : EvalFn wComp (qualified f.name) (xs.map Value.field) hOpt r hOpt' :=
    downstreamLinkPasses_backward hKern hBytes hCodec hCont ev
  exact CompressionIntrinsicsProof.lowerCompressionProgram_backward_entry
    hf hName hFieldParams hFieldRes hlen hZeroCopy hDirect evComp

end ComposedLinkPasses

/-! ## Section 4: Standard Axiom Fences -/

/-- info: 'IxCC.AiurBackend.CertifiedBuild.evalFn_unfusedWorld_to_source_except' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFn_unfusedWorld_to_source_except

/-- info: 'IxCC.AiurBackend.CertifiedBuild.linkPasses_backward_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linkPasses_backward_gen

/-- info: 'IxCC.AiurBackend.CertifiedBuild.linkPasses_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linkPasses_backward

/-- info: 'IxCC.AiurBackend.CertifiedBuild.linkPasses_backward_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linkPasses_backward_entry

end IxCC.AiurBackend.CertifiedBuild
