import IxCCAiur.U32WorldSpecConstructive
import IxCCAiur.InlineFuseCheck
import IxCCAiur.TypedBackward

set_option linter.unusedTactic false
set_option autoImplicit false

namespace IxCC.AiurBackend.InlineFuseDriverBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN
   evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv evalExprN_call_inv)
open IxCC.AiurBackend.World
open IxCC.AiurBackend.InlineFuse
open IxCC.AiurBackend.InlineFuseProof

section DriverChecksFull

variable {F : Type} [Field F] [DecidableEq F]

/-- Combined computable driver check on a pruned fused source `sPruned` and unfused
`LoweredProgram` `lpOrig`. -/
def checkInlineFuseDriver (sPruned : Generic.Source F) (roots : List String)
    (lpOrig : LoweredProgram) (profileRows : Std.HashMap String Nat := {}) : Bool :=
  checkInlineFuseSideCond lpOrig.program.enums lpOrig.program.functions &&
  checkTypedTier sPruned lpOrig.tier &&
  checkPrunedFunctions sPruned roots lpOrig.program.functions profileRows &&
  checkOnlyPruned sPruned roots lpOrig.program.functions profileRows &&
  checkNoDollarCalls sPruned &&
  checkProgNonGeneric sPruned &&
  checkNoDollarMaps sPruned &&
  checkLibNoProgCalls sPruned &&
  checkHelpersSelfContained lpOrig.program.functions

/-- Combined computable driver check exempting outer non-`"Prog::"` wrapper names in `skip`
(e.g., `skip := ["IxVM::verify_claim"]`, closing `A1-7`). -/
def checkInlineFuseDriverExcept (skip : List String) (sPruned : Generic.Source F)
    (roots : List String) (lpOrig : LoweredProgram)
    (profileRows : Std.HashMap String Nat := {}) : Bool :=
  skip.all (fun nm => !isProgQName nm) &&
  checkInlineFuseSideCond lpOrig.program.enums lpOrig.program.functions &&
  checkTypedTier sPruned lpOrig.tier &&
  checkPrunedFunctions sPruned roots lpOrig.program.functions profileRows &&
  checkOnlyPruned sPruned roots lpOrig.program.functions profileRows &&
  checkNoDollarCalls sPruned &&
  checkNoCallsTo skip sPruned &&
  checkProgNonGeneric sPruned &&
  checkNoDollarMaps sPruned &&
  checkLibNoProgCallsExcept skip sPruned &&
  checkHelpersSelfContained lpOrig.program.functions


end DriverChecksFull

/-! ## Section 4: `TypedLoweredWorld` Transfer and Driver-Level Backward Bridges -/

section DriverBridges

variable {F : Type} [Field F] [DecidableEq F]

/-- Discharge `TypedLoweredWorld` for `unfusedWorld s.world lpOrig.program.functions`
directly from `checkTypedTier s lpOrig.tier`, `checkLibNoProgCalls s`, and function-name
uniqueness (no duplicate preparation of the unfused source required). -/
theorem typedLoweredWorld_unfusedWorld (fc : FieldCompatible64 F)
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : LoweredProgram}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lpOrig)
    {s : Generic.Source F}
    (htier : checkTypedTier s lpOrig.tier = true)
    (hlib : checkLibNoProgCalls s = true)
    (hnd : (lpOrig.program.functions.map (·.name)).Nodup) :
    TypedLoweredWorld P cert sched lpOrig (unfusedWorld s.world lpOrig.program.functions) := by
  have htr : ∀ nm args h r h', isProgQName nm = false →
      EvalFn (unfusedWorld s.world lpOrig.program.functions) nm args h r h' →
      EvalFn s.world nm args h r h' :=
    fun _ _ _ _ _ hnp ev => evalFn_unfusedWorld_to_source hlib lpOrig.program.functions hnp ev
  refine ⟨⟨_, hlow⟩, ?_, ?_, ?_, overlayWorld_hasFns (stripProgWorld s.world) hnd⟩
  · intro hne
    apply byteCheckSpec_transfer htr
    cases ht : lpOrig.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htier
      exact byteCheckSpec_false_of_check htier
    | u32 =>
      rw [ht] at htier
      simp only [checkTypedTier, Bool.and_eq_true] at htier
      exact (TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1 htier.2).u8_from_fields
    | u64 =>
      rw [ht] at htier
      simp only [checkTypedTier, Bool.and_eq_true] at htier
      exact byteCheckSpec_true_of_u64LibraryWorld
        (u64LibraryWorld_of_check s (u8TablesMatch_of_check htier.1.1) htier.2)
  · intro hu64
    apply u64Contracts_transfer htr
    rw [hu64] at htier
    simp only [checkTypedTier, Bool.and_eq_true] at htier
    exact U64Contracts.ofLibraryWorld
      (u64LibraryWorld_of_check s (u8TablesMatch_of_check htier.1.1) htier.2)
      fc.toFieldCompatible
  · intro hu64
    apply u32LibraryContracts_transfer htr
    rw [hu64] at htier
    simp only [checkTypedTier, Bool.and_eq_true] at htier
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1.1 htier.1.2

/-- Discharge `TypedLoweredWorld` for `unfusedWorldExcept skip s.world lpOrig.program.functions`. -/
theorem typedLoweredWorld_unfusedWorldExcept (fc : FieldCompatible64 F)
    {skip : List String}
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : LoweredProgram}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lpOrig)
    {s : Generic.Source F}
    (htier : checkTypedTier s lpOrig.tier = true)
    (hlib : checkLibNoProgCallsExcept skip s = true)
    (hnd : (lpOrig.program.functions.map (·.name)).Nodup) :
    TypedLoweredWorld P cert sched lpOrig
      (unfusedWorldExcept skip s.world lpOrig.program.functions) := by
  have htr : ∀ nm args h r h', isProgQName nm = false →
      EvalFn (unfusedWorldExcept skip s.world lpOrig.program.functions) nm args h r h' →
      EvalFn s.world nm args h r h' :=
    fun _ _ _ _ _ hnp ev =>
      evalFn_unfusedWorldExcept_to_source hlib lpOrig.program.functions hnp ev
  refine ⟨⟨_, hlow⟩, ?_, ?_, ?_, overlayWorld_hasFns (stripProgAndSkipWorld skip s.world) hnd⟩
  · intro hne
    apply byteCheckSpec_transfer htr
    cases ht : lpOrig.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htier
      exact byteCheckSpec_false_of_check htier
    | u32 =>
      rw [ht] at htier
      simp only [checkTypedTier, Bool.and_eq_true] at htier
      exact (TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1 htier.2).u8_from_fields
    | u64 =>
      rw [ht] at htier
      simp only [checkTypedTier, Bool.and_eq_true] at htier
      exact byteCheckSpec_true_of_u64LibraryWorld
        (u64LibraryWorld_of_check s (u8TablesMatch_of_check htier.1.1) htier.2)
  · intro hu64
    apply u64Contracts_transfer htr
    rw [hu64] at htier
    simp only [checkTypedTier, Bool.and_eq_true] at htier
    exact U64Contracts.ofLibraryWorld
      (u64LibraryWorld_of_check s (u8TablesMatch_of_check htier.1.1) htier.2)
      fc.toFieldCompatible
  · intro hu64
    apply u32LibraryContracts_transfer htr
    rw [hu64] at htier
    simp only [checkTypedTier, Bool.and_eq_true] at htier
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1.1 htier.1.2

private theorem unpack_checkInlineFuseDriver {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {profileRows : Std.HashMap String Nat}
    (h : checkInlineFuseDriver sPruned roots lpOrig profileRows = true) :
    checkInlineFuseSideCond lpOrig.program.enums lpOrig.program.functions = true ∧
    checkTypedTier sPruned lpOrig.tier = true ∧
    checkPrunedFunctions sPruned roots lpOrig.program.functions profileRows = true ∧
    checkOnlyPruned sPruned roots lpOrig.program.functions profileRows = true ∧
    checkNoDollarCalls sPruned = true ∧
    checkProgNonGeneric sPruned = true ∧
    checkNoDollarMaps sPruned = true ∧
    checkLibNoProgCalls sPruned = true ∧
    checkHelpersSelfContained lpOrig.program.functions = true := by
  unfold checkInlineFuseDriver at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **Driver-level `InlineFuse` backward bridge (single prepared pruned source):**
connects `checkInlineFuseDriver sPruned roots lpOrig profileRows = true` directly to
`InlineFuseProof.inlineFuse_backward_checked`, lifting any `EvalFn sPruned.world` on a
function in `lpOrig.program.functions` into `unfusedWorld sPruned.world lpOrig.program.functions`. -/
theorem inlineFuse_driver_backward {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriver sPruned roots lpOrig profileRows = true)
    (spec0 : U32WorldSpec (unfusedWorld sPruned.world lpOrig.program.functions))
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hqnd : qnm.toList.head? ≠ some '$')
    (hsig : fnSigsOf lpOrig.program.functions qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) ptys args)
    (ev : EvalFn sPruned.world qnm args h r h') :
    EvalFn (unfusedWorld sPruned.world lpOrig.program.functions) qnm args h r h' ∧
      ValOk lpOrig.program.enums h' h'.length rty r := by
  obtain ⟨hchk, _, hpruned, honly, hndCalls, hng, hmaps, hlib, hhelp⟩ :=
    unpack_checkInlineFuseDriver hdrv
  have hnd := (checkInlineFuseSideCond_sound hchk).nodup
  have evClean : EvalFn (stripBogusProgDollar sPruned.world) qnm args h r h' :=
    evalFn_to_stripBogusProgDollar hndCalls hng hmaps hqnd ev
  exact inlineFuse_backward_checked
    (wPruned := stripBogusProgDollar sPruned.world)
    (wOrig := unfusedWorld sPruned.world lpOrig.program.functions)
    hchk
    ((sameAuxWorld_stripBogusProgDollar sPruned.world).trans
      (sameAuxWorld_unfusedWorld sPruned.world lpOrig.program.functions).symm)
    (stripBogusProgDollar_worldHasFns sPruned.world (worldHasFns_of_checkPrunedFunctions hpruned))
    (onlyPruned_of_checkOnlyPruned honly)
    (overlayWorld_hasFns (stripProgWorld sPruned.world) hnd)
    (overlayWorld_providesFns (stripProgWorld sPruned.world) hnd)
    (fun m a hm => stripBogusProgDollar_prepare_nonProg sPruned.world lpOrig.program.functions hm a)
    (libSelfContained_unfusedWorld hlib lpOrig.program.functions)
    (helpersSelfContained_unfusedWorld hlib hnd hhelp)
    spec0 hsig hargs evClean

/-- **Driver-level `InlineFuse` entrypoint bridge (automatic `ValOk` discharge):**
for any `Field`-only entrypoint `f ∈ lpOrig.program.functions`, lifts
`EvalFn sPruned.world (qualified f.name)` straight into
`EvalFn (unfusedWorld sPruned.world lpOrig.program.functions) (qualified f.name)`. -/
theorem inlineFuse_driver_entry_backward {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriver sPruned roots lpOrig profileRows = true)
    (spec0 : U32WorldSpec (unfusedWorld sPruned.world lpOrig.program.functions))
    {f : Fn} (hf : f ∈ lpOrig.program.functions)
    (hfo : ∀ p ∈ f.params, isFieldOnlyTy p.2 = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalFn sPruned.world (qualified f.name) args h r h') :
    EvalFn (unfusedWorld sPruned.world lpOrig.program.functions) (qualified f.name) args h r h' := by
  obtain ⟨hchk, _, hpruned, honly, hndCalls, hng, hmaps, hlib, hhelp⟩ :=
    unpack_checkInlineFuseDriver hdrv
  have hok0 := checkInlineFuseSideCond_sound hchk
  have evClean : EvalFn (stripBogusProgDollar sPruned.world) (qualified f.name) args h r h' :=
    evalFn_to_stripBogusProgDollar hndCalls hng hmaps (head?_ne_dollar_of_qualified f.name) ev
  exact inlineFuse_entry_backward
    (wPruned := stripBogusProgDollar sPruned.world)
    (wOrig := unfusedWorld sPruned.world lpOrig.program.functions)
    hok0
    ((sameAuxWorld_stripBogusProgDollar sPruned.world).trans
      (sameAuxWorld_unfusedWorld sPruned.world lpOrig.program.functions).symm)
    (stripBogusProgDollar_worldHasFns sPruned.world (worldHasFns_of_checkPrunedFunctions hpruned))
    (onlyPruned_of_checkOnlyPruned honly)
    (overlayWorld_hasFns (stripProgWorld sPruned.world) hok0.nodup)
    (overlayWorld_providesFns (stripProgWorld sPruned.world) hok0.nodup)
    (fun m a hm => stripBogusProgDollar_prepare_nonProg sPruned.world lpOrig.program.functions hm a)
    (libSelfContained_unfusedWorld hlib lpOrig.program.functions)
    (helpersSelfContained_unfusedWorld hlib hok0.nodup hhelp)
    spec0 hf hfo hlen evClean

/-- **End-to-end driver bridge composing `InlineFuse` with `TypedBackward.typed_backward_sound`:**
any `EvalFn` in the fused & pruned source `sPruned.world` on a `Fir` function `Prog::f<fid>`
lifts through `inlineFuse_driver_backward` and `typedLoweredWorld_unfusedWorld` directly to a
terminating `Fir.run P k fid vs = .ok v` with `TVR`-related output. -/
theorem inlineFuse_driver_typed_backward (fc : FieldCompatible64 F)
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : LoweredProgram} {sPruned : Generic.Source F} {roots : List String}
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lpOrig)
    (hnc : natCoreProgram P cert = true)
    (hdrv : checkInlineFuseDriver sPruned roots lpOrig profileRows = true)
    (spec0 : U32WorldSpec (unfusedWorld sPruned.world lpOrig.program.functions))
    {fid : Fir.FunId} {fd : Fir.Fun} (hfun : P.fun? fid = some fd) (hsz : fid < P.size)
    {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOf lpOrig.program.functions (qualified (funName fid)) = some (ptys, rty))
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) ptys ws)
    (htvrs : TVRs P cert (scanFeatures P) h
      ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn fid).var p))
      vs ws)
    (hvsOk : Fir.Shape.ValsOk cert dummyEnc (cert.fn fid).params vs)
    (ev : EvalFn sPruned.world (qualified (funName fid)) ws h r h') :
    ∃ k v, Fir.run P k fid vs = .ok v ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn fid).ret) v r := by
  obtain ⟨hchk, htier, _, _, _, _, _, hlib, _⟩ := unpack_checkInlineFuseDriver hdrv
  have hnd := (checkInlineFuseSideCond_sound hchk).nodup
  have lwOrig : TypedLoweredWorld P cert sched lpOrig
      (unfusedWorld sPruned.world lpOrig.program.functions) :=
    typedLoweredWorld_unfusedWorld fc hlow htier hlib hnd
  have evOrig : EvalFn (unfusedWorld sPruned.world lpOrig.program.functions)
      (qualified (funName fid)) ws h r h' :=
    (inlineFuse_driver_backward hdrv spec0 (head?_ne_dollar_of_qualified (funName fid))
      hsig hargs ev).1
  exact typed_backward_sound fc lwOrig (natCoreProgram_coreProgram hnc) hfun hsz htvrs hvsOk evOrig

/-- **Two-source driver bridge (`sPruned` + checked unfused `sOrig`):**
connects a separately prepared unfused source `sOrig` checked with
`TypedWorld.checkTypedWorld sOrig lpOrig = true` and a fused & pruned source `sPruned`
directly through `inlineFuse_backward_checked`, producing both the lifted `EvalFn` in
`unfusedWorld sOrig.world lpOrig.program.functions` and `TypedLoweredWorld` for it. -/
theorem inlineFuse_twoSource_driver_backward (fc : FieldCompatible64 F)
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : LoweredProgram} {sPruned sOrig : Generic.Source F} {roots : List String}
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lpOrig)
    (hchk : checkInlineFuseSideCond lpOrig.program.enums lpOrig.program.functions = true)
    (hOrigChk : checkTypedWorld sOrig lpOrig = true)
    (hPrunedChk : checkPrunedFunctions sPruned roots lpOrig.program.functions profileRows = true)
    (hOnlyChk : checkOnlyPruned sPruned roots lpOrig.program.functions profileRows = true)
    (hndCalls : checkNoDollarCalls sPruned = true)
    (hng : checkProgNonGeneric sPruned = true)
    (hmaps : checkNoDollarMaps sPruned = true)
    (hlibOrig : checkLibNoProgCalls sOrig = true)
    (hhelp : checkHelpersSelfContained lpOrig.program.functions = true)
    (hauxSrc : SameAuxWorld sPruned.world sOrig.world)
    (hNonProgSrc : ∀ m a, isProgQName m = false →
      (stripBogusProgDollar sPruned.world).prepare m a = (stripProgWorld sOrig.world).prepare m a)
    (spec0 : U32WorldSpec (unfusedWorld sOrig.world lpOrig.program.functions))
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hqnd : qnm.toList.head? ≠ some '$')
    (hsig : fnSigsOf lpOrig.program.functions qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) ptys args)
    (ev : EvalFn sPruned.world qnm args h r h') :
    TypedLoweredWorld P cert sched lpOrig (unfusedWorld sOrig.world lpOrig.program.functions) ∧
      EvalFn (unfusedWorld sOrig.world lpOrig.program.functions) qnm args h r h' ∧
      ValOk lpOrig.program.enums h' h'.length rty r := by
  have hnd := (checkInlineFuseSideCond_sound hchk).nodup
  have htierOrig : checkTypedTier sOrig lpOrig.tier = true := by
    unfold checkTypedWorld at hOrigChk
    simp only [Bool.and_eq_true] at hOrigChk
    have h1 := hOrigChk.1
    cases ht : lpOrig.tier with
    | none => rfl
    | byte256 => rw [ht] at h1; exact h1
    | u32 => rw [ht] at h1; exact h1
    | u64 => rw [ht] at h1; exact h1
  have lwOrig : TypedLoweredWorld P cert sched lpOrig
      (unfusedWorld sOrig.world lpOrig.program.functions) :=
    typedLoweredWorld_unfusedWorld fc hlow htierOrig hlibOrig hnd
  have evClean : EvalFn (stripBogusProgDollar sPruned.world) qnm args h r h' :=
    evalFn_to_stripBogusProgDollar hndCalls hng hmaps hqnd ev
  have hback := inlineFuse_backward_checked
    (wPruned := stripBogusProgDollar sPruned.world)
    (wOrig := unfusedWorld sOrig.world lpOrig.program.functions)
    hchk
    (((sameAuxWorld_stripBogusProgDollar sPruned.world).trans hauxSrc).trans
      (sameAuxWorld_unfusedWorld sOrig.world lpOrig.program.functions).symm)
    (stripBogusProgDollar_worldHasFns sPruned.world (worldHasFns_of_checkPrunedFunctions hPrunedChk))
    (onlyPruned_of_checkOnlyPruned hOnlyChk)
    (overlayWorld_hasFns (stripProgWorld sOrig.world) hnd)
    (overlayWorld_providesFns (stripProgWorld sOrig.world) hnd)
    (fun m a hm => (hNonProgSrc m a hm).trans
      (overlayWorld_prepare_nonProg (stripProgWorld sOrig.world) lpOrig.program.functions hm a).symm)
    (libSelfContained_unfusedWorld hlibOrig lpOrig.program.functions)
    (helpersSelfContained_unfusedWorld hlibOrig hnd hhelp)
    spec0 hsig hargs evClean
  exact ⟨lwOrig, hback.1, hback.2⟩

end DriverBridges

section BoundedInlineFuse

variable {F : Type} [Field F] [DecidableEq F]

theorem overlayPreserving_libSelfContainedN {base : World F} {orig fns : List Fn}
    (hLibN : LibSelfContainedN base) :
    LibSelfContainedN (overlayPreserving base orig fns) := by
  intro w1 w2 d nm args h h' r ha1 ha2 hn1 hn2 hnp ev
  exact hLibN w1 w2 d nm args h h' r
    (ha1.trans (sameAuxWorld_overlayPreserving base orig fns))
    (ha2.trans (sameAuxWorld_overlayPreserving base orig fns))
    (fun m a hm => (hn1 m a hm).trans (overlayPreserving_prepare_nonProg base orig fns hm a))
    (fun m a hm => (hn2 m a hm).trans (overlayPreserving_prepare_nonProg base orig fns hm a))
    hnp ev

theorem overlayPreserving_u32SpecBounded {base : World F} {orig fns : List Fn} {u32D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (spec : U32WorldSpecBounded base u32D)
    (hLibN : LibSelfContainedN base)
    (hHelpN : HelpersSelfContainedN base orig)
    (hFixed : ∀ f ∈ orig, IsFixedHelper f → f ∈ fns) :
    U32WorldSpecBounded (overlayPreserving base orig fns) u32D :=
  spec.transfer hLibN hHelpN
    (sameAuxWorld_overlayPreserving base orig fns)
    (fun _ a hm => overlayPreserving_prepare_nonProg base orig fns hm a)
    (fun f hf hfix a => overlayPreserving_prepare_orig base hnd (hFixed f hf hfix) hf a)

/-! ### Part 5B: `EvalExprN` Inversion, Local Agreement & Typed World Transfer -/

private theorem evalExprN_call3_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e1, e2, e3]) h r h') :
    ∃ d' v1 v2 v3 h1 h2 hm, d' < d ∧
      EvalExprN world d [] locals e1 h v1 h1 ∧
      EvalExprN world d [] locals e2 h1 v2 h2 ∧
      EvalExprN world d [] locals e3 h2 v3 hm ∧
      EvalFnN world d' name [v1, v2, v3] hm r h' := by
  obtain ⟨d', vs, hm, hd', hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with
  | cons ev1 htl1 =>
    cases htl1 with
    | cons ev2 htl2 =>
      cases htl2 with
      | cons ev3 htl3 =>
        cases htl3
        exact ⟨d', _, _, _, _, _, hm, hd', ev1, ev2, ev3, hcal⟩

private theorem evalExprN_array4_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e0 e1 e2 e3 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.array [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3,
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 h3 ∧
      EvalExprN world d types locals e3 h3 v3 h' ∧
      r = .tuple [v0, v1, v2, v3] := by
  cases ev with
  | array items =>
    cases items with | cons ev0 t1 =>
    cases t1 with | cons ev1 t2 =>
    cases t2 with | cons ev2 t3 =>
    cases t3 with | cons ev3 t4 =>
    cases t4
    exact ⟨_, _, _, _, _, _, _, ev0, ev1, ev2, ev3, rfl⟩

private theorem evalExprN_index_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {idx : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.index e idx) h r h') :
    ∃ v, EvalExprN world d types locals e h v h' ∧ projectValue v idx = .ok r := by
  cases ev with | index evE hp => exact ⟨_, evE, hp⟩

private theorem evalExprN_let_tuple2_wild_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.letValue (.tuple [.bind x, .wildcard]) e b) h r h') :
    ∃ vx vw hm,
      EvalExprN world d types locals e h (.tuple [vx, vw]) hm ∧
      EvalExprN world d types ((x, vx) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i val middle bs
    cases val with
    | tuple vs =>
      cases vs with
      | nil => simp [World.matchPattern, matchPatternWith] at hm
      | cons v0 rest =>
        cases rest with
        | nil => simp [World.matchPattern, matchPatternWith] at hm
        | cons v1 rest2 =>
          cases rest2 with
          | cons _ _ => simp [World.matchPattern, matchPatternWith] at hm
          | nil =>
            simp only [World.matchPattern] at hm
            rw [matchPatternWith] at hm
            simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
              ↓reduceIte, matchListWith_attach, matchListWith, bind, Except.bind, pure, Except.pure] at hm
            rw [matchPatternWith] at hm
            simp only [pure, Except.pure] at hm
            rw [matchPatternWith] at hm
            simp only [pure, Except.pure, List.cons_append, List.nil_append,
              Except.ok.injEq, Option.some.injEq] at hm
            subst hm
            exact ⟨v0, v1, middle, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith] at hm

omit [DecidableEq F] in
private theorem qualifyExprF_letValue' (p : Lower.Pat) (x b : Lower.Expr) :
    qualifyExprF F (.letValue p x b) =
      .letValue (qualifyPatF F p) (qualifyExprF F x) (qualifyExprF F b) := by
  simp [qualifyExprF, qualifyPatF, qualifyExpr, Aiur.Generic.Expr.map]

private theorem matchPattern_bind_ok' {world : World F} {h : Heap F} (nm : String) (v : SourceValue F) :
    world.matchPattern [] h (qualifyPatF F (.bind nm)) v = .ok (some [(nm, v)]) := by
  simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith]

private theorem evalExprN_let_bind_qual_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {nm : String} {v b : Lower.Expr}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (qualifyExprF F (.letValue (.bind nm) v b)) h r h') :
    ∃ val hm, EvalExprN world d [] locals (qualifyExprF F v) h val hm ∧
      EvalExprN world d [] ((nm, val) :: locals) (qualifyExprF F b) hm r h' := by
  rw [qualifyExprF_letValue'] at ev
  simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map] at ev
  exact evalExprN_let_bind_inv ev

mutual

private theorem evalExprN_localsAgree_clean {world : World F} {d : Nat} :
    ∀ {e : Lower.Expr} {loc1 loc2 : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      isCleanExpr e = true →
      (∀ x, hasFreeVar x e = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      EvalExprN world d [] loc1 (qualifyExprF F e) h r h' →
      EvalExprN world d [] loc2 (qualifyExprF F e) h r h'
  | .control .., _, _, _, _, _, hc, _, _ | .global .., _, _, _, _, _, hc, _, _ => by
    simp [isCleanExpr] at hc
  | .literal _, _, _, _, _, _, _, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
    exact .literal
  | .var nm, _, _, _, _, _, _, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    obtain ⟨hl, rfl⟩ := evalExprN_var_inv ev
    exact .var (by rw [← hag nm (by simp [hasFreeVar])]; exact hl)
  | .tuple xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items)
  | .array xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items)
  | .repeat x n, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExprN_localsAgree_clean hc hag item)
  | .index x i, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExprN_localsAgree_clean hc hag item) hp
  | .slice x s t, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExprN_localsAgree_clean hc hag item) hs
  | .builtin op xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items) ha
  | .update ps xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items ha => exact .update (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items) ha
  | .record hd xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items)
  | .member x f, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExprN_localsAgree_clean hc hag item) hp
  | .construct n ts c xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items)
  | .constructAs ps t c xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items)
  | .project x i, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (evalExprN_localsAgree_clean hc hag item) hp
  | .store x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExprN_localsAgree_clean hc hag item)
  | .load x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExprN_localsAgree_clean hc hag item) hl
  | .hint t x ch, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExprN_localsAgree_clean (e := x) hc hag item) ht
  | .neg x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (evalExprN_localsAgree_clean hc hag item) hop
  | .binary op l r, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      exact .binary
        (evalExprN_localsAgree_clean hc.1 (fun x hx => hag x (by simp [hasFreeVar, hx])) el)
        (evalExprN_localsAgree_clean hc.2 (fun x hx => hag x (by simp [hasFreeVar, hx])) er) hop
  | .call nm ts xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | call hlt items hcal =>
      exact .call hlt (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items) hcal
  | .letValue p v b, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    obtain ⟨⟨hp, hv⟩, hb⟩ := hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evV hm evB =>
      have hnames := matchPattern_names_of_simple hp hm
      refine .letValue
        (evalExprN_localsAgree_clean hv (fun x hx => hag x (by simp [hasFreeVar, hx])) evV) hm ?_
      apply evalExprN_localsAgree_clean hb _ evB
      intro x hx
      apply find?_append_agree
      intro hnotmem
      rw [hnames] at hnotmem
      exact hag x (by simp [hasFreeVar, hnotmem, hx])
  | .matchValue s arms, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      have hsel' := hsel
      rw [map_qualifyArmsF] at hsel'
      obtain ⟨p, b, hmem, rfl, hm⟩ := selectArm_map_inv hsel'
      have hpa := (isCleanArms_iff.mp hc.2) (p, b) hmem
      have hnames := matchPattern_names_of_simple hpa.1 hm
      refine .matchValue
        (evalExprN_localsAgree_clean hc.1 (fun x hx => hag x (by simp [hasFreeVar, hx])) evS) hsel ?_
      apply evalExprN_localsAgree_clean hpa.2 _ evB
      intro x hx
      apply find?_append_agree
      intro hnotmem
      rw [hnames] at hnotmem
      have hmemArm : hasFreeVarArms x arms = true := by
        clear evS hsel hsel' evB hm hnames hc hag
        induction arms with
        | nil => cases hmem
        | cons hd tl ih =>
          rcases List.mem_cons.mp hmem with rfl | htl
          · simp [hasFreeVarArms, hnotmem, hx]
          · simp [hasFreeVarArms, ih htl]
      exact hag x (by simp [hasFreeVar, hmemArm])
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hmem; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_localsAgree_clean {world : World F} {d : Nat} :
    ∀ {xs : List Lower.Expr} {loc1 loc2 : Environment F Nat} {h h' : Heap F}
      {ws : List (SourceValue F)},
      isCleanList xs = true →
      (∀ x, hasFreeVarList x xs = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      EvalArgsN world d [] loc1 (xs.map (qualifyExprF F)) h ws h' →
      EvalArgsN world d [] loc2 (xs.map (qualifyExprF F)) h ws h'
  | [], _, _, _, _, _, _, _, ev => by cases ev; exact .nil
  | a :: tl, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    cases ev with
    | cons hd rest =>
      exact .cons
        (evalExprN_localsAgree_clean hc.1 (fun x hx => hag x (by simp [hasFreeVarList, hx])) hd)
        (evalArgsN_localsAgree_clean hc.2 (fun x hx => hag x (by simp [hasFreeVarList, hx])) rest)
termination_by xs => sizeOf xs

end

omit [Field F] [DecidableEq F] in
private theorem mem_zip_of_getElem?' {α β : Type} {xs : List α} {ys : List β} {i : Nat}
    {a : α} {b : β} (hx : xs[i]? = some a) (hy : ys[i]? = some b) : (a, b) ∈ xs.zip ys := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons x tl ih =>
    cases ys with
    | nil => simp at hy
    | cons y tl' =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
        subst hx; subst hy
        exact List.mem_cons_self
      | succ j =>
        exact List.mem_cons_of_mem _ (ih hx hy)

omit [Field F] [DecidableEq F] in
private theorem find?_eq_of_nodup' {fns : List Fn} (hnd : (fns.map (·.name)).Nodup)
    {f : Fn} (hf : f ∈ fns) :
    fns.find? (fun g => qualified g.name == qualified f.name) = some f := by
  induction fns with
  | nil => cases hf
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | htl
    · simp
    · have hne : hd.name ≠ f.name := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨f, htl, rfl⟩)
      have hqne : qualified hd.name ≠ qualified f.name := fun h => hne (qualified_inj h)
      simp only [List.find?_cons, beq_false_of_ne hqne]
      exact ih hnd.2 htl

section TransferTypedN

set_option linter.unusedSectionVars false

private theorem transfer_matchPattern' {w1 w2 : World F} (haux : SameAuxWorld w1 w2)
    {h : Heap F} {p : Lower.Pat} {v : SourceValue F} {bs : Environment F Nat}
    (hm : w1.matchPattern [] h (qualifyPatF F p) v = .ok (some bs)) :
    w2.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) := by
  rw [← haux.matchPattern_eq]; exact hm

private theorem transfer_selectArm' {w1 w2 : World F} (haux : SameAuxWorld w1 w2)
    {h : Heap F} {v : SourceValue F} {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {res : Environment F Nat × Aiur.Generic.Expr F}
    (hsel : SourceSemantics.selectArm w1 [] h v arms = .ok (some res)) :
    SourceSemantics.selectArm w2 [] h v arms = .ok (some res) := by
  rw [← haux.selectArm_eq]; exact hsel

variable {w1 w2 : World F} {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {d D : Nat}
  (haux : SameAuxWorld w1 w2)
  (hcall : ∀ d' < d, ∀ qnm ptys rty args h r h',
    sigs qnm = some (ptys, rty) →
    List.Forall₂ (ValOk enums h h.length) ptys args →
    EvalFnN w1 d' qnm args h r h' →
    ∃ d2 < D, EvalFnN w2 d2 qnm args h r h' ∧ ValOk enums h' h'.length rty r)

include haux hcall in
mutual

private theorem evalExprN_transfer_typed_N :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {e : Lower.Expr} {t : Lower.Ty}
      {h h' : Heap F} {r : SourceValue F},
      HasTy sigs enums Γ e t →
      EnvOk enums h h.length Γ locals →
      EvalExprN w1 d [] locals (qualifyExprF F e) h r h' →
      EvalExprN w2 D [] locals (qualifyExprF F e) h r h' ∧ ValOk enums h' h'.length t r
  | _, _, _, _, _, _, _, .literal, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev
    exact ⟨.literal, by simp⟩
  | _, _, _, _, _, _, _, .var hl, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | var hfound =>
      obtain ⟨v, hv, hok⟩ := henv _ _ hl
      rw [hfound, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨_, rfl⟩ := hv
      exact ⟨.var hfound, hok⟩
  | _, _, _, _, _, _, _, .tuple items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | tuple xs =>
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed_N items henv xs
      refine ⟨.tuple xs2, ?_⟩
      unfold ValOk
      intro p hp
      obtain ⟨i, hi1, hpi⟩ := List.mem_iff_getElem.mp hp
      rw [List.getElem_zip] at hpi
      rw [← hpi]
      have hget := (List.forall₂_iff_get.mp hvals).2 i (by simp at hi1; omega) (by simp at hi1; omega)
      simpa [List.get_eq_getElem] using hget
  | _, _, _, _, _, _, _, .array (t := t) (n := n) hlen items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | array xs =>
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed_N items henv xs
      refine ⟨.array xs2, ValOk_array_of_elems ?_ ?_⟩
      · have := hvals.length_eq
        simp at this
        exact this.symm
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        have hlenEq := hvals.length_eq
        have hi' : i < (List.replicate n t).length := by omega
        have hget := (List.forall₂_iff_get.mp hvals).2 i hi' hi
        simpa [List.get_eq_getElem, List.getElem_replicate] using hget
  | _, _, _, _, _, _, _, .repeat hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | «repeat» item =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N hx henv item
      refine ⟨.repeat item2, ValOk_array_of_elems (List.length_replicate) ?_⟩
      intro x hxMem
      rw [List.eq_of_mem_replicate hxMem]
      exact hok
  | _, _, _, _, _, _, _, .index (i := idx) hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | index item hproj =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N hx henv item
      refine ⟨.index item2 hproj, ?_⟩
      rename_i val
      cases val with
      | tuple vs =>
        simp only [projectValue] at hproj
        cases hget : vs[idx]? with
        | none => rw [hget] at hproj; cases hproj
        | some res =>
          rw [hget] at hproj
          simp only [pure, Except.pure, Except.ok.injEq] at hproj
          subst hproj
          exact ValOk_array_elem hok _ (List.mem_of_getElem? hget)
      | field _ | ptr _ _ | construct _ _ _ => simp [projectValue] at hproj
  | _, _, _, _, _, _, _, .project (i := idx) hx hget, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | project item hproj =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N hx henv item
      refine ⟨.project item2 hproj, ?_⟩
      rename_i val
      cases val with
      | tuple vs =>
        simp only [projectValue] at hproj
        cases hgv : vs[idx]? with
        | none => rw [hgv] at hproj; cases hproj
        | some res =>
          rw [hgv] at hproj
          simp only [pure, Except.pure, Except.ok.injEq] at hproj
          subst hproj
          unfold ValOk at hok
          exact hok (_, _) (mem_zip_of_getElem?' hget hgv)
      | field _ | ptr _ _ | construct _ _ _ => simp [projectValue] at hproj
  | _, _, _, _, _, _, _, .slice (t := t) (m := m) hnot hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | slice item hsliced =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N hx henv item
      refine ⟨.slice item2 hsliced, ?_⟩
      rename_i val
      cases val with
      | tuple vs =>
        simp only [sliceValue, bind, Except.bind, pure, Except.pure] at hsliced
        split at hsliced
        · cases hsliced
        · simp only [Except.ok.injEq] at hsliced
          subst hsliced
          unfold ValOk
          have hne : (t == u8Ty && m == 4) = false := by
            simp [beq_false_of_ne hnot]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          intro x hxMem
          exact ValOk_array_elem hok x (List.mem_of_mem_drop (List.mem_of_mem_take hxMem))
      | field _ | ptr _ _ | construct _ _ _ => simp [sliceValue] at hsliced
  | _, _, _, _, _, _, _, .construct h1 h2 h3 h4 hctor items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | construct xs =>
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed_N items henv xs
      refine ⟨.construct xs2, ?_⟩
      unfold ValOk
      simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
        beq_false_of_ne h4, Bool.false_eq_true, ↓reduceIte]
      intro _
      rw [hctor]
      intro p hp
      obtain ⟨i, hi1, hpi⟩ := List.mem_iff_getElem.mp hp
      rw [List.getElem_zip] at hpi
      rw [← hpi]
      have hget := (List.forall₂_iff_get.mp hvals).2 i (by simp at hi1; omega) (by simp at hi1; omega)
      simpa [List.get_eq_getElem] using hget
  | _, _, _, _, _, _, r, .builtin (op := op) items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | builtin xs ha =>
      obtain ⟨xs2, _⟩ := evalArgsN_transfer_typed_N items henv xs
      refine ⟨.builtin xs2 ha, ?_⟩
      cases op <;> (unfold builtinResultTy ValOk; cases r <;> simp)
  | _, _, _, _, _, _, _, .store hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | store item =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N hx henv item
      refine ⟨.store item2, ?_⟩
      unfold ValOk
      refine ⟨by simp, _, by simp, hok.mono (Heap.Extends.snoc _ _) (Nat.le_refl _)⟩
  | _, _, _, _, _, _, _, .load hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | load item hload =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N hx henv item
      refine ⟨.load item2 hload, ?_⟩
      rename_i val
      cases val with
      | ptr pt addr =>
        unfold ValOk at hok
        obtain ⟨hlt, w, hget, hw⟩ := hok
        simp only [loadValue, hget, pure, Except.pure] at hload
        split at hload
        · cases hload
        · simp only [bind, Except.bind, Except.ok.injEq] at hload
          subst hload
          exact hw.mono (Heap.Extends.refl _) (Nat.le_of_lt hlt)
      | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hload
  | _, _, _, _, _, _, _, .hint hfo hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | hint item ht =>
      obtain ⟨item2, _⟩ := evalExprN_transfer_typed_N hx henv item
      exact ⟨.hint item2 (by rw [← haux.typed_eq]; exact ht), ValOk_of_isFieldOnlyTy _ hfo⟩
  | _, _, _, _, _, _, _, .neg hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | neg item hop =>
      obtain ⟨item2, _⟩ := evalExprN_transfer_typed_N hx henv item
      exact ⟨.neg item2 hop, by simp⟩
  | _, _, _, _, _, _, _, .binary hl hr, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      obtain ⟨el2, _⟩ := evalExprN_transfer_typed_N hl henv el
      have hext := el2.heap_extends
      obtain ⟨er2, _⟩ := evalExprN_transfer_typed_N hr (henv.mono hext hext.length_le) er
      exact ⟨.binary el2 er2 hop, by simp⟩
  | _, _, _, _, _, _, _, .call (nm := nm) hsig items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | call hlt xs cal =>
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed_N items henv xs
      have hinst : instanceName [] (qualifyName nm) (Option.map (List.map qualifyTy) (some [])) =
          qualifyName nm := by
        simp [instanceName, Instance.symbol]
      rw [hinst] at cal
      obtain ⟨d2, hlt2, cal2, hok⟩ := hcall _ hlt _ _ _ _ _ _ _ hsig hvals cal
      exact ⟨.call hlt2 xs2 (by rw [hinst]; exact cal2), hok⟩
  | _, _, _, _, _, _, _, .letValue hx hp hb, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evX hm evB =>
      obtain ⟨evX2, hokX⟩ := evalExprN_transfer_typed_N hx henv evX
      have hext := evX2.heap_extends
      have hm2 := transfer_matchPattern' haux hm
      have hbs := patHasTy_matchPattern hp hokX hm2
      have henvB := envOk_append hbs (henv.mono hext hext.length_le)
      obtain ⟨evB2, hokB⟩ := evalExprN_transfer_typed_N hb henvB evB
      exact ⟨.letValue evX2 hm2 evB2, hokB⟩
  | _, _, _, _, _, _, _, .matchValue hs harms, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      obtain ⟨evS2, hokS⟩ := evalExprN_transfer_typed_N hs henv evS
      have hext := evS2.heap_extends
      have hsel2 := transfer_selectArm' haux hsel
      have hsel2' := hsel2
      rw [map_qualifyArmsF] at hsel2'
      obtain ⟨p, b, hmem, rfl, hm⟩ := selectArm_map_inv hsel2'
      obtain ⟨Δ, hp, hb⟩ := harms.mem hmem
      have hbs := patHasTy_matchPattern hp hokS hm
      have henvB := envOk_append hbs (henv.mono hext hext.length_le)
      obtain ⟨evB2, hokB⟩ := evalExprN_transfer_typed_N hb henvB evB
      exact ⟨.matchValue evS2 hsel2 evB2, hokB⟩
termination_by _ _ e _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_transfer_typed_N :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {xs : List Lower.Expr} {ts : List Lower.Ty}
      {h h' : Heap F} {vs : List (SourceValue F)},
      HasTyList sigs enums Γ xs ts →
      EnvOk enums h h.length Γ locals →
      EvalArgsN w1 d [] locals (xs.map (qualifyExprF F)) h vs h' →
      EvalArgsN w2 D [] locals (xs.map (qualifyExprF F)) h vs h' ∧
        List.Forall₂ (ValOk enums h' h'.length) ts vs
  | _, _, _, _, _, _, _, .nil, _, ev => by
    cases ev; exact ⟨.nil, .nil⟩
  | _, _, _, _, _, _, _, .cons hd tl, henv, ev => by
    cases ev with
    | cons evH evT =>
      obtain ⟨evH2, hokH⟩ := evalExprN_transfer_typed_N hd henv evH
      have hext1 := evH2.heap_extends
      obtain ⟨evT2, hokT⟩ := evalArgsN_transfer_typed_N tl (henv.mono hext1 hext1.length_le) evT
      have hext2 := evT2.heap_extends
      exact ⟨.cons evH2 evT2, .cons (hokH.mono hext2 hext2.length_le) hokT⟩
termination_by _ _ xs _ _ _ _ _ _ _ => sizeOf xs

end

end TransferTypedN

section ExtraSigsBridge

variable {extra : ExtraSigs}

/-- **Depth-Bounded Typed Program-Body Transformation Lifting Lemma:**
if per-body simulation lifts `EvalExprN wOrig D` (for `floor ≤ D`) to `EvalExprN wOrig (D + step)`,
then world-level `EvalFnN wOpt d` lifts to `EvalFnN wOrig ((step + 1) * d + floor + step)`. -/
theorem world_transformBodies_typed_backward_N {wOpt wOrig : World F}
    {enums : List Aiur.Generic.EnumDecl} {fns fns' : List Fn} (floor step : Nat)
    (haux : SameAuxWorld wOpt wOrig)
    (hnd : (fns.map (·.name)).Nodup)
    (hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result)
      fns fns')
    (hOptHas : WorldHasFns wOpt fns')
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wOpt.prepare m a = wOrig.prepare m a)
    (hLibN : LibSelfContainedN wOrig)
    (spec : U32WorldSpec wOrig)
    (hWT' : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns')
    (hBodySim : ∀ f f', f ∈ fns → f' ∈ fns' →
      f'.name = f.name → f'.params = f.params → f'.result = f.result →
      ∀ D args h r h', floor ≤ D →
        List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
        EvalExprN wOrig D [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExprN wOrig (D + step) [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h')
    {d : Nat} {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (evN : EvalFnN wOpt d qnm args h r h') :
    EvalFnN wOrig ((step + 1) * d + floor + step) qnm args h r h' ∧
      ValOk enums h' h'.length rty r := by
  have hPair : ∀ f' ∈ fns', ∃ f ∈ fns, f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result := by
    clear hnd hOptHas hOrigProv hNonProg hLibN spec hWT' hBodySim hsig hargs evN
    induction hrel with
    | nil => intro _ h; cases h
    | cons h1 _ ih =>
      intro f' hf'
      rcases List.mem_cons.mp hf' with rfl | htl
      · exact ⟨_, List.mem_cons_self, h1.1, h1.2.1, h1.2.2⟩
      · obtain ⟨f, hf, hn, hp, hr⟩ := ih f' htl
        exact ⟨f, List.mem_cons_of_mem _ hf, hn, hp, hr⟩
  have hPairRev : ∀ f ∈ fns, ∃ f' ∈ fns', f'.name = f.name := by
    clear hPair hnd hOptHas hOrigProv hNonProg hLibN spec hWT' hBodySim hsig hargs evN
    induction hrel with
    | nil => intro _ h; cases h
    | cons h1 _ ih =>
      intro f hf
      rcases List.mem_cons.mp hf with rfl | htl
      · exact ⟨_, List.mem_cons_self, h1.1⟩
      · obtain ⟨f', hf', hn⟩ := ih f htl
        exact ⟨f', List.mem_cons_of_mem _ hf', hn⟩
  revert qnm ptys rty hsig args h h' r hargs evN
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro qnm ptys rty hsig args h h' r hargs evN
    let D := (step + 1) * d + floor
    have hcall : ∀ d' < d, ∀ qnm' ptys' rty' args' h1 r1 h2,
        fnSigsOfExt enums extra fns qnm' = some (ptys', rty') →
        List.Forall₂ (ValOk enums h1 h1.length) ptys' args' →
        EvalFnN wOpt d' qnm' args' h1 r1 h2 →
        ∃ d2 < D, EvalFnN wOrig d2 qnm' args' h1 r1 h2 ∧ ValOk enums h2 h2.length rty' r1 := by
      intro d' hlt qnm' ptys' rty' args' h1 r1 h2 hs' ha' e
      obtain ⟨ev2, hok2⟩ := ih d' hlt hs' ha' e
      have hmul : (step + 1) * (d' + 1) ≤ (step + 1) * d := Nat.mul_le_mul_left (step + 1) hlt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      exact ⟨(step + 1) * d' + floor + step, by dsimp [D]; omega, ev2, hok2⟩
    by_cases hex : ∃ f' ∈ fns', qualified f'.name = qnm
    · obtain ⟨f', hf', rfl⟩ := hex
      obtain ⟨f, hf, hnm, hpar, hres⟩ := hPair f' hf'
      have hfind : fns.find? (fun g => qualified g.name == qualified f'.name) = some f := by
        rw [hnm]; exact find?_eq_of_nodup' hnd hf
      unfold fnSigsOfExt at hsig
      rw [hfind] at hsig
      simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      cases evN with
      | intro prep body =>
        obtain ⟨rfl, hlen, rfl, rfl⟩ := hOptHas f' hf' args _ _ _ prep
        have henv : EnvOk enums h h.length f'.params ((f'.params.map Prod.fst).zip args) := by
          rw [hpar]; exact envOk_zip hargs
        have ⟨bodyOrig, hok⟩ := evalExprN_transfer_typed_N haux hcall (hWT' f' hf') henv body
        have bodyOrig' : EvalExprN wOrig D [] ((f.params.map Prod.fst).zip args)
            (qualifyExprF F f'.body) h r h' := by
          rw [← hpar]; exact bodyOrig
        have bodySim := hBodySim f f' hf hf' hnm hpar hres D args h r h' (by dsimp [D]; omega) hargs bodyOrig'
        have prepOrig : wOrig.prepare (qualified f'.name) args =
            .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body) := by
          rw [hnm]
          exact hOrigProv f hf args (by rw [← hpar]; exact hlen)
        exact ⟨.intro prepOrig bodySim, by rw [← hres]; exact hok⟩
      | returned prep body =>
        obtain ⟨rfl, _, rfl, rfl⟩ := hOptHas f' hf' args _ _ _ prep
        exact False.elim (no_evalExit_of_plain
          (by rw [isPlainExpr_qualifyExprF]; exact (hWT' f' hf').isPlain) body.toEvalExit)
    · have hnotFns : ∀ f ∈ fns, qualified f.name ≠ qnm := by
        intro f hf heq
        obtain ⟨f', hf', hnm⟩ := hPairRev f hf
        exact hex ⟨f', hf', by rw [hnm]; exact heq⟩
      have hfindNone : fns.find? (fun f => qualified f.name == qnm) = none := by
        rw [List.find?_eq_none]
        intro f hf
        simp [beq_false_of_ne (hnotFns f hf)]
      unfold fnSigsOfExt at hsig
      rw [hfindNone] at hsig
      have hnp := libFnSigExt_nonProg hsig
      have evOrig : EvalFnN wOrig d qnm args h r h' :=
        hLibN wOpt wOrig d qnm args h h' r haux (.refl wOrig) hNonProg (fun _ _ _ => rfl) hnp evN
      have hdLe : d ≤ (step + 1) * d + floor + step := by
        have h1 : d ≤ (step + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos step)
        omega
      exact ⟨evOrig.mono hdLe, libFnSigExt_valOk spec hsig hargs evOrig.toEvalFn⟩


end ExtraSigsBridge

end BoundedInlineFuse

end IxCC.AiurBackend.InlineFuseDriverBridge
