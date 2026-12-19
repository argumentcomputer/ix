import IxCCAiur.BigNatWholeProof
import IxCCAiur.BigNatBindingContracts
import IxCCAiur.BigNatAcceptedCall
import IxCCAiur.FirPassCompose
import IxCCAiur.StructuredEntryProof
import IxCCAiur.GlMulChainAdapter
import IxCCAiur.Compression.Refine.SysDes.GuardedGlMulChain

/-! # Bound-precompile and clock-bounded BigNat backward simulation (`BigNatBoundChain`)

Instantiates `BigNatWholeProof`'s depth-indexed backward simulation with:
- per-binding `BigBoundSoundRelative` hypotheses for external chip bindings (including
  `SelectedMulContract.checkGuardedMul` for guarded Goldilocks limb multiplication),
- `BigPtrEqClockBudgetRelative` (and zero-budget discharge when `activePtrEqWraps = []`),
- explicit Fir call-depth clock bounds discharging `FirPassCompose.FirChain`'s `k ≤ minFuel`
  fuel obligation without unbounded clock hypotheses,
- both scalar `.field 1` and boxed `Obj::N(1)` return decoders. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatBoundChain

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Fir (Program FunId Fun)
open Fir.Shape (ShapeCert ValsOk)
open Schedule (CircuitSchedule)
open Lower (natLimit objQName qualified funName)
open TypedLower (LoweredProgram)
open TypedGadgets (FieldCompatible64)
open TypedBackward (dummyEnc)
open Backward (EvalFnN)
open BigNatLower (BigNatPlan FastRepEnv BigRep)
open BigNatWholeProof
open BigNatChainBridge (BigBoundSoundRelative)

variable {F : Type} [Field F] [DecidableEq F]

/-- Evaluate a `BigBoundSoundRelative` contract on a depth-bounded call to `Prog::f<g>`. -/
theorem bigBoundSoundRelative_evalFnN {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    (hb : BigBoundSoundRelative P cert plan world g chip slope slack)
    {fd : Fun} (hfun : P.fun? g = some fd)
    {d' : Nat} {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs)
    (evN : EvalFnN world d' (qualified (funName g)) ws h r h') :
    ∃ k v, RelClockBound (some (slope, slack)) (d' + 1) k ∧
      Fir.run P k g vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r := by
  obtain ⟨_, hchip, hbody, hred⟩ := hb
  obtain ⟨v, hspec, hbtvr⟩ := hchip fd hfun d' vs ws h r h' hbtvrs hvsOk (hred d' ws h r h' evN)
  obtain ⟨k, hk, hrun⟩ := hbody d' vs v hspec
  exact ⟨k, v, hk, hrun, hbtvr⟩

/-- Monotonicity of `BigBoundSoundRelative` in `(slope, slack)`. -/
theorem bigBoundSoundRelative_mono {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {s₁ s₂ b₁ b₂ : Nat}
    (hs : s₁ ≤ s₂) (hb : b₁ ≤ b₂)
    (h : BigBoundSoundRelative P cert plan world g chip s₁ b₁) :
    BigBoundSoundRelative P cert plan world g chip s₂ b₂ := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := h
  refine ⟨firSpec, hchip, fun d' vs v hspec => ?_, hred⟩
  obtain ⟨k, hk, hrun⟩ := hbody d' vs v hspec
  have hmul : (s₁ + 1) * (d' + 1) ≤ (s₂ + 1) * (d' + 1) :=
    Nat.mul_le_mul_right (d' + 1) (Nat.add_le_add_right hs 1)
  exact ⟨k, by omega, hrun⟩

/-- Check that every unbound function in `lp.program.functions` matches `s`, together with the
required library tier tables. -/
def checkTypedWorldBound (s : Generic.Source F) (lp : LoweredProgram)
    (boundFids : List FunId) : Bool :=
  let tablesOk := match lp.tier with
    | .none => true
    | .byte256 => TypedWorld.checkU8ByteTable s
    | .u32 => World.checkTables s && TypedWorld.checkU32Functions s
    | .u64 => World.checkTables s && TypedWorld.checkU32Functions s && Gadgets.checkU64Functions s
  tablesOk &&
  lp.program.functions.all fun g =>
    boundFids.any (fun fid => g.name == funName fid || g.name == PtrEqReflect.slowFunName fid) ||
      World.checkFunction s g

/-- Construct `BigLoweredWorld ... boundFids` from `checkTypedWorldBound` and
`checkKernelPrimWorld`. Bound functions may be replaced by external chip wrappers without
failing the unbound body check. -/
theorem bigLoweredWorld_of_checkBound (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {boundFids : List FunId}
    (hlow : BigNatLower.lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan))
    (s : Generic.Source F)
    (hTyped : checkTypedWorldBound s lp boundFids = true)
    (hKp : plan.isEmpty = false → KernelPrimSpec.checkKernelPrimWorld s = true) :
    BigLoweredWorld P cert sched lp plan s.world boundFids := by
  unfold checkTypedWorldBound at hTyped
  simp only [Bool.and_eq_true] at hTyped
  obtain ⟨htables, hfuncs⟩ := hTyped
  have hall := List.all_eq_true.mp hfuncs
  refine ⟨⟨_, hlow⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    cases ht : lp.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htables
      exact TypedGadgets.byteCheckSpec_false_of_check htables
    | u32 =>
      rw [ht] at htables
      simp only [Bool.and_eq_true] at htables
      exact (TypedWorld.u32Contracts_of_check fc.toU32Compatible htables.1 htables.2).u8_from_fields
    | u64 =>
      rw [ht] at htables
      simp only [Bool.and_eq_true] at htables
      exact TypedGadgets.byteCheckSpec_true_of_u64LibraryWorld
        (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htables.1.1) htables.2)
  · intro hu64
    rw [hu64] at htables
    simp only [Bool.and_eq_true] at htables
    exact Gadgets.U64Contracts.ofLibraryWorld
      (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htables.1.1) htables.2)
      fc.toFieldCompatible
  · intro hu64
    rw [hu64] at htables
    simp only [Bool.and_eq_true] at htables
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible htables.1.1 htables.1.2
  · intro hne
    exact KernelPrimSpec.KernelPrimContracts.ofCheck fc.toFieldCompatible (hKp hne)
  · intro g hg hunb
    have hmem := hall g hg
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hmem
    rcases hmem with ⟨fid, hfid, hnm | hslow⟩ | hchk
    · exact False.elim ((hunb fid hfid).1 hnm)
    · exact False.elim ((hunb fid hfid).2 hslow)
    · obtain ⟨f, hfind, htp, hparams, hbody⟩ := World.checkFunction_sound hchk
      have hnoDollar : (qualified g.name).toList.head? ≠ some '$' := by
        simp [qualified, Lower.moduleName]
      have hwf := Gadgets.worldHasFn_of_findFunction? s hnoDollar hfind htp
      rwa [hparams, hbody] at hwf

omit [DecidableEq F] in
/-- When `activePtrEqWraps` is empty, `BigPtrEqClockBudgetOn` holds for any ambient heap and
any relative clock bound with zero constructor-depth cap needed. -/
theorem bigPtrEqClockBudgetOn_of_wraps_nil {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan}
    (oH : Option (Heap F)) (oB : Option (Nat × Nat))
    (hwraps : activePtrEqWraps P cert sched plan = []) :
    BigPtrEqClockBudgetOn P cert sched plan oH oB := by
  cases oB with
  | none => trivial
  | some ss =>
    intro w hw
    simp [hwraps] at hw

/-- Build `BigBoundHook` from per-binding `BigBoundSoundRelative` contracts. -/
theorem bigBoundHook_of_relative {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {bindings : List (FunId × String)} {bindSlope bindSlack slack : Nat}
    (hle : bindSlack ≤ slack)
    (hBound : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P cert plan world g chip bindSlope bindSlack) :
    BigBoundHook P cert plan world (bindings.map Prod.fst) (some (bindSlope, slack)) := by
  intro g hg gd hfunG _ d' vs' ws' h1 r1 h2 hbtvrs' hvsOk' evFn'
  obtain ⟨⟨g', chip⟩, hmem, hgf⟩ := List.mem_map.mp hg
  dsimp only at hgf
  subst hgf
  obtain ⟨k, v, hkRel, hrun, hbtvr⟩ :=
    bigBoundSoundRelative_evalFnN (hBound g' chip hmem) hfunG hbtvrs' hvsOk' evFn'
  exact ⟨k, v,
    RelClockBound.mono_params (Nat.le_refl bindSlope) hle hkRel,
    by rwa [IxCC.Fir.run_eq] at hrun, hbtvr⟩

/-- **Call-Depth-Relative Bound-Precompile BigNat Backward Simulation (Non-Empty Plan):**
Instantiates `BigNatWholeProof.bFunSoundN_of_bCodeSound` and `eval_tCodeBigE_sound_N` with
per-binding `BigBoundSoundRelative` contracts and `BigPtrEqClockBudgetRelative` over an ambient
heap `H`, producing a depth-bounded FIR evaluation `Fir.run P k f vs = .ok v`. -/
theorem typed_backward_sound_big_bound_nonempty_relative {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hne : plan.isEmpty = false)
    (hbc : bigCoreProgram P cert plan = true)
    {d bindSlope bindSlack ptrSlope ptrSlack valCap : Nat} {H : Heap F}
    (hbud : BigPtrEqClockBudgetRelative P cert sched plan ptrSlope ptrSlack)
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P cert).isPtrData dId = true →
      BTVR P cert plan (bigFast P cert) H (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (hBound : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P cert plan world g chip bindSlope bindSlack)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hBelow : Heap.Extends h' H)
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h') :
    ∃ k v,
      k ≤ (bindSlope + 1) * (d + 1) + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      Fir.run P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hne
  set slack : Nat := Nat.max bindSlack (ptrSlope * valCap + ptrSlack)
  have hbudOn : BigPtrEqClockBudgetOn P cert sched plan (some H) (some (bindSlope, slack)) :=
    bigPtrEqClockBudgetOn_of_relative hne hbud hcap (Nat.le_max_right _ _)
  have hHook := bigBoundHook_of_relative (Nat.le_max_left bindSlack (ptrSlope * valCap + ptrSlack)) hBound
  obtain ⟨k, v, hk, hcall, hbtvr⟩ :=
    bFunSoundN_of_bCodeSound fc lw ps hbc hbudOn hHook
      (fun d' _ => eval_tCodeBigE_sound_N fc lw ps hbc hbudOn hHook d')
      d (Nat.lt_succ_self d) f fd hfun hsz vs ws h r h' hbtvrs hvsOk evN hBelow
  exact ⟨k, v, hk, by rw [IxCC.Fir.run_eq]; exact hcall, hbtvr⟩

/-- Special case when `activePtrEqWraps P cert sched plan = []`: no ambient heap or
constructor-depth cap is required, and the clock bound is `(bindSlope + 1) * (d + 1) + bindSlack`. -/
theorem typed_backward_sound_big_bound_nonempty_noPtrEq {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hne : plan.isEmpty = false)
    (hbc : bigCoreProgram P cert plan = true)
    (hwraps : activePtrEqWraps P cert sched plan = [])
    {d bindSlope bindSlack : Nat}
    (hBound : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P cert plan world g chip bindSlope bindSlack)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h') :
    ∃ k v,
      k ≤ (bindSlope + 1) * (d + 1) + bindSlack ∧
      Fir.run P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hne
  have hbudOn := bigPtrEqClockBudgetOn_of_wraps_nil (F := F) (none : Option (Heap F))
    (some (bindSlope, bindSlack)) hwraps
  have hHook := bigBoundHook_of_relative (Nat.le_refl bindSlack) hBound
  obtain ⟨k, v, hk, hcall, hbtvr⟩ :=
    bFunSoundN_of_bCodeSound fc lw ps hbc hbudOn hHook
      (fun d' _ => eval_tCodeBigE_sound_N fc lw ps hbc hbudOn hHook d')
      d (Nat.lt_succ_self d) f fd hfun hsz vs ws h r h' hbtvrs hvsOk evN (HeapBelow.none h')
  exact ⟨k, v, hk, by rw [IxCC.Fir.run_eq]; exact hcall, hbtvr⟩

omit [DecidableEq F] in
/-- Decode a boxed `Obj::N(1)` return value under `BTVR` at `.base .obj`. -/
theorem btvr_obj_nat_eq_one {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F} (fc : FieldCompatible64 F) {v : Fir.Val}
    (hbtvr : BTVR P cert plan fast h (.base .obj) v (.construct objQName "N" [.field (1 : F)])) :
    v = .lit (.nat 1) := by
  have h1Lt : 1 < natLimit := by decide
  have h1Cast : (1 : F) = ((1 : Nat) : F) := by simp
  generalize hbr : (BigRep.base .obj) = br at hbtvr
  generalize hw : (Aiur.Value.construct objQName "N" [.field (1 : F)] : SourceValue F) = w at hbtvr
  cases hbtvr with
  | obj hbvr =>
    cases hbvr with
    | nat hsmall =>
      rename_i n
      injection hw with _ _ hargs
      injection hargs with hhead _
      injection hhead with hF
      have hn1 : n = 1 := fc.natCast_inj56 hsmall h1Lt (hF.symm.trans h1Cast)
      subst hn1
      rfl
    | erased =>
      injection hw with _ hctor _
      exact absurd hctor (by decide)
    | natBig =>
      injection hw with _ hctor _
      exact absurd hctor (by decide)
    | str =>
      injection hw with _ hctor _
      exact absurd hctor (by decide)
    | @ctor c idx _ _ _ _ _ _ _ =>
      injection hw with _ hctor _
      cases hck : c.key <;> rw [hck] at hctor <;>
        exact absurd (congrArg String.toList hctor) (by simp [Lower.ctorNameOf, String.toList_append])
  | _ => cases hbr

/-- Depth-bounded scalar-`1` return theorem with chip bindings and relative `ptrEq` budget. -/
theorem run_one_of_call_bound_relative {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hne : plan.isEmpty = false) (hbc : bigCoreProgram P cert plan = true)
    {d bindSlope bindSlack ptrSlope ptrSlack valCap : Nat} {H : Heap F}
    (hbud : BigPtrEqClockBudgetRelative P cert sched plan ptrSlope ptrSlack)
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P cert).isPtrData dId = true →
      BTVR P cert plan (bigFast P cert) H (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (hBound : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P cert plan world g chip bindSlope bindSlack)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    (retOk : (retBigRep cert plan (bigFast P cert) f).isFieldNat = true)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F}
    (hBelow : Heap.Extends h' H)
    (reps : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (valid : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h (.field 1) h') :
    ∃ k, k ≤ (bindSlope + 1) * (d + 1) + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      Fir.run P k f vs = .ok (.lit (.nat 1)) := by
  obtain ⟨k, v, hk, hrun, hval⟩ := typed_backward_sound_big_bound_nonempty_relative
    fc lw hne hbc hbud hcap hBound hfun hsz hBelow reps valid evN
  cases hret : retBigRep cert plan (bigFast P cert) f with
  | bigNat => simp [hret, BigRep.isFieldNat] at retOk
  | base r =>
    rw [hret] at hval retOk
    exact ⟨k, hk, btvr_fieldNat_eq_one fc retOk hval ▸ hrun⟩

/-- Composed `FirPassCompose.FirChain` + bound-precompile `BigNat` scalar-`1` theorem,
discharging `FuelErase`'s `k ≤ minFuel` hypothesis directly from the Aiur call depth `d`
and the relative clock parameters. -/
theorem run_one_of_call_bound_firChain_relative {P0 P1 P2 P3 P4 : Program}
    {fplan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hchain : FirPassCompose.FirChain P0 P1 P2 P3 P4 fplan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld (StructuredEntry.functionsOnly P4) cert sched lp plan world
      (bindings.map Prod.fst))
    (hne : plan.isEmpty = false)
    (hbc : bigCoreProgram (StructuredEntry.functionsOnly P4) cert plan = true)
    {d bindSlope bindSlack ptrSlope ptrSlack valCap : Nat} {H : Heap F}
    (hbud : BigPtrEqClockBudgetRelative (StructuredEntry.functionsOnly P4) cert sched plan
      ptrSlope ptrSlack)
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast (StructuredEntry.functionsOnly P4) cert).isPtrData dId = true →
      BTVR (StructuredEntry.functionsOnly P4) cert plan
        (bigFast (StructuredEntry.functionsOnly P4) cert) H (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (hBound : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative (StructuredEntry.functionsOnly P4) cert plan world g chip
        bindSlope bindSlack)
    (hfuel : (bindSlope + 1) * (d + 1) + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel)
    {f : FunId} {fd : Fun} (hexp : f ∈ P0.exports) (hretained : fplan.get? f = none)
    (hfun : (StructuredEntry.functionsOnly P4).fun? f = some fd)
    (hsz : f < (StructuredEntry.functionsOnly P4).size)
    (retOk : (retBigRep cert plan (bigFast (StructuredEntry.functionsOnly P4) cert) f).isFieldNat = true)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F}
    (hBelow : Heap.Extends h' H)
    (reps : BTVRs (StructuredEntry.functionsOnly P4) cert plan
      (bigFast (StructuredEntry.functionsOnly P4) cert) h
      (paramBigReps cert plan (bigFast (StructuredEntry.functionsOnly P4) cert) f fd) vs ws)
    (valid : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h (.field 1) h') :
    ∃ k, k ≤ minFuel ∧ Fir.run P0 k f vs = .ok (.lit (.nat 1)) := by
  obtain ⟨k, hk, hrun4⟩ := run_one_of_call_bound_relative fc lw hne hbc hbud hcap hBound
    hfun hsz retOk hBelow reps valid evN
  rw [StructuredEntry.functionsOnly, StructuredEntry.run_withExports] at hrun4
  have hle : k ≤ minFuel := Nat.le_trans hk hfuel
  exact ⟨k, hle, FirPassCompose.evalCall_firChain_lit hchain hle hretained hexp hrun4⟩

/-- Guarded Goldilocks limb-multiplication binding supplies `BigBoundSoundRelative` with
slope `0` and slack `0` whenever `SelectedMulContract.checkGuardedMul` succeeds. -/
theorem guardedGlMul_binding_sound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {g : FunId} {s : Source CompressionIntrinsicsProof.GLF}
    (r : GoldilocksLimbMul.RetainedMul P cert sched g) {fuel : Nat}
    (checked : SelectedMulContract.checkGuardedMul s r fuel = true) :
    BigBoundSoundRelative P cert r.plan s.world g (qualified (funName g)) 0 0 :=
  SelectedMulContract.guardedRelative r checked

end IxCC.AiurBackend.BigNatBoundChain
