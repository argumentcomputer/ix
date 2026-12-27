import IxCCAiur.BigNatForward.Sim
import IxCCAiur.TypedForward
import IxCCAiur.FirPassComposeDefs
import IxCCAiur.GroundComposeFront

/-! # End-to-End Square 1 → Square 4 Constructive Forward Simulation & Goldilocks `BigNat` Witness (`IxCCAiur.BigNatForward`)

Top-level composition module closing `S4-01`:

1. **End-to-End Square 1 → Square 2 → Square 3 → Square 4 Forward Simulation (`Section 1`)**:
   * `ix_to_aiur_forward_sq1_to_sq4` (and concrete `Ix.Kernel.VSet.{u}` specialization
     `ix_to_aiur_forward_sq1_to_sq4_VSet`): composes
     - Square 1 + Square 2: `GroundCompose.grounded_src_to_fir_forward_nat` (`Ix → IxCC.Src → IxCC.Fir`),
     - Square 3: `FirPassCompose.evalCall_firChain_fwd_lit` (certified 4-pass FIR chain `FirChainExact`),
     - Square 4: `BigNatForward.typed_entry_forward_sound_big` (`IxCC.Fir → Formal Aiur` via
       `BigNatLower.lowerProgramWithBigNat`, supporting arbitrary-precision `.bigNat` return values!).
   * `ix_to_aiur_forward_sq1_to_sq4_unbounded` (+ `_VSet`): unbounded-clock variant via
     `FirPassCompose.evalCall_firChain_fwd_unbounded` under trap-only fuel erasure (zero `hclock`!).
   * `ix_to_aiur_forward_sq1_to_sq4_limb` (+ `_VSet`): structured arbitrary-precision limb-entry
     variant via `BigNatForward.typed_entry_limb_forward_sound_big` (supporting arbitrary-precision
     `n ≥ 2^56` on **both** inputs and outputs, zero 56-bit trap!).
   * `ix_to_aiur_forward_sq1_to_sq4_typed` (+ `_VSet`): 56-bit `TypedForwardDom` /
     `TypedForward.typed_entry_forward_sound_of_dom` end-to-end Sq1→Sq4 composition.

2. **Concrete Closed Goldilocks Non-Vacuity Witness Beyond `2^56` (`Section 2`)**:
   * `bignat_forward_nonvacuous`: concretely constructs a closed Goldilocks (`Aiur.Library.U32.Goldilocks.F`)
     `BigNat` FIR program `f(x) = x + 1`, lowers it via `lowerProgramWithBigNatPlanLimbEntry`,
     discharges `BigNatForwardDom` and `BigNatForwardWorld` on a real `Generic.Source Goldilocks.F`,
     allocates `x = 2^64 + 7 ≥ 2^56` as a 2-limb heap list `[7, 1]`, and instantiates
     `typed_entry_limb_forward_sound_big` to obtain a constructive `EvalFnN`/`EvalFn` derivation
     returning `RepLimbs h' (2^64 + 8) w`!

3. **Axiom Hygiene Fences (`Section 3`)**:
   * `#guard_msgs in #print axioms` pinning every headline theorem strictly to
     `[propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatForward

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId Var Arg Rhs Code evalCall evalRhs)
open IxCC.Key (CtorKey)
open IxCC.Fir.Shape (ShapeCert ValsOk)
open IxCC.AiurBackend.Lower
  (natLimit moduleName qualified funName entryName entryParamName natDigits qualifyExprF)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Backward (EvalExprN EvalArgsN EvalFnN)
open IxCC.AiurBackend.TypedRep (u64Ty)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.Gadgets (isU64Val)
open IxCC.AiurBackend.TypedWorld (isU32Word)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldCompatible64_goldilocks isU32Val)
open IxCC.AiurBackend.TypedBackward (dummyEnc)
open IxCC.AiurBackend.InlineFuseDriverBridge (u32CoreTy)
open IxCC.AiurBackend.TypedForward
  (WorldProvidesFnWellFormed u64CoreTy HintTypesOk hintTypesOk_of_source ByteCheckFwd
   byteAt byteAt_lt u64WordOfNat isU64Val_u64WordOfNat U8U64FwdContracts
   TypedForwardWorld TypedForwardDom typed_entry_forward_sound_of_dom)
open IxCC.AiurBackend.KernelPrimSpec
  (limbListEnum limbsVal CanonLimbs LRep RepLimbs RepLimbsC
   lrep_mono repLimbsC_mono natToLimbs limbsVal_natToLimbs canonLimbs_natToLimbs)
open IxCC.AiurBackend.BigNatLower
  (limbsTy BigRep BigNatPlan lowerProgramWithBigNat lowerProgramWithBigNatPlanLimbEntry
   varBigRep retBigRep)
open IxCC.AiurBackend.BigNatWholeProof (bigFast BTVR)
open IxCC.AiurBackend.FirPassCompose
  (FirChainExact evalCall_firChain_fwd_lit evalCall_firChain_fwd_unbounded)
open IxCC.AiurBackend.GroundCompose
  (grounded_src_to_fir_forward_nat grounded_src_to_fir_forward_nat_VSet)

universe u w

/-! ## Section 1: End-to-End Square 1 → Square 4 Forward Simulation (`S4-01`) -/

section EndToEndForward

/-- Clock-bounded Sq1→Sq2→Sq3 helper: upgrades `grounded_src_to_fir_forward_nat` across a
certified 4-pass `FirChainExact` chain at clock `minFuel` via `Fir.evalCall_mono` and
`FirPassCompose.evalCall_firChain_fwd_lit`. -/
private theorem sq1_to_sq3_forward_nat (V : Type w) [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout) :
    P4.exports[0]? = some g ∧
      Fir.run P4 minFuel g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) := by
  obtain ⟨kFir, hrun0, _⟩ :=
    grounded_src_to_fir_forward_nat V hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
  have hcall0 : evalCall f.fir kFir g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) := by
    simpa [Fir.run_eq] using hrun0
  have hne : evalCall f.fir kFir g (ns.map fun m => .lit (.nat m)) ≠ .timeout := by
    rw [hcall0]; intro h; cases h
  have hmin : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) :=
    ((IxCC.Fir.evalCall_mono f.fir g (ns.map fun m => .lit (.nat m))).eq_of_ne_timeout
      hne hclock).symm.trans hcall0
  have hcall4 : evalCall P4 minFuel g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) :=
    evalCall_firChain_fwd_lit hc (Nat.le_refl minFuel) hplan (List.mem_of_getElem? hexp) hmin
  refine ⟨by rw [hc.exports_eq]; exact hexp, by simpa [Fir.run_eq] using hcall4⟩

/-- **End-to-End Square 1 → Square 4 Constructive Forward Simulation (`Ix → IxCC.Src → IxCC.Fir → Formal Aiur`)**:
composes:
1. **Square 1 + Square 2** (`GroundCompose.grounded_src_to_fir_forward_nat`): grounded kernel `DefEq`
   on `Nat` arguments implies `Fir.run f.fir kFir g (ns.map (.lit ∘ .nat)) = .ok (.lit (.nat n))`;
2. **Square 3** (`FirPassCompose.evalCall_firChain_fwd_lit`): exact forward simulation across the
   4-pass certified FIR optimization chain `FirChainExact`;
3. **Square 4** (`BigNatForward.typed_entry_forward_sound_big`): constructive `EvalFnN`/`EvalFn`
   forward simulation into `BigNatLower`-lowered Formal Aiur (supporting arbitrary-precision
   `n ≥ 2^56` outputs whenever `retBigRep P4 cert bigPlan g = .bigNat`!). -/
theorem ix_to_aiur_forward_sq1_to_sq4 (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P4 cert sched lp bigPlan enums world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lp, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit) :
    ∃ d w h',
      lp.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lp.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      EvalFnN world d (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      EvalFn world (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep P4 cert bigPlan g) (.lit (.nat n)) w := by
  obtain ⟨hexp4, hrun4⟩ :=
    sq1_to_sq3_forward_nat V hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde hc hplan hclock
  exact typed_entry_forward_sound_big fc fw dom hstd hne hexpOk hexp4 hns hrun4

/-- **Concrete `Ix.Kernel.VSet.{u}` specialization of `ix_to_aiur_forward_sq1_to_sq4`**
under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}` (eliminating the abstract `SetTheory V` parameter). -/
theorem ix_to_aiur_forward_sq1_to_sq4_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P4 cert sched lp bigPlan enums world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lp, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit) :
    ∃ d w h',
      lp.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lp.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      EvalFnN world d (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      EvalFn world (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep P4 cert bigPlan g) (.lit (.nat n)) w := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ix_to_aiur_forward_sq1_to_sq4 Ix.Kernel.VSet.{u} fc hf hexp hg hnat hroot hrec
    hlen hterm hi₁ hi₂ hde hc hplan hclock fw dom hstd hne hexpOk hns

/-- **Unbounded-Clock End-to-End Sq1 → Sq4 Forward Simulation** (zero `hclock` bound!):
under trap-only fuel erasure (`P1 = f.fir ∨ FuelErase.eraseProgramTrapOnly? f.fir fuelPlan minFuel = some P1`),
forward simulation composes at the arbitrary existential FIR clock `kFir` directly via
`FirPassCompose.evalCall_firChain_fwd_unbounded`. -/
theorem ix_to_aiur_forward_sq1_to_sq4_unbounded (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (htrap : P1 = f.fir ∨ FuelErase.eraseProgramTrapOnly? f.fir fuelPlan minFuel = some P1)
    (hplan : fuelPlan.get? g = none)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P4 cert sched lp bigPlan enums world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lp, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit) :
    ∃ d w h',
      lp.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lp.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      EvalFnN world d (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      EvalFn world (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep P4 cert bigPlan g) (.lit (.nat n)) w := by
  obtain ⟨kFir, hrun0, _⟩ :=
    grounded_src_to_fir_forward_nat V hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
  have hcall0 : evalCall f.fir kFir g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) := by
    simpa [Fir.run_eq] using hrun0
  obtain ⟨v', hv', hrel⟩ :=
    evalCall_firChain_fwd_unbounded hc htrap hplan (List.mem_of_getElem? hexp) hcall0
  rw [hrel.eq_of_lit_right] at hv'
  have hexp4 : P4.exports[0]? = some g := by rw [hc.exports_eq]; exact hexp
  have hrun4 : Fir.run P4 kFir g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) := by
    simpa [Fir.run_eq] using hv'
  exact typed_entry_forward_sound_big fc fw dom hstd hne hexpOk hexp4 hns hrun4

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `ix_to_aiur_forward_sq1_to_sq4_unbounded`. -/
theorem ix_to_aiur_forward_sq1_to_sq4_unbounded_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (htrap : P1 = f.fir ∨ FuelErase.eraseProgramTrapOnly? f.fir fuelPlan minFuel = some P1)
    (hplan : fuelPlan.get? g = none)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P4 cert sched lp bigPlan enums world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lp, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit) :
    ∃ d w h',
      lp.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lp.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      EvalFnN world d (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      EvalFn world (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep P4 cert bigPlan g) (.lit (.nat n)) w := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ix_to_aiur_forward_sq1_to_sq4_unbounded Ix.Kernel.VSet.{u} fc hf hexp hg hnat hroot hrec
    hlen hterm hi₁ hi₂ hde hc htrap hplan fw dom hstd hne hexpOk hns

/-- **Arbitrary-Precision Limb-Entry End-to-End Sq1 → Sq4 Forward Simulation**:
composes `grounded_src_to_fir_forward_nat` + `evalCall_firChain_fwd_lit` +
`typed_entry_limb_forward_sound_big` for structured `tEntryBigLimbE` entrypoints, supporting
arbitrary-precision `Nat` values (`≥ 2^56`) on **both** inputs and outputs with ZERO 56-bit trap. -/
theorem ix_to_aiur_forward_sq1_to_sq4_limb (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P4 cert sched lp bigPlan enums world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hlimb : lowerProgramWithBigNatPlanLimbEntry P4 cert bigPlan sched = .ok (lp, bigPlan))
    {fd : Fun} (hfun : P4.fun? g = some fd)
    {entryWs : List (SourceValue F)} {h : Heap F}
    (hargs : BigLimbEntryArgs h ((fd.params.map Prod.fst).map fun p => varBigRep P4 cert bigPlan g p) ns entryWs)
    (hvsOk : ValsOk cert dummyEnc (cert.fn g).params (ns.map fun m => .lit (.nat m)))
    (hFieldParamsOk : ∀ p ∈ fd.params.map Prod.fst,
      varBigRep P4 cert bigPlan g p ≠ .bigNat →
      varBigRep P4 cert bigPlan g p ≠ .base .w64 →
      varBigRep P4 cert bigPlan g p ≠ .base .w32 →
      (IxCC.Shape.Shape.natLt natLimit).le ((cert.fn g).var p) = true)
    (hnoBN : lpHasObjBN lp = false → BigNatWholeProof.noObjBNHeap h = true) :
    ∃ d w h', Heap.Extends h h' ∧
      lp.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lp.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      EvalFnN world d (qualified (entryName 0)) entryWs h w h' ∧
      EvalFn world (qualified (entryName 0)) entryWs h w h' ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep P4 cert bigPlan g) (.lit (.nat n)) w := by
  obtain ⟨hexp4, hrun4⟩ :=
    sq1_to_sq3_forward_nat V hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde hc hplan hclock
  exact typed_entry_limb_forward_sound_big fc fw dom hlimb hexp4 hfun hargs hvsOk
    hFieldParamsOk hnoBN hrun4

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `ix_to_aiur_forward_sq1_to_sq4_limb`. -/
theorem ix_to_aiur_forward_sq1_to_sq4_limb_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P4 cert sched lp bigPlan enums world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hlimb : lowerProgramWithBigNatPlanLimbEntry P4 cert bigPlan sched = .ok (lp, bigPlan))
    {fd : Fun} (hfun : P4.fun? g = some fd)
    {entryWs : List (SourceValue F)} {h : Heap F}
    (hargs : BigLimbEntryArgs h ((fd.params.map Prod.fst).map fun p => varBigRep P4 cert bigPlan g p) ns entryWs)
    (hvsOk : ValsOk cert dummyEnc (cert.fn g).params (ns.map fun m => .lit (.nat m)))
    (hFieldParamsOk : ∀ p ∈ fd.params.map Prod.fst,
      varBigRep P4 cert bigPlan g p ≠ .bigNat →
      varBigRep P4 cert bigPlan g p ≠ .base .w64 →
      varBigRep P4 cert bigPlan g p ≠ .base .w32 →
      (IxCC.Shape.Shape.natLt natLimit).le ((cert.fn g).var p) = true)
    (hnoBN : lpHasObjBN lp = false → BigNatWholeProof.noObjBNHeap h = true) :
    ∃ d w h', Heap.Extends h h' ∧
      lp.exportReps[0]? = some (retBigRep P4 cert bigPlan g).toBaseRep ∧
      lp.exportIsBigNat[0]? = some (retBigRep P4 cert bigPlan g == .bigNat) ∧
      EvalFnN world d (qualified (entryName 0)) entryWs h w h' ∧
      EvalFn world (qualified (entryName 0)) entryWs h w h' ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep P4 cert bigPlan g) (.lit (.nat n)) w := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ix_to_aiur_forward_sq1_to_sq4_limb Ix.Kernel.VSet.{u} fc hf hexp hg hnat hroot hrec
    hlen hterm hi₁ hi₂ hde hc hplan hclock fw dom hlimb hfun hargs hvsOk hFieldParamsOk hnoBN

/-- **56-Bit `TypedForward` End-to-End Sq1 → Sq4 Forward Simulation**:
composes `grounded_src_to_fir_forward_nat` + `evalCall_firChain_fwd_lit` +
`TypedForward.typed_entry_forward_sound_of_dom` for statically overflow-free `TypedLower` programs. -/
theorem ix_to_aiur_forward_sq1_to_sq4_typed (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P4 cert sched lp enums world)
    (hdom : TypedForwardDom P4 cert)
    (hns : ∀ m ∈ ns, m < natLimit) :
    ∃ d w h',
      lp.exportReps[0]? = some (TypedRep.repOf P4 cert (TypedRep.scanFeatures P4) (cert.fn g).ret) ∧
      EvalFnN world d (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      EvalFn world (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      TypedBackward.TVR P4 cert (TypedRep.scanFeatures P4) h'
        (TypedRep.repOf P4 cert (TypedRep.scanFeatures P4) (cert.fn g).ret) (.lit (.nat n)) w := by
  obtain ⟨hexp4, hrun4⟩ :=
    sq1_to_sq3_forward_nat V hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde hc hplan hclock
  exact typed_entry_forward_sound_of_dom fc fw hdom hexp4 hns hrun4

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `ix_to_aiur_forward_sq1_to_sq4_typed`. -/
theorem ix_to_aiur_forward_sq1_to_sq4_typed_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P4 cert sched lp enums world)
    (hdom : TypedForwardDom P4 cert)
    (hns : ∀ m ∈ ns, m < natLimit) :
    ∃ d w h',
      lp.exportReps[0]? = some (TypedRep.repOf P4 cert (TypedRep.scanFeatures P4) (cert.fn g).ret) ∧
      EvalFnN world d (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      EvalFn world (qualified (entryName 0)) (ns.map fun (m : Nat) => .field (m : F)) [] w h' ∧
      TypedBackward.TVR P4 cert (TypedRep.scanFeatures P4) h'
        (TypedRep.repOf P4 cert (TypedRep.scanFeatures P4) (cert.fn g).ret) (.lit (.nat n)) w := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ix_to_aiur_forward_sq1_to_sq4_typed Ix.Kernel.VSet.{u} fc hf hexp hg hnat hroot hrec
    hlen hterm hi₁ hi₂ hde hc hplan hclock fw hdom hns

end EndToEndForward

/-! ## Section 2: Concrete Closed Goldilocks Non-Vacuity Witness Beyond `2^56` (`bignat_forward_nonvacuous`) -/

section GoldilocksBigNatWitness

private abbrev GF := Aiur.Library.U32.Goldilocks.F

private def emptyWitnessTables : Aiur.Program GF :=
  { functions := [], enums := [], tables := [], maps := [] }

private theorem emptyWitnessTables_typecheck :
    Aiur.typecheck emptyWitnessTables = .ok () := by
  unfold Aiur.typecheck emptyWitnessTables
  simp [Aiur.checkDeclarations, Aiur.duplicateName, Aiur.findDuplicate, Aiur.checkTables,
    Except.mapError, forIn, bind, Except.bind, pure, Except.pure]

/-- Elaborate a lowered `Lower.Ty` to a closed `Generic.Ty` matching `bigTyToCore`. -/
private def bigTyToGeneric : Lower.Ty → Aiur.Generic.Ty
  | .field => .field
  | .tuple ts => .tuple (ts.map bigTyToGeneric)
  | .array t n => .array (bigTyToGeneric t) n
  | .ptr t => .ptr (bigTyToGeneric t)
  | .param nm => .param nm
  | .named nm args =>
    if nm == "UInt8::U8" && args.isEmpty then .field
    else if nm == "UInt32::U32" && args.isEmpty then .array .field 4
    else if nm == "UInt64::U64" && args.isEmpty then .array .field 8
    else if nm == "Lists::List" && args == [u64Ty] then .ptr (.named limbListEnum [])
    else .named (Lower.qualifyName nm) (args.map Lower.qualifyTy)

private abbrev limbsGenTy : Aiur.Generic.Ty := .ptr (.named limbListEnum [])
private abbrev u64GenTy : Aiur.Generic.Ty := .array .field 8
private abbrev u32GenTy : Aiur.Generic.Ty := .array .field 4

private def mkLimbsFnName : String := "KernelPrim::_mk_limbs"

private def mkLimbsBody : Aiur.Generic.Expr GF :=
  .matchValue (.hint .field (.literal 0) "more")
    [ (.literal (0 : GF), .store (.construct limbListEnum (some []) "Nil" [])),
      (.wildcard, .store (.construct limbListEnum (some []) "Cons"
        [.hint u64GenTy (.literal 0) "limb",
         .call mkLimbsFnName (some []) []])) ]

private def klimbsStepBody : Aiur.Generic.Expr GF :=
  .matchValue (.load (.var "p"))
    [ (.construct (.named limbListEnum []) "Nil" [],
       .tuple [.literal (0 : GF),
               .tuple (List.replicate 8 (.literal (0 : GF))),
               .var "p"]),
      (.construct (.named limbListEnum []) "Cons" [.bind "l", .bind "r"],
       .tuple [.literal (1 : GF), .var "l", .var "r"]) ]

private abbrev mkWitFn (name : String) (params : List (String × Aiur.Generic.Ty))
    (result : Aiur.Generic.Ty) (body : Aiur.Generic.Expr GF) : Aiur.Generic.Function GF :=
  { name, params, result, body, isInline := false }

private def hintFieldBody : Aiur.Generic.Expr GF := .hint .field (.literal 0) "f"
private def hintU64Body : Aiur.Generic.Expr GF := .hint u64GenTy (.literal 0) "u64"
private def hintU32Body : Aiur.Generic.Expr GF := .hint u32GenTy (.literal 0) "u32"
private def callMkLimbsBody : Aiur.Generic.Expr GF := .call mkLimbsFnName (some []) []

/-- Self-contained Goldilocks library functions implementing the full `UInt8`, `UInt32`, `UInt64`,
and `KernelPrim::klimbs_*` forward contract suite inside a real `Generic.Source Goldilocks.F`. -/
private def witnessLibFns : List (Aiur.Generic.Function GF) :=
  [ -- UInt8
    mkWitFn "UInt8::to_field" [("byte", .field)] .field (.var "byte"),
    mkWitFn "UInt8::from_fields" [("a", .field), ("b", .field)] (.tuple [.field, .field])
      (.tuple [.var "a", .var "b"]),
    mkWitFn "UInt8::raw_xor" [("a", .field), ("b", .field)] .field hintFieldBody,
    mkWitFn "UInt8::raw_and" [("a", .field), ("b", .field)] .field hintFieldBody,
    mkWitFn "UInt8::raw_or" [("a", .field), ("b", .field)] .field hintFieldBody,
    mkWitFn "UInt8::and" [("a", .field), ("b", .field)] .field hintFieldBody,
    mkWitFn "UInt8::or" [("a", .field), ("b", .field)] .field hintFieldBody,
    mkWitFn "UInt8::xor" [("a", .field), ("b", .field)] .field hintFieldBody,
    -- UInt32
    mkWitFn "UInt32::compact_field" [("value", .field)] .field (.var "value"),
    mkWitFn "UInt32::compact" [("word", u32GenTy)] .field hintFieldBody,
    mkWitFn "UInt32::from_fields" [("raw", u32GenTy)] u32GenTy (.var "raw"),
    -- UInt64
    mkWitFn "UInt64::from_fields" [("x", u64GenTy)] u64GenTy (.var "x"),
    mkWitFn "UInt64::to_field" [("x", u64GenTy)] .field hintFieldBody,
    mkWitFn "UInt64::from_field" [("value", .field)] u64GenTy hintU64Body,
    mkWitFn "UInt64::and" [("a", u64GenTy), ("b", u64GenTy)] u64GenTy hintU64Body,
    mkWitFn "UInt64::or" [("a", u64GenTy), ("b", u64GenTy)] u64GenTy hintU64Body,
    mkWitFn "UInt64::xor" [("a", u64GenTy), ("b", u64GenTy)] u64GenTy hintU64Body,
    -- KernelPrim heap limb allocator & core list primitives
    mkWitFn mkLimbsFnName [] limbsGenTy mkLimbsBody,
    mkWitFn "KernelPrim::klimbs_nil" [] limbsGenTy
      (.store (.construct limbListEnum (some []) "Nil" [])),
    mkWitFn "KernelPrim::klimbs_cons" [("hd", u64GenTy), ("tl", limbsGenTy)] limbsGenTy
      (.store (.construct limbListEnum (some []) "Cons" [.var "hd", .var "tl"])),
    mkWitFn "KernelPrim::klimbs_step" [("p", limbsGenTy)]
      (.tuple [.field, u64GenTy, limbsGenTy]) klimbsStepBody,
    mkWitFn "KernelPrim::klimbs_is_zero" [("p", limbsGenTy)] .field hintFieldBody,
    mkWitFn "KernelPrim::klimbs_normalize" [("p", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_succ" [("p", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_dec" [("p", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_of_field" [("x", .field)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_of_u64" [("w", u64GenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_of_u32" [("w", u32GenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_add" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_sub" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_mul" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_div_mod" [("a", limbsGenTy), ("b", limbsGenTy)]
      (.tuple [limbsGenTy, limbsGenTy]) (.tuple [callMkLimbsBody, callMkLimbsBody]),
    mkWitFn "KernelPrim::klimbs_div" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_mod" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_lt" [("a", limbsGenTy), ("b", limbsGenTy)] .field hintFieldBody,
    mkWitFn "KernelPrim::klimbs_le" [("a", limbsGenTy), ("b", limbsGenTy)] .field hintFieldBody,
    mkWitFn "KernelPrim::klimbs_beq" [("a", limbsGenTy), ("b", limbsGenTy)] .field hintFieldBody,
    mkWitFn "KernelPrim::klimbs_land" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_lor" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_xor" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_shl" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_shr" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_pow" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_gcd" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody,
    mkWitFn "KernelPrim::klimbs_to_field" [("p", limbsGenTy)] .field hintFieldBody,
    mkWitFn "KernelPrim::klimbs_to_u64" [("p", limbsGenTy)] u64GenTy hintU64Body,
    mkWitFn "KernelPrim::klimbs_to_u32" [("p", limbsGenTy)] u32GenTy hintU32Body,
    mkWitFn "KernelPrim::klimbs_low_u64" [("p", limbsGenTy)] u64GenTy hintU64Body,
    mkWitFn "KernelPrim::klimbs_low_u32" [("p", limbsGenTy)] u32GenTy hintU32Body,
    mkWitFn "KernelPrim::klimbs_low_u16" [("p", limbsGenTy)] .field hintFieldBody,
    mkWitFn "KernelPrim::klimbs_low_u8" [("p", limbsGenTy)] .field hintFieldBody ]

private def mkBigWitnessSource (prog : Aiur.Generic.Program Nat) : Generic.Source GF :=
  { program :=
      { functions := (prog.functions.map fun f =>
          { name := qualified f.name
            params := f.params.map fun (nm, ty) => (nm, bigTyToGeneric ty)
            result := bigTyToGeneric f.result
            body := qualifyExprF GF f.body
            isInline := f.isInline }) ++ witnessLibFns }
    tables := emptyWitnessTables
    tablesChecked := emptyWitnessTables_typecheck }

private def dummyBigLp : LoweredProgram :=
  { program := { functions := [] }, cert := {}, demand := {}, tier := .none, exportReps := [] }

/-- Concrete FIR function `f(x) = x + 1`. -/
def bigAddFun : Fun :=
  { key := default
    params := [(0, .obj)]
    body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1))
    vars := 2 }

/-- Concrete FIR program `f(x) = x + 1` (single exported function `0`). -/
def bigAddProg : Program :=
  { funs := Src.NatMap.leaf.insert 0 bigAddFun
    size := 1
    exports := [0]
    ctors := []
    known := {} }

/-- Concrete shape certificate for `bigAddProg`: `f : Nat → Nat`. -/
def bigAddCert : ShapeCert :=
  { funs := Src.NatMap.leaf.insert 0
      { params := [.nat]
        ret := .nat
        vars := (Src.NatMap.leaf.insert 0 .nat).insert 1 .nat
        joins := .leaf }
    datas := []
    enums := [] }

/-- Concrete `BigNatPlan` upgrading `bigAddProg`'s parameter, intermediate sum, and return
value to arbitrary-precision `BigRep.bigNat` (`Lists::List<UInt64::U64>`). -/
def bigAddPlan : BigNatPlan :=
  { bigVars := ({} : Std.HashSet (FunId × Var)).insert (0, 0) |>.insert (0, 1)
    bigRets := ({} : Std.HashSet FunId).insert 0
    bigDataFields := {} }

/-- Lowered `bigAddProg` produced by `lowerProgramWithBigNatPlanLimbEntry`. -/
def bigAddLp : LoweredProgram :=
  match lowerProgramWithBigNatPlanLimbEntry bigAddProg bigAddCert bigAddPlan {} with
  | .ok (lp, _) => lp
  | .error _ => dummyBigLp

/-- Concrete closed `Generic.Source Aiur.Library.U32.Goldilocks.F` for `bigAddProg`. -/
def bigAddSource : Generic.Source GF :=
  mkBigWitnessSource bigAddLp.program

private def bigAddFeat : TypedRep.Features :=
  { usesPrim := [.natAdd], usesAdd := true }

private theorem bigAdd_scanFeatures : TypedRep.scanFeatures bigAddProg = bigAddFeat := rfl

private theorem bigAdd_fast :
    BigNatLower.buildFastRepEnv bigAddProg bigAddCert bigAddFeat = { feat := bigAddFeat } := by
  simp [BigNatLower.buildFastRepEnv, bigAddProg, bigAddCert]

private theorem bigAddPlan_isBigVar_0 : bigAddPlan.isBigVar 0 0 = true := by
  simp [bigAddPlan, BigNatPlan.isBigVar]

private theorem bigAddPlan_isBigVar_1 : bigAddPlan.isBigVar 0 1 = true := by
  simp [bigAddPlan, BigNatPlan.isBigVar]

private theorem bigAddPlan_isBigRet_0 : bigAddPlan.isBigRet 0 = true := by
  simp [bigAddPlan, BigNatPlan.isBigRet]

private theorem bigAddPlan_isEmpty : bigAddPlan.isEmpty = false := by
  simp [bigAddPlan, BigNatPlan.isEmpty]

private theorem bigAdd_varBigRep_0 : varBigRep bigAddProg bigAddCert bigAddPlan 0 0 = .bigNat := by
  have hsh : (bigAddCert.fn 0).var 0 = .nat := rfl
  simp [varBigRep, hsh, BigNatLower.FastRepEnv.repOf, bigAddPlan_isBigVar_0]

private theorem bigAdd_retBigRep_0 : retBigRep bigAddProg bigAddCert bigAddPlan 0 = .bigNat := by
  have hsh : (bigAddCert.fn 0).ret = .nat := rfl
  simp [retBigRep, hsh, BigNatLower.FastRepEnv.repOf, bigAddPlan_isBigRet_0]

private theorem bigAdd_overflowFree_gen (pl0 : BigNatPlan)
    (h1 : pl0.isBigVar 0 1 = true) (hr : pl0.isBigRet 0 = true) :
    BigNatLower.overflowFree bigAddProg bigAddCert pl0 = true := by
  unfold BigNatLower.overflowFree; dsimp only; rw [bigAdd_scanFeatures, bigAdd_fast]
  set cx : BigNatLower.BigCx :=
    { base := { P := bigAddProg, cert := bigAddCert, feat := bigAddFeat, sched := {} }
      bigPlan := pl0, fast := { feat := bigAddFeat } }
  have hv1 : cx.varRep 0 1 = .bigNat := by
    have hsh : (bigAddCert.fn 0).var 1 = .nat := rfl
    simp [cx, BigNatLower.BigCx.varRep, TypedLower.TCx.funShapes, hsh, BigNatLower.FastRepEnv.repOf, h1]
  have hr0 : cx.retRep 0 = .bigNat := by
    have hsh : (bigAddCert.fn 0).ret = .nat := rfl
    simp [cx, BigNatLower.BigCx.retRep, TypedLower.TCx.funShapes, hsh, BigNatLower.FastRepEnv.repOf, hr]
  have hfl : bigAddProg.funList = [(0, bigAddFun)] := rfl
  rw [hfl]; simp only [List.all_cons, List.all_nil, Bool.and_true]
  conv => lhs; whnf
  rw [hv1, hr0]
  conv => lhs; whnf
  change (match cx.varRep 0 1, BigRep.bigNat with
    | .bigNat, .base (.nat _) => false
    | .base .w64, .base (.nat _) => false
    | _, _ => true) = true
  rw [hv1]

private theorem bigAdd_noNarrow_gen (pl0 : BigNatPlan)
    (h0 : pl0.isBigVar 0 0 = true) (h1 : pl0.isBigVar 0 1 = true) (hr : pl0.isBigRet 0 = true) :
    BigNatLower.noNarrowingCoerceBig bigAddProg bigAddCert pl0 = true := by
  unfold BigNatLower.noNarrowingCoerceBig; dsimp only; rw [bigAdd_scanFeatures, bigAdd_fast]
  set cx : BigNatLower.BigCx :=
    { base := { P := bigAddProg, cert := bigAddCert, feat := bigAddFeat, sched := {} }
      bigPlan := pl0, fast := { feat := bigAddFeat } }
  have hv0 : cx.varRep 0 0 = .bigNat := by
    have hsh : (bigAddCert.fn 0).var 0 = .nat := rfl
    simp [cx, BigNatLower.BigCx.varRep, TypedLower.TCx.funShapes, hsh, BigNatLower.FastRepEnv.repOf, h0]
  have hv1 : cx.varRep 0 1 = .bigNat := by
    have hsh : (bigAddCert.fn 0).var 1 = .nat := rfl
    simp [cx, BigNatLower.BigCx.varRep, TypedLower.TCx.funShapes, hsh, BigNatLower.FastRepEnv.repOf, h1]
  have hr0 : cx.retRep 0 = .bigNat := by
    have hsh : (bigAddCert.fn 0).ret = .nat := rfl
    simp [cx, BigNatLower.BigCx.retRep, TypedLower.TCx.funShapes, hsh, BigNatLower.FastRepEnv.repOf, hr]
  have hfl : bigAddProg.funList = [(0, bigAddFun)] := rfl
  rw [hfl]; simp only [List.all_cons, List.all_nil, Bool.and_true]
  conv => lhs; whnf
  rw [hv1, hr0]
  dsimp only
  conv => lhs; arg 3; whnf
  have h1s : BigNatLower.isSafeCoerceBig (cx.varRep 0 0) .bigNat = true := by rw [hv0]; rfl
  change Bool.rec false _ (Bool.rec false (BigNatLower.isSafeCoerceBig .bigNat .bigNat)
    (Bool.rec false true (BigNatLower.isSafeCoerceBig (cx.varRep 0 0) .bigNat))) = true
  rw [h1s]
  conv => lhs; whnf
  change BigNatLower.isSafeCoerceBig (cx.varRep 0 1) .bigNat = true
  rw [hv1]
  rfl

private def bigAddCx (pl0 : BigNatPlan) : BigNatLower.BigCx :=
  { base := { P := bigAddProg, cert := bigAddCert, feat := bigAddFeat, sched := {} }
    bigPlan := pl0, fast := { feat := bigAddFeat } }

private def bigAddSt0 : BigNatLower.BState :=
  { base := { nextLocal := 1, demand := { needU64Bitwise := true } }, needBigNat := true }

private def bigAddSt1 : BigNatLower.BState :=
  { base := { nextLocal := 2, demand := { needU64Bitwise := true } }, needBigNat := true }

private def bigAddF0Body : Lower.Expr :=
  Lower.letE (Lower.localName 1)
    (Lower.callE "KernelPrim::klimbs_succ" [Lower.vE (Lower.localName 0)])
    (Lower.vE (Lower.localName 1))

private def bigAddF0Raw : Lower.Fn :=
  { name := funName 0
    params := [(Lower.localName 0, limbsTy)]
    result := limbsTy
    body := bigAddF0Body
    isInline := false }

private def bigAddEf : Lower.Fn :=
  { name := entryName 0
    params := [(entryParamName 0, limbsTy)]
    result := limbsTy
    body := Lower.callE (funName 0) [Lower.vE (entryParamName 0)]
    isInline := false }

private theorem bigAddCx_varRep_0 (pl0 : BigNatPlan) (h0 : pl0.isBigVar 0 0 = true) :
    (bigAddCx pl0).varRep 0 0 = .bigNat := by
  have hsh : (bigAddCert.fn 0).var 0 = .nat := rfl
  simp [bigAddCx, BigNatLower.BigCx.varRep, TypedLower.TCx.funShapes, hsh,
    BigNatLower.FastRepEnv.repOf, h0]

private theorem bigAddCx_varRep_1 (pl0 : BigNatPlan) (h1 : pl0.isBigVar 0 1 = true) :
    (bigAddCx pl0).varRep 0 1 = .bigNat := by
  have hsh : (bigAddCert.fn 0).var 1 = .nat := rfl
  simp [bigAddCx, BigNatLower.BigCx.varRep, TypedLower.TCx.funShapes, hsh,
    BigNatLower.FastRepEnv.repOf, h1]

private theorem bigAddCx_retRep_0 (pl0 : BigNatPlan) (hr : pl0.isBigRet 0 = true) :
    (bigAddCx pl0).retRep 0 = .bigNat := by
  have hsh : (bigAddCert.fn 0).ret = .nat := rfl
  simp [bigAddCx, BigNatLower.BigCx.retRep, TypedLower.TCx.funShapes, hsh,
    BigNatLower.FastRepEnv.repOf, hr]

private theorem bigAdd_tCode_gen (pl0 : BigNatPlan) (h1 : pl0.isBigVar 0 1 = true) :
    BigNatLower.tCodeBigE (bigAddCx pl0) 0 .bigNat [(0, (Lower.localName 0, .bigNat))]
      [] [] [] [] bigAddFun.body bigAddSt0 = .ok (bigAddF0Body, bigAddSt1) := by
  have hv1 := bigAddCx_varRep_1 pl0 h1
  change BigNatLower.tCodeBigE (bigAddCx pl0) 0 .bigNat [(0, (Lower.localName 0, .bigNat))] [] [] [] []
    (.bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1))) bigAddSt0 = _
  rw [BigNatLower.tCodeBigE]
  dsimp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  rw [hv1]
  have hpl : BigNatLower.preloadBigProj? (bigAddCx pl0) [(0, (Lower.localName 0, .bigNat))] [] 1
      (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1)) = none := rfl
  rw [hpl]
  conv => lhs; whnf
  rfl

private theorem bigAdd_tFun_gen (pl0 : BigNatPlan)
    (h0 : pl0.isBigVar 0 0 = true) (h1 : pl0.isBigVar 0 1 = true) (hr : pl0.isBigRet 0 = true) :
    BigNatLower.tFunBigE (bigAddCx pl0) 0 bigAddFun none {} = .ok ([bigAddF0Raw], bigAddSt1) := by
  have hv0 := bigAddCx_varRep_0 pl0 h0
  have hr0 := bigAddCx_retRep_0 pl0 hr
  have hcode := bigAdd_tCode_gen pl0 h1
  rw [BigNatLower.tFunBigE]
  simp only [bigAddFun, List.map_cons, List.map_nil, hv0, hr0]
  have hstep :
      (do
        let body ← BigNatLower.tCodeBigE (bigAddCx pl0) 0 .bigNat [(0, (Lower.localName 0, .bigNat))]
          [] [] [] [] bigAddFun.body
        let liftedHere := (← get).base.lifted
        modify fun st => { st with base := { st.base with lifted := [] } }
        pure (({ name := funName 0
                 params := [(Lower.localName 0, limbsTy)]
                 result := limbsTy
                 body
                 isInline := false } : Lower.Fn) :: liftedHere) : BigNatLower.BLowerM _) bigAddSt0 =
      .ok ([bigAddF0Raw], bigAddSt1) := by
    dsimp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
      get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
    rw [hcode]
    rfl
  exact hstep

private theorem bigAdd_tEntry_gen (pl0 : BigNatPlan)
    (h0 : pl0.isBigVar 0 0 = true) (hr : pl0.isBigRet 0 = true) :
    BigNatLower.tEntryBigLimbE (bigAddCx pl0) 0 0 bigAddSt1 = .ok ((bigAddEf, .bigNat), bigAddSt1) := by
  have hv0 := bigAddCx_varRep_0 pl0 h0
  have hr0 := bigAddCx_retRep_0 pl0 hr
  rw [BigNatLower.tEntryBigLimbE]
  have hpf : (bigAddCx pl0).base.P.fun? 0 = some bigAddFun := rfl
  have hsz : (0 : Nat) < (bigAddCx pl0).base.P.size := Nat.zero_lt_one
  simp only [hpf, hsz, ↓reduceIte, bigAddFun, List.map_cons, List.map_nil,
    List.length_cons, List.length_nil, hv0, hr0]
  rfl

/-- Explicit lowered `LoweredProgram` value for `bigAddProg` under any plan marking vars 0, 1
and ret 0 as `.bigNat`. -/
private theorem bigAdd_lower_eval_gen (pl0 : BigNatPlan)
    (h0 : pl0.isBigVar 0 0 = true) (h1 : pl0.isBigVar 0 1 = true) (hr : pl0.isBigRet 0 = true) :
    ∃ (ef f0 : Lower.Fn),
      ef.name = entryName 0 ∧
      ef.params = [(entryParamName 0, limbsTy)] ∧
      f0.name = funName 0 ∧
      f0.params = [(Lower.localName 0, limbsTy)] ∧
      lowerProgramWithBigNatPlanLimbEntry bigAddProg bigAddCert pl0 {} =
        .ok ({ program := { functions := [ef, f0], enums := [] }
               tier := .u64
               exportReps := [.nat natLimit]
               demand := { needU64Bitwise := true }
               cert := bigAddCert
               exportIsBigNat := [true] }, pl0) := by
  have hr0 := bigAddCx_retRep_0 pl0 hr
  have htf := bigAdd_tFun_gen pl0 h0 h1 hr
  have hent := bigAdd_tEntry_gen pl0 h0 hr
  refine ⟨bigAddEf, Peephole.rewriteFn bigAddF0Raw, rfl, rfl, rfl, rfl, ?_⟩
  unfold lowerProgramWithBigNatPlanLimbEntry
  have ha1 : Lower.allDistinct (bigAddProg.ctors.map (·.key)) = true := rfl
  have ha2 : Lower.allDistinct (Lower.objCtorNames bigAddProg) = true := rfl
  have hfl : bigAddProg.funList = [(0, bigAddFun)] := rfl
  have hpe : PtrEqReflect.discoverPtrEqCands bigAddProg bigAddCert = [] := rfl
  have hdatas : bigAddCert.datas.zipIdx = [] := rfl
  have hexps : (List.range bigAddProg.exports.length).zip bigAddProg.exports = [(0, 0)] := rfl
  dsimp only
  rw [ha1, ha2, bigAdd_scanFeatures, bigAdd_fast]
  dsimp only
  simp only [↓reduceIte, hpe, hfl, hdatas, hexps, forIn, List.forIn'_nil,
    PtrEqReflect.buildPtrEqWraps, List.filterMap_nil, List.find?_nil,
    List.mapM, List.mapM.loop, List.reverse_cons, List.reverse_nil, List.nil_append,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, StateT.run]
  dsimp only [bigAddCx] at htf hent hr0
  rw [htf]
  dsimp only
  rw [hent]
  have hed : TypedLower.enumDecls (bigAddCx pl0).base = [] := rfl
  have hbd : BigNatLower.bigDataDecls (bigAddCx pl0) = [] := rfl
  have hbc : BigNatLower.bigDemandedDataCoerceFns (bigAddCx pl0) true bigAddSt1.base.demand = [] := rfl
  dsimp only [bigAddCx] at hed hbd hbc
  have hexp1 : List.map (fun f =>
      BigNatLower.BigCx.retRep
        { base := { P := bigAddProg, cert := bigAddCert, feat := bigAddFeat, sched := {} }
          bigPlan := pl0, fast := { feat := bigAddFeat } } f == .bigNat) bigAddProg.exports = [true] := by
    rw [show bigAddProg.exports = [0] from rfl]
    simp only [List.map_cons, List.map_nil, hr0, beq_self_eq_true]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons, List.map_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hexp1, BigNatLower.BigRep.toBaseRep]
  dsimp only [bigAddSt1] at hbc ⊢
  simp only [Bool.or_false, Bool.false_and, Bool.true_or, Bool.false_eq_true,
    ↓reduceIte, List.append_nil, hed, hbd, hbc]
  rfl

private theorem bigAdd_lowered :
    lowerProgramWithBigNatPlanLimbEntry bigAddProg bigAddCert bigAddPlan {} =
      .ok (bigAddLp, bigAddPlan) := by
  obtain ⟨ef, f0, _, _, _, _, heq⟩ :=
    bigAdd_lower_eval_gen bigAddPlan bigAddPlan_isBigVar_0 bigAddPlan_isBigVar_1 bigAddPlan_isBigRet_0
  unfold bigAddLp
  rw [heq]

private theorem bigAdd_lp_fields :
    ∃ (ef f0 : Lower.Fn),
      ef.name = entryName 0 ∧
      ef.params = [(entryParamName 0, limbsTy)] ∧
      f0.name = funName 0 ∧
      f0.params = [(Lower.localName 0, limbsTy)] ∧
      bigAddLp = { program := { functions := [ef, f0], enums := [] }
                   tier := .u64
                   exportReps := [.nat natLimit]
                   demand := { needU64Bitwise := true }
                   cert := bigAddCert
                   exportIsBigNat := [true] } := by
  obtain ⟨ef, f0, h1, h2, h3, h4, heq⟩ :=
    bigAdd_lower_eval_gen bigAddPlan bigAddPlan_isBigVar_0 bigAddPlan_isBigVar_1 bigAddPlan_isBigRet_0
  refine ⟨ef, f0, h1, h2, h3, h4, ?_⟩
  unfold bigAddLp; rw [heq]

private theorem bigAdd_dom : BigNatForwardDom bigAddProg bigAddCert bigAddPlan := by
  refine bigNatForwardDom_of_safe ?_ ?_ (by decide) (by decide) (by decide) (Or.inr (by decide))
  · unfold BigNatWholeProof.bigCoreProgram; dsimp only
    rw [bigAddPlan_isEmpty, bigAdd_scanFeatures, bigAdd_fast]; decide
  · unfold BigNatLower.forwardLowerable
    have h1 : TypedLower.typedNoArrPrims bigAddProg = true := by decide
    have h2 : TypedLower.typedInhabitedDataOk bigAddProg bigAddCert = true := by decide
    have h3 := bigAdd_overflowFree_gen bigAddPlan bigAddPlan_isBigVar_1 bigAddPlan_isBigRet_0
    have h4 := bigAdd_noNarrow_gen bigAddPlan bigAddPlan_isBigVar_0 bigAddPlan_isBigVar_1 bigAddPlan_isBigRet_0
    simp [h1, h2, h3, h4]

private theorem bigAdd_findLib (fDecl : Aiur.Generic.Function GF) (hlib : witnessLibFns.find? (·.name == fDecl.name) = some fDecl)
    (hnotProg : (fDecl.name.toList.take 6) ≠ "Prog::".toList) :
    bigAddSource.program.findFunction? fDecl.name = some fDecl := by
  have hnone : ((bigAddLp.program.functions.map fun f =>
      ({ name := qualified f.name
         params := f.params.map fun (nm, ty) => (nm, bigTyToGeneric ty)
         result := bigTyToGeneric f.result
         body := qualifyExprF GF f.body
         isInline := f.isInline } : Aiur.Generic.Function GF)).find? (·.name == fDecl.name)) = none := by
    rw [List.find?_eq_none]
    intro g hg
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg
    simp only [beq_iff_eq]
    intro hEq
    apply hnotProg
    have htake := congrArg (fun s => s.toList.take 6) hEq.symm
    simpa [qualified, moduleName, String.toList_append] using htake
  unfold Aiur.Generic.Program.findFunction? bigAddSource mkBigWitnessSource
  dsimp only
  rw [List.find?_append, hnone, Option.none_or]
  exact hlib

private theorem bigAdd_prepareLib {fDecl : Aiur.Generic.Function GF}
    (hlib : witnessLibFns.find? (·.name == fDecl.name) = some fDecl)
    (hnotProg : (fDecl.name.toList.take 6) ≠ "Prog::".toList)
    (hnoDollar : fDecl.name.toList.head? ≠ some '$')
    (hnoTp : fDecl.typeParams = [])
    {args : List (SourceValue GF)}
    (htys : args.map Value.type = fDecl.params.map fun (_, t) => t.toCore)
    (hwf : (args.map (Generic.wellFormed bigAddSource.program.enum?)).all id = true) :
    bigAddSource.world.prepare fDecl.name args =
      .ok ([], (fDecl.params.map Prod.fst).zip args, fDecl.body) := by
  have hof : (Instance.ofSymbol fDecl.name).toOption = some ⟨fDecl.name, []⟩ := by
    unfold Instance.ofSymbol
    cases hl : fDecl.name.toList with
    | nil => rfl
    | cons c rest =>
      have hne : c ≠ '$' := by
        intro hc; apply hnoDollar; simp [hl, hc]
      simp [hne, Except.toOption]
  have hfind := bigAdd_findLib fDecl hlib hnotProg
  have hsf : bigAddSource.program.sourceFunction? fDecl.name =
      some { types := [], params := fDecl.params.map fun (n, t) => (n, t.toCore), body := fDecl.body } := by
    unfold Aiur.Generic.Program.sourceFunction?
    simp only [bind, Option.bind, pure]
    rw [hof]; dsimp only
    rw [hfind]; dsimp only
    rw [hnoTp]
    simp [Aiur.Generic.arguments, Except.toOption, Aiur.Generic.Ty.subst_nil]
  simp only [Generic.Source.world, Generic.sourceWorld, hsf, Generic.SourceFunction.prepare,
    List.map_map, Function.comp_def, htys.symm, hwf, and_self, ↓reduceIte]

private def u64Const (n : Nat) : Constant GF :=
  .tuple [.field (byteAt n 0 : GF), .field (byteAt n 1 : GF),
          .field (byteAt n 2 : GF), .field (byteAt n 3 : GF),
          .field (byteAt n 4 : GF), .field (byteAt n 5 : GF),
          .field (byteAt n 6 : GF), .field (byteAt n 7 : GF)]

private def u32Const (n : Nat) : Constant GF :=
  .tuple [.field (byteAt n 0 : GF), .field (byteAt n 1 : GF),
          .field (byteAt n 2 : GF), .field (byteAt n 3 : GF)]

private theorem isU32Word_u32Const {n : Nat} (hn : n < U32.base) :
    isU32Word n (u32Const n).toValue := by
  refine ⟨byteAt n 0, byteAt n 1, byteAt n 2, byteAt n 3,
    byteAt_lt n 0, byteAt_lt n 1, byteAt_lt n 2, byteAt_lt n 3, ?_,
    by simp [u32Const, Constant.toValue, Value.mapAddress]⟩
  simp only [U32.pack, byteAt, U32.base] at hn ⊢
  omega

private theorem u64Const_toValue (n : Nat) : (u64Const n).toValue = u64WordOfNat GF n := by
  simp [u64Const, u64WordOfNat, Constant.toValue, Value.mapAddress]

private theorem repU64_u64Const (h : Heap GF) (l : UInt64) :
    RepU64 h l (u64Const l.toNat).toValue := by
  simp [RepU64, u64Const, Constant.toValue, Value.mapAddress, List.range, List.range.loop, byteAt]

private theorem bigAdd_typed_field (x : GF) :
    bigAddSource.world.typed ((Aiur.Generic.Ty.field).subst []).toCore (.field x) = true := by
  simp [Generic.Source.world, Generic.sourceWorld, Generic.hasType, Generic.wellFormed,
    Aiur.Generic.Ty.toCore, Value.type]

private theorem bigAdd_typed_u64 (n : Nat) :
    bigAddSource.world.typed (u64GenTy.subst []).toCore (u64Const n) = true :=
  (hintTypesOk_of_source bigAddSource).typed_arr8 _ _ _ _ _ _ _ _

private theorem bigAdd_typed_u32 (n : Nat) :
    bigAddSource.world.typed (u32GenTy.subst []).toCore (u32Const n) = true :=
  (hintTypesOk_of_source bigAddSource).typed_arr4 _ _ _ _

private theorem bigAdd_eval_mkLimbs_list :
    ∀ (ls : List UInt64) (h : Heap GF),
      ∃ d p h', Heap.Extends h h' ∧
        EvalFnN bigAddSource.world d mkLimbsFnName [] h p h' ∧ LRep h' ls p
  | [], h => by
    have hprep : bigAddSource.world.prepare mkLimbsFnName [] = .ok ([], [], mkLimbsBody) :=
      bigAdd_prepareLib (fDecl := mkWitFn mkLimbsFnName [] limbsGenTy mkLimbsBody)
        rfl (by decide) (by decide) rfl rfl rfl
    have hsel : SourceSemantics.selectArm bigAddSource.world [] h (Constant.toValue (.field (0 : GF)))
        [(.literal (0 : GF), .store (.construct limbListEnum (some []) "Nil" [])),
         (.wildcard, .store (.construct limbListEnum (some []) "Cons"
           [.hint u64GenTy (.literal 0) "limb", .call mkLimbsFnName (some []) []]))] =
        .ok (some ([], .store (.construct limbListEnum (some []) "Nil" []))) := by
      simp [Constant.toValue, Value.mapAddress, SourceSemantics.selectArm, World.matchPattern,
        SourceSemantics.matchPatternWith, Aiur.Pattern.bindings]
    have hinst : instanceName [] limbListEnum (some []) = limbListEnum := rfl
    have evBody : EvalExprN bigAddSource.world 0 [] [] mkLimbsBody h
        (.ptr (.enum limbListEnum) h.length) (h ++ [.construct limbListEnum "Nil" []]) := by
      refine .matchValue (.hint (witness := .field (0 : GF)) .literal (bigAdd_typed_field 0)) hsel ?_
      have ev0 := EvalExprN.store (d := 0) (types := []) (locals := [])
        (EvalExprN.construct (world := bigAddSource.world) (d := 0) (types := []) (locals := [])
          (name := limbListEnum) (typeArgs := some []) (ctor := "Nil") (before := h) .nil)
      simpa only [hinst, Value.type, List.nil_append] using ev0
    refine ⟨0, .ptr (.enum limbListEnum) h.length, h ++ [.construct limbListEnum "Nil" []],
      ⟨[.construct limbListEnum "Nil" []], rfl⟩, .intro hprep evBody, .nil ?_⟩
    simp
  | l :: rest, h => by
    have hprep : bigAddSource.world.prepare mkLimbsFnName [] = .ok ([], [], mkLimbsBody) :=
      bigAdd_prepareLib (fDecl := mkWitFn mkLimbsFnName [] limbsGenTy mkLimbsBody)
        rfl (by decide) (by decide) rfl rfl rfl
    obtain ⟨d1, pRest, h1, ext1, evRest, hrepRest⟩ := bigAdd_eval_mkLimbs_list rest h
    have hsel : SourceSemantics.selectArm bigAddSource.world [] h (Constant.toValue (.field (1 : GF)))
        [(.literal (0 : GF), .store (.construct limbListEnum (some []) "Nil" [])),
         (.wildcard, .store (.construct limbListEnum (some []) "Cons"
           [.hint u64GenTy (.literal 0) "limb", .call mkLimbsFnName (some []) []]))] =
        .ok (some ([], .store (.construct limbListEnum (some []) "Cons"
          [.hint u64GenTy (.literal 0) "limb", .call mkLimbsFnName (some []) []]))) := by
      simp [Constant.toValue, Value.mapAddress, SourceSemantics.selectArm, World.matchPattern,
        SourceSemantics.matchPatternWith, Aiur.Pattern.bindings]
    have hinst : instanceName [] limbListEnum (some []) = limbListEnum := rfl
    have hinstMk : instanceName [] mkLimbsFnName (some []) = mkLimbsFnName := rfl
    have evHead : EvalExprN bigAddSource.world (d1 + 1) [] [] (.hint u64GenTy (.literal 0) "limb")
        h (u64Const l.toNat).toValue h :=
      .hint .literal (bigAdd_typed_u64 l.toNat)
    have evTail : EvalExprN bigAddSource.world (d1 + 1) [] [] (.call mkLimbsFnName (some []) [])
        h pRest h1 :=
      .call (Nat.lt_succ_self d1) .nil (by simpa [hinstMk] using evRest)
    have evCons : EvalExprN bigAddSource.world (d1 + 1) [] []
        (.store (.construct limbListEnum (some []) "Cons"
          [.hint u64GenTy (.literal 0) "limb", .call mkLimbsFnName (some []) []]))
        h (.ptr (.enum limbListEnum) h1.length)
        (h1 ++ [.construct limbListEnum "Cons" [(u64Const l.toNat).toValue, pRest]]) := by
      have ev0 := EvalExprN.store (EvalExprN.construct (name := limbListEnum) (typeArgs := some [])
        (ctor := "Cons") (.cons evHead (.cons evTail .nil)))
      simpa only [hinst, Value.type] using ev0
    have evBody : EvalExprN bigAddSource.world (d1 + 1) [] [] mkLimbsBody
        h (.ptr (.enum limbListEnum) h1.length)
        (h1 ++ [.construct limbListEnum "Cons" [(u64Const l.toNat).toValue, pRest]]) :=
      .matchValue (.hint (witness := .field (1 : GF)) .literal (bigAdd_typed_field 1)) hsel evCons
    have ext2 : Heap.Extends h1
        (h1 ++ [.construct limbListEnum "Cons" [(u64Const l.toNat).toValue, pRest]]) :=
      ⟨[_], rfl⟩
    refine ⟨d1 + 1, .ptr (.enum limbListEnum) h1.length,
      h1 ++ [.construct limbListEnum "Cons" [(u64Const l.toNat).toValue, pRest]],
      ext1.trans ext2, .intro hprep evBody,
      .cons (by simp) (repU64_u64Const _ l) (lrep_mono ext2 hrepRest)⟩

private theorem bigAdd_eval_mkLimbs_nat (n : Nat) (h : Heap GF) :
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN bigAddSource.world d mkLimbsFnName [] h p h' ∧ RepLimbsC h' n p := by
  obtain ⟨d, p, h', ext, ev, hrep⟩ := bigAdd_eval_mkLimbs_list (natToLimbs n) h
  exact ⟨d, p, h', ext, ev, natToLimbs n, hrep, limbsVal_natToLimbs n, canonLimbs_natToLimbs n⟩

private theorem bigAdd_eval_callMkLimbs {fDecl : Aiur.Generic.Function GF}
    (hbody : fDecl.body = callMkLimbsBody)
    (hlib : witnessLibFns.find? (·.name == fDecl.name) = some fDecl)
    (hnotProg : (fDecl.name.toList.take 6) ≠ "Prog::".toList)
    (hnoDollar : fDecl.name.toList.head? ≠ some '$')
    (hnoTp : fDecl.typeParams = [])
    {args : List (SourceValue GF)}
    (htys : args.map Value.type = fDecl.params.map fun (_, t) => t.toCore)
    (hwf : (args.map (Generic.wellFormed bigAddSource.program.enum?)).all id = true)
    (n : Nat) (h : Heap GF) :
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN bigAddSource.world d fDecl.name args h p h' ∧ RepLimbsC h' n p := by
  have hprep := bigAdd_prepareLib hlib hnotProg hnoDollar hnoTp htys hwf
  obtain ⟨d, p, h', ext, ev, hrc⟩ := bigAdd_eval_mkLimbs_nat n h
  refine ⟨d + 1, p, h', ext, .intro hprep ?_, hrc⟩
  rw [hbody]
  exact .call (Nat.lt_succ_self d) .nil (by simpa [instanceName, Instance.symbol] using ev)

private theorem bigAdd_eval_hintField {fDecl : Aiur.Generic.Function GF}
    (hbody : fDecl.body = hintFieldBody)
    (hlib : witnessLibFns.find? (·.name == fDecl.name) = some fDecl)
    (hnotProg : (fDecl.name.toList.take 6) ≠ "Prog::".toList)
    (hnoDollar : fDecl.name.toList.head? ≠ some '$')
    (hnoTp : fDecl.typeParams = [])
    {args : List (SourceValue GF)}
    (htys : args.map Value.type = fDecl.params.map fun (_, t) => t.toCore)
    (hwf : (args.map (Generic.wellFormed bigAddSource.program.enum?)).all id = true)
    (x : GF) (h : Heap GF) :
    EvalFnN bigAddSource.world 0 fDecl.name args h (.field x) h := by
  have hprep := bigAdd_prepareLib hlib hnotProg hnoDollar hnoTp htys hwf
  refine .intro hprep ?_
  rw [hbody]; unfold hintFieldBody
  simpa [Constant.toValue, Value.mapAddress] using
    (EvalExprN.hint (witness := .field x) .literal (bigAdd_typed_field x))

private theorem bigAdd_eval_hintU64 {fDecl : Aiur.Generic.Function GF}
    (hbody : fDecl.body = hintU64Body)
    (hlib : witnessLibFns.find? (·.name == fDecl.name) = some fDecl)
    (hnotProg : (fDecl.name.toList.take 6) ≠ "Prog::".toList)
    (hnoDollar : fDecl.name.toList.head? ≠ some '$')
    (hnoTp : fDecl.typeParams = [])
    {args : List (SourceValue GF)}
    (htys : args.map Value.type = fDecl.params.map fun (_, t) => t.toCore)
    (hwf : (args.map (Generic.wellFormed bigAddSource.program.enum?)).all id = true)
    (n : Nat) (h : Heap GF) :
    EvalFnN bigAddSource.world 0 fDecl.name args h (u64WordOfNat GF n) h := by
  have hprep := bigAdd_prepareLib hlib hnotProg hnoDollar hnoTp htys hwf
  refine .intro hprep ?_
  rw [hbody]; unfold hintU64Body
  simpa [u64Const_toValue] using (EvalExprN.hint (witness := u64Const n) .literal (bigAdd_typed_u64 n))

private theorem bigAdd_eval_hintU32 {fDecl : Aiur.Generic.Function GF}
    (hbody : fDecl.body = hintU32Body)
    (hlib : witnessLibFns.find? (·.name == fDecl.name) = some fDecl)
    (hnotProg : (fDecl.name.toList.take 6) ≠ "Prog::".toList)
    (hnoDollar : fDecl.name.toList.head? ≠ some '$')
    (hnoTp : fDecl.typeParams = [])
    {args : List (SourceValue GF)}
    (htys : args.map Value.type = fDecl.params.map fun (_, t) => t.toCore)
    (hwf : (args.map (Generic.wellFormed bigAddSource.program.enum?)).all id = true)
    (n : Nat) (h : Heap GF) :
    EvalFnN bigAddSource.world 0 fDecl.name args h (u32Const n).toValue h := by
  have hprep := bigAdd_prepareLib hlib hnotProg hnoDollar hnoTp htys hwf
  refine .intro hprep ?_
  rw [hbody]; unfold hintU32Body
  exact .hint (witness := u32Const n) .literal (bigAdd_typed_u32 n)

private theorem isU64Val_type_wf {n : Nat} {w : SourceValue GF} (hw : isU64Val n w) :
    w.type = u64CoreTy ∧ Generic.wellFormed bigAddSource.program.enum? w = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hw
  exact ⟨by simp [Value.type, u64CoreTy], by simp [Generic.wellFormed]⟩

private theorem isU32Word_type_wf {n : Nat} {w : SourceValue GF} (hw : isU32Word n w) :
    w.type = u32CoreTy ∧ Generic.wellFormed bigAddSource.program.enum? w = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hw
  exact ⟨by simp [Value.type, u32CoreTy], by simp [Generic.wellFormed]⟩

private theorem bigAdd_byteCheck : ByteCheckFwd bigAddSource.world true := by
  intro a b _ _ h
  have hprep := bigAdd_prepareLib
    (fDecl := mkWitFn "UInt8::from_fields" [("a", .field), ("b", .field)]
      (.tuple [.field, .field]) (.tuple [.var "a", .var "b"]))
    rfl (by decide) (by decide) rfl
    (args := [.field (a : GF), .field (b : GF)]) (by simp [Value.type, Aiur.Generic.Ty.toCore])
    (by simp [Generic.wellFormed])
  exact .intro hprep (.tuple (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)))

private theorem bigAdd_u8u64 : U8U64FwdContracts bigAddSource.world where
  u8_to_field_mk b h := by
    have hprep := bigAdd_prepareLib
      (fDecl := mkWitFn "UInt8::to_field" [("byte", .field)] .field (.var "byte"))
      rfl (by decide) (by decide) rfl
      (args := [.field (b : GF)]) (by simp [Value.type, Aiur.Generic.Ty.toCore])
      (by simp [Generic.wellFormed])
    exact .intro hprep (.var (by simp))
  u8_raw_xor_mk a b h _ _ :=
    bigAdd_eval_hintField (fDecl := mkWitFn "UInt8::raw_xor" [("a", .field), ("b", .field)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [Value.type, Aiur.Generic.Ty.toCore]) (by simp [Generic.wellFormed]) _ h
  u8_raw_and_mk a b h _ _ :=
    (bigAdd_eval_hintField (fDecl := mkWitFn "UInt8::raw_and" [("a", .field), ("b", .field)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [Value.type, Aiur.Generic.Ty.toCore]) (by simp [Generic.wellFormed]) _ h).mono (by omega)
  u8_raw_or_mk a b h _ _ :=
    (bigAdd_eval_hintField (fDecl := mkWitFn "UInt8::raw_or" [("a", .field), ("b", .field)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [Value.type, Aiur.Generic.Ty.toCore]) (by simp [Generic.wellFormed]) _ h).mono (by omega)
  u8_and_mk a b h _ _ :=
    (bigAdd_eval_hintField (fDecl := mkWitFn "UInt8::and" [("a", .field), ("b", .field)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [Value.type, Aiur.Generic.Ty.toCore]) (by simp [Generic.wellFormed]) _ h).mono (by omega)
  u8_or_mk a b h _ _ :=
    (bigAdd_eval_hintField (fDecl := mkWitFn "UInt8::or" [("a", .field), ("b", .field)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [Value.type, Aiur.Generic.Ty.toCore]) (by simp [Generic.wellFormed]) _ h).mono (by omega)
  u8_xor_mk a b h _ _ :=
    (bigAdd_eval_hintField (fDecl := mkWitFn "UInt8::xor" [("a", .field), ("b", .field)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [Value.type, Aiur.Generic.Ty.toCore]) (by simp [Generic.wellFormed]) _ h).mono (by omega)
  u64_to_field_mk n w h hw _ := by
    obtain ⟨hty, hwf⟩ := isU64Val_type_wf hw
    exact (bigAdd_eval_hintField (fDecl := mkWitFn "UInt64::to_field" [("x", u64GenTy)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [hty, u64CoreTy, u64GenTy, Aiur.Generic.Ty.toCore]) (by simp [hwf]) _ h).mono (by omega)
  u64_from_field_mk n h _ :=
    (bigAdd_eval_hintU64 (fDecl := mkWitFn "UInt64::from_field" [("value", .field)] u64GenTy hintU64Body)
      rfl rfl (by decide) (by decide) rfl
      (by simp [Value.type, Aiur.Generic.Ty.toCore]) (by simp [Generic.wellFormed]) n h).mono (by omega)
  u64_and_mk a b wa wb h hwa hwb := by
    obtain ⟨hta, hwfa⟩ := isU64Val_type_wf hwa
    obtain ⟨htb, hwfb⟩ := isU64Val_type_wf hwb
    exact (bigAdd_eval_hintU64 (fDecl := mkWitFn "UInt64::and" [("a", u64GenTy), ("b", u64GenTy)] u64GenTy hintU64Body)
      rfl rfl (by decide) (by decide) rfl
      (by simp [hta, htb, u64CoreTy, u64GenTy, Aiur.Generic.Ty.toCore]) (by simp [hwfa, hwfb]) _ h).mono (by omega)
  u64_or_mk a b wa wb h hwa hwb := by
    obtain ⟨hta, hwfa⟩ := isU64Val_type_wf hwa
    obtain ⟨htb, hwfb⟩ := isU64Val_type_wf hwb
    exact (bigAdd_eval_hintU64 (fDecl := mkWitFn "UInt64::or" [("a", u64GenTy), ("b", u64GenTy)] u64GenTy hintU64Body)
      rfl rfl (by decide) (by decide) rfl
      (by simp [hta, htb, u64CoreTy, u64GenTy, Aiur.Generic.Ty.toCore]) (by simp [hwfa, hwfb]) _ h).mono (by omega)
  u64_xor_mk a b wa wb h hwa hwb := by
    obtain ⟨hta, hwfa⟩ := isU64Val_type_wf hwa
    obtain ⟨htb, hwfb⟩ := isU64Val_type_wf hwb
    exact (bigAdd_eval_hintU64 (fDecl := mkWitFn "UInt64::xor" [("a", u64GenTy), ("b", u64GenTy)] u64GenTy hintU64Body)
      rfl rfl (by decide) (by decide) rfl
      (by simp [hta, htb, u64CoreTy, u64GenTy, Aiur.Generic.Ty.toCore]) (by simp [hwfa, hwfb]) _ h).mono (by omega)

private theorem bigAdd_u32Core : U32CoreFwdContracts bigAddSource.world where
  compact_field_mk x h := by
    have hprep := bigAdd_prepareLib
      (fDecl := mkWitFn "UInt32::compact_field" [("value", .field)] .field (.var "value"))
      rfl (by decide) (by decide) rfl
      (args := [.field x]) (by simp [Value.type, Aiur.Generic.Ty.toCore])
      (by simp [Generic.wellFormed])
    exact ⟨0, .intro hprep (.var (by simp))⟩
  compact_mk n w h hw := by
    obtain ⟨hty, hwf⟩ := isU32Word_type_wf hw
    exact ⟨0, bigAdd_eval_hintField
      (fDecl := mkWitFn "UInt32::compact" [("word", u32GenTy)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [hty, u32CoreTy, u32GenTy, Aiur.Generic.Ty.toCore]) (by simp [hwf]) (n : GF) h⟩
  from_fields_mk n w h hw := by
    obtain ⟨hty, hwf⟩ := isU32Word_type_wf hw
    have hprep := bigAdd_prepareLib
      (fDecl := mkWitFn "UInt32::from_fields" [("raw", u32GenTy)] u32GenTy (.var "raw"))
      rfl (by decide) (by decide) rfl
      (args := [w]) (by simp [hty, u32CoreTy, u32GenTy, Aiur.Generic.Ty.toCore]) (by simp [hwf])
    exact ⟨0, .intro hprep (.var (by simp))⟩

private theorem repLimbs_ty_wf {n : Nat} {p : SourceValue GF} {h : Heap GF} (hp : RepLimbs h n p) :
    p.type = limbsCoreTy ∧ Generic.wellFormed bigAddSource.program.enum? p = true :=
  ⟨repLimbs_type_eq hp, repLimbs_wellFormed hp⟩

private theorem bigAdd_kprim : KernelPrimFwdContracts bigAddSource.world where
  u64_from_fields_mk b0 b1 b2 b3 b4 b5 b6 b7 h _ _ _ _ _ _ _ _ := by
    let tup : SourceValue GF :=
      .tuple [.field (b0 : GF), .field (b1 : GF), .field (b2 : GF), .field (b3 : GF),
              .field (b4 : GF), .field (b5 : GF), .field (b6 : GF), .field (b7 : GF)]
    have hprep := bigAdd_prepareLib
      (fDecl := mkWitFn "UInt64::from_fields" [("x", u64GenTy)] u64GenTy (.var "x"))
      rfl (by decide) (by decide) rfl
      (args := [tup]) (by simp [tup, Value.type, u64GenTy, Aiur.Generic.Ty.toCore])
      (by simp [tup, Generic.wellFormed])
    dsimp only at hprep
    exact ⟨0, .intro hprep (.var (by simp [tup]))⟩
  klimbs_nil_mk h := by
    have hprep : bigAddSource.world.prepare "KernelPrim::klimbs_nil" [] =
        .ok ([], [], .store (.construct limbListEnum (some []) "Nil" [])) :=
      bigAdd_prepareLib
        (fDecl := mkWitFn "KernelPrim::klimbs_nil" [] limbsGenTy
          (.store (.construct limbListEnum (some []) "Nil" [])))
        rfl (by decide) (by decide) rfl (args := []) rfl rfl
    have hinst : instanceName [] limbListEnum (some []) = limbListEnum := rfl
    have ev : EvalExprN bigAddSource.world 0 [] []
        (.store (.construct limbListEnum (some []) "Nil" [])) h
        (.ptr (.enum limbListEnum) h.length) (h ++ [.construct limbListEnum "Nil" []]) := by
      have ev0 := EvalExprN.store (d := 0) (types := []) (locals := [])
        (EvalExprN.construct (world := bigAddSource.world) (d := 0) (types := []) (locals := [])
          (name := limbListEnum) (typeArgs := some []) (ctor := "Nil") (before := h) .nil)
      simpa only [hinst, Value.type] using ev0
    exact ⟨0, .ptr (.enum limbListEnum) h.length, h ++ [.construct limbListEnum "Nil" []],
      ⟨[_], rfl⟩, .intro hprep ev, .nil (by simp)⟩
  klimbs_cons_mk l ls vw vp h hvw hvp := by
    have htyW : vw.type = u64CoreTy := by
      rw [hvw]; simp [Value.type, u64CoreTy, List.range, List.range.loop]
    have hwfW : Generic.wellFormed bigAddSource.program.enum? vw = true := by
      rw [hvw]; simp [Generic.wellFormed, List.range, List.range.loop]
    have htyP : vp.type = limbsCoreTy := lrep_type_eq hvp
    have hwfP : Generic.wellFormed bigAddSource.program.enum? vp = true := lrep_wellFormed hvp
    have hprep : bigAddSource.world.prepare "KernelPrim::klimbs_cons" [vw, vp] =
        .ok ([], [("hd", vw), ("tl", vp)],
          .store (.construct limbListEnum (some []) "Cons" [.var "hd", .var "tl"])) :=
      bigAdd_prepareLib
        (fDecl := mkWitFn "KernelPrim::klimbs_cons" [("hd", u64GenTy), ("tl", limbsGenTy)] limbsGenTy
          (.store (.construct limbListEnum (some []) "Cons" [.var "hd", .var "tl"])))
        rfl (by decide) (by decide) rfl (args := [vw, vp])
        (by simp [htyW, htyP, u64CoreTy, u64GenTy, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
        (by simp [hwfW, hwfP])
    have hinst : instanceName [] limbListEnum (some []) = limbListEnum := rfl
    have ev : EvalExprN bigAddSource.world 0 [] [("hd", vw), ("tl", vp)]
        (.store (.construct limbListEnum (some []) "Cons" [.var "hd", .var "tl"])) h
        (.ptr (.enum limbListEnum) h.length) (h ++ [.construct limbListEnum "Cons" [vw, vp]]) := by
      have evHd : EvalExprN bigAddSource.world 0 [] [("hd", vw), ("tl", vp)] (.var "hd") h vw h :=
        .var (by simp)
      have evTl : EvalExprN bigAddSource.world 0 [] [("hd", vw), ("tl", vp)] (.var "tl") h vp h :=
        .var (by simp)
      have ev0 := EvalExprN.store (EvalExprN.construct (name := limbListEnum) (typeArgs := some [])
        (ctor := "Cons") (.cons evHd (.cons evTl .nil)))
      simpa only [hinst, Value.type] using ev0
    have ext : Heap.Extends h (h ++ [.construct limbListEnum "Cons" [vw, vp]]) := ⟨[_], rfl⟩
    exact ⟨0, .ptr (.enum limbListEnum) h.length, h ++ [.construct limbListEnum "Cons" [vw, vp]],
      ext, .intro hprep ev, .cons (by simp) hvw (lrep_mono ext hvp)⟩
  klimbs_step_mk ls p h hls := by
    have htyP : p.type = limbsCoreTy := lrep_type_eq hls
    have hwfP : Generic.wellFormed bigAddSource.program.enum? p = true := lrep_wellFormed hls
    have hprep := bigAdd_prepareLib
      (fDecl := mkWitFn "KernelPrim::klimbs_step" [("p", limbsGenTy)]
        (.tuple [.field, u64GenTy, limbsGenTy]) klimbsStepBody)
      rfl (by decide) (by decide) rfl (args := [p])
      (by simp [htyP, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfP])
    have hcn : constructorName [] (.named limbListEnum []) = limbListEnum := by
      simp [constructorName, Aiur.Generic.Ty.subst_nil, Aiur.Generic.Ty.toCore, Instance.symbol]
    cases hls with
    | @nil addr hcell =>
      have hload : loadValue h (.ptr (.enum limbListEnum) addr) =
          .ok (.construct limbListEnum "Nil" []) := by
        simp [loadValue, hcell]
      have hsel : SourceSemantics.selectArm bigAddSource.world [] h (.construct limbListEnum "Nil" [])
          [(.construct (.named limbListEnum []) "Nil" [],
            .tuple [.literal (0 : GF), .tuple (List.replicate 8 (.literal (0 : GF))), .var "p"]),
           (.construct (.named limbListEnum []) "Cons" [.bind "l", .bind "r"],
            .tuple [.literal (1 : GF), .var "l", .var "r"])] =
          .ok (some ([], .tuple [.literal (0 : GF), .tuple (List.replicate 8 (.literal (0 : GF))), .var "p"])) := by
        simp [SourceSemantics.selectArm, World.matchPattern, SourceSemantics.matchPatternWith,
          SourceSemantics.matchListWith, hcn]
      have evZ : EvalArgsN bigAddSource.world 0 [] [("p", .ptr (.enum limbListEnum) addr)]
          (List.replicate 8 (.literal (0 : GF))) h (List.replicate 8 (.field (0 : GF))) h := by
        simp only [List.replicate]
        exact .cons .literal (.cons .literal (.cons .literal (.cons .literal
          (.cons .literal (.cons .literal (.cons .literal (.cons .literal .nil)))))))
      have evBody : EvalExprN bigAddSource.world 0 [] [("p", .ptr (.enum limbListEnum) addr)]
          klimbsStepBody h
          (.tuple [.field 0, .tuple (List.replicate 8 (.field (0 : GF))), .ptr (.enum limbListEnum) addr]) h :=
        .matchValue (.load (.var (by simp)) hload) hsel
          (.tuple (.cons .literal (.cons (.tuple evZ) (.cons (.var (by simp)) .nil))))
      have hrepZ : RepU64 h 0 (.tuple (List.replicate 8 (.field (0 : GF)))) := by
        simp [RepU64, List.range, List.range.loop]
      exact ⟨0, _, h, Heap.Extends.refl h, .intro hprep evBody, Or.inl ⟨rfl, _, hrepZ, rfl⟩⟩
    | @cons l rest addr vl vr hcell hvl hvr =>
      have hload : loadValue h (.ptr (.enum limbListEnum) addr) =
          .ok (.construct limbListEnum "Cons" [vl, vr]) := by
        simp [loadValue, hcell]
      have hsel : SourceSemantics.selectArm bigAddSource.world [] h (.construct limbListEnum "Cons" [vl, vr])
          [(.construct (.named limbListEnum []) "Nil" [],
            .tuple [.literal (0 : GF), .tuple (List.replicate 8 (.literal (0 : GF))), .var "p"]),
           (.construct (.named limbListEnum []) "Cons" [.bind "l", .bind "r"],
            .tuple [.literal (1 : GF), .var "l", .var "r"])] =
          .ok (some ([("l", vl), ("r", vr)], .tuple [.literal (1 : GF), .var "l", .var "r"])) := by
        simp only [SourceSemantics.selectArm, World.matchPattern, bind, Except.bind, pure, Except.pure]
        rw [SourceSemantics.matchPatternWith]
        simp only [hcn, bne_self_eq_false, Bool.false_or,
          show ("Cons" != "Nil") = true by decide, Bool.true_or, ↓reduceIte, pure, Except.pure]
        rw [SourceSemantics.matchPatternWith]
        simp only [hcn, bne_self_eq_false, Bool.false_or, List.length_cons, List.length_nil,
          Bool.false_eq_true, ↓reduceIte, SourceSemantics.matchListWith, List.attach_cons,
          List.attach_nil, List.map_cons, List.map_nil, bind, Except.bind, pure, Except.pure]
        rw [SourceSemantics.matchPatternWith]
        simp only [pure, Except.pure]
        rw [SourceSemantics.matchPatternWith]
        simp only [pure, Except.pure, List.cons_append, List.nil_append]
      have evBody : EvalExprN bigAddSource.world 0 [] [("p", .ptr (.enum limbListEnum) addr)]
          klimbsStepBody h (.tuple [.field 1, vl, vr]) h :=
        .matchValue (.load (.var (by simp)) hload) hsel
          (.tuple (.cons .literal (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))
      exact ⟨0, _, h, Heap.Extends.refl h, .intro hprep evBody,
        Or.inr ⟨l, rest, vl, vr, rfl, hvl, hvr, rfl⟩⟩
  klimbs_is_zero_mk n p h hp := by
    obtain ⟨ht, hwf⟩ := repLimbs_ty_wf hp
    exact ⟨0, h, Heap.Extends.refl h, bigAdd_eval_hintField
      (fDecl := mkWitFn "KernelPrim::klimbs_is_zero" [("p", limbsGenTy)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [ht, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol]) (by simp [hwf]) _ h⟩
  klimbs_normalize_mk n p h hp := by
    obtain ⟨ht, hwf⟩ := repLimbs_ty_wf hp
    exact bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_normalize" [("p", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [ht, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol]) (by simp [hwf]) n h
  klimbs_succ_mk n p h hp := by
    obtain ⟨ht, hwf⟩ := repLimbs_ty_wf hp
    obtain ⟨d, p', h', ext, ev, hrc⟩ := bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_succ" [("p", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl (args := [p])
      (by simp [ht, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol]) (by simp [hwf]) (n + 1) h
    exact ⟨d, p', h', ext, ev, hrc.toRepLimbs⟩
  klimbs_dec_mk n p h hp := by
    obtain ⟨ht, hwf⟩ := repLimbs_ty_wf hp
    exact bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_dec" [("p", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [ht, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol]) (by simp [hwf]) (n - 1) h
  klimbs_of_field_mk n h _ :=
    bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_of_field" [("x", .field)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [Value.type, Aiur.Generic.Ty.toCore]) (by simp [Generic.wellFormed]) n h
  klimbs_of_u64_mk n w h hw := by
    obtain ⟨ht, hwf⟩ := isU64Val_type_wf hw
    exact bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_of_u64" [("w", u64GenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [ht, u64CoreTy, u64GenTy, Aiur.Generic.Ty.toCore]) (by simp [hwf]) n h
  klimbs_of_u32_mk n w h hw := by
    obtain ⟨ht, hwf⟩ := isU32Word_type_wf hw
    exact bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_of_u32" [("w", u32GenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [ht, u32CoreTy, u32GenTy, Aiur.Generic.Ty.toCore]) (by simp [hwf]) n h
  klimbs_add_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    obtain ⟨d, p, h', ext, ev, hrc⟩ := bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_add" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl (args := [pa, pb])
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) (a + b) h
    exact ⟨d, p, h', ext, ev, hrc.toRepLimbs⟩
  klimbs_sub_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    exact bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_sub" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) (a - b) h
  klimbs_mul_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    obtain ⟨d, p, h', ext, ev, hrc⟩ := bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_mul" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl (args := [pa, pb])
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) (a * b) h
    exact ⟨d, p, h', ext, ev, hrc.toRepLimbs⟩
  klimbs_div_mod_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    have hprep := bigAdd_prepareLib
      (fDecl := mkWitFn "KernelPrim::klimbs_div_mod" [("a", limbsGenTy), ("b", limbsGenTy)]
        (.tuple [limbsGenTy, limbsGenTy]) (.tuple [callMkLimbsBody, callMkLimbsBody]))
      rfl (by decide) (by decide) rfl (args := [pa, pb])
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb])
    obtain ⟨dq, vq, h1, ext1, evq, hq⟩ := bigAdd_eval_mkLimbs_nat (a / b) h
    obtain ⟨dr, vr, h2, ext2, evr, hr⟩ := bigAdd_eval_mkLimbs_nat (a % b) h1
    let d := max dq dr + 1
    refine ⟨d, vq, vr, h2, ext1.trans ext2, .intro hprep ?_, repLimbsC_mono ext2 hq, hr⟩
    exact .tuple (.cons (.call (d' := dq) (by omega) .nil (by simpa [instanceName, Instance.symbol] using evq))
      (.cons (.call (d' := dr) (by omega) .nil (by simpa [instanceName, Instance.symbol] using evr)) .nil))
  klimbs_div_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    exact bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_div" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) (a / b) h
  klimbs_mod_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    exact bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_mod" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) (a % b) h
  klimbs_lt_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    exact ⟨0, h, Heap.Extends.refl h, bigAdd_eval_hintField
      (fDecl := mkWitFn "KernelPrim::klimbs_lt" [("a", limbsGenTy), ("b", limbsGenTy)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) _ h⟩
  klimbs_le_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    exact ⟨0, h, Heap.Extends.refl h, bigAdd_eval_hintField
      (fDecl := mkWitFn "KernelPrim::klimbs_le" [("a", limbsGenTy), ("b", limbsGenTy)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) _ h⟩
  klimbs_beq_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    exact ⟨0, h, Heap.Extends.refl h, bigAdd_eval_hintField
      (fDecl := mkWitFn "KernelPrim::klimbs_beq" [("a", limbsGenTy), ("b", limbsGenTy)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) _ h⟩
  klimbs_land_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    obtain ⟨d, p, h', ext, ev, hrc⟩ := bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_land" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl (args := [pa, pb])
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) (Nat.land a b) h
    exact ⟨d, p, h', ext, ev, hrc.toRepLimbs⟩
  klimbs_lor_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    obtain ⟨d, p, h', ext, ev, hrc⟩ := bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_lor" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl (args := [pa, pb])
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) (Nat.lor a b) h
    exact ⟨d, p, h', ext, ev, hrc.toRepLimbs⟩
  klimbs_xor_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    obtain ⟨d, p, h', ext, ev, hrc⟩ := bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_xor" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl (args := [pa, pb])
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) (Nat.xor a b) h
    exact ⟨d, p, h', ext, ev, hrc.toRepLimbs⟩
  klimbs_shl_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    obtain ⟨d, p, h', ext, ev, hrc⟩ := bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_shl" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl (args := [pa, pb])
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) (Nat.shiftLeft a b) h
    exact ⟨d, p, h', ext, ev, hrc.toRepLimbs⟩
  klimbs_shr_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    exact bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_shr" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) (Nat.shiftRight a b) h
  klimbs_pow_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    obtain ⟨d, p, h', ext, ev, hrc⟩ := bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_pow" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl (args := [pa, pb])
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) (a ^ b) h
    exact ⟨d, p, h', ext, ev, hrc.toRepLimbs⟩
  klimbs_gcd_mk a b pa pb h ha hb := by
    obtain ⟨hta, hwfa⟩ := repLimbs_ty_wf ha; obtain ⟨htb, hwfb⟩ := repLimbs_ty_wf hb
    obtain ⟨d, p, h', ext, ev, hrc⟩ := bigAdd_eval_callMkLimbs
      (fDecl := mkWitFn "KernelPrim::klimbs_gcd" [("a", limbsGenTy), ("b", limbsGenTy)] limbsGenTy callMkLimbsBody)
      rfl rfl (by decide) (by decide) rfl (args := [pa, pb])
      (by simp [hta, htb, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol])
      (by simp [hwfa, hwfb]) (Nat.gcd a b) h
    exact ⟨d, p, h', ext, ev, hrc.toRepLimbs⟩
  klimbs_to_field_mk n p h hp _ := by
    obtain ⟨ht, hwf⟩ := repLimbs_ty_wf hp
    exact ⟨0, h, Heap.Extends.refl h, bigAdd_eval_hintField
      (fDecl := mkWitFn "KernelPrim::klimbs_to_field" [("p", limbsGenTy)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [ht, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol]) (by simp [hwf]) (n : GF) h⟩
  klimbs_to_u64_mk n p h hp hn := by
    obtain ⟨ht, hwf⟩ := repLimbs_ty_wf hp
    exact ⟨0, u64WordOfNat GF n, h, Heap.Extends.refl h, bigAdd_eval_hintU64
      (fDecl := mkWitFn "KernelPrim::klimbs_to_u64" [("p", limbsGenTy)] u64GenTy hintU64Body)
      rfl rfl (by decide) (by decide) rfl
      (by simp [ht, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol]) (by simp [hwf]) n h,
      isU64Val_u64WordOfNat hn⟩
  klimbs_to_u32_mk n p h hp hn := by
    obtain ⟨ht, hwf⟩ := repLimbs_ty_wf hp
    exact ⟨0, (u32Const n).toValue, h, Heap.Extends.refl h, bigAdd_eval_hintU32
      (fDecl := mkWitFn "KernelPrim::klimbs_to_u32" [("p", limbsGenTy)] u32GenTy hintU32Body)
      rfl rfl (by decide) (by decide) rfl
      (by simp [ht, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol]) (by simp [hwf]) n h,
      isU32Word_u32Const hn⟩
  klimbs_low_u64_mk n p h hp := by
    obtain ⟨ht, hwf⟩ := repLimbs_ty_wf hp
    exact ⟨0, u64WordOfNat GF (n % U64.base), h, Heap.Extends.refl h, bigAdd_eval_hintU64
      (fDecl := mkWitFn "KernelPrim::klimbs_low_u64" [("p", limbsGenTy)] u64GenTy hintU64Body)
      rfl rfl (by decide) (by decide) rfl
      (by simp [ht, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol]) (by simp [hwf]) (n % U64.base) h,
      isU64Val_u64WordOfNat (Nat.mod_lt n (by decide))⟩
  klimbs_low_u32_mk n p h hp := by
    obtain ⟨ht, hwf⟩ := repLimbs_ty_wf hp
    exact ⟨0, (u32Const (n % U32.base)).toValue, h, Heap.Extends.refl h, bigAdd_eval_hintU32
      (fDecl := mkWitFn "KernelPrim::klimbs_low_u32" [("p", limbsGenTy)] u32GenTy hintU32Body)
      rfl rfl (by decide) (by decide) rfl
      (by simp [ht, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol]) (by simp [hwf]) (n % U32.base) h,
      isU32Word_u32Const (Nat.mod_lt n (by decide))⟩
  klimbs_low_u16_mk n p h hp := by
    obtain ⟨ht, hwf⟩ := repLimbs_ty_wf hp
    exact ⟨0, h, Heap.Extends.refl h, bigAdd_eval_hintField
      (fDecl := mkWitFn "KernelPrim::klimbs_low_u16" [("p", limbsGenTy)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [ht, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol]) (by simp [hwf]) _ h⟩
  klimbs_low_u8_mk n p h hp := by
    obtain ⟨ht, hwf⟩ := repLimbs_ty_wf hp
    exact ⟨0, h, Heap.Extends.refl h, bigAdd_eval_hintField
      (fDecl := mkWitFn "KernelPrim::klimbs_low_u8" [("p", limbsGenTy)] .field hintFieldBody)
      rfl rfl (by decide) (by decide) rfl
      (by simp [ht, limbsCoreTy, limbsGenTy, Aiur.Generic.Ty.toCore, Instance.symbol]) (by simp [hwf]) _ h⟩

private theorem natDigits_zero' : natDigits 0 = ['0'] := by rw [natDigits]; rfl
private theorem funName_zero' : funName 0 = "f0" := by unfold funName; rw [natDigits_zero']
private theorem entryName_zero' : entryName 0 = "main0" := by unfold entryName; rw [natDigits_zero']

private theorem bigAdd_providesFn :
    ∀ g ∈ bigAddLp.program.functions,
      WorldProvidesFnWellFormed bigAddSource.program.enum? bigAddSource.world (qualified g.name)
        (g.params.map fun (nm, ty) => (nm, bigTyToCore ty))
        (qualifyExprF GF g.body) := by
  obtain ⟨ef, f0, hefNm, hefP, hf0Nm, hf0P, hlpEq⟩ := bigAdd_lp_fields
  have hnames : bigAddLp.program.functions.map (·.name) = ["main0", "f0"] := by
    rw [hlpEq]; simp [hefNm, hf0Nm, entryName_zero', funName_zero']
  have hnd : (bigAddLp.program.functions.map (·.name)).Nodup := by rw [hnames]; decide
  have hptys : ∀ g ∈ bigAddLp.program.functions, ∀ p ∈ g.params,
      (bigTyToGeneric p.2).toCore = bigTyToCore p.2 := by
    have hraw : bigAddLp.program.functions.map (fun g => g.params.map Prod.snd) =
        [[limbsTy], [limbsTy]] := by
      rw [hlpEq]; simp [hefP, hf0P]
    intro g hg p hp
    have hmemG : g.params.map Prod.snd ∈ [[limbsTy], [limbsTy]] :=
      hraw ▸ List.mem_map.mpr ⟨g, hg, rfl⟩
    have hmemP : p.2 ∈ g.params.map Prod.snd := List.mem_map.mpr ⟨p, hp, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemG
    rcases hmemG with h1 | h1 <;> rw [h1] at hmemP <;> simp at hmemP <;>
      rw [hmemP] <;>
      simp [bigTyToGeneric, limbsTy, u64Ty, bigTyToCore, limbsCoreTy, Aiur.Generic.Ty.toCore, Instance.symbol]
  intro g hg args htys hwf
  let mkF : Lower.Fn → Aiur.Generic.Function GF := fun f =>
    { name := qualified f.name
      params := f.params.map fun (nm, ty) => (nm, bigTyToGeneric ty)
      result := bigTyToGeneric f.result
      body := qualifyExprF GF f.body
      isInline := f.isInline }
  have hfindPrefix : (bigAddLp.program.functions.map mkF).find? (·.name == qualified g.name) = some (mkF g) := by
    have hgo : ∀ (fs : List Lower.Fn), (fs.map (·.name)).Nodup → g ∈ fs →
        (fs.map mkF).find? (·.name == qualified g.name) = some (mkF g) := by
      intro fs; induction fs with
      | nil => intro _ hm; cases hm
      | cons hd tl ih =>
        intro hnd' hm
        rw [List.map_cons, List.nodup_cons] at hnd'
        simp only [List.map_cons, List.find?_cons]
        rcases List.mem_cons.mp hm with rfl | htl
        · simp [mkF]
        · have hne : hd.name ≠ g.name := fun heq => hnd'.1 (heq ▸ List.mem_map.mpr ⟨g, htl, rfl⟩)
          have hqne : qualified hd.name ≠ qualified g.name := by
            intro hq; apply hne
            simp only [qualified, moduleName] at hq
            have h1 := congrArg String.toList hq
            simp only [String.toList_append] at h1
            exact String.ext_iff.mpr (List.append_cancel_left h1)
          simp only [mkF, beq_false_of_ne hqne]
          exact ih hnd'.2 htl
    exact hgo bigAddLp.program.functions hnd hg
  have hfind : bigAddSource.program.findFunction? (qualified g.name) = some (mkF g) := by
    unfold Aiur.Generic.Program.findFunction? bigAddSource mkBigWitnessSource
    dsimp only
    rw [List.find?_append, hfindPrefix]
    rfl
  have hof : (Instance.ofSymbol (qualified g.name)).toOption = some ⟨qualified g.name, []⟩ := by
    simp [Instance.ofSymbol, qualified, moduleName, String.toList_append, Except.toOption]
  have hsf : bigAddSource.program.sourceFunction? (qualified g.name) =
      some { types := [], params := g.params.map fun (nm, ty) => (nm, bigTyToCore ty),
             body := qualifyExprF GF g.body } := by
    unfold Aiur.Generic.Program.sourceFunction?
    simp only [bind, Option.bind, pure]
    rw [hof]; dsimp only
    rw [hfind]; dsimp only
    have htp : (mkF g).typeParams = [] := rfl
    rw [htp]
    simp [Aiur.Generic.arguments, Except.toOption, mkF]
    exact fun a b hab => hptys g hg (a, b) hab
  simp only [Generic.Source.world, Generic.sourceWorld, hsf, Generic.SourceFunction.prepare,
    htys.symm, hwf, and_self, ↓reduceIte]

/-- Concrete closed `BigNatForwardWorld` instantiation for `bigAddProg` over Goldilocks `GF`. -/
theorem bigAdd_world :
    BigNatForwardWorld bigAddProg bigAddCert {} bigAddLp bigAddPlan
      bigAddSource.program.enum? bigAddSource.world where
  lowered := .limbEntry bigAdd_lowered
  enumsOk :=
    { enumOk := fun _ _ _ _ _ hE => by simp [bigAddCert, ShapeCert.enum?] at hE
      dataOk := fun _ _ _ _ _ _ _ hD => by simp [bigAddCert, ShapeCert.data?] at hD
      bytesOk := fun hb => by
        obtain ⟨_, _, _, _, _, _, hlpEq⟩ := bigAdd_lp_fields
        rw [hlpEq] at hb; rcases hb with hb | hb <;> cases hb
      objOk := fun ho => by
        obtain ⟨_, _, _, _, _, _, hlpEq⟩ := bigAdd_lp_fields
        rw [hlpEq] at ho; cases ho }
  hints := hintTypesOk_of_source bigAddSource
  byteCheck := fun _ => by
    obtain ⟨_, _, _, _, _, _, hlpEq⟩ := bigAdd_lp_fields
    rw [hlpEq]; exact bigAdd_byteCheck
  u8u64 := fun _ => bigAdd_u8u64
  u32Core := fun _ => bigAdd_u32Core
  kprim := fun _ => bigAdd_kprim
  providesFn := bigAdd_providesFn

/-- Concrete Goldilocks input heap storing `x = 2^64 + 7 = 7 + 2^64 * 1` as the 2-limb list `[7, 1]`. -/
def bigAddInitHeap : Heap GF :=
  [ .construct limbListEnum "Nil" [],
    .construct limbListEnum "Cons" [(u64Const 1).toValue, .ptr (.enum limbListEnum) 0],
    .construct limbListEnum "Cons" [(u64Const 7).toValue, .ptr (.enum limbListEnum) 1] ]

/-- Pointer to `x = 2^64 + 7` on `bigAddInitHeap`. -/
def bigAddInitPtr : SourceValue GF :=
  .ptr (.enum limbListEnum) 2

theorem bigAddInit_rep : RepLimbs bigAddInitHeap (2 ^ 64 + 7) bigAddInitPtr := by
  refine ⟨[(7 : UInt64), (1 : UInt64)], ?_, by decide⟩
  exact .cons rfl (repU64_u64Const bigAddInitHeap 7)
    (.cons rfl (repU64_u64Const bigAddInitHeap 1) (.nil rfl))

/-- **Concrete Closed Goldilocks Non-Vacuity Witness Beyond `2^56` (`bignat_forward_nonvacuous`)**:
instantiates `BigNatForwardWorld` (`bigAdd_world`), `BigNatForwardDom` (`bigAdd_dom`), and
`typed_entry_limb_forward_sound_big` on `bigAddProg` (`f(x) = x + 1`) over
`Aiur.Library.U32.Goldilocks.F` with concrete multi-limb input `x = 2^64 + 7 ≥ 2^56`, producing
a constructive `EvalFnN`/`EvalFn` derivation returning `RepLimbs h' (2^64 + 8) w` with ZERO `sorry`
and strictly standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem bignat_forward_nonvacuous :
    natLimit ≤ 2 ^ 64 + 7 ∧
    Fir.run bigAddProg 2 0 [.lit (.nat (2 ^ 64 + 7))] = .ok (.lit (.nat (2 ^ 64 + 8))) ∧
    RepLimbs bigAddInitHeap (2 ^ 64 + 7) bigAddInitPtr ∧
    ∃ d w h',
      Heap.Extends bigAddInitHeap h' ∧
      bigAddLp.exportIsBigNat[0]? = some true ∧
      EvalFnN bigAddSource.world d (qualified (entryName 0)) [bigAddInitPtr] bigAddInitHeap w h' ∧
      EvalFn bigAddSource.world (qualified (entryName 0)) [bigAddInitPtr] bigAddInitHeap w h' ∧
      RepLimbs h' (2 ^ 64 + 8) w := by
  have hgt : natLimit ≤ 2 ^ 64 + 7 := by decide
  have hrun : Fir.run bigAddProg 2 0 [.lit (.nat (2 ^ 64 + 7))] = .ok (.lit (.nat (2 ^ 64 + 8))) := by
    rw [Fir.run_eq, Fir.evalCall_of bigAddProg 2 (f := 0) (by rfl)]
    simp only [bigAddFun, Fir.callFun, List.length_cons, List.length_nil, ↓reduceIte, Sem.later,
      Fir.bindAll, List.map_cons, List.map_nil]
    rw [Fir.eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
    have hrhs : evalRhs bigAddProg (Src.NatMap.leaf.insert 0 (.lit (.nat (2 ^ 64 + 7))))
        (.prim .natAdd [.var 0, .lit (.nat 1)]) = .ok (.lit (.nat (2 ^ 64 + 8))) := rfl
    rw [hrhs, Sem.Result.bind_ok, Fir.eval_ret]
    rfl
  have hvar0 : varBigRep bigAddProg bigAddCert bigAddPlan 0 0 = .bigNat := bigAdd_varBigRep_0
  have hret0 : retBigRep bigAddProg bigAddCert bigAddPlan 0 = .bigNat := bigAdd_retBigRep_0
  have hargs : BigLimbEntryArgs bigAddInitHeap
      (([0]).map fun p => varBigRep bigAddProg bigAddCert bigAddPlan 0 p)
      [2 ^ 64 + 7] [bigAddInitPtr] := by
    simp only [List.map_cons, List.map_nil, hvar0]
    exact .cons (.bigNat bigAddInit_rep) .nil
  have hvsOk : ValsOk bigAddCert dummyEnc (bigAddCert.fn 0).params [.lit (.nat (2 ^ 64 + 7))] :=
    .cons (.nat (2 ^ 64 + 7)) .nil
  have hFieldOk : ∀ p ∈ [0],
      varBigRep bigAddProg bigAddCert bigAddPlan 0 p ≠ .bigNat →
      varBigRep bigAddProg bigAddCert bigAddPlan 0 p ≠ .base .w64 →
      varBigRep bigAddProg bigAddCert bigAddPlan 0 p ≠ .base .w32 →
      (IxCC.Shape.Shape.natLt natLimit).le ((bigAddCert.fn 0).var p) = true := by
    intro p hp hne
    simp only [List.mem_singleton] at hp; subst hp
    exact absurd hvar0 hne
  have hnoBN : lpHasObjBN bigAddLp = false → BigNatWholeProof.noObjBNHeap bigAddInitHeap = true := by
    intro _; simp [bigAddInitHeap, BigNatWholeProof.noObjBNHeap, BigNatWholeProof.noObjBNVal,
      BigNatWholeProof.noObjBNVals, u64Const, Constant.toValue, Value.mapAddress]
  obtain ⟨d, w, h', ext, _, hbn, evN, evFn, hbtvr⟩ :=
    typed_entry_limb_forward_sound_big fieldCompatible64_goldilocks bigAdd_world bigAdd_dom
      bigAdd_lowered (i := 0) (f := 0) rfl rfl hargs hvsOk hFieldOk hnoBN hrun
  rw [hret0] at hbn hbtvr
  cases hbtvr with
  | bigNat hrepOut =>
    exact ⟨hgt, hrun, bigAddInit_rep, d, w, h', ext, hbn, evN, evFn, hrepOut⟩

end GoldilocksBigNatWitness

/-! ## Section 3: Axiom Hygiene Fences (`S4-01`) -/

/-- info: 'IxCC.AiurBackend.BigNatForward.ix_to_aiur_forward_sq1_to_sq4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_to_aiur_forward_sq1_to_sq4

/-- info: 'IxCC.AiurBackend.BigNatForward.ix_to_aiur_forward_sq1_to_sq4_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_to_aiur_forward_sq1_to_sq4_VSet

/-- info: 'IxCC.AiurBackend.BigNatForward.ix_to_aiur_forward_sq1_to_sq4_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_to_aiur_forward_sq1_to_sq4_unbounded

/-- info: 'IxCC.AiurBackend.BigNatForward.ix_to_aiur_forward_sq1_to_sq4_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_to_aiur_forward_sq1_to_sq4_limb

/-- info: 'IxCC.AiurBackend.BigNatForward.ix_to_aiur_forward_sq1_to_sq4_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_to_aiur_forward_sq1_to_sq4_typed

/-- info: 'IxCC.AiurBackend.BigNatForward.bignat_forward_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bignat_forward_nonvacuous

end IxCC.AiurBackend.BigNatForward
