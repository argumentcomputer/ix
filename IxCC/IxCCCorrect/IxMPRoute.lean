import IxCCCorrect.VerifySoundShipped
import IxCCCorrect.AdmitsKernel

/-!
# Transparent big `Nat`: the final statement and its open obligations (`IxCCCorrect.IxMPRoute`)

Lane R of the IxMP swarm, phase R0 (`/home/jcb/projects/ix-ixmp/notes/route.md`). **A residual
theorem under invariant I6: it lives on `jcb/ixmp-route` as a progress measure and is not merged
into `jcb/ixmp` while any obligation below is a hypothesis.** Nothing in production imports this
module.

## What is stated

`verifyLinked_sound` is the theorem `ixcc verify-exe` is to have for a program whose `Nat`s pass
`2^63`. Its conclusion is the one `verifySoundShipped_sound` gives a program without big naturals
today, unchanged: the committed environment is admitted, and the shipped file satisfies `Tier1`
(functional, against the kernel meaning of the claim's target in every model over every set
theory), `Tier2` (safety) and `LayoutIs`. It has **no `isBigNat` hypothesis** and **no hypothesis
about the library**: the library unit enters only through checks the verifier runs (`checkUnit`,
the linked grounding decision `groundL`), and each open obligation is the soundness of one of those
checks, never a property assumed of the library's code.

## The design it fixes (route R0, `notes/route.md` §2)

* The **unit** is the IxMP library's environment, accepted by IxCK inside the verifier
  (`NatUnit.acc`), with its source program and an entry table: the constant implementing each
  covered `Nat` primitive. Coverage grows by adding entries; no statement here changes.
* The **link** is at the source: the program's covered `Nat` primitives resolve to the unit's
  entries (a redirect like `Resolve.csimp`, justified by the unit's checked contract instead of a
  theorem of the program's environment). The linked source program then goes through the ordinary
  replay (`verifySoundShippedCore`), so `Tier2` and the layout come from the existing theorems and
  the existing shape check, with no fact about the library's values.
* The library's contract is **available only in models**: the grounding of the unit gives its
  functional contract in every model of the unit's environment over a set theory, not outright
  (`SpecInModels`). It can therefore discharge only conclusions that are themselves quantified over
  set theories: `Tier1`'s `Agrees`. The composition below proves that threading
  (`agrees_of_given`): inside `Agrees`' set theory `V`, IxCK's acceptance of the unit gives a model
  of the unit's environment in the same `V` (`acceptedEnv_model`), the unit check's soundness turns
  it into the contract, and the linked grounding turns that into the target's denotation.

## Obligations (each a named hypothesis of `verifyLinked_sound`)

| Name | Statement | Discharged by | Stage |
|---|---|---|---|
| O1 `CheckUnitSound checkUnit` | an accepted unit's entries meet `NatUnit.Functional` in every model of its environment | `spec_of_check`: IxCK acceptance (proved: `acceptedEnv_model`), the unit's grounding over `Nat` roots with array, word, limb and `toLimbs`/`ofLimbs` firing, the stored layer-1 equation `∀ a b, entry a b = Nat.op a b` checked syntactically, `NatAccel` and `litSet_inj` (proved, `IxCCGrounding.BigNatBridge`) | R-4 |
| O2 `LinkedGroundSound claim r U groundL` | the linked grounding decision gives the target's key, the rendering facts, and agreement in every model where the unit meets its contract | the user-side grounding of the linked program: today's `groundOkB` plus one firing rule for a linked `Nat` primitive (`F-link`) whose premise is `NatUnit.Functional` | R-5 |
| O3 `LinkedReplaySound claim shipped accepts groundL` | an accepting run gives the layout, `Tier2`, and every trace's `PlainExeOutcome` against the linked source | `verifySoundShipped_tier12Core`'s proof at a general grounding predicate (mechanical), and the shape check accepting the linked program (`SrcShape.certOk`), which needs the unit's code inside the shape checker's fragment | R-3, R-5 |

What is **not** a hypothesis: the unit's model (`acceptedEnv_model`), the target's admission
(`ReadsClaim`, `HasModel` exactly as in `verifySoundShipped_sound`), the replay and back half (the
existing theorems, unchanged, once the route compiles naturals as cells: that is coverage work, not
an obligation of this statement, since a program the route cannot compile is simply not accepted).

`Tier3` (termination) is outside this statement; for big naturals it needs the unit's slow paths to
terminate, a separate obligation (`notes/route.md`, stage R-9).
-/

set_option autoImplicit false

namespace IxCC.Correct
namespace IxMPRoute

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain
open IxCC.Src (Value CId)
open IxCC.Sem (Obs)
open IxCC.Grounding (KEnv KExpr)

universe u

/-! ## The unit and its contract -/

/-- **The library unit as the verifier holds it** after its own checks: IxCK's acceptance of the
unit's environment (run by the verifier on the unit's bytes; an `Accepted` carries the kernel's
proof of acceptance), the unit's source program, and the entry implementing each covered `Nat`
primitive. -/
structure NatUnit where
  acc : Src.KernelFront.Accepted
  src : Src.Program
  entry : Src.PrimOp → Option CId

/-- The source value of a primitive's result in the unit's program: the literal of a `Nat`, the
unit's `Bool` constructor of a `Bool`. -/
def NatUnit.resultValue (U : NatUnit) : Src.PrimResult → Option Value
  | .nat n => some (.lit n)
  | .bool b =>
    (if b then U.src.known.boolTrue else U.src.known.boolFalse).map fun c => .con c [] [] []

/-- **The unit's functional contract**, at the source evaluator, an equation between `Nat`
functions (no limb, cell or tag): on literal arguments where Lean's operation is defined, whatever
the entry returns is the value of Lean's operation (`Src.PrimOp.evalLits`, which is `Nat.add`,
`Nat.mul`, ... with `n / 0 = 0` and `n % 0 = n`). Partial correctness: an entry that does not
return asks nothing. -/
def NatUnit.Functional (U : NatUnit) : Prop :=
  ∀ (op : Src.PrimOp) (g : CId) (ns : List Nat) (res : Src.PrimResult) (k : Nat) (v : Value),
    U.entry op = some g → op.evalLits ns = some res →
    Src.run U.src k g (ns.map Value.lit) = .ok v → U.resultValue res = some v

/-- **The form the unit's contract takes on the grounded route**: in every model of the unit's
environment, over every set theory, the contract holds. Its conclusion does not mention `V`, but
it is only as strong as the existence of such a model: this is what restricts its use to
conclusions that are themselves quantified over set theories (`Tier1`'s `Agrees`). -/
def SpecInModels (U : NatUnit) : Prop :=
  ∀ (V : Type u) [Ix.Kernel.SetTheory V], Nonempty (Ix.Kernel.Model V U.acc.env) → U.Functional

/-- **O1: the unit check is sound** (`spec_of_check`, to be proved). `checkUnit` is the verifier's
check of the unit's bytes (IxCK's acceptance, the unit's grounding, the stored layer-1 equations,
the entry table); every unit it accepts meets its contract in every model. A property of a checker
the verifier runs, not of the library. -/
def CheckUnitSound (checkUnit : ByteArray → Option NatUnit) : Prop :=
  ∀ bytes U, checkUnit bytes = some U → SpecInModels.{u} U

/-! ## Agreement given the unit's contract -/

/-- `Agrees`, with a premise `P` inserted under the set theory: in every model over every set
theory **in which `P` holds**, the target applied to the arguments and the answer denote the same
set. With `P` the unit's contract, this is what the linked program's grounding gives. -/
def AgreesGiven (P : Prop) (claim : Claim) (r : EnvReading) (xs : List Nat) (answer : Answer) :
    Prop :=
  ∃ target out, r.keyAt claim.target = some target ∧
    answerTerm claim.abi r.keyAt answer = some out ∧
    ∀ (V : Type u) [Ix.Kernel.SetTheory V], P →
      ∀ (M : Ix.Kernel.Model V r.kenv) (φ : Ix.Kernel.LevelParam → Nat)
        (ρ : Ix.Kernel.BVarIdx → V),
        ∃ X, Ix.Kernel.Denotes M.cval r.kenv φ ρ
            (Ix.Kernel.Expr.mkAppN (Ix.Kernel.Expr.const target []) (argTerms claim.abi.params xs)) X ∧
          Ix.Kernel.Denotes M.cval r.kenv φ ρ out X

/-- **The threading (R0 step 1), proved.** Agreement given the unit's contract is agreement, once
the unit check is sound: inside `Agrees`' set theory `V`, IxCK's acceptance of the unit's
environment gives a model of it in the same `V` (`acceptedEnv_model`, no hypothesis), and the
check's soundness gives the contract there. -/
theorem agrees_of_given {U : NatUnit} (hspec : SpecInModels.{u} U) {claim : Claim}
    {r : EnvReading} {xs : List Nat} {answer : Answer}
    (h : AgreesGiven.{u} U.Functional claim r xs answer) : Agrees.{u} claim r xs answer := by
  obtain ⟨target, out, hkey, hout, hden⟩ := h
  refine ⟨target, out, hkey, hout, ?_⟩
  intro V _ M φ ρ
  exact hden V (hspec V (acceptedEnv_model V U.acc)) M φ ρ

/-! ## What the linked grounding decision must give (O2) -/

/-- The grounding decision's type: as `verifySoundCore` calls it, on the replayed source program,
its relevance, annotation and root-0 view. -/
abbrev GroundPred : Type :=
  Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
    (Option Obs → Option (Option Obs)) → Bool

/-- **What an accepted linked grounding decision establishes** about a linked source: the target is
keyed; every observation the source returns at the root on an input of the claim's arity is the
observation of an answer that agrees with the target's meaning wherever the unit meets its
contract; and the rendering of such an answer is what the shell prints. (The last clause is what
`GroundOkR`'s `ResultOk` gives today, `render_eq_of_obsR`.) -/
structure LinkedGroundOk (claim : Claim) (r : EnvReading) (U : NatUnit) (src : Src.Program)
    (checked : Src.Relevance.Checked) (view : Nat → Option Obs → Option (Option Obs)) : Prop where
  key : r.keyAt claim.target ≠ none
  agrees : ∀ (ns : List Nat) (o : Obs), ns.length = claim.abi.arity →
    IxCC.Exe.Plain.srcPlainEval src checked view ns (some o) →
    ∃ answer, o = abiObs claim.abi answer ∧ AgreesGiven.{u} U.Functional claim r ns answer
  render : ∀ {result : ResultKind} {v : Nat} {xs : List Nat} {answer : Answer},
    PlainCallMatches result (.ok (some (IxCC.Exe.Plain.resultObs result v))) (.value v) →
    IxCC.Exe.Plain.resultObs result v = abiObs claim.abi answer → Agrees.{u} claim r xs answer →
    claim.abi.render answer = renderPlain result v ∧ (renderPlain result v).length < 2 ^ 63

/-- **O2: the linked grounding decision is sound** (to be proved for the implemented `groundL`:
today's `groundOkB` with one firing rule for a linked primitive, `F-link`, whose soundness premise
is `NatUnit.Functional`). -/
def LinkedGroundSound (claim : Claim) (r : EnvReading) (U : NatUnit) (groundL : GroundPred) :
    Prop :=
  ∀ (src : Src.Program) (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann)
    (view : Nat → Option Obs → Option (Option Obs)),
    groundL src checked ann (view 0) = true → LinkedGroundOk.{u} claim r U src checked view

/-! ## What the linked replay must give (O3) -/

/-- **O3: the linked replay is sound** (to be proved by running `verifySoundShipped_tier12Core`'s
proof at a general grounding predicate, with the shape check on the linked program): an accepting
run gives the replayed linked source on which `groundL` ran, the layout, `Tier2`, and, for every
finite trace of the shipped file, `PlainExeOutcome` against that source with no escape. -/
def LinkedReplaySound (claim : Claim) (shipped : ByteArray) (accepts : Prop)
    (groundL : GroundPred) : Prop :=
  accepts →
    ∃ (src : Src.Program) (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann)
      (view : Nat → Option Obs → Option (Option Obs)),
      groundL src checked ann (view 0) = true ∧ LayoutIs claim shipped ∧ Tier2 claim shipped ∧
      ∀ args, ArgsOk args → ∀ s₀, LoadedFile shipped args s₀ → ∀ σ, FileTrace shipped s₀ σ →
        ∃ (result : ResultKind) (D : Nat),
          IxCC.Exe.Plain.PlainExeOutcome (IxCC.Exe.Plain.srcPlainEval src checked view)
            (fun _ => False) claim.abi.arity result D args σ

/-! ## The linked verifier -/

/-- **The verifier `ixcc verify-exe` is to run on a linked executable**: the shipped-file verifier
of today (`verifySoundShippedCore`: trailer, replay, rebuild, byte equality, shape check) on the
linked source program `PL`, with the linked grounding decision `groundL`. The unit check and the
link that make `PL` are the verifier's too; their outputs enter `verifyLinked_sound` through O1 and
O2. -/
def verifyLinked (claim : Claim) (core payload shipped : ByteArray) (cfg : Recheck.Config)
    (PL : Src.Program) (cert : ZeroOrRcRawCert) (sc : SrcShape.Cert) (groundL : GroundPred) :
    Option QualityMetrics :=
  verifySoundShippedCore claim.layout core payload shipped cfg PL cert sc groundL

/-! ## Composition -/

/-- **`Tier1`'s clauses on one trace**, from the linked source's outcome: the same argument as
`tier1Clauses_of_outcomeR`, with the agreement taken through the unit's contract in each model
(`agrees_of_given`). -/
theorem tier1Clauses_linked {claim : Claim} {r : EnvReading} {U : NatUnit} {src : Src.Program}
    {checked : Src.Relevance.Checked} {view : Nat → Option Obs → Option (Option Obs)}
    (hG : LinkedGroundOk.{u} claim r U src checked view) (hspec : SpecInModels.{u} U)
    {result : ResultKind} {D : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : IxCC.Exe.Plain.PlainExeOutcome (IxCC.Exe.Plain.srcPlainEval src checked view)
      (fun _ => False) claim.abi.arity result D args σ) :
    (stdout σ = [] ∨
      ∃ xs answer, claim.abi.parse args = some xs ∧
        stdout σ <+: claim.abi.render answer ∧ Agrees.{u} claim r xs answer) ∧
    (exitStatus σ = some 0 →
      ∃ xs answer, claim.abi.parse args = some xs ∧
        stdout σ = claim.abi.render answer ∧ Agrees.{u} claim r xs answer) := by
  constructor
  · rcases stdout_of_outcome h with h0 | ⟨ns, v, ρ, hlen, hparse, hmatch, hsrc, rfl, hprint⟩
    · exact Or.inl h0
    · have hns : ns.length = claim.abi.arity := (parseArgsList_ok_length hparse).trans hlen
      obtain ⟨answer, hobs, hag⟩ := hG.agrees ns _ hns hsrc
      have hag' := agrees_of_given hspec hag
      refine Or.inr ⟨ns, answer, abi_parse_of_parseArgsList hlen hparse, ?_, hag'⟩
      have hout : stdout (started D ++ ρ) = stdout ρ := (written_append 1 (started D) ρ).trans rfl
      rw [hout]
      obtain ⟨hre, hl⟩ := hG.render hmatch hobs hag'
      rw [hre]
      exact stdout_printsResult hprint hl
  · intro hexit
    obtain ⟨ns, v, full, hlen, hparse, hmatch, hsrc, rfl, hw⟩ := exit_of_outcome h hexit
    have hns : ns.length = claim.abi.arity := (parseArgsList_ok_length hparse).trans hlen
    obtain ⟨answer, hobs, hag⟩ := hG.agrees ns _ hns hsrc
    have hag' := agrees_of_given hspec hag
    refine ⟨ns, answer, abi_parse_of_parseArgsList hlen hparse, ?_, hag'⟩
    have hout : stdout (started D ++ full) = stdout full :=
      (written_append 1 (started D) full).trans rfl
    rw [hout]
    obtain ⟨hre, hl⟩ := hG.render hmatch hobs hag'
    rw [hre]
    exact writeSeq_written_full hw hl

/-- **The residual theorem for `ixcc verify-exe` on a program with big naturals.** If the
verifier's unit check accepts the unit's bytes, the linked verifier accepts the shipped file, and
`r` reads the committed environment with a model (exactly the premises of
`verifySoundShipped_sound`), then the environment is admitted and the shipped file satisfies
`Tier1`, `Tier2` and `LayoutIs`. No `isBigNat` premise and no premise about the library's code;
the three open obligations O1, O2, O3 are the soundness of the checks the verifier runs. When all
three are theorems, this becomes `verifyLinked_sound` with no hypothesis beyond those of
`verifySoundShipped_sound`, and only then is it merged (invariant I6). -/
theorem verifyLinked_sound
    {checkUnit : ByteArray → Option NatUnit} {groundL : GroundPred}
    {claim : Claim} {envBytes unitBytes core payload shipped : ByteArray} {r : EnvReading}
    {cfg : Recheck.Config} {PL : Src.Program} {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {m : QualityMetrics} {U : NatUnit}
    -- O1, open: `spec_of_check` (notes/route.md, stage R-4).
    (O1 : CheckUnitSound.{u} checkUnit)
    -- O2, open: the linked grounding decision with the `F-link` rule (stage R-5).
    (O2 : LinkedGroundSound.{u} claim r U groundL)
    -- O3, open: the replay of a linked source (stages R-3 and R-5).
    (O3 : LinkedReplaySound claim shipped
      (verifyLinked claim core payload shipped cfg PL cert sc groundL = some m) groundL)
    -- The verifier's own runs: the unit check, then the linked verifier.
    (hunit : checkUnit unitBytes = some U)
    (h : verifyLinked claim core payload shipped cfg PL cert sc groundL = some m)
    -- The admission premises, as in `verifySoundShipped_sound`.
    (hread : ReadsClaim claim envBytes r) (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1.{u} claim envBytes shipped ∧
    Tier2 claim shipped ∧
    LayoutIs claim shipped := by
  have hspec : SpecInModels.{u} U := O1 unitBytes U hunit
  obtain ⟨src, checked, ann, view, hground, hlay, htier2, hout⟩ := O3 h
  have hG : LinkedGroundOk.{u} claim r U src checked view := O2 src checked ann view hground
  obtain ⟨env, hdec, hroot, hrole, hre⟩ := hread
  have hadmits : Admits.{u} claim envBytes r := ⟨env, hdec, hroot, hrole, hre, hmodel, hG.key⟩
  refine ⟨hadmits, ⟨r, hadmits, ?_⟩, htier2, hlay⟩
  intro args hargs s₀ hload σ hσ
  obtain ⟨result, D, ho⟩ := hout args hargs s₀ hload σ hσ
  exact tier1Clauses_linked hG hspec ho

end IxMPRoute
end IxCC.Correct

/-! ## Axiom fences -/

/-- info: 'IxCC.Correct.IxMPRoute.agrees_of_given' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.IxMPRoute.agrees_of_given

/-- info: 'IxCC.Correct.IxMPRoute.tier1Clauses_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.IxMPRoute.tier1Clauses_linked

/-- info: 'IxCC.Correct.IxMPRoute.verifyLinked_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.IxMPRoute.verifyLinked_sound
