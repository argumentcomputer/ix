import IxCCAiur.Backward
import IxCCAiur.FirPassCompose
import IxCC.Recheck.Proof.RunFir
import IxCC.Recheck.Proof.StructuredFront
import IxCC.Recheck.Proof.FrontSound

/-! # From an accepted Aiur run to the source evaluator

The lowering's backward simulation (`Backward.entry_backward_sound`) ends at
`Fir.run` on the Fir program that was lowered. Here that program is the one
the compiler's front half makes (`Recheck.runFir`), and the simulation is
composed with the front half's refinement (`Recheck.front_fir`: erasure, the
middle end with the closures step, `Fir.lower`).

**What the composition says, and what it does not.** Every pass above Fir is
proved as a refinement that asks nothing of a stuck source
(`Sem.Behaviour.Refines.stuck`), and the middle end's proofs use that clause
(a dead projection or primitive is dropped because its value is "stuck or a
value"). So a value the lowered program returns is a value SrcEval returns
with the same observation, **or SrcEval is stuck on that input**
(`entry_source_backward`, `circuit_source_backward_goldilocks`). The second
disjunct is not discharged here. It goes away for an input on which the
source is stuck at no clock (`NeverStuck`, `entry_source_sound`,
`circuit_source_sound_goldilocks`): that is source progress at safety
strength, per input, on the unviewed source. Termination of the source is not
a premise (the accepted run supplies it), and neither is trap-freedom (every
pass keeps a trap, and the lowered trap has no derivation,
`Backward.trap_no_derivation`).

**Hypotheses.** `Backward.LoweredWorld` (that the prepared
Aiur source holds the lowered functions and the `UInt64` library's contracts)
is taken as a hypothesis here, as in `Backward`; `IxCCAiur.Claim` replaces it
by the Boolean `World.checkWorld` on the prepared source.
`FrontFir.Covered` restricts the input to the root's declared parameter count
(or to a program the closures step left unchanged), as every theorem about
the front half does.

**What is related.** The Aiur result `r` on heap `h'` represents a Fir value
`w` (`Backward.VR`), and `w` has the source value's observation
(`Sem.Lang.ObsEq`). No statement here reads `w` off the public output of a
proof; `IxCCAiur.Claim` does, for `Nat` and enumeration results. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Compose

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Gadgets IxCC.AiurBackend.Backward

/-! ## Fir runs as runs of the language -/

/-- A run of export `i` on exactly its parameters, as `Fir.run` states it, is
the run of the language `Fir.lower`'s refinement is about (`Fir.firRun`). -/
theorem lang_run_of_run {Q : Fir.Program} {i : Nat} {g : Fir.FunId}
    (hexp : Q.exports[i]? = some g) {ns : List Nat} {k : Nat} {w : Fir.Val}
    (hrun : Fir.run Q k g (ns.map fun n => .lit (.nat n)) = .ok w) :
    Sem.Lang.run Q (i, ns) k = .ok w := by
  have hcall := hrun
  rw [Fir.run_eq, Fir.evalCall_eq] at hcall
  cases hfd : Q.fun? g with
  | none => simp [hfd, Sem.Result.ofOption, Sem.Result.bind] at hcall
  | some fd =>
    simp only [hfd, Sem.Result.ofOption, Sem.Result.bind_ok] at hcall
    have hlen : ns.length = fd.params.length := by
      by_cases hl : ns.length = fd.params.length
      · exact hl
      · simp [Fir.callFun, hl] at hcall
    rw [Fir.lang_run]
    unfold Fir.firRun
    simp only [hexp, hfd]
    rw [Sem.entryRun_exact hlen k]
    exact hrun

/-! ## Source progress on one input -/

/-- **The source is stuck at no clock on input `i`.** The shape of the
source-progress lane's `NeverStuck` (`IxCC.Correct.NeverStuck`, safety
strength), stated on the checked source itself rather than on the source
viewed at the native roots' readback types: a viewed run is stuck where this
one is, or where the view rejects its result, so that predicate implies this
one. It is a hypothesis here; no instance is proved in this package. -/
def NeverStuck (s : CheckedProgram) (i : Nat × List Nat) : Prop :=
  ∀ k, Sem.Lang.run s i k ≠ .stuck

/-! ## From a Fir value to the source -/

/-- **A value of the front half's Fir program, read at the source.** On a
covered input, a value `Fir.run` returns for an export is the observation of a
value SrcEval returns for the root, or SrcEval is stuck. -/
theorem source_of_fir_run {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {ns : List Nat} {k : Nat} {w : Fir.Val}
    (hrun : Fir.run f.fir k g (ns.map fun n => .lit (.nat n)) = .ok w)
    (hcov : f.Covered c (i, ns)) :
    (∃ k' v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k' = .ok v ∧
        Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program) v w) ∨
      ∃ k', Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k' = .stuck :=
  (Recheck.front_fir hf).backward hcov (lang_run_of_run hexp hrun)

/-- `source_of_fir_run` where the source is stuck at no clock: the value is
the source's. -/
theorem source_of_fir_run_of_neverStuck {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {ns : List Nat} {k : Nat} {w : Fir.Val}
    (hrun : Fir.run f.fir k g (ns.map fun n => .lit (.nat n)) = .ok w)
    (hcov : f.Covered c (i, ns)) (hp : NeverStuck ⟨f.src, f.checked⟩ (i, ns)) :
    ∃ k' v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k' = .ok v ∧
      Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program) v w := by
  rcases source_of_fir_run hf hexp hrun hcov with h | ⟨k', hk'⟩
  · exact h
  · exact absurd hk' (hp k')

section Entry

variable {F : Type} [Field F] [DecidableEq F]

/-- **An accepted run of a lowered entry, read at the source (with the
stuck-source disjunct).** For the Fir program the front half makes
(`Recheck.runFir`), every derivation of the lowered entry `Prog::main<i>` on
field arguments decodes them as `Nat`s below `2^56`, and its result represents
a Fir value `w` that, on a covered input, is the observation of a value
SrcEval returns for root `i` on those `Nat`s, **or SrcEval is stuck on them**. -/
theorem entry_source_backward {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} {world : World F}
    (fc : FieldCompatible F) (lw : LoweredWorld f.fir prog world)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (qualified (entryName i)) args [] r h') :
    ∃ (ns : List Nat) (w : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      VR f.fir objQName bytesQName h' w r ∧
      (f.Covered c (i, ns) →
        (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k = .ok v ∧
            Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program) v w) ∨
          ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k = .stuck) := by
  obtain ⟨ns, k, w, hns, hargs, hrun, hvr⟩ := entry_backward_sound fc lw hexp ev
  exact ⟨ns, w, hns, hargs, hvr, fun hcov => source_of_fir_run hf hexp hrun hcov⟩

/-- **An accepted run of a lowered entry, read at the source, under source
progress on its input.** As `entry_source_backward`, where the source is stuck
at no clock on the decoded input: the result represents the observation of the
value SrcEval returns. -/
theorem entry_source_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} {world : World F}
    (fc : FieldCompatible F) (lw : LoweredWorld f.fir prog world)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (qualified (entryName i)) args [] r h')
    (hp : ∀ ns : List Nat, args = ns.map (fun n => .field (n : F)) →
      NeverStuck ⟨f.src, f.checked⟩ (i, ns)) :
    ∃ (ns : List Nat) (w : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      VR f.fir objQName bytesQName h' w r ∧
      (f.Covered c (i, ns) →
        ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k = .ok v ∧
          Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program) v w) := by
  obtain ⟨ns, k, w, hns, hargs, hrun, hvr⟩ := entry_backward_sound fc lw hexp ev
  exact ⟨ns, w, hns, hargs, hvr, fun hcov =>
    source_of_fir_run_of_neverStuck hf hexp hrun hcov (hp ns hargs)⟩

end Entry

/-! ## From accepted circuit rows (Goldilocks) -/

/-- **Accepted circuit rows, read at the source (with the stuck-source
disjunct).** `Backward.lowered_circuit_sound_goldilocks` for the Fir program
the front half makes, composed with `Recheck.front_fir`: rows the grouped,
activated memo checker accepts (at most `2^39`), over the certified depth pass
of the circuits compiled from the lowered module, for the entry `Prog::main<i>`,
decode the arguments as `Nat`s below `2^56` and give a Fir value `w` that the
Aiur result represents and that, on a covered input, is the observation of a
value SrcEval returns for root `i`, **or SrcEval is stuck on that input**. -/
theorem circuit_source_backward_goldilocks {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : LoweredWorld f.fir prog prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {g : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : f.fir.exports[i]? = some g)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F) (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (w : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      VR f.fir objQName bytesQName heap w value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      (f.Covered c (i, ns) →
        (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k = .ok v ∧
            Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program) v w) ∨
          ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k = .stuck) := by
  obtain ⟨value, heap, ns, k, w, hns, hargs, hrun, hvr, hrep⟩ :=
    lowered_circuit_sound_goldilocks prepared lw compiled physical certified bits plan activated
      selected hname hexp valid signed rooted outside bound checked arguments decoded
  exact ⟨value, heap, ns, w, hns, hargs, hvr, hrep,
    fun hcov => source_of_fir_run hf hexp hrun hcov⟩

/-- **Accepted circuit rows, read at the source, under source progress on the
input.** As `circuit_source_backward_goldilocks`, where the source is stuck at
no clock on the decoded input. -/
theorem circuit_source_sound_goldilocks {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : LoweredWorld f.fir prog prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {g : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : f.fir.exports[i]? = some g)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hp : ∀ ns : List Nat,
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) →
      NeverStuck ⟨f.src, f.checked⟩ (i, ns)) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F) (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (w : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      VR f.fir objQName bytesQName heap w value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      (f.Covered c (i, ns) →
        ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k = .ok v ∧
          Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program) v w) := by
  obtain ⟨value, heap, ns, k, w, hns, hargs, hrun, hvr, hrep⟩ :=
    lowered_circuit_sound_goldilocks prepared lw compiled physical certified bits plan activated
      selected hname hexp valid signed rooted outside bound checked arguments decoded
  exact ⟨value, heap, ns, w, hns, hargs, hvr, hrep, fun hcov =>
    source_of_fir_run_of_neverStuck hf hexp hrun hcov (hp ns hargs)⟩

/-! ## General end-to-end typed & structured composition through `FirPassCompose.FirChain` (`S3-8`)

Composes the full front half (`Recheck.front_fir`, `Recheck.front_fir_structured_backward`,
and `Recheck.runFir_backward_to_input` / `runFir_backward_to_input_nat`) with the certified
4-pass Fir optimization chain (`FirPassCompose.FirChain`) and the typed Goldilocks circuit
backend (`FirPassCompose.typed_circuit_sound_firChain_certified_bounded`,
`FirPassCompose.typed_backward_sound_firChain_bounded`):

* `typed_circuit_source_backward_firChain_goldilocks` / `typed_circuit_source_sound_firChain_goldilocks`:
  general end-to-end Goldilocks circuit soundness for any `Nat`-input Ix function `f` through
  `FirChain` (using `FirPassCompose.firChain_exports_getElem?` so only `f.fir.exports[i]? = some g`
  is required, with no redundant `hexp4`/`hexp0` premises).
* `typed_circuit_source_nat_sound_firChain_goldilocks`: specialization for any `Nat`-returning
  Ix function with unboxed `.field y` public output (`retR.isFieldNat = true`), collapsing
  `DeadFieldErase.ValRel` to exact `Sem.Lang.obs vSrc = some (.nat y.val)`.
* `typed_circuit_source_structured_backward_firChain_goldilocks` /
  `typed_circuit_source_structured_sound_firChain_goldilocks`: general end-to-end structured
  return soundness through `FirChain` under `DeadFieldErase.exportsDeadFree`
  (`FirPassCompose.evalCall_firChain_bwd_eq_of_deadFree` + `Recheck.front_fir_structured_backward`),
  preserving `Fir.obsV` and non-lossy `Recheck.StructuredOutRel` identically on arbitrary
  structured constructor returns.
* `typed_fun_source_structured_sound_firChain_bounded`: arbitrary structured-input AND
  structured-output soundness through `FirChain` for any `coreProgram` function.
* `typed_circuit_input_sound_firChain_goldilocks` /
  `typed_circuit_input_structured_sound_firChain_goldilocks`: pre-front input `Src.Program` `P`
  soundness via `IxCC.Recheck.Proof.FrontSound`. -/

section TypedFirChain

open IxCC.Fir.Shape (ShapeCert ValsOk)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.FirPassCompose

/-- `NeverStuck ⟨src, ch⟩ (i, ns)` implies `Src.run src k root (ns.map .lit) ≠ .stuck`
at every clock `k` whenever `src.roots[i]? = some (addr, root)`. -/
theorem src_run_ne_stuck_of_neverStuck {src : Src.Program} {ch : Src.Relevance.Checked}
    {i : Nat} {addr : Ixon.Address} {root : Src.CId}
    (hsrc : src.roots[i]? = some (addr, root)) {ns : List Nat}
    (hp : NeverStuck ⟨src, ch⟩ (i, ns)) (k : Nat) :
    Src.run src k root (ns.map Src.Value.lit) ≠ .stuck := by
  intro hSt
  have hLang : Sem.Lang.run (⟨src, ch⟩ : CheckedProgram) (i, ns) k = .stuck := by
    show (match src.roots[i]? with
      | some (_, c) => (Src.run src k c (ns.map Src.Value.lit)).map fun v =>
          (Lam.Erase.Input.ofProgram src ch, v)
      | none => .stuck) = .stuck
    rw [hsrc]
    dsimp only
    rw [hSt]
    rfl
  exact hp k hLang

/-- Composing `FirPassCompose.evalCall_firChain` with `Recheck.front_fir` (`source_of_fir_run`)
for any `FirChain` output program `P4` at clock `k ≤ minFuel`. -/
theorem source_of_firChain_run {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    (hplan : fuelPlan.get? g = none)
    {ns : List Nat} {k : Nat} (hk : k ≤ minFuel) {w : Fir.Val}
    (hrun : Fir.run P4 k g (ns.map fun n => .lit (.nat n)) = .ok w)
    (hcov : f.Covered c (i, ns)) :
    ∃ v0, Fir.run f.fir k g (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead w v0 ∧
      ((∃ k' v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k' = .ok v ∧
          Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program) v v0) ∨
        ∃ k', Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k' = .stuck) := by
  have heval4 : Fir.evalCall P4 k g (ns.map fun n => .lit (.nat n)) = .ok w := by
    rwa [Fir.run_eq] at hrun
  obtain ⟨v0, h0, hrel⟩ :=
    evalCall_firChain hc hk hplan (List.mem_of_getElem? hexp) heval4
  have hrun0 : Fir.run f.fir k g (ns.map fun n => .lit (.nat n)) = .ok v0 := by
    rw [Fir.run_eq]; exact h0
  exact ⟨v0, hrun0, hrel, source_of_fir_run hf hexp hrun0 hcov⟩

/-- `source_of_firChain_run` under `NeverStuck`. -/
theorem source_of_firChain_run_of_neverStuck {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    (hplan : fuelPlan.get? g = none)
    {ns : List Nat} {k : Nat} (hk : k ≤ minFuel) {w : Fir.Val}
    (hrun : Fir.run P4 k g (ns.map fun n => .lit (.nat n)) = .ok w)
    (hcov : f.Covered c (i, ns)) (hp : NeverStuck ⟨f.src, f.checked⟩ (i, ns)) :
    ∃ v0, Fir.run f.fir k g (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead w v0 ∧
      ∃ k' v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k' = .ok v ∧
        Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program) v v0 := by
  obtain ⟨v0, hrun0, hrel, hdisj⟩ := source_of_firChain_run hf hc hexp hplan hk hrun hcov
  rcases hdisj with hok | ⟨k', hst⟩
  · exact ⟨v0, hrun0, hrel, hok⟩
  · exact absurd hst (hp k')

/-- **Structured backward composition through `FirChain` (`Fir` → `Src`)** for arbitrary
structured inputs `srcArgs`/`firArgs` and arbitrary structured returns `w`, under
`DeadFieldErase.exportsDeadFree`. -/
theorem structured_source_of_firChain_run {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    (hplan : fuelPlan.get? g = none)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : Recheck.StructuredArgs f srcArgs firArgs)
    (hnd : DeadFieldErase.NoDeadFieldsList isDead firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {k : Nat} (hk : k ≤ minFuel) {w : Fir.Val}
    (hrun : Fir.run P4 k g firArgs = .ok w) :
    Fir.run f.fir k g firArgs = .ok w ∧
      ((∃ k' v, Src.run f.src k' root srcArgs = .ok v ∧ f.srcObs v = Fir.obsV w) ∨
        ∃ k', Src.run f.src k' root srcArgs = .stuck) := by
  have heval4 : Fir.evalCall P4 k g firArgs = .ok w := by rwa [Fir.run_eq] at hrun
  have h0 : Fir.evalCall f.fir k g firArgs = .ok w :=
    evalCall_firChain_bwd_eq_of_deadFree hc hdf hk hplan (List.mem_of_getElem? hexp) hnd heval4
  have hrun0 : Fir.run f.fir k g firArgs = .ok w := by rw [Fir.run_eq]; exact h0
  exact ⟨hrun0, Recheck.front_fir_structured_backward hf hsrc hexp hargs hcov hrun0⟩

/-- Escape-free, non-lossy structured backward composition through `FirChain` (`Fir` → `Src`)
for arbitrary structured inputs and outputs. -/
theorem structured_source_of_firChain_run_rel_safe {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    (hplan : fuelPlan.get? g = none)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : Recheck.StructuredArgs f srcArgs firArgs)
    (hnd : DeadFieldErase.NoDeadFieldsList isDead firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {k : Nat} (hk : k ≤ minFuel) {w : Fir.Val}
    (hrun : Fir.run P4 k g firArgs = .ok w)
    (hns : ∀ k', Src.run f.src k' root srcArgs ≠ .stuck) :
    Fir.run f.fir k g firArgs = .ok w ∧
      ∃ k' v, Src.run f.src k' root srcArgs = .ok v ∧
        Recheck.StructuredOutRel f v w ∧ f.srcObs v = Fir.obsV w := by
  have heval4 : Fir.evalCall P4 k g firArgs = .ok w := by rwa [Fir.run_eq] at hrun
  have h0 : Fir.evalCall f.fir k g firArgs = .ok w :=
    evalCall_firChain_bwd_eq_of_deadFree hc hdf hk hplan (List.mem_of_getElem? hexp) hnd heval4
  have hrun0 : Fir.run f.fir k g firArgs = .ok w := by rw [Fir.run_eq]; exact h0
  exact ⟨hrun0, Recheck.front_fir_structured_backward_rel_safe hf hsrc hexp hargs hcov hrun0 hns⟩

/-- **General end-to-end Goldilocks circuit backward soundness through `FirChain` (`S3-8` #1,
with stuck-source disjunct):** composes `Recheck.front_fir` with
`FirPassCompose.typed_circuit_sound_firChain_certified_bounded` for any `Nat`-input Ix
function `f`, using `FirPassCompose.firChain_exports_getElem?` so only `f.fir.exports[i]? = some g`
is needed. -/
theorem typed_circuit_source_backward_firChain_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hf : Recheck.runFir cfg P c = .ok f)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified dcfg physical.system)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {g : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : f.fir.exports[i]? = some g)
    (hplan : fuelPlan.get? g = none)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)} {B : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : ∀ H : Heap Aiur.Library.U32.Goldilocks.F, PtrEqClockBudget P4 cert sched H (some B))
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) ∧
      TVR P4 cert (scanFeatures P4) heap (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      (f.Covered c (i, ns) →
        (∃ kSrc vSrc, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) kSrc = .ok vSrc ∧
            Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program) vSrc v0) ∨
          ∃ kSrc, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) kSrc = .stuck) := by
  obtain ⟨value, heap, ns, k, v, v0, hns, hargs, _, _, hrepGet, htvr, hrep, h0, hrel, _, _⟩ :=
    typed_circuit_sound_firChain_certified_bounded_of_exp0 hc fieldCompatible64_goldilocks
      prepared lw hnc compiled physical certified groupPlan activated selected hname hexp hplan
      valid signed rooted outside hrows (Aiur.Optimized.Depth.goldilocks_bound bits) checked
      arguments decoded hbud hfuel
  have hrun0 : Fir.run f.fir k g (ns.map fun n => .lit (.nat n)) = .ok v0 := by
    rw [Fir.run_eq]; exact h0
  exact ⟨value, heap, ns, v, v0, hns, hargs, hrepGet, htvr, hrep, hrel,
    fun hcov => source_of_fir_run hf hexp hrun0 hcov⟩

/-- **General end-to-end Goldilocks circuit soundness through `FirChain` under `NeverStuck`
(`S3-8` #1):** composes `Recheck.front_fir`, `FirPassCompose.typed_circuit_sound_firChain_certified_bounded`,
and `NeverStuck` (discharged by `Progress.neverStuck_of_checkShape`) for ANY Ix function `f`. -/
theorem typed_circuit_source_sound_firChain_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hf : Recheck.runFir cfg P c = .ok f)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified dcfg physical.system)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {g : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : f.fir.exports[i]? = some g)
    (hplan : fuelPlan.get? g = none)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)} {B : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : ∀ H : Heap Aiur.Library.U32.Goldilocks.F, PtrEqClockBudget P4 cert sched H (some B))
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel)
    (hp : ∀ ns : List Nat,
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) →
      NeverStuck ⟨f.src, f.checked⟩ (i, ns)) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) ∧
      TVR P4 cert (scanFeatures P4) heap (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      (f.Covered c (i, ns) →
        ∃ kSrc vSrc, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) kSrc = .ok vSrc ∧
          Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program) vSrc v0) := by
  obtain ⟨value, heap, ns, v, v0, hns, hargs, hrepGet, htvr, hrep, hrel, hdisj⟩ :=
    typed_circuit_source_backward_firChain_goldilocks hf hc prepared lw hnc compiled physical
      certified bits groupPlan activated selected hname hexp hplan valid signed rooted outside
      hrows checked arguments decoded hbud hfuel
  refine ⟨value, heap, ns, v, v0, hns, hargs, hrepGet, htvr, hrep, hrel, fun hcov => ?_⟩
  rcases hdisj hcov with hok | ⟨kSt, hst⟩
  · exact hok
  · exact absurd hst (hp ns hargs kSt)

/-- `ptrEq`-free (`B = 0`) specialization of `typed_circuit_source_sound_firChain_goldilocks`. -/
theorem typed_circuit_source_sound_firChain_noPtrEq_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hf : Recheck.runFir cfg P c = .ok f)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (hwraps : (discoverPtrEqPlan P4 cert (scanFeatures P4) sched).wraps = [])
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified dcfg physical.system)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {g : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : f.fir.exports[i]? = some g)
    (hplan : fuelPlan.get? g = none)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ≤ minFuel)
    (hp : ∀ ns : List Nat,
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) →
      NeverStuck ⟨f.src, f.checked⟩ (i, ns)) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) ∧
      TVR P4 cert (scanFeatures P4) heap (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      (f.Covered c (i, ns) →
        ∃ kSrc vSrc, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) kSrc = .ok vSrc ∧
          Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program) vSrc v0) :=
  typed_circuit_source_sound_firChain_goldilocks hf hc prepared lw hnc compiled physical
    certified bits groupPlan activated selected hname hexp hplan valid signed rooted outside
    hrows checked arguments decoded (fun H => ptrEqClockBudget_of_wraps_nil H hwraps)
    (by omega) hp

/-- **Exact `Nat`-return end-to-end Goldilocks circuit soundness through `FirChain` (`S3-8` #1):**
for ANY `Nat`-returning Ix function whose unboxed public circuit output is `.field y`
(`retR.isFieldNat = true`), collapses `DeadFieldErase.ValRel` to exact
`Sem.Lang.obs vSrc = some (.nat y.val)` with `y.val < natLimit`. -/
theorem typed_circuit_source_nat_sound_firChain_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hf : Recheck.runFir cfg P c = .ok f)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified dcfg physical.system)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {g : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : f.fir.exports[i]? = some g)
    (hplan : fuelPlan.get? g = none)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {y : Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)} {B : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some (.field y))
    (hbud : ∀ H : Heap Aiur.Library.U32.Goldilocks.F, PtrEqClockBudget P4 cert sched H (some B))
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel)
    (hp : ∀ ns : List Nat,
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) →
      NeverStuck ⟨f.src, f.checked⟩ (i, ns)) :
    ∃ ns : List Nat,
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      y.val < natLimit ∧
      (f.Covered c (i, ns) →
        ∃ kSrc vSrc, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) kSrc = .ok vSrc ∧
          Sem.Lang.obs (S := CheckedProgram) vSrc = some (.nat y.val)) := by
  obtain ⟨value, heap, ns, v, v0, hns, hargs, hrepGet, htvr, hrep, hrel, hsrc⟩ :=
    typed_circuit_source_sound_firChain_goldilocks hf hc prepared lw hnc compiled physical
      certified bits groupPlan activated selected hname hexp hplan valid signed rooted outside
      hrows checked arguments decoded hbud hfuel hp
  have hretEq : repOf P4 cert (scanFeatures P4) (cert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  obtain ⟨n, _, hn, rfl, rfl⟩ := htvr.fieldNat_inv hfn
  cases hrep
  have hv0 : v0 = .lit (.nat n) := hrel.eq_of_lit
  subst hv0
  have hval : ((n : Aiur.Library.U32.Goldilocks.F)).val = n :=
    ZMod.val_cast_of_lt (Nat.lt_of_lt_of_le hn (by decide))
  refine ⟨ns, hns, hargs, by rw [hval]; exact hn, fun hcov => ?_⟩
  obtain ⟨kSrc, vSrc, hrun, hobs⟩ := hsrc hcov
  refine ⟨kSrc, vSrc, hrun, ?_⟩
  rw [hval]
  exact hobs.trans (by simp [Sem.Lang.obs, Fir.obsV])

/-- **General end-to-end structured-return Goldilocks circuit backward soundness through
`FirChain` (`S3-8` #1, with stuck-source disjunct):** composes
`FirPassCompose.typed_circuit_sound_firChain_certified_bounded`,
`FirPassCompose.evalCall_firChain_bwd_eq_of_deadFree`, and
`Recheck.front_fir_structured_backward` for ANY structured-returning Ix function `f`,
preserving `Fir.obsV` identically with no `ValRel` loss. -/
theorem typed_circuit_source_structured_backward_firChain_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hf : Recheck.runFir cfg P c = .ok f)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified dcfg physical.system)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {addr : Ixon.Address} {rootCId : Src.CId} {g : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hsrcRoot : f.src.roots[i]? = some (addr, rootCId))
    (hexp : f.fir.exports[i]? = some g)
    (hplan : fuelPlan.get? g = none)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)} {B : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : ∀ H : Heap Aiur.Library.U32.Goldilocks.F, PtrEqClockBudget P4 cert sched H (some B))
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) ∧
      TVR P4 cert (scanFeatures P4) heap (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      Fir.run f.fir k g (ns.map fun n => .lit (.nat n)) = .ok v ∧
      (f.CoveredFO cfg c i ns.length →
        (∃ kSrc vSrc, Src.run f.src kSrc rootCId (ns.map Src.Value.lit) = .ok vSrc ∧
            f.srcObs vSrc = Fir.obsV v) ∨
          ∃ kSrc, Src.run f.src kSrc rootCId (ns.map Src.Value.lit) = .stuck) := by
  obtain ⟨value, heap, ns, k, v, _, hns, hargs, hk, hrun4, hrepGet, htvr, hrep, _, _, _, _⟩ :=
    typed_circuit_sound_firChain_certified_bounded_of_exp0 hc fieldCompatible64_goldilocks
      prepared lw hnc compiled physical certified groupPlan activated selected hname hexp hplan
      valid signed rooted outside hrows (Aiur.Optimized.Depth.goldilocks_bound bits) checked
      arguments decoded hbud hfuel
  have hkMin : k ≤ minFuel := Nat.le_trans hk hfuel
  have heval4 : Fir.evalCall P4 k g (ns.map fun n => .lit (.nat n)) = .ok v := by
    rwa [Fir.run_eq] at hrun4
  have h0 : Fir.evalCall f.fir k g (ns.map fun n => .lit (.nat n)) = .ok v :=
    evalCall_firChain_bwd_eq_of_deadFree hc hdf hkMin hplan (List.mem_of_getElem? hexp)
      (DeadFieldErase.noDeadFieldsList_litArgs isDead ns) heval4
  have hrun0 : Fir.run f.fir k g (ns.map fun n => .lit (.nat n)) = .ok v := by
    rw [Fir.run_eq]; exact h0
  refine ⟨value, heap, ns, k, v, hns, hargs, hrepGet, htvr, hrep, hrun0, fun hcov => ?_⟩
  have hcovLen : f.CoveredFO cfg c i (ns.map fun n => Fir.Val.lit (.nat n)).length := by
    simpa only [List.length_map] using hcov
  exact Recheck.front_fir_structured_backward hf hsrcRoot hexp
    (Recheck.StructuredArgs.ofNats f ns) hcovLen hrun0

/-- **General end-to-end structured-return Goldilocks circuit soundness through `FirChain`
under `NeverStuck` (`S3-8` #1):** composes
`FirPassCompose.typed_circuit_sound_firChain_certified_bounded`,
`FirPassCompose.evalCall_firChain_bwd_eq_of_deadFree`, and
`Recheck.front_fir_structured_backward_rel_safe` for ANY structured-returning Ix function `f`,
producing BOTH exact `f.srcObs vSrc = Fir.obsV v` AND non-lossy `Recheck.StructuredOutRel f vSrc v`. -/
theorem typed_circuit_source_structured_sound_firChain_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hf : Recheck.runFir cfg P c = .ok f)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified dcfg physical.system)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {addr : Ixon.Address} {rootCId : Src.CId} {g : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hsrcRoot : f.src.roots[i]? = some (addr, rootCId))
    (hexp : f.fir.exports[i]? = some g)
    (hplan : fuelPlan.get? g = none)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)} {B : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : ∀ H : Heap Aiur.Library.U32.Goldilocks.F, PtrEqClockBudget P4 cert sched H (some B))
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel)
    (hp : ∀ ns : List Nat,
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) →
      NeverStuck ⟨f.src, f.checked⟩ (i, ns)) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) ∧
      TVR P4 cert (scanFeatures P4) heap (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      Fir.run f.fir k g (ns.map fun n => .lit (.nat n)) = .ok v ∧
      (f.CoveredFO cfg c i ns.length →
        ∃ kSrc vSrc, Src.run f.src kSrc rootCId (ns.map Src.Value.lit) = .ok vSrc ∧
          Recheck.StructuredOutRel f vSrc v ∧ f.srcObs vSrc = Fir.obsV v) := by
  obtain ⟨value, heap, ns, k, v, _, hns, hargs, hk, hrun4, hrepGet, htvr, hrep, _, _, _, _⟩ :=
    typed_circuit_sound_firChain_certified_bounded_of_exp0 hc fieldCompatible64_goldilocks
      prepared lw hnc compiled physical certified groupPlan activated selected hname hexp hplan
      valid signed rooted outside hrows (Aiur.Optimized.Depth.goldilocks_bound bits) checked
      arguments decoded hbud hfuel
  have hkMin : k ≤ minFuel := Nat.le_trans hk hfuel
  have heval4 : Fir.evalCall P4 k g (ns.map fun n => .lit (.nat n)) = .ok v := by
    rwa [Fir.run_eq] at hrun4
  have h0 : Fir.evalCall f.fir k g (ns.map fun n => .lit (.nat n)) = .ok v :=
    evalCall_firChain_bwd_eq_of_deadFree hc hdf hkMin hplan (List.mem_of_getElem? hexp)
      (DeadFieldErase.noDeadFieldsList_litArgs isDead ns) heval4
  have hrun0 : Fir.run f.fir k g (ns.map fun n => .lit (.nat n)) = .ok v := by
    rw [Fir.run_eq]; exact h0
  refine ⟨value, heap, ns, k, v, hns, hargs, hrepGet, htvr, hrep, hrun0, fun hcov => ?_⟩
  have hcovLen : f.CoveredFO cfg c i (ns.map fun n => Fir.Val.lit (.nat n)).length := by
    simpa only [List.length_map] using hcov
  exact Recheck.front_fir_structured_backward_rel_safe hf hsrcRoot hexp
    (Recheck.StructuredArgs.ofNats f ns) hcovLen hrun0
    (src_run_ne_stuck_of_neverStuck hsrcRoot (hp ns hargs))

/-- `ptrEq`-free (`B = 0`) specialization of
`typed_circuit_source_structured_sound_firChain_goldilocks`. -/
theorem typed_circuit_source_structured_sound_firChain_noPtrEq_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hf : Recheck.runFir cfg P c = .ok f)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (hwraps : (discoverPtrEqPlan P4 cert (scanFeatures P4) sched).wraps = [])
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified dcfg physical.system)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {addr : Ixon.Address} {rootCId : Src.CId} {g : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hsrcRoot : f.src.roots[i]? = some (addr, rootCId))
    (hexp : f.fir.exports[i]? = some g)
    (hplan : fuelPlan.get? g = none)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ≤ minFuel)
    (hp : ∀ ns : List Nat,
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) →
      NeverStuck ⟨f.src, f.checked⟩ (i, ns)) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) ∧
      TVR P4 cert (scanFeatures P4) heap (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      Fir.run f.fir k g (ns.map fun n => .lit (.nat n)) = .ok v ∧
      (f.CoveredFO cfg c i ns.length →
        ∃ kSrc vSrc, Src.run f.src kSrc rootCId (ns.map Src.Value.lit) = .ok vSrc ∧
          Recheck.StructuredOutRel f vSrc v ∧ f.srcObs vSrc = Fir.obsV v) :=
  typed_circuit_source_structured_sound_firChain_goldilocks hf hc hdf prepared lw hnc compiled
    physical certified bits groupPlan activated selected hname hsrcRoot hexp hplan valid signed
    rooted outside hrows checked arguments decoded (fun H => ptrEqClockBudget_of_wraps_nil H hwraps)
    (by omega) hp

/-- **Arbitrary structured-input AND structured-output typed function soundness through
`FirChain` (`coreProgram`):** composes `TypedBackward.typed_backward_sound_bounded`,
`FirPassCompose.evalCall_firChain_bwd_eq_of_deadFree`, and
`Recheck.front_fir_structured_backward_rel_safe`. -/
theorem typed_fun_source_structured_sound_firChain_bounded
    {F : Type} [Field F] [DecidableEq F]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hf : Recheck.runFir cfg P c = .ok f)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P4 cert sched lp world)
    (hcore : coreProgram P4 cert = true)
    {idx : Nat} {addr : Ixon.Address} {rootCId : Src.CId} {g : Fir.FunId} {fd : Fir.Fun}
    (hsrcRoot : f.src.roots[idx]? = some (addr, rootCId))
    (hexp : f.fir.exports[idx]? = some g)
    (hfun : P4.fun? g = some fd) (hsz : g < P4.size)
    (hplan : fuelPlan.get? g = none)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val} {ws : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {d B : Nat}
    (hargs : Recheck.StructuredArgs f srcArgs firArgs)
    (hnd : DeadFieldErase.NoDeadFieldsList isDead firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    (hbud : PtrEqClockBudget P4 cert sched h' (some B))
    (htvrs : TVRs P4 cert (scanFeatures P4) h
      ((fd.params.map Prod.fst).map fun p => repOf P4 cert (scanFeatures P4) ((cert.fn g).var p))
      firArgs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn g).params firArgs)
    (evN : EvalFnN world d (qualified (funName g)) ws h r h')
    (hfuel : d + 1 + B ≤ minFuel)
    (hns : ∀ k', Src.run f.src k' rootCId srcArgs ≠ .stuck) :
    ∃ k v, k ≤ d + 1 + B ∧
      Fir.run f.fir k g firArgs = .ok v ∧
      TVR P4 cert (scanFeatures P4) h' (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) v r ∧
      ∃ kSrc vSrc, Src.run f.src kSrc rootCId srcArgs = .ok vSrc ∧
        Recheck.StructuredOutRel f vSrc v ∧ f.srcObs vSrc = Fir.obsV v := by
  obtain ⟨k, v, hk, hrun4, htvr⟩ :=
    typed_backward_sound_bounded fc lw hcore hfun hsz hbud htvrs hvsOk evN
  have hkMin : k ≤ minFuel := Nat.le_trans hk hfuel
  obtain ⟨hrun0, hsrc⟩ :=
    structured_source_of_firChain_run_rel_safe hf hc hdf hsrcRoot hexp hplan hargs hnd hcov
      hkMin hrun4 hns
  exact ⟨k, v, hk, hrun0, htvr, hsrc⟩

/-- **Pre-front input `Src.Program` `P` Goldilocks circuit soundness through `FirChain`:**
composes `typed_circuit_sound_firChain_certified_bounded_of_exp0` +
`FirPassCompose.evalCall_firChain_bwd_eq_of_deadFree` with
`Recheck.runFir_backward_to_input` (`IxCC.Recheck.Proof.FrontSound`), connecting accepted
circuit rows all the way back to the pre-front source program `P`. -/
theorem typed_circuit_input_structured_sound_firChain_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hf : Recheck.runFir cfg P c = .ok f)
    (hall : Recheck.AllRelTerms P) (hTbl : Recheck.FrontTableRefines cfg P c)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified dcfg physical.system)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {addr : Ixon.Address} {rootCId : Src.CId} {g : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hPRoot : P.roots[i]? = some (addr, rootCId))
    (hexp : f.fir.exports[i]? = some g)
    (hplan : fuelPlan.get? g = none)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)} {B : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : ∀ H : Heap Aiur.Library.U32.Goldilocks.F, PtrEqClockBudget P4 cert sched H (some B))
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) ∧
      TVR P4 cert (scanFeatures P4) heap (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      (f.CoveredFO cfg c i ns.length →
        Recheck.InstalledNotStuck cfg P c rootCId (ns.map Src.Value.lit) →
        ∀ {kP : Nat} {vP : Src.Value},
          Src.run P kP rootCId (ns.map Src.Value.lit) = .ok vP →
          Recheck.ObsPullback (Recheck.srcInputObs P f.checked vP) (Fir.obsV v)) := by
  obtain ⟨value, heap, ns, k, v, _, hns, hargs, hk, hrun4, hrepGet, htvr, hrep, _, _, _, _⟩ :=
    typed_circuit_sound_firChain_certified_bounded_of_exp0 hc fieldCompatible64_goldilocks
      prepared lw hnc compiled physical certified groupPlan activated selected hname hexp hplan
      valid signed rooted outside hrows (Aiur.Optimized.Depth.goldilocks_bound bits) checked
      arguments decoded hbud hfuel
  have hkMin : k ≤ minFuel := Nat.le_trans hk hfuel
  have heval4 : Fir.evalCall P4 k g (ns.map fun n => .lit (.nat n)) = .ok v := by
    rwa [Fir.run_eq] at hrun4
  have h0 : Fir.evalCall f.fir k g (ns.map fun n => .lit (.nat n)) = .ok v :=
    evalCall_firChain_bwd_eq_of_deadFree hc hdf hkMin hplan (List.mem_of_getElem? hexp)
      (DeadFieldErase.noDeadFieldsList_litArgs isDead ns) heval4
  have hrun0 : Fir.run f.fir k g (ns.map fun n => .lit (.nat n)) = .ok v := by
    rw [Fir.run_eq]; exact h0
  refine ⟨value, heap, ns, v, hns, hargs, hrepGet, htvr, hrep, fun hcov hIns kP vP hRunP => ?_⟩
  have hcovLen : f.CoveredFO cfg c i (ns.map fun n => Fir.Val.lit (.nat n)).length := by
    simpa only [List.length_map] using hcov
  exact Recheck.runFir_backward_to_input hf hall hTbl hPRoot hexp
    (Recheck.StructuredArgs.ofNats f ns) hcovLen hIns hRunP hrun0

/-! ### Discharging `FrontTableRefines` (`TableSemExtends`, empty resolve, validated table cert) -/

/-- Semantic table extension (`TableSemExtends t₁ t₂`): `t₂` preserves every `resolveOf` lookup
identically and extends `recKindOf` and `isOpaqueByValue` monotonically (`lazy`, `inline`, and
`guess` are not read by `Src.run`). -/
structure TableSemExtends (t₁ t₂ : Src.Table) : Prop where
  resolveEq : ∀ c, t₂.resolveOf c = t₁.resolveOf c
  recKindMono : ∀ r rk, t₁.recKindOf r = some rk → t₂.recKindOf r = some rk
  opaqueMono : ∀ c, t₁.isOpaqueByValue c = true → t₂.isOpaqueByValue c = true

private theorem result_bind_ok {α β : Type} {r : Sem.Result α} {f : α → Sem.Result β} {v : β}
    (h : r.bind f = .ok v) : ∃ x, r = .ok x ∧ f x = .ok v := by
  cases r with
  | ok x => exact ⟨x, rfl, h⟩
  | timeout | resource _ | trap | stuck => cases h

private theorem later_ok {α : Type} {k : Nat} {f : Nat → Sem.Result α} {v : α}
    (h : Sem.later k f = .ok v) : ∃ j, k = j + 1 ∧ f j = .ok v := by
  cases k with
  | zero => cases h
  | succ j => exact ⟨j, rfl, h⟩

private theorem decl?_withTable (P : Src.Program) (table : Src.Table) (c : Src.CId) :
    Src.Program.decl? { P with table } c = P.decl? c := rfl

private theorem isQuotCtor_withTable (P : Src.Program) (table : Src.Table) (c : Src.CId) :
    Src.Program.isQuotCtor { P with table } c = P.isQuotCtor c := rfl

private theorem ctorResult_withTable (P : Src.Program) (table : Src.Table)
    (c : Src.CId) (ls : Src.Levels) (ps : List Src.Slot) (fs : List Src.Value) :
    Src.ctorResult { P with table } c ls ps fs = Src.ctorResult P c ls ps fs := rfl

private theorem primValue_withTable (P : Src.Program) (table : Src.Table)
    (op : Src.PrimOp) (vs : List Src.Value) :
    Src.primValue { P with table } op vs = Src.primValue P op vs := rfl

private theorem wordValue_withTable (P : Src.Program) (table : Src.Table)
    (w : Src.Width) (op : Src.WordOp) (vs : List Src.Value) :
    Src.Program.wordValue { P with table } w op vs = P.wordValue w op vs := rfl

private theorem asList?_withTable (P : Src.Program) (table : Src.Table) :
    ∀ v : Src.Value, Src.Program.asList? { P with table } v = P.asList? v
  | .con _ _ [_] [_, tl] => by
    simp only [Src.Program.asList?, asList?_withTable P table tl]
  | .con _ _ [_] [] | .con _ _ [] _ | .con _ _ (_ :: _ :: _) _
  | .con _ _ [_] [_] | .con _ _ [_] (_ :: _ :: _ :: _)
  | .lit _ | .str _ | .clo .. | .pap .. | .irr .. => rfl

private theorem asArray?_withTable (P : Src.Program) (table : Src.Table) (v : Src.Value) :
    Src.Program.asArray? { P with table } v = P.asArray? v := by
  cases v with
  | con _ _ ps fs =>
    match ps, fs with
    | [_], [l] => simp only [Src.Program.asArray?, asList?_withTable P table l]
    | [], _ | _ :: _ :: _, _ | [_], [] | [_], _ :: _ :: _ => rfl
  | lit _ | str _ | clo _ _ _ _ _ | pap _ _ _ | irr _ _ _ => rfl

private theorem mkList?_withTable (P : Src.Program) (table : Src.Table) (sα : Src.Slot) :
    ∀ xs : List Src.Value, Src.Program.mkList? { P with table } sα xs = P.mkList? sα xs
  | [] => rfl
  | _ :: xs => by
    simp only [Src.Program.mkList?, mkList?_withTable P table sα xs]

private theorem mkArray?_withTable (P : Src.Program) (table : Src.Table)
    (sα : Src.Slot) (xs : List Src.Value) :
    Src.Program.mkArray? { P with table } sα xs = P.mkArray? sα xs := by
  simp only [Src.Program.mkArray?, mkList?_withTable P table sα xs]

private theorem strExpand?_withTable (P : Src.Program) (table : Src.Table) (s : String) :
    Src.Program.strExpand? { P with table } s = P.strExpand? s := by
  have hw : ∀ w n, Src.Program.mkWord? { P with table } w n = P.mkWord? w n := fun _ _ => rfl
  simp only [Src.Program.strExpand?, Src.Program.strBytes?, Src.Program.mkArray?, hw,
    mkList?_withTable]

private theorem selectRule_withTable (P : Src.Program) (table : Src.Table)
    (ind np : Src.CId) (major : Src.Value) :
    Src.Program.selectRule { P with table } ind np major = P.selectRule ind np major := by
  cases major with
  | str s => simp only [Src.Program.selectRule, strExpand?_withTable]; rfl
  | _ => rfl

private theorem arrayValue_withTable (P : Src.Program) (table : Src.Table)
    (op : Src.ArrayOp) (ls : Src.Levels) (sα : Src.Slot) (vs : List Src.Value) :
    Src.Program.arrayValue { P with table } op ls sα vs = P.arrayValue op ls sα vs := by
  unfold Src.Program.arrayValue
  split
  · have hw : Src.Program.mkWord? { P with table } = P.mkWord? := rfl
    have hu : Src.Program.asWord? { P with table } = P.asWord? := rfl
    have ha : Src.Program.asArray? { P with table } = P.asArray? :=
      funext (asArray?_withTable P table)
    have hm : Src.Program.mkArray? { P with table } = P.mkArray? :=
      funext fun sα => funext (mkArray?_withTable P table sα)
    unfold Src.Program.natRepValue
    rw [hw, hu, ha, hm]
  · split
    · rfl
    · split
      · simp only [asList?_withTable, mkArray?_withTable]
      · simp only [mkArray?_withTable]
      · simp only [asArray?_withTable]
      · simp only [asArray?_withTable, mkArray?_withTable]
      · simp only [asArray?_withTable, mkArray?_withTable]
      · simp only [asArray?_withTable, mkArray?_withTable]
      · simp only [asArray?_withTable]
      · simp only [asArray?_withTable, mkArray?_withTable]
      · simp only [asArray?_withTable]
      · rfl

private theorem limbValue_withTable (P : Src.Program) (table : Src.Table)
    (op : Src.LimbOp) (vs : List Src.Value) :
    Src.Program.limbValue { P with table } op vs = P.limbValue op vs := rfl

private theorem projectField_withTable (P : Src.Program) (table : Src.Table)
    (s i : Nat) (v : Src.Value) :
    Src.Program.projectField { P with table } s i v = P.projectField s i v := by
  cases v with
  | str t => simp only [Src.Program.projectField, strExpand?_withTable]; rfl
  | _ => rfl

private theorem headArity_of_resolveEq {P : Src.Program} {table : Src.Table}
    (hRes : ∀ c, table.resolveOf c = P.table.resolveOf c) (h : Src.Head) :
    Src.Program.headArity { P with table } h = P.headArity h := by
  cases h with
  | cases c =>
    unfold Src.Program.headArity
    show (match table.resolveOf c with
      | some (.case r) =>
        match Src.Program.decl? { P with table } r with
        | some (.recr _ _ _ np _ nmin ni _ _ _) => np + 1 + ni + 1 + nmin
        | _ => 0
      | _ => 0) = _
    rw [hRes c]
    rfl
  | _ => rfl

private structure TableOkAt (P : Src.Program) (table : Src.Table) (k : Nat) : Prop where
  eval : ∀ ls ρ t v, Src.eval P k ls ρ t = .ok v → Src.eval { P with table } k ls ρ t = .ok v
  apply : ∀ f s v, Src.apply P k f s = .ok v → Src.apply { P with table } k f s = .ok v
  applyAll : ∀ f ss v, Src.applyAll P k f ss = .ok v → Src.applyAll { P with table } k f ss = .ok v
  fire : ∀ h ls args v, Src.fire P k h ls args = .ok v → Src.fire { P with table } k h ls args = .ok v
  force : ∀ s v, Src.force P k s = .ok v → Src.force { P with table } k s = .ok v
  forceAll : ∀ ss vs, Src.forceAll P k ss = .ok vs → Src.forceAll { P with table } k ss = .ok vs
  evalConst : ∀ ls c v, Src.evalConst P k ls c = .ok v → Src.evalConst { P with table } k ls c = .ok v

private theorem tableOkAt_force {P : Src.Program} {table : Src.Table} {k : Nat}
    (ih : ∀ j < k, TableOkAt P table j) {s : Src.Slot} {v : Src.Value}
    (h : Src.force P k s = .ok v) : Src.force { P with table } k s = .ok v := by
  cases s with
  | val u =>
    rw [Src.force_val] at h ⊢
    exact h
  | name t ρ' ls' =>
    rw [Src.force_name] at h ⊢
    obtain ⟨j, rfl, hj⟩ := later_ok h
    exact (ih j (Nat.lt_succ_self j)).eval ls' ρ' t v hj

private theorem tableOkAt_forceAll {P : Src.Program} {table : Src.Table} {k : Nat}
    (ih : ∀ j < k, TableOkAt P table j) :
    ∀ {ss : List Src.Slot} {vs : List Src.Value},
      Src.forceAll P k ss = .ok vs → Src.forceAll { P with table } k ss = .ok vs
  | [], vs, h => by rw [Src.forceAll_nil] at h ⊢; exact h
  | s :: ss, vs, h => by
    rw [Src.forceAll_cons] at h ⊢
    obtain ⟨v, hv, hrest⟩ := result_bind_ok h
    obtain ⟨vs', hvs', hok⟩ := result_bind_ok hrest
    rw [tableOkAt_force ih hv, Sem.Result.bind, tableOkAt_forceAll ih hvs', Sem.Result.bind]
    exact hok

private theorem tableOkAt_recChosen {P : Src.Program} {table : Src.Table} {k : Nat}
    (hf : ∀ s v, Src.force P k s = .ok v → Src.force { P with table } k s = .ok v)
    (ls : Src.Levels) (kind : Src.RecKind) (ind np : Src.CId) (majorIdx : Nat)
    (indices args : List Src.Slot) {jf : Nat × List Src.Slot}
    (h : Src.recChosen P k ls kind ind np majorIdx indices args = .ok jf) :
    Src.recChosen { P with table } k ls kind ind np majorIdx indices args = .ok jf := by
  cases kind with
  | empty => cases h
  | subsingleton _ _ => exact h
  | ordinary =>
    unfold Src.recChosen at h ⊢
    obtain ⟨major, hmaj, hsel⟩ := result_bind_ok h
    rw [hf _ _ hmaj, Sem.Result.bind, selectRule_withTable]
    exact hsel

private theorem tableOkAt_fire {P : Src.Program} {table : Src.Table}
    (hExt : TableSemExtends P.table table) {k : Nat}
    (ih : ∀ j < k, TableOkAt P table j) (hd : Src.Head) (ls : Src.Levels)
    (args : List Src.Slot) {v : Src.Value}
    (h : Src.fire P k hd ls args = .ok v) :
    Src.fire { P with table } k hd ls args = .ok v := by
  cases hd with
  | ctor c =>
    rw [Src.fire_ctor] at h ⊢
    rw [decl?_withTable]
    cases hdecl : P.decl? c with
    | none => rw [hdecl] at h; cases h
    | some d =>
      rw [hdecl] at h
      cases d with
      | ctor _ _ _ _ np _ _ =>
        dsimp only at h ⊢
        obtain ⟨fs, hfs, hres⟩ := result_bind_ok h
        rw [tableOkAt_forceAll ih hfs, Sem.Result.bind, ctorResult_withTable]
        exact hres
      | defn _ _ _ _ _ | induct _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _ | quot _ _ _ | axio _ _ _
      | thm _ _ _ _ =>
        cases h
  | quotMk c =>
    rw [Src.fire_quotMk] at h ⊢
    match args with
    | [α, r, a] =>
      dsimp only at h ⊢
      obtain ⟨u, hu, hok⟩ := result_bind_ok h
      rw [tableOkAt_force ih hu]
      exact hok
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases h
  | quotLift c =>
    rw [Src.fire_quotLift] at h ⊢
    obtain ⟨j, rfl, hj⟩ := later_ok h
    dsimp only [Sem.later]
    match args with
    | [_, _, _, f, _, q] =>
      dsimp only at hj ⊢
      obtain ⟨qv, hqv, hrest⟩ := result_bind_ok hj
      rw [(ih j (Nat.lt_succ_self j)).force q qv hqv, Sem.Result.bind]
      match qv with
      | .con c' _ _ [a] =>
        dsimp only at hrest ⊢
        rw [isQuotCtor_withTable]
        cases hq : P.isQuotCtor c' with
        | false => rw [hq] at hrest; cases hrest
        | true =>
          rw [hq] at hrest
          obtain ⟨fv, hfv, happ⟩ := result_bind_ok hrest
          rw [(ih j (Nat.lt_succ_self j)).force f fv hfv, Sem.Result.bind]
          exact (ih j (Nat.lt_succ_self j)).apply fv (.val a) v happ
      | .con _ _ _ [] | .con _ _ _ (_ :: _ :: _) | .lit _ | .str _ | .clo .. | .pap .. | .irr .. =>
        cases hrest
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => cases hj
  | recr r =>
    rw [Src.fire_recr] at h ⊢
    obtain ⟨j, rfl, hj⟩ := later_ok h
    show (match Src.Program.decl? { P with table } r,
        (table.recKindOf r).map (Src.RecKind.atLevels ls) with
      | some (.recr _ _ _ np nmot nmin ni ind rules _), some kind =>
        (Src.recChosen { P with table } j ls kind ind np (np + nmot + nmin + ni)
            ((args.drop (np + nmot + nmin)).take ni) args).bind fun (idx, fields) =>
          match rules[idx]? with
          | some rule =>
            match Src.peelLams (args.take (np + nmot + nmin) ++ fields).length rule.rhs with
            | some body =>
              Src.eval { P with table } j ls (args.take (np + nmot + nmin) ++ fields).reverse body
            | none => .stuck
          | none => .stuck
      | _, _ => .stuck) = .ok v
    rw [decl?_withTable]
    cases hdecl : P.decl? r with
    | none => rw [hdecl] at hj; cases hj
    | some d =>
      rw [hdecl] at hj
      cases d with
      | recr _ _ _ np nmot nmin ni ind rules _ =>
        cases hrk : P.table.recKindOf r with
        | none => simp [hrk] at hj
        | some rk =>
          rw [hExt.recKindMono r rk hrk]
          simp only [hrk, Option.map_some] at hj ⊢
          obtain ⟨⟨idx, fields⟩, hch, hrest⟩ := result_bind_ok hj
          rw [tableOkAt_recChosen (ih j (Nat.lt_succ_self j)).force ls (rk.atLevels ls) ind np _ _ args hch,
            Sem.Result.bind]
          dsimp only at hrest ⊢
          cases hru : rules[idx]? with
          | none => rw [hru] at hrest; cases hrest
          | some rule =>
            rw [hru] at hrest
            dsimp only at hrest ⊢
            cases hpeel : Src.peelLams (args.take (np + nmot + nmin) ++ fields).length rule.rhs with
            | none => rw [hpeel] at hrest; cases hrest
            | some body =>
              rw [hpeel] at hrest
              exact (ih j (Nat.lt_succ_self j)).eval ls _ body v hrest
      | defn _ _ _ _ _ | induct _ _ _ _ _ _ | ctor _ _ _ _ _ _ _ | quot _ _ _ | axio _ _ _
      | thm _ _ _ _ =>
        cases (P.table.recKindOf r).map (Src.RecKind.atLevels ls) <;> cases hj
  | cases c =>
    rw [Src.fire_cases] at h ⊢
    obtain ⟨j, rfl, hj⟩ := later_ok h
    show (match table.resolveOf c with
      | some (.case r) =>
        match Src.Program.decl? { P with table } r,
            (table.recKindOf r).map (Src.RecKind.atLevels ls) with
        | some (.recr _ _ _ np _ _ ni ind _ _), some kind =>
          (Src.recChosen { P with table } j ls kind ind np (np + 1 + ni) (args.drop (np + 1)) args).bind
            fun (idx, fields) =>
              (Src.force { P with table } j (args.getD (np + 1 + ni + 1 + idx) default)).bind
                fun minor => Src.applyAll { P with table } j minor fields
        | _, _ => .stuck
      | _ => .stuck) = .ok v
    rw [hExt.resolveEq c]
    cases hres : P.table.resolveOf c with
    | none => rw [hres] at hj; cases hj
    | some entry =>
      rw [hres] at hj
      cases entry with
      | case r =>
        dsimp only at hj ⊢
        rw [decl?_withTable]
        cases hdecl : P.decl? r with
        | none => rw [hdecl] at hj; cases hj
        | some d =>
          rw [hdecl] at hj
          cases d with
          | recr _ _ _ np _ _ ni ind _ _ =>
            cases hrk : P.table.recKindOf r with
            | none => simp [hrk] at hj
            | some rk =>
              rw [hExt.recKindMono r rk hrk]
              simp only [hrk, Option.map_some] at hj ⊢
              obtain ⟨⟨idx, fields⟩, hch, hrest⟩ := result_bind_ok hj
              rw [tableOkAt_recChosen (ih j (Nat.lt_succ_self j)).force ls (rk.atLevels ls) ind np _ _ args hch,
                Sem.Result.bind]
              dsimp only at hrest ⊢
              obtain ⟨minor, hmin, happ⟩ := result_bind_ok hrest
              rw [(ih j (Nat.lt_succ_self j)).force _ minor hmin, Sem.Result.bind]
              exact (ih j (Nat.lt_succ_self j)).applyAll minor fields v happ
          | defn _ _ _ _ _ | induct _ _ _ _ _ _ | ctor _ _ _ _ _ _ _ | quot _ _ _ | axio _ _ _
          | thm _ _ _ _ =>
            cases (P.table.recKindOf r).map (Src.RecKind.atLevels ls) <;> cases hj
      | prim _ | csimp _ _ _ | eqn _ _ | word _ _ _ | array _ _ | limb _ _ => cases hj
  | prim op =>
    rw [Src.fire_prim] at h ⊢
    obtain ⟨vs, hvs, hok⟩ := result_bind_ok h
    rw [tableOkAt_forceAll ih hvs, Sem.Result.bind, primValue_withTable]
    exact hok
  | word w op =>
    rw [Src.fire_word] at h ⊢
    cases hfs : Src.Program.wordForceSlots w op args with
    | none => rw [hfs] at h; cases h
    | some toForce =>
      rw [hfs] at h
      dsimp only at h ⊢
      obtain ⟨vs, hvs, hok⟩ := result_bind_ok h
      rw [tableOkAt_forceAll ih hvs, Sem.Result.bind, wordValue_withTable]
      exact hok
  | array op =>
    rw [Src.fire_array] at h ⊢
    cases hfs : Src.Program.arrayForceSlots op args with
    | none => rw [hfs] at h; cases h
    | some pair =>
      rw [hfs] at h
      dsimp only at h ⊢
      obtain ⟨vs, hvs, hok⟩ := result_bind_ok h
      rw [tableOkAt_forceAll ih hvs, Sem.Result.bind, arrayValue_withTable]
      exact hok
  | limb op =>
    rw [Src.fire_limb] at h ⊢
    cases hfs : Src.Program.limbForceSlots op args with
    | none => rw [hfs] at h; cases h
    | some toForce =>
      rw [hfs] at h
      dsimp only at h ⊢
      obtain ⟨vs, hvs, hok⟩ := result_bind_ok h
      rw [tableOkAt_forceAll ih hvs, Sem.Result.bind, limbValue_withTable]
      exact hok

private theorem tableOkAt_headValue {P : Src.Program} {table : Src.Table}
    (hExt : TableSemExtends P.table table) {k : Nat}
    (ih : ∀ j < k, TableOkAt P table j) (hd : Src.Head) (ls : Src.Levels) {v : Src.Value}
    (h : Src.headValue P k ls hd = .ok v) :
    Src.headValue { P with table } k ls hd = .ok v := by
  rw [Src.headValue_eq] at h ⊢
  rw [headArity_of_resolveEq hExt.resolveEq]
  by_cases hz : P.headArity hd == 0
  · simp only [hz, ↓reduceIte] at h ⊢
    exact tableOkAt_fire hExt ih hd ls [] h
  · simp only [hz] at h ⊢
    exact h

private theorem tableOkAt_apply {P : Src.Program} {table : Src.Table}
    (hExt : TableSemExtends P.table table) {k : Nat}
    (ih : ∀ j < k, TableOkAt P table j) (f : Src.Value) (s : Src.Slot) {v : Src.Value}
    (h : Src.apply P k f s = .ok v) :
    Src.apply { P with table } k f s = .ok v := by
  cases f with
  | clo b d body ρ' ls' =>
    rw [Src.apply_clo] at h ⊢
    by_cases hal : b.propWhen.allowsBeta ls' = true
    · simp only [hal, ↓reduceIte] at h ⊢
      obtain ⟨j, rfl, hj⟩ := later_ok h
      exact (ih j (Nat.lt_succ_self j)).eval ls' (s :: ρ') body v hj
    · simp only [hal] at h
      cases h
  | pap hd ls' args =>
    rw [Src.apply_pap] at h ⊢
    rw [headArity_of_resolveEq hExt.resolveEq]
    by_cases heq : (args ++ [s]).length == P.headArity hd
    · simp only [heq, ↓reduceIte] at h ⊢
      exact tableOkAt_fire hExt ih hd ls' (args ++ [s]) h
    · simp only [heq] at h ⊢
      by_cases hlt : (args ++ [s]).length < P.headArity hd
      · simp only [hlt, ↓reduceIte] at h ⊢
        exact h
      · simp only [hlt, ↓reduceIte] at h
        cases h
  | lit _ | str _ | con _ _ _ _ | irr _ _ _ =>
    rw [Src.apply_other _ _ _ _ (by intro _ _ _ _ _ h'; cases h') (by intro _ _ _ h'; cases h')] at h
    cases h

private theorem tableOkAt_applyAll {P : Src.Program} {table : Src.Table}
    (hExt : TableSemExtends P.table table) {k : Nat}
    (ih : ∀ j < k, TableOkAt P table j) :
    ∀ (f : Src.Value) (ss : List Src.Slot) {v : Src.Value},
      Src.applyAll P k f ss = .ok v → Src.applyAll { P with table } k f ss = .ok v
  | f, [], _, h => by rw [Src.applyAll_nil] at h ⊢; exact h
  | f, s :: ss, v, h => by
    rw [Src.applyAll_cons] at h ⊢
    obtain ⟨u, hu, hrest⟩ := result_bind_ok h
    rw [tableOkAt_apply hExt ih f s hu, Sem.Result.bind]
    exact tableOkAt_applyAll hExt ih u ss hrest

private theorem tableOkAt_evalConst {P : Src.Program} {table : Src.Table}
    (hExt : TableSemExtends P.table table) {k : Nat}
    (ih : ∀ j < k, TableOkAt P table j) (ls : Src.Levels) (c : Src.CId) {v : Src.Value}
    (h : Src.evalConst P k ls c = .ok v) :
    Src.evalConst { P with table } k ls c = .ok v := by
  rw [Src.evalConst_eq] at h ⊢
  have hresEq : ({ P with table } : Src.Program).table.resolveOf c = P.table.resolveOf c :=
    hExt.resolveEq c
  rw [hresEq]
  cases hres : P.table.resolveOf c with
  | some r =>
    rw [hres] at h
    cases r with
    | prim op => exact tableOkAt_headValue hExt ih (.prim op) ls h
    | word w op _ => exact tableOkAt_headValue hExt ih (.word w op) ls h
    | array op _ => exact tableOkAt_headValue hExt ih (.array op) ls h
    | limb op _ => exact tableOkAt_headValue hExt ih (.limb op) ls h
    | csimp g vs _ =>
      obtain ⟨j, rfl, hj⟩ := later_ok h
      exact (ih j (Nat.lt_succ_self j)).eval ls [] (.const g vs) v hj
    | eqn _ body =>
      obtain ⟨j, rfl, hj⟩ := later_ok h
      exact (ih j (Nat.lt_succ_self j)).eval ls [] body v hj
    | case _ => exact tableOkAt_headValue hExt ih (.cases c) ls h
  | none =>
    rw [hres] at h
    show (match Src.Program.decl? { P with table } c with
      | some (.ctor _ _ _ _ _ _ _) => Src.headValue { P with table } k ls (.ctor c)
      | some (.recr _ _ _ _ _ _ _ _ _ _) => Src.headValue { P with table } k ls (.recr c)
      | some (.quot .ctor _ _) => Src.headValue { P with table } k ls (.quotMk c)
      | some (.quot .lift _ _) => Src.headValue { P with table } k ls (.quotLift c)
      | some (.defn .defn .safe _ _ body) => Sem.later k fun j => Src.eval { P with table } j ls [] body
      | some (.defn .opaq .safe _ _ body) =>
        if table.isOpaqueByValue c then Sem.later k fun j => Src.eval { P with table } j ls [] body else .stuck
      | _ => .stuck) = .ok v
    rw [decl?_withTable]
    cases hd : P.decl? c with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      cases d with
      | ctor _ _ _ _ _ _ _ => exact tableOkAt_headValue hExt ih (.ctor c) ls h
      | recr _ _ _ _ _ _ _ _ _ _ => exact tableOkAt_headValue hExt ih (.recr c) ls h
      | quot qk _ _ =>
        cases qk with
        | ctor => exact tableOkAt_headValue hExt ih (.quotMk c) ls h
        | lift => exact tableOkAt_headValue hExt ih (.quotLift c) ls h
        | type | ind => cases h
      | defn kind safety _ _ body =>
        cases kind with
        | defn =>
          cases safety with
          | safe =>
            obtain ⟨j, rfl, hj⟩ := later_ok h
            exact (ih j (Nat.lt_succ_self j)).eval ls [] body v hj
          | unsaf | part => cases h
        | opaq =>
          cases safety with
          | safe =>
            cases hop : P.table.isOpaqueByValue c with
            | false => rw [hop] at h; cases h
            | true =>
              rw [hop] at h
              rw [hExt.opaqueMono c hop]
              obtain ⟨j, rfl, hj⟩ := later_ok h
              exact (ih j (Nat.lt_succ_self j)).eval ls [] body v hj
          | unsaf | part => cases h
        | thm => cases h
      | induct _ _ _ _ _ _ | axio _ _ _ | thm _ _ _ _ => cases h

private theorem tableOkAt_eval {P : Src.Program} {table : Src.Table}
    (hExt : TableSemExtends P.table table) {k : Nat}
    (ih : ∀ j < k, TableOkAt P table j) (ls : Src.Levels) :
    ∀ (t : Src.Term) (ρ : Src.Env) {v : Src.Value},
      Src.eval P k ls ρ t = .ok v → Src.eval { P with table } k ls ρ t = .ok v
  | .var i, ρ, v, h => by
    rw [Src.eval_var] at h ⊢
    cases hget : ρ[i]? with
    | none => rw [hget] at h; cases h
    | some s =>
      rw [hget] at h
      exact tableOkAt_force ih h
  | .sort u, ρ, v, h => by rw [Src.eval_sort] at h ⊢; exact h
  | .pi b d c, ρ, v, h => by rw [Src.eval_pi] at h ⊢; exact h
  | .natLit n, ρ, v, h => by rw [Src.eval_natLit] at h ⊢; exact h
  | .strLit s, ρ, v, h => by rw [Src.eval_strLit] at h ⊢; exact h
  | .lam b d body, ρ, v, h => by rw [Src.eval_lam] at h ⊢; exact h
  | .letE nonDep m r ty val body, ρ, v, h => by
    rw [Src.eval_letE] at h ⊢
    by_cases hirr : r.irrAt ls = true
    · simp only [hirr, ↓reduceIte] at h ⊢
      exact tableOkAt_eval hExt ih ls body _ h
    · simp only [hirr] at h ⊢
      obtain ⟨x, hx, hb⟩ := result_bind_ok h
      rw [tableOkAt_eval hExt ih ls val ρ hx, Sem.Result.bind]
      exact tableOkAt_eval hExt ih ls body (.val x :: ρ) hb
  | .proj s i e, ρ, v, h => by
    rw [Src.eval_proj] at h ⊢
    obtain ⟨u, hu, hproj⟩ := result_bind_ok h
    rw [tableOkAt_eval hExt ih ls e ρ hu, Sem.Result.bind, projectField_withTable]
    exact hproj
  | .app f a m r, ρ, v, h => by
    rw [Src.eval_app] at h ⊢
    obtain ⟨fv, hfv, hrest⟩ := result_bind_ok h
    rw [tableOkAt_eval hExt ih ls f ρ hfv, Sem.Result.bind]
    by_cases hirr : r.irrAt ls = true
    · simp only [hirr, ↓reduceIte] at hrest ⊢
      exact tableOkAt_apply hExt ih fv _ hrest
    · simp only [hirr] at hrest ⊢
      cases m with
      | strict =>
        obtain ⟨x, hx, happ⟩ := result_bind_ok hrest
        rw [tableOkAt_eval hExt ih ls a ρ hx, Sem.Result.bind]
        exact tableOkAt_apply hExt ih fv (.val x) happ
      | byName =>
        exact tableOkAt_apply hExt ih fv (.name a ρ ls) hrest
  | .const c us, ρ, v, h => by
    rw [Src.eval_const] at h ⊢
    exact tableOkAt_evalConst hExt ih (us.map (Src.evalUniv ls)) c h

private theorem tableOkAt_all {P : Src.Program} {table : Src.Table}
    (hExt : TableSemExtends P.table table) : ∀ k, TableOkAt P table k := fun k =>
  Nat.strongRecOn (motive := fun k => TableOkAt P table k) k fun _ ih =>
    { eval := fun ls ρ t _ h => tableOkAt_eval hExt ih ls t ρ h
      apply := fun f s _ h => tableOkAt_apply hExt ih f s h
      applyAll := fun f ss _ h => tableOkAt_applyAll hExt ih f ss h
      fire := fun hd ls args _ h => tableOkAt_fire hExt ih hd ls args h
      force := fun _ _ h => tableOkAt_force ih h
      forceAll := fun _ _ h => tableOkAt_forceAll ih h
      evalConst := fun ls c _ h => tableOkAt_evalConst hExt ih ls c h }

/-- Every terminating `Src.run P` is preserved verbatim (at the exact same clock and value)
under any semantic table extension `TableSemExtends P.table table`. -/
theorem src_run_of_tableSemExtends {P : Src.Program} {table : Src.Table}
    (hExt : TableSemExtends P.table table) {k : Nat} {root : Src.CId}
    {args : List Src.Value} {v : Src.Value}
    (h : Src.run P k root args = .ok v) :
    Src.run { P with table } k root args = .ok v := by
  have hk := tableOkAt_all hExt k
  rw [Src.run_eq] at h ⊢
  obtain ⟨f, hf, happ⟩ := result_bind_ok h
  rw [hk.evalConst [] root f hf, Sem.Result.bind]
  exact hk.applyAll f (args.map .val) v happ

private theorem hasArray_eq_of_resolveEq {P : Src.Program} {table : Src.Table}
    (hInvP : Src.NatMap.Inv P.table.resolve) (hInvT : Src.NatMap.Inv table.resolve)
    (hRes : ∀ c, table.resolveOf c = P.table.resolveOf c) (ch : Src.Relevance.Checked) :
    (Lam.Erase.Input.ofProgram { P with table } ch).hasArray =
      (Lam.Erase.Input.ofProgram P ch).hasArray := by
  apply Bool.eq_iff_iff.mpr
  simp only [Lam.Erase.Input.hasArray, Lam.Erase.Input.ofProgram, List.any_eq_true]
  constructor
  · rintro ⟨⟨c, r⟩, hmem, hr⟩
    have hget : table.resolve.get? c = some r := Src.NatMap.get?_of_mem_toList hInvT hmem
    have hgetP : P.table.resolve.get? c = some r := (hRes c).symm.trans hget
    exact ⟨(c, r), Src.NatMap.mem_toList hgetP, hr⟩
  · rintro ⟨⟨c, r⟩, hmem, hr⟩
    have hgetP : P.table.resolve.get? c = some r := Src.NatMap.get?_of_mem_toList hInvP hmem
    have hget : table.resolve.get? c = some r := (hRes c).trans hgetP
    exact ⟨(c, r), Src.NatMap.mem_toList hget, hr⟩

/-- Any semantic table extension between trie-invariant `resolve` maps satisfies
`Recheck.TableRefines P { P with table }` (via `Recheck.tableRefines_of_run_eq`). -/
theorem tableRefines_of_tableSemExtends {P : Src.Program} {table : Src.Table}
    (hExt : TableSemExtends P.table table)
    (hInvP : Src.NatMap.Inv P.table.resolve) (hInvT : Src.NatMap.Inv table.resolve) :
    Recheck.TableRefines P { P with table } :=
  Recheck.tableRefines_of_run_eq
    (fun _ _ k _ h => ⟨k, src_run_of_tableSemExtends hExt h⟩)
    (hasArray_eq_of_resolveEq hInvP hInvT hExt.resolveEq)
    (fun c _ => by
      show table.resolveOf c = _ ↔ P.table.resolveOf c = _
      rw [hExt.resolveEq c])

private theorem resolveOfCertSpec_inv {cfg : Src.Table.Config} {P : Src.Program} :
    ∀ (entries : List (Src.CId × Src.Table.Entry)) (m res : Src.NatMap Src.Resolve),
      Src.NatMap.Inv m →
      Src.Table.resolveOfCertSpec cfg P entries m = .ok res →
      Src.NatMap.Inv res
  | [], _, _, hInv, h => by
    unfold Src.Table.resolveOfCertSpec at h
    cases h
    exact hInv
  | (f, e) :: rest, m, res, hInv, h => by
    unfold Src.Table.resolveOfCertSpec at h
    cases he : Src.Table.entryOf cfg P f e with
    | error _ => rw [he] at h; cases h
    | ok r =>
      rw [he] at h
      exact resolveOfCertSpec_inv rest (m.insert f r) res (Src.NatMap.inv_insert hInv f r) h

private theorem resolveOfCert_inv {cfg : Src.Table.Config} {P : Src.Program}
    (entries : List (Src.CId × Src.Table.Entry)) (m res : Src.NatMap Src.Resolve)
    (hInv : Src.NatMap.Inv m) (h : Src.Table.resolveOfCert cfg P entries m = .ok res) :
    Src.NatMap.Inv res := by
  rw [Src.Table.resolveOfCert_eq_spec] at h
  exact resolveOfCertSpec_inv entries m res hInv h

private theorem ofCert_resolve_eq_of_cert {cfg : Src.Table.Config} {P : Src.Program}
    {cert : Src.Table.TableCert} {table : Src.Table}
    (h : Src.Table.ofCert cfg P cert = .ok table) :
    Src.Table.resolveOfCert cfg P cert.resolve .leaf = .ok table.resolve := by
  unfold Src.Table.ofCert at h
  cases hkn : Src.Pinned.knownOk P with
  | false => rw [hkn] at h; cases h
  | true =>
    simp only [hkn, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
    cases hk : cert.keysOk P.size with
    | false => simp [hk] at h
    | true =>
      simp only [hk, ↓reduceIte] at h
      cases hres : Src.Table.resolveOfCert cfg P cert.resolve .leaf with
      | error _ => rw [hres] at h; cases h
      | ok resolve =>
        rw [hres] at h; dsimp only at h
        cases hcs : Src.Table.csimpTargetsOk P resolve resolve.toList with
        | error _ => rw [hcs] at h; cases h
        | ok u =>
          cases u; rw [hcs] at h; dsimp only at h
          cases heqn : Src.Table.eqnTargetsAcyclic P resolve resolve.toList with
          | error _ => rw [heqn] at h; cases h
          | ok u =>
            cases u; rw [heqn] at h; dsimp only at h
            cases hrk : Src.Table.recKindOfCert P cert.recKind .leaf with
            | error _ => rw [hrk] at h; cases h
            | ok recKind =>
              rw [hrk] at h; dsimp only at h
              cases hlz : Src.Table.columnOfCert (Src.Table.checkLazy P) id cert.lazy .leaf with
              | error _ => rw [hlz] at h; cases h
              | ok lazy =>
                rw [hlz] at h; dsimp only at h
                cases hlr : Src.Table.lazyResolveOk P resolve cert.lazy with
                | error _ => rw [hlr] at h; cases h
                | ok u =>
                  cases u; rw [hlr] at h; dsimp only at h
                  cases hpl : Src.Table.pinnedLazyRequired P lazy with
                  | error _ => rw [hpl] at h; cases h
                  | ok u =>
                    cases u; rw [hpl] at h; dsimp only at h
                    cases hinl : Src.Table.columnOfCert
                        (fun f (_ : Unit) => Src.Table.checkInline P f cfg.inlineCap) id
                        (cert.inline.map (·, ())) .leaf with
                    | error _ => rw [hinl] at h; cases h
                    | ok inlMap =>
                      rw [hinl] at h; dsimp only at h
                      cases hopq : Src.Table.columnOfCert (Src.Table.validateOpaque P) id
                          (cert.opaqueByValue.map (·, ())) .leaf with
                      | error _ => rw [hopq] at h; cases h
                      | ok opaqueByValue =>
                        rw [hopq] at h; dsimp only at h
                        cases hguess : Src.Table.columnOfCert (Src.Table.Guess.validateGuess P) id
                            cert.guess .leaf with
                        | error _ => rw [hguess] at h; cases h
                        | ok guess =>
                          rw [hguess] at h; dsimp only at h
                          cases h
                          rfl

private theorem ofCert_resolve_inv {cfg : Src.Table.Config} {P : Src.Program}
    {cert : Src.Table.TableCert} {table : Src.Table}
    (h : Src.Table.ofCert cfg P cert = .ok table) :
    Src.NatMap.Inv table.resolve :=
  resolveOfCert_inv cert.resolve .leaf table.resolve Src.NatMap.inv_leaf (ofCert_resolve_eq_of_cert h)

private theorem except_bind_eq_ok_compose {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

deriving instance ReflBEq, LawfulBEq for IxCC.Ixon.Univ
deriving instance ReflBEq, LawfulBEq for IxCC.Src.PropWhen
deriving instance ReflBEq, LawfulBEq for IxCC.Src.Rel
deriving instance ReflBEq, LawfulBEq for IxCC.Src.Mode
deriving instance ReflBEq, LawfulBEq for IxCC.Src.Binder
deriving instance ReflBEq, LawfulBEq for IxCC.Src.Term
deriving instance ReflBEq, LawfulBEq for IxCC.Src.FieldSrc
deriving instance ReflBEq, LawfulBEq for IxCC.Src.RecKind

private theorem optRecKind_eq_of_beq {a b : Option Src.RecKind} (h : (a == b) = true) : a = b :=
  eq_of_beq h

private theorem resolve_csimp_eq_of_beq {e : Src.Resolve} {g : Src.CId}
    {us : List Ixon.Univ} {thm : Src.CId} (h : (e == Src.Resolve.csimp g us thm) = true) :
    e = Src.Resolve.csimp g us thm := by
  cases e with
  | csimp g' us' thm' =>
    change Src.instBEqResolve.beq (Src.Resolve.csimp g' us' thm') (Src.Resolve.csimp g us thm) = true at h
    simp only [Src.instBEqResolve.beq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  | prim _ | eqn _ _ | case _ | word _ _ _ | array _ _ | limb _ _ => cases h

private theorem resolve_eqn_eq_of_beq {e : Src.Resolve} {thm : Src.CId} {body : Src.Term}
    (h : (e == Src.Resolve.eqn thm body) = true) :
    e = Src.Resolve.eqn thm body := by
  cases e with
  | eqn thm' body' =>
    change ((thm' == thm) && (body' == body)) = true at h
    simp only [Bool.and_eq_true] at h
    rw [eq_of_beq h.1, eq_of_beq h.2]
  | prim _ | csimp _ _ _ | case _ | word _ _ _ | array _ _ | limb _ _ => cases h

private theorem resolve_case_eq_of_beq {e : Src.Resolve} {recId : Src.CId}
    (h : (e == Src.Resolve.case recId) = true) :
    e = Src.Resolve.case recId := by
  cases e with
  | case recId' =>
    change (recId' == recId) = true at h
    rw [eq_of_beq h]
  | prim _ | csimp _ _ _ | eqn _ _ | word _ _ _ | array _ _ | limb _ _ => cases h

private theorem entryOf_of_validateResolve {cfg : Src.Table.Config} {P : Src.Program}
    {c : Src.CId} {r : Src.Resolve}
    (h : Src.Table.validateResolve cfg P c r = .ok ()) :
    Src.Table.entryOf cfg P c (Src.Table.Entry.ofResolve r) = .ok r := by
  cases r with
  | prim op =>
    unfold Src.Table.validateResolve at h
    simp [Src.Table.Entry.ofResolve, Src.Table.entryOf, bind, Except.bind, pure, Except.pure, h]
  | word w op thm =>
    unfold Src.Table.validateResolve at h
    simp [Src.Table.Entry.ofResolve, Src.Table.entryOf, bind, Except.bind, pure, Except.pure, h]
  | array op thm =>
    unfold Src.Table.validateResolve at h
    simp [Src.Table.Entry.ofResolve, Src.Table.entryOf, bind, Except.bind, pure, Except.pure, h]
  | limb op thm =>
    unfold Src.Table.validateResolve at h
    simp [Src.Table.Entry.ofResolve, Src.Table.entryOf, bind, Except.bind, pure, Except.pure, h]
  | csimp g us thm =>
    unfold Src.Table.validateResolve at h
    obtain ⟨e, he, hrest⟩ := except_bind_eq_ok_compose h
    cases hbeq : (e == Src.Resolve.csimp g us thm) with
    | false => simp [hbeq, throw, MonadExcept.throw, bind, Except.bind] at hrest
    | true =>
      rw [resolve_csimp_eq_of_beq hbeq] at he
      exact he
  | eqn thm body =>
    unfold Src.Table.validateResolve at h
    obtain ⟨e, he, hrest⟩ := except_bind_eq_ok_compose h
    cases hbeq : (e == Src.Resolve.eqn thm body) with
    | false => simp [hbeq, throw, MonadExcept.throw, bind, Except.bind] at hrest
    | true =>
      rw [resolve_eqn_eq_of_beq hbeq] at he
      exact he
  | case recId =>
    unfold Src.Table.validateResolve at h
    obtain ⟨e, he, hrest⟩ := except_bind_eq_ok_compose h
    cases hbeq : (e == Src.Resolve.case recId) with
    | false => simp [hbeq, throw, MonadExcept.throw] at hrest
    | true =>
      rw [resolve_case_eq_of_beq hbeq] at he
      exact he

private theorem resolveOfCertSpec_preserves_consistent {cfg : Src.Table.Config} {P : Src.Program} :
    ∀ (entries : List (Src.CId × Src.Table.Entry)) (m res : Src.NatMap Src.Resolve),
      Src.Table.resolveOfCertSpec cfg P entries m = .ok res →
      (∀ f e, (f, e) ∈ entries → ∀ r, Src.Table.entryOf cfg P f e = .ok r → P.table.resolveOf f = some r) →
      ∀ c r, P.table.resolveOf c = some r → m.get? c = some r → res.get? c = some r
  | [], m, res, h, _, c, r, _, hm => by
    unfold Src.Table.resolveOfCertSpec at h
    cases h
    exact hm
  | (f₀, e₀) :: rest, m, res, h, hcons, c, r, hPr, hm => by
    unfold Src.Table.resolveOfCertSpec at h
    cases he : Src.Table.entryOf cfg P f₀ e₀ with
    | error _ => rw [he] at h; cases h
    | ok r₀ =>
      rw [he] at h
      refine resolveOfCertSpec_preserves_consistent rest (m.insert f₀ r₀) res h
        (fun f e hmem => hcons f e (List.mem_cons_of_mem _ hmem)) c r hPr ?_
      rw [Src.NatMap.get?_insert]
      by_cases hcf : c = f₀
      · subst hcf
        have hP0 := hcons c e₀ List.mem_cons_self r₀ he
        rw [hPr, Option.some.injEq] at hP0
        simp [hP0]
      · simp [hcf, hm]

private theorem resolveOfCertSpec_mem_consistent {cfg : Src.Table.Config} {P : Src.Program} :
    ∀ (entries : List (Src.CId × Src.Table.Entry)) (m res : Src.NatMap Src.Resolve),
      Src.Table.resolveOfCertSpec cfg P entries m = .ok res →
      (∀ f e, (f, e) ∈ entries → ∀ r, Src.Table.entryOf cfg P f e = .ok r → P.table.resolveOf f = some r) →
      ∀ c e r, (c, e) ∈ entries → P.table.resolveOf c = some r → res.get? c = some r
  | [], _, _, _, _, _, _, _, hmem, _ => by cases hmem
  | (f₀, e₀) :: rest, m, res, h, hcons, c, e, r, hmem, hPr => by
    unfold Src.Table.resolveOfCertSpec at h
    cases he : Src.Table.entryOf cfg P f₀ e₀ with
    | error _ => rw [he] at h; cases h
    | ok r₀ =>
      rw [he] at h
      rcases List.mem_cons.mp hmem with hhead | htail
      · injection hhead with hcEq heEq
        subst hcEq
        subst heEq
        have hP0 := hcons c e List.mem_cons_self r₀ he
        rw [hPr, Option.some.injEq] at hP0
        subst hP0
        exact resolveOfCertSpec_preserves_consistent rest (m.insert c r) res h
          (fun f e' hm' => hcons f e' (List.mem_cons_of_mem _ hm')) c r hPr
          (Src.NatMap.get?_insert_self m c r)
      · exact resolveOfCertSpec_mem_consistent rest (m.insert f₀ r₀) res h
          (fun f e' hm' => hcons f e' (List.mem_cons_of_mem _ hm')) c e r htail hPr

private theorem resolveOfCert_mem_consistent {cfg : Src.Table.Config} {P : Src.Program}
    (entries : List (Src.CId × Src.Table.Entry)) (m res : Src.NatMap Src.Resolve)
    (h : Src.Table.resolveOfCert cfg P entries m = .ok res)
    (hcons : ∀ f e, (f, e) ∈ entries → ∀ r, Src.Table.entryOf cfg P f e = .ok r → P.table.resolveOf f = some r)
    (c : Src.CId) (e : Src.Table.Entry) (r : Src.Resolve)
    (hmem : (c, e) ∈ entries) (hPr : P.table.resolveOf c = some r) :
    res.get? c = some r := by
  rw [Src.Table.resolveOfCert_eq_spec] at h
  exact resolveOfCertSpec_mem_consistent entries m res h hcons c e r hmem hPr

/-- **Discharge 1 for `FrontTableRefines`**: whenever `Table.ofCert` leaves `P.table` unchanged,
`FrontTableRefines cfg P c` holds immediately by reflexivity. -/
theorem frontTableRefines_of_table_eq {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    (hEq : ∀ table, Src.Table.ofCert cfg.table P c.table = .ok table → table = P.table) :
    Recheck.FrontTableRefines cfg P c := by
  intro table hOf
  have ht := hEq table hOf
  subst ht
  exact Recheck.tableRefines_refl P

/-- **Discharge 2 for `FrontTableRefines` (no `resolve` overrides on ingested `P`)**:
whenever `P` starts with empty `resolve`, `recKind`, and `opaqueByValue` maps (as produced by
`Src.Ingress`) and `c.table.resolve = []`, `FrontTableRefines cfg P c` holds unconditionally —
even when `c.table` populates `recKind`, `lazy`, `inline`, `opaqueByValue`, and `guess`! -/
theorem frontTableRefines_of_empty_resolve {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert}
    (hPRes : P.table.resolve = .leaf) (hPRec : P.table.recKind = .leaf)
    (hPOp : P.table.opaqueByValue = .leaf) (hCRes : c.table.resolve = []) :
    Recheck.FrontTableRefines cfg P c := by
  intro table hOf
  have hResLeaf : table.resolve = .leaf := by
    have hres := ofCert_resolve_eq_of_cert hOf
    rw [hCRes, Src.Table.resolveOfCert_eq_spec] at hres
    unfold Src.Table.resolveOfCertSpec at hres
    exact (Except.ok.inj hres).symm
  refine tableRefines_of_tableSemExtends ?_ (hPRes ▸ Src.NatMap.inv_leaf) (hResLeaf ▸ Src.NatMap.inv_leaf)
  refine
    { resolveEq := fun cid => by simp [Src.Table.resolveOf, hResLeaf, hPRes, Src.NatMap.get?]
      recKindMono := fun r _ hrk => by simp [Src.Table.recKindOf, hPRec, Src.NatMap.get?] at hrk
      opaqueMono := fun cid hop => by
        simp [Src.Table.isOpaqueByValue, Src.NatMap.contains, hPOp, Src.NatMap.get?] at hop }

/-- **Discharge 3 for `FrontTableRefines` (empty table and empty table certificate)**:
immediate corollary of `frontTableRefines_of_empty_resolve`. -/
theorem frontTableRefines_of_empty_cert {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    (hP : P.table = {}) (hC : c.table = {}) :
    Recheck.FrontTableRefines cfg P c :=
  frontTableRefines_of_empty_resolve
    (by simp [hP]) (by simp [hP]) (by simp [hP]) (by simp [hC])

/-- **Discharge 4 for `FrontTableRefines` (validated pre-front table certified verbatim via
`TableCert.ofTable`)**: if `P.table` passes `Src.Table.validate cfg.table P = .ok ()` with
`NatMap.Inv P.table.resolve` and `c.table = Src.Table.TableCert.ofTable P.table`, then
`Table.ofCert` reproduces every `resolveOf`, `recKindOf`, and `isOpaqueByValue` entry of `P.table`
(for arbitrary `.prim`, `.eqn`, `.word`, `.case`, `.csimp`, `.recKind`, `.lazy`, `.opaqueByValue`
tables), discharging `FrontTableRefines cfg P c` completely! -/
theorem frontTableRefines_of_validated_tableCert {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert}
    (hVal : Src.Table.validate cfg.table P = .ok ())
    (hInvP : Src.NatMap.Inv P.table.resolve)
    (hCert : c.table = Src.Table.TableCert.ofTable P.table) :
    Recheck.FrontTableRefines cfg P c := by
  unfold Src.Table.validate at hVal
  cases hkn : Src.Pinned.knownOk P with
  | false => simp [hkn, throw, MonadExcept.throw, bind, Except.bind] at hVal
  | true =>
    simp only [hkn, ↓reduceIte] at hVal
    obtain ⟨u1, hValRes, hVal⟩ := except_bind_eq_ok_compose hVal
    cases u1
    obtain ⟨u2, hValRec, _⟩ := except_bind_eq_ok_compose hVal
    cases u2
    intro table hOf
    obtain ⟨_, _, hResBack, hRecFwd, _, _, _, _, _, hOpFwd, _, _, _⟩ := Src.Table.ofCert_ok_props hOf
    have hResCert := ofCert_resolve_eq_of_cert hOf
    have hCons : ∀ f e, (f, e) ∈ c.table.resolve →
        ∀ r, Src.Table.entryOf cfg.table P f e = .ok r → P.table.resolveOf f = some r := by
      intro f e hmem r hent
      rw [hCert, Src.Table.TableCert.ofTable] at hmem
      obtain ⟨⟨f', r'⟩, hmem', heq⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hV := Src.Table.validateEach_ok_mem hValRes f' r' hmem'
      have hEnt' := entryOf_of_validateResolve hV
      rw [hEnt', Except.ok.injEq] at hent
      subst hent
      exact Src.NatMap.get?_of_mem_toList hInvP hmem'
    refine tableRefines_of_tableSemExtends ?_ hInvP (ofCert_resolve_inv hOf)
    refine
      { resolveEq := fun cid => by
          cases hP : P.table.resolveOf cid with
          | some r =>
            have hmemList : (cid, r) ∈ P.table.resolve.toList := Src.NatMap.mem_toList hP
            have hmemCert : (cid, Src.Table.Entry.ofResolve r) ∈ c.table.resolve := by
              rw [hCert, Src.Table.TableCert.ofTable]
              exact List.mem_map.mpr ⟨(cid, r), hmemList, rfl⟩
            exact resolveOfCert_mem_consistent c.table.resolve .leaf table.resolve hResCert
              hCons cid (Src.Table.Entry.ofResolve r) r hmemCert hP
          | none =>
            cases hT : table.resolveOf cid with
            | none => rfl
            | some r =>
              obtain ⟨e, hmem, hent⟩ := hResBack cid r hT
              have hPr := hCons cid e hmem r hent
              rw [hP] at hPr
              cases hPr
        recKindMono := fun r rk hrk => by
          have hmemList : (r, rk) ∈ P.table.recKind.toList := Src.NatMap.mem_toList hrk
          have hV := Src.Table.validateEach_ok_mem hValRec r rk hmemList
          unfold Src.Table.validateRecKind at hV
          cases hbeq : (Src.Table.deriveRecKind P r == some rk) with
          | false => simp [hbeq, throw, MonadExcept.throw] at hV
          | true =>
            have hder : Src.Table.deriveRecKind P r = some rk := optRecKind_eq_of_beq hbeq
            have hmemCert : r ∈ c.table.recKind := by
              rw [hCert, Src.Table.TableCert.ofTable]
              exact List.mem_map.mpr ⟨(r, rk), hmemList, rfl⟩
            obtain ⟨rk', hder', hget'⟩ := hRecFwd r hmemCert
            rw [hder, Option.some.injEq] at hder'
            rwa [hder']
        opaqueMono := fun cid hop => by
          simp only [Src.Table.isOpaqueByValue, Src.NatMap.contains, Option.isSome_iff_exists] at hop
          obtain ⟨u, hu⟩ := hop
          cases u
          have hmemList : (cid, ()) ∈ P.table.opaqueByValue.toList := Src.NatMap.mem_toList hu
          have hmemCert : cid ∈ c.table.opaqueByValue := by
            rw [hCert, Src.Table.TableCert.ofTable]
            exact List.mem_map.mpr ⟨(cid, ()), hmemList, rfl⟩
          exact (hOpFwd cid hmemCert).2 }

/-- **Discharged pre-front input `Src.Program` Goldilocks circuit soundness (empty `resolve`):**
eliminates the open `hTbl : Recheck.FrontTableRefines cfg P c` hypothesis from
`typed_circuit_input_structured_sound_firChain_goldilocks` for freshly-ingested `P` with no
`resolve` overrides (`c.table.resolve = []`). -/
theorem typed_circuit_input_structured_sound_firChain_emptyResolve_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hf : Recheck.runFir cfg P c = .ok f)
    (hall : Recheck.AllRelTerms P)
    (hPRes : P.table.resolve = .leaf) (hPRec : P.table.recKind = .leaf)
    (hPOp : P.table.opaqueByValue = .leaf) (hCRes : c.table.resolve = [])
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified dcfg physical.system)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {addr : Ixon.Address} {rootCId : Src.CId} {g : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hPRoot : P.roots[i]? = some (addr, rootCId))
    (hexp : f.fir.exports[i]? = some g)
    (hplan : fuelPlan.get? g = none)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)} {B : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : ∀ H : Heap Aiur.Library.U32.Goldilocks.F, PtrEqClockBudget P4 cert sched H (some B))
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) ∧
      TVR P4 cert (scanFeatures P4) heap (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      (f.CoveredFO cfg c i ns.length →
        Recheck.InstalledNotStuck cfg P c rootCId (ns.map Src.Value.lit) →
        ∀ {kP : Nat} {vP : Src.Value},
          Src.run P kP rootCId (ns.map Src.Value.lit) = .ok vP →
          Recheck.ObsPullback (Recheck.srcInputObs P f.checked vP) (Fir.obsV v)) :=
  typed_circuit_input_structured_sound_firChain_goldilocks hf hall
    (frontTableRefines_of_empty_resolve hPRes hPRec hPOp hCRes) hc hdf prepared lw hnc compiled
    physical certified bits groupPlan activated selected hname hPRoot hexp hplan valid signed
    rooted outside hrows checked arguments decoded hbud hfuel

/-- **Discharged pre-front input `Src.Program` Goldilocks circuit soundness (validated table cert):**
eliminates the open `hTbl : Recheck.FrontTableRefines cfg P c` hypothesis from
`typed_circuit_input_structured_sound_firChain_goldilocks` whenever `P.table` passes
`Src.Table.validate cfg.table P = .ok ()` (`NatMap.Inv P.table.resolve`) and
`c.table = Src.Table.TableCert.ofTable P.table`. -/
theorem typed_circuit_input_structured_sound_firChain_validatedTable_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hf : Recheck.runFir cfg P c = .ok f)
    (hall : Recheck.AllRelTerms P)
    (hVal : Src.Table.validate cfg.table P = .ok ())
    (hInvP : Src.NatMap.Inv P.table.resolve)
    (hCert : c.table = Src.Table.TableCert.ofTable P.table)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified dcfg physical.system)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {addr : Ixon.Address} {rootCId : Src.CId} {g : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hPRoot : P.roots[i]? = some (addr, rootCId))
    (hexp : f.fir.exports[i]? = some g)
    (hplan : fuelPlan.get? g = none)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)} {B : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : ∀ H : Heap Aiur.Library.U32.Goldilocks.F, PtrEqClockBudget P4 cert sched H (some B))
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) ∧
      TVR P4 cert (scanFeatures P4) heap (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      (f.CoveredFO cfg c i ns.length →
        Recheck.InstalledNotStuck cfg P c rootCId (ns.map Src.Value.lit) →
        ∀ {kP : Nat} {vP : Src.Value},
          Src.run P kP rootCId (ns.map Src.Value.lit) = .ok vP →
          Recheck.ObsPullback (Recheck.srcInputObs P f.checked vP) (Fir.obsV v)) :=
  typed_circuit_input_structured_sound_firChain_goldilocks hf hall
    (frontTableRefines_of_validated_tableCert hVal hInvP hCert) hc hdf prepared lw hnc compiled
    physical certified bits groupPlan activated selected hname hPRoot hexp hplan valid signed
    rooted outside hrows checked arguments decoded hbud hfuel

/-- **Checked-table pre-annotation `Src.Program` Goldilocks circuit soundness through `FirChain`
(with ZERO `FrontTableRefines` hypothesis)**: discharges `Recheck.FrontTableRefines` internally
from the unique checked front table `table` (`Src.Table.ofCert cfg.table P c.table = .ok table`)
extracted from `hf : Recheck.runFir cfg P c = .ok f`, connecting accepted Goldilocks circuit rows
back to `Src.run { P with table }` with `Recheck.ObsPullback`. -/
theorem typed_circuit_checked_table_structured_sound_firChain_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hf : Recheck.runFir cfg P c = .ok f)
    (hall : Recheck.AllRelTerms P)
    {P1 P2 P3 P4 : Fir.Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array Fir.FunId}
    (hc : FirChain f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified dcfg physical.system)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {addr : Ixon.Address} {rootCId : Src.CId} {g : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hPRoot : P.roots[i]? = some (addr, rootCId))
    (hexp : f.fir.exports[i]? = some g)
    (hplan : fuelPlan.get? g = none)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)} {B : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : ∀ H : Heap Aiur.Library.U32.Goldilocks.F, PtrEqClockBudget P4 cert sched H (some B))
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel) :
    ∃ (table : Src.Table)
      (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (v : Fir.Val),
      Src.Table.ofCert cfg.table P c.table = .ok table ∧
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) ∧
      TVR P4 cert (scanFeatures P4) heap (repOf P4 cert (scanFeatures P4) (cert.fn g).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      (f.CoveredFO cfg c i ns.length →
        Recheck.InstalledNotStuck cfg P c rootCId (ns.map Src.Value.lit) →
        ∀ {kP : Nat} {vP : Src.Value},
          Src.run { P with table } kP rootCId (ns.map Src.Value.lit) = .ok vP →
          Recheck.ObsPullback (Recheck.srcInputObs { P with table } f.checked vP) (Fir.obsV v)) := by
  obtain ⟨table, htab, hTbl, hfTbl⟩ := Recheck.runFir_checkedTable hf
  obtain ⟨value, heap, ns, v, hns, hargs, hrepGet, htvr, hrep, hpull⟩ :=
    typed_circuit_input_structured_sound_firChain_goldilocks hfTbl
      (Recheck.allRelTerms_withTable table hall) hTbl hc hdf prepared lw hnc compiled physical
      certified bits groupPlan activated selected hname hPRoot hexp hplan valid signed rooted
      outside hrows checked arguments decoded hbud hfuel
  exact ⟨table, value, heap, ns, v, htab, hns, hargs, hrepGet, htvr, hrep,
    fun hcov hIns {_ _} hRunP =>
      hpull hcov (Recheck.installedNotStuck_withTable table hIns) hRunP⟩

end TypedFirChain

/-! ## Axiom Footprint Pins -/

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_source_backward_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_source_backward_firChain_goldilocks

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_source_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_source_sound_firChain_goldilocks

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_source_sound_firChain_noPtrEq_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_source_sound_firChain_noPtrEq_goldilocks

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_source_nat_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_source_nat_sound_firChain_goldilocks

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_source_structured_backward_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_source_structured_backward_firChain_goldilocks

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_source_structured_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_source_structured_sound_firChain_goldilocks

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_source_structured_sound_firChain_noPtrEq_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_source_structured_sound_firChain_noPtrEq_goldilocks

/--
info: 'IxCC.AiurBackend.Compose.typed_fun_source_structured_sound_firChain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_fun_source_structured_sound_firChain_bounded

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_input_structured_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_input_structured_sound_firChain_goldilocks

/--
info: 'IxCC.AiurBackend.Compose.frontTableRefines_of_empty_resolve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms frontTableRefines_of_empty_resolve

/--
info: 'IxCC.AiurBackend.Compose.frontTableRefines_of_validated_tableCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms frontTableRefines_of_validated_tableCert

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_input_structured_sound_firChain_emptyResolve_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_input_structured_sound_firChain_emptyResolve_goldilocks

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_input_structured_sound_firChain_validatedTable_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_input_structured_sound_firChain_validatedTable_goldilocks

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_checked_table_structured_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_checked_table_structured_sound_firChain_goldilocks

end IxCC.AiurBackend.Compose
