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
`FirPassCompose.evalCall_firChain_bwd_eq_of_deadFree` with Wave 1's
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
info: 'IxCC.AiurBackend.Compose.typed_circuit_checked_table_structured_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_checked_table_structured_sound_firChain_goldilocks

end IxCC.AiurBackend.Compose
