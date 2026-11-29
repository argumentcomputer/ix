import IxCC.Fir.PolyShape
import IxCCAiur.TypedClaim

/-! # Certified Polyvariant Container Specialization for `IxCCAiur` (`IxCCAiur.PolySpec`)

Composes `IxCC.Fir.PolyShape.specializeFir_export_backward` with
`IxCCAiur.TypedBackward.typed_entry_backward_sound`,
`IxCCAiur.TypedBackward.typed_circuit_sound_goldilocks`, and `IxCCAiur.TypedClaim` to prove
end-to-end soundness of polyvariantly specialized `IxCCAiur` circuits — allowing polymorphic
containers (`Option`, `List`, `Prod`, `Except`, `NatMap`) instantiated at multiple distinct
types within the same program to lower into separate, unboxed `D<d>` Formal Aiur enums with
zero `.any` / `Obj` fallback!

Main theorems (zero `sorry`, standard axioms only):
- `poly_typed_entry_backward_sound`: entry-level backward simulation on `P'` composed back
  to the unspecialized `Fir.Program` `P`.
- `poly_typed_circuit_sound_goldilocks`: accepted Goldilocks circuit rows on a polyvariantly
  specialized program `P'` imply a matching `Fir.run` on the original unspecialized `P`
  (modulo `erasePolyVal plan.instMap`).
- `poly_typed_accepted_source_backward`: composes `Recheck.runFir` + `PolyShape.specializeFir`
  + `TypedLower.lowerProgram` + `TypedWorld.checkTypedWorld` + `Claim.Accepted` back to
  `SrcEval` (`CheckedProgram`).
- `poly_typed_accepted_nat_backward`, `poly_typed_accepted_nat_sound`, `poly_typed_accepted_nat`:
  end-to-end Goldilocks unboxed `Nat` claims with zero escape disjunct under `Progress.checkShape`.
- `poly_typed_accepted_enum_backward`, `poly_typed_accepted_enum_sound`, `poly_typed_accepted_enum`:
  end-to-end Goldilocks dedicated-enum claims with zero escape disjunct under `Progress.checkShape`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.PolySpec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Fir.PolyShape
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.Compose
open IxCC.AiurBackend.Claim
open IxCC.AiurBackend.Progress
open IxCC.AiurBackend.TypedClaim

/-! ## 1. Polyvariant Specialization + `ShapeInfer` Helper -/

/-- Build a `ShapeInfer.Config` aware of the specialized constructor clones in `plan.instMap`,
assuming export parameters are `< natLimit` (enforced by `main<i>`). -/
def polyShapeInferConfig (baseIndOf : Src.CId → Option Src.CId) (plan : PolyPlan) :
    Fir.ShapeInfer.Config :=
  { indOf := plan.instMap.indOf baseIndOf
    rootParam := .natLt natLimit }

/-- Untrusted producer pipeline: infer a `PolyPlan` for `P` using `baseIndOf`, validate and
specialize via `specializeFir`, and run `Fir.ShapeInfer.run` with the specialized `indOf` map.
Nothing in this helper is trusted; soundness relies solely on `specializeFir P plan = .ok P'`,
`natCoreProgram P' cert = true`, `TypedLower.lowerProgram P' cert sched = .ok lp`, and
`checkTypedWorld`. -/
def polyInferCheckedShapes (baseIndOf : Src.CId → Option Src.CId) (P : Fir.Program) :
    Except PolyError (PolyPlan × Fir.Program × Fir.Shape.ShapeCert × Bool) := do
  let plan := inferPolyPlanWith P baseIndOf
  let P' ← specializeFir P plan
  let (cert, ok) := Fir.ShapeInfer.run P' (polyShapeInferConfig baseIndOf plan)
  .ok (plan, P', cert, ok)

/-- Convenience wrapper taking `baseIndOf` from a `Src.Program`. -/
def polyInferCheckedShapesOfSrc (src : Src.Program) (P : Fir.Program) :
    Except PolyError (PolyPlan × Fir.Program × Fir.Shape.ShapeCert × Bool) :=
  polyInferCheckedShapes (shapeInferConfig src).indOf P

/-! ## 2. Polyvariant Entry-Level & Goldilocks Circuit Soundness -/

section EntryAndCircuit

variable {F : Type} [Field F] [DecidableEq F]

/-- **Polyvariant entry-level backward simulation (`poly_typed_entry_backward_sound`)**:
if `P'` is a certified polyvariant specialization of `P` (`specializeFir P plan = .ok P'`),
any `EvalFn` derivation of `main<i>` on the typed lowering of `P'` implies a valid `Fir.run`
on the original unspecialized program `P` returning `erasePolyVal plan.instMap w'`. -/
theorem poly_typed_entry_backward_sound
    {P P' : Fir.Program} {plan : PolyPlan}
    (hspec : specializeFir P plan = .ok P')
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P' cert sched lp world)
    (hnc : natCoreProgram P' cert = true)
    {i : Nat} {g g' : Fir.FunId}
    (hexp : P.exports[i]? = some g)
    (hexp' : P'.exports[i]? = some g')
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (qualified (entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (w' : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      Fir.run P k g (ns.map fun n => .lit (.nat n)) = .ok (erasePolyVal plan.instMap w') ∧
      lp.exportReps[i]? = some (repOf P' cert (scanFeatures P') (cert.fn g').ret) ∧
      TVR P' cert (scanFeatures P') h'
        (repOf P' cert (scanFeatures P') (cert.fn g').ret) w' r := by
  obtain ⟨ns, k, w', hns, hargs, hrun', hrepGet, htvr⟩ :=
    typed_entry_backward_sound fc lw hnc hexp' ev
  exact ⟨ns, k, w', hns, hargs,
    specializeFir_export_backward hspec hexp hexp' hrun', hrepGet, htvr⟩

end EntryAndCircuit

/-- **Polyvariant Goldilocks circuit soundness (`poly_typed_circuit_sound_goldilocks`)**:
composes `IxCC.Fir.PolyShape.specializeFir_export_backward` with
`IxCCAiur.TypedBackward.typed_circuit_sound_goldilocks`. Every accepted Goldilocks circuit
execution of a polyvariantly specialized program `P'` corresponds to an execution of the
original unspecialized `Fir.Program` `P` returning `erasePolyVal plan.instMap w'`. -/
theorem poly_typed_circuit_sound_goldilocks
    {P P' : Fir.Program} {plan : PolyPlan}
    (hspec : specializeFir P plan = .ok P')
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P' cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P' cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (planGrp : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : planGrp.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {g g' : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : P.exports[i]? = some g)
    (hexp' : P'.exports[i]? = some g')
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {args : List (SourceValue G)} {result : Aiur.Value G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : planGrp.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ (value : SourceValue G) (heap : Heap G) (ns : List Nat) (k : Nat) (w' : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : G)) ∧
      Fir.run P k g (ns.map fun n => .lit (.nat n)) = .ok (erasePolyVal plan.instMap w') ∧
      lp.exportReps[i]? = some (repOf P' cert (scanFeatures P') (cert.fn g').ret) ∧
      TVR P' cert (scanFeatures P') heap
        (repOf P' cert (scanFeatures P') (cert.fn g').ret) w' value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  obtain ⟨value, heap, ns, k, w', hns, hargs, hrun', hrepGet, htvr, hrep⟩ :=
    typed_circuit_sound_goldilocks prepared lw hnc compiled physical certified bits planGrp activated
      selected hname hexp' valid signed rooted outside bound checked arguments decoded
  exact ⟨value, heap, ns, k, w', hns, hargs,
    specializeFir_export_backward hspec hexp hexp' hrun', hrepGet, htvr, hrep⟩

/-! ## 3. End-to-End Source-Level Claims for Polyvariantly Specialized Circuits -/

/-- **Accepted Goldilocks claim for a polyvariantly specialized circuit, read back at the
unspecialized source `SrcEval` (`CheckedProgram`, with stuck-source disjunct).** -/
theorem poly_typed_accepted_source_backward
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {plan : PolyPlan} {P' : Fir.Program}
    (hspec : specializeFir f.fir plan = .ok P')
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram P' cert = true)
    (hlow : TypedLower.lowerProgram P' cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {args : List (SourceValue G)} {result : Aiur.Value G}
    (acc : Accepted prepared i args result) :
    ∃ (g' : Fir.FunId) (value : SourceValue G) (heap : Heap G) (rom : Aiur.ROM G)
      (ns : List Nat) (w' : Fir.Val),
      P'.exports[i]? = some g' ∧
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : G)) ∧
      lp.exportReps[i]? = some (repOf P' cert (scanFeatures P') (cert.fn g').ret) ∧
      TVR P' cert (scanFeatures P') heap
        (repOf P' cert (scanFeatures P') (cert.fn g').ret) w' value ∧
      Aiur.Represents rom heap value result ∧
      (f.Covered c (i, ns) →
        (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k = .ok v ∧
            Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program)
              v (erasePolyVal plan.instMap w')) ∨
          ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k = .stuck) := by
  obtain ⟨g', hexp', _, _⟩ := specializeFir_export_exists hspec hexp
  obtain ⟨id, compiled, physical, dcfg, planGrp, external, entry, rom, wires, output, root, rows,
    certified, bits, activated, selected, hname, valid, signed, rooted, outside, bound, checked,
    arguments, decoded⟩ := acc
  obtain ⟨value, heap, ns, k, w', hns, hargs, hrun, hrepGet, htvr, hrep⟩ :=
    poly_typed_circuit_sound_goldilocks hspec prepared
      (typedLoweredWorld_of_natCore fieldCompatible64_goldilocks hnc hlow _ hw) hnc
      compiled physical certified bits planGrp activated selected hname hexp hexp' valid signed
      rooted outside bound checked arguments decoded
  exact ⟨g', value, heap, _, ns, w', hexp', hns, hargs, hrepGet, htvr, hrep,
    fun hcov => source_of_fir_run hf hexp hrun hcov⟩

/-- **Accepted unboxed `Nat` claim for a polyvariantly specialized circuit
(with stuck-source disjunct).** -/
theorem poly_typed_accepted_nat_backward
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {plan : PolyPlan} {P' : Fir.Program}
    (hspec : specializeFir f.fir plan = .ok P')
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram P' cert = true)
    (hlow : TypedLower.lowerProgram P' cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List G} {y : G}
    (acc : Accepted prepared i (as.map Value.field) (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val)) :
    (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val)) ∨
      ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .stuck := by
  obtain ⟨g', value, heap, rom, ns, w', _, hns, hargs, hrepGet, htvr, hrep, hsrc⟩ :=
    poly_typed_accepted_source_backward hf hspec hnc hlow prepared hw hexp acc
  have hretEq : repOf P' cert (scanFeatures P') (cert.fn g').ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, hn, rfl, hy⟩ := result_fieldNat hfn htvr hrep
  have hval : y.val = n := by rw [← hy]; exact val_natCast_lt hn
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · exact Or.inl ⟨k, v, hrun, by rw [hval]; exact Eq.trans hobs (obsV_erasePolyVal_nat plan.instMap n)⟩
  · exact Or.inr ⟨k, hstuck⟩

/-- **Accepted unboxed `Nat` claim for a polyvariantly specialized circuit, under `NeverStuck`.** -/
theorem poly_typed_accepted_nat_sound
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {plan : PolyPlan} {P' : Fir.Program}
    (hspec : specializeFir f.fir plan = .ok P')
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram P' cert = true)
    (hlow : TypedLower.lowerProgram P' cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List G} {y : G}
    (acc : Accepted prepared i (as.map Value.field) (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val))
    (hp : NeverStuck ⟨f.src, f.checked⟩ (i, as.map ZMod.val)) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) := by
  rcases poly_typed_accepted_nat_backward hf hspec hnc hlow prepared hw hexp hret hfn acc hcov with
    h | ⟨k, hk⟩
  · exact h
  · exact absurd hk (hp k)

/-- **Accepted unboxed `Nat` claim for a polyvariantly specialized circuit (`poly_typed_accepted_nat`),
with NO escape disjunct** (discharging `NeverStuck` via `Progress.checkShape`). -/
theorem poly_typed_accepted_nat
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {plan : PolyPlan} {P' : Fir.Program}
    (hspec : specializeFir f.fir plan = .ok P')
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram P' cert = true)
    (hlow : TypedLower.lowerProgram P' cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List G} {y : G}
    (acc : Accepted prepared i (as.map Value.field) (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) :=
  poly_typed_accepted_nat_sound hf hspec hnc hlow prepared hw hexp hret hfn acc hcov
    (neverStuck_of_checkShape (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape))

/-- **Accepted dedicated-enum claim for a polyvariantly specialized circuit
(with stuck-source disjunct).** -/
theorem poly_typed_accepted_enum_backward
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {plan : PolyPlan} {P' : Fir.Program}
    (hspec : specializeFir f.fir plan = .ok P')
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram P' cert = true)
    (hlow : TypedLower.lowerProgram P' cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {ind : Src.CId} (hret : lp.exportReps[i]? = some (.enum ind))
    {as : List G} {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : P'.ctors[idx]? = some entry)
    (hkey : plan.instMap.eraseKey entry.key = .src cid)
    (acc : Accepted prepared i (as.map Value.field)
      (.construct (enumQName ind) (ctorNameOf idx entry.key) []))
    (hcov : f.Covered c (i, as.map ZMod.val)) :
    (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.ctor cid [])) ∨
      ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .stuck := by
  obtain ⟨g', value, heap, rom, ns, w', _, hns, hargs, hrepGet, htvr, hrep, hsrc⟩ :=
    poly_typed_accepted_source_backward hf hspec hnc hlow prepared hw hexp acc
  have hretEq : repOf P' cert (scanFeatures P') (cert.fn g').ret = .enum ind := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨ci, rfl, hci⟩ := result_typed_enum (typedLowerProgram_inv hlow).2.1 hget htvr hrep
  have herase : erasePolyVal plan.instMap (.ctor ci []) =
      .ctor (plan.instMap.eraseCtorInfo ci) [] := by
    rw [erasePolyVal_ctor]; rfl
  have hobsEq : Fir.obsV (erasePolyVal plan.instMap (.ctor ci [])) = some (.ctor cid []) := by
    rw [herase]
    exact obs_ctor_nil (show (plan.instMap.eraseCtorInfo ci).key = .src cid by
      simp [PolyInstMap.eraseCtorInfo, hci, hkey])
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · exact Or.inl ⟨k, v, hrun, Eq.trans hobs hobsEq⟩
  · exact Or.inr ⟨k, hstuck⟩

/-- **Accepted dedicated-enum claim for a polyvariantly specialized circuit,
with NO escape disjunct.** -/
theorem poly_typed_accepted_enum
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {plan : PolyPlan} {P' : Fir.Program}
    (hspec : specializeFir f.fir plan = .ok P')
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram P' cert = true)
    (hlow : TypedLower.lowerProgram P' cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {ind : Src.CId} (hret : lp.exportReps[i]? = some (.enum ind))
    {as : List G} {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : P'.ctors[idx]? = some entry)
    (hkey : plan.instMap.eraseKey entry.key = .src cid)
    (acc : Accepted prepared i (as.map Value.field)
      (.construct (enumQName ind) (ctorNameOf idx entry.key) []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.ctor cid []) := by
  rcases poly_typed_accepted_enum_backward hf hspec hnc hlow prepared hw hexp hret hget hkey acc
      hcov with h | ⟨k, hk⟩
  · exact h
  · exact absurd hk
      (neverStuck_of_checkShape (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape) k)

end IxCC.AiurBackend.PolySpec
