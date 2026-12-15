import IxCC.Fir.PolyShape
import IxCCAiur.TypedClaim
import IxCCAiur.BigNatChainBridge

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

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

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
    rootParam := .natLt natLimit
    narrow := false }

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

/-! ## 4. Certified Polyvariant Specialization + `FirChain` + `BigNat` Composition (`S4-07`) -/

section PolyBigNat

open IxCC.AiurBackend.BigNatLower (BigNatPlan lowerProgramWithBigNat exportIsBigNat_getElem?_iff)
open IxCC.AiurBackend.BigNatWholeProof
  (BTVR BigLoweredWorld bigFast bigCoreProgram activePtrEqCands firValCtorDepth
   typed_entry_backward_sound_big typed_circuit_sound_big_goldilocks
   BTVR_bigNat_inv)
open IxCC.AiurBackend.BigNatChainBridge
  (BigBoundSoundRelative decodedTraceROM romValDepthBound groupedCircuitDepth
   typed_entry_backward_sound_big_bound_firChain_relative_of_checkReflEq
   typed_circuit_sound_big_bound_firChain_relative_goldilocks_of_checkReflEq
   typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks_of_checkReflEq)
open IxCC.AiurBackend.FirPassCompose (FirChain firChain_exports_getElem?)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (unfusedWorld checkInlineFuseDriver U32WorldSpecBounded inlineFuseDepthBound)

section PolyBigEntry

variable {F : Type} [Field F] [DecidableEq F]

/-- **Direct polyvariant + `BigNat` entry-level backward simulation (`PolyShape.specializeFir` +
`BigNatWholeProof.typed_entry_backward_sound_big`, without intermediate `FirChain` passes):**
any `EvalFn` derivation of `Prog::main<i>` on a `BigNat`-lowered polyvariantly specialized program
`P'` recovers both `Fir.evalCall` and `Fir.run` on the original unspecialized `P` returning
`erasePolyVal polyPlan.instMap w'`. -/
theorem poly_big_entry_backward_sound_direct
    {P P' : Fir.Program} {polyPlan : PolyPlan}
    (hspec : specializeFir P polyPlan = .ok P')
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {bigPlan : BigNatPlan} {world : World F}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P' cert sched lp bigPlan world)
    (hbc : bigCoreProgram P' cert bigPlan = true)
    (hexpOk : exportParamsOk P' cert = true)
    {i : Nat} {g g' : Fir.FunId}
    (hexp : P.exports[i]? = some g)
    (hexp' : P'.exports[i]? = some g')
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (qualified (entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (w' : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      Fir.evalCall P k g (ns.map fun n => .lit (.nat n)) =
        .ok (erasePolyVal polyPlan.instMap w') ∧
      Fir.run P k g (ns.map fun n => .lit (.nat n)) =
        .ok (erasePolyVal polyPlan.instMap w') ∧
      lp.exportReps[i]? =
        some (BigNatWholeProof.retBigRep cert bigPlan (bigFast P' cert) g').toBaseRep ∧
      BTVR P' cert bigPlan (bigFast P' cert) h'
        (BigNatWholeProof.retBigRep cert bigPlan (bigFast P' cert) g') w' r := by
  obtain ⟨ns, k, w', hns, hargs, hrun', hrepGet, hbtvr⟩ :=
    typed_entry_backward_sound_big fc lw hbc hexpOk hexp' ev
  have hrun : Fir.run P k g (ns.map fun n => .lit (.nat n)) =
      .ok (erasePolyVal polyPlan.instMap w') :=
    specializeFir_export_backward hspec hexp hexp' hrun'
  have heval : Fir.evalCall P k g (ns.map fun n => .lit (.nat n)) =
      .ok (erasePolyVal polyPlan.instMap w') := by
    rwa [IxCC.Fir.run_eq] at hrun
  exact ⟨ns, k, w', hns, hargs, heval, hrun, hrepGet, hbtvr⟩

/-- **Full polyvariant + `FirChain` + `BigNat` entry-level backward simulation
(`poly_big_entry_backward_sound`, `S4-07`):**
composes `PolyShape.specializeFir` (`P → P'`) with `FirPassCompose.FirChain` (`P' → P4`) and
`BigNatChainBridge.typed_entry_backward_sound_big_bound_firChain_relative_of_checkReflEq`,
recovering `Fir.evalCall P k g ... = .ok (erasePolyVal polyPlan.instMap v')` (and `Fir.run`) on
the original unspecialized program `P` with automatic `checkReflEqProgramCtorBounded` clock
discharge and zero `hclock` hypothesis. -/
theorem poly_big_entry_backward_sound
    {P P' P1 P2 P3 P4 : Fir.Program} {polyPlan : PolyPlan}
    (hspec : specializeFir P polyPlan = .ok P')
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain P' P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {bigPlan : BigNatPlan} {bindings : List (Fir.FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan world (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    {d bindSlope bindSlack valCap : Nat}
    (hBound : bigPlan.isEmpty = false → ∀ fBound chip, (fBound, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan world fBound chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {i : Nat} {g g' : Fir.FunId}
    (hexp : P.exports[i]? = some g)
    (hexp' : P'.exports[i]? = some g')
    (hplan : fuelPlan.get? g' = none)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (evN : Backward.EvalFnN world d (qualified (entryName i)) args [] r h')
    (hfuel :
      (bindSlope + 1) * d +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) * valCap +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel) :
    ∃ (ns : List Nat) (k : Nat) (v4 v' : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      Fir.run P4 k g' (ns.map fun n => .lit (.nat n)) = .ok v4 ∧
      lp.exportReps[i]? =
        some (BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g').toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h'
        (BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g') v4 r ∧
      DeadFieldErase.ValRel isDead v4 v' ∧
      Fir.evalCall P k g (ns.map fun n => .lit (.nat n)) =
        .ok (erasePolyVal polyPlan.instMap v') ∧
      Fir.run P k g (ns.map fun n => .lit (.nat n)) =
        .ok (erasePolyVal polyPlan.instMap v') ∧
      Fir.evalCall P minFuel g (ns.map fun n => .lit (.nat n)) =
        .ok (erasePolyVal polyPlan.instMap v') := by
  have hexp4 : P4.exports[i]? = some g' := (firChain_exports_getElem? hc i).trans hexp'
  obtain ⟨ns, k, v4, v', hns, hargs, _, hrun4, hrepGet, hbtvr, h0, hrel, _, hmin0⟩ :=
    typed_entry_backward_sound_big_bound_firChain_relative_of_checkReflEq hc fc lw hbc hexpOk
      hrefl hBound hEmpty hexp4 hplan (List.mem_of_getElem? hexp') hcap evN hfuel
  have hrun' : Fir.run P' k g' (ns.map fun n => .lit (.nat n)) = .ok v' := by
    rw [IxCC.Fir.run_eq]; exact h0
  have hrun : Fir.run P k g (ns.map fun n => .lit (.nat n)) =
      .ok (erasePolyVal polyPlan.instMap v') :=
    specializeFir_export_backward hspec hexp hexp' hrun'
  have heval : Fir.evalCall P k g (ns.map fun n => .lit (.nat n)) =
      .ok (erasePolyVal polyPlan.instMap v') := by
    rwa [IxCC.Fir.run_eq] at hrun
  have hminRun' : Fir.run P' minFuel g' (ns.map fun n => .lit (.nat n)) = .ok v' := by
    rw [IxCC.Fir.run_eq]; exact hmin0
  have hminEval : Fir.evalCall P minFuel g (ns.map fun n => .lit (.nat n)) =
      .ok (erasePolyVal polyPlan.instMap v') := by
    rw [← IxCC.Fir.run_eq]
    exact specializeFir_export_backward hspec hexp hexp' hminRun'
  exact ⟨ns, k, v4, v', hns, hargs, hrun4, hrepGet, hbtvr, hrel, heval, hrun, hminEval⟩

end PolyBigEntry

/-- **Direct polyvariant + `BigNat` Goldilocks circuit soundness (without `FirChain`):**
accepted Goldilocks circuit rows on a polyvariantly specialized + `BigNat`-lowered program `P'`
imply a matching `Fir.run` on the original unspecialized `P` returning
`erasePolyVal polyPlan.instMap w'`. -/
theorem poly_big_circuit_sound_direct_goldilocks
    {P P' : Fir.Program} {polyPlan : PolyPlan}
    (hspec : specializeFir P polyPlan = .ok P')
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {bigPlan : BigNatPlan}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P' cert sched lp bigPlan prepared.environment.source.world)
    (hbc : bigCoreProgram P' cert bigPlan = true)
    (hexpOk : exportParamsOk P' cert = true)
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
      Fir.run P k g (ns.map fun n => .lit (.nat n)) =
        .ok (erasePolyVal polyPlan.instMap w') ∧
      lp.exportReps[i]? =
        some (BigNatWholeProof.retBigRep cert bigPlan (bigFast P' cert) g').toBaseRep ∧
      BTVR P' cert bigPlan (bigFast P' cert) heap
        (BigNatWholeProof.retBigRep cert bigPlan (bigFast P' cert) g') w' value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result := by
  obtain ⟨value, heap, ns, k, w', hns, hargs, hrun', hrepGet, hbtvr, hrep⟩ :=
    typed_circuit_sound_big_goldilocks prepared lw hbc hexpOk compiled physical certified bits
      planGrp activated selected hname hexp' valid signed rooted outside bound checked arguments
      decoded
  exact ⟨value, heap, ns, k, w', hns, hargs,
    specializeFir_export_backward hspec hexp hexp' hrun', hrepGet, hbtvr, hrep⟩

/-- **Goldilocks polyvariant + `FirChain` + `BigNat` circuit soundness
(`poly_big_circuit_sound_firChain_goldilocks`, `S4-07`):**
accepted Goldilocks circuit rows on a polyvariantly specialized (`P → P'`) + `FirChain`-optimized
(`P' → P4`) + `BigNat`-lowered program (with optional bound external chips and automatic
`checkReflEqProgramCtorBounded` clock discharge) imply a matching `Fir.run` on the original
unspecialized program `P` returning `erasePolyVal polyPlan.instMap v'`. -/
theorem poly_big_circuit_sound_firChain_goldilocks
    {P P' P1 P2 P3 P4 : Fir.Program} {polyPlan : PolyPlan}
    (hspec : specializeFir P polyPlan = .ok P')
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain P' P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {bigPlan : BigNatPlan} {bindings : List (Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {g g' : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : P.exports[i]? = some g)
    (hexp' : P'.exports[i]? = some g')
    (hplan : fuelPlan.get? g' = none)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {args : List (SourceValue G)} {result : Aiur.Value G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ fBound chip, (fBound, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world fBound chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel) :
    ∃ (value : SourceValue G) (heap : Heap G) (ns : List Nat) (k : Nat) (v4 v' : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : G)) ∧
      Fir.run P4 k g' (ns.map fun n => .lit (.nat n)) = .ok v4 ∧
      lp.exportReps[i]? =
        some (BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g').toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap
        (BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g') v4 value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      DeadFieldErase.ValRel isDead v4 v' ∧
      Fir.run P k g (ns.map fun n => .lit (.nat n)) =
        .ok (erasePolyVal polyPlan.instMap v') ∧
      Fir.run P minFuel g (ns.map fun n => .lit (.nat n)) =
        .ok (erasePolyVal polyPlan.instMap v') := by
  have hexp4 : P4.exports[i]? = some g' := (firChain_exports_getElem? hc i).trans hexp'
  obtain ⟨value, heap, ns, k, v4, v', hns, hargs, _, hrun4, hrepGet, hbtvr, hrep, h0, hrel, _, hmin0⟩ :=
    typed_circuit_sound_big_bound_firChain_relative_goldilocks_of_checkReflEq hc prepared lw hbc
      hexpOk hrefl compiled physical certified bits groupPlan activated selected hname hexp4 hplan
      (List.mem_of_getElem? hexp') valid signed rooted outside hrows checked arguments decoded
      hBound hEmpty hfuel
  have hrun' : Fir.run P' k g' (ns.map fun n => .lit (.nat n)) = .ok v' := by
    rw [IxCC.Fir.run_eq]; exact h0
  have hminRun' : Fir.run P' minFuel g' (ns.map fun n => .lit (.nat n)) = .ok v' := by
    rw [IxCC.Fir.run_eq]; exact hmin0
  exact ⟨value, heap, ns, k, v4, v', hns, hargs, hrun4, hrepGet, hbtvr, hrep, hrel,
    specializeFir_export_backward hspec hexp hexp' hrun',
    specializeFir_export_backward hspec hexp hexp' hminRun'⟩

/-- **Goldilocks polyvariant + `FirChain` + `InlineFuse` + `BigNat` circuit soundness:**
composes `PolyShape.specializeFir` (`P → P'`) + `FirPassCompose.FirChain` (`P' → P4`) +
`InlineFuse` + `BigNatChainBridge` over Goldilocks. -/
theorem poly_big_circuit_sound_firChain_inlineFuse_goldilocks
    {P P' P1 P2 P3 P4 : Fir.Program} {polyPlan : PolyPlan}
    (hspec : specializeFir P polyPlan = .ok P')
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain P' P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (Fir.FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ f0 ∈ lpOrig.program.functions,
      BigNatWholeProof.isUnboundFnName (bindings.map Prod.fst) f0.name →
      f0 ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorld prepared.environment.source.world lpRun.program.functions) u32D)
    (hBound : bigPlan.isEmpty = false → ∀ fBound chip, (fBound, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions)
        fBound chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {g g' : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : P.exports[i]? = some g)
    (hexp' : P'.exports[i]? = some g')
    (hplan : fuelPlan.get? g' = none)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {args : List (SourceValue G)} {result : Aiur.Value G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel) :
    ∃ (value : SourceValue G) (heap : Heap G) (ns : List Nat) (k : Nat) (v4 v' : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : G)) ∧
      Fir.run P4 k g' (ns.map fun n => .lit (.nat n)) = .ok v4 ∧
      lpOrig.exportReps[i]? =
        some (BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g').toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap
        (BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g') v4 value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      DeadFieldErase.ValRel isDead v4 v' ∧
      Fir.run P k g (ns.map fun n => .lit (.nat n)) =
        .ok (erasePolyVal polyPlan.instMap v') ∧
      Fir.run P minFuel g (ns.map fun n => .lit (.nat n)) =
        .ok (erasePolyVal polyPlan.instMap v') := by
  have hexp4 : P4.exports[i]? = some g' := (firChain_exports_getElem? hc i).trans hexp'
  obtain ⟨value, heap, ns, k, v4, v', hns, hargs, _, hrun4, hrepGet, hbtvr, hrep, h0, hrel, _, hmin0⟩ :=
    typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks_of_checkReflEq hc prepared hlow
      hbc hexpOk hrefl hRunTier hRunSub hKp hdrv spec0 hBound hEmpty compiled physical certified
      bits groupPlan activated selected hname hexp4 hplan (List.mem_of_getElem? hexp') valid signed
      rooted outside bound checked arguments decoded hfuel
  have hrun' : Fir.run P' k g' (ns.map fun n => .lit (.nat n)) = .ok v' := by
    rw [IxCC.Fir.run_eq]; exact h0
  have hminRun' : Fir.run P' minFuel g' (ns.map fun n => .lit (.nat n)) = .ok v' := by
    rw [IxCC.Fir.run_eq]; exact hmin0
  exact ⟨value, heap, ns, k, v4, v', hns, hargs, hrun4, hrepGet, hbtvr, hrep, hrel,
    specializeFir_export_backward hspec hexp hexp' hrun',
    specializeFir_export_backward hspec hexp hexp' hminRun'⟩

/-- **End-to-end polyvariant + `FirChain` + `BigNat` source backward soundness (with stuck-source
disjunct):** composes `Recheck.runFir` (`Recheck.front_fir`) + `PolyShape.specializeFir` +
`FirChain` + `BigNatChainBridge` back to `SrcEval` (`CheckedProgram`) for general Ix functions. -/
theorem poly_big_accepted_source_backward
    {rcfg : Recheck.Config} {srcP : Src.Program} {rc : Recheck.Cert}
    {front : Recheck.FrontFir} (hf : Recheck.runFir rcfg srcP rc = .ok front)
    {polyPlan : PolyPlan} {P' P1 P2 P3 P4 : Fir.Program}
    (hspec : specializeFir front.fir polyPlan = .ok P')
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain P' P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {bigPlan : BigNatPlan} {bindings : List (Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {g g' : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : front.fir.exports[i]? = some g)
    (hexp' : P'.exports[i]? = some g')
    (hplan : fuelPlan.get? g' = none)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {args : List (SourceValue G)} {result : Aiur.Value G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ fBound chip, (fBound, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world fBound chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel) :
    ∃ (value : SourceValue G) (heap : Heap G) (ns : List Nat) (k : Nat) (v4 v' : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : G)) ∧
      Fir.run P4 k g' (ns.map fun n => .lit (.nat n)) = .ok v4 ∧
      lp.exportReps[i]? =
        some (BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g').toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap
        (BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g') v4 value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      DeadFieldErase.ValRel isDead v4 v' ∧
      Fir.run front.fir k g (ns.map fun n => .lit (.nat n)) =
        .ok (erasePolyVal polyPlan.instMap v') ∧
      (front.Covered rc (i, ns) →
        (∃ kSrc vSrc,
            Sem.Lang.run (⟨front.src, front.checked⟩ : CheckedProgram) (i, ns) kSrc = .ok vSrc ∧
            Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program)
              vSrc (erasePolyVal polyPlan.instMap v')) ∨
          ∃ kSrc,
            Sem.Lang.run (⟨front.src, front.checked⟩ : CheckedProgram) (i, ns) kSrc = .stuck) := by
  obtain ⟨value, heap, ns, k, v4, v', hns, hargs, hrun4, hrepGet, hbtvr, hrep, hrel, hrun0, _⟩ :=
    poly_big_circuit_sound_firChain_goldilocks hspec hc prepared lw hbc hexpOk hrefl compiled
      physical certified bits groupPlan activated selected hname hexp hexp' hplan valid signed
      rooted outside hrows checked arguments decoded hBound hEmpty hfuel
  exact ⟨value, heap, ns, k, v4, v', hns, hargs, hrun4, hrepGet, hbtvr, hrep, hrel, hrun0,
    fun hcov => source_of_fir_run hf hexp hrun0 hcov⟩

/-- **End-to-end polyvariant + `FirChain` + `BigNat` source soundness (`poly_big_accepted_source_sound`,
`S4-07`):** composes `Recheck.front_fir` + `Progress.NeverStuck` + `PolyShape.specializeFir` +
`FirChain` + `BigNatChainBridge` for general Ix functions, eliminating the `.stuck` disjunct. -/
theorem poly_big_accepted_source_sound
    {rcfg : Recheck.Config} {srcP : Src.Program} {rc : Recheck.Cert}
    {front : Recheck.FrontFir} (hf : Recheck.runFir rcfg srcP rc = .ok front)
    {polyPlan : PolyPlan} {P' P1 P2 P3 P4 : Fir.Program}
    (hspec : specializeFir front.fir polyPlan = .ok P')
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain P' P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {bigPlan : BigNatPlan} {bindings : List (Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {g g' : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : front.fir.exports[i]? = some g)
    (hexp' : P'.exports[i]? = some g')
    (hplan : fuelPlan.get? g' = none)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {args : List (SourceValue G)} {result : Aiur.Value G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ fBound chip, (fBound, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world fBound chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    (hp : ∀ ns : List Nat, args = ns.map (fun n => .field (n : G)) →
      NeverStuck ⟨front.src, front.checked⟩ (i, ns)) :
    ∃ (value : SourceValue G) (heap : Heap G) (ns : List Nat) (k : Nat) (v4 v' : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : G)) ∧
      Fir.run P4 k g' (ns.map fun n => .lit (.nat n)) = .ok v4 ∧
      lp.exportReps[i]? =
        some (BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g').toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap
        (BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g') v4 value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      DeadFieldErase.ValRel isDead v4 v' ∧
      Fir.run front.fir k g (ns.map fun n => .lit (.nat n)) =
        .ok (erasePolyVal polyPlan.instMap v') ∧
      (front.Covered rc (i, ns) →
        ∃ kSrc vSrc,
          Sem.Lang.run (⟨front.src, front.checked⟩ : CheckedProgram) (i, ns) kSrc = .ok vSrc ∧
          Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program)
            vSrc (erasePolyVal polyPlan.instMap v')) := by
  obtain ⟨value, heap, ns, k, v4, v', hns, hargs, hrun4, hrepGet, hbtvr, hrep, hrel, hrun0, hsrc⟩ :=
    poly_big_accepted_source_backward hf hspec hc prepared lw hbc hexpOk hrefl compiled physical
      certified bits groupPlan activated selected hname hexp hexp' hplan valid signed rooted
      outside hrows checked arguments decoded hBound hEmpty hfuel
  refine ⟨value, heap, ns, k, v4, v', hns, hargs, hrun4, hrepGet, hbtvr, hrep, hrel, hrun0,
    fun hcov => ?_⟩
  rcases hsrc hcov with hok | ⟨kSrc, hst⟩
  · exact hok
  · exact absurd hst (hp ns hargs kSrc)

/-- Shape-discharged variant of `poly_big_accepted_source_sound`, eliminating `NeverStuck`
directly from `Progress.checkShape`. -/
theorem poly_big_accepted_source_sound_of_shape
    {rcfg : Recheck.Config} {srcP : Src.Program} {rc : Recheck.Cert}
    {front : Recheck.FrontFir} (hf : Recheck.runFir rcfg srcP rc = .ok front)
    {polyPlan : PolyPlan} {P' P1 P2 P3 P4 : Fir.Program}
    (hspec : specializeFir front.fir polyPlan = .ok P')
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain P' P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {bigPlan : BigNatPlan} {bindings : List (Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {g g' : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : front.fir.exports[i]? = some g)
    (hexp' : P'.exports[i]? = some g')
    (hplan : fuelPlan.get? g' = none)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {args : List (SourceValue G)} {result : Aiur.Value G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ fBound chip, (fBound, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world fBound chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    {shapes : SrcShape.Cert} (hshape : checkShape front.src shapes i args.length = true) :
    ∃ (value : SourceValue G) (heap : Heap G) (ns : List Nat) (k : Nat) (v4 v' : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : G)) ∧
      Fir.run P4 k g' (ns.map fun n => .lit (.nat n)) = .ok v4 ∧
      lp.exportReps[i]? =
        some (BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g').toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap
        (BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g') v4 value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      DeadFieldErase.ValRel isDead v4 v' ∧
      Fir.run front.fir k g (ns.map fun n => .lit (.nat n)) =
        .ok (erasePolyVal polyPlan.instMap v') ∧
      (front.Covered rc (i, ns) →
        ∃ kSrc vSrc,
          Sem.Lang.run (⟨front.src, front.checked⟩ : CheckedProgram) (i, ns) kSrc = .ok vSrc ∧
          Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program)
            vSrc (erasePolyVal polyPlan.instMap v')) :=
  poly_big_accepted_source_sound hf hspec hc prepared lw hbc hexpOk hrefl compiled physical
    certified bits groupPlan activated selected hname hexp hexp' hplan valid signed rooted outside
    hrows checked arguments decoded hBound hEmpty hfuel
    (fun ns hargs =>
      neverStuck_of_checkShape (ns := ns) (by
        have hlen : ns.length = args.length := by rw [hargs, List.length_map]
        rw [hlen]; exact hshape))

/-- **End-to-end polyvariant + `FirChain` + `InlineFuse` + `BigNat` source soundness:**
composes `Recheck.front_fir` + `Progress.NeverStuck` + `PolyShape.specializeFir` + `FirChain` +
`InlineFuse` + `BigNatChainBridge` for general Ix functions. -/
theorem poly_big_accepted_source_sound_inlineFuse
    {rcfg : Recheck.Config} {srcP : Src.Program} {rc : Recheck.Cert}
    {front : Recheck.FrontFir} (hf : Recheck.runFir rcfg srcP rc = .ok front)
    {polyPlan : PolyPlan} {P' P1 P2 P3 P4 : Fir.Program}
    (hspec : specializeFir front.fir polyPlan = .ok P')
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain P' P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (Fir.FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ f0 ∈ lpOrig.program.functions,
      BigNatWholeProof.isUnboundFnName (bindings.map Prod.fst) f0.name →
      f0 ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorld prepared.environment.source.world lpRun.program.functions) u32D)
    (hBound : bigPlan.isEmpty = false → ∀ fBound chip, (fBound, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions)
        fBound chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {g g' : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : front.fir.exports[i]? = some g)
    (hexp' : P'.exports[i]? = some g')
    (hplan : fuelPlan.get? g' = none)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {args : List (SourceValue G)} {result : Aiur.Value G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    (hp : ∀ ns : List Nat, args = ns.map (fun n => .field (n : G)) →
      NeverStuck ⟨front.src, front.checked⟩ (i, ns)) :
    ∃ (value : SourceValue G) (heap : Heap G) (ns : List Nat) (k : Nat) (v4 v' : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : G)) ∧
      Fir.run P4 k g' (ns.map fun n => .lit (.nat n)) = .ok v4 ∧
      lpOrig.exportReps[i]? =
        some (BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g').toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap
        (BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g') v4 value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      DeadFieldErase.ValRel isDead v4 v' ∧
      Fir.run front.fir k g (ns.map fun n => .lit (.nat n)) =
        .ok (erasePolyVal polyPlan.instMap v') ∧
      (front.Covered rc (i, ns) →
        ∃ kSrc vSrc,
          Sem.Lang.run (⟨front.src, front.checked⟩ : CheckedProgram) (i, ns) kSrc = .ok vSrc ∧
          Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program)
            vSrc (erasePolyVal polyPlan.instMap v')) := by
  obtain ⟨value, heap, ns, k, v4, v', hns, hargs, hrun4, hrepGet, hbtvr, hrep, hrel, hrun0, _⟩ :=
    poly_big_circuit_sound_firChain_inlineFuse_goldilocks hspec hc prepared hlow hbc hexpOk hrefl
      hRunTier hRunSub hKp hdrv spec0 hBound hEmpty compiled physical certified bits groupPlan
      activated selected hname hexp hexp' hplan valid signed rooted outside bound checked
      arguments decoded hfuel
  exact ⟨value, heap, ns, k, v4, v', hns, hargs, hrun4, hrepGet, hbtvr, hrep, hrel, hrun0,
    fun hcov => source_of_fir_run_of_neverStuck hf hexp hrun0 hcov (hp ns hargs)⟩

/-- **End-to-end polyvariant + `FirChain` + `BigNat` arbitrary-precision `Nat` observation:**
when export `i` is lowered as `.bigNat` (`lp.exportIsBigNat[i]? = some true`), an accepted
Goldilocks execution produces a heap-backed `KernelPrimSpec.RepLimbs heap n value` (with
`Aiur.Represents (decodedTraceROM compiled rom) heap value result`) and proves that the
unspecialized source evaluator `SrcEval` returns `some (.nat n)` with zero escape disjunct. -/
theorem poly_big_accepted_nat_sound
    {rcfg : Recheck.Config} {srcP : Src.Program} {rc : Recheck.Cert}
    {front : Recheck.FrontFir} (hf : Recheck.runFir rcfg srcP rc = .ok front)
    {polyPlan : PolyPlan} {P' P1 P2 P3 P4 : Fir.Program}
    (hspec : specializeFir front.fir polyPlan = .ok P')
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain P' P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {bigPlan : BigNatPlan} {bindings : List (Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {g g' : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : front.fir.exports[i]? = some g)
    (hexp' : P'.exports[i]? = some g')
    (hplan : fuelPlan.get? g' = none)
    (hbig : lp.exportIsBigNat[i]? = some true)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} {result : Aiur.Value G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ fBound chip, (fBound, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world fBound chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    (hcov : front.Covered rc (i, as.map ZMod.val))
    (hp : NeverStuck ⟨front.src, front.checked⟩ (i, as.map ZMod.val)) :
    ∃ (n : Nat) (value : SourceValue G) (heap : Heap G),
      KernelPrimSpec.RepLimbs heap n value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      ∃ kSrc vSrc,
        Sem.Lang.run (⟨front.src, front.checked⟩ : CheckedProgram) (i, as.map ZMod.val) kSrc =
          .ok vSrc ∧
        Sem.Lang.obs (S := CheckedProgram) vSrc = some (.nat n) := by
  have hexp4 : P4.exports[i]? = some g' := (firChain_exports_getElem? hc i).trans hexp'
  have hretBig : BigNatWholeProof.retBigRep cert bigPlan (bigFast P4 cert) g' = .bigNat :=
    lw.lowered.elim fun _ hlowE => (exportIsBigNat_getElem?_iff hlowE hexp4).mp hbig
  obtain ⟨value, heap, ns, _, v4, v', hns, hargs, _, _, hbtvr, hrep, hrel, _, hsrc⟩ :=
    poly_big_accepted_source_backward hf hspec hc prepared lw hbc hexpOk hrefl compiled physical
      certified bits groupPlan activated selected hname hexp hexp' hplan valid signed rooted
      outside hrows checked arguments decoded hBound hEmpty hfuel
  rw [hretBig] at hbtvr
  obtain ⟨n, rfl, hlimbs⟩ := BTVR_bigNat_inv hbtvr
  have hv' : v' = .lit (.nat n) := hrel.eq_of_lit
  subst hv'
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov hp ⊢
  rcases hsrc hcov with ⟨kSrc, vSrc, hrunSrc, hobs⟩ | ⟨kSrc, hst⟩
  · exact ⟨n, value, heap, hlimbs, hrep, kSrc, vSrc, hrunSrc,
      Eq.trans hobs (obsV_erasePolyVal_nat polyPlan.instMap n)⟩
  · exact absurd hst (hp kSrc)

end PolyBigNat

/-! ## 5. Axiom Fences -/

/-- info: 'IxCC.AiurBackend.PolySpec.poly_big_entry_backward_sound_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poly_big_entry_backward_sound_direct

/-- info: 'IxCC.AiurBackend.PolySpec.poly_big_entry_backward_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poly_big_entry_backward_sound

/-- info: 'IxCC.AiurBackend.PolySpec.poly_big_circuit_sound_direct_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poly_big_circuit_sound_direct_goldilocks

/-- info: 'IxCC.AiurBackend.PolySpec.poly_big_circuit_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poly_big_circuit_sound_firChain_goldilocks

/-- info: 'IxCC.AiurBackend.PolySpec.poly_big_circuit_sound_firChain_inlineFuse_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poly_big_circuit_sound_firChain_inlineFuse_goldilocks

/-- info: 'IxCC.AiurBackend.PolySpec.poly_big_accepted_source_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poly_big_accepted_source_backward

/-- info: 'IxCC.AiurBackend.PolySpec.poly_big_accepted_source_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poly_big_accepted_source_sound

/-- info: 'IxCC.AiurBackend.PolySpec.poly_big_accepted_source_sound_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poly_big_accepted_source_sound_of_shape

/-- info: 'IxCC.AiurBackend.PolySpec.poly_big_accepted_source_sound_inlineFuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poly_big_accepted_source_sound_inlineFuse

/-- info: 'IxCC.AiurBackend.PolySpec.poly_big_accepted_nat_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poly_big_accepted_nat_sound

end IxCC.AiurBackend.PolySpec
