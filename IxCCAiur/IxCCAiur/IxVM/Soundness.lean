import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.Entry
import IxCCAiur.CompiledCert
import IxCCAiur.CompressionIntrinsics
import IxCK.Kernel.Ixon.Values
import IxCK.Kernel.Verify.Cached.Reference
import IxCK.Kernel.Verify.Cached.ReferenceUnder
import IxCK.Kernel.Verify.Cached.SilentRef
import IxCK.Kernel.Verify.Cached.FinalRef
import IxCK.Kernel.Model.Fold
import IxCK.Kernel.Model.Capstone

set_option linter.unusedTactic false

/-! # End-to-End Soundness Bridge: `IxCCAiur.CompiledCert` × `IxCK` (`IxCCAiur.IxVM.Soundness`)

Composes the certified `IxCCAiur` circuit compiler (`CompiledCert.TypedCert`,
`TypedClaim`, `CompressionIntrinsics.aliasEntry_sound_of_check`) directly with
the unmodified certified kernel's soundness capstones
(`Ix.Kernel.Cached.AcceptsRef.{strongModel, model_values, no_proof_of_False}`,
`Ix.Kernel.Model.no_proof_of_Empty_pure`, and `Ix.Kernel.Cached.AcceptsRefUnder`).

## Structure
1. **Direct pure-kernel soundness of `Entry.entryCheckSlice`**:
   - `entryCheckSlice_acceptsRef`: acceptance (`= 1`) yields an `env` with
     `Ix.Kernel.Cached.AcceptsRef .verified [] (buildSliceDecls d0..d7) env`.
   - `entryCheckSlice_strongModel`, `entryCheckSlice_model_values`,
     `entryCheckSlice_no_proof_of_False`, `entryCheckSlice_no_proof_of_Empty`:
     direct composition with `IxCK`'s graded set-theoretic model & consistency
     capstones in every set theory `V` (`Ix.Kernel.Model.SetTheory V`).
2. **Policy-parametric soundness (`AcceptsRefUnder`)**:
   - `acceptsRef_of_checkDeclsPureUnder_nil`: any accepted `checkDeclsPureUnder`
     run whose declaration stream contains no user axioms (`userAxiomsOfDecls ds = []`)
     reduces to strict `AcceptsRef` and therefore inherits `StrongModel`,
     `ValueClauses`, `no_proof_of_False`, and `no_proof_of_Empty`.
3. **End-to-end compiled circuit soundness (`CompiledCert.TypedCert` → `IxCK`)**:
   - `typedCert_ixvm_general_sound`: for ANY certified `CompiledCert.TypedCert`
     over Goldilocks whose trace rows pass `cert.plan.checkMemo` on 8 public
     claim-digest words (`d0..d7`) with unboxed return `.field 1`, source
     correspondence implies `AcceptsRef`, `StrongModel`, `ValueClauses`,
     `no_proof_of_False`, and `no_proof_of_Empty`.
   - `typedCert_ixvm_slice_sound`: concrete specialization to
     `IxCCAiur.IxVM.Entry.entryCheckSlice`.
   - `aliased_ixvm_entry_sound`: composes `CompressionIntrinsics.aliasEntry_sound_of_check`
     (for `--entry-name IxVM::verify_claim --assert-ok`, unit-returning `()`)
     with `TypedClaim.typed_entry_source_sound_checked` and `IxCK` kernel
     soundness.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`.
Every headline theorem depends strictly on `[propext, Classical.choice, Quot.sound]`
(or a subset thereof). -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.Soundness

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Ix.Kernel Ix.Kernel.Cached Ix.Kernel.Model
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Claim IxCC.AiurBackend.TypedClaim
open IxCC.AiurBackend.CompiledCert IxCC.AiurBackend.CompressionIntrinsics
open IxCC.AiurBackend.TypedRep IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld IxCC.AiurBackend.TypedGadgets IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.Progress
open IxCCAiur.IxVM.Entry

universe w

/-! ## Section 1: Pure-Kernel Soundness of `Entry.entryCheckSlice` -/

/-- **Reference acceptance of `Entry.entryCheckSlice`**: whenever
`entryCheckSlice d0..d7 = 1`, the unmodified certified kernel
`Ix.Kernel.checkDeclsPure` accepts `buildSliceDecls d0..d7` in `.verified` mode
at fuel `sliceFuel`, yielding `Ix.Kernel.Cached.AcceptsRef`. -/
theorem entryCheckSlice_acceptsRef (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h : entryCheckSlice d0 d1 d2 d3 d4 d5 d6 d7 = 1) :
    ∃ env : Env .anon,
      AcceptsRef .verified [] (buildSliceDecls d0 d1 d2 d3 d4 d5 d6 d7) env := by
  unfold entryCheckSlice at h
  dsimp only at h
  cases hchk : checkDeclsPure .verified (fueledOps .verified sliceFuel) []
      (buildSliceDecls d0 d1 d2 d3 d4 d5 d6 d7) with
  | ok env =>
    exact ⟨env, sliceFuel, hchk⟩
  | error e =>
    rw [hchk] at h
    cases h

/-- **Strong model existence for `Entry.entryCheckSlice`**: in every set theory
`V`, an accepted run yields a `StrongModel V env` of the installed environment. -/
theorem entryCheckSlice_strongModel (V : Type w) [SetTheory V]
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h : entryCheckSlice d0 d1 d2 d3 d4 d5 d6 d7 = 1) :
    ∃ env : Env .anon,
      AcceptsRef .verified [] (buildSliceDecls d0 d1 d2 d3 d4 d5 d6 d7) env ∧
      Nonempty (StrongModel V env) := by
  obtain ⟨env, hacc⟩ := entryCheckSlice_acceptsRef d0 d1 d2 d3 d4 d5 d6 d7 h
  exact ⟨env, hacc, hacc.strongModel V⟩

/-- **Public model with definition-value clauses for `Entry.entryCheckSlice`**. -/
theorem entryCheckSlice_model_values (V : Type w) [SetTheory V]
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h : entryCheckSlice d0 d1 d2 d3 d4 d5 d6 d7 = 1) :
    ∃ env : Env .anon,
      AcceptsRef .verified [] (buildSliceDecls d0 d1 d2 d3 d4 d5 d6 d7) env ∧
      ∃ M : Ix.Kernel.Model V env, ValueClauses M := by
  obtain ⟨env, hacc⟩ := entryCheckSlice_acceptsRef d0 d1 d2 d3 d4 d5 d6 d7 h
  exact ⟨env, hacc, hacc.model_values V⟩

/-- **No proof of `False` for `Entry.entryCheckSlice`**: no stored constant of
the accepted environment has type `False`. -/
theorem entryCheckSlice_no_proof_of_False (V : Type w) [SetTheory V]
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h : entryCheckSlice d0 d1 d2 d3 d4 d5 d6 d7 = 1) :
    ∃ env : Env .anon,
      AcceptsRef .verified [] (buildSliceDecls d0 d1 d2 d3 d4 d5 d6 d7) env ∧
      ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨env, hacc⟩ := entryCheckSlice_acceptsRef d0 d1 d2 d3 d4 d5 d6 d7 h
  exact ⟨env, hacc, hacc.no_proof_of_False V⟩

/-- **No proof of `Empty` for `Entry.entryCheckSlice`**: no stored constant of
the accepted environment has type `Empty`. -/
theorem entryCheckSlice_no_proof_of_Empty (V : Type w) [SetTheory V]
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h : entryCheckSlice d0 d1 d2 d3 d4 d5 d6 d7 = 1) :
    ∃ env : Env .anon,
      AcceptsRef .verified [] (buildSliceDecls d0 d1 d2 d3 d4 d5 d6 d7) env ∧
      ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨env, hacc⟩ := entryCheckSlice_acceptsRef d0 d1 d2 d3 d4 d5 d6 d7 h
  obtain ⟨F, hF⟩ := hacc
  exact ⟨env, ⟨F, hF⟩, no_proof_of_Empty_pure V rfl hF⟩

/-! ## Section 2: Bundled Kernel Consistency & Policy-Aware Soundness -/

/-- **Full kernel soundness bundle** for a reference-accepted environment `env`
in set theory `V`: reference acceptance, strong model, public model with value
clauses, no proof of `False`, and no proof of `Empty`. -/
def KernelAcceptedBundle (V : Type w) [SetTheory V]
    (ev : Evidences .anon) (ds : List (Declaration .anon)) (env : Env .anon) : Prop :=
  AcceptsRef .verified ev ds env ∧
  Nonempty (StrongModel V env) ∧
  (∃ M : Ix.Kernel.Model V env, ValueClauses M) ∧
  (∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False) ∧
  (∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False)

/-- Any `AcceptsRef .verified ev ds env` discharges the full `KernelAcceptedBundle`. -/
theorem kernelAcceptedBundle_of_acceptsRef (V : Type w) [SetTheory V]
    {ev : Evidences .anon} {ds : List (Declaration .anon)} {env : Env .anon}
    (hacc : AcceptsRef .verified ev ds env) :
    KernelAcceptedBundle V ev ds env := by
  obtain ⟨F, hF⟩ := hacc
  have hacc' : AcceptsRef .verified ev ds env := ⟨F, hF⟩
  exact ⟨hacc', hacc'.strongModel V, hacc'.model_values V,
    hacc'.no_proof_of_False V, no_proof_of_Empty_pure V rfl hF⟩

/-- Any `AcceptsRefUnder` run under any axiom policy whose declaration stream
contains no user axioms (`userAxiomsOfDecls ds = []`) discharges strict
`AcceptsRef` and the full `KernelAcceptedBundle`. -/
theorem kernelAcceptedBundle_of_acceptsRefUnder_nil (V : Type w) [SetTheory V]
    {policy : AxiomPolicy} {ev : Evidences .anon}
    {ds : List (Declaration .anon)} {env : Env .anon}
    (hnone : userAxiomsOfDecls ds = [])
    (hacc : AcceptsRefUnder policy .verified ev ds env) :
    KernelAcceptedBundle V ev ds env :=
  kernelAcceptedBundle_of_acceptsRef V ((acceptsRefUnder_iff_of_nil hnone).mp hacc)

/-- Any accepted `checkDeclsPureUnder` run at fuel `F` with no user axioms
discharges the full `KernelAcceptedBundle`. -/
theorem kernelAcceptedBundle_of_checkDeclsPureUnder_nil (V : Type w) [SetTheory V]
    {policy : AxiomPolicy} {F : Nat} {ev : Evidences .anon}
    {ds : List (Declaration .anon)} {env : Env .anon}
    (hnone : userAxiomsOfDecls ds = [])
    (hchk : checkDeclsPureUnder .verified policy (fueledOps .verified F) ev ds = .ok env) :
    KernelAcceptedBundle V ev ds env :=
  kernelAcceptedBundle_of_acceptsRefUnder_nil V hnone ⟨F, hchk⟩

/-! ## Section 3: End-to-End Compiled Circuit Soundness (`CompiledCert.TypedCert` × `IxCK`) -/

/-- **General compiled-circuit-to-kernel soundness bridge (`CompiledCert.TypedCert`)**:
for any certified `IxCCAiur` typed artifact (`cert`) over Goldilocks whose trace
rows pass `cert.plan.checkMemo` on 8 public claim-digest field elements
`as = [w0, ..., w7]` with unboxed output `.field 1`, if source acceptance
(`Sem.Lang.obs v = some (.nat 1)`) establishes a kernel reference accept for
`ClaimSpec`, then the accepted trace directly implies the full `IxCK` kernel
soundness bundle (`AcceptsRef`, `StrongModel`, `ValueClauses`,
`no_proof_of_False`, and `no_proof_of_Empty`) in every set theory `V`. -/
theorem typedCert_ixvm_general_sound (V : Type w) [SetTheory V]
    {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : IxCC.AiurBackend.Schedule.CircuitSchedule}
    {lp : LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : IxCC.Fir.FunId}
    (cert : TypedCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.field (1 : G)))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : IxCC.SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true)
    {ClaimSpec : List Nat → Evidences .anon → List (Declaration .anon) → Env .anon → Prop}
    (hSrc : ∀ k v,
      IxCC.Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v →
      IxCC.Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) →
      ∃ ev ds env, ClaimSpec (as.map ZMod.val) ev ds env ∧ AcceptsRef .verified ev ds env) :
    ∃ ev ds env,
      ClaimSpec (as.map ZMod.val) ev ds env ∧
      KernelAcceptedBundle V ev ds env := by
  have hrun := cert.accepted_fieldNat hf hexp hret hfn valid signed rooted outside bound
    checked arguments decoded hcov hshape
  have hvalOne : (1 : G).val = 1 := by
    rw [← Nat.cast_one (R := G)]
    exact IxCC.AiurBackend.Claim.val_natCast_lt (by decide)
  rw [hvalOne] at hrun
  obtain ⟨k, v, hk, hobs⟩ := hrun
  obtain ⟨ev, ds, env, hspec, hacc⟩ := hSrc k v hk hobs
  exact ⟨ev, ds, env, hspec, kernelAcceptedBundle_of_acceptsRef V hacc⟩

/-- **Concrete diagnostic slice end-to-end soundness theorem (`CompiledCert.TypedCert` →
`Entry.entryCheckSlice` → `IxCK`)**: any accepted trace for the compiled
`entryCheckSlice` circuit on 8 Goldilocks digest words `w0..w7` directly implies
that `Ix.Kernel.checkDeclsPure` accepts `buildSliceDecls w0.val .. w7.val` in
`.verified` mode, with `StrongModel V env`, `ValueClauses`, `no_proof_of_False`,
and `no_proof_of_Empty` in every set theory `V`. -/
theorem typedCert_ixvm_slice_sound (V : Type w) [SetTheory V]
    {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : IxCC.AiurBackend.Schedule.CircuitSchedule}
    {lp : LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : IxCC.Fir.FunId}
    (cert : TypedCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    (w0 w1 w2 w3 w4 w5 w6 w7 : G)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues ([w0, w1, w2, w3, w4, w5, w6, w7].map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.field (1 : G)))
    (hcov : f.Covered c (i, [w0, w1, w2, w3, w4, w5, w6, w7].map ZMod.val))
    {shapes : IxCC.SrcShape.Cert} (hshape : checkShape f.src shapes i 8 = true)
    (hSrc : ∀ k v,
      IxCC.Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram)
        (i, [w0.val, w1.val, w2.val, w3.val, w4.val, w5.val, w6.val, w7.val]) k = .ok v →
      IxCC.Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) →
      entryCheckSlice w0.val w1.val w2.val w3.val w4.val w5.val w6.val w7.val = 1) :
    ∃ env : Env .anon,
      KernelAcceptedBundle V []
        (buildSliceDecls w0.val w1.val w2.val w3.val w4.val w5.val w6.val w7.val) env := by
  have hgen := typedCert_ixvm_general_sound V hf cert hexp hret hfn
    (as := [w0, w1, w2, w3, w4, w5, w6, w7])
    valid signed rooted outside bound checked arguments decoded hcov hshape
    (ClaimSpec := fun _ ev ds _ =>
      ev = [] ∧ ds = buildSliceDecls w0.val w1.val w2.val w3.val w4.val w5.val w6.val w7.val)
    (fun k v hk hobs => by
      simp only [List.map_cons, List.map_nil] at hk
      have h1 := hSrc k v hk hobs
      obtain ⟨env, hacc⟩ := entryCheckSlice_acceptsRef
        w0.val w1.val w2.val w3.val w4.val w5.val w6.val w7.val h1
      exact ⟨[], buildSliceDecls w0.val w1.val w2.val w3.val w4.val w5.val w6.val w7.val,
        env, ⟨rfl, rfl⟩, hacc⟩)
  obtain ⟨ev, ds, env, ⟨rfl, rfl⟩, hbundle⟩ := hgen
  exact ⟨env, hbundle⟩

/-- **Aliased `--entry-name IxVM::verify_claim --assert-ok` entry-level soundness bridge**:
composes `CompressionIntrinsics.aliasEntry_sound_of_check` (unit-returning
`IxVM::verify_claim`) with `TypedClaim.typed_entry_source_sound_checked` and
`IxCK`'s `AcceptsRef` soundness bundle. -/
theorem aliased_ixvm_entry_sound (V : Type w) [SetTheory V]
    {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : IxCC.AiurBackend.Schedule.CircuitSchedule}
    {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir shapeCert = true)
    (hlow : IxCC.AiurBackend.TypedLower.lowerProgram f.fir shapeCert sched = .ok lp)
    {s : Aiur.Generic.Source G} (hw : checkTypedWorld s lp = true)
    {i : Nat} {g : IxCC.Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {spec : AliasSpec}
    (hWrap : spec.hasWrapper = true)
    (hAssert : spec.assertOk = true)
    (hTarget : spec.targetEntry = qualified (entryName i))
    (hAlias : checkAliasEntry s spec = true)
    {as : List G} {h' : Heap G} {r : SourceValue G}
    (evAlias : EvalFn s.world spec.entry (as.map Value.field) [] r h')
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : IxCC.SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true)
    {ClaimSpec : List Nat → Evidences .anon → List (Declaration .anon) → Env .anon → Prop}
    (hSrc : ∀ k v,
      IxCC.Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v →
      IxCC.Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) →
      ∃ ev ds env, ClaimSpec (as.map ZMod.val) ev ds env ∧ AcceptsRef .verified ev ds env) :
    r = .tuple [] ∧
    ∃ ev ds env,
      ClaimSpec (as.map ZMod.val) ev ds env ∧
      KernelAcceptedBundle V ev ds env := by
  have hal := aliasEntry_sound_of_check hWrap hAlias evAlias
  simp only [hAssert, ↓reduceIte, hTarget] at hal
  obtain ⟨hr, evTarget⟩ := hal
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    typed_entry_source_sound_checked hf hnc hlow fieldCompatible64_goldilocks hw hexp evTarget
      (fun ns hnsEq => by
        have hlen : ns.length = as.length := by
          have h := congrArg List.length hnsEq
          simp only [List.length_map] at h
          exact h.symm
        exact neverStuck_of_checkShape (ns := ns) (by rw [hlen]; exact hshape))
  have hretEq : repOf f.fir shapeCert (scanFeatures f.fir) (shapeCert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov hSrc ⊢
  obtain ⟨n, _, hn, rfl, hveq⟩ := htvr.fieldNat_inv hfn
  have hcast : ((n : Nat) : G) = ((1 : Nat) : G) := by
    rw [Nat.cast_one]
    exact Value.field.inj hveq.symm
  have hn1 : n = 1 := by
    have hv := congrArg ZMod.val hcast
    rwa [IxCC.AiurBackend.Claim.val_natCast_lt hn,
      IxCC.AiurBackend.Claim.val_natCast_lt (by decide)] at hv
  subst hn1
  obtain ⟨k, v, hk, hobs⟩ := hsrc hcov
  have hobs1 : IxCC.Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) :=
    Eq.trans hobs (obs_nat 1)
  obtain ⟨ev, ds, env, hspec, hacc⟩ := hSrc k v hk hobs1
  exact ⟨hr, ev, ds, env, hspec, kernelAcceptedBundle_of_acceptsRef V hacc⟩

/-- **End-to-end aliased capstone: certified aliased `--assert-ok` `.ixa` artifact
(`CompiledCert.AliasedTypedCert`, e.g. `--entry-name IxVM::verify_claim --assert-ok
--link-blake3 --witness-io`) → `IxCK` kernel soundness**:
any trace rows accepted by `cert.plan.checkMemo` on 8 Goldilocks public
claim-digest words `[d0..d7]` compose `cert.accepted_assertOk_nat` directly with
source correspondence into `KernelAcceptedBundle V ev ds env` (`AcceptsRef`,
`StrongModel V env`, `ValueClauses`, `no_proof_of_False`, and `no_proof_of_Empty`)
in every set theory `V`. -/
theorem aliasedTypedCert_ixvm_general_sound (V : Type w) [SetTheory V]
    {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : IxCC.AiurBackend.Schedule.CircuitSchedule}
    {lp : LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : IxCC.Fir.FunId}
    (cert : AliasedTypedCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hAssert : cert.spec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {d0 d1 d2 d3 d4 d5 d6 d7 : G} {result : Aiur.Value G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result)
    (hcov : f.Covered c (i, [d0, d1, d2, d3, d4, d5, d6, d7].map ZMod.val))
    {shapes : IxCC.SrcShape.Cert} (hshape : checkShape f.src shapes i 8 = true)
    {ClaimSpec : List Nat → Evidences .anon → List (Declaration .anon) → Env .anon → Prop}
    (hSrc : ∀ k v,
      IxCC.Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram)
        (i, [d0, d1, d2, d3, d4, d5, d6, d7].map ZMod.val) k = .ok v →
      IxCC.Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) →
      ∃ ev ds env, ClaimSpec ([d0, d1, d2, d3, d4, d5, d6, d7].map ZMod.val) ev ds env ∧
        AcceptsRef .verified ev ds env) :
    ∃ ev ds env,
      ClaimSpec ([d0, d1, d2, d3, d4, d5, d6, d7].map ZMod.val) ev ds env ∧
      KernelAcceptedBundle V ev ds env := by
  obtain ⟨k, v, hk, hobs⟩ :=
    cert.accepted_assertOk_nat hf hAssert hexp hret hfn valid signed rooted outside bound
      checked arguments decoded hcov hshape
  obtain ⟨ev, ds, env, hspec, hacc⟩ := hSrc k v hk hobs
  exact ⟨ev, ds, env, hspec, kernelAcceptedBundle_of_acceptsRef V hacc⟩

/-- **Concrete specialization to aliased `Entry.entryCheckSlice`**:
accepted trace rows for an `AliasedTypedCert` (`--entry-name IxVM::verify_claim --assert-ok`)
whose source corresponds to `Entry.entryCheckSlice` directly imply `AcceptsRef`,
`StrongModel V env`, `ValueClauses`, `no_proof_of_False`, and `no_proof_of_Empty`
for `buildSliceDecls d0.val .. d7.val`. -/
theorem aliasedTypedCert_ixvm_slice_sound (V : Type w) [SetTheory V]
    {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {shapeCert : IxCC.Fir.Shape.ShapeCert} {sched : IxCC.AiurBackend.Schedule.CircuitSchedule}
    {lp : LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : IxCC.Fir.FunId}
    (cert : AliasedTypedCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hAssert : cert.spec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {d0 d1 d2 d3 d4 d5 d6 d7 : G} {result : Aiur.Value G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result)
    (hcov : f.Covered c (i, [d0, d1, d2, d3, d4, d5, d6, d7].map ZMod.val))
    {shapes : IxCC.SrcShape.Cert} (hshape : checkShape f.src shapes i 8 = true)
    (hSlice : ∀ k v,
      IxCC.Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram)
        (i, [d0, d1, d2, d3, d4, d5, d6, d7].map ZMod.val) k = .ok v →
      IxCC.Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) →
      entryCheckSlice d0.val d1.val d2.val d3.val d4.val d5.val d6.val d7.val = 1) :
    ∃ env : Env .anon,
      KernelAcceptedBundle V []
        (buildSliceDecls d0.val d1.val d2.val d3.val d4.val d5.val d6.val d7.val) env := by
  have hgen := aliasedTypedCert_ixvm_general_sound V hf cert hAssert hexp hret hfn
    valid signed rooted outside bound checked arguments decoded hcov hshape
    (ClaimSpec := fun _ ev ds _ =>
      ev = [] ∧ ds = buildSliceDecls d0.val d1.val d2.val d3.val d4.val d5.val d6.val d7.val)
    (fun k v hk hobs => by
      obtain ⟨env, hacc⟩ := entryCheckSlice_acceptsRef _ _ _ _ _ _ _ _ (hSlice k v hk hobs)
      exact ⟨[], buildSliceDecls d0.val d1.val d2.val d3.val d4.val d5.val d6.val d7.val,
        env, ⟨rfl, rfl⟩, hacc⟩)
  obtain ⟨ev, ds, env, ⟨rfl, rfl⟩, hbundle⟩ := hgen
  exact ⟨env, hbundle⟩

/-! ## Section 4: Full `ClaimVerify` Kernel Soundness Bridge -/

/-- Model and consistency soundness bundle for any accepted certified-kernel
environment `env` in set theory `V` (covering both `preAnnotated = false` and
Ixon v5 `BinderBlock` `preAnnotated = true` runs via `FinalCheck`). -/
def KernelModelBundle (V : Type w) [SetTheory V] (env : Env .anon) : Prop :=
  Nonempty (StrongModel V env) ∧
  (∃ M : Ix.Kernel.Model V env, ValueClauses M) ∧
  (∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False) ∧
  (∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False)

/-- Any `Model.EnvModelT V .verified env` discharges `KernelModelBundle V env`. -/
theorem kernelModelBundle_of_envModelT (V : Type w) [SetTheory V]
    {env : Env .anon} (h : EnvModelT V .verified env) :
    KernelModelBundle V env := by
  obtain ⟨⟨mp, _⟩, _⟩ := h
  let sm : StrongModel V env := ⟨mp⟩
  exact ⟨⟨sm⟩, ⟨sm.model, sm.valueClauses⟩,
    fun c hc hty => no_constant_of_False mp c hc hty,
    fun c hc hty => no_constant_of_Empty mp c hc hty⟩

/-- Whenever `ClaimVerify.runCertifiedKernelTrie pre ev ds = some (ctx, env)`,
the shard-immutable `FinalEnv` kernel establishes `FinalTrieInv ctx.trie ∧
FinalEnvAgree env ctx ∧ RecCtorsResolved env ∧ EnvModelT V .verified env`. -/
theorem runCertifiedKernelTrie_envModelT (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon}
    (h : ClaimVerify.runCertifiedKernelTrie pre ev ds = some (ctx, env)) :
    FinalTrieInv ctx.trie ∧ FinalEnvAgree env ctx ∧ RecCtorsResolved env ∧
    EnvModelT V .verified env := by
  unfold ClaimVerify.runCertifiedKernelTrie at h
  cases hplan : ClaimVerify.planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => rw [hplan] at h; cases h
  | some planned =>
    rw [hplan] at h
    dsimp only at h
    cases hchk : checkDeclsTrieFinalWithFinal ClaimVerify.claimKernelFuel pre ev planned ds with
    | error _ => rw [hchk] at h; cases h
    | ok res =>
      rw [hchk] at h
      cases h
      exact checkDeclsTrieFinalWithFinal_envModelT hchk

/-- Any accepted `ClaimVerify.runCertifiedKernelTrie` yields the full `IxCK`
model & consistency soundness bundle (`StrongModel`, `ValueClauses`,
`no_proof_of_False`, `no_proof_of_Empty`) in every set theory `V`, for any
`preAnnotated : Bool`. -/
theorem runCertifiedKernelTrie_bundle (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {res : FinalEnv .anon × Env .anon}
    (h : ClaimVerify.runCertifiedKernelTrie pre ev ds = some res) :
    KernelModelBundle V res.2 := by
  cases res with
  | mk _ env =>
    exact kernelModelBundle_of_envModelT V (runCertifiedKernelTrie_envModelT V h).2.2.2

private theorem absurd_zero_eq_one {P : Prop} (h : (0 : Nat) = 1) : P :=
  nomatch h

/-! ## Section 5: Axiom Hygiene Guards (`[propext, Classical.choice, Quot.sound]` only) -/

/--
info: 'IxCCAiur.IxVM.Soundness.runCertifiedKernelTrie_bundle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms runCertifiedKernelTrie_bundle

/--
info: 'IxCCAiur.IxVM.Soundness.entryCheckSlice_acceptsRef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms entryCheckSlice_acceptsRef

/--
info: 'IxCCAiur.IxVM.Soundness.entryCheckSlice_strongModel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms entryCheckSlice_strongModel

/--
info: 'IxCCAiur.IxVM.Soundness.entryCheckSlice_no_proof_of_False' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms entryCheckSlice_no_proof_of_False

/--
info: 'IxCCAiur.IxVM.Soundness.kernelAcceptedBundle_of_checkDeclsPureUnder_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kernelAcceptedBundle_of_checkDeclsPureUnder_nil

/--
info: 'IxCCAiur.IxVM.Soundness.typedCert_ixvm_general_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typedCert_ixvm_general_sound

/--
info: 'IxCCAiur.IxVM.Soundness.typedCert_ixvm_slice_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typedCert_ixvm_slice_sound

/--
info: 'IxCCAiur.IxVM.Soundness.aliased_ixvm_entry_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms aliased_ixvm_entry_sound

/--
info: 'IxCCAiur.IxVM.Soundness.aliasedTypedCert_ixvm_general_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms aliasedTypedCert_ixvm_general_sound

/--
info: 'IxCCAiur.IxVM.Soundness.aliasedTypedCert_ixvm_slice_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms aliasedTypedCert_ixvm_slice_sound

private theorem runCertifiedKernelTrie_findEq (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon}
    (h : ClaimVerify.runCertifiedKernelTrie pre ev ds = some (ctx, env)) :
    ∀ k, finalFind? ctx.trie k = env.find? k := by
  unfold ClaimVerify.runCertifiedKernelTrie at h
  cases hplan : ClaimVerify.planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => rw [hplan] at h; cases h
  | some planned =>
    rw [hplan] at h; dsimp only at h
    cases hchk : checkDeclsTrieFinalWithFinal ClaimVerify.claimKernelFuel pre ev planned ds with
    | error _ => rw [hchk] at h; cases h
    | ok res =>
      rw [hchk] at h
      obtain rfl := Option.some.inj h
      unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal at hchk
      dsimp only at hchk
      have htriEq : mkFinalTrieFrom (md := .anon) Env.empty planned = mkFinalTrie planned := rfl
      have hlenEmpty : (Env.empty (md := .anon)).consts.length = 0 := rfl
      have hcEmpty : (Env.empty (md := .anon)).consts = [] := rfl
      rw [htriEq, hlenEmpty, hcEmpty] at hchk
      simp only [addedRecCtorsOkIdx, listHasNatOpRoleFO, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hchk
      cases hloop : checkDeclsTrieFinalLoop ClaimVerify.claimKernelFuel pre ev
          (mkFinalEnvWith true (mkFinalTrie planned) 0, 0, Env.empty) ds with
      | error _ => rw [hloop] at hchk; cases hchk
      | ok fin =>
        obtain ⟨ctx', limit', env'⟩ := fin
        rw [hloop] at hchk; dsimp only at hchk
        cases hlim : Nat.beq limit' planned.length with
        | false => rw [hlim] at hchk; simp at hchk
        | true =>
          rw [hlim] at hchk
          simp only [↓reduceIte] at hchk
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
          have hlimEq : limit' = planned.length := (natBeq_eq_true limit' planned.length).mp hlim
          subst hlimEq
          have hinv := mkFinalTrie_inv planned
          have hag0 := mkFinalTrie_agree planned
          have hcaps0 := FinalCapsMatch.mkFinalEnvWith (natOps := true) hag0
          have hnlaEnd : NoLateAux (mkFinalTrie planned) planned.length :=
            NoLateAux.of_bound (fun _ _ _ hf => mkFinalTrie_bound planned hf)
          obtain ⟨htEq, _, _, hag', _, _, _, _, _⟩ :=
            checkDeclsTrieFinalLoop_envModelTU (V := V) hinv hag0 hnlaEnd hcaps0
              RecCtorsResolved.empty (PrimEnableValid.none _) EnvModelTU.empty hloop
          intro k
          rw [htEq]
          have hidx := hag' k
          rw [← hidx]
          unfold finalFind? indexedFind?
          dsimp only [mkFinalEnv, mkFinalEnvWith, mkFinalEnvWithPrim]
          cases hf : (mkFinalTrie planned).find? k with
          | none => rfl
          | some p =>
            obtain ⟨c, _⟩ := p
            have hle : c ≤ planned.length := mkFinalTrie_bound planned hf
            simp [hle]

private theorem env_nonempty_of_finalFind?_isSome {ctx : FinalEnv .anon} {env : Env .anon}
    {k : Key .anon} (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (h : (finalFind? ctx.trie k).isSome = true) : env.consts ≠ [] := by
  rw [hfind k] at h
  intro hemp
  cases env with
  | mk consts =>
    dsimp only at hemp
    subst hemp
    simp [Env.find?] at h

private theorem seedStored_env_nonempty {rt : IxonWire.WRoleTable} {st : ClaimVerify.LoadedEnv}
    {ctx : FinalEnv .anon} {env : Env .anon} {addr : Wire.DigestWords}
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hseed : ClaimVerify.seedStored rt blake3PureWords st ctx.trie addr = true) :
    env.consts ≠ [] := by
  unfold ClaimVerify.seedStored at hseed
  cases hlk : ClaimVerify.constTrieLookup st.consts addr with
  | none => rw [hlk] at hseed; exact nomatch hseed
  | some lc =>
    rw [hlk] at hseed; dsimp only at hseed
    cases hinfo : lc.c.info with
    | muts ms =>
      rw [hinfo] at hseed
      cases ms with
      | nil => exact nomatch hseed
      | cons m rest =>
        unfold ClaimVerify.seedMutsStored at hseed
        dsimp only at hseed
        cases hs : (finalFind? ctx.trie
            (IxonWire.keyOfAddr rt (ClaimVerify.mutMemberProjAddr blake3PureWords addr 0 m))).isSome with
        | false => rw [hs] at hseed; exact nomatch hseed
        | true => exact env_nonempty_of_finalFind?_isSome hfind hs
    | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfo] at hseed
      exact env_nonempty_of_finalFind?_isSome hfind hseed

private theorem seedsStored_cons_env_nonempty {rt : IxonWire.WRoleTable}
    {st : ClaimVerify.LoadedEnv} {ctx : FinalEnv .anon} {env : Env .anon}
    {a : Wire.DigestWords} {rest : List Wire.DigestWords}
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hseeds : ClaimVerify.seedsStored rt blake3PureWords st ctx.trie (a :: rest) = true) :
    env.consts ≠ [] := by
  unfold ClaimVerify.seedsStored at hseeds
  cases h1 : ClaimVerify.seedStored rt blake3PureWords st ctx.trie a with
  | false => rw [h1] at hseeds; exact nomatch hseeds
  | true => exact seedStored_env_nonempty hfind h1

private theorem prepareCheckStore_selfContained_seeds_ne_nil
    {s : Store} {validator : Nat} {payload : Wire.ByteList}
    {rt : IxonWire.WRoleTable} {st : ClaimVerify.LoadedEnv} {seeds : List Wire.DigestWords}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    (hp : prepareCheckStore s validator payload =
      some (.selfContained rt st seeds ds ev preOk)) :
    seeds ≠ [] := by
  unfold prepareCheckStore at hp
  repeat any_goals (first | split at hp | (dsimp only at hp; split at hp))
  all_goals cases hp
  simp

private theorem prepareCheckEnvStore_selfContained_seeds_ne_nil
    {s : Store} {validator : Nat} {payload : Wire.ByteList}
    {rt : IxonWire.WRoleTable} {st : ClaimVerify.LoadedEnv} {seeds : List Wire.DigestWords}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    (hp : prepareCheckEnvStore s validator payload =
      some (.selfContained rt st seeds ds ev preOk)) :
    seeds ≠ [] := by
  unfold prepareCheckEnvStore at hp
  repeat any_goals (first | split at hp | (dsimp only at hp; split at hp))
  all_goals cases hp
  have hne : ∀ xs : Wire.DigestWordsList, xs ≠ .nil → Wire.digestWordsListToList xs ≠ [] := by
    intro xs hx
    cases xs with
    | nil => exact absurd rfl hx
    | cons _ _ => simp [Wire.digestWordsListToList]
  exact hne _ ‹_ ≠ Wire.DigestWordsList.nil›

private theorem checkEvalEnvPair_env_nonempty {ctx : FinalEnv .anon} {env : Env .anon}
    {inKey outKey : Key .anon}
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (h : ClaimVerify.checkEvalEnvPair ctx inKey outKey = 1) :
    env.consts ≠ [] := by
  unfold ClaimVerify.checkEvalEnvPair at h
  cases hin : finalFind? ctx.trie inKey with
  | none =>
    rw [hin] at h
    dsimp only [ClaimVerify.evalInputConst?] at h
    exact absurd_zero_eq_one h
  | some _ =>
    exact env_nonempty_of_finalFind?_isSome hfind (by rw [hin]; rfl)

private theorem strLitSupported_env_nonempty {env : Env .anon}
    (h : strLitSupported env = true) : env.consts ≠ [] := by
  intro hemp
  cases env with
  | mk consts =>
    dsimp only at hemp
    subst hemp
    simp [strLitSupported, natLitSupported, natIndOk, Env.find?] at h

/-- Self-contained `Check` soundness over pure `Store`: delivers a strictly non-empty
certified kernel environment (`env.consts ≠ []`) satisfying `KernelModelBundle V env`.
For full claim-decoded, seed-authenticated soundness, see `VerifySemantics`. -/
theorem verifyCheckStore_selfContained_sound (V : Type w) [SetTheory V]
    {s : Store} {validator : Nat} {payload : Wire.ByteList}
    (h : verifyCheckStore s validator payload = 1)
    (hNoAsm : checkStoreFrontier s validator payload = none) :
    ∃ env, env.consts ≠ [] ∧ KernelModelBundle V env := by
  unfold verifyCheckStore at h
  cases hp : prepareCheckStore s validator payload with
  | none => rw [hp] at h; exact absurd_zero_eq_one h
  | some p =>
    cases p with
    | selfContained rt st seeds ds ev preOk =>
      rw [hp] at h; dsimp only at h
      have hne := prepareCheckStore_selfContained_seeds_ne_nil hp
      cases seeds with
      | nil => exact absurd rfl hne
      | cons a rest =>
        cases hk : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
        | none => rw [hk] at h; exact absurd_zero_eq_one h
        | some res =>
          obtain ⟨ctx, env⟩ := res
          rw [hk] at h; dsimp only at h
          cases hs : ClaimVerify.seedsStored rt blake3PureWords st ctx.trie (a :: rest) with
          | false => rw [hs] at h; exact absurd_zero_eq_one h
          | true =>
            exact ⟨env, seedsStored_cons_env_nonempty (runCertifiedKernelTrie_findEq V hk) hs,
              runCertifiedKernelTrie_bundle V hk⟩
    | compositional rt st _ =>
      have hsome : checkStoreFrontier s validator payload = some (rt, st) := by
        unfold checkStoreFrontier; rw [hp]
      rw [hNoAsm] at hsome; cases hsome

/-- Self-contained `CheckEnv` soundness over pure `Store`: delivers a strictly non-empty
certified kernel environment (`env.consts ≠ []`) satisfying `KernelModelBundle V env`. -/
theorem verifyCheckEnvStore_selfContained_sound (V : Type w) [SetTheory V]
    {s : Store} {validator : Nat} {payload : Wire.ByteList}
    (h : verifyCheckEnvStore s validator payload = 1)
    (hNoAsm : checkEnvStoreFrontier s validator payload = none) :
    ∃ env, env.consts ≠ [] ∧ KernelModelBundle V env := by
  unfold verifyCheckEnvStore at h
  cases hp : prepareCheckEnvStore s validator payload with
  | none => rw [hp] at h; exact absurd_zero_eq_one h
  | some p =>
    cases p with
    | selfContained rt st seeds ds ev preOk =>
      rw [hp] at h; dsimp only at h
      have hne := prepareCheckEnvStore_selfContained_seeds_ne_nil hp
      cases seeds with
      | nil => exact absurd rfl hne
      | cons a rest =>
        cases hk : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
        | none => rw [hk] at h; exact absurd_zero_eq_one h
        | some res =>
          obtain ⟨ctx, env⟩ := res
          rw [hk] at h; dsimp only at h
          cases hs : ClaimVerify.seedsStored rt blake3PureWords st ctx.trie (a :: rest) with
          | false => rw [hs] at h; exact absurd_zero_eq_one h
          | true =>
            exact ⟨env, seedsStored_cons_env_nonempty (runCertifiedKernelTrie_findEq V hk) hs,
              runCertifiedKernelTrie_bundle V hk⟩
    | compositional rt st _ =>
      have hsome : checkEnvStoreFrontier s validator payload = some (rt, st) := by
        unfold checkEnvStoreFrontier; rw [hp]
      rw [hNoAsm] at hsome; cases hsome

/-- Self-contained `Eval` soundness over pure `Store`: delivers a strictly non-empty
certified kernel environment (`env.consts ≠ []`) satisfying `KernelModelBundle V env`. -/
theorem verifyEvalStore_selfContained_sound (V : Type w) [SetTheory V]
    {s : Store} {validator : Nat} {payload : Wire.ByteList}
    (h : verifyEvalStore s validator payload = 1)
    (hNoAsm : evalStoreFrontier s validator payload = none) :
    ∃ env, env.consts ≠ [] ∧ KernelModelBundle V env := by
  unfold verifyEvalStore at h
  cases hp : prepareEvalStore s validator payload with
  | none => rw [hp] at h; exact absurd_zero_eq_one h
  | some p =>
    rw [hp] at h; dsimp only at h
    cases hk0 : p.kernel with
    | selfContained _ _ _ ds ev preOk =>
      rw [hk0] at h; dsimp only at h
      cases hk : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
      | none => rw [hk] at h; exact absurd_zero_eq_one h
      | some res =>
        obtain ⟨ctx, env⟩ := res
        rw [hk] at h; dsimp only at h
        exact ⟨env, checkEvalEnvPair_env_nonempty (runCertifiedKernelTrie_findEq V hk) h,
          runCertifiedKernelTrie_bundle V hk⟩
    | compositional rt st _ =>
      have hsome : evalStoreFrontier s validator payload = some (rt, st) := by
        unfold evalStoreFrontier; rw [hp]; dsimp only; rw [hk0]
      rw [hNoAsm] at hsome; cases hsome

/-- `Binding` soundness over pure `Store`: delivers a strictly non-empty certified kernel
environment (`env.consts ≠ []`, via `hasStr = true`) satisfying `KernelModelBundle V env`. -/
theorem verifyBindingStore_sound (V : Type w) [SetTheory V]
    {s : Store} {validator : Nat} {payload : Wire.ByteList}
    (h : verifyBindingStore s validator payload = 1) :
    ∃ env, env.consts ≠ [] ∧ KernelModelBundle V env := by
  unfold verifyBindingStore at h
  repeat any_goals (first | split at h | exact absurd_zero_eq_one h | (dsimp only at h; split at h))
  all_goals
    have hrun := ‹ClaimVerify.runCertifiedKernelTrie _ _ _ = some _›
    have hstr := ‹FinalEnv.hasStr _ = true›
    have hEm := runCertifiedKernelTrie_envModelT V hrun
    have hStr : strLitSupported _ = true := hEm.2.1.hasStr.symm.trans hstr
    exact ⟨_, strLitSupported_env_nonempty hStr, kernelModelBundle_of_envModelT V hEm.2.2.2⟩

/-- Self-contained accepted kernel claims authenticate their claim bytes and header and yield
a strictly non-empty (`env.consts ≠ []`) certified kernel environment satisfying
`KernelModelBundle V env` (never satisfied by `Env.empty`). For full claim-decoded,
seed-authenticated, and sharded soundness, see `VerifySemantics` and `ConditionalSound`. -/
theorem verify_selfContained_kernel_sound (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind :
      let hdr := Wire.parseClaimHeader p.claim
      hdr.kind = .eval ∨ hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .binding)
    (hNoAsm : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = none) :
    blake3PureWords p.claim = ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ ∧
    (Wire.parseClaimHeader p.claim).ok = true ∧
    ∃ env, env.consts ≠ [] ∧ KernelModelBundle V env := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => rw [hrc] at h; exact absurd_zero_eq_one h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb
    subst hcb
    dsimp only at hKind
    cases hok : (Wire.parseClaimHeader p.claim).ok with
    | false => rw [hok] at h; exact absurd_zero_eq_one h
    | true =>
      rw [hok] at h; dsimp only at h
      refine ⟨hhash, rfl, ?_⟩
      rcases hKind with hk | hk | hk | hk <;> (rw [hk] at h; dsimp only at h)
      · exact verifyEvalStore_selfContained_sound V h (by
          unfold claimStoreFrontier at hNoAsm
          rw [hrc] at hNoAsm; dsimp only at hNoAsm
          rw [hok] at hNoAsm; dsimp only at hNoAsm
          rw [hk] at hNoAsm; exact hNoAsm)
      · exact verifyCheckStore_selfContained_sound V h (by
          unfold claimStoreFrontier at hNoAsm
          rw [hrc] at hNoAsm; dsimp only at hNoAsm
          rw [hok] at hNoAsm; dsimp only at hNoAsm
          rw [hk] at hNoAsm; exact hNoAsm)
      · exact verifyCheckEnvStore_selfContained_sound V h (by
          unfold claimStoreFrontier at hNoAsm
          rw [hrc] at hNoAsm; dsimp only at hNoAsm
          rw [hok] at hNoAsm; dsimp only at hNoAsm
          rw [hk] at hNoAsm; exact hNoAsm)
      · exact verifyBindingStore_sound V h

/--
info: 'IxCCAiur.IxVM.Soundness.verify_selfContained_kernel_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verify_selfContained_kernel_sound

/-! ## Section 6: Shared Step-Driver Equivalence (`W1 S8-a`, `D8 §2.9` & `E6`) -/

/-- Well-formedness of disabled primitive-family capability caches on `ctx`:
whenever a non-`Nat` primitive family is disabled in `ctx.prim`, its cached
constructor/helper support flag is `false`. -/
def FinalEnvCapsWF {md : Mode} (ctx : FinalEnv md) : Prop :=
  (ctx.prim.int = false → ctx.hasIntCtors = false) ∧
  (ctx.prim.bitVec = false → ctx.hasBoolCtors = false) ∧
  (ctx.prim.str = false → ctx.hasStrToBA = false) ∧
  (ctx.prim.str = false → ctx.hasStrDecEq = false)

theorem FinalEnvCapsWF.mkFinalEnvWith {md : Mode} (natOps : Bool)
    (final : FinalTrie md) (limit : Nat) :
    FinalEnvCapsWF (mkFinalEnvWith natOps final limit) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem FinalEnvCapsWF.mkFinalEnv {md : Mode} (final : FinalTrie md) (limit : Nat) :
    FinalEnvCapsWF (mkFinalEnv final limit) :=
  FinalEnvCapsWF.mkFinalEnvWith true final limit

theorem FinalEnvCapsWF.of_mkFinalEnvWithPrim {md : Mode} (prim : PrimEnable)
    (final : FinalTrie md) (limit : Nat) :
    FinalEnvCapsWF (mkFinalEnvWithPrim prim final limit) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold mkFinalEnvWithPrim FinalEnv.prim at h
    unfold mkFinalEnvWithPrim FinalEnv.hasIntCtors
    dsimp only at h ⊢; rw [h]; rfl
  · unfold mkFinalEnvWithPrim FinalEnv.prim at h
    unfold mkFinalEnvWithPrim FinalEnv.hasBoolCtors
    dsimp only at h ⊢; rw [h]; rfl
  · unfold mkFinalEnvWithPrim FinalEnv.prim at h
    unfold mkFinalEnvWithPrim FinalEnv.hasStrToBA
    dsimp only at h ⊢; rw [h]; rfl
  · unfold mkFinalEnvWithPrim FinalEnv.prim at h
    unfold mkFinalEnvWithPrim FinalEnv.hasStrDecEq
    dsimp only at h ⊢; rw [h]; rfl

/-- Two `FinalEnv` values agree on their shard trie and all nine capability projections
and satisfy `FinalEnvCapsWF` (bridging `EnvCaps.basic` of `mkFinalEnv` and
`EnvCaps.withPrim PrimEnable.none` of `mkFinalEnvWithPrim PrimEnable.none`, settling
`D8` Experiment `E6` / `Q5`). -/
structure FinalEnvCapsEquiv {md : Mode} (ctx₁ ctx₂ : FinalEnv md) : Prop where
  trie : ctx₁.trie = ctx₂.trie
  hasNat : ctx₁.hasNat = ctx₂.hasNat
  hasStr : ctx₁.hasStr = ctx₂.hasStr
  hasPUnit : ctx₁.hasPUnit = ctx₂.hasPUnit
  prim : ctx₁.prim = ctx₂.prim
  hasIntCtors : ctx₁.hasIntCtors = ctx₂.hasIntCtors
  hasBoolCtors : ctx₁.hasBoolCtors = ctx₂.hasBoolCtors
  hasStrToBA : ctx₁.hasStrToBA = ctx₂.hasStrToBA
  hasStrDecEq : ctx₁.hasStrDecEq = ctx₂.hasStrDecEq
  natOps : ctx₁.natOps = ctx₂.natOps
  wf₁ : FinalEnvCapsWF ctx₁
  wf₂ : FinalEnvCapsWF ctx₂

namespace FinalEnvCapsEquiv

theorem symm {md : Mode} {ctx₁ ctx₂ : FinalEnv md} (h : FinalEnvCapsEquiv ctx₁ ctx₂) :
    FinalEnvCapsEquiv ctx₂ ctx₁ :=
  ⟨h.trie.symm, h.hasNat.symm, h.hasStr.symm, h.hasPUnit.symm, h.prim.symm,
   h.hasIntCtors.symm, h.hasBoolCtors.symm, h.hasStrToBA.symm, h.hasStrDecEq.symm, h.natOps.symm,
   h.wf₂, h.wf₁⟩

theorem trans {md : Mode} {ctx₁ ctx₂ ctx₃ : FinalEnv md}
    (h₁ : FinalEnvCapsEquiv ctx₁ ctx₂) (h₂ : FinalEnvCapsEquiv ctx₂ ctx₃) :
    FinalEnvCapsEquiv ctx₁ ctx₃ :=
  ⟨h₁.trie.trans h₂.trie, h₁.hasNat.trans h₂.hasNat, h₁.hasStr.trans h₂.hasStr,
   h₁.hasPUnit.trans h₂.hasPUnit, h₁.prim.trans h₂.prim, h₁.hasIntCtors.trans h₂.hasIntCtors,
   h₁.hasBoolCtors.trans h₂.hasBoolCtors, h₁.hasStrToBA.trans h₂.hasStrToBA,
   h₁.hasStrDecEq.trans h₂.hasStrDecEq, h₁.natOps.trans h₂.natOps, h₁.wf₁, h₂.wf₂⟩

/-- `D8` Experiment `E6` / `Q5`: every projection of `mkFinalEnv final limit` agrees
definitionally with `mkFinalEnvWithPrim PrimEnable.none final limit`. -/
theorem mkFinalEnv_mkFinalEnvWithPrim_none {md : Mode} (final : FinalTrie md) (limit : Nat) :
    FinalEnvCapsEquiv (mkFinalEnv final limit) (mkFinalEnvWithPrim PrimEnable.none final limit) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   FinalEnvCapsWF.mkFinalEnv final limit,
   FinalEnvCapsWF.of_mkFinalEnvWithPrim PrimEnable.none final limit⟩

private theorem wf_disableNatOps {md : Mode} {ctx : FinalEnv md} (hwf : FinalEnvCapsWF ctx) :
    FinalEnvCapsWF (disableNatOpsFinalEnv ctx) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [disableNatOpsFinalEnv_prim] at h; rw [disableNatOpsFinalEnv_hasIntCtors]; exact hwf.1 h
  · rw [disableNatOpsFinalEnv_prim] at h; rw [disableNatOpsFinalEnv_hasBoolCtors]; exact hwf.2.1 h
  · rw [disableNatOpsFinalEnv_prim] at h; rw [disableNatOpsFinalEnv_hasStrToBA]; exact hwf.2.2.1 h
  · rw [disableNatOpsFinalEnv_prim] at h; rw [disableNatOpsFinalEnv_hasStrDecEq]; exact hwf.2.2.2 h

theorem disableNatOps {md : Mode} {ctx₁ ctx₂ : FinalEnv md} (h : FinalEnvCapsEquiv ctx₁ ctx₂) :
    FinalEnvCapsEquiv (disableNatOpsFinalEnv ctx₁) (disableNatOpsFinalEnv ctx₂) where
  trie := by rw [disableNatOpsFinalEnv_trie, disableNatOpsFinalEnv_trie, h.trie]
  hasNat := by rw [disableNatOpsFinalEnv_hasNat, disableNatOpsFinalEnv_hasNat, h.hasNat]
  hasStr := by rw [disableNatOpsFinalEnv_hasStr, disableNatOpsFinalEnv_hasStr, h.hasStr]
  hasPUnit := by rw [disableNatOpsFinalEnv_hasPUnit, disableNatOpsFinalEnv_hasPUnit, h.hasPUnit]
  prim := by rw [disableNatOpsFinalEnv_prim, disableNatOpsFinalEnv_prim, h.prim]
  hasIntCtors := by rw [disableNatOpsFinalEnv_hasIntCtors, disableNatOpsFinalEnv_hasIntCtors, h.hasIntCtors]
  hasBoolCtors := by rw [disableNatOpsFinalEnv_hasBoolCtors, disableNatOpsFinalEnv_hasBoolCtors, h.hasBoolCtors]
  hasStrToBA := by rw [disableNatOpsFinalEnv_hasStrToBA, disableNatOpsFinalEnv_hasStrToBA, h.hasStrToBA]
  hasStrDecEq := by rw [disableNatOpsFinalEnv_hasStrDecEq, disableNatOpsFinalEnv_hasStrDecEq, h.hasStrDecEq]
  natOps := by rw [disableNatOpsFinalEnv_natOps, disableNatOpsFinalEnv_natOps]
  wf₁ := wf_disableNatOps h.wf₁
  wf₂ := wf_disableNatOps h.wf₂

private theorem boolEqFO_true_eq {a b : Bool} (h : boolEqFO a b = true) : a = b := by
  rw [boolEqFO_eq, beq_iff_eq] at h; exact h

private theorem refresh_hasNat {md : Mode} (ctx : FinalEnv md) (limit : Nat) :
    (refreshFinalEnvCaps ctx limit).hasNat = (ctx.hasNat || natLitSupportedIdx ctx.trie limit) := by
  rcases ctx with ⟨trie, hNat0, caps⟩
  cases caps with
  | basic hStr0 hPUnit0 hNatOps =>
    dsimp only [refreshFinalEnvCaps]
    by_cases h1 : (hNat0 && hStr0 && hPUnit0) = true
    · simp only [h1, ↓reduceIte]
      have hn : hNat0 = true := by simp only [Bool.and_eq_true] at h1; exact h1.1.1
      rw [hn, Bool.true_or]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (boolEqFO (hNat0 || natLitSupportedIdx trie limit) hNat0 &&
          boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0) = true
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true] at h2
        exact (boolEqFO_true_eq h2.1.1).symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
  | withPrim hStr0 hPUnit0 prim hInt0 hBool0 hToBA0 hDecEq0 hNatOps =>
    dsimp only [refreshFinalEnvCaps]
    by_cases h1 : (hNat0 && hStr0 && hPUnit0 && (!prim.int || hInt0) &&
        (!prim.bitVec || hBool0) && (!prim.str || (hToBA0 && hDecEq0))) = true
    · simp only [h1, ↓reduceIte]
      have hn : hNat0 = true := by simp only [Bool.and_eq_true] at h1; exact h1.1.1.1.1.1
      rw [hn, Bool.true_or]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (boolEqFO (hNat0 || natLitSupportedIdx trie limit) hNat0 &&
          boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0 &&
          boolEqFO (if prim.int then hInt0 || intCtorsSupportedIdx trie limit else false) hInt0 &&
          boolEqFO (if prim.bitVec then hBool0 || boolCtorsSupportedIdx trie limit else false) hBool0 &&
          boolEqFO (if prim.str then hToBA0 || strToBASupportedIdx trie limit else false) hToBA0 &&
          boolEqFO (if prim.str then hDecEq0 || strDecEqSupportedIdx trie limit else false) hDecEq0) = true
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true] at h2
        exact (boolEqFO_true_eq h2.1.1.1.1.1.1).symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]

private theorem refresh_hasStr {md : Mode} (ctx : FinalEnv md) (limit : Nat) :
    (refreshFinalEnvCaps ctx limit).hasStr = (ctx.hasStr || strLitSupportedIdx ctx.trie limit) := by
  rcases ctx with ⟨trie, hNat0, caps⟩
  cases caps with
  | basic hStr0 hPUnit0 hNatOps =>
    dsimp only [refreshFinalEnvCaps, FinalEnv.hasStr]
    by_cases h1 : (hNat0 && hStr0 && hPUnit0) = true
    · simp only [h1, ↓reduceIte]
      have hs : hStr0 = true := by simp only [Bool.and_eq_true] at h1; exact h1.1.2
      rw [hs, Bool.true_or]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (boolEqFO (hNat0 || natLitSupportedIdx trie limit) hNat0 &&
          boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0) = true
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true] at h2
        exact (boolEqFO_true_eq h2.1.2).symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
  | withPrim hStr0 hPUnit0 prim hInt0 hBool0 hToBA0 hDecEq0 hNatOps =>
    dsimp only [refreshFinalEnvCaps, FinalEnv.hasStr]
    by_cases h1 : (hNat0 && hStr0 && hPUnit0 && (!prim.int || hInt0) &&
        (!prim.bitVec || hBool0) && (!prim.str || (hToBA0 && hDecEq0))) = true
    · simp only [h1, ↓reduceIte]
      have hs : hStr0 = true := by simp only [Bool.and_eq_true] at h1; exact h1.1.1.1.1.2
      rw [hs, Bool.true_or]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (boolEqFO (hNat0 || natLitSupportedIdx trie limit) hNat0 &&
          boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0 &&
          boolEqFO (if prim.int then hInt0 || intCtorsSupportedIdx trie limit else false) hInt0 &&
          boolEqFO (if prim.bitVec then hBool0 || boolCtorsSupportedIdx trie limit else false) hBool0 &&
          boolEqFO (if prim.str then hToBA0 || strToBASupportedIdx trie limit else false) hToBA0 &&
          boolEqFO (if prim.str then hDecEq0 || strDecEqSupportedIdx trie limit else false) hDecEq0) = true
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true] at h2
        exact (boolEqFO_true_eq h2.1.1.1.1.1.2).symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]

private theorem refresh_hasPUnit {md : Mode} (ctx : FinalEnv md) (limit : Nat) :
    (refreshFinalEnvCaps ctx limit).hasPUnit = (ctx.hasPUnit || punitReadyIdx ctx.trie limit) := by
  rcases ctx with ⟨trie, hNat0, caps⟩
  cases caps with
  | basic hStr0 hPUnit0 hNatOps =>
    dsimp only [refreshFinalEnvCaps, FinalEnv.hasPUnit]
    by_cases h1 : (hNat0 && hStr0 && hPUnit0) = true
    · simp only [h1, ↓reduceIte]
      have hp : hPUnit0 = true := by simp only [Bool.and_eq_true] at h1; exact h1.2
      rw [hp, Bool.true_or]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (boolEqFO (hNat0 || natLitSupportedIdx trie limit) hNat0 &&
          boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0) = true
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true] at h2
        exact (boolEqFO_true_eq h2.2).symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
  | withPrim hStr0 hPUnit0 prim hInt0 hBool0 hToBA0 hDecEq0 hNatOps =>
    dsimp only [refreshFinalEnvCaps, FinalEnv.hasPUnit]
    by_cases h1 : (hNat0 && hStr0 && hPUnit0 && (!prim.int || hInt0) &&
        (!prim.bitVec || hBool0) && (!prim.str || (hToBA0 && hDecEq0))) = true
    · simp only [h1, ↓reduceIte]
      have hp : hPUnit0 = true := by simp only [Bool.and_eq_true] at h1; exact h1.1.1.1.2
      rw [hp, Bool.true_or]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (boolEqFO (hNat0 || natLitSupportedIdx trie limit) hNat0 &&
          boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0 &&
          boolEqFO (if prim.int then hInt0 || intCtorsSupportedIdx trie limit else false) hInt0 &&
          boolEqFO (if prim.bitVec then hBool0 || boolCtorsSupportedIdx trie limit else false) hBool0 &&
          boolEqFO (if prim.str then hToBA0 || strToBASupportedIdx trie limit else false) hToBA0 &&
          boolEqFO (if prim.str then hDecEq0 || strDecEqSupportedIdx trie limit else false) hDecEq0) = true
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true] at h2
        exact (boolEqFO_true_eq h2.1.1.1.1.2).symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]

private theorem refresh_hasIntCtors {md : Mode} {ctx : FinalEnv md}
    (hwf : FinalEnvCapsWF ctx) (limit : Nat) :
    (refreshFinalEnvCaps ctx limit).hasIntCtors =
      (if ctx.prim.int then ctx.hasIntCtors || intCtorsSupportedIdx ctx.trie limit else false) := by
  have h0 := hwf.1
  rcases ctx with ⟨trie, hNat0, caps⟩
  cases caps with
  | basic hStr0 hPUnit0 hNatOps =>
    dsimp only [refreshFinalEnvCaps, FinalEnv.hasIntCtors, FinalEnv.prim, PrimEnable.none]
    by_cases h1 : (hNat0 && hStr0 && hPUnit0) = true
    · simp only [h1, ↓reduceIte, Bool.false_eq_true]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (boolEqFO (hNat0 || natLitSupportedIdx trie limit) hNat0 &&
          boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0) = true <;>
        simp only [h2, ↓reduceIte, Bool.false_eq_true]
  | withPrim hStr0 hPUnit0 prim hInt0 hBool0 hToBA0 hDecEq0 hNatOps =>
    dsimp only [refreshFinalEnvCaps, FinalEnv.hasIntCtors, FinalEnv.prim] at h0 ⊢
    by_cases h1 : (hNat0 && hStr0 && hPUnit0 && (!prim.int || hInt0) &&
        (!prim.bitVec || hBool0) && (!prim.str || (hToBA0 && hDecEq0))) = true
    · simp only [h1, ↓reduceIte]
      by_cases hi : prim.int = true
      · simp only [hi, ↓reduceIte]
        have hh : hInt0 = true := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, hi, Bool.not_true, Bool.false_eq_true,
            false_or] at h1
          exact h1.1.1.2
        rw [hh, Bool.true_or]
      · simp only [hi]; exact h0 (Bool.eq_false_iff.mpr hi)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (boolEqFO (hNat0 || natLitSupportedIdx trie limit) hNat0 &&
          boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0 &&
          boolEqFO (if prim.int then hInt0 || intCtorsSupportedIdx trie limit else false) hInt0 &&
          boolEqFO (if prim.bitVec then hBool0 || boolCtorsSupportedIdx trie limit else false) hBool0 &&
          boolEqFO (if prim.str then hToBA0 || strToBASupportedIdx trie limit else false) hToBA0 &&
          boolEqFO (if prim.str then hDecEq0 || strDecEqSupportedIdx trie limit else false) hDecEq0) = true
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true] at h2
        exact (boolEqFO_true_eq h2.1.1.1.2).symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        rfl

private theorem refresh_hasBoolCtors {md : Mode} {ctx : FinalEnv md}
    (hwf : FinalEnvCapsWF ctx) (limit : Nat) :
    (refreshFinalEnvCaps ctx limit).hasBoolCtors =
      (if ctx.prim.bitVec then ctx.hasBoolCtors || boolCtorsSupportedIdx ctx.trie limit else false) := by
  have h0 := hwf.2.1
  rcases ctx with ⟨trie, hNat0, caps⟩
  cases caps with
  | basic hStr0 hPUnit0 hNatOps =>
    dsimp only [refreshFinalEnvCaps, FinalEnv.hasBoolCtors, FinalEnv.prim, PrimEnable.none]
    by_cases h1 : (hNat0 && hStr0 && hPUnit0) = true
    · simp only [h1, ↓reduceIte, Bool.false_eq_true]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (boolEqFO (hNat0 || natLitSupportedIdx trie limit) hNat0 &&
          boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0) = true <;>
        simp only [h2, ↓reduceIte, Bool.false_eq_true]
  | withPrim hStr0 hPUnit0 prim hInt0 hBool0 hToBA0 hDecEq0 hNatOps =>
    dsimp only [refreshFinalEnvCaps, FinalEnv.hasBoolCtors, FinalEnv.prim] at h0 ⊢
    by_cases h1 : (hNat0 && hStr0 && hPUnit0 && (!prim.int || hInt0) &&
        (!prim.bitVec || hBool0) && (!prim.str || (hToBA0 && hDecEq0))) = true
    · simp only [h1, ↓reduceIte]
      by_cases hb : prim.bitVec = true
      · simp only [hb, ↓reduceIte]
        have hh : hBool0 = true := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, hb, Bool.not_true, Bool.false_eq_true,
            false_or] at h1
          exact h1.1.2
        rw [hh, Bool.true_or]
      · simp only [hb]; exact h0 (Bool.eq_false_iff.mpr hb)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (boolEqFO (hNat0 || natLitSupportedIdx trie limit) hNat0 &&
          boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0 &&
          boolEqFO (if prim.int then hInt0 || intCtorsSupportedIdx trie limit else false) hInt0 &&
          boolEqFO (if prim.bitVec then hBool0 || boolCtorsSupportedIdx trie limit else false) hBool0 &&
          boolEqFO (if prim.str then hToBA0 || strToBASupportedIdx trie limit else false) hToBA0 &&
          boolEqFO (if prim.str then hDecEq0 || strDecEqSupportedIdx trie limit else false) hDecEq0) = true
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true] at h2
        exact (boolEqFO_true_eq h2.1.1.2).symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        rfl

private theorem refresh_hasStrToBA {md : Mode} {ctx : FinalEnv md}
    (hwf : FinalEnvCapsWF ctx) (limit : Nat) :
    (refreshFinalEnvCaps ctx limit).hasStrToBA =
      (if ctx.prim.str then ctx.hasStrToBA || strToBASupportedIdx ctx.trie limit else false) := by
  have h0 := hwf.2.2.1
  rcases ctx with ⟨trie, hNat0, caps⟩
  cases caps with
  | basic hStr0 hPUnit0 hNatOps =>
    dsimp only [refreshFinalEnvCaps, FinalEnv.hasStrToBA, FinalEnv.prim, PrimEnable.none]
    by_cases h1 : (hNat0 && hStr0 && hPUnit0) = true
    · simp only [h1, ↓reduceIte, Bool.false_eq_true]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (boolEqFO (hNat0 || natLitSupportedIdx trie limit) hNat0 &&
          boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0) = true <;>
        simp only [h2, ↓reduceIte, Bool.false_eq_true]
  | withPrim hStr0 hPUnit0 prim hInt0 hBool0 hToBA0 hDecEq0 hNatOps =>
    dsimp only [refreshFinalEnvCaps, FinalEnv.hasStrToBA, FinalEnv.prim] at h0 ⊢
    by_cases h1 : (hNat0 && hStr0 && hPUnit0 && (!prim.int || hInt0) &&
        (!prim.bitVec || hBool0) && (!prim.str || (hToBA0 && hDecEq0))) = true
    · simp only [h1, ↓reduceIte]
      by_cases hs : prim.str = true
      · simp only [hs, ↓reduceIte]
        have hh : hToBA0 = true := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, hs, Bool.not_true, Bool.false_eq_true,
            false_or] at h1
          exact h1.2.1
        rw [hh, Bool.true_or]
      · simp only [hs]; exact h0 (Bool.eq_false_iff.mpr hs)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (boolEqFO (hNat0 || natLitSupportedIdx trie limit) hNat0 &&
          boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0 &&
          boolEqFO (if prim.int then hInt0 || intCtorsSupportedIdx trie limit else false) hInt0 &&
          boolEqFO (if prim.bitVec then hBool0 || boolCtorsSupportedIdx trie limit else false) hBool0 &&
          boolEqFO (if prim.str then hToBA0 || strToBASupportedIdx trie limit else false) hToBA0 &&
          boolEqFO (if prim.str then hDecEq0 || strDecEqSupportedIdx trie limit else false) hDecEq0) = true
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true] at h2
        exact (boolEqFO_true_eq h2.1.2).symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        rfl

private theorem refresh_hasStrDecEq {md : Mode} {ctx : FinalEnv md}
    (hwf : FinalEnvCapsWF ctx) (limit : Nat) :
    (refreshFinalEnvCaps ctx limit).hasStrDecEq =
      (if ctx.prim.str then ctx.hasStrDecEq || strDecEqSupportedIdx ctx.trie limit else false) := by
  have h0 := hwf.2.2.2
  rcases ctx with ⟨trie, hNat0, caps⟩
  cases caps with
  | basic hStr0 hPUnit0 hNatOps =>
    dsimp only [refreshFinalEnvCaps, FinalEnv.hasStrDecEq, FinalEnv.prim, PrimEnable.none]
    by_cases h1 : (hNat0 && hStr0 && hPUnit0) = true
    · simp only [h1, ↓reduceIte, Bool.false_eq_true]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (boolEqFO (hNat0 || natLitSupportedIdx trie limit) hNat0 &&
          boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0) = true <;>
        simp only [h2, ↓reduceIte, Bool.false_eq_true]
  | withPrim hStr0 hPUnit0 prim hInt0 hBool0 hToBA0 hDecEq0 hNatOps =>
    dsimp only [refreshFinalEnvCaps, FinalEnv.hasStrDecEq, FinalEnv.prim] at h0 ⊢
    by_cases h1 : (hNat0 && hStr0 && hPUnit0 && (!prim.int || hInt0) &&
        (!prim.bitVec || hBool0) && (!prim.str || (hToBA0 && hDecEq0))) = true
    · simp only [h1, ↓reduceIte]
      by_cases hs : prim.str = true
      · simp only [hs, ↓reduceIte]
        have hh : hDecEq0 = true := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, hs, Bool.not_true, Bool.false_eq_true,
            false_or] at h1
          exact h1.2.2
        rw [hh, Bool.true_or]
      · simp only [hs]; exact h0 (Bool.eq_false_iff.mpr hs)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (boolEqFO (hNat0 || natLitSupportedIdx trie limit) hNat0 &&
          boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0 &&
          boolEqFO (if prim.int then hInt0 || intCtorsSupportedIdx trie limit else false) hInt0 &&
          boolEqFO (if prim.bitVec then hBool0 || boolCtorsSupportedIdx trie limit else false) hBool0 &&
          boolEqFO (if prim.str then hToBA0 || strToBASupportedIdx trie limit else false) hToBA0 &&
          boolEqFO (if prim.str then hDecEq0 || strDecEqSupportedIdx trie limit else false) hDecEq0) = true
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true] at h2
        exact (boolEqFO_true_eq h2.2).symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        rfl

private theorem wf_refresh {md : Mode} {ctx : FinalEnv md}
    (hwf : FinalEnvCapsWF ctx) (limit : Nat) :
    FinalEnvCapsWF (refreshFinalEnvCaps ctx limit) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [refreshFinalEnvCaps_prim] at h; rw [refresh_hasIntCtors hwf, h]; rfl
  · rw [refreshFinalEnvCaps_prim] at h; rw [refresh_hasBoolCtors hwf, h]; rfl
  · rw [refreshFinalEnvCaps_prim] at h; rw [refresh_hasStrToBA hwf, h]; rfl
  · rw [refreshFinalEnvCaps_prim] at h; rw [refresh_hasStrDecEq hwf, h]; rfl

theorem refresh {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (limit : Nat) :
    FinalEnvCapsEquiv (refreshFinalEnvCaps ctx₁ limit) (refreshFinalEnvCaps ctx₂ limit) where
  trie := by rw [refreshFinalEnvCaps_trie, refreshFinalEnvCaps_trie, h.trie]
  hasNat := by rw [refresh_hasNat, refresh_hasNat, h.hasNat, h.trie]
  hasStr := by rw [refresh_hasStr, refresh_hasStr, h.hasStr, h.trie]
  hasPUnit := by rw [refresh_hasPUnit, refresh_hasPUnit, h.hasPUnit, h.trie]
  prim := by rw [refreshFinalEnvCaps_prim, refreshFinalEnvCaps_prim, h.prim]
  hasIntCtors := by
    rw [refresh_hasIntCtors h.wf₁, refresh_hasIntCtors h.wf₂, h.prim, h.hasIntCtors, h.trie]
  hasBoolCtors := by
    rw [refresh_hasBoolCtors h.wf₁, refresh_hasBoolCtors h.wf₂, h.prim, h.hasBoolCtors, h.trie]
  hasStrToBA := by
    rw [refresh_hasStrToBA h.wf₁, refresh_hasStrToBA h.wf₂, h.prim, h.hasStrToBA, h.trie]
  hasStrDecEq := by
    rw [refresh_hasStrDecEq h.wf₁, refresh_hasStrDecEq h.wf₂, h.prim, h.hasStrDecEq, h.trie]
  natOps := by rw [refreshFinalEnvCaps_natOps, refreshFinalEnvCaps_natOps, h.natOps]
  wf₁ := wf_refresh h.wf₁ limit
  wf₂ := wf_refresh h.wf₂ limit

end FinalEnvCapsEquiv

/-! ### `Circuit` & `FinalCheck` invariance under `FinalEnvCapsEquiv` -/

private theorem litToCtorIfNatFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (e : Expr md) :
    litToCtorIfNatFinal ctx₁ e = litToCtorIfNatFinal ctx₂ e := by
  cases e <;> simp only [litToCtorIfNatFinal, h.hasNat]

private theorem isUnitLikeTyFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (e : Expr md) :
    isUnitLikeTyFinal ctx₁ e = isUnitLikeTyFinal ctx₂ e := by
  unfold isUnitLikeTyFinal; rw [h.hasPUnit]

private theorem unfoldDefinitionFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (e : Expr md) :
    unfoldDefinitionFinal ctx₁ e = unfoldDefinitionFinal ctx₂ e := by
  unfold unfoldDefinitionFinal; rw [h.trie]

private theorem unfoldInfoFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (e : Expr md) :
    unfoldInfoFinal ctx₁ e = unfoldInfoFinal ctx₂ e := by
  unfold unfoldInfoFinal; rw [h.trie]

private theorem natOpStoredFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (c : Key md) :
    natOpStoredFinal ctx₁ c = natOpStoredFinal ctx₂ c := by
  unfold natOpStoredFinal; rw [h.natOps, h.trie]

private theorem natAddTyOkFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) :
    natAddTyOkFinal ctx₁ = natAddTyOkFinal ctx₂ := by
  unfold natAddTyOkFinal; rw [h.natOps, h.trie]

private theorem isCtorAppFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (e : Expr md) :
    isCtorAppFinal ctx₁ e = isCtorAppFinal ctx₂ e := by
  unfold isCtorAppFinal; rw [h.trie]

private theorem towerSlotsAllFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (T : Key md) (n : Nat) :
    towerSlotsAllFinal ctx₁ T n = towerSlotsAllFinal ctx₂ T n := by
  induction n with
  | zero => rfl
  | succ k ih => unfold towerSlotsAllFinal; rw [h.trie, ih]

private theorem recSlotsAllFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (T : Key md) (n : Nat) :
    recSlotsAllFinal ctx₁ T n = recSlotsAllFinal ctx₂ T n := by
  induction n with
  | zero => rfl
  | succ k ih => unfold recSlotsAllFinal; rw [h.trie, ih]

private theorem etaProjsFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (T : Key md) (us : List Level)
    (targs : List (Expr md)) (b : Expr md) (n : Nat) :
    etaProjsFinal ctx₁ T us targs b n = etaProjsFinal ctx₂ T us targs b n := by
  unfold etaProjsFinal; rw [towerSlotsAllFinal_ce h]

private theorem etaCtorShapeFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (a : Expr md) :
    etaCtorShapeFinal ctx₁ a = etaCtorShapeFinal ctx₂ a := by
  unfold etaCtorShapeFinal; rw [h.trie]

private theorem etaFabArgsEFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (T : Key md) (ust : List Level)
    (targs : List (Expr md)) (major : Expr md) (n : Nat) :
    etaFabArgsEFinal ctx₁ T ust targs major n = etaFabArgsEFinal ctx₂ T ust targs major n := by
  unfold etaFabArgsEFinal; rw [etaProjsFinal_ce h]

private theorem headTypePWFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (e : Expr md) (n : Nat) :
    headTypePWFinal ctx₁ e n = headTypePWFinal ctx₂ e n := by
  cases e with
  | const _ _ => simp only [headTypePWFinal, h.trie]
  | _ => rfl

private theorem typeSortPWFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (T : Expr md) :
    typeSortPWFinal ctx₁ T = typeSortPWFinal ctx₂ T := by
  induction T with
  | forallE _ _ _ _ _ => rfl
  | app _ _ _ _ => simp only [typeSortPWFinal, headTypePWFinal_ce h]
  | const _ _ | lit _ => simp only [typeSortPWFinal, headTypePWFinal_ce h]
  | _ => rfl

private theorem headProofPWFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (e : Expr md) :
    headProofPWFinal ctx₁ e = headProofPWFinal ctx₂ e := by
  cases e with
  | const _ _ => simp only [headProofPWFinal, h.trie, typeSortPWFinal_ce h]
  | fvar _ _ => simp only [headProofPWFinal, typeSortPWFinal_ce h]
  | _ => rfl

private theorem proofPWFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (a : Expr md) :
    proofPWFinal ctx₁ a = proofPWFinal ctx₂ a := by
  induction a with
  | lam _ _ _ _ _ => rfl
  | const _ _ | fvar _ _ | app _ _ => simp only [proofPWFinal, headProofPWFinal_ce h]
  | _ => rfl

private theorem proofFastPairFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (a b : Expr md) :
    proofFastPairFinal ctx₁ a b = proofFastPairFinal ctx₂ a b := by
  unfold proofFastPairFinal
  rw [proofPWFinal_ce h a, proofPWFinal_ce h b]

private theorem ctorShortcutHeadFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (c : Key md) :
    ctorShortcutHeadFinal ctx₁ c = ctorShortcutHeadFinal ctx₂ c := by
  unfold ctorShortcutHeadFinal; rw [h.trie]

private theorem unfoldConstHeadFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (e : Expr md) :
    unfoldConstHeadFinal ctx₁ e = unfoldConstHeadFinal ctx₂ e := by
  cases e <;> simp only [unfoldConstHeadFinal, h.trie]

private theorem recArityFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (n : Key md) (us : List Level) :
    recArityFinal ctx₁ n us = recArityFinal ctx₂ n us := by
  unfold recArityFinal; rw [h.trie]

private theorem rescuePlanFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (rules : List (RecRule md)) (wt : Expr md) :
    rescuePlanFinal ctx₁ rules wt = rescuePlanFinal ctx₂ rules wt := by
  unfold rescuePlanFinal; rw [isCtorAppFinal_ce h, h.trie]

private theorem iotaMajorRuleFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (rules : List (RecRule md)) (major : Expr md) :
    iotaMajorRuleFinal ctx₁ rules major = iotaMajorRuleFinal ctx₂ rules major := by
  unfold iotaMajorRuleFinal; rw [h.trie]

private theorem structEtaHeadFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (a wtb : Expr md) :
    structEtaHeadFinal ctx₁ a wtb = structEtaHeadFinal ctx₂ a wtb := by
  unfold structEtaHeadFinal
  simp only [h.trie, towerSlotsAllFinal_ce h, recSlotsAllFinal_ce h]

private theorem structUnitHeadFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (wta : Expr md) :
    structUnitHeadFinal ctx₁ wta = structUnitHeadFinal ctx₂ wta := by
  unfold structUnitHeadFinal; rw [h.trie]

private theorem andRescueSlotsFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (ctor : Key md) (nP : Nat) (ust : List Level) :
    andRescueSlotsFinal ctx₁ ctor nP ust = andRescueSlotsFinal ctx₂ ctor nP ust := by
  unfold andRescueSlotsFinal andRescueSlotOkFinal; rw [h.trie]

private theorem recHeadFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (n : Key md) (us : List Level) (args : List (Expr md)) :
    recHeadFinal ctx₁ n us args = recHeadFinal ctx₂ n us args := by
  unfold recHeadFinal; rw [h.trie]

private theorem closedCtorHeadFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (e : Expr md) :
    closedCtorHeadFinal ctx₁ e = closedCtorHeadFinal ctx₂ e := by
  cases e with
  | const c _ => simp only [closedCtorHeadFinal, ctorShortcutHeadFinal_ce h c]
  | app f a =>
    simp only [closedCtorHeadFinal]
    cases (collectAppSpineRev (.app f a)).fn with
    | const c _ => simp only [ctorShortcutHeadFinal_ce h c]
    | _ => rfl
  | _ => rfl

private theorem classifyCtorPairFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (a b : Expr md) :
    classifyCtorPairFinal ctx₁ a b = classifyCtorPairFinal ctx₂ a b := by
  unfold classifyCtorPairFinal
  rw [closedCtorHeadFinal_ce h a, closedCtorHeadFinal_ce h b]

private theorem natAddSuccStepFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (e : Expr md) :
    natAddSuccStepFinal ctx₁ e = natAddSuccStepFinal ctx₂ e := by
  unfold natAddSuccStepFinal
  cases matchNatAddSuccFO e with
  | none => rfl
  | step _ _ => rw [h.hasNat, natAddTyOkFinal_ce h]

private theorem strLitWhnfStepFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (s : String) :
    strLitWhnfStepFinal ctx₁ s = strLitWhnfStepFinal ctx₂ s := by
  unfold strLitWhnfStepFinal
  simp only [h.hasStr, unfoldDefinitionFinal_ce h]

private theorem strLitDefEqStepLFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (st : String) (b' : Expr md) :
    strLitDefEqStepLFinal ctx₁ st b' = strLitDefEqStepLFinal ctx₂ st b' := by
  unfold strLitDefEqStepLFinal; rw [h.hasStr, unfoldDefinitionFinal_ce h]

private theorem strLitDefEqStepRFinal_ce {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (a' : Expr md) (st : String) :
    strLitDefEqStepRFinal ctx₁ a' st = strLitDefEqStepRFinal ctx₂ a' st := by
  unfold strLitDefEqStepRFinal; rw [h.hasStr, unfoldDefinitionFinal_ce h]

private structure CoreFinalCE {md : Mode} (ctx₁ ctx₂ : FinalEnv md) (fuel : Nat) : Prop where
  reduceNat : ∀ d e, reduceNatFinal fuel ctx₁ d e = reduceNatFinal fuel ctx₂ d e
  extractNat : ∀ d e, extractNatFinal fuel ctx₁ d e = extractNatFinal fuel ctx₂ d e
  extractInt : ∀ d e, extractIntFinal fuel ctx₁ d e = extractIntFinal fuel ctx₂ d e
  extractBvOfNat : ∀ d w e, extractBvOfNatFinal fuel ctx₁ d w e = extractBvOfNatFinal fuel ctx₂ d w e
  extractChar : ∀ d e, extractCharFinal fuel ctx₁ d e = extractCharFinal fuel ctx₂ d e
  foldCharList : ∀ d e, foldCharListFinal fuel ctx₁ d e = foldCharListFinal fuel ctx₂ d e
  reducePrimUn1 : ∀ d r a, reducePrimUn1Final fuel ctx₁ d r a = reducePrimUn1Final fuel ctx₂ d r a
  reducePrimBin2 : ∀ d r a b, reducePrimBin2Final fuel ctx₁ d r a b = reducePrimBin2Final fuel ctx₂ d r a b
  reducePrimTri3 : ∀ d r a b c, reducePrimTri3Final fuel ctx₁ d r a b c = reducePrimTri3Final fuel ctx₂ d r a b c
  reducePrim : ∀ d e, reducePrimFinal fuel ctx₁ d e = reducePrimFinal fuel ctx₂ d e
  iotaRec : ∀ d hd, iotaRecFinal fuel ctx₁ d hd = iotaRecFinal fuel ctx₂ d hd
  majorToCtor : ∀ d rules major,
    majorToCtorFinal fuel ctx₁ d rules major = majorToCtorFinal fuel ctx₂ d rules major
  structEtaCertWith : ∀ d a b wtb,
    structEtaCertWithFinal fuel ctx₁ d a b wtb = structEtaCertWithFinal fuel ctx₂ d a b wtb
  reduceProjCore : ∀ d sn i c,
    reduceProjCoreFinal fuel ctx₁ d sn i c = reduceProjCoreFinal fuel ctx₂ d sn i c
  tryUnfoldProjApp : ∀ d e,
    tryUnfoldProjAppFinal fuel ctx₁ d e = tryUnfoldProjAppFinal fuel ctx₂ d e
  lazyDeltaProj : ∀ d sn i a b,
    lazyDeltaProjFinal fuel ctx₁ d sn i a b = lazyDeltaProjFinal fuel ctx₂ d sn i a b
  defeqCore : ∀ d r a b, defeqCoreFinal fuel ctx₁ d r a b = defeqCoreFinal fuel ctx₂ d r a b
  whnfCore : ∀ d cheap e, whnfCoreFinal fuel ctx₁ d cheap e = whnfCoreFinal fuel ctx₂ d cheap e
  inferIO : ∀ d e, inferIOFinal fuel ctx₁ d e = inferIOFinal fuel ctx₂ d e
  structUnitCert : ∀ d a b, structUnitCertFinal fuel ctx₁ d a b = structUnitCertFinal fuel ctx₂ d a b
  proofIrrel : ∀ d a b, proofIrrelFinal fuel ctx₁ d a b = proofIrrelFinal fuel ctx₂ d a b
  propIrrel : ∀ d a b, propIrrelFinal fuel ctx₁ d a b = propIrrelFinal fuel ctx₂ d a b
  stuckIrrel : ∀ d a b, stuckIrrelFinal fuel ctx₁ d a b = stuckIrrelFinal fuel ctx₂ d a b
  defeqStuck : ∀ d a b, defeqStuckFinal fuel ctx₁ d a b = defeqStuckFinal fuel ctx₂ d a b
  whnf : ∀ d e, whnfFinal fuel ctx₁ d e = whnfFinal fuel ctx₂ d e
  iotaCertsSpine : ∀ d lic ty subsRev args,
    iotaCertsSpineFinal fuel ctx₁ d lic ty subsRev args =
      iotaCertsSpineFinal fuel ctx₂ d lic ty subsRev args
  structEtaProjCerts : ∀ d T us' targs b lpsT idxs,
    structEtaProjCertsFinal fuel ctx₁ d T us' targs b lpsT idxs =
      structEtaProjCertsFinal fuel ctx₂ d T us' targs b lpsT idxs
  etaCert : ∀ d ty₁ body₁ m₁ b,
    etaCertFinal fuel ctx₁ d ty₁ body₁ m₁ b = etaCertFinal fuel ctx₂ d ty₁ body₁ m₁ b
  defEqList : ∀ d as bs, defEqListFinal fuel ctx₁ d as bs = defEqListFinal fuel ctx₂ d as bs
  defeq : ∀ d r a b, defeqFinal fuel ctx₁ d r a b = defeqFinal fuel ctx₂ d r a b
  whnfBetaSpine : ∀ d cheap f subsRev args,
    whnfBetaSpineFinal fuel ctx₁ d cheap f subsRev args =
      whnfBetaSpineFinal fuel ctx₂ d cheap f subsRev args
  inferIOAppSpine : ∀ d fnTy subsRev args,
    inferIOAppSpineFinal fuel ctx₁ d fnTy subsRev args =
      inferIOAppSpineFinal fuel ctx₂ d fnTy subsRev args
  inferIOForallTele : ∀ d e fvsRev,
    inferIOForallTeleFinal fuel ctx₁ d e fvsRev = inferIOForallTeleFinal fuel ctx₂ d e fvsRev
  inferIOLamTele : ∀ baseDepth k e fvsRev,
    inferIOLamTeleFinal fuel ctx₁ baseDepth k e fvsRev =
      inferIOLamTeleFinal fuel ctx₂ baseDepth k e fvsRev
  defeqTele : ∀ d isForall a b fvsRev,
    defeqTeleFinal fuel ctx₁ d isForall a b fvsRev =
      defeqTeleFinal fuel ctx₂ d isForall a b fvsRev

private theorem coreFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) : ∀ fuel : Nat, CoreFinalCE ctx₁ ctx₂ fuel
  | 0 =>
    { reduceNat := fun _ _ => rfl
      extractNat := fun _ _ => rfl
      extractInt := fun _ _ => rfl
      extractBvOfNat := fun _ _ _ => rfl
      extractChar := fun _ _ => rfl
      foldCharList := fun _ _ => rfl
      reducePrimUn1 := fun _ _ _ => rfl
      reducePrimBin2 := fun _ _ _ _ => rfl
      reducePrimTri3 := fun _ _ _ _ _ => rfl
      reducePrim := fun _ _ => rfl
      iotaRec := fun _ _ => rfl
      majorToCtor := fun _ _ _ => rfl
      structEtaCertWith := fun _ _ _ _ => rfl
      reduceProjCore := fun _ _ _ _ => rfl
      tryUnfoldProjApp := fun _ _ => rfl
      lazyDeltaProj := fun _ _ _ _ _ => rfl
      defeqCore := fun _ _ _ _ => rfl
      whnfCore := fun _ _ _ => rfl
      inferIO := fun _ _ => rfl
      structUnitCert := fun _ _ _ => rfl
      proofIrrel := fun _ _ _ => rfl
      propIrrel := fun _ _ _ => rfl
      stuckIrrel := fun _ _ _ => rfl
      defeqStuck := fun _ _ _ => rfl
      whnf := fun _ _ => rfl
      iotaCertsSpine := fun _ _ _ _ _ => rfl
      structEtaProjCerts := fun _ _ _ _ _ _ _ => rfl
      etaCert := fun _ _ _ _ _ => rfl
      defEqList := fun _ _ _ => rfl
      defeq := fun _ _ _ _ => rfl
      whnfBetaSpine := fun _ _ _ _ _ => rfl
      inferIOAppSpine := fun _ _ _ _ => rfl
      inferIOForallTele := fun _ _ _ => rfl
      inferIOLamTele := fun _ _ _ _ => rfl
      defeqTele := fun _ _ _ _ _ => rfl }
  | fuel + 1 =>
    let ih := coreFinal_capsEquiv h fuel
    { reduceNat := fun d e => by
        unfold reduceNatFinal
        simp only [h.hasNat, natOpStoredFinal_ce h, natAddTyOkFinal_ce h, ih.whnf, ih.reducePrim]
      extractNat := fun d e => by
        unfold extractNatFinal; simp only [ih.whnf]
      extractInt := fun d e => by
        unfold extractIntFinal; simp only [ih.extractNat, ih.whnf]
      extractBvOfNat := fun d w e => by
        unfold extractBvOfNatFinal
        simp only [ih.extractNat, ih.whnfCore, unfoldDefinitionFinal_ce h, ih.extractBvOfNat]
      extractChar := fun d e => by
        unfold extractCharFinal
        simp only [h.prim, ih.extractNat, ih.whnfCore, ih.reducePrim,
          unfoldDefinitionFinal_ce h, ih.extractChar]
      foldCharList := fun d e => by
        unfold foldCharListFinal; simp only [ih.whnf, ih.extractChar, ih.foldCharList]
      reducePrimUn1 := fun d r a => by
        unfold reducePrimUn1Final
        simp only [h.hasStr, h.hasIntCtors, h.hasNat, h.hasStrToBA,
          ih.foldCharList, ih.extractInt, ih.extractChar, ih.whnf]
      reducePrimBin2 := fun d r a b => by
        unfold reducePrimBin2Final
        simp only [h.hasIntCtors, h.hasNat, h.hasStr, h.hasStrDecEq,
          ih.extractInt, ih.extractNat, ih.extractBvOfNat, ih.whnf]
      reducePrimTri3 := fun d r a b c => by
        unfold reducePrimTri3Final
        simp only [h.hasNat, h.hasBoolCtors, ih.extractNat, ih.extractBvOfNat]
      reducePrim := fun d e => by
        unfold reducePrimFinal
        simp only [h.prim, ih.reducePrimUn1, ih.reducePrimBin2, ih.reducePrimTri3]
      iotaRec := fun d hd => by
        unfold iotaRecFinal
        simp only [litToCtorIfNatFinal_ce h, natAddSuccStepFinal_ce h, iotaMajorRuleFinal_ce h,
          strLitWhnfStepFinal_ce h, ih.whnf, ih.majorToCtor, ih.iotaCertsSpine, ih.defEqList]
      majorToCtor := fun d rules major => by
        unfold majorToCtorFinal
        simp only [rescuePlanFinal_ce h, towerSlotsAllFinal_ce h, recSlotsAllFinal_ce h,
          etaFabArgsEFinal_ce h, andRescueSlotsFinal_ce h, ih.inferIO, ih.whnf,
          ih.iotaCertsSpine, ih.defeq, ih.proofIrrel, ih.structEtaCertWith]
      structEtaCertWith := fun d a b wtb => by
        unfold structEtaCertWithFinal
        simp only [structEtaHeadFinal_ce h, towerSlotsAllFinal_ce h, etaProjsFinal_ce h,
          ih.iotaCertsSpine, ih.structEtaProjCerts, ih.defEqList]
      reduceProjCore := fun d sn i c => by
        unfold reduceProjCoreFinal
        simp only [h.trie, strLitWhnfStepFinal_ce h, ih.whnf, ih.iotaCertsSpine]
      tryUnfoldProjApp := fun d e => by
        unfold tryUnfoldProjAppFinal
        simp only [ih.whnfCore]
      lazyDeltaProj := fun d sn i a b => by
        unfold lazyDeltaProjFinal
        simp only [unfoldInfoFinal_ce h, ih.lazyDeltaProj, ih.tryUnfoldProjApp,
          ih.whnfCore, ih.defEqList, ih.reduceProjCore, ih.defeq]
      defeqCore := fun d r a b => by
        unfold defeqCoreFinal
        simp only [h.hasNat, natAddTyOkFinal_ce h, proofFastPairFinal_ce h, unfoldInfoFinal_ce h,
          ih.reduceNat, ih.whnfCore, ih.defeqCore, ih.defeq, ih.defEqList, ih.propIrrel,
          ih.defeqStuck, ih.tryUnfoldProjApp, ih.lazyDeltaProj]
      whnfCore := fun d cheap e => by
        unfold whnfCoreFinal
        cases e with
        | proj sn i pe =>
          simp only [ih.whnfCore, ih.whnf, ih.reduceProjCore]
        | app _ _ =>
          simp only [recHeadFinal_ce h, ih.whnfCore, ih.whnfBetaSpine, ih.iotaRec]
        | _ => rfl
      inferIO := fun d e => by
        unfold inferIOFinal
        cases e with
        | const _ _ => simp only [h.trie]
        | lit l => cases l <;> simp only [h.hasNat, h.hasStr]
        | proj _ _ _ => simp only [h.trie, ih.inferIO, ih.whnf]
        | forallE _ _ _ => simp only [ih.inferIO, ih.whnf, ih.inferIOForallTele]
        | lam _ _ _ => simp only [typeSortPWFinal_ce h, ih.inferIO, ih.whnf, ih.inferIOLamTele]
        | app _ _ => simp only [ih.inferIO, ih.inferIOAppSpine]
        | _ => rfl
      structUnitCert := fun d a b => by
        unfold structUnitCertFinal
        simp only [structUnitHeadFinal_ce h, ih.inferIO, ih.whnf, ih.defeq, ih.iotaCertsSpine]
      proofIrrel := fun d a b => by
        unfold proofIrrelFinal
        simp only [isUnitLikeTyFinal_ce h, ih.inferIO, ih.whnf]
      propIrrel := fun d a b => by
        unfold propIrrelFinal
        simp only [proofFastPairFinal_ce h, ih.inferIO, ih.whnf]
      stuckIrrel := fun d a b => by
        unfold stuckIrrelFinal
        simp only [etaCtorShapeFinal_ce h, ih.inferIO, ih.whnf, ih.structEtaCertWith,
          ih.structUnitCert, ih.proofIrrel]
      defeqStuck := fun d a b => by
        unfold defeqStuckFinal
        simp only [strLitDefEqStepLFinal_ce h, strLitDefEqStepRFinal_ce h,
          ih.defeq, ih.etaCert, ih.defEqList, ih.stuckIrrel, ih.defeqTele]
      whnf := fun d e => by
        unfold whnfFinal
        simp only [unfoldConstHeadFinal_ce h, unfoldDefinitionFinal_ce h, ih.whnf,
          ih.whnfCore, ih.reduceNat]
      iotaCertsSpine := fun d lic ty subsRev args => by
        unfold iotaCertsSpineFinal
        simp only [ih.inferIO, ih.defeq, ih.iotaCertsSpine]
      structEtaProjCerts := fun d T us' targs b lpsT idxs => by
        unfold structEtaProjCertsFinal
        cases idxs with
        | nil => rfl
        | cons _ _ => simp only [h.trie, ih.iotaCertsSpine, ih.structEtaProjCerts]
      etaCert := fun d ty₁ body₁ m₁ b => by
        unfold etaCertFinal; simp only [ih.inferIO, ih.whnf, ih.defeq]
      defEqList := fun d as bs => by
        unfold defEqListFinal; simp only [ih.defeq, ih.defEqList]
      defeq := fun d r a b => by
        unfold defeqFinal
        simp only [proofFastPairFinal_ce h, classifyCtorPairFinal_ce h,
          closedCtorHeadFinal_ce h, ih.whnf, ih.whnfCore, ih.defeq, ih.defeqCore]
      whnfBetaSpine := fun d cheap f subsRev args => by
        unfold whnfBetaSpineFinal
        simp only [ih.inferIO, ih.defeq, ih.whnfCore, ih.whnfBetaSpine]
      inferIOAppSpine := fun d fnTy subsRev args => by
        unfold inferIOAppSpineFinal
        simp only [ih.inferIO, ih.defeq, ih.whnf, ih.inferIOAppSpine]
      inferIOForallTele := fun d e fvsRev => by
        unfold inferIOForallTeleFinal
        simp only [ih.inferIO, ih.whnf, ih.inferIOForallTele]
      inferIOLamTele := fun baseDepth k e fvsRev => by
        unfold inferIOLamTeleFinal
        simp only [typeSortPWFinal_ce h, ih.inferIOLamTele, ih.inferIO, ih.whnf]
      defeqTele := fun d isForall a b fvsRev => by
        unfold defeqTeleFinal; simp only [ih.defeq, ih.defeqTele] }

private structure InferFinalCE {md : Mode} (ctx₁ ctx₂ : FinalEnv md) (fuel : Nat) : Prop where
  infer : ∀ d e, inferFinal fuel ctx₁ d e = inferFinal fuel ctx₂ d e
  inferAppSpine : ∀ d fnTy subsRev args,
    inferAppSpineFinal fuel ctx₁ d fnTy subsRev args =
      inferAppSpineFinal fuel ctx₂ d fnTy subsRev args
  inferForallTele : ∀ d e fvsRev,
    inferForallTeleFinal fuel ctx₁ d e fvsRev = inferForallTeleFinal fuel ctx₂ d e fvsRev
  inferLamTele : ∀ baseDepth k e fvsRev,
    inferLamTeleFinal fuel ctx₁ baseDepth k e fvsRev =
      inferLamTeleFinal fuel ctx₂ baseDepth k e fvsRev

private theorem inferFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) : ∀ fuel : Nat, InferFinalCE ctx₁ ctx₂ fuel
  | 0 =>
    { infer := fun _ _ => rfl
      inferAppSpine := fun _ _ _ _ => rfl
      inferForallTele := fun _ _ _ => rfl
      inferLamTele := fun _ _ _ _ => rfl }
  | fuel + 1 =>
    let ih := inferFinal_capsEquiv h fuel
    let hc := coreFinal_capsEquiv h fuel
    { infer := fun d e => by
        unfold inferFinal
        cases e with
        | const _ _ => simp only [h.trie]
        | lit l => cases l <;> simp only [h.hasNat, h.hasStr]
        | proj _ _ _ => simp only [h.trie, ih.infer, hc.whnf]
        | forallE _ _ _ => simp only [ih.infer, hc.whnf, ih.inferForallTele]
        | lam _ _ _ => simp only [typeSortPWFinal_ce h, ih.infer, hc.whnf, ih.inferLamTele, hc.inferIO]
        | app _ _ => simp only [ih.infer, ih.inferAppSpine]
        | _ => rfl
      inferAppSpine := fun d fnTy subsRev args => by
        unfold inferAppSpineFinal; simp only [hc.whnf, ih.infer, hc.defeq, ih.inferAppSpine]
      inferForallTele := fun d e fvsRev => by
        unfold inferForallTeleFinal; simp only [ih.infer, hc.whnf, ih.inferForallTele]
      inferLamTele := fun baseDepth k e fvsRev => by
        unfold inferLamTeleFinal
        simp only [typeSortPWFinal_ce h, ih.infer, hc.whnf, ih.inferLamTele, hc.inferIO] }

theorem whnfFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (fuel d : Nat) (e : Expr md) :
    whnfFinal fuel ctx₁ d e = whnfFinal fuel ctx₂ d e :=
  (coreFinal_capsEquiv h fuel).whnf d e

theorem inferFinal_capsEquiv_eq {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (fuel d : Nat) (e : Expr md) :
    inferFinal fuel ctx₁ d e = inferFinal fuel ctx₂ d e :=
  (inferFinal_capsEquiv h fuel).infer d e

theorem isDefEqFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (fuel d : Nat) (a b : Expr md) :
    isDefEqFinal fuel ctx₁ d a b = isDefEqFinal fuel ctx₂ d a b :=
  (coreFinal_capsEquiv h fuel).defeq d true a b

theorem ensureSortFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (fuel d : Nat) (e : Expr md) :
    ensureSortFinal fuel ctx₁ d e = ensureSortFinal fuel ctx₂ d e := by
  unfold ensureSortFinal; rw [whnfFinal_capsEquiv h]

theorem annotateFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) :
    ∀ (fuel : Nat) (pre : Bool) (d : Nat) (e : Expr md),
      annotateFinal fuel ctx₁ pre d e = annotateFinal fuel ctx₂ pre d e
  | 0, _, _, _ => rfl
  | fuel + 1, pre, d, e => by
    have ih := annotateFinal_capsEquiv h fuel
    have hc := coreFinal_capsEquiv h fuel
    have hi := inferFinal_capsEquiv h fuel
    unfold annotateFinal
    cases e with
    | bvar _ | sort _ | const _ _ | fvar _ _ => rfl
    | lit l => cases l <;> simp only [h.hasNat, h.hasStr]
    | app _ _ => simp only [ih]
    | forallE _ _ _ => simp only [ih, typeSortPWFinal_ce h, hc.inferIO, hc.whnf]
    | lam _ _ _ => simp only [ih, proofPWFinal_ce h, hc.inferIO, hc.whnf]
    | letE _ _ _ _ => simp only [ih, hi.infer, hc.whnf, hc.defeq]
    | proj _ _ _ => simp only [ih, hc.inferIO, hc.whnf, h.trie]

private theorem checkConstantValFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (fuel : Nat) (pre : Bool) (limit : Nat) (cv : ConstantVal md) :
    checkConstantValFinal fuel pre ctx₁ limit cv = checkConstantValFinal fuel pre ctx₂ limit cv := by
  unfold checkConstantValFinal
  simp only [h.trie, annotateFinal_capsEquiv h, inferFinal_capsEquiv_eq h, ensureSortFinal_capsEquiv h]

private theorem certifyNatEqsFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (fuel : Nat) :
    ∀ eqs : List (Expr md × Expr md),
      certifyNatEqsFinal fuel ctx₁ eqs = certifyNatEqsFinal fuel ctx₂ eqs
  | [] => rfl
  | eq :: rest => by
    unfold certifyNatEqsFinal
    rw [isDefEqFinal_capsEquiv h, certifyNatEqsFinal_capsEquiv h fuel rest]

private theorem checkDivModAppliedFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (fuel : Nat) (pre : Bool) (applied rhs : Expr md) :
    checkDivModAppliedFinal fuel pre ctx₁ applied rhs =
      checkDivModAppliedFinal fuel pre ctx₂ applied rhs := by
  unfold checkDivModAppliedFinal
  simp only [annotateFinal_capsEquiv h, inferFinal_capsEquiv_eq h, isDefEqFinal_capsEquiv h]

private theorem checkDivModCertsFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (fuel : Nat) (pre : Bool) (limit : Nat)
    (c : Key md) (annVal : Expr md) :
    ∀ (stmts : List (List (Expr md) × Expr md)) (proofs : List (Expr md)),
      checkDivModCertsFinal fuel pre ctx₁ limit c annVal stmts proofs =
        checkDivModCertsFinal fuel pre ctx₂ limit c annVal stmts proofs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | s :: srest, p :: prest => by
    unfold checkDivModCertsFinal
    simp only [h.trie, checkDivModAppliedFinal_capsEquiv h,
      checkDivModCertsFinal_capsEquiv h fuel pre limit c annVal srest prest]

private theorem checkDivModEvidenceFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (fuel : Nat) (pre : Bool) (ev : Evidences md)
    (limit limit2 : Nat) (c : Key md) (value' : Expr md) :
    checkDivModEvidenceFinal fuel pre ev ctx₁ limit limit2 c value' =
      checkDivModEvidenceFinal fuel pre ev ctx₂ limit limit2 c value' := by
  unfold checkDivModEvidenceFinal
  simp only [h.hasNat, h.trie, checkDivModCertsFinal_capsEquiv h]

/-- Relational lift of `FinalEnvCapsEquiv` across `SilentM` triple results `(ctx', limit', env')`. -/
def StateResultCapsEquiv {md : Mode} :
    SilentM md (FinalEnv md × Nat × Env md) → SilentM md (FinalEnv md × Nat × Env md) → Prop
  | .error _, .error _ => True
  | .ok (c₁, l₁, e₁), .ok (c₂, l₂, e₂) => FinalEnvCapsEquiv c₁ c₂ ∧ l₁ = l₂ ∧ e₁ = e₂
  | _, _ => False

private theorem checkBasisDeclFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (limit : Nat) (env : Env md) (kind : BasisKind) :
    StateResultCapsEquiv (checkBasisDeclFinal (ctx₁, limit, env) kind)
      (checkBasisDeclFinal (ctx₂, limit, env) kind) := by
  unfold checkBasisDeclFinal
  dsimp only
  rw [← h.trie]
  cases res : (if basisKindIsQuotFO kind then
      if optIsEqAFO (indexedFind? ctx₁.trie limit eqName) then
        installBasisListFinal ctx₁.trie (limit, env) kind.declsA
      else .error ()
    else installBasisListFinal ctx₁.trie (limit, env) kind.declsA) with
  | error _ => trivial
  | ok p => exact ⟨h.refresh p.1, rfl, rfl⟩

private theorem checkDefnValFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (fuel : Nat) (pre : Bool) (limit : Nat) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) (hint : ReducibilityHint) :
    match checkDefnValFinal fuel pre ctx₁ limit env cv value hint,
          checkDefnValFinal fuel pre ctx₂ limit env cv value hint with
    | .error _, .error _ => True
    | .ok (c₁, l₁, e₁, j₁), .ok (c₂, l₂, e₂, j₂) =>
        FinalEnvCapsEquiv c₁ c₂ ∧ l₁ = l₂ ∧ e₁ = e₂ ∧ j₁ = j₂
    | _, _ => False := by
  unfold checkDefnValFinal
  simp only [← h.trie, annotateFinal_capsEquiv h, inferFinal_capsEquiv_eq h, isDefEqFinal_capsEquiv h]
  by_cases h1 : (!looseBVarsBoundedFO 0 value) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1]
    by_cases h2 : hasFvarFO value = true
    · simp only [h2, ↓reduceIte]; trivial
    · simp only [h2]
      by_cases h3 : (!constsResolveIdx ctx₁.trie limit value) = true
      · simp only [h3, ↓reduceIte]; trivial
      · simp only [h3]
        cases annotateFinal fuel ctx₂ pre 0 value with
        | error _ => trivial
        | ok jv =>
          dsimp only
          by_cases h4 : (!(exprAllLevelParamsDefinedFO cv.levelParams jv &&
              exprAllLevelParamsDefinedFO cv.levelParams value)) = true
          · simp only [h4, ↓reduceIte]; trivial
          · simp only [h4]
            cases inferFinal fuel ctx₂ 0 jv with
            | error _ => trivial
            | ok vtype =>
              dsimp only
              cases isDefEqFinal fuel ctx₂ 0 vtype cv.type with
              | error _ => trivial
              | ok okB =>
                dsimp only
                cases okB with
                | false => trivial
                | true =>
                  dsimp only
                  cases slotAdvance? ctx₁.trie limit (.defnInfo cv jv hint) with
                  | none => trivial
                  | some limit' => exact ⟨h.refresh limit', rfl, rfl, rfl⟩

private theorem checkThmValFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (fuel : Nat) (pre : Bool) (limit : Nat) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) :
    StateResultCapsEquiv (checkThmValFinal fuel pre ctx₁ limit env cv value)
      (checkThmValFinal fuel pre ctx₂ limit env cv value) := by
  unfold checkThmValFinal
  simp only [← h.trie, inferFinal_capsEquiv_eq h, ensureSortFinal_capsEquiv h,
    annotateFinal_capsEquiv h, isDefEqFinal_capsEquiv h]
  cases inferFinal fuel ctx₂ 0 cv.type with
  | error _ => trivial
  | ok stype =>
    dsimp only
    cases ensureSortFinal fuel ctx₂ 0 stype with
    | error _ => trivial
    | ok u =>
      dsimp only
      by_cases h0 : (!Level.isAlwaysZero u) = true
      · simp only [h0, ↓reduceIte]; trivial
      · simp only [h0]
        by_cases h1 : (!looseBVarsBoundedFO 0 value) = true
        · simp only [h1, ↓reduceIte]; trivial
        · simp only [h1]
          by_cases h2 : hasFvarFO value = true
          · simp only [h2, ↓reduceIte]; trivial
          · simp only [h2]
            by_cases h3 : (!constsResolveIdx ctx₁.trie limit value) = true
            · simp only [h3, ↓reduceIte]; trivial
            · simp only [h3]
              cases annotateFinal fuel ctx₂ pre 0 value with
              | error _ => trivial
              | ok jv =>
                dsimp only
                by_cases h4 : (!(exprAllLevelParamsDefinedFO cv.levelParams jv &&
                    exprAllLevelParamsDefinedFO cv.levelParams value)) = true
                · simp only [h4, ↓reduceIte]; trivial
                · simp only [h4]
                  cases inferFinal fuel ctx₂ 0 jv with
                  | error _ => trivial
                  | ok vtype =>
                    dsimp only
                    cases isDefEqFinal fuel ctx₂ 0 vtype cv.type with
                    | error _ => trivial
                    | ok okB =>
                      dsimp only
                      cases okB with
                      | false => trivial
                      | true =>
                        dsimp only
                        cases slotAdvance? ctx₁.trie limit (.thmInfo cv jv) with
                        | none => trivial
                        | some limit' => exact ⟨h.refresh limit', rfl, rfl⟩

private theorem checkOpaqueValFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (fuel : Nat) (pre : Bool) (limit : Nat) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) :
    StateResultCapsEquiv (checkOpaqueValFinal fuel pre ctx₁ limit env cv value)
      (checkOpaqueValFinal fuel pre ctx₂ limit env cv value) := by
  unfold checkOpaqueValFinal
  simp only [← h.trie, annotateFinal_capsEquiv h, inferFinal_capsEquiv_eq h, isDefEqFinal_capsEquiv h]
  by_cases h1 : (!looseBVarsBoundedFO 0 value) = true
  · simp only [h1, ↓reduceIte]; trivial
  · simp only [h1]
    by_cases h2 : hasFvarFO value = true
    · simp only [h2, ↓reduceIte]; trivial
    · simp only [h2]
      by_cases h3 : (!constsResolveIdx ctx₁.trie limit value) = true
      · simp only [h3, ↓reduceIte]; trivial
      · simp only [h3]
        cases annotateFinal fuel ctx₂ pre 0 value with
        | error _ => trivial
        | ok jv =>
          dsimp only
          by_cases h4 : (!(exprAllLevelParamsDefinedFO cv.levelParams jv &&
              exprAllLevelParamsDefinedFO cv.levelParams value)) = true
          · simp only [h4, ↓reduceIte]; trivial
          · simp only [h4]
            cases inferFinal fuel ctx₂ 0 jv with
            | error _ => trivial
            | ok vtype =>
              dsimp only
              cases isDefEqFinal fuel ctx₂ 0 vtype cv.type with
              | error _ => trivial
              | ok okB =>
                dsimp only
                cases okB with
                | false => trivial
                | true =>
                  dsimp only
                  cases slotAdvance? ctx₁.trie limit (.axiomInfo cv) with
                  | none => trivial
                  | some limit' => exact ⟨h.refresh limit', rfl, rfl⟩

private theorem checkDeclTrieFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (fuel : Nat) (pre : Bool) (ev : Evidences md)
    (limit : Nat) (env : Env md) (d : Declaration md) :
    StateResultCapsEquiv (checkDeclTrieFinal fuel pre ev (ctx₁, limit, env) d)
      (checkDeclTrieFinal fuel pre ev (ctx₂, limit, env) d) := by
  unfold checkDeclTrieFinal
  by_cases ha : (!declAnchorOkFO d) = true
  · simp only [ha, ↓reduceIte]; trivial
  · simp only [ha]
    cases d with
    | defnDecl cv value hint =>
      dsimp only
      rw [← h.prim]
      by_cases hc : (keyIsCompilerTrustFO cv.name || (ctx₁.prim.any && keyIsEnabledPrimOpFO ctx₁.prim cv.name)) = true
      · simp only [hc, ↓reduceIte]; trivial
      · simp only [hc]
        rw [checkConstantValFinal_capsEquiv h]
        cases checkConstantValFinal fuel pre ctx₂ limit cv with
        | error _ => trivial
        | ok cv' =>
          dsimp only
          have hd := checkDefnValFinal_capsEquiv h fuel pre limit env cv' value hint
          cases r₁ : checkDefnValFinal fuel pre ctx₁ limit env cv' value hint with
          | error _ =>
            cases r₂ : checkDefnValFinal fuel pre ctx₂ limit env cv' value hint with
            | error _ => trivial
            | ok _ => rw [r₁, r₂] at hd; exact False.elim hd
          | ok s₁ =>
            cases r₂ : checkDefnValFinal fuel pre ctx₂ limit env cv' value hint with
            | error _ => rw [r₁, r₂] at hd; exact False.elim hd
            | ok s₂ =>
              rw [r₁, r₂] at hd
              obtain ⟨c₁, l₁, e₁, j₁⟩ := s₁
              obtain ⟨c₂, l₂, e₂, j₂⟩ := s₂
              obtain ⟨hc', rfl, rfl, rfl⟩ := hd
              dsimp only
              simp only [← h.trie, certifyNatEqsFinal_capsEquiv h,
                checkDivModEvidenceFinal_capsEquiv h]
              have hfin : StateResultCapsEquiv
                  (if keyListContainsFO natDivModNames cv'.name then
                    match checkDivModEvidenceFinal fuel pre ev ctx₂ limit l₁ cv'.name j₁ with
                    | .ok _ => .ok (c₁, l₁, e₁)
                    | .error _ => .error ()
                  else .ok (c₁, l₁, e₁))
                  (if keyListContainsFO natDivModNames cv'.name then
                    match checkDivModEvidenceFinal fuel pre ev ctx₂ limit l₁ cv'.name j₁ with
                    | .ok _ => .ok (c₂, l₁, e₁)
                    | .error _ => .error ()
                  else .ok (c₂, l₁, e₁)) := by
                by_cases hdm : keyListContainsFO natDivModNames cv'.name = true
                · simp only [hdm, ↓reduceIte]
                  cases checkDivModEvidenceFinal fuel pre ev ctx₂ limit l₁ cv'.name j₁ with
                  | error _ => trivial
                  | ok _ => exact ⟨hc', rfl, rfl⟩
                · simp only [hdm]
                  exact ⟨hc', rfl, rfl⟩
              by_cases hn : keyListContainsFO natOpNames cv'.name = true
              · simp only [hn, ↓reduceIte]
                by_cases hev : (!evidenceDefeqOkFO ev cv'.name) = true
                · simp only [hev, ↓reduceIte]; trivial
                · simp only [hev]
                  by_cases hgd : (!(natOpGuardIdx ctx₁.trie l₁ cv'.name &&
                      allNatOpStoredOkIdx ctx₁.trie l₁ (natOpDepsFO cv'.name))) = true
                  · simp only [hgd, ↓reduceIte]; trivial
                  · simp only [hgd]
                    by_cases hres : (!allNatOpEqsResolveIdx ctx₁.trie limit
                        (substNatOpEqs cv'.name j₁ (natOpEquationsFO 0 cv'.name))) = true
                    · simp only [hres, ↓reduceIte]; trivial
                    · simp only [hres]
                      cases certifyNatEqsFinal fuel ctx₂
                          (substNatOpEqs cv'.name j₁ (natOpEquationsFO 0 cv'.name)) with
                      | error _ => trivial
                      | ok okB =>
                        cases okB with
                        | false => trivial
                        | true => exact hfin
              · simp only [hn]
                exact hfin
    | thmDecl cv value =>
      dsimp only
      rw [← h.prim]
      by_cases hc : (keyIsCompilerTrustFO cv.name || (ctx₁.prim.any && keyIsEnabledPrimOpFO ctx₁.prim cv.name)) = true
      · simp only [hc, ↓reduceIte]; trivial
      · simp only [hc]
        rw [checkConstantValFinal_capsEquiv h]
        cases checkConstantValFinal fuel pre ctx₂ limit cv with
        | error _ => trivial
        | ok cv' => exact checkThmValFinal_capsEquiv h fuel pre limit env cv' value
    | opaqueDecl cv value =>
      dsimp only
      rw [← h.trie, ← h.prim, checkConstantValFinal_capsEquiv h]
      by_cases hct : keyIsCompilerTrustOpaqueFO cv.name = true
      · simp only [hct, ↓reduceIte]
        by_cases h1 : (anchorMismatch?FO cv).isNone = true
        · simp only [h1, ↓reduceIte]
          by_cases h2 : (indexedFind? ctx₁.trie limit cv.name).isSome = true
          · simp only [h2, ↓reduceIte]; trivial
          · simp only [h2]
            by_cases h3 : (!looseBVarsBoundedFO 0 value) = true
            · simp only [h3, ↓reduceIte]; trivial
            · simp only [h3]
              by_cases h4 : hasFvarFO value = true
              · simp only [h4, ↓reduceIte]; trivial
              · simp only [h4]
                by_cases h5 : (!exprAllLevelParamsDefinedFO cv.levelParams value) = true
                · simp only [h5, ↓reduceIte]; trivial
                · simp only [h5]
                  cases checkConstantValFinal fuel pre ctx₂ limit cv with
                  | error _ => trivial
                  | ok _ => exact ⟨h, rfl, rfl⟩
        · simp only [h1]; trivial
      · simp only [hct]
        by_cases hax : (keyIsCompilerTrustAxiomFO cv.name ||
            (ctx₁.prim.any && keyIsEnabledPrimOpFO ctx₁.prim cv.name)) = true
        · simp only [hax, ↓reduceIte]; trivial
        · simp only [hax]
          cases checkConstantValFinal fuel pre ctx₂ limit cv with
          | error _ => trivial
          | ok cv' => exact checkOpaqueValFinal_capsEquiv h fuel pre limit env cv' value
    | axiomDecl cv =>
      dsimp only
      rw [← h.trie, checkConstantValFinal_capsEquiv h]
      by_cases hq : keyEqFO cv.name quotSoundName = true
      · simp only [hq, ↓reduceIte]
        by_cases hqc : quotSoundAxiomCanonEqFO cv = true
        · simp only [hqc, ↓reduceIte]; exact ⟨h, rfl, rfl⟩
        · simp only [hqc]; trivial
      · simp only [hq]
        by_cases hca : keyIsCompilerTrustAxiomFO cv.name = true
        · simp only [hca, ↓reduceIte]
          by_cases h1 : (anchorMismatch?FO cv).isNone = true
          · simp only [h1, ↓reduceIte]
            by_cases h2 : (indexedFind? ctx₁.trie limit cv.name).isSome = true
            · simp only [h2, ↓reduceIte]; trivial
            · simp only [h2]
              by_cases htc : keyIsTrustCompilerFO cv.name = true
              · simp only [htc, ↓reduceIte]
                cases checkConstantValFinal fuel pre ctx₂ limit cv with
                | error _ => trivial
                | ok _ => exact ⟨h, rfl, rfl⟩
              · simp only [htc]
                by_cases h3 : (!natListNodupFO cv.levelParams) = true
                · simp only [h3, ↓reduceIte]; trivial
                · simp only [h3]
                  by_cases h4 : (!looseBVarsBoundedFO 0 cv.type) = true
                  · simp only [h4, ↓reduceIte]; trivial
                  · simp only [h4]
                    by_cases h5 : hasFvarFO cv.type = true
                    · simp only [h5, ↓reduceIte]; trivial
                    · simp only [h5]
                      by_cases h6 : (!exprAllLevelParamsDefinedFO cv.levelParams cv.type) = true
                      · simp only [h6, ↓reduceIte]; trivial
                      · simp only [h6]; exact ⟨h, rfl, rfl⟩
          · simp only [h1]; trivial
        · simp only [hca]
          by_cases hco : keyIsCompilerTrustOpaqueFO cv.name = true
          · simp only [hco, ↓reduceIte]; trivial
          · simp only [hco]
            cases checkConstantValFinal fuel pre ctx₂ limit cv with
            | error _ => trivial
            | ok cvA =>
              dsimp only
              by_cases hstd : stdAxiomOkIdx ctx₁.trie limit cvA = true
              · simp only [hstd, ↓reduceIte]
                cases slotAdvance? ctx₁.trie limit (.axiomInfo cvA) with
                | none => trivial
                | some limit' => exact ⟨h.refresh limit', rfl, rfl⟩
              · simp only [hstd]
                by_cases hpc : (keyEqFO cvA.name propextName || keyEqFO cvA.name choiceName) = true
                · simp only [hpc, ↓reduceIte]; trivial
                · simp only [hpc]
                  by_cases hs : keyEqFO cvA.name sorryAxName = true
                  · simp only [hs, ↓reduceIte]; exact ⟨h, rfl, rfl⟩
                  · simp only [hs]; trivial
    | basisDecl kind => exact checkBasisDeclFinal_capsEquiv h limit env kind
    | indDecl block nP =>
      dsimp only
      rw [← h.trie, ← h.natOps, ← h.prim]
      by_cases hs : (!indShapeOkIdx ctx₁.trie limit block) = true
      · simp only [hs, ↓reduceIte]; trivial
      · simp only [hs]
        cases basisPinHitFO block with
        | some kind => exact checkBasisDeclFinal_capsEquiv h limit env kind
        | none =>
          dsimp only
          by_cases hp : indParamsOkFO nP block = true
          · simp only [hp, ↓reduceIte, Bool.false_eq_true]
            suffices hInd : ∀ r : SilentM md (Env md),
              StateResultCapsEquiv
                (match r with
                 | .error _ => .error ()
                 | .ok env' =>
                   if constantInfoListEqFO (env'.consts.drop (env'.consts.length - env.consts.length)) env.consts = true then
                     if (!addedNoBackAuxIdx ctx₁.trie limit (env'.consts.take (env'.consts.length - env.consts.length)) ||
                         (ctx₁.prim.any && constListTouchesPrimOpFO ctx₁.prim (env'.consts.take (env'.consts.length - env.consts.length)))) = true then
                       .error ()
                     else
                       match slotAdvanceRev? ctx₁.trie limit (env'.consts.take (env'.consts.length - env.consts.length)) with
                       | some limit' =>
                         if addedRecCtorsOkIdx ctx₁.trie limit' (env'.consts.take (env'.consts.length - env.consts.length)) = true then
                           .ok (refreshFinalEnvCaps ctx₁ limit', limit', env')
                         else .error ()
                       | none => .error ()
                   else .error ())
                (match r with
                 | .error _ => .error ()
                 | .ok env' =>
                   if constantInfoListEqFO (env'.consts.drop (env'.consts.length - env.consts.length)) env.consts = true then
                     if (!addedNoBackAuxIdx ctx₁.trie limit (env'.consts.take (env'.consts.length - env.consts.length)) ||
                         (ctx₁.prim.any && constListTouchesPrimOpFO ctx₁.prim (env'.consts.take (env'.consts.length - env.consts.length)))) = true then
                       .error ()
                     else
                       match slotAdvanceRev? ctx₁.trie limit (env'.consts.take (env'.consts.length - env.consts.length)) with
                       | some limit' =>
                         if addedRecCtorsOkIdx ctx₁.trie limit' (env'.consts.take (env'.consts.length - env.consts.length)) = true then
                           .ok (refreshFinalEnvCaps ctx₂ limit', limit', env')
                         else .error ()
                       | none => .error ()
                   else .error ()) from hInd _
            intro r
            cases r with
            | error _ => trivial
            | ok env' =>
              by_cases hdrop : constantInfoListEqFO (env'.consts.drop (env'.consts.length - env.consts.length)) env.consts = true
              · simp only [hdrop, ↓reduceIte]
                by_cases hba : (!addedNoBackAuxIdx ctx₁.trie limit (env'.consts.take (env'.consts.length - env.consts.length)) ||
                    (ctx₁.prim.any && constListTouchesPrimOpFO ctx₁.prim (env'.consts.take (env'.consts.length - env.consts.length)))) = true
                · simp only [hba, ↓reduceIte]; trivial
                · simp only [hba]
                  cases slotAdvanceRev? ctx₁.trie limit (env'.consts.take (env'.consts.length - env.consts.length)) with
                  | none => trivial
                  | some limit' =>
                    dsimp only
                    by_cases hrc : addedRecCtorsOkIdx ctx₁.trie limit' (env'.consts.take (env'.consts.length - env.consts.length)) = true
                    · simp only [hrc, ↓reduceIte]; exact ⟨h.refresh limit', rfl, rfl⟩
                    · simp only [hrc]; trivial
              · simp only [hdrop]; trivial
          · simp only [hp]; trivial
    | quotDecl k cv =>
      dsimp only
      by_cases hq : quotPinHitFO k cv = true
      · simp only [hq, ↓reduceIte]
        cases k with
        | type => exact checkBasisDeclFinal_capsEquiv h limit env .quotK
        | ctor | lift | ind | sound => exact ⟨h, rfl, rfl⟩
      · simp only [hq]; trivial

theorem checkDeclsTrieFinalLoop_capsEquiv {md : Mode} (fuel : Nat) (pre : Bool)
    (ev : Evidences md) :
    ∀ (ds : List (Declaration md)) {ctx₁ ctx₂ : FinalEnv md}
      (_h : FinalEnvCapsEquiv ctx₁ ctx₂) (limit : Nat) (env : Env md),
      StateResultCapsEquiv (checkDeclsTrieFinalLoop fuel pre ev (ctx₁, limit, env) ds)
        (checkDeclsTrieFinalLoop fuel pre ev (ctx₂, limit, env) ds)
  | [], _, _, h, _, _ => ⟨h, rfl, rfl⟩
  | d :: ds, ctx₁, ctx₂, h, limit, env => by
    unfold checkDeclsTrieFinalLoop
    have h1 := checkDeclTrieFinal_capsEquiv h fuel pre ev limit env d
    cases r₁ : checkDeclTrieFinal fuel pre ev (ctx₁, limit, env) d with
    | error _ =>
      cases r₂ : checkDeclTrieFinal fuel pre ev (ctx₂, limit, env) d with
      | error _ => trivial
      | ok _ => rw [r₁, r₂] at h1; exact False.elim h1
    | ok s₁ =>
      cases r₂ : checkDeclTrieFinal fuel pre ev (ctx₂, limit, env) d with
      | error _ => rw [r₁, r₂] at h1; exact False.elim h1
      | ok s₂ =>
        rw [r₁, r₂] at h1
        obtain ⟨c₁, l₁, e₁⟩ := s₁
        obtain ⟨c₂, l₂, e₂⟩ := s₂
        obtain ⟨hc, rfl, rfl⟩ := h1
        dsimp only
        exact checkDeclsTrieFinalLoop_capsEquiv fuel pre ev ds hc l₁ e₁

/-- Relational lift of `FinalEnvCapsEquiv` across `Option (FinalEnv × Nat × Env)`. -/
def OptStateCapsEquiv {md : Mode} :
    Option (FinalEnv md × Nat × Env md) → Option (FinalEnv md × Nat × Env md) → Prop
  | none, none => True
  | some (c₁, l₁, e₁), some (c₂, l₂, e₂) => FinalEnvCapsEquiv c₁ c₂ ∧ l₁ = l₂ ∧ e₁ = e₂
  | _, _ => False

private theorem advanceAssumedListFinal_capsEquiv {md : Mode} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (limit : Nat) (env : Env md)
    (cis : List (ConstantInfo md)) :
    OptStateCapsEquiv (advanceAssumedListFinal (ctx₁, limit, env) cis)
      (advanceAssumedListFinal (ctx₂, limit, env) cis) := by
  unfold advanceAssumedListFinal
  dsimp only
  rw [← h.trie, ← h.prim]
  cases advanceAssumedIdempLoop ctx₁.trie limit limit env cis with
  | none => trivial
  | some p =>
    dsimp only
    by_cases hok : (addedRecCtorsOkIdx ctx₁.trie p.1 cis && assumedReservedBasisListOkFO cis) = true
    · simp only [hok, ↓reduceIte]
      by_cases hd : (!ctx₁.prim.natAssumed && listHasNatOpRoleFO cis) = true
      · simp only [hd, ↓reduceIte]
        exact ⟨(h.refresh p.1).disableNatOps, rfl, rfl⟩
      · simp only [hd]
        exact ⟨h.refresh p.1, rfl, rfl⟩
    · simp only [hok]; trivial

theorem execInterleavedFinalLoop_capsEquiv (ev : Evidences .anon) :
    ∀ (steps : List ClaimVerify.InterleavedStep) {ctx₁ ctx₂ : FinalEnv .anon}
      (_h : FinalEnvCapsEquiv ctx₁ ctx₂) (limit : Nat) (env : Env .anon),
      OptStateCapsEquiv
        (ClaimVerify.execInterleavedFinalLoop ev (ctx₁, limit, env) steps)
        (ClaimVerify.execInterleavedFinalLoop ev (ctx₂, limit, env) steps)
  | [], _, _, h, _, _ => ⟨h, rfl, rfl⟩
  | .assumed cis :: rest, ctx₁, ctx₂, h, limit, env => by
    unfold ClaimVerify.execInterleavedFinalLoop
    dsimp only
    have h1 := advanceAssumedListFinal_capsEquiv h limit env cis
    cases r₁ : advanceAssumedListFinal (ctx₁, limit, env) cis with
    | none =>
      cases r₂ : advanceAssumedListFinal (ctx₂, limit, env) cis with
      | none => trivial
      | some _ => rw [r₁, r₂] at h1; exact False.elim h1
    | some s₁ =>
      cases r₂ : advanceAssumedListFinal (ctx₂, limit, env) cis with
      | none => rw [r₁, r₂] at h1; exact False.elim h1
      | some s₂ =>
        rw [r₁, r₂] at h1
        obtain ⟨c₁, l₁, e₁⟩ := s₁
        obtain ⟨c₂, l₂, e₂⟩ := s₂
        obtain ⟨hc, rfl, rfl⟩ := h1
        dsimp only
        exact execInterleavedFinalLoop_capsEquiv ev rest hc l₁ e₁
  | .owned ds effPre :: rest, ctx₁, ctx₂, h, limit, env => by
    unfold ClaimVerify.execInterleavedFinalLoop
    dsimp only
    have h1 := checkDeclsTrieFinalLoop_capsEquiv ClaimVerify.claimKernelFuel effPre ev ds h limit env
    cases r₁ : checkDeclsTrieFinalLoop ClaimVerify.claimKernelFuel effPre ev (ctx₁, limit, env) ds with
    | error _ =>
      cases r₂ : checkDeclsTrieFinalLoop ClaimVerify.claimKernelFuel effPre ev (ctx₂, limit, env) ds with
      | error _ => trivial
      | ok _ => rw [r₁, r₂] at h1; exact False.elim h1
    | ok s₁ =>
      cases r₂ : checkDeclsTrieFinalLoop ClaimVerify.claimKernelFuel effPre ev (ctx₂, limit, env) ds with
      | error _ => rw [r₁, r₂] at h1; exact False.elim h1
      | ok s₂ =>
        rw [r₁, r₂] at h1
        obtain ⟨c₁, l₁, e₁⟩ := s₁
        obtain ⟨c₂, l₂, e₂⟩ := s₂
        obtain ⟨hc, rfl, rfl⟩ := h1
        dsimp only
        exact execInterleavedFinalLoop_capsEquiv ev rest hc l₁ e₁

/-- Relational lift of `FinalEnvCapsEquiv` across `Option (FinalEnv × Env)`. -/
def RunResultCapsEquiv :
    Option (FinalEnv .anon × Env .anon) → Option (FinalEnv .anon × Env .anon) → Prop
  | none, none => True
  | some (c₁, e₁), some (c₂, e₂) => FinalEnvCapsEquiv c₁ c₂ ∧ e₁ = e₂
  | _, _ => False

theorem runStepsFrom_capsEquiv {ctx₁ ctx₂ : FinalEnv .anon}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (ev : Evidences .anon)
    (planned : List (ConstantInfo .anon)) (steps : List ClaimVerify.InterleavedStep) :
    RunResultCapsEquiv (ClaimVerify.runStepsFrom ctx₁ ev planned steps)
      (ClaimVerify.runStepsFrom ctx₂ ev planned steps) := by
  unfold ClaimVerify.runStepsFrom
  have h1 := execInterleavedFinalLoop_capsEquiv ev steps h 0 Env.empty
  cases r₁ : ClaimVerify.execInterleavedFinalLoop ev (ctx₁, 0, Env.empty) steps with
  | none =>
    cases r₂ : ClaimVerify.execInterleavedFinalLoop ev (ctx₂, 0, Env.empty) steps with
    | none => trivial
    | some _ => rw [r₁, r₂] at h1; exact False.elim h1
  | some s₁ =>
    cases r₂ : ClaimVerify.execInterleavedFinalLoop ev (ctx₂, 0, Env.empty) steps with
    | none => rw [r₁, r₂] at h1; exact False.elim h1
    | some s₂ =>
      rw [r₁, r₂] at h1
      obtain ⟨c₁, l₁, e₁⟩ := s₁
      obtain ⟨c₂, l₂, e₂⟩ := s₂
      obtain ⟨hc, rfl, rfl⟩ := h1
      dsimp only
      cases Nat.beq l₁ planned.length with
      | false => trivial
      | true => exact ⟨hc, rfl⟩

theorem runStepsFrom_capsEquiv_env {ctx₁ ctx₂ : FinalEnv .anon}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (ev : Evidences .anon)
    (planned : List (ConstantInfo .anon)) (steps : List ClaimVerify.InterleavedStep) :
    (ClaimVerify.runStepsFrom ctx₁ ev planned steps).map Prod.snd =
      (ClaimVerify.runStepsFrom ctx₂ ev planned steps).map Prod.snd := by
  have hr := runStepsFrom_capsEquiv h ev planned steps
  cases h1 : ClaimVerify.runStepsFrom ctx₁ ev planned steps with
  | none =>
    cases h2 : ClaimVerify.runStepsFrom ctx₂ ev planned steps with
    | none => rfl
    | some _ => rw [h1, h2] at hr; exact False.elim hr
  | some p₁ =>
    cases h2 : ClaimVerify.runStepsFrom ctx₂ ev planned steps with
    | none => rw [h1, h2] at hr; exact False.elim hr
    | some p₂ =>
      rw [h1, h2] at hr
      exact congrArg some hr.2

/-! ### `W1 S8-a`: Exact Driver Equating Theorems (`runInterleavedWith` & `runCertifiedKernelTrie` ↔ `runSteps`) -/

/-- `runInterleavedWith` equals planning followed by the shared step driver `runSteps`
(`W1 S8-a`, `D8 §1.1`). -/
theorem runInterleavedWith_eq_runSteps (allowNativePrims : Bool)
    (rt : IxonWire.WRoleTable) (hashWordsFn : Wire.ByteList → Wire.DigestWords)
    (st : ClaimVerify.LoadedEnv) :
    ClaimVerify.runInterleavedWith allowNativePrims rt hashWordsFn st =
      let evRes := ClaimVerify.resolveEvEntries rt hashWordsFn st rt.evidence
      match ClaimVerify.planInterleavedLoop rt hashWordsFn st evRes.2 .empty
              { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
                natOps := true, natAssumed := allowNativePrims } [] st.order with
      | none => none
      | some (planned, steps) =>
        let prim := match allowNativePrims with
          | true => ClaimVerify.primEnableForPlan (mkFinalTrie planned) steps
          | false => PrimEnable.none
        ClaimVerify.runSteps prim evRes.1 planned steps := by
  unfold ClaimVerify.runInterleavedWith ClaimVerify.runSteps ClaimVerify.runStepsFrom
  rfl

/-- `runCertifiedKernelTrie` equals planning followed by `runStepsFrom` at `mkFinalEnv`
on the single step `[.owned ds pre]` (`W1 S8-a`). -/
theorem runCertifiedKernelTrie_eq_runStepsFrom (pre : Bool) (ev : Evidences .anon)
    (ds : List (Declaration .anon)) :
    ClaimVerify.runCertifiedKernelTrie pre ev ds =
      match ClaimVerify.planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
      | none => none
      | some planned =>
        ClaimVerify.runStepsFrom (mkFinalEnv (mkFinalTrie planned) 0) ev planned [.owned ds pre] := by
  unfold ClaimVerify.runCertifiedKernelTrie
  cases hplan : ClaimVerify.planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => rfl
  | some planned =>
    dsimp only
    unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal
      ClaimVerify.runStepsFrom ClaimVerify.execInterleavedFinalLoop
    dsimp only
    have htriEq : mkFinalTrieFrom (md := .anon) Env.empty planned = mkFinalTrie planned := rfl
    have hlenEmpty : (Env.empty (md := .anon)).consts.length = 0 := rfl
    have hcEmpty : (Env.empty (md := .anon)).consts = [] := rfl
    rw [htriEq, hlenEmpty, hcEmpty]
    simp only [addedRecCtorsOkIdx, listHasNatOpRoleFO, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have hctxEq : mkFinalEnvWith true (mkFinalTrie planned) 0 = mkFinalEnv (mkFinalTrie planned) 0 := rfl
    rw [hctxEq]
    cases checkDeclsTrieFinalLoop ClaimVerify.claimKernelFuel pre ev
        (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) ds with
    | error _ => rfl
    | ok st1 =>
      obtain ⟨ctx', limit', env'⟩ := st1
      dsimp only [ClaimVerify.execInterleavedFinalLoop]
      cases Nat.beq limit' planned.length <;> rfl

/-- **`W1 S8-a` Exact Environment Equivalence (`runCertifiedKernelTrie` = `runSteps PrimEnable.none`):**
the verified environment produced by `runCertifiedKernelTrie` is **bit-for-bit identical**
(`Option (Env .anon)` equality) to running the shared step driver `runSteps PrimEnable.none`
on `[.owned ds pre]`, with zero change to the compiled `ixvm-c` circuit. -/
theorem runCertifiedKernelTrie_eq_runSteps_env (pre : Bool) (ev : Evidences .anon)
    (ds : List (Declaration .anon)) :
    (ClaimVerify.runCertifiedKernelTrie pre ev ds).map Prod.snd =
      (match ClaimVerify.planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
       | none => none
       | some planned =>
         ClaimVerify.runSteps PrimEnable.none ev planned [.owned ds pre]).map Prod.snd := by
  rw [runCertifiedKernelTrie_eq_runStepsFrom]
  cases ClaimVerify.planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => rfl
  | some planned =>
    exact runStepsFrom_capsEquiv_env
      (FinalEnvCapsEquiv.mkFinalEnv_mkFinalEnvWithPrim_none (mkFinalTrie planned) 0)
      ev planned [.owned ds pre]

/-- **`W1 S8-a` Full Pair Equivalence (`runCertifiedKernelTrie` ↔ `runSteps PrimEnable.none`):**
acceptance and verified `Env .anon` agree iff, and the returned `FinalEnv`s satisfy
`FinalEnvCapsEquiv` (agreeing on `trie` and all 9 capability projections). -/
theorem runCertifiedKernelTrie_capsEquiv_runSteps (pre : Bool) (ev : Evidences .anon)
    (ds : List (Declaration .anon)) :
    RunResultCapsEquiv (ClaimVerify.runCertifiedKernelTrie pre ev ds)
      (match ClaimVerify.planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
       | none => none
       | some planned =>
         ClaimVerify.runSteps PrimEnable.none ev planned [.owned ds pre]) := by
  rw [runCertifiedKernelTrie_eq_runStepsFrom]
  cases ClaimVerify.planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => trivial
  | some planned =>
    exact runStepsFrom_capsEquiv
      (FinalEnvCapsEquiv.mkFinalEnv_mkFinalEnvWithPrim_none (mkFinalTrie planned) 0)
      ev planned [.owned ds pre]

theorem runCertifiedKernelTrie_iff_runSteps (pre : Bool) (ev : Evidences .anon)
    (ds : List (Declaration .anon)) (env : Env .anon) :
    (∃ ctx, ClaimVerify.runCertifiedKernelTrie pre ev ds = some (ctx, env)) ↔
    (∃ planned ctx',
      ClaimVerify.planDeclsFinalFrom pre KeyTrie.empty Env.empty ds = some planned ∧
      ClaimVerify.runSteps PrimEnable.none ev planned [.owned ds pre] = some (ctx', env)) := by
  constructor
  · rintro ⟨ctx, h⟩
    have hr := runCertifiedKernelTrie_capsEquiv_runSteps pre ev ds
    rw [h] at hr
    cases hplan : ClaimVerify.planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
    | none => rw [hplan] at hr; exact False.elim hr
    | some planned =>
      rw [hplan] at hr; dsimp only at hr
      cases hs : ClaimVerify.runSteps PrimEnable.none ev planned [.owned ds pre] with
      | none => rw [hs] at hr; exact False.elim hr
      | some p =>
        obtain ⟨ctx', env'⟩ := p
        rw [hs] at hr
        obtain ⟨_, rfl⟩ := hr
        exact ⟨planned, ctx', rfl, hs⟩
  · rintro ⟨planned, ctx', hplan, hs⟩
    have hr := runCertifiedKernelTrie_capsEquiv_runSteps pre ev ds
    rw [hplan] at hr; dsimp only at hr; rw [hs] at hr
    cases hk : ClaimVerify.runCertifiedKernelTrie pre ev ds with
    | none => rw [hk] at hr; exact False.elim hr
    | some p =>
      obtain ⟨ctx, env0⟩ := p
      rw [hk] at hr
      obtain ⟨_, rfl⟩ := hr
      exact ⟨ctx, rfl⟩

private theorem checkDeclsTrieFinalLoop_append_eq {md : Mode} (fuel : Nat) (pre : Bool)
    (ev : Evidences md) :
    ∀ (st : FinalEnv md × Nat × Env md) (ds₁ ds₂ : List (Declaration md)),
      checkDeclsTrieFinalLoop fuel pre ev st (ds₁ ++ ds₂) =
        match checkDeclsTrieFinalLoop fuel pre ev st ds₁ with
        | .error () => .error ()
        | .ok st₁ => checkDeclsTrieFinalLoop fuel pre ev st₁ ds₂
  | _, [], _ => rfl
  | st, d :: rest, ds₂ => by
    simp only [List.cons_append, checkDeclsTrieFinalLoop]
    cases checkDeclTrieFinal fuel pre ev st d with
    | error _ => rfl
    | ok st' => exact checkDeclsTrieFinalLoop_append_eq fuel pre ev st' rest ds₂

/-- Consecutive `.owned` steps with equal `pre` merge identically to a single `.owned (ds₁ ++ ds₂)`
step in `execInterleavedFinalLoop` and `runStepsFrom`. -/
theorem execInterleavedFinalLoop_owned_append (ev : Evidences .anon)
    (st : FinalEnv .anon × Nat × Env .anon) (pre : Bool)
    (ds₁ ds₂ : List (Declaration .anon)) (rest : List ClaimVerify.InterleavedStep) :
    ClaimVerify.execInterleavedFinalLoop ev st (.owned ds₁ pre :: .owned ds₂ pre :: rest) =
      ClaimVerify.execInterleavedFinalLoop ev st (.owned (ds₁ ++ ds₂) pre :: rest) := by
  simp only [ClaimVerify.execInterleavedFinalLoop, checkDeclsTrieFinalLoop_append_eq]
  cases checkDeclsTrieFinalLoop ClaimVerify.claimKernelFuel pre ev st ds₁ with
  | error _ => rfl
  | ok st₁ =>
    cases checkDeclsTrieFinalLoop ClaimVerify.claimKernelFuel pre ev st₁ ds₂ with
    | error _ => rfl
    | ok _ => rfl

theorem runSteps_owned_append (prim : PrimEnable) (ev : Evidences .anon)
    (planned : List (ConstantInfo .anon)) (pre : Bool)
    (ds₁ ds₂ : List (Declaration .anon)) (rest : List ClaimVerify.InterleavedStep) :
    ClaimVerify.runSteps prim ev planned (.owned ds₁ pre :: .owned ds₂ pre :: rest) =
      ClaimVerify.runSteps prim ev planned (.owned (ds₁ ++ ds₂) pre :: rest) := by
  unfold ClaimVerify.runSteps ClaimVerify.runStepsFrom
  rw [execInterleavedFinalLoop_owned_append]

/-- Transport `FinalEnvAgree` across `FinalEnvCapsEquiv`. -/
theorem FinalEnvCapsEquiv.finalEnvAgree {md : Mode} {env : Env md} {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (hfa : FinalEnvAgree env ctx₁) :
    FinalEnvAgree env ctx₂ where
  find := fun hf => h.trie ▸ hfa.find hf
  findProj := fun hs => h.trie ▸ hfa.findProj hs
  projFn := fun hs => h.trie ▸ hfa.projFn hs
  hasNat := h.hasNat ▸ hfa.hasNat
  hasStr := h.hasStr ▸ hfa.hasStr
  hasPUnit := h.hasPUnit ▸ hfa.hasPUnit
  hasIntCtors := fun hi => by rw [← h.hasIntCtors]; exact hfa.hasIntCtors (h.prim ▸ hi)
  hasBoolCtors := fun hb => by rw [← h.hasBoolCtors]; exact hfa.hasBoolCtors (h.prim ▸ hb)
  hasStrToBA := fun hs => by rw [← h.hasStrToBA]; exact hfa.hasStrToBA (h.prim ▸ hs)
  hasStrDecEq := fun hs => by rw [← h.hasStrDecEq]; exact hfa.hasStrDecEq (h.prim ▸ hs)

/-- Unified `EnvModelT` soundness for a self-contained single-step `runSteps PrimEnable.none`
run (directly mirroring `runCertifiedKernelTrie_envModelT`). -/
theorem runSteps_owned_envModelT (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {planned : List (ConstantInfo .anon)}
    {ds : List (Declaration .anon)} {ctx : FinalEnv .anon} {env : Env .anon}
    (h : ClaimVerify.runSteps PrimEnable.none ev planned [.owned ds pre] = some (ctx, env)) :
    FinalTrieInv ctx.trie ∧ FinalEnvAgree env ctx ∧ RecCtorsResolved env ∧
    EnvModelT V .verified env := by
  have hce := runStepsFrom_capsEquiv
    (FinalEnvCapsEquiv.mkFinalEnv_mkFinalEnvWithPrim_none (mkFinalTrie planned) 0)
    ev planned [.owned ds pre]
  unfold ClaimVerify.runSteps at h
  rw [h] at hce
  cases h0 : ClaimVerify.runStepsFrom (mkFinalEnv (mkFinalTrie planned) 0) ev planned [.owned ds pre] with
  | none => rw [h0] at hce; exact False.elim hce
  | some p0 =>
    obtain ⟨ctx₀, env₀⟩ := p0
    rw [h0] at hce
    obtain ⟨hEq, hEnvEq⟩ := hce
    subst hEnvEq
    have hchk : checkDeclsTrieFinalWithFinal ClaimVerify.claimKernelFuel pre ev planned ds =
        .ok (ctx₀, env₀) := by
      unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal
      dsimp only
      have htriEq : mkFinalTrieFrom (md := .anon) Env.empty planned = mkFinalTrie planned := rfl
      have hlenEmpty : (Env.empty (md := .anon)).consts.length = 0 := rfl
      have hcEmpty : (Env.empty (md := .anon)).consts = [] := rfl
      rw [htriEq, hlenEmpty, hcEmpty]
      simp only [addedRecCtorsOkIdx, listHasNatOpRoleFO, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      unfold ClaimVerify.runStepsFrom ClaimVerify.execInterleavedFinalLoop at h0
      dsimp only at h0
      cases hl : checkDeclsTrieFinalLoop ClaimVerify.claimKernelFuel pre ev
          (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) ds with
      | error _ => rw [hl] at h0; exact nomatch h0
      | ok s1 =>
        obtain ⟨c1, l1, e1⟩ := s1
        rw [hl] at h0; dsimp only [ClaimVerify.execInterleavedFinalLoop] at h0
        have hctxEq : mkFinalEnvWith true (mkFinalTrie planned) 0 = mkFinalEnv (mkFinalTrie planned) 0 := rfl
        rw [hctxEq, hl]; dsimp only
        cases hbeq : Nat.beq l1 planned.length with
        | false => rw [hbeq] at h0; exact nomatch h0
        | true =>
          rw [hbeq] at h0; simp only [↓reduceIte]
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h0)
          rfl
    obtain ⟨hinv0, hfa0, hrc0, hm0⟩ := checkDeclsTrieFinalWithFinal_envModelT (V := V) hchk
    exact ⟨hEq.trie ▸ hinv0, hEq.finalEnvAgree hfa0, hrc0, hm0⟩

theorem runSteps_owned_bundle (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {planned : List (ConstantInfo .anon)}
    {ds : List (Declaration .anon)} {res : FinalEnv .anon × Env .anon}
    (h : ClaimVerify.runSteps PrimEnable.none ev planned [.owned ds pre] = some res) :
    KernelModelBundle V res.2 := by
  cases res with
  | mk _ env => exact kernelModelBundle_of_envModelT V (runSteps_owned_envModelT V h).2.2.2

/-- info: 'IxCCAiur.IxVM.Soundness.runInterleavedWith_eq_runSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runInterleavedWith_eq_runSteps

/-- info: 'IxCCAiur.IxVM.Soundness.runCertifiedKernelTrie_eq_runStepsFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runCertifiedKernelTrie_eq_runStepsFrom

/-- info: 'IxCCAiur.IxVM.Soundness.runCertifiedKernelTrie_eq_runSteps_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runCertifiedKernelTrie_eq_runSteps_env

/-- info: 'IxCCAiur.IxVM.Soundness.runCertifiedKernelTrie_iff_runSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runCertifiedKernelTrie_iff_runSteps

/-- info: 'IxCCAiur.IxVM.Soundness.runSteps_owned_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runSteps_owned_bundle

end IxCCAiur.IxVM.Soundness
