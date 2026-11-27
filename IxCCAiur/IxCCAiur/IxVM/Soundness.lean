import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.Entry
import IxCCAiur.CompiledCert
import IxCCAiur.CompressionIntrinsics
import IxCK.Kernel.Ixon.Values
import IxCK.Kernel.Verify.Cached.Reference
import IxCK.Kernel.Verify.Cached.ReferenceUnder
import IxCK.Kernel.Model.Fold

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

/-- **Concrete Milestone 1 end-to-end soundness theorem (`CompiledCert.TypedCert` →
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

/-- **End-to-end M3 capstone: certified aliased `--assert-ok` `.ixa` artifact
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

/-- **Concrete M3 specialization to aliased `Entry.entryCheckSlice`**:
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

/-! ## Section 4: Milestone 2 Full `ClaimVerify` Kernel Soundness Bridge -/

/-- Whenever `ClaimVerify.runCertifiedKernel ev ds = some env`, the unmodified
certified kernel `Ix.Kernel.checkDeclsPure` accepts `ds` in `.verified` mode. -/
theorem runCertifiedKernel_acceptsRef {ev : Evidences .anon}
    {ds : List (Declaration .anon)} {env : Env .anon}
    (h : ClaimVerify.runCertifiedKernel ev ds = some env) :
    AcceptsRef .verified ev ds env := by
  unfold ClaimVerify.runCertifiedKernel at h
  cases hchk : checkDeclsPure .verified (fueledOps .verified ClaimVerify.claimKernelFuel) ev ds with
  | ok env' =>
    rw [hchk] at h
    cases h
    exact ⟨ClaimVerify.claimKernelFuel, hchk⟩
  | error _ =>
    rw [hchk] at h
    cases h

/-- Any accepted `ClaimVerify.runCertifiedKernel` yields the full `IxCK`
soundness bundle (`AcceptsRef`, `StrongModel`, `ValueClauses`,
`no_proof_of_False`, `no_proof_of_Empty`) in every set theory `V`. -/
theorem runCertifiedKernel_bundle (V : Type w) [SetTheory V]
    {ev : Evidences .anon} {ds : List (Declaration .anon)} {env : Env .anon}
    (h : ClaimVerify.runCertifiedKernel ev ds = some env) :
    KernelAcceptedBundle V ev ds env :=
  kernelAcceptedBundle_of_acceptsRef V (runCertifiedKernel_acceptsRef h)

private theorem absurd_none_eq_some {α : Type} {x : α} {P : Prop}
    (h : (none : Option α) = some x) : P :=
  nomatch h

private theorem absurd_zero_eq_one {P : Prop} (h : (0 : Nat) = 1) : P :=
  nomatch h

/-- **Pure host `Check` verifier soundness (`ClaimVerify.verifyCheckPure`)**:
whenever `verifyCheckPure` returns `some env`, there exist `ev` and `ds`
satisfying the full `IxCK` soundness bundle for `env` in every set theory `V`. -/
theorem verifyCheckPure_sound (V : Type w) [SetTheory V]
    {store : ClaimVerify.PureStore} {hashFn : Wire.ByteList → Wire.ByteList}
    {bindingAddr targetAddr : Wire.ByteList} {env : Env .anon}
    (h : ClaimVerify.verifyCheckPure store hashFn bindingAddr targetAddr = some env) :
    ∃ ev ds, KernelAcceptedBundle V ev ds env := by
  unfold ClaimVerify.verifyCheckPure at h
  repeat any_goals (first | split at h | exact absurd_none_eq_some h)
  all_goals exact ⟨_, _, runCertifiedKernel_bundle V h⟩

/-- **Pure host `CheckEnv` verifier soundness (`ClaimVerify.verifyCheckEnvPure`)**:
whenever `verifyCheckEnvPure` returns `some env`, there exist `ev` and `ds`
satisfying the full `IxCK` soundness bundle for `env` in every set theory `V`. -/
theorem verifyCheckEnvPure_sound (V : Type w) [SetTheory V]
    {store : ClaimVerify.PureStore} {hashFn : Wire.ByteList → Wire.ByteList}
    {bindingAddr ownedRootAddr : Wire.ByteList} {env : Env .anon}
    (h : ClaimVerify.verifyCheckEnvPure store hashFn bindingAddr ownedRootAddr = some env) :
    ∃ ev ds, KernelAcceptedBundle V ev ds env := by
  unfold ClaimVerify.verifyCheckEnvPure at h
  repeat any_goals (first | split at h | exact absurd_none_eq_some h | (dsimp only at h; split at h))
  all_goals exact ⟨_, _, runCertifiedKernel_bundle V h⟩

/-- **Pure host `Eval` verifier soundness (`ClaimVerify.verifyEvalPure`)**:
whenever `verifyEvalPure` returns `some env`, there exist `ev` and `ds`
satisfying the full `IxCK` soundness bundle for `env` in every set theory `V`. -/
theorem verifyEvalPure_sound (V : Type w) [SetTheory V]
    {store : ClaimVerify.PureStore} {hashFn : Wire.ByteList → Wire.ByteList}
    {bindingAddr inAddr outAddr : Wire.ByteList} {env : Env .anon}
    (h : ClaimVerify.verifyEvalPure store hashFn bindingAddr inAddr outAddr = some env) :
    ∃ ev ds, KernelAcceptedBundle V ev ds env := by
  unfold ClaimVerify.verifyEvalPure at h
  repeat any_goals (first | split at h | exact absurd_none_eq_some h | (dsimp only at h; split at h))
  all_goals
    cases h
    exact ⟨_, _, runCertifiedKernel_bundle V ‹ClaimVerify.runCertifiedKernel _ _ = some _›⟩

/-- **Pure host `Binding` verifier soundness (`ClaimVerify.verifyBindingPure`)**:
whenever `verifyBindingPure` returns `some env`, there exist `ev` and `ds`
satisfying the full `IxCK` soundness bundle for `env` in every set theory `V`. -/
theorem verifyBindingPure_sound (V : Type w) [SetTheory V]
    {store : ClaimVerify.PureStore} {hashFn : Wire.ByteList → Wire.ByteList}
    {bindingAddr : Wire.ByteList} {env : Env .anon}
    (h : ClaimVerify.verifyBindingPure store hashFn bindingAddr = some env) :
    ∃ ev ds, KernelAcceptedBundle V ev ds env := by
  unfold ClaimVerify.verifyBindingPure at h
  repeat any_goals (first | split at h | exact absurd_none_eq_some h | (dsimp only at h; split at h))
  all_goals
    cases h
    exact ⟨_, _, runCertifiedKernel_bundle V ‹ClaimVerify.runCertifiedKernel _ _ = some _›⟩

/-- **Circuit `Check` verifier soundness (Variant 4)**: whenever
`ClaimVerify.verifyCheckCircuit validator payload = 1` (without unfolding any
witness-IO or BLAKE3 intrinsic), there exist `ev`, `ds`, and `env` satisfying
the full `IxCK` soundness bundle in every set theory `V`. -/
theorem verifyCheckCircuit_sound (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyCheckCircuit validator payload = 1) :
    ∃ ev ds env, KernelAcceptedBundle V ev ds env := by
  unfold ClaimVerify.verifyCheckCircuit at h
  repeat any_goals (first | split at h | exact absurd_zero_eq_one h | (dsimp only at h; split at h))
  all_goals exact ⟨_, _, _, runCertifiedKernel_bundle V ‹ClaimVerify.runCertifiedKernel _ _ = some _›⟩

/-- **Circuit `CheckEnv` verifier soundness (Variant 5)**: whenever
`ClaimVerify.verifyCheckEnvCircuit validator payload = 1` (without unfolding any
witness-IO or BLAKE3 intrinsic), there exist `ev`, `ds`, and `env` satisfying
the full `IxCK` soundness bundle in every set theory `V`. -/
theorem verifyCheckEnvCircuit_sound (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyCheckEnvCircuit validator payload = 1) :
    ∃ ev ds env, KernelAcceptedBundle V ev ds env := by
  unfold ClaimVerify.verifyCheckEnvCircuit at h
  repeat any_goals (first | split at h | exact absurd_zero_eq_one h | (dsimp only at h; split at h))
  all_goals exact ⟨_, _, _, runCertifiedKernel_bundle V ‹ClaimVerify.runCertifiedKernel _ _ = some _›⟩

/-- **Circuit `Eval` verifier soundness (Variant 3)**: whenever
`ClaimVerify.verifyEvalCircuit validator payload = 1` (without unfolding any
witness-IO or BLAKE3 intrinsic), there exist `ev`, `ds`, and `env` satisfying
the full `IxCK` soundness bundle in every set theory `V`. -/
theorem verifyEvalCircuit_sound (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyEvalCircuit validator payload = 1) :
    ∃ ev ds env, KernelAcceptedBundle V ev ds env := by
  unfold ClaimVerify.verifyEvalCircuit at h
  repeat any_goals (first | split at h | exact absurd_zero_eq_one h | (dsimp only at h; split at h))
  all_goals exact ⟨_, _, _, runCertifiedKernel_bundle V ‹ClaimVerify.runCertifiedKernel _ _ = some _›⟩

/-- **Circuit `Binding` verifier soundness (Variant 10)**: whenever
`ClaimVerify.verifyBindingCircuit validator payload = 1` (without unfolding any
witness-IO or BLAKE3 intrinsic), there exist `ev`, `ds`, and `env` satisfying
the full `IxCK` soundness bundle in every set theory `V`. -/
theorem verifyBindingCircuit_sound (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyBindingCircuit validator payload = 1) :
    ∃ ev ds env, KernelAcceptedBundle V ev ds env := by
  unfold ClaimVerify.verifyBindingCircuit at h
  repeat any_goals (first | split at h | exact absurd_zero_eq_one h | (dsimp only at h; split at h))
  all_goals exact ⟨_, _, _, runCertifiedKernel_bundle V ‹ClaimVerify.runCertifiedKernel _ _ = some _›⟩

/-- **Unified `Entry.verifyClaim` kernel-claim soundness**: whenever
`Entry.verifyClaim d0..d7 = 1` on any kernel-checked claim variant (`Eval`,
`Check`, `CheckEnv`, or `Binding`), there exist `ev`, `ds`, and `env`
satisfying the full `IxCK` soundness bundle (`AcceptsRef`, `StrongModel V env`,
`ValueClauses`, `no_proof_of_False`, and `no_proof_of_Empty`) in every set
theory `V`. -/
theorem verifyClaim_kernel_sound (V : Type w) [SetTheory V]
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h : Entry.verifyClaim d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind :
      let hdr := Wire.parseClaimHeader (Wire.ioReadClaim d0 d1 d2 d3 d4 d5 d6 d7)
      hdr.kind = .eval ∨ hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .binding) :
    ∃ ev ds env, KernelAcceptedBundle V ev ds env := by
  unfold Entry.verifyClaim ClaimVerify.verifyClaimCircuit at h
  dsimp only at h hKind
  split at h
  · exfalso; exact Nat.zero_ne_one h
  · split at h
    · exfalso; exact Nat.zero_ne_one h
    · rcases hKind with hk | hk | hk | hk <;> rw [hk] at h
      · exact verifyEvalCircuit_sound V h
      · exact verifyCheckCircuit_sound V h
      · exact verifyCheckEnvCircuit_sound V h
      · exact verifyBindingCircuit_sound V h

/-- **Concrete M3 specialization to aliased full `Entry.verifyClaim`**:
accepted trace rows for an `AliasedTypedCert` (`--entry-name IxVM::verify_claim --assert-ok`)
whose source corresponds to `Entry.verifyClaim` on any kernel-checked claim variant
(`Eval`, `Check`, `CheckEnv`, or `Binding`) directly imply `AcceptsRef`,
`StrongModel V env`, `ValueClauses`, `no_proof_of_False`, and `no_proof_of_Empty`
in every set theory `V` (zero `sorry`, standard Lean axioms only). -/
theorem aliasedTypedCert_ixvm_verifyClaim_sound (V : Type w) [SetTheory V]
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
    (hClaim : ∀ k v,
      IxCC.Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram)
        (i, [d0, d1, d2, d3, d4, d5, d6, d7].map ZMod.val) k = .ok v →
      IxCC.Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) →
      Entry.verifyClaim d0.val d1.val d2.val d3.val d4.val d5.val d6.val d7.val = 1)
    (hKind :
      let hdr := Wire.parseClaimHeader
        (Wire.ioReadClaim d0.val d1.val d2.val d3.val d4.val d5.val d6.val d7.val)
      hdr.kind = .eval ∨ hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .binding) :
    ∃ ev ds env, KernelAcceptedBundle V ev ds env := by
  obtain ⟨k, v, hk, hobs⟩ :=
    cert.accepted_assertOk_nat hf hAssert hexp hret hfn valid signed rooted outside bound
      checked arguments decoded hcov hshape
  exact verifyClaim_kernel_sound V d0.val d1.val d2.val d3.val d4.val d5.val d6.val d7.val
    (hClaim k v hk hobs) hKind

/-! ## Section 5: Axiom Hygiene Guards (`[propext, Classical.choice, Quot.sound]` only) -/

/--
info: 'IxCCAiur.IxVM.Soundness.runCertifiedKernel_bundle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms runCertifiedKernel_bundle

/--
info: 'IxCCAiur.IxVM.Soundness.verifyCheckPure_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyCheckPure_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyCheckEnvPure_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyCheckEnvPure_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyEvalPure_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyEvalPure_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyBindingPure_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyBindingPure_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyCheckCircuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyCheckCircuit_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyCheckEnvCircuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyCheckEnvCircuit_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyEvalCircuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyEvalCircuit_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyBindingCircuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyBindingCircuit_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyClaim_kernel_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyClaim_kernel_sound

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

/--
info: 'IxCCAiur.IxVM.Soundness.aliasedTypedCert_ixvm_verifyClaim_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms aliasedTypedCert_ixvm_verifyClaim_sound

end IxCCAiur.IxVM.Soundness
