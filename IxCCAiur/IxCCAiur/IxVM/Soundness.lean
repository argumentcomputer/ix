import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.Entry
import IxCCAiur.CompiledCert
import IxCCAiur.CompressionIntrinsics
import IxCCAiur.CompressionIntrinsicsProof
import IxCK.Kernel.Ixon.Values
import IxCK.Kernel.Verify.Cached.Reference
import IxCK.Kernel.Verify.Cached.ReferenceUnder
import IxCK.Kernel.Verify.Cached.SilentRef
import IxCK.Kernel.Verify.Cached.FinalRef
import IxCK.Kernel.Model.Fold
import IxCK.Kernel.Model.Capstone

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

/-- **Compositional assumption-step soundness predicate**: every assumed-frontier
installation step (`ClaimVerify.stepAssumedAtCircuit`) along `st.order` preserves
both the certified kernel's graded set-theoretic model invariant `EnvModelT V .verified`
and `Binding`-certified non-`Nat` primitive reduction contracts (`PrimEnableValid`)
under idempotent installation (`installIdempSpec`). -/
def AssumedStepsSound (V : Type w) [SetTheory V]
    (rt : IxonWire.WRoleTable) (st : ClaimVerify.LoadedEnv) : Prop :=
  ∀ (addr : Wire.DigestWords) (emitted emitted' : IxonWire.AddrNatTrie)
    (planTrie : FinalTrie .anon) (env : Env .anon) (cis : List (ConstantInfo .anon)),
    addr ∈ st.order →
    ClaimVerify.stepAssumedAtCircuit rt st emitted addr planTrie = some (emitted', cis) →
    EnvModelT V .verified env →
    EnvModelT V .verified (installIdempSpec env cis) ∧
    (∀ p : PrimEnable, PrimEnableValid p env →
      PrimEnableValid p (installIdempSpec env cis))

/-- Predicate: every `.assumed cis` step in `steps` is witnessed by a `stepAssumedAtCircuit`
call at some `addr ∈ st.order`. -/
def StepsAssumedWitnessed (rt : IxonWire.WRoleTable) (st : ClaimVerify.LoadedEnv)
    (steps : List ClaimVerify.InterleavedStep) : Prop :=
  ∀ cis, ClaimVerify.InterleavedStep.assumed cis ∈ steps →
    ∃ addr ∈ st.order, ∃ emitted emitted' planTrie,
      ClaimVerify.stepAssumedAtCircuit rt st emitted addr planTrie = some (emitted', cis)

private theorem listReverseInterleavedStepAux_mem :
    ∀ (xs acc : List ClaimVerify.InterleavedStep) (s : ClaimVerify.InterleavedStep),
      s ∈ ClaimVerify.listReverseInterleavedStepAux xs acc ↔ s ∈ xs ∨ s ∈ acc
  | [], acc, s => by
    simp only [ClaimVerify.listReverseInterleavedStepAux, List.not_mem_nil, false_or]
  | x :: xs, acc, s => by
    simp only [ClaimVerify.listReverseInterleavedStepAux]
    rw [listReverseInterleavedStepAux_mem xs (x :: acc) s, List.mem_cons, List.mem_cons]
    exact ⟨fun h => by
        rcases h with hxs | (rfl | hacc)
        · exact Or.inl (Or.inr hxs)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hacc,
      fun h => by
        rcases h with (rfl | hxs) | hacc
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hxs
        · exact Or.inr (Or.inr hacc)⟩

private theorem planInterleavedLoopCircuit_steps_witnessed
    {rt : IxonWire.WRoleTable} {st : ClaimVerify.LoadedEnv} {evPreOk : Bool} :
    ∀ (addrs : List Wire.DigestWords) (emitted : IxonWire.AddrNatTrie)
      (acc : ClaimVerify.PlanAcc) (revSteps : List ClaimVerify.InterleavedStep)
      (planned : List (ConstantInfo .anon)) (steps : List ClaimVerify.InterleavedStep),
      (∀ a ∈ addrs, a ∈ st.order) →
      StepsAssumedWitnessed rt st revSteps →
      ClaimVerify.planInterleavedLoopCircuit rt st evPreOk emitted acc revSteps addrs =
        some (planned, steps) →
      StepsAssumedWitnessed rt st steps
  | [], _, _, revSteps, _, steps, _, hrev, h => by
    unfold ClaimVerify.planInterleavedLoopCircuit at h
    cases h
    intro cis hmem
    unfold ClaimVerify.listReverseInterleavedStep at hmem
    rw [listReverseInterleavedStepAux_mem] at hmem
    rcases hmem with h1 | h2
    · exact hrev cis h1
    · exact nomatch h2
  | addr :: rest, emitted, acc, revSteps, planned, steps, hsub, hrev, h => by
    unfold ClaimVerify.planInterleavedLoopCircuit at h
    dsimp only at h
    have hmem : addr ∈ st.order := hsub addr List.mem_cons_self
    have hsub' : ∀ a ∈ rest, a ∈ st.order := fun a ha => hsub a (List.mem_cons_of_mem addr ha)
    cases his : ClaimVerify.isAssumedOrOrphanRecCircuit rt st addr with
    | true =>
      rw [his] at h; dsimp only at h
      cases hstep : ClaimVerify.stepAssumedAtCircuit rt st emitted addr acc.trie with
      | none => rw [hstep] at h; cases h
      | some p =>
        obtain ⟨emitted', cis⟩ := p
        rw [hstep] at h; dsimp only at h
        cases cis with
        | nil =>
          dsimp only at h
          exact planInterleavedLoopCircuit_steps_witnessed rest emitted'
            (ClaimVerify.planPushCisIdemp acc []) revSteps planned steps hsub' hrev h
        | cons c cs =>
          dsimp only at h
          have hrev' : StepsAssumedWitnessed rt st (.assumed (c :: cs) :: revSteps) := by
            intro cis' hm'
            rcases List.mem_cons.mp hm' with heq | hold
            · cases heq
              exact ⟨addr, hmem, emitted, emitted', acc.trie, hstep⟩
            · exact hrev cis' hold
          exact planInterleavedLoopCircuit_steps_witnessed rest emitted'
            (ClaimVerify.planPushCisIdemp acc (c :: cs)) (.assumed (c :: cs) :: revSteps)
            planned steps hsub' hrev' h
    | false =>
      rw [his] at h; dsimp only at h
      cases hbuild : ClaimVerify.buildOwnedDeclsAtCircuit rt st emitted addr with
      | none => rw [hbuild] at h; cases h
      | some q =>
        obtain ⟨emitted', ds, preOk⟩ := q
        rw [hbuild] at h; dsimp only at h
        cases hpl : ClaimVerify.planDeclsFinalLoop
            (ClaimVerify.effPreForDecls preOk evPreOk ds) acc ds with
        | none => rw [hpl] at h; cases h
        | some acc' =>
          rw [hpl] at h; dsimp only at h
          cases ds with
          | nil =>
            dsimp only at h
            exact planInterleavedLoopCircuit_steps_witnessed rest emitted' acc'
              revSteps planned steps hsub' hrev h
          | cons d ds' =>
            dsimp only at h
            have hrev' : StepsAssumedWitnessed rt st
                (.owned (d :: ds') (ClaimVerify.effPreForDecls preOk evPreOk (d :: ds')) :: revSteps) := by
              intro cis' hm'
              rcases List.mem_cons.mp hm' with heq | hold
              · cases heq
              · exact hrev cis' hold
            exact planInterleavedLoopCircuit_steps_witnessed rest emitted' acc'
              (.owned (d :: ds') (ClaimVerify.effPreForDecls preOk evPreOk (d :: ds')) :: revSteps)
              planned steps hsub' hrev' h

private theorem indexedFind?_isNone_of_le_ixvm {final : FinalTrie .anon} {limit limit' : Nat}
    (hle : limit ≤ limit') {k : Key .anon}
    (h : (indexedFind? final limit' k).isNone = true) :
    (indexedFind? final limit k).isNone = true := by
  unfold indexedFind? at h ⊢
  cases hf : final.find? k with
  | none => rfl
  | some p =>
    obtain ⟨c, _⟩ := p
    rw [hf] at h
    dsimp only at h ⊢
    by_cases h1 : c ≤ limit
    · have h2 : c ≤ limit' := Nat.le_trans h1 hle
      simp only [h2, ↓reduceIte] at h; exact nomatch h
    · simp only [h1, ↓reduceIte]; rfl

private theorem refreshFinalEnvCaps_trie_ixvm (ctx : FinalEnv .anon) (limit : Nat) :
    (refreshFinalEnvCaps ctx limit).trie = ctx.trie :=
  refreshFinalEnvCaps_trie ctx limit

private theorem advanceAssumedIdempLoop_noLateAux {final : FinalTrie .anon}
    (hinv : FinalTrieInv final) (limit0 : Nat) :
    ∀ {cis : List (ConstantInfo .anon)} {limit limit' : Nat} {env env' : Env .anon},
      advanceAssumedIdempLoop final limit0 limit env cis = some (limit', env') →
      limit ≤ limit' ∧
      (∀ k c ci', final.find? k = some (c, ci') → limit < c → c ≤ limit' →
        addedNoBackAuxOneIdx final limit0 ci' = true)
  | [], limit, limit', env, env', h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨Nat.le_refl _, fun _ _ _ _ h1 h2 => by omega⟩
  | ci :: rest, limit, limit', _, _, h => by
    unfold advanceAssumedIdempLoop at h
    cases hf : indexedFind? final limit ci.name with
    | some _ =>
      rw [hf] at h
      exact advanceAssumedIdempLoop_noLateAux hinv limit0 h
    | none =>
      rw [hf] at h
      by_cases hnb : addedNoBackAuxOneIdx final limit0 ci = true
      · simp only [hnb, ↓reduceIte] at h
        cases hsl : slotAdvance? final limit ci with
        | none => rw [hsl] at h; exact nomatch h
        | some lim1 =>
          rw [hsl] at h
          have h1 : lim1 = limit + 1 := slotAdvance?_eq_succ hsl
          subst h1
          obtain ⟨hle1, hno1⟩ := advanceAssumedIdempLoop_noLateAux hinv limit0 h
          refine ⟨Nat.le_trans (Nat.le_succ limit) hle1, ?_⟩
          intro k c ci' hk hgt hle'
          by_cases hceq : c = limit + 1
          · subst hceq
            unfold slotAdvance? at hsl
            cases hfi : final.find? ci.name with
            | none => rw [hfi] at hsl; exact nomatch hsl
            | some p =>
              obtain ⟨c0, ci0⟩ := p
              rw [hfi] at hsl
              dsimp only at hsl
              by_cases hcond : (Nat.beq c0 (limit + 1) && constantInfoEqFO ci0 ci) = true
              · simp only [hcond, ↓reduceIte] at hsl
                simp only [Bool.and_eq_true, natBeq_eq_true, constantInfoEqFO_eq,
                  beq_iff_eq] at hcond
                have hkEq : k = ci.name :=
                  hinv.unique k ci.name (limit + 1) ci' ci0 hk (hcond.1 ▸ hfi)
                subst hkEq
                rw [hfi] at hk
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hk)
                rw [hcond.2]
                exact hnb
              · simp only [hcond] at hsl; exact nomatch hsl
          · exact hno1 k c ci' hk (by omega) hle'
      · simp only [hnb] at h; exact nomatch h

private theorem advanceAssumedListFinal_noLateAux {ctx ctx' : FinalEnv .anon}
    {limit limit' : Nat} {env env' : Env .anon} {cis : List (ConstantInfo .anon)}
    (hinv : FinalTrieInv ctx.trie)
    (h : advanceAssumedListFinal (ctx, limit, env) cis = some (ctx', limit', env')) :
    ctx'.trie = ctx.trie ∧ limit ≤ limit' ∧
    (NoLateAux ctx.trie limit' → NoLateAux ctx.trie limit) := by
  unfold advanceAssumedListFinal at h
  dsimp only at h
  cases hl : advanceAssumedIdempLoop ctx.trie limit limit env cis with
  | none => rw [hl] at h; exact nomatch h
  | some res =>
    obtain ⟨lim1, _⟩ := res
    rw [hl] at h
    dsimp only at h
    by_cases hrcOk : addedRecCtorsOkIdx ctx.trie lim1 cis = true
    · simp only [hrcOk, ↓reduceIte] at h
      have ht := Option.some.inj h
      have hcEq : refreshFinalEnvCaps ctx lim1 = ctx' := congrArg Prod.fst ht
      have hlEq : lim1 = limit' := congrArg (fun p => p.2.1) ht
      subst hcEq; subst hlEq
      obtain ⟨hle, hno⟩ := advanceAssumedIdempLoop_noLateAux hinv limit hl
      refine ⟨refreshFinalEnvCaps_trie_ixvm ctx lim1, hle, fun hnext k c ci' hk hgt => ?_⟩
      by_cases hc : c ≤ lim1
      · exact addedNoBackAuxOneIdx_spec (hno k c ci' hk hgt hc)
      · have hn := hnext k c ci' hk (by omega)
        exact ⟨fun tbl heq => indexedFind?_isNone_of_le_ixvm hle (hn.1 tbl heq),
          fun cv mI rP rules T j h1 h2 =>
            indexedFind?_isNone_of_le_ixvm hle (hn.2 cv mI rP rules T j h1 h2)⟩
    · simp only [hrcOk] at h; exact nomatch h

private theorem execInterleavedFinalLoop_noLateAux {ev : Evidences .anon} :
    ∀ (steps : List ClaimVerify.InterleavedStep)
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon},
      FinalTrieInv ctx.trie →
      ClaimVerify.execInterleavedFinalLoop ev (ctx, limit, env) steps = some (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧ limit ≤ limit' ∧
      (NoLateAux ctx.trie limit' → NoLateAux ctx.trie limit)
  | [], ctx, ctx', limit, limit', _, _, _, h => by
    have ht := Option.some.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    subst hcEq; subst hlEq
    exact ⟨rfl, Nat.le_refl _, id⟩
  | step :: rest, ctx, ctx', limit, limit', env, env', hinv, h => by
    unfold ClaimVerify.execInterleavedFinalLoop at h
    cases step with
    | assumed cis =>
      dsimp only at h
      cases hadv : advanceAssumedListFinal (ctx, limit, env) cis with
      | none => rw [hadv] at h; exact nomatch h
      | some st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hadv] at h
        obtain ⟨ht1, hle1, hnla1⟩ := advanceAssumedListFinal_noLateAux hinv hadv
        have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
        obtain ⟨ht2, hle2, hnla2⟩ := execInterleavedFinalLoop_noLateAux rest hinv1 h
        refine ⟨ht2.trans ht1, Nat.le_trans hle1 hle2, fun hn => ?_⟩
        rw [← ht1] at hn
        exact hnla1 (ht1 ▸ hnla2 hn)
    | owned ds effPre =>
      dsimp only at h
      cases hchk : checkDeclsTrieFinalLoop ClaimVerify.claimKernelFuel effPre ev (ctx, limit, env) ds with
      | error _ => rw [hchk] at h; exact nomatch h
      | ok st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hchk] at h
        obtain ⟨ht1, hle1, hnla1⟩ := checkDeclsTrieFinalLoop_noLateAux hinv hchk
        have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
        obtain ⟨ht2, hle2, hnla2⟩ := execInterleavedFinalLoop_noLateAux rest hinv1 h
        refine ⟨ht2.trans ht1, Nat.le_trans hle1 hle2, fun hn => ?_⟩
        rw [← ht1] at hn
        exact hnla1 (ht1 ▸ hnla2 hn)

/-- Unified shard-immutable interleaved loop preserves `FinalTrieInv`, `EnvAgree`,
`FinalCapsMatch`, `RecCtorsResolved`, `FinalEnvAgree`, `PrimEnableValid`, and
`EnvModelT V .verified` across arbitrary interleaved assumed installations
(`advanceAssumedListFinal`) and kernel-checked owned declarations (`checkDeclsTrieFinalLoop`),
supporting non-convex shards (`C → B → A`). -/
theorem execInterleavedFinalLoop_envModelT (V : Type w) [SetTheory V]
    {rt : IxonWire.WRoleTable} {st : ClaimVerify.LoadedEnv} {ev : Evidences .anon}
    (hAsm : AssumedStepsSound V rt st) :
    ∀ (steps : List ClaimVerify.InterleavedStep)
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon},
      StepsAssumedWitnessed rt st steps →
      FinalTrieInv ctx.trie →
      EnvAgree ctx.trie limit env →
      NoLateAux ctx.trie limit' →
      FinalCapsMatch ctx env →
      RecCtorsResolved env →
      PrimEnableValid ctx.prim env →
      EnvModelT V .verified env →
      ClaimVerify.execInterleavedFinalLoop ev (ctx, limit, env) steps = some (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧
      ctx'.prim = ctx.prim ∧
      limit ≤ limit' ∧
      EnvAgree ctx.trie limit' env' ∧
      FinalCapsMatch ctx' env' ∧
      RecCtorsResolved env' ∧
      FinalEnvAgree env' ctx' ∧
      PrimEnableValid ctx'.prim env' ∧
      EnvModelT V .verified env'
  | [], ctx, ctx', limit, limit', env, env', _, hinv, hag, hnlaEnd, hcaps, hrc, hprim, hm, h => by
    have ht := Option.some.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : env = env' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc,
      FinalEnvAgree.of_caps hinv hag hnlaEnd hcaps, hprim, hm⟩
  | step :: rest, ctx, ctx', limit, limit', env, env', hwit, hinv, hag, hnlaEnd, hcaps, hrc, hprim, hm, h => by
    unfold ClaimVerify.execInterleavedFinalLoop at h
    have hwitRest : StepsAssumedWitnessed rt st rest :=
      fun cis hm' => hwit cis (List.mem_cons_of_mem step hm')
    cases step with
    | assumed cis =>
      dsimp only at h
      cases hadv : advanceAssumedListFinal (ctx, limit, env) cis with
      | none => rw [hadv] at h; exact nomatch h
      | some st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hadv] at h
        obtain ⟨ht1, hle1, hag1, hcaps1, hrc1, henv1, _⟩ :=
          advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
        have hp1 : ctx1.prim = ctx.prim := advanceAssumedListFinal_prim hadv
        obtain ⟨addr, haddrMem, emitted, emitted', planTrie, hstep⟩ :=
          hwit cis List.mem_cons_self
        obtain ⟨hm1', hprim1'⟩ := hAsm addr emitted emitted' planTrie env cis haddrMem hstep hm
        have hm1 : EnvModelT V .verified env1 := henv1 ▸ hm1'
        have hprim1 : PrimEnableValid ctx1.prim env1 :=
          hp1.symm ▸ henv1 ▸ hprim1' ctx.prim hprim
        have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
        have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
        have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
        obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprim2, hm2⟩ :=
          execInterleavedFinalLoop_envModelT V hAsm rest hwitRest hinv1 hag1' hnlaEnd1
            hcaps1 hrc1 hprim1 hm1 h
        exact ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
          hcaps2, hrc2, hfa2, hprim2, hm2⟩
    | owned ds effPre =>
      dsimp only at h
      cases hchk : checkDeclsTrieFinalLoop ClaimVerify.claimKernelFuel effPre ev (ctx, limit, env) ds with
      | error _ => rw [hchk] at h; exact nomatch h
      | ok st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hchk] at h
        obtain ⟨ht1, _, _⟩ := checkDeclsTrieFinalLoop_noLateAux hinv hchk
        have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
        obtain ⟨_, _, hnlaRest⟩ := execInterleavedFinalLoop_noLateAux rest hinv1 h
        have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
        have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
        obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, _, hprim1, hm1⟩ :=
          checkDeclsTrieFinalLoop_envModelT hinv hag hnlaLim1 hcaps hrc hprim hm hchk
        have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
        obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprim2, hm2⟩ :=
          execInterleavedFinalLoop_envModelT V hAsm rest hwitRest hinv1 hag1' hnlaEnd1
            hcaps1 hrc1 hprim1 hm1 h
        exact ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
          hcaps2, hrc2, hfa2, hprim2, hm2⟩

/-- **Unified interleaved compositional soundness (`3.6`)**: given `AssumedStepsSound V rt st`,
any accepted `ClaimVerify.runInterleavedCircuit rt st = some res` establishes the full `IxCK`
model & consistency soundness bundle `KernelModelBundle V res.2` in every set theory `V`. -/
theorem runInterleavedCircuit_bundle (V : Type w) [SetTheory V]
    {rt : IxonWire.WRoleTable} {st : ClaimVerify.LoadedEnv}
    {res : FinalEnv .anon × Env .anon}
    (hAsm : AssumedStepsSound V rt st)
    (h : ClaimVerify.runInterleavedCircuit rt st = some res) :
    KernelModelBundle V res.2 := by
  unfold ClaimVerify.runInterleavedCircuit at h
  dsimp only at h
  cases hplan : ClaimVerify.planInterleavedLoopCircuit rt st
      (ClaimVerify.resolveEvEntriesCircuit rt st rt.evidence).2 .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order with
  | none => rw [hplan] at h; exact nomatch h
  | some ps =>
    obtain ⟨planned, steps⟩ := ps
    rw [hplan] at h
    dsimp only at h
    cases hexec : ClaimVerify.execInterleavedFinalLoop
        (ClaimVerify.resolveEvEntriesCircuit rt st rt.evidence).1
        (mkFinalEnvWithPrim (ClaimVerify.primEnableForPlan (mkFinalTrie planned) steps)
          (mkFinalTrie planned) 0, 0, Env.empty) steps with
    | none => rw [hexec] at h; exact nomatch h
    | some fin =>
      obtain ⟨ctx', limit', env'⟩ := fin
      rw [hexec] at h
      dsimp only at h
      cases hlim : Nat.beq limit' planned.length with
      | false => rw [hlim] at h; exact nomatch h
      | true =>
        rw [hlim] at h
        cases h
        have hlimEq : limit' = planned.length := (natBeq_eq_true limit' planned.length).mp hlim
        have hwit : StepsAssumedWitnessed rt st steps :=
          planInterleavedLoopCircuit_steps_witnessed st.order .empty
            { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] planned steps
            (fun _ ha => ha) (fun _ hm => nomatch hm) hplan
        let p := ClaimVerify.primEnableForPlan (mkFinalTrie planned) steps
        have hinv : FinalTrieInv (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie :=
          mkFinalTrie_inv planned
        have hag0 : EnvAgree (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie 0 Env.empty :=
          mkFinalTrie_agree planned
        have hcaps0 : FinalCapsMatch (mkFinalEnvWithPrim p (mkFinalTrie planned) 0) Env.empty :=
          FinalCapsMatch.mkFinalEnvWithPrim (prim := p) hag0
        have hnlaEnd : NoLateAux (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie limit' :=
          NoLateAux.of_bound (fun _ _ _ hf => hlimEq ▸ mkFinalTrie_bound planned hf)
        obtain ⟨_, _, _, _, _, _, _, _, hm'⟩ := execInterleavedFinalLoop_envModelT V hAsm steps hwit
          hinv hag0 hnlaEnd hcaps0 RecCtorsResolved.empty (PrimEnableValid.empty p)
          EnvModelT.empty hexec
        exact kernelModelBundle_of_envModelT V hm'

/-- **Compositional assumption-frontier soundness (`3.6`)**: given any
authenticated frontier environment `env₀` with `EnvModelT V .verified env₀`,
an accepted `ClaimVerify.runCertifiedKernelTrieFrom pre ev env₀ ds = some res`
preserves `KernelModelBundle V res.2` without re-checking assumed bodies. -/
theorem runCertifiedKernelTrieFrom_bundle (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {env₀ : Env .anon}
    {ds : List (Declaration .anon)} {res : FinalEnv .anon × Env .anon}
    (h0 : EnvModelT V .verified env₀)
    (h : ClaimVerify.runCertifiedKernelTrieFrom pre ev env₀ ds = some res) :
    KernelModelBundle V res.2 := by
  cases res with
  | mk _ env =>
    unfold ClaimVerify.runCertifiedKernelTrieFrom at h
    cases hplan : ClaimVerify.planDeclsFinalFrom pre (mkTrieOfEnv env₀) env₀ ds with
    | none => rw [hplan] at h; cases h
    | some plannedNew =>
      rw [hplan] at h
      dsimp only at h
      cases hchk : checkDeclsTrieFinalFromWithFinal ClaimVerify.claimKernelFuel pre ev env₀ plannedNew ds with
      | error _ => rw [hchk] at h; cases h
      | ok r =>
        rw [hchk] at h
        cases h
        exact kernelModelBundle_of_envModelT V (checkDeclsTrieFinalFromWithFinal_envModelT h0 hchk).2.2.2

/-- Any accepted `ClaimVerify.runCertifiedKernel` yields `KernelModelBundle V env`
in every set theory `V`. -/
theorem runCertifiedKernel_bundle (V : Type w) [SetTheory V]
    {ev : Evidences .anon} {ds : List (Declaration .anon)} {env : Env .anon}
    (h : ClaimVerify.runCertifiedKernel ev ds = some env) :
    KernelModelBundle V env := by
  unfold ClaimVerify.runCertifiedKernel at h
  cases ht : ClaimVerify.runCertifiedKernelTrie false ev ds with
  | none => rw [ht] at h; cases h
  | some p =>
    rw [ht] at h
    cases h
    exact runCertifiedKernelTrie_bundle V ht

private theorem absurd_none_eq_some {α : Type} {x : α} {P : Prop}
    (h : (none : Option α) = some x) : P :=
  nomatch h

private theorem absurd_zero_eq_one {P : Prop} (h : (0 : Nat) = 1) : P :=
  nomatch h

/-- **Pure host `Check` verifier soundness (`ClaimVerify.verifyCheckPure`)**:
whenever `verifyCheckPure` returns `some env`, `env` satisfies the full `IxCK`
model & consistency bundle in every set theory `V`. -/
theorem verifyCheckPure_sound (V : Type w) [SetTheory V]
    {store : ClaimVerify.PureStore} {hashFn : Wire.ByteList → Wire.ByteList}
    {bindingAddr targetAddr : Wire.ByteList} {env : Env .anon}
    (h : ClaimVerify.verifyCheckPure store hashFn bindingAddr targetAddr = some env) :
    KernelModelBundle V env := by
  unfold ClaimVerify.verifyCheckPure at h
  repeat any_goals (first | split at h | exact absurd_none_eq_some h | (dsimp only at h; split at h))
  all_goals
    cases h
    exact runCertifiedKernelTrie_bundle V ‹ClaimVerify.runCertifiedKernelTrie _ _ _ = some _›

/-- **Pure host `CheckEnv` verifier soundness (`ClaimVerify.verifyCheckEnvPure`)**:
whenever `verifyCheckEnvPure` returns `some env`, `env` satisfies the full `IxCK`
model & consistency bundle in every set theory `V`. -/
theorem verifyCheckEnvPure_sound (V : Type w) [SetTheory V]
    {store : ClaimVerify.PureStore} {hashFn : Wire.ByteList → Wire.ByteList}
    {bindingAddr ownedRootAddr : Wire.ByteList} {env : Env .anon}
    (h : ClaimVerify.verifyCheckEnvPure store hashFn bindingAddr ownedRootAddr = some env) :
    KernelModelBundle V env := by
  unfold ClaimVerify.verifyCheckEnvPure at h
  repeat any_goals (first | split at h | exact absurd_none_eq_some h | (dsimp only at h; split at h))
  all_goals
    cases h
    exact runCertifiedKernelTrie_bundle V ‹ClaimVerify.runCertifiedKernelTrie _ _ _ = some _›

/-- **Pure host `Eval` verifier soundness (`ClaimVerify.verifyEvalPure`)**:
whenever `verifyEvalPure` returns `some env`, `env` satisfies the full `IxCK`
model & consistency bundle in every set theory `V`. -/
theorem verifyEvalPure_sound (V : Type w) [SetTheory V]
    {store : ClaimVerify.PureStore} {hashFn : Wire.ByteList → Wire.ByteList}
    {bindingAddr inAddr outAddr : Wire.ByteList} {env : Env .anon}
    (h : ClaimVerify.verifyEvalPure store hashFn bindingAddr inAddr outAddr = some env) :
    KernelModelBundle V env := by
  unfold ClaimVerify.verifyEvalPure at h
  repeat any_goals (first | split at h | exact absurd_none_eq_some h | (dsimp only at h; split at h))
  all_goals
    cases h
    exact runCertifiedKernelTrie_bundle V ‹ClaimVerify.runCertifiedKernelTrie _ _ _ = some _›

/-- **Pure host `Binding` verifier soundness (`ClaimVerify.verifyBindingPure`)**:
whenever `verifyBindingPure` returns `some env`, `env` satisfies the full `IxCK`
model & consistency bundle in every set theory `V`. -/
theorem verifyBindingPure_sound (V : Type w) [SetTheory V]
    {store : ClaimVerify.PureStore} {hashFn : Wire.ByteList → Wire.ByteList}
    {bindingAddr : Wire.ByteList} {env : Env .anon}
    (h : ClaimVerify.verifyBindingPure store hashFn bindingAddr = some env) :
    KernelModelBundle V env := by
  unfold ClaimVerify.verifyBindingPure at h
  repeat any_goals (first | split at h | exact absurd_none_eq_some h | (dsimp only at h; split at h))
  all_goals
    cases h
    exact runCertifiedKernelTrie_bundle V ‹ClaimVerify.runCertifiedKernelTrie _ _ _ = some _›

/-- **Circuit `Check` verifier soundness (Variant 4, compositional `3.6`)**: whenever
`ClaimVerify.verifyCheckCircuit validator payload = 1` (without unfolding any
witness-IO or BLAKE3 intrinsic) and any non-empty assumption frontier extracted by
`ClaimVerify.checkFrontier` satisfies `AssumedStepsSound V rt st`, there exists `env`
satisfying the full `IxCK` model & consistency bundle in every set theory `V`. -/
theorem verifyCheckCircuit_sound (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyCheckCircuit validator payload = 1)
    (hAsm : ∀ rt st, ClaimVerify.checkFrontier validator payload = some (rt, st) →
      AssumedStepsSound V rt st) :
    ∃ env, KernelModelBundle V env := by
  unfold ClaimVerify.verifyCheckCircuit at h
  cases hp : ClaimVerify.prepareCheckCircuit validator payload with
  | none => rw [hp] at h; exact absurd_zero_eq_one h
  | some p =>
    cases p with
    | selfContained ds ev preOk =>
      rw [hp] at h; dsimp only at h
      cases hk : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
      | none => rw [hk] at h; exact absurd_zero_eq_one h
      | some res => exact ⟨res.2, runCertifiedKernelTrie_bundle V hk⟩
    | compositional rt st =>
      rw [hp] at h; dsimp only at h
      cases hk : ClaimVerify.runInterleavedCircuit rt st with
      | none => rw [hk] at h; exact absurd_zero_eq_one h
      | some res =>
        have hstep : AssumedStepsSound V rt st :=
          hAsm rt st (by unfold ClaimVerify.checkFrontier; rw [hp])
        exact ⟨res.2, runInterleavedCircuit_bundle V hstep hk⟩

/-- Unconditional self-contained `Check` corollary (when `checkFrontier = none`). -/
theorem verifyCheckCircuit_selfContained_sound (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyCheckCircuit validator payload = 1)
    (hNoAsm : ClaimVerify.checkFrontier validator payload = none) :
    ∃ env, KernelModelBundle V env :=
  verifyCheckCircuit_sound V h (fun _ _ hsome => by rw [hNoAsm] at hsome; cases hsome)

/-- **Circuit `CheckEnv` verifier soundness (Variant 5, compositional `3.6`)**: whenever
`ClaimVerify.verifyCheckEnvCircuit validator payload = 1` and any non-empty assumption frontier
extracted by `ClaimVerify.checkEnvFrontier` satisfies `AssumedStepsSound V rt st`,
there exists `env` satisfying the full `IxCK` model & consistency bundle in every set theory `V`. -/
theorem verifyCheckEnvCircuit_sound (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyCheckEnvCircuit validator payload = 1)
    (hAsm : ∀ rt st, ClaimVerify.checkEnvFrontier validator payload = some (rt, st) →
      AssumedStepsSound V rt st) :
    ∃ env, KernelModelBundle V env := by
  unfold ClaimVerify.verifyCheckEnvCircuit at h
  cases hp : ClaimVerify.prepareCheckEnvCircuit validator payload with
  | none => rw [hp] at h; exact absurd_zero_eq_one h
  | some p =>
    cases p with
    | selfContained ds ev preOk =>
      rw [hp] at h; dsimp only at h
      cases hk : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
      | none => rw [hk] at h; exact absurd_zero_eq_one h
      | some res => exact ⟨res.2, runCertifiedKernelTrie_bundle V hk⟩
    | compositional rt st =>
      rw [hp] at h; dsimp only at h
      cases hk : ClaimVerify.runInterleavedCircuit rt st with
      | none => rw [hk] at h; exact absurd_zero_eq_one h
      | some res =>
        have hstep : AssumedStepsSound V rt st :=
          hAsm rt st (by unfold ClaimVerify.checkEnvFrontier; rw [hp])
        exact ⟨res.2, runInterleavedCircuit_bundle V hstep hk⟩

/-- Unconditional self-contained `CheckEnv` corollary (when `checkEnvFrontier = none`). -/
theorem verifyCheckEnvCircuit_selfContained_sound (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyCheckEnvCircuit validator payload = 1)
    (hNoAsm : ClaimVerify.checkEnvFrontier validator payload = none) :
    ∃ env, KernelModelBundle V env :=
  verifyCheckEnvCircuit_sound V h (fun _ _ hsome => by rw [hNoAsm] at hsome; cases hsome)

/-- **Circuit `Eval` verifier soundness (Variant 3, compositional `3.6`)**: whenever
`ClaimVerify.verifyEvalCircuit validator payload = 1` and any non-empty assumption frontier
extracted by `ClaimVerify.evalFrontier` satisfies `AssumedStepsSound V rt st`,
there exists `env` satisfying the full `IxCK` model & consistency bundle in every set theory `V`. -/
theorem verifyEvalCircuit_sound (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyEvalCircuit validator payload = 1)
    (hAsm : ∀ rt st, ClaimVerify.evalFrontier validator payload = some (rt, st) →
      AssumedStepsSound V rt st) :
    ∃ env, KernelModelBundle V env := by
  unfold ClaimVerify.verifyEvalCircuit at h
  cases hp : ClaimVerify.prepareEvalCircuit validator payload with
  | none => rw [hp] at h; exact absurd_zero_eq_one h
  | some p =>
    rw [hp] at h; dsimp only at h
    cases hk0 : p.kernel with
    | selfContained ds ev preOk =>
      rw [hk0] at h; dsimp only at h
      cases hk : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
      | none => rw [hk] at h; exact absurd_zero_eq_one h
      | some res => exact ⟨res.2, runCertifiedKernelTrie_bundle V hk⟩
    | compositional rt st =>
      rw [hk0] at h; dsimp only at h
      cases hk : ClaimVerify.runInterleavedCircuit rt st with
      | none => rw [hk] at h; exact absurd_zero_eq_one h
      | some res =>
        have hstep : AssumedStepsSound V rt st :=
          hAsm rt st (by unfold ClaimVerify.evalFrontier; rw [hp]; dsimp only; rw [hk0])
        exact ⟨res.2, runInterleavedCircuit_bundle V hstep hk⟩

/-- Unconditional self-contained `Eval` corollary (when `evalFrontier = none`). -/
theorem verifyEvalCircuit_selfContained_sound (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyEvalCircuit validator payload = 1)
    (hNoAsm : ClaimVerify.evalFrontier validator payload = none) :
    ∃ env, KernelModelBundle V env :=
  verifyEvalCircuit_sound V h (fun _ _ hsome => by rw [hNoAsm] at hsome; cases hsome)

/-- **Circuit `Binding` verifier soundness (Variant 10)**: whenever
`ClaimVerify.verifyBindingCircuit validator payload = 1` (without unfolding any
witness-IO or BLAKE3 intrinsic), there exists `env` satisfying the full `IxCK`
model & consistency bundle in every set theory `V`. -/
theorem verifyBindingCircuit_sound (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyBindingCircuit validator payload = 1) :
    ∃ env, KernelModelBundle V env := by
  unfold ClaimVerify.verifyBindingCircuit at h
  repeat any_goals (first | split at h | exact absurd_zero_eq_one h | (dsimp only at h; split at h))
  all_goals exact ⟨_, runCertifiedKernelTrie_bundle V ‹ClaimVerify.runCertifiedKernelTrie _ _ _ = some _›⟩

/-- **Unified `Entry.verifyClaim` kernel-claim soundness (compositional `3.6`)**: whenever
`Entry.verifyClaim d0..d7 = 1` on any kernel-checked claim variant (`Eval`,
`Check`, `CheckEnv`, or `Binding`) and any assumption frontier extracted by
`ClaimVerify.claimFrontier` satisfies `AssumedStepsSound V rt st`, there exists `env`
satisfying the full `IxCK` model & consistency bundle (`StrongModel V env`, `ValueClauses`,
`no_proof_of_False`, and `no_proof_of_Empty`) in every set theory `V`. -/
theorem verifyClaim_kernel_sound (V : Type w) [SetTheory V]
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h : Entry.verifyClaim d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind :
      let hdr := Wire.parseClaimHeader (Wire.ioReadAuthClaim d0 d1 d2 d3 d4 d5 d6 d7)
      hdr.kind = .eval ∨ hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .binding)
    (hAsm : ∀ rt st, ClaimVerify.claimFrontier d0 d1 d2 d3 d4 d5 d6 d7 = some (rt, st) →
      AssumedStepsSound V rt st) :
    ∃ env, KernelModelBundle V env := by
  unfold Entry.verifyClaim ClaimVerify.verifyClaimCircuit at h
  dsimp only at h hKind
  cases hok : (Wire.parseClaimHeader (Wire.ioReadAuthClaim d0 d1 d2 d3 d4 d5 d6 d7)).ok with
  | false => rw [hok] at h; exact absurd_zero_eq_one h
  | true =>
    rw [hok] at h; dsimp only at h
    rcases hKind with hk | hk | hk | hk <;> (rw [hk] at h; dsimp only at h)
    · exact verifyEvalCircuit_sound V h (fun rt st he =>
        hAsm rt st (by unfold ClaimVerify.claimFrontier; dsimp only; rw [hok]; dsimp only; rw [hk]; exact he))
    · exact verifyCheckCircuit_sound V h (fun rt st hc =>
        hAsm rt st (by unfold ClaimVerify.claimFrontier; dsimp only; rw [hok]; dsimp only; rw [hk]; exact hc))
    · exact verifyCheckEnvCircuit_sound V h (fun rt st hce =>
        hAsm rt st (by unfold ClaimVerify.claimFrontier; dsimp only; rw [hok]; dsimp only; rw [hk]; exact hce))
    · exact verifyBindingCircuit_sound V h

/-- Unconditional self-contained `Entry.verifyClaim` corollary (when `claimFrontier = none`). -/
theorem verifyClaim_selfContained_sound (V : Type w) [SetTheory V]
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h : Entry.verifyClaim d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind :
      let hdr := Wire.parseClaimHeader (Wire.ioReadAuthClaim d0 d1 d2 d3 d4 d5 d6 d7)
      hdr.kind = .eval ∨ hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .binding)
    (hNoAsm : ClaimVerify.claimFrontier d0 d1 d2 d3 d4 d5 d6 d7 = none) :
    ∃ env, KernelModelBundle V env :=
  verifyClaim_kernel_sound V d0 d1 d2 d3 d4 d5 d6 d7 h hKind
    (fun _ _ hsome => by rw [hNoAsm] at hsome; cases hsome)

/-- **Concrete specialization to aliased full `Entry.verifyClaim` (compositional)**:
accepted trace rows for an `AliasedTypedCert` (`--entry-name IxVM::verify_claim --assert-ok`)
whose source corresponds to `Entry.verifyClaim` on any kernel-checked claim variant
(`Eval`, `Check`, `CheckEnv`, or `Binding`), given `AssumedStepsSound V rt st` for any
extracted assumption frontier (`ClaimVerify.claimFrontier`), directly imply
`StrongModel V env`, `ValueClauses`, `no_proof_of_False`, and `no_proof_of_Empty` in every
set theory `V` (zero `sorry`, standard Lean axioms only). -/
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
        (Wire.ioReadAuthClaim d0.val d1.val d2.val d3.val d4.val d5.val d6.val d7.val)
      hdr.kind = .eval ∨ hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .binding)
    (hAsm : ∀ rt st, ClaimVerify.claimFrontier d0.val d1.val d2.val d3.val d4.val d5.val d6.val d7.val = some (rt, st) →
      AssumedStepsSound V rt st) :
    ∃ env, KernelModelBundle V env := by
  obtain ⟨k, v, hk, hobs⟩ :=
    cert.accepted_assertOk_nat hf hAssert hexp hret hfn valid signed rooted outside bound
      checked arguments decoded hcov hshape
  exact verifyClaim_kernel_sound V d0.val d1.val d2.val d3.val d4.val d5.val d6.val d7.val
    (hClaim k v hk hobs) hKind hAsm

/-! ## Section 5: Non-Vacuous Digest-Bound Soundness Over `AuthStore` (All 6 Claim Kinds)

Replaces the vacuous dummy-stub theorem above with non-vacuous, digest-bound soundness
over `ClaimVerify.AuthStore` and `ClaimVerify.verifyClaimWith` using real `Blake3.Pure.digest`:
* **Zero `hKind` restriction**: covers ALL 6 valid claim variants (`.contains`, `.reveal`,
  `.check`, `.checkEnv`, `.eval`, `.binding`) and rejects Variant 9 (`.retired`).
* **Digest-bound**: every claim is pinned directly to `S.claim ⟨d0..d7⟩ = some claimBytes`
  with `blake3PureWords claimBytes = ⟨d0..d7⟩`, and every verified environment / Merkle tree /
  revealed constant is pinned directly to the addresses parsed from `hdr.rest`.
* **Constructively non-vacuous**: explicit witnesses prove `verifyClaimWith S d0..d7 = 1`
  is satisfiable across concrete claims authenticated under real `Blake3.Pure.digest`. -/

/-- Parameterized compositional assumption-step soundness predicate for `runInterleaved`
under any pure digest function `hashWordsFn` (in particular `ClaimVerify.blake3PureWords`). -/
def AssumedStepsSoundWith (V : Type w) [SetTheory V]
    (hashWordsFn : Wire.ByteList → Wire.DigestWords)
    (rt : IxonWire.WRoleTable) (st : ClaimVerify.LoadedEnv) : Prop :=
  ∀ (addr : Wire.DigestWords) (emitted emitted' : IxonWire.AddrNatTrie)
    (planTrie : FinalTrie .anon) (env : Env .anon) (cis : List (ConstantInfo .anon)),
    addr ∈ st.order →
    ClaimVerify.stepAssumedAt rt hashWordsFn st emitted addr planTrie = some (emitted', cis) →
    EnvModelT V .verified env →
    EnvModelT V .verified (installIdempSpec env cis) ∧
    (∀ p : PrimEnable, PrimEnableValid p env →
      PrimEnableValid p (installIdempSpec env cis))

/-- Predicate: every `.assumed cis` step in `steps` is witnessed by `stepAssumedAt`. -/
def StepsAssumedWitnessedWith (hashWordsFn : Wire.ByteList → Wire.DigestWords)
    (rt : IxonWire.WRoleTable) (st : ClaimVerify.LoadedEnv)
    (steps : List ClaimVerify.InterleavedStep) : Prop :=
  ∀ cis, ClaimVerify.InterleavedStep.assumed cis ∈ steps →
    ∃ addr ∈ st.order, ∃ emitted emitted' planTrie,
      ClaimVerify.stepAssumedAt rt hashWordsFn st emitted addr planTrie = some (emitted', cis)

private theorem planInterleavedLoop_steps_witnessed
    {hashWordsFn : Wire.ByteList → Wire.DigestWords}
    {rt : IxonWire.WRoleTable} {st : ClaimVerify.LoadedEnv} {evPreOk : Bool} :
    ∀ (addrs : List Wire.DigestWords) (emitted : IxonWire.AddrNatTrie)
      (acc : ClaimVerify.PlanAcc) (revSteps : List ClaimVerify.InterleavedStep)
      (planned : List (ConstantInfo .anon)) (steps : List ClaimVerify.InterleavedStep),
      (∀ a ∈ addrs, a ∈ st.order) →
      StepsAssumedWitnessedWith hashWordsFn rt st revSteps →
      ClaimVerify.planInterleavedLoop rt hashWordsFn st evPreOk emitted acc revSteps addrs =
        some (planned, steps) →
      StepsAssumedWitnessedWith hashWordsFn rt st steps
  | [], _, _, revSteps, _, steps, _, hrev, h => by
    unfold ClaimVerify.planInterleavedLoop at h
    cases h
    intro cis hmem
    unfold ClaimVerify.listReverseInterleavedStep at hmem
    rw [listReverseInterleavedStepAux_mem] at hmem
    rcases hmem with h1 | h2
    · exact hrev cis h1
    · exact nomatch h2
  | addr :: rest, emitted, acc, revSteps, planned, steps, hsub, hrev, h => by
    unfold ClaimVerify.planInterleavedLoop at h
    dsimp only at h
    have hmem : addr ∈ st.order := hsub addr List.mem_cons_self
    have hsub' : ∀ a ∈ rest, a ∈ st.order := fun a ha => hsub a (List.mem_cons_of_mem addr ha)
    cases his : ClaimVerify.isAssumedOrOrphanRec rt hashWordsFn st addr with
    | true =>
      rw [his] at h; dsimp only at h
      cases hstep : ClaimVerify.stepAssumedAt rt hashWordsFn st emitted addr acc.trie with
      | none => rw [hstep] at h; cases h
      | some p =>
        obtain ⟨emitted', cis⟩ := p
        rw [hstep] at h; dsimp only at h
        cases cis with
        | nil =>
          dsimp only at h
          exact planInterleavedLoop_steps_witnessed rest emitted'
            (ClaimVerify.planPushCisIdemp acc []) revSteps planned steps hsub' hrev h
        | cons c cs =>
          dsimp only at h
          have hrev' : StepsAssumedWitnessedWith hashWordsFn rt st (.assumed (c :: cs) :: revSteps) := by
            intro cis' hm'
            rcases List.mem_cons.mp hm' with heq | hold
            · cases heq
              exact ⟨addr, hmem, emitted, emitted', acc.trie, hstep⟩
            · exact hrev cis' hold
          exact planInterleavedLoop_steps_witnessed rest emitted'
            (ClaimVerify.planPushCisIdemp acc (c :: cs)) (.assumed (c :: cs) :: revSteps)
            planned steps hsub' hrev' h
    | false =>
      rw [his] at h; dsimp only at h
      cases hbuild : ClaimVerify.buildOwnedDeclsAt rt hashWordsFn st emitted addr with
      | none => rw [hbuild] at h; cases h
      | some q =>
        obtain ⟨emitted', ds, preOk⟩ := q
        rw [hbuild] at h; dsimp only at h
        cases hpl : ClaimVerify.planDeclsFinalLoop
            (ClaimVerify.effPreForDecls preOk evPreOk ds) acc ds with
        | none => rw [hpl] at h; cases h
        | some acc' =>
          rw [hpl] at h; dsimp only at h
          cases ds with
          | nil =>
            dsimp only at h
            exact planInterleavedLoop_steps_witnessed rest emitted' acc'
              revSteps planned steps hsub' hrev h
          | cons d ds' =>
            dsimp only at h
            have hrev' : StepsAssumedWitnessedWith hashWordsFn rt st
                (.owned (d :: ds') (ClaimVerify.effPreForDecls preOk evPreOk (d :: ds')) :: revSteps) := by
              intro cis' hm'
              rcases List.mem_cons.mp hm' with heq | hold
              · cases heq
              · exact hrev cis' hold
            exact planInterleavedLoop_steps_witnessed rest emitted' acc'
              (.owned (d :: ds') (ClaimVerify.effPreForDecls preOk evPreOk (d :: ds')) :: revSteps)
              planned steps hsub' hrev' h

theorem execInterleavedFinalLoop_envModelT_with (V : Type w) [SetTheory V]
    {hashWordsFn : Wire.ByteList → Wire.DigestWords}
    {rt : IxonWire.WRoleTable} {st : ClaimVerify.LoadedEnv} {ev : Evidences .anon}
    (hAsm : AssumedStepsSoundWith V hashWordsFn rt st) :
    ∀ (steps : List ClaimVerify.InterleavedStep)
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon},
      StepsAssumedWitnessedWith hashWordsFn rt st steps →
      FinalTrieInv ctx.trie →
      EnvAgree ctx.trie limit env →
      NoLateAux ctx.trie limit' →
      FinalCapsMatch ctx env →
      RecCtorsResolved env →
      PrimEnableValid ctx.prim env →
      EnvModelT V .verified env →
      ClaimVerify.execInterleavedFinalLoop ev (ctx, limit, env) steps = some (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧
      ctx'.prim = ctx.prim ∧
      limit ≤ limit' ∧
      EnvAgree ctx.trie limit' env' ∧
      FinalCapsMatch ctx' env' ∧
      RecCtorsResolved env' ∧
      FinalEnvAgree env' ctx' ∧
      PrimEnableValid ctx'.prim env' ∧
      EnvModelT V .verified env'
  | [], ctx, ctx', limit, limit', env, env', _, hinv, hag, hnlaEnd, hcaps, hrc, hprim, hm, h => by
    have ht := Option.some.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : env = env' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc,
      FinalEnvAgree.of_caps hinv hag hnlaEnd hcaps, hprim, hm⟩
  | step :: rest, ctx, ctx', limit, limit', env, env', hwit, hinv, hag, hnlaEnd, hcaps, hrc, hprim, hm, h => by
    unfold ClaimVerify.execInterleavedFinalLoop at h
    have hwitRest : StepsAssumedWitnessedWith hashWordsFn rt st rest :=
      fun cis hm' => hwit cis (List.mem_cons_of_mem step hm')
    cases step with
    | assumed cis =>
      dsimp only at h
      cases hadv : advanceAssumedListFinal (ctx, limit, env) cis with
      | none => rw [hadv] at h; exact nomatch h
      | some st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hadv] at h
        obtain ⟨ht1, hle1, hag1, hcaps1, hrc1, henv1, _⟩ :=
          advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
        have hp1 : ctx1.prim = ctx.prim := advanceAssumedListFinal_prim hadv
        obtain ⟨addr, haddrMem, emitted, emitted', planTrie, hstep⟩ :=
          hwit cis List.mem_cons_self
        obtain ⟨hm1', hprim1'⟩ := hAsm addr emitted emitted' planTrie env cis haddrMem hstep hm
        have hm1 : EnvModelT V .verified env1 := henv1 ▸ hm1'
        have hprim1 : PrimEnableValid ctx1.prim env1 :=
          hp1.symm ▸ henv1 ▸ hprim1' ctx.prim hprim
        have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
        have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
        have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
        obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprim2, hm2⟩ :=
          execInterleavedFinalLoop_envModelT_with V hAsm rest hwitRest hinv1 hag1' hnlaEnd1
            hcaps1 hrc1 hprim1 hm1 h
        exact ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
          hcaps2, hrc2, hfa2, hprim2, hm2⟩
    | owned ds effPre =>
      dsimp only at h
      cases hchk : checkDeclsTrieFinalLoop ClaimVerify.claimKernelFuel effPre ev (ctx, limit, env) ds with
      | error _ => rw [hchk] at h; exact nomatch h
      | ok st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hchk] at h
        obtain ⟨ht1, _, _⟩ := checkDeclsTrieFinalLoop_noLateAux hinv hchk
        have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
        obtain ⟨_, _, hnlaRest⟩ := execInterleavedFinalLoop_noLateAux rest hinv1 h
        have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
        have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
        obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, _, hprim1, hm1⟩ :=
          checkDeclsTrieFinalLoop_envModelT hinv hag hnlaLim1 hcaps hrc hprim hm hchk
        have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
        obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprim2, hm2⟩ :=
          execInterleavedFinalLoop_envModelT_with V hAsm rest hwitRest hinv1 hag1' hnlaEnd1
            hcaps1 hrc1 hprim1 hm1 h
        exact ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
          hcaps2, hrc2, hfa2, hprim2, hm2⟩

/-- Parameterized compositional soundness of `ClaimVerify.runInterleaved rt hashWordsFn st`. -/
theorem runInterleaved_bundle (V : Type w) [SetTheory V]
    {hashWordsFn : Wire.ByteList → Wire.DigestWords}
    {rt : IxonWire.WRoleTable} {st : ClaimVerify.LoadedEnv}
    {res : FinalEnv .anon × Env .anon}
    (hAsm : AssumedStepsSoundWith V hashWordsFn rt st)
    (h : ClaimVerify.runInterleaved rt hashWordsFn st = some res) :
    KernelModelBundle V res.2 := by
  unfold ClaimVerify.runInterleaved at h
  dsimp only at h
  cases hplan : ClaimVerify.planInterleavedLoop rt hashWordsFn st
      (ClaimVerify.resolveEvEntries rt hashWordsFn st rt.evidence).2 .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order with
  | none => rw [hplan] at h; exact nomatch h
  | some ps =>
    obtain ⟨planned, steps⟩ := ps
    rw [hplan] at h
    dsimp only at h
    cases hexec : ClaimVerify.execInterleavedFinalLoop
        (ClaimVerify.resolveEvEntries rt hashWordsFn st rt.evidence).1
        (mkFinalEnvWithPrim (ClaimVerify.primEnableForPlan (mkFinalTrie planned) steps)
          (mkFinalTrie planned) 0, 0, Env.empty) steps with
    | none => rw [hexec] at h; exact nomatch h
    | some fin =>
      obtain ⟨ctx', limit', env'⟩ := fin
      rw [hexec] at h
      dsimp only at h
      cases hlim : Nat.beq limit' planned.length with
      | false => rw [hlim] at h; exact nomatch h
      | true =>
        rw [hlim] at h
        cases h
        have hlimEq : limit' = planned.length := (natBeq_eq_true limit' planned.length).mp hlim
        have hwit : StepsAssumedWitnessedWith hashWordsFn rt st steps :=
          planInterleavedLoop_steps_witnessed st.order .empty
            { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] planned steps
            (fun _ ha => ha) (fun _ hm => nomatch hm) hplan
        let p := ClaimVerify.primEnableForPlan (mkFinalTrie planned) steps
        have hinv : FinalTrieInv (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie :=
          mkFinalTrie_inv planned
        have hag0 : EnvAgree (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie 0 Env.empty :=
          mkFinalTrie_agree planned
        have hcaps0 : FinalCapsMatch (mkFinalEnvWithPrim p (mkFinalTrie planned) 0) Env.empty :=
          FinalCapsMatch.mkFinalEnvWithPrim (prim := p) hag0
        have hnlaEnd : NoLateAux (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie limit' :=
          NoLateAux.of_bound (fun _ _ _ hf => hlimEq ▸ mkFinalTrie_bound planned hf)
        obtain ⟨_, _, _, _, _, _, _, _, hm'⟩ := execInterleavedFinalLoop_envModelT_with V hAsm steps hwit
          hinv hag0 hnlaEnd hcaps0 RecCtorsResolved.empty (PrimEnableValid.empty p)
          EnvModelT.empty hexec
        exact kernelModelBundle_of_envModelT V hm'

/-! ### 5.1 Core Inversion Lemmas (`AssumptionTree`, `RoleTable`, `Reveal`, `Eval`) -/

/-- Whenever `loadAssumptionTreeWith S rootAddr` succeeds, `S.trees rootAddr` holds a
`0xE2`-framed, EOF-exact `AssumptionMerkleTree` whose pure BLAKE3 Merkle root equals
`rootAddr` and whose leaf list equals `leaves`. -/
theorem loadAssumptionTreeWith_sound {S : ClaimVerify.AuthStore} {rootAddr : Wire.DigestWords}
    (h : (ClaimVerify.loadAssumptionTreeWith S rootAddr).ok = true) :
    ∃ treeBytes bodyBytes tree,
      S.trees rootAddr = some treeBytes ∧
      treeBytes = .cons 226 bodyBytes ∧
      (ClaimVerify.parseATreeBodyPure Wire.wireParseFuel bodyBytes).ok = true ∧
      (ClaimVerify.parseATreeBodyPure Wire.wireParseFuel bodyBytes).rest = .nil ∧
      ClaimVerify.merkleRootBlake3Pure tree = rootAddr ∧
      tree.leaves = Wire.digestWordsListToList (ClaimVerify.loadAssumptionTreeWith S rootAddr).leaves := by
  unfold ClaimVerify.loadAssumptionTreeWith at h ⊢
  cases htree : S.trees rootAddr with
  | none => rw [htree] at h; cases h
  | some raw =>
    rw [htree] at h
    dsimp only at h ⊢
    cases raw with
    | nil => cases h
    | cons tag rest =>
      dsimp only at h ⊢
      cases htag : Nat.beq tag 226 with
      | false => rw [htag] at h; cases h
      | true =>
        rw [htag] at h
        have htagEq : tag = 226 := (natBeq_eq_true tag 226).mp htag
        subst htagEq
        dsimp only at h ⊢
        cases hpok : (ClaimVerify.parseATreeBodyPure Wire.wireParseFuel rest).ok with
        | false => rw [hpok] at h; cases h
        | true =>
          rw [hpok] at h
          dsimp only at h ⊢
          cases hprest : (ClaimVerify.parseATreeBodyPure Wire.wireParseFuel rest).rest with
          | cons _ _ => rw [hprest] at h; cases h
          | nil =>
            rw [hprest] at h
            dsimp only at h ⊢
            cases hreq : Wire.digestWordsEq (ClaimVerify.parseATreeBodyPure Wire.wireParseFuel rest).rootHash rootAddr with
            | false => rw [hreq] at h; cases h
            | true =>
              rw [hreq] at h
              obtain ⟨tree, hroot, hleaves⟩ := ClaimVerify.parseATreeBodyPure_merkle Wire.wireParseFuel rest hpok
              have hrootEq : (ClaimVerify.parseATreeBodyPure Wire.wireParseFuel rest).rootHash = rootAddr :=
                (Wire.digestWordsEq_iff _ _).mp hreq
              exact ⟨.cons 226 rest, rest, tree, rfl, rfl, hpok, hprest, hroot.trans hrootEq, hleaves⟩

/-- Whenever `loadRoleTableWith S bindingAddr = some rt`, `S.roles bindingAddr` holds
authenticated bytes (`blake3PureWords rtBytes = bindingAddr`) parsing cleanly to `rt`
with `checkWRoleTable rt = true`. -/
theorem loadRoleTableWith_sound {S : ClaimVerify.AuthStore} {bindingAddr : Wire.DigestWords}
    {rt : IxonWire.WRoleTable}
    (h : ClaimVerify.loadRoleTableWith S bindingAddr = some rt) :
    ∃ rtBytes,
      S.roles bindingAddr = some rtBytes ∧
      ClaimVerify.blake3PureWords rtBytes = bindingAddr ∧
      IxonWire.parseWRoleTableExact rtBytes = some rt ∧
      IxonWire.checkWRoleTable rt = true := by
  unfold ClaimVerify.loadRoleTableWith at h
  cases hrol : S.roles bindingAddr with
  | none => rw [hrol] at h; cases h
  | some bs =>
    rw [hrol] at h; dsimp only at h
    cases heq : Wire.digestWordsEq (ClaimVerify.blake3PureWords bs) bindingAddr with
    | false => rw [heq] at h; cases h
    | true =>
      rw [heq] at h; dsimp only at h
      cases hp : IxonWire.parseWRoleTableExact bs with
      | none => rw [hp] at h; cases h
      | some rt' =>
        rw [hp] at h; dsimp only at h
        cases hchk : IxonWire.checkWRoleTable rt' with
        | false => rw [hchk] at h; cases h
        | true =>
          rw [hchk] at h; dsimp only at h
          injection h with hrtEq; subst hrtEq
          exact ⟨bs, rfl, (Wire.digestWordsEq_iff _ _).mp heq, hp, hchk⟩

/-- Exact inversion of `checkOptExprStreamWith`: when accepted, `skipWExprFuel` succeeds,
advances to the exact skipped tail, and any masked `.some expected` digest equals
`hashWordsFn` of the exact canonical expression byte slice. -/
theorem checkOptExprStreamWith_sound {hashWordsFn : Wire.ByteList → Wire.DigestWords}
    {fuel : Nat} {optExpected : ClaimVerify.OptDigestWords} {s : Wire.ByteList}
    (h : (ClaimVerify.checkOptExprStreamWith hashWordsFn fuel optExpected s).ok = true) :
    (IxonWire.skipWExprFuel fuel s).ok = true ∧
    (ClaimVerify.checkOptExprStreamWith hashWordsFn fuel optExpected s).rest =
      (IxonWire.skipWExprFuel fuel s).rest ∧
    ∀ expected, optExpected = .some expected →
      let pSlice := Wire.parseBytesN (IxonWire.skipWExprFuel fuel s).nBytes s
      pSlice.ok = true ∧ hashWordsFn pSlice.bytes = expected := by
  unfold ClaimVerify.checkOptExprStreamWith at h ⊢
  dsimp only at h ⊢
  cases hsk : (IxonWire.skipWExprFuel fuel s).ok with
  | false => rw [hsk] at h; cases h
  | true =>
    rw [hsk] at h
    dsimp only at h ⊢
    cases optExpected with
    | none =>
      refine ⟨rfl, rfl, fun _ hc => nomatch hc⟩
    | some expected =>
      dsimp only at h ⊢
      cases hcond : ((Wire.parseBytesN (IxonWire.skipWExprFuel fuel s).nBytes s).ok &&
          Wire.digestWordsEq (hashWordsFn (Wire.parseBytesN (IxonWire.skipWExprFuel fuel s).nBytes s).bytes) expected) with
      | false => rw [hcond] at h; cases h
      | true =>
        rw [hcond] at h
        simp only [Bool.and_eq_true] at hcond
        refine ⟨rfl, rfl, fun exp' hexp => ?_⟩
        cases hexp
        exact ⟨hcond.1, (Wire.digestWordsEq_iff _ _).mp hcond.2⟩

private theorem verifyRevealTail_inv {hashWordsFn : Wire.ByteList → Wire.DigestWords}
    {pInfo : Wire.SkipRes} {hasBinders : Bool} {bindersAddr : Wire.DigestWords}
    (h : (if !pInfo.ok then false else
      match IxonWire.skipConstTailForReveal Wire.wireParseFuel pInfo.rest with
      | none => false
      | some bindersSlice =>
        if hasBinders then Wire.digestWordsEq (hashWordsFn bindersSlice) bindersAddr else true) = true) :
    ∃ tailRest bindersSlice,
      IxonWire.skipConstTailForReveal Wire.wireParseFuel tailRest = some bindersSlice ∧
      (hasBinders = true → hashWordsFn bindersSlice = bindersAddr) := by
  cases hpOk : pInfo.ok with
  | false => rw [hpOk] at h; simp at h
  | true =>
    rw [hpOk] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases htail : IxonWire.skipConstTailForReveal Wire.wireParseFuel pInfo.rest with
    | none => rw [htail] at h; cases h
    | some bindersSlice =>
      rw [htail] at h; dsimp only at h
      refine ⟨pInfo.rest, bindersSlice, htail, fun hb => ?_⟩
      rw [hb] at h
      simp only [↓reduceIte] at h
      exact (Wire.digestWordsEq_iff _ _).mp h

/-- Exact inversion of `verifyRevealStreamWith`: unpacks canonical TagN(4) header framing,
exact tail/binder-section framing to EOF, and `blake3PureWords bindersSlice = bindersAddr`
whenever `hasBinders = true`. -/
theorem verifyRevealStreamWith_framing {hashWordsFn : Wire.ByteList → Wire.DigestWords}
    {cBytes : Wire.ByteList} {info : ClaimVerify.RevealInfo}
    {hasBinders : Bool} {bindersAddr : Wire.DigestWords}
    (h : ClaimVerify.verifyRevealStreamWith hashWordsFn cBytes info hasBinders bindersAddr = true) :
    (Wire.parseTagN4 cBytes).ok = true ∧
    (Wire.parseTagN4 cBytes).hi32 = 0 ∧
    ∃ tailRest bindersSlice,
      IxonWire.skipConstTailForReveal Wire.wireParseFuel tailRest = some bindersSlice ∧
      (hasBinders = true → hashWordsFn bindersSlice = bindersAddr) := by
  unfold ClaimVerify.verifyRevealStreamWith at h
  dsimp only at h
  cases ht : ((Wire.parseTagN4 cBytes).ok && Nat.beq (Wire.parseTagN4 cBytes).hi32 0) with
  | false => rw [ht] at h; simp at h
  | true =>
    rw [ht] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at ht
    have hhi : (Wire.parseTagN4 cBytes).hi32 = 0 := (natBeq_eq_true _ _).mp ht.2
    exact ⟨ht.1, hhi, verifyRevealTail_inv h⟩

theorem checkOptNatEq_sound {real : Nat} {opt : ClaimVerify.OptNat}
    (h : ClaimVerify.checkOptNatEq real opt = true) :
    ∀ c, opt = .some c → real = c := by
  intro c hc; subst hc
  exact (natBeq_eq_true real c).mp h

theorem checkOptBoolEq_sound {real : Bool} {opt : ClaimVerify.OptBool}
    (h : ClaimVerify.checkOptBoolEq real opt = true) :
    ∀ c, opt = .some c → real = c := by
  intro c hc; subst hc
  cases real <;> cases c <;> revert h <;> decide

theorem checkOptDefKindEq_sound {real : IxonWire.WDefKind} {opt : ClaimVerify.OptDefKind}
    (h : ClaimVerify.checkOptDefKindEq real opt = true) :
    ∀ c, opt = .some c → real = c := by
  intro c hc; subst hc
  cases real <;> cases c <;> revert h <;> decide

theorem checkOptDefSafetyEq_sound {real : IxonWire.WDefSafety} {opt : ClaimVerify.OptDefSafety}
    (h : ClaimVerify.checkOptDefSafetyEq real opt = true) :
    ∀ c, opt = .some c → real = c := by
  intro c hc; subst hc
  cases real <;> cases c <;> revert h <;> decide

theorem checkOptAddrEq_sound {real : Wire.DigestWords} {opt : ClaimVerify.OptDigestWords}
    (h : ClaimVerify.checkOptAddrEq real opt = true) :
    ∀ c, opt = .some c → real = c := by
  intro c hc; subst hc
  exact (Wire.digestWordsEq_iff real c).mp h

private theorem if_not_fail_ok_inv {b : Bool} {s : Wire.ByteList} {r : Wire.SkipRes}
    (h : (if !b then ({ ok := false, rest := s } : Wire.SkipRes) else r).ok = true) :
    b = true ∧ r.ok = true := by
  cases b with
  | false => simp at h
  | true => simp at h; exact ⟨rfl, h⟩

/-- Exact per-field unmasking & masked-expression-digest soundness for `checkRevealDefStreamWith`:
every unmasked header field (`kind`, `safety`, `asserts`, `lvls`) equals the parsed stream field,
and every masked `.some addr` expression field (`typ`, `val`) matches `hashWordsFn` of the exact
canonical expression byte slice. -/
theorem checkRevealDefStreamWith_sound {hashWordsFn : Wire.ByteList → Wire.DigestWords}
    {fuel : Nat} {optK : ClaimVerify.OptDefKind} {optS : ClaimVerify.OptDefSafety}
    {optL : ClaimVerify.OptNat} {optT optV : ClaimVerify.OptDigestWords}
    {optA : ClaimVerify.OptNat} {s : Wire.ByteList}
    (h : (ClaimVerify.checkRevealDefStreamWith hashWordsFn fuel optK optS optL optT optV optA s).ok = true) :
    let pFlags := Wire.parseU8 s
    let sp4 := Wire.splitTag4 pFlags.val
    let spQ := Wire.splitQuad sp4.r
    let kind : IxonWire.WDefKind := match spQ.q with | 0 => .defn | 1 => .opaq | _ => .thm
    let safety : IxonWire.WDefSafety := match spQ.r with | .q0 => .unsaf | .q1 => .safe | _ => .part
    let pLvls := IxonWire.parseTagN0Small pFlags.rest
    let skT := IxonWire.skipWExprFuel fuel pLvls.rest
    let skV := IxonWire.skipWExprFuel fuel skT.rest
    pFlags.ok = true ∧ pLvls.ok = true ∧
    (∀ k, optK = .some k → kind = k) ∧
    (∀ sf, optS = .some sf → safety = sf) ∧
    (∀ a, optA = .some a → sp4.q = a) ∧
    (∀ l, optL = .some l → pLvls.val = l) ∧
    skT.ok = true ∧
    (∀ tAddr, optT = .some tAddr →
      (Wire.parseBytesN skT.nBytes pLvls.rest).ok = true ∧
      hashWordsFn (Wire.parseBytesN skT.nBytes pLvls.rest).bytes = tAddr) ∧
    skV.ok = true ∧
    (∀ vAddr, optV = .some vAddr →
      (Wire.parseBytesN skV.nBytes skT.rest).ok = true ∧
      hashWordsFn (Wire.parseBytesN skV.nBytes skT.rest).bytes = vAddr) := by
  unfold ClaimVerify.checkRevealDefStreamWith at h
  dsimp only at h
  obtain ⟨hf, h⟩ := if_not_fail_ok_inv h
  obtain ⟨_, h⟩ := if_not_fail_ok_inv h
  obtain ⟨hhdr, h⟩ := if_not_fail_ok_inv h
  obtain ⟨hlv, h⟩ := if_not_fail_ok_inv h
  obtain ⟨ht, h⟩ := if_not_fail_ok_inv h
  simp only [Bool.and_eq_true] at hhdr hlv
  obtain ⟨hskT, hrestT, hhashT⟩ := checkOptExprStreamWith_sound ht
  rw [hrestT] at h
  obtain ⟨hskV, _, hhashV⟩ := checkOptExprStreamWith_sound h
  exact ⟨hf, hlv.1,
    checkOptDefKindEq_sound hhdr.1.1,
    checkOptDefSafetyEq_sound hhdr.1.2,
    checkOptNatEq_sound hhdr.2,
    checkOptNatEq_sound hlv.2,
    hskT, hhashT, hskV, hhashV⟩

/-- Exact inversion of `checkEvalEnvPair ctx inKey outKey = 1`: witnesses input & output
definitions with matching universe-parameter arities and erased types, plus normal-form
reduction `evalNfFuel ctx claimKernelFuel 0 vIn = some nf` equal to `vOut` modulo binder metadata. -/
def EvalNormalFormEquiv (ctx : FinalEnv .anon) (inKey outKey : Key .anon) : Prop :=
  ∃ cvIn vIn cvOut vOut nf,
    ClaimVerify.evalInputConst? (finalFind? ctx.trie inKey) = some (cvIn, vIn) ∧
    ClaimVerify.evalOutputConst? (finalFind? ctx.trie outKey) = some (cvOut, vOut) ∧
    cvIn.levelParams.length = cvOut.levelParams.length ∧
    exprErasePwEqFO cvIn.type cvOut.type = true ∧
    ClaimVerify.evalNfFuel ctx ClaimVerify.claimKernelFuel 0 vIn = some nf ∧
    exprErasePwEqFO nf vOut = true

theorem checkEvalEnvPair_sound {ctx : FinalEnv .anon} {inKey outKey : Key .anon}
    (h : ClaimVerify.checkEvalEnvPair ctx inKey outKey = 1) :
    EvalNormalFormEquiv ctx inKey outKey := by
  unfold ClaimVerify.checkEvalEnvPair at h
  cases hin : ClaimVerify.evalInputConst? (finalFind? ctx.trie inKey) with
  | none => rw [hin] at h; exact absurd_zero_eq_one h
  | some pIn =>
    rw [hin] at h; dsimp only at h
    cases hout : ClaimVerify.evalOutputConst? (finalFind? ctx.trie outKey) with
    | none => rw [hout] at h; exact absurd_zero_eq_one h
    | some pOut =>
      rw [hout] at h; dsimp only at h
      cases hlv : Nat.beq pIn.1.levelParams.length pOut.1.levelParams.length with
      | false => rw [hlv] at h; exact absurd_zero_eq_one h
      | true =>
        rw [hlv] at h; dsimp only at h
        cases hty : exprErasePwEqFO pIn.1.type pOut.1.type with
        | false => rw [hty] at h; exact absurd_zero_eq_one h
        | true =>
          rw [hty] at h; dsimp only at h
          cases hnf : ClaimVerify.evalNfFuel ctx ClaimVerify.claimKernelFuel 0 pIn.2 with
          | none => rw [hnf] at h; exact absurd_zero_eq_one h
          | some nf =>
            rw [hnf] at h; dsimp only at h
            cases heq : exprErasePwEqFO nf pOut.2 with
            | false => rw [heq] at h; exact absurd_zero_eq_one h
            | true =>
              exact ⟨pIn.1, pIn.2, pOut.1, pOut.2, nf, hin, hout,
                (natBeq_eq_true _ _).mp hlv, hty, hnf, heq⟩

/-! ### 5.2 Per-Kind Digest-Bound Semantic Obligations & Soundness Theorems (All 6 Kinds) -/

/-- **Variant 7 (`Contains`) semantic obligation**: `validator = 0`, EOF-exact
`parseAddrWords` for `(treeAddr, targetAddr)`, authenticated `S.trees treeAddr`,
pure BLAKE3 Merkle root `merkleRootBlake3Pure tree = treeAddr`, and `targetAddr ∈ tree.leaves`. -/
def ContainsSemanticObligation (S : ClaimVerify.AuthStore)
    (validator : Nat) (payload : Wire.ByteList) : Prop :=
  let pTree := Wire.parseAddrWords payload
  let pTarget := Wire.parseAddrWords pTree.rest
  validator = 0 ∧
  pTree.ok = true ∧
  pTarget.ok = true ∧
  pTarget.rest = .nil ∧
  ∃ treeBytes bodyBytes tree,
    S.trees pTree.addr = some treeBytes ∧
    treeBytes = .cons 226 bodyBytes ∧
    (ClaimVerify.parseATreeBodyPure Wire.wireParseFuel bodyBytes).ok = true ∧
    (ClaimVerify.parseATreeBodyPure Wire.wireParseFuel bodyBytes).rest = .nil ∧
    ClaimVerify.merkleRootBlake3Pure tree = pTree.addr ∧
    pTarget.addr ∈ tree.leaves

/-- **Variant 7 (`Contains`) soundness theorem (`verifyContains_sound`)**. -/
theorem verifyContains_sound {S : ClaimVerify.AuthStore}
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyContainsWith S validator payload = 1) :
    ContainsSemanticObligation S validator payload := by
  unfold ClaimVerify.verifyContainsWith at h
  cases hv : Nat.beq validator 0 with
  | false => rw [hv] at h; exact absurd_zero_eq_one h
  | true =>
    rw [hv] at h
    have hv0 : validator = 0 := (natBeq_eq_true validator 0).mp hv
    dsimp only at h
    cases ht : (Wire.parseAddrWords payload).ok with
    | false => rw [ht] at h; exact absurd_zero_eq_one h
    | true =>
      rw [ht] at h; dsimp only at h
      cases htg : (Wire.parseAddrWords (Wire.parseAddrWords payload).rest).ok with
      | false => rw [htg] at h; exact absurd_zero_eq_one h
      | true =>
        rw [htg] at h; dsimp only at h
        cases hrest : (Wire.parseAddrWords (Wire.parseAddrWords payload).rest).rest with
        | cons _ _ => rw [hrest] at h; exact absurd_zero_eq_one h
        | nil =>
          rw [hrest] at h; dsimp only at h
          cases hload : (ClaimVerify.loadAssumptionTreeWith S (Wire.parseAddrWords payload).addr).ok with
          | false => rw [hload] at h; exact absurd_zero_eq_one h
          | true =>
            rw [hload] at h; dsimp only at h
            cases hmem : Wire.digestWordsInList
                (Wire.parseAddrWords (Wire.parseAddrWords payload).rest).addr
                (ClaimVerify.loadAssumptionTreeWith S (Wire.parseAddrWords payload).addr).leaves with
            | false => rw [hmem] at h; exact absurd_zero_eq_one h
            | true =>
              obtain ⟨treeBytes, bodyBytes, tree, hs, hcons, hpok, hprest, hroot, hleaves⟩ :=
                loadAssumptionTreeWith_sound hload
              have hIn : (Wire.parseAddrWords (Wire.parseAddrWords payload).rest).addr ∈ tree.leaves := by
                rw [hleaves]
                exact (Wire.digestWordsInList_iff _ _).mp hmem
              exact ⟨hv0, ht, htg, hrest, treeBytes, bodyBytes, tree, hs, hcons, hpok, hprest, hroot, hIn⟩

/-- **Variant 6 (`Reveal`) semantic obligation**: `validator = 0`, EOF-exact
`(commAddr, revealInfo, optBindersAddr)` decoding, authenticated `S.consts commAddr = some constBytes`
with `blake3PureWords constBytes = commAddr`, canonical TagN(4) & tail/binder framing to EOF,
exact match of all unmasked fields and masked `expr_addr` slices under `blake3PureWords`
(`verifyRevealStreamWith`), and `optBindersAddr = blake3PureWords bindersSlice` when present. -/
def RevealSemanticObligation (S : ClaimVerify.AuthStore)
    (validator : Nat) (payload : Wire.ByteList) : Prop :=
  let pComm := Wire.parseAddrWords payload
  let pInfo := ClaimVerify.parseRevealInfo pComm.rest
  let pBind := Wire.parseOptAddrWords pInfo.rest
  validator = 0 ∧
  pComm.ok = true ∧
  pInfo.ok = true ∧
  pBind.ok = true ∧
  pBind.rest = .nil ∧
  ∃ constBytes tailRest bindersSlice,
    S.consts pComm.addr = some constBytes ∧
    ClaimVerify.blake3PureWords constBytes = pComm.addr ∧
    (Wire.parseTagN4 constBytes).ok = true ∧
    (Wire.parseTagN4 constBytes).hi32 = 0 ∧
    ClaimVerify.verifyRevealStreamWith ClaimVerify.blake3PureWords constBytes
      pInfo.val pBind.hasAddr pBind.addr = true ∧
    IxonWire.skipConstTailForReveal Wire.wireParseFuel tailRest = some bindersSlice ∧
    (pBind.hasAddr = true → ClaimVerify.blake3PureWords bindersSlice = pBind.addr)

/-- **Variant 6 (`Reveal`) soundness theorem (`verifyReveal_sound`)**. -/
theorem verifyReveal_sound {S : ClaimVerify.AuthStore}
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyRevealWith S validator payload = 1) :
    RevealSemanticObligation S validator payload := by
  unfold ClaimVerify.verifyRevealWith at h
  cases hv : Nat.beq validator 0 with
  | false => rw [hv] at h; exact absurd_zero_eq_one h
  | true =>
    rw [hv] at h
    have hv0 : validator = 0 := (natBeq_eq_true validator 0).mp hv
    dsimp only at h
    cases hc : (Wire.parseAddrWords payload).ok with
    | false => rw [hc] at h; exact absurd_zero_eq_one h
    | true =>
      rw [hc] at h; dsimp only at h
      cases hi : (ClaimVerify.parseRevealInfo (Wire.parseAddrWords payload).rest).ok with
      | false => rw [hi] at h; exact absurd_zero_eq_one h
      | true =>
        rw [hi] at h; dsimp only at h
        cases hb : (Wire.parseOptAddrWords (ClaimVerify.parseRevealInfo (Wire.parseAddrWords payload).rest).rest).ok with
        | false => rw [hb] at h; exact absurd_zero_eq_one h
        | true =>
          rw [hb] at h; dsimp only at h
          cases hrest : (Wire.parseOptAddrWords (ClaimVerify.parseRevealInfo (Wire.parseAddrWords payload).rest).rest).rest with
          | cons _ _ => rw [hrest] at h; exact absurd_zero_eq_one h
          | nil =>
            rw [hrest] at h; dsimp only at h
            cases hconst : S.consts (Wire.parseAddrWords payload).addr with
            | none => rw [hconst] at h; exact absurd_zero_eq_one h
            | some cBytes =>
              rw [hconst] at h; dsimp only at h
              cases hdig : Wire.digestWordsEq (ClaimVerify.blake3PureWords cBytes) (Wire.parseAddrWords payload).addr with
              | false => rw [hdig] at h; exact absurd_zero_eq_one h
              | true =>
                rw [hdig] at h; dsimp only at h
                cases hrev : ClaimVerify.verifyRevealStreamWith ClaimVerify.blake3PureWords cBytes
                    (ClaimVerify.parseRevealInfo (Wire.parseAddrWords payload).rest).val
                    (Wire.parseOptAddrWords (ClaimVerify.parseRevealInfo (Wire.parseAddrWords payload).rest).rest).hasAddr
                    (Wire.parseOptAddrWords (ClaimVerify.parseRevealInfo (Wire.parseAddrWords payload).rest).rest).addr with
                | false => rw [hrev] at h; exact absurd_zero_eq_one h
                | true =>
                  obtain ⟨htok, hthi, tailRest, bindersSlice, htail, hbindHash⟩ :=
                    verifyRevealStreamWith_framing hrev
                  exact ⟨hv0, hc, hi, hb, hrest, cBytes, tailRest, bindersSlice,
                    hconst, (Wire.digestWordsEq_iff _ _).mp hdig, htok, hthi, hrev, htail, hbindHash⟩

/-- **Variant 4 (`Check`) digest-bound semantic obligation**: pins `bindingAddr`, `axiomsAddr`,
`targetAddr`, `asmAddr` parsed from `payload` to authenticated `S.roles`/`S.trees`, the
transitively collected `LoadedEnv` rooted at `targetAddr`, and the verified `IxCK` environment
`env` with `KernelModelBundle V env` (unconditional when `optAsm = none`, compositional under
`AssumedStepsSoundWith` when `optAsm = some`). -/
def CheckSemanticObligation (V : Type w) [SetTheory V]
    (S : ClaimVerify.AuthStore) (validator : Nat) (payload : Wire.ByteList) : Prop :=
  let pCtx := ClaimVerify.parseClaimContext payload
  let pTarget := Wire.parseAddrWords pCtx.rest
  let pAsm := Wire.parseOptAddrWords pTarget.rest
  ClaimVerify.isCheckValidator validator = true ∧
  pCtx.ok = true ∧
  pTarget.ok = true ∧
  pAsm.ok = true ∧
  ClaimVerify.checkTrailingRest validator pAsm.rest = true ∧
  (pCtx.hasAxioms = true →
    ∃ axBytes axBody axTree,
      S.trees pCtx.axiomsAddr = some axBytes ∧
      axBytes = .cons 226 axBody ∧
      ClaimVerify.merkleRootBlake3Pure axTree = pCtx.axiomsAddr) ∧
  ∃ rtBytes rt asmLeaves ownedSet st0 st ctx env,
    S.roles pCtx.bindingAddr = some rtBytes ∧
    ClaimVerify.blake3PureWords rtBytes = pCtx.bindingAddr ∧
    IxonWire.parseWRoleTableExact rtBytes = some rt ∧
    IxonWire.checkWRoleTable rt = true ∧
    ClaimVerify.addrIsInertRole rt pTarget.addr = false ∧
    (pAsm.hasAddr = true →
      ∃ asmBytes asmBody asmTree,
        S.trees pAsm.addr = some asmBytes ∧
        asmBytes = .cons 226 asmBody ∧
        ClaimVerify.merkleRootBlake3Pure asmTree = pAsm.addr ∧
        asmTree.leaves = Wire.digestWordsListToList asmLeaves) ∧
    (pAsm.hasAddr = false → asmLeaves = .nil) ∧
    IxonWire.addrSetContains (IxonWire.addrSetOfDigestWordsList .empty asmLeaves) pTarget.addr = false ∧
    ClaimVerify.collectWithFuel S rt pAsm.hasAddr false
      (IxonWire.addrSetOfDigestWordsList .empty asmLeaves) ownedSet
      ClaimVerify.claimWalkFuel [.enter pTarget.addr false] .empty st0 = some st ∧
    IxonWire.addrSetContains st.assumedSet pTarget.addr = false ∧
    (pAsm.hasAddr = false →
      ∃ ds ev preOk,
        ClaimVerify.buildDeclsFromLoaded rt ClaimVerify.blake3PureWords st = some (ds, ev, preOk) ∧
        ClaimVerify.runCertifiedKernelTrie preOk ev ds = some (ctx, env) ∧
        KernelModelBundle V env) ∧
    (pAsm.hasAddr = true →
      ClaimVerify.runInterleaved rt ClaimVerify.blake3PureWords st = some (ctx, env) ∧
      (AssumedStepsSoundWith V ClaimVerify.blake3PureWords rt st → KernelModelBundle V env))

/-- **Variant 4 (`Check`) digest-bound soundness theorem (`verifyCheckWith_sound`)**. -/
theorem verifyCheckWith_sound (V : Type w) [SetTheory V]
    {S : ClaimVerify.AuthStore} {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyCheckWith S validator payload = 1) :
    CheckSemanticObligation V S validator payload := by
  unfold ClaimVerify.verifyCheckWith ClaimVerify.prepareCheckWith at h
  cases hval : ClaimVerify.isCheckValidator validator with
  | false => rw [hval] at h; exact absurd_zero_eq_one h
  | true =>
    rw [hval] at h; dsimp only at h
    cases hctx : (ClaimVerify.parseClaimContext payload).ok with
    | false => rw [hctx] at h; exact absurd_zero_eq_one h
    | true =>
      rw [hctx] at h; dsimp only at h
      cases htgt : (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).ok with
      | false => rw [htgt] at h; exact absurd_zero_eq_one h
      | true =>
        rw [htgt] at h; dsimp only at h
        cases hasm : (Wire.parseOptAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).ok with
        | false => rw [hasm] at h; exact absurd_zero_eq_one h
        | true =>
          rw [hasm] at h; dsimp only at h
          cases htr : ClaimVerify.checkTrailingRest validator
              (Wire.parseOptAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).rest with
          | false => rw [htr] at h; exact absurd_zero_eq_one h
          | true =>
            rw [htr] at h; dsimp only at h
            cases hax : ClaimVerify.axiomsTreeOkWith S
                (ClaimVerify.parseClaimContext payload).hasAxioms
                (ClaimVerify.parseClaimContext payload).axiomsAddr with
            | false => rw [hax] at h; exact absurd_zero_eq_one h
            | true =>
              rw [hax] at h; dsimp only at h
              have haxSound : (ClaimVerify.parseClaimContext payload).hasAxioms = true →
                  ∃ axBytes axBody axTree,
                    S.trees (ClaimVerify.parseClaimContext payload).axiomsAddr = some axBytes ∧
                    axBytes = .cons 226 axBody ∧
                    ClaimVerify.merkleRootBlake3Pure axTree = (ClaimVerify.parseClaimContext payload).axiomsAddr := by
                intro hha
                unfold ClaimVerify.axiomsTreeOkWith at hax
                rw [hha] at hax
                obtain ⟨tb, bb, tr, hs, hc, _, _, hr, _⟩ := loadAssumptionTreeWith_sound hax
                exact ⟨tb, bb, tr, hs, hc, hr⟩
              cases hrt : ClaimVerify.loadRoleTableWith S (ClaimVerify.parseClaimContext payload).bindingAddr with
              | none => rw [hrt] at h; exact absurd_zero_eq_one h
              | some rt =>
                rw [hrt] at h; dsimp only at h
                obtain ⟨rtBytes, hrtS, hrtHash, hrtParse, hrtChk⟩ := loadRoleTableWith_sound hrt
                cases hinert : ClaimVerify.addrIsInertRole rt (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr with
                | true => rw [hinert] at h; exact absurd_zero_eq_one h
                | false =>
                  rw [hinert] at h; dsimp only at h
                  cases hhasAsm : (Wire.parseOptAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).hasAddr with
                  | false =>
                    rw [hhasAsm] at h; dsimp only at h
                    cases hinAsm : IxonWire.addrSetContains (IxonWire.addrSetOfDigestWordsList .empty .nil)
                        (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr with
                    | true => rw [hinAsm] at h; exact absurd_zero_eq_one h
                    | false =>
                      rw [hinAsm] at h; dsimp only at h
                      cases hcol : ClaimVerify.collectWithFuel S rt false false
                          (IxonWire.addrSetOfDigestWordsList .empty .nil) .empty ClaimVerify.claimWalkFuel
                          [.enter (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr false]
                          .empty default with
                      | none => rw [hcol] at h; exact absurd_zero_eq_one h
                      | some st =>
                        rw [hcol] at h; dsimp only at h
                        cases hstAsm : IxonWire.addrSetContains st.assumedSet
                            (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr with
                        | true => rw [hstAsm] at h; exact absurd_zero_eq_one h
                        | false =>
                          rw [hstAsm] at h; dsimp only at h
                          cases hbd : ClaimVerify.buildDeclsFromLoaded rt ClaimVerify.blake3PureWords st with
                          | none => rw [hbd] at h; exact absurd_zero_eq_one h
                          | some dse =>
                            obtain ⟨ds, ev, preOk⟩ := dse
                            rw [hbd] at h; dsimp only at h
                            cases hrun : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
                            | none => rw [hrun] at h; exact absurd_zero_eq_one h
                            | some res =>
                              obtain ⟨ctx, env⟩ := res
                              refine ⟨hval, hctx, htgt, hasm, htr, haxSound,
                                rtBytes, rt, .nil, .empty, default, st, ctx, env,
                                hrtS, hrtHash, hrtParse, hrtChk, hinert,
                                (fun hc => by rw [hhasAsm] at hc; cases hc),
                                fun _ => rfl, hinAsm, ?_, hstAsm, ?_,
                                (fun hc => by rw [hhasAsm] at hc; cases hc)⟩
                              · rw [hhasAsm]; exact hcol
                              · intro _
                                exact ⟨ds, ev, preOk, hbd, hrun, runCertifiedKernelTrie_bundle V hrun⟩
                  | true =>
                    rw [hhasAsm] at h; dsimp only at h
                    cases hasmLoad : (ClaimVerify.loadAssumptionTreeWith S
                        (Wire.parseOptAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).addr).ok with
                    | false => rw [hasmLoad] at h; exact absurd_zero_eq_one h
                    | true =>
                      rw [hasmLoad] at h; dsimp only at h
                      set asmLeaves := (ClaimVerify.loadAssumptionTreeWith S
                        (Wire.parseOptAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).addr).leaves
                      cases hinAsm : IxonWire.addrSetContains (IxonWire.addrSetOfDigestWordsList .empty asmLeaves)
                          (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr with
                      | true => rw [hinAsm] at h; exact absurd_zero_eq_one h
                      | false =>
                        rw [hinAsm] at h; dsimp only at h
                        cases hprep : ClaimVerify.collectOwnedSetWithFuel S rt
                            (IxonWire.addrSetOfDigestWordsList .empty asmLeaves) ClaimVerify.claimWalkFuel
                            [(Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr]
                            .empty default with
                        | none => rw [hprep] at h; exact absurd_zero_eq_one h
                        | some pOwn =>
                          obtain ⟨ownedSet, st0⟩ := pOwn
                          rw [hprep] at h; dsimp only at h
                          cases hcol : ClaimVerify.collectWithFuel S rt true false
                              (IxonWire.addrSetOfDigestWordsList .empty asmLeaves) ownedSet ClaimVerify.claimWalkFuel
                              [.enter (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr false]
                              .empty st0 with
                          | none => rw [hcol] at h; exact absurd_zero_eq_one h
                          | some st =>
                            rw [hcol] at h; dsimp only at h
                            cases hstAsm : IxonWire.addrSetContains st.assumedSet
                                (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr with
                            | true => rw [hstAsm] at h; exact absurd_zero_eq_one h
                            | false =>
                              rw [hstAsm] at h; dsimp only at h
                              cases hrun : ClaimVerify.runInterleaved rt ClaimVerify.blake3PureWords st with
                              | none => rw [hrun] at h; exact absurd_zero_eq_one h
                              | some res =>
                                obtain ⟨ctx, env⟩ := res
                                obtain ⟨asmBytes, asmBody, asmTree, hAS, hAC, _, _, hAR, hAL⟩ :=
                                  loadAssumptionTreeWith_sound hasmLoad
                                refine ⟨hval, hctx, htgt, hasm, htr, haxSound,
                                  rtBytes, rt, asmLeaves, ownedSet, st0, st, ctx, env,
                                  hrtS, hrtHash, hrtParse, hrtChk, hinert,
                                  fun _ => ⟨asmBytes, asmBody, asmTree, hAS, hAC, hAR, hAL⟩,
                                  (fun hc => by rw [hhasAsm] at hc; cases hc),
                                  hinAsm, ?_, hstAsm,
                                  (fun hc => by rw [hhasAsm] at hc; cases hc),
                                  fun _ => ⟨hrun, fun hA => runInterleaved_bundle V hA hrun⟩⟩
                                rw [hhasAsm]; exact hcol

/-- **Variant 5 (`CheckEnv`) digest-bound semantic obligation**: pins `bindingAddr`, `axiomsAddr`,
non-empty authenticated owned Merkle tree `rootAddr`, optional disjoint `asmAddr` tree, the
strictly-contained collected `LoadedEnv`, and verified `env` with `KernelModelBundle V env`. -/
def CheckEnvSemanticObligation (V : Type w) [SetTheory V]
    (S : ClaimVerify.AuthStore) (validator : Nat) (payload : Wire.ByteList) : Prop :=
  let pCtx := ClaimVerify.parseClaimContext payload
  let pRoot := Wire.parseAddrWords pCtx.rest
  let pAsm := Wire.parseOptAddrWords pRoot.rest
  ClaimVerify.isCheckValidator validator = true ∧
  pCtx.ok = true ∧
  pRoot.ok = true ∧
  pAsm.ok = true ∧
  ClaimVerify.checkTrailingRest validator pAsm.rest = true ∧
  (pCtx.hasAxioms = true →
    ∃ axBytes axBody axTree,
      S.trees pCtx.axiomsAddr = some axBytes ∧
      axBytes = .cons 226 axBody ∧
      ClaimVerify.merkleRootBlake3Pure axTree = pCtx.axiomsAddr) ∧
  ∃ rtBytes rt ownBytes ownBody ownTree ownedLeaves asmLeaves st ctx env,
    S.roles pCtx.bindingAddr = some rtBytes ∧
    ClaimVerify.blake3PureWords rtBytes = pCtx.bindingAddr ∧
    IxonWire.parseWRoleTableExact rtBytes = some rt ∧
    IxonWire.checkWRoleTable rt = true ∧
    S.trees pRoot.addr = some ownBytes ∧
    ownBytes = .cons 226 ownBody ∧
    ClaimVerify.merkleRootBlake3Pure ownTree = pRoot.addr ∧
    ownTree.leaves = Wire.digestWordsListToList ownedLeaves ∧
    ownTree.leaves ≠ [] ∧
    ClaimVerify.anyAddrIsInertRole rt ownTree.leaves = false ∧
    (pAsm.hasAddr = true →
      ∃ asmBytes asmBody asmTree,
        S.trees pAsm.addr = some asmBytes ∧
        asmBytes = .cons 226 asmBody ∧
        ClaimVerify.merkleRootBlake3Pure asmTree = pAsm.addr ∧
        asmTree.leaves = Wire.digestWordsListToList asmLeaves) ∧
    (pAsm.hasAddr = false → asmLeaves = .nil) ∧
    ClaimVerify.anyDigestInSet (IxonWire.addrSetOfDigestWordsList .empty asmLeaves) ownTree.leaves = false ∧
    ClaimVerify.collectWithFuel S rt pAsm.hasAddr pAsm.hasAddr
      (IxonWire.addrSetOfDigestWordsList .empty asmLeaves)
      (IxonWire.addrSetOfDigestWordsList .empty ownedLeaves)
      ClaimVerify.claimWalkFuel (ClaimVerify.mkWorkItems pAsm.hasAddr ownTree.leaves) .empty default = some st ∧
    ClaimVerify.anyDigestInSet st.assumedSet ownTree.leaves = false ∧
    (pAsm.hasAddr = false →
      ∃ ds ev preOk,
        ClaimVerify.buildDeclsFromLoaded rt ClaimVerify.blake3PureWords st = some (ds, ev, preOk) ∧
        ClaimVerify.runCertifiedKernelTrie preOk ev ds = some (ctx, env) ∧
        KernelModelBundle V env) ∧
    (pAsm.hasAddr = true →
      ClaimVerify.runInterleaved rt ClaimVerify.blake3PureWords st = some (ctx, env) ∧
      (AssumedStepsSoundWith V ClaimVerify.blake3PureWords rt st → KernelModelBundle V env))

/-- **Variant 5 (`CheckEnv`) digest-bound soundness theorem (`verifyCheckEnvWith_sound`)**. -/
theorem verifyCheckEnvWith_sound (V : Type w) [SetTheory V]
    {S : ClaimVerify.AuthStore} {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyCheckEnvWith S validator payload = 1) :
    CheckEnvSemanticObligation V S validator payload := by
  unfold ClaimVerify.verifyCheckEnvWith ClaimVerify.prepareCheckEnvWith at h
  cases hval : ClaimVerify.isCheckValidator validator with
  | false => rw [hval] at h; exact absurd_zero_eq_one h
  | true =>
    rw [hval] at h; dsimp only at h
    cases hctx : (ClaimVerify.parseClaimContext payload).ok with
    | false => rw [hctx] at h; exact absurd_zero_eq_one h
    | true =>
      rw [hctx] at h; dsimp only at h
      cases hroot : (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).ok with
      | false => rw [hroot] at h; exact absurd_zero_eq_one h
      | true =>
        rw [hroot] at h; dsimp only at h
        cases hasm : (Wire.parseOptAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).ok with
        | false => rw [hasm] at h; exact absurd_zero_eq_one h
        | true =>
          rw [hasm] at h; dsimp only at h
          cases htr : ClaimVerify.checkTrailingRest validator
              (Wire.parseOptAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).rest with
          | false => rw [htr] at h; exact absurd_zero_eq_one h
          | true =>
            rw [htr] at h; dsimp only at h
            cases hax : ClaimVerify.axiomsTreeOkWith S
                (ClaimVerify.parseClaimContext payload).hasAxioms
                (ClaimVerify.parseClaimContext payload).axiomsAddr with
            | false => rw [hax] at h; exact absurd_zero_eq_one h
            | true =>
              rw [hax] at h; dsimp only at h
              have haxSound : (ClaimVerify.parseClaimContext payload).hasAxioms = true →
                  ∃ axBytes axBody axTree,
                    S.trees (ClaimVerify.parseClaimContext payload).axiomsAddr = some axBytes ∧
                    axBytes = .cons 226 axBody ∧
                    ClaimVerify.merkleRootBlake3Pure axTree = (ClaimVerify.parseClaimContext payload).axiomsAddr := by
                intro hha
                unfold ClaimVerify.axiomsTreeOkWith at hax
                rw [hha] at hax
                obtain ⟨tb, bb, tr, hs, hc, _, _, hr, _⟩ := loadAssumptionTreeWith_sound hax
                exact ⟨tb, bb, tr, hs, hc, hr⟩
              cases hrt : ClaimVerify.loadRoleTableWith S (ClaimVerify.parseClaimContext payload).bindingAddr with
              | none => rw [hrt] at h; exact absurd_zero_eq_one h
              | some rt =>
                rw [hrt] at h; dsimp only at h
                obtain ⟨rtBytes, hrtS, hrtHash, hrtParse, hrtChk⟩ := loadRoleTableWith_sound hrt
                cases hownLoad : (ClaimVerify.loadAssumptionTreeWith S
                    (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr).ok with
                | false => rw [hownLoad] at h; exact absurd_zero_eq_one h
                | true =>
                  rw [hownLoad] at h; dsimp only at h
                  obtain ⟨ownBytes, ownBody, ownTree, hOS, hOC, _, _, hOR, hOL⟩ :=
                    loadAssumptionTreeWith_sound hownLoad
                  cases hleaves : (ClaimVerify.loadAssumptionTreeWith S
                      (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr).leaves with
                  | nil => rw [hleaves] at h; exact absurd_zero_eq_one h
                  | cons hd tl =>
                    rw [hleaves] at h hOL; dsimp only at h
                    have hne : ownTree.leaves ≠ [] := by rw [hOL]; simp [Wire.digestWordsListToList]
                    cases hinert : ClaimVerify.anyAddrIsInertRole rt (Wire.digestWordsListToList (.cons hd tl)) with
                    | true => rw [hinert] at h; exact absurd_zero_eq_one h
                    | false =>
                      rw [hinert] at h; dsimp only at h
                      cases hhasAsm : (Wire.parseOptAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).hasAddr with
                      | false =>
                        rw [hhasAsm] at h; dsimp only at h
                        cases hdisj : ClaimVerify.anyDigestInSet
                            (IxonWire.addrSetOfDigestWordsList .empty .nil)
                            (Wire.digestWordsListToList (.cons hd tl)) with
                        | true => rw [hdisj] at h; exact absurd_zero_eq_one h
                        | false =>
                          rw [hdisj] at h; dsimp only at h
                          cases hcol : ClaimVerify.collectWithFuel S rt false false
                              (IxonWire.addrSetOfDigestWordsList .empty .nil)
                              (IxonWire.addrSetOfDigestWordsList .empty (.cons hd tl))
                              ClaimVerify.claimWalkFuel
                              (ClaimVerify.mkWorkItems false (Wire.digestWordsListToList (.cons hd tl)))
                              .empty default with
                          | none => rw [hcol] at h; exact absurd_zero_eq_one h
                          | some st =>
                            rw [hcol] at h; dsimp only at h
                            cases hstAsm : ClaimVerify.anyDigestInSet st.assumedSet
                                (Wire.digestWordsListToList (.cons hd tl)) with
                            | true => rw [hstAsm] at h; exact absurd_zero_eq_one h
                            | false =>
                              rw [hstAsm] at h; dsimp only at h
                              cases hbd : ClaimVerify.buildDeclsFromLoaded rt ClaimVerify.blake3PureWords st with
                              | none => rw [hbd] at h; exact absurd_zero_eq_one h
                              | some dse =>
                                obtain ⟨ds, ev, preOk⟩ := dse
                                rw [hbd] at h; dsimp only at h
                                cases hrun : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
                                | none => rw [hrun] at h; exact absurd_zero_eq_one h
                                | some res =>
                                  obtain ⟨ctx, env⟩ := res
                                  refine ⟨hval, hctx, hroot, hasm, htr, haxSound,
                                    rtBytes, rt, ownBytes, ownBody, ownTree, .cons hd tl, .nil, st, ctx, env,
                                    hrtS, hrtHash, hrtParse, hrtChk, hOS, hOC, hOR, hOL, hne,
                                    hOL ▸ hinert,
                                    (fun hc => by rw [hhasAsm] at hc; cases hc),
                                    fun _ => rfl, hOL ▸ hdisj, ?_, hOL ▸ hstAsm, ?_,
                                    (fun hc => by rw [hhasAsm] at hc; cases hc)⟩
                                  · rw [hhasAsm, hOL]; exact hcol
                                  · intro _
                                    exact ⟨ds, ev, preOk, hbd, hrun, runCertifiedKernelTrie_bundle V hrun⟩
                      | true =>
                        rw [hhasAsm] at h; dsimp only at h
                        cases hasmLoad : (ClaimVerify.loadAssumptionTreeWith S
                            (Wire.parseOptAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).addr).ok with
                        | false => rw [hasmLoad] at h; exact absurd_zero_eq_one h
                        | true =>
                          rw [hasmLoad] at h; dsimp only at h
                          set asmLeaves := (ClaimVerify.loadAssumptionTreeWith S
                            (Wire.parseOptAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).addr).leaves
                          cases hdisj : ClaimVerify.anyDigestInSet
                              (IxonWire.addrSetOfDigestWordsList .empty asmLeaves)
                              (Wire.digestWordsListToList (.cons hd tl)) with
                          | true => rw [hdisj] at h; exact absurd_zero_eq_one h
                          | false =>
                            rw [hdisj] at h; dsimp only at h
                            cases hcol : ClaimVerify.collectWithFuel S rt true true
                                (IxonWire.addrSetOfDigestWordsList .empty asmLeaves)
                                (IxonWire.addrSetOfDigestWordsList .empty (.cons hd tl))
                                ClaimVerify.claimWalkFuel
                                (ClaimVerify.mkWorkItems true (Wire.digestWordsListToList (.cons hd tl)))
                                .empty default with
                            | none => rw [hcol] at h; exact absurd_zero_eq_one h
                            | some st =>
                              rw [hcol] at h; dsimp only at h
                              cases hstAsm : ClaimVerify.anyDigestInSet st.assumedSet
                                  (Wire.digestWordsListToList (.cons hd tl)) with
                              | true => rw [hstAsm] at h; exact absurd_zero_eq_one h
                              | false =>
                                rw [hstAsm] at h; dsimp only at h
                                cases hrun : ClaimVerify.runInterleaved rt ClaimVerify.blake3PureWords st with
                                | none => rw [hrun] at h; exact absurd_zero_eq_one h
                                | some res =>
                                  obtain ⟨ctx, env⟩ := res
                                  obtain ⟨asmBytes, asmBody, asmTree, hAS, hAC, _, _, hAR, hAL⟩ :=
                                    loadAssumptionTreeWith_sound hasmLoad
                                  refine ⟨hval, hctx, hroot, hasm, htr, haxSound,
                                    rtBytes, rt, ownBytes, ownBody, ownTree, .cons hd tl, asmLeaves, st, ctx, env,
                                    hrtS, hrtHash, hrtParse, hrtChk, hOS, hOC, hOR, hOL, hne,
                                    hOL ▸ hinert,
                                    fun _ => ⟨asmBytes, asmBody, asmTree, hAS, hAC, hAR, hAL⟩,
                                    (fun hc => by rw [hhasAsm] at hc; cases hc),
                                    hOL ▸ hdisj, ?_, hOL ▸ hstAsm,
                                    (fun hc => by rw [hhasAsm] at hc; cases hc),
                                    fun _ => ⟨hrun, fun hA => runInterleaved_bundle V hA hrun⟩⟩
                                  rw [hhasAsm, hOL]; exact hcol

/-- **Variant 3 (`Eval`) digest-bound semantic obligation**: `validator = 3`, EOF-exact
`(bindingAddr, axiomsAddr, inAddr, outAddr, optAsmAddr)` decoding, authenticated role table &
trees, collected `st` and verified `(ctx, env)` with `KernelModelBundle V env`, AND exact
normal-form reduction `EvalNormalFormEquiv ctx (keyOfAddr rt inAddr) (keyOfAddr rt outAddr)`. -/
def EvalSemanticObligation (V : Type w) [SetTheory V]
    (S : ClaimVerify.AuthStore) (validator : Nat) (payload : Wire.ByteList) : Prop :=
  let pCtx := ClaimVerify.parseClaimContext payload
  let pIn := Wire.parseAddrWords pCtx.rest
  let pOut := Wire.parseAddrWords pIn.rest
  let pAsm := Wire.parseOptAddrWords pOut.rest
  validator = 3 ∧
  pCtx.ok = true ∧
  pIn.ok = true ∧
  pOut.ok = true ∧
  pAsm.ok = true ∧
  pAsm.rest = .nil ∧
  (pCtx.hasAxioms = true →
    ∃ axBytes axBody axTree,
      S.trees pCtx.axiomsAddr = some axBytes ∧
      axBytes = .cons 226 axBody ∧
      ClaimVerify.merkleRootBlake3Pure axTree = pCtx.axiomsAddr) ∧
  ∃ rtBytes rt asmLeaves ownedSet st0 st ctx env,
    S.roles pCtx.bindingAddr = some rtBytes ∧
    ClaimVerify.blake3PureWords rtBytes = pCtx.bindingAddr ∧
    IxonWire.parseWRoleTableExact rtBytes = some rt ∧
    IxonWire.checkWRoleTable rt = true ∧
    (pAsm.hasAddr = true →
      ∃ asmBytes asmBody asmTree,
        S.trees pAsm.addr = some asmBytes ∧
        asmBytes = .cons 226 asmBody ∧
        ClaimVerify.merkleRootBlake3Pure asmTree = pAsm.addr ∧
        asmTree.leaves = Wire.digestWordsListToList asmLeaves) ∧
    (pAsm.hasAddr = false → asmLeaves = .nil) ∧
    (IxonWire.addrSetContains (IxonWire.addrSetOfDigestWordsList .empty asmLeaves) pIn.addr ||
     IxonWire.addrSetContains (IxonWire.addrSetOfDigestWordsList .empty asmLeaves) pOut.addr) = false ∧
    ClaimVerify.collectWithFuel S rt pAsm.hasAddr false
      (IxonWire.addrSetOfDigestWordsList .empty asmLeaves) ownedSet
      ClaimVerify.claimWalkFuel [.enter pIn.addr false, .enter pOut.addr false] .empty st0 = some st ∧
    (IxonWire.addrSetContains st.assumedSet pIn.addr ||
     IxonWire.addrSetContains st.assumedSet pOut.addr) = false ∧
    EvalNormalFormEquiv ctx (IxonWire.keyOfAddr rt pIn.addr) (IxonWire.keyOfAddr rt pOut.addr) ∧
    (pAsm.hasAddr = false →
      ∃ ds ev preOk,
        ClaimVerify.buildDeclsFromLoaded rt ClaimVerify.blake3PureWords st = some (ds, ev, preOk) ∧
        ClaimVerify.runCertifiedKernelTrie preOk ev ds = some (ctx, env) ∧
        KernelModelBundle V env) ∧
    (pAsm.hasAddr = true →
      ClaimVerify.runInterleaved rt ClaimVerify.blake3PureWords st = some (ctx, env) ∧
      (AssumedStepsSoundWith V ClaimVerify.blake3PureWords rt st → KernelModelBundle V env))

/-- **Variant 3 (`Eval`) digest-bound soundness theorem (`verifyEvalWith_sound`)**. -/
theorem verifyEvalWith_sound (V : Type w) [SetTheory V]
    {S : ClaimVerify.AuthStore} {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyEvalWith S validator payload = 1) :
    EvalSemanticObligation V S validator payload := by
  unfold ClaimVerify.verifyEvalWith ClaimVerify.prepareEvalWith at h
  cases hval : Nat.beq validator 3 with
  | false => rw [hval] at h; exact absurd_zero_eq_one h
  | true =>
    rw [hval] at h
    have hv3 : validator = 3 := (natBeq_eq_true validator 3).mp hval
    dsimp only at h
    cases hctx : (ClaimVerify.parseClaimContext payload).ok with
    | false => rw [hctx] at h; exact absurd_zero_eq_one h
    | true =>
      rw [hctx] at h; dsimp only at h
      cases hin : (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).ok with
      | false => rw [hin] at h; exact absurd_zero_eq_one h
      | true =>
        rw [hin] at h; dsimp only at h
        cases hout : (Wire.parseAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).ok with
        | false => rw [hout] at h; exact absurd_zero_eq_one h
        | true =>
          rw [hout] at h; dsimp only at h
          cases hasm : (Wire.parseOptAddrWords (Wire.parseAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).rest).ok with
          | false => rw [hasm] at h; exact absurd_zero_eq_one h
          | true =>
            rw [hasm] at h; dsimp only at h
            cases hrest : (Wire.parseOptAddrWords (Wire.parseAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).rest).rest with
            | cons _ _ => rw [hrest] at h; exact absurd_zero_eq_one h
            | nil =>
              rw [hrest] at h; dsimp only at h
              cases hax : ClaimVerify.axiomsTreeOkWith S
                  (ClaimVerify.parseClaimContext payload).hasAxioms
                  (ClaimVerify.parseClaimContext payload).axiomsAddr with
              | false => rw [hax] at h; exact absurd_zero_eq_one h
              | true =>
                rw [hax] at h; dsimp only at h
                have haxSound : (ClaimVerify.parseClaimContext payload).hasAxioms = true →
                    ∃ axBytes axBody axTree,
                      S.trees (ClaimVerify.parseClaimContext payload).axiomsAddr = some axBytes ∧
                      axBytes = .cons 226 axBody ∧
                      ClaimVerify.merkleRootBlake3Pure axTree = (ClaimVerify.parseClaimContext payload).axiomsAddr := by
                  intro hha
                  unfold ClaimVerify.axiomsTreeOkWith at hax
                  rw [hha] at hax
                  obtain ⟨tb, bb, tr, hs, hc, _, _, hr, _⟩ := loadAssumptionTreeWith_sound hax
                  exact ⟨tb, bb, tr, hs, hc, hr⟩
                cases hrt : ClaimVerify.loadRoleTableWith S (ClaimVerify.parseClaimContext payload).bindingAddr with
                | none => rw [hrt] at h; exact absurd_zero_eq_one h
                | some rt =>
                  rw [hrt] at h; dsimp only at h
                  obtain ⟨rtBytes, hrtS, hrtHash, hrtParse, hrtChk⟩ := loadRoleTableWith_sound hrt
                  cases hhasAsm : (Wire.parseOptAddrWords (Wire.parseAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).rest).hasAddr with
                  | false =>
                    rw [hhasAsm] at h; dsimp only at h
                    cases hinAsm : (IxonWire.addrSetContains (IxonWire.addrSetOfDigestWordsList .empty .nil)
                        (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr ||
                        IxonWire.addrSetContains (IxonWire.addrSetOfDigestWordsList .empty .nil)
                        (Wire.parseAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).addr) with
                    | true => rw [hinAsm] at h; exact absurd_zero_eq_one h
                    | false =>
                      rw [hinAsm] at h; dsimp only at h
                      cases hcol : ClaimVerify.collectWithFuel S rt false false
                          (IxonWire.addrSetOfDigestWordsList .empty .nil) .empty ClaimVerify.claimWalkFuel
                          [.enter (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr false,
                           .enter (Wire.parseAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).addr false]
                          .empty default with
                      | none => rw [hcol] at h; exact absurd_zero_eq_one h
                      | some st =>
                        rw [hcol] at h; dsimp only at h
                        cases hstAsm : (IxonWire.addrSetContains st.assumedSet
                            (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr ||
                            IxonWire.addrSetContains st.assumedSet
                            (Wire.parseAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).addr) with
                        | true => rw [hstAsm] at h; exact absurd_zero_eq_one h
                        | false =>
                          rw [hstAsm] at h; dsimp only at h
                          cases hbd : ClaimVerify.buildDeclsFromLoaded rt ClaimVerify.blake3PureWords st with
                          | none => rw [hbd] at h; exact absurd_zero_eq_one h
                          | some dse =>
                            obtain ⟨ds, ev, preOk⟩ := dse
                            rw [hbd] at h; dsimp only at h
                            cases hrun : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
                            | none => rw [hrun] at h; exact absurd_zero_eq_one h
                            | some res =>
                              obtain ⟨ctx, env⟩ := res
                              rw [hrun] at h; dsimp only at h
                              refine ⟨hv3, hctx, hin, hout, hasm, hrest, haxSound,
                                rtBytes, rt, .nil, .empty, default, st, ctx, env,
                                hrtS, hrtHash, hrtParse, hrtChk,
                                (fun hc => by rw [hhasAsm] at hc; cases hc),
                                fun _ => rfl, hinAsm, ?_, hstAsm, checkEvalEnvPair_sound h, ?_,
                                (fun hc => by rw [hhasAsm] at hc; cases hc)⟩
                              · rw [hhasAsm]; exact hcol
                              · intro _
                                exact ⟨ds, ev, preOk, hbd, hrun, runCertifiedKernelTrie_bundle V hrun⟩
                  | true =>
                    rw [hhasAsm] at h; dsimp only at h
                    cases hasmLoad : (ClaimVerify.loadAssumptionTreeWith S
                        (Wire.parseOptAddrWords (Wire.parseAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).rest).addr).ok with
                    | false => rw [hasmLoad] at h; exact absurd_zero_eq_one h
                    | true =>
                      rw [hasmLoad] at h; dsimp only at h
                      set asmLeaves := (ClaimVerify.loadAssumptionTreeWith S
                        (Wire.parseOptAddrWords (Wire.parseAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).rest).addr).leaves
                      cases hinAsm : (IxonWire.addrSetContains (IxonWire.addrSetOfDigestWordsList .empty asmLeaves)
                          (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr ||
                          IxonWire.addrSetContains (IxonWire.addrSetOfDigestWordsList .empty asmLeaves)
                          (Wire.parseAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).addr) with
                      | true => rw [hinAsm] at h; exact absurd_zero_eq_one h
                      | false =>
                        rw [hinAsm] at h; dsimp only at h
                        cases hprep : ClaimVerify.collectOwnedSetWithFuel S rt
                            (IxonWire.addrSetOfDigestWordsList .empty asmLeaves) ClaimVerify.claimWalkFuel
                            [(Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr,
                             (Wire.parseAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).addr]
                            .empty default with
                        | none => rw [hprep] at h; exact absurd_zero_eq_one h
                        | some pOwn =>
                          obtain ⟨ownedSet, st0⟩ := pOwn
                          rw [hprep] at h; dsimp only at h
                          cases hcol : ClaimVerify.collectWithFuel S rt true false
                              (IxonWire.addrSetOfDigestWordsList .empty asmLeaves) ownedSet ClaimVerify.claimWalkFuel
                              [.enter (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr false,
                               .enter (Wire.parseAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).addr false]
                              .empty st0 with
                          | none => rw [hcol] at h; exact absurd_zero_eq_one h
                          | some st =>
                            rw [hcol] at h; dsimp only at h
                            cases hstAsm : (IxonWire.addrSetContains st.assumedSet
                                (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).addr ||
                                IxonWire.addrSetContains st.assumedSet
                                (Wire.parseAddrWords (Wire.parseAddrWords (ClaimVerify.parseClaimContext payload).rest).rest).addr) with
                            | true => rw [hstAsm] at h; exact absurd_zero_eq_one h
                            | false =>
                              rw [hstAsm] at h; dsimp only at h
                              cases hrun : ClaimVerify.runInterleaved rt ClaimVerify.blake3PureWords st with
                              | none => rw [hrun] at h; exact absurd_zero_eq_one h
                              | some res =>
                                obtain ⟨ctx, env⟩ := res
                                rw [hrun] at h; dsimp only at h
                                obtain ⟨asmBytes, asmBody, asmTree, hAS, hAC, _, _, hAR, hAL⟩ :=
                                  loadAssumptionTreeWith_sound hasmLoad
                                refine ⟨hv3, hctx, hin, hout, hasm, hrest, haxSound,
                                  rtBytes, rt, asmLeaves, ownedSet, st0, st, ctx, env,
                                  hrtS, hrtHash, hrtParse, hrtChk,
                                  fun _ => ⟨asmBytes, asmBody, asmTree, hAS, hAC, hAR, hAL⟩,
                                  (fun hc => by rw [hhasAsm] at hc; cases hc),
                                  hinAsm, ?_, hstAsm, checkEvalEnvPair_sound h,
                                  (fun hc => by rw [hhasAsm] at hc; cases hc),
                                  fun _ => ⟨hrun, fun hA => runInterleaved_bundle V hA hrun⟩⟩
                                rw [hhasAsm]; exact hcol

/-- **Variant 10 (`Binding`) digest-bound semantic obligation**: `validator = 3`, EOF-exact
`(spec == specDigestWords, bindingAddr)` decoding, authenticated `S.roles bindingAddr = some rtBytes`,
collected bound role & evidence constants, verified `(ctx, env)` with `KernelModelBundle V env`
(unconditional!), and all role equations verified (`checkRoleEquationsPure ctx rt ev = true`). -/
def BindingSemanticObligation (V : Type w) [SetTheory V]
    (S : ClaimVerify.AuthStore) (validator : Nat) (payload : Wire.ByteList) : Prop :=
  let pSpec := Wire.parseAddrWords payload
  let pBind := Wire.parseAddrWords pSpec.rest
  validator = 3 ∧
  pSpec.ok = true ∧
  pSpec.addr = Wire.specDigestWords ∧
  pBind.ok = true ∧
  pBind.rest = .nil ∧
  ∃ rtBytes rt st ds ev preOk ctx env,
    S.roles pBind.addr = some rtBytes ∧
    ClaimVerify.blake3PureWords rtBytes = pBind.addr ∧
    IxonWire.parseWRoleTableExact rtBytes = some rt ∧
    IxonWire.checkWRoleTable rt = true ∧
    ClaimVerify.collectWithFuel S rt false false .empty .empty ClaimVerify.claimWalkFuel
      (ClaimVerify.listAppendWorkItem
        (ClaimVerify.mkWorkItems false (IxonWire.bindingAddrs rt.bound))
        (ClaimVerify.mkWorkItems false (ClaimVerify.collectEvProofAddrs rt.evidence)))
      .empty default = some st ∧
    ClaimVerify.buildDeclsFromLoaded rt ClaimVerify.blake3PureWords st = some (ds, ev, preOk) ∧
    ClaimVerify.runCertifiedKernelTrie preOk ev ds = some (ctx, env) ∧
    ClaimVerify.checkRoleEquationsPure ctx rt ev = true ∧
    KernelModelBundle V env

/-- **Variant 10 (`Binding`) digest-bound soundness theorem (`verifyBindingWith_sound`)**. -/
theorem verifyBindingWith_sound (V : Type w) [SetTheory V]
    {S : ClaimVerify.AuthStore} {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyBindingWith S validator payload = 1) :
    BindingSemanticObligation V S validator payload := by
  unfold ClaimVerify.verifyBindingWith at h
  cases hval : Nat.beq validator 3 with
  | false => rw [hval] at h; exact absurd_zero_eq_one h
  | true =>
    rw [hval] at h
    have hv3 : validator = 3 := (natBeq_eq_true validator 3).mp hval
    dsimp only at h
    cases hspec : ((Wire.parseAddrWords payload).ok &&
        Wire.digestWordsEq (Wire.parseAddrWords payload).addr Wire.specDigestWords) with
    | false => rw [hspec] at h; exact absurd_zero_eq_one h
    | true =>
      rw [hspec] at h; dsimp only at h
      simp only [Bool.and_eq_true] at hspec
      have hspecEq : (Wire.parseAddrWords payload).addr = Wire.specDigestWords :=
        (Wire.digestWordsEq_iff _ _).mp hspec.2
      cases hbind : (Wire.parseAddrWords (Wire.parseAddrWords payload).rest).ok with
      | false => rw [hbind] at h; exact absurd_zero_eq_one h
      | true =>
        rw [hbind] at h; dsimp only at h
        cases hrest : (Wire.parseAddrWords (Wire.parseAddrWords payload).rest).rest with
        | cons _ _ => rw [hrest] at h; exact absurd_zero_eq_one h
        | nil =>
          rw [hrest] at h; dsimp only at h
          cases hrt : ClaimVerify.loadRoleTableWith S (Wire.parseAddrWords (Wire.parseAddrWords payload).rest).addr with
          | none => rw [hrt] at h; exact absurd_zero_eq_one h
          | some rt =>
            rw [hrt] at h; dsimp only at h
            obtain ⟨rtBytes, hrtS, hrtHash, hrtParse, hrtChk⟩ := loadRoleTableWith_sound hrt
            cases hcol : ClaimVerify.collectWithFuel S rt false false .empty .empty ClaimVerify.claimWalkFuel
                (ClaimVerify.listAppendWorkItem
                  (ClaimVerify.mkWorkItems false (IxonWire.bindingAddrs rt.bound))
                  (ClaimVerify.mkWorkItems false (ClaimVerify.collectEvProofAddrs rt.evidence)))
                .empty default with
            | none => rw [hcol] at h; exact absurd_zero_eq_one h
            | some st =>
              rw [hcol] at h; dsimp only at h
              cases hbd : ClaimVerify.buildDeclsFromLoaded rt ClaimVerify.blake3PureWords st with
              | none => rw [hbd] at h; exact absurd_zero_eq_one h
              | some dse =>
                obtain ⟨ds, ev, preOk⟩ := dse
                rw [hbd] at h; dsimp only at h
                cases hrun : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
                | none => rw [hrun] at h; exact absurd_zero_eq_one h
                | some res =>
                  obtain ⟨ctx, env⟩ := res
                  rw [hrun] at h; dsimp only at h
                  cases heq : ClaimVerify.checkRoleEquationsPure ctx rt ev with
                  | false => rw [heq] at h; exact absurd_zero_eq_one h
                  | true =>
                    exact ⟨hv3, hspec.1, hspecEq, hbind, hrest,
                      rtBytes, rt, st, ds, ev, preOk, ctx, env,
                      hrtS, hrtHash, hrtParse, hrtChk, hcol, hbd, hrun, heq,
                      runCertifiedKernelTrie_bundle V hrun⟩

/-- **Unified 6-kind semantic obligation (`ClaimSemanticObligation V S hdr`)**:
covers EVERY valid `IxVM::verify_claim` variant (`.contains`, `.reveal`, `.check`,
`.checkEnv`, `.eval`, `.binding`) and is `False` on `.retired` (Variant 9) and `.unknown`. -/
def ClaimSemanticObligation (V : Type w) [SetTheory V]
    (S : ClaimVerify.AuthStore) (hdr : Wire.ClaimHeader) : Prop :=
  match hdr.kind with
  | .contains => ContainsSemanticObligation S hdr.validator hdr.rest
  | .reveal   => RevealSemanticObligation S hdr.validator hdr.rest
  | .check    => CheckSemanticObligation V S hdr.validator hdr.rest
  | .checkEnv => CheckEnvSemanticObligation V S hdr.validator hdr.rest
  | .eval     => EvalSemanticObligation V S hdr.validator hdr.rest
  | .binding  => BindingSemanticObligation V S hdr.validator hdr.rest
  | .retired | .unknown => False

/-- **Headline Non-Vacuous, Digest-Bound `IxVM::verify_claim` Soundness Theorem (ALL 6 Claim Kinds)**:
whenever `ClaimVerify.verifyClaimWith S d0..d7 = 1`, there exist concrete `claimBytes` and
parsed header `hdr` such that:
1. `S.claim ⟨d0..d7⟩ = some claimBytes` and `blake3PureWords claimBytes = ⟨d0..d7⟩`
   (real `Blake3.Pure.digest` binding to the 8 public digest words);
2. `Wire.parseClaimHeader claimBytes = hdr` and `hdr.ok = true`;
3. `ClaimSemanticObligation V S hdr` holds across ALL 6 claim kinds (`.eval`, `.check`,
   `.checkEnv`, `.reveal`, `.contains`, `.binding`) with ZERO `hKind` restriction! -/
theorem verifyClaimWith_sound (V : Type w) [SetTheory V]
    {S : ClaimVerify.AuthStore} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (hOk : ClaimVerify.verifyClaimWith S d0 d1 d2 d3 d4 d5 d6 d7 = 1) :
    let claimKey : Wire.DigestWords := ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩
    ∃ claimBytes hdr,
      S.claim claimKey = some claimBytes ∧
      ClaimVerify.blake3PureWords claimBytes = claimKey ∧
      Wire.parseClaimHeader claimBytes = hdr ∧
      hdr.ok = true ∧
      ClaimSemanticObligation V S hdr := by
  unfold ClaimVerify.verifyClaimWith at hOk
  dsimp only at hOk
  set claimKey : Wire.DigestWords := ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩
  cases hcl : S.claim claimKey with
  | none => rw [hcl] at hOk; exact absurd_zero_eq_one hOk
  | some claimBytes =>
    rw [hcl] at hOk; dsimp only at hOk
    cases hdig : Wire.digestWordsEq (ClaimVerify.blake3PureWords claimBytes) claimKey with
    | false => rw [hdig] at hOk; exact absurd_zero_eq_one hOk
    | true =>
      rw [hdig] at hOk; dsimp only at hOk
      set hdr := Wire.parseClaimHeader claimBytes
      cases hhdr : hdr.ok with
      | false => rw [hhdr] at hOk; exact absurd_zero_eq_one hOk
      | true =>
        rw [hhdr] at hOk; dsimp only at hOk
        have hhash : ClaimVerify.blake3PureWords claimBytes = claimKey :=
          (Wire.digestWordsEq_iff _ _).mp hdig
        refine ⟨claimBytes, hdr, hcl, hhash, rfl, hhdr, ?_⟩
        unfold ClaimSemanticObligation
        cases hkind : hdr.kind with
        | eval =>
          rw [hkind] at hOk
          exact verifyEvalWith_sound V hOk
        | check =>
          rw [hkind] at hOk
          exact verifyCheckWith_sound V hOk
        | checkEnv =>
          rw [hkind] at hOk
          exact verifyCheckEnvWith_sound V hOk
        | reveal =>
          rw [hkind] at hOk
          exact verifyReveal_sound hOk
        | contains =>
          rw [hkind] at hOk
          exact verifyContains_sound hOk
        | binding =>
          rw [hkind] at hOk
          exact verifyBindingWith_sound V hOk
        | retired =>
          rw [hkind] at hOk; exact absurd_zero_eq_one hOk
        | unknown =>
          rw [hkind] at hOk; exact absurd_zero_eq_one hOk

/-! ### 5.3 Constructive Non-Vacuity Witnesses (`verifyClaimWith S d0..d7 = 1`) -/

private theorem specDigestWords_allLt32 : Wire.specDigestWords.allLt32 := by
  unfold Wire.DigestWords.allLt32 Wire.specDigestWords
  decide

private theorem zeroDigestWords_allLt32 : Wire.zeroDigestWords.allLt32 := by
  unfold Wire.DigestWords.allLt32 Wire.zeroDigestWords
  decide

private theorem verifyClaimWith_nonvacuous_contains_aux
    (leafAddr treeRoot k : Wire.DigestWords)
    (hLeafLt : leafAddr.allLt32) (hRootLt : treeRoot.allLt32)
    (hRoot : ClaimVerify.hashLeaf33Pure leafAddr = treeRoot)
    (hk : ClaimVerify.blake3PureWords
      (.cons 231 (.cons 4 (.cons 0 (Wire.prependDigestWords treeRoot (Wire.digestWordsToByteList leafAddr))))) = k) :
    ∃ (S : ClaimVerify.AuthStore),
      ClaimVerify.verifyClaimWith S k.w0 k.w1 k.w2 k.w3 k.w4 k.w5 k.w6 k.w7 = 1 := by
  let treeBytes : Wire.ByteList := .cons 226 (.cons 0 (Wire.digestWordsToByteList leafAddr))
  let payload : Wire.ByteList := Wire.prependDigestWords treeRoot (Wire.digestWordsToByteList leafAddr)
  let claimBytes : Wire.ByteList := .cons 231 (.cons 4 (.cons 0 payload))
  let S : ClaimVerify.AuthStore :=
    { claim := fun a => if Wire.digestWordsEq a k then some claimBytes else none
      trees := fun a => if Wire.digestWordsEq a treeRoot then some treeBytes else none
      consts := fun _ => none
      tags := fun _ => 0
      blobs := fun _ => none
      roles := fun _ => none
      models := fun _ => none
      claimAuth := fun a bs h => by
        cases heq : Wire.digestWordsEq a k with
        | false => simp [heq] at h
        | true =>
          simp only [heq, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact hk.trans ((Wire.digestWordsEq_iff a k).mp heq).symm
      constAuth := fun _ _ h => nomatch h
      blobAuth := fun _ _ h => nomatch h
      roleAuth := fun _ _ h => nomatch h
      tagBound := fun _ => by decide }
  refine ⟨S, ?_⟩
  have hkEq : ({ w0 := k.w0, w1 := k.w1, w2 := k.w2, w3 := k.w3,
                 w4 := k.w4, w5 := k.w5, w6 := k.w6, w7 := k.w7 } : Wire.DigestWords) = k := by
    cases k; rfl
  unfold ClaimVerify.verifyClaimWith
  dsimp only
  rw [hkEq]
  have hcl : S.claim k = some claimBytes := by
    simp [S, Wire.digestWordsEq_self k]
  have hk' : ClaimVerify.blake3PureWords claimBytes = k := hk
  rw [hcl]; dsimp only
  rw [hk', Wire.digestWordsEq_self k]
  have hhdr : Wire.parseClaimHeader claimBytes =
      { ok := true, kind := .contains, validator := 0, rest := payload } := rfl
  rw [hhdr]
  unfold ClaimVerify.verifyContainsWith
  dsimp only
  have hpTree : Wire.parseAddrWords payload =
      { ok := true, addr := treeRoot, rest := Wire.digestWordsToByteList leafAddr } :=
    Wire.parseAddrWords_prependDigestWords hRootLt (Wire.digestWordsToByteList leafAddr)
  rw [hpTree]
  have hpLeaf : Wire.parseAddrWords (Wire.digestWordsToByteList leafAddr) =
      { ok := true, addr := leafAddr, rest := .nil } :=
    Wire.parseAddrWords_digestWordsToByteList hLeafLt
  rw [hpLeaf]
  unfold ClaimVerify.loadAssumptionTreeWith
  have htr : S.trees treeRoot = some treeBytes := by
    simp [S, Wire.digestWordsEq_self treeRoot]
  rw [htr]
  dsimp only [treeBytes]
  have hfuel : Wire.wireParseFuel = (Wire.wireParseFuel - 1) + 1 := rfl
  rw [hfuel]
  unfold ClaimVerify.parseATreeBodyPure
  dsimp only
  rw [hpLeaf]
  dsimp only
  rw [hRoot, Wire.digestWordsEq_self treeRoot]
  dsimp only [Wire.digestWordsInList]
  rw [Wire.digestWordsEq_self leafAddr]

/-- **Constructive non-vacuity witness (Variant 7 `Contains`)**: exhibits a concrete
`AuthStore` and real `Blake3.Pure.digest` key `d0..d7` accepted by `verifyClaimWith`. -/
theorem verifyClaimWith_nonvacuous_contains :
    ∃ (S : ClaimVerify.AuthStore) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ClaimVerify.verifyClaimWith S d0 d1 d2 d3 d4 d5 d6 d7 = 1 := by
  let leafAddr := Wire.zeroDigestWords
  let treeRoot := ClaimVerify.hashLeaf33Pure leafAddr
  let k := ClaimVerify.blake3PureWords
    (.cons 231 (.cons 4 (.cons 0 (Wire.prependDigestWords treeRoot (Wire.digestWordsToByteList leafAddr)))))
  obtain ⟨S, hS⟩ := verifyClaimWith_nonvacuous_contains_aux leafAddr treeRoot k
    zeroDigestWords_allLt32 (ClaimVerify.blake3PureWords_allLt32 _) rfl rfl
  exact ⟨S, k.w0, k.w1, k.w2, k.w3, k.w4, k.w5, k.w6, k.w7, hS⟩

private theorem collectWithFuel_nil (S : ClaimVerify.AuthStore) (rt : IxonWire.WRoleTable)
    (useAssumed strictOwned : Bool) (asmSet ownedSet : IxonWire.AddrNatTrie)
    (fuel : Nat) (hpos : 0 < fuel) (visiting : IxonWire.AddrNatTrie) (st : ClaimVerify.LoadedEnv) :
    ClaimVerify.collectWithFuel S rt useAssumed strictOwned asmSet ownedSet fuel [] visiting st =
      some { st with order := Wire.listReverseDigestWords st.order } := by
  cases fuel with
  | zero => exact absurd hpos (Nat.lt_irrefl 0)
  | succ _ => rfl

private theorem buildDeclsFromLoaded_empty_order
    (hashWordsFn : Wire.ByteList → Wire.DigestWords)
    (st : ClaimVerify.LoadedEnv) (hord : st.order = []) :
    ClaimVerify.buildDeclsFromLoaded
      { version := 4, bound := [], evidence := [],
        byAddr := .empty, byRole := .empty, hasDupAddr := false }
      hashWordsFn st = some ([], [], true) := by
  unfold ClaimVerify.buildDeclsFromLoaded
  rw [hord]
  rfl

private theorem runCertifiedKernelTrie_nil (preOk : Bool) (ev : Evidences .anon) :
    ∃ ctx, ClaimVerify.runCertifiedKernelTrie preOk ev [] = some (ctx, Env.empty) := by
  refine ⟨mkFinalEnv (mkFinalTrieFrom (Env.empty : Env .anon) []) 0, ?_⟩
  unfold ClaimVerify.runCertifiedKernelTrie
  have hplan : ClaimVerify.planDeclsFinalFrom preOk (KeyTrie.empty : FinalTrie .anon)
      (Env.empty : Env .anon) [] = some [] := rfl
  rw [hplan]
  unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal
  simp only [Env.empty, List.length_nil, addedRecCtorsOkIdx, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, checkDeclsTrieFinalLoop, Nat.add_zero]
  rfl

private theorem verifyBindingWith_empty_roleTable
    (S : ClaimVerify.AuthStore) (roleAddr : Wire.DigestWords)
    (hRoleLt : roleAddr.allLt32)
    (hloadRt : ClaimVerify.loadRoleTableWith S roleAddr =
      some { version := 4, bound := [], evidence := [],
             byAddr := .empty, byRole := .empty, hasDupAddr := false }) :
    ClaimVerify.verifyBindingWith S 3
      (Wire.prependDigestWords Wire.specDigestWords (Wire.digestWordsToByteList roleAddr)) = 1 := by
  have hposWalk : 0 < ClaimVerify.claimWalkFuel := by unfold ClaimVerify.claimWalkFuel; decide
  unfold ClaimVerify.verifyBindingWith
  revert hposWalk
  generalize ClaimVerify.claimWalkFuel = fuel
  intro hposWalk
  have hval3 : Nat.beq 3 3 = true := rfl
  rw [hval3]; dsimp only
  have hpSpec : Wire.parseAddrWords
      (Wire.prependDigestWords Wire.specDigestWords (Wire.digestWordsToByteList roleAddr)) =
      { ok := true, addr := Wire.specDigestWords, rest := Wire.digestWordsToByteList roleAddr } :=
    Wire.parseAddrWords_prependDigestWords specDigestWords_allLt32 (Wire.digestWordsToByteList roleAddr)
  rw [hpSpec]; dsimp only
  have hspecEq : Wire.digestWordsEq Wire.specDigestWords Wire.specDigestWords = true :=
    Wire.digestWordsEq_self Wire.specDigestWords
  rw [hspecEq]; simp only [Bool.and_self]
  have hpBind : Wire.parseAddrWords (Wire.digestWordsToByteList roleAddr) =
      { ok := true, addr := roleAddr, rest := .nil } :=
    Wire.parseAddrWords_digestWordsToByteList hRoleLt
  rw [hpBind]; dsimp only
  rw [hloadRt]; dsimp only
  have hwork : ClaimVerify.listAppendWorkItem
      (ClaimVerify.mkWorkItems false (IxonWire.bindingAddrs []))
      (ClaimVerify.mkWorkItems false (ClaimVerify.collectEvProofAddrs [])) = [] := rfl
  rw [hwork]
  rw [collectWithFuel_nil _ _ _ _ _ _ _ hposWalk]; dsimp only
  have hord : ({ (default : ClaimVerify.LoadedEnv) with
      order := Wire.listReverseDigestWords (default : ClaimVerify.LoadedEnv).order }).order = [] := rfl
  rw [buildDeclsFromLoaded_empty_order ClaimVerify.blake3PureWords _ hord]; dsimp only
  obtain ⟨ctx, hkern⟩ := runCertifiedKernelTrie_nil true []
  rw [hkern]
  rfl

private theorem verifyClaimWith_binding_step
    (S : ClaimVerify.AuthStore) (k : Wire.DigestWords) (payload : Wire.ByteList)
    (hcl : S.claim k = some (.cons 232 (.cons 2 (.cons 4 (.cons 3 payload)))))
    (hk : ClaimVerify.blake3PureWords (.cons 232 (.cons 2 (.cons 4 (.cons 3 payload)))) = k)
    (hbind : ClaimVerify.verifyBindingWith S 3 payload = 1) :
    ClaimVerify.verifyClaimWith S k.w0 k.w1 k.w2 k.w3 k.w4 k.w5 k.w6 k.w7 = 1 := by
  have hkEq : ({ w0 := k.w0, w1 := k.w1, w2 := k.w2, w3 := k.w3,
                 w4 := k.w4, w5 := k.w5, w6 := k.w6, w7 := k.w7 } : Wire.DigestWords) = k := by
    cases k; rfl
  unfold ClaimVerify.verifyClaimWith
  dsimp only
  rw [hkEq, hcl]; dsimp only
  rw [hk, Wire.digestWordsEq_self k]; dsimp only
  have hhdr : Wire.parseClaimHeader (.cons 232 (.cons 2 (.cons 4 (.cons 3 payload)))) =
      { ok := true, kind := .binding, validator := 3, rest := payload } := rfl
  rw [hhdr]; dsimp only
  exact hbind

private theorem loadRoleTableWith_empty
    (S : ClaimVerify.AuthStore) (roleAddr : Wire.DigestWords)
    (hrol : S.roles roleAddr = some (Wire.byteListOfNatList [0xE8, 0x03, 4, 0, 0]))
    (hRole : ClaimVerify.blake3PureWords (Wire.byteListOfNatList [0xE8, 0x03, 4, 0, 0]) = roleAddr) :
    ClaimVerify.loadRoleTableWith S roleAddr =
      some { version := 4, bound := [], evidence := [],
             byAddr := .empty, byRole := .empty, hasDupAddr := false } := by
  unfold ClaimVerify.loadRoleTableWith
  rw [hrol]; dsimp only
  rw [hRole, Wire.digestWordsEq_self roleAddr]
  rfl

private theorem verifyClaimWith_nonvacuous_binding_aux
    (roleAddr k : Wire.DigestWords)
    (hRoleLt : roleAddr.allLt32)
    (hRole : ClaimVerify.blake3PureWords (Wire.byteListOfNatList [0xE8, 0x03, 4, 0, 0]) = roleAddr)
    (hk : ClaimVerify.blake3PureWords
      (.cons 232 (.cons 2 (.cons 4 (.cons 3
        (Wire.prependDigestWords Wire.specDigestWords (Wire.digestWordsToByteList roleAddr)))))) = k) :
    ∃ (S : ClaimVerify.AuthStore),
      ClaimVerify.verifyClaimWith S k.w0 k.w1 k.w2 k.w3 k.w4 k.w5 k.w6 k.w7 = 1 := by
  let roleBytes : Wire.ByteList := Wire.byteListOfNatList [0xE8, 0x03, 4, 0, 0]
  let payload : Wire.ByteList :=
    Wire.prependDigestWords Wire.specDigestWords (Wire.digestWordsToByteList roleAddr)
  let claimBytes : Wire.ByteList := .cons 232 (.cons 2 (.cons 4 (.cons 3 payload)))
  let S : ClaimVerify.AuthStore :=
    { claim := fun a => if Wire.digestWordsEq a k then some claimBytes else none
      trees := fun _ => none
      consts := fun _ => none
      tags := fun _ => 0
      blobs := fun _ => none
      roles := fun a => if Wire.digestWordsEq a roleAddr then some roleBytes else none
      models := fun _ => none
      claimAuth := fun a bs h => by
        cases heq : Wire.digestWordsEq a k with
        | false => simp [heq] at h
        | true =>
          simp only [heq, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact hk.trans ((Wire.digestWordsEq_iff a k).mp heq).symm
      constAuth := fun _ _ h => nomatch h
      blobAuth := fun _ _ h => nomatch h
      roleAuth := fun a bs h => by
        cases heq : Wire.digestWordsEq a roleAddr with
        | false => simp [heq] at h
        | true =>
          simp only [heq, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact hRole.trans ((Wire.digestWordsEq_iff a roleAddr).mp heq).symm
      tagBound := fun _ => by decide }
  have hcl : S.claim k = some claimBytes := by simp [S, Wire.digestWordsEq_self k]
  have hrol : S.roles roleAddr = some roleBytes := by simp [S, Wire.digestWordsEq_self roleAddr]
  have hloadRt := loadRoleTableWith_empty S roleAddr hrol hRole
  have hbind := verifyBindingWith_empty_roleTable S roleAddr hRoleLt hloadRt
  exact ⟨S, verifyClaimWith_binding_step S k payload hcl hk hbind⟩

/-- **Constructive non-vacuity witness (Variant 10 `Binding`)**: exhibits a concrete
`AuthStore` carrying the canonical empty v4 `RoleTable` (`0xE8 0x03 0x04 0x00 0x00`) and
real `Blake3.Pure.digest` key `d0..d7` accepted by `verifyClaimWith` AND by the unmodified
certified `IxCK` kernel! -/
theorem verifyClaimWith_nonvacuous_binding :
    ∃ (S : ClaimVerify.AuthStore) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ClaimVerify.verifyClaimWith S d0 d1 d2 d3 d4 d5 d6 d7 = 1 := by
  let roleAddr := ClaimVerify.blake3PureWords (Wire.byteListOfNatList [0xE8, 0x03, 4, 0, 0])
  let k := ClaimVerify.blake3PureWords
    (.cons 232 (.cons 2 (.cons 4 (.cons 3
      (Wire.prependDigestWords Wire.specDigestWords (Wire.digestWordsToByteList roleAddr))))))
  obtain ⟨S, hS⟩ := verifyClaimWith_nonvacuous_binding_aux roleAddr k
    (ClaimVerify.blake3PureWords_allLt32 _) rfl rfl
  exact ⟨S, k.w0, k.w1, k.w2, k.w3, k.w4, k.w5, k.w6, k.w7, hS⟩

/-- **Top-level constructive non-vacuity of `verifyClaimWith`**: `verifyClaimWith S d0..d7 = 1`
is constructively satisfiable (real `Blake3.Pure.digest`, zero `sorry`, zero `native_decide`). -/
theorem verifyClaimWith_nonvacuous :
    ∃ (S : ClaimVerify.AuthStore) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ClaimVerify.verifyClaimWith S d0 d1 d2 d3 d4 d5 d6 d7 = 1 :=
  verifyClaimWith_nonvacuous_binding
/-! ## Section 5.5: Relational `OracleBackwardSim` → `ClaimVerify.AuthStore` → `verifyClaimWith_sound`

Bridges the lowered `IxVMIO` + `Blake3` `EvalFn` trace extraction proved in
`CompressionIntrinsicsProof.Section 8` (`IxVMOracleStore`, `oracleBackwardSim_exists_store`,
`oracleBackwardSim_pruned_exists_store`) directly into `ClaimVerify.AuthStore` and
`verifyClaimWith_sound`, delivering digest-bound soundness across all 6 `IxVM` claim kinds
directly from lowered `Aiur` `EvalFn` derivations! -/

/-- Convert a compiler-level `DigestWords8` to an `IxVM.Wire.DigestWords`. -/
def digestWords8ToWire (d : IxCC.AiurBackend.CompressionIntrinsicsProof.DigestWords8) :
    Wire.DigestWords :=
  { w0 := d.w0, w1 := d.w1, w2 := d.w2, w3 := d.w3
    w4 := d.w4, w5 := d.w5, w6 := d.w6, w7 := d.w7 }

/-- Convert an `IxVM.Wire.DigestWords` to a compiler-level `DigestWords8`. -/
def wireToDigestWords8 (d : Wire.DigestWords) :
    IxCC.AiurBackend.CompressionIntrinsicsProof.DigestWords8 :=
  { w0 := d.w0, w1 := d.w1, w2 := d.w2, w3 := d.w3
    w4 := d.w4, w5 := d.w5, w6 := d.w6, w7 := d.w7 }

theorem digestWords8ToWire_wireToDigestWords8 (d : Wire.DigestWords) :
    digestWords8ToWire (wireToDigestWords8 d) = d := by
  cases d; rfl

theorem wireToDigestWords8_digestWords8ToWire
    (d : IxCC.AiurBackend.CompressionIntrinsicsProof.DigestWords8) :
    wireToDigestWords8 (digestWords8ToWire d) = d := by
  cases d; rfl

private theorem byteListToUInt8List_ofUInt8List :
    ∀ bs : List UInt8, Wire.byteListToUInt8List (Wire.byteListOfUInt8List bs) = bs
  | [] => rfl
  | b :: rest => by
    simp only [Wire.byteListOfUInt8List, Wire.byteListToUInt8List, UInt8.ofNat_toNat]
    exact congrArg (b :: ·) (byteListToUInt8List_ofUInt8List rest)

private theorem vector32_toList_eq (d : Blake3.Pure.Digest) :
    d.toList =
      [d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7],
       d[8], d[9], d[10], d[11], d[12], d[13], d[14], d[15],
       d[16], d[17], d[18], d[19], d[20], d[21], d[22], d[23],
       d[24], d[25], d[26], d[27], d[28], d[29], d[30], d[31]] := by
  apply List.ext_getElem
  · simp [Vector.length_toList]
  · intro i hi1 hi2
    have hi : i < 32 := by simpa [Vector.length_toList] using hi1
    have hget : d.toList[i]'hi1 = d[i]'hi := Vector.getElem_toList hi1
    rw [hget]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | rfl | omega

/-- Exact isomorphism between `ClaimVerify.blake3PureWords` (on `Wire.ByteList`) and
`CompressionIntrinsicsProof.blake3PureWords8` (on `List UInt8`). -/
theorem blake3PureWords_ofUInt8List (bs : List UInt8) :
    ClaimVerify.blake3PureWords (Wire.byteListOfUInt8List bs) =
      digestWords8ToWire (IxCC.AiurBackend.CompressionIntrinsicsProof.blake3PureWords8 bs) := by
  unfold ClaimVerify.blake3PureWords ClaimVerify.blake3PureBytes
    IxCC.AiurBackend.CompressionIntrinsicsProof.blake3PureWords8
  rw [byteListToUInt8List_ofUInt8List]
  set d := Blake3.Pure.digest bs
  rw [vector32_toList_eq d]
  rfl

/-- Lift any finite compiler-extracted `IxVMOracleStore` (from `oracleBackwardSim_exists_store`)
directly to a certified `ClaimVerify.AuthStore`, preserving all 4 real `Blake3.Pure.digest`
authenticity invariants (`claimAuth`, `constAuth`, `blobAuth`, `roleAuth`) and `tagBound`. -/
def oracleStoreToAuthStore (S : IxCC.AiurBackend.CompressionIntrinsicsProof.IxVMOracleStore) :
    ClaimVerify.AuthStore where
  claim k := (S.claim (wireToDigestWords8 k)).map Wire.byteListOfUInt8List
  trees k := (S.trees (wireToDigestWords8 k)).map Wire.byteListOfUInt8List
  consts k := (S.consts (wireToDigestWords8 k)).map Wire.byteListOfUInt8List
  tags k := S.tags (wireToDigestWords8 k)
  blobs k := (S.blobs (wireToDigestWords8 k)).map Wire.byteListOfUInt8List
  roles k := (S.roles (wireToDigestWords8 k)).map Wire.byteListOfUInt8List
  models k := (S.models (wireToDigestWords8 k)).map Wire.byteListOfUInt8List
  claimAuth := fun k bs h => by
    cases hS : S.claim (wireToDigestWords8 k) with
    | none => simp [hS] at h
    | some raw =>
      simp only [hS, Option.map_some, Option.some.injEq] at h
      subst h
      rw [blake3PureWords_ofUInt8List, S.claimAuth _ _ hS, digestWords8ToWire_wireToDigestWords8]
  constAuth := fun k bs h => by
    cases hS : S.consts (wireToDigestWords8 k) with
    | none => simp [hS] at h
    | some raw =>
      simp only [hS, Option.map_some, Option.some.injEq] at h
      subst h
      rw [blake3PureWords_ofUInt8List, S.constAuth _ _ hS, digestWords8ToWire_wireToDigestWords8]
  blobAuth := fun k bs h => by
    cases hS : S.blobs (wireToDigestWords8 k) with
    | none => simp [hS] at h
    | some raw =>
      simp only [hS, Option.map_some, Option.some.injEq] at h
      subst h
      rw [blake3PureWords_ofUInt8List, S.blobAuth _ _ hS, digestWords8ToWire_wireToDigestWords8]
  roleAuth := fun k bs h => by
    cases hS : S.roles (wireToDigestWords8 k) with
    | none => simp [hS] at h
    | some raw =>
      simp only [hS, Option.map_some, Option.some.injEq] at h
      subst h
      rw [blake3PureWords_ofUInt8List, S.roleAuth _ _ hS, digestWords8ToWire_wireToDigestWords8]
  tagBound := fun k => S.tagBound (wireToDigestWords8 k)

/-- **End-to-End Relational `OracleBackwardSim` → `verifyClaimWith_sound` Composition**:
any accepted lowered `Aiur` `EvalFn` derivation (with `IxVMIO::*` + `Blake3::*` oracle handlers)
whose oracle trace induces `verifyClaimWith (oracleStoreToAuthStore S) d0..d7 = 1` yields BOTH
the concrete finite authenticated store `S : ClaimVerify.AuthStore` matching every oracle event
in the trace AND the full digest-bound `ClaimSemanticObligation V S hdr` across **ALL 6** `IxVM`
claim kinds (`Eval`, `Check`, `CheckEnv`, `Reveal`, `Contains`, `Binding`)! -/
theorem oracleBackwardSim_to_verifyClaimWith_sound (V : Type w) [SetTheory V]
    {F : Type} [Field F] [DecidableEq F]
    {wMid wOrig : Aiur.Generic.SourceSemantics.World F}
    {oracleFns : List String}
    {step : IxCC.AiurBackend.CompressionIntrinsicsProof.OracleStepRel F}
    (hSpec : IxCC.AiurBackend.CompressionIntrinsicsProof.OracleWorldSpec wMid wOrig oracleFns step)
    {nm : String} {args : List (Aiur.SourceValue F)}
    {h h' : Aiur.Heap F} {r : Aiur.SourceValue F}
    (hLogOk : ∀ L,
      IxCC.AiurBackend.CompressionIntrinsicsProof.EvalOracleFn wOrig step nm args h r h' L →
      L.ChannelConsistent ∧ L.RawAuthOk)
    {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (hVer : ∀ S L,
      IxCC.AiurBackend.CompressionIntrinsicsProof.EvalOracleFn wOrig step nm args h r h' L →
      (∀ e ∈ L, e.MatchesStore S) →
      ClaimVerify.verifyClaimWith (oracleStoreToAuthStore S) d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (ev : Aiur.Generic.SourceSemantics.EvalFn wMid nm args h r h') :
    ∃ (S : IxCC.AiurBackend.CompressionIntrinsicsProof.IxVMOracleStore)
      (L : IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog)
      (claimBytes : Wire.ByteList) (hdr : Wire.ClaimHeader),
      IxCC.AiurBackend.CompressionIntrinsicsProof.EvalOracleFn wOrig step nm args h r h' L ∧
      (∀ e ∈ L, e.MatchesStore S) ∧
      (oracleStoreToAuthStore S).claim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ = some claimBytes ∧
      ClaimVerify.blake3PureWords claimBytes = ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ ∧
      Wire.parseClaimHeader claimBytes = hdr ∧
      hdr.ok = true ∧
      ClaimSemanticObligation V (oracleStoreToAuthStore S) hdr := by
  obtain ⟨S, L, hEval, hMatch⟩ :=
    IxCC.AiurBackend.CompressionIntrinsicsProof.oracleBackwardSim_exists_store hSpec hLogOk ev
  obtain ⟨claimBytes, hdr, hcl, hdig, hhdr, hok, hsem⟩ :=
    verifyClaimWith_sound V (hVer S L hEval hMatch)
  exact ⟨S, L, claimBytes, hdr, hEval, hMatch, hcl, hdig, hhdr, hok, hsem⟩

/-! ## Section 5.6: Channel-1 (assumption-tree) binding — consistency modulo BLAKE3

Channel-1 bytes are not BLAKE3-bound to their key directly. They are accepted by
`loadAssumptionTreeWith` only if they parse EOF-exactly to an `AssumptionMerkleTree` whose
pure-BLAKE3 Merkle root equals the key. This section proves that this check *binds* the bytes to
the key: two canonical byte strings accepted at the same key are equal, unless there is an
explicit BLAKE3 collision or a BLAKE3 preimage of the all-zero digest (the `pad` hash). It then
lifts the binding to oracle logs and tightens `oracleBackwardSim_exists_store_or_collision`, so
channel-1 consistency is derived rather than assumed. -/

/-- Every byte of a `ByteList` is `< 256`. -/
def byteCanon : Wire.ByteList → Prop
  | .nil => True
  | .cons b r => b < 256 ∧ byteCanon r

/-- A BLAKE3 collision between canonical byte strings, at the `Wire.ByteList` layer. -/
def WireBlake3Collision : Prop :=
  ∃ x y : Wire.ByteList, byteCanon x ∧ byteCanon y ∧ x ≠ y ∧
    ClaimVerify.blake3PureWords x = ClaimVerify.blake3PureWords y

/-- A canonical BLAKE3 preimage of the all-zero digest (the Merkle `pad` hash). -/
def WireBlake3ZeroPreimage : Prop :=
  ∃ x : Wire.ByteList, byteCanon x ∧ ClaimVerify.blake3PureWords x = Wire.zeroDigestWords

private theorem prependWordLE_canon (w : Nat) {r : Wire.ByteList} (hr : byteCanon r) :
    byteCanon (Wire.prependWordLE w r) := by
  simp only [Wire.prependWordLE, Wire.splitWord4, byteCanon]
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide), hr⟩

private theorem prependDigestWords_canon (d : Wire.DigestWords) {r : Wire.ByteList}
    (hr : byteCanon r) : byteCanon (Wire.prependDigestWords d r) := by
  unfold Wire.prependDigestWords
  exact prependWordLE_canon _ (prependWordLE_canon _ (prependWordLE_canon _
    (prependWordLE_canon _ (prependWordLE_canon _ (prependWordLE_canon _
      (prependWordLE_canon _ (prependWordLE_canon _ hr)))))))

private theorem prependWordLE_pack {b0 b1 b2 b3 : Nat} (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (h3 : b3 < 256) (r : Wire.ByteList) :
    Wire.prependWordLE (Wire.packWordLE b0 b1 b2 b3) r =
      .cons b0 (.cons b1 (.cons b2 (.cons b3 r))) := by
  unfold Wire.prependWordLE Wire.splitWord4 Wire.packWordLE
  dsimp only
  have e0 : Nat.mod (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) 256 = b0 := by
    change (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) % 256 = b0; omega
  have e1 : Nat.mod (Nat.div (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) 256) 256 = b1 := by
    change (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 256 % 256 = b1; omega
  have e2 : Nat.mod (Nat.div (Nat.div (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) 256) 256) 256
      = b2 := by
    change (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 256 / 256 % 256 = b2; omega
  have e3 : Nat.mod (Nat.div (Nat.div (Nat.div
      (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) 256) 256) 256) 256 = b3 := by
    change (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 256 / 256 / 256 % 256 = b3; omega
  rw [e0, e1, e2, e3]

private theorem popWordLE_inv {s : Wire.ByteList} (hc : byteCanon s)
    (hok : (Wire.popWordLE s).ok = true) :
    s = Wire.prependWordLE (Wire.popWordLE s).word (Wire.popWordLE s).rest ∧
    byteCanon (Wire.popWordLE s).rest ∧ (Wire.popWordLE s).word < 4294967296 := by
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [Wire.popWordLE] at hok
  · simp [Wire.popWordLE] at hok
  · simp [Wire.popWordLE] at hok
  · simp [Wire.popWordLE] at hok
  · simp only [byteCanon] at hc
    obtain ⟨h0, h1, h2, h3, hr⟩ := hc
    simp only [Wire.popWordLE]
    exact ⟨(prependWordLE_pack h0 h1 h2 h3 rest).symm, hr, Wire.packWordLE_lt_u32 h0 h1 h2 h3⟩

private theorem popWordLE_ok_of_next {s : Wire.ByteList}
    (h : (Wire.popWordLE (Wire.popWordLE s).rest).ok = true) : (Wire.popWordLE s).ok = true := by
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> simp_all [Wire.popWordLE]

/-- Inverse of `parseAddrWords` on canonical bytes. -/
theorem parseAddrWords_inv {s : Wire.ByteList} (hc : byteCanon s)
    (hok : (Wire.parseAddrWords s).ok = true) :
    s = Wire.prependDigestWords (Wire.parseAddrWords s).addr (Wire.parseAddrWords s).rest ∧
    byteCanon (Wire.parseAddrWords s).rest ∧ (Wire.parseAddrWords s).addr.allLt32 := by
  unfold Wire.parseAddrWords at hok ⊢
  dsimp only at hok ⊢
  set p0 := Wire.popWordLE s with hp0
  set p1 := Wire.popWordLE p0.rest with hp1
  set p2 := Wire.popWordLE p1.rest with hp2
  set p3 := Wire.popWordLE p2.rest with hp3
  set p4 := Wire.popWordLE p3.rest with hp4
  set p5 := Wire.popWordLE p4.rest with hp5
  set p6 := Wire.popWordLE p5.rest with hp6
  set p7 := Wire.popWordLE p6.rest with hp7
  cases h7 : p7.ok with
  | false => rw [h7] at hok; cases hok
  | true =>
    dsimp only
    have h6 : p6.ok = true := popWordLE_ok_of_next (s := p5.rest) h7
    have h5 : p5.ok = true := popWordLE_ok_of_next (s := p4.rest) h6
    have h4 : p4.ok = true := popWordLE_ok_of_next (s := p3.rest) h5
    have h3 : p3.ok = true := popWordLE_ok_of_next (s := p2.rest) h4
    have h2 : p2.ok = true := popWordLE_ok_of_next (s := p1.rest) h3
    have h1 : p1.ok = true := popWordLE_ok_of_next (s := p0.rest) h2
    have h0 : p0.ok = true := popWordLE_ok_of_next (s := s) h1
    obtain ⟨e0, c0, l0⟩ := popWordLE_inv hc h0
    obtain ⟨e1, c1, l1⟩ := popWordLE_inv c0 h1
    obtain ⟨e2, c2, l2⟩ := popWordLE_inv c1 h2
    obtain ⟨e3, c3, l3⟩ := popWordLE_inv c2 h3
    obtain ⟨e4, c4, l4⟩ := popWordLE_inv c3 h4
    obtain ⟨e5, c5, l5⟩ := popWordLE_inv c4 h5
    obtain ⟨e6, c6, l6⟩ := popWordLE_inv c5 h6
    obtain ⟨e7, c7, l7⟩ := popWordLE_inv c6 h7
    refine ⟨?_, c7, ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩⟩
    exact e0.trans (congrArg (Wire.prependWordLE p0.word) (e1.trans
      (congrArg (Wire.prependWordLE p1.word) (e2.trans
      (congrArg (Wire.prependWordLE p2.word) (e3.trans
      (congrArg (Wire.prependWordLE p3.word) (e4.trans
      (congrArg (Wire.prependWordLE p4.word) (e5.trans
      (congrArg (Wire.prependWordLE p5.word) (e6.trans
      (congrArg (Wire.prependWordLE p6.word) e7)))))))))))))

private theorem prependDigestWords_inj {a b : Wire.DigestWords} {r r' : Wire.ByteList}
    (ha : a.allLt32) (hb : b.allLt32)
    (h : Wire.prependDigestWords a r = Wire.prependDigestWords b r') : a = b ∧ r = r' := by
  have h1 := Wire.parseAddrWords_prependDigestWords ha r
  rw [h, Wire.parseAddrWords_prependDigestWords hb r'] at h1
  simp only [Wire.ParseAddrWords.mk.injEq, true_and] at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

/-- Byte encoding of an `AssumptionMerkleTree` (prepended onto `r`), as read by
`parseATreeBodyPure`: `0 ‖ addr32` (leaf), `1` (pad), `2 ‖ left ‖ right` (node). -/
def encTree : ClaimVerify.AssumptionMerkleTree → Wire.ByteList → Wire.ByteList
  | .leaf a, r => .cons 0 (Wire.prependDigestWords a r)
  | .pad, r => .cons 1 r
  | .node l rt, r => .cons 2 (encTree l (encTree rt r))

/-- Every leaf address of the tree is a canonical digest (`allLt32`). -/
def treeLeavesLt : ClaimVerify.AssumptionMerkleTree → Prop
  | .leaf a => a.allLt32
  | .pad => True
  | .node l r => treeLeavesLt l ∧ treeLeavesLt r

/-- Every accepted parse of canonical bytes consumes exactly the encoding of a concrete tree
whose Merkle root is the reported `rootHash`. -/
theorem parseATreeBodyPure_enc :
    ∀ (fuel : Nat) (s : Wire.ByteList), byteCanon s →
      (ClaimVerify.parseATreeBodyPure fuel s).ok = true →
      ∃ t : ClaimVerify.AssumptionMerkleTree,
        s = encTree t (ClaimVerify.parseATreeBodyPure fuel s).rest ∧
        ClaimVerify.merkleRootBlake3Pure t = (ClaimVerify.parseATreeBodyPure fuel s).rootHash ∧
        treeLeavesLt t ∧ byteCanon (ClaimVerify.parseATreeBodyPure fuel s).rest
  | 0, s, _, h => by simp [ClaimVerify.parseATreeBodyPure] at h
  | fuel + 1, s, hc, h => by
    unfold ClaimVerify.parseATreeBodyPure at h ⊢
    cases s with
    | nil => simp at h
    | cons tag rest =>
      simp only [byteCanon] at hc
      dsimp only at h ⊢
      cases ht0 : Nat.beq tag 0 with
      | true =>
        have htag : tag = 0 := Nat.eq_of_beq_eq_true ht0
        simp only [ht0] at h ⊢
        cases ha : (Wire.parseAddrWords rest).ok with
        | false => simp [ha] at h
        | true =>
          dsimp only
          obtain ⟨e, c, l⟩ := parseAddrWords_inv hc.2 ha
          exact ⟨.leaf (Wire.parseAddrWords rest).addr, by rw [htag]; exact congrArg _ e,
            rfl, l, c⟩
      | false =>
        simp only [ht0] at h ⊢
        cases ht1 : Nat.beq tag 1 with
        | true =>
          have htag : tag = 1 := Nat.eq_of_beq_eq_true ht1
          dsimp only
          exact ⟨.pad, by rw [htag]; rfl, rfl, trivial, hc.2⟩
        | false =>
          simp only [ht1] at h ⊢
          cases ht2 : Nat.beq tag 2 with
          | false => simp [ht2] at h
          | true =>
            have htag : tag = 2 := Nat.eq_of_beq_eq_true ht2
            simp only [ht2] at h ⊢
            cases hl : (ClaimVerify.parseATreeBodyPure fuel rest).ok with
            | false => simp [hl] at h
            | true =>
              simp only [hl] at h ⊢
              cases hr : (ClaimVerify.parseATreeBodyPure fuel
                  (ClaimVerify.parseATreeBodyPure fuel rest).rest).ok with
              | false => simp [hr] at h
              | true =>
                dsimp only
                obtain ⟨tL, eL, mL, lL, cL⟩ := parseATreeBodyPure_enc fuel rest hc.2 hl
                obtain ⟨tR, eR, mR, lR, cR⟩ := parseATreeBodyPure_enc fuel
                  (ClaimVerify.parseATreeBodyPure fuel rest).rest cL hr
                refine ⟨.node tL tR, ?_, ?_, ⟨lL, lR⟩, cR⟩
                · rw [htag]
                  show Wire.ByteList.cons 2 rest = Wire.ByteList.cons 2 (encTree tL (encTree tR _))
                  rw [← eR]
                  exact congrArg _ eL
                · simp only [ClaimVerify.merkleRootBlake3Pure, ClaimVerify.hashNode65Pure, mL, mR]

private theorem merkleRoot_allLt32 :
    ∀ t : ClaimVerify.AssumptionMerkleTree, (ClaimVerify.merkleRootBlake3Pure t).allLt32
  | .leaf _ => ClaimVerify.blake3PureWords_allLt32 _
  | .pad => zeroDigestWords_allLt32
  | .node _ _ => ClaimVerify.blake3PureWords_allLt32 _

private theorem byteCanon_cons {b : Nat} {r : Wire.ByteList} (hb : b < 256) (hr : byteCanon r) :
    byteCanon (.cons b r) := ⟨hb, hr⟩

private theorem byteCanon_digestWords (d : Wire.DigestWords) :
    byteCanon (Wire.digestWordsToByteList d) := prependDigestWords_canon d trivial

private theorem byteCanon_node (a b : Wire.DigestWords) :
    byteCanon (.cons 1 (Wire.prependDigestWords a (Wire.digestWordsToByteList b))) :=
  byteCanon_cons (by decide) (prependDigestWords_canon a (byteCanon_digestWords b))

private theorem byteCanon_leaf (a : Wire.DigestWords) :
    byteCanon (.cons 0 (Wire.digestWordsToByteList a)) :=
  byteCanon_cons (by decide) (byteCanon_digestWords a)

private theorem wireCollision_of {x y : Wire.ByteList} (cx : byteCanon x) (cy : byteCanon y)
    (hne : x ≠ y) (h : ClaimVerify.blake3PureWords x = ClaimVerify.blake3PureWords y) :
    WireBlake3Collision := ⟨x, y, cx, cy, hne, h⟩

private theorem wireZero_of {x : Wire.ByteList} (cx : byteCanon x)
    (h : ClaimVerify.blake3PureWords x = Wire.zeroDigestWords) :
    WireBlake3ZeroPreimage := ⟨x, cx, h⟩

private theorem leaf_ne_node (a p q : Wire.DigestWords) :
    Wire.ByteList.cons 0 (Wire.digestWordsToByteList a) ≠
      Wire.ByteList.cons 1 (Wire.prependDigestWords p (Wire.digestWordsToByteList q)) := by
  intro he; injection he with h0; exact absurd h0 (by decide)

/-- **Merkle binding**: two trees with canonical leaves and the same pure-BLAKE3 Merkle root
are equal, unless BLAKE3 has a collision or a zero-digest preimage. -/
theorem merkleRoot_binding :
    ∀ (t1 t2 : ClaimVerify.AssumptionMerkleTree), treeLeavesLt t1 → treeLeavesLt t2 →
      ClaimVerify.merkleRootBlake3Pure t1 = ClaimVerify.merkleRootBlake3Pure t2 →
      t1 = t2 ∨ WireBlake3Collision ∨ WireBlake3ZeroPreimage := by
  intro t1
  induction t1 with
  | leaf a =>
    intro t2 ha hb h
    cases t2 with
    | leaf b =>
      simp only [ClaimVerify.merkleRootBlake3Pure] at h
      by_cases hab : a = b
      · exact Or.inl (by rw [hab])
      · refine Or.inr (Or.inl (wireCollision_of (byteCanon_leaf a) (byteCanon_leaf b) ?_ h))
        intro he
        injection he with _ he'
        exact hab (prependDigestWords_inj ha hb he').1
    | pad =>
      simp only [ClaimVerify.merkleRootBlake3Pure] at h
      exact Or.inr (Or.inr (wireZero_of (byteCanon_leaf a) h))
    | node l r =>
      simp only [ClaimVerify.merkleRootBlake3Pure] at h
      exact Or.inr (Or.inl (wireCollision_of (byteCanon_leaf a) (byteCanon_node _ _)
        (leaf_ne_node _ _ _) h))
  | pad =>
    intro t2 _ _ h
    cases t2 with
    | leaf b =>
      simp only [ClaimVerify.merkleRootBlake3Pure] at h
      exact Or.inr (Or.inr (wireZero_of (byteCanon_leaf b) h.symm))
    | pad => exact Or.inl rfl
    | node l r =>
      simp only [ClaimVerify.merkleRootBlake3Pure] at h
      exact Or.inr (Or.inr (wireZero_of (byteCanon_node _ _) h.symm))
  | node l r ihl ihr =>
    intro t2 hlr hlr' h
    cases t2 with
    | leaf b =>
      simp only [ClaimVerify.merkleRootBlake3Pure] at h
      exact Or.inr (Or.inl (wireCollision_of (byteCanon_node _ _) (byteCanon_leaf b)
        (fun he => leaf_ne_node _ _ _ he.symm) h))
    | pad =>
      simp only [ClaimVerify.merkleRootBlake3Pure] at h
      exact Or.inr (Or.inr (wireZero_of (byteCanon_node _ _) h))
    | node l' r' =>
      obtain ⟨hl, hr⟩ := hlr
      obtain ⟨hl', hr'⟩ := hlr'
      simp only [ClaimVerify.merkleRootBlake3Pure] at h
      by_cases hin : Wire.ByteList.cons 1 (Wire.prependDigestWords (ClaimVerify.merkleRootBlake3Pure l)
          (Wire.digestWordsToByteList (ClaimVerify.merkleRootBlake3Pure r))) =
        Wire.ByteList.cons 1 (Wire.prependDigestWords (ClaimVerify.merkleRootBlake3Pure l')
          (Wire.digestWordsToByteList (ClaimVerify.merkleRootBlake3Pure r')))
      · injection hin with _ hin'
        obtain ⟨eL, eR'⟩ :=
          prependDigestWords_inj (merkleRoot_allLt32 l) (merkleRoot_allLt32 l') hin'
        obtain ⟨eR, _⟩ := prependDigestWords_inj (r := .nil) (r' := .nil)
          (merkleRoot_allLt32 r) (merkleRoot_allLt32 r') eR'
        rcases ihl l' hl hl' eL with hL | hL
        · rcases ihr r' hr hr' eR with hR | hR
          · exact Or.inl (by rw [hL, hR])
          · exact Or.inr hR
        · exact Or.inr hL
      · exact Or.inr (Or.inl (wireCollision_of (byteCanon_node _ _) (byteCanon_node _ _) hin h))

/-- Bytes accepted by `loadAssumptionTreeWith` at key `k` (EOF-exact parse, Merkle root `= k`). -/
def TreeBytesAccepted (b : Wire.ByteList) (k : Wire.DigestWords) : Prop :=
  ∃ body, b = .cons 226 body ∧
    (ClaimVerify.parseATreeBodyPure Wire.wireParseFuel body).ok = true ∧
    (ClaimVerify.parseATreeBodyPure Wire.wireParseFuel body).rest = .nil ∧
    (ClaimVerify.parseATreeBodyPure Wire.wireParseFuel body).rootHash = k

/-- **Channel-1 binding**: two canonical byte strings accepted as assumption trees at the same key
are equal, unless BLAKE3 has a collision or a zero-digest preimage. -/
theorem treeBytesAccepted_binding {b1 b2 : Wire.ByteList} {k : Wire.DigestWords}
    (h1 : TreeBytesAccepted b1 k) (h2 : TreeBytesAccepted b2 k)
    (c1 : byteCanon b1) (c2 : byteCanon b2) :
    b1 = b2 ∨ WireBlake3Collision ∨ WireBlake3ZeroPreimage := by
  obtain ⟨s1, rfl, ok1, r1, k1⟩ := h1
  obtain ⟨s2, rfl, ok2, r2, k2⟩ := h2
  have c1' : byteCanon s1 := (show 226 < 256 ∧ byteCanon s1 from c1).2
  have c2' : byteCanon s2 := (show 226 < 256 ∧ byteCanon s2 from c2).2
  obtain ⟨t1, e1, m1, l1, _⟩ := parseATreeBodyPure_enc _ s1 c1' ok1
  obtain ⟨t2, e2, m2, l2, _⟩ := parseATreeBodyPure_enc _ s2 c2' ok2
  rw [r1] at e1
  rw [r2] at e2
  rcases merkleRoot_binding t1 t2 l1 l2 (m1.trans (k1.trans (k2.symm.trans m2.symm))) with ht | hc
  · left; rw [e1, e2, ht]
  · exact Or.inr hc

/-! ### Lifting channel-1 binding to oracle logs -/

/-- A BLAKE3 collision on `blake3PureWords8` at the oracle (`List UInt8`) layer. -/
def Blake3Collision8 : Prop :=
  ∃ bs1 bs2 : List UInt8, bs1 ≠ bs2 ∧
    IxCC.AiurBackend.CompressionIntrinsicsProof.blake3PureWords8 bs1 =
      IxCC.AiurBackend.CompressionIntrinsicsProof.blake3PureWords8 bs2

/-- A BLAKE3 preimage of the all-zero digest at the oracle (`List UInt8`) layer. -/
def Blake3ZeroPreimage8 : Prop :=
  ∃ u : List UInt8,
    IxCC.AiurBackend.CompressionIntrinsicsProof.blake3PureWords8 u = wireToDigestWords8 Wire.zeroDigestWords

private theorem blake3Collision8_of_hasBlake3Collision8
    {L : IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog}
    (h : L.HasBlake3Collision8) : Blake3Collision8 := by
  obtain ⟨_, _, _, _, bs1, bs2, _, _, hne, heq⟩ := h
  exact ⟨bs1, bs2, hne, heq⟩

private theorem byteCanon_ofUInt8List : ∀ u : List UInt8, byteCanon (Wire.byteListOfUInt8List u)
  | [] => trivial
  | b :: rest => ⟨b.toNat_lt, byteCanon_ofUInt8List rest⟩

private theorem canon_exists_u8 :
    ∀ {x : Wire.ByteList}, byteCanon x → ∃ u : List UInt8, x = Wire.byteListOfUInt8List u
  | .nil, _ => ⟨[], rfl⟩
  | .cons b r, ⟨hb, hr⟩ => by
    obtain ⟨u, rfl⟩ := canon_exists_u8 hr
    exact ⟨(⟨⟨⟨b, hb⟩⟩⟩ : UInt8) :: u, rfl⟩

private theorem byteListOfUInt8List_inj :
    ∀ {u v : List UInt8}, Wire.byteListOfUInt8List u = Wire.byteListOfUInt8List v → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: u, b :: v, h => by
    simp only [Wire.byteListOfUInt8List, Wire.ByteList.cons.injEq] at h
    rw [UInt8.toNat_inj.mp h.1, byteListOfUInt8List_inj h.2]

private theorem digestWords8ToWire_inj {a b : IxCC.AiurBackend.CompressionIntrinsicsProof.DigestWords8}
    (h : digestWords8ToWire a = digestWords8ToWire b) : a = b := by
  rw [← wireToDigestWords8_digestWords8ToWire a, h, wireToDigestWords8_digestWords8ToWire]

theorem blake3Collision8_of_wire (h : WireBlake3Collision) :
    Blake3Collision8 := by
  obtain ⟨x, y, cx, cy, hne, heq⟩ := h
  obtain ⟨u, rfl⟩ := canon_exists_u8 cx
  obtain ⟨v, rfl⟩ := canon_exists_u8 cy
  refine ⟨u, v, fun huv => hne (by rw [huv]), digestWords8ToWire_inj ?_⟩
  rw [← blake3PureWords_ofUInt8List, ← blake3PureWords_ofUInt8List]
  exact heq

theorem blake3ZeroPreimage8_of_wire (h : WireBlake3ZeroPreimage) : Blake3ZeroPreimage8 := by
  obtain ⟨x, cx, hx⟩ := h
  obtain ⟨u, rfl⟩ := canon_exists_u8 cx
  refine ⟨u, ?_⟩
  rw [← wireToDigestWords8_digestWords8ToWire
    (IxCC.AiurBackend.CompressionIntrinsicsProof.blake3PureWords8 u),
    ← blake3PureWords_ofUInt8List, hx]

/-- Per-event channel-1 authenticity: every channel-1 byte response is accepted by the
`loadAssumptionTreeWith` check at its key (EOF-exact parse, Merkle root = key). -/
def OracleEventTreeOk (ev : IxCC.AiurBackend.CompressionIntrinsicsProof.OracleEvent) : Prop :=
  ∀ k bs, ev.byteResp? = some (1, k, bs) →
    TreeBytesAccepted (Wire.byteListOfUInt8List bs) (digestWords8ToWire k)

/-- Channel-1 consistency of a log whose channel-1 events are tree-authentic, modulo BLAKE3. -/
theorem OracleLog.treeConsistent_or_blake3 {L : IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog}
    (hL : ∀ e ∈ L, OracleEventTreeOk e) :
    L.ByteConsistentOn (fun ch => ch = 1) ∨
      Blake3Collision8 ∨ Blake3ZeroPreimage8 := by
  by_cases hcol : Blake3Collision8
  · exact Or.inr (Or.inl hcol)
  by_cases hzp : Blake3ZeroPreimage8
  · exact Or.inr (Or.inr hzp)
  refine Or.inl fun e1 h1 e2 h2 ch k bs1 bs2 hch hr1 hr2 => ?_
  subst hch
  rcases treeBytesAccepted_binding (hL e1 h1 k bs1 hr1) (hL e2 h2 k bs2 hr2)
    (byteCanon_ofUInt8List bs1) (byteCanon_ofUInt8List bs2) with he | hc | hz
  · exact byteListOfUInt8List_inj he
  · exact absurd (blake3Collision8_of_wire hc) hcol
  · exact absurd (blake3ZeroPreimage8_of_wire hz) hzp

/-- **Relational `OracleBackwardSim` with channels 0, 1, 2, 4, 6 all derived modulo BLAKE3.**
Compared with `oracleBackwardSim_exists_store_or_collision`, channel-1 (assumption-tree)
consistency is no longer assumed. It is derived from `StepTreeOk` (every channel-1 event passes the
Merkle-root check `loadAssumptionTreeWith` performs) together with Merkle binding. The only
remaining consistency hypothesis covers channels outside `{0, 1, 2, 4, 6}` (tags `3`, model hints
`7`), plus the tag table. -/
theorem oracleBackwardSim_exists_store_or_blake3
    {F : Type} [Field F] [DecidableEq F]
    {wMid wOrig : Aiur.Generic.SourceSemantics.World F}
    {oracleFns : List String}
    {step : IxCC.AiurBackend.CompressionIntrinsicsProof.OracleStepRel F}
    (hSpec : IxCC.AiurBackend.CompressionIntrinsicsProof.OracleWorldSpec wMid wOrig oracleFns step)
    (hStep : IxCC.AiurBackend.CompressionIntrinsicsProof.StepAuthOk step)
    (hTree : ∀ nm args h r h' ev, step nm args h r h' ev → OracleEventTreeOk ev)
    {nm : String} {args : List (Aiur.SourceValue F)}
    {h h' : Aiur.Heap F} {r : Aiur.SourceValue F}
    (hOff : ∀ L,
      IxCC.AiurBackend.CompressionIntrinsicsProof.EvalOracleFn wOrig step nm args h r h' L →
      L.ByteConsistentOn
        (fun ch => ¬ IxCC.AiurBackend.CompressionIntrinsicsProof.isAuthChannel ch ∧ ch ≠ 1) ∧
      L.TagConsistent)
    (ev : Aiur.Generic.SourceSemantics.EvalFn wMid nm args h r h') :
    (∃ (S : IxCC.AiurBackend.CompressionIntrinsicsProof.IxVMOracleStore)
        (L : IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog),
      IxCC.AiurBackend.CompressionIntrinsicsProof.EvalOracleFn wOrig step nm args h r h' L ∧
      ∀ e ∈ L, e.MatchesStore S) ∨
    Blake3Collision8 ∨ Blake3ZeroPreimage8 := by
  obtain ⟨L, hEval⟩ := IxCC.AiurBackend.CompressionIntrinsicsProof.oracleBackwardSim_core hSpec ev
  have hLog := IxCC.AiurBackend.CompressionIntrinsicsProof.EvalOracleFn.stepLog hEval
  have hAuth := hLog.rawAuthOk hStep
  have hTreeL : ∀ e ∈ L, OracleEventTreeOk e := fun e he => by
    obtain ⟨_, _, _, _, _, hs⟩ := hLog e he
    exact hTree _ _ _ _ _ _ hs
  obtain ⟨hN, hT⟩ := hOff L hEval
  rcases IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog.authConsistent_or_collision hAuth
    with hA | hcol
  · rcases OracleLog.treeConsistent_or_blake3 hTreeL with h1 | hc
    · have hCons : L.ChannelConsistent := by
        refine ⟨fun e1 he1 e2 he2 ch k bs1 bs2 hr1 hr2 => ?_, hT⟩
        by_cases hch : IxCC.AiurBackend.CompressionIntrinsicsProof.isAuthChannel ch
        · exact hA e1 he1 e2 he2 ch k bs1 bs2 hch hr1 hr2
        · by_cases hc1 : ch = 1
          · exact h1 e1 he1 e2 he2 ch k bs1 bs2 hc1 hr1 hr2
          · exact hN e1 he1 e2 he2 ch k bs1 bs2 ⟨hch, hc1⟩ hr1 hr2
      obtain ⟨S, hMatch⟩ :=
        IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog.exists_authStore hCons hAuth
      exact Or.inl ⟨S, L, hEval, hMatch⟩
    · exact Or.inr hc
  · exact Or.inr (Or.inl (blake3Collision8_of_hasBlake3Collision8 hcol))

/-! ## Section 6: Axiom Hygiene Guards (`[propext, Classical.choice, Quot.sound]` only) -/

/--
info: 'IxCCAiur.IxVM.Soundness.runCertifiedKernelTrie_bundle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms runCertifiedKernelTrie_bundle

/--
info: 'IxCCAiur.IxVM.Soundness.runInterleavedCircuit_bundle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms runInterleavedCircuit_bundle

/--
info: 'IxCCAiur.IxVM.Soundness.runCertifiedKernelTrieFrom_bundle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms runCertifiedKernelTrieFrom_bundle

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
info: 'IxCCAiur.IxVM.Soundness.verifyCheckCircuit_selfContained_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyCheckCircuit_selfContained_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyCheckEnvCircuit_selfContained_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyCheckEnvCircuit_selfContained_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyEvalCircuit_selfContained_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyEvalCircuit_selfContained_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyClaim_selfContained_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyClaim_selfContained_sound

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

/--
info: 'IxCCAiur.IxVM.Soundness.runInterleaved_bundle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms runInterleaved_bundle

/--
info: 'IxCCAiur.IxVM.Soundness.verifyContains_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyContains_sound

/--
info: 'IxCCAiur.IxVM.Soundness.checkRevealDefStreamWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms checkRevealDefStreamWith_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyReveal_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyReveal_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyCheckWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyCheckWith_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyCheckEnvWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyCheckEnvWith_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyEvalWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyEvalWith_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyBindingWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyBindingWith_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyClaimWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyClaimWith_sound

/--
info: 'IxCCAiur.IxVM.Soundness.verifyClaimWith_nonvacuous_contains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyClaimWith_nonvacuous_contains

/--
info: 'IxCCAiur.IxVM.Soundness.verifyClaimWith_nonvacuous_binding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyClaimWith_nonvacuous_binding

/--
info: 'IxCCAiur.IxVM.Soundness.verifyClaimWith_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms verifyClaimWith_nonvacuous

/--
info: 'IxCCAiur.IxVM.Soundness.blake3PureWords_ofUInt8List' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms blake3PureWords_ofUInt8List

/--
info: 'IxCCAiur.IxVM.Soundness.oracleStoreToAuthStore' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms oracleStoreToAuthStore

/--
info: 'IxCCAiur.IxVM.Soundness.oracleBackwardSim_to_verifyClaimWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms oracleBackwardSim_to_verifyClaimWith_sound

/--
info: 'IxCCAiur.IxVM.Soundness.merkleRoot_binding' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms merkleRoot_binding

/--
info: 'IxCCAiur.IxVM.Soundness.treeBytesAccepted_binding' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms treeBytesAccepted_binding

/--
info: 'IxCCAiur.IxVM.Soundness.oracleBackwardSim_exists_store_or_blake3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms oracleBackwardSim_exists_store_or_blake3


end IxCCAiur.IxVM.Soundness
