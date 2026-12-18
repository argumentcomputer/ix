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
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon × Option (BlockRecords .anon))}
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
      obtain ⟨hinv, hag, hrc, hm⟩ := checkDeclsTrieFinalWithFinal_envModelT (V := V) hchk
      exact ⟨hinv, hag, hrc, hm.toT⟩

/-- Any accepted `ClaimVerify.runCertifiedKernelTrie` yields the full `IxCK`
model & consistency soundness bundle (`StrongModel`, `ValueClauses`,
`no_proof_of_False`, `no_proof_of_Empty`) in every set theory `V`, for any
`preAnnotated : Bool`. -/
theorem runCertifiedKernelTrie_bundle (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon × Option (BlockRecords .anon))}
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
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon × Option (BlockRecords .anon))}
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
            checkDeclsTrieFinalLoop_envModelT (V := V) hinv hag0 hnlaEnd hcaps0
              RecCtorsResolved.empty (PrimEnableValid.none _) EnvModelUT.empty hloop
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
    {ds : List (Declaration .anon × Option (BlockRecords .anon))} {ev : Evidences .anon} {preOk : Bool}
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
    {ds : List (Declaration .anon × Option (BlockRecords .anon))} {ev : Evidences .anon} {preOk : Bool}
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

end IxCCAiur.IxVM.Soundness
