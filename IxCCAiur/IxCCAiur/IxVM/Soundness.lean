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
    cases his : ClaimVerify.isAssumedStepNodeCircuit st addr with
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
      cases hbuild : ClaimVerify.buildOwnedDeclsAtCircuit rt st emitted addr acc.trie with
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

/-- **Unified interleaved compositional soundness (`3.6`, `V1`)**: given `AssumedStepsSound V rt st`,
any accepted `ClaimVerify.runInterleavedCircuitWith allowNativePrims rt st = some res` establishes
the full `IxCK` model & consistency soundness bundle `KernelModelBundle V res.2` in every set theory `V`. -/
theorem runInterleavedCircuitWith_bundle (V : Type w) [SetTheory V]
    {allowNativePrims : Bool} {rt : IxonWire.WRoleTable} {st : ClaimVerify.LoadedEnv}
    {res : FinalEnv .anon × Env .anon}
    (hAsm : AssumedStepsSound V rt st)
    (h : ClaimVerify.runInterleavedCircuitWith allowNativePrims rt st = some res) :
    KernelModelBundle V res.2 := by
  unfold ClaimVerify.runInterleavedCircuitWith at h
  dsimp only at h
  cases hplan : ClaimVerify.planInterleavedLoopCircuit rt st
      (ClaimVerify.resolveEvEntriesCircuit rt st rt.evidence).2 .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order with
  | none => rw [hplan] at h; exact nomatch h
  | some ps =>
    obtain ⟨planned, steps⟩ := ps
    rw [hplan] at h
    dsimp only at h
    have hcore (p : PrimEnable) (ctx' : FinalEnv .anon) (limit' : Nat) (env' : Env .anon)
        (hexec : ClaimVerify.execInterleavedFinalLoop
          (ClaimVerify.resolveEvEntriesCircuit rt st rt.evidence).1
          (mkFinalEnvWithPrim p (mkFinalTrie planned) 0, 0, Env.empty) steps =
          some (ctx', limit', env'))
        (hlim : Nat.beq limit' planned.length = true) :
        KernelModelBundle V env' := by
      have hlimEq : limit' = planned.length := (natBeq_eq_true limit' planned.length).mp hlim
      have hwit : StepsAssumedWitnessed rt st steps :=
        planInterleavedLoopCircuit_steps_witnessed st.order .empty
          { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] planned steps
          (fun _ ha => ha) (fun _ hm => nomatch hm) hplan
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
    cases allowNativePrims <;> dsimp only at h
    · cases hexec : ClaimVerify.execInterleavedFinalLoop
          (ClaimVerify.resolveEvEntriesCircuit rt st rt.evidence).1
          (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie planned) 0, 0, Env.empty) steps with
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
          exact hcore PrimEnable.none ctx' limit' env' hexec hlim
    · cases hexec : ClaimVerify.execInterleavedFinalLoop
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
          exact hcore (ClaimVerify.primEnableForPlan (mkFinalTrie planned) steps) ctx' limit' env' hexec hlim

/-- Legacy 2-arg alias for `runInterleavedCircuitWith_bundle` (`allowNativePrims = true`). -/
theorem runInterleavedCircuit_bundle (V : Type w) [SetTheory V]
    {rt : IxonWire.WRoleTable} {st : ClaimVerify.LoadedEnv}
    {res : FinalEnv .anon × Env .anon}
    (hAsm : AssumedStepsSound V rt st)
    (h : ClaimVerify.runInterleavedCircuit rt st = some res) :
    KernelModelBundle V res.2 :=
  runInterleavedCircuitWith_bundle V hAsm h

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
    | selfContained rt st seeds ds ev preOk =>
      rw [hp] at h; dsimp only at h
      cases hk : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
      | none => rw [hk] at h; exact absurd_zero_eq_one h
      | some res =>
        rw [hk] at h; dsimp only at h
        cases hs : ClaimVerify.seedsStoredCircuit rt st res.1.trie seeds with
        | false => rw [hs] at h; exact absurd_zero_eq_one h
        | true => exact ⟨res.2, runCertifiedKernelTrie_bundle V hk⟩
    | compositional rt st seeds =>
      rw [hp] at h; dsimp only at h
      cases hk : ClaimVerify.runInterleavedCircuitWith (ClaimVerify.validatorAllowsNativePrims validator) rt st with
      | none => rw [hk] at h; exact absurd_zero_eq_one h
      | some res =>
        rw [hk] at h; dsimp only at h
        cases hs : ClaimVerify.seedsStoredCircuit rt st res.1.trie seeds with
        | false => rw [hs] at h; exact absurd_zero_eq_one h
        | true =>
          have hstep : AssumedStepsSound V rt st :=
            hAsm rt st (by unfold ClaimVerify.checkFrontier; rw [hp])
          exact ⟨res.2, runInterleavedCircuitWith_bundle V hstep hk⟩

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
    | selfContained rt st seeds ds ev preOk =>
      rw [hp] at h; dsimp only at h
      cases hk : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
      | none => rw [hk] at h; exact absurd_zero_eq_one h
      | some res =>
        rw [hk] at h; dsimp only at h
        cases hs : ClaimVerify.seedsStoredCircuit rt st res.1.trie seeds with
        | false => rw [hs] at h; exact absurd_zero_eq_one h
        | true => exact ⟨res.2, runCertifiedKernelTrie_bundle V hk⟩
    | compositional rt st seeds =>
      rw [hp] at h; dsimp only at h
      cases hk : ClaimVerify.runInterleavedCircuitWith (ClaimVerify.validatorAllowsNativePrims validator) rt st with
      | none => rw [hk] at h; exact absurd_zero_eq_one h
      | some res =>
        rw [hk] at h; dsimp only at h
        cases hs : ClaimVerify.seedsStoredCircuit rt st res.1.trie seeds with
        | false => rw [hs] at h; exact absurd_zero_eq_one h
        | true =>
          have hstep : AssumedStepsSound V rt st :=
            hAsm rt st (by unfold ClaimVerify.checkEnvFrontier; rw [hp])
          exact ⟨res.2, runInterleavedCircuitWith_bundle V hstep hk⟩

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
    | selfContained _ _ _ ds ev preOk =>
      rw [hk0] at h; dsimp only at h
      cases hk : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
      | none => rw [hk] at h; exact absurd_zero_eq_one h
      | some res => exact ⟨res.2, runCertifiedKernelTrie_bundle V hk⟩
    | compositional rt st _ =>
      rw [hk0] at h; dsimp only at h
      cases hk : ClaimVerify.runInterleavedCircuitWith (ClaimVerify.validatorAllowsNativePrims validator) rt st with
      | none => rw [hk] at h; exact absurd_zero_eq_one h
      | some res =>
        have hstep : AssumedStepsSound V rt st :=
          hAsm rt st (by unfold ClaimVerify.evalFrontier; rw [hp]; dsimp only; rw [hk0])
        exact ⟨res.2, runInterleavedCircuitWith_bundle V hstep hk⟩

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

/-! ## Section 5: Axiom Hygiene Guards (`[propext, Classical.choice, Quot.sound]` only) -/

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
      simp only [addedRecCtorsOkIdx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add] at hchk
      cases hloop : checkDeclsTrieFinalLoop ClaimVerify.claimKernelFuel pre ev
          (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) ds with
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
          have hcaps0 := FinalCapsMatch.mkFinalEnv hag0
          have hnlaEnd : NoLateAux (mkFinalTrie planned) planned.length :=
            NoLateAux.of_bound (fun _ _ _ hf => mkFinalTrie_bound planned hf)
          obtain ⟨htEq, _, _, hag', _, _, _, _, _⟩ :=
            checkDeclsTrieFinalLoop_envModelT (V := V) hinv hag0 hnlaEnd hcaps0
              RecCtorsResolved.empty (PrimEnableValid.none _) EnvModelT.empty hloop
          intro k
          rw [htEq]
          have hidx := hag' k
          rw [← hidx]
          unfold finalFind? indexedFind?
          dsimp only [mkFinalEnv]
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

end IxCCAiur.IxVM.Soundness
