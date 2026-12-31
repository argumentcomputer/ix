import IxCCAiur.IxVM.PureSoundness
import IxCCAiur.CompiledCert
import IxCCAiur.CompressionIntrinsics

/-! # Compiled-Circuit Soundness Bridges for IxVM (`IxCCAiur.IxVM.Soundness`) -/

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

/-! ## Section 3: End-to-End Compiled Circuit Soundness (`CompiledCert.TypedCert` × `IxCK`) -/

/-- **General compiled-circuit-to-kernel soundness bridge (`CompiledCert.TypedCert`)**:
for any certified `IxCCAiur` typed artifact (`cert`) over Goldilocks whose trace
rows pass `cert.plan.checkMemo` on public claim-digest field elements `as`
(e.g., 16-word `[w0, ..., w15]` for `IxVM::verify_claim` or 8-word `[w0, ..., w7]`
for diagnostic slices) with unboxed output `.field 1`, if source acceptance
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
any trace rows accepted by `cert.plan.checkMemo` on Goldilocks public claim-digest
words `as` (e.g., 16 words `[d0..d15]` for `IxVM::verify_claim`, or 8 words `[d0..d7]`
for diagnostic slices) compose `cert.accepted_assertOk_nat` directly with source
correspondence into `KernelAcceptedBundle V ev ds env` (`AcceptsRef`,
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
    {as : List G} {result : Aiur.Value G}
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
    (decoded : output.decode cert.compiled.specialized.program.enums = some result)
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : IxCC.SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true)
    {ClaimSpec : List Nat → Evidences .anon → List (Declaration .anon) → Env .anon → Prop}
    (hSrc : ∀ k v,
      IxCC.Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram)
        (i, as.map ZMod.val) k = .ok v →
      IxCC.Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) →
      ∃ ev ds env, ClaimSpec (as.map ZMod.val) ev ds env ∧
        AcceptsRef .verified ev ds env) :
    ∃ ev ds env,
      ClaimSpec (as.map ZMod.val) ev ds env ∧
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
    (as := [d0, d1, d2, d3, d4, d5, d6, d7])
    valid signed rooted outside bound checked arguments decoded hcov hshape
    (ClaimSpec := fun _ ev ds _ =>
      ev = [] ∧ ds = buildSliceDecls d0.val d1.val d2.val d3.val d4.val d5.val d6.val d7.val)
    (fun k v hk hobs => by
      obtain ⟨env, hacc⟩ := entryCheckSlice_acceptsRef _ _ _ _ _ _ _ _ (hSlice k v hk hobs)
      exact ⟨[], buildSliceDecls d0.val d1.val d2.val d3.val d4.val d5.val d6.val d7.val,
        env, ⟨rfl, rfl⟩, hacc⟩)
  obtain ⟨ev, ds, env, ⟨rfl, rfl⟩, hbundle⟩ := hgen
  exact ⟨env, hbundle⟩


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

end IxCCAiur.IxVM.Soundness
