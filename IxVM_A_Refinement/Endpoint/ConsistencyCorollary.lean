import IxVM_A_Refinement.Endpoint.ComposedResidual
import IxVM_A_Refinement.StatementRel.BoolInhabit
import IxVM_A_Refinement.StatementRel.ReadsMono
import IxCK.Kernel.SetTheory.FiniteChain
import Ix.IxVM_A.Consistency.ReadsKeys
import Ix.IxVM_A.Consistency.Restrict
import Ix.Cert.CompileCorrectProof
import Ix.Cert.ReadingKeys
import IxCK.Kernel.Audit.Axioms
import Tests.Ix.Kernel.ModelLaws

/-!
# End-to-end consistency corollaries, anti-vacuity, and compiler composition

This module packages the unconditional zero-argument theorem
`IxVM.Refinement.Endpoint.circuitComposed : IxVM.Consistency.CircuitComposed`
into consumer-facing corollaries and verification checks:

1. **Circuit-level `no-False` and `SeedsInhabited` corollaries**:
   * `circuitComposed_selfHashed`, `circuitComposed_no_False`, and
     `circuitComposed_seeds_inhabited` lift `ComposedSpec.selfHashed`,
     `ComposedSpec.seeds_not_false`, and `ComposedSpec.seeds_inhabited` to the
     circuit level directly from `circuitComposed`, parametric in any
     `Ix.Kernel.SetTheory W`.
   * `circuitComposed_no_False_VSet` and `circuitComposed_seeds_inhabited_VSet`
     instantiate the `SetTheory` parameter concretely on the pure-Lean Aczel
     set universe `Ix.Kernel.VSet.{u}` (`IxCK/Kernel/SetTheory/FiniteChain.lean`)
     under `Ix.Kernel.VSet.OmegaUniverses.{u}` (the exact set-theoretic
     assumption equivalent to Carneiro's `OmegaInaccessibles` in
     `Models/SetTheory/IxSetTheoryModel/Carneiro.lean`).  Every finite prefix
     `FiniteSetTheory n` of that axiom interface is unconditionally inhabited
     in Lean's universe hierarchy (`VSet.finiteSetTheory0` .. `VSet.finiteSetTheory4`).
   * `circuitComposed_recursorFidelity` ties non-basis recursors in the
     claimed environment to their raw rules and major premises. At the
     same address and role table, different rule headers imply a collision
     between bytes hashed in the two installations.

2. **Kernel-checked conditional anti-vacuity lemmas**:
   * `emptyEnv_has_model` shows that `Ix.Kernel.Model` is non-vacuously
     inhabited on valid environments.
   * `no_model_of_proof_of_False` and `badEnvFalse_no_model` show that no
     `Ix.Kernel.Model` exists for any environment containing a constant of type
     `False`.
   * `no_model_of_alias_False` and `badEnvAliasFalse_no_model` show that no
     `Ix.Kernel.Model` exists for an environment containing a definition
     `P : Prop := False` together with a constant `t : P` (exercising both
     `Model.defn_value` and `Model.false_empty`, not merely syntactic absence
     of `False`).
   * `consistentReadOver_no_alias_False` lifts that refutation directly to the
     `ConsistentReadOver` conclusion of `CircuitComposed`.
   * `no_model_of_natRec_false_env`, `consistentReadOver_no_natRec_false`, and
     `circuitComposed_no_natRec_false` lift the `Nat.rec` ι-reduction
     anti-vacuity (`P := Nat.rec (fun _ => Prop) False (fun _ _ => T) 0; t : P`)
     from `Tests.Ix.Kernel.ModelLaws` directly through `CircuitComposed`,
     exercising `Model.iota_rule` in addition to `Model.defn_value` and
     `Model.false_empty`.

3. **Thin `compileCorrect` ↔ `ReadsIn` composition adapter**:
   * `selfHashed_of_compileReport` combines `Ix.Cert.compileAuthentic` with an
     admitted binding to produce a `SelfHashed` reader view for `CircuitComposed`.
   * `readsIn_agree_of_compat` shows that any two agreeing `(store, blob)` pairs
     determine the same reading up to `SameReading` (`ReadsIn.mono` +
     `ReadsIn.functional`).
   * `noCollision_agrees_with_view` shows that in the collision-free branch of
     `ComposedSpec`, the binding run hashed the exact bytes of the view's role
     binding and admitted the exact same role table, every record and blob loaded
     by either run agrees byte-for-byte with the view on their overlap, and
     `ReadsIn` over `(storeOver E₀ R, blobOver E₀ R)` agrees with `Reads` over
     `V.env` up to `SameReading`.
   * `compileCorrect_circuitComposed_bridge` composes
     `Ix.Cert.ReaderStreamsTrace.compileCorrect` with
     `IxVM.Refinement.Endpoint.circuitComposed` over the compiled artifact's
     view.

## Remaining non-certified boundaries (TCB)

The formal theorems here cover the Lean-level Aiur circuit semantics
(`CircuitSound`), the IxVM program (`IxVM_A.source`), the Ixon reading (`ReadsIn`),
the kernel model (`Ix.Kernel.Model`), and the pure certified compiler
(`Ix.Cert.compileReport`).  The following remain outside the formal theorem:
* Rust lowering to Multi-STARK, STARK/FRI/LogUp cryptographic soundness,
  proof-compression circuits/keys, and the `aiur⟦⟧` DSL elaborators;
* exporter runtime obligations (`Physical.Prepared.DepthCertified`,
  `WellFormedActivation`, `cfg.bits ≤ 24`) and host `Claim.de`/Ixon codec parity with Rust;
* Rust BLAKE3 vs pure Lean `Address.blake3Pure` (`@[implemented_by]`);
* post-compile binder-data section attachment (`Ix.CompileM.compileCertified` /
  `RecordSections`), which produces sectioned records whose content addresses
  differ from bare `compileReport` records (when verified by `CircuitComposed`,
  the theorem applies directly to the sectioned view);
* existence of a full ω-chain of Grothendieck universes (`Ix.Kernel.SetTheory W`
  / `VSet.OmegaUniverses` / Mathlib `OmegaInaccessibles`), which is equivalent
  to Lean's own consistency strength.
-/

universe u v

namespace IxVM.Refinement.Endpoint

open IxVM.Consistency
open IxVM.Refinement (View Digest packDigest Hashed CircuitSound)
open Aiur.Generic.SourceSemantics (Call)
open Ix (Claim)
open Ix.Kernel (SetTheory VSet)

/-! ## 1. Concrete single-set-theory inhabitation and circuit-level `no-False` corollaries -/

open Ix.Kernel.SetTheory in
/-- **`SeedsInhabited` instantiated at one set theory `W`**: the claimed
environment has a model in `W`, and for each constant address a seed covers,
the stored constant `ci` is a pinned basis constant or `KeptIn`, and in every
model in `W`, at every level assignment, `ci`'s type denotes a set inhabited by
`ci`'s value. -/
def SeedsInhabitedIn (W : Type v) [SetTheory W] (calls : List (Call IxVM_A.F))
    (t : Ix.Kernel.RoleTable) (R : Ixon.Env) (seeds : List Address) : Prop :=
  ∃ (E₀ : Ixon.Env) (env : Ix.Kernel.Env .anon), LoadedBy calls E₀ ∧
    Nonempty (Ix.Kernel.Model W (claimedEnv env)) ∧
    ∀ a ∈ seeds, ∀ a', SeedConstant E₀ a a' →
      ∃ ci, env.find? (keyOf t a') = some ci ∧
        (PinnedBasis ci ∨ KeptIn t (storeOver E₀ R) (blobOver E₀ R) a' ci) ∧
        ∀ (M : Ix.Kernel.Model W (claimedEnv env)) (φ : Ix.Kernel.LevelParam → Nat)
          (ρ : Ix.Kernel.BVarIdx → W),
          ∃ T, Ix.Kernel.Denotes M.cval (claimedEnv env) φ ρ ci.toConstantVal.type T ∧
            M.cval ci.name φ ∈ˢ T

/-- Specialize `SeedsInhabited` to a concrete set theory `W`. -/
theorem seedsInhabitedIn_of (W : Type v) [SetTheory W] {calls : List (Call IxVM_A.F)}
    {t : Ix.Kernel.RoleTable} {R : Ixon.Env} {seeds : List Address}
    (h : SeedsInhabited.{v} calls t R seeds) : SeedsInhabitedIn W calls t R seeds := by
  obtain ⟨E₀, env, hload, hmodel, hseeds⟩ := h
  refine ⟨E₀, env, hload, hmodel W, fun a ha a' ha' => ?_⟩
  obtain ⟨ci, hfind, hprov, hinh⟩ := hseeds a ha a' ha'
  exact ⟨ci, hfind, hprov, fun M φ ρ => hinh W M φ ρ⟩

/-- **Circuit-level composed soundness over a `SelfHashed` view**: for any
accepted binding proof and accepted in-scope typing proof sharing the table
address `a`, either the runs exhibited a `GenuineCollision` against the view,
claims, and committed footprint, or the binding table admits and validates on
all 80 groups and `ConsistentReadOver` holds for the typing run's seeds. -/
theorem circuitComposed_selfHashed :
    CircuitSound fun callsB dB =>
      CircuitSound fun callsA dA =>
        ∀ (bytesB : ByteArray) (spec a : Address), Claim.de bytesB = .ok (.binding spec a) →
          packDigest (Address.blake3Pure bytesB) = dB →
          ∀ (bytesA : ByteArray) (cA : Claim), Claim.de bytesA = .ok cA →
            packDigest (Address.blake3Pure bytesA) = dA → InScopeTyping cA →
            ∀ ctx, cA.context? = some ctx → ctx.binding = a →
              ∀ (V : View) (seeds : List Address), ClaimSeeds cA V seeds → SelfHashed V →
                GenuineCollision V (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB) ∨
                  ComposedWith.{u} (fun t R envT => ConsistentReadOver.{u} callsA t R envT seeds)
                    callsB a := by
  refine circuitSound_mono (fun callsB dB hA => ?_) circuitComposed.{u}
  refine circuitSound_mono (fun callsA dA hSpec => ?_) hA
  intro bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hs hV
  exact hSpec.selfHashed deB dgB deA dgA hsc hctx hba hs hV

/-- **Circuit-level `no-False` corollary**, parametric in any `Ix.Kernel.SetTheory W`:
if the IxVM circuit accepts a `binding spec a` claim and an in-scope typing
claim under `a`, over any `SelfHashed` view of its seeds, then either the two
runs exhibited a `GenuineCollision` or the binding table is valid and the
claimed environment is consistent with no covered seed stored or declared with
type `False` (`SeedsNotFalse`). -/
theorem circuitComposed_no_False (W : Type u) [SetTheory W] :
    CircuitSound fun callsB dB =>
      CircuitSound fun callsA dA =>
        ∀ (bytesB : ByteArray) (spec a : Address), Claim.de bytesB = .ok (.binding spec a) →
          packDigest (Address.blake3Pure bytesB) = dB →
          ∀ (bytesA : ByteArray) (cA : Claim), Claim.de bytesA = .ok cA →
            packDigest (Address.blake3Pure bytesA) = dA → InScopeTyping cA →
            ∀ ctx, cA.context? = some ctx → ctx.binding = a →
              ∀ (V : View) (seeds : List Address), ClaimSeeds cA V seeds → SelfHashed V →
                GenuineCollision V (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB) ∨
                  ComposedWith.{u} (fun t R _ => SeedsNotFalse callsA t R seeds) callsB a := by
  refine circuitSound_mono (fun callsB dB hA => ?_) circuitComposed_selfHashed.{u}
  refine circuitSound_mono (fun callsA dA hSpec => ?_) hA
  intro bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hs hV
  exact (hSpec bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hs hV).imp_right
    (ComposedWith.imp fun _ _ _ hr => ConsistentReadOver.seeds_not_false W hr)

/-- **Circuit-level `SeedsInhabited` corollary**: for any accepted pair of
binding and typing claims over a `SelfHashed` view, either the runs exhibited a
`GenuineCollision` or every covered seed's stored type is inhabited in every
`SetTheory` model of the claimed environment. -/
theorem circuitComposed_seeds_inhabited :
    CircuitSound fun callsB dB =>
      CircuitSound fun callsA dA =>
        ∀ (bytesB : ByteArray) (spec a : Address), Claim.de bytesB = .ok (.binding spec a) →
          packDigest (Address.blake3Pure bytesB) = dB →
          ∀ (bytesA : ByteArray) (cA : Claim), Claim.de bytesA = .ok cA →
            packDigest (Address.blake3Pure bytesA) = dA → InScopeTyping cA →
            ∀ ctx, cA.context? = some ctx → ctx.binding = a →
              ∀ (V : View) (seeds : List Address), ClaimSeeds cA V seeds → SelfHashed V →
                GenuineCollision V (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB) ∨
                  ComposedWith.{u} (fun t R _ => SeedsInhabited.{u} callsA t R seeds) callsB a := by
  refine circuitSound_mono (fun callsB dB hA => ?_) circuitComposed_selfHashed.{u}
  refine circuitSound_mono (fun callsA dA hSpec => ?_) hA
  intro bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hs hV
  exact (hSpec bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hs hV).imp_right
    (ComposedWith.imp fun _ _ _ hr => ConsistentReadOver.seeds_inhabited hr)

/-- **Concrete `VSet` (pure-Lean ZF-set) `no-False` corollary of `circuitComposed`**:
given an ω-chain of Grothendieck universes in `VSet.{u}` (`VSet.OmegaUniverses`),
no `SetTheory` parameter remains — accepted binding and typing proofs either
exhibit a `GenuineCollision` or establish `SeedsNotFalse`. -/
theorem circuitComposed_no_False_VSet (hΩ : VSet.OmegaUniverses.{u}) :
    CircuitSound fun callsB dB =>
      CircuitSound fun callsA dA =>
        ∀ (bytesB : ByteArray) (spec a : Address), Claim.de bytesB = .ok (.binding spec a) →
          packDigest (Address.blake3Pure bytesB) = dB →
          ∀ (bytesA : ByteArray) (cA : Claim), Claim.de bytesA = .ok cA →
            packDigest (Address.blake3Pure bytesA) = dA → InScopeTyping cA →
            ∀ ctx, cA.context? = some ctx → ctx.binding = a →
              ∀ (V : View) (seeds : List Address), ClaimSeeds cA V seeds → SelfHashed V →
                GenuineCollision V (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB) ∨
                  ComposedWith.{u + 1} (fun t R _ => SeedsNotFalse callsA t R seeds) callsB a :=
  @circuitComposed_no_False.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)

/-- **Concrete `VSet` `SeedsInhabited` corollary of `circuitComposed`**: given
`VSet.OmegaUniverses.{u}`, every covered seed's stored type is inhabited in
every `VSet.{u}` model of the claimed environment, and one exists. -/
theorem circuitComposed_seeds_inhabited_VSet (hΩ : VSet.OmegaUniverses.{u}) :
    CircuitSound fun callsB dB =>
      CircuitSound fun callsA dA =>
        ∀ (bytesB : ByteArray) (spec a : Address), Claim.de bytesB = .ok (.binding spec a) →
          packDigest (Address.blake3Pure bytesB) = dB →
          ∀ (bytesA : ByteArray) (cA : Claim), Claim.de bytesA = .ok cA →
            packDigest (Address.blake3Pure bytesA) = dA → InScopeTyping cA →
            ∀ ctx, cA.context? = some ctx → ctx.binding = a →
              ∀ (V : View) (seeds : List Address), ClaimSeeds cA V seeds → SelfHashed V →
                GenuineCollision V (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB) ∨
                  ComposedWith.{u + 1}
                    (fun t R _ => @SeedsInhabitedIn VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
                      callsA t R seeds)
                    callsB a := by
  refine @circuitSound_mono _ _ (fun callsB dB hA => ?_) (@circuitComposed_seeds_inhabited.{u + 1})
  refine @circuitSound_mono _ _ (fun callsA dA hSpec => ?_) hA
  intro bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hs hV
  exact (hSpec bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hs hV).imp_right
    (ComposedWith.imp fun _ _ _ hr =>
      @seedsInhabitedIn_of.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) _ _ _ _ hr)

/-! ## 2. Kernel-checked conditional anti-vacuity lemmas -/

/-- **Positive non-vacuity of `Ix.Kernel.Model`**: the empty environment has a
model in every `SetTheory V`.  Together with the refutations below, this shows
that `Nonempty (Ix.Kernel.Model V env)` is neither vacuously true nor vacuously
false. -/
theorem emptyEnv_has_model {md : Ix.Kernel.Mode} (V : Type u) [SetTheory V] :
    Nonempty (Ix.Kernel.Model V (⟨[]⟩ : Ix.Kernel.Env md)) := by
  refine ⟨{
    cval := fun _ _ => Ix.Kernel.SetTheory.empty
    mem := fun _ hc => nomatch hc
    false_empty := fun _ _ _ h => by cases h with | const hf _ => cases hf
    eq_equality := fun _ _ _ _ _ _ _ h => by cases h with | const hf _ => cases hf
    punit_unit := fun _ _ _ _ _ _ _ _ _ _ h => by cases h with | const hf _ => cases hf
    defn_value := fun _ _ _ hc => nomatch hc
    iota_rule := fun _ _ _ _ _ _ hf => nomatch hf
    unit_like := fun _ _ _ hf => nomatch hf
    proj_law := fun _ _ _ _ _ _ hf => nomatch hf
    proj_type := fun _ _ _ hf => by simp [Ix.Kernel.Env.findProj?, Ix.Kernel.Env.find?] at hf
    eta_fn := fun _ _ _ _ hf => nomatch hf
    lit_ops := ⟨(fun _ _ _ hf => nomatch hf), (fun _ _ _ _ _ _ hf => nomatch hf),
      (fun _ _ _ _ _ _ hf => nomatch hf)⟩
    nat_add := fun _ _ _ hf => nomatch hf
    graded := fun _ hc => nomatch hc
    cval_params := fun _ _ hf => nomatch hf
  }⟩

/-- **Anti-vacuity (direct `t : False`)**: no `Ix.Kernel.Model` exists in any
`SetTheory V` for an environment containing a constant of type `False`. -/
theorem no_model_of_proof_of_False {md : Ix.Kernel.Mode} (V : Type u) [SetTheory V]
    {env : Ix.Kernel.Env md} {ci : Ix.Kernel.ConstantInfo md}
    (hci : ci ∈ env.consts) (hty : ci.toConstantVal.type = .const Ix.Kernel.falseName []) :
    IsEmpty (Ix.Kernel.Model V env) :=
  ⟨fun M => M.consistent ci hci hty⟩

/-- **Anti-vacuity (aliased `P := False; t : P`)**: no `Ix.Kernel.Model` exists
in any `SetTheory V` for an environment that defines `P := False` (with zero
level parameters) and contains a constant `t : P`.  This exercises both
`Model.defn_value` (δ) and `Model.false_empty`, showing that semantic models
cannot satisfy a false alias by reinterpreting `P` as `True`. -/
theorem no_model_of_alias_False {md : Ix.Kernel.Mode} (V : Type u) [SetTheory V]
    {env : Ix.Kernel.Env md} {pName : Ix.Kernel.Key md} {cvP : Ix.Kernel.ConstantVal md}
    {hint : Ix.Kernel.ReducibilityHint} {ciT : Ix.Kernel.ConstantInfo md}
    (hfindP : env.find? pName = some (.defnInfo cvP (.const Ix.Kernel.falseName []) hint))
    (hlpsP : cvP.levelParams = [])
    (hciT : ciT ∈ env.consts) (htyT : ciT.toConstantVal.type = .const pName []) :
    IsEmpty (Ix.Kernel.Model V env) := by
  refine ⟨fun M => ?_⟩
  let φ : Ix.Kernel.LevelParam → Nat := fun _ => 0
  let ρ : Ix.Kernel.BVarIdx → V := fun _ => Ix.Kernel.SetTheory.empty
  obtain ⟨T, hDenT, hmem⟩ := M.mem ciT hciT φ ρ
  rw [htyT] at hDenT
  have hDenP : Ix.Kernel.Denotes M.cval env φ ρ (.const pName [])
      (M.cval pName (Ix.Kernel.Level.substFn φ cvP.levelParams [])) :=
    Ix.Kernel.Denotes.const hfindP (by simp [Ix.Kernel.ConstantInfo.toConstantVal, hlpsP])
  have hTeq : T = M.cval pName (Ix.Kernel.Level.substFn φ cvP.levelParams []) :=
    Ix.Kernel.Denotes_functional hDenT hDenP
  have hparams : M.cval pName (Ix.Kernel.Level.substFn φ cvP.levelParams []) = M.cval pName φ :=
    M.cval_params pName _ hfindP _ φ
      (fun p hp => by simp only [Ix.Kernel.ConstantInfo.toConstantVal, hlpsP] at hp; cases hp)
  have hmemP : Ix.Kernel.ConstantInfo.defnInfo cvP (.const Ix.Kernel.falseName []) hint ∈ env.consts :=
    List.mem_of_find?_eq_some hfindP
  have hnameP : cvP.name = pName := by
    have h := List.find?_some hfindP
    simpa [Ix.Kernel.ConstantInfo.name, Ix.Kernel.ConstantInfo.toConstantVal] using h
  have hDenFalse : Ix.Kernel.Denotes M.cval env φ ρ (.const Ix.Kernel.falseName [])
      (M.cval cvP.name φ) :=
    M.defn_value cvP (.const Ix.Kernel.falseName []) hint hmemP φ ρ
  have hEmpty : M.cval cvP.name φ = Ix.Kernel.SetTheory.empty :=
    M.false_empty φ ρ (M.cval cvP.name φ) hDenFalse
  rw [hTeq, hparams, ← hnameP, hEmpty] at hmem
  exact Ix.Kernel.SetTheory.not_mem_empty _ hmem

/-- Concrete witness environment containing `False` and an axiom `t : False`. -/
def badEnvFalse : Ix.Kernel.Env .anon :=
  let tKey : Ix.Kernel.Key .anon := .id ⟨ByteArray.mk #[1]⟩
  ⟨[.axiomInfo ⟨tKey, [], .const Ix.Kernel.falseName []⟩,
    .indInfo ⟨Ix.Kernel.falseName, [], .sort .zero⟩ {}]⟩

/-- Concrete witness environment containing `False`, `def P : Prop := False`,
and `axiom t : P`. -/
def badEnvAliasFalse : Ix.Kernel.Env .anon :=
  let pKey : Ix.Kernel.Key .anon := .id ⟨ByteArray.mk #[2]⟩
  let tKey : Ix.Kernel.Key .anon := .id ⟨ByteArray.mk #[3]⟩
  ⟨[.axiomInfo ⟨tKey, [], .const pKey []⟩,
    .defnInfo ⟨pKey, [], .sort .zero⟩ (.const Ix.Kernel.falseName []) .abbrev,
    .indInfo ⟨Ix.Kernel.falseName, [], .sort .zero⟩ {}]⟩

/-- **Concrete anti-vacuity control 1**: `badEnvFalse` (`t : False`) has no model
in any `SetTheory V`. -/
theorem badEnvFalse_no_model (V : Type u) [SetTheory V] :
    IsEmpty (Ix.Kernel.Model V badEnvFalse) :=
  no_model_of_proof_of_False V (List.mem_cons_self ..) rfl

/-- **Concrete anti-vacuity control 2**: `badEnvAliasFalse` (`P := False; t : P`)
has no model in any `SetTheory V`. -/
theorem badEnvAliasFalse_no_model (V : Type u) [SetTheory V] :
    IsEmpty (Ix.Kernel.Model V badEnvAliasFalse) := by
  let pKey : Ix.Kernel.Key .anon := .id ⟨ByteArray.mk #[2]⟩
  have hfindP : badEnvAliasFalse.find? pKey =
      some (.defnInfo ⟨pKey, [], .sort .zero⟩ (.const Ix.Kernel.falseName []) .abbrev) := by
    simp only [badEnvAliasFalse, pKey, Ix.Kernel.Env.find?, List.find?,
      Ix.Kernel.ConstantInfo.name, Ix.Kernel.ConstantInfo.toConstantVal]
    rfl
  exact no_model_of_alias_False V hfindP rfl (List.mem_cons_self ..) rfl

/-- **Anti-vacuity on `ConsistentReadOver`**: in any `SetTheory W`, no claimed
environment witnessed by `ConsistentReadOver` can contain both a non-auxiliary
definition `P := False` (zero level parameters) and any claimed constant `t : P`
(even though `P`'s type is `Sort 0`, not `False`). -/
theorem consistentReadOver_no_alias_False (W : Type u) [SetTheory W]
    {calls : List (Call IxVM_A.F)} {t : Ix.Kernel.RoleTable} {R : Ixon.Env}
    {envT : Ix.Kernel.Env .anon} {seeds : List Address}
    (h : ConsistentReadOver.{u} calls t R envT seeds) :
    ∃ (E₀ : Ixon.Env) (env : Ix.Kernel.Env .anon), LoadedBy calls E₀ ∧
      ∀ (aP : Address) (cvP : Ix.Kernel.ConstantVal .anon) (hint : Ix.Kernel.ReducibilityHint)
        (ciT : Ix.Kernel.ConstantInfo .anon),
        env.find? (keyOf t aP) = some (.defnInfo cvP (.const Ix.Kernel.falseName []) hint) →
        cvP.levelParams = [] →
        ciT ∈ (claimedEnv env).consts →
        ciT.toConstantVal.type = .const (keyOf t aP) [] →
        False := by
  obtain ⟨E₀, env, hload, -, -, -, -, hmodel⟩ := h
  refine ⟨E₀, env, hload, fun aP cvP hint ciT hfindP hlpsP hciT htyT => ?_⟩
  have hNotAux : ∀ k d, keyOf t aP ≠ .aux k d := by
    intro k d hk
    rcases keyOf_cases t aP with ⟨h1, -⟩ | ⟨r, -, h1⟩ <;> rw [h1] at hk <;> cases hk
  have hfindClaimed : (claimedEnv env).find? (keyOf t aP) =
      some (.defnInfo cvP (.const Ix.Kernel.falseName []) hint) := by
    rw [claimedEnv_find? (keptKey_of_not_aux hNotAux)]
    exact hfindP
  obtain ⟨M⟩ := hmodel W
  exact (no_model_of_alias_False W hfindClaimed hlpsP hciT htyT).false M

private theorem find?_of_mem_nodup {env : Ix.Kernel.Env .anon}
    (hnd : (env.consts.map (·.name)).Nodup) {ci : Ix.Kernel.ConstantInfo .anon}
    (hci : ci ∈ env.consts) : env.find? ci.name = some ci := by
  cases hf : env.find? ci.name with
  | none =>
    exfalso
    unfold Ix.Kernel.Env.find? at hf
    have hnone := List.find?_eq_none.mp hf ci hci
    simp at hnone
  | some ci' =>
    have heq : ci' = ci := eq_of_name_eq hnd
      (Ix.Kernel.Semantics.Env.find?_mem hf) hci (Ix.Kernel.Semantics.Env.find?_name hf)
    rw [heq]

open Ix.Kernel Ix.Kernel.SetTheory Ix.Kernel.SetModel Tests.Ix.Kernel.ModelLaws in
/-- **Anti-vacuity (ι on `Nat.rec`)**: in any `SetTheory W`, no environment storing
the pinned `Nat` block (`natRecA`, `natZeroA`, `natSuccA`), a proposition `kT : Prop`,
a definition `P := Nat.rec.{1} (fun _ : Nat => Prop) False (fun _ _ => kT) 0`, and a
constant of type `P` has an `Ix.Kernel.Model W`. -/
theorem no_model_of_natRec_false_env (W : Type u) [SetTheory W] {env : Env .anon}
    (hfR : env.find? natRecName = some natRecA)
    (hfZ : env.find? natZeroName = some natZeroA)
    (hfS : env.find? natSuccName = some natSuccA)
    {kT : Key .anon} {ciT : ConstantInfo .anon}
    (hfT : env.find? kT = some ciT) (hTty : ciT.toConstantVal.type = .sort .zero)
    {cvP : ConstantVal .anon} {hint : ReducibilityHint} {a b c : BinderMeta}
    (hfP : env.find? cvP.name = some (.defnInfo cvP (pValue kT a b c) hint))
    {ciB : ConstantInfo .anon} (hciB : ciB ∈ env.consts)
    (htyB : ciB.toConstantVal.type = .const cvP.name []) :
    IsEmpty (Ix.Kernel.Model W env) := by
  refine ⟨fun M => ?_⟩
  obtain ⟨dR, mR₁, mR₂, sR₁, sR₂, mR₃, mR₄, e, t₁, t₂, l₁, l₂, l₃, cp, fi, kk, et, pb, rl₁, hRA⟩ :=
    natRecA_shape
  rw [hRA] at hfR
  rw [natZeroA_shape] at hfZ
  obtain ⟨mS, hSA⟩ := natSuccA_shape
  rw [hSA] at hfS
  have hTname : ciT.name = kT := Ix.Kernel.Semantics.Env.find?_name hfT
  have hconst : ∀ {n : Key .anon} {ρ : BVarIdx → W} {X : W},
      Denotes M.cval env φ1 ρ (.const n []) X → X = M.cval n φ1 :=
    fun h => (den_const_nil h).1
  obtain ⟨TZ, hTZ, hZmem⟩ := M.mem _ (mem_of_find hfZ) φ1 (fun _ => empty)
  obtain ⟨hTZv, ciN, hfN, hpsN⟩ := den_const_nil hTZ
  have hZ0 : M.cval natZeroName φ1 ∈ˢ M.cval natName φ1 := by rw [← hTZv]; exact hZmem
  obtain ⟨TS, hTS, hSmem⟩ := M.mem _ (mem_of_find hfS) φ1 (fun _ => empty)
  obtain ⟨AS, BS, rfl, hAS, hBS, hPS⟩ := den_pi_inv hTS
  obtain rfl := hconst hAS
  have hSN : ∀ n, n ∈ˢ M.cval natName φ1 → app (M.cval natSuccName φ1) n ∈ˢ M.cval natName φ1 := by
    intro n hn
    rw [← hconst (hBS n hn)]
    exact app_mem_piR hSmem hn (fun hr x hx => by rw [← univ_zero]; exact hPS hr x hx)
  obtain ⟨TT, hTT, hTmem⟩ := M.mem _ (mem_of_find hfT) φ1 (fun _ => empty)
  rw [hTty] at hTT
  have hTv : M.cval kT φ1 ∈ˢ (univ 0 : W) := by
    have hTT' : TT = univ 0 := den_sort_inv hTT
    rw [← hTname, ← hTT']; exact hTmem
  have hval := M.defn_value _ _ hint (mem_of_find hfP) φ1 (fun _ => empty)
  obtain ⟨F₁, L, hPv, hF₁, hL⟩ := den_app_inv hval
  obtain ⟨F₂, Sv, rfl, hF₂, hSv⟩ := den_app_inv hF₁
  obtain ⟨F₃, Fv, rfl, hF₃, hFv⟩ := den_app_inv hF₂
  obtain ⟨Rv, Mv, rfl, hRv, hMv⟩ := den_app_inv hF₃
  have hFv0 : Fv = empty := M.false_empty _ _ _ hFv
  have hL0 : L = M.cval natZeroName φ1 := hconst (den_natLit_inv hL)
  have hRv' : Rv = M.cval natRecName (Level.substFn φ1 [BasisDSL.uN] [.succ .zero]) := by
    cases hRv with
    | @const _ _ _ _ hf _ => obtain rfl := Option.some.inj (hfR.symm.trans hf); rfl
  obtain ⟨happ, hmot⟩ := mot_facts (fun _ _ h => hconst h) hZ0 hMv
  obtain ⟨TR, hTR, -⟩ := M.mem _ (mem_of_find hfR) φ1 (fun _ => empty)
  obtain ⟨X₁, B₁, -, hX₁, hB₁, -⟩ := den_pi_inv hTR
  have hMvX₁ : Mv ∈ˢ X₁ := hmot rfl _ _ _ hX₁
  obtain ⟨X₂, B₂, -, hX₂, hB₂, -⟩ := den_pi_inv (hB₁ Mv hMvX₁)
  have hFvX₂ : Fv ∈ˢ X₂ := by rw [hFv0]; exact zero_mem (fun _ _ h => hconst h) hZ0 happ hX₂
  obtain ⟨X₃, _, -, hX₃, -, -⟩ := den_pi_inv (hB₂ Fv hFvX₂)
  have hsucc := fun {ρ' : BVarIdx → W} {s₁ s₂ : BinderMeta} {X : W}
      (hX : Denotes M.cval env φ1 (push Fv (push Mv ρ')) (succT s₁ s₂) X) =>
    succ_mem (fun _ _ h => hconst h) hZ0 (fun _ _ h => hconst h) hSN (fun _ _ h => hconst h) hTv
      happ hSv hX
  have hSvX₃ : Sv ∈ˢ X₃ := hsucc hX₃
  have hfits : Fits M.cval env φ1 (fun _ => empty)
      ((recT dR mR₁ mR₂ sR₁ sR₂ mR₃ mR₄).instantiateLevelParams [BasisDSL.uN] [.param BasisDSL.uN])
      [Mv, Fv, Sv] (push Sv (push Fv (push Mv (fun _ => empty))))
      (.forallE (.const natName []) (.app (.bvar 3) (.bvar 0)) mR₄) := by
    rw [instSelf1]
    exact .cons hX₁ hMvX₁ (.cons hX₂ hFvX₂ (.cons hX₃ hSvX₃ .nil))
  obtain ⟨H, hH, -, -, heq⟩ := M.iota_rule natRecName _ 3 3 _
    ⟨natZeroName, 0, cp, fi, zeroRhs e t₁ t₂ l₁ l₂ l₃, kk, et, pb⟩ hfR (by simp)
    ⟨natZeroName, [], .const natName []⟩ 0 0 hfZ
    [.param BasisDSL.uN] φ1 (fun _ => empty) _ (fun _ => empty) [Mv, Fv, Sv] []
    (.const natName []) _ _ mR₄ natName [] _ (M.cval natZeroName φ1) (M.cval natName φ1)
    rfl rfl rfl (Denotes.const hfR rfl) hfits rfl (den_const_nil_intro hfN hpsN)
    (den_const_nil_intro hfZ rfl) .nil hZ0 (fun _ => .nil) (fun _ => .nil)
  have heq' : app (app (app (app (M.cval natRecName
      (Level.substFn φ1 [BasisDSL.uN] [.param BasisDSL.uN])) Mv) Fv) Sv) (M.cval natZeroName φ1)
      = app (app (app H Mv) Fv) Sv := heq
  have hH' : Denotes M.cval env φ1 (fun _ => empty)
      ((zeroRhs e t₁ t₂ l₁ l₂ l₃).instantiateLevelParams [BasisDSL.uN]
        [.param BasisDSL.uN]) H := hH
  rw [instSelf1] at hH'
  obtain ⟨A₇, F₇, rfl, hA₇, hF₇, hP₇⟩ := den_lam_inv hH'
  have hMv₇ : Mv ∈ˢ A₇ := hmot rfl _ _ _ hA₇
  obtain ⟨A₈, F₈, hF₇e, hA₈, hF₈, hP₈⟩ := den_lam_inv (hF₇ Mv hMv₇)
  have hFv₈ : Fv ∈ˢ A₈ := by rw [hFv0]; exact zero_mem (fun _ _ h => hconst h) hZ0 happ hA₈
  obtain ⟨A₉, F₉, hF₈e, hA₉, hF₉, hP₉⟩ := den_lam_inv (hF₈ Fv hFv₈)
  have hSv₉ : Sv ∈ˢ A₉ := hsucc hA₉
  have hF₉e : F₉ Sv = Fv := den_bvar_inv (hF₉ Sv hSv₉)
  have hr₉ : regime φ1 l₃.pw ≠ 0 := fun h =>
    pt_ne_empty ((hP₉ h Sv hSv₉).symm.trans (hF₉e.trans hFv0))
  have hr₈ : regime φ1 l₂.pw ≠ 0 := fun h =>
    lamR_ne_pt hr₉ (hF₈e.symm.trans (hP₈ h Fv hFv₈))
  have hr₇ : regime φ1 l₁.pw ≠ 0 := fun h =>
    lamR_ne_pt hr₈ (hF₇e.symm.trans (hP₇ h Mv hMv₇))
  have hH0 : app (app (app (lamR (regime φ1 l₁.pw) A₇ F₇) Mv) Fv) Sv = empty := by
    rw [app_lamR_pos hr₇ hMv₇, hF₇e, app_lamR_pos hr₈ hFv₈, hF₈e, app_lamR_pos hr₉ hSv₉, hF₉e,
      hFv0]
  have hRR : M.cval natRecName (Level.substFn φ1 [BasisDSL.uN] [.succ .zero]) =
      M.cval natRecName (Level.substFn φ1 [BasisDSL.uN] [.param BasisDSL.uN]) :=
    M.cval_params _ _ hfR _ _ (fun p hp => by
      simp only [ConstantInfo.toConstantVal, List.mem_singleton] at hp
      subst hp
      rfl)
  have hP0 : M.cval cvP.name φ1 = empty := by
    rw [hPv, hL0, hRv', hRR, heq', hH0]
  obtain ⟨TB, hTB, hBmem⟩ := M.mem _ hciB φ1 (fun _ => empty)
  have hTB2 : Denotes M.cval env φ1 (fun _ => empty) ciB.toConstantVal.type TB := hTB
  rw [htyB] at hTB2
  have hTB' : TB = M.cval cvP.name φ1 := hconst hTB2
  rw [hTB', hP0] at hBmem
  exact not_mem_empty _ hBmem

/-- **Anti-vacuity (ι on `Nat.rec`) on `TableShape` + `ConsistentReadOver`**: in any
`SetTheory W`, the claimed environment witnessed by `ConsistentReadOver` over a valid
`TableShape` (which pins `BasisKind.natK`) cannot contain a proposition `kT : Prop`,
a definition `P := Nat.rec.{1} (fun _ : Nat => Prop) False (fun _ _ => kT) 0` at a
non-auxiliary key, and any claimed constant of type `P`. -/
theorem consistentReadOver_no_natRec_false (W : Type u) [SetTheory W]
    {calls : List (Call IxVM_A.F)} {t : Ix.Kernel.RoleTable} {R : Ixon.Env}
    {envT : Ix.Kernel.Env .anon} {seeds : List Address}
    (hshape : TableShape.{u} t (fun _ => True) R envT)
    (hcons : ConsistentReadOver.{u} calls t R envT seeds) :
    ∃ (E₀ : Ixon.Env) (env : Ix.Kernel.Env .anon), LoadedBy calls E₀ ∧
      ∀ (kT : Ix.Kernel.Key .anon) (ciT : Ix.Kernel.ConstantInfo .anon)
        (cvP : Ix.Kernel.ConstantVal .anon) (hint : Ix.Kernel.ReducibilityHint)
        (a b c : Ix.Kernel.BinderMeta) (ciB : Ix.Kernel.ConstantInfo .anon),
        (∀ k d, kT ≠ .aux k d) →
        env.find? kT = some ciT →
        ciT.toConstantVal.type = .sort .zero →
        (∀ k d, cvP.name ≠ .aux k d) →
        env.find? cvP.name = some (.defnInfo cvP (Tests.Ix.Kernel.ModelLaws.pValue kT a b c) hint) →
        ciB ∈ (claimedEnv env).consts →
        ciB.toConstantVal.type = .const cvP.name [] →
        False := by
  obtain ⟨E₀, env, hload, hnodup, hsub, -, -, hmodel⟩ := hcons
  have hNatMem : ∀ ci ∈ (Ix.Kernel.BasisKind.natK.declsA : List (Ix.Kernel.ConstantInfo .anon)),
      ci ∈ env.consts := fun ci hci => hsub ci (hshape.pins .natK ci hci)
  have hfindClaimedOfMem : ∀ {ci : Ix.Kernel.ConstantInfo .anon},
      ci ∈ env.consts → (∀ k d, ci.name ≠ .aux k d) →
      (claimedEnv env).find? ci.name = some ci := by
    intro ci hci hna
    rw [claimedEnv_find? (keptKey_of_not_aux hna)]
    exact find?_of_mem_nodup hnodup hci
  have hfR : (claimedEnv env).find? Ix.Kernel.natRecName = some Ix.Kernel.natRecA := by
    have hmem : Ix.Kernel.natRecA ∈ env.consts :=
      hNatMem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_singleton_self _))))
    have hname : (Ix.Kernel.natRecA : Ix.Kernel.ConstantInfo .anon).name = Ix.Kernel.natRecName := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRA⟩ :=
        Tests.Ix.Kernel.ModelLaws.natRecA_shape
      rw [hRA]; rfl
    rw [← hname]
    exact hfindClaimedOfMem hmem (by rw [hname]; exact Tests.Ix.Kernel.ModelLaws.roleKey_ne_aux _)
  have hfZ : (claimedEnv env).find? Ix.Kernel.natZeroName = some Ix.Kernel.natZeroA := by
    have hmem : Ix.Kernel.natZeroA ∈ env.consts :=
      hNatMem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hname : (Ix.Kernel.natZeroA : Ix.Kernel.ConstantInfo .anon).name = Ix.Kernel.natZeroName := by
      rw [Tests.Ix.Kernel.ModelLaws.natZeroA_shape]; rfl
    rw [← hname]
    exact hfindClaimedOfMem hmem (by rw [hname]; exact Tests.Ix.Kernel.ModelLaws.roleKey_ne_aux _)
  have hfS : (claimedEnv env).find? Ix.Kernel.natSuccName = some Ix.Kernel.natSuccA := by
    have hmem : Ix.Kernel.natSuccA ∈ env.consts :=
      hNatMem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hname : (Ix.Kernel.natSuccA : Ix.Kernel.ConstantInfo .anon).name = Ix.Kernel.natSuccName := by
      obtain ⟨_, hSA⟩ := Tests.Ix.Kernel.ModelLaws.natSuccA_shape
      rw [hSA]; rfl
    rw [← hname]
    exact hfindClaimedOfMem hmem (by rw [hname]; exact Tests.Ix.Kernel.ModelLaws.roleKey_ne_aux _)
  refine ⟨E₀, env, hload, fun kT ciT cvP hint a b c ciB hTk hfT hTty hPk hfP hciB htyB => ?_⟩
  have hfT' : (claimedEnv env).find? kT = some ciT := by
    rw [claimedEnv_find? (keptKey_of_not_aux hTk)]; exact hfT
  have hfP' : (claimedEnv env).find? cvP.name =
      some (.defnInfo cvP (Tests.Ix.Kernel.ModelLaws.pValue kT a b c) hint) := by
    rw [claimedEnv_find? (keptKey_of_not_aux hPk)]; exact hfP
  obtain ⟨M⟩ := hmodel W
  exact (no_model_of_natRec_false_env W hfR hfZ hfS hfT' hTty hfP' hciB htyB).false M

/-- **Circuit-level `Nat.rec` ι anti-vacuity corollary of `circuitComposed`**: in any
`SetTheory W`, for any accepted binding proof and in-scope typing proof sharing the
table address `a` over a `SelfHashed` view, either the runs exhibited a
`GenuineCollision` or the witnessed claimed environment cannot contain a proposition
`kT : Prop`, a definition `P := Nat.rec.{1} (fun _ : Nat => Prop) False (fun _ _ => kT) 0`
at a non-auxiliary key, and any claimed constant of type `P`. -/
theorem circuitComposed_no_natRec_false (W : Type u) [SetTheory W] :
    CircuitSound fun callsB dB =>
      CircuitSound fun callsA dA =>
        ∀ (bytesB : ByteArray) (spec a : Address), Claim.de bytesB = .ok (.binding spec a) →
          packDigest (Address.blake3Pure bytesB) = dB →
          ∀ (bytesA : ByteArray) (cA : Claim), Claim.de bytesA = .ok cA →
            packDigest (Address.blake3Pure bytesA) = dA → InScopeTyping cA →
            ∀ ctx, cA.context? = some ctx → ctx.binding = a →
              ∀ (V : View) (seeds : List Address), ClaimSeeds cA V seeds → SelfHashed V →
                GenuineCollision V (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB) ∨
                  ComposedWith.{u} (fun _ _ _ =>
                    ∃ (E₀ : Ixon.Env) (env : Ix.Kernel.Env .anon), LoadedBy callsA E₀ ∧
                      ∀ (kT : Ix.Kernel.Key .anon) (ciT : Ix.Kernel.ConstantInfo .anon)
                        (cvP : Ix.Kernel.ConstantVal .anon) (hint : Ix.Kernel.ReducibilityHint)
                        (a' b' c' : Ix.Kernel.BinderMeta) (ciB : Ix.Kernel.ConstantInfo .anon),
                        (∀ k d, kT ≠ .aux k d) →
                        env.find? kT = some ciT →
                        ciT.toConstantVal.type = .sort .zero →
                        (∀ k d, cvP.name ≠ .aux k d) →
                        env.find? cvP.name =
                          some (.defnInfo cvP (Tests.Ix.Kernel.ModelLaws.pValue kT a' b' c') hint) →
                        ciB ∈ (claimedEnv env).consts →
                        ciB.toConstantVal.type = .const cvP.name [] →
                        False) callsB a := by
  refine circuitSound_mono (fun callsB dB hA => ?_) circuitComposed_selfHashed.{u}
  refine circuitSound_mono (fun callsA dA hSpec => ?_) hA
  intro bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hs hV
  rcases hSpec bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hs hV with
    hCol | ⟨tb, t, R, envT, htb, hadm, hall, hloadB, hshape, hcons⟩
  · exact Or.inl hCol
  · exact Or.inr ⟨tb, t, R, envT, htb, hadm, hall, hloadB, hshape,
      consistentReadOver_no_natRec_false W hshape hcons⟩

/-! ## 3. Thin `compileCorrect` ↔ `ReadsIn` / `CircuitComposed` composition adapter -/

/-- **A compiled artifact paired with an admitted role binding yields a `SelfHashed`
view**, bridging `Ix.Cert.compileAuthentic` to `ComposedSpec.selfHashed`. -/
theorem selfHashed_of_compileReport {env : Ix.Environment} {ixe : Ixon.Env}
    {failures : Ix.Cert.Failures} {binding : Ix.Kernel.Admission.Binding}
    {t : Ix.Kernel.RoleTable} (trees : List Ix.AssumptionTree)
    (hcomp : Ix.Cert.compileReport env = .ok (ixe, failures))
    (hadmit : Ix.Kernel.Admission.admitBinding Address.admissionHash binding = .ok t) :
    SelfHashed ⟨{ ixe with roleBinding := some ⟨binding.address, binding.bytes⟩ }, trees⟩ := by
  have hauth := Ix.Cert.compileAuthentic env ixe (Ix.Cert.compile_eq_ok.mpr ⟨failures, hcomp⟩)
  have hbind : Address.blake3Pure binding.bytes = binding.address := by
    have ha := ((Ix.Kernel.Admission.admitBinding_ok_iff Address.admissionHash binding t).mp hadmit).authentic
    simpa [Address.admissionHash_eq] using ha
  refine ⟨fun a lc hlc => (hauth.1 a lc hlc).symm,
    fun a bytes hbl => (hauth.2 a bytes hbl).symm,
    fun rb hrb => ?_⟩
  cases hrb
  exact hbind

/-- **`ReadsIn` agrees across any two compatible `(store, blob)` pairs** under
an admitted role table: if `store₁` and `store₂` agree on overlapping addresses
and `blob₁` and `blob₂` agree on overlapping addresses, then any two readings
of an address `a` agree up to `SameReading` (`ReadsIn.mono` + `ReadsIn.functional`). -/
theorem readsIn_agree_of_compat {t : Ix.Kernel.RoleTable}
    (hroles : (t.bound.toList.map (·.1)).Nodup)
    {store₁ store₂ : Ix.Kernel.Reader.Store} {blob₁ blob₂ : Address → Option ByteArray}
    (hs : ∀ x c₁ c₂, store₁ x = some c₁ → store₂ x = some c₂ → c₁ = c₂)
    (hb : ∀ x b₁ b₂, blob₁ x = some b₁ → blob₂ x = some b₂ → b₁ = b₂)
    {a : Address} {ci₁ ci₂ : Ix.Kernel.ConstantInfo .anon}
    (h₁ : ReadsIn t store₁ blob₁ a ci₁) (h₂ : ReadsIn t store₂ blob₂ a ci₂) :
    SameReading ci₁ ci₂ := by
  let mergedStore : Ix.Kernel.Reader.Store := fun x => (store₁ x).orElse fun _ => store₂ x
  let mergedBlob : Address → Option ByteArray := fun x => (blob₁ x).orElse fun _ => blob₂ x
  have hs₁ : ∀ x c, store₁ x = some c → mergedStore x = some c := by
    intro x c hx; simp [mergedStore, hx]
  have hs₂ : ∀ x c, store₂ x = some c → mergedStore x = some c := by
    intro x c hx
    cases h1 : store₁ x with
    | none => simp [mergedStore, h1, hx]
    | some c₁ =>
      have heq := hs x c₁ c h1 hx
      simp [mergedStore, h1, heq]
  have hb₁ : ∀ x b, blob₁ x = some b → mergedBlob x = some b := by
    intro x b hx; simp [mergedBlob, hx]
  have hb₂ : ∀ x b, blob₂ x = some b → mergedBlob x = some b := by
    intro x b hx
    cases h1 : blob₁ x with
    | none => simp [mergedBlob, h1, hx]
    | some b₁ =>
      have heq := hb x b₁ b h1 hx
      simp [mergedBlob, h1, heq]
  exact ReadsIn.functional hroles (ReadsIn.mono hs₁ hb₁ h₁) (ReadsIn.mono hs₂ hb₂ h₂)

/-- **Collision-free agreement with a `SelfHashed` view**: when the combined
runs `callsA ++ callsB` exhibit no `GenuineCollision` against `V` (whose
`roleBinding` is `binding` at `a`, admitting as `t`):
1. the binding run's hashed table bytes `tb` equal `binding.bytes`, and its
   admitted table `t'` equals `t`;
2. `storeOver E₀ R` agrees with `recordOf V.env` on every overlapping address,
   and `blobOver E₀ R` agrees with `V.env.blobs.get?` on every overlapping address;
3. any `ReadsIn` witness over `(storeOver E₀ R, blobOver E₀ R)` agrees up to
   `SameReading` with any `Reads` witness over `V.env`. -/
theorem noCollision_agrees_with_view {V : View} {extra : List ByteArray}
    {callsA callsB : List (Call IxVM_A.F)} {E₀ R : Ixon.Env}
    {tb : ByteArray} {a : Address} {binding : Ix.Kernel.Admission.Binding}
    {t t' : Ix.Kernel.RoleTable}
    (hV : SelfHashed V)
    (hNoCol : ¬ GenuineCollision V extra (callsA ++ callsB))
    (hLoadA : LoadedBy callsA E₀) (hLoadB : LoadedBy callsB R)
    (hHashedTb : Hashed callsB tb)
    (hAdmitTb : Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨a, tb⟩ = .ok t')
    (hViewBind : V.env.roleBinding = some ⟨binding.address, binding.bytes⟩)
    (hBindAddr : binding.address = a)
    (hAdmitBind : Ix.Kernel.Admission.admitBinding Address.admissionHash binding = .ok t) :
    tb = binding.bytes ∧ t' = t ∧
      (∀ x c₁ c₂, storeOver E₀ R x = some c₁ → recordOf V.env x = some c₂ → c₁ = c₂) ∧
      (∀ x b₁ b₂, blobOver E₀ R x = some b₁ → V.env.blobs.get? x = some b₂ → b₁ = b₂) ∧
      (∀ x ci₁ ci₂, ReadsIn t (storeOver E₀ R) (blobOver E₀ R) x ci₁ → Reads t V.env x ci₂ →
        SameReading ci₁ ci₂) := by
  have hcA : ∀ c ∈ callsA, c ∈ callsA ++ callsB := fun c h => List.mem_append.mpr (Or.inl h)
  have hcB : ∀ c ∈ callsB, c ∈ callsA ++ callsB := fun c h => List.mem_append.mpr (Or.inr h)
  have hBytesEq : ∀ {held bytes : ByteArray},
      V.Preimage (Address.blake3Pure held) held →
      Hashed (callsA ++ callsB) bytes →
      Address.blake3Pure bytes = Address.blake3Pure held →
      bytes = held := by
    intro held bytes hpre hh heq
    exact Classical.byContradiction fun hne =>
      hNoCol (Or.inl ⟨held, bytes, Or.inl hpre, hh, hne, heq⟩)
  -- 1. Role binding bytes and table identity
  have hHashBind : Address.blake3Pure binding.bytes = a :=
    (hV.2.2 ⟨binding.address, binding.bytes⟩ hViewBind).trans hBindAddr
  have hHashTb : Address.blake3Pure tb = a := by
    have ha := ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ _).mp hAdmitTb).authentic
    simpa [Address.admissionHash_eq] using ha
  have hPreBind : V.Preimage (Address.blake3Pure binding.bytes) binding.bytes :=
    Or.inr (Or.inr (Or.inl ⟨⟨binding.address, binding.bytes⟩, hViewBind,
      (hV.2.2 ⟨binding.address, binding.bytes⟩ hViewBind).symm, rfl⟩))
  have hTbEq : tb = binding.bytes :=
    hBytesEq hPreBind (hashed_mono hcB hHashedTb) (hHashTb.trans hHashBind.symm)
  have hTableEq : t' = t := by
    have hbStruct : ({ address := a, bytes := tb } : Ix.Kernel.Admission.Binding) = binding := by
      cases binding with
      | mk addr bs =>
        simp only at hBindAddr hTbEq
        subst hBindAddr; subst hTbEq; rfl
    rw [hbStruct] at hAdmitTb
    rw [hAdmitBind] at hAdmitTb
    exact (Except.ok.inj hAdmitTb).symm
  -- 2. Record agreement for any environment loaded by `calls`
  have hRecAgree : ∀ {E : Ixon.Env}, LoadedBy (callsA ++ callsB) E →
      ∀ x c₁ c₂, recordOf E x = some c₁ → recordOf V.env x = some c₂ → c₁ = c₂ := by
    intro E hLoad x c₁ c₂ h1 h2
    unfold recordOf at h1 h2
    cases hE : E.consts.get? x with
    | none => rw [hE] at h1; cases h1
    | some lc₁ =>
      cases hVe : V.env.consts.get? x with
      | none => rw [hVe] at h2; cases h2
      | some lc₂ =>
        simp only [hE, Option.bind_some] at h1
        simp only [hVe, Option.bind_some] at h2
        have hHash1 := hLoad.1 x lc₁ hE
        have hHash2 := hV.1 x lc₂ hVe
        have hPre : V.Preimage (Address.blake3Pure lc₂.rawBytes) lc₂.rawBytes :=
          Or.inl ⟨lc₂, hHash2.symm ▸ hVe, rfl⟩
        have hRawEq : lc₁.rawBytes = lc₂.rawBytes :=
          hBytesEq hPre hHash1.1 (hHash1.2.trans hHash2.symm)
        rw [hRawEq] at h1
        exact Option.some.inj (h1.symm.trans h2)
  have hBlobAgreeEnv : ∀ {E : Ixon.Env}, LoadedBy (callsA ++ callsB) E →
      ∀ x b₁ b₂, E.blobs.get? x = some b₁ → V.env.blobs.get? x = some b₂ → b₁ = b₂ := by
    intro E hLoad x b₁ b₂ h1 h2
    have hHash1 := hLoad.2 x b₁ h1
    have hHash2 := hV.2.1 x b₂ h2
    have hPre : V.Preimage (Address.blake3Pure b₂) b₂ :=
      Or.inr (Or.inl (hHash2.symm ▸ h2))
    exact hBytesEq hPre hHash1.1 (hHash1.2.trans hHash2.symm)
  have hLoadA' : LoadedBy (callsA ++ callsB) E₀ :=
    ⟨fun a lc h => ⟨hashed_mono hcA (hLoadA.1 a lc h).1, (hLoadA.1 a lc h).2⟩,
     fun a b h => ⟨hashed_mono hcA (hLoadA.2 a b h).1, (hLoadA.2 a b h).2⟩⟩
  have hLoadB' : LoadedBy (callsA ++ callsB) R :=
    ⟨fun a lc h => ⟨hashed_mono hcB (hLoadB.1 a lc h).1, (hLoadB.1 a lc h).2⟩,
     fun a b h => ⟨hashed_mono hcB (hLoadB.2 a b h).1, (hLoadB.2 a b h).2⟩⟩
  have hStoreAgree : ∀ x c₁ c₂, storeOver E₀ R x = some c₁ → recordOf V.env x = some c₂ → c₁ = c₂ := by
    intro x c₁ c₂ h1 h2
    unfold storeOver at h1
    cases hE : recordOf E₀ x with
    | some c =>
      simp only [hE, Option.orElse_some, Option.some.injEq] at h1
      subst h1
      exact hRecAgree hLoadA' x c c₂ hE h2
    | none =>
      simp only [hE, Option.orElse_none] at h1
      exact hRecAgree hLoadB' x c₁ c₂ h1 h2
  have hBlobAgree : ∀ x b₁ b₂, blobOver E₀ R x = some b₁ → V.env.blobs.get? x = some b₂ → b₁ = b₂ := by
    intro x b₁ b₂ h1 h2
    unfold blobOver at h1
    cases hE : E₀.blobs.get? x with
    | some b =>
      simp only [hE, Option.orElse_some, Option.some.injEq] at h1
      subst h1
      exact hBlobAgreeEnv hLoadA' x b b₂ hE h2
    | none =>
      simp only [hE, Option.orElse_none] at h1
      exact hBlobAgreeEnv hLoadB' x b₁ b₂ h1 h2
  refine ⟨hTbEq, hTableEq, hStoreAgree, hBlobAgree, fun x ci₁ ci₂ hr₁ hr₂ => ?_⟩
  exact readsIn_agree_of_compat (roles_nodup_of_admitBinding hAdmitBind) hStoreAgree hBlobAgree hr₁ hr₂

/-- **End-to-end `compileCorrect` ↔ `CircuitComposed` composition bridge**:
given a Lean closure `sub` of `roots` in `env` compiled by `Ix.Cert.compileReport`
satisfying the `CompileCorrect` hypotheses (producing `Published ixe sub` and
`IxonCommutesCovering ixe sub t envQ` for `defaultBinding = .ok binding` and
`defaultTable = .ok t`), and given two accepted IxVM circuit proofs (one for
`binding` at `binding.address` and one for an in-scope typing claim `cA` whose
context binds `binding.address`, over the compiled artifact's view
`V = ⟨{ ixe with roleBinding := some binding }, trees⟩`):

Either the combined IxVM runs exhibited a `GenuineCollision` against `V`, the
claim bytes, and the committed images; **or**:
1. `Published ixe sub` and `IxonCommutesCovering ixe sub t envQ` hold from
   `Ix.Cert.ReaderStreamsTrace.compileCorrect`;
2. the IxVM binding run hashed the exact default binding bytes `binding.bytes`
   and admitted the exact same role table `t` (`defaultTable`), with a valid
   `TableShape` on all 80 groups;
3. `ConsistentReadOver callsA t R envT seeds` holds (so under any `SetTheory W`,
   `claimedEnv env` is consistent and `SeedsNotFalse` holds);
4. every `ReadsIn` witness over `(storeOver E₀ R, blobOver E₀ R)` agrees up to
   `SameReading` with `Reads t ixe` whenever `ixe` holds that record and its
   supporting block/blobs. -/
theorem compileCorrect_circuitComposed_bridge
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment}
    {ixe : Ixon.Env} {failures : Ix.Cert.Failures} {t : Ix.Kernel.RoleTable}
    {envQ : Ix.Kernel.Env .source} {binding : Ix.Kernel.Admission.Binding}
    (htable : Ix.Kernel.Reader.defaultTable = .ok t)
    (hbind : Ix.Kernel.Admission.defaultBinding = .ok binding)
    (hsource : Ix.Cert.SourceAcceptsQ Ix.Cert.blocksOf env roots sub ixe t envQ)
    (hcomp : Ix.Cert.compileReport env = .ok (ixe, failures))
    (hnofail : Ix.Cert.NoFailure failures sub)
    (hpubRoles : Ix.Cert.PublishedRolesBound t ixe)
    (hpubAgree : Ix.Cert.PublishedAgree ixe)
    (hevAgrees : Ix.Cert.EvidenceCheck.EvidenceAgrees t ixe)
    (hroleEv : Ix.Cert.RoleClosure.RoleEvidenceChecks) :
    CircuitSound fun callsB dB =>
      CircuitSound fun callsA dA =>
        ∀ (bytesB : ByteArray) (spec : Address),
          Claim.de bytesB = .ok (.binding spec binding.address) →
          packDigest (Address.blake3Pure bytesB) = dB →
          ∀ (bytesA : ByteArray) (cA : Claim), Claim.de bytesA = .ok cA →
            packDigest (Address.blake3Pure bytesA) = dA → InScopeTyping cA →
            ∀ ctx, cA.context? = some ctx → ctx.binding = binding.address →
              ∀ (trees : List Ix.AssumptionTree) (seeds : List Address),
                let V : View := ⟨{ ixe with roleBinding := some ⟨binding.address, binding.bytes⟩ }, trees⟩
                ClaimSeeds cA V seeds →
                  GenuineCollision V (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB) ∨
                    (Ix.Cert.Published ixe sub ∧
                      Ix.Cert.IxonCommutesCovering.{u} ixe sub t envQ ∧
                      ∃ (R : Ixon.Env) (envT : Ix.Kernel.Env .anon),
                        Hashed callsB binding.bytes ∧
                        Ix.Kernel.Admission.admitBinding Address.admissionHash binding = .ok t ∧
                        AllBound t ∧ LoadedBy callsB R ∧
                        TableShape.{u} t (fun _ => True) R envT ∧
                        ConsistentReadOver.{u} callsA t R envT seeds ∧
                        (∀ E₀, LoadedBy callsA E₀ →
                          ∀ x ci₁ ci₂,
                            ReadsIn t (storeOver E₀ R) (blobOver E₀ R) x ci₁ →
                            Reads t ixe x ci₂ → SameReading ci₁ ci₂)) := by
  obtain ⟨hPub, hComm⟩ := Ix.Cert.ReaderStreamsTrace.compileCorrect.{u}
    env roots sub ixe failures t envQ htable hsource hcomp hnofail
    hpubRoles hpubAgree hevAgrees hroleEv
  have hAdmitBind : Ix.Kernel.Admission.admitBinding Address.admissionHash binding = .ok t := by
    obtain ⟨b', hb', _, _, _, _, hacc, -⟩ := hComm
    rw [hbind] at hb'
    have hbEq : b' = binding := (Except.ok.inj hb').symm
    subst hbEq
    obtain ⟨-, tA, _, _, _, hadm, -⟩ := hacc
    have hteq : tA = t := Ix.Cert.ReadingKeys.admitBinding_default htable hbind hadm
    exact hteq ▸ hadm
  clear htable hbind
  refine @circuitSound_mono _ _ (fun callsB dB hA => ?_) (@circuitComposed_selfHashed.{u})
  refine @circuitSound_mono _ _ (fun callsA dA hSpec => ?_) hA
  intro bytesB spec deB dgB bytesA cA deA dgA hsc ctx hctx hba trees seeds V hseeds
  have hV : SelfHashed V := selfHashed_of_compileReport trees hcomp hAdmitBind
  by_cases hCol : GenuineCollision V (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB)
  · exact Or.inl hCol
  · rcases hSpec bytesB spec binding.address deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds
        hseeds hV with hCol' | ⟨tb, t', R, envT, htb, hadm', hall, hloadB, hshape, hcons⟩
    · exact Or.inl hCol'
    · right
      have hcons' := hcons
      obtain ⟨E₀_wit, _, hLoadA_wit, -⟩ := hcons'
      obtain ⟨htbEq, htEq, -, -, -⟩ :=
        noCollision_agrees_with_view hV hCol hLoadA_wit hloadB htb hadm' rfl rfl hAdmitBind
      subst htbEq
      subst htEq
      refine ⟨hPub, hComm, R, envT, htb, hAdmitBind, hall, hloadB, hshape, hcons,
        fun E₀ hLoadA x ci₁ ci₂ hr₁ hr₂ => ?_⟩
      obtain ⟨-, -, -, -, hAgree⟩ :=
        noCollision_agrees_with_view hV hCol hLoadA hloadB htb hadm' rfl rfl hAdmitBind
      exact hAgree x ci₁ ci₂ hr₁ hr₂

/-! ## 4. Recursor rule order across installations -/

section Rules

open Ix.Kernel (ConstantVal RecRule RoleTable)
open Ix.Kernel.Reader (Store ReadM recParam)

variable {t : RoleTable} {store : Store} {blob : Address → Option ByteArray}
  {a : Address} {cv : ConstantVal .anon} {mi rp : Nat} {rules : List (RecRule .anon)}

private theorem defn_not_rec {mr : Ix.Kernel.Reader.MemberReader .anon}
    {n : Ix.Kernel.Key .anon} {d : Ixon.Definition}
    (h : DefnReads mr n d (.recInfo cv mi rp rules)) : False := by
  obtain ⟨_, _, _, _, shape⟩ := h
  unfold DefnShape at shape
  split at shape
  · obtain ⟨_, eq⟩ := shape
    cases eq
  · cases shape
  · cases shape

/-- The member reader resolves self references in the source record's own table.
A recursor projection can name a member of a different block from the major. -/
def RecursorSource (t : RoleTable) (store : Store) (a : Address) (src : Ixon.Constant)
    (self : Nat → Option (ReadM (Ix.Kernel.Key .anon))) (rc : Ixon.Recursor) : Prop :=
  (store a = some src ∧ src.info = .recr rc ∧ InLogic src ∧ self = soloSelf t a) ∨
  ∃ c p ms, store a = some c ∧ c.info = .rPrj p ∧
    MemberAt store a c p.block src ms p.idx.toNat (.recr rc) ∧ self = blockSelf t p.block ms

private theorem recursor_source_of_reads (h : ReadsIn t store blob a (.recInfo cv mi rp rules)) :
    PinnedBasis (.recInfo cv mi rp rules) ∨
    ∃ src self rc, RecursorSource t store a src self rc ∧
      RecReads t store blob src self (keyOf t a) rc (.recInfo cv mi rp rules) := by
  obtain ⟨c, hc, read⟩ := h
  cases hinfo : c.info <;> rw [hinfo] at read
  case recr rc => exact .inr ⟨_, _, _, .inl ⟨hc, hinfo, read.1, rfl⟩, read.2⟩
  case rPrj p =>
    obtain ⟨cb, ms, rc, member, hr⟩ := read
    exact .inr ⟨cb, _, rc, .inr ⟨c, p, ms, hc, hinfo, member, rfl⟩, hr⟩
  case defn => exact (defn_not_rec read.2).elim
  case dPrj =>
    obtain ⟨_, _, _, _, hd⟩ := read
    exact (defn_not_rec hd).elim
  case axio =>
    obtain ⟨_, _, _, _, he⟩ := read
    cases he
  case quot q =>
    obtain ⟨_, _, _, he⟩ := read
    exact .inl ⟨.quotK, List.mem_of_getElem? he⟩
  case iPrj =>
    obtain ⟨_, _, _, _, _, _, _, he⟩ := read
    cases he
  case cPrj =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he⟩ := read
    cases he
  case muts => exact False.elim read

/-- The first motive fixes the order of universe parameters, while the
major premise fixes each constructor key by position. The two inductives
can belong to different blocks for a nested auxiliary. -/
def InstalledRecursor (t : RoleTable) (store : Store) (blob : Address → Option ByteArray)
    (a : Address) (cv : ConstantVal .anon) (mi rp : Nat) (rules : List (RecRule .anon)) : Prop :=
  cv.name = keyOf t a ∧ ∃ src self rc tyP kM Bm im indM ty,
    RecursorSource t store a src self rc ∧
    (exprReader t blob src id self).read rc.typ = .ok tyP ∧ majorKey rc tyP = some kM ∧
    IndKeyAt t store kM Bm im indM ∧
    (∃ kF B i ind, familyKey rc tyP = some kF ∧ IndKeyAt t store kF B i ind ∧
      cv.levelParams = Ix.Kernel.Reader.recLps (decide (rc.lvls.toNat = ind.lvls.toNat + 1))
        (List.range ind.lvls.toNat)) ∧
    rp = rc.params.toNat + rc.motives.toNat + rc.minors.toNat ∧
    mi = rp + rc.indices.toNat ∧
    let mr := exprReader t blob src (recParam cv.levelParams) self
    mr.read rc.typ = .ok ty ∧ Annotates cv.type ty ∧
    rules.length = rc.rules.size ∧ rc.rules.size = indM.ctors.size ∧
    ∀ (j : Nat) (raw : Ixon.RecursorRule), rc.rules[j]? = some raw →
      ∃ ctor rule rhs, indM.ctors[j]? = some ctor ∧ rules[j]? = some rule ∧
        rule.ctor = keyOf t (ctorAddr Bm im j) ∧ rule.nfields = raw.fields.toNat ∧
        mr.read raw.rhs = .ok rhs ∧ Annotates rule.rhs rhs

private theorem pair_at {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) {j : Nat} {x : α} (hx : xs[j]? = some x) :
    ∃ y, ys[j]? = some y ∧ P x y := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  have lt' : j < ys.length := h.length_eq ▸ lt
  exact ⟨_, List.getElem?_eq_getElem lt', h.get lt lt'⟩

theorem installedRecursor_of_kept
    (pins : ∀ ci, PinnedBasis ci → ci.name = cv.name → ci = .recInfo cv mi rp rules)
    (h : KeptIn t store blob a (.recInfo cv mi rp rules)) :
    PinnedBasis (.recInfo cv mi rp rules) ∨ InstalledRecursor t store blob a cv mi rp rules := by
  obtain ⟨_, ci, read, val, hs⟩ := h
  cases ci <;> cases hs
  rename_i cv' mi' rp' rules' hmi rest
  obtain ⟨hrp, stored⟩ := rest
  rcases recursor_source_of_reads read with basis | ⟨src, self, rc, hsrc, hr⟩
  · rw [← pins _ basis val.1.symm]
    exact .inl basis
  right
  obtain ⟨tyP, ty, kF, kM, B, Bm, i, im, ind, indM, ps, rows, ht, family, head, hm, hind, lps,
    hty, count, pairs, heq⟩ := hr
  cases heq
  obtain ⟨hn, hl, ha⟩ := val
  change cv.levelParams = ps at hl
  have len : rules.length = rc.rules.size := by
    rw [List.Forall₂.length_eq stored, ← List.Forall₂.length_eq pairs]
    simp
  refine ⟨hn, src, self, rc, tyP, kM, Bm, im, indM, ty, hsrc, ht, hm, hind,
    ⟨kF, B, i, ind, family, head, hl.trans lps⟩, hrp, by rw [hrp]; exact hmi, ?_⟩
  dsimp only
  rw [hl]
  refine ⟨hty, ha, len, count, ?_⟩
  intro j raw hraw
  have hj : j < rc.rules.size := (Array.getElem?_eq_some_iff.mp hraw).1
  have hz : rc.rules.toList.zipIdx[j]? = some (raw, j) := by simp [hraw]
  obtain ⟨row, atRow, rhs, hrhs, rfl⟩ := pair_at pairs hz
  obtain ⟨rule, atRule, hk, hf, hann⟩ := pair_at stored.flip atRow
  exact ⟨_, rule, rhs, Array.getElem?_eq_getElem (count ▸ hj), atRule, hk, hf, hrhs, hann⟩

private theorem ruleHeaders_eq {rs rs' : List (RecRule .anon)} (h : List.Forall₂ RuleStored rs rs') :
    rs.map (fun r => (r.ctor, r.nfields)) = rs'.map (fun r => (r.ctor, r.nfields)) := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h.1, h.2.1, ih]

/-- The location of a record can vary between the typing and binding runs.
The digest and exact decoding of its bytes are independent of that choice. -/
private theorem over_image {α : Type} (get : Ixon.Env → Address → Option α)
    (decode : ByteArray → Option α)
    (image : ∀ {calls E x v}, LoadedBy calls E → get E x = some v →
      ∃ bytes, Hashed calls bytes ∧ Address.blake3Pure bytes = x ∧ decode bytes = some v)
    {callsA callsB : List (Call IxVM_A.F)} {E R : Ixon.Env} {x : Address} {v : α}
    (ha : LoadedBy callsA E) (hb : LoadedBy callsB R)
    (h : (get E x).orElse (fun _ => get R x) = some v) :
    ∃ bytes, Hashed (callsA ++ callsB) bytes ∧ Address.blake3Pure bytes = x ∧ decode bytes = some v := by
  cases hv : get E x with
  | none =>
    rw [hv] at h
    obtain ⟨bs, hh, rest⟩ := image hb (x := x) h
    exact ⟨bs, hashed_mono (fun _ hm => List.mem_append_right _ hm) hh, rest⟩
  | some y =>
    rw [hv] at h
    cases h
    obtain ⟨bs, hh, rest⟩ := image ha hv
    exact ⟨bs, hashed_mono (fun _ hm => List.mem_append_left _ hm) hh, rest⟩

private theorem record_image {calls E x c} (h : LoadedBy calls E) (hc : recordOf E x = some c) :
    ∃ bytes, Hashed calls bytes ∧ Address.blake3Pure bytes = x ∧
      (Ixon.deConstantExact bytes).toOption = some c := by
  unfold recordOf at hc
  cases he : E.consts.get? x with
  | none => rw [he] at hc; cases hc
  | some lc =>
    rw [he] at hc
    exact ⟨lc.rawBytes, (h.1 x lc he).1, (h.1 x lc he).2, hc⟩

private theorem blob_image {calls E x b} (h : LoadedBy calls E) (hb : E.blobs.get? x = some b) :
    ∃ bytes, Hashed calls bytes ∧ Address.blake3Pure bytes = x ∧ some bytes = some b :=
  ⟨b, (h.2 x b hb).1, (h.2 x b hb).2, rfl⟩

/-- Under the same role table a second reading of this address fixes the same
headers, unless the two sets of loads contain distinct bytes with equal hashes.
No agreement of advice, heap layout or record availability is assumed. -/
def HeaderAgreement (calls : List (Call IxVM_A.F)) (t : RoleTable)
    (a : Address) (cv : ConstantVal .anon) (mi rp : Nat) (rules : List (RecRule .anon)) : Prop :=
  ∀ callsA' callsB' E' R', LoadedBy callsA' E' → LoadedBy callsB' R' →
    ∀ cv' mi' rp' rules', KeptIn t (storeOver E' R') (blobOver E' R') a (.recInfo cv' mi' rp' rules') →
      (∃ x y, Hashed calls x ∧ Hashed (callsA' ++ callsB') y ∧
        x ≠ y ∧ Address.blake3Pure x = Address.blake3Pure y) ∨
      (cv.name = cv'.name ∧ cv.levelParams = cv'.levelParams ∧ mi = mi' ∧ rp = rp' ∧
        rules.map (fun r => (r.ctor, r.nfields)) = rules'.map (fun r => (r.ctor, r.nfields)) ∧
        ∃ declared rows, StoredAs (.recInfo cv mi rp rules) (.recInfo declared mi rp rows) ∧
          StoredAs (.recInfo cv' mi' rp' rules') (.recInfo declared mi rp rows))

theorem recursor_headers_agree {callsA callsB : List (Call IxVM_A.F)} {E R : Ixon.Env}
    (ha : LoadedBy callsA E) (hb : LoadedBy callsB R)
    (hroles : (t.bound.toList.map (·.1)).Nodup)
    (h : KeptIn t (storeOver E R) (blobOver E R) a (.recInfo cv mi rp rules)) :
    HeaderAgreement (callsA ++ callsB) t a cv mi rp rules := by
  intro callsA' callsB' E' R' ha' hb' cv' mi' rp' rules' h'
  apply Classical.or_iff_not_imp_left.mpr
  intro nc
  have agree {α : Type} (get : Ixon.Env → Address → Option α)
      (decode : ByteArray → Option α)
      (image : ∀ {calls E x v}, LoadedBy calls E → get E x = some v →
        ∃ bytes, Hashed calls bytes ∧ Address.blake3Pure bytes = x ∧ decode bytes = some v)
      (x : Address) (v v' : α)
      (hv : (get E x).orElse (fun _ => get R x) = some v)
      (hv' : (get E' x).orElse (fun _ => get R' x) = some v') : v = v' := by
    obtain ⟨bs, hh, he, hd⟩ := over_image get decode image ha hb hv
    obtain ⟨bs', hh', he', hd'⟩ := over_image get decode image ha' hb' hv'
    by_cases eq : bs = bs'
    · subst bs'
      exact Option.some.inj (hd.symm.trans hd')
    exact (nc ⟨bs, bs', hh, hh', eq, he.trans he'.symm⟩).elim
  have hs := agree recordOf (fun b => (Ixon.deConstantExact b).toOption) record_image
  have hbl := agree (fun e x => e.blobs.get? x) some blob_image
  obtain ⟨_, ci, hread, val, data⟩ := h
  obtain ⟨_, ci', hread', val', data'⟩ := h'
  have same := readsIn_agree_of_compat hroles hs hbl hread hread'
  cases ci <;> cases data
  rename_i declared i p rs hi rest
  obtain ⟨hp, hrules⟩ := rest
  rcases same with rfl | ⟨_, _, _, _, he, _⟩ | ⟨_, _, _, he, _⟩
  · obtain ⟨hi', hp', hrules'⟩ := data'
    exact ⟨val.1.trans val'.1.symm, val.2.1.trans val'.2.1.symm, hi.trans hi'.symm,
      hp.trans hp'.symm, (ruleHeaders_eq hrules).trans (ruleHeaders_eq hrules').symm,
      declared, rs, ⟨val, rfl, rfl, hrules⟩, val', hi'.trans hi.symm, hp'.trans hp.symm, hrules'⟩
  · cases he
  · cases he

/-- Every covered seed and every inspected recursor use the same claimed
environment. Basis eliminators, including the quotient eliminators, keep
their pinned declarations. -/
def RecursorFidelity (calls callsB : List (Call IxVM_A.F)) (t : RoleTable) (R : Ixon.Env)
    (envT : Ix.Kernel.Env .anon) (seeds : List Address) : Prop :=
  ∃ (E₀ : Ixon.Env) (env : Ix.Kernel.Env .anon), LoadedBy calls E₀ ∧
    (∀ ci ∈ envT.consts, ci ∈ env.consts) ∧
    (∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W (claimedEnv env))) ∧
    (∀ seed ∈ seeds, ∀ a, SeedConstant E₀ seed a →
      ∃ ci, (claimedEnv env).find? (keyOf t a) = some ci ∧
        (PinnedBasis ci ∨ KeptIn t (storeOver E₀ R) (blobOver E₀ R) a ci)) ∧
    ∀ k cv mi rp rules, (claimedEnv env).find? k = some (.recInfo cv mi rp rules) →
      PinnedBasis (.recInfo cv mi rp rules) ∨
      ∃ a, k = keyOf t a ∧
        KeptIn t (storeOver E₀ R) (blobOver E₀ R) a (.recInfo cv mi rp rules) ∧
        InstalledRecursor t (storeOver E₀ R) (blobOver E₀ R) a cv mi rp rules ∧
        HeaderAgreement (calls ++ callsB) t a cv mi rp rules

theorem recursorFidelity_of_consistent {calls callsB : List (Call IxVM_A.F)}
    {R : Ixon.Env} {envT : Ix.Kernel.Env .anon} {seeds : List Address}
    (hroles : (t.bound.toList.map (·.1)).Nodup)
    (bindingLoad : LoadedBy callsB R)
    (shape : TableShape.{u} t (fun _ => True) R envT)
    (h : ConsistentReadOver.{u} calls t R envT seeds) :
    RecursorFidelity.{u} calls callsB t R envT seeds := by
  obtain ⟨E₀, env, load, nodup, sub, all, covered, model⟩ := h
  refine ⟨E₀, env, load, sub, model, ?_, ?_⟩
  · intro seed hseed a ha
    obtain ⟨ci, hf, kept⟩ := covered seed hseed a ha
    have hkey : ∀ k d, keyOf t a ≠ .aux k d := by
      intro k d hk
      rcases keyOf_cases t a with ⟨h1, -⟩ | ⟨r, -, h1⟩ <;> rw [h1] at hk <;> cases hk
    exact ⟨ci, (claimedEnv_find? (keptKey_of_not_aux hkey)).trans hf, kept⟩
  intro k cv mi rp rules found
  have member := Ix.Kernel.Semantics.Env.find?_mem found
  rcases all _ member with ⟨_, eq⟩ | basis | ⟨a, kept⟩
  · cases eq
  · exact .inl basis
  have pins : ∀ ci, PinnedBasis ci → ci.name = cv.name → ci = .recInfo cv mi rp rules := by
    rintro ci ⟨kind, mem⟩ name
    exact eq_of_name_eq nodup (sub _ (shape.pins kind ci mem))
      (Ix.Kernel.Semantics.Env.find?_mem (claimedEnv_find?_some nodup found)) name
  rcases installedRecursor_of_kept pins kept with basis | source
  · exact .inl basis
  refine .inr ⟨a, ?_, kept, source, recursor_headers_agree load bindingLoad hroles kept⟩
  exact (Ix.Kernel.Semantics.Env.find?_name found).symm.trans source.1

open BoolInhabit RoleVal TableInhabit in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The committed Bool block exercises both rule positions of the
non-basis case. This witness concerns the installation, independently
of the existence of a proof for a particular circuit run. -/
theorem boolRec_installed :
    ∃ a cv rules, committedDefaultRoleTable.addressOf? .boolRec = some a ∧
      (claimedEnv boolEnv).find? (.role .boolRec) = some (.recInfo cv 3 3 rules) ∧
      rules.map (fun r => (r.ctor, r.nfields)) = [(.role .boolFalse, 0), (.role .boolTrue, 0)] ∧
      InstalledRecursor committedDefaultRoleTable (recordOf boolStore)
        (fun x => boolStore.blobs.get? x) a cv 3 3 rules := by
  have shape : (match boolEnv.find? (.role .boolRec) with
    | some (.recInfo _ mi rp rules) =>
      mi == 3 && rp == 3 && rules.map (fun r => (r.ctor, r.nfields)) ==
        [(.role .boolFalse, 0), (.role .boolTrue, 0)]
    | _ => false) = true := by decide +kernel
  obtain ⟨a, ci, ha, lookup, kept⟩ := role_keptIn (g := 6) (r := .boolRec) (.inr rfl) (by decide)
  rw [lookup] at shape
  cases ci <;> try cases shape
  rename_i cv mi rp rules
  simp only [Bool.and_eq_true, beq_iff_eq] at shape
  obtain ⟨⟨rfl, rfl⟩, hrows⟩ := shape
  refine ⟨a, cv, rules, ha, by rw [boolEnv_claimed]; exact lookup, hrows, ?_⟩
  have notPin : ∀ ci, PinnedBasis ci → ci.name = cv.name → False := by
    rintro ci ⟨k, mem⟩ name
    have hk : cv.name = .role .boolRec := Ix.Kernel.Semantics.Env.find?_name lookup
    have names : basisEnv.consts.map (·.name) = basisRoleOrder.map Ix.Kernel.Key.role := rfl
    have bad : (.role .boolRec : Ix.Kernel.Key .anon) ∈ basisEnv.consts.map (·.name) :=
      List.mem_map.mpr ⟨ci, basisEnv_pins k ci mem, name.trans hk⟩
    rw [names] at bad
    exact (by decide : (.role .boolRec : Ix.Kernel.Key .anon) ∉ basisRoleOrder.map Ix.Kernel.Key.role) bad
  exact (installedRecursor_of_kept (fun ci hp hn => (notPin ci hp hn).elim) kept).resolve_left
    (fun hp => notPin _ hp rfl)

end Rules

/-- For a pair of accepted binding and typing runs, the stored rule
headers agree with any other installation at that address under the same
table, up to collisions between the bytes loaded. Both installations annotate
one reading. The record leaves firing metadata to the kernel. -/
theorem circuitComposed_recursorFidelity :
    CircuitSound fun callsB dB =>
      CircuitSound fun callsA dA =>
        ∀ (bytesB : ByteArray) (spec a : Address), Claim.de bytesB = .ok (.binding spec a) →
          packDigest (Address.blake3Pure bytesB) = dB →
          ∀ (bytesA : ByteArray) (cA : Claim), Claim.de bytesA = .ok cA →
            packDigest (Address.blake3Pure bytesA) = dA → InScopeTyping cA →
            ∀ ctx, cA.context? = some ctx → ctx.binding = a →
              ∀ (V : View) (seeds : List Address), ClaimSeeds cA V seeds → SelfHashed V →
                GenuineCollision V (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB) ∨
                  ComposedWith.{u} (fun t R envT => RecursorFidelity.{u} callsA callsB t R envT seeds)
                    callsB a := by
  refine circuitSound_mono (fun callsB dB hA => ?_) circuitComposed_selfHashed.{u}
  refine circuitSound_mono (fun callsA dA hSpec => ?_) hA
  intro bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hs hV
  rcases hSpec bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hs hV with
    col | ⟨tb, t, R, envT, hashed, admitted, bound, loaded, shape, consistent⟩
  · exact .inl col
  exact .inr ⟨tb, t, R, envT, hashed, admitted, bound, loaded, shape,
    recursorFidelity_of_consistent (roles_nodup_of_admitBinding admitted) loaded shape consistent⟩

end IxVM.Refinement.Endpoint

/-! ## 5. Kernel axiom guards on all exported theorems -/

#guard_module_axioms IxCK.Kernel.SetTheory.FiniteChain

#guard_kernel_axioms Ix.Kernel.VSet.isTGUniverse_univSet [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.VSet.isTGUniverse_lift [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.VSet.finiteSetTheory0 [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.VSet.finiteSetTheory1 [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.VSet.finiteSetTheory2 [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.VSet.finiteSetTheory3 [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.VSet.finiteSetTheory4 [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.VSet.omegaUniverses_implies_setTheory [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxVM.Refinement.Endpoint.seedsInhabitedIn_of [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.circuitComposed_selfHashed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.circuitComposed_no_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.circuitComposed_seeds_inhabited [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.circuitComposed_no_False_VSet [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.circuitComposed_seeds_inhabited_VSet [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.emptyEnv_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.no_model_of_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.no_model_of_alias_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.badEnvFalse_no_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.badEnvAliasFalse_no_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.consistentReadOver_no_alias_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.no_model_of_natRec_false_env [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.consistentReadOver_no_natRec_false [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.circuitComposed_no_natRec_false [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.selfHashed_of_compileReport [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.readsIn_agree_of_compat [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.installedRecursor_of_kept [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.recursor_headers_agree [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.recursorFidelity_of_consistent [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.boolRec_installed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.circuitComposed_recursorFidelity [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.noCollision_agrees_with_view [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Endpoint.compileCorrect_circuitComposed_bridge [propext, Classical.choice, Quot.sound]
