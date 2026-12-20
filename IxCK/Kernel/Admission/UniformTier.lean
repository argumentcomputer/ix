module

public import IxCK.Kernel.Admission.Uniform

@[expose] public section

namespace Ix.Kernel.Admission

open Ix.Kernel.Reader
open Ix.Kernel.Tier (TierConst)
open Ix.Kernel.Cached (AxiomPolicy FoldConfig checkDeclsStored)

abbrev UniformTierResult := Env .anon × List (TierConst .anon)

/-- A logical record must not depend on a declaration admitted only for typing. -/
def readUniformFenced (hash : ByteArray → Address) (t : RoleTable) (pre : Prelude .anon)
    (logical : Ingress.Constants) (tier : Array (Nat × Address × Ixon.Constant))
    (blobs : Ingress.Blobs) (hint : ConstRef Address → Option ReducibilityHint) :
    Except TierError StoredBatch := do
  if let some (a, r) := fenceOf logical tier then throw (.fence a r)
  (readUniform hash t pre logical blobs hint).mapError .entry

/-- Tier errors refer to positions in the complete stream, including logical records. -/
def finishUniformTier (cx : Ctx .anon) (tier : Array (Nat × Address × Ixon.Constant))
    (env : Env .anon) (cfg : FoldConfig) : Except TierError (List (TierConst .anon)) := do
  let tds ← (readTier cx tier).mapError fun (i, e) => .read i e
  match Tier.checkTierC (mkFEnv env) (tds.toList.map (·.2)) cfg.core with
  | .ok (_, ts) => pure ts
  | .error (e, k) => throw (.tier e ((tds[k]?.map (·.1)).getD k))

def checkUniformTiered (hash : ByteArray → Address) (t : RoleTable) (pre : Prelude .anon)
    (constants : Ingress.Constants) (blobs : Ingress.Blobs)
    (hint : ConstRef Address → Option ReducibilityHint := fun _ => none)
    (cfg : FoldConfig := {}) : Except TierError UniformTierResult := do
  let (logical, tier) := partitionTier constants
  let batch ← readUniformFenced hash t pre logical tier blobs hint
  let env ← (checkDeclsStored .verified .strict batch.1 batch.2 cfg).mapError
    fun (e, i) => .entry (.kernel e i)
  let ts ← finishUniformTier (streamContext hash t pre constants blobs hint) tier env cfg
  pure (env, ts)

def checkUniformTieredUnder (policy : AxiomPolicy) (hash : ByteArray → Address)
    (t : RoleTable) (pre : Prelude .anon) (constants : Ingress.Constants) (blobs : Ingress.Blobs)
    (hint : ConstRef Address → Option ReducibilityHint := fun _ => none)
    (cfg : FoldConfig := {}) : Except TierError (UniformTierResult × List (ConstantVal .anon)) := do
  let (logical, tier) := partitionTier constants
  let batch ← readUniformFenced hash t pre logical tier blobs hint
  let (env, axs) ← (finishUniformUnder policy t batch cfg).mapError .entry
  let ts ← finishUniformTier (streamContext hash t pre constants blobs hint) tier env cfg
  pure ((env, ts), axs)

theorem checkUniformTieredUnder_strict_of_nil {policy : AxiomPolicy}
    {hash : ByteArray → Address} {t : RoleTable} {pre : Prelude .anon}
    {constants : Ingress.Constants} {blobs : Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint} {cfg : FoldConfig} {r : UniformTierResult}
    (h : checkUniformTieredUnder policy hash t pre constants blobs hint cfg = .ok (r, [])) :
    checkUniformTiered hash t pre constants blobs hint cfg = .ok r := by
  unfold checkUniformTieredUnder at h
  unfold checkUniformTiered
  generalize partitionTier constants = partition at h ⊢
  obtain ⟨logical, tier⟩ := partition
  obtain ⟨batch, hb, h⟩ := bind_ok h
  obtain ⟨⟨env, axs⟩, he, h⟩ := bind_ok h
  obtain ⟨ts, ht, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  have hu : finishUniformUnder policy t batch cfg = .ok (env, []) := by
    cases heq : finishUniformUnder policy t batch cfg <;> simp [heq, Except.mapError] at he ⊢
    exact he
  have hc := finishUniformUnder_strict_of_nil hu
  simp only [hb, hc, Except.mapError, bind, Except.bind, ht, pure, Except.pure]

/-- Authenticate and decode the whole batch before separating the logical and typing tiers. -/
def withUniformTierBytes {α : Type} (prelude : RoleTable → Except String (Prelude .anon))
    (hash : ByteArray → Address) (binding : Binding) (limits : Limits)
    (records : Records) (blobs : Ingress.Blobs)
    (next : RoleTable → Prelude .anon → Ingress.Constants → Except TierError α) :
    Except TierError α := do
  (preflight limits records blobs).mapError (.entry ∘ Error.ofBytes)
  (uniqueKeys records blobs).mapError (.entry ∘ Error.ofBytes)
  (authenticate hash records blobs).mapError (.entry ∘ Error.ofBytes)
  let t ← (admitBinding hash binding).mapError (.entry ∘ .binding)
  let pre ← (prelude t).mapError (.entry ∘ .prelude)
  let constants ← (decodeWithin limits records).mapError (.entry ∘ Error.ofBytes)
  next t pre constants

def checkUniformTieredUsing (prelude : RoleTable → Except String (Prelude .anon))
    (hash : ByteArray → Address) (binding : Binding) (limits : Limits)
    (records : Records) (blobs : Ingress.Blobs)
    (hint : ConstRef Address → Option ReducibilityHint := fun _ => none) :
    Except TierError UniformTierResult :=
  withUniformTierBytes prelude hash binding limits records blobs fun t pre constants =>
    checkUniformTiered hash t pre constants blobs hint limits.fold

def checkUniformTieredUsingUnder (policy : AxiomPolicy)
    (prelude : RoleTable → Except String (Prelude .anon))
    (hash : ByteArray → Address) (binding : Binding) (limits : Limits)
    (records : Records) (blobs : Ingress.Blobs)
    (hint : ConstRef Address → Option ReducibilityHint := fun _ => none) :
    Except TierError (UniformTierResult × List (ConstantVal .anon)) :=
  withUniformTierBytes prelude hash binding limits records blobs fun t pre constants =>
    checkUniformTieredUnder policy hash t pre constants blobs hint limits.fold

theorem checkUniformTieredUsingUnder_strict_of_nil {policy : AxiomPolicy}
    {prelude : RoleTable → Except String (Prelude .anon)}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint} {r : UniformTierResult}
    (h : checkUniformTieredUsingUnder policy prelude hash binding limits records blobs hint =
      .ok (r, [])) :
    checkUniformTieredUsing prelude hash binding limits records blobs hint = .ok r := by
  unfold checkUniformTieredUsingUnder withUniformTierBytes at h
  unfold checkUniformTieredUsing withUniformTierBytes
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨_, h2, h⟩ := bind_ok h
  obtain ⟨_, h3, h⟩ := bind_ok h
  obtain ⟨t, h4, h⟩ := bind_ok h
  obtain ⟨pre, h5, h⟩ := bind_ok h
  obtain ⟨constants, h6, h⟩ := bind_ok h
  simp only [bind_of_ok h1, bind_of_ok h2, bind_of_ok h3, bind_of_ok h4, bind_of_ok h5,
    bind_of_ok h6]
  exact checkUniformTieredUnder_strict_of_nil h

end Ix.Kernel.Admission
