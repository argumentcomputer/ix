import IxCK.Kernel.Admission.UniformTier
import IxCK.Kernel.Admission.Bytes.Theorems
import IxCK.Kernel.Verify.Cached.StoredSound
import IxCK.Kernel.Verify.Tier

namespace Ix.Kernel.Admission

open Ix.Kernel.Reader
open Ix.Kernel.Tier (TierConst TypedIn)

universe u

private theorem mapError_ok {α ε ε' : Type} {f : ε → ε'} {x : Except ε α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | ok => exact congrArg Except.ok (Except.ok.inj h)
  | error => exact nomatch h

/-- The model-backed fold receives the logical declarations and their own stored records.
The typing tier reads the complete stream and extends the logical environment opaquely. -/
theorem checkUniformTiered_ok (V : Type u) [SetTheory V] {hash : ByteArray → Address}
    {t : RoleTable} {pre : Prelude .anon} {constants : Ingress.Constants}
    {blobs : Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {cfg : Cached.FoldConfig} {env : Env .anon} {ts : List (TierConst .anon)}
    (h : checkUniformTiered hash t pre constants blobs hint cfg = .ok (env, ts)) :
    (∃ ev ds, readUniform hash t pre (partitionTier constants).1 blobs hint = .ok (ev, ds) ∧
      Cached.checkDeclsStored .verified .strict ev ds cfg = .ok env) ∧
    EnvWF env ∧ (∀ c ∈ ts, env.find? c.cv.name = none) ∧
    EnvWF (env.extendOpaque ts) ∧
    ∃ tds, readTier (streamContext hash t pre constants blobs hint) (partitionTier constants).2 =
      .ok tds ∧ ∀ c ∈ ts, TypedIn env (tds.toList.map (·.2)) ts c := by
  unfold checkUniformTiered at h
  generalize partitionTier constants = partition at h ⊢
  obtain ⟨logical, tier⟩ := partition
  obtain ⟨⟨ev, ds⟩, hb, h⟩ := bind_ok h
  obtain ⟨env', hc, h⟩ := bind_ok h
  obtain ⟨ts', ht, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  have hread : readUniform hash t pre logical blobs hint = .ok (ev, ds) := by
    unfold readUniformFenced at hb
    cases hf : fenceOf logical tier with
    | some x => simp [hf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hb
    | none =>
      simp only [hf] at hb
      exact mapError_ok hb
  have hstored : Cached.checkDeclsStored .verified .strict ev ds cfg = .ok env' := mapError_ok hc
  obtain ⟨⟨⟨mp, _⟩, _⟩, _, _⟩ := Cached.checkDeclsStored_sound V rfl hstored
  have hwf := mp.toEnvFacts.wf
  unfold finishUniformTier at ht
  obtain ⟨tds, hr, ht⟩ := bind_ok ht
  cases htier : Tier.checkTierC (mkFEnv env') (tds.toList.map (·.2)) cfg.core with
  | error err => simp [htier, throw, throwThe, MonadExceptOf.throw] at ht
  | ok result =>
    obtain ⟨fe, cs⟩ := result
    simp only [htier, pure, Except.pure, Except.ok.injEq] at ht
    subst cs
    obtain ⟨-, hwfT, hfresh, htyped⟩ := Tier.checkTierC_typed hwf htier
    exact ⟨⟨ev, ds, hread, hstored⟩, hwf, hfresh, hwfT, tds, mapError_ok hr, htyped⟩

/-- Authentication covers all records and blobs before partitioning. -/
theorem checkUniformTieredUsing_ok {prelude : RoleTable → Except String (Prelude .anon)}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint}
    {env : Env .anon} {ts : List (TierConst .anon)}
    (h : checkUniformTieredUsing prelude hash binding limits records blobs hint = .ok (env, ts)) :
    Authentic hash records blobs ∧ ∃ t pre constants,
      admitBinding hash binding = .ok t ∧ prelude t = .ok pre ∧
      decodeRecords limits records = .ok constants ∧
      checkUniformTiered hash t pre constants blobs hint limits.fold = .ok (env, ts) := by
  unfold checkUniformTieredUsing withUniformTierBytes at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨⟨⟩, ha, h⟩ := bind_ok h
  obtain ⟨t, ht, h⟩ := bind_ok h
  obtain ⟨pre, hpre, h⟩ := bind_ok h
  obtain ⟨constants, hd, h⟩ := bind_ok h
  exact ⟨(authenticate_ok_iff hash records blobs).mp (mapError_ok ha), t, pre, constants,
    mapError_ok ht, mapError_ok hpre, decodeWithin_decodeRecords (mapError_ok hd), h⟩

end Ix.Kernel.Admission
