import IxCK.Kernel.Admission.Tier
import IxCK.Kernel.Denotes
import IxCK.Kernel.Verify.Tier
import IxSpec.IxCK.Admission

/-!
# IxCK Main Theorems — Typing Tier (`partial` / `unsafe` Fence & Typing)

The logical fold gives what it accepts a set-theoretic model (`IxSpec.IxCK.Kernel`,
`IxSpec.IxCK.Admission`), so it declines `partial` and `unsafe` declarations.
The **typing tier** (`Ix.Kernel.Tier.checkTierC`, `Ix.Kernel.Admission.checkBytesTiered`)
checks `partial` definitions and `unsafe` definitions/opaques/axioms as opaque
declarations staged by Lean's safety lattice, and fences them completely out of
the logical environment.

## Key definitions to jump to
* `Ix.Kernel.Tier.checkTierC` — the staged tier fold (`IxCK/Kernel/Tier/Check.lean`)
* `Ix.Kernel.Admission.checkBytesTiered` & `checkConstantsTiered` (`IxCK/Kernel/Admission/Tier.lean`)
* `Ix.Kernel.EnvWF` — syntactic well-formedness / closedness of an environment (`IxCK/Kernel/Verify/EnvWF.lean`)
* `Ix.Kernel.Tier.TypedIn`, `DeclTyped`, `ScopeOf`, `Typed`, `SortTyped` (`IxCK/Kernel/Verify/Tier.lean`)
* `Ix.Kernel.Rules.Infer`, `Rules.Red`, `Rules.DefEq` — relational kernel rules (`IxCK/Kernel/Rules/Rel.lean`)

Original proof files in `ix`:
* `IxCK/Kernel/Verify/Tier.lean`
* `IxCK/Kernel/Admission/TierTheorems.lean`
-/

namespace Ix.Kernel.Tier

open Ix.Kernel Ix.Kernel.Cached

universe w

/-- **The logical fold's accept is well formed**: every term it stores resolves
in `env` (`EnvWF`). Together with freshness of tier constants, this establishes
the logical fence: no logical declaration can name a tier constant.
(Source: `IxCK/Kernel/Verify/Tier.lean`) -/
theorem checkDecls_closed (V : Type w) [SetTheory V] {ev : Evidences md}
    {ds : Array (Declaration md)} {cfg : FoldConfig} {env : Env md}
    (h : checkDecls .verified ev ds cfg = .ok env) : EnvWF env :=
  sorry

/-- **The tier's guarantee (typing only, tier constants opaque)**: at the index
of a well-formed environment `env`, an accepted tier fold extends it opaquely to
a well-formed `env.extendOpaque ts`, misses every tier constant in `env`, and
types every tier constant in its staged scope (`TypedIn`).
(Source: `IxCK/Kernel/Verify/Tier.lean`) -/
theorem checkTierC_typed {env : Env md} (hwf : EnvWF env) {ds : List (TierDecl md)}
    {fe' : FEnv md} {ts : List (TierConst md)} {core : CoreConfig}
    (h : checkTierC (mkFEnv env) ds core = .ok (fe', ts)) :
    fe' = mkFEnv (env.extendOpaque ts) ∧ EnvWF (env.extendOpaque ts) ∧
      (∀ c ∈ ts, env.find? c.cv.name = none) ∧ ∀ c ∈ ts, TypedIn env ds ts c :=
  sorry

/-- **Combined logical fold + typing tier**: `env` is well formed, no tier
constant resolves in `env`, `env.extendOpaque ts` is well formed, and every tier
constant satisfies `TypedIn`.
(Source: `IxCK/Kernel/Verify/Tier.lean`) -/
theorem checkDecls_checkTierC (V : Type w) [SetTheory V] {ev : Evidences md}
    {decls : Array (Declaration md)} {cfg : FoldConfig} {env : Env md}
    {ds : List (TierDecl md)} {core : CoreConfig}
    {fe' : FEnv md} {ts : List (TierConst md)}
    (hl : checkDecls .verified ev decls cfg = .ok env)
    (ht : checkTierC (mkFEnv env) ds core = .ok (fe', ts)) :
    EnvWF env ∧ (∀ c ∈ ts, env.find? c.cv.name = none) ∧
      EnvWF (env.extendOpaque ts) ∧ ∀ c ∈ ts, TypedIn env ds ts c :=
  sorry

end Ix.Kernel.Tier

namespace Ix.Kernel.Admission

open Ix.Kernel (ConstRef)
open Ix.Kernel.Reader
open Ix.Kernel.Tier (TierDecl TierConst TypedIn)

universe u

/-- **The tiered entry over decoded records**: the logical partition is accepted
by `checkConstantsWith` (so all logical soundness theorems apply to `env`),
`env` is well formed and misses all tier constants, and every tier constant is
`TypedIn` over the tier reader's declarations.
(Source: `IxCK/Kernel/Admission/TierTheorems.lean`) -/
theorem checkConstantsTiered_ok (V : Type u) [Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
    {t : Ix.Kernel.RoleTable} {pre : Prelude .anon} {constants : List (Address × Ixon.Constant)}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {cfg : Ix.Kernel.Cached.FoldConfig}
    {env : Ix.Kernel.Env .anon} {ts : List (TierConst .anon)}
    (h : checkConstantsTiered hash t pre constants blobs hint cfg = .ok (env, ts)) :
    checkConstantsWith hash t pre (partitionTier constants).1 blobs hint cfg = .ok env ∧
      Ix.Kernel.EnvWF env ∧ (∀ c ∈ ts, env.find? c.cv.name = none) ∧
      Ix.Kernel.EnvWF (env.extendOpaque ts) ∧
      ∃ tds, readTier (streamContext hash t pre constants blobs hint) (partitionTier constants).2 = .ok tds ∧
        ∀ c ∈ ts, TypedIn env (tds.toList.map (·.2)) ts c :=
  sorry

/-- **The tiered Ixon byte entry (parametric prelude)**: authenticates records
and blobs, admits the role table, reads the prelude, decodes the records, and
passes `checkConstantsTiered`.
(Source: `IxCK/Kernel/Admission/TierTheorems.lean`) -/
theorem checkBytesTieredUsing_ok {prelude : Ix.Kernel.RoleTable → Except String (Prelude .anon)}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon} {ts : List (TierConst .anon)}
    (h : checkBytesTieredUsing prelude hash binding limits records blobs hint = .ok (env, ts)) :
    Authentic hash records blobs ∧ ∃ t pre constants,
      admitBinding hash binding = .ok t ∧ prelude t = .ok pre ∧
      decodeRecords limits records = .ok constants ∧
      checkConstantsTiered hash t pre constants blobs hint limits.fold = .ok (env, ts) :=
  sorry

/-- **The tiered Ixon byte entry (committed prelude).**
(Source: `IxCK/Kernel/Admission/TierTheorems.lean`) -/
theorem checkBytesTiered_ok {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon} {ts : List (TierConst .anon)}
    (h : checkBytesTiered hash binding limits records blobs hint = .ok (env, ts)) :
    Authentic hash records blobs ∧ ∃ t pre constants,
      admitBinding hash binding = .ok t ∧ preludeFor t = .ok pre ∧
      decodeRecords limits records = .ok constants ∧
      checkConstantsTiered hash t pre constants blobs hint limits.fold = .ok (env, ts) :=
  sorry

/-- **Model existence for the tiered entry's logical part**: the logical
environment `env` has a set-theoretic model in every `SetTheory V`.
(Source: `IxCK/Kernel/Admission/TierTheorems.lean`) -/
theorem checkBytesTiered_has_model (V : Type u) [Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
    {binding : Binding} {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon} {ts : List (TierConst .anon)}
    (h : checkBytesTiered hash binding limits records blobs hint = .ok (env, ts)) :
    Nonempty (Ix.Kernel.Model V env) :=
  sorry

/-- **The typing-tier guarantee at `checkBytesTiered`**: `env` is well formed
and misses every tier constant, and every tier constant is `TypedIn`.
(Source: `IxCK/Kernel/Admission/TierTheorems.lean`) -/
theorem checkBytesTiered_typed (V : Type u) [Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
    {binding : Binding} {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon} {ts : List (TierConst .anon)}
    (h : checkBytesTiered hash binding limits records blobs hint = .ok (env, ts)) :
    Ix.Kernel.EnvWF env ∧ (∀ c ∈ ts, env.find? c.cv.name = none) ∧
      ∃ tds : List (TierDecl .anon), ∀ c ∈ ts, TypedIn env tds ts c :=
  sorry

end Ix.Kernel.Admission
