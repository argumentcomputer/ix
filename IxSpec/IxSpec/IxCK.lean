import IxCK.Kernel.Admission
import IxCK.Kernel.Denotes
import IxCK.Kernel.Cached.Installed

/-!
# IxCK is sound

IxCK is the proof checker. `checkDecls` checks a batch of declarations;
`checkBytes` is the same check starting from bytes (tour §3 and §5). Whatever
either accepts has a model in set theory, so none of its constants proves
`False` (tour §4).

Proofs are omitted (`sorry`).
-/

namespace Ix.Kernel

open Ix.Kernel.Cached (checkDecls)

universe w

/-- **The main theorem.** Every environment the checker accepts has a model in
every set theory `V`, whatever extra evidence `ev` it was given. -/
theorem model_exists {md : Mode} [md.Certified] (V : Type w) [SetTheory V]
    (ev : Evidences md) (ds : Array (Declaration md)) (env : Env md)
    (accepted : checkDecls .verified ev ds = .ok env) :
    Nonempty (Model V env) :=
  sorry

/-- **Consistency of accepted environments**: every environment accepted by
`checkDecls` is consistent (`Consistent env`: none of its constants has type
`False`). -/
theorem checkDecls_consistent {md : Mode} [md.Certified] (V : Type w) [SetTheory V]
    (ev : Evidences md) (ds : Array (Declaration md)) (env : Env md)
    (accepted : checkDecls .verified ev ds = .ok env) :
    Consistent env :=
  sorry

end Ix.Kernel

namespace Ix.Kernel.Admission

open Ix.Kernel (ConstRef)

universe u

/-- **Model existence for `checkBytes`**: every environment `checkBytes` accepts,
for any hash function `hash` and any role table `binding`, has a model
`Ix.Kernel.Model V env` in every set theory `V`. -/
theorem checkBytes_has_model (V : Type u) [Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
    {binding : Binding} {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytes hash binding limits records blobs hint = .ok env) :
    Nonempty (Ix.Kernel.Model V env) :=
  sorry

/-- **No proof of `False`** (for every hash and role table): no constant of an
accepted environment has the built-in `False` as its type. -/
theorem checkBytes_no_proof_of_False (V : Type u) [Ix.Kernel.SetTheory V]
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytes hash binding limits records blobs hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (Ix.Kernel.roleKey .false) [] → False :=
  sorry

end Ix.Kernel.Admission
