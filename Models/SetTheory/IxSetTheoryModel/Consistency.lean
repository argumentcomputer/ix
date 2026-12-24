import IxSetTheoryModel.Carneiro
import IxCK.Kernel.Admission.Theorems

/-!
# The certified checker's consistency under Carneiro's hypothesis

The checker's theorems hold in every `Ix.Kernel.SetTheory V`
(`Ix.Kernel.Admission.Theorems`). With the instance on Mathlib's `ZFSet` built
from `ω` inaccessible cardinals (`zfSetTheoryOfCarneiro`), they hold in
a concrete model: every environment the certified Ixon entry accepts, at any
content hash and under any role table, has a model in `ZFSet`, and no
accepted constant has `False`'s role key as its type. The inaccessible cardinals remain a hypothesis.
-/

universe u

namespace IxSetTheoryModel

open Ix.Kernel.Admission (checkBytes checkBytesWith)

/-- **Every input the certified Ixon entry accepts has a model in `ZFSet`**,
given `ω` strongly inaccessible cardinals. -/
theorem checkBytes_has_ZFSet_model (h : OmegaInaccessibles.{u}) {hash : ByteArray → Address}
    {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
    {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (accepted : checkBytes hash binding limits records blobs hint = .ok env) :
    Nonempty (@Ix.Kernel.Model .anon ZFSet.{u} (zfSetTheoryOfCarneiro h) env) :=
  @Ix.Kernel.Admission.checkBytes_has_model ZFSet.{u} (zfSetTheoryOfCarneiro h)
    hash binding limits records blobs hint env accepted

/-- **Every input accepted by `checkBytesWith` (at any prelude) has a model in `ZFSet`** (`IX-15`),
given `ω` strongly inaccessible cardinals. -/
theorem checkBytesWith_has_ZFSet_model (h : OmegaInaccessibles.{u}) {hash : ByteArray → Address}
    {binding : Ix.Kernel.Admission.Binding} {pre : Ix.Kernel.Reader.Prelude .anon}
    {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
    {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (accepted : checkBytesWith hash binding pre limits records blobs hint = .ok env) :
    Nonempty (@Ix.Kernel.Model .anon ZFSet.{u} (zfSetTheoryOfCarneiro h) env) :=
  @Ix.Kernel.Admission.checkBytesWith_has_model ZFSet.{u} (zfSetTheoryOfCarneiro h)
    hash binding pre limits records blobs hint env accepted

/-- **No accepted constant proves `False`**, given `ω` strongly
inaccessible cardinals. -/
theorem checkBytes_no_proof_of_False (h : OmegaInaccessibles.{u}) {hash : ByteArray → Address}
    {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
    {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (accepted : checkBytes hash binding limits records blobs hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const Ix.Kernel.falseName [] → False :=
  @Ix.Kernel.Admission.checkBytes_no_proof_of_False ZFSet.{u} (zfSetTheoryOfCarneiro h)
    hash binding limits records blobs hint env accepted

/-- **No constant accepted by `checkBytesWith` (at any prelude) proves `False`** (`IX-15`),
given `ω` strongly inaccessible cardinals. -/
theorem checkBytesWith_no_proof_of_False (h : OmegaInaccessibles.{u}) {hash : ByteArray → Address}
    {binding : Ix.Kernel.Admission.Binding} {pre : Ix.Kernel.Reader.Prelude .anon}
    {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
    {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (accepted : checkBytesWith hash binding pre limits records blobs hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (Ix.Kernel.roleKey .false) [] → False :=
  @Ix.Kernel.Admission.checkBytesWith_no_proof_of_False ZFSet.{u} (zfSetTheoryOfCarneiro h)
    hash binding pre limits records blobs hint env accepted

end IxSetTheoryModel
