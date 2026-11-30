import IxCCArgument.EnvAdmission
import IxCK.Kernel.Model.Restrict
import IxCCArgument.RestrictLit

/-!
# Restricting IxVM's model (`IxCCArgument.ReadingBridge`)

`IxVMReadsIxCC X` asks for a model of IxCK's reading `r.kenv` from IxVM's consistent reading, which
has a model of `claimedEnv envR` (`ConsistentReadOverAt`'s last conjunct) for IxVM's environment
`envR`. IxCK exports one step between two environments: a model restricts to a sub-environment that
agrees with it on a key set closed under the references of the sub-environment's stored terms
(`Ix.Kernel.Model.restrict`; here its literal-aware form `restrictLit`, `IxCCArgument.RestrictLit`).
`Restricts` is that step's hypothesis as one proposition, and `hasModel_of_restricts` the step.

Literal restriction asks for every constant of `r.kenv` to be one of IxVM's, hints, theorem
values and capability records included, and for the same projection table at every structure of
the key set. The review
of 2026-11-25 (`plans/ixcc/IXVM-BRIDGE-REVIEW-2026-11-25.md`, sections 2 and 4) shows that IxVM's
environment differs from IxCK's in data the model does not read, so the bridge goes through a
transport modulo that data instead (`plans/BRIDGE-V2.md`); `Restricts` stays as the special case.
The obligations that asked for a restriction at every `ConsistentReadOver` witness
(`IxVMReadingRestricts`, `IxVMInstalledAmong`, `IxVMTablesAgree`, `IxVMFullModel`,
`IxVMInstallAgrees`) are withdrawn: a universal over witnesses that `StoredAs` constrains only up to
annotation is false (review, section 1.3).
-/

set_option autoImplicit false

namespace IxCC.Argument

open IxCC.Correct (HasModel)

universe u

/-- **`small` is a restriction of `big`** in `restrictLit`'s sense (`IxCCArgument.RestrictLit`): for
some key set `K`, the two agree on lookups at `K` and on projection tables at structures in `K`,
`small`'s constants are `big`'s, and `K` holds `small`'s names and every key its stored types,
definition values, recursor rules and projection tables mention (literal-aware, `RefsInL`: a string
literal mentions the string keys, a projection its structure), `Nat.zero` and `Nat.succ`, and
`False`, `Eq` and the two `Bool` constructors. -/
def Restricts (big small : Ix.Kernel.Env .anon) : Prop :=
  ∃ K : Ix.Kernel.Key .anon → Prop,
    (∀ n, K n → small.find? n = big.find? n) ∧
    (∀ T i, K T → small.findProj? T i = big.findProj? T i) ∧
    IxCC.Correct.Lit.NatKeys K ∧
    (∀ c ∈ small.consts, c ∈ big.consts) ∧
    (∀ c ∈ small.consts, K c.name) ∧
    (∀ c ∈ small.consts, IxCC.Correct.Lit.RefsInL K c.toConstantVal.type) ∧
    (∀ cv value hint, Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ small.consts →
      IxCC.Correct.Lit.RefsInL K value) ∧
    (∀ cv mI rP rules, Ix.Kernel.ConstantInfo.recInfo cv mI rP rules ∈ small.consts →
      ∀ rl ∈ rules, IxCC.Correct.Lit.RefsInL K rl.rhs) ∧
    K Ix.Kernel.falseName ∧ K Ix.Kernel.eqName ∧
    (K Ix.Kernel.boolTrueName ∧ K Ix.Kernel.boolFalseName) ∧
    (∀ T i entry, small.findProj? T i = some entry → K T → K entry.ctor) ∧
    (∀ T i entry, small.findProj? T i = some entry → K T → IxCC.Correct.Lit.RefsInL K entry.body)

/-- **A model in every set theory restricts** (`restrictLit`, literal-aware). -/
theorem hasModel_of_restricts {big small : Ix.Kernel.Env .anon} (h : Restricts big small)
    (hM : HasModel.{u} big) : HasModel.{u} small := by
  intro V _
  obtain ⟨K, hfind, hproj, hlit, hsub, hname, htype, hvalue, hrhs, hF, hE, hbool, hctor, hbody⟩ :=
    h
  obtain ⟨M⟩ := hM V
  exact ⟨restrictLit M hfind hproj hlit hsub hname htype hvalue hrhs hF hE hbool hctor hbody⟩

end IxCC.Argument
