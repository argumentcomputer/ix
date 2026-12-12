import IxCCArgument.RestrictFacts
import IxCCCorrect.ReadClosure

/-!
# Fact 3 (`ReadEnvClosed`): the closure of the reading (`IxCCArgument.ReadClosed`)

**The statement is literal-aware (orchestrator-approved, 2026-11-25).** Its first version asked
every reading to hold the five string-literal keys `String.ofList`, `List.nil`, `List.cons`,
`Char` and `Char.ofNat` (`LitKeys`), which is false: `readEnv` does not ask for them (the prelude
`prepare` checks is `Eq`, `Nat`, `PUnit`, `Empty`, `False`, the quotient package, `And` and
`Bool`, and a role table need not bind the string roles). Evaluated witnesses (box jobs
`rc3-litcex`, `rc3-probe2`): `IxCC/fixtures/corpus/grounding/decide.ixe` and 20 more of the 22
committed corpus closures probed, and `tests-kernel-front`'s `v5Suite` environment, which IxCK's
full checker accepts. The restriction needs the string keys only at the string literals a reading
stores, which is what `ReadClosed` now asks (`IxCC.Correct.Lit.RefsInL`, `restrictLit`), and what
IxCK's gate `Expr.constsResolve` demands.

**What holds** (`readEnv_closure`): every closure conjunct of `ReadClosed` at every reading, given
the modeled route keeps the invariant (`ModeledRouteKeeps`, `IxCCCorrect.ReadClosure`).
`readEnvClosed_of_keys` reduces `ReadEnvClosed` to its key conjuncts under the same hypothesis.
-/

set_option autoImplicit false

namespace IxCC.Argument

open IxCC.Correct (EnvReading readEnv)
open IxCC.Correct.Closure
open IxCC.Correct.Lit (NatKeys RefsInL)

theorem keysOf_eq_heldIn (e : Ix.Kernel.Env .anon) : KeysOf e = HeldIn e := rfl

/-- **The closure conjuncts of `ReadClosed` hold at every reading**, given the modeled route keeps
the invariant. -/
theorem readEnv_closure (hmod : ModeledRouteKeeps) {env : IxCC.Ixon.V3.Env}
    {limits : Ix.Kernel.Admission.Limits} {r : EnvReading} (h : readEnv env limits = .ok r) :
    (∀ c ∈ r.kenv.consts, RefsInL (KeysOf r.kenv) c.toConstantVal.type) ∧
      (∀ cv value hint, Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ r.kenv.consts →
        RefsInL (KeysOf r.kenv) value) ∧
      (∀ cv mI rP rules, Ix.Kernel.ConstantInfo.recInfo cv mI rP rules ∈ r.kenv.consts →
        ∀ rl ∈ rules, RefsInL (KeysOf r.kenv) rl.rhs) ∧
      (∀ T i entry, r.kenv.findProj? T i = some entry → KeysOf r.kenv T →
        KeysOf r.kenv entry.ctor) ∧
      (∀ T i entry, r.kenv.findProj? T i = some entry → KeysOf r.kenv T →
        RefsInL (KeysOf r.kenv) entry.body) :=
  readEnv_closedTerms hmod h

/-- **`ReadEnvClosed` from its key conjuncts**, given the modeled route keeps the invariant. -/
theorem readEnvClosed_of_keys (hmod : ModeledRouteKeeps)
    (hkeys : ∀ (env : IxCC.Ixon.V3.Env) (limits : Ix.Kernel.Admission.Limits) (r : EnvReading),
      readEnv env limits = .ok r →
        NatKeys (KeysOf r.kenv) ∧ KeysOf r.kenv Ix.Kernel.falseName ∧
          KeysOf r.kenv Ix.Kernel.eqName ∧
          (KeysOf r.kenv Ix.Kernel.boolTrueName ∧ KeysOf r.kenv Ix.Kernel.boolFalseName)) :
    ReadEnvClosed := by
  intro env limits r h
  obtain ⟨hnat, hF, hE, hbool⟩ := hkeys env limits r h
  obtain ⟨htype, hvalue, hrhs, hctor, hbody⟩ := readEnv_closure hmod h
  exact ⟨hnat, htype, hvalue, hrhs, hF, hE, hbool, hctor, hbody⟩

end IxCC.Argument
