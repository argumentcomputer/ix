import IxCCArgument.ReadingBridge
import Ix.IxVM_A.Consistency.Restrict

/-!
# A restriction from three facts, and the closure of IxCK's reading (`IxCCArgument.RestrictFacts`)

With the key set `small`'s own keys (`KeysOf`), a restriction (`Restricts`) splits into three facts
(`restricts_of_facts`), lookups agreeing on those keys by distinct names:

1. `InstalledAmong`: every constant of `small` is one of `big`'s;
2. `TablesAgree`: the two have the same projection tables;
3. `ReadClosed`: `small` mentions only its own keys (in its types, definition values, recursor
   rules and projection tables, a string literal mentioning the string-literal keys) and holds
   `Nat.zero`, `Nat.succ` and the basis keys.

Facts 1 and 2 for `big` IxVM's claimed environment and `small` IxCK's reading are false on honest
runs (the review of 2026-11-25, section 2: hints, theorem values, capability records, modeled
structures, native recursors, extra tables), so they are no longer asked of the IxVM workstream;
`plans/BRIDGE-V2.md` replaces them by a transport. Fact 3 at IxCK's reading (`ReadEnvClosed`) is
IxCC's own and stays needed by every route: whatever relates IxVM's environment to IxCK's reading
reads it at `r.kenv`'s keys only, and so needs `r.kenv` closed under its references.
-/

set_option autoImplicit false

namespace IxCC.Argument

open IxCC.Correct (EnvReading readEnv)

/-- The keys of `e`'s constants. -/
def KeysOf (e : Ix.Kernel.Env .anon) (n : Ix.Kernel.Key .anon) : Prop :=
  ∃ c ∈ e.consts, c.name = n

/-- **Fact 1**: `small`'s constants are `big`'s. -/
def InstalledAmong (big small : Ix.Kernel.Env .anon) : Prop :=
  ∀ c ∈ small.consts, c ∈ big.consts

/-- **Fact 2**: the same projection tables. -/
def TablesAgree (big small : Ix.Kernel.Env .anon) : Prop :=
  ∀ T i, small.findProj? T i = big.findProj? T i

/-- **Fact 3** (literal-aware): `small` mentions only its own keys, in its stored types,
definitions' values, recursor rules and projection tables (`RefsInL`: a string literal mentions
the string-literal keys, a projection its structure), and holds `Nat.zero`, `Nat.succ`, `False`,
`Eq` and the two `Bool` constructors. -/
def ReadClosed (small : Ix.Kernel.Env .anon) : Prop :=
  IxCC.Correct.Lit.NatKeys (KeysOf small) ∧
    (∀ c ∈ small.consts, IxCC.Correct.Lit.RefsInL (KeysOf small) c.toConstantVal.type) ∧
    (∀ cv value hint, Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ small.consts →
      IxCC.Correct.Lit.RefsInL (KeysOf small) value) ∧
    (∀ cv mI rP rules, Ix.Kernel.ConstantInfo.recInfo cv mI rP rules ∈ small.consts →
      ∀ rl ∈ rules, IxCC.Correct.Lit.RefsInL (KeysOf small) rl.rhs) ∧
    KeysOf small Ix.Kernel.falseName ∧ KeysOf small Ix.Kernel.eqName ∧
    (KeysOf small Ix.Kernel.boolTrueName ∧ KeysOf small Ix.Kernel.boolFalseName) ∧
    (∀ T i entry, small.findProj? T i = some entry → KeysOf small T → KeysOf small entry.ctor) ∧
    (∀ T i entry, small.findProj? T i = some entry → KeysOf small T →
      IxCC.Correct.Lit.RefsInL (KeysOf small) entry.body)

/-- With distinct names in `big` and `small`'s constants among `big`'s, the two agree on every
key of `small`. -/
theorem find?_agree {big small : Ix.Kernel.Env .anon}
    (hnd : (big.consts.map (·.name)).Nodup) (hsub : InstalledAmong big small)
    {n : Ix.Kernel.Key .anon} (hn : KeysOf small n) : small.find? n = big.find? n := by
  obtain ⟨c, hc, rfl⟩ := hn
  cases hs : small.find? c.name with
  | none =>
    unfold Ix.Kernel.Env.find? at hs
    have := List.find?_eq_none.mp hs c hc
    simp at this
  | some c₁ =>
    cases hb : big.find? c.name with
    | none =>
      unfold Ix.Kernel.Env.find? at hb
      have := List.find?_eq_none.mp hb c (hsub c hc)
      simp at this
    | some c₂ =>
      congr 1
      exact IxVM.Consistency.eq_of_name_eq hnd
        (hsub _ (Ix.Kernel.Semantics.Env.find?_mem hs)) (Ix.Kernel.Semantics.Env.find?_mem hb)
        ((Ix.Kernel.Semantics.Env.find?_name hs).trans
          (Ix.Kernel.Semantics.Env.find?_name hb).symm)

/-- **The three facts give the restriction**, at the key set `KeysOf small`. -/
theorem restricts_of_facts {big small : Ix.Kernel.Env .anon}
    (hnd : (big.consts.map (·.name)).Nodup) (h1 : InstalledAmong big small)
    (h2 : TablesAgree big small) (h3 : ReadClosed small) : Restricts big small := by
  obtain ⟨hlit, htype, hvalue, hrhs, hF, hE, hbool, hctor, hbody⟩ := h3
  exact ⟨KeysOf small, fun _ hn => find?_agree hnd h1 hn, fun T i _ => h2 T i, hlit, h1,
    fun c hc => ⟨c, hc, rfl⟩, htype, hvalue, hrhs, hF, hE, hbool, hctor, hbody⟩

/-- IxVM's claimed environment has distinct names where its environment does. -/
theorem claimedEnv_nodup {envR : Ix.Kernel.Env .anon}
    (h : (envR.consts.map (·.name)).Nodup) :
    ((IxVM.Consistency.claimedEnv envR).consts.map (·.name)).Nodup :=
  h.sublist ((List.filter_sublist (l := envR.consts)).map _)

/-- **Fact 3, IxCK's reading alone**: every reading `readEnv` returns is closed. -/
def ReadEnvClosed : Prop :=
  ∀ (env : IxCC.Ixon.V3.Env) (limits : Ix.Kernel.Admission.Limits) (r : EnvReading),
    readEnv env limits = .ok r → ReadClosed r.kenv

end IxCC.Argument
