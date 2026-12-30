import Ix.Cert.StrongCommutation
import Ix.LeanIngress.Rename
import Ix.LeanIngress.NominalQuotient
import IxCK.Kernel.Verify.Rename.Frame
import Ix.Cert.EvidenceCheck
import Ix.Cert.Quotient
import Ix.Cert.RoleClosure
import Ix.Cert.Closure
import Ix.Cert.Stream

/-! # Compiler correctness over quotient Source

The final statement of the certification (`CompileCorrect`). Its Source side is
quotient Source at the compiled artifact (`SourceAcceptsQ`): Lean with its alias
fibers collapsed, obtained per artifact from the executed quotient check
(`sourceAcceptsQ_of_check`). Its premises are, besides the compile's own report:

* the artifact's role binding and address map: every published role name sits at
  its role's address in the default table (`PublishedRolesBound`), and every
  published name agrees with the artifact's address map (`PublishedAgree`); both
  are decided on the artifact (`artifactCheck`);
* the pinned role configuration: the table's certificates check on their
  committed closure (`RoleClosure.RoleEvidenceChecks`, a closed proposition about
  the pinned data, decided once by `RoleClosure.roleEvidenceCheck`).

Its conclusion: the compiler published the closure, Ixon accepts the compiled
closure at the reference level, the environment Ixon installs from it is quotient
Source's environment with its names renamed injectively to the artifact's addresses,
every constant reading as its own renamed key (`RenamesSource`: the same types and
values, theorem statements and proofs included), every constant of the closure, a
dropped alias included, reads as a compiled constant, except the constants represented
by the inert `sorryAx` role (`sorryAx` and the axioms α-equal to it)
(`ReadingCovers`), and for every strong
model of the compiled environment there is one value model of quotient Source,
for the whole closure, all levels and valuations, in which every constant
denotes what its reading denotes (`CommutesStrong`).

On executed checks only (`CompileCorrect.checked`): the computed closure, the
quotient check, the compile with its checks wired (`compileChecked`), the role
table's certificate check and the report's failures give the conclusion, and with it `IxonCommutesStrongRef`.

The reading takes a role key's address from the role table (`readingAt`). The
older `reading` looks it up by the role's Lean name among the published names,
which misses a representative that the table rule makes a role key when no name
spelling the role's Lean name is published; the two agree wherever `reading` is
defined (`readingAt_of_reading`), so the conclusion gives
`IxonCommutesStrongRef` (`IxonCommutesCovering.toStrongRef`).

The statement is partial correctness: a closure quotient Source does not accept,
a compile that fails, a closure with a failed constant and a compile whose
checks fail are outside it. Nominal Source reaches it at the
instances where nominal and quotient Source agree (`CompileCorrect.nominal`). -/

namespace Ix.Cert

open Ix.Kernel (Env SetTheory)

universe w

/-! ## The reading at the role table -/

/-- **The quotient key of an input name**: its ingress key, renamed onto its
alias fiber's representative under the table rule (`Ix.LeanIngress.fiberAliasAt`
at the table `t`'s inverse), as quotient Source keys it. -/
def quotientKey (ixe : Ixon.Env) (t : Ix.Kernel.RoleTable) (n : Ix.Name) : Ix.Kernel.Key .source :=
  Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t))
    (Ix.LeanIngress.ingressKey n)

/-- **The address the artifact gives a quotient Source key**: an input key's
published address, by ingress name (`Ix.LeanIngress.sourceAddrs`, the map IxCK
renames quotient Source by); a role key's address in the role table `t`, which the
reader keys by the role; none for a derived key. -/
def keyAddress (ixe : Ixon.Env) (t : Ix.Kernel.RoleTable) :
    Ix.Kernel.Key .source → Option Address
  | .id n => (Ix.LeanIngress.sourceAddrs ixe)[n]?
  | .role r => t.addressOf? r
  | .aux _ _ => none

/-- **The reading at the role table**: the compiled term the artifact reads the
quotient Source constant `c` as. That is the constant the reader keys `c`'s
address by (`keyAddress`), applied to `c`'s own level parameters by position. -/
def readingAt (ixe : Ixon.Env) (t : Ix.Kernel.RoleTable) (cx : Ix.Kernel.Reader.Ctx .anon)
    (c : Ix.Kernel.ConstantInfo .source) : Option (Ix.Kernel.Expr .anon) := do
  let a ← keyAddress ixe t c.name
  let k ← (cx.keyAt a).toOption
  pure (.const k (c.toConstantVal.levelParams.map .param))

/-- **Reading totality and alias coverage.** Every constant `n` of the closure
`sub`, under the name `sub` stores it under, has a constant in quotient Source's
environment under its quotient key (its alias fiber's representative,
`quotientKey`); the artifact publishes `n` at the address that representative
reads at, so a dropped alias name reads as its representative; and the
representative has a reading.

The names are the stored ones (`(n, ci) ∈ sub.consts.toList`), not every name a
lookup answers: `Ix.Name`'s `==` compares stored hashes only, so a lookup of `sub`
also answers every respelling of a stored name that keeps its hash, and the quotient
key reads the spelling. Quantified over those, the coverage would need a published
name for each of infinitely many spellings, and fails at every instance whose closure
is not empty.

The constants represented by `sorryAx`'s role (`quotientKey ixe t n =
Ix.Kernel.sorryAxName`) are left out: the checker accepts their declaration and, by
design, installs nothing for it (an inert role), so neither side has a constant for
them, and this statement says nothing about any constant the artifact publishes at
`sorryAx`'s role address. These are `sorryAx` itself and any axiom α-equal to it, such
as `axiom myAx (α : Sort u) (synthetic := false) : α`, which compiles to `sorryAx`'s
record and so is represented by its role. Any use of one is declined. -/
def ReadingCovers (ixe : Ixon.Env) (t : Ix.Kernel.RoleTable) (cx : Ix.Kernel.Reader.Ctx .anon)
    (sub : Ix.Environment) (envQ : Env .source) : Prop :=
  ∀ n ci, (n, ci) ∈ sub.consts.toList → quotientKey ixe t n ≠ Ix.Kernel.sorryAxName →
    (quotientKey ixe t n).isCompilerTrust = false →
    ∃ c ∈ envQ.consts, c.name = quotientKey ixe t n ∧
      keyAddress ixe t c.name = (ixe.named.get? n).map (·.addr) ∧
      (readingAt ixe t cx c).isSome = true

/-- **The compiled closure is quotient Source, renamed.** Let `f` be the renaming of
quotient Source's names to the artifact's addresses (`Ix.LeanIngress.evAddr` at the
committed quotient bundle `b`: a name the artifact publishes goes to its published address,
a name only the bundle holds to its bundle address). Then:

* `f` is injective on every name `envQ` mentions, and the environment `envA` that Ixon's
  check installs from the compiled closure is exactly `envQ` with every name renamed by `f`
  (`Ix.Kernel.EnvRel`): the same constants in the same order, each with the same type, the
  same value (a definition's, and a theorem's proof), the same inductive, constructor and
  recursor data, and nothing added or dropped;
* every constant `c` of quotient Source reads (`readingAt`, in the reader's context `cx`) as
  its own renamed key `f c.name` at its own level parameters, and `envA` holds `c` renamed
  there.

This is the syntactic half of correctness, and it needs no model. A compiler that published
`theorem foo : True := trivial` for Lean's `theorem foo : 2 + 2 = 4 := rfl` would install a
theorem whose type is `True`, which is not `2 + 2 = 4` renamed. `CommutesStrong` alone does
not exclude that: a proposition denotes a truth value and every proof denotes the proof
point, so it only says that the source statement holds in the model.

Why this form. It is the strongest fact the proof already holds: the composition obtains it
from the reader's streams (`Obligation.ReaderStreams`: the reader's prepared declarations are
quotient Source's, renamed by `f`) through the renamed Source run, and its reading clause from
the reader's keys (`Obligation.ReadingKeys`). It is stated over the installed environment
rather than the reader's declaration stream because that environment is what the acceptance
conjunct (`IxonAcceptsRef`) and the commutation conjunct read, and the stream would put the
reader's prelude and preparation into the statement. "Quotient Source" is Lean's constants
ingressed, renamed onto their alias fibers and lowered by IxCK's reader
(`Ix.Kernel.Reader.lowerInductive`, `lowerDefinition`), so the equality is with that lowering,
not with Lean's kernel objects themselves. -/
def RenamesSource (ixe : Ixon.Env) (t : Ix.Kernel.RoleTable) (cx : Ix.Kernel.Reader.Ctx .anon)
    (envQ : Env .source) (envA : Env .anon) : Prop :=
  ∃ b, Ix.RoleEvidence.quotientBundle () = .ok b ∧
    Ix.Kernel.EnvRel
      (fun n => Ix.LeanIngress.QRepAt ixe (Ix.LeanIngress.roleAtMap t) n ∨
        Ix.LeanIngress.BundleOnly ixe b n)
      (Ix.LeanIngress.evAddr ixe b) envQ envA ∧
    ∀ c ∈ envQ.consts, ∀ e, readingAt ixe t cx c = some e →
      e = .const (c.name.map (Ix.LeanIngress.evAddr ixe b)) (c.toConstantVal.levelParams.map .param) ∧
      envA.find? (c.name.map (Ix.LeanIngress.evAddr ixe b)) =
        some (c.mapKeys (Ix.LeanIngress.evAddr ixe b))

/-- **The compiled closure is accepted, is quotient Source renamed, is read totally, and
commutes**: Ixon accepts, at the reference level, the compiled closure of the addresses `ixe`
publishes for `sub`, under the default role table, within some resource limits and in some
order that respects its references; the environment it installs is quotient Source's `envQ`
renamed to the artifact's addresses, every constant reading as its renamed key
(`RenamesSource`); in the reader's context of that run, every constant of `sub` reads
(`ReadingCovers`); and every strong model of the compiled environment gives one value model
of quotient Source's `envQ` through the reading (`CommutesStrong`). -/
def IxonCommutesCovering (ixe : Ixon.Env) (sub : Ix.Environment) (t : Ix.Kernel.RoleTable)
    (envQ : Env .source) : Prop :=
  ∃ binding, Ix.Kernel.Admission.defaultBinding = .ok binding ∧
    ∃ limits order envA cx,
      IxonAcceptsRef binding limits ixe (Seed ixe sub) order envA ∧
      admissionContext binding limits ixe order = some cx ∧
      RenamesSource ixe t cx envQ envA ∧
      CommutesStrong.{w} (readingAt ixe t cx) envQ envA ∧
      ReadingCovers ixe t cx sub envQ

/-! ## The artifact's role binding and address map

Two facts the final statement reads off the artifact are decided on it, with
proved deciders (`Ix.Cert.publishedRolesBound_iff`, `Ix.Cert.publishedAgree_iff`):
every published role name sits at its role's address in the default role table,
and every published name agrees with the artifact's address map (two published
names with one ingress name share an address). The checked compile
(`compileChecked`) runs them after `compileReport`. An input that holds a
constant under a role's Lean name with other content is refused there. A third check, on the artifact and the committed
role data, makes quotient Source's evidence bundle the role table's evidence there
(`Ix.Cert.EvidenceCheck.evidenceCheck`, sound by `evidenceCheck_sound`). -/

/-- **The artifact checks** at the role table `t`: every published role name sits
at its role's address (`publishedRolesBound`), every published name agrees with
the artifact's address map (`publishedAgree`), and quotient Source's evidence bundle
agrees with the role table's evidence on the artifact (`EvidenceCheck.evidenceCheck`). -/
def artifactCheck (t : Ix.Kernel.RoleTable) (ixe : Ixon.Env) : Except String Unit :=
  if publishedRolesBound t ixe then
    if publishedAgree ixe then EvidenceCheck.evidenceCheck t ixe
    else .error "artifact check: two published names with one ingress name are at different addresses"
  else
    .error "artifact check: a published role name is not at its role's address in the role table"

/-- **The artifact checks are sound**: their success gives the three facts. -/
theorem artifactCheck_sound {t : Ix.Kernel.RoleTable} {ixe : Ixon.Env}
    (h : artifactCheck t ixe = .ok ()) :
    PublishedRolesBound t ixe ∧ PublishedAgree ixe ∧ EvidenceCheck.EvidenceAgrees t ixe := by
  unfold artifactCheck at h
  split at h
  · rename_i hb
    split at h
    · rename_i ha
      exact ⟨(publishedRolesBound_iff t ixe).mp hb, (publishedAgree_iff ixe).mp ha,
        EvidenceCheck.evidenceAgrees_of_check h⟩
    · cases h
  · cases h

/-- **The compile with its checks wired**, at the role table `t` (the default one,
`Ix.Kernel.Reader.defaultTable`, where a statement fixes it): `compileReport`, then
the artifact checks (`artifactCheck`); a failure of the checks is the compile's. -/
def compileChecked (t : Ix.Kernel.RoleTable) (env : Ix.Environment) :
    Except String (Ixon.Env × Failures) := do
  let out ← compileReport env
  artifactCheck t out.1
  pure out

/-- A checked compile is a `compileReport` result that the artifact checks passed. -/
theorem compileChecked_ok {t : Ix.Kernel.RoleTable} {env : Ix.Environment} {ixe : Ixon.Env}
    {failures : Failures} (h : compileChecked t env = .ok (ixe, failures)) :
    compileReport env = .ok (ixe, failures) ∧ artifactCheck t ixe = .ok () := by
  have e : compileChecked t env = Except.bind (compileReport env) fun out =>
      Except.bind (artifactCheck t out.1) fun _ => Except.ok out := rfl
  rw [e] at h
  cases hr : compileReport env with
  | error err => rw [hr] at h; cases h
  | ok out =>
    rw [hr] at h
    change Except.bind (artifactCheck t out.1) (fun _ => Except.ok out) = Except.ok (ixe, failures) at h
    cases hc : artifactCheck t out.1 with
    | error err => rw [hc] at h; cases h
    | ok u =>
      rw [hc] at h
      change Except.ok out = Except.ok (ixe, failures) at h
      cases h
      cases u
      exact ⟨rfl, hc⟩

/-! ## The statement -/

/-- **Compiler correctness, per root, over quotient Source.** Fix the default role
table `t`. Suppose quotient Source accepts the closure `sub` of `roots` in `env` at
the artifact `ixe`, grouped as the compiler groups it, installing `envQ`;
`compileReport env` returns `ixe` with `failures`; no constant of `sub` failed; the
published role names sit at the table's addresses, the published names agree with
the artifact's address map, quotient Source's evidence bundle agrees with the table's
evidence on the artifact (`EvidenceCheck.EvidenceAgrees`); and the table's certificates
check. Then `ixe` publishes every
constant of `sub`, and the compiled closure is accepted, installs `envQ` renamed to the
artifact's addresses, with every type and value its source's (`RenamesSource`), reads every
constant of `sub`, and commutes with `envQ` for every strong target model
(`IxonCommutesCovering`).

The renaming conjunct is what ties each compiled statement to its source statement; the
commutation conjunct alone could not, since propositions denote truth values. It holds
without any model or set theory. The commutation conjunct quantifies over every set theory
`V` with a strong model, which Lean cannot construct: it says something only in a
metatheory with such a `V`. -/
def CompileCorrect : Prop :=
  ∀ (env : Ix.Environment) (roots : List Ix.Name) (sub : Ix.Environment) (ixe : Ixon.Env)
    (failures : Failures) (t : Ix.Kernel.RoleTable) (envQ : Env .source),
    Ix.Kernel.Reader.defaultTable = .ok t →
    SourceAcceptsQ blocksOf env roots sub ixe t envQ →
    compileReport env = .ok (ixe, failures) →
    NoFailure failures sub →
    PublishedRolesBound t ixe →
    PublishedAgree ixe →
    EvidenceCheck.EvidenceAgrees t ixe →
    RoleClosure.RoleEvidenceChecks →
      Published ixe sub ∧ IxonCommutesCovering.{w} ixe sub t envQ

/-! ## The older reading -/

/-- **The two readings agree where the older one is defined**: when every published
name agrees with the artifact's address map and every published role name sits at
its role's address, a constant that `reading` reads is read alike by `readingAt`. -/
theorem readingAt_of_reading {ixe : Ixon.Env} {t : Ix.Kernel.RoleTable}
    {cx : Ix.Kernel.Reader.Ctx .anon} (agree : PublishedAgree ixe) (bound : PublishedRolesBound t ixe)
    {c : Ix.Kernel.ConstantInfo .source} {e : Ix.Kernel.Expr .anon} (h : reading ixe cx c = some e) :
    readingAt ixe t cx c = some e := by
  have address : ∀ a, publishedAddress ixe c.name = some a → keyAddress ixe t c.name = some a := by
    intro a hp
    cases hk : c.name with
    | id n =>
      rw [hk] at hp
      unfold publishedAddress at hp
      obtain ⟨⟨m, d⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hp
      have found := List.find?_some hf
      have inside := List.mem_of_find?_eq_some hf
      simp only [Ix.LeanIngress.nameIs, Bool.and_eq_true] at found
      have hn := (nameIsName_iff m n).mp found.1
      show (Ix.LeanIngress.sourceAddrs ixe)[n]? = some d.addr
      rw [← hn]
      exact agree m d inside
    | role r =>
      rw [hk] at hp
      exact publishedAddress_role bound hp
    | aux k d =>
      rw [hk] at hp
      unfold publishedAddress at hp
      have none : (ixe.named.toList.find? fun (p : Ix.Name × Ixon.Named) =>
          Ix.LeanIngress.nameIs p.1 (.aux k d)) = none :=
        List.find?_eq_none.mpr fun _ _ => by simp [Ix.LeanIngress.nameIs]
      rw [none] at hp
      cases hp
  unfold reading at h
  unfold readingAt
  cases hp : publishedAddress ixe c.name with
  | none => rw [hp] at h; cases h
  | some a =>
    rw [hp] at h
    rw [address a hp]
    exact h

/-- **The conclusion gives the strong reference commutation** with the older
reading, when every published name agrees with the artifact's address map. -/
theorem IxonCommutesCovering.toStrongRef {ixe : Ixon.Env} {sub : Ix.Environment}
    {t : Ix.Kernel.RoleTable} {envQ : Env .source} (agree : PublishedAgree ixe)
    (bound : PublishedRolesBound t ixe) (h : IxonCommutesCovering.{w} ixe sub t envQ) :
    IxonCommutesStrongRef.{w} ixe sub envQ := by
  obtain ⟨binding, pinned, limits, order, envA, cx, accepted, context, -, values, -⟩ := h
  refine ⟨binding, pinned, limits, order, envA, cx, accepted, context, ?_⟩
  intro V _ M
  obtain ⟨N, hN⟩ := values V M
  exact ⟨N, fun c hc e he φ ρ => hN c hc e (readingAt_of_reading agree bound he) φ ρ⟩

/-! ## The statement on the artifact

With coverage proved (`compileCovers`), the statement hypothesised on the report
(`NoFailure`) and the one hypothesised on the artifact (`Published`) are
equivalent. -/

/-- The statement hypothesised on `Published` instead of `NoFailure`. -/
def CompileCorrectPublished : Prop :=
  ∀ (env : Ix.Environment) (roots : List Ix.Name) (sub : Ix.Environment) (ixe : Ixon.Env)
    (t : Ix.Kernel.RoleTable) (envQ : Env .source),
    Ix.Kernel.Reader.defaultTable = .ok t →
    SourceAcceptsQ blocksOf env roots sub ixe t envQ →
    compile env = .ok ixe →
    Published ixe sub →
    PublishedRolesBound t ixe →
    PublishedAgree ixe →
    EvidenceCheck.EvidenceAgrees t ixe →
    RoleClosure.RoleEvidenceChecks →
      IxonCommutesCovering.{w} ixe sub t envQ

/-- Under `CompileCovers`, `CompileCorrect` gives the statement hypothesised on
`Published`: the closure is published, so none of it failed. -/
theorem CompileCorrect.published (hcov : CompileCovers) (h : CompileCorrect.{w}) :
    CompileCorrectPublished.{w} := by
  intro env roots sub ixe t envQ table hs hc hp bound agree quotient evidence
  obtain ⟨failures, hr⟩ := compile_eq_ok.mp hc
  refine (h env roots sub ixe failures t envQ table hs hr (fun n ci hn => ?_) bound agree quotient evidence).2
  exact (hcov env ixe failures hr n ci (hs.1.mem_env hn)).mp (hp n ci hn)

/-- Under `CompileCovers`, the statement hypothesised on `Published` gives
`CompileCorrect`: a closure none of whose constants failed is published. -/
theorem CompileCorrect.of_published (hcov : CompileCovers) (h : CompileCorrectPublished.{w}) :
    CompileCorrect.{w} := by
  intro env roots sub ixe failures t envQ table hs hr hf bound agree quotient evidence
  have hp : Published ixe sub := fun n ci hn =>
    (hcov env ixe failures hr n ci (hs.1.mem_env hn)).mpr (hf n ci hn)
  exact ⟨hp, h env roots sub ixe t envQ table hs (compile_eq_ok.mpr ⟨failures, hr⟩) hp bound
    agree quotient evidence⟩

/-- **`CompileCorrect` on the report is `CompileCorrect` on the artifact**. -/
theorem compileCorrect_iff_published : CompileCorrect.{w} ↔ CompileCorrectPublished.{w} :=
  ⟨CompileCorrect.published compileCovers, CompileCorrect.of_published compileCovers⟩

/-! ## With the checks wired -/

/-- **The statement for the checked compile**: with the artifact checks wired
after `compileReport` (`compileChecked`), the artifact's role binding and address
map hold by construction, and only the Source side, the report's failures and the
pinned role configuration remain. -/
theorem CompileCorrect.artifactChecked (h : CompileCorrect.{w})
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment} {ixe : Ixon.Env}
    {failures : Failures} {t : Ix.Kernel.RoleTable} {envQ : Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (source : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (compiled : compileChecked t env = .ok (ixe, failures))
    (none : NoFailure failures sub) (evidence : RoleClosure.RoleEvidenceChecks) :
    Published ixe sub ∧ IxonCommutesCovering.{w} ixe sub t envQ ∧ PublishedRolesBound t ixe ∧
      PublishedAgree ixe := by
  obtain ⟨report, checked⟩ := compileChecked_ok compiled
  obtain ⟨bound, agree, quotient⟩ := artifactCheck_sound checked
  obtain ⟨published, covering⟩ :=
    h env roots sub ixe failures t envQ table source report none bound agree quotient evidence
  exact ⟨published, covering, bound, agree⟩

/-- **The statement on executed checks.** Take the computed closure of `roots`
(`closure`, correct by `closureCorrect`), the default role table, the executed
quotient check of that closure at the artifact, the compile with its artifact checks
wired (`compileChecked`), the role table's certificate check run once
(`RoleClosure.roleEvidenceCheck`) and the report's failures, decided on the closure.
Then the closure is published, its compiled closure is accepted, reads every
constant of the closure and commutes with quotient Source for every strong target
model, and it does so with the older reading too (`IxonCommutesStrongRef`). The set
theory `V` is what the checks' refinement walks run in; the conclusion quantifies
over every one. -/
theorem CompileCorrect.checked (h : CompileCorrect.{w}) (V : Type w) [SetTheory V]
    (evidence : RoleClosure.roleEvidenceCheck = true)
    {env : Ix.Environment} {roots : List Ix.Name} {ixe : Ixon.Env} {failures : Failures}
    {t : Ix.Kernel.RoleTable} {envQ : Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : Ix.LeanIngress.checkSourceCollapsedBundledAt ixe t (closure env roots)
      (blocksOf (closure env roots)) = .ok envQ)
    (compiled : compileChecked t env = .ok (ixe, failures))
    (none : ((closure env roots).consts.keys.all fun n => !failures.failed n) = true) :
    Published ixe (closure env roots) ∧ IxonCommutesCovering.{w} ixe (closure env roots) t envQ ∧
      IxonCommutesStrongRef.{w} ixe (closure env roots) envQ := by
  have source := sourceAcceptsQ_of_check V (closureCorrect env roots) quotient
  obtain ⟨published, covering, bound, agree⟩ := h.artifactChecked table source compiled
    ((noFailure_iff failures _).mpr none) (RoleClosure.roleEvidenceChecks_of_check V evidence)
  exact ⟨published, covering, covering.toStrongRef agree bound⟩

/-! ## Nominal Source -/

/-- **Nominal Source, at the instances where it agrees with quotient Source**
(`NominalQuotientAgreeAt`): if nominal Source accepts the closure and the instance
link holds, quotient Source accepts it, and the conclusion holds of the quotient
environment. Where the link fails (the deliberately aliased fixtures of
`NominalQuotientAgreeAt`), this says nothing. -/
theorem CompileCorrect.nominal (h : CompileCorrect.{w}) {env : Ix.Environment}
    {roots : List Ix.Name} {sub : Ix.Environment} {ixe : Ixon.Env} {failures : Failures}
    {t : Ix.Kernel.RoleTable} {envS : Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (agreeAt : NominalQuotientAgreeAt env roots sub ixe t)
    (nominal : SourceAccepts blocksOf env roots sub envS)
    (compiled : compileReport env = .ok (ixe, failures)) (none : NoFailure failures sub)
    (bound : PublishedRolesBound t ixe) (agree : PublishedAgree ixe)
    (evidenceAgrees : EvidenceCheck.EvidenceAgrees t ixe) (evidence : RoleClosure.RoleEvidenceChecks) :
    ∃ envQ, SourceAcceptsQ blocksOf env roots sub ixe t envQ ∧
      Published ixe sub ∧ IxonCommutesCovering.{w} ixe sub t envQ := by
  obtain ⟨envQ, quotient⟩ := agreeAt envS nominal
  exact ⟨envQ, quotient, h env roots sub ixe failures t envQ table quotient compiled none bound
    agree evidenceAgrees evidence⟩

/-! ## Strengthened nominal semantic bridge along `Key.subst (fiberAliasAt ixe (roleAtMap t))` -/

/-- **Strong commutation pulls back along `EnvSubstPullback`**: composing
`CommutesStrong read envQ envA` with `EnvSubstPullback ρ envS envQ` yields
`CommutesStrong (fun c => read (ConstantInfo.substKeys ρ c)) envS envA`. -/
theorem CommutesStrong.substPullback {ρ : Ix.LeanIngress.FiberMap}
    {read : Ix.Kernel.ConstantInfo .source → Option (Ix.Kernel.Expr .anon)}
    {envS envQ : Env .source} {envA : Env .anon}
    (hpull : EnvSubstPullback.{w} ρ envS envQ)
    (hcomm : CommutesStrong.{w} read envQ envA) :
    CommutesStrong.{w}
      (fun c => read (Ix.LeanIngress.ConstantInfo.substKeys ρ c)) envS envA := by
  intro V _ M
  obtain ⟨NQ, hNQ⟩ := hcomm V M
  obtain ⟨NS, hNS⟩ := hpull.lawModel V NQ
  refine ⟨NS, fun c hc e hre φ ρv => ?_⟩
  have hd := hNQ (Ix.LeanIngress.ConstantInfo.substKeys ρ c) (hpull.mem hc) e hre φ ρv
  rw [Ix.LeanIngress.ConstantInfo.substKeys_name, ← hNS c.name φ] at hd
  exact hd

/-- **Direct value-model semantic bridge between nominal `envS` and the compiled
Ixon environment `envA`** via quotient `envQ` along the composite key map
`(Key.map (evAddr ixe b)) ∘ (Key.subst (fiberAliasAt ixe (roleAtMap t)))`,
requiring only `EnvSubstModelPullback` (or `EnvSubstRel`, without `LawModel.Rel`):
`ValueModel.Rel` composes directly from `envA` to `envS`, and for every strong
target model `M` of `envA` there is a nominal `ValueModel V envS` in which every
nominal constant `c ∈ envS.consts` whose substituted representative reads in `cx`
is stored in `envA` at its composite compiled key and denotes that key in `envA`. -/
def NominalModelBridgeAt (ixe : Ixon.Env) (sub : Ix.Environment)
    (t : Ix.Kernel.RoleTable) (envS envQ : Env .source) : Prop :=
  let ρ := Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)
  ∃ binding, Ix.Kernel.Admission.defaultBinding = .ok binding ∧
    ∃ limits order envA cx b,
      IxonAcceptsRef binding limits ixe (Seed ixe sub) order envA ∧
      admissionContext binding limits ixe order = some cx ∧
      Ix.RoleEvidence.quotientBundle () = .ok b ∧
      RenamesSource ixe t cx envQ envA ∧
      ReadingCovers ixe t cx sub envQ ∧
      ValueModel.Rel.{w}
        ((Ix.Kernel.Key.map (Ix.LeanIngress.evAddr ixe b)) ∘ (Ix.LeanIngress.Key.subst ρ))
        envS envA ∧
      ∀ (V : Type w) [SetTheory V] (M : Ix.Kernel.Cached.StrongModel V envA),
        ∃ NS : ValueModel V envS,
          ∀ c ∈ envS.consts,
            let cQ := Ix.LeanIngress.ConstantInfo.substKeys ρ c
            let d := Ix.Kernel.ConstantInfo.mapKeys (Ix.LeanIngress.evAddr ixe b) cQ
            cQ ∈ envQ.consts ∧
            ∀ e,
              readingAt ixe t cx cQ = some e →
              e = .const
                ((Ix.LeanIngress.Key.subst ρ c.name).map (Ix.LeanIngress.evAddr ixe b))
                (c.toConstantVal.levelParams.map .param) ∧
              envA.find? ((Ix.LeanIngress.Key.subst ρ c.name).map (Ix.LeanIngress.evAddr ixe b)) =
                some d ∧
              d ∈ envA.consts ∧
              ∀ φ ρv, Ix.Kernel.Denotes M.model.cval envA φ ρv e (NS.cval c.name φ)

/-- **Combining `IxonCommutesCovering` on `envQ` with `EnvSubstModelPullback` from
`envQ` to `envS` yields `NominalModelBridgeAt`** without requiring `LawModel.Rel`,
discharging all intermediate lookup and membership premises in `envQ` and `envA`
directly from `c ∈ envS.consts`. -/
theorem IxonCommutesCovering.nominalModelPullback {ixe : Ixon.Env} {sub : Ix.Environment}
    {t : Ix.Kernel.RoleTable} {envS envQ : Env .source}
    (hcov : IxonCommutesCovering.{w} ixe sub t envQ)
    (hpull : EnvSubstModelPullback.{w}
      (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)) envS envQ) :
    NominalModelBridgeAt.{w} ixe sub t envS envQ := by
  let ρ := Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)
  obtain ⟨binding, hbind, limits, order, envA, cx, hacc, hcx, hren, hcomm, hread⟩ := hcov
  obtain ⟨b, hb, hrel, hrenRead⟩ := hren
  refine ⟨binding, hbind, limits, order, envA, cx, b, hacc, hcx, hb,
    ⟨b, hb, hrel, hrenRead⟩, hread,
    hpull.comp_envRel_valueModel hrel, ?_⟩
  intro V _ M
  obtain ⟨NQ, hNQ⟩ := hcomm V M
  obtain ⟨NS, hNS⟩ := hpull.valueModel V NQ.toValueModel
  refine ⟨NS, fun c hc => ?_⟩
  have hmemQ := hpull.mem hc
  refine ⟨hmemQ, fun e hre => ?_⟩
  obtain ⟨he, hfindA⟩ := hrenRead (Ix.LeanIngress.ConstantInfo.substKeys ρ c) hmemQ e hre
  simp only [Ix.LeanIngress.ConstantInfo.substKeys_name,
    Ix.LeanIngress.ConstantInfo.substKeys_toConstantVal,
    Ix.LeanIngress.ConstantVal.substKeys_levelParams] at he hfindA
  have hmemA : Ix.Kernel.ConstantInfo.mapKeys (Ix.LeanIngress.evAddr ixe b)
      (Ix.LeanIngress.ConstantInfo.substKeys ρ c) ∈ envA.consts :=
    List.mem_of_find?_eq_some hfindA
  refine ⟨he, hfindA, hmemA, fun φ ρv => ?_⟩
  have hd := hNQ (Ix.LeanIngress.ConstantInfo.substKeys ρ c) hmemQ e hre φ ρv
  rw [Ix.LeanIngress.ConstantInfo.substKeys_name, ← hNS c.name φ] at hd
  exact hd

/-- **Construct `NominalModelBridgeAt` directly from `IxonCommutesCovering` and
`EnvSubstRel`** (without `LawModel.Rel`), so callers only need `c ∈ envS.consts`. -/
theorem IxonCommutesCovering.nominalBridgeAt {P : Ix.Kernel.Mode.Id .source → Prop}
    {ixe : Ixon.Env} {sub : Ix.Environment}
    {t : Ix.Kernel.RoleTable} {envS envQ : Env .source}
    (hcov : IxonCommutesCovering.{w} ixe sub t envQ)
    (hrel : EnvSubstRel P
      (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)) envS envQ) :
    NominalModelBridgeAt.{w} ixe sub t envS envQ :=
  hcov.nominalModelPullback hrel.toModelPullback

/-- **Direct semantic bridge between nominal `envS` and the compiled Ixon
environment `envA`** via quotient `envQ` along the composite key map
`(Key.map (evAddr ixe b)) ∘ (Key.subst (fiberAliasAt ixe (roleAtMap t)))`:
both `ValueModel.Rel` and `CommutesStrong` (producing a nominal `LawModel`)
compose directly from `envA` to `envS`, and every nominal constant whose
substituted representative reads in `cx` is stored in `envA` and denotes its
composite compiled key in `envA`. -/
def NominalSemanticBridgeAt (ixe : Ixon.Env) (sub : Ix.Environment)
    (t : Ix.Kernel.RoleTable) (envS envQ : Env .source) : Prop :=
  let ρ := Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)
  ∃ binding, Ix.Kernel.Admission.defaultBinding = .ok binding ∧
    ∃ limits order envA cx b,
      IxonAcceptsRef binding limits ixe (Seed ixe sub) order envA ∧
      admissionContext binding limits ixe order = some cx ∧
      Ix.RoleEvidence.quotientBundle () = .ok b ∧
      RenamesSource ixe t cx envQ envA ∧
      ReadingCovers ixe t cx sub envQ ∧
      ValueModel.Rel.{w}
        ((Ix.Kernel.Key.map (Ix.LeanIngress.evAddr ixe b)) ∘ (Ix.LeanIngress.Key.subst ρ))
        envS envA ∧
      CommutesStrong.{w}
        (fun c => readingAt ixe t cx (Ix.LeanIngress.ConstantInfo.substKeys ρ c))
        envS envA ∧
      ∀ (V : Type w) [SetTheory V] (M : Ix.Kernel.Cached.StrongModel V envA),
        ∃ NS : LawModel V envS,
          ∀ c ∈ envS.consts,
            let cQ := Ix.LeanIngress.ConstantInfo.substKeys ρ c
            let d := Ix.Kernel.ConstantInfo.mapKeys (Ix.LeanIngress.evAddr ixe b) cQ
            cQ ∈ envQ.consts ∧
            ∀ e,
              readingAt ixe t cx cQ = some e →
              e = .const
                ((Ix.LeanIngress.Key.subst ρ c.name).map (Ix.LeanIngress.evAddr ixe b))
                (c.toConstantVal.levelParams.map .param) ∧
              envA.find? ((Ix.LeanIngress.Key.subst ρ c.name).map (Ix.LeanIngress.evAddr ixe b)) =
                some d ∧
              d ∈ envA.consts ∧
              ∀ φ ρv, Ix.Kernel.Denotes M.model.cval envA φ ρv e (NS.cval c.name φ)

/-- **Combining `IxonCommutesCovering` on `envQ` with `EnvSubstPullback` from
`envQ` to `envS` yields `NominalSemanticBridgeAt`**, discharging all intermediate
lookup and membership premises in `envQ` and `envA` directly from `c ∈ envS.consts`. -/
theorem IxonCommutesCovering.nominalPullback {ixe : Ixon.Env} {sub : Ix.Environment}
    {t : Ix.Kernel.RoleTable} {envS envQ : Env .source}
    (hcov : IxonCommutesCovering.{w} ixe sub t envQ)
    (hpull : EnvSubstPullback.{w}
      (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)) envS envQ) :
    NominalSemanticBridgeAt.{w} ixe sub t envS envQ := by
  let ρ := Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)
  obtain ⟨binding, hbind, limits, order, envA, cx, hacc, hcx, hren, hcomm, hread⟩ := hcov
  obtain ⟨b, hb, hrel, hrenRead⟩ := hren
  refine ⟨binding, hbind, limits, order, envA, cx, b, hacc, hcx, hb,
    ⟨b, hb, hrel, hrenRead⟩, hread,
    hpull.comp_envRel_valueModel hrel,
    CommutesStrong.substPullback hpull hcomm, ?_⟩
  intro V _ M
  obtain ⟨NS, hNS⟩ := CommutesStrong.substPullback hpull hcomm V M
  refine ⟨NS, fun c hc => ?_⟩
  have hmemQ := hpull.mem hc
  refine ⟨hmemQ, fun e hre => ?_⟩
  obtain ⟨he, hfindA⟩ := hrenRead (Ix.LeanIngress.ConstantInfo.substKeys ρ c) hmemQ e hre
  simp only [Ix.LeanIngress.ConstantInfo.substKeys_name,
    Ix.LeanIngress.ConstantInfo.substKeys_toConstantVal,
    Ix.LeanIngress.ConstantVal.substKeys_levelParams] at he hfindA
  have hmemA : Ix.Kernel.ConstantInfo.mapKeys (Ix.LeanIngress.evAddr ixe b)
      (Ix.LeanIngress.ConstantInfo.substKeys ρ c) ∈ envA.consts :=
    List.mem_of_find?_eq_some hfindA
  exact ⟨he, hfindA, hmemA, hNS c hc e hre⟩

/-- Construct `NominalSemanticBridgeAt` directly from `IxonCommutesCovering`,
`EnvSubstRel`, and `LawModel.Rel`, discharging all intermediate lookup and
membership premises in `envQ` and `envA` from `c ∈ envS.consts`.

Note: Quotient Source (`CompileCorrect` + `Ix.LeanIngress.prepareSourceCollapsedAt_trace`)
is the primary unconditional security guarantee: quotient collapse only merges
declarations that are structurally identical (`Declaration.beqF`, hence `=`)
under the fiber-alias substitution `Key.subst ρ`, and `CompileCorrect` transports
both `ValueModel` and `LawModel` unconditionally between `envQ` and `envA`.
This theorem is a conditional model-theoretic corollary for pulling models of
`envQ` back to a nominal environment `envS` satisfying `EnvSubstRel` and
`LawModel.Rel`; deriving `LawModel.Rel` from `EnvSubstRel` and discharging
`EnvSubstRel` from `Ix.LeanIngress.FiberAliasSafe` on closures whose alias
fibers do not mix reducibility hints is left for future work. -/
theorem NominalSemanticBridgeAt.of_covering {P : Ix.Kernel.Mode.Id .source → Prop}
    {ixe : Ixon.Env} {sub : Ix.Environment}
    {t : Ix.Kernel.RoleTable} {envS envQ : Env .source}
    (hcov : IxonCommutesCovering.{w} ixe sub t envQ)
    (hrel : EnvSubstRel P
      (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)) envS envQ)
    (hlaw : LawModel.Rel.{w}
      (Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)))
      envS envQ) :
    NominalSemanticBridgeAt.{w} ixe sub t envS envQ :=
  hcov.nominalPullback (hrel.toPullback hlaw)

/-- **Nominal value-model bridge corollary of `CompileCorrect`** (requiring only
`EnvSubstRel`, without `LawModel.Rel`).

Quotient Source (`CompileCorrect` + `Ix.LeanIngress.prepareSourceCollapsedAt_trace`)
is the primary unconditional security guarantee: quotient collapse only merges
declarations that are structurally identical (`Declaration.beqF`, hence `=`)
under the fiber-alias substitution `Key.subst ρ`, and `CompileCorrect` transports
both `ValueModel` and `LawModel` unconditionally between `envQ` and `envA`.
`nominalBridgeAt` is a conditional model-theoretic corollary for pulling
`ValueModel`s of `envQ` back to a nominal environment `envS` accepted by nominal
Source (`SourceAccepts`) and satisfying `EnvSubstRel`; discharging `EnvSubstRel`
from `Ix.LeanIngress.FiberAliasSafe` on closures whose alias fibers do not mix
reducibility hints is left for future work. -/
theorem CompileCorrect.nominalBridgeAt (h : CompileCorrect.{w})
    {P : Ix.Kernel.Mode.Id .source → Prop} {env : Ix.Environment}
    {roots : List Ix.Name} {sub : Ix.Environment} {ixe : Ixon.Env} {failures : Failures}
    {t : Ix.Kernel.RoleTable} {envS envQ : Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (hrel : EnvSubstRel P
      (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)) envS envQ)
    (compiled : compileReport env = .ok (ixe, failures)) (none : NoFailure failures sub)
    (bound : PublishedRolesBound t ixe) (agree : PublishedAgree ixe)
    (evidenceAgrees : EvidenceCheck.EvidenceAgrees t ixe)
    (evidence : RoleClosure.RoleEvidenceChecks) :
    Published ixe sub ∧ NominalModelBridgeAt.{w} ixe sub t envS envQ := by
  obtain ⟨hpub, hcov⟩ :=
    h env roots sub ixe failures t envQ table quotient compiled none bound
      agree evidenceAgrees evidence
  exact ⟨hpub, hcov.nominalBridgeAt hrel⟩

/-- **Nominal pullback corollary of `CompileCorrect`**: when `CompileCorrect`
holds and nominal `envS` pulls back from quotient `envQ` along
`Key.subst (fiberAliasAt ixe (roleAtMap t))`, both `LawModel` and
`ValueModel` compose to relate nominal `envS` directly to the compiled Ixon
environment `envA` (`NominalSemanticBridgeAt`).

Quotient Source (`CompileCorrect` + `Ix.LeanIngress.prepareSourceCollapsedAt_trace`)
is the primary unconditional security guarantee: quotient collapse only merges
declarations that are structurally identical (`Declaration.beqF`, hence `=`)
under the fiber-alias substitution `Key.subst ρ`, and `CompileCorrect` transports
both `ValueModel` and `LawModel` unconditionally between `envQ` and `envA`.
`nominalPullback` is a conditional model-theoretic corollary for pulling models
of `envQ` back to a nominal environment `envS` satisfying `EnvSubstRel` and
`LawModel.Rel`; deriving `LawModel.Rel` from `EnvSubstRel` and discharging
`EnvSubstRel` from `Ix.LeanIngress.FiberAliasSafe` on closures whose alias
fibers do not mix reducibility hints is left for future work. -/
theorem CompileCorrect.nominalPullback (h : CompileCorrect.{w}) {env : Ix.Environment}
    {roots : List Ix.Name} {sub : Ix.Environment} {ixe : Ixon.Env} {failures : Failures}
    {t : Ix.Kernel.RoleTable} {envS envQ : Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (hpull : EnvSubstPullback.{w}
      (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)) envS envQ)
    (compiled : compileReport env = .ok (ixe, failures)) (none : NoFailure failures sub)
    (bound : PublishedRolesBound t ixe) (agree : PublishedAgree ixe)
    (evidenceAgrees : EvidenceCheck.EvidenceAgrees t ixe)
    (evidence : RoleClosure.RoleEvidenceChecks) :
    Published ixe sub ∧ NominalSemanticBridgeAt.{w} ixe sub t envS envQ := by
  obtain ⟨hpub, hcov⟩ :=
    h env roots sub ixe failures t envQ table quotient compiled none bound
      agree evidenceAgrees evidence
  exact ⟨hpub, hcov.nominalPullback hpull⟩

/-! ## Display metadata and `roleBinding` invariance

Every certification predicate (`Published`, `IxonAcceptsRef`, `admissionContext`,
`RenamesSource`, `ReadingCovers`, `CommutesStrong`, `IxonCommutesCovering`,
`IxonCommutesStrongRef`) depends on an `Ixon.Env` strictly through its four certified
payload maps `(consts, named, blobs, anonHints)`. Arbitrary modifications to display
metadata (`names`, `comms`, `addrToName`, `main`, `assumptions`, prover-side model advice) or
setting `roleBinding` leave all certification conclusions invariant. -/

/-- Two Ixon environments carry the exact same certified payload `(consts, named, blobs, anonHints)`
and may differ arbitrarily in display metadata (`names`, `comms`, `addrToName`, `main`,
`assumptions`, `roleBinding`, and prover-side model advice maps). -/
structure SameCertifiedPayload (ixe ixe' : Ixon.Env) : Prop where
  consts : ixe'.consts = ixe.consts
  named : ixe'.named = ixe.named
  blobs : ixe'.blobs = ixe.blobs
  anonHints : ixe'.anonHints = ixe.anonHints

theorem SameCertifiedPayload.symm {ixe ixe' : Ixon.Env} (h : SameCertifiedPayload ixe ixe') :
    SameCertifiedPayload ixe' ixe :=
  ⟨h.consts.symm, h.named.symm, h.blobs.symm, h.anonHints.symm⟩

theorem SameCertifiedPayload.withDisplayMetadata (ixe : Ixon.Env)
    (names : Std.HashMap Address Ix.Name)
    (comms : Std.HashMap Address Ixon.Comm)
    (addrToName : Std.HashMap Address Ix.Name)
    (main : Option Address)
    (assumptions : Std.HashSet Address)
    (roleBinding : Option Ixon.RoleBinding)
    (models : Std.HashMap Address ByteArray)
    (modelRecords : Std.HashMap Address Ixon.Constant)
    (modelHints : Std.HashMap Address Lean.ReducibilityHints)
    (modelBlobs : Std.HashMap Address ByteArray)
    (modelDeps : Std.HashMap Address (Array Address))
    (modelsAttached : Bool) :
    SameCertifiedPayload ixe
      { ixe with names, comms, addrToName, main, assumptions, roleBinding,
                 models, modelRecords, modelHints, modelBlobs, modelDeps, modelsAttached } :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem sameCertifiedPayload_recordAt {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (a : Address) :
    recordAt ixe' a = recordAt ixe a := by
  unfold recordAt; rw [h.consts]

private theorem sameCertifiedPayload_recordsOf {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (order : List Address) :
    recordsOf ixe' order = recordsOf ixe order := by
  unfold recordsOf; rw [h.consts]

private theorem sameCertifiedPayload_blobsOf {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (order : List Address) :
    blobsOf ixe' order = blobsOf ixe order := by
  unfold blobsOf
  have hrec : recordAt ixe' = recordAt ixe := funext (sameCertifiedPayload_recordAt h)
  rw [hrec, h.blobs]

private theorem sameCertifiedPayload_hintsOf {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') :
    hintsOf ixe' = hintsOf ixe := by
  unfold hintsOf; rw [h.consts, h.anonHints]

private theorem sameCertifiedPayload_seed {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (sub : Ix.Environment) :
    Seed ixe' sub = Seed ixe sub := by
  funext a; unfold Seed; rw [h.named]

private theorem sameCertifiedPayload_recordEdge {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') :
    RecordEdge ixe' = RecordEdge ixe := by
  funext a b; unfold RecordEdge
  have hrec : recordAt ixe' = recordAt ixe := funext (sameCertifiedPayload_recordAt h)
  rw [hrec, h.consts]

private theorem sameCertifiedPayload_groundEdge {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') :
    GroundEdge ixe' = GroundEdge ixe := by
  funext a b; unfold GroundEdge
  have hrec : recordAt ixe' = recordAt ixe := funext (sameCertifiedPayload_recordAt h)
  rw [hrec, h.consts]

private theorem sameCertifiedPayload_recursorEdge {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') :
    RecursorEdge ixe' = RecursorEdge ixe := by
  funext a b; unfold RecursorEdge artifactRecIndex storedRecords
  have hrec : recordAt ixe' = recordAt ixe := funext (sameCertifiedPayload_recordAt h)
  rw [hrec, h.consts]

private theorem sameCertifiedPayload_recordRef {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') :
    RecordRef ixe' = RecordRef ixe := by
  funext a b; unfold RecordRef
  have hrec : recordAt ixe' = recordAt ixe := funext (sameCertifiedPayload_recordAt h)
  rw [hrec]

private theorem sameCertifiedPayload_compiledReach {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (S : Address → Prop) :
    CompiledReach ixe' S = CompiledReach ixe S := by
  funext a
  apply propext
  constructor
  · intro hr
    induction hr with
    | seed hs hc => exact .seed hs (h.consts ▸ hc)
    | step _ he ih => exact .step ih (sameCertifiedPayload_recordEdge h ▸ he)
    | ground _ he ih => exact .ground ih (sameCertifiedPayload_groundEdge h ▸ he)
    | recursor _ he ih => exact .recursor ih (sameCertifiedPayload_recursorEdge h ▸ he)
  · intro hr
    induction hr with
    | seed hs hc => exact .seed hs (h.consts.symm ▸ hc)
    | step _ he ih => exact .step ih ((sameCertifiedPayload_recordEdge h).symm ▸ he)
    | ground _ he ih => exact .ground ih ((sameCertifiedPayload_groundEdge h).symm ▸ he)
    | recursor _ he ih => exact .recursor ih ((sameCertifiedPayload_recursorEdge h).symm ▸ he)

private theorem sameCertifiedPayload_sourceAddrs {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') :
    Ix.LeanIngress.sourceAddrs ixe' = Ix.LeanIngress.sourceAddrs ixe := by
  unfold Ix.LeanIngress.sourceAddrs; rw [h.named]

private theorem sameCertifiedPayload_fiberAliasAt {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (roles : Std.HashMap Address Ix.Kernel.Role) :
    Ix.LeanIngress.fiberAliasAt ixe' roles = Ix.LeanIngress.fiberAliasAt ixe roles := by
  unfold Ix.LeanIngress.fiberAliasAt; rw [sameCertifiedPayload_sourceAddrs h]

private theorem sameCertifiedPayload_quotientKey {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (t : Ix.Kernel.RoleTable) (n : Ix.Name) :
    quotientKey ixe' t n = quotientKey ixe t n := by
  unfold quotientKey; rw [sameCertifiedPayload_fiberAliasAt h]

private theorem sameCertifiedPayload_keyAddress {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (t : Ix.Kernel.RoleTable) (k : Ix.Kernel.Key .source) :
    keyAddress ixe' t k = keyAddress ixe t k := by
  cases k with
  | id n => unfold keyAddress; rw [sameCertifiedPayload_sourceAddrs h]
  | role r => rfl
  | aux _ _ => rfl

private theorem sameCertifiedPayload_readingAt {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (t : Ix.Kernel.RoleTable)
    (cx : Ix.Kernel.Reader.Ctx .anon) :
    readingAt ixe' t cx = readingAt ixe t cx := by
  funext c; unfold readingAt; rw [sameCertifiedPayload_keyAddress h]

private theorem sameCertifiedPayload_reading {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (cx : Ix.Kernel.Reader.Ctx .anon) :
    reading ixe' cx = reading ixe cx := by
  funext c; unfold reading publishedAddress; rw [h.named]

theorem SameCertifiedPayload.published_iff {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (sub : Ix.Environment) :
    Published ixe' sub ↔ Published ixe sub := by
  unfold Published; rw [h.named]

theorem SameCertifiedPayload.admissionContext_eq {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (binding : Ix.Kernel.Admission.Binding)
    (limits : Ix.Kernel.Admission.Limits) (order : List Address) :
    admissionContext binding limits ixe' order = admissionContext binding limits ixe order := by
  unfold admissionContext
  rw [sameCertifiedPayload_recordsOf h, sameCertifiedPayload_blobsOf h,
      sameCertifiedPayload_hintsOf h]

theorem SameCertifiedPayload.ixonAcceptsRef_iff {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (binding : Ix.Kernel.Admission.Binding)
    (limits : Ix.Kernel.Admission.Limits) (sub : Ix.Environment) (order : List Address)
    (envA : Env .anon) :
    IxonAcceptsRef binding limits ixe' (Seed ixe' sub) order envA ↔
    IxonAcceptsRef binding limits ixe (Seed ixe sub) order envA := by
  unfold IxonAcceptsRef
  rw [sameCertifiedPayload_recordsOf h, sameCertifiedPayload_blobsOf h,
      sameCertifiedPayload_hintsOf h, sameCertifiedPayload_seed h]
  have hcl : ClosureOrder ixe' (Seed ixe sub) order ↔ ClosureOrder ixe (Seed ixe sub) order := by
    constructor <;> intro hc <;> refine ⟨hc.nodup, ?_, ?_⟩
    · intro a; rw [← sameCertifiedPayload_compiledReach h]; exact hc.complete a
    · rw [← sameCertifiedPayload_recordRef h]; exact hc.ordered
    · intro a; rw [sameCertifiedPayload_compiledReach h]; exact hc.complete a
    · rw [sameCertifiedPayload_recordRef h]; exact hc.ordered
  rw [hcl]

theorem SameCertifiedPayload.renamesSource_iff {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (t : Ix.Kernel.RoleTable)
    (cx : Ix.Kernel.Reader.Ctx .anon) (envQ : Env .source) (envA : Env .anon) :
    RenamesSource ixe' t cx envQ envA ↔ RenamesSource ixe t cx envQ envA := by
  have hQRep : Ix.LeanIngress.QRepAt ixe' (Ix.LeanIngress.roleAtMap t) =
      Ix.LeanIngress.QRepAt ixe (Ix.LeanIngress.roleAtMap t) := by
    funext n
    unfold Ix.LeanIngress.QRepAt Ix.LeanIngress.QIn
    rw [sameCertifiedPayload_sourceAddrs h, sameCertifiedPayload_fiberAliasAt h]
  have hBO : ∀ b, Ix.LeanIngress.BundleOnly ixe' b = Ix.LeanIngress.BundleOnly ixe b := by
    intro b; funext n; unfold Ix.LeanIngress.BundleOnly; rw [sameCertifiedPayload_sourceAddrs h]
  have hEv : ∀ b, Ix.LeanIngress.evAddr ixe' b = Ix.LeanIngress.evAddr ixe b := by
    intro b; funext n; unfold Ix.LeanIngress.evAddr; rw [sameCertifiedPayload_sourceAddrs h]
  unfold RenamesSource
  simp only [hQRep, hBO, hEv, sameCertifiedPayload_readingAt h]

theorem SameCertifiedPayload.readingCovers_iff {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (t : Ix.Kernel.RoleTable)
    (cx : Ix.Kernel.Reader.Ctx .anon) (sub : Ix.Environment) (envQ : Env .source) :
    ReadingCovers ixe' t cx sub envQ ↔ ReadingCovers ixe t cx sub envQ := by
  unfold ReadingCovers
  simp only [sameCertifiedPayload_quotientKey h, sameCertifiedPayload_keyAddress h,
    sameCertifiedPayload_readingAt h, h.named]

theorem SameCertifiedPayload.ixonCommutesCovering_iff {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (sub : Ix.Environment) (t : Ix.Kernel.RoleTable)
    (envQ : Env .source) :
    IxonCommutesCovering.{w} ixe' sub t envQ ↔ IxonCommutesCovering.{w} ixe sub t envQ := by
  unfold IxonCommutesCovering
  simp only [h.ixonAcceptsRef_iff, h.admissionContext_eq, h.renamesSource_iff,
    sameCertifiedPayload_readingAt h, h.readingCovers_iff]

theorem SameCertifiedPayload.ixonCommutesStrongRef_iff {ixe ixe' : Ixon.Env}
    (h : SameCertifiedPayload ixe ixe') (sub : Ix.Environment) (envQ : Env .source) :
    IxonCommutesStrongRef.{w} ixe' sub envQ ↔ IxonCommutesStrongRef.{w} ixe sub envQ := by
  unfold IxonCommutesStrongRef
  simp only [h.ixonAcceptsRef_iff, h.admissionContext_eq, sameCertifiedPayload_reading h]

/-- **Display metadata and `roleBinding` invariance for `CompileCorrect`:** modifying display
metadata (`names`, `comms`, `addrToName`, `main`, `assumptions`, `modelAdvice`) or attaching
`roleBinding` preserves both `Published` and `IxonCommutesCovering`. -/
theorem CompileCorrect.withDisplayMetadata (h : CompileCorrect.{w})
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment}
    {ixe ixe' : Ixon.Env} {failures : Failures}
    {t : Ix.Kernel.RoleTable} {envQ : Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (compiled : compileReport env = .ok (ixe, failures))
    (none : NoFailure failures sub)
    (bound : PublishedRolesBound t ixe)
    (agree : PublishedAgree ixe)
    (evidenceAgrees : EvidenceCheck.EvidenceAgrees t ixe)
    (evidence : RoleClosure.RoleEvidenceChecks)
    (hsame : SameCertifiedPayload ixe ixe') :
    Published ixe' sub ∧ IxonCommutesCovering.{w} ixe' sub t envQ := by
  obtain ⟨hpub, hcov⟩ :=
    h env roots sub ixe failures t envQ table quotient compiled none bound
      agree evidenceAgrees evidence
  exact ⟨(hsame.published_iff sub).mpr hpub, (hsame.ixonCommutesCovering_iff sub t envQ).mpr hcov⟩

/-! ## Mutual-block `DeclMatches` alignment directly on `RenamesSource` and `CompileCorrect`

Closes the `docs/claims.md:325` gap on mutual-block alignment in `CompileCorrect`: every constant
of quotient Source — singleton OR member of a mutual definition block (`.defnInfo`/`.thmInfo`/
`.opaqueInfo`) OR member of a mutual inductive block (`.indInfo`/`.ctorInfo`/`.recInfo`) — is
installed in the compiled Ixon environment `envA` at its renamed key with exact renamed
`levelParams`, `type`, `value`, `ctor` counts, `rec` rules, and `IndCaps`. -/

/-- Exact alignment for a single constant of `envQ` under `RenamesSource`: both the reading term
and the exact stored `ConstantInfo .anon` in `envA` match `c.mapKeys (evAddr ixe b)`. -/
theorem RenamesSource.const_matches {ixe : Ixon.Env} {t : Ix.Kernel.RoleTable}
    {cx : Ix.Kernel.Reader.Ctx .anon} {envQ : Env .source} {envA : Env .anon}
    (hren : RenamesSource ixe t cx envQ envA)
    {c : Ix.Kernel.ConstantInfo .source} (hc : c ∈ envQ.consts)
    {e : Ix.Kernel.Expr .anon} (hre : readingAt ixe t cx c = some e) :
    ∃ b, Ix.RoleEvidence.quotientBundle () = .ok b ∧
      e = .const (c.name.map (Ix.LeanIngress.evAddr ixe b)) (c.toConstantVal.levelParams.map .param) ∧
      envA.find? (c.name.map (Ix.LeanIngress.evAddr ixe b)) =
        some (c.mapKeys (Ix.LeanIngress.evAddr ixe b)) ∧
      c.mapKeys (Ix.LeanIngress.evAddr ixe b) ∈ envA.consts := by
  obtain ⟨b, hb, _, hread⟩ := hren
  obtain ⟨he, hfind⟩ := hread c hc e hre
  exact ⟨b, hb, he, hfind, List.mem_of_find?_eq_some hfind⟩

/-- Exact `.defnInfo` alignment (singleton or mutual definition member): preserves `levelParams`,
renamed `type`, renamed `value`, and `hint`. -/
theorem RenamesSource.defn_matches {ixe : Ixon.Env} {t : Ix.Kernel.RoleTable}
    {cx : Ix.Kernel.Reader.Ctx .anon} {envQ : Env .source} {envA : Env .anon}
    (hren : RenamesSource ixe t cx envQ envA)
    {cv : Ix.Kernel.ConstantVal .source} {val : Ix.Kernel.Expr .source}
    {hint : Ix.Kernel.ReducibilityHint}
    (hc : Ix.Kernel.ConstantInfo.defnInfo cv val hint ∈ envQ.consts)
    {e : Ix.Kernel.Expr .anon}
    (hre : readingAt ixe t cx (.defnInfo cv val hint) = some e) :
    ∃ b, Ix.RoleEvidence.quotientBundle () = .ok b ∧
      let f := Ix.LeanIngress.evAddr ixe b
      e = .const (cv.name.map f) (cv.levelParams.map .param) ∧
      envA.find? (cv.name.map f) =
        some (.defnInfo ⟨cv.name.map f, cv.levelParams, cv.type.mapKeys f⟩ (val.mapKeys f) hint) := by
  obtain ⟨b, hb, he, hfind, _⟩ := hren.const_matches hc hre
  exact ⟨b, hb, he, hfind⟩

/-- Exact `.thmInfo` alignment (singleton or mutual theorem member): preserves `levelParams`,
renamed `type`, and renamed proof `val`. -/
theorem RenamesSource.thm_matches {ixe : Ixon.Env} {t : Ix.Kernel.RoleTable}
    {cx : Ix.Kernel.Reader.Ctx .anon} {envQ : Env .source} {envA : Env .anon}
    (hren : RenamesSource ixe t cx envQ envA)
    {cv : Ix.Kernel.ConstantVal .source} {val : Ix.Kernel.Expr .source}
    (hc : Ix.Kernel.ConstantInfo.thmInfo cv val ∈ envQ.consts)
    {e : Ix.Kernel.Expr .anon}
    (hre : readingAt ixe t cx (.thmInfo cv val) = some e) :
    ∃ b, Ix.RoleEvidence.quotientBundle () = .ok b ∧
      let f := Ix.LeanIngress.evAddr ixe b
      e = .const (cv.name.map f) (cv.levelParams.map .param) ∧
      envA.find? (cv.name.map f) =
        some (.thmInfo ⟨cv.name.map f, cv.levelParams, cv.type.mapKeys f⟩ (val.mapKeys f)) := by
  obtain ⟨b, hb, he, hfind, _⟩ := hren.const_matches hc hre
  exact ⟨b, hb, he, hfind⟩

/-- Exact `.indInfo` alignment (singleton or mutual inductive former): preserves `levelParams`,
renamed `type`, and renamed `IndCaps`. -/
theorem RenamesSource.ind_matches {ixe : Ixon.Env} {t : Ix.Kernel.RoleTable}
    {cx : Ix.Kernel.Reader.Ctx .anon} {envQ : Env .source} {envA : Env .anon}
    (hren : RenamesSource ixe t cx envQ envA)
    {cv : Ix.Kernel.ConstantVal .source} {caps : Ix.Kernel.IndCaps .source}
    (hc : Ix.Kernel.ConstantInfo.indInfo cv caps ∈ envQ.consts)
    {e : Ix.Kernel.Expr .anon}
    (hre : readingAt ixe t cx (.indInfo cv caps) = some e) :
    ∃ b, Ix.RoleEvidence.quotientBundle () = .ok b ∧
      let f := Ix.LeanIngress.evAddr ixe b
      e = .const (cv.name.map f) (cv.levelParams.map .param) ∧
      envA.find? (cv.name.map f) =
        some (.indInfo ⟨cv.name.map f, cv.levelParams, cv.type.mapKeys f⟩ (caps.mapKeys f)) := by
  obtain ⟨b, hb, he, hfind, _⟩ := hren.const_matches hc hre
  exact ⟨b, hb, he, hfind⟩

/-- Exact `.ctorInfo` alignment (singleton or mutual inductive constructor): preserves `levelParams`,
renamed `type`, `numParams`, and `numFields`. -/
theorem RenamesSource.ctor_matches {ixe : Ixon.Env} {t : Ix.Kernel.RoleTable}
    {cx : Ix.Kernel.Reader.Ctx .anon} {envQ : Env .source} {envA : Env .anon}
    (hren : RenamesSource ixe t cx envQ envA)
    {cv : Ix.Kernel.ConstantVal .source} {nP nF : Nat}
    (hc : Ix.Kernel.ConstantInfo.ctorInfo cv nP nF ∈ envQ.consts)
    {e : Ix.Kernel.Expr .anon}
    (hre : readingAt ixe t cx (.ctorInfo cv nP nF) = some e) :
    ∃ b, Ix.RoleEvidence.quotientBundle () = .ok b ∧
      let f := Ix.LeanIngress.evAddr ixe b
      e = .const (cv.name.map f) (cv.levelParams.map .param) ∧
      envA.find? (cv.name.map f) =
        some (.ctorInfo ⟨cv.name.map f, cv.levelParams, cv.type.mapKeys f⟩ nP nF) := by
  obtain ⟨b, hb, he, hfind, _⟩ := hren.const_matches hc hre
  exact ⟨b, hb, he, hfind⟩

/-- Exact `.recInfo` alignment (singleton or mutual inductive recursor): preserves `levelParams`,
renamed `type`, `majorIdx`, `rulePrefix`, and renamed `RecRule`s. -/
theorem RenamesSource.rec_matches {ixe : Ixon.Env} {t : Ix.Kernel.RoleTable}
    {cx : Ix.Kernel.Reader.Ctx .anon} {envQ : Env .source} {envA : Env .anon}
    (hren : RenamesSource ixe t cx envQ envA)
    {cv : Ix.Kernel.ConstantVal .source} {mI rP : Nat} {rules : List (Ix.Kernel.RecRule .source)}
    (hc : Ix.Kernel.ConstantInfo.recInfo cv mI rP rules ∈ envQ.consts)
    {e : Ix.Kernel.Expr .anon}
    (hre : readingAt ixe t cx (.recInfo cv mI rP rules) = some e) :
    ∃ b, Ix.RoleEvidence.quotientBundle () = .ok b ∧
      let f := Ix.LeanIngress.evAddr ixe b
      e = .const (cv.name.map f) (cv.levelParams.map .param) ∧
      envA.find? (cv.name.map f) =
        some (.recInfo ⟨cv.name.map f, cv.levelParams, cv.type.mapKeys f⟩ mI rP
          (rules.map (Ix.Kernel.RecRule.mapKeys f))) := by
  obtain ⟨b, hb, he, hfind, _⟩ := hren.const_matches hc hre
  exact ⟨b, hb, he, hfind⟩

/-- **Simultaneous mutual-block alignment** across an arbitrary list of source block members
`members` (every member of a mutual `def`/`theorem` block or every former, constructor, and
recursor of a mutual `inductive` block) in the compiled Ixon environment `envA`: under one common
bundle `b` and one injective renaming `f := evAddr ixe b`, every non-inert member `(n, ci)` of the
block has its quotient representative `c ∈ envQ.consts`, its published address `a`, its reading
`e = .const (c.name.map f) (c.toConstantVal.levelParams.map .param)`, and exact compiled entry
`envA.find? (c.name.map f) = some (c.mapKeys f)`. -/
def MutualBlockAligned (ixe : Ixon.Env) (sub : Ix.Environment) (t : Ix.Kernel.RoleTable)
    (cx : Ix.Kernel.Reader.Ctx .anon) (envQ : Env .source) (envA : Env .anon)
    (members : List (Ix.Name × Ix.ConstantInfo)) : Prop :=
  ∃ b, Ix.RoleEvidence.quotientBundle () = .ok b ∧
    let f := Ix.LeanIngress.evAddr ixe b
    Ix.Kernel.EnvRel
      (fun n => Ix.LeanIngress.QRepAt ixe (Ix.LeanIngress.roleAtMap t) n ∨
        Ix.LeanIngress.BundleOnly ixe b n)
      f envQ envA ∧
    ∀ p ∈ members, p ∈ sub.consts.toList →
      quotientKey ixe t p.1 ≠ Ix.Kernel.sorryAxName →
      (quotientKey ixe t p.1).isCompilerTrust = false →
      ∃ (c : Ix.Kernel.ConstantInfo .source) (a : Address),
        c ∈ envQ.consts ∧
        c.name = quotientKey ixe t p.1 ∧
        keyAddress ixe t c.name = some a ∧
        (ixe.named.get? p.1).map (·.addr) = some a ∧
        readingAt ixe t cx c =
          some (.const (c.name.map f) (c.toConstantVal.levelParams.map .param)) ∧
        envA.find? (c.name.map f) = some (c.mapKeys f) ∧
        c.mapKeys f ∈ envA.consts

theorem IxonCommutesCovering.mutualBlockAligned {ixe : Ixon.Env} {sub : Ix.Environment}
    {t : Ix.Kernel.RoleTable} {envQ : Env .source}
    (hcov : IxonCommutesCovering.{w} ixe sub t envQ)
    (members : List (Ix.Name × Ix.ConstantInfo)) :
    ∃ binding, Ix.Kernel.Admission.defaultBinding = .ok binding ∧
      ∃ limits order envA cx,
        IxonAcceptsRef binding limits ixe (Seed ixe sub) order envA ∧
        admissionContext binding limits ixe order = some cx ∧
        MutualBlockAligned ixe sub t cx envQ envA members := by
  obtain ⟨binding, hbind, limits, order, envA, cx, hacc, hcx, hren, _, hread⟩ := hcov
  obtain ⟨b, hb, hrel, hrenRead⟩ := hren
  refine ⟨binding, hbind, limits, order, envA, cx, hacc, hcx, b, hb, hrel, ?_⟩
  intro ⟨n, ci⟩ _ hsub hnotSorry hnotTrust
  obtain ⟨c, hcMem, hcName, hAddrEq, hReadSome⟩ := hread n ci hsub hnotSorry hnotTrust
  obtain ⟨e, hre⟩ := Option.isSome_iff_exists.mp hReadSome
  obtain ⟨he, hfind⟩ := hrenRead c hcMem e hre
  have hKeySome : ∃ a, keyAddress ixe t c.name = some a := by
    unfold readingAt at hre
    cases hka : keyAddress ixe t c.name with
    | none => simp [hka] at hre
    | some a => exact ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := hKeySome
  exact ⟨c, a, hcMem, hcName, ha, hAddrEq.symm.trans ha, he ▸ hre, hfind,
    List.mem_of_find?_eq_some hfind⟩

/-- **Mutual-block alignment corollary of `CompileCorrect`:** every non-inert member of any mutual
definition or mutual inductive block in `sub` is installed in the Ixon-accepted environment `envA`
at its renamed key with exact renamed types, values, theorem proofs, constructors, and recursors. -/
theorem CompileCorrect.mutualBlockAligned (h : CompileCorrect.{w})
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment}
    {ixe : Ixon.Env} {failures : Failures}
    {t : Ix.Kernel.RoleTable} {envQ : Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (compiled : compileReport env = .ok (ixe, failures))
    (none : NoFailure failures sub)
    (bound : PublishedRolesBound t ixe)
    (agree : PublishedAgree ixe)
    (evidenceAgrees : EvidenceCheck.EvidenceAgrees t ixe)
    (evidence : RoleClosure.RoleEvidenceChecks)
    (members : List (Ix.Name × Ix.ConstantInfo)) :
    Published ixe sub ∧
      ∃ binding, Ix.Kernel.Admission.defaultBinding = .ok binding ∧
        ∃ limits order envA cx,
          IxonAcceptsRef binding limits ixe (Seed ixe sub) order envA ∧
          admissionContext binding limits ixe order = some cx ∧
          MutualBlockAligned ixe sub t cx envQ envA members := by
  obtain ⟨hpub, hcov⟩ :=
    h env roots sub ixe failures t envQ table quotient compiled none bound
      agree evidenceAgrees evidence
  exact ⟨hpub, hcov.mutualBlockAligned members⟩

/-! ## `Ix.RoleBinding.Compile.finalize` preservation (`FinalizedExtends`, `finalizeExtendsCheck`, `CompileCorrect.finalized`)

Covers additions performed by `Ix.RoleBinding.Compile.finalize` (`mergeSupport` +
`Generated.emit` + `checkFinalized`): new support/evidence records in `consts`, new blobs in
`blobs`, new hints in `anonHints`, arbitrary display metadata (`names`, `comms`, `addrToName`,
`main`, `assumptions`, `modelAdvice`), `roleBinding := some _`, and (for uncovered runs) new
role-support entries in `named`. -/

private theorem payloadBytes_perm {xs ys : Ix.Kernel.Admission.Records} (h : List.Perm xs ys) :
    Ix.Kernel.Admission.payloadBytes xs = Ix.Kernel.Admission.payloadBytes ys := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp only [Ix.Kernel.Admission.payloadBytes, ih]
  | swap p q _ => simp only [Ix.Kernel.Admission.payloadBytes]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def insertBlobEntry (m : Std.HashMap Address ByteArray) (p : Address × ByteArray) :
    Std.HashMap Address ByteArray :=
  if m.contains p.1 then m else m.insert p.1 p.2

private theorem foldl_insertBlobEntry_congr :
    ∀ (l : List (Address × ByteArray)) {m1 m2 : Std.HashMap Address ByteArray},
      (∀ (k : Address), m1[k]? = m2[k]?) →
      ∀ (k : Address), (l.foldl insertBlobEntry m1)[k]? = (l.foldl insertBlobEntry m2)[k]?
  | [], _, _, hm, k => hm k
  | (a, b) :: rest, m1, m2, hm, k => by
    simp only [List.foldl_cons]
    refine foldl_insertBlobEntry_congr rest (fun x => ?_) k
    unfold insertBlobEntry
    have hc : m1.contains a = m2.contains a := by
      simp only [Std.HashMap.contains_eq_isSome_getElem?, hm a]
    rw [hc]
    cases m2.contains a with
    | true => exact hm x
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert]
      split
      · rfl
      · exact hm x

private theorem foldl_insertBlobEntry_of_some :
    ∀ (l : List (Address × ByteArray)) {m : Std.HashMap Address ByteArray}
      {k : Address} {v : ByteArray},
      m[k]? = some v → (l.foldl insertBlobEntry m)[k]? = some v
  | [], _, _, _, hm => hm
  | (a, b) :: rest, m, k, v, hm => by
    simp only [List.foldl_cons]
    refine foldl_insertBlobEntry_of_some rest ?_
    unfold insertBlobEntry
    cases hc : m.contains a with
    | true => exact hm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert]
      split
      · rename_i heq
        have hka : a = k := beq_iff_eq.mp heq
        subst hka
        rw [Std.HashMap.contains_eq_isSome_getElem?, hm] at hc
        cases hc
      · exact hm

private theorem foldl_insertBlobEntry_none_of_not_mem :
    ∀ (l : List (Address × ByteArray)) {m : Std.HashMap Address ByteArray} {k : Address},
      m[k]? = none → (∀ v, (k, v) ∉ l) → (l.foldl insertBlobEntry m)[k]? = none
  | [], _, _, hm, _ => hm
  | (a, b) :: rest, m, k, hm, hnot => by
    simp only [List.foldl_cons]
    refine foldl_insertBlobEntry_none_of_not_mem rest ?_
      (fun v hv => hnot v (List.mem_cons_of_mem _ hv))
    unfold insertBlobEntry
    cases m.contains a with
    | true => exact hm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert]
      split
      · rename_i heq
        have hka : a = k := beq_iff_eq.mp heq
        subst hka
        exact False.elim (hnot b List.mem_cons_self)
      · exact hm

private theorem foldl_insertBlobEntry_mem_of_nodup :
    ∀ {l : List (Address × ByteArray)} {m : Std.HashMap Address ByteArray}
      {k : Address} {v : ByteArray},
      m[k]? = none → (l.map Prod.fst).Nodup → (k, v) ∈ l →
      (l.foldl insertBlobEntry m)[k]? = some v
  | [], _, _, _, _, _, hmem => nomatch hmem
  | (a, b) :: rest, m, k, v, hm, hnd, hmem => by
    simp only [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      have hc : m.contains a = false := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, hm]; rfl
      refine foldl_insertBlobEntry_of_some rest ?_
      unfold insertBlobEntry
      rw [hc]
      simp
    · have hne : a ≠ k := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(k, v), htail, rfl⟩)
      refine foldl_insertBlobEntry_mem_of_nodup ?_ hnd.2 htail
      unfold insertBlobEntry
      cases m.contains a with
      | true => exact hm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert]
        have hbf : (a == k) = false := beq_false_of_ne hne
        rw [hbf]
        exact hm

private theorem blobMap_perm_eq {bs1 bs2 fb : List (Address × ByteArray)}
    (hperm : List.Perm bs1 bs2) (hnd1 : (bs1.map Prod.fst).Nodup) :
    (fun (a : Address) => ((bs1 ++ fb).foldl insertBlobEntry ({} : Std.HashMap Address ByteArray))[a]?) =
    (fun (a : Address) => ((bs2 ++ fb).foldl insertBlobEntry ({} : Std.HashMap Address ByteArray))[a]?) := by
  have hnd2 : (bs2.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mp hnd1
  funext a
  rw [List.foldl_append, List.foldl_append]
  refine foldl_insertBlobEntry_congr fb (fun k => ?_) a
  by_cases hex : ∃ v, (k, v) ∈ bs1
  · obtain ⟨v, hv1⟩ := hex
    have hv2 : (k, v) ∈ bs2 := hperm.subset hv1
    rw [foldl_insertBlobEntry_mem_of_nodup (by simp) hnd1 hv1,
        foldl_insertBlobEntry_mem_of_nodup (by simp) hnd2 hv2]
  · have h1 : ∀ v, (k, v) ∉ bs1 := fun v hv => hex ⟨v, hv⟩
    have h2 : ∀ v, (k, v) ∉ bs2 := fun v hv => hex ⟨v, hperm.symm.subset hv⟩
    rw [foldl_insertBlobEntry_none_of_not_mem bs1 (by simp) h1,
        foldl_insertBlobEntry_none_of_not_mem bs2 (by simp) h2]

private theorem contextOf_blobs_perm {md : Ix.Kernel.Mode} (t : Ix.Kernel.RoleTable)
    (records : Array (Address × Ixon.Constant)) {bs1 bs2 : List (Address × ByteArray)}
    (fallback : Array (Address × Ixon.Constant)) (fb : List (Address × ByteArray))
    (hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (reconstruct : Ix.Kernel.Reader.Store → Ix.Kernel.ConstRef Address → Option Address)
    (hperm : List.Perm bs1 bs2) (hnd1 : (bs1.map Prod.fst).Nodup) :
    Ix.Kernel.Reader.contextOf (md := md) t records bs1 fallback fb hint reconstruct =
    Ix.Kernel.Reader.contextOf (md := md) t records bs2 fallback fb hint reconstruct := by
  unfold Ix.Kernel.Reader.contextOf
  dsimp only
  have hb := blobMap_perm_eq (fb := fb) hperm hnd1
  change Ix.Kernel.Reader.contextWith _ (fun a => ((bs1 ++ fb).foldl insertBlobEntry {})[a]?) _ _ _ _ _ =
         Ix.Kernel.Reader.contextWith _ (fun a => ((bs2 ++ fb).foldl insertBlobEntry {})[a]?) _ _ _ _ _
  rw [hb]

private theorem convExpr_hint_irrel {md : Ix.Kernel.Mode}
    (ecx : Ix.Kernel.Reader.ECx md)
    (h2 : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (tbl : Array (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CExpr md))) :
    ∀ e : Ixon.Expr,
      Ix.Kernel.Reader.convExpr { ecx with cx := { ecx.cx with hint := h2 } } tbl e =
      Ix.Kernel.Reader.convExpr ecx tbl e
  | .var _ | .sort _ | .ref _ _ | .recur _ _ | .str _ | .nat _ | .share _ => rfl
  | .prj i f v => by
    unfold Ix.Kernel.Reader.convExpr
    rw [convExpr_hint_irrel ecx h2 tbl v]
    rfl
  | .app f a => by
    unfold Ix.Kernel.Reader.convExpr
    rw [convExpr_hint_irrel ecx h2 tbl f, convExpr_hint_irrel ecx h2 tbl a]
  | .lam t b => by
    unfold Ix.Kernel.Reader.convExpr
    rw [convExpr_hint_irrel ecx h2 tbl t, convExpr_hint_irrel ecx h2 tbl b]
  | .all t b => by
    unfold Ix.Kernel.Reader.convExpr
    rw [convExpr_hint_irrel ecx h2 tbl t, convExpr_hint_irrel ecx h2 tbl b]
  | .letE nonDep h t v b => by
    unfold Ix.Kernel.Reader.convExpr
    rw [convExpr_hint_irrel ecx h2 tbl t, convExpr_hint_irrel ecx h2 tbl v,
        convExpr_hint_irrel ecx h2 tbl b]

private theorem memberReader_mk'_tbl_hint_irrel {md : Ix.Kernel.Mode}
    (cx : Ix.Kernel.Reader.Ctx md)
    (h2 : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (src : Ixon.Constant) (param : Nat → Ix.Kernel.LevelParam)
    (self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName md))) :
    (Ix.Kernel.Reader.MemberReader.mk' { cx with hint := h2 } src param self).tbl =
    (Ix.Kernel.Reader.MemberReader.mk' cx src param self).tbl := by
  unfold Ix.Kernel.Reader.MemberReader.mk'
  dsimp only [Id.run]
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  let ecx1 : Ix.Kernel.Reader.ECx md := ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv param), self⟩
  let ecx2 : Ix.Kernel.Reader.ECx md := { ecx1 with cx := { ecx1.cx with hint := h2 } }
  have hloop : ∀ (l : List Ixon.Expr) (acc : Array (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CExpr md))),
      (forIn (m := Id) l acc fun entry tbl => pure (ForInStep.yield (tbl.push (Ix.Kernel.Reader.convExpr ecx2 tbl entry)))) =
      (forIn (m := Id) l acc fun entry tbl => pure (ForInStep.yield (tbl.push (Ix.Kernel.Reader.convExpr ecx1 tbl entry)))) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.forIn_cons, pure, bind]
      rw [convExpr_hint_irrel ecx1 h2 acc x]
      exact ih _
  exact hloop src.sharing.toList (Array.mkEmpty src.sharing.size)

private theorem memberReader_mk'_read_hint_irrel {md : Ix.Kernel.Mode}
    (cx : Ix.Kernel.Reader.Ctx md)
    (h2 : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (src : Ixon.Constant) (param : Nat → Ix.Kernel.LevelParam)
    (self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName md))) (e : Ixon.Expr) :
    (Ix.Kernel.Reader.MemberReader.mk' { cx with hint := h2 } src param self).read e =
    (Ix.Kernel.Reader.MemberReader.mk' cx src param self).read e := by
  unfold Ix.Kernel.Reader.MemberReader.read
  rw [memberReader_mk'_tbl_hint_irrel cx h2 src param self]
  have hecx : (Ix.Kernel.Reader.MemberReader.mk' { cx with hint := h2 } src param self).ecx =
      { (Ix.Kernel.Reader.MemberReader.mk' cx src param self).ecx with
        cx := { (Ix.Kernel.Reader.MemberReader.mk' cx src param self).ecx.cx with hint := h2 } } := rfl
  rw [hecx]
  exact convExpr_hint_irrel _ h2 _ e

private theorem readRecursor_hint_irrel {md : Ix.Kernel.Mode}
    (cx : Ix.Kernel.Reader.Ctx md)
    (h2 : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (blockLps : List Ix.Kernel.LevelParam) (ref : Ix.Kernel.ConstRef Address)
    (entry : Ix.Kernel.Reader.RecEntry) :
    Ix.Kernel.Reader.readRecursor { cx with hint := h2 } blockLps ref entry =
    Ix.Kernel.Reader.readRecursor cx blockLps ref entry := by
  unfold Ix.Kernel.Reader.readRecursor
  cases ref with
  | ctor _ _ _ => rfl
  | member rOwner j =>
    dsimp only
    cases cx.store rOwner with
    | none => rfl
    | some rc =>
      dsimp only
      cases (Ix.Kernel.Reader.recursorMembers rc).find? (·.1 == j) with
      | none => rfl
      | some p =>
        obtain ⟨_, r⟩ := p
        dsimp only
        cases r.isUnsafe with
        | true => rfl
        | false =>
          have hkey : ({ cx with hint := h2 } : Ix.Kernel.Reader.Ctx md).memberKey = cx.memberKey := rfl
          simp only [hkey, memberReader_mk'_read_hint_irrel]

private theorem lowerTwin_hint_irrel {md : Ix.Kernel.Mode}
    (cx : Ix.Kernel.Reader.Ctx md)
    (h2 : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (twins : Array (Ix.Kernel.ConstRef Address × Ix.Kernel.Reader.RecEntry)) :
    Ix.Kernel.Reader.lowerTwin { cx with hint := h2 } twins =
    Ix.Kernel.Reader.lowerTwin cx twins := by
  unfold Ix.Kernel.Reader.lowerTwin
  have hkey : ({ cx with hint := h2 } : Ix.Kernel.Reader.Ctx md).memberKey = cx.memberKey := rfl
  have hrec : ∀ blp r e, Ix.Kernel.Reader.readRecursor { cx with hint := h2 } blp r e =
      Ix.Kernel.Reader.readRecursor cx blp r e := readRecursor_hint_irrel cx h2
  simp only [hkey, memberReader_mk'_read_hint_irrel, hrec]

private theorem lowerTwins_hint_irrel {md : Ix.Kernel.Mode}
    (cx : Ix.Kernel.Reader.Ctx md)
    (h2 : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (twins : Array (Ix.Kernel.ConstRef Address × Ix.Kernel.Reader.RecEntry)) :
    Ix.Kernel.Reader.lowerTwins { cx with hint := h2 } twins =
    Ix.Kernel.Reader.lowerTwins cx twins := by
  unfold Ix.Kernel.Reader.lowerTwins
  simp only [lowerTwin_hint_irrel]

private theorem readInductive_hint_irrel {md : Ix.Kernel.Mode}
    (cx : Ix.Kernel.Reader.Ctx md)
    (h2 : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (st : Ix.Kernel.Reader.State md) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) :
    Ix.Kernel.Reader.readInductive { cx with hint := h2 } st owner c ms =
    Ix.Kernel.Reader.readInductive cx st owner c ms := by
  unfold Ix.Kernel.Reader.readInductive
  have hkey : ({ cx with hint := h2 } : Ix.Kernel.Reader.Ctx md).memberKey = cx.memberKey := rfl
  have hrec : ∀ blp r e, Ix.Kernel.Reader.readRecursor { cx with hint := h2 } blp r e =
      Ix.Kernel.Reader.readRecursor cx blp r e := readRecursor_hint_irrel cx h2
  simp only [hkey, memberReader_mk'_read_hint_irrel, hrec]

private theorem finishInductiveRead_hint_irrel {md : Ix.Kernel.Mode}
    (cx : Ix.Kernel.Reader.Ctx md)
    (h2 : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (owner : Address) (ms : Array Ixon.MutConst) (rInd : Ix.Kernel.Reader.Read md) :
    Ix.Kernel.Reader.finishInductiveRead { cx with hint := h2 } owner ms rInd =
    Ix.Kernel.Reader.finishInductiveRead cx owner ms rInd := by
  unfold Ix.Kernel.Reader.finishInductiveRead
  simp only [lowerTwins_hint_irrel]

private theorem readDefinition_hint_congr {md : Ix.Kernel.Mode}
    (cx : Ix.Kernel.Reader.Ctx md)
    (h2 : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (st : Ix.Kernel.Reader.State md) (heights : Ix.Kernel.Reader.CName md → Nat)
    (ref : Ix.Kernel.ConstRef Address) (lps : List Ix.Kernel.LevelParam)
    (src : Ixon.Constant) (param : Nat → Ix.Kernel.LevelParam)
    (self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName md)))
    (d : Ixon.Definition)
    (hh : h2 ref = cx.hint ref ∨ d.kind = .thm) :
    Ix.Kernel.Reader.readDefinition { cx with hint := h2 } st heights ref lps
      (.mk' { cx with hint := h2 } src param self) d =
    Ix.Kernel.Reader.readDefinition cx st heights ref lps (.mk' cx src param self) d := by
  unfold Ix.Kernel.Reader.readDefinition
  have hkey : ({ cx with hint := h2 } : Ix.Kernel.Reader.Ctx md).memberKey = cx.memberKey := rfl
  simp only [hkey, memberReader_mk'_read_hint_irrel]
  rcases hh with hhEq | hthm
  · simp only [hhEq]
  · rw [hthm]
    simp only [Ix.Kernel.Reader.lowerDefinition]

private theorem evidenceValue?_hint_irrel {md : Ix.Kernel.Mode}
    (cx : Ix.Kernel.Reader.Ctx md)
    (h2 : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (st : Ix.Kernel.Reader.State md) (a : Address) :
    Ix.Kernel.Reader.evidenceValue? { cx with hint := h2 } st a =
    Ix.Kernel.Reader.evidenceValue? cx st a := by
  unfold Ix.Kernel.Reader.evidenceValue?
  have hkey : ({ cx with hint := h2 } : Ix.Kernel.Reader.Ctx md).memberKey = cx.memberKey := rfl
  simp only [hkey, bind, Option.bind]
  cases Ix.Kernel.Reader.resolve cx.store a with
  | none => rfl
  | some ref =>
    dsimp only
    cases ref with
    | ctor _ _ _ => rfl
    | member owner i =>
      dsimp only
      cases cx.store owner with
      | none => rfl
      | some c =>
        dsimp only
        cases c.info with
        | defn d =>
          dsimp only
          cases (i == 0) with
          | false => rfl
          | true =>
            cases hdk : d.kind with
            | thm =>
              have hbt : (DefKind.thm == DefKind.thm) = true := rfl
              simp only [hbt, ↓reduceIte]
              rw [readDefinition_hint_congr cx h2 st _ _ _ _ _ _ d (Or.inr hdk)]
            | defn =>
              have hbf : (DefKind.defn == DefKind.thm) = false := rfl
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            | opaq =>
              have hbf : (DefKind.opaq == DefKind.thm) = false := rfl
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        | muts ms =>
          dsimp only
          cases ms[i]? with
          | none => rfl
          | some m =>
            cases m with
            | defn d =>
              cases hdk : d.kind with
              | thm =>
                have hbt : (DefKind.thm == DefKind.thm) = true := rfl
                simp only [hdk, hbt, ↓reduceIte]
                rw [readDefinition_hint_congr cx h2 st _ _ _ _ _ _ d (Or.inr hdk)]
              | defn =>
                have hbf : (DefKind.defn == DefKind.thm) = false := rfl
                simp only [hdk, hbf, Bool.false_eq_true, ↓reduceIte]
              | opaq =>
                have hbf : (DefKind.opaq == DefKind.thm) = false := rfl
                simp only [hdk, hbf, Bool.false_eq_true, ↓reduceIte]
            | indc _ | recr _ => rfl
        | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | iPrj _ | dPrj _ => rfl

private theorem evidenceOf_hint_irrel {md : Ix.Kernel.Mode}
    (cx : Ix.Kernel.Reader.Ctx md)
    (h2 : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (st : Ix.Kernel.Reader.State md) (t : Ix.Kernel.RoleTable) :
    Ix.Kernel.Reader.evidenceOf { cx with hint := h2 } st t =
    Ix.Kernel.Reader.evidenceOf cx st t := by
  unfold Ix.Kernel.Reader.evidenceOf
  simp only [evidenceValue?_hint_irrel]

private theorem readRecord_hint_congr {md : Ix.Kernel.Mode}
    (cx : Ix.Kernel.Reader.Ctx md)
    (h2 : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (st : Ix.Kernel.Reader.State md) (owner : Address) (c : Ixon.Constant)
    (hh : ∀ i, h2 (.member owner i) = cx.hint (.member owner i)) :
    Ix.Kernel.Reader.readRecord { cx with hint := h2 } st owner c =
    Ix.Kernel.Reader.readRecord cx st owner c := by
  unfold Ix.Kernel.Reader.readRecord
  have hkey : ({ cx with hint := h2 } : Ix.Kernel.Reader.Ctx md).memberKey = cx.memberKey := rfl
  cases hi : c.info with
  | dPrj _ | iPrj _ | rPrj _ | cPrj _ => rfl
  | defn d =>
    dsimp only
    simp only [hkey]
    rw [readDefinition_hint_congr cx h2 st _ (.member owner 0) _ _ _ _ d (Or.inl (hh 0))]
  | recr _ =>
    dsimp only
    simp only [lowerTwin_hint_irrel]
  | axio a =>
    dsimp only
    simp only [hkey, memberReader_mk'_read_hint_irrel]
  | quot q =>
    dsimp only
    simp only [hkey, memberReader_mk'_read_hint_irrel]
  | muts ms =>
    dsimp only
    simp only [readInductive_hint_irrel, finishInductiveRead_hint_irrel, lowerTwins_hint_irrel]
    split
    · rfl
    · split
      · rfl
      · split
        · split
          · rfl
          · split
            · simp only [hkey]
              have hdef : ∀ (heights : Ix.Kernel.Reader.CName md → Nat) (i : Nat) (d : Ixon.Definition),
                  Ix.Kernel.Reader.readDefinition { cx with hint := h2 } st heights (.member owner i)
                    (List.range d.lvls.toNat)
                    (.mk' { cx with hint := h2 } c id
                      (fun j => if j < ms.size then some (cx.memberKey (.member owner j)) else none)) d =
                  Ix.Kernel.Reader.readDefinition cx st heights (.member owner i)
                    (List.range d.lvls.toNat)
                    (.mk' cx c id
                      (fun j => if j < ms.size then some (cx.memberKey (.member owner j)) else none)) d :=
                fun heights i d => readDefinition_hint_congr cx h2 st heights (.member owner i) _ _ _ _ d
                  (Or.inl (hh i))
              simp only [hdef]
            · rfl
        · rfl

private theorem streamRead_hint_congr {md : Ix.Kernel.Mode}
    {cx : Ix.Kernel.Reader.Ctx md}
    {h2 : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {st st' : Ix.Kernel.Reader.State md}
    {records : List (Address × Ixon.Constant)}
    {out : Array (Ix.Kernel.Reader.CDecl md)}
    (hs : Ix.Kernel.Reader.StreamRead cx st records st' out)
    (hh : ∀ p ∈ records, ∀ i, h2 (.member p.1 i) = cx.hint (.member p.1 i)) :
    Ix.Kernel.Reader.StreamRead { cx with hint := h2 } st records st' out := by
  induction hs with
  | nil => exact .nil
  | cons read _ ih =>
    refine .cons ?_ (ih fun p hp => hh p (List.mem_cons_of_mem _ hp))
    rw [readRecord_hint_congr cx h2 _ _ _ (hh _ List.mem_cons_self)]
    exact read

private theorem prepareWith_blobs_perm_hints_congr
    {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
    {pre : Ix.Kernel.Reader.Prelude .anon} {limits : Ix.Kernel.Admission.Limits}
    {records : Ix.Kernel.Admission.Records}
    {blobs1 blobs2 : Ix.Kernel.Ingress.Blobs}
    {h1 h2 : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {ev : Ix.Kernel.Evidences .anon} {ds : Array (Ix.Kernel.Declaration .anon)}
    (hprep : Ix.Kernel.Admission.prepareWith hash binding pre limits records blobs1 h1 = .ok (ev, ds))
    (hperm : List.Perm blobs1 blobs2)
    (hh : ∀ p ∈ records, ∀ i, h2 (.member p.1 i) = h1 (.member p.1 i)) :
    Ix.Kernel.Admission.prepareWith hash binding pre limits records blobs2 h2 = .ok (ev, ds) := by
  unfold Ix.Kernel.Admission.prepareWith at hprep
  cases hpf : Ix.Kernel.Admission.preflight limits records blobs1 with
  | error _ => simp [hpf, bind, Except.bind, Except.mapError] at hprep
  | ok _ =>
    cases huq : Ix.Kernel.Admission.uniqueKeys records blobs1 with
    | error _ => simp [hpf, huq, bind, Except.bind, Except.mapError] at hprep
    | ok _ =>
      cases hau : Ix.Kernel.Admission.authenticate hash records blobs1 with
      | error _ => simp [hpf, huq, hau, bind, Except.bind, Except.mapError] at hprep
      | ok _ =>
        cases hadm : Ix.Kernel.Admission.admitBinding hash binding with
        | error _ => simp [hpf, huq, hau, hadm, bind, Except.bind, Except.mapError] at hprep
        | ok t =>
          cases hdec : Ix.Kernel.Admission.decodeWithin limits records with
          | error _ => simp [hpf, huq, hau, hadm, hdec, bind, Except.bind, Except.mapError] at hprep
          | ok constants =>
            cases hrs : Ix.Kernel.Admission.readStream hash t pre constants blobs1 h1 with
            | error _ => simp [hpf, huq, hau, hadm, hdec, hrs, bind, Except.bind, Except.mapError] at hprep
            | ok p =>
              obtain ⟨ev1, decls1⟩ := p
              simp only [hpf, huq, hau, hadm, hdec, hrs, bind, Except.bind, Except.mapError,
                pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
              obtain ⟨rfl, rfl⟩ := hprep
              have hwb1 := (Ix.Kernel.Admission.preflight_ok_iff limits records blobs1).mp hpf
              have hwb2 : Ix.Kernel.Admission.WithinBatch limits records blobs2 :=
                ⟨hwb1.1, hperm.length_eq ▸ hwb1.2.1, payloadBytes_perm hperm ▸ hwb1.2.2⟩
              have huk1 := (Ix.Kernel.Admission.uniqueKeys_ok_iff records blobs1).mp huq
              have huk2 : Ix.Kernel.Admission.UniqueKeys records blobs2 :=
                ⟨huk1.1, (hperm.map Prod.fst).nodup_iff.mp huk1.2⟩
              have hau1 := (Ix.Kernel.Admission.authenticate_ok_iff hash records blobs1).mp hau
              have hau2 : Ix.Kernel.Admission.Authentic hash records blobs2 :=
                ⟨hau1.1, fun e he => hau1.2 e (hperm.symm.subset he)⟩
              obtain ⟨hreads, hdepths⟩ :=
                (Ix.Kernel.Admission.decodeWithin_ok_iff limits records constants).mp hdec
              unfold Ix.Kernel.Admission.readStream at hrs
              dsimp only at hrs
              cases hrr : Ix.Kernel.Reader.readRecords
                  (Ix.Kernel.Admission.streamContext hash t pre constants blobs1 h1)
                  pre.state constants.toArray with
              | error _ => rw [hrr] at hrs; exact nomatch hrs
              | ok res =>
                obtain ⟨st', decls'⟩ := res
                cases hkeeps : pre.state.keepsPrelude st' with
                | false =>
                  simp [hrr, hkeeps, throw, throwThe, MonadExceptOf.throw] at hrs
                | true =>
                  simp only [hrr, hkeeps, pure, Except.pure, ↓reduceIte,
                    Except.ok.injEq, Prod.mk.injEq] at hrs
                  obtain ⟨rfl, rfl⟩ := hrs
                  have hsr1 := Ix.Kernel.Reader.readRecords_spec hrr
                  rw [List.toList_toArray] at hsr1
                  have hkeys : (constants.map Prod.fst).Nodup := hreads.keys ▸ huk1.1
                  have hctxEq : Ix.Kernel.Admission.streamContext hash t pre constants blobs2 h2 =
                      { Ix.Kernel.Admission.streamContext hash t pre constants blobs1 h1 with
                        hint := h2 } := by
                    unfold Ix.Kernel.Admission.streamContext
                    rw [contextOf_blobs_perm t constants.toArray (pre.records ++ pre.evidence) pre.blobs
                      h2 _ hperm.symm ((hperm.map Prod.fst).nodup_iff.mp huk1.2)]
                    rfl
                  have hhhC : ∀ p ∈ constants, ∀ i,
                      h2 (.member p.1 i) =
                        (Ix.Kernel.Admission.streamContext hash t pre constants blobs1 h1).hint (.member p.1 i) := by
                    intro p hp i
                    have hmem : p.1 ∈ records.map Prod.fst := by
                      rw [hreads.keys]
                      exact List.mem_map.mpr ⟨p, hp, rfl⟩
                    obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hmem
                    rw [← hqEq]
                    exact hh q hq i
                  have hsr2 : Ix.Kernel.Reader.StreamRead
                      (Ix.Kernel.Admission.streamContext hash t pre constants blobs2 h2)
                      pre.state constants st' decls' := by
                    rw [hctxEq]
                    exact streamRead_hint_congr hsr1 hhhC
                  have hprep2 := Stream.prepareWith_ok hwb2 huk2 hau2 hadm hreads hdepths hsr2 hkeeps
                  rw [hctxEq, evidenceOf_hint_irrel] at hprep2
                  exact hprep2

private theorem key_good_mono {md : Ix.Kernel.Mode} {P Q : md.Id → Prop}
    (hPQ : ∀ n, P n → Q n) {k : Ix.Kernel.Key md}
    (hk : k.Good (Ix.Kernel.KeyScope.ofId P)) : k.Good (Ix.Kernel.KeyScope.ofId Q) :=
  Ix.Kernel.Key.Good.mono (P := Ix.Kernel.KeyScope.ofId P) (Q := Ix.Kernel.KeyScope.ofId Q)
    hPQ (fun _ h => h) hk

private theorem expr_good_mono {md : Ix.Kernel.Mode} {P Q : md.Id → Prop}
    (hPQ : ∀ n, P n → Q n) {e : Ix.Kernel.Expr md}
    (he : e.Good (Ix.Kernel.KeyScope.ofId P)) : e.Good (Ix.Kernel.KeyScope.ofId Q) :=
  Ix.Kernel.Expr.Good.mono (P := Ix.Kernel.KeyScope.ofId P) (Q := Ix.Kernel.KeyScope.ofId Q)
    hPQ (fun _ h => h) he

private theorem constantVal_good_mono {md : Ix.Kernel.Mode} {P Q : md.Id → Prop}
    (hPQ : ∀ n, P n → Q n) {cv : Ix.Kernel.ConstantVal md}
    (hcv : cv.Good (Ix.Kernel.KeyScope.ofId P)) : cv.Good (Ix.Kernel.KeyScope.ofId Q) :=
  ⟨key_good_mono hPQ hcv.1, expr_good_mono hPQ hcv.2⟩

private theorem constantInfo_good_mono {md : Ix.Kernel.Mode} {P Q : md.Id → Prop}
    (hPQ : ∀ n, P n → Q n) {c : Ix.Kernel.ConstantInfo md}
    (hc : c.Good (Ix.Kernel.KeyScope.ofId P)) : c.Good (Ix.Kernel.KeyScope.ofId Q) := by
  cases c with
  | axiomInfo _ => exact constantVal_good_mono hPQ hc
  | defnInfo _ _ _ => exact ⟨constantVal_good_mono hPQ hc.1, expr_good_mono hPQ hc.2⟩
  | thmInfo _ _ => exact ⟨constantVal_good_mono hPQ hc.1, expr_good_mono hPQ hc.2⟩
  | indInfo _ _ => exact ⟨constantVal_good_mono hPQ hc.1,
      fun k hk => key_good_mono hPQ (hc.2.1 k hk),
      fun k hk => key_good_mono hPQ (hc.2.2.1 k hk),
      fun k hk => key_good_mono hPQ (hc.2.2.2 k hk)⟩
  | ctorInfo _ _ _ => exact constantVal_good_mono hPQ hc
  | recInfo _ _ _ _ =>
    refine ⟨constantVal_good_mono hPQ hc.1, fun r hr => ?_⟩
    have hrg := hc.2 r hr
    refine ⟨key_good_mono hPQ hrg.1, ?_, expr_good_mono hPQ hrg.2.2⟩
    have hrf := hrg.2.1
    cases hfi : r.fire with
    | inert => exact trivial
    | plain => exact trivial
    | nested _ _ =>
      rw [hfi] at hrf
      exact fun e he => expr_good_mono hPQ (hrf e he)
  | projInfo _ =>
    exact ⟨key_good_mono hPQ hc.1, key_good_mono hPQ hc.2.1,
      fun b hb => expr_good_mono hPQ (hc.2.2 b hb)⟩

private theorem key_map_congr {md md' : Ix.Kernel.Mode} {P : md.Id → Prop}
    {f g : md.Id → md'.Id} (hfg : ∀ n, P n → f n = g n) :
    ∀ {k : Ix.Kernel.Key md}, k.Good (Ix.Kernel.KeyScope.ofId P) → k.map f = k.map g
  | .id n, h => congrArg Ix.Kernel.Key.id (hfg n h)
  | .role _, _ => rfl
  | .aux k d, h => congrArg (fun k' => Ix.Kernel.Key.aux k' d) (key_map_congr hfg (k := k) h)

private theorem expr_mapKeys_congr {md md' : Ix.Kernel.Mode} {P : md.Id → Prop}
    {f g : md.Id → md'.Id} (hfg : ∀ n, P n → f n = g n) :
    ∀ {e : Ix.Kernel.Expr md}, e.Good (Ix.Kernel.KeyScope.ofId P) → e.mapKeys f = e.mapKeys g
  | .bvar _, _ | .sort _, _ | .lit _, _ => rfl
  | .fvar i ty, h => congrArg (Ix.Kernel.Expr.fvar i) (expr_mapKeys_congr hfg h)
  | .const k us, h => congrArg (fun k' => Ix.Kernel.Expr.const k' us) (key_map_congr hfg h)
  | .app fn arg, h => by
    simp only [Ix.Kernel.Expr.mapKeys, expr_mapKeys_congr hfg h.1, expr_mapKeys_congr hfg h.2]
  | .lam t b m, h => by
    simp only [Ix.Kernel.Expr.mapKeys, expr_mapKeys_congr hfg h.1, expr_mapKeys_congr hfg h.2]
  | .forallE t b m, h => by
    simp only [Ix.Kernel.Expr.mapKeys, expr_mapKeys_congr hfg h.1, expr_mapKeys_congr hfg h.2]
  | .letE t v b m, h => by
    simp only [Ix.Kernel.Expr.mapKeys, expr_mapKeys_congr hfg h.1, expr_mapKeys_congr hfg h.2.1,
      expr_mapKeys_congr hfg h.2.2]
  | .proj k i e, h => by
    simp only [Ix.Kernel.Expr.mapKeys, key_map_congr hfg h.1, expr_mapKeys_congr hfg h.2]

private theorem constantVal_mapKeys_congr {md md' : Ix.Kernel.Mode} {P : md.Id → Prop}
    {f g : md.Id → md'.Id} (hfg : ∀ n, P n → f n = g n)
    {cv : Ix.Kernel.ConstantVal md} (hcv : cv.Good (Ix.Kernel.KeyScope.ofId P)) :
    cv.mapKeys f = cv.mapKeys g := by
  obtain ⟨n, lps, ty⟩ := cv
  simp only [Ix.Kernel.ConstantVal.mapKeys, key_map_congr hfg hcv.1, expr_mapKeys_congr hfg hcv.2]

private theorem indCaps_mapKeys_congr {md md' : Ix.Kernel.Mode} {P : md.Id → Prop}
    {f g : md.Id → md'.Id} (hfg : ∀ n, P n → f n = g n)
    {caps : Ix.Kernel.IndCaps md} (hc : caps.Good (Ix.Kernel.KeyScope.ofId P)) :
    caps.mapKeys f = caps.mapKeys g := by
  obtain ⟨e, ec, ep, ef, u, up, rk, sz, al, np, ct⟩ := caps
  simp only [Ix.Kernel.IndCaps.mapKeys]
  have hal : al.map (Ix.Kernel.Key.map f) = al.map (Ix.Kernel.Key.map g) :=
    List.map_congr_left fun k hk => key_map_congr hfg (hc.2.1 k hk)
  have hct : ct.map (Ix.Kernel.Key.map f) = ct.map (Ix.Kernel.Key.map g) :=
    List.map_congr_left fun k hk => key_map_congr hfg (hc.2.2 k hk)
  cases ec with
  | none => simp only [Option.map, hal, hct]
  | some k => simp only [Option.map, key_map_congr hfg (hc.1 k rfl), hal, hct]

private theorem recRule_mapKeys_congr {md md' : Ix.Kernel.Mode} {P : md.Id → Prop}
    {f g : md.Id → md'.Id} (hfg : ∀ n, P n → f n = g n)
    {r : Ix.Kernel.RecRule md} (hr : r.Good (Ix.Kernel.KeyScope.ofId P)) :
    r.mapKeys f = r.mapKeys g := by
  obtain ⟨c, nf, cp, fi, rhs, k, e, pb⟩ := r
  simp only [Ix.Kernel.RecRule.mapKeys, key_map_congr hfg hr.1, expr_mapKeys_congr hfg hr.2.2]
  congr 1
  cases fi with
  | inert => rfl
  | plain => rfl
  | nested l ps =>
    simp only [Ix.Kernel.RecRuleFire.mapKeys]
    congr 1
    exact List.map_congr_left fun x hx => expr_mapKeys_congr hfg (hr.2.1 x hx)

private theorem projTable_mapKeys_congr {md md' : Ix.Kernel.Mode} {P : md.Id → Prop}
    {f g : md.Id → md'.Id} (hfg : ∀ n, P n → f n = g n)
    {pt : Ix.Kernel.ProjTable md} (hpt : pt.Good (Ix.Kernel.KeyScope.ofId P)) :
    pt.mapKeys f = pt.mapKeys g := by
  obtain ⟨s, lp, np, c, nf, ss, bs, gs, off⟩ := pt
  simp only [Ix.Kernel.ProjTable.mapKeys, key_map_congr hfg hpt.1, key_map_congr hfg hpt.2.1]
  congr 1
  apply Array.toList_inj.mp
  simp only [Array.toList_map]
  exact List.map_congr_left fun e he => expr_mapKeys_congr hfg (hpt.2.2 e (Array.mem_toList_iff.mp he))

private theorem constantInfo_mapKeys_congr {md md' : Ix.Kernel.Mode} {P : md.Id → Prop}
    {f g : md.Id → md'.Id} (hfg : ∀ n, P n → f n = g n)
    {c : Ix.Kernel.ConstantInfo md} (hc : c.Good (Ix.Kernel.KeyScope.ofId P)) :
    c.mapKeys f = c.mapKeys g := by
  cases c with
  | axiomInfo cv => exact congrArg _ (constantVal_mapKeys_congr hfg hc)
  | defnInfo cv val hint =>
    simp only [Ix.Kernel.ConstantInfo.mapKeys, constantVal_mapKeys_congr hfg hc.1,
      expr_mapKeys_congr hfg hc.2]
  | thmInfo cv val =>
    simp only [Ix.Kernel.ConstantInfo.mapKeys, constantVal_mapKeys_congr hfg hc.1,
      expr_mapKeys_congr hfg hc.2]
  | indInfo cv caps =>
    simp only [Ix.Kernel.ConstantInfo.mapKeys, constantVal_mapKeys_congr hfg hc.1,
      indCaps_mapKeys_congr hfg hc.2]
  | ctorInfo cv nP nF =>
    exact congrArg (fun a => Ix.Kernel.ConstantInfo.ctorInfo a nP nF)
      (constantVal_mapKeys_congr hfg hc)
  | recInfo cv mI rP rules =>
    simp only [Ix.Kernel.ConstantInfo.mapKeys, constantVal_mapKeys_congr hfg hc.1]
    congr 1
    exact List.map_congr_left fun r hr => recRule_mapKeys_congr hfg (hc.2 r hr)
  | projInfo pt => exact congrArg _ (projTable_mapKeys_congr hfg hc)

private theorem env_mapKeys_congr {md md' : Ix.Kernel.Mode} {P : md.Id → Prop}
    {f g : md.Id → md'.Id} (hfg : ∀ n, P n → f n = g n)
    {env : Env md} (henv : env.Good (Ix.Kernel.KeyScope.ofId P)) :
    env.mapKeys f = env.mapKeys g := by
  obtain ⟨cs⟩ := env
  simp only [Ix.Kernel.Env.mapKeys]
  congr 1
  exact List.map_congr_left fun c hc => constantInfo_mapKeys_congr hfg (henv c hc)

private theorem defaultTable_check {t : Ix.Kernel.RoleTable}
    (h : Ix.Kernel.Reader.defaultTable = .ok t) : t.check = .ok () := by
  unfold Ix.Kernel.Reader.defaultTable at h
  generalize Ix.Kernel.Reader.defaultTableBytes = xb at h
  cases xb with
  | error _ => simp [bind, Except.bind] at h
  | ok bytes =>
    simp only [bind, Except.bind] at h
    cases ht : Ix.Kernel.RoleTable.ofBytes bytes with
    | none => simp [ht] at h
    | some t' =>
      simp only [ht] at h
      cases hc : t'.check with
      | error _ => simp [hc, Except.mapError] at h
      | ok u =>
        simp only [hc, Except.mapError, pure, Except.pure, Except.ok.injEq] at h
        subst h; cases u; exact hc

/-- **Semantic contract for `Ix.RoleBinding.Compile.finalize` additions:** `ixeFinal` extends `ixe`
(via `mergeSupport` + `Generated.emit`, display-metadata edits, and `roleBinding := some _`)
without altering any original record, blob, closure edge, hint on original records, published
address, or quotient fiber representation. Covers both covered finalization (`ixeFinal.named =
ixe.named`, where `Generated.emit` adds only evidence records/blobs/hints and `roleBinding`) and
uncovered finalization (`mergeSupport` also adding role-support publications). -/
structure FinalizedExtends (t : Ix.Kernel.RoleTable) (ixe ixeFinal : Ixon.Env) : Prop where
  /-- Every original record keeps identical raw bytes and decoded constant. -/
  constsPreserved : ∀ a lc, ixe.consts.get? a = some lc →
    ∃ lc', ixeFinal.consts.get? a = some lc' ∧ lc'.rawBytes = lc.rawBytes ∧ lc'.get? = lc.get?
  /-- Every original published address that exists in `ixeFinal.consts` already existed in `ixe.consts`. -/
  seedsClosed : ∀ n d, ixe.named.get? n = some d →
    ixeFinal.consts.contains d.addr = true → ixe.consts.contains d.addr = true
  /-- Every original projection record's owning block is already stored in `ixe.consts`. -/
  ownerInConsts : ∀ a c, recordAt ixe a = some c → ownerOf a c ≠ a →
    ixe.consts.contains (ownerOf a c) = true
  /-- No original record references a newly added constant record. -/
  refsClosed : ∀ a c, recordAt ixe a = some c → ∀ b, c.refs.contains b = true →
    ixeFinal.consts.contains b = true → ixe.consts.contains b = true
  /-- Newly added records introduce no new ground/literal edges out of original records. -/
  groundClosed : ∀ a b, ixe.consts.contains a = true → GroundEdge ixeFinal a b → GroundEdge ixe a b
  /-- Recursor edges out of original records are preserved in both directions. -/
  recsPreserved : ∀ a b, ixe.consts.contains a = true →
    (RecursorEdge ixeFinal a b ↔ RecursorEdge ixe a b)
  /-- Every original blob is preserved verbatim. -/
  blobsPreserved : ∀ a bs, ixe.blobs.get? a = some bs → ixeFinal.blobs.get? a = some bs
  /-- No original record references a newly added blob. -/
  blobsClosed : ∀ a c, recordAt ixe a = some c → ∀ b, c.refs.contains b = true →
    ixeFinal.blobs.contains b = true → ixe.blobs.contains b = true
  /-- Reader hints at every member of every original record are unchanged. -/
  hintsAgree : ∀ a i, ixe.consts.contains a = true →
    hintsOf ixeFinal (.member a i) = hintsOf ixe (.member a i)
  /-- Every originally published name keeps its published address. -/
  namedPreserved : ∀ n d, ixe.named.get? n = some d →
    ∃ d', ixeFinal.named.get? n = some d' ∧ d'.addr = d.addr
  /-- Either `named` is untouched (all covered `Generated.emit` runs), or any added role-support
  publications preserve `sourceAddrs`, `fiberAliasAt`, role bindings under `t`, and quotient bundle
  disjointness. -/
  namedCompat :
    ixeFinal.named = ixe.named ∨
    ((∀ (x : Ix.Kernel.Name) (a : Address), (Ix.LeanIngress.sourceAddrs ixe)[x]? = some a →
        (Ix.LeanIngress.sourceAddrs ixeFinal)[x]? = some a) ∧
     (∀ (x : Ix.Kernel.Name), ((Ix.LeanIngress.sourceAddrs ixe)[x]?).isSome = true →
        Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixeFinal (Ix.LeanIngress.roleAtMap t)) (.id x) =
          Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)) (.id x)) ∧
     PublishedRolesBound t ixeFinal ∧
     ∀ b, Ix.RoleEvidence.quotientBundle () = .ok b →
       Ix.LeanIngress.bundleDisjointB ixeFinal b = true)

/-- Convenience constructor for covered `Generated.emit` runs (`ixeFinal.named = ixe.named`). -/
theorem FinalizedExtends.ofEmit {t : Ix.Kernel.RoleTable} {ixe ixeFinal : Ixon.Env}
    (constsPreserved : ∀ a lc, ixe.consts.get? a = some lc →
      ∃ lc', ixeFinal.consts.get? a = some lc' ∧ lc'.rawBytes = lc.rawBytes ∧ lc'.get? = lc.get?)
    (seedsClosed : ∀ n d, ixe.named.get? n = some d →
      ixeFinal.consts.contains d.addr = true → ixe.consts.contains d.addr = true)
    (ownerInConsts : ∀ a c, recordAt ixe a = some c → ownerOf a c ≠ a →
      ixe.consts.contains (ownerOf a c) = true)
    (refsClosed : ∀ a c, recordAt ixe a = some c → ∀ b, c.refs.contains b = true →
      ixeFinal.consts.contains b = true → ixe.consts.contains b = true)
    (groundClosed : ∀ a b, ixe.consts.contains a = true → GroundEdge ixeFinal a b → GroundEdge ixe a b)
    (recsPreserved : ∀ a b, ixe.consts.contains a = true →
      (RecursorEdge ixeFinal a b ↔ RecursorEdge ixe a b))
    (blobsPreserved : ∀ a bs, ixe.blobs.get? a = some bs → ixeFinal.blobs.get? a = some bs)
    (blobsClosed : ∀ a c, recordAt ixe a = some c → ∀ b, c.refs.contains b = true →
      ixeFinal.blobs.contains b = true → ixe.blobs.contains b = true)
    (hintsAgree : ∀ a i, ixe.consts.contains a = true →
      hintsOf ixeFinal (.member a i) = hintsOf ixe (.member a i))
    (namedEq : ixeFinal.named = ixe.named) :
    FinalizedExtends t ixe ixeFinal where
  constsPreserved := constsPreserved
  seedsClosed := seedsClosed
  ownerInConsts := ownerInConsts
  refsClosed := refsClosed
  groundClosed := groundClosed
  recsPreserved := recsPreserved
  blobsPreserved := blobsPreserved
  blobsClosed := blobsClosed
  hintsAgree := hintsAgree
  namedPreserved _ d hlk := ⟨d, namedEq ▸ hlk, rfl⟩
  namedCompat := Or.inl namedEq

private theorem finalized_consts_contains {t : Ix.Kernel.RoleTable} {ixe ixeFinal : Ixon.Env}
    (hf : FinalizedExtends t ixe ixeFinal) {a : Address}
    (ha : ixe.consts.contains a = true) : ixeFinal.consts.contains a = true := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
  obtain ⟨lc, hlc⟩ := ha
  obtain ⟨lc', hlc', _, _⟩ := hf.constsPreserved a lc (by rwa [Std.HashMap.get?_eq_getElem?])
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
  exact ⟨lc', by rwa [← Std.HashMap.get?_eq_getElem?]⟩

private theorem finalized_recordAt_eq {t : Ix.Kernel.RoleTable} {ixe ixeFinal : Ixon.Env}
    (hf : FinalizedExtends t ixe ixeFinal) {a : Address}
    (ha : ixe.consts.contains a = true) : recordAt ixeFinal a = recordAt ixe a := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
  obtain ⟨lc, hlc⟩ := ha
  have hlc' : ixe.consts.get? a = some lc := by rwa [Std.HashMap.get?_eq_getElem?]
  obtain ⟨lcF, hlcF, _, hget⟩ := hf.constsPreserved a lc hlc'
  unfold recordAt
  rw [hlc', hlcF]
  exact hget

private theorem recordAt_contains {ixe : Ixon.Env} {a : Address} {c : Ixon.Constant}
    (h : recordAt ixe a = some c) : ixe.consts.contains a = true := by
  unfold recordAt at h
  cases hlk : ixe.consts.get? a with
  | none => rw [hlk] at h; cases h
  | some lc =>
    rw [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hlk]
    rfl

private theorem finalized_seed_iff {t : Ix.Kernel.RoleTable} {ixe ixeFinal : Ixon.Env}
    {sub : Ix.Environment} (hf : FinalizedExtends t ixe ixeFinal)
    (hpub : Published ixe sub) (a : Address) :
    Seed ixeFinal sub a ↔ Seed ixe sub a := by
  constructor
  · rintro ⟨n, ci, namedF, hsub, hnamedF, rfl⟩
    obtain ⟨named, hnamed⟩ := hpub n ci hsub
    obtain ⟨namedF', hnamedF', haddr⟩ := hf.namedPreserved n named hnamed
    rw [hnamedF] at hnamedF'
    cases hnamedF'
    exact ⟨n, ci, named, hsub, hnamed, haddr.symm⟩
  · rintro ⟨n, ci, named, hsub, hnamed, rfl⟩
    obtain ⟨namedF, hnamedF, haddr⟩ := hf.namedPreserved n named hnamed
    exact ⟨n, ci, namedF, hsub, hnamedF, haddr⟩

private theorem finalized_compiledReach_fwd {t : Ix.Kernel.RoleTable} {ixe ixeFinal : Ixon.Env}
    {sub : Ix.Environment} (hf : FinalizedExtends t ixe ixeFinal)
    (hpub : Published ixe sub) {a : Address}
    (hr : CompiledReach ixe (Seed ixe sub) a) :
    ixe.consts.contains a = true ∧ CompiledReach ixeFinal (Seed ixeFinal sub) a := by
  induction hr with
  | seed hs hc =>
    exact ⟨hc, .seed ((finalized_seed_iff hf hpub _).mpr hs) (finalized_consts_contains hf hc)⟩
  | step _ he ih =>
    obtain ⟨c, hrec, hbr⟩ := he
    have hrecF : recordAt ixeFinal _ = some c := (finalized_recordAt_eq hf ih.1).trans hrec
    rcases hbr with ⟨hown, hne⟩ | ⟨href, hc⟩
    · refine ⟨hown ▸ hf.ownerInConsts _ c hrec (hown.symm ▸ hne),
        .step ih.2 ⟨c, hrecF, Or.inl ⟨hown, hne⟩⟩⟩
    · exact ⟨hc, .step ih.2 ⟨c, hrecF, Or.inr ⟨href, finalized_consts_contains hf hc⟩⟩⟩
  | ground _ he ih =>
    obtain ⟨hc, t', hdt, s, hs, hbr⟩ := he
    refine ⟨hc, .ground ih.2 ⟨finalized_consts_contains hf hc, t', hdt, s, hs, ?_⟩⟩
    rcases hbr with ⟨r, p, hrp, hgr, hpEq | ⟨c, hrecP, hown⟩⟩ | ⟨c, hrecA, hlit⟩
    · exact Or.inl ⟨r, p, hrp, hgr, Or.inl hpEq⟩
    · exact Or.inl ⟨r, p, hrp, hgr, Or.inr ⟨c, (finalized_recordAt_eq hf (recordAt_contains hrecP)).trans hrecP, hown⟩⟩
    · exact Or.inr ⟨c, (finalized_recordAt_eq hf ih.1).trans hrecA, hlit⟩
  | recursor _ he ih =>
    exact ⟨he.1, .recursor ih.2 ((hf.recsPreserved _ _ ih.1).mpr he)⟩

private theorem finalized_compiledReach_bwd {t : Ix.Kernel.RoleTable} {ixe ixeFinal : Ixon.Env}
    {sub : Ix.Environment} (hf : FinalizedExtends t ixe ixeFinal)
    (hpub : Published ixe sub) {a : Address}
    (hr : CompiledReach ixeFinal (Seed ixeFinal sub) a) :
    ixe.consts.contains a = true ∧ CompiledReach ixe (Seed ixe sub) a := by
  induction hr with
  | seed hs hc =>
    have hsOrig := (finalized_seed_iff hf hpub _).mp hs
    rcases hsOrig with ⟨n, _, named, _, hnamed, haddr⟩
    have hcOrig : ixe.consts.contains _ = true := hf.seedsClosed n named hnamed (haddr ▸ hc)
    exact ⟨haddr ▸ hcOrig, .seed ((finalized_seed_iff hf hpub _).mp hs) (haddr ▸ hcOrig)⟩
  | step _ he ih =>
    obtain ⟨c, hrecF, hbr⟩ := he
    have hrec : recordAt ixe _ = some c := (finalized_recordAt_eq hf ih.1).symm.trans hrecF
    rcases hbr with ⟨hown, hne⟩ | ⟨href, hcF⟩
    · exact ⟨hown ▸ hf.ownerInConsts _ c hrec (hown.symm ▸ hne),
        .step ih.2 ⟨c, hrec, Or.inl ⟨hown, hne⟩⟩⟩
    · have hcOrig := hf.refsClosed _ c hrec _ href hcF
      exact ⟨hcOrig, .step ih.2 ⟨c, hrec, Or.inr ⟨href, hcOrig⟩⟩⟩
  | ground _ he ih =>
    have heOrig := hf.groundClosed _ _ ih.1 he
    exact ⟨heOrig.1, .ground ih.2 heOrig⟩
  | recursor _ he ih =>
    have heOrig := (hf.recsPreserved _ _ ih.1).mp he
    exact ⟨heOrig.1, .recursor ih.2 heOrig⟩

private theorem finalized_recordsOf_eq {t : Ix.Kernel.RoleTable} {ixe ixeFinal : Ixon.Env}
    (hf : FinalizedExtends t ixe ixeFinal) {order : List Address}
    (hall : ∀ a ∈ order, ixe.consts.contains a = true) :
    recordsOf ixeFinal order = recordsOf ixe order := by
  unfold recordsOf
  induction order with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filterMap_cons]
    have ha := hall a List.mem_cons_self
    rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
    obtain ⟨lc, hlc⟩ := ha
    have hlc' : ixe.consts.get? a = some lc := by rwa [Std.HashMap.get?_eq_getElem?]
    obtain ⟨lcF, hlcF, hraw, _⟩ := hf.constsPreserved a lc hlc'
    rw [hlc', hlcF]
    simp only [Option.map_some, hraw, ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

private theorem finalized_blobsOf_perm {t : Ix.Kernel.RoleTable} {ixe ixeFinal : Ixon.Env}
    (hf : FinalizedExtends t ixe ixeFinal) {order : List Address}
    (hall : ∀ a ∈ order, ixe.consts.contains a = true) :
    List.Perm (blobsOf ixe order) (blobsOf ixeFinal order) := by
  have hfold_congr : ∀ {α β : Type} (f1 f2 : β → α → β) (l : List α) (init : β),
      (∀ s a, a ∈ l → f1 s a = f2 s a) → l.foldl f1 init = l.foldl f2 init := by
    intro α β f1 f2 l
    induction l with
    | nil => intro _ _; rfl
    | cons a rest ih =>
      intro init h
      simp only [List.foldl_cons, h init a List.mem_cons_self]
      exact ih _ fun s x hx => h s x (List.mem_cons_of_mem _ hx)
  have hstep : ∀ (l : List Address) (init : Std.HashSet Address) (b : Address),
      (l.foldl (fun s a => match recordAt ixe a with | some c => c.refs.foldl (·.insert ·) s | none => s) init).contains b = true →
      init.contains b = true ∨ ∃ a ∈ l, ∃ c, recordAt ixe a = some c ∧ c.refs.contains b = true := by
    intro l
    induction l with
    | nil => intro init b h; exact Or.inl h
    | cons a rest ih =>
      intro init b h
      simp only [List.foldl_cons] at h
      rcases ih _ b h with h1 | ⟨a', ha', c', hrec', href'⟩
      · cases hrec : recordAt ixe a with
        | none => rw [hrec] at h1; exact Or.inl h1
        | some c =>
          rw [hrec] at h1
          dsimp only at h1
          have hArr : ∀ (xs : List Address) (s : Std.HashSet Address),
              (xs.foldl (·.insert ·) s).contains b = true → s.contains b = true ∨ b ∈ xs := by
            intro xs
            induction xs with
            | nil => intro s hxs; exact Or.inl hxs
            | cons x xs ihx =>
              intro s hxs
              simp only [List.foldl_cons] at hxs
              rcases ihx _ hxs with h2 | h2
              · rw [Std.HashSet.contains_insert, Bool.or_eq_true] at h2
                rcases h2 with hbx | hs
                · exact Or.inr (beq_iff_eq.mp hbx ▸ List.mem_cons_self)
                · exact Or.inl hs
              · exact Or.inr (List.mem_cons_of_mem _ h2)
          rw [← Array.foldl_toList] at h1
          rcases hArr c.refs.toList init h1 with hinit | hmem
          · exact Or.inl hinit
          · refine Or.inr ⟨a, List.mem_cons_self, c, hrec, ?_⟩
            exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hmem)
      · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', c', hrec', href'⟩
  have nodup_of_map_fst : ∀ {l : List (Address × ByteArray)}, (l.map Prod.fst).Nodup → l.Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons p rest ih =>
      intro h
      simp only [List.map_cons, List.nodup_cons] at h ⊢
      exact ⟨fun hm => h.1 (List.mem_map.mpr ⟨p, hm, rfl⟩), ih h.2⟩
  have hnd1 : (blobsOf ixe order).Nodup :=
    nodup_of_map_fst (Stream.blobsOf_keys ixe order)
  have hnd2 : (blobsOf ixeFinal order).Nodup :=
    nodup_of_map_fst (Stream.blobsOf_keys ixeFinal order)
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun ⟨b, bs⟩ => ?_
  unfold blobsOf
  simp only [List.mem_filter, Std.HashMap.mem_toList_iff_getElem?_eq_some]
  constructor
  · rintro ⟨hb, hcontain⟩
    have hb' : ixe.blobs.get? b = some bs := by rwa [Std.HashMap.get?_eq_getElem?]
    have hbf := hf.blobsPreserved b bs hb'
    refine ⟨by rwa [← Std.HashMap.get?_eq_getElem?], ?_⟩
    have hEq := hfold_congr
      (fun (s : Std.HashSet Address) (a : Address) => match recordAt ixe a with | some c => c.refs.foldl (·.insert ·) s | none => s)
      (fun (s : Std.HashSet Address) (a : Address) => match recordAt ixeFinal a with | some c => c.refs.foldl (·.insert ·) s | none => s)
      order {} fun s a ha => by rw [finalized_recordAt_eq hf (hall a ha)]
    exact (congrArg (·.contains b) hEq).symm.trans hcontain
  · rintro ⟨hbf, hcontain⟩
    have hEq := hfold_congr
      (fun (s : Std.HashSet Address) (a : Address) => match recordAt ixeFinal a with | some c => c.refs.foldl (·.insert ·) s | none => s)
      (fun (s : Std.HashSet Address) (a : Address) => match recordAt ixe a with | some c => c.refs.foldl (·.insert ·) s | none => s)
      order {} fun s a ha => by rw [finalized_recordAt_eq hf (hall a ha)]
    have hcontainOrig :
        (order.foldl (init := ({} : Std.HashSet Address)) (fun s a =>
          match recordAt ixe a with | some c => c.refs.foldl (·.insert ·) s | none => s)).contains b = true :=
      (congrArg (·.contains b) hEq).symm.trans hcontain
    have husedRef : ∃ a ∈ order, ∃ c, recordAt ixe a = some c ∧ c.refs.contains b = true := by
      rcases hstep order {} b hcontainOrig with hEmpty | hEx
      · simp at hEmpty
      · exact hEx
    obtain ⟨a, _, c, hrec, href⟩ := husedRef
    have hbcF : ixeFinal.blobs.contains b = true := by
      rw [Std.HashMap.contains_eq_isSome_getElem?, hbf]; rfl
    have hbc := hf.blobsClosed a c hrec b href hbcF
    rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at hbc
    obtain ⟨bs0, hbs0⟩ := hbc
    have hbs0' : ixe.blobs.get? b = some bs0 := by rwa [Std.HashMap.get?_eq_getElem?]
    have hbf0 := hf.blobsPreserved b bs0 hbs0'
    rw [Std.HashMap.get?_eq_getElem?, hbf] at hbf0
    cases hbf0
    exact ⟨hbs0, hcontainOrig⟩

private theorem env_mapKeys_id {md : Ix.Kernel.Mode} (env : Env md) :
    env.mapKeys (fun i => i) = env := by
  cases env with
  | mk cs =>
    simp only [Ix.Kernel.Env.mapKeys, Ix.Kernel.ConstantInfo.mapKeys_id_fun, List.map_id]

private theorem except_bind_pure_eq {ε α β : Type} {m : Except ε α} {a b : β}
    (h : (m >>= fun _ => pure a) = .ok b) : b = a := by
  cases m with
  | error _ => cases h
  | ok _ => cases h; rfl

private theorem checkDecl_consts_good {μ : Ix.Kernel.CheckMode} {F : Nat}
    {P : Ix.Kernel.Mode.Id .source → Prop} {ev : Ix.Kernel.Evidences .source}
    {env env' : Env .source} {d : Ix.Kernel.Declaration .source}
    (hall : ∀ c ∈ env.consts, c.Good (Ix.Kernel.KeyScope.ofId P))
    (hd : d.Good (Ix.Kernel.KeyScope.ofId P))
    (h : Ix.Kernel.checkDecl μ (Ix.Kernel.fueledOps μ F) ev env d = .ok env') :
    ∀ c ∈ env'.consts, c.Good (Ix.Kernel.KeyScope.ofId P) := by
  have hRel : Ix.Kernel.EnvRel P (fun i => i) env env :=
    ⟨fun _ _ _ _ heq => heq, hall, (env_mapKeys_id env).symm⟩
  have hE := hRel.toG
  have hops := Ix.Kernel.fueledOps_sim
    (P := Ix.Kernel.KeyScope.ofId P) (f := fun i => i)
    (L := Ix.Kernel.LitLink (Ix.Kernel.KeyScope.ofId P) (fun i => i)) μ F
  have hEmptyEv : (∅ : Ix.Kernel.Evidences .source).Good (Ix.Kernel.KeyScope.ofId P) :=
    fun _ hp => by simp at hp
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨hcv, hv⟩ := hd
    simp only [Ix.Kernel.checkDecl] at h
    split at h
    · cases h
    cases hcvRun : Ix.Kernel.checkConstantVal (Ix.Kernel.fueledOps μ F) env cv with
    | error _ => rw [hcvRun] at h; cases h
    | ok cvA =>
      rw [hcvRun] at h
      simp only [bind, Except.bind] at h
      cases hdefRun : Ix.Kernel.checkDefnVal (Ix.Kernel.fueledOps μ F) env cvA value hint with
      | error _ => rw [hdefRun] at h; cases h
      | ok env2 =>
        rw [hdefRun] at h
        dsimp only at h
        have henvEq : env' = env2 := by
          split at h
          · split at h
            · split at h
              · cases hfd : env2.find? cvA.name with
                | none => rw [hfd] at h; cases h
                | some c =>
                  rw [hfd] at h
                  cases c with
                  | defnInfo val value' hint' =>
                    dsimp only at h
                    cases hcert : Ix.Kernel.certifyNatEqs (Ix.Kernel.fueledOps μ F) env
                        ((Ix.Kernel.natOpEquations 0 cvA.name).map fun eq =>
                          (Ix.Kernel.Expr.substConst0 cvA.name value' eq.1,
                           Ix.Kernel.Expr.substConst0 cvA.name value' eq.2)) with
                    | error _ => rw [hcert] at h; cases h
                    | ok okb =>
                      rw [hcert] at h
                      dsimp only at h
                      split at h
                      · split at h
                        · cases hdm : Ix.Kernel.checkDivModEvidence (Ix.Kernel.fueledOps μ F) ev env env2 cvA.name with
                          | error _ => rw [hdm] at h; cases h
                          | ok _ => rw [hdm] at h; cases h; rfl
                        · cases h; rfl
                      · cases h
                  | _ => cases h
              · cases h
            · cases h
          · split at h
            · cases hdm : Ix.Kernel.checkDivModEvidence (Ix.Kernel.fueledOps μ F) ev env env2 cvA.name with
              | error _ => rw [hdm] at h; cases h
              | ok _ => rw [hdm] at h; cases h; rfl
            · cases h; rfl
        rw [henvEq]
        obtain ⟨hcvAG, _⟩ := Ix.Kernel.checkConstantVal_sim_name hops hE hcv cvA hcvRun
        obtain ⟨_, _, hE2⟩ := Ix.Kernel.checkDefnVal_sim hops hE hcvAG.1 hv hint env2 hdefRun
        exact hE2.toLit.all
  | thmDecl cv value =>
    have h0 : Ix.Kernel.checkDecl μ (Ix.Kernel.fueledOps μ F) ∅ env (.thmDecl cv value) = .ok env' := h
    obtain ⟨_, _, hE'⟩ := Ix.Kernel.checkDecl_sim μ hops hEmptyEv hE hd
      (Or.inr (Ix.Kernel.KeyScope.ofId_all P)) env' h0
    exact hE'.toLit.all
  | opaqueDecl cv value =>
    have h0 : Ix.Kernel.checkDecl μ (Ix.Kernel.fueledOps μ F) ∅ env (.opaqueDecl cv value) = .ok env' := h
    obtain ⟨_, _, hE'⟩ := Ix.Kernel.checkDecl_sim μ hops hEmptyEv hE hd
      (Or.inr (Ix.Kernel.KeyScope.ofId_all P)) env' h0
    exact hE'.toLit.all
  | axiomDecl cv =>
    have h0 : Ix.Kernel.checkDecl μ (Ix.Kernel.fueledOps μ F) ∅ env (.axiomDecl cv) = .ok env' := h
    obtain ⟨_, _, hE'⟩ := Ix.Kernel.checkDecl_sim μ hops hEmptyEv hE hd
      (Or.inr (Ix.Kernel.KeyScope.ofId_all P)) env' h0
    exact hE'.toLit.all
  | basisDecl kind =>
    have h0 : Ix.Kernel.checkDecl μ (Ix.Kernel.fueledOps μ F) ∅ env (.basisDecl kind) = .ok env' := h
    obtain ⟨_, _, hE'⟩ := Ix.Kernel.checkDecl_sim μ hops hEmptyEv hE hd
      (Or.inr (Ix.Kernel.KeyScope.ofId_all P)) env' h0
    exact hE'.toLit.all
  | indDecl block nP =>
    have h0 : Ix.Kernel.checkDecl μ (Ix.Kernel.fueledOps μ F) ∅ env (.indDecl block nP) = .ok env' := h
    obtain ⟨_, _, hE'⟩ := Ix.Kernel.checkDecl_sim μ hops hEmptyEv hE hd
      (Or.inr (Ix.Kernel.KeyScope.ofId_all P)) env' h0
    exact hE'.toLit.all
  | quotDecl k cv =>
    have h0 : Ix.Kernel.checkDecl μ (Ix.Kernel.fueledOps μ F) ∅ env (.quotDecl k cv) = .ok env' := h
    obtain ⟨_, _, hE'⟩ := Ix.Kernel.checkDecl_sim μ hops hEmptyEv hE hd
      (Or.inr (Ix.Kernel.KeyScope.ofId_all P)) env' h0
    exact hE'.toLit.all

private theorem foldlM_checkDecl_consts_good {μ : Ix.Kernel.CheckMode} {F : Nat}
    {P : Ix.Kernel.Mode.Id .source → Prop} {ev : Ix.Kernel.Evidences .source} :
    ∀ {ds : List (Ix.Kernel.Declaration .source)} {env env' : Env .source},
      (∀ c ∈ env.consts, c.Good (Ix.Kernel.KeyScope.ofId P)) →
      (∀ d ∈ ds, d.Good (Ix.Kernel.KeyScope.ofId P)) →
      ds.foldlM (Ix.Kernel.checkDecl μ (Ix.Kernel.fueledOps μ F) ev) env = .ok env' →
      ∀ c ∈ env'.consts, c.Good (Ix.Kernel.KeyScope.ofId P)
  | [], _, _, hall, _, h => by cases h; exact hall
  | d :: rest, env, env', hall, hds, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hdRun : Ix.Kernel.checkDecl μ (Ix.Kernel.fueledOps μ F) ev env d with
    | error _ => rw [hdRun] at h; cases h
    | ok env1 =>
      rw [hdRun] at h
      exact foldlM_checkDecl_consts_good
        (checkDecl_consts_good hall (hds d List.mem_cons_self) hdRun)
        (fun x hx => hds x (List.mem_cons_of_mem _ hx)) h

/-- Every constant installed in `envQ` by a `SourceAcceptsQ` run is good over the
artifact's quotient representatives `QRepAt ixe (roleAtMap t)` (bundle-only names
appear only in the evidence proofs, never in declarations installed into `envQ`). -/
theorem sourceAcceptsQ_consts_good {condense : Ix.Environment → Ix.CondensedBlocks}
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment}
    {ixe : Ixon.Env} {t : Ix.Kernel.RoleTable} {envQ : Env .source}
    (h : SourceAcceptsQ condense env roots sub ixe t envQ) :
    ∀ c ∈ envQ.consts,
      c.Good (Ix.Kernel.KeyScope.ofId (Ix.LeanIngress.QRepAt ixe (Ix.LeanIngress.roleAtMap t))) := by
  obtain ⟨_, pre, ds, _, hprep, hacc⟩ := h
  obtain ⟨_, _, _, hdsGood, _, _, _⟩ := Ix.LeanIngress.prepareSourceCollapsedAt_good hprep
  obtain ⟨F, hF⟩ := Ix.Kernel.Cached.AcceptsRef.iff.mp hacc
  exact foldlM_checkDecl_consts_good
    (fun _ hc => by simp [Ix.Kernel.Env.empty] at hc)
    (fun d hd => hdsGood d (Array.mem_toList_iff.mp hd))
    hF

/-- **Preservation of `IxonCommutesCovering` under `FinalizedExtends`:** any finalized extension
of a compiled artifact (display metadata, `roleBinding`, evidence/support records, blobs, hints,
and compatible role-support publications) preserves `Published`, `IxonAcceptsRef`,
`RenamesSource`, `CommutesStrong`, and `ReadingCovers` on the exact same compiled closure `order`
and installed environment `envA`. -/
theorem IxonCommutesCovering.finalized {ixe ixeFinal : Ixon.Env} {sub : Ix.Environment}
    {t : Ix.Kernel.RoleTable} {envQ : Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (hpub : Published ixe sub)
    (hgoodQ : ∀ c ∈ envQ.consts,
      c.Good (Ix.Kernel.KeyScope.ofId (Ix.LeanIngress.QRepAt ixe (Ix.LeanIngress.roleAtMap t))))
    (hcov : IxonCommutesCovering.{w} ixe sub t envQ)
    (hf : FinalizedExtends t ixe ixeFinal) :
    Published ixeFinal sub ∧ IxonCommutesCovering.{w} ixeFinal sub t envQ := by
  have hpubF : Published ixeFinal sub := by
    intro n ci hsub
    obtain ⟨named, hnamed⟩ := hpub n ci hsub
    obtain ⟨namedF, hnamedF, _⟩ := hf.namedPreserved n named hnamed
    exact ⟨namedF, hnamedF⟩
  obtain ⟨binding, hbind, limits, order, envA, cx, hacc, hcx, hren, hcomm, hread⟩ := hcov
  obtain ⟨horder, t', pre, ev, ds, hadm, hpre, hprep, href⟩ := hacc
  have hallOrder : ∀ a ∈ order, ixe.consts.contains a = true := fun a ha =>
    (finalized_compiledReach_fwd hf hpub ((horder.complete a).mp ha)).1
  have hrecEq : recordsOf ixeFinal order = recordsOf ixe order :=
    finalized_recordsOf_eq hf hallOrder
  have hblobsPerm : List.Perm (blobsOf ixe order) (blobsOf ixeFinal order) :=
    finalized_blobsOf_perm hf hallOrder
  have horderF : ClosureOrder ixeFinal (Seed ixeFinal sub) order := by
    refine ⟨horder.nodup, fun a => ?_, ?_⟩
    · constructor
      · intro ha
        exact (finalized_compiledReach_fwd hf hpub ((horder.complete a).mp ha)).2
      · intro hr
        exact (horder.complete a).mpr (finalized_compiledReach_bwd hf hpub hr).2
    · refine horder.ordered.imp_of_mem fun {a b} ha hb hnot hrefF => hnot ?_
      obtain ⟨c, hrecF, r, hrMem, cr, hrcrF, hown, hne⟩ := hrefF
      have hrec : recordAt ixe a = some c := (finalized_recordAt_eq hf (hallOrder a ha)).symm.trans hrecF
      have hrc : c.refs.contains r = true := Array.contains_iff_mem.mpr hrMem
      have hrOrig : ixe.consts.contains r = true :=
        hf.refsClosed a c hrec r hrc (recordAt_contains hrcrF)
      have hrcr : recordAt ixe r = some cr := (finalized_recordAt_eq hf hrOrig).symm.trans hrcrF
      exact ⟨c, hrec, r, hrMem, cr, hrcr, hown, hne⟩
  have hhintsRec : ∀ p ∈ recordsOf ixe order, ∀ i,
      hintsOf ixeFinal (.member p.1 i) = hintsOf ixe (.member p.1 i) := fun p hp i =>
    hf.hintsAgree p.1 i (hallOrder p.1 (Stream.mem_recordsOf hp).1)
  have hprepF : Ix.Kernel.Admission.prepareWith Address.admissionHash binding pre limits
      (recordsOf ixeFinal order) (blobsOf ixeFinal order) (hintsOf ixeFinal) = .ok (ev, ds) := by
    rw [hrecEq]
    exact prepareWith_blobs_perm_hints_congr hprep hblobsPerm hhintsRec
  have haccF : IxonAcceptsRef binding limits ixeFinal (Seed ixeFinal sub) order envA :=
    ⟨horderF, t', pre, ev, ds, hadm, hpre, hprepF, href⟩
  -- Relate `admissionContext` on `ixeFinal` to `cx` on `ixe`
  have hcxF : ∃ cxF, admissionContext binding limits ixeFinal order = some cxF ∧
      cxF = { cx with hint := hintsOf ixeFinal } := by
    unfold admissionContext at hcx ⊢
    rw [hrecEq]
    cases ha1 : Ix.Kernel.Admission.admitBinding Address.blake3Pure binding with
    | error _ => simp [ha1, Except.toOption, bind, Option.bind] at hcx
    | ok t0 =>
      cases hp1 : Ix.Kernel.Reader.preludeFor (md := .anon) t0 with
      | error _ => simp [ha1, hp1, Except.toOption, bind, Option.bind] at hcx
      | ok pre0 =>
        cases hd1 : Ix.Kernel.Admission.decodeRecords limits (recordsOf ixe order) with
        | error _ => simp [ha1, hp1, hd1, Except.toOption, bind, Option.bind] at hcx
        | ok consts0 =>
          simp only [ha1, hp1, hd1, Except.toOption, bind, Option.bind, pure, Option.some.injEq] at hcx ⊢
          rw [← hcx]
          refine ⟨_, rfl, ?_⟩
          unfold Ix.Kernel.Admission.streamContext
          rw [contextOf_blobs_perm t0 consts0.toArray (pre0.records ++ pre0.evidence) pre0.blobs
            (hintsOf ixeFinal) _ hblobsPerm.symm
            ((hblobsPerm.map Prod.fst).nodup_iff.mp (Stream.blobsOf_keys ixe order))]
          rfl
  obtain ⟨cxF, hcxFEq, hcxFRel⟩ := hcxF
  have hkeyAtEq : cxF.keyAt = cx.keyAt := by rw [hcxFRel]; rfl
  -- Transport `RenamesSource`, `CommutesStrong`, and `ReadingCovers`
  obtain ⟨b, hb, hrel, hrenRead⟩ := hren
  rcases hf.namedCompat with hnamedEq | ⟨hsaPres, hfaPres, hrbF, hbDisj⟩
  · -- Covered case: `ixeFinal.named = ixe.named`
    have hsaEq : Ix.LeanIngress.sourceAddrs ixeFinal = Ix.LeanIngress.sourceAddrs ixe := by
      unfold Ix.LeanIngress.sourceAddrs; rw [hnamedEq]
    have hfaEq : ∀ roles, Ix.LeanIngress.fiberAliasAt ixeFinal roles = Ix.LeanIngress.fiberAliasAt ixe roles := by
      intro roles; unfold Ix.LeanIngress.fiberAliasAt; rw [hsaEq]
    have hqkEq : ∀ n, quotientKey ixeFinal t n = quotientKey ixe t n := by
      intro n; unfold quotientKey; rw [hfaEq]
    have hkaEq : ∀ k, keyAddress ixeFinal t k = keyAddress ixe t k := by
      intro k; cases k <;> simp [keyAddress, hsaEq]
    have hratEq : readingAt ixeFinal t cxF = readingAt ixe t cx := by
      funext c; unfold readingAt; rw [hkaEq, hkeyAtEq]
    have hqrepEq : Ix.LeanIngress.QRepAt ixeFinal (Ix.LeanIngress.roleAtMap t) =
        Ix.LeanIngress.QRepAt ixe (Ix.LeanIngress.roleAtMap t) := by
      funext n; unfold Ix.LeanIngress.QRepAt Ix.LeanIngress.QIn; rw [hsaEq, hfaEq]
    have hboEq : Ix.LeanIngress.BundleOnly ixeFinal b = Ix.LeanIngress.BundleOnly ixe b := by
      funext n; unfold Ix.LeanIngress.BundleOnly; rw [hsaEq]
    have hevEq : Ix.LeanIngress.evAddr ixeFinal b = Ix.LeanIngress.evAddr ixe b := by
      funext n; unfold Ix.LeanIngress.evAddr; rw [hsaEq]
    refine ⟨hpubF, binding, hbind, limits, order, envA, cxF, haccF, hcxFEq, ?_, ?_, ?_⟩
    · refine ⟨b, hb, ?_, ?_⟩
      · rw [hqrepEq, hboEq, hevEq]; exact hrel
      · intro c hc e hre
        rw [hratEq] at hre
        rw [hevEq]
        exact hrenRead c hc e hre
    · rw [hratEq]; exact hcomm
    · intro n ci hsub hns hnt
      rw [hqkEq] at hns hnt ⊢
      obtain ⟨c, hc, hcn, haddr, hsome⟩ := hread n ci hsub hns hnt
      refine ⟨c, hc, hcn, ?_, ?_⟩
      · rw [hkaEq, hnamedEq]; exact haddr
      · rw [hratEq]; exact hsome
  · -- General uncovered case (`mergeSupport` added role-support names to `named`)
    have hbdF : Ix.LeanIngress.bundleDisjointB ixeFinal b = true := hbDisj b hb
    let Pq : Ix.Kernel.Mode.Id .source → Prop :=
      Ix.LeanIngress.QRepAt ixe (Ix.LeanIngress.roleAtMap t)
    let Pnew : Ix.Kernel.Mode.Id .source → Prop := fun n =>
      Ix.LeanIngress.QRepAt ixeFinal (Ix.LeanIngress.roleAtMap t) n ∨ Ix.LeanIngress.BundleOnly ixeFinal b n
    have hPmono : ∀ n, Pq n → Pnew n := by
      rintro n ⟨⟨hrn, hsome⟩, hfix⟩
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
      have haF := hsaPres n a ha
      refine Or.inl ⟨⟨hrn, by rw [haF]; rfl⟩, ?_⟩
      rw [hfaPres n hsome, hfix]
    have hevAgree : ∀ n, Pq n → Ix.LeanIngress.evAddr ixeFinal b n = Ix.LeanIngress.evAddr ixe b n := by
      rintro n ⟨⟨_, hsome⟩, _⟩
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
      simp only [Ix.LeanIngress.evAddr, ha, hsaPres n a ha]
    have hkaAgree : ∀ c ∈ envQ.consts, keyAddress ixeFinal t c.name = keyAddress ixe t c.name := by
      intro c hc
      have hgood : c.name.Good (Ix.Kernel.KeyScope.ofId Pq) := (hgoodQ c hc).name
      cases hcn : c.name with
      | id x =>
        rw [hcn] at hgood
        simp only [Ix.Kernel.Key.good_id] at hgood
        obtain ⟨⟨_, hsome⟩, _⟩ := hgood
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
        simp only [keyAddress, ha, hsaPres x a ha]
      | role r => rfl
      | aux _ _ => rfl
    have hratAgree : ∀ c ∈ envQ.consts, readingAt ixeFinal t cxF c = readingAt ixe t cx c := by
      intro c hc
      unfold readingAt
      rw [hkaAgree c hc, hkeyAtEq]
    have hrelF : Ix.Kernel.EnvRel Pnew (Ix.LeanIngress.evAddr ixeFinal b) envQ envA := by
      refine ⟨Ix.LeanIngress.evAddr_injOn (tableBound_of (defaultTable_check table) hrbF) hbdF, ?_, ?_⟩
      · intro c hc
        exact constantInfo_good_mono hPmono (hgoodQ c hc)
      · rw [hrel.eq]
        exact (env_mapKeys_congr hevAgree hgoodQ).symm
    refine ⟨hpubF, binding, hbind, limits, order, envA, cxF, haccF, hcxFEq, ?_, ?_, ?_⟩
    · refine ⟨b, hb, hrelF, fun c hc e hre => ?_⟩
      rw [hratAgree c hc] at hre
      obtain ⟨he, hfind⟩ := hrenRead c hc e hre
      have hkc := key_map_congr hevAgree (hgoodQ c hc).name
      have hcc := constantInfo_mapKeys_congr hevAgree (hgoodQ c hc)
      rw [hkc, hcc]
      exact ⟨he, hfind⟩
    · intro V _ M
      obtain ⟨N, hN⟩ := hcomm V M
      exact ⟨N, fun c hc e hre φ ρ => hN c hc e (hratAgree c hc ▸ hre) φ ρ⟩
    · intro n ci hsub hns hnt
      have hqk : quotientKey ixeFinal t n = quotientKey ixe t n := by
        unfold quotientKey
        cases hik : Ix.LeanIngress.ingressKey n with
        | role r => rfl
        | aux _ _ =>
          unfold Ix.LeanIngress.ingressKey Ix.Kernel.Key.ofName at hik
          split at hik <;> cases hik
        | id x =>
          cases hsa : (Ix.LeanIngress.sourceAddrs ixe)[x]? with
          | some a => exact hfaPres x (by rw [hsa]; rfl)
          | none =>
            have hfaNone : (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t))[x]? = none := by
              unfold Ix.LeanIngress.fiberAliasAt
              rw [Std.HashMap.getElem?_ofList_of_contains_eq_false]
              refine Bool.eq_false_iff.mpr fun hc => ?_
              obtain ⟨e, he, he1⟩ : ∃ e : Ix.Kernel.Name × Ix.Kernel.Key .source,
                  e ∈ (Ix.LeanIngress.sourceAddrs ixe).toList.filterMap _ ∧ e.1 = x := by
                simpa using hc
              obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.mp he
              have hp1 : p.1 = x := (Ix.LeanIngress.aliasEntryAt_fst hpe).symm.trans he1
              have hpm := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
              rw [hp1, hsa] at hpm
              cases hpm
            have hqkOld : quotientKey ixe t n = .id x := by
              unfold quotientKey; rw [hik]; simp [Ix.LeanIngress.Key.subst, hfaNone]
            obtain ⟨c, _, hcn, _, hsome⟩ :=
              hread n ci hsub (by rw [hqkOld]; intro h; cases h) (by rw [hqkOld]; rfl)
            unfold readingAt at hsome
            rw [hcn, hqkOld] at hsome
            simp [keyAddress, hsa, bind, Option.bind] at hsome
      rw [hqk] at hns hnt ⊢
      obtain ⟨c, hc, hcn, haddr, hsome⟩ := hread n ci hsub hns hnt
      have hget : sub.consts.get? n = some ci := by
        rw [Std.HashMap.get?_eq_getElem?]
        exact (Std.HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mp hsub).2
      obtain ⟨named, hnamed⟩ := hpub n ci hget
      obtain ⟨namedF, hnamedF, haddrF⟩ := hf.namedPreserved n named hnamed
      refine ⟨c, hc, hcn, ?_, ?_⟩
      · rw [hkaAgree c hc, haddr, hnamed, hnamedF]
        simp [haddrF]
      · rw [hratAgree c hc]; exact hsome

/-- **Finalization corollary of `CompileCorrect`:** lifts `CompileCorrect` across any
`FinalizedExtends t ixe ixeFinal` (covering `Ix.RoleBinding.Compile.finalize` additions:
role-support & evidence records, blobs, hints, `roleBinding`, display metadata, and compatible
support publications). -/
theorem CompileCorrect.finalized (h : CompileCorrect.{w})
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment}
    {ixe ixeFinal : Ixon.Env} {failures : Failures}
    {t : Ix.Kernel.RoleTable} {envQ : Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (compiled : compileReport env = .ok (ixe, failures))
    (none : NoFailure failures sub)
    (bound : PublishedRolesBound t ixe)
    (agree : PublishedAgree ixe)
    (evidenceAgrees : EvidenceCheck.EvidenceAgrees t ixe)
    (evidence : RoleClosure.RoleEvidenceChecks)
    (hf : FinalizedExtends t ixe ixeFinal) :
    Published ixeFinal sub ∧ IxonCommutesCovering.{w} ixeFinal sub t envQ := by
  obtain ⟨hpub, hcov⟩ :=
    h env roots sub ixe failures t envQ table quotient compiled none bound
      agree evidenceAgrees evidence
  exact hcov.finalized table hpub (sourceAcceptsQ_consts_good quotient) hf

/-! ### Executable, kernel-checked `FinalizedExtends` verifier (`finalizeExtendsCheck`) -/

private def listEqB {α : Type} (eqB : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqB x y && listEqB eqB xs ys
  | _, _ => false

private theorem listEqB_sound {α : Type} {eqB : α → α → Bool}
    (hs : ∀ a b, eqB a b = true → a = b) :
    ∀ {xs ys : List α}, listEqB eqB xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | x :: xs, y :: ys, h => by
    simp only [listEqB, Bool.and_eq_true] at h
    rw [hs x y h.1, listEqB_sound hs h.2]

private def arrayEqB {α : Type} (eqB : α → α → Bool) (a b : Array α) : Bool :=
  listEqB eqB a.toList b.toList

private theorem arrayEqB_sound {α : Type} {eqB : α → α → Bool}
    (hs : ∀ a b, eqB a b = true → a = b) {a b : Array α} (h : arrayEqB eqB a b = true) :
    a = b :=
  Array.toList_inj.mp (listEqB_sound hs h)

private def univEqB : Ixon.Univ → Ixon.Univ → Bool
  | .zero, .zero => true
  | .succ a, .succ b => univEqB a b
  | .max a1 a2, .max b1 b2 => univEqB a1 b1 && univEqB a2 b2
  | .imax a1 a2, .imax b1 b2 => univEqB a1 b1 && univEqB a2 b2
  | .var a, .var b => decide (a = b)
  | _, _ => false

private theorem univEqB_sound : ∀ {a b : Ixon.Univ}, univEqB a b = true → a = b
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => congrArg Ixon.Univ.succ (univEqB_sound h)
  | .max a1 a2, .max b1 b2, h => by
    simp only [univEqB, Bool.and_eq_true] at h
    rw [univEqB_sound h.1, univEqB_sound h.2]
  | .imax a1 a2, .imax b1 b2, h => by
    simp only [univEqB, Bool.and_eq_true] at h
    rw [univEqB_sound h.1, univEqB_sound h.2]
  | .var a, .var b, h => congrArg Ixon.Univ.var (of_decide_eq_true h)

private def exprEqB : Ixon.Expr → Ixon.Expr → Bool
  | .sort a, .sort b => decide (a = b)
  | .var a, .var b => decide (a = b)
  | .ref i1 u1, .ref i2 u2 => decide (i1 = i2) && arrayEqB (fun x y => decide (x = y)) u1 u2
  | .recur i1 u1, .recur i2 u2 => decide (i1 = i2) && arrayEqB (fun x y => decide (x = y)) u1 u2
  | .prj i1 f1 e1, .prj i2 f2 e2 => decide (i1 = i2) && decide (f1 = f2) && exprEqB e1 e2
  | .str a, .str b => decide (a = b)
  | .nat a, .nat b => decide (a = b)
  | .app f1 a1, .app f2 a2 => exprEqB f1 f2 && exprEqB a1 a2
  | .lam t1 b1, .lam t2 b2 => exprEqB t1 t2 && exprEqB b1 b2
  | .all t1 b1, .all t2 b2 => exprEqB t1 t2 && exprEqB b1 b2
  | .letE nd1 m1 t1 v1 b1, .letE nd2 m2 t2 v2 b2 =>
    decide (nd1 = nd2) && decide (m1 = m2) && exprEqB t1 t2 && exprEqB v1 v2 && exprEqB b1 b2
  | .share a, .share b => decide (a = b)
  | _, _ => false

private theorem exprEqB_sound : ∀ {a b : Ixon.Expr}, exprEqB a b = true → a = b
  | .sort _, .sort _, h => congrArg _ (of_decide_eq_true h)
  | .var _, .var _, h => congrArg _ (of_decide_eq_true h)
  | .ref _ _, .ref _ _, h => by
    simp only [exprEqB, Bool.and_eq_true] at h
    rw [of_decide_eq_true h.1, arrayEqB_sound (fun _ _ => of_decide_eq_true) h.2]
  | .recur _ _, .recur _ _, h => by
    simp only [exprEqB, Bool.and_eq_true] at h
    rw [of_decide_eq_true h.1, arrayEqB_sound (fun _ _ => of_decide_eq_true) h.2]
  | .prj _ _ _, .prj _ _ _, h => by
    simp only [exprEqB, Bool.and_eq_true] at h
    rw [of_decide_eq_true h.1.1, of_decide_eq_true h.1.2, exprEqB_sound h.2]
  | .str _, .str _, h => congrArg _ (of_decide_eq_true h)
  | .nat _, .nat _, h => congrArg _ (of_decide_eq_true h)
  | .app _ _, .app _ _, h => by
    simp only [exprEqB, Bool.and_eq_true] at h
    rw [exprEqB_sound h.1, exprEqB_sound h.2]
  | .lam _ _, .lam _ _, h => by
    simp only [exprEqB, Bool.and_eq_true] at h
    rw [exprEqB_sound h.1, exprEqB_sound h.2]
  | .all _ _, .all _ _, h => by
    simp only [exprEqB, Bool.and_eq_true] at h
    rw [exprEqB_sound h.1, exprEqB_sound h.2]
  | .letE _ _ _ _ _, .letE _ _ _ _ _, h => by
    simp only [exprEqB, Bool.and_eq_true] at h
    rw [of_decide_eq_true h.1.1.1.1, of_decide_eq_true h.1.1.1.2,
        exprEqB_sound h.1.1.2, exprEqB_sound h.1.2, exprEqB_sound h.2]
  | .share _, .share _, h => congrArg _ (of_decide_eq_true h)

private def binderNodeEqB : Ixon.BinderNode → Ixon.BinderNode → Bool
  | .never m1, .never m2 => decide (m1 = m2)
  | .zero m1, .zero m2 => decide (m1 = m2)
  | .ifAllZero p1 m1, .ifAllZero p2 m2 =>
    arrayEqB (fun x y => decide (x = y)) p1 p2 && decide (m1 = m2)
  | .share v1, .share v2 => decide (v1 = v2)
  | .undecided m1, .undecided m2 => decide (m1 = m2)
  | _, _ => false

private theorem binderNodeEqB_sound : ∀ {a b : Ixon.BinderNode}, binderNodeEqB a b = true → a = b
  | .never _, .never _, h => congrArg _ (of_decide_eq_true h)
  | .zero _, .zero _, h => congrArg _ (of_decide_eq_true h)
  | .ifAllZero _ _, .ifAllZero _ _, h => by
    simp only [binderNodeEqB, Bool.and_eq_true] at h
    rw [arrayEqB_sound (fun _ _ => of_decide_eq_true) h.1, of_decide_eq_true h.2]
  | .share _, .share _, h => congrArg _ (of_decide_eq_true h)
  | .undecided _, .undecided _, h => congrArg _ (of_decide_eq_true h)

private def binderBlockEqB (a b : Ixon.BinderBlock) : Bool :=
  decide (a.shared = b.shared) && decide (a.index = b.index) &&
  decide (a.variant = b.variant) && arrayEqB binderNodeEqB a.nodes b.nodes

private theorem binderBlockEqB_sound {a b : Ixon.BinderBlock} (h : binderBlockEqB a b = true) :
    a = b := by
  obtain ⟨s1, i1, v1, n1⟩ := a
  obtain ⟨s2, i2, v2, n2⟩ := b
  simp only [binderBlockEqB, Bool.and_eq_true] at h
  rw [of_decide_eq_true h.1.1.1, of_decide_eq_true h.1.1.2, of_decide_eq_true h.1.2,
      arrayEqB_sound (fun _ _ => binderNodeEqB_sound) h.2]

private def definitionEqB (a b : Ixon.Definition) : Bool :=
  decide (a.kind = b.kind) && decide (a.safety = b.safety) && decide (a.asserts = b.asserts) &&
  decide (a.lvls = b.lvls) && exprEqB a.typ b.typ && exprEqB a.value b.value

private theorem definitionEqB_sound {a b : Ixon.Definition} (h : definitionEqB a b = true) :
    a = b := by
  obtain ⟨k1, s1, a1, l1, t1, v1⟩ := a
  obtain ⟨k2, s2, a2, l2, t2, v2⟩ := b
  simp only [definitionEqB, Bool.and_eq_true] at h
  rw [of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.1.1.1.2,
      of_decide_eq_true h.1.1.1.2, of_decide_eq_true h.1.1.2,
      exprEqB_sound h.1.2, exprEqB_sound h.2]

private def recRuleEqB (a b : Ixon.RecursorRule) : Bool :=
  decide (a.fields = b.fields) && exprEqB a.rhs b.rhs

private theorem recRuleEqB_sound {a b : Ixon.RecursorRule} (h : recRuleEqB a b = true) : a = b := by
  obtain ⟨f1, r1⟩ := a; obtain ⟨f2, r2⟩ := b
  simp only [recRuleEqB, Bool.and_eq_true] at h
  rw [of_decide_eq_true h.1, exprEqB_sound h.2]

private def recursorEqB (a b : Ixon.Recursor) : Bool :=
  decide (a.k = b.k) && decide (a.isUnsafe = b.isUnsafe) && decide (a.lvls = b.lvls) &&
  decide (a.params = b.params) && decide (a.indices = b.indices) &&
  decide (a.motives = b.motives) && decide (a.minors = b.minors) &&
  exprEqB a.typ b.typ && arrayEqB recRuleEqB a.rules b.rules

private theorem recursorEqB_sound {a b : Ixon.Recursor} (h : recursorEqB a b = true) : a = b := by
  obtain ⟨k1, u1, l1, p1, i1, m1, mn1, t1, r1⟩ := a
  obtain ⟨k2, u2, l2, p2, i2, m2, mn2, t2, r2⟩ := b
  simp only [recursorEqB, Bool.and_eq_true] at h
  rw [of_decide_eq_true h.1.1.1.1.1.1.1.1, of_decide_eq_true h.1.1.1.1.1.1.1.2,
      of_decide_eq_true h.1.1.1.1.1.1.2, of_decide_eq_true h.1.1.1.1.1.2,
      of_decide_eq_true h.1.1.1.1.2, of_decide_eq_true h.1.1.1.2,
      of_decide_eq_true h.1.1.2, exprEqB_sound h.1.2,
      arrayEqB_sound (fun _ _ => recRuleEqB_sound) h.2]

private def ctorEqB (a b : Ixon.Constructor) : Bool :=
  if hF : a.fields = b.fields then
    decide (a.isUnsafe = b.isUnsafe) && decide (a.lvls = b.lvls) &&
    decide (a.cidx = b.cidx) && decide (a.params = b.params) &&
    decide ((hF ▸ a.fieldModes : Ixon.FieldModes b.fields.toNat) = b.fieldModes) &&
    exprEqB a.typ b.typ
  else false

private theorem ctorEqB_sound {a b : Ixon.Constructor} (h : ctorEqB a b = true) : a = b := by
  obtain ⟨u1, l1, c1, p1, f1, fm1, t1⟩ := a
  obtain ⟨u2, l2, c2, p2, f2, fm2, t2⟩ := b
  unfold ctorEqB at h
  dsimp only at h
  split at h
  · rename_i hF
    subst hF
    simp only [Bool.and_eq_true] at h
    rw [of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.1.1.1.2,
        of_decide_eq_true h.1.1.1.2, of_decide_eq_true h.1.1.2,
        of_decide_eq_true h.1.2, exprEqB_sound h.2]
  · cases h

private def inductiveEqB (a b : Ixon.Inductive) : Bool :=
  decide (a.isUnsafe = b.isUnsafe) && decide (a.lvls = b.lvls) &&
  decide (a.params = b.params) && decide (a.indices = b.indices) &&
  exprEqB a.typ b.typ && arrayEqB ctorEqB a.ctors b.ctors

private theorem inductiveEqB_sound {a b : Ixon.Inductive} (h : inductiveEqB a b = true) : a = b := by
  obtain ⟨u1, l1, p1, i1, t1, c1⟩ := a
  obtain ⟨u2, l2, p2, i2, t2, c2⟩ := b
  simp only [inductiveEqB, Bool.and_eq_true] at h
  rw [of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.1.1.1.2,
      of_decide_eq_true h.1.1.1.2, of_decide_eq_true h.1.1.2,
      exprEqB_sound h.1.2, arrayEqB_sound (fun _ _ => ctorEqB_sound) h.2]

private def mutConstEqB : Ixon.MutConst → Ixon.MutConst → Bool
  | .defn a, .defn b => definitionEqB a b
  | .indc a, .indc b => inductiveEqB a b
  | .recr a, .recr b => recursorEqB a b
  | _, _ => false

private theorem mutConstEqB_sound : ∀ {a b : Ixon.MutConst}, mutConstEqB a b = true → a = b
  | .defn _, .defn _, h => congrArg _ (definitionEqB_sound h)
  | .indc _, .indc _, h => congrArg _ (inductiveEqB_sound h)
  | .recr _, .recr _, h => congrArg _ (recursorEqB_sound h)

private def constInfoEqB : Ixon.ConstantInfo → Ixon.ConstantInfo → Bool
  | .defn a, .defn b => definitionEqB a b
  | .recr a, .recr b => recursorEqB a b
  | .axio a, .axio b => decide (a.isUnsafe = b.isUnsafe) && decide (a.lvls = b.lvls) && exprEqB a.typ b.typ
  | .quot a, .quot b => decide (a.kind = b.kind) && decide (a.lvls = b.lvls) && exprEqB a.typ b.typ
  | .cPrj a, .cPrj b => decide (a.idx = b.idx) && decide (a.cidx = b.cidx) && (a.block == b.block)
  | .rPrj a, .rPrj b => decide (a.idx = b.idx) && (a.block == b.block)
  | .iPrj a, .iPrj b => decide (a.idx = b.idx) && (a.block == b.block)
  | .dPrj a, .dPrj b => decide (a.idx = b.idx) && (a.block == b.block)
  | .muts a, .muts b => arrayEqB mutConstEqB a b
  | _, _ => false

private theorem constInfoEqB_sound : ∀ {a b : Ixon.ConstantInfo}, constInfoEqB a b = true → a = b
  | .defn _, .defn _, h => congrArg _ (definitionEqB_sound h)
  | .recr _, .recr _, h => congrArg _ (recursorEqB_sound h)
  | .axio ⟨u1, l1, t1⟩, .axio ⟨u2, l2, t2⟩, h => by
    simp only [constInfoEqB, Bool.and_eq_true] at h
    rw [of_decide_eq_true h.1.1, of_decide_eq_true h.1.2, exprEqB_sound h.2]
  | .quot ⟨k1, l1, t1⟩, .quot ⟨k2, l2, t2⟩, h => by
    simp only [constInfoEqB, Bool.and_eq_true] at h
    rw [of_decide_eq_true h.1.1, of_decide_eq_true h.1.2, exprEqB_sound h.2]
  | .cPrj ⟨i1, c1, b1⟩, .cPrj ⟨i2, c2, b2⟩, h => by
    simp only [constInfoEqB, Bool.and_eq_true] at h
    rw [of_decide_eq_true h.1.1, of_decide_eq_true h.1.2, beq_iff_eq.mp h.2]
  | .rPrj ⟨i1, b1⟩, .rPrj ⟨i2, b2⟩, h => by
    simp only [constInfoEqB, Bool.and_eq_true] at h
    rw [of_decide_eq_true h.1, beq_iff_eq.mp h.2]
  | .iPrj ⟨i1, b1⟩, .iPrj ⟨i2, b2⟩, h => by
    simp only [constInfoEqB, Bool.and_eq_true] at h
    rw [of_decide_eq_true h.1, beq_iff_eq.mp h.2]
  | .dPrj ⟨i1, b1⟩, .dPrj ⟨i2, b2⟩, h => by
    simp only [constInfoEqB, Bool.and_eq_true] at h
    rw [of_decide_eq_true h.1, beq_iff_eq.mp h.2]
  | .muts _, .muts _, h => congrArg _ (arrayEqB_sound (fun _ _ => mutConstEqB_sound) h)

private def constEqB (a b : Ixon.Constant) : Bool :=
  constInfoEqB a.info b.info &&
  arrayEqB exprEqB a.sharing b.sharing &&
  arrayEqB (fun x y => x == y) a.refs b.refs &&
  arrayEqB univEqB a.univs b.univs &&
  arrayEqB binderBlockEqB a.binders b.binders

private theorem constEqB_sound {a b : Ixon.Constant} (h : constEqB a b = true) : a = b := by
  obtain ⟨i1, s1, r1, u1, b1⟩ := a
  obtain ⟨i2, s2, r2, u2, b2⟩ := b
  simp only [constEqB, Bool.and_eq_true] at h
  rw [constInfoEqB_sound h.1.1.1.1,
      arrayEqB_sound (fun _ _ => exprEqB_sound) h.1.1.1.2,
      arrayEqB_sound (fun _ _ => beq_iff_eq.mp) h.1.1.2,
      arrayEqB_sound (fun _ _ => univEqB_sound) h.1.2,
      arrayEqB_sound (fun _ _ => binderBlockEqB_sound) h.2]

private def constOptEqB : Option Ixon.Constant → Option Ixon.Constant → Bool
  | none, none => true
  | some a, some b => constEqB a b
  | _, _ => false

private theorem constOptEqB_sound : ∀ {a b : Option Ixon.Constant}, constOptEqB a b = true → a = b
  | none, none, _ => rfl
  | some _, some _, h => congrArg some (constEqB_sound h)

private def projAtOf (ixe : Ixon.Env) : Std.HashMap (Ix.Kernel.ConstRef Address) Address :=
  ixe.consts.fold (init := {}) fun m a lc =>
    match lc.get? with
    | some c =>
      match c.info with
      | .dPrj p => m.insert (.member p.block p.idx.toNat) a
      | _ => m
    | none => m

private def hintEqB : Lean.ReducibilityHints → Lean.ReducibilityHints → Bool
  | .opaque, .opaque => true
  | .abbrev, .abbrev => true
  | .regular a, .regular b => decide (a = b)
  | _, _ => false

private theorem hintEqB_sound : ∀ {a b : Lean.ReducibilityHints}, hintEqB a b = true → a = b
  | .opaque, .opaque, _ => rfl
  | .abbrev, .abbrev, _ => rfl
  | .regular _, .regular _, h => congrArg _ (of_decide_eq_true h)

private def hintOptEqB : Option Lean.ReducibilityHints → Option Lean.ReducibilityHints → Bool
  | none, none => true
  | some a, some b => hintEqB a b
  | _, _ => false

private theorem hintOptEqB_sound :
    ∀ {a b : Option Lean.ReducibilityHints}, hintOptEqB a b = true → a = b
  | none, none, _ => rfl
  | some _, some _, h => congrArg some (hintEqB_sound h)

private def checkStep (b : Bool) (msg : String) : Except String Unit :=
  if b then .ok () else .error msg

private theorem checkStep_bind_ok {b : Bool} {msg : String} {k : Unit → Except String Unit}
    (h : (checkStep b msg >>= k) = .ok ()) : b = true ∧ k () = .ok () := by
  cases b with
  | false => simp [checkStep, bind, Except.bind] at h
  | true => simpa [checkStep, bind, Except.bind] using h

/-- **Executable, kernel-checked verifier for `FinalizedExtends t ixe ixeFinal`:** pure, total,
and strictly within `[propext, Classical.choice, Quot.sound]`, deciding that `ixeFinal` extends
`ixe` (as produced by `Ix.RoleBinding.Compile.finalize`) without violating any record, blob,
closure edge, hint, or quotient fiber invariant. -/
def finalizeExtendsCheck (t : Ix.Kernel.RoleTable) (ixe ixeFinal : Ixon.Env) : Except String Unit := do
  -- 1. All original consts preserved (rawBytes + decoded constant)
  checkStep (ixe.consts.toList.all fun (a, lc) =>
      match ixeFinal.consts.get? a with
      | some lc' => lc'.rawBytes.data == lc.rawBytes.data && constOptEqB lc'.get? lc.get?
      | none => false)
    "finalize check: an original constant record changed or disappeared"
  -- 2. Seeds closed
  checkStep (ixe.named.toList.all fun (_, d) =>
      !ixeFinal.consts.contains d.addr || ixe.consts.contains d.addr)
    "finalize check: a published address absent from original consts was added"
  -- 3. Projection owners in original consts
  checkStep (ixe.consts.toList.all fun (a, lc) =>
      match lc.get? with
      | some c => ownerOf a c == a || ixe.consts.contains (ownerOf a c)
      | none => true)
    "finalize check: an original projection record's block is missing from original consts"
  -- 4. Refs closed
  checkStep (ixe.consts.toList.all fun (_, lc) =>
      match lc.get? with
      | some c => c.refs.toList.all fun b => !ixeFinal.consts.contains b || ixe.consts.contains b
      | none => true)
    "finalize check: an original record references a newly added constant"
  -- 5. Ground edges closed (no newly added role-bound constant is ground-reachable from original consts,
  --    and no newly added projection points to an original block)
  checkStep (ixeFinal.consts.toList.all fun (p, lc) =>
      if ixe.consts.contains p then true
      else match lc.get? with
        | some c => !ixe.consts.contains (ownerOf p c)
        | none => true)
    "finalize check: a newly added projection targets an original block"
  checkStep (Ix.Kernel.Role.all.all fun s =>
      match t.addressOf? s with
      | some b =>
        if ixeFinal.consts.contains b && !ixe.consts.contains b then
          (Ix.Kernel.Role.all.all fun r =>
            if (groundRoles r).contains s then
              match t.addressOf? r with
              | some p =>
                !ixe.consts.contains p &&
                match recordAt ixeFinal p with
                | some c => !ixe.consts.contains (ownerOf p c)
                | none => true
              | none => true
            else true) &&
          (ixe.consts.toList.all fun (_, lc) =>
            match lc.get? with
            | some c => !(literalRoles c).contains s
            | none => true)
        else true
      | none => true)
    "finalize check: a newly added role record introduces a new ground edge from original consts"
  -- 6. Recursor edges preserved in both directions on original consts
  let idxOld := artifactRecIndex ixe
  let idxNew := artifactRecIndex ixeFinal
  checkStep (idxNew.blocks.toList.all fun (a, shapeNew) =>
      if ixe.consts.contains a then
        shapeNew.recs.toList.all fun r =>
          r.block == a ||
          (ixe.consts.contains r.block &&
            match idxOld.blocks[a]? with
            | some shapeOld => shapeOld.recs.toList.any fun r0 => r0.block == r.block
            | none => false)
      else true)
    "finalize check: a newly added recursor attaches to an original inductive block"
  checkStep (idxOld.blocks.toList.all fun (a, shapeOld) =>
      if ixe.consts.contains a then
        shapeOld.recs.toList.all fun r =>
          r.block == a ||
          (ixeFinal.consts.contains r.block &&
            match idxNew.blocks[a]? with
            | some shapeNew => shapeNew.recs.toList.any fun r0 => r0.block == r.block
            | none => false)
      else true)
    "finalize check: an original recursor edge disappeared"
  -- 7. Blobs preserved and closed
  checkStep (ixe.blobs.toList.all fun (a, bs) =>
      match ixeFinal.blobs.get? a with
      | some bs' => bs'.data == bs.data
      | none => false)
    "finalize check: an original blob changed or disappeared"
  checkStep (ixe.consts.toList.all fun (_, lc) =>
      match lc.get? with
      | some c => c.refs.toList.all fun b => !ixeFinal.blobs.contains b || ixe.blobs.contains b
      | none => true)
    "finalize check: an original record references a newly added blob"
  -- 8. Hints agree on all original consts and their definition projections
  checkStep (ixe.consts.toList.all fun (a, _) =>
      hintOptEqB (ixeFinal.anonHints.get? a) (ixe.anonHints.get? a))
    "finalize check: an original record's reducibility hint changed"
  let pOld := projAtOf ixe
  let pNew := projAtOf ixeFinal
  checkStep (pOld.toList.all fun (r, aOld) =>
      if ixe.consts.contains r.block then
        (pNew.get? r == some aOld) &&
        hintOptEqB (ixeFinal.anonHints.get? aOld) (ixe.anonHints.get? aOld)
      else true)
    "finalize check: an original definition projection hint changed"
  checkStep (pNew.toList.all fun (r, _) =>
      if ixe.consts.contains r.block then pOld.contains r else true)
    "finalize check: a newly added definition projection attaches to an original block"
  -- 9. Named preserved + compatible sourceAddrs / fiberAliasAt / role bindings / bundle disjointness
  checkStep (ixe.named.toList.all fun (n, d) =>
      match ixeFinal.named.get? n with
      | some d' => d'.addr == d.addr
      | none => false)
    "finalize check: an original published name changed address or disappeared"
  let saOld := Ix.LeanIngress.sourceAddrs ixe
  let saNew := Ix.LeanIngress.sourceAddrs ixeFinal
  let faOld := Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)
  let faNew := Ix.LeanIngress.fiberAliasAt ixeFinal (Ix.LeanIngress.roleAtMap t)
  checkStep (saOld.toList.all fun (x, a) =>
      (saNew[x]? == some a) &&
      (Ix.LeanIngress.Key.subst faNew (.id x) == Ix.LeanIngress.Key.subst faOld (.id x)))
    "finalize check: sourceAddrs or fiberAliasAt changed on an original name"
  checkStep (publishedRolesBound t ixeFinal)
    "finalize check: finalized artifact violates PublishedRolesBound"
  match Ix.RoleEvidence.quotientBundle () with
  | .error _ => pure ()
  | .ok b => do
    checkStep (Ix.LeanIngress.bundleDisjointB ixeFinal b)
      "finalize check: finalized artifact is not disjoint from the quotient bundle"
    pure ()

/-- **Soundness of `finalizeExtendsCheck`:** whenever the default role table is `t` and
`finalizeExtendsCheck t ixe ixeFinal = .ok ()`, `FinalizedExtends t ixe ixeFinal` holds. -/
theorem finalizeExtendsCheck_sound {t : Ix.Kernel.RoleTable} {ixe ixeFinal : Ixon.Env}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (h : finalizeExtendsCheck t ixe ixeFinal = .ok ()) :
    FinalizedExtends t ixe ixeFinal := by
  unfold finalizeExtendsCheck at h
  obtain ⟨h1, h⟩ := checkStep_bind_ok h
  obtain ⟨h2, h⟩ := checkStep_bind_ok h
  obtain ⟨h3, h⟩ := checkStep_bind_ok h
  obtain ⟨h4, h⟩ := checkStep_bind_ok h
  obtain ⟨h5a, h⟩ := checkStep_bind_ok h
  obtain ⟨h5b, h⟩ := checkStep_bind_ok h
  obtain ⟨h6a, h⟩ := checkStep_bind_ok h
  obtain ⟨h6b, h⟩ := checkStep_bind_ok h
  obtain ⟨h7a, h⟩ := checkStep_bind_ok h
  obtain ⟨h7b, h⟩ := checkStep_bind_ok h
  obtain ⟨h8a, h⟩ := checkStep_bind_ok h
  obtain ⟨h8b, h⟩ := checkStep_bind_ok h
  obtain ⟨h8c, h⟩ := checkStep_bind_ok h
  obtain ⟨h9a, h⟩ := checkStep_bind_ok h
  obtain ⟨h9b, h⟩ := checkStep_bind_ok h
  obtain ⟨h9c, h⟩ := checkStep_bind_ok h
  have hConsts : ∀ a lc, ixe.consts.get? a = some lc →
      ∃ lc', ixeFinal.consts.get? a = some lc' ∧ lc'.rawBytes = lc.rawBytes ∧ lc'.get? = lc.get? := by
    intro a lc hlk
    have hmem : (a, lc) ∈ ixe.consts.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
    have hi := List.all_eq_true.mp h1 (a, lc) hmem
    dsimp only at hi
    cases hlk' : ixeFinal.consts.get? a with
    | none => rw [hlk'] at hi; cases hi
    | some lc' =>
      rw [hlk'] at hi
      simp only [Bool.and_eq_true] at hi
      exact ⟨lc', rfl, ByteArray.ext (beq_iff_eq.mp hi.1), constOptEqB_sound hi.2⟩
  have hSeeds : ∀ n d, ixe.named.get? n = some d →
      ixeFinal.consts.contains d.addr = true → ixe.consts.contains d.addr = true := by
    intro n d hlk hcF
    obtain ⟨n', _, hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp
      (by rwa [← Std.HashMap.get?_eq_getElem?])
    have hi := List.all_eq_true.mp h2 (n', d) hmem
    simpa [hcF] using hi
  have hOwner : ∀ a c, recordAt ixe a = some c → ownerOf a c ≠ a →
      ixe.consts.contains (ownerOf a c) = true := by
    intro a c hrec hne
    unfold recordAt at hrec
    cases hlk : ixe.consts.get? a with
    | none => rw [hlk] at hrec; cases hrec
    | some lc =>
      rw [hlk] at hrec
      have hmem : (a, lc) ∈ ixe.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hi := List.all_eq_true.mp h3 (a, lc) hmem
      dsimp only at hi
      have hget : lc.get? = some c := hrec
      rw [hget] at hi
      simp only [Bool.or_eq_true, beq_iff_eq] at hi
      exact hi.resolve_left hne
  have hRefs : ∀ a c, recordAt ixe a = some c → ∀ b, c.refs.contains b = true →
      ixeFinal.consts.contains b = true → ixe.consts.contains b = true := by
    intro a c hrec b href hcF
    unfold recordAt at hrec
    cases hlk : ixe.consts.get? a with
    | none => rw [hlk] at hrec; cases hrec
    | some lc =>
      rw [hlk] at hrec
      have hmem : (a, lc) ∈ ixe.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hi := List.all_eq_true.mp h4 (a, lc) hmem
      dsimp only at hi
      have hget : lc.get? = some c := hrec
      rw [hget] at hi
      have hbi := List.all_eq_true.mp hi b (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp href))
      simpa [hcF] using hbi
  have hGround : ∀ a b, ixe.consts.contains a = true → GroundEdge ixeFinal a b → GroundEdge ixe a b := by
    intro a b ha hg
    obtain ⟨hbF, t', hdt, s, hs, hbr⟩ := hg
    rw [table] at hdt; cases hdt
    have hbOrig : ixe.consts.contains b = true := by
      cases hbc : ixe.consts.contains b with
      | true => rfl
      | false =>
        have hsi := List.all_eq_true.mp h5b s (Ix.Kernel.Role.mem_all s)
        simp only [hs, hbF, hbc, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hsi
        rcases hbr with ⟨r, p, hrp, hgr, hpEq | ⟨c, hrecP, hown⟩⟩ | ⟨c, hrecA, hlit⟩
        · have hri := List.all_eq_true.mp hsi.1 r (Ix.Kernel.Role.mem_all r)
          have hgrB : (groundRoles r).contains s = true := List.elem_eq_true_of_mem hgr
          simp only [hgrB, ↓reduceIte, hrp, Bool.and_eq_true] at hri
          subst hpEq
          rw [ha] at hri
          cases hri.1
        · have hri := List.all_eq_true.mp hsi.1 r (Ix.Kernel.Role.mem_all r)
          have hgrB : (groundRoles r).contains s = true := List.elem_eq_true_of_mem hgr
          simp only [hgrB, ↓reduceIte, hrp, hrecP, hown, ha, Bool.not_true, Bool.and_false] at hri
          cases hri
        · have hlcA : ∃ lc, ixe.consts.get? a = some lc := by
            rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
            obtain ⟨lc, hlc⟩ := ha; exact ⟨lc, by rwa [Std.HashMap.get?_eq_getElem?]⟩
          obtain ⟨lc, hlc⟩ := hlcA
          obtain ⟨lcF, hlcF, _, hget⟩ := hConsts a lc hlc
          have hrecOrig : lc.get? = some c := by
            unfold recordAt at hrecA; rw [hlcF] at hrecA; exact hget.symm.trans hrecA
          have hmem : (a, lc) ∈ ixe.consts.toList :=
            Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
          have hai := List.all_eq_true.mp hsi.2 (a, lc) hmem
          have hlitB : (literalRoles c).contains s = true := List.elem_eq_true_of_mem hlit
          simp only [hrecOrig, hlitB, Bool.not_true] at hai
          cases hai
    refine ⟨hbOrig, t, table, s, hs, ?_⟩
    rcases hbr with ⟨r, p, hrp, hgr, hpEq | ⟨c, hrecP, hown⟩⟩ | ⟨c, hrecA, hlit⟩
    · exact Or.inl ⟨r, p, hrp, hgr, Or.inl hpEq⟩
    · have hpOrig : ixe.consts.contains p = true := by
        cases hpc : ixe.consts.contains p with
        | true => rfl
        | false =>
          unfold recordAt at hrecP
          cases hlkF : ixeFinal.consts.get? p with
          | none => rw [hlkF] at hrecP; cases hrecP
          | some lcF =>
            rw [hlkF] at hrecP
            have hmem : (p, lcF) ∈ ixeFinal.consts.toList :=
              Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
            have hpi := List.all_eq_true.mp h5a (p, lcF) hmem
            have hget : lcF.get? = some c := hrecP
            simp only [hpc, Bool.false_eq_true, ↓reduceIte, hget, hown, ha, Bool.not_true] at hpi
      have hlcP : ∃ lc, ixe.consts.get? p = some lc := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at hpOrig
        obtain ⟨lc, hlc⟩ := hpOrig; exact ⟨lc, by rwa [Std.HashMap.get?_eq_getElem?]⟩
      obtain ⟨lc, hlc⟩ := hlcP
      obtain ⟨lcF, hlcF, _, hget⟩ := hConsts p lc hlc
      have hrecOrig : recordAt ixe p = some c := by
        unfold recordAt at hrecP ⊢; rw [hlcF] at hrecP; rw [hlc]; exact hget.symm.trans hrecP
      exact Or.inl ⟨r, p, hrp, hgr, Or.inr ⟨c, hrecOrig, hown⟩⟩
    · have hlcA : ∃ lc, ixe.consts.get? a = some lc := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
        obtain ⟨lc, hlc⟩ := ha; exact ⟨lc, by rwa [Std.HashMap.get?_eq_getElem?]⟩
      obtain ⟨lc, hlc⟩ := hlcA
      obtain ⟨lcF, hlcF, _, hget⟩ := hConsts a lc hlc
      have hrecOrig : recordAt ixe a = some c := by
        unfold recordAt at hrecA ⊢; rw [hlcF] at hrecA; rw [hlc]; exact hget.symm.trans hrecA
      exact Or.inr ⟨c, hrecOrig, hlit⟩
  have hRecs : ∀ a b, ixe.consts.contains a = true →
      (RecursorEdge ixeFinal a b ↔ RecursorEdge ixe a b) := by
    intro a b ha
    constructor
    · rintro ⟨_, hne, shapeNew, hblk, r, hrMem, rfl⟩
      have hmem : (a, shapeNew) ∈ (artifactRecIndex ixeFinal).blocks.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hblk
      have hai := List.all_eq_true.mp h6a (a, shapeNew) hmem
      simp only [ha, ↓reduceIte] at hai
      have hri := List.all_eq_true.mp hai r (Array.mem_toList_iff.mpr hrMem)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hri
      obtain ⟨hbc, hsh⟩ := hri.resolve_left hne
      cases hshOld : (artifactRecIndex ixe).blocks[a]? with
      | none => rw [hshOld] at hsh; cases hsh
      | some shapeOld =>
        rw [hshOld] at hsh
        obtain ⟨r0, hr0Mem, hr0Eq⟩ := List.any_eq_true.mp hsh
        exact ⟨hbc, hne, shapeOld, hshOld, r0, Array.mem_toList_iff.mp hr0Mem, beq_iff_eq.mp hr0Eq⟩
    · rintro ⟨_, hne, shapeOld, hblk, r, hrMem, rfl⟩
      have hmem : (a, shapeOld) ∈ (artifactRecIndex ixe).blocks.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hblk
      have hai := List.all_eq_true.mp h6b (a, shapeOld) hmem
      simp only [ha, ↓reduceIte] at hai
      have hri := List.all_eq_true.mp hai r (Array.mem_toList_iff.mpr hrMem)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hri
      obtain ⟨hbc, hsh⟩ := hri.resolve_left hne
      cases hshNew : (artifactRecIndex ixeFinal).blocks[a]? with
      | none => rw [hshNew] at hsh; cases hsh
      | some shapeNew =>
        rw [hshNew] at hsh
        obtain ⟨r0, hr0Mem, hr0Eq⟩ := List.any_eq_true.mp hsh
        exact ⟨hbc, hne, shapeNew, hshNew, r0, Array.mem_toList_iff.mp hr0Mem, beq_iff_eq.mp hr0Eq⟩
  have hBlobsP : ∀ a bs, ixe.blobs.get? a = some bs → ixeFinal.blobs.get? a = some bs := by
    intro a bs hlk
    have hmem : (a, bs) ∈ ixe.blobs.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
    have hi := List.all_eq_true.mp h7a (a, bs) hmem
    dsimp only at hi
    cases hlk' : ixeFinal.blobs.get? a with
    | none => rw [hlk'] at hi; cases hi
    | some bs' =>
      rw [hlk'] at hi
      exact congrArg some (ByteArray.ext (beq_iff_eq.mp hi))
  have hBlobsC : ∀ a c, recordAt ixe a = some c → ∀ b, c.refs.contains b = true →
      ixeFinal.blobs.contains b = true → ixe.blobs.contains b = true := by
    intro a c hrec b href hbF
    unfold recordAt at hrec
    cases hlk : ixe.consts.get? a with
    | none => rw [hlk] at hrec; cases hrec
    | some lc =>
      rw [hlk] at hrec
      have hmem : (a, lc) ∈ ixe.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hi := List.all_eq_true.mp h7b (a, lc) hmem
      dsimp only at hi
      have hget : lc.get? = some c := hrec
      rw [hget] at hi
      have hbi := List.all_eq_true.mp hi b (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp href))
      simpa [hbF] using hbi
  have hHints : ∀ a i, ixe.consts.contains a = true →
      hintsOf ixeFinal (.member a i) = hintsOf ixe (.member a i) := by
    intro a i ha
    unfold hintsOf
    change hintOf <$> ixeFinal.anonHints.get? (((projAtOf ixeFinal).get? (.member a i)).getD a) =
           hintOf <$> ixe.anonHints.get? (((projAtOf ixe).get? (.member a i)).getD a)
    cases hpo : (projAtOf ixe).get? (.member a i) with
    | some aOld =>
      have hmem : (Ix.Kernel.ConstRef.member a i, aOld) ∈ (projAtOf ixe).toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      have hi := List.all_eq_true.mp h8b (.member a i, aOld) hmem
      simp only [Ix.Kernel.ConstRef.block, ha, ↓reduceIte, Bool.and_eq_true] at hi
      rw [beq_iff_eq.mp hi.1]
      simp only [Option.getD_some, hintOptEqB_sound hi.2]
    | none =>
      have hpn : (projAtOf ixeFinal).get? (.member a i) = none := by
        cases hpn' : (projAtOf ixeFinal).get? (.member a i) with
        | none => rfl
        | some aNew =>
          have hmem : (Ix.Kernel.ConstRef.member a i, aNew) ∈ (projAtOf ixeFinal).toList :=
            Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
          have hi := List.all_eq_true.mp h8c (.member a i, aNew) hmem
          simp only [Ix.Kernel.ConstRef.block, ha, ↓reduceIte,
            Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hpo] at hi
          cases hi
      rw [hpn]
      simp only [Option.getD_none]
      have hlcA : ∃ lc, ixe.consts.get? a = some lc := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at ha
        obtain ⟨lc, hlc⟩ := ha; exact ⟨lc, by rwa [Std.HashMap.get?_eq_getElem?]⟩
      obtain ⟨lc, hlc⟩ := hlcA
      have hmem : (a, lc) ∈ ixe.consts.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by rwa [← Std.HashMap.get?_eq_getElem?])
      rw [hintOptEqB_sound (List.all_eq_true.mp h8a (a, lc) hmem)]
  have hNamed : ∀ n d, ixe.named.get? n = some d →
      ∃ d', ixeFinal.named.get? n = some d' ∧ d'.addr = d.addr := by
    intro n d hlk
    obtain ⟨n', hn'eq, hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp
      (by rwa [← Std.HashMap.get?_eq_getElem?])
    have hi := List.all_eq_true.mp h9a (n', d) hmem
    dsimp only at hi
    cases hlk' : ixeFinal.named.get? n' with
    | none => rw [hlk'] at hi; cases hi
    | some d' =>
      rw [hlk'] at hi
      have hcongr : ixeFinal.named.get? n = ixeFinal.named.get? n' := by
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?]
        exact Std.HashMap.getElem?_congr hn'eq
      exact ⟨d', hcongr.trans hlk', beq_iff_eq.mp hi⟩
  have hSA : ∀ (x : Ix.Kernel.Name) (a : Address), (Ix.LeanIngress.sourceAddrs ixe)[x]? = some a →
      (Ix.LeanIngress.sourceAddrs ixeFinal)[x]? = some a := by
    intro x a hlk
    have hmem : (x, a) ∈ (Ix.LeanIngress.sourceAddrs ixe).toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hlk
    have hi := List.all_eq_true.mp h9b (x, a) hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact hi.1
  have hFA : ∀ (x : Ix.Kernel.Name), ((Ix.LeanIngress.sourceAddrs ixe)[x]?).isSome = true →
      Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixeFinal (Ix.LeanIngress.roleAtMap t)) (.id x) =
        Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)) (.id x) := by
    intro x hsome
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
    have hmem : (x, a) ∈ (Ix.LeanIngress.sourceAddrs ixe).toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ha
    have hi := List.all_eq_true.mp h9b (x, a) hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact hi.2
  have hRB : PublishedRolesBound t ixeFinal := (publishedRolesBound_iff t ixeFinal).mp h9c
  have hBun : ∀ b, Ix.RoleEvidence.quotientBundle () = .ok b →
      Ix.LeanIngress.bundleDisjointB ixeFinal b = true := by
    intro b hb
    rw [hb] at h
    obtain ⟨h10a, _⟩ := checkStep_bind_ok h
    exact h10a
  exact ⟨hConsts, hSeeds, hOwner, hRefs, hGround, hRecs, hBlobsP, hBlobsC, hHints, hNamed,
    Or.inr ⟨hSA, hFA, hRB, hBun⟩⟩

/-- **Executable-check finalization corollary of `CompileCorrect`:** combines `CompileCorrect.checked`
with `finalizeExtendsCheck t ixe ixeFinal = .ok ()` so that executed checks alone certify a
finalized artifact `ixeFinal` (covering `Ix.RoleBinding.Compile.finalize` additions, `roleBinding`,
and display metadata) with `Published`, `IxonCommutesCovering`, and `MutualBlockAligned`. -/
theorem CompileCorrect.finalizedChecked (h : CompileCorrect.{w}) (V : Type w) [SetTheory V]
    (evidence : RoleClosure.roleEvidenceCheck = true)
    {env : Ix.Environment} {roots : List Ix.Name} {ixe ixeFinal : Ixon.Env}
    {failures : Failures} {t : Ix.Kernel.RoleTable} {envQ : Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : Ix.LeanIngress.checkSourceCollapsedBundledAt ixe t (closure env roots)
      (blocksOf (closure env roots)) = .ok envQ)
    (compiled : compileChecked t env = .ok (ixe, failures))
    (none : ((closure env roots).consts.keys.all fun n => !failures.failed n) = true)
    (hfin : finalizeExtendsCheck t ixe ixeFinal = .ok ()) :
    Published ixeFinal (closure env roots) ∧
      IxonCommutesCovering.{w} ixeFinal (closure env roots) t envQ := by
  have source := sourceAcceptsQ_of_check V (closureCorrect env roots) quotient
  obtain ⟨published, covering, _, _⟩ := h.artifactChecked table source compiled
    ((noFailure_iff failures _).mpr none) (RoleClosure.roleEvidenceChecks_of_check V evidence)
  exact covering.finalized table published (sourceAcceptsQ_consts_good source)
    (finalizeExtendsCheck_sound table hfin)

/-- **Full executable-check finalization corollary of `CompileCorrect`:** returns
`Published`, `IxonCommutesCovering`, and `MutualBlockAligned` for every requested
mutual block `members` on the finalized artifact `ixeFinal`. -/
theorem CompileCorrect.finalizedCheckedFull (h : CompileCorrect.{w}) (V : Type w) [SetTheory V]
    (evidence : RoleClosure.roleEvidenceCheck = true)
    {env : Ix.Environment} {roots : List Ix.Name} {ixe ixeFinal : Ixon.Env}
    {failures : Failures} {t : Ix.Kernel.RoleTable} {envQ : Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : Ix.LeanIngress.checkSourceCollapsedBundledAt ixe t (closure env roots)
      (blocksOf (closure env roots)) = .ok envQ)
    (compiled : compileChecked t env = .ok (ixe, failures))
    (none : ((closure env roots).consts.keys.all fun n => !failures.failed n) = true)
    (hfin : finalizeExtendsCheck t ixe ixeFinal = .ok ()) :
    Published ixeFinal (closure env roots) ∧
      IxonCommutesCovering.{w} ixeFinal (closure env roots) t envQ ∧
      ∀ members : List (Ix.Name × Ix.ConstantInfo),
        ∃ binding, Ix.Kernel.Admission.defaultBinding = .ok binding ∧
          ∃ limits order envA cx,
            IxonAcceptsRef binding limits ixeFinal (Seed ixeFinal (closure env roots)) order envA ∧
            admissionContext binding limits ixeFinal order = some cx ∧
            MutualBlockAligned ixeFinal (closure env roots) t cx envQ envA members := by
  obtain ⟨hpub, hcov⟩ := h.finalizedChecked V evidence table quotient compiled none hfin
  exact ⟨hpub, hcov, fun members => hcov.mutualBlockAligned members⟩

/-! ## Formalized alias-fiber auditing contracts (`R56`)

Anonymous content addressing collapses **alias fibers**: distinct stored Lean constants
`n₁ ≠ n₂` in `sub` with identical compiled content share one published `Address` in
`ixe.named`. These contracts let a relying party audit the exact set of collapsed pairs
(or certify zero alias-fiber collapse when `allowed = []`), with a kernel-checked
executable verifier (`aliasFiberAuditCheck`) and direct corollaries of `CompileCorrect`. -/

/-- Exact structural equality check on `Ix.Name` pairs (never hash-only `Ix.Name` `BEq`). -/
private def pairAllowedB (allowed : List (Ix.Name × Ix.Name)) (n₁ n₂ : Ix.Name) : Bool :=
  allowed.any fun p => decide (p.1 = n₁ ∧ p.2 = n₂) || decide (p.1 = n₂ ∧ p.2 = n₁)

private theorem pairAllowedB_eq_true_iff {allowed : List (Ix.Name × Ix.Name)} {n₁ n₂ : Ix.Name} :
    pairAllowedB allowed n₁ n₂ = true ↔ (n₁, n₂) ∈ allowed ∨ (n₂, n₁) ∈ allowed := by
  unfold pairAllowedB
  simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rintro (h | h)
    · exact ⟨(n₁, n₂), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(n₂, n₁), h, Or.inr ⟨rfl, rfl⟩⟩

private def optAddrEqB : Option Address → Option Address → Bool
  | some a₁, some a₂ => a₁.hash.data == a₂.hash.data
  | _, _ => false

private theorem optAddrEqB_eq_true_iff {o₁ o₂ : Option Address} :
    optAddrEqB o₁ o₂ = true ↔ ∃ a, o₁ = some a ∧ o₂ = some a := by
  cases o₁ with
  | none => simp [optAddrEqB]
  | some a₁ =>
    cases o₂ with
    | none => simp [optAddrEqB]
    | some a₂ =>
      simp only [optAddrEqB, beq_iff_eq]
      constructor
      · intro h
        have hba : a₁.hash = a₂.hash := ByteArray.ext h
        have ha : a₁ = a₂ := by cases a₁; cases a₂; simp_all
        exact ⟨a₁, rfl, congrArg some ha.symm⟩
      · rintro ⟨a, h1, h2⟩
        cases h1; cases h2; rfl

/-- Two distinct stored constants in `sub` belong to the same published alias fiber in `ixe`. -/
def AliasFiberCollapsed (ixe : Ixon.Env) (sub : Ix.Environment) (n₁ n₂ : Ix.Name) : Prop :=
  n₁ ≠ n₂ ∧
  (∃ c₁, (n₁, c₁) ∈ sub.consts.toList) ∧
  (∃ c₂, (n₂, c₂) ∈ sub.consts.toList) ∧
  ∃ a, (ixe.named.get? n₁).map (·.addr) = some a ∧
    (ixe.named.get? n₂).map (·.addr) = some a

/-- Zero distinct stored constants in `sub` collapse onto a shared published `Address` in `ixe`. -/
def NoAliasFiberCollapse (ixe : Ixon.Env) (sub : Ix.Environment) : Prop :=
  ∀ n₁ n₂, ¬ AliasFiberCollapsed ixe sub n₁ n₂

/-- **Exact alias-fiber auditing contract:** `allowed` accounts for every collapsed alias-fiber
pair in `(ixe, sub)` (in either order), and contains no stale or vacuous entries. -/
def AliasFiberAuditContract (ixe : Ixon.Env) (sub : Ix.Environment)
    (allowed : List (Ix.Name × Ix.Name)) : Prop :=
  (∀ n₁ n₂, AliasFiberCollapsed ixe sub n₁ n₂ →
    (n₁, n₂) ∈ allowed ∨ (n₂, n₁) ∈ allowed) ∧
  (∀ p ∈ allowed, AliasFiberCollapsed ixe sub p.1 p.2)

/-- Deterministic, executable, kernel-checked verifier for `AliasFiberAuditContract`.
Uses exact structural equality on `Ix.Name` (`decide (n₁ = n₂)`), never hash-only `==`. -/
def aliasFiberAuditCheck (ixe : Ixon.Env) (sub : Ix.Environment)
    (allowed : List (Ix.Name × Ix.Name)) : Except String Unit := do
  let entries := sub.consts.toList
  checkStep (entries.all fun p₁ =>
      entries.all fun p₂ =>
        decide (p₁.1 = p₂.1) ||
        !optAddrEqB ((ixe.named.get? p₁.1).map (·.addr)) ((ixe.named.get? p₂.1).map (·.addr)) ||
        pairAllowedB allowed p₁.1 p₂.1)
    "alias-fiber audit: unrecorded alias-fiber collapse in compiled artifact"
  checkStep (allowed.all fun p =>
      !decide (p.1 = p.2) &&
      entries.any (fun e => decide (e.1 = p.1)) &&
      entries.any (fun e => decide (e.1 = p.2)) &&
      optAddrEqB ((ixe.named.get? p.1).map (·.addr)) ((ixe.named.get? p.2).map (·.addr)))
    "alias-fiber audit: audit entry does not witness an active alias-fiber collapse"

/-- **Soundness of `aliasFiberAuditCheck`:** acceptance establishes `AliasFiberAuditContract`. -/
theorem aliasFiberAuditCheck_sound {ixe : Ixon.Env} {sub : Ix.Environment}
    {allowed : List (Ix.Name × Ix.Name)}
    (hok : aliasFiberAuditCheck ixe sub allowed = .ok ()) :
    AliasFiberAuditContract ixe sub allowed := by
  unfold aliasFiberAuditCheck at hok
  obtain ⟨hb1, hrest⟩ := checkStep_bind_ok hok
  have hb2 : (allowed.all fun p =>
      !decide (p.1 = p.2) &&
      sub.consts.toList.any (fun e => decide (e.1 = p.1)) &&
      sub.consts.toList.any (fun e => decide (e.1 = p.2)) &&
      optAddrEqB ((ixe.named.get? p.1).map (·.addr)) ((ixe.named.get? p.2).map (·.addr))) = true := by
    unfold checkStep at hrest
    split at hrest
    · assumption
    · cases hrest
  constructor
  · intro n₁ n₂ ⟨hne, ⟨c₁, hm₁⟩, ⟨c₂, hm₂⟩, a, ha₁, ha₂⟩
    have hrow := List.all_eq_true.mp hb1 (n₁, c₁) hm₁
    have hcell := List.all_eq_true.mp hrow (n₂, c₂) hm₂
    have hopt : optAddrEqB ((ixe.named.get? n₁).map (·.addr))
        ((ixe.named.get? n₂).map (·.addr)) = true :=
      optAddrEqB_eq_true_iff.mpr ⟨a, ha₁, ha₂⟩
    simp only [decide_eq_false hne, hopt, Bool.not_true, Bool.false_or] at hcell
    exact pairAllowedB_eq_true_iff.mp hcell
  · intro ⟨n₁, n₂⟩ hmem
    have hrow := List.all_eq_true.mp hb2 (n₁, n₂) hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_true, decide_eq_true_eq] at hrow
    rcases hrow with ⟨⟨⟨hne, ⟨p₁, hp₁, he₁⟩⟩, ⟨p₂, hp₂, he₂⟩⟩, hopt⟩
    subst he₁; subst he₂
    exact ⟨hne, ⟨p₁.2, hp₁⟩, ⟨p₂.2, hp₂⟩, optAddrEqB_eq_true_iff.mp hopt⟩

/-- An empty audited list certifies zero alias-fiber collapse on `sub`. -/
theorem noAliasFiberCollapse_of_auditCheck_nil {ixe : Ixon.Env} {sub : Ix.Environment}
    (hok : aliasFiberAuditCheck ixe sub [] = .ok ()) :
    NoAliasFiberCollapse ixe sub := by
  intro n₁ n₂ hcol
  rcases (aliasFiberAuditCheck_sound hok).1 n₁ n₂ hcol with h | h <;> cases h

/-- Under `IxonCommutesCovering` and `AliasFiberAuditContract`, any two non-inert constants in
`sub` sharing a quotient key are either equal or explicitly audited in `allowed`. -/
theorem IxonCommutesCovering.aliasFiberAudited {ixe : Ixon.Env} {sub : Ix.Environment}
    {t : Ix.Kernel.RoleTable} {envQ : Env .source} {allowed : List (Ix.Name × Ix.Name)}
    (hcov : IxonCommutesCovering.{w} ixe sub t envQ)
    (haudit : AliasFiberAuditContract ixe sub allowed) :
    ∀ n₁ c₁ n₂ c₂,
      (n₁, c₁) ∈ sub.consts.toList → (n₂, c₂) ∈ sub.consts.toList →
      quotientKey ixe t n₁ ≠ Ix.Kernel.sorryAxName →
      (quotientKey ixe t n₁).isCompilerTrust = false →
      quotientKey ixe t n₁ = quotientKey ixe t n₂ →
      n₁ = n₂ ∨ (n₁, n₂) ∈ allowed ∨ (n₂, n₁) ∈ allowed := by
  obtain ⟨_, _, _, _, _, cx, _, _, _, _, hread⟩ := hcov
  intro n₁ c₁ n₂ c₂ hm₁ hm₂ hns hnt hqk
  obtain ⟨k₁, _, hk₁Name, hAddr₁, hSome₁⟩ := hread n₁ c₁ hm₁ hns hnt
  obtain ⟨k₂, _, hk₂Name, hAddr₂, _⟩ := hread n₂ c₂ hm₂ (hqk ▸ hns) (hqk ▸ hnt)
  have hkaEq : keyAddress ixe t k₁.name = keyAddress ixe t k₂.name := by
    rw [hk₁Name, hk₂Name, hqk]
  have hnamedEq : (ixe.named.get? n₁).map (·.addr) = (ixe.named.get? n₂).map (·.addr) :=
    hAddr₁.symm.trans (hkaEq.trans hAddr₂)
  obtain ⟨e, hre⟩ := Option.isSome_iff_exists.mp hSome₁
  have hAddrSome : ∃ a, keyAddress ixe t k₁.name = some a := by
    unfold readingAt at hre
    cases hka : keyAddress ixe t k₁.name with
    | none => simp [hka] at hre
    | some a => exact ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := hAddrSome
  have ha₁ : (ixe.named.get? n₁).map (·.addr) = some a := hAddr₁.symm.trans ha
  have ha₂ : (ixe.named.get? n₂).map (·.addr) = some a := hnamedEq.symm.trans ha₁
  by_cases heq : n₁ = n₂
  · exact Or.inl heq
  · exact Or.inr (haudit.1 n₁ n₂ ⟨heq, ⟨c₁, hm₁⟩, ⟨c₂, hm₂⟩, a, ha₁, ha₂⟩)

/-- **Zero-collapse injectivity corollary:** when `aliasFiberAuditCheck ixe sub [] = .ok ()`,
`quotientKey ixe t` is strictly injective on all non-inert stored constants of `sub`. -/
theorem IxonCommutesCovering.quotientKey_injOn_of_noAliasCollapse
    {ixe : Ixon.Env} {sub : Ix.Environment}
    {t : Ix.Kernel.RoleTable} {envQ : Env .source}
    (hcov : IxonCommutesCovering.{w} ixe sub t envQ)
    (hno : NoAliasFiberCollapse ixe sub) :
    ∀ n₁ c₁ n₂ c₂,
      (n₁, c₁) ∈ sub.consts.toList → (n₂, c₂) ∈ sub.consts.toList →
      quotientKey ixe t n₁ ≠ Ix.Kernel.sorryAxName →
      (quotientKey ixe t n₁).isCompilerTrust = false →
      quotientKey ixe t n₁ = quotientKey ixe t n₂ →
      n₁ = n₂ := by
  have hEmpty : AliasFiberAuditContract ixe sub [] :=
    ⟨fun n₁ n₂ hc => absurd hc (hno n₁ n₂), fun _ hm => by cases hm⟩
  intro n₁ c₁ n₂ c₂ hm₁ hm₂ hns hnt hqk
  rcases hcov.aliasFiberAudited hEmpty n₁ c₁ n₂ c₂ hm₁ hm₂ hns hnt hqk with rfl | h | h
  · rfl
  · cases h
  · cases h

/-- **Executable-check finalized alias-fiber audit corollary of `CompileCorrect`:** combines
`CompileCorrect.finalizedCheckedFull` with `aliasFiberAuditCheck_sound`. -/
theorem CompileCorrect.finalizedAliasFiberAudited (h : CompileCorrect.{w}) (V : Type w) [SetTheory V]
    (evidence : RoleClosure.roleEvidenceCheck = true)
    {env : Ix.Environment} {roots : List Ix.Name} {ixe ixeFinal : Ixon.Env}
    {failures : Failures} {t : Ix.Kernel.RoleTable} {envQ : Env .source}
    {allowed : List (Ix.Name × Ix.Name)}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : Ix.LeanIngress.checkSourceCollapsedBundledAt ixe t (closure env roots)
      (blocksOf (closure env roots)) = .ok envQ)
    (compiled : compileChecked t env = .ok (ixe, failures))
    (none : ((closure env roots).consts.keys.all fun n => !failures.failed n) = true)
    (hfin : finalizeExtendsCheck t ixe ixeFinal = .ok ())
    (haudit : aliasFiberAuditCheck ixeFinal (closure env roots) allowed = .ok ()) :
    Published ixeFinal (closure env roots) ∧
      IxonCommutesCovering.{w} ixeFinal (closure env roots) t envQ ∧
      AliasFiberAuditContract ixeFinal (closure env roots) allowed ∧
      (∀ n₁ c₁ n₂ c₂,
        (n₁, c₁) ∈ (closure env roots).consts.toList →
        (n₂, c₂) ∈ (closure env roots).consts.toList →
        quotientKey ixeFinal t n₁ ≠ Ix.Kernel.sorryAxName →
        (quotientKey ixeFinal t n₁).isCompilerTrust = false →
        quotientKey ixeFinal t n₁ = quotientKey ixeFinal t n₂ →
        n₁ = n₂ ∨ (n₁, n₂) ∈ allowed ∨ (n₂, n₁) ∈ allowed) := by
  obtain ⟨hpub, hcov⟩ := h.finalizedChecked V evidence table quotient compiled none hfin
  have ha := aliasFiberAuditCheck_sound haudit
  exact ⟨hpub, hcov, ha, hcov.aliasFiberAudited ha⟩

end Ix.Cert
