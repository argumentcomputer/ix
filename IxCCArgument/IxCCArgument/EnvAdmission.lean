import Ix.IxVM_A.Consistency.TableValid
import Ix.IxVM.ClaimSeeds
import IxCCCorrect.Tiers

/-!
# IxVM's environment certificate gives `Admits` (`IxCCArgument.EnvAdmission`)

The statements library asks of the committed environment only that IxCK's reader reads it and
that what it read has a model in every set theory (`IxCC.Correct.Admits`, owner-approved). This
module derives that from IxVM's certificate of the source's type checking, with IxCK's checker
nowhere in the argument:

* IxVM's consistency statement, strengthened at its own witness by a property `X`
  (`CircuitComposedWith X`; the frozen `IxVM.Consistency.CircuitComposed` is `X = True`; taken as a
  hypothesis here), at two accepted circuit runs (`IxVMAccepts`): a role-table `binding` claim and a
  `checkEnv` claim whose seeds are the committed environment's claimable constants (`SeedsAre`),
  over a view that holds the committed environment (`ViewHolds`), concludes a BLAKE3 collision with
  the view or a consistent reading (`ConsistentReadOverWith X`) whose claimed environment has a model
  in every set theory;
* the bridge between IxVM's reading and IxCK's (`IxVMReadsIxCC X`) turns that model into one of
  `readEnv`'s environment, or exhibits a collision with the view.

`admits_of_ixvm` (lemma B): the collision, or `Admits`. What `X` must be, and what IxCC must prove
of it, is `plans/BRIDGE-V2.md`'s design.

## The seeds (`SeedsAre`)

An IxVM typing claim names only claimable seeds. IxVM refuses a seed outside Lean's logic or bound
to an inert role (`KernelClaim::assert_claimable`, carried by `IxVM.Consistency.ClaimPhase` as
`¬ OutsideLogicAt E₀ a ∧ ¬ InertAt t a`) and a seed whose walk meets a use of an inert axiom
(`KernelRoles::assert_ref_allowed`), and the claim builders leave all three out
(`IxVM.ClaimHarness.dropUnclaimable`: `Ixon.Env.dropOutsideLogic`, then `inertUsers`, which holds
the inert axioms and every record whose walk edges reach one, transitively). So the seeds of the
whole-environment `checkEnv` claim are not all the environment's records: `readEnv` requires the
record of every role the table binds (`Src.KernelFront.Order.checkBindings`), the four inert axioms
and Lean's two compiler-trust opaques included, and an `ixcc` closure holds `partial` and `unsafe`
definitions. On every committed closure the inert users are the four inert axioms and
`Lean.reduceBool` and `Lean.reduceNat`, whose values use `Lean.trustCompiler`
(`IxCCArgumentTests.NonVacuity`).

The records left out contribute nothing to `readEnv`'s environment:

* a record outside Lean's logic is a tier record (`Ix.Kernel.Admission.partitionTier`: a
  definition of a safety other than safe, an unsafe axiom, a block holding such a definition and
  its definition projections), which `readCore` does not read (it reads the logical part only); or
  it is an unsafe inductive, constructor or recursor, which stays logical and which the reader
  declines, so `readEnv` fails;
* a record that uses an inert axiom is, by `SeedsAre`'s second conjunct (`InertUseSilent`), bound
  to an inert role or one of Lean's two compiler-trust opaque roles **and of the kind phase A
  installs nothing for there** (`SilentKind`): a safe axiom at `sorryAx`, `Lean.trustCompiler`,
  `Lean.ofReduceBool` or `Lean.ofReduceNat`, an opaque definition at `Lean.reduceBool` or
  `Lean.reduceNat`. IxCK's reader reads such a record to one such declaration
  (`IxCCArgument.InertSilent.readRecord_silent`), and phase A's step installs nothing for it
  (`annotDeclStep_silent`: the axioms are matched against their pins, the opaques routed to the
  ordinary step, which checks the header and keeps the environment).

`InertUseSilent` is needed: without it a theorem whose proof uses `sorryAx`, which IxVM's claim
leaves out, is still installed by IxCK's reading (phase A installs a theorem by its statement and
never reads its body), so IxVM's certificate would say nothing of a constant `r.kenv` holds. The
record kind is needed at `sorryAx` (the review of 2026-11-25, second round, section 1.1): phase A
installs a theorem, opaque or definition record at the `sorryAx` role whose type is the role's pin
(`Declaration.anchorMismatch?` declines other kinds only at the five compiler-trust roles). It is
asked at all six roles alike.

The converse does not hold, and need not: a `partial` theorem or opaque (the face of a
`partial def`) is in Lean's logic for IxVM, so a seed, and a tier record for `partitionTier`, so
not read by `readEnv`. IxVM's environment then holds a constant IxCK's reading lacks.

`SeedsAre` is stated over IxVM's view of the environment (`ixonEnvOf`) and the table the
environment's binding admits (`EnvTable`), with IxVM's own predicates (`OutsideLogicAt`) and its
builders' own walk (`inertUsers`). `seedList` computes the same set (`seedsAre_iff_seedList`), so
a test can compare it with a claim builder's seeds.
-/

set_option autoImplicit false

namespace IxCC.Argument

open IxCC.Correct (Claim EnvReading HasModel readEnv Admits)

universe u

/-- IxVM's source-level call records (what the circuit's hashing and loading are stated over). -/
abbrev Calls := List (Aiur.Generic.SourceSemantics.Call IxVM_A.F)

/-! ## The committed environment as IxVM sees it -/

/-- **IxVM's view of an IxCC environment**: its records, its blobs and its role binding, at their
kernel addresses (`Src.KernelFront.recordsOf`, `blobsOf`, `kaddr`), as an Ixon environment of the
root package. Each record is held as its own bytes (`LazyConstant.rawBytes` is the record). -/
def ixonEnvOf (env : IxCC.Ixon.V3.Env) : _root_.Ixon.Env :=
  { consts := (IxCC.Src.KernelFront.recordsOf env).foldl
      (fun m x => m.insert x.1 { buf := x.2, len := x.2.size }) {}
    blobs := (IxCC.Src.KernelFront.blobsOf env).foldl (fun m x => m.insert x.1 x.2) {}
    roleBinding := env.binding.map fun b =>
      { address := IxCC.Src.KernelFront.kaddr b.address, bytes := b.bytes } }

/-- **`t` is the role table `env`'s binding admits**, under the admission hash IxVM's statements
use (`Address.admissionHash`, pure BLAKE3): the binding the IxCC claim names, decoded and well
formed. -/
def EnvTable (env : IxCC.Ixon.V3.Env) (t : Ix.Kernel.RoleTable) : Prop :=
  ∃ b, env.binding = some b ∧
    Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash
      { address := IxCC.Src.KernelFront.kaddr b.address, bytes := b.bytes } = .ok t

/-- An environment's binding admits one table. -/
theorem EnvTable.unique {env : IxCC.Ixon.V3.Env} {t t' : Ix.Kernel.RoleTable}
    (h : EnvTable env t) (h' : EnvTable env t') : t = t' := by
  obtain ⟨b, hb, ht⟩ := h
  obtain ⟨b', hb', ht'⟩ := h'
  rw [hb] at hb'
  cases hb'
  rw [ht] at ht'
  exact Except.ok.inj ht'

/-- **The records of `env` that use an inert axiom**, by IxVM's claim builders' own walk
(`IxVM.ClaimHarness.inertUsers` over `ixonEnvOf env`): the records the table binds to an inert
role (`IxVM.Consistency.InertAt`), and every record whose walk edges (the references it uses as
constants, and a projection's block) reach one, transitively. -/
def inertUsersOf (env : IxCC.Ixon.V3.Env) : Std.HashSet _root_.Address :=
  IxVM.ClaimHarness.inertUsers (ixonEnvOf env)

/-- **A role whose record IxCK's fold installs nothing for**: an inert axiom (`sorryAx`,
`Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`) or one of Lean's compiler-trust
opaques (`Lean.reduceBool`, `Lean.reduceNat`). -/
def silentRole (r : Ix.Kernel.Role) : Bool := r.inert || r.isCompilerTrust

/-- **The record kind phase A installs nothing for at the role `r`**: a safe axiom at an inert
role (`sorryAx` and the three compiler-trust axioms; IxCK's reader makes it an `.axiomDecl`, which
phase A matches against the role's pin and does not install), an opaque definition at a
compiler-trust opaque role (an `.opaqueDecl`, which phase A routes to the ordinary step, which
checks the header and does not install). -/
def SilentKind (r : Ix.Kernel.Role) (c : _root_.Ixon.Constant) : Prop :=
  (r.inert = true ∧ ∃ a, c.info = .axio a ∧ a.isUnsafe = false) ∨
    (r.isCompilerTrustOpaque = true ∧ ∃ d, c.info = .defn d ∧ d.kind = .opaq)

/-- `SilentKind`, computed. -/
def silentKindB (r : Ix.Kernel.Role) (c : _root_.Ixon.Constant) : Bool :=
  match c.info with
  | .axio a => r.inert && !a.isUnsafe
  | .defn d => r.isCompilerTrustOpaque && (match d.kind with | .opaq => true | _ => false)
  | _ => false

theorem silentKind_iff (r : Ix.Kernel.Role) (c : _root_.Ixon.Constant) :
    SilentKind r c ↔ silentKindB r c = true := by
  unfold SilentKind silentKindB
  cases hi : c.info with
  | axio a =>
    cases hu : a.isUnsafe <;> cases hr : r.inert <;> simp
  | defn d =>
    cases hk : d.kind <;> cases hr : r.isCompilerTrustOpaque <;> simp [hk]
  | _ => simp

/-- A silent kind is at a silent role. -/
theorem silentRole_of_silentKind {r : Ix.Kernel.Role} {c : _root_.Ixon.Constant}
    (h : SilentKind r c) : silentRole r = true := by
  rcases h with ⟨hr, -⟩ | ⟨hr, -⟩
  · simp [silentRole, hr]
  · simp [silentRole, Ix.Kernel.Role.isCompilerTrust, hr]

/-- **Every record that uses an inert axiom installs nothing**: the table binds it to a role `r`
at which it has the kind phase A installs nothing for (`SilentKind`; so `r` is a silent role,
`silentRole_of_silentKind`), the record as IxVM's consistency statement decodes it in IxVM's view
(`IxVM.Consistency.recordOf`: IxCK's exact decoder, which agrees with the kernel entry's canonical
decoder wherever that one decodes, `IxCC.Argument.canonical_decode_agrees`). -/
def InertUseSilent (env : IxCC.Ixon.V3.Env) (t : Ix.Kernel.RoleTable) : Prop :=
  ∀ x ∈ (IxCC.Src.KernelFront.recordsOf env).toList.map Prod.fst, x ∈ inertUsersOf env →
    ∃ r c, t.addressOf? r = some x ∧ IxVM.Consistency.recordOf (ixonEnvOf env) x = some c ∧
      SilentKind r c

/-- **The `checkEnv` claim's seeds are the committed environment's claimable records, and the
records left out install nothing**: under the table `t` the environment's binding admits, inert
use is silent (`InertUseSilent`), and the seeds are exactly the addresses of the environment's
records (`Src.KernelFront.recordsOf`) that are in Lean's logic (`IxVM.Consistency.OutsideLogicAt`,
of the record or the block it projects from, in IxVM's view `ixonEnvOf env`) and use no inert axiom
(`inertUsersOf`): `IxVM.ClaimHarness.dropUnclaimable` over all the records. See the module docstring
for what is left out and why. -/
def SeedsAre (env : IxCC.Ixon.V3.Env) (seeds : List _root_.Address) : Prop :=
  ∃ t, EnvTable env t ∧ InertUseSilent env t ∧ ∀ x, x ∈ seeds ↔
    (x ∈ (IxCC.Src.KernelFront.recordsOf env).toList.map Prod.fst ∧
      ¬ IxVM.Consistency.OutsideLogicAt (ixonEnvOf env) x ∧ x ∉ inertUsersOf env)

/-! ### The seed set, computed -/

/-- A definition record is in Lean's logic by the reader's policy exactly when the claim
builders' test says it is. -/
theorem safetyDecline_eq_none_iff (d : _root_.Ixon.Definition) :
    Ix.Kernel.Reader.safetyDecline d = none ↔ d.outsideLogic = false := by
  obtain ⟨kind, safety, _, _, _⟩ := d
  unfold Ix.Kernel.Reader.safetyDecline Ix.Kernel.Reader.safetyDeclineOf
    _root_.Ixon.Definition.outsideLogic
  cases kind <;> cases safety <;> simp <;> rfl

/-- A block member is in Lean's logic exactly when the claim builders' test says it is. -/
theorem inLogicMut_iff (m : _root_.Ixon.MutConst) :
    IxVM.Consistency.InLogicMut m ↔ m.outsideLogic = false := by
  cases m with
  | defn d => exact safetyDecline_eq_none_iff d
  | indc i =>
    simp only [IxVM.Consistency.InLogicMut, _root_.Ixon.MutConst.outsideLogic, Bool.or_eq_false_iff,
      Array.any_eq_false]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun j hj => by simpa using h2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hj))⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun c hc => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hc)
      simpa using h2 j hj
  | recr r => simp [IxVM.Consistency.InLogicMut, _root_.Ixon.MutConst.outsideLogic]

/-- A record is in Lean's logic (`IxVM.Consistency.InLogic`) exactly when the claim builders' test
(`Ixon.Constant.outsideLogic`) says it is. -/
theorem inLogic_iff (c : _root_.Ixon.Constant) :
    IxVM.Consistency.InLogic c ↔ c.outsideLogic = false := by
  obtain ⟨info, _, _, _, _⟩ := c
  cases info with
  | defn d => exact safetyDecline_eq_none_iff d
  | recr r => simp [IxVM.Consistency.InLogic, _root_.Ixon.Constant.outsideLogic]
  | axio a => simp [IxVM.Consistency.InLogic, _root_.Ixon.Constant.outsideLogic]
  | muts ms =>
    simp only [IxVM.Consistency.InLogic, _root_.Ixon.Constant.outsideLogic, Array.any_eq_false]
    constructor
    · intro h j hj
      have := (inLogicMut_iff _).mp (h _ (Array.mem_toList_iff.mpr (Array.getElem_mem hj)))
      simpa using this
    · intro h m hm
      obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hm)
      exact (inLogicMut_iff _).mpr (by simpa using h j hj)
  | _ => simp [IxVM.Consistency.InLogic, _root_.Ixon.Constant.outsideLogic]

/-- The block a projection record names is the same under the two names for it. -/
theorem ownerAt_eq_ownerOf (a : _root_.Address) (c : _root_.Ixon.Constant) :
    c.ownerAt a = Ix.Cert.ownerOf a c := by
  obtain ⟨info, _, _, _, _⟩ := c
  cases info <;> rfl

/-- **IxVM's outside-logic predicate is the claim builders' test** (`Ixon.Env.outsideLogicAt`). -/
theorem outsideLogicAt_iff (E : _root_.Ixon.Env) (a : _root_.Address) :
    IxVM.Consistency.OutsideLogicAt E a ↔ E.outsideLogicAt a = true := by
  unfold IxVM.Consistency.OutsideLogicAt _root_.Ixon.Env.outsideLogicAt
  have hrec : ∀ x, Ix.Cert.recordAt E x = E.getConst? x := fun _ => rfl
  simp only [hrec]
  cases hc : E.getConst? a with
  | none => simp
  | some c =>
    simp only [Option.some.injEq, exists_eq_left', Bool.or_eq_true, ownerAt_eq_ownerOf]
    cases ho : E.getConst? (Ix.Cert.ownerOf a c) with
    | none => simp [inLogic_iff]
    | some cb => simp [inLogic_iff]

/-- The six silent roles (`silentRole`). -/
def silentRoles : List Ix.Kernel.Role :=
  [.sorryAx, .trustCompiler, .ofReduceBool, .ofReduceNat, .reduceBool, .reduceNat]

theorem mem_silentRoles {r : Ix.Kernel.Role} : r ∈ silentRoles ↔ silentRole r = true := by
  constructor
  · intro h
    simp only [silentRoles, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro h
    cases r <;> first | exact absurd h (by decide) | simp [silentRoles]

/-- Whether the table binds `r` to `x` and `x`'s record, in IxVM's view, has the silent kind at
`r`. -/
def silentAtB (env : IxCC.Ixon.V3.Env) (t : Ix.Kernel.RoleTable) (x : _root_.Address)
    (r : Ix.Kernel.Role) : Bool :=
  t.addressOf? r == some x &&
    match IxVM.Consistency.recordOf (ixonEnvOf env) x with
    | some c => silentKindB r c
    | none => false

theorem silentAtB_iff {env : IxCC.Ixon.V3.Env} {t : Ix.Kernel.RoleTable} {x : _root_.Address}
    {r : Ix.Kernel.Role} :
    silentAtB env t x r = true ↔
      ∃ c, t.addressOf? r = some x ∧ IxVM.Consistency.recordOf (ixonEnvOf env) x = some c ∧
        SilentKind r c := by
  unfold silentAtB
  cases hg : IxVM.Consistency.recordOf (ixonEnvOf env) x with
  | none => simp
  | some c =>
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨ha, hk⟩
      exact ⟨c, ha, rfl, (silentKind_iff r c).mpr hk⟩
    · rintro ⟨c', ha, hc, hk⟩
      cases hc
      exact ⟨ha, (silentKind_iff r c).mp hk⟩

/-- **`InertUseSilent`, computed**. -/
def inertUseSilentB (env : IxCC.Ixon.V3.Env) (t : Ix.Kernel.RoleTable) : Bool :=
  ((IxCC.Src.KernelFront.recordsOf env).toList.map Prod.fst).all fun x =>
    !(inertUsersOf env).contains x || silentRoles.any (silentAtB env t x)

theorem inertUseSilent_iff (env : IxCC.Ixon.V3.Env) (t : Ix.Kernel.RoleTable) :
    InertUseSilent env t ↔ inertUseSilentB env t = true := by
  unfold InertUseSilent inertUseSilentB
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    Std.HashSet.mem_iff_contains]
  constructor
  · intro h x hx
    by_cases hc : (inertUsersOf env).contains x = true
    · obtain ⟨r, c, ha, hg, hk⟩ := h x hx hc
      exact Or.inr ⟨r, mem_silentRoles.mpr (silentRole_of_silentKind hk),
        silentAtB_iff.mpr ⟨c, ha, hg, hk⟩⟩
    · exact Or.inl (by simpa using hc)
  · intro h x hx hc
    rcases h x hx with h1 | ⟨r, -, hs⟩
    · rw [hc] at h1; cases h1
    · obtain ⟨c, ha, hg, hk⟩ := silentAtB_iff.mp hs
      exact ⟨r, c, ha, hg, hk⟩

/-- **The seed set, computed**: `env`'s record addresses, in Lean's logic by the claim builders'
test (`Ixon.Env.outsideLogicAt`), using no inert axiom (`inertUsersOf`). -/
def seedList (env : IxCC.Ixon.V3.Env) : List _root_.Address :=
  ((IxCC.Src.KernelFront.recordsOf env).toList.map Prod.fst).filter fun x =>
    !(ixonEnvOf env).outsideLogicAt x && !(inertUsersOf env).contains x

/-- **`SeedsAre` is a computation**: at the table the binding admits, inert use is silent
(`inertUseSilentB`) and the seeds are `seedList`'s addresses. -/
theorem seedsAre_iff_seedList {env : IxCC.Ixon.V3.Env} {t : Ix.Kernel.RoleTable}
    (ht : EnvTable env t) (seeds : List _root_.Address) :
    SeedsAre env seeds ↔ inertUseSilentB env t = true ∧ ∀ x, x ∈ seeds ↔ x ∈ seedList env := by
  have key : ∀ x, x ∈ seedList env ↔
      (x ∈ (IxCC.Src.KernelFront.recordsOf env).toList.map Prod.fst ∧
        ¬ IxVM.Consistency.OutsideLogicAt (ixonEnvOf env) x ∧ x ∉ inertUsersOf env) := by
    intro x
    simp only [seedList, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      outsideLogicAt_iff, Bool.not_eq_true, Std.HashSet.mem_iff_contains]
  constructor
  · rintro ⟨t', ht', hs, h⟩
    obtain rfl := ht.unique ht'
    exact ⟨(inertUseSilent_iff env t).mp hs, fun x => (h x).trans (key x).symm⟩
  · rintro ⟨hs, h⟩
    exact ⟨t, ht, (inertUseSilent_iff env t).mpr hs, fun x => (h x).trans (key x)⟩

/-! ## The view: what ties IxVM's hashed bytes to the committed environment

IxVM's statements are about the bytes its runs hashed (`LoadedBy`, `Hashed`), not about any
environment in hand; its collision alternative is relative to a view `V` (`View.HashedCollision`).
`TableValid.lean`'s module docstring: a consumer who wants the conclusion to be about a record, blob
or table it holds puts it in the view under its own hash. `ViewHolds V env` says the view holds
the committed environment's records, blobs and role binding at their kernel addresses. Then a run
that hashed other bytes at one of those addresses hashed a collision with the view
(`loaded_record_agrees`, `loaded_blob_agrees`, `table_agrees`), so without a collision the records
`ConsistentReadOver` reads (`storeOver E₀ R`) are `env`'s wherever `env` has one, and the table
IxVM admitted is the one `env`'s binding admits. -/

/-- **The view holds the committed environment**: every record and blob of `env`, at its kernel
address, and its role binding, under the binding's address (`View.Preimage`). The view
`{ env := ixonEnvOf env, trees }` holds it (checked on the corpus by `IxCCArgumentTests`). -/
def ViewHolds (V : IxVM.Refinement.View) (env : IxCC.Ixon.V3.Env) : Prop :=
  (∀ x ∈ (IxCC.Src.KernelFront.recordsOf env).toList, V.Preimage x.1 x.2) ∧
  (∀ x ∈ IxCC.Src.KernelFront.blobsOf env, V.Preimage x.1 x.2) ∧
  ∀ b, env.binding = some b → V.Preimage (IxCC.Src.KernelFront.kaddr b.address) b.bytes

/-- A byte string a run hashed at an address where the view holds other bytes is a collision
with the view. -/
theorem hashedCollision_of_preimage {V : IxVM.Refinement.View} {calls : Calls}
    {x : _root_.Address} {held bytes : ByteArray} (hheld : V.Preimage x held)
    (hh : IxVM.Refinement.Hashed calls bytes) (hx : _root_.Address.blake3Pure bytes = x)
    (hne : bytes ≠ held) : V.HashedCollision [] calls :=
  Or.inl ⟨x, held, bytes, Or.inl hheld, hh, hne, hx⟩

/-- **The records a run loaded are `env`'s**, at every address where `env` has a record, unless
the run hashed a collision with the view. -/
theorem loaded_record_agrees {V : IxVM.Refinement.View} {env : IxCC.Ixon.V3.Env} {calls : Calls}
    {E : _root_.Ixon.Env} (hV : ViewHolds V env) (hL : IxVM.Consistency.LoadedBy calls E)
    (hno : ¬ V.HashedCollision [] calls) :
    ∀ x ∈ (IxCC.Src.KernelFront.recordsOf env).toList, ∀ lc, E.consts.get? x.1 = some lc →
      lc.rawBytes = x.2 := by
  intro x hx lc hlc
  obtain ⟨hh, hb⟩ := hL.1 x.1 lc hlc
  by_contra hne
  exact hno (hashedCollision_of_preimage (hV.1 x hx) hh hb hne)

/-- **The blobs a run loaded are `env`'s**, at every address where `env` has a blob, unless the
run hashed a collision with the view. -/
theorem loaded_blob_agrees {V : IxVM.Refinement.View} {env : IxCC.Ixon.V3.Env} {calls : Calls}
    {E : _root_.Ixon.Env} (hV : ViewHolds V env) (hL : IxVM.Consistency.LoadedBy calls E)
    (hno : ¬ V.HashedCollision [] calls) :
    ∀ x ∈ IxCC.Src.KernelFront.blobsOf env, ∀ bytes, E.blobs.get? x.1 = some bytes →
      bytes = x.2 := by
  intro x hx bytes hbytes
  obtain ⟨hh, hb⟩ := hL.2 x.1 bytes hbytes
  by_contra hne
  exact hno (hashedCollision_of_preimage (hV.2.1 x hx) hh hb hne)

/-- **The table a run admitted at `env`'s binding address is the one `env`'s binding admits**: the
run hashed `env`'s binding bytes, unless it hashed a collision with the view. -/
theorem table_agrees {V : IxVM.Refinement.View} {env : IxCC.Ixon.V3.Env} {calls : Calls}
    (hV : ViewHolds V env) {b : IxCC.Ixon.V3.Binding} (hb : env.binding = some b)
    {tb : ByteArray} (hh : IxVM.Refinement.Hashed calls tb) {t : Ix.Kernel.RoleTable}
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash
      { address := IxCC.Src.KernelFront.kaddr b.address, bytes := tb } = .ok t)
    (hno : ¬ V.HashedCollision [] calls) : tb = b.bytes ∧ EnvTable env t := by
  have hauth := ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ _).mp hadm).authentic
  have htb : tb = b.bytes := by
    by_contra hne
    exact hno (hashedCollision_of_preimage (hV.2.2 b hb) hh hauth hne)
  subst htb
  exact ⟨rfl, b, hb, hadm⟩

/-! ## What IxVM exports: `ConsistentReadOver`, strengthened at its own witness

`ConsistentReadOver` is existential in its witnesses: some records `E₀` the typing run loaded and
some environment `env` whose claimed part has a model. The bridge cannot be a statement about every
`env` that satisfies `ConsistentReadOver`'s other conjuncts: those constrain `env` only up to
`StoredAs`/`Annotates`, which leave binder data, install-computed rule bits, capability records,
hints, projection tables and `.aux` constants free, so some such `env` disagrees with IxCK's reading
and a universal statement over them is false. What IxVM must supply is therefore a property `X` of
*its* witness, inside the existential: `ConsistentReadOverWith X`. The frozen statement is the case
`X = True` (`circuitComposedWith_true`, `CircuitComposedWith.forget`), and the export IxVM is asked
for is `CircuitComposedWith X` at one fixed `X` (`plans/BRIDGE-V2.md`). The bridge
(`IxVMReadsIxCC X`) is universal over witnesses that satisfy `X`, which is sound exactly when `X`
pins down what IxCK's reading needs. -/

/-- A property of `ConsistentReadOver`'s witnesses: of the run's calls, the table, the binding run's
store, the table's witness environment and the seeds (`ConsistentReadOver`'s parameters), and of
the witnesses: the records `E₀` the typing run loaded and IxVM's environment. -/
abbrev WitnessProp : Type :=
  Calls → Ix.Kernel.RoleTable → _root_.Ixon.Env → Ix.Kernel.Env .anon → List _root_.Address →
    _root_.Ixon.Env → Ix.Kernel.Env .anon → Prop

/-- **`ConsistentReadOver` at given witnesses** `E₀` and `env`: its six conjuncts, the model
included. `ConsistentReadOver` is `∃ E₀ env, ConsistentReadOverAt … E₀ env`
(`consistentReadOver_iff`). -/
def ConsistentReadOverAt.{v} (calls : Calls) (t : Ix.Kernel.RoleTable) (R : _root_.Ixon.Env)
    (envT : Ix.Kernel.Env .anon) (seeds : List _root_.Address) (E₀ : _root_.Ixon.Env)
    (env : Ix.Kernel.Env .anon) : Prop :=
  IxVM.Consistency.LoadedBy calls E₀ ∧
    (env.consts.map (·.name)).Nodup ∧
    (∀ ci ∈ envT.consts, ci ∈ env.consts) ∧
    (∀ ci ∈ (IxVM.Consistency.claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ IxVM.Consistency.PinnedBasis ci ∨
        ∃ a, IxVM.Consistency.KeptIn t (IxVM.Consistency.storeOver E₀ R)
          (IxVM.Consistency.blobOver E₀ R) a ci) ∧
    (∀ a ∈ seeds, ∀ a', IxVM.Consistency.SeedConstant E₀ a a' →
      ∃ ci, env.find? (IxVM.Consistency.keyOf t a') = some ci ∧
        (IxVM.Consistency.PinnedBasis ci ∨
          IxVM.Consistency.KeptIn t (IxVM.Consistency.storeOver E₀ R)
            (IxVM.Consistency.blobOver E₀ R) a' ci)) ∧
    ∀ (W : Type v) [Ix.Kernel.SetTheory W],
      Nonempty (Ix.Kernel.Model W (IxVM.Consistency.claimedEnv env))

theorem consistentReadOver_iff.{v} {calls : Calls} {t : Ix.Kernel.RoleTable} {R : _root_.Ixon.Env}
    {envT : Ix.Kernel.Env .anon} {seeds : List _root_.Address} :
    IxVM.Consistency.ConsistentReadOver.{v} calls t R envT seeds ↔
      ∃ E₀ env, ConsistentReadOverAt.{v} calls t R envT seeds E₀ env :=
  Iff.rfl

/-- **`ConsistentReadOver`, with `X` of its own witnesses.** -/
def ConsistentReadOverWith.{v} (X : WitnessProp) (calls : Calls) (t : Ix.Kernel.RoleTable)
    (R : _root_.Ixon.Env) (envT : Ix.Kernel.Env .anon) (seeds : List _root_.Address) : Prop :=
  ∃ E₀ env, ConsistentReadOverAt.{v} calls t R envT seeds E₀ env ∧ X calls t R envT seeds E₀ env

theorem ConsistentReadOverWith.forget.{v} {X : WitnessProp} {calls : Calls}
    {t : Ix.Kernel.RoleTable} {R : _root_.Ixon.Env} {envT : Ix.Kernel.Env .anon}
    {seeds : List _root_.Address} (h : ConsistentReadOverWith.{v} X calls t R envT seeds) :
    IxVM.Consistency.ConsistentReadOver.{v} calls t R envT seeds :=
  let ⟨E₀, env, hat, _⟩ := h
  ⟨E₀, env, hat⟩

theorem consistentReadOverWith_true.{v} {calls : Calls} {t : Ix.Kernel.RoleTable}
    {R : _root_.Ixon.Env} {envT : Ix.Kernel.Env .anon} {seeds : List _root_.Address}
    (h : IxVM.Consistency.ConsistentReadOver.{v} calls t R envT seeds) :
    ConsistentReadOverWith.{v} (fun _ _ _ _ _ _ _ => True) calls t R envT seeds :=
  let ⟨E₀, env, hat⟩ := h
  ⟨E₀, env, hat, trivial⟩

/-- **`IxVM.Consistency.ComposedSpec` with `ConsistentReadOverWith X` for `ConsistentReadOver`**:
everything else verbatim (its conclusion written with `IxVM.Consistency.ComposedWith`, which is
`ComposedSpec`'s by definition). -/
def ComposedSpecWith.{v} (X : WitnessProp) (callsA callsB : Calls)
    (dA dB : IxVM.Refinement.Digest) : Prop :=
  ∀ (bytesB : ByteArray) (spec a : _root_.Address), Ix.Claim.de bytesB = .ok (.binding spec a) →
    IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesB) = dB →
    ∀ (bytesA : ByteArray) (cA : Ix.Claim), Ix.Claim.de bytesA = .ok cA →
      IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesA) = dA →
      IxVM.Consistency.InScopeTyping cA →
      ∀ ctx, cA.context? = some ctx → ctx.binding = a →
        ∀ (V : IxVM.Refinement.View) (seeds : List _root_.Address),
          IxVM.Consistency.ClaimSeeds cA V seeds →
          V.HashedCollision (bytesA :: bytesB :: IxVM.Consistency.committedFootprint)
              (callsA ++ callsB) ∨
            IxVM.Consistency.ComposedWith.{v}
              (fun t R envT => ConsistentReadOverWith.{v} X callsA t R envT seeds) callsB a

/-- **The export asked of IxVM, at a property `X`**: `IxVM.Consistency.CircuitComposed` with
`ComposedSpecWith X` for `ComposedSpec`. -/
def CircuitComposedWith.{v} (X : WitnessProp) : Prop :=
  IxVM.Refinement.CircuitSound fun callsB dB =>
    IxVM.Refinement.CircuitSound fun callsA dA => ComposedSpecWith.{v} X callsA callsB dA dB

/-- **The frozen statement is the export at `X = True`.** -/
theorem circuitComposedWith_true (h : IxVM.Consistency.CircuitComposed.{u}) :
    CircuitComposedWith.{u} (fun _ _ _ _ _ _ _ => True) := by
  refine IxVM.Consistency.circuitSound_mono ?_ h
  intro callsB dB hb
  refine IxVM.Consistency.circuitSound_mono ?_ hb
  intro callsA dA hs bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hseeds
  exact (IxVM.Consistency.ComposedSpec.apply hs deB dgB deA dgA hsc hctx hba hseeds).imp id
    (IxVM.Consistency.ComposedWith.imp fun _ _ _ hc => consistentReadOverWith_true hc)

/-- **The export at any `X` gives the frozen statement.** -/
theorem CircuitComposedWith.forget {X : WitnessProp} (h : CircuitComposedWith.{u} X) :
    IxVM.Consistency.CircuitComposed.{u} := by
  refine IxVM.Consistency.circuitSound_mono ?_ h
  intro callsB dB hb
  refine IxVM.Consistency.circuitSound_mono ?_ hb
  intro callsA dA hs bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hseeds
  rcases hs bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hseeds with
    hcol | ⟨tb, t, R, envT, h1, h2, h3, h4, h5, hw⟩
  · exact .inl hcol
  · exact .inr ⟨tb, t, R, envT, h1, h2, h3, h4, h5, hw.forget⟩

/-- **The export is monotone in `X`.** -/
theorem CircuitComposedWith.mono {X Y : WitnessProp}
    (hXY : ∀ calls t R envT seeds E₀ env, X calls t R envT seeds E₀ env →
      Y calls t R envT seeds E₀ env)
    (h : CircuitComposedWith.{u} X) : CircuitComposedWith.{u} Y := by
  refine IxVM.Consistency.circuitSound_mono ?_ h
  intro callsB dB hb
  refine IxVM.Consistency.circuitSound_mono ?_ hb
  intro callsA dA hs bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hseeds
  rcases hs bytesB spec a deB dgB bytesA cA deA dgA hsc ctx hctx hba V seeds hseeds with
    hcol | ⟨tb, t, R, envT, h1, h2, h3, h4, h5, E₀, env, hat, hx⟩
  · exact .inl hcol
  · exact .inr ⟨tb, t, R, envT, h1, h2, h3, h4, h5, E₀, env, hat, hXY _ _ _ _ _ _ _ hx⟩

/-! ## IxVM's acceptance -/

/-- **IxVM's deployed circuit accepted a claim with digest `d`**: every property the circuit is
sound for (`IxVM.Refinement.CircuitSound`) holds of a source run at `d`. An accepting run of the
circuit at `d` gives it (`ixvmAccepts_of_run`). -/
def IxVMAccepts (d : IxVM.Refinement.Digest) : Prop :=
  ∀ P : Calls → IxVM.Refinement.Digest → Prop, IxVM.Refinement.CircuitSound P → ∃ calls, P calls d

/-- **An accepting run of the deployed circuit at `d`** (the antecedent of
`IxVM.Refinement.CircuitSound`, which `Ix/IxVM/Refinement/Audit.lean` freezes) gives
`IxVMAccepts d`. -/
theorem ixvmAccepts_of_run {id : String → Except String Nat}
    {specialized : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]}
    (compiled : Aiur.Optimized.GenericArtifact specialized)
    (physical : Aiur.Optimized.Physical.Prepared compiled.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (hdepth : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg)
    (hbits : cfg.bits ≤ 24)
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (hplan : plan.WellFormedActivation) {rom : Aiur.WidthROM IxVM_A.F} (hrom : rom.Valid)
    (hromLen : rom.entries.length ≤ 2 ^ 39) (d : IxVM.Refinement.Digest)
    {wires : List (Aiur.WireValue IxVM_A.F)} {output : Aiur.WireValue IxVM_A.F}
    {result : Aiur.Value IxVM_A.F}
    (hsigned : Aiur.Circuit.Erasure.Signed compiled.system
      { channel := IxVM.Refinement.verifyClaim, args := wires, result := output })
    {root : Aiur.Circuit.Message IxVM_A.F}
    (herase : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.system
      { channel := IxVM.Refinement.verifyClaim, args := wires, result := output })
    (hnames : root.channel ∉ cfg.names) {rows : List (Aiur.Circuit.WeightedRow IxVM_A.F)}
    (hrows : rows.length ≤ 2 ^ 39)
    (hmemo : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok ())
    (hdec : Aiur.DecodesValues specialized.program.enums wires
      (Aiur.entryValues [IxVM.Refinement.digestValue d]))
    (hout : Aiur.WireValue.decode specialized.program.enums output = some result) :
    IxVMAccepts d := fun P hP => by
  obtain ⟨_, _, calls, -, -, hp⟩ := hP compiled physical hdepth hbits plan hplan hrom hromLen d
    hsigned herase hnames hrows hmemo hdec hout
  exact ⟨calls, hp⟩

/-- **The bridge obligation, at the property `X` IxVM exports** (IxCC's to prove, once `X` is
fixed): IxVM's consistent reading of the committed environment's records, at a witness with `X`,
gives a model, in every set theory, of IxCK's reading of them, unless the runs hashed a collision
with the view. Its premises are everything lemma B has: the IxCC claim's environment decoded and
read by `readEnv`, its role table the IxVM binding claim's address, the `checkEnv` claim's seeds its
claimable records, a view holding the environment; the binding claim's table admitted and bound,
its records loaded; IxVM's table shape and consistent reading with `X`. It is universal over
witnesses with `X` only. At `X = True` it asks that every witness `StoredAs` allows, whatever its
binder data, rule bits, capabilities and tables, transport to IxCK's reading, which nothing
supports (the review of 2026-11-25, section 1.3); `plans/BRIDGE-V2.md` proposes the `X` and the
transport (`Restricts`, `hasModel_of_restricts` in `IxCCArgument.ReadingBridge` are its special
case with literal equality). -/
def IxVMReadsIxCC.{v} (X : WitnessProp) : Prop :=
  ∀ (claim : Claim) (envBytes : ByteArray) (env : IxCC.Ixon.V3.Env) (r : EnvReading)
    (V : IxVM.Refinement.View) (callsA callsB : Calls) (tb : ByteArray) (a : _root_.Address)
    (t : Ix.Kernel.RoleTable) (R : _root_.Ixon.Env) (envT : Ix.Kernel.Env .anon)
    (seeds : List _root_.Address),
    IxCC.Recheck.decodeEnvAt envBytes claim.kernelLimits = .ok env → env.root = claim.env →
    env.bindingAddress = some claim.roleTable → readEnv env claim.kernelLimits = .ok r →
    IxCC.Src.KernelFront.kaddr claim.roleTable = a → SeedsAre env seeds → ViewHolds V env →
    IxVM.Refinement.Hashed callsB tb →
    Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash { address := a, bytes := tb } =
      .ok t →
    IxVM.Consistency.AllBound t → IxVM.Consistency.LoadedBy callsB R →
    IxVM.Consistency.TableShape.{v} t (fun _ => True) R envT →
    ConsistentReadOverWith.{v} X callsA t R envT seeds →
    V.HashedCollision [] (callsA ++ callsB) ∨ HasModel.{v} r.kenv

/-- **Lemma B: IxVM's certificate of the source's type checking gives `Admits`, or a BLAKE3
collision among the hashed bytes.** Hypotheses: IxVM's consistency statement at a property `X` of
its witness (`CircuitComposedWith X`, the export asked of the IxVM workstream; the frozen
`CircuitComposed` is `X = True`) and the bridge at `X` (`IxVMReadsIxCC X`); two accepted
circuit runs, of a role-table `binding` claim (`bytesB`, binding address `a`) and of an in-scope
`checkEnv` claim under that binding (`bytesA`) whose seeds are the committed environment's
claimable records, over a view that holds the committed environment; and the IxCC claim's side:
the bytes decode to `env` with the claim's root and role table (`a`), `readEnv` reads `r`, which
keys the target. The collision is relative to the view, so it is a collision with the committed
environment's bytes, the claims' bytes or the committed images (`admits_of_ixvm_selfHashed`). -/
theorem admits_of_ixvm {X : WitnessProp} (hC : CircuitComposedWith.{u} X)
    (hBr : IxVMReadsIxCC.{u} X)
    {dA dB : IxVM.Refinement.Digest} (hA : IxVMAccepts dA) (hB : IxVMAccepts dB)
    {bytesB : ByteArray} {spec a : _root_.Address}
    (hbB : Ix.Claim.de bytesB = .ok (Ix.Claim.binding spec a))
    (hdB : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesB) = dB)
    {bytesA : ByteArray} {cA : Ix.Claim} (hbA : Ix.Claim.de bytesA = .ok cA)
    (hdA : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesA) = dA)
    (hscope : IxVM.Consistency.InScopeTyping cA) {ctx : Ix.ClaimContext}
    (hctx : cA.context? = some ctx) (hab : ctx.binding = a)
    {V : IxVM.Refinement.View} {seeds : List _root_.Address}
    (hseeds : IxVM.Consistency.ClaimSeeds cA V seeds)
    {claim : Claim} {envBytes : ByteArray} {env : IxCC.Ixon.V3.Env} {r : EnvReading}
    (hdec : IxCC.Recheck.decodeEnvAt envBytes claim.kernelLimits = .ok env) (hroot : env.root = claim.env)
    (hbind : env.bindingAddress = some claim.roleTable)
    (hread : readEnv env claim.kernelLimits = .ok r) (hkey : r.keyAt claim.target ≠ none)
    (htable : IxCC.Src.KernelFront.kaddr claim.roleTable = a) (hsd : SeedsAre env seeds)
    (hV : ViewHolds V env) :
    (∃ callsA callsB : Calls,
        V.HashedCollision (bytesA :: bytesB :: IxVM.Consistency.committedFootprint)
          (callsA ++ callsB)) ∨
      Admits.{u} claim envBytes r := by
  obtain ⟨callsB, hB'⟩ := hB _ hC
  obtain ⟨callsA, hspec⟩ := hA _ hB'
  rcases hspec bytesB spec a hbB hdB bytesA cA hbA hdA hscope ctx hctx hab V seeds hseeds with
    hcol | ⟨tb, t, R, envT, hh, hadm, hall, hload, hshape, hcro⟩
  · exact .inl ⟨callsA, callsB, hcol⟩
  · rcases hBr claim envBytes env r V callsA callsB tb a t R envT seeds hdec hroot hbind hread
      htable hsd hV hh hadm hall hload hshape hcro with hcol | hM
    · exact .inl ⟨callsA, callsB, IxVM.Consistency.hashedCollision_mono
        (fun _ hx => absurd hx List.not_mem_nil) (fun _ hc => hc) hcol⟩
    · exact .inr ⟨env, hdec, hroot, hbind, hread, hM, hkey⟩

/-- **Lemma B over a view stored under its own hashes** (`IxVM.Consistency.SelfHashed`, which
`{ env := ixonEnvOf env, trees }` is): the collision is a genuine BLAKE3 collision
(`IxVM.Consistency.GenuineCollision`) between a byte string a run hashed, or a projection image of
a block it hashed, and one in hand (a record, blob or the binding of the committed environment, a
tree image, one of the two claims' byte strings or the committed images, or one a run hashed), or a
preimage of the zero address. -/
theorem admits_of_ixvm_selfHashed {X : WitnessProp} (hC : CircuitComposedWith.{u} X)
    (hBr : IxVMReadsIxCC.{u} X)
    {dA dB : IxVM.Refinement.Digest} (hA : IxVMAccepts dA) (hB : IxVMAccepts dB)
    {bytesB : ByteArray} {spec a : _root_.Address}
    (hbB : Ix.Claim.de bytesB = .ok (Ix.Claim.binding spec a))
    (hdB : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesB) = dB)
    {bytesA : ByteArray} {cA : Ix.Claim} (hbA : Ix.Claim.de bytesA = .ok cA)
    (hdA : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesA) = dA)
    (hscope : IxVM.Consistency.InScopeTyping cA) {ctx : Ix.ClaimContext}
    (hctx : cA.context? = some ctx) (hab : ctx.binding = a)
    {V : IxVM.Refinement.View} {seeds : List _root_.Address}
    (hseeds : IxVM.Consistency.ClaimSeeds cA V seeds)
    {claim : Claim} {envBytes : ByteArray} {env : IxCC.Ixon.V3.Env} {r : EnvReading}
    (hdec : IxCC.Recheck.decodeEnvAt envBytes claim.kernelLimits = .ok env) (hroot : env.root = claim.env)
    (hbind : env.bindingAddress = some claim.roleTable)
    (hread : readEnv env claim.kernelLimits = .ok r) (hkey : r.keyAt claim.target ≠ none)
    (htable : IxCC.Src.KernelFront.kaddr claim.roleTable = a) (hsd : SeedsAre env seeds)
    (hV : ViewHolds V env) (hself : IxVM.Consistency.SelfHashed V) :
    (∃ callsA callsB : Calls,
        IxVM.Consistency.GenuineCollision V
          (bytesA :: bytesB :: IxVM.Consistency.committedFootprint) (callsA ++ callsB)) ∨
      Admits.{u} claim envBytes r :=
  (admits_of_ixvm hC hBr hA hB hbB hdB hbA hdA hscope hctx hab hseeds hdec hroot hbind hread hkey
    htable hsd hV).imp
    (fun ⟨callsA, callsB, hcol⟩ =>
      ⟨callsA, callsB, IxVM.Consistency.hashedCollision_genuine hself hcol⟩) id

end IxCC.Argument
