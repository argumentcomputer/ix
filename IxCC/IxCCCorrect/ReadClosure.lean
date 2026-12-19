import IxCCCorrect.Reading
import IxCK.Kernel.Verify.Cached.PushChain
import IxCK.Kernel.Verify.CheckerF
import IxCK.Kernel.Verify.Cached.GuardsC
import IxCK.Kernel.Verify.EnvWF
import IxCK.Kernel.Model.Restrict
import IxCCCorrect.RefsLit

/-!
# The install pass mentions only installed keys (`IxCCCorrect.ReadClosure`)

The closure half of the argument's fact 3 (`IxCC.Argument.ReadEnvClosed`): every term the install
pass (`installDecls`, phase A of IxCK's fold) stores mentions only keys the installed environment
holds. Stated with IxCK's own decided resolution, `Expr.constsResolve`, which reads a literal as
its constructor form's keys (a string literal resolves only where `String.ofList`, `List.nil`,
`List.cons`, `Char` and `Char.ofNat` are installed), so it is literal-aware where `Expr.RefsIn` is
not, and gives `RefsIn` (`refsIn_of_constsResolve`).

**No simulation of the annotation core.** Every value-kind install (`annotConstantValC`,
`annotValC`, `checkConstantValC`, `check{Defn,Thm,Opaque}ValC`) ends with IxCK's own gate
`constsResolveFC fe jt` on exactly the term it stores, so a successful run stores a resolving term
whatever the core computed (`annotConstantValC_resolves`, `annotValC_resolves`). The proofs are
final-value proofs (`Ix.Kernel.Cached.Yields`, the kit `PushChain` and the agreement floor use).

**Parametric in the reader.** Every statement here is about the install pass over an arbitrary
declaration stream; nothing reads which reader produced it.
-/

set_option autoImplicit false

namespace IxCC.Correct.Closure

open Ix.Kernel Ix.Kernel.Cached

variable {md : Mode}

/-! ## Keys held, resolution, references -/

/-- **The keys `env` holds**: the names of its constants. -/
def HeldIn (env : Env md) (n : Key md) : Prop := ∃ c ∈ env.consts, c.name = n

theorem heldIn_of_find {env : Env md} {n : Key md} (h : (env.find? n).isSome = true) :
    HeldIn env n := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  refine ⟨c, List.mem_of_find?_eq_some hc, ?_⟩
  have h2 := List.find?_some hc
  simpa using h2

theorem find_of_heldIn {env : Env md} {n : Key md} (h : HeldIn env n) :
    (env.find? n).isSome = true := by
  obtain ⟨c, hc, rfl⟩ := h
  unfold Env.find?
  rw [List.find?_isSome]
  exact ⟨c, hc, by simp⟩

/-- **A resolving term mentions only held keys.** -/
theorem refsIn_of_constsResolve {env : Env md} :
    ∀ {e : Expr md}, e.constsResolve env = true → e.RefsIn (HeldIn env) := by
  intro e
  induction e with
  | bvar _ => intro _; simp [Expr.RefsIn]
  | fvar _ _ _ => intro _; simp [Expr.RefsIn]
  | sort _ => intro _; simp [Expr.RefsIn]
  | const n _ =>
    intro h
    simp only [Expr.constsResolve] at h
    simp only [Expr.RefsIn]
    exact heldIn_of_find h
  | app f a ihf iha =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.RefsIn]
    exact ⟨ihf h.1, iha h.2⟩
  | lam ty b _ iht ihb =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.RefsIn]
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty b _ iht ihb =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.RefsIn]
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b _ iht ihv ihb =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.RefsIn]
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | lit _ => intro _; simp [Expr.RefsIn]
  | proj _ _ e ih =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.RefsIn]
    exact ih h.2

/-- **A resolving term mentions only held keys, literal-aware** (`IxCCCorrect.RefsLit`): a
string literal resolves only where the string-literal keys are held, a projection only where its
structure is. -/
theorem refsInL_of_constsResolve {env : Env md} :
    ∀ {e : Expr md}, e.constsResolve env = true → Lit.RefsInL (HeldIn env) e := by
  intro e
  induction e with
  | const n _ =>
    intro h
    simp only [Expr.constsResolve] at h
    simp only [Lit.RefsInL]
    exact heldIn_of_find h
  | app f a ihf iha =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Lit.RefsInL]
    exact ⟨ihf h.1, iha h.2⟩
  | lam ty b _ iht ihb =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Lit.RefsInL]
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty b _ iht ihb =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Lit.RefsInL]
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b _ iht ihv ihb =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Lit.RefsInL]
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | proj s _ e ih =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Lit.RefsInL]
    exact ⟨heldIn_of_find h.1, ih h.2⟩
  | lit l =>
    intro h
    cases l with
    | natVal _ => simp [Lit.RefsInL]
    | strVal _ =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at h
      simp only [Lit.RefsInL, Lit.StrKeys]
      refine ⟨heldIn_of_find ?_, heldIn_of_find ?_, heldIn_of_find ?_, heldIn_of_find ?_,
        heldIn_of_find ?_⟩ <;> simp_all
  | bvar _ => intro _; simp [Lit.RefsInL]
  | fvar _ _ _ => intro _; simp [Lit.RefsInL]
  | sort _ => intro _; simp [Lit.RefsInL]

/-- Lookups that succeed in `env` succeed in any environment with `env`'s constants as a
suffix. -/
theorem find_isSome_of_suffix {env env' : Env md} (hsuf : ∃ new, env'.consts = new ++ env.consts)
    {n : Key md} (h : (env.find? n).isSome = true) : (env'.find? n).isSome = true := by
  obtain ⟨new, hnew⟩ := hsuf
  obtain ⟨c, hc, rfl⟩ := heldIn_of_find h
  exact find_of_heldIn ⟨c, by rw [hnew]; exact List.mem_append_right _ hc, rfl⟩

theorem constsResolve_of_suffix {env env' : Env md}
    (hsuf : ∃ new, env'.consts = new ++ env.consts) {e : Expr md}
    (h : e.constsResolve env = true) : e.constsResolve env' = true :=
  Expr.constsResolve_of_find (fun _ hn => find_isSome_of_suffix hsuf hn) h

/-! ## The invariant -/

/-- **The terms `c` stores resolve in `env`**: its type, a definition's value, a recursor's rule
right-hand sides, a projection table's constructor and bodies (a theorem's value is stored raw and
read by nothing, as in IxCK's `ConstWF`). -/
def ConstResolves (env : Env md) (c : ConstantInfo md) : Prop :=
  c.toConstantVal.type.constsResolve env = true ∧
  (∀ cv value hint, c = .defnInfo cv value hint → value.constsResolve env = true) ∧
  (∀ cv mI rP rules, c = .recInfo cv mI rP rules → ∀ r ∈ rules, r.rhs.constsResolve env = true) ∧
  (∀ tbl, c = .projInfo tbl → (env.find? tbl.ctor).isSome = true ∧
    ∀ b ∈ tbl.bodies, b.constsResolve env = true)

/-- **Every constant of `env` resolves in `env`.** -/
def Resolves (env : Env md) : Prop := ∀ c ∈ env.consts, ConstResolves env c

/-- **Resolution moves to any environment that finds what `env` finds.** -/
theorem ConstResolves.of_find {env env' : Env md}
    (hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true)
    {c : ConstantInfo md} (h : ConstResolves env c) : ConstResolves env' c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨Expr.constsResolve_of_find hf h1, fun cv v hint hc => Expr.constsResolve_of_find hf
    (h2 cv v hint hc), fun cv mI rP rules hc r hr => Expr.constsResolve_of_find hf
    (h3 cv mI rP rules hc r hr), fun tbl hc => ?_⟩
  obtain ⟨h4a, h4b⟩ := h4 tbl hc
  exact ⟨hf _ h4a, fun b hb => Expr.constsResolve_of_find hf (h4b b hb)⟩

theorem ConstResolves.of_suffix {env env' : Env md} (hsuf : ∃ new, env'.consts = new ++ env.consts)
    {c : ConstantInfo md} (h : ConstResolves env c) : ConstResolves env' c :=
  h.of_find fun _ hn => find_isSome_of_suffix hsuf hn

/-- **`ConstResolves`, decided.** -/
def constResolvesB (env : Env md) (c : ConstantInfo md) : Bool :=
  c.toConstantVal.type.constsResolve env &&
    match c with
    | .defnInfo _ v _ => v.constsResolve env
    | .recInfo _ _ _ rules => rules.all fun r => r.rhs.constsResolve env
    | .projInfo tbl => (env.find? tbl.ctor).isSome && tbl.bodies.all fun b => b.constsResolve env
    | _ => true

theorem constResolves_of_B {env : Env md} {c : ConstantInfo md} (h : constResolvesB env c = true) :
    ConstResolves env c := by
  unfold constResolvesB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hty, hrest⟩ := h
  refine ⟨hty, ?_, ?_, ?_⟩
  · intro cv v hint hc
    subst hc
    exact hrest
  · intro cv mI rP rules hc r hr
    subst hc
    exact List.all_eq_true.mp hrest r hr
  · intro tbl hc
    subst hc
    rw [Bool.and_eq_true] at hrest
    refine ⟨hrest.1, fun b hb => ?_⟩
    have := Array.all_eq_true_iff_forall_mem.mp hrest.2
    exact this b hb

/-- The empty environment resolves. -/
theorem resolves_empty : Resolves (Env.empty : Env md) := fun _ hc => nomatch hc

/-- **Extending by constants that resolve in the extension keeps the invariant.** -/
theorem Resolves.extend {env env' : Env md} (h : Resolves env)
    (hsuf : ∃ new, env'.consts = new ++ env.consts ∧ ∀ c ∈ new, ConstResolves env' c) :
    Resolves env' := by
  obtain ⟨new, hnew, hres⟩ := hsuf
  intro c hc
  rw [hnew] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hres c hc
  · exact (h c hc).of_suffix ⟨new, hnew⟩

/-- One push of a resolving constant keeps the invariant. -/
theorem Resolves.push {fe : FEnv md} (h : Resolves fe.env) {c : ConstantInfo md}
    (hc : ConstResolves (fe.push c).env c) : Resolves (fe.push c).env :=
  h.extend ⟨[c], rfl, fun c' hc' => by
    rcases List.mem_singleton.mp hc' with rfl
    exact hc⟩

/-- Through a canonical index, the cached gate is IxCK's `Expr.constsResolve`. -/
theorem constsResolveFC_canon {fe : FEnv md} (hfe : fe = mkFEnv fe.env) (e : Expr md) :
    constsResolveFC fe e = e.constsResolve fe.env :=
  calc constsResolveFC fe e = Expr.constsResolveF fe e := constsResolveFC_spec
    _ = Expr.constsResolveF (mkFEnv fe.env) e := by rw [← hfe]
    _ = e.constsResolve fe.env := constsResolveF_eq fe.env e

/-- A term resolving before a push resolves after it. -/
theorem constsResolve_push {fe : FEnv md} {c : ConstantInfo md} {e : Expr md}
    (h : e.constsResolve fe.env = true) : e.constsResolve (fe.push c).env = true :=
  constsResolve_of_suffix ⟨[c], rfl⟩ h

/-! ## Part (a): the value-kind installs store resolving terms -/

/-- **Phase A's header install stores a resolving type**: the header returned carries the type it
returns, under the record's name, fresh, and the type passed the gate `constsResolveFC`. -/
theorem annotConstantValC_resolves (mode : CheckMode) (fe : FEnv md) (cv : ConstantVal md) :
    Yields (annotConstantValC mode fe cv)
      (fun p => p.1 = { cv with type := p.2 } ∧ fe.find? cv.name = none ∧
        constsResolveFC fe p.2 = true) := by
  unfold annotConstantValC
  yields
  all_goals
    refine Yields.pure ⟨rfl, Option.not_isSome_iff_eq_none.mp (by assumption), ?_⟩
    first
      | assumption
      | (simp_all)

/-- **Phase A's value install stores a resolving value.** -/
theorem annotValC_resolves (mode : CheckMode) (fe : FEnv md) (cvA : ConstantVal md)
    (value : Expr md) :
    Yields (annotValC mode fe cvA value) (fun jv => constsResolveFC fe jv = true) := by
  unfold annotValC
  yields
  all_goals
    refine Yields.pure ?_
    first
      | assumption
      | (simp_all)

/-- Both halves of a separable value install. -/
theorem annotValueC_resolves (mode : CheckMode) (fe : FEnv md) (cv : ConstantVal md)
    (value : Expr md) :
    Yields (annotValueC mode fe cv value)
      (fun r => r.1 = { cv with type := r.2.1 } ∧ fe.find? cv.name = none ∧
        constsResolveFC fe r.2.1 = true ∧ constsResolveFC fe r.2.2 = true) := by
  unfold annotValueC
  ybind
  refine Yields.bind' (annotConstantValC_resolves mode fe cv) fun p hp => ?_
  obtain ⟨cvA, jty⟩ := p
  refine Yields.bind' (annotValC_resolves mode fe cvA value) fun jv hjv => ?_
  obtain ⟨h1, h2, h3⟩ := hp
  exact Yields.pure ⟨h1, h2, h3, hjv⟩

/-- **The checked header install stores a resolving type** (`checkConstantValC`, the ordinary
step's header). -/
theorem checkConstantValC_resolves (mode : CheckMode) (fe : FEnv md) (cv : ConstantVal md) :
    Yields (checkConstantValC mode fe cv)
      (fun p => p.1 = { cv with type := p.2 } ∧ fe.find? cv.name = none ∧
        constsResolveFC fe p.2 = true) := by
  unfold checkConstantValC
  yields
  all_goals
    refine Yields.pure ⟨rfl, Option.not_isSome_iff_eq_none.mp (by assumption), ?_⟩
    first
      | assumption
      | (simp_all)

/-- The checked definition install pushes its header with a resolving value. -/
theorem checkDefnValC_resolves (mode : CheckMode) (fe : FEnv md) (cvA : ConstantVal md)
    (jty value : Expr md) (hint : ReducibilityHint) :
    Yields (checkDefnValC mode fe cvA jty value hint)
      (fun fe' => ∃ jv, fe' = fe.push (.defnInfo cvA jv hint) ∧ constsResolveFC fe jv = true) := by
  unfold checkDefnValC
  yields
  all_goals
    refine Yields.pure ⟨_, rfl, ?_⟩
    first
      | assumption
      | (simp_all)

/-- The checked theorem install pushes its header. -/
theorem checkThmValC_pushes (mode : CheckMode) (fe : FEnv md) (cvA : ConstantVal md)
    (jty value : Expr md) :
    Yields (checkThmValC mode fe cvA jty value) (fun fe' => fe' = fe.push (.thmInfo cvA value)) := by
  unfold checkThmValC
  yields
  all_goals exact Yields.pure rfl

/-- The checked opaque install pushes its header, as an axiom. -/
theorem checkOpaqueValC_pushes (mode : CheckMode) (fe : FEnv md) (cvA : ConstantVal md)
    (jty value : Expr md) :
    Yields (checkOpaqueValC mode fe cvA jty value) (fun fe' => fe' = fe.push (.axiomInfo cvA)) := by
  unfold checkOpaqueValC
  yields
  all_goals exact Yields.pure rfl

/-! ## Part (b), the ordinary step: headers, basis blocks, the declaration clause -/

/-- A header whose type resolves in `fe`, pushed, resolves in the extension. -/
theorem constResolves_push_header {fe : FEnv md} (hfe : fe = mkFEnv fe.env) {cv : ConstantVal md}
    {jty : Expr md} (hty : constsResolveFC fe jty = true)
    {c : ConstantInfo md} (hcv : c.toConstantVal = { cv with type := jty })
    (hdefn : ∀ cv' value hint, c = .defnInfo cv' value hint → value.constsResolve fe.env = true)
    (hrec : ∀ cv' mI rP rules, c ≠ .recInfo cv' mI rP rules)
    (htbl : ∀ tbl, c ≠ .projInfo tbl) :
    ConstResolves (fe.push c).env c := by
  rw [constsResolveFC_canon hfe] at hty
  refine ⟨?_, fun cv' v hint hc => constsResolve_push (hdefn cv' v hint hc),
    fun cv' mI rP rules hc => absurd hc (hrec cv' mI rP rules), fun tbl hc => absurd hc (htbl tbl)⟩
  rw [hcv]
  exact constsResolve_push hty

/-- An axiom or theorem header with a resolving type, pushed, keeps the invariant. -/
theorem Resolves.push_axiom {fe : FEnv md} (hfe : fe = mkFEnv fe.env) (h : Resolves fe.env)
    {cv cvA : ConstantVal md} {jty : Expr md} (hcv : cvA = { cv with type := jty })
    (hty : constsResolveFC fe jty = true) : Resolves (fe.push (.axiomInfo cvA)).env :=
  h.push (constResolves_push_header hfe hty hcv (by intro _ _ _ hc; cases hc)
    (by intro _ _ _ _ hc; cases hc) (by intro _ hc; cases hc))

theorem Resolves.push_thm {fe : FEnv md} (hfe : fe = mkFEnv fe.env) (h : Resolves fe.env)
    {cv cvA : ConstantVal md} {jty : Expr md} (hcv : cvA = { cv with type := jty })
    (hty : constsResolveFC fe jty = true) (value : Expr md) :
    Resolves (fe.push (.thmInfo cvA value)).env :=
  h.push (constResolves_push_header hfe hty hcv (by intro _ _ _ hc; cases hc)
    (by intro _ _ _ _ hc; cases hc) (by intro _ hc; cases hc))

theorem Resolves.push_defn {fe : FEnv md} (hfe : fe = mkFEnv fe.env) (h : Resolves fe.env)
    {cv cvA : ConstantVal md} {jty jv : Expr md} (hcv : cvA = { cv with type := jty })
    (hty : constsResolveFC fe jty = true) (hjv : constsResolveFC fe jv = true)
    (hint : ReducibilityHint) : Resolves (fe.push (.defnInfo cvA jv hint)).env :=
  h.push (constResolves_push_header hfe hty hcv
    (by
      intro cv' v hint' hc
      cases hc
      rw [← constsResolveFC_canon hfe]
      exact hjv)
    (by intro _ _ _ _ hc; cases hc) (by intro _ hc; cases hc))

/-- The checked definition install keeps the invariant. -/
theorem checkDefnValC_keeps (mode : CheckMode) {fe : FEnv md} (hfe : fe = mkFEnv fe.env)
    (h : Resolves fe.env) {cv cvA : ConstantVal md} {jty : Expr md}
    (hcv : cvA = { cv with type := jty }) (hty : constsResolveFC fe jty = true)
    (value : Expr md) (hint : ReducibilityHint) :
    Yields (checkDefnValC mode fe cvA jty value hint) (fun fe' => Resolves fe'.env) :=
  Yields.mono (checkDefnValC_resolves mode fe cvA jty value hint) fun fe' hr => by
    obtain ⟨jv, rfl, hjv⟩ := hr
    exact h.push_defn hfe hcv hty hjv hint

theorem installBasisDeclF_pushes (fe : FEnv md) (ci : ConstantInfo md) :
    Yields (installBasisDeclF (m := CheckCM md) fe ci) (fun fe' => fe' = fe.push ci) := by
  unfold installBasisDeclF
  yields
  all_goals exact Yields.pure rfl

theorem foldl_cons_rev {α : Type} :
    ∀ (l acc : List α), l.foldl (fun acc ci => ci :: acc) acc = l.reverse ++ acc
  | [], _ => rfl
  | a :: l, acc => by
    rw [List.foldl_cons, foldl_cons_rev l (a :: acc), List.reverse_cons, List.append_assoc]
    rfl

/-- A pinned block's fold pushes the block, in order. -/
theorem basisFold_pushes (fe : FEnv md) (l : List (ConstantInfo md)) :
    Yields (l.foldlM installBasisDeclF fe)
      (fun fe' => fe'.env.consts = l.reverse ++ fe.env.consts) := by
  have hf := Yields.foldlM_rel
    (R := fun (fe' : FEnv md) (acc : List (ConstantInfo md)) => fe'.env.consts = acc ++ fe.env.consts)
    (g := fun acc ci => ci :: acc)
    (fun b ci acc hb => Yields.mono (installBasisDeclF_pushes b ci) fun fe' h' => by
      rw [h']
      show ci :: b.env.consts = (ci :: acc) ++ fe.env.consts
      rw [hb]
      rfl)
    l fe [] rfl
  refine Yields.mono hf fun fe' h' => ?_
  rw [h', foldl_cons_rev, List.append_nil]

/-- What a pinned block mentions beyond itself: the pinned `Eq`, for the quotient package. -/
def basisExtra : BasisKind → List (ConstantInfo md)
  | .quotK => [eqA]
  | _ => []

/-- **The pinned blocks are closed**, decided: each resolves over itself and `basisExtra`. -/
theorem basis_resolvesB (kind : BasisKind) :
    (kind.declsA (md := md)).all
      (constResolvesB ⟨(kind.declsA (md := md)).reverse ++ basisExtra kind⟩) = true := by
  cases md <;> cases kind <;> decide

/-- **A pinned block's install keeps the invariant**, given what it mentions beyond itself is
installed. -/
theorem basisFold_keeps {fe : FEnv md} (h : Resolves fe.env) (kind : BasisKind)
    (hex : ∀ c ∈ basisExtra (md := md) kind, (fe.env.find? c.name).isSome = true) :
    Yields (kind.declsA.foldlM installBasisDeclF fe) (fun fe' => Resolves fe'.env) := by
  refine Yields.mono (basisFold_pushes fe kind.declsA) fun fe' h' => ?_
  refine h.extend ⟨kind.declsA.reverse, h', fun c hc => ?_⟩
  have hB := List.all_eq_true.mp (basis_resolvesB kind) c (List.mem_reverse.mp hc)
  refine (constResolves_of_B hB).of_find fun n hn => ?_
  obtain ⟨c', hc', rfl⟩ := heldIn_of_find hn
  rcases List.mem_append.mp hc' with hc' | hc'
  · exact find_of_heldIn ⟨c', by rw [h']; exact List.mem_append_left _ hc', rfl⟩
  · exact find_isSome_of_suffix ⟨_, h'⟩ (hex c' hc')

/-- **The pinned-block install keeps the invariant** (`checkBasisDeclC`: the quotient package
is installed only over the pinned `Eq`). -/
theorem checkBasisDeclC_keeps {fe : FEnv md} (hfe : fe = mkFEnv fe.env) (h : Resolves fe.env)
    (kind : BasisKind) :
    Yields (checkBasisDeclC fe kind) (fun fe' => Resolves fe'.env) := by
  have hq : fe.find? eqName = some eqA →
      ∀ c ∈ basisExtra (md := md) kind, (fe.env.find? c.name).isSome = true := by
    intro hg c hc
    rw [PushChain.find? (PushChain.self hfe)] at hg
    cases kind <;> simp only [basisExtra, List.mem_singleton, List.not_mem_nil] at hc
    subst hc
    show (fe.env.find? eqName).isSome = true
    rw [hg]
    rfl
  have hnq : ¬kind = .quotK →
      ∀ c ∈ basisExtra (md := md) kind, (fe.env.find? c.name).isSome = true := by
    intro hk c hc
    cases kind <;> simp only [basisExtra, List.mem_singleton, List.not_mem_nil] at hc
    exact absurd rfl hk
  unfold checkBasisDeclC
  yields
  all_goals first
    | exact basisFold_keeps h kind (hq ‹_›)
    | exact basisFold_keeps h kind (hnq ‹_›)

/-- **A block the modeled route installs**: `checkDeclC`'s dispatch, neither a pinned block nor
one the native recogniser takes. -/
def OnModeledRoute (pd : Declaration md) : Prop :=
  ∃ block nP, pd = .indDecl block nP ∧ basisPinHit block = none ∧
    indParamsOk nP block = true ∧ nativeParts? nP block = none

/-- **The declaration clause keeps the invariant**, given the two inductive routes keep it at the
block: the native route (`checkNativeS`) and the modeled route (`checkIndDeclSF`), the latter only
where the dispatch takes it. -/
theorem checkDeclC_keeps (mode : CheckMode) (ev : Evidences md) {fe : FEnv md}
    (hfe : fe = mkFEnv fe.env) (h : Resolves fe.env) (pd : Declaration md)
    (hnat : ∀ block nP p, pd = .indDecl block nP →
      Yields (checkNativeS mode fe p) (fun fe' => Resolves fe'.env))
    (hmod : OnModeledRoute pd → ∀ block nP, pd = .indDecl block nP →
      Yields (checkIndDeclSF mode fe block) (fun fe' => Resolves fe'.env)) :
    Yields (checkDeclC mode ev fe pd) (fun fe' => Resolves fe'.env) := by
  unfold checkDeclC
  cases pd with
  | defnDecl cv value hint =>
    simp only []
    by_cases hct : cv.name.isCompilerTrust = true
    · simp only [hct, ↓reduceIte]; exact Yields.ofThrowBind
    simp only [hct, Bool.false_eq_true, ↓reduceIte]
    refine Yields.bind' (checkConstantValC_resolves mode fe cv) fun p hp => ?_
    obtain ⟨cvA, jty⟩ := p
    obtain ⟨hcv, -, hty⟩ := hp
    simp only []
    have key := checkDefnValC_keeps mode hfe h hcv hty value hint
    split
    · refine Yields.bind' key fun fe2 h2 => ?_
      yields
      all_goals (apply Yields.pure; exact h2)
    · exact key
  | thmDecl cv value =>
    simp only []
    by_cases hct : cv.name.isCompilerTrust = true
    · simp only [hct, ↓reduceIte]; exact Yields.ofThrowBind
    simp only [hct, Bool.false_eq_true, ↓reduceIte]
    refine Yields.bind' (checkConstantValC_resolves mode fe cv) fun p hp => ?_
    obtain ⟨cvA, jty⟩ := p
    obtain ⟨hcv, -, hty⟩ := hp
    refine Yields.mono (checkThmValC_pushes mode fe cvA jty value) fun fe' hfe' => ?_
    subst hfe'
    exact h.push_thm hfe hcv hty value
  | opaqueDecl cv value =>
    simp only []
    split
    · split
      · split
        · exact Yields.ofThrow
        · split
          · exact Yields.ofThrow
          · split
            · exact Yields.ofThrow
            · split
              · exact Yields.ofThrow
              · exact Yields.bind' (checkConstantValC_resolves mode fe cv) fun _ _ => Yields.pure h
      · exact Yields.ofThrow
    split
    · exact Yields.ofThrow
    refine Yields.bind' (checkConstantValC_resolves mode fe cv) fun p hp => ?_
    obtain ⟨cvA, jty⟩ := p
    obtain ⟨hcv, -, hty⟩ := hp
    refine Yields.mono (checkOpaqueValC_pushes mode fe cvA jty value) fun fe' hfe' => ?_
    subst hfe'
    exact h.push_axiom hfe hcv hty
  | axiomDecl cv =>
    simp only []
    split
    · split
      · exact Yields.pure h
      · exact Yields.ofThrow
    split
    · split
      · split
        · exact Yields.ofThrow
        · split
          · exact Yields.bind' (checkConstantValC_resolves mode fe cv) fun _ _ => Yields.pure h
          · split
            · exact Yields.ofThrow
            · split
              · exact Yields.ofThrow
              · split
                · exact Yields.ofThrow
                · split
                  · exact Yields.ofThrow
                  · exact Yields.pure h
      · exact Yields.ofThrow
    split
    · exact Yields.ofThrow
    refine Yields.bind' (checkConstantValC_resolves mode fe cv) fun p hp => ?_
    obtain ⟨cvA, jty⟩ := p
    obtain ⟨hcv, -, hty⟩ := hp
    simp only []
    yields
    all_goals first
      | exact Yields.pure (h.push_axiom hfe hcv hty)
      | exact Yields.pure h
  | basisDecl kind => exact checkBasisDeclC_keeps hfe h kind
  | quotDecl k cv =>
    simp only []
    cases k <;>
      (split
       · first
         | exact checkBasisDeclC_keeps hfe h .quotK
         | exact Yields.pure h
       · exact Yields.ofThrow)
  | indDecl block nP =>
    simp only []
    refine Yields.bind' (checkIndShape_yields _ block) fun _ _ => ?_
    cases hpin : basisPinHit block with
    | some kind =>
      try simp only []
      exact checkBasisDeclC_keeps hfe h kind
    | none =>
      try simp only []
      split
      · next hok =>
        cases hnp : nativeParts? nP block with
        | none => exact hmod ⟨block, nP, rfl, hpin, hok, hnp⟩ block nP rfl
        | some p => exact hnat block nP p rfl
      · exact Yields.ofThrow

/-- **The ordinary step keeps the invariant**, given the two inductive routes keep it. -/
theorem checkDeclStepC_keeps (mode : CheckMode) (ev : Evidences md) {fe : FEnv md}
    (hfe : fe = mkFEnv fe.env) (h : Resolves fe.env) (pd : Declaration md)
    (hnat : ∀ block nP p, pd = .indDecl block nP →
      Yields (checkNativeS mode fe p) (fun fe' => Resolves fe'.env))
    (hmod : OnModeledRoute pd → ∀ block nP, pd = .indDecl block nP →
      Yields (checkIndDeclSF mode fe block) (fun fe' => Resolves fe'.env)) :
    Yields (checkDeclStepC mode ev fe pd) (fun fe' => Resolves fe'.env) := by
  unfold checkDeclStepC
  ybind
  exact checkDeclC_keeps mode ev hfe h pd hnat hmod

/-- **The native route keeps the invariant** (`checkNativeS`), at every block. -/
def NativeKeeps (mode : CheckMode) : Prop :=
  ∀ (fe : FEnv md), fe = mkFEnv fe.env → Resolves fe.env →
    ∀ p, Yields (checkNativeS mode fe p) (fun fe' => Resolves fe'.env)

/-- **The modeled route keeps the invariant at `pd`** (`checkIndDeclSF`, the in-process
modeller's blocks): left open here, since the bare reading would not take that route. -/
def ModeledKeepsAt (mode : CheckMode) (pd : Declaration md) : Prop :=
  ∀ (fe : FEnv md), fe = mkFEnv fe.env → Resolves fe.env → ∀ block nP, pd = .indDecl block nP →
    Yields (checkIndDeclSF mode fe block) (fun fe' => Resolves fe'.env)

/-! ## Part (b), the native route (`checkNativeS`)

Every term the native route stores passes a gate of its own: the former's and the constructors'
types `checkConstantValF`'s, the recursor's type and rules the walkers' `resolve`, the table's
bodies the table's. The recursor's rules are gated over the environment holding a provisional
recursor of the same name, which the stored recursor replaces. -/

/-- A walk that steps informatively over the bind of `t`, uninformatively over every other. -/
syntax "rc_yields_with " term : tactic
macro_rules
  | `(tactic| rc_yields_with $t) => `(tactic| all_goals (first
      | (refine Yields.bind' ($t) (fun _ _ => ?_); rc_yields_with $t)
      | (yields_step; rc_yields_with $t)
      | skip))

theorem canon_push {fe : FEnv md} (hfe : fe = mkFEnv fe.env) (c : ConstantInfo md) :
    fe.push c = mkFEnv (fe.push c).env :=
  calc fe.push c = (mkFEnv fe.env).push c := by rw [← hfe]
    _ = mkFEnv (fe.push c).env := push_mkFEnv fe.env c

theorem constsResolveF_canon {fe : FEnv md} (hfe : fe = mkFEnv fe.env) (e : Expr md) :
    Expr.constsResolveF fe e = e.constsResolve fe.env :=
  calc Expr.constsResolveF fe e = Expr.constsResolveF (mkFEnv fe.env) e := by rw [← hfe]
    _ = e.constsResolve fe.env := constsResolveF_eq fe.env e

/-- Two environments that push constants of the same name on `env` find the same keys. -/
theorem find_isSome_push_same {env : Env md} {c c' : ConstantInfo md} (hn : c.name = c'.name)
    {n : Key md} (h : ((⟨c :: env.consts⟩ : Env md).find? n).isSome = true) :
    ((⟨c' :: env.consts⟩ : Env md).find? n).isSome = true := by
  rw [Env.find?_cons] at h ⊢
  by_cases hcn : c.name = n
  · have hc' : c'.name = n := hn ▸ hcn
    simp [hc']
  · simp only [hcn, ↓reduceIte] at h
    split
    · rfl
    · exact h

theorem constsResolve_push_same {fe : FEnv md} {c c' : ConstantInfo md} (hn : c.name = c'.name)
    {e : Expr md} (h : e.constsResolve (fe.push c).env = true) :
    e.constsResolve (fe.push c').env = true :=
  Expr.constsResolve_of_find (env := (fe.push c).env) (env' := (fe.push c').env)
    (fun _ hn' => find_isSome_push_same (env := fe.env) hn hn') h

theorem checkConstantValF_resolves (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (cv : ConstantVal md) :
    Yields (checkConstantValF ops fe cv)
      (fun cvA => cvA.name = cv.name ∧ Expr.constsResolveF fe cvA.type = true) := by
  unfold checkConstantValF
  yields
  all_goals
    refine Yields.pure ⟨rfl, ?_⟩
    first
      | assumption
      | (simp_all)

theorem checkSumTeleF_resolves (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (cv : ConstantVal md) (n : Nat) (cvTa₀ : ConstantVal md)
    (h₀ : Expr.constsResolveF fe cvTa₀.type = true) :
    Yields (checkSumTeleF ops fe cv n cvTa₀) (fun r => Expr.constsResolveF fe r.1.type = true) := by
  unfold checkSumTeleF
  split
  · exact Yields.pure h₀
  · refine Yields.bind fun r => ?_
    obtain ⟨bs, s⟩ := r
    refine Yields.bind' (checkConstantValF_resolves ops fe _) fun cvTa h => ?_
    exact Yields.pure h.2

theorem checkSumIndF_resolves (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (p : InductiveShape md) (capsOf : InductiveShape md → IndCaps md) :
    Yields (checkSumIndF ops fe p capsOf)
      (fun r => r.1 = fe.push (.indInfo r.2.1 (capsOf r.2.2)) ∧
        Expr.constsResolveF fe r.2.1.type = true) := by
  unfold checkSumIndF
  refine Yields.bind' (checkConstantValF_resolves ops fe p.cvT) fun cvTa₀ h₀ => ?_
  refine Yields.bind' (checkSumTeleF_resolves ops fe p.cvT _ cvTa₀ h₀.2) fun r hr => ?_
  obtain ⟨cvTa, s⟩ := r
  yields
  all_goals exact Yields.pure ⟨rfl, hr⟩

theorem normCtorValF_resolves (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md) (T : Key md)
    (nP nF : Nat) (cvC cvCa : ConstantVal md) (h : Expr.constsResolveF fe cvCa.type = true) :
    Yields (normCtorValF ops fe T nP nF cvC cvCa)
      (fun c => Expr.constsResolveF fe c.type = true) := by
  unfold normCtorValF
  yields
  all_goals (try dsimp only)
  yields
  all_goals first
    | exact Yields.pure h
    | exact Yields.mono (checkConstantValF_resolves ops fe _) fun _ hc => hc.2

theorem checkSumCtorF_resolves (ops : (CheckerOps md) (CheckCM md)) (fe₀ fe : FEnv md)
    (T : Key md) (lps : List LevelParam) (nP nIdx : Nat) (rs : Level) (isProp large : Bool)
    (cvC : ConstantVal md) (nF : Nat) (cvTa : ConstantVal md) :
    Yields (checkSumCtorF ops fe₀ fe T lps nP nIdx rs isProp large cvC nF cvTa)
      (fun r => Expr.constsResolveF fe r.1.type = true) := by
  unfold checkSumCtorF
  refine Yields.bind' (checkConstantValF_resolves ops fe cvC) fun cvCa₀ h₀ => ?_
  refine Yields.bind' (normCtorValF_resolves ops fe T nP nF cvC cvCa₀ h₀.2) fun cvCa hn => ?_
  yields
  all_goals (apply Yields.pure; exact hn)

theorem checkSumCtorsF_resolves (ops : (CheckerOps md) (CheckCM md)) (fe₀ fe : FEnv md)
    (T : Key md) (lps : List LevelParam) (nP nIdx : Nat) (rs : Level) (isProp large : Bool)
    (cvTa : ConstantVal md) :
    ∀ (cs : List (ConstantVal md × Nat)),
      Yields (checkSumCtorsF ops fe₀ fe T lps nP nIdx rs isProp large cvTa cs)
        (fun r => ∀ c ∈ r.1, Expr.constsResolveF fe c.1.type = true)
  | [] => Yields.pure (fun _ hc => nomatch hc)
  | c :: cs => by
    unfold checkSumCtorsF
    refine Yields.bind' (checkSumCtorF_resolves ops fe₀ fe T lps nP nIdx rs isProp large c.1 c.2
      cvTa) fun q hq => ?_
    obtain ⟨cvCa, sorts⟩ := q
    refine Yields.bind' (checkSumCtorsF_resolves ops fe₀ fe T lps nP nIdx rs isProp large cvTa
      cs) fun rest hrest => ?_
    obtain ⟨rest, srest⟩ := rest
    refine Yields.pure ?_
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hq
    · exact hrest d hd

theorem consSumCtors_consts (nP : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)) (env : Env md),
      (consSumCtors nP cs env).consts =
        (cs.map fun c => ConstantInfo.ctorInfo c.1 nP c.2).reverse ++ env.consts
  | [], _ => rfl
  | c :: cs, env => by
    simp only [consSumCtors, consSumCtors_consts nP cs, List.map_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append]

/-- **The constructors' conses keep the invariant**: canonical, resolving, each constructor's name
held. -/
theorem consSumCtorsF_keeps {fe : FEnv md} (hfe : fe = mkFEnv fe.env) (h : Resolves fe.env)
    (nP : Nat) (cs : List (ConstantVal md × Nat))
    (hcs : ∀ c ∈ cs, c.1.type.constsResolve fe.env = true) :
    consSumCtorsF nP cs fe = mkFEnv (consSumCtorsF nP cs fe).env ∧
      Resolves (consSumCtorsF nP cs fe).env ∧
      ∀ c ∈ cs, ((consSumCtorsF nP cs fe).env.find? c.1.name).isSome = true := by
  have heq : consSumCtorsF nP cs fe = mkFEnv (consSumCtors nP cs fe.env) :=
    calc consSumCtorsF nP cs fe = consSumCtorsF nP cs (mkFEnv fe.env) := by rw [← hfe]
      _ = mkFEnv (consSumCtors nP cs fe.env) := consSumCtorsF_mkFEnv nP cs fe.env
  have hcons : (consSumCtorsF nP cs fe).env.consts =
      (cs.map fun c => ConstantInfo.ctorInfo c.1 nP c.2).reverse ++ fe.env.consts := by
    rw [heq]
    exact consSumCtors_consts nP cs fe.env
  refine ⟨by rw [heq]; try rfl, h.extend ⟨_, hcons, fun c hc => ?_⟩, fun c hc => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
    refine ⟨constsResolve_of_suffix ⟨_, hcons⟩ (hcs d hd), ?_, ?_, ?_⟩
    · intro _ _ _ hc'; cases hc'
    · intro _ _ _ _ hc'; cases hc'
    · intro _ hc'; cases hc'
  · refine find_of_heldIn ⟨.ctorInfo c.1 nP c.2, ?_, rfl⟩
    rw [hcons]
    exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩))

theorem checkNativeRulesF_resolves (w : StructWalkers md) (feR : FEnv md)
    (rlps : List LevelParam) (T : Key md) (lps : List LevelParam) (elim : LevelParam)
    (large : Bool) (nP nIdx : Nat) (tty : Expr md) (ctors : List (Key md × Nat × Expr md × List Nat))
    (recC : Key md) (rlvls : List Level) :
    ∀ (k j : Nat),
      Yields (checkNativeRulesF (m := CheckCM md) w feR rlps T lps elim large nP nIdx tty ctors
        recC rlvls k j) (fun rhss => ∀ rhs ∈ rhss, w.resolve feR rhs = true)
  | 0, _ => Yields.pure (fun _ h => nomatch h)
  | k + 1, j => by
    unfold checkNativeRulesF
    rc_yields_with (checkNativeRulesF_resolves w feR rlps T lps elim large nP nIdx tty ctors recC
      rlvls k (j + 1))
    all_goals
      refine Yields.pure ?_
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp_all
      · simp_all

theorem checkNativeRecF_resolves (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (p : NativeParts md) (cvTa : ConstantVal md) (ctorsA : List (ConstantVal md × Nat)) :
    Yields (checkNativeRecF ops structWalkersC fe p cvTa ctorsA)
      (fun r => r.1.name = p.cvR.name ∧ constsResolveFC fe r.1.type = true ∧
        ∀ rhs ∈ r.2,
          constsResolveFC (fe.push (.recInfo r.1 p.majorIdx p.rulePrefix [])) rhs = true) := by
  unfold checkNativeRecF
  refine Yields.letFun ?_
  refine Yields.ofDecCases (fun _ => Yields.ofThrowBind) (fun _ => ?_)
  try simp only []
  refine Yields.letFun ?_
  refine Yields.ofDecCases (fun _ => Yields.ofThrowBind) (fun _ => ?_)
  try simp only []
  refine Yields.bind fun cvRi => ?_
  rc_yields_with (checkNativeRulesF_resolves structWalkersC _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  all_goals
    refine Yields.pure ⟨rfl, ?_, ?_⟩
    all_goals simp_all [structWalkersC]

/-- The stored rules' right-hand sides are the generated ones. -/
theorem sumRules_rhs_mem (find? : Key md → Option (ConstantInfo md)) (recName : Key md)
    (nP mI rP : Nat) (recTy : Expr md) :
    ∀ (cs : List (ConstantVal md × Nat)) (rhss : List (Expr md)),
      ∀ r ∈ sumRules find? recName nP mI rP recTy cs rhss, r.rhs ∈ rhss
  | c :: cs, rhs :: rhss, r, hr => by
    simp only [sumRules] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [recRuleBits_rhs]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sumRules_rhs_mem find? recName nP mI rP recTy cs rhss r hr)
  | [], _, r, hr => by simp [sumRules] at hr
  | _ :: _, [], r, hr => by simp [sumRules] at hr

theorem checkStructProjTableF_keeps {fe : FEnv md} (hfe : fe = mkFEnv fe.env)
    (h : Resolves fe.env) (T C : Key md) (lps : List LevelParam) (nP nF : Nat) (resSort : Level)
    (guards : List Level) (off : Nat) (cvCa : ConstantVal md)
    (hC : (fe.env.find? C).isSome = true) :
    Yields (checkStructProjTableF (m := CheckCM md) structWalkersC T C lps nP nF resSort guards off
      cvCa fe) (fun fe' => Resolves fe'.env) := by
  have hc : ∀ e, constsResolveFC fe e = e.constsResolve fe.env := constsResolveFC_canon hfe
  clear hfe
  unfold checkStructProjTableF
  yields
  all_goals
    refine Yields.pure (h.push ⟨rfl, (by intro _ _ _ hc'; cases hc'),
      (by intro _ _ _ _ hc'; cases hc'), fun tbl htbl => ?_⟩)
    cases htbl
    refine ⟨find_isSome_of_suffix ⟨[_], rfl⟩ hC, fun b hb => ?_⟩
    have hg := (‹_ ∧ _› : _ ∧ _).2
    have hb' := Array.all_eq_true_iff_forall_mem.mp hg b hb
    simp only [Bool.and_eq_true] at hb'
    exact constsResolve_push ((hc b).symm.trans hb'.1.2)

theorem checkNativeTableF_keeps {fe : FEnv md} (hfe : fe = mkFEnv fe.env) (h : Resolves fe.env)
    (p : NativeParts md) (ctorsA : List (ConstantVal md × Nat)) (sortss : List (List Level))
    (hC : ∀ c ∈ ctorsA, (fe.env.find? c.1.name).isSome = true) :
    Yields (checkNativeTableF (m := CheckCM md) structWalkersC p ctorsA sortss fe)
      (fun fe' => Resolves fe'.env) := by
  revert hC
  unfold checkNativeTableF
  split
  · intro hC
    split
    · exact checkStructProjTableF_keeps hfe h _ _ _ _ _ _ _ _ _ (hC _ (List.mem_singleton_self _))
    · exact Yields.pure h
  · intro _
    exact Yields.pure h

/-- What a native pass hands the tail: the former installed over a canonical, resolving index,
the constructors' types resolving there. -/
def PassKeeps (q : (NativePass md) (FEnv md)) : Prop :=
  q.env₁ = mkFEnv q.env₁.env ∧ Resolves q.env₁.env ∧
    ∀ c ∈ q.ctorsA, c.1.type.constsResolve q.env₁.env = true

theorem checkNativePassS_keeps (mode : CheckMode) {fe : FEnv md} (hfe : fe = mkFEnv fe.env)
    (h : Resolves fe.env) (p : NativeParts md) (isRec : Bool) :
    Yields (checkNativePassS mode fe p isRec) (fun r => PassKeeps r.1) := by
  unfold checkNativePassS
  refine Yields.bind' (checkSumIndF_resolves _ fe p.toInductiveShape
    (fun p₁ => nativeCapsAt p₁ isRec)) fun r₁ h₁ => ?_
  obtain ⟨fe₁, cvTa, p₁⟩ := r₁
  obtain ⟨hfe₁, hty⟩ := h₁
  dsimp only at hfe₁ hty
  subst hfe₁
  have hc₁ := canon_push hfe (.indInfo cvTa (nativeCapsAt p₁ isRec))
  have h₁ : Resolves (fe.push (.indInfo cvTa (nativeCapsAt p₁ isRec))).env := by
    refine h.push ⟨?_, ?_, ?_, ?_⟩
    · exact constsResolve_push ((constsResolveF_canon hfe _).symm.trans hty)
    · intro _ _ _ hc'; cases hc'
    · intro _ _ _ _ hc'; cases hc'
    · intro _ hc'; cases hc'
  try simp only []
  ybind
  refine Yields.bind' (checkSumCtorsF_resolves _ _ _ _ _ _ _ _ _ _ cvTa _) fun r hr => ?_
  obtain ⟨ctorsA, sortss⟩ := r
  try simp only []
  refine Yields.bind fun kinds => ?_
  refine Yields.pure ⟨hc₁, h₁, fun c hc => ?_⟩
  exact (constsResolveF_canon hc₁ _).symm.trans (hr c hc)

theorem checkNativeTailS_keeps (mode : CheckMode) (fe : FEnv md)
    {q : (NativePass md) (FEnv md)} (hq : PassKeeps q) :
    Yields (checkNativeTailS mode fe q) (fun fe' => Resolves fe'.env) := by
  obtain ⟨hc₁, h₁, hcs⟩ := hq
  obtain ⟨hc₂, h₂, hC₂⟩ := consSumCtorsF_keeps hc₁ h₁ q.p.nP q.ctorsA hcs
  unfold checkNativeTailS
  try apply Yields.letFun
  refine Yields.ofDecCases (fun _ => ?elim) (fun _ => Yields.ofThrowBind)
  case elim =>
  ybind
  refine Yields.bind fun _isorts => ?_
  try simp only []
  try ylet
  split
  case isFalse => exact Yields.ofThrowBind
  case isTrue hk =>
  try ylet
  split
  case isFalse => exact Yields.ofThrowBind
  case isTrue _ =>
  ybind
  refine Yields.bind' (checkNativeRecF_resolves _ (consSumCtorsF q.p.nP q.ctorsA q.env₁) q.p q.cvTa
    q.ctorsA) fun r₃ h₃ => ?_
  obtain ⟨cvRa, rhss⟩ := r₃
  obtain ⟨hnR, htyR, hrhs⟩ := h₃
  try simp only [] at hnR htyR hrhs
  try simp only []
  generalize hfe₂ : consSumCtorsF q.p.nP q.ctorsA q.env₁ = fe₂ at hc₂ h₂ hC₂ htyR hrhs ⊢
  have hc₃ := canon_push hc₂ (.recInfo cvRa q.p.majorIdx q.p.rulePrefix
    (sumRules fe₂.find? cvRa.name q.p.nP q.p.majorIdx q.p.rulePrefix cvRa.type q.ctorsA rhss))
  have h₃ : Resolves (fe₂.push (.recInfo cvRa q.p.majorIdx q.p.rulePrefix
      (sumRules fe₂.find? cvRa.name q.p.nP q.p.majorIdx q.p.rulePrefix cvRa.type q.ctorsA
        rhss))).env := by
    refine h₂.push ⟨?_, ?_, ?_, ?_⟩
    · exact constsResolve_push ((constsResolveFC_canon hc₂ _).symm.trans htyR)
    · intro _ _ _ hc'; cases hc'
    · intro cv' mI rP rules hc' r hr
      cases hc'
      have hmem := sumRules_rhs_mem _ _ _ _ _ _ _ _ r hr
      have hR := (constsResolveFC_canon (canon_push hc₂ _) _).symm.trans (hrhs _ hmem)
      exact constsResolve_push_same (fe := fe₂) (c := .recInfo cvRa q.p.majorIdx q.p.rulePrefix [])
        (c' := .recInfo cvRa q.p.majorIdx q.p.rulePrefix
          (sumRules fe₂.find? cvRa.name q.p.nP q.p.majorIdx q.p.rulePrefix cvRa.type q.ctorsA rhss))
        rfl hR
    · intro _ hc'; cases hc'
  split
  case isFalse => exact Yields.ofThrowBind
  case isTrue _ =>
  exact checkNativeTableF_keeps hc₃ h₃ q.p q.ctorsA q.sortss
    (fun c hc => find_isSome_of_suffix ⟨[_], rfl⟩ (hC₂ c hc))

/-- **The native route keeps the invariant.** -/
theorem checkNativeS_keeps (mode : CheckMode) {fe : FEnv md} (hfe : fe = mkFEnv fe.env)
    (h : Resolves fe.env) (p : NativeParts md) :
    Yields (checkNativeS mode fe p) (fun fe' => Resolves fe'.env) := by
  unfold checkNativeS
  try apply Yields.letFun
  refine Yields.ofDecCases (fun _ => Yields.ofThrowBind) (fun _ => ?main)
  case main =>
  ybind
  refine Yields.bind' (checkNativePassS_keeps mode hfe h p (nativeRawRec p)) fun r hr => ?_
  obtain ⟨q, settled⟩ := r
  try simp only [] at hr
  try simp only []
  cases settled with
  | true =>
    simp only [↓reduceIte]
    exact checkNativeTailS_keeps mode fe hr
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  ybind
  refine Yields.bind' (checkNativePassS_keeps mode hfe h p (nativeIsRec q.p.kinds)) fun r' hr' => ?_
  obtain ⟨q', settled'⟩ := r'
  try simp only [] at hr'
  try simp only []
  try ylet
  split
  case isFalse => exact Yields.ofThrowBind
  case isTrue _ =>
  exact checkNativeTailS_keeps mode fe hr'

theorem nativeKeeps (mode : CheckMode) : NativeKeeps (md := md) mode :=
  fun _ hfe h p => checkNativeS_keeps mode hfe h p

/-! ## The step and the run -/

/-- **The ordinary step keeps the invariant at `pd`**: from a canonical index whose environment
resolves, every accepting `checkDeclStepC` returns one whose environment resolves. -/
def StepResolves (mode : CheckMode) (ev : Evidences md) (pd : Declaration md) : Prop :=
  ∀ (fe : FEnv md), fe = mkFEnv fe.env → Resolves fe.env →
    Yields (checkDeclStepC mode ev fe pd) (fun fe' => Resolves fe'.env)

/-- **Phase A's step keeps the invariant**, given the ordinary step keeps it at the declaration. -/
theorem annotStepC_resolves (mode : CheckMode) (ev : Evidences md) (i : Nat) {fe : FEnv md}
    (hfe : fe = mkFEnv fe.env) (h : Resolves fe.env) (pend : Array (PendingCheck md))
    (pd : Declaration md) (hord : StepResolves mode ev pd) :
    Yields (annotStepC mode ev i fe pend pd) (fun r => Resolves r.1.env) := by
  have hstep : Yields (do pure (← checkDeclStepC mode ev fe pd, pend) :
      (CheckCM md) (FEnv md × Array (PendingCheck md))) (fun r => Resolves r.1.env) :=
    Yields.bind' (hord fe hfe h) fun fe' h' => Yields.pure h'
  unfold annotStepC
  cases pd with
  | defnDecl cv value hint =>
    simp only []
    split
    · exact hstep
    · refine Yields.bind' (annotValueC_resolves mode fe cv value) fun r hr => ?_
      obtain ⟨cvA, jty, jv⟩ := r
      obtain ⟨hcv, -, hty, hv⟩ := hr
      refine Yields.pure (h.push (constResolves_push_header hfe hty (cv := cv) ?_ ?_ ?_ ?_))
      · exact hcv
      · intro cv' v hint' hc
        cases hc
        rw [← constsResolveFC_canon hfe]
        exact hv
      · intro _ _ _ _ hc; cases hc
      · intro _ hc; cases hc
  | thmDecl cv value =>
    simp only []
    ybind
    refine Yields.bind' (annotConstantValC_resolves mode fe cv) fun p hp => ?_
    obtain ⟨cvA, jty⟩ := p
    obtain ⟨hcv, -, hty⟩ := hp
    refine Yields.pure (h.push (constResolves_push_header hfe hty (cv := cv) ?_ ?_ ?_ ?_))
    · exact hcv
    · intro _ _ _ hc; cases hc
    · intro _ _ _ _ hc; cases hc
    · intro _ hc; cases hc
  | opaqueDecl cv value =>
    simp only []
    split
    · exact hstep
    · refine Yields.bind' (annotValueC_resolves mode fe cv value) fun r hr => ?_
      obtain ⟨cvA, jty, jv⟩ := r
      obtain ⟨hcv, -, hty, -⟩ := hr
      refine Yields.pure (h.push (constResolves_push_header hfe hty (cv := cv) ?_ ?_ ?_ ?_))
      · exact hcv
      · intro _ _ _ hc; cases hc
      · intro _ _ _ _ hc; cases hc
      · intro _ hc; cases hc
  | axiomDecl cv => exact hstep
  | basisDecl kind => exact hstep
  | quotDecl k cv => exact hstep
  | indDecl block nP => exact hstep

/-- **The run keeps the invariant**: an accepting phase-A run over `ds` from a canonical index
whose environment resolves ends at one whose environment resolves, given the ordinary step keeps
the invariant at each declaration of `ds`. -/
theorem installRun_resolves (mode : CheckMode) (ev : Evidences md) :
    ∀ {ds : List (Declaration md)} {p : Nat × FEnv md × Array (PendingCheck md)} {s : CState md}
      {q : Nat × FEnv md × Array (PendingCheck md)} {s' : CState md},
      InstallRun mode ev ds p s q s' → PushChain p.2.1.env p.2.1 → Resolves p.2.1.env →
      (∀ pd ∈ ds, StepResolves mode ev pd) → Resolves q.2.1.env := by
  intro ds p s q s' hrun
  induction hrun with
  | nil p s => intro _ h _; exact h
  | @cons pd ds p p₁ q s s₁ s' hstep rest ih =>
    intro hp h hord
    obtain ⟨fe₁, pend₁, rfl, hstepC⟩ := annotDeclStep_ok hstep
    have h₁ : Resolves fe₁.env :=
      annotStepC_resolves mode ev p.1 hp.canon h p.2.2 pd (hord pd List.mem_cons_self) s
        (fe₁, pend₁) _ hstepC
    obtain ⟨hp₁, -⟩ := annotStepC_push (ev := ev) mode p.1 hp p.2.2 pd s (fe₁, pend₁) _ hstepC
    exact ih (PushChain.self hp₁.canon) h₁ fun pd' hpd' => hord pd' (List.mem_cons_of_mem _ hpd')

/-- **The install pass's environment resolves**, for any declaration stream at which the
ordinary step keeps the invariant. -/
theorem installDecls_resolves {ev : Evidences .anon} {ds : Array (Declaration .anon)}
    {cfg : FoldConfig} {kenv : Env .anon} (h : installDecls ev ds cfg = .ok kenv)
    (hord : ∀ pd ∈ ds.toList, StepResolves .verified ev pd) : Resolves kenv := by
  unfold installDecls at h
  rw [← Array.foldlM_toList] at h
  cases hrun : (ds.toList.foldlM (annotDeclStep .verified ev) (0, mkFEnv Env.empty, #[]))
      { core := cfg.core } with
  | error e => rw [hrun] at h; exact nomatch h
  | ok r =>
    obtain ⟨⟨n, fe, pend⟩, s⟩ := r
    rw [hrun] at h
    obtain rfl : fe.env = kenv := Except.ok.inj h
    have hr := InstallRun.of_foldlM .verified ds.toList _ _ hrun
    exact installRun_resolves .verified ev hr (PushChain.refl _) resolves_empty hord

/-- **The ordinary step keeps the invariant at `pd`**, given the modeled route keeps it there if `pd`
takes that route. -/
theorem stepResolves_of_routes (mode : CheckMode) (ev : Evidences md) (pd : Declaration md)
    (hmod : OnModeledRoute pd → ModeledKeepsAt mode pd) : StepResolves mode ev pd :=
  fun fe hfe h => checkDeclStepC_keeps mode ev hfe h pd
    (fun _ _ p _ => checkNativeS_keeps mode hfe h p)
    (fun hon block nP hpd => hmod hon fe hfe h block nP hpd)

/-- **The install pass's environment resolves**, for any declaration stream whose blocks on the
modeled route, if any, keep the invariant. -/
theorem installDecls_resolves_of_modeled {ev : Evidences .anon} {ds : Array (Declaration .anon)}
    {cfg : FoldConfig} {kenv : Env .anon} (h : installDecls ev ds cfg = .ok kenv)
    (hmod : ∀ pd ∈ ds.toList, OnModeledRoute pd → ModeledKeepsAt .verified pd) : Resolves kenv :=
  installDecls_resolves h fun pd hpd => stepResolves_of_routes .verified ev pd (hmod pd hpd)

/-! ## The reading: `readEnv`'s environment is an install pass's -/

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact nomatch h
  | ok a => exact ⟨a, rfl, h⟩

theorem except_mapError_ok {ε ε' α : Type} {x : Except ε α} {g : ε → ε'} {a : α}
    (h : x.mapError g = .ok a) : x = .ok a := by
  cases x with
  | error e => exact nomatch h
  | ok a' => cases h; rfl

/-- `readCore`'s environment is an install pass's. -/
theorem readCore_installs
    {prelude : Ix.Kernel.RoleTable → Except String (Ix.Kernel.Reader.Prelude .anon)}
    {hash : ByteArray → _root_.Address} {binding : Ix.Kernel.Admission.Binding}
    {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
    {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : Ix.Kernel.ConstRef _root_.Address → Option Ix.Kernel.ReducibilityHint}
    {kenv : Env .anon} (h : readCore prelude hash binding limits records blobs hint = .ok kenv) :
    ∃ (ev : Evidences .anon) (ds : Array (Declaration .anon)),
      installDecls ev ds limits.fold = .ok kenv := by
  unfold readCore at h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨⟨ev, decls⟩, -, h⟩ := except_bind_ok h
  exact ⟨ev, _, except_mapError_ok h⟩

/-- **`readEnv`'s environment is an install pass's**, over some declaration stream. -/
theorem readEnv_installs {env : IxCC.Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {r : EnvReading} (h : readEnv env limits = .ok r) :
    ∃ (ev : Evidences .anon) (ds : Array (Declaration .anon)),
      installDecls ev ds limits.fold = .ok r.kenv := by
  unfold readEnv at h
  obtain ⟨p, -, h⟩ := except_bind_ok h
  unfold readPrepared at h
  obtain ⟨constants, -, h⟩ := except_bind_ok h
  obtain ⟨kenv, hk, h⟩ := except_bind_ok h
  obtain rfl := Except.ok.inj h
  exact readCore_installs (except_mapError_ok hk)

/-- **The modeled route keeps the invariant at every block that takes it**: the one hypothesis
the closure of the reading is proved under (the modeled route, `checkIndDeclSF`, is not covered
here; the bare reading would not take it). -/
def ModeledRouteKeeps : Prop :=
  ∀ pd : Declaration .anon, OnModeledRoute pd → ModeledKeepsAt .verified pd

/-- **Every reading `readEnv` returns resolves**, given the modeled route keeps the invariant. -/
theorem readEnv_resolves (hmod : ModeledRouteKeeps) {env : IxCC.Ixon.V3.Env}
    {limits : Ix.Kernel.Admission.Limits} {r : EnvReading} (h : readEnv env limits = .ok r) :
    Resolves r.kenv := by
  obtain ⟨ev, ds, hi⟩ := readEnv_installs h
  exact installDecls_resolves_of_modeled hi fun pd _ => hmod pd

/-! ## The closure conjuncts of the argument's `ReadClosed` -/

/-- **The closure conjuncts of `IxCC.Argument.ReadClosed`**: the stored types, definitions'
values, recursor rules and projection tables mention only held keys, literal-aware (`RefsInL`).
(`ReadClosed` also asks for `Nat.zero`, `Nat.succ`, `False`, `Eq` and the `Bool` constructors.) -/
def ClosedTerms (small : Env md) : Prop :=
  (∀ c ∈ small.consts, Lit.RefsInL (HeldIn small) c.toConstantVal.type) ∧
    (∀ cv value hint, ConstantInfo.defnInfo cv value hint ∈ small.consts →
      Lit.RefsInL (HeldIn small) value) ∧
    (∀ cv mI rP rules, ConstantInfo.recInfo cv mI rP rules ∈ small.consts →
      ∀ rl ∈ rules, Lit.RefsInL (HeldIn small) rl.rhs) ∧
    (∀ T i entry, small.findProj? T i = some entry → HeldIn small T → HeldIn small entry.ctor) ∧
    (∀ T i entry, small.findProj? T i = some entry → HeldIn small T →
      Lit.RefsInL (HeldIn small) entry.body)

theorem findProj_inv {env : Env md} {T : Key md} {i : Nat} {entry : ProjEntry md}
    (h : env.findProj? T i = some entry) :
    ∃ tbl, env.find? (projTableName T) = some (.projInfo tbl) ∧ tbl.entry i = entry := by
  unfold Env.findProj? at h
  split at h
  · next tbl hf =>
    split at h
    · exact ⟨tbl, hf, Option.some.inj h⟩
    · exact nomatch h
  · exact nomatch h

/-- **The invariant gives the closure conjuncts.** -/
theorem closedTerms_of_resolves {small : Env md} (h : Resolves small) : ClosedTerms small := by
  refine ⟨fun c hc => refsInL_of_constsResolve (h c hc).1,
    fun cv v hint hc => refsInL_of_constsResolve ((h _ hc).2.1 cv v hint rfl),
    fun cv mI rP rules hc rl hrl => refsInL_of_constsResolve ((h _ hc).2.2.1 cv mI rP rules rfl rl hrl),
    fun T i entry hf _ => ?_, fun T i entry hf _ => ?_⟩
  · obtain ⟨tbl, htbl, rfl⟩ := findProj_inv hf
    exact heldIn_of_find ((h _ (List.mem_of_find?_eq_some htbl)).2.2.2 tbl rfl).1
  · obtain ⟨tbl, htbl, rfl⟩ := findProj_inv hf
    have hres := ((h _ (List.mem_of_find?_eq_some htbl)).2.2.2 tbl rfl).2
    show Lit.RefsInL _ (tbl.bodies.getD i default)
    rw [Array.getD_eq_getD_getElem?]
    cases hb : tbl.bodies[i]? with
    | none => first | exact True.intro | simp [Lit.RefsInL]
    | some b =>
      obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      exact refsInL_of_constsResolve (hres _ (Array.getElem_mem hlt))

/-- **Every reading `readEnv` returns satisfies the closure conjuncts**, given the modeled route
keeps the invariant. -/
theorem readEnv_closedTerms (hmod : ModeledRouteKeeps) {env : IxCC.Ixon.V3.Env}
    {limits : Ix.Kernel.Admission.Limits} {r : EnvReading} (h : readEnv env limits = .ok r) :
    ClosedTerms r.kenv :=
  closedTerms_of_resolves (readEnv_resolves hmod h)

end IxCC.Correct.Closure
