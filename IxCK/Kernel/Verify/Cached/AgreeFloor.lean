module

public import IxCK.Kernel.Cached.Installed
import IxCK.Kernel.Verify.EnvBound
import all Init.LetFun

public section

/-!
# The trusted↔verified agreement floor

Whenever the cached driver (`IxCK/Kernel/Cached/ParsedC.lean`) at the
trusted mode and at the verified mode both **accept** a stream, the two
installed environments carry the same constants, in the same order, with
the same install skeletons — and in particular the same names and the
same count.

Because there is one driver, `checkDecls mode`, the agreement floor is
the skeleton spec proved **once, for every `mode : CheckMode`**
(`checkDecls_skels`); the agreement of any two modes is its two instances
glued by `Eq.trans` (in particular at `μP := .verified`, `μT := .trusted`).
The certification-only work the trusted mode omits (`mode.verifiedChecks`
and `mode.certs`) is invisible to the skeleton by construction — the spec
forgets everything a core computes — which is why the proof is
mode-generic without a case split.

Nothing here reasons about the cores.  The floor's whole content is
that the fold is *the same fold* at every mode, and the only work is
that this is not quite true on the nose: the inductive-block clause
installs constants under **environment-dependent guards**
(`installProjFnStep*`'s model lookup).  So the induction runs on
the *install skeleton* — exactly the data those guards read, and
nothing a core computes — and the names corollary falls out.

Two facts close the remaining branches without core reasoning:

* the direct simple-structure clause (the priority route) installs under
  guards that are the block's own (the projection bodies' scoping) or
  freshness checks, and its dispatch (`structPartsF?`) reads the index
  only through name lookups (`structNonRecF_skel`), so it runs on the
  skeleton too;
* at `.axiomDecl` the push-or-not decision is a function of the header
  name alone — the `sorryAx` record installs nothing in
  both modes, and `stdAxiomOkF` is `false` off `propext`/`choice`, so
  every other accepted axiom installs exactly one `.axiomInfo`.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

variable {ev : Evidences md}

/-! ## The kit: final-value reasoning for `CheckCM`

`CheckCM = StateT CState (Except (CheckError md))`.  The floor reads only
the *returned* environment, never the state, so the whole monadic
discipline it needs is: "`P` holds of every value this action can
return".  The bind rule then carries **no** hypothesis on the bound
action — which is what makes the long `do` blocks of the drivers
collapse to their final `pure`. -/

/-- `P` holds of every value the action can return. -/
@[expose] def Yields {α : Type} (m : (CheckCM md) α) (P : α → Prop) : Prop :=
  ∀ s a s', m s = .ok (a, s') → P a

theorem Yields.mono {α : Type} {m : (CheckCM md) α} {P Q : α → Prop}
    (h : Yields m P) (hPQ : ∀ a, P a → Q a) : Yields m Q :=
  fun s a s' hr => hPQ a (h s a s' hr)

theorem Yields.pure {α : Type} {a : α} {P : α → Prop} (h : P a) :
    Yields (Pure.pure (f := CheckCM md) a) P := by
  intro s b s' hr
  simp only [Pure.pure, StateT.pure, Except.pure] at hr
  cases hr; exact h

theorem Yields.ofThrow {α : Type} {e : CheckError md} {P : α → Prop} :
    Yields (throw e : (CheckCM md) α) P := by
  intro s a s' hr; cases hr

/-- The bind rule that carries **no** hypothesis on the bound action:
the property is about the returned value only, so the long guard
chains of the drivers collapse to their final `pure`. -/
theorem Yields.bind {α β : Type} {m : (CheckCM md) α} {f : α → (CheckCM md) β}
    {P : β → Prop} (h : ∀ a, Yields (f a) P) : Yields (m >>= f) P := by
  intro s b s' hr
  have hs : (m >>= f) s = (m s).bind (fun v => f v.1 v.2) := rfl
  cases hm : m s with
  | error e => rw [hs, hm] at hr; cases hr
  | ok v =>
    rw [hs, hm] at hr
    exact h v.1 v.2 b s' hr

/-- The bind rule that *uses* the bound action's own rule. -/
theorem Yields.bind' {α β : Type} {m : (CheckCM md) α} {f : α → (CheckCM md) β}
    {Q : α → Prop} {P : β → Prop} (hm : Yields m Q)
    (h : ∀ a, Q a → Yields (f a) P) : Yields (m >>= f) P := by
  intro s b s' hr
  have hs : (m >>= f) s = (m s).bind (fun v => f v.1 v.2) := rfl
  cases hm' : m s with
  | error e => rw [hs, hm'] at hr; cases hr
  | ok v =>
    rw [hs, hm'] at hr
    exact h v.1 (hm s v.1 v.2 hm') v.2 b s' hr

/-- Do-notation elaborates its guards through *join points*
(`have __do_jp := …`), so the clause walker needs the `letFun` rule to
step past them. -/
theorem Yields.letFun {α β : Type} {v : β} {f : β → (CheckCM md) α}
    {P : α → Prop} (h : Yields (f v) P) : Yields (letFun v f) P := h

/-- A guard's failure branch, closed without descending into the join
point it calls (which is what keeps the walk linear). -/
theorem Yields.ofThrowBind {α β : Type} {e : CheckError md} {f : α → (CheckCM md) β}
    {P : β → Prop} : Yields ((throw e : (CheckCM md) α) >>= f) P := by
  intro s b s' hr; cases hr

/-- A `Decidable` case analysis left behind when a guard's `ite` has
already been delta-expanded (`split` normalises it that way). -/
theorem Yields.ofDecRec {α : Type} {c : Prop} {d : Decidable c}
    {f : (b : Bool) → b.Reflects c → (CheckCM md) α} {P : α → Prop}
    (ha : ∀ h : ¬c, Yields (f false h) P) (hb : ∀ h : c, Yields (f true h) P) :
    Yields (Decidable.rec (motive := fun _ => (CheckCM md) α) f d) P := by
  cases d with
  | isFalse h => exact ha h
  | isTrue h => exact hb h

theorem Yields.ofDecCases {α : Type} {c : Prop} {d : Decidable c}
    {f : (b : Bool) → b.Reflects c → (CheckCM md) α} {P : α → Prop}
    (ha : ∀ h : ¬c, Yields (f false h) P) (hb : ∀ h : c, Yields (f true h) P) :
    Yields (Decidable.casesOn (motive := fun _ => (CheckCM md) α) d f) P := by
  cases d with
  | isFalse h => exact ha h
  | isTrue h => exact hb h

/-- The clause walker: step past join points and guards to the `pure`
leaves of a driver clause.

**Every `apply` runs `with_reducible`.**  At default transparency the
rules unify *vacuously* — `Bind.bind ?m ?f`, `letFun ?v ?f` and
`pure ?a` all unfold far enough to match an arbitrary action, which
makes the walk loop instead of descending.  At reducible transparency
each rule matches exactly its own head, so the walk is deterministic
and linear in the clause. -/
syntax "yields_step" : tactic
macro_rules
  | `(tactic| yields_step) => `(tactic|
      first
        | with_reducible exact Yields.ofThrowBind
        | ((with_reducible apply Yields.bind); intro)
        | with_reducible apply Yields.letFun
        | with_reducible exact Yields.ofThrow
        | ((with_reducible apply Yields.ofDecRec) <;> intro)
        | ((with_reducible apply Yields.ofDecCases) <;> intro)
        | split)

syntax "yields" : tactic
macro_rules
  | `(tactic| yields) =>
      `(tactic| all_goals (first | (yields_step; yields) | skip))

/-- One join-point step (`with_reducible`, as above). -/
syntax "ylet" : tactic
macro_rules
  | `(tactic| ylet) => `(tactic| with_reducible apply Yields.letFun)

/-- One uninformative bind step (`with_reducible`, as above). -/
syntax "ybind" : tactic
macro_rules
  | `(tactic| ybind) => `(tactic| (with_reducible apply Yields.bind); intro)

/-- The fold rule, with an abstraction `R` of the accumulator: if each
step takes `R b c` to `R b' (g c a)`, the fold takes it to
`R b' (l.foldl g c)`.  This is the shape both drivers' folds have —
the *specification* accumulator `c` is a pure function of the stream,
which is exactly how the two drivers are compared. -/
theorem Yields.foldlM_rel {α β γ : Type} {R : β → γ → Prop}
    {f : β → α → (CheckCM md) β} {g : γ → α → γ}
    (hf : ∀ b a c, R b c → Yields (f b a) (fun b' => R b' (g c a))) :
    ∀ (l : List α) (b : β) (c : γ), R b c →
      Yields (l.foldlM f b) (fun b' => R b' (l.foldl g c))
  | [], b, c, h => by
      simp only [List.foldlM_nil, List.foldl_nil]
      exact Yields.pure h
  | a :: l, b, c, h => by
      simp only [List.foldlM_cons, List.foldl_cons]
      exact Yields.bind' (hf b a c h) fun b' hb' =>
        Yields.foldlM_rel hf l b' (g c a) hb'

/-! ## The install skeleton

Exactly the data of an installed constant that the *drivers'* install
guards read.  Everything a core computes — the annotated type, the
annotated value, `IndCaps`, a rule's right-hand side and its
`plain`/`inert` fire tag — is deliberately **forgotten**: those are the
class-1/2/3 divergent data, and forgetting them is what keeps the floor
free of core reasoning. -/

/-- The install skeleton of a constant. -/
inductive InstallSkel (md : Mode) where
  | ax   (n : Key md)
  | defn (n : Key md)
  | thm  (n : Key md)
  | ind  (n : Key md)
  | ctor (n : Key md) (numParams numFields : Nat)
  | recr (n : Key md) (majorIdx rulePrefix : Nat) (ctors : List (Key md))
  | proj (n : Key md)
  deriving DecidableEq, Repr, Inhabited

/-- The declared name of a skeleton. -/
def skelName : InstallSkel md → Key md
  | .ax n | .defn n | .thm n | .ind n => n
  | .ctor n _ _ | .recr n _ _ _ | .proj n => n

/-- The skeleton of an installed constant. -/
def ciSkel : ConstantInfo md → InstallSkel md
  | .axiomInfo cv => .ax cv.name
  | .defnInfo cv _ _ => .defn cv.name
  | .thmInfo cv _ => .thm cv.name
  | .indInfo cv _ => .ind cv.name
  | .ctorInfo cv nP nF => .ctor cv.name nP nF
  | .recInfo cv mI rP rules => .recr cv.name mI rP (rules.map (·.ctor))
  | .projInfo tbl => .proj (projTableName tbl.structName)

@[simp] theorem skelName_ciSkel (ci : ConstantInfo md) :
    skelName (ciSkel ci) = ci.name := by
  cases ci <;> rfl

/-- The skeleton list of an environment (newest first, as `consts`). -/
def envSkels (env : Env md) : List (InstallSkel md) := env.consts.map ciSkel

/-- Lookup at the skeleton level. -/
def skFind? (sk : List (InstallSkel md)) (n : Key md) : Option (InstallSkel md) :=
  sk.find? (fun s => skelName s == n)

theorem skFind?_map (l : List (ConstantInfo md)) (n : Key md) :
    (l.find? (fun c => c.name == n)).map ciSkel = skFind? (l.map ciSkel) n := by
  simp only [skFind?, List.find?_map, Function.comp_def, skelName_ciSkel]

/-! ## The canonical index

Both drivers thread the index by `FEnv.push` from `mkFEnv Env.empty`,
so it is always `mkFEnv` of an environment — and then `FEnv.find?`
*is* `Env.find?` (`mkFEnv_find?`), which is what turns the drivers'
index guards into skeleton-level guards. -/

/-- The index is `mkFEnv` of an environment. -/
def Canon (fe : FEnv md) : Prop := ∃ env, fe = mkFEnv env

theorem canon_push {fe : FEnv md} (h : Canon fe) (ci : ConstantInfo md) :
    Canon (fe.push ci) := by
  obtain ⟨env, rfl⟩ := h
  exact ⟨⟨ci :: env.consts⟩, rfl⟩

theorem canon_find? {fe : FEnv md} (h : Canon fe) (n : Key md) :
    fe.find? n = fe.env.find? n := by
  obtain ⟨env, rfl⟩ := h
  exact mkFEnv_find? env n

theorem canon_empty : (Canon (md := md)) (mkFEnv Env.empty) := ⟨_, rfl⟩

/-- The floor's induction hypothesis: a canonical index whose
environment has the given skeleton list. -/
def SkelIs (fe : FEnv md) (sk : List (InstallSkel md)) : Prop :=
  Canon fe ∧ envSkels fe.env = sk

theorem SkelIs.find? {fe : FEnv md} {sk : List (InstallSkel md)} (h : SkelIs fe sk)
    (n : Key md) : (fe.find? n).map ciSkel = skFind? sk n := by
  rw [canon_find? h.1 n, ← h.2]
  exact skFind?_map _ n

theorem SkelIs.push {fe : FEnv md} {sk : List (InstallSkel md)} (h : SkelIs fe sk)
    (ci : ConstantInfo md) : SkelIs (fe.push ci) (ciSkel ci :: sk) :=
  ⟨canon_push h.1 ci, by
    show (ci :: fe.env.consts).map ciSkel = _
    rw [List.map_cons]
    exact congrArg (ciSkel ci :: ·) h.2⟩

/-- Skeleton inversion at a recursor (the one place a driver guard
reads more than a name). -/
theorem recr_of_ciSkel {ci : ConstantInfo md} {n : Key md} {mI rP : Nat}
    {cs : List (Key md)} (h : ciSkel ci = .recr n mI rP cs) :
    ∃ cv rules, ci = .recInfo cv mI rP rules ∧ cv.name = n ∧
      rules.map (·.ctor) = cs := by
  cases ci <;> simp only [ciSkel] at h <;> cases h <;>
    exact ⟨_, _, rfl, rfl, rfl⟩

/-! ## The specification fold

One pure function per driver clause, computing the skeletons the clause
installs from the declaration and the skeletons already installed.  It
is **total**: on inputs the drivers reject it is junk, and `Yields`
makes junk vacuous. -/

/-- The skeleton `checkIndMemberS`/`checkIndMemberT` installs (junk off
the two accepted member kinds — that branch throws). -/
def indMemberSkel : ConstantInfo md → InstallSkel md
  | .indInfo cv _ => .ind cv.name
  | .ctorInfo cv nP nF => .ctor cv.name nP nF
  | ci => .ax ci.name

/-- The skeleton the recursor group installs for one member (junk off
`.recInfo` — `provisionRecs*` throws there). -/
def recMemberSkel : ConstantInfo md → InstallSkel md
  | .recInfo cv mI rP rules => .recr cv.name mI rP (rules.map (·.ctor))
  | ci => .ax ci.name

/-- The member fold's specification step. -/
def indMemberSkels (sk : List (InstallSkel md)) (ci : ConstantInfo md) :
    List (InstallSkel md) := indMemberSkel ci :: sk

/-- The recursor group's specification step. -/
def recMemberSkels (sk : List (InstallSkel md)) (ci : ConstantInfo md) :
    List (InstallSkel md) := recMemberSkel ci :: sk

/-- `installProjFnStep*`'s specification: the model lookup decides. -/
def projFnStepSkels (T ctorName : Key md) (nP : Nat)
    (sk : List (InstallSkel md)) (i : Nat) : List (InstallSkel md) :=
  if (skFind? sk (projModelName T i)).isSome then
    .recr (projFnName T i) nP nP [ctorName] :: sk
  else sk

/-! The block's member classifiers.  They are *named* (rather than
inlined `match` lambdas as in the driver) for one reason: the driver's
own lambdas compile to per-declaration matcher constants, so a rewrite
with the block-shape equation `split` hands back needs a rigid head to
aim at.  Each is definitionally the driver's lambda, so the bridge is
`exact`. -/

/-- The inductive-type-former members of a block. -/
def isIndCI : ConstantInfo md → Bool
  | .indInfo _ _ => true
  | _ => false

/-- The constructor members of a block. -/
def isCtorCI : ConstantInfo md → Bool
  | .ctorInfo _ _ _ => true
  | _ => false

/-- The recursor members of a block. -/
def isRecCI : ConstantInfo md → Bool
  | .recInfo _ _ _ _ => true
  | _ => false

/-- The non-recursor members of a block. -/
def isNonRecCI : ConstantInfo md → Bool
  | .recInfo _ _ _ _ => false
  | _ => true

/-- The modeled inductive-block clause's specification. -/
def indDeclSkelsModeled (block : List (ConstantInfo md)) (sk : List (InstallSkel md)) :
    List (InstallSkel md) :=
  let base := (block.filter isRecCI).foldl recMemberSkels
    ((block.filter isNonRecCI).foldl indMemberSkels sk)
  match block.filter isIndCI, block.filter isCtorCI with
  | [.indInfo cvT _], [.ctorInfo cvC nP nF] =>
    if ctorTargetsFam cvC.type cvT.name cvT.levelParams nP nF then
      (List.range nF).foldl (projFnStepSkels cvT.name cvC.name nP) base
    else base
  | _, _ => base

/-! ### The direct simple-structure clause

The priority gate `structPartsF?` reads the block (`structPartsCore?`,
pure) and the index only through `constsResolveF` on the raw
constructor domains — skeleton-level lookups — so the dispatch is a
function of the skeleton; the direct install's own install decisions
are the projection bodies' scoping (`structProjBodies`, a function of
the annotated constructor type) plus freshness checks.
Nothing a core computes enters. -/

/-- `Expr.constsResolve` at the skeleton level (lookups through
`skFind?`). -/
def constsResolveSk (sk : List (InstallSkel md)) : Expr md → Bool
  | .bvar _ => true
  | .sort _ => true
  | .lit (.natVal _) =>
    (skFind? sk natName).isSome && (skFind? sk natZeroName).isSome &&
      (skFind? sk natSuccName).isSome
  | .lit (.strVal _) =>
    (skFind? sk natName).isSome && (skFind? sk natZeroName).isSome &&
      (skFind? sk natSuccName).isSome && (skFind? sk stringName).isSome &&
      (skFind? sk stringOfListName).isSome && (skFind? sk listName).isSome &&
      (skFind? sk listNilName).isSome && (skFind? sk listConsName).isSome &&
      (skFind? sk charName).isSome && (skFind? sk charOfNatName).isSome
  | .const n _ => (skFind? sk n).isSome
  | .fvar _ ty => constsResolveSk sk ty
  | .app f a => constsResolveSk sk f && constsResolveSk sk a
  | .lam ty body _ => constsResolveSk sk ty && constsResolveSk sk body
  | .forallE ty body _ => constsResolveSk sk ty && constsResolveSk sk body
  | .letE ty val body _ =>
    constsResolveSk sk ty && constsResolveSk sk val && constsResolveSk sk body
  | .proj s _ e => (skFind? sk s).isSome && constsResolveSk sk e

theorem SkelIs.isSome' {fe : FEnv md} {sk : List (InstallSkel md)} (h : SkelIs fe sk)
    (n : Key md) : (fe.find? n).isSome = (skFind? sk n).isSome := by
  rw [← h.find? n, Option.isSome_map]

theorem constsResolveF_skel {fe : FEnv md} {sk : List (InstallSkel md)}
    (h : SkelIs fe sk) : ∀ e : Expr md, Expr.constsResolveF fe e = constsResolveSk sk e := by
  intro e
  induction e with
  | bvar _ => rfl
  | sort _ => rfl
  | lit l =>
    cases l <;> simp only [Expr.constsResolveF, constsResolveSk, h.isSome']
  | const n us => simp only [Expr.constsResolveF, constsResolveSk, h.isSome']
  | fvar _ ty ih => simp only [Expr.constsResolveF, constsResolveSk, ih]
  | app f a ihf iha =>
    simp only [Expr.constsResolveF, constsResolveSk, ihf, iha]
  | lam ty b _ ihty ihb =>
    simp only [Expr.constsResolveF, constsResolveSk, ihty, ihb]
  | forallE ty b _ ihty ihb =>
    simp only [Expr.constsResolveF, constsResolveSk, ihty, ihb]
  | letE t v b _ iht ihv ihb =>
    simp only [Expr.constsResolveF, constsResolveSk, iht, ihv, ihb]
  | proj s _ e ihe =>
    simp only [Expr.constsResolveF, constsResolveSk, h.isSome', ihe]

/-! ### The direct sum clause

The second gate reads the index exactly as the first does — `constsResolveF`
on the raw constructor domains — and its install decisions are the block's
own; only the *number* of constants it pushes varies with the block (one
per constructor). -/

/-- The constructors' conses at the skeleton level (the first
constructor deepest, as `consSumCtors`). -/
def sumCtorSkels (nP : Nat) (cs : List (Key md × Nat)) (sk : List (InstallSkel md)) :
    List (InstallSkel md) :=
  cs.foldl (fun acc c => .ctor c.1 nP c.2 :: acc) sk

/-- The direct sum install's skeleton: the former, every constructor in
declaration order, then the generated recursor with one rule per
constructor. -/
def sumSkels (p : InductiveShape md) (sk : List (InstallSkel md)) :
    List (InstallSkel md) :=
  .recr p.cvR.name p.majorIdx p.rulePrefix (p.ctors.map (·.1.name)) ::
    sumCtorSkels p.nP (p.ctors.map fun c => (c.1.name, c.2))
      (.ind p.cvT.name :: sk)

/-- The fixpoint route's skeleton (task #210 Part A): the sum's, with
the projection table on top at a structure-like block (one
constructor, no index). -/
def nativeSkels (p : NativeParts md) (sk : List (InstallSkel md)) : List (InstallSkel md) :=
  if p.ctors.length == 1 && p.nIdx == 0 then
    .proj (projTableName p.cvT.name) :: sumSkels p.toInductiveShape sk
  else sumSkels p.toInductiveShape sk

/-! ### The uniform inductive installer

The one route below the pin (`checkBlockS`): the formers, every member's
constructors in member order, the stream's recursors in stream order, then
a projection table per structure-like member (one constructor, no index).
Every install decision is the recognised record's own, so the skeleton
list is a function of the block alone. -/

/-- A stream recursor's skeleton. -/
def recSkelOf (rc : RecShape md) : InstallSkel md :=
  .recr rc.cvR.name rc.mI rc.rP (rc.rules.map (·.ctor))

/-- The table a member installs, read off its constructor count `a`, its
field-sort-list count `b`, and its index count. -/
def tabSkel (ms : MemberShape md) (a b : Nat) : Option (InstallSkel md) :=
  if a == 1 && b == 1 && ms.nIdx == 0 then some (.proj (projTableName ms.cvT.name)) else none

/-- The formers' skeletons, in install order. -/
def blockIndSkels (p : BlockParts md) : List (InstallSkel md) :=
  p.members.map fun ms => .ind ms.cvT.name

/-- The constructors' skeletons, in install order. -/
def blockCtorSkels (p : BlockParts md) : List (InstallSkel md) :=
  (p.members.map fun ms => ms.ctors.map fun c => .ctor c.1.name p.nP c.2).flatten

/-- The tables' skeletons, in install order. -/
def blockTabSkels (p : BlockParts md) : List (InstallSkel md) :=
  p.members.filterMap fun ms => tabSkel ms ms.ctors.length ms.ctors.length

/-- The uniform install's skeleton (newest first). -/
def blockSkels (p : BlockParts md) (sk : List (InstallSkel md)) : List (InstallSkel md) :=
  (blockIndSkels p ++ blockCtorSkels p ++ p.recs.map recSkelOf ++ blockTabSkels p).reverse ++ sk

/-- The dispatch below the pin: the recogniser decides (a recognised block
is the uniform installer's, every other one declines), so the skeleton
list needs no environment at all. -/
def indDeclSkels (nP : Nat) (block : List (ConstantInfo md)) (sk : List (InstallSkel md)) :
    List (InstallSkel md) :=
  match blockParts? nP block with
  | some p => blockSkels p sk
  | none => sk

/-- The uniform route only adds skeletons. -/
theorem indDeclSkels_suffix (nP : Nat) (block : List (ConstantInfo md))
    (sk : List (InstallSkel md)) : sk <:+ indDeclSkels nP block sk := by
  unfold indDeclSkels
  split
  · exact List.suffix_append _ _
  · exact List.suffix_refl _

/-- The skeletons one declaration installs. -/
def declCSkels : Declaration md → List (InstallSkel md) → List (InstallSkel md)
  | .defnDecl cv _ _, sk => .defn cv.name :: sk
  | .thmDecl cv _, sk => .thm cv.name :: sk
  | .opaqueDecl cv _, sk =>
    if cv.name.isCompilerTrustOpaque then sk else .ax cv.name :: sk
  | .axiomDecl cv, sk =>
    -- task #293 & §7.10: `Quot.sound`, `sorryAx`, and compiler-trust axioms install nothing
    if cv.name = sorryAxName ∨ cv.name = quotSoundName ∨ cv.name.isCompilerTrustAxiom = true then sk
    else .ax cv.name :: sk
  | .basisDecl kind, sk =>
    kind.declsA.foldl (fun acc ci => ciSkel ci :: acc) sk
  -- task #293: the quotient package's `type` record installs the
  -- pinned block; its other records are members of that block
  | .quotDecl k _, sk =>
    match k with
    | .type => BasisKind.quotK.declsA.foldl (fun acc ci => ciSkel ci :: acc) sk
    | _ => sk
  | .indDecl block nP, sk =>
    -- task #293: a block the fold recognises as a pinned one installs
    -- the pin
    match basisPinHit block with
    | some kind => kind.declsA.foldl (fun acc ci => ciSkel ci :: acc) sk
    | none => indDeclSkels nP block sk

/-! ## The shared install stages

`checkConstantValF`, `checkMemberValF`, `checkIotaRule(s)F` and
`installBasisDeclF` are the *generic* stages both drivers call (they
take the engine as a `CheckerOps` record).  Their skeleton facts are
proved once. -/

theorem checkConstantValF_name (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (cv : ConstantVal md) :
    Yields (checkConstantValF ops fe cv) (fun cvA => cvA.name = cv.name) := by
  unfold checkConstantValF
  yields
  all_goals (apply Yields.pure; rfl)

theorem checkMemberValF_name (ops : (CheckerOps md) (CheckCM md))
    (blockNames : List (Key md)) (fe : FEnv md) (cv : ConstantVal md) :
    Yields (checkMemberValF ops blockNames fe cv)
      (fun cvA => cvA.name = cv.name) := by
  unfold checkMemberValF
  refine Yields.bind' (checkConstantValF_name ops fe cv) fun cvA hcvA => ?_
  yields
  all_goals (apply Yields.pure; exact hcvA)

theorem checkIotaRuleF_ctor (mode : CheckMode) (ops : (CheckerOps md) (CheckCM md))
    (fe' feSelf : FEnv md) (f : Key md → Key md) (cvName : Key md)
    (lps : List LevelParam) (tyA : Expr md) (mI rP j : Nat) (r : RecRule md) :
    Yields (checkIotaRuleF mode ops fe' feSelf f cvName lps tyA mI rP j r)
      (fun r' => r'.ctor = r.ctor) := by
  unfold checkIotaRuleF
  yields
  all_goals (apply Yields.pure; rfl)

theorem checkIotaRulesF_ctors (mode : CheckMode) (ops : (CheckerOps md) (CheckCM md))
    (fe' feSelf : FEnv md) (f : Key md → Key md) (cvName : Key md)
    (lps : List LevelParam) (tyA : Expr md) (mI rP : Nat) :
    ∀ (j : Nat) (rules : List (RecRule md)),
      Yields (checkIotaRulesF mode ops fe' feSelf f cvName lps tyA mI rP j rules)
        (fun rules' => rules'.map (·.ctor) = rules.map (·.ctor))
  | _, [] => by
      unfold checkIotaRulesF
      exact Yields.pure rfl
  | j, r :: rest => by
      unfold checkIotaRulesF
      refine Yields.bind'
        (checkIotaRuleF_ctor mode ops fe' feSelf f cvName lps tyA mI rP j r)
        fun r' hr' => ?_
      refine Yields.bind'
        (checkIotaRulesF_ctors mode ops fe' feSelf f cvName lps tyA mI rP
          (j + 1) rest) fun rest' hrest' => ?_
      apply Yields.pure
      simp [hr', hrest']

theorem installBasisDeclF_skels {fe : FEnv md} {sk : List (InstallSkel md)}
    (h : SkelIs fe sk) (ci : ConstantInfo md) :
    Yields (installBasisDeclF (m := CheckCM md) fe ci)
      (fun fe' => SkelIs fe' (ciSkel ci :: sk)) := by
  unfold installBasisDeclF
  yields
  all_goals (apply Yields.pure; exact h.push ci)

theorem SkelIs.isNone {fe : FEnv md} {sk : List (InstallSkel md)} (h : SkelIs fe sk)
    (n : Key md) : (skFind? sk n).isNone = (fe.find? n).isNone := by
  rw [← h.find? n]; cases fe.find? n <;> rfl

theorem SkelIs.isSome {fe : FEnv md} {sk : List (InstallSkel md)} (h : SkelIs fe sk)
    (n : Key md) : (skFind? sk n).isSome = (fe.find? n).isSome := by
  rw [← h.find? n]; cases fe.find? n <;> rfl

/-! ## The cached certified driver's install stages -/

theorem checkConstantValC_name (mode : CheckMode) (fe : FEnv md)
    (cv : ConstantVal md) :
    Yields (checkConstantValC mode fe cv) (fun p => p.1.name = cv.name) := by
  unfold checkConstantValC
  yields
  all_goals (apply Yields.pure; rfl)

theorem annotConstantValC_fresh (mode : CheckMode) (fe : FEnv md)
    (cv : ConstantVal md) :
    Yields (annotConstantValC mode fe cv)
      (fun p => p.1.name = cv.name ∧ fe.find? cv.name = none) := by
  unfold annotConstantValC
  yields
  all_goals exact Yields.pure ⟨rfl, Option.not_isSome_iff_eq_none.mp (by assumption)⟩

theorem annotValueC_fresh (mode : CheckMode) (fe : FEnv md) (cv : ConstantVal md)
    (value : Expr md) :
    Yields (annotValueC mode fe cv value)
      (fun r => r.1.name = cv.name ∧ fe.find? cv.name = none) := by
  unfold annotValueC
  ybind
  refine Yields.bind' (annotConstantValC_fresh mode fe cv) fun p hp => ?_
  obtain ⟨cvA, jty⟩ := p
  ybind
  exact Yields.pure hp

theorem checkDefnValC_skels (mode : CheckMode) {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (cvA : ConstantVal md)
    (jty value : Expr md) (hint : ReducibilityHint) :
    Yields (checkDefnValC mode fe cvA jty value hint)
      (fun fe' => SkelIs fe' (.defn cvA.name :: sk)) := by
  unfold checkDefnValC
  yields
  all_goals (apply Yields.pure; exact h.push _)

theorem checkThmValC_skels (mode : CheckMode) {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (cvA : ConstantVal md)
    (jty value : Expr md) :
    Yields (checkThmValC mode fe cvA jty value)
      (fun fe' => SkelIs fe' (.thm cvA.name :: sk)) := by
  unfold checkThmValC
  yields
  all_goals (apply Yields.pure; exact h.push _)

theorem checkOpaqueValC_skels (mode : CheckMode) {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (cvA : ConstantVal md)
    (jty value : Expr md) :
    Yields (checkOpaqueValC mode fe cvA jty value)
      (fun fe' => SkelIs fe' (.ax cvA.name :: sk)) := by
  unfold checkOpaqueValC
  yields
  all_goals (apply Yields.pure; exact h.push _)

theorem checkIndMemberS_skels (mode : CheckMode) (blockNames : List (Key md))
    (caps : IndCaps md) {fe : FEnv md} {sk : List (InstallSkel md)} (h : SkelIs fe sk)
    (ci : ConstantInfo md) :
    Yields (checkIndMemberS mode blockNames caps fe ci)
      (fun fe' => SkelIs fe' (indMemberSkel ci :: sk)) := by
  unfold checkIndMemberS
  ybind
  refine Yields.bind'
    (checkMemberValF_name (sharedOpsC mode fe) blockNames fe ci.toConstantVal)
    fun cvA hcvA => ?_
  cases ci with
  | indInfo cvI capsI =>
    refine Yields.pure ?_
    have := h.push (.indInfo cvA caps)
    simpa [ciSkel, indMemberSkel, hcvA, ConstantInfo.toConstantVal] using this
  | ctorInfo cvI nP nF =>
    refine Yields.pure ?_
    have := h.push (.ctorInfo cvA nP nF)
    simpa [ciSkel, indMemberSkel, hcvA, ConstantInfo.toConstantVal] using this
  | _ => exact Yields.ofThrow

/-- The skeleton a provisioned recursor triple installs. -/
def provSkel (c : ConstantVal md × Nat × Nat × List (RecRule md)) : InstallSkel md :=
  .recr c.1.name c.2.1 c.2.2.1 (c.2.2.2.map (·.ctor))

theorem provisionRecsS_spec (mode : CheckMode) (blockNames : List (Key md)) :
    ∀ (recs : List (ConstantInfo md)) (feAcc : FEnv md),
      Yields (provisionRecsS mode blockNames feAcc recs)
        (fun p => p.2.map provSkel = recs.map recMemberSkel) := by
  intro recs
  induction recs with
  | nil => intro feAcc; unfold provisionRecsS; exact Yields.pure rfl
  | cons ci rest ih =>
    intro feAcc
    unfold provisionRecsS
    cases ci with
    | recInfo cv mI rP rules =>
      ybind
      refine Yields.bind'
        (checkMemberValF_name (sharedOpsC mode feAcc) blockNames feAcc _)
        fun cvA hcvA => ?_
      refine Yields.bind' (ih _) fun q hq => ?_
      obtain ⟨feSelf, others⟩ := q
      refine Yields.pure ?_
      simp only [List.map_cons, provSkel, recMemberSkel, hcvA,
        ConstantInfo.toConstantVal] at hq ⊢
      rw [hq]
    | _ => exact Yields.ofThrow

theorem foldl_cons_map {α β : Type} (f : α → β) :
    ∀ (l : List α) (b : List β),
      l.foldl (fun acc x => f x :: acc) b = (l.map f).reverse ++ b
  | [], b => rfl
  | a :: l, b => by
      simp [foldl_cons_map f l]

theorem foldl_recMemberSkels (recs : List (ConstantInfo md))
    (sk : List (InstallSkel md)) :
    recs.foldl recMemberSkels sk = (recs.map recMemberSkel).reverse ++ sk :=
  foldl_cons_map recMemberSkel recs sk

theorem foldl_indMemberSkels (nonrecs : List (ConstantInfo md))
    (sk : List (InstallSkel md)) :
    nonrecs.foldl indMemberSkels sk = (nonrecs.map indMemberSkel).reverse ++ sk :=
  foldl_cons_map indMemberSkel nonrecs sk

theorem checkIndRecsS_skels (mode : CheckMode) (blockNames : List (Key md))
    {fe₂ : FEnv md} {sk : List (InstallSkel md)} (h : SkelIs fe₂ sk)
    (recs : List (ConstantInfo md)) :
    Yields (checkIndRecsS mode blockNames fe₂ recs)
      (fun fe' => SkelIs fe' (recs.foldl recMemberSkels sk)) := by
  unfold checkIndRecsS
  simp only []
  split
  · rename_i hemp
    have hr : recs = [] := by cases recs <;> simp_all
    subst hr
    exact Yields.pure h
  · split
    · refine Yields.bind'
        (provisionRecsS_spec mode blockNames recs fe₂) fun q hq => ?_
      obtain ⟨feSelf, checked⟩ := q
      ybind
      have hstep : ∀ (acc : FEnv md) (c : ConstantVal md × Nat × Nat × List (RecRule md))
          (sk' : List (InstallSkel md)), SkelIs acc sk' →
          Yields (do
            let rules' ← checkIotaRulesF mode (sharedOpsC mode feSelf) fe₂ feSelf
              (fun n => if blockNames.contains n then auxKey n .model else n)
              c.1.name c.1.levelParams c.1.type c.2.1 c.2.2.1 0 c.2.2.2
            pure (acc.push (.recInfo c.1 c.2.1 c.2.2.1 rules')))
            (fun acc' => SkelIs acc' (provSkel c :: sk')) := by
        intro acc c sk' hacc
        refine Yields.bind'
          (checkIotaRulesF_ctors mode (sharedOpsC mode feSelf) fe₂ feSelf _
            c.1.name c.1.levelParams c.1.type c.2.1 c.2.2.1 0 c.2.2.2)
          fun rules' hrules' => ?_
        refine Yields.pure ?_
        simpa [ciSkel, provSkel, hrules'] using hacc.push
          (.recInfo c.1 c.2.1 c.2.2.1 rules')
      refine Yields.mono
        (Yields.foldlM_rel (R := SkelIs) hstep checked fe₂ sk h)
        fun fe' hfe' => ?_
      rw [foldl_recMemberSkels]
      simp only [foldl_cons_map] at hfe'
      simp only [show checked.map provSkel = recs.map recMemberSkel from hq] at hfe'
      exact hfe'
    · exact Yields.ofThrowBind

theorem checkProjFnS_skels (mode : CheckMode) {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (T ctorName : Key md)
    (lps : List LevelParam) (nP nF i : Nat) :
    Yields (checkProjFnS mode fe T ctorName lps nP nF i)
      (fun fe' => SkelIs fe' (.recr (projFnName T i) nP nP [ctorName] :: sk)) := by
  unfold checkProjFnS
  yields
  all_goals (apply Yields.pure; exact h.push _)

theorem installProjFnStepS_skels (mode : CheckMode) {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (T ctorName : Key md)
    (lps : List LevelParam) (nP nF i : Nat) :
    Yields (installProjFnStepS mode T ctorName lps nP nF fe i)
      (fun fe' => SkelIs fe' (projFnStepSkels T ctorName nP sk i)) := by
  unfold installProjFnStepS projFnStepSkels
  rw [h.isSome (projModelName T i)]
  split <;> rename_i hb
  · ybind
    exact checkProjFnS_skels mode h T ctorName lps nP nF i
  · exact Yields.pure h

/-! ## The direct simple-structure install's skeleton

Every stage's install decision is the block's own or a freshness
check; the stored constants' names are the block's (`checkConstantValF`
keeps the name). -/

theorem checkStructProjTableF_skels {w : StructWalkers md} {fe : FEnv md} {sk : List (InstallSkel md)}
    (h : SkelIs fe sk) (T C : Key md) (lps : List LevelParam) (nP nF : Nat)
    (resSort : Level) (guards : List Level) (off : Nat) (cvCa : ConstantVal md) :
    Yields (checkStructProjTableF (m := CheckCM md) w T C lps nP nF resSort guards
        off cvCa fe)
      (fun fe' => SkelIs fe' (.proj (projTableName T) :: sk)) := by
  unfold checkStructProjTableF
  yields
  all_goals (refine Yields.pure ?_; exact h.push _)

/-- The members-then-recursors phase, shared by both arms of
`checkIndDeclSF`'s block match. -/
theorem indBase_skels (mode : CheckMode) (blockNames : List (Key md))
    (caps : IndCaps md) {fe : FEnv md} {sk : List (InstallSkel md)} (h : SkelIs fe sk)
    (nonrecs recs : List (ConstantInfo md)) :
    Yields (do
        let fe₂ ← nonrecs.foldlM (checkIndMemberS mode blockNames caps) fe
        checkIndRecsS mode blockNames fe₂ recs)
      (fun fe' => SkelIs fe'
        (recs.foldl recMemberSkels (nonrecs.foldl indMemberSkels sk))) := by
  refine Yields.bind'
    (Yields.foldlM_rel (R := SkelIs) (g := indMemberSkels)
      (fun acc ci sk' hacc => checkIndMemberS_skels mode blockNames caps hacc ci)
      nonrecs fe sk h) fun fe₂ h₂ => ?_
  exact checkIndRecsS_skels mode blockNames h₂ recs

theorem checkIndDeclSF_skels (mode : CheckMode) {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (block : List (ConstantInfo md)) :
    Yields (checkIndDeclSF mode fe block)
      (fun fe' => SkelIs fe' (indDeclSkelsModeled block sk)) := by
  unfold checkIndDeclSF indDeclSkelsModeled
  simp only []
  split
  case isFalse => exact Yields.ofThrowBind
  case isTrue =>
    split
    case h_1 cvT capsT cvC nP nF hI hC =>
      have hI' : block.filter isIndCI = [ConstantInfo.indInfo cvT capsT] := hI
      have hC' : block.filter isCtorCI = [ConstantInfo.ctorInfo cvC nP nF] := hC
      rw [hI', hC']
      simp only []
      ybind
      refine Yields.bind'
        (Yields.foldlM_rel (R := SkelIs) (g := indMemberSkels)
          (fun acc ci sk' hacc =>
            checkIndMemberS_skels mode _ _ hacc ci) _ fe sk h)
        fun fe₂ h₂ => ?_
      refine Yields.bind' (checkIndRecsS_skels mode _ h₂ _) fun fe₃ h₃ => ?_
      split
      case isFalse => exact Yields.ofThrowBind
      case isTrue =>
        split
        case isFalse => exact Yields.ofThrowBind
        case isTrue =>
          -- the projection phase runs on structure-like blocks only:
          -- a decision of the block's own
          -- constructor type, so the skeleton spec computes it
          by_cases hsl : ctorTargetsFam cvC.type cvT.name cvT.levelParams
              nP nF = true
          · simp only [if_pos hsl]
            exact Yields.foldlM_rel (R := SkelIs)
              (g := projFnStepSkels cvT.name cvC.name nP)
              (fun acc i sk' hacc =>
                installProjFnStepS_skels mode hacc cvT.name cvC.name
                  cvT.levelParams nP nF i) (List.range nF) fe₃ _ h₃
          · simp only [if_neg hsl]
            exact Yields.pure (P := fun fe' => SkelIs fe' _) h₃
    case h_2 hne =>
      split
      case h_1 cvT capsT cvC nP nF hI hC =>
        exact absurd hC (hne cvT capsT cvC nP nF hI)
      case h_2 => exact indBase_skels mode _ _ h _ _

/-! ## The direct sum install's skeleton

Same shape as the structure route's, with the constructor stage run
over a list: the stored constructors' names and field counts are the
block's (`checkConstantValF` keeps the name, the stage keeps the
count), and the generated recursor's rules are one per constructor, so
the rule-name list the skeleton records is the block's own. -/

/-- The former's telescope stage keeps the block's name (task #195):
the checked constant is the input or a re-check at the block's own
header. -/
theorem checkSumTeleF_name (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (cv : ConstantVal md) (n : Nat) (cvTa₀ : ConstantVal md) :
    Yields (checkSumTeleF ops fe cv n cvTa₀)
      (fun r => r.1.name = cvTa₀.name ∨ r.1.name = cv.name) := by
  unfold checkSumTeleF
  split
  · exact Yields.pure (Or.inl rfl)
  · ybind
    refine Yields.bind' (checkConstantValF_name ops fe _) fun cvTa hn => ?_
    exact Yields.pure (Or.inr hn)

theorem checkSumIndF_skels {fe : FEnv md} {sk : List (InstallSkel md)}
    (h : SkelIs fe sk) (ops : (CheckerOps md) (CheckCM md)) (p : InductiveShape md)
    (capsOf : InductiveShape md → IndCaps md) :
    Yields (checkSumIndF ops fe p capsOf)
      (fun r => SkelIs r.1 (.ind p.cvT.name :: sk) ∧ ∃ s, r.2.2 = p.withSort s) := by
  unfold checkSumIndF
  refine Yields.bind' (checkConstantValF_name ops fe p.cvT) fun cvTa₀ hn₀ => ?_
  refine Yields.bind' (checkSumTeleF_name ops fe p.cvT _ cvTa₀) fun r hn => ?_
  obtain ⟨cvTa, s⟩ := r
  have hn' : cvTa.name = p.cvT.name := by
    rcases hn with h1 | h1
    · exact h1.trans hn₀
    · exact h1
  yields
  all_goals
    (refine Yields.pure ⟨?_, s, rfl⟩
     have := h.push (.indInfo cvTa (capsOf (p.withSort s)))
     simpa [ciSkel, hn'] using this)

/-- The normalisation stores a constant of the declared name (task
#210 Part D). -/
theorem normCtorValF_name (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md) (T : Key md) (nP nF : Nat)
    (cvC cvCa : ConstantVal md) (hn : cvCa.name = cvC.name) :
    Yields (normCtorValF ops fe T nP nF cvC cvCa) (fun r => r.name = cvC.name) := by
  unfold normCtorValF
  yields
  all_goals (dsimp only; split)
  all_goals first
    | (apply Yields.pure; exact hn)
    | exact Yields.mono (checkConstantValF_name ops fe _) (fun _ h => h)

theorem checkSumCtorF_name (ops : (CheckerOps md) (CheckCM md)) (fe₀ fe : FEnv md)
    (T : Key md) (lps : List LevelParam) (nP nIdx : Nat) (rs : Level) (isProp large : Bool)
    (cvC : ConstantVal md) (nF : Nat) (cvTa : ConstantVal md) :
    Yields (checkSumCtorF ops fe₀ fe T lps nP nIdx rs isProp large cvC nF cvTa)
      (fun r => r.1.name = cvC.name) := by
  unfold checkSumCtorF
  refine Yields.bind' (checkConstantValF_name ops fe cvC) fun cvCa₀ hn₀ => ?_
  refine Yields.bind' (normCtorValF_name ops fe T nP nF cvC cvCa₀ hn₀) fun cvCa hn => ?_
  yields
  all_goals (apply Yields.pure; exact hn)

/-- The constructor list's names and field counts are the block's, and
the field-sort lists come one per constructor (task #210 Part A). -/
theorem checkSumCtorsF_names (ops : (CheckerOps md) (CheckCM md)) (fe₀ fe : FEnv md)
    (T : Key md) (lps : List LevelParam) (nP nIdx : Nat) (rs : Level) (isProp large : Bool)
    (cvTa : ConstantVal md) :
    ∀ (cs : List (ConstantVal md × Nat)),
      Yields (checkSumCtorsF ops fe₀ fe T lps nP nIdx rs isProp large cvTa cs)
        (fun r => r.1.map (fun c => (c.1.name, c.2))
          = cs.map (fun c => (c.1.name, c.2)) ∧ r.2.length = cs.length)
  | [] => Yields.pure ⟨rfl, rfl⟩
  | c :: cs => by
    unfold checkSumCtorsF
    refine Yields.bind' (checkSumCtorF_name ops fe₀ fe T lps nP nIdx rs isProp
      large c.1 c.2 cvTa) fun q hn => ?_
    obtain ⟨cvCa, sorts⟩ := q
    refine Yields.bind' (checkSumCtorsF_names ops fe₀ fe T lps nP nIdx rs isProp
      large cvTa cs) fun rest hrest => ?_
    obtain ⟨rest, srest⟩ := rest
    have hn' : cvCa.name = c.1.name := hn
    exact Yields.pure ⟨by simp [hn', hrest.1], by simpa using hrest.2⟩

/-- The constructors' conses at the skeleton level. -/
theorem consSumCtorsF_skels (nP : Nat) :
    ∀ {ctorsA : List (ConstantVal md × Nat)} {fe : FEnv md} {sk : List (InstallSkel md)},
      SkelIs fe sk →
      SkelIs (consSumCtorsF nP ctorsA fe)
        (sumCtorSkels nP (ctorsA.map fun c => (c.1.name, c.2)) sk)
  | [], _, _, h => h
  | c :: cs, fe, sk, h => by
    have hstep := consSumCtorsF_skels nP (ctorsA := cs)
      (h.push (.ctorInfo c.1 nP c.2))
    simpa [consSumCtorsF, sumCtorSkels, ciSkel] using hstep

/-- The stored rules are one per constructor, in constructor order. -/
theorem sumRules_map_ctor (find? : Key md → Option (ConstantInfo md))
    (recName : Key md) (nP mI rP : Nat) (recTy : Expr md) :
    ∀ {ctorsA : List (ConstantVal md × Nat)} {rhss : List (Expr md)},
      rhss.length = ctorsA.length →
      (sumRules find? recName nP mI rP recTy ctorsA rhss).map (·.ctor)
        = ctorsA.map (·.1.name)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | c :: cs, rhs :: rhss, h => by
    simp only [sumRules, List.map_cons, List.cons.injEq, true_and,
      recRuleBits_ctor]
    exact sumRules_map_ctor find? recName nP mI rP recTy (by simpa using h)

/-! ### The direct recursive install (task #188) -/

/-- The generators' constructor list is one entry per constructor
when the kinds are one list per constructor (a local twin of
`Ix.Kernel.nativeCtors4_length`, `IxCK/Kernel/Verify/Inductives/FixWF.lean`: this
floor imports no direct-route verification). -/
private theorem nativeCtors4_length' {ctorsA : List (ConstantVal md × Nat)}
    {kinds : List (List RecFieldKind)} (h : ctorsA.length = kinds.length) :
    (nativeCtors4 ctorsA kinds).length = ctorsA.length := by
  simp [nativeCtors4, List.length_zipWith, h]

theorem checkNativeRulesF_len {w : StructWalkers md} (fe : FEnv md)
    (rlps : List LevelParam) (T : Key md) (lps : List LevelParam) (elim : LevelParam) (large : Bool)
    (nP nIdx : Nat) (tty : Expr md) (ctors : List (Key md × Nat × Expr md × List Nat))
    (recC : Key md) (rlvls : List Level) :
    ∀ (k j : Nat),
      Yields (checkNativeRulesF (m := CheckCM md) w fe rlps T lps elim large nP nIdx tty ctors
          recC rlvls k j)
        (fun rhss => rhss.length = k)
  | 0, _ => Yields.pure rfl
  | k + 1, j => by
    unfold checkNativeRulesF
    refine Yields.bind fun rhs => ?_
    try ylet
    split
    case isTrue =>
      refine Yields.bind' (checkNativeRulesF_len fe rlps T lps elim large
        nP nIdx tty ctors recC rlvls k (j + 1)) fun rest hrest => ?_
      exact Yields.pure (by simp [hrest])
    case isFalse => exact Yields.ofThrowBind

/-- The recursor stage stores the generated recursor at the stream's
name, with one rule per generator entry. -/
theorem checkNativeRecF_yields (ops : (CheckerOps md) (CheckCM md)) {w : StructWalkers md} (fe : FEnv md)
    (p : NativeParts md) (cvTa : ConstantVal md)
    (ctorsA : List (ConstantVal md × Nat)) :
    Yields (checkNativeRecF ops w fe p cvTa ctorsA)
      (fun r => r.1.name = p.cvR.name ∧
        r.2.length = (nativeCtors4 ctorsA p.kinds).length) := by
  unfold checkNativeRecF
  -- the recursor pin (task #220): two guards, each throwing
  refine Yields.letFun ?_
  refine Yields.ofDecCases (fun _ => Yields.ofThrowBind) (fun _ => ?_)
  try simp only []
  refine Yields.letFun ?_
  refine Yields.ofDecCases (fun _ => Yields.ofThrowBind) (fun _ => ?_)
  try simp only []
  refine Yields.bind fun cvRi => ?_
  refine Yields.bind fun recTy => ?_
  try ylet
  split
  case isFalse => exact Yields.ofThrowBind
  case isTrue =>
  refine Yields.bind fun _sty => ?_
  refine Yields.bind fun _u => ?_
  refine Yields.bind fun b => ?_
  try ylet
  split
  case isFalse => exact Yields.ofThrowBind
  case isTrue =>
  try simp only []
  refine Yields.bind' (checkNativeRulesF_len _ p.cvR.levelParams
    p.cvT.name p.cvT.levelParams p.elim p.large p.nP p.nIdx cvTa.type
    (nativeCtors4 ctorsA p.kinds) p.cvR.name (p.cvR.levelParams.map .param)
    (nativeCtors4 ctorsA p.kinds).length 0)
    fun rhss hrhss => ?_
  exact Yields.pure ⟨rfl, by simpa using hrhss⟩

/-- The table stage of the fixpoint route at the skeleton level (task
#210 Part A): the table's skeleton at a structure-like block, nothing
otherwise — decided by the block's constructor count and index count,
since the annotated constructor list and the sort lists are one per
constructor. -/
theorem checkNativeTableF_skels {w : StructWalkers md} {fe : FEnv md} {sk : List (InstallSkel md)}
    (h : SkelIs fe sk) (p : NativeParts md) (ctorsA : List (ConstantVal md × Nat))
    (sortss : List (List Level)) (hlen : ctorsA.length = p.ctors.length)
    (hlenS : sortss.length = p.ctors.length) :
    Yields (checkNativeTableF (m := CheckCM md) w p ctorsA sortss fe)
      (fun fe' => SkelIs fe' (if p.ctors.length == 1 && p.nIdx == 0 then
        .proj (projTableName p.cvT.name) :: sk else sk)) := by
  match ctorsA, sortss, hlen, hlenS with
  | [cA], [sorts], hlen, _ =>
    simp only [checkNativeTableF]
    have h1 : (p.ctors.length == 1) = true := by simp [← hlen]
    by_cases hi : (p.nIdx == 0) = true
    · rw [if_pos hi]
      simp only [h1, hi, Bool.and_self, if_true]
      exact checkStructProjTableF_skels h _ _ _ _ _ _ _ _ _
    · rw [if_neg hi]
      simp only [h1, hi, Bool.and_false]
      exact Yields.pure h
  | [], _, hlen, _ =>
    simp only [checkNativeTableF]
    have h1 : (p.ctors.length == 1) = false := by simp [← hlen]
    simp only [h1, Bool.false_and]
    exact Yields.pure h
  | _ :: _ :: _, _, hlen, _ =>
    simp only [checkNativeTableF]
    have h1 : (p.ctors.length == 1) = false := by simp [← hlen]
    simp only [h1, Bool.false_and]
    exact Yields.pure h
  | [_], [], hlen, hlenS => simp at hlen hlenS; omega
  | [_], _ :: _ :: _, hlen, hlenS => simp at hlen hlenS; omega

/-- One pass (task #268): the former's skeleton, the record's shape
(the sort read), the constructors by name and field count. -/
theorem checkNativePassS_skels (mode : CheckMode) {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (p : NativeParts md) (isRec : Bool) :
    Yields (checkNativePassS mode fe p isRec)
      (fun r => SkelIs r.1.env₁ (.ind r.1.p.cvT.name :: sk) ∧
        (∃ s, r.1.p.toInductiveShape = p.toInductiveShape.withSort s) ∧
        r.1.ctorsA.map (fun c => (c.1.name, c.2)) = r.1.p.ctors.map (fun c => (c.1.name, c.2)) ∧
        r.1.sortss.length = r.1.p.ctors.length) := by
  unfold checkNativePassS
  refine Yields.bind' (checkSumIndF_skels h _ p.toInductiveShape
    (fun p₁ => nativeCapsAt p₁ isRec)) fun r₁ h₁ => ?_
  obtain ⟨fe₁, cvTa, p₁⟩ := r₁
  obtain ⟨h₁, s, hps⟩ := h₁
  try simp only [] at hps
  subst hps
  try simp only []
  ybind
  refine Yields.bind' (checkSumCtorsF_names _ fe₁ fe₁ _ _ _ _ _ _ _ cvTa _) fun r hr => ?_
  obtain ⟨ctorsA, sortss⟩ := r
  obtain ⟨hns, hlenS⟩ := hr
  try simp only []
  refine Yields.bind fun kinds => ?_
  refine Yields.pure ⟨h₁, ⟨s, rfl⟩, hns, hlenS⟩

/-- The install after the pass: the sum's skeleton with the table at a
structure-like block. -/
theorem checkNativeTailS_skels (mode : CheckMode) {fe : FEnv md}
    {sk : List (InstallSkel md)} {q : (NativePass md) (FEnv md)}
    (h₁ : SkelIs q.env₁ (.ind q.p.cvT.name :: sk))
    (hns : q.ctorsA.map (fun c => (c.1.name, c.2)) = q.p.ctors.map (fun c => (c.1.name, c.2)))
    (hlenS : q.sortss.length = q.p.ctors.length) :
    Yields (checkNativeTailS mode fe q) (fun fe' => SkelIs fe' (nativeSkels q.p sk)) := by
  unfold checkNativeTailS
  -- the elimination restriction, on the completed record
  try apply Yields.letFun
  refine Yields.ofDecCases (fun _ => ?elim) (fun _ => ?elimBad)
  case elimBad => exact Yields.ofThrowBind
  case elim =>
  ybind
  -- the index binders' sorts (read, not compared)
  refine Yields.bind fun _isorts => ?_
  try simp only []
  -- the field kinds, re-checked
  try ylet
  split
  case isFalse => exact Yields.ofThrowBind
  case isTrue hk =>
  -- the stream's rules against the generated ones
  try ylet
  split
  case isFalse => exact Yields.ofThrowBind
  case isTrue _ =>
  ybind
  refine Yields.bind' (checkNativeRecF_yields _ _ q.p q.cvTa q.ctorsA)
    fun r₃ h₃ => ?_
  obtain ⟨cvRa, rhss⟩ := r₃
  obtain ⟨hnR, hlen⟩ := h₃
  try simp only [] at hnR hlen
  try simp only []
  have hctors : q.ctorsA.map (·.1.name) = q.p.ctors.map (·.1.name) := by
    have := congrArg (List.map Prod.fst) hns
    simpa [List.map_map, Function.comp_def] using this
  have hlenA : q.ctorsA.length = q.p.kinds.length := by
    simp only [nativeFieldsOkF, Bool.and_eq_true, beq_iff_eq] at hk
    exact hk.1
  have hlenC : q.ctorsA.length = q.p.ctors.length := by
    have := congrArg List.length hns
    simpa using this
  have hlen' : rhss.length = q.ctorsA.length := by
    rw [hlen, nativeCtors4_length' hlenA]
  have hbase : SkelIs (consSumCtorsF q.p.nP q.ctorsA q.env₁)
      (sumCtorSkels q.p.nP (q.p.ctors.map fun c => (c.1.name, c.2))
        (.ind q.p.cvT.name :: sk)) := by
    have hcs := consSumCtorsF_skels q.p.nP (ctorsA := q.ctorsA) h₁
    rwa [hns] at hcs
  have hpush := hbase.push (.recInfo cvRa q.p.majorIdx q.p.rulePrefix
    (sumRules (consSumCtorsF q.p.nP q.ctorsA q.env₁).find? cvRa.name
      q.p.nP q.p.majorIdx q.p.rulePrefix cvRa.type q.ctorsA rhss))
  have hpush' : SkelIs (consSumCtorsF q.p.nP q.ctorsA q.env₁ |>.push (.recInfo cvRa q.p.majorIdx
      q.p.rulePrefix (sumRules (consSumCtorsF q.p.nP q.ctorsA q.env₁).find? cvRa.name
        q.p.nP q.p.majorIdx q.p.rulePrefix cvRa.type q.ctorsA rhss)))
      (sumSkels q.p.toInductiveShape sk) := by
    simpa [ciSkel, sumSkels, hnR, sumRules_map_ctor _ _ _ _ _ _ hlen',
      hctors] using hpush
  -- the projection table at a structure-like block (task #210 Part A)
  split
  case isFalse => exact Yields.ofThrowBind
  case isTrue _ =>
  refine Yields.mono (checkNativeTableF_skels hpush' q.p q.ctorsA q.sortss hlenC hlenS) ?_
  intro fe' h'
  unfold nativeSkels
  simpa [sumSkels] using h'

/-- The completed record's skeleton is the recognised one's: the sort
the former read is not in it. -/
theorem nativeSkels_withSort {p q : NativeParts md} {s : Level}
    (hq : q.toInductiveShape = p.toInductiveShape.withSort s) (sk : List (InstallSkel md)) :
    nativeSkels q sk = nativeSkels p sk := by
  have hc : q.ctors = p.ctors := by
    show q.toInductiveShape.ctors = p.toInductiveShape.ctors
    rw [hq]; rfl
  have hi : q.nIdx = p.nIdx := by
    show q.toInductiveShape.nIdx = p.toInductiveShape.nIdx
    rw [hq]; rfl
  have hT : q.cvT = p.cvT := by
    show q.toInductiveShape.cvT = p.toInductiveShape.cvT
    rw [hq]; rfl
  unfold nativeSkels
  rw [hc, hi, hT, hq]
  simp [sumSkels]

theorem checkNativeS_skels (mode : CheckMode) {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (p : NativeParts md) :
    Yields (checkNativeS mode fe p)
      (fun fe' => SkelIs fe' (nativeSkels p sk)) := by
  unfold checkNativeS
  -- the front guard: the distinct constructor names
  try apply Yields.letFun
  refine Yields.ofDecCases (fun _ => ?dupBad) (fun _ => ?main)
  case dupBad => exact Yields.ofThrowBind
  case main =>
  ybind
  -- the pass at the syntactic reading, and again where it overshot
  -- (task #268)
  refine Yields.bind' (checkNativePassS_skels mode h p (nativeRawRec p)) fun r hr => ?_
  obtain ⟨q, settled⟩ := r
  obtain ⟨h₁, ⟨s, hq⟩, hns, hlenS⟩ := hr
  try simp only [] at h₁ hq hns hlenS
  try simp only []
  cases settled with
  | true =>
    simp only [↓reduceIte]
    refine Yields.mono (checkNativeTailS_skels mode h₁ hns hlenS) ?_
    intro fe' h'
    rwa [nativeSkels_withSort hq] at h'
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  ybind
  refine Yields.bind' (checkNativePassS_skels mode h p (nativeIsRec q.p.kinds)) fun r' hr' => ?_
  obtain ⟨q', settled'⟩ := r'
  obtain ⟨h₁', ⟨s', hq'⟩, hns', hlenS'⟩ := hr'
  try simp only [] at h₁' hq' hns' hlenS'
  try simp only []
  try ylet
  split
  case isFalse => exact Yields.ofThrowBind
  case isTrue _ =>
  refine Yields.mono (checkNativeTailS_skels mode h₁' hns' hlenS') ?_
  intro fe' h'
  rwa [nativeSkels_withSort hq'] at h'

/-! ### The uniform install's skeleton -/

/-- A guard whose condition mentions a `have`-bound value: `split` cannot
abstract it, but unification sees through the binders. -/
theorem Yields.ite' {α : Type} {c : Prop} [Decidable c] {a b : (CheckCM md) α}
    {P : α → Prop} (ha : c → Yields a P) (hb : ¬c → Yields b P) :
    Yields (ite c a b) P := by
  by_cases hc : c
  · rw [if_pos hc]; exact ha hc
  · rw [if_neg hc]; exact hb hc

theorem Yields.dite' {α : Type} {c : Prop} [Decidable c] {a : c → (CheckCM md) α}
    {b : ¬c → (CheckCM md) α} {P : α → Prop} (ha : ∀ hc, Yields (a hc) P)
    (hb : ∀ hc, Yields (b hc) P) : Yields (dite c a b) P := by
  by_cases hc : c
  · rw [dif_pos hc]; exact ha hc
  · rw [dif_neg hc]; exact hb hc

/-- The clause walker with informative steps: at each bind, first try the
given rules (`Yields.bind'` against each, `with_reducible` as above), then
the guards through `have` binders, then an ordinary step. -/
syntax "ystep_u" "[" term,+ "]" : tactic
macro_rules
  | `(tactic| ystep_u [$t]) => `(tactic| first
      | ((with_reducible refine Yields.bind' ($t) (fun _ _ => ?_)))
      | ((with_reducible apply Yields.ite') <;> intro)
      | ((with_reducible apply Yields.dite') <;> intro)
      | yields_step)
  | `(tactic| ystep_u [$t, $ts,*]) => `(tactic| first
      | ((with_reducible refine Yields.bind' ($t) (fun _ _ => ?_)))
      | ystep_u [$ts,*])

syntax "yields_u" "[" term,+ "]" : tactic
macro_rules
  | `(tactic| yields_u [$ts,*]) =>
      `(tactic| all_goals (first | (ystep_u [$ts,*]; yields_u [$ts,*]) | skip))

theorem Yields.pure_bind {α β : Type} {a : α} {f : α → (CheckCM md) β} {P : β → Prop}
    (h : Yields (f a) P) : Yields (Pure.pure (f := CheckCM md) a >>= f) P :=
  fun s b s' hr => h s b s' hr

/-- A hypothesis-free form of a rule that needs one about the input. -/
theorem Yields.forall_intro {α β : Type} {m : (CheckCM md) α} {R : β → Prop}
    {Q : β → α → Prop} (h : ∀ b, R b → Yields m (Q b)) :
    Yields m (fun a => ∀ b, R b → Q b a) :=
  fun s a s' hr b hb => h b hb s a s' hr

/-! #### Pushes, in list form -/

theorem skelIs_pushAll : ∀ (L : List (ConstantInfo md)) (fe : FEnv md)
    (sk : List (InstallSkel md)), SkelIs fe sk →
      SkelIs (FEnv.pushAll L fe) ((L.map ciSkel).reverse ++ sk)
  | [], _, _, h => by simpa [FEnv.pushAll] using h
  | ci :: L, fe, sk, h => by
    have := skelIs_pushAll L _ _ (h.push ci)
    simpa [FEnv.pushAll] using this

theorem consBlockIndsF_skels (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvs : List (ConstantVal md)) (i : Nat) (fe : FEnv md) (sk : List (InstallSkel md)),
      SkelIs fe sk →
      SkelIs (consBlockIndsF p₁ isRec cvs i fe)
        ((cvs.map fun cv => InstallSkel.ind cv.name).reverse ++ sk)
  | [], _, _, _, h => by simpa [consBlockIndsF] using h
  | cv :: cvs, i, fe, sk, h => by
    have := consBlockIndsF_skels p₁ isRec cvs (i + 1) _ _
      (h.push (.indInfo cv (blockCapsAt p₁ i isRec)))
    simpa [consBlockIndsF, ciSkel] using this

theorem consSumCtorsF_skelsL (nP : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)) (fe : FEnv md) (sk : List (InstallSkel md)),
      SkelIs fe sk →
      SkelIs (consSumCtorsF nP cs fe)
        ((cs.map fun c => InstallSkel.ctor c.1.name nP c.2).reverse ++ sk)
  | [], _, _, h => by simpa [consSumCtorsF] using h
  | c :: cs, fe, sk, h => by
    have := consSumCtorsF_skelsL nP cs _ _ (h.push (.ctorInfo c.1 nP c.2))
    simpa [consSumCtorsF, ciSkel] using this

theorem consBlockCtorsF_skels (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) (fe : FEnv md) (sk : List (InstallSkel md)),
      SkelIs fe sk →
      SkelIs (consBlockCtorsF nP css fe)
        ((css.map fun cs => cs.map fun c => InstallSkel.ctor c.1.name nP c.2).flatten.reverse
          ++ sk)
  | [], _, _, h => by simpa [consBlockCtorsF] using h
  | cs :: css, fe, sk, h => by
    have := consBlockCtorsF_skels nP css _ _ (consSumCtorsF_skelsL nP cs fe sk h)
    simpa [consBlockCtorsF] using this

/-! #### List bookkeeping -/

theorem map_zip_fst' {α β γ : Type} (g : α → γ) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length ≤ l₂.length →
      (l₁.zip l₂).map (fun x => g x.1) = l₁.map g
  | [], _, _ => rfl
  | a :: l₁, b :: l₂, h => by
    simp only [List.zip_cons_cons, List.map_cons,
      map_zip_fst' g l₁ l₂ (by simp at h; omega)]
  | _ :: _, [], h => by simp at h

theorem zip3_lens {α β : Type} :
    ∀ {ms : List (MemberShape md)} {as : List (List α)} {bs : List (List β)},
      as.map List.length = ms.map (·.ctors.length) →
      bs.map List.length = ms.map (·.ctors.length) →
      (ms.zip (as.zip bs)).map (fun x => (x.1, x.2.1.length, x.2.2.length))
        = ms.map (fun m => (m, m.ctors.length, m.ctors.length))
  | [], _, _, _, _ => rfl
  | m :: ms, a :: as, b :: bs, ha, hb => by
    simp only [List.map_cons, List.cons.injEq] at ha hb
    simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, ha.1, hb.1, true_and]
    exact zip3_lens ha.2 hb.2
  | _ :: _, [], _, ha, _ => by simp at ha
  | _ :: _, _ :: _, [], _, hb => by simp at hb

theorem ctorSkels_of_names {css : List (List (ConstantVal md × Nat))}
    {ms : List (MemberShape md)} (nP : Nat)
    (h : css.map (·.map fun c => (c.1.name, c.2))
      = ms.map (fun m => m.ctors.map fun c => (c.1.name, c.2))) :
    css.map (fun cs => cs.map fun c => InstallSkel.ctor c.1.name nP c.2)
      = ms.map (fun m => m.ctors.map fun c => InstallSkel.ctor c.1.name nP c.2) := by
  have := congrArg (List.map (List.map fun nc : Key md × Nat => InstallSkel.ctor nc.1 nP nc.2)) h
  simpa [List.map_map, Function.comp_def] using this

theorem zipLeaf {ctorsAs : List (List (ConstantVal md × Nat))}
    {sortsss : List (List (List Level))} {cvTas : List (ConstantVal md)}
    {ms : List (MemberShape md)} (hlen : cvTas.length = ms.length)
    (hc : ctorsAs.map (·.map fun c => (c.1.name, c.2))
        = (ms.zip cvTas).map (fun x => x.1.ctors.map fun c => (c.1.name, c.2)) ∧
      sortsss.map List.length = (ms.zip cvTas).map (fun x => x.1.ctors.length)) :
    ctorsAs.map (·.map fun c => (c.1.name, c.2))
        = ms.map (fun m => m.ctors.map fun c => (c.1.name, c.2)) ∧
      sortsss.map List.length = ms.map (·.ctors.length) := by
  have hle : ms.length ≤ cvTas.length := by omega
  rw [map_zip_fst' (fun m : MemberShape md => m.ctors.map fun c => (c.1.name, c.2)) ms cvTas hle,
    map_zip_fst' (fun m : MemberShape md => m.ctors.length) ms cvTas hle] at hc
  exact hc

/-! #### The formers -/

theorem checkBlockTeleF_name (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md) (nP : Nat)
    (ms : MemberShape md) :
    Yields (checkBlockTeleF ops fe nP ms) (fun r => r.1.name = ms.cvT.name) := by
  unfold checkBlockTeleF
  refine Yields.bind' (checkConstantValF_name ops fe ms.cvT) fun cvTa₀ hn₀ => ?_
  refine Yields.bind' (checkSumTeleF_name ops fe ms.cvT _ cvTa₀) fun r hn => ?_
  obtain ⟨cvTa, s⟩ := r
  have hn' : cvTa.name = ms.cvT.name := by
    rcases hn with h1 | h1
    · exact h1.trans hn₀
    · exact h1
  yields
  all_goals (apply Yields.pure; exact hn')

theorem checkBlockTelesF_names (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (nP : Nat) :
    ∀ (rest : List (MemberShape md)),
      Yields (checkBlockTelesF ops fe nP rest)
        (fun rs => rs.map (·.1.name) = rest.map (·.cvT.name))
  | [] => Yields.pure rfl
  | ms :: rest => by
    unfold checkBlockTelesF
    refine Yields.bind' (checkBlockTeleF_name ops fe nP ms) fun r hr => ?_
    refine Yields.bind' (checkBlockTelesF_names ops fe nP rest) fun rs hrs => ?_
    exact Yields.pure (by simp [hr, hrs])

theorem checkBlockIndsF_skels (ops : (CheckerOps md) (CheckCM md)) {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (p : BlockParts md) (isRec : Bool) :
    Yields (checkBlockIndsF ops fe p isRec)
      (fun r => SkelIs r.1 ((blockIndSkels p).reverse ++ sk) ∧
        r.2.1.length = p.members.length ∧ ∃ s, r.2.2 = p.toBlockShape.withSort s) := by
  unfold checkBlockIndsF
  split
  · exact Yields.ofThrow
  · next ms0 rest hm =>
    refine Yields.bind' (checkBlockTeleF_name ops fe p.nP ms0) fun r0 h0 => ?_
    obtain ⟨cvTa0, s0⟩ := r0
    refine Yields.bind' (checkBlockTelesF_names ops fe p.nP rest) fun cvs hcvs => ?_
    ybind
    apply Yields.pure
    try dsimp only at h0
    refine ⟨?_, ?_, s0, rfl⟩
    · have hn : ((cvTa0 :: cvs.map (·.1)).map fun cv => InstallSkel.ind cv.name)
          = blockIndSkels p := by
        have hc := congrArg (List.map InstallSkel.ind) hcvs
        simp only [List.map_map, Function.comp_def] at hc
        simp only [blockIndSkels, hm, List.map_cons, List.map_map, Function.comp_def, hc, h0]
      have := consBlockIndsF_skels (p.toBlockShape.withSort s0) isRec
        (cvTa0 :: cvs.map (·.1)) 0 fe sk h
      rw [hn] at this
      exact this
    · have hl := congrArg List.length hcvs
      simp only [List.length_map] at hl
      simp [hm, hl]

/-! #### The constructors -/

theorem checkBlockCtorF_name (ops : (CheckerOps md) (CheckCM md)) (w : StructWalkers md)
    (fe₀ fe₁ : FEnv md) (p : BlockShape md) (ms : MemberShape md) (cvTa cvC : ConstantVal md)
    (nF : Nat) :
    Yields (checkBlockCtorF ops w fe₀ fe₁ p ms cvTa cvC nF) (fun r => r.1.name = cvC.name) := by
  unfold checkBlockCtorF
  refine Yields.bind' (checkConstantValF_name ops fe₁ cvC) fun cvCa hn => ?_
  yields_u [checkConstantValF_name _ _ _]
  all_goals (apply Yields.pure; exact hn)

theorem checkBlockMemberCtorsF_names (ops : (CheckerOps md) (CheckCM md))
    (w : StructWalkers md) (fe₀ fe₁ : FEnv md) (p : BlockShape md) (ms : MemberShape md)
    (cvTa : ConstantVal md) :
    ∀ (cs : List (ConstantVal md × Nat)),
      Yields (checkBlockMemberCtorsF ops w fe₀ fe₁ p ms cvTa cs)
        (fun r => r.1.map (fun c => (c.1.name, c.2)) = cs.map (fun c => (c.1.name, c.2)) ∧
          r.2.1.length = cs.length)
  | [] => Yields.pure ⟨rfl, rfl⟩
  | c :: cs => by
    unfold checkBlockMemberCtorsF
    refine Yields.bind' (checkBlockCtorF_name ops w fe₀ fe₁ p ms cvTa c.1 c.2) fun q hn => ?_
    obtain ⟨cvCa, sorts, sub⟩ := q
    refine Yields.bind' (checkBlockMemberCtorsF_names ops w fe₀ fe₁ p ms cvTa cs)
      fun r hr => ?_
    obtain ⟨rest, srest, subRest⟩ := r
    have hn' : cvCa.name = c.1.name := hn
    exact Yields.pure ⟨by simp [hn', hr.1], by simpa using hr.2⟩

theorem checkBlockCtorsF_names (ops : (CheckerOps md) (CheckCM md)) (w : StructWalkers md)
    (fe₀ fe₁ : FEnv md) (p : BlockShape md) :
    ∀ (l : List (MemberShape md × ConstantVal md)),
      Yields (checkBlockCtorsF ops w fe₀ fe₁ p l)
        (fun r => r.1.map (·.map fun c => (c.1.name, c.2))
            = l.map (fun x => x.1.ctors.map fun c => (c.1.name, c.2)) ∧
          r.2.1.map List.length = l.map (fun x => x.1.ctors.length))
  | [] => Yields.pure ⟨rfl, rfl⟩
  | (ms, cvTa) :: rest => by
    unfold checkBlockCtorsF
    refine Yields.bind' (checkBlockMemberCtorsF_names ops w fe₀ fe₁ p ms cvTa ms.ctors)
      fun q hq => ?_
    obtain ⟨ctorsA, sortss, sub⟩ := q
    refine Yields.bind' (checkBlockCtorsF_names ops w fe₀ fe₁ p rest) fun r hr => ?_
    obtain ⟨restC, restS, restSub⟩ := r
    exact Yields.pure ⟨by simp [hq.1, hr.1], by simp [hq.2, hr.2]⟩

theorem checkBlockCtorsF_namesW {ops : (CheckerOps md) (CheckCM md)} {w : StructWalkers md}
    {fe₀ fe₁ : FEnv md} {p : BlockShape md} {l : List (MemberShape md × ConstantVal md)} :
    Yields (checkBlockCtorsF ops w fe₀ fe₁ p l)
      (fun r => r.1.map (·.map fun c => (c.1.name, c.2))
          = l.map (fun x => x.1.ctors.map fun c => (c.1.name, c.2)) ∧
        r.2.1.map List.length = l.map (fun x => x.1.ctors.length)) :=
  checkBlockCtorsF_names ops w fe₀ fe₁ p l

/-- The pass: the formers' skeletons, the record's shape (the sort read
only), the constructors by name and field count, one field-sort list
per constructor. -/
theorem checkBlockPassS_skels (mode : CheckMode) {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (p₀ : BlockParts md) (isRec : Bool) :
    Yields (checkBlockPassS mode fe p₀ isRec)
      (fun q => SkelIs q.env₁ ((blockIndSkels p₀).reverse ++ sk) ∧
        q.p.members = p₀.members ∧ q.p.recs = p₀.recs ∧ q.p.nP = p₀.nP ∧
        q.ctorsAs.map (·.map fun c => (c.1.name, c.2))
          = p₀.members.map (fun ms => ms.ctors.map fun c => (c.1.name, c.2)) ∧
        q.sortsss.map List.length = p₀.members.map (·.ctors.length)) := by
  unfold checkBlockPassS
  refine Yields.bind' (checkBlockIndsF_skels _ h p₀ isRec) fun r hr => ?_
  obtain ⟨fe₁, cvTas, p₁⟩ := r
  obtain ⟨h₁, hlen, s, hp₁⟩ := hr
  try dsimp only at h₁ hlen hp₁
  subst hp₁
  dsimp only
  yields_u [checkBlockCtorsF_namesW]
  all_goals (try subst_vars)
  all_goals (apply Yields.pure; exact ⟨h₁, rfl, rfl, rfl, zipLeaf hlen (by assumption)⟩)

/-! #### The recursors -/

theorem classRecTyOk_name (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (g : ClassGen md) (k : Nat) (rc : RecShape md) (cvRi : ConstantVal md) (c : Nat) :
    Yields (classRecTyOk ops fe g k rc cvRi c) (fun cvG => cvG.name = rc.cvR.name) := by
  unfold classRecTyOk
  yields_u [checkConstantValF_name _ _ _]
  all_goals (apply Yields.pure; assumption)

theorem classRecTysOk_names (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (g : ClassGen md) (k : Nat) :
    ∀ (rcs : List (RecShape md)) (cvs : List (ConstantVal md)) (cs : List Nat),
      Yields (classRecTysOk ops fe g k rcs cvs cs)
        (fun cvGs => cvGs.map (·.name) = rcs.map (·.cvR.name) ∧ cvGs.length = cs.length)
  | rc :: rcs, cvRi :: cvs, c :: cs => by
    simp only [classRecTysOk]
    exact Yields.bind' (classRecTyOk_name ops fe g k rc cvRi c) fun x hx =>
      Yields.bind' (classRecTysOk_names ops fe g k rcs cvs cs) fun xs hxs =>
        Yields.pure (by simp [hx, hxs.1, hxs.2])
  | [], [], [] => Yields.pure ⟨rfl, rfl⟩
  | [], [], _ :: _ | [], _ :: _, [] | [], _ :: _, _ :: _ | _ :: _, [], []
  | _ :: _, [], _ :: _ | _ :: _, _ :: _, [] => Yields.ofThrow

theorem classRecTysOk_namesW {ops : (CheckerOps md) (CheckCM md)} {fe : FEnv md}
    {g : ClassGen md} {k : Nat} {rcs : List (RecShape md)} {cvs : List (ConstantVal md)}
    {cs : List Nat} :
    Yields (classRecTysOk ops fe g k rcs cvs cs)
      (fun cvGs => cvGs.map (·.name) = rcs.map (·.cvR.name) ∧ cvGs.length = cs.length) :=
  classRecTysOk_names ops fe g k rcs cvs cs

theorem classRecsRulesOk_fst (ops : (CheckerOps md) (CheckCM md)) (w : StructWalkers md)
    (feT feR : FEnv md) (g : ClassGen md) (recOf : Nat → Option (Key md)) (pw : PropWhen) :
    ∀ (cvs : List (ConstantVal md)) (cs : List Nat),
      Yields (classRecsRulesOk ops w feT feR g recOf pw cvs cs)
        (fun out => out.map (·.1) = (cvs.zip cs).map (·.1))
  | cvG :: cvs, c :: cs => by
    simp only [classRecsRulesOk]
    exact Yields.bind fun _ =>
      Yields.bind' (classRecsRulesOk_fst ops w feT feR g recOf pw cvs cs) fun xs hxs =>
        Yields.pure (by simp [hxs])
  | [], [] | [], _ :: _ | _ :: _, [] => Yields.pure (by simp)

theorem classRecsRulesOk_fstW {ops : (CheckerOps md) (CheckCM md)} {w : StructWalkers md}
    {feT feR : FEnv md} {g : ClassGen md} {recOf : Nat → Option (Key md)} {pw : PropWhen}
    {cvs : List (ConstantVal md)} {cs : List Nat} :
    Yields (classRecsRulesOk ops w feT feR g recOf pw cvs cs)
      (fun out => out.map (·.1) = (cvs.zip cs).map (·.1)) :=
  classRecsRulesOk_fst ops w feT feR g recOf pw cvs cs

theorem genRec_leaf {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    {cvGs : List (ConstantVal md)} {cs : List Nat} {rcs : List (RecShape md)}
    (h1 : cvGs.map (·.name) = rcs.map (·.cvR.name) ∧ cvGs.length = cs.length)
    (h2 : out.map (·.1) = (cvGs.zip cs).map (·.1)) :
    out.map (·.1.name) = rcs.map (·.cvR.name) := by
  have h3 : out.map (·.1) = cvGs := by
    rw [h2]; exact List.map_fst_zip (by omega)
  rw [← h1.1, ← h3, List.map_map]
  rfl

/-- The generated family carries the stream recursors' names, in stream
order (`classRecTyOk` checks `{rc.cvR with type := …}`). -/
theorem genRecCheck_names {so : ShadowOps md (CheckCM md)} {fe : FEnv md} {p : BlockShape md}
    {nestedBit sub : Bool} {params : List (Expr md)} {tbl : List (NestCtorNf md)}
    {rd : ClassRead md} {Ms : List (TargetMajor md)} {auxList : List (AuxClassEntry md)}
    {cvTas : List (ConstantVal md)} {block : List (ConstantInfo md)} :
    Yields (genRecCheck so fe p nestedBit sub params tbl rd Ms auxList cvTas block)
      (fun r => r.1.map (·.1.name) = p.recs.map (·.cvR.name)) := by
  unfold genRecCheck
  yields_u [classRecTysOk_namesW, classRecsRulesOk_fstW]
  all_goals (apply Yields.pure; exact genRec_leaf (by assumption) (by assumption))

/-- The stream recursors against the generated family: rule constructor
names, rule counts. -/
def RecsAgree :
    List (RecShape md) → List (ConstantVal md × TargetMajor md × List (Expr md)) → Prop
  | rc :: rcs, g :: gs =>
    (rc.rules.map (·.ctor) = g.2.1.ctors.map (·.1.name) ∧ rc.rules.length = g.2.2.length) ∧
      RecsAgree rcs gs
  | [], [] => True
  | _, _ => False

theorem streamRulesShape_ctors (recName : Key md) :
    ∀ (rs : List (RecRule md)) (cs : List (ConstantVal md × Nat)),
      Yields (streamRulesShape (m := CheckCM md) recName rs cs)
        (fun _ => rs.map (·.ctor) = cs.map (·.1.name))
  | [], [] => Yields.pure rfl
  | r :: rs, c :: cs => by
    simp only [streamRulesShape]
    yields
    all_goals first
      | exact Yields.ofThrow
      | (refine Yields.mono (streamRulesShape_ctors recName rs cs) fun _ h => ?_
         simp_all)
  | [], _ :: _ => Yields.ofThrow
  | _ :: _, [] => Yields.ofThrow

theorem streamRulesCheck_len (ops : (CheckerOps md) (CheckCM md)) (feR : FEnv md)
    (recName : Key md) (lps : List LevelParam) (rP : Nat) :
    ∀ (rs : List (RecRule md)) (gs : List (Expr md)),
      Yields (streamRulesCheck ops feR recName lps rP rs gs) (fun _ => rs.length = gs.length)
  | [], [] => Yields.pure rfl
  | r :: rs, g :: gs => by
    simp only [streamRulesCheck]
    ybind
    ybind
    exact Yields.mono (streamRulesCheck_len ops feR recName lps rP rs gs) fun _ h => by
      simp [h]
  | [], _ :: _ => Yields.ofThrow
  | _ :: _, [] => Yields.ofThrow

theorem streamRecCheck_agree (ops : (CheckerOps md) (CheckCM md)) (feR : FEnv md)
    (p : BlockShape md) (aux : Nat) (rc : RecShape md)
    (g : ConstantVal md × TargetMajor md × List (Expr md)) :
    Yields (streamRecCheck ops feR p aux rc g)
      (fun _ => rc.rules.map (·.ctor) = g.2.1.ctors.map (·.1.name) ∧
        rc.rules.length = g.2.2.length) := by
  unfold streamRecCheck
  refine Yields.bind' (streamRulesShape_ctors _ _ _) fun _ h1 => ?_
  ybind
  exact Yields.mono (streamRulesCheck_len _ _ _ _ _ _ _) fun _ h2 => ⟨h1, h2⟩

theorem streamRecsCheck_agree (ops : (CheckerOps md) (CheckCM md)) (feR : FEnv md)
    (p : BlockShape md) (aux : Nat) :
    ∀ (rcs : List (RecShape md)) (gs : List (ConstantVal md × TargetMajor md × List (Expr md))),
      Yields (streamRecsCheck ops feR p aux rcs gs) (fun _ => RecsAgree rcs gs)
  | rc :: rcs, g :: gs => by
    simp only [streamRecsCheck]
    exact Yields.bind' (streamRecCheck_agree ops feR p aux rc g) fun _ h =>
      Yields.mono (streamRecsCheck_agree ops feR p aux rcs gs) fun _ h' => by
        simp only [RecsAgree]; exact ⟨h, h'⟩
  | [], [] => Yields.pure trivial
  | [], _ :: _ => Yields.ofThrow
  | _ :: _, [] => Yields.ofThrow

theorem streamRecsCheck_agreeW {ops : (CheckerOps md) (CheckCM md)} {feR : FEnv md}
    {p : BlockShape md} {aux : Nat} {rcs : List (RecShape md)}
    {gs : List (ConstantVal md × TargetMajor md × List (Expr md))} :
    Yields (streamRecsCheck ops feR p aux rcs gs) (fun _ => RecsAgree rcs gs) :=
  streamRecsCheck_agree ops feR p aux rcs gs

theorem tgtStoredRules_ctors (find? : Key md → Option (ConstantInfo md))
    (res : Expr md → Bool) (cv : ConstantVal md) (mI rP : Nat) (M : TargetMajor md)
    (rhss : List (Expr md)) (h : rhss.length = M.ctors.length) :
    (tgtStoredRules find? res cv mI rP M rhss).map (·.ctor) = M.ctors.map (·.1.name) := by
  simp only [tgtStoredRules]
  split
  · simp only [List.map_map, Function.comp_def]
    exact sumRules_map_ctor _ _ _ _ _ _ h
  · exact sumRules_map_ctor _ _ _ _ _ _ h

/-- The installed recursors' skeletons are the stream recursors'. -/
theorem blockRecInfosT_skels (find? : Key md → Option (ConstantInfo md))
    (res : Expr md → Bool) (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))),
      RecsAgree (p.recs.drop m) out →
      out.map (·.1.name) = (p.recs.drop m).map (·.cvR.name) →
      (blockRecInfosT find? res p m out).map ciSkel = (p.recs.drop m).map recSkelOf
  | m, [], hA, _ => by
    cases hd : p.recs.drop m with
    | nil => rfl
    | cons rc rcs => rw [hd] at hA; exact (hA : False).elim
  | m, (cv, M, rhss) :: rest, hA, hN => by
    cases hd : p.recs.drop m with
    | nil => rw [hd] at hA; exact (hA : False).elim
    | cons rc rcs =>
      rw [hd] at hA hN
      obtain ⟨⟨hc, hl⟩, hA'⟩ := (hA : (rc.rules.map (·.ctor) = M.ctors.map (·.1.name) ∧
        rc.rules.length = rhss.length) ∧ RecsAgree rcs rest)
      simp only [List.map_cons, List.cons.injEq] at hN
      have hget : p.recs[m]? = some rc := by
        rw [← List.head?_drop, hd]; try rfl
      have hdrop : p.recs.drop (m + 1) = rcs := by
        rw [← List.tail_drop, hd]; try rfl
      have hmI : p.majorIdxAt m = rc.mI := by
        simp only [BlockShape.majorIdxAt, List.getD_eq_getElem?_getD, hget, Option.getD_some]
      have hrP : p.rulePrefixAt m = rc.rP := by
        simp only [BlockShape.rulePrefixAt, List.getD_eq_getElem?_getD, hget, Option.getD_some]
      have hc' : rc.rules.map (·.ctor) = M.ctors.map (·.1.name) := hc
      have hl' : rc.rules.length = rhss.length := hl
      have hlen : rhss.length = M.ctors.length := by
        rw [← hl']; simpa using congrArg List.length hc'
      have ih := blockRecInfosT_skels find? res p (m + 1) rest
        (by rw [hdrop]; exact hA') (by rw [hdrop]; exact hN.2)
      rw [hdrop] at ih
      rw [show (rc :: rcs).map recSkelOf = recSkelOf rc :: rcs.map recSkelOf from rfl]
      simp only [blockRecInfosT, List.map_cons]
      rw [ih]
      congr 1
      simp only [ciSkel, recSkelOf, hmI, hrP, hN.1]
      rw [tgtStoredRules_ctors _ _ _ _ _ _ _ hlen, hc']

/-! #### The tables -/

theorem checkBlockTablesF_skelsC (w : StructWalkers md) (p : BlockShape md) :
    ∀ (l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level)))
      (fe : FEnv md) (sk : List (InstallSkel md)), SkelIs fe sk →
      Yields (checkBlockTablesF (m := CheckCM md) w p l fe)
        (fun fe' => SkelIs fe'
          ((l.filterMap fun x => tabSkel x.1 x.2.1.length x.2.2.length).reverse ++ sk))
  | [], fe, sk, h => Yields.pure (by simpa using h)
  | (ms, ctorsA, sortss) :: rest, fe, sk, h => by
    have ih := fun fe' sk' (h' : SkelIs fe' sk') => checkBlockTablesF_skelsC w p rest fe' sk' h'
    simp only [checkBlockTablesF]
    split
    · next cA sorts =>
      by_cases hi : (ms.nIdx == 0) = true
      · rw [if_pos hi]
        refine Yields.bind' (checkStructProjTableF_skels h _ _ _ _ _ _ _ _ _) fun fe' h' => ?_
        refine Yields.mono (ih fe' _ h') fun fe'' h'' => ?_
        have ht : tabSkel ms 1 1 = some (.proj (projTableName ms.cvT.name)) := by
          simp [tabSkel, hi]
        simpa [List.filterMap_cons, ht] using h''
      · rw [if_neg hi]
        refine Yields.pure_bind ?_
        refine Yields.mono (ih fe sk h) fun fe'' h'' => ?_
        have ht : tabSkel ms 1 1 = none := by
          simp [tabSkel, hi]
        simpa [List.filterMap_cons, ht] using h''
    · next hne =>
      refine Yields.pure_bind ?_
      refine Yields.mono (ih fe sk h) fun fe'' h'' => ?_
      have ht : tabSkel ms ctorsA.length sortss.length = none := by
        unfold tabSkel
        split
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨h1, h2⟩, _⟩ := hc
          obtain ⟨cA, rfl⟩ := List.length_eq_one_iff.mp h1
          obtain ⟨sorts, rfl⟩ := List.length_eq_one_iff.mp h2
          exact (hne cA sorts rfl rfl).elim
        · rfl
      simpa [List.filterMap_cons, ht] using h''

theorem checkBlockTablesF_skelsU {w : StructWalkers md} {p : BlockShape md}
    {l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
    {fe : FEnv md} :
    Yields (checkBlockTablesF (m := CheckCM md) w p l fe)
      (fun fe' => ∀ sk, SkelIs fe sk → SkelIs fe'
        ((l.filterMap fun x => tabSkel x.1 x.2.1.length x.2.2.length).reverse ++ sk)) :=
  Yields.forall_intro fun sk h => checkBlockTablesF_skelsC w p l fe sk h

/-! #### The tail and the whole install -/

theorem tailLeaf {fe₂ fe' : FEnv md}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))} {p p₀ : BlockParts md}
    {find? : Key md → Option (ConstantInfo md)} {res : Expr md → Bool}
    {sk L : List (InstallSkel md)}
    (hG : out.map (·.1.name) = p.recs.map (·.cvR.name)) (hA : RecsAgree p.recs out)
    (h₂ : SkelIs fe₂ ((blockCtorSkels p₀).reverse ++ ((blockIndSkels p₀).reverse ++ sk)))
    (hT : ∀ sk', SkelIs (FEnv.pushAll (blockRecInfosT find? res p.toBlockShape 0 out) fe₂) sk' →
      SkelIs fe' (L.reverse ++ sk'))
    (hr : p.recs = p₀.recs) (hL : L = blockTabSkels p₀) :
    SkelIs fe' (blockSkels p₀ sk) := by
  have hR := blockRecInfosT_skels find? res p.toBlockShape 0 out
    (by simpa using hA) (by simpa using hG)
  have h₃ := skelIs_pushAll (blockRecInfosT find? res p.toBlockShape 0 out) fe₂ _ h₂
  rw [hR] at h₃
  have := hT _ h₃
  rw [hL, List.drop_zero, hr] at this
  unfold blockSkels
  simpa [List.reverse_append, List.append_assoc] using this

theorem checkBlockTailC_skels (mode : CheckMode) (block : List (ConstantInfo md))
    {fe : FEnv md} {sk : List (InstallSkel md)} (q : BlockPass md (FEnv md))
    (p₀ : BlockParts md)
    (h₁ : SkelIs q.env₁ ((blockIndSkels p₀).reverse ++ sk))
    (hm : q.p.members = p₀.members) (hr : q.p.recs = p₀.recs) (hn : q.p.nP = p₀.nP)
    (hc : q.ctorsAs.map (·.map fun c => (c.1.name, c.2))
      = p₀.members.map (fun ms => ms.ctors.map fun c => (c.1.name, c.2)))
    (hs : q.sortsss.map List.length = p₀.members.map (·.ctors.length)) :
    Yields (checkBlockTailC mode block fe q) (fun fe' => SkelIs fe' (blockSkels p₀ sk)) := by
  have h₂ : SkelIs (consBlockCtorsF q.p.nP q.ctorsAs q.env₁)
      ((blockCtorSkels p₀).reverse ++ ((blockIndSkels p₀).reverse ++ sk)) := by
    have := consBlockCtorsF_skels q.p.nP q.ctorsAs q.env₁ _ h₁
    have hl : (q.ctorsAs.map fun cs => cs.map fun c => InstallSkel.ctor c.1.name q.p.nP c.2).flatten
        = blockCtorSkels p₀ := by
      rw [ctorSkels_of_names q.p.nP hc, blockCtorSkels, hn]
    rw [hl] at this
    exact this
  have hL : (q.p.members.zip (q.ctorsAs.zip q.sortsss)).filterMap
      (fun x => tabSkel x.1 x.2.1.length x.2.2.length) = blockTabSkels p₀ := by
    have hca : q.ctorsAs.map List.length = p₀.members.map (·.ctors.length) := by
      have := congrArg (List.map List.length) hc
      simpa [List.map_map, Function.comp_def] using this
    have hz := zip3_lens (ms := p₀.members) hca hs
    rw [hm]
    calc _ = ((p₀.members.zip (q.ctorsAs.zip q.sortsss)).map
            (fun x => (x.1, x.2.1.length, x.2.2.length))).filterMap
            (fun t => tabSkel t.1 t.2.1 t.2.2) := by
          rw [List.filterMap_map]; try rfl
      _ = blockTabSkels p₀ := by
          rw [hz, List.filterMap_map]; try rfl
  unfold checkBlockTailC
  yields_u [genRecCheck_names, streamRecsCheck_agreeW, checkBlockTablesF_skelsU]
  all_goals (try subst_vars)
  all_goals
    (apply Yields.pure
     exact tailLeaf (by assumption) (by assumption) h₂ (by assumption) hr hL)

theorem checkBlockS_skels (mode : CheckMode) {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (block : List (ConstantInfo md))
    (p : BlockParts md) :
    Yields (checkBlockS mode fe block p) (fun fe' => SkelIs fe' (blockSkels p sk)) := by
  unfold checkBlockS
  yields_u [checkBlockPassS_skels mode h p (blockRawRec p)]
  all_goals
    (rename_i hq
     obtain ⟨h₁, hm, hr, hn, hc, hs⟩ := hq
     exact checkBlockTailC_skels mode block _ p h₁ hm hr hn hc hs)

/-- The shapeless route declines: it never returns. -/
theorem checkShapelessS_yields (mode : CheckMode) (fe : FEnv md)
    (block : List (ConstantInfo md)) (P : FEnv md → Prop) :
    Yields (checkShapelessS mode fe block) P := by
  unfold checkShapelessS
  ybind
  ybind
  exact Yields.ofThrow

/-! ### The tolerated-axiom branch

`sorryAx` is the one axiom the checker tolerates as a declaration, and
none of the pinned axiom guards can fire on it — so at `.axiomDecl` the
*push-or-not* decision is a function of the header name alone, in both
drivers. -/

theorem tolerated_not_std (fe : FEnv md) (cvA : ConstantVal md)
    (ht : cvA.name = sorryAxName) :
    stdAxiomOkF fe cvA = false := by
  rw [stdAxiomOkF, if_neg, if_neg] <;> rw [ht] <;> (cases md <;> decide)

theorem tolerated_ne_std {n : Key md}
    (ht : n = sorryAxName) :
    ¬(n = propextName ∨ n = choiceName) := by
  rw [ht]; (cases md <;> decide)

/-! ### The cached certified declaration clause -/

/-- The pinned-block install's skeleton reading, shared by the three
arms that install one (task #293). -/
theorem checkBasisDeclC_skels {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (kind : BasisKind) :
    Yields (checkBasisDeclC fe kind)
      (fun fe' => SkelIs fe'
        (kind.declsA.foldl (fun acc ci => ciSkel ci :: acc) sk)) := by
  have hfold : ∀ (fe' : FEnv md) (sk' : List (InstallSkel md)), SkelIs fe' sk' →
      Yields (kind.declsA.foldlM installBasisDeclF fe')
        (fun x => SkelIs x
          (kind.declsA.foldl (fun acc ci => ciSkel ci :: acc) sk')) :=
    fun fe' sk' h' =>
      Yields.foldlM_rel (R := SkelIs) (g := fun acc ci => ciSkel ci :: acc)
        (fun acc ci sk'' hacc => installBasisDeclF_skels hacc ci)
        kind.declsA fe' sk' h'
  unfold checkBasisDeclC
  yields
  all_goals exact hfold fe sk h

/-- The `.indDecl` shape guard returns only when it holds. -/
theorem checkIndShape_yields (find? : Key md → Option (ConstantInfo md))
    (block : List (ConstantInfo md)) :
    Yields (checkIndShape (m := CheckCM md) find? block)
      (fun _ => indShapeOk find? block = true) := by
  unfold checkIndShape
  split
  · next h => exact Yields.pure h
  · exact Yields.ofThrow

theorem checkDeclC_skels (mode : CheckMode) {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (pd : Declaration md) :
    Yields (checkDeclC mode ev fe pd)
      (fun fe' => SkelIs fe' (declCSkels pd sk)) := by
  unfold checkDeclC declCSkels
  cases pd with
  | defnDecl cv value hint =>
    simp only []
    by_cases hct : cv.name.isCompilerTrust = true
    · simp only [hct, ↓reduceIte]; exact Yields.ofThrowBind
    simp only [hct, Bool.false_eq_true, ↓reduceIte]
    refine Yields.bind' (checkConstantValC_name mode fe cv) fun p hp => ?_
    obtain ⟨cvA, jty⟩ := p
    simp only []
    have key : Yields (checkDefnValC mode fe cvA jty value hint)
        (fun fe' => SkelIs fe' (.defn cv.name :: sk)) := by
      rw [← hp]; exact checkDefnValC_skels mode h cvA jty value hint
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
    refine Yields.bind' (checkConstantValC_name mode fe cv) fun p hp => ?_
    obtain ⟨cvA, jty⟩ := p
    rw [← hp]
    exact checkThmValC_skels mode h cvA jty value
  | opaqueDecl cv value =>
    simp only []
    by_cases hct : cv.name.isCompilerTrustOpaque = true
    · rw [if_pos hct, if_pos hct]
      split
      · split
        · exact Yields.ofThrow
        · split
          · exact Yields.ofThrow
          · split
            · exact Yields.ofThrow
            · split
              · exact Yields.ofThrow
              · exact Yields.bind' (checkConstantValC_name mode fe cv) fun _ _ => Yields.pure h
      · exact Yields.ofThrow
    · rw [if_neg hct, if_neg hct]
      split
      · exact Yields.ofThrow
      refine Yields.bind' (checkConstantValC_name mode fe cv) fun p hp => ?_
      obtain ⟨cvA, jty⟩ := p
      rw [← hp]
      exact checkOpaqueValC_skels mode h cvA jty value
  | axiomDecl cv =>
    simp only []
    -- task #293 & §7.10: `Quot.sound` and compiler-trust axioms install nothing
    by_cases hqs : cv.name = quotSoundName
    · rw [if_pos hqs, if_pos (Or.inr (Or.inl hqs))]
      split
      · exact Yields.pure h
      · exact Yields.ofThrow
    · rw [if_neg hqs]
      by_cases hct : cv.name.isCompilerTrustAxiom = true
      · rw [if_pos hct, if_pos (Or.inr (Or.inr hct))]
        split
        · split
          · exact Yields.ofThrow
          · split
            · exact Yields.bind' (checkConstantValC_name mode fe cv) fun _ _ => Yields.pure h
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
      · rw [if_neg hct]
        split
        · exact Yields.ofThrow
        refine Yields.bind' (checkConstantValC_name mode fe cv) fun p hp => ?_
        obtain ⟨cvA, jty⟩ := p
        simp only []
        rw [← hp]
        by_cases ht : cvA.name = sorryAxName
        · rw [if_pos (Or.inl ht),
            if_neg (by rw [tolerated_not_std fe cvA ht]; exact Bool.false_ne_true),
            if_neg (tolerated_ne_std ht), if_pos ht]
          exact Yields.pure h
        · have hne : ¬(cvA.name = sorryAxName ∨ cvA.name = quotSoundName ∨
              cvA.name.isCompilerTrustAxiom = true) := by
            rintro (h' | h' | h')
            · exact ht h'
            · exact hqs (hp ▸ h')
            · exact hct (hp ▸ h')
          rw [if_neg hne]
          yields
          all_goals first
            | (apply Yields.pure; exact h.push _)
            | exact absurd (by assumption) ht
  | basisDecl kind => exact checkBasisDeclC_skels h kind
  | quotDecl k cv =>
    -- task #293: the `type` record installs the pinned block, the
    -- other members install nothing, a mismatch throws
    simp only []
    cases k <;>
      (split
       · first
         | exact checkBasisDeclC_skels h .quotK
         | exact Yields.pure h
       · exact Yields.ofThrow)
  | indDecl block nP =>
    simp only []
    -- the declared-shape guard installs nothing
    refine Yields.bind' (checkIndShape_yields _ block) fun _ _ => ?_
    -- task #293: a block the fold recognises as a pinned one installs
    -- the pin; the declared parameter count (task #228) below it is a
    -- guard whose `throw` installs nothing
    split
    next kind hk => rw [hk]; exact checkBasisDeclC_skels h kind
    next hk =>
      rw [hk]
      split
      · unfold indDeclSkels
        cases blockParts? nP block with
        | none => exact checkShapelessS_yields mode fe block _
        | some p => exact checkBlockS_skels mode h block p
      · exact Yields.ofThrow

theorem checkDeclStepC_skels (mode : CheckMode) {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (pd : Declaration md) :
    Yields (checkDeclStepC mode ev fe pd)
      (fun fe' => SkelIs fe' (declCSkels pd sk)) := by
  unfold checkDeclStepC
  ybind
  exact checkDeclC_skels mode h pd

/-! ## The floor

The fold installs every record by `annotStepC` (`checkDecls`,
`IxCK/Kernel/Cached/Installed.lean`) — a separable value declaration by
the install halves, everything else by `checkDeclStepC` — and its
phase B pushes nothing, so the skeleton spec `declCSkels` computes the
installed environment at *every* mode.  Hence: whenever two modes both
**accept**, they installed the same constants, in the same order, with
the same skeletons — and in particular the same names and the same
count.

Scope, stated exactly: these are **accept-verdict** statements.  The
trusted config's purpose is to reject less, and the recorded
trusted-mode divergences are decline/accept divergences, untouched
here. -/

theorem skelIs_empty : (SkelIs (md := md)) (mkFEnv Env.empty) [] := ⟨⟨_, rfl⟩, rfl⟩

/-- The declaration-stream specification: the skeletons a stream
installs, newest first. -/
def streamSkels (ds : List (Declaration md)) : List (InstallSkel md) :=
  ds.foldl (fun sk pd => declCSkels pd sk) []

/-! ### The direct-parse entry points (task #171's route) -/

/-- Phase A's step body installs the declaration's skeletons: the value
kinds push the one constant the fold's value checkers push, everything
else runs `checkDeclStepC`. -/
theorem annotStepC_skels (mode : CheckMode) (i : Nat) {fe : FEnv md}
    {sk : List (InstallSkel md)} (h : SkelIs fe sk) (pend : Array (PendingCheck md)) (pd : Declaration md) :
    Yields (annotStepC mode ev i fe pend pd) (fun r => SkelIs r.1 (declCSkels pd sk)) := by
  have hord : ∀ pd', Yields (do pure (← checkDeclStepC mode ev fe pd', pend) :
      (CheckCM md) (FEnv md × Array (PendingCheck md))) (fun r => SkelIs r.1 (declCSkels pd' sk)) :=
    fun pd' => Yields.bind' (checkDeclStepC_skels mode h pd') fun fe' h' => Yields.pure h'
  unfold annotStepC
  cases pd with
  | defnDecl cv value hint =>
    simp only []
    split
    · exact hord _
    · refine Yields.bind' (annotValueC_fresh mode fe cv value) fun r hr => ?_
      obtain ⟨cvA, jty, jv⟩ := r
      apply Yields.pure
      show SkelIs (fe.push (.defnInfo cvA jv hint)) (.defn cv.name :: sk)
      rw [← hr.1]; exact h.push _
  | thmDecl cv value =>
    simp only []
    ybind
    refine Yields.bind' (annotConstantValC_fresh mode fe cv) fun p hr => ?_
    obtain ⟨cvA, jty⟩ := p
    apply Yields.pure
    show SkelIs (fe.push (.thmInfo cvA value)) (.thm cv.name :: sk)
    rw [← hr.1]; exact h.push _
  | opaqueDecl cv value =>
    simp only []
    by_cases hct : cv.name.isCompilerTrustOpaque = true
    · rw [if_pos hct]; exact hord _
    · rw [if_neg hct]
      refine Yields.bind' (annotValueC_fresh mode fe cv value) fun r hr => ?_
      obtain ⟨cvA, jty, jv⟩ := r
      apply Yields.pure
      show SkelIs (fe.push (.axiomInfo cvA)) (if cv.name.isCompilerTrustOpaque = true then sk else .ax cv.name :: sk)
      rw [if_neg hct, ← hr.1]; exact h.push _
  | axiomDecl cv => exact hord _
  | basisDecl kind => exact hord _
  | quotDecl k cv => exact hord _
  | indDecl block nP => exact hord _

/-- Phase A's accepting run installs the stream's skeletons. -/
theorem installRun_skels (mode : CheckMode) {ds : List (Declaration md)}
    {p : Nat × FEnv md × Array (PendingCheck md)} {s : CState md}
    {q : Nat × FEnv md × Array (PendingCheck md)} {s' : CState md}
    (h : InstallRun mode ev ds p s q s') {sk : List (InstallSkel md)} (hp : SkelIs p.2.1 sk) :
    SkelIs q.2.1 (ds.foldl (fun sk pd => declCSkels pd sk) sk) := by
  induction h generalizing sk with
  | nil p s => exact hp
  | @cons pd ds p p₁ q s s₁ s' hstep rest ih =>
    obtain ⟨fe₁, pend₁, rfl, hstepC⟩ := annotDeclStep_ok hstep
    rw [List.foldl_cons]
    exact ih (annotStepC_skels mode p.1 hp p.2.2 pd s (fe₁, pend₁) s₁ hstepC)

/-- **The skeleton spec, at every mode.**  This is the floor's whole
content since the twin's retirement: one fold, one proof. -/
theorem checkDecls_skels {mode : CheckMode} {ds : Array (Declaration md)}
    {cfg : FoldConfig} {env : Env md} (h : checkDecls mode ev ds cfg = .ok env) :
    envSkels env = streamSkels ds.toList := by
  obtain ⟨fc, rfl⟩ := checkDecls_fullyChecked mode h
  obtain ⟨n, s, r⟩ := fc.1.run
  exact (installRun_skels mode r skelIs_empty).2

/-- **The floor, direct-parse route.**  Whenever the cached driver at
two modes — in particular the trusted (`.trusted`) and the verified
(`.verified`) mode the binary ships — both accept the same stream, the
two installed environments carry the same install skeletons.  Stated
for any two modes: the old two-driver statement is the instance
`.trusted` / `.verified` (`trusted_agrees_skels_shipped`). -/
theorem trusted_agrees_skels_D {μP μT : CheckMode} {ds : Array (Declaration md)}
    {envP envN : Env md}
    (hP : checkDecls μP ev ds = .ok envP)
    (hN : checkDecls μT ev ds = .ok envN) :
    envSkels envN = envSkels envP :=
  (checkDecls_skels hN).trans (checkDecls_skels hP).symm

/-- The census's sentence: the accepted declaration **names** agree. -/
theorem trusted_agrees_names_D {μP μT : CheckMode} {ds : Array (Declaration md)}
    {envP envN : Env md}
    (hP : checkDecls μP ev ds = .ok envP)
    (hN : checkDecls μT ev ds = .ok envN) :
    envN.consts.map ConstantInfo.name = envP.consts.map ConstantInfo.name := by
  have h := congrArg (List.map skelName) (trusted_agrees_skels_D hP hN)
  simpa [envSkels, List.map_map, Function.comp_def] using h

/-- … and so do the accepted declaration **counts**. -/
theorem trusted_agrees_count_D {μP μT : CheckMode} {ds : Array (Declaration md)}
    {envP envN : Env md}
    (hP : checkDecls μP ev ds = .ok envP)
    (hN : checkDecls μT ev ds = .ok envN) :
    envN.consts.length = envP.consts.length := by
  have h := congrArg List.length (trusted_agrees_skels_D hP hN)
  simpa [envSkels] using h

/-- The shipped pair, spelled out: `--trusted` and `--verified` agree on
the install skeletons whenever both accept. -/
theorem trusted_agrees_skels_shipped {ds : Array (Declaration md)} {envP envT : Env md}
    (hP : checkDecls .verified ev ds = .ok envP)
    (hT : checkDecls .trusted ev ds = .ok envT) :
    envSkels envT = envSkels envP :=
  trusted_agrees_skels_D hP hT

end Ix.Kernel.Cached
