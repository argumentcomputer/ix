module

public import IxCK.Kernel.Key
public import IxCK.Kernel.PropWhen
public import IxCK.Kernel.Exclusive
public import IxCK.Ixon.Types.Modes
/- `withPtrEq` is `public` but not `@[expose]`, and its whole point here
is that it is *definitionally* `k ()` — which is what
`Level.beqPtr_eq` and `Expr.beqMemo_eq` prove.  `import all` makes that
body visible **in this module only**; those theorems are the public
relays, so no importer needs it, and the executed `Level.beq` and
`Expr.beq` stay the plain `decide (· = ·)` that the kernel can still
reduce. -/
import all Init.Util


/-!
# Kernel expressions

The checker's own term representation, mirroring Lean's kernel expressions.
We deliberately do not reuse `Lean.Expr`: our own inductive has no cached
metadata, which keeps the verification story clean.

Design decisions (see DESIGN.md):
* Free variables (`fvar`) follow nanoda's representation: a de Bruijn *level*
  together with the variable's type (and binder name, for error messages).
  The type is part of the variable's identity, so a local context is implicit
  in every open term.  Input terms coming from declarations are closed and
  use only `bvar` (de Bruijn *indices*).
* No metavariables, no `mdata`: those never reach a kernel.
-/

@[expose] public section

namespace Ix.Kernel


/-- Universe levels, mirroring `Lean.Level` without metavariables —
including the cached hash and has-parameter bit, which `Lean.Level`
also keeps in a `@[computed_field]` (`data`, `Lean/Level.lean`) and the
C++ kernel in the level's packed data word (`level::hash()`,
`has_param`).  As for `Name`, the fields are functions of the value and
no statement sees them. -/
inductive Level where
  | zero
  | succ (u : Level)
  | max (u v : Level)
  | imax (u v : Level)
  | param (n : LevelParam)
with
  /-- The cached hash of a level. -/
  @[computed_field] hashData : Level → UInt64
    | .zero => 1
    | .succ u => mixHash 3 u.hashData
    | .max u v => mixHash 5 (mixHash u.hashData v.hashData)
    | .imax u v => mixHash 7 (mixHash u.hashData v.hashData)
    | .param n => mixHash 11 (hash n)
  /-- The cached has-parameter bit (`levelHasParam` below, read in `O(1)`
  through `levelHasParam_eq_csimp`), which the C++ kernel keeps in the
  same data word as the hash. -/
  @[computed_field] hasParamData : Level → Bool
    | .zero => false
    | .succ u => u.hasParamData
    | .max u v => u.hasParamData || v.hasParamData
    | .imax u v => u.hasParamData || v.hasParamData
    | .param _ => true
deriving DecidableEq, Repr, Inhabited

/-- Hashing a level is an `O(1)` field read (the memo maps keyed by
`Level` — `lsimpC`, `eqvC` — probe with this). -/
instance : Hashable Level := ⟨Level.hashData⟩

/-! ### Level equality on shared levels

The structural part of `Level.beqPtr` (distinct objects, equal hashes:
in practice, equal levels built apart) is a memoised descent, in the
arrangement of `Expr.beqMemo` below, whose docstring and "The memo
discipline" say why each piece is there: an entry is a pair of objects
proved equal with its proof (`Level.EqPair`), a hit is validated by
identity on both stored objects, every branch returns `Decidable (a = b)`
for its own `a`, `b` behind a quotient, and only a pair of two shared,
recursive nodes is probed or recorded.  Two equal levels each shared as
a DAG (the ∀ rule's levels are: `imax L (imax L' …)` over shared
types) then compare in time linear in their DAGs, where the derived
`DecidableEq` walks their trees: the sort comparison's first test
(`Level.isEquiv`'s `l == r`), the keys of the level memo maps and
`Expr.beq`'s level leaves all go through it. -/

/-- `true` for the levels whose comparison recurses (`Expr.beqRecursive`):
a `zero` or `param` pair is decided at once, so it is never probed. -/
@[inline] def Level.beqRecursive : Level → Bool
  | .succ _ | .max .. | .imax .. => true
  | _ => false

/-- A memo entry (`Expr.EqPair`): two levels a completed descent proved
equal, the addresses it saw them at, and the proof. -/
structure Level.EqPair where
  fst : Level
  snd : Level
  pa : USize
  pb : USize
  eq : fst = snd

/-- The default a probe reads on a miss: no object has address `0`,
so its filter never passes at runtime. -/
def Level.EqPair.dflt : Level.EqPair := ⟨.zero, .zero, 0, 0, rfl⟩

/-- The memo, keyed on the packed address pair (`Level.beqKey`). -/
abbrev Level.BeqMap := Std.HashMap Nat Level.EqPair

/-- The packed address pair (`Expr.beqKey`'s packing: a collision
costs an entry, never an answer). -/
@[inline] def Level.beqKey (pa pb : USize) : Nat :=
  ((pa ^^^ (pb * 0x9E3779B97F4A7C15)) &&& 0x3FFFFFFFFFFFFFFF).toNat

/-- One node's comparison: the decision and the memo (absent until the
first recorded pair). -/
structure Level.BeqRes (a b : Level) where
  dec : Decidable (a = b)
  map : Option Level.BeqMap

/-- The result behind a quotient identifying all of them: a subsingleton,
so the address and count reads under it are invisible. -/
abbrev Level.BeqOut (a b : Level) := Squash (Level.BeqRes a b)

@[inline] def Level.BeqOut.mk {a b : Level} (d : Decidable (a = b)) (map : Option Level.BeqMap) :
    Level.BeqOut a b :=
  Quot.mk _ ⟨d, map⟩

/-- Identity, decided: the pointer test at runtime, the derived
structural decision in the pure model. -/
@[inline] def Level.ptrDec (a b : Level) : Decidable (a = b) :=
  withPtrEqDecEq (@withPtrEq Level) (fun _ _ _ _ => rfl) a b (fun _ => instDecidableEqLevel a b)

/-- Does the entry at `key` identify the pair `(a, b)` (`Expr.probeHit`)? -/
@[inline] def Level.probeHit (m : Level.BeqMap) (key : Nat) (pa pb : USize) (a b : Level) :
    { h : Bool // h = true → a = b } :=
  let p := m.getD key Level.EqPair.dflt
  if p.pa == pa && p.pb == pb then
    match Level.ptrDec p.fst a, Level.ptrDec p.snd b with
    | isTrue h1, isTrue h2 => ⟨true, fun _ => h1 ▸ h2 ▸ p.eq⟩
    | _, _ => ⟨false, fun h => Bool.noConfusion h⟩
  else ⟨false, fun h => Bool.noConfusion h⟩

/-- The write-back: the entry under its key, in the table or a fresh one. -/
@[inline] def Level.BeqMap.record (mp : Option Level.BeqMap) (key : Nat) (p : Level.EqPair) :
    Option Level.BeqMap :=
  match mp with
  | none => some (({} : Level.BeqMap).insert key p)
  | some m => some (m.insert key p)

/-- The child step of `Level.beqGo` (`Expr.enterBeq`): pointer identity,
the cached hash, the leaf test, then the exclusivity of each side; a
shared/shared pair is probed, and recorded on a completed `true`.  The
levels are borrowed, so the counts read are those inside the levels. -/
@[inline] def Level.enterBeq (map : Option Level.BeqMap) (a b : @& Level)
    (rec : Option Level.BeqMap → Level.BeqOut a b) : Level.BeqOut a b :=
  withPtrAddr a (fun pa => withPtrAddr b (fun pb =>
  if pa == pb then .mk (Level.ptrDec a b) map
  else if h : a.hashData != b.hashData then
    .mk (isFalse (fun e => by subst e; simp at h)) map
  else if !a.beqRecursive then rec map
  else withExcl a fun ea =>
    if ea then rec map
    else withExcl b fun eb =>
    if eb then rec map
    else
      let hit : { h : Bool // h = true → a = b } :=
        match map with
        | some m => Level.probeHit m (Level.beqKey pa pb) pa pb a b
        | none => ⟨false, fun h => Bool.noConfusion h⟩
      if hh : hit.1 then .mk (isTrue (hit.2 hh)) map
      else Squash.lift (rec map) fun r =>
        match r.dec with
        | isTrue h => .mk (isTrue h)
            (Level.BeqMap.record r.map (Level.beqKey pa pb) ⟨a, b, pa, pb, h⟩)
        | d => .mk d r.map)
    (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)

/-- The memoised structural descent (`Expr.beqGoX`): the constructor
cases with the child step in front of every recursive call, every branch
a `Decidable (a = b)` for its own `a`, `b`.  A completed `false` aborts
the comparison, so only pairs proved equal are stored. -/
def Level.beqGo (map : Option Level.BeqMap) (a b : @& Level) : Level.BeqOut a b :=
  match a, b with
  | .succ x, .succ y =>
    Squash.lift (Level.enterBeq map x y fun m => Level.beqGo m x y) fun r =>
      .mk (match r.dec with
        | isTrue h => isTrue (congrArg Level.succ h)
        | isFalse h => isFalse (fun e => h (Level.succ.inj e)))
        r.map
  | .max x y, .max x' y' =>
    Squash.lift (Level.enterBeq map x x' fun m => Level.beqGo m x x') fun r₁ =>
      match r₁.dec with
      | isFalse h => .mk (isFalse (fun e => h (Level.max.inj e).1)) r₁.map
      | isTrue h₁ => Squash.lift (Level.enterBeq r₁.map y y' fun m => Level.beqGo m y y') fun r₂ =>
        .mk (match r₂.dec with
          | isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
          | isFalse h₂ => isFalse (fun e => h₂ (Level.max.inj e).2))
          r₂.map
  | .imax x y, .imax x' y' =>
    Squash.lift (Level.enterBeq map x x' fun m => Level.beqGo m x x') fun r₁ =>
      match r₁.dec with
      | isFalse h => .mk (isFalse (fun e => h (Level.imax.inj e).1)) r₁.map
      | isTrue h₁ => Squash.lift (Level.enterBeq r₁.map y y' fun m => Level.beqGo m y y') fun r₂ =>
        .mk (match r₂.dec with
          | isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
          | isFalse h₂ => isFalse (fun e => h₂ (Level.imax.inj e).2))
          r₂.map
  | a', b' => .mk (instDecidableEqLevel a' b') map
termination_by structural a

/-- Level equality, decided by the memoised descent from a fresh state. -/
def Level.decMemo (a b : Level) : Decidable (a = b) :=
  Squash.lift (Level.beqGo none a b) fun r => r.dec

/-- Level equality in the official kernel's shape:
the cached **hash** and the **pointer** before the structural walk —
`level.cpp:125` is `kind` → `hash` → `is_eqp` → structural — and the
structural walk memoised on the pairs it proves equal (`Level.decMemo`).
The implementation of `Level.beq`; `Level.beqPtr_eq` proves both guards
redundant and the descent a decision of `a = b`. -/
@[inline] def Level.beqPtr (a b : Level) : Bool :=
  withPtrEq a b (fun _ => a.hashData == b.hashData && @decide (a = b) (Level.decMemo a b))
    (fun h => by subst h; simp)

/-- Both guards are redundant (see `Name.beqPtr_eq`), and `Level.decMemo`
is *a* decision of `a = b`, hence *the* decision. -/
theorem Level.beqPtr_eq (a b : Level) : Level.beqPtr a b = decide (a = b) := by
  show (a.hashData == b.hashData && @decide (a = b) (Level.decMemo a b)) = decide (a = b)
  rw [Subsingleton.elim (Level.decMemo a b) (instDecidableEqLevel a b)]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- The executed level equality: definitionally `decide (a = b)`, with
`beqPtr` substituted by the compiler on the `@[csimp]` equation below
(see `Name.beq_eq_beqPtr` for why this is not an escape). -/
def Level.beq (a b : Level) : Bool := decide (a = b)

/-- The `Level` twin of `Name.beq_eq_beqPtr`: `@[csimp]`, not
`@[implemented_by]`, on a kernel-checked equality. -/
@[csimp] theorem Level.beq_eq_beqPtr : @Level.beq = @Level.beqPtr := by
  funext a b; exact (Level.beqPtr_eq a b).symm

instance : BEq Level := ⟨Level.beq⟩

/-- `Level.beq` is lawful — it *is* `decide (· = ·)`. -/
instance : LawfulBEq Level where
  eq_of_beq h := of_decide_eq_true h
  rfl := by simp [BEq.beq, Level.beq]

/-! ### Display annotations (step 6b)

A binder and a let carry the Lean name the input gave them, and a binder its
`BinderInfo`, so that a failure can print a term, a reduced one included,
with Lean's names (`.source` from the Lean term, `.meta` from the `.ixe`'s
metadata). The annotation is held in a **quotient**, `Squash`, so it is a
subsingleton: structural `=`, the derived `DecidableEq`, `==`, the hash and
every equation of the checker are blind to it, two terms that differ only in
names are *equal*, and no theorem moves. Safe code cannot read a `Squash`'s
value either: the renderers read it outside the kernel and every certified
closure, and the checker never does (the display-use audit,
`IxCK/Kernel/Audit/Display.lean`).

The annotation's type is the same in every mode: the renaming statement
(`Ix.Cert.Rename.expr`) carries a binder's metadata unchanged from `.source`
to `.anon`. `.anon` writes none: its reader builds the shared anonymous
objects below, and only the Source ingress and the `.meta` reader's name
pass, both outside the kernel, write names. -/

/-- Lean's binder annotation, for display only (`Lean.BinderInfo`). -/
inductive BinderInfo where
  | default | implicit | strictImplicit | instImplicit
  deriving DecidableEq, Repr, Inhabited

/-- What a binder shows: Lean's name for it and its annotation. -/
structure BinderDisplay where
  name : Name := .anonymous
  info : BinderInfo := .default
  deriving Repr, Inhabited

/-- Annotations compare equal: a `Squash` is a subsingleton. -/
instance : DecidableEq (Squash BinderDisplay) := fun a b => isTrue (Subsingleton.elim a b)
instance : DecidableEq (Squash Name) := fun a b => isTrue (Subsingleton.elim a b)
/-- Annotations print as a placeholder: the value is not readable here. -/
instance : Repr (Squash BinderDisplay) := ⟨fun _ _ => "⟨display⟩"⟩
instance : Repr (Squash Name) := ⟨fun _ _ => "⟨display⟩"⟩

/-- The anonymous binder annotation: one shared object, the default of every
binder that carries no name. Not inlined, so every default refers to it. -/
@[noinline] def BinderDisplay.anon : Squash BinderDisplay := Squash.mk {}

/-- The anonymous let annotation: one shared object. -/
@[noinline] def LetDisplay.anon : Squash Name := Squash.mk .anonymous

instance : Inhabited (Squash BinderDisplay) := ⟨BinderDisplay.anon⟩
instance : Inhabited (Squash Name) := ⟨LetDisplay.anon⟩

/-- Any two binder annotations are equal (a `Squash` is a subsingleton), so
`simp` discharges the display conjunct of a binder's injectivity. -/
@[simp] theorem BinderDisplay.squash_eq (a b : Squash BinderDisplay) : (a = b) = True :=
  eq_true (Subsingleton.elim a b)

/-- Any two let annotations are equal. -/
@[simp] theorem LetDisplay.squash_eq (a b : Squash Name) : (a = b) = True :=
  eq_true (Subsingleton.elim a b)

/-- Metadata carried by a binder (`forallE`, `lam`): the codomain
prop-ness annotation `pw` (the validated-annotation design;
one datum per binder, written by the untrusted annotate pass or the
input stream and *validated* by the checker; the reduction rules never
read it).  Unannotated input defaults to `.never` at the parser — a
definite, validatable claim.  The display `BinderInfo` that used to
sit beside it is gone: the official kernel's equality and
hash ignore it, so it was never data the checker held — the frontend
validates a stream's spelling and drops it (`parseBinderInfo`).

Kernel terms carry no resource modes: a binder's and a let's mode stay in the
Ixon record (its binder-data section and let header), which the reader does
not read, so the checker and the model are mode-blind. Structural `=` and the
packed hash (`BinderMeta.hashData`) see `pw`.

`display` is the binder's display annotation (step 6b, above): a
subsingleton, so none of the above sees it. -/
structure BinderMeta where
  pw : PropWhen
  display : Squash BinderDisplay := BinderDisplay.anon
  deriving DecidableEq, Repr

instance : Inhabited BinderMeta := ⟨{ pw := .never }⟩

/-! ### Shared binder metadata

A `BinderMeta` is an object of its own, so building one per binder — in the
reader, in the annotation pass, at each level instantiation — allocates one
per binder. Nearly every binder of a Lean-compiled term has a parameter-free
datum, so the builders below return
one of two shared closed objects, or the metadata they were given, where the
value is the same. Each is proved equal to the plain structure update it
replaces. -/

/-- The Lean fragment's binder metadata at the datum `never` (the reader's
placeholder): one shared object. -/
def BinderMeta.leanNever : BinderMeta := { pw := .never }

/-- The Lean fragment's binder metadata at the datum `ifAllZero []` (the
codomain sort is zero at every valuation): one shared object. -/
def BinderMeta.leanAlways : BinderMeta := { pw := .ifAllZero [] }

/-- `{ mb with pw := .ifAllZero [] }`; at run time the shared `leanAlways`
when that is the same binder, display included (`shareAlwaysImpl`). -/
def BinderMeta.shareAlways (mb : BinderMeta) : BinderMeta := { mb with pw := .ifAllZero [] }

/-- A binder at the datum `ifAllZero []` is `leanAlways`, whatever its display:
the annotation is a subsingleton. -/
theorem BinderMeta.leanAlways_eq (mb : BinderMeta) :
    BinderMeta.leanAlways = { mb with pw := .ifAllZero [] } := by
  obtain ⟨p, d⟩ := mb
  show BinderMeta.mk _ BinderDisplay.anon = BinderMeta.mk _ d
  rw [Subsingleton.elim BinderDisplay.anon d]

/-- `withPtrAddr` into the subsingleton `{ m // m = c }`: its side condition
holds because both results are `c`. -/
@[inline] def BinderMeta.withAddrEq {α : Type} {c : BinderMeta} (a : α)
    (k : USize → { m : BinderMeta // m = c }) : { m : BinderMeta // m = c } :=
  withPtrAddr a k (fun u₁ u₂ => Subtype.ext ((k u₁).2.trans (k u₂).2.symm))

/-- The run-time `shareAlways`: the shared `leanAlways` for
a binder whose display is the shared anonymous object, and a copy
otherwise, so that a binder with a name keeps it. The display test reads the
annotation's address, never its value: each branch is the same binder (the
annotation is a subsingleton), so the result is a subsingleton and does not
depend on the address (`withPtrAddr`'s side condition). -/
def BinderMeta.shareAlwaysImpl (mb : BinderMeta) : BinderMeta :=
  (BinderMeta.withAddrEq mb.display fun a => BinderMeta.withAddrEq BinderDisplay.anon fun b =>
    if a == b then ⟨BinderMeta.leanAlways, BinderMeta.leanAlways_eq mb⟩
    else ⟨{ mb with pw := .ifAllZero [] }, rfl⟩).1

/-- The compiler runs `shareAlwaysImpl` for `shareAlways`: the same binder. -/
@[csimp] theorem BinderMeta.shareAlways_eq_impl :
    @BinderMeta.shareAlways = @BinderMeta.shareAlwaysImpl := by
  funext mb
  unfold BinderMeta.shareAlwaysImpl
  exact (Subtype.property
    (BinderMeta.withAddrEq (c := { mb with pw := .ifAllZero [] }) mb.display _)).symm

/-- `{ mb with pw }`, without a new object where an equal one exists: `mb`
itself when both data are `never`, the shared `leanAlways` for a
binder whose new datum is `ifAllZero []` and which carries no
name (`shareAlways`; `BinderMeta.withPw_eq`). -/
@[inline] def BinderMeta.withPw (mb : BinderMeta) (pw : PropWhen) : BinderMeta :=
  if pw.isNever && mb.pw.isNever then mb
  else if !pw.hasParams && !pw.isNever then BinderMeta.shareAlways mb
  else { mb with pw }

theorem BinderMeta.withPw_eq (mb : BinderMeta) (pw : PropWhen) :
    mb.withPw pw = { mb with pw } := by
  obtain ⟨p, d⟩ := mb
  unfold BinderMeta.withPw
  split
  · next h =>
    simp only [Bool.and_eq_true, PropWhen.isNever_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · split
    · next h =>
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨hp, hn⟩ := h
      cases pw with
      | never => simp at hn
      | ifAllZero ps =>
        cases ps with
        | nil => rfl
        | cons q qs => simp at hp
    · rfl

/-- A binder's share of its node's hash: the hash of `pw`. -/
@[inline] def BinderMeta.hashData (m : BinderMeta) : UInt64 :=
  Hashable.hash m.pw

/-- Metadata carried by a `letE`: Lean's `nonDep` flag. A let's resource mode
stays in its record's let header, which the reader does not keep: kernel terms
carry no modes. Conversion never compares the metadata: the annotation pass
substitutes every let away before a term is inferred or compared, and the
model reads none of it.

`display` is the let's display annotation, its Lean name (step 6b): a
subsingleton, so none of the above sees it. -/
structure LetMeta where
  nonDep : Bool := false
  display : Squash Name := LetDisplay.anon
  deriving DecidableEq, Repr

instance : Inhabited LetMeta := ⟨{}⟩

/-- A let's share of its node's hash: none. -/
@[inline] def LetMeta.hashData (_l : LetMeta) : UInt64 := 0

/-- Literals. -/
inductive Literal where
  | natVal (n : Nat)
  | strVal (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- Full-limb hash of the remaining 64-bit GMP limbs of a `Nat` (never
truncates to `n mod 2^64`). -/
def Literal.hashNatLimbs (n : Nat) (acc : UInt64) : UInt64 :=
  if _h : n = 0 then acc
  else Literal.hashNatLimbs (n >>> 64) (mixHash acc (UInt64.ofNat n))
termination_by n
decreasing_by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

/-- Full-limb hash of a `Nat` literal: fast single-step for `n < 2^64`,
mixing every 64-bit limb for arbitrary-precision values. -/
@[inline] def Literal.hashNat (n : Nat) : UInt64 :=
  let h0 := mixHash 1 (UInt64.ofNat n)
  let hi := n >>> 64
  if hi == 0 then h0 else Literal.hashNatLimbs hi h0

/-- Full-limb structural hash of a `Literal`. -/
@[inline] def Literal.hash : Literal → UInt64
  | .natVal n => mixHash 3 (Literal.hashNat n)
  | .strVal s => mixHash 5 (Hashable.hash s)

instance : Hashable Literal := ⟨Literal.hash⟩

instance : LawfulHashable Literal where
  hash_eq a b h := by
    have hab : a = b := eq_of_beq h
    cases hab
    rfl

/-- Identity-first decidable equality on literals: short-circuits identical
`Literal` pointers and identical `Nat` pointers in `O(1)` before invoking GMP
`__gmpz_cmp`. -/
@[inline] def Literal.ptrDec (a b : Literal) : Decidable (a = b) :=
  withPtrEqDecEq (@withPtrEq Literal) (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | .natVal n, .natVal m =>
      match withPtrEqDecEq (@withPtrEq Nat) (fun _ _ _ _ => rfl) n m (fun _ => Nat.decEq n m) with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (fun e => h (Literal.natVal.inj e))
    | .strVal s, .strVal t =>
      if h : s = t then isTrue (by rw [h]) else isFalse (fun e => h (Literal.strVal.inj e))
    | .natVal _, .strVal _ | .strVal _, .natVal _ =>
      isFalse (fun e => Literal.noConfusion e)

/-- Does the level mention a parameter (the official kernel's
`level.has_param`)?  The specification of the `hasLP` bit of a
`.sort`/`.const` node.  Compiled code reads the level's cached bit
instead (`levelHasParam_eq_csimp`): as a walk it would visit a level
shared as a DAG once per path, and the ∀ rule's `imax` fold can build
levels whose tree is exponentially larger than their DAG. -/
def levelHasParam : Level → Bool
  | .zero => false
  | .param _ => true
  | .succ u => levelHasParam u
  | .max u v | .imax u v => levelHasParam u || levelHasParam v

/-- The walk is the cached bit. -/
theorem levelHasParam_eq_hasParamData : ∀ u : Level, levelHasParam u = u.hasParamData
  | .zero => rfl
  | .param _ => rfl
  | .succ u => by rw [levelHasParam, levelHasParam_eq_hasParamData u]; rfl
  | .max u v => by
    rw [levelHasParam, levelHasParam_eq_hasParamData u, levelHasParam_eq_hasParamData v]; rfl
  | .imax u v => by
    rw [levelHasParam, levelHasParam_eq_hasParamData u, levelHasParam_eq_hasParamData v]; rfl

/-- `levelHasParam` runs as the `O(1)` field read: `@[csimp]` on a
kernel-checked equality, placed before `levelsHaveParam` and
`Expr.data` so that their compiled code is rewritten. -/
@[csimp] theorem levelHasParam_eq_csimp : @levelHasParam = @Level.hasParamData :=
  funext levelHasParam_eq_hasParamData

/-- `levelHasParam` over a `const` node's level arguments. -/
def levelsHaveParam : List Level → Bool
  | [] => false
  | u :: us => levelHasParam u || levelsHaveParam us

/-- A level's hash: the cached `@[computed_field]`, so a `.sort`/`.const`
node's `hash` field is `O(1)` in the level's size *and* exact. -/
@[inline] def levelHash (u : Level) : UInt64 := u.hashData

/-- `levelHash` folded over a level list. -/
def levelsHash : List Level → UInt64
  | [] => 13
  | u :: us => mixHash (levelHash u) (levelsHash us)

/-! ## The packed node word

`Lean.Expr` stores its derived data in one `UInt64` (`Lean.Expr.Data`:
a 32-bit hash, a 20-bit `looseBVarRange`, flags).  `Ix.Kernel.Expr` does
the same, with one `@[computed_field] data : (md : Mode) → Expr md → UInt64`
whose layout is

| bits | field | width |
|---|---|---|
| 63…32 | `hash` (32-bit bijective `mix32` hash) | 32 |
| 31 | *reserved* (always 0) | 1 |
| 30…16 | `bvarB`, the loose-bvar bound | 15 |
| 15…1 | `fvarB`, the fvar range | 15 |
| 0 | `hasLP` | 1 |

The two ranges **saturate** at `satRange = 2^15 - 1`: a node whose
raw stored field `bvarBRaw`/`fvarBRaw` reaches `satRange` marks the
bound as saturated, so `bvarB`/`fvarB` recomputes the exact bound on
demand (for leaf/constructor nodes it is at least `satRange`, while
for binder nodes lowering a saturated body bound by 1 may drop below
`satRange`).  Saturation is a *representation* decision and costs
nothing logically — `Expr.bvarB`/`Expr.fvarB` remain the exact
functions `Expr.bvarBound`/`Expr.fvarRange` (`bvarB_eq`, `fvarB_eq`),
because the accessors fall back to a memoized exact walk on the
saturated branch.  What saturation costs is *performance*, and only
on terms that saturate: the `O(1)` field read becomes an `O(DAG)`
walk.

The packing is written with **arithmetic**, not bitwise, operators
(`* 4294967296` / `* 65536` for shifts, `/ 4294967296` / `/ 65536 % 32768`
for field reads): LLVM emits shifts and masks, and every roundtrip lemma
below is `omega` after `UInt64.toNat`. -/

/-- Saturation value of the two 15-bit range fields: a stored
`satRange` triggers an on-demand exact recomputation in `bvarB`/`fvarB`. -/
def satRange : Nat := 32767

/-- Assemble the packed word from a 32-bit hash, two 15-bit ranges and
the level-param flag.  Sums, not `|||`: the fields are disjoint, so
addition *is* the bitwise join, and the arithmetic form makes the
roundtrip lemmas `omega`-provable. -/
@[inline] def packData (h b f : UInt64) (lp : Bool) : UInt64 :=
  h * 4294967296 + b * 65536 + f * 2 + lp.toUInt64

/-- Hash field of a packed word (bits 63…32). -/
@[inline] def hashOfData (w : UInt64) : UInt64 := w / 4294967296

/-- Loose-bvar-bound field of a packed word (bits 30…16). -/
@[inline] def bvarOfData (w : UInt64) : UInt64 := w / 65536 % 32768

/-- Fvar-range field of a packed word (bits 15…1). -/
@[inline] def fvarOfData (w : UInt64) : UInt64 := w / 2 % 32768

/-- Has-level-param field of a packed word (bit 0). -/
@[inline] def lpOfData (w : UInt64) : Bool := w % 2 == 1

/-- Truncate a mixed hash to the packed word's 32 bits. -/
@[inline] def hash32 (w : UInt64) : UInt64 := w % 4294967296

/-- Combine two 32-bit hashes (held in `UInt64`s) with Init's `mixHash32`
(`lean_uint32_mix_hash`, the MurmurHash3_x86_32 block step), which is a
bijection in each argument when the other is fixed. -/
@[inline] def mix32 (h k : UInt64) : UInt64 :=
  (mixHash32 h.toUInt32 k.toUInt32).toUInt64

/-- A leaf's range field: `n + 1`, saturating. -/
@[inline] def satSucc (n : Nat) : UInt64 := UInt64.ofNat (min (n + 1) satRange)

/-- A binder's range field: the body's bound less one, saturating
(a saturated body keeps a saturated bound — the stored value means
"at least", and subtracting from it would under-approximate). -/
@[inline] def satPred (x : UInt64) : UInt64 :=
  if x == 32767 then 32767 else if x == 0 then 0 else x - 1

/-! ### The packing roundtrip -/

theorem bvarOfData_lt (w : UInt64) : (bvarOfData w).toNat < 32768 := by
  simp [bvarOfData, UInt64.toNat_mod]; omega

theorem fvarOfData_lt (w : UInt64) : (fvarOfData w).toNat < 32768 := by
  simp [fvarOfData, UInt64.toNat_mod]; omega

theorem satSucc_lt (n : Nat) : (satSucc n).toNat < 32768 := by
  simp [satSucc, satRange]; omega

/-- `UInt64.max` transports to `Nat.max` through `toNat`. -/
theorem toNat_max (a b : UInt64) : (max a b).toNat = max a.toNat b.toNat := by
  simp only [Max.max]
  split <;> rename_i h <;> simp_all [UInt64.le_iff_toNat_le] <;> omega

/-- Predecessor on a `UInt64` known to be nonzero. -/
theorem toNat_sub_one {x : UInt64} (h : x.toNat ≠ 0) :
    (x - 1).toNat = x.toNat - 1 := by
  have hs := UInt64.toNat_lt_size x
  simp only [UInt64.size] at hs
  simp only [UInt64.toNat_sub, UInt64.toNat_one]
  omega

theorem satPred_lt {x : UInt64} (hx : x.toNat < 32768) :
    (satPred x).toNat < 32768 := by
  unfold satPred
  split
  · decide
  · split
    · decide
    · rename_i h₁ h₂
      have hne : x.toNat ≠ 0 := by
        simpa [← UInt64.toNat_inj] using h₂
      rw [toNat_sub_one hne]
      omega

theorem max_lt_32768 {a b : UInt64} (ha : a.toNat < 32768)
    (hb : b.toNat < 32768) : (max a b).toNat < 32768 := by
  rw [toNat_max]; omega

theorem hashOfData_pack (h b f : UInt64) (lp : Bool)
    (hh : h.toNat < 4294967296) (hb : b.toNat < 32768) (hf : f.toNat < 32768) :
    hashOfData (packData h b f lp) = h := by
  apply UInt64.toNat_inj.mp
  cases lp <;>
  · simp [hashOfData, packData, Bool.toUInt64, UInt64.toNat_add, UInt64.toNat_mul,
      UInt64.toNat_div]
    omega

theorem bvarOfData_pack (h b f : UInt64) (lp : Bool)
    (hb : b.toNat < 32768) (hf : f.toNat < 32768) :
    bvarOfData (packData h b f lp) = b := by
  apply UInt64.toNat_inj.mp
  cases lp <;>
  · simp [bvarOfData, packData, Bool.toUInt64, UInt64.toNat_add, UInt64.toNat_mul,
      UInt64.toNat_div, UInt64.toNat_mod]
    omega

theorem fvarOfData_pack (h b f : UInt64) (lp : Bool)
    (_hb : b.toNat < 32768) (hf : f.toNat < 32768) :
    fvarOfData (packData h b f lp) = f := by
  apply UInt64.toNat_inj.mp
  cases lp <;>
  · simp [fvarOfData, packData, Bool.toUInt64, UInt64.toNat_add, UInt64.toNat_mul,
      UInt64.toNat_div, UInt64.toNat_mod]
    omega

theorem lpOfData_pack (h b f : UInt64) (lp : Bool)
    (_hb : b.toNat < 32768) (_hf : f.toNat < 32768) :
    lpOfData (packData h b f lp) = lp := by
  cases lp <;>
  · simp [lpOfData, packData, Bool.toUInt64, ← UInt64.toNat_inj, UInt64.toNat_add,
      UInt64.toNat_mul, UInt64.toNat_mod]
    omega

/-! ### Fast branchless + closed-term data combiners for recursive constructors -/

private theorem nat_mul_two_pow_add_eq_or (a c k : Nat) (hc : c < 2 ^ k) :
    a * 2 ^ k + c = (a * 2 ^ k) ||| c := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.mul_comm a (2 ^ k), Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul]
  by_cases hi : i < k
  · have hge : ¬ k ≤ i := Nat.not_le_of_lt hi
    simp [hi, hge]
  · have hge : k ≤ i := Nat.le_of_not_lt hi
    have hc0 : c.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    simp [hi, hge, hc0]

private theorem packData_eq_lor (h b f : UInt64) (lp : Bool)
    (hb : b.toNat < 32768) (hf : f.toNat < 32768) :
    packData h b f lp =
      (h <<< 32) ||| (b * 65536) ||| (f * 2) ||| lp.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have hlp : lp.toUInt64.toNat < 2 := by cases lp <;> decide
  have hf2 : f.toNat * 2 + lp.toUInt64.toNat < 2 ^ 16 := by omega
  have hb16 : b.toNat * 65536 + (f.toNat * 2 + lp.toUInt64.toNat) < 2 ^ 32 := by omega
  have h1 : f.toNat * 2 + lp.toUInt64.toNat = (f.toNat * 2) ||| lp.toUInt64.toNat :=
    nat_mul_two_pow_add_eq_or f.toNat lp.toUInt64.toNat 1 hlp
  have h2 : b.toNat * 65536 + (f.toNat * 2 + lp.toUInt64.toNat) =
      (b.toNat * 65536) ||| ((f.toNat * 2) ||| lp.toUInt64.toNat) := by
    rw [nat_mul_two_pow_add_eq_or b.toNat (f.toNat * 2 + lp.toUInt64.toNat) 16 hf2, h1]
  have h3 : h.toNat * 4294967296 + (b.toNat * 65536 + (f.toNat * 2 + lp.toUInt64.toNat)) =
      (h.toNat * 4294967296) ||| ((b.toNat * 65536) ||| ((f.toNat * 2) ||| lp.toUInt64.toNat)) := by
    rw [nat_mul_two_pow_add_eq_or h.toNat _ 32 hb16, h2]
  have hsh : (h <<< 32).toNat = (h.toNat * 4294967296) % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 by decide,
      Nat.shiftLeft_eq]
  have hbm : (b * 65536).toNat = b.toNat * 65536 := by
    rw [UInt64.toNat_mul, show (65536 : UInt64).toNat = 65536 by decide]; omega
  have hfm : (f * 2).toNat = f.toNat * 2 := by
    rw [UInt64.toNat_mul, show (2 : UInt64).toNat = 2 by decide]; omega
  have hlhs : (packData h b f lp).toNat =
      (h.toNat * 4294967296 + (b.toNat * 65536 + (f.toNat * 2 + lp.toUInt64.toNat))) % 2 ^ 64 := by
    simp only [packData, UInt64.toNat_add, UInt64.toNat_mul,
      show (4294967296 : UInt64).toNat = 4294967296 by decide,
      show (65536 : UInt64).toNat = 65536 by decide,
      show (2 : UInt64).toNat = 2 by decide]
    omega
  rw [hlhs, h3]
  simp only [UInt64.toNat_or, hsh, hbm, hfm]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
    Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_mod_two_pow]
  by_cases hi : i < 64
  · simp [hi, Bool.or_assoc]
  · have hge : 31 ≤ i := Nat.le_trans (by decide : 31 ≤ 64) (Nat.le_of_not_lt hi)
    have hb0 : (b.toNat * 65536).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (by decide : 0 < 65536)) (by decide : 32768 * 65536 ≤ 2 ^ 31))
        (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    have hf0 : (f.toNat * 2).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hf (by decide : 0 < 2)) (by decide : 32768 * 2 ≤ 2 ^ 31))
        (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    have hl0 : lp.toUInt64.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (Nat.lt_trans hlp (by decide : 2 < 2 ^ 31))
        (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    simp [hi, hb0, hf0, hl0]

private theorem packData_hash32 (w b f : UInt64) (lp : Bool) :
    packData (hash32 w) b f lp = packData w b f lp := by
  apply UInt64.toNat_inj.mp
  simp only [packData, hash32, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod,
    show (4294967296 : UInt64).toNat = 4294967296 by decide]
  omega

private theorem toUInt32_hash32 (w : UInt64) : (hash32 w).toUInt32 = w.toUInt32 := by
  apply UInt32.toNat_inj.mp
  simp only [hash32, UInt64.toNat_toUInt32, UInt64.toNat_mod,
    show (4294967296 : UInt64).toNat = 4294967296 by decide]
  omega

private theorem toUInt32_toUInt64 (x : UInt32) : x.toUInt64.toUInt32 = x := by
  apply UInt32.toNat_inj.mp
  have hx := UInt32.toNat_lt_size x
  simp only [UInt32.size] at hx
  simp only [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt hx

private theorem hashOfData_eq_shr (w : UInt64) : hashOfData w = w >>> 32 := by
  apply UInt64.toNat_inj.mp
  rw [hashOfData, UInt64.toNat_div, UInt64.toNat_shiftRight,
    show (32 : UInt64).toNat % 64 = 32 by decide, Nat.shiftRight_eq_div_pow]
  rfl

private theorem land_bvar_eq (w : UInt64) :
    (w &&& 0x7FFF0000) = bvarOfData w * 65536 := by
  apply UInt64.toNat_inj.mp
  have hbm : (bvarOfData w * 65536).toNat = (bvarOfData w).toNat * 65536 := by
    have hlt := bvarOfData_lt w
    rw [UInt64.toNat_mul, show (65536 : UInt64).toNat = 65536 by decide]; omega
  rw [UInt64.toNat_and, hbm]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show (0x7FFF0000 : UInt64).toNat = (2 ^ 15 - 1) <<< 16 by decide,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    show (65536 : Nat) = 2 ^ 16 by decide, Nat.mul_comm _ (2 ^ 16), Nat.testBit_two_pow_mul]
  by_cases hge : 16 ≤ i
  · rw [decide_eq_true hge, Bool.true_and, Bool.true_and]
    rw [bvarOfData, UInt64.toNat_mod, UInt64.toNat_div,
      show (32768 : UInt64).toNat = 2 ^ 15 by decide,
      show (65536 : UInt64).toNat = 2 ^ 16 by decide,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.sub_add_cancel hge, Bool.and_comm]
  · simp [hge]

private theorem land_fvar_eq (w : UInt64) :
    (w &&& 0xFFFE) = fvarOfData w * 2 := by
  apply UInt64.toNat_inj.mp
  have hfm : (fvarOfData w * 2).toNat = (fvarOfData w).toNat * 2 := by
    have hlt := fvarOfData_lt w
    rw [UInt64.toNat_mul, show (2 : UInt64).toNat = 2 by decide]; omega
  rw [UInt64.toNat_and, hfm]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show (0xFFFE : UInt64).toNat = (2 ^ 15 - 1) <<< 1 by decide,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    show (2 : Nat) = 2 ^ 1 by decide, Nat.mul_comm _ (2 ^ 1), Nat.testBit_two_pow_mul]
  by_cases hge : 1 ≤ i
  · rw [decide_eq_true hge, Bool.true_and, Bool.true_and]
    rw [fvarOfData, UInt64.toNat_mod, UInt64.toNat_div,
      show (32768 : UInt64).toNat = 2 ^ 15 by decide,
      show (2 : UInt64).toNat = 2 ^ 1 by decide,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.sub_add_cancel hge, Bool.and_comm]
  · simp [hge]

private theorem land_one_eq (w : UInt64) :
    (w &&& 1) = (lpOfData w).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  unfold lpOfData
  have hmod : (w % 2).toNat = w.toNat % 2 := by
    rw [UInt64.toNat_mod]; rfl
  by_cases h : w.toNat % 2 = 1
  · have h1 : (w % 2 == 1) = true := by
      rw [beq_iff_eq, ← UInt64.toNat_inj, hmod]; exact h
    rw [h1, show (2 ^ 1 : Nat) = 2 by decide, h]; rfl
  · have h0 : w.toNat % 2 = 0 := by omega
    have h1 : (w % 2 == 1) = false := by
      rw [beq_eq_false_iff_ne, Ne, ← UInt64.toNat_inj, hmod,
        show (1 : UInt64).toNat = 1 by decide]
      omega
    rw [h1, show (2 ^ 1 : Nat) = 2 by decide, h0]; rfl

private theorem land_one_or_eq (a b : UInt64) :
    ((a ||| b) &&& 1) = (lpOfData a || lpOfData b).toUInt64 := by
  have hdist : ((a ||| b) &&& 1) = (a &&& 1) ||| (b &&& 1) := by
    apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    simp only [UInt64.toNat_and, UInt64.toNat_or, Nat.testBit_and, Nat.testBit_or]
    cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> cases (1 : UInt64).toNat.testBit i <;> rfl
  rw [hdist, land_one_eq, land_one_eq]
  cases lpOfData a <;> cases lpOfData b <;> decide

private theorem land_lo31_eq (w : UInt64) :
    (w &&& 0x7FFFFFFF) = (bvarOfData w * 65536) ||| (fvarOfData w * 2) ||| (lpOfData w).toUInt64 := by
  rw [← land_bvar_eq, ← land_fvar_eq, ← land_one_eq]
  apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
  simp only [UInt64.toNat_and, UInt64.toNat_or, Nat.testBit_and, Nat.testBit_or]
  have hm : (0x7FFFFFFF : UInt64).toNat =
      (0x7FFF0000 : UInt64).toNat ||| (0xFFFE : UInt64).toNat ||| (1 : UInt64).toNat := by decide
  rw [hm, Nat.testBit_or, Nat.testBit_or]
  cases w.toNat.testBit i <;>
    cases (0x7FFF0000 : UInt64).toNat.testBit i <;>
    cases (0xFFFE : UInt64).toNat.testBit i <;>
    cases (1 : UInt64).toNat.testBit i <;> rfl

private theorem max_mul_eq (a b c : UInt64) (hc : 0 < c.toNat)
    (ha : a.toNat * c.toNat < 2 ^ 64) (hb : b.toNat * c.toNat < 2 ^ 64) :
    (if a * c < b * c then b * c else a * c) = max a b * c := by
  have hac : (a * c).toNat = a.toNat * c.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt ha
  have hbc : (b * c).toNat = b.toNat * c.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt hb
  by_cases hlt : a * c < b * c
  · rw [ite_eq_left hlt]
    have hltN : a.toNat < b.toNat := by
      have h1 : a.toNat * c.toNat < b.toNat * c.toNat := by
        rw [← hac, ← hbc]; exact UInt64.lt_iff_toNat_lt.mp hlt
      exact Nat.lt_of_mul_lt_mul_right h1
    have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hltN)
    simp only [Max.max, ite_eq_left hle]
  · rw [ite_eq_right hlt]
    have hgeN : b.toNat ≤ a.toNat := by
      have h1 : ¬ a.toNat * c.toNat < b.toNat * c.toNat := by
        rw [← hac, ← hbc]; exact fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
      have hle' : b.toNat * c.toNat ≤ a.toNat * c.toNat := Nat.le_of_not_lt h1
      exact Nat.le_of_mul_le_mul_right hle' hc
    by_cases heq : a = b
    · subst heq; simp only [Max.max, ite_eq_left (UInt64.le_refl a)]
    · have hnotle : ¬ a ≤ b := fun h => heq (UInt64.toNat_inj.mp (Nat.le_antisymm (UInt64.le_iff_toNat_le.mp h) hgeN))
      simp only [Max.max, ite_eq_right hnotle]

private theorem satPred_mul_65536 (w : UInt64) :
    (let bb := w &&& 0x7FFF0000
     if bb == 0 || bb == 0x7FFF0000 then bb else bb - 0x10000) =
      satPred (bvarOfData w) * 65536 := by
  dsimp only
  rw [land_bvar_eq w]
  have hlt := bvarOfData_lt w
  have hmul : (bvarOfData w * 65536).toNat = (bvarOfData w).toNat * 65536 := by
    rw [UInt64.toNat_mul, show (65536 : UInt64).toNat = 65536 by decide]; omega
  unfold satPred
  by_cases hsat : bvarOfData w = 32767
  · rw [hsat]; decide
  · have hsatB : (bvarOfData w == 32767) = false := beq_eq_false_iff_ne.mpr hsat
    rw [hsatB]
    by_cases h0 : bvarOfData w = 0
    · rw [h0]; decide
    · have h0B : (bvarOfData w == 0) = false := beq_eq_false_iff_ne.mpr h0
      rw [h0B]
      have hne0 : (bvarOfData w * 65536 == 0) = false := by
        rw [beq_eq_false_iff_ne, Ne, ← UInt64.toNat_inj, hmul]
        have : (bvarOfData w).toNat ≠ 0 := fun hz => h0 (UInt64.toNat_inj.mp hz)
        simp only [UInt64.toNat_zero]; omega
      have hnesat : (bvarOfData w * 65536 == 0x7FFF0000) = false := by
        rw [beq_eq_false_iff_ne, Ne, ← UInt64.toNat_inj, hmul]
        have : (bvarOfData w).toNat ≠ 32767 := fun hs => hsat (UInt64.toNat_inj.mp hs)
        simp only [show (0x7FFF0000 : UInt64).toNat = 32767 * 65536 by decide]; omega
      rw [hne0, hnesat]
      simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      apply UInt64.toNat_inj.mp
      have hne0N : (bvarOfData w).toNat ≠ 0 := fun hz => h0 (UInt64.toNat_inj.mp hz)
      have hsub1 := toNat_sub_one hne0N
      have hle : (0x10000 : UInt64) ≤ bvarOfData w * 65536 := by
        rw [UInt64.le_iff_toNat_le, hmul, show (0x10000 : UInt64).toNat = 65536 by decide]; omega
      rw [UInt64.toNat_sub_of_le _ _ hle, hmul, UInt64.toNat_mul, hsub1,
        show (0x10000 : UInt64).toNat = 65536 by decide,
        Nat.mod_eq_of_lt (by simp only [UInt64.size]; omega : ((bvarOfData w).toNat - 1) * 65536 < UInt64.size)]
      omega

private theorem lor_lo31_le_one_imp (fd ad : UInt64) (h : ((fd ||| ad) &&& 0x7FFFFFFF) ≤ 1) :
    bvarOfData fd = 0 ∧ bvarOfData ad = 0 ∧ fvarOfData fd = 0 ∧ fvarOfData ad = 0 ∧
      ((fd ||| ad) &&& 0x7FFFFFFF) = (lpOfData fd || lpOfData ad).toUInt64 := by
  have hle : (((fd ||| ad) &&& 0x7FFFFFFF)).toNat ≤ 1 := UInt64.le_iff_toNat_le.mp h
  have hbit0 : ∀ i, 1 ≤ i → i < 31 → fd.toNat.testBit i = false ∧ ad.toNat.testBit i = false := by
    intro i hi1 hi31
    have hlt2 : (((fd ||| ad) &&& 0x7FFFFFFF)).toNat < 2 ^ i := by
      have : 2 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hi1; simpa using this
      omega
    have htb := Nat.testBit_lt_two_pow hlt2
    rw [UInt64.toNat_and, UInt64.toNat_or, Nat.testBit_and, Nat.testBit_or,
      show (0x7FFFFFFF : UInt64).toNat = 2 ^ 31 - 1 by decide,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi31, Bool.and_true] at htb
    exact Bool.or_eq_false_iff.mp htb
  have hb : ∀ w : UInt64, (∀ i, 1 ≤ i → i < 31 → w.toNat.testBit i = false) →
      bvarOfData w = 0 ∧ fvarOfData w = 0 := by
    intro w hw
    constructor
    · apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
      rw [bvarOfData, UInt64.toNat_mod, UInt64.toNat_div,
        show (32768 : UInt64).toNat = 2 ^ 15 by decide,
        show (65536 : UInt64).toNat = 2 ^ 16 by decide,
        Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, UInt64.toNat_zero, Nat.zero_testBit]
      by_cases hi : i < 15
      · rw [decide_eq_true hi, Bool.true_and]; exact hw (i + 16) (by omega) (by omega)
      · simp [hi]
    · apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
      rw [fvarOfData, UInt64.toNat_mod, UInt64.toNat_div,
        show (32768 : UInt64).toNat = 2 ^ 15 by decide,
        show (2 : UInt64).toNat = 2 ^ 1 by decide,
        Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, UInt64.toNat_zero, Nat.zero_testBit]
      by_cases hi : i < 15
      · rw [decide_eq_true hi, Bool.true_and]; exact hw (i + 1) (by omega) (by omega)
      · simp [hi]
  have hfd := hb fd (fun i h1 h31 => (hbit0 i h1 h31).1)
  have had := hb ad (fun i h1 h31 => (hbit0 i h1 h31).2)
  refine ⟨hfd.1, had.1, hfd.2, had.2, ?_⟩
  rw [← land_one_or_eq fd ad]
  apply UInt64.toNat_inj.mp
  have hrhs : ((fd ||| ad) &&& 1).toNat = (fd ||| ad).toNat % 2 := by
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [hrhs]
  have h1mod : (((fd ||| ad) &&& 0x7FFFFFFF)).toNat % 2 = (fd ||| ad).toNat % 2 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [show (2 : Nat) = 2 ^ 1 by decide, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [UInt64.toNat_and, Nat.testBit_and,
        show (0x7FFFFFFF : UInt64).toNat = 2 ^ 31 - 1 by decide,
        Nat.testBit_two_pow_sub_one]
      simp
    · simp [hi]
  rw [← h1mod]
  exact (Nat.mod_eq_of_lt (by omega : (((fd ||| ad) &&& 0x7FFFFFFF)).toNat < 2)).symm

private theorem land_7FFFFFFE_zero_imp (w : UInt64) (h : (w &&& 0x7FFFFFFE) = 0) :
    bvarOfData w = 0 ∧ fvarOfData w = 0 := by
  have hbit : ∀ i, 1 ≤ i → i < 31 → w.toNat.testBit i = false := by
    intro i hi1 hi31
    have h0 := congrArg (fun x : UInt64 => x.toNat.testBit i) h
    rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_zero, Nat.zero_testBit,
      show (0x7FFFFFFE : UInt64).toNat = (2 ^ 30 - 1) <<< 1 by decide,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
      decide_eq_true hi1, decide_eq_true (by omega : i - 1 < 30),
      Bool.true_and, Bool.and_true] at h0
    exact h0
  constructor
  · apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    rw [bvarOfData, UInt64.toNat_mod, UInt64.toNat_div,
      show (32768 : UInt64).toNat = 2 ^ 15 by decide,
      show (65536 : UInt64).toNat = 2 ^ 16 by decide,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, UInt64.toNat_zero, Nat.zero_testBit]
    by_cases hi : i < 15
    · rw [decide_eq_true hi, Bool.true_and]; exact hbit (i + 16) (by omega) (by omega)
    · simp [hi]
  · apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    rw [fvarOfData, UInt64.toNat_mod, UInt64.toNat_div,
      show (32768 : UInt64).toNat = 2 ^ 15 by decide,
      show (2 : UInt64).toNat = 2 ^ 1 by decide,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, UInt64.toNat_zero, Nat.zero_testBit]
    by_cases hi : i < 15
    · rw [decide_eq_true hi, Bool.true_and]; exact hbit (i + 1) (by omega) (by omega)
    · simp [hi]

private theorem land_7FFEFFFE_zero_imp (w : UInt64) (h : (w &&& 0x7FFEFFFE) = 0) :
    satPred (bvarOfData w) = 0 ∧ fvarOfData w = 0 := by
  have hbit : ∀ i, (1 ≤ i ∧ i < 16) ∨ (17 ≤ i ∧ i < 31) → w.toNat.testBit i = false := by
    intro i hi
    have h0 := congrArg (fun x : UInt64 => x.toNat.testBit i) h
    rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_zero, Nat.zero_testBit,
      show (0x7FFEFFFE : UInt64).toNat = ((2 ^ 14 - 1) <<< 17) ||| ((2 ^ 15 - 1) <<< 1) by decide,
      Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one] at h0
    rcases hi with ⟨h1, h16⟩ | ⟨h17, h31⟩
    · rw [decide_eq_true h1, decide_eq_true (by omega : i - 1 < 15),
        Bool.true_and, Bool.or_true, Bool.and_true] at h0
      exact h0
    · rw [decide_eq_true h17, decide_eq_true (by omega : i - 17 < 14),
        Bool.true_and, Bool.true_or, Bool.and_true] at h0
      exact h0
  have hbLe1 : (bvarOfData w).toNat ≤ 1 := by
    have hdiv : (bvarOfData w).toNat / 2 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.zero_testBit, show (2 : Nat) = 2 ^ 1 by decide, Nat.testBit_div_two_pow,
        bvarOfData, UInt64.toNat_mod, UInt64.toNat_div,
        show (32768 : UInt64).toNat = 2 ^ 15 by decide,
        show (65536 : UInt64).toNat = 2 ^ 16 by decide,
        Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases hi : i + 1 < 15
      · rw [decide_eq_true hi, Bool.true_and]
        exact hbit ((i + 1) + 16) (Or.inr ⟨by omega, by omega⟩)
      · simp [hi]
    omega
  constructor
  · unfold satPred
    by_cases h0 : (bvarOfData w).toNat = 0
    · have : bvarOfData w = 0 := UInt64.toNat_inj.mp h0
      rw [this]; decide
    · have h1 : (bvarOfData w).toNat = 1 := by omega
      have : bvarOfData w = 1 := UInt64.toNat_inj.mp h1
      rw [this]; decide
  · apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    rw [fvarOfData, UInt64.toNat_mod, UInt64.toNat_div,
      show (32768 : UInt64).toNat = 2 ^ 15 by decide,
      show (2 : UInt64).toNat = 2 ^ 1 by decide,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, UInt64.toNat_zero, Nat.zero_testBit]
    by_cases hi : i < 15
    · rw [decide_eq_true hi, Bool.true_and]; exact hbit (i + 1) (Or.inl ⟨by omega, by omega⟩)
    · simp [hi]

private theorem uint64_or_eq_zero_iff (a b : UInt64) : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor <;> (apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i)
    · have h0 := congrArg (fun x : UInt64 => x.toNat.testBit i) h
      rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_zero, Nat.zero_testBit] at h0
      rw [UInt64.toNat_zero, Nat.zero_testBit]
      exact (Bool.or_eq_false_iff.mp h0).1
    · have h0 := congrArg (fun x : UInt64 => x.toNat.testBit i) h
      rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_zero, Nat.zero_testBit] at h0
      rw [UInt64.toNat_zero, Nat.zero_testBit]
      exact (Bool.or_eq_false_iff.mp h0).2
  · rintro ⟨rfl, rfl⟩; decide

/-- Fast packed-word combiner for `Expr.app`: identical to `packData` on
`(mix32, max bvar, max fvar, lp || lp)` (`combineAppData_eq`), with a
single-branch fast path for closed, fvar-free terms (`((fd ||| ad) &&& 0x7FFFFFFF) ≤ 1`),
shift-free in-place `max`, branchless `lp`, and zero redundant `% 2^32`. -/
@[inline] def combineAppData (fd ad : UInt64) : UInt64 :=
  let lo := (fd ||| ad) &&& 0x7FFFFFFF
  let low :=
    if lo ≤ 1 then lo
    else
      let bf := fd &&& 0x7FFF0000
      let ba := ad &&& 0x7FFF0000
      let b := if bf < ba then ba else bf
      let ff := fd &&& 0xFFFE
      let fa := ad &&& 0xFFFE
      let f := if ff < fa then fa else ff
      b ||| f ||| (lo &&& 1)
  let h32 := (mixHash32 (fd >>> 32).toUInt32 (ad >>> 32).toUInt32).toUInt64 <<< 32
  h32 ||| low

theorem combineAppData_eq (fd ad : UInt64) :
    combineAppData fd ad =
      packData (hash32 (mix32 (hashOfData fd) (hashOfData ad)))
        (max (bvarOfData fd) (bvarOfData ad))
        (max (fvarOfData fd) (fvarOfData ad))
        (lpOfData fd || lpOfData ad) := by
  rw [packData_hash32,
    packData_eq_lor _ _ _ _
      (max_lt_32768 (bvarOfData_lt _) (bvarOfData_lt _))
      (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _))]
  unfold combineAppData
  dsimp only
  have hhash : (mixHash32 (fd >>> 32).toUInt32 (ad >>> 32).toUInt32).toUInt64 =
      mix32 (hashOfData fd) (hashOfData ad) := by
    rw [mix32, hashOfData_eq_shr, hashOfData_eq_shr]
  rw [hhash]
  by_cases hle : ((fd ||| ad) &&& 0x7FFFFFFF) ≤ 1
  · rw [ite_eq_left hle]
    obtain ⟨hbf, hba, hff, hfa, hlo⟩ := lor_lo31_le_one_imp fd ad hle
    rw [hbf, hba, hff, hfa, hlo]
    simp only [Max.max, ite_eq_left (UInt64.le_refl 0), UInt64.zero_mul, UInt64.or_zero]
  · rw [ite_eq_right hle]
    rw [land_bvar_eq fd, land_bvar_eq ad, land_fvar_eq fd, land_fvar_eq ad]
    have hbf : (bvarOfData fd).toNat * (65536 : UInt64).toNat < 2 ^ 64 := by
      have := bvarOfData_lt fd; simp only [show (65536 : UInt64).toNat = 65536 by decide]; omega
    have hba : (bvarOfData ad).toNat * (65536 : UInt64).toNat < 2 ^ 64 := by
      have := bvarOfData_lt ad; simp only [show (65536 : UInt64).toNat = 65536 by decide]; omega
    have hff : (fvarOfData fd).toNat * (2 : UInt64).toNat < 2 ^ 64 := by
      have := fvarOfData_lt fd; simp only [show (2 : UInt64).toNat = 2 by decide]; omega
    have hfa : (fvarOfData ad).toNat * (2 : UInt64).toNat < 2 ^ 64 := by
      have := fvarOfData_lt ad; simp only [show (2 : UInt64).toNat = 2 by decide]; omega
    rw [max_mul_eq _ _ 65536 (by decide) hbf hba,
      max_mul_eq _ _ 2 (by decide) hff hfa]
    have hlp : (((fd ||| ad) &&& 0x7FFFFFFF) &&& 1) = (lpOfData fd || lpOfData ad).toUInt64 := by
      rw [UInt64.and_assoc, show (0x7FFFFFFF : UInt64) &&& 1 = 1 by decide, land_one_or_eq]
    rw [hlp]; simp only [UInt64.or_assoc]

/-- Fast packed-word combiner for `Expr.lam` and `Expr.forallE`: identical to
`packData` (`combineBinderData_eq`), with a single-check fast path covering all
closed, fvar-free binders (including `bvarB b ≤ 1`, i.e., single-binder terms
and non-dependent arrows) and shift-free in-place `satPred`/`max` on the general path. -/
@[inline] def combineBinderData (tagHash tyd bd : UInt64) (mLP : Bool) : UInt64 :=
  let lp := ((tyd ||| bd) &&& 1) ||| mLP.toUInt64
  let low :=
    if ((tyd &&& 0x7FFFFFFE) ||| (bd &&& 0x7FFEFFFE)) == 0 then lp
    else
      let bty := tyd &&& 0x7FFF0000
      let bb := bd &&& 0x7FFF0000
      let bb' := if bb == 0 || bb == 0x7FFF0000 then bb else bb - 0x10000
      let b := if bty < bb' then bb' else bty
      let fty := tyd &&& 0xFFFE
      let fb := bd &&& 0xFFFE
      let f := if fty < fb then fb else fty
      b ||| f ||| lp
  let h32 := (mixHash32 (mixHash32 tagHash.toUInt32 (tyd >>> 32).toUInt32)
      (bd >>> 32).toUInt32).toUInt64 <<< 32
  h32 ||| low

theorem combineBinderData_eq (tagHash tyd bd : UInt64) (mLP : Bool) :
    combineBinderData tagHash tyd bd mLP =
      packData (hash32 (mix32 (mix32 (hash32 tagHash) (hashOfData tyd)) (hashOfData bd)))
        (max (bvarOfData tyd) (satPred (bvarOfData bd)))
        (max (fvarOfData tyd) (fvarOfData bd))
        (lpOfData tyd || lpOfData bd || mLP) := by
  rw [packData_hash32,
    packData_eq_lor _ _ _ _
      (max_lt_32768 (bvarOfData_lt _) (satPred_lt (bvarOfData_lt _)))
      (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _))]
  unfold combineBinderData
  dsimp only
  have hhash : (mixHash32 (mixHash32 tagHash.toUInt32 (tyd >>> 32).toUInt32)
        (bd >>> 32).toUInt32).toUInt64 =
      mix32 (mix32 (hash32 tagHash) (hashOfData tyd)) (hashOfData bd) := by
    simp only [mix32, toUInt32_hash32, hashOfData_eq_shr, toUInt32_toUInt64]
  have hlp : (((tyd ||| bd) &&& 1) ||| mLP.toUInt64) =
      (lpOfData tyd || lpOfData bd || mLP).toUInt64 := by
    rw [land_one_or_eq]
    cases (lpOfData tyd || lpOfData bd) <;> cases mLP <;> decide
  rw [hhash, hlp]
  by_cases hfast : (((tyd &&& 0x7FFFFFFE) ||| (bd &&& 0x7FFEFFFE)) == 0) = true
  · rw [ite_eq_left hfast]
    have h0 := (uint64_or_eq_zero_iff _ _).mp (beq_iff_eq.mp hfast)
    obtain ⟨hbty, hfty⟩ := land_7FFFFFFE_zero_imp tyd h0.1
    obtain ⟨hbb, hfb⟩ := land_7FFEFFFE_zero_imp bd h0.2
    rw [hbty, hbb, hfty, hfb]
    simp only [Max.max, ite_eq_left (UInt64.le_refl 0), UInt64.zero_mul, UInt64.or_zero]
  · rw [ite_eq_right hfast]
    rw [land_bvar_eq tyd, satPred_mul_65536 bd, land_fvar_eq tyd, land_fvar_eq bd]
    have hbty : (bvarOfData tyd).toNat * (65536 : UInt64).toNat < 2 ^ 64 := by
      have := bvarOfData_lt tyd; simp only [show (65536 : UInt64).toNat = 65536 by decide]; omega
    have hbb : (satPred (bvarOfData bd)).toNat * (65536 : UInt64).toNat < 2 ^ 64 := by
      have := satPred_lt (bvarOfData_lt bd); simp only [show (65536 : UInt64).toNat = 65536 by decide]; omega
    have hfty : (fvarOfData tyd).toNat * (2 : UInt64).toNat < 2 ^ 64 := by
      have := fvarOfData_lt tyd; simp only [show (2 : UInt64).toNat = 2 by decide]; omega
    have hfb : (fvarOfData bd).toNat * (2 : UInt64).toNat < 2 ^ 64 := by
      have := fvarOfData_lt bd; simp only [show (2 : UInt64).toNat = 2 by decide]; omega
    rw [max_mul_eq _ _ 65536 (by decide) hbty hbb,
      max_mul_eq _ _ 2 (by decide) hfty hfb]
    simp only [UInt64.or_assoc]

/-- Fast packed-word combiner for `Expr.letE`: identical to `packData`
(`combineLetData_eq`), with a single-check fast path for closed, fvar-free lets
(including `bvarB b ≤ 1`) and shift-free in-place `satPred`/`max`. -/
@[inline] def combineLetData (tagHash tyd vd bd : UInt64) : UInt64 :=
  let lp := (tyd ||| vd ||| bd) &&& 1
  let low :=
    if ((tyd &&& 0x7FFFFFFE) ||| (vd &&& 0x7FFFFFFE) ||| (bd &&& 0x7FFEFFFE)) == 0 then lp
    else
      let bty := tyd &&& 0x7FFF0000
      let bv := vd &&& 0x7FFF0000
      let b1 := if bty < bv then bv else bty
      let bb := bd &&& 0x7FFF0000
      let bb' := if bb == 0 || bb == 0x7FFF0000 then bb else bb - 0x10000
      let b := if b1 < bb' then bb' else b1
      let fty := tyd &&& 0xFFFE
      let fv := vd &&& 0xFFFE
      let f1 := if fty < fv then fv else fty
      let fb := bd &&& 0xFFFE
      let f := if f1 < fb then fb else f1
      b ||| f ||| lp
  let h32 := (mixHash32 (mixHash32 (mixHash32 tagHash.toUInt32 (tyd >>> 32).toUInt32)
      (vd >>> 32).toUInt32) (bd >>> 32).toUInt32).toUInt64 <<< 32
  h32 ||| low

theorem combineLetData_eq (tagHash tyd vd bd : UInt64) :
    combineLetData tagHash tyd vd bd =
      packData (hash32 (mix32 (mix32 (mix32 (hash32 tagHash)
          (hashOfData tyd)) (hashOfData vd)) (hashOfData bd)))
        (max (max (bvarOfData tyd) (bvarOfData vd)) (satPred (bvarOfData bd)))
        (max (max (fvarOfData tyd) (fvarOfData vd)) (fvarOfData bd))
        (lpOfData tyd || lpOfData vd || lpOfData bd) := by
  rw [packData_hash32,
    packData_eq_lor _ _ _ _
      (max_lt_32768 (max_lt_32768 (bvarOfData_lt _) (bvarOfData_lt _))
        (satPred_lt (bvarOfData_lt _)))
      (max_lt_32768 (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _))
        (fvarOfData_lt _))]
  unfold combineLetData
  dsimp only
  have hhash : (mixHash32 (mixHash32 (mixHash32 tagHash.toUInt32 (tyd >>> 32).toUInt32)
        (vd >>> 32).toUInt32) (bd >>> 32).toUInt32).toUInt64 =
      mix32 (mix32 (mix32 (hash32 tagHash) (hashOfData tyd)) (hashOfData vd)) (hashOfData bd) := by
    simp only [mix32, toUInt32_hash32, hashOfData_eq_shr, toUInt32_toUInt64]
  have hlp : ((tyd ||| vd ||| bd) &&& 1) = (lpOfData tyd || lpOfData vd || lpOfData bd).toUInt64 := by
    have hdist : ((tyd ||| vd ||| bd) &&& 1) = (((tyd ||| vd) &&& 1) ||| (bd &&& 1)) := by
      apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
      simp only [UInt64.toNat_and, UInt64.toNat_or, Nat.testBit_and, Nat.testBit_or]
      cases tyd.toNat.testBit i <;> cases vd.toNat.testBit i <;>
        cases bd.toNat.testBit i <;> cases (1 : UInt64).toNat.testBit i <;> rfl
    rw [hdist, land_one_or_eq, land_one_eq]
    cases (lpOfData tyd || lpOfData vd) <;> cases lpOfData bd <;> decide
  rw [hhash, hlp]
  by_cases hfast : (((tyd &&& 0x7FFFFFFE) ||| (vd &&& 0x7FFFFFFE) ||| (bd &&& 0x7FFEFFFE)) == 0) = true
  · rw [ite_eq_left hfast]
    have h0 := (uint64_or_eq_zero_iff _ _).mp (beq_iff_eq.mp hfast)
    have h01 := (uint64_or_eq_zero_iff _ _).mp h0.1
    obtain ⟨hbty, hfty⟩ := land_7FFFFFFE_zero_imp tyd h01.1
    obtain ⟨hbv, hfv⟩ := land_7FFFFFFE_zero_imp vd h01.2
    obtain ⟨hbb, hfb⟩ := land_7FFEFFFE_zero_imp bd h0.2
    rw [hbty, hbv, hbb, hfty, hfv, hfb]
    simp only [Max.max, ite_eq_left (UInt64.le_refl 0), UInt64.zero_mul, UInt64.or_zero]
  · rw [ite_eq_right hfast]
    rw [land_bvar_eq tyd, land_bvar_eq vd, satPred_mul_65536 bd,
      land_fvar_eq tyd, land_fvar_eq vd, land_fvar_eq bd]
    have hbty : (bvarOfData tyd).toNat * (65536 : UInt64).toNat < 2 ^ 64 := by
      have := bvarOfData_lt tyd; simp only [show (65536 : UInt64).toNat = 65536 by decide]; omega
    have hbv : (bvarOfData vd).toNat * (65536 : UInt64).toNat < 2 ^ 64 := by
      have := bvarOfData_lt vd; simp only [show (65536 : UInt64).toNat = 65536 by decide]; omega
    have hb1 : (max (bvarOfData tyd) (bvarOfData vd)).toNat * (65536 : UInt64).toNat < 2 ^ 64 := by
      have := max_lt_32768 (bvarOfData_lt tyd) (bvarOfData_lt vd)
      simp only [show (65536 : UInt64).toNat = 65536 by decide]; omega
    have hbb : (satPred (bvarOfData bd)).toNat * (65536 : UInt64).toNat < 2 ^ 64 := by
      have := satPred_lt (bvarOfData_lt bd); simp only [show (65536 : UInt64).toNat = 65536 by decide]; omega
    have hfty : (fvarOfData tyd).toNat * (2 : UInt64).toNat < 2 ^ 64 := by
      have := fvarOfData_lt tyd; simp only [show (2 : UInt64).toNat = 2 by decide]; omega
    have hfv : (fvarOfData vd).toNat * (2 : UInt64).toNat < 2 ^ 64 := by
      have := fvarOfData_lt vd; simp only [show (2 : UInt64).toNat = 2 by decide]; omega
    have hf1 : (max (fvarOfData tyd) (fvarOfData vd)).toNat * (2 : UInt64).toNat < 2 ^ 64 := by
      have := max_lt_32768 (fvarOfData_lt tyd) (fvarOfData_lt vd)
      simp only [show (2 : UInt64).toNat = 2 by decide]; omega
    have hfb : (fvarOfData bd).toNat * (2 : UInt64).toNat < 2 ^ 64 := by
      have := fvarOfData_lt bd; simp only [show (2 : UInt64).toNat = 2 by decide]; omega
    rw [max_mul_eq _ _ 65536 (by decide) hbty hbv,
      max_mul_eq _ _ 65536 (by decide) hb1 hbb,
      max_mul_eq _ _ 2 (by decide) hfty hfv,
      max_mul_eq _ _ 2 (by decide) hf1 hfb]
    simp only [UInt64.or_assoc]

/-- Fast packed-word combiner for `Expr.proj`: preserves the lower 31 bits of
`ed` directly (`combineProjData_eq`) instead of unpacking and repacking
`bvar`, `fvar`, and `lp`. -/
@[inline] def combineProjData (tagHash ed : UInt64) : UInt64 :=
  let h32 := (mixHash32 tagHash.toUInt32 (ed >>> 32).toUInt32).toUInt64 <<< 32
  h32 ||| (ed &&& 0x7FFFFFFF)

theorem combineProjData_eq (tagHash ed : UInt64) :
    combineProjData tagHash ed =
      packData (hash32 (mix32 (hash32 tagHash) (hashOfData ed)))
        (bvarOfData ed) (fvarOfData ed) (lpOfData ed) := by
  rw [packData_hash32, packData_eq_lor _ _ _ _ (bvarOfData_lt _) (fvarOfData_lt _)]
  unfold combineProjData
  dsimp only
  have hhash : (mixHash32 tagHash.toUInt32 (ed >>> 32).toUInt32).toUInt64 =
      mix32 (hash32 tagHash) (hashOfData ed) := by
    simp only [mix32, toUInt32_hash32, hashOfData_eq_shr]
  rw [hhash, land_lo31_eq ed]
  simp only [UInt64.or_assoc]


/-- Kernel expressions.

`fvar idx type`: an opened variable, identified by its de Bruijn level
`idx` *and* its type.  Closed input terms contain no `fvar`s.

## The computed field (single packed word)

Every node carries a block of derived data, **computed once at
construction time** by Lean's `@[computed_field]` feature — mirroring
`Lean.Expr`'s own single-word packing:

* `hash`  — the node's 32-bit bijective (`mix32`) structural hash, packed
  into bits 63…32 of `data`, so hashing a term for a memo lookup is a
  field read instead of a traversal and every node keeps one scalar word;
* `bvarB` — the loose-bvar *bound*: the least `k` with
  `looseBVarsBounded k` (`Expr.bvarBound` is the same recurrence
  spelled as an ordinary function; `bvarB_eq` proves them equal).
  Instantiation at or above the bound is the identity;
* `fvarB` — the fvar *range*: max fvar index + 1 (`0` = fvar-free;
  `fvar` type annotations are not descended, matching the abstraction
  traversals — `Expr.fvarRange`).  Abstraction at or above the range
  is the identity;
* `hasLP` — has-level-param (`Expr.hasLevelParam`; the official
  kernel's `has_univ_param`).  Level instantiation on a node without
  it is the identity.

**One word holds all four** (`data`, the layout table above `satRange`),
keeping `Expr.app` in a 32-byte slab (header + 2 pointers + 1 `UInt64`).
`bvarB` and `fvarB` *saturate* at `satRange`; the accessors stay **exact**
by falling back, on the saturated branch alone, to a memoized walk
(`bvarBoundMemo`, `fvarRangeMemo` in `Kernel/ExprOps.lean`).

The *storage* is the compiler's (`Lean/Elab/ComputedFields.lean`),
enumerated in the trust census in `IxCK/Kernel/Cached/ExprNodes.lean`. -/
inductive Expr (md : Mode) where
  | bvar (i : Nat)
  | fvar (idx : Nat) (type : Expr md)
  | sort (u : Level)
  | const (n : Key md) (us : List Level)
  | app (f a : Expr md)
  | lam (type body : Expr md) (m : BinderMeta)
  | forallE (type body : Expr md) (m : BinderMeta)
  | letE (type value body : Expr md) (l : LetMeta)
  | lit (l : Literal)
  | proj (structName : Key md) (idx : Nat) (e : Expr md)
with
  /-- The packed derived-data word: `hash` (32) ǀ reserved (1) ǀ
  `bvarB` (15, saturating) ǀ `fvarB` (15, saturating) ǀ `hasLP` (1).

  Recursive constructors combine their children's 32-bit hashes with `mix32`
  (`mixHash32`), which is a bijection in each argument when the other is
  fixed: an application is `mix32 h_f h_a`, a binder or let-expression folds
  its tag (and binder metadata hash) and children in order, and a projection
  or `fvar` folds its 64-bit leaf values into one 32-bit tag word first.
  On any iterated chain `x ↦ C[x]` with fixed context `C`, the step is a
  bijection on `UInt32`, preventing short hash cycles.  Leaves mix their
  64-bit values with `mixHash` and keep its low 32 bits. -/
  @[computed_field] data : (md : Mode) → Expr md → UInt64
    | _, .bvar i =>
      packData (mixHash 3 (Hashable.hash i)) (satSucc i) 0 false
    | _, .fvar idx ty =>
      let tyd := ty.data
      packData (mix32 (mixHash 5 (Hashable.hash idx)) (hashOfData tyd))
        0 (satSucc idx) (lpOfData tyd)
    | _, .sort u =>
      packData (mixHash 7 (levelHash u)) 0 0 (levelHasParam u)
    | _, .const n us =>
      packData (mixHash 11 (mixHash (Hashable.hash n) (levelsHash us)))
        0 0 (levelsHaveParam us)
    | _, .app f a =>
      combineAppData f.data a.data
    | _, .lam ty b m =>
      combineBinderData (mixHash 29 m.hashData) ty.data b.data m.pw.hasParams
    | _, .forallE ty b m =>
      combineBinderData (mixHash 31 m.hashData) ty.data b.data m.pw.hasParams
    | _, .letE ty v b l =>
      combineLetData (if l.hashData == 0 then 37 else mixHash 37 l.hashData)
        ty.data v.data b.data
    | _, .lit l =>
      packData (mixHash 41 (Hashable.hash l)) 0 0 false
    | _, .proj s i e =>
      combineProjData (mixHash (mixHash 23 (Hashable.hash s)) (Hashable.hash i)) e.data
deriving DecidableEq, Repr, Inhabited

/-! ## The packed word's accessors

`hash` and `hasLP` are exact bit reads.  `bvarBRaw`/`fvarBRaw` are the
*saturating* reads: below `satRange` they are the exact bound
(`bvarBRaw_exact` in `Kernel/ExprOps.lean`, `fvarBRaw_exact` in
`Verify/Cached/Erase.lean`); at
`satRange` they mean "at least that", and `Expr.bvarB`/`Expr.fvarB`
(`Kernel/ExprOps.lean`) recover exactness there with a memoized
walk. -/

namespace Expr

/-- The node's 32-bit hash (`O(1)`, bits 63…32 of `Expr.data`).  The
recurrence reads exactly what `is_equal` in the official kernel reads
(`expr_eq_fn.cpp`) plus the validated `pw` datum (`BinderMeta.hashData`);
display annotations are subsingletons and invisible to hashing and equality. -/
@[inline] def hash (e : Expr md) : UInt64 := hashOfData e.data

/-- Compatibility accessor for the node's cached hash, now stored in the
upper 32 bits of `Expr.data`. -/
@[inline] def hashW (e : Expr md) : UInt64 := hashOfData e.data

/-- Has-level-param: is level instantiation ever non-trivial here?
One bit, so this read is *exact*. -/
@[inline] def hasLP (e : Expr md) : Bool := lpOfData e.data

/-- The stored loose-bvar bound, saturating at `satRange`. -/
@[inline] def bvarBRaw (e : Expr md) : Nat := (bvarOfData e.data).toNat

/-- The stored fvar range, saturating at `satRange`. -/
@[inline] def fvarBRaw (e : Expr md) : Nat := (fvarOfData e.data).toNat

end Expr

/-- Hashing is the packed computed field: `O(1)`, no traversal. -/
instance : Hashable (Expr md) := ⟨Expr.hash⟩

namespace Expr

/-! ### The stored ranges, constructor by constructor

Each equation is the packed word's recurrence read back through the
roundtrip lemmas; together they are what the exactness induction in
`Verify/Cached/Erase.lean` runs on. -/

theorem bvarBRaw_lt (e : Expr md) : e.bvarBRaw < 32768 := bvarOfData_lt _

theorem fvarBRaw_lt (e : Expr md) : e.fvarBRaw < 32768 := fvarOfData_lt _

private theorem toNat_satSucc (n : Nat) :
    (satSucc n).toNat = min (n + 1) satRange := by
  simp [satSucc, satRange]
  omega

private theorem toNat_satPred {x : UInt64} (_hx : x.toNat < 32768) :
    (satPred x).toNat = if x.toNat = satRange then satRange else x.toNat - 1 := by
  by_cases hs : x.toNat = satRange
  · have : x = 32767 := by rw [← UInt64.toNat_inj]; simpa [satRange] using hs
    simp [satPred, this, satRange]
  · have hne : x ≠ 32767 := by
      rw [Ne, ← UInt64.toNat_inj]; simpa [satRange] using hs
    by_cases hz : x.toNat = 0
    · have : x = 0 := by rw [← UInt64.toNat_inj]; simpa using hz
      simp [satPred, this, satRange]
    · have hz' : x ≠ 0 := by rw [Ne, ← UInt64.toNat_inj]; simpa using hz
      simp only [satPred, beq_iff_eq, hne, hz', ite_false, ite_eq_right hs,
        toNat_sub_one hz]

@[simp] theorem bvarBRaw_bvar (i : Nat) :
    ((Expr.bvar (md := md)) i).bvarBRaw = min (i + 1) satRange := by
  rw [Expr.bvarBRaw, Expr.data]
  show (bvarOfData (packData _ (satSucc i) 0 false)).toNat = _
  rw [bvarOfData_pack _ _ _ _ (satSucc_lt i) (by decide), toNat_satSucc]

@[simp] theorem bvarBRaw_fvar (idx : Nat) (ty : Expr md) :
    (Expr.fvar idx ty).bvarBRaw = 0 := by
  rw [Expr.bvarBRaw, Expr.data]
  show (bvarOfData (packData _ 0 (satSucc idx) _)).toNat = _
  rw [bvarOfData_pack _ _ _ _ (by decide) (satSucc_lt idx)]; rfl

@[simp] theorem bvarBRaw_sort (u : Level) : ((Expr.sort (md := md)) u).bvarBRaw = 0 := by
  rw [Expr.bvarBRaw, Expr.data]
  show (bvarOfData (packData _ 0 0 _)).toNat = _
  rw [bvarOfData_pack _ _ _ _ (by decide) (by decide)]; rfl

@[simp] theorem bvarBRaw_const (n : Key md) (us : List Level) :
    (Expr.const n us).bvarBRaw = 0 := by
  rw [Expr.bvarBRaw, Expr.data]
  show (bvarOfData (packData _ 0 0 _)).toNat = _
  rw [bvarOfData_pack _ _ _ _ (by decide) (by decide)]; rfl

@[simp] theorem bvarBRaw_lit (l : Literal) : ((Expr.lit (md := md)) l).bvarBRaw = 0 := by
  rw [Expr.bvarBRaw, Expr.data]
  show (bvarOfData (packData _ 0 0 _)).toNat = _
  rw [bvarOfData_pack _ _ _ _ (by decide) (by decide)]; rfl

@[simp] theorem bvarBRaw_app (f a : Expr md) :
    (Expr.app f a).bvarBRaw = max f.bvarBRaw a.bvarBRaw := by
  rw [Expr.bvarBRaw, Expr.data, combineAppData_eq]
  show (bvarOfData (packData _ (max _ _) (max _ _) _)).toNat = _
  rw [bvarOfData_pack _ _ _ _
    (max_lt_32768 (bvarOfData_lt _) (bvarOfData_lt _))
    (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _)), toNat_max]
  rfl

@[simp] theorem bvarBRaw_lam (ty b : Expr md) (m : BinderMeta) :
    (Expr.lam ty b m).bvarBRaw =
      max ty.bvarBRaw
        (if b.bvarBRaw = satRange then satRange else b.bvarBRaw - 1) := by
  rw [Expr.bvarBRaw, Expr.data, combineBinderData_eq]
  show (bvarOfData (packData _ (max _ (satPred _)) (max _ _) _)).toNat = _
  rw [bvarOfData_pack _ _ _ _
    (max_lt_32768 (bvarOfData_lt _) (satPred_lt (bvarOfData_lt _)))
    (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _)), toNat_max,
    toNat_satPred (bvarOfData_lt _)]
  rfl

@[simp] theorem bvarBRaw_forallE (ty b : Expr md) (m : BinderMeta) :
    (Expr.forallE ty b m).bvarBRaw =
      max ty.bvarBRaw
        (if b.bvarBRaw = satRange then satRange else b.bvarBRaw - 1) := by
  rw [Expr.bvarBRaw, Expr.data, combineBinderData_eq]
  show (bvarOfData (packData _ (max _ (satPred _)) (max _ _) _)).toNat = _
  rw [bvarOfData_pack _ _ _ _
    (max_lt_32768 (bvarOfData_lt _) (satPred_lt (bvarOfData_lt _)))
    (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _)), toNat_max,
    toNat_satPred (bvarOfData_lt _)]
  rfl

@[simp] theorem bvarBRaw_letE (ty v b : Expr md) (l : LetMeta) :
    (Expr.letE ty v b l).bvarBRaw =
      max (max ty.bvarBRaw v.bvarBRaw)
        (if b.bvarBRaw = satRange then satRange else b.bvarBRaw - 1) := by
  rw [Expr.bvarBRaw, Expr.data, combineLetData_eq]
  show (bvarOfData (packData _ (max (max _ _) (satPred _)) (max (max _ _) _)
    _)).toNat = _
  rw [bvarOfData_pack _ _ _ _
    (max_lt_32768 (max_lt_32768 (bvarOfData_lt _) (bvarOfData_lt _))
      (satPred_lt (bvarOfData_lt _)))
    (max_lt_32768 (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _))
      (fvarOfData_lt _)), toNat_max, toNat_max,
    toNat_satPred (bvarOfData_lt _)]
  rfl

@[simp] theorem bvarBRaw_proj (s : Key md) (i : Nat) (e : Expr md) :
    (Expr.proj s i e).bvarBRaw = e.bvarBRaw := by
  rw [Expr.bvarBRaw, Expr.data, combineProjData_eq]
  show (bvarOfData (packData _ _ _ _)).toNat = _
  rw [bvarOfData_pack _ _ _ _ (bvarOfData_lt _) (fvarOfData_lt _)]
  rfl

@[simp] theorem fvarBRaw_bvar (i : Nat) : ((Expr.bvar (md := md)) i).fvarBRaw = 0 := by
  rw [Expr.fvarBRaw, Expr.data]
  show (fvarOfData (packData _ (satSucc i) 0 false)).toNat = _
  rw [fvarOfData_pack _ _ _ _ (satSucc_lt i) (by decide)]; rfl

@[simp] theorem fvarBRaw_fvar (idx : Nat) (ty : Expr md) :
    (Expr.fvar idx ty).fvarBRaw = min (idx + 1) satRange := by
  rw [Expr.fvarBRaw, Expr.data]
  show (fvarOfData (packData _ 0 (satSucc idx) _)).toNat = _
  rw [fvarOfData_pack _ _ _ _ (by decide) (satSucc_lt idx), toNat_satSucc]

@[simp] theorem fvarBRaw_sort (u : Level) : ((Expr.sort (md := md)) u).fvarBRaw = 0 := by
  rw [Expr.fvarBRaw, Expr.data]
  show (fvarOfData (packData _ 0 0 _)).toNat = _
  rw [fvarOfData_pack _ _ _ _ (by decide) (by decide)]; rfl

@[simp] theorem fvarBRaw_const (n : Key md) (us : List Level) :
    (Expr.const n us).fvarBRaw = 0 := by
  rw [Expr.fvarBRaw, Expr.data]
  show (fvarOfData (packData _ 0 0 _)).toNat = _
  rw [fvarOfData_pack _ _ _ _ (by decide) (by decide)]; rfl

@[simp] theorem fvarBRaw_lit (l : Literal) : ((Expr.lit (md := md)) l).fvarBRaw = 0 := by
  rw [Expr.fvarBRaw, Expr.data]
  show (fvarOfData (packData _ 0 0 _)).toNat = _
  rw [fvarOfData_pack _ _ _ _ (by decide) (by decide)]; rfl

@[simp] theorem fvarBRaw_app (f a : Expr md) :
    (Expr.app f a).fvarBRaw = max f.fvarBRaw a.fvarBRaw := by
  rw [Expr.fvarBRaw, Expr.data, combineAppData_eq]
  show (fvarOfData (packData _ (max _ _) (max _ _) _)).toNat = _
  rw [fvarOfData_pack _ _ _ _
    (max_lt_32768 (bvarOfData_lt _) (bvarOfData_lt _))
    (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _)), toNat_max]
  rfl

@[simp] theorem fvarBRaw_lam (ty b : Expr md) (m : BinderMeta) :
    (Expr.lam ty b m).fvarBRaw = max ty.fvarBRaw b.fvarBRaw := by
  rw [Expr.fvarBRaw, Expr.data, combineBinderData_eq]
  show (fvarOfData (packData _ (max _ (satPred _)) (max _ _) _)).toNat = _
  rw [fvarOfData_pack _ _ _ _
    (max_lt_32768 (bvarOfData_lt _) (satPred_lt (bvarOfData_lt _)))
    (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _)), toNat_max]
  rfl

@[simp] theorem fvarBRaw_forallE (ty b : Expr md) (m : BinderMeta) :
    (Expr.forallE ty b m).fvarBRaw = max ty.fvarBRaw b.fvarBRaw := by
  rw [Expr.fvarBRaw, Expr.data, combineBinderData_eq]
  show (fvarOfData (packData _ (max _ (satPred _)) (max _ _) _)).toNat = _
  rw [fvarOfData_pack _ _ _ _
    (max_lt_32768 (bvarOfData_lt _) (satPred_lt (bvarOfData_lt _)))
    (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _)), toNat_max]
  rfl

@[simp] theorem fvarBRaw_letE (ty v b : Expr md) (l : LetMeta) :
    (Expr.letE ty v b l).fvarBRaw =
      max (max ty.fvarBRaw v.fvarBRaw) b.fvarBRaw := by
  rw [Expr.fvarBRaw, Expr.data, combineLetData_eq]
  show (fvarOfData (packData _ (max (max _ _) (satPred _)) (max (max _ _) _)
    _)).toNat = _
  rw [fvarOfData_pack _ _ _ _
    (max_lt_32768 (max_lt_32768 (bvarOfData_lt _) (bvarOfData_lt _))
      (satPred_lt (bvarOfData_lt _)))
    (max_lt_32768 (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _))
      (fvarOfData_lt _)), toNat_max, toNat_max]
  rfl

@[simp] theorem fvarBRaw_proj (s : Key md) (i : Nat) (e : Expr md) :
    (Expr.proj s i e).fvarBRaw = e.fvarBRaw := by
  rw [Expr.fvarBRaw, Expr.data, combineProjData_eq]
  show (fvarOfData (packData _ _ _ _)).toNat = _
  rw [fvarOfData_pack _ _ _ _ (bvarOfData_lt _) (fvarOfData_lt _)]
  rfl

/-! ### The has-level-param bit, constructor by constructor -/

@[simp] theorem hasLP_bvar (i : Nat) : ((Expr.bvar (md := md)) i).hasLP = false := by
  rw [Expr.hasLP, Expr.data]
  show lpOfData (packData _ (satSucc i) 0 false) = _
  rw [lpOfData_pack _ _ _ _ (satSucc_lt i) (by decide)]

@[simp] theorem hasLP_fvar (idx : Nat) (ty : Expr md) :
    (Expr.fvar idx ty).hasLP = ty.hasLP := by
  rw [Expr.hasLP, Expr.data]
  show lpOfData (packData _ 0 (satSucc idx) _) = _
  rw [lpOfData_pack _ _ _ _ (by decide) (satSucc_lt idx)]; rfl

@[simp] theorem hasLP_sort (u : Level) :
    ((Expr.sort (md := md)) u).hasLP = levelHasParam u := by
  rw [Expr.hasLP, Expr.data]
  show lpOfData (packData _ 0 0 _) = _
  rw [lpOfData_pack _ _ _ _ (by decide) (by decide)]

@[simp] theorem hasLP_const (n : Key md) (us : List Level) :
    (Expr.const n us).hasLP = levelsHaveParam us := by
  rw [Expr.hasLP, Expr.data]
  show lpOfData (packData _ 0 0 _) = _
  rw [lpOfData_pack _ _ _ _ (by decide) (by decide)]

@[simp] theorem hasLP_lit (l : Literal) : ((Expr.lit (md := md)) l).hasLP = false := by
  rw [Expr.hasLP, Expr.data]
  show lpOfData (packData _ 0 0 _) = _
  rw [lpOfData_pack _ _ _ _ (by decide) (by decide)]

@[simp] theorem hasLP_app (f a : Expr md) :
    (Expr.app f a).hasLP = (f.hasLP || a.hasLP) := by
  rw [Expr.hasLP, Expr.data, combineAppData_eq]
  show lpOfData (packData _ (max _ _) (max _ _) _) = _
  rw [lpOfData_pack _ _ _ _
    (max_lt_32768 (bvarOfData_lt _) (bvarOfData_lt _))
    (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _))]
  rfl

@[simp] theorem hasLP_lam (ty b : Expr md) (m : BinderMeta) :
    (Expr.lam ty b m).hasLP = (ty.hasLP || b.hasLP || m.pw.hasParams) := by
  rw [Expr.hasLP, Expr.data, combineBinderData_eq]
  show lpOfData (packData _ (max _ (satPred _)) (max _ _) _) = _
  rw [lpOfData_pack _ _ _ _
    (max_lt_32768 (bvarOfData_lt _) (satPred_lt (bvarOfData_lt _)))
    (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _))]
  rfl

@[simp] theorem hasLP_forallE (ty b : Expr md) (m : BinderMeta) :
    (Expr.forallE ty b m).hasLP =
      (ty.hasLP || b.hasLP || m.pw.hasParams) := by
  rw [Expr.hasLP, Expr.data, combineBinderData_eq]
  show lpOfData (packData _ (max _ (satPred _)) (max _ _) _) = _
  rw [lpOfData_pack _ _ _ _
    (max_lt_32768 (bvarOfData_lt _) (satPred_lt (bvarOfData_lt _)))
    (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _))]
  rfl

@[simp] theorem hasLP_letE (ty v b : Expr md) (l : LetMeta) :
    (Expr.letE ty v b l).hasLP = (ty.hasLP || v.hasLP || b.hasLP) := by
  rw [Expr.hasLP, Expr.data, combineLetData_eq]
  show lpOfData (packData _ (max (max _ _) (satPred _)) (max (max _ _) _)
    _) = _
  rw [lpOfData_pack _ _ _ _
    (max_lt_32768 (max_lt_32768 (bvarOfData_lt _) (bvarOfData_lt _))
      (satPred_lt (bvarOfData_lt _)))
    (max_lt_32768 (max_lt_32768 (fvarOfData_lt _) (fvarOfData_lt _))
      (fvarOfData_lt _))]
  rfl

@[simp] theorem hasLP_proj (s : Key md) (i : Nat) (e : Expr md) :
    (Expr.proj s i e).hasLP = e.hasLP := by
  rw [Expr.hasLP, Expr.data, combineProjData_eq]
  show lpOfData (packData _ _ _ _) = _
  rw [lpOfData_pack _ _ _ _ (bvarOfData_lt _) (fvarOfData_lt _)]
  rfl


/-! ## Equality

The official kernel's `is_equal`: pointer identity, then the single packed
data word (holding the 32-bit hash, both range bounds and `hasLP`), then a
memoised structural descent.  Because instantiation and abstraction return
unchanged subterms by reference, the pointer test decides most comparisons
in `O(1)`.

**The specification is plain decidable equality**, `beq a b = decide (a = b)`.
Both `Expr.beq` and `DecidableEq (Expr md)` run the pointer-first memoised
implementation via kernel-checked `@[csimp]` theorems (`beq_eq_beqMemo`,
`instDecidableEqExpr_decEq_eq_decEqPtr`).  Pointer tests enter only through
`Init.Util`'s `withPtrEq` and `withPtrAddr`, whose pure definitions (`k ()`,
`k 0`) are what the theorems reason about.

The descent runs a single-pass unboxed-fuel direct fast path (`beqDirectFuel`)
first — checking pointer identity (`withPtrEqDecEq`) and the single packed
data word in registers with zero `BeqSt`, `withExcl`, `withAddr`, or `Squash`
overhead — and hands off deeply branching DAGs to `beqGoX`.  `beqGoX` threads
a single-word state (`BeqSt md`: `fail`, `empty`, a single inline pair `one`,
or a Python-`dict` dense indexed open-addressed table `table`) behind a
`Squash` subtype carrying `s.ok = true ↔ a = b`.  Because `Squash` and
`Subtype` are erased, every node returns the `BeqSt` directly without
allocating a per-node result box; `slots` stores pure unboxed fixnum indices
(`0` = empty, `idx + 1` = dense index), `pas`/`pbs`/`fsts`/`snds` grow densely
via `Array.push` with zero dummy `.bvar 0` padding, and rehashing rebuilds
only `slots` without touching or copying `fsts`/`snds`. -/

/-- `true` for the nodes whose comparison recurses.  Leaves (`bvar`, `sort`,
`const`, `lit`) are decided directly and never enter the memo. -/
@[inline] def beqRecursive : Expr md → Bool
  | .fvar .. | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => true
  | _ => false

/-- Is the expression an application?  Used by `beqGoX`'s application-spine
tail loop to avoid probing or word-testing intermediate partial applications. -/
@[inline] def beqIsApp : Expr md → Bool
  | .app .. => true
  | _ => false

/-- `withPtrAddr` into a subsingleton: its side condition — the
continuation's result does not depend on the address — is then
`Subsingleton.elim`. -/
@[inline] def withAddr {α : Type u} {β : Type v} [Subsingleton β] (a : α)
    (k : USize → β) : β :=
  withPtrAddr a k (fun _ _ => Subsingleton.elim _ _)

/-- Structural `DecidableEq` with borrowed parameters, for `ptrDecStruct`'s
pure-model fallback.  Defined before `instDecidableEqExpr_decEq_eq_decEqPtr`
so it calls structural equality (never recursing back into `beqMemo`), and
marked `@[noinline]` so `beqGoX` keeps its expression parameters borrowed. -/
@[noinline, specialize md] def decEqB {md : Mode} (a b : @& Expr md) : Decidable (a = b) :=
  instDecidableEqExpr a b

/-- Identity, decided, inside `Expr` equality itself: pointer identity at
runtime, structural equality (`decEqB`) in the pure model.  Reached only
after `pa == pb` has matched, so at runtime `withPtrEq` always returns
`isTrue` and `decEqB` is never invoked. -/
@[inline, specialize md] def ptrDecStruct {md : Mode} (a b : Expr md) : Decidable (a = b) :=
  match md with
  | .anon => withPtrEqDecEq (@withPtrEq (Expr .anon)) (fun _ _ _ _ => rfl) a b (fun _ => decEqB a b)
  | .meta => withPtrEqDecEq (@withPtrEq (Expr .meta)) (fun _ _ _ _ => rfl) a b (fun _ => decEqB a b)
  | .source => withPtrEqDecEq (@withPtrEq (Expr .source)) (fun _ _ _ _ => rfl) a b (fun _ => decEqB a b)

/-- Borrowed structural equality on universe-level lists, avoiding the
reference-count increments of generic `List.beq` in `beqGoX`. -/
def levelsBeq : (@& List Level) → (@& List Level) → Bool
  | [], [] => true
  | u :: us, v :: vs => u == v && levelsBeq us vs
  | _, _ => false

theorem levelsBeq_eq : ∀ us vs : List Level, levelsBeq us vs = (us == vs)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | u :: us, v :: vs => by
    simp only [levelsBeq, BEq.beq, List.beq]
    rw [levelsBeq_eq us vs]; rfl

/-- Mix a pair of heap addresses into a slot index in a power-of-two table of
size `mask + 1`. -/
@[inline] def beqSlot (pa pb mask : USize) : USize :=
  let h := ((pa >>> (3 : USize)) * (0x9E3779B97F4A7C15 : USize)) ^^^
           ((pb >>> (3 : USize)) * (0xBF58476D1CE4E5B9 : USize))
  (h ^^^ (h >>> (16 : USize))) &&& mask

theorem usize_land_mask_lt {cap : Nat} (hpow : ∃ k, cap = 2 ^ k)
    (hlt : cap < USize.size) (x : USize) :
    (x &&& (cap - 1).toUSize).toNat < cap := by
  obtain ⟨k, rfl⟩ := hpow
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsub : 2 ^ k - 1 < USize.size := by omega
  rw [USize.toNat_and, USize.toNat_ofNat', Nat.mod_eq_of_lt hsub,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt x.toNat hpos

theorem cap16_lt_usize : 16 < USize.size := by
  cases System.Platform.numBits_eq <;> simp [USize.size, *]

theorem cap32_lt_usize : 32 < USize.size := by
  cases System.Platform.numBits_eq <;> simp [USize.size, *]

theorem usize_toNat_sub_one {x : USize} (h : x ≠ 0) : (x - 1).toNat = x.toNat - 1 := by
  have hpos : 0 < x.toNat := Nat.pos_of_ne_zero (fun hz => h (USize.toNat_inj.mp hz))
  have hle : (1 : USize) ≤ x := by
    rw [USize.le_iff_toNat_le, USize.toNat_one]; omega
  rw [USize.toNat_sub_of_le _ _ hle, USize.toNat_one]

theorem beq_dense_idx_lt {raw n cap : Nat}
    (hbound : raw ≤ n) (hle : n ≤ cap) (hlt : cap < USize.size)
    (hsu : raw.toUSize ≠ 0) :
    (raw.toUSize - 1).toNat < n := by
  have hlt' := hlt
  simp only [USize.size] at hlt'
  have hsu_nat : raw.toUSize.toNat = raw := by
    rw [USize.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [usize_toNat_sub_one hsu, hsu_nat]
  have hpos : 0 < raw :=
    Nat.pos_of_ne_zero (fun hz => hsu (USize.toNat_inj.mp (by rw [hsu_nat, hz]; rfl)))
  omega

theorem beq_uset_bound {slots : Array Nat} {n : Nat}
    (hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ n)
    {slot : USize} (hslot : slot.toNat < slots.size)
    {v m : Nat} (hv : v ≤ m) (hnm : n ≤ m) :
    ∀ (i : Nat) (h : i < (slots.uset slot v hslot).size),
      (slots.uset slot v hslot)[i]'h ≤ m := by
  intro i h1
  simp only [Array.uset]
  by_cases hi : slot.toNat = i
  · subst hi; simp [hv]
  · have hi0 : i < slots.size := by simpa [Array.uset] using h1
    simp only [Array.getElem_set, ite_eq_right hi]
    have := hbound i hi0; omega

theorem beq_push_heq {md : Mode} {fsts snds : Array (Expr md)}
    (hsz : fsts.size = snds.size)
    (heq : ∀ (i : Nat) (h1 : i < fsts.size) (h2 : i < snds.size), fsts[i] = snds[i])
    {a b : Expr md} (hab : a = b) :
    ∀ (i : Nat) (h1 : i < (fsts.push a).size) (h2 : i < (snds.push b).size),
      (fsts.push a)[i]'h1 = (snds.push b)[i]'h2 := by
  intro i h1 h2
  simp only [Array.getElem_push]
  by_cases hi : i < fsts.size
  · have hi2 : i < snds.size := by omega
    rw [dite_eq_left hi, dite_eq_left hi2]
    exact heq i hi hi2
  · have hi2 : ¬ i < snds.size := by omega
    rw [dite_eq_right hi, dite_eq_right hi2]
    exact hab

/-- Linear-probe a pure-scalar `slots` array for an empty slot (`0`) during
rehash, returning `slots.size.toUSize` if the probe budget is exhausted. -/
def findEmptyBeqSlot (slots : @& Array Nat)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (idx : USize) (hidx : idx.toNat < slots.size) (fuel : USize) : USize :=
  if hf : fuel = 0 then
    slots.size.toUSize
  else if (slots.uget idx hidx).toUSize == 0 then
    idx
  else
    let next := (idx + 1) &&& mask
    have hnext : next.toNat < slots.size := by
      dsimp only [next]; rw [hmask]; exact usize_land_mask_lt hpow hlt (idx + 1)
    findEmptyBeqSlot slots hpow hlt mask hmask next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
  rw [usize_toNat_sub_one hf]
  omega

/-- Pure-scalar slot-only rehash loop over the dense address arrays `pas`/`pbs`.
Never reads, copies, or touches `fsts`/`snds`. -/
def rehashBeqSlotsGo (pas pbs : @& Array Nat)
    (hsz1 : pbs.size = pas.size) (hltP : pas.size < USize.size)
    (newCap : Nat) (hpow : ∃ k, newCap = 2 ^ k) (hlt : newCap < USize.size)
    (newMask : USize) (hmask : newMask = (newCap - 1).toUSize)
    (d : USize) (dst : Array Nat) (hdst : dst.size = newCap)
    (hbound : ∀ (i : Nat) (h : i < dst.size), dst[i]'h ≤ pas.size) :
    { a : Array Nat // a.size = newCap ∧ ∀ (i : Nat) (h : i < a.size), a[i]'h ≤ pas.size } :=
  if hd : d.toNat < pas.size then
    let pa := (pas.uget d hd).toUSize
    let pb := (pbs.uget d (hsz1 ▸ hd)).toUSize
    let slot := beqSlot pa pb newMask
    have hpowD : ∃ k, dst.size = 2 ^ k := hdst.symm ▸ hpow
    have hltD : dst.size < USize.size := hdst.symm ▸ hlt
    have hmaskD : newMask = (dst.size - 1).toUSize := by rw [hdst]; exact hmask
    have hslot : slot.toNat < dst.size := by
      dsimp only [slot]; rw [hmaskD]; exact usize_land_mask_lt hpowD hltD _
    let pos := findEmptyBeqSlot dst hpowD hltD newMask hmaskD slot hslot dst.size.toUSize
    let d1 := d + 1
    have hd1 : d1.toNat = d.toNat + 1 := by
      have hlt' := hltP
      simp only [USize.size] at hlt'
      dsimp only [d1]
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    if hpos : pos.toNat < dst.size then
      let dst' := dst.uset pos d1.toNat hpos
      rehashBeqSlotsGo pas pbs hsz1 hltP newCap hpow hlt newMask hmask d1 dst'
        (by simp [dst', hdst]) (beq_uset_bound hbound hpos (by omega) (Nat.le_refl _))
    else
      rehashBeqSlotsGo pas pbs hsz1 hltP newCap hpow hlt newMask hmask d1 dst hdst hbound
  else
    ⟨dst, hdst, hbound⟩
termination_by pas.size - d.toNat
decreasing_by
  all_goals
    have hlt' := hltP
    simp only [USize.size] at hlt'
    have hinc : (d + 1).toNat = d.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Linear-probe the dense-indexed `slots` array for an empty slot (returns
`idx` with `idx.toNat < slots.size`), or return `slots.size.toUSize` if
`(pa, pb)` is already stored or the probe budget is exhausted.  All arrays are
borrowed and the return value is an unboxed `USize`, allowing `BeqSt.recordEq`
to reuse its `BeqSt.table` object and update in place with zero heap allocation. -/
def findBeqSlot (slots pas pbs : @& Array Nat)
    (hsz1 : pbs.size = pas.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (hle : pas.size ≤ slots.size)
    (hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ pas.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (pa pb : USize) (idx : USize) (hidx : idx.toNat < slots.size) (fuel : USize) :
    USize :=
  if hf : fuel = 0 then
    slots.size.toUSize
  else
    let raw := slots.uget idx hidx
    let su := raw.toUSize
    if hsu : su = 0 then idx
    else
      let d := su - 1
      have hd : d.toNat < pas.size := beq_dense_idx_lt (hbound idx.toNat hidx) hle hlt hsu
      if (pas.uget d hd).toUSize == pa && (pbs.uget d (hsz1 ▸ hd)).toUSize == pb then
        slots.size.toUSize
      else
        let next := (idx + 1) &&& mask
        have hnext : next.toNat < slots.size := by
          dsimp only [next]; rw [hmask]; exact usize_land_mask_lt hpow hlt (idx + 1)
        findBeqSlot slots pas pbs hsz1 hpow hlt hle hbound mask hmask pa pb next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
  rw [usize_toNat_sub_one hf]
  omega

/-- Linear-probe the dense-indexed `slots` array for `(pa, pb)` and validate a
match by pointer identity (`ptrDecStruct`). -/
@[specialize md]
def probeBeqLoop {md : Mode}
    (slots pas pbs : @& Array Nat) (fsts snds : @& Array (Expr md))
    (hsz1 : pbs.size = pas.size) (hsz2 : fsts.size = pas.size) (hsz3 : snds.size = pas.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (hle : pas.size ≤ slots.size)
    (hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ pas.size)
    (heq : ∀ (i : Nat) (h1 : i < fsts.size) (h2 : i < snds.size), fsts[i] = snds[i])
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (pa pb : USize) (a b : @& Expr md)
    (idx : USize) (hidx : idx.toNat < slots.size) (fuel : USize) :
    { h : Bool // h = true → a = b } :=
  if hf : fuel = 0 then
    ⟨false, fun h => Bool.noConfusion h⟩
  else
    let raw := slots.uget idx hidx
    let su := raw.toUSize
    if hsu : su = 0 then
      ⟨false, fun h => Bool.noConfusion h⟩
    else
      let d := su - 1
      have hd : d.toNat < pas.size := beq_dense_idx_lt (hbound idx.toNat hidx) hle hlt hsu
      if (pas.uget d hd).toUSize == pa then
        if (pbs.uget d (hsz1 ▸ hd)).toUSize == pb then
          let hf1 : d.toNat < fsts.size := hsz2 ▸ hd
          let hs1 : d.toNat < snds.size := hsz3 ▸ hd
          match ptrDecStruct (fsts.uget d hf1) a, ptrDecStruct (snds.uget d hs1) b with
          | isTrue h1, isTrue h2 =>
            ⟨true, fun _ => by
              change fsts[d.toNat]'hf1 = a at h1
              change snds[d.toNat]'hs1 = b at h2
              exact h1 ▸ h2 ▸ heq d.toNat hf1 hs1⟩
          | _, _ => ⟨false, fun h => Bool.noConfusion h⟩
        else
          let next := (idx + 1) &&& mask
          have hnext : next.toNat < slots.size := by
            dsimp only [next]; rw [hmask]; exact usize_land_mask_lt hpow hlt (idx + 1)
          probeBeqLoop slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq mask hmask
            pa pb a b next hnext (fuel - 1)
      else
        let next := (idx + 1) &&& mask
        have hnext : next.toNat < slots.size := by
          dsimp only [next]; rw [hmask]; exact usize_land_mask_lt hpow hlt (idx + 1)
        probeBeqLoop slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq mask hmask
          pa pb a b next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  all_goals
    have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
    rw [usize_toNat_sub_one hf]
    omega

/-! ### The memo discipline: memoise only what is shared

At every recursive child position `withExcl` reads the reference count of
the BORROWED node, and only a pair whose two nodes are both shared is probed
and recorded — a pair with an exclusive side cannot be queried again within
this comparison.  Every branch returns its state (`BeqSt md`) with the
proof `s.ok = true ↔ a = b` behind `Squash`, so the descent allocates zero
per-node result wrappers. -/

/-- The state the descent threads, verdict and memo in one word: `fail` once
a pair proved unequal, `empty` before the first recorded pair, `one` for a
single recorded shared pair (avoiding array allocation on small DAGs), and
`table` storing a Python-`dict` dense indexed open-addressed table directly in
the constructor: `slots` holds pure unboxed scalar indices (`0` = empty,
`idx + 1` = dense index `< pas.size`), while `pas`/`pbs`/`fsts`/`snds` are
dense `Array.push` arrays with zero dummy `.bvar 0` padding. -/
inductive BeqSt (md : Mode) where
  | fail
  | empty
  | one (pa pb : USize) (fst snd : Expr md) (eq : fst = snd)
  | table (slots pas pbs : Array Nat) (fsts snds : Array (Expr md))
      (hsz1 : pbs.size = pas.size) (hsz2 : fsts.size = pas.size)
      (hsz3 : snds.size = pas.size) (hpow : ∃ k, slots.size = 2 ^ k)
      (hlt : slots.size < USize.size) (hle : pas.size ≤ slots.size)
      (hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ pas.size)
      (heq : ∀ (i : Nat) (h1 : i < fsts.size) (h2 : i < snds.size), fsts[i] = snds[i])

/-- Is the comparison still going (no unequal pair found)? -/
@[inline] def BeqSt.ok : BeqSt md → Bool
  | .fail => false
  | _ => true

def BeqSt.mkEmptyTable {md : Mode} (cap : Nat)
    (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size) : BeqSt md :=
  .table (Array.replicate cap 0)
    (Array.emptyWithCapacity 16) (Array.emptyWithCapacity 16)
    (Array.emptyWithCapacity 16) (Array.emptyWithCapacity 16)
    (by simp) (by simp) (by simp) (by simpa using hpow) (by simpa using hlt)
    (by simp) (by intro i h; simp) (by intro i h1 _; simp at h1)

theorem BeqSt.mkEmptyTable_ok {md : Mode} (cap : Nat)
    (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size) :
    (BeqSt.mkEmptyTable (md := md) cap hpow hlt).ok = true := rfl

@[inline, specialize md]
def BeqSt.insertTableNoGrow {md : Mode} (st : BeqSt md)
    (pa pb : USize) (a b : @& Expr md) (hab : a = b) : BeqSt md :=
  match st with
  | .table slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq =>
    if hroom : pas.size < slots.size then
      let mask := (slots.size - 1).toUSize
      let idx := beqSlot pa pb mask
      have hidx : idx.toNat < slots.size := usize_land_mask_lt hpow hlt _
      let slot := findBeqSlot slots pas pbs hsz1 hpow hlt hle hbound mask rfl pa pb idx hidx slots.size.toUSize
      if hslot : slot.toNat < slots.size then
        let newSlotVal := pas.size + 1
        let slots' := slots.uset slot newSlotVal hslot
        let pas' := pas.push pa.toNat
        let pbs' := pbs.push pb.toNat
        let fsts' := fsts.push a
        let snds' := snds.push b
        .table slots' pas' pbs' fsts' snds'
          (by simp [pas', pbs', hsz1])
          (by simp [pas', fsts', hsz2])
          (by simp [pas', snds', hsz3])
          (by simpa [slots'] using hpow)
          (by simpa [slots'] using hlt)
          (by simp [pas', slots']; omega)
          (by
            dsimp only [pas']
            rw [Array.size_push]
            exact beq_uset_bound hbound hslot (Nat.le_refl (pas.size + 1)) (Nat.le_succ pas.size))
          (beq_push_heq (by rw [hsz2, hsz3]) heq hab)
      else
        .table slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq
    else
      .table slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq
  | other => other

theorem BeqSt.insertTableNoGrow_ok {md : Mode} (st : BeqSt md)
    (hok : st.ok = true) (pa pb : USize)
    (a b : Expr md) (hab : a = b) :
    (st.insertTableNoGrow pa pb a b hab).ok = true := by
  cases st with
  | fail => cases hok
  | empty | one _ _ _ _ _ => rfl
  | table _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [BeqSt.insertTableNoGrow]
    split
    · split <;> rfl
    · rfl

@[noinline, specialize md]
def BeqSt.growAndInsert {md : Mode}
    (slots pas pbs : Array Nat) (fsts snds : Array (Expr md))
    (hsz1 : pbs.size = pas.size) (hsz2 : fsts.size = pas.size)
    (hsz3 : snds.size = pas.size) (hpow : ∃ k, slots.size = 2 ^ k)
    (hlt : slots.size < USize.size) (hle : pas.size ≤ slots.size)
    (hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ pas.size)
    (heq : ∀ (i : Nat) (h1 : i < fsts.size) (h2 : i < snds.size), fsts[i] = snds[i])
    (pa pb : USize) (a b : @& Expr md) (hab : a = b) : BeqSt md :=
  if hlt2 : slots.size * 2 < USize.size then
    have hpos : 0 < slots.size := by
      obtain ⟨k, hk⟩ := hpow; rw [hk]; exact Nat.two_pow_pos k
    have hpow2 : ∃ k, slots.size * 2 = 2 ^ k := by
      obtain ⟨k, hk⟩ := hpow; exact ⟨k + 1, by rw [hk, Nat.pow_succ]⟩
    let newCap := slots.size * 2
    let newMask := (newCap - 1).toUSize
    let newSlots := rehashBeqSlotsGo pas pbs hsz1 (Nat.lt_of_le_of_lt hle hlt)
      newCap hpow2 hlt2 newMask rfl 0 (Array.replicate newCap 0) Array.size_replicate
      (fun _ _ => by simp)
    let t : BeqSt md := .table newSlots.1 pas pbs fsts snds
      hsz1 hsz2 hsz3 (newSlots.2.1.symm ▸ hpow2) (newSlots.2.1.symm ▸ hlt2)
      (by rw [newSlots.2.1]; omega) newSlots.2.2 heq
    t.insertTableNoGrow pa pb a b hab
  else
    .table slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq

theorem BeqSt.growAndInsert_ok {md : Mode}
    (slots pas pbs : Array Nat) (fsts snds : Array (Expr md))
    (hsz1 : pbs.size = pas.size) (hsz2 : fsts.size = pas.size)
    (hsz3 : snds.size = pas.size) (hpow : ∃ k, slots.size = 2 ^ k)
    (hlt : slots.size < USize.size) (hle : pas.size ≤ slots.size)
    (hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ pas.size)
    (heq : ∀ (i : Nat) (h1 : i < fsts.size) (h2 : i < snds.size), fsts[i] = snds[i])
    (pa pb : USize) (a b : Expr md) (hab : a = b) :
    (BeqSt.growAndInsert slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq pa pb a b hab).ok = true := by
  unfold BeqSt.growAndInsert
  split
  · exact BeqSt.insertTableNoGrow_ok _ rfl ..
  · rfl

/-- Probe the memo state for `(pa, pb)` / `(a, b)`.  Not inlined, with all
arguments borrowed so `beqGoX` keeps its expression parameters borrowed. -/
@[noinline, specialize md]
def probeHitSt {md : Mode} (st : @& BeqSt md) (pa pb : USize) (a b : @& Expr md) :
    { h : Bool // h = true → a = b } :=
  match st with
  | .one pa1 pb1 a1 b1 h1 =>
    if pa1 == pa && pb1 == pb then
      match ptrDecStruct a1 a, ptrDecStruct b1 b with
      | isTrue ha, isTrue hb => ⟨true, fun _ => ha ▸ hb ▸ h1⟩
      | _, _ => ⟨false, fun h => Bool.noConfusion h⟩
    else ⟨false, fun h => Bool.noConfusion h⟩
  | .table slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq =>
    let mask := (slots.size - 1).toUSize
    let idx := beqSlot pa pb mask
    have hidx : idx.toNat < slots.size := usize_land_mask_lt hpow hlt _
    probeBeqLoop slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq mask rfl
      pa pb a b idx hidx slots.size.toUSize
  | _ => ⟨false, fun h => Bool.noConfusion h⟩

/-- Record a proved-equal shared pair into the memo state from borrowed
expression arguments.  Not inlined so `beqGoX` keeps its parameters borrowed.
On the common `.table` non-growing path, `findBeqSlot` runs borrowed and the
slot `uset` plus dense `Array.push`es and `.table` reconstruction reuse the
arrays and constructor in place with zero heap allocation. -/
@[noinline, specialize md]
def BeqSt.recordEq {md : Mode} (st : BeqSt md) (a b : @& Expr md)
    (pa pb : USize) (h : a = b) : BeqSt md :=
  match st with
  | .table slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq =>
    if hgrow : (pas.size + 1) * 2 > slots.size then
      BeqSt.growAndInsert slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq pa pb a b h
    else
      have hpos : 0 < slots.size := by
        obtain ⟨k, hk⟩ := hpow; rw [hk]; exact Nat.two_pow_pos k
      let mask := (slots.size - 1).toUSize
      let idx := beqSlot pa pb mask
      have hidx : idx.toNat < slots.size := usize_land_mask_lt hpow hlt _
      let slot := findBeqSlot slots pas pbs hsz1 hpow hlt hle hbound mask rfl pa pb idx hidx slots.size.toUSize
      if hslot : slot.toNat < slots.size then
        let newSlotVal := pas.size + 1
        let slots' := slots.uset slot newSlotVal hslot
        let pas' := pas.push pa.toNat
        let pbs' := pbs.push pb.toNat
        let fsts' := fsts.push a
        let snds' := snds.push b
        .table slots' pas' pbs' fsts' snds'
          (by simp [pas', pbs', hsz1])
          (by simp [pas', fsts', hsz2])
          (by simp [pas', snds', hsz3])
          (by simpa [slots'] using hpow)
          (by simpa [slots'] using hlt)
          (by simp [pas', slots']; omega)
          (by
            dsimp only [pas']
            rw [Array.size_push]
            exact beq_uset_bound hbound hslot (Nat.le_refl (pas.size + 1)) (Nat.le_succ pas.size))
          (beq_push_heq (by rw [hsz2, hsz3]) heq h)
      else
        .table slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq
  | .one pa1 pb1 a1 b1 h1 =>
    if pa1 == pa && pb1 == pb then .one pa1 pb1 a1 b1 h1
    else
      let t0 := BeqSt.mkEmptyTable 32 ⟨5, rfl⟩ cap32_lt_usize
      let t1 := t0.insertTableNoGrow pa1 pb1 a1 b1 h1
      t1.insertTableNoGrow pa pb a b h
  | _ => .one pa pb a b h

theorem BeqSt.recordEq_ok {md : Mode} (st : BeqSt md) (a b : Expr md)
    (pa pb : USize) (h : a = b) : (st.recordEq a b pa pb h).ok = true := by
  unfold BeqSt.recordEq
  cases st with
  | fail | empty => rfl
  | one _ _ _ _ _ =>
    dsimp only
    split
    · rfl
    · exact BeqSt.insertTableNoGrow_ok _
        (BeqSt.insertTableNoGrow_ok _ (BeqSt.mkEmptyTable_ok ..) ..) ..
  | table _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only
    split
    · exact BeqSt.growAndInsert_ok ..
    · split <;> rfl

/-- A state the descent may enter a node with: one that is not `fail`.
A subtype, so the proof is erased and the descent's parameter is the `BeqSt`
itself. -/
abbrev BeqOk (md : Mode) := { s : BeqSt md // s.ok = true }

/-- The result as the descent returns it: the state, with the proof that it
is not `fail` exactly when the pair is equal, behind a quotient identifying
all of them so that it is a subsingleton.  Subtype and quotient are erased:
at runtime this is the `BeqSt` itself. -/
abbrev BeqOutX {md : Mode} (a b : Expr md) :=
  Squash { s : BeqSt md // s.ok = true ↔ a = b }

/-- An equal pair: the state passes through. -/
@[inline] def BeqOutX.yes {md : Mode} {a b : Expr md} (st : BeqOk md) (h : a = b) :
    BeqOutX a b :=
  Quot.mk _ ⟨st.1, fun _ => h, fun _ => st.2⟩

/-- An unequal pair: `fail`, and the memo is dropped. -/
@[inline] def BeqOutX.no {md : Mode} {a b : Expr md} (h : ¬ a = b) : BeqOutX a b :=
  Quot.mk _ ⟨.fail, fun e => Bool.noConfusion e, fun e => absurd e h⟩

/-- A node's own decision, the state passing through on `isTrue`. -/
@[inline] def BeqOutX.mk {md : Mode} {a b : Expr md} (d : Decidable (a = b)) (st : BeqOk md) :
    BeqOutX a b :=
  match d with
  | isTrue h => .yes st h
  | isFalse h => .no h

/-- A child's result read as the parent's: the same state, the proof moved
along an equivalence of the two equalities (erased). -/
@[inline] def BeqOutX.cast {md : Mode} {a b c d : Expr md}
    (r : BeqOutX a b) (e : (a = b) ↔ (c = d)) : BeqOutX c d :=
  Squash.lift r fun r => Quot.mk _ ⟨r.1, r.2.trans e⟩

/-- The child step of `beqGoX`: pointer identity, the single packed data word,
the leaf test, then the exclusivity of each side — an exclusive side means
the pair cannot recur and the descent runs with the memo untouched; a
shared/shared pair is probed, and recorded on a completed `true`.  The terms
are borrowed, so the counts read are the counts of the references inside the
terms. -/
@[inline] def enterBeq {md : Mode} (st : BeqOk md) (a b : @& Expr md)
    (rec : BeqOk md → BeqOutX a b) : BeqOutX a b :=
  withAddr a fun pa => withAddr b fun pb =>
  if pa == pb then .mk (ptrDecStruct a b) st
  else if h : a.data != b.data then
    .no (fun e => by subst e; simp at h)
  else if !beqRecursive a then rec st
  else withExcl a fun ea =>
    if ea then rec st
    else withExcl b fun eb =>
    if eb then rec st
    else
      let hit : { h : Bool // h = true → a = b } :=
        match st.1 with
        | .empty | .fail => ⟨false, fun h => Bool.noConfusion h⟩
        | _ => probeHitSt st.1 pa pb a b
      if hh : hit.1 then .yes st (hit.2 hh)
      else Squash.lift (rec st) fun r =>
        if h : r.1.ok then
          .yes ⟨r.1.recordEq a b pa pb (r.2.mp h), BeqSt.recordEq_ok ..⟩ (r.2.mp h)
        else Quot.mk _ r

/-- The memoised structural descent: the constructor cases with `enterBeq` in
front of every recursive call.  An application compares its last argument
first and then walks down the spine in tail position: when both functions
are applications again, identical pointers short-circuit immediately and
otherwise the descent continues directly without probing or word-testing
intermediate partial applications.  A `false` aborts the comparison at every
level (`fail`), so only proved-equal pairs are stored.  The terms are
borrowed (`@&`). -/
@[specialize md] def beqGoX {md : Mode} (st : BeqOk md) (a b : @& Expr md) : BeqOutX a b :=
  match a, b with
  | .bvar i, .bvar j =>
    .mk (if h : i = j then isTrue (by subst h; rfl)
         else isFalse (fun e => h (Expr.bvar.inj e))) st
  | .fvar i t, .fvar j u =>
    if h : i = j then
      (enterBeq st t u fun s => beqGoX s t u).cast
        ⟨fun h' => by subst h; subst h'; rfl, fun e => (Expr.fvar.inj e).2⟩
    else .no (fun e => h (Expr.fvar.inj e).1)
  | .sort u, .sort v =>
    .mk (if h : u == v then isTrue (by rw [beq_iff_eq.mp h])
         else isFalse (fun e => h (beq_iff_eq.mpr (Expr.sort.inj e)))) st
  | .const n us, .const m vs =>
    .mk (if h : n == m && levelsBeq us vs then
           isTrue (by
             have h1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
             have h2' := (Bool.and_eq_true_iff.mp h).2
             rw [levelsBeq_eq] at h2'
             have h2 := beq_iff_eq.mp h2'
             rw [h1, h2])
         else isFalse (fun e => h (by
           obtain ⟨h1, h2⟩ := Expr.const.inj e
           subst h1; subst h2; simp [levelsBeq_eq]))) st
  | .app f x, .app g y =>
    Squash.lift (enterBeq st x y fun s => beqGoX s x y) fun r₁ =>
      if h₁ : r₁.1.ok then
        have hx : x = y := r₁.2.mp h₁
        let rf : BeqOutX f g :=
          if hf : f.beqIsApp then
            if hg : g.beqIsApp then
              withAddr f fun pf => withAddr g fun pg =>
              if pf == pg then .mk (ptrDecStruct f g) ⟨r₁.1, h₁⟩
              else beqGoX ⟨r₁.1, h₁⟩ f g
            else .no (fun e => by subst e; exact hg hf)
          else enterBeq ⟨r₁.1, h₁⟩ f g fun s => beqGoX s f g
        rf.cast ⟨fun h' => by subst hx; subst h'; rfl, fun e => (Expr.app.inj e).1⟩
      else .no (fun e => h₁ (r₁.2.mpr (Expr.app.inj e).2))
  | .lam t b m, .lam t' b' m' =>
    if h : m = m' then
      Squash.lift (enterBeq st t t' fun s => beqGoX s t t') fun r₁ =>
        if h₁ : r₁.1.ok then
          have ht : t = t' := r₁.2.mp h₁
          (enterBeq ⟨r₁.1, h₁⟩ b b' fun s => beqGoX s b b').cast
            ⟨fun h' => by subst h; subst ht; subst h'; rfl, fun e => (Expr.lam.inj e).2.1⟩
        else .no (fun e => h₁ (r₁.2.mpr (Expr.lam.inj e).1))
    else .no (fun e => h (Expr.lam.inj e).2.2)
  | .forallE t b m, .forallE t' b' m' =>
    if h : m = m' then
      Squash.lift (enterBeq st t t' fun s => beqGoX s t t') fun r₁ =>
        if h₁ : r₁.1.ok then
          have ht : t = t' := r₁.2.mp h₁
          (enterBeq ⟨r₁.1, h₁⟩ b b' fun s => beqGoX s b b').cast
            ⟨fun h' => by subst h; subst ht; subst h'; rfl, fun e => (Expr.forallE.inj e).2.1⟩
        else .no (fun e => h₁ (r₁.2.mpr (Expr.forallE.inj e).1))
    else .no (fun e => h (Expr.forallE.inj e).2.2)
  | .letE t v b l, .letE t' v' b' l' =>
    if h : l = l' then
      Squash.lift (enterBeq st t t' fun s => beqGoX s t t') fun r₁ =>
        if h₁ : r₁.1.ok then
          have ht : t = t' := r₁.2.mp h₁
          Squash.lift (enterBeq ⟨r₁.1, h₁⟩ v v' fun s => beqGoX s v v') fun r₂ =>
            if h₂ : r₂.1.ok then
              have hv : v = v' := r₂.2.mp h₂
              (enterBeq ⟨r₂.1, h₂⟩ b b' fun s => beqGoX s b b').cast
                ⟨fun h' => by subst h; subst ht; subst hv; subst h'; rfl,
                 fun e => (Expr.letE.inj e).2.2.1⟩
            else .no (fun e => h₂ (r₂.2.mpr (Expr.letE.inj e).2.1))
        else .no (fun e => h₁ (r₁.2.mpr (Expr.letE.inj e).1))
    else .no (fun e => h (Expr.letE.inj e).2.2.2)
  | .lit l, .lit l' =>
    .mk (match Literal.ptrDec l l' with
         | isTrue h => isTrue (by subst h; rfl)
         | isFalse h => isFalse (fun e => h (Expr.lit.inj e))) st
  | .proj s i e, .proj s' i' e' =>
    if h : s == s' && i == i' then
      (enterBeq st e e' fun mp => beqGoX mp e e').cast
        ⟨fun h' => by
          have h1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
          have h2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
          rw [h1, h2, h'],
         fun e => (Expr.proj.inj e).2.2⟩
    else .no (fun e => h (by
      obtain ⟨h1, h2, _⟩ := Expr.proj.inj e
      subst h1; subst h2; simp))
  | .bvar .., .fvar .. | .bvar .., .sort .. | .bvar .., .const ..
  | .bvar .., .app .. | .bvar .., .lam .. | .bvar .., .forallE ..
  | .bvar .., .letE .. | .bvar .., .lit .. | .bvar .., .proj ..
  | .fvar .., .bvar .. | .fvar .., .sort .. | .fvar .., .const ..
  | .fvar .., .app .. | .fvar .., .lam .. | .fvar .., .forallE ..
  | .fvar .., .letE .. | .fvar .., .lit .. | .fvar .., .proj ..
  | .sort .., .bvar .. | .sort .., .fvar .. | .sort .., .const ..
  | .sort .., .app .. | .sort .., .lam .. | .sort .., .forallE ..
  | .sort .., .letE .. | .sort .., .lit .. | .sort .., .proj ..
  | .const .., .bvar .. | .const .., .fvar .. | .const .., .sort ..
  | .const .., .app .. | .const .., .lam .. | .const .., .forallE ..
  | .const .., .letE .. | .const .., .lit .. | .const .., .proj ..
  | .app .., .bvar .. | .app .., .fvar .. | .app .., .sort ..
  | .app .., .const .. | .app .., .lam .. | .app .., .forallE ..
  | .app .., .letE .. | .app .., .lit .. | .app .., .proj ..
  | .lam .., .bvar .. | .lam .., .fvar .. | .lam .., .sort ..
  | .lam .., .const .. | .lam .., .app .. | .lam .., .forallE ..
  | .lam .., .letE .. | .lam .., .lit .. | .lam .., .proj ..
  | .forallE .., .bvar .. | .forallE .., .fvar .. | .forallE .., .sort ..
  | .forallE .., .const .. | .forallE .., .app .. | .forallE .., .lam ..
  | .forallE .., .letE .. | .forallE .., .lit .. | .forallE .., .proj ..
  | .letE .., .bvar .. | .letE .., .fvar .. | .letE .., .sort ..
  | .letE .., .const .. | .letE .., .app .. | .letE .., .lam ..
  | .letE .., .forallE .. | .letE .., .lit .. | .letE .., .proj ..
  | .lit .., .bvar .. | .lit .., .fvar .. | .lit .., .sort ..
  | .lit .., .const .. | .lit .., .app .. | .lit .., .lam ..
  | .lit .., .forallE .. | .lit .., .letE .. | .lit .., .proj ..
  | .proj .., .bvar .. | .proj .., .fvar .. | .proj .., .sort ..
  | .proj .., .const .. | .proj .., .app .. | .proj .., .lam ..
  | .proj .., .forallE .. | .proj .., .letE .. | .proj .., .lit .. =>
    .no (fun e => by cases e)
termination_by structural a

/-- The memoised descent's decision, from a fresh state (`BeqSt.empty`).
Marked `@[noinline]` with borrowed parameters so `beqDirectFuel` keeps its
arguments borrowed across the rare memoised fallback call. -/
@[noinline, specialize md] def beqDecMemo {md : Mode} (a b : @& Expr md) : Decidable (a = b) :=
  Squash.lift (beqGoX ⟨.empty, rfl⟩ a b) fun r => decidable_of_iff _ r.2

/-- `true` for compound nodes that can branch in `beqDirectFuel`.  Leaves
(`bvar`, `sort`, `const`, `lit`) and single-child local variables (`fvar`)
are excluded so `.app` spines with leaf/`fvar` arguments walk in registers
without decrementing `fuel`. -/
@[inline] def beqCompound : (@& Expr md) → Bool
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => true
  | _ => false

theorem withPtrEqSub_prop {α : Type u}
    (wpe : (a b : α) → (k : Unit → Bool) → (a = b → k () = true) → Bool)
    (hw : ∀ a b k h, wpe a b k h = k ())
    (a b : α) (k : Unit → { r : Bool // r = true ↔ a = b }) :
    wpe a b (fun _ => (k ()).1) (fun h => (k ()).2.mpr h) = true ↔ a = b := by
  rw [hw]; exact (k ()).2

/-- Pointer-identity-first `Bool`-subtype combinator mirroring `withPtrEqDecEq`,
preserving tail-call position in `k ()` without duplicating `k`. -/
@[inline] def withPtrEqSub {α : Type u}
    (wpe : (a b : α) → (k : Unit → Bool) → (a = b → k () = true) → Bool)
    (hw : ∀ a b k h, wpe a b k h = k ())
    (a b : @& α) (k : Unit → { r : Bool // r = true ↔ a = b }) :
    { r : Bool // r = true ↔ a = b } :=
  ⟨wpe a b (fun _ => (k ()).1) (fun h => (k ()).2.mpr h),
    withPtrEqSub_prop wpe hw a b k⟩

/-- Pointer-identity-first `Bool` equality combinator for `Expr md`,
monomorphized over `md` so `withPtrEq` lowers directly to `lean_ptr_eq` with
borrowed args while preserving tail-call position in `k ()`. -/
@[inline, specialize md] def withExprPtrEq {md : Mode} (a b : @& Expr md)
    (k : Unit → { r : Bool // r = true ↔ a = b }) : { r : Bool // r = true ↔ a = b } :=
  match md with
  | .anon => withPtrEqSub (@withPtrEq (Expr .anon)) (fun _ _ _ _ => rfl) a b k
  | .meta => withPtrEqSub (@withPtrEq (Expr .meta)) (fun _ _ _ _ => rfl) a b k
  | .source => withPtrEqSub (@withPtrEq (Expr .source)) (fun _ _ _ _ => rfl) a b k

/-- Single-pass unboxed-fuel direct equality fast path returning an erased
subtype `{ r : Bool // r = true ↔ a = b }` so `.app` spines, `.lam`/`.forallE`/
`.letE` bodies, `.fvar` types, and `.proj` subjects compile as true tail-call
loops (`goto _start`) in registers with zero `BeqSt`, `withExcl`, `withAddr`,
or `Squash` overhead.  Single-child nodes (`.fvar`, `.proj`) and `.app` spines
with leaf/`fvar` arguments do not consume `fuel`; 2-child branching decrements
`fuel`, and exhausting `fuel == 0` tail-calls `beqDecMemo a b` (running
`beqGoX` with the dense Python-`dict` `BeqSt`). -/
@[specialize md] def beqDirectFuelGo {md : Mode} (fuel : UInt32) (a b : @& Expr md) :
    { r : Bool // r = true ↔ a = b } :=
  withExprPtrEq a b fun _ =>
    if hdata : a.data != b.data then
      ⟨false, ⟨fun h => Bool.noConfusion h, fun e => by subst e; simp at hdata⟩⟩
    else
      match ha : a, hb : b with
      | .bvar i, .bvar j =>
        ⟨i == j, ⟨fun h => by rw [beq_iff_eq.mp h],
          fun e => beq_iff_eq.mpr (Expr.bvar.inj e)⟩⟩
      | .fvar i t, .fvar j u =>
        if h : i = j then
          match beqDirectFuelGo fuel t u with
          | ⟨r, hr⟩ =>
            ⟨r, ⟨fun h' => by rw [h, hr.mp h'],
              fun e => hr.mpr (Expr.fvar.inj e).2⟩⟩
        else ⟨false, ⟨fun hf => Bool.noConfusion hf,
          fun e => False.elim (h (Expr.fvar.inj e).1)⟩⟩
      | .sort u, .sort v =>
        ⟨u == v, ⟨fun h => by rw [beq_iff_eq.mp h],
          fun e => beq_iff_eq.mpr (Expr.sort.inj e)⟩⟩
      | .const n us, .const m vs =>
        ⟨n == m && levelsBeq us vs,
          ⟨fun h => by
            have h1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
            have h2' := (Bool.and_eq_true_iff.mp h).2
            rw [levelsBeq_eq] at h2'
            have h2 := beq_iff_eq.mp h2'
            rw [h1, h2],
           fun e => by
            obtain ⟨h1, h2⟩ := Expr.const.inj e
            subst h1; subst h2; simp [levelsBeq_eq]⟩⟩
      | .app f x, .app g y =>
        let branch := beqCompound x && beqCompound y && beqCompound f && beqCompound g
        if branch && fuel == 0 then
          ⟨@decide (a = b) (beqDecMemo a b),
            ⟨fun h => by
              have h' : a = b := @of_decide_eq_true (a = b) (beqDecMemo a b) h
              exact ha ▸ hb ▸ h',
             fun e => @decide_eq_true (a = b) (beqDecMemo a b) (ha.trans (e.trans hb.symm))⟩⟩
        else
          let fuel' := if branch then fuel - 1 else fuel
          match beqDirectFuelGo fuel' x y with
          | ⟨rx, hrx⟩ =>
            if hx : rx then
              match beqDirectFuelGo fuel' f g with
              | ⟨rf, hrf⟩ =>
                ⟨rf, ⟨fun h => by rw [hrx.mp hx, hrf.mp h],
                  fun e => hrf.mpr (Expr.app.inj e).1⟩⟩
            else ⟨false, ⟨fun hf => Bool.noConfusion hf,
              fun e => False.elim (hx (hrx.mpr (Expr.app.inj e).2))⟩⟩
      | .lam t body m, .lam t' body' m' =>
        if hm : m = m' then
          let branch := beqCompound t && beqCompound t' && beqCompound body && beqCompound body'
          if branch && fuel == 0 then
            ⟨@decide (a = b) (beqDecMemo a b),
              ⟨fun h => by
                have h' : a = b := @of_decide_eq_true (a = b) (beqDecMemo a b) h
                exact ha ▸ hb ▸ h',
               fun e => @decide_eq_true (a = b) (beqDecMemo a b) (ha.trans (e.trans hb.symm))⟩⟩
          else
            let fuel' := if branch then fuel - 1 else fuel
            match beqDirectFuelGo fuel' t t' with
            | ⟨rt, hrt⟩ =>
              if ht : rt then
                match beqDirectFuelGo fuel' body body' with
                | ⟨rb, hrb⟩ =>
                  ⟨rb, ⟨fun h => by rw [hm, hrt.mp ht, hrb.mp h],
                    fun e => hrb.mpr (Expr.lam.inj e).2.1⟩⟩
              else ⟨false, ⟨fun hf => Bool.noConfusion hf,
                fun e => False.elim (ht (hrt.mpr (Expr.lam.inj e).1))⟩⟩
        else ⟨false, ⟨fun hf => Bool.noConfusion hf,
          fun e => False.elim (hm (Expr.lam.inj e).2.2)⟩⟩
      | .forallE t body m, .forallE t' body' m' =>
        if hm : m = m' then
          let branch := beqCompound t && beqCompound t' && beqCompound body && beqCompound body'
          if branch && fuel == 0 then
            ⟨@decide (a = b) (beqDecMemo a b),
              ⟨fun h => by
                have h' : a = b := @of_decide_eq_true (a = b) (beqDecMemo a b) h
                exact ha ▸ hb ▸ h',
               fun e => @decide_eq_true (a = b) (beqDecMemo a b) (ha.trans (e.trans hb.symm))⟩⟩
          else
            let fuel' := if branch then fuel - 1 else fuel
            match beqDirectFuelGo fuel' t t' with
            | ⟨rt, hrt⟩ =>
              if ht : rt then
                match beqDirectFuelGo fuel' body body' with
                | ⟨rb, hrb⟩ =>
                  ⟨rb, ⟨fun h => by rw [hm, hrt.mp ht, hrb.mp h],
                    fun e => hrb.mpr (Expr.forallE.inj e).2.1⟩⟩
              else ⟨false, ⟨fun hf => Bool.noConfusion hf,
                fun e => False.elim (ht (hrt.mpr (Expr.forallE.inj e).1))⟩⟩
        else ⟨false, ⟨fun hf => Bool.noConfusion hf,
          fun e => False.elim (hm (Expr.forallE.inj e).2.2)⟩⟩
      | .letE t v body l, .letE t' v' body' l' =>
        if hl : l = l' then
          let branch := (beqCompound t && beqCompound t') || (beqCompound v && beqCompound v')
          if branch && fuel == 0 then
            ⟨@decide (a = b) (beqDecMemo a b),
              ⟨fun h => by
                have h' : a = b := @of_decide_eq_true (a = b) (beqDecMemo a b) h
                exact ha ▸ hb ▸ h',
               fun e => @decide_eq_true (a = b) (beqDecMemo a b) (ha.trans (e.trans hb.symm))⟩⟩
          else
            let fuel' := if branch then fuel - 1 else fuel
            match beqDirectFuelGo fuel' t t' with
            | ⟨rt, hrt⟩ =>
              if ht : rt then
                match beqDirectFuelGo fuel' v v' with
                | ⟨rv, hrv⟩ =>
                  if hv : rv then
                    match beqDirectFuelGo fuel' body body' with
                    | ⟨rb, hrb⟩ =>
                      ⟨rb, ⟨fun h => by rw [hl, hrt.mp ht, hrv.mp hv, hrb.mp h],
                        fun e => hrb.mpr (Expr.letE.inj e).2.2.1⟩⟩
                  else ⟨false, ⟨fun hf => Bool.noConfusion hf,
                    fun e => False.elim (hv (hrv.mpr (Expr.letE.inj e).2.1))⟩⟩
              else ⟨false, ⟨fun hf => Bool.noConfusion hf,
                fun e => False.elim (ht (hrt.mpr (Expr.letE.inj e).1))⟩⟩
        else ⟨false, ⟨fun hf => Bool.noConfusion hf,
          fun e => False.elim (hl (Expr.letE.inj e).2.2.2)⟩⟩
      | .lit l, .lit l' =>
        ⟨@decide (l = l') (Literal.ptrDec l l'),
          ⟨fun h => by rw [@of_decide_eq_true (l = l') (Literal.ptrDec l l') h],
           fun e => @decide_eq_true (l = l') (Literal.ptrDec l l') (Expr.lit.inj e)⟩⟩
      | .proj s i e, .proj s' i' e' =>
        if h : s == s' && i == i' then
          match beqDirectFuelGo fuel e e' with
          | ⟨re, hre⟩ =>
            ⟨re, ⟨fun hr => by
              have h1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
              have h2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
              rw [h1, h2, hre.mp hr],
             fun h' => hre.mpr (Expr.proj.inj h').2.2⟩⟩
        else ⟨false, ⟨fun hf => Bool.noConfusion hf, fun h' => False.elim (h (by
          obtain ⟨h1, h2, _⟩ := Expr.proj.inj h'
          subst h1; subst h2; simp))⟩⟩
      | .bvar .., .fvar .. | .bvar .., .sort .. | .bvar .., .const ..
      | .bvar .., .app .. | .bvar .., .lam .. | .bvar .., .forallE ..
      | .bvar .., .letE .. | .bvar .., .lit .. | .bvar .., .proj ..
      | .fvar .., .bvar .. | .fvar .., .sort .. | .fvar .., .const ..
      | .fvar .., .app .. | .fvar .., .lam .. | .fvar .., .forallE ..
      | .fvar .., .letE .. | .fvar .., .lit .. | .fvar .., .proj ..
      | .sort .., .bvar .. | .sort .., .fvar .. | .sort .., .const ..
      | .sort .., .app .. | .sort .., .lam .. | .sort .., .forallE ..
      | .sort .., .letE .. | .sort .., .lit .. | .sort .., .proj ..
      | .const .., .bvar .. | .const .., .fvar .. | .const .., .sort ..
      | .const .., .app .. | .const .., .lam .. | .const .., .forallE ..
      | .const .., .letE .. | .const .., .lit .. | .const .., .proj ..
      | .app .., .bvar .. | .app .., .fvar .. | .app .., .sort ..
      | .app .., .const .. | .app .., .lam .. | .app .., .forallE ..
      | .app .., .letE .. | .app .., .lit .. | .app .., .proj ..
      | .lam .., .bvar .. | .lam .., .fvar .. | .lam .., .sort ..
      | .lam .., .const .. | .lam .., .app .. | .lam .., .forallE ..
      | .lam .., .letE .. | .lam .., .lit .. | .lam .., .proj ..
      | .forallE .., .bvar .. | .forallE .., .fvar .. | .forallE .., .sort ..
      | .forallE .., .const .. | .forallE .., .app .. | .forallE .., .lam ..
      | .forallE .., .letE .. | .forallE .., .lit .. | .forallE .., .proj ..
      | .letE .., .bvar .. | .letE .., .fvar .. | .letE .., .sort ..
      | .letE .., .const .. | .letE .., .app .. | .letE .., .lam ..
      | .letE .., .forallE .. | .letE .., .lit .. | .letE .., .proj ..
      | .lit .., .bvar .. | .lit .., .fvar .. | .lit .., .sort ..
      | .lit .., .const .. | .lit .., .app .. | .lit .., .lam ..
      | .lit .., .forallE .. | .lit .., .letE .. | .lit .., .proj ..
      | .proj .., .bvar .. | .proj .., .fvar .. | .proj .., .sort ..
      | .proj .., .const .. | .proj .., .app .. | .proj .., .lam ..
      | .proj .., .forallE .. | .proj .., .letE .. | .proj .., .lit .. =>
        ⟨false, ⟨fun hf => Bool.noConfusion hf, fun e => by cases e⟩⟩
termination_by structural a

/-- `Decidable` entry point for the single-pass unboxed-fuel direct equality
fast path (`beqDirectFuelGo`). -/
@[inline, specialize md] def beqDirectFuel {md : Mode} (fuel : UInt32) (a b : @& Expr md) :
    Decidable (a = b) :=
  let r := beqDirectFuelGo fuel a b
  decidable_of_iff (r.1 = true) r.2

/-- The descent's decision: runs `beqDirectFuel 0` in registers first, falling
back to `beqDecMemo` (`beqGoX`) only on deeply branching DAGs. -/
@[inline, specialize md] def beqDec {md : Mode} (a b : @& Expr md) : Decidable (a = b) :=
  beqDirectFuel 0 a b

/-- The executed equality: pointer test, single packed-word test, then the
memoised descent.  The implementation of both `beq` (`beq_eq_beqMemo`) and
`DecidableEq` (`instDecidableEqExpr_decEq_eq_decEqPtr`). -/
@[inline, specialize md] def beqMemo {md : Mode} (a b : Expr md) : Bool :=
  match md with
  | .anon => withPtrEq a b (fun _ => if a.data == b.data then @decide (a = b) (beqDec a b) else false) (fun h => by subst h; simp)
  | .meta => withPtrEq a b (fun _ => if a.data == b.data then @decide (a = b) (beqDec a b) else false) (fun h => by subst h; simp)
  | .source => withPtrEq a b (fun _ => if a.data == b.data then @decide (a = b) (beqDec a b) else false) (fun h => by subst h; simp)

/-- The executed equality decides `a = b`. -/
theorem beqMemo_iff (a b : Expr md) : beqMemo a b = true ↔ a = b := by
  cases md <;>
    show (if a.data == b.data then @decide (a = b) (beqDec a b) else false) = true ↔ a = b <;>
    by_cases h : a = b
  · subst h; simp
  · simp [h]
  · subst h; simp
  · simp [h]
  · subst h; simp
  · simp [h]

/-- Pointer-first, memoised `DecidableEq (Expr md)`, backed by `beqMemo`. -/
@[inline, specialize md] def decEqPtr {md : Mode} (a b : Expr md) : Decidable (a = b) :=
  decidable_of_iff (beqMemo a b = true) (beqMemo_iff a b)

/-- Replace derived structural `DecidableEq (Expr md)` with pointer-first,
memoised `decEqPtr` in compiled code via `@[csimp]`. -/
@[csimp] theorem instDecidableEqExpr_decEq_eq_decEqPtr :
    @instDecidableEqExpr.decEq = @Expr.decEqPtr := by
  funext md a b; exact Subsingleton.elim _ _

/-- Identity, decided: the pointer test at runtime, `decEqPtr` as fallback.
Used by downstream memo tables (`IxCK/Kernel/Cached/ExprOpsC.lean`) to
validate address hits by identity. -/
@[inline, specialize md] def ptrDec {md : Mode} (a b : Expr md) : Decidable (a = b) :=
  match md with
  | .anon => withPtrEqDecEq (@withPtrEq (Expr .anon)) (fun _ _ _ _ => rfl) a b (fun _ => decEqPtr a b)
  | .meta => withPtrEqDecEq (@withPtrEq (Expr .meta)) (fun _ _ _ _ => rfl) a b (fun _ => decEqPtr a b)
  | .source => withPtrEqDecEq (@withPtrEq (Expr .source)) (fun _ _ _ _ => rfl) a b (fun _ => decEqPtr a b)

/-- The executed equality is the specification: `withPtrEq a b k h`
is *defined* as `k ()`, the word guard cannot reject an equal pair,
and `beqDec` is *a* decision of `a = b`, hence *the* decision. -/
theorem beqMemo_eq (a b : Expr md) : beqMemo a b = decide (a = b) := by
  by_cases h : a = b
  · simp [h, (beqMemo_iff b b).mpr rfl]
  · simp [h, show beqMemo a b ≠ true from fun h' => h ((beqMemo_iff a b).mp h')]

/-- The executed structural equality.  Definitionally `decide (a = b)`,
hence definitionally the `BEq` any `DecidableEq` type has, with
`beqMemo` substituted by the compiler on the `@[csimp]` equation
below. -/
def beq (a b : Expr md) : Bool := decide (a = b)

/-- The `Expr` twin of `Name.beq_eq_beqPtr`: `@[csimp]` on a
kernel-checked equality, not `@[implemented_by]`. -/
@[csimp] theorem beq_eq_beqMemo : @Expr.beq = @Expr.beqMemo := by
  funext md a b; exact (beqMemo_eq a b).symm

instance : BEq (Expr md) := ⟨Expr.beq⟩

/-- `beq` is lawful — it *is* `decide (· = ·)`. -/
instance : LawfulBEq (Expr md) where
  eq_of_beq h := of_decide_eq_true h
  rfl := by simp [BEq.beq, Expr.beq]

/-! ## The shared `bvar` pool

A `bvar` node is the smallest thing this checker builds and the one it
builds most: every substitution shifts loose indices, every abstraction
introduces one, the parser reads one per occurrence.  Each of those was
a fresh allocation — and, since the substitution walks stopped
recording their atoms in the per-walk memo, a fresh allocation that
nothing shared afterwards.

`bvarPool` is one **static** table of the first `bvarPoolSize` of them.
It is a closed top-level `def`, so the runtime builds it once at module
initialization and marks it persistent (`lean_mark_persistent` in the
generated C): handing out `bvarPool[i]` costs a bounds check and a
borrowed read, and its reference counting is free.  `mkBvar` is
representation-transparent (`mkBvar_eq`, `@[simp]`), so pattern
matching stays on `.bvar` and no statement anywhere changes.

**Where it is used.**  Every *runtime* `bvar` construction goes through
it, and the routing is one line: `Ix.Kernel.Expr.mkBVar` is the
cached tier's only `bvar` builder, so the substitution and abstraction
walks and the frontend's parser are all covered at once.  The
remaining `.bvar` literals in the tree are either the pure *spec*
functions of `IxCK/Kernel/ExprOps.lean` (which must keep the bare
constructor — they are what the pool is proved transparent against) or
closed constants such as the cores' `.bvar 0`, which the compiler
already lifts to a per-module `_init_…_closed__n` and marks persistent
itself.

The bound covers the corpus with room to spare: the deepest de Bruijn
index the battery produces is the 4 000-binder λ tower of
`good/perf/app-lam`. -/

/-- Size of the static `bvar` pool. -/
def bvarPoolSize : Nat := 4096

@[inherit_doc bvarPoolSize]
def bvarPool : Array (Expr md) := (Array.range bvarPoolSize).map Expr.bvar

/-- The `bvar` smart constructor: the pooled node below `bvarPoolSize`,
a fresh one above it.  Same value either way (`mkBvar_eq`). -/
@[inline] def mkBvar (i : Nat) : Expr md :=
  if h : i < bvarPool.size then bvarPool[i] else .bvar i

@[simp] theorem mkBvar_eq (i : Nat) : (mkBvar (md := md)) i = .bvar i := by
  unfold mkBvar
  split
  · simp [bvarPool]
  · rfl

end Expr

end Ix.Kernel
