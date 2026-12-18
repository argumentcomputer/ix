import Tests.Ix.Kernel.TutorialMeta

/-! # Lean sources of the certified entry's host cases

Ordinary Lean declarations that `kernel-entry-cases`
(`Tests.Ix.Kernel.EntryCases`) loads from this module's `.olean`, compiles
with Ix's compiler and submits, as canonical record bytes, to the certified
entry `Ix.Kernel.Admission.checkBytes`. Lean's kernel checked every
declaration here except the ones installed unchecked
(`TutorialMeta.bad_thm`, `bad_decl`), the inputs of the wrong type:
`levelWrong`, `falseThm` (its value is `True.intro`) and the false ι and
constructor equations at the nested blocks (`nb4IotaFalse`, `ra1IotaFalse`,
`bd2CtorFalse`, ...), the false projection equations (`projLazySndFalse`,
`projLazyFstFalse`), and `irrelCommit`, which Lean's elaborator accepts and its
kernel rejects. `BD1` and `BD2` are declared through Lean's kernel.
-/

open Tests.Ix.Kernel.TutorialMeta

namespace Tests.Ix.Kernel.EntryCaseDefs

universe u

/-! ## Accepted -/

/-- A definition. -/
def twice {α : Sort u} (f : α → α) (a : α) : α := f (f a)

/-- A theorem, by δ through `twice` and `id`. -/
theorem twiceId {α : Sort u} (a : α) : twice id a = a := rfl

/-- An inductive with its recursor, and an ι-reduction through it. -/
inductive Color where
  | red
  | green
  | blue

noncomputable def Color.next (c : Color) : Color :=
  Color.rec (motive := fun _ => Color) .green .blue .red c

theorem Color.nextRed : Color.red.next = .green := rfl

/-- A structure, its projection function, and a projection reduction. -/
structure Point where
  x : Nat
  y : Nat

theorem Point.xMk : (Point.mk Nat.zero (Nat.succ Nat.zero)).x = Nat.zero := rfl

/-- The quotient's lift reduction. -/
theorem quotLiftMk (r : Nat → Nat → Prop) (f : Nat → Nat) (h : ∀ a b, r a b → f a = f b)
    (a : Nat) : Quot.lift f h (Quot.mk r a) = f a := rfl

/-- A `Nat` literal against its constructors. -/
theorem natLit : (2 : Nat) = Nat.succ (Nat.succ Nat.zero) := rfl

/-- A pinned `Nat` operation on literals. -/
theorem natAdd : (2 : Nat) + 3 = 5 := rfl

/-- A `String` literal against its `String.ofList` expansion. -/
theorem strLit : "ab" = String.ofList [Char.ofNat 97, Char.ofNat 98] := rfl

/-- A nested inductive (through `List`). -/
inductive Tree where
  | node : List Tree → Tree

/-- A container that is itself nested (through `List`). -/
inductive LNode (α : Type) where
  | node : List (LNode α) → LNode α
  | leaf : α → LNode α

/-- A block nested through a container that is itself nested, reached through
an instance of the container's own container: `LTree.rec`'s auxiliary motives
are `[List (LNode LTree), LNode LTree]`, the container family's instance before
its head, an order in which the in-process modeller must still emit each
`pack_i` once. Ix's compiler keeps Lean's recursor, whose auxiliary motives are
in the order Lean's kernel discovers the nested occurrences (from `LTree.node`'s
field `List (LNode LTree)`, then from that auxiliary's constructor `cons`,
`LNode LTree`), so the order does not depend on addresses. -/
inductive LTree where
  | node : List (LNode LTree) → LTree

/-- The shape of `Lean.Elab.InfoTree`: nested through a structure whose field
is nested through `Array` (`PersistentArray` → `PersistentArrayNode`). Its
auxiliary motives are in Lean's discovery order, which the compiler keeps:
`[PArr ITree, PNode ITree, Array ITree, Array (PNode ITree), List ITree,
List (PNode ITree)]`. -/
inductive PNode (α : Type) where
  | node : Array (PNode α) → PNode α
  | leaf : Array α → PNode α

structure PArr (α : Type) where
  root : PNode α
  tail : Array α
  size : Nat

inductive ITree where
  | context : Nat → ITree → ITree
  | node : Nat → PArr ITree → ITree
  | hole : Nat → ITree

-- A mutual inductive block: terms and their argument lists.
mutual
inductive Tm where
  | var : Nat → Tm
  | app : Nat → Args → Tm
inductive Args where
  | nil : Args
  | cons : Tm → Args → Args
end

-- Definitions by structural recursion over the mutual block (through
-- `Tm.brecOn` and `Args.brecOn`), and a reduction through them.
mutual
def Tm.size : Tm → Nat
  | .var _ => 1
  | .app _ as => as.size + 1
def Args.size : Args → Nat
  | .nil => 0
  | .cons t as => t.size + as.size
end

theorem Tm.sizeApp : (Tm.app 0 (.cons (.var 0) .nil)).size = 2 := rfl

-- A block both mutual and nested: argument lists through `List`.
mutual
inductive MTm where
  | var : Nat → MTm
  | app : Nat → List MArg → MTm
inductive MArg where
  | pos : MTm → MArg
  | named : Nat → MTm → MArg
end

/-- Nested blocks whose index domain mentions a parameter: the nested
occurrences' index arguments (`a₀`, `[]`) mention the parameters too. -/
inductive NB (α : Type) (a₀ : α) : α → Type where
  | base : NB α a₀ a₀
  | mk : List (NB α a₀ a₀) → NB α a₀ a₀

inductive NB4 (α : Type) : List α → Type where
  | nil : NB4 α []
  | mk : List (NB4 α []) → NB4 α []

/-- A value by `NB4`'s recursors (both motives), and its ι reduction. -/
noncomputable def nb4Val (t : NB4 Nat []) : Nat :=
  NB4.rec (motive_1 := fun _ _ => Nat) (motive_2 := fun _ => Nat) 0 (fun _ ih => ih + 1) 0
    (fun _ _ ih1 ih2 => ih1 + ih2 + 1) t

theorem nb4Iota : nb4Val (NB4.mk [NB4.nil]) = 2 := rfl

/-- Nested blocks with a reflexive field into a member: in a constructor of
the block (`RA1`), and in a container pinned at a function into the block
(`RA3`: the container's own field, `Option.some`'s, is reflexive). -/
inductive RA1 where
  | leaf : RA1
  | mk : (Nat → RA1) → List RA1 → RA1

inductive RA3 where
  | leaf : RA3
  | mk : Option (Nat → RA3) → RA3

/-- Values by the blocks' recursors, and ι reductions through the
reflexive fields' hypotheses. -/
noncomputable def ra1Val (t : RA1) : Nat :=
  RA1.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) 1 (fun _ _ ihf ihl => ihf 0 + ihl + 1) 0
    (fun _ _ ih1 ih2 => ih1 + ih2) t

theorem ra1Iota : ra1Val (RA1.mk (fun _ => RA1.leaf) [RA1.leaf]) = 3 := rfl

noncomputable def ra3Val (t : RA3) : Nat :=
  RA3.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) 1 (fun _ ih => ih + 1) 0
    (fun _ ih => ih 0 + 5) t

theorem ra3Iota : ra3Val (RA3.mk (some fun _ => RA3.leaf)) = 7 := rfl

/-- Nested blocks with a recursive occurrence behind a definition (`Id' T`,
which Lean's kernel reads after whnf): in a constructor of the block (`BD1`)
and in a container's (`BD2`, through `List (Id' BD2)`). Declared through
Lean's kernel: the elaborator's `SizeOf` generation fails on them. -/
def Id' (α : Type) : Type := α

open Lean in
run_cmd Elab.Command.liftCoreM do
  let ns := `Tests.Ix.Kernel.EntryCaseDefs
  let idT (t : Expr) := mkApp (mkConst (ns ++ `Id')) t
  let list (t : Expr) := mkApp (mkConst ``List [Level.zero]) t
  let bd1 := mkConst (ns ++ `BD1)
  addDecl (.inductDecl [] 0 [⟨ns ++ `BD1, mkSort Level.one,
    [⟨ns ++ `BD1.leaf, bd1⟩,
     ⟨ns ++ `BD1.mk, mkForall `a .default (idT bd1) (mkForall `b .default (list bd1) bd1)⟩]⟩] false)
  let bd2 := mkConst (ns ++ `BD2)
  addDecl (.inductDecl [] 0 [⟨ns ++ `BD2, mkSort Level.one,
    [⟨ns ++ `BD2.leaf, bd2⟩, ⟨ns ++ `BD2.mk, mkForall `a .default (list (idT bd2)) bd2⟩]⟩] false)

/-- Values by the blocks' recursors, and ι reductions through the
hypotheses of the fields behind `Id'`. -/
noncomputable def bd1Val (t : BD1) : Nat :=
  BD1.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) 1 (fun _ _ iha ihb => iha + ihb + 1) 0
    (fun _ _ ih1 ih2 => ih1 + ih2) t

-- Honest-case claims Lean's elaborator cannot check (it does not find the auxiliary
-- recursors a kernel-declared nested block's rules name), so installed unchecked and
-- checked by Ix; the false-claim and forged-record cases carry the defensive side.
bad_thm bd1Iota : bd1Val (BD1.mk BD1.leaf [BD1.leaf]) = 3 :=
  unchecked (Eq.refl (bd1Val (BD1.mk BD1.leaf [BD1.leaf])))

noncomputable def bd2Val (t : BD2) : Nat :=
  BD2.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) 1 (fun _ ih => ih + 1) 0
    (fun _ _ ih1 ih2 => ih1 + ih2) t

bad_thm bd2Iota : bd2Val (BD2.mk [BD2.leaf]) = 2 := unchecked (Eq.refl (bd2Val (BD2.mk [BD2.leaf])))

/-- A nested block whose field mentions a member only where whnf erases it:
`KE Nat (EA α)`, with `KE a _ := a`, at the under-applied `EA α : Nat → Type`. -/
def KE (a : Type) (_ : Nat → Type) : Type := a

inductive EA (α : Type) : Nat → Type where
  | base : EA α 0
  | mk : KE Nat (EA α) → List (EA α 0) → EA α 1

/-- A value by `EA`'s recursors, and an ι reduction through the erasing field. -/
noncomputable def eaVal (t : EA Nat 1) : Nat :=
  EA.rec (motive_1 := fun _ _ => Nat) (motive_2 := fun _ => Nat) 0 (fun (n : Nat) _ ih => n + ih + 1) 0
    (fun _ _ ih1 ih2 => ih1 + ih2) t

theorem eaIota : eaVal (EA.mk (5 : Nat) [EA.base]) = 6 := rfl

/-- Blocks whose formers are declared at a definition, which Lean's kernel reads
after whnf: a nested block's sort (`GA : GType`, `GType := Type`, nested through
`List`), a nested block's index telescope (`GI : GFam`, `GFam := Nat → Type`) and a
mutual block's sorts (`GE`, `GO : GType`). Declared through Lean's kernel. (Lean
counts a block's parameters on the declared type, so a parameter telescope behind a
definition is not a Lean shape.) -/
def GType : Type 1 := Type

def GFam : Type 1 := Nat → Type

open Lean in
run_cmd Elab.Command.liftCoreM do
  let ns := `Tests.Ix.Kernel.EntryCaseDefs
  let list (t : Expr) := mkApp (mkConst ``List [Level.zero]) t
  let ga := mkConst (ns ++ `GA)
  addDecl (.inductDecl [] 0 [⟨ns ++ `GA, mkConst (ns ++ `GType),
    [⟨ns ++ `GA.leaf, ga⟩, ⟨ns ++ `GA.mk, mkForall `a .default (list ga) ga⟩]⟩] false)
  let gi (n : Expr) := mkApp (mkConst (ns ++ `GI)) n
  let z := mkConst ``Nat.zero
  addDecl (.inductDecl [] 0 [⟨ns ++ `GI, mkConst (ns ++ `GFam),
    [⟨ns ++ `GI.leaf, gi z⟩,
     ⟨ns ++ `GI.mk, mkForall `a .default (list (gi z)) (gi (mkApp (mkConst ``Nat.succ) z))⟩]⟩] false)
  let ge := mkConst (ns ++ `GE)
  let go := mkConst (ns ++ `GO)
  addDecl (.inductDecl [] 0 [
    ⟨ns ++ `GE, mkConst (ns ++ `GType),
      [⟨ns ++ `GE.zero, ge⟩, ⟨ns ++ `GE.succ, mkForall `o .default go ge⟩]⟩,
    ⟨ns ++ `GO, mkConst (ns ++ `GType), [⟨ns ++ `GO.succ, mkForall `e .default ge go⟩]⟩] false)

/-- Values by the blocks' recursors, and ι reductions through them. -/
noncomputable def gaVal (t : GA) : Nat :=
  GA.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) 1 (fun _ ih => ih + 1) 0
    (fun _ _ ih1 ih2 => ih1 + ih2) t

noncomputable def giVal (t : GI 1) : Nat :=
  GI.rec (motive_1 := fun _ _ => Nat) (motive_2 := fun _ => Nat) 1 (fun _ ih => ih + 1) 0
    (fun _ _ ih1 ih2 => ih1 + ih2) t

noncomputable def geVal (t : GE) : Nat :=
  GE.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) 0 (fun _ ih => ih + 1) (fun _ ih => ih + 1) t

-- Honest-case claims installed unchecked, as `bd1Iota`'s (Lean's elaborator does not
-- unfold a kernel-declared block's formers or find its auxiliary recursors), and
-- checked by Ix.
bad_thm gaIota : gaVal (GA.mk [GA.leaf]) = 2 := unchecked (Eq.refl (gaVal (GA.mk [GA.leaf])))

bad_thm giIota : giVal (GI.mk [GI.leaf]) = 2 := unchecked (Eq.refl (giVal (GI.mk [GI.leaf])))

bad_thm geIota : geVal (GE.succ (GO.succ GE.zero)) = 2 :=
  unchecked (Eq.refl (geVal (GE.succ (GO.succ GE.zero))))

-- False ι equations at the blocks whose formers are declared at a definition, installed in
-- Lean unchecked (must-reject cases).
bad_thm gaIotaFalse : gaVal (GA.mk [GA.leaf]) = 3 := unchecked (Eq.refl (gaVal (GA.mk [GA.leaf])))

bad_thm giIotaFalse : giVal (GI.mk [GI.leaf]) = 1 := unchecked (Eq.refl (giVal (GI.mk [GI.leaf])))

bad_thm geIotaFalse : geVal (GE.succ (GO.succ GE.zero)) = 1 :=
  unchecked (Eq.refl (geVal (GE.succ (GO.succ GE.zero))))

/-- The face of a `partial` definition: an opaque constant whose value is an
inhabitant of its type. The recursive body is the `partial` companion
`loop._unsafe_rec`. -/
partial def loop (n : Nat) : Nat := loop (n + 1)

/- A mutual `partial` block of three (the typing tier): Lean adds the
companions `ping._unsafe_rec`, `pong._unsafe_rec` and `pang._unsafe_rec` as one
partial `mutualDefnDecl`. The bodies differ, so that the compiler keeps
three members (alpha-equivalent members collapse into one). -/
mutual
partial def ping (n : Nat) : Nat := pong (n + 1)
partial def pong (n : Nat) : Nat := pang (n + 2)
partial def pang (n : Nat) : Nat := ping (n + 3)
end

/- `badFalse : False := badFalse`, a partial definition of `False`, which
Lean's kernel accepts in partial mode (the elaborator would want `Inhabited
False`, so it is added directly). The typing tier types it with itself
opaque; the logical environment never holds it. -/
open Lean in
run_meta do
  let n := `Tests.Ix.Kernel.EntryCaseDefs.badFalse
  addDecl (.mutualDefnDecl [
    { name := n, levelParams := [], type := mkConst ``False, value := mkConst n,
      hints := .opaque, safety := .partial, all := [n] }])

/- `deltaT : Sort 2 → Sort 2 := fun x => x` and `deltaUse : deltaT (Sort 1) :=
Sort 0`, partial: Lean's kernel accepts `deltaUse` by unfolding `deltaT`
(`is_delta` unfolds partial definitions); the typing tier keeps `deltaT`
opaque, so it declines `deltaUse`. -/
open Lean in
run_meta do
  let T := `Tests.Ix.Kernel.EntryCaseDefs.deltaT
  let U := `Tests.Ix.Kernel.EntryCaseDefs.deltaUse
  let s2 := mkSort (.succ .one)
  addDecl (.mutualDefnDecl [
    { name := T, levelParams := [], type := .forallE `x s2 s2 .default,
      value := .lam `x s2 (.bvar 0) .default, hints := .opaque, safety := .partial, all := [T] }])
  addDecl (.mutualDefnDecl [
    { name := U, levelParams := [], type := mkApp (mkConst T) (mkSort .one),
      value := mkSort .zero, hints := .opaque, safety := .partial, all := [U] }])

/- The unsafe stage of the typing tier: an unsafe definition, an unsafe
opaque (Lean checks it in safe mode), an unsafe axiom of `False` and an
unsafe definition of `False` by it. The tier types all four; the logical
environment never holds them. -/
unsafe def unsafeSucc (n : Nat) : Nat := n + 1
unsafe opaque unsafeOpq : Nat
unsafe axiom unsafeAx : False
-- a definition of a proposition on purpose: Lean has no unsafe theorems
set_option linter.defProp false in
unsafe def unsafeFalse : False := unsafeAx

/-- An equation between elements of a `Subtype` of a type in
`Sort (imax (u+2) (imax (v+1) v))`, the shape of `RatFunc.liftOn_def` (an
`irreducible_def` unfolding lemma). Lean elaborates `Subtype.{W}` and
`Eq.{max 1 W}`; Ix's compiler stores each level as its canonical form,
`Subtype.{imax (max (u+2) (v+1)) v}` and `Eq.{max (v+1) (imax (u+2) v)}`.
The `Subtype`'s type `Sort (max (imax (max (u+2) (v+1)) v) 1)` is the
`Eq`'s domain at every valuation, which nanoda's level comparison (the
official kernel's) does not establish; the kernel's comparison decides that
case by Géran's sublevels (`IxCK/Kernel/LevelGeran.lean`).
-/
theorem levelCanon.{w, x} {a b : {_f : (K : Type w) → (P : Sort x) → P // True}} (h : a = b) :
    a = b := h

/-! Projections of an expensive structure, differing only in an
argument: `.re` unfolds on both sides to a projection of `S u` and of
`S ()`. Definitional equality head-normalizes with the official kernel's
`cheap_proj` mode, which leaves both projections stuck at `S _`, and lazy
delta then compares the arguments of `S`. Reducing either structure with
the full `whnf` evaluates `S`, Θ(2^17) steps. -/
namespace ProjCheap

structure C where
  re : Nat
  im : Nat

def N : Nat := 2 ^ 17

def S (_ : Unit) : C := (List.range N).foldr (fun i acc => ⟨i + acc.re, 0⟩) ⟨0, 0⟩

def u : Unit := ()

theorem projCheapStruct : (S u).re = (S ()).re := rfl

end ProjCheap

/-! Same-slot projections whose scrutinees differ only in the field the
projection does not select. The official kernel's
`lazy_delta_proj_reduction` unfolds `P` and `Q`, projects both constructor
applications and compares `0 =?= 0`; comparing the whole scrutinees
reaches `slow 100000 =?= slow 100001`, a long unfolding chain. `Q`
spells its first field `Nat.zero` so that it is not α-equivalent to `P`:
content addressing would identify the two, and the lazy-delta step's
same-head argument comparison would then compare
`slow 100000 =?= slow 100001` before any projection (`ProjLazySame`). -/
namespace ProjLazy

def loop : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => loop n (acc + 1)

def slow (n : Nat) : Nat := loop n 0

def P (a : Nat) : Nat × Nat := (0, a)

def Q (a : Nat) : Nat × Nat := (Nat.zero, a)

theorem projLazyStruct : (P (slow 100000)).1 = (Q (slow 100001)).1 := rfl

/-- `P` with its fields swapped, so that the differing argument is the first
field. -/
def R (a : Nat) : Nat × Nat := (a, 0)

/-- `R` with its second field spelled `Nat.zero`. -/
def S (a : Nat) : Nat × Nat := (a, Nat.zero)

end ProjLazy

/-! The same case as written upstream (`tests/e2e/src/proj_lazy_struct.lean`),
with `P` and `Q` spelled alike. Lean's kernel sees two constants and compares
`0 =?= 0` after projecting. Content addressing gives `P` and `Q` one address,
so here the lazy-delta step sees one constant on both sides and first compares
its arguments, `slow 100000 =?= slow 100001`, as Lean's kernel does for a
constant against itself (`is_def_eq_args` at equal regular heads). That
comparison exhausts the lazy-delta loop's step budget (`defeqLoopFuel`) and the
case is declined, where Lean's kernel, which has no such budget, accepts it. -/
namespace ProjLazySame

def loop : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => loop n (acc + 1)

def slow (n : Nat) : Nat := loop n 0

def P (a : Nat) : Nat × Nat := (0, a)

def Q (a : Nat) : Nat × Nat := (0, a)

theorem projLazyStruct : (P (slow 100000)).1 = (Q (slow 100001)).1 := rfl

end ProjLazySame

/-- Upstream con-leche's `typeCommitControl` (`tests/e2e/src/irrel_commit.lean`),
verbatim: `irrelCommit`'s shape with a `Type`-valued motive, so the two sides
`F a` and `F (Acc.intro x g)` are not proofs and no proof-irrelevance test
applies; argument congruence equates them, through `a` and `Acc.intro x g`,
two proofs of `Acc r x`. Lean accepts it. -/
theorem IrrelCommit.typeCommitControl {α : Type} {r : α → α → Prop} {x : α}
    (Ts : α → Type)
    (g : ∀ y, r y x → Acc r y)
    (F : (p : Acc r x) → (@Acc.rec α r (fun _ _ => Type) (fun z _ _ => Ts z) x p))
    (G : (p : Acc r x) → (@Acc.rec α r (fun _ _ => Type) (fun z _ _ => Ts z) x p) → α)
    (a : Acc r x) :
    G a (F a) = G (Acc.intro x g) (F (Acc.intro x g)) := rfl

namespace OmegaKloop

/-! Upstream con-leche's `omega_kloop` (`tests/e2e/src/omega_kloop.lean`). `Ω`
is a proof with no weak-head normal form: an impredicative `Prop`, `propext`
and K-like `Eq.rec` reduction make it re-apply itself. `demo` never needs `Ω`
reduced, and Lean accepts it. The checker meets `Ω ≟ ι` when it checks the
β-redex's argument `f Ω ι` against the binder domain `Ω = ι`, and in Lean's
order it head-normalises both sides before the proof-irrelevance test that
would equate them. -/

/-- The proposition both sides prove. -/
def P : Prop := ∀ A : Prop, A → A

local notation "δ" => (fun z : P => z (P → P) (fun x => x) z)
local notation "Ω" =>
  (δ (fun (A : Prop) (a : A) =>
    @Eq.rec Prop (P → P)
      (fun (B : Prop) (_ : (P → P) = B) => B)
      δ A (propext (Iff.intro (fun _ => a) (fun _ x => x)))))
local notation "ι" => (fun (A : Prop) (a : A) => a)
local notation "E" =>
  ((fun f : ∀ p q : P, p = q =>
    (fun _ : Ω = ι => True.intro) (f Ω ι))
    (fun p q : P => Eq.refl p))

/-- `E` reduces by β to `True.intro` without touching `f Ω ι`. -/
theorem demo : E = True.intro := Eq.refl E

end OmegaKloop

/-! ## Refused -/

/-- An axiom other than the pinned standard ones. -/
axiom someAxiom (n : Nat) : n = n

-- `∀ (α : Sort w) (a : α), @Eq.{w+1} α a a`, by `Eq.refl.{w+1}`: an
-- equation at the wrong universe level, installed in Lean unchecked. No
-- valuation of `w` makes it well typed: a reject by the complete level
-- comparison, not a decline.
bad_decl .thmDecl {
  name := `Tests.Ix.Kernel.EntryCaseDefs.levelWrong
  levelParams := [`w]
  type := .forallE `α (.sort (.param `w))
    (.forallE `a (.bvar 0) (Lean.mkApp3 (.const ``Eq [.succ (.param `w)]) (.bvar 1) (.bvar 0) (.bvar 0))
      .default) .default
  value := .lam `α (.sort (.param `w))
    (.lam `a (.bvar 0) (Lean.mkApp2 (.const ``Eq.refl [.succ (.param `w)]) (.bvar 1) (.bvar 0)) .default)
    .default }

-- A theorem of `False`, installed in Lean unchecked.
bad_thm falseThm : False := unchecked True.intro

-- A false ι equation and a false constructor equation at `NB4`, installed in
-- Lean unchecked: the modeled route's recursor and constructors must not
-- equate them.
bad_thm nb4IotaFalse : nb4Val (NB4.mk [NB4.nil]) = 3 := unchecked (Eq.refl (nb4Val (NB4.mk [NB4.nil])))

bad_thm nb4CtorFalse : NB4.nil (α := Nat) = NB4.mk [] := unchecked (Eq.refl (NB4.nil (α := Nat)))

-- False ι equations through the reflexive fields of `RA1` and `RA3`, and a
-- false constructor equation at `RA3`, installed in Lean unchecked.
bad_thm ra1IotaFalse : ra1Val (RA1.mk (fun _ => RA1.leaf) [RA1.leaf]) = 4 :=
  unchecked (Eq.refl (ra1Val (RA1.mk (fun _ => RA1.leaf) [RA1.leaf])))

bad_thm ra3IotaFalse : ra3Val (RA3.mk (some fun _ => RA3.leaf)) = 6 :=
  unchecked (Eq.refl (ra3Val (RA3.mk (some fun _ => RA3.leaf))))

bad_thm ra3CtorFalse : RA3.mk none = RA3.leaf := unchecked (Eq.refl (RA3.mk none))

-- A false ι equation through `BD1`'s field behind `Id'`, and a false
-- constructor equation at `BD2`, installed in Lean unchecked.
bad_thm bd1IotaFalse : bd1Val (BD1.mk BD1.leaf [BD1.leaf]) = 4 :=
  unchecked (Eq.refl (bd1Val (BD1.mk BD1.leaf [BD1.leaf])))

bad_thm bd2CtorFalse : BD2.mk [] = BD2.leaf := unchecked (Eq.refl (BD2.mk []))

-- A false ι equation through `EA`'s erasing field, installed in Lean unchecked.
bad_thm eaIotaFalse : eaVal (EA.mk (5 : Nat) [EA.base]) = 7 :=
  unchecked (Eq.refl (eaVal (EA.mk (5 : Nat) [EA.base])))

-- Same-slot projections whose scrutinees differ in the projected field,
-- installed in Lean unchecked: the scrutinees unfold to pairs whose projected
-- fields `1` and `2` differ. The second field (`P`, `Q`), and the first
-- (`R`, `S`).
bad_thm projLazySndFalse : (ProjLazy.P 1).2 = (ProjLazy.Q 2).2 := unchecked (Eq.refl (ProjLazy.P 1).2)

bad_thm projLazyFstFalse : (ProjLazy.R 1).1 = (ProjLazy.S 2).1 := unchecked (Eq.refl (ProjLazy.R 1).1)

-- Upstream con-leche's `irrelCommit` (`tests/e2e/src/irrel_commit.lean`),
-- installed in Lean unchecked: Lean's elaborator accepts `rfl` here and its
-- kernel rejects the declaration. `F a` and `F (Acc.intro x g)` are proofs
-- whose propositions are not definitionally equal (`Acc.rec` is stuck on `a`
-- and reduces on `Acc.intro x g`), so proof irrelevance decides the pair as
-- not equal, and the comparison ends there.
bad_thm irrelCommit : ∀ {α : Type} {r : α → α → Prop} {x : α} (Ps : α → Prop)
    (g : ∀ y, r y x → Acc r y)
    (F : (p : Acc r x) → (@Acc.rec α r (fun _ _ => Prop) (fun z _ _ => Ps z) x p))
    (G : (p : Acc r x) → (@Acc.rec α r (fun _ _ => Prop) (fun z _ _ => Ps z) x p) → α)
    (a : Acc r x), G a (F a) = G (Acc.intro x g) (F (Acc.intro x g)) :=
  unchecked (fun {α : Type} {r : α → α → Prop} {x : α} (Ps : α → Prop)
    (_g : ∀ y, r y x → Acc r y)
    (F : (p : Acc r x) → (@Acc.rec α r (fun _ _ => Prop) (fun z _ _ => Ps z) x p))
    (G : (p : Acc r x) → (@Acc.rec α r (fun _ _ => Prop) (fun z _ _ => Ps z) x p) → α)
    (a : Acc r x) => Eq.refl (G a (F a)))

end Tests.Ix.Kernel.EntryCaseDefs
