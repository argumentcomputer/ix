module

public import IxCK.Kernel.SetModel.Ops
public import IxCK.Kernel.SetModel.TupleTower

@[expose] public section

/-!
# The abstract recursor (two-regime `piR`/`lamR`)

A recursor family over an inductive block, presented by its rules alone, and the
theorem that the rules determine it. Adapted cleanly from `con-leche`'s `SetModel/Recursor`
to IxCK's two-regime `piR`/`lamR` operators at eliminating sort `ℓ`.

An `Algebra V k ℓ` names, for every class `c : Fin k` of the family:
* the index telescope `indices c` (of `count c` binders),
* the set of majors `major c xs` at the indices `xs`,
* the motive `motive c` and the minor premises `minor c j`,
* which constructor and fields a major decodes as (`ctor`),
* the recursive calls each field makes (`RecField`).

The recursor's graph is the inductive relation `Algebra.Eval`: the rules read as
closure conditions. `Algebra.Sound` collects the five facts that make the graph
a total function on valid calls (`Sound.total`, `Sound.functional`), yielding
`Sound.value`, the ι law (`Sound.iota`), and the set-theoretic recursor leaf
(`Sound.leaf`, `Sound.leaf_mem`, `Sound.apply`).
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower (TeleS FitsS)
open Ix.Kernel.SetModel

universe w

variable {V : Type w} [SetTheory V]

/-! ## Iterated application and two-regime telescopes -/

/-- `f v₁ … vₙ` on values. -/
noncomputable def appList (f : V) (as : List V) : V := as.foldl SetTheory.app f

@[simp] theorem appList_nil (f : V) : appList f [] = f := rfl
@[simp] theorem appList_cons (f a : V) (as : List V) :
    appList f (a :: as) = appList (SetTheory.app f a) as := rfl

theorem appList_append (f : V) (as bs : List V) :
    appList f (as ++ bs) = appList (appList f as) bs := by
  unfold appList
  exact List.foldl_append

theorem appList_pt : ∀ (as : List V), appList (pt : V) as = pt
  | [] => rfl
  | _ :: as => by rw [appList_cons, app_pt]; exact appList_pt as

/-- Iterated two-regime dependent product at codomain sort `ℓ`. -/
noncomputable def piTeleR (ℓ : Nat) : {n : Nat} → TeleS V n → (List V → V) → V
  | _, .nil, B => B []
  | _, .cons A T, B => piR ℓ A fun a => piTeleR ℓ (T a) fun as => B (a :: as)

/-- Iterated two-regime abstraction at codomain sort `ℓ`. -/
noncomputable def lamTeleR (ℓ : Nat) : {n : Nat} → TeleS V n → (List V → V) → V
  | _, .nil, g => g []
  | _, .cons A T, g => lamR ℓ A fun a => lamTeleR ℓ (T a) fun as => g (a :: as)

@[simp] theorem piTeleR_nil (ℓ : Nat) (B : List V → V) :
    piTeleR ℓ (TeleS.nil (V := V)) B = B [] := rfl
theorem piTeleR_cons (ℓ : Nat) {n : Nat} (A : V) (T : V → TeleS V n) (B : List V → V) :
    piTeleR ℓ (.cons A T) B = piR ℓ A fun a => piTeleR ℓ (T a) fun as => B (a :: as) := rfl
@[simp] theorem lamTeleR_nil (ℓ : Nat) (g : List V → V) :
    lamTeleR ℓ (TeleS.nil (V := V)) g = g [] := rfl
theorem lamTeleR_cons (ℓ : Nat) {n : Nat} (A : V) (T : V → TeleS V n) (g : List V → V) :
    lamTeleR ℓ (.cons A T) g = lamR ℓ A fun a => lamTeleR ℓ (T a) fun as => g (a :: as) := rfl

theorem lamTeleR_mem (ℓ : Nat) : ∀ {n : Nat} (T : TeleS V n) {g B : List V → V},
    (∀ as, FitsS T as → g as ∈ˢ B as) → lamTeleR ℓ T g ∈ˢ piTeleR ℓ T B
  | _, .nil, _, _, hg => hg [] trivial
  | _, .cons A T, g, B, hg => by
    rw [lamTeleR_cons, piTeleR_cons]
    exact lamR_mem fun a ha =>
      lamTeleR_mem ℓ (T a) fun as hs => hg (a :: as) (And.intro ha hs)

theorem appList_lamTeleR_pos {ℓ : Nat} (hℓ : ℓ ≠ 0) :
    ∀ {n : Nat} (T : TeleS V n) (g : List V → V) {as : List V},
      FitsS T as → appList (lamTeleR ℓ T g) as = g as
  | _, .nil, _, [], _ => rfl
  | _, .nil, _, _ :: _, h => False.elim h
  | _, .cons _ _, _, [], h => False.elim h
  | _, .cons A T, g, a :: as, h => by
    rw [lamTeleR_cons, appList_cons, app_lamR_pos hℓ h.1]
    exact appList_lamTeleR_pos hℓ (T a) (fun bs => g (a :: bs)) h.2

theorem lamTeleR_zero_cons {n : Nat} (A : V) (T : V → TeleS V n) (g : List V → V) :
    lamTeleR 0 (.cons A T) g = pt := by
  rw [lamTeleR_cons, lamR_zero]

theorem appList_lamTeleR_zero_tail :
    ∀ {n : Nat} (T : TeleS V n) (M : List V → V) (f : List V → V → V)
      {xs : List V} (x : V), FitsS T xs →
      appList (lamTeleR 0 T fun ys => lamR 0 (M ys) fun y => f ys y) (xs ++ [x]) = pt
  | _, .nil, _, _, [], _, _ => by
    simp only [List.nil_append, appList_cons, appList_nil, lamTeleR_nil, lamR_zero, app_pt]
  | _, .nil, _, _, _ :: _, _, h => False.elim h
  | _, .cons _ _, _, _, [], _, h => False.elim h
  | _, .cons A T, _, _, _ :: _, _, _ => by
    rw [lamTeleR_zero_cons]
    exact appList_pt _

theorem lamTeleR_congr (ℓ : Nat) : ∀ {n : Nat} (T : TeleS V n) {g g' : List V → V},
    (∀ as, FitsS T as → g as = g' as) → lamTeleR ℓ T g = lamTeleR ℓ T g'
  | _, .nil, _, _, h => h [] trivial
  | _, .cons A T, g, g', h => by
    rw [lamTeleR_cons, lamTeleR_cons]
    exact lamR_congr fun a ha =>
      lamTeleR_congr ℓ (T a) fun as hs => h (a :: as) (And.intro ha hs)

theorem piTeleR_congr (ℓ : Nat) : ∀ {n : Nat} (T : TeleS V n) {B B' : List V → V},
    (∀ as, FitsS T as → B as = B' as) → piTeleR ℓ T B = piTeleR ℓ T B'
  | _, .nil, _, _, h => h [] trivial
  | _, .cons A T, B, B', h => by
    rw [piTeleR_cons, piTeleR_cons]
    exact piR_congr fun a ha =>
      piTeleR_congr ℓ (T a) fun as hs => h (a :: as) (And.intro ha hs)

/-! ## Abstract recursor algebras -/

/-- A recursor call: the class, the index arguments and the major premise. -/
structure Call (V : Type w) (k : Nat) where
  cls : Fin k
  indices : List V
  major : V

/-- A recursive field among the constructor fields `fs`: the field at `slot`,
a function of `arity` arguments ranging over `args`, whose value at the
arguments `xs` is a major of class `cls` at the indices `indices xs`. -/
structure RecField (V : Type w) (k : Nat) (fs : List V) where
  slot : Fin fs.length
  cls : Fin k
  arity : Nat
  args : TeleS V arity
  indices : List V → List V

namespace RecField

variable {k : Nat} {fs : List V} (r : RecField V k fs)

/-- The recursive call the field makes at the arguments `xs`. -/
noncomputable def call (xs : List V) : Call V k :=
  ⟨r.cls, r.indices xs, appList (fs.get r.slot) xs⟩

/-- The induction hypothesis passed to the minor premise at eliminating sort `ℓ`. -/
noncomputable def hypothesis (ℓ : Nat) (f : Call V k → V) : V :=
  lamTeleR ℓ r.args fun xs => f (r.call xs)

/-- Applying the induction hypothesis at positive eliminating sort `ℓ ≠ 0`. -/
theorem beta_pos {ℓ : Nat} (hℓ : ℓ ≠ 0) (f : Call V k → V) {xs : List V}
    (hx : FitsS r.args xs) :
    appList (r.hypothesis ℓ f) xs = f (r.call xs) :=
  appList_lamTeleR_pos hℓ r.args _ hx

end RecField

/-- **A recursor family over `k` classes at eliminating sort `ℓ`, by its rules.** -/
structure Algebra (V : Type w) (k : Nat) (ℓ : Nat) where
  count : Fin k → Nat
  indices : (c : Fin k) → TeleS V (count c)
  major : Fin k → List V → V
  motive : Fin k → V
  minor : Fin k → Nat → V
  fields : Fin k → Nat → (fs : List V) → List (RecField V k fs)
  ctor : Call V k → Nat → List V → Prop

namespace Algebra

variable {k ℓ : Nat} (A : Algebra V k ℓ)

/-- A call is valid when its indices fit the index telescope and its major is a
member of the majors at those indices. -/
inductive Valid : Call V k → Prop where
  | intro {c xs x} : FitsS (A.indices c) xs → x ∈ˢ A.major c xs → Valid ⟨c, xs, x⟩

/-- The motive at the call: the type the recursor's value at `a` must inhabit. -/
noncomputable def result (a : Call V k) : V :=
  appList (A.motive a.cls) (a.indices ++ [a.major])

/-- The rule's right-hand side: the minor premise `j` applied to the fields `fs`
and to the induction hypotheses read off `f`. -/
noncomputable def step (c : Fin k) (j : Nat) (fs : List V) (f : Call V k → V) : V :=
  appList (A.minor c j) (fs ++ (A.fields c j fs).map fun r => r.hypothesis ℓ f)

/-- **The recursor's graph**: `Eval a v` when `a` decodes as constructor `j`
with fields `fs` and `v` is the rule's right-hand side at some `f` that is a
value of the graph at every recursive call. -/
inductive Eval : Call V k → V → Prop where
  | intro {a j fs} (f : Call V k → V) : A.ctor a j fs →
      (∀ r ∈ A.fields a.cls j fs, ∀ xs, FitsS r.args xs → Eval (r.call xs) (f (r.call xs))) →
      Eval a (A.step a.cls j fs f)

/-- **What makes the rules determine the recursor.**
Under these five facts the graph `Eval` has a unique value at every valid call
(`Sound.total`, `Sound.functional`), and the selected value satisfies the ι law
(`Sound.iota`). -/
structure Sound : Prop where
  /-- At a `Prop`-motive (`ℓ = 0`), the motive at every valid call is a truth value. -/
  target_zero : ℓ = 0 → ∀ a, A.Valid a → A.result a ∈ˢ (univZero : V)
  /-- Every recursive call of a decoded major is valid. -/
  child : ∀ a j fs, A.ctor a j fs →
    ∀ r ∈ A.fields a.cls j fs, ∀ xs, FitsS r.args xs → A.Valid (r.call xs)
  /-- The rule's right-hand side inhabits the motive whenever the induction
  hypotheses inhabit the motive at the recursive calls. -/
  minor : ∀ a j fs, A.ctor a j fs → ∀ f : Call V k → V,
    (∀ r ∈ A.fields a.cls j fs, ∀ xs, FitsS r.args xs →
      f (r.call xs) ∈ˢ A.result (r.call xs)) → A.step a.cls j fs f ∈ˢ A.result a
  /-- Two decodings of the same major are equal, or the motive is a subsingleton.
  Discharged three ways:
  * `ℓ = 0`: `target_zero` makes `A.result a` a truth value (subsingleton);
  * `w ≠ 0`: constructor encoding `inj j (mkTower fs)` is injective;
  * `w = 0, ℓ ≠ 0`: subsingleton criterion (`blockLargeElimAllowed`). -/
  unique : ∀ a j fs j' fs', A.ctor a j fs → A.ctor a j' fs' →
    (j = j' ∧ fs = fs') ∨ ∀ x y, x ∈ˢ A.result a → y ∈ˢ A.result a → x = y
  /-- Induction over the valid calls along the recursive calls of their decodings. -/
  induction : ∀ P : Call V k → Prop,
    (∀ a j fs, A.ctor a j fs →
      (∀ r ∈ A.fields a.cls j fs, ∀ xs, FitsS r.args xs → P (r.call xs)) → P a) →
    ∀ a, A.Valid a → P a

variable {A} (h : A.Sound)
include h

/-- Every value of the graph inhabits the motive. -/
theorem Sound.mem {a : Call V k} {v : V} (e : A.Eval a v) : v ∈ˢ A.result a := by
  induction e with
  | intro f hc _ ih => exact h.minor _ _ _ hc f ih

/-- **The graph is functional**: by `unique`, two values at the same call are equal. -/
theorem Sound.functional {a : Call V k} {v : V} (e : A.Eval a v) :
    ∀ {w}, A.Eval a w → v = w := by
  induction e with
  | @intro a j fs f hc children ih =>
    intro w other
    cases other with
    | @intro _ j' fs' g hc' children' =>
      rcases h.unique a j fs j' fs' hc hc' with ⟨rfl, rfl⟩ | sub
      · unfold step
        refine congrArg (fun ys => appList _ (fs ++ ys)) (List.map_congr_left fun r hr => ?_)
        exact lamTeleR_congr ℓ r.args fun xs hx => ih r hr xs hx (children' r hr xs hx)
      · exact sub _ _ (h.mem (.intro f hc children)) (h.mem (.intro g hc' children'))

/-- **The graph is total** on the valid calls, by `induction`. -/
theorem Sound.total (a : Call V k) (ha : A.Valid a) : ∃ v, A.Eval a v := by
  classical
  refine h.induction (fun b => ∃ v, A.Eval b v) (fun b j fs hc ih => ?_) a ha
  let f := fun x => if hx : ∃ v, A.Eval x v then Classical.choose hx else empty
  refine ⟨_, .intro f hc fun r hr xs hx => ?_⟩
  have ex := ih r hr xs hx
  unfold f
  rw [dif_pos ex]
  exact Classical.choose_spec ex

/-- The recursor: the graph's value at a valid call (by choice from `Sound.total`),
`empty` elsewhere. -/
noncomputable def Sound.value (a : Call V k) : V := by
  classical
  exact if ha : A.Valid a then Classical.choose (h.total a ha) else empty

/-- The recursor's value is in the graph. -/
theorem Sound.eval (a : Call V k) (ha : A.Valid a) : A.Eval a (h.value a) := by
  unfold value
  rw [dif_pos ha]
  exact Classical.choose_spec (h.total a ha)

/-- **The ι law**: at a major decoded as constructor `j` with fields `fs`, the
recursor is the rule's right-hand side with the recursor itself as the induction
hypotheses. -/
theorem Sound.iota {a : Call V k} {j : Nat} {fs : List V} (ha : A.Valid a)
    (hc : A.ctor a j fs) : h.value a = A.step a.cls j fs h.value :=
  h.functional (h.eval a ha)
    (.intro h.value hc fun r hr xs hx => h.eval _ (h.child _ _ _ hc r hr xs hx))

/-- The recursor of class `c` as a two-regime set-theoretic function of the
indices and the major. -/
noncomputable def Sound.leaf (c : Fin k) : V :=
  lamTeleR ℓ (A.indices c) fun xs => lamR ℓ (A.major c xs) fun x => h.value ⟨c, xs, x⟩

/-- The recursor of class `c` inhabits its type: the two-regime dependent
function space over the indices and the major into the motive. -/
theorem Sound.leaf_mem (c : Fin k) :
    h.leaf c ∈ˢ piTeleR ℓ (A.indices c) fun xs => piR ℓ (A.major c xs) fun x =>
      A.result ⟨c, xs, x⟩ :=
  lamTeleR_mem ℓ _ fun _ hx => lamR_mem fun _ hm => h.mem (h.eval _ (.intro hx hm))

/-- Applying the recursor of class `c` to fitting indices and a major gives its
value (both regimes: at `ℓ ≠ 0` by `app_lamR_pos`, at `ℓ = 0` by proof irrelevance). -/
theorem Sound.apply {c : Fin k} {xs : List V} {x : V}
    (hx : FitsS (A.indices c) xs) (hm : x ∈ˢ A.major c xs) :
    appList (h.leaf c) (xs ++ [x]) = h.value ⟨c, xs, x⟩ := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have hval_mem : h.value ⟨c, xs, x⟩ ∈ˢ A.result ⟨c, xs, x⟩ :=
      h.mem (h.eval _ (.intro hx hm))
    have hpt : h.value ⟨c, xs, x⟩ = pt :=
      eq_pt_of_mem_univZero (h.target_zero rfl _ (.intro hx hm)) hval_mem
    have hleaf_pt : appList (h.leaf c) (xs ++ [x]) = pt :=
      appList_lamTeleR_zero_tail (A.indices c) (A.major c) (fun ys y => h.value ⟨c, ys, y⟩) x hx
    exact hleaf_pt.trans hpt.symm
  · unfold leaf
    rw [appList_append, appList_lamTeleR_pos hℓ _ _ hx, appList_cons, appList_nil,
      app_lamR_pos hℓ hm]

end Algebra

end Ix.Kernel.Model.Uniform
