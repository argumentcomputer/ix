module

public import IxCK.Kernel.Env.KeyTrie
public import IxCK.Kernel.Checker
public import IxCK.Kernel.Checker.SubstFast
public import IxCK.Kernel.Checker.Utf8Nat

@[expose] public section

/-!
# First-order structural equality, membership, and spec helpers

Provides zero-closure, single-scrutinee first-order twins for every
`DecidableEq`, `List.beq`, `List.contains`, `List.map`, `List.all`,
`List.foldr`, `PropWhen.bindZ`, `Canon.canonNameMap`, and `Role.spec`
operation reachable from the certified fast checker (`CoreFast`, `LevelFast`,
`Env/Indexed`, `NativeFast`, `EvidencePure`, `Indexed`, `TrieCheck`, and
`IxVM` wire validation).

Exact equivalences with the specification definitions are proved in
`IxCK/Kernel/Verify/EqFast.lean`.
-/

namespace Ix.Kernel

/-! ## First-order `Nat`, `Key`, and `Option` equalities & memberships -/

/-- First-order equality on `List Nat` (nested single-scrutinee `match`, zero `List.beq`). -/
def natListEqFO : List Nat → List Nat → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => Nat.beq x y && natListEqFO xs ys'

/-- First-order membership in `List Nat` (replaces `List.contains` without `BEq` closure). -/
def natListContainsFO : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, n => Nat.beq x n || natListContainsFO xs n

/-- First-order subset test `∀ x ∈ xs, x ∈ params`. -/
def natListSubsetFO (params : List Nat) : List Nat → Bool
  | [] => true
  | x :: xs => natListContainsFO params x && natListSubsetFO params xs

/-- First-order duplicate-free check (`= LevelParam.nodup`). -/
def natListNodupFO : List LevelParam → Bool
  | [] => true
  | n :: ns => !natListContainsFO ns n && natListNodupFO ns

/-- First-order equality on `List (Key md)`. -/
def keyListEqFO : List (Key md) → List (Key md) → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => keyEqFO x y && keyListEqFO xs ys'

/-- First-order membership in `List (Key md)` (replaces `List.contains` without `Key.decEq`). -/
def keyListContainsFO : List (Key md) → Key md → Bool
  | [], _ => false
  | x :: xs, k => keyEqFO x k || keyListContainsFO xs k

/-- First-order equality on `Option (Key md)`. -/
def optKeyEqFO : Option (Key md) → Option (Key md) → Bool
  | none, b =>
    match b with
    | none => true
    | some _ => false
  | some x, b =>
    match b with
    | none => false
    | some y => keyEqFO x y

/-- First-order `Bool` equality (avoids polymorphic `BEq.beq`). -/
@[inline] def boolEqFO (a b : Bool) : Bool :=
  match a with
  | true => b
  | false => !b

/-! ## First-order `Level` and `PropWhen` operations -/

/-- First-order structural equality on `Level` (nested single-scrutinee `match`, zero `DecidableEq`). -/
def levelEqFO : Level → Level → Bool
  | .zero, b =>
    match b with
    | .zero => true
    | .succ _ => false
    | .max _ _ => false
    | .imax _ _ => false
    | .param _ => false
  | .succ l₁, b =>
    match b with
    | .zero => false
    | .succ l₂ => levelEqFO l₁ l₂
    | .max _ _ => false
    | .imax _ _ => false
    | .param _ => false
  | .max a₁ b₁, b =>
    match b with
    | .zero => false
    | .succ _ => false
    | .max a₂ b₂ => levelEqFO a₁ a₂ && levelEqFO b₁ b₂
    | .imax _ _ => false
    | .param _ => false
  | .imax a₁ b₁, b =>
    match b with
    | .zero => false
    | .succ _ => false
    | .max _ _ => false
    | .imax a₂ b₂ => levelEqFO a₁ a₂ && levelEqFO b₁ b₂
    | .param _ => false
  | .param p₁, b =>
    match b with
    | .zero => false
    | .succ _ => false
    | .max _ _ => false
    | .imax _ _ => false
    | .param p₂ => Nat.beq p₁ p₂

/-- First-order structural equality on `List Level`. -/
def levelListEqFO : List Level → List Level → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => levelEqFO x y && levelListEqFO xs ys'

/-- First-order `Level.allParamsDefined`. -/
def levelAllParamsDefinedFO (params : List LevelParam) : Level → Bool
  | .zero => true
  | .succ l => levelAllParamsDefinedFO params l
  | .max l r => levelAllParamsDefinedFO params l && levelAllParamsDefinedFO params r
  | .imax l r => levelAllParamsDefinedFO params l && levelAllParamsDefinedFO params r
  | .param n => natListContainsFO params n

/-- First-order `us.all (Level.allParamsDefined params)`. -/
def levelListAllParamsDefinedFO (params : List LevelParam) : List Level → Bool
  | [] => true
  | u :: us => levelAllParamsDefinedFO params u && levelListAllParamsDefinedFO params us

/-- First-order `Level` literal checks (`= .zero` and `= .succ .zero`). -/
@[inline] def levelIsZeroLitFO : Level → Bool
  | .zero => true
  | .succ _ => false | .max _ _ => false | .imax _ _ => false | .param _ => false

@[inline] def levelIsOneLitFO : Level → Bool
  | .succ l => levelIsZeroLitFO l
  | .zero => false | .max _ _ => false | .imax _ _ => false | .param _ => false

/-- First-order `Level.subst.go` (nested single-scrutinee `match`, zero `Nat.decEq`). -/
def levelSubstGoFO : List LevelParam → List Level → LevelParam → Level
  | [], _, n => .param n
  | k :: ks, vs, n =>
    match vs with
    | [] => .param n
    | v :: vs' => ite (Nat.beq k n = true) v (levelSubstGoFO ks vs' n)

/-- First-order `Level.subst` (zero `Level.subst.go` 2-tuple matcher). -/
def levelSubstFO (ks : List LevelParam) (vs : List Level) : Level → Level
  | .zero => .zero
  | .succ l => .succ (levelSubstFO ks vs l)
  | .max l r => .max (levelSubstFO ks vs l) (levelSubstFO ks vs r)
  | .imax l r => .imax (levelSubstFO ks vs l) (levelSubstFO ks vs r)
  | .param n => levelSubstGoFO ks vs n

/-- Helper for `levelCombiningFO` when the left operand is non-`.zero` and non-`.succ`. -/
@[inline] def levelCombiningNonZeroFO (l r : Level) : Level :=
  match r with
  | .zero => l
  | .succ _ => .max l r
  | .max _ _ => .max l r
  | .imax _ _ => .max l r
  | .param _ => .max l r

/-- First-order `Level.combining` (nested single-scrutinee `match`, zero 2-tuple matcher). -/
def levelCombiningFO : Level → Level → Level
  | .zero, r => r
  | .succ l, r =>
    match r with
    | .zero => .succ l
    | .succ r' => .succ (levelCombiningFO l r')
    | .max _ _ => .max (.succ l) r
    | .imax _ _ => .max (.succ l) r
    | .param _ => .max (.succ l) r
  | .max a b, r => levelCombiningNonZeroFO (.max a b) r
  | .imax a b, r => levelCombiningNonZeroFO (.imax a b) r
  | .param p, r => levelCombiningNonZeroFO (.param p) r

/-- First-order `Level.simplify` (zero `Level.decEq`, zero 2-tuple matcher). -/
def levelSimplifyFO : Level → Level
  | .zero => .zero
  | .param n => .param n
  | .succ l => .succ (levelSimplifyFO l)
  | .max l r => levelCombiningFO (levelSimplifyFO l) (levelSimplifyFO r)
  | .imax l r =>
    let ls := levelSimplifyFO l
    let rs := levelSimplifyFO r
    if levelIsZeroLitFO ls || levelIsOneLitFO ls then rs
    else
      match rs with
      | .zero => .zero
      | .succ _ => levelCombiningFO ls rs
      | .max _ _ => .imax ls rs
      | .imax _ _ => .imax ls rs
      | .param _ => .imax ls rs

/-- First-order `Level.isZero` (zero `Level.decEq`). -/
@[inline] def levelIsZeroFO (l : Level) : Bool :=
  levelIsZeroLitFO (levelSimplifyFO l)

/-- First-order `vs.map (Level.subst ks us)`. -/
def levelSubstListFO (ks : List LevelParam) (us : List Level) : List Level → List Level
  | [] => []
  | v :: vs => levelSubstFO ks us v :: levelSubstListFO ks us vs

/-- First-order `ps.map (fun p => Level.subst lps us (.param p))`. -/
def levelSubstParamsFO (lps : List LevelParam) (us : List Level) :
    List LevelParam → List Level
  | [] => []
  | p :: ps => levelSubstGoFO lps us p :: levelSubstParamsFO lps us ps

/-- First-order `PropWhen.isProp` (`= pw == .ifAllZero []`, zero `PropWhen.decEq`). -/
@[inline] def pwIsPropFO (pw : PropWhen) : Bool :=
  match pw.toList? with
  | none => false
  | some ps =>
    match ps with
    | [] => true
    | _ :: _ => false

/-- First-order equality on `PropWhen` via its canonical `toList?` projection. -/
def pwEqFO (a b : PropWhen) : Bool :=
  match a.toList? with
  | none =>
    match b.toList? with
    | none => true
    | some _ => false
  | some ps =>
    match b.toList? with
    | none => false
    | some qs => natListEqFO ps qs

/-- First-order `PropWhen.paramsDefined`. -/
def pwParamsDefinedFO (params : List LevelParam) (pw : PropWhen) : Bool :=
  match pw.toList? with
  | none => true
  | some ps => natListSubsetFO params ps

/-- First-order fold of `PropWhen.inter` for `Level.substPW` (zero `bindZ` closure). -/
def substPWListFO (ks : List LevelParam) (vs : List Level) : List LevelParam → PropWhen
  | [] => .ifAllZero []
  | p :: ps => (Level.zeronessOf (levelSubstGoFO ks vs p)).inter (substPWListFO ks vs ps)

/-- First-order `Level.substPW`. -/
def substPWFO (ks : List LevelParam) (vs : List Level) (pw : PropWhen) : PropWhen :=
  match pw.toList? with
  | none => .never
  | some ps => substPWListFO ks vs ps

/-- First-order `capsNeverZero`. -/
@[inline] def capsNeverZeroFO (lps : List LevelParam) (us : List Level) (caps : IndCaps md) : Bool :=
  (substPWFO lps us caps.sortZ).isNever

/-- First-order equality on `IndCaps md` (zero `IndCaps.decEq`). -/
def indCapsEqFO (a b : IndCaps md) : Bool :=
  boolEqFO a.eta b.eta &&
  optKeyEqFO a.etaCtor b.etaCtor &&
  Nat.beq a.etaParams b.etaParams &&
  Nat.beq a.etaFields b.etaFields &&
  boolEqFO a.unitlike b.unitlike &&
  Nat.beq a.unitParams b.unitParams &&
  boolEqFO a.ruleK b.ruleK &&
  pwEqFO a.sortZ b.sortZ &&
  keyListEqFO a.all b.all &&
  Nat.beq a.nparams b.nparams &&
  keyListEqFO a.ctors b.ctors

/-! ## First-order `Literal`, `BinderMeta`, `LetMeta`, and `Expr` operations -/

/-- First-order equality on `Literal` (nested single-scrutinee `match`, zero `DecidableEq`). -/
def litEqFO (a b : Literal) : Bool :=
  match a with
  | .natVal n₁ =>
    match b with
    | .natVal n₂ => Nat.beq n₁ n₂
    | .strVal _ => false
  | .strVal s₁ =>
    match b with
    | .natVal _ => false
    | .strVal s₂ => stringEqFO s₁ s₂

/-- First-order equality on `BinderMeta` (`display` is a subsingleton). -/
@[inline] def binderMetaEqFO (a b : BinderMeta) : Bool :=
  pwEqFO a.pw b.pw

/-- First-order equality on `LetMeta` (`display` is a subsingleton). -/
@[inline] def letMetaEqFO (a b : LetMeta) : Bool :=
  boolEqFO a.nonDep b.nonDep

/-- First-order structural equality on `Expr md` (nested single-scrutinee `match`
over all 10 constructors, zero `Expr.decEq`, zero `List.beq`, zero closures). -/
def exprEqFO : Expr md → Expr md → Bool
  | .bvar i₁, b =>
    match b with
    | .bvar i₂ => Nat.beq i₁ i₂
    | .fvar _ _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ _ => false
    | .forallE _ _ _ => false
    | .letE _ _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .fvar i₁ t₁, b =>
    match b with
    | .bvar _ => false
    | .fvar i₂ t₂ => Nat.beq i₁ i₂ && exprEqFO t₁ t₂
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ _ => false
    | .forallE _ _ _ => false
    | .letE _ _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .sort u₁, b =>
    match b with
    | .bvar _ => false
    | .fvar _ _ => false
    | .sort u₂ => levelEqFO u₁ u₂
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ _ => false
    | .forallE _ _ _ => false
    | .letE _ _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .const n₁ us₁, b =>
    match b with
    | .bvar _ => false
    | .fvar _ _ => false
    | .sort _ => false
    | .const n₂ us₂ => keyEqFO n₁ n₂ && levelListEqFO us₁ us₂
    | .app _ _ => false
    | .lam _ _ _ => false
    | .forallE _ _ _ => false
    | .letE _ _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .app f₁ a₁, b =>
    match b with
    | .bvar _ => false
    | .fvar _ _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app f₂ a₂ => exprEqFO a₁ a₂ && exprEqFO f₁ f₂
    | .lam _ _ _ => false
    | .forallE _ _ _ => false
    | .letE _ _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .lam t₁ b₁ m₁, b =>
    match b with
    | .bvar _ => false
    | .fvar _ _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam t₂ b₂ m₂ => binderMetaEqFO m₁ m₂ && exprEqFO t₁ t₂ && exprEqFO b₁ b₂
    | .forallE _ _ _ => false
    | .letE _ _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .forallE t₁ b₁ m₁, b =>
    match b with
    | .bvar _ => false
    | .fvar _ _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ _ => false
    | .forallE t₂ b₂ m₂ => binderMetaEqFO m₁ m₂ && exprEqFO t₁ t₂ && exprEqFO b₁ b₂
    | .letE _ _ _ _ => false
    | .lit _ => false
    | .proj _ _ _ => false
  | .letE t₁ v₁ b₁ l₁, b =>
    match b with
    | .bvar _ => false
    | .fvar _ _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ _ => false
    | .forallE _ _ _ => false
    | .letE t₂ v₂ b₂ l₂ =>
      letMetaEqFO l₁ l₂ && exprEqFO t₁ t₂ && exprEqFO v₁ v₂ && exprEqFO b₁ b₂
    | .lit _ => false
    | .proj _ _ _ => false
  | .lit l₁, b =>
    match b with
    | .bvar _ => false
    | .fvar _ _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ _ => false
    | .forallE _ _ _ => false
    | .letE _ _ _ _ => false
    | .lit l₂ => litEqFO l₁ l₂
    | .proj _ _ _ => false
  | .proj s₁ i₁ e₁, b =>
    match b with
    | .bvar _ => false
    | .fvar _ _ => false
    | .sort _ => false
    | .const _ _ => false
    | .app _ _ => false
    | .lam _ _ _ => false
    | .forallE _ _ _ => false
    | .letE _ _ _ _ => false
    | .lit _ => false
    | .proj s₂ i₂ e₂ => Nat.beq i₁ i₂ && keyEqFO s₁ s₂ && exprEqFO e₁ e₂

private theorem levelEqFO_eq_beq_ef : ∀ (a b : Level), levelEqFO a b = (a == b)
  | .zero, b => by cases b <;> rfl
  | .succ l₁, b => by
    cases b with
    | succ l₂ =>
      simp only [levelEqFO, levelEqFO_eq_beq_ef l₁ l₂]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Level.succ.injEq]
    | zero | max _ _ | imax _ _ | param _ => rfl
  | .max a₁ b₁, b => by
    cases b with
    | max a₂ b₂ =>
      simp only [levelEqFO, levelEqFO_eq_beq_ef a₁ a₂, levelEqFO_eq_beq_ef b₁ b₂]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Level.max.injEq]
    | zero | succ _ | imax _ _ | param _ => rfl
  | .imax a₁ b₁, b => by
    cases b with
    | imax a₂ b₂ =>
      simp only [levelEqFO, levelEqFO_eq_beq_ef a₁ a₂, levelEqFO_eq_beq_ef b₁ b₂]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Level.imax.injEq]
    | zero | succ _ | max _ _ | param _ => rfl
  | .param p₁, b => by
    cases b with
    | param p₂ =>
      simp only [levelEqFO]; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Level.param.injEq]
      exact ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl _⟩
    | zero | succ _ | max _ _ | imax _ _ => rfl

private theorem levelListEqFO_eq_beq_ef : ∀ (xs ys : List Level), levelListEqFO xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [levelListEqFO, levelEqFO_eq_beq_ef x y, levelListEqFO_eq_beq_ef xs ys]
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq]

private theorem natListEqFO_eq_beq_ef : ∀ (xs ys : List Nat), natListEqFO xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [natListEqFO, natListEqFO_eq_beq_ef xs ys]
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨Nat.eq_of_beq_eq_true h1, h2⟩,
           fun ⟨h1, h2⟩ => ⟨by subst h1; exact Nat.beq_refl _, h2⟩⟩

private theorem pwEqFO_eq_beq_ef (a b : PropWhen) : pwEqFO a b = (a == b) := by
  unfold pwEqFO
  cases a with
  | never =>
    cases b with
    | never => simp [PropWhen.toList?_never]
    | ifAllZero ys =>
      simp only [PropWhen.toList?_never, PropWhen.toList?_ifAllZero]
      exact (beq_false_of_ne (Ne.symm (PropWhen.ifAllZero_ne_never ys))).symm
  | ifAllZero xs =>
    cases b with
    | never =>
      simp only [PropWhen.toList?_never, PropWhen.toList?_ifAllZero]
      exact (beq_false_of_ne (PropWhen.ifAllZero_ne_never xs)).symm
    | ifAllZero ys =>
      simp only [PropWhen.toList?_ifAllZero, natListEqFO_eq_beq_ef]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
      constructor
      · intro h
        exact PropWhen.eq_of_toList (PropWhen.ifAllZero_ne_never xs) (PropWhen.ifAllZero_ne_never ys)
          (by simpa [PropWhen.toList_ifAllZero] using h)
      · intro h
        have := congrArg PropWhen.toList? h
        simpa [PropWhen.toList?_ifAllZero] using this

private theorem litEqFO_eq_beq_ef (a b : Literal) : litEqFO a b = (a == b) := by
  cases a with
  | natVal n₁ =>
    cases b with
    | natVal n₂ =>
      simp only [litEqFO]; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Literal.natVal.injEq]
      exact ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl _⟩
    | strVal _ => rfl
  | strVal s₁ =>
    cases b with
    | natVal _ => rfl
    | strVal s₂ =>
      have hs := congrFun (congrFun stringEqFO_eq_fast s₁) s₂
      unfold stringEqFOFast at hs
      simp only [litEqFO, hs]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Literal.strVal.injEq]

private theorem binderMetaEqFO_eq_beq_ef (a b : BinderMeta) : binderMetaEqFO a b = (a == b) := by
  cases a with | mk pa da =>
  cases b with | mk pb db =>
  simp only [binderMetaEqFO, pwEqFO_eq_beq_ef]
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, BinderMeta.mk.injEq]
  exact ⟨fun h => ⟨h, Subsingleton.elim da db⟩, fun h => h.1⟩

private theorem letMetaEqFO_eq_beq_ef (a b : LetMeta) : letMetaEqFO a b = (a == b) := by
  cases a with | mk na da =>
  cases b with | mk nb db =>
  cases na <;> cases nb <;>
    (simp only [letMetaEqFO, boolEqFO]; rw [Bool.eq_iff_iff];
     simp [LetMeta.mk.injEq, Subsingleton.elim da db])

private theorem exprEqFO_eq_beq_aux : ∀ {md : Mode} (a b : Expr md), exprEqFO a b = (a == b)
  | _, .bvar i₁, b => by
    cases b with
    | bvar i₂ =>
      simp only [exprEqFO]; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Expr.bvar.injEq]
      exact ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl _⟩
    | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .fvar i₁ t₁, b => by
    cases b with
    | fvar i₂ t₂ =>
      simp only [exprEqFO, exprEqFO_eq_beq_aux t₁ t₂]; rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Expr.fvar.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨Nat.eq_of_beq_eq_true h1, h2⟩,
             fun ⟨h1, h2⟩ => ⟨by subst h1; exact Nat.beq_refl _, h2⟩⟩
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .sort u₁, b => by
    cases b with
    | sort u₂ =>
      simp only [exprEqFO, levelEqFO_eq_beq_ef]; rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, Expr.sort.injEq]
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .const n₁ us₁, b => by
    cases b with
    | const n₂ us₂ =>
      have hk := congrFun (congrFun (congrFun keyEqFO_eq_fast _) n₁) n₂
      unfold keyEqFOFast at hk
      simp only [exprEqFO, hk, levelListEqFO_eq_beq_ef]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Expr.const.injEq]
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .app f₁ a₁, b => by
    cases b with
    | app f₂ a₂ =>
      simp only [exprEqFO, exprEqFO_eq_beq_aux f₁ f₂, exprEqFO_eq_beq_aux a₁ a₂]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Expr.app.injEq]
      exact ⟨fun ⟨h2, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .lam t₁ b₁ m₁, b => by
    cases b with
    | lam t₂ b₂ m₂ =>
      simp only [exprEqFO, binderMetaEqFO_eq_beq_ef, exprEqFO_eq_beq_aux t₁ t₂, exprEqFO_eq_beq_aux b₁ b₂]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Expr.lam.injEq]
      exact ⟨fun ⟨⟨hm, ht⟩, hb⟩ => ⟨ht, hb, hm⟩, fun ⟨ht, hb, hm⟩ => ⟨⟨hm, ht⟩, hb⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .forallE t₁ b₁ m₁, b => by
    cases b with
    | forallE t₂ b₂ m₂ =>
      simp only [exprEqFO, binderMetaEqFO_eq_beq_ef, exprEqFO_eq_beq_aux t₁ t₂, exprEqFO_eq_beq_aux b₁ b₂]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Expr.forallE.injEq]
      exact ⟨fun ⟨⟨hm, ht⟩, hb⟩ => ⟨ht, hb, hm⟩, fun ⟨ht, hb, hm⟩ => ⟨⟨hm, ht⟩, hb⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .letE t₁ v₁ b₁ l₁, b => by
    cases b with
    | letE t₂ v₂ b₂ l₂ =>
      simp only [exprEqFO, letMetaEqFO_eq_beq_ef, exprEqFO_eq_beq_aux t₁ t₂,
        exprEqFO_eq_beq_aux v₁ v₂, exprEqFO_eq_beq_aux b₁ b₂]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Expr.letE.injEq]
      exact ⟨fun ⟨⟨⟨hl, ht⟩, hv⟩, hb⟩ => ⟨ht, hv, hb, hl⟩, fun ⟨ht, hv, hb, hl⟩ => ⟨⟨⟨hl, ht⟩, hv⟩, hb⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .lit l₁, b => by
    cases b with
    | lit l₂ =>
      simp only [exprEqFO, litEqFO_eq_beq_ef]; rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, Expr.lit.injEq]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | proj _ _ _ => rfl
  | _, .proj s₁ i₁ e₁, b => by
    cases b with
    | proj s₂ i₂ e₂ =>
      have hk := congrFun (congrFun (congrFun keyEqFO_eq_fast _) s₁) s₂
      unfold keyEqFOFast at hk
      simp only [exprEqFO, hk, exprEqFO_eq_beq_aux e₁ e₂]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Expr.proj.injEq]
      exact ⟨fun ⟨⟨hi, hs⟩, he⟩ => ⟨hs, Nat.eq_of_beq_eq_true hi, he⟩,
             fun ⟨hs, hi, he⟩ => ⟨⟨by subst hi; exact Nat.beq_refl _, hs⟩, he⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ => rfl

@[inline] def exprEqFOFast {md : Mode} (a b : Expr md) : Bool := a == b

@[csimp] theorem exprEqFO_eq_fast : @exprEqFO = @exprEqFOFast := by
  funext md a b
  exact exprEqFO_eq_beq_aux a b

/-- First-order equality on `List (Expr md)`. -/
def exprListEqFO : List (Expr md) → List (Expr md) → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => exprEqFO x y && exprListEqFO xs ys'

/-- First-order membership in `List (Expr md)`. -/
def exprListContainsFO : List (Expr md) → Expr md → Bool
  | [], _ => false
  | x :: xs, e => exprEqFO x e || exprListContainsFO xs e

/-- First-order equality on `(Nat × Expr md)` fvar leaves. -/
@[inline] def fvarLeafEqFO (a b : Nat × Expr md) : Bool :=
  Nat.beq a.1 b.1 && exprEqFO a.2 b.2

/-- First-order membership in `List (Nat × Expr md)`. -/
def fvarLeafContainsFO : List (Nat × Expr md) → (Nat × Expr md) → Bool
  | [], _ => false
  | x :: xs, l => fvarLeafEqFO x l || fvarLeafContainsFO xs l

/-- First-order `xs.all (fun l => ys.contains l)` without `Prod`/`Expr` `BEq` closures. -/
def fvarLeavesSubsetFO : List (Nat × Expr md) → List (Nat × Expr md) → Bool
  | [], _ => true
  | l :: rest, ys => fvarLeafContainsFO ys l && fvarLeavesSubsetFO rest ys

/-- First-order `Expr.quickPair` (nested single-scrutinee `match`, zero 2-tuple matcher). -/
def exprQuickPairFO (a b : Expr md) : Bool :=
  match a with
  | .sort _ =>
    match b with
    | .sort _ => true
    | .bvar _ => false | .fvar _ _ => false | .const _ _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .lit _ =>
    match b with
    | .lit _ => true
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
    | .letE _ _ _ _ => false | .proj _ _ _ => false
  | .forallE _ _ _ =>
    match b with
    | .forallE _ _ _ => true
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .lam _ _ _ =>
    match b with
    | .lam _ _ _ => true
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .bvar _ => false | .fvar _ _ => false | .const _ _ => false | .app _ _ => false
  | .letE _ _ _ _ => false | .proj _ _ _ => false

/-- First-order `Expr.isBoolTrue` (zero `Key.decEq`). -/
def exprIsBoolTrueFO : Expr md → Bool
  | .const c us =>
    match us with
    | [] => keyEqFO c boolTrueName
    | _ :: _ => false
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- First-order `rawNatLit?` (zero `Key.decEq`). -/
def rawNatLit?FO : Expr md → Option Nat
  | .lit l =>
    match l with
    | .natVal n => some n
    | .strVal _ => none
  | .const c us =>
    match us with
    | [] => if keyEqFO c natZeroName then some 0 else none
    | _ :: _ => none
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .proj _ _ _ => none

/-- First-order `Expr.mentionsConst` (explicit 10 constructors, zero `Key.decEq`). -/
def exprMentionsConstFO (T : Key md) : Expr md → Bool
  | .bvar _ => false
  | .sort _ => false
  | .lit _ => false
  | .const n _ => keyEqFO n T
  | .fvar _ ty => exprMentionsConstFO T ty
  | .app f a => exprMentionsConstFO T f || exprMentionsConstFO T a
  | .lam ty b _ => exprMentionsConstFO T ty || exprMentionsConstFO T b
  | .forallE ty b _ => exprMentionsConstFO T ty || exprMentionsConstFO T b
  | .letE ty v b _ =>
    exprMentionsConstFO T ty || exprMentionsConstFO T v || exprMentionsConstFO T b
  | .proj s _ e => keyEqFO s T || exprMentionsConstFO T e

/-- Check whether `params` equals the contiguous range `[i, i+1, ..., i+k-1]`,
returning `some (i + k)`. -/
def levelParamsRangeFrom (i : Nat) : List LevelParam → Option Nat
  | [] => some i
  | p :: ps => if Nat.beq p i then levelParamsRangeFrom (i + 1) ps else none

/-- O(|params|) contiguous-range classifier for declaration level-parameter lists:
returns `some n` iff `params` is `[0, ..., n - 1]` or `[n - 1, 0, ..., n - 2]`
(covering 100% of Lean/Ixon declarations including large eliminators), certifying
`∀ p, p ∈ params ↔ p < n`. -/
@[inline] def levelParamsRangeLen (params : List LevelParam) : Option Nat :=
  match params with
  | [] => some 0
  | p :: ps =>
    if Nat.beq p 0 then levelParamsRangeFrom 1 ps
    else
      match levelParamsRangeFrom 0 ps with
      | some m => if Nat.beq p m then some (m + 1) else none
      | none => none

/-- Guarded first-order `Expr.allLevelParamsDefined` fallback for non-contiguous
`params` (O(1) subtree skip whenever `exprMaxLevelParamFO e = 0`, zero
`List.all` / `List.contains`). -/
def exprAllLevelParamsDefinedGoFO (params : List LevelParam) (e : Expr md) : Bool :=
  if Nat.beq (exprMaxLevelParamFO e) 0 then true
  else
    match e with
    | .bvar _ => true
    | .fvar _ t => exprAllLevelParamsDefinedGoFO params t
    | .sort u => levelAllParamsDefinedFO params u
    | .const _ us => levelListAllParamsDefinedFO params us
    | .app f a => exprAllLevelParamsDefinedGoFO params f && exprAllLevelParamsDefinedGoFO params a
    | .lam t b m =>
      exprAllLevelParamsDefinedGoFO params t && exprAllLevelParamsDefinedGoFO params b &&
      pwParamsDefinedFO params m.pw
    | .forallE t b m =>
      exprAllLevelParamsDefinedGoFO params t && exprAllLevelParamsDefinedGoFO params b &&
      pwParamsDefinedFO params m.pw
    | .letE t v b _ =>
      exprAllLevelParamsDefinedGoFO params t && exprAllLevelParamsDefinedGoFO params v &&
      exprAllLevelParamsDefinedGoFO params b
    | .lit _ => true
    | .proj _ _ sub => exprAllLevelParamsDefinedGoFO params sub

/-- First-order `Expr.allLevelParamsDefined` backed by 1-argument pointer-memoized
`exprMaxLevelParamFO`: O(1) comparison `m ≤ n` whenever `params` is a contiguous
range `[0..n-1]` (or large-eliminator `[n-1, 0..n-2]`), with exact fallback to
`exprAllLevelParamsDefinedGoFO` for arbitrary non-contiguous `params`. -/
@[inline] def exprAllLevelParamsDefinedFO (params : List LevelParam) (e : Expr md) : Bool :=
  let m := exprMaxLevelParamFO e
  if Nat.beq m 0 then true
  else
    match levelParamsRangeLen params with
    | some n => Nat.ble m n
    | none => exprAllLevelParamsDefinedGoFO params e

/-- Guarded first-order `Expr.instantiateLevelParams` (O(1) subtree skip whenever
`exprMaxLevelParamFO e = 0`, zero `List.map` / `PropWhen.bindZ` closures). -/
def exprInstLevelParamsGoFO (ks : List LevelParam) (us : List Level) (e : Expr md) : Expr md :=
  if Nat.beq (exprMaxLevelParamFO e) 0 then e
  else
    match e with
    | .bvar i => .bvar i
    | .fvar idx ty => .fvar idx (exprInstLevelParamsGoFO ks us ty)
    | .sort u => .sort (levelSubstFO ks us u)
    | .const n vs => .const n (levelSubstListFO ks us vs)
    | .app f a => .app (exprInstLevelParamsGoFO ks us f) (exprInstLevelParamsGoFO ks us a)
    | .lam ty body m =>
      .lam (exprInstLevelParamsGoFO ks us ty) (exprInstLevelParamsGoFO ks us body)
        { m with pw := substPWFO ks us m.pw }
    | .forallE ty body m =>
      .forallE (exprInstLevelParamsGoFO ks us ty) (exprInstLevelParamsGoFO ks us body)
        { m with pw := substPWFO ks us m.pw }
    | .letE ty val body lmeta =>
      .letE (exprInstLevelParamsGoFO ks us ty) (exprInstLevelParamsGoFO ks us val)
        (exprInstLevelParamsGoFO ks us body) lmeta
    | .lit l => .lit l
    | .proj s i sub => .proj s i (exprInstLevelParamsGoFO ks us sub)

/-- First-order `Expr.instantiateLevelParams` (O(1) short-circuit on `ks = []`
or `exprMaxLevelParamFO e = 0`). -/
@[inline] def exprInstLevelParamsFO (ks : List LevelParam) (us : List Level)
    (e : Expr md) : Expr md :=
  match ks with
  | [] => e
  | _ :: _ =>
    if Nat.beq (exprMaxLevelParamFO e) 0 then e
    else exprInstLevelParamsGoFO ks us e

/-- First-order `Expr.erasePwEq` (nested single-scrutinee `match`, zero `DecidableEq`). -/
def exprErasePwEqFO : Expr md → Expr md → Bool
  | .bvar i₁, b =>
    match b with
    | .bvar i₂ => Nat.beq i₁ i₂
    | .fvar _ _ => false | .sort _ => false | .const _ _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .fvar i₁ t₁, b =>
    match b with
    | .fvar i₂ t₂ => Nat.beq i₁ i₂ && exprErasePwEqFO t₁ t₂
    | .bvar _ => false | .sort _ => false | .const _ _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .sort u₁, b =>
    match b with
    | .sort u₂ => levelEqFO u₁ u₂
    | .bvar _ => false | .fvar _ _ => false | .const _ _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .const n₁ us₁, b =>
    match b with
    | .const n₂ us₂ => keyEqFO n₁ n₂ && levelListEqFO us₁ us₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .app f₁ a₁, b =>
    match b with
    | .app f₂ a₂ => exprErasePwEqFO f₁ f₂ && exprErasePwEqFO a₁ a₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .lam t₁ b₁ _, b =>
    match b with
    | .lam t₂ b₂ _ => exprErasePwEqFO t₁ t₂ && exprErasePwEqFO b₁ b₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .forallE t₁ b₁ _, b =>
    match b with
    | .forallE t₂ b₂ _ => exprErasePwEqFO t₁ t₂ && exprErasePwEqFO b₁ b₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .letE t₁ v₁ b₁ l₁, b =>
    match b with
    | .letE t₂ v₂ b₂ l₂ =>
      exprErasePwEqFO t₁ t₂ && exprErasePwEqFO v₁ v₂ &&
        exprErasePwEqFO b₁ b₂ && letMetaEqFO l₁ l₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .lit l₁, b =>
    match b with
    | .lit l₂ => litEqFO l₁ l₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
    | .letE _ _ _ _ => false | .proj _ _ _ => false
  | .proj s₁ i₁ e₁, b =>
    match b with
    | .proj s₂ i₂ e₂ => keyEqFO s₁ s₂ && Nat.beq i₁ i₂ && exprErasePwEqFO e₁ e₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
    | .letE _ _ _ _ => false | .lit _ => false

/-- First-order `Expr.stripLams` (zero `Option.map` closure). -/
def stripLamsFO : Nat → Expr md → Option (List (Expr md × BinderMeta) × Expr md)
  | 0, e => some ([], e)
  | k + 1, e =>
    match e with
    | .lam ty b m =>
      match stripLamsFO k b with
      | some p => some ((ty, m) :: p.1, p.2)
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `Expr.stripPis` (zero `Option.map` closure). -/
def stripPisFO : Nat → Expr md → Option (List (Expr md × BinderMeta) × Expr md)
  | 0, e => some ([], e)
  | k + 1, e =>
    match e with
    | .forallE ty b m =>
      match stripPisFO k b with
      | some p => some ((ty, m) :: p.1, p.2)
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `Expr.instPisAt` (zero `Option.map` closure, guarded `instantiate1FO`). -/
def instPisAtFO : List (Expr md) → Expr md → Option (List (Expr md) × Expr md)
  | [], e => some ([], e)
  | a :: as, e =>
    match e with
    | .forallE dom body _ =>
      match instPisAtFO as (instantiate1FO body a 0) with
      | some p => some (dom :: p.1, p.2)
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `Expr.instLamsAt` (zero `Option.map` closure, guarded `instantiate1FO`). -/
def instLamsAtFO : List (Expr md) → Expr md → Option (List (Expr md) × Expr md)
  | [], e => some ([], e)
  | a :: as, e =>
    match e with
    | .lam dom body _ =>
      match instLamsAtFO as (instantiate1FO body a 0) with
      | some p => some (dom :: p.1, p.2)
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `Expr.piSortTeleLen?` (zero `Option.map` closure). -/
def piSortTeleLenFO : Expr md → Option Nat
  | .forallE _ body _ =>
    match piSortTeleLenFO body with
    | some n => some (n + 1)
    | none => none
  | .sort _ => some 0
  | .bvar _ => none | .fvar _ _ => none | .const _ _ => none | .app _ _ => none
  | .lam _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none | .proj _ _ _ => none

/-- First-order `ProjEntry.typeAt` using `exprInstLevelParamsFO`. -/
@[inline] def projEntryTypeAtFO (entry : ProjEntry md) (us : List Level)
    (targs : List (Expr md)) (pe : Expr md) : Expr md :=
  (exprInstLevelParamsFO entry.levelParams us entry.body).instantiateList (pe :: targs.reverse)

/-- Guarded `ProjEntry.typeAt` using structurally-recursive `instantiateListClosedFO`
(returns `none` only if `pe` or any `targs` entry has loose bound variables, avoiding
`Expr.instantiateList` / `WellFounded.fix` in the compiled fast kernel). -/
@[inline] def projEntryTypeAtClosedFO? (entry : ProjEntry md) (us : List Level)
    (targs : List (Expr md)) (pe : Expr md) : Option (Expr md) :=
  let subs := pe :: targs.reverse
  if allBVarClosedFO subs then
    some (instantiateListClosedFO (exprInstLevelParamsFO entry.levelParams us entry.body) subs 0)
  else none

/-- Reversed-spine twin of `projEntryTypeAtClosedFO?`: accepts `targsRev` directly
from 1-arg `collectAppSpineRev` with zero `List.reverse` allocation. -/
@[inline] def projEntryTypeAtClosedRevFO? (entry : ProjEntry md) (us : List Level)
    (targsRev : List (Expr md)) (pe : Expr md) : Option (Expr md) :=
  let subs := pe :: targsRev
  if allBVarClosedFO subs then
    some (instantiateListClosedFO (exprInstLevelParamsFO entry.levelParams us entry.body) subs 0)
  else none

/-- First-order `piResidual` (single-scrutinee `List` then `Expr`, guarded `instantiate1FO`). -/
def piResidualFO (e : Expr md) : List (Expr md) → Option (Expr md)
  | [] => some e
  | a :: as =>
    match e with
    | .forallE _ b _ => piResidualFO (instantiate1FO b a 0) as
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `recRuleK` (zero nested list pattern). -/
@[inline] def recRuleKFO : List (RecRule md) → Bool
  | [] => false
  | rl :: rest =>
    match rest with
    | [] => rl.k
    | _ :: _ => false

/-- First-order `rl.fire == .inert`. -/
@[inline] def recRuleFireIsInertFO : RecRuleFire md → Bool
  | .inert => true
  | .plain => false
  | .nested _ _ => false

/-- First-order `pins.map (fun p => Expr.instSpine (args.take rP) (rP - 1) (p.instantiateLevelParams lps us))`. -/
def recFirePinsFO (lps : List LevelParam) (us : List Level)
    (prefixArgs : List (Expr md)) (top : Nat) : List (Expr md) → List (Expr md)
  | [] => []
  | p :: ps =>
    instSpineFO prefixArgs top (exprInstLevelParamsFO lps us p) ::
      recFirePinsFO lps us prefixArgs top ps

/-- First-order `recFireComparands` (zero `List.map` closures). -/
def recFireComparandsFO (rl : RecRule md) (lps : List LevelParam)
    (us : List Level) (cvjLps : List LevelParam) (args : List (Expr md))
    (rP : Nat) : List Level × List (Expr md) :=
  match rl.fire with
  | .nested lvls pins =>
    (levelSubstListFO lps us lvls, recFirePinsFO lps us (args.take rP) (rP - 1) pins)
  | .plain =>
    (levelSubstParamsFO lps us cvjLps, args.take rl.ctorParams)
  | .inert =>
    (levelSubstParamsFO lps us cvjLps, args.take rl.ctorParams)

/-- First-order `Expr.substConst0` (zero `Key.decEq` / `List.decEq`). -/
def exprSubstConst0FO (n : Key md) (r : Expr md) : Expr md → Expr md
  | .const c us =>
    match us with
    | [] => if keyEqFO c n then r else .const c []
    | u :: rest => .const c (u :: rest)
  | .app f a => .app (exprSubstConst0FO n r f) (exprSubstConst0FO n r a)
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty
  | .sort u => .sort u
  | .lam ty b mb => .lam ty b mb
  | .forallE ty b mb => .forallE ty b mb
  | .letE ty v b lmeta => .letE ty v b lmeta
  | .lit l => .lit l
  | .proj s i e => .proj s i e

/-- First-order `Expr.substConstAll` (zero `Key.decEq` / `List.decEq`). -/
def exprSubstConstAllFO (n : Key md) (r : Expr md) : Expr md → Expr md
  | .const c us =>
    match us with
    | [] => if keyEqFO c n then r else .const c []
    | u :: rest => .const c (u :: rest)
  | .app f a => .app (exprSubstConstAllFO n r f) (exprSubstConstAllFO n r a)
  | .lam ty b mb => .lam (exprSubstConstAllFO n r ty) (exprSubstConstAllFO n r b) mb
  | .forallE ty b mb => .forallE (exprSubstConstAllFO n r ty) (exprSubstConstAllFO n r b) mb
  | .letE ty v b lmeta =>
    .letE (exprSubstConstAllFO n r ty) (exprSubstConstAllFO n r v)
      (exprSubstConstAllFO n r b) lmeta
  | .proj s i e => .proj s i (exprSubstConstAllFO n r e)
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty
  | .sort u => .sort u
  | .lit l => .lit l

/-- First-order `List Char` fold for `strLitToConstructor` (zero `List.foldr` closure). -/
def strLitToConstructorListFO : List Char → Expr md
  | [] => .app (.const listNilName [.zero]) (.const charName [])
  | c :: rest =>
    .app (.app (.app (.const listConsName [.zero]) (.const charName []))
      (.app (.const charOfNatName []) (.lit (.natVal c.toNat))))
      (strLitToConstructorListFO rest)

/-- First-order `strLitToConstructor` decoded directly from UTF-8 bytes using pure `Nat`
arithmetic (zero `String.toList`, zero `Char`, zero `UInt32`, zero `Nat.pow`). -/
@[inline] def strLitToConstructorFO (s : String) : Expr md :=
  .app (.const stringOfListName []) (strLitToConstructorListNatFO s)

/-! ## First-order `RecFieldKind`, `Nat`/String literal guards, and `Eq` check -/

/-- Numeric tag of `RecFieldKind` (`0..4`). -/
@[inline] def recFieldKindTag : RecFieldKind → Nat
  | .ordinary => 0 | .recursive => 1 | .reflexive => 2 | .negative => 3 | .unsupported => 4

/-- First-order equality on `RecFieldKind` (zero `DecidableEq`). -/
@[inline] def recFieldKindEqFO (a b : RecFieldKind) : Bool :=
  Nat.beq (recFieldKindTag a) (recFieldKindTag b)

/-- First-order `ConstantVal` structural equality. -/
def constantValEqFO (a b : ConstantVal md) : Bool :=
  keyEqFO a.name b.name && natListEqFO a.levelParams b.levelParams && exprEqFO a.type b.type

/-- First-order `ConstantVal.matchesPin` (zero `Key.decEq`, `List.decEq`, `Expr.beq`). -/
def constantValMatchesPinFO (cv pin : ConstantVal md) : Bool :=
  keyEqFO cv.name pin.name && natListEqFO cv.levelParams pin.levelParams &&
    exprErasePwEqFO cv.type pin.type

/-- First-order equality on `ReducibilityHint` (nested single-scrutinee `match`). -/
def reducibilityHintEqFO (a b : ReducibilityHint) : Bool :=
  match a with
  | .opaque =>
    match b with
    | .opaque => true | .abbrev => false | .regular _ => false
  | .abbrev =>
    match b with
    | .opaque => false | .abbrev => true | .regular _ => false
  | .regular h₁ =>
    match b with
    | .opaque => false | .abbrev => false | .regular h₂ => Nat.beq h₁ h₂

/-- First-order `ReducibilityHint.lt` (nested single-scrutinee `match`, zero 2-tuple matcher). -/
def reducibilityHintLtFO (a b : ReducibilityHint) : Bool :=
  match a with
  | .opaque =>
    match b with
    | .opaque => false | .abbrev => true | .regular _ => true
  | .abbrev => false
  | .regular h₁ =>
    match b with
    | .opaque => false | .abbrev => true | .regular h₂ => Nat.blt h₁ h₂

/-- First-order equality on `RecRuleFire md` (nested single-scrutinee `match`). -/
def recRuleFireEqFO (a b : RecRuleFire md) : Bool :=
  match a with
  | .inert =>
    match b with
    | .inert => true | .plain => false | .nested _ _ => false
  | .plain =>
    match b with
    | .inert => false | .plain => true | .nested _ _ => false
  | .nested lvls₁ pins₁ =>
    match b with
    | .inert => false | .plain => false
    | .nested lvls₂ pins₂ => levelListEqFO lvls₁ lvls₂ && exprListEqFO pins₁ pins₂

/-- First-order equality on `RecRule md`. -/
def recRuleEqFO (a b : RecRule md) : Bool :=
  keyEqFO a.ctor b.ctor &&
  Nat.beq a.nfields b.nfields &&
  Nat.beq a.ctorParams b.ctorParams &&
  recRuleFireEqFO a.fire b.fire &&
  exprEqFO a.rhs b.rhs &&
  boolEqFO a.k b.k &&
  boolEqFO a.eta b.eta &&
  boolEqFO a.paramsBlind b.paramsBlind

/-- First-order equality on `List (RecRule md)`. -/
def recRuleListEqFO : List (RecRule md) → List (RecRule md) → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => recRuleEqFO x y && recRuleListEqFO xs ys'

/-- First-order equality on `ProjTable md` (zero `Array.decEq`). -/
def projTableEqFO (a b : ProjTable md) : Bool :=
  keyEqFO a.structName b.structName &&
  natListEqFO a.levelParams b.levelParams &&
  Nat.beq a.numParams b.numParams &&
  keyEqFO a.ctor b.ctor &&
  Nat.beq a.numFields b.numFields &&
  levelEqFO a.structSort b.structSort &&
  exprListEqFO a.bodies.toList b.bodies.toList &&
  levelListEqFO a.guards b.guards &&
  Nat.beq a.off b.off

/-- First-order structural equality on `ConstantInfo md` (nested single-scrutinee `match`,
zero `ConstantInfo.decEq`). -/
def constantInfoEqFO (a b : ConstantInfo md) : Bool :=
  match a with
  | .axiomInfo cv₁ =>
    match b with
    | .axiomInfo cv₂ => constantValEqFO cv₁ cv₂
    | .defnInfo _ _ _ => false | .thmInfo _ _ => false | .indInfo _ _ => false
    | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .defnInfo cv₁ v₁ h₁ =>
    match b with
    | .defnInfo cv₂ v₂ h₂ =>
      constantValEqFO cv₁ cv₂ && exprEqFO v₁ v₂ && reducibilityHintEqFO h₁ h₂
    | .axiomInfo _ => false | .thmInfo _ _ => false | .indInfo _ _ => false
    | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .thmInfo cv₁ v₁ =>
    match b with
    | .thmInfo cv₂ v₂ => constantValEqFO cv₁ cv₂ && exprEqFO v₁ v₂
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .indInfo _ _ => false
    | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .indInfo cv₁ caps₁ =>
    match b with
    | .indInfo cv₂ caps₂ => constantValEqFO cv₁ cv₂ && indCapsEqFO caps₁ caps₂
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .ctorInfo cv₁ nP₁ nF₁ =>
    match b with
    | .ctorInfo cv₂ nP₂ nF₂ =>
      constantValEqFO cv₁ cv₂ && Nat.beq nP₁ nP₂ && Nat.beq nF₁ nF₂
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .recInfo cv₁ mI₁ rP₁ rs₁ =>
    match b with
    | .recInfo cv₂ mI₂ rP₂ rs₂ =>
      constantValEqFO cv₁ cv₂ && Nat.beq mI₁ mI₂ && Nat.beq rP₁ rP₂ &&
        recRuleListEqFO rs₁ rs₂
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .indInfo _ _ => false | .ctorInfo _ _ _ => false | .projInfo _ => false
  | .projInfo tbl₁ =>
    match b with
    | .projInfo tbl₂ => projTableEqFO tbl₁ tbl₂
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .indInfo _ _ => false | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false

/-- First-order check `o == some ref` on `Option (ConstantInfo md)`. -/
@[inline] def optConstantInfoEqFO (o : Option (ConstantInfo md)) (ref : ConstantInfo md) : Bool :=
  match o with
  | none => false
  | some ci => constantInfoEqFO ci ref

/-- First-order check `o == some eqA` (zero `ConstantInfo.decEq`). -/
@[inline] def optIsEqAFO (o : Option (ConstantInfo md)) : Bool :=
  optConstantInfoEqFO o eqA

/-- First-order equality on `List (ConstantInfo md)`. -/
def constantInfoListEqFO : List (ConstantInfo md) → List (ConstantInfo md) → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => constantInfoEqFO x y && constantInfoListEqFO xs ys'

/-- First-order `indParamsOk` (zero `List.all` / `Option.map` closures). -/
def indParamsOkFO (nP : Nat) : List (ConstantInfo md) → Bool
  | [] => true
  | ci :: rest =>
    let ok :=
      match ci with
      | .indInfo cvT _ =>
        match piSortTeleLenFO cvT.type with
        | some n => Nat.ble nP n
        | none => true
      | .ctorInfo _ nPc _ => Nat.beq nPc nP
      | .axiomInfo _ => true | .defnInfo _ _ _ => true | .thmInfo _ _ => true
      | .recInfo _ _ _ _ => true | .projInfo _ => true
    ok && indParamsOkFO nP rest

/-- First-order `kind == .quotK` (explicit 6 constructors, zero `BasisKind.decEq`). -/
@[inline] def basisKindIsQuotFO : BasisKind → Bool
  | .quotK => true
  | .eqK => false | .natK => false | .punitK => false | .emptyK => false | .falseK => false

/-- First-order check that `e` is `.sort (.succ .zero)`. -/
def isSortOneFO : Expr md → Bool
  | .sort u => levelEqFO u (.succ .zero)
  | .bvar _ => false | .fvar _ _ => false | .const _ _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- First-order check that `e` is `.const k []`. -/
def isConstNilFO (k : Key md) : Expr md → Bool
  | .const c us =>
    match us with
    | [] => keyEqFO c k
    | _ :: _ => false
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- First-order `natIndOk`. -/
def natIndOkFO : Option (ConstantInfo md) → Bool
  | none => false
  | some ci =>
    match ci with
    | .indInfo cv _ => cv.levelParams.isEmpty && isSortOneFO cv.type
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false

/-- First-order `natZeroOk`. -/
def natZeroOkFO : Option (ConstantInfo md) → Bool
  | none => false
  | some ci =>
    match ci with
    | .ctorInfo cv _ _ => cv.levelParams.isEmpty && isConstNilFO natName cv.type
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false

/-- First-order `natSuccOk`. -/
def natSuccOkFO : Option (ConstantInfo md) → Bool
  | none => false
  | some ci =>
    match ci with
    | .ctorInfo cv _ _ =>
      cv.levelParams.isEmpty &&
      match cv.type with
      | .forallE dom body _ => isConstNilFO natName dom && isConstNilFO natName body
      | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
      | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
      | .lit _ => false | .proj _ _ _ => false
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false

/-- First-order `stringTyOk` / `charTyOk`. -/
def simpleTypeOneOkFO : Option (ConstantInfo md) → Bool
  | none => false
  | some ci =>
    let cv := ci.toConstantVal
    cv.levelParams.isEmpty && isSortOneFO cv.type

/-- First-order check that `e` is `.sort (.succ (.param p))`. -/
def isSortSuccParamFO (p : LevelParam) : Expr md → Bool
  | .sort u => levelEqFO u (.succ (.param p))
  | .bvar _ => false | .fvar _ _ => false | .const _ _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- First-order check that `e` is `.bvar idx`. -/
def isBVarIdxFO (idx : Nat) : Expr md → Bool
  | .bvar i => Nat.beq i idx
  | .fvar _ _ => false | .sort _ => false | .const _ _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- First-order check that `e` is `.app (.const listName [.param p]) (.bvar idx)`. -/
def isListParamBVarFO (p : LevelParam) (idx : Nat) : Expr md → Bool
  | .app fn arg =>
    isBVarIdxFO idx arg &&
    match fn with
    | .const l us => keyEqFO l listName && levelListEqFO us [.param p]
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- First-order `listTyOk`. -/
def listTyOkFO : Option (ConstantInfo md) → Bool
  | none => false
  | some ci =>
    match ci.toConstantVal.levelParams with
    | [] => false
    | p :: rest =>
      match rest with
      | [] =>
        match ci.toConstantVal.type with
        | .forallE dom body _ => isSortSuccParamFO p dom && isSortSuccParamFO p body
        | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
        | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
        | .lit _ => false | .proj _ _ _ => false
      | _ :: _ => false

/-- First-order `listNilTyOk`. -/
def listNilTyOkFO : Option (ConstantInfo md) → Bool
  | none => false
  | some ci =>
    match ci.toConstantVal.levelParams with
    | [] => false
    | p :: rest =>
      match rest with
      | [] =>
        match ci.toConstantVal.type with
        | .forallE dom body _ => isSortSuccParamFO p dom && isListParamBVarFO p 0 body
        | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
        | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
        | .lit _ => false | .proj _ _ _ => false
      | _ :: _ => false

/-- First-order `listConsTyOk`. -/
def listConsTyOkFO : Option (ConstantInfo md) → Bool
  | none => false
  | some ci =>
    match ci.toConstantVal.levelParams with
    | [] => false
    | p :: rest =>
      match rest with
      | [] =>
        match ci.toConstantVal.type with
        | .forallE d1 b1 _ =>
          isSortSuccParamFO p d1 &&
          match b1 with
          | .forallE d2 b2 _ =>
            isBVarIdxFO 0 d2 &&
            match b2 with
            | .forallE d3 b3 _ =>
              isListParamBVarFO p 1 d3 && isListParamBVarFO p 2 b3
            | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
            | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
            | .lit _ => false | .proj _ _ _ => false
          | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
          | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
          | .lit _ => false | .proj _ _ _ => false
        | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
        | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
        | .lit _ => false | .proj _ _ _ => false
      | _ :: _ => false

/-- First-order `charOfNatTyOk`. -/
def charOfNatTyOkFO : Option (ConstantInfo md) → Bool
  | none => false
  | some ci =>
    ci.toConstantVal.levelParams.isEmpty &&
    match ci.toConstantVal.type with
    | .forallE dom body _ => isConstNilFO natName dom && isConstNilFO charName body
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false

/-- First-order `stringOfListTyOk`. -/
def stringOfListTyOkFO : Option (ConstantInfo md) → Bool
  | none => false
  | some ci =>
    ci.toConstantVal.levelParams.isEmpty &&
    match ci.toConstantVal.type with
    | .forallE dom body _ =>
      isConstNilFO stringName body &&
      match dom with
      | .app fn arg =>
        isConstNilFO charName arg &&
        match fn with
        | .const l us => keyEqFO l listName && levelListEqFO us [.zero]
        | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
        | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
        | .lit _ => false | .proj _ _ _ => false
      | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
      | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
      | .lit _ => false | .proj _ _ _ => false
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false

/-! ## First-order `natOp` / `divMod` specifications (zero local closures / `Key.decEq`) -/

/-- First-order `natOpDeps`. -/
def natOpDepsFO (c : Key md) : List (Key md) :=
  if keyEqFO c natPredName then [natPredName]
  else if keyEqFO c natAddName then [natAddName]
  else if keyEqFO c natSubName then [natPredName, natSubName]
  else if keyEqFO c natMulName then [natAddName, natMulName]
  else if keyEqFO c natPowName then [natAddName, natMulName, natPowName]
  else if keyEqFO c natBeqName then [natBeqName]
  else if keyEqFO c natBleName then [natBleName]
  else if keyEqFO c natDivName then [natPredName, natSubName, natBleName, natDivName]
  else if keyEqFO c natModName then [natPredName, natSubName, natBleName, natModName]
  else if keyEqFO c natGcdName then [natBleName, natModName, natGcdName]
  else if keyEqFO c natLandName then
    [natAddName, natMulName, natBleName, natDivName, natModName, natLandName]
  else if keyEqFO c natLorName then
    [natAddName, natSubName, natMulName, natBleName, natDivName, natModName, natLorName]
  else if keyEqFO c natXorName then
    [natAddName, natMulName, natBleName, natDivName, natModName, natXorName]
  else if keyEqFO c natShiftLeftName then
    [natSubName, natMulName, natBleName, natShiftLeftName]
  else if keyEqFO c natShiftRightName then
    [natSubName, natBleName, natDivName, natShiftRightName]
  else []

/-- First-order `natOpResult`. -/
def natOpResultFO (c : Key md) (a b : Nat) : Option (Expr md) :=
  if keyEqFO c natPredName then some (.lit (.natVal (a - 1)))
  else if keyEqFO c natAddName then some (.lit (.natVal (a + b)))
  else if keyEqFO c natSubName then some (.lit (.natVal (a - b)))
  else if keyEqFO c natMulName then some (.lit (.natVal (a * b)))
  else if keyEqFO c natPowName then
    if b > 16777216 || (a > 2 && b > 1 && Nat.shiftRight a (16777216 / b) > 0) then none
    else some (.lit (.natVal (a ^ b)))
  else if keyEqFO c natDivName then some (.lit (.natVal (a / b)))
  else if keyEqFO c natModName then some (.lit (.natVal (a % b)))
  else if keyEqFO c natGcdName then some (.lit (.natVal (Nat.gcd a b)))
  else if keyEqFO c natLandName then some (.lit (.natVal (Nat.land a b)))
  else if keyEqFO c natLorName then some (.lit (.natVal (Nat.lor a b)))
  else if keyEqFO c natXorName then some (.lit (.natVal (Nat.xor a b)))
  else if keyEqFO c natShiftLeftName then
    if b > 16777216 then none else some (.lit (.natVal (Nat.shiftLeft a b)))
  else if keyEqFO c natShiftRightName then some (.lit (.natVal (Nat.shiftRight a b)))
  else if keyEqFO c natBeqName then
    some (.const (if Nat.beq a b then boolTrueName else boolFalseName) [])
  else if keyEqFO c natBleName then
    some (.const (if Nat.ble a b then boolTrueName else boolFalseName) [])
  else none

/-- Top-level unary constant application helper (avoids local closure in `natOpEquationsFO`). -/
@[inline] def mkApp1Const (n : Key md) (a : Expr md) : Expr md :=
  .app (.const n []) a

/-- Top-level binary constant application helper (avoids local closures in `natOpEquationsFO`/`divModCertStmtsFO`). -/
@[inline] def mkApp2Const (n : Key md) (a b : Expr md) : Expr md :=
  .app (.app (.const n []) a) b

/-- Top-level `Eq.{1} Bool a b` helper. -/
@[inline] def mkEqBoolFO (a b : Expr md) : Expr md :=
  .app (.app (.app (.const eqName [.succ .zero]) (.const boolName [])) a) b

/-- Top-level `Eq.{1} Nat a b` helper. -/
@[inline] def mkEqNatFO (a b : Expr md) : Expr md :=
  .app (.app (.app (.const eqName [.succ .zero]) (.const natName [])) a) b

/-- First-order `natOpEquations` (zero local closures, zero `Key.decEq`). -/
def natOpEquationsFO (d : Nat) (c : Key md) : List (Expr md × Expr md) :=
  let natTy : Expr md := .const natName []
  let x : Expr md := .fvar d natTy
  let y : Expr md := .fvar (d + 1) natTy
  let z : Expr md := .const natZeroName []
  let bT : Expr md := .const boolTrueName []
  let bF : Expr md := .const boolFalseName []
  if keyEqFO c natPredName then
    [(mkApp1Const c z, z), (mkApp1Const c (mkApp1Const natSuccName x), x)]
  else if keyEqFO c natAddName then
    [(mkApp2Const c x z, x),
     (mkApp2Const c x (mkApp1Const natSuccName y), mkApp1Const natSuccName (mkApp2Const c x y))]
  else if keyEqFO c natSubName then
    [(mkApp2Const c x z, x),
     (mkApp2Const c x (mkApp1Const natSuccName y), mkApp1Const natPredName (mkApp2Const c x y))]
  else if keyEqFO c natMulName then
    [(mkApp2Const c x z, z),
     (mkApp2Const c x (mkApp1Const natSuccName y), mkApp2Const natAddName (mkApp2Const c x y) x)]
  else if keyEqFO c natPowName then
    [(mkApp2Const c x z, mkApp1Const natSuccName z),
     (mkApp2Const c x (mkApp1Const natSuccName y), mkApp2Const natMulName (mkApp2Const c x y) x)]
  else if keyEqFO c natBeqName then
    [(mkApp2Const c z z, bT),
     (mkApp2Const c z (mkApp1Const natSuccName y), bF),
     (mkApp2Const c (mkApp1Const natSuccName x) z, bF),
     (mkApp2Const c (mkApp1Const natSuccName x) (mkApp1Const natSuccName y), mkApp2Const c x y)]
  else if keyEqFO c natBleName then
    [(mkApp2Const c z y, bT),
     (mkApp2Const c (mkApp1Const natSuccName x) z, bF),
     (mkApp2Const c (mkApp1Const natSuccName x) (mkApp1Const natSuccName y), mkApp2Const c x y)]
  else []

/-- First-order `divModCertStmts` (zero local closures, zero `Key.decEq`). -/
def divModCertStmtsFO (c : Key md) : List (List (Expr md) × Expr md) :=
  let natTy : Expr md := .const natName []
  let x : Expr md := .fvar 0 natTy
  let y : Expr md := .fvar 1 natTy
  let z : Expr md := .const natZeroName []
  let one : Expr md := .app (.const natSuccName []) z
  let two : Expr md := .app (.const natSuccName []) one
  let bT : Expr md := .const boolTrueName []
  let bF : Expr md := .const boolFalseName []
  if keyEqFO c natGcdName then
    [([mkEqBoolFO (mkApp2Const natBleName one x) bT],
      mkEqNatFO (mkApp2Const c x y) (mkApp2Const c (mkApp2Const natModName y x) x)),
     ([mkEqBoolFO (mkApp2Const natBleName one x) bF],
      mkEqNatFO (mkApp2Const c x y) y)]
  else if keyEqFO c natShiftLeftName then
    [([mkEqBoolFO (mkApp2Const natBleName one y) bT],
      mkEqNatFO (mkApp2Const c x y)
        (mkApp2Const c (mkApp2Const natMulName two x) (mkApp2Const natSubName y one))),
     ([mkEqBoolFO (mkApp2Const natBleName one y) bF],
      mkEqNatFO (mkApp2Const c x y) x)]
  else if keyEqFO c natShiftRightName then
    [([mkEqBoolFO (mkApp2Const natBleName one y) bT],
      mkEqNatFO (mkApp2Const c x y)
        (mkApp2Const natDivName (mkApp2Const c x (mkApp2Const natSubName y one)) two)),
     ([mkEqBoolFO (mkApp2Const natBleName one y) bF],
      mkEqNatFO (mkApp2Const c x y) x)]
  else if keyEqFO c natLandName then
    [([mkEqBoolFO (mkApp2Const natBleName one x) bT],
      mkEqNatFO (mkApp2Const c x y)
        (mkApp2Const natAddName
          (mkApp2Const natMulName two
            (mkApp2Const c (mkApp2Const natDivName x two) (mkApp2Const natDivName y two)))
          (mkApp2Const natMulName
            (mkApp2Const natModName x two) (mkApp2Const natModName y two)))),
     ([mkEqBoolFO (mkApp2Const natBleName one x) bF],
      mkEqNatFO (mkApp2Const c x y) z)]
  else if keyEqFO c natLorName then
    [([mkEqBoolFO (mkApp2Const natBleName one x) bT],
      mkEqNatFO (mkApp2Const c x y)
        (mkApp2Const natAddName
          (mkApp2Const natMulName two
            (mkApp2Const c (mkApp2Const natDivName x two) (mkApp2Const natDivName y two)))
          (mkApp2Const natSubName
            (mkApp2Const natAddName
              (mkApp2Const natModName x two) (mkApp2Const natModName y two))
            (mkApp2Const natMulName
              (mkApp2Const natModName x two) (mkApp2Const natModName y two))))),
     ([mkEqBoolFO (mkApp2Const natBleName one x) bF],
      mkEqNatFO (mkApp2Const c x y) y)]
  else if keyEqFO c natXorName then
    [([mkEqBoolFO (mkApp2Const natBleName one x) bT],
      mkEqNatFO (mkApp2Const c x y)
        (mkApp2Const natAddName
          (mkApp2Const natMulName two
            (mkApp2Const c (mkApp2Const natDivName x two) (mkApp2Const natDivName y two)))
          (mkApp2Const natModName
            (mkApp2Const natAddName
              (mkApp2Const natModName x two) (mkApp2Const natModName y two))
            two))),
     ([mkEqBoolFO (mkApp2Const natBleName one x) bF],
      mkEqNatFO (mkApp2Const c x y) y)]
  else
    let recRhs : Expr md :=
      if keyEqFO c natDivName then
        .app (.const natSuccName []) (mkApp2Const c (mkApp2Const natSubName x y) y)
      else mkApp2Const c (mkApp2Const natSubName x y) y
    let baseRhs : Expr md := if keyEqFO c natDivName then z else x
    [([mkEqBoolFO (mkApp2Const natBleName y x) bT,
       mkEqBoolFO (mkApp2Const natBleName one y) bT], mkEqNatFO (mkApp2Const c x y) recRhs),
     ([mkEqBoolFO (mkApp2Const natBleName y x) bF], mkEqNatFO (mkApp2Const c x y) baseRhs),
     ([mkEqBoolFO (mkApp2Const natBleName one y) bF], mkEqNatFO (mkApp2Const c x y) baseRhs)]

/-! ## First-order canonical equality (`ConstantVal.canonEq` without `canonNameMap` closure) -/

/-- First-order index lookup of `n` in `ps` starting at `idx`. -/
def canonNameIdxGo (n : LevelParam) : Nat → List LevelParam → LevelParam
  | _, [] => n
  | idx, p :: ps => if Nat.beq p n then idx else canonNameIdxGo n (idx + 1) ps

/-- First-order `canonNameMap ps n` (zero closure, zero `List.findIdx?`). -/
@[inline] def canonNameIdxFO (ps : List LevelParam) (n : LevelParam) : LevelParam :=
  canonNameIdxGo n 0 ps

/-- First-order `canonLevel (canonNameMap ps) l`. -/
def canonLevelFO (ps : List LevelParam) : Level → Level
  | .zero => .zero
  | .succ l => .succ (canonLevelFO ps l)
  | .max a b => .max (canonLevelFO ps a) (canonLevelFO ps b)
  | .imax a b => .imax (canonLevelFO ps a) (canonLevelFO ps b)
  | .param n => .param (canonNameIdxFO ps n)

/-- First-order lockstep canonical level-list comparison. -/
def canonLevelListEqFO (ps ps' : List LevelParam) : List Level → List Level → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => levelEqFO (canonLevelFO ps x) (canonLevelFO ps' y) &&
        canonLevelListEqFO ps ps' xs ys'

/-- First-order lockstep `canonExprEqFast (canonNameMap ps) (canonNameMap ps')`
(nested single-scrutinee `match`, zero `canonNameMap` closures, zero `List.map`, zero `Expr.decEq`). -/
def canonExprEqFO (ps ps' : List LevelParam) : Expr md → Expr md → Bool
  | .bvar i, b =>
    match b with
    | .bvar j => Nat.beq i j
    | .fvar _ _ => false | .sort _ => false | .const _ _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .fvar i t, b =>
    match b with
    | .fvar j t' => Nat.beq i j && canonExprEqFO ps ps' t t'
    | .bvar _ => false | .sort _ => false | .const _ _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .sort u, b =>
    match b with
    | .sort v => levelEqFO (canonLevelFO ps u) (canonLevelFO ps' v)
    | .bvar _ => false | .fvar _ _ => false | .const _ _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .const n us, b =>
    match b with
    | .const n' us' => keyEqFO n n' && canonLevelListEqFO ps ps' us us'
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .app f a, b =>
    match b with
    | .app f' a' => canonExprEqFO ps ps' f f' && canonExprEqFO ps ps' a a'
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .lam t body _, b =>
    match b with
    | .lam t' body' _ => canonExprEqFO ps ps' t t' && canonExprEqFO ps ps' body body'
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .forallE t body _, b =>
    match b with
    | .forallE t' body' _ => canonExprEqFO ps ps' t t' && canonExprEqFO ps ps' body body'
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .letE t v body l, b =>
    match b with
    | .letE t' v' body' l' =>
      canonExprEqFO ps ps' t t' && canonExprEqFO ps ps' v v' &&
      canonExprEqFO ps ps' body body' && letMetaEqFO l l'
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .lit l, b =>
    match b with
    | .lit l' => litEqFO l l'
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
    | .letE _ _ _ _ => false | .proj _ _ _ => false
  | .proj s i e, b =>
    match b with
    | .proj s' i' e' => keyEqFO s s' && Nat.beq i i' && canonExprEqFO ps ps' e e'
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
    | .letE _ _ _ _ => false | .lit _ => false

/-- First-order `ConstantVal.canonEq` (zero `canonNameMap` closure). -/
def constantValCanonEqFO (cv cv' : ConstantVal md) : Bool :=
  keyEqFO cv.name cv'.name && Nat.beq cv.levelParams.length cv'.levelParams.length &&
  canonExprEqFO cv.levelParams cv'.levelParams cv.type cv'.type

/-- First-order `canonRulesEqFast (canonNameMap ps) (canonNameMap ps')`. -/
def canonRulesEqFO (ps ps' : List LevelParam) :
    List (RecRule md) → List (RecRule md) → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | r :: rs, ys =>
    match ys with
    | [] => false
    | r' :: rs' =>
      keyEqFO r.ctor r'.ctor &&
      Nat.beq r.nfields r'.nfields &&
      Nat.beq r.ctorParams r'.ctorParams &&
      recRuleFireEqFO r.fire r'.fire &&
      boolEqFO r.k r'.k &&
      boolEqFO r.eta r'.eta &&
      boolEqFO r.paramsBlind r'.paramsBlind &&
      canonExprEqFO ps ps' r.rhs r'.rhs &&
      canonRulesEqFO ps ps' rs rs'

/-- First-order `ConstantInfo.canonEq` (nested single-scrutinee `match`, zero `canonNameMap`). -/
def canonInfoEqFO (a b : ConstantInfo md) : Bool :=
  match a with
  | .axiomInfo cv =>
    match b with
    | .axiomInfo cv' => constantValCanonEqFO cv cv'
    | .defnInfo _ _ _ => false | .thmInfo _ _ => false | .indInfo _ _ => false
    | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .defnInfo cv v h =>
    match b with
    | .defnInfo cv' v' h' =>
      constantValCanonEqFO cv cv' &&
      canonExprEqFO cv.levelParams cv'.levelParams v v' &&
      reducibilityHintEqFO h h'
    | .axiomInfo _ => false | .thmInfo _ _ => false | .indInfo _ _ => false
    | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .thmInfo cv v =>
    match b with
    | .thmInfo cv' v' =>
      constantValCanonEqFO cv cv' &&
      canonExprEqFO cv.levelParams cv'.levelParams v v'
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .indInfo _ _ => false
    | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .indInfo cv _ =>
    match b with
    | .indInfo cv' _ => constantValCanonEqFO cv cv'
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .ctorInfo cv nP nF =>
    match b with
    | .ctorInfo cv' nP' nF' =>
      constantValCanonEqFO cv cv' && Nat.beq nP nP' && Nat.beq nF nF'
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
  | .recInfo cv mI rP rules =>
    match b with
    | .recInfo cv' mI' rP' rules' =>
      constantValCanonEqFO cv cv' && Nat.beq mI mI' && Nat.beq rP rP' &&
      canonRulesEqFO cv.levelParams cv'.levelParams rules rules'
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .indInfo _ _ => false | .ctorInfo _ _ _ => false | .projInfo _ => false
  | .projInfo t =>
    match b with
    | .projInfo t' => projTableEqFO t t'
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .indInfo _ _ => false | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false

/-- First-order `canonEqList` (zero `List.map` / `ConstantInfo.canon` / `DecidableEq`). -/
def canonInfoListEqFO : List (ConstantInfo md) → List (ConstantInfo md) → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => canonInfoEqFO x y && canonInfoListEqFO xs ys'

/-- First-order check `xs.map (·.name) == ys.map (·.name)`. -/
def blockNamesMatchFO : List (ConstantInfo md) → List (ConstantInfo md) → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => keyEqFO x.name y.name && blockNamesMatchFO xs ys'

/-- First-order candidate check for `basisPinHitFO`. -/
@[inline] def basisPinHitKindFO (block : List (ConstantInfo md)) (k : BasisKind) :
    Option BasisKind :=
  if canonInfoListEqFO block k.decls then some k else none

/-- First-order `basisPinHit` (zero `List.find?` / `Option.filter` / `List.map` / `canonEqList`). -/
def basisPinHitFO (block : List (ConstantInfo md)) : Option BasisKind :=
  if blockNamesMatchFO (BasisKind.decls .eqK) block then basisPinHitKindFO block .eqK
  else if blockNamesMatchFO (BasisKind.decls .natK) block then basisPinHitKindFO block .natK
  else if blockNamesMatchFO (BasisKind.decls .punitK) block then basisPinHitKindFO block .punitK
  else if blockNamesMatchFO (BasisKind.decls .emptyK) block then basisPinHitKindFO block .emptyK
  else if blockNamesMatchFO (BasisKind.decls .falseK) block then basisPinHitKindFO block .falseK
  else none

/-- First-order `quotPinHit` (zero `List.getD` on `ConstantInfo`, zero `canonNameMap`). -/
def quotPinHitFO (k : QuotKind) (cv : ConstantVal md) : Bool :=
  match k with
  | .type => constantValCanonEqFO cv quotRaw.toConstantVal
  | .ctor => constantValCanonEqFO cv quotMkRaw.toConstantVal
  | .lift => constantValCanonEqFO cv quotLiftRaw.toConstantVal
  | .ind => constantValCanonEqFO cv quotIndRaw.toConstantVal
  | .sound => constantValCanonEqFO cv quotSoundRaw.toConstantVal

/-- First-order `ConstantInfo.canonEq (.axiomInfo cv) (quotBasis.getD 4 (.axiomInfo default))`. -/
@[inline] def quotSoundAxiomCanonEqFO (cv : ConstantVal md) : Bool :=
  constantValCanonEqFO cv quotSoundRaw.toConstantVal

/-! ## First-order `Roles` evidence, dependency, and anchor-pin helpers -/

/-- First-order `Key.isCompilerTrustAxiom` (index compare on `Role.toIdx`, zero `_sparseCasesOn`). -/
def keyIsCompilerTrustAxiomFO : Key md → Bool
  | .id _ => false
  | .aux _ _ => false
  | .role r =>
    let i := r.toIdx
    Nat.beq i 103 || Nat.ble 106 i

/-- First-order `Key.isCompilerTrustOpaque` (index compare on `Role.toIdx`, zero `_sparseCasesOn`). -/
def keyIsCompilerTrustOpaqueFO : Key md → Bool
  | .id _ => false
  | .aux _ _ => false
  | .role r =>
    let i := r.toIdx
    Nat.beq i 104 || Nat.beq i 105

/-- First-order `Key.isCompilerTrust` (index bound on `Role.toIdx`, zero `_sparseCasesOn`). -/
def keyIsCompilerTrustFO : Key md → Bool
  | .id _ => false
  | .aux _ _ => false
  | .role r => Nat.ble 103 r.toIdx

/-- First-order `Key.isTrustCompiler` (index compare on `Role.toIdx`, zero `_sparseCasesOn`). -/
def keyIsTrustCompilerFO : Key md → Bool
  | .id _ => false
  | .aux _ _ => false
  | .role r => Nat.beq r.toIdx 103

/-- First-order `Key.isModelSuffix` (tag compare on `derivedTag`, zero wildcard join point). -/
def keyIsModelSuffixFO : Key md → Bool
  | .id _ => false
  | .role _ => false
  | .aux _ d => Nat.beq (derivedTag d) 0

/-- First-order `Key.isProjFnShape` (tag compare on `derivedTag`, zero wildcard join point). -/
def keyIsProjFnShapeFO : Key md → Bool
  | .id _ => false
  | .role _ => false
  | .aux _ d =>
    let t := derivedTag d
    Nat.beq t 12 || Nat.beq t 13

/-- First-order `opRole?` (index range test `41 ≤ r.toIdx ≤ 55`, zero `_sparseCasesOn`). -/
def opRole?FO : Key md → Option Role
  | .id _ => none
  | .aux _ _ => none
  | .role r =>
    let i := r.toIdx
    if Nat.ble 41 i && Nat.ble i 55 then some r else none

/-- First-order `Evidences.of` (zero `List.find?` / `Role.decEq`). -/
def evidencesOfFO (r : Role) : Evidences md → List (Evidence (Key md × Expr md))
  | [] => []
  | entry :: rest =>
    if roleEqFO entry.1 r then entry.2 else evidencesOfFO r rest

/-- First-order `es.all (·.isDefeqKind true)`. -/
def allEvidenceDefeqFO : List (Evidence (Key md × Expr md)) → Bool
  | [] => true
  | e :: rest =>
    match e with
    | .defeq => allEvidenceDefeqFO rest
    | .proof _ => false

/-- First-order `evidenceDefeqOk` (zero closures / `DecidableEq`). -/
def evidenceDefeqOkFO (ev : Evidences md) (c : Key md) : Bool :=
  match opRole?FO c with
  | none => false
  | some r =>
    let es := evidencesOfFO r ev
    Nat.beq es.length (natOpEquationsFO 0 c).length && allEvidenceDefeqFO es

/-- First-order `es.mapM (fun | .proof (_, v) => some v | .defeq => none)`. -/
def extractEvidenceProofsFO : List (Evidence (Key md × Expr md)) → Option (List (Expr md))
  | [] => some []
  | e :: rest =>
    match e with
    | .defeq => none
    | .proof kv =>
      match extractEvidenceProofsFO rest with
      | none => none
      | some vs => some (kv.2 :: vs)

/-- First-order `evidenceProofs` (zero `List.mapM` / `List.find?` / `DecidableEq`). -/
def evidenceProofsFO (ev : Evidences md) (c : Key md) : Option (List (Expr md)) :=
  match opRole?FO c with
  | none => none
  | some r =>
    let es := evidencesOfFO r ev
    if Nat.beq es.length (divModCertStmtsFO c).length then
      extractEvidenceProofsFO es
    else none

/-- First-order `rs.map roleKey ++ acc`. -/
def mapRoleKeyAppendFO (acc : List (Key md)) : List Role → List (Key md)
  | [] => acc
  | r :: rest => roleKey r :: mapRoleKeyAppendFO acc rest

/-- First-order `(rs.flatMap Role.block).map roleKey`. -/
def rolesBlockKeysFO : List Role → List (Key md)
  | [] => []
  | r :: rest => mapRoleKeyAppendFO (rolesBlockKeysFO rest) r.block

/-- First-order `evidenceDepKeys` (zero `List.flatMap` / `List.map` / `Key.decEq`). -/
def evidenceDepKeysFO (c : Key md) : List (Key md) :=
  match opRole?FO c with
  | none => []
  | some r => rolesBlockKeysFO r.deps

/-- First-order `rules.flatMap (fun rl => rl.rhs :: match rl.fire with | .nested _ ps => ps | _ => [])`. -/
def recRulesRefExprsFO : List (RecRule md) → List (Expr md)
  | [] => []
  | rl :: rest =>
    let tail := recRulesRefExprsFO rest
    match rl.fire with
    | .nested _ ps => rl.rhs :: (ps ++ tail)
    | .plain => rl.rhs :: tail
    | .inert => rl.rhs :: tail

/-- First-order `ConstantInfo.refExprs` (zero `List.flatMap` closure). -/
def constantInfoRefExprsFO : ConstantInfo md → List (Expr md)
  | .axiomInfo cv => [cv.type]
  | .defnInfo cv v _ => [cv.type, v]
  | .thmInfo cv v => [cv.type, v]
  | .indInfo cv _ => [cv.type]
  | .ctorInfo cv _ _ => [cv.type]
  | .recInfo cv _ _ rules => cv.type :: recRulesRefExprsFO rules
  | .projInfo tbl => tbl.bodies.toList

/-- First-order `rules.map (·.ctor)`. -/
def recRulesRefKeysFO : List (RecRule md) → List (Key md)
  | [] => []
  | rl :: rest => rl.ctor :: recRulesRefKeysFO rest

/-- First-order `ConstantInfo.refKeys` (zero `List.map` / `Option.toList` closures). -/
def constantInfoRefKeysFO : ConstantInfo md → List (Key md)
  | .indInfo _ caps =>
    match caps.etaCtor with
    | none => []
    | some k => [k]
  | .recInfo _ _ _ rules => recRulesRefKeysFO rules
  | .projInfo tbl => [tbl.structName, tbl.ctor]
  | .axiomInfo _ => []
  | .defnInfo _ _ _ => []
  | .thmInfo _ _ => []
  | .ctorInfo _ _ _ => []

/-- First-order `anchorMismatch?` (`ConstantVal.matchesPin` replaced by `constantValMatchesPinFO`). -/
def anchorMismatch?FO (cv : ConstantVal md) : Option (Key md) :=
  match installAnchorPin? cv.name with
  | none => none
  | some pin => if constantValMatchesPinFO cv pin then none else some cv.name

/-! ## First-order `Role.evidenceAllowed` (zero `Role.spec` / `specNatOp`) -/

/-- First-order lookup of `(Role.spec r).evidenceAllowed` across all 108 roles,
dispatched on `Role.toIdx` (`0..107`) so neither `Role.spec` nor `specNatOp` nor
any 108-way `Role.casesOn` enters compiled circuits. -/
def Role.evidenceAllowedFO (r : Role) : List (Option Bool) :=
  let i := r.toIdx
  if Nat.ble i 40 || Nat.ble 103 i then []
  else if Nat.ble i 45 then [some Bool.true, some Bool.true]
  else if Nat.beq i 46 then [some Bool.true, some Bool.true, some Bool.true, some Bool.true]
  else if Nat.beq i 47 then [some Bool.true, some Bool.true, some Bool.true]
  else if Nat.ble i 49 then [some Bool.false, some Bool.false, some Bool.false]
  else if Nat.ble i 55 || Nat.beq i 74 then [some Bool.false, some Bool.false]
  else if Nat.beq i 65 then [none, none, some Bool.false]
  else if Nat.beq i 82 then [none, some Bool.false, some Bool.false]
  else if Nat.beq i 80 then [none, none, none, none, none]
  else if Nat.beq i 100 then
    [some Bool.false, some Bool.false, some Bool.false, some Bool.false, some Bool.false]
  else if Nat.beq i 102 then [none, none, none]
  else if Nat.beq i 76 || Nat.beq i 78 || Nat.beq i 81 || Nat.beq i 95 || Nat.beq i 96 then
    [none, none, none, none]
  else if Nat.beq i 73 || Nat.beq i 75 || Nat.beq i 79 || Nat.beq i 91 || Nat.beq i 93 ||
      Nat.beq i 101 then
    [none, none]
  else if (Nat.ble 67 i && Nat.ble i 69) || Nat.beq i 77 ||
      (Nat.ble 85 i && Nat.ble i 87) || Nat.beq i 90 || Nat.beq i 92 ||
      (Nat.ble 97 i && Nat.ble i 99) then
    [none]
  else []

end Ix.Kernel
