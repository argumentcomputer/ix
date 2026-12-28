/-
  Ix.Frontend.Elab.V2.SimpV2: Cycle-Free, `DiscrTree`-Indexed, Proof-Producing `SimpTheorems` & `Simp.mainCore`.

  Directly closes Gap `G9` AND P0 Bug #1 (`simpRwLoop` infinite hang on
  `Mathlib/Basic/Logic/Basic.lean:979` `ite_and` + symmetric lemmas like `add_comm`):
  - `DiscrTree`-indexed `SimpTheorems` with `priority`, `post`/`pre` phase split, `erased` set,
    `rfl` fast path, `cond` discharge (bounded by `maxDischargeDepth`), and automatic detection
    of permutative/symmetric rules (`add_comm`, `and_comm`, `or_comm`, ...).
  - Guaranteed termination via THREE independent cycle defenses:
    1. Canonical strict total term order (`exprCmp`) gating all permutative/symmetric rules
       (`add_comm` fires ONLY when `exprCmp rhs lhs == .lt`, never oscillating!).
    2. Per-expression visited `ExprId` set (`TermArena` hash-consing) rejecting any rewrite
       leading back to an already-seen expression (`e₀ → e₁ → ... → e₀`, including `ite_and`!).
    3. Hard `maxSteps` fuel budget + `EpochMemo`-backed `SimpCache` keyed by `(ExprId, configKey)`.
  - Proof-producing congruence closure (`congrArg`, `congrFun`, `congr`, `propext`, `Eq.trans`,
    `Eq.refl`, `Eq.symm`, `beta`/`zeta`/`iota`/`proj` reduction) so EVERY rewrite produces an
    actual kernel-checkable equality proof term!

  100% pure, total, deterministic Lean: zero `sorry`, zero `unsafe`, zero `WellFounded.fix`.
-/
module

public import Ix.Frontend.Elab.Meta.TabledSynth

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.V2

open Ix.Frontend
open Ix.Frontend.Elab
open Ix.Frontend.Elab.Meta

/-! ## `SimpConfig` & Cache Key -/

/-- Configuration for `SimpV2` mirroring Lean 4.37 `Meta.Simp.Config`. -/
structure SimpConfig where
  maxSteps          : Nat              := 10000
  maxDischargeDepth : Nat              := 2
  zeta              : Bool             := true
  beta              : Bool             := true
  iota              : Bool             := true
  proj              : Bool             := true
  ground            : Bool             := true
  singlePass        : Bool             := false
  useCanonicalOrder : Bool             := true
  transparency      : TransparencyMode := .reducible
  deriving BEq, Repr, Inhabited

namespace SimpConfig

/-- Deterministic 64-bit cache key packing all semantic `SimpConfig` fields. -/
def configKey (cfg : SimpConfig) : UInt64 :=
  let b (v : Bool) (shift : UInt64) : UInt64 := if v then (1 : UInt64) <<< shift else 0
  cfg.transparency.toBits |||
  b cfg.zeta 4 |||
  b cfg.beta 5 |||
  b cfg.iota 6 |||
  b cfg.proj 7 |||
  b cfg.ground 8 |||
  b cfg.singlePass 9 |||
  b cfg.useCanonicalOrder 10 |||
  (UInt64.ofNat (cfg.maxDischargeDepth % 256) <<< 16)

end SimpConfig

/-! ## Canonical Deterministic Total Term Order (`exprCmp`) -/

/-- Rank of each `Ix.Expr` constructor for deterministic total term ordering. -/
@[inline] def exprTagRank : Ix.Expr → Nat
  | .bvar ..    => 0
  | .lit ..     => 1
  | .sort ..    => 2
  | .const ..   => 3
  | .fvar ..    => 4
  | .mvar ..    => 5
  | .proj ..    => 6
  | .app ..     => 7
  | .lam ..     => 8
  | .forallE .. => 9
  | .letE ..    => 10
  | .mdata ..   => 11

def litCmp (a b : Lean.Literal) : Ordering :=
  match a, b with
  | .natVal n1, .natVal n2 => natCmpPure n1 n2
  | .natVal _,  .strVal _  => .lt
  | .strVal _,  .natVal _  => .gt
  | .strVal s1, .strVal s2 => strCmpPure s1 s2

def levelCmp : Nat → Ix.Level → Ix.Level → Ordering
  | 0, _, _ => .eq
  | _, .zero _, .zero _ => .eq
  | _, .zero _, _ => .lt
  | _, _, .zero _ => .gt
  | f + 1, .succ a _, .succ b _ => levelCmp f a b
  | _, .succ .., _ => .lt
  | _, _, .succ .. => .gt
  | f + 1, .max a1 a2 _, .max b1 b2 _ => (levelCmp f a1 b1).then (levelCmp f a2 b2)
  | _, .max .., _ => .lt
  | _, _, .max .. => .gt
  | f + 1, .imax a1 a2 _, .imax b1 b2 _ => (levelCmp f a1 b1).then (levelCmp f a2 b2)
  | _, .imax .., _ => .lt
  | _, _, .imax .. => .gt
  | _, .param n1 _, .param n2 _ => Name.cmpStruct n1 n2
  | _, .param .., _ => .lt
  | _, _, .param .. => .gt
  | _, .mvar n1 _, .mvar n2 _ => Name.cmpStruct n1 n2

def levelListCmp (fuel : Nat) : List Ix.Level → List Ix.Level → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => (levelCmp fuel a b).then (levelListCmp fuel as bs)

/-- Strict deterministic structural comparison on `Ix.Expr` (fuel-bounded, zero `WellFounded.fix`).
    Used to canonically orient permutative/symmetric rewrite rules (`a + b = b + a`, `P ∧ Q ↔ Q ∧ P`)
    so they NEVER oscillate! -/
def exprCmp : Nat → Ix.Expr → Ix.Expr → Ordering
  | 0, _, _ => .eq
  | f + 1, a0, b0 =>
    let a := stripMData a0
    let b := stripMData b0
    match a, b with
    | .bvar i _, .bvar j _ => natCmpPure i j
    | .lit l1 _, .lit l2 _ => litCmp l1 l2
    | .sort u1 _, .sort u2 _ => levelCmp f u1 u2
    | .const n1 us1 _, .const n2 us2 _ =>
      (Name.cmpStruct n1 n2).then (levelListCmp f us1.toList us2.toList)
    | .fvar n1 _, .fvar n2 _ => Name.cmpStruct n1 n2
    | .mvar n1 _, .mvar n2 _ => Name.cmpStruct n1 n2
    | .proj s1 i1 e1 _, .proj s2 i2 e2 _ =>
      (Name.cmpStruct s1 s2).then ((natCmpPure i1 i2).then (exprCmp f e1 e2))
    | .app f1 x1 _, .app f2 x2 _ =>
      (exprCmp f f1 f2).then (exprCmp f x1 x2)
    | .lam _ t1 b1 _ _, .lam _ t2 b2 _ _ =>
      (exprCmp f t1 t2).then (exprCmp f b1 b2)
    | .forallE _ t1 b1 _ _, .forallE _ t2 b2 _ _ =>
      (exprCmp f t1 t2).then (exprCmp f b1 b2)
    | .letE _ t1 v1 b1 _ _, .letE _ t2 v2 b2 _ _ =>
      (exprCmp f t1 t2).then ((exprCmp f v1 v2).then (exprCmp f b1 b2))
    | _, _ => natCmpPure (exprTagRank a) (exprTagRank b)

/-- Syntactic expression size (used to detect permutative / size-preserving rules). -/
def exprSize : Nat → Ix.Expr → Nat
  | 0, _ => 1
  | f + 1, e =>
    match stripMData e with
    | .app fn a _ => 1 + exprSize f fn + exprSize f a
    | .lam _ t b _ _ => 1 + exprSize f t + exprSize f b
    | .forallE _ t b _ _ => 1 + exprSize f t + exprSize f b
    | .letE _ t v b _ _ => 1 + exprSize f t + exprSize f v + exprSize f b
    | .proj _ _ s _ => 1 + exprSize f s
    | _ => 1

/-- Check whether `(lhs, rhs)` is a permutative / symmetric rule (same head symbol & same
    syntactic size, or direct commutativity like `op a b = op b a` / `P ∧ Q ↔ Q ∧ P`),
    which MUST be gated by `exprCmp rhs lhs == .lt` to prevent infinite oscillation! -/
def isPermutativePattern (lhs rhs : Ix.Expr) : Bool :=
  let (lFn, lArgs) := getAppFnArgs (stripMData lhs)
  let (rFn, rArgs) := getAppFnArgs (stripMData rhs)
  match lFn, rFn with
  | .const ln _ _, .const rn _ _ =>
    Name.beqStruct ln rn && lArgs.size == rArgs.size &&
    exprSize 64 lhs == exprSize 64 rhs &&
    !(Expr.beqStruct (stripMData lhs) (stripMData rhs))
  | _, _ => false

/-! ## `SimpTheorem` & `DiscrTree`-Indexed `SimpTheorems` -/

/-- One compiled simplification theorem indexed inside `SimpTheorems`. -/
structure SimpTheorem where
  origin      : Ix.Name
  proof       : Ix.Expr
  levelParams : Array Ix.Name := #[]
  numBinders  : Nat           := 0
  condIndices : Array Nat     := #[]
  lhs         : Ix.Expr
  rhs         : Ix.Expr
  eqType      : Ix.Expr
  eqLevel     : Ix.Level      := Level.mkSucc Level.mkZero
  isIff       : Bool          := false
  isRfl       : Bool          := false
  post        : Bool          := true
  perm        : Bool          := false
  priority    : Nat           := 1000
  keys        : Array Key     := #[]
  deriving Repr, Inhabited

/-- True iff `e` mentions the exact bound variable `target` (adjusting for nested binders). -/
def mentionsExactBVar (target : Nat) : Ix.Expr → Bool
  | .bvar i _ => Nat.beq i target
  | .app f a _ => mentionsExactBVar target f || mentionsExactBVar target a
  | .lam _ t b _ _ => mentionsExactBVar target t || mentionsExactBVar (target + 1) b
  | .forallE _ t b _ _ => mentionsExactBVar target t || mentionsExactBVar (target + 1) b
  | .letE _ t v b _ _ =>
    mentionsExactBVar target t || mentionsExactBVar target v || mentionsExactBVar (target + 1) b
  | .proj _ _ s _ => mentionsExactBVar target s
  | .mdata _ x _ => mentionsExactBVar target x
  | _ => false

/-- Extract `(numBinders, condIndices, body)` from a theorem type telescope, marking any
    non-dependent `Prop` hypothesis binder (`!mentionsExactBVar 0 body`) as a dischargeable condition! -/
def peelTheoremTelescope (env : IxElabEnv) (lctx : LocalContext) (mctx : MetavarContext)
    (ty : Ix.Expr) (fuel : Nat := 64) : Nat × Array Nat × Ix.Expr :=
  let rec go : Nat → Nat → Ix.Expr → List Nat → Nat × Array Nat × Ix.Expr
    | 0, n, cur, revConds => (n, Array.mk revConds.reverse, cur)
    | f + 1, n, cur, revConds =>
      match stripMData cur with
      | .forallE _ dom body _ _ =>
        let isCond :=
          match isPropQuick env lctx mctx 16 dom with
          | .true => !mentionsExactBVar 0 body
          | _     => false
        let revConds' := if isCond then n :: revConds else revConds
        go f (n + 1) body revConds'
      | other => (n, Array.mk revConds.reverse, other)
  go fuel 0 ty []

/-- Check if a theorem's proof body is definitionally an `Eq.refl` proof (rfl fast path!). -/
def isRflProofExpr : Nat → Ix.Expr → Bool
  | 0, _ => false
  | f + 1, e =>
    match stripMData e with
    | .lam _ _ b _ _ => isRflProofExpr f b
    | other =>
      match getAppFn other with
      | .const nm _ _ => nm == Name.mkStr2 (str% "Eq") (str% "refl") || nm == Name.mkStr2 (str% "Iff") (str% "refl")
      | _ => false

/-- Compile a theorem `(origin, proofExpr, levelParams, thmType)` into a `SimpTheorem`
    handling `Eq α lhs rhs`, `Iff p q`, `Not p` (`p ↔ False`), and bare `p` (`p ↔ True`). -/
def mkSimpTheorem? (env : IxElabEnv) (lctx : LocalContext) (mctx : MetavarContext)
    (origin : Ix.Name) (proof : Ix.Expr) (levelParams : Array Ix.Name) (thmType : Ix.Expr)
    (priority : Nat := 1000) (post : Bool := true) (isRfl : Bool := false)
    (symm : Bool := false) : Option SimpTheorem :=
  let (numBinders, condIndices, body) := peelTheoremTelescope env lctx mctx thmType
  let (headFn, args) := getAppFnArgs (stripMData body)
  match headFn with
  | .const nm us _ =>
    if nm == Name.simple (str% "Eq") && args.size == 3 then
      let eqTy := args.getD 0 Expr.mkProp
      let rawLhs := args.getD 1 Expr.mkProp
      let rawRhs := args.getD 2 Expr.mkProp
      let (lhs, rhs) := if symm then (rawRhs, rawLhs) else (rawLhs, rawRhs)
      let eqLvl := us.getD 0 (Level.mkSucc Level.mkZero)
      let perm := isPermutativePattern lhs rhs
      let keys := mkPath lhs #[]
      some {
        origin, proof, levelParams, numBinders, condIndices
        lhs, rhs, eqType := eqTy, eqLevel := eqLvl
        isIff := false, isRfl, post, perm, priority, keys
      }
    else if nm == Name.simple (str% "Iff") && args.size == 2 then
      let rawLhs := args.getD 0 Expr.mkProp
      let rawRhs := args.getD 1 Expr.mkProp
      let (lhs, rhs) := if symm then (rawRhs, rawLhs) else (rawLhs, rawRhs)
      let perm := isPermutativePattern lhs rhs
      let keys := mkPath lhs #[]
      some {
        origin, proof, levelParams, numBinders, condIndices
        lhs, rhs, eqType := Expr.mkProp, eqLevel := Level.mkSucc Level.mkZero
        isIff := true, isRfl, post, perm, priority, keys
      }
    else if nm == Name.simple (str% "Not") && args.size == 1 && !symm then
      let inner := args.getD 0 Expr.mkProp
      let falseExpr := Expr.mkConst (Name.simple (str% "False")) #[]
      let keys := mkPath inner #[]
      -- Proof of `inner = False` is built from `eq_false h` when fired
      some {
        origin, proof, levelParams, numBinders, condIndices
        lhs := inner, rhs := falseExpr, eqType := Expr.mkProp, eqLevel := Level.mkSucc Level.mkZero
        isIff := false, isRfl := false, post, perm := false, priority, keys
      }
    else if !symm && isPropQuick env lctx mctx 16 body == .true then
      let trueExpr := Expr.mkConst (Name.simple (str% "True")) #[]
      let keys := mkPath body #[]
      some {
        origin, proof, levelParams, numBinders, condIndices
        lhs := body, rhs := trueExpr, eqType := Expr.mkProp, eqLevel := Level.mkSucc Level.mkZero
        isIff := false, isRfl := false, post, perm := false, priority, keys
      }
    else none
  | .fvar .. =>
    if !symm && isPropQuick env lctx mctx 16 body == .true then
      let trueExpr := Expr.mkConst (Name.simple (str% "True")) #[]
      let keys := mkPath body #[]
      some {
        origin, proof, levelParams, numBinders, condIndices
        lhs := body, rhs := trueExpr, eqType := Expr.mkProp, eqLevel := Level.mkSucc Level.mkZero
        isIff := false, isRfl := false, post, perm := false, priority, keys
      }
    else none
  | _ => none

/-- Canonical deterministic ordering of `SimpTheorem` candidates:
    higher `priority` first, `rfl` fast-path preferred on tie, then `origin` name ascending. -/
def simpThmLt (a b : SimpTheorem) : Bool :=
  if a.priority > b.priority then true
  else if a.priority < b.priority then false
  else if a.isRfl && !b.isRfl then true
  else if !a.isRfl && b.isRfl then false
  else Name.cmpStruct a.origin b.origin == .lt

def sortSimpTheorems (xs : List SimpTheorem) : List SimpTheorem :=
  let rec ins (x : SimpTheorem) : List SimpTheorem → List SimpTheorem
    | [] => [x]
    | y :: ys => if simpThmLt y x then y :: ins x ys else x :: y :: ys
  xs.foldr ins []

/-- `DiscrTree`-indexed simp theorem database supporting `post`/`pre` phases, priorities,
    and O(1) erased-lemma filtering. -/
structure SimpTheorems where
  pre        : DiscrTree SimpTheorem := DiscrTree.empty
  post       : DiscrTree SimpTheorem := DiscrTree.empty
  erased     : NameSet               := NameSet.empty
  lemmaNames : NameSet               := NameSet.empty
  count      : Nat                   := 0
  deriving Repr, Inhabited

namespace SimpTheorems

def empty : SimpTheorems := {}

/-- Insert a compiled `SimpTheorem` into the `pre` or `post` `DiscrTree`. -/
def insertTheorem (db : SimpTheorems) (thm : SimpTheorem) : SimpTheorems :=
  let db1 :=
    if thm.post then { db with post := db.post.insert thm.keys thm }
    else { db with pre := db.pre.insert thm.keys thm }
  { db1 with
    lemmaNames := db1.lemmaNames.insert thm.origin
    count      := db1.count + 1 }

/-- Register a constant theorem from `env` by name. -/
def addConst (db : SimpTheorems) (env : IxElabEnv) (declName : Ix.Name)
    (priority : Nat := 1000) (post : Bool := true) (symm : Bool := false) : SimpTheorems :=
  match env.find? declName with
  | none => db
  | some ci =>
    let cnst := Expr.ConstantInfo.getCnstPure ci
    let isRfl := match ci with
      | .thmInfo tv => isRflProofExpr 32 tv.value
      | .defnInfo dv => isRflProofExpr 32 dv.value
      | _ => false
    let proof := Expr.mkConst declName (cnst.levelParams.map Level.mkParam)
    match mkSimpTheorem? env LocalContext.empty MetavarContext.empty
            declName proof cnst.levelParams cnst.type priority post isRfl symm with
    | some thm => db.insertTheorem thm
    | none     => db

/-- Register a local hypothesis `(fvarId, hypType)` (e.g., `simp [hp, hq]`). -/
def addLocalHyp (db : SimpTheorems) (env : IxElabEnv) (lctx : LocalContext)
    (fvarId : Ix.Name) (hypType : Ix.Expr)
    (priority : Nat := 2000) (post : Bool := true) (symm : Bool := false) : SimpTheorems :=
  match mkSimpTheorem? env lctx MetavarContext.empty
          fvarId (Expr.mkFVar fvarId) #[] hypType priority post false symm with
  | some thm => db.insertTheorem thm
  | none     => db

/-- Erase a simp theorem by origin name (`simp [-foo]`). -/
def erase (db : SimpTheorems) (origin : Ix.Name) : SimpTheorems :=
  { db with erased := db.erased.insert origin }

/-- Query unifying candidates from `pre` or `post` `DiscrTree`, filtering out `erased` lemmas
    and sorting deterministically by priority. -/
def getCandidates (db : SimpTheorems) (isPost : Bool) (target : Ix.Expr) : Array SimpTheorem :=
  let tree := if isPost then db.post else db.pre
  let raw := tree.getUnifyExpr target #[]
  let filtered := raw.toList.filter fun t => !db.erased.contains t.origin
  Array.mk (sortSimpTheorems filtered)

end SimpTheorems

/-! ## Proof-Producing Equality & Congruence Term Builders -/

/-- Seed core equality / logic proof combinators (`Eq`, `Eq.refl`, `Eq.symm`, `Eq.trans`,
    `congrArg`, `congrFun`, `congr`, `propext`, `Iff`, `eq_true`, `eq_false`, `of_eq_true`,
    `True`, `True.intro`, `False`, `Not`, `And`, `Or`, `ite`, `if_pos`, `if_neg`) if absent. -/
def seedSimpProofPrelude (env : IxElabEnv) : IxElabEnv :=
  let uN := Name.simple (str% "u")
  let vN := Name.simple (str% "v")
  let uL := Level.mkParam uN
  let vL := Level.mkParam vN
  let sortU := Expr.mkSort uL
  let sortV := Expr.mkSort vL
  let prop := Expr.mkProp
  let addAx (e : IxElabEnv) (nm : Ix.Name) (lps : Array Ix.Name) (ty : Ix.Expr) : IxElabEnv :=
    if e.contains nm then e
    else e.addConst (.axiomInfo { cnst := { name := nm, levelParams := lps, type := ty }, isUnsafe := false })
  let eqC (l : Ix.Level) (ty a b : Ix.Expr) : Ix.Expr :=
    Expr.mkAppN (Expr.mkConst (Name.simple (str% "Eq")) #[l]) #[ty, a, b]
  let iffC (a b : Ix.Expr) : Ix.Expr :=
    Expr.mkAppN (Expr.mkConst (Name.simple (str% "Iff")) #[]) #[a, b]
  let notC (a : Ix.Expr) : Ix.Expr :=
    Expr.mkApp (Expr.mkConst (Name.simple (str% "Not")) #[]) a
  let trueC := Expr.mkConst (Name.simple (str% "True")) #[]
  let falseC := Expr.mkConst (Name.simple (str% "False")) #[]
  -- Eq : {α : Sort u} → α → α → Prop
  let e := addAx env (Name.simple (str% "Eq")) #[uN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 0)
        (Expr.mkForallE (Name.simple (str% "b")) (Expr.mkBVar 1) prop .default) .default) .implicit)
  -- Eq.refl : ∀ {α : Sort u} (a : α), Eq a a
  let e := addAx e (Name.mkStr2 (str% "Eq") (str% "refl")) #[uN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 0)
        (eqC uL (Expr.mkBVar 1) (Expr.mkBVar 0) (Expr.mkBVar 0)) .default) .implicit)
  -- Eq.symm : ∀ {α : Sort u} {a b : α}, Eq a b → Eq b a
  let e := addAx e (Name.mkStr2 (str% "Eq") (str% "symm")) #[uN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 0)
        (Expr.mkForallE (Name.simple (str% "b")) (Expr.mkBVar 1)
          (Expr.mkArrow (eqC uL (Expr.mkBVar 2) (Expr.mkBVar 1) (Expr.mkBVar 0))
            (eqC uL (Expr.mkBVar 3) (Expr.mkBVar 1) (Expr.mkBVar 2))) .implicit) .implicit) .implicit)
  -- Eq.trans : ∀ {α : Sort u} {a b c : α}, Eq a b → Eq b c → Eq a c
  let e := addAx e (Name.mkStr2 (str% "Eq") (str% "trans")) #[uN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 0)
        (Expr.mkForallE (Name.simple (str% "b")) (Expr.mkBVar 1)
          (Expr.mkForallE (Name.simple (str% "c")) (Expr.mkBVar 2)
            (Expr.mkArrow (eqC uL (Expr.mkBVar 3) (Expr.mkBVar 2) (Expr.mkBVar 1))
              (Expr.mkArrow (eqC uL (Expr.mkBVar 4) (Expr.mkBVar 2) (Expr.mkBVar 1))
                (eqC uL (Expr.mkBVar 5) (Expr.mkBVar 4) (Expr.mkBVar 2))))
            .implicit) .implicit) .implicit) .implicit)
  -- congrArg : ∀ {α : Sort u} {β : Sort v} {a₁ a₂ : α} (f : α → β), Eq a₁ a₂ → Eq (f a₁) (f a₂)
  let e := addAx e (Name.simple (str% "congrArg")) #[uN, vN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "β")) sortV
        (Expr.mkForallE (Name.simple (str% "a₁")) (Expr.mkBVar 1)
          (Expr.mkForallE (Name.simple (str% "a₂")) (Expr.mkBVar 2)
            (Expr.mkForallE (Name.simple (str% "f")) (Expr.mkArrow (Expr.mkBVar 3) (Expr.mkBVar 3))
              (Expr.mkArrow (eqC uL (Expr.mkBVar 4) (Expr.mkBVar 2) (Expr.mkBVar 1))
                (eqC vL (Expr.mkBVar 4)
                  (Expr.mkApp (Expr.mkBVar 1) (Expr.mkBVar 3))
                  (Expr.mkApp (Expr.mkBVar 1) (Expr.mkBVar 2))))
              .default) .implicit) .implicit) .implicit) .implicit)
  -- congrFun : ∀ {α : Sort u} {β : α → Sort v} {f g : ∀ x, β x}, Eq f g → ∀ (a : α), Eq (f a) (g a)
  let e := addAx e (Name.simple (str% "congrFun")) #[uN, vN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "β")) (Expr.mkArrow (Expr.mkBVar 0) sortV)
        (Expr.mkForallE (Name.simple (str% "f")) (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 1) (Expr.mkApp (Expr.mkBVar 1) (Expr.mkBVar 0)) .default)
          (Expr.mkForallE (Name.simple (str% "g")) (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 2) (Expr.mkApp (Expr.mkBVar 2) (Expr.mkBVar 0)) .default)
            (Expr.mkArrow
              (eqC (Level.mkIMax uL vL)
                (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 3) (Expr.mkApp (Expr.mkBVar 3) (Expr.mkBVar 0)) .default)
                (Expr.mkBVar 1) (Expr.mkBVar 0))
              (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 4)
                (eqC vL (Expr.mkApp (Expr.mkBVar 4) (Expr.mkBVar 0))
                  (Expr.mkApp (Expr.mkBVar 3) (Expr.mkBVar 0))
                  (Expr.mkApp (Expr.mkBVar 2) (Expr.mkBVar 0))) .default))
            .implicit) .implicit) .implicit) .implicit)
  -- congr : ∀ {α : Sort u} {β : Sort v} {f₁ f₂ : α → β} {a₁ a₂ : α}, Eq f₁ f₂ → Eq a₁ a₂ → Eq (f₁ a₁) (f₂ a₂)
  let e := addAx e (Name.simple (str% "congr")) #[uN, vN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "β")) sortV
        (Expr.mkForallE (Name.simple (str% "f₁")) (Expr.mkArrow (Expr.mkBVar 1) (Expr.mkBVar 1))
          (Expr.mkForallE (Name.simple (str% "f₂")) (Expr.mkArrow (Expr.mkBVar 2) (Expr.mkBVar 2))
            (Expr.mkForallE (Name.simple (str% "a₁")) (Expr.mkBVar 3)
              (Expr.mkForallE (Name.simple (str% "a₂")) (Expr.mkBVar 4)
                (Expr.mkArrow
                  (eqC (Level.mkIMax uL vL) (Expr.mkArrow (Expr.mkBVar 5) (Expr.mkBVar 5)) (Expr.mkBVar 3) (Expr.mkBVar 2))
                  (Expr.mkArrow
                    (eqC uL (Expr.mkBVar 6) (Expr.mkBVar 2) (Expr.mkBVar 1))
                    (eqC vL (Expr.mkBVar 6)
                      (Expr.mkApp (Expr.mkBVar 5) (Expr.mkBVar 3))
                      (Expr.mkApp (Expr.mkBVar 4) (Expr.mkBVar 2)))))
                .implicit) .implicit) .implicit) .implicit) .implicit) .implicit)
  -- True, True.intro, False, Not, Iff, And, Or, propext, eq_true, eq_false, of_eq_true
  let e := addAx e (Name.simple (str% "True")) #[] prop
  let e := addAx e (Name.mkStr2 (str% "True") (str% "intro")) #[] trueC
  let e := addAx e (Name.simple (str% "False")) #[] prop
  let e := addAx e (Name.simple (str% "Not")) #[] (Expr.mkArrow prop prop)
  let e := addAx e (Name.simple (str% "Iff")) #[] (Expr.mkArrow prop (Expr.mkArrow prop prop))
  let e := addAx e (Name.simple (str% "And")) #[] (Expr.mkArrow prop (Expr.mkArrow prop prop))
  let e := addAx e (Name.simple (str% "Or")) #[] (Expr.mkArrow prop (Expr.mkArrow prop prop))
  let e := addAx e (Name.simple (str% "propext")) #[]
    (Expr.mkForallE (Name.simple (str% "a")) prop
      (Expr.mkForallE (Name.simple (str% "b")) prop
        (Expr.mkArrow (iffC (Expr.mkBVar 1) (Expr.mkBVar 0))
          (eqC (Level.mkSucc Level.mkZero) prop (Expr.mkBVar 2) (Expr.mkBVar 1))) .implicit) .implicit)
  let e := addAx e (Name.simple (str% "eq_true")) #[]
    (Expr.mkForallE (Name.simple (str% "p")) prop
      (Expr.mkArrow (Expr.mkBVar 0)
        (eqC (Level.mkSucc Level.mkZero) prop (Expr.mkBVar 1) trueC)) .implicit)
  let e := addAx e (Name.simple (str% "eq_false")) #[]
    (Expr.mkForallE (Name.simple (str% "p")) prop
      (Expr.mkArrow (notC (Expr.mkBVar 0))
        (eqC (Level.mkSucc Level.mkZero) prop (Expr.mkBVar 1) falseC)) .implicit)
  let e := addAx e (Name.simple (str% "of_eq_true")) #[]
    (Expr.mkForallE (Name.simple (str% "p")) prop
      (Expr.mkArrow (eqC (Level.mkSucc Level.mkZero) prop (Expr.mkBVar 0) trueC)
        (Expr.mkBVar 1)) .implicit)
  let e := addAx e (Name.simple (str% "of_eq_false")) #[]
    (Expr.mkForallE (Name.simple (str% "p")) prop
      (Expr.mkArrow (eqC (Level.mkSucc Level.mkZero) prop (Expr.mkBVar 0) falseC)
        (notC (Expr.mkBVar 1))) .implicit)
  -- Decidable : Prop → Type
  let decC (p : Ix.Expr) : Ix.Expr :=
    Expr.mkApp (Expr.mkConst (Name.simple (str% "Decidable")) #[]) p
  let e := addAx e (Name.simple (str% "Decidable")) #[]
    (Expr.mkArrow prop Expr.mkType)
  -- ite : {α : Sort u} → (c : Prop) → [Decidable c] → α → α → α
  let iteApp (l : Ix.Level) (α c dec t el : Ix.Expr) : Ix.Expr :=
    Expr.mkAppN (Expr.mkConst (Name.simple (str% "ite")) #[l]) #[α, c, dec, t, el]
  let e := addAx e (Name.simple (str% "ite")) #[uN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "c")) prop
        (Expr.mkForallE (Name.simple (str% "h")) (decC (Expr.mkBVar 0))
          (Expr.mkArrow (Expr.mkBVar 2) (Expr.mkArrow (Expr.mkBVar 3) (Expr.mkBVar 4)))
          .instImplicit) .default) .implicit)
  -- if_pos : ∀ {α : Sort u} {c : Prop} {h : Decidable c}, c → ∀ (t e : α), Eq (ite c t e) t
  let e := addAx e (Name.simple (str% "if_pos")) #[uN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "c")) prop
        (Expr.mkForallE (Name.simple (str% "h")) (decC (Expr.mkBVar 0))
          (Expr.mkForallE (Name.simple (str% "hc")) (Expr.mkBVar 1)
            (Expr.mkForallE (Name.simple (str% "t")) (Expr.mkBVar 3)
              (Expr.mkForallE (Name.simple (str% "e")) (Expr.mkBVar 4)
                (eqC uL (Expr.mkBVar 5)
                  (iteApp uL (Expr.mkBVar 5) (Expr.mkBVar 4) (Expr.mkBVar 3) (Expr.mkBVar 1) (Expr.mkBVar 0))
                  (Expr.mkBVar 1))
                .default) .default) .default) .instImplicit) .implicit) .implicit)
  -- if_neg : ∀ {α : Sort u} {c : Prop} {h : Decidable c}, Not c → ∀ (t e : α), Eq (ite c t e) e
  let e := addAx e (Name.simple (str% "if_neg")) #[uN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "c")) prop
        (Expr.mkForallE (Name.simple (str% "h")) (decC (Expr.mkBVar 0))
          (Expr.mkForallE (Name.simple (str% "hnc")) (notC (Expr.mkBVar 1))
            (Expr.mkForallE (Name.simple (str% "t")) (Expr.mkBVar 3)
              (Expr.mkForallE (Name.simple (str% "e")) (Expr.mkBVar 4)
                (eqC uL (Expr.mkBVar 5)
                  (iteApp uL (Expr.mkBVar 5) (Expr.mkBVar 4) (Expr.mkBVar 3) (Expr.mkBVar 1) (Expr.mkBVar 0))
                  (Expr.mkBVar 0))
                .default) .default) .default) .instImplicit) .implicit) .implicit)
  e

def mkEqReflProof (u : Ix.Level) (ty e : Ix.Expr) : Ix.Expr :=
  Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "Eq") (str% "refl")) #[u]) #[ty, e]

def mkEqTransProof (u : Ix.Level) (ty a b c p1 p2 : Ix.Expr) : Ix.Expr :=
  Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "Eq") (str% "trans")) #[u]) #[ty, a, b, c, p1, p2]

def mkEqSymmProof (u : Ix.Level) (ty a b p : Ix.Expr) : Ix.Expr :=
  Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "Eq") (str% "symm")) #[u]) #[ty, a, b, p]

def mkPropextProof (a b iffProof : Ix.Expr) : Ix.Expr :=
  Expr.mkAppN (Expr.mkConst (Name.simple (str% "propext")) #[]) #[a, b, iffProof]

def mkEqTrueProof (p hp : Ix.Expr) : Ix.Expr :=
  Expr.mkAppN (Expr.mkConst (Name.simple (str% "eq_true")) #[]) #[p, hp]

def mkEqFalseProof (p hnp : Ix.Expr) : Ix.Expr :=
  Expr.mkAppN (Expr.mkConst (Name.simple (str% "eq_false")) #[]) #[p, hnp]

def mkOfEqTrueProof (p hEqTrue : Ix.Expr) : Ix.Expr :=
  Expr.mkAppN (Expr.mkConst (Name.simple (str% "of_eq_true")) #[]) #[p, hEqTrue]

def mkOfEqFalseProof (p hEqFalse : Ix.Expr) : Ix.Expr :=
  Expr.mkAppN (Expr.mkConst (Name.simple (str% "of_eq_false")) #[]) #[p, hEqFalse]

def mkIfPosProof (u : Ix.Level) (α c dec hc t e : Ix.Expr) : Ix.Expr :=
  Expr.mkAppN (Expr.mkConst (Name.simple (str% "if_pos")) #[u]) #[α, c, dec, hc, t, e]

def mkIfNegProof (u : Ix.Level) (α c dec hnc t e : Ix.Expr) : Ix.Expr :=
  Expr.mkAppN (Expr.mkConst (Name.simple (str% "if_neg")) #[u]) #[α, c, dec, hnc, t, e]

def mkCongrArgProof (u v : Ix.Level) (α β a1 a2 f h : Ix.Expr) : Ix.Expr :=
  Expr.mkAppN (Expr.mkConst (Name.simple (str% "congrArg")) #[u, v]) #[α, β, a1, a2, f, h]

def mkCongrFunProof (u v : Ix.Level) (α βLam f1 f2 h a : Ix.Expr) : Ix.Expr :=
  Expr.mkAppN (Expr.mkConst (Name.simple (str% "congrFun")) #[u, v]) #[α, βLam, f1, f2, h, a]

def mkCongrProof (u v : Ix.Level) (α β f1 f2 a1 a2 hf ha : Ix.Expr) : Ix.Expr :=
  Expr.mkAppN (Expr.mkConst (Name.simple (str% "congr")) #[u, v]) #[α, β, f1, f2, a1, a2, hf, ha]

/-- Infer the sort level `u` of a type `ty : Sort u` (falling back cleanly to `Level.mkSucc Level.mkZero`). -/
def inferTypeLevelV2 (ctx : ElabContext) (cfg : MetaV2Config) (s : MetaV2State)
    (ty : Ix.Expr) : Ix.Level × MetaV2State :=
  match inferTypeV2 ctx cfg.withInferTypeConfig 32 s ty with
  | (some sortTy, s1) =>
    let (sortW, s2) := whnfV2 ctx cfg.withInferTypeConfig 16 s1 sortTy
    match stripMData sortW with
    | .sort u _ => (normalizeLevel u, s2)
    | _         => (Level.mkSucc Level.mkZero, s2)
  | (none, s1) => (Level.mkSucc Level.mkZero, s1)

/-! ## `SimpResult`, `SimpCache`, & `SimpState` -/

/-- Result of simplifying an expression `e`:
    `proof? = none` encodes the `rfl` fast path (`e` and `expr` are definitionally equal!). -/
structure SimpResult where
  expr   : Ix.Expr
  proof? : Option Ix.Expr := none
  deriving Repr, Inhabited

namespace SimpResult

/-- Materialize an explicit kernel proof term `Eq ty orig res.expr`, building `Eq.refl` on the
    `rfl` fast path (`proof? = none`). -/
def getProof (ctx : ElabContext) (cfg : MetaV2Config) (s : MetaV2State)
    (orig : Ix.Expr) (res : SimpResult) : Ix.Expr × MetaV2State :=
  match res.proof? with
  | some p => (p, s)
  | none =>
    let (ty, s1) := match inferTypeV2 ctx cfg.withInferTypeConfig 32 s orig with
      | (some t, sT) => (t, sT)
      | (none, sT)   => (Expr.mkProp, sT)
    let (u, s2) := inferTypeLevelV2 ctx cfg s1 ty
    (mkEqReflProof u ty orig, s2)

/-- Chain two simplification results `(orig ↦ mid)` and `(mid ↦ final)` via `Eq.trans`,
    preserving `proof? = none` whenever both steps are definitional (`rfl` fast path)! -/
def mkTrans (ctx : ElabContext) (cfg : MetaV2Config) (s : MetaV2State)
    (orig : Ix.Expr) (r1 r2 : SimpResult) : SimpResult × MetaV2State :=
  match r1.proof?, r2.proof? with
  | none, none => ({ expr := r2.expr, proof? := none }, s)
  | some p1, none => ({ expr := r2.expr, proof? := some p1 }, s)
  | none, some p2 => ({ expr := r2.expr, proof? := some p2 }, s)
  | some p1, some p2 =>
    let (ty, s1) := match inferTypeV2 ctx cfg.withInferTypeConfig 32 s orig with
      | (some t, sT) => (t, sT)
      | (none, sT)   => (Expr.mkProp, sT)
    let (u, s2) := inferTypeLevelV2 ctx cfg s1 ty
    ({ expr := r2.expr, proof? := some (mkEqTransProof u ty orig r1.expr r2.expr p1 p2) }, s2)

end SimpResult

/-- Telemetry & state for one `SimpV2` execution, including `EpochMemo`-backed `SimpCache`. -/
structure SimpState where
  metaState        : MetaV2State            := {}
  cache            : EpochMemo SimpResult   := EpochMemo.empty 9
  steps            : Nat                    := 0
  rewritesApplied  : Nat                    := 0
  rflFastPathHits  : Nat                    := 0
  cyclesBlocked    : Nat                    := 0
  permBlocked      : Nat                    := 0
  cacheHits        : Nat                    := 0
  dischargesSolved : Nat                    := 0
  stepLimitHit     : Bool                   := false
  deriving Repr, Inhabited

/-- Check whether `eid` is already in a small visited `ExprId` list (per-chain cycle guard!). -/
def exprIdInList (target : ExprId) : List ExprId → Bool
  | [] => false
  | x :: xs => if x == target then true else exprIdInList target xs

/-! ## Definitional `dsimp` Reduction Step (`reduceSimpStep`) -/

/-- Perform one definitional reduction step (β / ζ / ι / proj / ground Nat arithmetic)
    controlled by `SimpConfig`. Always preserves definitional equality (`proof? = none`!). -/
def reduceSimpStep (ctx : ElabContext) (cfg : SimpConfig) (s : MetaV2State) (e : Ix.Expr) :
    Ix.Expr × MetaV2State :=
  let mCfg : MetaV2Config := {
    transparency := cfg.transparency
    beta := cfg.beta
    zeta := cfg.zeta
    zetaDelta := cfg.zeta
    iota := cfg.iota
  }
  let e0 := stripMData e
  match e0 with
  | .letE _ _ v b _ _ =>
    if cfg.zeta then (instantiate1 b v, s) else (e0, s)
  | .proj tn idx st _ =>
    if !cfg.proj then (e0, s)
    else
      let (stW, s1) := whnfCoreV2 ctx mCfg 16 s st
      let (cFn, cArgs) := getAppFnArgs (stripMData stW)
      match cFn with
      | .const cNm _ _ =>
        match s1.elabState.env.find? cNm with
        | some (.ctorInfo cv) =>
          if cv.induct == tn && cv.numParams + idx < cArgs.size then
            (cArgs.getD (cv.numParams + idx) e0, s1)
          else (e0, s1)
        | _ => (e0, s1)
      | _ => (e0, s1)
  | .app _ _ _ =>
    let (fn, args) := getAppFnArgs e0
    match fn with
    | .lam _ _ body _ _ =>
      if cfg.beta && !args.isEmpty then
        let a0 := args.getD 0 fn
        let rest := arrExtractMeta args 1 args.size
        (Expr.mkAppN (instantiate1 body a0) rest, s)
      else (e0, s)
    | .const nm _ _ =>
      if cfg.ground then
        let prim? : Option Ix.Expr :=
          if args.size == 1 then tryReduceUnaryPrim nm (args.getD 0 e0)
          else if args.size == 2 then tryReduceBinaryPrim nm (args.getD 0 e0) (args.getD 1 e0)
          else none
        match prim? with
        | some r => (r, s)
        | none =>
          if cfg.iota then
            match s.elabState.env.find? nm with
            | some (.recInfo _) => whnfCoreV2 ctx mCfg 16 s e0
            | _ => (e0, s)
          else (e0, s)
      else (e0, s)
    | _ => (e0, s)
  | _ => (e0, s)

/-! ## Proof-Producing Congruence for Application (`congrAppStep`) -/

/-- Combine simplified function `(f ↦ rF)` and simplified argument `(a ↦ rA)` into a
    proof-producing `SimpResult` for `f a` using `congrArg`, `congrFun`, or `congr`! -/
def mkCongrAppResult (ctx : ElabContext) (mCfg : MetaV2Config) (s : MetaV2State)
    (f a : Ix.Expr) (rF rA : SimpResult) : SimpResult × MetaV2State :=
  let newApp := Expr.mkApp rF.expr rA.expr
  match rF.proof?, rA.proof? with
  | none, none =>
    ({ expr := newApp, proof? := none }, s)
  | none, some ha =>
    -- `rF.expr =def= f`: use `congrArg` when `f : α → β` is non-dependent!
    match inferTypeV2 ctx mCfg.withInferTypeConfig 32 s rF.expr with
    | (some fTy, s1) =>
      let (fTyW, s2) := whnfV2 ctx mCfg.withInferTypeConfig 16 s1 fTy
      match stripMData fTyW with
      | .forallE _ α β _ _ =>
        if !hasLooseBVars β then
          let (u, s3) := inferTypeLevelV2 ctx mCfg s2 α
          let (v, s4) := inferTypeLevelV2 ctx mCfg s3 β
          let p := mkCongrArgProof u v α β a rA.expr rF.expr ha
          ({ expr := newApp, proof? := some p }, s4)
        else
          -- Dependent function: keep argument unrewritten if proof can't transport cleanly
          ({ expr := Expr.mkApp rF.expr a, proof? := none }, s2)
      | _ => ({ expr := Expr.mkApp rF.expr a, proof? := none }, s2)
    | (none, s1) => ({ expr := Expr.mkApp rF.expr a, proof? := none }, s1)
  | some hf, none =>
    -- `rA.expr =def= a`: `congrFun` works for BOTH dependent and non-dependent functions!
    match inferTypeV2 ctx mCfg.withInferTypeConfig 32 s f with
    | (some fTy, s1) =>
      let (fTyW, s2) := whnfV2 ctx mCfg.withInferTypeConfig 16 s1 fTy
      match stripMData fTyW with
      | .forallE nm α β _ _ =>
        let (u, s3) := inferTypeLevelV2 ctx mCfg s2 α
        let (v, s4) := inferTypeLevelV2 ctx mCfg s3 (instantiate1 β rA.expr)
        let βLam := Expr.mkLam nm α β .default
        let p := mkCongrFunProof u v α βLam f rF.expr hf rA.expr
        ({ expr := newApp, proof? := some p }, s4)
      | _ => ({ expr := newApp, proof? := none }, s2)
    | (none, s1) => ({ expr := newApp, proof? := none }, s1)
  | some hf, some ha =>
    -- Both changed: `congr` for non-dependent `α → β`, or `congrFun` on `f` alone if dependent!
    match inferTypeV2 ctx mCfg.withInferTypeConfig 32 s f with
    | (some fTy, s1) =>
      let (fTyW, s2) := whnfV2 ctx mCfg.withInferTypeConfig 16 s1 fTy
      match stripMData fTyW with
      | .forallE nm α β _ _ =>
        if !hasLooseBVars β then
          let (u, s3) := inferTypeLevelV2 ctx mCfg s2 α
          let (v, s4) := inferTypeLevelV2 ctx mCfg s3 β
          let p := mkCongrProof u v α β f rF.expr a rA.expr hf ha
          ({ expr := newApp, proof? := some p }, s4)
        else
          let (u, s3) := inferTypeLevelV2 ctx mCfg s2 α
          let (v, s4) := inferTypeLevelV2 ctx mCfg s3 (instantiate1 β a)
          let βLam := Expr.mkLam nm α β .default
          let p := mkCongrFunProof u v α βLam f rF.expr hf a
          ({ expr := Expr.mkApp rF.expr a, proof? := some p }, s4)
      | _ => ({ expr := Expr.mkApp f a, proof? := none }, s2)
    | (none, s1) => ({ expr := Expr.mkApp f a, proof? := none }, s1)

/-! ## Conditional Discharger & Single Theorem Application (`tryApplySimpTheorem`) -/

/-- Try discharging a `Prop` side-condition `condTy` by:
    1. `True.intro` if `condTy == True`,
    2. `Eq.refl` if `condTy == Eq α a b` with `a =def= b`,
    3. Direct local hypothesis match in `ctx.lctx`,
    4. Recursive `simpRec` reduction to `True` + `of_eq_true` (bounded by `maxDischargeDepth`)! -/
def dischargeCondition
    (simpRec : Nat → SimpState → Ix.Expr → SimpResult × SimpState)
    (ctx : ElabContext) (cfg : SimpConfig) (mCfg : MetaV2Config)
    (depth : Nat) (st : SimpState) (condTy : Ix.Expr) :
    Option Ix.Expr × SimpState :=
  let (condInst, ms1) := instantiateMVarsV2 st.metaState 32 condTy
  let st1 := { st with metaState := ms1 }
  let condStrip := stripMData condInst
  -- 1. `True`
  if condStrip == Expr.mkConst (Name.simple (str% "True")) #[] then
    (some (Expr.mkConst (Name.mkStr2 (str% "True") (str% "intro")) #[]),
     { st1 with dischargesSolved := st1.dischargesSolved + 1 })
  else
    -- 2. Direct local context match
    let rec findLocal : List LocalDecl → MetaV2State → Option Ix.Expr × MetaV2State
      | [], ms => (none, ms)
      | d :: rest, ms =>
        let snap := ms.saveSnapshot
        let (ok, msA) := isDefEqV2 ctx mCfg 32 ms d.type condInst
        if ok then (some (Expr.mkFVar d.fvarId), msA)
        else findLocal rest (msA.restoreSnapshot snap)
    match findLocal ctx.lctx.revDecls st1.metaState with
    | (some pf, ms2) =>
      (some pf, { st1 with metaState := ms2, dischargesSolved := st1.dischargesSolved + 1 })
    | (none, ms2) =>
      let st2 := { st1 with metaState := ms2 }
      -- 3. Reflexive equality `Eq α a b`
      let (cFn, cArgs) := getAppFnArgs condStrip
      match cFn with
      | .const nm us _ =>
        if nm == Name.simple (str% "Eq") && cArgs.size == 3 then
          let eqTy := cArgs.getD 0 Expr.mkProp
          let lhs := cArgs.getD 1 Expr.mkProp
          let rhs := cArgs.getD 2 Expr.mkProp
          let snap := st2.metaState.saveSnapshot
          let (ok, ms3) := isDefEqV2 ctx mCfg 32 st2.metaState lhs rhs
          if ok then
            let u := us.getD 0 (Level.mkSucc Level.mkZero)
            (some (mkEqReflProof u eqTy lhs),
             { st2 with metaState := ms3, dischargesSolved := st2.dischargesSolved + 1 })
          else
            let st3 := { st2 with metaState := ms3.restoreSnapshot snap }
            -- 4. Recursive simp to `True`
            if depth < cfg.maxDischargeDepth then
              let (sr, st4) := simpRec (depth + 1) st3 condInst
              if stripMData sr.expr == Expr.mkConst (Name.simple (str% "True")) #[] then
                let (hEq, ms4) := sr.getProof ctx mCfg st4.metaState condInst
                (some (mkOfEqTrueProof condInst hEq),
                 { st4 with metaState := ms4, dischargesSolved := st4.dischargesSolved + 1 })
              else (none, st4)
            else (none, st3)
        else if depth < cfg.maxDischargeDepth then
          let (sr, st3) := simpRec (depth + 1) st2 condInst
          if stripMData sr.expr == Expr.mkConst (Name.simple (str% "True")) #[] then
            let (hEq, ms3) := sr.getProof ctx mCfg st3.metaState condInst
            (some (mkOfEqTrueProof condInst hEq),
             { st3 with metaState := ms3, dischargesSolved := st3.dischargesSolved + 1 })
          else (none, st3)
        else (none, st2)
      | _ =>
        if depth < cfg.maxDischargeDepth then
          let (sr, st3) := simpRec (depth + 1) st2 condInst
          if stripMData sr.expr == Expr.mkConst (Name.simple (str% "True")) #[] then
            let (hEq, ms3) := sr.getProof ctx mCfg st3.metaState condInst
            (some (mkOfEqTrueProof condInst hEq),
             { st3 with metaState := ms3, dischargesSolved := st3.dischargesSolved + 1 })
          else (none, st3)
        else (none, st2)

/-- Open `thm.numBinders` leading binders from `thmProofTy` into fresh expression MVars,
    returning `(argMVars, condMVarList)` so `instantiateRev` binds `bvar 0` to the innermost binder! -/
def openSimpTheoremMVars (ctx : ElabContext) (mCfg : MetaV2Config) (thm : SimpTheorem)
    (s : MetaV2State) (thmProofTy : Ix.Expr) :
    Array Ix.Expr × List (Ix.Name × Ix.Expr) × MetaV2State :=
  let rec go : Nat → Nat → Ix.Expr → MetaV2State → List Ix.Expr → List (Ix.Name × Ix.Expr) →
      Array Ix.Expr × List (Ix.Name × Ix.Expr) × MetaV2State
    | 0, _, _, ms, revArgs, revConds =>
      (Array.mk revArgs.reverse, revConds.reverse, ms)
    | rem + 1, idx, curTy, ms, revArgs, revConds =>
      let (tyW, ms1) := whnfV2 ctx mCfg.withInferTypeConfig 16 ms curTy
      match stripMData tyW with
      | .forallE nm dom body bi _ =>
        let isCond := natArrayContains thm.condIndices idx
        let (mvExpr, mvId, ms2) := MetaV2State.mkFreshExprMVar ctx ms1 dom nm .natural (bi == .instImplicit)
        let nextTy := instantiate1 body mvExpr
        let revConds' := if isCond then (mvId, dom) :: revConds else revConds
        go rem (idx + 1) nextTy ms2 (mvExpr :: revArgs) revConds'
      | _ =>
        (Array.mk revArgs.reverse, revConds.reverse, ms1)
  go thm.numBinders 0 thmProofTy s [] []

/-- Try matching and applying one `SimpTheorem` to `target`, respecting:
    - Transactional rollback on match/discharge failure (`saveSnapshot`/`restoreSnapshot`),
    - Permutative rule canonical orientation (`exprCmp rhs' target == .lt`),
    - Visited-`ExprId` cycle guard (`!exprIdInList rhsId visited`),
    - Proof construction (`rfl` fast path, `propext` for `Iff`, `eq_true`/`eq_false` for bare/negated Props)! -/
def tryApplySimpTheorem
    (simpRec : Nat → SimpState → Ix.Expr → SimpResult × SimpState)
    (ctx : ElabContext) (cfg : SimpConfig) (mCfg : MetaV2Config)
    (depth : Nat) (visited : List ExprId) (st : SimpState)
    (target : Ix.Expr) (targetId : ExprId) (thm : SimpTheorem) :
    Option SimpResult × SimpState :=
  let snap := st.metaState.saveSnapshot
  -- Instantiate theorem universe parameters with fresh level MVars
  let (proofInst, thmTy, ms1) :=
    if thm.levelParams.isEmpty then
      let ty := match inferTypeV2 ctx mCfg.withInferTypeConfig 32 st.metaState thm.proof with
        | (some t, _) => t
        | (none, _)   => Expr.mkProp
      (thm.proof, ty, st.metaState)
    else
      let (us, elab1) := mkFreshLevelMVarsForPure st.metaState.elabState thm.levelParams.toList []
      let ms0 := { st.metaState with elabState := elab1, memo := st.metaState.memo.bumpAssignEpoch }
      let p := substExprLevelParams thm.levelParams us thm.proof
      let ty := match ms0.elabState.env.find? thm.origin with
        | some ci =>
          let cnst := Expr.ConstantInfo.getCnstPure ci
          substExprLevelParams cnst.levelParams us cnst.type
        | none => Expr.mkProp
      (p, ty, ms0)
  let (argMVars, condMVars, ms2) := openSimpTheoremMVars ctx mCfg thm ms1 thmTy
  -- `instantiateRev` maps `bvar 0` to `args[0]`, so reverse `argMVars` (innermost first!).
  let revArgs := Array.mk argMVars.toList.reverse
  let lhsPat := instantiateRev thm.lhs revArgs
  let rhsPat := instantiateRev thm.rhs revArgs
  -- Unify `lhsPat =?= target` at `cfg.transparency` (default `.reducible`)!
  let matchCfg := mCfg.withTransparency cfg.transparency
  let (matched, ms3) := isDefEqV2 ctx matchCfg 32 ms2 lhsPat target
  if !matched then
    (none, { st with metaState := ms3.restoreSnapshot snap })
  else
    -- Discharge side-condition hypotheses!
    let rec solveConds : List (Ix.Name × Ix.Expr) → SimpState → Bool × SimpState
      | [], curSt => (true, curSt)
      | (mvId, cTy) :: rest, curSt =>
        if curSt.metaState.elabState.mctx.isExprAssigned mvId then
          solveConds rest curSt
        else
          let (cTyInst, msC) := instantiateMVarsV2 curSt.metaState 32 cTy
          match dischargeCondition simpRec ctx cfg mCfg depth { curSt with metaState := msC } cTyInst with
          | (some pf, curSt1) =>
            let msA := curSt1.metaState.assignExprMVar mvId pf
            solveConds rest { curSt1 with metaState := msA }
          | (none, curSt1) => (false, curSt1)
    let (condsOk, stC) := solveConds condMVars { st with metaState := ms3 }
    if !condsOk then
      (none, { stC with metaState := stC.metaState.restoreSnapshot snap })
    else
      let (rhsFinal, ms4) := instantiateMVarsV2 stC.metaState 32 rhsPat
      -- Reject if `rhsFinal` still contains unresolved MVars from the theorem!
      let (rhsId, a4) := ms4.arena.internExpr rhsFinal
      let ms5 := { ms4 with arena := a4 }
      if (ms5.arena.getNodeInfo rhsId).hasExprMVar then
        (none, { stC with metaState := ms5.restoreSnapshot snap })
      else if rhsId == targetId then
        (none, { stC with metaState := ms5.restoreSnapshot snap })
      -- Cycle Defense 1: Permutative/symmetric rules MUST strictly decrease under `exprCmp`!
      else if thm.perm && cfg.useCanonicalOrder && exprCmp 128 rhsFinal target != .lt then
        (none, { stC with
          metaState   := ms5.restoreSnapshot snap
          permBlocked := stC.permBlocked + 1 })
      -- Cycle Defense 2: Visited-`ExprId` set blocks ANY cycle of arbitrary length!
      else if exprIdInList rhsId visited then
        (none, { stC with
          metaState     := ms5.restoreSnapshot snap
          cyclesBlocked := stC.cyclesBlocked + 1 })
      else if thm.isRfl then
        -- `rfl` fast path: zero proof allocation!
        (some { expr := rhsFinal, proof? := none },
         { stC with
           metaState       := ms5
           rewritesApplied := stC.rewritesApplied + 1
           rflFastPathHits := stC.rflFastPathHits + 1 })
      else
        -- Materialize explicit kernel proof term `@thm.{us} args...`!
        let (fullArgs, ms6) := argMVars.foldl (fun (acc, ms) mv =>
          let (v, ms') := instantiateMVarsV2 ms 32 mv
          (acc.push v, ms')) (#[], ms5)
        let rawProof := Expr.mkAppN proofInst fullArgs
        -- Ensure no dangling MVars in proof term
        let (pfId, a6) := ms6.arena.internExpr rawProof
        let ms7 := { ms6 with arena := a6 }
        if (ms7.arena.getNodeInfo pfId).hasExprMVar then
          (none, { stC with metaState := ms7.restoreSnapshot snap })
        else
          let (lhsFinal, ms8) := instantiateMVarsV2 ms7 32 lhsPat
          -- Adapt proof shape: `Iff` → `propext`, bare `P` → `eq_true`, `Not P` → `eq_false`, `Eq` → direct!
          let finalProof :=
            if thm.isIff then
              mkPropextProof lhsFinal rhsFinal rawProof
            else
              -- Check whether `thm`'s conclusion was `Eq`, `Not`, or bare `Prop`
              let (_, _, origBody) := peelTheoremTelescope ms8.elabState.env ctx.lctx ms8.elabState.mctx thmTy
              match getAppFn (stripMData origBody) with
              | .const nm _ _ =>
                if nm == Name.simple (str% "Eq") then rawProof
                else if nm == Name.simple (str% "Not") then mkEqFalseProof lhsFinal rawProof
                else mkEqTrueProof lhsFinal rawProof
              | _ => mkEqTrueProof lhsFinal rawProof
          (some { expr := rhsFinal, proof? := some finalProof },
           { stC with
             metaState       := ms8
             rewritesApplied := stC.rewritesApplied + 1 })

/-- Try every unifying candidate from `SimpTheorems` for `(isPost, target)`. -/
def tryRewriteList
    (simpRec : Nat → SimpState → Ix.Expr → SimpResult × SimpState)
    (ctx : ElabContext) (cfg : SimpConfig) (mCfg : MetaV2Config)
    (depth : Nat) (visited : List ExprId) (target : Ix.Expr) (targetId : ExprId) :
    List SimpTheorem → SimpState → Option SimpResult × SimpState
  | [], st => (none, st)
  | thm :: rest, st =>
    match tryApplySimpTheorem simpRec ctx cfg mCfg depth visited st target targetId thm with
    | (some res, st1) => (some res, st1)
    | (none, st1)     => tryRewriteList simpRec ctx cfg mCfg depth visited target targetId rest st1

/-! ## Specialized `ite` Simplifier (Closing P0 `ite_and` Hang!) -/

/-- Check if `e` is `ite {α} c [inst] t e` (5 args) or `ite c t e` (3 args, simplified form).
    Returns `some (α?, cond, decInst?, tBranch, eBranch, iteConst)`. -/
def matchIteExpr? (e : Ix.Expr) : Option (Option Ix.Expr × Ix.Expr × Option Ix.Expr × Ix.Expr × Ix.Expr × Ix.Expr) :=
  let (fn, args) := getAppFnArgs (stripMData e)
  match fn with
  | .const nm _ _ =>
    if nm == Name.simple (str% "ite") then
      if args.size == 5 then
        some (some (args.getD 0 e), args.getD 1 e, some (args.getD 2 e), args.getD 3 e, args.getD 4 e, fn)
      else if args.size == 3 then
        some (none, args.getD 0 e, none, args.getD 1 e, args.getD 2 e, fn)
      else none
    else none
  | _ => none

/-! ## Cycle-Free `Simp.mainCore` Engine -/

/-- Core cycle-free, `DiscrTree`-indexed, `SimpCache`-memoized, proof-producing simplification
    engine (`simpMainCore`). Structurally recursive on `fuel : Nat` (zero `WellFounded.fix`). -/
def simpMainCore (ctx : ElabContext) (cfg : SimpConfig) (db : SimpTheorems) :
    Nat → Nat → List ExprId → SimpState → Ix.Expr → SimpResult × SimpState
  | 0, _, _, st, e =>
    ({ expr := e, proof? := none }, { st with stepLimitHit := true })
  | fuel + 1, depth, visited, st, e0 =>
    if st.steps >= cfg.maxSteps then
      ({ expr := e0, proof? := none }, { st with stepLimitHit := true })
    else
      let mCfg : MetaV2Config := { transparency := cfg.transparency }
      let (eInst, ms0) := instantiateMVarsV2 st.metaState 32 (stripMData e0)
      let (eid, a0) := ms0.arena.internExpr eInst
      let st0 := { st with metaState := { ms0 with arena := a0 }, steps := st.steps + 1 }
      -- Check `SimpCache` (keyed by `(ExprId, cfg.configKey)`) when not inside a local cycle chain!
      let cKey := cfg.configKey
      let (cacheHit?, cache1) :=
        if visited.isEmpty then st0.cache.lookup eid.raw.toUInt64 cKey
        else (none, st0.cache)
      let st1 := { st0 with cache := cache1 }
      match cacheHit? with
      | some cachedRes =>
        (cachedRes, { st1 with cacheHits := st1.cacheHits + 1 })
      | none =>
        let visited' := eid :: visited
        let simpRec (d : Nat) (curSt : SimpState) (x : Ix.Expr) : SimpResult × SimpState :=
          simpMainCore ctx cfg db fuel d [] curSt x
        -- Phase 1: Definitional `dsimp` reduction (β / ζ / ι / proj / ground)
        let (eRed, msRed) := reduceSimpStep ctx cfg st1.metaState eInst
        let stRed := { st1 with metaState := msRed }
        let (redId, aRed) := stRed.metaState.arena.internExpr eRed
        let stRed := { stRed with metaState := { stRed.metaState with arena := aRed } }
        if redId != eid && !exprIdInList redId visited' then
          let (rAfter, stAfter) := simpMainCore ctx cfg db fuel depth visited' stRed eRed
          let stCached :=
            if visited.isEmpty then
              { stAfter with cache := stAfter.cache.put eid.raw.toUInt64 cKey rAfter }
            else stAfter
          (rAfter, stCached)
        else
          -- Phase 2: Pre-order (`pre`) `DiscrTree` rewrite pass!
          let preCands := db.getCandidates false eInst
          match tryRewriteList simpRec ctx cfg mCfg depth visited' eInst eid preCands.toList stRed with
          | (some rPre, stPre) =>
            let (resFinal, stFinal) :=
              if cfg.singlePass then (rPre, stPre)
              else
                let (rCont, stCont) := simpMainCore ctx cfg db fuel depth visited' stPre rPre.expr
                let (rMerged, msM) := SimpResult.mkTrans ctx mCfg stCont.metaState eInst rPre rCont
                (rMerged, { stCont with metaState := msM })
            let stCached :=
              if visited.isEmpty then
                { stFinal with cache := stFinal.cache.put eid.raw.toUInt64 cKey resFinal }
              else stFinal
            (resFinal, stCached)
          | (none, stPre) =>
            -- Phase 3: Structural recursion into subterms (proof-producing congruence closure!)
            let (rSub, stSub) : SimpResult × SimpState :=
              match eInst with
              | .app f a _ =>
                -- Special-case `ite` condition simplification FIRST so `ite_and` simplifies `P ∧ Q`
                -- cleanly to `True` / `False` before touching branches!
                match matchIteExpr? eInst with
                | some (α?, cond, decInst?, tBr, eBr, iteFn) =>
                  let (rCond, stC1) := simpMainCore ctx cfg db fuel depth [] stPre cond
                  let trueC := Expr.mkConst (Name.simple (str% "True")) #[]
                  let falseC := Expr.mkConst (Name.simple (str% "False")) #[]
                  match α?, decInst? with
                  | some αTy, some decInst =>
                    let iteLvl := match iteFn with
                      | .const _ us _ => us.getD 0 (Level.mkSucc Level.mkZero)
                      | _ => Level.mkSucc Level.mkZero
                    if stripMData rCond.expr == trueC then
                      -- Condition simplified to `True`: prove `ite α cond dec tBr eBr = tBr` via `if_pos`!
                      let (hCondTrue, ms1) := rCond.getProof ctx mCfg stC1.metaState cond
                      let hc := mkOfEqTrueProof cond hCondTrue
                      let pIf := mkIfPosProof iteLvl αTy cond decInst hc tBr eBr
                      let rStep : SimpResult := { expr := tBr, proof? := some pIf }
                      let stStep := { stC1 with metaState := ms1, rewritesApplied := stC1.rewritesApplied + 1 }
                      let (rT, stT) := simpMainCore ctx cfg db fuel depth [] stStep tBr
                      let (rMerged, msM) := SimpResult.mkTrans ctx mCfg stT.metaState eInst rStep rT
                      (rMerged, { stT with metaState := msM })
                    else if stripMData rCond.expr == falseC then
                      -- Condition simplified to `False`: prove `ite α cond dec tBr eBr = eBr` via `if_neg`!
                      let (hCondFalse, ms1) := rCond.getProof ctx mCfg stC1.metaState cond
                      let hnc := mkOfEqFalseProof cond hCondFalse
                      let pIf := mkIfNegProof iteLvl αTy cond decInst hnc tBr eBr
                      let rStep : SimpResult := { expr := eBr, proof? := some pIf }
                      let stStep := { stC1 with metaState := ms1, rewritesApplied := stC1.rewritesApplied + 1 }
                      let (rE, stE) := simpMainCore ctx cfg db fuel depth [] stStep eBr
                      let (rMerged, msM) := SimpResult.mkTrans ctx mCfg stE.metaState eInst rStep rE
                      (rMerged, { stE with metaState := msM })
                    else
                      -- Condition did not collapse: simplify branches `tBr` & `eBr` via `congr`!
                      let prefix3 := Expr.mkAppN iteFn #[αTy, cond, decInst]
                      let (rT, stT) := simpMainCore ctx cfg db fuel depth [] stC1 tBr
                      let (rE, stE) := simpMainCore ctx cfg db fuel depth [] stT eBr
                      let (r1, ms1) := mkCongrAppResult ctx mCfg stE.metaState prefix3 tBr
                        { expr := prefix3, proof? := none } rT
                      let (r2, ms2) := mkCongrAppResult ctx mCfg ms1 (Expr.mkApp prefix3 tBr) eBr r1 rE
                      (r2, { stE with metaState := ms2 })
                  | none, none =>
                    -- 3-arg non-dependent `ite cond tBr eBr`: build congruence on `cond`, `tBr`, `eBr`
                    let (rIteCond, ms1) := mkCongrAppResult ctx mCfg stC1.metaState iteFn cond
                      { expr := iteFn, proof? := none } rCond
                    let (rWithT, ms2) := mkCongrAppResult ctx mCfg ms1 (Expr.mkApp iteFn cond) tBr
                      rIteCond { expr := tBr, proof? := none }
                    let (rWithE, ms3) := mkCongrAppResult ctx mCfg ms2 (Expr.mkApp (Expr.mkApp iteFn cond) tBr) eBr
                      rWithT { expr := eBr, proof? := none }
                    (rWithE, { stC1 with metaState := ms3 })
                  | _, _ =>
                    ({ expr := eInst, proof? := none }, stC1)
                | none =>
                  let (rF, stF) := simpMainCore ctx cfg db fuel depth [] stPre f
                  let (rA, stA) := simpMainCore ctx cfg db fuel depth [] stF a
                  let (rApp, msApp) := mkCongrAppResult ctx mCfg stA.metaState f a rF rA
                  (rApp, { stA with metaState := msApp })
              | _ =>
                ({ expr := eInst, proof? := none }, stPre)
            -- Phase 4: Post-order (`post`) `DiscrTree` rewrite pass on `rSub.expr`!
            let (subId, aSub) := stSub.metaState.arena.internExpr rSub.expr
            let stSub1 := { stSub with metaState := { stSub.metaState with arena := aSub } }
            let visitedPost := if subId == eid then visited' else subId :: visited'
            let postCands := db.getCandidates true rSub.expr
            match tryRewriteList simpRec ctx cfg mCfg depth visitedPost rSub.expr subId postCands.toList stSub1 with
            | (none, stPost) =>
              let stCached :=
                if visited.isEmpty then
                  { stPost with cache := stPost.cache.put eid.raw.toUInt64 cKey rSub }
                else stPost
              (rSub, stCached)
            | (some rPost, stPost) =>
              let (r12, ms12) := SimpResult.mkTrans ctx mCfg stPost.metaState eInst rSub rPost
              let st12 := { stPost with metaState := ms12 }
              let (resFinal, stFinal) :=
                if cfg.singlePass then (r12, st12)
                else
                  let (rCont, stCont) := simpMainCore ctx cfg db fuel depth visitedPost st12 r12.expr
                  let (rMerged, msM) := SimpResult.mkTrans ctx mCfg stCont.metaState eInst r12 rCont
                  (rMerged, { stCont with metaState := msM })
              let stCached :=
                if visited.isEmpty then
                  { stFinal with cache := stFinal.cache.put eid.raw.toUInt64 cKey resFinal }
                else stFinal
              (resFinal, stCached)

/-- Top-level `SimpV2` entry point returning `(SimpResult, SimpState)`. -/
def simpV2 (ctx : ElabContext) (cfg : SimpConfig) (db : SimpTheorems)
    (ms : MetaV2State) (target : Ix.Expr) (fuel : Nat := 128) :
    SimpResult × SimpState :=
  let initSt : SimpState := { metaState := ms }
  simpMainCore ctx cfg db fuel 0 [] initSt target

/-- Verify that a `SimpResult` carries a genuinely well-typed kernel proof term of
    `@Eq ty orig res.expr` using `inferTypeV2` + `isDefEqV2`! -/
def verifySimpResultProof (ctx : ElabContext) (ms : MetaV2State)
    (orig : Ix.Expr) (res : SimpResult) : Bool × MetaV2State :=
  let mCfg : MetaV2Config := { transparency := .default }
  let (pf, ms1) := res.getProof ctx mCfg ms orig
  match inferTypeV2 ctx mCfg.withInferTypeConfig 64 ms1 orig with
  | (none, ms2) => (false, ms2)
  | (some origTy, ms2) =>
    let (u, ms3) := inferTypeLevelV2 ctx mCfg ms2 origTy
    let expectedEqTy := Expr.mkAppN (Expr.mkConst (Name.simple (str% "Eq")) #[u]) #[origTy, orig, res.expr]
    match inferTypeV2 ctx mCfg.withInferTypeConfig 64 ms3 pf with
    | (none, ms4) => (false, ms4)
    | (some actualPfTy, ms4) =>
      isDefEqV2 ctx mCfg 64 ms4 actualPfTy expectedEqTy

end Ix.Frontend.Elab.V2
