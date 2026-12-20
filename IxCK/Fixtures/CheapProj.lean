import IxCK.Kernel.Checker.CoreFast
import IxCK.Kernel.Checker.CoreFinal
import IxCK.Kernel.TypeChecker

/-! # Projections in the circuit cores

`whnfCoreFinal`/`whnfCoreFast` reduce projections in two modes, and
`isDefEqFinal`/`isDefEqFast` compare them in the order of the official
kernel's `is_def_eq_core` (`cheap_proj` head normalization, `lazy_delta_reduction`
with `try_unfold_proj_app`, `lazy_delta_proj_reduction`). Each case below
runs both circuit cores and the host checker (`Ix.Kernel.whnfCore`,
`Ix.Kernel.isDefEqCore`) on one hand-built environment and asks all three
for the same answer:

* a stuck projection returns its input, not the projection of its reduced
  scrutinee;
* cheap mode reduces a projection's scrutinee by `whnfCore` only;
* a projection function `re := fun self => self.1` unfolds to a λ-headed
  application, which β-reduces to a projection (`Complex.re w`);
* a projection against a constant that unfolds (`try_unfold_proj_app`);
* two projections at one slot whose scrutinees differ only in the field
  not selected (`lazy_delta_proj_reduction`). -/

open Ix.Kernel

namespace Tests.Ix.Kernel.CheapProjFixtures

abbrev E := Expr .source

def key (s : String) : Key .source := .id (.str .anonymous s)
def c (s : String) : E := .const (key s) []
def nv : BinderMeta := .leanNever
def arr (a b : E) : E := .forallE a b nv

def tyA : E := c "A"
def tyC : E := c "C"

def ax (s : String) (ty : E) : ConstantInfo .source := .axiomInfo ⟨key s, [], ty⟩
def defn (s : String) (ty v : E) (h : ReducibilityHint := .regular 1) : ConstantInfo .source :=
  .defnInfo ⟨key s, [], ty⟩ v h

/-- `structure C where (re im : A)`, its constructor and its projection table. -/
def projTbl : ProjTable .source :=
  { structName := key "C", levelParams := [], numParams := 0, ctor := key "C.mk", numFields := 2,
    structSort := .succ .zero, bodies := #[tyA, tyA], guards := [.succ .zero, .succ .zero], off := 0 }

def proj0 (e : E) : E := .proj (key "C") 0 e

def decls : List (ConstantInfo .source) := [
  ax "A" (.sort (.succ .zero)),
  .indInfo ⟨key "C", [], .sort (.succ .zero)⟩ {},
  .ctorInfo ⟨key "C.mk", [], arr tyA (arr tyA tyC)⟩ 0 2,
  .projInfo projTbl,
  ax "x" tyA, ax "a" tyA, ax "b" tyA, ax "d" tyA, ax "z" tyC,
  -- `re := fun self => self.1`, an abbreviation as Lean's projection functions are
  defn "re" (arr tyC tyA) (.lam tyC (proj0 (.bvar 0)) nv) .abbrev,
  -- `S t := C.mk t x`
  defn "S" (arr tyA tyC) (.lam tyA (.app (.app (c "C.mk") (.bvar 0)) (c "x")) nv),
  -- `P t := C.mk a t`, `Q t := C.mk a' t`
  defn "P" (arr tyA tyC) (.lam tyA (.app (.app (c "C.mk") (c "a")) (.bvar 0)) nv),
  defn "Q" (arr tyA tyC) (.lam tyA (.app (.app (c "C.mk") (c "a'")) (.bvar 0)) nv),
  -- `a' := a`, `g := a`
  defn "a'" tyA (c "a"),
  defn "g" tyA (c "a"),
  -- `I t := t`
  defn "I" (arr tyC tyC) (.lam tyC (.bvar 0) nv)
]

def ctx : FinalEnv .source := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie decls) decls.length
def final : FinalTrie .source := mkFinalTrie decls
def env : Env .source := ⟨decls.reverse⟩

def fuel : Nat := 64

/-- `whnfCore` in the two circuit cores and the host, at one `cheap` flag. -/
def whnfCoreAll (cheap : Bool) (e : E) : List (Option E) :=
  [ (match whnfCoreFinal fuel ctx 0 cheap e with | .ok r => some r | .error _ => none),
    (match whnfCoreFast fuel final decls.length 0 cheap e with | .ok r => some r | .error _ => none),
    (match Ix.Kernel.whnfCore .verified env fuel 0 e cheap with | .ok r => some r | .error _ => none) ]

/-- Definitional equality in the two circuit cores and the host. -/
def defEqAll (a b : E) : List (Option Bool) :=
  [ (match isDefEqFinal fuel ctx 0 a b with | .ok r => some r | .error _ => none),
    (match isDefEqFast fuel final decls.length 0 a b with | .ok r => some r | .error _ => none),
    (match Ix.Kernel.isDefEqCore .verified env fuel 0 a b with | .ok r => some r | .error _ => none) ]

def all3 [BEq α] (r : List α) (v : α) : Bool := r == [v, v, v]

/-! ## Stuck projections return their input -/

-- the scrutinee `I z` reduces to the axiom `z`; the projection stays `(I z).1`
#guard all3 (whnfCoreAll false (proj0 (.app (c "I") (c "z")))) (some (proj0 (.app (c "I") (c "z"))))
#guard all3 (whnfCoreAll true (proj0 (.app (c "I") (c "z")))) (some (proj0 (.app (c "I") (c "z"))))
#guard all3 (whnfCoreAll false (proj0 (c "z"))) (some (proj0 (c "z")))

/-! ## Cheap mode reduces the scrutinee by `whnfCore` only -/

-- `S b` is a δ-redex: cheap mode leaves `(S b).1` stuck, full mode reaches `b`
#guard all3 (whnfCoreAll true (proj0 (.app (c "S") (c "b")))) (some (proj0 (.app (c "S") (c "b"))))
#guard all3 (whnfCoreAll false (proj0 (.app (c "S") (c "b")))) (some (c "b"))
-- a β-redex scrutinee fires in both modes
#guard all3 (whnfCoreAll true (proj0 (.app (.lam tyA (.app (.app (c "C.mk") (.bvar 0)) (c "x")) nv) (c "b"))))
  (some (c "b"))

/-! ## A λ-headed projection function (`Complex.re w`) -/

-- `re (S a) =?= re (S a')`: both unfold to `(fun self => self.1) (S _)`, β-reduce to stuck
-- projections, and compare at one slot
#guard all3 (defEqAll (.app (c "re") (.app (c "S") (c "a"))) (.app (c "re") (.app (c "S") (c "a'"))))
  (some true)
#guard all3 (defEqAll (.app (c "re") (.app (c "S") (c "a"))) (.app (c "re") (.app (c "S") (c "b"))))
  (some false)
-- `re (S a) =?= a`: the stuck projection reduces in full once lazy delta has nothing to unfold
#guard all3 (defEqAll (.app (c "re") (.app (c "S") (c "a"))) (c "a")) (some true)
#guard all3 (defEqAll (.app (c "re") (.app (c "S") (c "a"))) (c "b")) (some false)

/-! ## A projection against a constant that unfolds (`try_unfold_proj_app`) -/

#guard all3 (defEqAll (proj0 (.app (c "S") (c "a"))) (c "g")) (some true)
#guard all3 (defEqAll (c "g") (proj0 (.app (c "S") (c "a")))) (some true)
#guard all3 (defEqAll (proj0 (.app (c "S") (c "b"))) (c "g")) (some false)

/-! ## Same-slot projections compared by their fields (`lazy_delta_proj_reduction`) -/

-- `(P b).1 =?= (Q d).1`: the scrutinees differ in the second field, the first fields agree
#guard all3 (defEqAll (proj0 (.app (c "P") (c "b"))) (proj0 (.app (c "Q") (c "d")))) (some true)
#guard all3 (defEqAll (.proj (key "C") 1 (.app (c "P") (c "b")))
  (.proj (key "C") 1 (.app (c "Q") (c "d")))) (some false)

/-! ## Fast paths preserve errors and finite fuel -/

private def verdict? {α : Type} : SilentM .source α → Option α
  | .ok x => some x
  | .error _ => none

private def applyTy (n : Nat) (a : E) : List (Option E) :=
  [verdict? (inferAppSpineFinal n ctx 0 (arr tyA tyC) [] [a]),
   verdict? (inferAppSpineFast n final decls.length 0 (arr tyA tyC) [] [a])]

#guard applyTy 1 (c "a") == [none, none]
#guard applyTy 2 (c "a") == [some tyC, some tyC]
#guard applyTy fuel (.bvar 0) == [none, none]
#guard applyTy fuel (c "z") == [none, none]

private def stuckApp : E := .app (c "S") (c "a")
private def badHead : E := .app (.letE tyA (c "a") (.bvar 0) {}) (c "a")

#guard !needsWhnfCoreFinal ctx 0 stuckApp
#guard needsWhnfCoreFinal ctx 1 stuckApp
#guard needsWhnfCoreFinal ctx 0 badHead
#guard needsWhnfCoreFinal ctx 0 (.app (.bvar 0) (c "a"))
#guard (verdict? (isDefEqFinal 1 ctx 0 stuckApp (c "z"))).isNone
#guard (verdict? (whnfCoreFinal fuel ctx 0 true badHead)).isNone

-- Saturated recursors still pass through the ι rule even if no body
-- in the expression contains a projection.
#guard
  let rs := [.recInfo ⟨key "R", [], arr tyC tyA⟩ 0 0 []] ++ decls
  let recCtx := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie rs) rs.length
  needsWhnfCoreFinal recCtx 0 (.app (c "R") (c "z"))

end Tests.Ix.Kernel.CheapProjFixtures
