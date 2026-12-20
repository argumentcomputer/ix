import IxCK.Kernel.Checker.CoreFast
import IxCK.Kernel.Checker.CoreFinal
import IxCK.Kernel.TypeChecker

/-! # Stuck projections in the circuit cores

A projection whose structure argument does not reduce to a constructor
application is returned by `whnfCoreFinal`/`whnfCoreFast` as it was given, as
the official kernel's `whnf_core` and the host's `whnfCore` return it, not as
the projection of the structure's normal form. Two such projections are then
compared through their structure arguments.

Each case runs both circuit cores and the host checker (`Ix.Kernel.whnfCore`,
`Ix.Kernel.isDefEqCore`) on one hand-built environment and asks all three for
the same answer. -/

open Ix.Kernel

namespace Tests.Ix.Kernel.StuckProjFixtures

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

/-- `structure C where (fst snd : A)`, its constructor and its projection table. -/
def projTbl : ProjTable .source :=
  { structName := key "C", levelParams := [], numParams := 0, ctor := key "C.mk", numFields := 2,
    structSort := .succ .zero, bodies := #[tyA, tyA], guards := [.succ .zero, .succ .zero], off := 0 }

def proj (i : Nat) (e : E) : E := .proj (key "C") i e

def decls : List (ConstantInfo .source) := [
  ax "A" (.sort (.succ .zero)),
  .indInfo ⟨key "C", [], .sort (.succ .zero)⟩ {},
  .ctorInfo ⟨key "C.mk", [], arr tyA (arr tyA tyC)⟩ 0 2,
  .projInfo projTbl,
  ax "a" tyA, ax "b" tyA, ax "z" tyC, ax "w" tyC,
  -- `I t := t`
  defn "I" (arr tyC tyC) (.lam tyC (.bvar 0) nv)
]

def ctx : FinalEnv .source := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie decls) decls.length
def final : FinalTrie .source := mkFinalTrie decls
def env : Env .source := ⟨decls.reverse⟩

def fuel : Nat := 64

/-- `whnfCore` in the two circuit cores and the host. -/
def whnfCoreAll (e : E) : List (Option E) :=
  [ (match whnfCoreFinal fuel ctx 0 false e with | .ok r => some r | .error _ => none),
    (match whnfCoreFast fuel final decls.length 0 false e with | .ok r => some r | .error _ => none),
    (match Ix.Kernel.whnfCore .verified env fuel 0 e with | .ok r => some r | .error _ => none) ]

/-- Definitional equality in the two circuit cores and the host. -/
def defEqAll (a b : E) : List (Option Bool) :=
  [ (match isDefEqFinal fuel ctx 0 a b with | .ok r => some r | .error _ => none),
    (match isDefEqFast fuel final decls.length 0 a b with | .ok r => some r | .error _ => none),
    (match Ix.Kernel.isDefEqCore .verified env fuel 0 a b with | .ok r => some r | .error _ => none) ]

def all3 [BEq α] (r : List α) (v : α) : Bool := r == [v, v, v]

def Iz : E := .app (c "I") (c "z")

/-! ## A stuck projection returns its input -/

-- the structure argument `I z` reduces to the axiom `z`; the projection stays `(I z).1`
#guard all3 (whnfCoreAll (proj 0 Iz)) (some (proj 0 Iz))
#guard all3 (whnfCoreAll (proj 0 (.app (c "I") Iz))) (some (proj 0 (.app (c "I") Iz)))
#guard all3 (whnfCoreAll (proj 0 (c "z"))) (some (proj 0 (c "z")))
-- a structure argument that reduces to a constructor application still fires
#guard all3 (whnfCoreAll (proj 1 (.app (c "I") (.app (.app (c "C.mk") (c "a")) (c "b"))))) (some (c "b"))

/-! ## Stuck projections compared through their structure arguments -/

#guard all3 (defEqAll (proj 0 Iz) (proj 0 (c "z"))) (some true)
#guard all3 (defEqAll (proj 0 Iz) (proj 0 (.app (c "I") Iz))) (some true)
#guard all3 (defEqAll (proj 0 Iz) (proj 0 (.app (c "I") (c "w")))) (some false)
#guard all3 (defEqAll (proj 0 Iz) (proj 1 Iz)) (some false)

end Tests.Ix.Kernel.StuckProjFixtures
