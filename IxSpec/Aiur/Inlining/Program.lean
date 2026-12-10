import Aiur.Inlining.Tree
import Aiur.Generic.OpenCore
import Aiur.Generic.Specialize
import Aiur.Typecheck

namespace Aiur.Inlining
open Generic

abbrev Bodies (F : Type) := List (String × Tree F)
def Bodies.body (bodies : Bodies F) (name : String) : Tree F :=
  ((bodies.find? (·.1 == name)).map Prod.snd).getD (.tuple [])
def Bodies.function (bodies : Bodies F) (f : Aiur.Function F) : Aiur.Function F :=
  { f with body := (bodies.body f.name).target }
def Bodies.program (bodies : Bodies F) (p : Aiur.Program F) (names : List String) : Aiur.Program F :=
  { p with functions := (p.functions.filter (fun f => !names.contains f.name)).map bodies.function }

/-- The certificate contains only decidable checks of finite syntax. -/
def Bodies.Valid [DecidableEq F] (b : Bodies F) (p : Aiur.Program F) (names entries : List String) : Prop :=
  let q := b.program p names
  typecheck q = .ok () ∧
  (∀ f ∈ p.functions,
    (b.body f.name).source = f.body ∧ (b.body f.name).Safe p names ∧
    (b.body f.name).checkTypes q f.params = some f.result ∧
    Engine.inScope (callableNames q) (knownType q.enums) (b.body f.name).target = true) ∧
  (∀ n ∈ entries, n ∉ names ∧ Aiur.checkEntry q n = .ok ())

instance [DecidableEq F] (b : Bodies F) (p : Aiur.Program F) (names entries : List String) :
    Decidable (b.Valid p names entries) := by unfold Bodies.Valid; infer_instance

structure Prepared [DecidableEq F] (p : Aiur.Program F) (names entries : List String) where
  bodies : Bodies F
  checked : typecheck p = .ok ()
  valid : bodies.Valid p names entries

def Prepared.program [DecidableEq F] {p : Aiur.Program F} {names entries : List String}
    (q : Prepared p names entries) : Aiur.Program F := q.bodies.program p names

/-- Maximum inline expansion depth across all functions of `p` in this inlining certificate. -/
def Prepared.maxExpandDepth [DecidableEq F] {p : Aiur.Program F} {names entries : List String}
    (q : Prepared p names entries) : Nat :=
  maxNatList (p.functions.map fun f => (q.bodies.body f.name).expandDepth)

end Aiur.Inlining
