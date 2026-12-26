import IxCC.Fir.Semantics

/-! The linked FIR represents a character by a field-valued natural. This pass
checks that every application of the encoder is dominated by a successful
Unicode scalar test. A join body starts without facts, since any jump may
provide its parameters. The continuation after a call retains facts only
about variables the call did not replace. -/

set_option autoImplicit false
namespace IxCC.AiurBackend.ScalarGuard

open IxCC.Fir (Var FunId Program Code Arg Rhs)
open IxCC.Key (CtorKey)

/-- `pending x p high` records a test of `x` with result variable `p`.
If it succeeds, we learn either the high range's lower bound or validity. -/
inductive Fact where
  | clear
  | high (x : Var)
  | valid (x : Var)
  | pending (x p : Var) (high : Bool)
  deriving DecidableEq

def preserve (s : Fact) (y : Var) : Fact :=
  match s with
  | .valid x => if x = y then .clear else .valid x
  | _ => .clear

def update (s : Fact) (y : Var) (rhs : Rhs) : Fact :=
  match rhs with
  | .prim .natBlt [.var x, .lit (.nat n)] =>
    if x ≠ y ∧ (n = 55296 ∨ (n = 1114112 ∧ s = .high x)) then .pending x y false
    else .clear
  | .prim .natBle [.lit (.nat n), .var x] =>
    if x ≠ y ∧ n = 57344 then .pending x y true else .clear
  | .prim .natMod [.var x, .lit (.nat n)] =>
    if s = .valid x ∧ n = 4294967296 then .valid y else .clear
  | _ => preserve s y

def enter (s : Fact) (y : Var) (key trueKey : CtorKey) : Fact :=
  match s with
  | .pending x p high =>
    if y = p ∧ key = trueKey then (if high then .high x else .valid x) else .clear
  | _ => s

def callOk (encoder : FunId) (s : Fact) (g : FunId) (args : List Arg) : Bool :=
  if encoder = g then
    match args with
    | [.var x, _] => decide (s = .valid x)
    | _ => false
  else true

def check (encoder : FunId) (trueKey : CtorKey) : Nat → Fact → Code → Bool
  | 0, _, _ => false
  | n + 1, s, .bind y rhs k =>
    (match rhs with
     | .call g args => callOk encoder s g args
     | _ => true) && check encoder trueKey n (update s y rhs) k
  | n + 1, s, .jp _ _ _ body k =>
    check encoder trueKey n .clear body && check encoder trueKey n s k
  | n + 1, s, .case y alts dflt =>
    (alts.all fun a => check encoder trueKey n (enter s y a.key trueKey) a.body) &&
    dflt.all (check encoder trueKey n s)
  | _ + 1, s, .tcall g args => callOk encoder s g args
  | _ + 1, _, _ => true

def checkProgram (P : Program) (encoder : FunId) (trueKey : CtorKey) : Bool :=
  P.funList.all fun p => check encoder trueKey p.2.body.size .clear p.2.body

end IxCC.AiurBackend.ScalarGuard
