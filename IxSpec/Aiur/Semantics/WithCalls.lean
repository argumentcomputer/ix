import Aiur.ROMSemantics

namespace Aiur

variable {F : Type} {rom : ROM F}

/-- Interpret each function call by a supplied premise relation. -/
abbrev CallRelation (F : Type) := String → List (Value F) → Value F → Prop

mutual
  inductive ROMEvalExprWith [Field F] [DecidableEq F] (decls : Declarations) (rom : ROM F) (calls : CallRelation F) :
      Environment F → Expr F → Value F → Prop where
    | literal : ROMEvalExprWith decls rom calls locals (.literal value) (.field value)
    | var (lookup : locals.find? (·.1 == name) = some (name, value)) :
        ROMEvalExprWith decls rom calls locals (.var name) value
    | tuple (items : ROMEvalArgsWith decls rom calls locals exprs values) :
        ROMEvalExprWith decls rom calls locals (.tuple exprs) (.tuple values)
    | construct (items : ROMEvalArgsWith decls rom calls locals exprs values) :
        ROMEvalExprWith decls rom calls locals (.construct name ctor exprs) (.construct name ctor values)
    | project (value : ROMEvalExprWith decls rom calls locals expr input)
        (projected : projectValue input index = .ok result) :
        ROMEvalExprWith decls rom calls locals (.project expr index) result
    | letValue (value : ROMEvalExprWith decls rom calls locals expr input)
        (matched : pattern.bindings input = some bindings)
        (body : ROMEvalExprWith decls rom calls (bindings ++ locals) rest result) :
        ROMEvalExprWith decls rom calls locals (.letValue pattern expr rest) result
    | store (value : ROMEvalExprWith decls rom calls locals expr input)
        (cell : (address, input) ∈ rom.entries) :
        ROMEvalExprWith decls rom calls locals (.store expr) (.ptr input.type address)
    | load (pointer : ROMEvalExprWith decls rom calls locals expr (.ptr target address))
        (cell : (address, result) ∈ rom.entries) (typed : result.type = target) :
        ROMEvalExprWith decls rom calls locals (.load expr) result
    | hint (key : ROMEvalExprWith decls rom calls locals expr input)
        {value : Constant F} (typed : value.WellTyped decls type) :
        ROMEvalExprWith decls rom calls locals (.hint type expr channel) value.toValue
    | neg (value : ROMEvalExprWith decls rom calls locals expr input) (operation : evalNeg input = .ok result) :
        ROMEvalExprWith decls rom calls locals (.neg expr) result
    | assertEq (left : ROMEvalExprWith decls rom calls locals lhs x) (right : ROMEvalExprWith decls rom calls locals rhs y)
        (operation : evalAssertEq op x y = .ok result) :
        ROMEvalExprWith decls rom calls locals (.assertEq op lhs rhs) result
    | ptrEq (left : ROMEvalExprWith decls rom calls locals lhs (.ptr target a₁))
        (right : ROMEvalExprWith decls rom calls locals rhs (.ptr target a₂)) :
        ROMEvalExprWith decls rom calls locals (.ptrEq lhs rhs) (.field (if a₁ = a₂ then 1 else 0))
    | binary (left : ROMEvalExprWith decls rom calls locals lhs x) (right : ROMEvalExprWith decls rom calls locals rhs y)
        (operation : evalBinOp op x y = .ok result) :
        ROMEvalExprWith decls rom calls locals (.binary op lhs rhs) result
    | call (arguments : ROMEvalArgsWith decls rom calls locals args values) (callee : calls name values result) :
        ROMEvalExprWith decls rom calls locals (.call name args) result
    | matchValue (value : ROMEvalExprWith decls rom calls locals expr input)
        (selected : selectArm input arms = some (bindings, body))
        (branch : ROMEvalExprWith decls rom calls (bindings ++ locals) body result) :
        ROMEvalExprWith decls rom calls locals (.matchValue expr arms) result

  inductive ROMEvalArgsWith [Field F] [DecidableEq F] (decls : Declarations) (rom : ROM F) (calls : CallRelation F) :
      Environment F → List (Expr F) → List (Value F) → Prop where
    | nil : ROMEvalArgsWith decls rom calls locals [] []
    | cons (head : ROMEvalExprWith decls rom calls locals expr value)
        (tail : ROMEvalArgsWith decls rom calls locals exprs values) :
        ROMEvalArgsWith decls rom calls locals (expr :: exprs) (value :: values)
end

/-- Call-depth-bounded ROM evaluation: at depth `0` no nested function calls occur;
at depth `d + 1` every call inside the body evaluates within depth `d`. -/
def ROMEvalCallN [Field F] [DecidableEq F] (rom : ROM F) (program : Program F) :
    Nat → CallRelation F
  | 0, name, args, result =>
      ∃ locals body, prepareCall program name args = .ok (locals, body) ∧
        ROMEvalExprWith program.enums rom (fun _ _ _ => False) locals body result
  | d + 1, name, args, result =>
      ∃ locals body, prepareCall program name args = .ok (locals, body) ∧
        ROMEvalExprWith program.enums rom (ROMEvalCallN rom program d) locals body result

end Aiur
