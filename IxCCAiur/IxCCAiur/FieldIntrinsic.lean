/-! # Names and scalar signatures of ambient field intrinsics -/

namespace IxCC.AiurBackend.FieldLower

/-- Native ambient prime-field operations lowered to Formal Aiur `Field` ops. -/
inductive FieldOp where
  | add
  | sub
  | mul
  | neg
  | inv
  | div
  | isZero
  | eq
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parse an `@[circuit_intrinsic "..."]` name into a native `FieldOp`. -/
def FieldOp.ofIntrinsicName? : String → Option FieldOp
  | "field.add" => some .add
  | "field.sub" => some .sub
  | "field.mul" => some .mul
  | "field.neg" => some .neg
  | "field.inv" => some .inv
  | "field.div" => some .div
  | "field.is_zero" => some .isZero
  | "field.eq" => some .eq
  | _ => none

/-- Canonical `@[circuit_intrinsic "..."]` name of a `FieldOp`. -/
def FieldOp.intrinsicName : FieldOp → String
  | .add => "field.add"
  | .sub => "field.sub"
  | .mul => "field.mul"
  | .neg => "field.neg"
  | .inv => "field.inv"
  | .div => "field.div"
  | .isZero => "field.is_zero"
  | .eq => "field.eq"

/-- Operand arity of a `FieldOp` (excluding an optional leading modulus parameter). -/
def FieldOp.arity : FieldOp → Nat
  | .add | .sub | .mul | .div | .eq => 2
  | .neg | .inv | .isZero => 1

/-- The optional leading modulus argument in the scalar ABI. Other signatures retain the source body. -/
def FieldOp.dropModulus? (op : FieldOp) (allFields : Bool) (argc : Nat) : Option Bool :=
  if !allFields then none
  else if argc == op.arity then some false
  else if argc == op.arity + 1 then some true
  else none

end IxCC.AiurBackend.FieldLower
