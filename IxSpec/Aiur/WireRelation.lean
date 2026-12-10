import Aiur.Wire
import Aiur.Runtime

namespace Aiur

/-- A list of flat encodings and the corresponding nominal source values. -/
def DecodesValues [NatCast F] [Zero F] [DecidableEq F] (decls : Declarations)
    (wires : List (WireValue F)) (values : List (Value F)) : Prop :=
  List.Forall₂ (fun wire value => wire.decode decls = some value) wires values

namespace DecodesValues

end DecodesValues

/-- Environments preserve binding order and names while decoding their values. -/
def DecodesEnvironment [NatCast F] [Zero F] [DecidableEq F] (decls : Declarations)
    (wires : List (String × WireValue F)) (values : Environment F) : Prop :=
  List.Forall₂ (fun wire value => wire.1 = value.1 ∧ wire.2.decode decls = some value.2) wires values

namespace DecodesEnvironment

end DecodesEnvironment

end Aiur
