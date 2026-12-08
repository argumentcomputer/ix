import IxCCAiur.FieldLower

namespace IxCC.AiurBackend.Examples.FieldLowerModulus

open Lower FieldLower

private def modAdd : Fn where
  name := "modAdd"
  params := [("modulus", .field), ("a", .field), ("b", .field)]
  result := .field
  body := .project (callE "divmod_56" [fieldAddE (vE "a") (vE "b"), vE "modulus"]) 1

private def caller (modulus : Expr) : Fn where
  name := "entry"
  params := modAdd.params
  result := .field
  body := callE modAdd.name [modulus, vE "a", vE "b"]

private def lowerBodies (modulus : Expr) (inlineOps := true) : List Expr :=
  let cfg : Config := {
    ambientModulus := goldilocksModulus
    bindings := [{ fnName := modAdd.name, op := .add, dropFirstParam := true }]
    inlineFieldOps := inlineOps }
  (lowerFieldOps cfg [modAdd, caller modulus]).map (·.body)

#guard lowerBodies (litE goldilocksModulus) == [modAdd.body, fieldAddE (vE "a") (vE "b")]
#guard lowerBodies (litE 17) == [modAdd.body, (caller (litE 17)).body]
#guard lowerBodies (vE "modulus") == [modAdd.body, (caller (vE "modulus")).body]
#guard lowerBodies (litE goldilocksModulus) false ==
  [modAdd.body, (caller (litE goldilocksModulus)).body]

-- Negative control (Finding 13C): `recognizeParamMod := true` without explicit `bindings`
-- MUST NOT auto-recognize `divmod_56(..., modulus).1`.
#guard (lowerFieldOps
    { ambientModulus := goldilocksModulus, recognizeParamMod := true, inlineFieldOps := true }
    [modAdd, caller (litE goldilocksModulus)]).map (·.body) ==
  [modAdd.body, (caller (litE goldilocksModulus)).body]

end IxCC.AiurBackend.Examples.FieldLowerModulus
