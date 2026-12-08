import Ix.Cert.MultiStarkSource.Program

set_option autoImplicit false

/-! # The prepared recursive verifier as named constants

`MultiStarkSource.Recursion.program` is `MultiStark.recursionProgram` prepared for its
entry point `MultiStark::verify_multi_stark_proof`, each function a constant
`MultiStarkSource.Recursion.<Module>.<fn>`; a function whose prepared definition is the
aggregator's is that function's constant (`Ix.Cert.MultiStarkSource.Elab`). -/

set_option maxRecDepth 100000

#multistark_program recursion
