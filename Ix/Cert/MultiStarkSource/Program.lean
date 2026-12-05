import Ix.Cert.MultiStarkSource.Elab

set_option autoImplicit false

/-! # The prepared aggregator as named constants

`MultiStarkSource.Aggregate.program` is `MultiStark.aggregateProgram` prepared for its
entry point `MultiStark::ix_aggr`, each function a constant
`MultiStarkSource.Aggregate.<Module>.<fn>` (`Ix.Cert.MultiStarkSource.Elab`). -/

set_option maxRecDepth 100000

#multistark_program aggregate
