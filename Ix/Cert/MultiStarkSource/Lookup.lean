import Ix.Cert.MultiStarkSource.Lookup.Part1
import Ix.Cert.MultiStarkSource.Lookup.Part2
import Ix.Cert.MultiStarkSource.Lookup.Part3
import Ix.Cert.MultiStarkSource.Lookup.Part4

set_option autoImplicit false

/-! The prepared aggregator's lookup facts: that the function names are distinct, and, for
each function without type parameters, that the program resolves its name to its closure
(`Aiur.Generic.Derive.Lookup`), derived from `MultiStarkSource.Aggregate.program` by the
parts this module imports, which are elaborated side by side. -/
