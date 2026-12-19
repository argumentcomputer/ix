import Ix.Cert.MultiStarkSource.Roots
import Aiur.Generic.Refinement.Mirror

set_option autoImplicit false

/-! The mirrors of the functions of the library modules `UInt8`, `UInt32`, `Fields`, `Lists` and `Bytes`, and of the functions they reach
that the modules this one imports do not, with their lemmas (`Aiur.Generic.Derive.Mirrors`),
derived from `MultiStarkSource.Aggregate.source` (`MultiStarkSource.roots`). -/

#multistark_mirrors (MultiStarkSource.roots ["UInt8", "UInt32", "Fields", "Lists", "Bytes"]) (MultiStarkSource.roots [])
