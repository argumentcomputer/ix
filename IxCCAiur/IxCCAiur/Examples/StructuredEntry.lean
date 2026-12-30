import IxCCAiur.StructuredEntryProof
import Aiur.Modules.Link
import Aiur.Library.U32.Goldilocks
import Aiur.Optimized.Program

/-! # A typed FIR root with a byte list and a scalar

The root returns zero on the empty list and the scalar on a cons. Its two
field-only callers construct those arguments inside the Aiur heap.
-/

namespace IxCC.AiurBackend.Examples.StructuredEntry

open IxCC.Fir (Program)
open IxCC.AiurBackend.StructuredEntry
open Aiur

-- Assertions migrated to `IxCCAiurTests.ExamplesTests`.

end IxCC.AiurBackend.Examples.StructuredEntry
