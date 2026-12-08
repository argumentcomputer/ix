import MultiStark.StarkShrinkNarrow

/-! # Compile-time `#aiur_check` validation for `MultiStark.StarkShrinkNarrow`

Split out of `MultiStark.StarkShrinkNarrow` so downstream proof modules that
import `MultiStark.StarkShrinkNarrow` do not block on `#aiur_check` template
checking. Built automatically by `lean_lib MultiStark`
(`globs := #[.andSubmodules `MultiStark]`). -/

namespace MultiStark.StarkShrinkNarrow

#aiur_check libraries.append recursionSource
#aiur_check libraries.append compressWrapSource
#aiur_check libraries.append compressWrapSource |>.append FixedHopKey.templateForCheck

end MultiStark.StarkShrinkNarrow
