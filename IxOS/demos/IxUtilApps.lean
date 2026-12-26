import IxOS.Util.Print
import IxOS.Util.Head
import IxOS.Util.Tail

/-!
# 100% Pure-Ix Shell Utility SIP Entrypoints (`IxUtilApps.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `lake -d IxOS env ix compile` ->
`ixcc compile --ixos --replay-only` -> `ixos-compile pack` (**ZERO C in any utility!**).
Each utility is packed into its own compact `.ixsip` in Store for on-demand Shell loading.
-/

set_option autoImplicit false

namespace IxUtilMod

open IxOS.Stream
open IxOS.Util
open IxOS.Util.Print
open IxOS.Util.Head
open IxOS.Util.Tail

/-- `ix-print`: zero-FS streaming console stdout sink (`capStreamWc`). -/
def printStep (st : PrintState) (ev : StreamActorEvent) : ConsoleStreamStep PrintState :=
  runStreamPrint st ev

/-- `ix-head`: parameterized first-`<N>`-lines streaming filter (`capStreamXformDyn`). -/
def headStep (st : HeadState) (ev : StreamActorEvent) : StreamActorStep HeadState :=
  runStreamHeadDyn st ev

/-- `ix-tail`: parameterized last-`<N>`-lines streaming filter (`capStreamXformDyn`). -/
def tailStep (st : TailState) (ev : StreamActorEvent) : StreamActorStep TailState :=
  runStreamTailDyn st ev

end IxUtilMod
