import Ix.Cert.Aggr.V7ReceiptLinks

/-! Public entry checks on both deployed preparations. The positional
receipt controls run in `Tests.Ix.FormalProdGuards`. -/

set_option autoImplicit false
namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)

run_cmd do
  for p in [_root_.MultiStark.V7.aggregateV7CompactProgram, fixedTemplate] do
    let prepared ← Lean.ofExcept (Modules.prepareWithKey (·.val) p [_root_.MultiStark.aggregateV7Entry])
    let src := prepared.environment.source
    unless check src && checkFns src PairDispatch.program &&
        checkFns src Pair.program && checkFns src Quad.program do
      throwError "the receipt checks disagree with a deployed v7 source"

end Ix.Cert.Aggr.V7Child
