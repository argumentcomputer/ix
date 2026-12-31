import IxCCAiur.Compression.Refine.EndToEnd.StreamBindingWitness

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

namespace Refine.EndToEnd.StreamBindingWitness

open IxCC.AiurBackend
abbrev linkageProgram := StructuredEntry.functionsOnly program
open private IxCC.AiurBackend.StreamHashWords.ctor from IxCCAiur.Compression.Refine.EndToEnd.StreamHashChecks
open private IxCC.AiurBackend.BigNatLower.dataLayoutAuxFast IxCC.AiurBackend.BigNatLower.isIntrinsicListDeclFast IxCC.AiurBackend.BigNatLower.isIntrinsicDigestDeclFast IxCC.AiurBackend.BigNatLower.dataCanReachFast from IxCCAiur.BigNatLower
open BigNatWholeProof BigNatLower

theorem fastFields :
    (bigFast linkageProgram cert).validDataArr = #[true, true] ∧
    (bigFast linkageProgram cert).ptrDataArr = #[false, false] ∧
    (bigFast linkageProgram cert).ptrNeeds = (∅ : Std.HashSet (Nat × Nat)).insert (0,0) := by
  unfold bigFast buildFastRepEnv
  simp [linkageProgram, program, StructuredEntry.functionsOnly, cert, layout, StreamHashWords.pinned, IxCC.AiurBackend.StreamHashWords.ctor,
    Id.run, Bind.bind, Pure.pure, Std.HashMap.getElem?_insert, IxCC.Fir.CtorInfo.arity, List.range'_succ, List.range'_zero,
    IxCC.AiurBackend.BigNatLower.dataLayoutAuxFast,
    IxCC.AiurBackend.BigNatLower.isIntrinsicListDeclFast,
    IxCC.AiurBackend.BigNatLower.isIntrinsicDigestDeclFast,
    IxCC.AiurBackend.BigNatLower.dataCanReachFast, FastRepEnv.repOf,
    Array.getD, getElem!_def, Nat.lt_succ_iff, Lower.natLimit]


end Refine.EndToEnd.StreamBindingWitness
