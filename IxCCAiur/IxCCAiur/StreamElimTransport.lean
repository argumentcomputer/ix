import IxCCAiur.StreamElimTransportRel
import IxCCAiur.StreamElimTransportRet
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamElimBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.AiurBackend.Lower (Fn)
open IxCC.AiurBackend.SourceForward (HeapValRel)

open private projectValue_rel_se_rel from IxCCAiur.StreamElimTransportRel
open private lookup_mem_se_ret unfusedWorldExcept_prepare_nonProg_sub_ret from IxCCAiur.StreamElimTransportRet

section BarrelPrivateReexports

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
private theorem projectValue_rel_se {h1 h2 : Heap F} {v1 v2 r1 : SourceValue F} {idx : Nat}
    (hvr : HeapValRel h1 h2 v1 v2) (hp : projectValue v1 idx = .ok r1) :
    ∃ r2, projectValue v2 idx = .ok r2 ∧ HeapValRel h1 h2 r1 r2 :=
  projectValue_rel_se_rel hvr hp

omit [Field F] [DecidableEq F] in
private theorem lookup_mem_se {α : Type} {l : List (String × α)} {k : String} {v : α}
    (h : l.lookup k = some v) : (k, v) ∈ l :=
  lookup_mem_se_ret h

private theorem unfusedWorldExcept_prepare_nonProg_sub {skip : List String}
    {s : Generic.Source F} {fnsRun : List Fn}
    {nm : String} {args : List (SourceValue F)}
    {res : Types × Environment F Nat × Aiur.Generic.Expr F}
    (hnp : InlineFuseProof.isProgQName nm = false)
    (hprep : (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun).prepare nm args = .ok res) :
    s.world.prepare nm args = .ok res :=
  unfusedWorldExcept_prepare_nonProg_sub_ret hnp hprep

end BarrelPrivateReexports

end IxCC.AiurBackend.StreamElimBridge
