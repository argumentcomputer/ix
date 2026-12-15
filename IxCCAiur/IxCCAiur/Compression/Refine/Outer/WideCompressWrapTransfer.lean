import Ix.Cert.ProgramBridge.WideCompressWrapProgram
import IxCCAiur.Compression.Refine.Outer.ExtraFunctionsTransfer

/-! # From the wide statement-root wrapper's world to the recursive verifier's

`MultiStarkSource.WideCW.program` (`Ix.Cert.ProgramBridge.WideCompressWrapProgram`) is the prepared
recursive verifier with the two functions of the module `CompressWrap` appended.

* `IsNotWideCW`, `isNotWideCW_plain`: the callee symbols other than those two functions.
* `wcw_to_rec_agree`, `wcw_to_rec_obs`: every derivation in `WideCW.W` of such a symbol is a
  derivation in `MultiStarkSource.Recursion.W` with the same call trace
  (`ExtraFns.agree_of_extraFunctions`: the constants of a program do not depend on its functions,
  and two evaluated checks over the verifier's program: its byte constants are literals, and no
  body calls one of the two added functions or reads a constant of non-concrete type or of rank
  above 0). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Outer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer (Agree)

/-- The callee symbols other than the wrapper's two functions. -/
def IsNotWideCW (name : String) : Prop :=
  ExtraFns.NotAmong (MultiStarkSource.WideCW.added.map (·.name)) name

/-- A plain symbol other than `CompressWrap::{statement_bytes, verify_root}`. -/
theorem isNotWideCW_plain {name : String}
    (h1 : name ≠ "CompressWrap::statement_bytes") (h2 : name ≠ "CompressWrap::verify_root")
    (hd : name.toByteArray.data.toList.head? ≠ some 36) : IsNotWideCW name := by
  refine ExtraFns.notAmong_plain ?_ hd
  rw [MultiStarkSource.WideCW.added_names]
  simp [h1, h2]

private theorem rec_byteConsts_ok :
    ExtraFns.byteConstsLiteral MultiStarkSource.Recursion.source.program.consts = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem rec_bodies_ok :
    MultiStarkSource.Recursion.source.program.functions.all
      (fun f => ExtraFns.exprOk MultiStarkSource.Recursion.source.world
        (MultiStarkSource.WideCW.added.map (·.name)) f.body) = true := by
  decide +kernel

/-- **The wide wrapper's world agrees with the recursive verifier's** on every symbol other
than the wrapper's two functions. -/
theorem wcw_to_rec_agree :
    Agree MultiStarkSource.WideCW.W MultiStarkSource.Recursion.W IsNotWideCW :=
  ExtraFns.agree_of_extraFunctions (s₁ := MultiStarkSource.WideCW.source)
    (s₂ := MultiStarkSource.Recursion.source) (extra := MultiStarkSource.WideCW.added)
    rfl rfl rec_byteConsts_ok rec_bodies_ok

/-- A derivation in `MultiStarkSource.WideCW.W` of a symbol other than the wrapper's two
functions is one in `MultiStarkSource.Recursion.W`, with the same call trace. -/
theorem wcw_to_rec_obs {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn MultiStarkSource.WideCW.W name args h r h' cs) (hnc : IsNotWideCW name) :
    ObsFn MultiStarkSource.Recursion.W name args h r h' cs :=
  MultiStarkSource.Transfer.ObsFn.transfer wcw_to_rec_agree ob hnc

/-- info: 'Refine.Outer.wcw_to_rec_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wcw_to_rec_obs

end Refine.Outer
