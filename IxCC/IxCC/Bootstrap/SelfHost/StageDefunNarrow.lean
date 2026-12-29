import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.AnfCodec
import IxCC.Anf.Defun.Flow
import IxCC.Anf.Defun.Narrow
import IxCC.Anf.Prune

/-!
# Self-Hosted Compiler Stage: Post-P8 Flow-Directed Dispatch Narrowing (`AnfOut` → `AnfOut`)

Runs ONLY `IxCC.Anf.Defun.Flow.analyse` + `IxCC.Anf.Defun.Narrow.run` + `Anf.Prune`.
Invoked optionally by `native_ixcc_cli.c` when post-P8 library separation still sees
library-reachable dispatchers.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageDefunNarrow

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.AnfCodec

private def handleDefunNarrow (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeAnfOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let wantCells := (inp.flags &&& 0x08) == 0
    let cap := if wantCells then cellsBackCap else IxCC.Anf.maxBackWork
    let pOut :=
      match IxCC.Anf.Defun.Flow.analyse inp.anf 4 with
      | none => inp.anf
      | some cert =>
        if !IxCC.Anf.Defun.Narrow.checkCert cert then inp.anf
        else match checkGlobalNodesClean (IxCC.Anf.Defun.Narrow.run cert inp.anf) cap with
          | .error _ => inp.anf
          | .ok qn => IxCC.Anf.Prune.run qn
    let payload := encodeAnfOut { inp with anf := pOut }
    .ok (s!"defunNarrow: globals={pOut.size} wire={payload.size}B", payload)

def stageDefunNarrowRun (req : ByteArray) : ByteArray :=
  match handleDefunNarrow req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxCC.Bootstrap.SelfHost.StageDefunNarrow
