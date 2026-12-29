import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.SrcCodec
import IxCC.Bootstrap.SelfHost.LamCodec
import IxCC.Bootstrap.SelfHost.EraseClean

/-!
# Self-Hosted Compiler Stage 2: First-Order Erasure (`SrcCheckedOut` → `FrontOut` (`Lam`))

Runs `EraseClean.eraseClean` on the checked & lazified `Src.Program` and emits `LamCodec.FrontOut`
for Stage 3 (`StageAnfOpt`).

Zero `Ixon.V3.Env`, zero `Blake3`, zero `Src.AutoHints`, zero `Src.Ingress`, zero `Src.Table.build`,
zero `Src.Relevance.check`, zero `Src.Lazify`, zero `Src.Admit`, zero `Anf`, zero `Fir`, zero `Lir`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageErase

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.SrcCodec
open IxCC.Bootstrap.SelfHost.LamCodec

private def declaredParamsClean (src : IxCC.Src.Program) (c : IxCC.Src.CId) : Nat :=
  ((src.decl? c).map fun d => d.type.pis.1.length).getD 0

private def handleErase (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeSrcCheckedOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    match IxCC.Bootstrap.SelfHost.EraseClean.eraseClean inp.program inp.checked with
    | .error e => .error (1, e)
    | .ok lam =>
      let decl := inp.program.roots.map fun (_, c) => declaredParamsClean inp.program c
      let rootAddr := ((inp.program.roots.head?.map Prod.fst).getD (default : IxCC.Ixon.Address)).hash
      let out : FrontOut :=
        { cmd := inp.cmd
          flags := inp.flags
          packTail := inp.packTail
          rootAddr
          reachedCount := inp.reachedCount
          names := inp.names
          nUser := inp.nUser
          decl
          natEntries := inp.natEntries
          natDiags := inp.natDiags
          lam }
      let payload := encodeFrontOut out
      .ok (s!"erase: lamGlobals={lam.size} wire={payload.size}B", payload)

def stageEraseRun (req : ByteArray) : ByteArray :=
  match handleErase req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxCC.Bootstrap.SelfHost.StageErase
