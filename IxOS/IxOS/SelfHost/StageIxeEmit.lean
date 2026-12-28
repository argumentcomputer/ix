import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.LiteWire
import IxOS.SelfHost.IxeEmit

/-!
# Self-Hosted Lean Frontend Stage F2: Pure-Ix Ixon v5 Binder Rebinding, Role Table & `.ixe` Emitter (`StageIxeEmit`)

Decodes `LiteWire.LiteEnvWire` produced by `StageLeanElab` (`fe1_`), performs bottom-up
Ixon v5 `BinderBlock` completion & re-addressing, builds the canonical `0xE8 0x03`
`RoleTable` (`specVersion = 4`) with `.defeq` evidence for computable `Nat` primitives,
computes the `MerkleV1` root, and serializes an exact authenticated `.ixe` format-5
(`0xE5`, or format-4 `0xE4` when no core roles are present) binary container ready
directly for `ixcc-native` and `IxCK`.

Zero `Ix.Frontend.Elab.*` or `Ix.Frontend.Parser.*` dependencies!
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageIxeEmit

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.LiteWire
open IxOS.SelfHost.IxeEmit

def stageIxeEmitRun (req : ByteArray) : ByteArray :=
  match decodeLiteEnvWire req with
  | .error e => encodeError 2 s!"lean-emit: {e}"
  | .ok w =>
    match emitIxeFromWire w with
    | .error e => encodeError 1 s!"lean-emit: {e}"
    | .ok (ixeBytes, nConsts, nBlobs, nNamed) =>
      encodeResponse 0
        s!"leanEmit: consts={nConsts} blobs={nBlobs} named={nNamed} ixe={ixeBytes.size}B"
        ixeBytes

end IxOS.SelfHost.StageIxeEmit
