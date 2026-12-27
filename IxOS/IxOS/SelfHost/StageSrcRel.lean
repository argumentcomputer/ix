import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.SrcCodec
import IxOS.SelfHost.RelAnnotate
import IxCC.Src.Lazify
import IxCC.Src.Admit

/-!
# Self-Hosted Compiler Stage 3: Relevance Check, Lazify & Admit (`IngressOut` → `SrcCheckedOut`)

Runs ONLY `RelAnnotate.annotateProgram`, `Src.Relevance.check`, `Src.Lazify.run`, and `Src.admit`.
Zero `Src.Table.build`, zero `Ixon.V3.Env`, zero `AutoHints`, zero `EraseClean`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageSrcRel

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.SrcCodec
open IxOS.SelfHost.RelAnnotate

private def handleSrcRel (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeIngressOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let (pAnn, ann) := annotateProgram inp.program
    match IxCC.Src.Relevance.check pAnn ann with
    | .error errs =>
      .error (1, s!"relevance: {"; ".intercalate (errs.toList.take 6 |>.map (·.render pAnn))}")
    | .ok checked =>
      let pLazy := IxCC.Src.Lazify.run pAnn checked.keys
      match IxCC.Src.admit pLazy (fun _ => none) { maxConsts := 1 <<< 16, maxNodes := 1 <<< 24 } with
      | .error diags =>
        .error (1, s!"admit: {"; ".intercalate (diags.toList.take 6 |>.map (·.render))}")
      | .ok adm =>
        let out : SrcCheckedOut :=
          { cmd := inp.cmd
            flags := inp.flags
            packTail := inp.packTail
            names := inp.names
            nUser := inp.nUser
            natEntries := inp.natEntries
            natDiags := inp.natDiags
            reachedCount := adm.reached.size
            program := pLazy
            checked }
        let payload := encodeSrcCheckedOut out
        .ok (s!"srcRel: reached={adm.reached.size} wire={payload.size}B", payload)

def stageSrcRelRun (req : ByteArray) : ByteArray :=
  match handleSrcRel req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxOS.SelfHost.StageSrcRel
