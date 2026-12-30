import IxCC.Verifiers.BlackQuartzVerify

/-- Standalone CLI entrypoint for `verify-black-quartz`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [pkPath, ctxPath, msgPath, envPath] =>
    let pk ← IO.FS.readBinFile pkPath
    let ctx ← IO.FS.readBinFile ctxPath
    let msg ← IO.FS.readBinFile msgPath
    let env ← IO.FS.readBinFile envPath
    if IxCC.Verifiers.BlackQuartzVerify.verifyF920Envelope pk ctx msg env then
      return 0
    else
      IO.eprintln "verify-black-quartz: signature verification failed"
      return 1
  | _ =>
    IO.eprintln "usage: verify-black-quartz <pk64.bin> <ctx.bin> <msg.bin> <f920.bin>"
    return 1
