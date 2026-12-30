/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.Verifiers.ConIxVerify
import IxCC.Verifiers.RecheckSelfHost

/-!
# `IxCC.Verifiers.ConIxMain`: Standalone CLI Entrypoint for `verify-con-ix`

Runs pure-Lean `verifyConIxElfBytes` checking static W^X `ELF64`, zero `PT_INTERP`/
zero `PT_DYNAMIC`, `env_region` (`0x0180_0000_0000`), strict `0xCC` RX page-tail sled,
`E9 09 [0x00, 0x06]` trailer, 64 B `B2M16` provenance note, `lock xadd` / `ldmxcsr` RX
stubs, `fpContract = 0x00`, and `seccompEnabled = true`.
-/

set_option autoImplicit false

open IxCC.Crypto.B2M16
open IxCC.Verifiers.ConIxVerify
open IxCC.Verifiers.RecheckSelfHost

private structure VerifyOpts where
  exePath?   : Option String := none
  claimPath? : Option String := none
  anyClaim   : Bool := false
  pccLegacy  : Bool := false
  ixonOut    : Bool := false

private def parseVerifyArgs (acc : VerifyOpts) : List String → Except String VerifyOpts
  | [] => .ok acc
  | "--claim" :: p :: rest => parseVerifyArgs { acc with claimPath? := some p } rest
  | "--any-claim" :: rest => parseVerifyArgs { acc with anyClaim := true } rest
  | "--pcc-legacy" :: rest => parseVerifyArgs { acc with pccLegacy := true } rest
  | "--ixon" :: rest => parseVerifyArgs { acc with ixonOut := true } rest
  | p :: rest =>
    if acc.exePath?.isNone then parseVerifyArgs { acc with exePath? := some p } rest
    else .error s!"verify-con-ix: unexpected extra argument '{p}'"

def main (args : List String) : IO UInt32 := do
  match parseVerifyArgs {} args with
  | .error e =>
    IO.eprintln e
    IO.eprintln "usage: verify-con-ix [--claim <claim64.bin>] [--any-claim] [--pcc-legacy] [--ixon] <con-ix.elf>"
    return 1
  | .ok opts =>
    let some exePath := opts.exePath?
      | IO.eprintln "usage: verify-con-ix [--claim <claim64.bin>] [--any-claim] [--pcc-legacy] [--ixon] <con-ix.elf>"
        return 1
    let image ← IO.FS.readBinFile ⟨exePath⟩
    let expectedClaim? : Option IxCC.Crypto.B2M16.AddressV1 ←
      if opts.anyClaim then pure none
      else match opts.claimPath? with
        | none => pure (some conIxClaimRoot)
        | some cp =>
          let bs ← IO.FS.readBinFile ⟨cp⟩
          if bs.size != 64 then
            IO.eprintln s!"verify-con-ix: expected 64-byte claim digest, got {bs.size}"
            return 1
          pure (some ⟨bs⟩)
    let isWhirAcc :=
      match IxCC.X86.Exe.Thread.IxckShell.extractTrailerMultiPhdr image with
      | .ok (_, trailerBytes) => IxCC.Exe.Cert.WhirAcc.isIxCertWhirAccPrefix trailerBytes
      | .error _ => false
    if isWhirAcc && !opts.pccLegacy then
      match verifyConIxElfAccBytes image expectedClaim? with
      | .ok sum =>
        if opts.ixonOut then
          let rep := encodeVerifyReportE90F true 0 "verify-con-ix" exePath none
            s!"accepted acc core={sum.coreSize}B trailer={sum.trailerSize}B phdrs={sum.phdrCount}"
          (← IO.getStdout).write rep
        else
          IO.println s!"verify-con-ix: PASS ACC {exePath} (core={sum.coreSize} B, E9 24={sum.trailerSize} B, phdrs={sum.phdrCount}, seccomp={sum.seccompEnabled}, maxStack={sum.maxStackBytes})"
        return 0
      | .error e =>
        if opts.ixonOut then
          let rep := encodeVerifyReportE90F false 1 "verify-con-ix" exePath none e
          (← IO.getStdout).write rep
        else
          IO.eprintln s!"verify-con-ix: FAIL {e}"
        return 1
    match verifyConIxElfBytes image expectedClaim? with
    | .ok sum =>
      if opts.ixonOut then
        let rep := encodeVerifyReportE90F true 0 "verify-con-ix" exePath none
          s!"accepted core={sum.coreSize}B cert={sum.certSize}B phdrs={sum.phdrCount} seccomp={sum.seccompEnabled}"
        (← IO.getStdout).write rep
      else
        IO.println s!"verify-con-ix: PASS {exePath} (core={sum.coreSize} B, E9 09={sum.certSize} B, phdrs={sum.phdrCount}, fpContract=0x00, seccomp=true, lock_xadd=ok, ldmxcsr=ok, B2M16=ok)"
      return 0
    | .error e =>
      if opts.ixonOut then
        let rep := encodeVerifyReportE90F false 1 "verify-con-ix" exePath none e
        (← IO.getStdout).write rep
      else
        IO.eprintln s!"verify-con-ix: FAIL {e}"
      return 1
