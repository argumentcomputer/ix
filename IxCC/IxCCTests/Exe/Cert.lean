import IxCCTests.Exe.Run
import IxCCTests.IxonV3.Builder
import IxCCTests.Recheck.Hostile
import IxCC.Exe.Cert
import IxCC.Check
import IxCC.CompileClaim
import IxCC.VerifySound
import IxCC.Compile
import IxCC.Exe.CertTrapFree
import IxCC.Ground.ArrayLtRecord

/-! # Hardened `.ix.cert` v1, `ixcc verify-exe`, and `KF-4`/`FE-4` Controls

Part of `tests-exe`: verifies end-to-end packaging, verification, execution,
and adversarial tamper/smuggling resistance of hardened `.ix.cert` v1 certified
standalone executables and `KF-4`/`SP-0` claim verification:

1. **Plain `--exe --embed-cert` & `--exe --machine --embed-cert` round-trips:**
   - `fib` (`.immortal`/`.zeroRc`, `.nat`, 1 arg) + `--rc on` (`.plainRc`, `.nat`)
   - `gcd` (2 args, `.nat`)
   - `abi` (`Abi.bool1`, `.enum`)
   - `Machines.fibMain` (`--exe --machine --embed-cert`)
   - Detached mode (empty embedded `.ixe`/equations) verified with `--closure`/`--equations`,
     refused without them, and refused on mismatched external inputs.
   - Native execution (`--run`) verifying certified binaries run identically on Linux!
2. **Hardened `.ix.cert` v1 ELF64 layout & red-team negative controls (`BE-3`):**
   - Exact 3-entry SHT (`SHT_NULL`, non-alloc `.ix.cert` at page-aligned `pageEnd`,
     exact `.shstrtab`, flush EOF).
   - **RX page-tail code smuggling**: mutating ANY byte in `[coreSize, pageEnd)`
     from `0xCC` (`int3`) to `0x90` (NOP), `0xC3` (RET), or `0x00` is rejected.
   - **Trailing bytes**: appending even 1 byte past EOF is rejected.
   - **Modified `core` bytes**: mutating ELF `e_entry`, `.text`, seccomp BPF
     `.rodata`, or shell code inside `[0..coreSize)` is rejected.
   - **Tampered `.ix.cert` & section headers**: bad magic, unsupported mode `0x02`,
     flipped `CompileClaim` byte, tampered `Recheck.Cert` text, tampered embedded
     `.ixe`, `SHF_ALLOC` (`sh_flags = 2`), extra 4th section header (`e_shnum = 4`),
     unaligned `sh_offset = coreSize`, tampered `.shstrtab` name, and non-zero
     shdr alignment pad are ALL rejected.
3. **`KF-4` / `SP-0` / `FE-4` Claim Verification Controls:**
   - Positive `CompileClaim.verifyBytes` & `kernelAcceptedOfBytes` on `fib` and `gcd`.
   - `KF-4` negative control: tampered `RoleTable` mapping a role to a non-default
     address is rejected by `CompileClaim.tableRestrictsDefault`.
   - `FE-4` negative control: forged `.eqn` theorem with bogus proof cannot pass
     `CompileClaim.verifyBytes` / `kernelAcceptedOfBytes`. -/

namespace IxCCTests.Exe.Cert

open IxCC IxCC.Recheck IxCCTests.Src IxCCTests.Exe.Suite
open IxCC.X86.Exe.Cert IxCC.Exe.Cert
open System

/-- `bytes` with its mode `0x01` trailer's payload replaced by `f` of it (the core kept, its section
header table zeroed for `attachTrailer`). -/
private def restampPayload (bytes : ByteArray) (f : Payload → Payload) : IO ByteArray := do
  let (coreSz, payBytes) ← IO.ofExcept ((extractTrailer bytes).mapError (·.render))
  let pay ← IO.ofExcept ((Payload.decode payBytes).mapError (·.render))
  IO.ofExcept ((attachTrailer (zeroShdr (bytes.extract 0 coreSz)) (f pay).encode).mapError (·.render))


private def setU16LE (bs : ByteArray) (off v : Nat) : ByteArray :=
  (bs.set! off (UInt8.ofNat (v % 256))).set! (off + 1) (UInt8.ofNat ((v / 256) % 256))

private def setU64LE (bs : ByteArray) (off v : Nat) : ByteArray := Id.run do
  let mut out := bs
  let mut cur := v
  for i in List.range 8 do
    out := out.set! (off + i) (UInt8.ofNat (cur % 256))
    cur := cur / 256
  return out

private def expectRefused (a : Assert) (label : String) (bytes : ByteArray)
    (extEnv? : Option ByteArray := none) (extEq? : Option ByteArray := none) : IO Unit := do
  match verifyExeBytesAny bytes extEnv? extEq? with
  | .error _ => expect a true s!"{label}: refused"
  | .ok _ => expect a false s!"{label}: unexpectedly ACCEPTED by verifyExeBytesAny!"

private def runCheckedStdin (a : Assert) (label : String) (exe : FilePath) (args : List String)
    (input : ByteArray) (code : UInt32) (stdout stderr : String) : IO Unit := do
  let r ← IxCCTests.Exe.runStdin exe args input
  expect a (r.code == code && r.stdout == stdout && r.stderr == stderr)
    s!"{label}: exit {r.code}, stdout {repr r.stdout}, stderr {repr r.stderr}; expected exit {code}, \
      stdout {repr stdout}, stderr {repr stderr}"

private def expectTrailerRefused (a : Assert) (label : String) (bytes : ByteArray) : IO Unit := do
  match extractTrailer bytes with
  | .error _ => expect a true s!"{label}: extractTrailer refused"
  | .ok _ => expect a false s!"{label}: unexpectedly ACCEPTED by extractTrailer!"

/-- Verify exact hardened `.ix.cert` v1 ELF64 layout invariants on `bytes`. -/
private def checkHardenedLayout (a : Assert) (label : String) (bytes : ByteArray)
    (coreSz : Nat) : IO Unit := do
  let pageEnd := X86.Exe.alignUp coreSz certPageSize
  expect a (pageEnd % certPageSize == 0 && coreSz ≤ pageEnd) s!"{label}: pageEnd aligned"
  expectEq a (X86.ELFRead.natural bytes 60 2) (some 3) s!"{label}: e_shnum == 3"
  expectEq a (X86.ELFRead.natural bytes 62 2) (some 2) s!"{label}: e_shstrndx == 2"
  let some shoff := X86.ELFRead.natural bytes 40 8
    | throw (IO.userError s!"{label}: missing e_shoff")
  expectEq a (shoff + shdrTableSize) bytes.size s!"{label}: flush EOF"
  -- Section 1 (`.ix.cert`): non-alloc (`sh_flags = 0`), page-aligned (`sh_offset = pageEnd`)
  let sh1 := shoff + shdrEntrySize
  expectEq a (X86.ELFRead.natural bytes (sh1 + 8) 8) (some 0) s!"{label}: .ix.cert sh_flags == 0"
  expectEq a (X86.ELFRead.natural bytes (sh1 + 24) 8) (some pageEnd) s!"{label}: .ix.cert sh_offset == pageEnd"
  -- Every byte in `[coreSz .. pageEnd)` is strictly `0xCC` (`int3`)
  let mut allTrap := true
  for i in [coreSz:pageEnd] do
    if bytes.data[i]? != some trapByte then
      allTrap := false
      break
  expect a allTrap s!"{label}: [coreSz..pageEnd) is strictly 0xCC (int3) trap sled"

/-- Run all red-team tamper & RX page-tail smuggling negative controls on a valid certified exe. -/
private def tamperControls (a : Assert) (label : String) (bytes : ByteArray)
    (v : VerifiedExe) : IO Nat := do
  let coreSz := v.coreSize
  let pageEnd := X86.Exe.alignUp coreSz certPageSize
  let some shoff := X86.ELFRead.natural bytes 40 8
    | throw (IO.userError s!"{label}: missing e_shoff")
  let mut n := 0
  -- 1. RX page-tail code smuggling (`[coreSz .. pageEnd)`): NOP / RET / NUL!
  if coreSz < pageEnd then
    let mid := coreSz + (pageEnd - coreSz) / 2
    for (tag, off, byteVal) in [
        ("RX tail start NOP (0x90)", coreSz, (0x90 : UInt8)),
        ("RX tail mid NUL (0x00)", mid, (0x00 : UInt8)),
        ("RX tail end RET (0xC3)", pageEnd - 1, (0xC3 : UInt8))] do
      let mutImg := bytes.set! off byteVal
      expectTrailerRefused a s!"{label}: {tag}" mutImg
      expectRefused a s!"{label}: {tag}" mutImg
      n := n + 1
  -- 2. Trailing bytes appended past EOF
  for (tag, b) in [("trailing 0x00 byte", (0x00 : UInt8)), ("trailing 0xCC byte", trapByte)] do
    let mutImg := bytes.push b
    expectTrailerRefused a s!"{label}: {tag}" mutImg
    expectRefused a s!"{label}: {tag}" mutImg
    n := n + 1
  -- 3. Modified `core` bytes: e_entry, .text, .rodata/BPF, shell
  let coreProbes : List (String × Nat) := [
    ("core ELF e_entry", 24),
    ("core PT_LOAD p_flags", 64 + 4),
    ("core .text/note middle", coreSz / 3),
    ("core .rodata/BPF region", (coreSz * 2) / 3),
    ("core shell tail byte", coreSz - 1)
  ]
  for (tag, off) in coreProbes do
    if off < coreSz then
      let b := bytes.get! off
      let mutImg := bytes.set! off (b ^^^ 0x01)
      expectRefused a s!"{label}: {tag}" mutImg
      n := n + 1
  -- 4. Tampered `.ix.cert` magic & mode byte
  let badMagic := bytes.set! (pageEnd + 7) 0x00
  expectRefused a s!"{label}: bad .ix.cert magic" badMagic
  n := n + 1
  let badMode := bytes.set! (pageEnd + 8) 0x02
  expectRefused a s!"{label}: malformed mode 0x02 on v1 payload" badMode
  n := n + 1
  let badMode03 := bytes.set! (pageEnd + 8) 0x03
  expectRefused a s!"{label}: unsupported .ix.cert mode 0x03" badMode03
  n := n + 1
  let badLevel := bytes.set! (pageEnd + 9) ((bytes.get! (pageEnd + 9)) ||| 0x30)
  expectRefused a s!"{label}: invalid .ix.cert certLevel nibble" badLevel
  n := n + 1
  let badRoute := bytes.set! (pageEnd + 10) 0x04
  expectRefused a s!"{label}: invalid .ix.cert route byte" badRoute
  n := n + 1
  -- the verifier parses the certificate as the route the payload records, so every other valid
  -- route is refused (a different format, or a route the claim's policy does not admit)
  let routeByte := bytes.get! (pageEnd + 10)
  for r in [(0 : UInt8), 1, 2, 3] do
    if r != routeByte then
      expectRefused a s!"{label}: .ix.cert route byte {routeByte} flipped to {r}"
        (bytes.set! (pageEnd + 10) r)
      n := n + 1
  -- 5. Tampered `.ix.cert` payload internals (claim, cert text, embedded .ixe)
  let payloadEnd := pageEnd + v.payloadSize
  -- the shipped shape certificate closes the payload; the replay-only verifier does not read it,
  -- so the tail-byte control tampers the field before it, and the certificate is tampered below
  let shapeLen := match extractTrailer bytes with
    | .ok (_, pb) => match Payload.decode pb with | .ok p => p.shapeBytes.size | .error _ => 0
    | .error _ => 0
  let tailOff := if shapeLen > 0 then payloadEnd - 5 - shapeLen else payloadEnd - 1
  for (tag, off) in [
      ("tampered .ix.cert header/claim", pageEnd + 36),
      ("tampered .ix.cert mid-payload", pageEnd + (v.payloadSize - shapeLen) / 2),
      ("tampered .ix.cert tail byte", tailOff)] do
    if off < payloadEnd then
      let b := bytes.get! off
      let mutImg := bytes.set! off (b ^^^ 0x42)
      expectRefused a s!"{label}: {tag}" mutImg
      n := n + 1
  if shapeLen > 0 then
    let off := payloadEnd - 1
    let mutShape := bytes.set! off (bytes.get! off ^^^ 0x42)
    expect a (!(Exe.Cert.verifyExeBytesCertified .replayOnly mutShape).isOk)
      s!"{label}: a tampered shipped shape certificate is refused at the recorded level"
    n := n + 1
  -- 6. Tampered ELF64 section headers (SHF_ALLOC, e_shnum = 4, unaligned sh_offset, .shstrtab)
  let sh1 := shoff + shdrEntrySize
  let allocFlag := setU64LE bytes (sh1 + 8) 0x2 -- SHF_ALLOC!
  expectTrailerRefused a s!"{label}: SHF_ALLOC on .ix.cert" allocFlag
  expectRefused a s!"{label}: SHF_ALLOC on .ix.cert" allocFlag
  n := n + 1
  let unalignedOff := setU64LE bytes (sh1 + 24) coreSz
  expectTrailerRefused a s!"{label}: unaligned .ix.cert sh_offset" unalignedOff
  expectRefused a s!"{label}: unaligned .ix.cert sh_offset" unalignedOff
  n := n + 1
  let extraShdr := setU16LE bytes 60 4
  expectTrailerRefused a s!"{label}: e_shnum = 4" extraShdr
  expectRefused a s!"{label}: e_shnum = 4" extraShdr
  n := n + 1
  let shstrOff := pageEnd + v.payloadSize
  let badShstr := bytes.set! (shstrOff + 5) 0x58 -- `.ix.cXrt`
  expectTrailerRefused a s!"{label}: tampered .shstrtab" badShstr
  expectRefused a s!"{label}: tampered .shstrtab" badShstr
  n := n + 1
  -- Non-zero alignment pad byte between .shstrtab and SHT (if pad > 0)
  let shstrEnd := shstrOff + shstrtabBytes.size
  if shstrEnd < shoff then
    let badPad := bytes.set! shstrEnd 0xFF
    expectTrailerRefused a s!"{label}: non-zero SHT alignment pad" badPad
    expectRefused a s!"{label}: non-zero SHT alignment pad" badPad
    n := n + 1
  return n

private def stdinPart (a : Assert) (o : Options) (work : FilePath) : IO (Array String) := do
  let mut out : Array String := #[]
  -- Certified `--exe --stdin --embed-cert` (`fixtures/stdin/xor.ixe`, `XorZero.lean`):
  -- 1. Grounded immortal (`--rc off`, Mode 0x01); `--rc auto` takes the plain-RC route of 2.
  let stdinDir := "fixtures/stdin"
  let xorExe := work / "xor_stdin_cert"
  let xorCertFile := work / "xor_stdin.cert"
  let xorTarget := "40e444b54ffbecd5276f1cd5e62aa67be785e5869f8dec193fbc25e71109754f"
  let (cXorOut, cXor) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["compile", s!"{stdinDir}/xor.ixe",
     "--root", s!"entry={xorTarget}", "--rc", "off", "--exe", xorExe.toString, "--stdin",
     "--embed-cert", "--emit-cert", xorCertFile.toString])
  expectEq a cXor 0 s!"default grounded ixcc compile --exe --stdin --embed-cert (XorZero): {cXorOut}"
  let (ccXorOut, ccXor) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["check-cert", s!"{stdinDir}/xor.ixe",
     "--root", s!"entry={xorTarget}", "--stdin", "--cert", xorCertFile.toString])
  expectEq a ccXor 0 s!"ixcc check-cert --stdin on emitted zero-RC stdin cert (XorZero): {ccXorOut}"
  let (ccXorIsaOut, ccXorIsa) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["check-cert", s!"{stdinDir}/xor.ixe",
     "--root", s!"entry={xorTarget}", "--stdin", "--isa", "base", "--cert", xorCertFile.toString])
  expectEq a ccXorIsa 0 s!"ixcc check-cert --stdin --isa base on a base-clean stdin cert (XorZero): {ccXorIsaOut}"
  expect a ((ccXorIsaOut.splitOn "requires: x86_64-base").length > 1)
    s!"check-cert --stdin reports the tier it checked: {ccXorIsaOut}"
  expect a (ccXorOut.contains "certification: replay-only" && ccXorOut.contains "No executable was checked")
    "check-cert reports its scope without --stats"
  let xorBytes ← IO.FS.readBinFile xorExe
  let (_, noExe) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["check-cert", s!"{stdinDir}/xor.ixe", "--root", s!"entry={xorTarget}",
     "--stdin", "--cert", xorCertFile.toString, "--exe", xorExe.toString])
  expectEq a noExe 2 "check-cert refuses --exe"
  expect a ((← IO.FS.readBinFile xorExe) == xorBytes) "check-cert preserved the existing executable"
  let vgXor ← match verifyExeBytesGroundedBytes xorBytes with
    | .ok vg => pure vg
    | .error e => throw (IO.userError s!"verifyExeBytesGroundedBytes (XorZero): {e.render}")
  let vXor := vgXor.verified
  expect a (vXor.exeKind == .bytes) s!"XorZero verified exeKind == bytes (got {repr vXor.exeKind})"
  expect a (vXor.certLevel == .grounded) s!"XorZero verified certLevel == grounded (got {vXor.certLevel.render})"
  expect a (vXor.claim.policy == .immortal || vXor.claim.policy == .zeroRc)
    s!"XorZero verified policy is immortal/zeroRc (got {repr vXor.claim.policy})"
  expect a (vgXor.abi.convention matches .stdinBytes _)
    "XorZero grounded ABI convention is stdinBytes"
  match Exe.Cert.verifyExeBytesCertified .replayOnly xorBytes with
  | .ok vc =>
    expect a (vc.enforcedLevel == .grounded && vc.abi?.isSome)
      s!"anti-downgrade: Exe.Cert.verifyExeBytesCertified .replayOnly on grounded stdin must enforce .grounded (got {vc.enforcedLevel.render})"
  | .error e =>
    expect a false s!"Exe.Cert.verifyExeBytesCertified .replayOnly on grounded stdin failed: {e.render}"
  let vXorAny ← match verifyExeBytesAny xorBytes with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"verifyExeBytesAny (XorZero): {e.render}")
  expect a (vXorAny.claim == vXor.claim && vXorAny.exeKind == .bytes)
    "verifyExeBytesAny agrees with verifyExeBytesGroundedBytes on XorZero"
  let xorTrapFree ← restampPayload xorBytes fun p => { p with trapAllowed := false }
  match Exe.Cert.verifyExeBytesCertified .grounded xorTrapFree with
  | .error e => expect a (e.code == "exe.cert.trap") s!"format 2: a standard-input trailer re-stamped on the scalar shape route is refused (got {e.render})"
  | .ok _ => expect a false "format 2: a standard-input trailer re-stamped on the scalar shape route was accepted"
  checkHardenedLayout a "xor_stdin_cert" xorBytes vXor.coreSize
  let (vcXorOut, vcXor) ← IO.FS.withIsolatedStreams (IxCC.Cli.main ["verify-exe", xorExe.toString])
  expectEq a vcXor 0 s!"default grounded ixcc verify-exe (XorZero --stdin): {vcXorOut}"
  expect a (vcXorOut.contains "ABI: stdin bytes" && vcXorOut.contains "#0 = " &&
    vcXorOut.contains "#1 = " && vcXorOut.contains "no expected target" &&
    vcXorOut.contains "no expected environment") "verify-exe reports grounded enum mapping and unpinned identities"
  let (pinnedOut, pinnedCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["verify-exe", xorExe.toString, "--expect-target", xorTarget, "--expect-env", vXor.claim.env.toHex, "--stats"])
  expectEq a pinnedCode 0 "pinned stdin verification"
  expect a (pinnedOut.contains "unauthenticated root names" && !pinnedOut.contains "no expected")
    "pinned verification distinguishes root labels from authenticated addresses"
  let nXorTamper ← tamperControls a "xor_stdin_cert" xorBytes vXor
  if o.run then
    runCheckedStdin a "xor_stdin_cert empty" xorExe [] ByteArray.empty 0 "#1\n" ""
    runCheckedStdin a "xor_stdin_cert 1-byte 0x41" xorExe [] (ByteArray.mk #[0x41]) 0 "#0\n" ""
    runCheckedStdin a "xor_stdin_cert 1-byte 0x00" xorExe [] (ByteArray.mk #[0x00]) 0 "#1\n" ""
    runCheckedStdin a "xor_stdin_cert 2-byte AA" xorExe [] (ByteArray.mk #[0x41, 0x41]) 0 "#1\n" ""
    runCheckedStdin a "xor_stdin_cert 2-byte AB" xorExe [] (ByteArray.mk #[0x41, 0x42]) 0 "#0\n" ""
    runCheckedStdin a "xor_stdin_cert 4-byte abc\\x60" xorExe [] (ByteArray.mk #[0x61, 0x62, 0x63, 0x60]) 0 "#1\n" ""
    runCheckedStdin a "xor_stdin_cert wrong argc" xorExe ["extra"] ByteArray.empty 2 ""
      "ixcc: expected no arguments; the input is read from standard input\n"
  out := out.push s!"xor_stdin_cert (stdin grounded): core {vXor.coreSize} B, total {xorBytes.size} B, {nXorTamper} tamper/smuggling controls refused"

  -- 2. Default grounded plain-RC + `--opt` + Mode `0x02` stdin (`fixtures/stdin/xor.ixe`)
  let xorRcOptExe := work / "xor_stdin_rc_opt_cert"
  let xorRcOptCertFile := work / "xor_stdin_rc_opt.cert"
  let (cXorRcOut, cXorRc) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["compile", s!"{stdinDir}/xor.ixe",
     "--root", s!"entry={xorTarget}", "--rc", "on", "--opt",
     "--exe", xorRcOptExe.toString, "--stdin", "--embed-cert", "--cert-mode", "02",
     "--emit-cert", xorRcOptCertFile.toString])
  expectEq a cXorRc 0 s!"default grounded ixcc compile --rc on --opt --stdin --embed-cert --cert-mode 02 (XorZero): {cXorRcOut}"
  let (ccXorRcOut, ccXorRc) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["check-cert", s!"{stdinDir}/xor.ixe",
     "--root", s!"entry={xorTarget}", "--stdin", "--cert", xorRcOptCertFile.toString])
  expectEq a ccXorRc 0 s!"ixcc check-cert --stdin on emitted plain-RC --opt stdin cert (XorZero): {ccXorRcOut}"
  -- Negative control: plain `check-cert` without `--stdin` must reject a `--stdin` plain-RC cert
  let (_, ccXorRcNoStdin) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["check-cert", s!"{stdinDir}/xor.ixe",
     "--root", s!"entry={xorTarget}", "--cert", xorRcOptCertFile.toString])
  expect a (ccXorRcNoStdin != 0)
    "negative control: ixcc check-cert without --stdin refuses plain-RC --stdin cert"
  -- Negative control: `compile --stdin` without `--exe` remains a usage error (exit 2)
  let (_, cStdinNoExe) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["compile", s!"{stdinDir}/xor.ixe",
     "--root", s!"entry={xorTarget}", "--stdin", "-o", (work / "xor_no_exe.o").toString])
  expectEq a cStdinNoExe 2
    "negative control: ixcc compile --stdin without --exe rejected as usage error (exit 2)"
  let xorRcOptBytes ← IO.FS.readBinFile xorRcOptExe
  let vcXorRc ← match Exe.Cert.verifyExeBytesCertified .grounded xorRcOptBytes with
    | .ok vc => pure vc
    | .error e => throw (IO.userError s!"Exe.Cert.verifyExeBytesCertified .grounded (XorZero rc+opt mode 02): {e.render}")
  expect a (vcXorRc.enforcedLevel == .grounded && vcXorRc.abi?.isSome)
    "XorZero rc+opt mode 02 enforcedLevel == grounded with stdinBytes ABI"
  expect a (vcXorRc.verified.exeKind == .bytes && vcXorRc.verified.claim.policy == .plainRc &&
            vcXorRc.verified.certMode == modeSuccinct)
    s!"XorZero rc+opt mode 02 kind/policy/mode check (got {repr vcXorRc.verified.exeKind}, {repr vcXorRc.verified.claim.policy}, {vcXorRc.verified.certMode})"
  let (vcXorRcCliOut, vcXorRcCli) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["verify-exe", xorRcOptExe.toString])
  expectEq a vcXorRcCli 0 s!"default grounded ixcc verify-exe (XorZero --rc on --opt --stdin mode 02): {vcXorRcCliOut}"
  -- Tamper a single core byte and verify grounded stdin verifier refuses it
  let badXorRcBytes := xorRcOptBytes.set! 16 (xorRcOptBytes.get! 16 ^^^ 0xff)
  expect a (!(Exe.Cert.verifyExeBytesCertified .grounded badXorRcBytes).isOk)
    "tamper control: flipping a core byte in XorZero rc+opt mode 02 refused by verifyExeBytesCertified .grounded"
  if o.run then
    runCheckedStdin a "xor_stdin_rc_opt_cert empty" xorRcOptExe [] ByteArray.empty 0 "#1\n" ""
    runCheckedStdin a "xor_stdin_rc_opt_cert 2-byte AA" xorRcOptExe [] (ByteArray.mk #[0x41, 0x41]) 0 "#1\n" ""
    runCheckedStdin a "xor_stdin_rc_opt_cert 2-byte AB" xorRcOptExe [] (ByteArray.mk #[0x41, 0x42]) 0 "#0\n" ""
  out := out.push s!"xor_stdin_rc_opt_cert (stdin rc+opt mode 02 grounded): core {vcXorRc.verified.coreSize} B, total {xorRcOptBytes.size} B"

  -- 3. Unified Mode `0x03` grounded counted-cells `--nat-cells --stdin` (`--opt` and `--no-opt`)
  -- Negative control: raw `xor.ixe` calls `Nat.beq` without a checked `NatLib` entry, so
  -- `--nat-cells --stdin` declines cleanly with `natlib.missing`.
  let (cXorMissingOut, cXorMissing) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["compile", s!"{stdinDir}/xor.ixe",
     "--root", s!"entry={xorTarget}", "--nat-cells",
     "--exe", (work / "xor_missing_m03").toString, "--stdin", "--embed-cert"])
  expect a (cXorMissing == 1 && cXorMissingOut.contains "natlib.missing")
    s!"negative control: xor.ixe without NatLib declines with natlib.missing (exit {cXorMissing}): {cXorMissingOut}"
  -- Derive a `NatLib`-free `ByteArray → Bool` closure (`evenLenXor`, exercising `ByteArray.data`,
  -- `Array.toList`, `xorList` / `UInt8.xor`, `List.rec`, and `Bool.rec`, returning `#1` iff stdin
  -- byte length is even) inside `xor.ixe`'s role-bound kernel environment.
  let xorRawBytes ← IO.FS.readBinFile s!"{stdinDir}/xor.ixe"
  let xorEnv ← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv xorRawBytes)
  let some xorAddr := IxCC.Ixon.Address.fromString xorTarget
    | throw (IO.userError "bad xorTarget hex")
  let some xorRawConst := xorEnv.consts[xorAddr]?
    | throw (IO.userError "xorTarget missing from xor.ixe")
  let xorConst ← IO.ofExcept (IxCC.Ixon.V3.decodeConstant xorRawConst)
  let xorInp ← IO.ofExcept ((Recheck.ingressAuto xorRawBytes [s!"entry={xorTarget}"]).mapError (·.render))
  let xp := xorInp.program
  let some trueC := xp.known.boolTrue | throw (IO.userError "xor.ixe missing Bool.true")
  let some falseC := xp.known.boolFalse | throw (IO.userError "xor.ixe missing Bool.false")
  let some listNil := xp.known.listNil | throw (IO.userError "xor.ixe missing List.nil")
  let some listCons := xp.known.listCons | throw (IO.userError "xor.ixe missing List.cons")
  let some listC := (match xp.decl? listNil with | some (.ctor _ _ ind _ _ _ _) => some ind | _ => none)
    | throw (IO.userError "xor.ixe missing List inductive")
  let mut listRecAddr? : Option IxCC.Ixon.Address := none
  let mut boolRecAddr? : Option IxCC.Ixon.Address := none
  for i in [:xp.size] do
    match xp.decl? i with
    | some (.recr _ _ 2 _ _ _ _ _ rules _) =>
      if rules.length == 2 && rules[0]?.map (·.ctor) == some listNil then
        listRecAddr? := some (xp.addr i)
    | some (.recr _ _ 1 _ _ _ _ _ rules _) =>
      if rules.length == 2 && rules[0]?.map (·.ctor) == some falseC then
        boolRecAddr? := some (xp.addr i)
    | _ => pure ()
  let some listRecAddr := listRecAddr? | throw (IO.userError "xor.ixe missing List.rec")
  let some boolRecAddr := boolRecAddr? | throw (IO.userError "xor.ixe missing Bool.rec")
  let m03Refs := xorConst.value.refs ++
    #[listRecAddr, xp.addr listC, xp.addr trueC, xp.addr falseC, boolRecAddr, xp.addr listCons]
  let m03Univs := xorConst.value.univs ++ #[.succ .zero]
  let u1Idx := UInt64.ofNat xorConst.value.univs.size
  let listU8 : IxCC.Ixon.V3.Expr := .app (.ref 13 #[0]) (.share 0)
  let bytesList : IxCC.Ixon.V3.Expr := .app (.app (.ref 8 #[0]) (.share 0)) (.app (.ref 2 #[]) (.var 0))
  let xorU8 : IxCC.Ixon.V3.Expr := .app (.app (.ref 10 #[]) bytesList) (.share 1)
  let consList : IxCC.Ixon.V3.Expr := .app (.app (.app (.ref 17 #[0]) (.share 0)) xorU8) bytesList
  let notBool (e : IxCC.Ixon.V3.Expr) : IxCC.Ixon.V3.Expr :=
    .app (.app (.app (.app (.ref 16 #[u1Idx]) (.lam (.ref 5 #[]) (.ref 5 #[]))) (.ref 14 #[])) (.ref 15 #[])) e
  let m03Body : IxCC.Ixon.V3.Expr :=
    .app (.app (.app (.app (.app (.ref 12 #[u1Idx, 0]) (.share 0))
      (.lam listU8 (.ref 5 #[])))
      (.ref 15 #[]))
      (.lam (.share 0) (.lam listU8 (.lam (.ref 5 #[]) (notBool (.var 0))))))
      consList
  let m03Const : IxCC.Ixon.V3.Constant :=
    { xorConst.value with
      info := .defn {
        kind := .defn, safety := .safe, asserts := {}, lvls := 0,
        typ := .all (.ref 4 #[]) (.ref 5 #[]),
        value := .lam (.ref 4 #[]) m03Body }
      refs := m03Refs, univs := m03Univs, binders := #[] }
  let (m03Env, m03RootAddr) := IxCCTests.IxonV3.Builder.store xorEnv m03Const
  let m03Target := m03RootAddr.toHex
  let xorM03Ixe := work / "xor_m03.ixe"
  IO.FS.writeBinFile xorM03Ixe (IxCCTests.Recheck.Hostile.bytes m03Env)

  let xorM03Exe := work / "xor_stdin_m03_cert"
  let xorM03CertFile := work / "xor_stdin_m03.cert"
  let (cXorM03Out, cXorM03) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["compile", xorM03Ixe.toString,
     "--root", s!"entry={m03Target}", "--nat-cells",
     "--exe", xorM03Exe.toString, "--stdin", "--embed-cert",
     "--emit-cert", xorM03CertFile.toString])
  expectEq a cXorM03 0 s!"default grounded ixcc compile --nat-cells --stdin (evenLenXor): {cXorM03Out}"
  expect a (cXorM03Out.contains "mode 0x03" && cXorM03Out.contains "certification: grounded" &&
    !cXorM03Out.contains "trap-allowing")
    s!"Mode 0x03 --nat-cells --stdin compile output should be unconditionally grounded: {cXorM03Out}"
  let (ccXorM03Out, ccXorM03) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["check-cert", xorM03Ixe.toString,
     "--root", s!"entry={m03Target}", "--nat-cells", "--stdin", "--cert", xorM03CertFile.toString])
  expectEq a ccXorM03 0 s!"ixcc check-cert --nat-cells --stdin (evenLenXor): {ccXorM03Out}"
  -- Negative control: `check-cert --nat-cells` without `--stdin` must reject a `--stdin` cells cert
  let (_, ccXorM03NoStdin) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["check-cert", xorM03Ixe.toString,
     "--root", s!"entry={m03Target}", "--nat-cells", "--cert", xorM03CertFile.toString])
  expect a (ccXorM03NoStdin != 0)
    "negative control: ixcc check-cert --nat-cells without --stdin refuses --stdin cells cert"
  -- `--no-opt` Mode `0x03` `--nat-cells --stdin`
  let xorM03UnoptExe := work / "xor_stdin_m03_unopt_cert"
  let (cXorM03UnoptOut, cXorM03Unopt) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["compile", xorM03Ixe.toString,
     "--root", s!"entry={m03Target}", "--nat-cells", "--no-opt",
     "--exe", xorM03UnoptExe.toString, "--stdin", "--embed-cert"])
  expectEq a cXorM03Unopt 0 s!"ixcc compile --nat-cells --no-opt --stdin (evenLenXor): {cXorM03UnoptOut}"
  let xorM03Bytes ← IO.FS.readBinFile xorM03Exe
  let vgXorM03 ← match Exe.Cert.verifyCellsExeBytesGroundedBytes xorM03Bytes with
    | .ok vg => pure vg
    | .error e => throw (IO.userError s!"verifyCellsExeBytesGroundedBytes (evenLenXor): {e.render}")
  expect a (vgXorM03.isOpt && vgXorM03.claim.roleTable.isSome &&
    (vgXorM03.abi.convention matches .stdinBytes _))
    "evenLenXor Mode 0x03 stdin verified as cells-opt with stdinBytes ABI and non-empty roleTable"
  -- Negative control: plain-argv Mode `0x03` verifier must refuse an `isStdin = true` ELF
  match Exe.Cert.verifyCellsExeBytesGrounded xorM03Bytes with
  | .ok _ => expect a false "verifyCellsExeBytesGrounded accepted Mode 0x03 stdin ELF"
  | .error e =>
    expect a (e.code == "exe.cert.mode")
      s!"Mode 0x03 stdin refused by plain-argv verifier: expected exe.cert.mode, got {e.code}"
  -- Negative control: tampered core byte rejected by `verifyCellsExeBytesGroundedBytes`
  let badXorM03Bytes := xorM03Bytes.set! 16 (xorM03Bytes.get! 16 ^^^ 0xff)
  expect a (!(Exe.Cert.verifyCellsExeBytesGroundedBytes badXorM03Bytes).isOk)
    "tamper control: flipping a core byte in evenLenXor Mode 0x03 stdin refused"
  -- Negative control: unpinned `roleTable = none` claim rejected by `verifyCellsExeBytesGroundedBytes`
  match X86.Exe.Cert.extractTrailer xorM03Bytes with
  | .error e => expect a false s!"evenLenXor Mode 0x03 extractTrailer: {e.render}"
  | .ok (_, m03PayloadBytes) =>
    match Exe.Cert.CellsGroundedPayload.decode m03PayloadBytes with
    | .error e => expect a false s!"evenLenXor Mode 0x03 decode payload: {e.render}"
    | .ok m03Payload =>
      let coreM03 ← IO.ofExcept ((Recheck.RcReplay.buildCellsBytesExeBytes vgXorM03.art vgXorM03.layout).mapError (·.render))
      let badRolePayload := { m03Payload with claimBytes := ({ vgXorM03.claim with roleTable := none }).toClaimBytes }
      match Exe.Cert.attachCellsGroundedTrailer coreM03 badRolePayload with
      | .error e => expect a false s!"attach badRolePayload: {e.render}"
      | .ok badRoleExe =>
        match Exe.Cert.verifyCellsExeBytesGroundedBytes badRoleExe with
        | .ok _ => expect a false "verifyCellsExeBytesGroundedBytes accepted roleTable = none"
        | .error e =>
          expect a (e.code == "exe.cert.claim")
            s!"Mode 0x03 stdin roleTable = none: expected exe.cert.claim, got {e.code}: {e.message}"
  -- CLI `verify-exe` both WITH `--nat-cells` and via automatic Mode `0x03` dispatch WITHOUT `--nat-cells`
  let (vcM03NcOut, vcM03Nc) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["verify-exe", xorM03Exe.toString, "--nat-cells",
     "--expect-target", m03Target, "--expect-env", vgXorM03.claim.env.toHex, "--stats"])
  expectEq a vcM03Nc 0 s!"ixcc verify-exe --nat-cells (evenLenXor Mode 0x03 stdin): {vcM03NcOut}"
  expect a (vcM03NcOut.contains "mode 0x03" && vcM03NcOut.contains "stdin" &&
    vcM03NcOut.contains "certification: grounded" && !vcM03NcOut.contains "trap-allowing" &&
    vcM03NcOut.contains "ABI: stdin bytes")
    s!"verify-exe --nat-cells Mode 0x03 stdin output check: {vcM03NcOut}"
  let (vcM03AutoOut, vcM03Auto) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["verify-exe", xorM03Exe.toString])
  expectEq a vcM03Auto 0 s!"ixcc verify-exe auto-dispatch (evenLenXor Mode 0x03 stdin): {vcM03AutoOut}"
  expect a (vcM03AutoOut.contains "mode 0x03" && vcM03AutoOut.contains "certification: grounded" &&
    !vcM03AutoOut.contains "trap-allowing")
    s!"verify-exe auto-dispatch Mode 0x03 stdin output check: {vcM03AutoOut}"
  let (_, vcM03Shape) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["verify-exe", xorM03Exe.toString, "--shape-only"])
  expectEq a vcM03Shape 3 "verify-exe --shape-only refuses Mode 0x03 stdin executable"
  if o.run then
    runCheckedStdin a "xor_stdin_m03_cert empty" xorM03Exe [] ByteArray.empty 0 "#1\n" ""
    runCheckedStdin a "xor_stdin_m03_cert 1-byte A" xorM03Exe [] (ByteArray.mk #[0x41]) 0 "#0\n" ""
    runCheckedStdin a "xor_stdin_m03_cert 2-byte AA" xorM03Exe [] (ByteArray.mk #[0x41, 0x41]) 0 "#1\n" ""
    runCheckedStdin a "xor_stdin_m03_cert 3-byte ABC" xorM03Exe [] (ByteArray.mk #[0x41, 0x42, 0x43]) 0 "#0\n" ""
    runCheckedStdin a "xor_stdin_m03_cert 4-byte ABCD" xorM03Exe [] (ByteArray.mk #[0x41, 0x42, 0x43, 0x44]) 0 "#1\n" ""
    runCheckedStdin a "xor_stdin_m03_cert wrong argc" xorM03Exe ["extra"] ByteArray.empty 2 ""
      "ixcc: expected no arguments; the input is read from standard input\n"
    runCheckedStdin a "xor_stdin_m03_unopt 2-byte AA" xorM03UnoptExe [] (ByteArray.mk #[0x41, 0x41]) 0 "#1\n" ""
    runCheckedStdin a "xor_stdin_m03_unopt 3-byte ABC" xorM03UnoptExe [] (ByteArray.mk #[0x41, 0x42, 0x43]) 0 "#0\n" ""
  out := out.push s!"xor_stdin_m03_cert (stdin --nat-cells mode 0x03 grounded): core {vgXorM03.coreSize} B, total {xorM03Bytes.size} B"
  return out

/-- `bytes` with the format byte of its trailer's payload magic set to `v`. -/
private def reformatPayload (bytes : ByteArray) (v : UInt8) : IO ByteArray := do
  let (coreSz, payBytes) ← IO.ofExcept ((extractTrailer bytes).mapError (·.render))
  IO.ofExcept ((attachTrailer (zeroShdr (bytes.extract 0 coreSz)) (payBytes.set! 7 v)).mapError
    (·.render))

/-- `CertLevel` defaults, anti-downgrade and shape/grounding refusal controls (S7-5), over
executables built earlier in `part`. -/
private def s75Part (a : Assert) (o : Options) (work : FilePath) (fx : String)
    (fibRcBytes : ByteArray) (fibM2Exe machExe : FilePath) : IO (Array String) := do
  let mut out : Array String := #[]
  -- 9. S7-5: Default grounded `--certified`, `CertLevel` anti-downgrade, & shape/grounding negative controls (R4H1-8)
  let fibTargetHex := "bff09ab49091f7e949d3d5ea3cfd4612a58c2e9fe82bd9d93993c2ae83e9d529"
  let fibCertExe := work / "fib_certified_default"
  let (cCertOut, cCertDef) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["compile", s!"{fx}/fib.ixe", "--root", fibTargetHex, "--no-opt", "--exe", fibCertExe.toString, "--embed-cert"])
  expectEq a cCertDef 0 s!"S7-5: default-level ixcc compile --no-opt --exe --embed-cert (fib default path): {cCertOut}"
  expect a ((cCertOut.splitOn "certification: grounded").length > 1)
    s!"S7-5: default compile stdout must report grounded certification: {cCertOut}"
  let fibCertBytes ← IO.FS.readBinFile fibCertExe
  let vgFib ← match Exe.Cert.verifyExeBytesGrounded fibCertBytes with
    | .ok vg => pure vg
    | .error e => throw (IO.userError s!"S7-5: verifyExeBytesGrounded (fib): {e.render}")
  expect a (vgFib.verified.exeKind == .plain && vgFib.verified.certLevel == .grounded)
    "S7-5: verifyExeBytesGrounded verified fib (plain, grounded)"
  let rcOk : Bool := match Exe.Cert.verifyExeBytesGrounded fibRcBytes with
    | .ok vg => vg.verified.claim.policy == .plainRc && vg.verified.certLevel == .grounded
    | .error _ => false
  expect a rcOk "S7-5: verifyExeBytesGrounded verifies default fib --rc on (plain-RC --opt, grounded)"
  -- the trailer records the shape route: fib is on the scalar shape route
  expect a ((trailerTrapAllowed fibCertBytes).toOption == some false) "format 2: fib's trailer records the scalar shape route"
  -- format 1 is refused by name, never read as format 2
  let fibV1 ← reformatPayload fibCertBytes 1
  match Exe.Cert.verifyExeBytesCertified .replayOnly fibV1 with
  | .error e => expect a ((e.message.splitOn "format 1").length > 1) s!"format 2: a format-1 trailer is refused by name (got {e.render})"
  | .ok _ => expect a false "format 2: a format-1 trailer was accepted"
  -- format 2 did not record the replay route: refused by name, never read as format 3
  let fibV2 ← reformatPayload fibCertBytes 2
  match Exe.Cert.verifyExeBytesCertified .replayOnly fibV2 with
  | .error e => expect a ((e.message.splitOn "format 2").length > 1) s!"format 3: a format-2 trailer is refused by name (got {e.render})"
  | .ok _ => expect a false "format 3: a format-2 trailer was accepted"
  -- the shipped shape certificate is what the verifier checks: dropping or emptying it is refused
  let fibNoShape ← restampPayload fibCertBytes fun p => { p with shapeBytes := ByteArray.empty }
  match Exe.Cert.verifyExeBytesCertified .grounded fibNoShape with
  | .error e => expect a (e.code == "shape.decode") s!"format 2: a trailer without its shape certificate is refused (got {e.render})"
  | .ok _ => expect a false "format 2: a trailer without its shape certificate was accepted"
  let fibEmptyShape ← restampPayload fibCertBytes fun p =>
    { p with shapeBytes := Shape.Codec.encode { insts := [], enums := [], datas := [] } }
  expect a (!(Exe.Cert.verifyExeBytesCertified .grounded fibEmptyShape).isOk)
    "format 2: a tampered (empty) shape certificate is refused"
  expect a (!(Exe.Cert.verifyExeBytesCertified .shaped fibEmptyShape).isOk)
    "format 2: a tampered (empty) shape certificate is refused at the shaped level"
  -- Grounded `--opt` on the zero-RC route (fib, gcd), the plain-RC route (fib --rc on), and an
  -- allocating list program (`Resource.heapList`, plain-RC under --rc auto), by default and
  -- with an explicit --grounded
  let resDir0 := "fixtures/corpus/phase1-resource"
  for (name, ixe, roots, extra, run?) in [
      ("fib", s!"{fx}/fib.ixe", ([] : List String), ["--opt", "--grounded"], (none : Option (String × String))),
      ("gcd", s!"{fx}/gcd.ixe", [], ["--opt", "--grounded"], none),
      ("fib_rc", s!"{fx}/fib.ixe", [], ["--opt", "--grounded", "--rc", "on"], none),
      ("heaplist", s!"{resDir0}/resource.ixe", ["Resource.heapList"],
        ["--opt", "--grounded"], some ("1000", "1000\n")),
      ("heaplist_default", s!"{resDir0}/resource.ixe", ["Resource.heapList"],
        [], some ("37", "37\n"))] do
    let gExe := work / s!"{name}_opt_grounded"
    let rArgs ← rootArgsFor ixe roots
    let (gOut, gCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
      (["compile", ixe] ++ rArgs ++ extra ++ ["--exe", gExe.toString, "--embed-cert"]))
    expectEq a gCode 0 s!"S7-5: ixcc compile {extra} ({name}): {gOut}"
    expect a ((gOut.splitOn "certification: grounded").length > 1)
      s!"S7-5: compile --opt --grounded ({name}) must report grounded certification: {gOut}"
    let gBytes ← IO.FS.readBinFile gExe
    let vgOk : Bool := match Exe.Cert.verifyExeBytesGrounded gBytes with
      | .ok vg => vg.verified.certLevel == .grounded
      | .error _ => false
    expect a vgOk s!"S7-5: verifyExeBytesGrounded verifies {name} --opt (grounded)"
    let vcOk : Bool := match Exe.Cert.verifyExeBytesCertified .grounded gBytes with
      | .ok c => c.enforcedLevel == .grounded
      | .error _ => false
    expect a vcOk s!"S7-5: verifyExeBytesCertified .grounded accepts {name} --opt"
    let (gvOut, gvCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main ["verify-exe", gExe.toString, "--grounded"])
    expectEq a gvCode 0 s!"S7-5: ixcc verify-exe --grounded ({name} --opt): {gvOut}"
    let (gdOut, gdCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main ["verify-exe", gExe.toString])
    expect a (gdCode == 0 && (gdOut.splitOn "certification: grounded").length > 1)
      s!"S7-5: default verify-exe reports grounded ({name}): {gdOut}"
    if o.run then
      if let some (arg, expected) := run? then
        runChecked a s!"{name} {arg}" gExe [arg] 0 expected ""
  let fibRef := s!"{fx}/fib.ixe" :: (← rootArgsFor s!"{fx}/fib.ixe" [])
  for (label, flags, code) in [
      ("--bignat (unknown option)", ["--bignat"], (2 : UInt32)),
      ("--opt --grounded --machine", ["--opt", "--grounded", "--machine"], 2)] do
    let rExe := work / "fib_opt_grounded_refused"
    let (rOut, rCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
      (["compile"] ++ fibRef ++ flags ++ ["--exe", rExe.toString, "--embed-cert"]))
    expectEq a rCode code s!"S7-5: compile {label} refused: {rOut}"
    expect a (!(← rExe.pathExists)) s!"S7-5: compile {label} left an executable behind"
  let k1Ixe := "fixtures/ixon-v4/k1/k1.ixe"
  let k1Roots ← rootArgsFor k1Ixe ["K1.fib", "K1.gcd"]
  let (mrOut, mrCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    (["compile", k1Ixe] ++ k1Roots ++ ["--opt", "--grounded",
     "-o", (work / "k1_multiroot_grounded.o").toString]))
  expect a (mrCode != 0 && (mrOut.splitOn "ground.multiroot").length > 1)
    s!"S7-5: compile --opt --grounded with several roots refused with ground.multiroot (exit {mrCode}): {mrOut}"
  -- Routes grounding does not cover are refused at the default level, naming --shape-only, and
  -- accepted at --shape-only
  let mdObj := work / "k1_multiroot_default.o"
  let (mdOut, mdCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    (["compile", k1Ixe] ++ k1Roots ++ ["-o", mdObj.toString]))
  expect a (mdCode == 1 && (mdOut.splitOn "ground.multiroot").length > 1 &&
      (mdOut.splitOn IxCC.Cli.shapeOnlyHint).length > 1 &&
      (mdOut.splitOn "certification:").length == 1 && !(← mdObj.pathExists))
    s!"S7-5: default compile with several roots refused naming --shape-only, nothing written (exit {mdCode}): {mdOut}"
  let (msOut, msCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    (["compile", k1Ixe] ++ k1Roots ++ ["--shape-only", "-o", (work / "k1_multiroot_shaped.o").toString]))
  expect a (msCode == 0 && (msOut.splitOn "certification: shaped").length > 1 &&
      (msOut.splitOn "ixcc: note").length == 1)
    s!"S7-5: compile --shape-only with several roots accepted at shaped (exit {msCode}): {msOut}"
  let mchExe := work / "mach_default_refused"
  let machIxe := "fixtures/corpus/phase1-machines/machines.ixe"
  let machRoot ← rootArgsFor machIxe ["Machines.fibMain"]
  let (mcOut, mcCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    (["compile", machIxe] ++ machRoot ++ ["--exe", mchExe.toString, "--machine"]))
  expect a (mcCode == 2 && (mcOut.splitOn "refuses --machine").length > 1 &&
      (mcOut.splitOn IxCC.Cli.shapeOnlyHint).length > 1 && !(← mchExe.pathExists))
    s!"S7-5: default compile --machine refused naming --shape-only, nothing written (exit {mcCode}): {mcOut}"
  -- A pair root: HOOK (a) types it (a first-order data root of `Nat`s on plain RC); the scalar
  -- grounding refuses its result type and the data-result gate grounds it, so the default and
  -- --grounded levels are both grounded, without a note
  let pairRef := ["fixtures/ixon-v4/bench-pairs/const_fold.ixe", "--root", "entry", "--rc", "on", "--opt"]
  let (prOut, prCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    (["compile"] ++ pairRef ++ ["-o", (work / "const_fold_default.o").toString]))
  expect a (prCode == 0 && (prOut.splitOn "certification: grounded, data result (").length > 1 &&
      (prOut.splitOn "Tier1/Tier2 grounding verified").length == 1 &&
      (prOut.splitOn "ixcc: note").length == 1)
    s!"S7-5: default compile of a pair root is grounded by the data-result gate (exit {prCode}): {prOut}"
  let (pgOut, pgCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    (["compile"] ++ pairRef ++ ["--grounded", "-o", (work / "const_fold_grounded.o").toString]))
  expect a (pgCode == 0 && (pgOut.splitOn "certification: grounded, data result (").length > 1)
    s!"S7-5: compile --grounded of a pair root accepted by the data-result gate (exit {pgCode}): {pgOut}"
  -- the data-result gate covers object output only: at the default level an executable of a pair
  -- root is refused by grounding, naming --shape-only; under --shape-only the executable writer
  -- declines it
  let pairExe := work / "const_fold_exe"
  let (pdOut, pdCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    (["compile"] ++ pairRef ++ ["--exe", pairExe.toString, "--embed-cert"]))
  expect a (pdCode == 1 && (pdOut.splitOn "ground.").length > 1 &&
      (pdOut.splitOn IxCC.Cli.shapeOnlyHint).length > 1 &&
      (pdOut.splitOn "certification:").length == 1 && !(← pairExe.pathExists))
    s!"S7-5: default compile --exe of a pair root refused by grounding naming --shape-only (exit {pdCode}): {pdOut}"
  let (peOut, peCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    (["compile"] ++ pairRef ++ ["--exe", pairExe.toString, "--embed-cert", "--shape-only"]))
  expect a (peCode != 0 && (peOut.splitOn "exe.result").length > 1 &&
      (peOut.splitOn "data result").length == 1 && !(← pairExe.pathExists))
    s!"S7-5: compile --shape-only --exe of a pair root declined with exe.result (exit {peCode}): {peOut}"
  let (psOut, psCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    (["compile"] ++ pairRef ++ ["--shape-only", "-o", (work / "const_fold_shaped.o").toString]))
  expect a (psCode == 0 && (psOut.splitOn "certification: shaped (").length > 1 &&
      (psOut.splitOn "note").length == 1)
    s!"S7-5: compile --shape-only of a pair root accepted without a note (exit {psCode}): {psOut}"
  -- the same on the sidecar-free `--no-opt` path (`defaultPlan?`)
  let (pnOut, pnCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["compile", "fixtures/ixon-v4/bench-pairs/const_fold.ixe", "--root", "entry", "--no-opt",
     "-o", (work / "const_fold_noopt.o").toString])
  expect a (pnCode == 0 && (pnOut.splitOn "certification: grounded, data result (").length > 1)
    s!"S7-5: default --no-opt compile of a pair root is grounded (exit {pnCode}): {pnOut}"
  let (pnGOut, pnGCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["compile", "fixtures/ixon-v4/bench-pairs/const_fold.ixe", "--root", "entry", "--no-opt",
     "--grounded", "-o", (work / "const_fold_noopt_grounded.o").toString])
  expect a (pnGCode == 0 && (pnGOut.splitOn "certification: grounded, data result (").length > 1)
    s!"S7-5: --no-opt --grounded compile of a pair root accepted (exit {pnGCode}): {pnGOut}"
  -- An executable renders a Nat or a constructor without fields; a `Bool` root on plain RC is an
  -- enumeration root, which HOOK (a) types and Tier1 grounds, so the default level records
  -- grounded in the trailer, without a fallback note, and every verify-exe level accepts it
  let bdir := "fixtures/corpus/phase1-boundary"
  let bndIxe := s!"{bdir}/boundary.ixe"
  let beqArgs := ["compile", bndIxe] ++ (← rootArgsFor bndIxe ["Boundary.beq"]) ++ ["--rc", "on", "--opt"]
  let beqExe := work / "beq_rc_default"
  let (beOut, beCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    (beqArgs ++ ["--exe", beqExe.toString, "--embed-cert"]))
  expect a (beCode == 0 && (beOut.splitOn "certification: grounded").length > 1 &&
      (beOut.splitOn "ixcc: note").length == 1)
    s!"S7-5: default compile --exe of a Bool plain-RC root is grounded without a note (exit {beCode}): {beOut}"
  let beqBytes ← IO.FS.readBinFile beqExe
  let beqLevelOk : Bool := match Exe.Cert.verifyExeBytesCertified .grounded beqBytes with
    | .ok c => c.enforcedLevel == .grounded
    | .error _ => false
  expect a beqLevelOk "S7-5: the Bool plain-RC root's trailer records grounded"
  for flags in [[], ["--grounded"], ["--shape-only"], ["--replay-only"]] do
    let (bvOut, bvCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
      (["verify-exe", beqExe.toString] ++ flags))
    expect a (bvCode == 0 && (bvOut.splitOn "certification: grounded").length > 1)
      s!"S7-5: verify-exe {flags} on a grounded Bool plain-RC executable reports grounded (exit {bvCode}): {bvOut}"
  -- Mode 0x02 default grounded roundtrip
  let fibCertM2Exe := work / "fib_certified_m02"
  let cCertM2 ← IxCC.Cli.main ["compile", s!"{fx}/fib.ixe", "--root", fibTargetHex, "--no-opt",
    "--exe", fibCertM2Exe.toString, "--embed-cert", "--cert-mode", "02"]
  expectEq a cCertM2 0 "S7-5: default ixcc compile --exe --embed-cert --cert-mode 02 (fib)"
  let fibCertM2Bytes ← IO.FS.readBinFile fibCertM2Exe
  let vgFibM2 ← match Exe.Cert.verifyExeBytesGrounded fibCertM2Bytes with
    | .ok vg => pure vg
    | .error e => throw (IO.userError s!"S7-5: verifyExeBytesGrounded Mode 0x02 (fib): {e.render}")
  expect a (vgFibM2.verified.certMode == modeSuccinct && vgFibM2.verified.certLevel == .grounded)
    "S7-5: Mode 0x02 grounded fib verified"
  let (vcOut, vcCert) ← IO.FS.withIsolatedStreams (IxCC.Cli.main ["verify-exe", fibCertM2Exe.toString])
  expectEq a vcCert 0 s!"S7-5: default ixcc verify-exe Mode 0x02 (fib): {vcOut}"
  expect a ((vcOut.splitOn "certification: grounded").length > 1)
    s!"S7-5: default verify-exe stdout must report grounded certification: {vcOut}"
  -- Anti-downgrade controls: verify-exe --grounded rejects .shaped, default verify-exe rejects .replayOnly;
  -- --uncertified cannot downgrade .grounded
  let vcDownOpt ← IxCC.Cli.main ["verify-exe", fibM2Exe.toString, "--grounded"]
  expectEq a vcDownOpt 3 "S7-5 anti-downgrade: verify-exe --grounded refuses .shaped (--opt) exe (exit 3)"
  let vcDownMach ← IxCC.Cli.main ["verify-exe", machExe.toString, "--grounded"]
  expectEq a vcDownMach 3 "S7-5 anti-downgrade: verify-exe --grounded refuses .shaped (--machine) exe (exit 3)"
  match Exe.Cert.verifyExeBytesCertified .replayOnly fibCertBytes with
  | .ok vc =>
    expect a (vc.enforcedLevel == .grounded)
      s!"S7-5 anti-downgrade: Exe.Cert.verifyExeBytesCertified .replayOnly on .grounded must enforce .grounded (got {vc.enforcedLevel.render})"
  | .error e =>
    expect a false s!"S7-5 anti-downgrade: Exe.Cert.verifyExeBytesCertified .replayOnly on .grounded failed: {e.render}"
  -- Forged Mode 0x01 byte [9] downgrade (.grounded 0x20 -> .shaped 0x10) refused by default verify-exe!
  let certPageEnd := X86.Exe.alignUp vgFib.verified.coreSize certPageSize
  let forgedDownBytes := fibCertBytes.set! (certPageEnd + 9) ((fibCertBytes.get! (certPageEnd + 9)) ^^^ 0x30)
  let forgedDownExe := work / "fib_forged_downgrade"
  IO.FS.writeBinFile forgedDownExe forgedDownBytes
  let vcForgedDown ← IxCC.Cli.main ["verify-exe", forgedDownExe.toString, "--grounded"]
  expectEq a vcForgedDown 3 "S7-5 anti-downgrade: forged Mode 0x01 certLevel byte downgrade refused by verify-exe --grounded (exit 3)"
  -- R4H1-8 Shape-refusal negative control (`Resource.trapEmpty`: parameter is `Empty`, not `Nat`)
  let resDir := "fixtures/corpus/phase1-resource"
  let resIxe := s!"{resDir}/resource.ixe"
  let trapArgs := ["compile", resIxe] ++ (← rootArgsFor resIxe ["Resource.trapEmpty"])
  let trapDefaultObj := work / "trap_default.o"
  let cTrapDef ← IxCC.Cli.main (trapArgs ++ ["-o", trapDefaultObj.toString])
  expectEq a cTrapDef 1 "S7-5 shape refusal: default compile declines Resource.trapEmpty (exit 1)"
  expect a (!(← trapDefaultObj.pathExists)) "S7-5 shape refusal: default compile wrote nothing on Resource.trapEmpty"
  let trapShapeObj := work / "trap_shape.o"
  let cTrapShape ← IxCC.Cli.main (trapArgs ++ ["--shape-only", "-o", trapShapeObj.toString])
  expectEq a cTrapShape 1 "S7-5 shape refusal: --shape-only declines Resource.trapEmpty (exit 1)"
  expect a (!(← trapShapeObj.pathExists)) "S7-5 shape refusal: --shape-only wrote nothing on Resource.trapEmpty"
  let trapUncertObj := work / "trap_uncert.o"
  let cTrapUncert ← IxCC.Cli.main (trapArgs ++ ["--uncertified", "-o", trapUncertObj.toString])
  expectEq a cTrapUncert 0 "S7-5 shape refusal control: --uncertified accepts Resource.trapEmpty (exit 0)"
  -- the word-parameter route never weakens a verdict: a parameter that is neither `Nat` nor a
  -- word (`Empty`) is declined at the default level on the replay route too, as before the route
  let trapNoOptObj := work / "trap_noopt.o"
  let cTrapNoOpt ← IxCC.Cli.main (trapArgs ++ ["--rc", "on", "--no-opt", "-o", trapNoOptObj.toString])
  expectEq a cTrapNoOpt 1 "word route: default --no-opt compile declines Resource.trapEmpty (exit 1)"
  expect a (!(← trapNoOptObj.pathExists)) "word route: default --no-opt compile wrote nothing on Resource.trapEmpty"
  -- `wordRouteDecision`: a word-route refusal leaves the `Nat` routes' refusal as it is; only a
  -- word-route acceptance at `.grounded` upgrades a refusal, and an accepted result stands
  let wErr : IxCC.Recheck.Err := { stage := .cert, code := "ground.args", message := "w" }
  let nErr : IxCC.Recheck.Err := { stage := .cert, code := "shape.root", message := "n" }
  expect a (match IxCC.Cli.wordRouteDecision .grounded (some (.error wErr)) (.error nErr) with
      | .error e => e.code == "shape.root" | .ok _ => false)
    "word route: a refusal stays a refusal under a word-route refusal"
  expect a (match IxCC.Cli.wordRouteDecision .grounded (some (.ok ())) (.error nErr) with
      | .ok (true, false, true, true, none) => true | _ => false)
    "word route: an acceptance upgrades a refusal at the grounded level"
  for lvl in ([.shaped, .replayOnly] : List CertLevel) do
    expect a (match IxCC.Cli.wordRouteDecision lvl (some (.ok ())) (.error nErr) with
        | .error e => e.code == "shape.root" | .ok _ => false)
      "word route: no upgrade below the grounded level"
  expect a (match IxCC.Cli.wordRouteDecision .grounded (some (.error wErr))
        (.ok (true, false, false, none)) with
      | .ok (false, true, false, false, none) => true | _ => false)
    "word route: an accepted result stands"
  -- R4H1-8 Grounding-refusal negative control (`SrcDiag.rootOpaqueId`: calls `Lean.opaqueId`, passes HOOK (a) shape, fails HOOK (b) `notOpaque`)
  let diagDir := "fixtures/ixon-v4/src-diag"
  let diagIxe := s!"{diagDir}/diag.ixe"
  let opqArgs := ["compile", diagIxe] ++ (← rootArgsFor diagIxe ["SrcDiag.rootOpaqueId"])
  let opqDefExe := work / "opaque_id_default"
  let cOpqDef ← IxCC.Cli.main (opqArgs ++ ["--no-opt", "--exe", opqDefExe.toString, "--embed-cert"])
  expectEq a cOpqDef 1 "S7-5 grounding refusal: default-level --no-opt compile declines SrcDiag.rootOpaqueId (exit 1)"
  expect a (!(← opqDefExe.pathExists)) "S7-5 grounding refusal: default-level --no-opt compile wrote nothing on SrcDiag.rootOpaqueId"
  let opqShapeExe := work / "opaque_id_shaped"
  let cOpqShape ← IxCC.Cli.main (opqArgs ++ ["--shape-only", "--exe", opqShapeExe.toString, "--embed-cert"])
  expectEq a cOpqShape 0 "S7-5 grounding refusal control: --shape-only accepts SrcDiag.rootOpaqueId (exit 0)"
  let vcOpqDef ← IxCC.Cli.main ["verify-exe", opqShapeExe.toString, "--grounded"]
  expectEq a vcOpqDef 3 "S7-5 grounding refusal: verify-exe --grounded refuses .shaped SrcDiag.rootOpaqueId exe (exit 3)"
  let (vcOpqShapeOut, vcOpqShape) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["verify-exe", opqShapeExe.toString, "--shape-only"])
  expectEq a vcOpqShape 0 s!"S7-5 grounding refusal control: verify-exe --shape-only accepts SrcDiag.rootOpaqueId: {vcOpqShapeOut}"
  expect a ((vcOpqShapeOut.splitOn "grounding not run").length > 1)
    s!"S7-5 honest reporting: verify-exe --shape-only must state grounding not run: {vcOpqShapeOut}"
  if o.run then
    runChecked a "opaque_id_shaped 41" opqShapeExe ["41"] 0 "42\n" ""
  -- Re-stamp controls: `--opt` executables (zero-RC and plain-RC) whose grounding refuses
  -- (`notOpaque`), re-stamped `.grounded`, are refused by every `.grounded` verifier
  let opqRcExe := work / "opaque_id_rc_shaped"
  let cOpqRc ← IxCC.Cli.main (opqArgs ++ ["--rc", "on", "--shape-only", "--exe", opqRcExe.toString, "--embed-cert"])
  expectEq a cOpqRc 0 "S7-5 grounding refusal control: --rc on --shape-only accepts SrcDiag.rootOpaqueId (exit 0)"
  let cOpqRcG ← IxCC.Cli.main (opqArgs ++ ["--rc", "on", "--exe", (work / "opaque_id_rc_default").toString, "--embed-cert"])
  expectEq a cOpqRcG 1 "S7-5 grounding refusal: default (grounded) --rc on compile declines SrcDiag.rootOpaqueId (exit 1)"
  for (label, exe) in [("zero-RC --opt", opqShapeExe), ("plain-RC --opt", opqRcExe)] do
    let bytes ← IO.FS.readBinFile exe
    let (coreSz, payBytes) ← IO.ofExcept ((extractTrailer bytes).mapError (·.render))
    let pay ← IO.ofExcept ((Payload.decode payBytes).mapError (·.render))
    let img ← IO.ofExcept ((attachTrailer (zeroShdr (bytes.extract 0 coreSz))
      { pay with certLevel := .grounded }.encode).mapError (·.render))
    expect a (!(Exe.Cert.verifyExeBytesCertified .replayOnly img).isOk)
      s!"S7-5 re-stamp: {label} SrcDiag.rootOpaqueId re-stamped .grounded refused by Exe.Cert.verifyExeBytesCertified"
    expect a (!(Exe.Cert.verifyExeBytesCertified .replayOnly img).isOk)
      s!"S7-5 re-stamp: {label} SrcDiag.rootOpaqueId re-stamped .grounded refused by Exe.Cert.verifyExeBytesCertified"
    let stamped := work / "opaque_id_restamped"
    IO.FS.writeBinFile stamped img
    let vcR ← IxCC.Cli.main ["verify-exe", stamped.toString]
    expectEq a vcR 3 s!"S7-5 re-stamp: {label} re-stamped .grounded refused by default verify-exe (exit 3)"
  -- Fail-closed usage controls (exit 2)
  let cCertBn ← IxCC.Cli.main ["compile", s!"{fx}/fib.ixe", "--bignat",
    "--exe", (work / "fib_cert_bn_refused").toString]
  expectEq a cCertBn 2 "S7-5: ixcc compile --bignat rejected as usage error (exit 2)"
  let vcCertBnDig ← IxCC.Cli.main ["verify-exe", fibCertExe.toString, "--expect-bignat-digest",
    (Ixon.Address.replicate 0).toHex]
  expectEq a vcCertBnDig 2 "S7-5: ixcc verify-exe --expect-bignat-digest rejected (exit 2)"
  let cConflict ← IxCC.Cli.main ["compile", s!"{fx}/fib.ixe", "--certified", "--uncertified",
    "-o", (work / "conflict.o").toString]
  expectEq a cConflict 2 "S7-5: conflicting --certified --uncertified rejected (exit 2)"
  if o.run then
    runChecked a "fib_certified_default 25" fibCertExe ["25"] 0 "75025\n" ""
  out := out.push s!"S7-5 default grounded & anti-downgrade: Mode 01/02 & plain-RC grounded passed, \
    Resource.trapEmpty (shape refusal), SrcDiag.rootOpaqueId (grounding refusal), and 10 anti-downgrade/usage controls refused"
  return out

def part (a : Assert) (o : Options) (work : FilePath) : IO (Array String) := do
  let mut out : Array String := #[]
  let fx := "fixtures/ixon-v4/bench-k1"
  let abiDir := "fixtures/corpus/phase1-abi"
  let machDir := "fixtures/corpus/phase1-machines"
  let fibArgs := ["compile", s!"{fx}/fib.ixe"] ++ (← rootArgsFor s!"{fx}/fib.ixe" [])
  let gcdArgs := ["compile", s!"{fx}/gcd.ixe"] ++ (← rootArgsFor s!"{fx}/gcd.ixe" [])

  -- 1. Plain `--exe --embed-cert` (fib, immortal/zeroRc) + `ixcc verify-exe` + tamper suite
  let fibExe := work / "fib_cert"
  let c1 ← IxCC.Cli.main (fibArgs ++ ["--exe", fibExe.toString, "--embed-cert"])
  expectEq a c1 0 "ixcc compile --exe --embed-cert (fib)"
  let fibBytes ← IO.FS.readBinFile fibExe
  let vFib ← match verifyExeBytes fibBytes with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"verifyExeBytes (fib): {e.render}")
  expect a (vFib.exeKind == .plain && vFib.certLevel == .grounded)
    s!"fib verified exeKind/certLevel (got {repr vFib.exeKind}, {vFib.certLevel.render})"
  checkHardenedLayout a "fib_cert" fibBytes vFib.coreSize
  let vc1 ← IxCC.Cli.main ["verify-exe", fibExe.toString]
  expectEq a vc1 0 "ixcc verify-exe (fib)"
  let nTamper ← tamperControls a "fib_cert" fibBytes vFib
  if o.run then
    runChecked a "fib_cert 25" fibExe ["25"] 0 "75025\n" ""
    runChecked a "fib_cert bad arg" fibExe ["nope"] 3 "" "ixcc: an argument is not a decimal natural number\n"
  out := out.push s!"fib_cert (plain, grounded): core {vFib.coreSize} B, total {fibBytes.size} B, {nTamper} tamper/smuggling controls refused"

  -- 1b. An array program (array-qsort) at `--shape-only`: the scalar shape check refuses it and
  --     the trap-allowing one (`certOkT`) accepts it, so the executable verifies at `.shaped`,
  --     trap-allowing.
  let arrFx := "fixtures/ixon-v4/bench-arrays"
  let aqExe := work / "array_qsort_shaped"
  let cAq ← IxCC.Cli.main ["compile", s!"{arrFx}/array-qsort.ixe",
    "--shape-only", "--exe", aqExe.toString, "--embed-cert"]
  expectEq a cAq 0 "ixcc compile --shape-only --exe --embed-cert (array-qsort)"
  if cAq == 0 then
    let aqBytes ← IO.FS.readBinFile aqExe
    match verifyExeBytesShaped aqBytes with
    | .ok _ => expect a false "array-qsort: the scalar shape verifier accepted an array program"
    | .error e =>
      expect a (e.code.startsWith "shape.")
        s!"array-qsort: the scalar shape verifier refuses at the shape check (got {e.code})"
    match verifyExeBytesShapedT aqBytes with
    | .ok _ => pure ()
    | .error e => expect a false s!"array-qsort: verifyExeBytesShapedT refused: {e.render}"
    match IxCC.Exe.Cert.verifyExeBytesCertified .shaped aqBytes with
    | .ok c =>
      expect a (c.enforcedLevel == .shaped && c.trapAllowed && c.verified.certLevel == .shaped)
        "array-qsort: verified at .shaped, trap-allowing"
    | .error e => expect a false s!"array-qsort: verifyExeBytesCertified .shaped refused: {e.render}"
    match Exe.Cert.verifyExeBytesCertified .shaped aqBytes with
    | .ok c =>
      expect a (c.trapAllowed && c.shapeCert?.isSome)
        "array-qsort: Exe.Cert.verifyExeBytesCertified .shaped reports the array shape mode"
    | .error e => expect a false s!"array-qsort: Exe.Cert.verifyExeBytesCertified .shaped refused: {e.render}"
    let (vcAqDefOut, vcAqDef) ← IO.FS.withIsolatedStreams (IxCC.Cli.main ["verify-exe", aqExe.toString])
    expect a (vcAqDef == 3 && (vcAqDefOut.splitOn "carries certification level shaped").length > 1)
      s!"default ixcc verify-exe refuses a shaped executable (array-qsort, exit {vcAqDef}): {vcAqDefOut}"
    let vcAq ← IxCC.Cli.main ["verify-exe", aqExe.toString, "--shape-only"]
    expectEq a vcAq 0 "ixcc verify-exe --shape-only (array-qsort, shaped)"
    if o.run then
      runChecked a "array_qsort_shaped 1000" aqExe ["1000"] 0 "1000413603308\n" ""
  out := out.push "array_qsort_shaped (plain, shaped, trap-allowing): compiled and verified"

  -- 1c. The same program at the default level: grounded on the array route
  --     with the trap-free decisions (`trapFreeRcF` / `trapFreeZ`, `verifyExeBytesGroundedAT`).
  let aqgExe := work / "array_qsort_grounded"
  let cAqg ← IxCC.Cli.main ["compile", s!"{arrFx}/array-qsort.ixe",
    "--exe", aqgExe.toString, "--embed-cert"]
  expectEq a cAqg 0 "ixcc compile --exe --embed-cert (array-qsort, default grounded)"
  if cAqg == 0 then
    let aqgBytes ← IO.FS.readBinFile aqgExe
    match verifyExeBytesGrounded aqgBytes with
    | .ok _ => expect a false "array-qsort: the scalar grounded verifier accepted an array program"
    | .error e =>
      expect a (e.code.startsWith "shape.")
        s!"array-qsort: the scalar grounded verifier refuses at the shape check (got {e.code})"
    match verifyExeBytesGroundedAT IxCC.Correct.arrayLtRecord IxCC.Correct.arrayLtThm aqgBytes with
    | .ok _ => pure ()
    | .error e => expect a false s!"array-qsort: verifyExeBytesGroundedAT refused: {e.render}"
    match IxCC.Exe.Cert.verifyExeBytesCertified .grounded aqgBytes with
    | .ok c =>
      expect a (c.enforcedLevel == .grounded && c.trapAllowed && c.verified.certLevel == .grounded)
        "array-qsort: verified at .grounded on the array shape route"
    | .error e => expect a false s!"array-qsort: verifyExeBytesCertified .grounded refused: {e.render}"
    match Exe.Cert.verifyExeBytesCertified .grounded aqgBytes with
    | .ok c =>
      expect a (c.enforcedLevel == .grounded && c.trapAllowed && c.shapeCert?.isSome)
        "array-qsort: Exe.Cert.verifyExeBytesCertified .grounded reports the array shape mode"
    | .error e => expect a false s!"array-qsort: Exe.Cert.verifyExeBytesCertified .grounded refused: {e.render}"
    let vcAqg ← IxCC.Cli.main ["verify-exe", aqgExe.toString, "--grounded"]
    expectEq a vcAqg 0 "ixcc verify-exe --grounded (array-qsort)"
    if o.run then
      runChecked a "array_qsort_grounded 1000" aqgExe ["1000"] 0 "1000413603308\n" ""
  out := out.push "array_qsort_grounded (plain, grounded, array shape route): compiled and verified"

  -- 1d. Array-valued roots at `--rc on --shape-only` (readback type `.arr .nat`): an array of
  --     words (`ArrayQsortBench.mkArray : Nat → Array UInt32`), a `ByteArray`
  --     (`Blake3Bench.mkInput : Nat → ByteArray`), and an `Array Nat` that calls no array
  --     primitive (`Blake3Bench.sched0 : Array Nat`), read as an array all the same. The
  --     object's certificate is re-checked by `check-cert`; the executable shell renders no
  --     array, so `--exe` declines the root.
  let arrRoots : List (String × String × String) :=
    [("array-qsort", "ArrayQsortBench.mkArray", "mk_array_shaped"),
     ("blake3", "Blake3Bench.mkInput", "blake3_mk_input_shaped"),
     ("blake3", "Blake3Bench.sched0", "blake3_sched0_shaped")]
  for (closure, root, name) in arrRoots do
    let closureArgs := [s!"{arrFx}/{closure}.ixe", "--root", root]
    let certFile := work / s!"{name}.cert"
    let (cOut, cCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
      (["compile"] ++ closureArgs ++ ["--rc", "on", "--shape-only", "-o", (work / s!"{name}.o").toString,
        "--emit-cert", certFile.toString]))
    expect a (cCode == 0 && (cOut.splitOn "certification: shaped, trap-allowing (").length > 1)
      s!"{root}: compile --rc on --shape-only accepted at shaped, trap-allowing (exit {cCode}): {cOut}"
    if cCode == 0 then
      let (vOut, vCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
        (["check-cert"] ++ closureArgs ++ ["--cert", certFile.toString]))
      expectEq a vCode 0 s!"ixcc check-cert ({root}): {vOut}"
    let exe := work / name
    let (eOut, eCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
      (["compile"] ++ closureArgs ++ ["--rc", "on", "--shape-only", "--exe", exe.toString, "--embed-cert"]))
    expect a (eCode != 0 && (eOut.splitOn "exe.result").length > 1 && !(← exe.pathExists))
      s!"{root}: compile --exe declines an array root with exe.result (exit {eCode}): {eOut}"
    out := out.push s!"{name} (plain RC, array root, shaped, trap-allowing): compiled, certificate re-checked"

  -- 1d'. `ByteArray` roots at the default level (`--rc on`, no level flag): the array grounding
  --      refuses the result type and the array data-result gate (`groundCheckAExtRes`) grounds
  --      it; `check-cert` re-accepts the certificate.
  --      `Array T` roots (`ArrayQsortBench.mkArray : Nat → Array UInt32`,
  --      `Blake3Bench.sched0 : Array Nat`) go through the same gate at result type `.array t`.
  let baRoots : List (String × String × String) :=
    [("blake3", "Blake3Bench.mkInput", "blake3_mk_input_grounded"),
     ("blake3", "entry", "blake3_entry_grounded"),
     ("array-qsort", "ArrayQsortBench.mkArray", "mk_array_grounded"),
     ("blake3", "Blake3Bench.sched0", "blake3_sched0_grounded")]
  for (closure, root, name) in baRoots do
    let closureArgs := [s!"{arrFx}/{closure}.ixe", "--root", root]
    let certFile := work / s!"{name}.cert"
    let (gOut, gCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
      (["compile"] ++ closureArgs ++ ["--rc", "on", "-o", (work / s!"{name}.o").toString,
        "--emit-cert", certFile.toString]))
    expect a (gCode == 0 &&
        (gOut.splitOn "certification: grounded, data result (HOOK (a) array shape").length > 1)
      s!"{root}: default-level compile --rc on grounded, array data result (exit {gCode}): {gOut}"
    if gCode == 0 then
      let (vOut, vCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
        (["check-cert"] ++ closureArgs ++ ["--cert", certFile.toString]))
      expectEq a vCode 0 s!"ixcc check-cert ({root}, grounded): {vOut}"
    out := out.push s!"{name} (plain RC, array data root, grounded): compiled, certificate re-checked"

  -- 1d''. The same array data roots with no `--equations` sidecar, with and without `--opt`: the
  --       array entries come from the closure's own theorems (`Src.AutoHints.discover`'s array
  --       rule, each checked by `Table.checkArrayOp` against the stored statement), so they ground
  --       at the default level.
  let nsRoots : List (String × String × String) :=
    [("blake3", "Blake3Bench.mkInput", "blake3_mk_input"),
     ("array-qsort", "ArrayQsortBench.mkArray", "mk_array"),
     ("blake3", "Blake3Bench.sched0", "blake3_sched0")]
  for (closure, root, name) in nsRoots do
    for optFlag in ["--opt", "--no-opt"] do
      let (nsOut, nsCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
        ["compile", s!"{arrFx}/{closure}.ixe", "--root", root, "--rc", "on", optFlag,
          "-o", (work / s!"{name}_nosidecar.o").toString])
      expect a (nsCode == 0 &&
          (nsOut.splitOn "certification: grounded, data result (HOOK (a) array shape").length > 1)
        s!"{root} {optFlag} without --equations: grounded, array data result (exit {nsCode}): {nsOut}"
    out := out.push s!"{name}_nosidecar (plain RC, array data root, no sidecar, --opt/--no-opt): grounded"

  -- 1d'''-rc. The array and pair data roots at the default `--rc` (`auto`) and the default level:
  --        auto selects plain RC and finishes it from `RcReplay.plainFront`, the front `--rc on`
  --        builds, so the verdict is the `--rc on` one, grounded with a data result.
  let autoRoots : List (String × String × List String) :=
    [(s!"{arrFx}/blake3.ixe", "Blake3Bench.mkInput", []),
     (s!"{arrFx}/blake3.ixe", "entry", []),
     (s!"{arrFx}/blake3.ixe", "Blake3Bench.sched0", []),
     (s!"{arrFx}/blake3.ixe", "Blake3Bench.iv", []),
     (s!"{arrFx}/array-qsort.ixe", "ArrayQsortBench.mkArray", []),
     ("fixtures/ixon-v4/bench-pairs/const_fold.ixe", "entry", ["--opt"])]
  for (closure, root, extra) in autoRoots do
    let args := [closure, "--root", root] ++ extra
    let (dOut, dCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
      (["compile"] ++ args ++ ["-o", (work / "auto_data_root.o").toString]))
    expect a (dCode == 0 && (dOut.splitOn "certification: grounded, ").length > 1 &&
        (dOut.splitOn "data result (").length > 1 && (dOut.splitOn "rc policy: plain-rc").length > 1)
      s!"{root} at the default --rc: grounded, data result, plain-rc (exit {dCode}): {dOut}"
  out := out.push "array and pair data roots at the default --rc: grounded, data result, plain-rc"

  -- 1d'''. A `Nat` root of an array program (array-qsort `entry`), object output, no level flag
  --        and no sidecar: the trap-allowing shape route with the trap-free decisions, whose
  --        object theorems
  --        (`IxCCCorrect.GroundObjectT`) back the grounded line.
  let (aqOut, aqCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["compile", s!"{arrFx}/array-qsort.ixe", "--root", "entry",
      "-o", (work / "array_qsort_entry_object.o").toString])
  expect a (aqCode == 0 && (aqOut.splitOn "certification: grounded (HOOK (a) array shape + \
      HOOK (b) kernel-meaning grounding with the trap-free decisions verified; object-level").length > 1)
    s!"array-qsort entry object: grounded on the array shape route, object-level (exit {aqCode}): {aqOut}"
  out := out.push "array_qsort_entry_object (Nat root, array shape route, no flag): grounded"

  -- Negative control, on `Compile.check`'s replay: the result's canonical facts hold on the
  -- program as compiled; with its pinned `Array.mk` withdrawn they fail (`byteArrayResFactsB`),
  -- and the gate refuses at `resultCanon`.
  let bBytes ← IO.FS.readBinFile s!"{arrFx}/blake3.ixe"
  let chosen := do
    let env ← Ixon.V3.decodeAnonymousEnv bBytes
    Src.AutoHints.resolveRoots env ["Blake3Bench.mkInput"]
  match chosen with
  | .ok #[(target, name)] =>
    match Compile.check bBytes target { rc := .on, name } with
    | .ok c =>
      match Compile.checkGroundReplayAExt c.inp c.replay 1 target with
      | .ok r => expect a (r == .byteArray) "blake3 mkInput: array data-result gate accepts at .byteArray"
      | .error e =>
        expect a (!e.message.startsWith "resultCanon:")
          s!"blake3 mkInput: the result's canonical facts hold on the untampered program: {e.message}"
      match c.replay with
      | .plain cert rc art =>
        let src := rc.front.src
        let src' := { src with known := { src.known with arrayMk := none } }
        let rc' := { rc with front := { rc.front with src := src' } }
        match Compile.checkGroundReplayAExt c.inp (.plain cert rc' art) 1 target with
        | .ok _ => expect a false "blake3 mkInput: the gate accepted a result whose canonical facts fail"
        | .error e =>
          expect a (e.code == "ground.ext" && e.message.startsWith "resultCanon:")
            s!"blake3 mkInput (Array.mk pin withdrawn): refused at resultCanon: {e.message}"
      | _ => expect a false "blake3 mkInput: --rc on did not take the plain-RC route"
    | .error e => expect a false s!"blake3 mkInput: Compile.check refused: {e.code}: {e.message}"
  | _ => expect a false "blake3 mkInput: root not resolved to one address"
  out := out.push "blake3 mkInput: array data-result gate refuses a result whose canonical facts fail"

  -- 1e. Nested wrappers and arrays (`fixtures/ixon-v4/bench-nested`) at `--rc on --shape-only`:
  --     accepted roots, then the refused nestings (a wrapper of a wrapper, a wrapper as an
  --     array element, a wrapper of an array of pairs), refused at the root shape check.
  let nestFx := "fixtures/ixon-v4/bench-nested"
  let nestRoots : List (String × Bool) :=
    [("bytes", true), ("nats", true), ("nested", true), ("withArr", true),
     ("wrapped", false), ("arrBytes", false), ("pairs", false)]
  for (r, accepted) in nestRoots do
    let (nOut, nCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
      ["compile", s!"{nestFx}/nested-roots.ixe",
       "--root", s!"NestedRoots.{r}", "--rc", "on", "--shape-only",
       "-o", (work / s!"nested_{r}.o").toString])
    if accepted then
      expect a (nCode == 0 && (nOut.splitOn "certification: shaped, trap-allowing (").length > 1)
        s!"NestedRoots.{r}: accepted at shaped, trap-allowing (exit {nCode}): {nOut}"
    else
      expect a (nCode != 0 && (nOut.splitOn "shape.root").length > 1)
        s!"NestedRoots.{r}: refused at shape.root (exit {nCode}): {nOut}"
  out := out.push "nested-roots: 4 array roots shaped, 3 nestings refused at shape.root"
  -- 1f. The grounded level runs the trap-free decisions: array-qsort's array route is accepted
  --     with the in-range record admitted on the second kernel; that record is refused by name
  --     when truncated or extended (`trapFree.blob`), and a root whose index reads the in-range
  --     theorem does not cover (the record of another statement in its place) is refused by name
  --     (`trapFree.arrayLt`), at the default grounding and with the hint of the shaped level.
  let aqBytes ← IO.FS.readBinFile s!"{arrFx}/array-qsort.ixe"
  match Recheck.ingressAuto aqBytes [] with
  | .error e => expect a false s!"array-qsort ingress: {e.message}"
  | .ok inp =>
    let cfg := Recheck.Config.forInput ({} : Recheck.Config) inp
    match Compile.withRetry cfg fun cfg => Compile.certify .auto cfg inp,
        inp.program.roots.head? with
    | .ok c, some (target, _) =>
      let src := c.replay.artifact.src
      let n := match src.roots.head? with
        | some (_, r) => IxCC.Correct.arityOf src r
        | none => 0
      match Compile.checkShapeT c.replay n with
      | .error e => expect a false s!"array-qsort checkShapeT: {e.message}"
      | .ok sc =>
        let rec' := IxCC.Correct.arrayLtRecord
        match IxCC.Correct.trapFreeKernel inp.env inp.program (rec'.extract 0 (rec'.size / 2)) with
        | .ok _ => expect a false "trap-free: a truncated in-range record was accepted"
        | .error e =>
          expect a (e.startsWith "trapFree.blob")
            s!"trap-free: a truncated record is refused as trapFree.blob (got {e})"
        match IxCC.Correct.trapFreeKernel inp.env inp.program (rec' ++ ByteArray.mk #[0]) with
        | .ok _ => expect a false "trap-free: an in-range record with a trailing byte was accepted"
        | .error e =>
          expect a (e.startsWith "trapFree.blob")
            s!"trap-free: a record with a trailing byte is refused as trapFree.blob (got {e})"
        match Compile.checkGroundReplayT inp c.replay .plain target sc with
        | .ok _ => pure ()
        | .error e => expect a false s!"trap-free: array-qsort refused at the default grounding: {e.message}"
        let wrongThm : Except String IxCC.Correct.Abi := match c.replay with
          | .zero cert art => IxCC.Correct.trapFreeZ rec' target inp cert art sc target
          | .plain cert rc _ => IxCC.Correct.trapFreeRcF rec' target inp cert rc.front sc target
        match wrongThm with
        | .ok _ => expect a false "trap-free: the root's own record was taken as in-range theorem"
        | .error e =>
          expect a ((e.splitOn "trapFree.arrayLt").length == 2)
            s!"trap-free: an index the in-range theorem does not cover is refused as trapFree.arrayLt (got {e})"
    | .error e, _ => expect a false s!"array-qsort certify: {e.message}"
    | _, none => expect a false "array-qsort: no root"
  out := out.push "trap-free: array-qsort accepted at the default grounding; corrupted records and \
    uncovered indices refused by name"
  -- 1f'. The array data-result hook (`trapFreeAExt`) on the four data roots of the array route:
  --      the in-range record is accepted with the result type `groundCheckAExtRes` gives, and
  --      refused by name when truncated (`trapFree.blob`). With another address as the in-range
  --      theorem the hook refuses by name (`trapFree.arrayLt`) when the root's closure holds an
  --      `Array.getInternal` entry, and otherwise accepts with the same result type: the record
  --      is consulted only at those entries.
  let mut aextArrayLt := 0
  for (fx, root) in [("blake3", "Blake3Bench.sched0"), ("blake3", "Blake3Bench.iv"),
      ("blake3", "Blake3Bench.mkInput"), ("array-qsort", "ArrayQsortBench.mkArray")] do
    let bytes ← IO.FS.readBinFile s!"{arrFx}/{fx}.ixe"
    match Recheck.ingressAuto bytes [root] with
    | .error e => expect a false s!"trap-free AExt {root}: ingress: {e.message}"
    | .ok inp =>
      let cfg := Recheck.Config.forInput ({} : Recheck.Config) inp
      match Compile.withRetry cfg (fun cfg => Compile.certify .on cfg inp),
          inp.program.roots.head? with
      | .ok { replay := .plain cert rc _, .. }, some (target, _) =>
        let src := rc.front.src
        let ann := cert.base.relevance
        let n := match src.roots.head? with
          | some (_, r) => IxCC.Correct.arityOf src r
          | none => 0
        let hook := fun (record : ByteArray) (thm : Ixon.Address) =>
          IxCC.Correct.trapFreeAExt record thm inp src ann n target
            (IxCC.Lam.Erase.Input.ofProgram src rc.front.checked) rc.front.anf.ctors
            (rc.front.tys 0)
        let rec' := IxCC.Correct.arrayLtRecord
        match IxCC.Correct.groundCheckAExtRes inp.kernel src ann n target,
            hook rec' IxCC.Correct.arrayLtThm with
        | .ok res0, .ok res =>
          expect a (res == res0)
            s!"trap-free AExt {root}: the in-range record is accepted with the result type of \
              groundCheckAExtRes"
          match hook (rec'.extract 0 (rec'.size / 2)) IxCC.Correct.arrayLtThm with
          | .ok _ => expect a false s!"trap-free AExt {root}: a truncated in-range record was accepted"
          | .error e =>
            expect a (e.startsWith "trapFree.blob")
              s!"trap-free AExt {root}: a truncated record is refused as trapFree.blob (got {e})"
          match hook rec' target with
          | .ok resW =>
            expect a (resW == res0)
              s!"trap-free AExt {root}: with another in-range address, accepted with the same \
                result type"
          | .error e =>
            expect a ((e.splitOn "trapFree.arrayLt").length == 2)
              s!"trap-free AExt {root}: with another in-range address, refused as trapFree.arrayLt \
                (got {e})"
            aextArrayLt := aextArrayLt + 1
        | .error e, _ => expect a false s!"trap-free AExt {root}: groundCheckAExtRes refused: {e}"
        | _, .error e => expect a false s!"trap-free AExt {root}: the in-range record was refused: {e}"
      | .ok _, some _ => expect a false s!"trap-free AExt {root}: certify --rc on gave no plain-RC replay"
      | .error e, _ => expect a false s!"trap-free AExt {root}: certify: {e.message}"
      | _, none => expect a false s!"trap-free AExt {root}: no root"
  out := out.push s!"trap-free AExt: 4 array data roots accepted with the in-range record, \
    truncated records refused as trapFree.blob; {aextArrayLt} refused as trapFree.arrayLt with \
    another in-range address, the rest accepted with the same result type"

  -- 1g. No trap-free mode in the `.ix.cert` payload: grounded executables verify with the
  --     trap-free status line at the default level, and a payload with a bit of byte [9]'s low
  --     nibble set beyond `exeKind` (the bits a trap-free claim once used) is refused.
  if cAqg == 0 then
    let (vAqOut, vAqCode) ← IO.FS.withIsolatedStreams
      (IxCC.Cli.main ["verify-exe", aqgExe.toString])
    expectEq a vAqCode 0 s!"trap-free: verify-exe accepts array-qsort at the default level: {vAqOut}"
    expect a ((vAqOut.splitOn "trap-free decisions verified; the source never traps").length == 2)
      s!"trap-free: verify-exe states that array-qsort never traps: {vAqOut}"
    expect a ((vAqOut.splitOn "trap-allowing").length == 1)
      s!"trap-free: verify-exe does not call a grounded executable trap-allowing: {vAqOut}"
    let aqgB ← IO.FS.readBinFile aqgExe
    let (aqgCore, _) ← IO.ofExcept ((extractTrailer aqgB).mapError (·.render))
    let pe := X86.Exe.alignUp aqgCore certPageSize
    for bit in [(0x04 : UInt8), 0x08] do
      let bad := aqgB.set! (pe + 9) ((aqgB.get! (pe + 9)) ^^^ bit)
      match Exe.Cert.verifyExeBytesCertified .replayOnly bad with
      | .ok _ => expect a false s!"trap-free: a payload with bit {bit} of byte [9] set was accepted"
      | .error e =>
        expect a ((e.render.splitOn "invalid exeKind byte").length == 2)
          s!"trap-free: bit {bit} of byte [9] is refused as an invalid exeKind byte (got {e.render})"
    for bad in ["--trap-free", "--no-trap"] do
      let (fOut, fCode) ← IO.FS.withIsolatedStreams
        (IxCC.Cli.main ["verify-exe", aqgExe.toString, bad])
      expect a (fCode != 0) s!"trap-free: verify-exe refuses the removed flag {bad}: {fOut}"
  out := out.push "trap-free: verify-exe states the grounded level never traps; reserved exeKind \
    bits and the removed flags refused"

  -- 2. Plain `--exe --rc on --embed-cert` (fib, plainRc policy; optimized and grounded by default)
  let fibRcExe := work / "fib_rc_cert"
  let c2 ← IxCC.Cli.main (fibArgs ++ ["--rc", "on", "--exe", fibRcExe.toString, "--embed-cert"])
  expectEq a c2 0 "ixcc compile --rc on --exe --embed-cert (fib)"
  let fibRcBytes ← IO.FS.readBinFile fibRcExe
  let vFibRc ← match verifyExeBytes fibRcBytes with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"verifyExeBytes (fib plainRc): {e.render}")
  expect a (vFibRc.claim.policy == .plainRc && vFibRc.certLevel == .grounded)
    s!"fib_rc_cert policy/certLevel (got {repr vFibRc.claim.policy}, {vFibRc.certLevel.render})"
  checkHardenedLayout a "fib_rc_cert" fibRcBytes vFibRc.coreSize
  let vc2 ← IxCC.Cli.main ["verify-exe", fibRcExe.toString]
  expectEq a vc2 0 "ixcc verify-exe (fib plainRc, default grounded)"
  if o.run then
    runChecked a "fib_rc_cert 15" fibRcExe ["15"] 0 "610\n" ""
  out := out.push s!"fib_rc_cert (plainRc, grounded): core {vFibRc.coreSize} B, verified"

  -- 3. Multi-arg `gcd` + enum `Abi.bool1` (optimized and grounded by default)
  let gcdExe := work / "gcd_cert"
  let c3 ← IxCC.Cli.main (gcdArgs ++ ["--exe", gcdExe.toString, "--embed-cert"])
  expectEq a c3 0 "ixcc compile --exe --embed-cert (gcd)"
  let gcdBytes ← IO.FS.readBinFile gcdExe
  let vGcd ← match verifyExeBytes gcdBytes with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"verifyExeBytes (gcd): {e.render}")
  expectEq a vGcd.claim.abiArity 2 "gcd abiArity == 2"
  expect a (vGcd.certLevel == .grounded) s!"gcd certLevel == grounded (got {vGcd.certLevel.render})"
  checkHardenedLayout a "gcd_cert" gcdBytes vGcd.coreSize
  if o.run then
    runChecked a "gcd_cert 48 18" gcdExe ["48", "18"] 0 "6\n" ""

  let abiExe := work / "abi_bool1_cert"
  let abiIxe := s!"{abiDir}/abi.ixe"
  let c4 ← IxCC.Cli.main (["compile", abiIxe] ++ (← rootArgsFor abiIxe ["Abi.bool1"]) ++
    ["--exe", abiExe.toString, "--embed-cert"])
  expectEq a c4 0 "ixcc compile --exe --embed-cert (Abi.bool1)"
  let abiBytes ← IO.FS.readBinFile abiExe
  let vAbi ← match verifyExeBytes abiBytes with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"verifyExeBytes (Abi.bool1): {e.render}")
  expect a (vAbi.certLevel == .grounded) s!"Abi.bool1 certLevel == grounded (got {vAbi.certLevel.render})"
  checkHardenedLayout a "abi_bool1_cert" abiBytes vAbi.coreSize
  out := out.push s!"gcd (2-arg) & Abi.bool1 (enum) grounded executables verified"

  -- 4. `--exe --machine --shape-only --embed-cert` (`Machines.fibMain`)
  let machExe := work / "mach_fib_cert"
  let machIxe4 := s!"{machDir}/machines.ixe"
  let c5 ← IxCC.Cli.main (["compile", machIxe4] ++ (← rootArgsFor machIxe4 ["Machines.fibMain"]) ++
    ["--shape-only", "--exe", machExe.toString, "--machine", "--embed-cert"])
  expectEq a c5 0 "ixcc compile --shape-only --exe --machine --embed-cert (Machines.fibMain)"
  let machBytes ← IO.FS.readBinFile machExe
  let vMach ← match verifyExeBytes machBytes with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"verifyExeBytes (Machines.fibMain): {e.render}")
  expect a (vMach.exeKind == .machine && vMach.certLevel == .shaped)
    s!"Machines.fibMain verified exeKind/certLevel (got {repr vMach.exeKind}, {vMach.certLevel.render})"
  checkHardenedLayout a "mach_fib_cert" machBytes vMach.coreSize
  let nMachTamper ← tamperControls a "mach_fib_cert" machBytes vMach
  let vc5 ← IxCC.Cli.main ["verify-exe", machExe.toString, "--shape-only"]
  expectEq a vc5 0 "ixcc verify-exe --shape-only (Machines.fibMain)"
  if o.run then
    runChecked a "mach_fib_cert 10" machExe ["10"] 0 "55\n" ""
  out := out.push s!"mach_fib_cert (machine): core {vMach.coreSize} B, {nMachTamper} tamper/smuggling controls refused"

  -- 5. Detached `.ix.cert` mode (omitted closure/hints, supplied externally) + mismatch refusal
  let envBytes ← IO.FS.readBinFile s!"{fx}/fib.ixe"
  let inp ← IO.ofExcept ((Recheck.ingressAuto envBytes (← rootSpecsFor s!"{fx}/fib.ixe" [])).mapError (·.render))
  let eqJson := Src.Hints.toK1Json inp.hints
  let eqText := eqJson.compress
  let (_, payloadBytes) ← IO.ofExcept ((extractTrailer fibBytes).mapError (·.render))
  let payload ← IO.ofExcept ((Payload.decode payloadBytes).mapError (·.render))
  let eqBytes := payload.eqBytes
  let coreBytes := zeroShdr (fibBytes.extract 0 vFib.coreSize)
  let detachedPayload := { payload with envBytes := ByteArray.empty, eqBytes := ByteArray.empty }
  let detachedImg ← IO.ofExcept ((attachTrailer coreBytes detachedPayload.encode).mapError (·.render))
  let gcdEnvBytes ← IO.FS.readBinFile s!"{fx}/gcd.ixe"
  expectRefused a "detached .ix.cert without --closure/--equations" detachedImg none none
  expectRefused a "detached .ix.cert with wrong --closure (gcd.ixe)" detachedImg (some gcdEnvBytes) (some eqBytes)
  expectRefused a "detached .ix.cert with corrupted --closure" detachedImg (some (envBytes.set! 10 (envBytes.get! 10 ^^^ 0xFF))) (some eqBytes)
  expectRefused a "detached .ix.cert with a trailing byte after the external sidecar" detachedImg
    (some envBytes) (some (eqBytes.push 0))
  expectRefused a "detached .ix.cert with the external sidecar as JSON text" detachedImg
    (some envBytes) (some eqText.toUTF8)
  match verifyExeBytes detachedImg (some envBytes) (some eqBytes) with
  | .ok vDet => expect a (vDet.claim == vFib.claim) "detached .ix.cert accepted with matching --closure/--equations"
  | .error e => expect a false s!"detached .ix.cert with matching external files refused: {e.render}"
  -- Embedded + mismatched external --closure must be refused!
  expectRefused a "embedded .ix.cert with mismatched external --closure" fibBytes (some (envBytes.push 0)) none
  expectRefused a "embedded .ix.cert with mismatched external --equations" fibBytes none
    (some (eqBytes.push 0))
  out := out.push "detached .ix.cert mode + external mismatch refusal passed"

  -- 6. `KF-4` / `SP-0` / `FE-4` Claim Verification Controls (default `--opt` + `--rc on` + `--no-opt`)
  let kernelAcceptedFile := fun (cfg : Recheck.Config) (claim : CompileClaim) (route : Route)
      (certBytes : ByteArray) =>
    match Recheck.RouteCert.ofBytesAt route certBytes with
    | .ok rc => (CompileClaim.kernelAcceptedOfBytes cfg envBytes inp.hints claim rc).isOk
    | _ => false
  -- 6a. Default `--opt` executable (`fibBytes`, the opt route)
  let optCertBytes := payload.certBytes
  expect a (Recheck.Codec.routeOf? optCertBytes == some .opt)
    "default --opt fib executable carries an opt route certificate"
  let cfgOpt : Recheck.Config := ({ names := vFib.rootNames } : Recheck.Config).forInput inp
  expect a (CompileClaim.verifyBytesFile cfgOpt envBytes eqJson vFib.claim payload.route optCertBytes)
    "CompileClaim.verifyBytesFile accepts default --opt fib claim with KF-4 + SP-0 + N5"
  let hkOpt := kernelAcceptedFile cfgOpt vFib.claim payload.route optCertBytes
  expect a hkOpt "kernelAcceptedOfBytes produces KernelAccepted witness on default --opt fib"
  let bogusOptCert := optCertBytes.push 0
  expect a (!CompileClaim.verifyBytesFile cfgOpt envBytes eqJson vFib.claim payload.route bogusOptCert)
    "FE-4: --opt certificate file with a trailing byte refused by verifyBytes"
  expect a (!kernelAcceptedFile cfgOpt vFib.claim payload.route bogusOptCert)
    "FE-4: --opt certificate file with a trailing byte yields no KernelAccepted witness"
  -- 6b. Default `--opt` + `--rc on` executable (`fibRcBytes`, the rc-opt route)
  let (_, rcOptPayloadBytes) ← IO.ofExcept ((extractTrailer fibRcBytes).mapError (·.render))
  let rcOptPayload ← IO.ofExcept ((Payload.decode rcOptPayloadBytes).mapError (·.render))
  let rcOptCertBytes := rcOptPayload.certBytes
  expect a (Recheck.Codec.routeOf? rcOptCertBytes == some .rcOpt)
    "default --opt --rc on fib executable carries an rc-opt route certificate"
  let cfgRcOpt : Recheck.Config := ({ names := vFibRc.rootNames } : Recheck.Config).forInput inp
  expect a (CompileClaim.verifyBytesFile cfgRcOpt envBytes eqJson vFibRc.claim rcOptPayload.route rcOptCertBytes)
    "CompileClaim.verifyBytesFile accepts default --opt --rc on fib claim with KF-4 + SP-0 + N5"
  let hkRcOpt := kernelAcceptedFile cfgRcOpt vFibRc.claim rcOptPayload.route rcOptCertBytes
  expect a hkRcOpt "kernelAcceptedOfBytes produces KernelAccepted witness on --opt --rc on fib"
  let bogusRcOptCert := rcOptCertBytes.push 0
  expect a (!CompileClaim.verifyBytesFile cfgRcOpt envBytes eqJson vFibRc.claim rcOptPayload.route bogusRcOptCert)
    "FE-4: --rc on --opt certificate file with a trailing byte refused by verifyBytes"
  expect a (!kernelAcceptedFile cfgRcOpt vFibRc.claim rcOptPayload.route bogusRcOptCert)
    "FE-4: --rc on --opt certificate file with a trailing byte yields no KernelAccepted witness"
  -- 6c. Unoptimized `--no-opt` executable (`fibNoOptBytes`, the plain route)
  let fibNoOptExe := work / "fib_noopt_cert"
  let cNoOpt ← IxCC.Cli.main (fibArgs ++ ["--no-opt", "--exe", fibNoOptExe.toString, "--embed-cert"])
  expectEq a cNoOpt 0 "ixcc compile --no-opt --exe --embed-cert (fib)"
  let fibNoOptBytes ← IO.FS.readBinFile fibNoOptExe
  let vFibNoOpt ← match verifyExeBytes fibNoOptBytes with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"verifyExeBytes (fib --no-opt): {e.render}")
  let (_, noOptPayloadBytes) ← IO.ofExcept ((extractTrailer fibNoOptBytes).mapError (·.render))
  let noOptPayload ← IO.ofExcept ((Payload.decode noOptPayloadBytes).mapError (·.render))
  let certBytes := noOptPayload.certBytes
  expect a (Recheck.Codec.routeOf? certBytes == some .plain)
    "--no-opt fib executable carries a plain route certificate"
  let cfg : Recheck.Config := ({ names := vFibNoOpt.rootNames } : Recheck.Config).forInput inp
  expect a (CompileClaim.verifyBytesFile cfg envBytes eqJson vFibNoOpt.claim noOptPayload.route certBytes)
    "CompileClaim.verifyBytesFile accepts --no-opt fib claim with KF-4 + SP-0 + N5"
  let hk := kernelAcceptedFile cfg vFibNoOpt.claim noOptPayload.route certBytes
  expect a hk "kernelAcceptedOfBytes produces KernelAccepted witness on --no-opt fib"
  -- FE-4 negative control: a certificate file with a trailing byte cannot pass verifyBytes!
  let bogusCert := certBytes.push 0
  expect a (!CompileClaim.verifyBytesFile cfg envBytes eqJson vFibNoOpt.claim noOptPayload.route bogusCert)
    "FE-4: --no-opt certificate file with a trailing byte refused by verifyBytes"
  expect a (!kernelAcceptedFile cfg vFibNoOpt.claim noOptPayload.route bogusCert)
    "FE-4: --no-opt certificate file with a trailing byte yields no KernelAccepted witness"
  -- KF-4 negative control: tampered role table binding a role to a non-default address is refused!
  let defBinding ← IO.ofExcept (Ix.Kernel.Admission.defaultBinding.mapError fun _ => "defaultBinding")
  let defTable ← IO.ofExcept ((Ix.Kernel.Admission.admitBinding Src.KernelFront.hash defBinding).mapError fun _ => "admit")
  expect a (CompileClaim.tableRestrictsDefault inp.kernel.acc.table defTable)
    "KF-4: honest fib roleTable restricts committed defaultTable"
  let bogusAddr : Address := ⟨ByteArray.mk (Array.replicate 32 0x5A)⟩
  let tamperedTable : Ix.Kernel.RoleTable :=
    { inp.kernel.acc.table with
      bound := inp.kernel.acc.table.bound.push (Ix.Kernel.Role.nat, bogusAddr) }
  expect a (!CompileClaim.tableRestrictsDefault tamperedTable defTable)
    "KF-4: tampered roleTable binding Role.nat to non-default address is REFUSED"
  out := out.push "KF-4 / SP-0 / FE-4 positive & negative controls passed (--opt, --opt --rc on, --no-opt)"

  -- 7. Hardened `.ix.cert` Mode `0x02` (`--embed-cert --cert-mode 02`, `--opt --shape-only`)
  let fibM2Exe := work / "fib_opt_m02_cert"
  let cm2 ← IxCC.Cli.main (fibArgs ++
    ["--opt", "--shape-only", "--exe", fibM2Exe.toString, "--embed-cert", "--cert-mode", "02"])
  expectEq a cm2 0 "ixcc compile --opt --shape-only --exe --embed-cert --cert-mode 02 (fib)"
  let fibM2Bytes ← IO.FS.readBinFile fibM2Exe
  let vFibM2 ← match verifyExeBytes fibM2Bytes with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"verifyExeBytes mode 0x02 (fib --opt): {e.render}")
  expect a (vFibM2.certMode == modeSuccinct && vFibM2.certLevel == .shaped)
    s!"fib mode 0x02 certMode/certLevel (got {vFibM2.certMode}, {vFibM2.certLevel.render})"
  expect a (vFibM2.coreHash?.isSome && vFibM2.metrics?.isSome && vFibM2.mode02?.isSome)
    "fib mode 0x02 exposes coreHash, metrics, and decoded CertMode02Payload"
  checkHardenedLayout a "fib_opt_m02_cert" fibM2Bytes vFibM2.coreSize
  let vcm2 ← IxCC.Cli.main ["verify-exe", fibM2Exe.toString]
  expectEq a vcm2 3 "default ixcc verify-exe refuses a shaped mode 0x02 executable (fib --opt --shape-only)"
  let vcm2 ← IxCC.Cli.main ["verify-exe", fibM2Exe.toString, "--shape-only"]
  expectEq a vcm2 0 "ixcc verify-exe --shape-only mode 0x02 (fib --opt)"
  -- Mode 0x02 field-specific byte-tamper negative controls (magic, mode, certKind, proto, certLevel,
  -- coreHash, claimEnvAddr, roleTableAddr, targetAddr, layout, metrics, bundle, core, RX sled)
  let m2PageEnd := X86.Exe.alignUp vFibM2.coreSize certPageSize
  let m2Probes : List (String × Nat) := [
    ("m02 bad mode 0x03", m2PageEnd + 8),
    ("m02 production certKind (M-6 fail closed)", m2PageEnd + 9),
    ("m02 tampered certLevel (header vs bundle mismatch)", m2PageEnd + 11),
    ("m02 tampered coreHash", m2PageEnd + 12),
    ("m02 tampered claimEnvAddr", m2PageEnd + 44),
    ("m02 tampered roleTableAddr", m2PageEnd + 76),
    ("m02 tampered targetAddr", m2PageEnd + 108),
    ("m02 tampered layout.stack", m2PageEnd + 140),
    ("m02 tampered layout.region", m2PageEnd + 148),
    ("m02 tampered metrics.codeBytes", m2PageEnd + 156),
    ("m02 tampered metrics.staticCost", m2PageEnd + 164),
    ("m02 tampered metrics.maxStackBytes", m2PageEnd + 172),
    ("m02 tampered metrics.elfBytes", m2PageEnd + 180),
    ("m02 tampered metrics.policyTier", m2PageEnd + 188),
    ("m02 tampered bundle byte", m2PageEnd + 210),
    ("m02 tampered core byte", vFibM2.coreSize / 2)
  ]
  for (tag, off) in m2Probes do
    let b := fibM2Bytes.get! off
    let mutImg := fibM2Bytes.set! off (b ^^^ 0x01)
    expectRefused a s!"fib_opt_m02_cert: {tag}" mutImg
  -- M-6 explicit envelope negative controls: valid trailer with certKind=.production OR non-empty proofBytes!
  let some fibM2Payload := vFibM2.mode02?
    | throw (IO.userError "fib_opt_m02_cert: missing decoded mode02 payload")
  let fibM2Core := zeroShdr (fibM2Bytes.extract 0 vFibM2.coreSize)
  let m2ProdPayload := { fibM2Payload with certKind := .production }
  let m2ProdImg ← IO.ofExcept ((attachTrailer fibM2Core (encodeMode02Payload m2ProdPayload)).mapError (·.render))
  expectRefused a "M-6: mode 0x02 certKind=.production refused fail-closed" m2ProdImg
  let m2NonEmptyProofPayload := { fibM2Payload with proofBytes := ByteArray.mk #[0xDE, 0xAD, 0xBE, 0xEF] }
  let m2NonEmptyProofImg ← IO.ofExcept ((attachTrailer fibM2Core (encodeMode02Payload m2NonEmptyProofPayload)).mapError (·.render))
  expectRefused a "M-6: mode 0x02 non-empty proofBytes refused fail-closed" m2NonEmptyProofImg
  -- Plain-RC + --opt + --shape-only + Mode 0x02
  let fibRcM2Exe := work / "fib_rc_opt_m02_cert"
  let cm2Rc ← IxCC.Cli.main (fibArgs ++
    ["--rc", "on", "--opt", "--shape-only", "--exe", fibRcM2Exe.toString, "--embed-cert", "--cert-mode", "02"])
  expectEq a cm2Rc 0 "ixcc compile --rc on --opt --shape-only --exe --embed-cert --cert-mode 02 (fib)"
  let fibRcM2Bytes ← IO.FS.readBinFile fibRcM2Exe
  let vFibRcM2 ← match verifyExeBytes fibRcM2Bytes with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"verifyExeBytes mode 0x02 (fib --rc on --opt): {e.render}")
  expect a (vFibRcM2.certMode == modeSuccinct && vFibRcM2.claim.policy == .plainRc)
    "fib plainRc --opt mode 0x02 verified with policy == plainRc"
  expect a ((vFibRcM2.metrics?.map (·.policyTier)) == some 1)
    "fib plainRc --opt mode 0x02 policyTier == 1"
  if o.run then
    runChecked a "fib_opt_m02_cert 25" fibM2Exe ["25"] 0 "75025\n" ""
    runChecked a "fib_rc_opt_m02_cert 20" fibRcM2Exe ["20"] 0 "6765\n" ""
  out := out.push s!"mode 0x02 (--opt & --rc on --opt): core {vFibM2.coreSize} B, {m2Probes.length} tamper controls refused"

  -- 8. CertLevel wire encoding (Mode 0x01 byte [9] high nibble + Mode 0x02 byte [11]) &
  --    `verifyExeBytesCertified` `max minLevel embeddedLevel` anti-downgrade controls
  let (fibCoreSz, fibPayBytes) ← IO.ofExcept ((extractTrailer fibBytes).mapError (·.render))
  let fibCore := zeroShdr (fibBytes.extract 0 fibCoreSz)
  let fibPay ← IO.ofExcept ((Payload.decode fibPayBytes).mapError (·.render))
  let fibGroundedImg ← IO.ofExcept ((attachTrailer fibCore { fibPay with certLevel := .grounded }.encode).mapError (·.render))
  let fibShapedImg ← IO.ofExcept ((attachTrailer fibCore { fibPay with certLevel := .shaped }.encode).mapError (·.render))
  let fibReplayImg ← IO.ofExcept ((attachTrailer fibCore { fibPay with certLevel := .replayOnly }.encode).mapError (·.render))
  match Exe.Cert.verifyExeBytesCertified .grounded fibGroundedImg with
  | .ok c =>
    expect a (c.verified.certLevel == .grounded && c.enforcedLevel == .grounded && c.shapeCert?.isSome)
      "CertLevel Mode 01: grounded exe accepted by verifyExeBytesCertified .grounded"
  | .error e => expect a false s!"CertLevel Mode 01: grounded exe refused: {e.render}"
  match Exe.Cert.verifyExeBytesCertified .replayOnly fibGroundedImg with
  | .ok c =>
    expect a (c.verified.certLevel == .grounded && c.enforcedLevel == .grounded && c.shapeCert?.isSome)
      "CertLevel Mode 01 anti-downgrade: minLevel=.replayOnly still enforces .grounded + shape"
  | .error e => expect a false s!"CertLevel Mode 01 anti-downgrade: {e.render}"
  expect a (!(Exe.Cert.verifyExeBytesCertified .grounded fibShapedImg).isOk)
    "CertLevel Mode 01 anti-downgrade: .shaped exe refused when minLevel=.grounded"
  expect a (!(Exe.Cert.verifyExeBytesCertified .grounded fibReplayImg).isOk)
    "CertLevel Mode 01 anti-downgrade: .replayOnly exe refused when minLevel=.grounded"
  expect a (!(Exe.Cert.verifyExeBytesCertified .shaped fibReplayImg).isOk)
    "CertLevel Mode 01 anti-downgrade: .replayOnly exe refused when minLevel=.shaped"
  match Exe.Cert.verifyExeBytesCertified .shaped fibShapedImg with
  | .ok c =>
    expect a (c.verified.certLevel == .shaped && c.enforcedLevel == .shaped && c.shapeCert?.isSome)
      "CertLevel Mode 01: .shaped exe accepted by verifyExeBytesCertified .shaped"
  | .error e => expect a false s!"CertLevel Mode 01: .shaped exe refused: {e.render}"
  -- Mode 0x02 (`--opt`) with `.grounded` header + inner bundle
  let fibM2Inner ← IO.ofExcept ((Payload.decode fibM2Payload.bundleBytes).mapError (·.render))
  let fibM2GroundedPayload : CertMode02Payload :=
    { fibM2Payload with
      certLevel := .grounded
      bundleBytes := { fibM2Inner with certLevel := .grounded }.encode }
  let fibM2GroundedImg ← IO.ofExcept ((attachTrailer fibM2Core (encodeMode02Payload fibM2GroundedPayload)).mapError (·.render))
  match Exe.Cert.verifyExeBytesCertified .grounded fibM2GroundedImg with
  | .ok c =>
    expect a (c.verified.certMode == modeSuccinct && c.verified.certLevel == .grounded &&
        c.enforcedLevel == .grounded && c.shapeCert?.isSome)
      "CertLevel Mode 02 (--opt): grounded exe accepted by verifyExeBytesCertified .grounded"
  | .error e => expect a false s!"CertLevel Mode 02 (--opt): grounded exe refused: {e.render}"
  -- A plain-RC `--opt` executable passes the real grounding check at `.grounded`; a `--machine`
  -- executable re-stamped `.grounded` (a route without a grounding check) is refused.
  let rcGroundedOk : Bool := match Exe.Cert.verifyExeBytesCertified .grounded fibRcBytes with
    | .ok c => c.enforcedLevel == .grounded && c.verified.claim.policy == .plainRc
    | .error _ => false
  expect a rcGroundedOk "CertLevel: plain-RC --opt exe accepted by verifyExeBytesCertified .grounded"
  let (machCoreSz, machPayBytes) ← IO.ofExcept ((extractTrailer machBytes).mapError (·.render))
  let machPay ← IO.ofExcept ((Payload.decode machPayBytes).mapError (·.render))
  let machGroundedImg ← IO.ofExcept ((attachTrailer (zeroShdr (machBytes.extract 0 machCoreSz))
    { machPay with certLevel := .grounded }.encode).mapError (·.render))
  expect a (!(Exe.Cert.verifyExeBytesCertified .replayOnly machGroundedImg).isOk)
    "CertLevel: --machine exe re-stamped .grounded refused"
  out := out.push "CertLevel anti-downgrade (Mode 01/02, --opt): positive & negative controls passed"
  out := out ++ (← s75Part a o work fx fibRcBytes fibM2Exe machExe)

  out := out ++ (← stdinPart a o work)
  return out

end IxCCTests.Exe.Cert
