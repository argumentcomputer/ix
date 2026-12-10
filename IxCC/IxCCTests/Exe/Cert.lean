import IxCCTests.Exe.Run
import IxCC.Exe.Cert
import IxCC.Exe.CertShaped
import IxCC.CompileClaim
import IxCC.VerifySound
import IxCC.Compile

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
  let badLevel := bytes.set! (pageEnd + 9) ((bytes.get! (pageEnd + 9)) ^^^ 0x40)
  expectRefused a s!"{label}: invalid .ix.cert certLevel nibble" badLevel
  n := n + 1
  -- 5. Tampered `.ix.cert` payload internals (claim, cert text, embedded .ixe)
  let payloadEnd := pageEnd + v.payloadSize
  for (tag, off) in [
      ("tampered .ix.cert header/claim", pageEnd + 36),
      ("tampered .ix.cert mid-payload", pageEnd + v.payloadSize / 2),
      ("tampered .ix.cert tail byte", payloadEnd - 1)] do
    if off < payloadEnd then
      let b := bytes.get! off
      let mutImg := bytes.set! off (b ^^^ 0x42)
      expectRefused a s!"{label}: {tag}" mutImg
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
  let xorCertFile := work / "xor_stdin.cert.json"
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
  expect a ((ccXorIsaOut.splitOn "requires: x86-64 base").length > 1)
    s!"check-cert --stdin reports the tier it checked: {ccXorIsaOut}"
  let xorBytes ← IO.FS.readBinFile xorExe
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
  checkHardenedLayout a "xor_stdin_cert" xorBytes vXor.coreSize
  let (vcXorOut, vcXor) ← IO.FS.withIsolatedStreams (IxCC.Cli.main ["verify-exe", xorExe.toString])
  expectEq a vcXor 0 s!"default grounded ixcc verify-exe (XorZero --stdin): {vcXorOut}"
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
  let xorRcOptCertFile := work / "xor_stdin_rc_opt.cert.json"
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
  return out

/-- `CertLevel` defaults, anti-downgrade and shape/grounding refusal controls (S7-5), over
executables built earlier in `part`. -/
private def s75Part (a : Assert) (o : Options) (work : FilePath) (fx : String)
    (fibRcBytes fibBnBytes : ByteArray) (fibBnExe fibM2Exe machExe : FilePath)
    (bnDig : Ixon.Address) : IO (Array String) := do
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
  expect a (!vgFib.verified.isBigNat && vgFib.verified.exeKind == .plain && vgFib.verified.certLevel == .grounded)
    "S7-5: verifyExeBytesGrounded verified fib (non-BigNat, plain, grounded)"
  let rcOk : Bool := match Exe.Cert.verifyExeBytesGrounded fibRcBytes with
    | .ok vg => vg.verified.claim.policy == .plainRc && vg.verified.certLevel == .grounded
    | .error _ => false
  expect a rcOk "S7-5: verifyExeBytesGrounded verifies default fib --rc on (plain-RC --opt, grounded)"
  -- Grounded `--opt` on the zero-RC route (fib, gcd), the plain-RC route (fib --rc on), and an
  -- allocating list program (`Resource.heapList`, plain-RC under --rc auto), by default and
  -- with an explicit --grounded
  let resDir0 := "fixtures/corpus/phase1-resource"
  for (name, ixe, eqs, extra, run?) in [
      ("fib", s!"{fx}/fib.ixe", s!"{fx}/fib.equations.json", ["--opt", "--grounded"], (none : Option (String × String))),
      ("gcd", s!"{fx}/gcd.ixe", s!"{fx}/gcd.equations.json", ["--opt", "--grounded"], none),
      ("fib_rc", s!"{fx}/fib.ixe", s!"{fx}/fib.equations.json", ["--opt", "--grounded", "--rc", "on"], none),
      ("heaplist", s!"{resDir0}/resource.ixe", s!"{resDir0}/resource.equations.json",
        ["--root", "Resource.heapList", "--opt", "--grounded"], some ("1000", "1000\n")),
      ("heaplist_default", s!"{resDir0}/resource.ixe", s!"{resDir0}/resource.equations.json",
        ["--root", "Resource.heapList"], some ("37", "37\n"))] do
    let gExe := work / s!"{name}_opt_grounded"
    let (gOut, gCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
      (["compile", ixe, "--equations", eqs] ++ extra ++ ["--exe", gExe.toString, "--embed-cert"]))
    expectEq a gCode 0 s!"S7-5: ixcc compile {extra} ({name}): {gOut}"
    expect a ((gOut.splitOn "certification: grounded").length > 1)
      s!"S7-5: compile --opt --grounded ({name}) must report grounded certification: {gOut}"
    let gBytes ← IO.FS.readBinFile gExe
    let vgOk : Bool := match Exe.Cert.verifyExeBytesGrounded gBytes with
      | .ok vg => vg.verified.certLevel == .grounded
      | .error _ => false
    expect a vgOk s!"S7-5: verifyExeBytesGrounded verifies {name} --opt (grounded)"
    let vcOk : Bool := match IxCC.verifyExeBytesCertified .grounded gBytes with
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
  let fibRef := [s!"{fx}/fib.ixe", "--equations", s!"{fx}/fib.equations.json"]
  for (label, flags, code) in [
      ("--opt --grounded --bignat", ["--opt", "--grounded", "--bignat"], (2 : UInt32)),
      ("--bignat (default level)", ["--bignat"], 2),
      ("--opt --grounded --machine", ["--opt", "--grounded", "--machine"], 2)] do
    let rExe := work / "fib_opt_grounded_refused"
    let (rOut, rCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
      (["compile"] ++ fibRef ++ flags ++ ["--exe", rExe.toString, "--embed-cert"]))
    expectEq a rCode code s!"S7-5: compile {label} refused: {rOut}"
    expect a (!(← rExe.pathExists)) s!"S7-5: compile {label} left an executable behind"
  let (mrOut, mrCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["compile", "fixtures/ixon-v4/k1/k1.ixe", "--equations", "fixtures/ixon-v4/k1/equations.json",
     "--root", "K1.fib", "--root", "K1.gcd", "--opt", "--grounded",
     "-o", (work / "k1_multiroot_grounded.o").toString])
  expect a (mrCode != 0 && (mrOut.splitOn "ground.multiroot").length > 1)
    s!"S7-5: compile --opt --grounded with several roots refused with ground.multiroot (exit {mrCode}): {mrOut}"
  -- Routes grounding does not cover fall back to --shape-only by default, visibly
  let (mdOut, mdCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["compile", "fixtures/ixon-v4/k1/k1.ixe", "--equations", "fixtures/ixon-v4/k1/equations.json",
     "--root", "K1.fib", "--root", "K1.gcd", "-o", (work / "k1_multiroot_default.o").toString])
  expect a (mdCode == 0 && (mdOut.splitOn "grounding does not cover").length > 1 &&
      (mdOut.splitOn "certification: shaped").length > 1)
    s!"S7-5: default compile with several roots falls back to shaped with a note (exit {mdCode}): {mdOut}"
  -- A pair root: HOOK (a) types it (a first-order data root of `Nat`s on plain RC); the scalar
  -- grounding refuses its result type and the data-result gate grounds it, so the default and
  -- --grounded levels are both grounded, without a note
  let pairRef := ["fixtures/ixon-v4/bench-pairs/const_fold.ixe", "--equations",
    "fixtures/ixon-v4/bench-pairs/const_fold.equations.json", "--root", "entry", "--rc", "on", "--opt"]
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
  -- the data-result gate covers object output only: an executable of a pair root is declined
  let pairExe := work / "const_fold_exe"
  let (peOut, peCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    (["compile"] ++ pairRef ++ ["--exe", pairExe.toString, "--embed-cert"]))
  expect a (peCode != 0 && (peOut.splitOn "exe.result").length > 1 &&
      (peOut.splitOn "data result").length == 1 && !(← pairExe.pathExists))
    s!"S7-5: compile --exe of a pair root declined with exe.result (exit {peCode}): {peOut}"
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
  let beqExe := work / "beq_rc_default"
  let (beOut, beCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["compile", s!"{bdir}/boundary.ixe", "--equations", s!"{bdir}/boundary.equations.json",
     "--root", "Boundary.beq", "--rc", "on", "--opt", "--exe", beqExe.toString, "--embed-cert"])
  expect a (beCode == 0 && (beOut.splitOn "certification: grounded").length > 1 &&
      (beOut.splitOn "ixcc: note").length == 1)
    s!"S7-5: default compile --exe of a Bool plain-RC root is grounded without a note (exit {beCode}): {beOut}"
  let beqBytes ← IO.FS.readBinFile beqExe
  let beqLevelOk : Bool := match IxCC.verifyExeBytesCertified .grounded beqBytes with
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
  let vcDownBn ← IxCC.Cli.main ["verify-exe", fibBnExe.toString]
  expectEq a vcDownBn 3 "S7-5 anti-downgrade: default verify-exe refuses .replayOnly (--bignat) exe (exit 3)"
  let vcShapeBn ← IxCC.Cli.main ["verify-exe", fibBnExe.toString, "--shape-only"]
  expectEq a vcShapeBn 3 "S7-5 anti-downgrade: verify-exe --shape-only refuses .replayOnly exe (exit 3)"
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
  let trapDefaultObj := work / "trap_default.o"
  let cTrapDef ← IxCC.Cli.main ["compile", s!"{resDir}/resource.ixe", "--equations", s!"{resDir}/resource.equations.json",
    "--root", "Resource.trapEmpty", "-o", trapDefaultObj.toString]
  expectEq a cTrapDef 1 "S7-5 shape refusal: default compile declines Resource.trapEmpty (exit 1)"
  expect a (!(← trapDefaultObj.pathExists)) "S7-5 shape refusal: default compile wrote nothing on Resource.trapEmpty"
  let trapShapeObj := work / "trap_shape.o"
  let cTrapShape ← IxCC.Cli.main ["compile", s!"{resDir}/resource.ixe", "--equations", s!"{resDir}/resource.equations.json",
    "--root", "Resource.trapEmpty", "--shape-only", "-o", trapShapeObj.toString]
  expectEq a cTrapShape 1 "S7-5 shape refusal: --shape-only declines Resource.trapEmpty (exit 1)"
  expect a (!(← trapShapeObj.pathExists)) "S7-5 shape refusal: --shape-only wrote nothing on Resource.trapEmpty"
  let trapUncertObj := work / "trap_uncert.o"
  let cTrapUncert ← IxCC.Cli.main ["compile", s!"{resDir}/resource.ixe", "--equations", s!"{resDir}/resource.equations.json",
    "--root", "Resource.trapEmpty", "--uncertified", "-o", trapUncertObj.toString]
  expectEq a cTrapUncert 0 "S7-5 shape refusal control: --uncertified accepts Resource.trapEmpty (exit 0)"
  -- the word-parameter route never weakens a verdict: a parameter that is neither `Nat` nor a
  -- word (`Empty`) is declined at the default level on the replay route too, as before the route
  let trapNoOptObj := work / "trap_noopt.o"
  let cTrapNoOpt ← IxCC.Cli.main ["compile", s!"{resDir}/resource.ixe", "--equations", s!"{resDir}/resource.equations.json",
    "--root", "Resource.trapEmpty", "--rc", "on", "--no-opt", "-o", trapNoOptObj.toString]
  expectEq a cTrapNoOpt 1 "word route: default --no-opt compile declines Resource.trapEmpty (exit 1)"
  expect a (!(← trapNoOptObj.pathExists)) "word route: default --no-opt compile wrote nothing on Resource.trapEmpty"
  -- `wordRouteDecision`: a word-route refusal leaves the `Nat` routes' verdict as it is (a
  -- refusal stays a refusal, a fallback the same fallback); only a word-route acceptance upgrades
  let wErr : IxCC.Recheck.Err := { stage := .cert, code := "ground.args", message := "w" }
  let nErr : IxCC.Recheck.Err := { stage := .cert, code := "shape.root", message := "n" }
  for defaulted in [true, false] do
    expect a (match IxCC.Cli.wordRouteDecision defaulted (some (.error wErr)) (.error nErr) with
        | .error e => e.code == "shape.root" | .ok _ => false)
      s!"word route: a refusal stays a refusal under a word-route refusal (defaulted {defaulted})"
    expect a (match IxCC.Cli.wordRouteDecision defaulted (some (.error wErr)) (.ok (.replay "n")) with
        | .ok (false, .replay _) => true | _ => false)
      s!"word route: a replay-only fallback stays one (defaulted {defaulted})"
    expect a (match IxCC.Cli.wordRouteDecision defaulted (some (.error wErr)) (.ok (.shaped "n" false)) with
        | .ok (false, .shaped _ false) => true | _ => false)
      s!"word route: a shaped fallback stays one (defaulted {defaulted})"
    expect a (match IxCC.Cli.wordRouteDecision defaulted (some (.ok ())) (.error nErr) with
        | .ok (true, .accept false true true) => true | _ => false)
      s!"word route: an acceptance upgrades a refusal (defaulted {defaulted})"
  -- R4H1-8 Grounding-refusal negative control (`SrcDiag.rootOpaqueId`: calls `Lean.opaqueId`, passes HOOK (a) shape, fails HOOK (b) `notOpaque`)
  let diagDir := "fixtures/ixon-v4/src-diag"
  let opqDefExe := work / "opaque_id_default"
  let cOpqDef ← IxCC.Cli.main ["compile", s!"{diagDir}/diag.ixe", "--equations", s!"{diagDir}/diag.equations.json",
    "--root", "SrcDiag.rootOpaqueId", "--no-opt", "--exe", opqDefExe.toString, "--embed-cert"]
  expectEq a cOpqDef 1 "S7-5 grounding refusal: default-level --no-opt compile declines SrcDiag.rootOpaqueId (exit 1)"
  expect a (!(← opqDefExe.pathExists)) "S7-5 grounding refusal: default-level --no-opt compile wrote nothing on SrcDiag.rootOpaqueId"
  let opqShapeExe := work / "opaque_id_shaped"
  let cOpqShape ← IxCC.Cli.main ["compile", s!"{diagDir}/diag.ixe", "--equations", s!"{diagDir}/diag.equations.json",
    "--root", "SrcDiag.rootOpaqueId", "--shape-only", "--exe", opqShapeExe.toString, "--embed-cert"]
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
  let cOpqRc ← IxCC.Cli.main ["compile", s!"{diagDir}/diag.ixe", "--equations", s!"{diagDir}/diag.equations.json",
    "--root", "SrcDiag.rootOpaqueId", "--rc", "on", "--shape-only", "--exe", opqRcExe.toString, "--embed-cert"]
  expectEq a cOpqRc 0 "S7-5 grounding refusal control: --rc on --shape-only accepts SrcDiag.rootOpaqueId (exit 0)"
  let cOpqRcG ← IxCC.Cli.main ["compile", s!"{diagDir}/diag.ixe", "--equations", s!"{diagDir}/diag.equations.json",
    "--root", "SrcDiag.rootOpaqueId", "--rc", "on", "--exe", (work / "opaque_id_rc_default").toString, "--embed-cert"]
  expectEq a cOpqRcG 1 "S7-5 grounding refusal: default (grounded) --rc on compile declines SrcDiag.rootOpaqueId (exit 1)"
  for (label, exe) in [("zero-RC --opt", opqShapeExe), ("plain-RC --opt", opqRcExe)] do
    let bytes ← IO.FS.readBinFile exe
    let (coreSz, payBytes) ← IO.ofExcept ((extractTrailer bytes).mapError (·.render))
    let pay ← IO.ofExcept ((Payload.decode payBytes).mapError (·.render))
    let img ← IO.ofExcept ((attachTrailer (zeroShdr (bytes.extract 0 coreSz))
      { pay with certLevel := .grounded }.encode).mapError (·.render))
    expect a (!(Exe.Cert.verifyExeBytesCertified .replayOnly img).isOk)
      s!"S7-5 re-stamp: {label} SrcDiag.rootOpaqueId re-stamped .grounded refused by Exe.Cert.verifyExeBytesCertified"
    expect a (!(IxCC.verifyExeBytesCertified .replayOnly img).isOk)
      s!"S7-5 re-stamp: {label} SrcDiag.rootOpaqueId re-stamped .grounded refused by IxCC.verifyExeBytesCertified"
    let stamped := work / "opaque_id_restamped"
    IO.FS.writeBinFile stamped img
    let vcR ← IxCC.Cli.main ["verify-exe", stamped.toString]
    expectEq a vcR 3 s!"S7-5 re-stamp: {label} re-stamped .grounded refused by default verify-exe (exit 3)"
  -- Fail-closed usage controls (exit 2)
  let cCertBn ← IxCC.Cli.main ["compile", s!"{fx}/fib.ixe", "--bignat",
    "--exe", (work / "fib_cert_bn_refused").toString]
  expectEq a cCertBn 2 "S7-5: default ixcc compile --bignat rejected as usage error (exit 2)"
  expect a (!(verifyExeBytesShaped fibBnBytes).isOk && !(Exe.Cert.verifyExeBytesGrounded fibBnBytes).isOk)
    "S7-5: verifyExeBytesShaped & verifyExeBytesGrounded refuse BigNat exe"
  let vcCertBnDig ← IxCC.Cli.main ["verify-exe", fibBnExe.toString, "--expect-bignat-digest", bnDig.toHex]
  expectEq a vcCertBnDig 2 "S7-5: default ixcc verify-exe --expect-bignat-digest rejected (exit 2)"
  let cConflict ← IxCC.Cli.main ["compile", s!"{fx}/fib.ixe", "--certified", "--uncertified",
    "-o", (work / "conflict.o").toString]
  expectEq a cConflict 2 "S7-5: conflicting --certified --uncertified rejected (exit 2)"
  if o.run then
    runChecked a "fib_certified_default 25" fibCertExe ["25"] 0 "75025\n" ""
  out := out.push s!"S7-5 default grounded & anti-downgrade: Mode 01/02 & plain-RC grounded passed, \
    Resource.trapEmpty (shape refusal), SrcDiag.rootOpaqueId (grounding refusal), and 11 anti-downgrade/usage controls refused"
  return out

def part (a : Assert) (o : Options) (work : FilePath) : IO (Array String) := do
  let mut out : Array String := #[]
  let fx := "fixtures/ixon-v4/bench-k1"
  let abiDir := "fixtures/corpus/phase1-abi"
  let machDir := "fixtures/corpus/phase1-machines"

  -- 1. Plain `--exe --embed-cert` (fib, immortal/zeroRc) + `ixcc verify-exe` + tamper suite
  let fibExe := work / "fib_cert"
  let c1 ← IxCC.Cli.main ["compile", s!"{fx}/fib.ixe", "--equations", s!"{fx}/fib.equations.json",
    "--exe", fibExe.toString, "--embed-cert"]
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
  let cAq ← IxCC.Cli.main ["compile", s!"{arrFx}/array-qsort.ixe", "--equations",
    s!"{arrFx}/array-qsort.equations.json", "--shape-only", "--exe", aqExe.toString, "--embed-cert"]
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
    match IxCC.verifyExeBytesCertified .shaped aqBytes with
    | .ok c =>
      expect a (c.shape?.map (·.1) == some .array)
        "array-qsort: IxCC.verifyExeBytesCertified .shaped reports the array shape mode"
    | .error e => expect a false s!"array-qsort: IxCC.verifyExeBytesCertified .shaped refused: {e.render}"
    let vcAq ← IxCC.Cli.main ["verify-exe", aqExe.toString]
    expectEq a vcAq 0 "ixcc verify-exe (array-qsort, shaped)"
    if o.run then
      runChecked a "array_qsort_shaped 1000" aqExe ["1000"] 0 "1000413603308\n" ""
  out := out.push "array_qsort_shaped (plain, shaped, trap-allowing): compiled and verified"

  -- 1c. The same program at the default level: grounded on the array route
  --     (`groundShapeCheckRcFrontA` / `groundShapeCheckA`, `verifyExeBytesGroundedT`).
  let aqgExe := work / "array_qsort_grounded"
  let cAqg ← IxCC.Cli.main ["compile", s!"{arrFx}/array-qsort.ixe", "--equations",
    s!"{arrFx}/array-qsort.equations.json", "--exe", aqgExe.toString, "--embed-cert"]
  expectEq a cAqg 0 "ixcc compile --exe --embed-cert (array-qsort, default grounded)"
  if cAqg == 0 then
    let aqgBytes ← IO.FS.readBinFile aqgExe
    match verifyExeBytesGrounded aqgBytes with
    | .ok _ => expect a false "array-qsort: the scalar grounded verifier accepted an array program"
    | .error e =>
      expect a (e.code.startsWith "shape.")
        s!"array-qsort: the scalar grounded verifier refuses at the shape check (got {e.code})"
    match verifyExeBytesGroundedT aqgBytes with
    | .ok _ => pure ()
    | .error e => expect a false s!"array-qsort: verifyExeBytesGroundedT refused: {e.render}"
    match IxCC.Exe.Cert.verifyExeBytesCertified .grounded aqgBytes with
    | .ok c =>
      expect a (c.enforcedLevel == .grounded && c.trapAllowed && c.verified.certLevel == .grounded)
        "array-qsort: verified at .grounded, trap-allowing"
    | .error e => expect a false s!"array-qsort: verifyExeBytesCertified .grounded refused: {e.render}"
    match IxCC.verifyExeBytesCertified .grounded aqgBytes with
    | .ok c =>
      expect a (c.enforcedLevel == .grounded && c.shape?.map (·.1) == some .array)
        "array-qsort: IxCC.verifyExeBytesCertified .grounded reports the array shape mode"
    | .error e => expect a false s!"array-qsort: IxCC.verifyExeBytesCertified .grounded refused: {e.render}"
    let vcAqg ← IxCC.Cli.main ["verify-exe", aqgExe.toString, "--grounded"]
    expectEq a vcAqg 0 "ixcc verify-exe --grounded (array-qsort)"
    if o.run then
      runChecked a "array_qsort_grounded 1000" aqgExe ["1000"] 0 "1000413603308\n" ""
  out := out.push "array_qsort_grounded (plain, grounded, trap-allowing): compiled and verified"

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
    let closureArgs := [s!"{arrFx}/{closure}.ixe", "--equations", s!"{arrFx}/{closure}.equations.json",
      "--root", root]
    let certFile := work / s!"{name}.cert.json"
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
    let closureArgs := [s!"{arrFx}/{closure}.ixe", "--equations",
      s!"{arrFx}/{closure}.equations.json", "--root", root]
    let certFile := work / s!"{name}.cert.json"
    let (gOut, gCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
      (["compile"] ++ closureArgs ++ ["--rc", "on", "-o", (work / s!"{name}.o").toString,
        "--emit-cert", certFile.toString]))
    expect a (gCode == 0 &&
        (gOut.splitOn "certification: grounded, trap-allowing, data result (").length > 1)
      s!"{root}: default-level compile --rc on grounded, trap-allowing, data result (exit {gCode}): {gOut}"
    if gCode == 0 then
      let (vOut, vCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
        (["check-cert"] ++ closureArgs ++ ["--cert", certFile.toString]))
      expectEq a vCode 0 s!"ixcc check-cert ({root}, grounded): {vOut}"
    out := out.push s!"{name} (plain RC, array data root, grounded, trap-allowing): compiled, certificate re-checked"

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
          (nsOut.splitOn "certification: grounded, trap-allowing, data result (").length > 1)
        s!"{root} {optFlag} without --equations: grounded, trap-allowing, data result (exit {nsCode}): {nsOut}"
    out := out.push s!"{name}_nosidecar (plain RC, array data root, no sidecar, --opt/--no-opt): grounded"

  -- 1d'''. A `Nat` root of an array program (array-qsort `entry`), object output, no level flag
  --        and no sidecar: the trap-allowing route, whose object theorems
  --        (`IxCCCorrect.GroundObjectT`) back the grounded line.
  let (aqOut, aqCode) ← IO.FS.withIsolatedStreams (IxCC.Cli.main
    ["compile", s!"{arrFx}/array-qsort.ixe", "--root", "entry",
      "-o", (work / "array_qsort_entry_object.o").toString])
  expect a (aqCode == 0 && (aqOut.splitOn "certification: grounded, trap-allowing (HOOK (a) array \
      shape + HOOK (b) kernel-meaning grounding verified; object-level").length > 1)
    s!"array-qsort entry object: grounded, trap-allowing, object-level (exit {aqCode}): {aqOut}"
  out := out.push "array_qsort_entry_object (Nat root, trap-allowing, no flag): grounded"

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
      ["compile", s!"{nestFx}/nested-roots.ixe", "--equations", s!"{nestFx}/nested-roots.equations.json",
       "--root", s!"NestedRoots.{r}", "--rc", "on", "--shape-only",
       "-o", (work / s!"nested_{r}.o").toString])
    if accepted then
      expect a (nCode == 0 && (nOut.splitOn "certification: shaped, trap-allowing (").length > 1)
        s!"NestedRoots.{r}: accepted at shaped, trap-allowing (exit {nCode}): {nOut}"
    else
      expect a (nCode != 0 && (nOut.splitOn "shape.root").length > 1)
        s!"NestedRoots.{r}: refused at shape.root (exit {nCode}): {nOut}"
  out := out.push "nested-roots: 4 array roots shaped, 3 nestings refused at shape.root"

  -- 2. Plain `--exe --rc on --embed-cert` (fib, plainRc policy; optimized and grounded by default)
  let fibRcExe := work / "fib_rc_cert"
  let c2 ← IxCC.Cli.main ["compile", s!"{fx}/fib.ixe", "--equations", s!"{fx}/fib.equations.json",
    "--rc", "on", "--exe", fibRcExe.toString, "--embed-cert"]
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
  let c3 ← IxCC.Cli.main ["compile", s!"{fx}/gcd.ixe", "--equations", s!"{fx}/gcd.equations.json",
    "--exe", gcdExe.toString, "--embed-cert"]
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
  let c4 ← IxCC.Cli.main ["compile", s!"{abiDir}/abi.ixe", "--equations", s!"{abiDir}/abi.equations.json",
    "--root", "Abi.bool1", "--exe", abiExe.toString, "--embed-cert"]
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
  let c5 ← IxCC.Cli.main ["compile", s!"{machDir}/machines.ixe",
    "--equations", s!"{machDir}/machines.equations.json",
    "--root", "Machines.fibMain", "--shape-only", "--exe", machExe.toString, "--machine", "--embed-cert"]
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

  -- 5. Detached `.ix.cert` mode (omitted closure/equations, supplied externally) + mismatch refusal
  let envBytes ← IO.FS.readBinFile s!"{fx}/fib.ixe"
  let eqBytes ← IO.FS.readBinFile s!"{fx}/fib.equations.json"
  let (_, payloadBytes) ← IO.ofExcept ((extractTrailer fibBytes).mapError (·.render))
  let payload ← IO.ofExcept ((Payload.decode payloadBytes).mapError (·.render))
  let coreBytes := zeroShdr (fibBytes.extract 0 vFib.coreSize)
  let detachedPayload := { payload with envBytes := ByteArray.empty, eqBytes := ByteArray.empty }
  let detachedImg ← IO.ofExcept ((attachTrailer coreBytes detachedPayload.encode).mapError (·.render))
  let gcdEnvBytes ← IO.FS.readBinFile s!"{fx}/gcd.ixe"
  expectRefused a "detached .ix.cert without --closure/--equations" detachedImg none none
  expectRefused a "detached .ix.cert with wrong --closure (gcd.ixe)" detachedImg (some gcdEnvBytes) (some eqBytes)
  expectRefused a "detached .ix.cert with corrupted --closure" detachedImg (some (envBytes.set! 10 (envBytes.get! 10 ^^^ 0xFF))) (some eqBytes)
  match verifyExeBytes detachedImg (some envBytes) (some eqBytes) with
  | .ok vDet => expect a (vDet.claim == vFib.claim) "detached .ix.cert accepted with matching --closure/--equations"
  | .error e => expect a false s!"detached .ix.cert with matching external files refused: {e.render}"
  -- Embedded + mismatched external --closure must be refused!
  expectRefused a "embedded .ix.cert with mismatched external --closure" fibBytes (some (envBytes.push 0)) none
  out := out.push "detached .ix.cert mode + external mismatch refusal passed"

  -- 6. `KF-4` / `SP-0` / `FE-4` Claim Verification Controls (default `--opt` + `--rc on` + `--no-opt`)
  let eqJson ← IO.ofExcept (Lean.Json.parse (String.fromUTF8! eqBytes))
  let inp ← IO.ofExcept ((Recheck.ingress envBytes eqJson []).mapError (·.render))
  -- 6a. Default `--opt` executable (`fibBytes`, `"ixcc/opt-cert/1"`)
  let optCertText := String.fromUTF8! payload.certBytes
  expect a (Recheck.OptReplay.isOptCertText optCertText)
    "default --opt fib executable carries ixcc/opt-cert/1 certificate"
  let cfgOpt : Recheck.Config := ({ names := vFib.rootNames } : Recheck.Config).forInput inp
  expect a (CompileClaim.verifyBytes cfgOpt envBytes eqJson vFib.claim optCertText)
    "CompileClaim.verifyBytes accepts default --opt fib claim with KF-4 + SP-0 + N5"
  let hkOpt := CompileClaim.kernelAcceptedOfBytes cfgOpt envBytes eqJson vFib.claim optCertText
  expect a hkOpt.isOk "kernelAcceptedOfBytes produces KernelAccepted witness on default --opt fib"
  let bogusOptCert := optCertText ++ " bogus"
  expect a (!CompileClaim.verifyBytes cfgOpt envBytes eqJson vFib.claim bogusOptCert)
    "FE-4: tampered --opt certText refused by verifyBytes"
  expect a (!(CompileClaim.kernelAcceptedOfBytes cfgOpt envBytes eqJson vFib.claim bogusOptCert).isOk)
    "FE-4: tampered --opt certText yields no KernelAccepted witness"
  -- 6b. Default `--opt` + `--rc on` executable (`fibRcBytes`, `"ixcc/rc-opt-cert/1"`)
  let (_, rcOptPayloadBytes) ← IO.ofExcept ((extractTrailer fibRcBytes).mapError (·.render))
  let rcOptPayload ← IO.ofExcept ((Payload.decode rcOptPayloadBytes).mapError (·.render))
  let rcOptCertText := String.fromUTF8! rcOptPayload.certBytes
  expect a (Recheck.OptReplay.isRcOptCertText rcOptCertText)
    "default --opt --rc on fib executable carries ixcc/rc-opt-cert/1 certificate"
  let cfgRcOpt : Recheck.Config := ({ names := vFibRc.rootNames } : Recheck.Config).forInput inp
  expect a (CompileClaim.verifyBytes cfgRcOpt envBytes eqJson vFibRc.claim rcOptCertText)
    "CompileClaim.verifyBytes accepts default --opt --rc on fib claim with KF-4 + SP-0 + N5"
  let hkRcOpt := CompileClaim.kernelAcceptedOfBytes cfgRcOpt envBytes eqJson vFibRc.claim rcOptCertText
  expect a hkRcOpt.isOk "kernelAcceptedOfBytes produces KernelAccepted witness on --opt --rc on fib"
  let bogusRcOptCert := rcOptCertText ++ " bogus"
  expect a (!CompileClaim.verifyBytes cfgRcOpt envBytes eqJson vFibRc.claim bogusRcOptCert)
    "FE-4: tampered --rc on --opt certText refused by verifyBytes"
  expect a (!(CompileClaim.kernelAcceptedOfBytes cfgRcOpt envBytes eqJson vFibRc.claim bogusRcOptCert).isOk)
    "FE-4: tampered --rc on --opt certText yields no KernelAccepted witness"
  -- 6c. Unoptimized `--no-opt` executable (`fibNoOptBytes`, `"ixcc/cert/1"`)
  let fibNoOptExe := work / "fib_noopt_cert"
  let cNoOpt ← IxCC.Cli.main ["compile", s!"{fx}/fib.ixe", "--equations", s!"{fx}/fib.equations.json",
    "--no-opt", "--exe", fibNoOptExe.toString, "--embed-cert"]
  expectEq a cNoOpt 0 "ixcc compile --no-opt --exe --embed-cert (fib)"
  let fibNoOptBytes ← IO.FS.readBinFile fibNoOptExe
  let vFibNoOpt ← match verifyExeBytes fibNoOptBytes with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"verifyExeBytes (fib --no-opt): {e.render}")
  let (_, noOptPayloadBytes) ← IO.ofExcept ((extractTrailer fibNoOptBytes).mapError (·.render))
  let noOptPayload ← IO.ofExcept ((Payload.decode noOptPayloadBytes).mapError (·.render))
  let certText := String.fromUTF8! noOptPayload.certBytes
  expect a (!Recheck.OptReplay.isOptCertText certText)
    "--no-opt fib executable carries standard ixcc/cert/1 certificate"
  let cfg : Recheck.Config := ({ names := vFibNoOpt.rootNames } : Recheck.Config).forInput inp
  expect a (CompileClaim.verifyBytes cfg envBytes eqJson vFibNoOpt.claim certText)
    "CompileClaim.verifyBytes accepts --no-opt fib claim with KF-4 + SP-0 + N5"
  let hk := CompileClaim.kernelAcceptedOfBytes cfg envBytes eqJson vFibNoOpt.claim certText
  expect a hk.isOk "kernelAcceptedOfBytes produces KernelAccepted witness on --no-opt fib"
  -- FE-4 negative control: tampered certText with bogus theorem / corrupted proof cannot pass verifyBytes!
  let bogusCert := certText ++ " bogus"
  expect a (!CompileClaim.verifyBytes cfg envBytes eqJson vFibNoOpt.claim bogusCert)
    "FE-4: tampered --no-opt certText refused by verifyBytes"
  expect a (!(CompileClaim.kernelAcceptedOfBytes cfg envBytes eqJson vFibNoOpt.claim bogusCert).isOk)
    "FE-4: tampered --no-opt certText yields no KernelAccepted witness"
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
  let cm2 ← IxCC.Cli.main ["compile", s!"{fx}/fib.ixe", "--equations", s!"{fx}/fib.equations.json",
    "--opt", "--shape-only", "--exe", fibM2Exe.toString, "--embed-cert", "--cert-mode", "02"]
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
  expectEq a vcm2 0 "ixcc verify-exe mode 0x02 (fib --opt)"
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
  let cm2Rc ← IxCC.Cli.main ["compile", s!"{fx}/fib.ixe", "--equations", s!"{fx}/fib.equations.json",
    "--rc", "on", "--opt", "--shape-only", "--exe", fibRcM2Exe.toString, "--embed-cert", "--cert-mode", "02"]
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

  -- 8. Certified `--bignat` & `--bignat --opt` `--exe --embed-cert` (Mode `0x01` & `0x02`) +
  --    `verify-exe` + native execution + BigNat-specific byte-tamper negative controls
  let bnCoreOps : List (IxCC.BigNat.Bootstrap.SlowPathOp × Nat) :=
    [ (.add, 2), (.sub, 2), (.pred, 1), (.mul, 2), (.div, 2), (.mod, 2)
    , (.pow, 2), (.gcd, 2), (.beq, 2), (.ble, 2), (.blt, 2)
    , (.land, 2), (.lor, 2), (.xor, 2), (.shiftLeft, 2), (.shiftRight, 2) ]
  let bnTestLib : IxCC.Rt.BigNat.CompiledBigNatLib :=
    { funcs := bnCoreOps.map fun (op, arity) =>
        { name := s!"exe_test_bn_{op.key}", params := List.range arity, results := 1
        , blocks := #[{ term := .ret [.imm 1] }], conv := .internal }
      entries := bnCoreOps.zipIdx.map fun ((op, _), i) => (op, i)
      smallTag := 0, bigTag := 1, smallFieldRep := .obj
      optNoneTag := 0, optSomeTag := 1, boolFalseTag := 0, boolTrueTag := 1
      rawNatOverflowCount := 0 }
  let bnLibPath := work / "exe-test-bignat-lib.json"
  IO.FS.writeFile bnLibPath (BigNatReplay.Codec.compiledLibFileJson bnTestLib).compress
  let bnDig := BigNatReplay.bigNatLibDigest bnTestLib
  let bnTrustDig : BigNatTrust := { expectedDigest? := some bnDig }
  let bnTrustLib : BigNatTrust := { trustedLib? := some bnTestLib }
  -- 8a. Mode `0x01` `--bignat --uncertified`: fails closed without trust anchor, succeeds with pinned digest / lib
  let fibBnExe := work / "fib_bignat_cert"
  let cBn1 ← IxCC.Cli.main ["compile", s!"{fx}/fib.ixe", "--equations", s!"{fx}/fib.equations.json",
    "--bignat", "--uncertified", "--bignat-lib", bnLibPath.toString, "--exe", fibBnExe.toString, "--embed-cert"]
  expectEq a cBn1 0 "ixcc compile --bignat --uncertified --exe --embed-cert (fib)"
  let fibBnBytes ← IO.FS.readBinFile fibBnExe
  -- C-1 fail-closed default: without verifier-supplied trust anchor, verifyExeBytes & verify-exe MUST reject!
  expectRefused a "C-1: fib_bignat_cert refused by verifyExeBytes with default empty BigNatTrust" fibBnBytes
  let vcBn1NoTrust ← IxCC.Cli.main ["verify-exe", fibBnExe.toString, "--uncertified"]
  expectEq a vcBn1NoTrust 3 "C-1: ixcc verify-exe --uncertified without --bignat-lib/--expect-bignat-digest exits 3"
  -- Verifier-pinned acceptance via --expect-bignat-digest and via --bignat-lib:
  let vFibBn ← match verifyExeBytes fibBnBytes none none Src.KernelFront.defaultLimits bnTrustDig with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"verifyExeBytes pinned-digest (fib --bignat): {e.render}")
  expect a (vFibBn.isBigNat && vFibBn.claim.policy == .immortal && vFibBn.certMode == modeRecheck &&
      vFibBn.certLevel == .replayOnly && vFibBn.bigNatLibDigest? == some bnDig)
    s!"fib --bignat verified flags (isBigNat={vFibBn.isBigNat}, policy={repr vFibBn.claim.policy})"
  let _ ← match verifyExeBytes fibBnBytes none none Src.KernelFront.defaultLimits bnTrustLib with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"verifyExeBytes pinned-lib (fib --bignat): {e.render}")
  checkHardenedLayout a "fib_bignat_cert" fibBnBytes vFibBn.coreSize
  let vcBn1Dig ← IxCC.Cli.main ["verify-exe", fibBnExe.toString, "--uncertified", "--expect-bignat-digest", bnDig.toHex]
  expectEq a vcBn1Dig 0 "ixcc verify-exe --uncertified --expect-bignat-digest (fib --bignat)"
  let vcBn1Lib ← IxCC.Cli.main ["verify-exe", fibBnExe.toString, "--uncertified", "--bignat-lib", bnLibPath.toString]
  expectEq a vcBn1Lib 0 "ixcc verify-exe --uncertified --bignat-lib (fib --bignat)"
  let nBnTamper ← tamperControls a "fib_bignat_cert" fibBnBytes vFibBn
  -- Targeted BigNat certificate tamper controls inside `.ix.cert` (tested WITH valid trust anchor!)
  let (_, bnPayBytes) ← IO.ofExcept ((extractTrailer fibBnBytes).mapError (·.render))
  let bnPay ← IO.ofExcept ((Payload.decode bnPayBytes).mapError (·.render))
  let bnCoreBytes := zeroShdr (fibBnBytes.extract 0 vFibBn.coreSize)
  let bnCertStr := String.fromUTF8! bnPay.certBytes
  let bnCertParsed ← IO.ofExcept (BigNatReplay.BigNatReplayCert.ofText bnCertStr)
  -- Tamper A: strip embedded `lib` from certified BigNat payload -> rejected under digest-only trust!
  let noLibCert := { bnCertParsed with lib := none }
  let noLibPay := { bnPay with certBytes := noLibCert.toFile.toUTF8 }
  let noLibImg ← IO.ofExcept ((attachTrailer bnCoreBytes noLibPay.encode).mapError (·.render))
  expect a (!(verifyExeBytes noLibImg none none Src.KernelFront.defaultLimits bnTrustDig).isOk)
    "fib_bignat_cert: stripped embedded lib refused under digest-only trust"
  -- Tamper B: mutate embedded `lib.smallTag` while keeping `bigNatLibDigest` -> rejected under BOTH trust modes!
  let mutLibCert := { bnCertParsed with
    lib := bnCertParsed.lib.map fun (l : IxCC.Rt.BigNat.CompiledBigNatLib) => { l with smallTag := l.smallTag + 1 } }
  let mutLibPay := { bnPay with certBytes := mutLibCert.toFile.toUTF8 }
  let mutLibImg ← IO.ofExcept ((attachTrailer bnCoreBytes mutLibPay.encode).mapError (·.render))
  expect a (!(verifyExeBytes mutLibImg none none Src.KernelFront.defaultLimits bnTrustDig).isOk)
    "fib_bignat_cert: mutated embedded lib smallTag refused under digest trust"
  expect a (!(verifyExeBytes mutLibImg none none Src.KernelFront.defaultLimits bnTrustLib).isOk)
    "fib_bignat_cert: mutated embedded lib smallTag refused under lib trust"
  -- Tamper C: mutate `bigNatLibDigest` -> rejected under BOTH trust modes!
  let badDig : Ixon.Address := Ixon.Address.ofFn fun i =>
    if i.val == 0 then bnCertParsed.bigNatLibDigest.get i ^^^ 1 else bnCertParsed.bigNatLibDigest.get i
  let badDigCert := { bnCertParsed with bigNatLibDigest := badDig }
  let badDigPay := { bnPay with certBytes := badDigCert.toFile.toUTF8 }
  let badDigImg ← IO.ofExcept ((attachTrailer bnCoreBytes badDigPay.encode).mapError (·.render))
  expect a (!(verifyExeBytes badDigImg none none Src.KernelFront.defaultLimits bnTrustDig).isOk)
    "fib_bignat_cert: mutated bigNatLibDigest refused under digest trust"
  expect a (!(verifyExeBytes badDigImg none none Src.KernelFront.defaultLimits bnTrustLib).isOk)
    "fib_bignat_cert: mutated bigNatLibDigest refused under lib trust"
  -- C-1 FORGERY REGRESSION TEST: attacker crafts malicious `evilLib` with matching self-referential
  -- `evilDig := bigNatLibDigest evilLib` and builds a completely valid trailered executable!
  let evilLib : IxCC.Rt.BigNat.CompiledBigNatLib :=
    { bnTestLib with
      funcs := bnCoreOps.map fun (op, arity) =>
        { name := s!"evil_bn_{op.key}", params := List.range arity, results := 1
        , blocks := #[{ term := .ret [.imm 0xBAD] }], conv := .internal } }
  let evilLibPath := work / "evil-bignat-lib.json"
  IO.FS.writeFile evilLibPath (BigNatReplay.Codec.compiledLibFileJson evilLib).compress
  let forgedExe := work / "fib_forged_bignat_cert"
  let forgedCertPath := work / "fib_forged_bignat.cert.json"
  let cEvil ← IxCC.Cli.main ["compile", s!"{fx}/fib.ixe", "--equations", s!"{fx}/fib.equations.json",
    "--bignat", "--uncertified", "--bignat-lib", evilLibPath.toString,
    "--exe", forgedExe.toString, "--embed-cert", "--emit-cert", forgedCertPath.toString]
  expectEq a cEvil 0 "C-1 setup: attacker builds self-consistent forged BigNat exe with evilLib"
  let forgedBytes ← IO.FS.readBinFile forgedExe
  -- 1. Unpinned `verifyExeBytes` and `verify-exe` MUST REJECT forged exe!
  expectRefused a "C-1 forgery: evilLib exe rejected by default verifyExeBytes" forgedBytes
  let vcEvilDefault ← IxCC.Cli.main ["verify-exe", forgedExe.toString, "--uncertified"]
  expectEq a vcEvilDefault 3 "C-1 forgery: evilLib exe rejected by unpinned ixcc verify-exe (exit 3)"
  -- 2. Verifier pinning the REAL digest/lib MUST REJECT forged exe!
  expect a (!(verifyExeBytes forgedBytes none none Src.KernelFront.defaultLimits bnTrustDig).isOk)
    "C-1 forgery: evilLib exe rejected by verifyExeBytes with real pinned digest"
  expect a (!(verifyExeBytes forgedBytes none none Src.KernelFront.defaultLimits bnTrustLib).isOk)
    "C-1 forgery: evilLib exe rejected by verifyExeBytes with real trusted lib"
  let vcEvilPinDig ← IxCC.Cli.main ["verify-exe", forgedExe.toString, "--uncertified", "--expect-bignat-digest", bnDig.toHex]
  expectEq a vcEvilPinDig 3 "C-1 forgery: evilLib exe rejected by ixcc verify-exe --uncertified --expect-bignat-digest REAL"
  let vcEvilPinLib ← IxCC.Cli.main ["verify-exe", forgedExe.toString, "--uncertified", "--bignat-lib", bnLibPath.toString]
  expectEq a vcEvilPinLib 3 "C-1 forgery: evilLib exe rejected by ixcc verify-exe --uncertified --bignat-lib REAL"
  -- 3. `check-cert` MUST REJECT forged cert both without flags AND with real `--bignat-lib` / `--expect-bignat-digest`!
  let ccEvilDefault ← IxCC.Cli.main ["check-cert", s!"{fx}/fib.ixe", "--equations", s!"{fx}/fib.equations.json",
    "--cert", forgedCertPath.toString]
  expectEq a ccEvilDefault 3 "C-1 forgery: evilLib cert rejected by unpinned ixcc check-cert (exit 3)"
  let ccEvilPinLib ← IxCC.Cli.main ["check-cert", s!"{fx}/fib.ixe", "--equations", s!"{fx}/fib.equations.json",
    "--cert", forgedCertPath.toString, "--bignat-lib", bnLibPath.toString]
  expectEq a ccEvilPinLib 3 "C-1 forgery: evilLib cert rejected by ixcc check-cert --bignat-lib REAL"
  let ccEvilPinDig ← IxCC.Cli.main ["check-cert", s!"{fx}/fib.ixe", "--equations", s!"{fx}/fib.equations.json",
    "--cert", forgedCertPath.toString, "--expect-bignat-digest", bnDig.toHex]
  expectEq a ccEvilPinDig 3 "C-1 forgery: evilLib cert rejected by ixcc check-cert --expect-bignat-digest REAL"
  -- 8b. Mode `0x02` `--bignat --opt --uncertified`
  let fibBnOptM2Exe := work / "fib_bignat_opt_m02_cert"
  let cBn2 ← IxCC.Cli.main ["compile", s!"{fx}/fib.ixe", "--equations", s!"{fx}/fib.equations.json",
    "--bignat", "--opt", "--uncertified", "--bignat-lib", bnLibPath.toString,
    "--exe", fibBnOptM2Exe.toString, "--embed-cert", "--cert-mode", "02"]
  expectEq a cBn2 0 "ixcc compile --bignat --opt --uncertified --exe --embed-cert --cert-mode 02 (fib)"
  let fibBnOptM2Bytes ← IO.FS.readBinFile fibBnOptM2Exe
  expectRefused a "C-1: fib_bignat_opt_m02_cert refused by default verifyExeBytes" fibBnOptM2Bytes
  let vFibBnOptM2 ← match verifyExeBytes fibBnOptM2Bytes none none Src.KernelFront.defaultLimits bnTrustDig with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"verifyExeBytes mode 0x02 (fib --bignat --opt): {e.render}")
  expect a (vFibBnOptM2.isBigNat && vFibBnOptM2.certMode == modeSuccinct &&
      vFibBnOptM2.certLevel == .replayOnly &&
      vFibBnOptM2.coreHash?.isSome && vFibBnOptM2.metrics?.isSome &&
      vFibBnOptM2.bigNatLibDigest? == some bnDig)
    "fib --bignat --opt mode 0x02 verified with isBigNat, replayOnly, coreHash, metrics, and pinned digest"
  checkHardenedLayout a "fib_bignat_opt_m02_cert" fibBnOptM2Bytes vFibBnOptM2.coreSize
  let vcBn2NoTrust ← IxCC.Cli.main ["verify-exe", fibBnOptM2Exe.toString, "--uncertified"]
  expectEq a vcBn2NoTrust 3 "C-1: ixcc verify-exe --uncertified mode 0x02 without trust anchor exits 3"
  let vcBn2 ← IxCC.Cli.main ["verify-exe", fibBnOptM2Exe.toString, "--uncertified", "--expect-bignat-digest", bnDig.toHex]
  expectEq a vcBn2 0 "ixcc verify-exe --uncertified mode 0x02 --expect-bignat-digest (fib --bignat --opt)"
  let bnM2PageEnd := X86.Exe.alignUp vFibBnOptM2.coreSize certPageSize
  for (tag, off) in [
      ("bn-m02 tampered coreHash", bnM2PageEnd + 12),
      ("bn-m02 tampered metrics.codeBytes", bnM2PageEnd + 156),
      ("bn-m02 tampered bundle byte", bnM2PageEnd + 210),
      ("bn-m02 tampered core byte", vFibBnOptM2.coreSize / 2)] do
    let b := fibBnOptM2Bytes.get! off
    expect a (!(verifyExeBytes (fibBnOptM2Bytes.set! off (b ^^^ 0x01)) none none
        Src.KernelFront.defaultLimits bnTrustDig).isOk)
      s!"fib_bignat_opt_m02_cert: {tag}"
  if o.run then
    runChecked a "fib_bignat_cert 25" fibBnExe ["25"] 0 "75025\n" ""
    runChecked a "fib_bignat_opt_m02_cert 25" fibBnOptM2Exe ["25"] 0 "75025\n" ""
  out := out.push s!"lib-pinned --bignat (Mode 01 & --opt Mode 02) + C-1 forgery & M-6 controls: \
    core {vFibBn.coreSize}/{vFibBnOptM2.coreSize} B, {nBnTamper + 18} negative controls refused"

  -- 9. CertLevel wire encoding (Mode 0x01 byte [9] high nibble + Mode 0x02 byte [11]) &
  --    `verifyExeBytesCertified` `max minLevel embeddedLevel` anti-downgrade controls
  let (fibCoreSz, fibPayBytes) ← IO.ofExcept ((extractTrailer fibBytes).mapError (·.render))
  let fibCore := zeroShdr (fibBytes.extract 0 fibCoreSz)
  let fibPay ← IO.ofExcept ((Payload.decode fibPayBytes).mapError (·.render))
  let fibGroundedImg ← IO.ofExcept ((attachTrailer fibCore { fibPay with certLevel := .grounded }.encode).mapError (·.render))
  let fibShapedImg ← IO.ofExcept ((attachTrailer fibCore { fibPay with certLevel := .shaped }.encode).mapError (·.render))
  let fibReplayImg ← IO.ofExcept ((attachTrailer fibCore { fibPay with certLevel := .replayOnly }.encode).mapError (·.render))
  match IxCC.verifyExeBytesCertified .grounded fibGroundedImg with
  | .ok c =>
    expect a (c.verified.certLevel == .grounded && c.enforcedLevel == .grounded && c.shape?.isSome)
      "CertLevel Mode 01: grounded exe accepted by verifyExeBytesCertified .grounded"
  | .error e => expect a false s!"CertLevel Mode 01: grounded exe refused: {e.render}"
  match IxCC.verifyExeBytesCertified .replayOnly fibGroundedImg with
  | .ok c =>
    expect a (c.verified.certLevel == .grounded && c.enforcedLevel == .grounded && c.shape?.isSome)
      "CertLevel Mode 01 anti-downgrade: minLevel=.replayOnly still enforces .grounded + shape"
  | .error e => expect a false s!"CertLevel Mode 01 anti-downgrade: {e.render}"
  expect a (!(IxCC.verifyExeBytesCertified .grounded fibShapedImg).isOk)
    "CertLevel Mode 01 anti-downgrade: .shaped exe refused when minLevel=.grounded"
  expect a (!(IxCC.verifyExeBytesCertified .grounded fibReplayImg).isOk)
    "CertLevel Mode 01 anti-downgrade: .replayOnly exe refused when minLevel=.grounded"
  expect a (!(IxCC.verifyExeBytesCertified .shaped fibReplayImg).isOk)
    "CertLevel Mode 01 anti-downgrade: .replayOnly exe refused when minLevel=.shaped"
  match IxCC.verifyExeBytesCertified .shaped fibShapedImg with
  | .ok c =>
    expect a (c.verified.certLevel == .shaped && c.enforcedLevel == .shaped && c.shape?.isSome)
      "CertLevel Mode 01: .shaped exe accepted by verifyExeBytesCertified .shaped"
  | .error e => expect a false s!"CertLevel Mode 01: .shaped exe refused: {e.render}"
  -- Mode 0x02 (`--opt`) with `.grounded` header + inner bundle
  let fibM2Inner ← IO.ofExcept ((Payload.decode fibM2Payload.bundleBytes).mapError (·.render))
  let fibM2GroundedPayload : CertMode02Payload :=
    { fibM2Payload with
      certLevel := .grounded
      bundleBytes := { fibM2Inner with certLevel := .grounded }.encode }
  let fibM2GroundedImg ← IO.ofExcept ((attachTrailer fibM2Core (encodeMode02Payload fibM2GroundedPayload)).mapError (·.render))
  match IxCC.verifyExeBytesCertified .grounded fibM2GroundedImg with
  | .ok c =>
    expect a (c.verified.certMode == modeSuccinct && c.verified.certLevel == .grounded &&
        c.enforcedLevel == .grounded && c.shape?.isSome)
      "CertLevel Mode 02 (--opt): grounded exe accepted by verifyExeBytesCertified .grounded"
  | .error e => expect a false s!"CertLevel Mode 02 (--opt): grounded exe refused: {e.render}"
  -- A plain-RC `--opt` executable passes the real grounding check at `.grounded`; a `--machine`
  -- executable re-stamped `.grounded` (a route without a grounding check) is refused.
  let rcGroundedOk : Bool := match IxCC.verifyExeBytesCertified .grounded fibRcBytes with
    | .ok c => c.enforcedLevel == .grounded && c.verified.claim.policy == .plainRc
    | .error _ => false
  expect a rcGroundedOk "CertLevel: plain-RC --opt exe accepted by verifyExeBytesCertified .grounded"
  let (machCoreSz, machPayBytes) ← IO.ofExcept ((extractTrailer machBytes).mapError (·.render))
  let machPay ← IO.ofExcept ((Payload.decode machPayBytes).mapError (·.render))
  let machGroundedImg ← IO.ofExcept ((attachTrailer (zeroShdr (machBytes.extract 0 machCoreSz))
    { machPay with certLevel := .grounded }.encode).mapError (·.render))
  expect a (!(IxCC.verifyExeBytesCertified .replayOnly machGroundedImg).isOk)
    "CertLevel: --machine exe re-stamped .grounded refused"
  -- Anti-downgrade on `--bignat`: stamping `.grounded` on a BigNat exe MUST be refused even with
  -- `minLevel = .replayOnly` AND valid `bnTrustDig`!
  let bnPay ← IO.ofExcept ((Payload.decode bnPayBytes).mapError (·.render))
  let bnCore := zeroShdr (fibBnBytes.extract 0 vFibBn.coreSize)
  let bnGroundedImg ← IO.ofExcept ((attachTrailer bnCore { bnPay with certLevel := .grounded }.encode).mapError (·.render))
  expect a (!(IxCC.verifyExeBytesCertified .replayOnly bnGroundedImg none none Src.KernelFront.defaultLimits bnTrustDig).isOk)
    "CertLevel anti-downgrade: .grounded-stamped BigNat exe refused even at minLevel=.replayOnly with valid BigNatTrust"
  expect a ((IxCC.verifyExeBytesCertified .replayOnly fibBnBytes none none Src.KernelFront.defaultLimits bnTrustDig).isOk)
    "CertLevel control: .replayOnly BigNat exe accepted at minLevel=.replayOnly with valid BigNatTrust"
  out := out.push "CertLevel anti-downgrade (Mode 01/02, --opt, BigNat floor): positive & negative controls passed"
  out := out ++ (← s75Part a o work fx fibRcBytes fibBnBytes fibBnExe fibM2Exe machExe bnDig)

  out := out ++ (← stdinPart a o work)
  return out

end IxCCTests.Exe.Cert
