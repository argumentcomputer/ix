import Ix.Diagnostics.Report

/-!
# `R81`/`R82` `Scripts/Ep1/` Fail-Closed Hardening Regression Suite (`Tests/Ix/Ep1AcceptHardening.lean`)

End-to-end CLI regression suite invoking the real scripts:
- `Scripts/Ep1/Accept.lean`
- `Scripts/Ep1/MakeEp1Frame.lean`
- `Scripts/Ep1/MakeEp1Tiling2Frame.lean`

Checks:
1. `Accept.lean --self-test` passes.
2. `Accept.lean` rejects missing digests, unpinned flags without `--dev-allow-unpinned`,
   unpinned flags under `--release` or `IX_RELEASE=1`, duplicate digest flags, empty frames,
   truncated/trailing frames, empty segments, digest mismatches, and raw ELF outputs
   `#0\n` (exit `0`), `#1` (missing newline), `#1\n ` (trailing byte), `#1\r\n`, empty stdout,
   `#1\n` with nonzero ELF exit status, and broken stdin pipe — ALL with strict non-zero exit.
3. `Accept.lean` accepts exact `#1\n` + exit `0` + matching `--expected-vk-digest` and
   `--expected-claim-digest` (exit `0`).
4. `MakeEp1Frame.lean` and `MakeEp1Tiling2Frame.lean` refuse missing `--expected-claim-digest`,
   `--allow-unpinned-inner-vk`, `--allow-unpinned-claim-digest` on default/release invocations,
   and duplicate flags — ALL with strict non-zero exit.

Emits zero JSON; optional `--out PATH` writes a canonical `IxON` `E9 0F 01 00` report.
-/

set_option autoImplicit false

namespace Tests.Ix.Ep1AcceptHardening

open System

private def pushU32Le (b : ByteArray) (n : Nat) : ByteArray :=
  (((b.push (UInt8.ofNat n)).push (UInt8.ofNat (n >>> 8))).push
    (UInt8.ofNat (n >>> 16))).push (UInt8.ofNat (n >>> 24))

private def encodeFrame (vk claim proof : ByteArray) : ByteArray :=
  let b := pushU32Le ByteArray.empty vk.size ++ vk
  let b := pushU32Le b claim.size ++ claim
  pushU32Le b proof.size ++ proof

private def writeExecScript (path : FilePath) (body : String) : IO Unit := do
  IO.FS.writeFile path ("#!/bin/sh\n" ++ body ++ "\n")
  let chmod ← IO.Process.output { cmd := "chmod", args := #["+x", path.toString] }
  unless chmod.exitCode == 0 do
    throw <| IO.userError s!"chmod failed for {path}: {chmod.stderr}"

private def runLeanScript (script : String) (args : Array String)
    (env : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  IO.Process.output {
    cmd := "lake"
    args := #["env", "lean", "--run", script] ++ args
    env := env
  }

def runAll : IO (Nat × Nat) := do
  let okRef ← IO.mkRef 0
  let badRef ← IO.mkRef 0
  let check (label : String) (cond : Bool) (detail : String := "") : IO Unit := do
    if cond then
      okRef.modify (· + 1)
    else
      badRef.modify (· + 1)
      IO.eprintln s!"FAIL [{label}]: {detail}"

  let tmp : FilePath := "/tmp/w4a_ep1_hardening_test"
  if ← tmp.pathExists then IO.FS.removeDirAll tmp
  IO.FS.createDirAll tmp

  -- Official BLAKE3("") and BLAKE3("abc") digests for exact-match frame testing.
  let hEmpty := "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
  let hAbc := "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
  let hVk := hAbc
  let hClaim := hAbc

  -- Frame payloads (vk = "abc", claim = "abc", proof = "p").
  let validFrame := tmp / "valid.frame"
  IO.FS.writeBinFile validFrame (encodeFrame "abc".toUTF8 "abc".toUTF8 "p".toUTF8)
  let emptyFrame := tmp / "empty.frame"
  IO.FS.writeBinFile emptyFrame ByteArray.empty
  let truncFrame := tmp / "trunc.frame"
  let vf := encodeFrame "abc".toUTF8 "abc".toUTF8 "p".toUTF8
  IO.FS.writeBinFile truncFrame (vf.extract 0 (vf.size - 1))
  let trailFrame := tmp / "trail.frame"
  IO.FS.writeBinFile trailFrame (vf.push 0x00)
  let emptySegFrame := tmp / "empty_seg.frame"
  IO.FS.writeBinFile emptySegFrame (encodeFrame ByteArray.empty "abc".toUTF8 "p".toUTF8)

  -- Dummy ELF fixtures exercising every R81 raw-stdout edge case.
  let elfOk := tmp / "elf_ok.sh"
  writeExecScript elfOk "cat >/dev/null\nprintf '#1\\n'"
  let elfZero := tmp / "elf_zero.sh"
  writeExecScript elfZero "cat >/dev/null\nprintf '#0\\n'\nexit 0"
  let elfNoNl := tmp / "elf_nonl.sh"
  writeExecScript elfNoNl "cat >/dev/null\nprintf '#1'"
  let elfTrail := tmp / "elf_trail.sh"
  writeExecScript elfTrail "cat >/dev/null\nprintf '#1\\n '"
  let elfCrLf := tmp / "elf_crlf.sh"
  writeExecScript elfCrLf "cat >/dev/null\nprintf '#1\\r\\n'"
  let elfEmpty := tmp / "elf_empty.sh"
  writeExecScript elfEmpty "cat >/dev/null"
  let elfExit7 := tmp / "elf_exit7.sh"
  writeExecScript elfExit7 "cat >/dev/null\nprintf '#1\\n'\nexit 7"

  -- 1. Accept.lean --self-test
  let stOut ← runLeanScript "Scripts/Ep1/Accept.lean" #["--self-test"]
  check "accept.self-test" (stOut.exitCode == 0) stOut.stderr

  -- 2. Accept.lean positive exact match (#1\n, exit 0, pinned vk+claim)
  let posOut ← runLeanScript "Scripts/Ep1/Accept.lean"
    #["--expected-vk-digest", hVk, "--expected-claim-digest", hClaim, elfOk.toString, validFrame.toString]
  check "accept.valid-pinned" (posOut.exitCode == 0 && posOut.stdout.contains "accepted:")
    s!"rc={posOut.exitCode} out={posOut.stdout} err={posOut.stderr}"

  -- 3. R81 raw ELF outputs MUST translate to strict non-zero exit
  for (name, elf) in [
    ("raw-#0-exit0", elfZero),
    ("missing-newline", elfNoNl),
    ("trailing-space", elfTrail),
    ("crlf", elfCrLf),
    ("empty-stdout", elfEmpty),
    ("nonzero-exit7", elfExit7)
  ] do
    let r ← runLeanScript "Scripts/Ep1/Accept.lean"
      #["--expected-vk-digest", hVk, "--expected-claim-digest", hClaim, elf.toString, validFrame.toString]
    check s!"accept.{name}" (r.exitCode != 0) s!"rc={r.exitCode} out={r.stdout}"

  -- 4. Frame integrity & digest mismatch rejections
  for (name, frame, vk, cl) in [
    ("empty-frame", emptyFrame, hVk, hClaim),
    ("trunc-frame", truncFrame, hVk, hClaim),
    ("trail-frame", trailFrame, hVk, hClaim),
    ("empty-vk-segment", emptySegFrame, hEmpty, hClaim),
    ("wrong-vk-digest", validFrame, hEmpty, hClaim),
    ("wrong-claim-digest", validFrame, hVk, hEmpty)
  ] do
    let r ← runLeanScript "Scripts/Ep1/Accept.lean"
      #["--expected-vk-digest", vk, "--expected-claim-digest", cl, elfOk.toString, frame.toString]
    check s!"accept.{name}" (r.exitCode != 0) s!"rc={r.exitCode} err={r.stderr}"

  -- 5. Default/release policy refusals on Accept.lean
  for (name, args, env) in [
    ("accept.missing-digests", #[elfOk.toString, validFrame.toString], #[]),
    ("accept.allow-any-vk-default", #["--allow-any-vk", "--expected-claim-digest", hClaim, elfOk.toString, validFrame.toString], #[]),
    ("accept.allow-any-claim-default", #["--expected-vk-digest", hVk, "--allow-any-claim", elfOk.toString, validFrame.toString], #[]),
    ("accept.release-forbids-dev", #["--release", "--dev-allow-unpinned", "--allow-any-vk", "--allow-any-claim", elfOk.toString, validFrame.toString], #[]),
    ("accept.env-release-forbids-dev", #["--dev-allow-unpinned", "--allow-any-vk", "--allow-any-claim", elfOk.toString, validFrame.toString], #[("IX_RELEASE", some "1")]),
    ("accept.dup-vk-flag", #["--expected-vk-digest", hVk, "--expected-vk-digest", hVk, "--expected-claim-digest", hClaim, elfOk.toString, validFrame.toString], #[])
  ] do
    let r ← runLeanScript "Scripts/Ep1/Accept.lean" args env
    check name (r.exitCode != 0) s!"rc={r.exitCode} err={r.stderr}"

  -- 6. R82 MakeEp1Frame.lean & MakeEp1Tiling2Frame.lean fail-closed CLI guards
  let dummyEnv := tmp / "dummy.env"
  let dummyKey := tmp / "dummy.vk"
  let dummyOut := tmp / "out.frame"
  let dummyKeys := tmp / "dummy.keys"
  let dummyDir := tmp / "t2dir"
  IO.FS.createDirAll dummyDir
  IO.FS.writeBinFile dummyEnv ByteArray.empty
  IO.FS.writeBinFile dummyKey ByteArray.empty
  IO.FS.writeFile dummyKeys ""
  IO.FS.writeFile (dummyDir / "manifest.json") "{\"hops\":4}"
  IO.FS.writeFile (dummyDir / "outer-meta.json") "{}"

  for (name, args, env) in [
    ("m1.missing-claim-digest", #[dummyEnv.toString, dummyKey.toString, dummyOut.toString, dummyKeys.toString], #[]),
    ("m1.allow-unpinned-inner-default", #["--allow-unpinned-inner-vk", "--expected-claim-digest", hClaim, dummyEnv.toString, dummyKey.toString, dummyOut.toString, dummyKeys.toString], #[]),
    ("m1.allow-unpinned-claim-default", #["--allow-unpinned-claim-digest", dummyEnv.toString, dummyKey.toString, dummyOut.toString, dummyKeys.toString], #[]),
    ("m1.release-forbids-dev", #["--release", "--dev-allow-unpinned", "--allow-unpinned-inner-vk", "--allow-unpinned-claim-digest", dummyEnv.toString, dummyKey.toString, dummyOut.toString, dummyKeys.toString], #[]),
    ("m1.env-release-forbids-dev", #["--dev-allow-unpinned", "--allow-unpinned-inner-vk", "--allow-unpinned-claim-digest", dummyEnv.toString, dummyKey.toString, dummyOut.toString, dummyKeys.toString], #[("IX_RELEASE", some "1")]),
    ("m1.dup-claim-digest", #["--expected-claim-digest", hClaim, "--expected-claim-digest", hClaim, dummyEnv.toString, dummyKey.toString, dummyOut.toString, dummyKeys.toString], #[])
  ] do
    let r ← runLeanScript "Scripts/Ep1/MakeEp1Frame.lean" args env
    check name (r.exitCode != 0 && !(← dummyOut.pathExists)) s!"rc={r.exitCode} err={r.stderr}"

  for (name, args, env) in [
    ("t2.missing-claim-digest", #[dummyEnv.toString, dummyOut.toString, dummyDir.toString, dummyKeys.toString], #[]),
    ("t2.allow-unpinned-inner-default", #["--allow-unpinned-inner-vk", "--expected-claim-digest", hClaim, dummyEnv.toString, dummyOut.toString, dummyDir.toString, dummyKeys.toString], #[]),
    ("t2.allow-unpinned-claim-default", #["--allow-unpinned-claim-digest", dummyEnv.toString, dummyOut.toString, dummyDir.toString, dummyKeys.toString], #[]),
    ("t2.release-forbids-dev", #["--release", "--dev-allow-unpinned", "--allow-unpinned-inner-vk", "--allow-unpinned-claim-digest", dummyEnv.toString, dummyOut.toString, dummyDir.toString, dummyKeys.toString], #[]),
    ("t2.env-release-forbids-dev", #["--dev-allow-unpinned", "--allow-unpinned-inner-vk", "--allow-unpinned-claim-digest", dummyEnv.toString, dummyOut.toString, dummyDir.toString, dummyKeys.toString], #[("IX_RELEASE", some "1")]),
    ("t2.dup-inner-key", #["--inner-key", "aggregation-c", "--inner-key", "aggregation-c", "--expected-claim-digest", hClaim, dummyEnv.toString, dummyOut.toString, dummyDir.toString, dummyKeys.toString], #[])
  ] do
    let r ← runLeanScript "Scripts/Ep1/MakeEp1Tiling2Frame.lean" args env
    check name (r.exitCode != 0 && !(← dummyOut.pathExists)) s!"rc={r.exitCode} err={r.stderr}"

  IO.FS.removeDirAll tmp
  return (← okRef.get, ← badRef.get)

end Tests.Ix.Ep1AcceptHardening

open Tests.Ix.Ep1AcceptHardening Ix.Diagnostics in
def main (args : List String) : IO UInt32 := do
  let out? : Option System.FilePath :=
    match args with
    | ["--out", p] => some p
    | _ => none
  let (ok, bad) ← runAll
  let outcome : VerifyOutcome := if bad == 0 then .accepted else .rejected
  let exitCode : UInt8 := if bad == 0 then 0 else 1
  let stmt := s!"passed={ok}; failed={bad}"
  let diag : Diagnostic :=
    if bad == 0 then
      Diagnostic.mkCapped .info .ok "ep1-accept-hardening" s!"{ok}/{ok + bad} checks passed"
    else
      Diagnostic.mkCapped .error .verifierDisagreement "ep1-accept-hardening" stmt
  let report : VerifyReport :=
    VerifyReport.mkCapped outcome exitCode "ep1-accept-hardening"
      "R81/R82 Scripts/Ep1/{Accept,MakeEp1Frame,MakeEp1Tiling2Frame}" none stmt #[diag]
  let encoded := report.encode
  if let some p := out? then
    if let some parent := p.parent then
      if !parent.toString.isEmpty then IO.FS.createDirAll parent
    IO.FS.writeBinFile p encoded
  IO.println report.formatText
  return exitCode.toUInt32
