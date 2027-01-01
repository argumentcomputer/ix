import Ix.Cli.FormalAiur
import Ix.Cli.FormalAggregate
import Ix.Cli.VerifyCmd
import Ix.Cli.CompressCmd
import Ix.Cli.AiurStages
import Ix.Cli.PureStarkVerifierKernel
import Ix.Cert.MultiStark.V7PureVerifier
import IxCK.Kernel.Ixon.Prelude

/-! # IX-54: Entry-index pinning on direct `IXAIUR2` & `--binding-proof` paths

Unit and negative-control checks ensuring `Ix.Cli.FormalAiur.verify` enforces
`FormalKeys.checkEntry FormalKeys.ixvmAProgram` (alongside `FormalKeys.check` and the call
namespace check) on BOTH:
1. the direct IxVM proof path (`ix verify <proof>`), and
2. the binding-proof path (`ix verify --binding-proof <binding> <proof>`),
failing closed before `verifyWrapper` is ever invoked whenever an artifact's
entry index for `"IxVM::verify_claim"` differs from `tools/formal-aiur.keys`. -/

namespace Tests.Ix.FormalEntryPin

open Ix.Cli Ix.Cli.FormalAiur

private def mentions (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def expectFail (label needle : String) (act : IO Unit) : IO Unit := do
  match ← act.toBaseIO with
  | .ok () => throw (IO.userError s!"formal-entry-pin: {label}: unexpectedly succeeded")
  | .error e =>
    let msg := toString e
    unless mentions msg needle do
      throw (IO.userError s!"formal-entry-pin: {label}: expected `{needle}`, got `{msg}`")

private def parseVerify (args : List String) : IO Cli.Parsed := do
  match devVerifyCmd.parse args with
  | .ok (_, parsed) => return parsed
  | .error _ => throw (IO.userError s!"formal-entry-pin: failed to parse devVerify args {args}")

private def checkRowCapV7Retirement (directClaim : Ix.Claim)
    (synthV6VkBytes synthV7VkBytes synthRawWeighted24 : ByteArray) : IO Unit := do
  let retiredV6Wrapper : Ixon.Proof :=
    { claim := directClaim, proof := "IXAIUR2\x00".toUTF8 ++ synthRawWeighted24 }
  expectFail "retired Protocol v6 IXAIUR2 proof rejected by checkCompiledProofRowCap"
    "Protocol v6"
    (checkCompiledProofRowCap synthV7VkBytes retiredV6Wrapper (some 24))
  let v7Hdr : Ix.Cert.V7.V7Header := {
    zk := false
    extDegree := .fp5
    params := Ix.Cert.V7.innerLb3Arity16Params
    fixedOuterShape := false
    saltBytes := 0
    shrinkerVkDigest64 := Ix.Crypto.Blake2b512.Digest64.zero
    claimDigest64 := Ix.Crypto.Blake2b512.Digest64.zero
  }
  let v7HdrBytes ← IO.ofExcept (v7Hdr.encode.mapError fun e => s!"v7 header encode: {reprStr e}")
  let pureV7Wrapper : Ixon.Proof :=
    { claim := directClaim, proof := v7HdrBytes ++ synthRawWeighted24 }
  -- `#1068` P0-2: Pure v7 `F9 00 00 06` MUST enforce exact C6-weighted `row_cap`!
  checkCompiledProofRowCap synthV7VkBytes pureV7Wrapper (some 24)
  expectFail "Pure v7 F9 00 00 06 unweighted=12 <= cap=12 < weighted=24 refused"
    "compiled IxVM row_cap refused"
    (checkCompiledProofRowCap synthV7VkBytes pureV7Wrapper (some 12))
  expectFail "Pure v7 F9 00 00 06 weighted=24 > row_cap=23 refused"
    "compiled IxVM row_cap refused"
    (checkCompiledProofRowCap synthV7VkBytes pureV7Wrapper (some 23))
  expectFail "Pure v7 F9 00 00 06 rejects retired layout-7 v6 VK" "Protocol v6"
    (checkCompiledProofRowCap synthV6VkBytes pureV7Wrapper (some 24))

private def checkHeliumP0P1Controls : IO Unit := do
  -- 10. Helium QC P0-1 & P1-2/P1-3 security controls:
  --     (a) `verifyAggrV7ZkEnvelope` rejects forged/unpinned `zkVkBytes` even when the 141-byte
  --         header spoofs the pinned `zkVkDigest64`.
  --     (b) `PureStarkVerifier.verifyProtocolV7Envelope` binds the 141-byte header's
  --         `shrinkerVkDigest64`, `claimDigest64`, and `params` strictly to `(vkBytes, claimsBytes)`.
  --     (c) `V7PureVerifier.decodeV7Key` rejects retired `mla=1` and sub-floor `CDHZ25` VKs.
  --     (d) `WhirEnvelopeHeader` (`F9 04` transparent / `F9 05` ZK) round-trip + fail-closed
  --         tamper/wrong-VK/wrong-claim checks.
  let aggrPin ← FormalKeys.pinnedV7AggrFor FormalKeys.aggrV7Program
  let some pinnedZkVk64Addr := Address.fromString aggrPin.zkVkDigest64
    | throw (IO.userError "formal-entry-pin: malformed pinned aggregation-v7 zkVkDigest64")
  let some pinnedZkVk64 := Ix.Crypto.Blake2b512.Digest64.ofBytesAt? pinnedZkVk64Addr.hash 0
    | throw (IO.userError "formal-entry-pin: pinned aggregation-v7 zkVkDigest64 not 64 bytes")
  let validV7Vk := Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk
  let forgedZkHeader : Ix.Cert.V7.V7Header := {
    zk := true
    extDegree := .fp5
    params := Ix.Cert.V7.innerLb3Arity16Params
    fixedOuterShape := true
    saltBytes := 64
    shrinkerVkDigest64 := pinnedZkVk64
    claimDigest64 := Ix.Crypto.Blake2b512.Digest64.zero
  }
  let forgedZkHdrBytes ← IO.ofExcept (forgedZkHeader.encode.mapError fun e => s!"forged zk hdr: {reprStr e}")
  expectFail "P0-1: verifyAggrV7ZkEnvelope rejects arbitrary/unpinned zkVkBytes"
    "Protocol v7-zk"
    (discard <| FormalAggregate.verifyAggrV7ZkEnvelope validV7Vk
      (ByteArray.mk (Array.replicate 144 0)) (ByteArray.mk (Array.replicate 64 1))
      (forgedZkHdrBytes ++ ByteArray.mk #[1, 0, 0, 0])
      (some PureStarkVerifierKernel.v7Backend))
  let some validVkDig64 := Ix.Crypto.Blake2b512.Digest64.ofBytesAt? validV7Vk 6
    | throw (IO.userError "formal-entry-pin: sampleValidV7FullVk missing vkDigest64")
  let sampleClaims := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let actualClaimDig64Bytes ← IO.ofExcept (Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes sampleClaims)
  let some actualClaimDig64 := Ix.Crypto.Blake2b512.Digest64.ofBytesAt? actualClaimDig64Bytes 0
    | throw (IO.userError "formal-entry-pin: actualClaimDig64 not 64 bytes")
  let some wrongVkDig64 := Ix.Crypto.Blake2b512.Digest64.ofBytesAt?
      ((validV7Vk.extract 6 70).set! 0 ((validV7Vk.get! 6) ^^^ 1)) 0
    | throw (IO.userError "formal-entry-pin: wrongVkDig64 decode failed")
  let some wrongClaimDig64 := Ix.Crypto.Blake2b512.Digest64.ofBytesAt?
      (actualClaimDig64Bytes.set! 0 ((actualClaimDig64Bytes.get! 0) ^^^ 1)) 0
    | throw (IO.userError "formal-entry-pin: wrongClaimDig64 decode failed")
  let mkV7Env (vkD clD : Ix.Crypto.Blake2b512.Digest64) (p : Ix.Cert.V7.V7Params) : IO ByteArray := do
    let h : Ix.Cert.V7.V7Header := {
      zk := false, extDegree := .fp5, params := p,
      fixedOuterShape := false, saltBytes := 0,
      shrinkerVkDigest64 := vkD, claimDigest64 := clD
    }
    let hb ← IO.ofExcept (h.encode.mapError fun e => s!"v7 env hdr: {reprStr e}")
    pure (hb ++ ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0])
  expectFail "P0-1: verifyProtocolV7Envelope rejects header vkDigest64 mismatch"
    "v7 envelope vk_digest_64 mismatch"
    (discard <| PureStarkVerifier.verifyProtocolV7Envelope validV7Vk sampleClaims
      (← mkV7Env wrongVkDig64 actualClaimDig64 Ix.Cert.V7.innerLb3Arity16Params)
      (some PureStarkVerifierKernel.v7Backend))
  expectFail "P0-1: verifyProtocolV7Envelope rejects header claimDigest64 mismatch"
    "v7 envelope claim_digest_64 mismatch"
    (discard <| PureStarkVerifier.verifyProtocolV7Envelope validV7Vk sampleClaims
      (← mkV7Env validVkDig64 wrongClaimDig64 Ix.Cert.V7.innerLb3Arity16Params)
      (some PureStarkVerifierKernel.v7Backend))
  expectFail "P0-1: verifyProtocolV7Envelope rejects header FRI params mismatch (lb=4 header vs lb=3 VK)"
    "FRI parameters differ from verifying key"
    (discard <| PureStarkVerifier.verifyProtocolV7Envelope validV7Vk sampleClaims
      (← mkV7Env validVkDig64 actualClaimDig64 Ix.Cert.V7.innerLb4Params)
      (some PureStarkVerifierKernel.v7Backend))
  unless (Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key validV7Vk).isSome do
    throw (IO.userError "formal-entry-pin: decodeV7Key rejected valid CDHZ25 sampleValidV7FullVk")
  if (Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key (validV7Vk.set! 76 1)).isSome then
    throw (IO.userError "formal-entry-pin: decodeV7Key accepted retired mla=1 VK")
  if (Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key (validV7Vk.set! 78 174)).isSome then
    throw (IO.userError "formal-entry-pin: decodeV7Key accepted sub-floor q=174 VK")
  let whirHdr : Ix.Cert.V7.WhirEnvelopeHeader := {
    zk := true
    preset := .v7J
    logN := 20
    queryPowBits := 28
    numCols := 20
    fixedOuterShape := true
    saltBytes := 64
    innerVkDigest64 := validVkDig64
    claimDigest64 := actualClaimDig64
  }
  let whirHdrBytes ← IO.ofExcept (whirHdr.encode.mapError fun e => s!"whir hdr: {reprStr e}")
  let whirDecOk := match Ix.Cert.V7.WhirEnvelopeHeader.decode whirHdrBytes with
    | .ok d => d == whirHdr
    | .error _ => false
  unless whirHdrBytes.size == Ix.Cert.V7.whirHeaderLen &&
      Ix.Cert.V7.isWhirZkEnvelopePrefix whirHdrBytes && whirDecOk do
    throw (IO.userError "formal-entry-pin: WhirEnvelopeHeader F9 05 round-trip failed")
  expectFail "P0-1: release verifyCertiWhirEnvelope fails closed unconditionally on F9 05"
    "PCS proximity"
    (discard <| PureStarkVerifier.verifyCertiWhirEnvelope
      validVkDig64.toBytes sampleClaims
      (whirHdrBytes ++ ByteArray.mk (Array.replicate 900 0))
      (some PureStarkVerifierKernel.v7Backend))
  expectFail "P0-2: verifyCertiWhirPcsDiagnostic rejects forged innerVkDigest64"
    "inner_vk_digest_64 does not match pinned verifying key"
    (discard <| PureStarkVerifier.verifyCertiWhirPcsDiagnostic
      wrongVkDig64.toBytes sampleClaims
      (whirHdrBytes ++ ByteArray.mk (Array.replicate 900 0))
      (some PureStarkVerifierKernel.v7Backend))
  let otherClaims := ByteArray.mk
    #[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]
  expectFail "P0-2: verifyCertiWhirPcsDiagnostic rejects forged claimDigest64"
    "claim_digest_64 does not match expected claim"
    (discard <| PureStarkVerifier.verifyCertiWhirPcsDiagnostic
      validVkDig64.toBytes otherClaims
      (whirHdrBytes ++ ByteArray.mk (Array.replicate 900 0))
      (some PureStarkVerifierKernel.v7Backend))
  -- 10e. Live P0-1 regression test: forged F9 04 (transparent) and F9 05 (ZK) CertiWHIR
  --      envelopes claiming an arbitrary forged `False` root MUST be rejected fail-closed
  --      (`rc = 1`, zero `ok:` on stdout) by default release `ix verify` (both direct and
  --      `--aggregate --root-only`) and `ix dev verify` without `--diagnostic-pcs-only`;
  --      `--diagnostic-pcs-only` must be refused (`rc = 2`) on release `ix verify` / `ix compress`;
  --      and release `ix compress` must fail closed (`rc = 1`) on Pure v7 roots by default.
  let ixExe ← IO.FS.realPath ".lake/build/bin/ix"
  let tempHome ← IO.FS.createTempDir
  try
    let scrubEnv : Array (String × Option String) :=
      (Ix.Cli.FormalAiur.verifyForbiddenEnvVars.map fun (k, _) => (k, none)).push
        ("HOME", some tempHome.toString)
    let storePut (bytes : ByteArray) : IO Address := do
      let a := Address.blake3 bytes
      let hex := toString a
      let p := tempHome / ".ix/store" / (hex.take 2).toString / ((hex.drop 2).take 2).toString /
        ((hex.drop 4).take 2).toString / (hex.drop 6).toString
      IO.FS.createDirAll p.parent.get!
      IO.FS.writeBinFile p bytes
      pure a
    let ctx ← IO.ofExcept Ix.ClaimContext.ofDefaultTable
    let forgedFalseClaim := Ix.Claim.checkEnv ctx (Address.blake3 "forged-False-claim-P0-1".toUTF8) none
    let forgedClaimDigestBytes := (Address.b2m16 (Ix.Claim.ser forgedFalseClaim)).hash
    let some forgedClaimDig64 := Ix.Crypto.Blake2b512.Digest64.ofBytesAt? forgedClaimDigestBytes 0
      | throw (IO.userError "formal-entry-pin: forgedClaimDig64 decode failed")
    let mkForgedWhir (zk : Bool) : IO Address := do
      let hdr : Ix.Cert.V7.WhirEnvelopeHeader := {
        zk
        preset := .v7J
        logN := 20
        queryPowBits := 28
        numCols := 20
        fixedOuterShape := true
        saltBytes := if zk then 64 else 0
        innerVkDigest64 := validVkDig64
        claimDigest64 := forgedClaimDig64
      }
      let hb ← IO.ofExcept (hdr.encode.mapError fun e => s!"forged whir hdr: {reprStr e}")
      let payload := hb ++ ByteArray.mk (Array.replicate (20 * 40 + 64) 0)
      storePut (Ixon.Proof.ser { claim := forgedFalseClaim, proof := payload })
    let forgedF904Addr ← mkForgedWhir false
    let forgedF905Addr ← mkForgedWhir true
    for (lbl, args) in #[
        ("default ix verify forged F9 04", #["verify", toString forgedF904Addr]),
        ("default ix verify forged F9 05", #["verify", toString forgedF905Addr]),
        ("default ix verify --aggregate --root-only forged F9 04",
          #["verify", "--aggregate", "--root-only", toString forgedF904Addr]),
        ("default ix verify --aggregate --root-only forged F9 05",
          #["verify", "--aggregate", "--root-only", toString forgedF905Addr]),
        ("ix dev verify without --diagnostic-pcs-only forged F9 05",
          #["dev", "verify", toString forgedF905Addr])
      ] do
      let out ← IO.Process.output { cmd := ixExe.toString, args, env := scrubEnv }
      unless out.exitCode == 1 do
        throw (IO.userError s!"formal-entry-pin: {lbl} expected exitCode=1, got {out.exitCode}\nstdout: {out.stdout}\nstderr: {out.stderr}")
      if mentions out.stdout "ok:" then
        throw (IO.userError s!"formal-entry-pin: {lbl} unexpectedly printed `ok:` on stdout:\n{out.stdout}")
      unless mentions out.stderr "PCS proximity" && mentions out.stderr "Hop-4" do
        throw (IO.userError s!"formal-entry-pin: {lbl} stderr missing honest PCS/Hop-4 message:\n{out.stderr}")
    -- Release `ix verify` and `ix compress` must reject `--diagnostic-pcs-only` at parse time (rc = 2).
    for (lbl, args) in #[
        ("release ix verify --diagnostic-pcs-only", #["verify", "--diagnostic-pcs-only", toString forgedF905Addr]),
        ("release ix compress --diagnostic-pcs-only", #["compress", "--diagnostic-pcs-only", toString forgedF905Addr])
      ] do
      let out ← IO.Process.output { cmd := ixExe.toString, args, env := scrubEnv }
      unless out.exitCode == 2 do
        throw (IO.userError s!"formal-entry-pin: {lbl} expected exitCode=2, got {out.exitCode}\nstdout: {out.stdout}\nstderr: {out.stderr}")
    -- Forged Option D2 v2 (`WhirEnvelopeHeaderV2`) `F9 04` and `F9 05` envelopes with
    -- synthetic bodies MUST also be rejected fail-closed (`rc = 1`, zero `ok:` on stdout)
    -- by live Pure-Lean `WhirVerAir` (`defaultBoundHop4Backend`, `isLinked = true`).
    let mkForgedWhirV2 (zk : Bool) (claim : Ix.Claim) : IO Address := do
      let hdr := Ix.Cert.Whir.WhirEnvelopeHeaderV2.mkProd zk .v7J .s1
        validVkDig64 forgedClaimDig64
      let hb ← IO.ofExcept (hdr.encode true |>.mapError fun e => s!"forged whir v2 hdr: {reprStr e}")
      let hdr4 := Ix.Cert.Whir.whirModeHeader4 zk
      let air := hdr4 ++ ByteArray.mk #[0x11, 0x22, 0x33, 0x44]
      let whir := hdr4 ++ ByteArray.mk (Array.replicate 64 0xAA)
      let inner ← IO.ofExcept (Ix.Cert.Whir.packHop4InnerEnvelope zk air whir |>.mapError fun e =>
        s!"forged whir v2 inner: {reprStr e}")
      storePut (Ixon.Proof.ser { claim, proof := hb ++ inner })
    -- Check only the wrapper kind here. Catalog membership still requires --ixc.
    IO.ofExcept (FormalAggregate.checkAggrClaimKind forgedFalseClaim)
    IO.ofExcept (FormalAggregate.checkAggrClaimKind (.catalog (Address.blake3 "members".toUTF8)))
    -- An ordinary Check clears default claim policy. Both WHIR modes must
    -- reject it as an aggregate before trying to open the missing key.
    let leaf := Ix.Claim.check ctx (Address.blake3 "leaf".toUTF8) none
    for zk in [false, true] do
      let addr ← mkForgedWhirV2 zk leaf
      let args := #["verify", "--aggregate", "--root-only", "--aggr-vk",
        (tempHome / "missing.vk").toString, toString addr]
      let out ← IO.Process.output { cmd := ixExe.toString, args, env := scrubEnv }
      unless out.exitCode == 1 && !mentions out.stdout "ok:" &&
          mentions (out.stdout ++ out.stderr) "aggregate must carry CheckEnv or Catalog" do
        throw (IO.userError s!"formal-entry-pin: wrong WHIR aggregate rejection (zk={zk}, rc={out.exitCode})\n{out.stdout}\n{out.stderr}")
    let forgedV2F904Addr ← mkForgedWhirV2 false forgedFalseClaim
    let forgedV2F905Addr ← mkForgedWhirV2 true forgedFalseClaim
    for (lbl, args) in #[
        ("default ix verify forged v2 F9 04", #["verify", toString forgedV2F904Addr]),
        ("default ix verify forged v2 F9 05", #["verify", toString forgedV2F905Addr]),
        ("default ix verify --aggregate --root-only forged v2 F9 04",
          #["verify", "--aggregate", "--root-only", toString forgedV2F904Addr]),
        ("default ix verify --aggregate --root-only forged v2 F9 05",
          #["verify", "--aggregate", "--root-only", toString forgedV2F905Addr])
      ] do
      let out ← IO.Process.output { cmd := ixExe.toString, args, env := scrubEnv }
      unless out.exitCode == 1 do
        throw (IO.userError s!"formal-entry-pin: {lbl} expected exitCode=1, got {out.exitCode}\nstdout: {out.stdout}\nstderr: {out.stderr}")
      if mentions out.stdout "ok:" then
        throw (IO.userError s!"formal-entry-pin: {lbl} unexpectedly printed `ok:` on stdout:\n{out.stdout}")
    -- Default release `ix compress` on a forged/dummy Pure v7 formal aggregate root must
    -- fail closed (`rc = 1`, zero proof address on stdout) during inner Pure v7 verification.
    let dummyV7RootAddr ← storePut (Ixon.Proof.ser {
      claim := forgedFalseClaim
      proof := "IXV7AG0\x00".toUTF8 ++ ByteArray.mk (Array.replicate 64 0)
    })
    let compOut ← IO.Process.output {
      cmd := ixExe.toString
      args := #["compress", toString dummyV7RootAddr]
      env := scrubEnv
    }
    unless compOut.exitCode == 1 && compOut.stdout.trimAscii.isEmpty do
      throw (IO.userError s!"formal-entry-pin: default ix compress on dummy v7 root expected fail-closed rc=1, got {compOut.exitCode}\nstdout: {compOut.stdout}\nstderr: {compOut.stderr}")
  finally
    IO.FS.removeDirAll tempHome

private def checkFrontendPinPolicyControls : IO Unit := do
  -- 9. Certified frontend pin policy parity (`CompiledPinTarget.requireUnfused` + `expectedRootName?`):
  --    must accept a valid unfused frontend pin and fail closed on `inline_fuse=true`,
  --    `const_fold=true`, `params_stream_entry=true`, `byte_list_elim=true`, mismatched `roots`,
  --    and missing `roots`.
  let feTarget := frontendPinTarget "frontend-ixon-lite"
    (some "IxCCAiur.Frontend.verifyElabIxonLitePure")
  let feAllowHex := compiledFrontendPinnedAllowlistBlake3Hex
  let feZeroHex := String.ofList (List.replicate 64 '0')
  let fePinJson (inlineFuse constFold streamEntry byteListElim : Bool)
      (rootsField : String) : String :=
    "{" ++
    "\"format\":\"ixcc-aiur-pin/1\"," ++
    rootsField ++
    s!"\"root_address\":\"{feZeroHex}\"," ++
    s!"\"program_blake3\":\"{feZeroHex}\"," ++
    s!"\"package_blake3\":\"{feZeroHex}\"," ++
    s!"\"vk_blake3\":\"{feZeroHex}\"," ++
    "\"entry\":\"IxVM::verify_claim\"," ++
    "\"entry_index\":0," ++
    "\"certified_build\":true," ++
    "\"certified_artifact\":true," ++
    "\"params_entry\":true," ++
    s!"\"const_fold\":{constFold}," ++
    s!"\"inline_fuse\":{inlineFuse}," ++
    "\"join_point_inline\":false," ++
    s!"\"params_stream_entry\":{streamEntry}," ++
    s!"\"byte_list_elim\":{byteListElim}," ++
    "\"fuel_erase_min\":36028797018963968," ++
    "\"row_cap\":1073741824," ++
    "\"inlined_fn_count\":4418," ++
    "\"max_expand_depth\":5," ++
    "\"bind_slope\":63," ++
    "\"bind_slack\":256," ++
    "\"ptr_slope\":1," ++
    "\"ptr_slack\":1," ++
    "\"rom_depth\":1073741824," ++
    "\"rom_depth_per_row\":1," ++
    "\"u32_d\":16," ++
    "\"static_hfuel_ok\":true," ++
    "\"certified_bindings_allowlist_count\":2," ++
    s!"\"certified_bindings_allowlist_blake3\":\"{feAllowHex}\"," ++
    "\"vectorized\":false," ++
    "\"vectorized_count\":0" ++
    "}"
  let goodRoots := "\"roots\":[\"IxCCAiur.Frontend.verifyElabIxonLitePure\"],"
  match parseCompiledIxvmPinJson "fe-ok.pin.json" (fePinJson false false false false goodRoots) false feTarget with
  | .ok p =>
    unless p.certifiedOk do
      throw (IO.userError "formal-entry-pin: valid unfused frontend pin did not get certifiedOk=true")
  | .error err =>
    throw (IO.userError s!"formal-entry-pin: valid unfused frontend pin rejected: {err}")
  for (lbl, txt, wantErr) in #[
      ("inline_fuse=true", fePinJson true false false false goodRoots, "inline_fuse=true"),
      ("const_fold=true", fePinJson false true false false goodRoots, "const_fold=true"),
      ("params_stream_entry=true", fePinJson false false true false goodRoots, "params_stream_entry=true"),
      ("byte_list_elim=true", fePinJson false false false true goodRoots, "byte_list_elim=true"),
      ("wrong roots", fePinJson false false false false "\"roots\":[\"IxCCAiur.Frontend.verifyParsePure\"],", "roots=[IxCCAiur.Frontend.verifyParsePure]"),
      ("missing roots", fePinJson false false false false "", "roots=none")
    ] do
    match parseCompiledIxvmPinJson s!"fe-{lbl}.pin.json" txt false feTarget with
    | .ok _ =>
      throw (IO.userError s!"formal-entry-pin: frontend pin ({lbl}) unexpectedly succeeded")
    | .error err =>
      unless mentions err wantErr do
        throw (IO.userError s!"formal-entry-pin: frontend pin ({lbl}): expected `{wantErr}`, got `{err}`")

set_option maxRecDepth 2048 in
def run : IO UInt32 := do
  try
    let pin ← FormalKeys.pinned FormalKeys.ixvmAProgram
    let some pinnedEntry := pin.entry
      | throw (IO.userError "formal-entry-pin: tools/formal-aiur.keys pins no ixvm-a entry index")

    -- 1. Direct `FormalKeys.checkEntry` checks.
    FormalKeys.checkEntry FormalKeys.ixvmAProgram pinnedEntry
    expectFail "checkEntry mismatched +1" "entry function index is not the pinned one"
      (FormalKeys.checkEntry FormalKeys.ixvmAProgram (pinnedEntry + 1))
    expectFail "checkEntry mismatched +7" "entry function index is not the pinned one"
      (FormalKeys.checkEntry FormalKeys.ixvmAProgram (pinnedEntry + 7))

    -- 2. Direct `checkPinnedIxvmIdentity` negative controls (entry index, channel, key).
    let dummyKey := "not-the-pinned-ixvm-key".toUTF8
    expectFail "identity mismatched entry index" "entry function index is not the pinned one"
      (checkPinnedIxvmIdentity dummyKey (pinnedEntry + 1) Aiur.functionChannel.n)
    expectFail "identity mismatched call namespace" "unexpected formal call namespace"
      (checkPinnedIxvmIdentity dummyKey pinnedEntry (Aiur.functionChannel.n + 1))
    expectFail "identity mismatched verifying key" "verifying key is not the pinned one"
      (checkPinnedIxvmIdentity dummyKey pinnedEntry Aiur.functionChannel.n)

    -- 3. End-to-end negative tests on BOTH direct `IXAIUR2` and `--binding-proof` paths of
    --    `FormalAiur.verifyWith`: mismatched entry index, wrong call channel, and wrong key
    --    must all fail closed (exit 1) BEFORE `verifyOne` (`verifyWrapper`) is ever called.
    let spec ← IO.ofExcept Ix.SpecDigest.specDigest
    let defaultTable ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
    let customTable := Address.blake3 "ix-54-custom-table".toUTF8
    let directClaim : Ix.Claim :=
      .check { spec, binding := defaultTable, axioms := none }
        (Address.blake3 "ix-54-direct-target".toUTF8) none
    let bindingClaim : Ix.Claim := .binding spec customTable
    let boundCheckClaim : Ix.Claim :=
      .check { spec, binding := customTable, axioms := none, bindingAssumed := true }
        (Address.blake3 "ix-54-bound-target".toUTF8) none

    let directWrapper : Ixon.Proof :=
      { claim := directClaim, proof := "IXV7VM0\x00ix-54-direct-negative-control".toUTF8 }
    let bindingWrapper : Ixon.Proof :=
      { claim := bindingClaim, proof := "IXV7VM0\x00ix-54-binding-negative-control".toUTF8 }
    let boundCheckWrapper : Ixon.Proof :=
      { claim := boundCheckClaim, proof := "IXV7VM0\x00ix-54-bound-check-negative-control".toUTF8 }

    let directAddr ← StoreIO.toIO (Store.write (Ixon.Proof.ser directWrapper))
    let boundCheckAddr ← StoreIO.toIO (Store.write (Ixon.Proof.ser boundCheckWrapper))
    let directStorePath ← StoreIO.toIO (Store.storePath directAddr)
    let boundCheckStorePath ← StoreIO.toIO (Store.storePath boundCheckAddr)

    try
      IO.FS.withTempDir fun dir => do
        let bindingFile := dir / "binding.ixon-proof"
        IO.FS.writeBinFile bindingFile (Ixon.Proof.ser bindingWrapper)

        let directParsed ← parseVerify [toString directAddr]
        let bindingParsed ← parseVerify ["--binding-proof", bindingFile.toString, toString boundCheckAddr]

        let cases : List (String × ByteArray × Nat × Nat) := [
          ("mismatched entry index (+1)", dummyKey, pinnedEntry + 1, Aiur.functionChannel.n),
          ("mismatched entry index (+42)", dummyKey, pinnedEntry + 42, Aiur.functionChannel.n),
          ("wrong call namespace", dummyKey, pinnedEntry, Aiur.functionChannel.n + 1),
          ("wrong verifying key", dummyKey, pinnedEntry, Aiur.functionChannel.n)]

        for (label, key, idx, chan) in cases do
          -- Direct IXAIUR2 path
          let directReached ← IO.mkRef false
          let rcDirect ← verifyWith directParsed
            (fun _ _ _ => throw (IO.userError "unexpected shrunk dispatch"))
            (fun _ => pure ((), key, idx, chan))
            (fun _ _ => do
              directReached.set true
              throw (IO.userError "verifyOne reached despite pin mismatch"))
          if ← directReached.get then
            throw (IO.userError s!"formal-entry-pin: direct path ({label}): verifyOne was invoked!")
          unless rcDirect == 1 do
            throw (IO.userError s!"formal-entry-pin: direct path ({label}): expected exit 1, got {rcDirect}")

          -- Binding-proof path
          let bindingReached ← IO.mkRef false
          let rcBinding ← verifyWith bindingParsed
            (fun _ _ _ => throw (IO.userError "unexpected shrunk dispatch"))
            (fun _ => pure ((), key, idx, chan))
            (fun _ _ => do
              bindingReached.set true
              throw (IO.userError "verifyOne reached despite pin mismatch"))
          if ← bindingReached.get then
            throw (IO.userError s!"formal-entry-pin: binding-proof path ({label}): verifyOne was invoked!")
          unless rcBinding == 1 do
            throw (IO.userError s!"formal-entry-pin: binding-proof path ({label}): expected exit 1, got {rcBinding}")
    finally
      if ← directStorePath.pathExists then IO.FS.removeFile directStorePath
      if ← boundCheckStorePath.pathExists then IO.FS.removeFile boundCheckStorePath

    -- 4. Pinned default-table `binding <digest>` (IxVM-A) and `binding-c <digest>` (IxVM-C)
    --    line support in `FormalKeys` and once-per-key verification in
    --    `FormalAiur.verifyPinnedDefaultBinding`.
    let samplePin := FormalKeys.render #[pin] ""
    unless (FormalKeys.parseBinding samplePin).toOption == some none do
      throw (IO.userError "formal-entry-pin: parseBinding without binding line did not return none")
    unless (FormalKeys.parseCompiledBinding samplePin).toOption == some none do
      throw (IO.userError "formal-entry-pin: parseCompiledBinding without binding-c line did not return none")
    let fakeBindDigest := Address.blake3 "formal-entry-pin-binding-proof".toUTF8
    let fakeCompiledBindDigest := Address.blake3 "formal-entry-pin-compiled-binding-proof".toUTF8
    let sampleWithPin := FormalKeys.render #[pin] "" (some (toString fakeBindDigest))
    unless (FormalKeys.parseBinding sampleWithPin).toOption == some (some fakeBindDigest) do
      throw (IO.userError "formal-entry-pin: parseBinding failed to extract valid binding pin")
    unless (FormalKeys.parseCompiledBinding sampleWithPin).toOption == some none do
      throw (IO.userError "formal-entry-pin: parseCompiledBinding collided with binding line")
    let sampleWithDual := FormalKeys.render #[pin] ""
      (some (toString fakeBindDigest)) none (some (toString fakeCompiledBindDigest))
    unless (FormalKeys.parseBinding sampleWithDual).toOption == some (some fakeBindDigest) &&
        (FormalKeys.parseCompiledBinding sampleWithDual).toOption == some (some fakeCompiledBindDigest) do
      throw (IO.userError "formal-entry-pin: dual binding + binding-c pins did not parse independently")
    if (FormalKeys.parse (samplePin ++ "binding not-hex\n")).isOk then
      throw (IO.userError "formal-entry-pin: FormalKeys.parse accepted malformed binding line")
    if (FormalKeys.parse (sampleWithPin ++ s!"binding {fakeBindDigest}\n")).isOk then
      throw (IO.userError "formal-entry-pin: FormalKeys.parse accepted duplicate binding lines")
    if (FormalKeys.parse (samplePin ++ "binding-c not-hex\n")).isOk then
      throw (IO.userError "formal-entry-pin: FormalKeys.parse accepted malformed binding-c line")
    if (FormalKeys.parse (sampleWithDual ++ s!"binding-c {fakeCompiledBindDigest}\n")).isOk then
      throw (IO.userError "formal-entry-pin: FormalKeys.parse accepted duplicate binding-c lines")

    IO.FS.withTempDir fun dir => do
      let defaultBindingWrapper : Ixon.Proof :=
        { claim := .binding spec defaultTable, proof := "IXV7VM0\x00default-binding-test".toUTF8 }
      let defaultBindingBytes := Ixon.Proof.ser defaultBindingWrapper
      let defaultBindingDigest := Address.blake3 defaultBindingBytes
      let defaultBindingPath := dir / "default-binding.ixon-proof"
      IO.FS.writeBinFile defaultBindingPath defaultBindingBytes

      let verifyCalls ← IO.mkRef 0
      pinnedBindingCheckedRef.set #[]
      let keyA := "ixvm-vk-A".toUTF8
      let keyB := "ixvm-vk-B".toUTF8
      -- First call for keyA verifies the pinned binding proof once.
      let r1 ← verifyPinnedDefaultBinding keyA ()
        (fun _ _ => verifyCalls.modify (· + 1)) (some defaultBindingDigest)
        (some defaultBindingPath.toString)
      unless r1 == some defaultTable && (← verifyCalls.get) == 1 do
        throw (IO.userError "formal-entry-pin: pinned binding proof did not verify once on first call")
      -- Second call for the SAME keyA reuses the once-per-key check without re-verifying.
      let r2 ← verifyPinnedDefaultBinding keyA ()
        (fun _ _ => verifyCalls.modify (· + 1)) (some defaultBindingDigest)
        (some defaultBindingPath.toString)
      unless r2 == some defaultTable && (← verifyCalls.get) == 1 do
        throw (IO.userError "formal-entry-pin: pinned binding proof re-verified for same key")
      -- A DIFFERENT IxVM keyB MUST verify again!
      let r3 ← verifyPinnedDefaultBinding keyB ()
        (fun _ _ => verifyCalls.modify (· + 1)) (some defaultBindingDigest)
        (some defaultBindingPath.toString)
      unless r3 == some defaultTable && (← verifyCalls.get) == 2 do
        throw (IO.userError "formal-entry-pin: pinned binding proof was not re-verified for new key")
      -- Negative controls: digest mismatch, wrong claim, and verifier failure all fail closed!
      let keyC := "ixvm-vk-C".toUTF8
      expectFail "pinned binding digest mismatch" "digest mismatch"
        (discard <| verifyPinnedDefaultBinding keyC () (fun _ _ => pure ())
          (some fakeBindDigest) (some defaultBindingPath.toString))
      let wrongClaimBytes := Ixon.Proof.ser
        { claim := .binding spec customTable, proof := "IXV7VM0\x00wrong-table".toUTF8 }
      let wrongClaimPath := dir / "wrong-claim.ixon-proof"
      IO.FS.writeBinFile wrongClaimPath wrongClaimBytes
      expectFail "pinned binding wrong table claim" "expected"
        (discard <| verifyPinnedDefaultBinding keyC () (fun _ _ => pure ())
          (some (Address.blake3 wrongClaimBytes)) (some wrongClaimPath.toString))
      expectFail "pinned binding verifier rejects proof" "simulated proof reject"
        (discard <| verifyPinnedDefaultBinding keyC ()
          (fun _ _ => throw (IO.userError "simulated proof reject"))
          (some defaultBindingDigest) (some defaultBindingPath.toString))
      pinnedBindingCheckedRef.set #[]

    -- 5. Compiled-IxVM fail-closed security controls:
    --    Build a minimal v2 IXAIURP\0 package in pure Lean via Aiur.Ixon to test
    --    `checkCompiledIxvmPinBytes` (program_blake3 + ABI), clock-bound pin rules,
    --    proof-side shard row sum `row_cap`, and fail-closed `FormalKeys`/`FormalAiur`.
    let buildSyntheticCompiledPkg (entryName : String) (numInputs : Nat)
        (hintChannels : List String) (withTrace : Bool := false) : ByteArray :=
      let putTyField : Aiur.Ixon.PutM Unit := Aiur.Ixon.u8 0
      let putTyUnit : Aiur.Ixon.PutM Unit := do Aiur.Ixon.u8 1; Aiur.Ixon.nat 0
      let putIoField : Aiur.Ixon.PutM Unit := Aiur.Ixon.u8 0
      match Aiur.Ixon.run (do
        Aiur.Ixon.raw Ix.AiurArtifact.packageMagic
        Aiur.Ixon.nat 2 -- format version 2
        Aiur.Ixon.nat 2 -- bytecode version 2
        Aiur.Ixon.nat 0xffffffff00000001 -- Goldilocks modulus
        -- 1 function
        Aiur.Ixon.nat 1
        Aiur.Ixon.str entryName
        Aiur.Ixon.nat numInputs
        for _ in [0:numInputs] do putTyField
        putTyUnit
        Aiur.Ixon.nat 24 -- registers
        -- instructions: one hint per channel + ret []
        Aiur.Ixon.nat (hintChannels.length + 1)
        for ch in hintChannels do
          Aiur.Ixon.u8 10
          Aiur.Ixon.str ch
          putTyField
          putTyField
          Aiur.Ixon.nats [0]
          Aiur.Ixon.nats [16]
        Aiur.Ixon.u8 12
        Aiur.Ixon.nats []
        -- enums, row pool, tables, maps (all empty)
        Aiur.Ixon.nat 0
        Aiur.Ixon.nat 0
        Aiur.Ixon.nat 0
        Aiur.Ixon.nat 0
        -- 1 entry
        Aiur.Ixon.nat 1
        Aiur.Ixon.str entryName
        Aiur.Ixon.nat 0 -- fnIdx = 0
        Aiur.Ixon.nat numInputs
        for _ in [0:numInputs] do putIoField
        Aiur.Ixon.u8 0 -- output = none (unit)
        -- trace option
        if withTrace then
          Aiur.Ixon.u8 1
          Aiur.Ixon.raw "dummy-trace".toUTF8
        else
          Aiur.Ixon.u8 0
      ) with
      | .ok bs => bs
      | .error _ => ByteArray.empty

    let all5Params : List String := [
      "ixvm.params.claim_len",
      "ixvm.params.count",
      "ixvm.params.key",
      "ixvm.params.span",
      "ixvm.params.tagkey"
    ]
    let goodProgOnly := buildSyntheticCompiledPkg "IxVM::verify_claim" 16 all5Params false
    let goodPkg := buildSyntheticCompiledPkg "IxVM::verify_claim" 16 all5Params true
    let goodProgDigest := AddressV05.blake3 goodProgOnly
    let goodPkgDigest := AddressV05.blake3 goodPkg
    let attackerVk := "attacker-vk-bytes".toUTF8
    let attackerVkDigest := FormalKeys.keyDigest attackerVk

    let basePinPairs : List (String × Lean.Json) := [
      ("format", Lean.toJson compiledIxvmPinFormat),
      ("entry", Lean.toJson "IxVM::verify_claim"),
      ("package_blake3", Lean.toJson (toString goodPkgDigest)),
      ("package_bytes", Lean.toJson goodPkg.size),
      ("program_blake3", Lean.toJson (toString goodProgDigest)),
      ("program_bytes", Lean.toJson goodProgOnly.size),
      ("vk_blake3", Lean.toJson attackerVkDigest),
      ("entry_index", Lean.toJson (0 : Nat)),
      ("certified_build", Lean.toJson true),
      ("certified_artifact", Lean.toJson true),
      ("params_entry", Lean.toJson true),
      ("const_fold", Lean.toJson false),
      ("inline_fuse", Lean.toJson false),
      ("fuel_erase_min", Lean.toJson compiledIxvmMinFuelErase),
      ("row_cap", Lean.toJson (2 ^ 30 : Nat)),
      ("static_hfuel_ok", Lean.toJson true),
      ("inlined_fn_count", Lean.toJson (3394 : Nat)),
      ("max_expand_depth", Lean.toJson (5 : Nat)),
      ("bind_slope", Lean.toJson (63 : Nat)),
      ("bind_slack", Lean.toJson (256 : Nat)),
      ("ptr_slope", Lean.toJson (0 : Nat)),
      ("ptr_slack", Lean.toJson (0 : Nat)),
      ("rom_depth", Lean.toJson (0 : Nat)),
      ("u32_d", Lean.toJson (0 : Nat)),
      ("root_address", Lean.toJson compiledIxvmPinnedRootAddressHex),
      ("certified_bindings_allowlist_count", Lean.toJson compiledIxvmCanonicalAllowlistCount),
      ("certified_bindings_allowlist_blake3", Lean.toJson compiledIxvmPinnedAllowlistBlake3Hex),
      ("vectorized", Lean.toJson false),
      ("vectorized_count", Lean.toJson (0 : Nat))
    ]
    let mkPinJson (pairs : List (String × Lean.Json)) : String :=
      let merged := pairs.foldl (fun acc (k, v) =>
        (acc.filter (·.1 != k)) ++ [(k, v)]) basePinPairs
      (Lean.Json.mkObj merged).compress
    let mkPinJsonWithout (dropKey : String) : String :=
      (Lean.Json.mkObj (basePinPairs.filter (·.1 != dropKey))).compress

    let validPinStr := mkPinJson []
    -- Positive: valid certified package + pin passes `checkCompiledIxvmPinBytes`.
    match checkCompiledIxvmPinBytes "good.pin.json" validPinStr goodPkg false with
    | .ok p =>
      unless p.certifiedOk && p.rowCap? == some (2 ^ 30) && p.staticHfuelOk &&
          p.rootAddress?.map toString == some compiledIxvmPinnedRootAddressHex &&
          p.certifiedBindingsAllowlistCount? == some compiledIxvmCanonicalAllowlistCount &&
          p.certifiedBindingsAllowlistBlake3?.map toString == some compiledIxvmPinnedAllowlistBlake3Hex do
        throw (IO.userError "formal-entry-pin: valid compiled IxVM pin did not record clock-bound and Finding 47 fields")
    | .error e => throw (IO.userError s!"formal-entry-pin: valid compiled IxVM pin failed: {e}")

    -- Negative controls on `parseCompiledIxvmPinJson` / `checkCompiledIxvmPinBytes`:
    let expectPinErr (label needle : String) (pinStr : String) (pkg : ByteArray := goodPkg) : IO Unit := do
      match checkCompiledIxvmPinBytes label pinStr pkg false with
      | .ok _ => throw (IO.userError s!"formal-entry-pin: {label}: unexpectedly accepted")
      | .error e =>
        unless mentions e needle do
          throw (IO.userError s!"formal-entry-pin: {label}: expected `{needle}`, got `{e}`")

    expectPinErr "missing row_cap" "row_cap=none" (mkPinJson [("row_cap", .null)])
    expectPinErr "row_cap=0" "out of certified Goldilocks range" (mkPinJson [("row_cap", Lean.toJson (0 : Nat))])
    expectPinErr "row_cap > 2^39" "out of certified Goldilocks range" (mkPinJson [("row_cap", Lean.toJson (2 ^ 39 + 1 : Nat))])
    expectPinErr "static_hfuel_ok=false" "static_hfuel_ok" (mkPinJson [("static_hfuel_ok", Lean.toJson false)])
    expectPinErr "missing static_hfuel_ok" "static_hfuel_ok" (mkPinJson [("static_hfuel_ok", .null)])
    expectPinErr "spoofed static_hfuel_ok=true at row_cap=2^39" "parametric clock bound failed"
      (mkPinJson [("row_cap", Lean.toJson (2 ^ 39 : Nat))])
    expectPinErr "omitted vectorized" "vectorized=none" (mkPinJson [("vectorized", .null)])
    expectPinErr "omitted vectorized_count" "vectorized_count=none" (mkPinJson [("vectorized_count", .null)])
    expectPinErr "inlined_fn_count=0" "inlined_fn_count=0" (mkPinJson [("inlined_fn_count", Lean.toJson (0 : Nat))])
    -- Parity with Rust `crates/ixvm/src/pin.rs`: omitting (or nulling) ANY of the 6
    -- clock-bound fields must fail closed in certified mode and clear `certifiedOk`
    -- & `staticHfuelAt2_39Ok` under `--allow-uncertified-ixvm`.
    for clockField in #["bind_slope", "bind_slack", "ptr_slope", "ptr_slack", "rom_depth", "u32_d"] do
      let omittedPin := mkPinJsonWithout clockField
      let nulledPin := mkPinJson [(clockField, .null)]
      expectPinErr s!"omitted {clockField}" s!"{clockField}=none (required for certified clock bound)" omittedPin
      expectPinErr s!"null {clockField}" s!"{clockField}=none (required for certified clock bound)" nulledPin
      match parseCompiledIxvmPinJson s!"omitted-{clockField}.pin.json" omittedPin true with
      | .ok p =>
        if p.certifiedOk || p.staticHfuelAt2_39Ok then
          throw (IO.userError s!"formal-entry-pin: omitted {clockField} under allowUncertified must set certifiedOk=false and staticHfuelAt2_39Ok=false")
      | .error e =>
        throw (IO.userError s!"formal-entry-pin: omitted {clockField} under allowUncertified unexpectedly threw: {e}")
    expectPinErr "aggregation_pair_shape" "aggregation_pair_shape" (mkPinJson [("aggregation_pair_shape", Lean.toJson (1 : Nat))])
    expectPinErr "bignat_proof_fragment" "bignat_proof_fragment" (mkPinJson [("bignat_proof_fragment", Lean.toJson true)])

    -- Wave 18 Finding 47: `root_address`, `certified_bindings_allowlist_count`, and
    -- `certified_bindings_allowlist_blake3` MUST be parsed unconditionally (malformed throws
    -- even with allowUncertified = true) and enforced under certified policy (omitted, null, or
    -- tampered rejected under certified policy and clears `certifiedOk` under allowUncertified).
    let tamperedHex := String.ofList (List.replicate 64 'e')
    for (label, pinStr, needle) in #[
        ("omitted root_address", mkPinJsonWithout "root_address", "root_address=none"),
        ("null root_address", mkPinJson [("root_address", .null)], "root_address=none"),
        ("tampered root_address", mkPinJson [("root_address", Lean.toJson tamperedHex)], "root_address="),
        ("omitted certified_bindings_allowlist_count", mkPinJsonWithout "certified_bindings_allowlist_count", "certified_bindings_allowlist_count=none"),
        ("null certified_bindings_allowlist_count", mkPinJson [("certified_bindings_allowlist_count", .null)], "certified_bindings_allowlist_count=none"),
        ("tampered certified_bindings_allowlist_count=21", mkPinJson [("certified_bindings_allowlist_count", Lean.toJson (21 : Nat))], "certified_bindings_allowlist_count=21"),
        ("tampered certified_bindings_allowlist_count=23", mkPinJson [("certified_bindings_allowlist_count", Lean.toJson (23 : Nat))], "certified_bindings_allowlist_count=23"),
        ("tampered certified_bindings_allowlist_count=22", mkPinJson [("certified_bindings_allowlist_count", Lean.toJson (22 : Nat))], "certified_bindings_allowlist_count=22"),
        ("tampered certified_bindings_allowlist_count=30", mkPinJson [("certified_bindings_allowlist_count", Lean.toJson (30 : Nat))], "certified_bindings_allowlist_count=30"),
        ("tampered certified_bindings_allowlist_count=32", mkPinJson [("certified_bindings_allowlist_count", Lean.toJson (32 : Nat))], "certified_bindings_allowlist_count=32"),
        ("omitted certified_bindings_allowlist_blake3", mkPinJsonWithout "certified_bindings_allowlist_blake3", "certified_bindings_allowlist_blake3=none"),
        ("null certified_bindings_allowlist_blake3", mkPinJson [("certified_bindings_allowlist_blake3", .null)], "certified_bindings_allowlist_blake3=none"),
        ("tampered certified_bindings_allowlist_blake3", mkPinJson [("certified_bindings_allowlist_blake3", Lean.toJson tamperedHex)], "certified_bindings_allowlist_blake3=")
      ] do
      expectPinErr label needle pinStr
      match parseCompiledIxvmPinJson s!"{label}.pin.json" pinStr true with
      | .ok p =>
        if p.certifiedOk then
          throw (IO.userError s!"formal-entry-pin: {label} under allowUncertified must set certifiedOk=false")
      | .error e =>
        throw (IO.userError s!"formal-entry-pin: {label} under allowUncertified unexpectedly threw: {e}")

    for (label, pinStr, needle) in #[
        ("malformed root_address short hex", mkPinJson [("root_address", Lean.toJson "deadbeef")], "invalid 64/128-hex digest in 'root_address'"),
        ("malformed root_address wrong type", mkPinJson [("root_address", Lean.toJson (42 : Nat))], "invalid digest field 'root_address'"),
        ("malformed allowlist_count string", mkPinJson [("certified_bindings_allowlist_count", Lean.toJson "22")], "invalid natural number field 'certified_bindings_allowlist_count'"),
        ("malformed allowlist_count bool", mkPinJson [("certified_bindings_allowlist_count", Lean.toJson true)], "invalid natural number field 'certified_bindings_allowlist_count'"),
        ("malformed allowlist_blake3 short hex", mkPinJson [("certified_bindings_allowlist_blake3", Lean.toJson "not-hex")], "invalid 64/128-hex digest in 'certified_bindings_allowlist_blake3'"),
        ("malformed allowlist_blake3 wrong type", mkPinJson [("certified_bindings_allowlist_blake3", Lean.toJson (7 : Nat))], "invalid digest field 'certified_bindings_allowlist_blake3'")
      ] do
      expectPinErr label needle pinStr
      match parseCompiledIxvmPinJson s!"{label}.pin.json" pinStr true with
      | .ok _ =>
        throw (IO.userError s!"formal-entry-pin: {label} unexpectedly succeeded under allowUncertified=true")
      | .error e =>
        unless mentions e needle do
          throw (IO.userError s!"formal-entry-pin: {label} under allowUncertified: expected `{needle}`, got `{e}`")

    -- groupedCallDepth + 1 > 2^56 (`natLimit`) must be REJECTED
    -- even when `checkStaticHfuelParametric` passes (e.g. `fuel_erase_min = 2^63`).
    let depthOverflowPin := mkPinJson [
      ("row_cap", Lean.toJson (2 ^ 39 : Nat)),
      ("inlined_fn_count", Lean.toJson (16384 : Nat)),
      ("max_expand_depth", Lean.toJson (8 : Nat)),
      ("bind_slope", Lean.toJson (63 : Nat)),
      ("bind_slack", Lean.toJson (256 : Nat)),
      ("ptr_slope", Lean.toJson (0 : Nat)),
      ("ptr_slack", Lean.toJson (0 : Nat)),
      ("rom_depth", Lean.toJson (0 : Nat)),
      ("u32_d", Lean.toJson (0 : Nat)),
      ("fuel_erase_min", Lean.toJson (2 ^ 63 : Nat))
    ]
    unless checkStaticHfuelParametric false (2 ^ 39) (2 ^ 63) 16384 8 63 256 0 0 0 0 do
      throw (IO.userError "formal-entry-pin: depth-overflow counterexample unexpectedly failed checkStaticHfuelParametric")
    if checkGroupedCallDepthCap false (2 ^ 39) 16384 8 0 then
      throw (IO.userError "formal-entry-pin: depth-overflow counterexample unexpectedly passed checkGroupedCallDepthCap")
    -- Certified pin parity: const_fold=true (+1024 slack) and inline_fuse=true
    -- (u32_d >= 16 and 8*d + 15*u32_d + 22 + 1 <= 2^56) are admitted, while omitted/null
    -- const_fold or inline_fuse or inline_fuse=true with u32_d < 16 fail closed.
    let constFoldPin := mkPinJson [
      ("const_fold", Lean.toJson true),
      ("inline_fuse", Lean.toJson false),
      ("u32_d", Lean.toJson (16 : Nat))
    ]
    match checkCompiledIxvmPinBytes "const-fold-true.pin.json" constFoldPin goodPkg false with
    | .ok p =>
      unless p.certifiedOk do
        throw (IO.userError "formal-entry-pin: const_fold=true pin unexpectedly failed certifiedOk")
    | .error e =>
      throw (IO.userError s!"formal-entry-pin: const_fold=true pin failed: {e}")
    let inlineFusePin := mkPinJson [
      ("const_fold", Lean.toJson true),
      ("inline_fuse", Lean.toJson true),
      ("inlined_fn_count", Lean.toJson (1 : Nat)),
      ("max_expand_depth", Lean.toJson (5 : Nat)),
      ("row_cap", Lean.toJson (137438953472 : Nat)),
      ("fuel_erase_min", Lean.toJson (2305843009213693952 : Nat)),
      ("u32_d", Lean.toJson (16 : Nat))
    ]
    match checkCompiledIxvmPinBytes "inline-fuse-true.pin.json" inlineFusePin goodPkg false with
    | .ok p =>
      unless p.certifiedOk && p.staticHfuelAt2_39Ok do
        throw (IO.userError "formal-entry-pin: const_fold=true inline_fuse=true pin failed certifiedOk/staticHfuelAt2_39Ok")
    | .error e =>
      throw (IO.userError s!"formal-entry-pin: const_fold=true inline_fuse=true pin failed: {e}")
    -- Certified Stage A stream-entry pin (`params_stream_entry=true` + `byte_list_elim=true`
    -- + `inline_fuse=true`) is accepted; legacy `params_stream_entry=true` alone and
    -- mismatched `byte_list_elim=true` fail closed.
    let stageAPin := mkPinJson [
      ("const_fold", Lean.toJson true),
      ("inline_fuse", Lean.toJson true),
      ("params_stream_entry", Lean.toJson true),
      ("byte_list_elim", Lean.toJson true),
      ("inlined_fn_count", Lean.toJson (1 : Nat)),
      ("max_expand_depth", Lean.toJson (5 : Nat)),
      ("row_cap", Lean.toJson (137438953472 : Nat)),
      ("fuel_erase_min", Lean.toJson (2305843009213693952 : Nat)),
      ("u32_d", Lean.toJson (16 : Nat))
    ]
    match checkCompiledIxvmPinBytes "stage-a-stream.pin.json" stageAPin goodPkg false with
    | .ok p =>
      unless p.certifiedOk && p.staticHfuelAt2_39Ok do
        throw (IO.userError "formal-entry-pin: Stage-A stream-entry pin failed certifiedOk/staticHfuelAt2_39Ok")
    | .error e =>
      throw (IO.userError s!"formal-entry-pin: Stage-A stream-entry pin failed: {e}")
    expectPinErr "legacy params_stream_entry=true without byte_list_elim"
      "params_stream_entry=true requires byte_list_elim=true"
      (mkPinJson [
        ("const_fold", Lean.toJson true),
        ("inline_fuse", Lean.toJson true),
        ("params_stream_entry", Lean.toJson true),
        ("inlined_fn_count", Lean.toJson (1 : Nat)),
        ("max_expand_depth", Lean.toJson (5 : Nat)),
        ("row_cap", Lean.toJson (137438953472 : Nat)),
        ("fuel_erase_min", Lean.toJson (2305843009213693952 : Nat)),
        ("u32_d", Lean.toJson (16 : Nat))
      ])
    expectPinErr "byte_list_elim=true without params_stream_entry"
      "byte_list_elim=true requires params_stream_entry=true"
      (mkPinJson [
        ("const_fold", Lean.toJson true),
        ("inline_fuse", Lean.toJson true),
        ("byte_list_elim", Lean.toJson true),
        ("inlined_fn_count", Lean.toJson (1 : Nat)),
        ("max_expand_depth", Lean.toJson (5 : Nat)),
        ("row_cap", Lean.toJson (137438953472 : Nat)),
        ("fuel_erase_min", Lean.toJson (2305843009213693952 : Nat)),
        ("u32_d", Lean.toJson (16 : Nat))
      ])
    expectPinErr "byte_list_elim=true without inline_fuse"
      "byte_list_elim=true requires inline_fuse=true"
      (mkPinJson [
        ("const_fold", Lean.toJson false),
        ("inline_fuse", Lean.toJson false),
        ("params_stream_entry", Lean.toJson true),
        ("byte_list_elim", Lean.toJson true)
      ])
    -- inline_fuse=true requires u32_d >= 16 (`compiledIxvmU32SpecDepth`).
    if checkGroupedCallDepthCap true (2 ^ 10) 1 5 0 then
      throw (IO.userError "formal-entry-pin: inline_fuse=true with u32_d=0 unexpectedly passed checkGroupedCallDepthCap")
    if checkGroupedCallDepthCap true (2 ^ 10) 1 5 15 then
      throw (IO.userError "formal-entry-pin: inline_fuse=true with u32_d=15 unexpectedly passed checkGroupedCallDepthCap")
    let inlineFuseLowU32Pin := mkPinJson [
      ("const_fold", Lean.toJson true),
      ("inline_fuse", Lean.toJson true),
      ("inlined_fn_count", Lean.toJson (1 : Nat)),
      ("max_expand_depth", Lean.toJson (5 : Nat)),
      ("row_cap", Lean.toJson (137438953472 : Nat)),
      ("fuel_erase_min", Lean.toJson (2305843009213693952 : Nat)),
      ("u32_d", Lean.toJson (15 : Nat))
    ]
    expectPinErr "inline_fuse=true with u32_d=15" "required >= 16 when inline_fuse=true" inlineFuseLowU32Pin
    match parseCompiledIxvmPinJson "inline-fuse-low-u32.pin.json" inlineFuseLowU32Pin true with
    | .ok p =>
      if p.certifiedOk || p.staticHfuelAt2_39Ok then
        throw (IO.userError "formal-entry-pin: inline_fuse=true with u32_d=15 must set certifiedOk=false and staticHfuelAt2_39Ok=false")
    | .error e =>
      throw (IO.userError s!"formal-entry-pin: inline_fuse=true with u32_d=15 under allowUncertified threw: {e}")
    -- inline_fuse=true amplifies call depth by 8x + 15*u32_d + 22, so a depth passing
    -- inline_fuse=false (d + 1 <= 2^56) can fail inline_fuse=true (8*d + 15*u32_d + 23 > 2^56)!
    let inlineFuseDepthRowCap : Nat := 2 ^ 38
    unless checkGroupedCallDepthCap false inlineFuseDepthRowCap 16384 6 16 do
      throw (IO.userError "formal-entry-pin: inline_fuse=false control unexpectedly failed checkGroupedCallDepthCap")
    if checkGroupedCallDepthCap true inlineFuseDepthRowCap 16384 6 16 then
      throw (IO.userError "formal-entry-pin: inline_fuse=true 8x depth amplification unexpectedly passed checkGroupedCallDepthCap")
    expectPinErr "missing const_fold" "const_fold=none" (mkPinJsonWithout "const_fold")
    expectPinErr "missing inline_fuse" "inline_fuse=none" (mkPinJsonWithout "inline_fuse")
    -- Embedded `tools/ixvm-c.pin.json` must parse cleanly as a valid certified pin.
    match parseCompiledIxvmPinJson "tools/ixvm-c.pin.json" FormalKeys.compiledIxvmPinText false with
    | .ok ep =>
      unless ep.certifiedOk && ep.staticHfuelAt2_39Ok do
        throw (IO.userError "formal-entry-pin: embedded tools/ixvm-c.pin.json failed certifiedOk/staticHfuelAt2_39Ok")
    | .error e =>
      throw (IO.userError s!"formal-entry-pin: embedded tools/ixvm-c.pin.json failed parse: {e}")
    -- `constFold = true` adds +1024 slack to `checkStaticHfuelParametric`.
    -- For inlineFuse=false, rowCap=2^10, inlinedFnCount=1, maxExpandDepth=1, bindSlope=63, bindSlack=256:
    -- slope = (63 + 1) * 1 * (1 + 1) = 128; baseSlack = (63 + 1) * 1 + 256 = 320.
    let baseFuel := (2 ^ 10) * 128 + 320
    unless checkStaticHfuelParametric false (2 ^ 10) baseFuel 1 1 63 256 0 0 0 0 false do
      throw (IO.userError "formal-entry-pin: constFold=false exact baseFuel unexpectedly failed")
    unless checkStaticHfuelParametric false (2 ^ 10) (baseFuel + 1024) 1 1 63 256 0 0 0 0 true do
      throw (IO.userError "formal-entry-pin: constFold=true exact baseFuel+1024 unexpectedly failed")
    if checkStaticHfuelParametric false (2 ^ 10) (baseFuel + 1023) 1 1 63 256 0 0 0 0 true then
      throw (IO.userError "formal-entry-pin: constFold=true baseFuel+1023 unexpectedly passed")
    expectPinErr "groupedCallDepth > 2^56 at row_cap=2^39" "grouped_call_depth" depthOverflowPin
    match parseCompiledIxvmPinJson "depth-overflow.pin.json" depthOverflowPin true with
    | .ok p =>
      if p.certifiedOk || p.staticHfuelAt2_39Ok then
        throw (IO.userError "formal-entry-pin: depth overflow must set certifiedOk=false and staticHfuelAt2_39Ok=false")
    | .error e =>
      throw (IO.userError s!"formal-entry-pin: depth overflow under allowUncertified threw: {e}")

    -- Depth overflow at row_cap = 2^30 (depth < 2^56 at 2^30, but > 2^56 when lifted to 2^39):
    -- passes direct pin validation at 2^30, yet staticHfuelAt2_39Ok MUST be false!
    let depthOverflowAt239Pin := mkPinJson [
      ("row_cap", Lean.toJson (2 ^ 30 : Nat)),
      ("inlined_fn_count", Lean.toJson (16384 : Nat)),
      ("max_expand_depth", Lean.toJson (8 : Nat)),
      ("bind_slope", Lean.toJson (63 : Nat)),
      ("bind_slack", Lean.toJson (256 : Nat)),
      ("ptr_slope", Lean.toJson (0 : Nat)),
      ("ptr_slack", Lean.toJson (0 : Nat)),
      ("rom_depth", Lean.toJson (0 : Nat)),
      ("u32_d", Lean.toJson (0 : Nat)),
      ("fuel_erase_min", Lean.toJson (2 ^ 63 : Nat))
    ]
    match checkCompiledIxvmPinBytes "depth-2p30-overflow-at-2p39.pin.json" depthOverflowAt239Pin goodPkg false with
    | .ok p =>
      if p.staticHfuelAt2_39Ok then
        throw (IO.userError "formal-entry-pin: depth overflow at 2^39 unexpectedly set staticHfuelAt2_39Ok=true")
      expectFail "aggregator rejects 2^39 depth overflow" "MultiStark::ix_aggr's 2^39 child row limit"
        (discard <| FormalAggregate.checkAggregatorRowCapHfuel { p with pinAuthenticated := true } false)
    | .error e =>
      throw (IO.userError s!"formal-entry-pin: depth-2p30 valid pin failed: {e}")

    -- Scaled rom_depth: `ptr_slope > 0` with `row_cap = 2^30` and `rom_depth` passing at 2^30
    -- (and passing unscaled at 2^39) MUST fail `staticHfuelAt2_39Ok` when scaled 512x to 2^39!
    let romDepthAt230 : Nat := (2 ^ 30) * 100000
    let scaledRomFailPin := mkPinJson [
      ("row_cap", Lean.toJson (2 ^ 30 : Nat)),
      ("inlined_fn_count", Lean.toJson (100 : Nat)),
      ("max_expand_depth", Lean.toJson (5 : Nat)),
      ("bind_slope", Lean.toJson (63 : Nat)),
      ("bind_slack", Lean.toJson (256 : Nat)),
      ("ptr_slope", Lean.toJson (50 : Nat)),
      ("ptr_slack", Lean.toJson (0 : Nat)),
      ("rom_depth", Lean.toJson romDepthAt230),
      ("u32_d", Lean.toJson (0 : Nat)),
      ("fuel_erase_min", Lean.toJson (2 ^ 61 : Nat))
    ]
    unless checkStaticHfuelParametric false (2 ^ 39) (2 ^ 61) 100 5 63 256 50 0 romDepthAt230 0 do
      throw (IO.userError "formal-entry-pin: unscaled rom_depth control unexpectedly failed")
    match checkCompiledIxvmPinBytes "scaled-rom-fail.pin.json" scaledRomFailPin goodPkg false with
    | .ok p =>
      if p.staticHfuelAt2_39Ok then
        throw (IO.userError "formal-entry-pin: unscaled rom_depth bypass unexpectedly set staticHfuelAt2_39Ok=true")
      expectFail "aggregator rejects scaled rom_depth failure at 2^39" "MultiStark::ix_aggr's 2^39 child row limit"
        (discard <| FormalAggregate.checkAggregatorRowCapHfuel { p with pinAuthenticated := true } false)
    | .error e =>
      throw (IO.userError s!"formal-entry-pin: scaled rom_depth pin at row_cap=2^30 unexpectedly failed: {e}")

    -- Positive control for scaled rom_depth: raising `fuel_erase_min` to `2^62` satisfies scaled `50 * 2^39 * 100000`,
    -- and optional consistent `rom_depth_per_row = 100000` is accepted while inconsistent `rom_depth_per_row = 1` is refused!
    let scaledRomOkPin := mkPinJson [
      ("row_cap", Lean.toJson (2 ^ 30 : Nat)),
      ("inlined_fn_count", Lean.toJson (100 : Nat)),
      ("max_expand_depth", Lean.toJson (5 : Nat)),
      ("bind_slope", Lean.toJson (63 : Nat)),
      ("bind_slack", Lean.toJson (256 : Nat)),
      ("ptr_slope", Lean.toJson (50 : Nat)),
      ("ptr_slack", Lean.toJson (0 : Nat)),
      ("rom_depth", Lean.toJson romDepthAt230),
      ("rom_depth_per_row", Lean.toJson (100000 : Nat)),
      ("u32_d", Lean.toJson (0 : Nat)),
      ("fuel_erase_min", Lean.toJson (2 ^ 62 : Nat))
    ]
    match checkCompiledIxvmPinBytes "scaled-rom-ok.pin.json" scaledRomOkPin goodPkg false with
    | .ok p =>
      unless p.staticHfuelAt2_39Ok do
        throw (IO.userError "formal-entry-pin: scaled rom_depth positive control at 2^62 unexpectedly failed staticHfuelAt2_39Ok")
      let uncert ← FormalAggregate.checkAggregatorRowCapHfuel { p with pinAuthenticated := true } false
      if uncert then
        throw (IO.userError "formal-entry-pin: scaled rom_depth positive control marked uncertified")
    | .error e =>
      throw (IO.userError s!"formal-entry-pin: scaled rom_depth positive control failed: {e}")
    let inconsistentRdprPin := mkPinJson [
      ("row_cap", Lean.toJson (2 ^ 30 : Nat)),
      ("inlined_fn_count", Lean.toJson (100 : Nat)),
      ("max_expand_depth", Lean.toJson (5 : Nat)),
      ("bind_slope", Lean.toJson (63 : Nat)),
      ("bind_slack", Lean.toJson (256 : Nat)),
      ("ptr_slope", Lean.toJson (50 : Nat)),
      ("ptr_slack", Lean.toJson (0 : Nat)),
      ("rom_depth", Lean.toJson romDepthAt230),
      ("rom_depth_per_row", Lean.toJson (1 : Nat)),
      ("u32_d", Lean.toJson (0 : Nat)),
      ("fuel_erase_min", Lean.toJson (2 ^ 62 : Nat))
    ]
    expectPinErr "inconsistent rom_depth_per_row" "rom_depth_per_row" inconsistentRdprPin
    -- Post-rebase strict parity with Rust `check_rom_depth_per_row` & `Driver.lean`:
    -- when `ptr_slope = 0` and `rom_depth = 0`, `rom_depth_per_row > 0` must be rejected and `0` accepted.
    let zeroPtrSlopeNonzeroRdprPin := mkPinJson [
      ("row_cap", Lean.toJson (2 ^ 30 : Nat)),
      ("inlined_fn_count", Lean.toJson (100 : Nat)),
      ("max_expand_depth", Lean.toJson (5 : Nat)),
      ("ptr_slope", Lean.toJson (0 : Nat)),
      ("ptr_slack", Lean.toJson (0 : Nat)),
      ("rom_depth", Lean.toJson (0 : Nat)),
      ("rom_depth_per_row", Lean.toJson (100000 : Nat)),
      ("u32_d", Lean.toJson (0 : Nat)),
      ("fuel_erase_min", Lean.toJson (2 ^ 61 : Nat))
    ]
    expectPinErr "ptr_slope=0 with rom_depth=0 and rom_depth_per_row>0" "rom_depth_per_row"
      zeroPtrSlopeNonzeroRdprPin
    let zeroPtrSlopeZeroRdprPin := mkPinJson [
      ("row_cap", Lean.toJson (2 ^ 30 : Nat)),
      ("inlined_fn_count", Lean.toJson (100 : Nat)),
      ("max_expand_depth", Lean.toJson (5 : Nat)),
      ("ptr_slope", Lean.toJson (0 : Nat)),
      ("ptr_slack", Lean.toJson (0 : Nat)),
      ("rom_depth", Lean.toJson (0 : Nat)),
      ("rom_depth_per_row", Lean.toJson (0 : Nat)),
      ("u32_d", Lean.toJson (0 : Nat)),
      ("fuel_erase_min", Lean.toJson (2 ^ 61 : Nat))
    ]
    match checkCompiledIxvmPinBytes "ptr-slope-zero-rdpr0.pin.json" zeroPtrSlopeZeroRdprPin goodPkg false with
    | .ok p =>
      unless p.certifiedOk do
        throw (IO.userError "formal-entry-pin: ptr_slope=0 with rom_depth=0 and rom_depth_per_row=0 must set certifiedOk=true")
    | .error e =>
      throw (IO.userError s!"formal-entry-pin: ptr_slope=0 with rom_depth=0 and rom_depth_per_row=0 unexpectedly failed: {e}")

    -- P1 #3 negative controls: wrong program_blake3, missing params channel, guess channel, bad ABI, bad entry_index
    let fakeHex := String.ofList (List.replicate 64 'f')
    expectPinErr "wrong program_blake3" "program_blake3" (mkPinJson [("program_blake3", Lean.toJson fakeHex)])
    expectPinErr "wrong entry_index" "disagrees with pin entry_index" (mkPinJson [("entry_index", Lean.toJson (3 : Nat))])

    let missingParamPkg := buildSyntheticCompiledPkg "IxVM::verify_claim" 16 (all5Params.drop 1) false
    let missingParamPin := mkPinJson [
      ("package_blake3", Lean.toJson (toString (AddressV05.blake3 missingParamPkg))),
      ("package_bytes", Lean.toJson missingParamPkg.size),
      ("program_blake3", Lean.toJson (toString (AddressV05.blake3 missingParamPkg))),
      ("program_bytes", Lean.toJson missingParamPkg.size)
    ]
    expectPinErr "missing ixvm.params channel" "missing --params-entry hint channel" missingParamPin missingParamPkg

    let guessPkg := buildSyntheticCompiledPkg "IxVM::verify_claim" 16 (all5Params ++ ["ixcc.guess.foo"]) false
    let guessPin := mkPinJson [
      ("package_blake3", Lean.toJson (toString (AddressV05.blake3 guessPkg))),
      ("package_bytes", Lean.toJson guessPkg.size),
      ("program_blake3", Lean.toJson (toString (AddressV05.blake3 guessPkg))),
      ("program_bytes", Lean.toJson guessPkg.size)
    ]
    expectPinErr "uncertified ixcc.guess channel" "uncertified guess hint channel" guessPin guessPkg

    let badAbiPkg := buildSyntheticCompiledPkg "IxVM::verify_claim" 7 all5Params false
    let badAbiPin := mkPinJson [
      ("package_blake3", Lean.toJson (toString (AddressV05.blake3 badAbiPkg))),
      ("package_bytes", Lean.toJson badAbiPkg.size),
      ("program_blake3", Lean.toJson (toString (AddressV05.blake3 badAbiPkg))),
      ("program_bytes", Lean.toJson badAbiPkg.size)
    ]
    expectPinErr "wrong entry arity (7 instead of 16)" "must take 16 Field inputs" badAbiPin badAbiPkg
    let old8AbiPkg := buildSyntheticCompiledPkg "IxVM::verify_claim" 8 all5Params false
    let old8AbiPin := mkPinJson [
      ("package_blake3", Lean.toJson (toString (AddressV05.blake3 old8AbiPkg))),
      ("package_bytes", Lean.toJson old8AbiPkg.size),
      ("program_blake3", Lean.toJson (toString (AddressV05.blake3 old8AbiPkg))),
      ("program_bytes", Lean.toJson old8AbiPkg.size)
    ]
    expectPinErr "retired entry arity (8 instead of 16)" "must take 16 Field inputs" old8AbiPin old8AbiPkg

    -- P1 #1 proof-side C6-weighted shard row sum enforcement (`batchProofShardRowSum` / `checkCompiledProofRowCap`)
    let u8b (n : Nat) : ByteArray := ByteArray.mk #[UInt8.ofNat (n % 256)]
    let u16le (n : Nat) : ByteArray :=
      ByteArray.mk #[UInt8.ofNat (n % 256), UInt8.ofNat ((n >>> 8) % 256)]
    let u32le (n : Nat) : ByteArray :=
      ByteArray.mk #[
        UInt8.ofNat (n % 256), UInt8.ofNat ((n >>> 8) % 256),
        UInt8.ofNat ((n >>> 16) % 256), UInt8.ofNat ((n >>> 24) % 256)]
    let u64le (n : Nat) : ByteArray :=
      ⟨(List.range 8).toArray.map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)⟩
    let encodeCircuit (mainWidth prepHeight : Nat)
        (nodes : List (Nat × Option Nat)) (lookups : List (Nat × List Nat)) : ByteArray :=
      Id.run do
        let mut out :=
          u16le mainWidth ++ u16le 0 ++ u32le prepHeight ++ u16le 2 ++ u8b 1 ++
          u16le nodes.length ++ u16le 0
        for (tag, arg?) in nodes do
          out := out ++ u8b tag
          if let some arg := arg? then
            out := out ++ u16le arg
        out := out ++ u16le 0 -- zeroCount = 0
        out := out ++ u16le lookups.length
        for (mult, args) in lookups do
          out := out ++ u16le mult ++ u16le args.length
          for a in args do
            out := out ++ u16le a
        return out
    -- Build Protocol v6 raw VK with 3 non-preprocessed circuits matching `StarkKey.decodeRaw`:
    -- circuit 0: weight 1 (no CALL pulls, no ROM)
    -- circuit 1: weight 4 (4 CALL-channel lookups)
    -- circuit 2: weight 8 (vectorized <ROM:3>: mainWidth = 1 + 8*(3+2) = 41, 8 ROM-2 w=3 lookups)
    let c0Bytes := encodeCircuit 2 0 [] []
    let c1Nodes := [(12, some 0), (9, some 0), (0, some 1)] -- main[0], neg 0, const 1
    let c1Lookups := List.replicate 4 (1, [2])
    let c1Bytes := encodeCircuit 4 0 c1Nodes c1Lookups
    let c2Nodes := [(12, some 0), (9, some 0), (0, some 2), (0, some 3)] -- main[0], neg 0, const 2 (ROM), const 3 (width)
    let c2Lookups := List.replicate 8 (1, [2, 3, 0, 0, 0, 0])
    let c2Bytes := encodeCircuit (1 + 8 * (3 + 2)) 0 c2Nodes c2Lookups
    let synthVkBytes : ByteArray :=
      u16le 7 ++ u16le 3 ++ u16le 1 ++ -- protoVer=7, extDeg=3, friBatching=1
      ByteArray.mk (Array.replicate 32 0) ++ -- vkDigest
      u16le 2 ++ u16le 0 ++ u16le 8 ++ u16le 3 ++ u16le 128 ++ u16le 0 ++ u16le 20 ++ u16le 0 ++
      u16le 3 ++ -- 3 circuits
      c0Bytes ++ c1Bytes ++ c2Bytes ++
      u8b 0 ++ -- preprocessedCommit = none
      u16le 0xFFFF ++ u16le 0xFFFF ++ u16le 0xFFFF
    let synthV7VkBytes : ByteArray :=
      u16le 8 ++ u16le 5 ++ u16le 1 ++ -- layout=8, extDeg=5, friBatching=1
      ByteArray.mk (Array.replicate 64 0) ++ -- vkDigest64
      u16le 3 ++ u16le 0 ++ u16le 8 ++ u16le 4 ++ u16le 187 ++ u16le 0 ++ u16le 28 ++ u16le 1 ++
      u16le 3 ++ -- 3 circuits
      c0Bytes ++ c1Bytes ++ c2Bytes ++
      u8b 0 ++ -- preprocessedCommit = none
      u16le 0xFFFF ++ u16le 0xFFFF ++ u16le 0xFFFF

    let mkRawProof (active : List Nat) (logDegrees : List Nat) : ByteArray := Id.run do
      let mut out :=
        u64le 1 ++ -- 1 shard
        u64le active.length ++ ByteArray.mk (active.toArray.map UInt8.ofNat) ++
        u64le 0 ++ -- capLen = 0 (legacy v6 fixture)
        u64le logDegrees.length ++ ByteArray.mk (logDegrees.toArray.map UInt8.ofNat) ++
        u64le 0 -- 0 claims
      return out
    let mkRawV7Proof (active : List Nat) (logDegrees : List Nat) : ByteArray := Id.run do
      let mut out :=
        u64le 1 ++ -- 1 shard
        u64le active.length ++ ByteArray.mk (active.toArray.map UInt8.ofNat) ++
        u64le 1 ++ ByteArray.mk (Array.replicate 64 0) ++ -- capLen = 1 (64 B BLAKE2b-512 root)
        u64le logDegrees.length ++ ByteArray.mk (logDegrees.toArray.map UInt8.ofNat) ++
        u64le 0 -- 0 claims
      return out

    -- Case A: circuits 0 (weight 1, ld=3 => 8) and 1 (weight 4, ld=2 => 16):
    -- unweighted = 8 + 4 = 12, C6-weighted = 8 + 16 = 24!
    let synthRawWeighted24 := mkRawProof [1, 1, 0] [3, 2]
    let synthRawV7Weighted24 := mkRawV7Proof [1, 1, 0] [3, 2]
    match batchProofShardRowSum synthVkBytes synthRawWeighted24 with
    | .ok 24 => pure ()
    | .ok n =>
      throw (IO.userError s!"formal-entry-pin: unexpected C6-weighted shard row sum: {n} (expected 24)")
    | .error err =>
      throw (IO.userError s!"formal-entry-pin: batchProofShardRowSum failed: {err}")
    match batchProofShardRowSumV7 synthV7VkBytes synthRawV7Weighted24 with
    | .ok 24 => pure ()
    | .ok n =>
      throw (IO.userError s!"formal-entry-pin: unexpected Pure v7 C6-weighted shard row sum: {n} (expected 24)")
    | .error err =>
      throw (IO.userError s!"formal-entry-pin: batchProofShardRowSumV7 failed: {err}")
    let synthWrapper24 : Ixon.Proof :=
      { claim := directClaim, proof := ixvmProofMagic ++ synthRawV7Weighted24 }
    checkCompiledProofRowCap synthV7VkBytes synthWrapper24 (some 24)
    expectFail "unweighted=12 <= cap=12 < weighted=24 refused" "compiled IxVM row_cap refused"
      (checkCompiledProofRowCap synthV7VkBytes synthWrapper24 (some 12))
    expectFail "weighted=24 > row_cap=23 refused" "compiled IxVM row_cap refused"
      (checkCompiledProofRowCap synthV7VkBytes synthWrapper24 (some 23))

    -- Case B: vectorized <ROM:3> circuit (weight 8, ld=2 => 32) + circuit 0 (ld=2 => 4) = 36 weighted (unweighted 8)
    let synthRawRom36 := mkRawProof [1, 0, 1] [2, 2]
    let synthRawV7Rom36 := mkRawV7Proof [1, 0, 1] [2, 2]
    match batchProofShardRowSum synthVkBytes synthRawRom36 with
    | .ok 36 => pure ()
    | .ok n =>
      throw (IO.userError s!"formal-entry-pin: unexpected ROM-weighted shard row sum: {n} (expected 36)")
    | .error err =>
      throw (IO.userError s!"formal-entry-pin: batchProofShardRowSum (ROM) failed: {err}")
    let synthWrapperRom36 : Ixon.Proof :=
      { claim := directClaim, proof := ixvmProofMagic ++ synthRawV7Rom36 }
    checkCompiledProofRowCap synthV7VkBytes synthWrapperRom36 (some 36)
    expectFail "ROM weighted=36 > row_cap=35 refused" "compiled IxVM row_cap refused"
      (checkCompiledProofRowCap synthV7VkBytes synthWrapperRom36 (some 35))

    -- Case C: rowCap? = none still enforces Goldilocks ceiling 2^39 weighted!
    -- circuit 0 (ld=1 => 2) + circuit 2 (weight 8, ld=37 => 8 * 2^37 = 2^40 > 2^39, unweighted = 2 + 2^37 < 2^39)
    let synthRawOverCeiling := mkRawV7Proof [1, 0, 1] [1, 37]
    let synthWrapperOverCeiling : Ixon.Proof :=
      { claim := directClaim, proof := ixvmProofMagic ++ synthRawOverCeiling }
    expectFail "rowCap?=none enforces 2^39 C6-weighted ceiling" "compiled IxVM row_cap refused"
      (checkCompiledProofRowCap synthV7VkBytes synthWrapperOverCeiling none)

    -- Case D: active mask length mismatch vs VK refused
    let badActiveWrapper : Ixon.Proof :=
      { claim := directClaim, proof := ixvmProofMagic ++ mkRawV7Proof [1, 1] [3, 2] }
    expectFail "active circuit count mismatch vs VK" "active vector length 2 != VK circuit count 3"
      (checkCompiledProofRowCap synthV7VkBytes badActiveWrapper (some 24))
    checkRowCapV7Retirement directClaim synthVkBytes synthV7VkBytes synthRawV7Weighted24

    -- Wave 18 F40 + F59 Vector 4 delegation regression:
    -- `sysCircuitRowWeightFull` delegates directly to `AdmissionSpec.circuitRowWeight`, so a
    -- circuit with non-zero `preprocessedHeight = 256` and 4 `CALL = 1` pulls using
    -- `Sub(Const 0, Main)` (or `Neg(Main)`) MUST report weight `4`, NOT `1`!
    let prepSubCallsCircuit : Ix.Cert.MultiStark.StarkKey.SysCircuit := {
      mainWidth := 2
      preprocessedWidth := 1
      preprocessedHeight := 256
      maxConstraintDegree := 2
      lookupGroupSize := 1
      lookupPrefixLen := 4
      nodes := #[
        .const 0,
        .var .main .current 0,
        .sub 0 1,
        .const 1
      ]
      zeros := #[]
      lookups := Array.replicate 4 { multiplicity := 2, args := #[3, 1] }
    }
    let wPrepSub := sysCircuitRowWeightFull prepSubCallsCircuit
    unless wPrepSub == 4 do
      throw (IO.userError s!"formal-entry-pin: F40/F59-V4 regression: expected weight 4 for preprocessed Sub(0, Main) 4-CALL circuit, got {wPrepSub}")
    let prepNegCallsCircuit : Ix.Cert.MultiStark.StarkKey.SysCircuit := {
      prepSubCallsCircuit with
      nodes := #[
        .const 0,
        .var .main .current 0,
        .neg 1,
        .const 1
      ]
    }
    let wPrepNeg := sysCircuitRowWeightFull prepNegCallsCircuit
    unless wPrepNeg == 4 do
      throw (IO.userError s!"formal-entry-pin: F40/F59-V4 regression: expected weight 4 for preprocessed Neg(Main) 4-CALL circuit, got {wPrepNeg}")

    -- P0 #2 fail-closed compiled IxVM trust-anchor controls (run unconditionally via
    -- `committedPinOverride? := some none` so they cover unpinned behavior both before and after
    -- `tools/formal-aiur.keys` commits `ixvm-c`).
    expectFail "checkCompiledIxvm rejects unsigned pinVk alone" "unsigned .ixa.pin.json metadata alone is not a trust anchor"
      (discard <| FormalKeys.checkCompiledIxvm goodPkgDigest attackerVk 0 none none (some attackerVkDigest) (some 0) false none (some none))
    expectFail "checkCompiledIxvmVk rejects unsigned pinVk alone" "unsigned vk_blake3 inside .ixa.pin.json alone is not a trust anchor"
      (discard <| FormalKeys.checkCompiledIxvmVk attackerVk 0 none (some attackerVkDigest) (some 0) false false (some none))
    -- Explicit CLI digest succeeds as an authoritative pin (returns true)
    let okPkg ← FormalKeys.checkCompiledIxvm goodPkgDigest attackerVk 0
      (some (toString goodPkgDigest)) none (some attackerVkDigest) (some 0) false none (some none)
    unless okPkg do
      throw (IO.userError "formal-entry-pin: checkCompiledIxvm with explicit pkg digest returned false")
    let okVk ← FormalKeys.checkCompiledIxvmVk attackerVk 0 (some attackerVkDigest) (some attackerVkDigest) (some 0) false false (some none)
    unless okVk do
      throw (IO.userError "formal-entry-pin: checkCompiledIxvmVk with explicit vk digest returned false")
    -- Explicit --dev-keys opt-in succeeds but returns false (unpinned)
    let devOk ← FormalKeys.checkCompiledIxvm goodPkgDigest attackerVk 0 none none (some attackerVkDigest) (some 0) true none (some none)
    if devOk then
      throw (IO.userError "formal-entry-pin: checkCompiledIxvm under dev-keys must report authoritativePin=false")
    -- Red-team P0-2: `checkCompiledIxvm` with `--ixvm-compiled-vk-digest` alone (omitting explicit `--ixvm-compiled-entry`) refuses!
    expectFail "checkCompiledIxvm refuses vk digest without explicit entry" "without a committed `ixvm-c` pin"
      (discard <| FormalKeys.checkCompiledIxvm goodPkgDigest attackerVk 0 none (some attackerVkDigest) (some attackerVkDigest) none false (some 0) (some none))
    -- Red-team P1-1: `checkAggregatorRowCapHfuel` under `--dev-keys` WITHOUT `--allow-uncertified-ixvm` STILL refuses pins failing `staticHfuelAt2_39Ok`!
    match checkCompiledIxvmPinBytes "unauth-2p30.pin.json" validPinStr goodPkg false with
    | .ok unauthPin =>
      expectFail "checkAggregatorRowCapHfuel refuses failing 2^39 hfuel even with --dev-keys" "fails the static hfuel bound"
        (discard <| Ix.Cli.FormalAggregate.checkAggregatorRowCapHfuel { unauthPin with pinAuthenticated := false } false true)
    | .error e => throw (IO.userError s!"formal-entry-pin: unexpected parse error: {e}")

    IO.FS.withTempDir fun dir => do
      let ixaPath := dir / "attacker.ixa"
      let pinPath := dir / "attacker.ixa.pin.json"
      let noEntryPinPath := dir / "no-entry.pin.json"
      let vkPath := dir / "attacker.vk"
      IO.FS.writeBinFile ixaPath goodPkg
      IO.FS.writeFile pinPath validPinStr
      IO.FS.writeFile noEntryPinPath (mkPinJson [("entry_index", .null)])
      IO.FS.writeBinFile vkPath attackerVk

      -- P0 #2 (a): `ix verify --ixvm-compiled <attacker.ixa>` without CLI digest or --dev-keys fails closed!
      let pCompiled ← parseVerify ["--ixvm-compiled", ixaPath.toString, toString directAddr]
      if (← FormalKeys.pinned? FormalKeys.compiledIxvmProgram).isNone then
        expectFail "ix verify --ixvm-compiled without trust anchor" "unsigned .ixa.pin.json metadata alone is not a trust anchor"
          (discard <| FormalAiur.verify pCompiled)

      -- P0 #2 (b): `ix verify --ixvm-vk <attacker.vk> --ixvm-compiled-pin <attacker.pin.json>` fails closed!
      let pVkPin ← parseVerify ["--ixvm-vk", vkPath.toString, "--ixvm-compiled-pin", pinPath.toString]
      expectFail "loadCompiledIxvmVk rejects unsigned pin vk_blake3 alone" "unsigned vk_blake3 inside .ixa.pin.json alone is not a trust anchor"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pVkPin (some none))

      -- P0-2 (c): `ix verify --ixvm-vk <vk> --ixvm-compiled-vk-digest <hex> --ixvm-compiled-entry 0`
      -- WITHOUT `--ixvm-compiled-pin` fails closed when no committed `ixvm-c` pin exists!
      let pVkNoPin ← parseVerify [
        "--ixvm-vk", vkPath.toString,
        "--ixvm-compiled-vk-digest", attackerVkDigest,
        "--ixvm-compiled-entry", "0"
      ]
      expectFail "loadCompiledIxvmVk refuses omitted --ixvm-compiled-pin" "requires --ixvm-compiled-pin"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pVkNoPin (some none))

      let pVkNoPinAllow ← parseVerify [
        "--ixvm-vk", vkPath.toString,
        "--ixvm-compiled-vk-digest", attackerVkDigest,
        "--ixvm-compiled-entry", "0",
        "--allow-uncertified-ixvm"
      ]
      expectFail "loadCompiledIxvmVk with --allow-uncertified-ixvm bypasses missing-pin block and reaches Protocol v7 VK validation"
        "failed pure-Lean Protocol v7 validation"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pVkNoPinAllow (some none))

      -- P1 #3: `loadCompiledIxvmVk` MUST NOT silently default omitted `entryIndex` to `0`!
      let pNoEntry ← parseVerify [
        "--ixvm-vk", vkPath.toString,
        "--ixvm-compiled-vk-digest", attackerVkDigest,
        "--ixvm-compiled-pin", noEntryPinPath.toString
      ]
      expectFail "loadCompiledIxvmVk refuses omitted entryIndex" "refusing to default to 0"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pNoEntry (some none))

      -- Fail-closed Protocol v6 VK retirement control: layout-7 v6 fixture MUST be rejected!
      let retiredV6Vk ← IO.FS.readBinFile "Tests/Fixtures/MultiStark/single_no_prep/system.bin"
      let retiredV6VkDigest := FormalKeys.keyDigest retiredV6Vk
      let retiredV6VkPath := dir / "retired-v6.vk"
      IO.FS.writeBinFile retiredV6VkPath retiredV6Vk
      let pRetiredV6Vk ← parseVerify [
        "--ixvm-vk", retiredV6VkPath.toString,
        "--ixvm-compiled-vk-digest", retiredV6VkDigest,
        "--ixvm-compiled-entry", "0",
        "--allow-uncertified-ixvm"
      ]
      expectFail "retired Protocol v6 layout-7 VK fails closed on --ixvm-vk"
        "Protocol v6"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pRetiredV6Vk (some none))

      -- Entry-index spoofing & unsigned `.ixa.pin.json` bypass controls (Pure Protocol v7 layout-8 VK)
      let validV6Vk := Ix.Cert.V7.KeyValidate.sampleValidV7Vk
      let validV6VkDigest := FormalKeys.keyDigest validV6Vk
      let validV6VkPath := dir / "valid-v7.vk"
      IO.FS.writeBinFile validV6VkPath validV6Vk
      let honestPinStr := mkPinJson [("vk_blake3", Lean.toJson validV6VkDigest)]
      let honestPinPath := dir / "honest.ixa.pin.json"
      IO.FS.writeFile honestPinPath honestPinStr
      let honestPinBytes ← IO.FS.readBinFile honestPinPath
      let honestPinDigest := toString (AddressV05.blake3 honestPinBytes)
      let evilEntryPinStr := mkPinJson [
        ("vk_blake3", Lean.toJson validV6VkDigest),
        ("entry_index", Lean.toJson (7 : Nat))
      ]
      let evilEntryPinPath := dir / "evil-entry.pin.json"
      IO.FS.writeFile evilEntryPinPath evilEntryPinStr
      let evilEntryPinDigest := toString (AddressV05.blake3 (← IO.FS.readBinFile evilEntryPinPath))

      -- P0-1(a): `checkCompiledIxvmVk` refuses explicit VK digest without explicit CLI entry
      expectFail "checkCompiledIxvmVk refuses omitted explicit entry" "no explicit --ixvm-compiled-entry"
        (discard <| FormalKeys.checkCompiledIxvmVk validV6Vk 7 (some validV6VkDigest) (some validV6VkDigest) none false false (some none))
      let devNoEntryAuth ← FormalKeys.checkCompiledIxvmVk validV6Vk 7 (some validV6VkDigest) (some validV6VkDigest) none true false (some none)
      if devNoEntryAuth then
        throw (IO.userError "formal-entry-pin: checkCompiledIxvmVk without explicit entry must never return authoritativePin=true")

      -- P0-1(a): `--ixvm-vk --ixvm-compiled-vk-digest <honest> --ixvm-compiled-pin <evil.pin.json>` (missing --ixvm-compiled-entry) REFUSED!
      let pSpoofEntry ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-vk-digest", validV6VkDigest,
        "--ixvm-compiled-pin", evilEntryPinPath.toString,
        "--ixvm-compiled-pin-digest", evilEntryPinDigest
      ]
      expectFail "P0-1(a) entry-index spoofing via unsigned pin JSON refused" "no explicit --ixvm-compiled-entry"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pSpoofEntry (some none))

      -- P0-1(a): disagreeing `--ixvm-compiled-entry` vs pin `entry_index` REFUSED!
      let pEntryDisagree ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-vk-digest", validV6VkDigest,
        "--ixvm-compiled-entry", "0",
        "--ixvm-compiled-pin", evilEntryPinPath.toString,
        "--ixvm-compiled-pin-digest", evilEntryPinDigest
      ]
      expectFail "P0-1(a) disagreeing CLI entry vs pin entry_index refused" "disagrees with pin entry_index"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pEntryDisagree (some none))

      -- P0-1(b): missing `--ixvm-compiled-pin-digest` (without --allow-uncertified-ixvm / --dev-keys) REFUSED!
      let pNoPinDigest ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-vk-digest", validV6VkDigest,
        "--ixvm-compiled-entry", "0",
        "--ixvm-compiled-pin", honestPinPath.toString
      ]
      expectFail "P0-1(b) missing --ixvm-compiled-pin-digest refused" "is unauthenticated"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pNoPinDigest (some none))

      -- P0-1(b): mismatched `--ixvm-compiled-pin-digest` REFUSED even with --allow-uncertified-ixvm!
      let pWrongPinDigest ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-vk-digest", validV6VkDigest,
        "--ixvm-compiled-entry", "0",
        "--ixvm-compiled-pin", honestPinPath.toString,
        "--ixvm-compiled-pin-digest", fakeHex,
        "--allow-uncertified-ixvm"
      ]
      expectFail "P0-1(b) mismatched --ixvm-compiled-pin-digest refused" "does not match --ixvm-compiled-pin-digest"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pWrongPinDigest (some none))

      -- P0-1(b): missing `--ixvm-compiled-pin-digest` with `--allow-uncertified-ixvm` or `--dev-keys` marks certified=false!
      let pOptInUncert ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-vk-digest", validV6VkDigest,
        "--ixvm-compiled-entry", "0",
        "--ixvm-compiled-pin", honestPinPath.toString,
        "--allow-uncertified-ixvm"
      ]
      let (_, _, _, certOptUncert, _) ← FormalAiur.loadCompiledIxvmVkWithPin pOptInUncert (some none)
      if certOptUncert then
        throw (IO.userError "formal-entry-pin: unauthenticated pin with --allow-uncertified-ixvm must mark certified=false")
      let pOptInDev ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-vk-digest", validV6VkDigest,
        "--ixvm-compiled-entry", "0",
        "--ixvm-compiled-pin", honestPinPath.toString,
        "--dev-keys"
      ]
      let (_, _, _, certOptDev, _) ← FormalAiur.loadCompiledIxvmVkWithPin pOptInDev (some none)
      if certOptDev then
        throw (IO.userError "formal-entry-pin: unauthenticated pin with --dev-keys must mark certified=false")

      -- P0-1 positive: matching `--ixvm-compiled-vk-digest` + `--ixvm-compiled-entry` + `--ixvm-compiled-pin-digest` -> certified=true!
      let pCertified ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-vk-digest", validV6VkDigest,
        "--ixvm-compiled-entry", "0",
        "--ixvm-compiled-pin", honestPinPath.toString,
        "--ixvm-compiled-pin-digest", honestPinDigest
      ]
      let (_, certEntry, _, certOk, certPin?) ← FormalAiur.loadCompiledIxvmVkWithPin pCertified (some none)
      let certRowCap? := certPin?.bind (·.rowCap?)
      unless certOk && certEntry == 0 && certRowCap? == some (2 ^ 30) do
        throw (IO.userError s!"formal-entry-pin: fully pinned --ixvm-vk failed to mark certified=true (certOk={certOk}, entry={certEntry}, rowCap={certRowCap?})")

      -- Zero-flag embedded pin authentication vs fail-closed mismatch:
      let fakeCommittedPin : FormalKeys.Pin := {
        program := FormalKeys.compiledIxvmProgram
        identity := toString goodPkgDigest
        key := validV6VkDigest
        entry := some 0
      }
      let pCommittedNoPin ← parseVerify ["--ixvm-vk", validV6VkPath.toString]
      -- When embedded pin does NOT match the committed `ixvm-c` pin, omitting `--ixvm-compiled-pin` MUST fail closed!
      expectFail "committed ixvm-c pin with mismatched embedded pin fails closed" "requires --ixvm-compiled-pin"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pCommittedNoPin (some (some fakeCommittedPin)))
      -- When embedded pin DOES match the committed `ixvm-c` pin, zero-flag `--ixvm-vk` authenticates in memory (`certified = true`)!
      let (_, embEntry, _, embCert, embPin?) ←
        FormalAiur.loadCompiledIxvmVkWithPin pCommittedNoPin (some (some fakeCommittedPin)) (some honestPinStr)
      unless embCert && embEntry == 0 && (embPin?.map (·.pinAuthenticated)) == some true &&
          (embPin?.bind (·.rowCap?)) == some (2 ^ 30) do
        throw (IO.userError s!"formal-entry-pin: zero-flag embedded pin authentication failed (cert={embCert}, entry={embEntry})")
      let pCommittedNoPinAllow ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--allow-uncertified-ixvm"
      ]
      let (_, cEntry, _, cCert, cPin?) ←
        FormalAiur.loadCompiledIxvmVkWithPin pCommittedNoPinAllow (some (some fakeCommittedPin))
      if cCert || cPin?.isSome || cEntry != 0 then
        throw (IO.userError s!"formal-entry-pin: committed pin + --allow-uncertified-ixvm must mark certified=false, pin?=none (got cert={cCert}, entry={cEntry})")
      -- External non-committed pin file without `--ixvm-compiled-pin-digest` MUST STILL fail closed!
      let pCommittedUnauthPin ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-pin", honestPinPath.toString
      ]
      expectFail "committed ixvm-c pin with unauthenticated external pin fails closed" "is unauthenticated"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pCommittedUnauthPin (some (some fakeCommittedPin)))
      -- External file whose BLAKE3 matches embedded `tools/ixvm-c.pin.json` authenticates without `--ixvm-compiled-pin-digest`,
      -- while a distinct external digest without explicit digest does not!
      let embMatch ← isPinDigestAuthenticated "tools/ixvm-c.pin.json" FormalKeys.compiledIxvmPinDigest none
      unless embMatch do
        throw (IO.userError "formal-entry-pin: isPinDigestAuthenticated failed to authenticate embedded tools/ixvm-c.pin.json digest")
      let nonEmbMatch ← isPinDigestAuthenticated honestPinPath.toString honestPinDigest none
      if nonEmbMatch then
        throw (IO.userError "formal-entry-pin: isPinDigestAuthenticated unexpectedly authenticated non-embedded pin without digest")
      let pCommittedAuthPin ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-pin", honestPinPath.toString,
        "--ixvm-compiled-pin-digest", honestPinDigest
      ]
      let (_, cAuthEntry, _, cAuthCert, cAuthPin?) ←
        FormalAiur.loadCompiledIxvmVkWithPin pCommittedAuthPin (some (some fakeCommittedPin))
      unless cAuthCert && cAuthEntry == 0 && (cAuthPin?.bind (·.rowCap?)) == some (2 ^ 30) do
        throw (IO.userError s!"formal-entry-pin: committed ixvm-c + authenticated pin failed to mark certified=true")

      -- Wave 17 Finding 22 (1): Pin-to-VK detachment on `--ixvm-vk` (`loadCompiledIxvmVkWithPin`)
      -- A valid certified pin JSON missing `"vk_blake3"` (omitted OR `null`) + valid
      -- `--ixvm-compiled-pin-digest` MUST fail closed (never stamping `certified = true`)!
      let noVkPinPath := dir / "no-vk.ixa.pin.json"
      IO.FS.writeFile noVkPinPath (mkPinJsonWithout "vk_blake3")
      let noVkPinDigest := toString (AddressV05.blake3 (← IO.FS.readBinFile noVkPinPath))
      let nullVkPinPath := dir / "null-vk.ixa.pin.json"
      IO.FS.writeFile nullVkPinPath (mkPinJson [("vk_blake3", .null)])
      let nullVkPinDigest := toString (AddressV05.blake3 (← IO.FS.readBinFile nullVkPinPath))
      let pNoVkExplicit ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-vk-digest", validV6VkDigest,
        "--ixvm-compiled-entry", "0",
        "--ixvm-compiled-pin", noVkPinPath.toString,
        "--ixvm-compiled-pin-digest", noVkPinDigest
      ]
      expectFail "Finding 22 omitted vk_blake3 on --ixvm-vk (explicit) fails closed" "omits required 'vk_blake3'"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pNoVkExplicit (some none))
      let pNullVkExplicit ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-vk-digest", validV6VkDigest,
        "--ixvm-compiled-entry", "0",
        "--ixvm-compiled-pin", nullVkPinPath.toString,
        "--ixvm-compiled-pin-digest", nullVkPinDigest
      ]
      expectFail "Finding 22 null vk_blake3 on --ixvm-vk (explicit) fails closed" "omits required 'vk_blake3'"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pNullVkExplicit (some none))
      let pNoVkCommitted ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-pin", noVkPinPath.toString,
        "--ixvm-compiled-pin-digest", noVkPinDigest
      ]
      expectFail "Finding 22 omitted vk_blake3 on --ixvm-vk (committed ixvm-c) fails closed" "omits required 'vk_blake3'"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pNoVkCommitted (some (some fakeCommittedPin)))
      let pNoVkDevKeys ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-vk-digest", validV6VkDigest,
        "--ixvm-compiled-entry", "0",
        "--ixvm-compiled-pin", noVkPinPath.toString,
        "--ixvm-compiled-pin-digest", noVkPinDigest,
        "--dev-keys"
      ]
      expectFail "Finding 22 omitted vk_blake3 with --dev-keys alone still fails closed" "omits required 'vk_blake3'"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pNoVkDevKeys (some none))
      let pNoVkAllowUncert ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-vk-digest", validV6VkDigest,
        "--ixvm-compiled-entry", "0",
        "--ixvm-compiled-pin", noVkPinPath.toString,
        "--ixvm-compiled-pin-digest", noVkPinDigest,
        "--allow-uncertified-ixvm"
      ]
      let (_, _, _, noVkCert, _) ← FormalAiur.loadCompiledIxvmVkWithPin pNoVkAllowUncert (some none)
      if noVkCert then
        throw (IO.userError "formal-entry-pin: Finding 22 omitted vk_blake3 with --allow-uncertified-ixvm must mark certified=false")
      let wrongVkPinPath := dir / "wrong-vk.ixa.pin.json"
      IO.FS.writeFile wrongVkPinPath (mkPinJson [("vk_blake3", Lean.toJson fakeHex)])
      let wrongVkPinDigest := toString (AddressV05.blake3 (← IO.FS.readBinFile wrongVkPinPath))
      let pWrongVkAllow ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-vk-digest", validV6VkDigest,
        "--ixvm-compiled-entry", "0",
        "--ixvm-compiled-pin", wrongVkPinPath.toString,
        "--ixvm-compiled-pin-digest", wrongVkPinDigest,
        "--allow-uncertified-ixvm"
      ]
      expectFail "Finding 22 mismatched vk_blake3 fails closed even under --allow-uncertified-ixvm" "disagrees with pin vk_blake3"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pWrongVkAllow (some none))

      -- Wave 17 Finding 22 (2): Committed `ixvm-c` pin MUST enforce `pin.entry_index == cp.entry`
      -- (even when `--ixvm-compiled-entry` is omitted) AND `pin.package_blake3 == cp.identity`!
      let pCommittedEvilEntry ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-pin", evilEntryPinPath.toString,
        "--ixvm-compiled-pin-digest", evilEntryPinDigest
      ]
      expectFail "Finding 22 committed ixvm-c pin rejects evilEntryPin (entry_index=7 != cp.entry=0)" "disagrees with pin entry_index"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pCommittedEvilEntry (some (some fakeCommittedPin)))
      let wrongPkgPinPath := dir / "wrong-pkg.ixa.pin.json"
      IO.FS.writeFile wrongPkgPinPath (mkPinJson [
        ("package_blake3", Lean.toJson fakeHex),
        ("vk_blake3", Lean.toJson validV6VkDigest)
      ])
      let wrongPkgPinDigest := toString (AddressV05.blake3 (← IO.FS.readBinFile wrongPkgPinPath))
      let pCommittedWrongPkg ← parseVerify [
        "--ixvm-vk", validV6VkPath.toString,
        "--ixvm-compiled-pin", wrongPkgPinPath.toString,
        "--ixvm-compiled-pin-digest", wrongPkgPinDigest
      ]
      expectFail "Finding 22 committed ixvm-c pin rejects mismatched package_blake3 != cp.identity" "does not match committed ixvm-c pin identity"
        (discard <| FormalAiur.loadCompiledIxvmVkWithPin pCommittedWrongPkg (some (some fakeCommittedPin)))
      expectFail "Finding 22 checkCompiledIxvmVk rejects mismatched pinEntry?" "does not match pin entry_index"
        (discard <| FormalKeys.checkCompiledIxvmVk validV6Vk 0 (some validV6VkDigest) (some validV6VkDigest) (some 0) false false (committedPinOverride? := some none) (pinEntry? := some 7))

      -- `IX_IXVM_COMPILED_ARTIFACT` env pointing to committed release `ixvm-c.ixa` must NOT
      -- trigger `hasExplicitCustomIxvm`, while a non-pinned file, an unpinned checkout, or an
      -- explicit `--ixvm-compiled` CLI flag MUST return `true`.
      let pZeroFlags ← parseVerify ["--aggregate", "--aggr-vk", validV6VkPath.toString, toString directAddr]
      let pinnedMatches ← isPinnedCompiledIxvmFile ixaPath.toString (some (some (toString goodPkgDigest)))
      unless pinnedMatches do
        throw (IO.userError "formal-entry-pin: isPinnedCompiledIxvmFile returned false for matching file")
      let pinnedMismatch ← isPinnedCompiledIxvmFile ixaPath.toString (some (some fakeHex))
      if pinnedMismatch then
        throw (IO.userError "formal-entry-pin: isPinnedCompiledIxvmFile returned true for mismatched digest")
      let pinnedAbsent ← isPinnedCompiledIxvmFile ixaPath.toString (some none)
      if pinnedAbsent then
        throw (IO.userError "formal-entry-pin: isPinnedCompiledIxvmFile returned true when ixvm-c is unpinned")
      let customWhenPinnedEnv ← hasExplicitCustomIxvmWith pZeroFlags
        (envCompiledOverride? := some (some ixaPath.toString))
        (envAiurOverride? := some none)
        (committedDigestOverride? := some (some (toString goodPkgDigest)))
      if customWhenPinnedEnv then
        throw (IO.userError "formal-entry-pin: IX_IXVM_COMPILED_ARTIFACT pointing to committed ixvm-c falsely triggered hasExplicitCustomIxvm")
      let customWhenMismatchedEnv ← hasExplicitCustomIxvmWith pZeroFlags
        (envCompiledOverride? := some (some ixaPath.toString))
        (envAiurOverride? := some none)
        (committedDigestOverride? := some (some fakeHex))
      unless customWhenMismatchedEnv do
        throw (IO.userError "formal-entry-pin: non-pinned IX_IXVM_COMPILED_ARTIFACT did not trigger hasExplicitCustomIxvm")
      let customWhenUnpinnedEnv ← hasExplicitCustomIxvmWith pZeroFlags
        (envCompiledOverride? := some (some ixaPath.toString))
        (envAiurOverride? := some none)
        (committedDigestOverride? := some none)
      unless customWhenUnpinnedEnv do
        throw (IO.userError "formal-entry-pin: IX_IXVM_COMPILED_ARTIFACT with no committed ixvm-c pin did not trigger hasExplicitCustomIxvm")
      let customWhenExplicitCli ← hasExplicitCustomIxvmWith pCompiled
        (envCompiledOverride? := some (some ixaPath.toString))
        (envAiurOverride? := some none)
        (committedDigestOverride? := some (some (toString goodPkgDigest)))
      unless customWhenExplicitCli do
        throw (IO.userError "formal-entry-pin: explicit --ixvm-compiled CLI flag did not trigger hasExplicitCustomIxvm")

      -- P0-1(b) on `--ixvm-compiled` path: `admitCompiledIxvmArtifact` refuses unauthenticated pin JSON
      let pAdmitNoPinDigest ← parseVerify [
        "--ixvm-compiled", ixaPath.toString,
        "--ixvm-compiled-pin", pinPath.toString,
        "--ixvm-compiled-digest", toString goodPkgDigest
      ]
      expectFail "P0-1(b) admitCompiledIxvmArtifact refuses missing --ixvm-compiled-pin-digest" "is unauthenticated"
        (discard <| FormalAiur.admitCompiledIxvmArtifact pAdmitNoPinDigest ixaPath.toString)
      let pinFileDigest := toString (AddressV05.blake3 (← IO.FS.readBinFile pinPath))
      let pAdmitAuth ← parseVerify [
        "--ixvm-compiled", ixaPath.toString,
        "--ixvm-compiled-pin", pinPath.toString,
        "--ixvm-compiled-pin-digest", pinFileDigest,
        "--ixvm-compiled-digest", toString goodPkgDigest
      ]
      if (← FormalKeys.pinned? FormalKeys.compiledIxvmProgram).isNone then
        let (_, admittedPin) ← FormalAiur.admitCompiledIxvmArtifact pAdmitAuth ixaPath.toString
        unless admittedPin.pinAuthenticated && admittedPin.certifiedOk do
          throw (IO.userError "formal-entry-pin: authenticated admitCompiledIxvmArtifact did not set pinAuthenticated=true")
      else
        expectFail "admitCompiledIxvmArtifact rejects synthetic artifact against committed ixvm-c pin" "is not the pinned one"
          (discard <| FormalAiur.admitCompiledIxvmArtifact pAdmitAuth ixaPath.toString)
        let pAdmitAuthDev ← parseVerify [
          "--ixvm-compiled", ixaPath.toString,
          "--ixvm-compiled-pin", pinPath.toString,
          "--ixvm-compiled-pin-digest", pinFileDigest,
          "--ixvm-compiled-digest", toString goodPkgDigest,
          "--dev-keys"
        ]
        let (_, admittedPinDev) ← FormalAiur.admitCompiledIxvmArtifact pAdmitAuthDev ixaPath.toString
        unless admittedPinDev.pinAuthenticated && admittedPinDev.certifiedOk do
          throw (IO.userError "formal-entry-pin: authenticated admitCompiledIxvmArtifact with --dev-keys did not set pinAuthenticated=true")

    -- 6. P1-1: `AiurStages.runOnProof` refuses default IxVM-C (`--aiur-stages` without `--backend ixvm-a`)
    --    and refuses `--aiur-stages` + `--ixvm-compiled`.
    let zeroHex := String.ofList (List.replicate 64 '0')
    match Ix.Cli.AiurStages.legacyCompressCmd.parse [
        "--aiur-stages", "m.json", "--aiur-stages-digest", zeroHex, zeroHex] with
    | .ok (_, parsed) =>
      let rcStagesDefault ← Ix.Cli.AiurStages.runOnProof parsed
      unless rcStagesDefault != 0 do
        throw (IO.userError "formal-entry-pin: AiurStages.runOnProof unexpectedly accepted default IxVM-C without --backend ixvm-a")
    | .error _ =>
      throw (IO.userError "formal-entry-pin: failed to parse legacy compress --aiur-stages")
    match Ix.Cli.AiurStages.legacyCompressCmd.parse [
        "--aiur-stages", "m.json", "--aiur-stages-digest", zeroHex,
        "--ixvm-compiled", "c.ixa", zeroHex] with
    | .ok (_, parsed) =>
      let rcStages ← Ix.Cli.AiurStages.runOnProof parsed
      unless rcStages != 0 do
        throw (IO.userError "formal-entry-pin: AiurStages.runOnProof unexpectedly accepted --ixvm-compiled")
    | .error _ =>
      throw (IO.userError "formal-entry-pin: failed to parse legacy compress --aiur-stages --ixvm-compiled")

    -- 7. `FormalAiur.verifyWith` evaluates `shrunkRoute?` on shrunk
    --    `IXSTARK6` proofs BEFORE `ClaimPolicy.admit`, so `FormalAggregate.verifyContext`
    --    fail-closed refusals abort before `verifyShrunk`, and its `uncertified` / `fixedIxvmVk`
    --    route propagates into the printed `ClaimPolicy.statement`.
    let shrunkV3Bytes : ByteArray :=
      "IXSTARK6\x00".toUTF8 ++ ⟨#[3, 0, 0, 0, 0, 0, 1]⟩ ++ "shrunk-route-test".toUTF8
    let shrunkCheckEnvClaim : Ix.Claim :=
      .checkEnv { spec, binding := defaultTable, axioms := none }
        (Address.blake3 "wave4-shrunk-env-root".toUTF8) none
    let shrunkWrapper : Ixon.Proof :=
      { claim := shrunkCheckEnvClaim, proof := shrunkV3Bytes }
    let shrunkCheckWrapper : Ixon.Proof :=
      { claim := directClaim, proof := shrunkV3Bytes }
    let shrunkAddr ← StoreIO.toIO (Store.write (Ixon.Proof.ser shrunkWrapper))
    let shrunkStorePath ← StoreIO.toIO (Store.storePath shrunkAddr)
    let shrunkCheckAddr ← StoreIO.toIO (Store.write (Ixon.Proof.ser shrunkCheckWrapper))
    let shrunkCheckStorePath ← StoreIO.toIO (Store.storePath shrunkCheckAddr)
    try
      let shrunkParsed ← parseVerify [toString shrunkAddr]
      -- (a) Fail-closed refusal in `shrunkRoute?` aborts before `verifyShrunk` is ever called.
      let shrunkReached ← IO.mkRef false
      let rcRefused ← verifyWith (Sys := Unit) shrunkParsed
        (fun _ _ _ => do
          shrunkReached.set true
          throw (IO.userError "verifyShrunk reached despite shrunkRoute? refusal"))
        (fun _ => throw (IO.userError "unexpected loadKey on shrunk proof"))
        (fun _ _ => throw (IO.userError "unexpected verifyOne on shrunk proof"))
        (directRoute := .compiledDirect true)
        (shrunkRoute? := some fun _ =>
          throw (IO.userError "simulated verifyContext certified-pin refusal"))
      if ← shrunkReached.get then
        throw (IO.userError "formal-entry-pin: shrunkRoute? refusal did not abort before verifyShrunk")
      unless rcRefused == 1 do
        throw (IO.userError s!"formal-entry-pin: shrunkRoute? refusal expected exit 1, got {rcRefused}")

      -- (b) Uncertified route from `shrunkRoute?` overrides `directRoute := .compiledDirect true`
      --     and propagates WARNING / `theorem: none` into the `stmt` passed to `verifyShrunk`.
      let capturedUncertStmt ← IO.mkRef ""
      let rcUncert ← verifyWith (Sys := Unit) shrunkParsed
        (fun _ _ stmt => do capturedUncertStmt.set stmt; pure 0)
        (fun _ => throw (IO.userError "unexpected loadKey on shrunk proof"))
        (fun _ _ => throw (IO.userError "unexpected verifyOne on shrunk proof"))
        (directRoute := .compiledDirect true)
        (shrunkRoute? := some fun _ =>
          pure (.compiledCompressed (uncertified := true) (zk := false)))
      unless rcUncert == 0 do
        throw (IO.userError s!"formal-entry-pin: shrunkRoute? uncertified expected exit 0, got {rcUncert}")
      let uncertStmt ← capturedUncertStmt.get
      unless mentions uncertStmt "theorem: none" && mentions uncertStmt "WARNING" &&
          mentions uncertStmt "UNCERTIFIED" && mentions uncertStmt "outside the proved theorem envelope" do
        throw (IO.userError s!"formal-entry-pin: shrunkRoute? uncertified statement missing warning:\n{uncertStmt}")

      -- (c) Certified ZK `--fixed-ixvm-vk` route on `.checkEnv` propagates `MultiStarkAggrPcd` +
      --     `FixedIxvmKey` + `outerVerify_zk_sound_bits_123_7` (and not `outerVerify_sound`), as
      --     conditional results under `theorem: none`: a root proof supplies no accepted witness
      --     tree, so no aggregated or shrunk route names a theorem (`ClaimPolicy.theoremLine`).
      let capturedZkFixedStmt ← IO.mkRef ""
      let rcZkFixed ← verifyWith (Sys := Unit) shrunkParsed
        (fun _ _ stmt => do capturedZkFixedStmt.set stmt; pure 0)
        (fun _ => throw (IO.userError "unexpected loadKey on shrunk proof"))
        (fun _ _ => throw (IO.userError "unexpected verifyOne on shrunk proof"))
        (directRoute := .compiledDirect true)
        (shrunkRoute? := some fun _ =>
          pure (.compiledCompressed (uncertified := false) (zk := true) (fixedIxvmVk := true)))
      unless rcZkFixed == 0 do
        throw (IO.userError s!"formal-entry-pin: shrunkRoute? zk-fixed expected exit 0, got {rcZkFixed}")
      let zkFixedStmt ← capturedZkFixedStmt.get
      unless mentions zkFixedStmt "Ix.Cert.Aggr.MultiStarkAggrPcd" &&
          mentions zkFixedStmt "Ix.Cert.Aggr.FixedIxvmKey" &&
          mentions zkFixedStmt "outerVerify_zk_sound_bits_123_7" &&
          mentions zkFixedStmt "theorem: none; conditional aggregation results" &&
          !mentions zkFixedStmt "outerVerify_sound" do
        throw (IO.userError s!"formal-entry-pin: shrunkRoute? zk-fixed statement mismatch:\n{zkFixedStmt}")

      -- (d) Finding 36 negative control: certified ZK `--fixed-ixvm-vk` route on a single-constant
      --     `.check` claim emits `theorem: none` explaining `CheckEnv` coverage (never citing
      --     `MultiStarkAggrPcd`, `FixedIxvmKey`, or `CompiledIxVMOuterE2E`).
      let shrunkCheckParsed ← parseVerify [toString shrunkCheckAddr]
      let capturedCheckStmt ← IO.mkRef ""
      let rcCheck ← verifyWith (Sys := Unit) shrunkCheckParsed
        (fun _ _ stmt => do capturedCheckStmt.set stmt; pure 0)
        (fun _ => throw (IO.userError "unexpected loadKey on shrunk check proof"))
        (fun _ _ => throw (IO.userError "unexpected verifyOne on shrunk check proof"))
        (directRoute := .compiledDirect true)
        (shrunkRoute? := some fun _ =>
          pure (.compiledCompressed (uncertified := false) (zk := true) (fixedIxvmVk := true)))
      unless rcCheck == 0 do
        throw (IO.userError s!"formal-entry-pin: shrunkRoute? check negative control expected exit 0, got {rcCheck}")
      let checkStmt ← capturedCheckStmt.get
      unless mentions checkStmt "theorem: none" &&
          mentions checkStmt "CheckEnv" &&
          !mentions checkStmt "MultiStarkAggrPcd" &&
          !mentions checkStmt "FixedIxvmKey" &&
          !mentions checkStmt "CompiledIxVMOuterE2E" do
        throw (IO.userError s!"formal-entry-pin: shrunkRoute? check negative control mismatch:\n{checkStmt}")
    finally
      if ← shrunkStorePath.pathExists then IO.FS.removeFile shrunkStorePath
      if ← shrunkCheckStorePath.pathExists then IO.FS.removeFile shrunkCheckStorePath

    -- 8. `--require-theorem` decides by `ClaimPolicy.theoremApplies`, a function of the claim, the
    --    route and the verifier. It must agree with the printed line on every route: the line
    --    begins `theorem: none` exactly when `theoremApplies` is false.
    let baseCtx : Ix.ClaimContext := { spec, binding := defaultTable, axioms := none }
    let other := Address.blake3 "formal-entry-pin-theorem-applies".toUTF8
    let ctxs : List Ix.ClaimContext := [baseCtx, { baseCtx with axioms := some other },
      { baseCtx with literalClass := true }, { baseCtx with bindingAssumed := true },
      { baseCtx with binding := other }]
    let typingClaims : List Ix.Claim := ctxs.flatMap fun ctx =>
      [none, some other].flatMap fun asm =>
        [.check ctx other asm, .checkEnv ctx other asm, .eval ctx other other asm]
    let claims : List Ix.Claim := typingClaims ++
      [.binding spec defaultTable, .contains other other, .catalog other,
       .elab { kind := .ixonEnv, sourceAddr := other, outputAddr := other }]
    let routes : List ClaimPolicy.Route := [.direct, .compiledDirect true, .compiledDirect false,
      .compiledFrontend true "frontend-ixon-lite", .compiledFrontend false "frontend-ixon-lite",
      .aggregate, .aggregate true, .compressed, .compressed false false true,
      .compressed true false, .compressed true false true, .compressed false true,
      .compiledAggregated, .compiledAggregated true, .compiledAggregated false true,
      .compiledCompressed, .compiledCompressed true, .compiledCompressed false true,
      .compiledCompressed false true true, .compiledCompressed false false false true]
    for claim in claims do
      for route in routes do
        for bindingDischarged in [false, true] do
          for tableAdmitted in [false, true] do
            for mode in [BatchVerifier.Mode.lean, .rust, .internal] do
              let some line := ClaimPolicy.theoremLine claim bindingDischarged tableAdmitted route
                  mode (some defaultTable)
                | throw (IO.userError "formal-entry-pin: theoremLine printed no line")
              unless line.startsWith "theorem: " do
                throw (IO.userError s!"formal-entry-pin: malformed theorem line:\n{line}")
              let applies := ClaimPolicy.theoremApplies claim bindingDischarged route mode
              unless applies == !line.startsWith "theorem: none" do
                throw (IO.userError s!"formal-entry-pin: theoremApplies = {applies} disagrees with \
                  the line printed on route {repr route}:\n{line}")

    checkFrontendPinPolicyControls
    checkHeliumP0P1Controls
    IO.println s!"formal-entry-pin: passed (ixvm entry={pinnedEntry}, direct, binding-proof, dual pinned default binding, compiled-IxVM pin/env, frontend pin policy, P0-1/P0-2/P1-2/P1-3/CertiWHIR, and shrunkRoute? controls verified)"
    return 0
  catch e =>
    IO.eprintln s!"formal-entry-pin: {e}"
    return 1

-- Compile-time `#guard` checks verifying Wave 18 F47 embedded-pin validation and
-- Wave 18 F40/F59-V4 `sysCircuitRowWeightFull` delegation at elaboration time.
#guard
  match parseCompiledIxvmPinJson "tools/ixvm-c.pin.json" FormalKeys.compiledIxvmPinText false with
  | .ok p =>
    p.certifiedOk &&
    p.rootAddress?.map toString == some compiledIxvmPinnedRootAddressHex &&
    p.certifiedBindingsAllowlistCount? == some compiledIxvmCanonicalAllowlistCount &&
    p.certifiedBindingsAllowlistBlake3?.map toString == some compiledIxvmPinnedAllowlistBlake3Hex
  | .error _ => false

#guard
  let c : Ix.Cert.MultiStark.StarkKey.SysCircuit := {
    mainWidth := 2
    preprocessedWidth := 1
    preprocessedHeight := 256
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 4
    nodes := #[.const 0, .var .main .current 0, .sub 0 1, .const 1]
    zeros := #[]
    lookups := Array.replicate 4 { multiplicity := 2, args := #[3, 1] }
  }
  sysCircuitRowWeightFull c == 4

end Tests.Ix.FormalEntryPin
