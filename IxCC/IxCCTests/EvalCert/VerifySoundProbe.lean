import IxCCCorrect.VerifySound
import IxCCCorrect.VerifySoundShipped
import IxCCCorrect.CompileCertified
import IxCC.Compile

/-! # Live probe for `verifySound`, `verifySoundShipped`, and `.ix.cert` mode `0x02` on `fib`

Run with `lake env lean --run IxCCTests/EvalCert/VerifySoundProbe.lean`.

Exercises end-to-end on `fixtures/ixon-v4/bench-k1/fib.ixe`:
1. Zero-RC / immortal certificate (`ZeroOrRcRawCert.zero`): asserts `some metrics`
   and prints exact `QualityMetrics` (`codeBytes`, `staticCost`, `maxStackBytes`,
   `elfBytes`, `policyTier`).
2. Algebraic plain-RC certificate (`ZeroOrRcRawCert.plainRc` via `RcRawCert.ofOwned`,
   zero `Lean.Json`): asserts `some metrics` with `policyTier == 1`.
3. Fail-closed tamper checks on `verifySound` (core, layout, cert, shape cert, ABI, target).
4. `.ix.cert` mode `0x02` payload codec round-trip across all `ProofProtocol`s and
   `CertKind`s, inner `coreHashOf` invariance vs. distinct outer `envelopeHashOf`,
   and mode `0x02` decode tamper rejection.
5. `verifySoundShipped` and `verifySoundShippedMode02` on BOTH zero-RC and plain-RC
   `fib` shipped as `.ix.cert` mode `0x02` trailered ELFs, plus fail-closed tamper
   controls (flipped byte in `core`, in `0xCC` RX sled, in mode-`0x02` payload,
   appended trailing byte, and mismatched mode-`0x02` payload `coreHash`/`metrics`). -/

set_option autoImplicit false

namespace IxCCTests.EvalCert.VerifySoundProbe

open IxCC
open IxCC.Correct

/-- The `entry` root address of `fixtures/ixon-v4/bench-k1/fib.ixe`. -/
def fibTarget : Ixon.Address :=
  (Ixon.Address.ofBytes? ⟨[
    191, 240, 154, 180, 144, 145, 247, 233, 73, 211, 213, 234, 60, 253, 70, 18,
    165, 140, 46, 159, 232, 43, 217, 217, 57, 147, 194, 174, 131, 233, 213, 41
  ].toArray⟩).getD default

/-- Materialize the `Src.NatMap KKey` witness from a reading and checked source program. -/
def buildKeyMap (rd : Src.KernelFront.Reading) (src : Src.Program) :
    Src.NatMap IxCC.Grounding.KKey :=
  src.consts.toList.foldl (fun m (c, _) =>
    match rd.key? c with
    | some k => m.insert c k
    | none => m) .leaf

/-- Flip one byte in a `ByteArray` at `idx`. -/
def flipByte (bs : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < bs.size then
    bs.set idx (bs.get idx h ^^^ 0x01) h
  else
    bs

/-- Build the `IxCC.Correct.Claim` for a `fib` compile output. -/
def mkFibClaim (env : Ixon.V3.Env) (roleTable : Ixon.Address) (core : ByteArray)
    (policy : CompilePolicy) (layout : X86.Exe.Layout) : IxCC.Correct.Claim :=
  { env := env.root
    roleTable
    target := fibTarget
    exeCore := Ixon.Address.blake3Pure core
    platform := .x86_64Linux
    abi := { params := [.nat], result := .nat }
    policy
    resources :=
      { stack := layout.stack
        region := layout.region
        stackBound := none
        heapBound := none }
    kernelLimits := Src.KernelFront.defaultLimits
    checker := default
    tiers := { functional := true, safety := false, total := false } }

def expectNone (label : String) (res : Option QualityMetrics) : IO Unit := do
  match res with
  | none => IO.println s!"  [ok] {label} -> none"
  | some m => throw <| IO.userError s!"FAIL: {label} unexpectedly accepted with {repr m}"

def expectNoneMode02 (label : String) (res : Option (X86.Exe.Cert.CertMode02Payload × QualityMetrics)) : IO Unit := do
  match res with
  | none => IO.println s!"  [ok] {label} -> none"
  | some (_, m) => throw <| IO.userError s!"FAIL: {label} unexpectedly accepted with {repr m}"

def expectDecodeErr (label : String) (res : Except X86.Exe.Cert.CertError X86.Exe.Cert.CertMode02Payload) : IO Unit := do
  match res with
  | .error e => IO.println s!"  [ok] {label} -> error ({e.render})"
  | .ok _ => throw <| IO.userError s!"FAIL: {label} unexpectedly decoded"

def runProbe : IO Unit := do
  let envBytes ← IO.FS.readBinFile "fixtures/ixon-v4/bench-k1/fib.ixe"
  let env ← match Ixon.V3.decodeAnonymousEnv envBytes with
    | .ok e => pure e
    | .error e => throw <| IO.userError s!"FAIL: decodeAnonymousEnv: {e}"
  let r ← match readEnv env Src.KernelFront.defaultLimits with
    | .ok r => pure r
    | .error e => throw <| IO.userError s!"FAIL: readEnv: {e.report}"

  -- 1. Zero-RC / immortal path on fib (default options -> 3122-byte ELF)
  let optsZero : Compile.Options := {}
  let checkedZero ← match Compile.check envBytes fibTarget optsZero with
    | .ok c => pure c
    | .error e => throw <| IO.userError s!"FAIL: Compile.check (zero): {e.stage.name}: {e.code}: {e.message}"
  let outZero ← match Compile.build fibTarget optsZero checkedZero with
    | .ok o => pure o
    | .error e => throw <| IO.userError s!"FAIL: Compile.build (zero): {e.stage.name}: {e.code}: {e.message}"
  let (certZero, artZero) ← match checkedZero.replay with
    | .zero c a => pure (c, a)
    | .plain .. => throw <| IO.userError "FAIL: expected zero-RC replay for opts.rc = .off"
  let rootZero ← match artZero.src.roots.head? with
    | some (_, cid) => pure cid
    | none => throw <| IO.userError "FAIL: missing root 0"
  let scZero := shapeCertOf artZero.src
  let κZero := buildKeyMap checkedZero.inp.kernel.rd artZero.src
  let slZero := closureOf artZero.src rootZero
  let instZero := (IxCC.Grounding.instWalk artZero.src [rootZero] instFuel).getD []
  let claimZero := mkFibClaim env checkedZero.roleTable outZero.exe checkedZero.policy optsZero.layout

  let mZero ← match verifySound claimZero r outZero.exe checkedZero.cfg checkedZero.inp.program
      (.zero certZero) scZero κZero slZero instZero with
    | some m => pure m
    | none => throw <| IO.userError "FAIL: verifySound rejected honest zero-RC fib!"
  if mZero.elfBytes != outZero.exe.size then
    throw <| IO.userError s!"FAIL: elfBytes mismatch: {mZero.elfBytes} vs {outZero.exe.size}"
  if mZero.policyTier != 0 then
    throw <| IO.userError s!"FAIL: expected zero-RC policyTier 0, got {mZero.policyTier}"
  IO.println s!"[ok] zero-RC fib accepted: {repr mZero}"

  -- 2. Algebraic plain-RC path (`RcRawCert`, zero `Lean.Json`) on fib
  let optsRc : Compile.Options := { rc := .on }
  let checkedRc ← match Compile.check envBytes fibTarget optsRc with
    | .ok c => pure c
    | .error e => throw <| IO.userError s!"FAIL: Compile.check (plainRc): {e.stage.name}: {e.code}: {e.message}"
  let outRc ← match Compile.build fibTarget optsRc checkedRc with
    | .ok o => pure o
    | .error e => throw <| IO.userError s!"FAIL: Compile.build (plainRc): {e.stage.name}: {e.code}: {e.message}"
  let (certRc, rcArt) ← match checkedRc.replay with
    | .plain c rc _ => pure (c, rc)
    | .zero .. => throw <| IO.userError "FAIL: expected plain-RC replay for opts.rc = .on"
  let rawRcCert := Recheck.RcReplay.RcRawCert.ofOwned certRc.base rcArt.front.fir
    rcArt.front.own.bodies rcArt.front.own.borrows rcArt.front.own.uniqs
  let rootRc ← match rcArt.front.src.roots.head? with
    | some (_, cid) => pure cid
    | none => throw <| IO.userError "FAIL: missing plain-RC root 0"
  let scRc := shapeCertOf rcArt.front.src
  let κRc := buildKeyMap checkedRc.inp.kernel.rd rcArt.front.src
  let slRc := closureOf rcArt.front.src rootRc
  let instRc := (IxCC.Grounding.instWalk rcArt.front.src [rootRc] instFuel).getD []
  let claimRc := mkFibClaim env checkedRc.roleTable outRc.exe checkedRc.policy optsRc.layout

  let mRc ← match verifySound claimRc r outRc.exe checkedRc.cfg checkedRc.inp.program
      (.plainRc rawRcCert) scRc κRc slRc instRc with
    | some m => pure m
    | none => throw <| IO.userError "FAIL: verifySound rejected honest plain-RC fib!"
  if mRc.elfBytes != outRc.exe.size then
    throw <| IO.userError s!"FAIL: plain-RC elfBytes mismatch: {mRc.elfBytes} vs {outRc.exe.size}"
  if mRc.policyTier != 1 then
    throw <| IO.userError s!"FAIL: expected plain-RC policyTier 1, got {mRc.policyTier}"
  IO.println s!"[ok] plain-RC fib accepted: {repr mRc}"

  -- 3. Fail-closed tamper checks
  IO.println "Checking fail-closed tamper resistance:"
  expectNone "tampered core (byte 0)" <|
    verifySound claimZero r (flipByte outZero.exe 0) checkedZero.cfg checkedZero.inp.program
      (.zero certZero) scZero κZero slZero instZero
  expectNone "tampered core (mid byte)" <|
    verifySound claimZero r (flipByte outZero.exe (outZero.exe.size / 2)) checkedZero.cfg
      checkedZero.inp.program (.zero certZero) scZero κZero slZero instZero
  let badStackClaim := { claimZero with
    resources := { claimZero.resources with stack := claimZero.resources.stack + 16 } }
  expectNone "tampered layout (stack + 16)" <|
    verifySound badStackClaim r outZero.exe checkedZero.cfg checkedZero.inp.program
      (.zero certZero) scZero κZero slZero instZero
  let badRegionClaim := { claimZero with
    resources := { claimZero.resources with region := claimZero.resources.region + 4096 } }
  expectNone "tampered layout (region + 4096)" <|
    verifySound badRegionClaim r outZero.exe checkedZero.cfg checkedZero.inp.program
      (.zero certZero) scZero κZero slZero instZero
  let badZeroCert := { certZero with alloc := [] }
  expectNone "tampered cert (zero-RC empty alloc)" <|
    verifySound claimZero r outZero.exe checkedZero.cfg checkedZero.inp.program
      (.zero badZeroCert) scZero κZero slZero instZero
  let badRcCert := { rawRcCert with bodies := .leaf }
  expectNone "tampered cert (plain-RC empty bodies)" <|
    verifySound claimRc r outRc.exe checkedRc.cfg checkedRc.inp.program
      (.plainRc badRcCert) scRc κRc slRc instRc
  let badSc : SrcShape.Cert := { enums := [], datas := [], insts := [] }
  expectNone "tampered shape cert (empty)" <|
    verifySound claimZero r outZero.exe checkedZero.cfg checkedZero.inp.program
      (.zero certZero) badSc κZero slZero instZero
  let badAbiClaim := { claimZero with abi := { params := [.nat, .nat], result := .nat } }
  expectNone "tampered ABI (arity 2 vs 1)" <|
    verifySound badAbiClaim r outZero.exe checkedZero.cfg checkedZero.inp.program
      (.zero certZero) scZero κZero slZero instZero
  let badTargetClaim := { claimZero with target := default }
  expectNone "tampered target (zero address)" <|
    verifySound badTargetClaim r outZero.exe checkedZero.cfg checkedZero.inp.program
      (.zero certZero) scZero κZero slZero instZero

  -- 4. `.ix.cert` mode `0x02` round-trip, protocol invariance & tamper controls
  IO.println "Checking .ix.cert mode 0x02 codec, inner/outer hashes, and verifySoundShipped:"
  let mkMode02 (claim : IxCC.Correct.Claim) (core : ByteArray) (m : QualityMetrics)
      (kind : X86.Exe.Cert.CertKind) (proto : X86.Exe.Cert.ProofProtocol)
      (proofBytes bundleBytes : ByteArray) : X86.Exe.Cert.CertMode02Payload :=
    { coreHash := Ixon.Address.blake3Pure (X86.Exe.Cert.zeroShdr core)
      claimEnvAddr := claim.env
      roleTableAddr := claim.roleTable
      targetAddr := claim.target
      layout := claim.layout
      metrics := m
      certKind := kind
      proofProtocol := proto
      proofBytes
      bundleBytes }

  let sampleProofA := ByteArray.mk #[0xAA, 0xBB, 0xCC, 0xDD, 0x11, 0x22]
  let sampleProofB := ByteArray.mk #[0x99, 0x88, 0x77, 0x66]
  let sampleBundle := ByteArray.mk #[0xDE, 0xAD, 0xBE, 0xEF]

  -- Round-trip across all 3 ProofProtocols and both CertKinds
  for kind in [X86.Exe.Cert.CertKind.soundness, .production] do
    for proto in [X86.Exe.Cert.ProofProtocol.bn254Plonk, .bls12381Groth16, .goldilocksIxAggr2] do
      let p := mkMode02 claimZero outZero.exe mZero kind proto sampleProofA sampleBundle
      let enc := X86.Exe.Cert.encodeMode02Payload p
      match X86.Exe.Cert.decodeMode02Payload enc with
      | .error e =>
        throw <| IO.userError s!"FAIL: mode 0x02 decode failed for ({repr kind}, {repr proto}): {e.render}"
      | .ok p' =>
        if !(p' == p) then
          throw <| IO.userError s!"FAIL: mode 0x02 round-trip mismatch for ({repr kind}, {repr proto})"
  IO.println "  [ok] mode 0x02 round-trip passed for all 6 (CertKind x ProofProtocol) combinations"

  -- Attach two different mode 0x02 envelopes (BN254 PLONK vs BLS12-381 Groth16) to zero-RC fib core
  let pZeroPlonk := mkMode02 claimZero outZero.exe mZero .soundness .bn254Plonk sampleProofA sampleBundle
  let pZeroGroth := mkMode02 claimZero outZero.exe mZero .production .bls12381Groth16 sampleProofB sampleBundle
  let payZeroPlonk := X86.Exe.Cert.encodeMode02Payload pZeroPlonk
  let payZeroGroth := X86.Exe.Cert.encodeMode02Payload pZeroGroth
  let shippedZeroPlonk ← match X86.Exe.Cert.attachTrailer outZero.exe payZeroPlonk with
    | .ok img => pure img
    | .error e => throw <| IO.userError s!"FAIL: attachTrailer (zero PLONK): {e.render}"
  let shippedZeroGroth ← match X86.Exe.Cert.attachTrailer outZero.exe payZeroGroth with
    | .ok img => pure img
    | .error e => throw <| IO.userError s!"FAIL: attachTrailer (zero Groth16): {e.render}"

  -- Inner coreHashOf is protocol-invariant; outer envelopeHashOf distinguishes protocols
  let expectedCoreHashZero := Ixon.Address.blake3Pure outZero.exe
  if X86.Exe.Cert.coreHashOf shippedZeroPlonk != some expectedCoreHashZero then
    throw <| IO.userError "FAIL: coreHashOf(shippedZeroPlonk) mismatch"
  if X86.Exe.Cert.coreHashOf shippedZeroGroth != some expectedCoreHashZero then
    throw <| IO.userError "FAIL: coreHashOf(shippedZeroGroth) mismatch"
  let envPlonk := X86.Exe.Cert.envelopeHashOf shippedZeroPlonk
  let envGroth := X86.Exe.Cert.envelopeHashOf shippedZeroGroth
  if envPlonk == envGroth then
    throw <| IO.userError "FAIL: distinct mode 0x02 envelopes produced identical envelopeHashOf!"
  IO.println s!"  [ok] inner coreHash invariant = {expectedCoreHashZero}"
  IO.println s!"  [ok] outer envelopeHash (bn254Plonk)      = {envPlonk}"
  IO.println s!"  [ok] outer envelopeHash (bls12381Groth16) = {envGroth}"

  -- Decode tamper controls on mode 0x02 payload
  expectDecodeErr "mode 0x02 tampered magic (byte 0)" <|
    X86.Exe.Cert.decodeMode02Payload (flipByte payZeroPlonk 0)
  expectDecodeErr "mode 0x02 tampered mode byte (byte 8)" <|
    X86.Exe.Cert.decodeMode02Payload (flipByte payZeroPlonk 8)
  expectDecodeErr "mode 0x02 tampered reserved byte (byte 11)" <|
    X86.Exe.Cert.decodeMode02Payload (flipByte payZeroPlonk 11)
  expectDecodeErr "mode 0x02 trailing byte" <|
    X86.Exe.Cert.decodeMode02Payload (payZeroPlonk ++ ByteArray.mk #[0x00])
  expectDecodeErr "mode 0x02 truncated payload" <|
    X86.Exe.Cert.decodeMode02Payload (payZeroPlonk.extract 0 (payZeroPlonk.size - 1))

  -- 5. verifySoundShipped & verifySoundShippedMode02 on zero-RC & plain-RC fib
  let mShipZero ← match verifySoundShipped claimZero r outZero.exe payZeroPlonk shippedZeroPlonk
      checkedZero.cfg checkedZero.inp.program (.zero certZero) scZero κZero slZero instZero with
    | some m => pure m
    | none => throw <| IO.userError "FAIL: verifySoundShipped rejected honest zero-RC mode 0x02 fib!"
  if mShipZero != mZero then
    throw <| IO.userError s!"FAIL: zero-RC shipped metrics mismatch: {repr mShipZero} vs {repr mZero}"
  match verifySoundShippedMode02 claimZero r outZero.exe payZeroPlonk shippedZeroPlonk
      checkedZero.cfg checkedZero.inp.program (.zero certZero) scZero κZero slZero instZero with
  | some (pDec, mDec) =>
    if !(pDec == pZeroPlonk) || mDec != mZero then
      throw <| IO.userError "FAIL: verifySoundShippedMode02 zero-RC decoded payload/metrics mismatch"
    IO.println s!"  [ok] verifySoundShippedMode02 accepted zero-RC fib (shipped={shippedZeroPlonk.size}B)"
  | none => throw <| IO.userError "FAIL: verifySoundShippedMode02 rejected honest zero-RC fib!"

  -- Plain-RC fib shipped with mode 0x02 (.goldilocksIxAggr2)
  let pRcAggr := mkMode02 claimRc outRc.exe mRc .soundness .goldilocksIxAggr2 sampleProofB sampleBundle
  let payRcAggr := X86.Exe.Cert.encodeMode02Payload pRcAggr
  let shippedRcAggr ← match X86.Exe.Cert.attachTrailer outRc.exe payRcAggr with
    | .ok img => pure img
    | .error e => throw <| IO.userError s!"FAIL: attachTrailer (plainRc IXAGGR2): {e.render}"
  let expectedCoreHashRc := Ixon.Address.blake3Pure outRc.exe
  if X86.Exe.Cert.coreHashOf shippedRcAggr != some expectedCoreHashRc then
    throw <| IO.userError "FAIL: coreHashOf(shippedRcAggr) mismatch"
  let mShipRc ← match verifySoundShipped claimRc r outRc.exe payRcAggr shippedRcAggr
      checkedRc.cfg checkedRc.inp.program (.plainRc rawRcCert) scRc κRc slRc instRc with
    | some m => pure m
    | none => throw <| IO.userError "FAIL: verifySoundShipped rejected honest plain-RC mode 0x02 fib!"
  if mShipRc != mRc then
    throw <| IO.userError s!"FAIL: plain-RC shipped metrics mismatch: {repr mShipRc} vs {repr mRc}"
  match verifySoundShippedMode02 claimRc r outRc.exe payRcAggr shippedRcAggr
      checkedRc.cfg checkedRc.inp.program (.plainRc rawRcCert) scRc κRc slRc instRc with
  | some (pDec, mDec) =>
    if !(pDec == pRcAggr) || mDec != mRc then
      throw <| IO.userError "FAIL: verifySoundShippedMode02 plain-RC decoded payload/metrics mismatch"
    IO.println s!"  [ok] verifySoundShippedMode02 accepted plain-RC fib (shipped={shippedRcAggr.size}B)"
  | none => throw <| IO.userError "FAIL: verifySoundShippedMode02 rejected honest plain-RC fib!"

  -- Shipped-file fail-closed tamper controls (core, 0xCC sled, mode-0x02 payload, EOF, metadata)
  let pageEndZero := X86.Exe.alignUp outZero.exe.size X86.Exe.Cert.certPageSize
  expectNone "shipped tampered core byte (offset 128)" <|
    verifySoundShipped claimZero r outZero.exe payZeroPlonk (flipByte shippedZeroPlonk 128)
      checkedZero.cfg checkedZero.inp.program (.zero certZero) scZero κZero slZero instZero
  expectNone "shipped tampered 0xCC sled byte (offset coreSz)" <|
    verifySoundShipped claimZero r outZero.exe payZeroPlonk (flipByte shippedZeroPlonk outZero.exe.size)
      checkedZero.cfg checkedZero.inp.program (.zero certZero) scZero κZero slZero instZero
  expectNone "shipped tampered mode-0x02 payload byte (offset pageEnd + 16)" <|
    verifySoundShipped claimZero r outZero.exe payZeroPlonk (flipByte shippedZeroPlonk (pageEndZero + 16))
      checkedZero.cfg checkedZero.inp.program (.zero certZero) scZero κZero slZero instZero
  expectNone "shipped trailing byte past SHT" <|
    verifySoundShipped claimZero r outZero.exe payZeroPlonk (shippedZeroPlonk ++ ByteArray.mk #[0x90])
      checkedZero.cfg checkedZero.inp.program (.zero certZero) scZero κZero slZero instZero
  let badHashPayload := X86.Exe.Cert.encodeMode02Payload { pZeroPlonk with coreHash := default }
  let shippedBadHash ← match X86.Exe.Cert.attachTrailer outZero.exe badHashPayload with
    | .ok img => pure img
    | .error e => throw <| IO.userError s!"FAIL: attachTrailer (badHash): {e.render}"
  expectNoneMode02 "shipped mode-0x02 mismatched coreHash in payload" <|
    verifySoundShippedMode02 claimZero r outZero.exe badHashPayload shippedBadHash
      checkedZero.cfg checkedZero.inp.program (.zero certZero) scZero κZero slZero instZero
  let badMetricsPayload := X86.Exe.Cert.encodeMode02Payload
    { pZeroPlonk with metrics := { mZero with staticCost := mZero.staticCost + 1 } }
  let shippedBadMetrics ← match X86.Exe.Cert.attachTrailer outZero.exe badMetricsPayload with
    | .ok img => pure img
    | .error e => throw <| IO.userError s!"FAIL: attachTrailer (badMetrics): {e.render}"
  expectNoneMode02 "shipped mode-0x02 mismatched metrics in payload" <|
    verifySoundShippedMode02 claimZero r outZero.exe badMetricsPayload shippedBadMetrics
      checkedZero.cfg checkedZero.inp.program (.zero certZero) scZero κZero slZero instZero

  IO.println "ALL VERIFYSOUND PROBES PASSED!"

end IxCCTests.EvalCert.VerifySoundProbe

def main : IO Unit := IxCCTests.EvalCert.VerifySoundProbe.runProbe
