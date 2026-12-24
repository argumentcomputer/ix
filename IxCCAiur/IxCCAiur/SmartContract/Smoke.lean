import IxCCAiur.SmartContract.Pipeline

/-! # End-to-End Smoke Suite for Certified Smart Contracts (`IxCCAiur.SmartContract.Smoke`)

Executable, 0/0 TCB-clean test suite exercising `compileStringToVk` and
`compileContractFunctionsFromString` on realistic `.ix` smart contracts and
fail-closed negative controls:

- Constant-product AMM swap invariant & slippage validator (`ammSwapCheck`)
- Payment channel / escrow state transition validator (`channelStep`)
- Rate-limited treasury spend validator with 3-constructor enum (`rateLimit`)
- Multi-function contract module (`multiFnContractSrc` via `compileContractFunctionsFromString`)
- Self-contained table-free enum contract (`tableFreeContractSrc`, `PreludeMode.none`)
- Certified `Nat` arithmetic contracts (`addOne`, `addMul`)
- Certified BLAKE3-256 intrinsic-linked contract (`blake3ContractSrc`, `PreludeMode.certifiedBlake3`)
- Fail-closed negative controls: ill-typed source, non-standard `axiom`, missing target

No top-level `#eval` is executed during `lake build`; run natively on demand via:
```bash
nix develop -c lake -d IxCCAiur build ix-contract-smoke
IxCCAiur/.lake/build/bin/ix-contract-smoke
```
(or interpreted via `lake -d IxCCAiur env lean --run IxCCAiur/IxCCAiur/SmartContract/Smoke.lean`
with the `Blake3` shared libraries loaded).
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.SmartContract.Smoke

open IxCC.AiurBackend.SmartContract

/-! ## Realistic Smart-Contract Fixtures -/

/-- Constant-product AMM swap invariant and slippage validator:
checks `resA > 0`, `resB > 0`, `amtOut ≥ minOut`, `amtOut < resB`, and
`(resA + amtIn) * (resB - amtOut) ≥ resA * resB`. -/
def ammSwapCheckSrc : String :=
  "inductive Verdict : Type\n" ++
  "| ok : Verdict\n" ++
  "| rejected : Verdict\n" ++
  "\n" ++
  "def ammSwapCheck (resA resB amtIn minOut amtOut : Nat) : Verdict :=\n" ++
  "  let posA := Nat.ble 1 resA\n" ++
  "  let posB := Nat.ble 1 resB\n" ++
  "  let slipOk := Nat.ble minOut amtOut\n" ++
  "  let ltResB := Nat.ble (Nat.add amtOut 1) resB\n" ++
  "  let lhs := Nat.mul resA resB\n" ++
  "  let rhs := Nat.mul (Nat.add resA amtIn) (Nat.sub resB amtOut)\n" ++
  "  let invOk := Nat.ble lhs rhs\n" ++
  "  let valid := Bool.and posA (Bool.and posB (Bool.and slipOk (Bool.and ltResB invOk)))\n" ++
  "  match valid with\n" ++
  "  | Bool.true => Verdict.ok\n" ++
  "  | Bool.false => Verdict.rejected\n"

/-- Payment channel / escrow state transition validator:
checks conservation `balA + balB == total`, `newA + newB == total`, and
strictly increasing nonce `nonce + 1 ≤ newNonce`. -/
def channelStepSrc : String :=
  "inductive Verdict : Type\n" ++
  "| ok : Verdict\n" ++
  "| rejected : Verdict\n" ++
  "\n" ++
  "def channelStep (total balA balB nonce newA newB newNonce : Nat) : Verdict :=\n" ++
  "  let oldBalOk := Nat.beq (Nat.add balA balB) total\n" ++
  "  let newBalOk := Nat.beq (Nat.add newA newB) total\n" ++
  "  let nonceOk := Nat.ble (Nat.add nonce 1) newNonce\n" ++
  "  let valid := Bool.and oldBalOk (Bool.and newBalOk nonceOk)\n" ++
  "  match valid with\n" ++
  "  | Bool.true => Verdict.ok\n" ++
  "  | Bool.false => Verdict.rejected\n"

/-- Rate-limited treasury spend validator returning a 3-constructor status enum:
`zeroAmount` when `amount == 0`, `ok` when `spent + amount ≤ epochCap`, else `overCap`. -/
def rateLimitSrc : String :=
  "inductive Status : Type\n" ++
  "| ok : Status\n" ++
  "| overCap : Status\n" ++
  "| zeroAmount : Status\n" ++
  "\n" ++
  "def rateLimit (epochCap spent amount : Nat) : Status :=\n" ++
  "  match Nat.beq amount 0 with\n" ++
  "  | Bool.true => Status.zeroAmount\n" ++
  "  | Bool.false =>\n" ++
  "    match Nat.ble (Nat.add spent amount) epochCap with\n" ++
  "    | Bool.true => Status.ok\n" ++
  "    | Bool.false => Status.overCap\n"

/-- Single `.ix` contract module exporting two distinct public functions for testing
`compileContractFunctionsFromString` (shared `sourceAddr`/`syntaxAddr`/`envRoot` with
independent deterministic verifying keys). -/
def multiFnContractSrc : String :=
  "inductive Verdict : Type\n" ++
  "| ok : Verdict\n" ++
  "| insufficient : Verdict\n" ++
  "\n" ++
  "def calcNewReserve (resA amtIn : Nat) : Nat :=\n" ++
  "  Nat.add resA amtIn\n" ++
  "\n" ++
  "def checkBalance (bal amt : Nat) : Verdict :=\n" ++
  "  match Nat.ble amt bal with\n" ++
  "  | Bool.true => Verdict.ok\n" ++
  "  | Bool.false => Verdict.insufficient\n"

/-- Self-contained `PreludeMode.none` enum contract requiring zero fixed lookup tables. -/
def tableFreeContractSrc : String :=
  "inductive MyBool : Type\n" ++
  "| ff : MyBool\n" ++
  "| tt : MyBool\n" ++
  "\n" ++
  "def constTt : MyBool := MyBool.tt\n"

/-- Certified `Nat` arithmetic fixtures (`Nat → Nat` and `Nat → Nat → Nat`). -/
def natArithSrc : String :=
  "def addOne (x : Nat) : Nat := Nat.add x 1\n" ++
  "def addMul (x y : Nat) : Nat := Nat.add (Nat.mul x y) 1\n"

/-- Certified BLAKE3-256 contract exercising `hashLeaf33`, `hashNode65`, `blake3Words`,
`hashCommitE1`, `merkleStep`, and `digestEq` under `PreludeMode.certifiedBlake3`. -/
def blake3ContractSrc : String :=
  "inductive Verdict : Type\n" ++
  "| reject : Verdict\n" ++
  "| accept : Verdict\n" ++
  "\n" ++
  "def checkLeaf (x : Nat) : Verdict :=\n" ++
  "  let d := Digest8.mk x 0 0 0 0 0 0 0\n" ++
  "  let h := hashLeaf33 d\n" ++
  "  let n := hashNode65 h h\n" ++
  "  let c := hashCommitE1 d h\n" ++
  "  match digestEq (merkleStep 0 h h) n with\n" ++
  "  | Bool.false => Verdict.reject\n" ++
  "  | Bool.true =>\n" ++
  "    match digestEq c (hashCommitE1 d h) with\n" ++
  "    | Bool.true => Verdict.accept\n" ++
  "    | Bool.false => Verdict.reject\n"

/-! ## Negative Control Fixtures -/

/-- Ill-typed `.ix` source (must fail closed during elaboration). -/
def illTypedSrc : String :=
  "def bad (x : Nat) : Bool := x\n"

/-- Non-standard user axiom (must be refused by `IxCK` kernel admission). -/
def customAxiomSrc : String :=
  "axiom magic : Nat\n" ++
  "def useMagic (x : Nat) : Nat := Nat.add x magic\n"

/-- Well-typed source paired with a missing target declaration name (must fail closed). -/
def missingDeclSrc : String :=
  "def ok (x : Nat) : Nat := Nat.add x 1\n"

/-! ## Strict Artifact Verification & Reporting -/

/-- Expected ABI shape checked by `verifyContractArtifact`. -/
inductive ExpectedAbi where
  | nat (arity : Nat)
  | enum (arity : Nat) (ctorCount : Nat)
  | predicate (arity : Nat)
  deriving BEq, Repr

private def shortHex (a : IxCC.Ixon.Address) : String :=
  (IxCC.Ixon.Address.toHex a).take 12 |>.toString

private def renderAbi : ContractAbi → String
  | .nat n => s!"nat({n})"
  | .enum n _ ctors _ => s!"enum({n}, {ctors.length}ct)"
  | .predicate n => s!"pred({n})"

private def assertTrue (ctx : String) (cond : Bool) (detail : String) : IO Unit :=
  if cond then pure ()
  else throw <| IO.userError s!"[FAIL] {ctx}: {detail}"

/-- Strictly validate every cryptographic digest, CertiFRI wire roundtrip, key-safety gate,
per-key tensor bound, fixed-table consistency check, and ABI expectation on `art`. -/
def verifyContractArtifact (label : String) (src : String) (art : ContractArtifact)
    (expectedAbi : ExpectedAbi) (expectedHasFixed? : Option Bool := none) : IO Unit := do
  assertTrue label (art.binding.sourceAddr == blake3Addr src.toUTF8)
    "sourceAddr mismatch with blake3Addr src.toUTF8"
  assertTrue label (art.binding.vkDigest == blake3Addr art.vkBytes)
    "vkDigest mismatch with blake3Addr vkBytes"
  assertTrue label (art.binding.packageDigest == blake3Addr art.ixaBytes)
    "packageDigest mismatch with blake3Addr ixaBytes"
  assertTrue label (art.ixeBytes.size > 0 && art.ixaBytes.size > 0 && art.vkBytes.size > 0)
    s!"empty artifact bytes (ixe={art.ixeBytes.size}, ixa={art.ixaBytes.size}, vk={art.vkBytes.size})"
  match CertiFri.P3.Wire.decodeKey art.vkBytes with
  | none => throw <| IO.userError s!"[FAIL] {label}: CertiFri.P3.Wire.decodeKey returned none"
  | some decodedKey =>
    assertTrue label (CertiFri.P3.Wire.encodeKey decodedKey == art.vkBytes)
      "decodeKey/encodeKey wire roundtrip mismatch"
    assertTrue label (KeyBridge.contractKeySafetyOk decodedKey)
      "KeyBridge.contractKeySafetyOk failed on decoded key"
  assertTrue label (KeyBridge.contractKeySafetyOk art.key)
    "KeyBridge.contractKeySafetyOk failed on art.key"
  assertTrue label (Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk art.vkBytes)
    "Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk failed"
  let noFixed := Ix.Cert.MultiStark.Pinned.noFixedOk art.key
  assertTrue label (art.binding.hasFixedTables == !noFixed)
    s!"hasFixedTables ({art.binding.hasFixedTables}) inconsistent with !noFixedOk ({!noFixed})"
  if let some expFixed := expectedHasFixed? then
    assertTrue label (art.binding.hasFixedTables == expFixed)
      s!"expected hasFixedTables={expFixed}, got {art.binding.hasFixedTables}"
  if noFixed then
    let prof := Ix.Cert.MultiStark.Pinned.aiurProfile art.key
    assertTrue label (prof.keyChecksPinnedNoFixed .binary art.key false true)
      "keyChecksPinnedNoFixed failed on table-free key"
  else
    match art.key.toPinnedSystem with
    | none => throw <| IO.userError s!"[FAIL] {label}: art.key.toPinnedSystem returned none"
    | some sys =>
      let trace := Ix.Cert.MultiStark.FixedTables.fixedTrace sys art.fixedSource.fixedTables
      assertTrue label (Ix.Cert.MultiStark.FixedTables.fixedCheckExec art.key trace)
        "FixedTables.fixedCheckExec failed on fixed-table key"
  match expectedAbi, art.binding.abi with
  | .nat expArity, .nat gotArity =>
    assertTrue label (expArity == gotArity && art.binding.arity == expArity)
      s!"expected nat({expArity}), got nat({gotArity}) (arity={art.binding.arity})"
  | .enum expArity expCtors, .enum gotArity _ ctorNames ctorAddrs =>
    assertTrue label
      (expArity == gotArity && art.binding.arity == expArity &&
       ctorNames.length == expCtors && ctorAddrs.length == expCtors)
      s!"expected enum({expArity}, {expCtors}ct), got enum({gotArity}, names={ctorNames.length}, addrs={ctorAddrs.length})"
  | .predicate expArity, .predicate gotArity =>
    assertTrue label (expArity == gotArity && art.binding.arity == expArity)
      s!"expected predicate({expArity}), got predicate({gotArity})"
  | exp, got =>
    throw <| IO.userError s!"[FAIL] {label}: expected ABI {repr exp}, got {repr got}"

private def formatRow (name : String) (art : ContractArtifact) (elapsedMs : Nat) : String :=
  let b := art.binding
  s!"| {name} | {renderAbi b.abi} | {b.hasFixedTables} | {art.ixaBytes.size} | {art.vkBytes.size} | {elapsedMs}ms | {shortHex b.sourceAddr} | {shortHex b.targetAddr} | {shortHex b.vkDigest} |"

private def runPositiveCase (label : String) (src : String) (declName : String)
    (expectedAbi : ExpectedAbi) (opts : CompileOptions := {})
    (expectedHasFixed? : Option Bool := none) : IO (ContractArtifact × String) := do
  let t0 ← IO.monoMsNow
  match compileStringToVk src declName opts with
  | .error e =>
    throw <| IO.userError s!"[FAIL] {label}: compileStringToVk unexpectedly failed: {e}"
  | .ok art =>
    let t1 ← IO.monoMsNow
    verifyContractArtifact label src art expectedAbi expectedHasFixed?
    pure (art, formatRow label art (t1 - t0))

private def runNegativeCase (label : String) (src : String) (declName : String)
    (opts : CompileOptions := {}) : IO String := do
  let t0 ← IO.monoMsNow
  match compileStringToVk src declName opts with
  | .ok art =>
    throw <| IO.userError
      s!"[FAIL] {label}: negative control unexpectedly succeeded (vkDigest={art.binding.vkDigest})"
  | .error e =>
    let t1 ← IO.monoMsNow
    let summary := (e.splitOn "\n").headD e
    pure s!"[PASS NEG] {label} ({t1 - t0}ms): rejected cleanly -> {summary}"

/-- Execute the full smart-contract smoke suite (all positive fixtures, multi-function
compilation, determinism check, and fail-closed negative controls). Throws `IO.userError`
(non-zero exit) if any assertion fails. -/
def runSmokeSuite : IO Unit := do
  let mut rows : Array String := #[]
  let mut negLogs : Array String := #[]

  -- 1. Self-contained table-free enum contract (PreludeMode.none)
  let (_, r1) ← runPositiveCase "tableFree/constTt" tableFreeContractSrc "constTt"
    (.enum 0 2) { prelude := .none } (expectedHasFixed? := some false)
  rows := rows.push r1

  -- 2. Certified Nat arithmetic
  let (_, r2) ← runPositiveCase "nat/addOne" natArithSrc "addOne" (.nat 1)
  rows := rows.push r2
  let (_, r3) ← runPositiveCase "nat/addMul" natArithSrc "addMul" (.nat 2)
  rows := rows.push r3

  -- 3. Realistic AMM constant-product swap invariant validator
  let (_, r4) ← runPositiveCase "amm/ammSwapCheck" ammSwapCheckSrc "ammSwapCheck" (.enum 5 2)
  rows := rows.push r4

  -- 4. Realistic payment channel / escrow state transition validator
  let (_, r5) ← runPositiveCase "channel/channelStep" channelStepSrc "channelStep" (.enum 7 2)
  rows := rows.push r5

  -- 5. Realistic rate-limited treasury spend validator (3-ctor enum)
  let (_, r6) ← runPositiveCase "treasury/rateLimit" rateLimitSrc "rateLimit" (.enum 3 3)
  rows := rows.push r6

  -- 6. Multi-function contract module via `compileContractFunctionsFromString`
  let t0 ← IO.monoMsNow
  match compileContractFunctionsFromString multiFnContractSrc ["calcNewReserve", "checkBalance"] with
  | .error e =>
    throw <| IO.userError s!"[FAIL] multiFn: compileContractFunctionsFromString failed: {e}"
  | .ok (fe, arts) =>
    let t1 ← IO.monoMsNow
    match arts with
    | [artReserve, artBal] =>
      verifyContractArtifact "multiFn/calcNewReserve" multiFnContractSrc artReserve (.nat 2)
      verifyContractArtifact "multiFn/checkBalance" multiFnContractSrc artBal (.enum 2 2)
      -- Shared source / syntax / Ixon environment root across both entry points
      assertTrue "multiFn" (artReserve.binding.sourceAddr == fe.sourceAddr &&
        artBal.binding.sourceAddr == fe.sourceAddr) "shared sourceAddr mismatch"
      assertTrue "multiFn" (artReserve.binding.syntaxAddr == fe.syntaxAddr &&
        artBal.binding.syntaxAddr == fe.syntaxAddr) "shared syntaxAddr mismatch"
      assertTrue "multiFn" (artReserve.binding.envRoot == fe.envRoot &&
        artBal.binding.envRoot == fe.envRoot) "shared envRoot mismatch"
      assertTrue "multiFn" (artReserve.binding.targetAddr != artBal.binding.targetAddr)
        "distinct functions unexpectedly produced identical targetAddr"
      assertTrue "multiFn" (artReserve.binding.vkDigest != artBal.binding.vkDigest)
        "distinct functions unexpectedly produced identical vkDigest"
      -- Determinism check: re-compiling `calcNewReserve` alone matches vkDigest identically
      let (artReserveSolo, _) ← runPositiveCase "multiFn/calcNewReserve(det)"
        multiFnContractSrc "calcNewReserve" (.nat 2)
      assertTrue "multiFn/determinism" (artReserve.binding.vkDigest == artReserveSolo.binding.vkDigest)
        "non-deterministic vkDigest across single vs multi-function compilation"
      assertTrue "multiFn/determinism" (artReserve.binding.targetAddr == artReserveSolo.binding.targetAddr)
        "non-deterministic targetAddr across single vs multi-function compilation"
      rows := rows.push (formatRow "multiFn/calcNewReserve" artReserve (t1 - t0))
      rows := rows.push (formatRow "multiFn/checkBalance" artBal (t1 - t0))
    | _ =>
      throw <| IO.userError s!"[FAIL] multiFn: expected 2 artifacts, got {arts.length}"

  -- 7. Certified BLAKE3-256 intrinsic-linked contract (`PreludeMode.certifiedBlake3`)
  let b3Opts : CompileOptions := { prelude := .certifiedBlake3 }
  let tB3_0 ← IO.monoMsNow
  match compileStringToCertifiedContract blake3ContractSrc "checkLeaf" b3Opts with
  | .error e =>
    throw <| IO.userError s!"[FAIL] blake3/checkLeaf: compileStringToCertifiedContract failed: {e}"
  | .ok cB3 =>
    let tB3_1 ← IO.monoMsNow
    assertTrue "blake3/checkLeaf" cB3.core.isBlake3
      "expected .blake3 linkEvidence on PreludeMode.certifiedBlake3 contract"
    for (nm, intr) in Blake3Prelude.blake3PreludeIntrinsicNames do
      let expectedAddr :=
        match Blake3Prelude.blake3PreludeIntrinsicBindings.find? (·.2 == intr) with
        | some (a, _) => a
        | none => IxCC.Ixon.Address.ofFn (fun _ => 0)
      match cB3.fe.boundIxon.getAddr? (parseDeclName nm) with
      | some rawAddr =>
        match ofRootAddr? rawAddr with
        | some gotAddr =>
          assertTrue s!"blake3/pin/{nm}" (gotAddr == expectedAddr)
            s!"pinned address mismatch for {nm}: got {gotAddr}, expected {expectedAddr}"
        | none => throw <| IO.userError s!"[FAIL] blake3/pin/{nm}: non-32-byte address"
      | none => throw <| IO.userError s!"[FAIL] blake3/pin/{nm}: missing from boundIxon"
    let artB3 := cB3.artifact
    verifyContractArtifact "blake3/checkLeaf" blake3ContractSrc artB3 (.enum 1 2)
      (expectedHasFixed? := some true)
    rows := rows.push (formatRow "blake3/checkLeaf" artB3 (tB3_1 - tB3_0))

  -- 8. Fail-closed negative controls
  negLogs := negLogs.push (← runNegativeCase "neg/illTyped" illTypedSrc "bad")
  negLogs := negLogs.push (← runNegativeCase "neg/customAxiom" customAxiomSrc "useMagic")
  negLogs := negLogs.push (← runNegativeCase "neg/missingDecl" missingDeclSrc "doesNotExist")

  IO.println "=== Certified Smart-Contract Pipeline Smoke Suite ==="
  IO.println "| Case | ABI | FixedTables | ixaB | vkB | Time | sourceAddr | targetAddr | vkDigest |"
  IO.println "| --- | --- | --- | --- | --- | --- | --- | --- | --- |"
  for r in rows do
    IO.println r
  IO.println ""
  for n in negLogs do
    IO.println n
  IO.println s!"\nALL {rows.size} POSITIVE CONTRACTS + {negLogs.size} NEGATIVE CONTROLS PASSED."

end IxCC.AiurBackend.SmartContract.Smoke

/-- Executable entry point for `lake -d IxCCAiur env lean --run IxCCAiur/IxCCAiur/SmartContract/Smoke.lean`. -/
def main : IO Unit :=
  IxCC.AiurBackend.SmartContract.Smoke.runSmokeSuite
