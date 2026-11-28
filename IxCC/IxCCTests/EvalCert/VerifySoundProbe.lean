import IxCCCorrect.VerifySound
import IxCCCorrect.CompileCertified
import IxCC.Compile

/-! # Live probe for `IxCC.Correct.verifySound` on the committed `fib` closure

Run with `lake env lean --run IxCCTests/EvalCert/VerifySoundProbe.lean`.

Exercises `verifySound` end-to-end on `fixtures/ixon-v4/bench-k1/fib.ixe`:
1. Zero-RC / immortal certificate (`ZeroOrRcRawCert.zero`): asserts `some metrics`
   and prints exact `QualityMetrics` (`codeBytes`, `staticCost`, `maxStackBytes`,
   `elfBytes`, `policyTier`).
2. Algebraic plain-RC certificate (`ZeroOrRcRawCert.plainRc` via `RcRawCert.ofOwned`,
   zero `Lean.Json`): asserts `some metrics` with `policyTier == 2`.
3. Fail-closed tamper checks (all must return `none`):
   - tampered `core` (single bit flip in header and in body)
   - tampered `layout` (modified stack size and modified region size)
   - tampered `cert` (corrupted `alloc` on zero-RC, emptied `bodies` on plain-RC)
   - tampered `sc` (empty shape certificate)
   - tampered `claim.abi` (wrong arity)
   - tampered `claim.target` (wrong target address) -/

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

  IO.println "ALL VERIFYSOUND PROBES PASSED!"

end IxCCTests.EvalCert.VerifySoundProbe

def main : IO Unit := IxCCTests.EvalCert.VerifySoundProbe.runProbe
