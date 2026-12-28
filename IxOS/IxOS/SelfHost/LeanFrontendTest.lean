import IxOS.SelfHost.LiteWire
import IxOS.SelfHost.IxeEmit
import IxOS.SelfHost.StageLeanParse
import IxOS.SelfHost.StageLeanElab
import IxOS.SelfHost.StageIxeEmit
import IxCK.Kernel.Ixon.RoleTable
import IxCC.Ixon.V3.Env

/-!
# Self-Hosted Lean Frontend Verification & Axiom Fences (`LeanFrontendTest.lean`)

Verifies:
1. Every core role index emitted by `IxeEmit` matches `Ix.Kernel.Role.idx` (`specVersion = 4`).
2. End-to-end `StageLeanParse → StageLeanElab → StageIxeEmit` produces a canonical `.ixe`
   format-5 (`0xE5`) envelope accepted by BOTH `IxCC.Ixon.V3.decodeAnonymousEnv` AND
   `Ix.Kernel.RoleTable.ofBytes` + `Ix.Kernel.RoleTable.check`.
3. Every self-hosted Lean frontend module and theorem depends exclusively on standard Lean
   axioms (`[propext, Classical.choice, Quot.sound]` or none).
-/

set_option autoImplicit false

namespace IxOS.SelfHost.LeanFrontendTest

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.LiteWire
open IxOS.SelfHost.IxeEmit
open IxOS.SelfHost.StageLeanParse
open IxOS.SelfHost.StageLeanElab
open IxOS.SelfHost.StageIxeEmit

/-! ## 1. Compile-Time `IxCK` Role-Index Pin Guards -/

#guard Ix.Kernel.specVersion == 4
#guard Ix.Kernel.Role.nat.idx == 0
#guard Ix.Kernel.Role.natZero.idx == 1
#guard Ix.Kernel.Role.natSucc.idx == 2
#guard Ix.Kernel.Role.natRec.idx == 3
#guard Ix.Kernel.Role.bool.idx == 4
#guard Ix.Kernel.Role.boolFalse.idx == 5
#guard Ix.Kernel.Role.boolTrue.idx == 6
#guard Ix.Kernel.Role.boolRec.idx == 7
#guard Ix.Kernel.Role.eq.idx == 8
#guard Ix.Kernel.Role.eqRefl.idx == 9
#guard Ix.Kernel.Role.eqRec.idx == 10
#guard Ix.Kernel.Role.punit.idx == 11
#guard Ix.Kernel.Role.punitUnit.idx == 12
#guard Ix.Kernel.Role.punitRec.idx == 13
#guard Ix.Kernel.Role.empty.idx == 14
#guard Ix.Kernel.Role.emptyRec.idx == 15
#guard Ix.Kernel.Role.false.idx == 16
#guard Ix.Kernel.Role.falseRec.idx == 17
#guard Ix.Kernel.Role.true.idx == 18
#guard Ix.Kernel.Role.trueIntro.idx == 19
#guard Ix.Kernel.Role.and.idx == 20
#guard Ix.Kernel.Role.andIntro.idx == 21
#guard Ix.Kernel.Role.andRec.idx == 22
#guard Ix.Kernel.Role.iff.idx == 23
#guard Ix.Kernel.Role.iffIntro.idx == 24
#guard Ix.Kernel.Role.iffRec.idx == 25
#guard Ix.Kernel.Role.list.idx == 29
#guard Ix.Kernel.Role.listNil.idx == 30
#guard Ix.Kernel.Role.listCons.idx == 31
#guard Ix.Kernel.Role.natPred.idx == 41
#guard Ix.Kernel.Role.natAdd.idx == 42
#guard Ix.Kernel.Role.natSub.idx == 43
#guard Ix.Kernel.Role.natMul.idx == 44
#guard Ix.Kernel.Role.natPow.idx == 45
#guard Ix.Kernel.Role.natBeq.idx == 46
#guard Ix.Kernel.Role.natBle.idx == 47

/-! ## 2. Axiom Fences (Standard Axioms Only) -/

/--
info: 'IxOS.SelfHost.IxeEmit.digestWordsOfIxAddr_ixAddrOfDigestWords_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.IxeEmit.digestWordsOfIxAddr_ixAddrOfDigestWords_zero

/--
info: 'IxOS.SelfHost.IxeEmit.pushTagN0_small_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.IxeEmit.pushTagN0_small_size

/--
info: 'IxOS.SelfHost.LiteWire.encodeLiteEnvWire' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.LiteWire.encodeLiteEnvWire

/--
info: 'IxOS.SelfHost.LiteWire.decodeLiteEnvWire' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.LiteWire.decodeLiteEnvWire

/--
info: 'IxOS.SelfHost.StageLeanParse.stageLeanParseRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.StageLeanParse.stageLeanParseRun

/--
info: 'IxOS.SelfHost.StageLeanElab.stageLeanElabRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.StageLeanElab.stageLeanElabRun

/--
info: 'IxOS.SelfHost.StageIxeEmit.stageIxeEmitRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.SelfHost.StageIxeEmit.stageIxeEmitRun

/-! ## 3. Runtime `IxCC.Ixon.V3` + `IxCK.Kernel.RoleTable.check` Integration Check -/

private def parseStageResp (b : ByteArray) : Except String (Nat × String × ByteArray) := do
  if b.size < 5 then throw "short stage response"
  let rc := (b.get! 0).toNat
  let some mLen := readU32LE b 1 | throw "bad msgLen"
  let msg := (String.fromUTF8? (b.extract 5 (5 + mLen))).getD ""
  pure (rc, msg, b.extract (5 + mLen) b.size)

def runCheck : IO Unit := do
  let src :=
    "inductive Box where | mk (n : Nat) : Box\n" ++
    "theorem add_ok : Eq (2 + 3) 5 := by rfl\n" ++
    "def entry : Nat := 7 * 6\n"
  let mainNm := "entry".toUTF8
  let srcBytes := src.toUTF8
  let req0 := ((wEmpty (3 + mainNm.size + srcBytes.size)).push 3) -- prelude + strict
  let req0 := (req0.push (UInt8.ofNat (mainNm.size % 256))).push (UInt8.ofNat (mainNm.size / 256))
  let req0 := wAppend (wAppend req0 mainNm) srcBytes
  let (rc0, msg0, stxPay) ← IO.ofExcept (parseStageResp (stageLeanParseRun req0))
  if rc0 != 0 then throw (IO.userError s!"F0 failed: {msg0}")
  let (rc1, msg1, litePay) ← IO.ofExcept (parseStageResp (stageLeanElabRun stxPay))
  if rc1 != 0 then throw (IO.userError s!"F1 failed: {msg1}")
  let (rc2, msg2, ixeBytes) ← IO.ofExcept (parseStageResp (stageIxeEmitRun litePay))
  if rc2 != 0 then throw (IO.userError s!"F2 failed: {msg2}")
  let env ← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv ixeBytes)
  let some bd := env.binding
    | throw (IO.userError "expected role-bound 0xE5 .ixe envelope")
  let some rt := Ix.Kernel.RoleTable.ofBytes bd.bytes
    | throw (IO.userError "IxCK RoleTable.ofBytes rejected emitted role binding")
  match rt.check with
  | .error e => throw (IO.userError s!"IxCK RoleTable.check rejected emitted role binding: {e}")
  | .ok () =>
    IO.println s!"PASS LeanFrontendTest: {msg0} | {msg1} | {msg2} | RoleTable.check OK (roles={rt.bound.size}, evs={rt.evidence.size})"

end IxOS.SelfHost.LeanFrontendTest

def main : IO Unit := IxOS.SelfHost.LeanFrontendTest.runCheck
