import IxCCAiur.IxVM.ShardFrames
import IxCCAiur.IxVM.Fixtures

/-! # Ordered replay and controls for assumed constants -/

namespace IxCCAiur.IxVM.ShardCoherence.Tests

open Ix.Kernel Wire Fixtures PartitionGlue
open _root_.Tests.Ix.Kernel.IxonFixtures

private def former : ConstantVal .anon := ⟨.role .nat, [], .sort .zero⟩
private def ctor : ConstantVal .anon := ⟨.role .natSucc, [], .sort .zero⟩
private def rule : RecRule .anon :=
  { ctor := ctor.name, nfields := 1, ctorParams := 0, fire := .plain, rhs := .sort .zero }
private def table : ProjTable .anon :=
  { structName := former.name, ctor := ctor.name, numFields := 1, numParams := 0,
    levelParams := [], structSort := .zero, bodies := #[.sort .zero], guards := [.zero], off := 0 }

#guard
  let ind : ConstantInfo .anon := .indInfo former {}
  let cons : ConstantInfo .anon := .ctorInfo ctor 0 1
  let recInfo := fun r => ConstantInfo.recInfo ⟨.role .natRec, [], .sort .zero⟩ 2 2 [r]
  let proj := ConstantInfo.projInfo table
  let cs := [ind, cons, recInfo rule, proj]
  let owner : Env .anon := ⟨cs⟩
  let ok := checkAssumed Env.empty owner
  ok cs &&
  !ok [ind, cons, recInfo rule] &&
  !ok [ind, .ctorInfo ctor 0 2, recInfo rule, proj] &&
  !ok [ind, cons, recInfo { rule with k := true }, proj] &&
  !ok [ind, cons, recInfo { rule with eta := true }, proj] &&
  !ok [ind, cons, recInfo { rule with paramsBlind := true }, proj] &&
  !ok [ind, cons, recInfo { rule with rhs := .bvar 0 }, proj] &&
  !ok [ind, cons, recInfo rule, .projInfo { table with bodies := #[.bvar 0] }] &&
  !checkAssumed ⟨[ind]⟩ owner [proj] &&
  !checkAssumed Env.empty ⟨[ind]⟩ [ind, proj]

#guard
  let before : Env .anon := ⟨[.thmInfo former (.sort .zero)]⟩
  checkAssumed Env.empty before [.thmInfo former (.bvar 0)] &&
    !checkAssumed Env.empty before [.thmInfo { former with type := .bvar 0 } (.bvar 0)]

private def tree (leaf : ByteList) : ByteList × ByteList :=
  (realBlake3 (.cons 0 leaf), .cons 226 (.cons 0 leaf))

private def leaf (frames : Frames) (raw : ByteList) : Option ShardLeafInput :=
  let bytes := byteArrayOfByteList raw
  match Ix.Claim.de bytes with
  | .error _ => none
  | .ok c => some ⟨frames.params raw, bytes, c⟩

/-- The second claim uses a separate assumption tree for the first record.
A conflicting reducibility hint can pass both leaf verifiers in isolation. -/
private def chronology : Bool := Id.run do
  let first := sealConst identity
  let second := sealConst { aliasIdentity with refs := #[realConstAddr identity] }
  let owned := tree second.1
  let asm := tree first.1
  let f : Frames := { mkStore [first, second] with trees := [owned, asm] }
  let some s1 := leaf (mkStore [first]) (checkClaim 3 emptyRoleAddr first.1) | return false
  let check := checkEnvClaim 3 emptyRoleAddr owned.1 (some asm.1)
  let some s2 := leaf f check | return false
  let some bad := leaf { f with tags := [(first.1, 2)] } check | return false
  let start := mkFEnv (Env.empty (md := .anon))
  return runVerifyOn s1.params == 1 && runVerifyOn s2.params == 1 &&
    runVerifyOn bad.params == 1 &&
    (replayShards start [s1, s2]).isSome &&
    (replayShards start [s2, s1]).isNone &&
    (replayShards start [s1, bad]).isNone

#guard chronology

end IxCCAiur.IxVM.ShardCoherence.Tests
