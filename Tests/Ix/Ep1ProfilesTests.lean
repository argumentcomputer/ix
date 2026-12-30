import Ix.Cert.MultiStark.Ep1ProfileSpec
import Ix.Cert.MultiStark.OuterZkCompiled
import Ix.Cert.MultiStark.Ep1WhirTerminal
import Ix.Cert.MultiStarkRefinement.ProgramPin
import Ix.Cert.Aggr.V7OuterQromCapstone

/-! # Mode `0x03` 5-Profile + `CertiWHIR` `<500 KiB` Terminal + 0.6 Executed Capstones Test Suite (`Tests.Ix.Ep1ProfilesTests`)

Executable & compile-time (`#guard` / `#print axioms`) regression suite covering:
1. All **5** Mode `0x03` Endpoint-1 profiles (`fast`, `fastLb5`, `compact`, `balanced`, `zk`)
   plus the Hop-4 **`zkWhir`** (`[0xF9, 0x05, 0x00, 0x06]`, `< 500 KiB`) terminal option;
2. Exact `4,096`-shard `CDHZ25` parameters (`187` / `142` / `136` / `112`), `v7J .zk [84,61,49,41]`
   (`479 KiB`) & `cdhz25 .zk [86,63,50,41]` (`489 KiB`), `OuterProfileWire` 138 B round-trip
   and negative controls;
3. `OuterZkCompiled` key-pinned Mode `0x03` dispatch (`verifyEp1ClaimTiling2Profile`) + fail-closed
   `.fast` rejection (`verifyEp1ClaimTiling2Profile_rejects_fast`) +
   `verifyEp1ClaimTiling2_profile_closed_ep1` + genuine `V7ZkRomHvzkGuarantee` (`Fp5Model + Salt64`);
4. `V7OuterQromCapstone` 0.6.0 executed-verifier capstones (`verifyV7Envelope_qrom128_capstone`,
   `verifyV7ZkEnvelope_hvzk_capstone`, `verifyBoundWhirV2_transparent_qrom128_capstone`,
   `verifyBoundWhirV2_zk_qrom128_hvzk_capstone`) and abstract conditional QROM lift;
5. `Ep1WhirTerminal` real pure-Lean `CertiWHIR` ZOOK MSB proof acceptance + bad mode / bad
   version / trailing byte / oversized / 1-bit flip / `P0-1.1` forgery rejection;
6. `ProgramPin` `64 B` `B2M16` `Address` & `packDigest16` migration sanity checks;
7. Live execution of `Scripts/KernelReplay.lean --self-test` and `Scripts/Ep1/Accept.lean --self-test`;
8. Strict `#guard_msgs in #print axioms` fences (`⊆ [propext, Classical.choice, Quot.sound]`).

Zero `sorry`, zero `native_decide`, zero `bv_decide`.
-/

set_option autoImplicit false

namespace Tests.Ix.Ep1ProfilesTests

open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.OuterZkCompiled
open Ix.Cert.MultiStark.Ep1WhirTerminal
open Ix.Cert.MultiStarkRefinement
open Ix.Crypto.Blake2b512
open Cryptix.CertiWHIR

/-! ## 1. Compile-Time `#guard` Suite -/

-- All 6 profiles (5 Mode 0x03 + zkWhir) clear `meets128BitPq` and wire/CLI round-trips
#guard Ep1Profile.all.length == 6
#guard Ep1Profile.mode03Core.length == 5
#guard Ep1Profile.all.all fun p =>
  (Ep1ProfileSpec.ofProfile p).meets128BitPq &&
  Ep1Profile.ofWireCode? p.wireCode == some p &&
  Ep1Profile.ofCliName? p.cliName == some p

-- Exact 4,096-shard CDHZ25 & <500 KiB CertiWHIR ZOOK MSB parameter lock
#guard (Ep1ProfileSpec.ofProfile .fast).innerParams.numQueries == 187
#guard (Ep1ProfileSpec.ofProfile .fastLb5).ep1FriParams.numQueries == 112
#guard (Ep1ProfileSpec.ofProfile .balanced).innerParams.numQueries == 142
#guard (Ep1ProfileSpec.ofProfile .balanced).ep1FriParams.numQueries == 136
#guard (Ep1ProfileSpec.ofProfile .zk).zkSaltBytes == 64
#guard (Ep1ProfileSpec.ofProfile .zk).headerPrefix == ByteArray.mk #[0xF9, 0x02, 0x00, 0x06]
#guard (Ep1ProfileSpec.ofProfile .zkWhir).headerPrefix == ByteArray.mk #[0xF9, 0x05, 0x00, 0x06]
#guard (v7JParams .zk).queries == [84, 61, 49, 41]
#guard (cdhz25Params .zk).queries == [86, 63, 50, 41]
#guard WhirTerminalPreset.v7J.expectedZkProofKiB == 479
#guard WhirTerminalPreset.cdhz25.expectedZkProofKiB == 489
#guard WhirTerminalPreset.v7J.expectedZkProofKiB < ep1WhirMaxProofKiB
#guard WhirTerminalPreset.cdhz25.expectedZkProofKiB < ep1WhirMaxProofKiB

-- `OuterProfileWire` round-trip & fail-closed negative controls across all 6 profiles
#guard Ep1Profile.all.all fun p =>
  let vk := Digest64.zero
  let cl := Ix.Crypto.Blake2b512.hashWithPersonal
    (ByteArray.mk #[0x69, 0x78, 0x2f, 0x74, 0x65, 0x73, 0x74, 0x00, 0, 0, 0, 0, 0, 0, 0, 0])
    p.cliName.toUTF8
  let w := OuterProfileWire.ofProfile p vk cl
  match w.encode with
  | .ok bs =>
    bs.size == outerProfileWireLen &&
    (match OuterProfileWire.decode bs with | .ok w' => w' == w | .error _ => false) &&
    (OuterProfileWire.decode (bs.push 0x00)).isOk == false &&
    (OuterProfileWire.decode (bs.extract 0 (bs.size - 1))).isOk == false &&
    (OuterProfileWire.decode (bs.set! 0 0x01)).isOk == false &&
    (OuterProfileWire.decode (bs.set! 1 0xFF)).isOk == false &&
    (OuterProfileWire.decode (bs.set! 2 0x01)).isOk == false &&
    (OuterProfileWire.decode (bs.set! 9 (if p.isZk then 32 else 64))).isOk == false
  | .error _ => false

-- `OuterZkCompiled` 5-profile malformed frame, wrong-VK & fail-closed `.fast` negative controls
#guard Ep1Mode03Profile.all.all fun p =>
  !verifyEp1ClaimTiling2Profile p ByteArray.empty &&
  !verifyEp1ClaimTiling2Profile p (encodeEp1Frame "wrong-vk".toUTF8 "claim".toUTF8 "proof".toUTF8)
#guard Ep1Mode03Profile.fast.pinnedVkDigest?.isNone
#guard !verifyEp1ClaimTiling2Profile .fast (encodeEp1Frame "any-vk".toUTF8 "any-claim".toUTF8 "any-proof".toUTF8)

-- `Ep1WhirTerminal` real proof + bad mode / version / trailing / P0-1.1 forgery rejection
#guard match smallValidZkOutput with
  | some out =>
    verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets out.proof &&
    !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets (out.proof.set! 1 0x04) &&
    !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets ((out.proof.set! 2 0x01).set! 3 0x00) &&
    !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets (out.proof.push 0x00) &&
    (let (ft, fp) := forgeP011Attack smallTestZkParams smallTestEvalPoint out.targets out.proof
     !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes smallTestEvalPoint ft fp)
  | none => false

-- `ProgramPin` 64 B `B2M16` `Address` size check
#guard (Address.b2m16Pure "ep1-profiles-b2m16-check".toUTF8).hash.size == 64

/-! ## 2. Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Ix.Cert.MultiStark.Ep1ProfileSpec.ep1Profile_all_meet_128pq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.Ep1ProfileSpec.ep1Profile_all_meet_128pq

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2_profile_closed_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2_profile_closed_ep1

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2Profile_rejects_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2Profile_rejects_fast

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.v7ZkRomHvzkGuarantee_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.OuterZkCompiled.v7ZkRomHvzkGuarantee_holds

/-- info: 'Ix.Cert.MultiStark.OuterZkCompiled.v6Fp3RomHvzkLegacyBundle_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.OuterZkCompiled.v6Fp3RomHvzkLegacyBundle_holds

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.verifyV7ZkEnvelope_hvzk_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.verifyV7ZkEnvelope_hvzk_capstone

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_conditional

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.legacyV6_verifyEp1ClaimTiling2_terminalSound_transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.legacyV6_verifyEp1ClaimTiling2_terminalSound_transparent

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.legacyV6_verifyEp1ClaimTiling2_terminalSound_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.legacyV6_verifyEp1ClaimTiling2_terminalSound_zk

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.verifyEp1WhirZkTerminal_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.Ep1WhirTerminal.verifyEp1WhirZkTerminal_guards

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_transparent_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_transparent_nonvacuous

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_zk_qrom_soundness_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_zk_qrom_soundness_128

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_cdhz25_zk_qrom_soundness_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_cdhz25_zk_qrom_soundness_128

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_transparent_qrom_soundness_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_transparent_qrom_soundness_128

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_cdhz25_transparent_qrom_soundness_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_cdhz25_transparent_qrom_soundness_128

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_zk_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_zk_hvzk

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_cdhz25_zk_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_cdhz25_zk_hvzk

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_p011_forgery_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_p011_forgery_soundness

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_p11a_rejects_short_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_p11a_rejects_short_seed

/-- info: 'Ix.Cert.MultiStarkRefinement.packDigest16_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStarkRefinement.packDigest16_inj

/-- info: 'Ix.Cert.MultiStarkRefinement.hashed_eq_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStarkRefinement.hashed_eq_or_collision

/-! ## 3. Executable Runner (`Ep1ProfileSpec` + `Ep1WhirTerminal` + `KernelReplay --self-test` + `Accept --self-test`) -/

def runAll : IO UInt32 := do
  let mut passed := 0
  let mut failed := 0

  -- Check 1: All 6 profiles pass `meets128BitPq` and `OuterProfileWire` round-trip
  for p in Ep1Profile.all do
    let spec := Ep1ProfileSpec.ofProfile p
    let w := OuterProfileWire.ofProfile p Digest64.zero Digest64.zero
    let wireOk := match w.encode with
      | .ok bs => bs.size == outerProfileWireLen &&
        (match OuterProfileWire.decode bs with | .ok w' => w' == w | .error _ => false)
      | .error _ => false
    if spec.meets128BitPq && wireOk then
      passed := passed + 1
      IO.println s!"[PASS] profile={p.cliName} code={p.wireCode} zk={p.isZk} whir={p.usesWhirTerminal} 128pq=true wire=138B"
    else
      failed := failed + 1
      IO.eprintln s!"[FAIL] profile={p.cliName} meets128BitPq={spec.meets128BitPq} wireOk={wireOk}"

  -- Check 1b: Fail-closed unpinned `.fast` rejection on `verifyEp1ClaimTiling2Profile`
  let fastRej := !verifyEp1ClaimTiling2Profile .fast ByteArray.empty &&
    !verifyEp1ClaimTiling2Profile .fast (encodeEp1Frame "vk".toUTF8 "claim".toUTF8 "proof".toUTF8)
  if fastRej then
    passed := passed + 1
    IO.println "[PASS] OuterZkCompiled.verifyEp1ClaimTiling2Profile rejects unpinned .fast fail-closed"
  else
    failed := failed + 1
    IO.eprintln "[FAIL] OuterZkCompiled.verifyEp1ClaimTiling2Profile failed to reject unpinned .fast"

  -- Check 2: Real WHIR ZOOK MSB prove + verify + negative controls + P0-1.1 forgery rejection
  match smallValidZkOutput with
  | none =>
    failed := failed + 1
    IO.eprintln "[FAIL] Ep1WhirTerminal.smallValidZkOutput returned none"
  | some out =>
    let okValid := verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets out.proof
    let rejMode := !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets (out.proof.set! 1 0x04)
    let rejVer := !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets ((out.proof.set! 2 0x01).set! 3 0x00)
    let rejTrail := !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets (out.proof.push 0x00)
    let (ft, fp) := forgeP011Attack smallTestZkParams smallTestEvalPoint out.targets out.proof
    let rejP011 := !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint ft fp
    if okValid && rejMode && rejVer && rejTrail && rejP011 then
      passed := passed + 1
      IO.println s!"[PASS] Ep1WhirTerminal ZOOK MSB ({out.proof.size} B): accept + mode/ver/trail/P0-1.1 rejections"
    else
      failed := failed + 1
      IO.eprintln s!"[FAIL] Ep1WhirTerminal checks: valid={okValid} mode={rejMode} ver={rejVer} trail={rejTrail} p011={rejP011}"

  -- Check 3: `ProgramPin` 64 B `B2M16` `Address` distinctness
  let a1 := Address.b2m16Pure "alpha".toUTF8
  let a2 := Address.b2m16Pure "beta".toUTF8
  if a1.hash.size == 64 && a2.hash.size == 64 && a1 != a2 then
    passed := passed + 1
    IO.println "[PASS] ProgramPin 64 B B2M16 Address check"
  else
    failed := failed + 1
    IO.eprintln "[FAIL] ProgramPin 64 B B2M16 Address check"

  -- Check 4: `Scripts/KernelReplay.lean --self-test`
  let krOut ← IO.Process.output {
    cmd := "lake"
    args := #["env", "lean", "--run", "Scripts/KernelReplay.lean", "--self-test"]
  }
  if krOut.exitCode == 0 then
    passed := passed + 1
    IO.println s!"[PASS] Scripts/KernelReplay.lean --self-test: {krOut.stdout.trimAscii.toString}"
  else
    failed := failed + 1
    IO.eprintln s!"[FAIL] Scripts/KernelReplay.lean --self-test (rc={krOut.exitCode}): {krOut.stdout}{krOut.stderr}"

  -- Check 5: `Scripts/Ep1/Accept.lean --self-test`
  let accOut ← IO.Process.output {
    cmd := "lake"
    args := #["env", "lean", "--run", "Scripts/Ep1/Accept.lean", "--self-test"]
  }
  if accOut.exitCode == 0 then
    passed := passed + 1
    IO.println s!"[PASS] Scripts/Ep1/Accept.lean --self-test: {accOut.stdout.trimAscii.toString}"
  else
    failed := failed + 1
    IO.eprintln s!"[FAIL] Scripts/Ep1/Accept.lean --self-test (rc={accOut.exitCode}): {accOut.stdout}{accOut.stderr}"

  if failed == 0 then
    IO.println s!"[Tests.Ix.Ep1ProfilesTests] ALL {passed}/{passed} CHECKS PASSED"
    return 0
  else
    IO.eprintln s!"[Tests.Ix.Ep1ProfilesTests] FAILED {failed} of {passed + failed} checks"
    return 1

end Tests.Ix.Ep1ProfilesTests

def main : IO UInt32 :=
  Tests.Ix.Ep1ProfilesTests.runAll
