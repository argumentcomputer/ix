import IxCCAiur.IxVM.ShardEnvironment
import IxCCAiur.IxVM.ShardCoherenceTests

/-! # Authenticated subject trees, execution order and claim policy -/

namespace IxCCAiur.IxVM.ShardCoherence.ManifestTests

open Ix.Kernel Wire WireLift Fixtures PartitionGlue
open _root_.Tests.Ix.Kernel.IxonFixtures

private def first := realConstAddr identity
private def secondRecord := { aliasIdentity with refs := #[first] }
private def second := realConstAddr secondRecord
private def ctx : Ix.ClaimContext :=
  ⟨addressOfDigestWords specDigestWords, addressOfByteList emptyRoleAddr, none, false, false⟩

private def leafRoot (a : Address) := addressOfDigestWords (hashLeaf33Pure (digestWordsOfAddress a))

private def single (a : Address) : ByteList × ByteList :=
  (byteListOfAddress (leafRoot a), byteListOfByteArray (Ix.AssumptionTree.leaf a).ser)

private def frame (context : Ix.ClaimContext) (owner : Bool) : ShardLeafInput :=
  let claim := Ix.Claim.checkEnv context (leafRoot (if owner then first else second))
    (if owner then none else some (leafRoot first))
  let store := { mkStore [sealConst identity, sealConst secondRecord] with
    trees := [single first, single second] }
  ⟨store.params (byteListOfByteArray claim.ser), claim.ser, claim⟩

private def manifest : Manifest :=
  let root := addressOfDigestWords (hashNode65Pure
    (digestWordsOfAddress (leafRoot first)) (digestWordsOfAddress (leafRoot second)))
  { ctx, root, claim := (Ix.Claim.checkEnv ctx root none).ser
    tree := (Ix.AssumptionTree.node (.leaf first) (.leaf second)).ser
    expected := [second, first], assumeBinding := false }

#guard
  let a := frame ctx true
  let b := frame ctx false
  let ok := checkManifest manifest
  runVerifyOn a.params == 1 && runVerifyOn b.params == 1 &&
    (replayShards (mkFEnv Env.empty) [a, b]).isSome &&
    ok [a, b] && !ok [b, a] && !ok [a] && !ok [a, a, b] &&
    !ok [a, frame { ctx with bindingAssumed := true } false] &&
    !ok [a, frame { ctx with literalClass := true } false] &&
    !ok [a, frame { ctx with spec := first } false] &&
    !ok [a, frame { ctx with binding := second } false] &&
    !ok [a, frame { ctx with axioms := some (leafRoot first) } false] &&
    !ok [a, { b with params := { b.params with trees := [wordEntry (single second)] } }]

#guard
  let ss := [frame ctx true, frame ctx false]
  let root := manifest.root
  let withPolicy := { ctx with bindingAssumed := true }
  !checkManifest { manifest with expected := [first] } ss &&
    !checkManifest { manifest with expected := [first, first, second] } ss &&
    !checkManifest { manifest with expected := [first, ctx.spec] } ss &&
    !checkManifest { manifest with tree := (Ix.AssumptionTree.leaf first).ser } ss &&
    !checkManifest { manifest with claim := (Ix.Claim.checkEnv ctx root (some root)).ser } ss &&
    !checkManifest { manifest with
      ctx := withPolicy
      claim := (Ix.Claim.checkEnv withPolicy root none).ser } ss &&
    checkManifest { manifest with assumeBinding := true }
      [frame withPolicy true, frame withPolicy false]

/-- A replay must compare the caller's raw bytes even if a decoded cache
entry, the address and the claimed window length all look plausible. -/
private def windowEnv (cell : Ixon.LazyConstant) : Ixon.Env :=
  { consts := ({} : Std.HashMap Address Ixon.LazyConstant).insert first cell }

#guard
  let c := Ixon.LazyConstant.ofConstant identity
  let p := (frame ctx true).params
  let env := windowEnv c
  let moved := windowEnv { c with off := 1 }
  let different := windowEnv { (Ixon.LazyConstant.ofConstant secondRecord) with cache := some identity }
  let duplicate := { p with consts := p.consts ++ [(digestWordsOfAddress first, .nil)] }
  validWindows env && matchesRecords env p && !validWindows moved &&
    validWindows different && !matchesRecords different p && !matchesRecords env duplicate

#guard
  let cBytes := Ixon.serConstant identity
  let env := { windowEnv (.ofConstant identity) with blobs := ({} : Std.HashMap Address ByteArray).insert first cBytes }
  let p := (frame ctx true).params
  let d := digestWordsOfAddress first
  matchesRecords env { p with blobs := [(d, byteListOfByteArray cBytes)] } &&
    !matchesRecords env { p with blobs := [(d, .nil)] }

#guard
  match inputBinding {} with
  | none => false
  | some table =>
    let b := table.address
    let row := (digestWordsOfAddress b, byteListOfByteArray table.bytes)
    let p : VerifyParams := { claim := .nil, roles := [row] }
    let leaf := frame ctx true
    let explicit : Ixon.Env := { roleBinding := some ⟨b, table.bytes⟩ }
    let malformed : Ixon.Env := { roleBinding := some ⟨b, .empty⟩ }
    checkReplayRoles {} b p [{ leaf with params := p }] &&
      checkReplayRoles explicit b p [{ leaf with params := p }] &&
      !checkReplayRoles malformed b p [] &&
      !checkReplayRoles explicit first p [] &&
      !checkReplayRoles explicit b { p with roles := [] } [] &&
      !checkReplayRoles explicit b p [leaf]

end IxCCAiur.IxVM.ShardCoherence.ManifestTests
