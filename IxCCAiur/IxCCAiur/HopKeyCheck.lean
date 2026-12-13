import IxCCAiur.CompilerCli
import Ix.Cert.ProgramBridge.Tiling2Run.Link
import Ix.Cert.ProgramBridge.Tiling2Run.Request
import Ix.Address

namespace IxCC.AiurBackend.HopKeyCheck

open Ix.Cert.ProgramBridge

/-- Check the sizing input and serialized verifier key against the module program produced
by IxCC. The fixed bytes use the verifier's padded trace encoding. -/
def check (linked : Driver.TypedLinked) (config : Aiur.Optimized.Config)
    (logBlowup : Nat) (compiled : Driver.Compiled) (input vk fixed : ByteArray) :
    IO Lean.Json := do
  let (params, pkg, key) ← IO.ofExcept do
    let some inputText := String.fromUTF8? input | throw "invalid UTF-8 in tiling input"
    let j ← Lean.Json.parse inputText
    let digest ← j.getObjValAs? String "artifact_blake3"
    unless digest == compiled.digest.toHex do
      throw s!"tiling input names package {digest}, compiled package is {compiled.digest.toHex}"
    let params ← Tiling2Layout.parseParams j
    let entry ← match j.getObjVal? "entry" with
      | .ok value => value.getStr?
      | .error _ =>
        match params.circuits.head? with
        | some spec => pure spec.chip
        | none => throw "no entry circuit"
    unless entry == linked.entry do
      throw s!"layout entry {entry} differs from the compiled public entry {linked.entry}"
    let pkg ← Aiur.Tiling.Ixa.decodePackage (F := Driver.F) Aiur.Library.U32.Goldilocks.modulus
      compiled.bytes
    let some key := CertiFri.P3.Wire.decodeKey vk | throw "invalid Protocol v6 verifier key"
    return (params, pkg, key)
  let toSys := if key.params.stage1Pinning then CertiFri.P3.Wire.Key.toPinnedSystem
    else CertiFri.P3.Wire.Key.toSystem
  let planner := exportPlanner linked.prepared pkg.groups.toList (fun _ => true)
  IO.eprintln "tiling2 link: replaying the compiled program"
  let core ← IO.ofExcept (buildTiling2CoreWith linked.prepared config true logBlowup planner)
  let callables := pkg.callables.toList
  IO.eprintln "tiling2 link: checking the reconstructed layout"
  let B ← IO.ofExcept (Tiling2HopLink.layoutForKey toSys core callables params vk)
  let mapClaims := (Aiur.Optimized.Depth.system core.cfg core.prepared.system).mapClaims
  unless Tiling2Layout.layoutChecksB B core.plan.singles mapClaims callables.idxOf ZMod.val do
    throw <| IO.userError "tiling2 link: reconstructed layout failed its checks"
  IO.eprintln "tiling2 link: checking the key circuits and their fixed columns"
  unless Tiling2HopLink.keyBytesB toSys core.plan callables.idxOf B vk fixed do
    throw <| IO.userError "tiling2 link: key circuits or padded fixed columns differ"
  let some chip := pkg.chips.find? (·.name == linked.entry)
    | throw <| IO.userError s!"missing compiled entry circuit {linked.entry}"
  let system := B.S core.plan.singles callables.idxOf ZMod.val
  let publicWords := chip.inputs.length + chip.output.length
  let request : List Driver.F := (Aiur.Tiling.Bridge.CALL : Driver.F) ::
    (pkg.idOf linked.entry : Driver.F) :: List.replicate publicWords 0
  let part := Aiur.Tiling.Part.request B.width request
  unless part.checkRequest system.system request && system.checkRequest2 part do
    throw <| IO.userError "tiling2 link: public entry request failed its layout checks"
  let rows := if part.chunks.isEmpty then [system.encode2 part.tuple]
    else (List.range part.chunks.length).map fun i => system.encode2 (part.chunkTuple i)
  let template := (rows.map fun row => (row.map ZMod.val).toArray).toArray
  unless Tiling2Layout.checkRequestTemplate system (pkg.idOf linked.entry) publicWords B.width template do
    throw <| IO.userError "tiling2 link: claim template does not match the public entry bus"
  return Lean.Json.mkObj [
    ("entry", Lean.toJson linked.entry), ("public_words", Lean.toJson publicWords),
    ("shard_width", Lean.toJson B.width), ("request_template", Lean.toJson template)]

def attest : Main.Tiling2Check := fun linked config logBlowup compiled files => do
  let input ← IO.FS.readBinFile files.layout
  let vk ← IO.FS.readBinFile files.vk
  let fixed ← IO.FS.readBinFile files.fixedTrace
  let claims ← check linked config logBlowup compiled input vk fixed
  IO.println "tiling2 link checked against compiled program and padded fixed columns"
  return Lean.Json.mkObj [
    ("claim_shape", claims),
    ("package_blake3", Lean.toJson compiled.digest.toHex),
    ("layout_input_blake3", Lean.toJson (toString (_root_.Address.blake3 input))),
    ("vk_blake3", Lean.toJson (toString (_root_.Address.blake3 vk))),
    ("fixed_trace_blake3", Lean.toJson (toString (_root_.Address.blake3 fixed)))]

end IxCC.AiurBackend.HopKeyCheck
