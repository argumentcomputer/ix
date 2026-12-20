module

import Ix.Compile.BinderData
import Ix.HostAdmission.V2
public import Ix.RoleBinding.Compile
public import Ix.RoleBinding.ArtifactTiered
public import Ix.Cli.CompileCmd
public import LSpec

/-!
  Artifact role-binding compilation tests.
-/

namespace Tests.Ix.RoleCompile

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def checkArtifact (artifact : Ixon.Env) (roots : Array Address) : IO Unit := do
  IO.ofExcept (Ix.Typing.typeCheck artifact)
  let input ← IO.ofExcept ((Ix.RoleBinding.Artifact.prepareRecords artifact Ix.Typing.typingLimits).mapError toString)
  let (logical, count) ← if input.hasTier then do
      -- Selected source closures retain their original _unsafe_rec companions.
      -- Keep the logical-only refusal and check every record through the tier.
      require (!(Ix.RoleBinding.Artifact.check artifact Ix.Typing.typingLimits).isOk)
        "logical-only entry accepted a partial record"
      let receipt ← IO.ofExcept ((Ix.RoleBinding.Artifact.checkTiered artifact Ix.Typing.typingLimits).mapError toString)
      require (!receipt.tier.isEmpty) "tiered input lost its typed declarations"
      pure (receipt.logical, receipt.prepared.records.length)
    else do
      let receipt ← IO.ofExcept ((Ix.RoleBinding.Artifact.check artifact Ix.Typing.typingLimits).mapError toString)
      pure (receipt.target, receipt.prepared.records.length)
  require (count == artifact.consts.size && !logical.consts.isEmpty)
    "actual artifact checking did not cover every emitted record"
  let p := input.prepared
  let store := input.constants.foldl (fun out (a, c) => out.insert a c)
    ({} : Benchmarks.Kernel.CheckIxeStep.RecordStore)
  let setup := Benchmarks.Kernel.CheckIxeStep.setup store (artifact.blobs[·]?) p.table p.pre p.hints.lookup
  for address in roots do
    let key ← IO.ofExcept ((setup.cx.keyAt address).mapError reprStr)
    require (logical.find? key).isSome "a requested safe root was not installed in the logical environment"

/-- Rehash Color and all dependent records, preserving the binder sections
and role binding. The forged index count must reach G1 through authenticated bytes. -/
private def forgedColor (artifact : Ixon.Env) : Except String Ixon.Env := do
  let some color := artifact.named[Ix.Name.fromLeanName `Color]? | throw "missing Color"
  let some projection := artifact.getConst? color.addr | throw "missing Color projection"
  let .iPrj ip := projection.info | throw "expected an inductive projection for Color"
  let some owner := artifact.getConst? ip.block | throw "missing Color block"
  let .muts #[.indc ind] := owner.info | throw "expected one inductive in Color's block"
  unless ind.indices == 0 do throw "expected Color to have no indices"
  let changed := { owner with info := .muts #[.indc { ind with indices := 1 }] }
  let records ← Ix.Compile.BinderData.recordsOf artifact
  let sections := records.foldl (init := ({} : Std.HashMap Address (Array Ixon.BinderBlock)))
    fun m (a, c) => m.insert a c.binders
  let forged := records.map fun (a, c) => (a, if a == ip.block then changed else c)
  let (env, _) ← Ix.Compile.BinderData.readdress artifact forged sections
  let loaded ← Ixon.deEnvVerifiedForVerify (← Ixon.serEnv env)
  unless loaded.roleBinding == artifact.roleBinding && loaded.consts.size == artifact.consts.size do
    throw "forging Color changed the role binding or record count"
  unless !loaded.consts.contains ip.block &&
      loaded.consts.contains (Address.admissionHash (Ixon.serConstant changed)) do
    throw "forged Color did not replace the original block"
  return loaded

private def checkForgedColor (artifact : Ixon.Env) : IO Unit := do
  let forged ← IO.ofExcept (forgedColor artifact)
  let expected := "G1: inductive record: index count differs from Lean's"
  match Ix.RoleBinding.Artifact.checkTiered forged Ix.Typing.typingLimits with
  | .error (.admission (.entry (.kernel (.invalid reason) _))) =>
    let reason := reason.render toString
    require (reason == expected) s!"wrong kernel refusal for forged Color: {reason}"
  | .error e => throw (IO.userError s!"forged Color did not reach G1: {e}")
  | .ok _ => throw (IO.userError "artifact admission accepted forged Color")
  match Ix.Typing.typeCheck forged with
  | .error e => require (e.endsWith s!"invalid: {expected}") s!"wrong typing refusal for forged Color: {e}"
  | .ok _ => throw (IO.userError "typing accepted forged Color")

/-- A zero-member container has a canonical wire encoding, but cannot supply a
declaration for an authenticated main. Its read position is in the logical partition. -/
private def checkEmptyMutual (artifact : Ixon.Env) : IO Unit := do
  let limits := Ix.Typing.typingLimits
  let input ← IO.ofExcept ((Ix.RoleBinding.Artifact.prepareRecords artifact limits).mapError toString)
  let (_, tier) := Ix.Kernel.Admission.partitionTier input.constants
  require (!tier.isEmpty) "expected a tiered artifact"
  let omitted := tier.foldl (init := ({} : Std.HashSet Address)) fun s (_, a, _) => s.insert a
  let logical := { artifact with
    consts := artifact.consts.filter fun a _ => !omitted.contains a
    anonHints := artifact.anonHints.filter fun a _ => !omitted.contains a }
  let c : Ixon.Constant := ⟨.muts #[], #[], #[], #[], #[]⟩
  let body := Ixon.LazyConstant.ofConstant c
  let address := Address.admissionHash body.rawBytes
  let checker := Address.admissionHash "empty mutual fixture".toUTF8
  for (hasTier, base) in [(false, logical), (true, artifact)] do
    require (Ix.HostAdmission.certify base limits).isOk "honest control failed admission"
    let changed := { base with consts := base.consts.insert address body, main := some address }
    let bytes ← IO.ofExcept (Ixon.serEnv changed)
    let loaded ← IO.ofExcept (Ixon.deEnvVerifiedForVerify bytes)
    require (loaded.roleBinding == base.roleBinding && loaded.main == some address &&
      loaded.consts.size == base.consts.size + 1 && loaded.getConst? address == some c)
      "empty mutual fixture lost its authenticated record, main or binding"
    let batch ← IO.ofExcept ((Ix.RoleBinding.Artifact.prepareRecords loaded limits).mapError toString)
    require (batch.hasTier == hasTier) "empty mutual fixture changed admission route"
    let some index := (Ix.Kernel.Admission.partitionTier batch.constants).1.findIdx? (·.1 == address)
      | throw (IO.userError "empty mutual block missing from logical input")
    let refused := fun (version : String) (err : Ix.HostAdmission.Error) => do
      match err with
      | .preparation (.admission (.read i (.malformed msg))) =>
        require (!hasTier && i == index && msg == "empty mutual block") s!"{version}: {err}"
      | .tiered (.preparation (.admission (.read i (.malformed msg)))) =>
        require (hasTier && i == index && msg == "empty mutual block") s!"{version}: {err}"
      | _ => throw (IO.userError s!"{version}: wrong empty mutual refusal: {err}")
    match Ix.HostAdmission.certify loaded limits with
    | .ok _ => throw (IO.userError "v1 admitted an empty mutual block")
    | .error e => refused "v1" e
    match Ix.HostAdmission.V2.issue checker loaded limits with
    | .ok _ => throw (IO.userError "v2 admitted an empty mutual block")
    | .error e => refused "v2" e

private def checkConditionalJson (ix dir : System.FilePath) (artifact : Ixon.Env) : IO Unit := do
  let axiomRecord : Ixon.Constant := ⟨.axio ⟨false, 0, .sort 0⟩, #[], #[], #[.zero], #[]⟩
  let body := Ixon.LazyConstant.ofConstant axiomRecord
  let addr := Address.admissionHash body.rawBytes
  require (!artifact.consts.contains addr) "user axiom already present"
  let path := dir / "conditional.ixe"
  IO.FS.writeBinFile path (← IO.ofExcept (Ixon.serEnv { artifact with
    consts := artifact.consts.insert addr body }))
  let result ← IO.Process.output {
    cmd := ix.toString, args := #["check", "kernel", path.toString, "--allow-user-axioms", "--json"] }
  require (result.exitCode == 5) s!"expected conditional admission, got {result.exitCode}"
  let row ← IO.ofExcept (Lean.Json.parse result.stdout)
  require ((← IO.ofExcept (row.getObjValAs? String "status")) == "conditional" &&
    (← IO.ofExcept (row.getObjValAs? Nat "exitCode")) == result.exitCode.toNat &&
    (← IO.ofExcept (row.getObjValAs? Bool "admitted")) == false &&
    (← IO.ofExcept (row.getObjVal? "hostStatement")) == .null &&
    (← IO.ofExcept (row.getObjValAs? (Array String) "conditionalOn")) == #[toString addr])
    "conditional JSON must name the user axiom and withhold unconditional admission"

private def check : IO Bool := IO.FS.withTempDir fun dir => do
  let executable ← IO.FS.realPath ".lake/build/bin/ix"
  for fixture in ["RoleCompileProof", "RoleCompileStructural"] do
    let path := dir / s!"{fixture}.ixe"
    let source := s!"Tests/Fixtures/{fixture}.lean"
    let result ← IO.Process.output {
      cmd := executable.toString
      args := #["compile", source, "--local", "--no-equations", "--workers", "4", "--out", path.toString]
      env := #[("LD_LIBRARY_PATH", none)]
    }
    require (result.exitCode == 0) s!"actual artifact compilation failed:\n{result.stdout}\n{result.stderr}"
    let bytes ← IO.FS.readBinFile path
    let artifact ← IO.ofExcept (Ixon.deEnv bytes)
    require (bytes[0]? == some 0xE5 && artifact.roleBinding.isSome) "production output has no v5 binding"
    require ((← Ix.Cli.publishedEnvelopeVersion true path) == some 5) "published envelope report lost v5"
    let names := if fixture == "RoleCompileProof" then #[`artifactQuotient]
      else #[`artifactIncrement, `artifactLabel, `Color]
    let roots ← names.mapM fun name => do
      let some named := artifact.named[Ix.Name.fromLeanName name]?
        | throw (IO.userError s!"original requested name disappeared: {name}")
      pure named.addr
    checkArtifact artifact roots
    let anonymous ← IO.ofExcept (Ixon.deEnvAnon bytes)
    checkArtifact anonymous roots
    if fixture == "RoleCompileStructural" then
      checkConditionalJson executable dir artifact
      checkForgedColor artifact
      checkEmptyMutual (← IO.ofExcept (Ixon.deEnvVerifiedForVerify bytes))
    let some raw := artifact.roleBinding | throw (IO.userError "missing emitted binding")
    let table ← IO.ofExcept ((Ix.Kernel.Admission.admitBinding Address.admissionHash
      ⟨raw.address, raw.bytes⟩).mapError fun e => toString (Ix.Kernel.Admission.Error.binding e))
    if fixture == "RoleCompileProof" then
      let entries := ((table.evidence.find? (·.1 == .natDiv)).map (·.2)).getD #[]
      require (entries.size == 3 && entries.all (fun | .proof _ => true | _ => false))
        "Nat.div output did not carry its three actual proof records"
      require (artifact.named.contains (Ix.Name.fromLeanName `Nat.div.go._unsafe_rec))
        "the original partial companion was removed to make logical-only checking pass"
      for anon in [false, true] do
        let outPath := dir / (if anon then "cert-anon.ixe" else "cert-named.ixe")
        -- `--no-equations`: the named bytes are compared with `compile-lean`'s, which realizes no
        -- equations.
        let args := #["compile", source, "--local", "--no-build", "--no-equations", "--out",
          outPath.toString]
        let result ← IO.Process.output {
          cmd := executable.toString
          args := if anon then args.push "--anon" else args
        }
        require (result.exitCode == 0) s!"production artifact failed:\n{result.stdout}\n{result.stderr}"
        let outBytes ← IO.FS.readBinFile outPath
        let outArtifact ← IO.ofExcept (Ixon.deEnv outBytes)
        checkArtifact outArtifact roots
        if anon then
          -- The wire grammar always carries the anonymous name at index zero.
          let onlyAnonymous := outArtifact.names.size == 1 && outArtifact.names.toList.all
            (fun (_, name) => match name with | .anonymous _ => true | _ => false)
          require (outArtifact.named.isEmpty && onlyAnonymous && outArtifact.comms.isEmpty)
            "strict anonymous publication retained named metadata"
        else
          require (outBytes == bytes)
            s!"named publication differs from compile-lean: {outBytes.size} versus {bytes.size} bytes"
    IO.println s!"artifact compilation: {fixture}, {artifact.consts.size} records, {bytes.size} bytes, logical roots checked, all records covered and bytes aligned"
  let empty ← Lean.mkEmptyEnvironment
  require (!(Ix.RoleBinding.Compile.supportInput empty {}).isOk)
    "missing actual prelude source was silently replaced"
  let refused ← try
    let _ ← Ix.RoleBinding.Compile.finalize (fun _ _ => pure {}) empty (pure empty)
      (Ix.Compile.CompileInput.plain []) {} Ix.Typing.typingLimits
    pure false
  catch _ => pure true
  require refused "missing source unexpectedly finalized"
  -- Support may not change a reducibility hint the original stores, and the finalized
  -- artifact keeps the original's hints.
  let a := Address.blake3 (ByteArray.mk #[1])
  let hinted (h : Lean.ReducibilityHints) : Ixon.Env := { anonHints := ({} : Std.HashMap _ _).insert a h }
  let original := hinted (.regular 1)
  require (!(Ix.RoleBinding.Compile.mergeSupport Ix.Typing.typingLimits original (hinted .opaque)).isOk)
    "a support hint that changes the original's hint was merged"
  match Ix.RoleBinding.Compile.mergeSupport Ix.Typing.typingLimits original (hinted (.regular 5)) with
  | .ok merged =>
    require (merged.anonHints[a]? == some (.regular 1)) "the original's hint was not kept"
  | .error e => throw (IO.userError s!"a support hint that keeps the original's was refused: {e}")
  require (Ix.RoleBinding.Compile.checkFinalized original original).isOk
    "an unchanged artifact failed the finalized-artifact check"
  require (!(Ix.RoleBinding.Compile.checkFinalized original (hinted .opaque)).isOk)
    "a changed hint passed the finalized-artifact check"
  return true

public def suite : LSpec.Spec :=
  it "production artifact bindings: source certificates, both compilers and certified checking" do
    let ok ← check
    LSpec.expect ok

end Tests.Ix.RoleCompile
