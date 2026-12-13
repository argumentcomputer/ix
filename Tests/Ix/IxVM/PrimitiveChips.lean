import Tests.Ix.IxVM.Harness
import Tests.Ix.Kernel.SourceIngressCompare

/-! # Primitive chip coverage on the pinned IxVM-C package

Lean checks the literal equations below with definitional equality. IxCK checks
the same declarations in Ixon. The compiled circuit receives one theorem per
shard with the primitive binding assumed for arithmetic and string operations.
The standalone multi-chunk literal shards check the binding directly.
Unfolding the implementations could prove these equations without ever calling
their chips. Require positive memo rows for each chip in its own family shard.
-/

namespace Tests.Ix.IxVM.PrimitiveChips

open IxVM.ClaimHarness

theorem integers :
    Int.add (-20) 3 = -17 ∧ Int.sub (-20) 3 = -23 ∧
    Int.mul (-20) 3 = -60 ∧ Int.neg (-20) = 20 ∧
    Int.natAbs (-20) = 20 ∧ Int.pow (-20) 3 = -8000 ∧
    Int.ediv (-20) 3 = -7 ∧ Int.emod (-20) 3 = 1 ∧
    Int.bdiv (-20) 3 = -7 ∧ Int.bmod (-20) 3 = 1 := by
  repeat' constructor

theorem bits :
    BitVec.toNat (BitVec.ofNat 9 1027) = 3 ∧
    BitVec.ult (BitVec.ofNat 9 1027) (BitVec.ofNat 9 33) = true := by
  exact ⟨rfl, rfl⟩

theorem strings :
    String.append "a" "β" = "aβ" ∧ "aβ".utf8ByteSize = 3 ∧
    "".back = default ∧ String.ofList ['a', 'β', '中', '🙂'] = "aβ中🙂" ∧
    @decide ("aβ" = "aβ") (String.decEq "aβ" "aβ") = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Generate a literal spanning three complete BLAKE3 chunks plus one byte.
local macro "longBlob" : term => pure (Lean.Syntax.mkStrLit (String.ofList (List.replicate 3073 'x')))

theorem chunks : longBlob = longBlob := rfl
local macro "blobNat" : term => pure (Lean.Syntax.mkNumLit (toString (2 ^ 24576 : Nat)))
theorem chunksNat : blobNat = blobNat := rfl

private def expected : List (Lean.Name × List String) := [
  (``integers, ["int_add", "int_sub", "int_mul", "int_neg", "int_nat_abs", "int_pow",
    "int_ediv", "int_emod", "int_bdiv", "int_bmod"]),
  (``bits, ["bitvec_to_nat", "bitvec_ult"]),
  (``strings, ["bytestream_concat", "bytestream_len", "utf8_last_codepoint",
    "utf8_encode_prepend", "bytestream_eq"]),
  (``chunks, []), (``chunksNat, [])]

private def checkCalls (stats : Lean.Json) : Except String Unit := do
  for (name, chips) in expected do
    let rows ← (← stats.getObjVal? name.toString).getArr?
    let mut called := #[]
    for row in rows do
      if (← row.getObjValAs? Nat "rows") > 0 then
        called := called.push (← row.getObjValAs? String "name")
    let required := chips.map ("KernelPrim::" ++ ·)
    let required := if chips.isEmpty then "Blake3::compress_chunks" :: required else required
    for fn in required do
      unless called.contains fn do throw s!"{name} did not call {fn}"

/-- Exercise all 17 hand-bound primitive operations in the shipped compiled backend. -/
def run (leanEnv : Lean.Environment) : IO UInt32 := do
  let (artifact, some _) ← Ix.Cli.FormalAiur.targetPathWithPin default .ixvm
    | throw (IO.userError "primitive chip regression requires the compiled IxVM pin")
  let env ← loadSharedIxonEnv (expected.map Prod.fst).toArray leanEnv
  let verdicts ← Tests.Ix.Kernel.SourceIngressCompare.ixonVerdicts env 4
  let mut bytes := Ix.AiurInvocation.casesHeader
  for (name, chips) in expected do
    let key := Ix.LeanIngress.ingressKey (Ix.Name.fromLeanName name)
    let some ("accept", _) := verdicts[key]?
      | throw (IO.userError s!"IxCK did not accept {name}: {repr verdicts[key]?}")
    let target ← lookupAddr env name
    let (_, witness) ← IO.ofExcept <|
      buildShardCheckEnvWitness env #[target] (assumeBinding := !chips.isEmpty)
    let c : Case := { label := name.toString, accept := true, witness }
    bytes := bytes ++ c.encode
  IO.FS.withTempDir fun dir => do
    let cases := dir / "primitive.ixt"
    let stats := dir / "primitive.json"
    IO.FS.writeBinFile cases (bytes ++ Ix.AiurInvocation.casesTrailer)
    let out ← IO.Process.output {
      cmd := ← programHost
      args := #["test", artifact, cases.toString, "--stats-out", stats.toString]
      env := #[(circuitVerdictVar, some "1"), ("IXVM_FUNCTION_STATS", some "1")] }
    IO.print out.stdout
    unless out.exitCode == 0 && (circuitAcknowledgement out.stdout).getD 0 > 0 do
      throw (IO.userError s!"compiled circuit did not confirm all claims: {out.stderr}")
    let raw ← IO.FS.readFile (stats.toString ++ ".functions.json")
    IO.ofExcept ((Lean.Json.parse raw).bind checkCalls)
    IO.println "[ixvm-primitive-chips] IxCK and circuit accepted. All 17 primitive chips called."
    return 0

end Tests.Ix.IxVM.PrimitiveChips
