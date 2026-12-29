import Aiur.Artifact
import Aiur.Trace.Export
import Aiur.Execution.CleanRoomInterp
import IxCCAiurZkml.Common
import IxCCAiurZkml.Float.Fp8Quire
import IxCCAiurZkml.Matmul.Freivalds
import IxCCAiurZkml.Matmul.FreivaldsStage2

/-! # Stage-2 PCS-Pinned `Fp^5` Freivalds Tests & `.ixa`/`.ixi` Exporter (`IxCCAiurZkml.Matmul.FreivaldsStage2Tests`)

Compiles `FreivaldsStage2` (`Modules.prepareWithKey ZMod.val` + `compileOptimized`),
verifies positive INT8 / FP8 / QKV executions + 7 adversarial negative controls in
Pure-Lean `Aiur.Execution.CleanRoom`, exports `FreivaldsStage2.ixa` + `.ixi` fixtures
for Xeon Pure-`v7` (`F9 00`) & Pure-Lean `verify-v7 --tamper-test`, and prints exact
analytic scaling projections to `n = 1024/2048` and GPT-2 `TransformerBlock`.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Matmul.FreivaldsStage2Tests

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCCAiurZkml
open IxCCAiurZkml.Float.Fp8Quire
open IxCCAiurZkml.Matmul.Freivalds
open IxCCAiurZkml.Matmul.FreivaldsStage2

private def failIO {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"[FAIL] {msg}")

private def expectOk {α : Type} (label : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => failIO s!"{label}: unexpected error: {e}"

private def expectErr {α : Type} (label : String) : Except String α → IO Unit
  | .error _ => pure ()
  | .ok _ => failIO s!"{label}: expected failure (negative control), but circuit ACCEPTED!"

private def instrToFp : Aiur.Execution.Instruction F → Aiur.Execution.Instruction Aiur.Execution.CleanRoom.Fp
  | .literal d v => .literal d (Aiur.Execution.CleanRoom.Fp.ofZMod v)
  | .copy d s => .copy d s
  | .neg d s => .neg d s
  | .binary d op l r => .binary d op l r
  | .guard ts m => .guard (ts.map fun (r, v) => (r, Aiur.Execution.CleanRoom.Fp.ofZMod v)) m
  | .branch ts o => .branch (ts.map fun (r, v) => (r, Aiur.Execution.CleanRoom.Fp.ofZMod v)) o
  | .jump t => .jump t
  | .call f a d => .call f a d
  | .store ty v d => .store ty v d
  | .load ty p d => .load ty p d
  | .hint ty kt k d ch => .hint ty kt k d ch
  | .assertEq l r a => .assertEq l r a
  | .ret v => .ret v
  | .fail m => .fail m
  | .ptrEq d l r => .ptrEq d l r

private def bytecodeToFp (bc : Aiur.Execution.Bytecode F) :
    Aiur.Execution.Bytecode Aiur.Execution.CleanRoom.Fp := {
  functions := bc.functions.map fun f => { f with code := f.code.map instrToFp }
  enums := bc.enums
  tables := bc.tables.map fun t => { t with rows := t.rows.map fun r => r.map Aiur.Execution.CleanRoom.Fp.ofZMod }
  maps := bc.maps
  entries := bc.entries
}

private def runCleanFlat (pb : Aiur.Execution.CleanRoom.PreparedBytecode)
    (entry : String) (args : List Nat) (arenas : Array (Array F)) :
    Except String (Array Aiur.Execution.CleanRoom.Fp) := Id.run do
  let mut ioBuf : Aiur.Execution.CleanRoom.IOBuffer := {}
  for idx in [0:arenas.size] do
    let vals := arenas[idx]!.map Aiur.Execution.CleanRoom.Fp.ofZMod
    ioBuf := (ioBuf.ioWrite (Aiur.Execution.CleanRoom.Fp.ofNat idx) #[0] vals).1
  let cfg : Aiur.Execution.CleanRoom.Config := {
    fuel := 100_000_000, ioBuffer := ioBuf, staticHints := {}, enforceAllAssertions := true
  }
  let flat : Array Aiur.Execution.CleanRoom.Fp :=
    args.toArray.map Aiur.Execution.CleanRoom.Fp.ofNat
  match pb.entries[entry]? with
  | none => return .error s!"unknown entry {entry}"
  | some entryId =>
    match pb.functions[entryId]? with
    | none => return .error s!"non-function entry {entry}"
    | some entryFn =>
      let (queries, slotOpt) :=
        let (q, s) := ({} : Aiur.Execution.CleanRoom.QueryMapState).start entryId entryFn.name flat
        (q, some s)
      let mut initRegs := Array.replicate (max entryFn.registers flat.size) (0 : Aiur.Execution.CleanRoom.Fp)
      for i in [0:flat.size] do
        initRegs := initRegs.set! i flat[i]!
      let initFrame : Aiur.Execution.CleanRoom.Frame := {
        fnId := entryId, pc := 0, regs := initRegs, dest := [], isNoMemo := false, querySlot := slotOpt
      }
      match Aiur.Execution.CleanRoom.execLoop pb cfg cfg.fuel {
        frames := #[initFrame], queries, rom := {}, io := cfg.ioBuffer,
        instructions := 0, maxStackDepth := 1, tcoJumps := 0
      } with
      | .ok res => return .ok res.output
      | .error e => return .error (reprStr e)

private def genInt8 (len seed : Nat) : Array Int := Id.run do
  let mut out := Array.emptyWithCapacity len
  let mut st : Nat := seed * 6364136223846793005 + 1442695040888963407
  for _ in [0:len] do
    st := (st * 6364136223846793005 + 1442695040888963407) % (2 ^ 64)
    let v : Int := ((st / (2 ^ 32)) % 129 : Nat) - 64
    out := out.push v
  return out

private def genFp8 (len seed : Nat) : Array UInt8 :=
  let finArr := finiteByteCodes.toArray
  (Array.range len).map fun i => UInt8.ofNat finArr[(i * 37 + seed) % finArr.size]!

private def exportInvocation (path : System.FilePath) (entry : String) (args : List Nat)
    (arenas : Array (Array F)) : IO Unit := do
  let bytes ← IO.ofExcept <| Aiur.Ixon.run do
    Aiur.Ixon.raw "IXAIURI\x00".toUTF8
    Aiur.Ixon.nat Artifact.formatVersion
    Aiur.Ixon.str entry
    Aiur.Ixon.nats args
    Aiur.Ixon.nat arenas.size
    for idx in [0:arenas.size] do
      Aiur.Ixon.nat idx
      Aiur.Ixon.nats [0]
      Aiur.Ixon.nats (arenas[idx]!.toList.map ZMod.val)
  Artifact.write path bytes
  IO.println s!"  -> exported {path} ({bytes.size} bytes, entry={entry})"

def runAll (args : List String) : IO UInt32 := do
  IO.println "=== Stage-2 PCS-Pinned Fp^5 Freivalds (`FreivaldsStage2`) Compile & Test Gate ==="
  let prep ← expectOk "prepare FreivaldsStage2" <|
    Modules.prepareWithKey ZMod.val freivaldsStage2Program freivaldsStage2Entries
  let exported ← expectOk "exportExecution FreivaldsStage2" prep.exportExecution
  let compiled ← expectOk "compileOptimized FreivaldsStage2" (prep.compileOptimized {})
  let sys := compiled.circuit.system
  IO.println (AirTotals.format "FreivaldsStage2" (airTotals sys))
  for s in sys.stats do
    IO.println s!"  - {s.format}"
  let pb := Aiur.Execution.CleanRoom.prepareBytecode (bytecodeToFp exported.bytecode)
  let alpha : List Nat := [7, 19, 101, 997, 65537]
  let gamma : List Nat := [11, 29, 131, 1009, 65539]
  let mut passed : Nat := 0

  -- 1. Positive INT8 tests (`n = 16`, `n = 64`)
  for n in [16, 64] do
    let aI := genInt8 (n * n) (100 + n)
    let bI := genInt8 (n * n) (200 + n)
    let cI := matmulInt8 n n n aI bI
    let arenas := #[intsToFields aI, intsToFields bI, intsToFields cI]
    let out ← expectOk s!"INT8 n={n}" <|
      runCleanFlat pb "FreivaldsStage2::verify_stage2_int8" ([n / 16, n / 16, n / 16] ++ alpha) arenas
    if out != #[Aiur.Execution.CleanRoom.Fp.ofNat 1] then
      failIO s!"INT8 n={n}: unexpected return"
    passed := passed + 1

  -- 2. Positive FP8 E4M3FN quire test (`n = 16`)
  let aF := genFp8 (16 * 16) 9
  let bF := genFp8 (16 * 16) 17
  let cF := matmulFp8Quire 16 16 16 aF bF
  let arenasF := #[bytesToFields aF, bytesToFields bF, intsToFields cF]
  let outF ← expectOk "FP8 n=16" <|
    runCleanFlat pb "FreivaldsStage2::verify_stage2_fp8" ([1, 1, 1] ++ alpha) arenasF
  if outF != #[Aiur.Execution.CleanRoom.Fp.ofNat 1] then
    failIO "FP8 n=16: unexpected return"
  passed := passed + 1

  -- 3. Positive Batched Q/K/V INT8 test (`T=16, D=16, N=16`)
  let xQkv := genInt8 (16 * 16) 301
  let wQ := genInt8 (16 * 16) 302
  let wK := genInt8 (16 * 16) 303
  let wV := genInt8 (16 * 16) 304
  let oQ := matmulInt8 16 16 16 xQkv wQ
  let oK := matmulInt8 16 16 16 xQkv wK
  let oV := matmulInt8 16 16 16 xQkv wV
  let arenasQkv := #[intsToFields xQkv, intsToFields (wQ ++ wK ++ wV), intsToFields (oQ ++ oK ++ oV)]
  let outQkv ← expectOk "QKV INT8 16x16" <|
    runCleanFlat pb "FreivaldsStage2::verify_stage2_qkv_int8" ([1, 1, 1] ++ alpha ++ gamma) arenasQkv
  if outQkv != #[Aiur.Execution.CleanRoom.Fp.ofNat 1] then
    failIO "QKV INT8 16x16: unexpected return"
  passed := passed + 1

  -- 4. Adversarial Negative Controls (7/7 MUST REJECT!)
  let a16 := genInt8 256 116
  let b16 := genInt8 256 216
  let c16 := matmulInt8 16 16 16 a16 b16
  -- Neg 1: Flip 1 entry of C by +1 (INT8)
  let cBad := c16.set! 73 (c16[73]! + 1)
  expectErr "Neg1 INT8 C[73]+1" <|
    runCleanFlat pb "FreivaldsStage2::verify_stage2_int8" ([1, 1, 1] ++ alpha)
      #[intsToFields a16, intsToFields b16, intsToFields cBad]
  -- Neg 2: Out-of-range INT8 entry in A (`128`)
  let aOob := (intsToFields a16).set! 5 (128 : F)
  expectErr "Neg2 INT8 A out-of-range 128" <|
    runCleanFlat pb "FreivaldsStage2::verify_stage2_int8" ([1, 1, 1] ++ alpha)
      #[aOob, intsToFields b16, intsToFields c16]
  -- Neg 3: Out-of-range INT8 entry in B (`-129`)
  let bOob := (intsToFields b16).set! 11 ((signedToGoldilocksNat (-129) : Nat) : F)
  expectErr "Neg3 INT8 B out-of-range -129" <|
    runCleanFlat pb "FreivaldsStage2::verify_stage2_int8" ([1, 1, 1] ++ alpha)
      #[intsToFields a16, bOob, intsToFields c16]
  -- Neg 4: Out-of-range Int32 entry in C (`2^31`)
  let cOob := (intsToFields c16).set! 0 ((2147483648 : Nat) : F)
  expectErr "Neg4 INT8 C out-of-range 2^31" <|
    runCleanFlat pb "FreivaldsStage2::verify_stage2_int8" ([1, 1, 1] ++ alpha)
      #[intsToFields a16, intsToFields b16, cOob]
  -- Neg 5: FP8 NaN byte (`0x7F`) in A
  let aFp8Nan := aF.set! 3 0x7F
  expectErr "Neg5 FP8 NaN 0x7F in A" <|
    runCleanFlat pb "FreivaldsStage2::verify_stage2_fp8" ([1, 1, 1] ++ alpha)
      #[bytesToFields aFp8Nan, bytesToFields bF, intsToFields cF]
  -- Neg 6: Flip 1 entry of FP8 quire C by +1
  let cFp8Bad := cF.set! 42 (cF[42]! + 1)
  expectErr "Neg6 FP8 C[42]+1" <|
    runCleanFlat pb "FreivaldsStage2::verify_stage2_fp8" ([1, 1, 1] ++ alpha)
      #[bytesToFields aF, bytesToFields bF, intsToFields cFp8Bad]
  -- Neg 7: Zero dimension `m_tiles = 0`
  expectErr "Neg7 zero m_tiles=0" <|
    runCleanFlat pb "FreivaldsStage2::verify_stage2_int8" ([0, 1, 1] ++ alpha)
      #[intsToFields a16, intsToFields b16, intsToFields c16]
  passed := passed + 7

  IO.println s!"PASS: {passed}/{passed} positive + adversarial negative controls passed!"

  -- Print analytic projection table
  IO.println "\n=== Stage-2 PCS-Pinned Fp^5 Analytic Projection (Zero Online B2M16) ==="
  for n in [16, 64, 128, 256, 1024, 2048] do
    let p := squareStage2Projection n
    IO.println s!"  n={p.n}: directMACs={p.directMacs}, stage2Elems={p.stage2Elems} ({p.directToStage2ElemRatio}x), committedB2B={p.committedB2bCompressions} -> stage2B2B={p.stage2B2bCompressions}"
  for t in [128, 512] do
    let g := gpt2Stage2Projection t
    IO.println s!"  GPT-2 layer T={g.seqLen}: directMACs={g.directLinearMacs}, stage2Elems={g.linearMatmulElems}, committedB2B={g.committedB2bCompressions} -> stage2B2B={g.stage2B2bCompressions}"

  -- Optional `--export <dir>` mode to emit `FreivaldsStage2.ixa` + `.ixi` fixtures
  match args with
  | ["--export", outDirStr] =>
    let outDir := System.FilePath.mk outDirStr
    IO.FS.createDirAll outDir
    let (exported', trace) ← IO.ofExcept <| Trace.exportPlan modulus ZMod.val
      compiled.circuit.inlined.program compiled.circuit.artifact exported
    let pkg ← IO.ofExcept <| Artifact.package exported' modulus ZMod.val (some trace)
    Artifact.write (outDir / "FreivaldsStage2.ixa") pkg
    IO.println s!"  -> exported {outDir / "FreivaldsStage2.ixa"} ({pkg.size} bytes, {sys.stats.length} chips)"
    for n in [16, 64, 128, 256] do
      let aI := genInt8 (n * n) (1000 + n)
      let bI := genInt8 (n * n) (2000 + n)
      let cI := matmulInt8 n n n aI bI
      exportInvocation (outDir / s!"stage2_int8_{n}.ixi")
        "FreivaldsStage2::verify_stage2_int8" ([n / 16, n / 16, n / 16] ++ alpha)
        #[intsToFields aI, intsToFields bI, intsToFields cI]
    for n in [16, 64] do
      let aFn := genFp8 (n * n) (9 + n)
      let bFn := genFp8 (n * n) (17 + n)
      let cFn := matmulFp8Quire n n n aFn bFn
      exportInvocation (outDir / s!"stage2_fp8_{n}.ixi")
        "FreivaldsStage2::verify_stage2_fp8" ([n / 16, n / 16, n / 16] ++ alpha)
        #[bytesToFields aFn, bytesToFields bFn, intsToFields cFn]
    IO.println "STAGE-2 EXPORT COMPLETE."
  | _ => pure ()
  return 0

end IxCCAiurZkml.Matmul.FreivaldsStage2Tests

def main (args : List String) : IO UInt32 :=
  IxCCAiurZkml.Matmul.FreivaldsStage2Tests.runAll args
