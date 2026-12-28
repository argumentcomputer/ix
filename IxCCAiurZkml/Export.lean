import Aiur.Artifact
import Aiur.Trace.Export
import IxCCAiurZkml.Common
import IxCCAiurZkml.Matmul.Blake2bPacked
import IxCCAiurZkml.Matmul.Freivalds
import IxCCAiurZkml.Transformer.TransformerSpec
import IxCCAiurZkml.Transformer.TransformerBlock

/-! # `.ixa` Artifact & `.ixi` Invocation Exporter (`IxCCAiurZkml.Export`)

Exports traced Formal Aiur `.ixa` packages (`Trace.exportPlan` + `Artifact.package`) and
matching Ixon `.ixi` invocation files (`IXAIURI\0`, directly consumable by `bench_v7_whir` and
`ix-prover` `V7System`/`V7ZkSystem` on both Xeon CPU and Blackwell GPU) for:
1. `DirectMatmul` (`DirectMatmulTile16` flat-loop baseline: `INT8` & `FP8`),
2. `FreivaldsCore` (`k=5` in `Fp`, `k=1` in `Fp^5`, batched Q/K/V),
3. `FreivaldsCommitted` (`INT8`/`FP8`, raw + `TensorBlobV1` `B2M16` weight binding),
4. `TransformerBlock` (mini-transformer end-to-end SwiGLU & GeLU + GPT-2-layer cost report).
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Export

open Aiur Aiur.Generic
open Ix.Crypto.Blake2b512
open IxCCAiurZkml
open IxCCAiurZkml.Float.Fp8Quire
open IxCCAiurZkml.Matmul.Blake2bPacked
open IxCCAiurZkml.Matmul.Freivalds
open IxCCAiurZkml.Transformer

/-- Write a traced `.ixa` package (`Trace.exportPlan` + `Artifact.package`) and print stats. -/
def exportTracedPackage (label : String) (prog : Modules.Program F)
    (entries : List String) (path : System.FilePath) : IO Unit := do
  let prepared ← IO.ofExcept <| Modules.prepareWithKey ZMod.val prog entries
  let exported ← IO.ofExcept prepared.exportExecution
  let compiled ← IO.ofExcept <| prepared.compileOptimized {}
  let sys := compiled.circuit.system
  IO.println (AirTotals.format label (airTotals sys))
  let (exported, trace) ← IO.ofExcept <| Trace.exportPlan modulus ZMod.val
    compiled.circuit.inlined.program compiled.circuit.artifact exported
  let pkg ← IO.ofExcept <| Artifact.package exported modulus ZMod.val (some trace)
  Artifact.write path pkg
  IO.println s!"  -> exported {path} ({pkg.size} bytes, {sys.stats.length} chips)"

/-- Flatten a `Digest64` into 16 `Nat` words (`[w0.lo, w0.hi, ..., w7.lo, w7.hi]`) for `.ixi` args. -/
def digestArgs (d : Digest64) : List Nat :=
  [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7].flatMap fun w =>
    [w.toNat % 4294967296, w.toNat / 4294967296]

/-- Write an Ixon `.ixi` invocation (`IXAIURI\0`) compatible with `crates/aiur::Invocation::load`
and `crates/stark-verifier::prepare`. -/
def exportInvocation (path : System.FilePath) (entry : String) (args : List Nat)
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
  IO.println s!"  -> exported {path} ({bytes.size} bytes, entry={entry}, args={args.length})"

/-- Export `.ixi` fixture for `DirectMatmul::verify_direct_int8` (`n × n`). -/
def exportDirectInt8Case (dir : System.FilePath) (n : Nat) : IO Unit := do
  let aI := genInt8Tensor (n * n) (1000 + n) 64
  let bI := genInt8Tensor (n * n) (2000 + n) 64
  let cI := matmulInt8 n n n aI bI
  let bIT := transposeArray n n bI
  exportInvocation (dir / s!"direct_int8_{n}.ixi")
    "DirectMatmul::verify_direct_int8" [n, n / 16, n]
    #[intsToFields aI, intsToFields bIT, intsToFields cI]

/-- Export `.ixi` fixture for `FreivaldsCore::verify_core_int8_k5` & `ext5` (`n × n`). -/
def exportCoreInt8Case (dir : System.FilePath) (n : Nat) : IO Unit := do
  let aI := genInt8Tensor (n * n) (1000 + n) 64
  let bI := genInt8Tensor (n * n) (2000 + n) 64
  let cI := matmulInt8 n n n aI bI
  let arenas := #[intsToFields aI, intsToFields bI, intsToFields cI]
  let alpha := [7, 19, 101, 997, 65537]
  exportInvocation (dir / s!"freivalds_core_int8_k5_{n}.ixi")
    "FreivaldsCore::verify_core_int8_k5" ([n, n / 16, n / 16] ++ alpha) arenas
  exportInvocation (dir / s!"freivalds_core_int8_ext5_{n}.ixi")
    "FreivaldsCore::verify_core_int8_ext5" ([n, n / 16, n / 16] ++ alpha) arenas

/-- Export `.ixi` fixture for `FreivaldsCommitted::verify_committed_int8_blob` (`n × n`). -/
def exportCommittedInt8BlobCase (dir : System.FilePath) (n : Nat) : IO Unit := do
  let aI := genInt8Tensor (n * n) (1000 + n) 64
  let bI := genInt8Tensor (n * n) (2000 + n) 64
  let cI := matmulInt8 n n n aI bI
  let rootA := hashMatrixBytes (encodeInt8MatrixBytes aI)
  let (_, blobRootB) ← match tensorBlobV1Int8 n n bI with
    | .ok p => pure p | .error e => throw (IO.userError s!"tensorBlobV1Int8: {repr e}")
  let rootC := hashMatrixBytes (encodeInt32BiasedBytes cI)
  let nt := n / 16
  exportInvocation (dir / s!"freivalds_committed_int8_blob_{n}.ixi")
    "FreivaldsCommitted::verify_committed_int8_blob"
    ([nt, nt, nt] ++ digestArgs rootA ++ digestArgs blobRootB ++ digestArgs rootC)
    #[intsToFields aI, intsToFields bI, intsToFields cI]

/-- Export `.ixi` fixture for `FreivaldsCommitted::verify_committed_fp8_blob` (`n × n`). -/
def exportCommittedFp8BlobCase (dir : System.FilePath) (n : Nat) : IO Unit := do
  let finArr := finiteByteCodes.toArray
  let aF : Array UInt8 := (Array.range (n * n)).map fun i => UInt8.ofNat finArr[(i * 13 + 9) % finArr.size]!
  let bF : Array UInt8 := (Array.range (n * n)).map fun i => UInt8.ofNat finArr[(i * 37 + 1) % finArr.size]!
  let cF := matmulFp8Quire n n n aF bF
  let rootA := hashMatrixBytes (encodeFp8MatrixBytes aF)
  let (_, blobRootB) ← match tensorBlobV1Fp8 n n bF with
    | .ok p => pure p | .error e => throw (IO.userError s!"tensorBlobV1Fp8: {repr e}")
  let rootC := hashMatrixBytes (encodeInt64QuireBiasedBytes cF)
  let nt := n / 16
  exportInvocation (dir / s!"freivalds_committed_fp8_blob_{n}.ixi")
    "FreivaldsCommitted::verify_committed_fp8_blob"
    ([nt, nt, nt] ++ digestArgs rootA ++ digestArgs blobRootB ++ digestArgs rootC)
    #[bytesToFields aF, bytesToFields bF, intsToFields cF]

/-- Export `.ixi` fixture for end-to-end mini-transformer `TransformerBlock::verify_transformer_block`. -/
def exportMiniTransformerCase (dir : System.FilePath) : IO Unit := do
  let wMini := genBlockWeights miniConfig 77
  let xMini := genInt8Tensor (miniConfig.seqLen * miniConfig.dModel) 99 32
  let wit ← IO.ofExcept (runBlockWitness miniConfig wMini xMini)
  let args : List Nat :=
    [miniConfig.tTiles, miniConfig.dTiles, miniConfig.ffTiles,
     miniConfig.nHeads, miniConfig.qShift, miniConfig.scoreShift, miniConfig.actMode]
    ++ digestArgs wit.rootX ++ digestArgs wit.rootWeights ++ digestArgs wit.rootOut
  exportInvocation (dir / "transformer_mini_swiglu.ixi")
    "TransformerBlock::verify_transformer_block" args wit.arenas

/-- Print analytical scaling table for GPT-2 layer (`d_model=768, d_ff=3072, H=12`) & mini-transformer. -/
def printTransformerCostTable : IO Unit := do
  IO.println "\n=== TransformerBlock Exact Workload & Compression Breakdown ==="
  for (label, cfg) in [
    ("mini (T=16, D=16, FF=32, H=2)",        miniConfig),
    ("GPT-2 layer (T=16, D=768, FF=3072)",   gpt2LayerConfig 1),
    ("GPT-2 layer (T=64, D=768, FF=3072)",   gpt2LayerConfig 4),
    ("GPT-2 layer (T=128, D=768, FF=3072)",  gpt2LayerConfig 8),
    ("GPT-2 layer (T=512, D=768, FF=3072)",  gpt2LayerConfig 32)
  ] do
    let s := blockCostSummary cfg
    let ratio := if s.freivaldsElems == 0 then 0 else s.directMatmulMacs / s.freivaldsElems
    IO.println s!"  {label}: directMACs={s.directMatmulMacs}, frvElems={s.freivaldsElems} ({ratio}x), attnMACs={s.attentionMacs}, b2bComps={s.blake2bCompressions}"

end IxCCAiurZkml.Export

open IxCCAiurZkml.Export in
def main (args : List String) : IO UInt32 := do
  let outDir := System.FilePath.mk (args.headD "artifacts")
  IO.FS.createDirAll outDir
  IO.println s!"=== Exporting Traced .ixa Packages & .ixi Invocations to {outDir} ==="
  exportTracedPackage "DirectMatmul"
    IxCCAiurZkml.Matmul.Freivalds.directMatmulProgram
    IxCCAiurZkml.Matmul.Freivalds.directMatmulEntries
    (outDir / "DirectMatmul.ixa")
  exportTracedPackage "FreivaldsCore"
    IxCCAiurZkml.Matmul.Freivalds.freivaldsCoreProgram
    IxCCAiurZkml.Matmul.Freivalds.freivaldsCoreEntries
    (outDir / "FreivaldsCore.ixa")
  exportTracedPackage "FreivaldsCommitted"
    IxCCAiurZkml.Matmul.Freivalds.freivaldsCommittedProgram
    IxCCAiurZkml.Matmul.Freivalds.freivaldsCommittedEntries
    (outDir / "FreivaldsCommitted.ixa")
  exportTracedPackage "TransformerBlock"
    IxCCAiurZkml.Transformer.Block.program
    IxCCAiurZkml.Transformer.Block.publicEntries
    (outDir / "TransformerBlock.ixa")

  IO.println "\n=== Exporting .ixi Invocations ==="
  for n in [16, 64] do
    exportDirectInt8Case outDir n
    exportCoreInt8Case outDir n
    exportCommittedInt8BlobCase outDir n
  exportCommittedFp8BlobCase outDir 16
  exportCommittedInt8BlobCase outDir 128
  exportCoreInt8Case outDir 128
  exportCoreInt8Case outDir 256
  exportCommittedInt8BlobCase outDir 256
  exportMiniTransformerCase outDir
  printTransformerCostTable
  IO.println "\nEXPORT COMPLETE."
  return 0
