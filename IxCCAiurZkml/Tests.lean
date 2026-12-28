import Aiur.Execution.CleanRoomInterp
import IxCCAiurZkml.Common
import IxCCAiurZkml.Blake2b512
import IxCCAiurZkml.Float.Int8Quire
import IxCCAiurZkml.Float.Fp8Quire
import IxCCAiurZkml.Float.Fp32Hinted
import IxCCAiurZkml.Matmul.FreivaldsProof
import IxCCAiurZkml.Matmul.Blake2bPacked
import IxCCAiurZkml.Matmul.Freivalds
import IxCCAiurZkml.Transformer.TransformerSpec
import IxCCAiurZkml.Transformer.TransformerBlock
import Ix.TensorBlobV1

/-! # Executable Formal Aiur & AIR Column-Budget Test Suite (`IxCCAiurZkml.Tests`)

Compiles all 5 production ZK-ML Formal Aiur circuits (`B2M16`, `Int8Quire`, `Fp8Quire`,
`Fp8QuireLut`, `Fp32Hinted`) via `Modules.prepareWithKey ZMod.val` + `Prepared.compileOptimized`,
prints exact AIR column / constraint-degree / lookup / table-row budgets, and executes real
`Prepared.run` positive tests and adversarial negative controls across every circuit.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Tests

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Ix.Crypto.Blake2b512
open Ix.Address.B2M16
open IxCCAiurZkml.Blake2bCore
open IxCCAiurZkml.Float.Int8Quire
open IxCCAiurZkml.Float.Fp8Quire
open IxCCAiurZkml.Float.Fp32Spec
open IxCCAiurZkml.Float.Fp32Hinted
open IxCCAiurZkml.Matmul.Blake2bPacked
open IxCCAiurZkml.Matmul.Freivalds
open IxCCAiurZkml.Transformer

/-! ## Helpers -/

private def failIO {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"[FAIL] {msg}")

private def expectOk {α : Type} (label : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => failIO s!"{label}: unexpected error: {e}"

private def expectErr {α : Type} (label : String) : Except String α → IO Unit
  | .error _ => pure ()
  | .ok _ => failIO s!"{label}: expected failure (negative control), but circuit ACCEPTED!"

private def assertEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    failIO s!"{label}: got {repr actual}, expected {repr expected}"

private def fieldOfInt (z : Int) : F := (z : F)

private def u32BytesVal (n : UInt32) : SourceValue F :=
  .tuple [u8Val n.toUInt8, u8Val (n >>> 8).toUInt8,
          u8Val (n >>> 16).toUInt8, u8Val (n >>> 24).toUInt8]

private def compileAndReport (label : String) (prog : Modules.Program F)
    (entries : List String) : IO (Modules.Prepared prog) := do
  let prep ← expectOk s!"prepare {label}" (Modules.prepareWithKey ZMod.val prog entries)
  let compiled ← expectOk s!"compileOptimized {label}" (prep.compileOptimized {})
  let sys := compiled.circuit.system
  IO.println (AirTotals.format label (airTotals sys))
  for s in sys.stats do
    IO.println s!"  - {s.format}"
  pure prep

/-! ## Pure-Lean Clean-Room Bytecode Helper (`Aiur.Execution.CleanRoom`, `enforceAllAssertions := true`) -/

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

private def flattenSourceVal : SourceValue F → List Aiur.Execution.CleanRoom.Fp
  | .field x => [Aiur.Execution.CleanRoom.Fp.ofZMod x]
  | .tuple xs => xs.flatMap flattenSourceVal
  | _ => []

private def mkCleanConfig (arenas : Array (Array F)) (fuel : Nat := 100_000_000) :
    Aiur.Execution.CleanRoom.Config := Id.run do
  let mut ioBuf : Aiur.Execution.CleanRoom.IOBuffer := {}
  for idx in [0:arenas.size] do
    let vals := arenas[idx]!.map Aiur.Execution.CleanRoom.Fp.ofZMod
    ioBuf := (ioBuf.ioWrite (Aiur.Execution.CleanRoom.Fp.ofNat idx) #[0] vals).1
  let mut sh : Std.HashMap (String × List Aiur.Execution.CleanRoom.Fp) (List Aiur.Execution.CleanRoom.Fp) := {}
  for k in [0:65] do
    let x := Aiur.Execution.CleanRoom.Fp.ofNat k
    sh := sh.insert ("goldilocks.inverse", [x]) [x.inv]
  return { fuel, ioBuffer := ioBuf, staticHints := sh, enforceAllAssertions := true }

private def prepareClean (bc : Aiur.Execution.Bytecode F) :
    Aiur.Execution.CleanRoom.PreparedBytecode :=
  Aiur.Execution.CleanRoom.prepareBytecode (bytecodeToFp bc)

private def runClean (pb : Aiur.Execution.CleanRoom.PreparedBytecode)
    (entry : String) (args : List (SourceValue F)) (arenas : Array (Array F)) :
    Except String (Array Aiur.Execution.CleanRoom.Fp) :=
  let cfg := mkCleanConfig arenas
  let flat := (args.flatMap flattenSourceVal).toArray
  match pb.entries[entry]? with
  | none => .error s!"unknown entry {entry}"
  | some entryId =>
    match pb.functions[entryId]? with
    | none => .error s!"non-function entry {entry}"
    | some entryFn =>
      let (queries, slotOpt) :=
        let (q, s) := ({} : Aiur.Execution.CleanRoom.QueryMapState).start entryId entryFn.name flat
        (q, some s)
      let baseRegs := Array.replicate (max entryFn.registers flat.size) (0 : Aiur.Execution.CleanRoom.Fp)
      let initRegs := Id.run do
        let mut r := baseRegs
        for i in [0:flat.size] do
          r := r.set! i flat[i]!
        return r
      let initFrame : Aiur.Execution.CleanRoom.Frame := {
        fnId := entryId, pc := 0, regs := initRegs, dest := [], isNoMemo := false, querySlot := slotOpt
      }
      match Aiur.Execution.CleanRoom.execLoop pb cfg cfg.fuel {
        frames := #[initFrame], queries, rom := {}, io := cfg.ioBuffer,
        instructions := 0, maxStackDepth := 1, tcoJumps := 0
      } with
      | .ok res => .ok res.output
      | .error e => .error (reprStr e)

private def digestOfFlatFp? (arr : Array Aiur.Execution.CleanRoom.Fp) : Option Digest64 :=
  if arr.size != 16 then none
  else
    let word (i : Nat) : UInt64 :=
      UInt64.ofNat (arr[2 * i]!.toNat + arr[2 * i + 1]!.toNat * 4294967296)
    some {
      w0 := word 0, w1 := word 1, w2 := word 2, w3 := word 3,
      w4 := word 4, w5 := word 5, w6 := word 6, w7 := word 7
    }

/-! ## Suite 1: `B2M16` & `TensorBlobV1` (`0xE9 14`) Commitment Opening -/

private def runB2M16Tests (prep : Modules.Prepared Blake2bCore.program) : IO Nat := do
  let hProv := prep.environment.source.checkedHints (Blake2bCore.hints)
  let mut passed : Nat := 0

  -- 1. Single-block `verify_leaf_single_block` on `""` and `"abc"`
  for (name, bs) in [("empty", ByteArray.empty), ("abc", "abc".toUTF8)] do
    let expectedRoot := Ix.Address.B2M16.root bs
    let blk := bytesBlock bs 0
    let (res, _) ← expectOk s!"B2M16 single-block {name}" <|
      prep.run "B2M16::verify_leaf_single_block"
        [digestVal expectedRoot, blockVal blk, u64Val 0, .field (bs.size : F), .field 1]
        50000 hProv
    assertEq s!"B2M16 single-block {name} return" res (.field 1)
    passed := passed + 1

  -- 2. Multi-block chained `leaf_init` + `leaf_block_step` on 300-byte chunk (3 blocks)
  let chunk300 : ByteArray := ByteArray.mk ((Array.range 300).map fun i => ((i * 37 + 11) % 256).toUInt8)
  let expected300 := Ix.Address.B2M16.root chunk300
  let (h0Val, _) ← expectOk "B2M16 leaf_init 300B" <|
    prep.run "B2M16::leaf_init"
      [u64Val 0, u32BytesVal chunk300.size.toUInt32, .field 1] 50000 hProv
  let (h1Val, _) ← expectOk "B2M16 leaf_block_step 0/3" <|
    prep.run "B2M16::leaf_block_step"
      [h0Val, blockVal (bytesBlock chunk300 0), u64Val 128, .field 0] 50000 hProv
  let (h2Val, _) ← expectOk "B2M16 leaf_block_step 1/3" <|
    prep.run "B2M16::leaf_block_step"
      [h1Val, blockVal (bytesBlock chunk300 128), u64Val 256, .field 0] 50000 hProv
  let (h3Val, _) ← expectOk "B2M16 leaf_block_step 2/3" <|
    prep.run "B2M16::leaf_block_step"
      [h2Val, blockVal (bytesBlock chunk300 256), u64Val 300, .field 1] 50000 hProv
  assertEq "B2M16 300B multi-block digest" h3Val (digestVal expected300)
  passed := passed + 1

  -- 3. Merkle node `hash_node` and `verify_merkle_step` on a real 2-chunk (`16384 + 7`) B2M16 tree
  let c0 : ByteArray := ByteArray.mk ((Array.range 16384).map fun i => ((i * 13 + 5) % 256).toUInt8)
  let c1 : ByteArray := "zkml-ix".toUTF8
  let full2 := c0 ++ c1
  let root2 := Ix.Address.B2M16.root full2
  let cv0 := Ix.Address.B2M16.hashLeaf c0 0 false
  let cv1 := Ix.Address.B2M16.hashLeaf c1 1 false
  let (nodeVal, _) ← expectOk "B2M16 hash_node" <|
    prep.run "B2M16::hash_node" [digestVal cv0, digestVal cv1, .field 1] 50000 hProv
  assertEq "B2M16 hash_node == root2" nodeVal (digestVal root2)
  let (msL, _) ← expectOk "B2M16 verify_merkle_step left child" <|
    prep.run "B2M16::verify_merkle_step"
      [digestVal root2, digestVal cv0, digestVal cv1, .field 0, .field 1] 50000 hProv
  assertEq "B2M16 verify_merkle_step left return" msL (.field 1)
  let (msR, _) ← expectOk "B2M16 verify_merkle_step right child" <|
    prep.run "B2M16::verify_merkle_step"
      [digestVal root2, digestVal cv1, digestVal cv0, .field 1, .field 1] 50000 hProv
  assertEq "B2M16 verify_merkle_step right return" msR (.field 1)
  passed := passed + 3

  -- 4. Real `TensorBlobV1` (`0xE9 14`, `[0x00, 0x06]`) commitment opening
  let fp8Payload := ByteArray.mk #[0x38, 0xB8, 0x40, 0x01, 0x07, 0x7E, 0xFE, 0x00,
                                   0x80, 0x3C, 0xBC, 0x44, 0x20, 0xA0, 0x10, 0x90]
  let blob : Ix.TensorBlobV1.TensorBlob := {
    dtype := .fp8E4m3fn
    finiteOnly := true
    rank := 1
    dims := #[16]
    maxAbsBits := 0x7E
    blockScaleRef := none
    payload := fp8Payload
  }
  let wireBytes ← match Ix.TensorBlobV1.encode blob with
    | .ok b => pure b
    | .error e => failIO s!"TensorBlobV1.encode failed: {repr e}"
  let blobRoot ← match Ix.TensorBlobV1.commitment blob with
    | .ok d => pure d
    | .error e => failIO s!"TensorBlobV1.commitment failed: {repr e}"
  assertEq "TensorBlobV1 wire size ≤ 128" (decide (wireBytes.size ≤ 128)) true
  let (tbRes, _) ← expectOk "B2M16 verify_tensor_blob_v1_single_block" <|
    prep.run "B2M16::verify_tensor_blob_v1_single_block"
      [digestVal blobRoot, blockVal (bytesBlock wireBytes 0), .field (wireBytes.size : F)]
      50000 hProv
  assertEq "TensorBlobV1 single-block return" tbRes (.field 1)
  passed := passed + 1

  -- 5. Negative controls (MUST fail)
  let badRoot : Digest64 := { expected300 with w0 := expected300.w0 ^^^ 1 }
  expectErr "B2M16 tampered root" <|
    prep.run "B2M16::verify_leaf_single_block"
      [digestVal badRoot, blockVal (bytesBlock "abc".toUTF8 0), u64Val 0, .field 3, .field 1]
      50000 hProv
  expectErr "B2M16 tampered byte" <|
    prep.run "B2M16::verify_leaf_single_block"
      [digestVal (Ix.Address.B2M16.root "abc".toUTF8), blockVal (bytesBlock "abd".toUTF8 0),
       u64Val 0, .field 3, .field 1]
      50000 hProv
  expectErr "B2M16 tampered merkle sibling" <|
    prep.run "B2M16::verify_merkle_step"
      [digestVal root2, digestVal cv0, digestVal { cv1 with w7 := cv1.w7 ^^^ 1 }, .field 0, .field 1]
      50000 hProv
  -- Bad TensorBlobV1 magic (0x15 instead of 0x14)
  let badMagic := packU64 0xE9 0x15 0x00 0x06 0x05 0x03 0x01 0x00
  expectErr "TensorBlobV1 bad magic" <|
    prep.run "B2M16::check_tensor_blob_v1_header" [u64Val badMagic] 50000 hProv
  -- Missing canonicalQNaNOnly bit (flags = 0x01 instead of 0x03)
  let badFlags := packU64 0xE9 0x14 0x00 0x06 0x05 0x01 0x01 0x00
  expectErr "TensorBlobV1 missing canonicalQNaNOnly flag" <|
    prep.run "B2M16::check_tensor_blob_v1_header" [u64Val badFlags] 50000 hProv
  -- Rank > 8 (rank = 9)
  let badRank := packU64 0xE9 0x14 0x00 0x06 0x05 0x03 0x09 0x00
  expectErr "TensorBlobV1 rank = 9" <|
    prep.run "B2M16::check_tensor_blob_v1_header" [u64Val badRank] 50000 hProv
  -- P1-3.B: missing finiteOnly bit (flags = 0x02 instead of 0x03) MUST fail!
  let badFiniteFlag := packU64 0xE9 0x14 0x00 0x06 0x05 0x02 0x01 0x00
  expectErr "TensorBlobV1 missing finiteOnly flag (0x02)" <|
    prep.run "B2M16::check_tensor_blob_v1_header" [u64Val badFiniteFlag] 50000 hProv
  -- P1-3.A: untrusted committer smuggling non-zero trailing byte past `len_byte` MUST fail!
  let smuggledBlk : Block := { bytesBlock "abc".toUTF8 0 with m1 := 0x01 }
  let smuggledRoot := Ix.Crypto.Blake2b512.compress
    (initState512 (leafSalt 0 3 true) DomainTag.ixB2mLeaf.personal) smuggledBlk 3 0 true
  expectErr "B2M16 verify_leaf_single_block rejects smuggled trailing byte" <|
    prep.run "B2M16::verify_leaf_single_block"
      [digestVal smuggledRoot, blockVal smuggledBlk, u64Val 0, .field 3, .field 1] 50000 hProv
  let smuggledFinal300 : Block := { bytesBlock chunk300 256 with m15 := 0x42 }
  expectErr "B2M16 final leaf_block_step rejects smuggled trailing byte" <|
    prep.run "B2M16::leaf_block_step"
      [h2Val, blockVal smuggledFinal300, u64Val 300, .field 1] 50000 hProv
  -- P1-3.A: dishonest `b2m.pad_mask8` hint trying to mask a smuggled byte MUST fail!
  let dishonestPadHint : HintDispatcher F := fun ch key =>
    match ch, key with
    | "b2m.pad_mask8", _ => .ok (.tuple (List.replicate 8 (.field 1)))
    | _, _ => Blake2bCore.hints (Aiur.Library.U64.hints ZMod.val) ch key
  expectErr "B2M16 rejects dishonest b2m.pad_mask8 hint on smuggled block" <|
    prep.run "B2M16::verify_leaf_single_block"
      [digestVal smuggledRoot, blockVal smuggledBlk, u64Val 0, .field 3, .field 1] 50000
      (prep.environment.source.checkedHints dishonestPadHint)
  passed := passed + 10

  pure passed

/-! ## Suite 2: `Int8Quire` (`INT8 × INT8 → Int32`) -/

private def runInt8QuireTests (prep : Modules.Prepared Float.Int8Quire.program) : IO Nat := do
  let hProv := prep.environment.source.checkedHints (Float.Int8Quire.hints)
  let mut passed : Nat := 0

  -- 1. Boundary `-128 × -128 = +16384` and `-128 × 127 = -16256` via `checked_mac`
  let (r1, _) ← expectOk "Int8Quire checked_mac (-128)*(-128)" <|
    prep.run "Int8Quire::checked_mac" [.field 0, .field (fieldOfInt (-128)), .field (fieldOfInt (-128))] 10000 hProv
  assertEq "Int8Quire (-128)*(-128)" r1 (.field (16384 : F))
  let (r2, _) ← expectOk "Int8Quire checked_mac (-128)*127" <|
    prep.run "Int8Quire::checked_mac" [r1, .field (fieldOfInt (-128)), .field (fieldOfInt 127)] 10000 hProv
  assertEq "Int8Quire 16384 + (-128)*127 = 128" r2 (.field (128 : F))
  passed := passed + 2

  -- 2. 16-lane mixed signed dot product & worst-case `16 × (-128) × (-128) = 262144`
  let a1 : List Int := [-128, 127, -1, 0, 42, -99, 64, -64, 127, -128, 3, -5, 17, -19, 100, -100]
  let b1 : List Int := [-128, -128, 127, -128, -3, 7, -64, 64, 127, 127, -11, -13, 2, 5, -1, 1]
  let expectedZ1 := int8DotZ a1 b1
  let a1Val : SourceValue F := .tuple (a1.map fun z => .field (fieldOfInt z))
  let b1Val : SourceValue F := .tuple (b1.map fun z => .field (fieldOfInt z))
  let (dot1, _) ← expectOk "Int8Quire dot_tile16 mixed" <|
    prep.run "Int8Quire::dot_tile16" [.field 0, a1Val, b1Val] 10000 hProv
  match dot1 with
  | .field f => assertEq "Int8Quire dot_tile16 decoded == Z" (decodeSigned f) expectedZ1
  | _ => failIO "Int8Quire dot_tile16 non-field output"
  let (ver1, _) ← expectOk "Int8Quire verify_dot_tile16 mixed" <|
    prep.run "Int8Quire::verify_dot_tile16" [a1Val, b1Val, .field (fieldOfInt expectedZ1)] 10000 hProv
  assertEq "Int8Quire verify_dot_tile16 return" ver1 (.field 1)
  let (verC1, _) ← expectOk "Int8Quire verify_checked_dot_tile16 mixed" <|
    prep.run "Int8Quire::verify_checked_dot_tile16" [a1Val, b1Val, .field (fieldOfInt expectedZ1)] 50000 hProv
  assertEq "Int8Quire verify_checked_dot_tile16 return" verC1 (.field 1)
  passed := passed + 3

  -- 3. Worst-case boundary tile + Split-K associativity (`tile1 + tile2 == tile2 + tile1`)
  let allMin : List Int := List.replicate 16 (-128)
  let allMinVal : SourceValue F := .tuple (allMin.map fun z => .field (fieldOfInt z))
  let (dotBoundary, _) ← expectOk "Int8Quire dot_tile16 all -128" <|
    prep.run "Int8Quire::dot_tile16" [.field 0, allMinVal, allMinVal] 10000 hProv
  assertEq "Int8Quire 16 * (-128)^2" dotBoundary (.field (262144 : F))
  let (splitFwd, _) ← expectOk "Int8Quire split-K fwd" <|
    prep.run "Int8Quire::dot_tile16" [dot1, allMinVal, allMinVal] 10000 hProv
  let (splitRev, _) ← expectOk "Int8Quire split-K rev" <|
    prep.run "Int8Quire::dot_tile16" [dotBoundary, a1Val, b1Val] 10000 hProv
  assertEq "Int8Quire Split-K associativity" splitFwd splitRev
  passed := passed + 2

  -- 4. Negative controls (MUST fail)
  expectErr "Int8Quire checked_mac rejects +128" <|
    prep.run "Int8Quire::checked_mac" [.field 0, .field (128 : F), .field 1] 10000 hProv
  expectErr "Int8Quire checked_mac rejects -129" <|
    prep.run "Int8Quire::checked_mac" [.field 0, .field (fieldOfInt (-129)), .field 1] 10000 hProv
  expectErr "Int8Quire verify_dot_tile16 rejects off-by-1" <|
    prep.run "Int8Quire::verify_dot_tile16" [a1Val, b1Val, .field (fieldOfInt (expectedZ1 + 1))] 10000 hProv
  -- P1-3.B: `verify_checked_dot_tile16` MUST reject out-of-range inputs (> 127 or < -128) in-circuit!
  let badA1Val : SourceValue F := .tuple ((128 :: a1.tail).map fun z => .field (fieldOfInt z))
  let badExp1 := int8DotZ (128 :: a1.tail) b1
  expectErr "Int8Quire verify_checked_dot_tile16 rejects +128" <|
    prep.run "Int8Quire::verify_checked_dot_tile16" [badA1Val, b1Val, .field (fieldOfInt badExp1)] 50000 hProv
  let badB1Val : SourceValue F := .tuple ((-129 :: b1.tail).map fun z => .field (fieldOfInt z))
  let badExp2 := int8DotZ a1 (-129 :: b1.tail)
  expectErr "Int8Quire verify_checked_dot_tile16 rejects -129" <|
    prep.run "Int8Quire::verify_checked_dot_tile16" [a1Val, badB1Val, .field (fieldOfInt badExp2)] 50000 hProv
  let dishonestInt8 : HintDispatcher F := fun ch key =>
    match ch, key with
    | "int8.bits", _ => .ok (.tuple [.field 1, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0])
    | _, _ => .error .unavailable
  expectErr "Int8Quire rejects dishonest int8.bits hint" <|
    prep.run "Int8Quire::checked_mac" [.field 0, .field (42 : F), .field 1] 10000
      (prep.environment.source.checkedHints dishonestInt8)
  passed := passed + 6

  pure passed

/-! ## Suite 3: `Fp8Quire` & `Fp8QuireLut` (`FP8 E4M3FN → Int64`) -/

private def runFp8QuireTests
    (prep : Modules.Prepared Float.Fp8Quire.program)
    (prepLut : Modules.Prepared Float.Fp8Quire.lutProgram) : IO Nat := do
  let mut passed : Nat := 0

  -- 1. Decode exactness across subnormals, signed zeros, normals, max finite (`±448.0`)
  let decodeCases : List (Nat × Int) := [
    (0x00, 0),       -- +0.0
    (0x80, 0),       -- -0.0
    (0x01, 1),       -- +2^-9 (smallest subnormal)
    (0x07, 7),       -- +7 * 2^-9 (largest subnormal)
    (0x81, -1),      -- -2^-9
    (0x38, 512),     -- +1.0 = 512 * 2^-9
    (0xB8, -512),    -- -1.0
    (0x7E, 229376),  -- +448.0 = 448 * 512
    (0xFE, -229376)  -- -448.0
  ]
  for (code, expected) in decodeCases do
    let (v, _) ← expectOk s!"Fp8Quire decode 0x{Nat.toDigits 16 code |> String.ofList}" <|
      prep.run "Fp8Quire::decode_e4m3fn" [.field (code : F)] 10000
    match v with
    | .field f => assertEq s!"Fp8Quire decode {code}" (decodeSigned f) expected
    | _ => failIO "Fp8Quire decode non-field"
    passed := passed + 1

  -- 2. 16-lane mixed dot product in BOTH `Fp8Quire` and `Fp8QuireLut`
  let fa : List UInt8 := [0x01, 0x07, 0x81, 0x38, 0xB8, 0x7E, 0xFE, 0x00, 0x80, 0x40, 0xC0, 0x20, 0xA0, 0x7D, 0xFD, 0x3C]
  let fb : List UInt8 := [0x01, 0x81, 0x07, 0x38, 0x38, 0x7E, 0x7E, 0x7E, 0xFE, 0xC0, 0x40, 0xA0, 0x20, 0x01, 0x81, 0xBC]
  let expectedScaled := fp8DotScaledZ fa fb
  let faVal : SourceValue F := .tuple (fa.map fun c => .field (c.toNat : F))
  let fbVal : SourceValue F := .tuple (fb.map fun c => .field (c.toNat : F))
  let (d1, _) ← expectOk "Fp8Quire dot_tile16" <|
    prep.run "Fp8Quire::dot_tile16" [.field 0, faVal, fbVal] 50000
  let (dLut, _) ← expectOk "Fp8QuireLut dot_tile16_lut" <|
    prepLut.run "Fp8QuireLut::dot_tile16_lut" [.field 0, faVal, fbVal] 50000
  assertEq "Fp8Quire == Fp8QuireLut" d1 dLut
  match d1 with
  | .field f =>
    assertEq "Fp8Quire dot_tile16 == fp8DotScaledZ" (decodeSigned f) expectedScaled
    assertEq "Fp8Quire dot_tile16 == fp8DotQ * 2^18"
      (decide ((decodeSigned f : ℚ) = fp8DotQ fa fb * ((2 ^ 18 : Nat) : ℚ))) true
  | _ => failIO "Fp8Quire dot_tile16 non-field"
  let (ver, _) ← expectOk "Fp8Quire verify_dot_tile16" <|
    prep.run "Fp8Quire::verify_dot_tile16" [faVal, fbVal, .field (fieldOfInt expectedScaled)] 50000
  assertEq "Fp8Quire verify_dot_tile16 return" ver (.field 1)
  passed := passed + 3

  -- 3. Negative controls: NaN ingress `0x7F` and `0xFF` MUST fail closed in BOTH circuits!
  for nanByte in ([0x7F, 0xFF] : List Nat) do
    expectErr s!"Fp8Quire decode rejects NaN {nanByte}" <|
      prep.run "Fp8Quire::decode_e4m3fn" [.field (nanByte : F)] 10000
    expectErr s!"Fp8Quire mac rejects NaN {nanByte} in a" <|
      prep.run "Fp8Quire::mac" [.field 0, .field (nanByte : F), .field (0x38 : F)] 10000
    expectErr s!"Fp8Quire mac rejects NaN {nanByte} in b" <|
      prep.run "Fp8Quire::mac" [.field 0, .field (0x38 : F), .field (nanByte : F)] 10000
    expectErr s!"Fp8QuireLut mac_lut rejects NaN {nanByte} in a" <|
      prepLut.run "Fp8QuireLut::mac_lut" [.field 0, .field (nanByte : F), .field (0x38 : F)] 10000
    expectErr s!"Fp8QuireLut mac_lut rejects NaN {nanByte} in b" <|
      prepLut.run "Fp8QuireLut::mac_lut" [.field 0, .field (0x38 : F), .field (nanByte : F)] 10000
    passed := passed + 5

  pure passed

/-! ## Suite 4: `Fp32Hinted` (`"fp.round"` IEEE-754 Binary32 RNE) -/

private def runFp32HintedTests (prep : Modules.Prepared Float.Fp32Hinted.program) : IO Nat := do
  let hProv := prep.environment.source.checkedHints (Float.Fp32Hinted.hints)
  let mut passed : Nat := 0

  -- 1. `fp32_mul` positive tests (normals, tie-to-even, subnormals, signed zero, underflow, overflow)
  let mulCases : List (String × UInt32 × UInt32 × UInt32) := [
    ("1.5 * 2.5 = 3.75",            0x3FC00000, 0x40200000, 0x40700000),
    ("-0.0 * 1.0 = -0.0",           0x80000000, 0x3F800000, 0x80000000),
    ("-0.0 * -0.0 = +0.0",          0x80000000, 0x80000000, 0x00000000),
    ("mul tie-to-even (stay even)", 0x3FC00000, 0x3F800001, 0x3FC00002), -- 1.5 * (1 + 2^-23) = 1.5 + 1.5*2^-23 -> 1.5 + 2*2^-23? wait: check spec!
    ("mul tie-to-even (even LSB)",  0x3F800001, 0x3F800000, 0x3F800001),
    ("mul tie-to-even exact 0.5u0", 0x3FC00000, 0x3F800002, 0x3FC00003),
    ("mul subnormal * 2.0",         0x00000001, 0x40000000, 0x00000002),
    ("mul subnormal carry->normal", 0x00400000, 0x40000000, 0x00800000),
    ("mul deep underflow -> -0.0",  0x80000001, 0x00000001, 0x80000000),
    ("mul overflow -> +Inf",        0x7F7FFFFF, 0x40000000, 0x7F800000),
    ("mul neg overflow -> -Inf",    0xFF7FFFFF, 0x40000000, 0xFF800000)
  ]
  for (label, a, b, _) in mulCases do
    let expected := fp32MulRneSpec a b
    let (res, _) ← expectOk s!"fp32_mul {label}" <|
      prep.run "Fp32Hinted::fp32_mul" [.field (a.toNat : F), .field (b.toNat : F)] 50000 hProv
    assertEq s!"fp32_mul {label} == spec" res (.field (expected.toNat : F))
    let (v, _) ← expectOk s!"verify_fp32_mul {label}" <|
      prep.run "Fp32Hinted::verify_fp32_mul"
        [.field (a.toNat : F), .field (b.toNat : F), .field (expected.toNat : F)] 50000 hProv
    assertEq s!"verify_fp32_mul {label}" v (.field 1)
    passed := passed + 1

  -- 2. `fp32_add` positive tests (explicit tie-to-even even/odd, subnormal carry, cancellation, signed zero, absorb, overflow)
  let addCases : List (String × UInt32 × UInt32 × UInt32) := [
    ("tie-to-even even LSB stays",   0x3F800000, 0x33800000, 0x3F800000), -- 1.0 + 2^-24 = 1.0
    ("tie-to-even odd LSB rounds",   0x3F800001, 0x33800000, 0x3F800002), -- (1+2^-23) + 2^-24 = 1+2^-22
    ("above tie rounds up",          0x3F800000, 0x33800001, 0x3F800001), -- 1.0 + (2^-24 + eps) = 1+2^-23
    ("subnormal->normal carry",      0x007FFFFF, 0x00000001, 0x00800000),
    ("cancellation 1+2^-23 - 1",     0x3F800001, 0xBF800000, 0x34000000),
    ("exact cancellation -> +0.0",   0x3FC00000, 0xBFC00000, 0x00000000),
    ("-0.0 + -0.0 = -0.0",           0x80000000, 0x80000000, 0x80000000),
    ("+0.0 + -0.0 = +0.0",           0x00000000, 0x80000000, 0x00000000),
    ("far-exponent absorb",          0x3F800000, 0x2B800000, 0x3F800000), -- 1.0 + 2^-40 = 1.0
    ("FLT_MAX + FLT_MAX = +Inf",     0x7F7FFFFF, 0x7F7FFFFF, 0x7F800000)
  ]
  for (label, a, b, hardExpected) in addCases do
    let specExpected := fp32AddRneSpec a b
    assertEq s!"fp32AddRneSpec sanity {label}" specExpected hardExpected
    let (res, _) ← expectOk s!"fp32_add {label}" <|
      prep.run "Fp32Hinted::fp32_add" [.field (a.toNat : F), .field (b.toNat : F)] 50000 hProv
    assertEq s!"fp32_add {label} == expected" res (.field (hardExpected.toNat : F))
    passed := passed + 1

  -- 3. `fp32_fma` positive tests (true single-rounding FMA + all 6 exponent regimes!)
  let fmaCases : List (String × UInt32 × UInt32 × UInt32 × UInt32) := [
    -- True single-rounding FMA: (1 + 2^-23)^2 - (1 + 2^-22) = 2^-46 = 0x28800000!
    ("true single-rounding FMA",  0x3F800001, 0x3F800001, 0xBF800002, 0x28800000),
    -- Exact zero product + (-0.0) with negative product sign -> -0.0
    ("fma (-0)*1 + (-0) = -0",    0x80000000, 0x3F800000, 0x80000000, 0x80000000),
    -- Far-C absorption (`Ec - Ep >= 52`): 2^-40 * 2^-40 + 1.0 = 1.0
    ("fma Far-C absorb",          0x2B800000, 0x2B800000, 0x3F800000, 0x3F800000),
    -- Mid-C sticky (`30 <= Ec - Ep <= 51`): 2^-20 * 2^-20 + (1.0 - 2^-23) -> sticky affects tie!
    ("fma Mid-C sticky",          0x35800000, 0x35800000, 0x3F800000, 0x3F800000),
    -- Mid-P sticky (`6 <= Ep - Ec <= 26`): 1.0 * 1.0 + 2^-24 = 1.0 (even tie), vs (1+2^-23)*1 + 2^-24 = 1+2^-22
    ("fma Mid-P sticky even",     0x3F800000, 0x3F800000, 0x33800000, 0x3F800000),
    ("fma Mid-P sticky odd",      0x3F800001, 0x3F800000, 0x33800000, 0x3F800002),
    -- Far-P sticky (`Ep - Ec >= 27`): 2^20 * 2^20 + 1.0 = 2^40
    ("fma Far-P sticky",          0x49800000, 0x49800000, 0x3F800000, 0x53800000),
    -- FMA overflow (`Ep >= 107`): FLT_MAX * 2.0 + (-FLT_MAX) = FLT_MAX (Wait: exact FMA = +FLT_MAX, NOT +Inf!)
    ("fma huge P cancellation",   0x7F7FFFFF, 0x40000000, 0xFF7FFFFF, 0x7F7FFFFF),
    -- FMA true overflow: FLT_MAX * 4.0 + (-FLT_MAX) = +Inf!
    ("fma true overflow -> +Inf", 0x7F7FFFFF, 0x40800000, 0xFF7FFFFF, 0x7F800000)
  ]
  for (label, a, b, c, hardExpected) in fmaCases do
    let specExpected := fp32FmaRneSpec a b c
    assertEq s!"fp32FmaRneSpec sanity {label}" specExpected hardExpected
    let (res, _) ← expectOk s!"fp32_fma {label}" <|
      prep.run "Fp32Hinted::fp32_fma"
        [.field (a.toNat : F), .field (b.toNat : F), .field (c.toNat : F)] 50000 hProv
    assertEq s!"fp32_fma {label} == expected" res (.field (hardExpected.toNat : F))
    passed := passed + 1

  -- 4. Negative controls (MUST fail)
  -- Reject NaN and +Inf inputs
  expectErr "Fp32Hinted mul rejects qNaN input" <|
    prep.run "Fp32Hinted::fp32_mul" [.field (0x7FC00000 : F), .field (0x3F800000 : F)] 50000 hProv
  expectErr "Fp32Hinted add rejects +Inf input" <|
    prep.run "Fp32Hinted::fp32_add" [.field (0x7F800000 : F), .field (0x3F800000 : F)] 50000 hProv
  expectErr "Fp32Hinted fma rejects -Inf input" <|
    prep.run "Fp32Hinted::fp32_fma"
      [.field (0x3F800000 : F), .field (0x3F800000 : F), .field (0xFF800000 : F)] 50000 hProv
  -- Reject 1-ULP wrong tie-to-even output (`1.0 + 2^-24` claimed as `1.0 + 2^-23`)
  expectErr "Fp32Hinted verify_fp32_add rejects wrong tie-break" <|
    prep.run "Fp32Hinted::verify_fp32_add"
      [.field (0x3F800000 : F), .field (0x33800000 : F), .field (0x3F800001 : F)] 50000 hProv
  -- Reject double-rounded result on true FMA (`(1+2^-23)^2 - (1+2^-22)` claimed as `0.0`)
  expectErr "Fp32Hinted verify_fp32_fma rejects double-rounded 0.0" <|
    prep.run "Fp32Hinted::verify_fp32_fma"
      [.field (0x3F800001 : F), .field (0x3F800001 : F), .field (0xBF800002 : F), .field 0] 50000 hProv
  -- Reject dishonest `"fp.round"` hint (prover tries to output `0x3F800001` instead of `0x3F800000`)
  let dishonestFpRound : HintDispatcher F := fun ch key =>
    match ch, key with
    | "fp.round", .tuple [.field k0, .field k1, _, _, _] =>
      if k0 == (7 : F) && k1 == (1 : F) then .ok (.field (0x3F800001 : F))
      else Float.Fp32Hinted.hints (fun _ _ => .error .unavailable) ch key
    | _, _ => Float.Fp32Hinted.hints (fun _ _ => .error .unavailable) ch key
  expectErr "Fp32Hinted rejects dishonest fp.round hint" <|
    prep.run "Fp32Hinted::fp32_add" [.field (0x3F800000 : F), .field (0x33800000 : F)] 50000
      (prep.environment.source.checkedHints dishonestFpRound)
  passed := passed + 6

  pure passed

/-! ## Suite 5: Packed 12-Round `Blake2bPacked` (`WordP` + `blake2b_round1` + Fiat-Shamir) -/

private def runBlake2bPackedTests (prep : Modules.Prepared Matmul.Blake2bPacked.program) : IO Nat := do
  let exp ← expectOk "exportExecution Blake2bPacked" prep.exportExecution
  let pb := prepareClean exp.bytecode
  let mut passed : Nat := 0

  -- 1. Parity of `compress_packed_checked` vs RFC 7693 `Ix.Crypto.Blake2b512.compress`
  let blk := bytesBlock "abc".toUTF8 0
  let expectedAbc := Ix.Crypto.Blake2b512.compress matInitDigest blk 3 0 true
  let outAbc ← expectOk "Blake2bPacked compress_packed_checked" <|
    runClean pb "Blake2bPacked::compress_packed_checked"
      [digestPVal matInitDigest, block128PVal blk, wordPVal 3, wordPVal 0, .field 1] #[]
  assertEq "Blake2bPacked compress == RFC 7693" (digestOfFlatFp? outAbc) (some expectedAbc)
  passed := passed + 1

  -- 2. Parity of `b2m_leaf_init_packed` & `b2m_node_compress_packed` vs `Ix.Address.B2M16`
  let c0 : ByteArray := ByteArray.mk ((Array.range 64).map fun i => ((i * 19 + 7) % 256).toUInt8)
  let c1 : ByteArray := ByteArray.mk ((Array.range 37).map fun i => ((i * 23 + 3) % 256).toUInt8)
  let cv0 := Ix.Address.B2M16.hashLeaf c0 0 false
  let cv1 := Ix.Address.B2M16.hashLeaf c1 1 false
  let expNode := Ix.Address.B2M16.hashNode cv0 cv1 true
  let hInit ← expectOk "Blake2bPacked b2m_leaf_init_packed" <|
    runClean pb "Blake2bPacked::b2m_leaf_init_packed" [wordPVal 0, .field 64, .field 0] #[]
  let hInitDig ← match digestOfFlatFp? hInit with
    | some d => pure d | none => failIO "b2m_leaf_init_packed bad width"
  let cv0Out ← expectOk "Blake2bPacked leaf compress" <|
    runClean pb "Blake2bPacked::compress_packed_checked"
      [digestPVal hInitDig, block128PVal (bytesBlock c0 0), wordPVal 64, wordPVal 0, .field 1] #[]
  assertEq "Blake2bPacked leaf == B2M16.hashLeaf" (digestOfFlatFp? cv0Out) (some cv0)
  let nodeOut ← expectOk "Blake2bPacked b2m_node_compress_packed" <|
    runClean pb "Blake2bPacked::b2m_node_compress_packed"
      [digestPVal cv0, digestPVal cv1, .field 1] #[]
  assertEq "Blake2bPacked node == B2M16.hashNode" (digestOfFlatFp? nodeOut) (some expNode)
  passed := passed + 2

  -- 3. Parity of `fs_commit_matmul_meta` & `fs_squeeze5_gl`
  let fsRef := fsCommitMatmulMeta 1 16 16 16 cv0 cv1 expNode
  let fsOut ← expectOk "Blake2bPacked fs_commit_matmul_meta" <|
    runClean pb "Blake2bPacked::fs_commit_matmul_meta"
      [.field 1, .field 16, .field 16, .field 16, digestPVal cv0, digestPVal cv1, digestPVal expNode] #[]
  assertEq "Blake2bPacked fs_commit == Lean ref" (digestOfFlatFp? fsOut) (some fsRef)
  let sqzRef := fsSqueeze5GL fsRef
  let sqzOut ← expectOk "Blake2bPacked fs_squeeze5_gl" <|
    runClean pb "Blake2bPacked::fs_squeeze5_gl" [digestPVal fsRef] #[]
  assertEq "Blake2bPacked fs_squeeze5 == Lean ref" sqzOut
    (sqzRef.toArray.map Aiur.Execution.CleanRoom.Fp.ofZMod)
  passed := passed + 2

  pure passed

/-! ## Suite 6: Flat-Loop Fused `DirectMatmulTile16` Baseline (`INT8` & `FP8`) -/

private def runDirectMatmulTests (prep : Modules.Prepared directMatmulProgram) : IO Nat := do
  let mut passed : Nat := 0
  let m := 16; let k := 16; let n := 16

  -- 1. INT8 positive (`16 × 16 × 16`)
  let aI := genInt8Tensor (m * k) 101 127
  let bI := genInt8Tensor (k * n) 202 127
  let cI := matmulInt8 m k n aI bI
  let bIT := transposeArray k n bI
  let arenasI := #[intsToFields aI, intsToFields bIT, intsToFields cI]
  let (resI, _) ← expectOk "DirectMatmul int8 16x16" <|
    prep.run "DirectMatmul::verify_direct_int8" [.field 16, .field 1, .field 16] 200000
      (prep.environment.source.checkedHints (streamHints arenasI))
  assertEq "DirectMatmul int8 return" resI (.field 1)
  passed := passed + 1

  -- 2. FP8 positive (`16 × 16 × 16`)
  let finArr := finiteByteCodes.toArray
  let aF : Array UInt8 := (Array.range (m * k)).map fun i => UInt8.ofNat finArr[(i * 17 + 5) % finArr.size]!
  let bF : Array UInt8 := (Array.range (k * n)).map fun i => UInt8.ofNat finArr[(i * 31 + 11) % finArr.size]!
  let cF := matmulFp8Quire m k n aF bF
  let bFT := transposeArray k n bF
  let arenasF := #[bytesToFields aF, bytesToFields bFT, intsToFields cF]
  let (resF, _) ← expectOk "DirectMatmul fp8 16x16" <|
    prep.run "DirectMatmul::verify_direct_fp8" [.field 16, .field 1, .field 16] 200000
      (prep.environment.source.checkedHints (streamHints arenasF))
  assertEq "DirectMatmul fp8 return" resF (.field 1)
  passed := passed + 1

  -- 3. Negative controls: tampered C, INT8 +128/-129, FP8 NaN 0x7F/0xFF
  let cIBad := cI.set! 77 (cI[77]! + 1)
  expectErr "DirectMatmul int8 rejects 1-entry tampered C" <|
    prep.run "DirectMatmul::verify_direct_int8" [.field 16, .field 1, .field 16] 200000
      (prep.environment.source.checkedHints (streamHints #[intsToFields aI, intsToFields bIT, intsToFields cIBad]))
  let aIBad128 := (intsToFields aI).set! 3 (128 : F)
  expectErr "DirectMatmul int8 rejects +128" <|
    prep.run "DirectMatmul::verify_direct_int8" [.field 16, .field 1, .field 16] 200000
      (prep.environment.source.checkedHints (streamHints #[aIBad128, intsToFields bIT, intsToFields cI]))
  let aIBadNeg := (intsToFields aI).set! 3 (fieldOfInt (-129))
  expectErr "DirectMatmul int8 rejects -129" <|
    prep.run "DirectMatmul::verify_direct_int8" [.field 16, .field 1, .field 16] 200000
      (prep.environment.source.checkedHints (streamHints #[aIBadNeg, intsToFields bIT, intsToFields cI]))
  let aFNan1 := (bytesToFields aF).set! 9 (0x7F : F)
  expectErr "DirectMatmul fp8 rejects 0x7F NaN" <|
    prep.run "DirectMatmul::verify_direct_fp8" [.field 16, .field 1, .field 16] 200000
      (prep.environment.source.checkedHints (streamHints #[aFNan1, bytesToFields bFT, intsToFields cF]))
  let bFNan2 := (bytesToFields bFT).set! 15 (0xFF : F)
  expectErr "DirectMatmul fp8 rejects 0xFF NaN" <|
    prep.run "DirectMatmul::verify_direct_fp8" [.field 16, .field 1, .field 16] 200000
      (prep.environment.source.checkedHints (streamHints #[bytesToFields aF, bFNan2, intsToFields cF]))
  passed := passed + 5

  pure passed

/-! ## Suite 7: Hash-Free `FreivaldsCore` (`k=5` in `Fp`, `k=1` in `Fp^5`, Batched Q/K/V) -/

private def runFreivaldsCoreTests (prep : Modules.Prepared freivaldsCoreProgram) : IO Nat := do
  let mut passed : Nat := 0
  let m := 16; let k := 16; let n := 16
  let alphaVal : SourceValue F := .tuple [.field 7, .field 19, .field 101, .field 997, .field 65537]
  let gammaF : F := (31337 : F)

  let aI := genInt8Tensor (m * k) 301 127
  let bI := genInt8Tensor (k * n) 302 127
  let cI := matmulInt8 m k n aI bI
  let arenasI := #[intsToFields aI, intsToFields bI, intsToFields cI]

  let finArr := finiteByteCodes.toArray
  let aF : Array UInt8 := (Array.range (m * k)).map fun i => UInt8.ofNat finArr[(i * 29 + 3) % finArr.size]!
  let bF : Array UInt8 := (Array.range (k * n)).map fun i => UInt8.ofNat finArr[(i * 41 + 17) % finArr.size]!
  let cF := matmulFp8Quire m k n aF bF
  let arenasF := #[bytesToFields aF, bytesToFields bF, intsToFields cF]

  -- 1. `k = 5` in `Fp` (INT8 & FP8)
  let (r1, _) ← expectOk "FreivaldsCore int8 k5" <|
    prep.run "FreivaldsCore::verify_core_int8_k5" [.field 16, .field 1, .field 1, alphaVal] 100000
      (prep.environment.source.checkedHints (streamHints arenasI))
  assertEq "FreivaldsCore int8 k5 ret" r1 (.field 1)
  let (r2, _) ← expectOk "FreivaldsCore fp8 k5" <|
    prep.run "FreivaldsCore::verify_core_fp8_k5" [.field 16, .field 1, .field 1, alphaVal] 100000
      (prep.environment.source.checkedHints (streamHints arenasF))
  assertEq "FreivaldsCore fp8 k5 ret" r2 (.field 1)
  passed := passed + 2

  -- 2. `k = 1` in `Fp^5 = Fp[X]/(X^5 - 3)` (INT8 & FP8)
  let (r3, _) ← expectOk "FreivaldsCore int8 ext5" <|
    prep.run "FreivaldsCore::verify_core_int8_ext5" [.field 16, .field 1, .field 1, alphaVal] 100000
      (prep.environment.source.checkedHints (streamHints arenasI))
  assertEq "FreivaldsCore int8 ext5 ret" r3 (.field 1)
  let (r4, _) ← expectOk "FreivaldsCore fp8 ext5" <|
    prep.run "FreivaldsCore::verify_core_fp8_ext5" [.field 16, .field 1, .field 1, alphaVal] 100000
      (prep.environment.source.checkedHints (streamHints arenasF))
  assertEq "FreivaldsCore fp8 ext5 ret" r4 (.field 1)
  passed := passed + 2

  -- 3. Batched Q/K/V right-Freivalds (INT8 & FP8)
  let bI2 := genInt8Tensor (k * n) 303 127
  let bI3 := genInt8Tensor (k * n) 304 127
  let qI := matmulInt8 m k n aI bI
  let kI := matmulInt8 m k n aI bI2
  let vI := matmulInt8 m k n aI bI3
  let qkvArenasI := #[intsToFields aI, intsToFields (bI ++ bI2 ++ bI3), intsToFields (qI ++ kI ++ vI)]
  let (r5, _) ← expectOk "FreivaldsCore QKV int8" <|
    prep.run "FreivaldsCore::verify_core_qkv_int8" [.field 16, .field 1, .field 1, alphaVal, .field gammaF] 200000
      (prep.environment.source.checkedHints (streamHints qkvArenasI))
  assertEq "FreivaldsCore QKV int8 ret" r5 (.field 1)

  let bF2 : Array UInt8 := (Array.range (k * n)).map fun i => UInt8.ofNat finArr[(i * 53 + 7) % finArr.size]!
  let bF3 : Array UInt8 := (Array.range (k * n)).map fun i => UInt8.ofNat finArr[(i * 71 + 19) % finArr.size]!
  let qF := matmulFp8Quire m k n aF bF
  let kF := matmulFp8Quire m k n aF bF2
  let vF := matmulFp8Quire m k n aF bF3
  let qkvArenasF := #[bytesToFields aF, bytesToFields (bF ++ bF2 ++ bF3), intsToFields (qF ++ kF ++ vF)]
  let (r6, _) ← expectOk "FreivaldsCore QKV fp8" <|
    prep.run "FreivaldsCore::verify_core_qkv_fp8" [.field 16, .field 1, .field 1, alphaVal, .field gammaF] 200000
      (prep.environment.source.checkedHints (streamHints qkvArenasF))
  assertEq "FreivaldsCore QKV fp8 ret" r6 (.field 1)
  passed := passed + 2

  -- 4. Negative controls (1-entry tampered C in k5/ext5/QKV, INT8 ±129, FP8 NaN)
  let cIBad := cI.set! 133 (cI[133]! + 1)
  expectErr "FreivaldsCore int8 k5 rejects 1-entry tampered C" <|
    prep.run "FreivaldsCore::verify_core_int8_k5" [.field 16, .field 1, .field 1, alphaVal] 100000
      (prep.environment.source.checkedHints (streamHints #[intsToFields aI, intsToFields bI, intsToFields cIBad]))
  expectErr "FreivaldsCore int8 ext5 rejects 1-entry tampered C" <|
    prep.run "FreivaldsCore::verify_core_int8_ext5" [.field 16, .field 1, .field 1, alphaVal] 100000
      (prep.environment.source.checkedHints (streamHints #[intsToFields aI, intsToFields bI, intsToFields cIBad]))
  let kIBad := kI.set! 42 (kI[42]! - 1)
  expectErr "FreivaldsCore QKV int8 rejects 1-entry tampered K" <|
    prep.run "FreivaldsCore::verify_core_qkv_int8" [.field 16, .field 1, .field 1, alphaVal, .field gammaF] 200000
      (prep.environment.source.checkedHints (streamHints #[intsToFields aI, intsToFields (bI ++ bI2 ++ bI3), intsToFields (qI ++ kIBad ++ vI)]))
  let aBad129 := (intsToFields aI).set! 5 (fieldOfInt (-129))
  expectErr "FreivaldsCore int8 rejects -129" <|
    prep.run "FreivaldsCore::verify_core_int8_k5" [.field 16, .field 1, .field 1, alphaVal] 100000
      (prep.environment.source.checkedHints (streamHints #[aBad129, intsToFields bI, intsToFields cI]))
  let bNan := (bytesToFields bF).set! 11 (0x7F : F)
  expectErr "FreivaldsCore fp8 ext5 rejects 0x7F NaN" <|
    prep.run "FreivaldsCore::verify_core_fp8_ext5" [.field 16, .field 1, .field 1, alphaVal] 100000
      (prep.environment.source.checkedHints (streamHints #[bytesToFields aF, bNan, intsToFields cF]))
  passed := passed + 5

  pure passed

/-! ## Suite 8: Standalone Sound `FreivaldsCommitted` (Raw + Multi-Chunk `TensorBlobV1` `B2M16`) -/

private def runFreivaldsCommittedTests (prep : Modules.Prepared freivaldsCommittedProgram) : IO Nat := do
  let exp ← expectOk "exportExecution FreivaldsCommitted" prep.exportExecution
  let bc := prepareClean exp.bytecode
  let mut passed : Nat := 0
  let m := 16; let k := 16; let n := 16

  -- 1. INT8 raw mode (`verify_committed_int8`) + single-chunk `TensorBlobV1` (`verify_committed_int8_blob`)
  let aI := genInt8Tensor (m * k) 501 127
  let bI := genInt8Tensor (k * n) 502 127
  let cI := matmulInt8 m k n aI bI
  let rootAI := hashMatrixBytes (encodeInt8MatrixBytes aI)
  let rootBI := hashMatrixBytes (encodeInt8MatrixBytes bI)
  let rootCI := hashMatrixBytes (encodeInt32BiasedBytes cI)
  let (_, blobRootBI) ← match tensorBlobV1Int8 k n bI with
    | .ok p => pure p | .error e => failIO s!"tensorBlobV1Int8: {repr e}"
  let arenasI := #[intsToFields aI, intsToFields bI, intsToFields cI]

  let r1 ← expectOk "FreivaldsCommitted int8 raw" <|
    runClean bc "FreivaldsCommitted::verify_committed_int8"
      [.field 1, .field 1, .field 1, digestPVal rootAI, digestPVal rootBI, digestPVal rootCI] arenasI
  assertEq "FreivaldsCommitted int8 raw ret" r1 #[1]
  let r2 ← expectOk "FreivaldsCommitted int8 TensorBlobV1" <|
    runClean bc "FreivaldsCommitted::verify_committed_int8_blob"
      [.field 1, .field 1, .field 1, digestPVal rootAI, digestPVal blobRootBI, digestPVal rootCI] arenasI
  assertEq "FreivaldsCommitted int8 blob ret" r2 #[1]
  passed := passed + 2

  -- 2. MULTI-CHUNK `TensorBlobV1` `B2M16` test (`M=16, K=64, N=256` -> `16,448 B` = 2 chunks!) + helpers
  let aMC := genInt8Tensor (16 * 64) 601 64
  let bMC := genInt8Tensor (64 * 256) 602 64
  let cMC := matmulInt8 16 64 256 aMC bMC
  let rootAMC := hashMatrixBytes (encodeInt8MatrixBytes aMC)
  let (_, blobRootBMC) ← match tensorBlobV1Int8 64 256 bMC with
    | .ok p => pure p | .error e => failIO s!"tensorBlobV1Int8 multi-chunk: {repr e}"
  let rootCMC := hashMatrixBytes (encodeInt32BiasedBytes cMC)
  let rMC ← expectOk "FreivaldsCommitted int8 multi-chunk TensorBlobV1 (16448B, 2 chunks)" <|
    runClean bc "FreivaldsCommitted::verify_committed_int8_blob"
      [.field 1, .field 4, .field 16, digestPVal rootAMC, digestPVal blobRootBMC, digestPVal rootCMC]
      #[intsToFields aMC, intsToFields bMC, intsToFields cMC]
  assertEq "FreivaldsCommitted multi-chunk ret" rMC #[1]
  let cl1 ← expectOk "b2m_chunk_len(65600)" <|
    runClean bc "FreivaldsCommitted::b2m_chunk_len" [.field 65600] #[]
  assertEq "b2m_chunk_len(65600) == (16384, 0)" cl1 #[16384, 0]
  let ls37 ← expectOk "left_split_aux(37, 1)" <|
    runClean bc "FreivaldsCommitted::left_split_aux" [.field 37, .field 1] #[]
  assertEq "leftSplit(37) == 32 (768x768 TensorBlobV1)" ls37 #[32]
  passed := passed + 3

  -- 3. FP8 raw mode (`verify_committed_fp8`) + `TensorBlobV1` (`verify_committed_fp8_blob`)
  let finArr := finiteByteCodes.toArray
  let aF : Array UInt8 := (Array.range (m * k)).map fun i => UInt8.ofNat finArr[(i * 13 + 9) % finArr.size]!
  let bF : Array UInt8 := (Array.range (k * n)).map fun i => UInt8.ofNat finArr[(i * 37 + 1) % finArr.size]!
  let cF := matmulFp8Quire m k n aF bF
  let rootAF := hashMatrixBytes (encodeFp8MatrixBytes aF)
  let rootBF := hashMatrixBytes (encodeFp8MatrixBytes bF)
  let rootCF := hashMatrixBytes (encodeInt64QuireBiasedBytes cF)
  let (_, blobRootBF) ← match tensorBlobV1Fp8 k n bF with
    | .ok p => pure p | .error e => failIO s!"tensorBlobV1Fp8: {repr e}"
  let arenasF := #[bytesToFields aF, bytesToFields bF, intsToFields cF]

  let r3 ← expectOk "FreivaldsCommitted fp8 raw" <|
    runClean bc "FreivaldsCommitted::verify_committed_fp8"
      [.field 1, .field 1, .field 1, digestPVal rootAF, digestPVal rootBF, digestPVal rootCF] arenasF
  assertEq "FreivaldsCommitted fp8 raw ret" r3 #[1]
  let r4 ← expectOk "FreivaldsCommitted fp8 TensorBlobV1" <|
    runClean bc "FreivaldsCommitted::verify_committed_fp8_blob"
      [.field 1, .field 1, .field 1, digestPVal rootAF, digestPVal blobRootBF, digestPVal rootCF] arenasF
  assertEq "FreivaldsCommitted fp8 blob ret" r4 #[1]
  passed := passed + 2

  -- 4. Adversarial negative controls (MUST ALL FAIL!)
  let cIBad := cI.set! 100 (cI[100]! + 1)
  let rootCIBad := hashMatrixBytes (encodeInt32BiasedBytes cIBad)
  expectErr "FreivaldsCommitted int8 rejects 1-entry tampered C (even re-hashed!)" <|
    runClean bc "FreivaldsCommitted::verify_committed_int8_blob"
      [.field 1, .field 1, .field 1, digestPVal rootAI, digestPVal blobRootBI, digestPVal rootCIBad]
      #[intsToFields aI, intsToFields bI, intsToFields cIBad]
  let cFBad := cF.set! 200 (cF[200]! - 1)
  let rootCFBad := hashMatrixBytes (encodeInt64QuireBiasedBytes cFBad)
  expectErr "FreivaldsCommitted fp8 rejects 1-entry tampered C (even re-hashed!)" <|
    runClean bc "FreivaldsCommitted::verify_committed_fp8_blob"
      [.field 1, .field 1, .field 1, digestPVal rootAF, digestPVal blobRootBF, digestPVal rootCFBad]
      #[bytesToFields aF, bytesToFields bF, intsToFields cFBad]
  let aOut129 := (intsToFields aI).set! 2 (129 : F)
  expectErr "FreivaldsCommitted int8 rejects +129" <|
    runClean bc "FreivaldsCommitted::verify_committed_int8"
      [.field 1, .field 1, .field 1, digestPVal rootAI, digestPVal rootBI, digestPVal rootCI]
      #[aOut129, intsToFields bI, intsToFields cI]
  let bOutNeg129 := (intsToFields bI).set! 12 (fieldOfInt (-129))
  expectErr "FreivaldsCommitted int8 rejects -129" <|
    runClean bc "FreivaldsCommitted::verify_committed_int8"
      [.field 1, .field 1, .field 1, digestPVal rootAI, digestPVal rootBI, digestPVal rootCI]
      #[intsToFields aI, bOutNeg129, intsToFields cI]
  let aNan7F := (bytesToFields aF).set! 4 (0x7F : F)
  expectErr "FreivaldsCommitted fp8 rejects 0x7F NaN" <|
    runClean bc "FreivaldsCommitted::verify_committed_fp8"
      [.field 1, .field 1, .field 1, digestPVal rootAF, digestPVal rootBF, digestPVal rootCF]
      #[aNan7F, bytesToFields bF, intsToFields cF]
  let bNanFF := (bytesToFields bF).set! 8 (0xFF : F)
  expectErr "FreivaldsCommitted fp8 rejects 0xFF NaN" <|
    runClean bc "FreivaldsCommitted::verify_committed_fp8_blob"
      [.field 1, .field 1, .field 1, digestPVal rootAF, digestPVal blobRootBF, digestPVal rootCF]
      #[bytesToFields aF, bNanFF, intsToFields cF]
  let badBlobB : Digest64 := { blobRootBI with w0 := blobRootBI.w0 ^^^ 1 }
  expectErr "FreivaldsCommitted rejects wrong TensorBlobV1 weight root" <|
    runClean bc "FreivaldsCommitted::verify_committed_int8_blob"
      [.field 1, .field 1, .field 1, digestPVal rootAI, digestPVal badBlobB, digestPVal rootCI] arenasI
  let badRootA : Digest64 := { rootAI with w7 := rootAI.w7 ^^^ 1 }
  expectErr "FreivaldsCommitted rejects tampered transcript / wrong root_A" <|
    runClean bc "FreivaldsCommitted::verify_committed_int8"
      [.field 1, .field 1, .field 1, digestPVal badRootA, digestPVal rootBI, digestPVal rootCI] arenasI
  passed := passed + 8

  pure passed

/-! ## Suite 9: End-to-End Certified Transformer Block (Mini SwiGLU/GeLU + Unit + Negative Controls) -/

private def runTransformerBlockTests (prep : Modules.Prepared Transformer.Block.program) : IO Nat := do
  let exp ← expectOk "exportExecution TransformerBlock" prep.exportExecution
  let bc := prepareClean exp.bytecode
  let mut passed : Nat := 0

  -- 1. Unit test + negative controls on zero-LUT algebraic RMSNorm (`verify_rmsnorm_row16`)
  let rowX : Array Int := #[10, -20, 30, -40, 50, -60, 15, -25, 5, -5, 12, -12, 8, -8, 1, -1]
  let (rowN, rowYs) := rmsNormRef 1 16 rowX
  let yTrue := rowYs[0]!
  let mkVec8 (arr : Array Int) (off : Nat) : SourceValue F :=
    .tuple ((List.range 8).map fun i => .field (fieldOfInt arr[off + i]!))
  let rmsOk ← expectOk "TransformerBlock verify_rmsnorm_row16" <|
    runClean bc "TransformerBlock::verify_rmsnorm_row16"
      [mkVec8 rowX 0, mkVec8 rowX 8, .field (yTrue : F), mkVec8 rowN 0, mkVec8 rowN 8] #[]
  assertEq "verify_rmsnorm_row16 ret" rmsOk #[1]
  expectErr "RMSNorm rejects dishonest rsqrt hint y + 1" <|
    runClean bc "TransformerBlock::verify_rmsnorm_row16"
      [mkVec8 rowX 0, mkVec8 rowX 8, .field ((yTrue + 1) : F), mkVec8 rowN 0, mkVec8 rowN 8] #[]
  expectErr "RMSNorm rejects dishonest rsqrt hint y - 1" <|
    runClean bc "TransformerBlock::verify_rmsnorm_row16"
      [mkVec8 rowX 0, mkVec8 rowX 8, .field ((yTrue - 1) : F), mkVec8 rowN 0, mkVec8 rowN 8] #[]
  passed := passed + 3

  -- 2. Unit test + negative controls on 2-byte 512-row LUT Softmax (`verify_softmax4`)
  let uScores : List Int := [120, -40, 310, 55]
  let mTrue : Int := 310
  let es4 := uScores.map fun u =>
    let d := (mTrue - u).toNat
    (expHiTable[d / 256]! * expLoTable[d % 256]!) / 65536
  let z4 : Nat := es4.foldl (· + ·) 0
  let ps4 : List Nat := es4.map fun e => (256 * e) / z4
  let uVal : SourceValue F := .tuple (uScores.map fun u => .field (fieldOfInt u))
  let pVal : SourceValue F := .tuple (ps4.map fun p => .field (p : F))
  let smOk ← expectOk "TransformerBlock verify_softmax4" <|
    runClean bc "TransformerBlock::verify_softmax4" [uVal, .field (fieldOfInt mTrue), pVal] #[]
  assertEq "verify_softmax4 ret" smOk #[1]
  expectErr "Softmax rejects dishonest max m + 1" <|
    runClean bc "TransformerBlock::verify_softmax4" [uVal, .field (fieldOfInt (mTrue + 1)), pVal] #[]
  expectErr "Softmax rejects dishonest max m - 1" <|
    runClean bc "TransformerBlock::verify_softmax4" [uVal, .field (fieldOfInt (mTrue - 1)), pVal] #[]
  let badP : SourceValue F := .tuple [
    .field ((ps4[0]! + 1) : F), .field (ps4[1]! : F), .field (ps4[2]! : F), .field (ps4[3]! : F)
  ]
  expectErr "Softmax rejects dishonest normalized probability p0 + 1" <|
    runClean bc "TransformerBlock::verify_softmax4" [uVal, .field (fieldOfInt mTrue), badP] #[]
  passed := passed + 4

  -- 3. Unit test on 256-row piecewise-quadratic SiLU LUT (`eval_silu_pwq`)
  let hiTest : Int := 12
  let loTest : Nat := 7
  let (c0, c1, c2) := siluPwqCoeff hiTest
  let expPwq := c0 + c1 * (loTest : Int) + c2 * ((loTest * loTest : Nat) : Int)
  let pwqOut ← expectOk "TransformerBlock eval_silu_pwq" <|
    runClean bc "TransformerBlock::eval_silu_pwq" [.field (fieldOfInt hiTest), .field (loTest : F)] #[]
  assertEq "eval_silu_pwq exact match" pwqOut #[Aiur.Execution.CleanRoom.Fp.ofZMod (fieldOfInt expPwq)]
  expectErr "eval_silu_pwq rejects lo = 16 out of range" <|
    runClean bc "TransformerBlock::eval_silu_pwq" [.field (fieldOfInt hiTest), .field 16] #[]
  passed := passed + 2

  -- 4. Full End-to-End Mini-Transformer Block (SwiGLU `actMode = 0` AND GeLU `actMode = 1`)
  let wMini := genBlockWeights miniConfig 77
  let xMini := genInt8Tensor (miniConfig.seqLen * miniConfig.dModel) 99 32
  let witSwi ← expectOk "runBlockWitness mini SwiGLU" (runBlockWitness miniConfig wMini xMini)
  let argsSwi : List (SourceValue F) := [
    .field miniConfig.tTiles, .field miniConfig.dTiles, .field miniConfig.ffTiles,
    .field miniConfig.nHeads, .field miniConfig.qShift, .field miniConfig.scoreShift,
    .field miniConfig.actMode,
    digestPVal witSwi.rootX, digestPVal witSwi.rootWeights, digestPVal witSwi.rootOut
  ]
  let tbSwi ← expectOk "TransformerBlock end-to-end mini SwiGLU" <|
    runClean bc "TransformerBlock::verify_transformer_block" argsSwi witSwi.arenas
  assertEq "TransformerBlock mini SwiGLU ret" tbSwi #[1]
  passed := passed + 1

  let cfgGelu : BlockConfig := { miniConfig with actMode := 1 }
  let witGelu ← expectOk "runBlockWitness mini GeLU" (runBlockWitness cfgGelu wMini xMini)
  let argsGelu : List (SourceValue F) := [
    .field cfgGelu.tTiles, .field cfgGelu.dTiles, .field cfgGelu.ffTiles,
    .field cfgGelu.nHeads, .field cfgGelu.qShift, .field cfgGelu.scoreShift,
    .field cfgGelu.actMode,
    digestPVal witGelu.rootX, digestPVal witGelu.rootWeights, digestPVal witGelu.rootOut
  ]
  let tbGelu ← expectOk "TransformerBlock end-to-end mini GeLU" <|
    runClean bc "TransformerBlock::verify_transformer_block" argsGelu witGelu.arenas
  assertEq "TransformerBlock mini GeLU ret" tbGelu #[1]
  passed := passed + 1

  -- 5. Full-block adversarial negative controls (MUST ALL FAIL!)
  let badRw : Digest64 := { witSwi.rootWeights with w3 := witSwi.rootWeights.w3 ^^^ 1 }
  expectErr "TransformerBlock rejects wrong TensorBlobV1 weight manifest root" <|
    runClean bc "TransformerBlock::verify_transformer_block"
      [.field miniConfig.tTiles, .field miniConfig.dTiles, .field miniConfig.ffTiles,
       .field miniConfig.nHeads, .field miniConfig.qShift, .field miniConfig.scoreShift,
       .field miniConfig.actMode,
       digestPVal witSwi.rootX, digestPVal badRw, digestPVal witSwi.rootOut] witSwi.arenas
  let badRout : Digest64 := { witSwi.rootOut with w0 := witSwi.rootOut.w0 ^^^ 1 }
  expectErr "TransformerBlock rejects tampered root_out" <|
    runClean bc "TransformerBlock::verify_transformer_block"
      [.field miniConfig.tTiles, .field miniConfig.dTiles, .field miniConfig.ffTiles,
       .field miniConfig.nHeads, .field miniConfig.qShift, .field miniConfig.scoreShift,
       .field miniConfig.actMode,
       digestPVal witSwi.rootX, digestPVal witSwi.rootWeights, digestPVal badRout] witSwi.arenas
  let ch2 := witSwi.arenas[2]!
  let ch2Bad := ch2.set! 19 (ch2[19]! + 1)
  expectErr "TransformerBlock rejects 1-entry tampered Q_i32" <|
    runClean bc "TransformerBlock::verify_transformer_block" argsSwi (witSwi.arenas.set! 2 ch2Bad)
  let ch3 := witSwi.arenas[3]!
  let ch3BadRms := ch3.set! 224 (ch3[224]! + 1)
  expectErr "TransformerBlock rejects dishonest RMSNorm rsqrt hint" <|
    runClean bc "TransformerBlock::verify_transformer_block" argsSwi (witSwi.arenas.set! 3 ch3BadRms)
  let ch3BadMax := ch3.set! 240 (ch3[240]! + 1)
  expectErr "TransformerBlock rejects dishonest Softmax max hint" <|
    runClean bc "TransformerBlock::verify_transformer_block" argsSwi (witSwi.arenas.set! 3 ch3BadMax)
  passed := passed + 5

  pure passed

end IxCCAiurZkml.Tests

open IxCCAiurZkml.Tests in
def main : IO UInt32 := do
  IO.println "=== IxCCAiurZkml: Formal Aiur Compilation & AIR Column Budgets ==="
  let prepB2M  ← compileAndReport "B2M16"       IxCCAiurZkml.Blake2bCore.program      IxCCAiurZkml.Blake2bCore.publicEntries
  let prepI8   ← compileAndReport "Int8Quire"   IxCCAiurZkml.Float.Int8Quire.program  IxCCAiurZkml.Float.Int8Quire.publicEntries
  let prepFp8  ← compileAndReport "Fp8Quire"    IxCCAiurZkml.Float.Fp8Quire.program   IxCCAiurZkml.Float.Fp8Quire.publicEntries
  let prepLut  ← compileAndReport "Fp8QuireLut" IxCCAiurZkml.Float.Fp8Quire.lutProgram IxCCAiurZkml.Float.Fp8Quire.lutEntries
  let prepFp32 ← compileAndReport "Fp32Hinted"  IxCCAiurZkml.Float.Fp32Hinted.program IxCCAiurZkml.Float.Fp32Hinted.publicEntries
  let prepB2P  ← compileAndReport "Blake2bPacked"      IxCCAiurZkml.Matmul.Blake2bPacked.program         IxCCAiurZkml.Matmul.Blake2bPacked.publicEntries
  let prepDir  ← compileAndReport "DirectMatmul"       IxCCAiurZkml.Matmul.Freivalds.directMatmulProgram IxCCAiurZkml.Matmul.Freivalds.directMatmulEntries
  let prepCore ← compileAndReport "FreivaldsCore"      IxCCAiurZkml.Matmul.Freivalds.freivaldsCoreProgram IxCCAiurZkml.Matmul.Freivalds.freivaldsCoreEntries
  let prepComm ← compileAndReport "FreivaldsCommitted" IxCCAiurZkml.Matmul.Freivalds.freivaldsCommittedProgram IxCCAiurZkml.Matmul.Freivalds.freivaldsCommittedEntries
  let prepTB   ← compileAndReport "TransformerBlock"   IxCCAiurZkml.Transformer.Block.program            IxCCAiurZkml.Transformer.Block.publicEntries

  IO.println "\n=== IxCCAiurZkml: Formal Aiur Execution & Negative-Control Tests ==="
  (← IO.getStdout).flush
  let n1 ← runB2M16Tests prepB2M
  IO.println s!"[PASS] Suite 1 (B2M16 & TensorBlobV1): {n1} checks passed"; (← IO.getStdout).flush
  let n2 ← runInt8QuireTests prepI8
  IO.println s!"[PASS] Suite 2 (Int8Quire INT8->Int32): {n2} checks passed"; (← IO.getStdout).flush
  let n3 ← runFp8QuireTests prepFp8 prepLut
  IO.println s!"[PASS] Suite 3 (Fp8Quire & Fp8QuireLut FP8 E4M3FN->Int64): {n3} checks passed"; (← IO.getStdout).flush
  let n4 ← runFp32HintedTests prepFp32
  IO.println s!"[PASS] Suite 4 (Fp32Hinted IEEE-754 RNE mul/add/fma): {n4} checks passed"; (← IO.getStdout).flush
  let n5 ← runBlake2bPackedTests prepB2P
  IO.println s!"[PASS] Suite 5 (Blake2bPacked WordP + Fiat-Shamir): {n5} checks passed"; (← IO.getStdout).flush
  let n6 ← runDirectMatmulTests prepDir
  IO.println s!"[PASS] Suite 6 (DirectMatmulTile16 flat-loop INT8 & FP8): {n6} checks passed"; (← IO.getStdout).flush
  let n7 ← runFreivaldsCoreTests prepCore
  IO.println s!"[PASS] Suite 7 (FreivaldsCore k5 / ext5 / batched QKV): {n7} checks passed"; (← IO.getStdout).flush
  let n8 ← runFreivaldsCommittedTests prepComm
  IO.println s!"[PASS] Suite 8 (FreivaldsCommitted raw + multi-chunk TensorBlobV1): {n8} checks passed"; (← IO.getStdout).flush
  let n9 ← runTransformerBlockTests prepTB
  IO.println s!"[PASS] Suite 9 (TransformerBlock mini SwiGLU/GeLU + unit + neg controls): {n9} checks passed"; (← IO.getStdout).flush
  IO.println s!"\nALL {n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9} FORMAL AIUR ZK-ML CHECKS PASSED!"
  return 0
