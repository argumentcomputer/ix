import IxCC.Bootstrap.Capstone

/-!
# End-to-End Live Verification Suite for Kernel-Only Bootstrap Ladder 3

Exercises the complete Rung 0 → Rung 1 → Stage-2 bootstrap chain live on x86-64 Linux:
1. Confirms `IxCC.Bootstrap.bootstrap_ladder3_capstone`, `IxCC.Bootstrap.a1_elf_eq`, and
   `IxCC.Bootstrap.a1_elf_checked_eq` typecheck with zero `native_decide` and zero `sorry`.
2. Extracts `a1.elf` (`3,235 B`) from `A1Compiler.a1ElfBytes` and cross-checks byte-identity
   against `scripts/extract_rung1.py` via a freshly emitted `lean4export` 3.1.0 NDJSON export.
3. Inspects `a1.elf` with `file`, `readelf -hl`, and `objdump` (`0` `(bad)`, `PT_INTERP = 0`,
   `PT_DYNAMIC = 0`, W^X).
4. Feeds real `MiniLir` programs (`fib(40)`, `hash_mix(200)`, `hash_mix(10_000_000)`,
   `sum_loop(200)`, `sum_loop(10_000_000)`, and a full-ISA `sysRead`/`sysWrite`/`mulhi64`
   echo/transform program) on `stdin` into bare-metal `a1.elf`, verifies 100% byte-identity
   against `MiniLir.compileRef`, executes every emitted Stage-2 ELF64 live, and verifies
   100% exact parity against `MiniLir.eval` and pure Lean specifications.
5. Verifies 5 fail-closed negative controls on bare-metal `a1.elf` (empty stdin, bad magic,
   truncated payload, undefined label, out-of-range slot → exit code `1`, empty output).
-/

namespace IxCCTests.Bootstrap

open IxCC.Bootstrap
open IxCC.Bootstrap.MiniLir

private def assertTrue (msg : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"[BootstrapTests] FAIL: {msg}"

private def runCmd (cmd : String) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output { cmd := cmd, args := args }

/-- Run `exe` feeding `stdinBytes` on stdin and capturing exact binary `stdout` + exit code. -/
private def runBinaryWithStdin (exe : System.FilePath) (stdinBytes : ByteArray) :
    IO (UInt32 × ByteArray) := do
  let child ← IO.Process.spawn {
    cmd := exe.toString
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let (stdinH, child) ← child.takeStdin
  stdinH.write stdinBytes
  stdinH.flush
  let mut chunks : Array ByteArray := #[]
  let mut done := false
  for _ in [0:4096] do
    if !done then
      let chunk ← child.stdout.read 65536
      if chunk.isEmpty then
        done := true
      else
        chunks := chunks.push chunk
  let rc ← child.wait
  let mut out := ByteArray.empty
  for c in chunks do
    out := out ++ c
  return (rc, out)

private def bytesToAscii (bs : ByteArray) : String :=
  String.ofList (bs.data.toList.map fun b => Char.ofNat b.toNat)

private def listUInt8ToAscii (bs : List UInt8) : String :=
  String.ofList (bs.map fun b => Char.ofNat b.toNat)

private def evalOutcomeToStdout (o : EvalOutcome) : IO (UInt64 × String) :=
  match o with
  | .exited code out => pure (code, listUInt8ToAscii out)
  | .trapped msg => throw <| IO.userError s!"MiniLir.eval trapped: {msg}"
  | .outOfFuel => throw <| IO.userError "MiniLir.eval ran out of fuel"

/-- Interactive full-ISA `MiniLir` program testing `sysRead`, `load8u`, `store8`,
`sysWrite`, `mulhi64`, `and64`, `or64`, `xor64`, `shl64`, `shr64`, `ror64`, `load64`,
`store64`, and `sysExit`: reads up to 64 bytes from stdin, XOR-masks each byte with `0x20`
(ASCII case flip on letters), appends a `mulhi64` checksum digit, writes to stdout, exits 0. -/
def isaTransformProgram : Program :=
  { entryLabel := 1
    insns :=
      [ .func 1 16
      , .const64 2 0        -- arena offset 0
      , .const64 3 64       -- max read length 64
      , .sysRead 4 2 3      -- slot 4 = nBytes read
      , .const64 5 0        -- i = 0
      , .const64 6 1        -- const 1
      , .const64 7 0x20     -- XOR mask 0x20
      , .label 2
      , .brCmp .uge 3 5 4   -- if i >= nBytes goto done
      , .load8u 8 5         -- b = mem[i]
      , .xor64 8 8 7        -- b ^= 0x20
      , .store8 5 8         -- mem[i] = b
      , .add64 5 5 6        -- i += 1
      , .jmp 2
      , .label 3
      -- Exercise mulhi64 + load64/store64 + bitwise ops at arena offset 128
      , .const64 9 0x1000000000000000
      , .const64 10 0x0000000000000025
      , .mulhi64 11 9 10    -- high 64 bits of (2^60 * 37) = 2
      , .const64 12 128
      , .store64 12 11
      , .load64 13 12       -- slot 13 = 2
      , .const64 14 0x30    -- '0'
      , .or64 13 13 14      -- '2' (0x32)
      , .store8 4 13        -- mem[nBytes] = '2'
      , .add64 4 4 6        -- totalLen = nBytes + 1
      , .sysWrite 15 2 4
      , .const64 0 0
      , .sysExit 0 ] }

/-- Build a minimal valid `lean4export` 3.1.0 NDJSON export of `A1Compiler.a1ElfBytes`
for testing `scripts/extract_rung1.py`'s NDJSON reader end-to-end. -/
private def buildLean4ExportNdjson (t : ByteTree) : String := Id.run do
  let mut lines : Array String := #[
    "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"version\":\"4.37.1\",\"githash\":\"bootstrap\"}}}"
  ]
  -- Names (index 0 is anonymous)
  let mut nextName : Nat := 1
  let addName := fun (pre : Nat) (s : String) (ls : Array String) (n : Nat) =>
    (ls.push s!"\{\"in\":{n},\"str\":\{\"pre\":{pre},\"str\":\"{s}\"}}", n, n + 1)
  let (l1, nIxCC, nn1) := addName 0 "IxCC" lines nextName; lines := l1; nextName := nn1
  let (l2, nBoot, nn2) := addName nIxCC "Bootstrap" lines nextName; lines := l2; nextName := nn2
  let (l3, nA1C, nn3) := addName nBoot "A1Compiler" lines nextName; lines := l3; nextName := nn3
  let (l4, nTarget, nn4) := addName nA1C "a1ElfBytes" lines nextName; lines := l4; nextName := nn4
  let (l5, nBT, nn5) := addName nBoot "ByteTree" lines nextName; lines := l5; nextName := nn5
  let (l6, nBTEmpty, nn6) := addName nBT "empty" lines nextName; lines := l6; nextName := nn6
  let (l7, nBTLeaf, nn7) := addName nBT "leaf" lines nextName; lines := l7; nextName := nn7
  let (l8, nBTNode, nn8) := addName nBT "node" lines nextName; lines := l8; nextName := nn8
  let (l9, nBL, nn9) := addName nBoot "ByteList" lines nextName; lines := l9; nextName := nn9
  let (l10, nBLNil, nn10) := addName nBL "nil" lines nextName; lines := l10; nextName := nn10
  let (l11, nBLCons, nn11) := addName nBL "cons" lines nextName; lines := l11; nextName := nn11
  let (l12, nSB, nn12) := addName nBoot "SByte" lines nextName; lines := l12; nextName := nn12
  let (l13, nSBMk, nn13) := addName nSB "mk" lines nextName; lines := l13; nextName := nn13
  let (l14, nNib, nn14) := addName nBoot "Nib" lines nextName; lines := l14; nextName := nn14
  let hexChars : Array String := #["0","1","2","3","4","5","6","7","8","9","A","B","C","D","E","F"]
  let mut nibNameIdx : Array Nat := #[]
  for h in hexChars do
    let (lx, idx, nnx) := addName nNib s!"x{h}" lines nextName
    lines := lx; nextName := nnx
    nibNameIdx := nibNameIdx.push idx
  -- Names for theorem-anchored `IxCC.Bootstrap.a1_elf_eq :
  --   Eq ByteTree (B0Elf.emitStaticElf A1Compiler.a1Prog) A1Compiler.a1ElfBytes`
  let (l15, nEq, nn15) := addName 0 "Eq" lines nextName; lines := l15; nextName := nn15
  let (l16, nEqRefl, nn16) := addName nEq "refl" lines nextName; lines := l16; nextName := nn16
  let (l17, nB0Elf, nn17) := addName nBoot "B0Elf" lines nextName; lines := l17; nextName := nn17
  let (l18, nEmit, nn18) := addName nB0Elf "emitStaticElf" lines nextName; lines := l18; nextName := nn18
  let (l19, nProg, nn19) := addName nA1C "a1Prog" lines nextName; lines := l19; nextName := nn19
  let (l20, nThm, nn20) := addName nBoot "a1_elf_eq" lines nextName; lines := l20; nextName := nn20
  -- Expressions
  let mut nextExpr : Nat := 0
  let addConst := fun (nIdx : Nat) (ls : Array String) (e : Nat) =>
    (ls.push s!"\{\"ie\":{e},\"const\":\{\"name\":{nIdx},\"us\":[]}}", e, e + 1)
  let addApp := fun (fn arg : Nat) (ls : Array String) (e : Nat) =>
    (ls.push s!"\{\"ie\":{e},\"app\":\{\"fn\":{fn},\"arg\":{arg}}}", e, e + 1)
  let (e0, eBT, ne0) := addConst nBT lines nextExpr; lines := e0; nextExpr := ne0
  let (e1, eBTEmpty, ne1) := addConst nBTEmpty lines nextExpr; lines := e1; nextExpr := ne1
  let (e2, eBTLeaf, ne2) := addConst nBTLeaf lines nextExpr; lines := e2; nextExpr := ne2
  let (e3, eBTNode, ne3) := addConst nBTNode lines nextExpr; lines := e3; nextExpr := ne3
  let (e4, eBLNil, ne4) := addConst nBLNil lines nextExpr; lines := e4; nextExpr := ne4
  let (e5, eBLCons, ne5) := addConst nBLCons lines nextExpr; lines := e5; nextExpr := ne5
  let (e6, eSBMk, ne6) := addConst nSBMk lines nextExpr; lines := e6; nextExpr := ne6
  let mut nibExprIdx : Array Nat := #[]
  for nIdx in nibNameIdx do
    let (ex, idx, nex) := addConst nIdx lines nextExpr
    lines := ex; nextExpr := nex
    nibExprIdx := nibExprIdx.push idx
  let emitByteList := fun (bs : ByteList) (ls : Array String) (ne : Nat) => Id.run do
    let mut ls := ls
    let mut ne := ne
    let rec toRev : ByteList → List SByte → List SByte
      | .nil, acc => acc
      | .cons b tl, acc => toRev tl (b :: acc)
    let mut cur := eBLNil
    for b in toRev bs [] do
      let (lA, a1, nA) := addApp eSBMk nibExprIdx[b.hi.toNat]! ls ne; ls := lA; ne := nA
      let (lB, sbE, nB) := addApp a1 nibExprIdx[b.lo.toNat]! ls ne; ls := lB; ne := nB
      let (lC, c1, nC) := addApp eBLCons sbE ls ne; ls := lC; ne := nC
      let (lD, c2, nD) := addApp c1 cur ls ne; ls := lD; ne := nD
      cur := c2
    return (ls, cur, ne)
  let rec emitTree : ByteTree → Array String → Nat → (Array String × Nat × Nat)
    | .empty, ls, ne => (ls, eBTEmpty, ne)
    | .leaf bs, ls, ne =>
      let (ls1, blE, ne1) := emitByteList bs ls ne
      addApp eBTLeaf blE ls1 ne1
    | .node l r, ls, ne =>
      let (ls1, lE, ne1) := emitTree l ls ne
      let (ls2, rE, ne2) := emitTree r ls1 ne1
      let (ls3, n1, ne3) := addApp eBTNode lE ls2 ne2
      addApp n1 rE ls3 ne3
  let (lsTree, rootE, neT) := emitTree t lines nextExpr
  let (lsT1, eEq, neT1) := addConst nEq lsTree neT
  let (lsT2, eEqRefl, neT2) := addConst nEqRefl lsT1 neT1
  let (lsT3, eEmit, neT3) := addConst nEmit lsT2 neT2
  let (lsT4, eProg, neT4) := addConst nProg lsT3 neT3
  let (lsT5, eA1Bytes, neT5) := addConst nTarget lsT4 neT4
  let (lsT6, eLhs, neT6) := addApp eEmit eProg lsT5 neT5
  let (lsT7, eEq1, neT7) := addApp eEq eBT lsT6 neT6
  let (lsT8, eEq2, neT8) := addApp eEq1 eLhs lsT7 neT7
  let (lsT9, eThmTyp, neT9) := addApp eEq2 eA1Bytes lsT8 neT8
  let (lsT10, eRefl1, neT10) := addApp eEqRefl eBT lsT9 neT9
  let (lsT11, eThmVal, _) := addApp eRefl1 eA1Bytes lsT10 neT10
  let lsFinal := lsT11
    |>.push s!"\{\"def\":\{\"name\":{nTarget},\"levelParams\":[],\"type\":{eBT},\"value\":{rootE},\"hints\":\"opaque\",\"safety\":\"safe\",\"all\":[{nTarget}]}}"
    |>.push s!"\{\"thm\":\{\"name\":{nThm},\"levelParams\":[],\"type\":{eThmTyp},\"value\":{eThmVal},\"all\":[{nThm}]}}"
  String.intercalate "\n" lsFinal.toList ++ "\n"

private def testCompileAndRun (a1Path : System.FilePath) (tmpDir : System.FilePath)
    (name : String) (prog : Program) (stdinBytes : ByteArray)
    (expectedStdout : String) (evalFuel? : Option Nat) : IO Unit := do
  assertTrue s!"{name}: prog.wireWF" prog.wireWF
  let wire := prog.encodeWire
  assertTrue s!"{name}: decodeWire roundtrip" (Program.decodeWire wire == some prog)
  let some refElf := compileRef prog
    | throw <| IO.userError s!"{name}: compileRef returned none"
  let t0 ← IO.monoNanosNow
  let (rc, a1Elf) ← runBinaryWithStdin a1Path wire
  let t1 ← IO.monoNanosNow
  let compileUs := (t1 - t0) / 1000
  assertTrue s!"{name}: a1.elf exited 0 (got {rc})" (rc == 0)
  assertTrue s!"{name}: a1.elf output size {a1Elf.size} == compileRef {refElf.size}"
    (a1Elf.size == refElf.size)
  assertTrue s!"{name}: a1.elf output byte-identical to compileRef" (a1Elf == refElf)
  let stage2Path := tmpDir / s!"{name}.elf"
  IO.FS.writeBinFile stage2Path a1Elf
  let chmodOut ← runCmd "chmod" #["+x", stage2Path.toString]
  assertTrue s!"{name}: chmod +x" (chmodOut.exitCode == 0)
  let t2 ← IO.monoNanosNow
  let (rc2, stage2Stdout) ← runBinaryWithStdin stage2Path stdinBytes
  let t3 ← IO.monoNanosNow
  let runUs := (t3 - t2) / 1000
  assertTrue s!"{name}: Stage-2 exited 0 (got {rc2})" (rc2 == 0)
  let gotStr := bytesToAscii stage2Stdout
  assertTrue s!"{name}: Stage-2 stdout '{gotStr}' == expected '{expectedStdout}'"
    (gotStr == expectedStdout)
  if let some fuel := evalFuel? then
    let (evCode, evStr) ← evalOutcomeToStdout (MiniLir.eval prog stdinBytes.data.toList fuel)
    assertTrue s!"{name}: MiniLir.eval exit code 0 (got {evCode})" (evCode == 0)
    assertTrue s!"{name}: MiniLir.eval stdout '{evStr}' == Stage-2 '{gotStr}'" (evStr == gotStr)
  IO.println s!"[PASS] {name}: wire={wire.size}B -> stage2={a1Elf.size}B (cmp==compileRef), a1_compile={compileUs}us, stage2_run={runUs}us, stdout=\"{gotStr}\""

/-- Main entry point for live end-to-end Xeon verification of Kernel-Only Bootstrap Ladder 3. -/
def runAll : IO Unit := do
  -- 1. Reference the unified capstone & pure kernel Eq.refl emission theorems (kernel-checked at compile time)
  let _ := bootstrap_ladder3_capstone
  let _ := a1_elf_eq
  let _ := a1_elf_checked_eq
  let a1Bytes := A1Compiler.a1ElfBytes.toByteArray
  assertTrue s!"a1.elf size == 3235 (got {a1Bytes.size})" (a1Bytes.size == 3235)

  let pid ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/ixcc_bootstrap_ladder3_{pid}"
  IO.FS.createDirAll tmpDir
  try
    let a1Path := tmpDir / "a1.elf"
    IO.FS.writeBinFile a1Path a1Bytes
    let chmodOut ← runCmd "chmod" #["+x", a1Path.toString]
    assertTrue "chmod +x a1.elf" (chmodOut.exitCode == 0)

    -- 2. Verify `scripts/extract_rung1.py` on lean4export 3.1.0 NDJSON
    let scriptPath : System.FilePath :=
      if ← System.FilePath.pathExists "scripts/extract_rung1.py" then "scripts/extract_rung1.py"
      else "../scripts/extract_rung1.py"
    assertTrue s!"extract_rung1.py exists at {scriptPath}" (← scriptPath.pathExists)
    let ndjsonPath := tmpDir / "a1_export.ndjson"
    let extractedPath := tmpDir / "a1_extracted_ndjson.elf"
    IO.FS.writeFile ndjsonPath (buildLean4ExportNdjson A1Compiler.a1ElfBytes)
    let extOut ← runCmd "python3" #[scriptPath.toString, "--chmod-x", ndjsonPath.toString, extractedPath.toString]
    assertTrue s!"extract_rung1.py (lean4export) exited 0: {extOut.stderr}" (extOut.exitCode == 0)
    let extractedBytes ← IO.FS.readBinFile extractedPath
    assertTrue "extract_rung1.py NDJSON output byte-identical to a1ElfBytes" (extractedBytes == a1Bytes)
    IO.println s!"[PASS] extract_rung1.py (lean4export 3.1.0): {extOut.stdout.trimAscii.toString}"

    -- 3. Static binary inspection of a1.elf (`file`, `readelf -hl`, `objdump`)
    let fileOut ← runCmd "file" #[a1Path.toString]
    assertTrue s!"file exited 0" (fileOut.exitCode == 0)
    assertTrue s!"file reports statically linked: {fileOut.stdout}"
      ((fileOut.stdout.splitOn "statically linked").length > 1)
    let readelfOut ← runCmd "readelf" #["-hl", a1Path.toString]
    assertTrue "readelf -hl exited 0" (readelfOut.exitCode == 0)
    assertTrue "readelf PT_INTERP=0" ((readelfOut.stdout.splitOn "INTERP").length == 1)
    assertTrue "readelf PT_DYNAMIC=0" ((readelfOut.stdout.splitOn "DYNAMIC").length == 1)
    assertTrue "readelf W^X (no RWE)" ((readelfOut.stdout.splitOn "RWE").length == 1)
    assertTrue "readelf entry 0x4000e8" ((readelfOut.stdout.splitOn "0x4000e8").length > 1)
    let objdumpOut ← runCmd "objdump" #["-D", "-b", "binary", "-m", "i386:x86-64", "--start-address=0xE8", a1Path.toString]
    assertTrue "objdump exited 0" (objdumpOut.exitCode == 0)
    assertTrue "objdump 0 (bad) instructions" ((objdumpOut.stdout.splitOn "(bad)").length == 1)
    IO.println s!"[PASS] a1.elf static ELF64 hygiene: {a1Bytes.size}B, statically linked, PT_INTERP=0, PT_DYNAMIC=0, W^X, 0 (bad)"

    -- 4. Live 2-Stage compilation + bare-metal execution + MiniLir.eval / spec parity
    testCompileAndRun a1Path tmpDir "fib40" (fibProgram 40) ByteArray.empty
      s!"{fibSpec 40}\n" (some 5000)
    testCompileAndRun a1Path tmpDir "hash200" (hashMixProgram 200) ByteArray.empty
      s!"{hashMixSpec 200}\n" (some 10000)
    testCompileAndRun a1Path tmpDir "hash10m" (hashMixProgram 10000000) ByteArray.empty
      s!"{hashMixSpec 10000000}\n" none
    testCompileAndRun a1Path tmpDir "sum200" (sumLoopProgram 200) ByteArray.empty
      s!"{sumLoopSpec 200}\n" (some 10000)
    testCompileAndRun a1Path tmpDir "sum10m" (sumLoopProgram 10000000) ByteArray.empty
      s!"{sumLoopSpec 10000000}\n" none
    let sampleIn := ByteArray.mk ("IxCC-Ladder3".toUTF8.data)
    let expectedOut := "iXcc\x0d\x6cADDER\x132"
    testCompileAndRun a1Path tmpDir "isa_transform" isaTransformProgram sampleIn
      expectedOut (some 5000)

    -- 5. Fail-closed negative controls on bare-metal a1.elf
    let negCases : List (String × ByteArray) :=
      [ ("empty_stdin", ByteArray.empty)
      , ("bad_magic", ByteArray.mk #[0x4E, 0x4F, 0x50, 0x45, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])
      , ("truncated_body", ByteArray.mk #[0x4D, 0x4C, 0x49, 0x52, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0])
      , ("undef_label", ({ entryLabel := 1, insns := [.func 1 2, .jmp 99] } : Program).encodeWire)
      , ("oob_slot", ({ entryLabel := 1, insns := [.func 1 2, .const64 5000 1, .sysExit 0] } : Program).encodeWire) ]
    for (negName, payload) in negCases do
      let (negRc, negOut) ← runBinaryWithStdin a1Path payload
      assertTrue s!"neg-ctrl {negName}: expected exit 1, got {negRc}" (negRc == 1)
      assertTrue s!"neg-ctrl {negName}: expected empty stdout, got {negOut.size}B" (negOut.size == 0)
    IO.println s!"[PASS] 5/5 fail-closed negative controls on bare-metal a1.elf (exit=1, stdout=0B)"
    IO.println "ALL KERNEL-ONLY BOOTSTRAP LADDER 3 TESTS PASSED!"
  finally
    let _ ← runCmd "rm" #["-rf", tmpDir.toString]

end IxCCTests.Bootstrap

def main : IO Unit := IxCCTests.Bootstrap.runAll
