import IxCCAiurNative
import Aiur.Library.U8
import Aiur.Library.U32.Goldilocks
import Aiur.Modules.Frontend
import Aiur.Artifact

/-!
# `Tests.NativeExecTests`: LIVE Xeon Static `ELF64 || E9 09` Execution, Differential Parity & Benchmarks

Compiles 6 real `Aiur` programs directly through `IxCCAiurNative` (`Aiur → ExecMir → IxCC.Lir
→ IxCC.Backend.compileOpt → ProverShell ELF64 || E9 09`, ZERO Rust, ZERO libc!) and executes
every emitted binary LIVE on Linux x86-64, verifying:
1. `file` / `readelf` / `objdump`: static `ET_EXEC`, `PT_INTERP=0`, `PT_DYNAMIC=0`, `0` `(bad)`;
2. 100% bit-exact differential parity vs pure-Lean `evalReference` (AND `Aiur.eval` over `ZMod p`),
   including exact memo query counts, multiplicities, `IOBuffer` streams, `B2M16` 512-bit digests,
   and fail-closed `AssertEq` / division-by-zero traps;
3. `100,000`- and `1,000,000`-iteration `NoMemo` hardware `jmp rel32` TCO on a fixed `64 KiB` stack;
4. `O(1)` zero-`memset` `(epoch12, row20)` `MemoAdaptive` eviction;
5. Authentic `E9 09 [0x00, 0x06]` verification + 1-bit tamper rejection on `.text`, `0xCC` sled,
   and `E9 09` trailer;
6. Exact compile time (ms), ELF size (bytes), and live execution latency (`µs`/`ms` + `ops/sec`).
-/

set_option autoImplicit false

open Aiur
open IxCCAiurNative

/-! ## Axiom Hygiene Check on All 5 Certified Theorems -/

#print axioms IxCCAiurNative.goldilocksLir_canonical
#print axioms IxCCAiurNative.aiurNativeElf_valid
#print axioms IxCCAiurNative.aiurNativeElf_seccomp_confined
#print axioms IxCCAiurNative.aiurNativeElf_trailer_integrity
#print axioms IxCCAiurNative.aiurNativeElf_leafKernels_certified

/-! ## Test Suite 1: Goldilocks Arithmetic & Field-Inversion Stress -/

def glArithProg : Modules.Program Nat := aiur_modules% "
module GlStress {
  fn poly_step(x: Field, y: Field) -> Field {
    let s = x + y;
    let d = x - y;
    let p = s * d;
    let n = -p;
    let inv_s = 1 / (s + 1);
    (n + x * x - y * y) + (inv_s * (s + 1)) + (x / (y + 3))
  }

  fn run(a: Field, b: Field, c: Field) -> Field {
    let r1 = poly_step(a, b);
    let r2 = poly_step(r1, c);
    let r3 = poly_step(r2, a + b + c);
    let check_inv = (r3 / (a + 7)) * (a + 7);
    assert_eq!(check_inv, r3);
    r3 + (0 - 1) * (0 - 1)
  }
}
"

/-! ## Test Suite 2: Memoized Fibonacci & DAG Deduplication (+ Mutual Recursion) -/

def memoFibProg : Modules.Program Nat := aiur_modules% "
module MemoDag {
  fn fib(n: Field) -> Field {
    match n {
      0 => 0,
      1 => 1,
      _ => fib(n - 1) + fib(n - 2)
    }
  }

  fn dag_run(n: Field) -> (Field, Field) {
    let a = fib(n);
    let b = fib(n);
    let c = fib(n - 1);
    (a + b, c)
  }
}
"

/-! ## Test Suite 3: `100,000+`-Iteration `NoMemo` Hardware TCO (`jmp rel32`) on `64 KiB` Stack -/

def tcoLoopProg : Modules.Program Nat := aiur_modules% "
module TcoBench {
  fn step_even(n: Field, acc: Field) -> Field {
    match n {
      0 => acc,
      _ => step_odd(n - 1, acc + n * 3 + 1)
    }
  }

  fn step_odd(n: Field, acc: Field) -> Field {
    match n {
      0 => acc,
      _ => step_even(n - 1, acc * 7 + n)
    }
  }

  fn run(n: Field, seed: Field) -> Field {
    step_even(n, seed)
  }
}
"

/-! ## Test Suite 4: `MemoAdaptive` `O(1)` Zero-`memset` Epoch Eviction Workload -/

def adaptiveEvictProg : Modules.Program Nat := aiur_modules% "
module AdaptBench {
  fn work_item(k: Field) -> Field {
    k * k + 3 * k + 7
  }

  fn loop_evict(n: Field, acc: Field) -> Field {
    match n {
      0 => acc,
      _ => loop_evict(n - 1, acc + work_item(n))
    }
  }

  fn run(n: Field) -> Field {
    loop_evict(n, 0)
  }
}
"

/-! ## Test Suite 5: `IOBuffer` Read/Write + `Load`/`Store` Interned ROM + `PtrEq` + `UInt8` Maps + Hints -/

def ioRomMapsProg : Modules.Program Nat := aiur_modules% "
module UInt8 {
  table pair_inputs: (Field, Field) {}
  table pair_xors: Field {}
  table pair_adds: (Field, Field) {}
  map raw_xor(a: Field, b: Field) -> Field = pair_inputs => pair_xors;
  map raw_add(a: Field, b: Field) -> (Field, Field) = pair_inputs => pair_adds;
}
module IoRomDemo {
  fn run(tag: Field) -> (Field, Field, Field, Field) {
    let [x0, x1] = hint::<[Field; 2]>(\"io.read\", ());
    let [y0] = hint::<[Field; 1]>(\"io.read.2\", ());
    let p1 = &(x0, x1);
    let p2 = &(x0, x1);
    let p3 = &(y0, tag);
    let (lx0, lx1) = *p1;
    let (lx2, lx3) = *p2;
    let (ly0, ltag) = *p3;
    assert_eq!(lx0, lx2);
    assert_eq!(lx1, lx3);
    let bx = UInt8::raw_xor(170, 85);
    let (bsum, bcy) = UInt8::raw_add(200, 100);
    let (u32s, u32c) = hint::<(Field, Field)>(\"u32.add\", (4294967290, 20));
    let (q, r) = hint::<(Field, Field)>(\"ixcc.divmod\", (1000003, 97));
    let _w = hint::<Field>(\"io.write\", (lx0 + lx1, ly0 + ltag, q, r));
    (lx0 + lx1 + ly0, bx + bsum + bcy, u32s + u32c, q * 97 + r)
  }
}
"

/-! ## Test Suite 6: `B2M16` / RFC 7693 `BLAKE2b-512` Compression (50 Limbs → 16 Limbs) -/

def b2m16Prog : Modules.Program Nat := aiur_modules% "
module B2M16Demo {
  fn compress_once(t_lo: Field, is_fin: Field) -> [Field; 16] {
    let h = hint::<[Field; 16]>(\"io.read\", ());
    let m = hint::<[Field; 32]>(\"io.read\", ());
    hint::<[Field; 16]>(\"b2m16.compress\", (h, m, t_lo, is_fin))
  }

  fn run(t_lo: Field, is_fin: Field) -> [Field; 16] {
    compress_once(t_lo, is_fin)
  }
}
"

/-! ## Test Suite 7: Fail-Closed `AssertEq` & Division-by-Zero Trap -/

def failClosedProg : Modules.Program Nat := aiur_modules% "
module FailClosed {
  fn run(a: Field, b: Field, mode: Field) -> Field {
    match mode {
      0 => {
        assert_eq!(a, b);
        a + b
      },
      _ => a / b
    }
  }
}
"

/-! ## Harness Utilities: Write Executable, Run Live on Xeon, Audit with `file`/`readelf`/`objdump` -/

private def writeExecutable (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  IO.FS.writeBinFile path bytes
  let out ← IO.Process.output { cmd := "chmod", args := #["+x", path.toString] }
  unless out.exitCode == 0 do
    throw (IO.userError s!"chmod +x failed: {out.stderr}")

/-- Run an emitted static ELF64 executable live, capturing exit code, raw stdout bytes,
stderr text, and wall-clock execution latency in nanoseconds. -/
private def runNativeBinary (path : System.FilePath) (cliArgs : Array String) :
    IO (UInt32 × ByteArray × String × Nat) := do
  let t0 ← IO.monoNanosNow
  let child ← IO.Process.spawn {
    cmd := path.toString
    args := cliArgs
    stdout := .piped
    stderr := .piped
  }
  let stdoutBytes ← child.stdout.readBinToEnd
  let stderrStr ← child.stderr.readToEnd
  let rc ← child.wait
  let t1 ← IO.monoNanosNow
  pure (rc, stdoutBytes, stderrStr, t1 - t0)

private def countSubstr (haystack needle : String) : Nat :=
  (haystack.splitOn needle).length - 1

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Audit an emitted stripped static ELF64 binary with host `file`, `readelf -lW`, and real
`objdump -D -b binary -m i386:x86-64` across BOTH worker `.text` and `ProverShell` code! -/
private def auditElfWithBinutils (path : System.FilePath) (elf : EmittedAiurElf) : IO String := do
  let fOut ← IO.Process.output { cmd := "file", args := #[path.toString] }
  unless fOut.exitCode == 0 do throw (IO.userError s!"file failed: {fOut.stderr}")
  let fDesc := fOut.stdout.trimAscii.toString
  unless hasSubstr fDesc "ELF 64-bit" && hasSubstr fDesc "statically linked" do
    throw (IO.userError s!"unexpected file(1) output: {fDesc}")
  let rOut ← IO.Process.output { cmd := "readelf", args := #["-lW", path.toString] }
  unless rOut.exitCode == 0 do throw (IO.userError s!"readelf failed: {rOut.stderr}")
  let ptInterp := countSubstr rOut.stdout "INTERP"
  let ptDynamic := countSubstr rOut.stdout "DYNAMIC"
  unless ptInterp == 0 && ptDynamic == 0 do
    throw (IO.userError s!"non-static PHDRs found: PT_INTERP={ptInterp}, PT_DYNAMIC={ptDynamic}")
  let pl := elf.proverCert.checked.plan.placement
  let oText ← IO.Process.output {
    cmd := "objdump"
    args := #["-D", "-b", "binary", "-m", "i386:x86-64",
      s!"--start-address={pl.textOffset}",
      s!"--stop-address={pl.textOffset + pl.textSize}",
      path.toString]
  }
  unless oText.exitCode == 0 do throw (IO.userError s!"objdump(.text) failed: {oText.stderr}")
  let textBad := countSubstr oText.stdout "(bad)"
  let oShell ← IO.Process.output {
    cmd := "objdump"
    args := #["-D", "-b", "binary", "-m", "i386:x86-64",
      s!"--start-address={pl.shellOffset}",
      s!"--stop-address={elf.coreBytes.size}",
      path.toString]
  }
  unless oShell.exitCode == 0 do throw (IO.userError s!"objdump(shell) failed: {oShell.stderr}")
  let shellBad := countSubstr oShell.stdout "(bad)"
  let ldmxCount := countSubstr oShell.stdout "ldmxcsr"
  let syscCount := countSubstr oShell.stdout "syscall"
  unless textBad == 0 && shellBad == 0 do
    throw (IO.userError s!"objdump found (bad) instructions: text={textBad}, shell={shellBad}")
  unless ldmxCount ≥ 1 && syscCount ≥ 1 do
    throw (IO.userError s!"shell missing ldmxcsr/syscall: ldmxcsr={ldmxCount}, syscall={syscCount}")
  pure s!"file=static-ELF64, PT_INTERP={ptInterp}, PT_DYNAMIC={ptDynamic}, (bad)=0 (text+shell), ldmxcsr={ldmxCount}"

/-- Measure average live execution latency over `reps` runs (in microseconds). -/
private def benchBinaryUs (path : System.FilePath) (cliArgs : Array String) (reps : Nat := 5) :
    IO (Nat × ByteArray) := do
  let mut bestNs : Nat := 1000000000000
  let mut lastOut : ByteArray := ByteArray.empty
  for _ in [:reps] do
    let (rc, out, err, ns) ← runNativeBinary path cliArgs
    unless rc == 0 do
      throw (IO.userError s!"benchmark binary exited rc={rc}: {err}")
    if ns < bestNs then bestNs := ns
    lastOut := out
  pure (bestNs / 1000, lastOut)

private def fmtMs (ns : Nat) : String :=
  let ms := ns / 1000000
  let frac := (ns % 1000000) / 10000
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{ms}.{fracStr} ms"

/-! ## Main Live Xeon Test & Benchmark Driver -/

def main : IO Unit := do
  IO.println "========================================================================"
  IO.println "  IxCCAiurNative Track 2 MVP — LIVE Xeon Static ELF64 || E9 09 Suite"
  IO.println "========================================================================"
  let outDir := System.FilePath.mk "/tmp/ixcc-aiur-native-tests"
  IO.FS.createDirAll outDir

  -- =========================================================================
  -- TEST 1: Goldilocks Arithmetic & Field-Inversion Stress + Direct Aiur.eval
  -- =========================================================================
  IO.println "\n[1/8] Goldilocks Fp Arithmetic & Fermat p-2 Inversion Stress..."
  let t0 ← IO.monoNanosNow
  let (ep1, _, elf1) ← IO.ofExcept (compileModulesToElf glArithProg "GlStress::run")
  let t1 ← IO.monoNanosNow
  let bin1 := outDir / "gl_arith_stress.elf"
  writeExecutable bin1 elf1.fullElfBytes
  let audit1 ← auditElfWithBinutils bin1 elf1
  IO.ofExcept (verifyTamperRejection elf1)
  -- Test with multiple edge-case inputs near p-1!
  let testCases1 : List (UInt64 × UInt64 × UInt64) := [
    (7, 13, 29),
    (0xFFFFFFFF00000000, 0xFFFFFFFEFFFFFFFF, 12345678901234567),
    (0, 1, 0xFFFFFFFF00000000),
    (0x123456789ABCDEF0, 0x0FEDCBA987654321, 0x7FFFFFFF80000000)
  ]
  for (a, b, c) in testCases1 do
    let (rc, outBs, err, _) ← runNativeBinary bin1 #["1", toString a.toNat, toString b.toNat, toString c.toNat]
    unless rc == 0 do throw (IO.userError s!"gl_arith_stress failed rc={rc}: {err}")
    let natOut ← IO.ofExcept (decodeNativeStdout outBs)
    let refOut ← IO.ofExcept (evalReference ep1 "GlStress::run" #[a, b, c])
    IO.ofExcept (checkDifferentialParity natOut refOut true)
  -- Also cross-check against direct `Aiur.eval` over `ZMod p`!
  let glSource := glArithProg.toField Aiur.Library.U32.Goldilocks.F
  let glPrep ← IO.ofExcept (Modules.prepare glSource ["GlStress::run"])
  let glSpec ← IO.ofExcept (Generic.specialize glPrep.environment.source glPrep.entries)
  let glInl ← IO.ofExcept (Inlining.prepareChecked glSpec.program glSpec.valid.1 glSpec.inlineNames glPrep.entries)
  let evalRes ← match Aiur.eval glInl.program "GlStress::run"
      [.field (7 : Aiur.Library.U32.Goldilocks.F),
       .field (13 : Aiur.Library.U32.Goldilocks.F),
       .field (29 : Aiur.Library.U32.Goldilocks.F)] 10000 with
    | .ok (.field v) => pure (glOfAiurF v)
    | other => throw (IO.userError s!"Aiur.eval failed: {reprStr other}")
  let (_, outCheck, _, _) ← runNativeBinary bin1 #["1", "7", "13", "29"]
  let natCheck ← IO.ofExcept (decodeNativeStdout outCheck)
  unless natCheck.outWords == #[evalRes] do
    throw (IO.userError s!"Aiur.eval mismatch: native={natCheck.outWords} vs Aiur.eval={evalRes}")
  let (bestUs1, _) ← benchBinaryUs bin1 #["1", "7", "13", "29"] 5
  IO.println s!"  PASS | compile={fmtMs (t1 - t0)} | elf={elf1.fullElfBytes.size} B (.text={elf1.textBytes.size} B) | exec={bestUs1} µs | {audit1}"
  IO.println s!"  PASS | 4/4 Goldilocks edge-case inputs + direct Aiur.eval (ZMod p) 100% bit-exact (out={evalRes}) + tamper rejection OK"

  -- =========================================================================
  -- TEST 2: Memoized Fibonacci & DAG Deduplication (Exact Query & Mult Parity)
  -- =========================================================================
  IO.println "\n[2/8] Memoized Fibonacci & DAG Deduplication (`MemoRetained` RowIndex)..."
  let t0 ← IO.monoNanosNow
  let (ep2, _, elf2) ← IO.ofExcept (compileModulesToElf memoFibProg "MemoDag::dag_run")
  let t1 ← IO.monoNanosNow
  let bin2 := outDir / "memo_fib_dag.elf"
  writeExecutable bin2 elf2.fullElfBytes
  let audit2 ← auditElfWithBinutils bin2 elf2
  IO.ofExcept (verifyTamperRejection elf2)
  for n in [10, 20, 35, 50] do
    let (rc, outBs, err, _) ← runNativeBinary bin2 #["1", toString n, "0", "0"]
    unless rc == 0 do throw (IO.userError s!"memo_fib_dag(n={n}) failed rc={rc}: {err}")
    let natOut ← IO.ofExcept (decodeNativeStdout outBs)
    let refOut ← IO.ofExcept (evalReference ep2 "MemoDag::dag_run" #[UInt64.ofNat n])
    IO.ofExcept (checkDifferentialParity natOut refOut true)
  let (bestUs2, out50Bs) ← benchBinaryUs bin2 #["1", "50", "0", "0"] 5
  let out50 ← IO.ofExcept (decodeNativeStdout out50Bs)
  IO.println s!"  PASS | compile={fmtMs (t1 - t0)} | elf={elf2.fullElfBytes.size} B | exec(fib 50)={bestUs2} µs | {audit2}"
  IO.println s!"  PASS | fib(50)*2={out50.outWords[0]!} fib(49)={out50.outWords[1]!} | queries={out50.totalQueries} hits={out50.memoHits} fnStats={reprStr out50.fnStats} (100% exact parity!)"

  -- =========================================================================
  -- TEST 3: 100,000 & 1,000,000-Iteration `NoMemo` Hardware `jmp rel32` TCO
  --         on Tiny Fixed 64 KiB Stack!
  -- =========================================================================
  IO.println "\n[3/8] 100,000 & 1,000,000-Iter `NoMemo` Hardware TCO (`jmp rel32`, 64 KiB Stack)..."
  let t0 ← IO.monoNanosNow
  let (ep3, _, elf3) ← IO.ofExcept (compileModulesToElf tcoLoopProg "TcoBench::run"
    {} { defaultMemoPolicy := .noMemo, autoNoMemoTailLoops := true }
    { stackBytes := 65536, regionBytes := 4 * 1024 * 1024 })
  let t1 ← IO.monoNanosNow
  let bin3 := outDir / "tco_100k_loop.elf"
  writeExecutable bin3 elf3.fullElfBytes
  let audit3 ← auditElfWithBinutils bin3 elf3
  -- Verify 100,000 mutual tail calls bit-exact against pure-Lean evalReference!
  let (rc100k, out100kBs, err100k, ns100k) ← runNativeBinary bin3 #["1", "100000", "42", "0"]
  unless rc100k == 0 do throw (IO.userError s!"tco(100000) failed rc={rc100k}: {err100k}")
  let nat100k ← IO.ofExcept (decodeNativeStdout out100kBs)
  let ref100k ← IO.ofExcept (evalReference ep3 "TcoBench::run" #[100000, 42] {} 5000000)
  IO.ofExcept (checkDifferentialParity nat100k ref100k true)
  -- Stress 1,000,000 mutual tail calls on the exact same 64 KiB stack!
  let (bestUs1M, out1MBs) ← benchBinaryUs bin3 #["1", "1000000", "42", "0"] 5
  let nat1M ← IO.ofExcept (decodeNativeStdout out1MBs)
  let itersPerSec : Nat := if bestUs1M > 0 then (1000000 * 1000000) / bestUs1M else 0
  IO.println s!"  PASS | compile={fmtMs (t1 - t0)} | elf={elf3.fullElfBytes.size} B | 100k={ns100k/1000} µs | 1M={bestUs1M} µs ({itersPerSec} tail-calls/sec!) | {audit3}"
  IO.println s!"  PASS | 100k parity=EXACT (out={nat100k.outWords[0]!}, instrs={nat100k.instrCount}) | 1M out={nat1M.outWords[0]!} on 64 KiB fixed stack (0 stack growth!)"

  -- =========================================================================
  -- TEST 4: `O(1)` Zero-`memset` `(epoch12, row20)` `MemoAdaptive` Eviction
  -- =========================================================================
  IO.println "\n[4/8] `O(1)` Zero-`memset` `(epoch12, row20)` `MemoAdaptive` Eviction..."
  let t0 ← IO.monoNanosNow
  let adaptCfg : ExecConfig := {
    defaultMemoPolicy := .memoAdaptive
    autoNoMemoTailLoops := true
    adaptiveEvictRows := 32
    memoTableCap := 64
  }
  let (ep4, _, elf4) ← IO.ofExcept (compileModulesToElf adaptiveEvictProg "AdaptBench::run" {} adaptCfg)
  let t1 ← IO.monoNanosNow
  let bin4 := outDir / "adaptive_evict.elf"
  writeExecutable bin4 elf4.fullElfBytes
  let (rc4, out4Bs, err4, ns4) ← runNativeBinary bin4 #["1", "500", "0", "0"]
  unless rc4 == 0 do throw (IO.userError s!"adaptive_evict failed rc={rc4}: {err4}")
  let nat4 ← IO.ofExcept (decodeNativeStdout out4Bs)
  let ref4 ← IO.ofExcept (evalReference ep4 "AdaptBench::run" #[500] {} 2000000)
  IO.ofExcept (checkDifferentialParity nat4 ref4 false)
  unless nat4.memoEvictions ≥ 10 do
    throw (IO.userError s!"expected >= 10 O(1) epoch evictions, got {nat4.memoEvictions}")
  IO.println s!"  PASS | compile={fmtMs (t1 - t0)} | elf={elf4.fullElfBytes.size} B | exec={ns4/1000} µs | evictions={nat4.memoEvictions} | out={nat4.outWords[0]!} (EXACT!)"

  -- =========================================================================
  -- TEST 5: `IOBuffer` Read/Write + `Load`/`Store` ROM + `UInt8` Maps + `.ixa` Round-Trip
  -- =========================================================================
  IO.println "\n[5/8] `IOBuffer` + `Load`/`Store` Interned ROM + `UInt8` Maps + `.ixa` Decode Round-Trip..."
  let io5 : NativeIOBundle := {
    entryArgs := #[999]
    channels := #[
      { channelId := 0, words := #[11111, 22222] },
      { channelId := 2, words := #[33333] }
    ]
  }
  -- Test FULL `.ixa` (`IXAIURP\0` format v2) encode → `decodePackage` → `compileIxaToElf` path!
  let src5 := ioRomMapsProg.toField Aiur.Library.U32.Goldilocks.F
  let prep5 ← IO.ofExcept (Modules.prepare src5 ["IoRomDemo::run"])
  let exp5 ← IO.ofExcept prep5.exportExecution
  let ixaBytes5 ← IO.ofExcept (Aiur.Artifact.package exp5 Aiur.Library.U32.Goldilocks.modulus ZMod.val none)
  let t0 ← IO.monoNanosNow
  let (ep5, _, elf5) ← IO.ofExcept (compileIxaToElf ixaBytes5 "IoRomDemo::run" io5)
  let t1 ← IO.monoNanosNow
  let bin5 := outDir / "io_rom_maps.elf"
  writeExecutable bin5 elf5.fullElfBytes
  let audit5 ← auditElfWithBinutils bin5 elf5
  let (rc5, out5Bs, err5, ns5) ← runNativeBinary bin5 #["1", "0", "0", "0"]
  unless rc5 == 0 do throw (IO.userError s!"io_rom_maps failed rc={rc5}: {err5}")
  let nat5 ← IO.ofExcept (decodeNativeStdout out5Bs)
  let ref5 ← IO.ofExcept (evalReference ep5 "IoRomDemo::run" #[999] io5)
  IO.ofExcept (checkDifferentialParity nat5 ref5 true)
  unless nat5.romStores == 2 && nat5.ioOutWords == #[33333, 34332, 10309, 30] do
    throw (IO.userError s!"unexpected ROM/IO stats: romStores={nat5.romStores}, ioOut={nat5.ioOutWords}")
  IO.println s!"  PASS | .ixa={ixaBytes5.size} B | compile={fmtMs (t1 - t0)} | elf={elf5.fullElfBytes.size} B | exec={ns5/1000} µs | {audit5}"
  IO.println s!"  PASS | out={nat5.outWords} | ioOut={nat5.ioOutWords} | romStores={nat5.romStores} (deduped p1==p2!) | 100% exact parity!"

  -- =========================================================================
  -- TEST 6: `B2M16` / RFC 7693 `BLAKE2b-512` Compression + Embedded AVX-512 LeafKernels
  -- =========================================================================
  IO.println "\n[6/8] `B2M16` / RFC 7693 `BLAKE2b-512` Compression + Embedded AVX-512 LeafKernels..."
  -- Prepare standard RFC 7693 BLAKE2b-512 unkeyed IV (h0 = IV ^ 0x01010040) and message "abc"
  let h0 : IxCC.Crypto.B2M16.Digest64 := IxCC.Crypto.B2M16.initState512 ByteArray.empty ByteArray.empty
  let m0 : IxCC.Crypto.B2M16.Block := IxCC.Crypto.B2M16.bytesBlock "abc".toUTF8 0
  let unpackLimbs (ws : Array UInt64) : Array UInt64 := Id.run do
    let mut out : Array UInt64 := #[]
    for w in ws do
      out := out.push (w &&& (0xFFFFFFFF : UInt64))
      out := out.push (w >>> 32)
    return out
  let hLimbs := unpackLimbs #[h0.w0, h0.w1, h0.w2, h0.w3, h0.w4, h0.w5, h0.w6, h0.w7]
  let mLimbs := unpackLimbs #[m0.m0, m0.m1, m0.m2, m0.m3, m0.m4, m0.m5, m0.m6, m0.m7,
                              m0.m8, m0.m9, m0.m10, m0.m11, m0.m12, m0.m13, m0.m14, m0.m15]
  let io6 : NativeIOBundle := {
    channels := #[{ channelId := 0, words := hLimbs ++ mLimbs }]
  }
  let t0 ← IO.monoNanosNow
  let (ep6, _, elf6) ← IO.ofExcept (compileModulesToElf b2m16Prog "B2M16Demo::run" io6 {}
    { embedLeafKernels := true })
  let t1 ← IO.monoNanosNow
  let bin6 := outDir / "b2m16_compress.elf"
  writeExecutable bin6 elf6.fullElfBytes
  let audit6 ← auditElfWithBinutils bin6 elf6
  IO.ofExcept (verifyTamperRejection elf6)
  let (rc6, out6Bs, err6, ns6) ← runNativeBinary bin6 #["1", "3", "1", "0"]
  unless rc6 == 0 do throw (IO.userError s!"b2m16_compress failed rc={rc6}: {err6}")
  let nat6 ← IO.ofExcept (decodeNativeStdout out6Bs)
  let ref6 ← IO.ofExcept (evalReference ep6 "B2M16Demo::run" #[3, 1] io6)
  IO.ofExcept (checkDifferentialParity nat6 ref6 true)
  -- Cross-check directly against RFC 7693 BLAKE2b-512("abc") known test vector!
  -- Expected first 64-bit LE word of BLAKE2b-512("abc"): BA 80 A5 3F 98 1C 4D 0D -> 0x0D4D1C983FA580BA
  let expectedW0 : UInt64 := 0x0D4D1C983FA580BA
  let gotW0 : UInt64 := (nat6.outWords[0]! &&& (0xFFFFFFFF : UInt64)) ||| (nat6.outWords[1]! <<< 32)
  unless gotW0 == expectedW0 && nat6.b2m16Calls == 1 do
    throw (IO.userError s!"RFC 7693 BLAKE2b-512('abc') mismatch: got 0x{String.ofList (Nat.toDigits 16 gotW0.toNat)}")
  -- Verify embedded AVX-512 LeafKernel presence in emitted .text!
  let some b2Off := elf6.b2m16LeafOff? | throw (IO.userError "missing blake2b512_compress_8way_zmm offset")
  let some glOff := elf6.glLeafOff? | throw (IO.userError "missing goldilocks_butterfly_8way_zmm offset")
  let b2Slice := elf6.textBytes.extract b2Off (b2Off + IxCC.X86.Avx2.Avx512.LeafKernel.blake2b512_compress_8way_zmm.emitBytes.size)
  unless b2Slice == IxCC.X86.Avx2.Avx512.LeafKernel.blake2b512_compress_8way_zmm.emitBytes do
    throw (IO.userError "embedded blake2b512_compress_8way_zmm bytes mismatch!")
  IO.println s!"  PASS | compile={fmtMs (t1 - t0)} | elf={elf6.fullElfBytes.size} B | exec={ns6/1000} µs | {audit6}"
  IO.println s!"  PASS | RFC 7693 BLAKE2b-512(\"abc\") w0=0x{String.ofList (Nat.toDigits 16 gotW0.toNat)} (512-bit EXACT!) | b2m16_8way_zmm@{b2Off} gl_bfly_8way_zmm@{glOff}"

  -- =========================================================================
  -- TEST 7: Fail-Closed `AssertEq` & Division-by-Zero Trap
  -- =========================================================================
  IO.println "\n[7/8] Fail-Closed `AssertEq` & Division-by-Zero Trap..."
  let t0 ← IO.monoNanosNow
  let (ep7, _, elf7) ← IO.ofExcept (compileModulesToElf failClosedProg "FailClosed::run")
  let t1 ← IO.monoNanosNow
  let bin7 := outDir / "fail_closed.elf"
  writeExecutable bin7 elf7.fullElfBytes
  -- 7a. Equal inputs -> exit 0 with exact sum 84
  let (rcOk, outOkBs, errOk, _) ← runNativeBinary bin7 #["1", "42", "42", "0"]
  unless rcOk == 0 do throw (IO.userError s!"AssertEq(42,42) unexpectedly failed rc={rcOk}: {errOk}")
  let natOk ← IO.ofExcept (decodeNativeStdout outOkBs)
  let refOk ← IO.ofExcept (evalReference ep7 "FailClosed::run" #[42, 42, 0])
  IO.ofExcept (checkDifferentialParity natOk refOk true)
  -- 7b. Unequal inputs -> MUST trap fail-closed with non-zero exit code!
  let (rcBad, _, errBad, _) ← runNativeBinary bin7 #["1", "42", "99", "0"]
  unless rcBad != 0 do throw (IO.userError "SECURITY FAILURE: AssertEq(42,99) exited 0!")
  match evalReference ep7 "FailClosed::run" #[42, 99, 0] with
  | .ok _ => throw (IO.userError "ref evaluator failed to reject AssertEq(42,99)!")
  | .error _ => pure ()
  -- 7c. Division by zero -> MUST trap fail-closed with non-zero exit code!
  let (rcDiv0, _, errDiv0, _) ← runNativeBinary bin7 #["1", "42", "0", "1"]
  unless rcDiv0 != 0 do throw (IO.userError "SECURITY FAILURE: DivZero exited 0!")
  match evalReference ep7 "FailClosed::run" #[42, 0, 1] with
  | .ok _ => throw (IO.userError "ref evaluator failed to reject DivZero!")
  | .error _ => pure ()
  IO.println s!"  PASS | compile={fmtMs (t1 - t0)} | elf={elf7.fullElfBytes.size} B"
  IO.println s!"  PASS | AssertEq(42,42)->rc=0 out={natOk.outWords[0]!} | AssertEq(42,99)->rc={rcBad} ({errBad.trimAscii}) | DivZero->rc={rcDiv0} ({errDiv0.trimAscii})"

  -- =========================================================================
  -- TEST 8: `argBuf`/`retBuf` 992-Word Bounds + `ArtifactDecode` Fail-Closed Controls
  -- =========================================================================
  IO.println "\n[8/8] `argBuf`/`retBuf` 992-Word Bounds + `ArtifactDecode` Fail-Closed Controls..."
  let mkSynthExecProg (efn : ExecFunction) : ExecProgram :=
    let cf : CheckedFunction := {
      id := efn.id, name := efn.name, params := [], result := .field,
      inWords := efn.inWords, outWords := efn.outWords,
      registers := efn.registers, code := #[.ret []]
    }
    let cp : CheckedProgram := {
      functions := #[cf], enums := [], tables := #[], maps := #[],
      entries := #[{ name := efn.name, fnId := 0, inWords := efn.inWords, outWords := efn.outWords }]
    }
    { checked := cp, config := {}, functions := #[efn], romWidths := #[] }
  -- 8a. Oversize wide-block liveIn (993 > 992) rejected by lowerToLirProgram & traps in lowerExecFunction
  let wideFn : ExecFunction := {
    id := 0, name := "Oversize::wide", inWords := 1, outWords := 1, registers := 994,
    policy := .noMemo,
    blocks := #[
      { id := 0, startPc := 0, ops := #[], term := .jump 1, instrCount := 1, liveIn := [] },
      { id := 1, startPc := 1, ops := #[], term := .ret [0], instrCount := 1, liveIn := List.range 993 }
    ]
  }
  let wideProg := mkSynthExecProg wideFn
  match lowerToLirProgram wideProg "Oversize::wide" with
  | .ok _ => throw (IO.userError "SECURITY FAILURE: lowerToLirProgram accepted wide-block liveIn=993 > 992!")
  | .error _ => pure ()
  let wideLowered := lowerExecFunction wideProg wideFn
  unless wideLowered.blocks.size == 1 && wideLowered.blocks[0]!.term == .trap do
    throw (IO.userError "SECURITY FAILURE: lowerExecFunction did not fail closed to .trap on liveIn=993!")
  -- 8b. Oversize overflow args (inWords=1000 => 993 > 992), memoized inWords=993, tailCall args=1000, ioReadAt=993
  let overflowArgFn : ExecFunction := {
    id := 0, name := "Oversize::args", inWords := 1000, outWords := 1, registers := 1000,
    policy := .noMemo,
    blocks := #[{ id := 0, startPc := 0, ops := #[], term := .ret [0], instrCount := 1 }]
  }
  match lowerToLirProgram (mkSynthExecProg overflowArgFn) "Oversize::args" with
  | .ok _ => throw (IO.userError "SECURITY FAILURE: lowerToLirProgram accepted inWords=1000 (993 overflow > 992)!")
  | .error _ => pure ()
  let memoOverFn : ExecFunction := {
    id := 0, name := "Oversize::memo", inWords := 993, outWords := 1, registers := 993,
    policy := .memoRetained,
    blocks := #[{ id := 0, startPc := 0, ops := #[], term := .ret [0], instrCount := 1 }]
  }
  match lowerToLirProgram (mkSynthExecProg memoOverFn) "Oversize::memo" with
  | .ok _ => throw (IO.userError "SECURITY FAILURE: lowerToLirProgram accepted memo inWords=993 > 992!")
  | .error _ => pure ()
  let tailOverFn : ExecFunction := {
    id := 0, name := "Oversize::tail", inWords := 1, outWords := 1, registers := 1000,
    policy := .noMemo,
    blocks := #[{ id := 0, startPc := 0, ops := #[], term := .tailCall 0 (List.replicate 1000 0) 1, instrCount := 1 }]
  }
  match lowerToLirProgram (mkSynthExecProg tailOverFn) "Oversize::tail" with
  | .ok _ => throw (IO.userError "SECURITY FAILURE: lowerToLirProgram accepted tailCall 1000 args!")
  | .error _ => pure ()
  let ioReadAtOverFn : ExecFunction := {
    id := 0, name := "Oversize::ioReadAt", inWords := 2, outWords := 1, registers := 995,
    policy := .noMemo,
    blocks := #[{ id := 0, startPc := 0, ops := #[.hint 0 (.ioReadAt 993) [0, 1] (List.range 993)], term := .ret [0], instrCount := 1 }]
  }
  match lowerToLirProgram (mkSynthExecProg ioReadAtOverFn) "Oversize::ioReadAt" with
  | .ok _ => throw (IO.userError "SECURITY FAILURE: lowerToLirProgram accepted ioReadAt(993) > 992!")
  | .error _ => pure ()
  -- Boundary check: exact 992-word wide block and 999-arg (992 overflow) non-memo function MUST still pass bounds check!
  let ok992Fn : ExecFunction := {
    id := 0, name := "Exact992::ok", inWords := 999, outWords := 993, registers := 1000,
    policy := .noMemo,
    blocks := #[
      { id := 0, startPc := 0, ops := #[], term := .jump 1, instrCount := 1, liveIn := [] },
      { id := 1, startPc := 1, ops := #[], term := .ret (List.range 993), instrCount := 1, liveIn := List.range 992 }
    ]
  }
  IO.ofExcept (validateExecFunctionBufferBounds ok992Fn)
  -- 8c. LIVE x86-64 ELF64 negative control for `RuntimeIds.ioReadAt` (992 OK + arena canary intact, 993/1024 TRAP!)
  let ioWords1024 : Array UInt64 := (Array.range 1024).map fun i => UInt64.ofNat (10000 + i)
  let io8 : NativeIOBundle := { channels := #[{ channelId := 0, words := ioWords1024 }] }
  let canaryVal : UInt64 := 0xCAFEBABEDEADBEEF
  let probeEntry : IxCC.Lir.Func :=
    let raw := buildFunc "aiur_entry" [0, 1, 2, 3, 4] 1 (.sysvExport "aiur_entry") do
      let bTid ← fbClose (.br .ne .w64 (.v 1) (.imm 0) { target := 0 } { target := 0 })
      let bWork0 := (← get).blocks.size
      fbBegin
      -- Plant canary right at CtxOff.arenaStart (0x4000, immediately past retBuf 0x2100..0x3FFF!)
      fbStoreCtx CtxOff.arenaStart (.imm canaryVal)
      -- Call RuntimeIds.ioReadAt(channelId=0, offset=0, count=cliA0)
      let st ← fbCall1 RuntimeIds.ioReadAt [.imm 0, .imm 0, .v 2]
      let bStChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := 0 } { target := 0 })
      let bCanaryChkBlk := (← get).blocks.size
      fbBegin
      let gotCanary ← fbLoadCtx CtxOff.arenaStart
      let bCanaryChk ← fbClose (.br .ne .w64 (.v gotCanary) (.imm canaryVal) { target := 0 } { target := 0 })
      let bOk := (← get).blocks.size
      fbBegin
      let lastW ← fbLoadCtx (CtxOff.retBuf + Int.ofNat (991 * 8))
      let arena ← fbAssign (.arg (.imm (UInt64.ofNat IxCC.X86.Exe.Thread.ProverShell.proverSharedArenaBase)))
      fbStoreMem arena (.imm nativeOutMagic) 0x00
      fbStoreMem arena (.imm 0) 0x08
      fbStoreMem arena (.imm 1) 0x10
      fbStoreMem arena (.imm 0) 0x18
      fbStoreMem arena (.imm 0) 0x20
      fbStoreMem arena (.imm 0) 0x28
      fbStoreMem arena (.imm 0) 0x30
      fbStoreMem arena (.imm 0) 0x38
      fbStoreMem arena (.imm 0) 0x40
      fbStoreMem arena (.imm 0) 0x48
      fbStoreMem arena (.imm 0) 0x50
      fbStoreMem arena (.v lastW) 0x58
      let ctrl ← fbAssign (.arg (.imm (UInt64.ofNat IxCC.X86.Exe.ThreadShell.ctrlBase)))
      fbStoreMem ctrl (.v arena) (Int.ofNat IxCC.X86.Exe.Thread.ProverShell.proverOutPtrOff)
      fbStoreMem ctrl (.imm 0x60) (Int.ofNat IxCC.X86.Exe.Thread.ProverShell.proverOutLenOff)
      let _ ← fbClose (.ret [.imm 1])
      let bTrap := (← get).blocks.size
      fbBegin [] true
      let _ ← fbClose .trap
      let bSkipTid := (← get).blocks.size
      fbBegin
      let _ ← fbClose (.ret [.imm 1])
      fbPatchTerm bTid (.br .ne .w64 (.v 1) (.imm 0) { target := bSkipTid } { target := bWork0 })
      fbPatchTerm bStChk (.br .ne .w64 (.v st) (.imm 0) { target := bTrap } { target := bCanaryChkBlk })
      fbPatchTerm bCanaryChk (.br .ne .w64 (.v gotCanary) (.imm canaryVal) { target := bTrap } { target := bOk })
    IxCC.Lir.Func.splitCriticalEdges (pruneUnreachableLirBlocks raw)
  let probeLir : IxCC.Lir.Program :=
    IxCC.Lir.Program.splitCriticalEdges {
      funcs := #[buildCxInitFunc 0 1, probeEntry] ++ buildRuntimeHelpers {}
      main := RuntimeIds.aiurEntry
    }
  IO.ofExcept (probeLir.check.mapError fun e => s!"probeLir failed check: {e}")
  let elf8 ← IO.ofExcept (emitLirToElf probeLir io8 { embedLeafKernels := false })
  let bin8 := outDir / "io_read_at_bounds.elf"
  writeExecutable bin8 elf8.fullElfBytes
  -- 992 words MUST succeed and preserve arenaStart canary
  let (rc992, out992Bs, err992, _) ← runNativeBinary bin8 #["1", "992", "0", "0"]
  unless rc992 == 0 do throw (IO.userError s!"ioReadAt(992) failed rc={rc992}: {err992}")
  let nat992 ← IO.ofExcept (decodeNativeStdout out992Bs)
  unless nat992.outWords == #[10991] do
    throw (IO.userError s!"ioReadAt(992) expected word 10991, got {nat992.outWords}")
  -- 993 and 1024 words MUST fail closed (trap, non-zero exit code) without touching arenaStart!
  let (rc993, _, err993, _) ← runNativeBinary bin8 #["1", "993", "0", "0"]
  unless rc993 != 0 do throw (IO.userError "SECURITY FAILURE: live ioReadAt(993) exited 0 (retBuf overflow)!")
  let (rc1024, _, err1024, _) ← runNativeBinary bin8 #["1", "1024", "0", "0"]
  unless rc1024 != 0 do throw (IO.userError "SECURITY FAILURE: live ioReadAt(1024) exited 0 (retBuf overflow)!")
  -- 8d. ArtifactDecode hardening: extractSubprogram fn.id != idx & ofFlatHintsChecked huge offset
  let badIdProg : CheckedProgram := {
    functions := #[{ id := 7, name := "Bad::id", params := [], result := .field, inWords := 0, outWords := 0, registers := 0, code := #[.ret []] }],
    enums := [], tables := #[], maps := #[],
    entries := #[{ name := "Bad::id", fnId := 0, inWords := 0, outWords := 0 }]
  }
  match extractSubprogram badIdProg "Bad::id" with
  | .ok _ => throw (IO.userError "SECURITY FAILURE: extractSubprogram accepted fn[0].id = 7 != 0!")
  | .error _ => pure ()
  let evilHints : Array (Aiur.Execution.FlatHintEntry UInt64) := #[
    { channel := "ixvm.io.read", type := .field, keyType := .tuple [.field, .field], key := [0, 0xFFFFFFFF], output := [1] }
  ]
  match NativeIOBundle.ofFlatHintsChecked #[] evilHints with
  | .ok _ => throw (IO.userError "SECURITY FAILURE: ofFlatHintsChecked accepted offset 0xFFFFFFFF!")
  | .error _ => pure ()
  let safeDrop := NativeIOBundle.ofFlatHints #[] evilHints
  unless safeDrop.channels.isEmpty do
    throw (IO.userError "SECURITY FAILURE: ofFlatHints allocated oversized untrusted channel!")
  IO.println s!"  PASS | LowerExec static+trap rejects liveIn=993, inWords=1000, memo=993, tail=1000, ioReadAt=993 (exact 992 OK)"
  IO.println s!"  PASS | LIVE x86-64 ioReadAt: count=992->rc=0 word[991]=10991 canary=INTACT | count=993->rc={rc993} ({err993.trimAscii}) | count=1024->rc={rc1024} ({err1024.trimAscii})"
  IO.println s!"  PASS | ArtifactDecode: extractSubprogram mismatched fn.id rejected | ofFlatHints(Checked) huge offset rejected/dropped"

  IO.println "\n========================================================================"
  IO.println "  ALL 8/8 LIVE XEON SUITES PASSED (100% BIT-EXACT PARITY, ZERO RUST!)"
  IO.println "========================================================================"
