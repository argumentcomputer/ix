import IxCK.Kernel.X86.Checker

/-!
# Native Lean 4 (`leanc -O3`) Baseline Driver (`tools/ixck-x86/IxckX86LeanBench.lean`)

Runs the exact same `Ix.Kernel.X86` functions (`x86SelfTest` and `.ixk1`/`.ixkc`
checking via `x86EnvEmpty` + `x86EnvAddBatch` + `x86CheckBatch`) through Lean 4's
C compiler (`leanc -O3`) so benchmarks measure exact apples-to-apples
**CPU-seconds per checked decl (`IxCC-x86` vs `leanc`)**.
-/

open Ix.Kernel.X86

private def readLE32 (bs : ByteArray) (pos : Nat) : UInt32 :=
  let b0 := (bs.get! pos).toUInt32
  let b1 := (bs.get! (pos + 1)).toUInt32
  let b2 := (bs.get! (pos + 2)).toUInt32
  let b3 := (bs.get! (pos + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

private def loadChunks (path : System.FilePath) : IO (Array (Array UInt32 × Nat × Nat)) := do
  let bytes ← IO.FS.readBinFile path
  if bytes.size < 8 then throw (IO.userError s!"{path}: file too small")
  let magic := readLE32 bytes 0
  if magic == ixk1Magic then
    let cnt := (readLE32 bytes 4).toNat
    let words := packBytesToU32 bytes.data
    pure #[(words, bytes.size, cnt)]
  else if magic == 0x434B5849 then -- "IXKC"
    let nChunks := (readLE32 bytes 4).toNat
    let mut pos := 8
    let mut out := Array.emptyWithCapacity nChunks
    for _ in [0:nChunks] do
      let clen := (readLE32 bytes pos).toNat
      pos := pos + 4
      let slice := bytes.extract pos (pos + clen)
      pos := pos + clen
      let cnt := (readLE32 slice 4).toNat
      out := out.push (packBytesToU32 slice.data, clen, cnt)
    pure out
  else
    throw (IO.userError s!"{path}: unknown magic {magic}")

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--selftest", s] =>
    let cid := s.toNat!
    let t0 ← IO.monoNanosNow
    let res := x86SelfTest cid
    if res == 999999999 then IO.println ""
    let t1 ← IO.monoNanosNow
    let ms := Float.ofNat (t1 - t0) / 1.0e6
    IO.println s!"lean_selftest case={cid} result={res} wall_ms={ms}"
    pure 0
  | ["--bench-cases"] =>
    -- Apples-to-apples non-CAF benchmark matching `ixck_x86_driver --bench-cases`
    -- (runtime arg defeats Lean 4 static CAF hoisting of zero-arg closures).
    let bias := args.length - 1
    let env := mkBasisEnv
    let t0 ← IO.monoNanosNow
    let mut tot : Nat := 0
    for i in [0:1000] do
      if runPolyIdCase env (i + bias != 999999) then tot := tot + 1
    let t1 ← IO.monoNanosNow
    let ms := Float.ofNat (t1 - t0) / 1.0e6
    IO.println s!"leanc_case polyId     ok={tot} wall_ms={ms} us_per_check={ms * 1000.0 / Float.ofNat tot}"
    let t0 ← IO.monoNanosNow
    tot := 0
    for i in [0:1000] do
      if runFalseCase env (i + bias != 999999) then tot := tot + 1
    let t1 ← IO.monoNanosNow
    let ms := Float.ofNat (t1 - t0) / 1.0e6
    IO.println s!"leanc_case falseCase  ok={tot} wall_ms={ms} us_per_check={ms * 1000.0 / Float.ofNat tot}"
    let t0 ← IO.monoNanosNow
    tot := 0
    for _ in [0:100] do
      if runDagStressCase env (30 + bias) then tot := tot + 1
    let t1 ← IO.monoNanosNow
    let ms := Float.ofNat (t1 - t0) / 1.0e6
    IO.println s!"leanc_case dagChain30 ok={tot} wall_ms={ms} us_per_check={ms * 1000.0 / Float.ofNat tot}"
    let t0 ← IO.monoNanosNow
    tot := 0
    for i in [0:1000] do
      let okBytes := encodePolyIdIxk1 (i + bias != 999999)
      let okWords := packBytesToU32 okBytes
      let badBytes := encodePolyIdIxk1 (i + bias == 999999)
      let badWords := packBytesToU32 badBytes
      if x86CheckBatch env okWords okBytes.size 256 == 1 &&
          x86CheckBatch env badWords badBytes.size 256 == 0 then
        tot := tot + 1
    let t1 ← IO.monoNanosNow
    let ms := Float.ofNat (t1 - t0) / 1.0e6
    IO.println s!"leanc_case ixk1Wire   ok={tot} wall_ms={ms} us_per_check={ms * 1000.0 / Float.ofNat tot}"
    pure 0
  | ["--bench-selftest", s] =>
    let reps := s.toNat!
    let t0 ← IO.monoNanosNow
    let ok := x86SelfTest (100 + reps)
    if ok == 999999999 then IO.println ""
    let t1 ← IO.monoNanosNow
    let sec := Float.ofNat (t1 - t0) / 1.0e9
    let usPerDecl := if ok > 0 then (sec * 1.0e6) / Float.ofNat ok else 0.0
    IO.println s!"lean_bench_selftest reps={reps} checked_decls={ok} wall_s={sec} us_per_decl={usPerDecl}"
    pure 0
  | ["--env", envFile, "--reps", repsStr, "--fuel", fuelStr] =>
    let chunks ← loadChunks envFile
    let reps := repsStr.toNat!
    let fuel := fuelStr.toNat!
    let mut totalEnvDecls := 0
    for (_, _, cnt) in chunks do totalEnvDecls := totalEnvDecls + cnt
    let ta0 ← IO.monoNanosNow
    let mut env := x86EnvEmpty (totalEnvDecls + 128)
    for (ws, blen, _) in chunks do
      env := x86EnvAddBatch env ws blen
    let ta1 ← IO.monoNanosNow
    let tb0 ← IO.monoNanosNow
    let mut totalChecked := 0
    for _ in [0:reps] do
      for (ws, blen, cnt) in chunks do
        let ok := x86CheckBatch env ws blen fuel
        if ok != cnt then
          IO.eprintln s!"lean check failed: accepted {ok} / {cnt}"
          return 1
        totalChecked := totalChecked + ok
    let tb1 ← IO.monoNanosNow
    let wallA := Float.ofNat (ta1 - ta0) / 1.0e9
    let wallB := Float.ofNat (tb1 - tb0) / 1.0e9
    let usPerDecl := if totalChecked > 0 then (wallB * 1.0e6) / Float.ofNat totalChecked else 0.0
    IO.println s!"lean_option_a env_decls={totalEnvDecls} phase_a_s={wallA} checked_decls={totalChecked} phase_b_s={wallB} us_per_decl={usPerDecl}"
    pure 0
  | _ =>
    IO.eprintln "usage: IxckX86LeanBench (--selftest N | --bench-cases | --bench-selftest REPS | --env FILE --reps R --fuel F)"
    pure 2
