import IxMP.Crypto.Blake2b512
import IxMP.Crypto.ZkSaltCsprng
import IxCCTests.Prover.BenchAndCt

/-!
# `W3-B` `BLAKE2b-512` & `ZkSaltCsprng` (`arrays_crypto`) Benchmark Harness
(`IxCCTests.Prover.ArraysCryptoBench`)

Measures real pure-Lean `IxMP.Crypto.Blake2b512` (128-byte single-block Merkle compression +
64-byte keyed CSPRNG salt derivation + witness masking) on `john@44.223.49.240` and emits a
canonical 101-byte **`E9 10 [0x01, 0x00]`** binary `.ixon` report (`BenchReport`, zero JSON).
-/

set_option autoImplicit false

namespace IxCCTests.Prover.ArraysCryptoBench

open IxMP.Crypto.Blake2b512
open IxMP.Crypto.ZkSaltCsprng
open IxCCTests.Prover.BenchAndCt

/-- Execute `iters` rounds of: 128B single-block `hashPair128`, 64B `deriveSalt64`, and
64B `maskWitnessWords`, returning `(checksumDigest, totalBytesProcessed)`. -/
def runWorkload (iters : Nat) : Digest64 × Nat := Id.run do
  let seed : Seed64 := ⟨hash (ByteArray.mk (Array.replicate 64 0x5A))⟩
  let mut acc : Digest64 := Digest64.zero
  let mut totalBytes : Nat := 0
  let masks : Array UInt64 := #[0x0123456789abcdef, 0xfedcba9876543210, 0x0f0f0f0f0f0f0f0f, 0x5555555555555555,
                                0xaaaaaaaaaaaaaaaa, 0x3333333333333333, 0xcccccccccccccccc, 0x9e3779b97f4a7c15]
  let mut row : Array UInt64 := #[1, 2, 3, 4, 5, 6, 7, 8]
  for i in [0:iters] do
    let s := deriveSalt64 seed 1 (UInt64.ofNat i)
    acc := hashPair128 acc s.digest
    row := maskWitnessWords row masks
    let saltBytes := s.toBytes
    let cm := commitSaltedLeaf saltBytes s
    acc := hashPair128 acc cm
    -- 128B (hashPair128) + 64B (deriveSalt64) + 64B (mask) + 128B (commitSaltedLeaf) + 128B (hashPair128)
    totalBytes := totalBytes + 512
  return (acc, totalBytes)

def runBench (iters : Nat := 4096) (outPath? : Option String := none) : IO BenchReport := do
  -- Warmup
  let _ := runWorkload 64
  let t0 ← IO.monoNanosNow
  let (checksum, totalBytes) := runWorkload iters
  let t1 ← IO.monoNanosNow
  let elapsedNs := if t1 > t0 then t1 - t0 else 1
  let mibPerSec := (totalBytes * 1000) / elapsedNs
  let rep : BenchReport :=
    { mode := 0x04
      iters := UInt64.ofNat iters
      totalBytes := UInt64.ofNat totalBytes
      elapsedNs := UInt64.ofNat elapsedNs
      mibPerSec := UInt64.ofNat mibPerSec
      checksum := checksum.toBytes }
  match encodeBenchReport? rep with
  | none => throw (IO.userError "failed to encode E9 10 BenchReport")
  | some wire =>
      match decodeBenchReport? wire with
      | none => throw (IO.userError "failed to decode E9 10 BenchReport")
      | some rep' =>
          unless rep' == rep do
            throw (IO.userError "E9 10 BenchReport round-trip mismatch")
      if let some path := outPath? then
        IO.FS.writeBinFile path wire
      IO.println s!"W3B_BENCH_OK iters={iters} bytes={totalBytes} elapsedNs={elapsedNs} mibPerSec={mibPerSec} reportBytes={wire.size} hex={checksum.toHex}"
      pure rep

def main : IO Unit := do
  let _ ← runBench 2048 (some "/tmp/w3b_arrays_crypto_bench.ixon")

end IxCCTests.Prover.ArraysCryptoBench
