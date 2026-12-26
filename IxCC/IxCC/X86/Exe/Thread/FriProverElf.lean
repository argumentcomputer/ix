/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.Crypto.B2M16
import IxCC.Recheck.BinaryCert
import IxCC.X86.Avx2.Avx512.LeafKernel
import IxCC.X86.ELFCheckK
import IxCC.X86.ELFWriteK
import IxCC.X86.Exe.Cert
import IxCC.X86.Exe.Thread.ProverShell
import IxMP.Field.Goldilocks
import IxMP.Field.Fp5

/-!
# `IxCC.X86.Exe.Thread.FriProverElf`: Standalone Zero-Rust Static x86-64 `cryptix-fri-prover` `ELF64 || E9 09` Emitter

Emits, formally certifies, and packages a standalone zero-libc, zero-Rust static Linux x86-64
`ELF64 || E9 09 [0x00, 0x06]` (`fpContract = 0x00 = noHwFp`, `seccompEnabled = true`, 64 B
`B2M16` provenance) executable implementing a full Goldilocks (`p = 2^64 - 2^32 + 1`) +
`Fp^5` (`X^5 - 3`) Protocol `v7` (`F9 00 00 06`) and hiding `v7-zk` (`F9 02 00 06`, `64 B`
keyed leaf salts + degree-doubling polynomial blinding) multi-threaded FRI prover matching
`Cryptix.CertiFRI.Prover` and verified directly by `Cryptix.CertiFRI.Fri.verifyClaimsTensorMultiArity`:

* **Shell & Confinement (`ProverShell`):**
  - Pre-seccomp OS-entropy harvesting (`AT_RANDOM (25)` 16 B || `getrandom (318)` 32 B mixed
    in-place via `BLAKE2b-512("ix/v7zk/seedmix\0")`) in live mode (`mode = 0`), OR deterministic
    64 B KAT seed injection (`mode = 1`, zero entropy syscalls);
  - Strict `proverSeccompBpf` confinement (kills post-seccomp `getrandom (318)` and `openat (257)`
    with `SIGSYS`, allows only `write(1|2)`, `madvise(MADV_HUGEPAGE)`, safe `clone`, `futex`,
    `exit`, `exit_group`);
  - Dedicated 2 MiB `MADV_HUGEPAGE` RW shared prover arena at `proverSharedArenaBase = 0x0180_0000_0000`,
    persistent sense-reversing `futex` barrier across `nThreads ∈ {1, 2, 4}`, raw binary `stdout`
    (`OutputMode.rawBytesSlice`), and unconditional 64 B seed zeroization (`PB.zeroizeExit`) on
    every exit path.
* **Verified AVX-512 Leaf Kernels (`Avx512.LeafKernel`):**
  - Embeds `blake2b512_compress_8way_zmm` (proved via `blake2bG8Way_sound`) verbatim for 8-way
    vertical `BLAKE2b-512` Merkle leaf hashing, Merkle 2-to-1 pair compression, `v7-zk` 64 B
    keyed leaf salt derivation, 8-way deterministic PoW grinding, `V7Challenger`, and `Csprng`.
  - Embeds `goldilocks_butterfly_8way_zmm` (proved via `goldilocks_butterfly_8way_sound`)
    verbatim for 8-way radix-2 Cooley–Tukey DIT NTT coset LDE and final-polynomial INTT.
  - Strictly integer + integer AVX-512 (`usesHwFp = false`, `fpContract = .noHwFp = 0x00`).
* **Runtime CLI (`arity = 3`):** `./cryptix-fri-prover <nThreads> <zkFlag>`
  - `nThreads ∈ {1, 2, 4}` (parallel NTT, 8-way Merkle tree construction, reduced openings, and
    FRI folding with deterministic barrier-synchronized shared-arena slices: `1T == 2T == 4T`
    bit-identical in KAT mode!).
  - `zkFlag = 0`: transparent `v7` (`F9 00 00 06`, `logDeg = 4`, `logH = 7`, `3` FRI rounds,
    `16` queries, `8`-bit PoW).
  - `zkFlag = 1`: hiding `v7-zk` (`F9 02 00 06`, degree-doubled `logDeg = 5`, `logH = 8`,
    `4` FRI rounds, `16` queries, `8`-bit PoW, `64 B` keyed leaf salts on input + all rounds).
  - Streams `[384 B claims header (commitment64 || z0_vals160 || z1_vals160)] || [WireV7 proof]`
    directly to `stdout`.
* **Machine-Checked Static Binary Certification Theorems (zero `sorry`/`admit`/`axiom`/`native_decide`,
  strictly `⊆ [propext, Classical.choice, Quot.sound]`):**
  1. `friProverElf_valid`
  2. `friProverElf_seccomp_and_zeroize`
  3. `friProverElf_leafKernels_certified`
  4. `friProverElf_trailer_integrity`
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Thread.FriProverElf

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.LeafKernel
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.ProverShell
open IxMP.Field

/-! ## Section 1: Protocol `v7` / `v7-zk` FRI Parameters & Pure-Lean Reference Prover/Verifier

Matches `Cryptix.CertiFRI.Prover.Fri`, `Cryptix.CertiFRI.Prover.Transcript`,
`Cryptix.Merkle.Blake2b8Way`, `Cryptix.Ntt.Goldilocks`, `Cryptix.CertiFRI.Fri`,
and `Cryptix.CertiFRI.Prover.WireV7` bit-for-bit.
-/

/-- Goldilocks modulus `p = 2^64 - 2^32 + 1`. -/
def friP64 : UInt64 := 0xFFFFFFFF00000001
/-- Goldilocks reduction constant `ε = 2^32 - 1`. -/
def friEps64 : UInt64 := 0x00000000FFFFFFFF
/-- Coset shift `s = 7` (matching `Cryptix.Ntt.Goldilocks.COSET_SHIFT`). -/
def friCosetShift : UInt64 := 7
/-- `(-2)⁻¹ mod p = (p - 1) / 2 = 0x7FFFFFFF80000000`. -/
def friInvNeg2 : UInt64 := 0x7FFFFFFF80000000

/-- Base polynomial log-degree before ZK blinding (`2^4 = 16` coefficients per column). -/
def friLogBaseDeg : Nat := 4
/-- Number of base-field columns in the committed matrix (`maxWidth = 4`, `kCol = 2`). -/
def friWidth : Nat := 4
/-- FRI blowup log-factor (`logBlowup = 3`, rate `1/8`, matching `innerLb3Params`). -/
def friLogBlowup : Nat := 3
/-- Final polynomial log-length (`finalPolyLen = 2`, `logFinalHeight = 4`). -/
def friLogFinalPolyLen : Nat := 1
/-- Binary 2-ary FRI folding (`maxLogArity = 1`). -/
def friMaxLogArity : Nat := 1
/-- Number of random FRI queries (`16` queries exercising pruned Merkle multi-openings). -/
def friNumQueries : Nat := 16
/-- Commit-phase PoW grinding bits (`0`). -/
def friCommitPowBits : Nat := 0
/-- Query-phase PoW grinding bits (`8` bits, ground 8-way via `blake2b512_compress_8way_zmm`). -/
def friQueryPowBits : Nat := 8
/-- Number of out-of-domain opening points (`z0`, `z1 = ω_4 · z0`, `kOpen = 1`). -/
def friNumPoints : Nat := 2
/-- Fixed byte length of the `stdout` claims header (`64 B root + 2 × 4 × 40 B Fp5 values`). -/
def friClaimsHeaderBytes : Nat := 384

@[inline] def glCanon (x : UInt64) : UInt64 :=
  if x < friP64 then x else x - friP64

@[inline] def glAdd (a b : UInt64) : UInt64 :=
  (Goldilocks.add ⟨a⟩ ⟨b⟩).val

@[inline] def glSub (a b : UInt64) : UInt64 :=
  (Goldilocks.sub ⟨a⟩ ⟨b⟩).val

@[inline] def glMul (a b : UInt64) : UInt64 :=
  (Goldilocks.mul ⟨a⟩ ⟨b⟩).val

@[inline] def glInv (a : UInt64) : UInt64 :=
  (Goldilocks.inv ⟨a⟩).val

def glPow (base : UInt64) (e : Nat) : UInt64 :=
  (Goldilocks.pow ⟨base⟩ e).val

/-- Primitive `2^bits`-th root of unity in Goldilocks (`7^((p-1) / 2^bits)`). -/
def twoAdicGen (bits : Nat) : UInt64 :=
  if bits > 32 then 1 else glPow 7 ((Goldilocks.modulus - 1) >>> bits)

/-- Inverse primitive `2^bits`-th root of unity. -/
def twoAdicInvGen (bits : Nat) : UInt64 :=
  glInv (twoAdicGen bits)

/-- Bit reversal of the low `bits` bits of `n` (matching `Cryptix.CertiFRI.reverseBitsLen`). -/
def reverseBitsLen (n bits : Nat) : Nat :=
  go bits n 0
where
  go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | k + 1, cur, acc => go k (cur >>> 1) ((acc <<< 1) ||| (cur &&& 1))

/-- Powers `[1, g, g^2, ..., g^(n-1)]` modulo `p`. -/
def powersU64 (g : UInt64) (n : Nat) : Array UInt64 :=
  go n 1 (Array.mkEmpty n)
where
  go : Nat → UInt64 → Array UInt64 → Array UInt64
    | 0, _, acc => acc
    | k + 1, cur, acc => go k (glMul cur g) (acc.push cur)

/-- Deterministic non-trivial 4-column × 16-coefficient base polynomials embedded in `.rodata`. -/
def friBasePolyCoeffs : Array (Array UInt64) :=
  Array.ofFn (n := friWidth) fun c =>
    Array.ofFn (n := 1 <<< friLogBaseDeg) fun i =>
      glCanon ((i.val.toUInt64 + 1) * 0x9E3779B97F4A7C15 + (c.val.toUInt64 + 1) * 0xBF58476D1CE4E5B9 + 17)

/-- First out-of-domain opening point `z0 ∈ Fp^5` (non-trivial 5-limb canonical point). -/
def friOpenZ0 : Fp5 :=
  ⟨⟨glCanon (0x123456789ABCDEF0 + 17)⟩,
   ⟨glCanon (0x0FEDCBA987654321 + 31)⟩,
   ⟨glCanon (0x0011223344556677 + 47)⟩,
   ⟨glCanon (0x8899AABBCCDDEEFF + 61)⟩,
   ⟨glCanon (0x1020304050607080 + 79)⟩⟩

/-- Second out-of-domain opening point `z1 = ω_4 · z0` (trace-domain next-row point). -/
def friOpenZ1 : Fp5 :=
  Fp5.mulBase ⟨twoAdicGen friLogBaseDeg⟩ friOpenZ0

/-- Exact `16⁻¹ mod p`. -/
def friInv16 : UInt64 := glInv 16

/-! ### Exact `Cryptix.CertiFRI` Domain Tags, `Csprng`, `V7Challenger`, Merkle & WireV7 Reference -/

private def pushU64LE (bs : ByteArray) (v : UInt64) : ByteArray :=
  pushWord64 bs v

private def pushExt5 (bs : ByteArray) (e : Fp5) : ByteArray :=
  pushWord64 (pushWord64 (pushWord64 (pushWord64 (pushWord64 bs e.c0.val) e.c1.val) e.c2.val) e.c3.val) e.c4.val

private def pushDigest64 (bs : ByteArray) (d : Digest64) : ByteArray :=
  bs ++ d.toBytes

/-- RFC 7693 `personal` tags bit-identical to `Cryptix.CertiFRI.P3.V7.Blake2bDomain` & `Transcript`. -/
def persV7MerkleLeaf     : ByteArray := "ix/v7/merkle/lf".toUTF8
def persV7MerkleCompress : ByteArray := "ix/v7/merkle/nd".toUTF8
def persV7AbsorbSingle   : ByteArray := "ix/v7/fs/abs/sg".toUTF8
def persV7SqueezeSingle  : ByteArray := "ix/v7/fs/sqz/sg".toUTF8
def persV7ZkMerkleLeaf   : ByteArray := "ix/v7zk/mrk/lf".toUTF8
def persV7ZkMerkleComp   : ByteArray := "ix/v7zk/mrk/nd".toUTF8
def persV7ZkAbsorbSingle : ByteArray := "ix/v7zk/abs/sg".toUTF8
def persV7ZkSqueezeSingle : ByteArray := "ix/v7zk/sqz/sg".toUTF8
def persV7ZkCsprng       : ByteArray := "ix/v7zk/csprng".toUTF8
def persV7ZkSalt         : ByteArray := "ix/v7zk/salt".toUTF8

/-- Keyed RFC 7693 `BLAKE2b-512` (`key.size ∈ [1..64]`, matching `Cryptix.CertiFRI.P3.Blake2b.hashKeyed`). -/
def blake2bHashKeyed (key personal msg : ByteArray) : Digest64 :=
  if key.size == 0 then
    hashWithSaltPersonal ByteArray.empty personal msg
  else
    let h0 := initState 64 key.size.toUInt8 ByteArray.empty personal
    let keyBlock := bytesBlock key 0
    if msg.size == 0 then
      compress h0 keyBlock 128 0 true
    else
      let h1 := compress h0 keyBlock 128 0 false
      hashBlocksFrom h1 128 0 msg.size (fun i => bytesBlock msg (128 * i))

/-- Canonical Protocol `v7` challenger seed matching `Cryptix.CertiFRI.Prover.v7ChallengerSeed`. -/
def friV7ChallengerSeed : ByteArray :=
  let bs := "multi-stark/v7".toUTF8 |>.push 1
  let bs := pushU64LE bs 5 |>.push 1
  let bs := pushU64LE bs 3 |>.push 0
  let bs := pushU64LE bs friLogBlowup.toUInt64
  let bs := pushU64LE bs 0
  let bs := pushU64LE bs friLogFinalPolyLen.toUInt64
  let bs := pushU64LE bs friMaxLogArity.toUInt64
  let bs := pushU64LE bs friNumQueries.toUInt64
  let bs := pushU64LE bs friCommitPowBits.toUInt64
  pushU64LE bs friQueryPowBits.toUInt64

/-- Canonical Protocol `v7-zk` challenger seed matching `Cryptix.CertiFRI.Prover.v7ZkChallengerSeed`
with `randomizerWidth = 4`, `minLogDegree = 4`. -/
def friV7ZkChallengerSeed : ByteArray :=
  let bs := "multi-stark/v7-zk".toUTF8 |>.push 1
  let bs := pushU64LE bs 5 |>.push 1
  let bs := pushU64LE bs 3 |>.push 0 |>.push 1
  let bs := pushU64LE bs friLogBlowup.toUInt64
  let bs := pushU64LE bs 0
  let bs := pushU64LE bs friLogFinalPolyLen.toUInt64
  let bs := pushU64LE bs friMaxLogArity.toUInt64
  let bs := pushU64LE bs friNumQueries.toUInt64
  let bs := pushU64LE bs friCommitPowBits.toUInt64
  let bs := pushU64LE bs friQueryPowBits.toUInt64
  let bs := pushU64LE bs 4
  pushU64LE bs 4

def initStateOfPers (p : ByteArray) : Digest64 :=
  initState512 ByteArray.empty p

def friChalInitStateV7 : Digest64 :=
  let msg := (pushDigest64 (pushU64LE ByteArray.empty 0) Digest64.zero) ++ friV7ChallengerSeed
  hashWithInit (initStateOfPers persV7AbsorbSingle) msg

def friChalInitStateV7Zk : Digest64 :=
  let msg := (pushDigest64 (pushU64LE ByteArray.empty 0) Digest64.zero) ++ friV7ZkChallengerSeed
  hashWithInit (initStateOfPers persV7ZkAbsorbSingle) msg

/-! ### Pure-Lean Reference FRI Prover & Verifier (for Bit-Exact Parity vs Live Xeon Binary) -/

/-- Minimum cryptographic ZK seed length (`32` bytes = 256 bits), matching `WhirProverElf` `P1-1.A`. -/
def minFriZkSeedBytes : Nat := 32

/-- Whether the first 32 bytes of `seed` contain at least one non-zero byte (`P1-2`, kernel-reducible). -/
def friZkSeedPrefixNonZero (seed : ByteArray) : Bool :=
  (seed.data.toList.take minFriZkSeedBytes).any (· != 0)

/-- `P1-2` fail-closed ZK seed validation (`seed.size ≥ 32` AND non-zero 32-byte prefix). -/
def validateFriZkSeed (seed : ByteArray) : Except String ByteArray :=
  if seed.size < minFriZkSeedBytes then
    .error s!"FriProverElf: .zk mode requires seed.size >= {minFriZkSeedBytes} (got {seed.size} bytes)"
  else if !friZkSeedPrefixNonZero seed then
    .error "FriProverElf: .zk mode rejects all-zero 32-byte seed prefix"
  else
    .ok seed

structure RefCsprng where
  key : ByteArray
  streamId : UInt64 := 0
  counter : UInt64 := 0
  buf : Array UInt64 := #[]
  pos : Nat := 8

namespace RefCsprng

/-- Fail-closed `P1-2` CSPRNG initialization: returns `none` whenever `seed64.size < 32`
or the 32-byte seed prefix is all-zero (never substitutes an all-zero key!). -/
def init (seed64 : ByteArray) : Option RefCsprng :=
  if seed64.size < minFriZkSeedBytes || !friZkSeedPrefixNonZero seed64 then
    none
  else
    some { key := seed64.extract 0 (min seed64.size 64) }

def refill (r : RefCsprng) : RefCsprng × Array UInt64 :=
  let msg := pushU64LE (pushU64LE ByteArray.empty r.streamId) r.counter
  let d := blake2bHashKeyed r.key persV7ZkCsprng msg
  let ws := #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]
  ({ r with counter := r.counter + 1, buf := ws, pos := 0 }, ws)

def nextU64 (r : RefCsprng) : RefCsprng × UInt64 :=
  if h : r.pos < r.buf.size then ({ r with pos := r.pos + 1 }, r.buf[r.pos])
  else
    let (r', ws) := r.refill
    ({ r' with pos := 1 }, ws.getD 0 0)

def nextGoldilocksU64 (r : RefCsprng) (fuel : Nat := 256) : RefCsprng × UInt64 :=
  match fuel with
  | 0 => (r, 0)
  | k + 1 =>
    let (r', w) := r.nextU64
    if w < friP64 then (r', w) else nextGoldilocksU64 r' k

def nextGoldilocksArray (r : RefCsprng) (n : Nat) : RefCsprng × Array UInt64 :=
  go n r (Array.mkEmpty n)
where
  go : Nat → RefCsprng → Array UInt64 → RefCsprng × Array UInt64
    | 0, r, acc => (r, acc)
    | k + 1, r, acc =>
      let (r', w) := r.nextGoldilocksU64
      go k r' (acc.push w)

def nextSeed32 (r : RefCsprng) : RefCsprng × ByteArray :=
  let (r, w0) := r.nextU64
  let (r, w1) := r.nextU64
  let (r, w2) := r.nextU64
  let (r, w3) := r.nextU64
  (r, pushU64LE (pushU64LE (pushU64LE (pushU64LE ByteArray.empty w0) w1) w2) w3)

end RefCsprng

structure RefChallenger where
  absorbInit : Digest64
  squeezeInit : Digest64
  state : Digest64
  round : UInt64 := 0
  pending : ByteArray := ByteArray.empty
  squeezeCtr : UInt64 := 0
  outWords : Array UInt64 := #[]
  outPos : Nat := 8

namespace RefChallenger

def initV7 (zk : Bool) : RefChallenger :=
  if zk then
    { absorbInit := initStateOfPers persV7ZkAbsorbSingle
      squeezeInit := initStateOfPers persV7ZkSqueezeSingle
      state := friChalInitStateV7Zk }
  else
    { absorbInit := initStateOfPers persV7AbsorbSingle
      squeezeInit := initStateOfPers persV7SqueezeSingle
      state := friChalInitStateV7 }

def observeBytes (c : RefChallenger) (bs : ByteArray) : RefChallenger :=
  { c with pending := c.pending ++ bs, outWords := #[], outPos := 8 }

def observeU64 (c : RefChallenger) (v : UInt64) : RefChallenger :=
  c.observeBytes (pushU64LE ByteArray.empty v)

def observeExt5 (c : RefChallenger) (e : Fp5) : RefChallenger :=
  c.observeBytes (pushExt5 ByteArray.empty e)

def observeDigest64 (c : RefChallenger) (d : Digest64) : RefChallenger :=
  c.observeBytes d.toBytes

def flush (c : RefChallenger) : RefChallenger :=
  if c.pending.size == 0 then c
  else
    let nr := c.round + 1
    let msg := pushDigest64 (pushU64LE ByteArray.empty nr) c.state ++ c.pending
    { c with state := hashWithInit c.absorbInit msg, round := nr, pending := ByteArray.empty,
             squeezeCtr := 0, outWords := #[], outPos := 8 }

def squeezeBlock (c : RefChallenger) : RefChallenger × Array UInt64 :=
  let c := c.flush
  let msg := pushU64LE (pushDigest64 (pushU64LE ByteArray.empty c.round) c.state) c.squeezeCtr
  let d := hashWithInit c.squeezeInit msg
  let ws := #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]
  ({ c with squeezeCtr := c.squeezeCtr + 1, outWords := ws, outPos := 0 }, ws)

def sampleU64 (c : RefChallenger) : RefChallenger × UInt64 :=
  let c := c.flush
  if h : c.outPos < c.outWords.size then ({ c with outPos := c.outPos + 1 }, c.outWords[c.outPos])
  else
    let (c', ws) := c.squeezeBlock
    ({ c' with outPos := 1 }, ws.getD 0 0)

def sampleBase (c : RefChallenger) (fuel : Nat := 256) : RefChallenger × Option Goldilocks :=
  match fuel with
  | 0 => (c, none)
  | k + 1 =>
    let (c', w) := c.sampleU64
    if w < friP64 then (c', some ⟨w⟩) else sampleBase c' k

def sampleExt5 (c : RefChallenger) : RefChallenger × Option Fp5 :=
  let (c, a0) := c.sampleBase
  let (c, a1) := c.sampleBase
  let (c, a2) := c.sampleBase
  let (c, a3) := c.sampleBase
  let (c, a4) := c.sampleBase
  match a0, a1, a2, a3, a4 with
  | some c0, some c1, some c2, some c3, some c4 => (c, some ⟨c0, c1, c2, c3, c4⟩)
  | _, _, _, _, _ => (c, none)

def sampleBits (c : RefChallenger) (bits : Nat) : RefChallenger × Nat :=
  let (c', w) := c.sampleU64
  if bits == 0 then (c', 0)
  else (c', (w &&& (((1 : UInt64) <<< bits.toUInt64) - 1)).toNat)

def checkWitness (c : RefChallenger) (bits : Nat) (w : UInt64) : Bool × RefChallenger :=
  if bits == 0 then (true, c)
  else
    let c1 := c.observeU64 w
    let (c2, s) := c1.sampleBits bits
    (s == 0, c2)

def grindPow (c : RefChallenger) (bits : Nat) (maxIters : Nat := 1 <<< 20) : Option (UInt64 × RefChallenger) :=
  go maxIters 0
where
  go : Nat → UInt64 → Option (UInt64 × RefChallenger)
    | 0, _ => none
    | rem + 1, w =>
      let (ok, c') := c.checkWitness bits w
      if ok then some (w, c') else go rem (w + 1)

end RefChallenger

private def bitRevPermute (a : Array UInt64) (logN : Nat) : Array UInt64 :=
  let n := 1 <<< logN
  go n 0 a
where
  go : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, i, arr =>
      let j := reverseBitsLen i logN
      if i < j then
        let vi := arr.getD i 0
        let vj := arr.getD j 0
        go rem (i + 1) ((arr.setIfInBounds i vj).setIfInBounds j vi)
      else go rem (i + 1) arr

private def nttDitCoreRef (a : Array UInt64) (logN : Nat) (inv : Bool) : Array UInt64 :=
  stages logN 0 a
where
  stageLoop (tw : Array UInt64) (half step : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, base, arr =>
      let arr' := inner tw base half half 0 arr
      stageLoop tw half step rem (base + step) arr'
  inner (tw : Array UInt64) (base half : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, j, arr =>
      let u := arr.getD (base + j) 0
      let v := arr.getD (base + j + half) 0
      let t := glMul v (tw.getD j 0)
      inner tw base half rem (j + 1)
        ((arr.setIfInBounds (base + j) (glAdd u t)).setIfInBounds (base + j + half) (glSub u t))
  stages : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, s, arr =>
      let half := 1 <<< s
      let numBlocks := 1 <<< (logN - 1 - s)
      let root := if inv then twoAdicInvGen (s + 1) else twoAdicGen (s + 1)
      let tw := powersU64 root half
      stages rem (s + 1) (stageLoop tw half (2 * half) numBlocks 0 arr)

private def cosetLdeBitRevRef (coeffs : Array UInt64) (logTarget : Nat) : Array UInt64 :=
  let targetLen := 1 <<< logTarget
  let sPows := powersU64 friCosetShift coeffs.size
  let padded := Array.ofFn (n := targetLen) fun i =>
    if i.val < coeffs.size then glMul (coeffs.getD i.val 0) (sPows.getD i.val 0) else 0
  let natEvals := nttDitCoreRef (bitRevPermute padded logTarget) logTarget false
  bitRevPermute natEvals logTarget

private def blindPolyCoeffsRef (coeffs blind : Array UInt64) (logDeg : Nat) : Array UInt64 :=
  let n := 1 <<< logDeg
  Array.ofFn (n := 2 * n) fun i =>
    if i.val < n then glSub (coeffs.getD i.val 0) (blind.getD i.val 0)
    else blind.getD (i.val - n) 0

private def evalBasePolyAtFp5 (coeffs : Array UInt64) (z : Fp5) : Fp5 :=
  go coeffs.size Fp5.zero
where
  go : Nat → Fp5 → Fp5
    | 0, acc => acc
    | i + 1, acc =>
      let prod := Fp5.mul acc z
      let ci : Goldilocks := ⟨coeffs.getD i 0⟩
      go i { prod with c0 := Goldilocks.add prod.c0 ci }

private def evalFp5PolyHorner (coeffs : Array Fp5) (x : Fp5) : Fp5 :=
  go coeffs.size Fp5.zero
where
  go : Nat → Fp5 → Fp5
    | 0, acc => acc
    | i + 1, acc => go i (Fp5.add (Fp5.mul acc x) (coeffs.getD i Fp5.zero))

private def ext5InttBitRevRef (evals : Array Fp5) (logN : Nat) : Array Fp5 :=
  let n := 1 <<< logN
  let nInv := glInv n.toUInt64
  let doCoord (getC : Fp5 → UInt64) : Array UInt64 :=
    let raw := Array.ofFn (n := n) fun i => getC (evals.getD i.val Fp5.zero)
    let dit := nttDitCoreRef raw logN true
    dit.map fun x => glMul x nInv
  let r0 := doCoord (·.c0.val)
  let r1 := doCoord (·.c1.val)
  let r2 := doCoord (·.c2.val)
  let r3 := doCoord (·.c3.val)
  let r4 := doCoord (·.c4.val)
  Array.ofFn (n := n) fun i =>
    ⟨⟨r0.getD i.val 0⟩, ⟨r1.getD i.val 0⟩, ⟨r2.getD i.val 0⟩, ⟨r3.getD i.val 0⟩, ⟨r4.getD i.val 0⟩⟩

private def deriveLeafSaltRef (saltSeed32 : ByteArray) (height rowIdx : Nat) : Digest64 :=
  let msg := pushU64LE (pushU64LE ByteArray.empty height.toUInt64) rowIdx.toUInt64
  blake2bHashKeyed saltSeed32 persV7ZkSalt msg

private def sortDedupAsc (xs : List Nat) : List Nat :=
  (xs.mergeSort fun a b => a ≤ b).eraseRepsBy (· == ·)

private def buildRefMerkleTree (zk : Bool) (logH : Nat) (rowBytes : Nat → ByteArray)
    (saltSeed? : Option ByteArray) : Array (Array Digest64) × Array Digest64 :=
  let n := 1 <<< logH
  let leafInit := initStateOfPers (if zk then persV7ZkMerkleLeaf else persV7MerkleLeaf)
  let compInit := initStateOfPers (if zk then persV7ZkMerkleComp else persV7MerkleCompress)
  let salts : Array Digest64 :=
    match saltSeed? with
    | some sd => Array.ofFn (n := n) fun r => deriveLeafSaltRef sd n r.val
    | none => #[]
  let leafLayer : Array Digest64 := Array.ofFn (n := n) fun r =>
    let payload :=
      match saltSeed? with
      | some _ => rowBytes r.val ++ (salts.getD r.val Digest64.zero).toBytes
      | none => rowBytes r.val
    hashWithInit leafInit payload
  let layers := buildUp compInit logH leafLayer #[leafLayer]
  (layers, salts)
where
  buildUp (compInit : Digest64) : Nat → Array Digest64 → Array (Array Digest64) → Array (Array Digest64)
    | 0, _, acc => acc
    | rem + 1, prev, acc =>
      let pairs := prev.size / 2
      let next := Array.ofFn (n := pairs) fun i =>
        compress compInit (pair64Block (prev.getD (2 * i.val) Digest64.zero)
          (prev.getD (2 * i.val + 1) Digest64.zero)) 128 0 true
      buildUp compInit rem next (acc.push next)

private def openMultiPrunedRef (layers : Array (Array Digest64)) (topLogH : Nat)
    (indices : Array Nat) : Array Digest64 :=
  let frontier := sortDedupAsc indices.toList
  ascend topLogH 0 frontier #[]
where
  walkLevel (layer : Array Digest64) : Nat → List Nat → List Nat → Array Digest64 → List Nat × Array Digest64
    | 0, _, nextRev, sibs => (nextRev.reverse, sibs)
    | _, [], nextRev, sibs => (nextRev.reverse, sibs)
    | fuel + 1, idx :: rest, nextRev, sibs =>
      match rest with
      | next :: rest' =>
        if idx / 2 == next / 2 then
          walkLevel layer fuel rest' (idx / 2 :: nextRev) sibs
        else
          walkLevel layer fuel rest (idx / 2 :: nextRev) (sibs.push (layer.getD (idx ^^^ 1) Digest64.zero))
      | [] =>
        ((idx / 2 :: nextRev).reverse, sibs.push (layer.getD (idx ^^^ 1) Digest64.zero))
  ascend : Nat → Nat → List Nat → Array Digest64 → Array Digest64
    | 0, _, _, sibs => sibs
    | rem + 1, lv, frontier, sibs =>
      let (nf, sibs') := walkLevel (layers.getD lv #[]) frontier.length frontier [] sibs
      ascend rem (lv + 1) nf sibs'

private def putVecBytes {α : Type} (putE : ByteArray → α → ByteArray) (bs : ByteArray) (xs : Array α) : ByteArray :=
  xs.foldl putE (pushU64LE bs xs.size.toUInt64)

private def putOpeningProofBytes (zk : Bool) (bs : ByteArray) (salts : Array Digest64)
    (uniqueIdx : List Nat) (sibs : Array Digest64) : ByteArray :=
  let bs1 :=
    if zk then
      let sArr : Array Digest64 := (uniqueIdx.map fun u => salts.getD u Digest64.zero).toArray
      putVecBytes (putVecBytes pushDigest64) bs #[sArr]
    else bs
  putVecBytes pushDigest64 bs1 sibs

/-- **Exact pure-Lean reference `v7` / `v7-zk` FRI prover** producing the exact
`384 B claims header || WireV7 proof ([0xF9, 0x00/0x02, 0x00, 0x06] || bincode FriProof)`
byte stream expected from the standalone x86-64 `cryptix-fri-prover` ELF64 binary! -/
def proveFriRef (zk : Bool) (seed64 : ByteArray) : Option ByteArray := do
  let logDeg := if zk then friLogBaseDeg + 1 else friLogBaseDeg
  let logH := logDeg + friLogBlowup
  let domN := 1 <<< logH
  let numRounds := logH - (friLogFinalPolyLen + friLogBlowup)
  -- 1. Optional ZK degree-doubling polynomial blinding + input salt seed (`P1-2` fail-closed!)
  let (polyCoeffs, inputSaltSeed?, rng1?) ←
    if zk then
      let rng0 ← RefCsprng.init seed64
      let mut r := rng0
      let mut blinded : Array (Array UInt64) := #[]
      for c in [0:friWidth] do
        let (r', b) := r.nextGoldilocksArray (1 <<< friLogBaseDeg)
        r := r'
        blinded := blinded.push (blindPolyCoeffsRef (friBasePolyCoeffs.getD c #[]) b friLogBaseDeg)
      let (r'', sd) := r.nextSeed32
      some (blinded, some sd, some r'')
    else
      some (friBasePolyCoeffs, none, none)
  -- 2. Coset LDE & OOD evaluations
  let ldeCols := polyCoeffs.map fun cs => cosetLdeBitRevRef cs logH
  let vals0 := polyCoeffs.map fun cs => evalBasePolyAtFp5 cs friOpenZ0
  let vals1 := polyCoeffs.map fun cs => evalBasePolyAtFp5 cs friOpenZ1
  let inputRowBytes (r : Nat) : ByteArray :=
    (List.range friWidth).foldl (fun acc c => pushU64LE acc ((ldeCols.getD c #[]).getD r 0)) ByteArray.empty
  let (inLayers, inSalts) := buildRefMerkleTree zk logH inputRowBytes inputSaltSeed?
  let inRoot := (inLayers.getD logH #[]).getD 0 Digest64.zero
  -- 3. Transcript absorb (commitment, points, values) + TensorSchedule
  let mut ch := RefChallenger.initV7 zk
  ch := ch.observeDigest64 inRoot
  ch := ch.observeExt5 friOpenZ0
  ch := ch.observeExt5 friOpenZ1
  for v in vals0 do ch := ch.observeExt5 v
  for v in vals1 do ch := ch.observeExt5 v
  let (ch1, r0?) := ch.sampleExt5
  let (ch2, r1?) := ch1.sampleExt5
  let (ch3, s0?) := ch2.sampleExt5
  let r0 ← r0?
  let r1 ← r1?
  let s0 ← s0?
  ch := ch3
  let colW : Array Fp5 := #[Fp5.one, r0, r1, Fp5.mul r0 r1]
  let openW : Array Fp5 := #[Fp5.one, s0]
  let dotVals (vs : Array Fp5) : Fp5 :=
    (List.range friWidth).foldl (fun acc c => Fp5.add acc (Fp5.mul (colW.getD c Fp5.zero) (vs.getD c Fp5.zero))) Fp5.zero
  let cDot0 := dotVals vals0
  let cDot1 := dotVals vals1
  -- 4. Reduced opening vector of length domN
  let ωPows := powersU64 (twoAdicGen logH) domN
  let mut friCur : Array Fp5 := Array.ofFn (n := domN) fun i =>
    let x := glMul friCosetShift (ωPows.getD (reverseBitsLen i.val logH) 0)
    let xExt := Fp5.ofBase ⟨x⟩
    let oDot := (List.range friWidth).foldl (fun acc c =>
      Fp5.add acc (Fp5.mulBase ⟨(ldeCols.getD c #[]).getD i.val 0⟩ (colW.getD c Fp5.zero))) Fp5.zero
    let t0 := Fp5.mul (Fp5.mul (openW.getD 0 Fp5.zero) (Fp5.sub cDot0 oDot)) (Fp5.inv (Fp5.sub friOpenZ0 xExt))
    let t1 := Fp5.mul (Fp5.mul (openW.getD 1 Fp5.zero) (Fp5.sub cDot1 oDot)) (Fp5.inv (Fp5.sub friOpenZ1 xExt))
    Fp5.add t0 t1
  -- 5. FRI commit rounds
  let mut rng? := rng1?
  let mut roundRoots : Array Digest64 := #[]
  let mut roundTrees : Array (Array (Array Digest64) × Array Digest64) := #[]
  let mut roundEvals : Array (Array Fp5) := #[]
  for rIdx in [0:numRounds] do
    let curH := logH - rIdx
    let nextH := curH - 1
    let nextN := 1 <<< nextH
    let (rSd?, rng'?) ←
      if zk then
        let r ← rng?
        let (r', sd) := r.nextSeed32
        some (some sd, some r')
      else some (none, rng?)
    rng? := rng'?
    let curSnap := friCur
    roundEvals := roundEvals.push curSnap
    let rowB (row : Nat) : ByteArray :=
      pushExt5 (pushExt5 ByteArray.empty (curSnap.getD (2 * row) Fp5.zero)) (curSnap.getD (2 * row + 1) Fp5.zero)
    let (rLayers, rSalts) := buildRefMerkleTree zk nextH rowB rSd?
    let rRoot := (rLayers.getD nextH #[]).getD 0 Digest64.zero
    roundRoots := roundRoots.push rRoot
    roundTrees := roundTrees.push (rLayers, rSalts)
    ch := ch.observeDigest64 rRoot
    let (ch', beta?) := ch.sampleExt5
    let beta ← beta?
    ch := ch'
    let wP := powersU64 (twoAdicGen curH) nextN
    let wInvP := powersU64 (twoAdicInvGen curH) nextN
    friCur := Array.ofFn (n := nextN) fun k =>
      let rev := reverseBitsLen k.val nextH
      let x := wP.getD rev 0
      let invNeg2x := glMul friInvNeg2 (wInvP.getD rev 0)
      let e0 := curSnap.getD (2 * k.val) Fp5.zero
      let e1 := curSnap.getD (2 * k.val + 1) Fp5.zero
      let bMinusX : Fp5 := { beta with c0 := Goldilocks.sub beta.c0 ⟨x⟩ }
      Fp5.add e0 (Fp5.mulBase ⟨invNeg2x⟩ (Fp5.mul bMinusX (Fp5.sub e1 e0)))
  -- 6. Final polynomial INTT + finalMessageMulti + 8-bit PoW grinding + 16 query indices
  let allFinal := ext5InttBitRevRef friCur (friLogFinalPolyLen + friLogBlowup)
  let finalPoly := allFinal.extract 0 (1 <<< friLogFinalPolyLen)
  for c in finalPoly do ch := ch.observeExt5 c
  for _ in [0:numRounds] do ch := ch.observeU64 1
  let (powWit, chPow) ← ch.grindPow friQueryPowBits
  ch := chPow
  let mut qIdxs : Array Nat := #[]
  for _ in [0:friNumQueries] do
    let (ch', idx) := ch.sampleBits logH
    ch := ch'
    qIdxs := qIdxs.push idx
  -- 7. Serialize 384 B claims header || WireV7 framed proof
  let mut out := inRoot.toBytes
  for v in vals0 do out := pushExt5 out v
  for v in vals1 do out := pushExt5 out v
  out := out ++ (if zk then ⟨#[0xF9, 0x02, 0x00, 0x06]⟩ else ⟨#[0xF9, 0x00, 0x00, 0x06]⟩)
  -- commitPhaseCommits: vec cap1_64
  out := putVecBytes (fun b d => pushDigest64 (pushU64LE b 1) d) out roundRoots
  -- commitPowWitnesses: vec felt (all 0)
  out := putVecBytes pushU64LE out (Array.replicate numRounds (0 : UInt64))
  -- inputOpenings: vec (batchOpening) — 1 batch
  out := pushU64LE out 1
  out := pushU64LE out friNumQueries.toUInt64
  for t in [0:friNumQueries] do
    let idx := qIdxs.getD t 0
    out := pushU64LE out 1
    out := pushU64LE out friWidth.toUInt64
    for c in [0:friWidth] do
      out := pushU64LE out ((ldeCols.getD c #[]).getD idx 0)
  let inSibs := openMultiPrunedRef inLayers logH qIdxs
  out := putOpeningProofBytes zk out inSalts (sortDedupAsc qIdxs.toList) inSibs
  -- commitPhaseOpenings: vec commitPhaseStep
  out := pushU64LE out numRounds.toUInt64
  for rIdx in [0:numRounds] do
    out := out.push 1 -- logArity = 1
    out := pushU64LE out friNumQueries.toUInt64
    let rSnap := roundEvals.getD rIdx #[]
    for t in [0:friNumQueries] do
      let idx := qIdxs.getD t 0
      let sibIdx := (idx >>> rIdx) ^^^ 1
      out := pushU64LE out 1
      out := pushExt5 out (rSnap.getD sibIdx Fp5.zero)
    let rIdxs := qIdxs.map (· >>> (rIdx + 1))
    let (rLayers, rSalts) := roundTrees.getD rIdx (#[], #[])
    let rSibs := openMultiPrunedRef rLayers (logH - rIdx - 1) rIdxs
    out := putOpeningProofBytes zk out rSalts (sortDedupAsc rIdxs.toList) rSibs
  -- finalPoly & queryPowWitness
  out := putVecBytes pushExt5 out finalPoly
  out := pushU64LE out powWit
  some out

/-! ### Independent Pure-Lean Verifier for `384 B claims || WireV7` Output (Exact `Cryptix.CertiFRI` Logic) -/

structure FriVerifyReport where
  zk : Bool
  inputRoot : Digest64
  vals0 : Array Fp5
  vals1 : Array Fp5
  numRounds : Nat
  powWitness : UInt64
  wireProofBytes : ByteArray
  deriving BEq, DecidableEq

private def readU64At (bs : ByteArray) (off : Nat) : Except String (UInt64 × Nat) :=
  if off + 8 ≤ bs.size then .ok (word64 bs off, off + 8)
  else .error "fri verify: truncated u64"

private def readFeltAt (bs : ByteArray) (off : Nat) : Except String (Goldilocks × Nat) := do
  let (w, off') ← readU64At bs off
  if w < friP64 then .ok (⟨w⟩, off')
  else .error "fri verify: non-canonical Goldilocks element"

private def readExt5At (bs : ByteArray) (off : Nat) : Except String (Fp5 × Nat) := do
  let (c0, o1) ← readFeltAt bs off
  let (c1, o2) ← readFeltAt bs o1
  let (c2, o3) ← readFeltAt bs o2
  let (c3, o4) ← readFeltAt bs o3
  let (c4, o5) ← readFeltAt bs o4
  .ok (⟨c0, c1, c2, c3, c4⟩, o5)

private def readDigest64At (bs : ByteArray) (off : Nat) : Except String (Digest64 × Nat) :=
  match Digest64.ofBytesAt? bs off with
  | some d => .ok (d, off + 64)
  | none => .error "fri verify: truncated Digest64"

private def readCap1At (bs : ByteArray) (off : Nat) : Except String (Digest64 × Nat) := do
  let (len, o1) ← readU64At bs off
  if len != 1 then .error "fri verify: expected cap length 1"
  else readDigest64At bs o1

private def readArrayN {α : Type} (rd : ByteArray → Nat → Except String (α × Nat))
    (bs : ByteArray) (off : Nat) : Nat → Array α → Except String (Array α × Nat)
  | 0, acc => .ok (acc, off)
  | k + 1, acc => do
    let (x, off') ← rd bs off
    readArrayN rd bs off' k (acc.push x)

private def readVecAt {α : Type} (rd : ByteArray → Nat → Except String (α × Nat))
    (bs : ByteArray) (off : Nat) (maxLen : Nat := 4096) : Except String (Array α × Nat) := do
  let (len, o1) ← readU64At bs off
  if len.toNat > maxLen then .error "fri verify: vector length exceeds bound"
  else readArrayN rd bs o1 len.toNat (Array.mkEmpty len.toNat)

private def verifyPrunedMerkle (zk : Bool) (topLogH : Nat) (root : Digest64)
    (indices : Array Nat) (leafPayloads : Array ByteArray) (salts? : Option (Array Digest64))
    (sibs : Array Digest64) : Except String Unit := do
  let leafInit := initStateOfPers (if zk then persV7ZkMerkleLeaf else persV7MerkleLeaf)
  let compInit := initStateOfPers (if zk then persV7ZkMerkleComp else persV7MerkleCompress)
  let uniq := sortDedupAsc indices.toList
  let saltMap : List (Nat × Digest64) ←
    match salts? with
    | none =>
      if zk then .error "fri verify: missing ZK salts" else .ok []
    | some sArr =>
      if sArr.size != uniq.length then .error "fri verify: salt count mismatch"
      else .ok (uniq.zip sArr.toList)
  -- Compute per-query leaf digest and deduplicate by ascending index
  let mut pairs : List (Nat × Digest64) := []
  for t in [0:indices.size] do
    let idx := indices.getD t 0
    let basePay := leafPayloads.getD t ByteArray.empty
    let pay ←
      if zk then
        match saltMap.lookup idx with
        | some s => .ok (basePay ++ s.toBytes)
        | none => .error "fri verify: missing salt for query index"
      else .ok basePay
    let d := hashWithInit leafInit pay
    pairs := pairs ++ [(idx, d)]
  -- Verify duplicate query indices hash identically
  let sorted := pairs.mergeSort fun a b => a.1 ≤ b.1
  let mut frontier : List (Nat × Digest64) := []
  for (idx, d) in sorted do
    match frontier.reverse with
    | (pIdx, pD) :: _ =>
      if pIdx == idx then
        if pD != d then throw "fri verify: inconsistent duplicate query leaf"
      else frontier := frontier ++ [(idx, d)]
    | [] => frontier := [(idx, d)]
  -- Ascend topLogH levels consuming sibs in exact Plonky3 pruned order
  let mut sibPos := 0
  for _ in [0:topLogH] do
    let mut nextF : List (Nat × Digest64) := []
    let mut cur := frontier
    let mut fuel := frontier.length + 1
    while fuel > 0 && !cur.isEmpty do
      fuel := fuel - 1
      match cur with
      | [] => break
      | [(idx, d)] =>
        if h : sibPos < sibs.size then
          let s := sibs[sibPos]
          sibPos := sibPos + 1
          let parent :=
            if idx % 2 == 0 then compress compInit (pair64Block d s) 128 0 true
            else compress compInit (pair64Block s d) 128 0 true
          nextF := nextF ++ [(idx / 2, parent)]
          cur := []
        else throw "fri verify: truncated pruned Merkle siblings"
      | (idx, d) :: (idx2, d2) :: rest =>
        if idx / 2 == idx2 / 2 then
          let parent := compress compInit (pair64Block d d2) 128 0 true
          nextF := nextF ++ [(idx / 2, parent)]
          cur := rest
        else
          if h : sibPos < sibs.size then
            let s := sibs[sibPos]
            sibPos := sibPos + 1
            let parent :=
              if idx % 2 == 0 then compress compInit (pair64Block d s) 128 0 true
              else compress compInit (pair64Block s d) 128 0 true
            nextF := nextF ++ [(idx / 2, parent)]
            cur := (idx2, d2) :: rest
          else throw "fri verify: truncated pruned Merkle siblings"
    frontier := nextF
  if sibPos != sibs.size then
    throw s!"fri verify: unused pruned siblings ({sibs.size - sibPos})"
  match frontier with
  | [(0, gotRoot)] =>
    if gotRoot == root then .ok ()
    else throw "fri verify: Merkle root mismatch"
  | _ => throw "fri verify: invalid final Merkle frontier"

/-- **Strict Independent Verifier** for the raw `stdout` output of `cryptix-fri-prover`
(`384 B claims || WireV7 proof [0xF9, 0x00/0x02, 0x00, 0x06]`). Rejects any tampered byte,
bad tag, non-canonical field element, PoW failure, Merkle mismatch, fold mismatch, or trailing byte! -/
def verifyFriOutputRef (zk : Bool) (raw : ByteArray) : Except String FriVerifyReport := do
  if raw.size < friClaimsHeaderBytes + 4 then
    throw s!"fri verify: output too short ({raw.size} B)"
  let logDeg := if zk then friLogBaseDeg + 1 else friLogBaseDeg
  let logH := logDeg + friLogBlowup
  let numRounds := logH - (friLogFinalPolyLen + friLogBlowup)
  -- 1. Parse 384 B claims header
  let (inRoot, o1) ← readDigest64At raw 0
  let (vals0, o2) ← readArrayN readExt5At raw o1 friWidth #[]
  let (vals1, o3) ← readArrayN readExt5At raw o2 friWidth #[]
  if o3 != friClaimsHeaderBytes then throw "fri verify: internal claims offset error"
  -- 2. Verify exact WireV7 header `[0xF9, 0x00/0x02, 0x00, 0x06]`
  let expTag1 : UInt8 := if zk then 0x02 else 0x00
  if byteOrZero raw o3 != 0xF9 || byteOrZero raw (o3 + 1) != expTag1 ||
     byteOrZero raw (o3 + 2) != 0x00 || byteOrZero raw (o3 + 3) != 0x06 then
    throw "fri verify: invalid WireV7 framing header"
  let mut off := o3 + 4
  -- 3. Decode WireV7 FriProof fields
  let (commitRoots, o4) ← readVecAt readCap1At raw off 16
  off := o4
  let (commitPows, o5) ← readVecAt readFeltAt raw off 16
  off := o5
  if commitRoots.size != numRounds || commitPows.size != numRounds then
    throw "fri verify: round count mismatch"
  let (numBatches, o6) ← readU64At raw off
  off := o6
  if numBatches != 1 then throw "fri verify: expected 1 input batch"
  let (inOpenedRows, o7) ← readVecAt (readVecAt (readVecAt readFeltAt · · 16) · · 8) raw off 64
  off := o7
  if inOpenedRows.size != friNumQueries then throw "fri verify: input query count mismatch"
  let (inSalts?, o8) ←
    if zk then
      let (sGrps, o') ← readVecAt (readVecAt readDigest64At · · 64) raw off 8
      if sGrps.size != 1 then throw "fri verify: expected 1 input salt group"
      .ok (some (sGrps.getD 0 #[]), o')
    else .ok (none, off)
  off := o8
  let (inSibs, o9) ← readVecAt readDigest64At raw off 512
  off := o9
  -- Commit phase openings
  let (nSteps, o10) ← readU64At raw off
  off := o10
  if nSteps.toNat != numRounds then throw "fri verify: commitPhaseOpenings count mismatch"
  let mut roundSibVals : Array (Array Fp5) := #[]
  let mut roundSalts : Array (Option (Array Digest64)) := #[]
  let mut roundPruned : Array (Array Digest64) := #[]
  for _ in [0:numRounds] do
    if off >= raw.size then throw "fri verify: truncated logArity"
    let la := byteOrZero raw off
    off := off + 1
    if la != 1 then throw s!"fri verify: expected logArity=1, got {la}"
    let (sVals, os1) ← readVecAt (readVecAt readExt5At · · 8) raw off 64
    off := os1
    if sVals.size != friNumQueries then throw "fri verify: siblingValues count mismatch"
    let mut flatS : Array Fp5 := #[]
    for row in sVals do
      if row.size != 1 then throw "fri verify: expected 1 sibling value per query"
      flatS := flatS.push (row.getD 0 Fp5.zero)
    roundSibVals := roundSibVals.push flatS
    let (rS?, os2) ←
      if zk then
        let (sGrps, o') ← readVecAt (readVecAt readDigest64At · · 64) raw off 8
        if sGrps.size != 1 then throw "fri verify: expected 1 round salt group"
        .ok (some (sGrps.getD 0 #[]), o')
      else .ok (none, off)
    off := os2
    roundSalts := roundSalts.push rS?
    let (rSibs, os3) ← readVecAt readDigest64At raw off 512
    off := os3
    roundPruned := roundPruned.push rSibs
  let (finalPoly, o11) ← readVecAt readExt5At raw off 16
  off := o11
  if finalPoly.size != (1 <<< friLogFinalPolyLen) then throw "fri verify: finalPoly length mismatch"
  let (powWit, o12) ← readFeltAt raw off
  off := o12
  if off != raw.size then throw s!"fri verify: trailing bytes ({raw.size - off})"
  -- 4. Replay Fiat-Shamir transcript
  let mut ch := RefChallenger.initV7 zk
  ch := ch.observeDigest64 inRoot
  ch := ch.observeExt5 friOpenZ0
  ch := ch.observeExt5 friOpenZ1
  for v in vals0 do ch := ch.observeExt5 v
  for v in vals1 do ch := ch.observeExt5 v
  let (c1, r0?) := ch.sampleExt5
  let (c2, r1?) := c1.sampleExt5
  let (c3, s0?) := c2.sampleExt5
  let r0 ← match r0? with | some v => .ok v | none => .error "fri verify: r0 exhausted"
  let r1 ← match r1? with | some v => .ok v | none => .error "fri verify: r1 exhausted"
  let s0 ← match s0? with | some v => .ok v | none => .error "fri verify: s0 exhausted"
  ch := c3
  let colW : Array Fp5 := #[Fp5.one, r0, r1, Fp5.mul r0 r1]
  let openW : Array Fp5 := #[Fp5.one, s0]
  let mut betas : Array Fp5 := #[]
  for i in [0:numRounds] do
    ch := ch.observeDigest64 (commitRoots.getD i Digest64.zero)
    let (ch', b?) := ch.sampleExt5
    let b ← match b? with | some v => .ok v | none => .error "fri verify: beta exhausted"
    ch := ch'
    betas := betas.push b
  for fp in finalPoly do ch := ch.observeExt5 fp
  for _ in [0:numRounds] do ch := ch.observeU64 1
  let (powOk, chPow) := ch.checkWitness friQueryPowBits powWit.val
  if !powOk then throw "fri verify: query PoW witness check failed"
  ch := chPow
  let mut qIdxs : Array Nat := #[]
  for _ in [0:friNumQueries] do
    let (ch', q) := ch.sampleBits logH
    ch := ch'
    qIdxs := qIdxs.push q
  -- 5. Verify input batch Merkle multi-opening
  let mut inPayloads : Array ByteArray := #[]
  for t in [0:friNumQueries] do
    let mats := inOpenedRows.getD t #[]
    if mats.size != 1 then throw "fri verify: expected 1 matrix per query"
    let row := mats.getD 0 #[]
    if row.size != friWidth then throw "fri verify: opened row width mismatch"
    let mut b := ByteArray.empty
    for x in row do b := pushU64LE b x.val
    inPayloads := inPayloads.push b
  verifyPrunedMerkle zk logH inRoot qIdxs inPayloads inSalts? inSibs
  -- 6. Verify all 16 query fold chains & collect reconstructed round rows
  let mut roundRecPayloads : Array (Array ByteArray) := Array.replicate numRounds #[]
  let ωH := twoAdicGen logH
  for t in [0:friNumQueries] do
    let q := qIdxs.getD t 0
    let row := (inOpenedRows.getD t #[]).getD 0 #[]
    let x0 := glMul friCosetShift (glPow ωH (reverseBitsLen q logH))
    let x0Ext := Fp5.ofBase ⟨x0⟩
    if Fp5.sub friOpenZ0 x0Ext == Fp5.zero || Fp5.sub friOpenZ1 x0Ext == Fp5.zero then
      throw "fri verify: opening point equals query point"
    let dotDiff (claimed : Array Fp5) : Fp5 :=
      (List.range friWidth).foldl (fun acc c =>
        let diff := Fp5.sub (claimed.getD c Fp5.zero) (Fp5.ofBase (row.getD c Goldilocks.zero))
        Fp5.add acc (Fp5.mul (colW.getD c Fp5.zero) diff)) Fp5.zero
    let term0 := Fp5.mul (Fp5.mul (openW.getD 0 Fp5.zero) (dotDiff vals0)) (Fp5.inv (Fp5.sub friOpenZ0 x0Ext))
    let term1 := Fp5.mul (Fp5.mul (openW.getD 1 Fp5.zero) (dotDiff vals1)) (Fp5.inv (Fp5.sub friOpenZ1 x0Ext))
    let mut folded := Fp5.add term0 term1
    for i in [0:numRounds] do
      let sib := (roundSibVals.getD i #[]).getD t Fp5.zero
      let idxShifted := q >>> i
      let (e0, e1) := if idxShifted % 2 == 0 then (folded, sib) else (sib, folded)
      let rowPay := pushExt5 (pushExt5 ByteArray.empty e0) e1
      roundRecPayloads := roundRecPayloads.setIfInBounds i ((roundRecPayloads.getD i #[]).push rowPay)
      let curH := logH - i
      let pairIdx := q >>> (i + 1)
      let x := glPow (twoAdicGen curH) (reverseBitsLen (2 * pairIdx) curH)
      let neg2x := glSub 0 (glAdd x x)
      let beta := betas.getD i Fp5.zero
      let bMinusX : Fp5 := { beta with c0 := Goldilocks.sub beta.c0 ⟨x⟩ }
      folded := Fp5.add e0 (Fp5.mulBase ⟨glInv neg2x⟩ (Fp5.mul bMinusX (Fp5.sub e1 e0)))
    let finalPt := Fp5.ofBase ⟨glPow (twoAdicGen (logH - numRounds)) (reverseBitsLen (q >>> numRounds) (logH - numRounds))⟩
    let expectedFinal := evalFp5PolyHorner finalPoly finalPt
    if folded != expectedFinal then
      throw s!"fri verify: final polynomial mismatch at query {t}"
  -- 7. Verify all FRI commit-phase Merkle openings against reconstructed rows
  for i in [0:numRounds] do
    let rIdxs := qIdxs.map (· >>> (i + 1))
    verifyPrunedMerkle zk (logH - i - 1) (commitRoots.getD i Digest64.zero)
      rIdxs (roundRecPayloads.getD i #[]) (roundSalts.getD i none) (roundPruned.getD i #[])
  .ok {
    zk, inputRoot := inRoot, vals0, vals1, numRounds,
    powWitness := powWit.val,
    wireProofBytes := raw.extract friClaimsHeaderBytes raw.size
  }

/-! ## Section 2: Read-Only `.rodata` Image (`rodataBase = 0x0800_0000`, `8,128` B) -/

def roPolyCoeffsOff    : Nat := 0x0000 -- 512 B (4 × 16 × 8 B)
def roOpenPointsOff    : Nat := 0x0200 -- 80 B + 48 B pad -> 0x0280
def roGlConstsOff      : Nat := 0x0280 -- 64 B (eps, p, allOnes, invNeg2, inv16, cosetShift, 0, 0)
def roZetasOff         : Nat := 0x02C0 -- 64 B ([1, W1, W2, W3, W4, 0, 0, 0])
def roShiftPowsOff     : Nat := 0x0300 -- 256 B (7^0 .. 7^31)
def roOmega8Off        : Nat := 0x0400 -- 2048 B (ω_8^0 .. ω_8^255)
def roOmega8InvOff     : Nat := 0x0C00 -- 2048 B (ω_8^-0 .. ω_8^-255)
def roFwdTwiddlesOff   : Nat := 0x1400 -- 2048 B (255 twiddles for stages 0..7 + 1 pad qword)
def roInvTwiddlesOff   : Nat := 0x1C00 -- 128 B  (15 inv twiddles for stages 0..3 + 1 pad qword)
def roB2IvOff          : Nat := 0x1C80 -- 64 B
def roB2V7LeafOff      : Nat := 0x1CC0 -- 64 B
def roB2V7CompOff      : Nat := 0x1D00 -- 64 B
def roB2V7AbsOff       : Nat := 0x1D40 -- 64 B
def roB2V7SqzOff       : Nat := 0x1D80 -- 64 B
def roB2V7ZkLeafOff    : Nat := 0x1DC0 -- 64 B
def roB2V7ZkCompOff    : Nat := 0x1E00 -- 64 B
def roB2V7ZkAbsOff     : Nat := 0x1E40 -- 64 B
def roB2V7ZkSqzOff     : Nat := 0x1E80 -- 64 B
def roB2CsprngInitOff  : Nat := 0x1EC0 -- 64 B (initState 64 64 "" "ix/v7zk/csprng\0\0")
def roB2SaltInitOff    : Nat := 0x1F00 -- 64 B (initState 64 32 "" "ix/v7zk/salt\0\0\0\0")
def roChalInitV7Off    : Nat := 0x1F40 -- 64 B
def roChalInitV7ZkOff  : Nat := 0x1F80 -- 64 B
def roTotalBytes       : Nat := 0x1FC0 -- 8,128 B (64-byte aligned)

private def u64LEList (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
   (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

private def listU64LE (ws : List UInt64) : List UInt8 :=
  ws.flatMap u64LEList

private def digestLEList (d : Digest64) : List UInt8 :=
  listU64LE [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

private def fp5LEList (e : Fp5) : List UInt8 :=
  listU64LE [e.c0.val, e.c1.val, e.c2.val, e.c3.val, e.c4.val]

private def fwdTwiddlesU64 : List UInt64 :=
  ((List.range 8).flatMap fun s => (powersU64 (twoAdicGen (s + 1)) (1 <<< s)).toList) ++ [0]

private def invTwiddlesU64 : List UInt64 :=
  ((List.range 4).flatMap fun s => (powersU64 (twoAdicInvGen (s + 1)) (1 <<< s)).toList) ++ [0]

/-- Pure-list `.rodata` image (`8,128` bytes, 64-byte aligned) mapped `PF_R` at `0x0800_0000`. -/
def friRodataList : List UInt8 :=
  (friBasePolyCoeffs.toList.flatMap fun col => listU64LE col.toList) ++
  fp5LEList friOpenZ0 ++ fp5LEList friOpenZ1 ++ List.replicate 48 0 ++
  listU64LE [friEps64, friP64, 0xFFFFFFFFFFFFFFFF, friInvNeg2, friInv16, friCosetShift, 0, 0] ++
  listU64LE [1, Fp5.W1.val, Fp5.W2.val, Fp5.W3.val, Fp5.W4.val, 0, 0, 0] ++
  listU64LE (powersU64 friCosetShift 32).toList ++
  listU64LE (powersU64 (twoAdicGen 8) 256).toList ++
  listU64LE (powersU64 (twoAdicInvGen 8) 256).toList ++
  listU64LE fwdTwiddlesU64 ++
  listU64LE invTwiddlesU64 ++
  digestLEList iv ++
  digestLEList (initStateOfPers persV7MerkleLeaf) ++
  digestLEList (initStateOfPers persV7MerkleCompress) ++
  digestLEList (initStateOfPers persV7AbsorbSingle) ++
  digestLEList (initStateOfPers persV7SqueezeSingle) ++
  digestLEList (initStateOfPers persV7ZkMerkleLeaf) ++
  digestLEList (initStateOfPers persV7ZkMerkleComp) ++
  digestLEList (initStateOfPers persV7ZkAbsorbSingle) ++
  digestLEList (initStateOfPers persV7ZkSqueezeSingle) ++
  digestLEList (initState 64 64 ByteArray.empty persV7ZkCsprng) ++
  digestLEList (initState 64 32 ByteArray.empty persV7ZkSalt) ++
  digestLEList friChalInitStateV7 ++
  digestLEList friChalInitStateV7Zk

/-- Strictly read-only `.rodata` `ByteArray` (`8,128` B) mapped `PF_R` at `0x0800_0000`. -/
def friRodata : ByteArray := ⟨⟨friRodataList⟩⟩

private theorem listU64LE_length (ws : List UInt64) : (listU64LE ws).length = 8 * ws.length := by
  unfold listU64LE
  induction ws with
  | nil => rfl
  | cons _ xs ih => simp [List.flatMap_cons, u64LEList, ih]; omega

theorem friRodata_size : friRodata.size = roTotalBytes := by
  change friRodataList.length = roTotalBytes
  decide +kernel

/-! ## Section 3: Compact Two-Pass Labeled Integer x86-64 Assembler (Zero HW FP!) -/

section Asm

private inductive AsmItem where
  | raw (bs : List UInt8)
  | label (name : String)
  | jmp (target : String)
  | jcc (cc : UInt8) (target : String)
  | call (target : String)

private def AsmItem.byteLen : AsmItem → Nat
  | .raw bs => bs.length
  | .label _ => 0
  | .jmp _ => 5
  | .jcc _ _ => 6
  | .call _ => 5

private def le32Signed (v : Int) : List UInt8 :=
  let u : Nat := (v % (2 ^ 32 : Int)).toNat
  [UInt8.ofNat (u % 256), UInt8.ofNat ((u / 256) % 256),
   UInt8.ofNat ((u / 65536) % 256), UInt8.ofNat ((u / 16777216) % 256)]

private def collectStep (acc : Nat × List (String × Nat)) (it : AsmItem) : Nat × List (String × Nat) :=
  match it with
  | .label s => (acc.1, (s, acc.1) :: acc.2)
  | _ => (acc.1 + it.byteLen, acc.2)

private def collectLabels (items : List AsmItem) : List (String × Nat) :=
  (items.foldl collectStep (0, [])).2

private def lookupLabel (tbl : List (String × Nat)) (name : String) : Nat :=
  match tbl.find? (fun p => p.1 == name) with
  | some (_, off) => off
  | none => 0

private def assembleStep (tbl : List (String × Nat)) (st : Nat × List (List UInt8)) (it : AsmItem) :
    Nat × List (List UInt8) :=
  let pos := st.1
  match it with
  | .label _ => st
  | .raw bs => (pos + bs.length, bs :: st.2)
  | .jmp t =>
      let next := pos + 5
      let tgt := lookupLabel tbl t
      (next, (0xE9 :: le32Signed (Int.ofNat tgt - Int.ofNat next)) :: st.2)
  | .jcc cc t =>
      let next := pos + 6
      let tgt := lookupLabel tbl t
      (next, (0x0F :: (0x80 + cc) :: le32Signed (Int.ofNat tgt - Int.ofNat next)) :: st.2)
  | .call t =>
      let next := pos + 5
      let tgt := lookupLabel tbl t
      (next, (0xE8 :: le32Signed (Int.ofNat tgt - Int.ofNat next)) :: st.2)

private def assemble (items : List AsmItem) : List UInt8 × List (String × Nat) :=
  let tbl := collectLabels items
  let (_, revChunks) := items.foldl (assembleStep tbl) (0, [])
  (revChunks.reverse.flatten, tbl)

-- Verified integer-only x86-64 encoders (`X86.Encode.encodeList`, ZERO FP instructions!)
private def opE (o : Op) (args : List Arg) : AsmItem := .raw (Encode.encodeList o args)
private def insE : IxCC.X86.Instr → AsmItem
  | .op o args => opE o args
  | _ => .raw []

private def mkAddr (b : GPR) (disp : Nat := 0) (idx : Option IndexReg := none) (sc : Scale := .one) : MemAddr :=
  { base := some b, index := idx, scale := sc, displacement := UInt32.ofNat disp }

private def mov64I (r : GPR) (v : Nat) : AsmItem := insE (IxCC.X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def mov64U (r : GPR) (v : UInt64) : AsmItem := insE (IxCC.X86.Instr.mov .w64 r (.imm v))
private def mov32I (r : GPR) (v : UInt32) : AsmItem := insE (IxCC.X86.Instr.mov .w32 r (.imm v.toUInt64))
private def mov64R (d s : GPR) : AsmItem :=
  if s == .rbx || s == .r11 then
    opE { mn := .mov, w := .w64, form := .RM } [.reg d, .reg s]
  else
    insE (IxCC.X86.Instr.mov .w64 d (.reg s))
private def mov32R (d s : GPR) : AsmItem :=
  if s == .rbx || s == .r11 then
    opE { mn := .mov, w := .w32, form := .RM } [.reg d, .reg s]
  else
    insE (IxCC.X86.Instr.mov .w32 d (.reg s))
private def ld64 (d : GPR) (a : MemAddr) : AsmItem := insE (IxCC.X86.Instr.load .w64 d a)
private def ld32 (d : GPR) (a : MemAddr) : AsmItem := insE (IxCC.X86.Instr.load .w32 d a)
private def ld8 (d : GPR) (a : MemAddr) : AsmItem := insE (IxCC.X86.Instr.load .w8 d a)
private def st64 (a : MemAddr) (s : GPR) : AsmItem := insE (IxCC.X86.Instr.store .w64 a s)
private def st32 (a : MemAddr) (s : GPR) : AsmItem := insE (IxCC.X86.Instr.store .w32 a s)
private def st8 (a : MemAddr) (s : GPR) : AsmItem := insE (IxCC.X86.Instr.store .w8 a s)
private def lea64 (d : GPR) (a : MemAddr) : AsmItem := insE (IxCC.X86.Instr.lea d a)
private def add64R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .add .w64 d (.reg s))
private def sub64R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .sub .w64 d (.reg s))
private def and64R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .and .w64 d (.reg s))
private def or64R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .or .w64 d (.reg s))
private def xor64R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .xor .w64 d (.reg s))
private def xor32R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .xor .w32 d (.reg s))
private def add64I (d : GPR) (v : Int) : AsmItem := insE (IxCC.X86.Instr.alu .add .w64 d (.imm (Int32.ofInt v).toUInt32))
private def sub64I (d : GPR) (v : Int) : AsmItem := insE (IxCC.X86.Instr.alu .sub .w64 d (.imm (Int32.ofInt v).toUInt32))
private def and64I (d : GPR) (v : Int) : AsmItem := insE (IxCC.X86.Instr.alu .and .w64 d (.imm (Int32.ofInt v).toUInt32))
private def xor64I (d : GPR) (v : Int) : AsmItem := insE (IxCC.X86.Instr.alu .xor .w64 d (.imm (Int32.ofInt v).toUInt32))
private def imul64R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.imul .w64 d s)
private def imul64I (d s : GPR) (v : Nat) : AsmItem := insE (IxCC.X86.Instr.imulImm .w64 d s (UInt32.ofNat v))
private def mul64R (s : GPR) : AsmItem := opE (Op.mulM .w64) [.reg s]
private def shl64I (d : GPR) (n : Nat) : AsmItem := opE { mn := .shl, w := .w64, form := .MI } [.reg d, .imm (UInt64.ofNat n)]
private def shr64I (d : GPR) (n : Nat) : AsmItem := opE { mn := .shr, w := .w64, form := .MI } [.reg d, .imm (UInt64.ofNat n)]
private def shl64CL (d : GPR) : AsmItem := opE { mn := .shl, w := .w64, form := .MC } [.reg d]
private def shr64CL (d : GPR) : AsmItem := opE { mn := .shr, w := .w64, form := .MC } [.reg d]
private def cmp64R (l r : GPR) : AsmItem := opE { mn := .cmp, w := .w64, form := .MR } [.reg l, .reg r]
private def cmp32R (l r : GPR) : AsmItem := opE { mn := .cmp, w := .w32, form := .MR } [.reg l, .reg r]
private def cmp64I (l : GPR) (v : Int) : AsmItem := insE (IxCC.X86.Instr.ofRow (aluImmRow .cmp .w64 (.reg l) (Int64.ofInt v).toUInt64))
private def test64R (l r : GPR) : AsmItem := opE { mn := .test, w := .w64, form := .MR } [.reg l, .reg r]
private def pushR (r : GPR) : AsmItem := insE (IxCC.X86.Instr.push r)
private def popR (r : GPR) : AsmItem := insE (IxCC.X86.Instr.pop r)
private def retI : AsmItem := opE Op.retZO []
private def syscallI : AsmItem := .raw [0x0F, 0x05]

-- Condition codes
private def ccB  : UInt8 := 0x02
private def ccAE : UInt8 := 0x03
private def ccE  : UInt8 := 0x04
private def ccNE : UInt8 := 0x05
private def ccBE : UInt8 := 0x06
private def ccA  : UInt8 := 0x07

/-! ## Section 4: Per-Thread Heap & Shared Prover Arena Offsets -/

-- Thread-private heap offsets (base in `rbp`, 128 KiB per thread, strictly disjoint across threads)
private def regB2V            : Nat := 0x0000  -- 1024 B (16 × 64 B)
private def regB2M            : Nat := 0x0400  -- 1024 B (16 × 64 B)
private def regB2H            : Nat := 0x0800  -- 512 B  (8 × 64 B)
private def regB2Blk          : Nat := 0x0A00  -- 128 B
private def regB2Msg          : Nat := 0x0B00  -- 1024 B
private def regTmp0           : Nat := 0x0F00  -- 256 B
private def regTmp1           : Nat := 0x1000  -- 256 B
private def regNThreads       : Nat := 0x1100
private def regTid            : Nat := 0x1108
private def regZkFlag         : Nat := 0x1110
private def regBarrierGen     : Nat := 0x1118
private def regLogDeg         : Nat := 0x1120
private def regLogH           : Nat := 0x1128
private def regDomN           : Nat := 0x1130
private def regNumRounds      : Nat := 0x1138
private def regLeafInitPtr    : Nat := 0x1140
private def regCompInitPtr    : Nat := 0x1148
private def regAbsInitPtr     : Nat := 0x1150
private def regSqzInitPtr     : Nat := 0x1158
private def regLeafBuf8       : Nat := 0x1200  -- 2048 B (8 × 256 B)
private def regPowTail8       : Nat := 0x1A00  -- 2048 B (8 × 256 B)
private def regFinalCol       : Nat := 0x2200  -- 256 B

-- Shared prover arena offsets (base in `r14 = proverSharedArenaBase = 0x0180_0000_0000`, 2 MiB)
private def arSeed64          : Nat := 0x00000 -- 64 B
private def arCsprngH1        : Nat := 0x00040 -- 64 B
private def arCsprngStream    : Nat := 0x00080 -- 8 B
private def arCsprngCounter   : Nat := 0x00088 -- 8 B
private def arCsprngPos       : Nat := 0x00090 -- 8 B
private def arCsprngBuf       : Nat := 0x000C0 -- 64 B
private def arChalState       : Nat := 0x00100 -- 64 B
private def arChalRound       : Nat := 0x00140 -- 8 B
private def arChalPendLen     : Nat := 0x00148 -- 8 B
private def arChalSqzCtr      : Nat := 0x00150 -- 8 B
private def arChalOutPos      : Nat := 0x00158 -- 8 B
private def arChalOutWords    : Nat := 0x00180 -- 64 B
private def arChalPending     : Nat := 0x00200 -- 1024 B
private def arPolyCoeffs      : Nat := 0x00600 -- 1024 B (4 × 32 × 8 B)
private def arClaimedVals     : Nat := 0x00A00 -- 320 B (2 × 4 × 40 B)
private def arColWeights      : Nat := 0x00B80 -- 160 B (4 × 40 B)
private def arOpenWeights     : Nat := 0x00C40 -- 80 B (2 × 40 B)
private def arClaimedDot      : Nat := 0x00CC0 -- 80 B (2 × 40 B)
private def arRoundBetas      : Nat := 0x00D40 -- 160 B (4 × 40 B)
private def arRoundRoots      : Nat := 0x00E00 -- 256 B (4 × 64 B)
private def arFinalPoly       : Nat := 0x00F00 -- 80 B (2 × 40 B)
private def arQueryPowWit     : Nat := 0x00F80 -- 8 B
private def arQueryIndices    : Nat := 0x00FC0 -- 128 B (16 × 8 B)
private def arFrontierA       : Nat := 0x01040 -- 128 B (16 × 8 B)
private def arFrontierB       : Nat := 0x010C0 -- 128 B (16 × 8 B)
private def arCurSaltH1       : Nat := 0x01140 -- 64 B
private def arCurBeta         : Nat := 0x01180 -- 40 B
private def arColLde          : Nat := 0x02000 -- 8192 B (4 × 256 × 8 B)
private def arBaseMat         : Nat := 0x04000 -- 8192 B (256 × 32 B)
private def arInputSalts      : Nat := 0x06000 -- 16384 B (256 × 64 B)
private def arInputTree       : Nat := 0x0A000 -- 32768 B (512 × 64 B)
private def arFriCur          : Nat := 0x12000 -- 10240 B (256 × 40 B)
private def arFriNext         : Nat := 0x15000 -- 10240 B (256 × 40 B)
private def arRoundEvals      : Nat := 0x18000 -- 4 × 0x2800 (40960 B)
private def arRoundEvalsStride : Nat := 0x2800
private def arRoundSalts      : Nat := 0x22000 -- 4 × 0x2000 (32768 B)
private def arRoundSaltsStride : Nat := 0x2000
private def arRoundTrees      : Nat := 0x2A000 -- 4 × 0x4000 (65536 B)
private def arRoundTreesStride : Nat := 0x4000
private def arOutBuf          : Nat := 0x40000 -- raw binary stdout staging buffer

/-! ## Section 5: Complete Multi-Threaded x86-64 `cryptix-fri-prover` Machine Code

Global callee-saved invariants maintained throughout `cx_worker` and all subroutines:
- `rbp` = per-thread heap base (`rdi` from `ProverShell`)
- `r14` = `proverSharedArenaBase` (`0x0180_0000_0000`)
- `r15` = `rodataBase` (`0x0800_0000`)
-/

-- 5.1 Utility: memcpy(rdi = dst, rsi = src, rdx = lenBytes)
private def fnMemcpy : List AsmItem :=
  [ .label "fn_memcpy",
    xor32R .rcx .rcx,
    .label "fn_mc_loop",
    cmp64R .rcx .rdx,
    .jcc ccAE "fn_mc_done",
    ld8 .rax (mkAddr .rsi 0 (some .rcx) .one),
    st8 (mkAddr .rdi 0 (some .rcx) .one) .rax,
    add64I .rcx 1,
    .jmp "fn_mc_loop",
    .label "fn_mc_done",
    retI ]

-- 5.2 Utility: memzero(rdi = dst, rsi = lenBytes)
private def fnMemzero : List AsmItem :=
  [ .label "fn_memzero",
    xor32R .rcx .rcx,
    xor32R .rax .rax,
    .label "fn_mz_loop",
    cmp64R .rcx .rsi,
    .jcc ccAE "fn_mz_done",
    st8 (mkAddr .rdi 0 (some .rcx) .one) .rax,
    add64I .rcx 1,
    .jmp "fn_mz_loop",
    .label "fn_mz_done",
    retI ]

-- 5.3 Utility: reverseBitsLen(rdi = n, rsi = bits) -> rax
private def fnReverseBits : List AsmItem :=
  [ .label "fn_reverseBits",
    xor32R .rax .rax,
    mov64R .rcx .rsi,
    .label "fn_rb_loop",
    test64R .rcx .rcx,
    .jcc ccE "fn_rb_done",
    shl64I .rax 1,
    mov64R .rdx .rdi,
    and64I .rdx 1,
    or64R .rax .rdx,
    shr64I .rdi 1,
    sub64I .rcx 1,
    .jmp "fn_rb_loop",
    .label "fn_rb_done",
    retI ]

-- 5.4 Goldilocks scalar field arithmetic (`p = 0xFFFFFFFF00000001`, canonical `< p`)
private def fnGlAdd : List AsmItem :=
  [ .label "fn_glAdd",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)), -- p
    sub64R .rdx .rsi,                            -- nb = p - b
    cmp64R .rdi .rdx,
    .jcc ccAE "fn_glAdd_sub",
    mov64R .rax .rdi,
    add64R .rax .rsi,
    retI,
    .label "fn_glAdd_sub",
    mov64R .rax .rdi,
    sub64R .rax .rdx,
    retI ]

private def fnGlSub : List AsmItem :=
  [ .label "fn_glSub",
    mov64R .rax .rdi,
    cmp64R .rdi .rsi,
    .jcc ccAE "fn_glSub_ge",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)),
    sub64R .rdx .rsi,
    add64R .rax .rdx,
    retI,
    .label "fn_glSub_ge",
    sub64R .rax .rsi,
    retI ]

private def fnGlMul : List AsmItem :=
  [ .label "fn_glMul",
    mov64R .rax .rdi,
    mul64R .rsi,                                 -- rdx:rax = a * b
    mov64R .rcx .rdx,
    shr64I .rcx 32,                              -- hh = hi >> 32
    mov32R .r8 .rdx,                             -- hl = hi & 0xFFFFFFFF (zero-extended)
    mov32I .r9 0xFFFFFFFF,                       -- EPS
    sub64R .rax .rcx,                            -- t0 = lo - hh
    .jcc ccAE "fn_glMul_nb",
    sub64R .rax .r9,                             -- if lo < hh: t0 -= EPS
    .label "fn_glMul_nb",
    imul64R .r8 .r9,                             -- t1 = hl * EPS
    add64R .rax .r8,                             -- t2 = t0 + t1
    .jcc ccAE "fn_glMul_nc",
    add64R .rax .r9,                             -- if carry: t2 += EPS
    .label "fn_glMul_nc",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)), -- p
    cmp64R .rax .rdx,
    .jcc ccB "fn_glMul_done",
    sub64R .rax .rdx,
    .label "fn_glMul_done",
    retI ]

-- fn_glSqPow(rdi = x, rsi = k) -> rax = x^(2^k) mod p
private def fnGlSqPow : List AsmItem :=
  [ .label "fn_glSqPow",
    pushR .rbx,
    pushR .r12,
    mov64R .rbx .rdi,
    mov64R .r12 .rsi,
    .label "fn_glSq_loop",
    test64R .r12 .r12,
    .jcc ccE "fn_glSq_done",
    mov64R .rdi .rbx,
    mov64R .rsi .rbx,
    .call "fn_glMul",
    mov64R .rbx .rax,
    sub64I .r12 1,
    .jmp "fn_glSq_loop",
    .label "fn_glSq_done",
    mov64R .rax .rbx,
    popR .r12,
    popR .rbx,
    retI ]

-- fn_glInv(rdi = a) -> rax = a^(p-2) mod p (exact 73-mul Goldilocks addition chain)
private def fnGlInv : List AsmItem :=
  [ .label "fn_glInv",
    pushR .rbx,
    pushR .r12,
    pushR .r13,
    mov64R .rbx .rdi,               -- rbx = t1 = a
    -- t2 = a^2 * a
    mov64R .rdi .rbx, mov64R .rsi .rbx, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rbx, .call "fn_glMul",
    -- t3 = t2^2 * a
    mov64R .rdi .rax, mov64R .rsi .rax, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rbx, .call "fn_glMul",
    mov64R .r12 .rax,               -- r12 = t3
    -- t6 = t3^(2^3) * t3
    mov64R .rdi .r12, mov64I .rsi 3, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r12, .call "fn_glMul",
    mov64R .r13 .rax,               -- r13 = t6
    -- t12 = t6^(2^6) * t6
    mov64R .rdi .r13, mov64I .rsi 6, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r13, .call "fn_glMul",
    mov64R .r12 .rax,               -- r12 = t12
    -- t24 = t12^(2^12) * t12
    mov64R .rdi .r12, mov64I .rsi 12, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r12, .call "fn_glMul",
    -- t30 = t24^(2^6) * t6
    mov64R .rdi .rax, mov64I .rsi 6, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r13, .call "fn_glMul",
    -- t31 = t30^2 * a
    mov64R .rdi .rax, mov64R .rsi .rax, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rbx, .call "fn_glMul",
    mov64R .r12 .rax,               -- r12 = t31
    -- t32 = t31^2 * a
    mov64R .rdi .r12, mov64R .rsi .r12, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rbx, .call "fn_glMul",
    mov64R .r13 .rax,               -- r13 = t32
    -- res = t31^(2^33) * t32
    mov64R .rdi .r12, mov64I .rsi 33, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r13, .call "fn_glMul",
    popR .r13,
    popR .r12,
    popR .rbx,
    retI ]

-- 5.5 Fp5 arithmetic (`X^5 - 3`, 5 × u64 = 40 B per element; aliasing-safe!)
private def fnExt5Add : List AsmItem :=
  [ .label "fn_ext5Add",
    pushR .rbx, pushR .r12, pushR .r13, pushR .rdi,
    mov64R .rbx .rsi, mov64R .r12 .rdx, xor32R .r13 .r13,
    .label "fn_e5a_loop",
    cmp64I .r13 5, .jcc ccAE "fn_e5a_done",
    ld64 .rdi (mkAddr .rbx 0 (some .r13) .eight),
    ld64 .rsi (mkAddr .r12 0 (some .r13) .eight),
    .call "fn_glAdd",
    ld64 .rcx (mkAddr .rsp 0),
    st64 (mkAddr .rcx 0 (some .r13) .eight) .rax,
    add64I .r13 1,
    .jmp "fn_e5a_loop",
    .label "fn_e5a_done",
    popR .rdi, popR .r13, popR .r12, popR .rbx, retI ]

private def fnExt5Sub : List AsmItem :=
  [ .label "fn_ext5Sub",
    pushR .rbx, pushR .r12, pushR .r13, pushR .rdi,
    mov64R .rbx .rsi, mov64R .r12 .rdx, xor32R .r13 .r13,
    .label "fn_e5s_loop",
    cmp64I .r13 5, .jcc ccAE "fn_e5s_done",
    ld64 .rdi (mkAddr .rbx 0 (some .r13) .eight),
    ld64 .rsi (mkAddr .r12 0 (some .r13) .eight),
    .call "fn_glSub",
    ld64 .rcx (mkAddr .rsp 0),
    st64 (mkAddr .rcx 0 (some .r13) .eight) .rax,
    add64I .r13 1,
    .jmp "fn_e5s_loop",
    .label "fn_e5s_done",
    popR .rdi, popR .r13, popR .r12, popR .rbx, retI ]

-- fn_ext5ScaleBase(rdi = outPtr, rsi = aPtr, rdx = s_u64)
private def fnExt5ScaleBase : List AsmItem :=
  [ .label "fn_ext5ScaleBase",
    pushR .rbx, pushR .r12, pushR .r13, pushR .rdi,
    mov64R .rbx .rsi, mov64R .r12 .rdx, xor32R .r13 .r13,
    .label "fn_e5sb_loop",
    cmp64I .r13 5, .jcc ccAE "fn_e5sb_done",
    ld64 .rdi (mkAddr .rbx 0 (some .r13) .eight),
    mov64R .rsi .r12,
    .call "fn_glMul",
    ld64 .rcx (mkAddr .rsp 0),
    st64 (mkAddr .rcx 0 (some .r13) .eight) .rax,
    add64I .r13 1,
    .jmp "fn_e5sb_loop",
    .label "fn_e5sb_done",
    popR .rdi, popR .r13, popR .r12, popR .rbx, retI ]

-- fn_ext5Mul(rdi = outPtr, rsi = aPtr, rdx = bPtr) — aliasing-safe using 48 B local stack tmp
private def fnExt5Mul : List AsmItem :=
  -- stack: [rsp+0..40) = tmp[0..4], [rsp+40] = outPtr, [rsp+48] = aPtr, [rsp+56] = bPtr
  [ .label "fn_ext5Mul",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 64,
    st64 (mkAddr .rsp 40) .rdi,
    st64 (mkAddr .rsp 48) .rsi,
    st64 (mkAddr .rsp 56) .rdx,
    xor32R .rax .rax,
    st64 (mkAddr .rsp 0) .rax, st64 (mkAddr .rsp 8) .rax,
    st64 (mkAddr .rsp 16) .rax, st64 (mkAddr .rsp 24) .rax,
    st64 (mkAddr .rsp 32) .rax,
    xor32R .rbx .rbx,               -- i = 0..4
    .label "fn_e5m_i",
    cmp64I .rbx 5, .jcc ccAE "fn_e5m_copy",
    xor32R .r12 .r12,               -- j = 0..4
    .label "fn_e5m_j",
    cmp64I .r12 5, .jcc ccAE "fn_e5m_inext",
    ld64 .rax (mkAddr .rsp 48),
    ld64 .rdi (mkAddr .rax 0 (some .rbx) .eight),
    ld64 .rcx (mkAddr .rsp 56),
    ld64 .rsi (mkAddr .rcx 0 (some .r12) .eight),
    .call "fn_glMul",               -- rax = a[i] * b[j]
    mov64R .r13 .rbx,
    add64R .r13 .r12,               -- k = i + j
    cmp64I .r13 5,
    .jcc ccB "fn_e5m_add",
    sub64I .r13 5,                  -- k -= 5, scale prod by 3 (X^5 = 3)
    mov64R .rdi .rax,
    mov64I .rsi 3,
    .call "fn_glMul",
    .label "fn_e5m_add",
    ld64 .rdi (mkAddr .rsp 0 (some .r13) .eight),
    mov64R .rsi .rax,
    .call "fn_glAdd",
    st64 (mkAddr .rsp 0 (some .r13) .eight) .rax,
    add64I .r12 1,
    .jmp "fn_e5m_j",
    .label "fn_e5m_inext",
    add64I .rbx 1,
    .jmp "fn_e5m_i",
    .label "fn_e5m_copy",
    ld64 .rcx (mkAddr .rsp 40),
    ld64 .rax (mkAddr .rsp 0),  st64 (mkAddr .rcx 0)  .rax,
    ld64 .rax (mkAddr .rsp 8),  st64 (mkAddr .rcx 8)  .rax,
    ld64 .rax (mkAddr .rsp 16), st64 (mkAddr .rcx 16) .rax,
    ld64 .rax (mkAddr .rsp 24), st64 (mkAddr .rcx 24) .rax,
    ld64 .rax (mkAddr .rsp 32), st64 (mkAddr .rcx 32) .rax,
    add64I .rsp 64,
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_ext5Frob(rdi = outPtr, rsi = aPtr, rdx = k in {1..4})
private def fnExt5Frob : List AsmItem :=
  [ .label "fn_ext5Frob",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 24,
    st64 (mkAddr .rsp 0) .rdi,      -- outPtr
    st64 (mkAddr .rsp 8) .rsi,      -- aPtr
    st64 (mkAddr .rsp 16) .rdx,     -- k
    ld64 .rax (mkAddr .rsi 0),
    st64 (mkAddr .rdi 0) .rax,      -- out[0] = a[0]
    mov64I .rbx 1,                  -- i = 1..4
    mov64R .r12 .rdx,               -- zIdx = (i * k) % 5
    .label "fn_e5f_loop",
    cmp64I .rbx 5, .jcc ccAE "fn_e5f_done",
    ld64 .rax (mkAddr .rsp 8),
    ld64 .rdi (mkAddr .rax 0 (some .rbx) .eight),
    ld64 .rsi (mkAddr .r15 roZetasOff (some .r12) .eight),
    .call "fn_glMul",
    ld64 .rcx (mkAddr .rsp 0),
    st64 (mkAddr .rcx 0 (some .rbx) .eight) .rax,
    ld64 .rdx (mkAddr .rsp 16),
    add64R .r12 .rdx,
    cmp64I .r12 5,
    .jcc ccB "fn_e5f_nmod",
    sub64I .r12 5,
    .label "fn_e5f_nmod",
    add64I .rbx 1,
    .jmp "fn_e5f_loop",
    .label "fn_e5f_done",
    add64I .rsp 24,
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_ext5Inv(rdi = outPtr, rsi = aPtr) — Galois adjugate + base norm inverse, aliasing-safe!
private def fnExt5Inv : List AsmItem :=
  -- stack locals (224 B):
  --   [rsp+0..40)   = f1 / p12 / adj
  --   [rsp+40..80)  = f2 / p34 / prod
  --   [rsp+80..120) = f3
  --   [rsp+120..160)= f4
  --   [rsp+160..200)= aCopy
  --   [rsp+200]     = outPtr
  [ .label "fn_ext5Inv",
    sub64I .rsp 216,
    st64 (mkAddr .rsp 200) .rdi,
    lea64 .rdi (mkAddr .rsp 160),
    mov64I .rdx 40,
    .call "fn_memcpy",
    lea64 .rdi (mkAddr .rsp 0),   lea64 .rsi (mkAddr .rsp 160), mov64I .rdx 1, .call "fn_ext5Frob",
    lea64 .rdi (mkAddr .rsp 40),  lea64 .rsi (mkAddr .rsp 160), mov64I .rdx 2, .call "fn_ext5Frob",
    lea64 .rdi (mkAddr .rsp 80),  lea64 .rsi (mkAddr .rsp 160), mov64I .rdx 3, .call "fn_ext5Frob",
    lea64 .rdi (mkAddr .rsp 120), lea64 .rsi (mkAddr .rsp 160), mov64I .rdx 4, .call "fn_ext5Frob",
    lea64 .rdi (mkAddr .rsp 0),   lea64 .rsi (mkAddr .rsp 0),   lea64 .rdx (mkAddr .rsp 40),  .call "fn_ext5Mul", -- p12
    lea64 .rdi (mkAddr .rsp 40),  lea64 .rsi (mkAddr .rsp 80),  lea64 .rdx (mkAddr .rsp 120), .call "fn_ext5Mul", -- p34
    lea64 .rdi (mkAddr .rsp 0),   lea64 .rsi (mkAddr .rsp 0),   lea64 .rdx (mkAddr .rsp 40),  .call "fn_ext5Mul", -- adj
    lea64 .rdi (mkAddr .rsp 40),  lea64 .rsi (mkAddr .rsp 160), lea64 .rdx (mkAddr .rsp 0),   .call "fn_ext5Mul", -- prod = a * adj
    ld64 .rdi (mkAddr .rsp 40),     -- norm = prod.c0
    test64R .rdi .rdi,
    .jcc ccNE "fn_e5i_nz",
    ld64 .rdi (mkAddr .rsp 200),
    mov64I .rsi 40,
    .call "fn_memzero",
    add64I .rsp 216,
    retI,
    .label "fn_e5i_nz",
    .call "fn_glInv",               -- rax = norm^-1
    ld64 .rdi (mkAddr .rsp 200),
    lea64 .rsi (mkAddr .rsp 0),
    mov64R .rdx .rax,
    .call "fn_ext5ScaleBase",
    add64I .rsp 216,
    retI ]

-- 5.6 BLAKE2b-512 helpers (100% routed through verified `blake2b512_compress_8way_zmm`!)

-- Helper: fill v_init[8..15] for ALL 8 lanes in `rbp + regB2V` with IV + (tLo=rdi, isLast=rsi)
private def fnB2FillVHiAll8 : List AsmItem :=
  [ .label "fn_b2FillVHiAll8",
    xor32R .rcx .rcx,               -- w = 0..7 -> row = w + 8
    .label "fn_b2fv_w",
    cmp64I .rcx 8, .jcc ccAE "fn_b2fv_done",
    ld64 .rax (mkAddr .r15 roB2IvOff (some .rcx) .eight),
    cmp64I .rcx 4,
    .jcc ccNE "fn_b2fv_c6",
    xor64R .rax .rdi,               -- IV[4] ^ tLo
    .jmp "fn_b2fv_st",
    .label "fn_b2fv_c6",
    cmp64I .rcx 6,
    .jcc ccNE "fn_b2fv_st",
    test64R .rsi .rsi,
    .jcc ccE "fn_b2fv_st",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 16)), -- allOnes
    xor64R .rax .rdx,               -- IV[6] ^ ~0
    .label "fn_b2fv_st",
    mov64R .r8 .rcx,
    add64I .r8 8,
    shl64I .r8 6,                   -- (w + 8) * 64
    lea64 .r9 (mkAddr .rbp regB2V (some .r8) .one),
    xor32R .r10 .r10,
    .label "fn_b2fv_lane",
    cmp64I .r10 8, .jcc ccAE "fn_b2fv_wnext",
    st64 (mkAddr .r9 0 (some .r10) .eight) .rax,
    add64I .r10 1,
    .jmp "fn_b2fv_lane",
    .label "fn_b2fv_wnext",
    add64I .rcx 1,
    .jmp "fn_b2fv_w",
    .label "fn_b2fv_done",
    retI ]

-- Helper: broadcast one 64 B Digest64 at `rdi` into `rbp + regB2V` rows 0..7 across all 8 lanes
private def fnB2SplatHAll8 : List AsmItem :=
  [ .label "fn_b2SplatHAll8",
    xor32R .rcx .rcx,
    .label "fn_b2sh_w",
    cmp64I .rcx 8, .jcc ccAE "fn_b2sh_done",
    ld64 .rax (mkAddr .rdi 0 (some .rcx) .eight),
    mov64R .r8 .rcx,
    shl64I .r8 6,
    lea64 .r9 (mkAddr .rbp regB2V (some .r8) .one),
    xor32R .r10 .r10,
    .label "fn_b2sh_l",
    cmp64I .r10 8, .jcc ccAE "fn_b2sh_wn",
    st64 (mkAddr .r9 0 (some .r10) .eight) .rax,
    add64I .r10 1,
    .jmp "fn_b2sh_l",
    .label "fn_b2sh_wn",
    add64I .rcx 1,
    .jmp "fn_b2sh_w",
    .label "fn_b2sh_done",
    retI ]

-- fn_b2bCompress1(rdi = h_in_ptr, rsi = blk128_ptr, rdx = tLo, rcx = isLast, r8 = h_out_ptr)
private def fnB2bCompress1 : List AsmItem :=
  [ .label "fn_b2bCompress1",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rsi,               -- blk128_ptr
    mov64R .r12 .r8,                -- h_out_ptr
    pushR .rdx, pushR .rcx,
    .call "fn_b2SplatHAll8",        -- v_init[0..7] from rdi
    popR .rsi,                      -- isLast
    popR .rdi,                      -- tLo
    .call "fn_b2FillVHiAll8",
    -- Pack lane 0 of m[0..15] from rbx
    xor32R .rcx .rcx,
    .label "fn_b2c1_m",
    cmp64I .rcx 16, .jcc ccAE "fn_b2c1_call",
    ld64 .rax (mkAddr .rbx 0 (some .rcx) .eight),
    mov64R .r8 .rcx,
    shl64I .r8 6,
    st64 (mkAddr .rbp regB2M (some .r8) .one) .rax,
    add64I .rcx 1,
    .jmp "fn_b2c1_m",
    .label "fn_b2c1_call",
    lea64 .rdi (mkAddr .rbp regB2V),
    lea64 .rsi (mkAddr .rbp regB2M),
    lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    -- Unpack lane 0 of h_out[0..7] into r12
    xor32R .rcx .rcx,
    .label "fn_b2c1_out",
    cmp64I .rcx 8, .jcc ccAE "fn_b2c1_done",
    mov64R .r8 .rcx,
    shl64I .r8 6,
    ld64 .rax (mkAddr .rbp regB2H (some .r8) .one),
    st64 (mkAddr .r12 0 (some .rcx) .eight) .rax,
    add64I .rcx 1,
    .jmp "fn_b2c1_out",
    .label "fn_b2c1_done",
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_b2bHashBytes(rdi = initH_ptr, rsi = msg_ptr, rdx = msg_len, rcx = out64_ptr)
private def fnB2bHashBytes : List AsmItem :=
  -- stack: [rsp+0]=msgPtr, [rsp+8]=msgLen, [rsp+16]=outPtr, [rsp+24]=tLo, [rsp+32]=pos
  [ .label "fn_b2bHashBytes",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 48,
    st64 (mkAddr .rsp 0)  .rsi,
    st64 (mkAddr .rsp 8)  .rdx,
    st64 (mkAddr .rsp 16) .rcx,
    -- Copy initH -> outPtr (working chaining state)
    mov64R .rsi .rdi,
    mov64R .rdi .rcx,
    mov64I .rdx 64,
    .call "fn_memcpy",
    ld64 .rax (mkAddr .rsp 8),      -- msgLen
    test64R .rax .rax,
    .jcc ccNE "fn_b2hb_nz",
    -- Empty message: zero block, tLo=0, isLast=1
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    ld64 .rdi (mkAddr .rsp 16), lea64 .rsi (mkAddr .rbp regB2Blk),
    xor32R .rdx .rdx, mov64I .rcx 1, ld64 .r8 (mkAddr .rsp 16),
    .call "fn_b2bCompress1",
    .jmp "fn_b2hb_done",
    .label "fn_b2hb_nz",
    xor32R .rbx .rbx,               -- pos = 0
    .label "fn_b2hb_loop",
    ld64 .r12 (mkAddr .rsp 8),      -- msgLen
    mov64R .r13 .r12,
    sub64R .r13 .rbx,               -- rem = msgLen - pos
    cmp64I .r13 128,
    .jcc ccBE "fn_b2hb_last",
    -- Non-final full 128 B block
    lea64 .rdi (mkAddr .rbp regB2Blk),
    ld64 .rsi (mkAddr .rsp 0),
    add64R .rsi .rbx,
    mov64I .rdx 128,
    .call "fn_memcpy",
    add64I .rbx 128,
    ld64 .rdi (mkAddr .rsp 16), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64R .rdx .rbx, xor32R .rcx .rcx, ld64 .r8 (mkAddr .rsp 16),
    .call "fn_b2bCompress1",
    .jmp "fn_b2hb_loop",
    .label "fn_b2hb_last",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    lea64 .rdi (mkAddr .rbp regB2Blk),
    ld64 .rsi (mkAddr .rsp 0),
    add64R .rsi .rbx,
    mov64R .rdx .r13,               -- finalLen in 1..128
    .call "fn_memcpy",
    ld64 .rdi (mkAddr .rsp 16), lea64 .rsi (mkAddr .rbp regB2Blk),
    ld64 .rdx (mkAddr .rsp 8),      -- total msgLen
    mov64I .rcx 1, ld64 .r8 (mkAddr .rsp 16),
    .call "fn_b2bCompress1",
    .label "fn_b2hb_done",
    add64I .rsp 48,
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_b2bCompressPairs8Way(rdi = initH_ptr, rsi = src16Digests_ptr, rdx = dst8Digests_ptr, rcx = outCount <= 8)
-- Compresses 8 sibling pairs `(src[2*l], src[2*l+1])` simultaneously in ONE AVX-512 call!
private def fnB2bCompressPairs8Way : List AsmItem :=
  [ .label "fn_b2bCompressPairs8Way",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rsi,               -- src
    mov64R .r12 .rdx,               -- dst
    mov64R .r13 .rcx,               -- outCount (1..8)
    .call "fn_b2SplatHAll8",
    mov64I .rdi 128, mov64I .rsi 1, .call "fn_b2FillVHiAll8",
    -- Transpose 8 pairs (each 128 B = 16 qwords) into rbp + regB2M
    xor32R .rcx .rcx,               -- lane = 0..7
    .label "fn_b2p8_l",
    cmp64I .rcx 8, .jcc ccAE "fn_b2p8_call",
    mov64R .rdi .rcx,
    cmp64R .rdi .r13,
    .jcc ccB "fn_b2p8_inb",
    xor32R .rdi .rdi,               -- clamp padding lanes to pair 0
    .label "fn_b2p8_inb",
    shl64I .rdi 7,                  -- pairIdx * 128
    add64R .rdi .rbx,               -- &src[2*pairIdx]
    xor32R .r8 .r8,                 -- w = 0..15
    .label "fn_b2p8_w",
    cmp64I .r8 16, .jcc ccAE "fn_b2p8_ln",
    ld64 .rax (mkAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8,
    shl64I .r9 6,                   -- w * 64
    lea64 .r10 (mkAddr .rbp regB2M (some .r9) .one),
    st64 (mkAddr .r10 0 (some .rcx) .eight) .rax,
    add64I .r8 1,
    .jmp "fn_b2p8_w",
    .label "fn_b2p8_ln",
    add64I .rcx 1,
    .jmp "fn_b2p8_l",
    .label "fn_b2p8_call",
    lea64 .rdi (mkAddr .rbp regB2V),
    lea64 .rsi (mkAddr .rbp regB2M),
    lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    -- Unpack outCount lanes into dst
    xor32R .rcx .rcx,
    .label "fn_b2p8_ul",
    cmp64R .rcx .r13, .jcc ccAE "fn_b2p8_done",
    mov64R .rdi .rcx,
    shl64I .rdi 6,
    add64R .rdi .r12,
    xor32R .r8 .r8,
    .label "fn_b2p8_uw",
    cmp64I .r8 8, .jcc ccAE "fn_b2p8_uln",
    mov64R .r9 .r8,
    shl64I .r9 6,
    lea64 .r10 (mkAddr .rbp regB2H (some .r9) .one),
    ld64 .rax (mkAddr .r10 0 (some .rcx) .eight),
    st64 (mkAddr .rdi 0 (some .r8) .eight) .rax,
    add64I .r8 1,
    .jmp "fn_b2p8_uw",
    .label "fn_b2p8_uln",
    add64I .rcx 1,
    .jmp "fn_b2p8_ul",
    .label "fn_b2p8_done",
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_deriveLeafSalts8Way(rdi = saltH1_ptr, rsi = height_u64, rdx = startRow_u64, rcx = dst8Salts_ptr)
-- Derives 8 × 64 B `v7-zk` leaf salts in ONE 8-way AVX-512 `blake2b512_compress_8way_zmm` call!
private def fnDeriveLeafSalts8Way : List AsmItem :=
  [ .label "fn_deriveLeafSalts8Way",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rsi,               -- height
    mov64R .r12 .rdx,               -- startRow
    mov64R .r13 .rcx,               -- dst8Salts_ptr
    .call "fn_b2SplatHAll8",        -- v_init[0..7] = saltH1 (after 128 B key block)
    mov64I .rdi 144, mov64I .rsi 1, .call "fn_b2FillVHiAll8", -- tLo = 128 + 16 = 144, isLast = 1
    lea64 .rdi (mkAddr .rbp regB2M), mov64I .rsi 1024, .call "fn_memzero",
    xor32R .rcx .rcx,
    .label "fn_dls_l",
    cmp64I .rcx 8, .jcc ccAE "fn_dls_call",
    st64 (mkAddr .rbp regB2M (some .rcx) .eight) .rbx,       -- m[0][l] = height
    mov64R .rax .r12,
    add64R .rax .rcx,
    st64 (mkAddr .rbp (regB2M + 64) (some .rcx) .eight) .rax, -- m[1][l] = startRow + l
    add64I .rcx 1,
    .jmp "fn_dls_l",
    .label "fn_dls_call",
    lea64 .rdi (mkAddr .rbp regB2V),
    lea64 .rsi (mkAddr .rbp regB2M),
    lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    xor32R .rcx .rcx,
    .label "fn_dls_ul",
    cmp64I .rcx 8, .jcc ccAE "fn_dls_done",
    mov64R .rdi .rcx, shl64I .rdi 6, add64R .rdi .r13,
    xor32R .r8 .r8,
    .label "fn_dls_uw",
    cmp64I .r8 8, .jcc ccAE "fn_dls_uln",
    mov64R .r9 .r8, shl64I .r9 6,
    lea64 .r10 (mkAddr .rbp regB2H (some .r9) .one),
    ld64 .rax (mkAddr .r10 0 (some .rcx) .eight),
    st64 (mkAddr .rdi 0 (some .r8) .eight) .rax,
    add64I .r8 1,
    .jmp "fn_dls_uw",
    .label "fn_dls_uln",
    add64I .rcx 1,
    .jmp "fn_dls_ul",
    .label "fn_dls_done",
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_b2bHashFixedLen8Way(rdi = initH_ptr, rsi = rowsBase_ptr, rdx = rowByteLen,
--                        rcx = saltsPtr_or_0, r8 = dst8Digests_ptr)
-- Hashes 8 consecutive fixed-length leaf rows (32/80 B, optionally + 64 B salt -> up to 144 B = 1 or 2 blocks)
-- in parallel using `blake2b512_compress_8way_zmm`!
private def fnB2bHashFixedLen8Way : List AsmItem :=
  -- stack: [rsp+0]=initH, [rsp+8]=rowsBase, [rsp+16]=rowByteLen, [rsp+24]=saltsPtr, [rsp+32]=dstPtr, [rsp+40]=totalLen
  [ .label "fn_b2bHashFixedLen8Way",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 48,
    st64 (mkAddr .rsp 0)  .rdi,
    st64 (mkAddr .rsp 8)  .rsi,
    st64 (mkAddr .rsp 16) .rdx,
    st64 (mkAddr .rsp 24) .rcx,
    st64 (mkAddr .rsp 32) .r8,
    mov64R .rax .rdx,
    test64R .rcx .rcx,
    .jcc ccE "fn_hf8_ns",
    add64I .rax 64,
    .label "fn_hf8_ns",
    st64 (mkAddr .rsp 40) .rax,     -- totalLen (32, 80, 96, or 144)
    lea64 .rdi (mkAddr .rbp regLeafBuf8), mov64I .rsi 2048, .call "fn_memzero",
    -- Stage 8 payloads into regLeafBuf8 + lane * 256
    xor32R .rbx .rbx,
    .label "fn_hf8_st",
    cmp64I .rbx 8, .jcc ccAE "fn_hf8_b0",
    mov64R .rdi .rbx, shl64I .rdi 8, lea64 .rdi (mkAddr .rbp regLeafBuf8 (some .rdi) .one),
    ld64 .rdx (mkAddr .rsp 16),     -- rowByteLen
    mov64R .rsi .rbx, imul64R .rsi .rdx, ld64 .rax (mkAddr .rsp 8), add64R .rsi .rax,
    .call "fn_memcpy",
    ld64 .rcx (mkAddr .rsp 24),     -- saltsPtr
    test64R .rcx .rcx,
    .jcc ccE "fn_hf8_stn",
    mov64R .rdi .rbx, shl64I .rdi 8, ld64 .rax (mkAddr .rsp 16), add64R .rdi .rax,
    lea64 .rdi (mkAddr .rbp regLeafBuf8 (some .rdi) .one),
    mov64R .rsi .rbx, shl64I .rsi 6, add64R .rsi .rcx,
    mov64I .rdx 64,
    .call "fn_memcpy",
    .label "fn_hf8_stn",
    add64I .rbx 1,
    .jmp "fn_hf8_st",
    -- Block 0 transpose from regLeafBuf8 + lane*256 + 0
    .label "fn_hf8_b0",
    ld64 .rdi (mkAddr .rsp 0), .call "fn_b2SplatHAll8",
    ld64 .rax (mkAddr .rsp 40),     -- totalLen
    cmp64I .rax 128,
    .jcc ccA "fn_hf8_2blk",
    -- Single block (totalLen <= 128)
    mov64R .rdi .rax, mov64I .rsi 1, .call "fn_b2FillVHiAll8",
    xor32R .rcx .rcx,
    .label "fn_hf8_t1l",
    cmp64I .rcx 8, .jcc ccAE "fn_hf8_c1",
    mov64R .rdi .rcx, shl64I .rdi 8, lea64 .rdi (mkAddr .rbp regLeafBuf8 (some .rdi) .one),
    xor32R .r8 .r8,
    .label "fn_hf8_t1w",
    cmp64I .r8 16, .jcc ccAE "fn_hf8_t1ln",
    ld64 .rax (mkAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2M (some .r9) .one),
    st64 (mkAddr .r10 0 (some .rcx) .eight) .rax,
    add64I .r8 1, .jmp "fn_hf8_t1w",
    .label "fn_hf8_t1ln",
    add64I .rcx 1, .jmp "fn_hf8_t1l",
    .label "fn_hf8_c1",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    .jmp "fn_hf8_unpack",
    -- Two blocks (128 < totalLen <= 256, e.g. 144 B v7-zk FRI round leaves)
    .label "fn_hf8_2blk",
    mov64I .rdi 128, xor32R .rsi .rsi, .call "fn_b2FillVHiAll8",
    xor32R .rcx .rcx,
    .label "fn_hf8_t2al",
    cmp64I .rcx 8, .jcc ccAE "fn_hf8_c2a",
    mov64R .rdi .rcx, shl64I .rdi 8, lea64 .rdi (mkAddr .rbp regLeafBuf8 (some .rdi) .one),
    xor32R .r8 .r8,
    .label "fn_hf8_t2aw",
    cmp64I .r8 16, .jcc ccAE "fn_hf8_t2aln",
    ld64 .rax (mkAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2M (some .r9) .one),
    st64 (mkAddr .r10 0 (some .rcx) .eight) .rax,
    add64I .r8 1, .jmp "fn_hf8_t2aw",
    .label "fn_hf8_t2aln",
    add64I .rcx 1, .jmp "fn_hf8_t2al",
    .label "fn_hf8_c2a",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    -- Copy intermediate h_out (512 B) -> v_init[0..7], set tLo = totalLen, isLast = 1
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2H), mov64I .rdx 512, .call "fn_memcpy",
    ld64 .rdi (mkAddr .rsp 40), mov64I .rsi 1, .call "fn_b2FillVHiAll8",
    xor32R .rcx .rcx,
    .label "fn_hf8_t2bl",
    cmp64I .rcx 8, .jcc ccAE "fn_hf8_c2b",
    mov64R .rdi .rcx, shl64I .rdi 8, lea64 .rdi (mkAddr .rbp (regLeafBuf8 + 128) (some .rdi) .one),
    xor32R .r8 .r8,
    .label "fn_hf8_t2bw",
    cmp64I .r8 16, .jcc ccAE "fn_hf8_t2bln",
    ld64 .rax (mkAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2M (some .r9) .one),
    st64 (mkAddr .r10 0 (some .rcx) .eight) .rax,
    add64I .r8 1, .jmp "fn_hf8_t2bw",
    .label "fn_hf8_t2bln",
    add64I .rcx 1, .jmp "fn_hf8_t2bl",
    .label "fn_hf8_c2b",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    -- Unpack 8 digests -> dstPtr
    .label "fn_hf8_unpack",
    ld64 .r12 (mkAddr .rsp 32),
    xor32R .rcx .rcx,
    .label "fn_hf8_ul",
    cmp64I .rcx 8, .jcc ccAE "fn_hf8_done",
    mov64R .rdi .rcx, shl64I .rdi 6, add64R .rdi .r12,
    xor32R .r8 .r8,
    .label "fn_hf8_uw",
    cmp64I .r8 8, .jcc ccAE "fn_hf8_uln",
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2H (some .r9) .one),
    ld64 .rax (mkAddr .r10 0 (some .rcx) .eight),
    st64 (mkAddr .rdi 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_hf8_uw",
    .label "fn_hf8_uln",
    add64I .rcx 1, .jmp "fn_hf8_ul",
    .label "fn_hf8_done",
    add64I .rsp 48,
    popR .r13, popR .r12, popR .rbx, retI ]

-- 5.7 Csprng & V7Challenger subroutines (operating on shared arena `r14`, invoked by `tid = 0`)
private def fnCsprngInit : List AsmItem :=
  [ .label "fn_csprngInit",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    lea64 .rdi (mkAddr .rbp regB2Blk), lea64 .rsi (mkAddr .r14 arSeed64), mov64I .rdx 64, .call "fn_memcpy",
    lea64 .rdi (mkAddr .r15 roB2CsprngInitOff), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 128, xor32R .rcx .rcx, lea64 .r8 (mkAddr .r14 arCsprngH1),
    .call "fn_b2bCompress1",
    xor32R .rax .rax,
    st64 (mkAddr .r14 arCsprngStream) .rax,
    st64 (mkAddr .r14 arCsprngCounter) .rax,
    mov64I .rax 8,
    st64 (mkAddr .r14 arCsprngPos) .rax,
    retI ]

private def fnCsprngNextU64 : List AsmItem :=
  [ .label "fn_csprngNextU64",
    ld64 .rcx (mkAddr .r14 arCsprngPos),
    cmp64I .rcx 8,
    .jcc ccB "fn_cng_take",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    ld64 .rax (mkAddr .r14 arCsprngStream),  st64 (mkAddr .rbp regB2Blk) .rax,
    ld64 .rax (mkAddr .r14 arCsprngCounter), st64 (mkAddr .rbp (regB2Blk + 8)) .rax,
    add64I .rax 1, st64 (mkAddr .r14 arCsprngCounter) .rax,
    lea64 .rdi (mkAddr .r14 arCsprngH1), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 144, mov64I .rcx 1, lea64 .r8 (mkAddr .r14 arCsprngBuf),
    .call "fn_b2bCompress1",
    xor32R .rcx .rcx,
    .label "fn_cng_take",
    ld64 .rax (mkAddr .r14 arCsprngBuf (some .rcx) .eight),
    add64I .rcx 1,
    st64 (mkAddr .r14 arCsprngPos) .rcx,
    retI ]

private def fnCsprngNextGl : List AsmItem :=
  [ .label "fn_csprngNextGl",
    .call "fn_csprngNextU64",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)),
    cmp64R .rax .rdx,
    .jcc ccAE "fn_csprngNextGl",
    retI ]

-- Draw 32 B saltSeed via Csprng and precompute keyed BLAKE2b state `arCurSaltH1`!
private def fnDrawSaltH1 : List AsmItem :=
  [ .label "fn_drawSaltH1",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    .call "fn_csprngNextU64", st64 (mkAddr .rbp (regB2Blk + 0))  .rax,
    .call "fn_csprngNextU64", st64 (mkAddr .rbp (regB2Blk + 8))  .rax,
    .call "fn_csprngNextU64", st64 (mkAddr .rbp (regB2Blk + 16)) .rax,
    .call "fn_csprngNextU64", st64 (mkAddr .rbp (regB2Blk + 24)) .rax,
    lea64 .rdi (mkAddr .r15 roB2SaltInitOff), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 128, xor32R .rcx .rcx, lea64 .r8 (mkAddr .r14 arCurSaltH1),
    .call "fn_b2bCompress1",
    retI ]

-- V7Challenger: observeBytes(rdi = srcPtr, rsi = lenBytes)
private def fnChalObserve : List AsmItem :=
  [ .label "fn_chalObserve",
    pushR .rsi,
    ld64 .rcx (mkAddr .r14 arChalPendLen),
    mov64R .rdx .rsi,
    mov64R .rsi .rdi,
    lea64 .rdi (mkAddr .r14 arChalPending (some .rcx) .one),
    .call "fn_memcpy",
    popR .rsi,
    ld64 .rcx (mkAddr .r14 arChalPendLen),
    add64R .rcx .rsi,
    st64 (mkAddr .r14 arChalPendLen) .rcx,
    mov64I .rax 8,
    st64 (mkAddr .r14 arChalOutPos) .rax,
    retI ]

private def fnChalObserveU64 : List AsmItem :=
  [ .label "fn_chalObserveU64",
    pushR .rdi,
    mov64R .rdi .rsp,
    mov64I .rsi 8,
    .call "fn_chalObserve",
    popR .rdi,
    retI ]

private def fnChalFlush : List AsmItem :=
  [ .label "fn_chalFlush",
    ld64 .rax (mkAddr .r14 arChalPendLen),
    test64R .rax .rax,
    .jcc ccE "fn_cf_done",
    ld64 .rcx (mkAddr .r14 arChalRound),
    add64I .rcx 1,
    st64 (mkAddr .r14 arChalRound) .rcx,
    st64 (mkAddr .rbp regB2Msg) .rcx, -- round_u64_le
    lea64 .rdi (mkAddr .rbp (regB2Msg + 8)), lea64 .rsi (mkAddr .r14 arChalState), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rdx (mkAddr .r14 arChalPendLen),
    lea64 .rdi (mkAddr .rbp (regB2Msg + 72)), lea64 .rsi (mkAddr .r14 arChalPending), .call "fn_memcpy",
    ld64 .rdx (mkAddr .r14 arChalPendLen), add64I .rdx 72,
    ld64 .rdi (mkAddr .rbp regAbsInitPtr), lea64 .rsi (mkAddr .rbp regB2Msg),
    lea64 .rcx (mkAddr .r14 arChalState),
    .call "fn_b2bHashBytes",
    xor32R .rax .rax,
    st64 (mkAddr .r14 arChalPendLen) .rax,
    st64 (mkAddr .r14 arChalSqzCtr) .rax,
    mov64I .rax 8,
    st64 (mkAddr .r14 arChalOutPos) .rax,
    .label "fn_cf_done",
    retI ]

private def fnChalSampleU64 : List AsmItem :=
  [ .label "fn_chalSampleU64",
    .call "fn_chalFlush",
    ld64 .rcx (mkAddr .r14 arChalOutPos),
    cmp64I .rcx 8,
    .jcc ccB "fn_cs_take",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    ld64 .rax (mkAddr .r14 arChalRound), st64 (mkAddr .rbp regB2Blk) .rax,
    lea64 .rdi (mkAddr .rbp (regB2Blk + 8)), lea64 .rsi (mkAddr .r14 arChalState), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arChalSqzCtr), st64 (mkAddr .rbp (regB2Blk + 72)) .rax,
    add64I .rax 1, st64 (mkAddr .r14 arChalSqzCtr) .rax,
    ld64 .rdi (mkAddr .rbp regSqzInitPtr), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 80, mov64I .rcx 1, lea64 .r8 (mkAddr .r14 arChalOutWords),
    .call "fn_b2bCompress1",
    xor32R .rcx .rcx,
    .label "fn_cs_take",
    ld64 .rax (mkAddr .r14 arChalOutWords (some .rcx) .eight),
    add64I .rcx 1,
    st64 (mkAddr .r14 arChalOutPos) .rcx,
    retI ]

-- fn_chalSampleExt5(rdi = outPtr)
private def fnChalSampleExt5 : List AsmItem :=
  [ .label "fn_chalSampleExt5",
    pushR .rbx, pushR .r12,
    mov64R .rbx .rdi,
    xor32R .r12 .r12,
    .label "fn_cse_c",
    cmp64I .r12 5, .jcc ccAE "fn_cse_done",
    .label "fn_cse_rej",
    .call "fn_chalSampleU64",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)),
    cmp64R .rax .rdx,
    .jcc ccAE "fn_cse_rej",
    st64 (mkAddr .rbx 0 (some .r12) .eight) .rax,
    add64I .r12 1,
    .jmp "fn_cse_c",
    .label "fn_cse_done",
    popR .r12, popR .rbx, retI ]

-- fn_grindPow8Way(rdi = bits) -> rax = exact deterministic smallest PoW witness (8-way AVX-512!)
private def fnGrindPow8Way : List AsmItem :=
  -- stack: [rsp+0]=mask, [rsp+8]=nextRound, [rsp+16]=tLoPre, [rsp+24]=tailLen,
  --        [rsp+32..96)=hPre(64B), [rsp+96]=baseW
  [ .label "fn_grindPow8Way",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 112,
    -- mask = (1 << bits) - 1
    mov64I .rax 1, mov64R .rcx .rdi, shl64CL .rax, sub64I .rax 1,
    st64 (mkAddr .rsp 0) .rax,
    -- Build full prefix in regB2Msg: (round+1) || state || pending
    ld64 .rax (mkAddr .r14 arChalRound), add64I .rax 1,
    st64 (mkAddr .rsp 8) .rax,
    st64 (mkAddr .rbp regB2Msg) .rax,
    lea64 .rdi (mkAddr .rbp (regB2Msg + 8)), lea64 .rsi (mkAddr .r14 arChalState), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rdx (mkAddr .r14 arChalPendLen),
    lea64 .rdi (mkAddr .rbp (regB2Msg + 72)), lea64 .rsi (mkAddr .r14 arChalPending), .call "fn_memcpy",
    -- Pre-hash full 128 B blocks into hPre
    lea64 .rdi (mkAddr .rsp 32), ld64 .rsi (mkAddr .rbp regAbsInitPtr), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .r12 (mkAddr .r14 arChalPendLen), add64I .r12 72, -- pfxLen
    xor32R .rbx .rbx,               -- pos = 0
    .label "fn_gp_pre",
    mov64R .rax .r12, sub64R .rax .rbx,
    cmp64I .rax 128,
    .jcc ccB "fn_gp_tail",
    lea64 .rdi (mkAddr .rbp regB2Blk), lea64 .rsi (mkAddr .rbp regB2Msg (some .rbx) .one),
    mov64I .rdx 128, .call "fn_memcpy",
    add64I .rbx 128,
    lea64 .rdi (mkAddr .rsp 32), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64R .rdx .rbx, xor32R .rcx .rcx, lea64 .r8 (mkAddr .rsp 32),
    .call "fn_b2bCompress1",
    .jmp "fn_gp_pre",
    .label "fn_gp_tail",
    st64 (mkAddr .rsp 16) .rbx,     -- tLoPre = fullBlocks * 128
    mov64R .r13 .r12, sub64R .r13 .rbx, -- tailLen = pfxLen - tLoPre (< 128; here 48 or 56, so tailLen+8 <= 64 <= 128!)
    st64 (mkAddr .rsp 24) .r13,
    -- Copy tail into regTmp0 (128 B zeroed)
    lea64 .rdi (mkAddr .rbp regTmp0), mov64I .rsi 128, .call "fn_memzero",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .rbp regB2Msg (some .rbx) .one),
    mov64R .rdx .r13, .call "fn_memcpy",
    -- Search 8 candidates baseW..baseW+7 per iteration via blake2b512_compress_8way_zmm!
    xor32R .rax .rax,
    st64 (mkAddr .rsp 96) .rax,     -- baseW = 0
    .label "fn_gp_search",
    -- Stage 8 candidate blocks in regPowTail8 + lane * 256
    lea64 .rdi (mkAddr .rbp regPowTail8), mov64I .rsi 2048, .call "fn_memzero",
    xor32R .rbx .rbx,
    .label "fn_gp_stage",
    cmp64I .rbx 8, .jcc ccAE "fn_gp_abs",
    mov64R .rdi .rbx, shl64I .rdi 8, lea64 .rdi (mkAddr .rbp regPowTail8 (some .rdi) .one),
    lea64 .rsi (mkAddr .rbp regTmp0), ld64 .rdx (mkAddr .rsp 24), .call "fn_memcpy",
    mov64R .rdi .rbx, shl64I .rdi 8, ld64 .rax (mkAddr .rsp 24), add64R .rdi .rax,
    ld64 .rcx (mkAddr .rsp 96), add64R .rcx .rbx,
    st64 (mkAddr .rbp regPowTail8 (some .rdi) .one) .rcx,
    add64I .rbx 1, .jmp "fn_gp_stage",
    .label "fn_gp_abs",
    -- 8-way absorb finalize
    lea64 .rdi (mkAddr .rsp 32), .call "fn_b2SplatHAll8",
    ld64 .rdi (mkAddr .rsp 16), ld64 .rax (mkAddr .rsp 24), add64R .rdi .rax, add64I .rdi 8,
    mov64I .rsi 1, .call "fn_b2FillVHiAll8",
    xor32R .rcx .rcx,
    .label "fn_gp_tl",
    cmp64I .rcx 8, .jcc ccAE "fn_gp_cabs",
    mov64R .rdi .rcx, shl64I .rdi 8, lea64 .rdi (mkAddr .rbp regPowTail8 (some .rdi) .one),
    xor32R .r8 .r8,
    .label "fn_gp_tw",
    cmp64I .r8 16, .jcc ccAE "fn_gp_tln",
    ld64 .rax (mkAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2M (some .r9) .one),
    st64 (mkAddr .r10 0 (some .rcx) .eight) .rax,
    add64I .r8 1, .jmp "fn_gp_tw",
    .label "fn_gp_tln",
    add64I .rcx 1, .jmp "fn_gp_tl",
    .label "fn_gp_cabs",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    -- Direct 8-way 80 B squeeze block: m[0]=nextRound, m[1..8]=h_out[0..7], m[9..15]=0
    lea64 .rdi (mkAddr .rbp regB2M), mov64I .rsi 1024, .call "fn_memzero",
    ld64 .rax (mkAddr .rsp 8),
    xor32R .rcx .rcx,
    .label "fn_gp_sm0",
    cmp64I .rcx 8, .jcc ccAE "fn_gp_smh",
    st64 (mkAddr .rbp regB2M (some .rcx) .eight) .rax,
    add64I .rcx 1, .jmp "fn_gp_sm0",
    .label "fn_gp_smh",
    lea64 .rdi (mkAddr .rbp (regB2M + 64)), lea64 .rsi (mkAddr .rbp regB2H), mov64I .rdx 512, .call "fn_memcpy",
    ld64 .rdi (mkAddr .rbp regSqzInitPtr), .call "fn_b2SplatHAll8",
    mov64I .rdi 80, mov64I .rsi 1, .call "fn_b2FillVHiAll8",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    -- Scan lanes 0..7 for smallest matching witness
    ld64 .r8 (mkAddr .rsp 0),       -- mask
    xor32R .rcx .rcx,
    .label "fn_gp_scan",
    cmp64I .rcx 8, .jcc ccAE "fn_gp_next8",
    ld64 .rax (mkAddr .rbp regB2H (some .rcx) .eight),
    and64R .rax .r8,
    test64R .rax .rax,
    .jcc ccE "fn_gp_hit",
    add64I .rcx 1, .jmp "fn_gp_scan",
    .label "fn_gp_next8",
    ld64 .rax (mkAddr .rsp 96), add64I .rax 8, st64 (mkAddr .rsp 96) .rax,
    .jmp "fn_gp_search",
    .label "fn_gp_hit",
    ld64 .rbx (mkAddr .rsp 96), add64R .rbx .rcx, -- exact smallest witness w
    -- Advance V7Challenger identically to checkWitness(bits, w)
    mov64R .rdi .rbx, .call "fn_chalObserveU64",
    .call "fn_chalSampleU64",
    mov64R .rax .rbx,
    add64I .rsp 112,
    popR .r13, popR .r12, popR .rbx, retI ]

-- 5.8 Goldilocks Radix-2 DIT NTT Calling `goldilocks_butterfly_8way_zmm` Verbatim!

-- fn_bitRevPermute(rdi = arrPtr, rsi = logN)
private def fnBitRevPermute : List AsmItem :=
  [ .label "fn_bitRevPermute",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rdi,               -- arrPtr
    mov64R .r12 .rsi,               -- logN
    mov64I .r13 1, mov64R .rcx .rsi, shl64CL .r13, -- n = 1 << logN
    xor32R .r8 .r8,                 -- i = 0
    .label "fn_brp_loop",
    cmp64R .r8 .r13, .jcc ccAE "fn_brp_done",
    pushR .r8,
    mov64R .rdi .r8, mov64R .rsi .r12, .call "fn_reverseBits",
    popR .r8,
    cmp64R .r8 .rax, .jcc ccAE "fn_brp_next",
    ld64 .rcx (mkAddr .rbx 0 (some .r8) .eight),
    ld64 .rdx (mkAddr .rbx 0 (some .rax) .eight),
    st64 (mkAddr .rbx 0 (some .r8) .eight) .rdx,
    st64 (mkAddr .rbx 0 (some .rax) .eight) .rcx,
    .label "fn_brp_next",
    add64I .r8 1, .jmp "fn_brp_loop",
    .label "fn_brp_done",
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_nttDitCore(rdi = arrPtr, rsi = logN, rdx = twTableBasePtr)
-- Uses scalar DIT butterflies for half < 8, and calls verified AVX-512 `goldilocks_butterfly_8way_zmm`
-- verbatim for EVERY stage with half >= 8!
private def fnNttDitCore : List AsmItem :=
  -- stack: [rsp+0]=arrPtr, [rsp+8]=logN, [rsp+16]=twBase, [rsp+24]=stage, [rsp+32]=half,
  --        [rsp+40]=n, [rsp+48]=twPtr, [rsp+56]=base
  [ .label "fn_nttDitCore",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 64,
    st64 (mkAddr .rsp 0)  .rdi,
    st64 (mkAddr .rsp 8)  .rsi,
    st64 (mkAddr .rsp 16) .rdx,
    mov64I .rax 1, mov64R .rcx .rsi, shl64CL .rax,
    st64 (mkAddr .rsp 40) .rax,     -- n = 1 << logN
    xor32R .rax .rax, st64 (mkAddr .rsp 24) .rax, -- stage = 0
    .label "fn_ntt_stage",
    ld64 .rcx (mkAddr .rsp 24),
    ld64 .rax (mkAddr .rsp 8),
    cmp64R .rcx .rax, .jcc ccAE "fn_ntt_done",
    mov64I .rax 1, shl64CL .rax,    -- half = 1 << stage
    st64 (mkAddr .rsp 32) .rax,
    -- twPtr = twBase + (half - 1) * 8
    mov64R .rdx .rax, sub64I .rdx 1, shl64I .rdx 3,
    ld64 .rsi (mkAddr .rsp 16), add64R .rdx .rsi,
    st64 (mkAddr .rsp 48) .rdx,
    xor32R .rbx .rbx,               -- base = 0
    .label "fn_ntt_blk",
    ld64 .rax (mkAddr .rsp 40),
    cmp64R .rbx .rax, .jcc ccAE "fn_ntt_snext",
    ld64 .r12 (mkAddr .rsp 32),     -- half
    cmp64I .r12 8,
    .jcc ccAE "fn_ntt_8way",
    -- Scalar DIT inner loop (half ∈ {1, 2, 4})
    xor32R .r13 .r13,               -- j = 0..half-1
    .label "fn_ntt_sc",
    cmp64R .r13 .r12, .jcc ccAE "fn_ntt_bnext",
    ld64 .rax (mkAddr .rsp 0),      -- arrPtr
    mov64R .rcx .rbx, add64R .rcx .r13, add64R .rcx .r12, -- base + j + half
    ld64 .rdi (mkAddr .rax 0 (some .rcx) .eight),         -- v
    ld64 .rdx (mkAddr .rsp 48),
    ld64 .rsi (mkAddr .rdx 0 (some .r13) .eight),         -- w
    .call "fn_glMul",               -- rax = t = v * w
    pushR .rax,                     -- save t
    ld64 .rdx (mkAddr .rsp 8),      -- arrPtr (rsp shifted by +8!)
    mov64R .rcx .rbx, add64R .rcx .r13, -- base + j
    ld64 .rdi (mkAddr .rdx 0 (some .rcx) .eight),         -- u
    pushR .rdi,                     -- save u
    mov64R .rsi .rax,
    .call "fn_glAdd",               -- u' = u + t
    ld64 .rdx (mkAddr .rsp 16),     -- arrPtr (rsp shifted by +16!)
    mov64R .rcx .rbx, add64R .rcx .r13,
    st64 (mkAddr .rdx 0 (some .rcx) .eight) .rax,
    popR .rdi,                      -- u
    popR .rsi,                      -- t
    .call "fn_glSub",               -- v' = u - t
    ld64 .rdx (mkAddr .rsp 0),
    mov64R .rcx .rbx, add64R .rcx .r13, add64R .rcx .r12,
    st64 (mkAddr .rdx 0 (some .rcx) .eight) .rax,
    add64I .r13 1, .jmp "fn_ntt_sc",
    -- AVX-512 8-way DIT inner loop (half >= 8): calls `goldilocks_butterfly_8way_zmm` verbatim!
    .label "fn_ntt_8way",
    xor32R .r13 .r13,               -- j = 0, 8, ..., half - 8
    .label "fn_ntt_8l",
    cmp64R .r13 .r12, .jcc ccAE "fn_ntt_bnext",
    ld64 .rax (mkAddr .rsp 0),      -- arrPtr
    mov64R .rcx .rbx, add64R .rcx .r13, -- base + j
    lea64 .rdi (mkAddr .rax 0 (some .rcx) .eight),        -- u_ptr
    add64R .rcx .r12,
    lea64 .rsi (mkAddr .rax 0 (some .rcx) .eight),        -- v_ptr
    ld64 .rax (mkAddr .rsp 48),
    lea64 .rdx (mkAddr .rax 0 (some .r13) .eight),        -- tw_ptr
    lea64 .rcx (mkAddr .r15 roGlConstsOff),               -- consts_ptr (eps, p, allOnes)
    .call "goldilocks_butterfly_8way_zmm",
    add64I .r13 8, .jmp "fn_ntt_8l",
    .label "fn_ntt_bnext",
    add64R .rbx .r12, add64R .rbx .r12, -- base += 2 * half
    .jmp "fn_ntt_blk",
    .label "fn_ntt_snext",
    ld64 .rax (mkAddr .rsp 24), add64I .rax 1, st64 (mkAddr .rsp 24) .rax,
    .jmp "fn_ntt_stage",
    .label "fn_ntt_done",
    add64I .rsp 64,
    popR .r13, popR .r12, popR .rbx, retI ]

-- 5.9 Evaluate base polynomial `coeffs[0..degLen-1]` at Fp5 point `zPtr` -> `outPtr`
-- fn_evalBasePolyFp5(rdi = outPtr, rsi = coeffsPtr, rdx = degLen, rcx = zPtr)
private def fnEvalBasePolyFp5 : List AsmItem :=
  [ .label "fn_evalBasePolyFp5",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 32,
    st64 (mkAddr .rsp 0)  .rdi,     -- outPtr
    st64 (mkAddr .rsp 8)  .rsi,     -- coeffsPtr
    st64 (mkAddr .rsp 16) .rcx,     -- zPtr
    mov64R .rbx .rdx,               -- i = degLen
    mov64I .rsi 40, .call "fn_memzero",
    .label "fn_eb_loop",
    test64R .rbx .rbx, .jcc ccE "fn_eb_done",
    sub64I .rbx 1,
    ld64 .rdi (mkAddr .rsp 0),
    mov64R .rsi .rdi,
    ld64 .rdx (mkAddr .rsp 16),
    .call "fn_ext5Mul",
    ld64 .rcx (mkAddr .rsp 0),
    ld64 .rdi (mkAddr .rcx 0),      -- acc.c0
    ld64 .rax (mkAddr .rsp 8),
    ld64 .rsi (mkAddr .rax 0 (some .rbx) .eight), -- coeffs[i]
    .call "fn_glAdd",
    ld64 .rcx (mkAddr .rsp 0),
    st64 (mkAddr .rcx 0) .rax,
    .jmp "fn_eb_loop",
    .label "fn_eb_done",
    add64I .rsp 32,
    popR .r13, popR .r12, popR .rbx, retI ]

-- 5.10 Persistent Sense-Reversing `futex` Barrier (exact ProverShell G2 protocol)
private def fnBarrierWait : List AsmItem :=
  [ .label "fn_barrierWait",
    mov64I .r8 barrierPhaseSeqAddr,
    mov64I .r9 barrierArrivedAddr,
    mov32I .rax 1,
    .raw [0xF0, 0x41, 0x0F, 0xC1, 0x01], -- lock xadd dword [r9], eax
    add64I .rax 1,
    cmp32R .rax .rdi,
    .jcc ccNE "fn_bar_wait",
    xor32R .rcx .rcx,
    st32 (mkAddr .r9 0) .rcx,
    .raw [0xF0, 0x41, 0xFF, 0x00],       -- lock inc dword [r8]
    mov64R .rdi .r8,
    mov32I .rsi (UInt32.ofNat futexWakePrivate),
    mov32I .rdx (UInt32.ofNat futexWakeAll),
    xor32R .r10 .r10, xor32R .r8 .r8, xor32R .r9 .r9,
    mov32I .rax (UInt32.ofNat nrFutex),
    syscallI,
    retI,
    .label "fn_bar_wait",
    ld32 .rax (mkAddr .r8 0),
    cmp32R .rax .rsi,
    .jcc ccNE "fn_bar_done",
    pushR .rdi, pushR .rsi,
    mov64R .rdi .r8,
    mov32R .rdx .rsi,
    mov32I .rsi (UInt32.ofNat futexWaitPrivate),
    xor32R .r10 .r10, xor32R .r8 .r8, xor32R .r9 .r9,
    mov32I .rax (UInt32.ofNat nrFutex),
    syscallI,
    popR .rsi, popR .rdi,
    mov64I .r8 barrierPhaseSeqAddr,
    .jmp "fn_bar_wait",
    .label "fn_bar_done",
    retI ]

private def fnNextBarrier : List AsmItem :=
  [ .label "fn_nextBarrier",
    ld64 .rdi (mkAddr .rbp regNThreads),
    ld64 .rsi (mkAddr .rbp regBarrierGen),
    mov64R .rax .rsi, add64I .rax 1,
    st64 (mkAddr .rbp regBarrierGen) .rax,
    .call "fn_barrierWait",
    retI ]

-- 5.11 Parallel 8-Way Merkle Internal Tree Build (called by ALL threads!)
-- fn_buildMerkleInternalPar(rdi = treeBasePtr, rsi = logH)
-- Assumes layer 0 (`2^logH` leaf digests) is already at `treeBasePtr`.
-- Synchronizes with `fn_nextBarrier` after each layer; returns root offset in `rax`!
private def fnBuildMerkleInternalPar : List AsmItem :=
  -- stack: [rsp+0]=treeBase, [rsp+8]=logH, [rsp+16]=layerOff, [rsp+24]=layerCnt, [rsp+32]=lv
  [ .label "fn_buildMerkleInternalPar",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 48,
    st64 (mkAddr .rsp 0) .rdi,
    st64 (mkAddr .rsp 8) .rsi,
    xor32R .rax .rax,
    st64 (mkAddr .rsp 16) .rax,     -- layerOff = 0
    st64 (mkAddr .rsp 32) .rax,     -- lv = 0
    mov64I .rax 1, mov64R .rcx .rsi, shl64CL .rax,
    st64 (mkAddr .rsp 24) .rax,     -- layerCnt = 2^logH
    .label "fn_bmi_lv",
    ld64 .rcx (mkAddr .rsp 32),
    ld64 .rax (mkAddr .rsp 8),
    cmp64R .rcx .rax, .jcc ccAE "fn_bmi_done",
    ld64 .r12 (mkAddr .rsp 24),     -- prevCnt
    mov64R .r13 .r12, shr64I .r13 1, -- numPairs = prevCnt / 2
    ld64 .rbx (mkAddr .rsp 16),     -- prevOff
    mov64R .rax .r12, shl64I .rax 6, -- prevCnt * 64
    add64R .rax .rbx,               -- nextOff
    pushR .rax,                     -- [rsp+0] = nextOff (note: stack shifted +8!)
    cmp64I .r13 8,
    .jcc ccB "fn_bmi_small",
    -- numPairs >= 8: parallel 8-way groups across nThreads
    mov64R .rax .r13, shr64I .rax 3, -- numGroups8 = numPairs / 8
    pushR .rax,                      -- [rsp+0] = numGroups8, [rsp+8] = nextOff (+16!)
    ld64 .r12 (mkAddr .rbp regTid),  -- g = tid
    .label "fn_bmi_gl",
    ld64 .rax (mkAddr .rsp 0),
    cmp64R .r12 .rax, .jcc ccAE "fn_bmi_gdone",
    ld64 .rdi (mkAddr .rbp regCompInitPtr),
    ld64 .rsi (mkAddr .rsp 16),      -- treeBase
    add64R .rsi .rbx,                -- + prevOff
    mov64R .rax .r12, shl64I .rax 10, -- g * 16 * 64 = g * 1024
    add64R .rsi .rax,
    ld64 .rdx (mkAddr .rsp 16),      -- treeBase
    ld64 .rax (mkAddr .rsp 8),       -- nextOff
    add64R .rdx .rax,
    mov64R .rax .r12, shl64I .rax 9, -- g * 8 * 64 = g * 512
    add64R .rdx .rax,
    mov64I .rcx 8,
    .call "fn_b2bCompressPairs8Way",
    ld64 .rax (mkAddr .rbp regNThreads),
    add64R .r12 .rax,
    .jmp "fn_bmi_gl",
    .label "fn_bmi_gdone",
    popR .rax,
    .jmp "fn_bmi_bar",
    -- numPairs < 8 (4, 2, 1): tid 0 finishes with one 8-way call (clamping unused lanes)
    .label "fn_bmi_small",
    ld64 .rax (mkAddr .rbp regTid),
    test64R .rax .rax,
    .jcc ccNE "fn_bmi_bar",
    ld64 .rdi (mkAddr .rbp regCompInitPtr),
    ld64 .rsi (mkAddr .rsp 8), add64R .rsi .rbx,
    ld64 .rdx (mkAddr .rsp 8), ld64 .rax (mkAddr .rsp 0), add64R .rdx .rax,
    mov64R .rcx .r13,
    .call "fn_b2bCompressPairs8Way",
    .label "fn_bmi_bar",
    popR .rax,                      -- nextOff
    st64 (mkAddr .rsp 16) .rax,     -- layerOff := nextOff
    st64 (mkAddr .rsp 24) .r13,     -- layerCnt := numPairs
    .call "fn_nextBarrier",
    ld64 .rax (mkAddr .rsp 32), add64I .rax 1, st64 (mkAddr .rsp 32) .rax,
    .jmp "fn_bmi_lv",
    .label "fn_bmi_done",
    ld64 .rax (mkAddr .rsp 16),     -- root byte offset inside treeBase
    add64I .rsp 48,
    popR .r13, popR .r12, popR .rbx, retI ]

-- 5.12 Pruned / Hiding Merkle Multi-Opening Serializer (exact `openMultiPruned` & `openMultiHiding`)
-- fn_emitOpeningProof(rdi = outCursorPtr, rsi = treeBasePtr, rdx = saltsBasePtr_or_0,
--                     rcx = topLogH, r8 = shiftAmt) -> rax = newOutCursorPtr
-- Reads 16 query indices from `r14 + arQueryIndices`, shifts each by `shiftAmt`, sorts & deduplicates,
-- writes `salts` (if `saltsBasePtr != 0`) and `pruned` (`vec Digest64`) directly into output cursor!
private def fnEmitOpeningProof : List AsmItem :=
  -- stack: [rsp+0]=outPtr, [rsp+8]=treeBase, [rsp+16]=saltsBase, [rsp+24]=topLogH,
  --        [rsp+32]=frontLen, [rsp+40]=sibCountPtr, [rsp+48]=sibCount
  [ .label "fn_emitOpeningProof",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 64,
    st64 (mkAddr .rsp 0)  .rdi,
    st64 (mkAddr .rsp 8)  .rsi,
    st64 (mkAddr .rsp 16) .rdx,
    st64 (mkAddr .rsp 24) .rcx,
    -- Copy shifted query indices into arFrontierA[0..15]
    xor32R .rbx .rbx,
    .label "fn_eop_sh",
    cmp64I .rbx friNumQueries, .jcc ccAE "fn_eop_sort",
    ld64 .rax (mkAddr .r14 arQueryIndices (some .rbx) .eight),
    mov64R .rcx .r8, shr64CL .rax,
    st64 (mkAddr .r14 arFrontierA (some .rbx) .eight) .rax,
    add64I .rbx 1, .jmp "fn_eop_sh",
    -- Insertion sort arFrontierA[0..15] ascending
    .label "fn_eop_sort",
    mov64I .rbx 1,
    .label "fn_eop_si",
    cmp64I .rbx friNumQueries, .jcc ccAE "fn_eop_dedup",
    ld64 .r12 (mkAddr .r14 arFrontierA (some .rbx) .eight), -- key
    mov64R .r13 .rbx,
    .label "fn_eop_sj",
    test64R .r13 .r13, .jcc ccE "fn_eop_sput",
    mov64R .rcx .r13, sub64I .rcx 1,
    ld64 .rax (mkAddr .r14 arFrontierA (some .rcx) .eight),
    cmp64R .rax .r12, .jcc ccBE "fn_eop_sput",
    st64 (mkAddr .r14 arFrontierA (some .r13) .eight) .rax,
    mov64R .r13 .rcx, .jmp "fn_eop_sj",
    .label "fn_eop_sput",
    st64 (mkAddr .r14 arFrontierA (some .r13) .eight) .r12,
    add64I .rbx 1, .jmp "fn_eop_si",
    -- Deduplicate arFrontierA in place -> frontLen
    .label "fn_eop_dedup",
    mov64I .r12 1,                  -- writeIdx = 1
    mov64I .rbx 1,                  -- readIdx = 1
    .label "fn_eop_dl",
    cmp64I .rbx friNumQueries, .jcc ccAE "fn_eop_ddone",
    ld64 .rax (mkAddr .r14 arFrontierA (some .rbx) .eight),
    mov64R .rcx .r12, sub64I .rcx 1,
    ld64 .rdx (mkAddr .r14 arFrontierA (some .rcx) .eight),
    cmp64R .rax .rdx, .jcc ccE "fn_eop_dn",
    st64 (mkAddr .r14 arFrontierA (some .r12) .eight) .rax,
    add64I .r12 1,
    .label "fn_eop_dn",
    add64I .rbx 1, .jmp "fn_eop_dl",
    .label "fn_eop_ddone",
    st64 (mkAddr .rsp 32) .r12,     -- frontLen
    -- If saltsBase != 0: emit `u64 1`, `u64 frontLen`, and each 64 B salt!
    ld64 .rax (mkAddr .rsp 16),
    test64R .rax .rax,
    .jcc ccE "fn_eop_pruned",
    ld64 .rdi (mkAddr .rsp 0),
    mov64I .rcx 1, st64 (mkAddr .rdi 0) .rcx, add64I .rdi 8,
    st64 (mkAddr .rdi 0) .r12, add64I .rdi 8,
    st64 (mkAddr .rsp 0) .rdi,
    xor32R .rbx .rbx,
    .label "fn_eop_sl",
    cmp64R .rbx .r12, .jcc ccAE "fn_eop_pruned",
    ld64 .rax (mkAddr .r14 arFrontierA (some .rbx) .eight),
    shl64I .rax 6,                  -- idx * 64
    ld64 .rsi (mkAddr .rsp 16), add64R .rsi .rax,
    ld64 .rdi (mkAddr .rsp 0), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rdi (mkAddr .rsp 0), add64I .rdi 64, st64 (mkAddr .rsp 0) .rdi,
    add64I .rbx 1, .jmp "fn_eop_sl",
    -- Pruned sibling walk: reserve u64 count slot, walk levels 0..topLogH-1
    .label "fn_eop_pruned",
    ld64 .rdi (mkAddr .rsp 0),
    st64 (mkAddr .rsp 40) .rdi,     -- sibCountPtr
    add64I .rdi 8,
    st64 (mkAddr .rsp 0) .rdi,
    xor32R .rax .rax, st64 (mkAddr .rsp 48) .rax, -- sibCount = 0
    xor32R .rbx .rbx,               -- layerOff = 0
    ld64 .rcx (mkAddr .rsp 24),
    mov64I .r12 1, shl64CL .r12,    -- layerCnt = 2^topLogH
    xor32R .r13 .r13,               -- lv = 0
    .label "fn_eop_lv",
    ld64 .rax (mkAddr .rsp 24),
    cmp64R .r13 .rax, .jcc ccAE "fn_eop_fin",
    pushR .rbx, pushR .r12, pushR .r13, -- stack shifted +24!
    xor32R .r8 .r8,                 -- i = 0 (index in arFrontierA)
    xor32R .r9 .r9,                 -- nextLen = 0 (write index in arFrontierB)
    .label "fn_eop_wl",
    ld64 .rax (mkAddr .rsp 56),     -- frontLen (32 + 24)
    cmp64R .r8 .rax, .jcc ccAE "fn_eop_wdone",
    ld64 .rcx (mkAddr .r14 arFrontierA (some .r8) .eight), -- idx
    mov64R .rdx .rcx, shr64I .rdx 1, -- parentIdx = idx / 2
    st64 (mkAddr .r14 arFrontierB (some .r9) .eight) .rdx,
    add64I .r9 1,
    -- Check if i + 1 < frontLen && frontier[i+1] / 2 == idx / 2
    mov64R .rsi .r8, add64I .rsi 1,
    cmp64R .rsi .rax, .jcc ccAE "fn_eop_emit",
    ld64 .rdi (mkAddr .r14 arFrontierA (some .rsi) .eight),
    shr64I .rdi 1,
    cmp64R .rdi .rdx, .jcc ccNE "fn_eop_emit",
    add64I .r8 2, .jmp "fn_eop_wl", -- both children present, no sibling emitted!
    .label "fn_eop_emit",
    xor64I .rcx 1,                  -- sibIdx = idx ^ 1
    shl64I .rcx 6,                  -- sibIdx * 64
    ld64 .rsi (mkAddr .rsp 32),     -- treeBase (8 + 24)
    ld64 .rax (mkAddr .rsp 16),     -- layerOff (saved rbx)
    add64R .rsi .rax, add64R .rsi .rcx,
    pushR .r8, pushR .r9,           -- stack shifted +40!
    ld64 .rdi (mkAddr .rsp 40),     -- outPtr (0 + 40)
    mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rdi (mkAddr .rsp 40), add64I .rdi 64, st64 (mkAddr .rsp 40) .rdi,
    ld64 .rax (mkAddr .rsp 88), add64I .rax 1, st64 (mkAddr .rsp 88) .rax, -- sibCount++ (48 + 40)
    popR .r9, popR .r8,
    add64I .r8 1, .jmp "fn_eop_wl",
    .label "fn_eop_wdone",
    -- Copy arFrontierB[0..r9) -> arFrontierA, frontLen := r9
    st64 (mkAddr .rsp 56) .r9,
    lea64 .rdi (mkAddr .r14 arFrontierA), lea64 .rsi (mkAddr .r14 arFrontierB),
    mov64R .rdx .r9, shl64I .rdx 3, .call "fn_memcpy",
    popR .r13, popR .r12, popR .rbx,
    mov64R .rax .r12, shl64I .rax 6, add64R .rbx .rax, -- layerOff += layerCnt * 64
    shr64I .r12 1,                                     -- layerCnt >>= 1
    add64I .r13 1,                                     -- lv++
    .jmp "fn_eop_lv",
    .label "fn_eop_fin",
    ld64 .rcx (mkAddr .rsp 40),     -- sibCountPtr
    ld64 .rax (mkAddr .rsp 48),     -- sibCount
    st64 (mkAddr .rcx 0) .rax,
    ld64 .rax (mkAddr .rsp 0),      -- return newOutCursorPtr
    add64I .rsp 64,
    popR .r13, popR .r12, popR .rbx, retI ]

-- 5.13 Top-Level Multi-Threaded `cx_worker(rdi = region, rsi = nThreads, rdx = tid, rcx = zkFlag)`
private def fnWorkerP1 : List AsmItem :=
  -- Local stack frame (80 B, 16B-aligned after 6 pushes + 8B ret + sub rsp, 88):
  --   [rsp+0]  = rIdx (FRI round index)
  --   [rsp+8]  = curH
  --   [rsp+16] = nextH
  --   [rsp+24] = nextN
  --   [rsp+32] = outCursor
  --   [rsp+40] = scratch0
  --   [rsp+48] = scratch1
  --   [rsp+56] = scratch2
  --   [rsp+64] = scratch3
  [ pushR .rbx, pushR .rbp, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    sub64I .rsp 88,
    mov64R .rbp .rdi,               -- rbp = thread-private heap
    mov64I .r14 proverSharedArenaBase,
    mov64I .r15 rodataBase,
    st64 (mkAddr .rbp regNThreads) .rsi,
    st64 (mkAddr .rbp regTid)      .rdx,
    -- Normalize zkFlag to {0, 1}
    xor32R .rax .rax,
    test64R .rcx .rcx,
    .jcc ccE "wk_zk0",
    mov64I .rax 1,
    .label "wk_zk0",
    st64 (mkAddr .rbp regZkFlag) .rax,
    xor32R .r8 .r8,
    st64 (mkAddr .rbp regBarrierGen) .r8,
    -- Initialize per-thread mode constants (logDeg, logH, domN, numRounds, domain init ptrs)
    test64R .rax .rax,
    .jcc ccNE "wk_cfg_zk",
    mov64I .rax 4, st64 (mkAddr .rbp regLogDeg) .rax,
    mov64I .rax 7, st64 (mkAddr .rbp regLogH) .rax,
    mov64I .rax 128, st64 (mkAddr .rbp regDomN) .rax,
    mov64I .rax 3, st64 (mkAddr .rbp regNumRounds) .rax,
    lea64 .rax (mkAddr .r15 roB2V7LeafOff), st64 (mkAddr .rbp regLeafInitPtr) .rax,
    lea64 .rax (mkAddr .r15 roB2V7CompOff), st64 (mkAddr .rbp regCompInitPtr) .rax,
    lea64 .rax (mkAddr .r15 roB2V7AbsOff),  st64 (mkAddr .rbp regAbsInitPtr) .rax,
    lea64 .rax (mkAddr .r15 roB2V7SqzOff),  st64 (mkAddr .rbp regSqzInitPtr) .rax,
    .jmp "wk_p0",
    .label "wk_cfg_zk",
    -- P1-2 fail-closed check on ALL threads before first barrier:
    -- require non-zero 32-byte seed prefix at [ctrlBase + proverSeedOff .. +32)!
    mov64I .r9 (ctrlBase + proverSeedOff),
    ld64 .r10 (mkAddr .r9 0), ld64 .r11 (mkAddr .r9 8), or64R .r10 .r11,
    ld64 .r11 (mkAddr .r9 16), or64R .r10 .r11,
    ld64 .r11 (mkAddr .r9 24), or64R .r10 .r11,
    test64R .r10 .r10, .jcc ccE "wk_fail_closed",
    mov64I .rax 5, st64 (mkAddr .rbp regLogDeg) .rax,
    mov64I .rax 8, st64 (mkAddr .rbp regLogH) .rax,
    mov64I .rax 256, st64 (mkAddr .rbp regDomN) .rax,
    mov64I .rax 4, st64 (mkAddr .rbp regNumRounds) .rax,
    lea64 .rax (mkAddr .r15 roB2V7ZkLeafOff), st64 (mkAddr .rbp regLeafInitPtr) .rax,
    lea64 .rax (mkAddr .r15 roB2V7ZkCompOff), st64 (mkAddr .rbp regCompInitPtr) .rax,
    lea64 .rax (mkAddr .r15 roB2V7ZkAbsOff),  st64 (mkAddr .rbp regAbsInitPtr) .rax,
    lea64 .rax (mkAddr .r15 roB2V7ZkSqzOff),  st64 (mkAddr .rbp regSqzInitPtr) .rax,

    -- ===== PHASE 0 (tid == 0): Harvest ProverShell 64 B Seed + Optional ZK Blinding & Input Salt Seed =====
    .label "wk_p0",
    ld64 .rax (mkAddr .rbp regTid),
    test64R .rax .rax,
    .jcc ccNE "wk_b0",
    -- Copy 64 B seed from [ctrlBase + proverSeedOff] -> [r14 + arSeed64]
    lea64 .rdi (mkAddr .r14 arSeed64),
    mov64I .rsi (ctrlBase + proverSeedOff),
    mov64I .rdx 64,
    .call "fn_memcpy",
    ld64 .rax (mkAddr .rbp regZkFlag),
    test64R .rax .rax,
    .jcc ccNE "wk_p0_zk",
    -- Transparent v7: copy 4 × 16 coeffs from rodata -> arPolyCoeffs[c]
    xor32R .rbx .rbx,
    .label "wk_p0_tcol",
    cmp64I .rbx friWidth, .jcc ccAE "wk_b0",
    mov64R .rdi .rbx, shl64I .rdi 8, lea64 .rdi (mkAddr .r14 arPolyCoeffs (some .rdi) .one),
    mov64R .rsi .rbx, shl64I .rsi 7, lea64 .rsi (mkAddr .r15 roPolyCoeffsOff (some .rsi) .one),
    mov64I .rdx 128, .call "fn_memcpy",
    add64I .rbx 1, .jmp "wk_p0_tcol",
    -- Hiding v7-zk: init Csprng(seed64), draw 4 × 16 Goldilocks blinding coeffs, blind polynomials, draw input saltSeed32
    .label "wk_p0_zk",
    -- Defense-in-depth P1-2 check on copied 32-byte seed prefix at [r14 + arSeed64 .. +32)
    ld64 .r10 (mkAddr .r14 arSeed64), ld64 .r11 (mkAddr .r14 (arSeed64 + 8)), or64R .r10 .r11,
    ld64 .r11 (mkAddr .r14 (arSeed64 + 16)), or64R .r10 .r11,
    ld64 .r11 (mkAddr .r14 (arSeed64 + 24)), or64R .r10 .r11,
    test64R .r10 .r10, .jcc ccE "wk_fail_closed",
    .call "fn_csprngInit",
    xor32R .rbx .rbx,               -- c = 0..3
    .label "wk_p0_zcol",
    cmp64I .rbx friWidth, .jcc ccAE "wk_p0_zsalt",
    xor32R .r12 .r12,               -- i = 0..15
    .label "wk_p0_zi",
    cmp64I .r12 16, .jcc ccAE "wk_p0_zcn",
    .call "fn_csprngNextGl",        -- rax = b[i]
    mov64R .r13 .rax,               -- save b[i]
    mov64R .rcx .rbx, shl64I .rcx 7, lea64 .rcx (mkAddr .r15 roPolyCoeffsOff (some .rcx) .one),
    ld64 .rdi (mkAddr .rcx 0 (some .r12) .eight), -- P_c[i]
    mov64R .rsi .r13,
    .call "fn_glSub",               -- P_c[i] - b[i]
    mov64R .rcx .rbx, shl64I .rcx 8, lea64 .rcx (mkAddr .r14 arPolyCoeffs (some .rcx) .one),
    st64 (mkAddr .rcx 0 (some .r12) .eight) .rax,
    st64 (mkAddr .rcx 128 (some .r12) .eight) .r13, -- hi half = b[i]
    add64I .r12 1, .jmp "wk_p0_zi",
    .label "wk_p0_zcn",
    add64I .rbx 1, .jmp "wk_p0_zcol",
    .label "wk_p0_zsalt",
    .call "fn_drawSaltH1",

    .label "wk_b0",
    .call "fn_nextBarrier",

    -- ===== PHASE 1 (ALL nThreads): Parallel Coset LDE via `goldilocks_butterfly_8way_zmm` + OOD Eval =====
    ld64 .rbx (mkAddr .rbp regTid), -- c = tid; c < 4; c += nThreads
    .label "wk_p1_col",
    cmp64I .rbx friWidth, .jcc ccAE "wk_b1",
    -- scaleByShiftAndPad -> arColLde + c * 2048
    mov64R .r12 .rbx, shl64I .r12 11, lea64 .r12 (mkAddr .r14 arColLde (some .r12) .one),
    mov64R .rdi .r12, ld64 .rsi (mkAddr .rbp regDomN), shl64I .rsi 3, .call "fn_memzero",
    ld64 .rcx (mkAddr .rbp regLogDeg), mov64I .r13 1, shl64CL .r13, -- degLen = 16 or 32
    mov64R .rax .rbx, shl64I .rax 8, lea64 .rax (mkAddr .r14 arPolyCoeffs (some .rax) .one),
    st64 (mkAddr .rsp 40) .rax,     -- coeffsPtr
    xor32R .r8 .r8,
    .label "wk_p1_sc",
    cmp64R .r8 .r13, .jcc ccAE "wk_p1_ntt",
    pushR .r8,
    ld64 .rax (mkAddr .rsp 48),     -- coeffsPtr (+8)
    ld64 .rdi (mkAddr .rax 0 (some .r8) .eight),
    ld64 .rsi (mkAddr .r15 roShiftPowsOff (some .r8) .eight),
    .call "fn_glMul",
    popR .r8,
    st64 (mkAddr .r12 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "wk_p1_sc",
    .label "wk_p1_ntt",
    mov64R .rdi .r12, ld64 .rsi (mkAddr .rbp regLogH), .call "fn_bitRevPermute",
    mov64R .rdi .r12, ld64 .rsi (mkAddr .rbp regLogH), lea64 .rdx (mkAddr .r15 roFwdTwiddlesOff),
    .call "fn_nttDitCore",          -- executes `goldilocks_butterfly_8way_zmm` on stages 3..logH-1!
    mov64R .rdi .r12, ld64 .rsi (mkAddr .rbp regLogH), .call "fn_bitRevPermute",
    -- Evaluate P_c(z0) and P_c(z1)
    imul64I .rdi .rbx 40, lea64 .rdi (mkAddr .r14 arClaimedVals (some .rdi) .one),
    ld64 .rsi (mkAddr .rsp 40), mov64R .rdx .r13, lea64 .rcx (mkAddr .r15 roOpenPointsOff),
    .call "fn_evalBasePolyFp5",
    imul64I .rdi .rbx 40, lea64 .rdi (mkAddr .r14 (arClaimedVals + 160) (some .rdi) .one),
    ld64 .rsi (mkAddr .rsp 40), mov64R .rdx .r13, lea64 .rcx (mkAddr .r15 (roOpenPointsOff + 40)),
    .call "fn_evalBasePolyFp5",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax,
    .jmp "wk_p1_col",

    .label "wk_b1",
    .call "fn_nextBarrier",

    -- ===== PHASE 2 (ALL nThreads): Parallel Row Transpose + 8-Way Salts + 8-Way Input Merkle Leaves =====
    ld64 .rbx (mkAddr .rbp regTid), -- g = tid; g < domN / 8; g += nThreads
    ld64 .r12 (mkAddr .rbp regDomN), shr64I .r12 3, -- numGroups8 (16 or 32)
    .label "wk_p2_grp",
    cmp64R .rbx .r12, .jcc ccAE "wk_b2",
    -- Transpose 8 rows r = 8*g .. 8*g+7 from arColLde[0..3][r] -> arBaseMat[r][0..3]
    mov64R .r13 .rbx, shl64I .r13 3, -- startRow = 8 * g
    xor32R .rcx .rcx,
    .label "wk_p2_tr",
    cmp64I .rcx 8, .jcc ccAE "wk_p2_hash",
    mov64R .rdx .r13, add64R .rdx .rcx, -- r
    mov64R .r8 .rdx, shl64I .r8 5,      -- r * 32
    lea64 .r9 (mkAddr .r14 arBaseMat (some .r8) .one),
    ld64 .rax (mkAddr .r14 (arColLde + 0)    (some .rdx) .eight), st64 (mkAddr .r9 0)  .rax,
    ld64 .rax (mkAddr .r14 (arColLde + 2048) (some .rdx) .eight), st64 (mkAddr .r9 8)  .rax,
    ld64 .rax (mkAddr .r14 (arColLde + 4096) (some .rdx) .eight), st64 (mkAddr .r9 16) .rax,
    ld64 .rax (mkAddr .r14 (arColLde + 6144) (some .rdx) .eight), st64 (mkAddr .r9 24) .rax,
    add64I .rcx 1, .jmp "wk_p2_tr",
    .label "wk_p2_hash",
    xor32R .rcx .rcx,               -- saltsPtr = 0 if transparent
    ld64 .rax (mkAddr .rbp regZkFlag),
    test64R .rax .rax,
    .jcc ccE "wk_p2_call",
    -- Derive 8 × 64 B input leaf salts via `blake2b512_compress_8way_zmm`
    lea64 .rdi (mkAddr .r14 arCurSaltH1),
    ld64 .rsi (mkAddr .rbp regDomN),
    mov64R .rdx .r13,               -- startRow
    mov64R .rcx .r13, shl64I .rcx 6, lea64 .rcx (mkAddr .r14 arInputSalts (some .rcx) .one),
    pushR .rcx,
    .call "fn_deriveLeafSalts8Way",
    popR .rcx,
    .label "wk_p2_call",
    ld64 .rdi (mkAddr .rbp regLeafInitPtr),
    mov64R .rsi .r13, shl64I .rsi 5, lea64 .rsi (mkAddr .r14 arBaseMat (some .rsi) .one),
    mov64I .rdx 32,
    mov64R .r8 .r13, shl64I .r8 6, lea64 .r8 (mkAddr .r14 arInputTree (some .r8) .one),
    .call "fn_b2bHashFixedLen8Way",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax,
    .jmp "wk_p2_grp",

    .label "wk_b2",
    .call "fn_nextBarrier" ]

private def fnWorkerP2 : List AsmItem :=
  [ -- ===== PHASE 3 (ALL nThreads): Parallel 8-Way Input Merkle Tree Internal Layers =====
    lea64 .rdi (mkAddr .r14 arInputTree),
    ld64 .rsi (mkAddr .rbp regLogH),
    .call "fn_buildMerkleInternalPar", -- rax = inputRootOff inside arInputTree
    st64 (mkAddr .rsp 40) .rax,

    -- ===== PHASE 4a (tid == 0): Fiat-Shamir Transcript + TensorSchedule =====
    ld64 .rax (mkAddr .rbp regTid),
    test64R .rax .rax,
    .jcc ccNE "wk_b4a",
    -- Init V7Challenger from roChalInitV7 / roChalInitV7Zk
    lea64 .rdi (mkAddr .r14 arChalState),
    ld64 .rax (mkAddr .rbp regZkFlag),
    test64R .rax .rax, .jcc ccNE "wk_ch_zk",
    lea64 .rsi (mkAddr .r15 roChalInitV7Off), .jmp "wk_ch_cp",
    .label "wk_ch_zk",
    lea64 .rsi (mkAddr .r15 roChalInitV7ZkOff),
    .label "wk_ch_cp",
    mov64I .rdx 64, .call "fn_memcpy",
    xor32R .rax .rax,
    st64 (mkAddr .r14 arChalRound) .rax,
    st64 (mkAddr .r14 arChalPendLen) .rax,
    st64 (mkAddr .r14 arChalSqzCtr) .rax,
    mov64I .rax 8, st64 (mkAddr .r14 arChalOutPos) .rax,
    -- Observe inputRoot (64 B), z0 (40 B), z1 (40 B), claimedVals (320 B)
    ld64 .rdi (mkAddr .rsp 40), lea64 .rdi (mkAddr .r14 arInputTree (some .rdi) .one),
    mov64I .rsi 64, .call "fn_chalObserve",
    lea64 .rdi (mkAddr .r15 roOpenPointsOff), mov64I .rsi 80, .call "fn_chalObserve",
    lea64 .rdi (mkAddr .r14 arClaimedVals), mov64I .rsi 320, .call "fn_chalObserve",
    -- Sample TensorSchedule: colW = [1, r0, r1, r0*r1], openW = [1, s0]
    lea64 .rdi (mkAddr .r14 arColWeights), mov64I .rsi 160, .call "fn_memzero",
    mov64I .rax 1, st64 (mkAddr .r14 arColWeights) .rax,
    lea64 .rdi (mkAddr .r14 (arColWeights + 40)), .call "fn_chalSampleExt5", -- r0
    lea64 .rdi (mkAddr .r14 (arColWeights + 80)), .call "fn_chalSampleExt5", -- r1
    lea64 .rdi (mkAddr .r14 (arColWeights + 120)),
    lea64 .rsi (mkAddr .r14 (arColWeights + 40)),
    lea64 .rdx (mkAddr .r14 (arColWeights + 80)),
    .call "fn_ext5Mul",             -- r0 * r1
    lea64 .rdi (mkAddr .r14 arOpenWeights), mov64I .rsi 80, .call "fn_memzero",
    mov64I .rax 1, st64 (mkAddr .r14 arOpenWeights) .rax,
    lea64 .rdi (mkAddr .r14 (arOpenWeights + 40)), .call "fn_chalSampleExt5", -- s0
    -- Precompute claimedDot[0] and claimedDot[1]
    lea64 .rdi (mkAddr .r14 arClaimedDot), mov64I .rsi 80, .call "fn_memzero",
    xor32R .rbx .rbx,               -- p = 0..1
    .label "wk_cd_p",
    cmp64I .rbx 2, .jcc ccAE "wk_b4a",
    xor32R .r12 .r12,               -- c = 0..3
    .label "wk_cd_c",
    cmp64I .r12 friWidth, .jcc ccAE "wk_cd_pn",
    lea64 .rdi (mkAddr .rbp regTmp0),
    imul64I .rsi .r12 40, lea64 .rsi (mkAddr .r14 arColWeights (some .rsi) .one),
    imul64I .rdx .rbx 160, imul64I .rax .r12 40, add64R .rdx .rax,
    lea64 .rdx (mkAddr .r14 arClaimedVals (some .rdx) .one),
    .call "fn_ext5Mul",
    imul64I .rdi .rbx 40, lea64 .rdi (mkAddr .r14 arClaimedDot (some .rdi) .one),
    mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0),
    .call "fn_ext5Add",
    add64I .r12 1, .jmp "wk_cd_c",
    .label "wk_cd_pn",
    add64I .rbx 1, .jmp "wk_cd_p",

    .label "wk_b4a",
    .call "fn_nextBarrier",

    -- ===== PHASE 4b (ALL nThreads): Parallel Tensor-Batched Reduced Opening =====
    ld64 .rbx (mkAddr .rbp regTid), -- idx = tid; idx < domN; idx += nThreads
    ld64 .r12 (mkAddr .rbp regDomN),
    .label "wk_ro_loop",
    cmp64R .rbx .r12, .jcc ccAE "wk_b4b",
    -- Compute x = COSET_SHIFT * ω_8[reverseBitsLen(idx, logH) << (8 - logH)]
    mov64R .rdi .rbx, ld64 .rsi (mkAddr .rbp regLogH), .call "fn_reverseBits",
    mov64I .rcx 8, ld64 .rdx (mkAddr .rbp regLogH), sub64R .rcx .rdx,
    shl64CL .rax,
    ld64 .rdi (mkAddr .r15 roOmega8Off (some .rax) .eight),
    mov64I .rsi friCosetShift.toNat,
    .call "fn_glMul",
    st64 (mkAddr .rsp 48) .rax,     -- x
    -- openedDot in regTmp0 (40 B)
    lea64 .rdi (mkAddr .rbp regTmp0), mov64I .rsi 40, .call "fn_memzero",
    xor32R .r13 .r13,               -- c = 0..3
    .label "wk_ro_c",
    cmp64I .r13 friWidth, .jcc ccAE "wk_ro_terms",
    lea64 .rdi (mkAddr .rbp regTmp1),
    imul64I .rsi .r13 40, lea64 .rsi (mkAddr .r14 arColWeights (some .rsi) .one),
    mov64R .rax .rbx, shl64I .rax 5, lea64 .rax (mkAddr .r14 arBaseMat (some .rax) .one),
    ld64 .rdx (mkAddr .rax 0 (some .r13) .eight),
    .call "fn_ext5ScaleBase",
    lea64 .rdi (mkAddr .rbp regTmp0), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp1),
    .call "fn_ext5Add",
    add64I .r13 1, .jmp "wk_ro_c",
    .label "wk_ro_terms",
    -- Accumulate p = 0, 1 into arFriCur[idx]
    imul64I .rdi .rbx 40, lea64 .rdi (mkAddr .r14 arFriCur (some .rdi) .one),
    st64 (mkAddr .rsp 56) .rdi,
    mov64I .rsi 40, .call "fn_memzero",
    xor32R .r13 .r13,               -- p = 0..1
    .label "wk_ro_p",
    cmp64I .r13 2, .jcc ccAE "wk_ro_next",
    -- regTmp1[0..40) = claimedDot[p] - openedDot
    lea64 .rdi (mkAddr .rbp regTmp1),
    imul64I .rsi .r13 40, lea64 .rsi (mkAddr .r14 arClaimedDot (some .rsi) .one),
    lea64 .rdx (mkAddr .rbp regTmp0),
    .call "fn_ext5Sub",
    -- regTmp1[0..40) *= openWeights[p]
    lea64 .rdi (mkAddr .rbp regTmp1), mov64R .rsi .rdi,
    imul64I .rdx .r13 40, lea64 .rdx (mkAddr .r14 arOpenWeights (some .rdx) .one),
    .call "fn_ext5Mul",
    -- regTmp1[40..80) = z_p - x
    lea64 .rdi (mkAddr .rbp (regTmp1 + 40)),
    imul64I .rsi .r13 40, lea64 .rsi (mkAddr .r15 roOpenPointsOff (some .rsi) .one),
    mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rdi (mkAddr .rbp (regTmp1 + 40)),
    ld64 .rsi (mkAddr .rsp 48),     -- x
    .call "fn_glSub",
    st64 (mkAddr .rbp (regTmp1 + 40)) .rax,
    -- regTmp1[80..120) = inv(z_p - x)
    lea64 .rdi (mkAddr .rbp (regTmp1 + 80)),
    lea64 .rsi (mkAddr .rbp (regTmp1 + 40)),
    .call "fn_ext5Inv",
    -- regTmp1[0..40) *= inv(z_p - x)
    lea64 .rdi (mkAddr .rbp regTmp1), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp (regTmp1 + 80)),
    .call "fn_ext5Mul",
    -- arFriCur[idx] += term
    ld64 .rdi (mkAddr .rsp 56), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp1),
    .call "fn_ext5Add",
    add64I .r13 1, .jmp "wk_ro_p",
    .label "wk_ro_next",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax,
    .jmp "wk_ro_loop",

    .label "wk_b4b",
    .call "fn_nextBarrier" ]

private def fnWorkerP3 : List AsmItem :=
  [ -- ===== PHASE 4c (ALL nThreads): Multi-Round FRI Commit & Parallel Binary Folding =====
    xor32R .rax .rax, st64 (mkAddr .rsp 0) .rax, -- rIdx = 0
    .label "wk_fr_loop",
    ld64 .rax (mkAddr .rsp 0),
    ld64 .rcx (mkAddr .rbp regNumRounds),
    cmp64R .rax .rcx, .jcc ccAE "wk_p5",
    ld64 .rcx (mkAddr .rbp regLogH), sub64R .rcx .rax, -- curH = logH - rIdx
    st64 (mkAddr .rsp 8) .rcx,
    sub64I .rcx 1,                  -- nextH = curH - 1
    st64 (mkAddr .rsp 16) .rcx,
    mov64I .rdx 1, shl64CL .rdx,    -- nextN = 1 << nextH (128, 64, 32, 16)
    st64 (mkAddr .rsp 24) .rdx,
    -- tid == 0: draw round salt seed (if ZK) + snapshot arFriCur -> arRoundEvals[rIdx]
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_fr_b0",
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_fr_snap",
    .call "fn_drawSaltH1",
    .label "wk_fr_snap",
    ld64 .rax (mkAddr .rsp 0), imul64I .rdi .rax arRoundEvalsStride,
    lea64 .rdi (mkAddr .r14 arRoundEvals (some .rdi) .one),
    lea64 .rsi (mkAddr .r14 arFriCur),
    ld64 .rdx (mkAddr .rsp 24), imul64I .rdx .rdx 80, -- 2 * nextN * 40 B
    .call "fn_memcpy",
    .label "wk_fr_b0",
    .call "fn_nextBarrier",
    -- Parallel 8-way FRI round leaf hashing (each row = 2 × Fp5 = 80 B, + 64 B salt if ZK = 144 B!)
    ld64 .rbx (mkAddr .rbp regTid),
    ld64 .r12 (mkAddr .rsp 24), shr64I .r12 3, -- nextN / 8 (16, 8, 4, 2)
    .label "wk_fr_lg",
    cmp64R .rbx .r12, .jcc ccAE "wk_fr_b1",
    mov64R .r13 .rbx, shl64I .r13 3, -- startRow = 8 * g
    xor32R .rcx .rcx,
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_fr_lhash",
    ld64 .rax (mkAddr .rsp 0), imul64I .rcx .rax arRoundSaltsStride,
    mov64R .rdx .r13, shl64I .rdx 6, add64R .rcx .rdx,
    lea64 .rcx (mkAddr .r14 arRoundSalts (some .rcx) .one),
    pushR .rcx,
    lea64 .rdi (mkAddr .r14 arCurSaltH1),
    ld64 .rsi (mkAddr .rsp 32),     -- nextN (24 + 8)
    mov64R .rdx .r13,
    .call "fn_deriveLeafSalts8Way",
    popR .rcx,
    .label "wk_fr_lhash",
    ld64 .rdi (mkAddr .rbp regLeafInitPtr),
    imul64I .rsi .r13 80, lea64 .rsi (mkAddr .r14 arFriCur (some .rsi) .one),
    mov64I .rdx 80,
    ld64 .rax (mkAddr .rsp 0), imul64I .r8 .rax arRoundTreesStride,
    mov64R .r9 .r13, shl64I .r9 6, add64R .r8 .r9,
    lea64 .r8 (mkAddr .r14 arRoundTrees (some .r8) .one),
    .call "fn_b2bHashFixedLen8Way",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax,
    .jmp "wk_fr_lg",
    .label "wk_fr_b1",
    .call "fn_nextBarrier",
    -- Parallel 8-way FRI round Merkle internal layers
    ld64 .rax (mkAddr .rsp 0), imul64I .rdi .rax arRoundTreesStride,
    lea64 .rdi (mkAddr .r14 arRoundTrees (some .rdi) .one),
    ld64 .rsi (mkAddr .rsp 16),     -- nextH
    .call "fn_buildMerkleInternalPar", -- rax = root offset inside round tree
    st64 (mkAddr .rsp 48) .rax,
    -- tid == 0: store roundRoot, observe in challenger, sample folding challenge beta
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_fr_b2",
    ld64 .rax (mkAddr .rsp 0),
    mov64R .rdi .rax, shl64I .rdi 6, lea64 .rdi (mkAddr .r14 arRoundRoots (some .rdi) .one),
    imul64I .rsi .rax arRoundTreesStride, ld64 .rcx (mkAddr .rsp 48), add64R .rsi .rcx,
    lea64 .rsi (mkAddr .r14 arRoundTrees (some .rsi) .one),
    mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rax (mkAddr .rsp 0), shl64I .rax 6, lea64 .rdi (mkAddr .r14 arRoundRoots (some .rax) .one),
    mov64I .rsi 64, .call "fn_chalObserve",
    lea64 .rdi (mkAddr .r14 arCurBeta), .call "fn_chalSampleExt5",
    .label "wk_fr_b2",
    .call "fn_nextBarrier",
    -- Parallel binary FRI folding pass across ALL nThreads: k = tid; k < nextN; k += nThreads
    ld64 .rbx (mkAddr .rbp regTid),
    ld64 .r12 (mkAddr .rsp 24),     -- nextN
    .label "wk_fold_k",
    cmp64R .rbx .r12, .jcc ccAE "wk_fr_b3",
    mov64R .rdi .rbx, ld64 .rsi (mkAddr .rsp 16), .call "fn_reverseBits", -- rev
    mov64I .rcx 8, ld64 .rdx (mkAddr .rsp 8), sub64R .rcx .rdx, -- 8 - curH
    shl64CL .rax,                   -- scaledRev = rev << (8 - curH)
    st64 (mkAddr .rsp 56) .rax,
    ld64 .r13 (mkAddr .r15 roOmega8Off (some .rax) .eight), -- x
    ld64 .rdi (mkAddr .r15 (roGlConstsOff + 24)),           -- invNeg2
    ld64 .rsi (mkAddr .r15 roOmega8InvOff (some .rax) .eight), -- x^-1
    .call "fn_glMul",
    st64 (mkAddr .rsp 64) .rax,     -- invNeg2x
    -- regTmp0[0..40) = beta - x
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arCurBeta), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rdi (mkAddr .rbp regTmp0), mov64R .rsi .r13, .call "fn_glSub",
    st64 (mkAddr .rbp regTmp0) .rax,
    -- regTmp1[0..40) = e1 - e0
    imul64I .rax .rbx 80,           -- 2*k * 40
    lea64 .rdx (mkAddr .r14 arFriCur (some .rax) .one),      -- e0
    lea64 .rsi (mkAddr .r14 (arFriCur + 40) (some .rax) .one), -- e1
    lea64 .rdi (mkAddr .rbp regTmp1),
    .call "fn_ext5Sub",
    -- regTmp0 = (beta - x) * (e1 - e0)
    lea64 .rdi (mkAddr .rbp regTmp0), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp1),
    .call "fn_ext5Mul",
    -- regTmp0 = scaleBase(invNeg2x, regTmp0)
    lea64 .rdi (mkAddr .rbp regTmp0), mov64R .rsi .rdi, ld64 .rdx (mkAddr .rsp 64),
    .call "fn_ext5ScaleBase",
    -- arFriNext[k] = e0 + regTmp0
    imul64I .rdi .rbx 40, lea64 .rdi (mkAddr .r14 arFriNext (some .rdi) .one),
    imul64I .rsi .rbx 80, lea64 .rsi (mkAddr .r14 arFriCur (some .rsi) .one),
    lea64 .rdx (mkAddr .rbp regTmp0),
    .call "fn_ext5Add",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax,
    .jmp "wk_fold_k",
    .label "wk_fr_b3",
    .call "fn_nextBarrier",
    -- tid == 0 copies arFriNext[0..nextN) -> arFriCur
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_fr_b4",
    lea64 .rdi (mkAddr .r14 arFriCur), lea64 .rsi (mkAddr .r14 arFriNext),
    ld64 .rdx (mkAddr .rsp 24), imul64I .rdx .rdx 40, .call "fn_memcpy",
    .label "wk_fr_b4",
    .call "fn_nextBarrier",
    ld64 .rax (mkAddr .rsp 0), add64I .rax 1, st64 (mkAddr .rsp 0) .rax,
    .jmp "wk_fr_loop" ]

private def fnWorkerP4 : List AsmItem :=
  [ -- ===== PHASE 5 (tid == 0): Final Poly INTT (AVX-512) + 8-Way PoW Grinding + Queries + WireV7 Output =====
    .label "wk_p5",
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_exit",
    -- ext5InttBitRev on arFriCur[0..15] (logFinalHeight = 4): 5 coords × nttDitCore(invTwiddles, 4) * inv16
    xor32R .rbx .rbx,               -- coord c = 0..4
    .label "wk_fp_c",
    cmp64I .rbx 5, .jcc ccAE "wk_fp_obs",
    xor32R .r12 .r12,
    .label "wk_fp_ld",
    cmp64I .r12 16, .jcc ccAE "wk_fp_intt",
    imul64I .rax .r12 40, lea64 .rax (mkAddr .r14 arFriCur (some .rax) .one),
    ld64 .rcx (mkAddr .rax 0 (some .rbx) .eight),
    st64 (mkAddr .rbp regFinalCol (some .r12) .eight) .rcx,
    add64I .r12 1, .jmp "wk_fp_ld",
    .label "wk_fp_intt",
    lea64 .rdi (mkAddr .rbp regFinalCol), mov64I .rsi 4, lea64 .rdx (mkAddr .r15 roInvTwiddlesOff),
    .call "fn_nttDitCore",          -- executes `goldilocks_butterfly_8way_zmm` on stage 3 (half=8)!
    -- Store first 2 coeffs scaled by inv16 into arFinalPoly[0..1].c[rbx]
    ld64 .rdi (mkAddr .rbp regFinalCol), ld64 .rsi (mkAddr .r15 (roGlConstsOff + 32)), .call "fn_glMul",
    st64 (mkAddr .r14 arFinalPoly (some .rbx) .eight) .rax,
    ld64 .rdi (mkAddr .rbp (regFinalCol + 8)), ld64 .rsi (mkAddr .r15 (roGlConstsOff + 32)), .call "fn_glMul",
    st64 (mkAddr .r14 (arFinalPoly + 40) (some .rbx) .eight) .rax,
    add64I .rbx 1, .jmp "wk_fp_c",
    -- Observe finalMessageMulti: finalPoly[0..1] (80 B) + numRounds copies of 1_u64
    .label "wk_fp_obs",
    lea64 .rdi (mkAddr .r14 arFinalPoly), mov64I .rsi 80, .call "fn_chalObserve",
    xor32R .rbx .rbx,
    .label "wk_fp_ar",
    ld64 .rcx (mkAddr .rbp regNumRounds),
    cmp64R .rbx .rcx, .jcc ccAE "wk_pow",
    mov64I .rdi 1, .call "fn_chalObserveU64",
    add64I .rbx 1, .jmp "wk_fp_ar",
    -- 8-way AVX-512 PoW grinding (8 bits)
    .label "wk_pow",
    mov64I .rdi friQueryPowBits, .call "fn_grindPow8Way",
    st64 (mkAddr .r14 arQueryPowWit) .rax,
    -- Sample 16 query indices (low logH bits)
    xor32R .rbx .rbx,
    .label "wk_q_loop",
    cmp64I .rbx friNumQueries, .jcc ccAE "wk_ser",
    .call "fn_chalSampleU64",
    ld64 .rcx (mkAddr .rbp regLogH),
    mov64I .rdx 1, shl64CL .rdx, sub64I .rdx 1,
    and64R .rax .rdx,
    st64 (mkAddr .r14 arQueryIndices (some .rbx) .eight) .rax,
    add64I .rbx 1, .jmp "wk_q_loop",

    -- ===== SERIALIZE 384 B CLAIMS HEADER || WIRE-V7 PROOF TO arOutBuf =====
    .label "wk_ser",
    lea64 .r12 (mkAddr .r14 arOutBuf), -- r12 = outCursor
    -- 1. Claims header: inputRoot (64 B) || claimedVals (320 B)
    mov64R .rdi .r12,
    ld64 .rsi (mkAddr .rsp 40), lea64 .rsi (mkAddr .r14 arInputTree (some .rsi) .one),
    mov64I .rdx 64, .call "fn_memcpy", add64I .r12 64,
    mov64R .rdi .r12, lea64 .rsi (mkAddr .r14 arClaimedVals), mov64I .rdx 320, .call "fn_memcpy", add64I .r12 320,
    -- 2. WireV7 4-byte magic: [0xF9, zk ? 0x02 : 0x00, 0x00, 0x06]
    mov32I .rax 0x060000F9,
    ld64 .rcx (mkAddr .rbp regZkFlag), test64R .rcx .rcx, .jcc ccE "wk_m_st",
    mov32I .rax 0x060002F9,
    .label "wk_m_st",
    st32 (mkAddr .r12 0) .rax, add64I .r12 4,
    -- 3. commitPhaseCommits: vec cap1_64
    ld64 .r13 (mkAddr .rbp regNumRounds),
    st64 (mkAddr .r12 0) .r13, add64I .r12 8,
    xor32R .rbx .rbx,
    .label "wk_ser_cc",
    cmp64R .rbx .r13, .jcc ccAE "wk_ser_cp",
    mov64I .rax 1, st64 (mkAddr .r12 0) .rax, add64I .r12 8,
    mov64R .rdi .r12, mov64R .rsi .rbx, shl64I .rsi 6,
    lea64 .rsi (mkAddr .r14 arRoundRoots (some .rsi) .one),
    mov64I .rdx 64, .call "fn_memcpy", add64I .r12 64,
    add64I .rbx 1, .jmp "wk_ser_cc",
    -- 4. commitPowWitnesses: vec felt (numRounds zeros)
    .label "wk_ser_cp",
    st64 (mkAddr .r12 0) .r13, add64I .r12 8,
    xor32R .rbx .rbx,
    .label "wk_ser_cpl",
    cmp64R .rbx .r13, .jcc ccAE "wk_ser_in",
    xor32R .rax .rax, st64 (mkAddr .r12 0) .rax, add64I .r12 8,
    add64I .rbx 1, .jmp "wk_ser_cpl",
    -- 5. inputOpenings: 1 batch
    .label "wk_ser_in",
    mov64I .rax 1, st64 (mkAddr .r12 0) .rax, add64I .r12 8,
    mov64I .rax friNumQueries, st64 (mkAddr .r12 0) .rax, add64I .r12 8,
    xor32R .rbx .rbx,
    .label "wk_ser_iq",
    cmp64I .rbx friNumQueries, .jcc ccAE "wk_ser_ip",
    mov64I .rax 1, st64 (mkAddr .r12 0) .rax, add64I .r12 8,
    mov64I .rax friWidth, st64 (mkAddr .r12 0) .rax, add64I .r12 8,
    ld64 .rsi (mkAddr .r14 arQueryIndices (some .rbx) .eight), shl64I .rsi 5,
    lea64 .rsi (mkAddr .r14 arBaseMat (some .rsi) .one),
    mov64R .rdi .r12, mov64I .rdx 32, .call "fn_memcpy", add64I .r12 32,
    add64I .rbx 1, .jmp "wk_ser_iq",
    .label "wk_ser_ip",
    mov64R .rdi .r12,
    lea64 .rsi (mkAddr .r14 arInputTree),
    xor32R .rdx .rdx,
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_ser_ip0",
    lea64 .rdx (mkAddr .r14 arInputSalts),
    .label "wk_ser_ip0",
    ld64 .rcx (mkAddr .rbp regLogH),
    xor32R .r8 .r8,                 -- shiftAmt = 0
    .call "fn_emitOpeningProof",
    mov64R .r12 .rax,
    -- 6. commitPhaseOpenings: numRounds steps
    ld64 .rax (mkAddr .rbp regNumRounds),
    st64 (mkAddr .r12 0) .rax, add64I .r12 8,
    xor32R .rax .rax, st64 (mkAddr .rsp 0) .rax, -- rIdx = 0
    .label "wk_ser_rl",
    ld64 .rax (mkAddr .rsp 0),
    ld64 .rcx (mkAddr .rbp regNumRounds),
    cmp64R .rax .rcx, .jcc ccAE "wk_ser_fp",
    -- logArity = 1 (u8)
    mov32I .rdx 1, st8 (mkAddr .r12 0) .rdx, add64I .r12 1,
    -- siblingValues: 16 × [1 × Fp5]
    mov64I .rdx friNumQueries, st64 (mkAddr .r12 0) .rdx, add64I .r12 8,
    imul64I .r13 .rax arRoundEvalsStride,
    lea64 .r13 (mkAddr .r14 arRoundEvals (some .r13) .one), -- roundEvals[rIdx]
    xor32R .rbx .rbx,               -- t = 0..15
    .label "wk_ser_sq",
    cmp64I .rbx friNumQueries, .jcc ccAE "wk_ser_rp",
    mov64I .rdx 1, st64 (mkAddr .r12 0) .rdx, add64I .r12 8,
    ld64 .rax (mkAddr .r14 arQueryIndices (some .rbx) .eight),
    ld64 .rcx (mkAddr .rsp 0),      -- rIdx
    shr64CL .rax,
    xor64I .rax 1,                  -- sibIdx = (qIdx[t] >> rIdx) ^ 1
    imul64I .rsi .rax 40, add64R .rsi .r13,
    mov64R .rdi .r12, mov64I .rdx 40, .call "fn_memcpy", add64I .r12 40,
    add64I .rbx 1, .jmp "wk_ser_sq",
    .label "wk_ser_rp",
    mov64R .rdi .r12,
    ld64 .rax (mkAddr .rsp 0),
    imul64I .rsi .rax arRoundTreesStride, lea64 .rsi (mkAddr .r14 arRoundTrees (some .rsi) .one),
    xor32R .rdx .rdx,
    ld64 .rcx (mkAddr .rbp regZkFlag), test64R .rcx .rcx, .jcc ccE "wk_ser_rp0",
    imul64I .rdx .rax arRoundSaltsStride, lea64 .rdx (mkAddr .r14 arRoundSalts (some .rdx) .one),
    .label "wk_ser_rp0",
    ld64 .rcx (mkAddr .rbp regLogH), sub64R .rcx .rax, sub64I .rcx 1, -- topLogH = logH - rIdx - 1
    mov64R .r8 .rax, add64I .r8 1,  -- shiftAmt = rIdx + 1
    .call "fn_emitOpeningProof",
    mov64R .r12 .rax,
    ld64 .rax (mkAddr .rsp 0), add64I .rax 1, st64 (mkAddr .rsp 0) .rax,
    .jmp "wk_ser_rl",
    -- 7. finalPoly (vec Fp5, len = 2) & queryPowWitness (u64)
    .label "wk_ser_fp",
    mov64I .rax 2, st64 (mkAddr .r12 0) .rax, add64I .r12 8,
    mov64R .rdi .r12, lea64 .rsi (mkAddr .r14 arFinalPoly), mov64I .rdx 80, .call "fn_memcpy", add64I .r12 80,
    ld64 .rax (mkAddr .r14 arQueryPowWit), st64 (mkAddr .r12 0) .rax, add64I .r12 8,
    -- 8. Publish (r14 + arOutBuf, r12 - (r14 + arOutBuf)) to ProverShell rawBytesSlice slots!
    lea64 .rcx (mkAddr .r14 arOutBuf),
    sub64R .r12 .rcx,               -- outByteLen
    mov64I .rax ctrlBase,
    st64 (mkAddr .rax proverOutPtrOff) .rcx,
    st64 (mkAddr .rax proverOutLenOff) .r12,

    -- Clean SysV ABI epilogue: rax = 0 (status OK), rdx = 1 (tagged Nat 0)
    .label "wk_exit",
    add64I .rsp 88,
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbp, popR .rbx,
    xor32R .rax .rax,
    mov32I .rdx 1,
    retI,

    -- Fail-closed epilogue (P1-2 all-zero 32-byte ZK seed): return status 4 (ProverShell exit 68, 0 bytes stdout!)
    .label "wk_fail_closed",
    add64I .rsp 88,
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbp, popR .rbx,
    mov32I .rax 4,
    mov32I .rdx 1,
    retI ]

private def friProgramPrefix : List AsmItem :=
  [ .label "cx_init",
    xor32R .rax .rax,
    retI,
    -- Embedded verbatim verified AVX-512 8-way BLAKE2b-512 compression leaf kernel!
    .label "blake2b512_compress_8way_zmm",
    .raw blake2b512_compress_8way_zmm.emitList,
    -- Embedded verbatim verified AVX-512 8-way Goldilocks NTT butterfly leaf kernel!
    .label "goldilocks_butterfly_8way_zmm",
    .raw goldilocks_butterfly_8way_zmm.emitList ]

private def friHelperChunks : List (List AsmItem) :=
  [ fnMemcpy, fnMemzero, fnReverseBits, fnGlAdd, fnGlSub, fnGlMul, fnGlSqPow, fnGlInv,
    fnExt5Add, fnExt5Sub, fnExt5ScaleBase, fnExt5Mul, fnExt5Frob, fnExt5Inv,
    fnB2FillVHiAll8, fnB2SplatHAll8, fnB2bCompress1, fnB2bHashBytes, fnB2bCompressPairs8Way,
    fnDeriveLeafSalts8Way, fnB2bHashFixedLen8Way, fnCsprngInit, fnCsprngNextU64,
    fnCsprngNextGl, fnDrawSaltH1, fnChalObserve, fnChalObserveU64, fnChalFlush,
    fnChalSampleU64, fnChalSampleExt5, fnGrindPow8Way, fnBitRevPermute, fnNttDitCore,
    fnEvalBasePolyFp5, fnBarrierWait, fnNextBarrier, fnBuildMerkleInternalPar,
    fnEmitOpeningProof ]

private def friWorkerBodyChunks : List (List AsmItem) :=
  [ fnWorkerP1, fnWorkerP2, fnWorkerP3, fnWorkerP4 ]

private def friProgramDriver : List AsmItem :=
  friHelperChunks.flatten ++ (.label "cx_worker" :: friWorkerBodyChunks.flatten)

private def friProgramItems : List AsmItem :=
  friProgramPrefix ++ friProgramDriver

private def noLabel (target : String) (xs : List AsmItem) : Bool :=
  xs.all (fun it => match it with | .label s => s != target | _ => true)

private theorem noLabel_flatten (target : String) (chunks : List (List AsmItem))
    (h : chunks.all (noLabel target) = true) :
    noLabel target chunks.flatten = true := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.flatten_cons, noLabel, List.all_append, Bool.and_eq_true]
      exact ⟨h.1, ih h.2⟩

private theorem lookupLabel_foldl_collectStep_skip (items : List AsmItem) (target : String)
    (hNo : noLabel target items = true) :
    ∀ pos tbl, lookupLabel (items.foldl collectStep (pos, tbl)).2 target = lookupLabel tbl target := by
  induction items with
  | nil => intro _ _; rfl
  | cons it rest ih =>
      intro pos tbl
      simp only [noLabel, List.all_cons, Bool.and_eq_true] at hNo
      cases it with
      | label s =>
          have hne : (s == target) = false := by
            have h1 : (!(s == target)) = true := hNo.1
            simpa using h1
          rw [List.foldl_cons]
          dsimp [collectStep]
          rw [ih hNo.2 pos ((s, pos) :: tbl)]
          simp [lookupLabel, hne]
      | raw bs => exact ih hNo.2 (pos + bs.length) tbl
      | jmp t => exact ih hNo.2 (pos + 5) tbl
      | jcc cc t => exact ih hNo.2 (pos + 6) tbl
      | call t => exact ih hNo.2 (pos + 5) tbl

private def chunkByteSum (xs : List AsmItem) : Nat :=
  (xs.map AsmItem.byteLen).sum

private theorem flatten_byteLen_sum (chunks : List (List AsmItem)) :
    (chunks.flatten.map AsmItem.byteLen).sum = (chunks.map chunkByteSum).sum := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
      rw [List.flatten_cons, List.map_append, List.sum_append, ih]
      rfl

private theorem le32Signed_length (v : Int) : (le32Signed v).length = 4 := rfl

private theorem assembleStep_foldl_inv (tbl : List (String × Nat)) (items : List AsmItem) :
    ∀ (pos : Nat) (rev : List (List UInt8)),
      (items.foldl (assembleStep tbl) (pos, rev)).2.reverse.flatten =
        rev.reverse.flatten ++ (items.foldl (assembleStep tbl) (pos, [])).2.reverse.flatten ∧
      ((items.foldl (assembleStep tbl) (pos, rev)).2.reverse.flatten).length =
        rev.reverse.flatten.length + (items.map AsmItem.byteLen).sum := by
  induction items with
  | nil =>
      intro pos rev
      simp
  | cons it rest ih =>
      intro pos rev
      cases it with
      | label s =>
          simpa [assembleStep, AsmItem.byteLen] using ih pos rev
      | raw bs =>
          have h1 := ih (pos + bs.length) (bs :: rev)
          have h2 := ih (pos + bs.length) [bs]
          have hrev1 : (bs :: rev).reverse.flatten = rev.reverse.flatten ++ bs := by
            simp [List.reverse_cons, List.flatten_append]
          have hrev2 : ([bs] : List (List UInt8)).reverse.flatten = bs := by simp
          constructor
          · rw [List.foldl_cons, List.foldl_cons]
            change (rest.foldl (assembleStep tbl) (pos + bs.length, bs :: rev)).2.reverse.flatten =
              rev.reverse.flatten ++ (rest.foldl (assembleStep tbl) (pos + bs.length, [bs])).2.reverse.flatten
            rw [h1.1, h2.1, hrev1, hrev2, List.append_assoc]
          · rw [List.foldl_cons]
            change ((rest.foldl (assembleStep tbl) (pos + bs.length, bs :: rev)).2.reverse.flatten).length =
              rev.reverse.flatten.length + (bs.length + (rest.map AsmItem.byteLen).sum)
            rw [h1.2, hrev1, List.length_append, Nat.add_assoc]
      | jmp t =>
          let ch := 0xE9 :: le32Signed (Int.ofNat (lookupLabel tbl t) - Int.ofNat (pos + 5))
          have hch : ch.length = 5 := by simp [ch, le32Signed_length]
          have h1 := ih (pos + 5) (ch :: rev)
          have h2 := ih (pos + 5) [ch]
          have hrev1 : (ch :: rev).reverse.flatten = rev.reverse.flatten ++ ch := by
            simp [List.reverse_cons, List.flatten_append]
          have hrev2 : ([ch] : List (List UInt8)).reverse.flatten = ch := by simp
          constructor
          · rw [List.foldl_cons, List.foldl_cons]
            change (rest.foldl (assembleStep tbl) (pos + 5, ch :: rev)).2.reverse.flatten =
              rev.reverse.flatten ++ (rest.foldl (assembleStep tbl) (pos + 5, [ch])).2.reverse.flatten
            rw [h1.1, h2.1, hrev1, hrev2, List.append_assoc]
          · rw [List.foldl_cons]
            change ((rest.foldl (assembleStep tbl) (pos + 5, ch :: rev)).2.reverse.flatten).length =
              rev.reverse.flatten.length + (5 + (rest.map AsmItem.byteLen).sum)
            rw [h1.2, hrev1, List.length_append, hch, Nat.add_assoc]
      | jcc cc t =>
          let ch := 0x0F :: (0x80 + cc) :: le32Signed (Int.ofNat (lookupLabel tbl t) - Int.ofNat (pos + 6))
          have hch : ch.length = 6 := by simp [ch, le32Signed_length]
          have h1 := ih (pos + 6) (ch :: rev)
          have h2 := ih (pos + 6) [ch]
          have hrev1 : (ch :: rev).reverse.flatten = rev.reverse.flatten ++ ch := by
            simp [List.reverse_cons, List.flatten_append]
          have hrev2 : ([ch] : List (List UInt8)).reverse.flatten = ch := by simp
          constructor
          · rw [List.foldl_cons, List.foldl_cons]
            change (rest.foldl (assembleStep tbl) (pos + 6, ch :: rev)).2.reverse.flatten =
              rev.reverse.flatten ++ (rest.foldl (assembleStep tbl) (pos + 6, [ch])).2.reverse.flatten
            rw [h1.1, h2.1, hrev1, hrev2, List.append_assoc]
          · rw [List.foldl_cons]
            change ((rest.foldl (assembleStep tbl) (pos + 6, ch :: rev)).2.reverse.flatten).length =
              rev.reverse.flatten.length + (6 + (rest.map AsmItem.byteLen).sum)
            rw [h1.2, hrev1, List.length_append, hch, Nat.add_assoc]
      | call t =>
          let ch := 0xE8 :: le32Signed (Int.ofNat (lookupLabel tbl t) - Int.ofNat (pos + 5))
          have hch : ch.length = 5 := by simp [ch, le32Signed_length]
          have h1 := ih (pos + 5) (ch :: rev)
          have h2 := ih (pos + 5) [ch]
          have hrev1 : (ch :: rev).reverse.flatten = rev.reverse.flatten ++ ch := by
            simp [List.reverse_cons, List.flatten_append]
          have hrev2 : ([ch] : List (List UInt8)).reverse.flatten = ch := by simp
          constructor
          · rw [List.foldl_cons, List.foldl_cons]
            change (rest.foldl (assembleStep tbl) (pos + 5, ch :: rev)).2.reverse.flatten =
              rev.reverse.flatten ++ (rest.foldl (assembleStep tbl) (pos + 5, [ch])).2.reverse.flatten
            rw [h1.1, h2.1, hrev1, hrev2, List.append_assoc]
          · rw [List.foldl_cons]
            change ((rest.foldl (assembleStep tbl) (pos + 5, ch :: rev)).2.reverse.flatten).length =
              rev.reverse.flatten.length + (5 + (rest.map AsmItem.byteLen).sum)
            rw [h1.2, hrev1, List.length_append, hch, Nat.add_assoc]

private theorem blake2bLeaf_emitList_length :
    blake2b512_compress_8way_zmm.emitList.length = 8880 := by
  decide +kernel

private theorem goldilocksLeaf_emitList_length :
    goldilocks_butterfly_8way_zmm.emitList.length = 572 := by
  decide +kernel

private theorem collectStep_fst (items : List AsmItem) :
    ∀ (pos : Nat) (tbl : List (String × Nat)),
      (items.foldl collectStep (pos, tbl)).1 = pos + (items.map AsmItem.byteLen).sum := by
  induction items with
  | nil => intro pos tbl; simp
  | cons it rest ih =>
      intro pos tbl
      cases it with
      | label s =>
          simpa [collectStep, AsmItem.byteLen] using ih pos ((s, pos) :: tbl)
      | raw bs =>
          simpa [collectStep, AsmItem.byteLen, Nat.add_assoc] using ih (pos + bs.length) tbl
      | jmp t =>
          simpa [collectStep, AsmItem.byteLen, Nat.add_assoc] using ih (pos + 5) tbl
      | jcc cc t =>
          simpa [collectStep, AsmItem.byteLen, Nat.add_assoc] using ih (pos + 6) tbl
      | call t =>
          simpa [collectStep, AsmItem.byteLen, Nat.add_assoc] using ih (pos + 5) tbl

private def friPrefixLabelAcc : Nat × List (String × Nat) :=
  (9455, [("goldilocks_butterfly_8way_zmm", 8883), ("blake2b512_compress_8way_zmm", 3), ("cx_init", 0)])

private theorem friHelperChunks_sum :
    (friHelperChunks.map chunkByteSum).sum = 6251 := by
  decide +kernel

private theorem friWorkerBodyChunks_sum :
    (friWorkerBodyChunks.map chunkByteSum).sum = 3838 := by
  decide +kernel

private theorem friDriverHelpers_byteLen_sum :
    (friHelperChunks.flatten.map AsmItem.byteLen).sum = 6251 := by
  rw [flatten_byteLen_sum, friHelperChunks_sum]

private theorem friProgramDriver_byteLen_sum :
    (friProgramDriver.map AsmItem.byteLen).sum = 10089 := by
  unfold friProgramDriver
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    flatten_byteLen_sum, flatten_byteLen_sum, friHelperChunks_sum, friWorkerBodyChunks_sum]
  rfl

private theorem friNoLabel_checks :
    friWorkerBodyChunks.all (noLabel "cx_worker") = true ∧
    friHelperChunks.all (noLabel "blake2b512_compress_8way_zmm") = true ∧
    friWorkerBodyChunks.all (noLabel "blake2b512_compress_8way_zmm") = true ∧
    friHelperChunks.all (noLabel "goldilocks_butterfly_8way_zmm") = true ∧
    friWorkerBodyChunks.all (noLabel "goldilocks_butterfly_8way_zmm") = true := by
  decide +kernel

private theorem collectLabels_friProgramItems_eq :
    collectLabels friProgramItems = (friProgramDriver.foldl collectStep friPrefixLabelAcc).2 := by
  unfold collectLabels friProgramItems
  rw [List.foldl_append]
  have hPre : friProgramPrefix.foldl collectStep (0, []) = friPrefixLabelAcc := by
    unfold friProgramPrefix friPrefixLabelAcc
    have hInit : xor32R .rax .rax = .raw [0x31, 0xC0] := rfl
    have hRet : retI = .raw [0xC3] := rfl
    simp only [List.foldl_cons, List.foldl_nil, collectStep, AsmItem.byteLen, hInit, hRet,
      List.length_cons, List.length_nil, blake2bLeaf_emitList_length, goldilocksLeaf_emitList_length]
  rw [hPre]

private def friAssembled : List UInt8 × List (String × Nat) :=
  assemble friProgramItems

/-- Emitted x86-64 `.text` machine code of `cryptix-fri-prover` (pure list). -/
def friWorkerTextList : List UInt8 := friAssembled.1

/-- Emitted x86-64 `.text` machine code of `cryptix-fri-prover`. -/
def friWorkerText : ByteArray := ⟨⟨friWorkerTextList⟩⟩

/-- Byte offset of `cx_worker` inside `friWorkerText`. -/
def friWorkerEntryOff : Nat := lookupLabel friAssembled.2 "cx_worker"

/-- Byte offset of embedded `blake2b512_compress_8way_zmm` inside `friWorkerText`. -/
def friBlake2bLeafOff : Nat := lookupLabel friAssembled.2 "blake2b512_compress_8way_zmm"

/-- Byte offset of embedded `goldilocks_butterfly_8way_zmm` inside `friWorkerText`. -/
def friGoldilocksLeafOff : Nat := lookupLabel friAssembled.2 "goldilocks_butterfly_8way_zmm"

private theorem assemble_append_fst (pre drv : List AsmItem) :
    ∃ tail : List UInt8,
      (assemble (pre ++ drv)).1 =
        (pre.foldl (assembleStep (collectLabels (pre ++ drv))) (0, [])).2.reverse.flatten ++ tail := by
  unfold assemble
  dsimp only
  rw [List.foldl_append]
  let st0 := pre.foldl (assembleStep (collectLabels (pre ++ drv))) (0, [])
  exact ⟨_, (assembleStep_foldl_inv (collectLabels (pre ++ drv)) drv st0.1 st0.2).1⟩

private theorem friWorkerTextList_decomp :
    ∃ tail : List UInt8,
      friWorkerTextList =
        [0x31, 0xC0, 0xC3] ++
          blake2b512_compress_8way_zmm.emitList ++
          goldilocks_butterfly_8way_zmm.emitList ++ tail := by
  obtain ⟨tail, hEq⟩ := assemble_append_fst friProgramPrefix friProgramDriver
  have hInit : xor32R .rax .rax = .raw [0x31, 0xC0] := rfl
  have hRet : retI = .raw [0xC3] := rfl
  refine ⟨tail, ?_⟩
  change (assemble (friProgramPrefix ++ friProgramDriver)).1 = _
  rw [hEq]
  simp only [friProgramPrefix, List.foldl_cons, List.foldl_nil, assembleStep, hInit, hRet,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]
  rfl

theorem friWorkerTextList_length : friWorkerTextList.length = 19544 := by
  unfold friWorkerTextList friAssembled assemble
  have hInv := (assembleStep_foldl_inv (collectLabels friProgramItems) friProgramItems 0 []).2
  rw [hInv]
  have hInit : xor32R .rax .rax = .raw [0x31, 0xC0] := rfl
  have hRet : retI = .raw [0xC3] := rfl
  simp only [List.reverse_nil, List.flatten_nil, List.length_nil, Nat.zero_add,
    friProgramItems, List.map_append, List.sum_append, friProgramDriver_byteLen_sum,
    friProgramPrefix, hInit, hRet, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    AsmItem.byteLen, blake2bLeaf_emitList_length, goldilocksLeaf_emitList_length,
    List.length_cons, List.length_nil]
  decide

private theorem lookupLabel_cons_ne (s target : String) (p : Nat) (t : List (String × Nat))
    (hne : (s == target) = false) :
    lookupLabel ((s, p) :: t) target = lookupLabel t target := by
  simp only [lookupLabel, List.find?, hne]

theorem friWorkerEntryOff_eq : friWorkerEntryOff = 15706 := by
  unfold friWorkerEntryOff friAssembled assemble
  dsimp only
  rw [collectLabels_friProgramItems_eq]
  unfold friProgramDriver
  rw [List.foldl_append, List.foldl_cons]
  dsimp only [collectStep]
  rw [lookupLabel_foldl_collectStep_skip _ "cx_worker" (noLabel_flatten _ _ friNoLabel_checks.1)]
  have hPos : (friHelperChunks.flatten.foldl collectStep friPrefixLabelAcc).1 = 15706 := by
    have h1 := collectStep_fst friHelperChunks.flatten friPrefixLabelAcc.1 friPrefixLabelAcc.2
    rw [friDriverHelpers_byteLen_sum] at h1
    exact h1
  simp [lookupLabel, hPos]

theorem friBlake2bLeafOff_eq : friBlake2bLeafOff = 3 := by
  unfold friBlake2bLeafOff friAssembled assemble
  dsimp only
  rw [collectLabels_friProgramItems_eq]
  unfold friProgramDriver
  rw [List.foldl_append, List.foldl_cons]
  dsimp only [collectStep]
  rw [lookupLabel_foldl_collectStep_skip _ "blake2b512_compress_8way_zmm" (noLabel_flatten _ _ friNoLabel_checks.2.2.1)]
  rw [lookupLabel_cons_ne _ _ _ _ rfl]
  rw [lookupLabel_foldl_collectStep_skip _ "blake2b512_compress_8way_zmm" (noLabel_flatten _ _ friNoLabel_checks.2.1)]
  rfl

theorem friGoldilocksLeafOff_eq : friGoldilocksLeafOff = 8883 := by
  unfold friGoldilocksLeafOff friAssembled assemble
  dsimp only
  rw [collectLabels_friProgramItems_eq]
  unfold friProgramDriver
  rw [List.foldl_append, List.foldl_cons]
  dsimp only [collectStep]
  rw [lookupLabel_foldl_collectStep_skip _ "goldilocks_butterfly_8way_zmm" (noLabel_flatten _ _ friNoLabel_checks.2.2.2.2)]
  rw [lookupLabel_cons_ne _ _ _ _ rfl]
  rw [lookupLabel_foldl_collectStep_skip _ "goldilocks_butterfly_8way_zmm" (noLabel_flatten _ _ friNoLabel_checks.2.2.2.1)]
  rfl

end Asm

/-! ## Section 6: 64 B `B2M16` Provenance Worker ELF64 Object, `ProverShell` Core (KAT & OS), & `E9 09` Trailer -/

/-- Domain-separated claim descriptor committed via 64 B `B2M16` (`BLAKE2b-512`) as the
worker object's `Provenance.ixir2` root and the `E9 09` trailer's `publicPropertyClaim`. -/
def friClaimDescriptor : ByteArray :=
  "cryptix/fri-prover/v7-zk/Goldilocks-Fp5-B2B512-AVX512/fpContract=0x00/seccomp=1".toUTF8

/-- Exact 64-byte `B2M16` commitment digest for the `cryptix-fri-prover` claim. -/
def friClaimRoot : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure friClaimDescriptor

theorem friClaimRoot_size : friClaimRoot.hash.size = 64 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size friClaimDescriptor

/-- Mandatory 64-byte `B2M16` `ELF.Provenance.ixir2` note attached to the worker `.o`. -/
def friWorkerProvenance : ELF.Provenance :=
  .ixir2 ⟨friClaimRoot.hash, friClaimRoot_size⟩

/-- `ELF.Input` packaging `friWorkerText` (`cx_init`, `cx_worker`, `blake2b512_compress_8way_zmm`,
`goldilocks_butterfly_8way_zmm`), strictly read-only `.rodata` (`friRodata`), and 64 B `B2M16`
`Provenance.ixir2`. -/
def friWorkerObjInput : ELF.Input :=
  { encoded := {
      text := friWorkerText
      blockOffsets := #[0, friWorkerEntryOff]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := friWorkerProvenance
    rodata := some friRodata
    rodataExports := [{ name := "cryptix_fri_rodata", offset := 0, size := friRodata.size }] }

/-- Raw serialized relocatable ELF64 worker object list (`ELF.writeK friWorkerObjInput`). -/
def friWorkerObjList : List UInt8 :=
  match ELF.writeK friWorkerObjInput with
  | .ok bs => bs
  | .error _ => []

/-- Raw serialized relocatable ELF64 worker object (`ByteArray`). -/
def friWorkerObjBytes : ByteArray := ⟨⟨friWorkerObjList⟩⟩

/-- Deterministic KAT seed for `mode = 1` (`ProverShell` installs `BLAKE2b-512("ix/v7zk/seedmix\0", s)`
with zero OS entropy syscalls). -/
def friKatSeed : ByteArray := "cryptix-fri-prover-v7zk-kat-seed-2026".toUTF8

/-- Exact 64-byte seed installed by `ProverShell` in KAT mode (`mode = 1`). -/
def friKatMixedSeed64 : ByteArray :=
  deriveProverSeedBytes (some friKatSeed) ByteArray.empty ByteArray.empty

/-- `ProverShellConfig` for `cryptix-fri-prover` (`katMode = true` for deterministic KAT `mode = 1`,
`katMode = false` for live pre-seccomp `AT_RANDOM || getrandom` `mode = 0`):
4 max threads × (64 KiB stack + 128 KiB heap) + 2 MiB `MADV_HUGEPAGE` shared arena +
`OutputMode.rawBytesSlice` raw binary `stdout`. -/
def friProverConfig (katMode : Bool) : ProverShellConfig :=
  { layout := { maxThreads := 4, stack := 65536, region := 131072 }
    sharedArenaBytes := 2 * 2 ^ 20
    numPhases := 32
    outputMode := .rawBytesSlice
    deterministicSeed? := if katMode then some friKatSeed else none }

theorem friProverConfig_check (katMode : Bool) : (friProverConfig katMode).check = true := by
  cases katMode <;> decide

/-- `ProverShell.ProverInput` (`arity = 3`: `<nThreads> <zkFlag>`). -/
def friProverInput (katMode : Bool) : ProverInput :=
  { object := friWorkerObjBytes
    root := "cx_worker"
    arity := 3
    reduce := .sum
    config := friProverConfig katMode
    sharedInput := none }

/-- Mode `0x04` ISA feature mask: AVX-512F integer crypto (`bit 3 = 0x08`). -/
def friIsaFeatureMask : UInt64 := 0x0000_0000_0000_0008

/-- Seccomp allowed syscall bitmask (`write=1, madvise=28, clone=56, exit=60, futex=202, exit_group=231`). -/
def friAllowedSyscallMask : UInt64 := 0x0000_0000_0000_003F

/-- Construct the unified `E9 09 [0x00, 0x06]` (`fpContract = .noHwFp = 0x00`, `seccompEnabled = true`)
certificate binding `B2M16(zeroShdr(coreBytes))` and `friClaimRoot`. -/
def mkFriUnifiedCert (coreBytes : ByteArray) : UnifiedBinaryCertV1 :=
  { kind := .recheckCert
    payload := {
      coreB2m16Root := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr coreBytes)
      publicPropertyClaim := friClaimRoot
      isaFeatureMask := friIsaFeatureMask
      ctVerified := false
      fpContract := .noHwFp
      bounds := {
        maxStackBytes := UInt64.ofNat (friProverConfig true).layout.stack
        seccompEnabled := true
        allowedSyscallMask := friAllowedSyscallMask
      }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    } }

theorem mkFriUnifiedCert_wf (coreBytes : ByteArray) :
    (mkFriUnifiedCert coreBytes).wf := by
  refine ⟨IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _, friClaimRoot_size, ?_, ?_, rfl⟩
  · intro cm h; cases h
  · change (encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }).size < u64Limit
    decide

/-- Proof-carrying emitted standalone zero-Rust static x86-64 `cryptix-fri-prover`
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` artifact! -/
structure EmittedFriProverElf (katMode : Bool) where
  workerCert : ELF.Certified friWorkerObjInput
  proverCert : IxCC.X86.Exe.Thread.ProverShell.Certified (friProverInput katMode)
  coreBytes : ByteArray
  hCoreDef : coreBytes = proverCert.checked.bytes
  unifiedCert : UnifiedBinaryCertV1
  hCertDef : unifiedCert = mkFriUnifiedCert coreBytes
  e909Bytes : ByteArray
  hE909Def : e909Bytes = encodeUnifiedV1 unifiedCert
  fullElfBytes : ByteArray
  hTrailer : Exe.Cert.attachTrailer coreBytes e909Bytes = .ok fullElfBytes

/-- Emit and certify the standalone zero-Rust static x86-64 `cryptix-fri-prover`
`ELF64 || E9 09 [0x00, 0x06]` executable (`katMode = true` for deterministic KAT `mode = 1`,
`katMode = false` for live OS-entropy `AT_RANDOM || getrandom` `mode = 0`)! -/
def emitFriProverElf (katMode : Bool) : Except String (EmittedFriProverElf katMode) := do
  let workerCert ← (ELF.writeChecked friWorkerObjInput).mapError fun _ => "ELF.writeChecked failed"
  let proverCert ← (IxCC.X86.Exe.Thread.ProverShell.writeChecked (friProverInput katMode)).mapError Error.render
  let coreBytes := proverCert.checked.bytes
  let unifiedCert := mkFriUnifiedCert coreBytes
  let e909Bytes := encodeUnifiedV1 unifiedCert
  match hTr : Exe.Cert.attachTrailer coreBytes e909Bytes with
  | .error e => .error s!"attachTrailer failed: {e.render}"
  | .ok fullElfBytes =>
      .ok {
        workerCert, proverCert, coreBytes, hCoreDef := rfl,
        unifiedCert, hCertDef := rfl,
        e909Bytes, hE909Def := rfl, fullElfBytes, hTrailer := hTr
      }

/-- Checked KAT emitter enforcing `P1-2` `zkSeed.size ≥ 32` AND non-zero 32-byte prefix
fail-closed before emitting a custom-seeded standalone `cryptix-fri-prover` `ELF64 || E9 09` executable! -/
def emitFriProverElfWithSeed (zkSeed : ByteArray) : Except String (ByteArray × ByteArray) := do
  let validSeed ← validateFriZkSeed zkSeed
  let cfg : ProverShellConfig :=
    { friProverConfig true with deterministicSeed? := some validSeed }
  let inp : ProverInput :=
    { friProverInput true with config := cfg }
  let proverCert ← (IxCC.X86.Exe.Thread.ProverShell.writeChecked inp).mapError Error.render
  let coreBytes := proverCert.checked.bytes
  let e909Bytes := encodeUnifiedV1 (mkFriUnifiedCert coreBytes)
  match Exe.Cert.attachTrailer coreBytes e909Bytes with
  | .error e => .error s!"attachTrailer failed: {e.render}"
  | .ok fullElf => .ok (fullElf, deriveProverSeedBytes (some validSeed) ByteArray.empty ByteArray.empty)

/-! ## Section 7: Machine-Checked Static Binary Certification Theorems

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

/-- **`P1-2` Mandatory `zkSeed.size ≥ 32` & Non-Zero Prefix Fail-Closed Theorem (`friZkSeed_fail_closed`):**
Any empty, `< 32`-byte, or all-zero-32B-prefix seed fails closed across
`validateFriZkSeed`, `RefCsprng.init`, `proveFriRef true`, and `emitFriProverElfWithSeed`. -/
theorem friZkSeed_fail_closed (s : ByteArray)
    (hBad : s.size < minFriZkSeedBytes ∨ friZkSeedPrefixNonZero s = false) :
    (validateFriZkSeed s).isOk = false ∧
    RefCsprng.init s = none ∧
    proveFriRef true s = none ∧
    (emitFriProverElfWithSeed s).isOk = false := by
  have hCond : (decide (s.size < minFriZkSeedBytes) || !friZkSeedPrefixNonZero s) = true := by
    rcases hBad with hlt | hz
    · simp [hlt]
    · simp [hz]
  have hInit : RefCsprng.init s = none := by
    unfold RefCsprng.init
    simp [hCond]
  have hVal : (validateFriZkSeed s).isOk = false := by
    unfold validateFriZkSeed
    rcases hBad with hlt | hz
    · simp [hlt, Except.isOk, Except.toBool]
    · by_cases hlt : s.size < minFriZkSeedBytes
      · simp [hlt, Except.isOk, Except.toBool]
      · simp [hlt, hz, Except.isOk, Except.toBool]
  have hValErr : ∃ e, validateFriZkSeed s = .error e := by
    cases h : validateFriZkSeed s with
    | error e => exact ⟨e, rfl⟩
    | ok _ => rw [h] at hVal; cases hVal
  refine ⟨hVal, hInit, ?_, ?_⟩
  · dsimp only [proveFriRef]
    rw [ite_eq_left rfl, hInit]
    rfl
  · obtain ⟨e, he⟩ := hValErr
    dsimp only [emitFriProverElfWithSeed]
    rw [he]
    rfl

private def mkFriWorkerObjParam (tx ro : List UInt8) : ELF.Input :=
  { encoded := {
      text := ⟨⟨tx⟩⟩
      blockOffsets := #[0, 15706]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := friWorkerProvenance
    rodata := some ⟨⟨ro⟩⟩
    rodataExports := [{ name := "cryptix_fri_rodata", offset := 0, size := 8128 }] }

private theorem friRodataList_length : friRodataList.length = 8128 := friRodata_size

private theorem friWorkerObjInput_eq_param :
    friWorkerObjInput = mkFriWorkerObjParam friWorkerTextList friRodataList := by
  unfold friWorkerObjInput mkFriWorkerObjParam
  rw [friWorkerEntryOff_eq, friRodata_size]
  rfl

private def friSkelStrings : ELF.StringTableK :=
  ELF.buildStringTableK ["cx_init", "cx_worker", "cryptix_fri_rodata"]

private def friSkelSectionStrings : ELF.StringTableK :=
  ELF.buildStringTableK ELF.sectionNamesWithRodataK

private def friSkelNote : List UInt8 :=
  ELF.provenanceNoteK friWorkerProvenance

private def friSkelSymtab : List UInt8 :=
  match ELF.symbolBytesK 19544 0 "cx_init" [("cx_worker", 15706)]
      [{ name := "cryptix_fri_rodata", offset := 0, size := 8128 }] [] friSkelStrings with
  | .ok bs => bs
  | .error _ => []

private def friSkelHdr : List UInt8 := ELF.elfHeaderK 28096 9 8

private def friSkelShdrs : List UInt8 :=
  ELF.zerosK 64 ++
  ELF.sectionHeaderK { name := 1, sectionType := 1, flags := 0x6, offset := 64, size := 19544, alignment := 16 } ++
  ELF.sectionHeaderK { name := 7, sectionType := 4, offset := 19608, size := 0, link := 4, info := 1, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 18, sectionType := 7, offset := 19608, size := 116, alignment := 4 } ++
  ELF.sectionHeaderK { name := 29, sectionType := 2, offset := 19728, size := 120, link := 5, info := 2, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 37, sectionType := 3, offset := 19848, size := 38, alignment := 1 } ++
  ELF.sectionHeaderK { name := 45, sectionType := 1, offset := 19886, size := 0, alignment := 1 } ++
  ELF.sectionHeaderK { name := 61, sectionType := 1, flags := 0x2, offset := 19888, size := 8128, alignment := 8 } ++
  ELF.sectionHeaderK { name := 69, sectionType := 3, offset := 28016, size := 79, alignment := 1 }

private def friSkelMid : List UInt8 :=
  friSkelNote ++ ELF.zerosK 4 ++ friSkelSymtab ++ friSkelStrings.bytes ++ ELF.zerosK 2

private def friSkelTail : List UInt8 :=
  friSkelSectionStrings.bytes ++ ELF.zerosK 1 ++ friSkelShdrs

private def friElfObjParam (tx ro : List UInt8) : List UInt8 :=
  friSkelHdr ++ tx ++ friSkelMid ++ ro ++ friSkelTail

private theorem friSkel_lengths :
    friSkelHdr.length = 64 ∧
    friSkelNote.length = 116 ∧
    friSkelSymtab.length = 120 ∧
    friSkelStrings.bytes.length = 38 ∧
    friSkelSectionStrings.bytes.length = 79 ∧
    friSkelShdrs.length = 576 ∧
    friSkelMid.length = 280 ∧
    friSkelTail.length = 656 := by
  decide +kernel

private theorem friSkel_symtab_ok :
    ELF.symbolBytesK 19544 0 "cx_init" [("cx_worker", 15706)]
      [{ name := "cryptix_fri_rodata", offset := 0, size := 8128 }] [] friSkelStrings =
      .ok friSkelSymtab := rfl

private theorem friSkel_shstr_offsets :
    ELF.requireOffsetK friSkelSectionStrings ".text" = .ok 1 ∧
    ELF.requireOffsetK friSkelSectionStrings ".rela.text" = .ok 7 ∧
    ELF.requireOffsetK friSkelSectionStrings ".note.ixcc" = .ok 18 ∧
    ELF.requireOffsetK friSkelSectionStrings ".symtab" = .ok 29 ∧
    ELF.requireOffsetK friSkelSectionStrings ".strtab" = .ok 37 ∧
    ELF.requireOffsetK friSkelSectionStrings ".note.GNU-stack" = .ok 45 ∧
    ELF.requireOffsetK friSkelSectionStrings ".rodata" = .ok 61 ∧
    ELF.requireOffsetK friSkelSectionStrings ".shstrtab" = .ok 69 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem friWriteK_param_eq (tx ro : List UInt8) (htx : tx.length = 19544) (hro : ro.length = 8128) :
    ELF.writeK (mkFriWorkerObjParam tx ro) = .ok (friElfObjParam tx ro) := by
  have ⟨hHdr, hNote, hSym, hStr, hShstr, _, _, _⟩ := friSkel_lengths
  have ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8⟩ := friSkel_shstr_offsets
  have hCheckRo : ELF.checkRodataExportsK 8128 [] ["cx_init", "cx_worker", "cryptix_fri_rodata"]
      [{ name := "cryptix_fri_rodata", offset := 0, size := 8128 }] = .ok () := rfl
  have hExpOff : ELF.exportOffsetsK { text := ⟨⟨tx⟩⟩, blockOffsets := #[0, 15706], relocations := #[] }
      [] ["cx_init", "cx_worker", "cryptix_fri_rodata"] [("cx_worker", 1)] =
      .ok [("cx_worker", 15706)] := by
    unfold ELF.exportOffsetsK ELF.concatMapK
    have hv : (!ELF.validNameK "cx_worker") = false := by decide
    have hd : ([].contains "cx_worker" || ["cx_init", "cx_worker", "cryptix_fri_rodata"].count "cx_worker" != 1) = false := by decide
    have hOff1 : ([0, 15706] : List Nat)[(1 : UInt32).toNat]? = some 15706 := rfl
    have hlt : ¬ (tx.length ≤ 15706) := by omega
    simp only [hv, hd, hOff1, hlt, Bool.false_eq_true, ↓reduceIte, ELF.concatMapK, List.append_nil]
  have hRel : ELF.relocationBytesK 19544 5 [] [] = .ok [] := rfl
  have hOff0 : ([0, 15706] : List Nat)[(0 : UInt32).toNat]? = some 0 := rfl
  have hErase : ([] : List String).eraseDups = [] := rfl
  have hv0 : ELF.validNameK "cx_init" = true := by decide
  have hNames : "cx_init" :: (List.map (fun x => x.1) [("cx_worker", (1 : UInt32))] ++
      List.map (fun x : ELF.RodataSymbol => x.name) [{ name := "cryptix_fri_rodata", offset := 0, size := 8128 }]) =
      ["cx_init", "cx_worker", "cryptix_fri_rodata"] := rfl
  have hlt0 : ¬ (19544 ≤ 0) := by decide
  have hAl1 : ELF.alignUp 64 16 = 64 := rfl
  have hAl2 : ELF.alignUp (64 + 19544) 8 = 19608 := rfl
  have hAl3 : ELF.alignUp (19608 + 0) 4 = 19608 := rfl
  have hAl4 : ELF.alignUp (19608 + 116) 8 = 19728 := rfl
  have hAl5 : ELF.alignUp (19728 + 120 + 38) 8 = 19888 := rfl
  have hAl6 : ELF.alignUp (19888 + 8128 + 79) 8 = 28096 := rfl
  unfold ELF.writeK mkFriWorkerObjParam
  simp only [hv0, Bool.not_true, hOff0, htx, hro, hlt0, hErase, hNames, hExpOff, hCheckRo, hRel,
    show ELF.buildStringTableK (["cx_init", "cx_worker", "cryptix_fri_rodata"] ++ []) = friSkelStrings from rfl,
    show ELF.buildStringTableK ELF.sectionNamesWithRodataK = friSkelSectionStrings from rfl,
    show ELF.provenanceNoteK friWorkerProvenance = friSkelNote from rfl,
    friSkel_symtab_ok, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8,
    hNote, hSym, hStr, hShstr, hAl1, hAl2, hAl3, hAl4, hAl5, hAl6,
    Bind.bind, Except.bind, Pure.pure, Except.pure,
    List.map_nil, List.all_nil, List.contains_nil,
    Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons]
  unfold ELF.padToK friElfObjParam friSkelMid friSkelTail friSkelHdr friSkelShdrs
  simp only [List.length_append, htx, hro, hNote, hSym, hStr, hShstr,
    ELF.zerosK, List.length_replicate,
    List.append_nil, List.append_assoc]
  rfl

private theorem drop_take_seg (pre mid post : List UInt8) (n m : Nat)
    (hn : pre.length = n) (hm : mid.length = m) :
    ((pre ++ mid ++ post).drop n).take m = mid := by
  rw [List.append_assoc, ← hn, List.drop_left, ← hm, List.take_left]

private theorem friElfObjParam_len (tx ro : List UInt8) (htx : tx.length = 19544) (hro : ro.length = 8128) :
    (friElfObjParam tx ro).length = 28672 := by
  have ⟨hHdr, _, _, _, _, _, hMid, hTail⟩ := friSkel_lengths
  simp only [friElfObjParam, List.length_append, hHdr, htx, hMid, hro, hTail]

private theorem friElfObjParam_slices (tx ro : List UInt8) (htx : tx.length = 19544) (hro : ro.length = 8128) :
    let L := friElfObjParam tx ro
    ELFRead.window L 0 64 = ⟨⟨friSkelHdr⟩⟩ ∧
    L.drop 28096 = friSkelShdrs ∧
    ELFRead.sliceL L 28672 0 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 28672 64 19544 = some ⟨⟨tx⟩⟩ ∧
    ELFRead.sliceL L 28672 19608 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 28672 19608 116 = some ⟨⟨friSkelNote⟩⟩ ∧
    ELFRead.sliceL L 28672 19728 120 = some ⟨⟨friSkelSymtab⟩⟩ ∧
    ELFRead.sliceL L 28672 19848 38 = some ⟨⟨friSkelStrings.bytes⟩⟩ ∧
    ELFRead.sliceL L 28672 19886 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 28672 19888 8128 = some ⟨⟨ro⟩⟩ ∧
    ELFRead.sliceL L 28672 28016 79 = some ⟨⟨friSkelSectionStrings.bytes⟩⟩ := by
  have ⟨hHdr, hNote, hSym, hStr, hShstr, _, hMid, _⟩ := friSkel_lengths
  have hz1 : (ELF.zerosK 1).length = 1 := rfl
  have hz2 : (ELF.zerosK 2).length = 2 := rfl
  have hz4 : (ELF.zerosK 4).length = 4 := rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ELFRead.window friElfObjParam
    have h1 := drop_take_seg [] friSkelHdr (tx ++ friSkelMid ++ ro ++ friSkelTail) 0 64 rfl hHdr
    simpa [List.append_assoc] using congrArg (fun l => (⟨⟨l⟩⟩ : ByteArray)) h1
  · unfold friElfObjParam friSkelTail
    have hpre : (friSkelHdr ++ tx ++ friSkelMid ++ ro ++ friSkelSectionStrings.bytes ++ ELF.zerosK 1).length = 28096 := by
      simp only [List.length_append, hHdr, htx, hMid, hro, hShstr, hz1]
    have hassoc : friSkelHdr ++ tx ++ friSkelMid ++ ro ++ (friSkelSectionStrings.bytes ++ ELF.zerosK 1 ++ friSkelShdrs) =
        (friSkelHdr ++ tx ++ friSkelMid ++ ro ++ friSkelSectionStrings.bytes ++ ELF.zerosK 1) ++ friSkelShdrs := by
      simp only [List.append_assoc]
    rw [hassoc, ← hpre, List.drop_left]
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL friElfObjParam
    have h1 := drop_take_seg friSkelHdr tx (friSkelMid ++ ro ++ friSkelTail) 64 19544 hHdr htx
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL friElfObjParam friSkelMid
    have hpre : (friSkelHdr ++ tx).length = 19608 := by
      simp only [List.length_append, hHdr, htx]
    have h1 := drop_take_seg (friSkelHdr ++ tx) friSkelNote
      (ELF.zerosK 4 ++ friSkelSymtab ++ friSkelStrings.bytes ++ ELF.zerosK 2 ++ ro ++ friSkelTail) 19608 116 hpre hNote
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL friElfObjParam friSkelMid
    have hpre : (friSkelHdr ++ tx ++ friSkelNote ++ ELF.zerosK 4).length = 19728 := by
      simp only [List.length_append, hHdr, htx, hNote, hz4]
    have h1 := drop_take_seg (friSkelHdr ++ tx ++ friSkelNote ++ ELF.zerosK 4) friSkelSymtab
      (friSkelStrings.bytes ++ ELF.zerosK 2 ++ ro ++ friSkelTail) 19728 120 hpre hSym
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL friElfObjParam friSkelMid
    have hpre : (friSkelHdr ++ tx ++ friSkelNote ++ ELF.zerosK 4 ++ friSkelSymtab).length = 19848 := by
      simp only [List.length_append, hHdr, htx, hNote, hz4, hSym]
    have h1 := drop_take_seg (friSkelHdr ++ tx ++ friSkelNote ++ ELF.zerosK 4 ++ friSkelSymtab)
      friSkelStrings.bytes (ELF.zerosK 2 ++ ro ++ friSkelTail) 19848 38 hpre hStr
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL friElfObjParam
    have hpre : (friSkelHdr ++ tx ++ friSkelMid).length = 19888 := by
      simp only [List.length_append, hHdr, htx, hMid]
    have h1 := drop_take_seg (friSkelHdr ++ tx ++ friSkelMid) ro friSkelTail 19888 8128 hpre hro
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL friElfObjParam friSkelTail
    have hpre : (friSkelHdr ++ tx ++ friSkelMid ++ ro).length = 28016 := by
      simp only [List.length_append, hHdr, htx, hMid, hro]
    have h1 := drop_take_seg (friSkelHdr ++ tx ++ friSkelMid ++ ro) friSkelSectionStrings.bytes
      (ELF.zerosK 1 ++ friSkelShdrs) 28016 79 hpre hShstr
    simpa [List.append_assoc] using h1

private def friSkelHdrVal : ELFRead.Header := ELF.expectedHeader 28096 true

private def friSkelSh0 : ELFRead.SectionHeader := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def friSkelSh1 : ELFRead.SectionHeader := ⟨1, 1, 6, 0, 64, 19544, 0, 0, 16, 0⟩
private def friSkelSh2 : ELFRead.SectionHeader := ⟨7, 4, 0, 0, 19608, 0, 4, 1, 8, 24⟩
private def friSkelSh3 : ELFRead.SectionHeader := ⟨18, 7, 0, 0, 19608, 116, 0, 0, 4, 0⟩
private def friSkelSh4 : ELFRead.SectionHeader := ⟨29, 2, 0, 0, 19728, 120, 5, 2, 8, 24⟩
private def friSkelSh5 : ELFRead.SectionHeader := ⟨37, 3, 0, 0, 19848, 38, 0, 0, 1, 0⟩
private def friSkelSh6 : ELFRead.SectionHeader := ⟨45, 1, 0, 0, 19886, 0, 0, 0, 1, 0⟩
private def friSkelSh7 : ELFRead.SectionHeader := ⟨61, 1, 2, 0, 19888, 8128, 0, 0, 8, 0⟩
private def friSkelSh8 : ELFRead.SectionHeader := ⟨69, 3, 0, 0, 28016, 79, 0, 0, 1, 0⟩

private def friSkelSymsVal : List ELFRead.Symbol :=
  [ ⟨0, ByteArray.empty, 0, 0, 0, 0, 0⟩,
    ⟨0, ByteArray.empty, 3, 0, 1, 0, 0⟩,
    ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 19544⟩,
    ⟨9, "cx_worker".toUTF8, 0x12, 0, 1, 15706, 19544 - 15706⟩,
    ⟨19, "cryptix_fri_rodata".toUTF8, 0x11, 0, 7, 0, 8128⟩ ]

private def friSkelNoteVal : ELFRead.Note :=
  ⟨"IXCC".toUTF8.push 0, 0x43495801, ⟨⟨ELF.Provenance.bytesK friWorkerProvenance⟩⟩⟩

private theorem friSkel_parse_pieces :
    ELFRead.headerK ⟨⟨friSkelHdr⟩⟩ = some friSkelHdrVal ∧
    (List.range 9).mapM (fun i => ELFRead.sectionHeader (ELFRead.window friSkelShdrs (i * 64) 64) 0) =
      some [friSkelSh0, friSkelSh1, friSkelSh2, friSkelSh3, friSkelSh4, friSkelSh5, friSkelSh6, friSkelSh7, friSkelSh8] ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 0 = some ByteArray.empty ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 1 = some ".text".toUTF8 ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 7 = some ".rela.text".toUTF8 ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 18 = some ".note.ixcc".toUTF8 ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 29 = some ".symtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 37 = some ".strtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 45 = some ".note.GNU-stack".toUTF8 ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 61 = some ".rodata".toUTF8 ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 69 = some ".shstrtab".toUTF8 ∧
    (List.range 5).mapM (fun i => ELFRead.symbol ⟨⟨friSkelSymtab⟩⟩ ⟨⟨friSkelStrings.bytes⟩⟩ (i * 24)) =
      some friSkelSymsVal ∧
    ELFRead.noteK ⟨⟨friSkelNote⟩⟩ = some friSkelNoteVal ∧
    ELFRead.provenanceK friSkelNoteVal.descriptor = some (.ixir2 friClaimRoot.hash) := by
  decide +kernel

private theorem friSkel_meta_checks :
    ELF.sectionShapeK true 0 ⟨friSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 2 ⟨friSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 3 ⟨friSkelSh3, ".note.ixcc".toUTF8, ⟨⟨friSkelNote⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 4 ⟨friSkelSh4, ".symtab".toUTF8, ⟨⟨friSkelSymtab⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 5 ⟨friSkelSh5, ".strtab".toUTF8, ⟨⟨friSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 6 ⟨friSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 8 ⟨friSkelSh8, ".shstrtab".toUTF8, ⟨⟨friSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨friSkelSh5, ".strtab".toUTF8, ⟨⟨friSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨friSkelSh8, ".shstrtab".toUTF8, ⟨⟨friSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    (friSkelNoteVal.name.data.toList == "IXCC".toUTF8.data.toList ++ [0]) = true ∧
    friSkelNoteVal.noteType = 0x43495801 := by
  decide +kernel

private theorem friOpt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (Bind.bind (some a) f : Option β) = f a := rfl

private theorem friOpt_pure_eq {α : Type} (a : α) :
    (Pure.pure a : Option α) = some a := rfl

private theorem friArray_mk_toList {α : Type} (l : List α) :
    (Array.mk l).toList = l := rfl

private theorem friParseL_of_slices (L tx ro : List UInt8)
    (hWin : ELFRead.window L 0 64 = ⟨⟨friSkelHdr⟩⟩)
    (hDrop : L.drop 28096 = friSkelShdrs)
    (hs0 : ELFRead.sliceL L 28672 0 0 = some ⟨⟨[]⟩⟩)
    (hs1 : ELFRead.sliceL L 28672 64 19544 = some ⟨⟨tx⟩⟩)
    (hs2 : ELFRead.sliceL L 28672 19608 0 = some ⟨⟨[]⟩⟩)
    (hs3 : ELFRead.sliceL L 28672 19608 116 = some ⟨⟨friSkelNote⟩⟩)
    (hs4 : ELFRead.sliceL L 28672 19728 120 = some ⟨⟨friSkelSymtab⟩⟩)
    (hs5 : ELFRead.sliceL L 28672 19848 38 = some ⟨⟨friSkelStrings.bytes⟩⟩)
    (hs6 : ELFRead.sliceL L 28672 19886 0 = some ⟨⟨[]⟩⟩)
    (hs7 : ELFRead.sliceL L 28672 19888 8128 = some ⟨⟨ro⟩⟩)
    (hs8 : ELFRead.sliceL L 28672 28016 79 = some ⟨⟨friSkelSectionStrings.bytes⟩⟩) :
    ELFRead.parseL L 28672 =
      some ⟨friSkelHdrVal,
            #[⟨friSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
              ⟨friSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
              ⟨friSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
              ⟨friSkelSh3, ".note.ixcc".toUTF8, ⟨⟨friSkelNote⟩⟩⟩,
              ⟨friSkelSh4, ".symtab".toUTF8, ⟨⟨friSkelSymtab⟩⟩⟩,
              ⟨friSkelSh5, ".strtab".toUTF8, ⟨⟨friSkelStrings.bytes⟩⟩⟩,
              ⟨friSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
              ⟨friSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
              ⟨friSkelSh8, ".shstrtab".toUTF8, ⟨⟨friSkelSectionStrings.bytes⟩⟩⟩],
            ⟨⟨tx⟩⟩, friSkelSymsVal.toArray, #[], friSkelNoteVal, .ixir2 friClaimRoot.hash, some ⟨⟨ro⟩⟩⟩ := by
  have ⟨hHdr, hShdrs, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hSyms, hNote, hProv⟩ := friSkel_parse_pieces
  have hSymSz : (⟨⟨friSkelSymtab⟩⟩ : ByteArray).size = 120 := friSkel_lengths.2.2.1
  let secsList : List ELFRead.Section :=
    [⟨friSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
     ⟨friSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
     ⟨friSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨friSkelSh3, ".note.ixcc".toUTF8, ⟨⟨friSkelNote⟩⟩⟩,
     ⟨friSkelSh4, ".symtab".toUTF8, ⟨⟨friSkelSymtab⟩⟩⟩,
     ⟨friSkelSh5, ".strtab".toUTF8, ⟨⟨friSkelStrings.bytes⟩⟩⟩,
     ⟨friSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨friSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
     ⟨friSkelSh8, ".shstrtab".toUTF8, ⟨⟨friSkelSectionStrings.bytes⟩⟩⟩]
  have hSecs : [friSkelSh0, friSkelSh1, friSkelSh2, friSkelSh3, friSkelSh4, friSkelSh5, friSkelSh6, friSkelSh7, friSkelSh8].mapM (fun sectionInfo => do
      return (⟨sectionInfo, ← ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ sectionInfo.nameOffset,
        ← ELFRead.sliceL L 28672 sectionInfo.offset sectionInfo.size⟩ : ELFRead.Section)) =
      some secsList := by
    simp only [secsList, List.mapM, List.mapM.loop, Bind.bind, Option.bind, Pure.pure,
      friSkelSh0, friSkelSh1, friSkelSh2, friSkelSh3, friSkelSh4, friSkelSh5, friSkelSh6, friSkelSh7, friSkelSh8,
      hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  have hHdrSC : friSkelHdrVal.sectionCount = 9 := rfl
  have hHdrSN : friSkelHdrVal.sectionNames = 8 := rfl
  have hHdrSE : friSkelHdrVal.sectionEntrySize = 64 := rfl
  have hHdrSO : friSkelHdrVal.sectionOffset = 28096 := rfl
  have hHasRo : (9 == 9 && 8 == 8) = true := rfl
  have hReq1 : ELFRead.require ((9 == 8 && 8 == 7) || true) = some () := rfl
  have hReq2 : ELFRead.require (64 == 64) = some () := rfl
  have hReq3 : ELFRead.require (decide (28096 + 9 * 64 ≤ 28672)) = some () := rfl
  have hNames : ([friSkelSh0, friSkelSh1, friSkelSh2, friSkelSh3, friSkelSh4, friSkelSh5, friSkelSh6, friSkelSh7, friSkelSh8].toArray)[8]? = some friSkelSh8 := rfl
  have hSh8O : friSkelSh8.offset = 28016 := rfl
  have hSh8S : friSkelSh8.size = 79 := rfl
  have hSec1 : secsList.toArray[1]? = some ⟨friSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩ := rfl
  have hSec2 : secsList.toArray[2]? = some ⟨friSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ := rfl
  have hSec3 : secsList.toArray[3]? = some ⟨friSkelSh3, ".note.ixcc".toUTF8, ⟨⟨friSkelNote⟩⟩⟩ := rfl
  have hSec4 : secsList.toArray[4]? = some ⟨friSkelSh4, ".symtab".toUTF8, ⟨⟨friSkelSymtab⟩⟩⟩ := rfl
  have hSec5 : secsList.toArray[5]? = some ⟨friSkelSh5, ".strtab".toUTF8, ⟨⟨friSkelStrings.bytes⟩⟩⟩ := rfl
  have hSec7 : secsList.toArray[7]? = some ⟨friSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩ := rfl
  have hSh4L : friSkelSh4.link = 5 := rfl
  have hReqSym : ELFRead.require (120 % 24 == 0) = some () := rfl
  have hDivSym : 120 / 24 = 5 := rfl
  have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
  have hReqRela : ELFRead.require (0 % 24 == 0) = some () := rfl
  have hRela0 : (List.range (0 / 24)).mapM (fun index =>
      ELFRead.relocation ⟨⟨[]⟩⟩ friSkelSymsVal.toArray (index * 24)) = some [] := rfl
  unfold ELFRead.parseL
  rw [hWin, hHdr, friOpt_bind_some]
  simp only [hHdrSC, hHdrSN, hHdrSE, hHdrSO, hHasRo, hReq1, hReq2, hReq3, ↓reduceIte, friOpt_bind_some]
  rw [hDrop, hShdrs, friOpt_bind_some]
  rw [hNames, friOpt_bind_some]
  rw [hSh8O, hSh8S, hs8, friOpt_bind_some]
  rw [hSecs, friOpt_bind_some]
  rw [hSec1, friOpt_bind_some]
  rw [hSec4, friOpt_bind_some]; dsimp only
  rw [hSh4L, hSec5, friOpt_bind_some]; dsimp only
  rw [hSymSz, hReqSym, friOpt_bind_some]
  rw [hDivSym, hSyms, friOpt_bind_some]
  rw [hSec2, friOpt_bind_some]; dsimp only
  rw [hNilSz, hReqRela, friOpt_bind_some]
  rw [hRela0, friOpt_bind_some]
  rw [hSec3, friOpt_bind_some]; dsimp only
  rw [hNote, friOpt_bind_some]
  rw [hProv, friOpt_bind_some]
  rw [hSec7, friOpt_bind_some]
  rw [friOpt_pure_eq, friOpt_bind_some]
  rfl

private theorem friCheckK_of_slices (L tx ro : List UInt8)
    (hLen : L.length = 28672) (htx : tx.length = 19544) (hro : ro.length = 8128)
    (hWin : ELFRead.window L 0 64 = ⟨⟨friSkelHdr⟩⟩)
    (hDrop : L.drop 28096 = friSkelShdrs)
    (hs0 : ELFRead.sliceL L 28672 0 0 = some ⟨⟨[]⟩⟩)
    (hs1 : ELFRead.sliceL L 28672 64 19544 = some ⟨⟨tx⟩⟩)
    (hs2 : ELFRead.sliceL L 28672 19608 0 = some ⟨⟨[]⟩⟩)
    (hs3 : ELFRead.sliceL L 28672 19608 116 = some ⟨⟨friSkelNote⟩⟩)
    (hs4 : ELFRead.sliceL L 28672 19728 120 = some ⟨⟨friSkelSymtab⟩⟩)
    (hs5 : ELFRead.sliceL L 28672 19848 38 = some ⟨⟨friSkelStrings.bytes⟩⟩)
    (hs6 : ELFRead.sliceL L 28672 19886 0 = some ⟨⟨[]⟩⟩)
    (hs7 : ELFRead.sliceL L 28672 19888 8128 = some ⟨⟨ro⟩⟩)
    (hs8 : ELFRead.sliceL L 28672 28016 79 = some ⟨⟨friSkelSectionStrings.bytes⟩⟩) :
    ELF.checkK (mkFriWorkerObjParam tx ro) ⟨⟨L⟩⟩ = true := by
  have ⟨hS0, hS2, hS3, hS4, hS5, hS6, hS8, hT5, hT8, hNoteName, hNoteType⟩ := friSkel_meta_checks
  have hS1 : ELF.sectionShapeK true 1 ⟨friSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩ = true := by
    unfold ELF.sectionShapeK friSkelSh1; simp [ELF.bytesEq]
  have hS7 : ELF.sectionShapeK true 7 ⟨friSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩ = true := by
    unfold ELF.sectionShapeK friSkelSh7; simp [ELF.bytesEq]
  have hParse := friParseL_of_slices L tx ro hWin hDrop hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
  unfold ELF.checkK
  change (match ELFRead.parseL L L.length with
          | none => false
          | some v => ELF.checkViewK (mkFriWorkerObjParam tx ro) L L.length v) = true
  rw [hLen, hParse]
  dsimp only
  have hExpOk : ELF.exportsOkK (mkFriWorkerObjParam tx ro) = true := by
    unfold ELF.exportsOkK mkFriWorkerObjParam
    have h1 : decide (["cx_init", "cx_worker"].Nodup) = true := by decide
    have h2 : (["cx_init", "cx_worker"].all ELF.validNameK) = true := by decide
    simp only [List.map_cons, List.map_nil, h1, h2, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    change decide (15706 < tx.length) = true
    rw [htx]; decide
  have hRoExpOk : ELF.rodataExportsOkK (mkFriWorkerObjParam tx ro) = true := by
    unfold ELF.rodataExportsOkK mkFriWorkerObjParam
    have h1 : decide (["cx_init", "cx_worker", "cryptix_fri_rodata"].Nodup) = true := by decide
    have h2 : (["cryptix_fri_rodata"].all ELF.validNameK) = true := by decide
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      h1, h2, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    change decide (0 + 8128 ≤ ro.length) = true
    rw [hro]; decide
  have hValidName : ELF.validNameK "cx_init" = true := by decide
  have hTxEq : ELF.bytesEq ⟨⟨tx⟩⟩ ⟨⟨tx⟩⟩ = true := by simp [ELF.bytesEq]
  have hRoEq : ELF.optBytesEq (some ⟨⟨ro⟩⟩) (some ⟨⟨ro⟩⟩) = true := by simp [ELF.optBytesEq, ELF.bytesEq]
  have hTxSz : (⟨⟨tx⟩⟩ : ByteArray).size = 19544 := htx
  have hRoSz : (⟨⟨ro⟩⟩ : ByteArray).size = 8128 := hro
  have hNoteSz : (⟨⟨friSkelNote⟩⟩ : ByteArray).size = 116 := friSkel_lengths.2.1
  have hSymSz : (⟨⟨friSkelSymtab⟩⟩ : ByteArray).size = 120 := friSkel_lengths.2.2.1
  have hStrSz : (⟨⟨friSkelStrings.bytes⟩⟩ : ByteArray).size = 38 := friSkel_lengths.2.2.2.1
  have hShstrSz : (⟨⟨friSkelSectionStrings.bytes⟩⟩ : ByteArray).size = 79 := friSkel_lengths.2.2.2.2.1
  have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
  have hSymsSz : friSkelSymsVal.toArray.size = 5 := rfl
  have hLayout : ELF.layoutK L 28672
      ⟨friSkelHdrVal,
       #[⟨friSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
         ⟨friSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
         ⟨friSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
         ⟨friSkelSh3, ".note.ixcc".toUTF8, ⟨⟨friSkelNote⟩⟩⟩,
         ⟨friSkelSh4, ".symtab".toUTF8, ⟨⟨friSkelSymtab⟩⟩⟩,
         ⟨friSkelSh5, ".strtab".toUTF8, ⟨⟨friSkelStrings.bytes⟩⟩⟩,
         ⟨friSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
         ⟨friSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
         ⟨friSkelSh8, ".shstrtab".toUTF8, ⟨⟨friSkelSectionStrings.bytes⟩⟩⟩],
       ⟨⟨tx⟩⟩, friSkelSymsVal.toArray, #[], friSkelNoteVal, .ixir2 friClaimRoot.hash, some ⟨⟨ro⟩⟩⟩ = true := by
    unfold ELF.layoutK ELF.sectionLayoutK
    simp only [Option.isSome_some, ↓reduceIte,
      List.length_cons, List.length_nil,
      List.range_succ, List.range_zero,
      List.all_append, List.all_cons, List.all_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8,
      hT5, hT8, hNoteName, hNoteType, hRoEq,
      hTxSz, hRoSz, hNoteSz, hSymSz, hStrSz, hShstrSz, hNilSz, hSymsSz,
      Option.map_some, beq_self_eq_true, Bool.not_true,
      Bool.true_or, Bool.or_true, Bool.true_and, Bool.and_true,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    simp only [friSkelHdrVal, friSkelSh0, friSkelSh1, friSkelSh2, friSkelSh3, friSkelSh4, friSkelSh5, friSkelSh6, friSkelSh7, friSkelSh8,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      Option.map_some, beq_self_eq_true]
    repeat (first | apply And.intro | decide)
  have hMatch0 : (mkFriWorkerObjParam tx ro).encoded.blockOffsets[(mkFriWorkerObjParam tx ro).entryBlock.toNat]? = some 0 := rfl
  have hSym2 : friSkelSymsVal.toArray[2]? = some ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 19544⟩ := rfl
  unfold ELF.checkViewK ELF.relocationBoundsK
  rw [hMatch0, hSym2]
  dsimp only
  rw [hLayout, hExpOk, hRoExpOk]
  unfold ELF.expectedSymbols ELF.entryMeaning ELF.exportMeaning ELF.rodataMeaning
  simp only [mkFriWorkerObjParam, hValidName, hTxEq, hRoEq, hTxSz,
    friSkelSymsVal, ELF.symbolMeaning, ELF.expectedProvenance, friWorkerProvenance,
    List.map_cons, List.map_nil, List.all_nil,
    List.cons_append, List.nil_append,
    friArray_mk_toList, beq_self_eq_true, Bool.true_and, Bool.and_true]
  decide

private theorem friCheckK_param_eq (tx ro : List UInt8) (htx : tx.length = 19544) (hro : ro.length = 8128) :
    ELF.checkK (mkFriWorkerObjParam tx ro) ⟨⟨friElfObjParam tx ro⟩⟩ = true := by
  have hLen := friElfObjParam_len tx ro htx hro
  have ⟨hWin, hDrop, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := friElfObjParam_slices tx ro htx hro
  exact friCheckK_of_slices (friElfObjParam tx ro) tx ro hLen htx hro hWin hDrop hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8

/-- **Theorem 1 (`friProverElf_valid`):**
On the emitted 64 B-`B2M16`-provenance `cryptix-fri-prover` ELF64 worker object:
1. `ELF.checkK` (`ELFCheckK`) succeeds (`= true`);
2. `ELF.check` (`ELFValidate`) succeeds (`= true`) and yields `ELF.Valid`;
3. `ELFRead.parse` succeeds (`isSome = true`) with exact 64-byte `B2M16` `Provenance.ixir2`
   and strictly read-only `.rodata` (`SHT_PROGBITS`, `SHF_ALLOC` non-writable non-executable, `8,128 B`). -/
theorem friProverElf_valid :
    ELF.checkK friWorkerObjInput friWorkerObjBytes = true ∧
    ELF.check friWorkerObjInput friWorkerObjBytes = true ∧
    ELF.Valid friWorkerObjInput friWorkerObjBytes ∧
    (ELFRead.parse friWorkerObjBytes).isSome = true ∧
    (∃ view, ELFRead.parse friWorkerObjBytes = some view ∧
      view.provenance = .ixir2 friClaimRoot.hash ∧
      friClaimRoot.hash.size = 64 ∧
      view.rodata = some friRodata) := by
  have hBytesEq : friWorkerObjBytes = ⟨⟨friElfObjParam friWorkerTextList friRodataList⟩⟩ := by
    unfold friWorkerObjBytes friWorkerObjList
    rw [friWorkerObjInput_eq_param,
      friWriteK_param_eq friWorkerTextList friRodataList friWorkerTextList_length friRodataList_length]
  have hCheckK : ELF.checkK friWorkerObjInput friWorkerObjBytes = true := by
    rw [friWorkerObjInput_eq_param, hBytesEq]
    exact friCheckK_param_eq friWorkerTextList friRodataList friWorkerTextList_length friRodataList_length
  have hCheck : ELF.check friWorkerObjInput friWorkerObjBytes = true := by
    rwa [ELF.checkK_eq] at hCheckK
  have hValid : ELF.Valid friWorkerObjInput friWorkerObjBytes :=
    ELF.check_sound hCheck
  obtain ⟨view, hParse, hFields⟩ := hValid
  refine ⟨hCheckK, hCheck, ⟨view, hParse, hFields⟩, by rw [hParse]; rfl,
    ⟨view, hParse, hFields.provenance, friClaimRoot_size, hFields.rodata⟩⟩

/-- **Theorem 2 (`friProverElf_seccomp_and_zeroize`):**
Binds BOTH the deterministic KAT (`katMode = true`) and live OS-entropy (`katMode = false`)
`cryptix-fri-prover` `ProverShell` configurations to the full suite of machine-checked
confinement, entropy-hygiene, arena-isolation, and barrier-liveness theorems:
1. `friProverConfig_check`: segment & arena admissibility (`2 MiB` RW shared arena at
   `0x0180_0000_0000`, 4 guarded thread stacks/heaps);
2. `proverShell_postSeccomp_closed`: post-seccomp CFG (`b ≥ PB.args`) cannot escape back to
   pre-seccomp blocks;
3. `proverShell_getrandom_strictly_pre_seccomp`: `getrandom(318)` sits strictly before
   `prctl`/`seccomp`, and KAT mode emits zero entropy syscalls;
4. `proverShell_seedMix_pre_seccomp_and_auxv_fail_closed`: in-place `BLAKE2b-512("ix/v7zk/seedmix\0")`
   executes strictly pre-seccomp and missing `AT_RANDOM` / failed `getrandom` fail closed to exit 78;
5. `proverShell_seed_zeroized_on_exit`: 11-step `ByteEval.run` unconditionally wipes all 64 seed
   bytes `[ctrlBase + 48 .. +112)` to `0` on every exit path while preserving exit code `rdi`;
6. `proverSeccompBpf_kills_getrandom` & `proverSeccompBpf_kills_openat`: seccomp BPF kills
   post-confinement `getrandom(318)` and `openat(257)` with `SIGSYS`;
7. `proverSharedArena_disjoint` & `barrier_no_deadlock_progress`. -/
theorem friProverElf_seccomp_and_zeroize (katMode : Bool)
    (s : ProverShellSpec) (hCfg : s.config = friProverConfig katMode) :
    (friProverConfig katMode).check = true ∧
    (∀ (b : Nat) (hb : b < (proverShell s).blocks.size), PB.args ≤ b →
      (∀ t ∈ blockTermTargets (proverShell s).blocks[b], PB.args ≤ t) ∧
      (∀ t ∈ blockCallTargets (proverShell s).blocks[b], PB.args ≤ t)) ∧
    (PB.seedGetrandom < PB.prctl ∧ PB.prctl < PB.seccomp ∧ PB.seccomp < PB.args ∧
      (katMode = true →
        Exe.ThreadShell.blockHasSyscall
          ((proverShell s).blocks[PB.seedGetrandom]'(by rw [proverShell_blocks_size]; decide)) = false)) ∧
    (PB.seedGetrandom < PB.seedMixInit ∧ PB.seedMixInit < PB.seedMixLoop ∧
      PB.seedMixLoop < PB.seedMixFin ∧ PB.seedMixFin < PB.prctl ∧
      blockTermTargets ((proverShell s).blocks[PB.seedAuxvLoop]'(by rw [proverShell_blocks_size]; decide)) =
        [PB.message ProverMessage.seedErr, PB.seedAuxvCheck] ∧
      (katMode = false →
        blockTermTargets ((proverShell s).blocks[PB.seedGetrandom]'(by rw [proverShell_blocks_size]; decide)) =
        [PB.seedMixInit, PB.message ProverMessage.seedErr])) ∧
    (∀ {image : ByteArray} {origin : Nat} {ex : String → Option Nat},
      Exe.Shell.Valid (proverShell s) image origin ex →
      Exe.fileBase + image.size < 2 ^ 64 →
      ∀ (st : ByteEval.State),
        st.rip = Exe.Thread.Proof.blockAddr (proverShell s) origin PB.zeroizeExit →
        (∀ k < 64, st.core.memory.writable (UInt64.ofNat ctrlBase + UInt64.ofNat (48 + k)) = true) →
        ∃ st',
          ByteEval.run image Exe.Process.fetchBase 11 st = Except.ok st' ∧
          st'.rip = Exe.Thread.Proof.blockAddr (proverShell s) origin PB.exitGroup ∧
          st'.core.readReg GPR.rdi = st.core.readReg GPR.rdi ∧
          ∀ k < 64, st'.core.memory.bytes (UInt64.ofNat ctrlBase + UInt64.ofNat (48 + k)) = 0) ∧
    (∀ a0l a0h a1l a1h a2l a2h,
      evalSeccomp proverSeccompBpf
        { arch := Exe.CallSpec.auditArchX8664, nr := nrGetrandom,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some Exe.CallSpec.seccompRetKillProcess ∧
      evalSeccomp proverSeccompBpf
        { arch := Exe.CallSpec.auditArchX8664, nr := nrOpenat,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some Exe.CallSpec.seccompRetKillProcess) ∧
    (∀ i < (friProverConfig katMode).layout.maxThreads,
      (IxCC.Sys.Thread.Region.ofSegment (proverSharedArenaSegment (friProverConfig katMode))).disjoint
        (proverWorkerRegion (friProverConfig katMode) i)) ∧
    (∀ {nThreads : Nat} {st : BarrierState nThreads},
      BarrierInv nThreads st →
      (∃ tid, st.hasArrived tid = false) ∧
      ∀ (ts : List (Fin nThreads)), ts.Nodup →
        (∀ t ∈ ts, st.hasArrived t = false) →
        ts.length = nThreads - st.arrived →
        let st' := barrierRunArrivals ts st
        BarrierInv nThreads st' ∧ st'.generation = st.generation + 1 ∧
        st'.arrived = 0 ∧ st'.sense = !st.sense) := by
  have hPre := proverShell_getrandom_strictly_pre_seccomp s
  have hMix := proverShell_seedMix_pre_seccomp_and_auxv_fail_closed s
  have hDisj := proverSharedArena_disjoint (friProverConfig katMode) (friProverConfig_check katMode)
  refine ⟨friProverConfig_check katMode,
    fun b hb hge => proverShell_postSeccomp_closed s b hb hge,
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, fun hKat => hPre.2.2.2.1 (by rw [hCfg, hKat]; rfl)⟩,
    ⟨hMix.1, hMix.2.1, hMix.2.2.1, hMix.2.2.2.1, hMix.2.2.2.2.1,
      fun hOs => hMix.2.2.2.2.2.1 (by rw [hCfg, hOs]; rfl)⟩,
    fun hVal hLim st hRip hWr => proverShell_seed_zeroized_on_exit s hVal hLim st hRip hWr,
    fun a0l a0h a1l a1h a2l a2h =>
      ⟨proverSeccompBpf_kills_getrandom a0l a0h a1l a1h a2l a2h,
       proverSeccompBpf_kills_openat a0l a0h a1l a1h a2l a2h⟩,
    hDisj.2.1,
    fun hInv => barrier_no_deadlock_progress hInv⟩

/-- **Theorem 3 (`friProverElf_leafKernels_certified`):**
Certifies BOTH embedded AVX-512 leaf kernels inside `friWorkerTextList`:
1. **Verbatim byte-exact embedding** of `blake2b512_compress_8way_zmm.emitList` at
   `friBlake2bLeafOff = 3` and `goldilocks_butterfly_8way_zmm.emitList` at
   `friGoldilocksLeafOff = 8883` inside `friWorkerTextList`;
2. **Functional cryptographic & NTT soundness:** binds directly to `blake2bG8Way_sound`
   (8-way RFC 7693 BLAKE2b-512 quarter-round `mix`) and `goldilocks_butterfly_8way_sound`
   (8-way Goldilocks NTT butterfly modulo `p = 2^64 - 2^32 + 1`);
3. **ABI & binary hygiene:** BOTH kernels satisfy `leafKernel_ends_vzeroupper_ret`,
   `leafKernel_preserves_callee_saved`, `leafKernel_no_denied_control`, and
   `crypto_ntt_leafKernels_zero_hwfp` (strictly ZERO HW FP instructions in crypto/NTT!). -/
theorem friProverElf_leafKernels_certified :
    ((friWorkerTextList.drop friBlake2bLeafOff).take blake2b512_compress_8way_zmm.emitList.length =
      blake2b512_compress_8way_zmm.emitList) ∧
    ((friWorkerTextList.drop friGoldilocksLeafOff).take goldilocks_butterfly_8way_zmm.emitList.length =
      goldilocks_butterfly_8way_zmm.emitList) ∧
    (blake2b512_compress_8way_zmm.fpSeq = [] ∧ goldilocks_butterfly_8way_zmm.fpSeq = []) ∧
    (Avx2.Avx512.decodeAt blake2b512_compress_8way_zmm.emitBytes
        (blake2b512_compress_8way_zmm.emitBytes.size - 4) =
        some { instr := .vzeroupper, length := 3 } ∧
      Decode.decodeAt blake2b512_compress_8way_zmm.emitBytes
        (blake2b512_compress_8way_zmm.emitBytes.size - 1) =
        some { operation := .ret, length := 1 } ∧
      Avx2.Avx512.decodeAt goldilocks_butterfly_8way_zmm.emitBytes
        (goldilocks_butterfly_8way_zmm.emitBytes.size - 4) =
        some { instr := .vzeroupper, length := 3 } ∧
      Decode.decodeAt goldilocks_butterfly_8way_zmm.emitBytes
        (goldilocks_butterfly_8way_zmm.emitBytes.size - 1) =
        some { operation := .ret, length := 1 }) ∧
    ((∀ {st st' : Avx2.Avx512.Avx512State},
        execAvx512List blake2b512_compress_8way_zmm.avx512Seq st = Except.ok st' →
        (∀ r ∈ sysvCalleeSavedGprs, st'.core.readReg r = st.core.readReg r) ∧ st'.flags = st.flags) ∧
      (∀ {st st' : Avx2.Avx512.Avx512State},
        execAvx512List goldilocks_butterfly_8way_zmm.avx512Seq st = Except.ok st' →
        (∀ r ∈ sysvCalleeSavedGprs, st'.core.readReg r = st.core.readReg r) ∧ st'.flags = st.flags)) ∧
    ((∀ off ∈ instructionBoundaryOffsets blake2b512_compress_8way_zmm.body,
        Fp.isDeniedControlAt (blake2b512_compress_8way_zmm.emitList.drop off) = none) ∧
      (∀ off ∈ instructionBoundaryOffsets goldilocks_butterfly_8way_zmm.body,
        Fp.isDeniedControlAt (goldilocks_butterfly_8way_zmm.emitList.drop off) = none)) ∧
    (∀ {a b c d x y : Avx2.Avx512.Zmm},
      a ≠ b → a ≠ c → a ≠ d → a ≠ x → a ≠ y →
      b ≠ c → b ≠ d → b ≠ x → b ≠ y →
      c ≠ d → c ≠ x → c ≠ y → d ≠ x → d ≠ y →
      ∀ (st : Avx2.Avx512.Avx512State),
        ∃ st', execAvx512List (blake2bG8Way a b c d x y) st = Except.ok st' ∧
          st'.core.registers = st.core.registers ∧ st'.flags = st.flags ∧
          ∀ k : Fin 8,
            (Avx2.Avx512.lane64_512 (st'.readZmm a) k, Avx2.Avx512.lane64_512 (st'.readZmm b) k,
             Avx2.Avx512.lane64_512 (st'.readZmm c) k, Avx2.Avx512.lane64_512 (st'.readZmm d) k) =
            IxCC.Crypto.B2M16.mix
              (Avx2.Avx512.lane64_512 (st.readZmm a) k) (Avx2.Avx512.lane64_512 (st.readZmm b) k)
              (Avx2.Avx512.lane64_512 (st.readZmm c) k) (Avx2.Avx512.lane64_512 (st.readZmm d) k)
              (Avx2.Avx512.lane64_512 (st.readZmm x) k) (Avx2.Avx512.lane64_512 (st.readZmm y) k)) ∧
    (∀ (st : Avx2.Avx512.Avx512State) (uVec vVec wVec : Avx2.Avx512.Vec512),
      Avx2.Avx512.read512? st.core.memory (st.core.readReg GPR.rdi) = Except.ok uVec →
      Avx2.Avx512.read512? st.core.memory (st.core.readReg GPR.rsi) = Except.ok vVec →
      Avx2.Avx512.read512? st.core.memory (st.core.readReg GPR.rdx) = Except.ok wVec →
      Avx2.Avx512.read64U? st.core.memory (st.core.readReg GPR.rcx) = Except.ok goldilocksEps →
      Avx2.Avx512.read64U? st.core.memory (st.core.readReg GPR.rcx + 8) = Except.ok goldilocksP →
      Avx2.Avx512.read64U? st.core.memory (st.core.readReg GPR.rcx + 16) = Except.ok 0xFFFFFFFFFFFFFFFF →
      Memory.rangeAllowed st.core.memory.writable (st.core.readReg GPR.rdi) 64 = true →
      Memory.rangeAllowed st.core.memory.writable (st.core.readReg GPR.rsi) 64 = true →
      (∀ i j : Fin 64, st.core.readReg GPR.rdi + UInt64.ofNat i.val ≠ st.core.readReg GPR.rsi + UInt64.ofNat j.val) →
      (∀ k : Fin 8,
        (Avx2.Avx512.lane64_512 uVec k).toNat < goldilocksP.toNat ∧
        (Avx2.Avx512.lane64_512 vVec k).toNat < goldilocksP.toNat ∧
        (Avx2.Avx512.lane64_512 wVec k).toNat < goldilocksP.toNat) →
      ∃ st' uOut vOut,
        execAvx512List goldilocks_butterfly_8way_zmm.avx512Seq st = Except.ok st' ∧
        st'.core.registers = st.core.registers ∧ st'.flags = st.flags ∧
        Avx2.Avx512.read512? st'.core.memory (st.core.readReg GPR.rdi) = Except.ok uOut ∧
        Avx2.Avx512.read512? st'.core.memory (st.core.readReg GPR.rsi) = Except.ok vOut ∧
        ∀ k : Fin 8,
          let u := (Avx2.Avx512.lane64_512 uVec k).toNat
          let v := (Avx2.Avx512.lane64_512 vVec k).toNat
          let w := (Avx2.Avx512.lane64_512 wVec k).toNat
          let p := goldilocksP.toNat
          let u' := (Avx2.Avx512.lane64_512 uOut k).toNat
          let v' := (Avx2.Avx512.lane64_512 vOut k).toNat
          u' < p ∧ v' < p ∧ u' = (u + v * w) % p ∧ v' = (u + p - (v * w) % p) % p) := by
  obtain ⟨tail, hDecomp⟩ := friWorkerTextList_decomp
  have hB2Ver := all_shipped_leafKernels_verified blake2b512_compress_8way_zmm (by simp)
  have hGlVer := all_shipped_leafKernels_verified goldilocks_butterfly_8way_zmm (by simp)
  have hZeroFp := crypto_ntt_leafKernels_zero_hwfp
  refine ⟨?_, ?_, ⟨hZeroFp.2.1, hZeroFp.2.2⟩,
    ⟨hB2Ver.2.2.2.1, hB2Ver.2.2.2.2, hGlVer.2.2.2.1, hGlVer.2.2.2.2⟩,
    ⟨(leafKernel_preserves_callee_saved blake2b512_compress_8way_zmm hB2Ver.1).1,
     (leafKernel_preserves_callee_saved goldilocks_butterfly_8way_zmm hGlVer.1).1⟩,
    ⟨hB2Ver.2.2.1, hGlVer.2.2.1⟩,
    fun hab hac had hax hay hbc hbd hbx hby hcd hcx hcy hdx hdy st =>
      blake2bG8Way_sound hab hac had hax hay hbc hbd hbx hby hcd hcx hcy hdx hdy st,
    fun st uVec vVec wVec hu hv hw hEps hP hOnes hWrU hWrV hDisj hCan =>
      goldilocks_butterfly_8way_sound st uVec vVec wVec hu hv hw hEps hP hOnes hWrU hWrV hDisj hCan⟩
  · rw [friBlake2bLeafOff_eq, hDecomp]
    have hPre : ([0x31, 0xC0, 0xC3] : List UInt8).length = 3 := rfl
    have hSeg := drop_take_seg [0x31, 0xC0, 0xC3] blake2b512_compress_8way_zmm.emitList
      (goldilocks_butterfly_8way_zmm.emitList ++ tail) 3 blake2b512_compress_8way_zmm.emitList.length hPre rfl
    simp only [List.append_assoc] at hSeg ⊢
    exact hSeg
  · rw [friGoldilocksLeafOff_eq, hDecomp]
    have hPre : ([0x31, 0xC0, 0xC3] ++ blake2b512_compress_8way_zmm.emitList).length = 8883 := by
      simp [blake2bLeaf_emitList_length]
    have hSeg := drop_take_seg ([0x31, 0xC0, 0xC3] ++ blake2b512_compress_8way_zmm.emitList)
      goldilocks_butterfly_8way_zmm.emitList tail 8883 goldilocks_butterfly_8way_zmm.emitList.length hPre rfl
    exact hSeg

private theorem encodeUnifiedBodyV1_size_lt_fri
    (coreRoot claimRoot : IxCC.Crypto.B2M16.AddressV1)
    (hCore : coreRoot.hash.size = 64) (hClaim : claimRoot.hash.size = 64)
    (isa stack mask : UInt64) :
    (encodeUnifiedBodyV1 {
      coreB2m16Root := coreRoot
      publicPropertyClaim := claimRoot
      isaFeatureMask := isa
      ctVerified := false
      fpContract := .noHwFp
      bounds := { maxStackBytes := stack, seccompEnabled := true, allowedSyscallMask := mask }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    }).size < u64Limit := by
  let inner := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
  have hBodyEq : encodeUnifiedBodyV1 {
      coreB2m16Root := coreRoot
      publicPropertyClaim := claimRoot
      isaFeatureMask := isa
      ctVerified := false
      fpContract := .noHwFp
      bounds := { maxStackBytes := stack, seccompEnabled := true, allowedSyscallMask := mask }
      privateComm? := none
      innerPayload := inner
    } =
      let buf := appendBytes ByteArray.empty coreRoot.hash
      let buf := appendBytes buf claimRoot.hash
      let buf := putU64LE buf isa
      let buf := putBool buf false
      let buf := putFpContract buf .noHwFp
      let buf := putU64LE buf stack
      let buf := putBool buf true
      let buf := putU64LE buf mask
      let buf := buf.push 0x00
      let buf := putNatLE 8 buf inner.size
      appendBytes buf inner := rfl
  rw [hBodyEq]
  dsimp only
  simp only [putU64LE, putBool, putFpContract, putNatLE, appendBytes,
    ByteArray.size, ByteArray.data_push, Array.size_append, Array.size_push]
  have hInnerSz : inner.data.size < 1024 := by decide
  change _ < 2 ^ 64
  have hCoreD : coreRoot.hash.data.size = 64 := hCore
  have hClaimD : claimRoot.hash.data.size = 64 := hClaim
  have hEmp : ByteArray.empty.data.size = 0 := rfl
  rw [hEmp, hCoreD, hClaimD]
  omega

/-- **Theorem 4 (`friProverElf_trailer_integrity`):**
For ANY emitted `cryptix-fri-prover` executable `e : EmittedFriProverElf katMode`
(both KAT `mode = 1` and OS-entropy `mode = 0`), proves the complete red-team hardened
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` integrity contract:
1. Exact core prefix recovery (`Exe.Cert.zeroShdr (extract 0 coreBytes.size) = coreBytes`);
2. Strict `0xCC` (`INT3`) RX page-tail trap sled (`[coreBytes.size, alignUp coreBytes.size 4096)`);
3. Exact `.ix.cert` trailer payload placement (`e.e909Bytes`);
4. Lossless `BinaryCert.decodeUnifiedV1 e.e909Bytes = .ok e.unifiedCert`;
5. Exact 64-byte `B2M16` commitment binding `zeroShdr e.coreBytes` (covering the entire ELF
   headers, `.text`, and `.rodata`), `publicPropertyClaim = friClaimRoot`,
   `fpContract = .noHwFp` (`0x00`), and `seccompEnabled = true`! -/
theorem friProverElf_trailer_integrity {katMode : Bool} (e : EmittedFriProverElf katMode) :
    Exe.Cert.zeroShdr (e.fullElfBytes.extract 0 e.coreBytes.size) = e.coreBytes ∧
    (∀ i, e.coreBytes.size ≤ i →
      i < Exe.alignUp e.coreBytes.size Exe.Cert.certPageSize →
      e.fullElfBytes.data[i]? = some Exe.Cert.trapByte) ∧
    (let pageEnd := Exe.alignUp e.coreBytes.size Exe.Cert.certPageSize
     e.fullElfBytes.extract pageEnd (pageEnd + e.e909Bytes.size) = e.e909Bytes) ∧
    decodeUnifiedV1 e.e909Bytes = .ok e.unifiedCert ∧
    e.unifiedCert.payload.coreB2m16Root =
      IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes) ∧
    e.unifiedCert.payload.coreB2m16Root.hash.size = 64 ∧
    e.unifiedCert.payload.publicPropertyClaim = friClaimRoot ∧
    e.unifiedCert.payload.fpContract = .noHwFp ∧
    e.unifiedCert.payload.fpContract.toUInt8 = 0x00 ∧
    e.unifiedCert.payload.bounds.seccompEnabled = true := by
  have hChk := Exe.Cert.checkTrailer_attachTrailer e.hTrailer
  have hBodyLt : (encodeUnifiedBodyV1 (mkFriUnifiedCert e.coreBytes).payload).size < u64Limit :=
    encodeUnifiedBodyV1_size_lt_fri
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes))
      friClaimRoot
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _)
      friClaimRoot_size
      friIsaFeatureMask
      (UInt64.ofNat (friProverConfig true).layout.stack)
      friAllowedSyscallMask
  have hRt := decodeUnifiedV1_encodeUnifiedV1 (mkFriUnifiedCert e.coreBytes)
    (mkFriUnifiedCert_wf e.coreBytes) hBodyLt
  refine ⟨Exe.Cert.checkTrailer_core_eq hChk, Exe.Cert.checkTrailer_sled_int3 hChk,
    (Exe.Cert.checkTrailer_payload_eq hChk).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.hE909Def, e.hCertDef]; exact hRt
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; exact IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl

end IxCC.X86.Exe.Thread.FriProverElf
