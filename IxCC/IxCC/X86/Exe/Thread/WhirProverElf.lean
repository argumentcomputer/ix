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
# `IxCC.X86.Exe.Thread.WhirProverElf`: Standalone Zero-Rust Static x86-64 `cryptix-whir-prover` `ELF64 || E9 09` Emitter

Emits, formally certifies, and packages a standalone zero-libc, zero-Rust static Linux x86-64
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` (`fpContract = 0x00 = noHwFp`,
`seccompEnabled = true`, 64 B `B2M16` provenance) executable implementing a full Goldilocks
(`p = 2^64 - 2^32 + 1`) + `Fp^5` (`X^5 - 3`) multi-threaded odd-characteristic WHIR prover
supporting BOTH `Ix 0.6.0` modes:

* **Transparent `v7-whir-128` (`[0xF9, 0x04, 0x00, 0x06]`):**
  Bit-for-bit identical to `Cryptix.CertiWHIR.Prover.proveTransparentMulti` AND Rust
  `whir-prover` (`5,940 B` multi-column `C = 2, N = 2^8, b_0 = 3, k = 2, queries = [6, 4], qpow = 4`).
* **Hiding ZOOK MSB-Blinded `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`):**
  Exact `P0-1.1` strict Fiat-Shamir order (`root_0` → observe `maskTarget` under `.whirSumcheck`
  strictly BEFORE squeezing `zookRho` and `batchGamma`), exact `P0-1.2` unconditional MSB witness
  blinding (`P_ext(X) = P_col(X) + X^N P_rnd(X)` in a single combined `(C + 5)`-column Round-0
  salted Merkle tree), `64 B` keyed `BLAKE2b-512("ix/v7zk/salt\0\0\0\0")` leaf salts, and
  `P1-1.A` mandatory `zkSeed.size ≥ 32` fail-closed enforcement — bit-for-bit identical to
  `Cryptix.CertiWHIR.Prover.proveZkMultiChecked`!
* **Shell & Confinement (`ProverShell`):**
  - Pre-seccomp OS-entropy harvesting (`AT_RANDOM (25)` 16 B || `getrandom (318)` 32 B mixed
    in-place via `BLAKE2b-512("ix/v7zk/seedmix\0")`) in live OS mode (`katMode = false`), OR
    deterministic 32 B KAT seed injection (`katMode = true`, zero entropy syscalls);
  - Strict `proverSeccompBpf` confinement (31-insn cBPF extending `threadSeccompBpf`'s 29-insn
    filter strictly with `FUTEX_WAKE`/`FUTEX_WAKE_PRIVATE` for the persistent barrier; kills
    post-seccomp `getrandom (318)` and `openat (257)` with `SIGSYS`);
  - Dedicated 2 MiB `MADV_HUGEPAGE` RW shared prover arena at `proverSharedArenaBase = 0x0180_0000_0000`,
    persistent sense-reversing `futex` barrier across `nThreads ∈ {1, 2, 4}`, raw binary `stdout`
    (`OutputMode.rawBytesSlice`), and unconditional 64 B seed zeroization (`PB.zeroizeExit`) on
    every exit path (plus in-worker arena seed/key wipe before returning).
* **Verified AVX-512 Leaf Kernels (`Avx512.LeafKernel`):**
  - Embeds `blake2b512_compress_8way_zmm` (proved via `blake2bG8Way_sound`) verbatim for 8-way
    vertical `BLAKE2b-512` Merkle leaf hashing (1..3 blocks), Merkle 2-to-1 pair compression,
    `v7-zk` 64 B keyed leaf salt derivation, 8-way single-block WHIR PoW grinding, `V7Challenger`,
    and `ZookMsb` CSPRNG.
  - Embeds `goldilocks_butterfly_8way_zmm` (proved via `goldilocks_butterfly_8way_sound`)
    verbatim for 8-way radix-2 Cooley–Tukey DIT coset RS encoding of BOTH Round-0 base columns
    and Round-1 `Fp^5` coordinate polynomials.
  - Strictly integer + integer AVX-512 (`usesHwFp = false`, `fpContract = .noHwFp = 0x00`).
* **Runtime CLI (`arity = 4`):** `./cryptix-whir-prover <nThreads> <zkFlag> <zkSeedBytes>`
  - `nThreads ∈ {1, 2, 4}` (deterministic `1T == 2T == 4T` bit-identical output in KAT mode!).
  - `zkFlag = 0`: transparent `v7-whir-128` (`[0xF9, 0x04, 0x00, 0x06]`), streams raw wire proof
    directly to `stdout`.
  - `zkFlag = 1`: hiding ZOOK MSB-blinded `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`), enforces
    `zkSeedBytes ≥ 32` AND non-zero 32 B seed fail-closed (`exit = 68`, 0 bytes `stdout` on violation!).
* **Machine-Checked Static Binary Certification Theorems (zero `sorry`/`admit`/`axiom`/`native_decide`,
  strictly `⊆ [propext, Classical.choice, Quot.sound]`):**
  1. `whirProverElf_valid`
  2. `whirProverElf_seccomp_confined`
  3. `whirProverElf_trailer_integrity`
  4. `whirProverElf_avx512_certified`
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Thread.WhirProverElf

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

/-! ## Section 1: `Ix 0.6.0` WHIR Parameters, `P1-1.A` Seed Validation, & Pure-Lean Reference Prover/Verifier

Matches `Cryptix.CertiWHIR.{Params,Multilinear,Sumcheck,Wire,Verify,VerifyZk}` and
`Cryptix.CertiWHIR.Prover.{Multilinear,Sumcheck,Merkle,ZookMsb,Prover}` bit-for-bit!
-/

/-- Goldilocks modulus `p = 2^64 - 2^32 + 1`. -/
def whirP64 : UInt64 := 0xFFFFFFFF00000001
/-- Goldilocks reduction constant `ε = 2^32 - 1`. -/
def whirEps64 : UInt64 := 0x00000000FFFFFFFF
/-- Coset shift `g = 7` (matching `Goldilocks.generator`). -/
def whirCosetShift : UInt64 := 7
/-- Multiplicative inverse of `2` in Goldilocks: `(p + 1) / 2 = 0x7FFFFFFF80000001`. -/
def whirInvTwo : UInt64 := 0x7FFFFFFF80000001

/-- Minimum mandatory ZK entropy seed length (`P1-1.A`: 32 bytes / 256 bits, fail-closed). -/
def minWhirZkSeedBytes : Nat := 32

/-- Locked WHIR parameters matching `CryptixTest.CertiWHIR.rustKatParamsTransparent` / `rustKatParamsZk`. -/
def whirLogNumRows : Nat := 8
def whirNumCols : Nat := 2
def whirLogBlowup0 : Nat := 3
def whirFoldingFactor : Nat := 2
def whirLeafLen : Nat := 4
def whirDomainShrink : Nat := 1
def whirLogFinalPolyLen : Nat := 4
def whirOodSamples : Nat := 2
def whirQueryPowBits : Nat := 4
def whirQueries0 : Nat := 6
def whirQueries1 : Nat := 4
def whirNumRounds : Nat := 2
def whirZookMaskBaseCols : Nat := 5

@[inline] def glCanon (x : UInt64) : UInt64 :=
  if x < whirP64 then x else x - whirP64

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

/-- Primitive `2^bits`-th root of unity in Goldilocks (`7^((p - 1) / 2^bits)`). -/
def twoAdicGen (bits : Nat) : UInt64 :=
  if bits > 32 then 1 else glPow 7 ((Goldilocks.modulus - 1) >>> bits)

/-- Bit reversal of the low `bits` bits of `n` (matching `Cryptix.CertiWHIR.bitRev`). -/
def bitRev (n bits : Nat) : Nat :=
  go bits 0 n
where
  go : Nat → Nat → Nat → Nat
    | 0, acc, _ => acc
    | k + 1, acc, v => go k ((acc <<< 1) ||| (v &&& 1)) (v >>> 1)

/-- Powers `#[1, g, g^2, ..., g^(n - 1)]` modulo `p`. -/
def powersU64 (g : UInt64) (n : Nat) : Array UInt64 :=
  go n 1 (Array.mkEmpty n)
where
  go : Nat → UInt64 → Array UInt64 → Array UInt64
    | 0, _, acc => acc
    | k + 1, cur, acc => go k (glMul cur g) (acc.push cur)

private theorem powersU64_go_size (g : UInt64) :
    ∀ (k : Nat) (cur : UInt64) (acc : Array UInt64),
      (powersU64.go g k cur acc).size = acc.size + k
  | 0, _, acc => by simp [powersU64.go]
  | k + 1, cur, acc => by
      simp only [powersU64.go, powersU64_go_size, Array.size_push]
      omega

private theorem powersU64_size (g : UInt64) (n : Nat) : (powersU64 g n).size = n := by
  unfold powersU64
  rw [powersU64_go_size]
  simp

/-- Exact `CryptixTest.CertiWHIR.ProverTests.rustKatCols` (`makeCols 8 2 5`):
2 base-field witness columns of length `256` (`(r * 17 + c * 31 + 5) % 10007`). -/
def whirBaseCols : Array (Array UInt64) :=
  Array.ofFn (n := whirNumCols) fun c =>
    Array.ofFn (n := 1 <<< whirLogNumRows) fun r =>
      ((r.val * 17 + c.val * 31 + 5) % 10007).toUInt64

/-- Exact `CryptixTest.CertiWHIR.ProverTests.rustKatEvalPoint` (`makeEvalPoint 8 3`):
8-coordinate `Fp5` multilinear evaluation point. -/
def whirEvalPoint : Array Fp5 :=
  Array.ofFn (n := whirLogNumRows) fun i =>
    ⟨⟨(i.val * 13 + 3).toUInt64⟩,
     ⟨(i.val * 13 + 10).toUInt64⟩,
     ⟨(i.val * 13 + 17).toUInt64⟩,
     ⟨(i.val * 13 + 24).toUInt64⟩,
     ⟨(i.val * 13 + 31).toUInt64⟩⟩

/-! ### Exact `Cryptix.CertiWHIR` Domain Tags, `V7Challenger`, Multilinear, & Merkle Reference -/

private def pushU64LE (bs : ByteArray) (v : UInt64) : ByteArray :=
  pushWord64 bs v

private def pushExt5 (bs : ByteArray) (e : Fp5) : ByteArray :=
  pushWord64 (pushWord64 (pushWord64 (pushWord64 (pushWord64 bs e.c0.val) e.c1.val) e.c2.val) e.c3.val) e.c4.val

private def pushDigest64 (bs : ByteArray) (d : Digest64) : ByteArray :=
  bs ++ d.toBytes

/-- Exact 16-byte RFC 7693 `personal` tags bit-identical to `Cryptix.CertiFRI.P3.V7.Blake2bDomain`
and `Cryptix.CertiWHIR.Prover.{Merkle,ZookMsb}`! -/
def persWhirTxInit   : ByteArray := "ix/whir/txinit00".toUTF8
def persWhirAbsorb   : ByteArray := "ix/whir/absorb00".toUTF8
def persWhirSqueeze  : ByteArray := "ix/whir/squeez00".toUTF8
def persWhirLeaf     : ByteArray := "ix/whir/leaf0000".toUTF8
def persWhirZkLeaf   : ByteArray := "ix/whir/zkleaf00".toUTF8
def persWhirNode     : ByteArray := "ix/whir/node0000".toUTF8
def persWhirPow      : ByteArray := "ix/whir/pow00000".toUTF8
def persWhirOod      : ByteArray := "ix/whir/ood00000".toUTF8
def persWhirSumcheck : ByteArray := "ix/whir/sumchk00".toUTF8
def persZkSeedMix    : ByteArray := ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f,
                                                   0x73, 0x65, 0x65, 0x64, 0x6d, 0x69, 0x78, 0x00]
def persZkCsprng     : ByteArray := ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f,
                                                   0x63, 0x73, 0x70, 0x72, 0x6e, 0x67, 0x00, 0x00]
def persZkSalt       : ByteArray := ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f,
                                                   0x73, 0x61, 0x6c, 0x74, 0x00, 0x00, 0x00, 0x00]

def initStateOfPers (p : ByteArray) : Digest64 :=
  initState512 ByteArray.empty p

def eqEvalTableRef (point : Array Fp5) : Array Fp5 :=
  go point.size 0 #[Fp5.one]
where
  pushScaled (src : Array Fp5) (s : Fp5) : Nat → Nat → Array Fp5 → Array Fp5
    | 0, _, dst => dst
    | k + 1, i, dst => pushScaled src s k (i + 1) (dst.push (Fp5.mul (src.getD i Fp5.zero) s))
  go : Nat → Nat → Array Fp5 → Array Fp5
    | 0, _, tab => tab
    | k + 1, idx, tab =>
      let r := point.getD idx Fp5.zero
      let omr := Fp5.sub Fp5.one r
      let len := tab.size
      let next := pushScaled tab omr len 0 (Array.mkEmpty (2 * len))
      let next := pushScaled tab r len 0 next
      go k (idx + 1) next

def dotBaseExt5Ref (a : Array UInt64) (b : Array Fp5) : Fp5 :=
  go a.size 0 Fp5.zero
where
  go : Nat → Nat → Fp5 → Fp5
    | 0, _, acc => acc
    | k + 1, i, acc =>
      go k (i + 1) (Fp5.add acc (Fp5.mulBase ⟨a.getD i 0⟩ (b.getD i Fp5.zero)))

/-- Exact evaluation targets `#[f̃_0(whirEvalPoint), f̃_1(whirEvalPoint)]` matching `rustKatTargets`. -/
def whirTargets : Array Fp5 :=
  let w0 := eqEvalTableRef whirEvalPoint
  Array.ofFn (n := whirNumCols) fun c => dotBaseExt5Ref (whirBaseCols.getD c.val #[]) w0

/-- Canonical WHIR parameter seed header matching `Cryptix.CertiWHIR.WhirParams.encodeSeedHeader`. -/
def whirEncodeSeedHeader (zk : Bool) : ByteArray :=
  let hdr : ByteArray := if zk then ⟨#[0xF9, 0x05, 0x00, 0x06]⟩ else ⟨#[0xF9, 0x04, 0x00, 0x06]⟩
  let bs := pushU64LE hdr whirLogNumRows.toUInt64
  let bs := pushU64LE bs whirNumCols.toUInt64
  let bs := pushU64LE bs whirLogBlowup0.toUInt64
  let bs := pushU64LE bs whirFoldingFactor.toUInt64
  let bs := pushU64LE bs whirDomainShrink.toUInt64
  let bs := pushU64LE bs whirLogFinalPolyLen.toUInt64
  let bs := pushU64LE bs whirOodSamples.toUInt64
  let bs := pushU64LE bs whirQueryPowBits.toUInt64
  let bs := pushU64LE bs (if zk then 64 else 0)
  let bs := pushU64LE bs whirNumRounds.toUInt64
  let bs := pushU64LE bs whirQueries0.toUInt64
  pushU64LE bs whirQueries1.toUInt64

def whirChalInitState (zk : Bool) : Digest64 :=
  let bs0 := whirEncodeSeedHeader zk
  let bs1 := whirEvalPoint.foldl pushExt5 bs0
  let bs2 := whirTargets.foldl pushExt5 bs1
  let txHash := hashWithInit (initStateOfPers persWhirTxInit) bs2
  let seed := pushDigest64 ByteArray.empty txHash
  let msg := (pushDigest64 (pushU64LE ByteArray.empty 0) Digest64.zero) ++ seed
  hashWithInit (initStateOfPers persWhirAbsorb) msg

/-- `P1-1.A` fail-closed ZK seed validation (`zkSeed.size ≥ 32`). -/
def validateWhirZkSeed (zkSeed : ByteArray) : Except String ByteArray :=
  if zkSeed.size < minWhirZkSeedBytes then
    .error s!"WhirProverElf: .zk mode requires zkSeed.size >= {minWhirZkSeedBytes} (got {zkSeed.size} bytes)"
  else
    .ok zkSeed

/-- Exact match to `Cryptix.CertiWHIR.Prover.normalizeSeed32`. -/
def normalizeSeed32Ref (seed : ByteArray) : ByteArray :=
  if seed.size == 32 then seed
  else (hashWithInit (initStateOfPers persZkSeedMix) seed).toBytes.extract 0 32

/-- Exact match to `Cryptix.CertiWHIR.Prover.deriveSubSeed`. -/
def deriveSubSeedRef (masterSeed : ByteArray) (tag idx : UInt64) : ByteArray :=
  let key32 := normalizeSeed32Ref masterSeed
  let h0 := initState 64 32 ByteArray.empty persZkSeedMix
  let h1 := compress h0 (bytesBlock key32 0) 128 0 false
  let d := compress h1 ⟨tag, idx, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 144 0 true
  d.toBytes.extract 0 32

/-- Exact match to `Cryptix.CertiWHIR.Prover.csprngBaseVec` (for `count ≤ 4096`). -/
def csprngBaseVecRef (seed : ByteArray) (count : Nat) : Option (Array UInt64) :=
  let key32 := normalizeSeed32Ref seed
  let h0 := initState 64 32 ByteArray.empty persZkCsprng
  let h1 := compress h0 (bytesBlock key32 0) 128 0 false
  let pushWord (w : UInt64) (st : Nat × Array UInt64) : Nat × Array UInt64 :=
    if st.1 == 0 then st
    else if w < whirP64 then (st.1 - 1, st.2.push w)
    else st
  let rec go : Nat → UInt64 → Nat → Array UInt64 → Option (Array UInt64)
    | 0, _, need, acc => if need == 0 then some acc else none
    | fuel + 1, ctr, need, acc =>
      if need == 0 then some acc
      else
        let d := compress h1 ⟨0, ctr, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 144 0 true
        let (need', acc') :=
          pushWord d.w7 (pushWord d.w6 (pushWord d.w5 (pushWord d.w4
            (pushWord d.w3 (pushWord d.w2 (pushWord d.w1 (pushWord d.w0 (need, acc))))))))
        go fuel (ctr + 1) need' acc'
  go (count + 64) 0 count (Array.mkEmpty count)

/-- Exact match to `Cryptix.CertiWHIR.Prover.SaltDeriver`. -/
def deriveZkLeafSaltRef (saltSeed32 : ByteArray) (numLeaves leafIdx : Nat) : Digest64 :=
  let h0 := initState 64 32 ByteArray.empty persZkSalt
  let h1 := compress h0 (bytesBlock saltSeed32 0) 128 0 false
  compress h1 ⟨numLeaves.toUInt64, leafIdx.toUInt64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 144 0 true

structure WhirRefChallenger where
  state : Digest64
  round : UInt64 := 0
  pending : ByteArray := ByteArray.empty
  squeezeCtr : UInt64 := 0
  outWords : Array UInt64 := #[]
  outPos : Nat := 8

namespace WhirRefChallenger

def init (zk : Bool) : WhirRefChallenger :=
  { state := whirChalInitState zk }

def observeBytes (c : WhirRefChallenger) (bs : ByteArray) : WhirRefChallenger :=
  { c with pending := c.pending ++ bs, outWords := #[], outPos := 8 }

def observeDigest64 (c : WhirRefChallenger) (d : Digest64) : WhirRefChallenger :=
  c.observeBytes d.toBytes

def observeTagged (c : WhirRefChallenger) (pers : ByteArray) (payload : ByteArray) : WhirRefChallenger :=
  c.observeDigest64 (hashWithInit (initStateOfPers pers) payload)

def flush (c : WhirRefChallenger) : WhirRefChallenger :=
  if c.pending.size == 0 then c
  else
    let nr := c.round + 1
    let msg := (pushDigest64 (pushU64LE ByteArray.empty nr) c.state) ++ c.pending
    { c with state := hashWithInit (initStateOfPers persWhirAbsorb) msg,
             round := nr, pending := ByteArray.empty,
             squeezeCtr := 0, outWords := #[], outPos := 8 }

def squeezeBlock (c : WhirRefChallenger) : WhirRefChallenger × Array UInt64 :=
  let c := c.flush
  let msg := pushU64LE (pushDigest64 (pushU64LE ByteArray.empty c.round) c.state) c.squeezeCtr
  let d := hashWithInit (initStateOfPers persWhirSqueeze) msg
  let ws := #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]
  ({ c with squeezeCtr := c.squeezeCtr + 1, outWords := ws, outPos := 0 }, ws)

def sampleU64 (c : WhirRefChallenger) : WhirRefChallenger × UInt64 :=
  let c := c.flush
  if h : c.outPos < c.outWords.size then ({ c with outPos := c.outPos + 1 }, c.outWords[c.outPos])
  else
    let (c', ws) := c.squeezeBlock
    ({ c' with outPos := 1 }, ws.getD 0 0)

def sampleBase (c : WhirRefChallenger) (fuel : Nat := 64) : WhirRefChallenger × Option Goldilocks :=
  match fuel with
  | 0 => (c, none)
  | k + 1 =>
    let (c', w) := c.sampleU64
    if w < whirP64 then (c', some ⟨w⟩) else sampleBase c' k

def sampleExt5 (c : WhirRefChallenger) : WhirRefChallenger × Option Fp5 :=
  let (c, a0) := c.sampleBase
  let (c, a1) := c.sampleBase
  let (c, a2) := c.sampleBase
  let (c, a3) := c.sampleBase
  let (c, a4) := c.sampleBase
  match a0, a1, a2, a3, a4 with
  | some c0, some c1, some c2, some c3, some c4 => (c, some ⟨c0, c1, c2, c3, c4⟩)
  | _, _, _, _, _ => (c, none)

def grindPow (c : WhirRefChallenger) (bits : Nat) (maxTrials : Nat := 65536) :
    Option (UInt64 × WhirRefChallenger) :=
  let cf := c.flush
  let powInit := initStateOfPers persWhirPow
  let st := cf.state
  let mask : UInt64 := ((1 : UInt64) <<< bits.toUInt64) - 1
  let rec go : Nat → UInt64 → Option (UInt64 × WhirRefChallenger)
    | 0, _ => none
    | r + 1, nonce =>
      if nonce >= whirP64 then none
      else
        let d := compress powInit
          ⟨nonce, st.w0, st.w1, st.w2, st.w3, st.w4, st.w5, st.w6, st.w7, 0, 0, 0, 0, 0, 0, 0⟩
          72 0 true
        if (d.w0 &&& mask) == 0 then some (nonce, cf.observeDigest64 d)
        else go r (nonce + 1)
  go maxTrials 0

end WhirRefChallenger

private def bitRevPermuteRef (a : Array UInt64) (logN : Nat) : Array UInt64 :=
  let n := 1 <<< logN
  go n 0 a
where
  go : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, i, arr =>
      let j := bitRev i logN
      if i < j then
        let vi := arr.getD i 0
        let vj := arr.getD j 0
        go rem (i + 1) ((arr.setIfInBounds i vj).setIfInBounds j vi)
      else go rem (i + 1) arr

private def nttDitCoreRef (a : Array UInt64) (logN : Nat) : Array UInt64 :=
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
      let tw := powersU64 (twoAdicGen (s + 1)) half
      stages rem (s + 1) (stageLoop tw half (2 * half) numBlocks 0 arr)

private def cosetLdeBaseBitRevRef (coeffs : Array UInt64) (logDom : Nat) : Array UInt64 :=
  let domN := 1 <<< logDom
  let sPows := powersU64 whirCosetShift coeffs.size
  let padded := Array.ofFn (n := domN) fun i =>
    if i.val < coeffs.size then glMul (coeffs.getD i.val 0) (sPows.getD i.val 0) else 0
  bitRevPermuteRef (nttDitCoreRef (bitRevPermuteRef padded logDom) logDom) logDom

private def cosetLdeExt5BitRevRef (poly : Array Fp5) (logDom : Nat) : Array Fp5 :=
  let c0 := cosetLdeBaseBitRevRef (poly.map (·.c0.val)) logDom
  let c1 := cosetLdeBaseBitRevRef (poly.map (·.c1.val)) logDom
  let c2 := cosetLdeBaseBitRevRef (poly.map (·.c2.val)) logDom
  let c3 := cosetLdeBaseBitRevRef (poly.map (·.c3.val)) logDom
  let c4 := cosetLdeBaseBitRevRef (poly.map (·.c4.val)) logDom
  Array.ofFn (n := 1 <<< logDom) fun i =>
    ⟨⟨c0.getD i.val 0⟩, ⟨c1.getD i.val 0⟩, ⟨c2.getD i.val 0⟩, ⟨c3.getD i.val 0⟩, ⟨c4.getD i.val 0⟩⟩

private def hornerExt5Ref (coeffs : Array Fp5) (x : Fp5) : Fp5 :=
  go coeffs.size Fp5.zero
where
  go : Nat → Fp5 → Fp5
    | 0, acc => acc
    | i + 1, acc => go i (Fp5.add (Fp5.mul acc x) (coeffs.getD i Fp5.zero))

private def foldPairExt5Ref (α a b : Fp5) : Fp5 :=
  Fp5.add a (Fp5.mul α (Fp5.sub b a))

private def foldLsbOnceRef (evals : Array Fp5) (α : Fp5) : Array Fp5 :=
  let half := evals.size / 2
  Array.ofFn (n := half) fun i =>
    foldPairExt5Ref α (evals.getD (2 * i.val) Fp5.zero) (evals.getD (2 * i.val + 1) Fp5.zero)

private def addPowWeightTableRef (w : Array Fp5) (coeff z : Fp5) : Array Fp5 :=
  go w.size 0 coeff w
where
  go : Nat → Nat → Fp5 → Array Fp5 → Array Fp5
    | 0, _, _, arr => arr
    | k + 1, i, cur, arr =>
      go k (i + 1) (Fp5.mul cur z) (arr.setIfInBounds i (Fp5.add (arr.getD i Fp5.zero) cur))

private def powersExt5Ref (α : Fp5) (n : Nat) : Array Fp5 :=
  go n Fp5.one (Array.mkEmpty n)
where
  go : Nat → Fp5 → Array Fp5 → Array Fp5
    | 0, _, acc => acc
    | k + 1, cur, acc => go k (Fp5.mul cur α) (acc.push cur)

private def sortDedupAsc (xs : List Nat) : List Nat :=
  (xs.mergeSort fun a b => a ≤ b).eraseRepsBy (· == ·)

private def buildWhirMerkleRef (zk : Bool) (logLeaves : Nat)
    (payloadAt : Nat → ByteArray) (saltSeed? : Option ByteArray) :
    Array (Array Digest64) × Array Digest64 :=
  let n := 1 <<< logLeaves
  let leafInit := initStateOfPers (if zk then persWhirZkLeaf else persWhirLeaf)
  let nodeInit := initStateOfPers persWhirNode
  let salts : Array Digest64 :=
    match saltSeed? with
    | some sd => Array.ofFn (n := n) fun i => deriveZkLeafSaltRef sd n i.val
    | none => #[]
  let leaves : Array Digest64 := Array.ofFn (n := n) fun i =>
    let pay :=
      match saltSeed? with
      | some _ => payloadAt i.val ++ (salts.getD i.val Digest64.zero).toBytes
      | none => payloadAt i.val
    hashWithInit leafInit pay
  let layers := climb nodeInit logLeaves leaves #[leaves]
  (layers, salts)
where
  climb (nodeInit : Digest64) : Nat → Array Digest64 → Array (Array Digest64) → Array (Array Digest64)
    | 0, _, acc => acc
    | r + 1, prev, acc =>
      let half := prev.size / 2
      let next := Array.ofFn (n := half) fun i =>
        compress nodeInit (pair64Block (prev.getD (2 * i.val) Digest64.zero)
          (prev.getD (2 * i.val + 1) Digest64.zero)) 128 0 true
      climb nodeInit r next (acc.push next)

private def openWhirPrunedRef (layers : Array (Array Digest64)) (salts : Array Digest64)
    (zk : Bool) (logLeaves : Nat) (queries : Array Nat) (payloadAt : Nat → ByteArray) : ByteArray :=
  let uniq := sortDedupAsc queries.toList
  let sibs := ascend logLeaves 0 uniq #[]
  let bs0 := pushSibsRev sibs sibs.size ByteArray.empty
  pushLeavesRev uniq.reverse bs0
where
  walkLevel (layer : Array Digest64) : Nat → List Nat → List Nat → Array Digest64 → List Nat × Array Digest64
    | 0, _, nextRev, sibs => (nextRev.reverse, sibs)
    | _, [], nextRev, sibs => (nextRev.reverse, sibs)
    | fuel + 1, idx :: rest, nextRev, sibs =>
      match rest with
      | next :: rest' =>
        if idx / 2 == next / 2 then walkLevel layer fuel rest' (idx / 2 :: nextRev) sibs
        else walkLevel layer fuel rest (idx / 2 :: nextRev) (sibs.push (layer.getD (idx ^^^ 1) Digest64.zero))
      | [] => ((idx / 2 :: nextRev).reverse, sibs.push (layer.getD (idx ^^^ 1) Digest64.zero))
  ascend : Nat → Nat → List Nat → Array Digest64 → Array Digest64
    | 0, _, _, sibs => sibs
    | r + 1, lv, front, sibs =>
      let (nf, sibs') := walkLevel (layers.getD lv #[]) front.length front [] sibs
      ascend r (lv + 1) nf sibs'
  pushSibsRev (sibs : Array Digest64) : Nat → ByteArray → ByteArray
    | 0, acc => acc
    | idx + 1, acc => pushSibsRev sibs idx (pushDigest64 acc (sibs.getD idx Digest64.zero))
  pushLeavesRev : List Nat → ByteArray → ByteArray
    | [], acc => acc
    | idx :: rest, acc =>
      let acc1 := acc ++ payloadAt idx
      let acc2 := if zk then pushDigest64 acc1 (salts.getD idx Digest64.zero) else acc1
      pushLeavesRev rest acc2

private def foldCosetLeafRef (vals : Array Fp5) (xLeaf : UInt64) (alphas : Array Fp5) :
    Fp5 × UInt64 :=
  let ω2 := twoAdicGen 2
  let pts0 : Array UInt64 := #[xLeaf, glSub 0 xLeaf, glMul xLeaf ω2, glSub 0 (glMul xLeaf ω2)]
  let step (vs : Array Fp5) (pts : Array UInt64) (α : Fp5) : Array Fp5 × Array UInt64 :=
    let half := vs.size / 2
    let omα := Fp5.sub Fp5.one α
    let nv := Array.ofFn (n := half) fun i =>
      let v0 := vs.getD (2 * i.val) Fp5.zero
      let v1 := vs.getD (2 * i.val + 1) Fp5.zero
      let p := pts.getD (2 * i.val) 1
      let f0 := Fp5.mulBase ⟨whirInvTwo⟩ (Fp5.add v0 v1)
      let f1 := Fp5.mulBase ⟨glMul whirInvTwo (glInv p)⟩ (Fp5.sub v0 v1)
      Fp5.add (Fp5.mul omα f0) (Fp5.mul α f1)
    let np := Array.ofFn (n := half) fun i =>
      let p := pts.getD (2 * i.val) 1
      glMul p p
    (nv, np)
  let (v1, p1) := step vals pts0 (alphas.getD 0 Fp5.zero)
  let (v2, p2) := step v1 p1 (alphas.getD 1 Fp5.zero)
  (v2.getD 0 Fp5.zero, p2.getD 0 0)

private def sumcheckRoundRef (f w : Array Fp5) (claim : Fp5) (front : ByteArray)
    (ch : WhirRefChallenger) :
    Option (Array Fp5 × Array Fp5 × Fp5 × ByteArray × WhirRefChallenger × Fp5) := do
  let half := f.size / 2
  let mut c0 := Fp5.zero
  let mut h1 := Fp5.zero
  let mut c2 := Fp5.zero
  for i in [0:half] do
    let f0 := f.getD (2 * i) Fp5.zero
    let f1 := f.getD (2 * i + 1) Fp5.zero
    let w0 := w.getD (2 * i) Fp5.zero
    let w1 := w.getD (2 * i + 1) Fp5.zero
    c0 := Fp5.add c0 (Fp5.mul f0 w0)
    h1 := Fp5.add h1 (Fp5.mul f1 w1)
    c2 := Fp5.add c2 (Fp5.mul (Fp5.sub f1 f0) (Fp5.sub w1 w0))
  if Fp5.add c0 h1 != claim then none
  else
    let c1 := Fp5.sub (Fp5.sub (Fp5.sub claim c0) c0) c2
    let front' := pushExt5 (pushExt5 front c0) c2
    let ch1 := ch.observeTagged persWhirSumcheck (pushExt5 (pushExt5 ByteArray.empty c0) c2)
    let (ch2, α?) := ch1.sampleExt5
    let α ← α?
    let nextClaim := Fp5.add c0 (Fp5.mul α (Fp5.add c1 (Fp5.mul α c2)))
    some (foldLsbOnceRef f α, foldLsbOnceRef w α, nextClaim, front', ch2, α)

/-- **Exact Pure-Lean Reference `v7-whir-128` / `v7-whir-128-zk` Prover** (with `P1-1.A`
mandatory `zkSeed.size ≥ 32` fail-closed enforcement!) producing the EXACT raw `Ix 0.6.0`
wire proof emitted by BOTH `Cryptix.CertiWHIR.Prover.proveMulti` and the standalone Xeon
x86-64 `cryptix-whir-prover` ELF64 binary! -/
def proveWhirRef (zk : Bool) (zkSeed? : Option ByteArray) : Except String ByteArray := do
  let masterSeed? : Option ByteArray ←
    if zk then
      match zkSeed? with
      | none => .error s!"WhirProverElf.proveWhirRef: .zk mode requires explicit `some zkSeed` with size >= {minWhirZkSeedBytes}"
      | some sd =>
        let okSd ← validateWhirZkSeed sd
        .ok (some okSd)
    else .ok none
  let logM0 := if zk then whirLogNumRows + 1 else whirLogNumRows
  let n0 := 1 <<< logM0
  let logDom0 := logM0 + whirLogBlowup0
  let logLeaves0 := logDom0 - whirFoldingFactor
  let logDom1 := logDom0 - whirDomainShrink
  let logLeaves1 := logDom1 - whirFoldingFactor
  let fln := if zk then whirLogFinalPolyLen + 1 else whirLogFinalPolyLen
  -- 1. Build Round-0 columns (transparent: 2 cols; ZK: 2 MSB-blinded + 5 ZOOK mask cols)
  let (extCols, saltSeed0?, saltSeed1?) ←
    match masterSeed? with
    | none => .ok (whirBaseCols, none, none)
    | some ms => do
      let mut cs : Array (Array UInt64) := #[]
      for c in [0:whirNumCols] do
        let sub := deriveSubSeedRef ms 1 c.toUInt64
        let some rnd := csprngBaseVecRef sub (1 <<< whirLogNumRows)
          | throw "csprngBaseVec failed for MSB randomizer"
        cs := cs.push ((whirBaseCols.getD c #[]) ++ rnd)
      for b in [0:whirZookMaskBaseCols] do
        let sub := deriveSubSeedRef ms 2 b.toUInt64
        let some mcol := csprngBaseVecRef sub n0
          | throw "csprngBaseVec failed for ZOOK mask column"
        cs := cs.push mcol
      .ok (cs, some (deriveSubSeedRef ms 3 0), some (deriveSubSeedRef ms 3 1))
  -- 2. Round-0 Coset LDE & Merkle tree
  let lde0 := extCols.map fun col => cosetLdeBaseBitRevRef col logDom0
  let r0Payload (leafIdx : Nat) : ByteArray :=
    let base := leafIdx * whirLeafLen
    (List.range lde0.size).foldl (fun acc c =>
      (List.range whirLeafLen).foldl (fun a u =>
        pushU64LE a ((lde0.getD c #[]).getD (base + u) 0)) acc) ByteArray.empty
  let (tree0, salts0) := buildWhirMerkleRef zk logLeaves0 r0Payload saltSeed0?
  let root0 := (tree0.getD logLeaves0 #[]).getD 0 Digest64.zero
  -- 3. Initial w0, maskTarget (ZK), transcript, batching, OOD0
  let mut w :=
    if zk then eqEvalTableRef (whirEvalPoint.push Fp5.zero)
    else eqEvalTableRef whirEvalPoint
  let mut front : ByteArray := if zk then ⟨#[0xF9, 0x05, 0x00, 0x06]⟩ else ⟨#[0xF9, 0x04, 0x00, 0x06]⟩
  let mut ch := WhirRefChallenger.init zk
  front := pushDigest64 front root0
  ch := ch.observeDigest64 root0
  let (zookRho?, batchGamma, claim0, chAfterBatch, frontAfterBatch) ←
    if zk then
      let mut mt := Fp5.zero
      for i in [0:n0] do
        let mv : Fp5 := ⟨⟨(extCols.getD 2 #[]).getD i 0⟩, ⟨(extCols.getD 3 #[]).getD i 0⟩,
                         ⟨(extCols.getD 4 #[]).getD i 0⟩, ⟨(extCols.getD 5 #[]).getD i 0⟩,
                         ⟨(extCols.getD 6 #[]).getD i 0⟩⟩
        mt := Fp5.add mt (Fp5.mul mv (w.getD i Fp5.zero))
      let fr1 := pushExt5 front mt
      let ch1 := ch.observeTagged persWhirSumcheck (pushExt5 ByteArray.empty mt)
      let (ch2, rho?) := ch1.sampleExt5
      let some rho := rho? | throw "zookRho exhausted"
      let (ch3, bg?) := ch2.sampleExt5
      let some bg := bg? | throw "batchGamma exhausted"
      let batched := Fp5.add (whirTargets.getD 0 Fp5.zero) (Fp5.mul bg (whirTargets.getD 1 Fp5.zero))
      .ok (some rho, bg, Fp5.add batched (Fp5.mul rho mt), ch3, fr1)
    else
      let (ch2, bg?) := ch.sampleExt5
      let some bg := bg? | throw "batchGamma exhausted"
      let batched := Fp5.add (whirTargets.getD 0 Fp5.zero) (Fp5.mul bg (whirTargets.getD 1 Fp5.zero))
      .ok (none, bg, batched, ch2, front)
  front := frontAfterBatch
  ch := chAfterBatch
  let mut f : Array Fp5 := Array.ofFn (n := n0) fun i =>
    let b0 := Fp5.ofBase ⟨(extCols.getD 0 #[]).getD i.val 0⟩
    let b1 := Fp5.mulBase ⟨(extCols.getD 1 #[]).getD i.val 0⟩ batchGamma
    let base := Fp5.add b0 b1
    match zookRho? with
    | none => base
    | some rho =>
      let mv : Fp5 := ⟨⟨(extCols.getD 2 #[]).getD i.val 0⟩, ⟨(extCols.getD 3 #[]).getD i.val 0⟩,
                       ⟨(extCols.getD 4 #[]).getD i.val 0⟩, ⟨(extCols.getD 5 #[]).getD i.val 0⟩,
                       ⟨(extCols.getD 6 #[]).getD i.val 0⟩⟩
      Fp5.add base (Fp5.mul rho mv)
  -- Round-0 OOD samples (batch-squeeze both points first!)
  let (chO0a, ood0P0?) := ch.sampleExt5
  let (chO0b, ood0P1?) := chO0a.sampleExt5
  let some ood0P0 := ood0P0? | throw "ood0P0 exhausted"
  let some ood0P1 := ood0P1? | throw "ood0P1 exhausted"
  ch := chO0b
  let ood0V0 := hornerExt5Ref f ood0P0
  let ood0V1 := hornerExt5Ref f ood0P1
  front := pushExt5 (pushExt5 front ood0V0) ood0V1
  ch := ch.observeTagged persWhirOod (pushExt5 ByteArray.empty ood0V0)
  ch := ch.observeTagged persWhirOod (pushExt5 ByteArray.empty ood0V1)
  let (chCr, combRand?) := ch.sampleExt5
  let some combRand := combRand? | throw "combRand exhausted"
  ch := chCr
  let combPows := powersExt5Ref combRand 3
  let mut claim := claim0
  w := addPowWeightTableRef w (combPows.getD 1 Fp5.zero) ood0P0
  claim := Fp5.add claim (Fp5.mul (combPows.getD 1 Fp5.zero) ood0V0)
  w := addPowWeightTableRef w (combPows.getD 2 Fp5.zero) ood0P1
  claim := Fp5.add claim (Fp5.mul (combPows.getD 2 Fp5.zero) ood0V1)
  -- 4. Round 0 (non-final): 2 sumcheck rounds -> Round-1 Ext5 LDE + Merkle -> OOD1 -> PoW0 -> Queries0 -> Open0 -> Shift glue
  let some (f1a, w1a, cl1a, fr1a, ch1a, a00) := sumcheckRoundRef f w claim front ch
    | throw "round 0 sumcheck 0 failed"
  let some (f1b, w1b, cl1b, fr1b, ch1b, a01) := sumcheckRoundRef f1a w1a cl1a fr1a ch1a
    | throw "round 0 sumcheck 1 failed"
  f := f1b; w := w1b; claim := cl1b; front := fr1b; ch := ch1b
  let lde1 := cosetLdeExt5BitRevRef f logDom1
  let r1Payload (leafIdx : Nat) : ByteArray :=
    let base := leafIdx * whirLeafLen
    (List.range whirLeafLen).foldl (fun acc u => pushExt5 acc (lde1.getD (base + u) Fp5.zero)) ByteArray.empty
  let (tree1, salts1) := buildWhirMerkleRef zk logLeaves1 r1Payload saltSeed1?
  let root1 := (tree1.getD logLeaves1 #[]).getD 0 Digest64.zero
  front := pushDigest64 front root1
  ch := ch.observeDigest64 root1
  let (chO1a, ood1P0?) := ch.sampleExt5
  let (chO1b, ood1P1?) := chO1a.sampleExt5
  let some ood1P0 := ood1P0? | throw "ood1P0 exhausted"
  let some ood1P1 := ood1P1? | throw "ood1P1 exhausted"
  ch := chO1b
  let ood1V0 := hornerExt5Ref f ood1P0
  let ood1V1 := hornerExt5Ref f ood1P1
  front := pushExt5 (pushExt5 front ood1V0) ood1V1
  ch := ch.observeTagged persWhirOod (pushExt5 ByteArray.empty ood1V0)
  ch := ch.observeTagged persWhirOod (pushExt5 ByteArray.empty ood1V1)
  let some (pow0, chP0) := ch.grindPow whirQueryPowBits | throw "pow0 failed"
  front := pushU64LE front pow0
  ch := chP0
  let mask0 : UInt64 := ((1 : UInt64) <<< logLeaves0.toUInt64) - 1
  let mut q0 : Array Nat := #[]
  for _ in [0:whirQueries0] do
    let (ch', wq) := ch.sampleU64
    ch := ch'
    q0 := q0.push (wq &&& mask0).toNat
  let open0 := openWhirPrunedRef tree0 salts0 zk logLeaves0 q0 r0Payload
  let mut folded0 : Array (Fp5 × Fp5) := #[]
  let ωDom0 := twoAdicGen logDom0
  for q in q0 do
    let xLeaf := glMul whirCosetShift (glPow ωDom0 (bitRev q logLeaves0))
    let base := q * whirLeafLen
    let lanes : Array Fp5 := Array.ofFn (n := whirLeafLen) fun u =>
      let b0 := Fp5.ofBase ⟨(lde0.getD 0 #[]).getD (base + u.val) 0⟩
      let b1 := Fp5.mulBase ⟨(lde0.getD 1 #[]).getD (base + u.val) 0⟩ batchGamma
      let s := Fp5.add b0 b1
      match zookRho? with
      | none => s
      | some rho =>
        let mv : Fp5 := ⟨⟨(lde0.getD 2 #[]).getD (base + u.val) 0⟩,
                         ⟨(lde0.getD 3 #[]).getD (base + u.val) 0⟩,
                         ⟨(lde0.getD 4 #[]).getD (base + u.val) 0⟩,
                         ⟨(lde0.getD 5 #[]).getD (base + u.val) 0⟩,
                         ⟨(lde0.getD 6 #[]).getD (base + u.val) 0⟩⟩
        Fp5.add s (Fp5.mul rho mv)
    let (fv, ptBase) := foldCosetLeafRef lanes xLeaf #[a00, a01]
    folded0 := folded0.push (Fp5.ofBase ⟨ptBase⟩, fv)
  let (chSr, shiftRand?) := ch.sampleExt5
  let some shiftRand := shiftRand? | throw "shiftRand exhausted"
  ch := chSr
  let shiftPows := powersExt5Ref shiftRand (1 + 2 + whirQueries0)
  w := addPowWeightTableRef w (shiftPows.getD 1 Fp5.zero) ood1P0
  claim := Fp5.add claim (Fp5.mul (shiftPows.getD 1 Fp5.zero) ood1V0)
  w := addPowWeightTableRef w (shiftPows.getD 2 Fp5.zero) ood1P1
  claim := Fp5.add claim (Fp5.mul (shiftPows.getD 2 Fp5.zero) ood1V1)
  for j in [0:whirQueries0] do
    let (pt, fv) := folded0.getD j (Fp5.zero, Fp5.zero)
    let sc := shiftPows.getD (3 + j) Fp5.zero
    w := addPowWeightTableRef w sc pt
    claim := Fp5.add claim (Fp5.mul sc fv)
  -- 5. Round 1 (final): 2 sumcheck rounds -> residual poly -> PoW1 -> Queries1 -> Open1 -> terminal fln sumcheck
  let some (f2a, w2a, cl2a, fr2a, ch2a, _) := sumcheckRoundRef f w claim front ch
    | throw "round 1 sumcheck 0 failed"
  let some (f2b, w2b, cl2b, fr2b, ch2b, _) := sumcheckRoundRef f2a w2a cl2a fr2a ch2a
    | throw "round 1 sumcheck 1 failed"
  f := f2b; w := w2b; claim := cl2b; front := fr2b; ch := ch2b
  let resBytes := f.foldl pushExt5 ByteArray.empty
  front := front ++ resBytes
  ch := ch.observeTagged persWhirSumcheck resBytes
  let some (pow1, chP1) := ch.grindPow whirQueryPowBits | throw "pow1 failed"
  front := pushU64LE front pow1
  ch := chP1
  let mask1 : UInt64 := ((1 : UInt64) <<< logLeaves1.toUInt64) - 1
  let mut q1 : Array Nat := #[]
  for _ in [0:whirQueries1] do
    let (ch', wq) := ch.sampleU64
    ch := ch'
    q1 := q1.push (wq &&& mask1).toNat
  let open1 := openWhirPrunedRef tree1 salts1 zk logLeaves1 q1 r1Payload
  for _ in [0:fln] do
    let some (fn, wn, cln, frn, chn, _) := sumcheckRoundRef f w claim front ch
      | throw "terminal sumcheck failed"
    f := fn; w := wn; claim := cln; front := frn; ch := chn
  if f.size != 1 || w.size != 1 || Fp5.mul (f.getD 0 Fp5.zero) (w.getD 0 Fp5.zero) != claim then
    throw "terminal sumcheck claim mismatch"
  -- Two-cursor final assembly: header || front || openings[1] || openings[0]
  .ok (front ++ open1 ++ open0)

/-! ### Strict Independent Pure-Lean Verifier for `v7-whir-128` (`0x04`) & `v7-whir-128-zk` (`0x05`) -/

private def readFrontBytes (bs : ByteArray) (front back n : Nat) : Option (Nat × ByteArray) :=
  if front + n ≤ back && back ≤ bs.size then some (front + n, bs.extract front (front + n)) else none

private def readBackBytes (bs : ByteArray) (front back n : Nat) : Option (Nat × ByteArray) :=
  if front + n ≤ back && back ≤ bs.size then some (back - n, bs.extract (back - n) back) else none

private def readFrontFelt (bs : ByteArray) (front back : Nat) : Option (Nat × Goldilocks) :=
  if front + 8 ≤ back && back ≤ bs.size then
    let w := word64 bs front
    if w < whirP64 then some (front + 8, ⟨w⟩) else none
  else none

private def readFrontExt5 (bs : ByteArray) (front back : Nat) : Option (Nat × Fp5) := do
  let (f1, c0) ← readFrontFelt bs front back
  let (f2, c1) ← readFrontFelt bs f1 back
  let (f3, c2) ← readFrontFelt bs f2 back
  let (f4, c3) ← readFrontFelt bs f3 back
  let (f5, c4) ← readFrontFelt bs f4 back
  some (f5, ⟨c0, c1, c2, c3, c4⟩)

private def readFrontDigest64 (bs : ByteArray) (front back : Nat) : Option (Nat × Digest64) := do
  let (f1, seg) ← readFrontBytes bs front back 64
  let d ← Digest64.ofBytes? seg
  some (f1, d)

private def readBackDigest64 (bs : ByteArray) (front back : Nat) : Option (Nat × Digest64) := do
  let (b1, seg) ← readBackBytes bs front back 64
  let d ← Digest64.ofBytes? seg
  some (b1, d)

private def countMissingSibsRef (logH : Nat) (uniq : List Nat) : Nat :=
  go logH uniq
where
  step : List Nat → Nat × List Nat
    | [] => (0, [])
    | [a] => (1, [a / 2])
    | a :: b :: rest =>
      if a / 2 == b / 2 then let (m, ps) := step rest; (m, a / 2 :: ps)
      else let (m, ps) := step (b :: rest); (m + 1, a / 2 :: ps)
  go : Nat → List Nat → Nat
    | 0, _ => 0
    | h + 1, fr => let (m, ps) := step fr; m + go h ps

private def verifyBackOpeningRef (zk : Bool) (bs : ByteArray) (front back : Nat)
    (root : Digest64) (logLeaves : Nat) (queries : Array Nat) (payloadBytes : Nat) :
    Option (Nat × Array ByteArray) := do
  let uniq := sortDedupAsc queries.toList
  let leafInit := initStateOfPers (if zk then persWhirZkLeaf else persWhirLeaf)
  let nodeInit := initStateOfPers persWhirNode
  let mut b := back
  let mut leafMap : List (Nat × ByteArray) := []
  let mut digestFront : List (Nat × Digest64) := []
  for idx in uniq do
    let salt ←
      if zk then
        let (b', s) ← readBackBytes bs front b 64
        b := b'; some s
      else some ByteArray.empty
    let (b', pay) ← readBackBytes bs front b payloadBytes
    b := b'
    leafMap := (idx, pay) :: leafMap
    digestFront := digestFront ++ [(idx, hashWithInit leafInit (pay ++ salt))]
  let numSibs := countMissingSibsRef logLeaves uniq
  let mut sibs : Array Digest64 := Array.mkEmpty numSibs
  for _ in [0:numSibs] do
    let (b', d) ← readBackDigest64 bs front b
    b := b'; sibs := sibs.push d
  -- Verify pruned Merkle ascent against root
  let mut frontier := digestFront
  let mut sibPos := 0
  for _ in [0:logLeaves] do
    let mut nextF : List (Nat × Digest64) := []
    let mut cur := frontier
    let mut fuel := frontier.length + 1
    while fuel > 0 && !cur.isEmpty do
      fuel := fuel - 1
      match cur with
      | [] => break
      | [(idx, d)] =>
        if h : sibPos < sibs.size then
          let s := sibs[sibPos]; sibPos := sibPos + 1
          let parent := if idx % 2 == 0 then compress nodeInit (pair64Block d s) 128 0 true
                        else compress nodeInit (pair64Block s d) 128 0 true
          nextF := nextF ++ [(idx / 2, parent)]; cur := []
        else failure
      | (idx, d) :: (idx2, d2) :: rest =>
        if idx / 2 == idx2 / 2 then
          nextF := nextF ++ [(idx / 2, compress nodeInit (pair64Block d d2) 128 0 true)]
          cur := rest
        else if h : sibPos < sibs.size then
          let s := sibs[sibPos]; sibPos := sibPos + 1
          let parent := if idx % 2 == 0 then compress nodeInit (pair64Block d s) 128 0 true
                        else compress nodeInit (pair64Block s d) 128 0 true
          nextF := nextF ++ [(idx / 2, parent)]
          cur := (idx2, d2) :: rest
        else failure
    frontier := nextF
  if sibPos != sibs.size then failure
  match frontier with
  | [(0, got)] => if got != root then failure
  | _ => failure
  let mut qPayloads : Array ByteArray := Array.mkEmpty queries.size
  for q in queries do
    match leafMap.lookup q with
    | some p => qPayloads := qPayloads.push p
    | none => failure
  some (b, qPayloads)

private def univariateWeightEvalRef (z : Fp5) (suffix : Array Fp5) : Fp5 :=
  go suffix.size 0 Fp5.one z
where
  go : Nat → Nat → Fp5 → Fp5 → Fp5
    | 0, _, acc, _ => acc
    | k + 1, i, acc, zp =>
      let sj := suffix.getD i Fp5.zero
      let term := Fp5.add (Fp5.sub Fp5.one sj) (Fp5.mul sj zp)
      go k (i + 1) (Fp5.mul acc term) (Fp5.mul zp zp)

private def eqEvalRef (x y : Array Fp5) : Fp5 :=
  go x.size 0 Fp5.one
where
  go : Nat → Nat → Fp5 → Fp5
    | 0, _, acc => acc
    | k + 1, i, acc =>
      let xi := x.getD i Fp5.zero
      let yi := y.getD i Fp5.zero
      let t := Fp5.add (Fp5.mul (Fp5.sub Fp5.one xi) (Fp5.sub Fp5.one yi)) (Fp5.mul xi yi)
      go k (i + 1) (Fp5.mul acc t)

private def mleEvalRef (evals point : Array Fp5) : Fp5 :=
  go point.size 0 evals
where
  go : Nat → Nat → Array Fp5 → Fp5
    | 0, _, cur => cur.getD 0 Fp5.zero
    | k + 1, i, cur => go k (i + 1) (foldLsbOnceRef cur (point.getD i Fp5.zero))

/-- **Strict Independent Pure-Lean Verifier** matching `Cryptix.CertiWHIR.{verifyTransparentMulti, verifyZkMulti}`
bit-for-bit! Rejects any tampered byte, wrong mode/version, non-canonical felt, PoW failure,
Merkle failure, fold mismatch, terminal mismatch, or unread/trailing byte! -/
def verifyWhirOutputRef (zk : Bool) (proof : ByteArray) : Bool :=
  (do
    if proof.size < 4 then failure
    let expMode : UInt8 := if zk then 0x05 else 0x04
    if byteOrZero proof 0 != 0xF9 || byteOrZero proof 1 != expMode ||
       byteOrZero proof 2 != 0x00 || byteOrZero proof 3 != 0x06 then failure
    let mut front := 4
    let mut back := proof.size
    let logM0 := if zk then whirLogNumRows + 1 else whirLogNumRows
    let logDom0 := logM0 + whirLogBlowup0
    let logLeaves0 := logDom0 - whirFoldingFactor
    let logDom1 := logDom0 - whirDomainShrink
    let logLeaves1 := logDom1 - whirFoldingFactor
    let fln := if zk then whirLogFinalPolyLen + 1 else whirLogFinalPolyLen
    let mut ch := WhirRefChallenger.init zk
    let (f1, root0) ← readFrontDigest64 proof front back
    front := f1; ch := ch.observeDigest64 root0
    let (zookRho?, batchGamma, claimInit) ←
      if zk then
        let (f2, mt) ← readFrontExt5 proof front back
        front := f2
        ch := ch.observeTagged persWhirSumcheck (pushExt5 ByteArray.empty mt)
        let (ch1, rho?) := ch.sampleExt5
        let rho ← rho?
        let (ch2, bg?) := ch1.sampleExt5
        let bg ← bg?
        ch := ch2
        let bt := Fp5.add (whirTargets.getD 0 Fp5.zero) (Fp5.mul bg (whirTargets.getD 1 Fp5.zero))
        some (some rho, bg, Fp5.add bt (Fp5.mul rho mt))
      else
        let (ch1, bg?) := ch.sampleExt5
        let bg ← bg?
        ch := ch1
        some (none, bg, Fp5.add (whirTargets.getD 0 Fp5.zero) (Fp5.mul bg (whirTargets.getD 1 Fp5.zero)))
    -- Round-0 OOD samples
    let (chO0a, o0p0?) := ch.sampleExt5; let o0p0 ← o0p0?
    let (chO0b, o0p1?) := chO0a.sampleExt5; let o0p1 ← o0p1?
    ch := chO0b
    let (fO0, o0v0) ← readFrontExt5 proof front back; front := fO0
    ch := ch.observeTagged persWhirOod (pushExt5 ByteArray.empty o0v0)
    let (fO1, o0v1) ← readFrontExt5 proof front back; front := fO1
    ch := ch.observeTagged persWhirOod (pushExt5 ByteArray.empty o0v1)
    let (chCr, combRand?) := ch.sampleExt5; let combRand ← combRand?; ch := chCr
    let combPows := powersExt5Ref combRand 3
    let mut claim := Fp5.add claimInit
      (Fp5.add (Fp5.mul (combPows.getD 1 Fp5.zero) o0v0) (Fp5.mul (combPows.getD 2 Fp5.zero) o0v1))
    -- Helper: verify `cnt` sumcheck rounds
    let runSc (f0 : Nat) (ch0 : WhirRefChallenger) (cl0 : Fp5) (cnt : Nat) :
        Option (Nat × WhirRefChallenger × Fp5 × Array Fp5) := do
      let mut fi := f0; let mut ti := ch0; let mut cli := cl0; let mut als : Array Fp5 := #[]
      for _ in [0:cnt] do
        let (fa, c0) ← readFrontExt5 proof fi back
        let (fb, c2) ← readFrontExt5 proof fa back
        let c1 := Fp5.sub (Fp5.sub (Fp5.sub cli c0) c0) c2
        ti := ti.observeTagged persWhirSumcheck (pushExt5 (pushExt5 ByteArray.empty c0) c2)
        let (t2, α?) := ti.sampleExt5; let α ← α?
        cli := Fp5.add c0 (Fp5.mul α (Fp5.add c1 (Fp5.mul α c2)))
        fi := fb; ti := t2; als := als.push α
      some (fi, ti, cli, als)
    -- Round 0
    let (fS0, chS0, clS0, al0) ← runSc front ch claim whirFoldingFactor
    front := fS0; ch := chS0; claim := clS0
    let (fR1, root1) ← readFrontDigest64 proof front back
    front := fR1; ch := ch.observeDigest64 root1
    let (chO1a, o1p0?) := ch.sampleExt5; let o1p0 ← o1p0?
    let (chO1b, o1p1?) := chO1a.sampleExt5; let o1p1 ← o1p1?
    ch := chO1b
    let (fO10, o1v0) ← readFrontExt5 proof front back; front := fO10
    ch := ch.observeTagged persWhirOod (pushExt5 ByteArray.empty o1v0)
    let (fO11, o1v1) ← readFrontExt5 proof front back; front := fO11
    ch := ch.observeTagged persWhirOod (pushExt5 ByteArray.empty o1v1)
    -- Round-0 PoW & queries
    let (fPw0, nonce0) ← readFrontFelt proof front back; front := fPw0
    let chF0 := ch.flush
    let dPw0 := compress (initStateOfPers persWhirPow)
      ⟨nonce0.val, chF0.state.w0, chF0.state.w1, chF0.state.w2, chF0.state.w3,
       chF0.state.w4, chF0.state.w5, chF0.state.w6, chF0.state.w7, 0, 0, 0, 0, 0, 0, 0⟩ 72 0 true
    if (dPw0.w0 &&& (((1 : UInt64) <<< whirQueryPowBits.toUInt64) - 1)) != 0 then failure
    ch := chF0.observeDigest64 dPw0
    let mask0 : UInt64 := ((1 : UInt64) <<< logLeaves0.toUInt64) - 1
    let mut q0 : Array Nat := #[]
    for _ in [0:whirQueries0] do
      let (ch', wq) := ch.sampleU64; ch := ch'; q0 := q0.push (wq &&& mask0).toNat
    let r0Cols := if zk then whirNumCols + whirZookMaskBaseCols else whirNumCols
    let (b0, pays0) ← verifyBackOpeningRef zk proof front back root0 logLeaves0 q0 (r0Cols * whirLeafLen * 8)
    back := b0
    -- Fold Round-0 opened leaves
    let ωDom0 := twoAdicGen logDom0
    let mut folded0 : Array (Fp5 × Fp5) := #[]
    for i in [0:whirQueries0] do
      let pay := pays0.getD i ByteArray.empty
      let mut cols : Array (Array UInt64) := #[]
      let mut off := 0
      for _ in [0:r0Cols] do
        let mut col : Array UInt64 := #[]
        for _ in [0:whirLeafLen] do
          let wv := word64 pay off
          if wv >= whirP64 then failure
          col := col.push wv; off := off + 8
        cols := cols.push col
      let lanes : Array Fp5 := Array.ofFn (n := whirLeafLen) fun u =>
        let base := Fp5.add (Fp5.ofBase ⟨(cols.getD 0 #[]).getD u.val 0⟩)
                            (Fp5.mulBase ⟨(cols.getD 1 #[]).getD u.val 0⟩ batchGamma)
        match zookRho? with
        | none => base
        | some rho =>
          let mv : Fp5 := ⟨⟨(cols.getD 2 #[]).getD u.val 0⟩, ⟨(cols.getD 3 #[]).getD u.val 0⟩,
                           ⟨(cols.getD 4 #[]).getD u.val 0⟩, ⟨(cols.getD 5 #[]).getD u.val 0⟩,
                           ⟨(cols.getD 6 #[]).getD u.val 0⟩⟩
          Fp5.add base (Fp5.mul rho mv)
      let xLeaf := glMul whirCosetShift (glPow ωDom0 (bitRev (q0.getD i 0) logLeaves0))
      let (fv, ptB) := foldCosetLeafRef lanes xLeaf al0
      folded0 := folded0.push (Fp5.ofBase ⟨ptB⟩, fv)
    let (chSr, shiftRand?) := ch.sampleExt5; let shiftRand ← shiftRand?; ch := chSr
    let shiftPows := powersExt5Ref shiftRand (1 + 2 + whirQueries0)
    claim := Fp5.add claim (Fp5.mul (shiftPows.getD 1 Fp5.zero) o1v0)
    claim := Fp5.add claim (Fp5.mul (shiftPows.getD 2 Fp5.zero) o1v1)
    for j in [0:whirQueries0] do
      claim := Fp5.add claim (Fp5.mul (shiftPows.getD (3 + j) Fp5.zero) (folded0.getD j (Fp5.zero, Fp5.zero)).2)
    -- Round 1 (final)
    let (fS1, chS1, clS1, al1) ← runSc front ch claim whirFoldingFactor
    front := fS1; ch := chS1; claim := clS1
    let resLen := 1 <<< fln
    let mut residual : Array Fp5 := #[]
    let mut resBytes := ByteArray.empty
    for _ in [0:resLen] do
      let (fr, c) ← readFrontExt5 proof front back
      front := fr; residual := residual.push c; resBytes := pushExt5 resBytes c
    ch := ch.observeTagged persWhirSumcheck resBytes
    let (fPw1, nonce1) ← readFrontFelt proof front back; front := fPw1
    let chF1 := ch.flush
    let dPw1 := compress (initStateOfPers persWhirPow)
      ⟨nonce1.val, chF1.state.w0, chF1.state.w1, chF1.state.w2, chF1.state.w3,
       chF1.state.w4, chF1.state.w5, chF1.state.w6, chF1.state.w7, 0, 0, 0, 0, 0, 0, 0⟩ 72 0 true
    if (dPw1.w0 &&& (((1 : UInt64) <<< whirQueryPowBits.toUInt64) - 1)) != 0 then failure
    ch := chF1.observeDigest64 dPw1
    let mask1 : UInt64 := ((1 : UInt64) <<< logLeaves1.toUInt64) - 1
    let mut q1 : Array Nat := #[]
    for _ in [0:whirQueries1] do
      let (ch', wq) := ch.sampleU64; ch := ch'; q1 := q1.push (wq &&& mask1).toNat
    let (b1, pays1) ← verifyBackOpeningRef zk proof front back root1 logLeaves1 q1 (whirLeafLen * 40)
    back := b1
    let ωDom1 := twoAdicGen logDom1
    for i in [0:whirQueries1] do
      let pay := pays1.getD i ByteArray.empty
      let mut lanes : Array Fp5 := #[]
      let mut off := 0
      for _ in [0:whirLeafLen] do
        let (off', e) ← readFrontExt5 pay off pay.size
        off := off'; lanes := lanes.push e
      let xLeaf := glMul whirCosetShift (glPow ωDom1 (bitRev (q1.getD i 0) logLeaves1))
      let (fv, ptB) := foldCosetLeafRef lanes xLeaf al1
      if fv != hornerExt5Ref residual (Fp5.ofBase ⟨ptB⟩) then failure
    -- Terminal `fln` sumcheck rounds
    let (fFin, _chFin, claimFin, tail) ← runSc front ch claim fln
    if fFin != back then failure
    let fullPt := al0 ++ al1 ++ tail
    let evalPt := if zk then whirEvalPoint.push Fp5.zero else whirEvalPoint
    if fullPt.size != evalPt.size then failure
    let mut wAcc := eqEvalRef evalPt fullPt
    wAcc := Fp5.add wAcc (Fp5.mul (combPows.getD 1 Fp5.zero) (univariateWeightEvalRef o0p0 fullPt))
    wAcc := Fp5.add wAcc (Fp5.mul (combPows.getD 2 Fp5.zero) (univariateWeightEvalRef o0p1 fullPt))
    let suf1 := fullPt.extract whirFoldingFactor fullPt.size
    wAcc := Fp5.add wAcc (Fp5.mul (shiftPows.getD 1 Fp5.zero) (univariateWeightEvalRef o1p0 suf1))
    wAcc := Fp5.add wAcc (Fp5.mul (shiftPows.getD 2 Fp5.zero) (univariateWeightEvalRef o1p1 suf1))
    for j in [0:whirQueries0] do
      let pt := (folded0.getD j (Fp5.zero, Fp5.zero)).1
      wAcc := Fp5.add wAcc (Fp5.mul (shiftPows.getD (3 + j) Fp5.zero) (univariateWeightEvalRef pt suf1))
    let resEval := mleEvalRef residual tail
    if claimFin != Fp5.mul wAcc resEval then failure
    some ()).isSome

/-! ## Section 2: Read-Only `.rodata` Image (`rodataBase = 0x0800_0000`, `42,496` B) -/

def roBaseColsOff      : Nat := 0x0000 -- 4096 B (2 × 256 × 8 B)
def roEvalPointOff     : Nat := 0x1000 -- 320 B  (8 × 40 B)
def roTargetsOff       : Nat := 0x1140 -- 80 B + 48 B pad -> 0x11C0
def roGlConstsOff      : Nat := 0x11C0 -- 128 B (eps, p, allOnes, invTwo, cosetShift, ω2, ω10, ω11, ω12, 0..0)
def roZetasOff         : Nat := 0x1240 -- 64 B  ([1, W1, W2, W3, W4, 0, 0, 0])
def roShiftPowsOff     : Nat := 0x1280 -- 4096 B (7^0 .. 7^511)
def roFwdTwiddlesOff   : Nat := 0x2280 -- 32768 B (4095 DIT twiddles for stages 0..11 + 1 pad qword)
def roB2IvOff          : Nat := 0xA280 -- 64 B
def roB2WhirAbsOff     : Nat := 0xA2C0 -- 64 B
def roB2WhirSqzOff     : Nat := 0xA300 -- 64 B
def roB2WhirLeafOff    : Nat := 0xA340 -- 64 B
def roB2WhirZkLeafOff  : Nat := 0xA380 -- 64 B
def roB2WhirNodeOff    : Nat := 0xA3C0 -- 64 B
def roB2WhirPowOff     : Nat := 0xA400 -- 64 B
def roB2WhirOodOff     : Nat := 0xA440 -- 64 B
def roB2WhirSumchkOff  : Nat := 0xA480 -- 64 B
def roB2SeedMixInitOff : Nat := 0xA4C0 -- 64 B (initState 64 32 "" "ix/v7zk/seedmix\0")
def roB2CsprngInitOff  : Nat := 0xA500 -- 64 B (initState 64 32 "" "ix/v7zk/csprng\0\0")
def roB2SaltInitOff    : Nat := 0xA540 -- 64 B (initState 64 32 "" "ix/v7zk/salt\0\0\0\0")
def roChalInitTransOff : Nat := 0xA580 -- 64 B
def roChalInitZkOff    : Nat := 0xA5C0 -- 64 B
def roTotalBytes       : Nat := 0xA600 -- 42,496 B (64-byte aligned)

private def u64LEList (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
   (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

private def listU64LE (ws : List UInt64) : List UInt8 :=
  ws.flatMap u64LEList

private def digestLEList (d : Digest64) : List UInt8 :=
  listU64LE [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

private def fp5LEList (e : Fp5) : List UInt8 :=
  listU64LE [e.c0.val, e.c1.val, e.c2.val, e.c3.val, e.c4.val]

private def fwdTwiddlesU64Of (mk : Nat → List UInt64) : List UInt64 :=
  ((List.range 12).flatMap mk) ++ [0]

private theorem fwdTwiddlesU64Of_length (mk : Nat → List UInt64) (h : ∀ s, (mk s).length = 1 <<< s) :
    (fwdTwiddlesU64Of mk).length = 4096 := by
  unfold fwdTwiddlesU64Of
  rw [List.length_append, List.length_singleton, List.length_flatMap]
  have hm : (List.range 12).map (fun s => (mk s).length) = (List.range 12).map (fun s => 1 <<< s) := by
    apply List.map_congr_left; intro s _; exact h s
  rw [hm]
  decide

private def fwdTwiddlesU64 : List UInt64 :=
  fwdTwiddlesU64Of fun s => (powersU64 (twoAdicGen (s + 1)) (1 <<< s)).toList

private theorem fwdTwiddlesU64_length : fwdTwiddlesU64.length = 4096 :=
  fwdTwiddlesU64Of_length _ fun s => by rw [Array.length_toList, powersU64_size]

private def whirRodataListOf (bCols ep tg glC zet sh fwd : List UInt8)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 : Digest64) : List UInt8 :=
  bCols ++ ep ++ tg ++ List.replicate 48 0 ++ glC ++ zet ++ sh ++ fwd ++
  digestLEList d0 ++ digestLEList d1 ++ digestLEList d2 ++ digestLEList d3 ++
  digestLEList d4 ++ digestLEList d5 ++ digestLEList d6 ++ digestLEList d7 ++
  digestLEList d8 ++ digestLEList d9 ++ digestLEList d10 ++ digestLEList d11 ++
  digestLEList d12 ++ digestLEList d13

/-- Pure-list `.rodata` image (`42,496` bytes, 64-byte aligned) mapped `PF_R` at `0x0800_0000`. -/
def whirRodataList : List UInt8 :=
  whirRodataListOf
    (whirBaseCols.toList.flatMap fun col => listU64LE col.toList)
    (whirEvalPoint.toList.flatMap fp5LEList)
    (whirTargets.toList.flatMap fp5LEList)
    (listU64LE [whirEps64, whirP64, 0xFFFFFFFFFFFFFFFF, whirInvTwo, whirCosetShift,
                twoAdicGen 2, twoAdicGen 10, twoAdicGen 11, twoAdicGen 12, 0, 0, 0, 0, 0, 0, 0])
    (listU64LE [1, Fp5.W1.val, Fp5.W2.val, Fp5.W3.val, Fp5.W4.val, 0, 0, 0])
    (listU64LE (powersU64 whirCosetShift 512).toList)
    (listU64LE fwdTwiddlesU64)
    iv
    (initStateOfPers persWhirAbsorb)
    (initStateOfPers persWhirSqueeze)
    (initStateOfPers persWhirLeaf)
    (initStateOfPers persWhirZkLeaf)
    (initStateOfPers persWhirNode)
    (initStateOfPers persWhirPow)
    (initStateOfPers persWhirOod)
    (initStateOfPers persWhirSumcheck)
    (initState 64 32 ByteArray.empty persZkSeedMix)
    (initState 64 32 ByteArray.empty persZkCsprng)
    (initState 64 32 ByteArray.empty persZkSalt)
    (whirChalInitState false)
    (whirChalInitState true)

/-- Strictly read-only `.rodata` `ByteArray` (`42,496` B) mapped `PF_R` at `0x0800_0000`. -/
def whirRodata : ByteArray := ⟨⟨whirRodataList⟩⟩

private theorem listU64LE_length (ws : List UInt64) : (listU64LE ws).length = 8 * ws.length := by
  unfold listU64LE
  induction ws with
  | nil => rfl
  | cons _ xs ih => simp [List.flatMap_cons, u64LEList, ih]; omega

private theorem digestLEList_length (d : Digest64) : (digestLEList d).length = 64 := rfl

private theorem fp5LEList_length (e : Fp5) : (fp5LEList e).length = 40 := rfl

private theorem flatMap_const_length {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ l, (f x).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons,
        h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem whirRodataListOf_length (bCols ep tg glC zet sh fwd : List UInt8)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 : Digest64)
    (hb : bCols.length = 4096) (he : ep.length = 320) (ht : tg.length = 80)
    (hg : glC.length = 128) (hz : zet.length = 64) (hs : sh.length = 4096) (hf : fwd.length = 32768) :
    (whirRodataListOf bCols ep tg glC zet sh fwd d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13).length =
      roTotalBytes := by
  unfold whirRodataListOf roTotalBytes
  simp only [List.length_append, List.length_replicate, hb, he, ht, hg, hz, hs, hf, digestLEList_length]

private theorem whirBaseCols_flatLen :
    (whirBaseCols.toList.flatMap fun col => listU64LE col.toList).length = 4096 := by
  have hOuter : whirBaseCols.toList.length = 2 := by
    rw [Array.length_toList]; simp [whirBaseCols, whirNumCols]
  have hInner : ∀ col ∈ whirBaseCols.toList, (listU64LE col.toList).length = 2048 := by
    intro col hmem
    rw [listU64LE_length, Array.length_toList]
    have hSz : col.size = 256 := by
      unfold whirBaseCols at hmem
      rw [Array.mem_toList_iff] at hmem
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hmem
      simp [whirLogNumRows]
    omega
  rw [flatMap_const_length _ _ 2048 hInner, hOuter]

private theorem whirEvalPoint_flatLen :
    (whirEvalPoint.toList.flatMap fp5LEList).length = 320 := by
  rw [flatMap_const_length _ _ 40 (fun _ _ => fp5LEList_length _), Array.length_toList]
  simp [whirEvalPoint, whirLogNumRows]

private theorem whirTargets_flatLen :
    (whirTargets.toList.flatMap fp5LEList).length = 80 := by
  rw [flatMap_const_length _ _ 40 (fun _ _ => fp5LEList_length _), Array.length_toList]
  simp [whirTargets, whirNumCols]

theorem whirRodata_size : whirRodata.size = roTotalBytes := by
  change whirRodataList.length = roTotalBytes
  unfold whirRodataList
  exact whirRodataListOf_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    whirBaseCols_flatLen whirEvalPoint_flatLen whirTargets_flatLen
    (by rw [listU64LE_length]; rfl)
    (by rw [listU64LE_length]; rfl)
    (by rw [listU64LE_length, Array.length_toList, powersU64_size])
    (by rw [listU64LE_length, fwdTwiddlesU64_length])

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

private def opE (o : Op) (args : List Arg) : AsmItem := .raw (Encode.encodeList o args)
private def insE : IxCC.X86.Instr → AsmItem
  | .op o args => opE o args
  | _ => .raw []

private def mkAddr (b : GPR) (disp : Nat := 0) (idx : Option IndexReg := none) (sc : Scale := .one) : MemAddr :=
  { base := some b, index := idx, scale := sc, displacement := UInt32.ofNat disp }

private def mov64I (r : GPR) (v : Nat) : AsmItem := insE (IxCC.X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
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

private def ccB  : UInt8 := 0x02
private def ccAE : UInt8 := 0x03
private def ccE  : UInt8 := 0x04
private def ccNE : UInt8 := 0x05
private def ccBE : UInt8 := 0x06
private def ccA  : UInt8 := 0x07

/-! ## Section 4: Per-Thread Heap & Shared Prover Arena Offsets -/

-- Thread-private heap offsets (base in `rbp`, 128 KiB per thread, strictly disjoint across threads)
private def regB2V            : Nat := 0x0000 -- 1024 B (16 × 64 B)
private def regB2M            : Nat := 0x0400 -- 1024 B (16 × 64 B)
private def regB2H            : Nat := 0x0800 -- 512 B  (8 × 64 B)
private def regB2Blk          : Nat := 0x0A00 -- 128 B
private def regB2Msg          : Nat := 0x0B00 -- 512 B
private def regTmp0           : Nat := 0x0D00 -- 256 B
private def regTmp1           : Nat := 0x0E00 -- 256 B
private def regTmp2           : Nat := 0x0F00 -- 256 B
private def regNThreads       : Nat := 0x1000
private def regTid            : Nat := 0x1008
private def regZkFlag         : Nat := 0x1010
private def regSeedBytesArg   : Nat := 0x1018
private def regBarrierGen     : Nat := 0x1020
private def regNumR0Cols      : Nat := 0x1028 -- 2 or 7
private def regNR0            : Nat := 0x1030 -- 256 or 512
private def regLogDom0        : Nat := 0x1038 -- 11 or 12
private def regDomN0          : Nat := 0x1040 -- 2048 or 4096
private def regLogLeaves0     : Nat := 0x1048 -- 9 or 10
private def regNumLeaves0     : Nat := 0x1050 -- 512 or 1024
private def regPayloadBytes0  : Nat := 0x1058 -- 64 or 224
private def regLogDom1        : Nat := 0x1060 -- 10 or 11
private def regDomN1          : Nat := 0x1068 -- 1024 or 2048
private def regLogLeaves1     : Nat := 0x1070 -- 8 or 9
private def regNumLeaves1     : Nat := 0x1078 -- 256 or 512
private def regResLen         : Nat := 0x1080 -- 16 or 32
private def regFln            : Nat := 0x1088 -- 4 or 5
private def regLeafInitPtr    : Nat := 0x1090
private def regCompInitPtr    : Nat := 0x1098
private def regOpenQCount     : Nat := 0x10A0
private def regOpenPayBytes   : Nat := 0x10A8
private def regLeafBuf8       : Nat := 0x1200 -- 3072 B (8 × 384 B, supports up to 3 blocks = 384 B!)
private def regCsprngH1       : Nat := 0x1E00 -- 64 B
private def regCsprngOut      : Nat := 0x1E40 -- 64 B
private def regSubSeed32      : Nat := 0x1E80 -- 64 B

-- Shared prover arena offsets (base in `r14 = proverSharedArenaBase = 0x0180_0000_0000`, 2 MiB)
private def arMasterSeed32    : Nat := 0x00000 -- 64 B (zeroized before worker exit!)
private def arSeedMixH1       : Nat := 0x00040 -- 64 B (zeroized before worker exit!)
private def arSaltH1_0        : Nat := 0x00080 -- 64 B (zeroized before worker exit!)
private def arSaltH1_1        : Nat := 0x000C0 -- 64 B (zeroized before worker exit!)
private def arChalState       : Nat := 0x00100 -- 64 B
private def arChalRound       : Nat := 0x00140 -- 8 B
private def arChalPendLen     : Nat := 0x00148 -- 8 B
private def arChalSqzCtr      : Nat := 0x00150 -- 8 B
private def arChalOutPos      : Nat := 0x00158 -- 8 B
private def arChalOutWords    : Nat := 0x00180 -- 64 B
private def arChalPending     : Nat := 0x00200 -- 512 B
private def arRoot0           : Nat := 0x00400 -- 64 B
private def arRoot1           : Nat := 0x00440 -- 64 B
private def arMaskTarget      : Nat := 0x00480 -- 40 B
private def arZookRho         : Nat := 0x004C0 -- 40 B
private def arBatchGamma      : Nat := 0x00500 -- 40 B
private def arClaim           : Nat := 0x00540 -- 40 B
private def arCombRand        : Nat := 0x00580 -- 40 B
private def arShiftRand       : Nat := 0x005C0 -- 40 B
private def arOod0Pts         : Nat := 0x00600 -- 80 B
private def arOod0Vals        : Nat := 0x00680 -- 80 B
private def arOod1Pts         : Nat := 0x00700 -- 80 B
private def arOod1Vals        : Nat := 0x00780 -- 80 B
private def arRoundAlphas     : Nat := 0x00800 -- 80 B
private def arCurAlpha        : Nat := 0x00880 -- 40 B
private def arCurN            : Nat := 0x008C0 -- 8 B
private def arFrontCursor     : Nat := 0x008C8 -- 8 B
private def arOpen0Len        : Nat := 0x008D0 -- 8 B
private def arOpen1Len        : Nat := 0x008D8 -- 8 B
private def arQueries0        : Nat := 0x00900 -- 64 B
private def arQueries1        : Nat := 0x00940 -- 64 B
private def arFrontierA       : Nat := 0x00980 -- 64 B
private def arFrontierB       : Nat := 0x009C0 -- 64 B
private def arUniqIdx         : Nat := 0x00A00 -- 64 B
private def arFoldedPts       : Nat := 0x00A80 -- 256 B (6 × 40 B = 240 B)
private def arFoldedVals      : Nat := 0x00B80 -- 256 B (6 × 40 B = 240 B)
private def arScPartials      : Nat := 0x00C80 -- 512 B (4 × 128 B)
private def arLaneVals        : Nat := 0x00E80 -- 256 B (4 × 40 B = 160 B)
private def arSibTmp          : Nat := 0x01000 -- 4096 B (64 × 64 B)
private def arExtCols         : Nat := 0x02000 -- 7 × 0x1000 = 0x7000 (stride 4096 B = 512 × 8 B)
private def arLde0            : Nat := 0x10000 -- 7 × 0x8000 = 0x38000 (stride 32768 B = 4096 × 8 B)
private def arR0Payloads      : Nat := 0x48000 -- 1024 × 224 B = 0x38000
private def arR0Salts         : Nat := 0x80000 -- 1024 × 64 B  = 0x10000
private def arTree0           : Nat := 0x90000 -- 2048 × 64 B  = 0x20000
private def arPolyF           : Nat := 0xB0000 -- 512 × 40 B   = 0x5000
private def arPolyFNext       : Nat := 0xB6000 -- 512 × 40 B   = 0x5000
private def arPolyW           : Nat := 0xBC000 -- 512 × 40 B   = 0x5000
private def arPolyWNext       : Nat := 0xC2000 -- 512 × 40 B   = 0x5000
private def arLde1Coords      : Nat := 0xC8000 -- 5 × 0x4000   = 0x14000 (stride 16384 B = 2048 × 8 B)
private def arR1Payloads      : Nat := 0xDC000 -- 512 × 160 B  = 0x14000
private def arR1Salts         : Nat := 0xF0000 -- 512 × 64 B   = 0x8000
private def arTree1           : Nat := 0xF8000 -- 1024 × 64 B  = 0x10000
private def arOpenBuf0        : Nat := 0x110000 -- 16 KiB
private def arOpenBuf1        : Nat := 0x114000 -- 16 KiB
private def arOutFront        : Nat := 0x120000 -- 64 KiB (final two-cursor proof output!)

/-! ## Section 5: Complete Multi-Threaded x86-64 `cryptix-whir-prover` Machine Code

Global callee-saved invariants maintained throughout `cx_worker` and all subroutines:
- `rbp` = per-thread heap base (`rdi` from `ProverShell`)
- `r14` = `proverSharedArenaBase` (`0x0180_0000_0000`)
- `r15` = `rodataBase` (`0x0800_0000`)
-/

-- 5.1 Utilities: memcpy, memzero, bitRev
private def fnMemcpy : List AsmItem :=
  [ .label "fn_memcpy",
    xor32R .rcx .rcx,
    .label "fn_mc_loop",
    cmp64R .rcx .rdx, .jcc ccAE "fn_mc_done",
    ld8 .rax (mkAddr .rsi 0 (some .rcx) .one),
    st8 (mkAddr .rdi 0 (some .rcx) .one) .rax,
    add64I .rcx 1, .jmp "fn_mc_loop",
    .label "fn_mc_done", retI ]

private def fnMemzero : List AsmItem :=
  [ .label "fn_memzero",
    xor32R .rcx .rcx, xor32R .rax .rax,
    .label "fn_mz_loop",
    cmp64R .rcx .rsi, .jcc ccAE "fn_mz_done",
    st8 (mkAddr .rdi 0 (some .rcx) .one) .rax,
    add64I .rcx 1, .jmp "fn_mz_loop",
    .label "fn_mz_done", retI ]

private def fnBitRev : List AsmItem :=
  [ .label "fn_bitRev",
    xor32R .rax .rax, mov64R .rcx .rsi,
    .label "fn_br_loop",
    test64R .rcx .rcx, .jcc ccE "fn_br_done",
    shl64I .rax 1, mov64R .rdx .rdi, and64I .rdx 1, or64R .rax .rdx,
    shr64I .rdi 1, sub64I .rcx 1, .jmp "fn_br_loop",
    .label "fn_br_done", retI ]

-- 5.2 Goldilocks arithmetic (canonical `< p`)
private def fnGlAdd : List AsmItem :=
  [ .label "fn_glAdd",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)),
    sub64R .rdx .rsi,
    cmp64R .rdi .rdx, .jcc ccAE "fn_glAdd_sub",
    mov64R .rax .rdi, add64R .rax .rsi, retI,
    .label "fn_glAdd_sub",
    mov64R .rax .rdi, sub64R .rax .rdx, retI ]

private def fnGlSub : List AsmItem :=
  [ .label "fn_glSub",
    mov64R .rax .rdi,
    cmp64R .rdi .rsi, .jcc ccAE "fn_glSub_ge",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)),
    sub64R .rdx .rsi, add64R .rax .rdx, retI,
    .label "fn_glSub_ge",
    sub64R .rax .rsi, retI ]

private def fnGlMul : List AsmItem :=
  [ .label "fn_glMul",
    mov64R .rax .rdi, mul64R .rsi,
    mov64R .rcx .rdx, shr64I .rcx 32,
    mov32R .r8 .rdx, mov32I .r9 0xFFFFFFFF,
    sub64R .rax .rcx, .jcc ccAE "fn_glMul_nb",
    sub64R .rax .r9,
    .label "fn_glMul_nb",
    imul64R .r8 .r9, add64R .rax .r8, .jcc ccAE "fn_glMul_nc",
    add64R .rax .r9,
    .label "fn_glMul_nc",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)),
    cmp64R .rax .rdx, .jcc ccB "fn_glMul_done",
    sub64R .rax .rdx,
    .label "fn_glMul_done", retI ]

-- fn_glPow(rdi = base, rsi = exp) -> rax = base^exp mod p
private def fnGlPow : List AsmItem :=
  [ .label "fn_glPow",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rdi, mov64R .r12 .rsi, mov64I .r13 1,
    .label "fn_glp_loop",
    test64R .r12 .r12, .jcc ccE "fn_glp_done",
    mov64R .rax .r12, and64I .rax 1, test64R .rax .rax, .jcc ccE "fn_glp_sq",
    mov64R .rdi .r13, mov64R .rsi .rbx, .call "fn_glMul", mov64R .r13 .rax,
    .label "fn_glp_sq",
    mov64R .rdi .rbx, mov64R .rsi .rbx, .call "fn_glMul", mov64R .rbx .rax,
    shr64I .r12 1, .jmp "fn_glp_loop",
    .label "fn_glp_done",
    mov64R .rax .r13,
    popR .r13, popR .r12, popR .rbx, retI ]

private def fnGlSqPow : List AsmItem :=
  [ .label "fn_glSqPow",
    pushR .rbx, pushR .r12, mov64R .rbx .rdi, mov64R .r12 .rsi,
    .label "fn_glSq_loop",
    test64R .r12 .r12, .jcc ccE "fn_glSq_done",
    mov64R .rdi .rbx, mov64R .rsi .rbx, .call "fn_glMul", mov64R .rbx .rax,
    sub64I .r12 1, .jmp "fn_glSq_loop",
    .label "fn_glSq_done",
    mov64R .rax .rbx, popR .r12, popR .rbx, retI ]

private def fnGlInv : List AsmItem :=
  [ .label "fn_glInv",
    pushR .rbx, pushR .r12, pushR .r13, mov64R .rbx .rdi,
    mov64R .rdi .rbx, mov64R .rsi .rbx, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rbx, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rax, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rbx, .call "fn_glMul",
    mov64R .r12 .rax,
    mov64R .rdi .r12, mov64I .rsi 3, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r12, .call "fn_glMul",
    mov64R .r13 .rax,
    mov64R .rdi .r13, mov64I .rsi 6, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r13, .call "fn_glMul",
    mov64R .r12 .rax,
    mov64R .rdi .r12, mov64I .rsi 12, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r12, .call "fn_glMul",
    mov64R .rdi .rax, mov64I .rsi 6, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r13, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rax, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rbx, .call "fn_glMul",
    mov64R .r12 .rax,
    mov64R .rdi .r12, mov64R .rsi .r12, .call "fn_glMul",
    mov64R .rdi .rax, mov64R .rsi .rbx, .call "fn_glMul",
    mov64R .r13 .rax,
    mov64R .rdi .r12, mov64I .rsi 33, .call "fn_glSqPow",
    mov64R .rdi .rax, mov64R .rsi .r13, .call "fn_glMul",
    popR .r13, popR .r12, popR .rbx, retI ]

-- 5.3 Fp5 arithmetic (`X^5 - 3`, 40 B per element, aliasing-safe)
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
    add64I .r13 1, .jmp "fn_e5a_loop",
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
    add64I .r13 1, .jmp "fn_e5s_loop",
    .label "fn_e5s_done",
    popR .rdi, popR .r13, popR .r12, popR .rbx, retI ]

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
    add64I .r13 1, .jmp "fn_e5sb_loop",
    .label "fn_e5sb_done",
    popR .rdi, popR .r13, popR .r12, popR .rbx, retI ]

private def fnExt5Mul : List AsmItem :=
  [ .label "fn_ext5Mul",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 64,
    st64 (mkAddr .rsp 40) .rdi, st64 (mkAddr .rsp 48) .rsi, st64 (mkAddr .rsp 56) .rdx,
    xor32R .rax .rax,
    st64 (mkAddr .rsp 0) .rax, st64 (mkAddr .rsp 8) .rax,
    st64 (mkAddr .rsp 16) .rax, st64 (mkAddr .rsp 24) .rax, st64 (mkAddr .rsp 32) .rax,
    xor32R .rbx .rbx,
    .label "fn_e5m_i",
    cmp64I .rbx 5, .jcc ccAE "fn_e5m_copy",
    xor32R .r12 .r12,
    .label "fn_e5m_j",
    cmp64I .r12 5, .jcc ccAE "fn_e5m_inext",
    ld64 .rax (mkAddr .rsp 48), ld64 .rdi (mkAddr .rax 0 (some .rbx) .eight),
    ld64 .rcx (mkAddr .rsp 56), ld64 .rsi (mkAddr .rcx 0 (some .r12) .eight),
    .call "fn_glMul",
    mov64R .r13 .rbx, add64R .r13 .r12,
    cmp64I .r13 5, .jcc ccB "fn_e5m_add",
    sub64I .r13 5, mov64R .rdi .rax, mov64I .rsi 3, .call "fn_glMul",
    .label "fn_e5m_add",
    ld64 .rdi (mkAddr .rsp 0 (some .r13) .eight), mov64R .rsi .rax, .call "fn_glAdd",
    st64 (mkAddr .rsp 0 (some .r13) .eight) .rax,
    add64I .r12 1, .jmp "fn_e5m_j",
    .label "fn_e5m_inext",
    add64I .rbx 1, .jmp "fn_e5m_i",
    .label "fn_e5m_copy",
    ld64 .rcx (mkAddr .rsp 40),
    ld64 .rax (mkAddr .rsp 0),  st64 (mkAddr .rcx 0)  .rax,
    ld64 .rax (mkAddr .rsp 8),  st64 (mkAddr .rcx 8)  .rax,
    ld64 .rax (mkAddr .rsp 16), st64 (mkAddr .rcx 16) .rax,
    ld64 .rax (mkAddr .rsp 24), st64 (mkAddr .rcx 24) .rax,
    ld64 .rax (mkAddr .rsp 32), st64 (mkAddr .rcx 32) .rax,
    add64I .rsp 64,
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_ext5OneMinus(rdi = outPtr, rsi = xPtr): out = 1 - x (aliasing-safe)
private def fnExt5OneMinus : List AsmItem :=
  [ .label "fn_ext5OneMinus",
    sub64I .rsp 48,
    xor32R .rax .rax,
    st64 (mkAddr .rsp 8) .rax, st64 (mkAddr .rsp 16) .rax,
    st64 (mkAddr .rsp 24) .rax, st64 (mkAddr .rsp 32) .rax,
    mov64I .rax 1, st64 (mkAddr .rsp 0) .rax,
    mov64R .rdx .rsi, lea64 .rsi (mkAddr .rsp 0),
    .call "fn_ext5Sub",
    add64I .rsp 48, retI ]

-- fn_hornerExt5(rdi = outPtr, rsi = coeffsPtr, rdx = len, rcx = zPtr)
private def fnHornerExt5 : List AsmItem :=
  [ .label "fn_hornerExt5",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 32,
    st64 (mkAddr .rsp 0)  .rdi,
    st64 (mkAddr .rsp 8)  .rsi,
    st64 (mkAddr .rsp 16) .rcx,
    mov64R .rbx .rdx,
    mov64I .rsi 40, .call "fn_memzero",
    .label "fn_he5_loop",
    test64R .rbx .rbx, .jcc ccE "fn_he5_done",
    sub64I .rbx 1,
    ld64 .rdi (mkAddr .rsp 0), mov64R .rsi .rdi, ld64 .rdx (mkAddr .rsp 16),
    .call "fn_ext5Mul",
    imul64I .rdx .rbx 40, ld64 .rax (mkAddr .rsp 8), add64R .rdx .rax,
    ld64 .rdi (mkAddr .rsp 0), mov64R .rsi .rdi,
    .call "fn_ext5Add",
    .jmp "fn_he5_loop",
    .label "fn_he5_done",
    add64I .rsp 32,
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_addPowWeightTable(rdi = wPtr, rsi = len, rdx = coeffPtr, rcx = zPtr)
-- w[i] += coeff * z^i for i = 0..len-1
private def fnAddPowWeightTable : List AsmItem :=
  [ .label "fn_addPowWeightTable",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 80,
    -- [rsp+0..40) = cur, [rsp+40] = wPtr, [rsp+48] = len, [rsp+56] = zPtr
    st64 (mkAddr .rsp 40) .rdi,
    st64 (mkAddr .rsp 48) .rsi,
    st64 (mkAddr .rsp 56) .rcx,
    lea64 .rdi (mkAddr .rsp 0), mov64R .rsi .rdx, mov64I .rdx 40, .call "fn_memcpy",
    xor32R .rbx .rbx,
    .label "fn_apw_loop",
    ld64 .rax (mkAddr .rsp 48),
    cmp64R .rbx .rax, .jcc ccAE "fn_apw_done",
    imul64I .rdi .rbx 40, ld64 .rax (mkAddr .rsp 40), add64R .rdi .rax,
    mov64R .rsi .rdi, lea64 .rdx (mkAddr .rsp 0),
    .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rsp 0), mov64R .rsi .rdi, ld64 .rdx (mkAddr .rsp 56),
    .call "fn_ext5Mul",
    add64I .rbx 1, .jmp "fn_apw_loop",
    .label "fn_apw_done",
    add64I .rsp 80,
    popR .r13, popR .r12, popR .rbx, retI ]

-- 5.4 BLAKE2b-512 helpers (100% routed through verified `blake2b512_compress_8way_zmm`!)
private def fnB2FillVHiAll8 : List AsmItem :=
  [ .label "fn_b2FillVHiAll8",
    xor32R .rcx .rcx,
    .label "fn_b2fv_w",
    cmp64I .rcx 8, .jcc ccAE "fn_b2fv_done",
    ld64 .rax (mkAddr .r15 roB2IvOff (some .rcx) .eight),
    cmp64I .rcx 4, .jcc ccNE "fn_b2fv_c6",
    xor64R .rax .rdi, .jmp "fn_b2fv_st",
    .label "fn_b2fv_c6",
    cmp64I .rcx 6, .jcc ccNE "fn_b2fv_st",
    test64R .rsi .rsi, .jcc ccE "fn_b2fv_st",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 16)), xor64R .rax .rdx,
    .label "fn_b2fv_st",
    mov64R .r8 .rcx, add64I .r8 8, shl64I .r8 6,
    lea64 .r9 (mkAddr .rbp regB2V (some .r8) .one),
    xor32R .r10 .r10,
    .label "fn_b2fv_lane",
    cmp64I .r10 8, .jcc ccAE "fn_b2fv_wnext",
    st64 (mkAddr .r9 0 (some .r10) .eight) .rax,
    add64I .r10 1, .jmp "fn_b2fv_lane",
    .label "fn_b2fv_wnext",
    add64I .rcx 1, .jmp "fn_b2fv_w",
    .label "fn_b2fv_done", retI ]

private def fnB2SplatHAll8 : List AsmItem :=
  [ .label "fn_b2SplatHAll8",
    xor32R .rcx .rcx,
    .label "fn_b2sh_w",
    cmp64I .rcx 8, .jcc ccAE "fn_b2sh_done",
    ld64 .rax (mkAddr .rdi 0 (some .rcx) .eight),
    mov64R .r8 .rcx, shl64I .r8 6,
    lea64 .r9 (mkAddr .rbp regB2V (some .r8) .one),
    xor32R .r10 .r10,
    .label "fn_b2sh_l",
    cmp64I .r10 8, .jcc ccAE "fn_b2sh_wn",
    st64 (mkAddr .r9 0 (some .r10) .eight) .rax,
    add64I .r10 1, .jmp "fn_b2sh_l",
    .label "fn_b2sh_wn",
    add64I .rcx 1, .jmp "fn_b2sh_w",
    .label "fn_b2sh_done", retI ]

private def fnB2bCompress1 : List AsmItem :=
  [ .label "fn_b2bCompress1",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rsi, mov64R .r12 .r8,
    pushR .rdx, pushR .rcx,
    .call "fn_b2SplatHAll8",
    popR .rsi, popR .rdi,
    .call "fn_b2FillVHiAll8",
    xor32R .rcx .rcx,
    .label "fn_b2c1_m",
    cmp64I .rcx 16, .jcc ccAE "fn_b2c1_call",
    ld64 .rax (mkAddr .rbx 0 (some .rcx) .eight),
    mov64R .r8 .rcx, shl64I .r8 6,
    st64 (mkAddr .rbp regB2M (some .r8) .one) .rax,
    add64I .rcx 1, .jmp "fn_b2c1_m",
    .label "fn_b2c1_call",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    xor32R .rcx .rcx,
    .label "fn_b2c1_out",
    cmp64I .rcx 8, .jcc ccAE "fn_b2c1_done",
    mov64R .r8 .rcx, shl64I .r8 6,
    ld64 .rax (mkAddr .rbp regB2H (some .r8) .one),
    st64 (mkAddr .r12 0 (some .rcx) .eight) .rax,
    add64I .rcx 1, .jmp "fn_b2c1_out",
    .label "fn_b2c1_done",
    popR .r13, popR .r12, popR .rbx, retI ]

private def fnB2bHashBytes : List AsmItem :=
  [ .label "fn_b2bHashBytes",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 48,
    st64 (mkAddr .rsp 0) .rsi, st64 (mkAddr .rsp 8) .rdx, st64 (mkAddr .rsp 16) .rcx,
    mov64R .rsi .rdi, mov64R .rdi .rcx, mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rax (mkAddr .rsp 8), test64R .rax .rax, .jcc ccNE "fn_b2hb_nz",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    ld64 .rdi (mkAddr .rsp 16), lea64 .rsi (mkAddr .rbp regB2Blk),
    xor32R .rdx .rdx, mov64I .rcx 1, ld64 .r8 (mkAddr .rsp 16), .call "fn_b2bCompress1",
    .jmp "fn_b2hb_done",
    .label "fn_b2hb_nz",
    xor32R .rbx .rbx,
    .label "fn_b2hb_loop",
    ld64 .r12 (mkAddr .rsp 8), mov64R .r13 .r12, sub64R .r13 .rbx,
    cmp64I .r13 128, .jcc ccBE "fn_b2hb_last",
    lea64 .rdi (mkAddr .rbp regB2Blk), ld64 .rsi (mkAddr .rsp 0), add64R .rsi .rbx,
    mov64I .rdx 128, .call "fn_memcpy",
    add64I .rbx 128,
    ld64 .rdi (mkAddr .rsp 16), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64R .rdx .rbx, xor32R .rcx .rcx, ld64 .r8 (mkAddr .rsp 16), .call "fn_b2bCompress1",
    .jmp "fn_b2hb_loop",
    .label "fn_b2hb_last",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    lea64 .rdi (mkAddr .rbp regB2Blk), ld64 .rsi (mkAddr .rsp 0), add64R .rsi .rbx,
    mov64R .rdx .r13, .call "fn_memcpy",
    ld64 .rdi (mkAddr .rsp 16), lea64 .rsi (mkAddr .rbp regB2Blk),
    ld64 .rdx (mkAddr .rsp 8), mov64I .rcx 1, ld64 .r8 (mkAddr .rsp 16), .call "fn_b2bCompress1",
    .label "fn_b2hb_done",
    add64I .rsp 48, popR .r13, popR .r12, popR .rbx, retI ]

private def fnB2bCompressPairs8Way : List AsmItem :=
  [ .label "fn_b2bCompressPairs8Way",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rsi, mov64R .r12 .rdx, mov64R .r13 .rcx,
    .call "fn_b2SplatHAll8",
    mov64I .rdi 128, mov64I .rsi 1, .call "fn_b2FillVHiAll8",
    xor32R .rcx .rcx,
    .label "fn_b2p8_l",
    cmp64I .rcx 8, .jcc ccAE "fn_b2p8_call",
    mov64R .rdi .rcx, cmp64R .rdi .r13, .jcc ccB "fn_b2p8_inb",
    xor32R .rdi .rdi,
    .label "fn_b2p8_inb",
    shl64I .rdi 7, add64R .rdi .rbx,
    xor32R .r8 .r8,
    .label "fn_b2p8_w",
    cmp64I .r8 16, .jcc ccAE "fn_b2p8_ln",
    ld64 .rax (mkAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2M (some .r9) .one),
    st64 (mkAddr .r10 0 (some .rcx) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2p8_w",
    .label "fn_b2p8_ln",
    add64I .rcx 1, .jmp "fn_b2p8_l",
    .label "fn_b2p8_call",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    xor32R .rcx .rcx,
    .label "fn_b2p8_ul",
    cmp64R .rcx .r13, .jcc ccAE "fn_b2p8_done",
    mov64R .rdi .rcx, shl64I .rdi 6, add64R .rdi .r12,
    xor32R .r8 .r8,
    .label "fn_b2p8_uw",
    cmp64I .r8 8, .jcc ccAE "fn_b2p8_uln",
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2H (some .r9) .one),
    ld64 .rax (mkAddr .r10 0 (some .rcx) .eight),
    st64 (mkAddr .rdi 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2p8_uw",
    .label "fn_b2p8_uln",
    add64I .rcx 1, .jmp "fn_b2p8_ul",
    .label "fn_b2p8_done",
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_deriveLeafSalts8Way(rdi = saltH1_ptr, rsi = numLeaves, rdx = startLeaf, rcx = dst8Salts_ptr)
private def fnDeriveLeafSalts8Way : List AsmItem :=
  [ .label "fn_deriveLeafSalts8Way",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rsi, mov64R .r12 .rdx, mov64R .r13 .rcx,
    .call "fn_b2SplatHAll8",
    mov64I .rdi 144, mov64I .rsi 1, .call "fn_b2FillVHiAll8",
    lea64 .rdi (mkAddr .rbp regB2M), mov64I .rsi 1024, .call "fn_memzero",
    xor32R .rcx .rcx,
    .label "fn_dls_l",
    cmp64I .rcx 8, .jcc ccAE "fn_dls_call",
    st64 (mkAddr .rbp regB2M (some .rcx) .eight) .rbx,
    mov64R .rax .r12, add64R .rax .rcx,
    st64 (mkAddr .rbp (regB2M + 64) (some .rcx) .eight) .rax,
    add64I .rcx 1, .jmp "fn_dls_l",
    .label "fn_dls_call",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    xor32R .rcx .rcx,
    .label "fn_dls_ul",
    cmp64I .rcx 8, .jcc ccAE "fn_dls_done",
    mov64R .rdi .rcx, shl64I .rdi 6, add64R .rdi .r13,
    xor32R .r8 .r8,
    .label "fn_dls_uw",
    cmp64I .r8 8, .jcc ccAE "fn_dls_uln",
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2H (some .r9) .one),
    ld64 .rax (mkAddr .r10 0 (some .rcx) .eight),
    st64 (mkAddr .rdi 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_dls_uw",
    .label "fn_dls_uln",
    add64I .rcx 1, .jmp "fn_dls_ul",
    .label "fn_dls_done",
    popR .r13, popR .r12, popR .rbx, retI ]

-- Generalized 1..3-block 8-way leaf hasher (handles 64 B, 160 B, 224 B, and 288 B leaves via `blake2b512_compress_8way_zmm`!)
-- fn_b2bHashFixedLen8Way(rdi = initH_ptr, rsi = rowsBase_ptr, rdx = rowByteLen,
--                        rcx = saltsPtr_or_0, r8 = dst8Digests_ptr)
-- Stages 8 payloads into `rbp + regLeafBuf8 + lane * 384` (up to 384 B = 3 blocks)!
private def fnB2bHashFixedLen8Way : List AsmItem :=
  -- stack: [rsp+0]=initH, [rsp+8]=rowsBase, [rsp+16]=rowByteLen, [rsp+24]=saltsPtr,
  --        [rsp+32]=dstPtr, [rsp+40]=totalLen, [rsp+48]=blkOff
  [ .label "fn_b2bHashFixedLen8Way",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 64,
    st64 (mkAddr .rsp 0) .rdi, st64 (mkAddr .rsp 8) .rsi,
    st64 (mkAddr .rsp 16) .rdx, st64 (mkAddr .rsp 24) .rcx, st64 (mkAddr .rsp 32) .r8,
    mov64R .rax .rdx,
    test64R .rcx .rcx, .jcc ccE "fn_hf8_ns",
    add64I .rax 64,
    .label "fn_hf8_ns",
    st64 (mkAddr .rsp 40) .rax,     -- totalLen ∈ {64, 160, 224, 288}
    lea64 .rdi (mkAddr .rbp regLeafBuf8), mov64I .rsi 3072, .call "fn_memzero",
    xor32R .rbx .rbx,               -- lane = 0..7
    .label "fn_hf8_st",
    cmp64I .rbx 8, .jcc ccAE "fn_hf8_init",
    imul64I .rdi .rbx 384, lea64 .rdi (mkAddr .rbp regLeafBuf8 (some .rdi) .one),
    ld64 .rdx (mkAddr .rsp 16),
    mov64R .rsi .rbx, imul64R .rsi .rdx, ld64 .rax (mkAddr .rsp 8), add64R .rsi .rax,
    .call "fn_memcpy",
    ld64 .rcx (mkAddr .rsp 24), test64R .rcx .rcx, .jcc ccE "fn_hf8_stn",
    imul64I .rdi .rbx 384, ld64 .rax (mkAddr .rsp 16), add64R .rdi .rax,
    lea64 .rdi (mkAddr .rbp regLeafBuf8 (some .rdi) .one),
    mov64R .rsi .rbx, shl64I .rsi 6, add64R .rsi .rcx,
    mov64I .rdx 64, .call "fn_memcpy",
    .label "fn_hf8_stn",
    add64I .rbx 1, .jmp "fn_hf8_st",
    -- Splat initial H into regB2V[0..7], then loop over 128 B blocks!
    .label "fn_hf8_init",
    ld64 .rdi (mkAddr .rsp 0), .call "fn_b2SplatHAll8",
    xor32R .rax .rax, st64 (mkAddr .rsp 48) .rax, -- blkOff = 0
    .label "fn_hf8_blk",
    ld64 .rbx (mkAddr .rsp 48),     -- blkOff
    ld64 .r12 (mkAddr .rsp 40),     -- totalLen
    mov64R .r13 .rbx, add64I .r13 128, -- blkOff + 128
    cmp64R .r13 .r12,
    .jcc ccAE "fn_hf8_last",
    -- Non-final block: tLo = blkOff + 128, isLast = 0
    mov64R .rdi .r13, xor32R .rsi .rsi, .call "fn_b2FillVHiAll8",
    .jmp "fn_hf8_xpose",
    .label "fn_hf8_last",
    mov64R .rdi .r12, mov64I .rsi 1, .call "fn_b2FillVHiAll8",
    .label "fn_hf8_xpose",
    xor32R .rcx .rcx,               -- lane = 0..7
    .label "fn_hf8_xl",
    cmp64I .rcx 8, .jcc ccAE "fn_hf8_comp",
    imul64I .rdi .rcx 384, add64R .rdi .rbx,
    lea64 .rdi (mkAddr .rbp regLeafBuf8 (some .rdi) .one),
    xor32R .r8 .r8,
    .label "fn_hf8_xw",
    cmp64I .r8 16, .jcc ccAE "fn_hf8_xln",
    ld64 .rax (mkAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2M (some .r9) .one),
    st64 (mkAddr .r10 0 (some .rcx) .eight) .rax,
    add64I .r8 1, .jmp "fn_hf8_xw",
    .label "fn_hf8_xln",
    add64I .rcx 1, .jmp "fn_hf8_xl",
    .label "fn_hf8_comp",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    cmp64R .r13 .r12, .jcc ccAE "fn_hf8_unpack",
    -- Advance to next block: copy regB2H (512 B) -> regB2V[0..7], blkOff += 128
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2H), mov64I .rdx 512, .call "fn_memcpy",
    st64 (mkAddr .rsp 48) .r13,
    .jmp "fn_hf8_blk",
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
    add64I .rsp 64, popR .r13, popR .r12, popR .rbx, retI ]

-- 5.5 Per-Thread `ZookMsb` Sub-Seed & CSPRNG (zero shared mutable state — safe in parallel Phase 1!)
-- fn_deriveSubSeed(rdi = tag, rsi = idx, rdx = out32Ptr)
private def fnDeriveSubSeed : List AsmItem :=
  [ .label "fn_deriveSubSeed",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rdi, mov64R .r12 .rsi, mov64R .r13 .rdx,
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    st64 (mkAddr .rbp regB2Blk) .rbx,
    st64 (mkAddr .rbp (regB2Blk + 8)) .r12,
    lea64 .rdi (mkAddr .r14 arSeedMixH1), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 144, mov64I .rcx 1, lea64 .r8 (mkAddr .rbp regCsprngOut),
    .call "fn_b2bCompress1",
    mov64R .rdi .r13, lea64 .rsi (mkAddr .rbp regCsprngOut), mov64I .rdx 32, .call "fn_memcpy",
    popR .r13, popR .r12, popR .rbx, retI ]

-- fn_csprngFillBase(rdi = seed32Ptr, rsi = dstU64Ptr, rdx = count <= 4096)
-- Exact match to `Cryptix.CertiWHIR.Prover.csprngBaseVec` (chunk 0, `< p` rejection sampling)!
private def fnCsprngFillBase : List AsmItem :=
  [ .label "fn_csprngFillBase",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 32,
    st64 (mkAddr .rsp 0) .rsi,      -- dstPtr
    st64 (mkAddr .rsp 8) .rdx,      -- count
    -- Precompute keyed CSPRNG h1 in rbp + regCsprngH1
    pushR .rdi,
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    popR .rsi,
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rdx 32, .call "fn_memcpy",
    lea64 .rdi (mkAddr .r15 roB2CsprngInitOff), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 128, xor32R .rcx .rcx, lea64 .r8 (mkAddr .rbp regCsprngH1),
    .call "fn_b2bCompress1",
    xor32R .rbx .rbx,               -- emitted = 0
    xor32R .r12 .r12,               -- ctr = 0
    .label "fn_cf_blk",
    ld64 .rax (mkAddr .rsp 8),
    cmp64R .rbx .rax, .jcc ccAE "fn_cf_done",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    -- chunkIdx = 0 at +0, ctr at +8
    st64 (mkAddr .rbp (regB2Blk + 8)) .r12,
    add64I .r12 1,
    lea64 .rdi (mkAddr .rbp regCsprngH1), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 144, mov64I .rcx 1, lea64 .r8 (mkAddr .rbp regCsprngOut),
    .call "fn_b2bCompress1",
    xor32R .r13 .r13,               -- w = 0..7
    .label "fn_cf_w",
    cmp64I .r13 8, .jcc ccAE "fn_cf_blk",
    ld64 .rax (mkAddr .rsp 8), cmp64R .rbx .rax, .jcc ccAE "fn_cf_done",
    ld64 .rcx (mkAddr .rbp regCsprngOut (some .r13) .eight),
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)), -- p
    cmp64R .rcx .rdx, .jcc ccAE "fn_cf_wn",
    ld64 .rdi (mkAddr .rsp 0),
    st64 (mkAddr .rdi 0 (some .rbx) .eight) .rcx,
    add64I .rbx 1,
    .label "fn_cf_wn",
    add64I .r13 1, .jmp "fn_cf_w",
    .label "fn_cf_done",
    add64I .rsp 32, popR .r13, popR .r12, popR .rbx, retI ]

-- 5.6 WHIR `V7Challenger` & 8-Way AVX-512 Single-Block WHIR PoW Grinder
private def fnChalObserve : List AsmItem :=
  [ .label "fn_chalObserve",
    pushR .rsi,
    ld64 .rcx (mkAddr .r14 arChalPendLen),
    mov64R .rdx .rsi, mov64R .rsi .rdi,
    lea64 .rdi (mkAddr .r14 arChalPending (some .rcx) .one),
    .call "fn_memcpy",
    popR .rsi,
    ld64 .rcx (mkAddr .r14 arChalPendLen), add64R .rcx .rsi,
    st64 (mkAddr .r14 arChalPendLen) .rcx,
    mov64I .rax 8, st64 (mkAddr .r14 arChalOutPos) .rax,
    retI ]

-- fn_chalObserveTagged(rdi = domInitH_ptr, rsi = payloadPtr, rdx = payloadLen)
private def fnChalObserveTagged : List AsmItem :=
  [ .label "fn_chalObserveTagged",
    lea64 .rcx (mkAddr .rbp regTmp2),
    .call "fn_b2bHashBytes",
    lea64 .rdi (mkAddr .rbp regTmp2), mov64I .rsi 64,
    .call "fn_chalObserve",
    retI ]

private def fnChalFlush : List AsmItem :=
  [ .label "fn_chalFlush",
    ld64 .rax (mkAddr .r14 arChalPendLen), test64R .rax .rax, .jcc ccE "fn_cf_end",
    ld64 .rcx (mkAddr .r14 arChalRound), add64I .rcx 1, st64 (mkAddr .r14 arChalRound) .rcx,
    st64 (mkAddr .rbp regB2Msg) .rcx,
    lea64 .rdi (mkAddr .rbp (regB2Msg + 8)), lea64 .rsi (mkAddr .r14 arChalState), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rdx (mkAddr .r14 arChalPendLen),
    lea64 .rdi (mkAddr .rbp (regB2Msg + 72)), lea64 .rsi (mkAddr .r14 arChalPending), .call "fn_memcpy",
    ld64 .rdx (mkAddr .r14 arChalPendLen), add64I .rdx 72,
    lea64 .rdi (mkAddr .r15 roB2WhirAbsOff), lea64 .rsi (mkAddr .rbp regB2Msg),
    lea64 .rcx (mkAddr .r14 arChalState), .call "fn_b2bHashBytes",
    xor32R .rax .rax,
    st64 (mkAddr .r14 arChalPendLen) .rax, st64 (mkAddr .r14 arChalSqzCtr) .rax,
    mov64I .rax 8, st64 (mkAddr .r14 arChalOutPos) .rax,
    .label "fn_cf_end", retI ]

private def fnChalSampleU64 : List AsmItem :=
  [ .label "fn_chalSampleU64",
    .call "fn_chalFlush",
    ld64 .rcx (mkAddr .r14 arChalOutPos), cmp64I .rcx 8, .jcc ccB "fn_cs_take",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    ld64 .rax (mkAddr .r14 arChalRound), st64 (mkAddr .rbp regB2Blk) .rax,
    lea64 .rdi (mkAddr .rbp (regB2Blk + 8)), lea64 .rsi (mkAddr .r14 arChalState), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arChalSqzCtr), st64 (mkAddr .rbp (regB2Blk + 72)) .rax,
    add64I .rax 1, st64 (mkAddr .r14 arChalSqzCtr) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirSqzOff), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 80, mov64I .rcx 1, lea64 .r8 (mkAddr .r14 arChalOutWords), .call "fn_b2bCompress1",
    xor32R .rcx .rcx,
    .label "fn_cs_take",
    ld64 .rax (mkAddr .r14 arChalOutWords (some .rcx) .eight),
    add64I .rcx 1, st64 (mkAddr .r14 arChalOutPos) .rcx,
    retI ]

private def fnChalSampleExt5 : List AsmItem :=
  [ .label "fn_chalSampleExt5",
    pushR .rbx, pushR .r12, mov64R .rbx .rdi, xor32R .r12 .r12,
    .label "fn_cse_c",
    cmp64I .r12 5, .jcc ccAE "fn_cse_done",
    .label "fn_cse_rej",
    .call "fn_chalSampleU64",
    ld64 .rdx (mkAddr .r15 (roGlConstsOff + 8)), cmp64R .rax .rdx, .jcc ccAE "fn_cse_rej",
    st64 (mkAddr .rbx 0 (some .r12) .eight) .rax,
    add64I .r12 1, .jmp "fn_cse_c",
    .label "fn_cse_done",
    popR .r12, popR .rbx, retI ]

-- fn_whirGrindPow8Way(rdi = qpowBits) -> rax = exact smallest winning nonce (observes winning digest into ch!)
-- Runs 8 single-block BLAKE2b-512(.whirPow, nonce_le || chFlushed.state) per call via `blake2b512_compress_8way_zmm`!
private def fnWhirGrindPow8Way : List AsmItem :=
  [ .label "fn_whirGrindPow8Way",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64I .r12 1, mov64R .rcx .rdi, shl64CL .r12, sub64I .r12 1, -- r12 = mask
    .call "fn_chalFlush",
    -- Pre-fill m[1..8] with splatted ch.state[0..7] and m[9..15] = 0
    lea64 .rdi (mkAddr .rbp regB2M), mov64I .rsi 1024, .call "fn_memzero",
    xor32R .rcx .rcx,
    .label "fn_wgp_sm",
    cmp64I .rcx 8, .jcc ccAE "fn_wgp_go",
    ld64 .rax (mkAddr .r14 arChalState (some .rcx) .eight),
    mov64R .r8 .rcx, add64I .r8 1, shl64I .r8 6,
    lea64 .r9 (mkAddr .rbp regB2M (some .r8) .one),
    xor32R .r10 .r10,
    .label "fn_wgp_sml",
    cmp64I .r10 8, .jcc ccAE "fn_wgp_smn",
    st64 (mkAddr .r9 0 (some .r10) .eight) .rax,
    add64I .r10 1, .jmp "fn_wgp_sml",
    .label "fn_wgp_smn",
    add64I .rcx 1, .jmp "fn_wgp_sm",
    .label "fn_wgp_go",
    xor32R .rbx .rbx,               -- baseNonce = 0
    .label "fn_wgp_search",
    lea64 .rdi (mkAddr .r15 roB2WhirPowOff), .call "fn_b2SplatHAll8",
    mov64I .rdi 72, mov64I .rsi 1, .call "fn_b2FillVHiAll8",
    xor32R .rcx .rcx,
    .label "fn_wgp_m0",
    cmp64I .rcx 8, .jcc ccAE "fn_wgp_call",
    mov64R .rax .rbx, add64R .rax .rcx,
    st64 (mkAddr .rbp regB2M (some .rcx) .eight) .rax,
    add64I .rcx 1, .jmp "fn_wgp_m0",
    .label "fn_wgp_call",
    lea64 .rdi (mkAddr .rbp regB2V), lea64 .rsi (mkAddr .rbp regB2M), lea64 .rdx (mkAddr .rbp regB2H),
    .call "blake2b512_compress_8way_zmm",
    xor32R .rcx .rcx,
    .label "fn_wgp_scan",
    cmp64I .rcx 8, .jcc ccAE "fn_wgp_next",
    ld64 .rax (mkAddr .rbp regB2H (some .rcx) .eight),
    and64R .rax .r12, test64R .rax .rax, .jcc ccE "fn_wgp_hit",
    add64I .rcx 1, .jmp "fn_wgp_scan",
    .label "fn_wgp_next",
    add64I .rbx 8, .jmp "fn_wgp_search",
    .label "fn_wgp_hit",
    mov64R .r13 .rbx, add64R .r13 .rcx, -- winning nonce
    -- Unpack winning digest from lane rcx into regTmp2 (64 B) and observe into ch!
    xor32R .r8 .r8,
    .label "fn_wgp_ud",
    cmp64I .r8 8, .jcc ccAE "fn_wgp_obs",
    mov64R .r9 .r8, shl64I .r9 6, lea64 .r10 (mkAddr .rbp regB2H (some .r9) .one),
    ld64 .rax (mkAddr .r10 0 (some .rcx) .eight),
    st64 (mkAddr .rbp regTmp2 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_wgp_ud",
    .label "fn_wgp_obs",
    lea64 .rdi (mkAddr .rbp regTmp2), mov64I .rsi 64, .call "fn_chalObserve",
    mov64R .rax .r13,
    popR .r13, popR .r12, popR .rbx, retI ]

-- 5.7 Goldilocks Radix-2 DIT NTT Calling `goldilocks_butterfly_8way_zmm` Verbatim!
private def fnBitRevPermute : List AsmItem :=
  [ .label "fn_bitRevPermute",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rdi, mov64R .r12 .rsi,
    mov64I .r13 1, mov64R .rcx .rsi, shl64CL .r13,
    xor32R .r8 .r8,
    .label "fn_brp_loop",
    cmp64R .r8 .r13, .jcc ccAE "fn_brp_done",
    pushR .r8, mov64R .rdi .r8, mov64R .rsi .r12, .call "fn_bitRev", popR .r8,
    cmp64R .r8 .rax, .jcc ccAE "fn_brp_next",
    ld64 .rcx (mkAddr .rbx 0 (some .r8) .eight),
    ld64 .rdx (mkAddr .rbx 0 (some .rax) .eight),
    st64 (mkAddr .rbx 0 (some .r8) .eight) .rdx,
    st64 (mkAddr .rbx 0 (some .rax) .eight) .rcx,
    .label "fn_brp_next",
    add64I .r8 1, .jmp "fn_brp_loop",
    .label "fn_brp_done",
    popR .r13, popR .r12, popR .rbx, retI ]

private def fnNttDitCore : List AsmItem :=
  [ .label "fn_nttDitCore",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 64,
    st64 (mkAddr .rsp 0) .rdi, st64 (mkAddr .rsp 8) .rsi, st64 (mkAddr .rsp 16) .rdx,
    mov64I .rax 1, mov64R .rcx .rsi, shl64CL .rax, st64 (mkAddr .rsp 40) .rax,
    xor32R .rax .rax, st64 (mkAddr .rsp 24) .rax,
    .label "fn_ntt_stage",
    ld64 .rcx (mkAddr .rsp 24), ld64 .rax (mkAddr .rsp 8),
    cmp64R .rcx .rax, .jcc ccAE "fn_ntt_done",
    mov64I .rax 1, shl64CL .rax, st64 (mkAddr .rsp 32) .rax,
    mov64R .rdx .rax, sub64I .rdx 1, shl64I .rdx 3,
    ld64 .rsi (mkAddr .rsp 16), add64R .rdx .rsi, st64 (mkAddr .rsp 48) .rdx,
    xor32R .rbx .rbx,
    .label "fn_ntt_blk",
    ld64 .rax (mkAddr .rsp 40), cmp64R .rbx .rax, .jcc ccAE "fn_ntt_snext",
    ld64 .r12 (mkAddr .rsp 32), cmp64I .r12 8, .jcc ccAE "fn_ntt_8way",
    xor32R .r13 .r13,
    .label "fn_ntt_sc",
    cmp64R .r13 .r12, .jcc ccAE "fn_ntt_bnext",
    ld64 .rax (mkAddr .rsp 0),
    mov64R .rcx .rbx, add64R .rcx .r13, add64R .rcx .r12,
    ld64 .rdi (mkAddr .rax 0 (some .rcx) .eight),
    ld64 .rdx (mkAddr .rsp 48), ld64 .rsi (mkAddr .rdx 0 (some .r13) .eight),
    .call "fn_glMul",
    pushR .rax,
    ld64 .rdx (mkAddr .rsp 8), mov64R .rcx .rbx, add64R .rcx .r13,
    ld64 .rdi (mkAddr .rdx 0 (some .rcx) .eight),
    pushR .rdi, mov64R .rsi .rax, .call "fn_glAdd",
    ld64 .rdx (mkAddr .rsp 16), mov64R .rcx .rbx, add64R .rcx .r13,
    st64 (mkAddr .rdx 0 (some .rcx) .eight) .rax,
    popR .rdi, popR .rsi, .call "fn_glSub",
    ld64 .rdx (mkAddr .rsp 0), mov64R .rcx .rbx, add64R .rcx .r13, add64R .rcx .r12,
    st64 (mkAddr .rdx 0 (some .rcx) .eight) .rax,
    add64I .r13 1, .jmp "fn_ntt_sc",
    .label "fn_ntt_8way",
    xor32R .r13 .r13,
    .label "fn_ntt_8l",
    cmp64R .r13 .r12, .jcc ccAE "fn_ntt_bnext",
    ld64 .rax (mkAddr .rsp 0), mov64R .rcx .rbx, add64R .rcx .r13,
    lea64 .rdi (mkAddr .rax 0 (some .rcx) .eight),
    add64R .rcx .r12, lea64 .rsi (mkAddr .rax 0 (some .rcx) .eight),
    ld64 .rax (mkAddr .rsp 48), lea64 .rdx (mkAddr .rax 0 (some .r13) .eight),
    lea64 .rcx (mkAddr .r15 roGlConstsOff),
    .call "goldilocks_butterfly_8way_zmm",
    add64I .r13 8, .jmp "fn_ntt_8l",
    .label "fn_ntt_bnext",
    add64R .rbx .r12, add64R .rbx .r12, .jmp "fn_ntt_blk",
    .label "fn_ntt_snext",
    ld64 .rax (mkAddr .rsp 24), add64I .rax 1, st64 (mkAddr .rsp 24) .rax,
    .jmp "fn_ntt_stage",
    .label "fn_ntt_done",
    add64I .rsp 64, popR .r13, popR .r12, popR .rbx, retI ]

-- 5.8 Persistent Sense-Reversing `futex` Barrier & Parallel 8-Way Merkle Internal Tree Build
private def fnBarrierWait : List AsmItem :=
  [ .label "fn_barrierWait",
    mov64I .r8 barrierPhaseSeqAddr, mov64I .r9 barrierArrivedAddr,
    mov32I .rax 1,
    .raw [0xF0, 0x41, 0x0F, 0xC1, 0x01], -- lock xadd dword [r9], eax
    add64I .rax 1, cmp32R .rax .rdi, .jcc ccNE "fn_bar_wait",
    xor32R .rcx .rcx, st32 (mkAddr .r9 0) .rcx,
    .raw [0xF0, 0x41, 0xFF, 0x00],       -- lock inc dword [r8]
    mov64R .rdi .r8, mov32I .rsi (UInt32.ofNat futexWakePrivate),
    mov32I .rdx (UInt32.ofNat futexWakeAll),
    xor32R .r10 .r10, xor32R .r8 .r8, xor32R .r9 .r9,
    mov32I .rax (UInt32.ofNat nrFutex), syscallI, retI,
    .label "fn_bar_wait",
    ld32 .rax (mkAddr .r8 0), cmp32R .rax .rsi, .jcc ccNE "fn_bar_done",
    pushR .rdi, pushR .rsi,
    mov64R .rdi .r8, mov32R .rdx .rsi,
    mov32I .rsi (UInt32.ofNat futexWaitPrivate),
    xor32R .r10 .r10, xor32R .r8 .r8, xor32R .r9 .r9,
    mov32I .rax (UInt32.ofNat nrFutex), syscallI,
    popR .rsi, popR .rdi, mov64I .r8 barrierPhaseSeqAddr,
    .jmp "fn_bar_wait",
    .label "fn_bar_done", retI ]

private def fnNextBarrier : List AsmItem :=
  [ .label "fn_nextBarrier",
    ld64 .rdi (mkAddr .rbp regNThreads),
    ld64 .rsi (mkAddr .rbp regBarrierGen),
    mov64R .rax .rsi, add64I .rax 1, st64 (mkAddr .rbp regBarrierGen) .rax,
    .call "fn_barrierWait", retI ]

private def fnBuildMerkleInternalPar : List AsmItem :=
  [ .label "fn_buildMerkleInternalPar",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 48,
    st64 (mkAddr .rsp 0) .rdi, st64 (mkAddr .rsp 8) .rsi,
    xor32R .rax .rax, st64 (mkAddr .rsp 16) .rax, st64 (mkAddr .rsp 32) .rax,
    mov64I .rax 1, mov64R .rcx .rsi, shl64CL .rax, st64 (mkAddr .rsp 24) .rax,
    .label "fn_bmi_lv",
    ld64 .rcx (mkAddr .rsp 32), ld64 .rax (mkAddr .rsp 8),
    cmp64R .rcx .rax, .jcc ccAE "fn_bmi_done",
    ld64 .r12 (mkAddr .rsp 24), mov64R .r13 .r12, shr64I .r13 1,
    ld64 .rbx (mkAddr .rsp 16), mov64R .rax .r12, shl64I .rax 6, add64R .rax .rbx,
    pushR .rax,
    cmp64I .r13 8, .jcc ccB "fn_bmi_small",
    mov64R .rax .r13, shr64I .rax 3, pushR .rax,
    ld64 .r12 (mkAddr .rbp regTid),
    .label "fn_bmi_gl",
    ld64 .rax (mkAddr .rsp 0), cmp64R .r12 .rax, .jcc ccAE "fn_bmi_gdone",
    ld64 .rdi (mkAddr .rbp regCompInitPtr),
    ld64 .rsi (mkAddr .rsp 16), add64R .rsi .rbx,
    mov64R .rax .r12, shl64I .rax 10, add64R .rsi .rax,
    ld64 .rdx (mkAddr .rsp 16), ld64 .rax (mkAddr .rsp 8), add64R .rdx .rax,
    mov64R .rax .r12, shl64I .rax 9, add64R .rdx .rax,
    mov64I .rcx 8, .call "fn_b2bCompressPairs8Way",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .r12 .rax, .jmp "fn_bmi_gl",
    .label "fn_bmi_gdone",
    popR .rax, .jmp "fn_bmi_bar",
    .label "fn_bmi_small",
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "fn_bmi_bar",
    ld64 .rdi (mkAddr .rbp regCompInitPtr),
    ld64 .rsi (mkAddr .rsp 8), add64R .rsi .rbx,
    ld64 .rdx (mkAddr .rsp 8), ld64 .rax (mkAddr .rsp 0), add64R .rdx .rax,
    mov64R .rcx .r13, .call "fn_b2bCompressPairs8Way",
    .label "fn_bmi_bar",
    popR .rax, st64 (mkAddr .rsp 16) .rax, st64 (mkAddr .rsp 24) .r13,
    .call "fn_nextBarrier",
    ld64 .rax (mkAddr .rsp 32), add64I .rax 1, st64 (mkAddr .rsp 32) .rax,
    .jmp "fn_bmi_lv",
    .label "fn_bmi_done",
    ld64 .rax (mkAddr .rsp 16),
    add64I .rsp 48, popR .r13, popR .r12, popR .rbx, retI ]

-- 5.9 WHIR Reverse-Back-Cursor Pruned Merkle Opening Serializer (exact `MerkleTree.openPruned`)
-- Precondition: caller copied `qCount` query indices into `arFrontierA[0..qCount-1]`,
-- stored `qCount` in `rbp + regOpenQCount` and `payloadBytes` in `rbp + regOpenPayBytes`.
-- Args: rdi = outBufPtr, rsi = treeBasePtr, rdx = payloadsBasePtr, rcx = saltsBasePtr_or_0, r8 = logLeaves
-- Returns: rax = total opening byte length written to `outBufPtr`.
private def fnEmitWhirOpening : List AsmItem :=
  -- stack: [rsp+0]=outBufBase, [rsp+8]=outCursor, [rsp+16]=treeBase, [rsp+24]=payloadsBase,
  --        [rsp+32]=saltsBase, [rsp+40]=logLeaves, [rsp+48]=uniqCount, [rsp+56]=frontLen, [rsp+64]=sibCount
  [ .label "fn_emitWhirOpening",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 80,
    st64 (mkAddr .rsp 0) .rdi, st64 (mkAddr .rsp 8) .rdi,
    st64 (mkAddr .rsp 16) .rsi, st64 (mkAddr .rsp 24) .rdx,
    st64 (mkAddr .rsp 32) .rcx, st64 (mkAddr .rsp 40) .r8,
    -- 1. Insertion sort arFrontierA[0..qCount-1] ascending
    mov64I .rbx 1,
    .label "fn_ewo_si",
    ld64 .rax (mkAddr .rbp regOpenQCount), cmp64R .rbx .rax, .jcc ccAE "fn_ewo_dedup",
    ld64 .r12 (mkAddr .r14 arFrontierA (some .rbx) .eight),
    mov64R .r13 .rbx,
    .label "fn_ewo_sj",
    test64R .r13 .r13, .jcc ccE "fn_ewo_sput",
    mov64R .rcx .r13, sub64I .rcx 1,
    ld64 .rax (mkAddr .r14 arFrontierA (some .rcx) .eight),
    cmp64R .rax .r12, .jcc ccBE "fn_ewo_sput",
    st64 (mkAddr .r14 arFrontierA (some .r13) .eight) .rax,
    mov64R .r13 .rcx, .jmp "fn_ewo_sj",
    .label "fn_ewo_sput",
    st64 (mkAddr .r14 arFrontierA (some .r13) .eight) .r12,
    add64I .rbx 1, .jmp "fn_ewo_si",
    -- 2. Deduplicate arFrontierA in place -> uniqCount; save copy in arUniqIdx
    .label "fn_ewo_dedup",
    mov64I .r12 1, mov64I .rbx 1,
    .label "fn_ewo_dl",
    ld64 .rax (mkAddr .rbp regOpenQCount), cmp64R .rbx .rax, .jcc ccAE "fn_ewo_ddone",
    ld64 .rax (mkAddr .r14 arFrontierA (some .rbx) .eight),
    mov64R .rcx .r12, sub64I .rcx 1,
    ld64 .rdx (mkAddr .r14 arFrontierA (some .rcx) .eight),
    cmp64R .rax .rdx, .jcc ccE "fn_ewo_dn",
    st64 (mkAddr .r14 arFrontierA (some .r12) .eight) .rax,
    add64I .r12 1,
    .label "fn_ewo_dn",
    add64I .rbx 1, .jmp "fn_ewo_dl",
    .label "fn_ewo_ddone",
    st64 (mkAddr .rsp 48) .r12,     -- uniqCount
    st64 (mkAddr .rsp 56) .r12,     -- frontLen
    lea64 .rdi (mkAddr .r14 arUniqIdx), lea64 .rsi (mkAddr .r14 arFrontierA),
    mov64R .rdx .r12, shl64I .rdx 3, .call "fn_memcpy",
    -- 3. Collect all missing siblings bottom-up into arSibTmp[0..sibCount-1]
    xor32R .rax .rax, st64 (mkAddr .rsp 64) .rax, -- sibCount = 0
    xor32R .rbx .rbx,               -- layerOff = 0
    ld64 .rcx (mkAddr .rsp 40), mov64I .r12 1, shl64CL .r12, -- layerCnt = 2^logLeaves
    xor32R .r13 .r13,               -- lv = 0
    .label "fn_ewo_lv",
    ld64 .rax (mkAddr .rsp 40), cmp64R .r13 .rax, .jcc ccAE "fn_ewo_emitSibs",
    pushR .rbx, pushR .r12, pushR .r13, -- stack +24!
    xor32R .r8 .r8, xor32R .r9 .r9,
    .label "fn_ewo_wl",
    ld64 .rax (mkAddr .rsp 80),     -- frontLen (56 + 24)
    cmp64R .r8 .rax, .jcc ccAE "fn_ewo_wdone",
    ld64 .rcx (mkAddr .r14 arFrontierA (some .r8) .eight),
    mov64R .rdx .rcx, shr64I .rdx 1,
    st64 (mkAddr .r14 arFrontierB (some .r9) .eight) .rdx,
    add64I .r9 1,
    mov64R .rsi .r8, add64I .rsi 1, cmp64R .rsi .rax, .jcc ccAE "fn_ewo_csib",
    ld64 .rdi (mkAddr .r14 arFrontierA (some .rsi) .eight), shr64I .rdi 1,
    cmp64R .rdi .rdx, .jcc ccNE "fn_ewo_csib",
    add64I .r8 2, .jmp "fn_ewo_wl",
    .label "fn_ewo_csib",
    xor64I .rcx 1, shl64I .rcx 6,
    ld64 .rsi (mkAddr .rsp 40),     -- treeBase (16 + 24)
    ld64 .rax (mkAddr .rsp 16),     -- layerOff (saved rbx)
    add64R .rsi .rax, add64R .rsi .rcx,
    pushR .r8, pushR .r9,           -- stack +40!
    ld64 .rax (mkAddr .rsp 104),    -- sibCount (64 + 40)
    mov64R .rdi .rax, shl64I .rdi 6, lea64 .rdi (mkAddr .r14 arSibTmp (some .rdi) .one),
    mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rax (mkAddr .rsp 104), add64I .rax 1, st64 (mkAddr .rsp 104) .rax,
    popR .r9, popR .r8,
    add64I .r8 1, .jmp "fn_ewo_wl",
    .label "fn_ewo_wdone",
    st64 (mkAddr .rsp 80) .r9,
    lea64 .rdi (mkAddr .r14 arFrontierA), lea64 .rsi (mkAddr .r14 arFrontierB),
    mov64R .rdx .r9, shl64I .rdx 3, .call "fn_memcpy",
    popR .r13, popR .r12, popR .rbx,
    mov64R .rax .r12, shl64I .rax 6, add64R .rbx .rax,
    shr64I .r12 1, add64I .r13 1, .jmp "fn_ewo_lv",
    -- 4. Emit siblings in REVERSE order: sibs[M-1] .. sibs[0]
    .label "fn_ewo_emitSibs",
    ld64 .rbx (mkAddr .rsp 64),     -- i = sibCount
    .label "fn_ewo_esl",
    test64R .rbx .rbx, .jcc ccE "fn_ewo_emitLeaves",
    sub64I .rbx 1,
    mov64R .rsi .rbx, shl64I .rsi 6, lea64 .rsi (mkAddr .r14 arSibTmp (some .rsi) .one),
    ld64 .rdi (mkAddr .rsp 8), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rdi (mkAddr .rsp 8), add64I .rdi 64, st64 (mkAddr .rsp 8) .rdi,
    .jmp "fn_ewo_esl",
    -- 5. Emit unique leaves in DESCENDING order: payloadAt(idx) [|| salt(idx)]
    .label "fn_ewo_emitLeaves",
    ld64 .rbx (mkAddr .rsp 48),     -- k = uniqCount
    .label "fn_ewo_ell",
    test64R .rbx .rbx, .jcc ccE "fn_ewo_done",
    sub64I .rbx 1,
    ld64 .r12 (mkAddr .r14 arUniqIdx (some .rbx) .eight), -- leafIdx
    ld64 .rdx (mkAddr .rbp regOpenPayBytes),
    mov64R .rsi .r12, imul64R .rsi .rdx, ld64 .rax (mkAddr .rsp 24), add64R .rsi .rax,
    ld64 .rdi (mkAddr .rsp 8), .call "fn_memcpy",
    ld64 .rdi (mkAddr .rsp 8), ld64 .rdx (mkAddr .rbp regOpenPayBytes), add64R .rdi .rdx,
    st64 (mkAddr .rsp 8) .rdi,
    ld64 .rax (mkAddr .rsp 32), test64R .rax .rax, .jcc ccE "fn_ewo_ell",
    mov64R .rsi .r12, shl64I .rsi 6, add64R .rsi .rax,
    ld64 .rdi (mkAddr .rsp 8), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rdi (mkAddr .rsp 8), add64I .rdi 64, st64 (mkAddr .rsp 8) .rdi,
    .jmp "fn_ewo_ell",
    .label "fn_ewo_done",
    ld64 .rax (mkAddr .rsp 8), ld64 .rcx (mkAddr .rsp 0), sub64R .rax .rcx,
    add64I .rsp 80, popR .r13, popR .r12, popR .rbx, retI ]

-- 5.10 Odd-Characteristic Coset Leaf Fold (`k = 2`, 4 lanes in `arLaneVals`)
-- fn_foldCosetLeaf4(rdi = xLeaf, rsi = alpha0Ptr, rdx = alpha1Ptr, rcx = outValPtr) -> rax = foldedPtBase
private def fnFoldCosetLeaf4 : List AsmItem :=
  -- stack: [rsp+0]=xLeaf, [rsp+8]=alpha0Ptr, [rsp+16]=alpha1Ptr, [rsp+24]=outValPtr,
  --        [rsp+32]=xLeaf2, [rsp+40..80)=omAlpha, [rsp+80..120)=f0, [rsp+120..160)=f1,
  --        [rsp+160..240)=midVals[0..1]
  [ .label "fn_foldCosetLeaf4",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 248,
    st64 (mkAddr .rsp 0) .rdi, st64 (mkAddr .rsp 8) .rsi,
    st64 (mkAddr .rsp 16) .rdx, st64 (mkAddr .rsp 24) .rcx,
    -- Step 0 (alpha0): pair 0 at p0 = xLeaf, pair 1 at p1 = xLeaf * ω_2
    lea64 .rdi (mkAddr .rsp 40), ld64 .rsi (mkAddr .rsp 8), .call "fn_ext5OneMinus",
    xor32R .rbx .rbx,               -- i = 0, 1
    .label "fn_fcl_s0",
    cmp64I .rbx 2, .jcc ccAE "fn_fcl_s1",
    -- p = (i == 0) ? xLeaf : xLeaf * ω_2
    ld64 .r12 (mkAddr .rsp 0),
    test64R .rbx .rbx, .jcc ccE "fn_fcl_p0",
    mov64R .rdi .r12, ld64 .rsi (mkAddr .r15 (roGlConstsOff + 40)), .call "fn_glMul", mov64R .r12 .rax,
    .label "fn_fcl_p0",
    -- f0 = (v0 + v1) * invTwo
    imul64I .rsi .rbx 80, lea64 .rsi (mkAddr .r14 arLaneVals (some .rsi) .one),
    lea64 .rdx (mkAddr .rsi 40),
    lea64 .rdi (mkAddr .rsp 80), .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rsp 80), mov64R .rsi .rdi, ld64 .rdx (mkAddr .r15 (roGlConstsOff + 24)),
    .call "fn_ext5ScaleBase",
    -- f1 = (v0 - v1) * (invTwo * p^-1)
    imul64I .rsi .rbx 80, lea64 .rsi (mkAddr .r14 arLaneVals (some .rsi) .one),
    lea64 .rdx (mkAddr .rsi 40),
    lea64 .rdi (mkAddr .rsp 120), .call "fn_ext5Sub",
    mov64R .rdi .r12, .call "fn_glInv",
    mov64R .rdi .rax, ld64 .rsi (mkAddr .r15 (roGlConstsOff + 24)), .call "fn_glMul",
    lea64 .rdi (mkAddr .rsp 120), mov64R .rsi .rdi, mov64R .rdx .rax, .call "fn_ext5ScaleBase",
    -- midVals[i] = omAlpha * f0 + alpha0 * f1
    lea64 .rdi (mkAddr .rsp 80), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rsp 40), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .rsp 120), mov64R .rsi .rdi, ld64 .rdx (mkAddr .rsp 8), .call "fn_ext5Mul",
    imul64I .rdi .rbx 40, lea64 .rdi (mkAddr .rsp 160 (some .rdi) .one),
    lea64 .rsi (mkAddr .rsp 80), lea64 .rdx (mkAddr .rsp 120), .call "fn_ext5Add",
    add64I .rbx 1, .jmp "fn_fcl_s0",
    -- Step 1 (alpha1): pair (midVals[0], midVals[1]) at p = xLeaf^2; return foldedPt = xLeaf^4
    .label "fn_fcl_s1",
    ld64 .rdi (mkAddr .rsp 0), mov64R .rsi .rdi, .call "fn_glMul",
    st64 (mkAddr .rsp 32) .rax,     -- xLeaf^2
    lea64 .rdi (mkAddr .rsp 40), ld64 .rsi (mkAddr .rsp 16), .call "fn_ext5OneMinus",
    lea64 .rdi (mkAddr .rsp 80), lea64 .rsi (mkAddr .rsp 160), lea64 .rdx (mkAddr .rsp 200), .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rsp 80), mov64R .rsi .rdi, ld64 .rdx (mkAddr .r15 (roGlConstsOff + 24)), .call "fn_ext5ScaleBase",
    lea64 .rdi (mkAddr .rsp 120), lea64 .rsi (mkAddr .rsp 160), lea64 .rdx (mkAddr .rsp 200), .call "fn_ext5Sub",
    ld64 .rdi (mkAddr .rsp 32), .call "fn_glInv",
    mov64R .rdi .rax, ld64 .rsi (mkAddr .r15 (roGlConstsOff + 24)), .call "fn_glMul",
    lea64 .rdi (mkAddr .rsp 120), mov64R .rsi .rdi, mov64R .rdx .rax, .call "fn_ext5ScaleBase",
    lea64 .rdi (mkAddr .rsp 80), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rsp 40), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .rsp 120), mov64R .rsi .rdi, ld64 .rdx (mkAddr .rsp 16), .call "fn_ext5Mul",
    ld64 .rdi (mkAddr .rsp 24), lea64 .rsi (mkAddr .rsp 80), lea64 .rdx (mkAddr .rsp 120), .call "fn_ext5Add",
    ld64 .rdi (mkAddr .rsp 32), mov64R .rsi .rdi, .call "fn_glMul", -- xLeaf^4
    add64I .rsp 248, popR .r13, popR .r12, popR .rbx, retI ]

-- 5.11 Parallel Quadratic Sumcheck Round + Parallel LSB Fold (ALL nThreads! Bit-identical 1T == 2T == 4T!)
-- fn_sumcheckRoundPar(rdi = storeAlphaPtr_or_0)
-- Operates on `(arPolyF, arPolyW, arCurN, arClaim, arFrontCursor)`.
-- Each thread accumulates partial `(c0, h1, c2)` into `arScPartials[tid]`, barrier,
-- `tid == 0` reduces in strict `tid = 0..nThreads-1` order, emits `(c0, c2)`, observes, squeezes `α`,
-- updates `arClaim`, barrier, all threads fold `arPolyF` and `arPolyW` LSB-first, barrier, `tid == 0` swaps!
private def fnSumcheckRoundPar : List AsmItem :=
  -- stack: [rsp+0]=storeAlphaPtr, [rsp+8]=half, [rsp+16..56)=c0, [rsp+56..96)=h1, [rsp+96..136)=c2, [rsp+136..176)=c1
  [ .label "fn_sumcheckRoundPar",
    pushR .rbx, pushR .r12, pushR .r13,
    sub64I .rsp 184,
    st64 (mkAddr .rsp 0) .rdi,
    ld64 .rax (mkAddr .r14 arCurN), shr64I .rax 1, st64 (mkAddr .rsp 8) .rax, -- half = curN / 2
    -- Zero this thread's partial slot arScPartials + tid * 128 (120 B = c0 || h1 || c2)
    ld64 .rdi (mkAddr .rbp regTid), shl64I .rdi 7,
    lea64 .rdi (mkAddr .r14 arScPartials (some .rdi) .one),
    mov64I .rsi 120, .call "fn_memzero",
    -- Accumulate i = tid; i < half; i += nThreads
    ld64 .rbx (mkAddr .rbp regTid),
    .label "fn_scp_acc",
    ld64 .rax (mkAddr .rsp 8), cmp64R .rbx .rax, .jcc ccAE "fn_scp_b0",
    ld64 .r12 (mkAddr .rbp regTid), shl64I .r12 7,
    lea64 .r12 (mkAddr .r14 arScPartials (some .r12) .one), -- partialBase
    imul64I .r13 .rbx 80,           -- 2 * i * 40
    -- c0 += f[2i] * w[2i]
    lea64 .rdi (mkAddr .rbp regTmp0),
    lea64 .rsi (mkAddr .r14 arPolyF (some .r13) .one),
    lea64 .rdx (mkAddr .r14 arPolyW (some .r13) .one),
    .call "fn_ext5Mul",
    mov64R .rdi .r12, mov64R .rsi .r12, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    -- h1 += f[2i+1] * w[2i+1]
    lea64 .rdi (mkAddr .rbp regTmp0),
    lea64 .rsi (mkAddr .r14 (arPolyF + 40) (some .r13) .one),
    lea64 .rdx (mkAddr .r14 (arPolyW + 40) (some .r13) .one),
    .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r12 40), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    -- df = f[2i+1] - f[2i], dw = w[2i+1] - w[2i], c2 += df * dw
    lea64 .rdi (mkAddr .rbp regTmp0),
    lea64 .rsi (mkAddr .r14 (arPolyF + 40) (some .r13) .one),
    lea64 .rdx (mkAddr .r14 arPolyF (some .r13) .one),
    .call "fn_ext5Sub",
    lea64 .rdi (mkAddr .rbp regTmp1),
    lea64 .rsi (mkAddr .r14 (arPolyW + 40) (some .r13) .one),
    lea64 .rdx (mkAddr .r14 arPolyW (some .r13) .one),
    .call "fn_ext5Sub",
    lea64 .rdi (mkAddr .rbp regTmp0), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp1), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r12 80), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax, .jmp "fn_scp_acc",
    .label "fn_scp_b0",
    .call "fn_nextBarrier",
    -- tid == 0 reduces partials, emits (c0, c2), observes, squeezes alpha, advances claim!
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "fn_scp_b1",
    lea64 .rdi (mkAddr .rsp 16), mov64I .rsi 120, .call "fn_memzero",
    xor32R .rbx .rbx,
    .label "fn_scp_red",
    ld64 .rax (mkAddr .rbp regNThreads), cmp64R .rbx .rax, .jcc ccAE "fn_scp_chal",
    mov64R .r12 .rbx, shl64I .r12 7, lea64 .r12 (mkAddr .r14 arScPartials (some .r12) .one),
    lea64 .rdi (mkAddr .rsp 16), mov64R .rsi .rdi, mov64R .rdx .r12, .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rsp 56), mov64R .rsi .rdi, lea64 .rdx (mkAddr .r12 40), .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rsp 96), mov64R .rsi .rdi, lea64 .rdx (mkAddr .r12 80), .call "fn_ext5Add",
    add64I .rbx 1, .jmp "fn_scp_red",
    .label "fn_scp_chal",
    -- c1 = ((claim - c0) - c0) - c2
    lea64 .rdi (mkAddr .rsp 136), lea64 .rsi (mkAddr .r14 arClaim), lea64 .rdx (mkAddr .rsp 16), .call "fn_ext5Sub",
    lea64 .rdi (mkAddr .rsp 136), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rsp 16), .call "fn_ext5Sub",
    lea64 .rdi (mkAddr .rsp 136), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rsp 96), .call "fn_ext5Sub",
    -- Push (c0, c2) to front cursor and observe under .whirSumcheck
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .rsp 16), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rdi (mkAddr .r14 arFrontCursor), add64I .rdi 40,
    lea64 .rsi (mkAddr .rsp 96), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rsi (mkAddr .r14 arFrontCursor),
    mov64R .rax .rsi, add64I .rax 80, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirSumchkOff), mov64I .rdx 80, .call "fn_chalObserveTagged",
    -- Squeeze alpha -> arCurAlpha (and optional storeAlphaPtr)
    lea64 .rdi (mkAddr .r14 arCurAlpha), .call "fn_chalSampleExt5",
    ld64 .rdi (mkAddr .rsp 0), test64R .rdi .rdi, .jcc ccE "fn_scp_adv",
    lea64 .rsi (mkAddr .r14 arCurAlpha), mov64I .rdx 40, .call "fn_memcpy",
    .label "fn_scp_adv",
    -- claim := c0 + alpha * (c1 + alpha * c2)
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arCurAlpha), lea64 .rdx (mkAddr .rsp 96), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .rsp 136), mov64R .rdx .rdi, .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arCurAlpha), mov64R .rdx .rdi, .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), lea64 .rsi (mkAddr .rsp 16), lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    .label "fn_scp_b1",
    .call "fn_nextBarrier",
    -- Parallel LSB fold of f and w: i = tid; i < half; i += nThreads
    ld64 .rbx (mkAddr .rbp regTid),
    .label "fn_scp_fold",
    ld64 .rax (mkAddr .rsp 8), cmp64R .rbx .rax, .jcc ccAE "fn_scp_b2",
    imul64I .r12 .rbx 80,           -- 2*i*40
    imul64I .r13 .rbx 40,           -- i*40
    -- fNext[i] = f[2i] + alpha * (f[2i+1] - f[2i])
    lea64 .rdi (mkAddr .rbp regTmp0),
    lea64 .rsi (mkAddr .r14 (arPolyF + 40) (some .r12) .one),
    lea64 .rdx (mkAddr .r14 arPolyF (some .r12) .one), .call "fn_ext5Sub",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arCurAlpha), mov64R .rdx .rdi, .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arPolyFNext (some .r13) .one),
    lea64 .rsi (mkAddr .r14 arPolyF (some .r12) .one), lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    -- wNext[i] = w[2i] + alpha * (w[2i+1] - w[2i])
    lea64 .rdi (mkAddr .rbp regTmp0),
    lea64 .rsi (mkAddr .r14 (arPolyW + 40) (some .r12) .one),
    lea64 .rdx (mkAddr .r14 arPolyW (some .r12) .one), .call "fn_ext5Sub",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arCurAlpha), mov64R .rdx .rdi, .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arPolyWNext (some .r13) .one),
    lea64 .rsi (mkAddr .r14 arPolyW (some .r12) .one), lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax, .jmp "fn_scp_fold",
    .label "fn_scp_b2",
    .call "fn_nextBarrier",
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "fn_scp_b3",
    ld64 .rax (mkAddr .rsp 8), st64 (mkAddr .r14 arCurN) .rax,
    imul64I .rdx .rax 40,
    lea64 .rdi (mkAddr .r14 arPolyF), lea64 .rsi (mkAddr .r14 arPolyFNext), .call "fn_memcpy",
    ld64 .rax (mkAddr .rsp 8), imul64I .rdx .rax 40,
    lea64 .rdi (mkAddr .r14 arPolyW), lea64 .rsi (mkAddr .r14 arPolyWNext), .call "fn_memcpy",
    .label "fn_scp_b3",
    .call "fn_nextBarrier",
    add64I .rsp 184, popR .r13, popR .r12, popR .rbx, retI ]

-- 5.12 Top-Level Multi-Threaded `cx_worker(rdi=region, rsi=nThreads, rdx=tid, rcx=zkFlag, r8=zkSeedBytes)`
private def fnWorkerP1 : List AsmItem :=
  -- Local stack (88 B, 16 B aligned after 6 pushes + ret + sub 88):
  --   [rsp+0]  = scratch0
  --   [rsp+8]  = scratch1
  --   [rsp+16] = scratch2
  --   [rsp+24] = scratch3
  --   [rsp+32..72) = scratchFp5 (40 B)
  [ pushR .rbx, pushR .rbp, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    sub64I .rsp 88,
    mov64R .rbp .rdi,
    mov64I .r14 proverSharedArenaBase,
    mov64I .r15 rodataBase,
    st64 (mkAddr .rbp regNThreads) .rsi,
    st64 (mkAddr .rbp regTid) .rdx,
    st64 (mkAddr .rbp regSeedBytesArg) .r8,
    xor32R .rax .rax, test64R .rcx .rcx, .jcc ccE "wk_zk0", mov64I .rax 1,
    .label "wk_zk0",
    st64 (mkAddr .rbp regZkFlag) .rax,
    xor32R .r9 .r9, st64 (mkAddr .rbp regBarrierGen) .r9,

    -- ===== P1-1.A FAIL-CLOSED CHECK ON ALL THREADS BEFORE FIRST BARRIER! =====
    -- When zkFlag == 1: require zkSeedBytesArg >= 32 AND non-zero 32 B seed at [ctrlBase + proverSeedOff..+80)!
    test64R .rax .rax, .jcc ccE "wk_cfg_trans",
    cmp64I .r8 minWhirZkSeedBytes, .jcc ccB "wk_fail_closed",
    mov64I .r9 (ctrlBase + proverSeedOff),
    ld64 .r10 (mkAddr .r9 0), ld64 .r11 (mkAddr .r9 8), or64R .r10 .r11,
    ld64 .r11 (mkAddr .r9 16), or64R .r10 .r11,
    ld64 .r11 (mkAddr .r9 24), or64R .r10 .r11,
    test64R .r10 .r10, .jcc ccE "wk_fail_closed",

    -- ZK mode constants (pExt: m=9, N=512, C+5=7, logDom0=12, logLeaves0=10, pay0=224, logDom1=11, logLeaves1=9, fln=5)
    mov64I .rax 7,    st64 (mkAddr .rbp regNumR0Cols) .rax,
    mov64I .rax 512,  st64 (mkAddr .rbp regNR0) .rax,
    mov64I .rax 12,   st64 (mkAddr .rbp regLogDom0) .rax,
    mov64I .rax 4096, st64 (mkAddr .rbp regDomN0) .rax,
    mov64I .rax 10,   st64 (mkAddr .rbp regLogLeaves0) .rax,
    mov64I .rax 1024, st64 (mkAddr .rbp regNumLeaves0) .rax,
    mov64I .rax 224,  st64 (mkAddr .rbp regPayloadBytes0) .rax,
    mov64I .rax 11,   st64 (mkAddr .rbp regLogDom1) .rax,
    mov64I .rax 2048, st64 (mkAddr .rbp regDomN1) .rax,
    mov64I .rax 9,    st64 (mkAddr .rbp regLogLeaves1) .rax,
    mov64I .rax 512,  st64 (mkAddr .rbp regNumLeaves1) .rax,
    mov64I .rax 32,   st64 (mkAddr .rbp regResLen) .rax,
    mov64I .rax 5,    st64 (mkAddr .rbp regFln) .rax,
    lea64 .rax (mkAddr .r15 roB2WhirZkLeafOff), st64 (mkAddr .rbp regLeafInitPtr) .rax,
    lea64 .rax (mkAddr .r15 roB2WhirNodeOff),   st64 (mkAddr .rbp regCompInitPtr) .rax,
    .jmp "wk_p0",

    -- Transparent mode constants (m=8, N=256, C=2, logDom0=11, logLeaves0=9, pay0=64, logDom1=10, logLeaves1=8, fln=4)
    .label "wk_cfg_trans",
    mov64I .rax 2,    st64 (mkAddr .rbp regNumR0Cols) .rax,
    mov64I .rax 256,  st64 (mkAddr .rbp regNR0) .rax,
    mov64I .rax 11,   st64 (mkAddr .rbp regLogDom0) .rax,
    mov64I .rax 2048, st64 (mkAddr .rbp regDomN0) .rax,
    mov64I .rax 9,    st64 (mkAddr .rbp regLogLeaves0) .rax,
    mov64I .rax 512,  st64 (mkAddr .rbp regNumLeaves0) .rax,
    mov64I .rax 64,   st64 (mkAddr .rbp regPayloadBytes0) .rax,
    mov64I .rax 10,   st64 (mkAddr .rbp regLogDom1) .rax,
    mov64I .rax 1024, st64 (mkAddr .rbp regDomN1) .rax,
    mov64I .rax 8,    st64 (mkAddr .rbp regLogLeaves1) .rax,
    mov64I .rax 256,  st64 (mkAddr .rbp regNumLeaves1) .rax,
    mov64I .rax 16,   st64 (mkAddr .rbp regResLen) .rax,
    mov64I .rax 4,    st64 (mkAddr .rbp regFln) .rax,
    lea64 .rax (mkAddr .r15 roB2WhirLeafOff), st64 (mkAddr .rbp regLeafInitPtr) .rax,
    lea64 .rax (mkAddr .r15 roB2WhirNodeOff), st64 (mkAddr .rbp regCompInitPtr) .rax,

    -- ===== PHASE 0 (tid == 0): Prepare 32 B Master Seed + Salt H1 States (if ZK) =====
    .label "wk_p0",
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_b0",
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_b0",
    -- Copy 32 B masterSeed from [ctrlBase + proverSeedOff..+80) -> arMasterSeed32
    lea64 .rdi (mkAddr .r14 arMasterSeed32), mov64I .rsi (ctrlBase + proverSeedOff),
    mov64I .rdx 32, .call "fn_memcpy",
    -- Precompute arSeedMixH1 = compress(initState(64, 32, "", "ix/v7zk/seedmix\0"), pad128(masterSeed32), 128, 0, false)
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    lea64 .rdi (mkAddr .rbp regB2Blk), lea64 .rsi (mkAddr .r14 arMasterSeed32), mov64I .rdx 32, .call "fn_memcpy",
    lea64 .rdi (mkAddr .r15 roB2SeedMixInitOff), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 128, xor32R .rcx .rcx, lea64 .r8 (mkAddr .r14 arSeedMixH1), .call "fn_b2bCompress1",
    -- Derive Round-0 salt H1 (tag=3, idx=0)
    mov64I .rdi 3, xor32R .rsi .rsi, lea64 .rdx (mkAddr .rbp regSubSeed32), .call "fn_deriveSubSeed",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    lea64 .rdi (mkAddr .rbp regB2Blk), lea64 .rsi (mkAddr .rbp regSubSeed32), mov64I .rdx 32, .call "fn_memcpy",
    lea64 .rdi (mkAddr .r15 roB2SaltInitOff), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 128, xor32R .rcx .rcx, lea64 .r8 (mkAddr .r14 arSaltH1_0), .call "fn_b2bCompress1",
    -- Derive Round-1 salt H1 (tag=3, idx=1)
    mov64I .rdi 3, mov64I .rsi 1, lea64 .rdx (mkAddr .rbp regSubSeed32), .call "fn_deriveSubSeed",
    lea64 .rdi (mkAddr .rbp regB2Blk), mov64I .rsi 128, .call "fn_memzero",
    lea64 .rdi (mkAddr .rbp regB2Blk), lea64 .rsi (mkAddr .rbp regSubSeed32), mov64I .rdx 32, .call "fn_memcpy",
    lea64 .rdi (mkAddr .r15 roB2SaltInitOff), lea64 .rsi (mkAddr .rbp regB2Blk),
    mov64I .rdx 128, xor32R .rcx .rcx, lea64 .r8 (mkAddr .r14 arSaltH1_1), .call "fn_b2bCompress1",

    .label "wk_b0",
    .call "fn_nextBarrier",

    -- ===== PHASE 1 (ALL nThreads): Parallel MSB Blinding / ZOOK Masks + Round-0 Coset LDE (`goldilocks_butterfly_8way_zmm`) =====
    ld64 .rbx (mkAddr .rbp regTid), -- c = tid; c < numR0Cols; c += nThreads
    .label "wk_p1_col",
    ld64 .rax (mkAddr .rbp regNumR0Cols), cmp64R .rbx .rax, .jcc ccAE "wk_b1",
    mov64R .r12 .rbx, shl64I .r12 12, lea64 .r12 (mkAddr .r14 arExtCols (some .r12) .one), -- extColPtr (stride 0x1000)
    cmp64I .rbx whirNumCols, .jcc ccAE "wk_p1_mask",
    -- Witness column c ∈ {0, 1}: copy base 256 u64s from roBaseCols + c*2048
    mov64R .rdi .r12,
    mov64R .rsi .rbx, shl64I .rsi 11, lea64 .rsi (mkAddr .r15 roBaseColsOff (some .rsi) .one),
    mov64I .rdx 2048, .call "fn_memcpy",
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_p1_lde",
    -- MSB blinding upper half [256..511]: deriveSubSeed(1, c) -> csprngFillBase(256)
    mov64I .rdi 1, mov64R .rsi .rbx, lea64 .rdx (mkAddr .rbp regSubSeed32), .call "fn_deriveSubSeed",
    lea64 .rdi (mkAddr .rbp regSubSeed32), lea64 .rsi (mkAddr .r12 2048), mov64I .rdx 256,
    .call "fn_csprngFillBase",
    .jmp "wk_p1_lde",
    -- ZOOK mask column c ∈ {2..6}: deriveSubSeed(2, c - 2) -> csprngFillBase(512)
    .label "wk_p1_mask",
    mov64I .rdi 2, mov64R .rsi .rbx, sub64I .rsi 2,
    lea64 .rdx (mkAddr .rbp regSubSeed32), .call "fn_deriveSubSeed",
    lea64 .rdi (mkAddr .rbp regSubSeed32), mov64R .rsi .r12, mov64I .rdx 512,
    .call "fn_csprngFillBase",
    -- Coset shift by 7^i, zero-pad to domN0, bitRev -> DIT NTT (AVX-512) -> bitRev into arLde0[c]!
    .label "wk_p1_lde",
    mov64R .r13 .rbx, shl64I .r13 15, lea64 .r13 (mkAddr .r14 arLde0 (some .r13) .one), -- ldePtr (stride 0x8000)
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regDomN0), shl64I .rsi 3, .call "fn_memzero",
    xor32R .r8 .r8,                 -- i = 0 .. nR0 - 1
    .label "wk_p1_sc",
    ld64 .rax (mkAddr .rbp regNR0), cmp64R .r8 .rax, .jcc ccAE "wk_p1_ntt",
    pushR .r8,
    ld64 .rdi (mkAddr .r12 0 (some .r8) .eight),
    ld64 .rsi (mkAddr .r15 roShiftPowsOff (some .r8) .eight),
    .call "fn_glMul",
    popR .r8,
    st64 (mkAddr .r13 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "wk_p1_sc",
    .label "wk_p1_ntt",
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regLogDom0), .call "fn_bitRevPermute",
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regLogDom0), lea64 .rdx (mkAddr .r15 roFwdTwiddlesOff),
    .call "fn_nttDitCore",          -- executes `goldilocks_butterfly_8way_zmm` on stages 3..logDom0-1!
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regLogDom0), .call "fn_bitRevPermute",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax, .jmp "wk_p1_col",

    .label "wk_b1",
    .call "fn_nextBarrier" ]

private def fnWorkerP2 : List AsmItem :=
  [ -- ===== PHASE 2 (ALL nThreads): Parallel Round-0 Leaf Packing + 8-Way Salts + 8-Way Merkle Leaves =====
    ld64 .rbx (mkAddr .rbp regTid), -- g = tid; g < numLeaves0 / 8; g += nThreads
    ld64 .r12 (mkAddr .rbp regNumLeaves0), shr64I .r12 3,
    .label "wk_p2_grp",
    cmp64R .rbx .r12, .jcc ccAE "wk_b2",
    mov64R .r13 .rbx, shl64I .r13 3, -- startLeaf = 8 * g
    -- Pack 8 column-major leaves (each leaf: numR0Cols × 4 × 8 B) into arR0Payloads
    xor32R .rcx .rcx,               -- l = 0..7
    .label "wk_p2_pl",
    cmp64I .rcx 8, .jcc ccAE "wk_p2_salt",
    mov64R .rax .r13, add64R .rax .rcx, -- leafIdx = startLeaf + l
    ld64 .rdx (mkAddr .rbp regPayloadBytes0),
    mov64R .rdi .rax, imul64R .rdi .rdx, lea64 .rdi (mkAddr .r14 arR0Payloads (some .rdi) .one),
    shl64I .rax 5,                  -- baseRow * 8 = (leafIdx * 4) * 8 = leafIdx * 32
    xor32R .r8 .r8,                 -- col c = 0..numR0Cols-1
    .label "wk_p2_pc",
    ld64 .rdx (mkAddr .rbp regNumR0Cols), cmp64R .r8 .rdx, .jcc ccAE "wk_p2_pln",
    mov64R .rsi .r8, shl64I .rsi 15, add64R .rsi .rax,
    lea64 .rsi (mkAddr .r14 arLde0 (some .rsi) .one),
    ld64 .r9 (mkAddr .rsi 0),  st64 (mkAddr .rdi 0)  .r9,
    ld64 .r9 (mkAddr .rsi 8),  st64 (mkAddr .rdi 8)  .r9,
    ld64 .r9 (mkAddr .rsi 16), st64 (mkAddr .rdi 16) .r9,
    ld64 .r9 (mkAddr .rsi 24), st64 (mkAddr .rdi 24) .r9,
    add64I .rdi 32, add64I .r8 1, .jmp "wk_p2_pc",
    .label "wk_p2_pln",
    add64I .rcx 1, .jmp "wk_p2_pl",
    .label "wk_p2_salt",
    xor32R .rcx .rcx,               -- saltsPtr = 0 if transparent
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_p2_hash",
    mov64R .rcx .r13, shl64I .rcx 6, lea64 .rcx (mkAddr .r14 arR0Salts (some .rcx) .one),
    pushR .rcx,
    lea64 .rdi (mkAddr .r14 arSaltH1_0),
    ld64 .rsi (mkAddr .rbp regNumLeaves0),
    mov64R .rdx .r13,
    .call "fn_deriveLeafSalts8Way",
    popR .rcx,
    .label "wk_p2_hash",
    ld64 .rdi (mkAddr .rbp regLeafInitPtr),
    ld64 .rdx (mkAddr .rbp regPayloadBytes0),
    mov64R .rsi .r13, imul64R .rsi .rdx, lea64 .rsi (mkAddr .r14 arR0Payloads (some .rsi) .one),
    mov64R .r8 .r13, shl64I .r8 6, lea64 .r8 (mkAddr .r14 arTree0 (some .r8) .one),
    .call "fn_b2bHashFixedLen8Way",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax, .jmp "wk_p2_grp",

    .label "wk_b2",
    .call "fn_nextBarrier",

    -- ===== PHASE 3 (ALL nThreads): Parallel 8-Way Round-0 Merkle Internal Layers =====
    lea64 .rdi (mkAddr .r14 arTree0),
    ld64 .rsi (mkAddr .rbp regLogLeaves0),
    .call "fn_buildMerkleInternalPar", -- rax = root0Off
    st64 (mkAddr .rsp 0) .rax,

    -- ===== PHASE 4a (tid == 0): eqEvalTable(evalPoint), root0, ZOOK maskTarget/zookRho, batchGamma =====
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_b4a",
    -- Store root0
    lea64 .rdi (mkAddr .r14 arRoot0),
    ld64 .rsi (mkAddr .rsp 0), lea64 .rsi (mkAddr .r14 arTree0 (some .rsi) .one),
    mov64I .rdx 64, .call "fn_memcpy",
    -- Build eqEvalTable(whirEvalPoint) in arPolyW[0..255] (downward in-place loop!)
    lea64 .rdi (mkAddr .r14 arPolyW), mov64I .rsi 20480, .call "fn_memzero",
    mov64I .rax 1, st64 (mkAddr .r14 arPolyW) .rax, -- W[0] = 1
    xor32R .rbx .rbx,               -- idx = 0..7
    mov64I .r12 1,                  -- len = 1
    .label "wk_eq_dim",
    cmp64I .rbx whirLogNumRows, .jcc ccAE "wk_eq_done",
    imul64I .rsi .rbx 40, lea64 .rsi (mkAddr .r15 roEvalPointOff (some .rsi) .one),
    st64 (mkAddr .rsp 8) .rsi,      -- rPtr
    lea64 .rdi (mkAddr .rsp 32), .call "fn_ext5OneMinus", -- [rsp+32..72) = 1 - r
    mov64R .r13 .r12,               -- i = len down to 1 -> i-1
    .label "wk_eq_i",
    test64R .r13 .r13, .jcc ccE "wk_eq_dn",
    sub64I .r13 1,
    -- W[i + len] = W[i] * r
    mov64R .rax .r13, add64R .rax .r12, imul64I .rdi .rax 40,
    lea64 .rdi (mkAddr .r14 arPolyW (some .rdi) .one),
    imul64I .rsi .r13 40, lea64 .rsi (mkAddr .r14 arPolyW (some .rsi) .one),
    ld64 .rdx (mkAddr .rsp 8), .call "fn_ext5Mul",
    -- W[i] = W[i] * (1 - r)
    imul64I .rdi .r13 40, lea64 .rdi (mkAddr .r14 arPolyW (some .rdi) .one),
    mov64R .rsi .rdi, lea64 .rdx (mkAddr .rsp 32), .call "fn_ext5Mul",
    .jmp "wk_eq_i",
    .label "wk_eq_dn",
    shl64I .r12 1, add64I .rbx 1, .jmp "wk_eq_dim",
    .label "wk_eq_done",
    -- Init arOutFront with 4-byte Ix 0.6.0 header + root0 (64 B)
    lea64 .r12 (mkAddr .r14 arOutFront),
    mov32I .rax 0x060004F9,
    ld64 .rcx (mkAddr .rbp regZkFlag), test64R .rcx .rcx, .jcc ccE "wk_hdr_st",
    mov32I .rax 0x060005F9,
    .label "wk_hdr_st",
    st32 (mkAddr .r12 0) .rax, add64I .r12 4,
    mov64R .rdi .r12, lea64 .rsi (mkAddr .r14 arRoot0), mov64I .rdx 64, .call "fn_memcpy",
    add64I .r12 64, st64 (mkAddr .r14 arFrontCursor) .r12,
    -- Init V7Challenger from roChalInitTrans / roChalInitZk
    lea64 .rdi (mkAddr .r14 arChalState),
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccNE "wk_ch_zk",
    lea64 .rsi (mkAddr .r15 roChalInitTransOff), .jmp "wk_ch_cp",
    .label "wk_ch_zk",
    lea64 .rsi (mkAddr .r15 roChalInitZkOff),
    .label "wk_ch_cp",
    mov64I .rdx 64, .call "fn_memcpy",
    xor32R .rax .rax,
    st64 (mkAddr .r14 arChalRound) .rax, st64 (mkAddr .r14 arChalPendLen) .rax,
    st64 (mkAddr .r14 arChalSqzCtr) .rax,
    mov64I .rax 8, st64 (mkAddr .r14 arChalOutPos) .rax,
    lea64 .rdi (mkAddr .r14 arRoot0), mov64I .rsi 64, .call "fn_chalObserve",
    -- Branch on ZK vs Transparent for P0-1.1 strict ZOOK order!
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_p4_trans",
    -- Compute maskTarget = ∑_{i=0}^{255} maskCoeff(i) * W[i] (since W[256..511] = 0!)
    lea64 .rdi (mkAddr .r14 arMaskTarget), mov64I .rsi 40, .call "fn_memzero",
    xor32R .rbx .rbx,
    .label "wk_mt_loop",
    cmp64I .rbx 256, .jcc ccAE "wk_mt_emit",
    ld64 .rax (mkAddr .r14 (arExtCols + 2 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp0 + 0))  .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 3 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp0 + 8))  .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 4 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp0 + 16)) .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 5 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp0 + 24)) .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 6 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp0 + 32)) .rax,
    lea64 .rdi (mkAddr .rbp regTmp0), mov64R .rsi .rdi,
    imul64I .rdx .rbx 40, lea64 .rdx (mkAddr .r14 arPolyW (some .rdx) .one), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arMaskTarget), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    add64I .rbx 1, .jmp "wk_mt_loop",
    .label "wk_mt_emit",
    -- STRICT P0-1.1: emit & observe maskTarget under .whirSumcheck BEFORE squeezing zookRho & batchGamma!
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .r14 arMaskTarget), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arFrontCursor), add64I .rax 40, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirSumchkOff), lea64 .rsi (mkAddr .r14 arMaskTarget), mov64I .rdx 40,
    .call "fn_chalObserveTagged",
    lea64 .rdi (mkAddr .r14 arZookRho), .call "fn_chalSampleExt5",
    lea64 .rdi (mkAddr .r14 arBatchGamma), .call "fn_chalSampleExt5",
    -- claim = targets[0] + batchGamma * targets[1] + zookRho * maskTarget
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arBatchGamma),
    lea64 .rdx (mkAddr .r15 (roTargetsOff + 40)), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), lea64 .rsi (mkAddr .r15 roTargetsOff),
    lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arZookRho),
    lea64 .rdx (mkAddr .r14 arMaskTarget), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    .jmp "wk_b4a",
    .label "wk_p4_trans",
    lea64 .rdi (mkAddr .r14 arBatchGamma), .call "fn_chalSampleExt5",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arBatchGamma),
    lea64 .rdx (mkAddr .r15 (roTargetsOff + 40)), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), lea64 .rsi (mkAddr .r15 roTargetsOff),
    lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",

    .label "wk_b4a",
    .call "fn_nextBarrier",

    -- ===== PHASE 4b (ALL nThreads): Parallel Virtual Polynomial `arPolyF[0..nR0-1]` =====
    ld64 .rbx (mkAddr .rbp regTid),
    .label "wk_p4b_loop",
    ld64 .rax (mkAddr .rbp regNR0), cmp64R .rbx .rax, .jcc ccAE "wk_b4b",
    -- acc = extCols[1][i] * batchGamma + embed(extCols[0][i])
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arBatchGamma),
    ld64 .rdx (mkAddr .r14 (arExtCols + 0x1000) (some .rbx) .eight), .call "fn_ext5ScaleBase",
    ld64 .rdi (mkAddr .rbp regTmp0),
    ld64 .rsi (mkAddr .r14 arExtCols (some .rbx) .eight), .call "fn_glAdd",
    st64 (mkAddr .rbp regTmp0) .rax,
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_p4b_st",
    ld64 .rax (mkAddr .r14 (arExtCols + 2 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp1 + 0))  .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 3 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp1 + 8))  .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 4 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp1 + 16)) .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 5 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp1 + 24)) .rax,
    ld64 .rax (mkAddr .r14 (arExtCols + 6 * 0x1000) (some .rbx) .eight), st64 (mkAddr .rbp (regTmp1 + 32)) .rax,
    lea64 .rdi (mkAddr .rbp regTmp1), lea64 .rsi (mkAddr .r14 arZookRho), mov64R .rdx .rdi, .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .rbp regTmp0), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp1), .call "fn_ext5Add",
    .label "wk_p4b_st",
    imul64I .rdi .rbx 40, lea64 .rdi (mkAddr .r14 arPolyF (some .rdi) .one),
    lea64 .rsi (mkAddr .rbp regTmp0), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax, .jmp "wk_p4b_loop",

    .label "wk_b4b",
    .call "fn_nextBarrier",

    -- ===== PHASE 4c (tid == 0): Round-0 OOD Samples + Glue into (arPolyW, arClaim) =====
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_b4c",
    ld64 .rax (mkAddr .rbp regNR0), st64 (mkAddr .r14 arCurN) .rax,
    -- Batch-squeeze both OOD0 points first!
    lea64 .rdi (mkAddr .r14 arOod0Pts), .call "fn_chalSampleExt5",
    lea64 .rdi (mkAddr .r14 (arOod0Pts + 40)), .call "fn_chalSampleExt5",
    -- Evaluate, emit, and observe both OOD0 values
    lea64 .rdi (mkAddr .r14 arOod0Vals), lea64 .rsi (mkAddr .r14 arPolyF),
    ld64 .rdx (mkAddr .rbp regNR0), lea64 .rcx (mkAddr .r14 arOod0Pts), .call "fn_hornerExt5",
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .r14 arOod0Vals), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arFrontCursor), add64I .rax 40, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirOodOff), lea64 .rsi (mkAddr .r14 arOod0Vals), mov64I .rdx 40, .call "fn_chalObserveTagged",
    lea64 .rdi (mkAddr .r14 (arOod0Vals + 40)), lea64 .rsi (mkAddr .r14 arPolyF),
    ld64 .rdx (mkAddr .rbp regNR0), lea64 .rcx (mkAddr .r14 (arOod0Pts + 40)), .call "fn_hornerExt5",
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .r14 (arOod0Vals + 40)), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arFrontCursor), add64I .rax 40, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirOodOff), lea64 .rsi (mkAddr .r14 (arOod0Vals + 40)), mov64I .rdx 40, .call "fn_chalObserveTagged",
    -- Squeeze combRand, glue OOD0 claims with combRand^1 and combRand^2
    lea64 .rdi (mkAddr .r14 arCombRand), .call "fn_chalSampleExt5",
    lea64 .rdi (mkAddr .r14 arPolyW), ld64 .rsi (mkAddr .rbp regNR0),
    lea64 .rdx (mkAddr .r14 arCombRand), lea64 .rcx (mkAddr .r14 arOod0Pts), .call "fn_addPowWeightTable",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arCombRand), lea64 .rdx (mkAddr .r14 arOod0Vals), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    -- combRand^2 -> rsp+32
    lea64 .rdi (mkAddr .rsp 32), lea64 .rsi (mkAddr .r14 arCombRand), mov64R .rdx .rsi, .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arPolyW), ld64 .rsi (mkAddr .rbp regNR0),
    lea64 .rdx (mkAddr .rsp 32), lea64 .rcx (mkAddr .r14 (arOod0Pts + 40)), .call "fn_addPowWeightTable",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .rsp 32), lea64 .rdx (mkAddr .r14 (arOod0Vals + 40)), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",

    .label "wk_b4c",
    .call "fn_nextBarrier" ]

private def fnWorkerP3 : List AsmItem :=
  [ -- ===== PHASE 5 (Round 0): 2 Parallel Sumcheck Rounds + Parallel Round-1 Ext5 Coset LDE & Merkle =====
    lea64 .rdi (mkAddr .r14 arRoundAlphas), .call "fn_sumcheckRoundPar",
    lea64 .rdi (mkAddr .r14 (arRoundAlphas + 40)), .call "fn_sumcheckRoundPar",

    -- Parallel 5-coordinate Ext5 Coset LDE of `arPolyF[0..curN-1]` (`goldilocks_butterfly_8way_zmm`!)
    ld64 .rbx (mkAddr .rbp regTid), -- coord = tid; coord < 5; coord += nThreads
    .label "wk_r1_coord",
    cmp64I .rbx 5, .jcc ccAE "wk_r1_b0",
    mov64R .r13 .rbx, shl64I .r13 14, lea64 .r13 (mkAddr .r14 arLde1Coords (some .r13) .one), -- stride 0x4000
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regDomN1), shl64I .rsi 3, .call "fn_memzero",
    xor32R .r12 .r12,
    .label "wk_r1_sc",
    ld64 .rax (mkAddr .r14 arCurN), cmp64R .r12 .rax, .jcc ccAE "wk_r1_ntt",
    imul64I .rax .r12 40, lea64 .rax (mkAddr .r14 arPolyF (some .rax) .one),
    ld64 .rdi (mkAddr .rax 0 (some .rbx) .eight),
    ld64 .rsi (mkAddr .r15 roShiftPowsOff (some .r12) .eight),
    .call "fn_glMul",
    st64 (mkAddr .r13 0 (some .r12) .eight) .rax,
    add64I .r12 1, .jmp "wk_r1_sc",
    .label "wk_r1_ntt",
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regLogDom1), .call "fn_bitRevPermute",
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regLogDom1), lea64 .rdx (mkAddr .r15 roFwdTwiddlesOff),
    .call "fn_nttDitCore",          -- executes `goldilocks_butterfly_8way_zmm`!
    mov64R .rdi .r13, ld64 .rsi (mkAddr .rbp regLogDom1), .call "fn_bitRevPermute",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax, .jmp "wk_r1_coord",

    .label "wk_r1_b0",
    .call "fn_nextBarrier",

    -- Parallel Round-1 Leaf Packing (4 × Fp5 = 160 B per leaf) + 8-Way Salts + 8-Way Merkle Leaves
    ld64 .rbx (mkAddr .rbp regTid),
    ld64 .r12 (mkAddr .rbp regNumLeaves1), shr64I .r12 3,
    .label "wk_r1_grp",
    cmp64R .rbx .r12, .jcc ccAE "wk_r1_b1",
    mov64R .r13 .rbx, shl64I .r13 3, -- startLeaf = 8 * g
    xor32R .rcx .rcx,               -- l = 0..7
    .label "wk_r1_pl",
    cmp64I .rcx 8, .jcc ccAE "wk_r1_salt",
    mov64R .rax .r13, add64R .rax .rcx, -- leafIdx
    imul64I .rdi .rax 160, lea64 .rdi (mkAddr .r14 arR1Payloads (some .rdi) .one),
    shl64I .rax 2,                  -- baseRow = leafIdx * 4
    xor32R .r8 .r8,                 -- u = 0..3
    .label "wk_r1_pu",
    cmp64I .r8 4, .jcc ccAE "wk_r1_pln",
    mov64R .rdx .rax, add64R .rdx .r8, -- row = baseRow + u
    ld64 .r9 (mkAddr .r14 (arLde1Coords + 0 * 0x4000) (some .rdx) .eight), st64 (mkAddr .rdi 0)  .r9,
    ld64 .r9 (mkAddr .r14 (arLde1Coords + 1 * 0x4000) (some .rdx) .eight), st64 (mkAddr .rdi 8)  .r9,
    ld64 .r9 (mkAddr .r14 (arLde1Coords + 2 * 0x4000) (some .rdx) .eight), st64 (mkAddr .rdi 16) .r9,
    ld64 .r9 (mkAddr .r14 (arLde1Coords + 3 * 0x4000) (some .rdx) .eight), st64 (mkAddr .rdi 24) .r9,
    ld64 .r9 (mkAddr .r14 (arLde1Coords + 4 * 0x4000) (some .rdx) .eight), st64 (mkAddr .rdi 32) .r9,
    add64I .rdi 40, add64I .r8 1, .jmp "wk_r1_pu",
    .label "wk_r1_pln",
    add64I .rcx 1, .jmp "wk_r1_pl",
    .label "wk_r1_salt",
    xor32R .rcx .rcx,
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_r1_hash",
    mov64R .rcx .r13, shl64I .rcx 6, lea64 .rcx (mkAddr .r14 arR1Salts (some .rcx) .one),
    pushR .rcx,
    lea64 .rdi (mkAddr .r14 arSaltH1_1), ld64 .rsi (mkAddr .rbp regNumLeaves1), mov64R .rdx .r13,
    .call "fn_deriveLeafSalts8Way",
    popR .rcx,
    .label "wk_r1_hash",
    ld64 .rdi (mkAddr .rbp regLeafInitPtr),
    imul64I .rsi .r13 160, lea64 .rsi (mkAddr .r14 arR1Payloads (some .rsi) .one),
    mov64I .rdx 160,
    mov64R .r8 .r13, shl64I .r8 6, lea64 .r8 (mkAddr .r14 arTree1 (some .r8) .one),
    .call "fn_b2bHashFixedLen8Way",
    ld64 .rax (mkAddr .rbp regNThreads), add64R .rbx .rax, .jmp "wk_r1_grp",

    .label "wk_r1_b1",
    .call "fn_nextBarrier",

    -- Parallel 8-Way Round-1 Merkle Internal Tree
    lea64 .rdi (mkAddr .r14 arTree1), ld64 .rsi (mkAddr .rbp regLogLeaves1),
    .call "fn_buildMerkleInternalPar",
    st64 (mkAddr .rsp 8) .rax,      -- root1Off

    -- ===== PHASE 5b (tid == 0): root1, OOD1, PoW0 (8-way AVX-512), Queries0, Open0, Fold0, Shift Glue =====
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_r1_b2",
    lea64 .rdi (mkAddr .r14 arRoot1),
    ld64 .rsi (mkAddr .rsp 8), lea64 .rsi (mkAddr .r14 arTree1 (some .rsi) .one),
    mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .r14 arRoot1), mov64I .rdx 64, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arFrontCursor), add64I .rax 64, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r14 arRoot1), mov64I .rsi 64, .call "fn_chalObserve",
    -- Batch-squeeze OOD1 points, evaluate on arPolyF[0..curN-1], emit & observe
    lea64 .rdi (mkAddr .r14 arOod1Pts), .call "fn_chalSampleExt5",
    lea64 .rdi (mkAddr .r14 (arOod1Pts + 40)), .call "fn_chalSampleExt5",
    lea64 .rdi (mkAddr .r14 arOod1Vals), lea64 .rsi (mkAddr .r14 arPolyF),
    ld64 .rdx (mkAddr .r14 arCurN), lea64 .rcx (mkAddr .r14 arOod1Pts), .call "fn_hornerExt5",
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .r14 arOod1Vals), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arFrontCursor), add64I .rax 40, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirOodOff), lea64 .rsi (mkAddr .r14 arOod1Vals), mov64I .rdx 40, .call "fn_chalObserveTagged",
    lea64 .rdi (mkAddr .r14 (arOod1Vals + 40)), lea64 .rsi (mkAddr .r14 arPolyF),
    ld64 .rdx (mkAddr .r14 arCurN), lea64 .rcx (mkAddr .r14 (arOod1Pts + 40)), .call "fn_hornerExt5",
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .r14 (arOod1Vals + 40)), mov64I .rdx 40, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arFrontCursor), add64I .rax 40, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirOodOff), lea64 .rsi (mkAddr .r14 (arOod1Vals + 40)), mov64I .rdx 40, .call "fn_chalObserveTagged",
    -- Round-0 PoW grinding (4 bits, 8-way AVX-512)
    mov64I .rdi whirQueryPowBits, .call "fn_whirGrindPow8Way",
    ld64 .rdi (mkAddr .r14 arFrontCursor), st64 (mkAddr .rdi 0) .rax,
    add64I .rdi 8, st64 (mkAddr .r14 arFrontCursor) .rdi,
    -- Sample 6 Round-0 queries
    xor32R .rbx .rbx,
    .label "wk_q0_loop",
    cmp64I .rbx whirQueries0, .jcc ccAE "wk_open0",
    .call "fn_chalSampleU64",
    ld64 .rcx (mkAddr .rbp regLogLeaves0), mov64I .rdx 1, shl64CL .rdx, sub64I .rdx 1,
    and64R .rax .rdx,
    st64 (mkAddr .r14 arQueries0 (some .rbx) .eight) .rax,
    st64 (mkAddr .r14 arFrontierA (some .rbx) .eight) .rax,
    add64I .rbx 1, .jmp "wk_q0_loop",
    -- Emit Round-0 pruned opening into arOpenBuf0!
    .label "wk_open0",
    mov64I .rax whirQueries0, st64 (mkAddr .rbp regOpenQCount) .rax,
    ld64 .rax (mkAddr .rbp regPayloadBytes0), st64 (mkAddr .rbp regOpenPayBytes) .rax,
    lea64 .rdi (mkAddr .r14 arOpenBuf0),
    lea64 .rsi (mkAddr .r14 arTree0),
    lea64 .rdx (mkAddr .r14 arR0Payloads),
    xor32R .rcx .rcx,
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_open0_c",
    lea64 .rcx (mkAddr .r14 arR0Salts),
    .label "wk_open0_c",
    ld64 .r8 (mkAddr .rbp regLogLeaves0),
    .call "fn_emitWhirOpening",
    st64 (mkAddr .r14 arOpen0Len) .rax,
    -- Fold all 6 Round-0 queried coset leaves -> arFoldedPts[0..5], arFoldedVals[0..5]
    xor32R .rbx .rbx,               -- i = 0..5
    .label "wk_f0_loop",
    cmp64I .rbx whirQueries0, .jcc ccAE "wk_shift_glue",
    ld64 .r12 (mkAddr .r14 arQueries0 (some .rbx) .eight), -- q
    -- Build 4 combined Ext5 lanes in arLaneVals[0..3] for leaf q
    mov64R .r13 .r12, shl64I .r13 2, -- baseRow = 4 * q
    xor32R .r8 .r8,                 -- u = 0..3
    .label "wk_f0_u",
    cmp64I .r8 4, .jcc ccAE "wk_f0_fold",
    pushR .r8,
    mov64R .rax .r13, add64R .rax .r8, -- row = baseRow + u
    st64 (mkAddr .rsp 24) .rax,     -- save row (offset 16 + 8!)
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .r14 arBatchGamma),
    ld64 .rdx (mkAddr .r14 (arLde0 + 0x8000) (some .rax) .eight), .call "fn_ext5ScaleBase",
    ld64 .rax (mkAddr .rsp 24),
    ld64 .rdi (mkAddr .rbp regTmp0),
    ld64 .rsi (mkAddr .r14 arLde0 (some .rax) .eight), .call "fn_glAdd",
    st64 (mkAddr .rbp regTmp0) .rax,
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_f0_ust",
    ld64 .rcx (mkAddr .rsp 24),
    ld64 .rax (mkAddr .r14 (arLde0 + 2 * 0x8000) (some .rcx) .eight), st64 (mkAddr .rbp (regTmp1 + 0))  .rax,
    ld64 .rax (mkAddr .r14 (arLde0 + 3 * 0x8000) (some .rcx) .eight), st64 (mkAddr .rbp (regTmp1 + 8))  .rax,
    ld64 .rax (mkAddr .r14 (arLde0 + 4 * 0x8000) (some .rcx) .eight), st64 (mkAddr .rbp (regTmp1 + 16)) .rax,
    ld64 .rax (mkAddr .r14 (arLde0 + 5 * 0x8000) (some .rcx) .eight), st64 (mkAddr .rbp (regTmp1 + 24)) .rax,
    ld64 .rax (mkAddr .r14 (arLde0 + 6 * 0x8000) (some .rcx) .eight), st64 (mkAddr .rbp (regTmp1 + 32)) .rax,
    lea64 .rdi (mkAddr .rbp regTmp1), lea64 .rsi (mkAddr .r14 arZookRho), mov64R .rdx .rdi, .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .rbp regTmp0), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp1), .call "fn_ext5Add",
    .label "wk_f0_ust",
    popR .r8,
    imul64I .rdi .r8 40, lea64 .rdi (mkAddr .r14 arLaneVals (some .rdi) .one),
    lea64 .rsi (mkAddr .rbp regTmp0), mov64I .rdx 40, .call "fn_memcpy",
    add64I .r8 1, .jmp "wk_f0_u",
    .label "wk_f0_fold",
    -- xLeaf = 7 * ω_{logDom0}^{bitRev(q, logLeaves0)}
    mov64R .rdi .r12, ld64 .rsi (mkAddr .rbp regLogLeaves0), .call "fn_bitRev",
    mov64R .rsi .rax,
    ld64 .rdi (mkAddr .r15 (roGlConstsOff + 56)), -- ω_11 (transparent)
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_f0_pow",
    ld64 .rdi (mkAddr .r15 (roGlConstsOff + 64)), -- ω_12 (ZK)
    .label "wk_f0_pow",
    .call "fn_glPow",
    mov64R .rdi .rax, mov64I .rsi whirCosetShift.toNat, .call "fn_glMul", -- xLeaf
    mov64R .rdi .rax,
    lea64 .rsi (mkAddr .r14 arRoundAlphas),
    lea64 .rdx (mkAddr .r14 (arRoundAlphas + 40)),
    imul64I .rcx .rbx 40, lea64 .rcx (mkAddr .r14 arFoldedVals (some .rcx) .one),
    .call "fn_foldCosetLeaf4",      -- rax = foldedPtBase
    pushR .rax,
    imul64I .rdi .rbx 40, lea64 .rdi (mkAddr .r14 arFoldedPts (some .rdi) .one),
    mov64I .rsi 40, .call "fn_memzero",
    popR .rax,
    imul64I .rdi .rbx 40, st64 (mkAddr .r14 arFoldedPts (some .rdi) .one) .rax,
    add64I .rbx 1, .jmp "wk_f0_loop",
    -- Sample shiftRand & glue OOD1[0..1] + folded0[0..5] into (arPolyW, arClaim)
    .label "wk_shift_glue",
    lea64 .rdi (mkAddr .r14 arShiftRand), .call "fn_chalSampleExt5",
    -- [rsp+32..72) = curPow = shiftRand^1
    lea64 .rdi (mkAddr .rsp 32), lea64 .rsi (mkAddr .r14 arShiftRand), mov64I .rdx 40, .call "fn_memcpy",
    -- Glue OOD1[0], OOD1[1]
    xor32R .rbx .rbx,
    .label "wk_sg_ood",
    cmp64I .rbx 2, .jcc ccAE "wk_sg_q",
    lea64 .rdi (mkAddr .r14 arPolyW), ld64 .rsi (mkAddr .r14 arCurN),
    lea64 .rdx (mkAddr .rsp 32),
    imul64I .rcx .rbx 40, lea64 .rcx (mkAddr .r14 arOod1Pts (some .rcx) .one),
    .call "fn_addPowWeightTable",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .rsp 32),
    imul64I .rdx .rbx 40, lea64 .rdx (mkAddr .r14 arOod1Vals (some .rdx) .one), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rsp 32), mov64R .rsi .rdi, lea64 .rdx (mkAddr .r14 arShiftRand), .call "fn_ext5Mul",
    add64I .rbx 1, .jmp "wk_sg_ood",
    .label "wk_sg_q",
    xor32R .rbx .rbx,
    .label "wk_sg_ql",
    cmp64I .rbx whirQueries0, .jcc ccAE "wk_r1_b2",
    lea64 .rdi (mkAddr .r14 arPolyW), ld64 .rsi (mkAddr .r14 arCurN),
    lea64 .rdx (mkAddr .rsp 32),
    imul64I .rcx .rbx 40, lea64 .rcx (mkAddr .r14 arFoldedPts (some .rcx) .one),
    .call "fn_addPowWeightTable",
    lea64 .rdi (mkAddr .rbp regTmp0), lea64 .rsi (mkAddr .rsp 32),
    imul64I .rdx .rbx 40, lea64 .rdx (mkAddr .r14 arFoldedVals (some .rdx) .one), .call "fn_ext5Mul",
    lea64 .rdi (mkAddr .r14 arClaim), mov64R .rsi .rdi, lea64 .rdx (mkAddr .rbp regTmp0), .call "fn_ext5Add",
    lea64 .rdi (mkAddr .rsp 32), mov64R .rsi .rdi, lea64 .rdx (mkAddr .r14 arShiftRand), .call "fn_ext5Mul",
    add64I .rbx 1, .jmp "wk_sg_ql",

    .label "wk_r1_b2",
    .call "fn_nextBarrier" ]

private def fnWorkerP4 : List AsmItem :=
  [ -- ===== PHASE 6 (Round 1 Final + Terminal Sumcheck + Two-Cursor Assembly + Key Zeroize) =====
    xor32R .rdi .rdi, .call "fn_sumcheckRoundPar",
    xor32R .rdi .rdi, .call "fn_sumcheckRoundPar",

    -- tid == 0 emits residual poly, PoW1, queries1, open1, then ALL threads run terminal `fln` sumcheck!
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_p6_b0",
    ld64 .rbx (mkAddr .rbp regResLen), imul64I .rbx .rbx 40, -- resBytesLen (640 or 1280)
    ld64 .rdi (mkAddr .r14 arFrontCursor), lea64 .rsi (mkAddr .r14 arPolyF), mov64R .rdx .rbx, .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arFrontCursor), add64R .rax .rbx, st64 (mkAddr .r14 arFrontCursor) .rax,
    lea64 .rdi (mkAddr .r15 roB2WhirSumchkOff), lea64 .rsi (mkAddr .r14 arPolyF), mov64R .rdx .rbx,
    .call "fn_chalObserveTagged",
    -- Round-1 PoW grinding (4 bits, 8-way AVX-512)
    mov64I .rdi whirQueryPowBits, .call "fn_whirGrindPow8Way",
    ld64 .rdi (mkAddr .r14 arFrontCursor), st64 (mkAddr .rdi 0) .rax,
    add64I .rdi 8, st64 (mkAddr .r14 arFrontCursor) .rdi,
    -- Sample 4 Round-1 queries
    xor32R .rbx .rbx,
    .label "wk_q1_loop",
    cmp64I .rbx whirQueries1, .jcc ccAE "wk_open1",
    .call "fn_chalSampleU64",
    ld64 .rcx (mkAddr .rbp regLogLeaves1), mov64I .rdx 1, shl64CL .rdx, sub64I .rdx 1,
    and64R .rax .rdx,
    st64 (mkAddr .r14 arQueries1 (some .rbx) .eight) .rax,
    st64 (mkAddr .r14 arFrontierA (some .rbx) .eight) .rax,
    add64I .rbx 1, .jmp "wk_q1_loop",
    -- Emit Round-1 pruned opening into arOpenBuf1!
    .label "wk_open1",
    mov64I .rax whirQueries1, st64 (mkAddr .rbp regOpenQCount) .rax,
    mov64I .rax 160, st64 (mkAddr .rbp regOpenPayBytes) .rax,
    lea64 .rdi (mkAddr .r14 arOpenBuf1),
    lea64 .rsi (mkAddr .r14 arTree1),
    lea64 .rdx (mkAddr .r14 arR1Payloads),
    xor32R .rcx .rcx,
    ld64 .rax (mkAddr .rbp regZkFlag), test64R .rax .rax, .jcc ccE "wk_open1_c",
    lea64 .rcx (mkAddr .r14 arR1Salts),
    .label "wk_open1_c",
    ld64 .r8 (mkAddr .rbp regLogLeaves1),
    .call "fn_emitWhirOpening",
    st64 (mkAddr .r14 arOpen1Len) .rax,

    .label "wk_p6_b0",
    .call "fn_nextBarrier",

    -- Terminal `fln` sumcheck rounds (4 transparent, 5 ZK) across all threads (barrier-synchronized!)
    xor32R .rbx .rbx,
    .label "wk_term_sc",
    ld64 .rax (mkAddr .rbp regFln), cmp64R .rbx .rax, .jcc ccAE "wk_fin",
    xor32R .rdi .rdi, .call "fn_sumcheckRoundPar",
    add64I .rbx 1, .jmp "wk_term_sc",

    -- Finalize proof on tid == 0: append openBuf1 then openBuf0, wipe seed/key material, publish stdout slice!
    .label "wk_fin",
    ld64 .rax (mkAddr .rbp regTid), test64R .rax .rax, .jcc ccNE "wk_exit_ok",
    ld64 .r12 (mkAddr .r14 arFrontCursor),
    -- Append arOpenBuf1 (Round 1 opening first)
    mov64R .rdi .r12, lea64 .rsi (mkAddr .r14 arOpenBuf1), ld64 .rdx (mkAddr .r14 arOpen1Len), .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arOpen1Len), add64R .r12 .rax,
    -- Append arOpenBuf0 (Round 0 opening last — read first by back cursor!)
    mov64R .rdi .r12, lea64 .rsi (mkAddr .r14 arOpenBuf0), ld64 .rdx (mkAddr .r14 arOpen0Len), .call "fn_memcpy",
    ld64 .rax (mkAddr .r14 arOpen0Len), add64R .r12 .rax,
    -- Zeroize all sensitive ZK seed & keyed BLAKE2b state slots in shared arena [arMasterSeed32..+256)
    lea64 .rdi (mkAddr .r14 arMasterSeed32), mov64I .rsi 256, .call "fn_memzero",
    -- Publish (r14 + arOutFront, totalBytes) to ProverShell OutputMode.rawBytesSlice slots!
    lea64 .rcx (mkAddr .r14 arOutFront),
    sub64R .r12 .rcx,
    mov64I .rax ctrlBase,
    st64 (mkAddr .rax proverOutPtrOff) .rcx,
    st64 (mkAddr .rax proverOutLenOff) .r12,

    -- Clean SysV ABI epilogue: wipe per-thread CSPRNG scratch + return rax = 0, rdx = 1
    .label "wk_exit_ok",
    lea64 .rdi (mkAddr .rbp regCsprngH1), mov64I .rsi 192, .call "fn_memzero",
    add64I .rsp 88,
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbp, popR .rbx,
    xor32R .rax .rax,
    mov32I .rdx 1,
    retI,

    -- Fail-closed epilogue (P1-1.A short/zero zkSeed): return status 4 (ProverShell exit 68, 0 bytes stdout!)
    .label "wk_fail_closed",
    add64I .rsp 88,
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbp, popR .rbx,
    mov32I .rax 4,
    mov32I .rdx 1,
    retI ]

private def whirProgramPrefix : List AsmItem :=
  [ .label "cx_init",
    xor32R .rax .rax,
    retI,
    .label "blake2b512_compress_8way_zmm",
    .raw blake2b512_compress_8way_zmm.emitList,
    .label "goldilocks_butterfly_8way_zmm",
    .raw goldilocks_butterfly_8way_zmm.emitList ]

private def whirHelperChunks : List (List AsmItem) :=
  [ fnMemcpy, fnMemzero, fnBitRev, fnGlAdd, fnGlSub, fnGlMul, fnGlPow, fnGlSqPow, fnGlInv,
    fnExt5Add, fnExt5Sub, fnExt5ScaleBase, fnExt5Mul, fnExt5OneMinus, fnHornerExt5,
    fnAddPowWeightTable, fnB2FillVHiAll8, fnB2SplatHAll8, fnB2bCompress1, fnB2bHashBytes,
    fnB2bCompressPairs8Way, fnDeriveLeafSalts8Way, fnB2bHashFixedLen8Way, fnDeriveSubSeed,
    fnCsprngFillBase, fnChalObserve, fnChalObserveTagged, fnChalFlush, fnChalSampleU64,
    fnChalSampleExt5, fnWhirGrindPow8Way, fnBitRevPermute, fnNttDitCore, fnBarrierWait,
    fnNextBarrier, fnBuildMerkleInternalPar, fnEmitWhirOpening, fnFoldCosetLeaf4,
    fnSumcheckRoundPar ]

private def whirWorkerBodyChunks : List (List AsmItem) :=
  [ fnWorkerP1, fnWorkerP2, fnWorkerP3, fnWorkerP4 ]

private def whirProgramDriver : List AsmItem :=
  whirHelperChunks.flatten ++ (.label "cx_worker" :: whirWorkerBodyChunks.flatten)

private def whirProgramItems : List AsmItem :=
  whirProgramPrefix ++ whirProgramDriver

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
      | label s => simpa [collectStep, AsmItem.byteLen] using ih pos ((s, pos) :: tbl)
      | raw bs => simpa [collectStep, AsmItem.byteLen, Nat.add_assoc] using ih (pos + bs.length) tbl
      | jmp t => simpa [collectStep, AsmItem.byteLen, Nat.add_assoc] using ih (pos + 5) tbl
      | jcc cc t => simpa [collectStep, AsmItem.byteLen, Nat.add_assoc] using ih (pos + 6) tbl
      | call t => simpa [collectStep, AsmItem.byteLen, Nat.add_assoc] using ih (pos + 5) tbl

private def whirPrefixLabelAcc : Nat × List (String × Nat) :=
  (9455, [("goldilocks_butterfly_8way_zmm", 8883), ("blake2b512_compress_8way_zmm", 3), ("cx_init", 0)])

private theorem whirHelperChunks_sum :
    (whirHelperChunks.map chunkByteSum).sum = 7160 := by
  decide +kernel

private theorem whirWorkerBodyChunks_sum :
    (whirWorkerBodyChunks.map chunkByteSum).sum = 5325 := by
  decide +kernel

private theorem whirDriverHelpers_byteLen_sum :
    (whirHelperChunks.flatten.map AsmItem.byteLen).sum = 7160 := by
  rw [flatten_byteLen_sum, whirHelperChunks_sum]

private theorem whirProgramDriver_byteLen_sum :
    (whirProgramDriver.map AsmItem.byteLen).sum = 12485 := by
  unfold whirProgramDriver
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    flatten_byteLen_sum, flatten_byteLen_sum, whirHelperChunks_sum, whirWorkerBodyChunks_sum]
  rfl

private theorem whirNoLabel_checks :
    whirWorkerBodyChunks.all (noLabel "cx_worker") = true ∧
    whirHelperChunks.all (noLabel "blake2b512_compress_8way_zmm") = true ∧
    whirWorkerBodyChunks.all (noLabel "blake2b512_compress_8way_zmm") = true ∧
    whirHelperChunks.all (noLabel "goldilocks_butterfly_8way_zmm") = true ∧
    whirWorkerBodyChunks.all (noLabel "goldilocks_butterfly_8way_zmm") = true := by
  decide +kernel

private theorem collectLabels_whirProgramItems_eq :
    collectLabels whirProgramItems = (whirProgramDriver.foldl collectStep whirPrefixLabelAcc).2 := by
  unfold collectLabels whirProgramItems
  rw [List.foldl_append]
  have hPre : whirProgramPrefix.foldl collectStep (0, []) = whirPrefixLabelAcc := by
    unfold whirProgramPrefix whirPrefixLabelAcc
    have hInit : xor32R .rax .rax = .raw [0x31, 0xC0] := rfl
    have hRet : retI = .raw [0xC3] := rfl
    simp only [List.foldl_cons, List.foldl_nil, collectStep, AsmItem.byteLen, hInit, hRet,
      List.length_cons, List.length_nil, blake2bLeaf_emitList_length, goldilocksLeaf_emitList_length]
  rw [hPre]

private def whirAssembled : List UInt8 × List (String × Nat) :=
  assemble whirProgramItems

/-- Emitted x86-64 `.text` machine code of `cryptix-whir-prover` (pure list). -/
def whirWorkerTextList : List UInt8 := whirAssembled.1

/-- Emitted x86-64 `.text` machine code of `cryptix-whir-prover`. -/
def whirWorkerText : ByteArray := ⟨⟨whirWorkerTextList⟩⟩

/-- Byte offset of `cx_worker` inside `whirWorkerText`. -/
def whirWorkerEntryOff : Nat := lookupLabel whirAssembled.2 "cx_worker"

/-- Byte offset of embedded `blake2b512_compress_8way_zmm` inside `whirWorkerText`. -/
def whirBlake2bLeafOff : Nat := lookupLabel whirAssembled.2 "blake2b512_compress_8way_zmm"

/-- Byte offset of embedded `goldilocks_butterfly_8way_zmm` inside `whirWorkerText`. -/
def whirGoldilocksLeafOff : Nat := lookupLabel whirAssembled.2 "goldilocks_butterfly_8way_zmm"

private theorem assemble_append_fst (pre drv : List AsmItem) :
    ∃ tail : List UInt8,
      (assemble (pre ++ drv)).1 =
        (pre.foldl (assembleStep (collectLabels (pre ++ drv))) (0, [])).2.reverse.flatten ++ tail := by
  unfold assemble
  dsimp only
  rw [List.foldl_append]
  let st0 := pre.foldl (assembleStep (collectLabels (pre ++ drv))) (0, [])
  exact ⟨_, (assembleStep_foldl_inv (collectLabels (pre ++ drv)) drv st0.1 st0.2).1⟩

private theorem whirWorkerTextList_decomp :
    ∃ tail : List UInt8,
      whirWorkerTextList =
        [0x31, 0xC0, 0xC3] ++
          blake2b512_compress_8way_zmm.emitList ++
          goldilocks_butterfly_8way_zmm.emitList ++ tail := by
  obtain ⟨tail, hEq⟩ := assemble_append_fst whirProgramPrefix whirProgramDriver
  have hInit : xor32R .rax .rax = .raw [0x31, 0xC0] := rfl
  have hRet : retI = .raw [0xC3] := rfl
  refine ⟨tail, ?_⟩
  change (assemble (whirProgramPrefix ++ whirProgramDriver)).1 = _
  rw [hEq]
  simp only [whirProgramPrefix, List.foldl_cons, List.foldl_nil, assembleStep, hInit, hRet,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]
  rfl

theorem whirWorkerTextList_length : whirWorkerTextList.length = 21940 := by
  unfold whirWorkerTextList whirAssembled assemble
  have hInv := (assembleStep_foldl_inv (collectLabels whirProgramItems) whirProgramItems 0 []).2
  rw [hInv]
  have hInit : xor32R .rax .rax = .raw [0x31, 0xC0] := rfl
  have hRet : retI = .raw [0xC3] := rfl
  simp only [List.reverse_nil, List.flatten_nil, List.length_nil, Nat.zero_add,
    whirProgramItems, List.map_append, List.sum_append, whirProgramDriver_byteLen_sum,
    whirProgramPrefix, hInit, hRet, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    AsmItem.byteLen, blake2bLeaf_emitList_length, goldilocksLeaf_emitList_length,
    List.length_cons, List.length_nil]
  decide

private theorem lookupLabel_cons_ne (s target : String) (p : Nat) (t : List (String × Nat))
    (hne : (s == target) = false) :
    lookupLabel ((s, p) :: t) target = lookupLabel t target := by
  simp only [lookupLabel, List.find?, hne]

theorem whirWorkerEntryOff_eq : whirWorkerEntryOff = 16615 := by
  unfold whirWorkerEntryOff whirAssembled assemble
  dsimp only
  rw [collectLabels_whirProgramItems_eq]
  unfold whirProgramDriver
  rw [List.foldl_append, List.foldl_cons]
  dsimp only [collectStep]
  rw [lookupLabel_foldl_collectStep_skip _ "cx_worker" (noLabel_flatten _ _ whirNoLabel_checks.1)]
  have hPos : (whirHelperChunks.flatten.foldl collectStep whirPrefixLabelAcc).1 = 16615 := by
    have h1 := collectStep_fst whirHelperChunks.flatten whirPrefixLabelAcc.1 whirPrefixLabelAcc.2
    rw [whirDriverHelpers_byteLen_sum] at h1
    exact h1
  simp [lookupLabel, hPos]

theorem whirBlake2bLeafOff_eq : whirBlake2bLeafOff = 3 := by
  unfold whirBlake2bLeafOff whirAssembled assemble
  dsimp only
  rw [collectLabels_whirProgramItems_eq]
  unfold whirProgramDriver
  rw [List.foldl_append, List.foldl_cons]
  dsimp only [collectStep]
  rw [lookupLabel_foldl_collectStep_skip _ "blake2b512_compress_8way_zmm" (noLabel_flatten _ _ whirNoLabel_checks.2.2.1)]
  rw [lookupLabel_cons_ne _ _ _ _ rfl]
  rw [lookupLabel_foldl_collectStep_skip _ "blake2b512_compress_8way_zmm" (noLabel_flatten _ _ whirNoLabel_checks.2.1)]
  rfl

theorem whirGoldilocksLeafOff_eq : whirGoldilocksLeafOff = 8883 := by
  unfold whirGoldilocksLeafOff whirAssembled assemble
  dsimp only
  rw [collectLabels_whirProgramItems_eq]
  unfold whirProgramDriver
  rw [List.foldl_append, List.foldl_cons]
  dsimp only [collectStep]
  rw [lookupLabel_foldl_collectStep_skip _ "goldilocks_butterfly_8way_zmm" (noLabel_flatten _ _ whirNoLabel_checks.2.2.2.2)]
  rw [lookupLabel_cons_ne _ _ _ _ rfl]
  rw [lookupLabel_foldl_collectStep_skip _ "goldilocks_butterfly_8way_zmm" (noLabel_flatten _ _ whirNoLabel_checks.2.2.2.1)]
  rfl

end Asm

/-! ## Section 6: 64 B `B2M16` Provenance Worker ELF64 Object, `ProverShell` Core (KAT & OS), & `E9 09` Trailer -/

/-- Domain-separated claim descriptor committed via 64 B `B2M16` (`BLAKE2b-512`) as the
worker object's `Provenance.ixir2` root and the `E9 09` trailer's `publicPropertyClaim`. -/
def whirClaimDescriptor : ByteArray :=
  "cryptix/whir-prover/v7-whir-128-zk/ZOOK-MSB-Goldilocks-Fp5-B2B512-AVX512/fpContract=0x00/seccomp=1".toUTF8

/-- Exact 64-byte `B2M16` commitment digest for the `cryptix-whir-prover` claim. -/
def whirClaimRoot : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure whirClaimDescriptor

theorem whirClaimRoot_size : whirClaimRoot.hash.size = 64 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size whirClaimDescriptor

/-- Mandatory 64-byte `B2M16` `ELF.Provenance.ixir2` note attached to the worker `.o`. -/
def whirWorkerProvenance : ELF.Provenance :=
  .ixir2 ⟨whirClaimRoot.hash, whirClaimRoot_size⟩

/-- `ELF.Input` packaging `whirWorkerText` (`cx_init`, `cx_worker`, `blake2b512_compress_8way_zmm`,
`goldilocks_butterfly_8way_zmm`), strictly read-only `.rodata` (`whirRodata`), and 64 B `B2M16`
`Provenance.ixir2`. -/
def whirWorkerObjInput : ELF.Input :=
  { encoded := {
      text := whirWorkerText
      blockOffsets := #[0, whirWorkerEntryOff]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := whirWorkerProvenance
    rodata := some whirRodata
    rodataExports := [{ name := "cryptix_whir_rodata", offset := 0, size := whirRodata.size }] }

private def unwrapWriteK : Except ELF.Error (List UInt8) → List UInt8
  | .ok bs => bs
  | .error _ => []

/-- Raw serialized relocatable ELF64 worker object list (`ELF.writeK whirWorkerObjInput`). -/
def whirWorkerObjList : List UInt8 :=
  unwrapWriteK (ELF.writeK whirWorkerObjInput)

/-- Raw serialized relocatable ELF64 worker object (`ByteArray`). -/
def whirWorkerObjBytes : ByteArray := ⟨⟨whirWorkerObjList⟩⟩

/-- Deterministic KAT seed input (`size = 38 ≥ 32`) for `mode = 1` (`ProverShell` installs
`BLAKE2b-512("ix/v7zk/seedmix\0", s)` with zero OS entropy syscalls). -/
def whirKatSeedInput : ByteArray := "cryptix-whir-prover-v7zk-kat-seed-2026".toUTF8

theorem whirKatSeedInput_ge_32 : minWhirZkSeedBytes ≤ whirKatSeedInput.size := by decide

/-- Exact 64-byte seed installed by `ProverShell` in KAT mode (`mode = 1`). -/
def whirKatMixedSeed64 : ByteArray :=
  deriveProverSeedBytes (some whirKatSeedInput) ByteArray.empty ByteArray.empty

/-- Exact explicit 32-byte `zkSeed` consumed by `cx_worker` in KAT mode (`size = 32`),
passed directly to `Cryptix.CertiWHIR.Prover.proveZkMultiChecked` for 0-bit-diff parity! -/
def whirKatSeed32 : ByteArray :=
  whirKatMixedSeed64.extract 0 32

theorem whirKatSeed32_size : whirKatSeed32.size = 32 := by
  unfold whirKatSeed32 whirKatMixedSeed64
  simp only [ByteArray.size_extract, deriveProverSeedBytes_size]
  decide

/-- `ProverShellConfig` for `cryptix-whir-prover` (`katMode = true` for deterministic KAT `mode = 1`,
`katMode = false` for live pre-seccomp `AT_RANDOM || getrandom` `mode = 0`):
4 max threads × (64 KiB stack + 128 KiB heap) + 2 MiB `MADV_HUGEPAGE` shared arena +
`OutputMode.rawBytesSlice` raw binary `stdout`. -/
def whirProverConfig (katMode : Bool) : ProverShellConfig :=
  { layout := { maxThreads := 4, stack := 65536, region := 131072 }
    sharedArenaBytes := 2 * 2 ^ 20
    numPhases := 64
    outputMode := .rawBytesSlice
    deterministicSeed? := if katMode then some whirKatSeedInput else none }

theorem whirProverConfig_check (katMode : Bool) : (whirProverConfig katMode).check = true := by
  cases katMode <;> decide

/-- `ProverShell.ProverInput` (`arity = 4`: `<nThreads> <zkFlag> <zkSeedBytes>`). -/
def whirProverInput (katMode : Bool) : ProverInput :=
  { object := whirWorkerObjBytes
    root := "cx_worker"
    arity := 4
    reduce := .sum
    config := whirProverConfig katMode
    sharedInput := none }

/-- Mode `0x04` ISA feature mask: AVX-512F integer crypto (`bit 3 = 0x08`). -/
def whirIsaFeatureMask : UInt64 := 0x0000_0000_0000_0008

/-- Seccomp allowed syscall bitmask (`write=1, madvise=28, clone=56, exit=60, futex=202, exit_group=231`). -/
def whirAllowedSyscallMask : UInt64 := 0x0000_0000_0000_003F

/-- Construct the unified `E9 09 [0x00, 0x06]` (`fpContract = .noHwFp = 0x00`, `seccompEnabled = true`)
certificate binding `B2M16(zeroShdr(coreBytes))` and `whirClaimRoot`. -/
def mkWhirUnifiedCert (coreBytes : ByteArray) : UnifiedBinaryCertV1 :=
  { kind := .recheckCert
    payload := {
      coreB2m16Root := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr coreBytes)
      publicPropertyClaim := whirClaimRoot
      isaFeatureMask := whirIsaFeatureMask
      ctVerified := false
      fpContract := .noHwFp
      bounds := {
        maxStackBytes := UInt64.ofNat (whirProverConfig true).layout.stack
        seccompEnabled := true
        allowedSyscallMask := whirAllowedSyscallMask
      }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    } }

theorem mkWhirUnifiedCert_wf (coreBytes : ByteArray) :
    (mkWhirUnifiedCert coreBytes).wf := by
  refine ⟨IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _, whirClaimRoot_size, ?_, ?_, rfl⟩
  · intro cm h; cases h
  · change (encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }).size < u64Limit
    decide

/-- Proof-carrying emitted standalone zero-Rust static x86-64 `cryptix-whir-prover`
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` artifact! -/
structure EmittedWhirProverElf (katMode : Bool) where
  workerCert : ELF.Certified whirWorkerObjInput
  proverCert : IxCC.X86.Exe.Thread.ProverShell.Certified (whirProverInput katMode)
  coreBytes : ByteArray
  hCoreDef : coreBytes = proverCert.checked.bytes
  unifiedCert : UnifiedBinaryCertV1
  hCertDef : unifiedCert = mkWhirUnifiedCert coreBytes
  e909Bytes : ByteArray
  hE909Def : e909Bytes = encodeUnifiedV1 unifiedCert
  fullElfBytes : ByteArray
  hTrailer : Exe.Cert.attachTrailer coreBytes e909Bytes = .ok fullElfBytes

/-- Emit and certify the standalone zero-Rust static x86-64 `cryptix-whir-prover`
`ELF64 || E9 09 [0x00, 0x06]` executable (`katMode = true` for deterministic KAT `mode = 1`,
`katMode = false` for live OS-entropy `AT_RANDOM || getrandom` `mode = 0`)! -/
def emitWhirProverElf (katMode : Bool) : Except String (EmittedWhirProverElf katMode) := do
  let workerCert ← (ELF.writeChecked whirWorkerObjInput).mapError fun _ => "ELF.writeChecked failed"
  let proverCert ← (IxCC.X86.Exe.Thread.ProverShell.writeChecked (whirProverInput katMode)).mapError Error.render
  let coreBytes := proverCert.checked.bytes
  let unifiedCert := mkWhirUnifiedCert coreBytes
  let e909Bytes := encodeUnifiedV1 unifiedCert
  match hTr : Exe.Cert.attachTrailer coreBytes e909Bytes with
  | .error e => .error s!"attachTrailer failed: {e.render}"
  | .ok fullElfBytes =>
      .ok {
        workerCert, proverCert, coreBytes, hCoreDef := rfl,
        unifiedCert, hCertDef := rfl,
        e909Bytes, hE909Def := rfl, fullElfBytes, hTrailer := hTr
      }

/-- Checked KAT emitter enforcing `P1-1.A` `zkSeed.size ≥ 32` fail-closed before emitting a
custom-seeded standalone `cryptix-whir-prover` `ELF64 || E9 09` executable! -/
def emitWhirProverElfWithSeed (zkSeed : ByteArray) : Except String (ByteArray × ByteArray) := do
  let validSeed ← validateWhirZkSeed zkSeed
  let cfg : ProverShellConfig :=
    { whirProverConfig true with deterministicSeed? := some validSeed }
  let inp : ProverInput :=
    { whirProverInput true with config := cfg }
  let proverCert ← (IxCC.X86.Exe.Thread.ProverShell.writeChecked inp).mapError Error.render
  let coreBytes := proverCert.checked.bytes
  let e909Bytes := encodeUnifiedV1 (mkWhirUnifiedCert coreBytes)
  match Exe.Cert.attachTrailer coreBytes e909Bytes with
  | .error e => .error s!"attachTrailer failed: {e.render}"
  | .ok fullElf => .ok (fullElf, (deriveProverSeedBytes (some validSeed) ByteArray.empty ByteArray.empty).extract 0 32)

/-! ## Section 7: Machine-Checked Static Binary Certification Theorems

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

/-- **`P1-1.A` Mandatory `zkSeed.size ≥ 32` Fail-Closed Theorem (`whirZkSeed_fail_closed`):**
Any empty or `< 32`-byte `zkSeed` (as well as `none` in ZK mode) fails closed with `.error`
across `validateWhirZkSeed`, `proveWhirRef`, and `emitWhirProverElfWithSeed`. -/
theorem whirZkSeed_fail_closed :
    (proveWhirRef true none).isOk = false ∧
    (∀ s : ByteArray, s.size < minWhirZkSeedBytes →
      (validateWhirZkSeed s).isOk = false ∧
      (proveWhirRef true (some s)).isOk = false ∧
      (emitWhirProverElfWithSeed s).isOk = false) := by
  refine ⟨rfl, fun s hs => ?_⟩
  have hVal : validateWhirZkSeed s =
      .error s!"WhirProverElf: .zk mode requires zkSeed.size >= {minWhirZkSeedBytes} (got {s.size} bytes)" := by
    unfold validateWhirZkSeed
    simp [hs]
  refine ⟨by rw [hVal]; rfl, ?_, ?_⟩
  · unfold proveWhirRef
    simp [hVal, Bind.bind, Except.bind, Except.isOk, Except.toBool]
  · unfold emitWhirProverElfWithSeed
    simp [hVal, Bind.bind, Except.bind, Except.isOk, Except.toBool]

private def mkWhirWorkerObjParam (tx ro : List UInt8) : ELF.Input :=
  { encoded := {
      text := ⟨⟨tx⟩⟩
      blockOffsets := #[0, 16615]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := whirWorkerProvenance
    rodata := some ⟨⟨ro⟩⟩
    rodataExports := [{ name := "cryptix_whir_rodata", offset := 0, size := 42496 }] }

private theorem whirRodataList_length : whirRodataList.length = 42496 := whirRodata_size

private theorem whirWorkerObjInput_eq_param :
    whirWorkerObjInput = mkWhirWorkerObjParam whirWorkerTextList whirRodataList := by
  unfold whirWorkerObjInput mkWhirWorkerObjParam
  rw [whirWorkerEntryOff_eq, whirRodata_size]
  rfl

private def whirSkelStrings : ELF.StringTableK :=
  ELF.buildStringTableK ["cx_init", "cx_worker", "cryptix_whir_rodata"]

private def whirSkelSectionStrings : ELF.StringTableK :=
  ELF.buildStringTableK ELF.sectionNamesWithRodataK

private def whirSkelNote : List UInt8 :=
  ELF.provenanceNoteK whirWorkerProvenance

private def whirSkelSymtab : List UInt8 :=
  match ELF.symbolBytesK 21940 0 "cx_init" [("cx_worker", 16615)]
      [{ name := "cryptix_whir_rodata", offset := 0, size := 42496 }] [] whirSkelStrings with
  | .ok bs => bs
  | .error _ => []

private def whirSkelHdr : List UInt8 := ELF.elfHeaderK 64864 9 8

private def whirSkelShdrs : List UInt8 :=
  ELF.zerosK 64 ++
  ELF.sectionHeaderK { name := 1, sectionType := 1, flags := 0x6, offset := 64, size := 21940, alignment := 16 } ++
  ELF.sectionHeaderK { name := 7, sectionType := 4, offset := 22008, size := 0, link := 4, info := 1, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 18, sectionType := 7, offset := 22008, size := 116, alignment := 4 } ++
  ELF.sectionHeaderK { name := 29, sectionType := 2, offset := 22128, size := 120, link := 5, info := 2, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 37, sectionType := 3, offset := 22248, size := 39, alignment := 1 } ++
  ELF.sectionHeaderK { name := 45, sectionType := 1, offset := 22287, size := 0, alignment := 1 } ++
  ELF.sectionHeaderK { name := 61, sectionType := 1, flags := 0x2, offset := 22288, size := 42496, alignment := 8 } ++
  ELF.sectionHeaderK { name := 69, sectionType := 3, offset := 64784, size := 79, alignment := 1 }

private def whirSkelMid : List UInt8 :=
  ELF.zerosK 4 ++ whirSkelNote ++ ELF.zerosK 4 ++ whirSkelSymtab ++ whirSkelStrings.bytes ++ ELF.zerosK 1

private def whirSkelTail : List UInt8 :=
  whirSkelSectionStrings.bytes ++ ELF.zerosK 1 ++ whirSkelShdrs

private def whirElfObjParam (tx ro : List UInt8) : List UInt8 :=
  whirSkelHdr ++ tx ++ whirSkelMid ++ ro ++ whirSkelTail

private theorem whirSkel_lengths :
    whirSkelHdr.length = 64 ∧
    whirSkelNote.length = 116 ∧
    whirSkelSymtab.length = 120 ∧
    whirSkelStrings.bytes.length = 39 ∧
    whirSkelSectionStrings.bytes.length = 79 ∧
    whirSkelShdrs.length = 576 ∧
    whirSkelMid.length = 284 ∧
    whirSkelTail.length = 656 := by
  decide +kernel

private theorem whirSkel_symtab_ok :
    ELF.symbolBytesK 21940 0 "cx_init" [("cx_worker", 16615)]
      [{ name := "cryptix_whir_rodata", offset := 0, size := 42496 }] [] whirSkelStrings =
      .ok whirSkelSymtab := rfl

private theorem whirSkel_shstr_offsets :
    ELF.requireOffsetK whirSkelSectionStrings ".text" = .ok 1 ∧
    ELF.requireOffsetK whirSkelSectionStrings ".rela.text" = .ok 7 ∧
    ELF.requireOffsetK whirSkelSectionStrings ".note.ixcc" = .ok 18 ∧
    ELF.requireOffsetK whirSkelSectionStrings ".symtab" = .ok 29 ∧
    ELF.requireOffsetK whirSkelSectionStrings ".strtab" = .ok 37 ∧
    ELF.requireOffsetK whirSkelSectionStrings ".note.GNU-stack" = .ok 45 ∧
    ELF.requireOffsetK whirSkelSectionStrings ".rodata" = .ok 61 ∧
    ELF.requireOffsetK whirSkelSectionStrings ".shstrtab" = .ok 69 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem whirWriteK_param_eq (tx ro : List UInt8) (htx : tx.length = 21940) (hro : ro.length = 42496) :
    ELF.writeK (mkWhirWorkerObjParam tx ro) = .ok (whirElfObjParam tx ro) := by
  have ⟨hHdr, hNote, hSym, hStr, hShstr, _, _, _⟩ := whirSkel_lengths
  have ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8⟩ := whirSkel_shstr_offsets
  have hCheckRo : ELF.checkRodataExportsK 42496 [] ["cx_init", "cx_worker", "cryptix_whir_rodata"]
      [{ name := "cryptix_whir_rodata", offset := 0, size := 42496 }] = .ok () := rfl
  have hExpOff : ELF.exportOffsetsK { text := ⟨⟨tx⟩⟩, blockOffsets := #[0, 16615], relocations := #[] }
      [] ["cx_init", "cx_worker", "cryptix_whir_rodata"] [("cx_worker", 1)] =
      .ok [("cx_worker", 16615)] := by
    unfold ELF.exportOffsetsK ELF.concatMapK
    have hv : (!ELF.validNameK "cx_worker") = false := by decide
    have hd : ([].contains "cx_worker" || ["cx_init", "cx_worker", "cryptix_whir_rodata"].count "cx_worker" != 1) = false := by decide
    have hOff1 : ([0, 16615] : List Nat)[(1 : UInt32).toNat]? = some 16615 := rfl
    have hlt : ¬ (tx.length ≤ 16615) := by omega
    simp only [hv, hd, hOff1, hlt, Bool.false_eq_true, ↓reduceIte, ELF.concatMapK, List.append_nil]
  have hRel : ELF.relocationBytesK 21940 5 [] [] = .ok [] := rfl
  have hOff0 : ([0, 16615] : List Nat)[(0 : UInt32).toNat]? = some 0 := rfl
  have hErase : ([] : List String).eraseDups = [] := rfl
  have hv0 : ELF.validNameK "cx_init" = true := by decide
  have hNames : "cx_init" :: (List.map (fun x => x.1) [("cx_worker", (1 : UInt32))] ++
      List.map (fun x : ELF.RodataSymbol => x.name) [{ name := "cryptix_whir_rodata", offset := 0, size := 42496 }]) =
      ["cx_init", "cx_worker", "cryptix_whir_rodata"] := rfl
  have hlt0 : ¬ (21940 ≤ 0) := by decide
  have hAl1 : ELF.alignUp 64 16 = 64 := rfl
  have hAl2 : ELF.alignUp (64 + 21940) 8 = 22008 := rfl
  have hAl3 : ELF.alignUp (22008 + 0) 4 = 22008 := rfl
  have hAl4 : ELF.alignUp (22008 + 116) 8 = 22128 := rfl
  have hAl5 : ELF.alignUp (22128 + 120 + 39) 8 = 22288 := rfl
  have hAl6 : ELF.alignUp (22288 + 42496 + 79) 8 = 64864 := rfl
  unfold ELF.writeK mkWhirWorkerObjParam
  simp only [hv0, Bool.not_true, hOff0, htx, hro, hlt0, hErase, hNames, hExpOff, hCheckRo, hRel,
    show ELF.buildStringTableK (["cx_init", "cx_worker", "cryptix_whir_rodata"] ++ []) = whirSkelStrings from rfl,
    show ELF.buildStringTableK ELF.sectionNamesWithRodataK = whirSkelSectionStrings from rfl,
    show ELF.provenanceNoteK whirWorkerProvenance = whirSkelNote from rfl,
    whirSkel_symtab_ok, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8,
    hNote, hSym, hStr, hShstr, hAl1, hAl2, hAl3, hAl4, hAl5, hAl6,
    Bind.bind, Except.bind, Pure.pure, Except.pure,
    List.map_nil, List.all_nil, List.contains_nil,
    Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons]
  unfold ELF.padToK whirElfObjParam whirSkelMid whirSkelTail whirSkelHdr whirSkelShdrs
  simp only [List.length_append, htx, hro, hNote, hSym, hStr, hShstr,
    ELF.zerosK, List.length_replicate,
    List.append_nil, List.append_assoc]
  rfl

private theorem drop_take_seg (pre mid post : List UInt8) (n m : Nat)
    (hn : pre.length = n) (hm : mid.length = m) :
    ((pre ++ mid ++ post).drop n).take m = mid := by
  rw [List.append_assoc, ← hn, List.drop_left, ← hm, List.take_left]

private theorem whirElfObjParam_len (tx ro : List UInt8) (htx : tx.length = 21940) (hro : ro.length = 42496) :
    (whirElfObjParam tx ro).length = 65440 := by
  have ⟨hHdr, _, _, _, _, _, hMid, hTail⟩ := whirSkel_lengths
  simp only [whirElfObjParam, List.length_append, hHdr, htx, hMid, hro, hTail]

private theorem whirElfObjParam_slices (tx ro : List UInt8) (htx : tx.length = 21940) (hro : ro.length = 42496) :
    let L := whirElfObjParam tx ro
    ELFRead.window L 0 64 = ⟨⟨whirSkelHdr⟩⟩ ∧
    L.drop 64864 = whirSkelShdrs ∧
    ELFRead.sliceL L 65440 0 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 65440 64 21940 = some ⟨⟨tx⟩⟩ ∧
    ELFRead.sliceL L 65440 22008 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 65440 22008 116 = some ⟨⟨whirSkelNote⟩⟩ ∧
    ELFRead.sliceL L 65440 22128 120 = some ⟨⟨whirSkelSymtab⟩⟩ ∧
    ELFRead.sliceL L 65440 22248 39 = some ⟨⟨whirSkelStrings.bytes⟩⟩ ∧
    ELFRead.sliceL L 65440 22287 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 65440 22288 42496 = some ⟨⟨ro⟩⟩ ∧
    ELFRead.sliceL L 65440 64784 79 = some ⟨⟨whirSkelSectionStrings.bytes⟩⟩ := by
  have ⟨hHdr, hNote, hSym, hStr, hShstr, _, hMid, _⟩ := whirSkel_lengths
  have hz1 : (ELF.zerosK 1).length = 1 := rfl
  have hz4 : (ELF.zerosK 4).length = 4 := rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ELFRead.window whirElfObjParam
    have h1 := drop_take_seg [] whirSkelHdr (tx ++ whirSkelMid ++ ro ++ whirSkelTail) 0 64 rfl hHdr
    simpa [List.append_assoc] using congrArg (fun l => (⟨⟨l⟩⟩ : ByteArray)) h1
  · unfold whirElfObjParam whirSkelTail
    have hpre : (whirSkelHdr ++ tx ++ whirSkelMid ++ ro ++ whirSkelSectionStrings.bytes ++ ELF.zerosK 1).length = 64864 := by
      simp only [List.length_append, hHdr, htx, hMid, hro, hShstr, hz1]
    have hassoc : whirSkelHdr ++ tx ++ whirSkelMid ++ ro ++ (whirSkelSectionStrings.bytes ++ ELF.zerosK 1 ++ whirSkelShdrs) =
        (whirSkelHdr ++ tx ++ whirSkelMid ++ ro ++ whirSkelSectionStrings.bytes ++ ELF.zerosK 1) ++ whirSkelShdrs := by
      simp only [List.append_assoc]
    rw [hassoc, ← hpre, List.drop_left]
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL whirElfObjParam
    have h1 := drop_take_seg whirSkelHdr tx (whirSkelMid ++ ro ++ whirSkelTail) 64 21940 hHdr htx
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL whirElfObjParam whirSkelMid
    have hpre : (whirSkelHdr ++ tx ++ ELF.zerosK 4).length = 22008 := by
      simp only [List.length_append, hHdr, htx, hz4]
    have h1 := drop_take_seg (whirSkelHdr ++ tx ++ ELF.zerosK 4) whirSkelNote
      (ELF.zerosK 4 ++ whirSkelSymtab ++ whirSkelStrings.bytes ++ ELF.zerosK 1 ++ ro ++ whirSkelTail) 22008 116 hpre hNote
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL whirElfObjParam whirSkelMid
    have hpre : (whirSkelHdr ++ tx ++ ELF.zerosK 4 ++ whirSkelNote ++ ELF.zerosK 4).length = 22128 := by
      simp only [List.length_append, hHdr, htx, hz4, hNote]
    have h1 := drop_take_seg (whirSkelHdr ++ tx ++ ELF.zerosK 4 ++ whirSkelNote ++ ELF.zerosK 4) whirSkelSymtab
      (whirSkelStrings.bytes ++ ELF.zerosK 1 ++ ro ++ whirSkelTail) 22128 120 hpre hSym
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL whirElfObjParam whirSkelMid
    have hpre : (whirSkelHdr ++ tx ++ ELF.zerosK 4 ++ whirSkelNote ++ ELF.zerosK 4 ++ whirSkelSymtab).length = 22248 := by
      simp only [List.length_append, hHdr, htx, hz4, hNote, hSym]
    have h1 := drop_take_seg (whirSkelHdr ++ tx ++ ELF.zerosK 4 ++ whirSkelNote ++ ELF.zerosK 4 ++ whirSkelSymtab)
      whirSkelStrings.bytes (ELF.zerosK 1 ++ ro ++ whirSkelTail) 22248 39 hpre hStr
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL whirElfObjParam
    have hpre : (whirSkelHdr ++ tx ++ whirSkelMid).length = 22288 := by
      simp only [List.length_append, hHdr, htx, hMid]
    have h1 := drop_take_seg (whirSkelHdr ++ tx ++ whirSkelMid) ro whirSkelTail 22288 42496 hpre hro
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL whirElfObjParam whirSkelTail
    have hpre : (whirSkelHdr ++ tx ++ whirSkelMid ++ ro).length = 64784 := by
      simp only [List.length_append, hHdr, htx, hMid, hro]
    have h1 := drop_take_seg (whirSkelHdr ++ tx ++ whirSkelMid ++ ro) whirSkelSectionStrings.bytes
      (ELF.zerosK 1 ++ whirSkelShdrs) 64784 79 hpre hShstr
    simpa [List.append_assoc] using h1

private def whirSkelHdrVal : ELFRead.Header := ELF.expectedHeader 64864 true

private def whirSkelSh0 : ELFRead.SectionHeader := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def whirSkelSh1 : ELFRead.SectionHeader := ⟨1, 1, 6, 0, 64, 21940, 0, 0, 16, 0⟩
private def whirSkelSh2 : ELFRead.SectionHeader := ⟨7, 4, 0, 0, 22008, 0, 4, 1, 8, 24⟩
private def whirSkelSh3 : ELFRead.SectionHeader := ⟨18, 7, 0, 0, 22008, 116, 0, 0, 4, 0⟩
private def whirSkelSh4 : ELFRead.SectionHeader := ⟨29, 2, 0, 0, 22128, 120, 5, 2, 8, 24⟩
private def whirSkelSh5 : ELFRead.SectionHeader := ⟨37, 3, 0, 0, 22248, 39, 0, 0, 1, 0⟩
private def whirSkelSh6 : ELFRead.SectionHeader := ⟨45, 1, 0, 0, 22287, 0, 0, 0, 1, 0⟩
private def whirSkelSh7 : ELFRead.SectionHeader := ⟨61, 1, 2, 0, 22288, 42496, 0, 0, 8, 0⟩
private def whirSkelSh8 : ELFRead.SectionHeader := ⟨69, 3, 0, 0, 64784, 79, 0, 0, 1, 0⟩

private def whirSkelSymsVal : List ELFRead.Symbol :=
  [ ⟨0, ByteArray.empty, 0, 0, 0, 0, 0⟩,
    ⟨0, ByteArray.empty, 3, 0, 1, 0, 0⟩,
    ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 21940⟩,
    ⟨9, "cx_worker".toUTF8, 0x12, 0, 1, 16615, 21940 - 16615⟩,
    ⟨19, "cryptix_whir_rodata".toUTF8, 0x11, 0, 7, 0, 42496⟩ ]

private def whirSkelNoteVal : ELFRead.Note :=
  ⟨"IXCC".toUTF8.push 0, 0x43495801, ⟨⟨ELF.Provenance.bytesK whirWorkerProvenance⟩⟩⟩

private theorem whirSkel_parse_pieces :
    ELFRead.headerK ⟨⟨whirSkelHdr⟩⟩ = some whirSkelHdrVal ∧
    (List.range 9).mapM (fun i => ELFRead.sectionHeader (ELFRead.window whirSkelShdrs (i * 64) 64) 0) =
      some [whirSkelSh0, whirSkelSh1, whirSkelSh2, whirSkelSh3, whirSkelSh4, whirSkelSh5, whirSkelSh6, whirSkelSh7, whirSkelSh8] ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 0 = some ByteArray.empty ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 1 = some ".text".toUTF8 ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 7 = some ".rela.text".toUTF8 ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 18 = some ".note.ixcc".toUTF8 ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 29 = some ".symtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 37 = some ".strtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 45 = some ".note.GNU-stack".toUTF8 ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 61 = some ".rodata".toUTF8 ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 69 = some ".shstrtab".toUTF8 ∧
    (List.range 5).mapM (fun i => ELFRead.symbol ⟨⟨whirSkelSymtab⟩⟩ ⟨⟨whirSkelStrings.bytes⟩⟩ (i * 24)) =
      some whirSkelSymsVal ∧
    ELFRead.noteK ⟨⟨whirSkelNote⟩⟩ = some whirSkelNoteVal ∧
    ELFRead.provenanceK whirSkelNoteVal.descriptor = some (.ixir2 whirClaimRoot.hash) := by
  decide +kernel

private theorem whirSkel_meta_checks :
    ELF.sectionShapeK true 0 ⟨whirSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 2 ⟨whirSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 3 ⟨whirSkelSh3, ".note.ixcc".toUTF8, ⟨⟨whirSkelNote⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 4 ⟨whirSkelSh4, ".symtab".toUTF8, ⟨⟨whirSkelSymtab⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 5 ⟨whirSkelSh5, ".strtab".toUTF8, ⟨⟨whirSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 6 ⟨whirSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 8 ⟨whirSkelSh8, ".shstrtab".toUTF8, ⟨⟨whirSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨whirSkelSh5, ".strtab".toUTF8, ⟨⟨whirSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨whirSkelSh8, ".shstrtab".toUTF8, ⟨⟨whirSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    (whirSkelNoteVal.name.data.toList == "IXCC".toUTF8.data.toList ++ [0]) = true ∧
    whirSkelNoteVal.noteType = 0x43495801 := by
  decide +kernel

private theorem whirOpt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (Bind.bind (some a) f : Option β) = f a := rfl

private theorem whirOpt_pure_eq {α : Type} (a : α) :
    (Pure.pure a : Option α) = some a := rfl

private theorem whirArray_mk_toList {α : Type} (l : List α) :
    (Array.mk l).toList = l := rfl

private theorem whirParseL_of_slices (L tx ro : List UInt8)
    (hWin : ELFRead.window L 0 64 = ⟨⟨whirSkelHdr⟩⟩)
    (hDrop : L.drop 64864 = whirSkelShdrs)
    (hs0 : ELFRead.sliceL L 65440 0 0 = some ⟨⟨[]⟩⟩)
    (hs1 : ELFRead.sliceL L 65440 64 21940 = some ⟨⟨tx⟩⟩)
    (hs2 : ELFRead.sliceL L 65440 22008 0 = some ⟨⟨[]⟩⟩)
    (hs3 : ELFRead.sliceL L 65440 22008 116 = some ⟨⟨whirSkelNote⟩⟩)
    (hs4 : ELFRead.sliceL L 65440 22128 120 = some ⟨⟨whirSkelSymtab⟩⟩)
    (hs5 : ELFRead.sliceL L 65440 22248 39 = some ⟨⟨whirSkelStrings.bytes⟩⟩)
    (hs6 : ELFRead.sliceL L 65440 22287 0 = some ⟨⟨[]⟩⟩)
    (hs7 : ELFRead.sliceL L 65440 22288 42496 = some ⟨⟨ro⟩⟩)
    (hs8 : ELFRead.sliceL L 65440 64784 79 = some ⟨⟨whirSkelSectionStrings.bytes⟩⟩) :
    ELFRead.parseL L 65440 =
      some ⟨whirSkelHdrVal,
            #[⟨whirSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
              ⟨whirSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
              ⟨whirSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
              ⟨whirSkelSh3, ".note.ixcc".toUTF8, ⟨⟨whirSkelNote⟩⟩⟩,
              ⟨whirSkelSh4, ".symtab".toUTF8, ⟨⟨whirSkelSymtab⟩⟩⟩,
              ⟨whirSkelSh5, ".strtab".toUTF8, ⟨⟨whirSkelStrings.bytes⟩⟩⟩,
              ⟨whirSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
              ⟨whirSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
              ⟨whirSkelSh8, ".shstrtab".toUTF8, ⟨⟨whirSkelSectionStrings.bytes⟩⟩⟩],
            ⟨⟨tx⟩⟩, whirSkelSymsVal.toArray, #[], whirSkelNoteVal, .ixir2 whirClaimRoot.hash, some ⟨⟨ro⟩⟩⟩ := by
  have ⟨hHdr, hShdrs, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hSyms, hNote, hProv⟩ := whirSkel_parse_pieces
  have hSymSz : (⟨⟨whirSkelSymtab⟩⟩ : ByteArray).size = 120 := whirSkel_lengths.2.2.1
  let secsList : List ELFRead.Section :=
    [⟨whirSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
     ⟨whirSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
     ⟨whirSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨whirSkelSh3, ".note.ixcc".toUTF8, ⟨⟨whirSkelNote⟩⟩⟩,
     ⟨whirSkelSh4, ".symtab".toUTF8, ⟨⟨whirSkelSymtab⟩⟩⟩,
     ⟨whirSkelSh5, ".strtab".toUTF8, ⟨⟨whirSkelStrings.bytes⟩⟩⟩,
     ⟨whirSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨whirSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
     ⟨whirSkelSh8, ".shstrtab".toUTF8, ⟨⟨whirSkelSectionStrings.bytes⟩⟩⟩]
  have hSecs : [whirSkelSh0, whirSkelSh1, whirSkelSh2, whirSkelSh3, whirSkelSh4, whirSkelSh5, whirSkelSh6, whirSkelSh7, whirSkelSh8].mapM (fun sectionInfo => do
      return (⟨sectionInfo, ← ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ sectionInfo.nameOffset,
        ← ELFRead.sliceL L 65440 sectionInfo.offset sectionInfo.size⟩ : ELFRead.Section)) =
      some secsList := by
    simp only [secsList, List.mapM, List.mapM.loop, Bind.bind, Option.bind, Pure.pure,
      whirSkelSh0, whirSkelSh1, whirSkelSh2, whirSkelSh3, whirSkelSh4, whirSkelSh5, whirSkelSh6, whirSkelSh7, whirSkelSh8,
      hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  have hHdrSC : whirSkelHdrVal.sectionCount = 9 := rfl
  have hHdrSN : whirSkelHdrVal.sectionNames = 8 := rfl
  have hHdrSE : whirSkelHdrVal.sectionEntrySize = 64 := rfl
  have hHdrSO : whirSkelHdrVal.sectionOffset = 64864 := rfl
  have hHasRo : (9 == 9 && 8 == 8) = true := rfl
  have hReq1 : ELFRead.require ((9 == 8 && 8 == 7) || true) = some () := rfl
  have hReq2 : ELFRead.require (64 == 64) = some () := rfl
  have hReq3 : ELFRead.require (decide (64864 + 9 * 64 ≤ 65440)) = some () := rfl
  have hNames : ([whirSkelSh0, whirSkelSh1, whirSkelSh2, whirSkelSh3, whirSkelSh4, whirSkelSh5, whirSkelSh6, whirSkelSh7, whirSkelSh8].toArray)[8]? = some whirSkelSh8 := rfl
  have hSh8O : whirSkelSh8.offset = 64784 := rfl
  have hSh8S : whirSkelSh8.size = 79 := rfl
  have hSec1 : secsList.toArray[1]? = some ⟨whirSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩ := rfl
  have hSec2 : secsList.toArray[2]? = some ⟨whirSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ := rfl
  have hSec3 : secsList.toArray[3]? = some ⟨whirSkelSh3, ".note.ixcc".toUTF8, ⟨⟨whirSkelNote⟩⟩⟩ := rfl
  have hSec4 : secsList.toArray[4]? = some ⟨whirSkelSh4, ".symtab".toUTF8, ⟨⟨whirSkelSymtab⟩⟩⟩ := rfl
  have hSec5 : secsList.toArray[5]? = some ⟨whirSkelSh5, ".strtab".toUTF8, ⟨⟨whirSkelStrings.bytes⟩⟩⟩ := rfl
  have hSec7 : secsList.toArray[7]? = some ⟨whirSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩ := rfl
  have hSh4L : whirSkelSh4.link = 5 := rfl
  have hReqSym : ELFRead.require (120 % 24 == 0) = some () := rfl
  have hDivSym : 120 / 24 = 5 := rfl
  have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
  have hReqRela : ELFRead.require (0 % 24 == 0) = some () := rfl
  have hRela0 : (List.range (0 / 24)).mapM (fun index =>
      ELFRead.relocation ⟨⟨[]⟩⟩ whirSkelSymsVal.toArray (index * 24)) = some [] := rfl
  unfold ELFRead.parseL
  rw [hWin, hHdr, whirOpt_bind_some]
  simp only [hHdrSC, hHdrSN, hHdrSE, hHdrSO, hHasRo, hReq1, hReq2, hReq3, ↓reduceIte, whirOpt_bind_some]
  rw [hDrop, hShdrs, whirOpt_bind_some]
  rw [hNames, whirOpt_bind_some]
  rw [hSh8O, hSh8S, hs8, whirOpt_bind_some]
  rw [hSecs, whirOpt_bind_some]
  rw [hSec1, whirOpt_bind_some]
  rw [hSec4, whirOpt_bind_some]; dsimp only
  rw [hSh4L, hSec5, whirOpt_bind_some]; dsimp only
  rw [hSymSz, hReqSym, whirOpt_bind_some]
  rw [hDivSym, hSyms, whirOpt_bind_some]
  rw [hSec2, whirOpt_bind_some]; dsimp only
  rw [hNilSz, hReqRela, whirOpt_bind_some]
  rw [hRela0, whirOpt_bind_some]
  rw [hSec3, whirOpt_bind_some]; dsimp only
  rw [hNote, whirOpt_bind_some]
  rw [hProv, whirOpt_bind_some]
  rw [hSec7, whirOpt_bind_some]
  rw [whirOpt_pure_eq, whirOpt_bind_some]
  rfl

private theorem whirCheckK_of_slices (L tx ro : List UInt8)
    (hLen : L.length = 65440) (htx : tx.length = 21940) (hro : ro.length = 42496)
    (hWin : ELFRead.window L 0 64 = ⟨⟨whirSkelHdr⟩⟩)
    (hDrop : L.drop 64864 = whirSkelShdrs)
    (hs0 : ELFRead.sliceL L 65440 0 0 = some ⟨⟨[]⟩⟩)
    (hs1 : ELFRead.sliceL L 65440 64 21940 = some ⟨⟨tx⟩⟩)
    (hs2 : ELFRead.sliceL L 65440 22008 0 = some ⟨⟨[]⟩⟩)
    (hs3 : ELFRead.sliceL L 65440 22008 116 = some ⟨⟨whirSkelNote⟩⟩)
    (hs4 : ELFRead.sliceL L 65440 22128 120 = some ⟨⟨whirSkelSymtab⟩⟩)
    (hs5 : ELFRead.sliceL L 65440 22248 39 = some ⟨⟨whirSkelStrings.bytes⟩⟩)
    (hs6 : ELFRead.sliceL L 65440 22287 0 = some ⟨⟨[]⟩⟩)
    (hs7 : ELFRead.sliceL L 65440 22288 42496 = some ⟨⟨ro⟩⟩)
    (hs8 : ELFRead.sliceL L 65440 64784 79 = some ⟨⟨whirSkelSectionStrings.bytes⟩⟩) :
    ELF.checkK (mkWhirWorkerObjParam tx ro) ⟨⟨L⟩⟩ = true := by
  have ⟨hS0, hS2, hS3, hS4, hS5, hS6, hS8, hT5, hT8, hNoteName, hNoteType⟩ := whirSkel_meta_checks
  have hS1 : ELF.sectionShapeK true 1 ⟨whirSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩ = true := by
    unfold ELF.sectionShapeK whirSkelSh1; simp [ELF.bytesEq]
  have hS7 : ELF.sectionShapeK true 7 ⟨whirSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩ = true := by
    unfold ELF.sectionShapeK whirSkelSh7; simp [ELF.bytesEq]
  have hParse := whirParseL_of_slices L tx ro hWin hDrop hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
  unfold ELF.checkK
  change (match ELFRead.parseL L L.length with
          | none => false
          | some v => ELF.checkViewK (mkWhirWorkerObjParam tx ro) L L.length v) = true
  rw [hLen, hParse]
  dsimp only
  have hExpOk : ELF.exportsOkK (mkWhirWorkerObjParam tx ro) = true := by
    unfold ELF.exportsOkK mkWhirWorkerObjParam
    have h1 : decide (["cx_init", "cx_worker"].Nodup) = true := by decide
    have h2 : (["cx_init", "cx_worker"].all ELF.validNameK) = true := by decide
    simp only [List.map_cons, List.map_nil, h1, h2, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    change decide (16615 < tx.length) = true
    rw [htx]; decide
  have hRoExpOk : ELF.rodataExportsOkK (mkWhirWorkerObjParam tx ro) = true := by
    unfold ELF.rodataExportsOkK mkWhirWorkerObjParam
    have h1 : decide (["cx_init", "cx_worker", "cryptix_whir_rodata"].Nodup) = true := by decide
    have h2 : (["cryptix_whir_rodata"].all ELF.validNameK) = true := by decide
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      h1, h2, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    change decide (0 + 42496 ≤ ro.length) = true
    rw [hro]; decide
  have hValidName : ELF.validNameK "cx_init" = true := by decide
  have hTxEq : ELF.bytesEq ⟨⟨tx⟩⟩ ⟨⟨tx⟩⟩ = true := by simp [ELF.bytesEq]
  have hRoEq : ELF.optBytesEq (some ⟨⟨ro⟩⟩) (some ⟨⟨ro⟩⟩) = true := by simp [ELF.optBytesEq, ELF.bytesEq]
  have hTxSz : (⟨⟨tx⟩⟩ : ByteArray).size = 21940 := htx
  have hRoSz : (⟨⟨ro⟩⟩ : ByteArray).size = 42496 := hro
  have hNoteSz : (⟨⟨whirSkelNote⟩⟩ : ByteArray).size = 116 := whirSkel_lengths.2.1
  have hSymSz : (⟨⟨whirSkelSymtab⟩⟩ : ByteArray).size = 120 := whirSkel_lengths.2.2.1
  have hStrSz : (⟨⟨whirSkelStrings.bytes⟩⟩ : ByteArray).size = 39 := whirSkel_lengths.2.2.2.1
  have hShstrSz : (⟨⟨whirSkelSectionStrings.bytes⟩⟩ : ByteArray).size = 79 := whirSkel_lengths.2.2.2.2.1
  have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
  have hSymsSz : whirSkelSymsVal.toArray.size = 5 := rfl
  have hLayout : ELF.layoutK L 65440
      ⟨whirSkelHdrVal,
       #[⟨whirSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
         ⟨whirSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
         ⟨whirSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
         ⟨whirSkelSh3, ".note.ixcc".toUTF8, ⟨⟨whirSkelNote⟩⟩⟩,
         ⟨whirSkelSh4, ".symtab".toUTF8, ⟨⟨whirSkelSymtab⟩⟩⟩,
         ⟨whirSkelSh5, ".strtab".toUTF8, ⟨⟨whirSkelStrings.bytes⟩⟩⟩,
         ⟨whirSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
         ⟨whirSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
         ⟨whirSkelSh8, ".shstrtab".toUTF8, ⟨⟨whirSkelSectionStrings.bytes⟩⟩⟩],
       ⟨⟨tx⟩⟩, whirSkelSymsVal.toArray, #[], whirSkelNoteVal, .ixir2 whirClaimRoot.hash, some ⟨⟨ro⟩⟩⟩ = true := by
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
    simp only [whirSkelHdrVal, whirSkelSh0, whirSkelSh1, whirSkelSh2, whirSkelSh3, whirSkelSh4, whirSkelSh5, whirSkelSh6, whirSkelSh7, whirSkelSh8,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      Option.map_some, beq_self_eq_true]
    repeat (first | apply And.intro | decide)
  have hMatch0 : (mkWhirWorkerObjParam tx ro).encoded.blockOffsets[(mkWhirWorkerObjParam tx ro).entryBlock.toNat]? = some 0 := rfl
  have hSym2 : whirSkelSymsVal.toArray[2]? = some ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 21940⟩ := rfl
  unfold ELF.checkViewK ELF.relocationBoundsK
  rw [hMatch0, hSym2]
  dsimp only
  rw [hLayout, hExpOk, hRoExpOk]
  unfold ELF.expectedSymbols ELF.entryMeaning ELF.exportMeaning ELF.rodataMeaning
  simp only [mkWhirWorkerObjParam, hValidName, hTxEq, hRoEq, hTxSz,
    whirSkelSymsVal, ELF.symbolMeaning, ELF.expectedProvenance, whirWorkerProvenance,
    List.map_cons, List.map_nil, List.all_nil,
    List.cons_append, List.nil_append,
    whirArray_mk_toList, beq_self_eq_true, Bool.true_and, Bool.and_true]
  decide

private theorem whirCheckK_param_eq (tx ro : List UInt8) (htx : tx.length = 21940) (hro : ro.length = 42496) :
    ELF.checkK (mkWhirWorkerObjParam tx ro) ⟨⟨whirElfObjParam tx ro⟩⟩ = true := by
  have hLen := whirElfObjParam_len tx ro htx hro
  have ⟨hWin, hDrop, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := whirElfObjParam_slices tx ro htx hro
  exact whirCheckK_of_slices (whirElfObjParam tx ro) tx ro hLen htx hro hWin hDrop hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8

private theorem whirWorkerObjBytes_eq_param :
    whirWorkerObjBytes = ⟨⟨whirElfObjParam whirWorkerTextList whirRodataList⟩⟩ := by
  have hW : ELF.writeK whirWorkerObjInput = .ok (whirElfObjParam whirWorkerTextList whirRodataList) := by
    rw [whirWorkerObjInput_eq_param]
    exact whirWriteK_param_eq whirWorkerTextList whirRodataList whirWorkerTextList_length whirRodataList_length
  exact congrArg (fun x => (⟨⟨unwrapWriteK x⟩⟩ : ByteArray)) hW

private theorem whirWorkerObj_checkK :
    ELF.checkK whirWorkerObjInput whirWorkerObjBytes = true := by
  rw [whirWorkerObjInput_eq_param, whirWorkerObjBytes_eq_param]
  exact whirCheckK_param_eq whirWorkerTextList whirRodataList whirWorkerTextList_length whirRodataList_length

/-- **Theorem 1 (`whirProverElf_valid`):**
On the emitted 64 B-`B2M16`-provenance `cryptix-whir-prover` ELF64 worker object & standalone
`ProverShell` configurations:
1. `ELF.checkK` (`ELFCheckK`) succeeds (`= true`);
2. `ELF.check` (`ELFValidate`) succeeds (`= true`) and yields `ELF.Valid`;
3. `ELFRead.parse` succeeds (`isSome = true`) with exact 64-byte `B2M16` `Provenance.ixir2`
   and strictly read-only `.rodata` (`SHT_PROGBITS`, `SHF_ALLOC` non-writable non-executable, `42,496 B`);
4. BOTH KAT (`katMode = true`) and live OS-entropy (`katMode = false`) `ProverShell` layouts pass
   `ProverShellConfig.check = true` and every emitted `EmittedWhirProverElf katMode` carries a
   verified static `ELF64` `Shell.Valid` certificate with W^X disjoint segments. -/
theorem whirProverElf_valid :
    ELF.checkK whirWorkerObjInput whirWorkerObjBytes = true ∧
    ELF.check whirWorkerObjInput whirWorkerObjBytes = true ∧
    ELF.Valid whirWorkerObjInput whirWorkerObjBytes ∧
    (ELFRead.parse whirWorkerObjBytes).isSome = true ∧
    (∃ view, ELFRead.parse whirWorkerObjBytes = some view ∧
      view.provenance = .ixir2 whirClaimRoot.hash ∧
      whirClaimRoot.hash.size = 64 ∧
      view.rodata = some whirRodata) ∧
    (∀ katMode : Bool, (whirProverConfig katMode).check = true) := by
  have hCheckK : ELF.checkK whirWorkerObjInput whirWorkerObjBytes = true := whirWorkerObj_checkK
  have hCheck : ELF.check whirWorkerObjInput whirWorkerObjBytes = true := by
    rwa [ELF.checkK_eq] at hCheckK
  have hValid : ELF.Valid whirWorkerObjInput whirWorkerObjBytes :=
    ELF.check_sound hCheck
  obtain ⟨view, hParse, hFields⟩ := hValid
  refine ⟨hCheckK, hCheck, ⟨view, hParse, hFields⟩, by rw [hParse]; rfl,
    ⟨view, hParse, hFields.provenance, whirClaimRoot_size, hFields.rodata⟩,
    whirProverConfig_check⟩

/-- **Theorem 2 (`whirProverElf_seccomp_confined`):**
Binds BOTH the deterministic KAT (`katMode = true`) and live OS-entropy (`katMode = false`)
`cryptix-whir-prover` `ProverShell` configurations to the complete machine-checked seccomp
confinement, pre-seccomp entropy hygiene, 64 B seed zeroize-on-exit, arena disjointness, and
persistent sense-reversing barrier-liveness suite:
1. `whirProverConfig_check`: segment & arena admissibility (`2 MiB` RW shared arena at
   `0x0180_0000_0000`, 4 guarded thread stacks/heaps);
2. `proverSeccompBpf_sound` + `proverSeccompFilter_decode`: universal cBPF soundness allowing
   strictly `ProverSeccompAllowed` and killing everything else (`SECCOMP_RET_KILL_PROCESS`);
3. `proverShell_postSeccomp_closed`: post-seccomp CFG (`b ≥ PB.args`) cannot escape back to
   pre-seccomp blocks;
4. `proverShell_getrandom_strictly_pre_seccomp`: `getrandom(318)` sits strictly before
   `prctl`/`seccomp`, and KAT mode emits zero entropy syscalls;
5. `proverShell_seedMix_pre_seccomp_and_auxv_fail_closed`: in-place `BLAKE2b-512("ix/v7zk/seedmix\0")`
   executes strictly pre-seccomp and missing `AT_RANDOM` / failed `getrandom` fail closed to exit 78;
6. `proverShell_seed_zeroized_on_exit`: 11-step `ByteEval.run` unconditionally wipes all 64 seed
   bytes `[ctrlBase + 48 .. +112)` to `0` on every exit path while preserving exit code `rdi`;
7. `proverSeccompBpf_kills_getrandom` & `proverSeccompBpf_kills_openat`;
8. `proverSharedArena_disjoint` & `barrier_no_deadlock_progress`. -/
theorem whirProverElf_seccomp_confined (katMode : Bool)
    (s : ProverShellSpec) (hCfg : s.config = whirProverConfig katMode) :
    (whirProverConfig katMode).check = true ∧
    (Exe.CallSpec.BpfProgram.decode proverSeccompFilter = some proverSeccompBpf ∧
      ∀ inp, evalSeccomp proverSeccompBpf inp =
        if ProverSeccompAllowed inp then some Exe.CallSpec.seccompRetAllow
        else some Exe.CallSpec.seccompRetKillProcess) ∧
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
    (∀ i < (whirProverConfig katMode).layout.maxThreads,
      (IxCC.Sys.Thread.Region.ofSegment (proverSharedArenaSegment (whirProverConfig katMode))).disjoint
        (proverWorkerRegion (whirProverConfig katMode) i)) ∧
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
  have hDisj := proverSharedArena_disjoint (whirProverConfig katMode) (whirProverConfig_check katMode)
  refine ⟨whirProverConfig_check katMode,
    ⟨proverSeccompFilter_decode, proverSeccompBpf_sound⟩,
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

/-- **Theorem 3 (`whirProverElf_avx512_certified`):**
Certifies BOTH embedded AVX-512 leaf kernels inside `whirWorkerTextList`:
1. **Verbatim byte-exact embedding** of `blake2b512_compress_8way_zmm.emitList` at
   `whirBlake2bLeafOff = 3` and `goldilocks_butterfly_8way_zmm.emitList` at
   `whirGoldilocksLeafOff = 8883` inside `whirWorkerTextList`;
2. **Functional cryptographic & NTT soundness:** binds directly to `blake2bG8Way_sound`
   (8-way RFC 7693 BLAKE2b-512 quarter-round `mix`) and `goldilocks_butterfly_8way_sound`
   (8-way Goldilocks NTT butterfly modulo `p = 2^64 - 2^32 + 1`);
3. **ABI & binary hygiene:** BOTH kernels satisfy `leafKernel_ends_vzeroupper_ret`,
   `leafKernel_preserves_callee_saved`, `leafKernel_no_denied_control`, and
   `crypto_ntt_leafKernels_zero_hwfp` (strictly ZERO HW FP instructions!). -/
theorem whirProverElf_avx512_certified :
    ((whirWorkerTextList.drop whirBlake2bLeafOff).take blake2b512_compress_8way_zmm.emitList.length =
      blake2b512_compress_8way_zmm.emitList) ∧
    ((whirWorkerTextList.drop whirGoldilocksLeafOff).take goldilocks_butterfly_8way_zmm.emitList.length =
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
  obtain ⟨tail, hDecomp⟩ := whirWorkerTextList_decomp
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
  · rw [whirBlake2bLeafOff_eq, hDecomp]
    have hPre : ([0x31, 0xC0, 0xC3] : List UInt8).length = 3 := rfl
    have hSeg := drop_take_seg [0x31, 0xC0, 0xC3] blake2b512_compress_8way_zmm.emitList
      (goldilocks_butterfly_8way_zmm.emitList ++ tail) 3 blake2b512_compress_8way_zmm.emitList.length hPre rfl
    simp only [List.append_assoc] at hSeg ⊢
    exact hSeg
  · rw [whirGoldilocksLeafOff_eq, hDecomp]
    have hPre : ([0x31, 0xC0, 0xC3] ++ blake2b512_compress_8way_zmm.emitList).length = 8883 := by
      simp [blake2bLeaf_emitList_length]
    have hSeg := drop_take_seg ([0x31, 0xC0, 0xC3] ++ blake2b512_compress_8way_zmm.emitList)
      goldilocks_butterfly_8way_zmm.emitList tail 8883 goldilocks_butterfly_8way_zmm.emitList.length hPre rfl
    exact hSeg

private theorem encodeUnifiedBodyV1_size_lt_whir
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

/-- **Theorem 4 (`whirProverElf_trailer_integrity`):**
For ANY emitted `cryptix-whir-prover` executable `e : EmittedWhirProverElf katMode`
(both KAT `mode = 1` and OS-entropy `mode = 0`), proves the complete red-team hardened
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` integrity contract:
1. Exact core prefix recovery (`Exe.Cert.zeroShdr (extract 0 coreBytes.size) = coreBytes`);
2. Strict `0xCC` (`INT3`) RX page-tail trap sled (`[coreBytes.size, alignUp coreBytes.size 4096)`);
3. Exact `.ix.cert` trailer payload placement (`e.e909Bytes`);
4. Lossless `BinaryCert.decodeUnifiedV1 e.e909Bytes = .ok e.unifiedCert`;
5. Exact 64-byte `B2M16` commitment binding `zeroShdr e.coreBytes`,
   `publicPropertyClaim = whirClaimRoot`, `fpContract = .noHwFp` (`0x00`),
   and `seccompEnabled = true`! -/
theorem whirProverElf_trailer_integrity {katMode : Bool} (e : EmittedWhirProverElf katMode) :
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
    e.unifiedCert.payload.publicPropertyClaim = whirClaimRoot ∧
    e.unifiedCert.payload.fpContract = .noHwFp ∧
    e.unifiedCert.payload.fpContract.toUInt8 = 0x00 ∧
    e.unifiedCert.payload.bounds.seccompEnabled = true := by
  have hChk := Exe.Cert.checkTrailer_attachTrailer e.hTrailer
  have hBodyLt : (encodeUnifiedBodyV1 (mkWhirUnifiedCert e.coreBytes).payload).size < u64Limit :=
    encodeUnifiedBodyV1_size_lt_whir
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes))
      whirClaimRoot
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _)
      whirClaimRoot_size
      whirIsaFeatureMask
      (UInt64.ofNat (whirProverConfig true).layout.stack)
      whirAllowedSyscallMask
  have hRt := decodeUnifiedV1_encodeUnifiedV1 (mkWhirUnifiedCert e.coreBytes)
    (mkWhirUnifiedCert_wf e.coreBytes) hBodyLt
  refine ⟨Exe.Cert.checkTrailer_core_eq hChk, Exe.Cert.checkTrailer_sled_int3 hChk,
    (Exe.Cert.checkTrailer_payload_eq hChk).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.hE909Def, e.hCertDef]; exact hRt
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; exact IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl

end IxCC.X86.Exe.Thread.WhirProverElf
