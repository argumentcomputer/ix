/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.Crypto.B2M16
import IxMP.Field.Goldilocks
import IxMP.Field.Fp5

/-!
# `IxCC.X86.Exe.Thread.FriProverElfRef`: Pure-Lean FRI Reference Prover/Verifier & `.rodata`

Sections 1–2 factored out of `FriProverElf` (keeping the exact `IxCC.X86.Exe.Thread.FriProverElf`
namespace) with zero `ProverShell` / `LeafKernel` dependency.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Thread.FriProverElf

open IxCC.Crypto.B2M16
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

private theorem powersU64_go_size (g : UInt64) :
    ∀ (k : Nat) (cur : UInt64) (acc : Array UInt64), (powersU64.go g k cur acc).size = acc.size + k
  | 0, _, acc => by simp [powersU64.go]
  | k + 1, cur, acc => by
      simp only [powersU64.go, powersU64_go_size, Array.size_push]; omega

private theorem powersU64_size (g : UInt64) (n : Nat) : (powersU64 g n).size = n := by
  simp [powersU64, powersU64_go_size]

private def twiddlesU64Of (rounds : Nat) (mk : Nat → List UInt64) : List UInt64 :=
  ((List.range rounds).flatMap mk) ++ [0]

private theorem fwdTwiddlesU64Of_length (mk : Nat → List UInt64) (h : ∀ s, (mk s).length = 1 <<< s) :
    (twiddlesU64Of 8 mk).length = 256 := by
  unfold twiddlesU64Of
  rw [List.length_append, List.length_singleton, List.length_flatMap]
  have hm : (List.range 8).map (fun s => (mk s).length) = (List.range 8).map (fun s => 1 <<< s) := by
    apply List.map_congr_left; intro s _; exact h s
  rw [hm]
  decide

private theorem invTwiddlesU64Of_length (mk : Nat → List UInt64) (h : ∀ s, (mk s).length = 1 <<< s) :
    (twiddlesU64Of 4 mk).length = 16 := by
  unfold twiddlesU64Of
  rw [List.length_append, List.length_singleton, List.length_flatMap]
  have hm : (List.range 4).map (fun s => (mk s).length) = (List.range 4).map (fun s => 1 <<< s) := by
    apply List.map_congr_left; intro s _; exact h s
  rw [hm]
  decide

private def fwdTwiddlesU64 : List UInt64 :=
  twiddlesU64Of 8 fun s => (powersU64 (twoAdicGen (s + 1)) (1 <<< s)).toList

private theorem fwdTwiddlesU64_length : fwdTwiddlesU64.length = 256 :=
  fwdTwiddlesU64Of_length _ fun s => by rw [Array.length_toList, powersU64_size]

private def invTwiddlesU64 : List UInt64 :=
  twiddlesU64Of 4 fun s => (powersU64 (twoAdicInvGen (s + 1)) (1 <<< s)).toList

private theorem invTwiddlesU64_length : invTwiddlesU64.length = 16 :=
  invTwiddlesU64Of_length _ fun s => by rw [Array.length_toList, powersU64_size]

private def friRodataListOf (polys : List UInt8) (z0 z1 : Fp5)
    (glC zet sh om omInv fwd inv : List UInt8)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 : Digest64) : List UInt8 :=
  polys ++ fp5LEList z0 ++ fp5LEList z1 ++ List.replicate 48 0 ++
  glC ++ zet ++ sh ++ om ++ omInv ++ fwd ++ inv ++
  digestLEList d0 ++ digestLEList d1 ++ digestLEList d2 ++ digestLEList d3 ++
  digestLEList d4 ++ digestLEList d5 ++ digestLEList d6 ++ digestLEList d7 ++
  digestLEList d8 ++ digestLEList d9 ++ digestLEList d10 ++ digestLEList d11 ++
  digestLEList d12

/-- Pure-list `.rodata` image (`8,128` bytes, 64-byte aligned) mapped `PF_R` at `0x0800_0000`. -/
def friRodataList : List UInt8 :=
  friRodataListOf
    (friBasePolyCoeffs.toList.flatMap fun col => listU64LE col.toList)
    friOpenZ0 friOpenZ1
    (listU64LE [friEps64, friP64, 0xFFFFFFFFFFFFFFFF, friInvNeg2, friInv16, friCosetShift, 0, 0])
    (listU64LE [1, Fp5.W1.val, Fp5.W2.val, Fp5.W3.val, Fp5.W4.val, 0, 0, 0])
    (listU64LE (powersU64 friCosetShift 32).toList)
    (listU64LE (powersU64 (twoAdicGen 8) 256).toList)
    (listU64LE (powersU64 (twoAdicInvGen 8) 256).toList)
    (listU64LE fwdTwiddlesU64)
    (listU64LE invTwiddlesU64)
    iv
    (initStateOfPers persV7MerkleLeaf)
    (initStateOfPers persV7MerkleCompress)
    (initStateOfPers persV7AbsorbSingle)
    (initStateOfPers persV7SqueezeSingle)
    (initStateOfPers persV7ZkMerkleLeaf)
    (initStateOfPers persV7ZkMerkleComp)
    (initStateOfPers persV7ZkAbsorbSingle)
    (initStateOfPers persV7ZkSqueezeSingle)
    (initState 64 64 ByteArray.empty persV7ZkCsprng)
    (initState 64 32 ByteArray.empty persV7ZkSalt)
    friChalInitStateV7
    friChalInitStateV7Zk

/-- Strictly read-only `.rodata` `ByteArray` (`8,128` B) mapped `PF_R` at `0x0800_0000`. -/
def friRodata : ByteArray := ⟨⟨friRodataList⟩⟩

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

private theorem friRodataListOf_length (polys : List UInt8) (z0 z1 : Fp5)
    (glC zet sh om omInv fwd inv : List UInt8)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 : Digest64)
    (hp : polys.length = 512) (hg : glC.length = 64) (hz : zet.length = 64)
    (hs : sh.length = 256) (ho : om.length = 2048) (hoi : omInv.length = 2048)
    (hf : fwd.length = 2048) (hi : inv.length = 128) :
    (friRodataListOf polys z0 z1 glC zet sh om omInv fwd inv
      d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12).length = roTotalBytes := by
  unfold friRodataListOf roTotalBytes
  simp only [List.length_append, List.length_replicate, hp, hg, hz, hs, ho, hoi, hf, hi,
    fp5LEList_length, digestLEList_length]

private theorem friBasePolyCoeffs_flatLen :
    (friBasePolyCoeffs.toList.flatMap fun col => listU64LE col.toList).length = 512 := by
  have hOuter : friBasePolyCoeffs.toList.length = 4 := by
    rw [Array.length_toList]; simp [friBasePolyCoeffs, friWidth]
  have hInner : ∀ col ∈ friBasePolyCoeffs.toList, (listU64LE col.toList).length = 128 := by
    intro col hmem
    rw [listU64LE_length, Array.length_toList]
    have hSz : col.size = 16 := by
      unfold friBasePolyCoeffs at hmem
      rw [Array.mem_toList_iff] at hmem
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hmem
      simp [friLogBaseDeg]
    omega
  rw [flatMap_const_length _ _ 128 hInner, hOuter]

theorem friRodata_size : friRodata.size = roTotalBytes := by
  change friRodataList.length = roTotalBytes
  unfold friRodataList
  exact friRodataListOf_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    friBasePolyCoeffs_flatLen
    (by rw [listU64LE_length]; rfl)
    (by rw [listU64LE_length]; rfl)
    (by rw [listU64LE_length, Array.length_toList, powersU64_size])
    (by rw [listU64LE_length, Array.length_toList, powersU64_size])
    (by rw [listU64LE_length, Array.length_toList, powersU64_size])
    (by rw [listU64LE_length, fwdTwiddlesU64_length])
    (by rw [listU64LE_length, invTwiddlesU64_length])


end IxCC.X86.Exe.Thread.FriProverElf
