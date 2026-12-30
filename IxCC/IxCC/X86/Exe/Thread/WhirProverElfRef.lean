/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.Crypto.B2M16
import IxMP.Field.Goldilocks
import IxMP.Field.Fp5

/-!
# `IxCC.X86.Exe.Thread.WhirProverElfRef`: Pure-Lean WHIR Reference Prover/Verifier & `.rodata`

Sections 1–2 factored out of `WhirProverElf` (keeping the exact `IxCC.X86.Exe.Thread.WhirProverElf`
namespace) with zero `ProverShell` / `LeafKernel` dependency.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Thread.WhirProverElf

open IxCC.Crypto.B2M16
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


end IxCC.X86.Exe.Thread.WhirProverElf
