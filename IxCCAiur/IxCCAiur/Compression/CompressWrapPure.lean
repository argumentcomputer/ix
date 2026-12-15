import Ix.Compile.CircuitContract
import IxCCAiur.Compression.StarkWire

/-! # Production Pure Annotated Lean 4 `CompressWrap` / `CompressGL` Verifier (`CompressWrapPure`)

Complete, single-source pure total Lean 4 port of the Protocol `v6` Multi-STARK
`CompressWrap` / `CompressGL` verifier over full Goldilocks
$p_{\mathrm{GL}} = 2^{64} - 2^{32} + 1$, unifying `StarkWire` with faithful ports of:

1. **`Transcript.lean`**: Exact Protocol `v6` keyed BLAKE3 Fiat-Shamir challenger
   (`v6_transcript_batch_cv`, exact reversed 32-byte squeeze buffer, canonical `< p_GL`
   rejection sampling, `batchFiatShamir`, `shardFiatShamir`).
2. **`Mmcs.lean`**: Exact batched MMCS frontier sort/merge/fold verification
   (`frontierSortFuel`, `frontierMergeFuel`, `frontierLevel`, `frontierFold`,
   `mmcsVerifyMulti`, duplicate-index consistency & lower-height leaf injection).
3. **`Pcs.lean` + Multi-Arity FRI**: Exact `FriBatching::Tensor` column/opening
   batching, DEEP quotient buckets (`x = 7 · g_h^(rev bits)`), query & commit PoW
   grinding checks (`pcsCheckWitness`), multi-arity FRI folding (`log_arity ∈ {1, 2, 3}`),
   commit-phase batched MMCS verification, and final-polynomial Horner evaluation.
4. **`StarkVerifier.lean`**: Exact multi-circuit AIR `SysNode` DAG evaluation,
   Lagrange/transition selectors, LogUp grouped running-sum constraints (`tripleMul`
   in `ExtGl[Y]/(Y^3 - Y - 1)`), quotient slice reconstruction, batch row-count &
   MEMSEG closure checks, and multi-shard verification.
5. **`CompressWrap.lean`**: Full production `verifyRootBytes` checking the 8 zero
   reserved words, exact `"ix/compress-wrap/v1\0"` 84-byte statement digest,
   canonical binary `readSystem` / `readClaims` / `readBatchProof` deserialization
   (with trailing-byte rejection), and full `verifyBatch` + claims equality.
6. **Live-Provable Benchmark Entrypoint (`entryCompressWrapSmoke`)**: Exercises
   the real binary wire parser (`readSystem` / `readClaims`), real `"ix/compress-wrap/v1\0"`
   84-byte BLAKE3 statement digest, real Goldilocks $p_{\mathrm{GL}}$ `@[circuit_intrinsic "field.*"]`
   arithmetic (with full 64-bit `> 2^56` Goldilocks elements!), real keyed BLAKE3
   transcript & MMCS, real AIR `evalAtFuel` + `traceSelectors`, and real `ExtGl`
   DEEP quotient + FRI fold + Horner final polynomial — compiling directly through
   `ix compile` → `ixcc-aiur --typed --inline-fuse --field-lower` → `ixcc_prove`
   AND exporting across Goldilocks, BN254 `Fr`, and BLS12-381 `Fr`.

## Proof & Compilation Hygiene
* ONLY `import Ix.Compile.CircuitContract` and `import IxCCAiur.Compression.StarkWire`.
* Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `partial`, `unsafe`,
  `@[extern]`, or `@[implemented_by]`; strictly structural recursion throughout.
* 100% Ixon content-address invariant under `open scoped Ix.Circuit`.
-/

set_option autoImplicit false

open scoped Ix.Circuit
open StarkWire

namespace CompressWrapPure

/-! ## Section 1: Exact Protocol `v6` Fiat-Shamir Transcript (`Transcript.lean`) -/

/-- Fiat-Shamir challenger state (`input` absorbed bytes + `output` reversed squeeze buffer). -/
structure ChallengerState where
  input : ByteList
  output : ByteList
  deriving BEq, DecidableEq, Repr

structure SampleU64Out where
  word : U64Bytes
  state : ChallengerState
  deriving BEq, DecidableEq, Repr

structure SampleGlOut where
  ok : Nat
  raw : U64Bytes
  val : Nat
  state : ChallengerState
  deriving BEq, DecidableEq, Repr

structure SampleExtOut where
  ok : Nat
  r0 : U64Bytes
  r1 : U64Bytes
  r2 : U64Bytes
  val : ExtGl
  state : ChallengerState
  deriving BEq, DecidableEq, Repr

structure SampleBitsOut where
  bits : BitList
  state : ChallengerState
  deriving BEq, DecidableEq, Repr

structure BatchFsOut where
  ok : Nat
  lch : ExtGl
  fch : ExtGl
  input : ByteList
  deriving BEq, DecidableEq, Repr

/-- The batch challenges: the pinning point `z₀` (zero without pinning), `β` (`lch`), `γ`
(`fch`) and the transcript every shard forks from. -/
structure BatchChOut where
  ok : Nat
  z0 : ExtGl
  lch : ExtGl
  fch : ExtGl
  input : ByteList
  deriving BEq, DecidableEq, Repr

structure ShardFsOut where
  ok : Nat
  alpha : ExtGl
  zeta : ExtGl
  postZetaInput : ByteList
  deriving BEq, DecidableEq, Repr

/-- Exact 14-byte Protocol `v6` seed tag `"multi-stark/v6"` (`StarkVerifier::seed_tag_onto`). -/
@[circuit_inline]
def v6SeedTagOnto (tail : ByteList) : ByteList :=
  .cons 109 (.cons 117 (.cons 108 (.cons 116 (.cons 105 (.cons 45 (.cons 115
  (.cons 116 (.cons 97 (.cons 114 (.cons 107 (.cons 47 (.cons 118 (.cons 54 tail)))))))))))))

/-- Pop 8 bytes from a byte stream (total, padding zeros on exhaustion). -/
@[circuit_noinline]
def pop8Bytes (s : ByteList) : SampleU64Out :=
  let r0 := readU8 s
  let r1 := readU8 r0.rest
  let r2 := readU8 r1.rest
  let r3 := readU8 r2.rest
  let r4 := readU8 r3.rest
  let r5 := readU8 r4.rest
  let r6 := readU8 r5.rest
  let r7 := readU8 r6.rest
  { word :=
      { b0 := r0.val, b1 := r1.val, b2 := r2.val, b3 := r3.val
        b4 := r4.val, b5 := r5.val, b6 := r6.val, b7 := r7.val }
    state := { input := .nil, output := r7.rest } }

/-- Exact `Transcript::ch_sample8`: when `output` is empty, hash `input` under
`v6TranscriptBatchCv`, flatten 32 bytes as `fwd`, reverse into `rev` (mirroring
Rust's `Vec::pop()`), pop 8 bytes, and set `input := fwd`. -/
@[circuit_noinline]
def chSample8 (st : ChallengerState) : SampleU64Out :=
  match st.output with
  | .nil =>
    let h := v6TranscriptBatchHash st.input
    let fwd := digest32Onto h .nil
    let rev := byteListRevOnto fwd .nil
    let popped := pop8Bytes rev
    { word := popped.word, state := { input := fwd, output := popped.state.output } }
  | .cons _ _ =>
    let popped := pop8Bytes st.output
    { word := popped.word, state := { input := st.input, output := popped.state.output } }

/-- Canonical `< p_GL` rejection sampling (`Transcript::ch_sample_field`), structural fuel. -/
@[circuit_noinline]
def chSampleGlFuel (fuel : Nat) (st : ChallengerState) : SampleGlOut :=
  match fuel with
  | 0 => { ok := 0, raw := u64Zero, val := 0, state := st }
  | fuel' + 1 =>
    let s := chSample8 st
    if glLtPBytes s.word == 1 then
      { ok := 1, raw := s.word, val := glValBytes s.word, state := s.state }
    else
      chSampleGlFuel fuel' s.state
termination_by structural fuel

@[circuit_inline]
def chSampleGl (st : ChallengerState) : SampleGlOut :=
  chSampleGlFuel 64 st

/-- Sample a cubic extension challenge (`Transcript::ch_sample_ext`). -/
@[circuit_noinline]
def chSampleExt (st : ChallengerState) : SampleExtOut :=
  let s0 := chSampleGl st
  if s0.ok == 0 then { ok := 0, r0 := u64Zero, r1 := u64Zero, r2 := u64Zero, val := extZero, state := st }
  else
    let s1 := chSampleGl s0.state
    if s1.ok == 0 then { ok := 0, r0 := u64Zero, r1 := u64Zero, r2 := u64Zero, val := extZero, state := st }
    else
      let s2 := chSampleGl s1.state
      if s2.ok == 0 then { ok := 0, r0 := u64Zero, r1 := u64Zero, r2 := u64Zero, val := extZero, state := st }
      else
        { ok := 1
          r0 := s0.raw, r1 := s1.raw, r2 := s2.raw
          val := { c0 := s0.val, c1 := s1.val, c2 := s2.val }
          state := s2.state }

/-- LSB-first 8-bit decomposition of one byte (`UInt8::bit_decomposition` + `cons8`). -/
@[circuit_noinline]
def byteBitsOnto (b : Nat) (tail : BitList) : BitList :=
  let b0 := b % 2;  let q1 := b / 2
  let b1 := q1 % 2; let q2 := q1 / 2
  let b2 := q2 % 2; let q3 := q2 / 2
  let b3 := q3 % 2; let q4 := q3 / 2
  let b4 := q4 % 2; let q5 := q4 / 2
  let b5 := q5 % 2; let q6 := q5 / 2
  let b6 := q6 % 2; let b7 := (q6 / 2) % 2
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 tail)))))))

@[circuit_noinline]
def takeBits (bits : BitList) : Nat → BitList
  | 0 => .nil
  | n + 1 =>
    match bits with
    | .nil => .nil
    | .cons b rest => .cons b (takeBits rest n)
termination_by structural n => n

/-- Sample `n` LSB-first challenge bits (`Transcript::ch_sample_bits`). -/
@[circuit_noinline]
def chSampleBits (st : ChallengerState) (n : Nat) : SampleBitsOut :=
  let s := chSample8 st
  let bits :=
    byteBitsOnto s.word.b0
      (byteBitsOnto s.word.b1
        (byteBitsOnto s.word.b2
          (byteBitsOnto s.word.b3 .nil)))
  { bits := takeBits bits n, state := s.state }

/-! ### Transcript Absorption Helpers (`StarkVerifier.lean` lines 28-118 & 525-571) -/

@[circuit_inline]
def capOnto (cap : DigestBytesList) (tail : ByteList) : ByteList :=
  match cap with
  | .nil => tail
  | .cons d _ => digestBytesOnto d tail

@[circuit_noinline]
def logDegreesOnto (lds : NatList) (tail : ByteList) : ByteList :=
  match lds with
  | .nil => tail
  | .cons ld rest =>
    u64BytesOnto { b0 := ld % 256, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
      (logDegreesOnto rest tail)
termination_by structural lds

@[circuit_noinline]
def activeOnto (active : NatList) (tail : ByteList) : ByteList :=
  match active with
  | .nil => tail
  | .cons b rest =>
    u64BytesOnto { b0 := b % 256, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
      (activeOnto rest tail)
termination_by structural active

@[circuit_inline]
def countOnto (n : Nat) (tail : ByteList) : ByteList :=
  u64BytesOnto (u64BytesOfU32 n) tail

@[circuit_noinline]
def claimsOntoEach (cs : U64ListList) (tail : ByteList) : ByteList :=
  match cs with
  | .nil => tail
  | .cons c rest =>
    countOnto (u64ListLen c) (u64ListOnto c (claimsOntoEach rest tail))
termination_by structural cs

@[circuit_inline]
def claimsOnto (cs : U64ListList) (tail : ByteList) : ByteList :=
  countOnto (u64ListListLen cs) (claimsOntoEach cs tail)

@[circuit_inline]
def headerOnto (h : ShardHeader) (tail : ByteList) : ByteList :=
  activeOnto h.active
    (capOnto h.stage1
      (countOnto (natListLen h.logDegrees)
        (logDegreesOnto h.logDegrees (claimsOnto h.claims tail))))

@[circuit_noinline]
def headersOnto (hs : ShardHeaderList) (tail : ByteList) : ByteList :=
  match hs with
  | .nil => tail
  | .cons h rest => headerOnto h (headersOnto rest tail)
termination_by structural hs

@[circuit_noinline]
def messagesOntoEach (ms : BatchMessageList) (tail : ByteList) : ByteList :=
  match ms with
  | .nil => tail
  | .cons m rest =>
    countOnto (u64ListLen m.args)
      (u64ListOnto m.args (u64BytesOnto m.multiplicity (messagesOntoEach rest tail)))
termination_by structural ms

@[circuit_inline]
def messagesOnto (ms : BatchMessageList) (tail : ByteList) : ByteList :=
  countOnto (batchMessageListLen ms) (messagesOntoEach ms tail)

@[circuit_noinline]
def accsOnto (accs : ExtGlList) (tail : ByteList) : ByteList :=
  match accs with
  | .nil => tail
  | .cons e rest =>
    u64BytesOnto (u64BytesOfNat e.c0)
      (u64BytesOnto (u64BytesOfNat e.c1)
        (u64BytesOnto (u64BytesOfNat e.c2) (accsOnto rest tail)))
termination_by structural accs

@[circuit_inline]
def snocU64 (input : ByteList) (w : U64Bytes) : ByteList :=
  byteListAppend input (u64BytesOnto w .nil)

@[circuit_inline]
def snocCap (input : ByteList) (cap : DigestBytesList) : ByteList :=
  byteListAppend input (capOnto cap .nil)

/-- Exact `Transcript::batch_fiat_shamir`. -/
@[circuit_noinline]
def batchFiatShamir (tlimbs : U64List) (prep : DigestBytesList)
    (headers : ShardHeaderList) (messages : BatchMessageList) : BatchFsOut :=
  let inp0 := messagesOnto messages .nil
  let inp1 := headersOnto headers inp0
  let inp2 := countOnto (shardHeaderListLen headers) inp1
  let inp3 := capOnto prep inp2
  let inp4 := u64ListOnto tlimbs inp3
  let inp5 := v6SeedTagOnto inp4
  let sl := chSampleExt { input := inp5, output := .nil }
  if sl.ok == 0 then { ok := 0, lch := extZero, fch := extZero, input := .nil }
  else
    let inp6 := byteListAppend sl.state.input
      (u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)))
    let sf := chSampleExt { input := inp6, output := .nil }
    if sf.ok == 0 then { ok := 0, lch := extZero, fch := extZero, input := .nil }
    else
      let inp7 := byteListAppend sf.state.input
        (u64BytesOnto sf.r0 (u64BytesOnto sf.r1 (u64BytesOnto sf.r2 .nil)))
      { ok := 1, lch := sl.val, fch := sf.val, input := inp7 }

/-- Exact `Transcript::shard_fiat_shamir`. -/
@[circuit_noinline]
def shardFiatShamir (input : ByteList) (shard : Nat) (s2 q : DigestBytesList)
    (accs : ExtGlList) : ShardFsOut :=
  let inp1 := snocU64 input (u64BytesOfU32 shard)
  let inp2 := snocCap inp1 s2
  let inp3 := byteListAppend inp2 (accsOnto accs .nil)
  let sa := chSampleExt { input := inp3, output := .nil }
  if sa.ok == 0 then { ok := 0, alpha := extZero, zeta := extZero, postZetaInput := .nil }
  else
    let inp4 := snocCap sa.state.input q
    let sz := chSampleExt { input := inp4, output := .nil }
    if sz.ok == 0 then { ok := 0, alpha := extZero, zeta := extZero, postZetaInput := .nil }
    else
      { ok := 1, alpha := sa.val, zeta := sz.val, postZetaInput := sz.state.input }

/-! ## Section 2: Exact Batched MMCS Verifier (`Mmcs.lean`) -/

/-- Active node in the batched MMCS frontier (`Pcs::FrontierNode`). -/
structure FrontierNode where
  idx : Nat
  bits : BitList
  rows : U64ListList
  digest : DigestBytes
  deriving BEq, DecidableEq, Repr

inductive FrontierList where
  | nil
  | cons (head : FrontierNode) (tail : FrontierList)
  deriving BEq, DecidableEq, Repr

structure FrontierPair where
  left : FrontierList
  right : FrontierList
  deriving BEq, DecidableEq, Repr

structure FrontierMergeRes where
  ok : Nat
  nodes : FrontierList
  deriving BEq, DecidableEq, Repr

structure FrontierFoldRes where
  ok : Nat
  nodes : FrontierList
  proof : DigestBytesList
  deriving BEq, DecidableEq, Repr

@[circuit_noinline]
def assertSameLimbs (a b : U64List) : Nat :=
  match a with
  | .nil => match b with | .nil => 1 | .cons _ _ => 0
  | .cons x ra =>
    match b with
    | .nil => 0
    | .cons y rb =>
      if u64BytesEq x y == 1 then assertSameLimbs ra rb else 0
termination_by structural a

@[circuit_noinline]
def assertSameClaims (a b : U64ListList) : Nat :=
  match a with
  | .nil => match b with | .nil => 1 | .cons _ _ => 0
  | .cons x ra =>
    match b with
    | .nil => 0
    | .cons y rb =>
      if assertSameLimbs x y == 1 then assertSameClaims ra rb else 0
termination_by structural a

@[circuit_inline]
def compressOrdered (bit : Nat) (d s : DigestBytes) : DigestBytes :=
  if bit == 0 then v6MerkleCompress d s else v6MerkleCompress s d

@[circuit_noinline]
def hasHeight (lhs : NatList) (target : Nat) : Nat :=
  match lhs with
  | .nil => 0
  | .cons h rest => if h == target then 1 else hasHeight rest target
termination_by structural lhs

@[circuit_noinline]
def selectRows (rows : U64ListList) (lhs : NatList) (target : Nat) : U64ListList :=
  match rows with
  | .nil => .nil
  | .cons r rrest =>
    match lhs with
    | .nil => .nil
    | .cons lh lrest =>
      let tail := selectRows rrest lrest target
      if lh == target then
        match r with
        | .nil => tail
        | .cons _ _ => .cons r tail
      else tail
termination_by structural rows

@[circuit_noinline]
def selectRowsLe (rows : U64ListList) (lhs : NatList) (target : Nat) : U64ListList :=
  match rows with
  | .nil => .nil
  | .cons r rrest =>
    match lhs with
    | .nil => .nil
    | .cons lh lrest =>
      let tail := selectRowsLe rrest lrest target
      if target < lh then tail
      else
        match r with
        | .nil => tail
        | .cons _ _ => .cons r tail
termination_by structural rows

@[circuit_inline]
def leafHashAt (rows : U64ListList) (lhs : NatList) (target : Nat) : LeafHashResult :=
  v6MerkleLeafHashChecked (selectRows rows lhs target)

@[circuit_noinline]
def injectMaybe (rows : U64ListList) (lhs : NatList) (lh : Nat) (d : DigestBytes) : LeafHashResult :=
  if hasHeight lhs lh == 0 then { ok := 1, digest := d }
  else
    let lhRes := leafHashAt rows lhs lh
    { ok := lhRes.ok, digest := v6MerkleCompress d lhRes.digest }

@[circuit_noinline]
def frontierLen : FrontierList → Nat
  | .nil => 0
  | .cons _ rest => 1 + frontierLen rest
termination_by structural xs => xs

@[circuit_noinline]
def frontierMergeFuel (fuel : Nat) (xs ys : FrontierList) : FrontierMergeRes :=
  match fuel with
  | 0 => { ok := 0, nodes := xs }
  | fuel' + 1 =>
    match xs with
    | .nil => { ok := 1, nodes := ys }
    | .cons x xrest =>
      match ys with
      | .nil => { ok := 1, nodes := xs }
      | .cons y yrest =>
        if x.idx < y.idx then
          let r := frontierMergeFuel fuel' xrest ys
          { ok := r.ok, nodes := .cons x r.nodes }
        else if x.idx == y.idx then
          let eqOk := if digestBytesEq x.digest y.digest == 1 && assertSameClaims x.rows y.rows == 1 then 1 else 0
          let r := frontierMergeFuel fuel' xrest yrest
          { ok := if eqOk == 1 && r.ok == 1 then 1 else 0, nodes := .cons x r.nodes }
        else
          let r := frontierMergeFuel fuel' xs yrest
          { ok := r.ok, nodes := .cons y r.nodes }
termination_by structural fuel

@[circuit_noinline]
def frontierSplit : FrontierList → FrontierPair
  | .nil => { left := .nil, right := .nil }
  | .cons x rest =>
    match rest with
    | .nil => { left := .cons x .nil, right := .nil }
    | .cons y tail =>
      let p := frontierSplit tail
      { left := .cons x p.left, right := .cons y p.right }
termination_by structural xs => xs

@[circuit_noinline]
def frontierSortFuel (fuel : Nat) (xs : FrontierList) : FrontierMergeRes :=
  match fuel with
  | 0 => { ok := 1, nodes := xs }
  | fuel' + 1 =>
    match xs with
    | .nil => { ok := 1, nodes := .nil }
    | .cons _ rest =>
      match rest with
      | .nil => { ok := 1, nodes := xs }
      | .cons _ _ =>
        let p := frontierSplit xs
        let sl := frontierSortFuel fuel' p.left
        let sr := frontierSortFuel fuel' p.right
        let m := frontierMergeFuel (frontierLen sl.nodes + frontierLen sr.nodes + 1) sl.nodes sr.nodes
        { ok := if sl.ok == 1 && sr.ok == 1 && m.ok == 1 then 1 else 0, nodes := m.nodes }
termination_by structural fuel

@[circuit_noinline]
def frontierLeaves (indices : BitListList) (rows : U64List3) (lhs : NatList) (logMax : Nat) :
    FrontierMergeRes :=
  match indices with
  | .nil =>
    match rows with
    | .nil => { ok := 1, nodes := .nil }
    | .cons _ _ => { ok := 0, nodes := .nil }
  | .cons bits irest =>
    match rows with
    | .nil => { ok := 0, nodes := .nil }
    | .cons r rrest =>
      let d := leafHashAt r lhs logMax
      let tail := frontierLeaves irest rrest lhs logMax
      let ok := if d.ok == 1 && tail.ok == 1 then 1 else 0
      { ok := ok
        nodes := .cons { idx := bitsToNum bits, bits := bits, rows := r, digest := d.digest } tail.nodes }
termination_by structural indices

/-- One upward MMCS frontier merge level (`Mmcs::frontier_level`), strictly structural. -/
@[circuit_noinline]
def frontierLevelFuel (fuel : Nat) (nodes : FrontierList) (proof : DigestBytesList)
    (lhs : NatList) (nextLh : Nat) : FrontierFoldRes :=
  match fuel with
  | 0 => { ok := 0, nodes := nodes, proof := proof }
  | fuel' + 1 =>
    match nodes with
    | .nil => { ok := 1, nodes := .nil, proof := proof }
    | .cons a rest =>
      match a.bits with
      | .nil => { ok := 0, nodes := .nil, proof := proof }
      | .cons abit aParentBits =>
        let aParent := bitsToNum aParentBits
        match rest with
        | .cons b brest =>
          match b.bits with
          | .nil => { ok := 0, nodes := .nil, proof := proof }
          | .cons _ bParentBits =>
            let bParent := bitsToNum bParentBits
            if aParent == bParent then
              let sameOk := assertSameClaims (selectRowsLe a.rows lhs nextLh) (selectRowsLe b.rows lhs nextLh)
              let merged := injectMaybe a.rows lhs nextLh (v6MerkleCompress a.digest b.digest)
              let tail := frontierLevelFuel fuel' brest proof lhs nextLh
              let ok := if sameOk == 1 && merged.ok == 1 && tail.ok == 1 then 1 else 0
              { ok := ok
                nodes := .cons { idx := aParent, bits := aParentBits, rows := a.rows, digest := merged.digest } tail.nodes
                proof := tail.proof }
            else
              match proof with
              | .nil => { ok := 0, nodes := .nil, proof := .nil }
              | .cons sib prest =>
                let merged := injectMaybe a.rows lhs nextLh (compressOrdered abit a.digest sib)
                let tail := frontierLevelFuel fuel' rest prest lhs nextLh
                let ok := if merged.ok == 1 && tail.ok == 1 then 1 else 0
                { ok := ok
                  nodes := .cons { idx := aParent, bits := aParentBits, rows := a.rows, digest := merged.digest } tail.nodes
                  proof := tail.proof }
        | .nil =>
          match proof with
          | .nil => { ok := 0, nodes := .nil, proof := .nil }
          | .cons sib prest =>
            let merged := injectMaybe a.rows lhs nextLh (compressOrdered abit a.digest sib)
            { ok := merged.ok
              nodes := .cons { idx := aParent, bits := aParentBits, rows := a.rows, digest := merged.digest } .nil
              proof := prest }
termination_by structural fuel

@[circuit_noinline]
def frontierFold (nodes : FrontierList) (proof : DigestBytesList) (lhs : NatList) :
    Nat → FrontierFoldRes
  | 0 => { ok := 1, nodes := nodes, proof := proof }
  | levels + 1 =>
    let step := frontierLevelFuel (frontierLen nodes + 1) nodes proof lhs levels
    if step.ok == 0 then { ok := 0, nodes := .nil, proof := .nil }
    else frontierFold step.nodes step.proof lhs levels
termination_by structural levels => levels

/-- Exact `Mmcs::mmcs_verify_multi`: verifies multi-query batched MMCS openings against `cap`. -/
@[circuit_noinline]
def mmcsVerifyMulti (cap : DigestBytesList) (rows : U64List3) (lhs : NatList)
    (indices : BitListList) (proof : DigestBytesList) (logMax : Nat) : Nat :=
  if u64List3Len rows != bitListListLen indices then 0
  else
    let leavesRes := frontierLeaves indices rows lhs logMax
    if leavesRes.ok == 0 then 0
    else
      let sortedRes := frontierSortFuel (frontierLen leavesRes.nodes + 2) leavesRes.nodes
      if sortedRes.ok == 0 then 0
      else
        let foldRes := frontierFold sortedRes.nodes proof lhs logMax
        if foldRes.ok == 0 then 0
        else
          match foldRes.proof with
          | .cons _ _ => 0
          | .nil =>
            match foldRes.nodes with
            | .nil => 0
            | .cons root noMore =>
              match noMore with
              | .cons _ _ => 0
              | .nil =>
                if root.idx != 0 then 0
                else
                  match cap with
                  | .nil => 0
                  | .cons expected capRest =>
                    match capRest with
                    | .cons _ _ => 0
                    | .nil => digestBytesEq expected root.digest

/-! ## Section 3: Exact Protocol `v6` PCS (DEEP + Multi-Arity FRI `log_arity ∈ {1,2,3}` + PoW + Horner) -/

/-- A height, its remaining opening weights, and the reduced openings at `ζ`, at `ζ·g` and,
under stage-1 pinning, at `z₀` (`Pcs::Bucket`). -/
structure Bucket where
  height : Nat
  openWs : ExtGlList
  ro0 : ExtGl
  ro1 : ExtGl
  ro2 : ExtGl
  deriving BEq, DecidableEq, Repr

inductive BucketList where
  | nil
  | cons (head : Bucket) (tail : BucketList)
  deriving BEq, DecidableEq, Repr

structure RollBucket where
  height : Nat
  ro : ExtGl
  deriving BEq, DecidableEq, Repr

inductive RollBucketList where
  | nil
  | cons (head : RollBucket) (tail : RollBucketList)
  deriving BEq, DecidableEq, Repr

structure HeightInfo where
  height : Nat
  zetaNext : ExtGl
  genH : Nat
  deriving BEq, DecidableEq, Repr

inductive HeightInfoList where
  | nil
  | cons (head : HeightInfo) (tail : HeightInfoList)
  deriving BEq, DecidableEq, Repr

structure ExtPair where
  e0 : ExtGl
  e1 : ExtGl
  deriving BEq, DecidableEq, Repr

structure Evals2 where
  ok : Nat
  e0 : ExtGl
  e1 : ExtGl
  deriving BEq, DecidableEq, Repr

structure Evals4 where
  ok : Nat
  e0 : ExtGl
  e1 : ExtGl
  e2 : ExtGl
  e3 : ExtGl
  deriving BEq, DecidableEq, Repr

structure Evals8 where
  ok : Nat
  e0 : ExtGl
  e1 : ExtGl
  e2 : ExtGl
  e3 : ExtGl
  e4 : ExtGl
  e5 : ExtGl
  e6 : ExtGl
  e7 : ExtGl
  deriving BEq, DecidableEq, Repr

structure SampleExtNOut where
  ok : Nat
  vals : ExtGlList
  state : ChallengerState
  deriving BEq, DecidableEq, Repr

structure PowCheckOut where
  ok : Nat
  state : ChallengerState
  deriving BEq, DecidableEq, Repr

structure FinalizeBucketsOut where
  ok : Nat
  rollBuckets : RollBucketList
  deriving BEq, DecidableEq, Repr

structure OpenBatchOut where
  ok : Nat
  buckets : BucketList
  deriving BEq, DecidableEq, Repr

structure RollinOut where
  folded : ExtGl
  rest : RollBucketList
  deriving BEq, DecidableEq, Repr

structure VerifyQueryOut where
  ok : Nat
  folded : ExtGl
  remBits : BitList
  rows : U64ListList
  deriving BEq, DecidableEq, Repr

structure PeelStepSibsOut where
  ok : Nat
  qSibs : ExtGlListList
  rem : OpenedRound
  deriving BEq, DecidableEq, Repr

structure QueryLoopOut where
  ok : Nat
  allRows : U64List3
  deriving BEq, DecidableEq, Repr

structure PeelRoundRowsOut where
  ok : Nat
  roundRows : U64List3
  remRows : U64List3
  deriving BEq, DecidableEq, Repr

/-- Core degree-2 FRI butterfly step (`Pcs::fri_fold2` over Goldilocks `ExtGl`). -/
@[circuit_noinline]
def friFold2Step (inv2x : Nat) (beta e0 e1 : ExtGl) : ExtGl :=
  let sumHalf := extScale (extAdd e0 e1) glInv2
  let diffDiv := extScale (extSub e0 e1) inv2x
  extAdd sumHalf (extMul beta diffDiv)

/-- Binary (`log_arity = 1`) FRI fold (`Pcs::fri_fold2`). -/
@[circuit_noinline]
def friFold2 (parentBits : BitList) (logFolded : Nat) (beta e0 e1 : ExtGl) : ExtGl :=
  let g := glTwoAdicGen (logFolded + 1)
  let s := glExpByBits g (bitListRevOnto parentBits .nil)
  let inv2s := glInv (glAdd s s)
  friFold2Step inv2s beta e0 e1

/-- Arity-4 (`log_arity = 2`) FRI fold via 2-stage butterfly with a single `glInv`. -/
@[circuit_noinline]
def friFold4 (parentBits : BitList) (logFolded : Nat) (beta e0 e1 e2 e3 : ExtGl) : ExtGl :=
  let g := glTwoAdicGen (logFolded + 2)
  let s := glExpByBits g (bitListRevOnto parentBits .nil)
  let inv2s := glInv (glAdd s s)
  let inv2sw := glMul inv2s glW2Inv
  let f0 := friFold2Step inv2s beta e0 e1
  let f1 := friFold2Step inv2sw beta e2 e3
  let sq := glMul inv2s inv2s
  let inv2s2 := glAdd sq sq
  let beta2 := extSquare beta
  friFold2Step inv2s2 beta2 f0 f1

/-- Arity-8 (`log_arity = 3`) FRI fold via 3-stage butterfly with a single `glInv`. -/
@[circuit_noinline]
def friFold8 (parentBits : BitList) (logFolded : Nat)
    (beta e0 e1 e2 e3 e4 e5 e6 e7 : ExtGl) : ExtGl :=
  let g := glTwoAdicGen (logFolded + 3)
  let s := glExpByBits g (bitListRevOnto parentBits .nil)
  let inv2s := glInv (glAdd s s)
  let w1 := glW3Inv
  let w2 := glMul w1 w1
  let w3 := glMul w2 w1
  let g0 := friFold2Step inv2s beta e0 e1
  let g1 := friFold2Step (glMul inv2s w2) beta e2 e3
  let g2 := friFold2Step (glMul inv2s w1) beta e4 e5
  let g3 := friFold2Step (glMul inv2s w3) beta e6 e7
  let sq1 := glMul inv2s inv2s
  let inv2s2 := glAdd sq1 sq1
  let beta2 := extSquare beta
  let h0 := friFold2Step inv2s2 beta2 g0 g1
  let h1 := friFold2Step (glMul inv2s2 w2) beta2 g2 g3
  let sq2 := glMul inv2s2 inv2s2
  let inv2s4 := glAdd sq2 sq2
  let beta4 := extSquare beta2
  friFold2Step inv2s4 beta4 h0 h1

/-- Reconstruct arity-2 coset evaluations from `(folded, sibs)` at bit `b0`. -/
@[circuit_noinline]
def reconEvals2 (b0 : Nat) (folded : ExtGl) (sibs : ExtGlList) : Evals2 :=
  match sibs with
  | .nil => { ok := 0, e0 := extZero, e1 := extZero }
  | .cons s0 rest =>
    match rest with
    | .cons _ _ => { ok := 0, e0 := extZero, e1 := extZero }
    | .nil =>
      if b0 == 0 then { ok := 1, e0 := folded, e1 := s0 }
      else { ok := 1, e0 := s0, e1 := folded }

/-- Reconstruct arity-4 coset evaluations from `(folded, sibs)` at 2-bit `idx ∈ 0..3`. -/
@[circuit_noinline]
def reconEvals4 (idx : Nat) (folded : ExtGl) (sibs : ExtGlList) : Evals4 :=
  let bad : Evals4 := { ok := 0, e0 := extZero, e1 := extZero, e2 := extZero, e3 := extZero }
  match sibs with
  | .nil => bad
  | .cons s0 t0 =>
    match t0 with
    | .nil => bad
    | .cons s1 t1 =>
      match t1 with
      | .nil => bad
      | .cons s2 t2 =>
        match t2 with
        | .cons _ _ => bad
        | .nil =>
          if idx == 0 then { ok := 1, e0 := folded, e1 := s0, e2 := s1, e3 := s2 }
          else if idx == 1 then { ok := 1, e0 := s0, e1 := folded, e2 := s1, e3 := s2 }
          else if idx == 2 then { ok := 1, e0 := s0, e1 := s1, e2 := folded, e3 := s2 }
          else { ok := 1, e0 := s0, e1 := s1, e2 := s2, e3 := folded }

/-- Reconstruct arity-8 coset evaluations from `(folded, sibs)` at 3-bit `idx ∈ 0..7`. -/
@[circuit_noinline]
def reconEvals8 (idx : Nat) (folded : ExtGl) (sibs : ExtGlList) : Evals8 :=
  let bad : Evals8 :=
    { ok := 0, e0 := extZero, e1 := extZero, e2 := extZero, e3 := extZero
      e4 := extZero, e5 := extZero, e6 := extZero, e7 := extZero }
  match sibs with
  | .nil => bad | .cons s0 t0 =>
  match t0 with
  | .nil => bad | .cons s1 t1 =>
  match t1 with
  | .nil => bad | .cons s2 t2 =>
  match t2 with
  | .nil => bad | .cons s3 t3 =>
  match t3 with
  | .nil => bad | .cons s4 t4 =>
  match t4 with
  | .nil => bad | .cons s5 t5 =>
  match t5 with
  | .nil => bad | .cons s6 t6 =>
  match t6 with
  | .cons _ _ => bad
  | .nil =>
    if idx == 0 then { ok := 1, e0 := folded, e1 := s0, e2 := s1, e3 := s2, e4 := s3, e5 := s4, e6 := s5, e7 := s6 }
    else if idx == 1 then { ok := 1, e0 := s0, e1 := folded, e2 := s1, e3 := s2, e4 := s3, e5 := s4, e6 := s5, e7 := s6 }
    else if idx == 2 then { ok := 1, e0 := s0, e1 := s1, e2 := folded, e3 := s2, e4 := s3, e5 := s4, e6 := s5, e7 := s6 }
    else if idx == 3 then { ok := 1, e0 := s0, e1 := s1, e2 := s2, e3 := folded, e4 := s3, e5 := s4, e6 := s5, e7 := s6 }
    else if idx == 4 then { ok := 1, e0 := s0, e1 := s1, e2 := s2, e3 := s3, e4 := folded, e5 := s4, e6 := s5, e7 := s6 }
    else if idx == 5 then { ok := 1, e0 := s0, e1 := s1, e2 := s2, e3 := s3, e4 := s4, e5 := folded, e6 := s5, e7 := s6 }
    else if idx == 6 then { ok := 1, e0 := s0, e1 := s1, e2 := s2, e3 := s3, e4 := s4, e5 := s5, e6 := folded, e7 := s6 }
    else { ok := 1, e0 := s0, e1 := s1, e2 := s2, e3 := s3, e4 := s4, e5 := s5, e6 := s6, e7 := folded }

/-- Horner evaluation of the FRI final polynomial `c0 + x·(c1 + ...)` in `ExtGl`. -/
@[circuit_noinline]
def evalFinalPoly (coeffs : ExtGlList) (x : Nat) : ExtGl :=
  match coeffs with
  | .nil => extZero
  | .cons c rest => extAdd c (extScale (evalFinalPoly rest x) x)
termination_by structural coeffs

/-! ### `FriBatching::Tensor` Helpers (`Pcs.lean` lines 167-377) -/

@[circuit_inline]
def max2Nat (a b : Nat) : Nat := if a < b then b else a

@[circuit_noinline]
def roundMaxWidth (round : OpenedRound) (acc : Nat) : Nat :=
  match round with
  | .nil => acc
  | .cons mat rest =>
    match mat with
    | .nil => roundMaxWidth rest acc
    | .cons row0 _ => roundMaxWidth rest (max2Nat acc (extGlListLen row0))
termination_by structural round

/-- The (matrix, point) openings at height `targetH` (`Pcs::openings_at_height`): per active
circuit, stage 1 at `ζ`, `ζ·g` (and `z₀` under pinning), stage 2 at `ζ`, `ζ·g`, the quotient at
`ζ`, and a fixed trace at `ζ`, `ζ·g` (and `z₀`). -/
@[circuit_noinline]
def openingsAtHeight (targetH logBlowup : Nat) (logDegrees : NatList)
    (prepOpt : PreprocessedOpt) (prepIndices : OptIdxList) (pinning : Nat) : Nat :=
  match logDegrees with
  | .nil => 0
  | .cons ld ldRest =>
    match prepIndices with
    | .nil => 0
    | .cons pi piRest =>
      let rest := openingsAtHeight targetH logBlowup ldRest prepOpt piRest pinning
      if ld + logBlowup == targetH then
        let pAdd := match prepOpt with
          | .noPreprocessed => 0
          | .somePreprocessed _ =>
            match pi with
            | .noIdx => 0
            | .someIdx _ => 2 + pinning
        5 + pinning + pAdd + rest
      else rest
termination_by structural logDegrees

@[circuit_noinline]
def maxOpeningsAcrossHeights (hs : NatList) (logBlowup : Nat) (logDegrees : NatList)
    (prepOpt : PreprocessedOpt) (prepIndices : OptIdxList) (pinning acc : Nat) : Nat :=
  match hs with
  | .nil => acc
  | .cons h rest =>
    let c := openingsAtHeight h logBlowup logDegrees prepOpt prepIndices pinning
    maxOpeningsAcrossHeights rest logBlowup logDegrees prepOpt prepIndices pinning (max2Nat acc c)
termination_by structural hs

@[circuit_noinline]
def tensorNumChallengesFuel (fuel n pow k : Nat) : Nat :=
  match fuel with
  | 0 => k
  | fuel' + 1 =>
    if pow < n then tensorNumChallengesFuel fuel' n (pow + pow) (k + 1) else k
termination_by structural fuel

@[circuit_inline]
def tensorNumChallenges (n : Nat) : Nat :=
  tensorNumChallengesFuel 32 n 1 0

@[circuit_noinline]
def sampleExtN (st : ChallengerState) : Nat → SampleExtNOut
  | 0 => { ok := 1, vals := .nil, state := st }
  | n + 1 =>
    let s := chSampleExt st
    if s.ok == 0 then { ok := 0, vals := .nil, state := st }
    else
      let t := sampleExtN s.state n
      { ok := t.ok, vals := .cons s.val t.vals, state := t.state }
termination_by structural n => n

@[circuit_noinline]
def scaleExtList (ws : ExtGlList) (r : ExtGl) : ExtGlList :=
  match ws with
  | .nil => .nil
  | .cons w rest => .cons (extMul w r) (scaleExtList rest r)
termination_by structural ws

@[circuit_noinline]
def takeExtList (ws : ExtGlList) : Nat → ExtGlList
  | 0 => .nil
  | n + 1 =>
    match ws with
    | .nil => .nil
    | .cons w rest => .cons w (takeExtList rest n)
termination_by structural n => n

@[circuit_noinline]
def tensorWeightsLoop (chals ws : ExtGlList) (curLen target : Nat) : ExtGlList :=
  match chals with
  | .nil => ws
  | .cons r rest =>
    let rem := target - curLen
    if curLen < rem then
      let scaled := scaleExtList ws r
      tensorWeightsLoop rest (extGlListAppend ws scaled) (curLen + curLen) target
    else
      let scaled := scaleExtList (takeExtList ws rem) r
      extGlListAppend ws scaled
termination_by structural chals

@[circuit_inline]
def tensorWeights (chals : ExtGlList) (len : Nat) : ExtGlList :=
  if len == 0 then .nil
  else tensorWeightsLoop chals (.cons extOne .nil) 1 len

@[circuit_noinline]
def roFold1pt (px : U64List) (pz colWs : ExtGlList) : ExtGl :=
  match px with
  | .nil => extZero
  | .cons lane pxr =>
    match pz with
    | .nil => extZero
    | .cons z pzr =>
      match colWs with
      | .nil => extZero
      | .cons w wr =>
        let s := roFold1pt pxr pzr wr
        let v := glValBytes lane
        extAdd (extMul w { c0 := glSub z.c0 v, c1 := z.c1, c2 := z.c2 }) s
termination_by structural px

@[circuit_noinline]
def roFold2pt (px : U64List) (pz0 pz1 colWs : ExtGlList) : ExtPair :=
  match px with
  | .nil => { e0 := extZero, e1 := extZero }
  | .cons lane pxr =>
    match pz0 with
    | .nil => { e0 := extZero, e1 := extZero }
    | .cons z0 r0 =>
      match pz1 with
      | .nil => { e0 := extZero, e1 := extZero }
      | .cons z1 r1 =>
        match colWs with
        | .nil => { e0 := extZero, e1 := extZero }
        | .cons w wr =>
          let s := roFold2pt pxr r0 r1 wr
          let v := glValBytes lane
          { e0 := extAdd (extMul w { c0 := glSub z0.c0 v, c1 := z0.c1, c2 := z0.c2 }) s.e0
            e1 := extAdd (extMul w { c0 := glSub z1.c0 v, c1 := z1.c1, c2 := z1.c2 }) s.e1 }
termination_by structural px

structure ExtTriple3 where
  e0 : ExtGl
  e1 : ExtGl
  e2 : ExtGl
  deriving BEq, DecidableEq, Repr

/-- Column-batched reduced openings of one matrix opened at three points (`Pcs::ro_fold_3pt`). -/
@[circuit_noinline]
def roFold3pt (px : U64List) (pz0 pz1 pz2 colWs : ExtGlList) : ExtTriple3 :=
  match px with
  | .nil => { e0 := extZero, e1 := extZero, e2 := extZero }
  | .cons lane pxr =>
    match pz0 with
    | .nil => { e0 := extZero, e1 := extZero, e2 := extZero }
    | .cons z0 r0 =>
      match pz1 with
      | .nil => { e0 := extZero, e1 := extZero, e2 := extZero }
      | .cons z1 r1 =>
        match pz2 with
        | .nil => { e0 := extZero, e1 := extZero, e2 := extZero }
        | .cons z2 r2 =>
          match colWs with
          | .nil => { e0 := extZero, e1 := extZero, e2 := extZero }
          | .cons w wr =>
            let s := roFold3pt pxr r0 r1 r2 wr
            let v := glValBytes lane
            { e0 := extAdd (extMul w { c0 := glSub z0.c0 v, c1 := z0.c1, c2 := z0.c2 }) s.e0
              e1 := extAdd (extMul w { c0 := glSub z1.c0 v, c1 := z1.c1, c2 := z1.c2 }) s.e1
              e2 := extAdd (extMul w { c0 := glSub z2.c0 v, c1 := z2.c1, c2 := z2.c2 }) s.e2 }
termination_by structural px

@[circuit_noinline]
def extRowOnto (row : ExtGlList) (tail : ByteList) : ByteList :=
  match row with
  | .nil => tail
  | .cons e rest =>
    u64BytesOnto (u64BytesOfNat e.c0)
      (u64BytesOnto (u64BytesOfNat e.c1)
        (u64BytesOnto (u64BytesOfNat e.c2) (extRowOnto rest tail)))
termination_by structural row

@[circuit_noinline]
def pointsOnto (pts : ExtGlListList) (tail : ByteList) : ByteList :=
  match pts with
  | .nil => tail
  | .cons row rest => extRowOnto row (pointsOnto rest tail)
termination_by structural pts

@[circuit_noinline]
def roundOnto (round : OpenedRound) (tail : ByteList) : ByteList :=
  match round with
  | .nil => tail
  | .cons mat rest => pointsOnto mat (roundOnto rest tail)
termination_by structural round

@[circuit_inline]
def prepOnto (prepOpt : PreprocessedOpt) (tail : ByteList) : ByteList :=
  match prepOpt with
  | .noPreprocessed => tail
  | .somePreprocessed r => roundOnto r tail

/-- Observe each commit-phase step's `log_arity` into the transcript (`Pcs::obs_log_arities`). -/
@[circuit_noinline]
def obsLogArities (input : ByteList) (steps : CommitPhaseMultiStepList) : ByteList :=
  match steps with
  | .nil => input
  | .cons st rest =>
    obsLogArities (snocU64 input (u64BytesOfU32 st.logArity)) rest
termination_by structural steps

/-- Exact `Pcs::pcs_check_witness` PoW grinding check (verifies `< p_GL`, canonical zero witness when
`bits == 0`, and `bits` leading zero bits when `bits > 0`). -/
@[circuit_noinline]
def pcsCheckWitness (input : ByteList) (witness : U64Bytes) (bits : Nat) : PowCheckOut :=
  if glLtPBytes witness == 0 then { ok := 0, state := { input := .nil, output := .nil } }
  else if bits == 0 then
    if u64BytesEq witness u64Zero == 0 then { ok := 0, state := { input := .nil, output := .nil } }
    else { ok := 1, state := { input := input, output := .nil } }
  else
    let s := chSampleBits { input := snocU64 input witness, output := .nil } bits
    let ok := if bitsToNum s.bits == 0 then 1 else 0
    { ok := ok, state := s.state }

@[circuit_noinline]
def pcsBetas (input : ByteList) (comms : MerkleCapList) (witnesses : U64List) (bits : Nat) :
    SampleExtNOut :=
  match comms with
  | .nil =>
    match witnesses with
    | .nil => { ok := 1, vals := .nil, state := { input := input, output := .nil } }
    | .cons _ _ => { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
  | .cons c rest =>
    match witnesses with
    | .nil => { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
    | .cons w wrest =>
      let pw := pcsCheckWitness (snocCap input c) w bits
      if pw.ok == 0 then { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
      else
        let sb := chSampleExt pw.state
        if sb.ok == 0 then { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
        else
          let tail := pcsBetas sb.state.input rest wrest bits
          { ok := tail.ok, vals := .cons sb.val tail.vals, state := tail.state }
termination_by structural comms

@[circuit_noinline]
def heightsFit (logDegrees : NatList) (logBlowup logGmax : Nat) : Nat :=
  match logDegrees with
  | .nil => 1
  | .cons ld rest =>
    if ld + logBlowup ≤ logGmax then heightsFit rest logBlowup logGmax else 0
termination_by structural logDegrees

@[circuit_noinline]
def insertHeightDesc (hs : NatList) (lh : Nat) : NatList :=
  match hs with
  | .nil => .cons lh .nil
  | .cons h rest =>
    if h == lh then hs
    else if h < lh then .cons lh hs
    else .cons h (insertHeightDesc rest lh)
termination_by structural hs

@[circuit_noinline]
def collectHeightsDesc (logDegrees : NatList) (logBlowup : Nat) (acc : NatList) : NatList :=
  match logDegrees with
  | .nil => acc
  | .cons ld rest => collectHeightsDesc rest logBlowup (insertHeightDesc acc (ld + logBlowup))
termination_by structural logDegrees

@[circuit_noinline]
def buildInitBuckets (hs : NatList) (openWs : ExtGlList) : BucketList :=
  match hs with
  | .nil => .nil
  | .cons h rest =>
    .cons { height := h, openWs := openWs, ro0 := extZero, ro1 := extZero, ro2 := extZero }
      (buildInitBuckets rest openWs)
termination_by structural hs

@[circuit_noinline]
def buildHeightInfos (hs : NatList) (logBlowup : Nat) (zeta : ExtGl) : HeightInfoList :=
  match hs with
  | .nil => .nil
  | .cons h rest =>
    let zn := extScale zeta (glTwoAdicGen (h - logBlowup))
    let gH := glTwoAdicGen h
    .cons { height := h, zetaNext := zn, genH := gH } (buildHeightInfos rest logBlowup zeta)
termination_by structural hs

@[circuit_noinline]
def bucketUpdate2pt (buckets : BucketList) (lh : Nat) (px : U64List)
    (pz0 pz1 colWs : ExtGlList) : OpenBatchOut :=
  match buckets with
  | .nil => { ok := 0, buckets := .nil }
  | .cons b rest =>
    if b.height == lh then
      match b.openWs with
      | .nil => { ok := 0, buckets := .nil }
      | .cons w0 ow1 =>
        match ow1 with
        | .nil => { ok := 0, buckets := .nil }
        | .cons w1 ow2 =>
          if u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1 then
            { ok := 0, buckets := .nil }
          else
            let folded := roFold2pt px pz0 pz1 colWs
            let b' : Bucket :=
              { height := b.height
                openWs := ow2
                ro0 := extAdd b.ro0 (extMul w0 folded.e0)
                ro1 := extAdd b.ro1 (extMul w1 folded.e1)
                ro2 := b.ro2 }
            { ok := 1, buckets := .cons b' rest }
    else
      let r := bucketUpdate2pt rest lh px pz0 pz1 colWs
      { ok := r.ok, buckets := .cons b r.buckets }
termination_by structural buckets

@[circuit_noinline]
def bucketUpdate1pt (buckets : BucketList) (lh : Nat) (px : U64List)
    (pz0 colWs : ExtGlList) : OpenBatchOut :=
  match buckets with
  | .nil => { ok := 0, buckets := .nil }
  | .cons b rest =>
    if b.height == lh then
      match b.openWs with
      | .nil => { ok := 0, buckets := .nil }
      | .cons w0 ow1 =>
        if u64ListLen px != extGlListLen pz0 then { ok := 0, buckets := .nil }
        else
          let s0 := roFold1pt px pz0 colWs
          let b' : Bucket :=
            { height := b.height
              openWs := ow1
              ro0 := extAdd b.ro0 (extMul w0 s0)
              ro1 := b.ro1
              ro2 := b.ro2 }
          { ok := 1, buckets := .cons b' rest }
    else
      let r := bucketUpdate1pt rest lh px pz0 colWs
      { ok := r.ok, buckets := .cons b r.buckets }
termination_by structural buckets

/-- A matrix opened at `ζ`, `ζ·g` and `z₀`: three consecutive opening weights of its height
(`Pcs::bucket_update_3pt`). -/
@[circuit_noinline]
def bucketUpdate3pt (buckets : BucketList) (lh : Nat) (px : U64List)
    (pz0 pz1 pz2 colWs : ExtGlList) : OpenBatchOut :=
  match buckets with
  | .nil => { ok := 0, buckets := .nil }
  | .cons b rest =>
    if b.height == lh then
      match b.openWs with
      | .cons w0 (.cons w1 (.cons w2 ow3)) =>
        if u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1 ||
            u64ListLen px != extGlListLen pz2 then
          { ok := 0, buckets := .nil }
        else
          let folded := roFold3pt px pz0 pz1 pz2 colWs
          let b' : Bucket :=
            { height := b.height
              openWs := ow3
              ro0 := extAdd b.ro0 (extMul w0 folded.e0)
              ro1 := extAdd b.ro1 (extMul w1 folded.e1)
              ro2 := extAdd b.ro2 (extMul w2 folded.e2) }
          { ok := 1, buckets := .cons b' rest }
      | _ => { ok := 0, buckets := .nil }
    else
      let r := bucketUpdate3pt rest lh px pz0 pz1 pz2 colWs
      { ok := r.ok, buckets := .cons b r.buckets }
termination_by structural buckets

/-- Exact `Pcs::finalize_buckets`: computes DEEP quotients over Goldilocks `ExtGl`
with `x = 7 · g_h^(rev bits_h)` and enforces `h == logBlowup → ro == 0`. Under stage-1 pinning
(`pinning = 1`) the openings at `z₀` add their quotient by `z₀ - x`. -/
@[circuit_noinline]
def finalizeBuckets (buckets : BucketList) (infos : HeightInfoList) (curBits : BitList)
    (prevH logBlowup : Nat) (zeta : ExtGl) (pinning : Nat) (z0 : ExtGl) : FinalizeBucketsOut :=
  match buckets with
  | .nil =>
    match infos with
    | .nil => { ok := 1, rollBuckets := .nil }
    | .cons _ _ => { ok := 0, rollBuckets := .nil }
  | .cons b brest =>
    match infos with
    | .nil => { ok := 0, rollBuckets := .nil }
    | .cons info irest =>
      let bitsH := bitListDrop (prevH - b.height) curBits
      let x := glMul glCosetShift (glExpByBits info.genH (bitListRevOnto bitsH .nil))
      let d0 := extSub zeta (extOfBase x)
      let d1 := extSub info.zetaNext (extOfBase x)
      let d2 := extSub z0 (extOfBase x)
      if extIsZero d0 == 1 || extIsZero d1 == 1 || (pinning == 1 && extIsZero d2 == 1) then
        { ok := 0, rollBuckets := .nil }
      else
        let q0 := extInvDirect d0
        let q1 := extInvDirect d1
        let ro01 := extAdd (extMul q0 b.ro0) (extMul q1 b.ro1)
        let ro := if pinning == 1 then extAdd ro01 (extMul (extInvDirect d2) b.ro2) else ro01
        let zeroOk := if b.height == logBlowup then extIsZero ro else 1
        let tail := finalizeBuckets brest irest bitsH b.height logBlowup zeta pinning z0
        { ok := if zeroOk == 1 && tail.ok == 1 then 1 else 0
          rollBuckets := .cons { height := b.height, ro := ro } tail.rollBuckets }
termination_by structural buckets

@[circuit_noinline]
def openBatch2pt (buckets : BucketList) (logBlowup : Nat) (logDegrees : NatList)
    (baseRows : U64ListList) (opened : OpenedRound) (colWs : ExtGlList) : OpenBatchOut :=
  match logDegrees with
  | .nil =>
    match baseRows, opened with
    | .nil, .nil => { ok := 1, buckets := buckets }
    | _, _ => { ok := 0, buckets := .nil }
  | .cons ld ldRest =>
    match baseRows, opened with
    | .cons px brRest, .cons mat opRest =>
      match mat with
      | .cons pz0 (.cons pz1 .nil) =>
        let r := bucketUpdate2pt buckets (ld + logBlowup) px pz0 pz1 colWs
        if r.ok == 0 then { ok := 0, buckets := .nil }
        else openBatch2pt r.buckets logBlowup ldRest brRest opRest colWs
      | _ => { ok := 0, buckets := .nil }
    | _, _ => { ok := 0, buckets := .nil }
termination_by structural logDegrees

/-- Every matrix of a round opened at `ζ`, `ζ·g` and `z₀` (`Pcs::open_batch_3pt`). -/
@[circuit_noinline]
def openBatch3pt (buckets : BucketList) (logBlowup : Nat) (logDegrees : NatList)
    (baseRows : U64ListList) (opened : OpenedRound) (colWs : ExtGlList) : OpenBatchOut :=
  match logDegrees with
  | .nil =>
    match baseRows, opened with
    | .nil, .nil => { ok := 1, buckets := buckets }
    | _, _ => { ok := 0, buckets := .nil }
  | .cons ld ldRest =>
    match baseRows, opened with
    | .cons px brRest, .cons mat opRest =>
      match mat with
      | .cons pz0 (.cons pz1 (.cons pz2 .nil)) =>
        let r := bucketUpdate3pt buckets (ld + logBlowup) px pz0 pz1 pz2 colWs
        if r.ok == 0 then { ok := 0, buckets := .nil }
        else openBatch3pt r.buckets logBlowup ldRest brRest opRest colWs
      | _ => { ok := 0, buckets := .nil }
    | _, _ => { ok := 0, buckets := .nil }
termination_by structural logDegrees

@[circuit_noinline]
def openQuotient (buckets : BucketList) (logBlowup : Nat) (logDegrees : NatList)
    (baseRows : U64ListList) (qOpened : OpenedRound) (colWs : ExtGlList) : OpenBatchOut :=
  match logDegrees with
  | .nil =>
    match baseRows, qOpened with
    | .nil, .nil => { ok := 1, buckets := buckets }
    | _, _ => { ok := 0, buckets := .nil }
  | .cons ld ldRest =>
    match baseRows, qOpened with
    | .cons px brRest, .cons qmat qoRest =>
      match qmat with
      | .cons pz0 .nil =>
        let r := bucketUpdate1pt buckets (ld + logBlowup) px pz0 colWs
        if r.ok == 0 then { ok := 0, buckets := .nil }
        else openQuotient r.buckets logBlowup ldRest brRest qoRest colWs
      | _ => { ok := 0, buckets := .nil }
    | _, _ => { ok := 0, buckets := .nil }
termination_by structural logDegrees

@[circuit_noinline]
def openPrep (buckets : BucketList) (logBlowup : Nat) (logDegrees : NatList)
    (prepIndices : OptIdxList) (baseRows : U64ListList) (prepRound : OpenedRound)
    (colWs : ExtGlList) : OpenBatchOut :=
  match logDegrees with
  | .nil =>
    match prepIndices, baseRows, prepRound with
    | .nil, .nil, .nil => { ok := 1, buckets := buckets }
    | _, _, _ => { ok := 0, buckets := .nil }
  | .cons ld ldRest =>
    match prepIndices with
    | .nil => { ok := 0, buckets := .nil }
    | .cons pi piRest =>
      match pi with
      | .noIdx => openPrep buckets logBlowup ldRest piRest baseRows prepRound colWs
      | .someIdx _ =>
        match baseRows, prepRound with
        | .cons px brRest, .cons mat prRest =>
          match mat with
          | .cons pz0 (.cons pz1 .nil) =>
            let r := bucketUpdate2pt buckets (ld + logBlowup) px pz0 pz1 colWs
            if r.ok == 0 then { ok := 0, buckets := .nil }
            else openPrep r.buckets logBlowup ldRest piRest brRest prRest colWs
          | _ => { ok := 0, buckets := .nil }
        | _, _ => { ok := 0, buckets := .nil }
termination_by structural logDegrees

/-- The fixed matrices opened at `ζ`, `ζ·g` and `z₀` (`Pcs::open_prep_3pt`). -/
@[circuit_noinline]
def openPrep3pt (buckets : BucketList) (logBlowup : Nat) (logDegrees : NatList)
    (prepIndices : OptIdxList) (baseRows : U64ListList) (prepRound : OpenedRound)
    (colWs : ExtGlList) : OpenBatchOut :=
  match logDegrees with
  | .nil =>
    match prepIndices, baseRows, prepRound with
    | .nil, .nil, .nil => { ok := 1, buckets := buckets }
    | _, _, _ => { ok := 0, buckets := .nil }
  | .cons ld ldRest =>
    match prepIndices with
    | .nil => { ok := 0, buckets := .nil }
    | .cons pi piRest =>
      match pi with
      | .noIdx => openPrep3pt buckets logBlowup ldRest piRest baseRows prepRound colWs
      | .someIdx _ =>
        match baseRows, prepRound with
        | .cons px brRest, .cons mat prRest =>
          match mat with
          | .cons pz0 (.cons pz1 (.cons pz2 .nil)) =>
            let r := bucketUpdate3pt buckets (ld + logBlowup) px pz0 pz1 pz2 colWs
            if r.ok == 0 then { ok := 0, buckets := .nil }
            else openPrep3pt r.buckets logBlowup ldRest piRest brRest prRest colWs
          | _ => { ok := 0, buckets := .nil }
        | _, _ => { ok := 0, buckets := .nil }
termination_by structural logDegrees

@[circuit_inline]
def openPrepBatch (buckets : BucketList) (rowsP : U64ListList) (prepOpt : PreprocessedOpt)
    (prepIndices : OptIdxList) (logDegrees : NatList) (logBlowup : Nat)
    (colWs : ExtGlList) (pinning : Nat) : OpenBatchOut :=
  match prepOpt with
  | .noPreprocessed => { ok := 1, buckets := buckets }
  | .somePreprocessed prepRound =>
    if pinning == 1 then openPrep3pt buckets logBlowup logDegrees prepIndices rowsP prepRound colWs
    else openPrep buckets logBlowup logDegrees prepIndices rowsP prepRound colWs

@[circuit_noinline]
def heightsAll (logDegrees : NatList) (logBlowup : Nat) : NatList :=
  match logDegrees with
  | .nil => .nil
  | .cons ld rest => .cons (ld + logBlowup) (heightsAll rest logBlowup)
termination_by structural logDegrees

@[circuit_noinline]
def heightsMax : NatList → Nat
  | .nil => 0
  | .cons h rest => max2Nat h (heightsMax rest)
termination_by structural hs => hs

@[circuit_noinline]
def heightsPrep (logDegrees : NatList) (logBlowup : Nat) (prepIndices : OptIdxList) : NatList :=
  match logDegrees with
  | .nil => .nil
  | .cons ld ldRest =>
    match prepIndices with
    | .nil => .nil
    | .cons pi piRest =>
      match pi with
      | .noIdx => heightsPrep ldRest logBlowup piRest
      | .someIdx _ => .cons (ld + logBlowup) (heightsPrep ldRest logBlowup piRest)
termination_by structural logDegrees

@[circuit_noinline]
def flattenExtOnto (e : ExtGl) (tail : U64List) : U64List :=
  .cons (u64BytesOfNat e.c0) (.cons (u64BytesOfNat e.c1) (.cons (u64BytesOfNat e.c2) tail))

@[circuit_inline]
def flatten2 (e0 e1 : ExtGl) : U64List :=
  flattenExtOnto e0 (flattenExtOnto e1 .nil)

@[circuit_inline]
def flatten4 (e0 e1 e2 e3 : ExtGl) : U64List :=
  flattenExtOnto e0 (flattenExtOnto e1 (flattenExtOnto e2 (flattenExtOnto e3 .nil)))

@[circuit_inline]
def flatten8 (e0 e1 e2 e3 e4 e5 e6 e7 : ExtGl) : U64List :=
  flattenExtOnto e0 (flattenExtOnto e1 (flattenExtOnto e2 (flattenExtOnto e3
    (flattenExtOnto e4 (flattenExtOnto e5 (flattenExtOnto e6 (flattenExtOnto e7 .nil)))))))

/-- Apply multi-arity FRI roll-in (`folded + beta^(2^la) · ro`) whenever `roRest`
matches `logFolded` (`Pcs::rollin`, generalized to `la ∈ {1, 2, 3}`). -/
@[circuit_noinline]
def rollinArity (folded : ExtGl) (logFolded logArity : Nat) (beta : ExtGl)
    (roRest : RollBucketList) : RollinOut :=
  match roRest with
  | .nil => { folded := folded, rest := .nil }
  | .cons b rest =>
    if b.height == logFolded then
      let betaPow := extExpPow2 beta logArity
      { folded := extAdd folded (extMul betaPow b.ro), rest := rest }
    else
      { folded := folded, rest := roRest }

/-- Multi-arity FRI query verification loop (`log_arity ∈ {1, 2, 3}`, `Pcs::verify_query`). -/
@[circuit_noinline]
def verifyQueryMulti (folded : ExtGl) (betas : ExtGlList) (openings : ExtGlListList)
    (arities : NatList) (domIdx : BitList) (logCur : Nat) (roRest : RollBucketList)
    (logFinal maxLogArity : Nat) : VerifyQueryOut :=
  let bad : VerifyQueryOut := { ok := 0, folded := extZero, remBits := .nil, rows := .nil }
  match openings with
  | .nil =>
    match betas, arities, roRest with
    | .nil, .nil, .nil =>
      if logCur == logFinal then { ok := 1, folded := folded, remBits := domIdx, rows := .nil }
      else bad
    | _, _, _ => bad
  | .cons sibs opRest =>
    match betas, arities with
    | .cons beta betaRest, .cons la laRest =>
      if la == 0 || la > maxLogArity || logCur < la then bad
      else if la == 1 then
        match domIdx with
        | .cons b0 idRest =>
          let ev := reconEvals2 b0 folded sibs
          if ev.ok == 0 then bad
          else
            let logFolded := logCur - 1
            let f1 := friFold2 idRest logFolded beta ev.e0 ev.e1
            let ri := rollinArity f1 logFolded 1 beta roRest
            let recOut := verifyQueryMulti ri.folded betaRest opRest laRest idRest logFolded ri.rest logFinal maxLogArity
            { ok := recOut.ok, folded := recOut.folded, remBits := recOut.remBits
              rows := .cons (flatten2 ev.e0 ev.e1) recOut.rows }
        | _ => bad
      else if la == 2 then
        match domIdx with
        | .cons b0 (.cons b1 idRest) =>
          let ev := reconEvals4 (b0 + b1 + b1) folded sibs
          if ev.ok == 0 then bad
          else
            let logFolded := logCur - 2
            let f1 := friFold4 idRest logFolded beta ev.e0 ev.e1 ev.e2 ev.e3
            let ri := rollinArity f1 logFolded 2 beta roRest
            let recOut := verifyQueryMulti ri.folded betaRest opRest laRest idRest logFolded ri.rest logFinal maxLogArity
            { ok := recOut.ok, folded := recOut.folded, remBits := recOut.remBits
              rows := .cons (flatten4 ev.e0 ev.e1 ev.e2 ev.e3) recOut.rows }
        | _ => bad
      else if la == 3 then
        match domIdx with
        | .cons b0 (.cons b1 (.cons b2 idRest)) =>
          let ev := reconEvals8 (b0 + 2 * b1 + 4 * b2) folded sibs
          if ev.ok == 0 then bad
          else
            let logFolded := logCur - 3
            let f1 := friFold8 idRest logFolded beta ev.e0 ev.e1 ev.e2 ev.e3 ev.e4 ev.e5 ev.e6 ev.e7
            let ri := rollinArity f1 logFolded 3 beta roRest
            let recOut := verifyQueryMulti ri.folded betaRest opRest laRest idRest logFolded ri.rest logFinal maxLogArity
            { ok := recOut.ok, folded := recOut.folded, remBits := recOut.remBits
              rows := .cons (flatten8 ev.e0 ev.e1 ev.e2 ev.e3 ev.e4 ev.e5 ev.e6 ev.e7) recOut.rows }
        | _ => bad
      else bad
    | _, _ => bad
termination_by structural openings

@[circuit_noinline]
def extractStepSibs (steps : CommitPhaseMultiStepList) : OpenedRound :=
  match steps with
  | .nil => .nil
  | .cons st rest => .cons st.siblingValues (extractStepSibs rest)
termination_by structural steps

@[circuit_noinline]
def extractStepArities (steps : CommitPhaseMultiStepList) : NatList :=
  match steps with
  | .nil => .nil
  | .cons st rest => .cons st.logArity (extractStepArities rest)
termination_by structural steps

@[circuit_noinline]
def sumNatList : NatList → Nat
  | .nil => 0
  | .cons x rest => x + sumNatList rest
termination_by structural xs => xs

@[circuit_noinline]
def peelStepSibs (stepSibs : OpenedRound) : PeelStepSibsOut :=
  match stepSibs with
  | .nil => { ok := 1, qSibs := .nil, rem := .nil }
  | .cons sibs rest =>
    match sibs with
    | .nil => { ok := 0, qSibs := .nil, rem := .nil }
    | .cons qSib sibsRest =>
      let t := peelStepSibs rest
      { ok := t.ok, qSibs := .cons qSib t.qSibs, rem := .cons sibsRest t.rem }
termination_by structural stepSibs

@[circuit_noinline]
def verifyOneQuery (idxBits : BitList) (rowsS1 rowsS2 rowsQ rowsP : U64ListList)
    (qSibs : ExtGlListList) (arities : NatList) (initBuckets : BucketList)
    (heightInfos : HeightInfoList) (colWs : ExtGlList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt)
    (prepIndices : OptIdxList) (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logGmax logFinal maxLogArity : Nat) (betas finalPoly : ExtGlList)
    (pinning : Nat) (z0 : ExtGl) : VerifyQueryOut :=
  let bad : VerifyQueryOut := { ok := 0, folded := extZero, remBits := .nil, rows := .nil }
  let b1 := if pinning == 1 then openBatch3pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs
    else openBatch2pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs
  if b1.ok == 0 then bad else
  let b2 := openBatch2pt b1.buckets logBlowup logDegrees rowsS2 stage2 colWs
  if b2.ok == 0 then bad else
  let b3 := openQuotient b2.buckets logBlowup logDegrees rowsQ qOpened colWs
  if b3.ok == 0 then bad else
  let b4 := openPrepBatch b3.buckets rowsP prepOpt prepIndices logDegrees logBlowup colWs pinning
  if b4.ok == 0 then bad else
  let fin := finalizeBuckets b4.buckets heightInfos idxBits logGmax logBlowup zeta pinning z0
  if fin.ok == 0 then bad else
  match fin.rollBuckets with
  | .nil => bad
  | .cons b0 roRest =>
    if b0.height != logGmax then bad
    else
      let vq := verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax roRest logFinal maxLogArity
      if vq.ok == 0 then bad
      else
        let xFinal := glExpByBits (glTwoAdicGen logFinal) (bitListRevOnto vq.remBits .nil)
        let expected := evalFinalPoly finalPoly xFinal
        if extEq vq.folded expected == 1 then vq else bad

structure PrepSliceOut where
  ok : Nat
  row : U64ListList
  rest : U64List3
  deriving BEq, DecidableEq, Repr

structure PrepBatchCheckOut where
  ok : Nat
  rows : U64List3
  deriving BEq, DecidableEq, Repr

@[circuit_noinline]
def queryLoop (indices : BitListList) (s1rows s2rows qrows prows : U64List3)
    (stepSibs : OpenedRound) (arities : NatList) (initBuckets : BucketList)
    (heightInfos : HeightInfoList) (colWs : ExtGlList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt)
    (prepIndices : OptIdxList) (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logGmax logFinal maxLogArity : Nat) (betas finalPoly : ExtGlList)
    (pinning : Nat) (z0 : ExtGl) : QueryLoopOut :=
  match indices with
  | .nil =>
    match s1rows, s2rows, qrows, prows with
    | .nil, .nil, .nil, .nil => { ok := 1, allRows := .nil }
    | _, _, _, _ => { ok := 0, allRows := .nil }
  | .cons idxBits irest =>
    match s1rows, s2rows, qrows with
    | .cons rS1 s1rest, .cons rS2 s2rest, .cons rQ qrest =>
      let ps : PrepSliceOut := match prepOpt with
        | .noPreprocessed => { ok := 1, row := .nil, rest := prows }
        | .somePreprocessed _ =>
          match prows with
          | .cons rp rpr => { ok := 1, row := rp, rest := rpr }
          | .nil => { ok := 0, row := .nil, rest := .nil }
      if ps.ok == 0 then { ok := 0, allRows := .nil }
      else
        let peeled := peelStepSibs stepSibs
        if peeled.ok == 0 then { ok := 0, allRows := .nil }
        else
          let qOut := verifyOneQuery idxBits rS1 rS2 rQ ps.row peeled.qSibs arities initBuckets
            heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta
            logBlowup logGmax logFinal maxLogArity betas finalPoly pinning z0
          if qOut.ok == 0 then { ok := 0, allRows := .nil }
          else
            let tail := queryLoop irest s1rest s2rest qrest ps.rest peeled.rem arities initBuckets
              heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta
              logBlowup logGmax logFinal maxLogArity betas finalPoly pinning z0
            { ok := tail.ok, allRows := .cons qOut.rows tail.allRows }
    | _, _, _ => { ok := 0, allRows := .nil }
termination_by structural indices

@[circuit_noinline]
def sampleQueryIndices (st : ChallengerState) (n logGmax : Nat) : BitListList :=
  match n with
  | 0 => .nil
  | n' + 1 =>
    let s := chSampleBits st logGmax
    .cons s.bits (sampleQueryIndices s.state n' logGmax)
termination_by structural n

@[circuit_noinline]
def dropIndexBits (indices : BitListList) (n : Nat) : BitListList :=
  match indices with
  | .nil => .nil
  | .cons bits rest => .cons (bitListDrop n bits) (dropIndexBits rest n)
termination_by structural indices

@[circuit_noinline]
def peelRoundRows (allRows : U64List3) : PeelRoundRowsOut :=
  match allRows with
  | .nil => { ok := 1, roundRows := .nil, remRows := .nil }
  | .cons qrows rest =>
    match qrows with
    | .nil => { ok := 0, roundRows := .nil, remRows := .nil }
    | .cons rRow qrest =>
      let t := peelRoundRows rest
      { ok := t.ok
        roundRows := .cons (.cons rRow .nil) t.roundRows
        remRows := .cons qrest t.remRows }
termination_by structural allRows

/-- Exact `Pcs::verify_commit_multi`, generalized to `log_arity ∈ {1, 2, 3}`. -/
@[circuit_noinline]
def verifyCommitMulti (steps : CommitPhaseMultiStepList) (comms : MerkleCapList)
    (allRows : U64List3) (indices : BitListList) (logCur maxLogArity : Nat) : Nat :=
  match steps with
  | .nil => match comms with | .nil => 1 | .cons _ _ => 0
  | .cons st srest =>
    match comms with
    | .nil => 0
    | .cons c crest =>
      let la := st.logArity
      if la == 0 || la > maxLogArity || logCur < la then 0
      else if extGlListListLen st.siblingValues != bitListListLen indices then 0
      else
        let nextIndices := dropIndexBits indices la
        let lh := logCur - la
        let peeled := peelRoundRows allRows
        if peeled.ok == 0 then 0
        else if mmcsVerifyMulti c peeled.roundRows (.cons lh .nil) nextIndices st.openingProof lh == 0 then 0
        else verifyCommitMulti srest crest peeled.remRows nextIndices lh maxLogArity
termination_by structural steps

@[circuit_noinline]
def pow2NatExact : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2NatExact k
termination_by structural k => k

/-- Scalar `< 2^56` power-of-two helper using repeated addition (`x + x`) so `BigNatLower`
does not seed `BigNat` via `cyclicNatMulSites` on `pcsFriVerify` and `shardRowsCheck`. -/
@[circuit_noinline]
def pow2NatSmall : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let x := pow2NatSmall k
    x + x
termination_by structural k => k

theorem pow2NatSmall_eq_pow2NatExact (k : Nat) : pow2NatSmall k = pow2NatExact k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow2NatSmall, pow2NatExact, ih]
    omega

/-- Exact `Pcs::pcs_fri_verify` generalized to `maxLogArity ∈ {1, 2, 3}` and arbitrary `logFinalPolyLen`.
Under stage-1 pinning (`pinning = 1`) every matrix of `stage1` and of the fixed round carries its
values at `z₀` as a third row (`pinnedOpenings`): they are observed with the other opened values,
counted in the opening weights and reduced at `z₀`. -/
@[circuit_noinline]
def pcsFriVerify (postZetaInput : ByteList) (stage1 stage2 qOpened : OpenedRound)
    (prepOpt : PreprocessedOpt) (opening : FriProof)
    (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) : Nat :=
  let numRounds := merkleCapListLen opening.commitPhaseCommits
  let prepCnt := match prepOpt with | .noPreprocessed => 0 | .somePreprocessed _ => 1
  if u64ListLen opening.commitPowWitnesses != numRounds then 0
  else if batchOpeningListLen opening.inputOpenings != 3 + prepCnt then 0
  else if commitStepListLen opening.commitPhaseOpenings != numRounds then 0
  else if extGlListLen opening.finalPoly != pow2NatSmall logFinalPolyLen then 0
  else
    let obs := roundOnto stage1 (roundOnto stage2 (roundOnto qOpened (prepOnto prepOpt .nil)))
    let inp0 := byteListAppend postZetaInput obs
    let distinctHs := collectHeightsDesc logDegrees logBlowup .nil
    let maxW0 := roundMaxWidth stage1 0
    let maxW1 := roundMaxWidth stage2 maxW0
    let maxW2 := roundMaxWidth qOpened maxW1
    let maxW := match prepOpt with
      | .noPreprocessed => maxW2
      | .somePreprocessed pr => roundMaxWidth pr maxW2
    let maxOpen := maxOpeningsAcrossHeights distinctHs logBlowup logDegrees prepOpt prepIndices pinning 0
    let kCol := tensorNumChallenges maxW
    let kOpen := tensorNumChallenges maxOpen
    if kCol + kOpen ≥ 33 then 0 else
    let colRes := sampleExtN { input := inp0, output := .nil } kCol
    if colRes.ok == 0 then 0 else
    let openRes := sampleExtN colRes.state kOpen
    if openRes.ok == 0 then 0 else
    let colWeights := tensorWeights colRes.vals maxW
    let openWeights := tensorWeights openRes.vals maxOpen
    let betaRes := pcsBetas openRes.state.input opening.commitPhaseCommits opening.commitPowWitnesses commitPowBits
    if betaRes.ok == 0 then 0 else
    let inp1 := byteListAppend betaRes.state.input (extRowOnto opening.finalPoly .nil)
    let inp2 := obsLogArities inp1 opening.commitPhaseOpenings
    let qpwRes := pcsCheckWitness inp2 opening.queryPowWitness queryPowBits
    if qpwRes.ok == 0 then 0 else
    let arities := extractStepArities opening.commitPhaseOpenings
    let logFinal := logBlowup + logFinalPolyLen
    let logGmax := sumNatList arities + logFinal
    if logGmax ≥ 33 then 0
    else if heightsFit logDegrees logBlowup logGmax == 0 then 0
    else
      let indices := sampleQueryIndices qpwRes.state numQueries logGmax
      match opening.inputOpenings with
      | .cons boS1 (.cons boS2 (.cons boQ io3)) =>
        let hall := heightsAll logDegrees logBlowup
        if mmcsVerifyMulti s1c boS1.openedValues hall indices boS1.openingProof logGmax == 0 then 0
        else if mmcsVerifyMulti s2c boS2.openedValues hall indices boS2.openingProof logGmax == 0 then 0
        else if mmcsVerifyMulti qc boQ.openedValues hall indices boQ.openingProof logGmax == 0 then 0
        else
          let pCheck : PrepBatchCheckOut := match prepOpt with
            | .noPreprocessed =>
              match io3 with
              | .nil => { ok := 1, rows := .nil }
              | .cons _ _ => { ok := 0, rows := .nil }
            | .somePreprocessed _ =>
              match io3 with
              | .cons boP .nil =>
                let ph := heightsPrep logDegrees logBlowup prepIndices
                let lp := heightsMax ph
                let pIndices := dropIndexBits indices (logGmax - lp)
                let ok := mmcsVerifyMulti prepCommit boP.openedValues ph pIndices boP.openingProof lp
                { ok := ok, rows := boP.openedValues }
              | _ => { ok := 0, rows := .nil }
          if pCheck.ok == 0 then 0
          else
            let initBuckets := buildInitBuckets distinctHs openWeights
            let heightInfos := buildHeightInfos distinctHs logBlowup zeta
            let stepSibs := extractStepSibs opening.commitPhaseOpenings
            let qLoop := queryLoop indices boS1.openedValues boS2.openedValues boQ.openedValues pCheck.rows
              stepSibs arities initBuckets heightInfos colWeights stage1 stage2 qOpened prepOpt
              prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betaRes.vals opening.finalPoly
              pinning z0
            if qLoop.ok == 0 then 0
            else verifyCommitMulti opening.commitPhaseOpenings opening.commitPhaseCommits qLoop.allRows
              indices logGmax maxLogArity
      | _ => 0

/-! ## Section 4: Exact Multi-Circuit AIR + LogUp `StarkVerifier` (`StarkVerifier.lean`) -/

structure TraceSelectors where
  isFirst : ExtGl
  isLast : ExtGl
  isTrans : ExtGl
  invVan : ExtGl
  gen : Nat
  zetaPowN : ExtGl
  deriving BEq, DecidableEq, Repr

structure ExtTriple where
  e0 : ExtGl
  e1 : ExtGl
  e2 : ExtGl
  deriving BEq, DecidableEq, Repr

structure EvalCtx where
  main : ExtGlList
  mainNext : ExtGlList
  prep : ExtGlList
  prepNext : ExtGlList
  s2 : ExtGlList
  s2Next : ExtGlList
  publics : ExtGlList
  isf : ExtGl
  isl : ExtGl
  ist : ExtGl
  deriving BEq, DecidableEq, Repr

structure PrepRowsOut where
  ok : Nat
  prep : ExtGlList
  prepNext : ExtGlList
  nextOpt : PreprocessedOpt
  deriving BEq, DecidableEq, Repr

structure VerifyShardOut where
  ok : Nat
  lastAcc : ExtGl
  deriving BEq, DecidableEq, Repr

structure VerifyBatchOut where
  ok : Nat
  claims : U64ListList
  deriving BEq, DecidableEq, Repr

@[circuit_noinline]
def sysNodeLookup (nodes : SysNodeList) : Nat → SysNode
  | 0 => match nodes with | .nil => .const 0 | .cons nd _ => nd
  | idx + 1 => match nodes with | .nil => .const 0 | .cons _ rest => sysNodeLookup rest idx
termination_by structural idx => idx

@[circuit_noinline]
def extGlListLookup (xs : ExtGlList) : Nat → ExtGl
  | 0 => match xs with | .nil => extZero | .cons x _ => x
  | idx + 1 => match xs with | .nil => extZero | .cons _ rest => extGlListLookup rest idx
termination_by structural idx => idx

/-- Exact `StarkVerifier::trace_selectors` over Goldilocks `ExtGl`. -/
@[circuit_noinline]
def traceSelectors (zeta : ExtGl) (logDeg : Nat) : TraceSelectors :=
  let zetaPowN := extExpPow2 zeta logDeg
  let zh := extSub zetaPowN extOne
  let g := glTwoAdicGen logDeg
  let ginv := glInv g
  let isFirst := extMul zh (extInvDirect (extSub zeta extOne))
  let isLast := extMul zh (extInvDirect (extSub zeta (extOfBase ginv)))
  let isTrans := extSub zeta (extOfBase ginv)
  let invVan := extInvDirect zh
  { isFirst := isFirst, isLast := isLast, isTrans := isTrans
    invVan := invVan, gen := g, zetaPowN := zetaPowN }

@[circuit_inline]
def oodFold (acc alpha x : ExtGl) : ExtGl :=
  extAdd (extMul acc alpha) x

/-- Exact `StarkVerifier::from_ext_basis`: reassemble `c0 + c1·X + c2·X²` in `F_p[X]/(X³ - X - 1)`. -/
@[circuit_noinline]
def fromExtBasis (c0 c1 c2 : ExtGl) : ExtGl :=
  { c0 := glAdd (glAdd c0.c0 c1.c2) c2.c1
    c1 := glAdd (glAdd (glAdd (glAdd c0.c1 c1.c0) c1.c2) c2.c1) c2.c2
    c2 := glAdd (glAdd (glAdd c0.c2 c1.c1) c2.c0) c2.c2 }

@[circuit_noinline]
def reconstructExtRowFuel (fuel : Nat) (raw : ExtGlList) : ExtGlList :=
  match fuel with
  | 0 => .nil
  | fuel' + 1 =>
    match raw with
    | .nil => .nil
    | .cons c0 (.cons c1 (.cons c2 rest)) =>
      .cons (fromExtBasis c0 c1 c2) (reconstructExtRowFuel fuel' rest)
    | _ => .nil
termination_by structural fuel

/-- Evaluate AIR `SysNode` DAG node `i` with structural `fuel = nodeCount`
(`StarkVerifier::eval_at`, covering all 10 `SysNode` constructors). -/
@[circuit_noinline]
def evalAtFuel (nodes : SysNodeList) (ctx : EvalCtx) (fuel i : Nat) : ExtGl :=
  match fuel with
  | 0 => extZero
  | fuel' + 1 =>
    match sysNodeLookup nodes i with
    | .const c => extOfBase c
    | .var src off idx =>
      let sel := src + src + off
      if sel == 0 then extGlListLookup ctx.prep idx
      else if sel == 1 then extGlListLookup ctx.prepNext idx
      else if sel == 2 then extGlListLookup ctx.main idx
      else if sel == 3 then extGlListLookup ctx.mainNext idx
      else if sel == 4 then extGlListLookup ctx.s2 idx
      else extGlListLookup ctx.s2Next idx
    | .pub idx => extGlListLookup ctx.publics idx
    | .isFirstRow => ctx.isf
    | .isLastRow => ctx.isl
    | .isTransition => ctx.ist
    | .add a b => extAdd (evalAtFuel nodes ctx fuel' a) (evalAtFuel nodes ctx fuel' b)
    | .sub a b => extSub (evalAtFuel nodes ctx fuel' a) (evalAtFuel nodes ctx fuel' b)
    | .mul a b => extMul (evalAtFuel nodes ctx fuel' a) (evalAtFuel nodes ctx fuel' b)
    | .neg a => extNeg (evalAtFuel nodes ctx fuel' a)
termination_by structural fuel

@[circuit_noinline]
def foldRoots (acc alpha : ExtGl) (zeros : NatList) (nodes : SysNodeList)
    (ctx : EvalCtx) (fuel : Nat) : ExtGl :=
  match zeros with
  | .nil => acc
  | .cons z rest =>
    let v := evalAtFuel nodes ctx fuel z
    foldRoots (oodFold acc alpha v) alpha rest nodes ctx fuel
termination_by structural zeros

/-- Exact `StarkVerifier::triple_mul`: 6-mul Karatsuba in `ExtGl[Y]/(Y³ - Y - 1)`. -/
@[circuit_noinline]
def tripleMul (a b : ExtTriple) : ExtTriple :=
  let v0 := extMul a.e0 b.e0
  let v1 := extMul a.e1 b.e1
  let v2 := extMul a.e2 b.e2
  let m01 := extSub (extSub (extMul (extAdd a.e0 a.e1) (extAdd b.e0 b.e1)) v0) v1
  let m02 := extSub (extSub (extMul (extAdd a.e0 a.e2) (extAdd b.e0 b.e2)) v0) v2
  let m12 := extSub (extSub (extMul (extAdd a.e1 a.e2) (extAdd b.e1 b.e2)) v1) v2
  { e0 := extAdd v0 m12
    e1 := extAdd (extAdd m01 m12) v2
    e2 := extAdd (extAdd m02 v1) v2 }

@[circuit_noinline]
def logupFingerprint (args : NatList) (gv : ExtTriple) (nodes : SysNodeList)
    (ctx : EvalCtx) (fuel : Nat) : ExtTriple :=
  match args with
  | .nil => { e0 := extZero, e1 := extZero, e2 := extZero }
  | .cons a rest =>
    let f := logupFingerprint rest gv nodes ctx fuel
    let m := tripleMul f gv
    let av := evalAtFuel nodes ctx fuel a
    { e0 := extAdd m.e0 av, e1 := m.e1, e2 := m.e2 }
termination_by structural args

@[circuit_noinline]
def logupStepsFold (acc alpha : ExtGl) (lks : SysLookupList) (j lcount g rem k : Nat)
    (pv rv inj bv gv : ExtTriple) (nodes : SysNodeList) (ctx : EvalCtx) (fuel : Nat) : ExtGl :=
  match lks with
  | .nil => acc
  | .cons lk rest =>
    let f := logupFingerprint lk.args gv nodes ctx fuel
    let mv : ExtTriple := { e0 := extAdd f.e0 bv.e0, e1 := extAdd f.e1 bv.e1, e2 := extAdd f.e2 bv.e2 }
    let mult := evalAtFuel nodes ctx fuel lk.multNode
    let rm := tripleMul rv mv
    let nr : ExtTriple :=
      { e0 := extAdd rm.e0 (extMul mult pv.e0)
        e1 := extAdd rm.e1 (extMul mult pv.e1)
        e2 := extAdd rm.e2 (extMul mult pv.e2) }
    let np := tripleMul pv mv
    if j + 1 == lcount then
      let g3 := g + g + g
      let s0 := extGlListLookup ctx.s2 g3
      let s1 := extGlListLookup ctx.s2 (g3 + 1)
      let s2v := extGlListLookup ctx.s2 (g3 + 2)
      let t0 := extAdd (extGlListLookup ctx.s2Next 0) inj.e0
      let t1 := extAdd (extGlListLookup ctx.s2Next 1) inj.e1
      let t2 := extAdd (extGlListLookup ctx.s2Next 2) inj.e2
      let c := tripleMul np { e0 := extSub t0 s0, e1 := extSub t1 s1, e2 := extSub t2 s2v }
      oodFold (oodFold (oodFold acc alpha (extSub c.e0 nr.e0)) alpha (extSub c.e1 nr.e1))
        alpha (extSub c.e2 nr.e2)
    else if rem == 1 then
      let g3 := g + g + g
      let s0 := extGlListLookup ctx.s2 g3
      let s1 := extGlListLookup ctx.s2 (g3 + 1)
      let s2v := extGlListLookup ctx.s2 (g3 + 2)
      let t0 := extGlListLookup ctx.s2 (g3 + 3)
      let t1 := extGlListLookup ctx.s2 (g3 + 4)
      let t2 := extGlListLookup ctx.s2 (g3 + 5)
      let c := tripleMul np { e0 := extSub t0 s0, e1 := extSub t1 s1, e2 := extSub t2 s2v }
      let acc1 := oodFold (oodFold (oodFold acc alpha (extSub c.e0 nr.e0)) alpha (extSub c.e1 nr.e1))
        alpha (extSub c.e2 nr.e2)
      logupStepsFold acc1 alpha rest (j + 1) lcount (g + 1) k k
        { e0 := extOne, e1 := extZero, e2 := extZero }
        { e0 := extZero, e1 := extZero, e2 := extZero }
        inj bv gv nodes ctx fuel
    else
      logupStepsFold acc alpha rest (j + 1) lcount g (rem - 1) k np nr inj bv gv nodes ctx fuel
termination_by structural lks

/-- Exact `StarkVerifier::ood_composition`. -/
@[circuit_noinline]
def oodComposition (nodes : SysNodeList) (nodeCount : Nat) (zeros : NatList)
    (lks : SysLookupList) (k : Nat) (ctx : EvalCtx) (lch fch accp naccp alpha : ExtGl)
    (inorm : Nat) : ExtGl :=
  let base := foldRoots extZero alpha zeros nodes ctx (nodeCount + 1)
  let bv : ExtTriple := { e0 := extOfBase lch.c0, e1 := extOfBase lch.c1, e2 := extOfBase lch.c2 }
  let gv : ExtTriple := { e0 := extOfBase fch.c0, e1 := extOfBase fch.c1, e2 := extOfBase fch.c2 }
  let inj : ExtTriple :=
    { e0 := extMul ctx.isl (extMul (extSub (extOfBase naccp.c0) (extOfBase accp.c0)) (extOfBase inorm))
      e1 := extMul ctx.isl (extMul (extSub (extOfBase naccp.c1) (extOfBase accp.c1)) (extOfBase inorm))
      e2 := extMul ctx.isl (extMul (extSub (extOfBase naccp.c2) (extOfBase accp.c2)) (extOfBase inorm)) }
  match lks with
  | .nil =>
    let a1 := oodFold base alpha (extAdd (extSub (extGlListLookup ctx.s2Next 0) (extGlListLookup ctx.s2 0)) inj.e0)
    let a2 := oodFold a1 alpha (extAdd (extSub (extGlListLookup ctx.s2Next 1) (extGlListLookup ctx.s2 1)) inj.e1)
    oodFold a2 alpha (extAdd (extSub (extGlListLookup ctx.s2Next 2) (extGlListLookup ctx.s2 2)) inj.e2)
  | .cons _ _ =>
    logupStepsFold base alpha lks 0 (sysLookupListLen lks) 0 k k
      { e0 := extOne, e1 := extZero, e2 := extZero }
      { e0 := extZero, e1 := extZero, e2 := extZero }
      inj bv gv nodes ctx (nodeCount + 1)

@[circuit_inline]
def buildPublics (lch fch accp naccp : ExtGl) : ExtGlList :=
  .cons (extOfBase lch.c0) (.cons (extOfBase lch.c1) (.cons (extOfBase lch.c2)
  (.cons (extOfBase fch.c0) (.cons (extOfBase fch.c1) (.cons (extOfBase fch.c2)
  (.cons (extOfBase accp.c0) (.cons (extOfBase accp.c1) (.cons (extOfBase accp.c2)
  (.cons (extOfBase naccp.c0) (.cons (extOfBase naccp.c1) (.cons (extOfBase naccp.c2) .nil)))))))))))

@[circuit_noinline]
def quotientEval (slices : ExtGlList) (zetaPowN pow : ExtGl) : ExtGl :=
  match slices with
  | .nil => extZero
  | .cons c rest => extAdd (extMul pow c) (quotientEval rest zetaPowN (extMul pow zetaPowN))
termination_by structural slices

@[circuit_inline]
def quotientDegreeOf (md : Nat) : Nat :=
  if md ≤ 2 then 1
  else if md == 3 then 2
  else if md ≤ 5 then 4
  else if md ≤ 9 then 8
  else if md ≤ 17 then 16
  else 32

@[circuit_noinline]
def oodPrepRows (prepOpt : PreprocessedOpt) (oi : OptIdx) : PrepRowsOut :=
  match oi with
  | .noIdx => { ok := 1, prep := .nil, prepNext := .nil, nextOpt := prepOpt }
  | .someIdx _ =>
    match prepOpt with
    | .noPreprocessed => { ok := 0, prep := .nil, prepNext := .nil, nextOpt := .noPreprocessed }
    | .somePreprocessed round =>
      match round with
      | .cons (.cons p0 (.cons p1 .nil)) roundRest =>
        { ok := 1, prep := p0, prepNext := p1, nextOpt := .somePreprocessed roundRest }
      | _ => { ok := 0, prep := .nil, prepNext := .nil, nextOpt := .noPreprocessed }

/-- Exact `StarkVerifier::ood_loop`. -/
@[circuit_noinline]
def oodLoop (circuits : SysCircuitList) (prepIndices : OptIdxList) (logDegrees : NatList)
    (accs : ExtGlList) (stage1 stage2 : OpenedRound) (prepOpt : PreprocessedOpt)
    (qOpened : OpenedRound) (accp lch fch alpha zeta : ExtGl) : Nat :=
  match circuits with
  | .nil =>
    match prepIndices, logDegrees, accs, stage1, stage2, qOpened with
    | .nil, .nil, .nil, .nil, .nil, .nil =>
      match prepOpt with
      | .noPreprocessed => 1
      | .somePreprocessed .nil => 1
      | .somePreprocessed (.cons _ _) => 0
    | _, _, _, _, _, _ => 0
  | .cons circ rest =>
    match prepIndices, logDegrees, accs, stage1, stage2, qOpened with
    | .cons pi piRest, .cons ld ldRest, .cons naccp accRest,
      .cons (.cons main (.cons mainNext .nil)) s1Rest,
      .cons (.cons s2row (.cons s2next .nil)) s2Rest,
      .cons (.cons qrow .nil) qRest =>
      if ld ≥ 32 then 0
      else
        let pr := oodPrepRows prepOpt pi
        if pr.ok == 0 then 0
        else if extGlListLen main != circ.mainWidth || extGlListLen mainNext != circ.mainWidth then 0
        else if extGlListLen s2row != circ.stage2Width || extGlListLen s2next != circ.stage2Width then 0
        else if extGlListLen pr.prep != circ.prepWidth || extGlListLen pr.prepNext != circ.prepWidth then 0
        else
          let sel := traceSelectors zeta ld
          if extIsZero (extSub sel.zetaPowN extOne) == 1 then 0
          else
            let publics := buildPublics lch fch accp naccp
            let height := glPow2 ld
            if circ.prepHeight != 0 && height != circ.prepHeight then 0
            else
              let inorm := glInv (glMul height sel.gen)
              let ctx : EvalCtx :=
                { main := main, mainNext := mainNext, prep := pr.prep, prepNext := pr.prepNext
                  s2 := s2row, s2Next := s2next, publics := publics
                  isf := sel.isFirst, isl := sel.isLast, ist := sel.isTrans }
              let comp := oodComposition circ.nodes circ.nodeCount circ.zeros circ.lookups
                circ.lookupGroupSize ctx lch fch accp naccp alpha inorm
              let qd := quotientDegreeOf circ.maxDegree
              if extGlListLen qrow != qd + qd + qd then 0
              else
                let slices := reconstructExtRowFuel qd qrow
                let quot := quotientEval slices sel.zetaPowN extOne
                if extEq (extMul comp sel.invVan) quot == 0 then 0
                else oodLoop rest piRest ldRest accRest s1Rest s2Rest pr.nextOpt qRest naccp lch fch alpha zeta
    | _, _, _, _, _, _ => 0
termination_by structural circuits

@[circuit_noinline]
def fingerprintVals (fch : ExtGl) (vals : U64List) : ExtGl :=
  match vals with
  | .nil => extZero
  | .cons v rest => extAdd (extOfBase (glValBytes v)) (extMul fch (fingerprintVals fch rest))
termination_by structural vals

@[circuit_noinline]
def claimsAcc (acc : ExtGl) (claims : U64ListList) (lch fch : ExtGl) : VerifyShardOut :=
  match claims with
  | .nil => { ok := 1, lastAcc := acc }
  | .cons c rest =>
    if u64ListAllLtP c == 0 then { ok := 0, lastAcc := extZero }
    else
      let msg := extAdd lch (fingerprintVals fch c)
      if extIsZero msg == 1 then { ok := 0, lastAcc := extZero }
      else claimsAcc (extAdd acc (extInvDirect msg)) rest lch fch
termination_by structural claims

@[circuit_noinline]
def messagesAcc (acc : ExtGl) (ms : BatchMessageList) (lch fch : ExtGl) : VerifyShardOut :=
  match ms with
  | .nil => { ok := 1, lastAcc := acc }
  | .cons m rest =>
    let msg := extAdd lch (fingerprintVals fch m.args)
    if extIsZero msg == 1 then { ok := 0, lastAcc := extZero }
    else
      let term := extScale (extInvDirect msg) (glValBytes m.multiplicity)
      messagesAcc (extAdd acc term) rest lch fch
termination_by structural ms

@[circuit_noinline]
def assertBits : NatList → Nat
  | .nil => 1
  | .cons b rest => if b == 0 || b == 1 then assertBits rest else 0
termination_by structural xs => xs

@[circuit_noinline]
def assertSameNatList (a b : NatList) : Nat :=
  match a with
  | .nil => match b with | .nil => 1 | .cons _ _ => 0
  | .cons x ra =>
    match b with
    | .nil => 0
    | .cons y rb => if x == y then assertSameNatList ra rb else 0
termination_by structural a

@[circuit_noinline]
def assertSameCap (a b : DigestBytesList) : Nat :=
  match a with
  | .nil => match b with | .nil => 1 | .cons _ _ => 0
  | .cons x ra =>
    match b with
    | .nil => 0
    | .cons y rb => if digestBytesEq x y == 1 then assertSameCap ra rb else 0
termination_by structural a

@[circuit_noinline]
def assertLogDegreesOk : NatList → Nat
  | .nil => 1
  | .cons ld rest => if ld ≤ 32 then assertLogDegreesOk rest else 0
termination_by structural xs => xs

@[circuit_noinline]
def countOnes : NatList → Nat
  | .nil => 0
  | .cons b rest => b + countOnes rest
termination_by structural xs => xs

structure SelectActiveCircsOut where
  ok : Nat
  circuits : SysCircuitList
  deriving BEq, DecidableEq, Repr

@[circuit_noinline]
def selectActiveCircuits (circuits : SysCircuitList) (active : NatList) : SelectActiveCircsOut :=
  match circuits with
  | .nil => match active with | .nil => { ok := 1, circuits := .nil } | .cons _ _ => { ok := 0, circuits := .nil }
  | .cons c crest =>
    match active with
    | .nil => { ok := 0, circuits := .nil }
    | .cons b arest =>
      if b == 0 then
        if c.prepHeight != 0 then { ok := 0, circuits := .nil }
        else selectActiveCircuits crest arest
      else
        let t := selectActiveCircuits crest arest
        { ok := t.ok, circuits := .cons c t.circuits }
termination_by structural circuits

structure SelectActivePrepOut where
  ok : Nat
  prepIndices : OptIdxList
  deriving BEq, DecidableEq, Repr

@[circuit_noinline]
def selectActivePrep (prepIndices : OptIdxList) (active : NatList) : SelectActivePrepOut :=
  match prepIndices with
  | .nil => match active with | .nil => { ok := 1, prepIndices := .nil } | .cons _ _ => { ok := 0, prepIndices := .nil }
  | .cons p prest =>
    match active with
    | .nil => { ok := 0, prepIndices := .nil }
    | .cons b arest =>
      if b == 0 then
        match p with
        | .noIdx => selectActivePrep prest arest
        | .someIdx _ => { ok := 0, prepIndices := .nil }
      else
        let t := selectActivePrep prest arest
        { ok := t.ok, prepIndices := .cons p t.prepIndices }
termination_by structural prepIndices

@[circuit_noinline]
def lastAcc : ExtGlList → ExtGl
  | .nil => extZero
  | .cons e .nil => e
  | .cons _ rest => lastAcc rest
termination_by structural xs => xs

/-! ### Batch Row Bounds, AdmissionSpec Parity & MEMSEG Closure Checks (`StarkVerifier.lean`) -/

structure NatPair where
  fst : Nat
  snd : Nat
  deriving BEq, DecidableEq, Repr

@[circuit_noinline]
def natInList (xs : NatList) (target : Nat) : Nat :=
  match xs with
  | .nil => 0
  | .cons x rest => if x == target then 1 else natInList rest target
termination_by structural xs

@[circuit_noinline]
def natListLookup (xs : NatList) : Nat → Nat
  | 0 => match xs with | .nil => 0 | .cons x _ => x
  | idx + 1 => match xs with | .nil => 0 | .cons _ rest => natListLookup rest idx
termination_by structural idx => idx

@[circuit_inline]
def priorNat (xs : NatList) (n child : Nat) : Nat :=
  if child < n then natListLookup xs (n - 1 - child) else 0

@[circuit_inline]
def romLanesOf (w : Nat) : Nat :=
  if w ≤ 4 then 8 else if w ≤ 12 then 4 else 1

/-! #### Pure Monomorphic ADTs Mirroring `StarkVerifier.lean` `AdmissionSpec` Parity -/

structure AffTerm where
  col : Nat
  coeff : Nat
  deriving BEq, DecidableEq, Repr

inductive AffTermList where
  | nil
  | cons (hd : AffTerm) (tl : AffTermList)
  deriving BEq, DecidableEq, Repr

@[circuit_noinline]
def affTermListLen : AffTermList → Nat
  | .nil => 0
  | .cons _ rest => 1 + affTermListLen rest
termination_by structural xs => xs

inductive OptAff where
  | none
  | some (c : Nat) (ts : AffTermList)
  deriving BEq, DecidableEq, Repr

inductive OptAffList where
  | nil
  | cons (hd : OptAff) (tl : OptAffList)
  deriving BEq, DecidableEq, Repr

structure AffNode where
  c : Nat
  ts : AffTermList
  deriving BEq, DecidableEq, Repr

inductive AffNodeList where
  | nil
  | cons (hd : AffNode) (tl : AffNodeList)
  deriving BEq, DecidableEq, Repr

structure FieldPair where
  fst : Nat
  snd : Nat
  deriving BEq, DecidableEq, Repr

inductive FieldPairList where
  | nil
  | cons (hd : FieldPair) (tl : FieldPairList)
  deriving BEq, DecidableEq, Repr

structure TagEq where
  xCol : Nat
  uCol : Nat
  val : Nat
  deriving BEq, DecidableEq, Repr

inductive TagEqList where
  | nil
  | cons (hd : TagEq) (tl : TagEqList)
  deriving BEq, DecidableEq, Repr

structure ExclEdge where
  uCol : Nat
  cols : NatList
  deriving BEq, DecidableEq, Repr

inductive ExclEdgeList where
  | nil
  | cons (hd : ExclEdge) (tl : ExclEdgeList)
  deriving BEq, DecidableEq, Repr

structure ZwoAff where
  sCol : Nat
  c : Nat
  ts : AffTermList
  deriving BEq, DecidableEq, Repr

inductive ZwoAffList where
  | nil
  | cons (hd : ZwoAff) (tl : ZwoAffList)
  deriving BEq, DecidableEq, Repr

structure TripleZero where
  f0 : AffNode
  f1 : AffNode
  f2 : AffNode
  deriving BEq, DecidableEq, Repr

inductive TripleZeroList where
  | nil
  | cons (hd : TripleZero) (tl : TripleZeroList)
  deriving BEq, DecidableEq, Repr

structure ColList where
  cols : NatList
  deriving BEq, DecidableEq, Repr

inductive ColListList where
  | nil
  | cons (hd : ColList) (tl : ColListList)
  deriving BEq, DecidableEq, Repr

structure ColListPair where
  acols : NatList
  rcols : NatList
  deriving BEq, DecidableEq, Repr

inductive ColListPairList where
  | nil
  | cons (hd : ColListPair) (tl : ColListPairList)
  deriving BEq, DecidableEq, Repr

structure BoolFacts where
  zvars : NatList
  vbool : NatList
  zwo : FieldPairList
  disj : FieldPairList
  zaffs : ZwoAffList
  mbools : AffNodeList
  deriving BEq, DecidableEq, Repr

structure Clique where
  cols : NatList
  maxCoeff : Nat
  deriving BEq, DecidableEq, Repr

inductive CliqueList where
  | nil
  | cons (hd : Clique) (tl : CliqueList)
  deriving BEq, DecidableEq, Repr

structure NegBucket where
  posCol : Nat
  placed : NatList
  deriving BEq, DecidableEq, Repr

inductive NegBucketList where
  | nil
  | cons (hd : NegBucket) (tl : NegBucketList)
  deriving BEq, DecidableEq, Repr

structure AffTermsAddOut where
  ok : Nat
  terms : AffTermList
  deriving BEq, DecidableEq, Repr

structure AffColsOut where
  ok : Nat
  cols : NatList
  deriving BEq, DecidableEq, Repr

structure AffVarConstOut where
  ok : Nat
  col : Nat
  val : Nat
  deriving BEq, DecidableEq, Repr

structure CollectMulOut where
  ok : Nat
  count : Nat
  factors : AffNodeList
  deriving BEq, DecidableEq, Repr

structure CheckMboolOut where
  mbools : AffNodeList
  mExcls : ColListPairList
  deriving BEq, DecidableEq, Repr

structure LiftMboolsOut where
  disj : FieldPairList
  unifMbools : ColListList
  deriving BEq, DecidableEq, Repr

structure SplitDiffMboolOut where
  ok : Nat
  pcols : NatList
  ncols : NatList
  deriving BEq, DecidableEq, Repr

structure LiftDiffMboolsOut where
  zwo : FieldPairList
  disj : FieldPairList
  unifMbools : ColListList
  leSums : ExclEdgeList
  deriving BEq, DecidableEq, Repr

structure PickMboolOut where
  ok : Nat
  mb : AffTermList
  deriving BEq, DecidableEq, Repr

structure PairDirState where
  vbool : NatList
  zwo : FieldPairList
  disj : FieldPairList
  zaffs : ZwoAffList
  excls : ExclEdgeList
  tags : TagEqList
  mbools : AffNodeList
  mExcls : ColListPairList
  leSums : ExclEdgeList
  deriving BEq, DecidableEq, Repr

structure PairState where
  zvars : NatList
  vbool : NatList
  zwo : FieldPairList
  disj : FieldPairList
  zaffs : ZwoAffList
  excls : ExclEdgeList
  tags : TagEqList
  mbools : AffNodeList
  mExcls : ColListPairList
  leSums : ExclEdgeList
  deriving BEq, DecidableEq, Repr

structure ScanZerosState where
  zvars : NatList
  vbool : NatList
  zwo : FieldPairList
  disj : FieldPairList
  zaffs : ZwoAffList
  excls : ExclEdgeList
  tags : TagEqList
  mbools : AffNodeList
  mExcls : ColListPairList
  leSums : ExclEdgeList
  lins : AffNodeList
  triples : TripleZeroList
  deriving BEq, DecidableEq, Repr

structure SplitLinSbOut where
  ok : Nat
  posCol : Nat
  negs : NatList
  deriving BEq, DecidableEq, Repr

structure LiftLinsOut where
  zwo : FieldPairList
  disj : FieldPairList
  deriving BEq, DecidableEq, Repr

structure PartitionAffOut where
  ok : Nat
  posTerms : AffTermList
  negCols : NatList
  posSmall : Nat
  deriving BEq, DecidableEq, Repr

structure PlaceNegOut where
  ok : Nat
  buckets : NegBucketList
  deriving BEq, DecidableEq, Repr

@[circuit_inline]
def fieldLeU24 (x : Nat) : Nat :=
  if x ≤ 16777216 then 1 else 0

@[circuit_inline]
def fieldLt16 (x : Nat) : Nat :=
  if x < 16 then 1 else 0

@[circuit_inline]
def fieldLe64 (x : Nat) : Nat :=
  if x ≤ 64 then 1 else 0

@[circuit_inline]
def fieldLe128 (x : Nat) : Nat :=
  if x ≤ 1024 then 1 else 0

@[circuit_inline]
def fieldIsNegLe64 (x : Nat) : NatPair :=
  let d := glNeg x
  if d != 0 && d ≤ 64 then { fst := 1, snd := d } else { fst := 0, snd := 0 }

/-- Exact `if sendSum ≤ 2^24 then 0 else ceil(sendSum / 2^24)` for `sendSum < 2^40`
(`StarkVerifier::overflow_weight_of`). -/
@[circuit_inline]
def overflowWeightOf (sendSum : Nat) : Nat :=
  if sendSum ≤ 16777216 then 0
  else (sendSum + 16777215) / 16777216

@[circuit_noinline]
def pairInList (ps : FieldPairList) (a b : Nat) : Nat :=
  match ps with
  | .nil => 0
  | .cons p rest => if p.fst == a && p.snd == b then 1 else pairInList rest a b
termination_by structural ps

@[circuit_inline]
def addFieldUniq (xs : NatList) (x : Nat) : NatList :=
  if natInList xs x == 1 then xs else .cons x xs

@[circuit_inline]
def addPairUniq (ps : FieldPairList) (a b : Nat) : FieldPairList :=
  if pairInList ps a b == 1 then ps else .cons { fst := a, snd := b } ps

@[circuit_noinline]
def affTermsScaleNonzero (ts : AffTermList) (s : Nat) : AffTermList :=
  match ts with
  | .nil => .nil
  | .cons t rest => .cons { col := t.col, coeff := glMul t.coeff s } (affTermsScaleNonzero rest s)
termination_by structural ts

@[circuit_inline]
def affTermsScale (ts : AffTermList) (s : Nat) : AffTermList :=
  if glIsZero s == 1 then .nil else affTermsScaleNonzero ts s

@[circuit_noinline]
def affTermsAddFuel (fuel : Nat) (a b : AffTermList) (rem : Nat) : AffTermsAddOut :=
  match a, b with
  | .nil, .nil => { ok := 1, terms := .nil }
  | .nil, .cons tb br =>
    match fuel, rem with
    | 0, _ => { ok := 0, terms := .nil }
    | _, 0 => { ok := 0, terms := .nil }
    | fuel' + 1, rem' + 1 =>
      let r := affTermsAddFuel fuel' .nil br rem'
      { ok := r.ok, terms := .cons tb r.terms }
  | .cons ta ar, .nil =>
    match fuel, rem with
    | 0, _ => { ok := 0, terms := .nil }
    | _, 0 => { ok := 0, terms := .nil }
    | fuel' + 1, rem' + 1 =>
      let r := affTermsAddFuel fuel' ar .nil rem'
      { ok := r.ok, terms := .cons ta r.terms }
  | .cons ta ar, .cons tb br =>
    match fuel, rem with
    | 0, _ => { ok := 0, terms := .nil }
    | _, 0 => { ok := 0, terms := .nil }
    | fuel' + 1, rem' + 1 =>
      if ta.col == tb.col then
        let sv := glAdd ta.coeff tb.coeff
        if glIsZero sv == 1 then affTermsAddFuel fuel' ar br (rem' + 1)
        else
          let r := affTermsAddFuel fuel' ar br rem'
          { ok := r.ok, terms := .cons { col := ta.col, coeff := sv } r.terms }
      else if ta.col < tb.col then
        let r := affTermsAddFuel fuel' ar (.cons tb br) rem'
        { ok := r.ok, terms := .cons ta r.terms }
      else
        let r := affTermsAddFuel fuel' (.cons ta ar) br rem'
        { ok := r.ok, terms := .cons tb r.terms }
termination_by structural fuel

@[circuit_inline]
def affTermsAdd (a b : AffTermList) (rem : Nat) : AffTermsAddOut :=
  affTermsAddFuel (affTermListLen a + affTermListLen b) a b rem

@[circuit_noinline]
def affTermsEq (a b : AffTermList) : Nat :=
  match a, b with
  | .nil, .nil => 1
  | .cons ta ar, .cons tb br =>
    if ta.col == tb.col && glEq ta.coeff tb.coeff == 1 then affTermsEq ar br else 0
  | _, _ => 0
termination_by structural a

@[circuit_inline]
def affEqUpToSign (ca : Nat) (ta : AffTermList) (cb : Nat) (tb : AffTermList) : Nat :=
  if glEq ca cb == 1 && affTermsEq ta tb == 1 then 1
  else if glIsZero (glAdd ca cb) == 1 && affTermsEq ta (affTermsScale tb (glNeg 1)) == 1 then 1
  else 0

@[circuit_noinline]
def optAffListLookup (xs : OptAffList) : Nat → OptAff
  | 0 => match xs with | .nil => .none | .cons x _ => x
  | idx + 1 => match xs with | .nil => .none | .cons _ rest => optAffListLookup rest idx
termination_by structural idx => idx

@[circuit_inline]
def priorAff (xs : OptAffList) (n child : Nat) : OptAff :=
  if child < n then optAffListLookup xs (n - 1 - child) else .none

@[circuit_inline]
def affAsConst (oa : OptAff) : NatPair :=
  match oa with
  | .some c .nil => { fst := 1, snd := c }
  | _ => { fst := 0, snd := 0 }

/-- Bottom-up affine normal-form table over `Main` current columns (`StarkVerifier::build_affs`). -/
@[circuit_noinline]
def buildAffs (nodes : SysNodeList) (acc : OptAffList) (idx : Nat) : OptAffList :=
  match nodes with
  | .nil => acc
  | .cons nd rest =>
    let cur : OptAff := match nd with
      | .const c => .some c .nil
      | .var src off col =>
        if src == 1 && off == 0 then .some 0 (.cons { col := col, coeff := 1 } .nil) else .none
      | .neg a =>
        match priorAff acc idx a with
        | .some ca ta => .some (glNeg ca) (affTermsScale ta (glNeg 1))
        | .none => .none
      | .add a b =>
        match priorAff acc idx a, priorAff acc idx b with
        | .some ca ta, .some cb tb =>
          let r := affTermsAdd ta tb 1024
          if r.ok == 1 then .some (glAdd ca cb) r.terms else .none
        | _, _ => .none
      | .sub a b =>
        match priorAff acc idx a, priorAff acc idx b with
        | .some ca ta, .some cb tb =>
          let r := affTermsAdd ta (affTermsScale tb (glNeg 1)) 1024
          if r.ok == 1 then .some (glSub ca cb) r.terms else .none
        | _, _ => .none
      | .mul a b =>
        let oa := priorAff acc idx a
        let ob := priorAff acc idx b
        let ca := affAsConst oa
        if ca.fst == 1 then
          match ob with
          | .some cb tb => .some (glMul ca.snd cb) (affTermsScale tb ca.snd)
          | .none => .none
        else
          let cb := affAsConst ob
          if cb.fst == 1 then
            match oa with
            | .some ca2 ta => .some (glMul ca2 cb.snd) (affTermsScale ta cb.snd)
            | .none => .none
          else .none
      | _ => .none
    buildAffs rest (.cons cur acc) (idx + 1)
termination_by structural nodes

@[circuit_inline]
def nodeIsConstEq (affsRev : OptAffList) (nc id target : Nat) : Nat :=
  let r := affAsConst (priorAff affsRev nc id)
  if r.fst == 1 && glEq r.snd target == 1 then 1 else 0

@[circuit_inline]
def affIsMainPlusConst (oa : OptAff) (col k : Nat) : Nat :=
  match oa with
  | .some c (.cons t0 .nil) =>
    if glEq c k == 1 && t0.col == col && glEq t0.coeff 1 == 1 then 1 else 0
  | _ => 0

@[circuit_inline]
def affIsNegMain (oa : OptAff) (col : Nat) : Nat :=
  match oa with
  | .some c (.cons t0 .nil) =>
    if glIsZero c == 1 && t0.col == col && glIsZero (glAdd t0.coeff 1) == 1 then 1 else 0
  | _ => 0

@[circuit_noinline]
def affTermsMatchActives (ts : AffTermList) (stride l lanes : Nat) : Nat :=
  match ts with
  | .nil => if l == lanes then 1 else 0
  | .cons t0 rest =>
    if l == lanes then 0
    else if t0.col == 2 + l * stride && glEq t0.coeff 1 == 1 then
      affTermsMatchActives rest stride (l + 1) lanes
    else 0
termination_by structural ts

@[circuit_inline]
def affIsBasePlusActives (oa : OptAff) (stride lanes : Nat) : Nat :=
  match oa with
  | .some c (.cons t0 rest) =>
    if glIsZero c == 1 && t0.col == 0 && glEq t0.coeff 1 == 1 then
      affTermsMatchActives rest stride 0 lanes
    else 0
  | _ => 0

@[circuit_noinline]
def findMemsegCandW (affsRev : OptAffList) (nc : Nat) (lks : SysLookupList) : NatPair :=
  match lks with
  | .nil => { fst := 0, snd := 0 }
  | .cons lk rest =>
    let hit : NatPair := match lk.args with
      | .cons a0 (.cons a1 (.cons _ .nil)) =>
        let r0 := affAsConst (priorAff affsRev nc a0)
        let r1 := affAsConst (priorAff affsRev nc a1)
        if r0.fst == 1 && r1.fst == 1 && glEq r0.snd 16 == 1 then { fst := 1, snd := r1.snd }
        else { fst := 0, snd := 0 }
      | _ => { fst := 0, snd := 0 }
    if hit.fst == 1 then hit else findMemsegCandW affsRev nc rest
termination_by structural lks

@[circuit_noinline]
def romPayloadMatch (affsRev : OptAffList) (nc : Nat) (args : NatList) (col : Nat) : Nat → Nat
  | 0 => match args with | .nil => 1 | _ => 0
  | rem + 1 =>
    match args with
    | .cons a rest =>
      if affIsMainPlusConst (priorAff affsRev nc a) col 0 == 1 then
        romPayloadMatch affsRev nc rest (col + 1) rem
      else 0
    | .nil => 0
termination_by structural rem => rem

@[circuit_noinline]
def hasLookupRomPull (affsRev : OptAffList) (nc : Nat) (lks : SysLookupList)
    (countCol w baseCol addrOff payloadCol : Nat) : Nat :=
  match lks with
  | .nil => 0
  | .cons lk rest =>
    let hit :=
      if affIsNegMain (priorAff affsRev nc lk.multNode) countCol == 1 then
        match lk.args with
        | .cons a0 (.cons a1 (.cons a2 r3)) =>
          if nodeIsConstEq affsRev nc a0 2 == 1 &&
             nodeIsConstEq affsRev nc a1 w == 1 &&
             affIsMainPlusConst (priorAff affsRev nc a2) baseCol addrOff == 1 then
            romPayloadMatch affsRev nc r3 payloadCol w
          else 0
        | _ => 0
      else 0
    if hit == 1 then 1 else hasLookupRomPull affsRev nc rest countCol w baseCol addrOff payloadCol
termination_by structural lks

@[circuit_noinline]
def hasLookupMemseg (affsRev : OptAffList) (nc : Nat) (lks : SysLookupList)
    (isPull activeCol w addrCol stride lanes : Nat) : Nat :=
  match lks with
  | .nil => 0
  | .cons lk rest =>
    let mOk :=
      if isPull == 0 then affIsMainPlusConst (priorAff affsRev nc lk.multNode) activeCol 0
      else affIsNegMain (priorAff affsRev nc lk.multNode) activeCol
    let hit :=
      if mOk == 1 then
        match lk.args with
        | .cons a0 (.cons a1 (.cons a2 .nil)) =>
          let a2Ok :=
            if isPull == 0 then affIsMainPlusConst (priorAff affsRev nc a2) addrCol 0
            else if lanes == 1 then affIsMainPlusConst (priorAff affsRev nc a2) addrCol 1
            else affIsBasePlusActives (priorAff affsRev nc a2) stride lanes
          if nodeIsConstEq affsRev nc a0 16 == 1 &&
             nodeIsConstEq affsRev nc a1 w == 1 && a2Ok == 1 then 1 else 0
        | _ => 0
      else 0
    if hit == 1 then 1 else hasLookupMemseg affsRev nc rest isPull activeCol w addrCol stride lanes
termination_by structural lks

@[circuit_noinline]
def checkVecRomLookups (affsRev : OptAffList) (nc : Nat) (lks : SysLookupList)
    (w stride l : Nat) : Nat → Nat
  | 0 => 1
  | rem + 1 =>
    let cCol := 1 + l * stride
    let pCol := 1 + l * stride + 2
    if hasLookupRomPull affsRev nc lks cCol w 0 l pCol == 1 then
      checkVecRomLookups affsRev nc lks w stride (l + 1) rem
    else 0
termination_by structural rem => rem

@[circuit_inline]
def affIsVarUpToSign (oa : OptAff) (col : Nat) : Nat :=
  match oa with
  | .some c (.cons t0 .nil) =>
    if glIsZero c == 1 && t0.col == col &&
       (glEq t0.coeff 1 == 1 || glIsZero (glAdd t0.coeff 1) == 1) then 1 else 0
  | _ => 0

@[circuit_inline]
def affIsOneMinusVarUpToSign (oa : OptAff) (col : Nat) : Nat :=
  match oa with
  | .some c (.cons t0 .nil) =>
    if t0.col == col &&
       ((glEq c 1 == 1 && glIsZero (glAdd t0.coeff 1) == 1) ||
        (glIsZero (glAdd c 1) == 1 && glEq t0.coeff 1 == 1)) then 1 else 0
  | _ => 0

@[circuit_inline]
def nodeIsMainNextCol (nodes : SysNodeList) (id expCol : Nat) : Nat :=
  match sysNodeLookup nodes id with
  | .var src off col => if src == 1 && off == 1 && col == expCol then 1 else 0
  | _ => 0

@[circuit_inline]
def nodeIsAddrStep (nodes : SysNodeList) (affsRev : OptAffList) (nc id addrCol step : Nat) : Nat :=
  let id2 := match sysNodeLookup nodes id with
    | .neg inner => inner
    | _ => id
  match sysNodeLookup nodes id2 with
  | .sub a b =>
    let c1 := match sysNodeLookup nodes a with
      | .sub x y =>
        if nodeIsMainNextCol nodes x addrCol == 1 &&
           affIsMainPlusConst (priorAff affsRev nc y) addrCol 0 == 1 &&
           nodeIsConstEq affsRev nc b step == 1 then 1 else 0
      | _ => 0
    if c1 == 1 then 1
    else if nodeIsMainNextCol nodes a addrCol == 1 &&
            affIsMainPlusConst (priorAff affsRev nc b) addrCol step == 1 then 1
    else if affIsMainPlusConst (priorAff affsRev nc a) addrCol step == 1 &&
            nodeIsMainNextCol nodes b addrCol == 1 then 1
    else 0
  | _ => 0

@[circuit_inline]
def nodeIsTransAndNext (nodes : SysNodeList) (id actCol : Nat) : Nat :=
  let id2 := match sysNodeLookup nodes id with
    | .neg inner => inner
    | _ => id
  match sysNodeLookup nodes id2 with
  | .mul a b =>
    let m1 := match sysNodeLookup nodes a with
      | .isTransition =>
        match sysNodeLookup nodes b with
        | .var src off col => if src == 1 && off == 1 && col == actCol then 1 else 0
        | .neg inner => nodeIsMainNextCol nodes inner actCol
        | _ => 0
      | _ => 0
    if m1 == 1 then 1
    else match sysNodeLookup nodes b with
      | .isTransition =>
        match sysNodeLookup nodes a with
        | .var src off col => if src == 1 && off == 1 && col == actCol then 1 else 0
        | .neg inner => nodeIsMainNextCol nodes inner actCol
        | _ => 0
      | _ => 0
  | _ => 0

@[circuit_noinline]
def hasZeroRomEq (nodes : SysNodeList) (affsRev : OptAffList) (nc : Nat) (zeros : NatList)
    (kind c1 c2 k : Nat) : Nat :=
  match zeros with
  | .nil => 0
  | .cons z rest =>
    let z2 := match sysNodeLookup nodes z with
      | .neg inner => inner
      | _ => z
    let hit := match sysNodeLookup nodes z2 with
      | .mul a b =>
        if kind == 0 then
          let oa := priorAff affsRev nc a
          let ob := priorAff affsRev nc b
          if (affIsVarUpToSign oa c1 == 1 && affIsOneMinusVarUpToSign ob c2 == 1) ||
             (affIsVarUpToSign ob c1 == 1 && affIsOneMinusVarUpToSign oa c2 == 1) then 1 else 0
        else if kind == 1 then
          if (nodeIsTransAndNext nodes a c1 == 1 && affIsOneMinusVarUpToSign (priorAff affsRev nc b) c2 == 1) ||
             (nodeIsTransAndNext nodes b c1 == 1 && affIsOneMinusVarUpToSign (priorAff affsRev nc a) c2 == 1) then 1 else 0
        else
          if (nodeIsTransAndNext nodes a c1 == 1 && nodeIsAddrStep nodes affsRev nc b c2 k == 1) ||
             (nodeIsTransAndNext nodes b c1 == 1 && nodeIsAddrStep nodes affsRev nc a c2 k == 1) then 1 else 0
      | _ => 0
    if hit == 1 then 1 else hasZeroRomEq nodes affsRev nc rest kind c1 c2 k
termination_by structural zeros

@[circuit_noinline]
def checkVecRomZeros (nodes : SysNodeList) (affsRev : OptAffList) (nc : Nat) (zeros : NatList)
    (stride l : Nat) : Nat → Nat
  | 0 => 1
  | rem + 1 =>
    let cCol := 1 + l * stride
    let aCol := 2 + l * stride
    let okLane :=
      hasZeroRomEq nodes affsRev nc zeros 0 aCol aCol 0 == 1 &&
      hasZeroRomEq nodes affsRev nc zeros 0 cCol aCol 0 == 1
    let okPref :=
      if rem == 0 then true
      else hasZeroRomEq nodes affsRev nc zeros 0 (2 + (l + 1) * stride) aCol 0 == 1
    if okLane && okPref then checkVecRomZeros nodes affsRev nc zeros stride (l + 1) rem else 0
termination_by structural rem => rem

/-- Exact canonical segmented `<ROM:w>` verifier (`StarkVerifier::circuit_memseg_width`,
`AdmissionSpec.circuitMemsegWidth?`). -/
@[circuit_noinline]
def circuitMemsegWidth (circ : SysCircuit) (affsRev : OptAffList) : NatPair :=
  let lcount := sysLookupListLen circ.lookups
  let zcount := natListLen circ.zeros
  if circ.prepHeight != 0 || circ.prepWidth != 0 || lcount ≤ 2 || zcount ≤ 3 then { fst := 0, snd := 0 }
  else
    let cand := findMemsegCandW affsRev circ.nodeCount circ.lookups
    if cand.fst == 0 then { fst := 0, snd := 0 }
    else
      let w := cand.snd
      let lanes := if lcount == 3 then 1 else romLanesOf w
      let stride := w + 2
      if lcount != lanes + 2 || circ.mainWidth != 1 + lanes * stride then { fst := 0, snd := 0 }
      else if lanes == 1 then
        let lksOk :=
          hasLookupRomPull affsRev circ.nodeCount circ.lookups 0 w 2 0 3 == 1 &&
          hasLookupMemseg affsRev circ.nodeCount circ.lookups 0 1 w 2 stride 1 == 1 &&
          hasLookupMemseg affsRev circ.nodeCount circ.lookups 1 1 w 2 stride 1 == 1
        let zsOk :=
          hasZeroRomEq circ.nodes affsRev circ.nodeCount circ.zeros 0 1 1 0 == 1 &&
          hasZeroRomEq circ.nodes affsRev circ.nodeCount circ.zeros 0 0 1 0 == 1 &&
          hasZeroRomEq circ.nodes affsRev circ.nodeCount circ.zeros 1 1 1 0 == 1 &&
          hasZeroRomEq circ.nodes affsRev circ.nodeCount circ.zeros 2 1 2 1 == 1
        if lksOk && zsOk then { fst := 1, snd := w } else { fst := 0, snd := 0 }
      else
        let lksOk :=
          checkVecRomLookups affsRev circ.nodeCount circ.lookups w stride 0 lanes == 1 &&
          hasLookupMemseg affsRev circ.nodeCount circ.lookups 0 2 w 0 stride lanes == 1 &&
          hasLookupMemseg affsRev circ.nodeCount circ.lookups 1 2 w 0 stride lanes == 1
        let lastAct := 2 + (lanes - 1) * stride
        let zsOk :=
          checkVecRomZeros circ.nodes affsRev circ.nodeCount circ.zeros stride 0 lanes == 1 &&
          hasZeroRomEq circ.nodes affsRev circ.nodeCount circ.zeros 1 2 lastAct 0 == 1 &&
          hasZeroRomEq circ.nodes affsRev circ.nodeCount circ.zeros 2 2 0 lanes == 1
        if lksOk && zsOk then { fst := 1, snd := w } else { fst := 0, snd := 0 }

/-! #### Sound In-Circuit Boolean / Non-Negative Prover (`StarkVerifier::build_bool_facts`, `node_nonneg_ub`) -/

@[circuit_inline]
def affSingleVar (c : Nat) (ts : AffTermList) : NatPair :=
  if glIsZero c == 1 then
    match ts with
    | .cons t0 .nil =>
      if glEq t0.coeff 1 == 1 || glIsZero (glAdd t0.coeff 1) == 1 then { fst := 1, snd := t0.col }
      else { fst := 0, snd := 0 }
    | _ => { fst := 0, snd := 0 }
  else { fst := 0, snd := 0 }

@[circuit_inline]
def affOneMinusVar (c : Nat) (ts : AffTermList) : NatPair :=
  match ts with
  | .cons t0 .nil =>
    if (glEq c 1 == 1 && glIsZero (glAdd t0.coeff 1) == 1) ||
       (glIsZero (glAdd c 1) == 1 && glEq t0.coeff 1 == 1) then { fst := 1, snd := t0.col }
    else { fst := 0, snd := 0 }
  | _ => { fst := 0, snd := 0 }

@[circuit_noinline]
def affUniformVars (ts : AffTermList) (expV : Nat) : AffColsOut :=
  match ts with
  | .nil => { ok := 1, cols := .nil }
  | .cons t rest =>
    if glEq t.coeff expV == 1 then
      let r := affUniformVars rest expV
      { ok := r.ok, cols := .cons t.col r.cols }
    else { ok := 0, cols := .nil }
termination_by structural ts

@[circuit_inline]
def affUniformCols (c : Nat) (ts : AffTermList) : AffColsOut :=
  if glIsZero c == 1 then
    match ts with
    | .cons t0 _ =>
      if glEq t0.coeff 1 == 1 || glIsZero (glAdd t0.coeff 1) == 1 then affUniformVars ts t0.coeff
      else { ok := 0, cols := .nil }
    | .nil => { ok := 0, cols := .nil }
  else { ok := 0, cols := .nil }

@[circuit_inline]
def affVarMinusConst (c : Nat) (ts : AffTermList) : AffVarConstOut :=
  match ts with
  | .cons t0 .nil =>
    if glEq t0.coeff 1 == 1 then { ok := 1, col := t0.col, val := glNeg c }
    else if glIsZero (glAdd t0.coeff 1) == 1 then { ok := 1, col := t0.col, val := c }
    else { ok := 0, col := 0, val := 0 }
  | _ => { ok := 0, col := 0, val := 0 }

@[circuit_noinline]
def affDropTerm (ts : AffTermList) (u uCoeff : Nat) : AffTermsAddOut :=
  match ts with
  | .nil => { ok := 0, terms := .nil }
  | .cons t rest =>
    if t.col == u && glEq t.coeff uCoeff == 1 then { ok := 1, terms := rest }
    else
      let r := affDropTerm rest u uCoeff
      { ok := r.ok, terms := .cons t r.terms }
termination_by structural ts

@[circuit_noinline]
def affNodesAppend (a b : AffNodeList) : AffNodeList :=
  match a with
  | .nil => b
  | .cons x rest => .cons x (affNodesAppend rest b)
termination_by structural a

@[circuit_noinline]
def collectMulFactors (nodes : SysNodeList) (nc : Nat) (affsRev : OptAffList) (id : Nat) :
    Nat → CollectMulOut
  | 0 =>
    match priorAff affsRev nc id with
    | .some c ts => { ok := 1, count := 1, factors := .cons { c := c, ts := ts } .nil }
    | .none => { ok := 0, count := 0, factors := .nil }
  | fuel' + 1 =>
    match priorAff affsRev nc id with
    | .some c ts => { ok := 1, count := 1, factors := .cons { c := c, ts := ts } .nil }
    | .none =>
      match sysNodeLookup nodes id with
      | .neg a => collectMulFactors nodes nc affsRev a fuel'
      | .mul a b =>
        let r1 := collectMulFactors nodes nc affsRev a fuel'
        if r1.ok == 1 then
          let r2 := collectMulFactors nodes nc affsRev b fuel'
          if r2.ok == 1 then
            let tot := r1.count + r2.count
            if tot < 4 then { ok := 1, count := tot, factors := affNodesAppend r1.factors r2.factors }
            else { ok := 0, count := 0, factors := .nil }
          else { ok := 0, count := 0, factors := .nil }
        else { ok := 0, count := 0, factors := .nil }
      | _ => { ok := 0, count := 0, factors := .nil }
termination_by structural fuel => fuel

@[circuit_inline]
def affTermsHasTwo (ts : AffTermList) : Nat :=
  match ts with
  | .cons _ (.cons _ _) => 1
  | _ => 0

@[circuit_noinline]
def affNodeInList (xs : AffNodeList) (target : AffTermList) : Nat :=
  match xs with
  | .nil => 0
  | .cons nd rest =>
    if affTermsEq nd.ts target == 1 then 1 else affNodeInList rest target
termination_by structural xs

@[circuit_inline]
def addMboolUniq (xs : AffNodeList) (ts : AffTermList) : AffNodeList :=
  if affNodeInList xs ts == 1 then xs else .cons { c := 0, ts := ts } xs

@[circuit_noinline]
def affDropAllCols (ts : AffTermList) (cols : NatList) (expV : Nat) : AffTermsAddOut :=
  match cols with
  | .nil => { ok := 1, terms := ts }
  | .cons col rest =>
    let r := affDropTerm ts col expV
    if r.ok == 1 then affDropAllCols r.terms rest expV
    else { ok := 0, terms := .nil }
termination_by structural cols

@[circuit_noinline]
def checkMboolPair (ca : Nat) (ta : AffTermList) (cb : Nat) (tb : AffTermList)
    (mbools : AffNodeList) (mExcls : ColListPairList) : CheckMboolOut :=
  if glIsZero ca == 0 || affTermsHasTwo ta == 0 then
    { mbools := mbools, mExcls := mExcls }
  else
    let isCbM1 := glIsZero (glAdd cb 1)
    let isCbP1 := glEq cb 1
    let mb1 :=
      if isCbM1 == 1 || isCbP1 == 1 then
        let eqSame := affTermsEq ta tb
        if isCbM1 == 1 && eqSame == 1 then addMboolUniq mbools ta
        else if isCbP1 == 1 && eqSame == 1 then addMboolUniq mbools (affTermsScale ta (glNeg 1))
        else
          let negTb := affTermsScale tb (glNeg 1)
          let eqOpp := affTermsEq ta negTb
          if isCbP1 == 1 && eqOpp == 1 then addMboolUniq mbools ta
          else if isCbM1 == 1 && eqOpp == 1 then addMboolUniq mbools (affTermsScale ta (glNeg 1))
          else mbools
      else mbools
    let ua := affUniformCols 0 ta
    let me1 :=
      if ua.ok == 0 then mExcls
      else if isCbP1 == 1 || isCbM1 == 1 then
        let dr := affDropAllCols tb ua.cols (glNeg cb)
        if dr.ok == 1 then
          let ur := affUniformCols 0 dr.terms
          if ur.ok == 1 then .cons { acols := ua.cols, rcols := ur.cols } mExcls
          else mExcls
        else mExcls
      else if glIsZero cb == 1 then
        let ub := affUniformCols 0 tb
        if ub.ok == 1 then .cons { acols := ua.cols, rcols := ub.cols } mExcls
        else mExcls
      else mExcls
    { mbools := mb1, mExcls := me1 }

@[circuit_noinline]
def checkLeSumPair (u cb : Nat) (tb : AffTermList) (leSums : ExclEdgeList) : ExclEdgeList :=
  if glIsZero cb == 0 || affTermsHasTwo tb == 0 then leSums
  else
    let d1 := affDropTerm tb u 1
    if d1.ok == 1 then
      let u1 := affUniformVars d1.terms (glNeg 1)
      if u1.ok == 1 then .cons { uCol := u, cols := u1.cols } leSums else leSums
    else
      let d2 := affDropTerm tb u (glNeg 1)
      if d2.ok == 1 then
        let u2 := affUniformVars d2.terms 1
        if u2.ok == 1 then .cons { uCol := u, cols := u2.cols } leSums else leSums
      else leSums

@[circuit_noinline]
def processPairDir (ca : Nat) (ta : AffTermList) (cb : Nat) (tb : AffTermList)
    (st : PairDirState) : PairDirState :=
  let cm := checkMboolPair ca ta cb tb st.mbools st.mExcls
  let om := affOneMinusVar ca ta
  let svB := affSingleVar cb tb
  let zwo1 := if om.fst == 1 && svB.fst == 1 then addPairUniq st.zwo om.snd svB.snd else st.zwo
  let zaffs1 :=
    if om.fst == 1 && svB.fst == 0 && glIsZero cb == 1 then
      match tb with
      | .nil => st.zaffs
      | _ => .cons { sCol := om.snd, c := cb, ts := tb } st.zaffs
    else st.zaffs
  let svA := affSingleVar ca ta
  let omB := affOneMinusVar cb tb
  let vbool1 :=
    if svA.fst == 1 && omB.fst == 1 && svA.snd == omB.snd then addFieldUniq st.vbool svA.snd
    else st.vbool
  let disj1 :=
    if svA.fst == 1 && svB.fst == 1 && svA.snd != svB.snd then addPairUniq st.disj svA.snd svB.snd
    else st.disj
  let excls1 :=
    if svA.fst == 1 then
      let u := svA.snd
      let uc := affUniformCols cb tb
      let e1 := if uc.ok == 1 then .cons { uCol := u, cols := uc.cols } st.excls else st.excls
      if glEq cb 1 == 1 || glIsZero (glAdd cb 1) == 1 then
        let dr := affDropTerm tb u (glNeg cb)
        if dr.ok == 1 then
          let ur := affUniformCols 0 dr.terms
          if ur.ok == 1 then .cons { uCol := u, cols := ur.cols } e1 else e1
        else e1
      else e1
    else st.excls
  let ls1 :=
    if svA.fst == 1 then checkLeSumPair svA.snd cb tb st.leSums else st.leSums
  let tags1 :=
    if svA.fst == 1 then
      let tv := affVarMinusConst cb tb
      if tv.ok == 1 then .cons { xCol := tv.col, uCol := svA.snd, val := tv.val } st.tags
      else st.tags
    else st.tags
  { vbool := vbool1, zwo := zwo1, disj := disj1, zaffs := zaffs1, excls := excls1, tags := tags1
    mbools := cm.mbools, mExcls := cm.mExcls, leSums := ls1 }

@[circuit_noinline]
def processPair (a b : AffNode) (st : PairState) : PairState :=
  let svA := affSingleVar a.c a.ts
  let zvars1 :=
    if svA.fst == 1 && affEqUpToSign a.c a.ts b.c b.ts == 1 then addFieldUniq st.zvars svA.snd
    else st.zvars
  let d0 : PairDirState :=
    { vbool := st.vbool, zwo := st.zwo, disj := st.disj
      zaffs := st.zaffs, excls := st.excls, tags := st.tags
      mbools := st.mbools, mExcls := st.mExcls, leSums := st.leSums }
  let d1 := processPairDir a.c a.ts b.c b.ts d0
  let d2 := processPairDir b.c b.ts a.c a.ts d1
  { zvars := zvars1, vbool := d2.vbool, zwo := d2.zwo, disj := d2.disj
    zaffs := d2.zaffs, excls := d2.excls, tags := d2.tags
    mbools := d2.mbools, mExcls := d2.mExcls, leSums := d2.leSums }

@[circuit_noinline]
def scanZerosFacts (nodes : SysNodeList) (nc : Nat) (affsRev : OptAffList)
    (zeros : NatList) (st : ScanZerosState) : ScanZerosState :=
  match zeros with
  | .nil => st
  | .cons z rest =>
    let r := collectMulFactors nodes nc affsRev z 8
    if r.ok == 0 then scanZerosFacts nodes nc affsRev rest st
    else if r.count == 1 then
      match r.factors with
      | .cons f0 _ =>
        let sv := affSingleVar f0.c f0.ts
        let zv1 := if sv.fst == 1 then addFieldUniq st.zvars sv.snd else st.zvars
        let ln1 := if sv.fst == 0 then .cons f0 st.lins else st.lins
        scanZerosFacts nodes nc affsRev rest { st with zvars := zv1, lins := ln1 }
      | .nil => scanZerosFacts nodes nc affsRev rest st
    else if r.count == 2 then
      match r.factors with
      | .cons f0 (.cons f1 _) =>
        let p := processPair f0 f1
          { zvars := st.zvars, vbool := st.vbool, zwo := st.zwo, disj := st.disj
            zaffs := st.zaffs, excls := st.excls, tags := st.tags
            mbools := st.mbools, mExcls := st.mExcls, leSums := st.leSums }
        scanZerosFacts nodes nc affsRev rest
          { zvars := p.zvars, vbool := p.vbool, zwo := p.zwo, disj := p.disj
            zaffs := p.zaffs, excls := p.excls, tags := p.tags
            mbools := p.mbools, mExcls := p.mExcls, leSums := p.leSums
            lins := st.lins, triples := st.triples }
      | _ => scanZerosFacts nodes nc affsRev rest st
    else if r.count == 3 then
      match r.factors with
      | .cons f0 (.cons f1 (.cons f2 _)) =>
        let tr1 := TripleZeroList.cons { f0 := f0, f1 := f1, f2 := f2 } st.triples
        scanZerosFacts nodes nc affsRev rest { st with triples := tr1 }
      | _ => scanZerosFacts nodes nc affsRev rest st
    else scanZerosFacts nodes nc affsRev rest st
termination_by structural zeros

structure ScanVboolLiteOut where
  zvars : NatList
  vbool : NatList
deriving Repr, BEq

@[circuit_noinline]
def scanVboolLite (nodes : SysNodeList) (nc : Nat) (affsRev : OptAffList)
    (zeros : NatList) (zvars vbool : NatList) : ScanVboolLiteOut :=
  match zeros with
  | .nil => { zvars := zvars, vbool := vbool }
  | .cons z rest =>
    let r := collectMulFactors nodes nc affsRev z 8
    if r.ok == 0 then scanVboolLite nodes nc affsRev rest zvars vbool
    else if r.count == 1 then
      match r.factors with
      | .cons f0 _ =>
        let sv := affSingleVar f0.c f0.ts
        let zv1 := if sv.fst == 1 then addFieldUniq zvars sv.snd else zvars
        scanVboolLite nodes nc affsRev rest zv1 vbool
      | .nil => scanVboolLite nodes nc affsRev rest zvars vbool
    else if r.count == 2 then
      match r.factors with
      | .cons f0 (.cons f1 _) =>
        let svA := affSingleVar f0.c f0.ts
        let omB := affOneMinusVar f1.c f1.ts
        let vb1 :=
          if svA.fst == 1 && omB.fst == 1 && svA.snd == omB.snd then addFieldUniq vbool svA.snd
          else vbool
        let svB := affSingleVar f1.c f1.ts
        let omA := affOneMinusVar f0.c f0.ts
        let vb2 :=
          if svB.fst == 1 && omA.fst == 1 && svB.snd == omA.snd then addFieldUniq vb1 svB.snd
          else vb1
        scanVboolLite nodes nc affsRev rest zvars vb2
      | _ => scanVboolLite nodes nc affsRev rest zvars vbool
    else scanVboolLite nodes nc affsRev rest zvars vbool
termination_by structural zeros

@[circuit_noinline]
def zwoStepInner (zwoScan : FieldPairList) (s p : Nat) (acc : FieldPairList) : FieldPairList :=
  match zwoScan with
  | .nil => acc
  | .cons pr rest =>
    let acc1 := if pr.fst == p && s != pr.snd then addPairUniq acc s pr.snd else acc
    zwoStepInner rest s p acc1
termination_by structural zwoScan

@[circuit_noinline]
def zwoStep (rem zwoAll acc : FieldPairList) : FieldPairList :=
  match rem with
  | .nil => acc
  | .cons pr rest => zwoStep rest zwoAll (zwoStepInner zwoAll pr.fst pr.snd acc)
termination_by structural rem

@[circuit_noinline]
def zwoClose (zwo : FieldPairList) : Nat → FieldPairList
  | 0 => zwo
  | rounds + 1 => zwoClose (zwoStep zwo zwo zwo) rounds
termination_by structural rounds => rounds

@[circuit_noinline]
def affTermsZwo (ts : AffTermList) (s : Nat) (zwo : FieldPairList) : Nat :=
  match ts with
  | .nil => 1
  | .cons t rest =>
    if t.col == s || pairInList zwo s t.col == 1 then affTermsZwo rest s zwo else 0
termination_by structural ts

@[circuit_inline]
def affVanishesAt (a : AffNode) (s : Nat) (zwo : FieldPairList) : Nat :=
  if glIsZero a.c == 1 && affTermsZwo a.ts s zwo == 1 then 1 else 0

@[circuit_noinline]
def tryLiftTriplePerm (sf af bf : AffNode) (st : PairState) : PairState :=
  let sv := affSingleVar sf.c sf.ts
  if sv.fst == 1 && natInList st.vbool sv.snd == 1 &&
     (affVanishesAt af sv.snd st.zwo == 1 || affVanishesAt bf sv.snd st.zwo == 1) then
    processPair af bf st
  else st

@[circuit_noinline]
def liftTriples (triples : TripleZeroList) (st : PairState) : PairState :=
  match triples with
  | .nil => st
  | .cons tr rest =>
    let s1 := tryLiftTriplePerm tr.f0 tr.f1 tr.f2 st
    let s2 := tryLiftTriplePerm tr.f1 tr.f0 tr.f2 s1
    let s3 := tryLiftTriplePerm tr.f2 tr.f0 tr.f1 s2
    liftTriples rest s3
termination_by structural triples

@[circuit_noinline]
def allInList (xs set : NatList) : Nat :=
  match xs with
  | .nil => 1
  | .cons x rest => if natInList set x == 1 then allInList rest set else 0
termination_by structural xs

@[circuit_noinline]
def addPairsWith (u : Nat) (vs : NatList) (disj : FieldPairList) : FieldPairList :=
  match vs with
  | .nil => disj
  | .cons v rest =>
    let d1 := if u == v then disj else addPairUniq disj u v
    addPairsWith u rest d1
termination_by structural vs

@[circuit_noinline]
def addCliquePairs (vs : NatList) (disj : FieldPairList) : FieldPairList :=
  match vs with
  | .nil => disj
  | .cons v rest => addCliquePairs rest (addPairsWith v rest disj)
termination_by structural vs

@[circuit_noinline]
def addZwoList (s : Nat) (vs : NatList) (zwo : FieldPairList) : FieldPairList :=
  match vs with
  | .nil => zwo
  | .cons v rest => addZwoList s rest (addPairUniq zwo s v)
termination_by structural vs

@[circuit_noinline]
def splitLinSb (ts : AffTermList) (posCnt posCol : Nat) (negs vbool : NatList) : SplitLinSbOut :=
  match ts with
  | .nil => { ok := if posCnt == 1 then 1 else 0, posCol := posCol, negs := negs }
  | .cons t rest =>
    if natInList vbool t.col == 0 then { ok := 0, posCol := 0, negs := .nil }
    else if glEq t.coeff 1 == 1 then
      if posCnt == 0 then splitLinSb rest 1 t.col negs vbool
      else { ok := 0, posCol := 0, negs := .nil }
    else if glIsZero (glAdd t.coeff 1) == 1 then
      splitLinSb rest posCnt posCol (.cons t.col negs) vbool
    else { ok := 0, posCol := 0, negs := .nil }
termination_by structural ts

@[circuit_noinline]
def liftLins (lins : AffNodeList) (vbool : NatList)
    (zwo disj : FieldPairList) : LiftLinsOut :=
  match lins with
  | .nil => { zwo := zwo, disj := disj }
  | .cons ln rest =>
    let step : LiftLinsOut :=
      if glEq ln.c 1 == 1 || glIsZero (glAdd ln.c 1) == 1 then
        let u := affUniformVars ln.ts (glNeg ln.c)
        if u.ok == 1 && allInList u.cols vbool == 1 then
          { zwo := zwo, disj := addCliquePairs u.cols disj }
        else { zwo := zwo, disj := disj }
      else if glIsZero ln.c == 1 then
        let r1 := splitLinSb ln.ts 0 0 .nil vbool
        if r1.ok == 1 then
          { zwo := addZwoList r1.posCol r1.negs zwo, disj := addCliquePairs r1.negs disj }
        else
          let r2 := splitLinSb (affTermsScale ln.ts (glNeg 1)) 0 0 .nil vbool
          if r2.ok == 1 then
            { zwo := addZwoList r2.posCol r2.negs zwo, disj := addCliquePairs r2.negs disj }
          else { zwo := zwo, disj := disj }
      else { zwo := zwo, disj := disj }
    liftLins rest vbool step.zwo step.disj
termination_by structural lins

@[circuit_noinline]
def liftExcls (excls : ExclEdgeList) (vbool : NatList) (disj : FieldPairList) : FieldPairList :=
  match excls with
  | .nil => disj
  | .cons ex rest =>
    let d1 :=
      if natInList vbool ex.uCol == 1 && allInList ex.cols vbool == 1 then
        addPairsWith ex.uCol ex.cols disj
      else disj
    liftExcls rest vbool d1
termination_by structural excls

@[circuit_noinline]
def liftTagsInner (x1 u1 v1 : Nat) (rest : TagEqList) (vbool : NatList)
    (disj : FieldPairList) : FieldPairList :=
  match rest with
  | .nil => disj
  | .cons tg tail =>
    let d1 :=
      if x1 == tg.xCol && u1 != tg.uCol && glEq v1 tg.val == 0 && natInList vbool tg.uCol == 1 then
        addPairUniq disj u1 tg.uCol
      else disj
    liftTagsInner x1 u1 v1 tail vbool d1
termination_by structural rest

@[circuit_noinline]
def liftTags (tags : TagEqList) (vbool : NatList) (disj : FieldPairList) : FieldPairList :=
  match tags with
  | .nil => disj
  | .cons tg rest =>
    let d1 :=
      if natInList vbool tg.uCol == 1 then liftTagsInner tg.xCol tg.uCol tg.val rest vbool disj
      else disj
    liftTags rest vbool d1
termination_by structural tags

@[circuit_noinline]
def liftZaffsZwo (zaffs : ZwoAffList) (vbool : NatList) (zwo : FieldPairList) : FieldPairList :=
  match zaffs with
  | .nil => zwo
  | .cons za rest =>
    let uc := affUniformCols za.c za.ts
    let zw1 :=
      if uc.ok == 1 && allInList uc.cols vbool == 1 && fieldLe128 (natListLen uc.cols) == 1 then
        addZwoList za.sCol uc.cols zwo
      else zwo
    liftZaffsZwo rest vbool zw1
termination_by structural zaffs

@[circuit_noinline]
def liftMboolsCliques (mbools : AffNodeList) (vbool : NatList)
    (disj : FieldPairList) (unifMbools : ColListList) : LiftMboolsOut :=
  match mbools with
  | .nil => { disj := disj, unifMbools := unifMbools }
  | .cons mb rest =>
    let u := affUniformVars mb.ts 1
    if u.ok == 1 && allInList u.cols vbool == 1 && fieldLe128 (natListLen u.cols) == 1 then
      liftMboolsCliques rest vbool (addCliquePairs u.cols disj) (.cons { cols := u.cols } unifMbools)
    else
      liftMboolsCliques rest vbool disj unifMbools
termination_by structural mbools

@[circuit_noinline]
def colsEq (a b : NatList) : Nat :=
  match a, b with
  | .nil, .nil => 1
  | .cons x ra, .cons y rb => if x == y then colsEq ra rb else 0
  | _, _ => 0
termination_by structural a

@[circuit_noinline]
def colsInList (xs : ColListList) (target : NatList) : Nat :=
  match xs with
  | .nil => 0
  | .cons cl rest => if colsEq cl.cols target == 1 then 1 else colsInList rest target
termination_by structural xs

@[circuit_noinline]
def splitDiffMbool (ts : AffTermList) (vbool : NatList) : SplitDiffMboolOut :=
  match ts with
  | .nil => { ok := 1, pcols := .nil, ncols := .nil }
  | .cons t rest =>
    if natInList vbool t.col == 0 then { ok := 0, pcols := .nil, ncols := .nil }
    else if glEq t.coeff 1 == 1 then
      let r := splitDiffMbool rest vbool
      if r.ok == 1 then { ok := 1, pcols := .cons t.col r.pcols, ncols := r.ncols }
      else { ok := 0, pcols := .nil, ncols := .nil }
    else if glIsZero (glAdd t.coeff 1) == 1 then
      let r := splitDiffMbool rest vbool
      if r.ok == 1 then { ok := 1, pcols := r.pcols, ncols := .cons t.col r.ncols }
      else { ok := 0, pcols := .nil, ncols := .nil }
    else { ok := 0, pcols := .nil, ncols := .nil }
termination_by structural ts

@[circuit_noinline]
def addLeSumList (cols : NatList) (us : NatList) (leSums : ExclEdgeList) : ExclEdgeList :=
  match us with
  | .nil => leSums
  | .cons u rest => addLeSumList cols rest (.cons { uCol := u, cols := cols } leSums)
termination_by structural us

/-- For boolean `P - N ∈ {0, 1}` with `P ∈ {0, 1}` and `|N| ≤ 1024 < p_GL - 1`,
every `u ∈ N` vanishes when `P = 0` and the variables in `N` are pairwise disjoint. -/
@[circuit_noinline]
def liftDiffMbools (mbools : AffNodeList) (vbool : NatList)
    (zwo disj : FieldPairList) (unifMbools : ColListList) (leSums : ExclEdgeList) :
    LiftDiffMboolsOut :=
  match mbools with
  | .nil => { zwo := zwo, disj := disj, unifMbools := unifMbools, leSums := leSums }
  | .cons mb rest =>
    let sd := splitDiffMbool mb.ts vbool
    if sd.ok == 1 then
      match sd.pcols, sd.ncols with
      | .cons p .nil, .cons _ _ =>
        if fieldLe128 (natListLen sd.ncols) == 1 then
          let um1 :=
            if colsInList unifMbools sd.ncols == 1 then unifMbools
            else .cons { cols := sd.ncols } unifMbools
          liftDiffMbools rest vbool (addZwoList p sd.ncols zwo) (addCliquePairs sd.ncols disj)
            um1 leSums
        else
          liftDiffMbools rest vbool zwo disj unifMbools leSums
      | .cons _ (.cons _ _), .cons _ _ =>
        if colsInList unifMbools sd.pcols == 1 && fieldLe128 (natListLen sd.ncols) == 1 then
          let um1 :=
            if colsInList unifMbools sd.ncols == 1 then unifMbools
            else .cons { cols := sd.ncols } unifMbools
          liftDiffMbools rest vbool zwo (addCliquePairs sd.ncols disj) um1
            (addLeSumList sd.pcols sd.ncols leSums)
        else
          liftDiffMbools rest vbool zwo disj unifMbools leSums
      | _, _ => liftDiffMbools rest vbool zwo disj unifMbools leSums
    else
      liftDiffMbools rest vbool zwo disj unifMbools leSums
termination_by structural mbools

@[circuit_noinline]
def addCrossPairs (as_ bs : NatList) (disj : FieldPairList) : FieldPairList :=
  match as_ with
  | .nil => disj
  | .cons a rest => addCrossPairs rest bs (addPairsWith a bs disj)
termination_by structural as_

@[circuit_noinline]
def liftMExcls (mExcls : ColListPairList) (unifMbools : ColListList)
    (vbool : NatList) (disj : FieldPairList) : FieldPairList :=
  match mExcls with
  | .nil => disj
  | .cons me rest =>
    let dj1 :=
      if colsInList unifMbools me.acols == 1 && allInList me.rcols vbool == 1 &&
         fieldLe128 (natListLen me.rcols) == 1 then
        addCrossPairs me.acols me.rcols disj
      else disj
    liftMExcls rest unifMbools vbool dj1
termination_by structural mExcls

@[circuit_noinline]
def collectAncestors (zwo : FieldPairList) (vbool : NatList) (col : Nat) (acc : NatList) : NatList :=
  match zwo with
  | .nil => acc
  | .cons pr rest =>
    let acc1 :=
      if pr.snd == col && natInList vbool pr.fst == 1 then addFieldUniq acc pr.fst else acc
    collectAncestors rest vbool col acc1
termination_by structural zwo

@[circuit_noinline]
def ancDisjOne (a : Nat) (bs : NatList) (disj : FieldPairList) : Nat :=
  match bs with
  | .nil => 0
  | .cons b rest =>
    if pairInList disj a b == 1 || pairInList disj b a == 1 then 1 else ancDisjOne a rest disj
termination_by structural bs

@[circuit_noinline]
def ancDisjLists (as_ bs : NatList) (disj : FieldPairList) : Nat :=
  match as_ with
  | .nil => 0
  | .cons a rest => if ancDisjOne a bs disj == 1 then 1 else ancDisjLists rest bs disj
termination_by structural as_

@[circuit_inline]
def varsDisjoint (facts : BoolFacts) (u v : Nat) : Nat :=
  if u == v then 0
  else
    let au := collectAncestors facts.zwo facts.vbool u (.cons u .nil)
    let av := collectAncestors facts.zwo facts.vbool v (.cons v .nil)
    ancDisjLists au av facts.disj

@[circuit_noinline]
def allDisjWith (facts : BoolFacts) (col : Nat) (cols : NatList) : Nat :=
  match cols with
  | .nil => 1
  | .cons c rest => if varsDisjoint facts col c == 1 then allDisjWith facts col rest else 0
termination_by structural cols

@[circuit_noinline]
def liftLeSumsInner (u : Nat) (cols vs : NatList) (facts : BoolFacts)
    (disj : FieldPairList) : FieldPairList :=
  match vs with
  | .nil => disj
  | .cons v rest =>
    let d1 := if u != v && allDisjWith facts v cols == 1 then addPairUniq disj u v else disj
    liftLeSumsInner u cols rest facts d1
termination_by structural vs

@[circuit_noinline]
def liftLeSums (leSums : ExclEdgeList) (vbool : NatList) (facts : BoolFacts)
    (disj : FieldPairList) : FieldPairList :=
  match leSums with
  | .nil => disj
  | .cons ls rest =>
    let d1 :=
      if natInList vbool ls.uCol == 1 && allInList ls.cols vbool == 1 &&
         fieldLe128 (natListLen ls.cols) == 1 then
        liftLeSumsInner ls.uCol ls.cols vbool facts disj
      else disj
    liftLeSums rest vbool facts d1
termination_by structural leSums

/-- Sound boolean/disjointness fact extractor (`StarkVerifier::build_bool_facts`). -/
@[circuit_noinline]
def buildBoolFacts (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) : BoolFacts :=
  let s0 := scanZerosFacts nodes nc affsRev zeros
    { zvars := .nil, vbool := .nil, zwo := .nil, disj := .nil
      zaffs := .nil, excls := .nil, tags := .nil
      mbools := .nil, mExcls := .nil, leSums := .nil
      lins := .nil, triples := .nil }
  let zw0b := liftZaffsZwo s0.zaffs s0.vbool s0.zwo
  let zw1 := zwoClose zw0b 4
  let p2 := liftTriples s0.triples
    { zvars := s0.zvars, vbool := s0.vbool, zwo := zw1, disj := s0.disj
      zaffs := s0.zaffs, excls := s0.excls, tags := s0.tags
      mbools := s0.mbools, mExcls := s0.mExcls, leSums := s0.leSums }
  let zw2b := liftZaffsZwo p2.zaffs p2.vbool p2.zwo
  let l3 := liftLins s0.lins p2.vbool zw2b p2.disj
  let mc := liftMboolsCliques p2.mbools p2.vbool l3.disj .nil
  let dm := liftDiffMbools p2.mbools p2.vbool l3.zwo mc.disj mc.unifMbools p2.leSums
  let zw4 := zwoClose dm.zwo 2
  let dj4 := liftExcls p2.excls p2.vbool dm.disj
  let dj5 := liftMExcls p2.mExcls dm.unifMbools p2.vbool dj4
  let dj6 := liftTags p2.tags p2.vbool dj5
  let factsPre : BoolFacts :=
    { zvars := p2.zvars, vbool := p2.vbool, zwo := zw4, disj := dj6
      zaffs := p2.zaffs, mbools := p2.mbools }
  let dj7 := liftLeSums dm.leSums p2.vbool factsPre dj6
  let factsMid : BoolFacts :=
    { zvars := p2.zvars, vbool := p2.vbool, zwo := zw4, disj := dj7
      zaffs := p2.zaffs, mbools := p2.mbools }
  let dj8 := liftLeSums dm.leSums p2.vbool factsMid dj7
  { zvars := p2.zvars, vbool := p2.vbool, zwo := zw4, disj := dj8
    zaffs := p2.zaffs, mbools := p2.mbools }

/-- Lightweight sound boolean fact extractor (`StarkVerifier::build_bool_facts_lite`):
extracts only 1-factor `zvars` and 2-factor `u * (1 - u) = 0` `vbool` without `pair_in_list`. -/
@[circuit_noinline]
def buildBoolFactsLite (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) : BoolFacts :=
  let r := scanVboolLite nodes nc affsRev zeros .nil .nil
  { zvars := r.zvars, vbool := r.vbool, zwo := .nil, disj := .nil, zaffs := .nil, mbools := .nil }

@[circuit_noinline]
def allPairsDisjoint (facts : BoolFacts) (xs : NatList) : Nat :=
  match xs with
  | .nil => 1
  | .cons x rest => if allDisjWith facts x rest == 1 then allPairsDisjoint facts rest else 0
termination_by structural xs

@[circuit_noinline]
def affDropZeros (ts : AffTermList) (zvars : NatList) : AffTermList :=
  match ts with
  | .nil => .nil
  | .cons t rest =>
    if natInList zvars t.col == 1 then affDropZeros rest zvars
    else .cons t (affDropZeros rest zvars)
termination_by structural ts

@[circuit_noinline]
def pushCopies (col : Nat) : Nat → NatList → NatList
  | 0, tail => tail
  | rem + 1, tail => .cons col (pushCopies col rem tail)
termination_by structural rem => rem

@[circuit_noinline]
def partitionAffTerms (ts : AffTermList) (vbool : NatList) : PartitionAffOut :=
  match ts with
  | .nil => { ok := 1, posTerms := .nil, negCols := .nil, posSmall := 1 }
  | .cons t rest =>
    if natInList vbool t.col == 0 then { ok := 0, posTerms := .nil, negCols := .nil, posSmall := 0 }
    else
      let r := partitionAffTerms rest vbool
      if r.ok == 0 then { ok := 0, posTerms := .nil, negCols := .nil, posSmall := 0 }
      else if glIsZero t.coeff == 0 && fieldLeU24 t.coeff == 1 then
        let sm := if fieldLe64 t.coeff == 1 && r.posSmall == 1 then 1 else 0
        { ok := 1, posTerms := .cons t r.posTerms, negCols := r.negCols, posSmall := sm }
      else
        let ng := fieldIsNegLe64 t.coeff
        if ng.fst == 1 then
          { ok := 1, posTerms := r.posTerms, negCols := pushCopies t.col ng.snd r.negCols
            posSmall := r.posSmall }
        else { ok := 0, posTerms := .nil, negCols := .nil, posSmall := 0 }
termination_by structural ts

@[circuit_noinline]
def insertClique (facts : BoolFacts) (cliques : CliqueList) (col coeff : Nat) : CliqueList :=
  match cliques with
  | .nil => .cons { cols := .cons col .nil, maxCoeff := coeff } .nil
  | .cons cl rest =>
    if allDisjWith facts col cl.cols == 1 then
      let mc := if cl.maxCoeff < coeff then coeff else cl.maxCoeff
      .cons { cols := .cons col cl.cols, maxCoeff := mc } rest
    else .cons cl (insertClique facts rest col coeff)
termination_by structural cliques

@[circuit_noinline]
def buildCliques (facts : BoolFacts) (posTerms : AffTermList) (cliques : CliqueList) : CliqueList :=
  match posTerms with
  | .nil => cliques
  | .cons t rest => buildCliques facts rest (insertClique facts cliques t.col t.coeff)
termination_by structural posTerms

@[circuit_noinline]
def sumCliquesUb (cliques : CliqueList) (acc : Nat) : NatPair :=
  match cliques with
  | .nil => { fst := fieldLeU24 acc, snd := acc }
  | .cons cl rest =>
    let s := acc + cl.maxCoeff
    if fieldLeU24 s == 1 then sumCliquesUb rest s else { fst := 0, snd := 0 }
termination_by structural cliques

@[circuit_noinline]
def pushBuckets (col : Nat) : Nat → NegBucketList → NegBucketList
  | 0, tail => tail
  | rem + 1, tail => .cons { posCol := col, placed := .nil } (pushBuckets col rem tail)
termination_by structural rem => rem

@[circuit_noinline]
def expandPosBuckets (posTerms : AffTermList) : NegBucketList :=
  match posTerms with
  | .nil => .nil
  | .cons t rest => pushBuckets t.col t.coeff (expandPosBuckets rest)
termination_by structural posTerms

@[circuit_noinline]
def placeNegInBuckets (facts : BoolFacts) (zwo : FieldPairList) (buckets : NegBucketList)
    (n : Nat) : PlaceNegOut :=
  match buckets with
  | .nil => { ok := 0, buckets := .nil }
  | .cons bk rest =>
    let dom := n == bk.posCol || pairInList zwo bk.posCol n == 1
    if dom && allDisjWith facts n bk.placed == 1 then
      { ok := 1, buckets := .cons { posCol := bk.posCol, placed := .cons n bk.placed } rest }
    else
      let r := placeNegInBuckets facts zwo rest n
      { ok := r.ok, buckets := .cons bk r.buckets }
termination_by structural buckets

@[circuit_noinline]
def matchAllNegs (facts : BoolFacts) (zwo : FieldPairList) (buckets : NegBucketList)
    (negs : NatList) : Nat :=
  match negs with
  | .nil => 1
  | .cons n rest =>
    let r := placeNegInBuckets facts zwo buckets n
    if r.ok == 1 then matchAllNegs facts zwo r.buckets rest else 0
termination_by structural negs

@[circuit_noinline]
def hasZwoAff (zaffs : ZwoAffList) (s c : Nat) (ts : AffTermList) : Nat :=
  match zaffs with
  | .nil => 0
  | .cons za rest =>
    if za.sCol == s && affEqUpToSign c ts za.c za.ts == 1 then 1
    else hasZwoAff rest s c ts
termination_by structural zaffs

@[circuit_noinline]
def affNonnegUbCore (facts : BoolFacts) (c : Nat) (ts : AffTermList) : NatPair :=
  let ts1 := affDropZeros ts facts.zvars
  match ts1 with
  | .nil =>
    let ok := fieldLeU24 c
    { fst := ok, snd := if ok == 1 then c else 0 }
  | .cons _ _ =>
    let p := partitionAffTerms ts1 facts.vbool
    if p.ok == 0 || fieldLeU24 c == 0 then { fst := 0, snd := 0 }
    else
      let cliques := buildCliques facts p.posTerms .nil
      let cu := sumCliquesUb cliques c
      if cu.fst == 0 then { fst := 0, snd := 0 }
      else
        match p.negCols with
        | .nil => { fst := 1, snd := cu.snd }
        | .cons _ _ =>
          if fieldLe64 c == 0 || p.posSmall == 0 then { fst := 0, snd := 0 }
          else
            let r1 :=
              if glIsZero c == 1 then 0
              else if natListLen p.negCols ≤ c then 1
              else allPairsDisjoint facts p.negCols
            if r1 == 1 then { fst := 1, snd := cu.snd }
            else
              let r2 :=
                if glIsZero c == 1 then
                  match p.posTerms with
                  | .cons pt0 .nil =>
                    if glEq pt0.coeff 1 == 1 &&
                       hasZwoAff facts.zaffs pt0.col c ts1 == 1 &&
                       allPairsDisjoint facts p.negCols == 1 then 1 else 0
                  | _ => 0
                else 0
              if r2 == 1 then { fst := 1, snd := 1 }
              else
                let buckets := expandPosBuckets p.posTerms
                let okM := matchAllNegs facts facts.zwo buckets p.negCols
                { fst := okM, snd := if okM == 1 then cu.snd else 0 }

@[circuit_noinline]
def scoreMboolPeel (cur mb : AffTermList) (vbool : NatList)
    (negH unexpH exactH : Nat) : NatPair :=
  match mb with
  | .nil =>
    if unexpH == 0 then { fst := 0, snd := 0 }
    else { fst := 1, snd := negH * 65536 + unexpH * 256 + exactH }
  | .cons tm mbr =>
    match cur with
    | .nil =>
      if glIsZero (glAdd tm.coeff 1) == 1 && natInList vbool tm.col == 1 then
        scoreMboolPeel .nil mbr vbool negH unexpH exactH
      else { fst := 0, snd := 0 }
    | .cons tc curr =>
      if tc.col == tm.col then
        let isVb := natInList vbool tm.col
        let isUnexp := if glIsZero tc.coeff == 0 && fieldLe64 tc.coeff == 1 && isVb == 1 then 0 else 1
        if glEq tc.coeff tm.coeff == 1 then
          let nh1 := negH + glIsZero (glAdd tc.coeff 1)
          scoreMboolPeel curr mbr vbool nh1 (unexpH + isUnexp) (exactH + 1)
        else if glIsZero tm.coeff == 0 && fieldLe64 tm.coeff == 1 && fieldLe128 tc.coeff == 1 &&
            tm.coeff < tc.coeff then
          scoreMboolPeel curr mbr vbool negH (unexpH + isUnexp) exactH
        else if glIsZero (glAdd tm.coeff 1) == 1 && fieldLe64 (glAdd tc.coeff 1) == 1 &&
            isVb == 1 then
          scoreMboolPeel curr mbr vbool negH unexpH exactH
        else { fst := 0, snd := 0 }
      else if tc.col < tm.col then
        scoreMboolPeel curr (.cons tm mbr) vbool negH unexpH exactH
      else if glIsZero (glAdd tm.coeff 1) == 1 && natInList vbool tm.col == 1 then
        scoreMboolPeel (.cons tc curr) mbr vbool negH unexpH exactH
      else { fst := 0, snd := 0 }
termination_by affTermListLen cur + affTermListLen mb
decreasing_by
  all_goals simp only [affTermListLen]; omega

@[circuit_noinline]
def pickBestMbool (cur : AffTermList) (mbools : AffNodeList) (vbool : NatList)
    (bestOk bestScore : Nat) (bestMb : AffTermList) : PickMboolOut :=
  match mbools with
  | .nil => { ok := bestOk, mb := bestMb }
  | .cons nd rest =>
    let sc := scoreMboolPeel cur nd.ts vbool 0 0 0
    let take :=
      if sc.fst == 1 then
        if bestOk == 0 then 1
        else if bestScore < sc.snd then 1 else 0
      else 0
    if take == 1 then pickBestMbool cur rest vbool 1 sc.snd nd.ts
    else pickBestMbool cur rest vbool bestOk bestScore bestMb
termination_by structural mbools

@[circuit_noinline]
def peelMboolsLoop (facts : BoolFacts) (c : Nat) (cur : AffTermList)
    (mbools : AffNodeList) (vbool : NatList) (peeled : Nat) : Nat → NatPair
  | 0 => { fst := 0, snd := 0 }
  | fuel' + 1 =>
    let best := pickBestMbool cur mbools vbool 0 0 .nil
    if best.ok == 0 then { fst := 0, snd := 0 }
    else
      let sub := affTermsAdd cur (affTermsScale best.mb (glNeg 1)) 1024
      if sub.ok == 0 then { fst := 0, snd := 0 }
      else
        let p1 := peeled + 1
        let r := affNonnegUbCore facts c sub.terms
        if r.fst == 1 then
          let tot := p1 + r.snd
          if fieldLeU24 tot == 1 then { fst := 1, snd := tot }
          else { fst := 0, snd := 0 }
        else peelMboolsLoop facts c sub.terms mbools vbool p1 fuel'
termination_by structural fuel => fuel

@[circuit_noinline]
def affNonnegUb (facts : BoolFacts) (c : Nat) (ts : AffTermList) : NatPair :=
  let r0 := affNonnegUbCore facts c ts
  if r0.fst == 1 then { fst := 1, snd := r0.snd }
  else
    match facts.mbools with
    | .nil => { fst := 0, snd := 0 }
    | .cons _ _ =>
      if fieldLe64 c == 1 then
        let ts1 := affDropZeros ts facts.zvars
        peelMboolsLoop facts c ts1 facts.mbools facts.vbool 0 16
      else { fst := 0, snd := 0 }

/-- Sound bounded-fuel non-negative DAG evaluator (`StarkVerifier::node_nonneg_ub`). -/
@[circuit_noinline]
def nodeNonnegUb (nodes : SysNodeList) (nc : Nat) (affsRev : OptAffList)
    (facts : BoolFacts) (id : Nat) : Nat → NatPair
  | 0 =>
    let affRes := match priorAff affsRev nc id with
      | .some c ts => affNonnegUb facts c ts
      | .none => { fst := 0, snd := 0 }
    if affRes.fst == 1 then { fst := 1, snd := affRes.snd }
    else { fst := 0, snd := 0 }
  | fuel' + 1 =>
    let affRes := match priorAff affsRev nc id with
      | .some c ts => affNonnegUb facts c ts
      | .none => { fst := 0, snd := 0 }
    if affRes.fst == 1 then { fst := 1, snd := affRes.snd }
    else
      match sysNodeLookup nodes id with
      | .add x y =>
        let r1 := nodeNonnegUb nodes nc affsRev facts x fuel'
        if r1.fst == 1 then
          let r2 := nodeNonnegUb nodes nc affsRev facts y fuel'
          let s := r1.snd + r2.snd
          if r2.fst == 1 && fieldLeU24 s == 1 then { fst := 1, snd := s }
          else { fst := 0, snd := 0 }
        else { fst := 0, snd := 0 }
      | .mul x y =>
        let r1 := nodeNonnegUb nodes nc affsRev facts x fuel'
        if r1.fst == 1 then
          let r2 := nodeNonnegUb nodes nc affsRev facts y fuel'
          let pr := r1.snd * r2.snd
          if r2.fst == 1 && fieldLeU24 pr == 1 then { fst := 1, snd := pr }
          else { fst := 0, snd := 0 }
        else { fst := 0, snd := 0 }
      | _ => { fst := 0, snd := 0 }
termination_by structural fuel => fuel

@[circuit_inline]
def emptyBoolFacts : BoolFacts :=
  { zvars := .nil, vbool := .nil, zwo := .nil, disj := .nil, zaffs := .nil, mbools := .nil }

@[circuit_noinline]
def nodeIsMainCur (nodes : SysNodeList) (id : Nat) : Nat :=
  match sysNodeLookup nodes id with
  | .var src off _ => if src == 1 && off == 0 then 1 else 0
  | _ => 0

@[circuit_noinline]
def nodeIsNegMainCur (nodes : SysNodeList) (id : Nat) : Nat :=
  match sysNodeLookup nodes id with
  | .neg inner => nodeIsMainCur nodes inner
  | _ => 0

/-- Logical row weight from `CALL`/`ROM`/dynamic receive pulls + overflow
(`0 => 1`, `1..=16 => w`, `>16 => 0`, `StarkVerifier::call_pull_weight`). -/
@[circuit_inline]
def callPullWeight (pulls : Nat) : Nat :=
  if pulls == 0 then 1 else if pulls ≤ 16 then pulls else 0

@[circuit_noinline]
def circuitLanePullsLoop (nodes : SysNodeList) (nc : Nat) (zeros : NatList) (affsRev : OptAffList)
    (lks : SysLookupList) (hasF : Nat) (facts : BoolFacts) (pulls sendSum : Nat) : NatPair :=
  match lks with
  | .nil => { fst := pulls, snd := sendSum }
  | .cons lk rest =>
    let mc := affAsConst (priorAff affsRev nc lk.multNode)
    if mc.fst == 1 && glIsZero mc.snd == 1 then
      circuitLanePullsLoop nodes nc zeros affsRev rest hasF facts pulls sendSum
    else
      let skipCh := match lk.args with
        | .cons a0 _ =>
          let c0 := affAsConst (priorAff affsRev nc a0)
          c0.fst == 1 && glEq c0.snd 1 == 0 && glEq c0.snd 2 == 0
        | .nil => false
      if skipCh then
        circuitLanePullsLoop nodes nc zeros affsRev rest hasF facts pulls sendSum
      else if mc.fst == 1 && glEq mc.snd 1 == 1 then
        circuitLanePullsLoop nodes nc zeros affsRev rest hasF facts pulls (sendSum + 1)
      else if nodeIsNegMainCur nodes lk.multNode == 1 then
        circuitLanePullsLoop nodes nc zeros affsRev rest hasF facts (pulls + 1) sendSum
      else
        let lite : NatPair :=
          if hasF == 1 then { fst := 0, snd := 0 }
          else
            let fl := buildBoolFactsLite nodes nc zeros affsRev
            let nnL := nodeNonnegUb nodes nc affsRev fl lk.multNode 32
            { fst := nnL.fst * fieldLeU24 (sendSum + nnL.snd), snd := nnL.snd }
        if lite.fst == 1 then
          circuitLanePullsLoop nodes nc zeros affsRev rest 0 facts pulls (sendSum + lite.snd)
        else
          let f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
          let nn := nodeNonnegUb nodes nc affsRev f2 lk.multNode 32
          if nn.fst == 1 then
            circuitLanePullsLoop nodes nc zeros affsRev rest 1 f2 pulls (sendSum + nn.snd)
          else
            circuitLanePullsLoop nodes nc zeros affsRev rest 1 f2 (pulls + 1) sendSum
termination_by structural lks

@[circuit_noinline]
def circuitUnsegRomLoop (nodes : SysNodeList) (nc : Nat) (zeros : NatList) (affsRev : OptAffList)
    (lks : SysLookupList) (hasW curW hasF : Nat) (facts : BoolFacts) : NatPair :=
  match lks with
  | .nil => { fst := hasW, snd := if hasW == 1 then curW else 0 }
  | .cons lk rest =>
    let hdr : NatPair := match lk.args with
      | .cons a0 (.cons a1 (.cons _ r3)) =>
        let r0 := affAsConst (priorAff affsRev nc a0)
        let r1 := affAsConst (priorAff affsRev nc a1)
        let len := 3 + natListLen r3
        if r0.fst == 1 && r1.fst == 1 && glEq r0.snd 2 == 1 &&
           glEq (glAdd r1.snd 3) len == 1 then { fst := 1, snd := r1.snd }
        else { fst := 0, snd := 0 }
      | _ => { fst := 0, snd := 0 }
    if hdr.fst == 0 || (hasW == 1 && hdr.snd != curW) then { fst := 0, snd := 0 }
    else
      let mc := affAsConst (priorAff affsRev nc lk.multNode)
      if mc.fst == 1 && (glIsZero mc.snd == 1 || glEq mc.snd 1 == 1) then { fst := 0, snd := 0 }
      else if nodeIsNegMainCur nodes lk.multNode == 1 then
        circuitUnsegRomLoop nodes nc zeros affsRev rest 1 hdr.snd hasF facts
      else
        let liteOk : Nat :=
          if hasF == 1 then 0
          else
            let fl := buildBoolFactsLite nodes nc zeros affsRev
            (nodeNonnegUb nodes nc affsRev fl lk.multNode 32).fst
        if liteOk == 1 then { fst := 0, snd := 0 }
        else
          let f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
          let nn := nodeNonnegUb nodes nc affsRev f2 lk.multNode 32
          if nn.fst == 1 then { fst := 0, snd := 0 }
          else circuitUnsegRomLoop nodes nc zeros affsRev rest 1 hdr.snd 1 f2
termination_by structural lks

/-- Exact per-circuit logical row weights (`StarkVerifier::circuit_row_weights`,
`AdmissionSpec.circuitRowWeight`, F40 Part C: no `prepHeight ≠ 0` bypass). -/
@[circuit_noinline]
def circuitRowWeights (circuits : SysCircuitList) : NatList :=
  match circuits with
  | .nil => .nil
  | .cons c rest =>
    let wt := match c.lookups with
      | .nil => 1
      | .cons _ _ =>
        let affsRev := buildAffs c.nodes .nil 0
        let mw := circuitMemsegWidth c affsRev
        if mw.fst == 1 then
          let k := romLanesOf mw.snd
          if sysLookupListLen c.lookups == k + 2 && c.mainWidth == 1 + k * (mw.snd + 2) then k else 1
        else
          let lp := circuitLanePullsLoop c.nodes c.nodeCount c.zeros affsRev c.lookups 0 emptyBoolFacts 0 0
          let raw := lp.fst + overflowWeightOf lp.snd
          let wFn := callPullWeight raw
          if c.prepHeight == 0 then
            let ur := circuitUnsegRomLoop c.nodes c.nodeCount c.zeros affsRev c.lookups 0 0 0 emptyBoolFacts
            if ur.fst == 1 then
              let k := romLanesOf ur.snd
              if sysLookupListLen c.lookups == k && c.mainWidth == 1 + k * (ur.snd + 2) then
                if k < wFn then wFn else k
              else wFn
            else wFn
          else wFn
    .cons wt (circuitRowWeights rest)
termination_by structural circuits

/-- Fail-closed lane-count cap (`pulls + overflowWeightOf sendSum ≤ 16`) mirroring
`StarkVerifier::circuit_row_weights`'s `assert_eq!(Fields::is_zero(w_fn), 0)` (no `ph ≠ 0` bypass). -/
@[circuit_noinline]
def circuitCallPullsOk (circuits : SysCircuitList) : Nat :=
  match circuits with
  | .nil => 1
  | .cons c rest =>
    match c.lookups with
    | .nil => circuitCallPullsOk rest
    | .cons _ _ =>
      let affsRev := buildAffs c.nodes .nil 0
      let mw := circuitMemsegWidth c affsRev
      if mw.fst == 1 then circuitCallPullsOk rest
      else
        let lp := circuitLanePullsLoop c.nodes c.nodeCount c.zeros affsRev c.lookups 0 emptyBoolFacts 0 0
        let raw := lp.fst + overflowWeightOf lp.snd
        if callPullWeight raw == 0 then 0 else circuitCallPullsOk rest
termination_by structural circuits

/-- Bottom-up transitive `Main` (`src == 1`) reference table (`StarkVerifier::build_refs_main`). -/
@[circuit_noinline]
def buildRefsMain (nodes : SysNodeList) (acc : NatList) (idx : Nat) : NatList :=
  match nodes with
  | .nil => acc
  | .cons nd rest =>
    let r := match nd with
      | .var src _ _ => if src == 1 then 1 else 0
      | .add a b | .sub a b | .mul a b =>
        if priorNat acc idx a == 1 || priorNat acc idx b == 1 then 1 else 0
      | .neg a => priorNat acc idx a
      | _ => 0
    buildRefsMain rest (.cons r acc) (idx + 1)
termination_by structural nodes

@[circuit_noinline]
def argsRefMain (refsRev : NatList) (nc : Nat) : NatList → Nat
  | .nil => 0
  | .cons a rest => if priorNat refsRev nc a == 1 then 1 else argsRefMain refsRev nc rest
termination_by structural args => args

@[circuit_noinline]
def lookupsRefMainArg (refsRev : NatList) (nc : Nat) : SysLookupList → Nat
  | .nil => 0
  | .cons lk rest =>
    if argsRefMain refsRev nc lk.args == 1 then 1 else lookupsRefMainArg refsRev nc rest
termination_by structural lks => lks

/-- Forbidden `MEMSEG = 16` lookup detector on a non-canonical circuit
(`StarkVerifier::circuit_forbidden_memseg_loop`, `AdmissionSpec.circuitHasForbiddenMemseg`). -/
@[circuit_noinline]
def circuitForbiddenMemsegLoop (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lks : SysLookupList) (checkDyn hasF : Nat) (facts : BoolFacts) : Nat :=
  match lks with
  | .nil => 0
  | .cons lk rest =>
    let mc := affAsConst (priorAff affsRev nc lk.multNode)
    if mc.fst == 1 && glIsZero mc.snd == 1 then
      circuitForbiddenMemsegLoop nodes nc zeros affsRev rest checkDyn hasF facts
    else
      match lk.args with
      | .nil => 1
      | .cons a0 _ =>
        let c0 := affAsConst (priorAff affsRev nc a0)
        if c0.fst == 1 then
          if glEq c0.snd 16 == 1 then 1
          else circuitForbiddenMemsegLoop nodes nc zeros affsRev rest checkDyn hasF facts
        else if checkDyn == 0 then
          circuitForbiddenMemsegLoop nodes nc zeros affsRev rest checkDyn hasF facts
        else
          let f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
          let ch := nodeNonnegUb nodes nc affsRev f2 a0 32
          if ch.fst == 1 && fieldLt16 ch.snd == 1 then
            circuitForbiddenMemsegLoop nodes nc zeros affsRev rest checkDyn 1 f2
          else 1
termination_by structural lks

@[circuit_noinline]
def sysHasCanonRom (circuits : SysCircuitList) : Nat :=
  match circuits with
  | .nil => 0
  | .cons c rest =>
    let hit := match c.lookups with
      | .nil => 0
      | .cons _ _ => (circuitMemsegWidth c (buildAffs c.nodes .nil 0)).fst
    if hit == 1 then 1 else sysHasCanonRom rest
termination_by structural circuits

@[circuit_noinline]
def sysHasForbiddenMemsegLoop (circuits : SysCircuitList) (checkDyn : Nat) : Nat :=
  match circuits with
  | .nil => 0
  | .cons c rest =>
    let bad := match c.lookups with
      | .nil => 0
      | .cons _ _ =>
        let affsRev := buildAffs c.nodes .nil 0
        if (circuitMemsegWidth c affsRev).fst == 1 then 0
        else circuitForbiddenMemsegLoop c.nodes c.nodeCount c.zeros affsRev c.lookups
          checkDyn 0 emptyBoolFacts
    if bad == 1 then 1 else sysHasForbiddenMemsegLoop rest checkDyn
termination_by structural circuits

/-- Unconditional forbidden non-canonical `MEMSEG = 16` gate
(`StarkVerifier::assert_no_forbidden_memseg`, `AdmissionSpec.systemHasForbiddenMemseg`, F58 + F59). -/
@[circuit_noinline]
def assertNoForbiddenMemseg (circuits : SysCircuitList) : Nat :=
  let hasCanon := sysHasCanonRom circuits
  if sysHasForbiddenMemsegLoop circuits hasCanon == 0 then 1 else 0

@[circuit_noinline]
def circuitUnsegRomLksLoop (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lks : SysLookupList) (hasF : Nat) (facts : BoolFacts)
    (romSendSum : Nat) : Nat :=
  match lks with
  | .nil => 0
  | .cons lk rest =>
    match lk.args with
    | .nil => 1
    | .cons a0 _ =>
      let mc := affAsConst (priorAff affsRev nc lk.multNode)
      if mc.fst == 1 && glIsZero mc.snd == 1 then
        circuitUnsegRomLksLoop nodes nc zeros affsRev rest hasF facts romSendSum
      else
        let chAff := priorAff affsRev nc a0
        let c0 := affAsConst chAff
        if c0.fst == 1 && glEq c0.snd 2 == 0 then
          circuitUnsegRomLksLoop nodes nc zeros affsRev rest hasF facts romSendSum
        else if mc.fst == 1 && glEq mc.snd 1 == 1 then
          let s1 := romSendSum + 1
          if fieldLeU24 s1 == 1 then
            circuitUnsegRomLksLoop nodes nc zeros affsRev rest hasF facts s1
          else 1
        else
          let lite : NatPair :=
            if hasF == 0 && c0.fst == 1 then
              let fl := buildBoolFactsLite nodes nc zeros affsRev
              let nnL := nodeNonnegUb nodes nc affsRev fl lk.multNode 32
              let s1L := romSendSum + nnL.snd
              { fst := nnL.fst * fieldLeU24 s1L, snd := s1L }
            else { fst := 0, snd := 0 }
          if lite.fst == 1 then
            circuitUnsegRomLksLoop nodes nc zeros affsRev rest 0 facts lite.snd
          else
            let f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
            let chIsBool :=
              if c0.fst == 1 then false
              else match chAff with
                | .some cc ct =>
                  let b := affNonnegUb f2 cc ct
                  b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                | .none => false
            if chIsBool then
              circuitUnsegRomLksLoop nodes nc zeros affsRev rest 1 f2 romSendSum
            else
              let nn := nodeNonnegUb nodes nc affsRev f2 lk.multNode 32
              let s1 := romSendSum + nn.snd
              if nn.fst == 1 && fieldLeU24 s1 == 1 then
                circuitUnsegRomLksLoop nodes nc zeros affsRev rest 1 f2 s1
              else 1
termination_by structural lks

/-- True iff `c` is an unsegmented ROM or witness-valued fixed-address circuit
(`StarkVerifier::circuit_has_unsegmented_rom`, `AdmissionSpec.circuitHasUnsegmentedRomPull`). -/
@[circuit_noinline]
def circuitHasUnsegmentedRom (c : SysCircuit) : Bool :=
  match c.lookups with
  | .nil => false
  | .cons _ _ =>
    let affsRev := buildAffs c.nodes .nil 0
    if (circuitMemsegWidth c affsRev).fst == 1 then false
    else
      let prepMain :=
        if c.prepHeight == 0 then 0
        else lookupsRefMainArg (buildRefsMain c.nodes .nil 0) c.nodeCount c.lookups
      if prepMain == 1 then true
      else if circuitForbiddenMemsegLoop c.nodes c.nodeCount c.zeros affsRev c.lookups
          1 0 emptyBoolFacts == 1 then true
      else circuitUnsegRomLksLoop c.nodes c.nodeCount c.zeros affsRev c.lookups
        0 emptyBoolFacts 0 == 1

@[circuit_noinline]
def sysHasUnsegmentedRom : SysCircuitList → Bool
  | .nil => false
  | .cons c rest => circuitHasUnsegmentedRom c || sysHasUnsegmentedRom rest
termination_by structural cs => cs

/-- Any system containing an unsegmented ROM / witness-valued fixed-address circuit is restricted
to a single shard (`numShards == 1`, mirroring `StarkVerifier::assert_unsegmented_rom_shards_ok`). -/
@[circuit_noinline]
def assertUnsegmentedRomShardsOk (circuits : SysCircuitList) (headers : ShardHeaderList) : Nat :=
  if shardHeaderListLen headers == 1 then 1
  else if sysHasUnsegmentedRom circuits then 0
  else 1

@[circuit_noinline]
def systemRomWidths (circuits : SysCircuitList) : NatList :=
  match circuits with
  | .nil => .nil
  | .cons c rest =>
    let mw : NatPair := match c.lookups with
      | .nil => { fst := 0, snd := 0 }
      | .cons _ _ => circuitMemsegWidth c (buildAffs c.nodes .nil 0)
    let tail := systemRomWidths rest
    if mw.fst == 1 then
      if natInList tail mw.snd == 1 then tail else .cons mw.snd tail
    else tail
termination_by structural circuits

@[circuit_noinline]
def shardRowsCheck (weights active lds : NatList) : NatPair :=
  match weights with
  | .nil =>
    match active, lds with
    | .nil, .nil => { fst := 1, snd := 0 }
    | _, _ => { fst := 0, snd := 0 }
  | .cons wt wrest =>
    match active with
    | .nil => { fst := 0, snd := 0 }
    | .cons b arest =>
      if b != 0 && b != 1 then { fst := 0, snd := 0 }
      else if b == 0 then shardRowsCheck wrest arest lds
      else
        match lds with
        | .nil => { fst := 0, snd := 0 }
        | .cons ld lrest =>
          if ld > 32 then { fst := 0, snd := 0 }
          else
            let tail := shardRowsCheck wrest arest lrest
            { fst := tail.fst, snd := wt * pow2NatSmall ld + tail.snd }
termination_by structural weights

/-- `MAX_BATCH_ROWS = 2^39 = 549755813888` (`StarkVerifier::at_most_row_bound`). -/
@[circuit_inline]
def maxBatchRows : Nat := 549755813888

@[circuit_noinline]
def batchRowsOk (weights : NatList) (headers : ShardHeaderList) (acc : Nat) : Nat :=
  match headers with
  | .nil => 1
  | .cons h rest =>
    let sr := shardRowsCheck weights h.active h.logDegrees
    let total := acc + sr.snd
    if sr.fst == 1 && total ≤ maxBatchRows then batchRowsOk weights rest total else 0
termination_by structural headers

@[circuit_noinline]
def lookupsCountOk (circuits : SysCircuitList) : Nat :=
  match circuits with
  | .nil => 1
  | .cons c rest =>
    if sysLookupListLen c.lookups < 16777216 then lookupsCountOk rest else 0
termination_by structural circuits

@[circuit_noinline]
def assertClosurePairs (ms : BatchMessageList) (prevW prevB : U64Bytes) (count : Nat) : Nat :=
  match ms with
  | .nil => 1
  | .cons pull rest1 =>
    if count ≥ 65536 then 0
    else
      match rest1 with
      | .nil => 0
      | .cons push rest =>
        let pm := glValBytes pull.multiplicity
        let qm := glValBytes push.multiplicity
        if glAdd pm 1 != 0 || qm != 1 then 0
        else
          match pull.args, push.args with
          | .cons pc (.cons pw (.cons pa .nil)), .cons qc (.cons qw (.cons qb .nil)) =>
            if glValBytes pc != 16 || glValBytes qc != 16 then 0
            else if u64BytesEq qw pw == 0 then 0
            else if u64BytesLe qb pa == 1 then 0
            else
              let sameW := u64BytesEq pw prevW
              let wUp := if u64BytesLe pw prevW == 0 then 1 else 0
              let ordOk := wUp + sameW * u64BytesLe prevB pa
              if ordOk == 1 then assertClosurePairs rest pw qb (count + 1) else 0
          | _, _ => 0
termination_by structural ms

@[circuit_noinline]
def assertClosureWidthsLoop (ms : BatchMessageList) (romWidths : NatList) (pairs : Nat) : NatPair :=
  match ms with
  | .nil => { fst := 1, snd := pairs }
  | .cons pull rest1 =>
    match rest1 with
    | .nil => { fst := 0, snd := 0 }
    | .cons _ rest =>
      match pull.args with
      | .cons _ (.cons pw (.cons _ .nil)) =>
        if natInList romWidths (glValBytes pw) == 1 then
          assertClosureWidthsLoop rest romWidths (pairs + 1)
        else { fst := 0, snd := 0 }
      | _ => { fst := 0, snd := 0 }
termination_by structural ms

@[circuit_inline]
def optCommitCap (oc : OptCommit) : DigestBytesList :=
  match oc with
  | .noCommit => .nil
  | .someCommit c => c

/-- Exact CertiFRI proved inner binary preset (`Preset.binary`, `L = 5`):
`capHeight = 0, logBlowup = 2, logFinalPolyLen = 0, maxLogArity = 1, numQueries ≥ 128,
commitPowBits ≤ 32, queryPowBits = 20`. -/
@[circuit_inline]
def isInnerProvedPreset (p : SysParams) : Bool :=
  p.capHeight == 0 && p.logBlowup == 2 && p.logFinalPolyLen == 0 && p.maxLogArity == 1 &&
    decide (128 ≤ p.numQueries) && decide (p.commitPowBits ≤ 32) && p.queryPowBits == 20

/-- Exact CertiFRI proved outer pinned multi-arity presets (`CertiFri.Stark.Preset.pinned`):
* `Preset.balanced` (`L = 8`): `(4, 0, 8, 3, 58, 0, 28)`
* `Preset.ultraZk` (`L = 10`): `(4, 0, 8, 3, 55, 0, 30)`
Explicitly rejects pinned `Preset.fast` `(4, 0, 8, 3, 62, 0, 24)` and all off-preset tuples. -/
@[circuit_inline]
def isOuterPinnedProvedPreset (p : SysParams) : Bool :=
  p.capHeight == 0 && p.logBlowup == 4 && p.logFinalPolyLen == 8 && p.maxLogArity == 3 &&
    p.commitPowBits == 0 &&
    ((p.numQueries == 58 && p.queryPowBits == 28) ||
     (p.numQueries == 55 && p.queryPowBits == 30))

/-- Exact CertiFRI proved outer unpinned multi-arity presets (`balanced`, `ultraZk`, `fast`). -/
@[circuit_inline]
def isOuterUnpinnedProvedPreset (p : SysParams) : Bool :=
  isOuterPinnedProvedPreset p ||
    (p.capHeight == 0 && p.logBlowup == 4 && p.logFinalPolyLen == 8 && p.maxLogArity == 3 &&
      p.commitPowBits == 0 && p.numQueries == 62 && p.queryPowBits == 24)

/-- Production Aiur security floor + exact CertiFRI proved-preset gate matching
`MultiStark/Modules/{StarkVerifier,StarkVerifierOuterHop}.lean`:
1. `1 ≤ logBlowup ≤ 4`, `numQueries ≥ 1`, `commitPowBits ≤ 32`, `queryPowBits ≤ 32`,
2. Conjectured query soundness: `logBlowup * numQueries + queryPowBits ≥ 220`,
3. Provable unique-decoding soundness: `udMillibits(logBlowup) * numQueries + 1000 * queryPowBits ≥ 80000`,
4. Finite-`m` Johnson soundness: `(500 * logBlowup - 45) * numQueries + 1000 * queryPowBits ≥ 128000`,
5. Exact CertiFRI proved preset:
   - Pinned (`pinning == 1`): `isInnerProvedPreset` (`L = 5`) or `isOuterPinnedProvedPreset` (`balanced` `L = 8` / `ultraZk` `L = 10`, rejecting pinned `fast` and all off-preset tuples),
   - Unpinned (`pinning != 1`): `isInnerProvedPreset` or `isOuterUnpinnedProvedPreset`. -/
@[circuit_noinline]
def checkSecurityFloor (p : SysParams) : Nat :=
  if p.logBlowup < 1 || p.logBlowup > 4 then 0
  else if p.numQueries < 1 then 0
  else if p.commitPowBits > 32 || p.queryPowBits > 32 then 0
  else if p.logBlowup * p.numQueries + p.queryPowBits < 220 then 0
  else
    let udMillibits :=
      if p.logBlowup == 1 then 415
      else if p.logBlowup == 2 then 678
      else if p.logBlowup == 3 then 830
      else 912
    if udMillibits * p.numQueries + 1000 * p.queryPowBits < 80000 then 0
    else
      let johnsonMillibits := 500 * p.logBlowup - 45
      if johnsonMillibits * p.numQueries + 1000 * p.queryPowBits < 128000 then 0
      else if p.pinning == 1 then
        if isInnerProvedPreset p || isOuterPinnedProvedPreset p then 1 else 0
      else
        if isInnerProvedPreset p || isOuterUnpinnedProvedPreset p then 1 else 0

/-- A batch of several shards under a key without stage-1 pinning needs `128` unique-decoding
query bits, `udMillibits(logBlowup) * numQueries + 1000 * queryPowBits ≥ 128000`
(`stark_key::security::check_unpinned_batch`, `StarkVerifier::assert_unpinned_shards`); a
pinned key passes. -/
@[circuit_noinline]
def checkPinningRule (p : SysParams) : Nat :=
  if p.pinning == 1 then 1
  else
    let udMillibits :=
      if p.logBlowup == 1 then 415
      else if p.logBlowup == 2 then 678
      else if p.logBlowup == 3 then 830
      else 912
    if udMillibits * p.numQueries + 1000 * p.queryPowBits < 128000 then 0 else 1

/-! ### Stage-1 Pinning (`StarkVerifier::{pins_ok, split_pins, pinning_point_ok}`, `Pcs::append_pin_rows`) -/

/-- Goldilocks `7⁻¹ = 2635249152773512046`, the inverse of the coset shift. -/
@[circuit_inline]
def glCosetShiftInv : Nat :=
  glOfU32Pair 1840700270 613566756

/-- The number of values claimed at `z₀` for an active circuit: its fixed width if it has a
fixed trace, then its main width (`StarkVerifier::pinned_width`). -/
@[circuit_inline]
def pinnedWidth (circ : SysCircuit) (prep : OptIdx) : Nat :=
  match prep with
  | .noIdx => circ.mainWidth
  | .someIdx _ => circ.prepWidth + circ.mainWidth

/-- One shard's claimed values at `z₀` have one row per active circuit, in active order, of
`pinnedWidth` values (`StarkVerifier::shard_pins_ok`). -/
@[circuit_noinline]
def shardPinsOk (circuits : SysCircuitList) (prepIndices : OptIdxList) (active : NatList)
    (pins : ExtGlListList) : Nat :=
  match circuits with
  | .nil => match pins with | .nil => 1 | .cons _ _ => 0
  | .cons circ crest =>
    match prepIndices, active with
    | .cons prep prest, .cons b arest =>
      if b == 0 then shardPinsOk crest prest arest pins
      else
        match pins with
        | .nil => 0
        | .cons row rows =>
          if extGlListLen row != pinnedWidth circ prep then 0
          else shardPinsOk crest prest arest rows
    | _, _ => 0
termination_by structural circuits

/-- The claimed values at `z₀` have one entry per shard with the layout its header fixes
(`StarkVerifier::pins_ok`). -/
@[circuit_noinline]
def pinsOk (circuits : SysCircuitList) (prepIndices : OptIdxList) (headers : ShardHeaderList)
    (pinned : OpenedRound) : Nat :=
  match headers with
  | .nil => match pinned with | .nil => 1 | .cons _ _ => 0
  | .cons h hrest =>
    match pinned with
    | .nil => 0
    | .cons pins prest =>
      if shardPinsOk circuits prepIndices h.active pins == 0 then 0
      else pinsOk circuits prepIndices hrest prest
termination_by structural headers

/-- Exact `Transcript::pinned_fiat_shamir`: the preamble as in `batchFiatShamir`, then `z₀` is
squeezed and not absorbed back, then every claimed value at `z₀` is absorbed, then `β` and `γ`.
With nothing to absorb, `β` continues the squeeze that drew `z₀`. -/
@[circuit_noinline]
def pinnedFiatShamir (tlimbs : U64List) (prep : DigestBytesList)
    (headers : ShardHeaderList) (messages : BatchMessageList) (pinned : OpenedRound) : BatchChOut :=
  let bad : BatchChOut := { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
  let inp0 := messagesOnto messages .nil
  let inp1 := headersOnto headers inp0
  let inp2 := countOnto (shardHeaderListLen headers) inp1
  let inp3 := capOnto prep inp2
  let inp4 := u64ListOnto tlimbs inp3
  let inp5 := v6SeedTagOnto inp4
  let sz := chSampleExt { input := inp5, output := .nil }
  if sz.ok == 0 then bad
  else
    let pins := roundOnto pinned .nil
    let st : ChallengerState := match pins with
      | .nil => sz.state
      | .cons _ _ => { input := byteListAppend sz.state.input pins, output := .nil }
    let sl := chSampleExt st
    if sl.ok == 0 then bad
    else
      let inp6 := byteListAppend sl.state.input
        (u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)))
      let sf := chSampleExt { input := inp6, output := .nil }
      if sf.ok == 0 then bad
      else
        let inp7 := byteListAppend sf.state.input
          (u64BytesOnto sf.r0 (u64BytesOnto sf.r1 (u64BytesOnto sf.r2 .nil)))
        { ok := 1, z0 := sz.val, lch := sl.val, fch := sf.val, input := inp7 }

/-- The batch challenges (`StarkVerifier::batch_challenges`): under stage-1 pinning the claimed
values at `z₀` must have the layout the headers fix (`pinsOk`) and the transcript is
`pinnedFiatShamir`; without pinning there are no claimed values, `z₀` is zero and the transcript
is `batchFiatShamir`. -/
@[circuit_noinline]
def batchChallenges (sys : SysKey) (headers : ShardHeaderList) (messages : BatchMessageList)
    (pinned : OpenedRound) : BatchChOut :=
  let bad : BatchChOut := { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
  let prepCap := optCommitCap sys.prepCommit
  if sys.params.pinning == 1 then
    if pinsOk sys.circuits sys.prepIndices headers pinned == 0 then bad
    else pinnedFiatShamir sys.transcriptLimbs prepCap headers messages pinned
  else
    match pinned with
    | .cons _ _ => bad
    | .nil =>
      let bfs := batchFiatShamir sys.transcriptLimbs prepCap headers messages
      { ok := bfs.ok, z0 := extZero, lch := bfs.lch, fch := bfs.fch, input := bfs.input }

/-- `z₀` is off every height (`StarkVerifier::pinning_heights_ok`): for every distinct log trace
height `k` in `lds`, outside the trace domain (`z₀^(2^k) ≠ 1`) and outside the committed coset of
`2^(k + logBlowup)` points with shift `7` (`(z₀/7)^(2^(k + logBlowup)) ≠ 1`). -/
@[circuit_noinline]
def pinningHeightsOk (z0 : ExtGl) (lds : NatList) (logBlowup : Nat) : Nat :=
  match lds with
  | .nil => 1
  | .cons k rest =>
    if extEq (extExpPow2 z0 k) extOne == 1 then 0
    else if extEq (extExpPow2 (extScale z0 glCosetShiftInv) (k + logBlowup)) extOne == 1 then 0
    else pinningHeightsOk z0 rest logBlowup
termination_by structural lds

/-- `z₀` is usable for a shard (`StarkVerifier::pinning_point_ok`, `pinningPointOk`): nonzero and
off every trace domain and committed coset of its heights. -/
@[circuit_noinline]
def pinningPointOk (z0 : ExtGl) (logDegrees : NatList) (logBlowup : Nat) : Nat :=
  if extIsZero z0 == 1 then 0
  else pinningHeightsOk z0 (collectHeightsDesc logDegrees 0 .nil) logBlowup

@[circuit_noinline]
def extGlListDrop (n : Nat) (xs : ExtGlList) : ExtGlList :=
  match n with
  | 0 => xs
  | n' + 1 =>
    match xs with
    | .nil => .nil
    | .cons _ rest => extGlListDrop n' rest
termination_by structural n

structure SplitPinsOut where
  ok : Nat
  mains : ExtGlListList
  fixeds : ExtGlListList
  deriving BEq, DecidableEq, Repr

/-- The values at `z₀` of the main matrices (one row per active circuit) and of the fixed
matrices (one row per active circuit with a fixed trace), split off the claimed rows
`fixed ‖ main` (`StarkVerifier::split_pins`). -/
@[circuit_noinline]
def splitPins (acirc : SysCircuitList) (aprep : OptIdxList) (pins : ExtGlListList) : SplitPinsOut :=
  match acirc with
  | .nil => { ok := 1, mains := .nil, fixeds := .nil }
  | .cons circ crest =>
    match aprep, pins with
    | .cons prep prest, .cons row rows =>
      let t := splitPins crest prest rows
      match prep with
      | .noIdx => { ok := t.ok, mains := .cons row t.mains, fixeds := t.fixeds }
      | .someIdx _ =>
        { ok := t.ok
          mains := .cons (extGlListDrop circ.prepWidth row) t.mains
          fixeds := .cons (takeExtList row circ.prepWidth) t.fixeds }
    | _, _ => { ok := 0, mains := .nil, fixeds := .nil }
termination_by structural acirc

structure PinRowsOut where
  ok : Nat
  round : OpenedRound
  deriving BEq, DecidableEq, Repr

/-- Each matrix of `round` (opened at `ζ` and `ζ·g`) with its values at `z₀` as a third row, in
matrix order (`Pcs::append_pin_rows`). -/
@[circuit_noinline]
def appendPinRows (round : OpenedRound) (pins : ExtGlListList) : PinRowsOut :=
  match round with
  | .nil => match pins with | .nil => { ok := 1, round := .nil } | .cons _ _ => { ok := 0, round := .nil }
  | .cons mat rest =>
    match pins, mat with
    | .cons pin pinsRest, .cons r0 (.cons r1 .nil) =>
      let t := appendPinRows rest pinsRest
      { ok := t.ok, round := .cons (.cons r0 (.cons r1 (.cons pin .nil))) t.round }
    | _, _ => { ok := 0, round := .nil }
termination_by structural round

structure PinnedOpeningsOut where
  ok : Nat
  stage1 : OpenedRound
  prepOpt : PreprocessedOpt
  deriving BEq, DecidableEq, Repr

/-- The stage-1 and fixed rounds the PCS opens (`StarkVerifier::verify_shard` before
`Pcs::pcs_fri_verify`): unchanged without pinning; under pinning `z₀` must be usable
(`pinningPointOk`) and every active main and fixed matrix carries its claimed values at `z₀` as a
third row. -/
@[circuit_noinline]
def pinnedOpenings (pinning : Nat) (z0 : ExtGl) (logDegrees : NatList) (logBlowup : Nat)
    (acirc : SysCircuitList) (aprep : OptIdxList) (pins : ExtGlListList)
    (stage1 : OpenedRound) (prepOpt : PreprocessedOpt) : PinnedOpeningsOut :=
  let bad : PinnedOpeningsOut := { ok := 0, stage1 := .nil, prepOpt := .noPreprocessed }
  if pinning != 1 then { ok := 1, stage1 := stage1, prepOpt := prepOpt }
  else if pinningPointOk z0 logDegrees logBlowup == 0 then bad
  else
    let sp := splitPins acirc aprep pins
    if sp.ok == 0 then bad
    else
      let s1 := appendPinRows stage1 sp.mains
      if s1.ok == 0 then bad
      else
        match prepOpt with
        | .noPreprocessed =>
          match sp.fixeds with
          | .nil => { ok := 1, stage1 := s1.round, prepOpt := .noPreprocessed }
          | .cons _ _ => bad
        | .somePreprocessed r =>
          let pr := appendPinRows r sp.fixeds
          if pr.ok == 0 then bad
          else { ok := 1, stage1 := s1.round, prepOpt := .somePreprocessed pr.round }

/-! ### Row budgets (`StarkVerifier::assert_row_budget`) -/

/-- `ROUND_BUDGET = floor(3 p^3 / 2^130)` points per round (`Ix.Cert.MultiStark.roundBudget`). -/
@[circuit_inline]
def shardRoundBudget : Nat :=
  13835058045618487300

/-- Budget-local tail-recursive `NatList` length (distinct type & content address from
`natListLen`), isolating `rowBudgetOk`'s `BigNat` arithmetic from shared `natListLen`. -/
@[circuit_noinline]
def budgetNatListLenAux (xs : NatList) (acc : Nat) : Nat :=
  match xs with
  | .nil => acc
  | .cons _ rest => budgetNatListLenAux rest (acc + 1)
termination_by structural xs

theorem budgetNatListLenAux_eq : ∀ (xs : NatList) (acc : Nat),
    budgetNatListLenAux xs acc = natListLen xs + acc
  | .nil, acc => by simp [budgetNatListLenAux, natListLen]
  | .cons _ rest, acc => by
    simp only [budgetNatListLenAux, natListLen, budgetNatListLenAux_eq rest (acc + 1)]
    omega

/-- Budget-local tail-recursive `SysLookupList` length (distinct type & content address from
`sysLookupListLen`), isolating `rowBudgetOk`'s `BigNat` arithmetic from shared `sysLookupListLen`. -/
@[circuit_noinline]
def budgetLookupLenAux (xs : SysLookupList) (acc : Nat) : Nat :=
  match xs with
  | .nil => acc
  | .cons _ rest => budgetLookupLenAux rest (acc + 1)
termination_by structural xs

theorem budgetLookupLenAux_eq : ∀ (xs : SysLookupList) (acc : Nat),
    budgetLookupLenAux xs acc = sysLookupListLen xs + acc
  | .nil, acc => by simp [budgetLookupLenAux, sysLookupListLen]
  | .cons _ rest, acc => by
    simp only [budgetLookupLenAux, sysLookupListLen, budgetLookupLenAux_eq rest (acc + 1)]
    omega

@[circuit_noinline]
def lookupsTotal (circuits : SysCircuitList) : Nat :=
  match circuits with
  | .nil => 0
  | .cons c rest => budgetLookupLenAux c.lookups 0 + lookupsTotal rest
termination_by structural circuits

@[circuit_noinline]
def lookupArgsMax (lks : SysLookupList) (acc : Nat) : Nat :=
  match lks with
  | .nil => acc
  | .cons lk rest =>
    let n := budgetNatListLenAux lk.args 0
    let next := if acc < n then n else acc
    lookupArgsMax rest next
termination_by structural lks

@[circuit_noinline]
def messageLenMax (circuits : SysCircuitList) (acc : Nat) : Nat :=
  match circuits with
  | .nil => acc
  | .cons c rest => messageLenMax rest (lookupArgsMax c.lookups acc)
termination_by structural circuits

/-- `floor(ROUND_BUDGET / 10) = 1383505804561848730`, the row budget of binary pinned keys
(`L = 5`, `C(5, 2) = 10`, `StarkVerifier::rows_budget_le`, `Ix.Cert.MultiStark.rowsBudget`). -/
@[circuit_inline]
def rowsBudgetNat : Nat :=
  1383505804561848730

/-- `floor(ROUND_BUDGET / 28) = 494109215914945975`, the row budget of `Preset.balanced` pinned
keys (`L = 8`, `C(8, 2) = 28`, `StarkVerifierOuterHop::rows_budget_le_8`). -/
@[circuit_inline]
def rowsBudgetNat8 : Nat :=
  494109215914945975

/-- `floor(ROUND_BUDGET / 45) = 307445734347077495`, the row budget of `Preset.ultraZk` pinned
keys (`L = 10`, `C(10, 2) = 45`, `StarkVerifierOuterHop::rows_budget_le_10`). -/
@[circuit_inline]
def rowsBudgetNat10 : Nat :=
  307445734347077495

/-- Preset-specific pinned row budget (`L ∈ {5, 8, 10}`, mirroring
`StarkVerifierOuterHop::rows_budget_le_preset`), failing closed (`0`) on off-preset `(lb, nq)`. -/
@[circuit_inline]
def rowsBudgetOfPreset (lb nq : Nat) : Nat :=
  if lb == 2 then rowsBudgetNat
  else if lb == 4 then
    if nq == 58 then rowsBudgetNat8
    else if nq == 55 then rowsBudgetNat10
    else 0
  else 0

/-- The claims of `2^16` shards and the `2^17` closure messages, `2^16 + 2^17`
(`Ix.Cert.MultiStark.fixedItems` of the Aiur size bounds). -/
@[circuit_inline]
def fixedItemsNat : Nat := 196608

/-- Dedicated accumulator for 64-bit `shardBudgetRows` / `batchBudgetRows`. The `tag : Bool`
field gives `BudgetPair` a distinct Ixon content address from `NatPair` (`Nat × Nat`), preventing
content-address deduplication from merging `rowBudgetOk`'s `BigNat` accumulators into `NatPair`
(and thence `systemRomWidths` / `NatList`), while `DeadFieldErase` erases the unused field. -/
structure BudgetPair where
  fst : Nat
  snd : Nat
  tag : Bool := false
  deriving BEq, DecidableEq, Repr

/-- The row sums of one shard (`StarkVerifier::shard_budget_rows`): `2^ld` and `2^ld · lookups`
over the active circuits, exactly. The structure of the header (bits, one height per active
circuit) is checked by `batchRowsOk` first, so the sums are only read for well-formed headers. -/
@[circuit_noinline]
def shardBudgetRows (circuits : SysCircuitList) (active lds : NatList) : BudgetPair :=
  match circuits with
  | .nil => { fst := 0, snd := 0 }
  | .cons c rest =>
    match active with
    | .nil => { fst := 0, snd := 0 }
    | .cons b arest =>
      if b == 0 then shardBudgetRows rest arest lds
      else
        match lds with
        | .nil => { fst := 0, snd := 0 }
        | .cons ld lrest =>
          let tail := shardBudgetRows rest arest lrest
          let h := pow2NatExact ld
          { fst := h + tail.fst, snd := h * budgetLookupLenAux c.lookups 0 + tail.snd }
termination_by structural circuits

/-- The row sums of a batch (`StarkVerifier::batch_budget_rows`), over all of its headers. -/
@[circuit_noinline]
def batchBudgetRows (circuits : SysCircuitList) (headers : ShardHeaderList) : BudgetPair :=
  match headers with
  | .nil => { fst := 0, snd := 0 }
  | .cons h rest =>
    let s := shardBudgetRows circuits h.active h.logDegrees
    let t := batchBudgetRows circuits rest
    { fst := s.fst + t.fst, snd := s.snd + t.snd }
termination_by structural headers

/-- Budget-local tail-recursive `U64List` length, isolating `claimsStats`'s `BigNat` arithmetic
from shared `u64ListLen`. -/
@[circuit_noinline]
def budgetU64ListLenAux (xs : U64List) (acc : Nat) : Nat :=
  match xs with
  | .nil => acc
  | .cons _ rest => budgetU64ListLenAux rest (acc + 1)
termination_by structural xs

theorem budgetU64ListLenAux_eq : ∀ (xs : U64List) (acc : Nat),
    budgetU64ListLenAux xs acc = u64ListLen xs + acc
  | .nil, acc => by simp [budgetU64ListLenAux, u64ListLen]
  | .cons _ rest, acc => by
    simp only [budgetU64ListLenAux, u64ListLen, budgetU64ListLenAux_eq rest (acc + 1)]
    omega

/-- Total claim count and max claim length over one shard's claims (`StarkVerifier::claims_stats`). -/
@[circuit_noinline]
def claimsStats (claims : U64ListList) (count maxLen : Nat) : BudgetPair :=
  match claims with
  | .nil => { fst := count, snd := maxLen }
  | .cons c rest =>
    let cl := budgetU64ListLenAux c 0
    let ml1 := if maxLen < cl then cl else maxLen
    claimsStats rest (count + 1) ml1
termination_by structural claims

/-- Total claim count and max claim length over all shard headers (`StarkVerifier::headers_claims_stats`). -/
@[circuit_noinline]
def headersClaimsStats (headers : ShardHeaderList) (count maxLen : Nat) : BudgetPair :=
  match headers with
  | .nil => { fst := count, snd := maxLen }
  | .cons h rest =>
    let s := claimsStats h.claims count maxLen
    headersClaimsStats rest s.fst s.snd
termination_by structural headers

/-- The row budgets of the key (`StarkVerifierOuterHop::assert_row_budget`,
`StarkVerifier::assert_row_budget`, `Ix.Cert.MultiStark.circuitBudgetOk` + Vector C claim-count
and claim-length accounting) with configurable floor toggle (`enforceFloor = 1` enforces exact
`L ∈ {5, 8, 10}` preset budgets via `rowsBudgetOfPreset`; `enforceFloor = 0` is strictly for
synthetic mini-prover test fixtures). -/
@[circuit_noinline]
def rowBudgetOkWithFloor (enforceFloor : Nat) (sys : SysKey) (headers : ShardHeaderList) : Nat :=
  let p := sys.params
  let cs := headersClaimsStats headers 0 3
  let len := messageLenMax sys.circuits 3
  let effLen := if len < cs.snd then cs.snd else len
  let claimsBound := if cs.fst < 65536 then 65536 else cs.fst
  let fixedItems := claimsBound + 131072
  let s := batchBudgetRows sys.circuits headers
  let beta0 := (s.snd + fixedItems) * 2
  if p.pinning == 1 then
    let budget := if enforceFloor == 0 then rowsBudgetNat else rowsBudgetOfPreset p.logBlowup p.numQueries
    if budget == 0 || s.fst > budget || beta0 > shardRoundBudget || beta0 * effLen > shardRoundBudget then 0
    else 1
  else if beta0 > shardRoundBudget || beta0 * effLen > shardRoundBudget then 0
  else if shardHeaderListLen headers == 1 then 1
  else if checkPinningRule p == 0 then 0
  else
    let rows :=
      if p.logBlowup == 1 then 2147483648
      else if p.logBlowup == 2 then 1073741824
      else if p.logBlowup == 3 then 536870912
      else if p.logBlowup == 4 then 268435456
      else 0
    if rows == 0 then 0
    else
      let beta := (65536 * (rows * lookupsTotal sys.circuits) + fixedItems) * 2
      if beta > shardRoundBudget || beta * effLen > shardRoundBudget then 0 else 1

/-- Production row-budget check enforcing exact `L ∈ {5, 8, 10}` preset budgets under pinning
(`rowsBudgetOfPreset`) and `128`-bit UD + `L = 1` lookup bounds on multi-shard unpinned batches. -/
@[circuit_inline]
def rowBudgetOk (sys : SysKey) (headers : ShardHeaderList) : Nat :=
  rowBudgetOkWithFloor 1 sys headers

/-- Exact `StarkVerifier::verify_shard` with configurable security-floor toggle
(`enforceFloor = 1` for production; `enforceFloor = 0` strictly for tiny synthetic test harnesses).
`z0` is the batch's pinning point and `pins` this shard's claimed values at `z₀` (both unused
without pinning). -/
@[circuit_noinline]
def verifyShardWithFloor (enforceFloor : Nat) (sys : SysKey) (header : ShardHeader) (shard : Nat)
    (proof : ShardProof) (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    VerifyShardOut :=
  let bad : VerifyShardOut := { ok := 0, lastAcc := extZero }
  let p := sys.params
  if p.capHeight != 0 then bad
  else if p.maxLogArity == 0 || p.maxLogArity > 3 then bad
  else if p.logBlowup < 1 || p.numQueries < 1 || p.commitPowBits > 32 || p.queryPowBits > 32 then bad
  else if enforceFloor != 0 && checkSecurityFloor p == 0 then bad
  else
    let numCircuits := extGlListLen proof.intermediateAccs
    if numCircuits == 0 then bad
    else if openedRoundLen proof.stage1Opened != numCircuits then bad
    else if openedRoundLen proof.stage2Opened != numCircuits then bad
    else if openedRoundLen proof.quotientOpened != numCircuits then bad
    else if assertBits proof.active == 0 then bad
    else if natListLen proof.active != sysCircuitListLen sys.circuits then bad
    else
      let ac := selectActiveCircuits sys.circuits proof.active
      let ap := selectActivePrep sys.prepIndices proof.active
      if ac.ok == 0 || ap.ok == 0 then bad
      else if sysCircuitListLen ac.circuits != numCircuits then bad
      else if assertSameNatList header.active proof.active == 0 then bad
      else if assertSameCap header.stage1 proof.commitments.stage1 == 0 then bad
      else if assertSameNatList header.logDegrees proof.logDegrees == 0 then bad
      else if assertLogDegreesOk proof.logDegrees == 0 then bad
      else if countOnes proof.active != natListLen proof.logDegrees then bad
      else
        let prepMatch := match sys.prepCommit, proof.preprocessedOpened with
          | .noCommit, .noPreprocessed => 1
          | .someCommit _, .somePreprocessed _ => 1
          | _, _ => 0
        if prepMatch == 0 then bad
        else
          let fs := shardFiatShamir input shard proof.commitments.stage2 proof.commitments.quotient proof.intermediateAccs
          if fs.ok == 0 || extIsZero fs.zeta == 1 then bad
          else
            let acc0Res := claimsAcc extZero header.claims lch fch
            if acc0Res.ok == 0 then bad
            else if oodLoop ac.circuits ap.prepIndices proof.logDegrees proof.intermediateAccs
              proof.stage1Opened proof.stage2Opened proof.preprocessedOpened proof.quotientOpened
              acc0Res.lastAcc lch fch fs.alpha fs.zeta == 0 then bad
            else
              let po := pinnedOpenings p.pinning z0 proof.logDegrees p.logBlowup ac.circuits
                ap.prepIndices pins proof.stage1Opened proof.preprocessedOpened
              if po.ok == 0 then bad
              else if pcsFriVerify fs.postZetaInput po.stage1 proof.stage2Opened
                proof.quotientOpened po.prepOpt proof.openingProof
                proof.commitments.stage1 proof.commitments.stage2 proof.commitments.quotient
                (optCommitCap sys.prepCommit) ap.prepIndices proof.logDegrees fs.zeta
                p.logBlowup p.logFinalPolyLen p.maxLogArity p.numQueries
                p.commitPowBits p.queryPowBits p.pinning z0 == 0 then bad
              else { ok := 1, lastAcc := lastAcc proof.intermediateAccs }

/-- Exact production `StarkVerifier::verify_shard` (always enforces `checkSecurityFloor`). -/
@[circuit_inline]
def verifyShard (sys : SysKey) (header : ShardHeader) (shard : Nat) (proof : ShardProof)
    (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) : VerifyShardOut :=
  verifyShardWithFloor 1 sys header shard proof input lch fch z0 pins

/-- The claimed values at `z₀` of the next shard (none once `pinned` is exhausted, in particular
without pinning; `StarkVerifier::next_pins`). -/
@[circuit_inline]
def nextPins (pinned : OpenedRound) : ExtGlListList :=
  match pinned with
  | .nil => .nil
  | .cons pins _ => pins

/-- The claimed values at `z₀` of the shards after the next one (`StarkVerifier::next_pins`). -/
@[circuit_inline]
def restPins (pinned : OpenedRound) : OpenedRound :=
  match pinned with
  | .nil => .nil
  | .cons _ rest => rest

@[circuit_noinline]
def verifyShardsWithFloor (enforceFloor : Nat) (sys : SysKey) (headers : ShardHeaderList)
    (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat) (input : ByteList)
    (lch fch z0 acc : ExtGl) : VerifyShardOut :=
  match headers with
  | .nil =>
    match proofs with
    | .nil => { ok := 1, lastAcc := acc }
    | .cons _ _ => { ok := 0, lastAcc := extZero }
  | .cons h hrest =>
    match proofs with
    | .nil => { ok := 0, lastAcc := extZero }
    | .cons p prest =>
      let r := verifyShardWithFloor enforceFloor sys h shard p input lch fch z0 (nextPins pinned)
      if r.ok == 0 then { ok := 0, lastAcc := extZero }
      else verifyShardsWithFloor enforceFloor sys hrest prest (restPins pinned) (shard + 1) input
        lch fch z0 (extAdd acc r.lastAcc)
termination_by structural headers

@[circuit_inline]
def verifyShards (sys : SysKey) (headers : ShardHeaderList) (proofs : ShardProofList)
    (pinned : OpenedRound) (shard : Nat) (input : ByteList) (lch fch z0 acc : ExtGl) :
    VerifyShardOut :=
  verifyShardsWithFloor 1 sys headers proofs pinned shard input lch fch z0 acc

@[circuit_noinline]
def batchClaims (headers : ShardHeaderList) : U64ListList :=
  match headers with
  | .nil => .nil
  | .cons h rest => u64ListListAppend h.claims (batchClaims rest)
termination_by structural headers

/-- Exact `StarkVerifier::verify_batch` with configurable security-floor toggle
(`enforceFloor = 1` for production; `enforceFloor = 0` strictly for synthetic test harnesses). -/
@[circuit_noinline]
def verifyBatchWithFloor (enforceFloor : Nat) (sys : SysKey) (batch : BatchProof) : VerifyBatchOut :=
  let bad : VerifyBatchOut := { ok := 0, claims := .nil }
  let numShards := shardHeaderListLen batch.headers
  if numShards == 0 || numShards > 65536 then bad
  else if shardProofListLen batch.proofs != numShards then bad
  else if lookupsCountOk sys.circuits == 0 then bad
  else if circuitCallPullsOk sys.circuits == 0 then bad
  else if batchRowsOk (circuitRowWeights sys.circuits) batch.headers 0 == 0 then bad
  else if rowBudgetOkWithFloor enforceFloor sys batch.headers == 0 then bad
  else if assertClosurePairs batch.messages u64Zero u64Zero 0 == 0 then bad
  else if assertNoForbiddenMemseg sys.circuits == 0 then bad
  else
    let romWidths := systemRomWidths sys.circuits
    let cw := assertClosureWidthsLoop batch.messages romWidths 0
    if cw.fst == 0 || cw.snd > numShards * natListLen romWidths then bad
    else if assertUnsegmentedRomShardsOk sys.circuits batch.headers == 0 then bad
    else
      let bch := batchChallenges sys batch.headers batch.messages batch.pinned
      if bch.ok == 0 then bad
      else
        let mAcc := messagesAcc extZero batch.messages bch.lch bch.fch
        if mAcc.ok == 0 then bad
        else
          let total := verifyShardsWithFloor enforceFloor sys batch.headers batch.proofs
            batch.pinned 0 bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc
          if total.ok == 0 || extIsZero total.lastAcc == 0 then bad
          else { ok := 1, claims := batchClaims batch.headers }

/-- Exact production `StarkVerifier::verify_batch` (always enforces `checkSecurityFloor`). -/
@[circuit_inline]
def verifyBatch (sys : SysKey) (batch : BatchProof) : VerifyBatchOut :=
  verifyBatchWithFloor 1 sys batch

/-! ## Section 5: Production `CompressWrap.verifyRootBytes` -/

/-- Test-harness variant of `verifyRootBytes` allowing `enforceFloor = 0` for tiny synthetic
fixtures (`enforceFloor = 1` is the production path). Never use `enforceFloor = 0` in production. -/
@[circuit_noinline]
def verifyRootBytesWithFloor (enforceFloor : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) : Nat :=
  if r0 != 0 || r1 != 0 || r2 != 0 || r3 != 0 ||
     r4 != 0 || r5 != 0 || r6 != 0 || r7 != 0 then 0
  else
    let stmt := computeStatementDigest keyBytes claimsBytes
    if stmt.w0 != s0 || stmt.w1 != s1 || stmt.w2 != s2 || stmt.w3 != s3 ||
       stmt.w4 != s4 || stmt.w5 != s5 || stmt.w6 != s6 || stmt.w7 != s7 then 0
    else
      let pSys := readSystem keyBytes
      if pSys.ok == 0 then 0
      else
        let pClaims := readClaims claimsBytes
        if pClaims.ok == 0 then 0
        else
          let pBatch := readBatchProof pSys.val.params.pinning proofBytes
          if pBatch.ok == 0 then 0
          else
            let vb := verifyBatchWithFloor enforceFloor pSys.val pBatch.val
            if vb.ok == 0 then 0
            else assertSameClaims vb.claims pClaims.val

/-- **Full Production `CompressWrap` / `CompressGL` Verifier (`CompressWrap::verify_root`)**:
Returns `1` iff:
1. All 8 reserved public words `r0..r7` are zero,
2. `s0..s7 == packDigest (BLAKE3("ix/compress-wrap/v1\0" ‖ BLAKE3(keyBytes) ‖ BLAKE3(claimsBytes)))`,
3. `keyBytes`, `claimsBytes`, and `proofBytes` decode canonically (`readSystem`, `readClaims`,
   `readBatchProof`) with zero trailing bytes, structural preprocessed checks, and all field words `< p_GL`,
4. `verifyBatch` succeeds over full Goldilocks $p_{\mathrm{GL}} = 2^{64} - 2^{32} + 1$ enforcing
   the production Aiur security floor and zero-PoW witness canonicalization, and extracts claims
   identical to `claimsBytes`. -/
@[circuit_inline]
def verifyRootBytes
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) : Nat :=
  verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes

/-! ## Section 6: Live-Provable Goldilocks Benchmark Entrypoint (`entryCompressWrapSmoke`)

Compiles end-to-end through `ix compile` → `ixcc-aiur --typed --inline-fuse --field-lower`
→ `ixcc_prove` over REAL Goldilocks $p_{\mathrm{GL}} = 2^{64} - 2^{32} + 1$ (with full
64-bit `> 2^56` Goldilocks elements!), AND exports wide `.ixa` packages over BN254 `Fr`
and BLS12-381 `Fr` from the exact same source!

Exercises ALL production components in one compact, live-provable invocation:
1. Real `"ix/compress-wrap/v1\0"` 84-byte BLAKE3 statement digest (`computeStatementDigest`),
2. Real binary wire deserialization (`readSystem` & `readClaims` with magic/version,
   DAG acyclicity, canonical `< p_GL`, and trailing-byte checks),
3. Real Protocol `v6` keyed BLAKE3 Fiat-Shamir transcript (`v6TranscriptBatchHash`),
4. Real Protocol `v6` keyed BLAKE3 MMCS verification (`v6MerkleLeafHashChecked`,
   `v6MerkleCompress`, `mmcsVerifyMulti`),
5. Real Goldilocks `ExtGl` AIR constraint DAG evaluation (`evalAtFuel`, `traceSelectors`,
   OOD quotient over `p_GL` with full 64-bit `> 2^56` quotient value `quotVal`),
6. Real Goldilocks `ExtGl` DEEP quotient (`extInvDirect`), `friFold2`, and final-polynomial
   Horner check (`evalFinalPoly` with full 64-bit `> 2^56` `finalVal`). -/

/-- Compact serialized Protocol `v6` mini verifying key (91 bytes, 1 circuit with
4-node AIR DAG: `Var(1,0,0), Public(0), Sub(0,1), IsFirstRow`). -/
@[circuit_noinline]
def smokeKeyBytes : ByteList :=
  let tailCirc : ByteList :=
    -- nodes: 0=Var(1,0,0) [tag 12, u16 0]; 1=Public(0) [tag 2, u8 0];
    --        2=Sub(0,1) [tag 7, u16 0, u16 1]; 3=IsFirstRow [tag 3]
    -- zcount=1, zeros=[2], lcount=0, OptCommit=NoCommit(0), OptIdx=[NoIdx(65535)]
    .cons 12 (.cons 0 (.cons 0
    (.cons 2 (.cons 0
    (.cons 7 (.cons 0 (.cons 0 (.cons 1 (.cons 0
    (.cons 3
    (.cons 1 (.cons 0 (.cons 2 (.cons 0 (.cons 0 (.cons 0
    (.cons 0 (.cons 255 (.cons 255 .nil)))))))))))))))))))
  let circHdr : ByteList :=
    -- n_circuits=1; circuit 0: mw=1, pw=0, ph=0 (u32), md=1, k=1, ncount=4, lplen=0
    .cons 1 (.cons 0
    (.cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
    (.cons 1 (.cons 0 (.cons 1 (.cons 4 (.cons 0 (.cons 0 (.cons 0 tailCirc))))))))))))))))
  let paramsAndRest : ByteList :=
    -- SysParams (8 × u16 LE): logBlowup=1, capHeight=0, logFinalPolyLen=0, maxLogArity=1,
    -- numQueries=1, commitPowBits=0, queryPowBits=0, pinning=1
    .cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 1 (.cons 0
    (.cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 1 (.cons 0 circHdr)))))))))))))))
  -- These nodes have no lookup roots. The public input and row selector are
  -- outside the empty lookup prefix.
  let c : SysCircuit :=
    { nodes := .cons (.var 1 0 0) (.cons (.pub 0) (.cons (.sub 0 1) (.cons .isFirstRow .nil)))
      nodeCount := 4, zeros := .cons 2 .nil, maxDegree := 1, lookups := .nil
      lookupGroupSize := 1, mainWidth := 1, prepWidth := 0, prepHeight := 0, stage2Width := 3 }
  let digest := vkDigestOfMaterial 1 (vkCircuitOnto c 0 0 .nil).bytes
  let vkAndRest := digestBytesOnto digest paramsAndRest
  -- proto_ver=7 (key layout), ext_deg=3, fri_batching=1
  .cons 7 (.cons 0 (.cons 3 (.cons 0 (.cons 1 (.cons 0 vkAndRest)))))

/-- Build canonical serialized `Claims` byte stream (`24` bytes = count `1`, len `1`,
word `claimVal`) for `< 2^32` `claimVal`. -/
@[circuit_noinline]
def smokeClaimsBytes (claimVal : Nat) : ByteList :=
  let one := u64BytesOfU32 1
  let c := u64BytesOfU32 claimVal
  u64BytesOnto one (u64BytesOnto one (u64BytesOnto c .nil))

/-- Build a 32-byte sibling digest from a single seed word `< 2^32`. -/
@[circuit_noinline]
def smokeDigestOfU32 (seed : Nat) : DigestBytes :=
  { d0 := u64BytesOfU32 seed
    d1 := u64BytesOfU32 (seed + 1)
    d2 := u64BytesOfU32 (seed + 2)
    d3 := u64BytesOfU32 (seed + 3) }

/-- Expected MMCS cap for `smoke` at `claimVal = 42, sib = 13` (depth-1 tree:
leaf at bit `qBit` hashed with `v6MerkleLeafHashChecked`, paired with `smokeDigestOfU32 13`
via `v6MerkleCompress`). -/
@[circuit_noinline]
def smokeVerifyCore (stmt0 claimVal mainVal quotVal mmcsSib friSib finalVal : Nat) : Nat :=
  let keyBytes := smokeKeyBytes
  let claimsBytes := smokeClaimsBytes claimVal
  -- 1. Real `"ix/compress-wrap/v1\0"` 84-byte BLAKE3 statement digest check
  let stmt := computeStatementDigest keyBytes claimsBytes
  if stmt.w0 != stmt0 then 0
  else
    -- 2. Real binary wire deserialization (`readSystem` & `readClaims`)
    let pSys := readSystem keyBytes
    let pClaims := readClaims claimsBytes
    if pSys.ok == 0 || pClaims.ok == 0 then 0
    else
      match pSys.val.circuits with
      | .nil => 0
      | .cons circ circRest =>
        match circRest with
        | .cons _ _ => 0
        | .nil =>
          match pClaims.val with
          | .nil => 0
          | .cons cRow claimsRest =>
            match claimsRest with
            | .cons _ _ => 0
            | .nil =>
              match cRow with
              | .nil => 0
              | .cons cWord cRowRest =>
                match cRowRest with
                | .cons _ _ => 0
                | .nil =>
                  let cField := glValBytes cWord
                  -- 3. Real Protocol `v6` keyed BLAKE3 Fiat-Shamir transcript
                  let trIn := v6SeedTagOnto
                    (u64BytesOnto (u64BytesOfU32 stmt.w0)
                      (u64BytesOnto (u64BytesOfU32 stmt.w1)
                        (u64BytesOnto cWord .nil)))
                  let trH := v6TranscriptBatchHash trIn
                  let trD := digest32ToDigestBytes trH
                  let zeta : ExtGl := { c0 := glValBytes trD.d0, c1 := glValBytes trD.d1, c2 := 1 }
                  let beta : ExtGl := { c0 := glValBytes trD.d2, c1 := glValBytes trD.d3, c2 := 3 }
                  let qBit := trD.d0.b0 % 2
                  let qBits : BitList := .cons qBit .nil
                  -- 4. Real Protocol `v6` keyed BLAKE3 MMCS verification (depth-1 tree)
                  let leafRows : U64ListList := .cons (.cons cWord .nil) .nil
                  let leafD := v6MerkleLeafHashChecked leafRows
                  let sibD := smokeDigestOfU32 mmcsSib
                  let expCap : DigestBytes :=
                    if qBit == 0 then v6MerkleCompress leafD.digest (smokeDigestOfU32 13)
                    else v6MerkleCompress (smokeDigestOfU32 13) leafD.digest
                  let mmcsOk := mmcsVerifyMulti (.cons expCap .nil) (.cons leafRows .nil)
                    (.cons 1 .nil) (.cons qBits .nil) (.cons sibD .nil) 1
                  if mmcsOk == 0 then 0
                  else
                    -- 5. Real AIR `SysNode` DAG + `traceSelectors` OOD quotient over real Goldilocks `p_GL`
                    let sel := traceSelectors zeta 2
                    let ctx : EvalCtx :=
                      { main := .cons (extOfBase mainVal) .nil
                        mainNext := .cons (extOfBase mainVal) .nil
                        prep := .nil, prepNext := .nil
                        s2 := .nil, s2Next := .nil
                        publics := .cons (extOfBase cField) .nil
                        isf := sel.isFirst, isl := sel.isLast, ist := sel.isTrans }
                    let airVal := evalAtFuel circ.nodes ctx (circ.nodeCount + 1) 2
                    let oodQ := extMul airVal sel.invVan
                    if glEq oodQ.c0 quotVal == 0 then 0
                    else
                      -- 6. Real Goldilocks `ExtGl` DEEP quotient (`extInvDirect`) + `friFold2` + Horner check
                      let x0 := glMul glCosetShift (glExpByBits (glTwoAdicGen 1) qBits)
                      let deepQ := extMul (extSub oodQ (extOfBase cField))
                        (extInvDirect (extSub zeta (extOfBase x0)))
                      let sibExt : ExtGl := { c0 := friSib, c1 := 7, c2 := 11 }
                      let folded :=
                        if qBit == 0 then friFold2 .nil 0 beta deepQ sibExt
                        else friFold2 .nil 0 beta sibExt deepQ
                      let finalPoly : ExtGlList := .cons { c0 := finalVal, c1 := folded.c1, c2 := folded.c2 } .nil
                      let expected := evalFinalPoly finalPoly 1
                      extEq folded expected

/-- **Live-Provable Goldilocks Benchmark Entrypoint (`entryCompressWrapSmoke`)**:
Exercises the real binary wire parser (`readSystem` / `readClaims`), real
`"ix/compress-wrap/v1\0"` 84-byte BLAKE3 statement digest, real keyed BLAKE3
transcript & MMCS, and real 64-bit Goldilocks $p_{\mathrm{GL}}$ `@[circuit_intrinsic "field.*"]`
AIR + DEEP + FRI verification! -/
@[circuit_budget 200 1200 700 200 24000]
def entryCompressWrapSmoke (stmt0 claimVal mainVal quotVal mmcsSib friSib finalVal : Nat) : Nat :=
  if stmt0 < 4294967296 && claimVal < 4294967296 && mmcsSib < 4294967296 then
    smokeVerifyCore stmt0 claimVal mainVal quotVal mmcsSib friSib finalVal
  else 0

/-! ## Section 7: Full End-to-End Real Proof Generator & Comprehensive `#guard` Suite -/

/-! ### Private Real Protocol `v6` Multi-STARK Mini-Prover over Goldilocks $p_{\mathrm{GL}}$

Constructs genuine, cryptographically valid serialized `(keyBytes, claimsBytes, proofBytes)`
for BOTH:
1. Standard `log_arity = 1`, `log_final_poly_len = 0`, `query_pow_bits = 1` (with real PoW grinding
   witness search, real non-empty claim `[42]`, real LogUp lookup accumulator balanced via degree-3
   interpolated `S2` trace, real keyed BLAKE3 MMCS trees, real DEEP quotient & FRI commit trees),
2. Multi-arity `log_arity = 2`, `log_final_poly_len = 1` (arity-4 FRI folding + degree-1 Horner
   final polynomial evaluation at `x_final`). -/

private def evalPolyBase (coeffs : NatList) (x : Nat) : Nat :=
  match coeffs with
  | .nil => 0
  | .cons c rest => glAdd c (glMul x (evalPolyBase rest x))
termination_by structural coeffs

private def evalPolyExtBase (coeffs : ExtGlList) (x : Nat) : ExtGl :=
  evalFinalPoly coeffs x

/-- 4-point inverse NTT on `H = {1, g2, g2^2, g2^3}` in `ExtGl`, returning degree-`< 4` coeffs. -/
private def idft4Ext (y0 y1 y2 y3 : ExtGl) : ExtGlList :=
  let w := glTwoAdicGen 2
  let winv := glInv w
  let w2 := glMul winv winv
  let w3 := glMul w2 winv
  let inv4 := glInv 4
  let c0 := extScale (extAdd (extAdd y0 y1) (extAdd y2 y3)) inv4
  let c1 := extScale (extAdd (extAdd y0 (extScale y1 winv)) (extAdd (extScale y2 w2) (extScale y3 w3))) inv4
  let c2 := extScale (extAdd (extAdd y0 (extScale y1 w2)) (extAdd y2 (extScale y3 w2))) inv4
  let c3 := extScale (extAdd (extAdd y0 (extScale y1 w3)) (extAdd (extScale y2 w2) (extScale y3 winv))) inv4
  .cons c0 (.cons c1 (.cons c2 (.cons c3 .nil)))

/-- Bit-reversal of a 3-bit integer `0..7` (for 8-point LDE coset indexing). -/
private def bitRevN (bits idx : Nat) : Nat :=
  bitsToNum (bitListRevOnto (takeBits (byteBitsOnto idx .nil) bits) .nil)

/-- Coset evaluation point `7 · g_h^(bitRev(h, rowIdx))` matching `finalizeBuckets`. -/
private def cosetPoint (logH rowIdx : Nat) : Nat :=
  let bits := takeBits (byteBitsOnto rowIdx .nil) logH
  glMul glCosetShift (glExpByBits (glTwoAdicGen logH) (bitListRevOnto bits .nil))

/-- Build a 1-matrix `logH`-height MMCS tree from `2^logH` leaf digests and return
`(rootDigest, siblingPathAtQueryIdx)` for 1 query. -/
private def mmcsTreeBuildAndOpenAux (level idx n : Nat) (leaves : DigestBytesList) :
    DigestBytes × DigestBytesList :=
  match level with
  | 0 =>
    match leaves with
    | .cons d _ => (d, .nil)
    | .nil => (dummyDigestBytes, .nil)
  | level' + 1 =>
    let sibIdx := if idx % 2 == 0 then idx + 1 else idx - 1
    let sib := getAt sibIdx leaves
    let nextLeaves := pairUp leaves
    let (root, restProof) := mmcsTreeBuildAndOpenAux level' (idx / 2) (n / 2) nextLeaves
    (root, .cons sib restProof)
termination_by structural level
where
  getAt : Nat → DigestBytesList → DigestBytes
    | 0, .cons d _ => d
    | k + 1, .cons _ rest => getAt k rest
    | _, .nil => dummyDigestBytes
  pairUp : DigestBytesList → DigestBytesList
    | .cons a (.cons b rest) => .cons (v6MerkleCompress a b) (pairUp rest)
    | _ => .nil

/-- Search for a real PoW grinding witness `w ∈ 0..fuel` satisfying `pcsCheckWitness`. -/
private def minePowWitness (input : ByteList) (bits fuel w : Nat) : U64Bytes :=
  match fuel with
  | 0 => u64BytesOfU32 w
  | fuel' + 1 =>
    let cand := u64BytesOfU32 w
    if (pcsCheckWitness input cand bits).ok == 1 then cand
    else minePowWitness input bits fuel' (w + 1)
termination_by structural fuel

private def evalMainRow : U64List := .cons (u64BytesOfNat 42) .nil
private def evalQuotRow : U64List := .cons u64Zero (.cons u64Zero (.cons u64Zero .nil))

private def buildLeafDigests (rows : U64ListList) : DigestBytesList :=
  match rows with
  | .nil => .nil
  | .cons r rest => .cons (v6MerkleLeafHash (.cons r .nil)) (buildLeafDigests rest)
termination_by structural rows

private def rowAt : Nat → U64ListList → U64List
  | 0, .cons r _ => r
  | k + 1, .cons _ rest => rowAt k rest
  | _, .nil => .nil

private def extAt : Nat → ExtGlList → ExtGl
  | 0, .cons e _ => e
  | k + 1, .cons _ rest => extAt k rest
  | _, .nil => extZero

private def buildS2LdeRows (s2c0 s2c1 s2c2 : NatList) (rem idx : Nat) : U64ListList :=
  match rem with
  | 0 => .nil
  | rem' + 1 =>
    let x := cosetPoint 3 idx
    let v0 := evalPolyBase s2c0 x
    let v1 := evalPolyBase s2c1 x
    let v2 := evalPolyBase s2c2 x
    let row : U64List := .cons (u64BytesOfNat v0) (.cons (u64BytesOfNat v1) (.cons (u64BytesOfNat v2) .nil))
    .cons row (buildS2LdeRows s2c0 s2c1 s2c2 rem' (idx + 1))
termination_by structural rem

private def replicateRow (r : U64List) : Nat → U64ListList
  | 0 => .nil
  | n + 1 => .cons r (replicateRow r n)
termination_by structural n => n

private def foldLayer2 (logFolded : Nat) (beta : ExtGl) (evals : ExtGlList) (rem pidx : Nat) : ExtGlList :=
  match rem with
  | 0 => .nil
  | rem' + 1 =>
    let e0 := extAt (2 * pidx) evals
    let e1 := extAt (2 * pidx + 1) evals
    let pBits := takeBits (byteBitsOnto pidx .nil) logFolded
    let f := friFold2 pBits logFolded beta e0 e1
    .cons f (foldLayer2 logFolded beta evals rem' (pidx + 1))
termination_by structural rem

private def foldLayer4 (logFolded : Nat) (beta : ExtGl) (evals : ExtGlList) (rem pidx : Nat) : ExtGlList :=
  match rem with
  | 0 => .nil
  | rem' + 1 =>
    let e0 := extAt (4 * pidx) evals
    let e1 := extAt (4 * pidx + 1) evals
    let e2 := extAt (4 * pidx + 2) evals
    let e3 := extAt (4 * pidx + 3) evals
    let pBits := takeBits (byteBitsOnto pidx .nil) logFolded
    let f := friFold4 pBits logFolded beta e0 e1 e2 e3
    .cons f (foldLayer4 logFolded beta evals rem' (pidx + 1))
termination_by structural rem

private def pairCommitLeafDigests (evals : ExtGlList) (rem pidx : Nat) : DigestBytesList :=
  match rem with
  | 0 => .nil
  | rem' + 1 =>
    let row := flatten2 (extAt (2 * pidx) evals) (extAt (2 * pidx + 1) evals)
    .cons (v6MerkleLeafHash (.cons row .nil)) (pairCommitLeafDigests evals rem' (pidx + 1))
termination_by structural rem

private def quadCommitLeafDigests (evals : ExtGlList) (rem pidx : Nat) : DigestBytesList :=
  match rem with
  | 0 => .nil
  | rem' + 1 =>
    let row := flatten4 (extAt (4 * pidx) evals) (extAt (4 * pidx + 1) evals)
      (extAt (4 * pidx + 2) evals) (extAt (4 * pidx + 3) evals)
    .cons (v6MerkleLeafHash (.cons row .nil)) (quadCommitLeafDigests evals rem' (pidx + 1))
termination_by structural rem

private def buildDeepLayer8 (s1Rows s2Rows qRows : U64ListList)
    (s1z0 s1z1 s2z0 s2z1 qz0 : ExtGlList) (colWs openWs : ExtGlList)
    (zeta zetaNext : ExtGl) (pin : Nat) (z0 : ExtGl) (rem idx : Nat) : ExtGlList :=
  match rem with
  | 0 => .nil
  | rem' + 1 =>
    let rS1 := rowAt idx s1Rows
    let rS2 := rowAt idx s2Rows
    let rQ := rowAt idx qRows
    let fS1 := roFold2pt rS1 s1z0 s1z1 colWs
    let fS2 := roFold2pt rS2 s2z0 s2z1 colWs
    let fQ := roFold1pt rQ qz0 colWs
    -- Under pinning stage 1 takes three weights (its row at `z₀` is `s1z0`: the trace is constant).
    let w0 := extAt 0 openWs; let w1 := extAt 1 openWs; let wP := extAt 2 openWs
    let w2 := extAt (2 + pin) openWs; let w3 := extAt (3 + pin) openWs; let w4 := extAt (4 + pin) openWs
    let ro0 := extAdd (extAdd (extMul w0 fS1.e0) (extMul w2 fS2.e0)) (extMul w4 fQ)
    let ro1 := extAdd (extMul w1 fS1.e1) (extMul w3 fS2.e1)
    let ro2 := extMul wP (roFold1pt rS1 s1z0 colWs)
    let x := cosetPoint 3 idx
    let d0 := extInvDirect (extSub zeta (extOfBase x))
    let d1 := extInvDirect (extSub zetaNext (extOfBase x))
    let ro01 := extAdd (extMul d0 ro0) (extMul d1 ro1)
    let ro := if pin == 1 then extAdd ro01 (extMul (extInvDirect (extSub z0 (extOfBase x))) ro2) else ro01
    .cons ro (buildDeepLayer8 s1Rows s2Rows qRows s1z0 s1z1 s2z0 s2z1 qz0 colWs openWs zeta zetaNext pin z0 rem' (idx + 1))
termination_by structural rem

/-- Real Goldilocks Protocol `v6` test fixture `(keyBytes, claimsBytes, proofBytes, stmtWords)`. -/
private structure RealFixture where
  keyBytes : ByteList
  claimsBytes : ByteList
  proofBytes : ByteList
  stmt : Digest32Words
  batch : BatchProof

private def fixtureLookupMultiplicity := glNeg (glInv 4)

private def realFixtureKey (mode pin : Nat) : ByteList :=
  let params : SysParams :=
    { logBlowup := 1
      capHeight := 0
      logFinalPolyLen := if mode == 2 then 1 else 0
      maxLogArity := if mode == 1 then 2 else 1
      numQueries := 1
      commitPowBits := 0
      queryPowBits := 1
      pinning := pin }
  -- Nodes: 0=Var(1,0,0) [main0], 1=Const(42), 2=Sub(0,1) [zero root], 3=Const(-4⁻¹ mod p_GL) [lookup mult]
  let nodes : SysNodeList :=
    .cons (.var 1 0 0) (.cons (.const 42) (.cons (.sub 0 1) (.cons (.const fixtureLookupMultiplicity) .nil)))
  let lks : SysLookupList :=
    .cons { multNode := 3, args := .cons 0 .nil } .nil
  let circ : SysCircuit :=
    { nodes := nodes, nodeCount := 4, zeros := .cons 2 .nil, maxDegree := 2
      lookups := lks, lookupGroupSize := 1, mainWidth := 1, prepWidth := 0
      prepHeight := 0, stage2Width := 3 }
  let vk := vkDigestOfMaterial 1 (vkCircuitOnto circ circ.nodeCount 1 .nil).bytes
  encodeSystem vk params (.cons circ .nil) .noCommit (.cons .noIdx .nil)

/-- Construct a 100% genuine, cryptographically valid Protocol `v6` Multi-STARK proof
over real Goldilocks $p_{\mathrm{GL}} = 2^{64} - 2^{32} + 1$ with:
- 1 circuit (`mainWidth = 1`, `stage2Width = 3`, `maxDegree = 2`, 1 real LogUp lookup),
- 1 non-empty public claim `[[42]]`,
- real degree-3 interpolated `S2` running sum canceling `claimsAcc([[42]])`,
- real keyed BLAKE3 MMCS commitments & opening proofs,
- real PoW grinding witness (`queryPowBits = 1`),
- configurable `mode`:
  * `0`: 2 binary (`log_arity = 1`) FRI rounds (`logFinalPolyLen = 0`),
  * `1`: 1 arity-4 (`log_arity = 2`) FRI round (`logFinalPolyLen = 0`),
  * `2`: 1 binary (`log_arity = 1`) FRI round + non-constant degree-1 Horner final polynomial (`logFinalPolyLen = 1`)! -/
private def buildRealFixture (mode : Nat) : RealFixture :=
  let keyBytes := realFixtureKey mode 1
  let claims : U64ListList := .cons (.cons (u64BytesOfNat 42) .nil) .nil
  let claimsBytes := encodeClaims claims
  let sys := (readSystem keyBytes).val
  -- Stage 1 LDE: constant 42 across all 8 coset rows
  let s1Rows := replicateRow evalMainRow 8
  let s1Leaves := buildLeafDigests s1Rows
  let (s1Root, _) := mmcsTreeBuildAndOpenAux 3 0 8 s1Leaves
  let s1Cap : DigestBytesList := .cons s1Root .nil
  let header : ShardHeader :=
    { active := .cons 1 .nil, stage1 := s1Cap, logDegrees := .cons 2 .nil, claims := claims }
  let headers : ShardHeaderList := .cons header .nil
  -- Under pinning the one active circuit claims its single main column, constantly `42`, at `z₀`
  let pinned : OpenedRound :=
    .cons (.cons (.cons (extOfBase 42) .nil) .nil) .nil
  let bfs := batchChallenges sys headers .nil pinned
  -- Compute exact `acc0 = (lch + 42)⁻¹`, and degree-3 `S2` polynomial interpolating
  -- `[0, -1/4·acc0, -2/4·acc0, -3/4·acc0]` on `H = {1, g2, g2^2, g2^3}`!
  let acc0 := extInvDirect (extAdd bfs.lch (extOfBase 42))
  let step := extScale acc0 fixtureLookupMultiplicity
  let s2p := idft4Ext extZero step (extScale step 2) (extScale step 3)
  let s2c0 : NatList := .cons (extAt 0 s2p).c0 (.cons (extAt 1 s2p).c0 (.cons (extAt 2 s2p).c0 (.cons (extAt 3 s2p).c0 .nil)))
  let s2c1 : NatList := .cons (extAt 0 s2p).c1 (.cons (extAt 1 s2p).c1 (.cons (extAt 2 s2p).c1 (.cons (extAt 3 s2p).c1 .nil)))
  let s2c2 : NatList := .cons (extAt 0 s2p).c2 (.cons (extAt 1 s2p).c2 (.cons (extAt 2 s2p).c2 (.cons (extAt 3 s2p).c2 .nil)))
  let s2Rows := buildS2LdeRows s2c0 s2c1 s2c2 8 0
  let s2Leaves := buildLeafDigests s2Rows
  let (s2Root, _) := mmcsTreeBuildAndOpenAux 3 0 8 s2Leaves
  let s2Cap : DigestBytesList := .cons s2Root .nil
  -- Quotient LDE: identically 0 across all 8 coset rows (since `comp(X)` has deg ≤ 3 and vanishes on all 4 pts of H!)
  let qRows := replicateRow evalQuotRow 8
  let qLeaves := buildLeafDigests qRows
  let (qRoot, _) := mmcsTreeBuildAndOpenAux 3 0 8 qLeaves
  let qCap : DigestBytesList := .cons qRoot .nil
  let accs : ExtGlList := .cons extZero .nil
  let sfs := shardFiatShamir bfs.input 0 s2Cap qCap accs
  let zeta := sfs.zeta
  let g2 := glTwoAdicGen 2
  let zetaNext := extScale zeta g2
  -- OOD openings at `zeta` and `zetaNext`
  let s1z0 : ExtGlList := .cons (extOfBase 42) .nil
  let s1z1 : ExtGlList := .cons (extOfBase 42) .nil
  let evalBasePolyExt (cs : NatList) (z : ExtGl) : ExtGl :=
    match cs with
    | .cons a0 (.cons a1 (.cons a2 (.cons a3 .nil))) =>
      extAdd (extOfBase a0)
        (extMul z (extAdd (extOfBase a1)
          (extMul z (extAdd (extOfBase a2) (extMul z (extOfBase a3))))))
    | _ => extZero
  let s2z0 : ExtGlList := .cons (evalBasePolyExt s2c0 zeta) (.cons (evalBasePolyExt s2c1 zeta) (.cons (evalBasePolyExt s2c2 zeta) .nil))
  let s2z1 : ExtGlList := .cons (evalBasePolyExt s2c0 zetaNext) (.cons (evalBasePolyExt s2c1 zetaNext) (.cons (evalBasePolyExt s2c2 zetaNext) .nil))
  let qz0 : ExtGlList := .cons extZero (.cons extZero (.cons extZero .nil))
  let stage1Opened : OpenedRound := .cons (.cons s1z0 (.cons s1z1 .nil)) .nil
  let stage2Opened : OpenedRound := .cons (.cons s2z0 (.cons s2z1 .nil)) .nil
  let qOpened : OpenedRound := .cons (.cons qz0 .nil) .nil
  -- Tensor FRI batching weights
  let stage1Pcs : OpenedRound :=
    .cons (.cons s1z0 (.cons s1z1 (.cons s1z0 .nil))) .nil
  let obs := roundOnto stage1Pcs (roundOnto stage2Opened (roundOnto qOpened .nil))
  let inp0 := byteListAppend sfs.postZetaInput obs
  let colRes := sampleExtN { input := inp0, output := .nil } (tensorNumChallenges 3)
  let openRes := sampleExtN colRes.state (tensorNumChallenges 6)
  let colWs := tensorWeights colRes.vals 3
  let openWs := tensorWeights openRes.vals 6
  -- DEEP quotient evaluations on the 8-point coset
  let layer0 := buildDeepLayer8 s1Rows s2Rows qRows s1z0 s1z1 s2z0 s2z1 qz0 colWs openWs zeta zetaNext 1 bfs.z0 8 0
  let friProof : FriProof :=
    if mode == 0 then
      -- 2 binary (`log_arity = 1`) FRI rounds: 8 -> 4 -> 2 (constant `final_poly`)
      let c0Leaves := pairCommitLeafDigests layer0 4 0
      let (c0Root, _) := mmcsTreeBuildAndOpenAux 2 0 4 c0Leaves
      let c0Cap : DigestBytesList := .cons c0Root .nil
      let sb0 := chSampleExt { input := snocCap openRes.state.input c0Cap, output := .nil }
      let layer1 := foldLayer2 2 sb0.val layer0 4 0
      let c1Leaves := pairCommitLeafDigests layer1 2 0
      let (c1Root, _) := mmcsTreeBuildAndOpenAux 1 0 2 c1Leaves
      let c1Cap : DigestBytesList := .cons c1Root .nil
      let sb1 := chSampleExt { input := snocCap sb0.state.input c1Cap, output := .nil }
      let layer2 := foldLayer2 1 sb1.val layer1 2 0
      let finalEval := extAt 0 layer2
      let finalPoly : ExtGlList := .cons finalEval .nil
      let inpF := byteListAppend sb1.state.input (extRowOnto finalPoly .nil)
      let oneU64 := u64BytesOfU32 1
      let inpA := snocU64 (snocU64 inpF oneU64) oneU64
      let qpw := minePowWitness inpA 1 100 0
      let pwRes := pcsCheckWitness inpA qpw 1
      let qBits := (chSampleBits pwRes.state 3).bits
      let qIdx := bitsToNum qBits
      let (_, s1Proof) := mmcsTreeBuildAndOpenAux 3 qIdx 8 s1Leaves
      let (_, s2Proof) := mmcsTreeBuildAndOpenAux 3 qIdx 8 s2Leaves
      let (_, qProof) := mmcsTreeBuildAndOpenAux 3 qIdx 8 qLeaves
      let (_, c0Proof) := mmcsTreeBuildAndOpenAux 2 (qIdx / 2) 4 c0Leaves
      let (_, c1Proof) := mmcsTreeBuildAndOpenAux 1 (qIdx / 4) 2 c1Leaves
      let sib0 := extAt (if qIdx % 2 == 0 then qIdx + 1 else qIdx - 1) layer0
      let p1 := qIdx / 2
      let sib1 := extAt (if p1 % 2 == 0 then p1 + 1 else p1 - 1) layer1
      let boS1 : BatchMultiOpening := { openedValues := .cons (.cons (rowAt qIdx s1Rows) .nil) .nil, openingProof := s1Proof }
      let boS2 : BatchMultiOpening := { openedValues := .cons (.cons (rowAt qIdx s2Rows) .nil) .nil, openingProof := s2Proof }
      let boQ : BatchMultiOpening := { openedValues := .cons (.cons (rowAt qIdx qRows) .nil) .nil, openingProof := qProof }
      let st0 : CommitPhaseMultiStep := { logArity := 1, siblingValues := .cons (.cons sib0 .nil) .nil, openingProof := c0Proof }
      let st1 : CommitPhaseMultiStep := { logArity := 1, siblingValues := .cons (.cons sib1 .nil) .nil, openingProof := c1Proof }
      { commitPhaseCommits := .cons c0Cap (.cons c1Cap .nil)
        commitPowWitnesses := .cons u64Zero (.cons u64Zero .nil)
        inputOpenings := .cons boS1 (.cons boS2 (.cons boQ .nil))
        commitPhaseOpenings := .cons st0 (.cons st1 .nil)
        finalPoly := finalPoly
        queryPowWitness := qpw }
    else if mode == 1 then
      -- 1 arity-4 (`log_arity = 2`) FRI round: 8 -> 2 directly!
      let c0Leaves := quadCommitLeafDigests layer0 2 0
      let (c0Root, _) := mmcsTreeBuildAndOpenAux 1 0 2 c0Leaves
      let c0Cap : DigestBytesList := .cons c0Root .nil
      let sb0 := chSampleExt { input := snocCap openRes.state.input c0Cap, output := .nil }
      let layer2 := foldLayer4 1 sb0.val layer0 2 0
      let finalEval := extAt 0 layer2
      let finalPoly : ExtGlList := .cons finalEval .nil
      let inpF := byteListAppend sb0.state.input (extRowOnto finalPoly .nil)
      let inpA := snocU64 inpF (u64BytesOfU32 2)
      let qpw := minePowWitness inpA 1 100 0
      let pwRes := pcsCheckWitness inpA qpw 1
      let qBits := (chSampleBits pwRes.state 3).bits
      let qIdx := bitsToNum qBits
      let (_, s1Proof) := mmcsTreeBuildAndOpenAux 3 qIdx 8 s1Leaves
      let (_, s2Proof) := mmcsTreeBuildAndOpenAux 3 qIdx 8 s2Leaves
      let (_, qProof) := mmcsTreeBuildAndOpenAux 3 qIdx 8 qLeaves
      let (_, c0Proof) := mmcsTreeBuildAndOpenAux 1 (qIdx / 4) 2 c0Leaves
      let base := (qIdx / 4) * 4
      let loc := qIdx % 4
      let sibs0 : ExtGlList :=
        if loc == 0 then .cons (extAt (base + 1) layer0) (.cons (extAt (base + 2) layer0) (.cons (extAt (base + 3) layer0) .nil))
        else if loc == 1 then .cons (extAt base layer0) (.cons (extAt (base + 2) layer0) (.cons (extAt (base + 3) layer0) .nil))
        else if loc == 2 then .cons (extAt base layer0) (.cons (extAt (base + 1) layer0) (.cons (extAt (base + 3) layer0) .nil))
        else .cons (extAt base layer0) (.cons (extAt (base + 1) layer0) (.cons (extAt (base + 2) layer0) .nil))
      let boS1 : BatchMultiOpening := { openedValues := .cons (.cons (rowAt qIdx s1Rows) .nil) .nil, openingProof := s1Proof }
      let boS2 : BatchMultiOpening := { openedValues := .cons (.cons (rowAt qIdx s2Rows) .nil) .nil, openingProof := s2Proof }
      let boQ : BatchMultiOpening := { openedValues := .cons (.cons (rowAt qIdx qRows) .nil) .nil, openingProof := qProof }
      let st0 : CommitPhaseMultiStep := { logArity := 2, siblingValues := .cons sibs0 .nil, openingProof := c0Proof }
      { commitPhaseCommits := .cons c0Cap .nil
        commitPowWitnesses := .cons u64Zero .nil
        inputOpenings := .cons boS1 (.cons boS2 (.cons boQ .nil))
        commitPhaseOpenings := .cons st0 .nil
        finalPoly := finalPoly
        queryPowWitness := qpw }
    else
      -- 1 binary (`log_arity = 1`) FRI round: 8 -> 4 + degree-1 Horner final polynomial `c0 + c1·X`!
      let c0Leaves := pairCommitLeafDigests layer0 4 0
      let (c0Root, _) := mmcsTreeBuildAndOpenAux 2 0 4 c0Leaves
      let c0Cap : DigestBytesList := .cons c0Root .nil
      let sb0 := chSampleExt { input := snocCap openRes.state.input c0Cap, output := .nil }
      let layer1 := foldLayer2 2 sb0.val layer0 4 0
      let c0 := extScale (extAdd (extAt 0 layer1) (extAt 1 layer1)) glInv2
      let c1 := extScale (extSub (extAt 0 layer1) (extAt 1 layer1)) glInv2
      let finalPoly : ExtGlList := .cons c0 (.cons c1 .nil)
      let inpF := byteListAppend sb0.state.input (extRowOnto finalPoly .nil)
      let inpA := snocU64 inpF (u64BytesOfU32 1)
      let qpw := minePowWitness inpA 1 100 0
      let pwRes := pcsCheckWitness inpA qpw 1
      let qBits := (chSampleBits pwRes.state 3).bits
      let qIdx := bitsToNum qBits
      let (_, s1Proof) := mmcsTreeBuildAndOpenAux 3 qIdx 8 s1Leaves
      let (_, s2Proof) := mmcsTreeBuildAndOpenAux 3 qIdx 8 s2Leaves
      let (_, qProof) := mmcsTreeBuildAndOpenAux 3 qIdx 8 qLeaves
      let (_, c0Proof) := mmcsTreeBuildAndOpenAux 2 (qIdx / 2) 4 c0Leaves
      let sib0 := extAt (if qIdx % 2 == 0 then qIdx + 1 else qIdx - 1) layer0
      let boS1 : BatchMultiOpening := { openedValues := .cons (.cons (rowAt qIdx s1Rows) .nil) .nil, openingProof := s1Proof }
      let boS2 : BatchMultiOpening := { openedValues := .cons (.cons (rowAt qIdx s2Rows) .nil) .nil, openingProof := s2Proof }
      let boQ : BatchMultiOpening := { openedValues := .cons (.cons (rowAt qIdx qRows) .nil) .nil, openingProof := qProof }
      let st0 : CommitPhaseMultiStep := { logArity := 1, siblingValues := .cons (.cons sib0 .nil) .nil, openingProof := c0Proof }
      { commitPhaseCommits := .cons c0Cap .nil
        commitPowWitnesses := .cons u64Zero .nil
        inputOpenings := .cons boS1 (.cons boS2 (.cons boQ .nil))
        commitPhaseOpenings := .cons st0 .nil
        finalPoly := finalPoly
        queryPowWitness := qpw }
  let sp : ShardProof :=
    { active := .cons 1 .nil
      commitments := { stage1 := s1Cap, stage2 := s2Cap, quotient := qCap }
      intermediateAccs := accs
      logDegrees := .cons 2 .nil
      openingProof := friProof
      quotientOpened := qOpened
      preprocessedOpened := .noPreprocessed
      stage1Opened := stage1Opened
      stage2Opened := stage2Opened }
  let batch : BatchProof := { headers := headers, messages := .nil, proofs := .cons sp .nil, pinned := pinned }
  let proofBytes := encodeBatchProof 1 batch
  let stmt := computeStatementDigest keyBytes claimsBytes
  { keyBytes := keyBytes, claimsBytes := claimsBytes, proofBytes := proofBytes, stmt := stmt, batch := batch }

private def fxBinary : RealFixture := buildRealFixture 0
private def fxArity4 : RealFixture := buildRealFixture 1
private def fxDeg1FinalPoly : RealFixture := buildRealFixture 2
private def fxCleared : RealFixture :=
  let key := realFixtureKey 0 0
  { fxBinary with keyBytes := key, stmt := computeStatementDigest key fxBinary.claimsBytes }

private def runVerifyFixture (fx : RealFixture) : Nat :=
  verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
    fx.stmt.w0 fx.stmt.w1 fx.stmt.w2 fx.stmt.w3 fx.stmt.w4 fx.stmt.w5 fx.stmt.w6 fx.stmt.w7
    fx.keyBytes fx.claimsBytes fx.proofBytes

-- 1. Full end-to-end binary round-trip & acceptance over real Goldilocks $p_{\mathrm{GL}}$
--    (using explicit test-only floor waiver `enforceFloor = 0` for 1-query mini-prover fixtures)
#guard runVerifyFixture fxBinary == 1
#guard runVerifyFixture fxArity4 == 1
#guard runVerifyFixture fxDeg1FinalPoly == 1
#guard runVerifyFixture fxCleared == 0

-- 1a. Stage-1 pinning: a changed value at `z₀`, a missing row of values, or a cleared pinning flag
--     in the key all reject
private def fxPinnedWith (pinned : OpenedRound) : RealFixture :=
  let proofBytes := encodeBatchProof 1 { fxBinary.batch with pinned := pinned }
  { fxBinary with proofBytes := proofBytes }

#guard runVerifyFixture (fxPinnedWith (.cons (.cons (.cons (extOfBase 43) .nil) .nil) .nil)) == 0
#guard runVerifyFixture (fxPinnedWith (.cons .nil .nil)) == 0
#guard runVerifyFixture (fxPinnedWith .nil) == 0
#guard runVerifyFixture { fxBinary with proofBytes := encodeBatchProof 0 fxBinary.batch } == 0
#guard runVerifyFixture { fxCleared with proofBytes := encodeBatchProof 0 fxBinary.batch } == 0
#guard (batchChallenges (readSystem fxBinary.keyBytes).val fxBinary.batch.headers .nil
  fxBinary.batch.pinned).z0 != extZero
#guard pinningPointOk extZero (.cons 2 .nil) 1 == 0
#guard pinningPointOk extOne (.cons 2 .nil) 1 == 0
#guard pinningPointOk (extOfBase glCosetShift) (.cons 2 .nil) 1 == 0
#guard glMul glCosetShift glCosetShiftInv == 1

-- 1b'. Row budgets: `shardRoundBudget = floor(3 p^3 / 2^130)`, exact `L ∈ {5, 8, 10}` preset budgets
#guard shardRoundBudget == 3 * glPrime ^ 3 / 2 ^ 130
#guard rowsBudgetNat == shardRoundBudget / 10
#guard rowsBudgetNat8 == shardRoundBudget / 28
#guard rowsBudgetNat10 == shardRoundBudget / 45
#guard rowBudgetOkWithFloor 0 (readSystem fxBinary.keyBytes).val fxBinary.batch.headers == 1
#guard rowBudgetOk (readSystem fxBinary.keyBytes).val fxBinary.batch.headers == 0 -- off-preset lb=1 rejected in prod!
#guard (batchBudgetRows (readSystem fxBinary.keyBytes).val.circuits fxBinary.batch.headers).fst > 0
#guard checkPinningRule { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 78, commitPowBits := 16, queryPowBits := 16, pinning := 0 } == 0
#guard checkPinningRule { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 78, commitPowBits := 16, queryPowBits := 16, pinning := 1 } == 1
#guard checkPinningRule { logBlowup := 1, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 309, commitPowBits := 0, queryPowBits := 0, pinning := 0 } == 1

-- 1b. Production `verifyRootBytes` (enforceFloor = 1) REJECTS below-floor synthetic fixtures!
#guard verifyRootBytes 0 0 0 0 0 0 0 0
  fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
  fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
  fxBinary.keyBytes fxBinary.claimsBytes fxBinary.proofBytes == 0

-- 1c. `checkSecurityFloor` exact CertiFRI proved-preset positive & negative controls (Finding 21)
-- Positive: exact proved presets (`L = 5` binary, `L = 8` balanced, `L = 10` ultraZk, unpinned fast)
#guard checkSecurityFloor { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 128, commitPowBits := 0, queryPowBits := 20, pinning := 1 } == 1
#guard checkSecurityFloor { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 160, commitPowBits := 16, queryPowBits := 20, pinning := 0 } == 1
#guard checkSecurityFloor { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 58, commitPowBits := 0, queryPowBits := 28, pinning := 1 } == 1
#guard checkSecurityFloor { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 55, commitPowBits := 0, queryPowBits := 30, pinning := 1 } == 1
#guard checkSecurityFloor { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 62, commitPowBits := 0, queryPowBits := 24, pinning := 0 } == 1
-- Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=118, qpow=16`), unbounded `lfp` ALL REJECTED!
#guard checkSecurityFloor { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 62, commitPowBits := 0, queryPowBits := 24, pinning := 1 } == 0
#guard checkSecurityFloor { logBlowup := 1, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 282, commitPowBits := 0, queryPowBits := 0, pinning := 0 } == 0
#guard checkSecurityFloor { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 118, commitPowBits := 16, queryPowBits := 16, pinning := 0 } == 0
#guard checkSecurityFloor { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 78, commitPowBits := 16, queryPowBits := 16, pinning := 0 } == 0
#guard checkSecurityFloor { logBlowup := 4, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 71, commitPowBits := 16, queryPowBits := 16, pinning := 0 } == 0
#guard checkSecurityFloor { logBlowup := 2, capHeight := 0, logFinalPolyLen := 1, maxLogArity := 1, numQueries := 128, commitPowBits := 0, queryPowBits := 20, pinning := 1 } == 0
#guard checkSecurityFloor { logBlowup := 0, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 300, commitPowBits := 0, queryPowBits := 32, pinning := 0 } == 0
#guard checkSecurityFloor { logBlowup := 5, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 100, commitPowBits := 0, queryPowBits := 16, pinning := 0 } == 0
#guard checkSecurityFloor { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 0, commitPowBits := 0, queryPowBits := 32, pinning := 0 } == 0
#guard checkSecurityFloor { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 80, commitPowBits := 33, queryPowBits := 16, pinning := 0 } == 0
#guard checkSecurityFloor { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 80, commitPowBits := 16, queryPowBits := 33, pinning := 0 } == 0
#guard checkSecurityFloor { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 67, commitPowBits := 0, queryPowBits := 18, pinning := 0 } == 0 -- conjectured 219 < 220
#guard checkSecurityFloor { logBlowup := 4, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 65, commitPowBits := 0, queryPowBits := 20, pinning := 0 } == 0 -- UD 79280 < 80000
#guard checkSecurityFloor { logBlowup := 1, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 281, commitPowBits := 0, queryPowBits := 0, pinning := 0 } == 0 -- Johnson 127855 < 128000

-- 1d. Finding 21 P0 forgery & unsegmented-ROM multi-shard negative controls on `verifyRootBytes`
private def mkForgedRootKey (lb mw md : Nat) (nodes : SysNodeList) (nc : Nat) (zeros : NatList) :
    ByteList :=
  let params : SysParams :=
    { logBlowup := lb, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1
      numQueries := 128, commitPowBits := 0, queryPowBits := 20, pinning := 1 }
  let circ : SysCircuit :=
    { nodes := nodes, nodeCount := nc, zeros := zeros, maxDegree := md
      lookups := .nil, lookupGroupSize := 1, mainWidth := mw, prepWidth := 0
      prepHeight := 0, stage2Width := 3 }
  let vk := vkDigestOfMaterial 1 (vkCircuitOnto circ 0 0 .nil).bytes
  encodeSystem vk params (.cons circ .nil) .noCommit (.cons .noIdx .nil)

private def checkForgedRootRejected (kb : ByteList) : Nat :=
  let st := computeStatementDigest kb fxBinary.claimsBytes
  verifyRootBytes 0 0 0 0 0 0 0 0 st.w0 st.w1 st.w2 st.w3 st.w4 st.w5 st.w6 st.w7
    kb fxBinary.claimsBytes fxBinary.proofBytes

-- Forged `maxDegree = 10` at `lb = 2` (`qd = 16 > 4`) REJECTED by `verifyRootBytes`!
#guard checkForgedRootRejected (mkForgedRootKey 2 1 10
  (.cons (.var 1 0 0) (.cons (.mul 0 0) (.cons (.mul 1 1) (.cons (.mul 2 2) (.cons (.mul 3 1) .nil)))))
  5 (.cons 4 .nil)) == 0
-- Forged under-declared `maxDegree = 2` on deg-5 constraint REJECTED by `verifyRootBytes`!
#guard checkForgedRootRejected (mkForgedRootKey 2 1 2
  (.cons (.var 1 0 0) (.cons (.mul 0 0) (.cons (.mul 1 1) (.cons (.mul 2 0) .nil))))
  4 (.cons 3 .nil)) == 0
-- Forged `IsTransition^2` constraint REJECTED by `verifyRootBytes`!
#guard checkForgedRootRejected (mkForgedRootKey 2 1 1
  (.cons .isTransition (.cons (.mul 0 0) (.cons (.var 1 0 0) (.cons (.mul 1 2) .nil))))
  4 (.cons 3 .nil)) == 0
-- Forged `Stage2`-in-`zeros` constraint REJECTED by `verifyRootBytes`!
#guard checkForgedRootRejected (mkForgedRootKey 2 1 1
  (.cons (.var 2 0 0) .nil) 1 (.cons 0 .nil)) == 0

-- Unsegmented `ROM = 2` multi-shard guard: 1 shard ACCEPTED, 2 shards REJECTED!
private def unsegRomCirc : SysCircuit :=
  { nodes := .cons (.const 2) (.cons (.const 1) (.cons (.var 1 0 0)
      (.cons (.var 1 0 1) (.cons (.var 1 0 2) (.cons (.neg 4) .nil)))))
    nodeCount := 6, zeros := .nil, maxDegree := 2
    lookups := .cons { multNode := 5, args := .cons 0 (.cons 1 (.cons 2 (.cons 3 .nil))) } .nil
    lookupGroupSize := 1, mainWidth := 3, prepWidth := 0, prepHeight := 0, stage2Width := 3 }
private def dummyHdr : ShardHeader :=
  { active := .cons 1 .nil, stage1 := .nil, logDegrees := .cons 2 .nil, claims := .nil }
#guard assertUnsegmentedRomShardsOk (.cons unsegRomCirc .nil) (.cons dummyHdr .nil) == 1
#guard assertUnsegmentedRomShardsOk (.cons unsegRomCirc .nil) (.cons dummyHdr (.cons dummyHdr .nil)) == 0

-- 2. Reserved words non-zero rejected
#guard verifyRootBytesWithFloor 0 1 0 0 0 0 0 0 0
  fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
  fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
  fxBinary.keyBytes fxBinary.claimsBytes fxBinary.proofBytes == 0

-- 3. Wrong `"ix/compress-wrap/v1\0"` statement digest rejected
#guard verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
  (fxBinary.stmt.w0 + 1) fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
  fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
  fxBinary.keyBytes fxBinary.claimsBytes fxBinary.proofBytes == 0

-- 4. Bad magic (`proto_ver != 7`, here the v6 key layout) rejected (even with recomputed
-- statement digest!)
private def badMagicKey : ByteList :=
  match fxBinary.keyBytes with | .nil => .nil | .cons _ rest => .cons 6 rest
private def badMagicStmt : Digest32Words := computeStatementDigest badMagicKey fxBinary.claimsBytes
#guard verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
  badMagicStmt.w0 badMagicStmt.w1 badMagicStmt.w2 badMagicStmt.w3
  badMagicStmt.w4 badMagicStmt.w5 badMagicStmt.w6 badMagicStmt.w7
  badMagicKey fxBinary.claimsBytes fxBinary.proofBytes == 0

-- 5. Non-canonical `≥ p_GL` field element in claims rejected
private def badCanonClaims : ByteList := encodeClaims (.cons (.cons (u64BytesOfNat glPrime) .nil) .nil)
private def badCanonStmt : Digest32Words := computeStatementDigest fxBinary.keyBytes badCanonClaims
#guard verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
  badCanonStmt.w0 badCanonStmt.w1 badCanonStmt.w2 badCanonStmt.w3
  badCanonStmt.w4 badCanonStmt.w5 badCanonStmt.w6 badCanonStmt.w7
  fxBinary.keyBytes badCanonClaims fxBinary.proofBytes == 0

-- 6. Trailing byte in proof / key / claims rejected
#guard verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
  fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
  fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
  fxBinary.keyBytes fxBinary.claimsBytes (byteListAppend fxBinary.proofBytes (.cons 0 .nil)) == 0

private def trailingKey : ByteList := byteListAppend fxBinary.keyBytes (.cons 0 .nil)
private def trailingKeyStmt : Digest32Words := computeStatementDigest trailingKey fxBinary.claimsBytes
#guard verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
  trailingKeyStmt.w0 trailingKeyStmt.w1 trailingKeyStmt.w2 trailingKeyStmt.w3
  trailingKeyStmt.w4 trailingKeyStmt.w5 trailingKeyStmt.w6 trailingKeyStmt.w7
  trailingKey fxBinary.claimsBytes fxBinary.proofBytes == 0

-- 7. Tampered MMCS sibling in `inputOpenings` rejected
private def tamperMmcsProof : ByteList :=
  match fxBinary.batch.proofs with
  | .cons sp rest =>
    let op := sp.openingProof
    let io' := match op.inputOpenings with
      | .cons boS1 ioRest =>
        let p' := match boS1.openingProof with
          | .cons d dpRest => .cons { d with d0 := { d.d0 with b0 := (d.d0.b0 + 1) % 256 } } dpRest
          | .nil => .nil
        BatchMultiOpeningList.cons { boS1 with openingProof := p' } ioRest
      | .nil => .nil
    let sp' := { sp with openingProof := { op with inputOpenings := io' } }
    encodeBatchProof 1 { fxBinary.batch with proofs := .cons sp' rest }
  | .nil => .nil

#guard verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
  fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
  fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
  fxBinary.keyBytes fxBinary.claimsBytes tamperMmcsProof == 0

-- 8. Tampered OOD quotient opening rejected
private def tamperOodProof : ByteList :=
  match fxBinary.batch.proofs with
  | .cons sp rest =>
    let q' : OpenedRound := .cons (.cons (.cons extOne (.cons extZero (.cons extZero .nil))) .nil) .nil
    let sp' := { sp with quotientOpened := q' }
    encodeBatchProof 1 { fxBinary.batch with proofs := .cons sp' rest }
  | .nil => .nil

#guard verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
  fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
  fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
  fxBinary.keyBytes fxBinary.claimsBytes tamperOodProof == 0

-- 9. Tampered PoW grinding witness rejected (both canonical bad-grinding AND non-canonical `≥ p_GL`,
--    AND nonzero witness when `powBits == 0`)
private def findBadPowWitness (input : ByteList) (fuel w : Nat) : U64Bytes :=
  match fuel with
  | 0 => u64BytesOfU32 w
  | fuel' + 1 =>
    let cand := u64BytesOfU32 w
    if (pcsCheckWitness input cand 1).ok == 0 then cand
    else findBadPowWitness input fuel' (w + 1)
termination_by structural fuel

private def tamperPowNonCanonProof : ByteList :=
  match fxBinary.batch.proofs with
  | .cons sp rest =>
    let op := sp.openingProof
    let sp' := { sp with openingProof := { op with queryPowWitness := u64BytesOfNat glPrime } }
    encodeBatchProof 1 { fxBinary.batch with proofs := .cons sp' rest }
  | .nil => .nil

private def tamperNonzeroCommitPowProof : ByteList :=
  match fxBinary.batch.proofs with
  | .cons sp rest =>
    let op := sp.openingProof
    let cpw' := match op.commitPowWitnesses with
      | .cons _ cpwRest => U64List.cons (u64BytesOfU32 1) cpwRest
      | .nil => .nil
    let sp' := { sp with openingProof := { op with commitPowWitnesses := cpw' } }
    encodeBatchProof 1 { fxBinary.batch with proofs := .cons sp' rest }
  | .nil => .nil

private def tamperPowCanonBadProof : ByteList :=
  match fxBinary.batch.proofs with
  | .cons sp rest =>
    let op := sp.openingProof
    let sys := (readSystem fxBinary.keyBytes).val
    let bfs := batchChallenges sys fxBinary.batch.headers fxBinary.batch.messages fxBinary.batch.pinned
    let sfs := shardFiatShamir bfs.input 0 sp.commitments.stage2 sp.commitments.quotient sp.intermediateAccs
    let s1 := (appendPinRows sp.stage1Opened (nextPins fxBinary.batch.pinned)).round
    let obs := roundOnto s1 (roundOnto sp.stage2Opened (roundOnto sp.quotientOpened .nil))
    let colRes := sampleExtN { input := byteListAppend sfs.postZetaInput obs, output := .nil } (tensorNumChallenges 3)
    let openRes := sampleExtN colRes.state (tensorNumChallenges 6)
    let betaRes := pcsBetas openRes.state.input op.commitPhaseCommits op.commitPowWitnesses 0
    let inpF := byteListAppend betaRes.state.input (extRowOnto op.finalPoly .nil)
    let inpA := obsLogArities inpF op.commitPhaseOpenings
    let badW := findBadPowWitness inpA 100 0
    let sp' := { sp with openingProof := { op with queryPowWitness := badW } }
    encodeBatchProof 1 { fxBinary.batch with proofs := .cons sp' rest }
  | .nil => .nil

#guard verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
  fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
  fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
  fxBinary.keyBytes fxBinary.claimsBytes tamperPowNonCanonProof == 0

#guard verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
  fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
  fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
  fxBinary.keyBytes fxBinary.claimsBytes tamperPowCanonBadProof == 0

#guard verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
  fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
  fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
  fxBinary.keyBytes fxBinary.claimsBytes tamperNonzeroCommitPowProof == 0

#guard (pcsCheckWitness .nil u64Zero 0).ok == 1
#guard (pcsCheckWitness .nil (u64BytesOfU32 1) 0).ok == 0

-- 10. Tampered FRI sibling value (bad FRI fold) rejected
private def tamperFriFoldProof : ByteList :=
  match fxBinary.batch.proofs with
  | .cons sp rest =>
    let op := sp.openingProof
    let steps' := match op.commitPhaseOpenings with
      | .cons st0 stRest =>
        let sv' := match st0.siblingValues with
          | .cons (.cons s0 sNil) svRest =>
            ExtGlListList.cons (.cons { s0 with c0 := glAdd s0.c0 1 } sNil) svRest
          | other => other
        CommitPhaseMultiStepList.cons { st0 with siblingValues := sv' } stRest
      | .nil => .nil
    let sp' := { sp with openingProof := { op with commitPhaseOpenings := steps' } }
    encodeBatchProof 1 { fxBinary.batch with proofs := .cons sp' rest }
  | .nil => .nil

#guard verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
  fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
  fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
  fxBinary.keyBytes fxBinary.claimsBytes tamperFriFoldProof == 0

-- 11. Tampered final polynomial rejected
private def tamperFinalPolyProof : ByteList :=
  match fxBinary.batch.proofs with
  | .cons sp rest =>
    let op := sp.openingProof
    let fp' := match op.finalPoly with
      | .cons e0 fpRest => ExtGlList.cons { e0 with c0 := glAdd e0.c0 1 } fpRest
      | .nil => .nil
    let sp' := { sp with openingProof := { op with finalPoly := fp' } }
    encodeBatchProof 1 { fxBinary.batch with proofs := .cons sp' rest }
  | .nil => .nil

#guard verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
  fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
  fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
  fxBinary.keyBytes fxBinary.claimsBytes tamperFinalPolyProof == 0

-- 12. Arity-8 (`log_arity = 3`) FRI folding & Horner final polynomial algebraic identity over Goldilocks `p_GL`
private def glPoly8 : ExtGlList :=
  .cons { c0 := 11, c1 := 22, c2 := 33 }
  (.cons { c0 := 44, c1 := 55, c2 := 66 }
  (.cons { c0 := 77, c1 := 88, c2 := 99 }
  (.cons { c0 := 101, c1 := 202, c2 := 303 }
  (.cons { c0 := 404, c1 := 505, c2 := 606 }
  (.cons { c0 := 707, c1 := 808, c2 := 909 }
  (.cons { c0 := 12345678901234567, c1 := 98765432109876543, c2 := 55555555555555555 }
  (.cons { c0 := 11111111111111111, c1 := 22222222222222222, c2 := 33333333333333333 } .nil)))))))

private def evalPolyExtZ (coeffs : ExtGlList) (z : ExtGl) : ExtGl :=
  match coeffs with
  | .nil => extZero
  | .cons c rest => extAdd c (extMul (evalPolyExtZ rest z) z)
termination_by structural coeffs

#guard
  let parentBits : BitList := .cons 1 (.cons 0 .nil)
  let g := glTwoAdicGen 5
  let s := glExpByBits g (bitListRevOnto parentBits .nil)
  let w := glTwoAdicGen 3
  let w2 := glMul w w
  let w3 := glMul w2 w
  let e0 := evalFinalPoly glPoly8 s
  let e1 := evalFinalPoly glPoly8 (glNeg s)
  let e2 := evalFinalPoly glPoly8 (glMul s w2)
  let e3 := evalFinalPoly glPoly8 (glNeg (glMul s w2))
  let e4 := evalFinalPoly glPoly8 (glMul s w)
  let e5 := evalFinalPoly glPoly8 (glNeg (glMul s w))
  let e6 := evalFinalPoly glPoly8 (glMul s w3)
  let e7 := evalFinalPoly glPoly8 (glNeg (glMul s w3))
  let beta : ExtGl := { c0 := 17, c1 := 29, c2 := 43 }
  friFold8 parentBits 2 beta e0 e1 e2 e3 e4 e5 e6 e7 == evalPolyExtZ glPoly8 beta

-- 13. Live-provable `entryCompressWrapSmoke` valid witness & full tamper rejection suite
private def smokeValidWitness : Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let claimVal := 42
  let mainVal := 1234567890123456789
  let mmcsSib := 13
  let friSib := 71
  let stmt := computeStatementDigest smokeKeyBytes (smokeClaimsBytes claimVal)
  let cWord := u64BytesOfU32 claimVal
  let trIn := v6SeedTagOnto
    (u64BytesOnto (u64BytesOfU32 stmt.w0)
      (u64BytesOnto (u64BytesOfU32 stmt.w1)
        (u64BytesOnto cWord .nil)))
  let trD := digest32ToDigestBytes (v6TranscriptBatchHash trIn)
  let zeta : ExtGl := { c0 := glValBytes trD.d0, c1 := glValBytes trD.d1, c2 := 1 }
  let beta : ExtGl := { c0 := glValBytes trD.d2, c1 := glValBytes trD.d3, c2 := 3 }
  let qBit := trD.d0.b0 % 2
  let qBits : BitList := .cons qBit .nil
  let sel := traceSelectors zeta 2
  let airVal := extSub (extOfBase mainVal) (extOfBase claimVal)
  let oodQ := extMul airVal sel.invVan
  let quotVal := oodQ.c0
  let x0 := glMul glCosetShift (glExpByBits (glTwoAdicGen 1) qBits)
  let deepQ := extMul (extSub oodQ (extOfBase claimVal)) (extInvDirect (extSub zeta (extOfBase x0)))
  let sibExt : ExtGl := { c0 := friSib, c1 := 7, c2 := 11 }
  let folded :=
    if qBit == 0 then friFold2 .nil 0 beta deepQ sibExt
    else friFold2 .nil 0 beta sibExt deepQ
  (stmt.w0, claimVal, mainVal, quotVal, mmcsSib, friSib, folded.c0)

#guard
  let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
  entryCompressWrapSmoke s0 cv mv qv ms fs fv == 1

#guard
  let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
  entryCompressWrapSmoke (s0 + 1) cv mv qv ms fs fv == 0   -- tampered statement digest
#guard
  let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
  entryCompressWrapSmoke s0 (cv + 1) mv qv ms fs fv == 0   -- tampered claim
#guard
  let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
  entryCompressWrapSmoke s0 cv (glAdd mv 1) qv ms fs fv == 0 -- tampered AIR main opening
#guard
  let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
  entryCompressWrapSmoke s0 cv mv (glAdd qv 1) ms fs fv == 0 -- tampered 64-bit Goldilocks OOD quotient
#guard
  let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
  entryCompressWrapSmoke s0 cv mv qv (ms + 1) fs fv == 0   -- tampered MMCS sibling
#guard
  let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
  entryCompressWrapSmoke s0 cv mv qv ms (glAdd fs 1) fv == 0 -- tampered FRI sibling
#guard
  let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
  entryCompressWrapSmoke s0 cv mv qv ms fs (glAdd fv 1) == 0 -- tampered 64-bit Goldilocks final poly

/-! ## Sidecar Fast-Path / Cold-Path Chip Outlining Schedule

Pure sidecar `Ix.Circuit` metadata (`@[circuit_split_fastpath]`): zero `ConstantInfo` or Ixon
address mutation, zero effect on pure Lean semantics. Instructs the certified `SplitFastpath` pass
to outline heavy cold arms (e.g., arity-4/8 FRI folds away from hot binary `la == 1` queries,
unpinned budget checks away from pinned batches, and wide `SysNode` / early-reject arms) into
dedicated cold join-point chips so hot verifier chips remain narrow. -/

attribute [circuit_split_fastpath]
  CompressWrapPure.verifyQueryMulti
  CompressWrapPure.evalAtFuel
  CompressWrapPure.logupStepsFold
  CompressWrapPure.oodLoop
  CompressWrapPure.pcsFriVerify
  CompressWrapPure.rowBudgetOk
  CompressWrapPure.verifyShardWithFloor
  CompressWrapPure.verifyBatchWithFloor
  CompressWrapPure.frontierMergeFuel
  CompressWrapPure.frontierLevelFuel
  CompressWrapPure.finalizeBuckets

-- 14. `AdmissionSpec` parity: K-lane logical row weighting (`circuitRowWeights`), F40 Part C
--     (no `ph ≠ 0` bypass!), canonical segmented `<ROM:1>`, and F58/F59 `assertNoForbiddenMemseg`.
private def mkCanonRom1SingleLane : SysCircuit :=
  -- Single-lane canonical segmented `<ROM:1>` (`mw = 4`, `lcount = 3`, `zcount = 4`):
  -- cols: 0=count, 1=active, 2=addr, 3=payload; next: active_next(1), addr_next(2)
  let nodes : SysNodeList :=
    .cons (.const 1)                           -- 0: 1
    (.cons (.const 2)                          -- 1: 2 (ROM tag)
    (.cons (.const 16)                         -- 2: 16 (MEMSEG tag)
    (.cons (.var 1 0 0)                        -- 3: count
    (.cons (.var 1 0 1)                        -- 4: active
    (.cons (.var 1 0 2)                        -- 5: addr
    (.cons (.var 1 0 3)                        -- 6: payload
    (.cons (.neg 3)                            -- 7: -count
    (.cons (.neg 4)                            -- 8: -active
    (.cons (.add 5 0)                          -- 9: addr + 1
    (.cons (.sub 0 4)                          -- 10: 1 - active
    (.cons (.mul 4 10)                         -- 11: active * (1 - active)
    (.cons (.mul 3 10)                         -- 12: count * (1 - active)
    (.cons .isTransition                       -- 13: IsTransition
    (.cons (.var 1 1 1)                        -- 14: MainNext(active)
    (.cons (.var 1 1 2)                        -- 15: MainNext(addr)
    (.cons (.mul 13 14)                        -- 16: IsTransition * MainNext(active)
    (.cons (.mul 16 10)                        -- 17: IsTransition * MainNext(active) * (1 - active)
    (.cons (.sub 15 9)                         -- 18: MainNext(addr) - (addr + 1)
    (.cons (.mul 16 18)                        -- 19: IsTransition * MainNext(active) * (MainNext(addr) - (addr + 1))
      .nil)))))))))))))))))))
  let lks : SysLookupList :=
    .cons { multNode := 7, args := .cons 1 (.cons 0 (.cons 5 (.cons 6 .nil))) }
    (.cons { multNode := 4, args := .cons 2 (.cons 0 (.cons 5 .nil)) }
    (.cons { multNode := 8, args := .cons 2 (.cons 0 (.cons 9 .nil)) } .nil))
  { nodes := nodes, nodeCount := 20,
    zeros := .cons 11 (.cons 12 (.cons 17 (.cons 19 .nil))),
    maxDegree := 3, lookups := lks, lookupGroupSize := 1,
    mainWidth := 4, prepWidth := 0, prepHeight := 0, stage2Width := 3 }

#guard
  let nodes : SysNodeList :=
    .cons (.const 1) (.cons (.const 2) (.cons (.const 16)
      (.cons (.var 1 0 0) (.cons (.neg 3) .nil))))
  let callPull : SysLookup := { multNode := 4, args := .cons 0 .nil }
  let callPushConst1 : SysLookup := { multNode := 0, args := .cons 0 .nil }
  let romPull : SysLookup := { multNode := 4, args := .cons 1 (.cons 0 (.cons 3 (.cons 3 .nil))) }
  let memsegSpoof : SysLookup := { multNode := 0, args := .cons 2 (.cons 0 (.cons 3 .nil)) }
  let mkCirc (lks : SysLookupList) (mw ph : Nat) : SysCircuit :=
    { nodes := nodes, nodeCount := 5, zeros := .nil, maxDegree := 3, lookups := lks,
      lookupGroupSize := 1, mainWidth := mw, prepWidth := if ph == 0 then 0 else 1,
      prepHeight := ph, stage2Width := 0 }
  let fn4Lks : SysLookupList :=
    .cons callPull (.cons callPull (.cons callPull (.cons callPull (.cons callPushConst1 .nil))))
  let rom8Lks : SysLookupList :=
    .cons romPull (.cons romPull (.cons romPull (.cons romPull
      (.cons romPull (.cons romPull (.cons romPull (.cons romPull .nil)))))))
  let circuits : SysCircuitList :=
    .cons (mkCirc fn4Lks 16 0)
      (.cons (mkCirc rom8Lks 25 0)
        (.cons (mkCirc fn4Lks 16 256)
          (.cons mkCanonRom1SingleLane .nil)))
  let spoofCirc := mkCirc (.cons memsegSpoof .nil) 25 0
  let dynCirc := mkCirc (.cons { multNode := 0, args := .cons 3 .nil } .nil) 4 0
  (match circuitRowWeights circuits with
   | .cons 4 (.cons 8 (.cons 4 (.cons 1 .nil))) => true
   | _ => false) &&
  (assertNoForbiddenMemseg circuits == 1) &&
  (assertNoForbiddenMemseg (.cons spoofCirc .nil) == 0) &&
  (assertNoForbiddenMemseg (.cons mkCanonRom1SingleLane (.cons dynCirc .nil)) == 0) &&
  (assertNoForbiddenMemseg (.cons dynCirc .nil) == 1)

end CompressWrapPure
