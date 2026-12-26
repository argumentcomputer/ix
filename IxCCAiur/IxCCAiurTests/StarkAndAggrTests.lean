import LSpec
import IxCCAiur.Compression.StarkWire
import IxCCAiur.Compression.AggregatePure

/-! # Compiled LSpec Suite for `StarkWire` and `AggregatePure`

Migrated verbatim from inline `#guard` assertions in `StarkWire.lean` and `AggregatePure.lean`. -/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCCAiurTests.StarkAndAggrTests

namespace StarkWireSection
open StarkWire

/-! ## Section 5: Pure-Lean Self-Checks (`#guard`) -/

-- 1. Exact Goldilocks $p_{\mathrm{GL}} = 2^{64} - 2^{32} + 1$ constants & arithmetic

-- 2. Canonical byte checks (< p_GL vs == p_GL vs == 2^64 - 1)

-- 3. Cubic extension `ExtGl` & `checked def extInv` over real Goldilocks $p_{\mathrm{GL}}$
private def testExtA : ExtGl :=
  { c0 := 1234567890123456789, c1 := 9876543210987654321, c2 := 4242424242424242424 }
private def testExtB : ExtGl :=
  { c0 := 1111111111111111111, c1 := 2222222222222222222, c2 := 3333333333333333333 }


-- 4. Official BLAKE3 test vectors (0 B, 3 B "abc", 84 B `Statement::preimage`, 1025 B, 2049 B)
--    and all three Protocol `v6` `derive_key_context` CVs from first principles
private def zeroBlock16 : Block16 :=
  { m0 := 0, m1 := 0, m2 := 0, m3 := 0, m4 := 0, m5 := 0, m6 := 0, m7 := 0
    m8 := 0, m9 := 0, m10 := 0, m11 := 0, m12 := 0, m13 := 0, m14 := 0, m15 := 0 }

private def v6LeafCtxBlock : Block16 :=
  { m0 := 0x746c756d, m1 := 0x74732d69, m2 := 0x2f6b7261, m3 := 0x6d2f3676
    m4 := 0x6c6b7265, m5 := 0x656c2f65, m6 := 0x00006661, m7 := 0
    m8 := 0, m9 := 0, m10 := 0, m11 := 0, m12 := 0, m13 := 0, m14 := 0, m15 := 0 }

private def v6CompressCtxBlock : Block16 :=
  { m0 := 0x746c756d, m1 := 0x74732d69, m2 := 0x2f6b7261, m3 := 0x6d2f3676
    m4 := 0x6c6b7265, m5 := 0x6f632f65, m6 := 0x6572706d, m7 := 0x00007373
    m8 := 0, m9 := 0, m10 := 0, m11 := 0, m12 := 0, m13 := 0, m14 := 0, m15 := 0 }

private def v6TranscriptCtxBlock : Block16 :=
  { m0 := 0x746c756d, m1 := 0x74732d69, m2 := 0x2f6b7261, m3 := 0x742f3676
    m4 := 0x736e6172, m5 := 0x70697263, m6 := 0x61622f74, m7 := 0x00686374
    m8 := 0, m9 := 0, m10 := 0, m11 := 0, m12 := 0, m13 := 0, m14 := 0, m15 := 0 }


private def officialEmptyDigest : Digest32 :=
  { w0 := 0xb94913af, w1 := 0xa6a1f9f5, w2 := 0xea4d40a0, w3 := 0x49c9dc36
    w4 := 0xc925cb9b, w5 := 0xb712c1ad, w6 := 0xca939acc, w7 := 0x62321fe4 }

private def officialAbcDigest : Digest32 :=
  { w0 := 0xacb33764, w1 := 0x33514638, w2 := 0x753bb6ff, w3 := 0xb58d3a27
    w4 := 0x4658c548, w5 := 0x03db795d, w6 := 0x6c9c35fd, w7 := 0x859dbdd5 }

-- Official 84-byte `CompressWrap::Statement::preimage` for `(BLAKE3(""), BLAKE3(""))`
private def officialEmptyStmtWords : Digest32Words :=
  { w0 := 0x56c3c91d, w1 := 0x981734c9, w2 := 0x064ca7e8, w3 := 0x7263304b
    w4 := 0x868f8d1e, w5 := 0xbc2fa8d9, w6 := 0xbc4def91, w7 := 0xf7f34a40 }


-- Multi-chunk BLAKE3 (1025 bytes = 2 chunks, 2049 bytes = 3 chunks)
private def seqBytesMod251Aux : Nat → Nat → ByteList → ByteList
  | 0, _, acc => acc
  | n + 1, idx, acc => seqBytesMod251Aux n (idx - 1) (.cons ((idx - 1) % 251) acc)
termination_by structural n => n

private def seqBytesMod251 (n : Nat) : ByteList :=
  seqBytesMod251Aux n n .nil

private def official1025Digest : Digest32 :=
  { w0 := 0xae7802d0, w1 := 0xb327eb47, w2 := 0x67cfae4f, w3 := 0x3f26feb4
    w4 := 0x2941d582, w5 := 0xd9ffc116, w6 := 0xfbb78c7c, w7 := 0x44844b81 }

private def official2049Digest : Digest32 :=
  { w0 := 0xf4724d5f, w1 := 0x825f7a0d, w2 := 0xb2a25cb1, w3 := 0xe31d4be4
    w4 := 0xc486efc2, w5 := 0x1a5cc926, w6 := 0x9587b6f0, w7 := 0x30305622 }


-- 5. Binary wire round-trip & negative rejection tests (`readSystem`, `readClaims`, `readBatchProof`)
private def mkPinTestSysBytes (pinning : Nat) : ByteList :=
  let params : SysParams :=
    { logBlowup := 1, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1
      numQueries := 1, commitPowBits := 0, queryPowBits := 0, pinning := pinning }
  let nodes : SysNodeList :=
    .cons (.var 1 0 0) (.cons (.const (glPrime - 7)) (.cons (.sub 0 1) .nil))
  let circ : SysCircuit :=
    { nodes := nodes, nodeCount := 3, zeros := .cons 2 .nil, maxDegree := 1
      lookups := .nil, lookupGroupSize := 1, mainWidth := 1, prepWidth := 0
      prepHeight := 0, stage2Width := 3 }
  let vk := vkDigestOfMaterial 1 (vkCircuitOnto circ circ.nodeCount 0 .nil).bytes
  encodeSystem vk params (.cons circ .nil) .noCommit (.cons .noIdx .nil)

private def sampleSysBytes : ByteList := mkPinTestSysBytes 1


-- A recursive key requires flag 1. The transcript has 12 seed limbs, 7 shape
-- header limbs and 7 shape limbs for the one circuit.

-- Pinned values trail the shard proofs exactly when the key is pinned
private def samplePinnedBatch : BatchProof :=
  { headers := .nil, messages := .nil, proofs := .nil
    pinned := .cons (.cons (.cons { c0 := 5, c1 := 6, c2 := glPrime - 1 } .nil) .nil) .nil }


-- Structural preprocessed invariants (`prepWidth == 0 <=> prepHeight == 0`, power-of-two `prepHeight`,
-- and `NoCommit => NoIdx`)
private def mkPrepTestSysBytes (pw ph : Nat) (oc : OptCommit) (oi : OptIdx) : ByteList :=
  let params : SysParams :=
    { logBlowup := 1, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1
      numQueries := 1, commitPowBits := 0, queryPowBits := 0, pinning := 1 }
  let nodes : SysNodeList :=
    .cons (.var 1 0 0) (.cons (.const (glPrime - 7)) (.cons (.sub 0 1) .nil))
  let circ : SysCircuit :=
    { nodes := nodes, nodeCount := 3, zeros := .cons 2 .nil, maxDegree := 1
      lookups := .nil, lookupGroupSize := 1, mainWidth := 1, prepWidth := pw
      prepHeight := ph, stage2Width := 3 }
  let vk := vkDigestOfMaterial 1 (vkCircuitOnto circ circ.nodeCount 0 .nil).bytes
  encodeSystem vk params (.cons circ .nil) oc (.cons oi .nil)

private def samplePrepCap : DigestBytesList :=
  .cons { d0 := u64BytesOfU32 1, d1 := u64BytesOfU32 2, d2 := u64BytesOfU32 3, d3 := u64BytesOfU32 4 } .nil

-- The trailer (`trailerOk`): a commitment with no circuit that has a fixed trace, and a fixed trace
-- without a preprocessed index

private def sampleClaimsBytes : ByteList :=
  encodeClaims (.cons (.cons (u64BytesOfNat 42) (.cons (u64BytesOfNat (glPrime - 1)) .nil)) .nil)


-- 6. Finding 21 P0 circuit-graph soundness & F35 strict plain-bounds negative `#guard` controls
private def encodeSysCircuitPrefix0Onto (c : SysCircuit) (tail : ByteList) : ByteList :=
  let nc := sysNodeListLen c.nodes
  let zc := natListLen c.zeros
  let lc := sysLookupListLen c.lookups
  encodeU16LEOnto c.mainWidth
    (encodeU16LEOnto c.prepWidth
      (encodeU32LEOnto c.prepHeight
        (encodeU16LEOnto c.maxDegree
          (.cons (c.lookupGroupSize % 256)
            (encodeU16LEOnto nc
              (encodeU16LEOnto 0
                (encodeSysNodesOnto c.nodes
                  (encodeU16LEOnto zc
                    (encodeNodeIdsOnto c.zeros
                      (encodeU16LEOnto lc
                        (encodeSysLookupsOnto c.lookups tail)))))))))))

private def mkGraphTestSysBytes (lb mw md : Nat) (nodes : SysNodeList) (nc : Nat)
    (zeros : NatList) : ByteList :=
  let params : SysParams :=
    { logBlowup := lb, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1
      numQueries := 128, commitPowBits := 0, queryPowBits := 20, pinning := 1 }
  let circ : SysCircuit :=
    { nodes := nodes, nodeCount := nc, zeros := zeros, maxDegree := md
      lookups := .nil, lookupGroupSize := 1, mainWidth := mw, prepWidth := 0
      prepHeight := 0, stage2Width := 3 }
  let vk := vkDigestOfMaterial 1 (vkCircuitOnto circ 0 0 .nil).bytes
  encodeU16LEOnto 7
    (encodeU16LEOnto 3
      (encodeU16LEOnto 1
        (digestBytesOnto vk
          (encodeU16LEOnto params.logBlowup
            (encodeU16LEOnto params.capHeight
              (encodeU16LEOnto params.logFinalPolyLen
                (encodeU16LEOnto params.maxLogArity
                  (encodeU16LEOnto params.numQueries
                    (encodeU16LEOnto params.commitPowBits
                      (encodeU16LEOnto params.queryPowBits
                        (encodeU16LEOnto params.pinning
                          (encodeU16LEOnto 1
                            (encodeSysCircuitPrefix0Onto circ
                              (encodeOptCommitOnto .noCommit
                                (encodeOptIdxsOnto (.cons .noIdx .nil) .nil)))))))))))))))

-- Positive control: valid deg-2 circuit at `lb = 2` passes BOTH `readSystem` and `readSystemStrict`
private def validDeg2Key : ByteList :=
  mkGraphTestSysBytes 2 1 2
    (.cons (.var 1 0 0) (.cons (.mul 0 0) .nil)) 2 (.cons 1 .nil)

-- P0 Forgery 1: `maxDegree = 10` at `lb = 2` (`qd = 16 > 4 = 2^2`, LDE coset aliasing) REJECTED!
private def forgedDeg10Nodes : SysNodeList :=
  .cons (.var 1 0 0)
    (.cons (.mul 0 0)      -- deg 2
      (.cons (.mul 1 1)    -- deg 4
        (.cons (.mul 2 2)  -- deg 8
          (.cons (.mul 3 1) .nil)))) -- deg 10
private def forgedDeg10Lb2Key : ByteList :=
  mkGraphTestSysBytes 2 1 10 forgedDeg10Nodes 5 (.cons 4 .nil)

-- P0 Forgery 2: under-declared `maxDegree = 2` on a deg-5 constraint REJECTED!
private def forgedDeg5As2Nodes : SysNodeList :=
  .cons (.var 1 0 0)
    (.cons (.mul 0 0)      -- deg 2
      (.cons (.mul 1 1)    -- deg 4
        (.cons (.mul 2 0) .nil))) -- deg 5
private def forgedDeg5As2Key : ByteList :=
  mkGraphTestSysBytes 2 1 2 forgedDeg5As2Nodes 4 (.cons 3 .nil)

-- P0 Forgery 3: `IsTransition^2` exceeds `quotientFits` (`tdeg = 2 >= cap = 2` at `md = 1`) REJECTED!
private def forgedIsTransSqKey : ByteList :=
  mkGraphTestSysBytes 2 1 1
    (.cons .isTransition (.cons (.mul 0 0) (.cons (.var 1 0 0) (.cons (.mul 1 2) .nil))))
    4 (.cons 3 .nil)

-- P0 Forgery 4: `Stage2` var in `zeros` REJECTED!
private def forgedStage2ZeroKey : ByteList :=
  mkGraphTestSysBytes 2 1 1
    (.cons (.var 2 0 0) .nil) 1 (.cons 0 .nil)

-- P0 Forgery 5: `mainWidth = 0` REJECTED!
private def forgedMainWidth0Key : ByteList :=
  mkGraphTestSysBytes 2 0 1
    (.cons (.const 0) .nil) 1 (.cons 0 .nil)

-- F35 Strict Controls (`readSystemStrict` / `circuitsPlainBoundsOk`):
-- (a) `Public(6)` inside `zeros` REJECTED!
private def forgedPublicZeroKey : ByteList :=
  mkGraphTestSysBytes 2 1 1
    (.cons (.var 1 0 0) (.cons (.pub 6) (.cons (.sub 0 1) .nil))) 3 (.cons 2 .nil)

-- (b) Unused `Public(0)` placed BEFORE a plain zero root (`z = 1 >= plainPrefixLen = 0`) REJECTED!
private def forgedUnusedPublicBeforeZeroKey : ByteList :=
  mkGraphTestSysBytes 2 1 1
    (.cons (.pub 0) (.cons (.var 1 0 0) .nil)) 2 (.cons 1 .nil)

-- (c) OOB `Public(12)` REJECTED!
private def forgedOobPublicKey : ByteList :=
  mkGraphTestSysBytes 2 1 1
    (.cons (.var 1 0 0) (.cons (.pub 12) .nil)) 2 (.cons 0 .nil)

-- (d) OOB `Var(1, 0, 1)` when `mainWidth = 1` REJECTED!
private def forgedOobVarKey : ByteList :=
  mkGraphTestSysBytes 2 1 1
    (.cons (.var 1 0 1) .nil) 1 (.cons 0 .nil)

def suite : LSpec.Spec := LSpec.describe "StarkWire" do
  LSpec.itCheck "guard_001: 1. Exact Goldilocks $p_{'mathrm{GL}} = 2^{64} - 2^{32} + 1$ constants & " (fun () =>
    glPrime == 18446744069414584321
  )
  LSpec.itCheck "guard_002: 1. Exact Goldilocks $p_{'mathrm{GL}} = 2^{64} - 2^{32} + 1$ constants & " (fun () =>
    glInv2 == 9223372034707292161
  )
  LSpec.itCheck "guard_003: 1. Exact Goldilocks $p_{'mathrm{GL}} = 2^{64} - 2^{32} + 1$ constants & " (fun () =>
    glMul 2 glInv2 == 1
  )
  LSpec.itCheck "guard_004: 1. Exact Goldilocks $p_{'mathrm{GL}} = 2^{64} - 2^{32} + 1$ constants & " (fun () =>
    glGen32 == 1753635133440165772
  )
  LSpec.itCheck "guard_005: 1. Exact Goldilocks $p_{'mathrm{GL}} = 2^{64} - 2^{32} + 1$ constants & " (fun () =>
    glExpPow2 glGen32 32 == 1
  )
  LSpec.itCheck "guard_006: 1. Exact Goldilocks $p_{'mathrm{GL}} = 2^{64} - 2^{32} + 1$ constants & " (fun () =>
    glExpPow2 glGen32 31 == glPrime - 1
  )
  LSpec.itCheck "guard_007: 1. Exact Goldilocks $p_{'mathrm{GL}} = 2^{64} - 2^{32} + 1$ constants & " (fun () =>
    glMul (glTwoAdicGen 2) glW2Inv == 1
  )
  LSpec.itCheck "guard_008: 1. Exact Goldilocks $p_{'mathrm{GL}} = 2^{64} - 2^{32} + 1$ constants & " (fun () =>
    glMul (glTwoAdicGen 3) glW3Inv == 1
  )
  LSpec.itCheck "guard_009: 1. Exact Goldilocks $p_{'mathrm{GL}} = 2^{64} - 2^{32} + 1$ constants & " (fun () =>
    glAdd (glPrime - 5) 12 == 7
  )
  LSpec.itCheck "guard_010: 1. Exact Goldilocks $p_{'mathrm{GL}} = 2^{64} - 2^{32} + 1$ constants & " (fun () =>
    glSub 3 10 == glPrime - 7
  )
  LSpec.itCheck "guard_011: 1. Exact Goldilocks $p_{'mathrm{GL}} = 2^{64} - 2^{32} + 1$ constants & " (fun () =>
    glMul (glPrime - 1) (glPrime - 1) == 1
  )
  LSpec.itCheck "guard_012: 1. Exact Goldilocks $p_{'mathrm{GL}} = 2^{64} - 2^{32} + 1$ constants & " (fun () =>
    glMul 1234567890123456789 (glInv 1234567890123456789) == 1
  )
  LSpec.itCheck "guard_013: 2. Canonical byte checks (< p_GL vs == p_GL vs == 2^64 - 1)" (fun () =>
    glLtPBytes (u64BytesOfNat (glPrime - 1)) == 1
  )
  LSpec.itCheck "guard_014: 2. Canonical byte checks (< p_GL vs == p_GL vs == 2^64 - 1)" (fun () =>
    glLtPBytes (u64BytesOfNat glPrime) == 0
  )
  LSpec.itCheck "guard_015: 2. Canonical byte checks (< p_GL vs == p_GL vs == 2^64 - 1)" (fun () =>
    glLtPBytes { b0 := 255, b1 := 255, b2 := 255, b3 := 255, b4 := 255, b5 := 255, b6 := 255, b7 := 255 } == 0
  )
  LSpec.itCheck "guard_016: 2. Canonical byte checks (< p_GL vs == p_GL vs == 2^64 - 1)" (fun () =>
    glValBytes (u64BytesOfNat (glPrime - 1)) == glPrime - 1
  )
  LSpec.itCheck "guard_017: 2. Canonical byte checks (< p_GL vs == p_GL vs == 2^64 - 1)" (fun () =>
    glValBytes (u64BytesOfNat 12345678901234567890) == 12345678901234567890
  )
  LSpec.itCheck "guard_018: 3. Cubic extension `ExtGl` & `checked def extInv` over real Goldilocks $" (fun () =>
    extMul testExtA (extInv testExtA) == extOne
  )
  LSpec.itCheck "guard_019: 3. Cubic extension `ExtGl` & `checked def extInv` over real Goldilocks $" (fun () =>
    extInv.check testExtA (extInv testExtA) == true
  )
  LSpec.itCheck "guard_020: 3. Cubic extension `ExtGl` & `checked def extInv` over real Goldilocks $" (fun () =>
    extInv.check extZero (extInv extZero) == true
  )
  LSpec.itCheck "guard_021: 3. Cubic extension `ExtGl` & `checked def extInv` over real Goldilocks $" (fun () =>
    extInv.check testExtA testExtB == false
  )
  LSpec.itCheck "guard_022: 3. Cubic extension `ExtGl` & `checked def extInv` over real Goldilocks $" (fun () =>
    extMul testExtA testExtB == extMul testExtB testExtA
  )
  LSpec.itCheck "guard_023: and all three Protocol `v6` `derive_key_context` CVs from first principl" (fun () =>
    blake3Compress blake3IV v6LeafCtxBlock 0 0 26 43 == v6MerkleLeafCv
  )
  LSpec.itCheck "guard_024: and all three Protocol `v6` `derive_key_context` CVs from first principl" (fun () =>
    blake3Compress blake3IV v6CompressCtxBlock 0 0 30 43 == v6MerkleCompressCv
  )
  LSpec.itCheck "guard_025: and all three Protocol `v6` `derive_key_context` CVs from first principl" (fun () =>
    blake3Compress blake3IV v6TranscriptCtxBlock 0 0 31 43 == v6TranscriptBatchCv
  )
  LSpec.itCheck "guard_026: Official 84-byte `CompressWrap::Statement::preimage` for `(BLAKE3(''), B" (fun () =>
    blake3HashBytes .nil == officialEmptyDigest
  )
  LSpec.itCheck "guard_027: Official 84-byte `CompressWrap::Statement::preimage` for `(BLAKE3(''), B" (fun () =>
    blake3HashBytes (.cons 97 (.cons 98 (.cons 99 .nil))) == officialAbcDigest
  )
  LSpec.itCheck "guard_028: Official 84-byte `CompressWrap::Statement::preimage` for `(BLAKE3(''), B" (fun () =>
    byteListLen (statementPreimage officialEmptyDigest officialEmptyDigest) == 84
  )
  LSpec.itCheck "guard_029: Official 84-byte `CompressWrap::Statement::preimage` for `(BLAKE3(''), B" (fun () =>
    computeStatementDigest .nil .nil == officialEmptyStmtWords
  )
  LSpec.itCheck "guard_030: Multi-chunk BLAKE3 (1025 bytes = 2 chunks, 2049 bytes = 3 chunks)" (fun () =>
    blake3HashBytes (seqBytesMod251 1025) == official1025Digest
  )
  LSpec.itCheck "guard_031: Multi-chunk BLAKE3 (1025 bytes = 2 chunks, 2049 bytes = 3 chunks)" (fun () =>
    blake3HashBytes (seqBytesMod251 2049) == official2049Digest
  )
  LSpec.itCheck "guard_032: 5. Binary wire round-trip & negative rejection tests (`readSystem`, `rea" (fun () =>
    (readSystem sampleSysBytes).ok == 1
  )
  LSpec.itCheck "guard_033: 5. Binary wire round-trip & negative rejection tests (`readSystem`, `rea" (fun () =>
    (readSystem (.cons 5 (match sampleSysBytes with | .nil => .nil | .cons _ t => t))).ok == 0  -- bad proto_ver
  )
  LSpec.itCheck "guard_034: 5. Binary wire round-trip & negative rejection tests (`readSystem`, `rea" (fun () =>
    (readSystem (.cons 6 (match sampleSysBytes with | .nil => .nil | .cons _ t => t))).ok == 0  -- v6 key layout
  )
  LSpec.itCheck "guard_035: 5. Binary wire round-trip & negative rejection tests (`readSystem`, `rea" (fun () =>
    (readSystem (byteListAppend sampleSysBytes (.cons 0 .nil))).ok == 0                          -- trailing byte
  )
  LSpec.itCheck "guard_036: header limbs and 7 shape limbs for the one circuit." (fun () =>
    (readSystem (mkPinTestSysBytes 0)).ok == 0
  )
  LSpec.itCheck "guard_037: header limbs and 7 shape limbs for the one circuit." (fun () =>
    (readSystem sampleSysBytes).val.params.pinning == 1
  )
  LSpec.itCheck "guard_038: header limbs and 7 shape limbs for the one circuit." (fun () =>
    (readSystem (mkPinTestSysBytes 2)).ok == 0
  )
  LSpec.itCheck "guard_039: header limbs and 7 shape limbs for the one circuit." (fun () =>
    u64ListLen (readSystem sampleSysBytes).val.transcriptLimbs == 26
  )
  LSpec.itCheck "guard_040: header limbs and 7 shape limbs for the one circuit." (fun () =>
    (readSysParams (encodeU16LEOnto 1 (encodeU16LEOnto 0 (encodeU16LEOnto 0 (encodeU16LEOnto 1
      (encodeU16LEOnto 1 (encodeU16LEOnto 0 (encodeU16LEOnto 0 (encodeU16LEOnto 1 .nil))))))))).limbs ==
      .cons (u64BytesOfU32 1) (.cons u64Zero (.cons u64Zero (.cons (u64BytesOfU32 1) (.cons (u64BytesOfU32 1)
        (.cons u64Zero (.cons u64Zero (.cons (u64BytesOfU32 1) .nil)))))))
  )
  LSpec.itCheck "guard_041: Pinned values trail the shard proofs exactly when the key is pinned" (fun () =>
    (readBatchProof 1 (encodeBatchProof 1 samplePinnedBatch)).ok == 1
  )
  LSpec.itCheck "guard_042: Pinned values trail the shard proofs exactly when the key is pinned" (fun () =>
    (readBatchProof 1 (encodeBatchProof 1 samplePinnedBatch)).val == samplePinnedBatch
  )
  LSpec.itCheck "guard_043: Pinned values trail the shard proofs exactly when the key is pinned" (fun () =>
    (readBatchProof 0 (encodeBatchProof 1 samplePinnedBatch)).ok == 0  -- trailing pinned values
  )
  LSpec.itCheck "guard_044: Pinned values trail the shard proofs exactly when the key is pinned" (fun () =>
    (readBatchProof 1 (encodeBatchProof 0 samplePinnedBatch)).ok == 0  -- missing pinned values
  )
  LSpec.itCheck "guard_045: Pinned values trail the shard proofs exactly when the key is pinned" (fun () =>
    (readBatchProof 0 (encodeBatchProof 0 { samplePinnedBatch with pinned := .nil })).ok == 1
  )
  LSpec.itCheck "guard_046: and `NoCommit => NoIdx`)" (fun () =>
    (readSystem (mkPrepTestSysBytes 1 0 .noCommit .noIdx)).ok == 0                     -- prepWidth > 0, prepHeight = 0
  )
  LSpec.itCheck "guard_047: and `NoCommit => NoIdx`)" (fun () =>
    (readSystem (mkPrepTestSysBytes 0 4 .noCommit .noIdx)).ok == 0                     -- prepWidth = 0, prepHeight > 0
  )
  LSpec.itCheck "guard_048: and `NoCommit => NoIdx`)" (fun () =>
    (readSystem (mkPrepTestSysBytes 1 3 (.someCommit samplePrepCap) (.someIdx 0))).ok == 0 -- non-pow2 prepHeight
  )
  LSpec.itCheck "guard_049: and `NoCommit => NoIdx`)" (fun () =>
    (readSystem (mkPrepTestSysBytes 1 4 .noCommit (.someIdx 0))).ok == 0               -- SomeIdx without commit
  )
  LSpec.itCheck "guard_050: and `NoCommit => NoIdx`)" (fun () =>
    (readSystem (mkPrepTestSysBytes 1 4 (.someCommit samplePrepCap) (.someIdx 0))).ok == 1 -- valid preprocessed key
  )
  LSpec.itCheck "guard_051: without a preprocessed index" (fun () =>
    (readSystem (mkPrepTestSysBytes 0 0 (.someCommit samplePrepCap) .noIdx)).ok == 0
  )
  LSpec.itCheck "guard_052: without a preprocessed index" (fun () =>
    (readSystem (mkPrepTestSysBytes 1 4 (.someCommit samplePrepCap) .noIdx)).ok == 0
  )
  LSpec.itCheck "guard_053: without a preprocessed index" (fun () =>
    (readClaims sampleClaimsBytes).ok == 1
  )
  LSpec.itCheck "guard_054: without a preprocessed index" (fun () =>
    (readClaims (byteListAppend sampleClaimsBytes (.cons 1 .nil))).ok == 0 -- trailing byte
  )
  LSpec.itCheck "guard_055: without a preprocessed index" (fun () =>
    (readClaims (encodeClaims (.cons (.cons (u64BytesOfNat glPrime) .nil) .nil))).ok == 0 -- non-canonical >= p_GL
  )
  LSpec.itCheck "guard_056: Positive control: valid deg-2 circuit at `lb = 2` passes BOTH `readSyste" (fun () =>
    (readSystem validDeg2Key).ok == 1
  )
  LSpec.itCheck "guard_057: Positive control: valid deg-2 circuit at `lb = 2` passes BOTH `readSyste" (fun () =>
    (readSystemStrict validDeg2Key).ok == 1
  )
  LSpec.itCheck "guard_058: P0 Forgery 1: `maxDegree = 10` at `lb = 2` (`qd = 16 > 4 = 2^2`, LDE cos" (fun () =>
    (readSystem forgedDeg10Lb2Key).ok == 0
  )
  LSpec.itCheck "guard_059: P0 Forgery 2: under-declared `maxDegree = 2` on a deg-5 constraint REJEC" (fun () =>
    (readSystem forgedDeg5As2Key).ok == 0
  )
  LSpec.itCheck "guard_060: P0 Forgery 3: `IsTransition^2` exceeds `quotientFits` (`tdeg = 2 >= cap " (fun () =>
    (readSystem forgedIsTransSqKey).ok == 0
  )
  LSpec.itCheck "guard_061: P0 Forgery 4: `Stage2` var in `zeros` REJECTED!" (fun () =>
    (readSystem forgedStage2ZeroKey).ok == 0
  )
  LSpec.itCheck "guard_062: P0 Forgery 5: `mainWidth = 0` REJECTED!" (fun () =>
    (readSystem forgedMainWidth0Key).ok == 0
  )
  LSpec.itCheck "guard_063: (a) `Public(6)` inside `zeros` REJECTED!" (fun () =>
    (readSystemStrict forgedPublicZeroKey).ok == 0
  )
  LSpec.itCheck "guard_064: (b) Unused `Public(0)` placed BEFORE a plain zero root (`z = 1 >= plainP" (fun () =>
    (readSystemStrict forgedUnusedPublicBeforeZeroKey).ok == 0
  )
  LSpec.itCheck "guard_065: (c) OOB `Public(12)` REJECTED!" (fun () =>
    (readSystemStrict forgedOobPublicKey).ok == 0
  )
  LSpec.itCheck "guard_066: (d) OOB `Var(1, 0, 1)` when `mainWidth = 1` REJECTED!" (fun () =>
    (readSystemStrict forgedOobVarKey).ok == 0
  )

end StarkWireSection

namespace AggregatePureSection
open StarkWire
open CompressWrapPure
open AggregatePure

/-! ## Section 6: Self-Contained Pure `#guard` Regression Suite -/

private def mkTestAddr (b0 : Nat) : DigestBytes :=
  { d0 := { b0 := b0 % 256, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
    d1 := u64Zero, d2 := u64Zero, d3 := u64Zero }

private def testAddrA : DigestBytes := mkTestAddr 1
private def testAddrB : DigestBytes := mkTestAddr 2
private def testAddrC : DigestBytes := mkTestAddr 3
private def testAddrD : DigestBytes := mkTestAddr 4

-- 1. Big-endian 32-byte address ordering & strict sorting

-- 2. Canonical Merkle assumption tree (`0xE2`) verification & tamper rejection
private def testTreeABBytes : ByteList :=
  .cons 226 (.cons 2 (.cons 0 (digestBytesOnto testAddrA (.cons 0 (digestBytesOnto testAddrB .nil)))))
private def testTreeABRoot : DigestBytes :=
  aggrNodeHash (aggrLeafHash testAddrA) (aggrLeafHash testAddrB)


-- 3. Set union, disjoint union, difference & structural Merkle-path discharge
private def listAB : DigestBytesList := .cons testAddrA (.cons testAddrB .nil)
private def listBC : DigestBytesList := .cons testAddrB (.cons testAddrC .nil)
private def listCD : DigestBytesList := .cons testAddrC (.cons testAddrD .nil)
private def listABC : DigestBytesList := .cons testAddrA (.cons testAddrB (.cons testAddrC .nil))
private def listABCD : DigestBytesList :=
  .cons testAddrA (.cons testAddrB (.cons testAddrC (.cons testAddrD .nil)))

-- F52 unidirectional DAG discharge: right-only A discharged by leftSubjects, left-only C preserved!

-- F52 structural discharge: ONLY right-only (source = 2) discharged by leftRoot = leaf(A)!
private def rootA : DigestBytes := aggrLeafHash testAddrA
private def rootC : DigestBytes := aggrLeafHash testAddrC
private def validPathRightToLeft : ByteList :=
  .cons 1 (.cons 1 (.cons 1 (digestBytesOnto rootC .nil)))
private def invalidPathLeftToRight : ByteList :=
  .cons 1 (.cons 1 (.cons 0 (digestBytesOnto rootA .nil)))
-- Left-only (source = 0) and shared (source = 1) assumptions can NEVER be discharged!

-- 4. Allowed-blob binding (exact 80 bytes) & tamper rejection
private def testAllowedBytes : ByteList :=
  digestBytesOnto testAddrA
    (u64BytesOnto (u64BytesOfU32 7)
      (digestBytesOnto testAddrB
        (u64BytesOnto (u64BytesOfU32 9) .nil)))
private def testAllowedDigest : Digest32Words := packDigest (blake3HashBytes testAllowedBytes)


-- 5. Shape 17 security envelope: exact inner proved preset accepted; off-preset & deceptive keys rejected

-- 6. Shape 18 Mode 2 (`10 → 14`, `11 → 15`) & Mode 3a (`10/12 → 12`, `11/13 → 13`) validator isolation
private def mkEvalDischargeClaimBytes (tag val : Nat) (extra : ByteList) : ByteList :=
  .cons tag (.cons 4 (.cons val
    (digestBytesOnto testAddrA
      (digestBytesOnto testAddrB
        (.cons 0 (digestBytesOnto testAddrC (.cons 0 extra)))))))

-- Mode 2 partial (10/16 → 16, 11/17 → 17) & full unlinked discharge (10/16 → 14, 11/17 → 15) ACCEPTED
-- Raw evalAssumed (10/11) and standard validators (3/4/5) REJECTED as Shape 18 outputs!
-- Mode 2 partial (16/17) can NEVER transition to linked 12/13, and linked (12/13) can NEVER go unlinked!
-- Mode 3a linked output (10 → 12, 12 → 12) ACCEPTED when linked root is present

-- 7. Shape 10/11/12 range statement canonical `< p_GL` enforcement
private def mkRangeStmtBytes (lo hi r0 : U64Bytes) : ByteList :=
  .cons 82 (digestBytesOnto testAddrA
    (u64BytesOnto lo (u64BytesOnto hi
      (u64BytesOnto r0 (u64BytesOnto u64Zero (u64BytesOnto u64Zero .nil))))))


-- 8. Tier-2 `checked def` division-free byte splitters (`aggrDivMod16`, `aggrDivMod4`)

def suite : LSpec.Spec := LSpec.describe "AggregatePure" do
  LSpec.itCheck "guard_001: 1. Big-endian 32-byte address ordering & strict sorting" (fun () =>
    aggrAddressOrder testAddrA testAddrB == 0
  )
  LSpec.itCheck "guard_002: 1. Big-endian 32-byte address ordering & strict sorting" (fun () =>
    aggrAddressOrder testAddrA testAddrA == 1
  )
  LSpec.itCheck "guard_003: 1. Big-endian 32-byte address ordering & strict sorting" (fun () =>
    aggrAddressOrder testAddrB testAddrA == 2
  )
  LSpec.itCheck "guard_004: 1. Big-endian 32-byte address ordering & strict sorting" (fun () =>
    aggrAssertStrictSorted (.cons testAddrA (.cons testAddrB (.cons testAddrC .nil))) == 1
  )
  LSpec.itCheck "guard_005: 1. Big-endian 32-byte address ordering & strict sorting" (fun () =>
    aggrAssertStrictSorted (.cons testAddrB (.cons testAddrA .nil)) == 0
  )
  LSpec.itCheck "guard_006: 1. Big-endian 32-byte address ordering & strict sorting" (fun () =>
    aggrAssertStrictSorted (.cons testAddrA (.cons testAddrA .nil)) == 0
  )
  LSpec.itCheck "guard_007: 2. Canonical Merkle assumption tree (`0xE2`) verification & tamper rejec" (fun () =>
    (aggrCheckCanonicalTree testTreeABRoot testTreeABBytes).ok == 1
  )
  LSpec.itCheck "guard_008: 2. Canonical Merkle assumption tree (`0xE2`) verification & tamper rejec" (fun () =>
    (aggrCheckCanonicalTree (aggrLeafHash testAddrA) testTreeABBytes).ok == 0
  )
  LSpec.itCheck "guard_009: 2. Canonical Merkle assumption tree (`0xE2`) verification & tamper rejec" (fun () =>
    (aggrCheckCanonicalTree testTreeABRoot (byteListAppend testTreeABBytes (.cons 0 .nil))).ok == 0
  )
  LSpec.itCheck "guard_010: 3. Set union, disjoint union, difference & structural Merkle-path discha" (fun () =>
    aggrAssertUnion listAB listBC listABC == 1
  )
  LSpec.itCheck "guard_011: 3. Set union, disjoint union, difference & structural Merkle-path discha" (fun () =>
    aggrAssertUnion listAB listBC listAB == 0
  )
  LSpec.itCheck "guard_012: 3. Set union, disjoint union, difference & structural Merkle-path discha" (fun () =>
    aggrAssertDisjointUnion listAB listCD listABCD == 1
  )
  LSpec.itCheck "guard_013: 3. Set union, disjoint union, difference & structural Merkle-path discha" (fun () =>
    aggrAssertDisjointUnion listAB listBC listABC == 0
  )
  LSpec.itCheck "guard_014: 3. Set union, disjoint union, difference & structural Merkle-path discha" (fun () =>
    aggrAssertDisjoint listAB listCD == 1
  )
  LSpec.itCheck "guard_015: 3. Set union, disjoint union, difference & structural Merkle-path discha" (fun () =>
    aggrAssertDisjoint listAB listBC == 0
  )
  LSpec.itCheck "guard_016: F52 unidirectional DAG discharge: right-only A discharged by leftSubject" (fun () =>
    aggrAssertDifference (.cons testAddrC .nil) (.cons testAddrA .nil) listABCD (.cons testAddrC .nil) == 1
  )
  LSpec.itCheck "guard_017: F52 unidirectional DAG discharge: right-only A discharged by leftSubject" (fun () =>
    aggrAssertDifference (.cons testAddrC .nil) (.cons testAddrA .nil) listABCD .nil == 0
  )
  LSpec.itCheck "guard_018: F52 unidirectional DAG discharge: right-only A discharged by leftSubject" (fun () =>
    aggrAssertDifference (.cons testAddrC .nil) (.cons testAddrD .nil) listAB (.cons testAddrC (.cons testAddrD .nil)) == 1
  )
  LSpec.itCheck "guard_019: F52 structural discharge: ONLY right-only (source = 2) discharged by lef" (fun () =>
    (aggrVerifyDischargeChoice testAddrA 2 rootA rootC validPathRightToLeft).ok == 1
  )
  LSpec.itCheck "guard_020: F52 structural discharge: ONLY right-only (source = 2) discharged by lef" (fun () =>
    (aggrVerifyDischargeChoice testAddrA 2 rootA rootC validPathRightToLeft).val == 1
  )
  LSpec.itCheck "guard_021: Left-only (source = 0) and shared (source = 1) assumptions can NEVER be " (fun () =>
    (aggrVerifyDischargeChoice testAddrC 0 rootA rootC invalidPathLeftToRight).ok == 0
  )
  LSpec.itCheck "guard_022: Left-only (source = 0) and shared (source = 1) assumptions can NEVER be " (fun () =>
    (aggrVerifyDischargeChoice testAddrC 1 rootA rootC validPathRightToLeft).ok == 0
  )
  LSpec.itCheck "guard_023: 4. Allowed-blob binding (exact 80 bytes) & tamper rejection" (fun () =>
    (parseAllowedBlob testAllowedDigest testAllowedBytes).ok == 1
  )
  LSpec.itCheck "guard_024: 4. Allowed-blob binding (exact 80 bytes) & tamper rejection" (fun () =>
    (parseAllowedBlob testAllowedDigest testAllowedBytes).val.verifyIdx == 7
  )
  LSpec.itCheck "guard_025: 4. Allowed-blob binding (exact 80 bytes) & tamper rejection" (fun () =>
    (parseAllowedBlob testAllowedDigest testAllowedBytes).val.aggrIdx == 9
  )
  LSpec.itCheck "guard_026: 4. Allowed-blob binding (exact 80 bytes) & tamper rejection" (fun () =>
    (parseAllowedBlob { testAllowedDigest with w0 := testAllowedDigest.w0 + 1 } testAllowedBytes).ok == 0
  )
  LSpec.itCheck "guard_027: 4. Allowed-blob binding (exact 80 bytes) & tamper rejection" (fun () =>
    (parseAllowedBlob testAllowedDigest (byteListAppend testAllowedBytes (.cons 0 .nil))).ok == 0
  )
  LSpec.itCheck "guard_028: 5. Shape 17 security envelope: exact inner proved preset accepted; off-p" (fun () =>
    aggrAssertSecurityEnvelope
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1
        numQueries := 128, commitPowBits := 0, queryPowBits := 20, pinning := 1 } == 1
  )
  LSpec.itCheck "guard_029: 5. Shape 17 security envelope: exact inner proved preset accepted; off-p" (fun () =>
    aggrAssertSecurityEnvelope
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1
        numQueries := 160, commitPowBits := 16, queryPowBits := 20, pinning := 0 } == 1
  )
  LSpec.itCheck "guard_030: 5. Shape 17 security envelope: exact inner proved preset accepted; off-p" (fun () =>
    aggrAssertSecurityEnvelope
      { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1
        numQueries := 78, commitPowBits := 16, queryPowBits := 16, pinning := 1 } == 0  -- off-preset lb=3 rejected!
  )
  LSpec.itCheck "guard_031: 5. Shape 17 security envelope: exact inner proved preset accepted; off-p" (fun () =>
    aggrAssertSecurityEnvelope
      { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1
        numQueries := 78, commitPowBits := 16, queryPowBits := 16, pinning := 0 } == 0  -- off-preset lb=3 rejected!
  )
  LSpec.itCheck "guard_032: 5. Shape 17 security envelope: exact inner proved preset accepted; off-p" (fun () =>
    aggrAssertSecurityEnvelope
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1
        numQueries := 127, commitPowBits := 0, queryPowBits := 20, pinning := 1 } == 0  -- q < 128 rejected!
  )
  LSpec.itCheck "guard_033: 5. Shape 17 security envelope: exact inner proved preset accepted; off-p" (fun () =>
    aggrAssertSecurityEnvelope
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1
        numQueries := 128, commitPowBits := 0, queryPowBits := 19, pinning := 1 } == 0  -- qpow ≠ 20 rejected!
  )
  LSpec.itCheck "guard_034: 5. Shape 17 security envelope: exact inner proved preset accepted; off-p" (fun () =>
    aggrAssertSecurityEnvelope
      { logBlowup := 4, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1
        numQueries := 55, commitPowBits := 0, queryPowBits := 0, pinning := 1 } == 0  -- 220 conj, 50.2 UD rejected!
  )
  LSpec.itCheck "guard_035: 5. Shape 17 security envelope: exact inner proved preset accepted; off-p" (fun () =>
    aggrAssertSecurityEnvelope
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 2
        numQueries := 128, commitPowBits := 0, queryPowBits := 20, pinning := 1 } == 0  -- maxLogArity ≠ 1 rejected!
  )
  LSpec.itCheck "guard_036: Mode 2 partial (10/16 → 16, 11/17 → 17) & full unlinked discharge (10/16" (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 16 (digestBytesOnto testAddrD .nil)) 229 10).ok == 1
  )
  LSpec.itCheck "guard_037: Mode 2 partial (10/16 → 16, 11/17 → 17) & full unlinked discharge (10/16" (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 16 (digestBytesOnto testAddrD .nil)) 229 16).ok == 1
  )
  LSpec.itCheck "guard_038: Mode 2 partial (10/16 → 16, 11/17 → 17) & full unlinked discharge (10/16" (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 17 (digestBytesOnto testAddrD .nil)) 229 11).ok == 1
  )
  LSpec.itCheck "guard_039: Mode 2 partial (10/16 → 16, 11/17 → 17) & full unlinked discharge (10/16" (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 14 .nil) 229 10).ok == 1
  )
  LSpec.itCheck "guard_040: Mode 2 partial (10/16 → 16, 11/17 → 17) & full unlinked discharge (10/16" (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 14 .nil) 229 16).ok == 1
  )
  LSpec.itCheck "guard_041: Mode 2 partial (10/16 → 16, 11/17 → 17) & full unlinked discharge (10/16" (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 15 .nil) 229 11).ok == 1
  )
  LSpec.itCheck "guard_042: Mode 2 partial (10/16 → 16, 11/17 → 17) & full unlinked discharge (10/16" (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 15 .nil) 229 17).ok == 1
  )
  LSpec.itCheck "guard_043: Raw evalAssumed (10/11) and standard validators (3/4/5) REJECTED as Shap" (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 10 (digestBytesOnto testAddrD .nil)) 229 10).ok == 0
  )
  LSpec.itCheck "guard_044: Raw evalAssumed (10/11) and standard validators (3/4/5) REJECTED as Shap" (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 3 .nil) 229 10).ok == 0
  )
  LSpec.itCheck "guard_045: Raw evalAssumed (10/11) and standard validators (3/4/5) REJECTED as Shap" (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 4 .nil) 229 11).ok == 0
  )
  LSpec.itCheck "guard_046: Raw evalAssumed (10/11) and standard validators (3/4/5) REJECTED as Shap" (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 5 .nil) 229 10).ok == 0
  )
  LSpec.itCheck "guard_047: Mode 2 partial (16/17) can NEVER transition to linked 12/13, and linked " (fun () =>
    (aggrParseEvalDischargeOut
      (mkEvalDischargeClaimBytes 229 12 (.cons 0 (digestBytesOnto testAddrD .nil))) 229 16).ok == 0
  )
  LSpec.itCheck "guard_048: Mode 2 partial (16/17) can NEVER transition to linked 12/13, and linked " (fun () =>
    (aggrParseEvalDischargeOut
      (mkEvalDischargeClaimBytes 229 13 (.cons 0 (digestBytesOnto testAddrD .nil))) 229 17).ok == 0
  )
  LSpec.itCheck "guard_049: Mode 2 partial (16/17) can NEVER transition to linked 12/13, and linked " (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 14 .nil) 229 12).ok == 0
  )
  LSpec.itCheck "guard_050: Mode 2 partial (16/17) can NEVER transition to linked 12/13, and linked " (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 15 .nil) 229 13).ok == 0
  )
  LSpec.itCheck "guard_051: Mode 2 partial (16/17) can NEVER transition to linked 12/13, and linked " (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 16 (digestBytesOnto testAddrD .nil)) 229 12).ok == 0
  )
  LSpec.itCheck "guard_052: Mode 2 partial (16/17) can NEVER transition to linked 12/13, and linked " (fun () =>
    (aggrParseEvalDischargeOut (mkEvalDischargeClaimBytes 229 3 .nil) 229 12).ok == 0
  )
  LSpec.itCheck "guard_053: Mode 3a linked output (10 → 12, 12 → 12) ACCEPTED when linked root is pr" (fun () =>
    (aggrParseEvalDischargeOut
      (mkEvalDischargeClaimBytes 229 12 (.cons 0 (digestBytesOnto testAddrD .nil))) 229 10).ok == 1
  )
  LSpec.itCheck "guard_054: Mode 3a linked output (10 → 12, 12 → 12) ACCEPTED when linked root is pr" (fun () =>
    (aggrParseEvalDischargeOut
      (mkEvalDischargeClaimBytes 229 12 (.cons 0 (digestBytesOnto testAddrD .nil))) 229 12).ok == 1
  )
  LSpec.itCheck "guard_055: 7. Shape 10/11/12 range statement canonical `< p_GL` enforcement" (fun () =>
    (aggrParseRange (mkRangeStmtBytes (u64BytesOfU32 0) (u64BytesOfU32 4) (u64BytesOfU32 7))).ok == 1
  )
  LSpec.itCheck "guard_056: 7. Shape 10/11/12 range statement canonical `< p_GL` enforcement" (fun () =>
    (aggrParseRange (mkRangeStmtBytes (u64BytesOfNat glPrime) (u64BytesOfU32 4) u64Zero)).ok == 0
  )
  LSpec.itCheck "guard_057: 8. Tier-2 `checked def` division-free byte splitters (`aggrDivMod16`, `a" (fun () =>
    aggrDivMod16.check 0xA7 (aggrDivMod16 0xA7) == true
  )
  LSpec.itCheck "guard_058: 8. Tier-2 `checked def` division-free byte splitters (`aggrDivMod16`, `a" (fun () =>
    aggrDivMod16.check 0xA7 { q := 10, r := 7 } == true
  )
  LSpec.itCheck "guard_059: 8. Tier-2 `checked def` division-free byte splitters (`aggrDivMod16`, `a" (fun () =>
    aggrDivMod16.check 0xA7 { q := 9, r := 23 } == false
  )
  LSpec.itCheck "guard_060: 8. Tier-2 `checked def` division-free byte splitters (`aggrDivMod16`, `a" (fun () =>
    aggrDivMod4.check 0x09 (aggrDivMod4 0x09) == true
  )
  LSpec.itCheck "guard_061: 8. Tier-2 `checked def` division-free byte splitters (`aggrDivMod16`, `a" (fun () =>
    aggrDivMod4.check 0x09 { q := 2, r := 1 } == true
  )
  LSpec.itCheck "guard_062: 8. Tier-2 `checked def` division-free byte splitters (`aggrDivMod16`, `a" (fun () =>
    aggrDivMod4.check 0x09 { q := 1, r := 5 } == false
  )

end AggregatePureSection

def suite : LSpec.Spec := LSpec.describe "StarkAndAggr" do
  StarkWireSection.suite
  AggregatePureSection.suite

end IxCCAiurTests.StarkAndAggrTests
