import LSpec
import IxCCAiur.Compression.CompressWrapPure

/-! # Compiled LSpec Suite for `IxCCAiur.Compression.CompressWrapPure`

Migrated verbatim from inline `#guard` assertions and the mini-prover fixture builder
in `CompressWrapPure.lean`. -/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCCAiurTests.CompressWrapPureTests

open StarkWire
open CompressWrapPure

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

-- 1a. Stage-1 pinning: a changed value at `z₀`, a missing row of values, or a cleared pinning flag
--     in the key all reject
private def fxPinnedWith (pinned : OpenedRound) : RealFixture :=
  let proofBytes := encodeBatchProof 1 { fxBinary.batch with pinned := pinned }
  { fxBinary with proofBytes := proofBytes }


-- 1b'. Row budgets: `shardRoundBudget = floor(3 p^3 / 2^130)`, exact `L ∈ {5, 8, 10}` preset budgets

-- 1b. Production `verifyRootBytes` (enforceFloor = 1) REJECTS below-floor synthetic fixtures!

-- 1c. `checkSecurityFloor` exact CertiFRI proved-preset positive & negative controls (Finding 21)
-- Positive: exact proved presets (`L = 5` binary, `L = 8` balanced, `L = 10` ultraZk, unpinned fast)
-- Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=118, qpow=16`), unbounded `lfp` ALL REJECTED!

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
-- Forged under-declared `maxDegree = 2` on deg-5 constraint REJECTED by `verifyRootBytes`!
-- Forged `IsTransition^2` constraint REJECTED by `verifyRootBytes`!
-- Forged `Stage2`-in-`zeros` constraint REJECTED by `verifyRootBytes`!

-- Unsegmented `ROM = 2` multi-shard guard: 1 shard ACCEPTED, 2 shards REJECTED!
private def unsegRomCirc : SysCircuit :=
  { nodes := .cons (.const 2) (.cons (.const 1) (.cons (.var 1 0 0)
      (.cons (.var 1 0 1) (.cons (.var 1 0 2) (.cons (.neg 4) .nil)))))
    nodeCount := 6, zeros := .nil, maxDegree := 2
    lookups := .cons { multNode := 5, args := .cons 0 (.cons 1 (.cons 2 (.cons 3 .nil))) } .nil
    lookupGroupSize := 1, mainWidth := 3, prepWidth := 0, prepHeight := 0, stage2Width := 3 }
private def dummyHdr : ShardHeader :=
  { active := .cons 1 .nil, stage1 := .nil, logDegrees := .cons 2 .nil, claims := .nil }

-- 2. Reserved words non-zero rejected

-- 3. Wrong `"ix/compress-wrap/v1\0"` statement digest rejected

-- 4. Bad magic (`proto_ver != 7`, here the v6 key layout) rejected (even with recomputed
-- statement digest!)
private def badMagicKey : ByteList :=
  match fxBinary.keyBytes with | .nil => .nil | .cons _ rest => .cons 6 rest
private def badMagicStmt : Digest32Words := computeStatementDigest badMagicKey fxBinary.claimsBytes

-- 5. Non-canonical `≥ p_GL` field element in claims rejected
private def badCanonClaims : ByteList := encodeClaims (.cons (.cons (u64BytesOfNat glPrime) .nil) .nil)
private def badCanonStmt : Digest32Words := computeStatementDigest fxBinary.keyBytes badCanonClaims

-- 6. Trailing byte in proof / key / claims rejected

private def trailingKey : ByteList := byteListAppend fxBinary.keyBytes (.cons 0 .nil)
private def trailingKeyStmt : Digest32Words := computeStatementDigest trailingKey fxBinary.claimsBytes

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


-- 8. Tampered OOD quotient opening rejected
private def tamperOodProof : ByteList :=
  match fxBinary.batch.proofs with
  | .cons sp rest =>
    let q' : OpenedRound := .cons (.cons (.cons extOne (.cons extZero (.cons extZero .nil))) .nil) .nil
    let sp' := { sp with quotientOpened := q' }
    encodeBatchProof 1 { fxBinary.batch with proofs := .cons sp' rest }
  | .nil => .nil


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

def suite : LSpec.Spec := LSpec.describe "CompressWrapPure" do
  LSpec.itCheck "guard_001: (using explicit test-only floor waiver `enforceFloor = 0` for 1-query mi" (fun () =>
    runVerifyFixture fxBinary == 1
  )
  LSpec.itCheck "guard_002: (using explicit test-only floor waiver `enforceFloor = 0` for 1-query mi" (fun () =>
    runVerifyFixture fxArity4 == 1
  )
  LSpec.itCheck "guard_003: (using explicit test-only floor waiver `enforceFloor = 0` for 1-query mi" (fun () =>
    runVerifyFixture fxDeg1FinalPoly == 1
  )
  LSpec.itCheck "guard_004: (using explicit test-only floor waiver `enforceFloor = 0` for 1-query mi" (fun () =>
    runVerifyFixture fxCleared == 0
  )
  LSpec.itCheck "guard_005: in the key all reject" (fun () =>
    runVerifyFixture (fxPinnedWith (.cons (.cons (.cons (extOfBase 43) .nil) .nil) .nil)) == 0
  )
  LSpec.itCheck "guard_006: in the key all reject" (fun () =>
    runVerifyFixture (fxPinnedWith (.cons .nil .nil)) == 0
  )
  LSpec.itCheck "guard_007: in the key all reject" (fun () =>
    runVerifyFixture (fxPinnedWith .nil) == 0
  )
  LSpec.itCheck "guard_008: in the key all reject" (fun () =>
    runVerifyFixture { fxBinary with proofBytes := encodeBatchProof 0 fxBinary.batch } == 0
  )
  LSpec.itCheck "guard_009: in the key all reject" (fun () =>
    runVerifyFixture { fxCleared with proofBytes := encodeBatchProof 0 fxBinary.batch } == 0
  )
  LSpec.itCheck "guard_010: in the key all reject" (fun () =>
    (batchChallenges (readSystem fxBinary.keyBytes).val fxBinary.batch.headers .nil
      fxBinary.batch.pinned).z0 != extZero
  )
  LSpec.itCheck "guard_011: in the key all reject" (fun () =>
    pinningPointOk extZero (.cons 2 .nil) 1 == 0
  )
  LSpec.itCheck "guard_012: in the key all reject" (fun () =>
    pinningPointOk extOne (.cons 2 .nil) 1 == 0
  )
  LSpec.itCheck "guard_013: in the key all reject" (fun () =>
    pinningPointOk (extOfBase glCosetShift) (.cons 2 .nil) 1 == 0
  )
  LSpec.itCheck "guard_014: in the key all reject" (fun () =>
    glMul glCosetShift glCosetShiftInv == 1
  )
  LSpec.itCheck "guard_015: 1b'. Row budgets: `shardRoundBudget = floor(3 p^3 / 2^130)`, exact `L ∈ " (fun () =>
    shardRoundBudget == 3 * glPrime ^ 3 / 2 ^ 130
  )
  LSpec.itCheck "guard_016: 1b'. Row budgets: `shardRoundBudget = floor(3 p^3 / 2^130)`, exact `L ∈ " (fun () =>
    rowsBudgetNat == shardRoundBudget / 10
  )
  LSpec.itCheck "guard_017: 1b'. Row budgets: `shardRoundBudget = floor(3 p^3 / 2^130)`, exact `L ∈ " (fun () =>
    rowsBudgetNat8 == shardRoundBudget / 28
  )
  LSpec.itCheck "guard_018: 1b'. Row budgets: `shardRoundBudget = floor(3 p^3 / 2^130)`, exact `L ∈ " (fun () =>
    rowsBudgetNat10 == shardRoundBudget / 45
  )
  LSpec.itCheck "guard_019: 1b'. Row budgets: `shardRoundBudget = floor(3 p^3 / 2^130)`, exact `L ∈ " (fun () =>
    rowBudgetOkWithFloor 0 (readSystem fxBinary.keyBytes).val fxBinary.batch.headers == 1
  )
  LSpec.itCheck "guard_020: 1b'. Row budgets: `shardRoundBudget = floor(3 p^3 / 2^130)`, exact `L ∈ " (fun () =>
    rowBudgetOk (readSystem fxBinary.keyBytes).val fxBinary.batch.headers == 0 -- off-preset lb=1 rejected in prod!
  )
  LSpec.itCheck "guard_021: 1b'. Row budgets: `shardRoundBudget = floor(3 p^3 / 2^130)`, exact `L ∈ " (fun () =>
    (batchBudgetRows (readSystem fxBinary.keyBytes).val.circuits fxBinary.batch.headers).fst > 0
  )
  LSpec.itCheck "guard_022: 1b'. Row budgets: `shardRoundBudget = floor(3 p^3 / 2^130)`, exact `L ∈ " (fun () =>
    checkPinningRule { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 78, commitPowBits := 16, queryPowBits := 16, pinning := 0 } == 0
  )
  LSpec.itCheck "guard_023: 1b'. Row budgets: `shardRoundBudget = floor(3 p^3 / 2^130)`, exact `L ∈ " (fun () =>
    checkPinningRule { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 78, commitPowBits := 16, queryPowBits := 16, pinning := 1 } == 1
  )
  LSpec.itCheck "guard_024: 1b'. Row budgets: `shardRoundBudget = floor(3 p^3 / 2^130)`, exact `L ∈ " (fun () =>
    checkPinningRule { logBlowup := 1, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 309, commitPowBits := 0, queryPowBits := 0, pinning := 0 } == 1
  )
  LSpec.itCheck "guard_025: 1b. Production `verifyRootBytes` (enforceFloor = 1) REJECTS below-floor " (fun () =>
    verifyRootBytes 0 0 0 0 0 0 0 0
      fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
      fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
      fxBinary.keyBytes fxBinary.claimsBytes fxBinary.proofBytes == 0
  )
  LSpec.itCheck "guard_026: Positive: exact proved presets (`L = 5` binary, `L = 8` balanced, `L = 1" (fun () =>
    checkSecurityFloor { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 128, commitPowBits := 0, queryPowBits := 20, pinning := 1 } == 1
  )
  LSpec.itCheck "guard_027: Positive: exact proved presets (`L = 5` binary, `L = 8` balanced, `L = 1" (fun () =>
    checkSecurityFloor { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 160, commitPowBits := 16, queryPowBits := 20, pinning := 0 } == 1
  )
  LSpec.itCheck "guard_028: Positive: exact proved presets (`L = 5` binary, `L = 8` balanced, `L = 1" (fun () =>
    checkSecurityFloor { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 58, commitPowBits := 0, queryPowBits := 28, pinning := 1 } == 1
  )
  LSpec.itCheck "guard_029: Positive: exact proved presets (`L = 5` binary, `L = 8` balanced, `L = 1" (fun () =>
    checkSecurityFloor { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 55, commitPowBits := 0, queryPowBits := 30, pinning := 1 } == 1
  )
  LSpec.itCheck "guard_030: Positive: exact proved presets (`L = 5` binary, `L = 8` balanced, `L = 1" (fun () =>
    checkSecurityFloor { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 62, commitPowBits := 0, queryPowBits := 24, pinning := 0 } == 1
  )
  LSpec.itCheck "guard_031: Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=11" (fun () =>
    checkSecurityFloor { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 62, commitPowBits := 0, queryPowBits := 24, pinning := 1 } == 0
  )
  LSpec.itCheck "guard_032: Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=11" (fun () =>
    checkSecurityFloor { logBlowup := 1, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 282, commitPowBits := 0, queryPowBits := 0, pinning := 0 } == 0
  )
  LSpec.itCheck "guard_033: Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=11" (fun () =>
    checkSecurityFloor { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 118, commitPowBits := 16, queryPowBits := 16, pinning := 0 } == 0
  )
  LSpec.itCheck "guard_034: Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=11" (fun () =>
    checkSecurityFloor { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 78, commitPowBits := 16, queryPowBits := 16, pinning := 0 } == 0
  )
  LSpec.itCheck "guard_035: Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=11" (fun () =>
    checkSecurityFloor { logBlowup := 4, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 71, commitPowBits := 16, queryPowBits := 16, pinning := 0 } == 0
  )
  LSpec.itCheck "guard_036: Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=11" (fun () =>
    checkSecurityFloor { logBlowup := 2, capHeight := 0, logFinalPolyLen := 1, maxLogArity := 1, numQueries := 128, commitPowBits := 0, queryPowBits := 20, pinning := 1 } == 0
  )
  LSpec.itCheck "guard_037: Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=11" (fun () =>
    checkSecurityFloor { logBlowup := 0, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 300, commitPowBits := 0, queryPowBits := 32, pinning := 0 } == 0
  )
  LSpec.itCheck "guard_038: Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=11" (fun () =>
    checkSecurityFloor { logBlowup := 5, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 100, commitPowBits := 0, queryPowBits := 16, pinning := 0 } == 0
  )
  LSpec.itCheck "guard_039: Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=11" (fun () =>
    checkSecurityFloor { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 0, commitPowBits := 0, queryPowBits := 32, pinning := 0 } == 0
  )
  LSpec.itCheck "guard_040: Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=11" (fun () =>
    checkSecurityFloor { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 80, commitPowBits := 33, queryPowBits := 16, pinning := 0 } == 0
  )
  LSpec.itCheck "guard_041: Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=11" (fun () =>
    checkSecurityFloor { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 80, commitPowBits := 16, queryPowBits := 33, pinning := 0 } == 0
  )
  LSpec.itCheck "guard_042: Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=11" (fun () =>
    checkSecurityFloor { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 67, commitPowBits := 0, queryPowBits := 18, pinning := 0 } == 0 -- conjectured 219 < 220
  )
  LSpec.itCheck "guard_043: Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=11" (fun () =>
    checkSecurityFloor { logBlowup := 4, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 65, commitPowBits := 0, queryPowBits := 20, pinning := 0 } == 0 -- UD 79280 < 80000
  )
  LSpec.itCheck "guard_044: Negative: pinned `fast`, off-preset `lb=1/3/4`, off-preset `lb=2` (`q=11" (fun () =>
    checkSecurityFloor { logBlowup := 1, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 281, commitPowBits := 0, queryPowBits := 0, pinning := 0 } == 0 -- Johnson 127855 < 128000
  )
  LSpec.itCheck "guard_045: Forged `maxDegree = 10` at `lb = 2` (`qd = 16 > 4`) REJECTED by `verifyR" (fun () =>
    checkForgedRootRejected (mkForgedRootKey 2 1 10
      (.cons (.var 1 0 0) (.cons (.mul 0 0) (.cons (.mul 1 1) (.cons (.mul 2 2) (.cons (.mul 3 1) .nil)))))
      5 (.cons 4 .nil)) == 0
  )
  LSpec.itCheck "guard_046: Forged under-declared `maxDegree = 2` on deg-5 constraint REJECTED by `v" (fun () =>
    checkForgedRootRejected (mkForgedRootKey 2 1 2
      (.cons (.var 1 0 0) (.cons (.mul 0 0) (.cons (.mul 1 1) (.cons (.mul 2 0) .nil))))
      4 (.cons 3 .nil)) == 0
  )
  LSpec.itCheck "guard_047: Forged `IsTransition^2` constraint REJECTED by `verifyRootBytes`!" (fun () =>
    checkForgedRootRejected (mkForgedRootKey 2 1 1
      (.cons .isTransition (.cons (.mul 0 0) (.cons (.var 1 0 0) (.cons (.mul 1 2) .nil))))
      4 (.cons 3 .nil)) == 0
  )
  LSpec.itCheck "guard_048: Forged `Stage2`-in-`zeros` constraint REJECTED by `verifyRootBytes`!" (fun () =>
    checkForgedRootRejected (mkForgedRootKey 2 1 1
      (.cons (.var 2 0 0) .nil) 1 (.cons 0 .nil)) == 0
  )
  LSpec.itCheck "guard_049: Unsegmented `ROM = 2` multi-shard guard: 1 shard ACCEPTED, 2 shards REJE" (fun () =>
    assertUnsegmentedRomShardsOk (.cons unsegRomCirc .nil) (.cons dummyHdr .nil) == 1
  )
  LSpec.itCheck "guard_050: Unsegmented `ROM = 2` multi-shard guard: 1 shard ACCEPTED, 2 shards REJE" (fun () =>
    assertUnsegmentedRomShardsOk (.cons unsegRomCirc .nil) (.cons dummyHdr (.cons dummyHdr .nil)) == 0
  )
  LSpec.itCheck "guard_051: 2. Reserved words non-zero rejected" (fun () =>
    verifyRootBytesWithFloor 0 1 0 0 0 0 0 0 0
      fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
      fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
      fxBinary.keyBytes fxBinary.claimsBytes fxBinary.proofBytes == 0
  )
  LSpec.itCheck "guard_052: 3. Wrong `'ix/compress-wrap/v1'0'` statement digest rejected" (fun () =>
    verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
      (fxBinary.stmt.w0 + 1) fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
      fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
      fxBinary.keyBytes fxBinary.claimsBytes fxBinary.proofBytes == 0
  )
  LSpec.itCheck "guard_053: statement digest!)" (fun () =>
    verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
      badMagicStmt.w0 badMagicStmt.w1 badMagicStmt.w2 badMagicStmt.w3
      badMagicStmt.w4 badMagicStmt.w5 badMagicStmt.w6 badMagicStmt.w7
      badMagicKey fxBinary.claimsBytes fxBinary.proofBytes == 0
  )
  LSpec.itCheck "guard_054: 5. Non-canonical `≥ p_GL` field element in claims rejected" (fun () =>
    verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
      badCanonStmt.w0 badCanonStmt.w1 badCanonStmt.w2 badCanonStmt.w3
      badCanonStmt.w4 badCanonStmt.w5 badCanonStmt.w6 badCanonStmt.w7
      fxBinary.keyBytes badCanonClaims fxBinary.proofBytes == 0
  )
  LSpec.itCheck "guard_055: 6. Trailing byte in proof / key / claims rejected" (fun () =>
    verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
      fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
      fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
      fxBinary.keyBytes fxBinary.claimsBytes (byteListAppend fxBinary.proofBytes (.cons 0 .nil)) == 0
  )
  LSpec.itCheck "guard_056: 6. Trailing byte in proof / key / claims rejected" (fun () =>
    verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
      trailingKeyStmt.w0 trailingKeyStmt.w1 trailingKeyStmt.w2 trailingKeyStmt.w3
      trailingKeyStmt.w4 trailingKeyStmt.w5 trailingKeyStmt.w6 trailingKeyStmt.w7
      trailingKey fxBinary.claimsBytes fxBinary.proofBytes == 0
  )
  LSpec.itCheck "guard_057: 7. Tampered MMCS sibling in `inputOpenings` rejected" (fun () =>
    verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
      fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
      fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
      fxBinary.keyBytes fxBinary.claimsBytes tamperMmcsProof == 0
  )
  LSpec.itCheck "guard_058: 8. Tampered OOD quotient opening rejected" (fun () =>
    verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
      fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
      fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
      fxBinary.keyBytes fxBinary.claimsBytes tamperOodProof == 0
  )
  LSpec.itCheck "guard_059: AND nonzero witness when `powBits == 0`)" (fun () =>
    verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
      fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
      fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
      fxBinary.keyBytes fxBinary.claimsBytes tamperPowNonCanonProof == 0
  )
  LSpec.itCheck "guard_060: AND nonzero witness when `powBits == 0`)" (fun () =>
    verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
      fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
      fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
      fxBinary.keyBytes fxBinary.claimsBytes tamperPowCanonBadProof == 0
  )
  LSpec.itCheck "guard_061: AND nonzero witness when `powBits == 0`)" (fun () =>
    verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
      fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
      fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
      fxBinary.keyBytes fxBinary.claimsBytes tamperNonzeroCommitPowProof == 0
  )
  LSpec.itCheck "guard_062: AND nonzero witness when `powBits == 0`)" (fun () =>
    (pcsCheckWitness .nil u64Zero 0).ok == 1
  )
  LSpec.itCheck "guard_063: AND nonzero witness when `powBits == 0`)" (fun () =>
    (pcsCheckWitness .nil (u64BytesOfU32 1) 0).ok == 0
  )
  LSpec.itCheck "guard_064: 10. Tampered FRI sibling value (bad FRI fold) rejected" (fun () =>
    verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
      fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
      fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
      fxBinary.keyBytes fxBinary.claimsBytes tamperFriFoldProof == 0
  )
  LSpec.itCheck "guard_065: 11. Tampered final polynomial rejected" (fun () =>
    verifyRootBytesWithFloor 0 0 0 0 0 0 0 0 0
      fxBinary.stmt.w0 fxBinary.stmt.w1 fxBinary.stmt.w2 fxBinary.stmt.w3
      fxBinary.stmt.w4 fxBinary.stmt.w5 fxBinary.stmt.w6 fxBinary.stmt.w7
      fxBinary.keyBytes fxBinary.claimsBytes tamperFinalPolyProof == 0
  )
  LSpec.itCheck "guard_066: 12. Arity-8 (`log_arity = 3`) FRI folding & Horner final polynomial alge" (fun () =>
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
  )
  LSpec.itCheck "guard_067: 13. Live-provable `entryCompressWrapSmoke` valid witness & full tamper r" (fun () =>
      let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
      entryCompressWrapSmoke s0 cv mv qv ms fs fv == 1
  )
  LSpec.itCheck "guard_068: 13. Live-provable `entryCompressWrapSmoke` valid witness & full tamper r" (fun () =>
      let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
      entryCompressWrapSmoke (s0 + 1) cv mv qv ms fs fv == 0   -- tampered statement digest
  )
  LSpec.itCheck "guard_069: 13. Live-provable `entryCompressWrapSmoke` valid witness & full tamper r" (fun () =>
      let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
      entryCompressWrapSmoke s0 (cv + 1) mv qv ms fs fv == 0   -- tampered claim
  )
  LSpec.itCheck "guard_070: 13. Live-provable `entryCompressWrapSmoke` valid witness & full tamper r" (fun () =>
      let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
      entryCompressWrapSmoke s0 cv (glAdd mv 1) qv ms fs fv == 0 -- tampered AIR main opening
  )
  LSpec.itCheck "guard_071: 13. Live-provable `entryCompressWrapSmoke` valid witness & full tamper r" (fun () =>
      let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
      entryCompressWrapSmoke s0 cv mv (glAdd qv 1) ms fs fv == 0 -- tampered 64-bit Goldilocks OOD quotient
  )
  LSpec.itCheck "guard_072: 13. Live-provable `entryCompressWrapSmoke` valid witness & full tamper r" (fun () =>
      let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
      entryCompressWrapSmoke s0 cv mv qv (ms + 1) fs fv == 0   -- tampered MMCS sibling
  )
  LSpec.itCheck "guard_073: 13. Live-provable `entryCompressWrapSmoke` valid witness & full tamper r" (fun () =>
      let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
      entryCompressWrapSmoke s0 cv mv qv ms (glAdd fs 1) fv == 0 -- tampered FRI sibling
  )
  LSpec.itCheck "guard_074: 13. Live-provable `entryCompressWrapSmoke` valid witness & full tamper r" (fun () =>
      let (s0, cv, mv, qv, ms, fs, fv) := smokeValidWitness
      entryCompressWrapSmoke s0 cv mv qv ms fs (glAdd fv 1) == 0 -- tampered 64-bit Goldilocks final poly
  )
  LSpec.itCheck "guard_075: cols: 0=count, 1=active, 2=addr, 3=payload; next: active_next(1), addr_n" (fun () =>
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
  )

end IxCCAiurTests.CompressWrapPureTests
