import IxCCAiur.Compression.AggrSplitFixed
import IxCCAiur.Compression.StarkWireStream8

/-! # Split-Envelope Fixed-Key Aggregation with 8-Byte-Packed Proof Streams (`AggrSplitFixed8`)

Identical to `AggrSplitFixed`, except the two proof slots `p0` and `p1` arrive as packed
`StarkWire.Bytes8` streams (`8x` fewer ROM allocations per proof). Hot shapes (`1, 6, 7, 8, 9, 14`)
decode `p0`/`p1` directly with `StarkWire.readBatchProof8`; remaining rare shapes flatten via
`Bytes8.toByteList` and delegate to `AggrSplitFixed.verify`.

`verify_eq` proves exact equality with `AggrSplitFixed.verify` on canonical `Bytes8` streams. -/

set_option autoImplicit false

open scoped Ix.Circuit
open StarkWire AggregatePure FastBoolFacts FixedIxvmPure AggrSplit

namespace AggrSplitFixed8

@[circuit_noinline]
def verifyChildDigestFixed8 (fk : FixedKeyBox) (enforceFloor : Nat) (ap : AllowedParams)
    (claimsBytes : ByteList) (proofBytes : Bytes8) : VerifyChildDigestOut :=
  let bad : VerifyChildDigestOut := { ok := 0, digest := zeroDigest32Words }
  if digest32WordsEq (fkDigest fk) ap.ixvmVkDigest == 0 then bad
  else
    let pClaims := readClaims claimsBytes
    if pClaims.ok == 0 then bad
    else
      let pBatch := readBatchProof8 (fkParams fk).pinning proofBytes
      if pBatch.ok == 0 then bad
      else
        let vb := verifyBatchFixed fk enforceFloor pBatch.val
        if vb.ok == 0 then bad
        else if CompressWrapPure.assertSameClaims vb.claims pClaims.val == 0 then bad
        else extractChildDigest 0 ap zeroDigest32Words pClaims

private theorem verifyChildDigestFixed8_eq (fk : FixedKeyBox) (enforceFloor : Nat)
    (ap : AllowedParams) (claimsBytes : ByteList) {p : Bytes8} (hp : bytes8Canon p) :
    verifyChildDigestFixed8 fk enforceFloor ap claimsBytes p =
      verifyChildDigestFixed fk enforceFloor ap claimsBytes p.toByteList := by
  obtain ⟨h1, h2⟩ := readBatchProof8_eq (fkParams fk).pinning hp
  simp only [verifyChildDigestFixed8, verifyChildDigestFixed, h1, h2]

@[circuit_noinline]
def verifyChildDigestWithSelfAdm8 (enforceFloor kind : Nat) (ap : AllowedParams)
    (selfAdm? : OptVkAdm) (allowedDigest : Digest32Words)
    (vkBytes claimsBytes : ByteList) (proofBytes : Bytes8) : VerifyChildDigestOut :=
  let bad : VerifyChildDigestOut := { ok := 0, digest := zeroDigest32Words }
  let vkDig := packDigest (blake3HashBytes vkBytes)
  let expectedVk := if kind == 0 then ap.ixvmVkDigest else ap.selfVkDigest
  if digest32WordsEq vkDig expectedVk == 0 then bad
  else
    let pSys := readSystem vkBytes
    if pSys.ok == 0 then bad
    else
      let pClaims := readClaims claimsBytes
      if pClaims.ok == 0 then bad
      else
        let pBatch := readBatchProof8 pSys.val.params.pinning proofBytes
        if pBatch.ok == 0 then bad
        else
          let numShards := shardHeaderListLen pBatch.val.headers
          if numShards == 0 || numShards > 65536 then bad
          else if shardProofListLen pBatch.val.proofs != numShards then bad
          else
            let adm := resolveVkAdm kind selfAdm? pSys.val.circuits (numShards != 1)
            verifyChildWithAdm enforceFloor kind ap allowedDigest
              pSys.val adm pClaims pBatch.val numShards

private theorem verifyChildDigestWithSelfAdm8_eq (enforceFloor kind : Nat) (ap : AllowedParams)
    (selfAdm? : OptVkAdm) (allowedDigest : Digest32Words)
    (w : ChildProofWitness) {p : Bytes8} (hp : bytes8Canon p) (hw : w.proofBytes = p.toByteList) :
    verifyChildDigestWithSelfAdm8 enforceFloor kind ap selfAdm? allowedDigest
      w.vkBytes w.claimsBytes p =
      verifyChildDigestWithSelfAdm enforceFloor kind ap selfAdm? allowedDigest w := by
  cases w with
  | mk vk cl pr =>
    dsimp only at hw; subst hw
    obtain ⟨h1, h2⟩ := readBatchProof8_eq (readSystem vk).val.params.pinning hp
    unfold verifyChildDigestWithSelfAdm8 verifyChildDigestWithSelfAdm
    dsimp only
    rw [h1, h2]

@[circuit_noinline]
def verifyChildDigestDispatch8 (fk : FixedKeyBox) (enforceFloor kind : Nat)
    (ap : AllowedParams) (selfAdm? : OptVkAdm) (allowedDigest : Digest32Words)
    (vkBytes claimsBytes : ByteList) (proofBytes : Bytes8) : VerifyChildDigestOut :=
  if kind == 0 then verifyChildDigestFixed8 fk enforceFloor ap claimsBytes proofBytes
  else verifyChildDigestWithSelfAdm8 enforceFloor kind ap selfAdm? allowedDigest
    vkBytes claimsBytes proofBytes

private theorem verifyChildDigestDispatch8_eq (fk : FixedKeyBox) (enforceFloor kind : Nat)
    (ap : AllowedParams) (selfAdm? : OptVkAdm) (allowedDigest : Digest32Words)
    (vk cl : ByteList) {p : Bytes8} (hp : bytes8Canon p) :
    verifyChildDigestDispatch8 fk enforceFloor kind ap selfAdm? allowedDigest vk cl p =
      verifyChildDigestDispatchWithSelfAdm fk enforceFloor kind ap selfAdm? allowedDigest
        { vkBytes := vk, claimsBytes := cl, proofBytes := p.toByteList } := by
  unfold verifyChildDigestDispatch8 verifyChildDigestDispatchWithSelfAdm
  dsimp only
  cases hk : (kind == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact verifyChildDigestWithSelfAdm8_eq enforceFloor kind ap selfAdm? allowedDigest
      { vkBytes := vk, claimsBytes := cl, proofBytes := p.toByteList } hp rfl
  · simp only [↓reduceIte]
    exact verifyChildDigestFixed8_eq fk enforceFloor ap cl hp

@[circuit_noinline]
def verifyShape9SameVk8 (a c : Digest32Words) (w : AggrStepWitness)
    (k0 c0 : ByteList) (p0 : Bytes8) (c1 : ByteList) (p1 : Bytes8) : Nat :=
  let pa := parseAllowedBlobWithSelfAdm a w.allowedBytes
  if pa.ok == 0 then 0
  else
    let vkDig := packDigest (blake3HashBytes k0)
    if digest32WordsEq vkDig pa.val.selfVkDigest == 0 then 0
    else
      let pSys := readSystem k0
      if pSys.ok == 0 then 0
      else
        let pClaimsL := readClaims c0
        if pClaimsL.ok == 0 then 0
        else
          let pBatchL := readBatchProof8 pSys.val.params.pinning p0
          if pBatchL.ok == 0 then 0
          else
            let numShardsL := shardHeaderListLen pBatchL.val.headers
            if numShardsL == 0 || numShardsL > 65536 then 0
            else if shardProofListLen pBatchL.val.proofs != numShardsL then 0
            else
              let admL := resolveVkAdm 1 pa.selfAdm pSys.val.circuits (numShardsL != 1)
              let cL := verifyChildWithAdm 1 1 pa.val a pSys.val admL pClaimsL pBatchL.val numShardsL
              if cL.ok == 0 then 0
              else
                let pClaimsR := readClaims c1
                if pClaimsR.ok == 0 then 0
                else
                  let pBatchR := readBatchProof8 pSys.val.params.pinning p1
                  if pBatchR.ok == 0 then 0
                  else
                    let numShardsR := shardHeaderListLen pBatchR.val.headers
                    if numShardsR == 0 || numShardsR > 65536 then 0
                    else if shardProofListLen pBatchR.val.proofs != numShardsR then 0
                    else
                      let admR :=
                        if (numShardsR != 1) == (numShardsL != 1) then admL
                        else resolveVkAdm 1 pa.selfAdm pSys.val.circuits (numShardsR != 1)
                      let cR := verifyChildWithAdm 1 1 pa.val a pSys.val admR pClaimsR pBatchR.val numShardsR
                      if cR.ok == 0 then 0
                      else verifyPairStructuralBody c cL.digest cR.digest
                        (withChildren w k0 c0 .nil k0 c1 .nil)

private theorem verifyPairStructuralBody_withChildren (c dL dR : Digest32Words)
    (w : AggrStepWitness) (k0 c0 p0 p0' k1 c1 p1 p1' : ByteList) :
    verifyPairStructuralBody c dL dR
      { w with child0 := { vkBytes := k0, claimsBytes := c0, proofBytes := p0 },
               child1 := { vkBytes := k1, claimsBytes := c1, proofBytes := p1 } } =
      verifyPairStructuralBody c dL dR
        { w with child0 := { vkBytes := k0, claimsBytes := c0, proofBytes := p0' },
                 child1 := { vkBytes := k1, claimsBytes := c1, proofBytes := p1' } } := by
  unfold verifyPairStructuralBody
  rfl

private theorem verifyShape9SameVk8_eq (a c : Digest32Words) (w : AggrStepWitness)
    (k0 c0 c1 : ByteList) {p0 p1 : Bytes8} (hp0 : bytes8Canon p0) (hp1 : bytes8Canon p1) :
    verifyShape9SameVk8 a c w k0 c0 p0 c1 p1 =
      AggrSplitFixed.verifyShape9SameVk a c w k0 c0 p0.toByteList c1 p1.toByteList := by
  obtain ⟨l1, l2⟩ := readBatchProof8_eq (readSystem k0).val.params.pinning hp0
  obtain ⟨r1, r2⟩ := readBatchProof8_eq (readSystem k0).val.params.pinning hp1
  unfold verifyShape9SameVk8 AggrSplitFixed.verifyShape9SameVk
    verifyShapePairStructuralSameVkBodyWithSelfAdm withChildren
  dsimp only
  rw [l1, l2, r1, r2]
  rfl

@[circuit_noinline]
def verifyHot8 (fk : FixedKeyBox) (a c : Digest32Words) (w : AggrStepWitness)
    (k0 c0 : ByteList) (p0 : Bytes8) (k1 c1 : ByteList) (p1 : Bytes8) : Nat :=
  let pa := parseAllowedBlobWithSelfAdm a w.allowedBytes
  if pa.ok == 0 then 0
  else if w.shape == 1 then
    let r := verifyChildDigestDispatch8 fk 1 1 pa.val pa.selfAdm a k0 c0 p0
    if r.ok == 0 then 0 else digest32WordsEq r.digest c
  else if w.shape == 6 then
    let cL := verifyChildDigestDispatch8 fk 1 0 pa.val pa.selfAdm a k0 c0 p0
    if cL.ok == 0 then 0 else
    let cR := verifyChildDigestDispatch8 fk 1 0 pa.val pa.selfAdm a k1 c1 p1
    if cR.ok == 0 then 0 else verifyPairStructuralBody c cL.digest cR.digest (withChildren w k0 c0 .nil k1 c1 .nil)
  else if w.shape == 7 then
    let cL := verifyChildDigestDispatch8 fk 1 0 pa.val pa.selfAdm a k0 c0 p0
    if cL.ok == 0 then 0 else
    let cR := verifyChildDigestDispatch8 fk 1 1 pa.val pa.selfAdm a k1 c1 p1
    if cR.ok == 0 then 0 else verifyPairStructuralBody c cL.digest cR.digest (withChildren w k0 c0 .nil k1 c1 .nil)
  else if w.shape == 8 then
    let cL := verifyChildDigestDispatch8 fk 1 1 pa.val pa.selfAdm a k0 c0 p0
    if cL.ok == 0 then 0 else
    let cR := verifyChildDigestDispatch8 fk 1 0 pa.val pa.selfAdm a k1 c1 p1
    if cR.ok == 0 then 0 else verifyPairStructuralBody c cL.digest cR.digest (withChildren w k0 c0 .nil k1 c1 .nil)
  else if w.shape == 14 then
    let c0r := verifyChildDigestDispatch8 fk 1 1 pa.val pa.selfAdm a k0 c0 p0
    if c0r.ok == 0 then 0 else
    let cB := verifyChildDigestFixed8 fk 1 pa.val c1 p1
    if cB.ok == 0 then 0 else
    if checkPreimageDigest c0r.digest w.child0Preimage == 0 then 0 else
    if checkPreimageDigest cB.digest w.child1Preimage == 0 then 0 else
    if checkPreimageDigest c w.outputBytes == 0 then 0 else
    let pC := aggrParseCheckEnv w.child0Preimage
    if pC.ok == 0 || pC.ctx.validator != 4 then 0 else
    let pB := aggrParseBinding w.child1Preimage
    if pB.ok == 0 then 0 else
    if digestBytesEq pC.ctx.spec pB.spec == 0 || digestBytesEq pC.ctx.binding pB.binding == 0 then 0 else
    let pO := aggrParseCheckEnv w.outputBytes
    if pO.ok == 0 then 0 else
    let expectedCtx : CheckEnvCtx := { pC.ctx with validator := 3 }
    if aggrAssertSameContext expectedCtx pO.ctx == 0 then 0 else
    if digestBytesEq pC.root pO.root == 0 then 0 else
    optAddrEq pC.assumptions pO.assumptions
  else
    verifyAggregateStepBodyFixedWithSelfAdm fk 1 pa.val pa.selfAdm a c
      (withChildren w k0 c0 p0.toByteList k1 c1 p1.toByteList)

private theorem verifyHot8_eq (fk : FixedKeyBox) (a c : Digest32Words) (w : AggrStepWitness)
    (k0 c0 k1 c1 : ByteList) {p0 p1 : Bytes8} (hp0 : bytes8Canon p0) (hp1 : bytes8Canon p1) :
    verifyHot8 fk a c w k0 c0 p0 k1 c1 p1 =
      verifyAggregateStepFixedWithSelfAdm fk a c
        (withChildren w k0 c0 p0.toByteList k1 c1 p1.toByteList) := by
  unfold verifyHot8 verifyAggregateStepFixedWithSelfAdm
  dsimp only [withChildren]
  cases hpa : ((parseAllowedBlobWithSelfAdm a w.allowedBytes).ok == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 := fun kind => verifyChildDigestDispatch8_eq fk 1 kind
      (parseAllowedBlobWithSelfAdm a w.allowedBytes).val
      (parseAllowedBlobWithSelfAdm a w.allowedBytes).selfAdm a k0 c0 hp0
    have h1 := fun kind => verifyChildDigestDispatch8_eq fk 1 kind
      (parseAllowedBlobWithSelfAdm a w.allowedBytes).val
      (parseAllowedBlobWithSelfAdm a w.allowedBytes).selfAdm a k1 c1 hp1
    have hf1 := verifyChildDigestFixed8_eq fk 1
      (parseAllowedBlobWithSelfAdm a w.allowedBytes).val c1 hp1
    cases h1s : (w.shape == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h6s : (w.shape == 6)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h7s : (w.shape == 7)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases h8s : (w.shape == 8)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases h14s : (w.shape == 14)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · have hs : w.shape = 14 := beq_iff_eq.mp h14s
              simp only [↓reduceIte, verifyAggregateStepBodyFixedWithSelfAdm, hs,
                Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
                verifyShapeDischargeBindingFixedAdm, h0 1, hf1]
          · have hs : w.shape = 8 := beq_iff_eq.mp h8s
            simp only [↓reduceIte, verifyAggregateStepBodyFixedWithSelfAdm, hs,
              Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
              verifyShapePairStructuralFixedAdm, bne_self_eq_false, Bool.and_false,
              h0 1, h1 0]
            split; · rfl
            split; · rfl
            exact verifyPairStructuralBody_withChildren c _ _ _ k0 c0 .nil p0.toByteList k1 c1 .nil p1.toByteList
        · have hs : w.shape = 7 := beq_iff_eq.mp h7s
          simp only [↓reduceIte, verifyAggregateStepBodyFixedWithSelfAdm, hs,
            Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
            verifyShapePairStructuralFixedAdm, bne_self_eq_false, Bool.false_and,
            h0 0, h1 1]
          split; · rfl
          split; · rfl
          exact verifyPairStructuralBody_withChildren c _ _ _ k0 c0 .nil p0.toByteList k1 c1 .nil p1.toByteList
      · have hs : w.shape = 6 := beq_iff_eq.mp h6s
        simp only [↓reduceIte, verifyAggregateStepBodyFixedWithSelfAdm, hs,
          Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
          verifyShapePairStructuralFixedAdm, bne_self_eq_false, Bool.false_and,
          h0 0, h1 0]
        split; · rfl
        split; · rfl
        exact verifyPairStructuralBody_withChildren c _ _ _ k0 c0 .nil p0.toByteList k1 c1 .nil p1.toByteList
    · have hs : w.shape = 1 := beq_iff_eq.mp h1s
      simp only [↓reduceIte, verifyAggregateStepBodyFixedWithSelfAdm, hs,
        Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
        verifyShapeWrapFixedAdm, h0 1]
  · simp only [↓reduceIte]

/-- Split-envelope fixed-key aggregation verifier taking packed `Bytes8` proof slots `p0`/`p1`. -/
@[circuit_noinline]
def verify (fk : FixedKeyBox) (a c : Digest32Words)
    (envelope k0 c0 : ByteList) (p0 : Bytes8) (k1 c1 : ByteList) (p1 : Bytes8) : Nat :=
  match AggrEnvelope.decodeChecked envelope with
  | .none => 0
  | .some w =>
    if childrenEmpty w then
      match k1 with
      | .nil =>
        if w.shape == 9 then verifyShape9SameVk8 a c w k0 c0 p0 c1 p1
        else verifyHot8 fk a c w k0 c0 p0 k0 c1 p1
      | .cons _ _ =>
        verifyHot8 fk a c w k0 c0 p0 k1 c1 p1
    else 0

theorem verify_eq (fk : FixedKeyBox) (a c : Digest32Words)
    (envelope k0 c0 k1 c1 : ByteList) {p0 p1 : Bytes8}
    (hp0 : bytes8Canon p0) (hp1 : bytes8Canon p1) :
    verify fk a c envelope k0 c0 p0 k1 c1 p1 =
      AggrSplitFixed.verify fk a c envelope k0 c0 p0.toByteList k1 c1 p1.toByteList := by
  simp only [verify, AggrSplitFixed.verify]
  cases AggrEnvelope.decodeChecked envelope with
  | none => rfl
  | some w =>
    dsimp only
    split
    · cases k1 with
      | nil =>
        dsimp only
        split
        · exact verifyShape9SameVk8_eq a c w k0 c0 c1 hp0 hp1
        · exact verifyHot8_eq fk a c w k0 c0 k0 c1 hp0 hp1
      | cons _ _ =>
        exact verifyHot8_eq fk a c w k0 c0 _ c1 hp0 hp1
    · rfl

/-- info: 'AggrSplitFixed8.verify_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_eq

end AggrSplitFixed8
