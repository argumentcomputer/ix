import IxCCAiur.Compression.WireBridge.PcsRun
import IxCCAiur.Compression.WireBridge.PrunedMmcs
import IxCCAiur.Compression.WireBridge.Canonical

/-! # The input commitments from the mirror (`WireBridge.PcsInput`)

`PcsInputAgree` asks that CertiFRI's `inputChecks v6InputMmcs` pass at any challenges that agree
with the mirror's. The mirror's PCS check opens each input batch with `mmcsVerifyMulti`: the three
trace rounds against the heights `heightsAll` at the mirror's `logGmax`-bit indices, the fixed round
(if any) against `heightsPrep` at the indices with their low `logGmax - lp` bits dropped, where `lp`
is the tallest fixed height (`accepts_inputs`). CertiFRI opens batch `b` against the dimensions of
its claims (`batchDims`) at the query indices shifted right by the difference between the first
domain and the batch's tallest matrix. `mmcsVerifyMulti_prunedMmcs` (`WireBridge.PrunedMmcs`) turns
each accepted mirror opening into an accepted CertiFRI opening once the two sides describe the same
batch.

That they do is the runnable check `inputLayoutOk`, on the mirror's arguments, CertiFRI's claims
and CertiFRI's proof: one claim per batch, each commitment the mirror's cap, each batch's heights
the mirror's list of heights, the tallest the mirror's depth, the first domain `logGmax`; every
opened row of CertiFRI's proof of the widths of its matrices, within BLAKE3's counter range. The
words of the mirror's opened rows are bytes (`openedBytesOk`). `pcsInputAgree_of_checks` derives
`PcsInputAgree` from these, the mirror's acceptance and `FriRel`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3

/-! ## The mirror's input openings -/

/-- **The input openings of an accepted mirror PCS check**: three trace batches opened against
`heightsAll` at the mirror's indices and depth `logGmax`, and, with a fixed round, a fourth
opened against `heightsPrep` at the indices with `logGmax - lp` low bits dropped, `lp` its tallest
height. -/
theorem accepts_inputs {a : PcsArgs} (h : a.Accepts) :
    ∃ boS1 boS2 boQ io3,
      a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) ∧
      mmcsVerifyMulti a.s1c boS1.openedValues (heightsAll a.logDegrees a.logBlowup) a.indices
        boS1.openingProof a.logGmax = 1 ∧
      mmcsVerifyMulti a.s2c boS2.openedValues (heightsAll a.logDegrees a.logBlowup) a.indices
        boS2.openingProof a.logGmax = 1 ∧
      mmcsVerifyMulti a.qc boQ.openedValues (heightsAll a.logDegrees a.logBlowup) a.indices
        boQ.openingProof a.logGmax = 1 ∧
      (a.prepOpt = .noPreprocessed → io3 = .nil) ∧
      (∀ r, a.prepOpt = .somePreprocessed r → ∃ boP, io3 = .cons boP .nil ∧
        mmcsVerifyMulti a.prepCommit boP.openedValues
          (heightsPrep a.logDegrees a.logBlowup a.prepIndices)
          (dropIndexBits a.indices
            (a.logGmax - heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)))
          boP.openingProof (heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)) = 1) := by
  unfold PcsArgs.Accepts pcsFriVerify at h
  dsimp only at h
  have hstep : ∀ {c : Prop} [Decidable c] {t : Nat}, (if c then 0 else t) = 1 → t = 1 := by
    intro c _ t h
    by_cases hc : c
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; exact h
  have h := hstep (hstep (hstep (hstep (hstep h))))
  generalize hcolEq : sampleExtN _ _ = colRes at h
  have e1 : a.colRes = colRes := hcolEq
  by_cases hcol0 : colRes.ok = 0
  · simp [hcol0] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hcol0)] at h
  generalize hopenEq : sampleExtN colRes.state _ = openRes at h
  have e2 : a.openRes = openRes := by rw [← hopenEq, ← e1]; rfl
  by_cases hopen0 : openRes.ok = 0
  · simp [hopen0] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hopen0)] at h
  generalize hbetaEq : pcsBetas openRes.state.input a.opening.commitPhaseCommits
    a.opening.commitPowWitnesses a.commitPowBits = betaRes at h
  have e3 : a.betaRes = betaRes := by rw [← hbetaEq, ← e2]; rfl
  by_cases hbeta0 : betaRes.ok = 0
  · simp [hbeta0] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hbeta0)] at h
  generalize hqpwEq : pcsCheckWitness _ a.opening.queryPowWitness a.queryPowBits = qpwRes at h
  have e4 : a.qpwRes = qpwRes := by rw [← hqpwEq, ← e3]; rfl
  by_cases hqpw0 : qpwRes.ok = 0
  · simp [hqpw0] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hqpw0)] at h
  have hG : sumNatList (extractStepArities a.opening.commitPhaseOpenings) +
      (a.logBlowup + a.logFinalPolyLen) = a.logGmax := rfl
  rw [hG] at h
  by_cases hgm : a.logGmax ≥ 33
  · rw [ite_eq_left hgm] at h; cases h
  rw [ite_eq_right hgm] at h
  by_cases hhf : heightsFit a.logDegrees a.logBlowup a.logGmax = 0
  · simp [hhf] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hhf)] at h
  have hI : sampleQueryIndices qpwRes.state a.numQueries a.logGmax = a.indices := by
    rw [PcsArgs.indices, e4]
  rw [hI] at h
  cases hio : a.opening.inputOpenings with
  | nil => rw [hio] at h; cases h
  | cons boS1 io1 =>
  cases io1 with
  | nil => rw [hio] at h; cases h
  | cons boS2 io2 =>
  cases io2 with
  | nil => rw [hio] at h; cases h
  | cons boQ io3 =>
  rw [hio] at h
  dsimp only at h
  refine ⟨boS1, boS2, boQ, io3, rfl, ?_⟩
  by_cases hs1 : mmcsVerifyMulti a.s1c boS1.openedValues (heightsAll a.logDegrees a.logBlowup)
      a.indices boS1.openingProof a.logGmax = 0
  · simp [hs1] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hs1)] at h
  by_cases hs2 : mmcsVerifyMulti a.s2c boS2.openedValues (heightsAll a.logDegrees a.logBlowup)
      a.indices boS2.openingProof a.logGmax = 0
  · simp [hs2] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hs2)] at h
  by_cases hsq : mmcsVerifyMulti a.qc boQ.openedValues (heightsAll a.logDegrees a.logBlowup)
      a.indices boQ.openingProof a.logGmax = 0
  · simp [hsq] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hsq)] at h
  refine ⟨(mmcsVerifyMulti_zero_or_one _ _ _ _ _ _).resolve_left hs1,
    (mmcsVerifyMulti_zero_or_one _ _ _ _ _ _).resolve_left hs2,
    (mmcsVerifyMulti_zero_or_one _ _ _ _ _ _).resolve_left hsq, ?_, ?_⟩
  · intro hpo
    rw [hpo] at h
    cases io3 with
    | nil => rfl
    | cons _ _ => simp at h
  · intro r hpo
    rw [hpo] at h
    cases io3 with
    | nil => simp at h
    | cons boP io4 =>
    cases io4 with
    | cons _ _ => simp at h
    | nil =>
      dsimp only at h
      refine ⟨boP, rfl, ?_⟩
      by_cases hp0 : mmcsVerifyMulti a.prepCommit boP.openedValues
          (heightsPrep a.logDegrees a.logBlowup a.prepIndices)
          (dropIndexBits a.indices
            (a.logGmax - heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)))
          boP.openingProof (heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)) = 0
      · simp [hp0] at h
      exact (mmcsVerifyMulti_zero_or_one _ _ _ _ _ _).resolve_left hp0

/-! ## Batches -/

/-- The number of fixed rounds: `0` or `1`. -/
def prepCount : PreprocessedOpt → Nat
  | .noPreprocessed => 0
  | .somePreprocessed _ => 1

/-- The mirror's commitment of input batch `b`: main trace, stage 2, quotient, fixed trace. -/
def batchCap (a : PcsArgs) : Nat → DigestBytesList
  | 0 => a.s1c
  | 1 => a.s2c
  | 2 => a.qc
  | _ => a.prepCommit

/-- The tallest height of the fixed round. -/
def prepDepth (a : PcsArgs) : Nat :=
  heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)

/-- The mirror's heights of input batch `b`. -/
def batchHeights (a : PcsArgs) (b : Nat) : NatList :=
  if b < 3 then heightsAll a.logDegrees a.logBlowup
  else heightsPrep a.logDegrees a.logBlowup a.prepIndices

/-- The mirror's depth of the tree of input batch `b`. -/
def batchDepth (a : PcsArgs) (b : Nat) : Nat := if b < 3 then a.logGmax else prepDepth a

/-- The mirror's query indices into input batch `b`. -/
def batchIndices (a : PcsArgs) (b : Nat) : BitListList :=
  if b < 3 then a.indices else dropIndexBits a.indices (a.logGmax - prepDepth a)

theorem mirror_batch {a : PcsArgs} (h : a.Accepts) {b : Nat} (hb : b < 3 + prepCount a.prepOpt) :
    ∃ bo, (batchOpeningListToList a.opening.inputOpenings)[b]? = some bo ∧
      mmcsVerifyMulti (batchCap a b) bo.openedValues (batchHeights a b) (batchIndices a b)
        bo.openingProof (batchDepth a b) = 1 := by
  obtain ⟨boS1, boS2, boQ, io3, hio, h1, h2, h3, hnp, hsp⟩ := accepts_inputs h
  rw [hio]
  match b, hb with
  | 0, _ => exact ⟨boS1, by simp [batchOpeningListToList], h1⟩
  | 1, _ => exact ⟨boS2, by simp [batchOpeningListToList], h2⟩
  | 2, _ => exact ⟨boQ, by simp [batchOpeningListToList], h3⟩
  | b + 3, hb =>
    cases hpo : a.prepOpt with
    | noPreprocessed => rw [hpo] at hb; simp [prepCount] at hb
    | somePreprocessed r =>
      rw [hpo] at hb
      simp only [prepCount] at hb
      obtain ⟨boP, rfl, hP⟩ := hsp r hpo
      have hb0 : b = 0 := by omega
      subst hb0
      exact ⟨boP, by simp [batchOpeningListToList], hP⟩

/-! ## Runnable checks -/

/-- The layout of input batch `b`: CertiFRI's commitment is the mirror's cap, there is a matrix,
the heights of CertiFRI's matrices are the mirror's, the tallest is the mirror's depth, and every
opened row of CertiFRI's proof has the widths of the matrices and stays within BLAKE3's counter
range. -/
def batchLayoutOk (a : PcsArgs) (params : FriParams) (shape : ClaimShape) (b : Nat)
    (c : CommitmentOpening GoldilocksExt3 Digest) (o : BatchOpening Goldilocks (PrunedPaths Digest)) :
    Bool :=
  decide (batchCap a b = .cons (digestBytesOf c.commitment) .nil)
    && (batchDims params.logBlowup (shape.getD b [])).size != 0
    && (batchDims params.logBlowup (shape.getD b [])).toList.map (·.logHeight)
      == natListToList (batchHeights a b)
    && Merkle.maxLogHeight (batchDims params.logBlowup (shape.getD b [])).toList == batchDepth a b
    && o.openedValues.all fun r =>
      Merkle.widthsMatch (batchDims params.logBlowup (shape.getD b [])).toList r.toList
        && decide (8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)

/-- **The layout of the input batches**, a runnable check on the mirror's PCS arguments,
CertiFRI's claims and CertiFRI's proof: one claim per input batch of the mirror, CertiFRI's first
domain is `logGmax`, the fixed round is no taller, and every batch passes `batchLayoutOk`. -/
def inputLayoutOk (a : PcsArgs) (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    Bool :=
  claims.size == 3 + prepCount a.prepOpt
    && logMaxHeight params.logBlowup (claimShape claims) == a.logGmax
    && decide (prepDepth a ≤ a.logGmax)
    && (List.range claims.size).all fun b =>
      match claims[b]?, proof.inputOpenings[b]? with
      | some c, some o => batchLayoutOk a params (claimShape claims) b c o
      | _, _ => false

/-- The words of the mirror's opened rows are words of bytes. -/
def openedBytesOk (f : StarkWire.FriProof) : Bool :=
  (batchOpeningListToList f.inputOpenings).all fun o =>
    (u64List3ToList o.openedValues).all fun q =>
      (u64ListListToList q).all fun r => (u64ListToList r).all wordBytesOk

/-! ## Lists -/

theorem LRel.imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, LRel R as bs → (∀ a b, a ∈ as → R a b → S a b) → LRel S as bs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩, h =>
    ⟨h _ _ List.mem_cons_self h1, LRel.imp_mem h2 fun a b ha hr => h a b (List.mem_cons_of_mem _ ha) hr⟩

theorem LRel.getElem?_some {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, LRel R as bs → ∀ {i : Nat} {x : α}, as[i]? = some x →
      ∃ y, bs[i]? = some y ∧ R x y
  | [], [], _, _, _, h => by simp at h
  | _ :: _, y :: _, ⟨h1, _⟩, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨y, rfl, h1⟩
  | _ :: _, _ :: _, ⟨_, h2⟩, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact LRel.getElem?_some h2 h

theorem rowsRel_of_words2Rel {q : U64ListList} {r : Array (Array Goldilocks)}
    (hb : ∀ w ∈ u64ListListToList q, ∀ x ∈ u64ListToList w, ValidU64Bytes x)
    (h : Words2Rel q r) : RowsRel q r :=
  LRel.imp_mem h fun w _ hw hwr =>
    LRel.imp_mem hwr fun x _ hx hxy => ⟨hb w hw x hx, hxy⟩

theorem bitsToNum_bitListDrop :
    ∀ (k : Nat) (bits : BitList), ValidBits bits → bitsToNum (bitListDrop k bits) = bitsToNum bits >>> k
  | 0, bits, _ => by simp [bitListDrop]
  | k + 1, .nil, _ => by simp [bitListDrop, bitsToNum]
  | k + 1, .cons b rest, ⟨hb, hv⟩ => by
    simp only [bitListDrop]
    rw [bitsToNum_bitListDrop k rest hv, Nat.add_comm k 1, Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow (bitsToNum (.cons b rest)) 1]
    congr 1
    simp only [bitsToNum]
    rcases hb with rfl | rfl <;> omega

theorem lrel_dropIndexBits (k : Nat) :
    ∀ {L : Nat} (I : BitListList) (is : List Nat), ValidQueryIndices L I →
      LRel (fun bits i => bitsToNum bits = i) (bitListListToList I) is →
      LRel (fun bits i => bitsToNum bits = i >>> k) (bitListListToList (dropIndexBits I k)) is
  | _, .nil, [], _, _ => trivial
  | _, .nil, _ :: _, _, h => h.elim
  | _, .cons _ _, [], _, h => h.elim
  | _, .cons bits rest, i :: is, ⟨hv, _, hr⟩, ⟨h1, h2⟩ => by
    simp only [dropIndexBits, bitListListToList]
    exact ⟨by show bitsToNum (bitListDrop k bits) = i >>> k; rw [bitsToNum_bitListDrop k bits hv, h1], lrel_dropIndexBits k rest is hr h2⟩

/-! ## One batch -/

theorem batch_prunedMmcs {cap : DigestBytesList} {rows : U64List3} {lhs : NatList}
    {Ind : BitListList} {mproof : DigestBytesList} {L : Nat} {root : Digest}
    {dims : Array Dimensions} {chIdx : Array Nat} {nq k : Nat}
    {opened : Array (Array (Array Goldilocks))} {pp : PrunedPaths Digest}
    (hcap : CapRel cap root) (hl : HeightsRel lhs dims.toList) (hne : dims.size ≠ 0)
    (htop : Merkle.maxLogHeight dims.toList = L)
    (hI : LRel (fun bits i => bitsToNum bits = i >>> k) (bitListListToList Ind) chIdx.toList)
    (hnq : chIdx.size = nq)
    (hrows : LRel RowsRel (u64List3ToList rows) opened.toList)
    (hwidths : ∀ r ∈ opened.toList, Merkle.widthsMatch dims.toList r.toList = true)
    (hbound : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (hvIdx : ValidQueryIndices L Ind) (hpp : PathsRel mproof pp)
    (hok : mmcsVerifyMulti cap rows lhs Ind mproof L = 1) :
    (prunedMmcs v6Hasher).verifyMultiBatch root dims
      (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> k) opened pp = true := by
  refine mmcsVerifyMulti_prunedMmcs hcap hl hne htop ?_ hrows hwidths hbound hvIdx hpp hok
  have heq : (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> k).toList =
      chIdx.toList.map (· >>> k) := by
    subst hnq
    apply List.ext_getElem
    · simp
    · intro t h1 h2
      simp
  rw [heq]
  exact LRel.map_right (· >>> k) (fun _ _ h => h) hI

/-! ## `PcsInputAgree` -/

/-- **`PcsInputAgree` from the mirror.** For PCS arguments the mirror accepts and a CertiFRI proof
related to the mirror's (`FriRel`), with the same number of queries, the runnable checks
`inputLayoutOk` and `openedBytesOk` give `PcsInputAgree`. -/
theorem pcsInputAgree_of_checks {a : PcsArgs} (hacc : a.Accepts) {params : FriParams}
    {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    (hnq : params.numQueries = a.numQueries)
    (hlay : inputLayoutOk a params claims proof = true) (hbytes : openedBytesOk a.opening = true) :
    PcsInputAgree a params claims proof := by
  intro ch hag
  simp only [inputLayoutOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hlay
  obtain ⟨⟨⟨hsz, hn⟩, hprep⟩, hbat⟩ := hlay
  unfold inputChecks
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  have hb' : b < claims.size := by simpa [claimShape] using hb
  have hbc := hbat b hb'
  rcases hc : claims[b]? with _ | c
  · simp [hc] at hbc
  rcases ho : proof.inputOpenings[b]? with _ | o
  · simp [hc, ho] at hbc
  simp only [hc, ho] at hbc
  have hcm : (claims.map (·.commitment))[b]? = some c.commitment := by simp [hc]
  simp only [hcm]
  obtain ⟨bo, hbo, hmok⟩ := mirror_batch hacc (b := b) (by omega)
  obtain ⟨o', ho', hrel⟩ := LRel.getElem?_some hF.2.2.1 hbo
  rw [Array.getElem?_toList, ho] at ho'
  cases ho'
  simp only [batchLayoutOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    Array.all_eq_true_iff_forall_mem] at hbc
  obtain ⟨⟨⟨⟨hcap, hne⟩, hheights⟩, hdepth⟩, hrowsOk⟩ := hbc
  have hlen : ch.indices.size = params.numQueries := by
    have := hag.indices.length_eq
    rw [length_bitListListToList, PcsArgs.indices, bitListListLen_sampleQueryIndices] at this
    simp only [Array.length_toList] at this
    omega
  have hshift : logMaxHeight params.logBlowup (claimShape claims) -
      Merkle.maxLogHeight (batchDims params.logBlowup ((claimShape claims).getD b [])).toList =
      a.logGmax - batchDepth a b := by
    rw [hn, hdepth]
  rw [hshift]
  -- the mirror's rows are CertiFRI's
  have hrows : LRel RowsRel (u64List3ToList bo.openedValues) o.openedValues.toList := by
    have hbm : bo ∈ batchOpeningListToList a.opening.inputOpenings := List.mem_of_getElem? hbo
    simp only [openedBytesOk, List.all_eq_true] at hbytes
    exact LRel.imp_mem hrel.1 fun q r hq hqr => rowsRel_of_words2Rel
      (fun w hw x hx => validU64Bytes_of_wordBytesOk (hbytes bo hbm q hq w hw x hx)) hqr
  -- the indices
  have hI : LRel (fun bits i => bitsToNum bits = i >>> (a.logGmax - batchDepth a b))
      (bitListListToList (batchIndices a b)) ch.indices.toList := by
    by_cases hb3 : b < 3
    · simp only [batchIndices, batchDepth, hb3, ↓reduceIte, Nat.sub_self, Nat.shiftRight_zero]
      exact hag.indices
    · simp only [batchIndices, batchDepth, hb3, ↓reduceIte]
      exact lrel_dropIndexBits _ _ _ hag.valid hag.indices
  have hvIdx : ValidQueryIndices (batchDepth a b) (batchIndices a b) := by
    by_cases hb3 : b < 3
    · simp only [batchIndices, batchDepth, hb3, ↓reduceIte]
      exact hag.valid
    · simp only [batchIndices, batchDepth, hb3, ↓reduceIte]
      have := dropIndexBits_valid (a.logGmax - prepDepth a) a.indices hag.valid
      rwa [show a.logGmax - (a.logGmax - prepDepth a) = prepDepth a by omega] at this
  split
  · rename_i root opening hr hop
    have h2 : proof.inputOpenings[b]? = some opening := hop
    rw [ho] at h2
    cases h2
    cases hr
    exact batch_prunedMmcs hcap hheights.symm hne hdepth hI hlen hrows
      (fun r hr => (hrowsOk r (Array.mem_toList_iff.mp hr)).1)
      (fun r hr => (hrowsOk r (Array.mem_toList_iff.mp hr)).2) hvIdx hrel.2 hmok
  · rename_i hnot
    exact absurd ho (hnot _ _ rfl)

/-! ## Satisfiability of the runnable checks -/

/-- `exArgs` with the three trace commitments the cap of the default digest. -/
def exInputArgs : PcsArgs :=
  { exArgs with
    s1c := .cons (digestBytesOf default) .nil
    s2c := .cons (digestBytesOf default) .nil
    qc := .cons (digestBytesOf default) .nil }

/-- A CertiFRI proof with three input openings at no query. -/
def exInputProof : PcsProof where
  commitPhaseCommits := #[]
  commitPowWitnesses := #[]
  inputOpenings := #[⟨#[], ⟨#[]⟩⟩, ⟨#[], ⟨#[]⟩⟩, ⟨#[], ⟨#[]⟩⟩]
  commitPhaseOpenings := #[]
  finalPoly := #[]
  queryPowWitness := 0

/-- `inputLayoutOk` holds on claims laid out as the mirror's batches. -/
theorem inputLayoutOk_ex :
    inputLayoutOk exInputArgs { (default : FriParams) with logBlowup := 1 } exClaims exInputProof
      = true := by
  decide +kernel

/-- `openedBytesOk` holds on a proof with no input opening. -/
theorem openedBytesOk_ex : openedBytesOk (shapeProof 0 .nil (.cons extZero .nil)) = true := by
  decide

end WireBridge
