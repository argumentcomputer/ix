import Ix.Cert.Whir.SingleDigestBatch
import CryptixProofs.CertiFRI.P3.CommitOutputsMulti

/-! # The actual openings checked by the direct multi-arity verifier

Recover the pruned paths on the exact shifted input indices and folding
round indices. The latter open the very rows computed by the fold chain.
For hiding proofs this also recovers the salt lookup at each height.
No new transcript, path, or database witness is an input.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Direct

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5 Digest64 PrunedPaths prunedMmcs
  prunedMmcs_accepts restorePaths)
open Cryptix.CertiFRI.P3.CommitOutputs (IsHashOutput isHashOutput_of_verifyOpenings)
open Cryptix.Merkle.Blake2b8Way (Salt64)

namespace Openings

abbrev Rows (T : Type) := Array (Array (Array T))

/-- A nonempty opening yields the actual restored paths and a successful
Merkle verification. The root is a leaf or node hash under this hasher. -/
def Pruned {T : Type} (hasher : MerkleHasher T Digest64) (root : Digest64)
    (dims : Array Dimensions) (indices : Array Nat) (rows : Rows T)
    (proof : PrunedPaths Digest64) : Prop :=
  IsHashOutput hasher root ∧
  ∃ paths, restorePaths hasher dims indices rows proof = some paths ∧
    Merkle.verifyOpenings hasher root dims indices rows paths = true

theorem pruned {T : Type} {hasher : MerkleHasher T Digest64} {root : Digest64}
    {dims : Array Dimensions} {indices : Array Nat} {rows : Rows T}
    {proof : PrunedPaths Digest64} (pos : 0 < indices.size)
    (ok : (prunedMmcs hasher).verifyMultiBatch root dims indices rows proof = true) :
    Pruned hasher root dims indices rows proof := by
  obtain ⟨paths, restored, verified⟩ := prunedMmcs_accepts ok
  exact ⟨isHashOutput_of_verifyOpenings verified pos, paths, restored, verified⟩

/-- All query positions have a verified path for the opened row. -/
theorem Pruned.at_query {T : Type} {hasher : MerkleHasher T Digest64} {root : Digest64}
    {dims : Array Dimensions} {indices : Array Nat} {rows : Rows T}
    {proof : PrunedPaths Digest64} (opened : Pruned hasher root dims indices rows proof)
    (i : Nat) (hi : i < indices.size) :
    ∃ values path, rows[i]? = some values ∧
      Merkle.verifyOpening hasher root dims indices[i] values path = true := by
  obtain ⟨_, _, _, verified⟩ := opened
  have sz : rows.size = indices.size := by
    simp only [Merkle.verifyOpenings, Bool.and_eq_true, beq_iff_eq] at verified
    exact verified.1.1
  have hr := Array.getElem?_eq_getElem (show i < rows.size by rw [sz]; exact hi)
  obtain ⟨path, check⟩ := Merkle.verifyOpenings_query verified (Array.getElem?_eq_getElem hi) hr
  exact ⟨_, path, hr, check⟩

/-- A hiding proof opens the original rows followed by one salt column
per height group. The row selection uses the same indices and supplied salts. -/
def Salted {T : Type} (hasher : MerkleHasher (T ⊕ Salt64) Digest64) (root : Digest64)
    (dims : Array Dimensions) (indices : Array Nat) (rows : Rows T)
    (proof : HiddenPath) : Prop :=
  let groups := saltGroups dims.toList
  let saltDims := (groups.map fun h => (⟨1,h⟩ : Dimensions)).toArray
  rows.size = indices.size ∧ (∀ row ∈ rows, row.size = dims.size) ∧
  proof.salts.size = groups.length ∧
  (∀ hg ∈ groups.zipIdx, (proof.salts.getD hg.2 #[]).size =
    (saltNodes (Merkle.maxLogHeight dims.toList - hg.1) indices).length) ∧
  ∃ extended : List (Array (Array (T ⊕ Salt64))),
    (indices.toList.zip rows.toList).mapM (fun (index, row) =>
      (saltRowsAt dims.toList proof.salts indices index).map fun salts =>
        row.map (·.map Sum.inl) ++ salts.toArray) = some extended ∧
    Pruned hasher root (dims ++ saltDims) indices extended.toArray proof.pruned

theorem salted {T : Type} {hasher : MerkleHasher (T ⊕ Salt64) Digest64} {root : Digest64}
    {dims : Array Dimensions} {indices : Array Nat} {rows : Rows T}
    {proof : HiddenPath} (pos : 0 < indices.size)
    (ok : (hidingMmcs (prunedMmcs hasher)).verifyMultiBatch root dims indices rows proof = true) :
    Salted hasher root dims indices rows proof := by
  have nonempty : indices.isEmpty = false := by simp [Array.isEmpty, Nat.ne_of_gt pos]
  simp only [hidingMmcs, Bool.and_eq_true, beq_iff_eq, nonempty, Bool.false_eq_true,
    ↓reduceIte, Array.all_eq_true_iff_forall_mem, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨size, widths⟩, groups⟩, counts⟩, opened⟩ := ok
  split at opened
  · exact ⟨size, widths, groups, counts, _, ‹_›, pruned pos opened⟩
  · cases opened

abbrev Claims := Array (CommitmentOpening GoldilocksExt5 Digest64)

abbrev Evidence {T : Type} (M : Mmcs T Digest64) :=
  Digest64 → Array Dimensions → Array Nat → Rows T → M.MultiProof → Prop

private def Extracts {T : Type} (M : Mmcs T Digest64) (E : Evidence M) : Prop :=
  ∀ {root dims indices rows proof}, 0 < Array.size indices →
    M.verifyMultiBatch root dims indices rows proof = true →
      E root dims indices rows proof

/-- The verifier reduces each index to the tallest matrix in that batch. -/
def Inputs {M : Mmcs Goldilocks Digest64} (E : Evidence M) (params : FriParams)
    (claims : Claims) (proofs : Array (BatchOpening Goldilocks M.MultiProof))
    (indices : Array Nat) : Prop :=
  let shape := claimShape claims
  let n := logMaxHeight params.logBlowup shape
  ∀ b (hb : b < claims.size), ∃ op, proofs[b]? = some op ∧
    (let dims := batchDims params.logBlowup (shape.getD b [])
     E claims[b].commitment dims
       (Array.ofFn (n := params.numQueries) fun t =>
         indices.getD t.val 0 >>> (n - Merkle.maxLogHeight dims.toList))
       op.openedValues op.openingProof)

private theorem input_openings {M : Mmcs Goldilocks Digest64} {E : Evidence M}
    {params : FriParams} {claims : Claims} {proofs : Array (BatchOpening Goldilocks M.MultiProof)}
    {indices : Array Nat} (extract : Extracts M E) (pos : 0 < params.numQueries)
    (h : inputChecks M params (claimShape claims) (claims.map (·.commitment)) proofs indices = true) :
    Inputs (M := M) E params claims proofs indices := by
  intro b hb
  simp only [inputChecks, List.all_eq_true, List.mem_range] at h
  have check := h b (by simp [claimShape, hb])
  have commit : (claims.map (·.commitment))[b]? = some claims[b].commitment := by simp [hb]
  cases opt : proofs[b]? with
  | none => simp [opt] at check
  | some op =>
    simp only [commit, opt] at check
    exact ⟨op, rfl, extract (by simp [pos]) check⟩

/-- Every round opens the rows produced by the query computation, at
indices shifted by the cumulative log arity, including the current fold. -/
def Rounds {M : Mmcs GoldilocksExt5 Digest64} (E : Evidence M) (q n : Nat)
    (arities : List Nat) (commits : Array Digest64)
    (steps : Array (CommitPhaseStep GoldilocksExt5 M.MultiProof)) (indices : Array Nat)
    (rows : Array (List (Array GoldilocksExt5))) : Prop :=
  ∀ i, i < arities.length →
    ∃ root op, commits[i]? = some root ∧ steps[i]? = some op ∧
      (let offset := cumLogArity arities (i+1)
       E root #[⟨2 ^ arities.getD i 1, n - offset⟩]
         (Array.ofFn (n := q) fun t => indices.getD t.val 0 >>> offset)
         (Array.ofFn (n := q) fun t => #[(rows.getD t.val []).getD i #[]])
         op.openingProof)

private theorem round_openings {M : Mmcs GoldilocksExt5 Digest64} {E : Evidence M}
    {q n : Nat} {arities : List Nat} {commits : Array Digest64}
    {steps : Array (CommitPhaseStep GoldilocksExt5 M.MultiProof)} {indices : Array Nat}
    {rows : Array (List (Array GoldilocksExt5))}
    (extract : Extracts M E) (pos : 0 < q)
    (h : commitChecksMulti M q n arities commits steps indices rows = true) :
    Rounds (M := M) E q n arities commits steps indices rows := by
  intro i hi
  simp only [commitChecksMulti, List.all_eq_true, List.mem_range] at h
  have check := h i hi
  cases hc : commits[i]? with
  | none => simp [hc] at check
  | some root =>
    cases ho : steps[i]? with
    | none => simp [hc, ho] at check
    | some op =>
      simp only [hc, ho] at check
      exact ⟨root, op, rfl, rfl, extract (by simp [pos]) check⟩

/-- The query data and opening equations produced by the actual
multi-arity call. Neither the transcript nor the fold rows can be
chosen separately from the accepted proof. -/
def Tensor {S : Type} (I : Mmcs Goldilocks Digest64) (F : Mmcs GoldilocksExt5 Digest64)
    (base : Evidence I) (ext : Evidence F)
    (chal : Challenger S Goldilocks GoldilocksExt5 Digest64) (s : S)
    (p : FriParams) (claims : Claims)
    (proof : FriProof Goldilocks GoldilocksExt5 Digest64 I.MultiProof F.MultiProof) : Prop :=
  let shape := claimShape claims
  let arities := scheduleOfShape p shape
  let points := claimPoints claims
  let values := claimValues claims
  let ch := transcriptFromTensorMulti chal s p shape arities values proof
  let n := logMaxHeight p.logBlowup shape
  let levels := Array.ofFn (n := arities.length + 1) fun r =>
    levelOpenings p.logBlowup shape n (cumLogArity arities r.val)
  let results := Array.ofFn (n := p.numQueries) fun t =>
    checkQueryTensorMulti (F := Goldilocks) p shape arities (fun r => levels.getD r [])
      points values proof ch t.val (ch.indices.getD t.val 0)
  widthsUniform claims = true ∧
  shapeOkMultiArity arities p shape (claims.map (·.commitment)) points values proof = true ∧
  0 < p.numQueries ∧ ch.powOk = true ∧ ch.indices.size = p.numQueries ∧
  (∀ t, t < p.numQueries → ch.indices.getD t 0 < 2 ^ n) ∧
  Inputs (M := I) base p claims proof.inputOpenings ch.indices ∧
  (∀ result ∈ results, result.ok = true) ∧
  Rounds (M := F) ext p.numQueries n arities proof.commitPhaseCommits
    proof.commitPhaseOpenings ch.indices (results.map (·.rows))

private theorem tensor {S : Type} {I : Mmcs Goldilocks Digest64}
    {F : Mmcs GoldilocksExt5 Digest64} {base : Evidence I} {ext : Evidence F}
    {chal : Challenger S Goldilocks GoldilocksExt5 Digest64} {s : S}
    {p : FriParams} {claims : Claims}
    {proof : FriProof Goldilocks GoldilocksExt5 Digest64 I.MultiProof F.MultiProof}
    (ib : Extracts I base) (fb : Extracts F ext)
    (ok : verifyClaimsFromTensorMultiArity I F chal s p claims proof = true) :
    Tensor I F base ext chal s p claims proof := by
  simp only [verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule, Bool.and_eq_true] at ok
  obtain ⟨width, shape, valid⟩ := ok
  have pos : 0 < p.numQueries := by
    by_contra low
    have zero : p.numQueries = 0 := Nat.eq_zero_of_not_pos low
    simp [shapeOkMultiArity, zero] at shape
  simp only [verifyWithTensorMulti, Bool.and_eq_true, beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨⟨pow, count⟩, range⟩, inputs⟩, results⟩, rounds⟩ := valid
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at range
  exact ⟨width, shape, pos, pow, count, range, input_openings ib pos inputs,
    Array.all_eq_true_iff_forall_mem.mp results, round_openings fb pos rounds⟩

/-- Each input commitment and every FRI round commitment has a hash
preimage in the same row hasher as the corresponding verified path. -/
def Roots {T U P Q : Type} (ih : MerkleHasher T Digest64) (fh : MerkleHasher U Digest64)
    (claims : Claims) (proof : FriProof Goldilocks GoldilocksExt5 Digest64 P Q) : Prop :=
  (∀ b (hb : b < claims.size), IsHashOutput ih claims[b].commitment) ∧
  (∀ r (hr : r < proof.commitPhaseCommits.size), IsHashOutput fh proof.commitPhaseCommits[r])

private theorem outputs {T U S : Type} {I : Mmcs Goldilocks Digest64} {F : Mmcs GoldilocksExt5 Digest64}
    {ih : MerkleHasher T Digest64} {fh : MerkleHasher U Digest64}
    {base : Evidence I} {ext : Evidence F}
    {chal : Challenger S Goldilocks GoldilocksExt5 Digest64} {s : S}
    {p : FriParams} {claims : Claims}
    {proof : FriProof Goldilocks GoldilocksExt5 Digest64 I.MultiProof F.MultiProof}
    (input : ∀ {r d i ws op}, base r d i ws op → IsHashOutput ih r)
    (fold : ∀ {r d i ws op}, ext r d i ws op → IsHashOutput fh r)
    (h : Tensor I F base ext chal s p claims proof) : Roots ih fh claims proof := by
  obtain ⟨_, shape, _, _, _, _, inputs, _, rounds⟩ := h
  constructor
  · intro b hb
    obtain ⟨_, _, ok⟩ := inputs b hb
    exact input ok
  · intro r hr
    have count : proof.commitPhaseCommits.size =
        (scheduleOfShape p (claimShape claims)).length := by
      simp only [shapeOkMultiArity, Bool.and_eq_true, beq_iff_eq] at shape
      exact shape.1.1.1.1.1.1.2
    obtain ⟨root, _, found, _, ok⟩ := rounds r (hr.trans_eq count)
    rw [Array.getElem?_eq_getElem hr, Option.some.injEq] at found
    rw [found]
    exact fold ok

section Transparent

variable {S : Type} {ih : MerkleHasher Goldilocks Digest64}
  {fh : MerkleHasher GoldilocksExt5 Digest64}
  {chal : Challenger S Goldilocks GoldilocksExt5 Digest64} {s : S}
  {p : FriParams} {claims : Claims}
  {proof : FriProof Goldilocks GoldilocksExt5 Digest64 TransparentPath TransparentPath}

theorem transparent
    (ok : verifyClaimsFromTensorMultiArity (prunedMmcs ih) (prunedMmcs fh)
      chal s p claims proof = true) :
    Tensor (prunedMmcs ih) (prunedMmcs fh) (Pruned ih) (Pruned fh) chal s p claims proof ∧
    Roots ih fh claims proof := by
  have trace := tensor (base := Pruned ih) (ext := Pruned fh)
    (fun pos check => pruned pos check) (fun pos check => pruned pos check) ok
  exact ⟨trace, outputs (fun h => h.1) (fun h => h.1) trace⟩

end Transparent

section Hiding

variable {S : Type} {ih : MerkleHasher (Goldilocks ⊕ Salt64) Digest64}
  {fh : MerkleHasher (GoldilocksExt5 ⊕ Salt64) Digest64}
  {chal : Challenger S Goldilocks GoldilocksExt5 Digest64} {s : S}
  {p : FriParams} {claims : Claims}
  {proof : FriProof Goldilocks GoldilocksExt5 Digest64 HiddenPath HiddenPath}

private theorem Salted.output {T : Type} {hasher : MerkleHasher (T ⊕ Salt64) Digest64}
    {root : Digest64} {dims : Array Dimensions} {indices : Array Nat} {rows : Rows T}
    {path : HiddenPath} (h : Salted hasher root dims indices rows path) : IsHashOutput hasher root := by
  obtain ⟨_, _, _, _, _, _, opened⟩ := h
  exact opened.1

theorem hiding_tensor
    (ok : verifyClaimsFromTensorMultiArity (hidingMmcs (prunedMmcs ih))
      (hidingMmcs (prunedMmcs fh)) chal s p claims proof = true) :
    Tensor (hidingMmcs (prunedMmcs ih)) (hidingMmcs (prunedMmcs fh))
      (Salted ih) (Salted fh) chal s p claims proof ∧
    Roots ih fh claims proof := by
  have trace := tensor (base := Salted ih) (ext := Salted fh)
    (fun pos check => salted pos check) (fun pos check => salted pos check) ok
  exact ⟨trace, outputs (fun h => h.output) (fun h => h.output) trace⟩

end Hiding

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.Openings.pruned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pruned

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.Openings.Pruned.at_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pruned.at_query

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.Openings.salted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms salted

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.Openings.transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transparent

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.Openings.hiding_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hiding_tensor

end Openings
end Ix.Cert.Whir.SingleDigest.Direct
