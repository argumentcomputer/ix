import IxCCAiur.Compression.WireBridge.Ood

/-! # The out-of-domain checks of a shard (`WireBridge.OodLoop`)

The mirror's `oodLoop` walks the active circuits of a shard with their log trace heights, lookup
sums and opened rows, consuming the opened fixed rows of the circuits with a fixed trace as it
goes; CertiFRI's `constraintsOk` checks `circuitOk` at every active position.

* `oodLoop_cons`: what `oodLoop` checks of its first circuit, and that it goes on with the rest.
* `prepRowsAt`: the fixed rows the loop hands its `j`-th circuit.
* `oodLoop_circuitOk`: if `oodLoop` accepts, `circuitOk` holds at every position of the loop,
  for related circuits, heights, sums and rows, and fixed rows related position by position.
* `constraintsOk_of_circuitOk`: `constraintsOk` is `circuitOk` at every active position.
* `constraintsOk_bridge`: the two together.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## One step of the loop -/

/-- The fixed-row state of the loop before its `j`-th circuit. -/
def prepOptAt : PreprocessedOpt → OptIdxList → Nat → PreprocessedOpt
  | p, _, 0 => p
  | p, .nil, _ + 1 => p
  | p, .cons pi rest, j + 1 => prepOptAt (oodPrepRows p pi).nextOpt rest j

/-- The `j`-th preprocessed index of a list. -/
def optIdxAt : OptIdxList → Nat → OptIdx
  | .nil, _ => .noIdx
  | .cons pi _, 0 => pi
  | .cons _ rest, j + 1 => optIdxAt rest j

/-- The fixed rows the loop hands its `j`-th circuit. -/
def prepRowsAt (prepOpt : PreprocessedOpt) (pis : OptIdxList) (j : Nat) : PrepRowsOut :=
  oodPrepRows (prepOptAt prepOpt pis j) (optIdxAt pis j)

private theorem ite_one {c : Prop} [Decidable c] {t : Nat} (h : (if c then 0 else t) = 1) :
    ¬ c ∧ t = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

/-- **One circuit of the loop**: the loop's lists hold an entry for it, its log height is below
`32`, its fixed rows are present when it has a fixed trace, its quotient row has `3 q` values, its
quotient identity holds, and the loop accepts the rest from the circuit's outgoing sum. -/
theorem oodLoop_cons {circ : StarkWire.SysCircuit} {rest : SysCircuitList} {pis : OptIdxList}
    {lds : NatList} {accs : ExtGlList} {s1 s2 : OpenedRound} {prepOpt : PreprocessedOpt}
    {q : OpenedRound} {accp lch fch alpha zeta : ExtGl}
    (h : oodLoop (.cons circ rest) pis lds accs s1 s2 prepOpt q accp lch fch alpha zeta = 1) :
    ∃ (pi : OptIdx) (piRest : OptIdxList) (ld : Nat) (ldRest : NatList) (naccp : ExtGl)
      (accRest : ExtGlList) (main mainNext : ExtGlList) (s1Rest : OpenedRound)
      (s2row s2next : ExtGlList) (s2Rest : OpenedRound) (qrow : ExtGlList) (qRest : OpenedRound),
      pis = .cons pi piRest ∧ lds = .cons ld ldRest ∧ accs = .cons naccp accRest ∧
      s1 = .cons (.cons main (.cons mainNext .nil)) s1Rest ∧
      s2 = .cons (.cons s2row (.cons s2next .nil)) s2Rest ∧ q = .cons (.cons qrow .nil) qRest ∧
      ld < 32 ∧ (oodPrepRows prepOpt pi).ok ≠ 0 ∧
      extGlListLen qrow = 3 * quotientDegreeOf circ.maxDegree ∧
      extEq (extMul (oodComposition circ.nodes circ.nodeCount circ.zeros circ.lookups
          circ.lookupGroupSize
          (oodCtx main mainNext (oodPrepRows prepOpt pi).prep (oodPrepRows prepOpt pi).prepNext
            s2row s2next lch fch accp naccp zeta ld)
          lch fch accp naccp alpha (glInv (glMul (glPow2 ld) (traceSelectors zeta ld).gen)))
          (traceSelectors zeta ld).invVan)
        (quotientEval (reconstructExtRowFuel (quotientDegreeOf circ.maxDegree) qrow)
          (traceSelectors zeta ld).zetaPowN extOne) = 1 ∧
      oodLoop rest piRest ldRest accRest s1Rest s2Rest (oodPrepRows prepOpt pi).nextOpt qRest
        naccp lch fch alpha zeta = 1 := by
  unfold oodLoop at h
  dsimp only at h
  split at h
  · rename_i pi piRest ld ldRest naccp accRest main mainNext s1Rest s2row s2next s2Rest qrow qRest
    obtain ⟨h32, h⟩ := ite_one h
    obtain ⟨hpr, h⟩ := ite_one h
    obtain ⟨-, h⟩ := ite_one h
    obtain ⟨-, h⟩ := ite_one h
    obtain ⟨-, h⟩ := ite_one h
    obtain ⟨-, h⟩ := ite_one h
    obtain ⟨-, h⟩ := ite_one h
    obtain ⟨hql, h⟩ := ite_one h
    obtain ⟨heq, h⟩ := ite_one h
    refine ⟨pi, piRest, ld, ldRest, naccp, accRest, main, mainNext, s1Rest, s2row, s2next, s2Rest,
      qrow, qRest, rfl, rfl, rfl, rfl, rfl, rfl, by omega, by simpa using hpr, ?_, ?_, h⟩
    · have : extGlListLen qrow = quotientDegreeOf circ.maxDegree +
          quotientDegreeOf circ.maxDegree + quotientDegreeOf circ.maxDegree := by
        simpa using hql
      omega
    · rcases extEq_zero_or_one (extMul (oodComposition circ.nodes circ.nodeCount circ.zeros
          circ.lookups circ.lookupGroupSize
          (oodCtx main mainNext (oodPrepRows prepOpt pi).prep (oodPrepRows prepOpt pi).prepNext
            s2row s2next lch fch accp naccp zeta ld)
          lch fch accp naccp alpha (glInv (glMul (glPow2 ld) (traceSelectors zeta ld).gen)))
          (traceSelectors zeta ld).invVan)
        (quotientEval (reconstructExtRowFuel (quotientDegreeOf circ.maxDegree) qrow)
          (traceSelectors zeta ld).zetaPowN extOne) with h0 | h1
      · exact absurd (by rw [beq_iff_eq]; exact h0) heq
      · exact h1
  · cases h

/-! ## Every position of the loop -/

theorem array_getD_eq_toList {α : Type} (a : Array α) (i : Nat) (d : α) :
    a.getD i d = a.toList.getD i d := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-- An entry of a list related to the drop of an array at `p`: the array's entry `p`. -/
theorem lrel_drop_cons {α β : Type} {R : α → β → Prop} {x : α} {xs : List α} {a : Array β}
    {p : Nat} (d : β) (h : LRel R (x :: xs) (a.toList.drop p)) :
    R x (a.getD p d) ∧ LRel R xs (a.toList.drop (p + 1)) := by
  cases hd : a.toList.drop p with
  | nil => rw [hd] at h; exact absurd h id
  | cons y ys =>
    rw [hd] at h
    obtain ⟨g0, g1⟩ := drop_eq_cons d hd
    rw [array_getD_eq_toList, g0, g1]
    exact h

theorem list_drop_cons {α β : Type} {R : α → β → Prop} {x : α} {xs : List α} {l : List β}
    {p : Nat} (d : β) (h : LRel R (x :: xs) (l.drop p)) :
    R x (l.getD p d) ∧ LRel R xs (l.drop (p + 1)) := by
  cases hd : l.drop p with
  | nil => rw [hd] at h; exact absurd h id
  | cons y ys =>
    rw [hd] at h
    obtain ⟨g0, g1⟩ := drop_eq_cons d hd
    rw [g0, g1]
    exact h

/-- Two opened rows related to an array of rows: the array's rows `0` and `1`. -/
theorem lookRel_two {r0 r1 : ExtGlList} {e : Array (Array GoldilocksExt3)}
    (h : ExtListListRel (.cons r0 (.cons r1 .nil)) e) :
    LookRel r0 (e.getD 0 #[]) ∧ LookRel r1 (e.getD 1 #[]) := by
  unfold ExtListListRel at h
  cases he : e.toList with
  | nil => rw [he] at h; exact absurd h id
  | cons a t =>
    cases t with
    | nil => rw [he] at h; exact absurd h.2 id
    | cons b t =>
      rw [he] at h
      rw [array_getD_eq_toList, array_getD_eq_toList, he]
      exact ⟨lookRel_of_extListRel h.1, lookRel_of_extListRel h.2.1⟩

/-- One opened row related to an array of rows: the array's row `0`. -/
theorem extListRel_one {r0 : ExtGlList} {e : Array (Array GoldilocksExt3)}
    (h : ExtListListRel (.cons r0 .nil) e) : ExtListRel r0 (e.getD 0 #[]) := by
  unfold ExtListListRel at h
  cases he : e.toList with
  | nil => rw [he] at h; exact absurd h id
  | cons a t =>
    rw [he] at h
    rw [array_getD_eq_toList, he]
    exact h.1

/-- **The loop's circuits**: if `oodLoop` accepts the circuits `cs`, started at position `p`
from the lookup sum `accp`, then `circuitOk` holds at every position `p + j` of the loop for
CertiFRI's circuits `kcs`, log heights `ldsA`, lookup sums `accsA` (entering position `0` with
`acc0`), opened rows `s1A`, `s2A`, `qA` and fixed rows `P`, when the mirror's lists are related to
the drops at `p` of CertiFRI's and the loop's fixed rows at every position to `P`. -/
theorem oodLoop_circuitOk (kcs : List KeyCircuit) (ldsA : Array Nat)
    (accsA : Array GoldilocksExt3) (s1A s2A qA : Array (Array (Array GoldilocksExt3)))
    (P : Nat → Array (Array GoldilocksExt3))
    {acc0 beta gamma alpha zeta : GoldilocksExt3} {lch fch alphaM zetaM : ExtGl}
    (hb : ExtRel lch beta) (hg : ExtRel fch gamma) (hal : ExtRel alphaM alpha)
    (hz : ExtRel zetaM zeta)
    (hK : ∀ kc ∈ kcs, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33) :
    ∀ (cs : SysCircuitList) (pis : OptIdxList) (lds : NatList) (accs : ExtGlList)
      (s1 s2 : OpenedRound) (prepOpt : PreprocessedOpt) (q : OpenedRound) (accp : ExtGl)
      (p : Nat),
      LRel CircuitRel (sysCircuitListToList cs) (kcs.drop p) →
      LRel Eq (natListToList lds) (ldsA.toList.drop p) →
      LRel ExtRel (extGlListToList accs) (accsA.toList.drop p) →
      LRel ExtListListRel (openedRoundToList s1) (s1A.toList.drop p) →
      LRel ExtListListRel (openedRoundToList s2) (s2A.toList.drop p) →
      LRel ExtListListRel (openedRoundToList q) (qA.toList.drop p) →
      toF3 accp = tm (if p = 0 then acc0 else accsA.getD (p - 1) 0) →
      (∀ j, j < (sysCircuitListToList cs).length → (prepRowsAt prepOpt pis j).ok ≠ 0 →
        LookRel (prepRowsAt prepOpt pis j).prep ((P (p + j)).getD 0 #[]) ∧
          LookRel (prepRowsAt prepOpt pis j).prepNext ((P (p + j)).getD 1 #[])) →
      oodLoop cs pis lds accs s1 s2 prepOpt q accp lch fch alphaM zetaM = 1 →
      ∀ j, j < (sysCircuitListToList cs).length →
        circuitOk (kcs.getD (p + j) default).toCircuit (ldsA.getD (p + j) 0) beta gamma
          (if p + j = 0 then acc0 else accsA.getD (p + j - 1) 0) (accsA.getD (p + j) 0) alpha
          zeta (P (p + j)) (s1A.getD (p + j) #[]) (s2A.getD (p + j) #[])
          ((qA.getD (p + j) #[]).getD 0 #[]) = true
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, j, hj => by
    simp [sysCircuitListToList] at hj
  | .cons circ rest, pis, lds, accs, s1, s2, prepOpt, q, accp, p, hc, hl, ha, hs1, hs2, hq, hap,
      hP, hok, j, hj => by
    obtain ⟨pi, piRest, ld, ldRest, naccp, accRest, main, mainNext, s1Rest, s2row, s2next, s2Rest,
      qrow, qRest, rfl, rfl, rfl, rfl, rfl, rfl, h32, hpr, hql, hid, hrest⟩ := oodLoop_cons hok
    obtain ⟨hc0, hcr⟩ := list_drop_cons default hc
    obtain ⟨hl0, hlr⟩ := lrel_drop_cons 0 hl
    obtain ⟨ha0, har⟩ := lrel_drop_cons 0 ha
    obtain ⟨hs10, hs1r⟩ := lrel_drop_cons #[] hs1
    obtain ⟨hs20, hs2r⟩ := lrel_drop_cons #[] hs2
    obtain ⟨hq0, hqr⟩ := lrel_drop_cons #[] hq
    cases j with
    | zero =>
      have hmem : kcs.getD p default ∈ kcs := by
        rw [List.getD_eq_getElem?_getD]
        have hp : p < kcs.length := by
          have := hc.length_eq
          simp only [sysCircuitListToList, List.length_cons, List.length_drop] at this
          omega
        rw [List.getElem?_eq_getElem hp, Option.getD_some]
        exact List.getElem_mem hp
      obtain ⟨he, hk1, hmd⟩ := hK _ hmem
      obtain ⟨hm0, hm1⟩ := lookRel_two hs10
      obtain ⟨hr0, hr1⟩ := lookRel_two hs20
      obtain ⟨hp0, hp1⟩ := hP 0 (by simp [sysCircuitListToList]) hpr
      simp only [Nat.add_zero]
      rw [← hl0]
      exact circuitOk_bridge hc0 he hk1 hmd (by omega) hb hg hap ha0 hal hz hm0 hm1 hp0 hp1 hr0 hr1
        (extListRel_one hq0) hql hid
    | succ j =>
      have ih := oodLoop_circuitOk kcs ldsA accsA s1A s2A qA P (acc0 := acc0) hb hg hal hz hK rest piRest ldRest
        accRest s1Rest s2Rest (oodPrepRows prepOpt pi).nextOpt qRest naccp (p + 1) hcr hlr har
        hs1r hs2r hqr (by simpa using toF3_of_extRel ha0)
        (fun j' hj' hok' => by
          have := hP (j' + 1) (by simp [sysCircuitListToList]; omega) hok'
          rwa [show p + (j' + 1) = p + 1 + j' by omega] at this)
        hrest j (by simpa [sysCircuitListToList] using hj)
      rwa [show p + (j + 1) = p + 1 + j by omega]

/-! ## `constraintsOk` -/

/-- **`constraintsOk` position by position**: it holds when `circuitOk` holds at every active
position. -/
theorem constraintsOk_of_circuitOk {IP CP : Type} {sys : System Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest IP CP} {beta gamma acc alpha zeta : GoldilocksExt3}
    (h : ∀ pos, pos < (activeIndices proof.active).length →
      circuitOk (sys.circuits.getD ((activeIndices proof.active).getD pos 0) default)
        (proof.logDegrees.getD pos 0) beta gamma
        (if pos = 0 then acc else proof.intermediateAccumulators.getD (pos - 1) 0)
        (proof.intermediateAccumulators.getD pos 0) alpha zeta
        (preprocessedRows sys proof ((activeIndices proof.active).getD pos 0))
        (proof.stage1Opened.getD pos #[]) (proof.stage2Opened.getD pos #[])
        ((proof.quotientOpened.getD pos #[]).getD 0 #[]) = true) :
    constraintsOk sys proof beta gamma acc alpha zeta = true := by
  unfold constraintsOk
  rw [List.all_eq_true]
  rintro ⟨ci, pos⟩ hmem
  have hget := List.mem_zipIdx_iff_getElem?.mp hmem
  have hpos : pos < (activeIndices proof.active).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hget
    cases hget
  have hci : (activeIndices proof.active).getD pos 0 = ci := by
    rw [List.getD_eq_getElem?_getD]
    simp only at hget
    rw [hget, Option.getD_some]
  have := h pos hpos
  rw [hci] at this
  exact this

/-- **The out-of-domain checks of a shard**: if the mirror's `oodLoop` accepts the active
circuits `cs` of a shard of CertiFRI's `proof`, CertiFRI's `constraintsOk` accepts it, for

* CertiFRI circuits `kcs` related to `cs`, whose `toCircuit` is the system's circuit at each
  active position, each with operations reading earlier nodes, a lookup group size at least `1`
  and a constraint degree at most `33`;
* the proof's log heights, outgoing lookup sums and opened rows related to the mirror's, and the
  lookup sum `acc` entering the shard to the mirror's `accp`;
* the fixed rows the loop hands each position related to CertiFRI's `preprocessedRows` of the
  active circuit there. -/
theorem constraintsOk_bridge {IP CP : Type} {sys : System Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest IP CP}
    {beta gamma acc alpha zeta : GoldilocksExt3} {lch fch alphaM zetaM accp : ExtGl}
    (hb : ExtRel lch beta) (hg : ExtRel fch gamma) (hal : ExtRel alphaM alpha)
    (hz : ExtRel zetaM zeta) (hacc : toF3 accp = tm acc)
    {cs : SysCircuitList} {kcs : List KeyCircuit} (hc : LRel CircuitRel (sysCircuitListToList cs) kcs)
    (hK : ∀ kc ∈ kcs, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hsel : ∀ pos, pos < (activeIndices proof.active).length →
      (kcs.getD pos default).toCircuit =
        sys.circuits.getD ((activeIndices proof.active).getD pos 0) default)
    (hlen : kcs.length = (activeIndices proof.active).length)
    {pis : OptIdxList} {lds : NatList} {accs : ExtGlList} {s1 s2 q : OpenedRound}
    {prepOpt : PreprocessedOpt}
    (hl : LRel Eq (natListToList lds) proof.logDegrees.toList)
    (ha : ExtListRel accs proof.intermediateAccumulators)
    (hs1 : RoundRel s1 proof.stage1Opened) (hs2 : RoundRel s2 proof.stage2Opened)
    (hq : RoundRel q proof.quotientOpened)
    (hP : ∀ j, j < (sysCircuitListToList cs).length → (prepRowsAt prepOpt pis j).ok ≠ 0 →
      LookRel (prepRowsAt prepOpt pis j).prep
          ((preprocessedRows sys proof ((activeIndices proof.active).getD j 0)).getD 0 #[]) ∧
        LookRel (prepRowsAt prepOpt pis j).prepNext
          ((preprocessedRows sys proof ((activeIndices proof.active).getD j 0)).getD 1 #[]))
    (hok : oodLoop cs pis lds accs s1 s2 prepOpt q accp lch fch alphaM zetaM = 1) :
    constraintsOk sys proof beta gamma acc alpha zeta = true := by
  refine constraintsOk_of_circuitOk fun pos hpos => ?_
  have hcl : pos < (sysCircuitListToList cs).length := by rw [hc.length_eq, hlen]; exact hpos
  have := oodLoop_circuitOk kcs proof.logDegrees proof.intermediateAccumulators
    proof.stage1Opened proof.stage2Opened proof.quotientOpened
    (fun j => preprocessedRows sys proof ((activeIndices proof.active).getD j 0))
    (acc0 := acc) hb hg hal hz hK cs pis lds accs s1 s2 prepOpt q accp 0
    (by simpa using hc) (by simpa using hl) (by simpa [ExtListRel] using ha)
    (by simpa [RoundRel] using hs1) (by simpa [RoundRel] using hs2) (by simpa [RoundRel] using hq)
    (by simpa using hacc) (by simpa using hP) hok pos hcl
  simp only [Nat.zero_add] at this
  rw [hsel pos hpos] at this
  exact this

end WireBridge
