import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterAggrExtract

/-! # Byte checks for the extracted aggregation graph

These checks apply to observations of a recursive extraction, including
the decoded private step at each aggregation node. They do not infer the
shape or height of an extraction from the public claim digest. -/

set_option autoImplicit false
namespace Refine.EndToEnd.CompiledIxVMAggrChecks

open Aiur Aiur.Generic
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Refine.EndToEnd.CompiledIxVMOuterExtract Refine.EndToEnd.CompiledIxVMAggrExtract
open Refine.EndToEnd.CompiledIxVMOuterAggrExtract
open StarkWire CompressWrapPure CompressWrapSpec AggregatePure AggregateSpec

private def oneCommit (k : Key) : Bool :=
  match k.preprocessedCommit with
  | some ⟨[_]⟩ => true
  | _ => false

private theorem oneCommit_spec {k : Key} (h : oneCommit k = true) :
    ∃ r, k.preprocessedCommit = some #[r] := by
  unfold oneCommit at h
  split at h
  · exact ⟨_, by assumption⟩
  · contradiction

/-- The two templates must remain distinct when their fixed commitments
are replaced by a common value. This prevents an IxVM key from also being
a member of the aggregate family, which takes precedence in familyIdx. -/
def checkKeys (kA kV : Key) : Bool :=
  oneCommit kA && oneCommit kV && kA.wireOk && kV.wireOk &&
    (keyWith kA default).check && (keyWith kV default).check &&
    ((encodeKey (keyWith kA default)).data != (encodeKey (keyWith kV default)).data)

variable {kA kV : Key} {idxA idxV : Nat} {n : ByteNode}

theorem aggr_of_key (pins : checkKeys kA kV = true)
    (key : n.1 = encodeKey kA) : IsAggrNode kA kV n := by
  simp only [checkKeys, Bool.and_eq_true] at pins
  obtain ⟨r, hr⟩ := oneCommit_spec pins.1.1.1.1.1.1
  exact (isAggrNode_of_eq_encodeKey hr key).1

theorem vm_of_key (pins : checkKeys kA kV = true)
    (key : n.1 = encodeKey kV) : IsVmNode kA kV n := by
  simp only [checkKeys, Bool.and_eq_true, bne_iff_ne] at pins
  obtain ⟨⟨⟨⟨⟨⟨_, v⟩, wa⟩, wv⟩, ca⟩, cv⟩, ne⟩ := pins
  obtain ⟨r, hr⟩ := oneCommit_spec v
  have he : n.1 = encodeKey (keyWith kV r) := by
    rw [VerifyBytesUnpinnedBase.keyWith_eq_self hr, key]
  have ha : ¬ ∃ d, n.1 = encodeKey (keyWith kA d) := by
    rintro ⟨d, hd⟩
    have eq := congrArg decodeKey (hd.symm.trans he)
    rw [VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec wa) ca,
        VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec wv) cv] at eq
    have bad := congrArg (fun k => (encodeKey (keyWith k default)).data) (Option.some.inj eq)
    exact ne bad
  unfold IsVmNode familyIdx
  split
  · contradiction
  split
  · rfl
  · exact False.elim (by apply ‹¬ ∃ d, n.1 = encodeKey (keyWith kV d)›; exact ⟨r, he⟩)

private def checkSlot (kA kV : Key) (kind : Nat) (w : ChildProofWitness) : Bool :=
  (childNode w).1.data == (encodeKey (if kind = 1 then kA else kV)).data

private theorem checkSlot_spec {kind : Nat} {w : ChildProofWitness}
    (pins : checkKeys kA kV = true) (h : checkSlot kA kV kind w = true) :
    SlotKey kA kV kind w := by
  unfold checkSlot at h
  unfold SlotKey
  split
  · next hk => rw [ite_eq_left hk] at h; exact aggr_of_key pins (ByteArray.ext (eq_of_beq h))
  · next hk => rw [ite_eq_right hk] at h; exact vm_of_key pins (ByteArray.ext (eq_of_beq h))

/-- Range proofs and external proofs have different knowledge requirements.
Reject these shapes at every local execution where the check is applied. -/
def checkStep (kA kV : Key) (idxA idxV : Nat) (ad : Digest32Words)
    (s : AggrStepWitness) : Bool :=
  let ap := (parseAllowedBlob ad s.allowedBytes).val
  decide (s.shape < 10 ∨ (13 ≤ s.shape ∧ s.shape ≤ 16) ∨ s.shape = 18) &&
    ap.aggrIdx == idxA && ap.verifyIdx == idxV &&
    checkSlot kA kV (stepHasRecChild0 s) s.child0 &&
    (decide (s.shape < 2) || checkSlot kA kV (stepHasRecChild1 s) s.child1)

theorem checkStep_spec {ad : Digest32Words} {s : AggrStepWitness}
    (pins : checkKeys kA kV = true) (h : checkStep kA kV idxA idxV ad s = true) :
    KeyChecks kA kV idxA idxV ad s := by
  simp only [checkStep, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨whole, ha⟩, hv⟩, left⟩, right⟩ := h
  exact ⟨whole, ha, hv, checkSlot_spec pins left,
    fun hr => checkSlot_spec pins (right.resolve_left (Nat.not_lt.mpr hr))⟩

/-- Follow every child index. A branch terminating early contributes no
paths of the requested length. At the cutoff a live child must be IxVM. -/
def checkFrontier (vkV : ByteArray) (children : ByteNode → List ByteNode) :
    Nat → ByteNode → Bool
  | 0, n => n.1.data == vkV.data
  | d+1, n => (children n).all (checkFrontier vkV children d)

theorem complete_of_frontier {ch : Log ByteAns → ByteNode → List ByteNode}
    {l : Log ByteAns} {d : Nat} (pins : checkKeys kA kV = true)
    (h : checkFrontier (encodeKey kV) (ch l) d n = true) : Complete kA kV ch l n d := by
  intro p m hp hm
  induction p generalizing n d with
  | nil =>
    cases hp
    cases hm
    exact vm_of_key pins (ByteArray.ext (eq_of_beq h))
  | cons i p ih =>
    rw [List.length_cons] at hp
    cases hp
    rw [nodeAt] at hm
    split at hm
    · next b hb =>
      rw [checkFrontier] at h
      exact ih (List.all_eq_true.mp h b (List.mem_of_getElem? hb)) rfl hm
    · contradiction

open Refine.EndToEnd.CompiledIxVMAggrE2E

/-- Each observation is an actual private envelope, indexed by the public
node to which its execution was bound. The slots determine the child map. -/
def children (read : ByteNode → Option AggrStepWitness) (_ : Log ByteAns)
    (n : ByteNode) : List ByteNode :=
  match read n with
  | some s => slotNodes s
  | none => []

/-- Check every reachable step, rejecting unobserved aggregate nodes.
At every leaf the complete key bytes must match the pinned IxVM key. -/
def checkGraph (kA kV : Key) (idxA idxV : Nat) (ad : Digest32Words)
    (read : ByteNode → Option AggrStepWitness) : Nat → ByteNode → Bool
  | 0, n => (read n).isNone && n.1.data == (encodeKey kV).data
  | d+1, n =>
    match read n with
    | none => n.1.data == (encodeKey kV).data
    | some s => n.1.data == (encodeKey kA).data &&
        checkStep kA kV idxA idxV ad s &&
        (slotNodes s).all (checkGraph kA kV idxA idxV ad read d)

variable {ad : Digest32Words} {read : ByteNode → Option AggrStepWitness}
  {l : Log ByteAns} {d : Nat}

private theorem graph_frontier (h : checkGraph kA kV idxA idxV ad read d n = true) :
    checkFrontier (encodeKey kV) (children read l) d n = true := by
  induction d generalizing n with
  | zero => exact (Bool.and_eq_true_iff.mp h).2
  | succ d ih =>
    rw [checkGraph] at h
    rw [checkFrontier, children]
    cases hr : read n with
    | none => rfl
    | some s =>
      rw [hr] at h
      exact List.all_eq_true.mpr fun m hm =>
        ih (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 m hm)

private theorem graph_step (pins : checkKeys kA kV = true)
    (h : checkGraph kA kV idxA idxV ad read d n = true)
    {p : List Nat} {m : ByteNode} (hp : p.length < d) (hm : nodeAt (children read) l n p = some m)
    (ha : IsAggrNode kA kV m) :
    ∃ s, read m = some s ∧ KeyChecks kA kV idxA idxV ad s := by
  induction d generalizing n p with
  | zero => omega
  | succ d ih =>
    rw [checkGraph] at h
    cases hr : read n with
    | none =>
      rw [hr] at h
      cases p with
      | nil =>
        cases hm
        cases ha.symm.trans (vm_of_key pins (ByteArray.ext (eq_of_beq h)))
      | cons i p => simp [nodeAt, children, hr] at hm
    | some s =>
      rw [hr] at h
      simp only [Bool.and_eq_true] at h
      cases p with
      | nil =>
        cases hm
        exact ⟨s, hr, checkStep_spec pins h.1.2⟩
      | cons i p =>
        simp only [nodeAt, children, hr] at hm
        split at hm
        · next b hb =>
          exact ih (List.all_eq_true.mp h.2 b (List.mem_of_getElem? hb)) (by simpa using hp) hm
        · contradiction

/-- A checked graph of local executions yields the claimed tree with the
actual leaf paths. The private inputs still have to be extracted from the
compiled execution. Neither tree acceptance nor semantic validity of the
children is assumed. -/
theorem extract_of_checks {source : Generic.Source Fp} {entry : String}
    (pins : checkKeys kA kV = true) (root : n.1 = encodeKey kA)
    (h : checkGraph kA kV idxA idxV ad read d n = true)
    (exec : ∀ m s, read m = some s → ∃ od, LocalExecution source entry idxA m ad od s)
    (log : Log ByteAns) :
    ∃ od t, BoundClaim idxA n ad od ∧ verifyAggregateRoot ad od t = 1 ∧
      SubtreesAccepted ad t ∧ PcdAggrTreeLeavesInPcd8 kA kV idxV (children read) n d log ad t := by
  have ha := aggr_of_key pins root
  have hd : Complete kA kV (children read) log n d :=
    complete_of_frontier pins (graph_frontier h)
  have pos : 0 < d := by
    by_contra hn
    cases ha.symm.trans (hd [] n (by simp; omega) rfl)
  obtain ⟨s, hs, _⟩ := graph_step (l := log) (p := []) pins h pos rfl ha
  obtain ⟨od, he⟩ := exec n s hs
  have hwit : ∀ p m, p.length < d → nodeAt (children read) log n p = some m →
      IsAggrNode kA kV m → Witnessed source entry kA kV idxA idxV m (children read log m) := by
    intro p m hp hm hag
    obtain ⟨step, hr, keys⟩ := graph_step pins h hp hm hag
    obtain ⟨out, ev⟩ := exec m step hr
    exact ⟨ad, out, step, ev, layout_of_accepted ev.step.2 keys, by simp [children, hr]⟩
  obtain ⟨t, ht, hleaves⟩ := CompiledIxVMAggrExtract.extract ha he.step.1 hwit hd
  exact ⟨od, t, he.step.1, ht, subtrees_of_verify ht, hleaves⟩

open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark

universe u

/-- Apply the finite frontier check to the actual child list in the
single-outer-proof result. This consumes the completion implication and
returns a checked tree with all of its IxVM leaf conclusions. -/
theorem outer_of_frontier {LeafConcl : Ix.Cert.IxVMBridge.Digest8 → Prop}
    {pre : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {Valid : Log ByteAns → OuterExtractNode → Prop}
    {ch : Log ByteAns → OuterExtractNode → List OuterExtractNode}
    {ko : Digest} {cp : ByteArray × ByteArray}
    (result : CompiledIxVMOuterAggrExtract.Result LeafConcl pre kA kV idxA idxV Valid ch ko cp d l)
    (pins : checkKeys kA kV = true)
    (observed : ch l (.outer ko cp) = [.inner n]) (root : n.1 = encodeKey kA)
    (h : checkFrontier (encodeKey kV) (projectInnerCh ch l) d n = true) :
    OuterCompactStepWitnessed pre cp n ∧
      Extracted LeafConcl kA kV idxA idxV (projectInnerCh ch) l n d := by
  obtain ⟨m, hm, _, hw, he⟩ := result
  cases hm.symm.trans observed
  exact ⟨hw, (he (aggr_of_key pins root)).2 (complete_of_frontier pins h)⟩

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract_of_checks

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outer_of_frontier

end Refine.EndToEnd.CompiledIxVMAggrChecks
