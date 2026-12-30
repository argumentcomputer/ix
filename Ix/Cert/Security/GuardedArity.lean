import Ix.Cert.Security.LookupWidths
import Ix.Cert.Security.GuardedCounts

/-! # Raw integer balance for messages of a separated width

For a mixed-width key, check that every lookup has at most `cut` words or
exactly `width` words. Check the public claims and messages separately.
A nonzero word beyond the cutoff forces the complete width, even if several
more words are zero. Equal fingerprints then imply equal original lists.
The filtered subledger retains the original messages on both sides. -/

namespace Ix.Cert.Security

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.ByteLinkPinned
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.BatchLogDeg23

/-- Public data can introduce further widths, independently of the key. -/
def publicWidthsOk (pre : BatchPreamble Goldilocks Digest) (cut width : ℕ) : Bool :=
  pre.headers.all (fun h => h.claims.all fun a => decide (a.size ≤ cut ∨ a.size = width)) &&
    pre.messages.all fun m => decide (m.args.size ≤ cut ∨ m.args.size = width)

/-- Select a subledger by the last nonzero word. No word is removed. -/
def aboveCut {α : Type} (cut : ℕ) (xs : List (α × List Fp3Model)) :=
  xs.filter fun t => decide (cut < (trimZeros t.2).length)

private theorem trim_length_le (m : List Fp3Model) : (trimZeros m).length ≤ m.length := by
  induction m with
  | nil => simp [trimZeros]
  | cons x m ih =>
    rw [trimZeros]
    split <;> simp [ih]

/-- The cutoff counts words starting at one, while list indices start at
zero. The field element at the final position may itself be zero. -/
theorem mem_aboveCut {α : Type} {cut : ℕ} {xs : List (α × List Fp3Model)}
    {s : α × List Fp3Model} :
    s ∈ aboveCut cut xs ↔ s ∈ xs ∧ ∃ i, cut ≤ i ∧ s.2.getD i 0 ≠ 0 := by
  simp only [aboveCut, List.mem_filter, decide_eq_true_eq]
  apply and_congr_right
  intro _
  have he (i : ℕ) : (trimZeros s.2).getD i 0 = s.2.getD i 0 :=
    getD_eq_of_hornerPoly_eq (hornerPoly_trimZeros s.2) i
  constructor
  · intro h
    by_contra! hn
    have hshort : trimZeros s.2 = trimZeros (s.2.take cut) := by
      apply trimZeros_eq_of_getD_eq
      intro i
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
      split
      · rfl
      · next hi =>
        simpa only [List.getD_eq_getElem?_getD, Option.getD_none] using hn i (by omega)
    rw [hshort] at h
    exact not_le.mpr h ((trim_length_le _).trans (List.length_take_le ..))
  · rintro ⟨i, hi, hn⟩
    by_contra! h
    apply hn
    rw [← he, List.getD_eq_getElem?_getD, List.getElem?_eq_none (h.trans hi)]
    rfl

private theorem aboveCut_balance {S : List (ℤ × List Fp3Model)}
    {T : List (Fp3Model × List Fp3Model)} (cut : ℕ) (h : TableBalanceBy trimZeros S T) :
    TableBalanceBy trimZeros (aboveCut cut S) (aboveCut cut T) := by
  classical
  have hf {α : Type} (xs : List (α × List Fp3Model)) (m : List Fp3Model) :
      (aboveCut cut xs).filter (fun t => @decide (trimZeros t.2 = m) (Classical.propDecidable _)) =
        if cut < m.length then
          xs.filter (fun t => @decide (trimZeros t.2 = m) (Classical.propDecidable _))
        else [] := by
    rw [aboveCut, List.filter_filter]
    split
    · next ht =>
      apply List.filter_congr
      intro t _
      by_cases he : trimZeros t.2 = m <;> simp [he, ht]
    · next ht =>
      apply List.filter_eq_nil_iff.mpr
      intro t _
      by_cases he : trimZeros t.2 = m <;> simp [he, ht]
  refine ⟨fun m hm => ?_, fun m => ?_⟩
  · unfold netBy at hm
    rw [hf] at hm
    split at hm
    · next ht =>
      obtain ⟨t, hmem, he⟩ := h.mem m hm
      exact ⟨t, List.mem_filter.mpr ⟨hmem, by simp [he, ht]⟩, he⟩
    · exact absurd rfl hm
  · unfold netBy
    rw [hf, hf]
    split
    · exact h.sum m
    · simp

private theorem aboveCut_width {α : Type} {xs : List (α × List Fp3Model)}
    {cut width : ℕ} (h : ∀ t ∈ xs, t.2.length ≤ cut ∨ t.2.length = width) :
    ∀ t ∈ aboveCut cut xs, t.2.length = width := by
  intro t ht
  obtain ⟨ht, hgt⟩ := List.mem_filter.mp ht
  exact (h t ht).resolve_left (not_le.mpr (lt_of_lt_of_le (of_decide_eq_true hgt) (trim_length_le t.2)))

private theorem item_width {sys : System Goldilocks Digest}
    {pre : BatchPreamble Goldilocks Digest} {cut width : ℕ}
    (hk : lookupWidthsOk sys cut width = true)
    (hp : publicWidthsOk pre cut width = true) (w : Selection (K := Fp3Model) sys) :
    ∀ t ∈ batchItemsJT starkModel sys (keyRecv sys) pre w,
      t.2.2.length ≤ cut ∨ t.2.2.length = width := by
  simp only [lookupWidthsOk, publicWidthsOk, Bool.and_eq_true, Array.all_eq_true',
    decide_eq_true_eq] at hk hp
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨e, he, ht⟩ := List.mem_flatMap.mp ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      have hmem : e.1 ∈ pre.headers := Array.mem_toList_iff.mp
        (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp he))
      simpa only [List.length_map, Array.length_toList] using
        hp.1 e.1 hmem a (Array.mem_toList_iff.mp ha)
    · obtain ⟨p, _, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨_, _, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
      have hl' : l ∈ (sys.circuits.getD p.1 default).graph.lookups := Array.mem_toList_iff.mp hl
      have hmem : sys.circuits.getD p.1 default ∈ sys.circuits := by
        rw [Array.getD_eq_getD_getElem?] at hl' ⊢
        cases hi : sys.circuits[p.1]? with
        | some c => exact Array.mem_of_getElem? hi
        | none =>
          rw [hi, Option.getD_none] at hl'
          have he : (default : Circuit Goldilocks).graph.lookups = #[] := by with_unfolding_all rfl
          rw [he] at hl'
          exact absurd hl' (Array.not_mem_empty l)
      simpa only [List.length_map, Array.length_toList] using hk _ hmem l hl'
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    simpa only [List.length_map, Array.length_toList] using hp.2 m (Array.mem_toList_iff.mp hm)

/-- The two public width checks suffice for raw table balance above the
cutoff, regardless of how many distinct widths occur below it. -/
theorem aboveCut_tableBalance {sys : System Goldilocks Digest}
    {pre : BatchPreamble Goldilocks Digest} {cut width : ℕ}
    (hk : lookupWidthsOk sys cut width = true) (hp : publicWidthsOk pre cut width = true)
    {w : Selection (K := Fp3Model) sys} {S : List (ℤ × List Fp3Model)}
    (hs : S.map (fun it => ((it.1 : Fp3Model), it.2)) =
      sendersOf (batchItemsJT starkModel sys (keyRecv sys) pre w))
    (h : TableBalanceBy trimZeros S
      (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w))) :
    TableBalanceBy id (aboveCut cut S)
      (aboveCut cut (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w))) := by
  have hall := item_width hk hp w
  apply (aboveCut_balance cut h).id_of_injOn (A := {m | m.length = width})
  · apply aboveCut_width
    intro s hmem
    have hh : ((s.1 : Fp3Model), s.2) ∈ sendersOf
        (batchItemsJT starkModel sys (keyRecv sys) pre w) :=
      hs ▸ List.mem_map_of_mem (f := fun it : ℤ × List Fp3Model => ((it.1 : Fp3Model), it.2)) hmem
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hh
    have he' : t.2.2 = s.2 := congrArg Prod.snd he
    rw [← he']
    exact hall t (List.mem_of_mem_filter ht)
  · apply aboveCut_width
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact hall t (List.mem_of_mem_filter ht)
  · intro a ha b hb he
    exact hornerPoly_inj_of_length_eq (Eq.trans ha (Eq.symm hb))
      (hornerPoly_eq_iff_trimZeros_eq.mpr he)

/-- Equality counts the original lists. As for the trimmed count theorem,
only the sum over the receivers of each message is specified in the field. -/
def RawCounts (S : List (ℤ × List Fp3Model)) (T : List (Fp3Model × List Fp3Model)) : Prop :=
  TableBalanceBy id S T ∧ ∃ R : List (ℤ × List Fp3Model),
    R.map Prod.snd = T.map Prod.snd ∧
    (∀ m, ((netBy id R m : ℤ) : Fp3Model) =
      ((T.filter fun t => t.2 = m).map Prod.fst).sum) ∧
    IntBalancedBy id (S ++ R) ∧ sentMsgs (S ++ R) = receivedMsgs (S ++ R)

/-- One selection and sender lift work for every cutoff certified by the key
and public transcript. No extra checks enter the verifier or the bad event. -/
def GuardedArityStatement (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (B : BatchBounds) (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∃ w t, ∃ S : List (ℤ × List Fp3Model), FieldWitnessPlain starkModel sys T B pre w ∧
    StageOneTables starkModel sys T Goldilocks.toZMod pre w t ∧
    S.map (fun it : ℤ × List Fp3Model => ((it.1 : Fp3Model), it.2)) =
      sendersOf (batchItemsJT starkModel sys (keyRecv sys) pre w) ∧
    (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
    TableBalanceBy trimZeros S (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w)) ∧
    ∀ cut width, lookupWidthsOk sys cut width = true → publicWidthsOk pre cut width = true →
      RawCounts (aboveCut cut S)
        (aboveCut cut (receiversOf (batchItemsJT starkModel sys (keyRecv sys) pre w)))

theorem guardedArity_of_trimmed {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest}
    (h : GuardedTrimmedStatement sys T B pre) :
    GuardedArityStatement sys T B pre := by
  obtain ⟨w, t, hw, ht, S, _, hs, hb, hbal, _⟩ := h
  refine ⟨w, t, S, hw, ht, hs, hb, hbal, fun _ _ hk hp => ?_⟩
  have hraw := aboveCut_tableBalance hk hp hs hbal
  obtain ⟨R, hR, hcast, hint, hsent⟩ := hraw.exists_intBalanced
  refine ⟨hraw, R, hR, fun m => ?_, hint, hsent⟩
  rw [hcast]
  congr 2
  exact List.filter_congr fun t _ => by simp

/-- Exact raw integer counts on all certified width families hold under
the same error bound and the same key checks as the trimmed guarantee. -/
theorem guardedArity_soundness_133 {vk : ByteArray} {k₀ : Wire.Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hk₀ : Wire.decodeKey vk = some k₀) (hkey : keyOk k₀ = true)
    (hfix : noFixedOk k₀ = false) (hsh : keyIxVmC2p23ShapeOkB k₀ = true)
    (hks : (templateKey k₀).toPinnedSystem = some sys)
    (hw : keyWeight sys ≤ 32768) (hT : fixedTraceOk sys T = true) (s₀ : Digest) :
    let P := { aiurProfile k₀ with bounds := ixVmC2p23Bounds k₀ }
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ByteLink.ComputesByteVerifier (ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteOracle.ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                guardedFieldAccepts k₀ G (Wire.encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2) ∧
              batchPolicyOk k₀ (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
              ¬ GuardedArityStatement sys T P.bounds
                (ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (ByteLink.byteExperiment verifyM (ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv)
              fun p => (p.1, ByteLinkPinned.pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro P N NT SQ c
  obtain ⟨verifyM, hv, hbound⟩ := guardedTrimmed_soundness_133 hk₀ hkey hfix hsh hks hw hT s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l h => ?_) _ _).trans (hbound A adv Q hadv output)⟩
  exact ⟨h.1, h.2.1, fun htrim => h.2.2 (guardedArity_of_trimmed htrim)⟩

open Ix.Cert.IxVMBridge Ix.Cert.ProgramBridge
open Ix.Cert.MultiStark (Fp)

/-- The public-width check follows from acceptance of a single entry claim
and the message policy. Only the entry's word count needs checking, since
each closure message has three arguments. -/
theorem publicWidthsOk_of_accepts {key : Wire.Key} {G : DomainSep.KeyedInput → Digest}
    {vk claims messages proof : ByteArray}
    (hacc : (aiurProfile key).verifyBytesPinnedOf G vk claims messages proof = true)
    (hpol : batchPolicyOk key messages proof = true)
    {idx cut width : ℕ} {ws : List Fp} (hcl : ClaimsForOf idx ws claims)
    (hc : 3 ≤ cut) (hw : ws.length + 2 ≤ cut ∨ ws.length + 2 = width) :
    publicWidthsOk (pinnedBatchOf proof).batch.preamble cut width = true := by
  have hclaims := batchClaimsFp_of_acceptedOf (o := (claims, messages, proof)) hacc hcl
  simp only [publicWidthsOk, Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq]
  constructor
  · intro h hh a ha
    have hmem : a.toList.map Goldilocks.toZMod ∈
        batchClaimsFp (pinnedBatchOf proof).batch.preamble :=
      List.mem_flatMap.mpr ⟨h, Array.mem_toList_iff.mpr hh,
        List.mem_map_of_mem (Array.mem_toList_iff.mpr ha)⟩
    rw [hclaims] at hmem
    have heq : a.size = ws.length + 2 := calc
      _ = (a.toList.map Goldilocks.toZMod).length := by simp
      _ = (claimFpOf idx ws).length := congrArg (@List.length Fp) (List.mem_singleton.mp hmem)
      _ = _ := rfl
    rwa [heq]
  · obtain ⟨_, _, _, _, _, msgs, pb, _, _, _, _, hm, hb, _, _, _, hmsg, _⟩ :=
      Profile.verifyBytesPinnedOf_accepts hacc
    simp only [pinnedBatchOf, hb, Option.getD_some]
    rw [hmsg]
    simp only [batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
    have hp := hpol.1.1
    simp only [messagesOk, Bool.and_eq_true] at hp
    have hthree := checkClosurePairs_memseg hp.1.1
    intro m hm'
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hm'
    have he := (hthree i (by simpa using hi)).1
    simp only [Array.getElem_map] at he
    exact Or.inl (he ▸ hc)

/-- info: 'Ix.Cert.Security.aboveCut_tableBalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.aboveCut_tableBalance

/-- info: 'Ix.Cert.Security.guardedArity_soundness_133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.guardedArity_soundness_133

/-- info: 'Ix.Cert.Security.publicWidthsOk_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.publicWidthsOk_of_accepts

end Ix.Cert.Security
