import IxCCAiur.Compression.WireBridge.AcceptBatch

/-! # The fixed rows of a shard line up (`WireBridge.PrepAlign`)

The mirror's `oodLoop` consumes the opened fixed matrices of a shard in order, one for each active
circuit with a preprocessed index, ignoring the index's value; CertiFRI's `preprocessedRows` reads
the matrix at the circuit's slot. The two agree because

* `selectActivePrep` keeps the indices of the active circuits and rejects an inactive circuit with
  an index, so the indices it skips never consume a matrix;
* `readSystem` accepts only ranked indices (`OptIdxRanked 0`): the `r`-th circuit with a fixed
  trace has slot `r`, which is the number of matrices consumed before it.

* `sel_prepRowsAt`: the rows handed to the `j`-th active circuit are those handed to the circuit
  at the `j`-th active index of the full index list.
* `prepRowsAt_ranked`: over a ranked index list, the rows handed to circuit `ci` are CertiFRI's
  rows of the matrix at `ci`'s slot.
* `prepAligned_of_parts`: `PrepAligned` from the key's ranking, the key relation, the selection
  check and the shard relation.
* `prepAligned_of_root`: `PrepAligned` for every shard of a batch the root verifier accepts.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## Active positions -/

/-- The positions set in a bitmap, in increasing order. -/
def activeList : List Bool → List Nat
  | [] => []
  | b :: bs => if b then 0 :: (activeList bs).map (· + 1) else (activeList bs).map (· + 1)

theorem actList_eq_map : ∀ (l : List Bool) (i : Nat), actList l i = (activeList l).map (· + i)
  | [], _ => rfl
  | b :: bs, i => by
    rw [actList, activeList, actList_eq_map bs (i + 1)]
    cases b <;> simp [List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1 i]

theorem activeIndices_eq_activeList (a : Array Bool) : activeIndices a = activeList a.toList := by
  rw [activeIndices_eq, actList_eq_map]
  simp

/-! ## The selection of the active indices -/

theorem prepRowsAt_cons_zero (opt : PreprocessedOpt) (pi : OptIdx) (rest : OptIdxList) :
    prepRowsAt opt (.cons pi rest) 0 = oodPrepRows opt pi := rfl

theorem prepRowsAt_cons_succ (opt : PreprocessedOpt) (pi : OptIdx) (rest : OptIdxList) (j : Nat) :
    prepRowsAt opt (.cons pi rest) (j + 1) = prepRowsAt (oodPrepRows opt pi).nextOpt rest j := rfl

theorem getD_map_succ {l : List Nat} {j : Nat} (hj : j < l.length) :
    (l.map (· + 1)).getD j 0 = l.getD j 0 + 1 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj,
    List.getElem_map]

/-- **The selection skips no matrix**: when `selectActivePrep` accepts, the rows `oodLoop` hands
its `j`-th (active) circuit are the rows it would hand the circuit at the `j`-th active position of
the full index list. -/
theorem sel_prepRowsAt :
    ∀ (pis : OptIdxList) (act : NatList) (bits : List Bool) (opt : PreprocessedOpt) (j : Nat),
      (selectActivePrep pis act).ok = 1 → LRel BitRel (natListToList act) bits →
      j < (activeList bits).length →
      prepRowsAt opt (selectActivePrep pis act).prepIndices j =
        prepRowsAt opt pis ((activeList bits).getD j 0)
  | .nil, .nil, bits, _, j, _, hb, hj => by
    cases bits with
    | nil => simp [activeList] at hj
    | cons _ _ => exact absurd hb id
  | .nil, .cons _ _, _, _, _, hs, _, _ => by simp [selectActivePrep] at hs
  | .cons _ _, .nil, _, _, _, hs, _, _ => by simp [selectActivePrep] at hs
  | .cons p prest, .cons b arest, bits, opt, j, hs, hb, hj => by
    cases bits with
    | nil => exact absurd hb id
    | cons bb bs =>
      obtain ⟨hbb, hb⟩ := hb
      cases bb with
      | false =>
        simp only [BitRel, Bool.false_eq_true, ↓reduceIte] at hbb
        subst hbb
        cases p with
        | someIdx _ => simp [selectActivePrep] at hs
        | noIdx =>
          have hs' : (selectActivePrep prest arest).ok = 1 := by
            simpa [selectActivePrep] using hs
          have hj' : j < (activeList bs).length := by simpa [activeList] using hj
          have hsel : selectActivePrep (.cons .noIdx prest) (.cons 0 arest) =
              selectActivePrep prest arest := by simp [selectActivePrep]
          simp only [hsel, activeList, Bool.false_eq_true, ↓reduceIte, getD_map_succ hj',
            prepRowsAt_cons_succ]
          exact sel_prepRowsAt prest arest bs opt j hs' hb hj'
      | true =>
        simp only [BitRel, ↓reduceIte] at hbb
        subst hbb
        have hsel : selectActivePrep (.cons p prest) (.cons 1 arest) =
            { ok := (selectActivePrep prest arest).ok,
              prepIndices := .cons p (selectActivePrep prest arest).prepIndices } := by
          simp [selectActivePrep]
        rw [hsel] at hs ⊢
        cases j with
        | zero => rfl
        | succ j =>
          have hj' : j < (activeList bs).length := by simpa [activeList] using hj
          simp only [activeList, ↓reduceIte, List.getD_cons_succ, getD_map_succ hj',
            prepRowsAt_cons_succ]
          exact sel_prepRowsAt prest arest bs _ j hs hb hj'

/-! ## Ranked indices -/

/-- The fixed-trace state `opt` holds the matrices `L`, as far as it holds any. -/
def OptAt : PreprocessedOpt → List (Array (Array GoldilocksExt3)) → Prop
  | .noPreprocessed, _ => True
  | .somePreprocessed r, L => LRel ExtListListRel (openedRoundToList r) L

/-- CertiFRI's rows of the circuit with preprocessed index `o`. -/
def rowsOf (A : Array (Array (Array GoldilocksExt3))) : Option Nat → Array (Array GoldilocksExt3)
  | some slot => A.getD slot #[]
  | none => #[]

/-- The two rows handed to a circuit and CertiFRI's rows `M`. -/
def PrepRowsRel (out : PrepRowsOut) (M : Array (Array GoldilocksExt3)) : Prop :=
  LookRel out.prep (M.getD 0 #[]) ∧ LookRel out.prepNext (M.getD 1 #[])

theorem oodPrepRows_someIdx (opt : PreprocessedOpt) (v : Nat) :
    (∃ p0 p1 rr, opt = .somePreprocessed (.cons (.cons p0 (.cons p1 .nil)) rr)) ∨
      oodPrepRows opt (.someIdx v) =
        { ok := 0, prep := .nil, prepNext := .nil, nextOpt := .noPreprocessed } := by
  rcases opt with _ | (_ | ⟨(_ | ⟨p0, _ | ⟨p1, _ | ⟨_, _⟩⟩⟩), rr⟩)
  all_goals first
    | exact Or.inl ⟨_, _, _, rfl⟩
    | exact Or.inr rfl

theorem rowsRel_nil : PrepRowsRel { ok := 1, prep := .nil, prepNext := .nil, nextOpt := .noPreprocessed }
    #[] := by
  have h : LookRel .nil (#[] : Array GoldilocksExt3) := lookRel_of_extListRel trivial
  exact ⟨by simpa using h, by simpa using h⟩

theorem rowsRel_noIdx (opt : PreprocessedOpt) : PrepRowsRel (oodPrepRows opt .noIdx) #[] := by
  have h : LookRel .nil (#[] : Array GoldilocksExt3) := lookRel_of_extListRel trivial
  exact ⟨by simpa [oodPrepRows] using h, by simpa [oodPrepRows] using h⟩

theorem drop_cons_getD {A : Array (Array (Array GoldilocksExt3))} {cnt : Nat}
    {M : Array (Array GoldilocksExt3)} {L : List (Array (Array GoldilocksExt3))}
    (h : A.toList.drop cnt = M :: L) : A.getD cnt #[] = M ∧ A.toList.drop (cnt + 1) = L := by
  constructor
  · have h0 : (A.toList.drop cnt)[0]? = some M := by rw [h]; rfl
    rw [List.getElem?_drop, Nat.add_zero, Array.getElem?_toList] at h0
    rw [Array.getD_eq_getD_getElem?, h0]
    rfl
  · rw [← List.drop_drop, h]
    rfl

/-- The state after a circuit with an index holds the matrices after the one it consumed. -/
theorem optAt_next_someIdx {A : Array (Array (Array GoldilocksExt3))} {cnt : Nat}
    {opt : PreprocessedOpt} (v : Nat) (h : OptAt opt (A.toList.drop cnt)) :
    OptAt (oodPrepRows opt (.someIdx v)).nextOpt (A.toList.drop (cnt + 1)) := by
  rcases oodPrepRows_someIdx opt v with ⟨p0, p1, rr, rfl⟩ | he
  · simp only [OptAt, openedRoundToList] at h
    generalize hd : A.toList.drop cnt = L at h
    cases L with
    | nil => exact absurd h id
    | cons M L =>
      rw [(drop_cons_getD hd).2]
      exact h.2
  · rw [he]; trivial

/-- **Ranked indices read the slot**: over an index list ranked from `cnt`, with the state
holding the matrices from slot `cnt` on, the rows `oodLoop` would hand circuit `ci`, when present,
are CertiFRI's rows of the matrix at `ci`'s slot. -/
theorem prepRowsAt_ranked (A : Array (Array (Array GoldilocksExt3))) :
    ∀ (pis : OptIdxList) (idx : List (Option Nat)) (cnt : Nat) (opt : PreprocessedOpt)
      (ci : Nat), OptIdxRanked cnt pis → LRel IdxRel (optIdxListToList pis) idx →
      OptAt opt (A.toList.drop cnt) → (prepRowsAt opt pis ci).ok ≠ 0 →
      PrepRowsRel (prepRowsAt opt pis ci) (rowsOf A (idx.getD ci none))
  | .nil, idx, _, opt, ci, _, hi, _, _ => by
    cases idx with
    | cons _ _ => exact absurd hi id
    | nil =>
      have : prepRowsAt opt .nil ci = oodPrepRows opt .noIdx := by
        cases ci <;> rfl
      rw [this]
      exact rowsRel_noIdx opt
  | .cons pi rest, idx, cnt, opt, ci, hr, hi, ho, hok => by
    cases idx with
    | nil => exact absurd hi id
    | cons o idx =>
      obtain ⟨hio, hi⟩ := hi
      cases pi with
      | noIdx =>
        cases o with
        | some _ => exact absurd hio id
        | none =>
          have hr' : OptIdxRanked cnt rest := by simpa [OptIdxRanked] using hr
          cases ci with
          | zero => exact rowsRel_noIdx opt
          | succ ci =>
            rw [prepRowsAt_cons_succ] at hok ⊢
            exact prepRowsAt_ranked A rest idx cnt _ ci hr' hi (by simpa [oodPrepRows] using ho)
              hok
      | someIdx v =>
        cases o with
        | none => exact absurd hio id
        | some s =>
          simp only [IdxRel] at hio
          subst hio
          simp only [OptIdxRanked] at hr
          obtain ⟨hv, hr'⟩ := hr
          subst hv
          cases ci with
          | zero =>
            rw [prepRowsAt_cons_zero] at hok ⊢
            rcases oodPrepRows_someIdx opt v with ⟨p0, p1, rr, rfl⟩ | he
            · simp only [OptAt, openedRoundToList] at ho
              generalize hd : A.toList.drop v = L at ho
              cases L with
              | nil => exact absurd ho id
              | cons M L =>
                obtain ⟨hM, -⟩ := ho
                simp only [List.getD_cons_zero, rowsOf, (drop_cons_getD hd).1]
                rcases M with ⟨ml⟩
                simp only [ExtListListRel, extGlListListToList] at hM
                rcases ml with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩
                · exact absurd hM id
                · exact absurd hM.2 id
                · exact ⟨by simpa [oodPrepRows] using lookRel_of_extListRel hM.1,
                    by simpa [oodPrepRows] using lookRel_of_extListRel hM.2.1⟩
                · exact absurd hM.2.2 id
            · rw [he] at hok; exact absurd rfl hok
          | succ ci =>
            rw [prepRowsAt_cons_succ] at hok ⊢
            exact prepRowsAt_ranked A rest idx (v + 1) _ ci hr' hi (optAt_next_someIdx v ho) hok

/-! ## One shard -/

/-- **The fixed rows of a shard line up**: under a key with ranked preprocessed indices related
to CertiFRI's, a shard whose active indices `selectActivePrep` accepts and whose bitmap and fixed
openings are related to CertiFRI's proof `P` meets `PrepAligned`. -/
theorem prepAligned_of_parts {m : SysKey} {sys : System Goldilocks Digest}
    {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hrank : OptIdxRanked 0 m.prepIndices)
    (hidx : LRel IdxRel (optIdxListToList m.prepIndices) sys.preprocessedIndices.toList)
    (hsel : (selectActivePrep m.prepIndices p.active).ok = 1)
    (hbits : LRel BitRel (natListToList p.active) P.active.toList)
    (hprep : PrepRel p.preprocessedOpened P.preprocessedOpened) :
    PrepAligned m sys p P := by
  intro j hj hok
  rw [activeIndices_eq_activeList] at hj ⊢
  rw [sel_prepRowsAt _ _ _ _ _ hsel hbits hj] at hok ⊢
  have ho : OptAt p.preprocessedOpened (P.preprocessedOpened.toList.drop 0) := by
    revert hprep
    cases p.preprocessedOpened with
    | noPreprocessed => intro _; trivial
    | somePreprocessed r => intro h; simpa [OptAt, PrepRel, RoundRel] using h
  have hrows : ∀ ci, preprocessedRows sys P ci =
      rowsOf P.preprocessedOpened (sys.preprocessedIndices.toList.getD ci none) := by
    intro ci
    unfold preprocessedRows
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
    cases sys.preprocessedIndices.getD ci none <;> rfl
  rw [hrows]
  exact prepRowsAt_ranked P.preprocessedOpened _ _ 0 _ _ hrank hidx ho hok

/-! ## Every shard of an accepted batch -/

/-- **The fixed rows of every shard of an accepted batch line up**: when the root verifier accepts
the bytes of a key, claims and proof, CertiFRI decodes the key to `k` passing `Pinned.keyOk` with
system `S` and the proof to `a`, every shard of the mirror's batch meets `PrepAligned` against the
shard of `a` at the same position. -/
theorem prepAligned_of_root
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) :
    ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P →
      PrepAligned (readSystem (ofBytes kb.data.toList)).val S p P := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨hsys1, -, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, -, -, hshs⟩ := verifyBatchWithFloor_parts hvb
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hrank : OptIdxRanked 0 (readSystem (ofBytes kb.data.toList)).val.prepIndices :=
    (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have hidx : LRel IdxRel (optIdxListToList (readSystem (ofBytes kb.data.toList)).val.prepIndices)
      S.preprocessedIndices.toList := by
    rw [(toPinnedSystem_fields hS).2]
    exact hrel.2.2.2
  intro i p P hp hP'
  have hip : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
    (List.getElem?_eq_some_iff.mp hp).1
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]
    exact hip
  have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  obtain ⟨P', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  have hP'' : a.batch.proofs.toList[i]? = some P := by
    rw [Array.getElem?_toList]; exact hP'
  rw [hP''] at hP1
  cases hP1
  exact prepAligned_of_parts hrank hidx (verifyShard_ood hok).2.1 hPrel.1
    hPrel.2.2.2.2.2.2.2.2.1

end WireBridge
