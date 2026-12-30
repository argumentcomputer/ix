import Ix.Cert.MultiStark.VerifierRefinement.Shape

/-! # Endpoint 1 verifier refinement, part 4b: tensor-batched PCS (`C6`)

Discharges the full PCS refinement of residual **C6** directly from `buildPcsInputsWithOpts?`,
`Fri.shapeOk`, `shardFriChallenges`, and `verifyFriTensorWith`:

1. `buildPcsInputs?_eq_openingClaims`: `buildPcsInputsWithOpts? ... false` produces the exact
   `claimShape`, commitments, `claimPoints`, and `claimValues` of `Cryptix.CertiFRI.Stark.openingClaims`,
   `widthsUniform` holds, and `shardPcsShape sys p = claimShape`.
2. `shardFriChallenges_refines_transcriptFromTensor`: `shardFriChallenges` derives the same
   tensor schedule, folding betas, and query indices as `Cryptix.CertiFRI.Fri.transcriptFromTensor`,
   and refines `powOk`.
3. `verifyFriTensorWith_refines_verifyWithTensor`: `verifyFriTensorWith` over `prunedMmcs`
   implies `Cryptix.CertiFRI.Fri.verifyWithTensor`, deriving CertiFRI's `widthsOk` row-width check
   directly from the `prunedMmcs` Merkle opening checks in `Fri.inputChecks`
   (`prunedMmcs_accepts` + `Merkle.verifyOpening_eq_true`).
4. `shard_verifyClaimsFromTensor` & `shard_tensorCapOk`: full `verifyClaimsFromTensor` plus
   `logMaxHeight ≤ 32` are discharged unconditionally from shard acceptance, leaving only the
   single arithmetic cap `shardTensorChallengeCapOk` (`kCol + kOpen ≤ 32`) for `tensorCapOk`.
-/

namespace Ix.Cert.MultiStark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3

section PcsRefinement

/-! ### 1. `buildPcsInputsWithOpts?` matches `Cryptix.CertiFRI.Stark.openingClaims` -/

private theorem rowsOk_two_elim {rows : Array (Array EF)} {w : Nat}
    (h : Cryptix.CertiFRI.Stark.rowsOk rows 2 w = true) :
    ∃ r0 r1, rows.toList = [r0, r1] ∧ r0.size = w ∧ r1.size = w := by
  unfold Cryptix.CertiFRI.Stark.rowsOk at h
  rw [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at h
  obtain ⟨hsz, hall⟩ := h
  have h0 : 0 < rows.size := by omega
  have h1 : 1 < rows.size := by omega
  refine ⟨rows[0], rows[1], ?_, beq_iff_eq.mp (hall 0 h0), beq_iff_eq.mp (hall 1 h1)⟩
  apply List.ext_getElem (by simp [hsz])
  intro i hi _
  have hi2 : i < 2 := by simpa [hsz] using hi
  interval_cases i <;> simp

private theorem rowsOk_one_elim {rows : Array (Array EF)} {w : Nat}
    (h : Cryptix.CertiFRI.Stark.rowsOk rows 1 w = true) :
    ∃ r0, rows.toList = [r0] ∧ r0.size = w := by
  unfold Cryptix.CertiFRI.Stark.rowsOk at h
  rw [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at h
  obtain ⟨hsz, hall⟩ := h
  have h0 : 0 < rows.size := by omega
  refine ⟨rows[0], ?_, beq_iff_eq.mp (hall 0 h0)⟩
  apply List.ext_getElem (by simp [hsz])
  intro i hi _
  have hi1 : i < 1 := by simpa [hsz] using hi
  interval_cases i
  simp

private theorem matrixOpening_two_props (k : Nat) (p0 p1 : EF) (rows : Array (Array EF)) (w : Nat)
    (h : Cryptix.CertiFRI.Stark.rowsOk rows 2 w = true) :
    let m := Cryptix.CertiFRI.Stark.matrixOpening k [p0, p1] rows
    Fri.claimedWidth m = w ∧
    m.points.size = 2 ∧
    m.points.all (fun pt => pt.values.size == Fri.claimedWidth m) = true ∧
    m.points.toList.map (·.point) = [p0, p1] ∧
    m.points.toList.flatMap (·.values.toList) = rows.toList.flatMap Array.toList := by
  obtain ⟨r0, r1, hlist, hw0, hw1⟩ := rowsOk_two_elim h
  dsimp only [Cryptix.CertiFRI.Stark.matrixOpening]
  rw [hlist]
  simp [Fri.claimedWidth, hw0, hw1]

private theorem matrixOpening_one_props (k : Nat) (p0 : EF) (rows : Array (Array EF)) (w : Nat)
    (h : Cryptix.CertiFRI.Stark.rowsOk rows 1 w = true) :
    let m := Cryptix.CertiFRI.Stark.matrixOpening k [p0] rows
    Fri.claimedWidth m = w ∧
    m.points.size = 1 ∧
    m.points.all (fun pt => pt.values.size == Fri.claimedWidth m) = true ∧
    m.points.toList.map (·.point) = [p0] ∧
    m.points.toList.flatMap (·.values.toList) = rows.toList.flatMap Array.toList := by
  obtain ⟨r0, hlist, hw0⟩ := rowsOk_one_elim h
  dsimp only [Cryptix.CertiFRI.Stark.matrixOpening]
  rw [hlist]
  simp [Fri.claimedWidth, hw0]

private theorem zipIdx_map_getD_eq_toList {α β : Type} (l : List α) (arr : Array β) (d : β)
    (hsz : arr.size = l.length) :
    (l.zipIdx.map fun (_, pos) => arr.getD pos d) = arr.toList := by
  apply List.ext_getElem
  · simp [hsz]
  · intro i hi1 hi2
    have hi : i < arr.size := by simpa using hi2
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, Array.getElem_toList,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]

private theorem flatMap_map_congr_mem {α β γ : Type} (l : List α) (f : α → β) (g : β → List γ)
    (h : α → List γ) (heq : ∀ a ∈ l, g (f a) = h a) :
    (l.map f).flatMap g = l.flatMap h := by
  rw [List.flatMap_map]
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons, heq a (List.mem_cons_self ..),
      ih (fun x hx => heq x (List.mem_cons_of_mem _ hx))]

private theorem map_congr_mem {α β : Type} {l : List α} {f g : α → β}
    (h : ∀ a ∈ l, f a = g a) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.map_cons, List.map_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem filterMap_congr_mem {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ a ∈ l, f a = g a) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h a (List.mem_cons_self ..)]
    cases g a <;> simp [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem filterMap_map_comp {α β γ : Type} (l : List α) (f : α → Option β) (g : β → γ) :
    (l.filterMap f).map g = l.filterMap (fun a => (f a).map g) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.filterMap_cons, List.filterMap_cons]
    cases f a <;> simp [ih]

private theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem filterMap_flatMap_eq_flatten {α β γ : Type} (l : List α) (f : α → Option β)
    (g : β → List γ) :
    (l.filterMap f).flatMap g = (l.filterMap (fun a => (f a).map g)).flatten := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.filterMap_cons, List.filterMap_cons]
    cases f a <;> simp [ih]

/-- Full correspondence between `buildPcsInputsWithOpts? ... false` and CertiFRI's
`Cryptix.CertiFRI.Stark.openingClaims`, including `widthsUniform`, `claimShape`, commitments,
`claimPoints`, `claimValues`, and `shardPcsShape`. -/
theorem buildPcsInputs?_eq_openingClaims {sys : StarkSystem} {p : ShardProof} {zeta : EF}
    {shape : Fri.ClaimShape} {commits : Array D} {points values : Array EF}
    (hpcs : buildPcsInputsWithOpts? sys (activeCircuitIndices p.active) p zeta false =
      some (shape, commits, points, values)) :
    let claims := Cryptix.CertiFRI.Stark.openingClaims sys.toCertiFri p.toCertiFri zeta
    Fri.widthsUniform claims = true ∧
    Fri.claimShape claims = shape ∧
    claims.map (·.commitment) = commits ∧
    Fri.claimPoints claims = points ∧
    Fri.claimValues claims = values ∧
    shardPcsShape sys p = shape := by
  have hspec := buildPcsInputsWithOpts?_spec hpcs
  have hvalsList := buildPcsInputsWithOpts?_values_toList hpcs
  set act := Cryptix.CertiFRI.Stark.activeIndices p.active
  set twoPts : Nat → List EF := fun k => [zeta, Cryptix.CertiFRI.Stark.nextPoint (F := F) k zeta]
  set m1 : Array (MatrixOpening EF) :=
    (act.zipIdx.map fun (_, pos) =>
      Cryptix.CertiFRI.Stark.matrixOpening (p.logDegrees.getD pos 0)
        (twoPts (p.logDegrees.getD pos 0)) (p.stage1OpenedValues.getD pos #[])).toArray
  set m2 : Array (MatrixOpening EF) :=
    (act.zipIdx.map fun (_, pos) =>
      Cryptix.CertiFRI.Stark.matrixOpening (p.logDegrees.getD pos 0)
        (twoPts (p.logDegrees.getD pos 0)) (p.stage2OpenedValues.getD pos #[])).toArray
  set mq : Array (MatrixOpening EF) :=
    (act.zipIdx.map fun (_, pos) =>
      Cryptix.CertiFRI.Stark.matrixOpening (p.logDegrees.getD pos 0)
        [zeta] (p.quotientOpenedValues.getD pos #[])).toArray
  -- Helper properties for rounds 0, 1, 2
  have hm1_unif : m1.all (fun m => m.points.all fun pt => pt.values.size == Fri.claimedWidth m) = true := by
    rw [Array.all_eq_true]
    intro i hi
    have hi' : i < act.length := by simpa [m1] using hi
    have hci : act[i]? = some act[i] := List.getElem?_eq_getElem hi'
    have hrows := hspec.s1_rows i act[i] hci
    have hprops := matrixOpening_two_props (p.logDegrees.getD i 0) zeta
      (Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD i 0) zeta)
      (p.stage1OpenedValues.getD i #[]) (sys.circuits.getD act[i] default).mainWidth hrows
    simpa [m1, twoPts] using hprops.2.2.1
  have hm2_unif : m2.all (fun m => m.points.all fun pt => pt.values.size == Fri.claimedWidth m) = true := by
    rw [Array.all_eq_true]
    intro i hi
    have hi' : i < act.length := by simpa [m2] using hi
    have hci : act[i]? = some act[i] := List.getElem?_eq_getElem hi'
    have hrows := hspec.s2_rows i act[i] hci
    have hprops := matrixOpening_two_props (p.logDegrees.getD i 0) zeta
      (Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD i 0) zeta)
      (p.stage2OpenedValues.getD i #[]) (sys.circuits.getD act[i] default).stage2Width hrows
    simpa [m2, twoPts] using hprops.2.2.1
  have hmq_unif : mq.all (fun m => m.points.all fun pt => pt.values.size == Fri.claimedWidth m) = true := by
    rw [Array.all_eq_true]
    intro i hi
    have hi' : i < act.length := by simpa [mq] using hi
    have hci : act[i]? = some act[i] := List.getElem?_eq_getElem hi'
    have hrows := hspec.q_rows i act[i] hci
    have hprops := matrixOpening_one_props (p.logDegrees.getD i 0) zeta
      (p.quotientOpenedValues.getD i #[]) (3 * (sys.circuits.getD act[i] default).quotientDegree) hrows
    simpa [mq] using hprops.2.2.1
  have hm1_shape : m1.toList.map (fun m => (⟨m.logDegree, Fri.claimedWidth m, m.points.size⟩ : Fri.MatrixShape)) =
      s1ShapeOf sys p := by
    simp only [m1, s1ShapeOf, List.map_map]
    apply map_congr_mem
    rintro ⟨ci, pos⟩ hmem
    have hci : act[pos]? = some ci := by
      simpa using List.mem_zipIdx_iff_getElem?.mp hmem
    have hprops := matrixOpening_two_props (p.logDegrees.getD pos 0) zeta
      (Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta)
      (p.stage1OpenedValues.getD pos #[]) (sys.circuits.getD ci default).mainWidth
      (hspec.s1_rows pos ci hci)
    dsimp only [Function.comp_apply, twoPts]
    rw [hprops.1, hprops.2.1]; rfl
  have hm2_shape : m2.toList.map (fun m => (⟨m.logDegree, Fri.claimedWidth m, m.points.size⟩ : Fri.MatrixShape)) =
      s2ShapeOf sys p := by
    simp only [m2, s2ShapeOf, List.map_map]
    apply map_congr_mem
    rintro ⟨ci, pos⟩ hmem
    have hci : act[pos]? = some ci := by
      simpa using List.mem_zipIdx_iff_getElem?.mp hmem
    have hprops := matrixOpening_two_props (p.logDegrees.getD pos 0) zeta
      (Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta)
      (p.stage2OpenedValues.getD pos #[]) (sys.circuits.getD ci default).stage2Width
      (hspec.s2_rows pos ci hci)
    dsimp only [Function.comp_apply, twoPts]
    rw [hprops.1, hprops.2.1]; rfl
  have hmq_shape : mq.toList.map (fun m => (⟨m.logDegree, Fri.claimedWidth m, m.points.size⟩ : Fri.MatrixShape)) =
      qShapeOf sys p := by
    simp only [mq, qShapeOf, List.map_map]
    apply map_congr_mem
    rintro ⟨ci, pos⟩ hmem
    have hci : act[pos]? = some ci := by
      simpa using List.mem_zipIdx_iff_getElem?.mp hmem
    have hprops := matrixOpening_one_props (p.logDegrees.getD pos 0) zeta
      (p.quotientOpenedValues.getD pos #[]) (3 * (sys.circuits.getD ci default).quotientDegree)
      (hspec.q_rows pos ci hci)
    dsimp only [Function.comp_apply]
    rw [hprops.1, hprops.2.1]; rfl
  have hm1_pts : m1.toList.flatMap (fun m => m.points.toList.map (·.point)) = twoPointsOf p zeta := by
    simp only [m1, twoPointsOf]
    apply flatMap_map_congr_mem
    rintro ⟨ci, pos⟩ hmem
    have hci : act[pos]? = some ci := by
      simpa using List.mem_zipIdx_iff_getElem?.mp hmem
    exact (matrixOpening_two_props (p.logDegrees.getD pos 0) zeta
      (Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta)
      (p.stage1OpenedValues.getD pos #[]) (sys.circuits.getD ci default).mainWidth
      (hspec.s1_rows pos ci hci)).2.2.2.1
  have hm2_pts : m2.toList.flatMap (fun m => m.points.toList.map (·.point)) = twoPointsOf p zeta := by
    simp only [m2, twoPointsOf]
    apply flatMap_map_congr_mem
    rintro ⟨ci, pos⟩ hmem
    have hci : act[pos]? = some ci := by
      simpa using List.mem_zipIdx_iff_getElem?.mp hmem
    exact (matrixOpening_two_props (p.logDegrees.getD pos 0) zeta
      (Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta)
      (p.stage2OpenedValues.getD pos #[]) (sys.circuits.getD ci default).stage2Width
      (hspec.s2_rows pos ci hci)).2.2.2.1
  have hmq_pts : mq.toList.flatMap (fun m => m.points.toList.map (·.point)) = qPointsOf p zeta := by
    simp only [mq, qPointsOf]
    apply flatMap_map_congr_mem
    rintro ⟨ci, pos⟩ hmem
    have hci : act[pos]? = some ci := by
      simpa using List.mem_zipIdx_iff_getElem?.mp hmem
    exact (matrixOpening_one_props (p.logDegrees.getD pos 0) zeta
      (p.quotientOpenedValues.getD pos #[]) (3 * (sys.circuits.getD ci default).quotientDegree)
      (hspec.q_rows pos ci hci)).2.2.2.1
  have hm1_vals : m1.toList.flatMap (fun m => m.points.toList.flatMap (·.values.toList)) =
      p.stage1OpenedValues.toList.flatMap (fun mat => mat.toList.flatMap Array.toList) := by
    rw [← zipIdx_map_getD_eq_toList act p.stage1OpenedValues #[] hspec.s1_size]
    simp only [m1, List.flatMap_map]
    apply flatMap_congr_mem
    rintro ⟨ci, pos⟩ hmem
    have hci : act[pos]? = some ci := by
      simpa using List.mem_zipIdx_iff_getElem?.mp hmem
    exact (matrixOpening_two_props (p.logDegrees.getD pos 0) zeta
      (Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta)
      (p.stage1OpenedValues.getD pos #[]) (sys.circuits.getD ci default).mainWidth
      (hspec.s1_rows pos ci hci)).2.2.2.2
  have hm2_vals : m2.toList.flatMap (fun m => m.points.toList.flatMap (·.values.toList)) =
      p.stage2OpenedValues.toList.flatMap (fun mat => mat.toList.flatMap Array.toList) := by
    rw [← zipIdx_map_getD_eq_toList act p.stage2OpenedValues #[] hspec.s2_size]
    simp only [m2, List.flatMap_map]
    apply flatMap_congr_mem
    rintro ⟨ci, pos⟩ hmem
    have hci : act[pos]? = some ci := by
      simpa using List.mem_zipIdx_iff_getElem?.mp hmem
    exact (matrixOpening_two_props (p.logDegrees.getD pos 0) zeta
      (Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta)
      (p.stage2OpenedValues.getD pos #[]) (sys.circuits.getD ci default).stage2Width
      (hspec.s2_rows pos ci hci)).2.2.2.2
  have hmq_vals : mq.toList.flatMap (fun m => m.points.toList.flatMap (·.values.toList)) =
      p.quotientOpenedValues.toList.flatMap (fun mat => mat.toList.flatMap Array.toList) := by
    rw [← zipIdx_map_getD_eq_toList act p.quotientOpenedValues #[] hspec.q_size]
    simp only [mq, List.flatMap_map]
    apply flatMap_congr_mem
    rintro ⟨ci, pos⟩ hmem
    have hci : act[pos]? = some ci := by
      simpa using List.mem_zipIdx_iff_getElem?.mp hmem
    exact (matrixOpening_one_props (p.logDegrees.getD pos 0) zeta
      (p.quotientOpenedValues.getD pos #[]) (3 * (sys.circuits.getD ci default).quotientDegree)
      (hspec.q_rows pos ci hci)).2.2.2.2
  -- Split on preprocessed commitment presence
  rcases hspec.prep_cases with
    ⟨hpc, hpo, hshapeEq, hcommEq, hptsEq⟩ |
    ⟨prepCap, prepOpened, hpc, hpo, hcapSz, hpoSz, hprepAll, hshapeEq, hcommEq, hptsEq⟩
  · -- Case 1: no preprocessed commitment
    have hpcCert : sys.toCertiFri.preprocessedCommit = none := by
      unfold StarkSystem.toCertiFri; simp [hpc]
    have hclaims : Cryptix.CertiFRI.Stark.openingClaims sys.toCertiFri p.toCertiFri zeta =
        #[{ commitment := p.toCertiFri.stage1Commit, matrices := m1 },
          { commitment := p.toCertiFri.stage2Commit, matrices := m2 },
          { commitment := p.toCertiFri.quotientCommit, matrices := mq }] := by
      unfold Cryptix.CertiFRI.Stark.openingClaims
      rw [hpcCert]
      rfl
    dsimp only
    rw [hclaims]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Fri.widthsUniform
      simp [hm1_unif, hm2_unif, hmq_unif]
    · unfold Fri.claimShape
      simp [hm1_shape, hm2_shape, hmq_shape, hshapeEq]
    · simp [hcommEq]
    · apply Array.toList_inj.mp
      unfold Fri.claimPoints
      simp [hm1_pts, hm2_pts, hmq_pts, hptsEq, List.append_assoc]
    · apply Array.toList_inj.mp
      unfold Fri.claimValues
      rw [hvalsList, hpo]
      simp [hm1_vals, hm2_vals, hmq_vals, List.append_assoc]
    · unfold shardPcsShape
      dsimp only
      rw [hpc, Option.bind_none, activeCircuitIndices_toList]
      exact hshapeEq.symm
  · -- Case 2: preprocessed commitment present
    have hcap0 : prepCap[0]? = some (prepCap.getD 0 default) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 0 < prepCap.size)]; rfl
    have hpcCert : sys.toCertiFri.preprocessedCommit = some (prepCap.getD 0 default) := by
      unfold StarkSystem.toCertiFri
      dsimp only
      rw [hpc, Option.bind_some, hcap0]
    set mFixed : Array (MatrixOpening EF) :=
      ((List.range sys.circuits.size).filterMap fun ci =>
        if (sys.preprocessedIndices.getD ci none).isNone then none
        else
          let rows := Cryptix.CertiFRI.Stark.preprocessedRows sys.toCertiFri p.toCertiFri ci
          match act.idxOf? ci with
          | some pos =>
            let k := p.logDegrees.getD pos 0
            some (Cryptix.CertiFRI.Stark.matrixOpening k (twoPts k) rows)
          | none =>
            some (Cryptix.CertiFRI.Stark.matrixOpening
              (Nat.log2 (sys.toCertiFri.circuits.getD ci default).preprocessedHeight)
              [zeta] rows)).toArray
    have hclaims : Cryptix.CertiFRI.Stark.openingClaims sys.toCertiFri p.toCertiFri zeta =
        #[{ commitment := p.toCertiFri.stage1Commit, matrices := m1 },
          { commitment := p.toCertiFri.stage2Commit, matrices := m2 },
          { commitment := p.toCertiFri.quotientCommit, matrices := mq },
          { commitment := prepCap.getD 0 default, matrices := mFixed }] := by
      unfold Cryptix.CertiFRI.Stark.openingClaims
      rw [hpcCert]
      have hszMap : sys.toCertiFri.circuits.size = sys.circuits.size := Array.size_map ..
      simp only [hszMap]
      rfl
    have hprepRowsEq : ∀ ci slot, sys.preprocessedIndices.getD ci none = some slot →
        Cryptix.CertiFRI.Stark.preprocessedRows sys.toCertiFri p.toCertiFri ci = prepOpened.getD slot #[] := by
      intro ci slot hslot
      unfold Cryptix.CertiFRI.Stark.preprocessedRows
      show (match sys.preprocessedIndices.getD ci none with
        | some s => (p.preprocessedOpenedValues.getD #[]).getD s #[]
        | none => #[]) = _
      rw [hslot, hpo]; rfl
    have hmF_unif : mFixed.all (fun m => m.points.all fun pt => pt.values.size == Fri.claimedWidth m) = true := by
      rw [Array.all_eq_true]
      intro i hi
      have hmem : mFixed[i] ∈ mFixed.toList := Array.getElem_mem_toList hi
      generalize mFixed[i] = mf at hmem ⊢
      simp only [mFixed, List.mem_filterMap, List.mem_range] at hmem
      obtain ⟨ci, hci, hfm⟩ := hmem
      cases hslot : sys.preprocessedIndices.getD ci none with
      | none =>
        rw [hslot] at hfm
        simp at hfm
      | some slot =>
        obtain ⟨_, pos, hpos, _, _, hrows⟩ := hprepAll ci hci slot hslot
        have hpos' : act.idxOf? ci = some pos := hpos
        rw [hslot] at hfm
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hpos',
          hprepRowsEq ci slot hslot, Option.some.injEq] at hfm
        rw [← hfm]
        exact (matrixOpening_two_props (p.logDegrees.getD pos 0) zeta
          (Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta)
          (prepOpened.getD slot #[]) (sys.circuits.getD ci default).preprocessedWidth hrows).2.2.1
    have hmF_shape : mFixed.toList.map (fun m => (⟨m.logDegree, Fri.claimedWidth m, m.points.size⟩ : Fri.MatrixShape)) =
        prepShapeOf sys p := by
      simp only [mFixed, prepShapeOf]
      rw [filterMap_map_comp]
      apply filterMap_congr_mem
      intro ci hci
      rw [List.mem_range] at hci
      cases hslot : sys.preprocessedIndices.getD ci none with
      | none => rfl
      | some slot =>
        obtain ⟨_, pos, hpos, _, _, hrows⟩ := hprepAll ci hci slot hslot
        have hpos' : act.idxOf? ci = some pos := hpos
        have hprops := matrixOpening_two_props (p.logDegrees.getD pos 0) zeta
          (Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta)
          (prepOpened.getD slot #[]) (sys.circuits.getD ci default).preprocessedWidth hrows
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hpos, hpos',
          hprepRowsEq ci slot hslot, Option.map_some, Option.some.injEq, twoPts]
        rw [hprops.1, hprops.2.1]; rfl
    have hmF_pts : mFixed.toList.flatMap (fun m => m.points.toList.map (·.point)) =
        prepPointsOf sys p zeta := by
      simp only [mFixed, prepPointsOf]
      rw [filterMap_flatMap_eq_flatten]
      congr 1
      apply filterMap_congr_mem
      intro ci hci
      rw [List.mem_range] at hci
      cases hslot : sys.preprocessedIndices.getD ci none with
      | none => rfl
      | some slot =>
        obtain ⟨_, pos, hpos, _, _, hrows⟩ := hprepAll ci hci slot hslot
        have hpos' : act.idxOf? ci = some pos := hpos
        have hprops := matrixOpening_two_props (p.logDegrees.getD pos 0) zeta
          (Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta)
          (prepOpened.getD slot #[]) (sys.circuits.getD ci default).preprocessedWidth hrows
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hpos, hpos',
          hprepRowsEq ci slot hslot, Option.map_some, Option.some.injEq, twoPts]
        exact hprops.2.2.2.1
    have hmF_rowsList : ∀ k, k ≤ sys.circuits.size →
        ((List.range k).filterMap fun ci =>
          if (sys.preprocessedIndices.getD ci none).isNone then none
          else some (Cryptix.CertiFRI.Stark.preprocessedRows sys.toCertiFri p.toCertiFri ci)) =
        prepOpened.toList.take ((sys.preprocessedIndices.toList.take k).filter Option.isSome).length := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hki : k < sys.preprocessedIndices.size := by rw [hspec.prepIdx_size]; omega
        have htake : sys.preprocessedIndices.toList.take (k + 1) =
            sys.preprocessedIndices.toList.take k ++ [sys.preprocessedIndices[k]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hki)]; simp
        have hgetD : sys.preprocessedIndices.getD k none = sys.preprocessedIndices[k] := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hki]; rfl
        rw [List.range_succ, List.filterMap_append, ih (by omega), htake, List.filter_append,
          List.length_append]
        cases hslot : sys.preprocessedIndices.getD k none with
        | none =>
          have hgetN : sys.preprocessedIndices[k] = none := hgetD.symm.trans hslot
          simp only [List.filterMap_cons, hslot, Option.isNone_none, ↓reduceIte, List.filterMap_nil,
            List.append_nil, hgetN, List.filter_cons, Option.isSome_none, Bool.false_eq_true,
            List.filter_nil, List.length_nil, Nat.add_zero]
        | some slot =>
          have hgetS : sys.preprocessedIndices[k] = some slot := hgetD.symm.trans hslot
          obtain ⟨hslEq, _, _, _, _, _⟩ := hprepAll k (by omega) slot hslot
          have hslotLt : slot < prepOpened.size := by
            rw [hpoSz, hslEq]
            have hle : ((sys.preprocessedIndices.toList.take k).filter Option.isSome).length + 1 ≤
                ((sys.preprocessedIndices.toList.take (k + 1)).filter Option.isSome).length := by
              rw [htake, List.filter_append, List.length_append, hgetS]; simp
            have hsub : ((sys.preprocessedIndices.toList.take (k + 1)).filter Option.isSome).length ≤
                (sys.preprocessedIndices.toList.filter Option.isSome).length :=
              ((List.take_sublist (k + 1) sys.preprocessedIndices.toList).filter Option.isSome).length_le
            omega
          simp only [List.filterMap_cons, hslot, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
            List.filterMap_nil, hprepRowsEq k slot hslot, hgetS,
            List.filter_cons, Option.isSome_some, List.filter_nil, List.length_cons,
            List.length_nil, Nat.zero_add, ← hslEq]
          rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hslotLt)]
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hslotLt]
    have hmF_vals : mFixed.toList.flatMap (fun m => m.points.toList.flatMap (·.values.toList)) =
        prepOpened.toList.flatMap (fun mat => mat.toList.flatMap Array.toList) := by
      have h1 : ((List.range sys.circuits.size).filterMap fun ci =>
          if (sys.preprocessedIndices.getD ci none).isNone then none
          else some (Cryptix.CertiFRI.Stark.preprocessedRows sys.toCertiFri p.toCertiFri ci)) =
          prepOpened.toList := by
        have hrr := hmF_rowsList sys.circuits.size (Nat.le_refl _)
        have htk1 : sys.preprocessedIndices.toList.take sys.circuits.size = sys.preprocessedIndices.toList :=
          List.take_of_length_le (by simp [hspec.prepIdx_size])
        rw [htk1, ← hpoSz, List.take_of_length_le (by simp)] at hrr
        exact hrr
      rw [← h1]
      simp only [mFixed]
      rw [filterMap_flatMap_eq_flatten, filterMap_flatMap_eq_flatten]
      congr 1
      apply filterMap_congr_mem
      intro ci hci
      rw [List.mem_range] at hci
      cases hslot : sys.preprocessedIndices.getD ci none with
      | none => rfl
      | some slot =>
        obtain ⟨_, pos, hpos, _, _, hrows⟩ := hprepAll ci hci slot hslot
        have hpos' : act.idxOf? ci = some pos := hpos
        have hprops := matrixOpening_two_props (p.logDegrees.getD pos 0) zeta
          (Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta)
          (prepOpened.getD slot #[]) (sys.circuits.getD ci default).preprocessedWidth hrows
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hpos',
          hprepRowsEq ci slot hslot, Option.map_some, Option.some.injEq, twoPts]
        exact hprops.2.2.2.2
    dsimp only
    rw [hclaims]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Fri.widthsUniform
      simp [hm1_unif, hm2_unif, hmq_unif, hmF_unif]
    · unfold Fri.claimShape
      simp [hm1_shape, hm2_shape, hmq_shape, hmF_shape, hshapeEq]
    · simp [hcommEq]
    · apply Array.toList_inj.mp
      unfold Fri.claimPoints
      simp [hm1_pts, hm2_pts, hmq_pts, hmF_pts, hptsEq, List.append_assoc]
    · apply Array.toList_inj.mp
      unfold Fri.claimValues
      rw [hvalsList, hpo]
      simp [hm1_vals, hm2_vals, hmq_vals, hmF_vals, List.append_assoc]
    · unfold shardPcsShape
      dsimp only
      rw [hpc, Option.bind_some, hcap0, activeCircuitIndices_toList]
      exact hshapeEq.symm

/-! ### 2. `shardFriChallenges` refines `Cryptix.CertiFRI.Fri.transcriptFromTensor` -/

private theorem foldl_observe3_ext_clear_output (s : ChallengerState) (vals : Array EF)
    (hne : vals.size ≠ 0) :
    vals.foldl (fun acc v => acc.observe3 (.ext v)) { s with output := [] } =
      challenger3V6Batch.observeAll s (vals.toList.map .ext) := by
  rw [← Array.foldl_toList, observeAll_map']
  cases hl : vals.toList with
  | nil =>
    have : vals.size = 0 := by rw [← Array.length_toList, hl]; rfl
    exact absurd this hne
  | cons v rest =>
    rw [List.foldl_cons, List.foldl_cons]
    have hfirst : ({ s with output := [] } : ChallengerState).observe3 (.ext v) =
        challenger3V6Batch.observe s (.ext v) := rfl
    rw [hfirst]
    rfl

private theorem foldl_max_le_iff {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init m : Nat),
      l.foldl (fun acc a => max acc (f a)) init ≤ m ↔ init ≤ m ∧ ∀ a ∈ l, f a ≤ m
  | [], init, m => by simp
  | a :: rest, init, m => by
    rw [List.foldl_cons, foldl_max_le_iff f rest (max init (f a)) m]
    simp only [Nat.max_le, List.mem_cons, forall_eq_or_imp]
    tauto

private theorem foldr_max_le_iff {α : Type} (f : α → Nat) :
    ∀ (l : List α) (m : Nat),
      (l.map f).foldr max 0 ≤ m ↔ ∀ a ∈ l, f a ≤ m
  | [], m => by simp
  | a :: rest, m => by
    rw [List.map_cons, List.foldr_cons, Nat.max_le, foldr_max_le_iff f rest m]
    simp only [List.mem_cons, forall_eq_or_imp]

private theorem maxWidth_foldl_eq (shape : Fri.ClaimShape) :
    shape.flatten.foldl (fun acc m => max acc m.width) 0 = Fri.maxWidth shape := by
  unfold Fri.maxWidth
  apply Nat.le_antisymm
  · rw [foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun m hm => ?_⟩
    exact ((foldr_max_le_iff (·.width) shape.flatten _).mp (Nat.le_refl _)) m hm
  · rw [foldr_max_le_iff]
    intro m hm
    exact ((foldl_max_le_iff (·.width) shape.flatten 0 _).mp (Nat.le_refl _)).2 m hm

private theorem mem_eraseDups_iff_local {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (x : α), x ∈ l.eraseDups ↔ x ∈ l := by
  intro l x
  exact List.mem_eraseDups

private theorem maxOpenings_foldl_eq (logBlowup : Nat) (shape : Fri.ClaimShape) :
    let pRefs := Fri.pointRefs logBlowup shape
    (pRefs.map (·.logHeight)).eraseDups.foldl
        (fun acc h => max acc (pRefs.countP (fun p => p.logHeight == h))) 0 =
      Fri.maxOpeningsPerHeight logBlowup shape := by
  dsimp only
  unfold Fri.maxOpeningsPerHeight
  set pRefs := Fri.pointRefs logBlowup shape
  have hcp : ∀ h : Nat, pRefs.countP (fun p => p.logHeight == h) =
      (pRefs.filter (fun q => q.logHeight == h)).length := fun h =>
    List.countP_eq_length_filter ..
  apply Nat.le_antisymm
  · rw [foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun h hh => ?_⟩
    rw [mem_eraseDups_iff_local, List.mem_map] at hh
    obtain ⟨p, hp, rfl⟩ := hh
    rw [hcp]
    exact ((foldr_max_le_iff (fun p : Fri.PointRef =>
      (pRefs.filter fun q => q.logHeight == p.logHeight).length) pRefs _).mp (Nat.le_refl _)) p hp
  · rw [foldr_max_le_iff]
    intro p hp
    have hmem : p.logHeight ∈ (pRefs.map (·.logHeight)).eraseDups :=
      (mem_eraseDups_iff_local _ _).mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
    rw [← hcp]
    exact ((foldl_max_le_iff (fun h => pRefs.countP (fun q => q.logHeight == h))
      (pRefs.map (·.logHeight)).eraseDups 0 _).mp (Nat.le_refl _)).2 p.logHeight hmem

/-- `shardFriChallenges` refines CertiFRI's `Fri.transcriptFromTensor` when `postZeta` is
non-exhausted and `values` is nonempty. -/
theorem shardFriChallenges_refines_transcriptFromTensor {postZeta : ChallengerState}
    {params : FriParams} {shape : Fri.ClaimShape} {values : Array EF}
    {proof : FriProof F EF D (PrunedPaths D) (PrunedPaths D)} {friCh : TensorFriChallenges EF}
    (hpost : postZeta.exhausted = false) (hvalsNe : values.size ≠ 0)
    (hfri : shardFriChallenges postZeta params shape values proof = some friCh) :
    let chCert := Fri.transcriptFromTensor challenger3V6Batch postZeta params shape values proof
    friCh.schedule = chCert.schedule ∧
    friCh.betas = chCert.betas ∧
    friCh.indices = chCert.indices ∧
    (friCh.powOk = true → chCert.powOk = true) := by
  unfold shardFriChallenges at hfri
  dsimp only at hfri
  obtain ⟨⟨colChals, s1⟩, hcol, hfri⟩ := option_bind_eq_some' hfri
  obtain ⟨⟨openChals, s2⟩, hopen, hfri⟩ := option_bind_eq_some' hfri
  obtain ⟨⟨betas, powOk, stF⟩, hloop, hfri⟩ := option_bind_eq_some' hfri
  have hfriEq : ({
      schedule := {
        colChallenges := colChals
        openChallenges := openChals
        colWeights := Fri.tensorWeights colChals (shape.flatten.foldl (fun acc m => max acc m.width) 0)
        openWeights := Fri.tensorWeights openChals
          (((Fri.pointRefs params.logBlowup shape).map (·.logHeight)).eraseDups.foldl
            (fun acc h => max acc ((Fri.pointRefs params.logBlowup shape).countP (fun p => p.logHeight == h))) 0)
      }
      betas := betas
      powOk := powOk && (checkPowWitnessStrict
        (challenger3V6Batch.observeAll stF (Fri.finalMessage (Fri.numRounds params shape) proof.finalPoly))
        params.queryPowBits proof.queryPowWitness).1
      indices := (challenger3V6Batch.sampleIndices (Fri.logMaxHeight params.logBlowup shape)
        params.numQueries (checkPowWitnessStrict
          (challenger3V6Batch.observeAll stF (Fri.finalMessage (Fri.numRounds params shape) proof.finalPoly))
          params.queryPowBits proof.queryPowWitness).2).toArray
    } : TensorFriChallenges EF) = friCh := Option.some.inj hfri
  subst hfriEq
  -- Step 1: initial values observation
  have hsEq : values.foldl (fun acc v => acc.observe3 (.ext v)) { postZeta with output := [] } =
      challenger3V6Batch.observeAll postZeta (values.toList.map .ext) :=
    foldl_observe3_ext_clear_output postZeta values hvalsNe
  set sObs := challenger3V6Batch.observeAll postZeta (values.toList.map .ext)
  have hsObsEx : sObs.exhausted = false := observeAll_preserves_not_exhausted _ hpost
  rw [hsEq, maxWidth_foldl_eq] at hcol
  rw [maxOpenings_foldl_eq] at hopen
  rw [maxWidth_foldl_eq, maxOpenings_foldl_eq]
  -- Step 2: TensorSchedule.sample
  obtain ⟨hcolC, hs1Ex⟩ := sampleExtManyStrict_refines_sampleExtMany _ hsObsEx hcol
  obtain ⟨hopenC, hs2Ex⟩ := sampleExtManyStrict_refines_sampleExtMany _ hs1Ex hopen
  have hschedEq : Fri.TensorSchedule.sample challenger3V6Batch sObs (Fri.maxWidth shape)
      (Fri.maxOpeningsPerHeight params.logBlowup shape) =
      ({ colChallenges := colChals
         openChallenges := openChals
         colWeights := Fri.tensorWeights colChals (Fri.maxWidth shape)
         openWeights := Fri.tensorWeights openChals (Fri.maxOpeningsPerHeight params.logBlowup shape) }, s2) := by
    unfold Fri.TensorSchedule.sample
    simp only [hcolC, hopenC, Array.toArray_toList]
  -- Step 3: Commit phase loop
  set rounds := Fri.numRounds params shape
  rw [forIn_range_eq_list_range_vr] at hloop
  obtain ⟨st, hst0, hstn, hR⟩ := forIn_option_trajectory
    (fun (s : Array EF × Bool × ChallengerState) (i : Nat) (s' : Array EF × Bool × ChallengerState) =>
      ∃ commit wit beta st1,
        proof.commitPhaseCommits[i]? = some commit ∧
        proof.commitPowWitnesses[i]? = some wit ∧
        st1 = (checkPowWitnessStrict (s.2.2.observe3 (.digest commit)) params.commitPowBits wit).2 ∧
        sampleExtStrict st1 = some (beta, s'.2.2) ∧
        s'.1 = s.1.push beta ∧
        s'.2.1 = (s.2.1 && (checkPowWitnessStrict (s.2.2.observe3 (.digest commit)) params.commitPowBits wit).1))
    (List.range rounds) (Array.mkEmpty rounds, true, s2) (betas, powOk, stF) _ hloop (by
      intro i s r hb
      split at hb
      · rename_i commit hcom
        split at hb
        · rename_i wit hwit
          obtain ⟨⟨beta, st2⟩, hse, hb⟩ := option_bind_eq_some' hb
          exact ⟨_, (Option.some.inj hb).symm, commit, wit, beta, _, hcom, hwit, rfl, hse, rfl, rfl⟩
        · cases hb
      · cases hb)
  have hcommitInv : ∀ k, k ≤ rounds →
      let c := Fri.commitPhase challenger3V6Batch params.commitPowBits
        proof.commitPhaseCommits proof.commitPowWitnesses k s2
      (st k).1 = c.1 ∧ (st k).2.2 = c.2.2 ∧ (st k).2.2.exhausted = false ∧
      ((st k).2.1 = true → c.2.1 = true) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hst0, Fri.commitPhase, hs2Ex]
    | succ k ih =>
      intro hk
      obtain ⟨ihB, ihSt, ihEx, ihPow⟩ := ih (by omega)
      obtain ⟨commit, wit, beta, st1, hcom, hwit, hst1, hse, hB', hP'⟩ :=
        hR k (by simpa using hk)
      simp only [List.getElem_range] at hcom hwit hst1 hse hB' hP'
      have hcomD : proof.commitPhaseCommits.getD k default = commit := by
        rw [Array.getD_eq_getD_getElem?, hcom]; rfl
      have hwitD : proof.commitPowWitnesses.getD k 0 = wit := by
        rw [Array.getD_eq_getD_getElem?, hwit]; rfl
      have hobsEx : ((st k).2.2.observe3 (.digest commit)).exhausted = false :=
        observe3_preserves_not_exhausted _ ihEx
      obtain ⟨hpowSt, hpowImp, hpowEx⟩ :=
        checkPowWitnessStrict_refines_checkWitness ((st k).2.2.observe3 (.digest commit))
          params.commitPowBits wit
      have hst1Ex : st1.exhausted = false := by
        rw [hst1, hpowSt]; exact hpowEx hobsEx
      obtain ⟨hbetaC, hst2Ex⟩ := sampleExtStrict_refines_challenger3V6Batch hst1Ex hse
      unfold Fri.commitPhase
      dsimp only
      rw [← ihB, ← ihSt, hcomD, hwitD]
      have hobsEq : challenger3V6Batch.observe (st k).2.2 (.digest commit) =
          (st k).2.2.observe3 (.digest commit) := rfl
      rw [hobsEq]
      have hst1Eq : (challenger3V6Batch.checkWitness ((st k).2.2.observe3 (.digest commit))
          params.commitPowBits wit).2 = st1 := by rw [hst1, hpowSt]
      rw [hst1Eq, hbetaC]
      refine ⟨hB', rfl, hst2Ex, fun hp => ?_⟩
      rw [hP', Bool.and_eq_true] at hp
      rw [Bool.and_eq_true]
      exact ⟨ihPow hp.1, hpowImp hp.2⟩
  have hstEnd : st rounds = (betas, powOk, stF) := by simpa [List.length_range] using hstn
  obtain ⟨hBetasEq, hStFEq, _, hPowImp⟩ := hcommitInv rounds (Nat.le_refl _)
  rw [hstEnd] at hBetasEq hStFEq hPowImp
  -- Step 4: Final message, query PoW, indices
  obtain ⟨hqPowSt, hqPowImp, _⟩ := checkPowWitnessStrict_refines_checkWitness
    (challenger3V6Batch.observeAll stF (Fri.finalMessage rounds proof.finalPoly))
    params.queryPowBits proof.queryPowWitness
  unfold Fri.transcriptFromTensor Fri.transcriptTailTensor
  dsimp only
  rw [hschedEq]
  dsimp only
  rw [← hBetasEq, ← hStFEq, hqPowSt]
  refine ⟨rfl, rfl, rfl, fun hp => ?_⟩
  rw [Bool.and_eq_true] at hp ⊢
  exact ⟨hPowImp hp.1, hqPowImp hp.2⟩

/-! ### 3. `verifyFriTensorWith` refines `Cryptix.CertiFRI.Fri.verifyWithTensor` (`widthsOk` from `prunedMmcs`) -/

private theorem widthsMatch_getElem? {T : Type} :
    ∀ {dims : List Dimensions} {rows : List (Array T)},
      Merkle.widthsMatch dims rows = true →
      ∀ {m : Nat} {d : Dimensions}, dims[m]? = some d →
        ∃ r, rows[m]? = some r ∧ r.size = d.width
  | [], [], _, _, _, hd => by simp at hd
  | _ :: _, [], hw, _, _, _ => by simp [Merkle.widthsMatch] at hw
  | [], _ :: _, hw, _, _, _ => by simp [Merkle.widthsMatch] at hw
  | _ :: dims, r :: rows, hw, 0, d, hd => by
    simp only [Merkle.widthsMatch, Bool.and_eq_true, beq_iff_eq] at hw
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hd ⊢
    subst hd
    exact ⟨r, rfl, hw.1⟩
  | _ :: dims, _ :: rows, hw, m + 1, d, hd => by
    simp only [Merkle.widthsMatch, Bool.and_eq_true] at hw
    simp only [List.getElem?_cons_succ] at hd ⊢
    exact widthsMatch_getElem? hw.2 hd

private theorem openingRefs_go_mem_pointRefs :
    ∀ (ps : List Fri.PointRef) (ptIdx valStart : Nat) (o : Fri.OpeningRef),
      o ∈ Fri.openingRefs.go ps ptIdx valStart →
      (⟨o.batch, o.matrix, o.logHeight, o.width⟩ : Fri.PointRef) ∈ ps
  | [], _, _, _, h => nomatch h
  | p :: ps, ptIdx, valStart, o, h => by
    simp only [Fri.openingRefs.go, List.mem_cons] at h
    rcases h with rfl | hmem
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (openingRefs_go_mem_pointRefs ps _ _ o hmem)

private theorem openingRefs_shape_info {logBlowup : Nat} {shape : Fri.ClaimShape}
    {o : Fri.OpeningRef} (ho : o ∈ Fri.openingRefs logBlowup shape) :
    o.batch < shape.length ∧
      ∃ m, (shape.getD o.batch [])[o.matrix]? = some m ∧ m.width = o.width := by
  have hp : (⟨o.batch, o.matrix, o.logHeight, o.width⟩ : Fri.PointRef) ∈
      Fri.pointRefs logBlowup shape :=
    openingRefs_go_mem_pointRefs _ 0 0 o ho
  unfold Fri.pointRefs at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨⟨mats, b⟩, hbm, hp⟩ := hp
  rw [List.mem_flatMap] at hp
  obtain ⟨⟨m, mat⟩, hmm, hrep⟩ := hp
  have heq := List.eq_of_mem_replicate hrep
  have hbGet : shape[b]? = some mats := by
    simpa using List.mem_zipIdx_iff_getElem?.mp hbm
  have hmGet : mats[mat]? = some m := by
    simpa using List.mem_zipIdx_iff_getElem?.mp hmm
  have hbLt : b < shape.length := (List.getElem?_eq_some_iff.mp hbGet).1
  have hbD : shape.getD b [] = mats := by simp [List.getD, hbGet]
  cases o
  simp only [Fri.PointRef.mk.injEq] at heq
  obtain ⟨rfl, rfl, _, rfl⟩ := heq
  exact ⟨hbLt, m, by rwa [hbD], rfl⟩

/-- Derives CertiFRI's per-query `widthsOk` check directly from `Fri.inputChecks` over
`prunedMmcs`: every accepted Merkle opening certifies `Merkle.widthsMatch`, so every
opened row has the exact matrix width required by `openingRefs`. -/
theorem widthsOk_of_inputChecks_prunedMmcs {H : MerkleHasher F D}
    {params : FriParams} {shape : Fri.ClaimShape} {commitments : Array D}
    {proof : FriProof F EF D (prunedMmcs H).MultiProof (prunedMmcs (ext3HasherSep .v6Batch)).MultiProof}
    {indices : Array Nat}
    (hIn : Fri.inputChecks (prunedMmcs H) params shape commitments proof.inputOpenings indices = true)
    {t : Nat} (ht : t < params.numQueries) :
    (Fri.openingRefs params.logBlowup shape).all (fun o =>
      (Fri.openedRow (Fri.queryRows proof t) o.batch o.matrix).size == o.width) = true := by
  rw [List.all_eq_true]
  intro o ho
  obtain ⟨hbLt, m, hmGet, hmW⟩ := openingRefs_shape_info ho
  unfold Fri.inputChecks at hIn
  rw [List.all_eq_true] at hIn
  have hbIn := hIn o.batch (List.mem_range.mpr hbLt)
  cases hc : commitments[o.batch]? with
  | none => simp [hc] at hbIn
  | some root =>
    cases hi : proof.inputOpenings[o.batch]? with
    | none => simp [hc, hi] at hbIn
    | some opening =>
      simp only [hc, hi] at hbIn
      obtain ⟨paths, _, hvo⟩ := prunedMmcs_accepts hbIn
      unfold Merkle.verifyOpenings at hvo
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hvo
      obtain ⟨⟨hrowsSz, hpathsSz⟩, hallQ⟩ := hvo
      have hindSz : (Array.ofFn (n := params.numQueries) fun t : Fin params.numQueries =>
          indices.getD t.val 0 >>>
            (Fri.logMaxHeight params.logBlowup shape -
              Merkle.maxLogHeight (Fri.batchDims params.logBlowup (shape.getD o.batch [])).toList)).size =
          params.numQueries := Array.size_ofFn
      have htQ := hallQ t (List.mem_range.mpr (by rw [hindSz]; exact ht))
      have htRows : t < opening.openedValues.size := by rw [hrowsSz, hindSz]; exact ht
      have htPaths : t < paths.size := by rw [hpathsSz, hindSz]; exact ht
      have htInd : t < (Array.ofFn (n := params.numQueries) fun t : Fin params.numQueries =>
          indices.getD t.val 0 >>>
            (Fri.logMaxHeight params.logBlowup shape -
              Merkle.maxLogHeight (Fri.batchDims params.logBlowup (shape.getD o.batch [])).toList)).size := by
        rw [hindSz]; exact ht
      simp only [Array.getElem?_eq_getElem htInd, Array.getElem?_eq_getElem htRows,
        Array.getElem?_eq_getElem htPaths] at htQ
      obtain ⟨hwm, _, _⟩ := Merkle.verifyOpening_eq_true htQ
      have hdimGet : (Fri.batchDims params.logBlowup (shape.getD o.batch [])).toList[o.matrix]? =
          some ⟨m.width, m.logDegree + params.logBlowup⟩ := by
        unfold Fri.batchDims
        rw [List.toList_toArray, List.getElem?_map, hmGet]
        rfl
      obtain ⟨row, hrowGet, hrowSz⟩ := widthsMatch_getElem? hwm hdimGet
      have hopened : Fri.openedRow (Fri.queryRows proof t) o.batch o.matrix = row := by
        unfold Fri.openedRow Fri.queryRows
        rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map, hi]
        dsimp only [Option.map_some, Option.getD_some]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem htRows]
        dsimp only [Option.getD_some]
        rw [← Array.getElem?_toList, hrowGet]
        rfl
      rw [hopened, hrowSz, hmW]
      exact beq_self_eq_true _

/-- `verifyFriTensorWith` over `prunedMmcs` refines CertiFRI's `Fri.verifyWithTensor`. -/
theorem verifyFriTensorWith_refines_verifyWithTensor
    {H : MerkleHasher F D}
    {params : FriParams} {shape : Fri.ClaimShape} {commitments : Array D}
    {points values : Array EF}
    {proof : FriProof F EF D (prunedMmcs H).MultiProof (prunedMmcs (ext3HasherSep .v6Batch)).MultiProof}
    {ch : TensorFriChallenges EF} {chCert : Fri.TensorChallenges EF}
    (hshape : Fri.shapeOk (F := F) params shape commitments points values proof = true)
    (hsched : ch.schedule = chCert.schedule)
    (hbetas : ch.betas = chCert.betas)
    (hidx : ch.indices = chCert.indices)
    (hpow : ch.powOk = true → chCert.powOk = true)
    (hv : verifyFriTensorWith (prunedMmcs H) (prunedMmcs (ext3HasherSep .v6Batch))
      params shape commitments points values proof ch = true) :
    Fri.verifyWithTensor (prunedMmcs H) (prunedMmcs (ext3HasherSep .v6Batch))
      params shape commitments points values proof chCert = true := by
  cases ch with | mk sched betas powOk indices =>
  cases chCert with | mk sched' betas' powOk' indices' =>
  dsimp only at hsched hbetas hidx hpow
  subst hsched hbetas hidx
  have hvals : values.size = (Fri.claimRefs params.logBlowup shape).length := by
    unfold Fri.shapeOk at hshape
    simp only [Bool.and_eq_true, beq_iff_eq] at hshape
    exact hshape.1.1.1.1.1.1.1.2
  rw [verifyFriTensorWith_eq_certifri_parts hvals] at hv
  dsimp only at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨hpowV, hindSzV⟩, hindLtV⟩, hInV⟩, hResV⟩, hComV⟩ := hv
  have hResAll := Array.all_eq_true.mp hResV
  unfold Fri.verifyWithTensor
  dsimp only
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨hpow hpowV, hindSzV⟩, hindLtV⟩, hInV⟩, ?_⟩, ?_⟩
  · rw [Array.all_eq_true]
    intro i hi
    have hiQ : i < params.numQueries := by simpa using hi
    have hqV := hResAll i (by simpa using hiQ)
    have hqW := widthsOk_of_inputChecks_prunedMmcs hInV hiQ
    rw [Array.getElem_ofFn] at hqV ⊢
    unfold Fri.checkQueryTensor
    dsimp only at hqV ⊢
    rw [hqW, Bool.true_and]
    exact hqV
  · rw [Array.map_ofFn] at hComV ⊢
    exact hComV

/-! ### 4. Combined per-shard PCS theorem -/

private theorem values_nonempty_of_active {sys : StarkSystem} {p : ShardProof} {zeta : EF}
    {shape : Fri.ClaimShape} {commits : Array D} {points values : Array EF}
    (hn0 : (activeCircuitIndices p.active).size ≠ 0)
    (hpcs : buildPcsInputsWithOpts? sys (activeCircuitIndices p.active) p zeta false =
      some (shape, commits, points, values)) :
    values.size ≠ 0 := by
  have hspec := buildPcsInputsWithOpts?_spec hpcs
  have hvals := buildPcsInputsWithOpts?_values_toList hpcs
  have hactLen : (Cryptix.CertiFRI.Stark.activeIndices p.active).length ≠ 0 := by
    rwa [← activeCircuitIndices_size_eq]
  have h0lt : 0 < (Cryptix.CertiFRI.Stark.activeIndices p.active).length := Nat.pos_of_ne_zero hactLen
  set ci := (Cryptix.CertiFRI.Stark.activeIndices p.active)[0]
  have hci : (Cryptix.CertiFRI.Stark.activeIndices p.active)[0]? = some ci := List.getElem?_eq_getElem h0lt
  obtain ⟨r0, r1, hrlist, hr0, _⟩ := rowsOk_two_elim (hspec.s2_rows 0 ci hci)
  have hs2pos : 0 < p.stage2OpenedValues.size := by rw [hspec.s2_size]; exact h0lt
  have hs20 : p.stage2OpenedValues.getD 0 #[] = p.stage2OpenedValues[0] := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs2pos]; rfl
  rw [hs20] at hrlist
  have hwPos : 0 < (sys.circuits.getD ci default).stage2Width := by
    unfold SysCircuit.stage2Width
    have : 1 ≤ max (sys.circuits.getD ci default).logupGroupCount 1 := Nat.le_max_right ..
    omega
  have hr0Pos : 0 < r0.size := by omega
  intro hzero
  have hnil : values.toList = [] := by
    have : values.toList.length = 0 := by simpa using hzero
    exact List.eq_nil_of_length_eq_zero this
  rw [hvals] at hnil
  have hs2Nil : p.stage2OpenedValues.toList.flatMap (fun mat => mat.toList.flatMap Array.toList) = [] := by
    simp only [List.append_eq_nil_iff] at hnil
    exact hnil.1.1.2
  have hmemMat : p.stage2OpenedValues[0] ∈ p.stage2OpenedValues.toList :=
    Array.getElem_mem_toList hs2pos
  have hmatNil : p.stage2OpenedValues[0].toList.flatMap Array.toList = [] :=
    List.flatMap_eq_nil_iff.mp hs2Nil _ hmemMat
  rw [hrlist] at hmatNil
  simp only [List.flatMap_cons, List.append_eq_nil_iff] at hmatNil
  have : r0.size = 0 := by rw [← Array.length_toList, hmatNil.1]; rfl
  omega

/-- **C6 PCS check discharged.** Every shard accepted by `buildPcsInputsWithOpts? ... false`,
`Fri.shapeOk`, `shardFriChallenges`, and `verifyFriTensorWith` passes CertiFRI's
`Fri.verifyClaimsFromTensor` on `Cryptix.CertiFRI.Stark.openingClaims`, satisfies `logMaxHeight ≤ 32`,
and matches `shardPcsShape`. -/
theorem shard_verifyClaimsFromTensor {sys : StarkSystem} {p : ShardProof}
    {postZeta : ChallengerState} {zeta : EF}
    {shape : Fri.ClaimShape} {commits : Array D} {points values : Array EF}
    {friCh : TensorFriChallenges EF}
    (hpost : postZeta.exhausted = false)
    (hn0 : (activeCircuitIndices p.active).size ≠ 0)
    (hpcs : buildPcsInputsWithOpts? sys (activeCircuitIndices p.active) p zeta false =
      some (shape, commits, points, values))
    (hfri : Fri.shapeOk (F := F) sys.params.toFriParams shape commits points values
      p.openingProof = true)
    (hfriCh : shardFriChallenges postZeta sys.params.toFriParams shape values p.openingProof =
      some friCh)
    (hvFri : verifyFriTensorWith (prunedMmcs (baseHasherSep .v6Batch))
      (prunedMmcs (ext3HasherSep .v6Batch)) sys.params.toFriParams shape commits points values
      p.openingProof friCh = true) :
    let claims := Cryptix.CertiFRI.Stark.openingClaims sys.toCertiFri p.toCertiFri zeta
    Fri.verifyClaimsFromTensor (prunedMmcs (baseHasherSep .v6Batch))
      (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch postZeta sys.toCertiFri.fri
      claims p.toCertiFri.openingProof = true ∧
    Fri.logMaxHeight sys.toCertiFri.fri.logBlowup (Fri.claimShape claims) ≤ 32 ∧
    shardPcsShape sys p = Fri.claimShape claims := by
  obtain ⟨hUnif, hShape, hComm, hPts, hVals, hShardShape⟩ := buildPcsInputs?_eq_openingClaims hpcs
  have hvalsNe : values.size ≠ 0 := values_nonempty_of_active hn0 hpcs
  obtain ⟨hSched, hBetas, hIdx, hPow⟩ :=
    shardFriChallenges_refines_transcriptFromTensor hpost hvalsNe hfriCh
  have hvw := verifyFriTensorWith_refines_verifyWithTensor hfri hSched hBetas hIdx hPow hvFri
  have hmaxH : Fri.logMaxHeight sys.params.logBlowup shape ≤ 32 := by
    unfold Fri.shapeOk at hfri
    simp only [Bool.and_eq_true] at hfri
    exact of_decide_eq_true hfri.1.1.1.1.1.1.1.1.1.1.2
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold Fri.verifyClaimsFromTensor Fri.verifyFromTensor
    rw [hUnif, hShape, hComm, hPts, hVals]
    show (true && Fri.shapeOk (F := F) sys.params.toFriParams shape commits points values p.openingProof &&
      Fri.verifyWithTensor (prunedMmcs (baseHasherSep .v6Batch))
        (prunedMmcs (ext3HasherSep .v6Batch)) sys.params.toFriParams shape commits points values
        p.openingProof (Fri.transcriptFromTensor challenger3V6Batch postZeta sys.params.toFriParams
          shape values p.openingProof)) = true
    rw [hfri, hvw]
    rfl
  · rw [hShape]
    exact hmaxH
  · rw [hShape, hShardShape]

/-- Given `logMaxHeight ≤ 32` (already discharged from `Fri.shapeOk`) and
`shardTensorChallengeCapOk sys p = true` (`kCol + kOpen ≤ 32`), CertiFRI's
`Cryptix.CertiFRI.Stark.tensorCapOk` holds. -/
theorem shard_tensorCapOk {sys : StarkSystem} {p : ShardProof} {zeta : EF}
    (hlogH : Fri.logMaxHeight sys.toCertiFri.fri.logBlowup
      (Fri.claimShape (Cryptix.CertiFRI.Stark.openingClaims sys.toCertiFri p.toCertiFri zeta)) ≤ 32)
    (hsh : shardPcsShape sys p =
      Fri.claimShape (Cryptix.CertiFRI.Stark.openingClaims sys.toCertiFri p.toCertiFri zeta))
    (hcap : shardTensorChallengeCapOk sys p = true) :
    Cryptix.CertiFRI.Stark.tensorCapOk sys.toCertiFri.fri
      (Fri.claimShape (Cryptix.CertiFRI.Stark.openingClaims sys.toCertiFri p.toCertiFri zeta)) = true := by
  unfold Cryptix.CertiFRI.Stark.tensorCapOk Cryptix.CertiFRI.Stark.defaultTensorChallengeCap
  unfold shardTensorChallengeCapOk at hcap
  rw [hsh] at hcap
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true hlogH, hcap⟩

end PcsRefinement

end Ix.Cert.MultiStark
