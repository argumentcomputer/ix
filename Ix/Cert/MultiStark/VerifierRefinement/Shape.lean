import Ix.Cert.MultiStark.VerifierRefinement.Basic
import Ix.Cert.MultiStark.VerifierRefinement.Transcript

/-! # Endpoint 1 verifier refinement, part 4a: proof shape (`C1`) and PCS input extraction

Discharges residual **C1** (`Cryptix.CertiFRI.Stark.shapeOk sys.toCertiFri p.toCertiFri = true`)
directly from `checkSystemWithFloor`, `buildPcsInputsWithOpts?`, and `Fri.shapeOk`, with zero
residual hypotheses.

Also packages `PcsInputsSpec` and `buildPcsInputsWithOpts?_spec`, which expose the exact
`ClaimShape`, commitments, opening points, opened-row dimensions, and preprocessed-slot
bijection produced by `buildPcsInputsWithOpts?` for use in `VerifierRefinement.Pcs`.
-/

namespace Ix.Cert.MultiStark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3

section ShapeRefinement

theorem forIn_range_eq_list_range_vr {m : Type → Type} [Monad m] {β : Type}
    (n : Nat) (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [:n] init f = forIn (List.range n) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have h : ([:n]).start = 0 ∧ ([:n]).size = n ∧ ([:n]).step = 1 :=
    ⟨rfl, by simp [Std.Legacy.Range.size], rfl⟩
  rw [h.1, h.2.1, h.2.2, ← List.range_eq_range']

/-- The trajectory of a `for` loop in `Option` whose body only ever yields. -/
theorem forIn_option_trajectory {α σ : Type} (R : σ → α → σ → Prop) :
    ∀ (l : List α) (init res : σ) (body : α → σ → Option (ForInStep σ)),
    forIn l init body = some res →
    (∀ a s r, body a s = some r → ∃ s', r = .yield s' ∧ R s a s') →
    ∃ st : Nat → σ, st 0 = init ∧ st l.length = res ∧
      ∀ i (hi : i < l.length), R (st i) l[i] (st (i + 1))
  | [], init, res, _, h, _ =>
    ⟨fun _ => init, rfl, Option.some.inj h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: rest, init, res, body, h, hstep => by
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := option_bind_eq_some' h
    obtain ⟨s', rfl, hR⟩ := hstep a init r hr
    obtain ⟨st, h0, hlen, hall⟩ := forIn_option_trajectory R rest s' res body h hstep
    refine ⟨fun i => if i = 0 then init else st (i - 1), rfl, ?_, ?_⟩
    · simp [hlen]
    · intro i hi
      cases i with
      | zero => simpa [h0] using hR
      | succ j =>
        have := hall j (by simp at hi; omega)
        simpa using this

private theorem ite_none_bind_eq_some_s {c : Prop} [Decidable c] {α β : Type} {f : α → Option β}
    {rest : Option β} {r : β} (h : (if c then (none : Option α) >>= f else rest) = some r) :
    ¬ c ∧ rest = some r := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem array_getD_of_getElem?_some_s {α : Type} {a : Array α} {i : Nat} {v d : α}
    (h : a[i]? = some v) : a.getD i d = v := by
  rw [Array.getD_eq_getD_getElem?, h]; rfl

private theorem eq_of_bne_false {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : ¬ ((a != b) = true)) : a = b := by
  by_cases he : a = b
  · exact he
  · exact absurd (by simp [bne, he]) h

private theorem eq_of_or2_bne_false {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {a a' : α} {b b' : β} (h : ¬ ((a != a' || b != b') = true)) : a = a' ∧ b = b' := by
  refine ⟨eq_of_bne_false (fun ha => h (by simp [ha])),
    eq_of_bne_false (fun hb => h (by simp [hb]))⟩

private theorem eq_of_or3_bne_false {α β γ : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    [BEq γ] [LawfulBEq γ] {a a' : α} {b b' : β} {c c' : γ}
    (h : ¬ ((a != a' || b != b' || c != c') = true)) : a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨eq_of_bne_false (fun ha => h (by simp [ha])),
    eq_of_bne_false (fun hb => h (by simp [hb])),
    eq_of_bne_false (fun hc => h (by simp [hc]))⟩

private theorem eq_of_or4_bne_false {α β γ δ : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    [BEq γ] [LawfulBEq γ] [BEq δ] [LawfulBEq δ] {a a' : α} {b b' : β} {c c' : γ} {d d' : δ}
    (h : ¬ ((a != a' || b != b' || c != c' || d != d') = true)) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  refine ⟨eq_of_bne_false (fun ha => h (by simp [ha])),
    eq_of_bne_false (fun hb => h (by simp [hb])),
    eq_of_bne_false (fun hc => h (by simp [hc])),
    eq_of_bne_false (fun hd => h (by simp [hd]))⟩

/-! ### Properties of `activeIndices` -/

theorem activeIndices_pairwise (active : Array Bool) :
    (Cryptix.CertiFRI.Stark.activeIndices active).Pairwise (· < ·) := by
  unfold Cryptix.CertiFRI.Stark.activeIndices
  exact (List.pairwise_lt_range).filter _

theorem activeIndices_nodup (active : Array Bool) :
    (Cryptix.CertiFRI.Stark.activeIndices active).Nodup :=
  (activeIndices_pairwise active).imp (fun h => Nat.ne_of_lt h)

theorem mem_activeIndices_iff {active : Array Bool} {ci : Nat} :
    ci ∈ Cryptix.CertiFRI.Stark.activeIndices active ↔ ci < active.size ∧ active.getD ci false = true := by
  simp [Cryptix.CertiFRI.Stark.activeIndices]

theorem list_idxOf?_eq_some_iff_of_nodup {α : Type} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) {x : α} {pos : Nat} :
    l.idxOf? x = some pos ↔ l[pos]? = some x := by
  induction l generalizing pos with
  | nil => simp [List.idxOf?]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases pos with
    | zero =>
      simp only [List.idxOf?_cons, List.getElem?_cons_zero]
      cases hax : (a == x) with
      | true =>
        have heq : a = x := beq_iff_eq.mp hax
        subst heq
        simp
      | false =>
        have hne : a ≠ x := fun h => by simp [h] at hax
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Option.some.injEq]
        constructor
        · rintro ⟨_, _, h0⟩; omega
        · intro h; exact absurd h hne
    | succ j =>
      simp only [List.idxOf?_cons, List.getElem?_cons_succ]
      cases hax : (a == x) with
      | true =>
        have heq : a = x := beq_iff_eq.mp hax
        subst heq
        simp only [↓reduceIte, Option.some.injEq, Nat.zero_ne_add_one, false_iff]
        intro hget
        exact hnd.1 (List.mem_of_getElem? hget)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Nat.succ.injEq]
        rw [← ih hnd.2]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hj; exact ⟨j, hj, rfl⟩

theorem activeIndices_idxOf?_iff_getElem? {active : Array Bool} {ci pos : Nat} :
    (Cryptix.CertiFRI.Stark.activeIndices active).idxOf? ci = some pos ↔
      (Cryptix.CertiFRI.Stark.activeIndices active)[pos]? = some ci :=
  list_idxOf?_eq_some_iff_of_nodup (activeIndices_nodup active)

theorem activeCircuitIndices_getElem?_eq (active : Array Bool) (pos : Nat) :
    (activeCircuitIndices active)[pos]? = (Cryptix.CertiFRI.Stark.activeIndices active)[pos]? := by
  rw [← activeCircuitIndices_toList, Array.getElem?_toList]

theorem activeCircuitIndices_size_eq (active : Array Bool) :
    (activeCircuitIndices active).size = (Cryptix.CertiFRI.Stark.activeIndices active).length := by
  rw [← activeCircuitIndices_toList, Array.length_toList]

/-! ### Canonical PCS shapes and point lists -/

def s1ShapeOf (sys : StarkSystem) (p : ShardProof) : List Fri.MatrixShape :=
  (Cryptix.CertiFRI.Stark.activeIndices p.active).zipIdx.map fun (ci, pos) =>
    let c := sys.circuits.getD ci default
    { logDegree := p.logDegrees.getD pos 0, width := c.mainWidth, numPoints := 2 }

def s2ShapeOf (sys : StarkSystem) (p : ShardProof) : List Fri.MatrixShape :=
  (Cryptix.CertiFRI.Stark.activeIndices p.active).zipIdx.map fun (ci, pos) =>
    let c := sys.circuits.getD ci default
    { logDegree := p.logDegrees.getD pos 0, width := c.stage2Width, numPoints := 2 }

def qShapeOf (sys : StarkSystem) (p : ShardProof) : List Fri.MatrixShape :=
  (Cryptix.CertiFRI.Stark.activeIndices p.active).zipIdx.map fun (ci, pos) =>
    let c := sys.circuits.getD ci default
    { logDegree := p.logDegrees.getD pos 0, width := 3 * c.quotientDegree, numPoints := 1 }

def prepShapeOf (sys : StarkSystem) (p : ShardProof) : List Fri.MatrixShape :=
  let act := Cryptix.CertiFRI.Stark.activeIndices p.active
  (List.range sys.circuits.size).filterMap fun ci =>
    if (sys.preprocessedIndices.getD ci none).isNone then none
    else
      let c := sys.circuits.getD ci default
      match act.idxOf? ci with
      | some pos => some { logDegree := p.logDegrees.getD pos 0, width := c.preprocessedWidth, numPoints := 2 }
      | none => some { logDegree := Nat.log2 c.preprocessedHeight, width := c.preprocessedWidth, numPoints := 1 }

def twoPointsOf (p : ShardProof) (zeta : EF) : List EF :=
  (Cryptix.CertiFRI.Stark.activeIndices p.active).zipIdx.flatMap fun (_, pos) =>
    let ld := p.logDegrees.getD pos 0
    [zeta, Cryptix.CertiFRI.Stark.nextPoint (F := F) ld zeta]

def qPointsOf (p : ShardProof) (zeta : EF) : List EF :=
  (Cryptix.CertiFRI.Stark.activeIndices p.active).zipIdx.flatMap fun _ => [zeta]

def prepPointsOf (sys : StarkSystem) (p : ShardProof) (zeta : EF) : List EF :=
  let act := Cryptix.CertiFRI.Stark.activeIndices p.active
  ((List.range sys.circuits.size).filterMap fun ci =>
    if (sys.preprocessedIndices.getD ci none).isNone then none
    else
      match act.idxOf? ci with
      | some pos => some [zeta, Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta]
      | none => some [zeta]).flatten

private theorem rowsOk_two {rows : Array (Array EF)} {p0 p1 : Array EF} {w : Nat}
    (hsz : rows.size = 2) (h0 : rows[0]? = some p0) (h1 : rows[1]? = some p1)
    (hw0 : p0.size = w) (hw1 : p1.size = w) :
    Cryptix.CertiFRI.Stark.rowsOk rows 2 w = true := by
  unfold Cryptix.CertiFRI.Stark.rowsOk
  rw [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true]
  refine ⟨hsz, fun i hi => ?_⟩
  have hlt : i < 2 := by omega
  have hget : rows[i]? = some rows[i] := Array.getElem?_eq_getElem hi
  interval_cases i
  · rw [h0] at hget; cases hget; exact beq_iff_eq.mpr hw0
  · rw [h1] at hget; cases hget; exact beq_iff_eq.mpr hw1

private theorem rowsOk_one {rows : Array (Array EF)} {p0 : Array EF} {w : Nat}
    (hsz : rows.size = 1) (h0 : rows[0]? = some p0) (hw0 : p0.size = w) :
    Cryptix.CertiFRI.Stark.rowsOk rows 1 w = true := by
  unfold Cryptix.CertiFRI.Stark.rowsOk
  rw [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true]
  refine ⟨hsz, fun i hi => ?_⟩
  have hlt : i < 1 := by omega
  have hget : rows[i]? = some rows[i] := Array.getElem?_eq_getElem hi
  interval_cases i
  rw [h0] at hget; cases hget; exact beq_iff_eq.mpr hw0

private theorem list_zipIdx_take_add_one {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).zipIdx = (l.take k).zipIdx ++ [(l[k], k)] := by
  have hlen : (l.take k).length = k := List.length_take_of_le (by omega)
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.zipIdx_append, hlen]
  simp [List.zipIdx_cons]

/-- Exact structural facts certified by `buildPcsInputsWithOpts? ... false = some (...)`. -/
structure PcsInputsSpec (sys : StarkSystem) (p : ShardProof) (zeta : EF)
    (shape : Fri.ClaimShape) (commits : Array D) (points : Array EF) : Prop where
  active_size : p.active.size = sys.circuits.size
  prepIdx_size : sys.preprocessedIndices.size = sys.circuits.size
  s1_size : p.stage1OpenedValues.size = (Cryptix.CertiFRI.Stark.activeIndices p.active).length
  s2_size : p.stage2OpenedValues.size = (Cryptix.CertiFRI.Stark.activeIndices p.active).length
  q_size : p.quotientOpenedValues.size = (Cryptix.CertiFRI.Stark.activeIndices p.active).length
  ld_size : p.logDegrees.size = (Cryptix.CertiFRI.Stark.activeIndices p.active).length
  s1Commit_size : p.commitments.stage1Trace.size = 1
  s2Commit_size : p.commitments.stage2Trace.size = 1
  qCommit_size : p.commitments.quotientChunks.size = 1
  s1_rows : ∀ pos ci, (Cryptix.CertiFRI.Stark.activeIndices p.active)[pos]? = some ci →
    Cryptix.CertiFRI.Stark.rowsOk (p.stage1OpenedValues.getD pos #[]) 2
      (sys.circuits.getD ci default).mainWidth = true
  s2_rows : ∀ pos ci, (Cryptix.CertiFRI.Stark.activeIndices p.active)[pos]? = some ci →
    Cryptix.CertiFRI.Stark.rowsOk (p.stage2OpenedValues.getD pos #[]) 2
      (sys.circuits.getD ci default).stage2Width = true
  q_rows : ∀ pos ci, (Cryptix.CertiFRI.Stark.activeIndices p.active)[pos]? = some ci →
    Cryptix.CertiFRI.Stark.rowsOk (p.quotientOpenedValues.getD pos #[]) 1
      (3 * (sys.circuits.getD ci default).quotientDegree) = true
  prep_cases :
    (sys.preprocessedCommit = none ∧ p.preprocessedOpenedValues = none ∧
      shape = [s1ShapeOf sys p, s2ShapeOf sys p, qShapeOf sys p] ∧
      commits = #[p.toCertiFri.stage1Commit, p.toCertiFri.stage2Commit,
        p.toCertiFri.quotientCommit] ∧
      points.toList = twoPointsOf p zeta ++ twoPointsOf p zeta ++ qPointsOf p zeta) ∨
    (∃ prepCap prepOpened,
      sys.preprocessedCommit = some prepCap ∧
      p.preprocessedOpenedValues = some prepOpened ∧
      prepCap.size = 1 ∧
      prepOpened.size = (sys.preprocessedIndices.toList.filter Option.isSome).length ∧
      (∀ ci, ci < sys.circuits.size → ∀ slot,
        sys.preprocessedIndices.getD ci none = some slot →
        slot = ((sys.preprocessedIndices.toList.take ci).filter Option.isSome).length ∧
        ∃ pos, (Cryptix.CertiFRI.Stark.activeIndices p.active).idxOf? ci = some pos ∧
          (sys.circuits.getD ci default).preprocessedHeight ≠ 0 ∧
          2 ^ (p.logDegrees.getD pos 0) = (sys.circuits.getD ci default).preprocessedHeight ∧
          Cryptix.CertiFRI.Stark.rowsOk (prepOpened.getD slot #[]) 2
            (sys.circuits.getD ci default).preprocessedWidth = true) ∧
      shape = [s1ShapeOf sys p, s2ShapeOf sys p, qShapeOf sys p, prepShapeOf sys p] ∧
      commits = #[p.toCertiFri.stage1Commit, p.toCertiFri.stage2Commit,
        p.toCertiFri.quotientCommit, prepCap.getD 0 default] ∧
      points.toList = twoPointsOf p zeta ++ twoPointsOf p zeta ++
        qPointsOf p zeta ++ prepPointsOf sys p zeta)

/-- Unpack every invariant established by `buildPcsInputsWithOpts? ... false = some (...)`. -/
theorem buildPcsInputsWithOpts?_spec {sys : StarkSystem} {p : ShardProof} {zeta : EF}
    {shape : Fri.ClaimShape} {commits : Array D} {points values : Array EF}
    (hpcs : buildPcsInputsWithOpts? sys (activeCircuitIndices p.active) p zeta false =
      some (shape, commits, points, values)) :
    PcsInputsSpec sys p zeta shape commits points := by
  set act := Cryptix.CertiFRI.Stark.activeIndices p.active
  have hactLen : (activeCircuitIndices p.active).size = act.length :=
    activeCircuitIndices_size_eq p.active
  unfold buildPcsInputsWithOpts? at hpcs
  dsimp only at hpcs
  obtain ⟨hsz0, hpcs⟩ := ite_none_bind_eq_some_s hpcs
  obtain ⟨hsz1, hpcs⟩ := ite_none_bind_eq_some_s hpcs
  obtain ⟨hsz2, hpcs⟩ := ite_none_bind_eq_some_s hpcs
  obtain ⟨hActSz, hPrepIdxSz⟩ := eq_of_or2_bne_false hsz0
  obtain ⟨hS1Sz, hS2Sz, hQSz, hLdSz⟩ := eq_of_or4_bne_false hsz1
  obtain ⟨hC1Sz, hC2Sz, hCQSz⟩ := eq_of_or3_bne_false hsz2
  -- Round 0 loop: stage 1
  obtain ⟨⟨s1Shape, pts1⟩, hloop1, hpcs⟩ := option_bind_eq_some' hpcs
  rw [forIn_range_eq_list_range_vr] at hloop1
  obtain ⟨st1, hst1_0, hst1_n, hR1⟩ := forIn_option_trajectory
    (fun (s : List Fri.MatrixShape × Array EF) (pos : Nat) (s' : List Fri.MatrixShape × Array EF) =>
      ∃ ci c ld,
        act[pos]? = some ci ∧ sys.circuits[ci]? = some c ∧ p.logDegrees[pos]? = some ld ∧
        Cryptix.CertiFRI.Stark.rowsOk (p.stage1OpenedValues.getD pos #[]) 2 c.mainWidth = true ∧
        s'.1 = s.1 ++ [{ logDegree := ld, width := c.mainWidth, numPoints := 2 }] ∧
        s'.2.toList = s.2.toList ++ [zeta, Cryptix.CertiFRI.Stark.nextPoint (F := F) ld zeta])
    (List.range (activeCircuitIndices p.active).size) ([], #[]) (s1Shape, pts1) _ hloop1 (by
      intro pos s r hb
      obtain ⟨ci, hci, hb⟩ := option_bind_eq_some' hb
      obtain ⟨c, hc, hb⟩ := option_bind_eq_some' hb
      obtain ⟨ld, hld, hb⟩ := option_bind_eq_some' hb
      obtain ⟨pts, hpts, hb⟩ := option_bind_eq_some' hb
      obtain ⟨hptsz, hb⟩ := ite_none_bind_eq_some_s hb
      obtain ⟨p0, hp0, hb⟩ := option_bind_eq_some' hb
      obtain ⟨p1, hp1, hb⟩ := option_bind_eq_some' hb
      obtain ⟨hw, hb⟩ := ite_none_bind_eq_some_s hb
      obtain ⟨hw0, hw1⟩ := eq_of_or2_bne_false hw
      have hci' : act[pos]? = some ci := by rwa [← activeCircuitIndices_getElem?_eq]
      have hrows : Cryptix.CertiFRI.Stark.rowsOk (p.stage1OpenedValues.getD pos #[]) 2 c.mainWidth = true := by
        rw [array_getD_of_getElem?_some_s hpts]
        exact rowsOk_two (eq_of_bne_false hptsz) hp0 hp1 hw0 hw1
      refine ⟨_, (Option.some.inj hb).symm, ci, c, ld, hci', hc, hld, hrows, rfl, ?_⟩
      simp only [Array.toList_push, List.append_assoc]
      rfl)
  have hS1_rows : ∀ pos ci, act[pos]? = some ci →
      Cryptix.CertiFRI.Stark.rowsOk (p.stage1OpenedValues.getD pos #[]) 2
        (sys.circuits.getD ci default).mainWidth = true := by
    intro pos ci hci
    have hpos : pos < act.length := (List.getElem?_eq_some_iff.mp hci).1
    obtain ⟨ci', c, _, hci', hc, _, hrows, _, _⟩ := hR1 pos (by simpa [hactLen] using hpos)
    simp only [List.getElem_range] at hci' hrows
    rw [hci] at hci'; cases hci'
    rwa [array_getD_of_getElem?_some_s hc]
  have hS1_eq : s1Shape = s1ShapeOf sys p ∧ pts1.toList = twoPointsOf p zeta := by
    have hgo : ∀ k, k ≤ act.length →
        (st1 k).1 = ((act.take k).zipIdx.map fun (ci, pos) =>
          { logDegree := p.logDegrees.getD pos 0,
            width := (sys.circuits.getD ci default).mainWidth, numPoints := 2 }) ∧
        (st1 k).2.toList = ((act.take k).zipIdx.flatMap fun (_, pos) =>
          [zeta, Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta]) := by
      intro k
      induction k with
      | zero => intro _; simp [hst1_0]
      | succ k ih =>
        intro hk
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        obtain ⟨ci, c, ld, hci, hc, hld, _, hs1, hs2⟩ := hR1 k (by simpa [hactLen] using hk)
        simp only [List.getElem_range] at hci hld hs1 hs2
        have hget : act[k]'(by omega) = ci := by
          rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hci; exact hci
        rw [list_zipIdx_take_add_one act k (by omega), hget, List.map_append, List.flatMap_append,
          List.map_singleton, List.flatMap_singleton, hs1, hs2, ih1, ih2]
        dsimp only
        rw [array_getD_of_getElem?_some_s hc, array_getD_of_getElem?_some_s hld]
        exact ⟨rfl, rfl⟩
    obtain ⟨h1, h2⟩ := hgo act.length (Nat.le_refl _)
    have hst : st1 act.length = (s1Shape, pts1) := by simpa [hactLen, List.length_range] using hst1_n
    rw [hst, List.take_length] at h1 h2
    exact ⟨h1, h2⟩
  -- Round 1 loop: stage 2
  obtain ⟨⟨s2Shape, pts2⟩, hloop2, hpcs⟩ := option_bind_eq_some' hpcs
  rw [forIn_range_eq_list_range_vr] at hloop2
  obtain ⟨st2, hst2_0, hst2_n, hR2⟩ := forIn_option_trajectory
    (fun (s : List Fri.MatrixShape × Array EF) (pos : Nat) (s' : List Fri.MatrixShape × Array EF) =>
      ∃ ci c ld,
        act[pos]? = some ci ∧ sys.circuits[ci]? = some c ∧ p.logDegrees[pos]? = some ld ∧
        Cryptix.CertiFRI.Stark.rowsOk (p.stage2OpenedValues.getD pos #[]) 2 c.stage2Width = true ∧
        s'.1 = s.1 ++ [{ logDegree := ld, width := c.stage2Width, numPoints := 2 }] ∧
        s'.2.toList = s.2.toList ++ [zeta, Cryptix.CertiFRI.Stark.nextPoint (F := F) ld zeta])
    (List.range (activeCircuitIndices p.active).size) ([], pts1) (s2Shape, pts2) _ hloop2 (by
      intro pos s r hb
      obtain ⟨ci, hci, hb⟩ := option_bind_eq_some' hb
      obtain ⟨c, hc, hb⟩ := option_bind_eq_some' hb
      obtain ⟨ld, hld, hb⟩ := option_bind_eq_some' hb
      obtain ⟨pts, hpts, hb⟩ := option_bind_eq_some' hb
      obtain ⟨hptsz, hb⟩ := ite_none_bind_eq_some_s hb
      obtain ⟨p0, hp0, hb⟩ := option_bind_eq_some' hb
      obtain ⟨p1, hp1, hb⟩ := option_bind_eq_some' hb
      obtain ⟨hw, hb⟩ := ite_none_bind_eq_some_s hb
      obtain ⟨hw0, hw1⟩ := eq_of_or2_bne_false hw
      have hci' : act[pos]? = some ci := by rwa [← activeCircuitIndices_getElem?_eq]
      have hrows : Cryptix.CertiFRI.Stark.rowsOk (p.stage2OpenedValues.getD pos #[]) 2 c.stage2Width = true := by
        rw [array_getD_of_getElem?_some_s hpts]
        exact rowsOk_two (eq_of_bne_false hptsz) hp0 hp1 hw0 hw1
      refine ⟨_, (Option.some.inj hb).symm, ci, c, ld, hci', hc, hld, hrows, rfl, ?_⟩
      simp only [Array.toList_push, List.append_assoc]
      rfl)
  have hS2_rows : ∀ pos ci, act[pos]? = some ci →
      Cryptix.CertiFRI.Stark.rowsOk (p.stage2OpenedValues.getD pos #[]) 2
        (sys.circuits.getD ci default).stage2Width = true := by
    intro pos ci hci
    have hpos : pos < act.length := (List.getElem?_eq_some_iff.mp hci).1
    obtain ⟨ci', c, _, hci', hc, _, hrows, _, _⟩ := hR2 pos (by simpa [hactLen] using hpos)
    simp only [List.getElem_range] at hci' hrows
    rw [hci] at hci'; cases hci'
    rwa [array_getD_of_getElem?_some_s hc]
  have hS2_eq : s2Shape = s2ShapeOf sys p ∧
      pts2.toList = twoPointsOf p zeta ++ twoPointsOf p zeta := by
    have hgo : ∀ k, k ≤ act.length →
        (st2 k).1 = ((act.take k).zipIdx.map fun (ci, pos) =>
          { logDegree := p.logDegrees.getD pos 0,
            width := (sys.circuits.getD ci default).stage2Width, numPoints := 2 }) ∧
        (st2 k).2.toList = pts1.toList ++ ((act.take k).zipIdx.flatMap fun (_, pos) =>
          [zeta, Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta]) := by
      intro k
      induction k with
      | zero => intro _; simp [hst2_0]
      | succ k ih =>
        intro hk
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        obtain ⟨ci, c, ld, hci, hc, hld, _, hs1, hs2⟩ := hR2 k (by simpa [hactLen] using hk)
        simp only [List.getElem_range] at hci hld hs1 hs2
        have hget : act[k]'(by omega) = ci := by
          rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hci; exact hci
        rw [list_zipIdx_take_add_one act k (by omega), hget, List.map_append, List.flatMap_append,
          List.map_singleton, List.flatMap_singleton, hs1, hs2, ih1, ih2]
        dsimp only
        rw [array_getD_of_getElem?_some_s hc, array_getD_of_getElem?_some_s hld, List.append_assoc]
        exact ⟨rfl, rfl⟩
    obtain ⟨h1, h2⟩ := hgo act.length (Nat.le_refl _)
    have hst : st2 act.length = (s2Shape, pts2) := by simpa [hactLen, List.length_range] using hst2_n
    rw [hst, List.take_length] at h1 h2
    rw [hS1_eq.2] at h2
    exact ⟨h1, h2⟩
  -- Round 2 loop: quotient
  obtain ⟨⟨qShape, pts3⟩, hloop3, hpcs⟩ := option_bind_eq_some' hpcs
  rw [forIn_range_eq_list_range_vr] at hloop3
  obtain ⟨st3, hst3_0, hst3_n, hR3⟩ := forIn_option_trajectory
    (fun (s : List Fri.MatrixShape × Array EF) (pos : Nat) (s' : List Fri.MatrixShape × Array EF) =>
      ∃ ci c ld,
        act[pos]? = some ci ∧ sys.circuits[ci]? = some c ∧ p.logDegrees[pos]? = some ld ∧
        Cryptix.CertiFRI.Stark.rowsOk (p.quotientOpenedValues.getD pos #[]) 1 (3 * c.quotientDegree) = true ∧
        s'.1 = s.1 ++ [{ logDegree := ld, width := 3 * c.quotientDegree, numPoints := 1 }] ∧
        s'.2.toList = s.2.toList ++ [zeta])
    (List.range (activeCircuitIndices p.active).size) ([], pts2) (qShape, pts3) _ hloop3 (by
      intro pos s r hb
      obtain ⟨ci, hci, hb⟩ := option_bind_eq_some' hb
      obtain ⟨c, hc, hb⟩ := option_bind_eq_some' hb
      obtain ⟨ld, hld, hb⟩ := option_bind_eq_some' hb
      obtain ⟨pts, hpts, hb⟩ := option_bind_eq_some' hb
      obtain ⟨hptsz, hb⟩ := ite_none_bind_eq_some_s hb
      obtain ⟨p0, hp0, hb⟩ := option_bind_eq_some' hb
      obtain ⟨hw, hb⟩ := ite_none_bind_eq_some_s hb
      have hci' : act[pos]? = some ci := by rwa [← activeCircuitIndices_getElem?_eq]
      have hrows : Cryptix.CertiFRI.Stark.rowsOk (p.quotientOpenedValues.getD pos #[]) 1
          (3 * c.quotientDegree) = true := by
        rw [array_getD_of_getElem?_some_s hpts]
        exact rowsOk_one (eq_of_bne_false hptsz) hp0 (eq_of_bne_false hw)
      refine ⟨_, (Option.some.inj hb).symm, ci, c, ld, hci', hc, hld, hrows, rfl, ?_⟩
      simp only [Array.toList_push])
  have hQ_rows : ∀ pos ci, act[pos]? = some ci →
      Cryptix.CertiFRI.Stark.rowsOk (p.quotientOpenedValues.getD pos #[]) 1
        (3 * (sys.circuits.getD ci default).quotientDegree) = true := by
    intro pos ci hci
    have hpos : pos < act.length := (List.getElem?_eq_some_iff.mp hci).1
    obtain ⟨ci', c, _, hci', hc, _, hrows, _, _⟩ := hR3 pos (by simpa [hactLen] using hpos)
    simp only [List.getElem_range] at hci' hrows
    rw [hci] at hci'; cases hci'
    rwa [array_getD_of_getElem?_some_s hc]
  have hQ_eq : qShape = qShapeOf sys p ∧
      pts3.toList = twoPointsOf p zeta ++ twoPointsOf p zeta ++ qPointsOf p zeta := by
    have hgo : ∀ k, k ≤ act.length →
        (st3 k).1 = ((act.take k).zipIdx.map fun (ci, pos) =>
          { logDegree := p.logDegrees.getD pos 0,
            width := 3 * (sys.circuits.getD ci default).quotientDegree, numPoints := 1 }) ∧
        (st3 k).2.toList = pts2.toList ++ ((act.take k).zipIdx.flatMap fun _ => [zeta]) := by
      intro k
      induction k with
      | zero => intro _; simp [hst3_0]
      | succ k ih =>
        intro hk
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        obtain ⟨ci, c, ld, hci, hc, hld, _, hs1, hs2⟩ := hR3 k (by simpa [hactLen] using hk)
        simp only [List.getElem_range] at hci hld hs1 hs2
        have hget : act[k]'(by omega) = ci := by
          rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hci; exact hci
        rw [list_zipIdx_take_add_one act k (by omega), hget, List.map_append, List.flatMap_append,
          List.map_singleton, List.flatMap_singleton, hs1, hs2, ih1, ih2]
        dsimp only
        rw [array_getD_of_getElem?_some_s hc, array_getD_of_getElem?_some_s hld, List.append_assoc]
        exact ⟨rfl, rfl⟩
    obtain ⟨h1, h2⟩ := hgo act.length (Nat.le_refl _)
    have hst : st3 act.length = (qShape, pts3) := by simpa [hactLen, List.length_range] using hst3_n
    rw [hst, List.take_length] at h1 h2
    rw [hS2_eq.2] at h2
    exact ⟨h1, h2⟩
  -- Commitments
  obtain ⟨s1Root, hs1Root, hpcs⟩ := option_bind_eq_some' hpcs
  obtain ⟨s2Root, hs2Root, hpcs⟩ := option_bind_eq_some' hpcs
  obtain ⟨qRoot, hqRoot, hpcs⟩ := option_bind_eq_some' hpcs
  have hs1R : s1Root = p.toCertiFri.stage1Commit :=
    (array_getD_of_getElem?_some_s hs1Root).symm
  have hs2R : s2Root = p.toCertiFri.stage2Commit :=
    (array_getD_of_getElem?_some_s hs2Root).symm
  have hqR : qRoot = p.toCertiFri.quotientCommit :=
    (array_getD_of_getElem?_some_s hqRoot).symm
  refine ⟨hActSz, hPrepIdxSz, by rwa [← hactLen], by rwa [← hactLen], by rwa [← hactLen],
    by rwa [← hactLen], hC1Sz, hC2Sz, hCQSz, hS1_rows, hS2_rows, hQ_rows, ?_⟩
  -- Round 3: optional preprocessed traces
  cases hpc : sys.preprocessedCommit <;> cases hpo : p.preprocessedOpenedValues <;>
    simp only [hpc, hpo] at hpcs
  · -- none, none
    have hpcs' := Option.some.inj hpcs
    simp only [Prod.mk.injEq] at hpcs'
    obtain ⟨rfl, rfl, rfl, _⟩ := hpcs'
    left
    exact ⟨rfl, rfl, by rw [hS1_eq.1, hS2_eq.1, hQ_eq.1], by rw [hs1R, hs2R, hqR], hQ_eq.2⟩
  · cases hpcs
  · cases hpcs
  · -- some prepCap, some prepOpened
    rename_i prepCap prepOpened
    obtain ⟨hcapSz', hpcs⟩ := ite_none_bind_eq_some_s hpcs
    have hcapSz : prepCap.size = 1 := eq_of_bne_false hcapSz'
    obtain ⟨prepRoot, hprepRoot, hpcs⟩ := option_bind_eq_some' hpcs
    have hprepR : prepRoot = prepCap.getD 0 default :=
      (array_getD_of_getElem?_some_s hprepRoot).symm
    -- Build activePos lookup table
    obtain ⟨activePos, hloopAP, hpcs⟩ := option_bind_eq_some' hpcs
    rw [forIn_range_eq_list_range_vr] at hloopAP
    obtain ⟨stAP, hAP0, hAPn, hRAP⟩ := forIn_option_trajectory
      (fun (arr : Array (Option Nat)) (pos : Nat) (arr' : Array (Option Nat)) =>
        ∃ ci, act[pos]? = some ci ∧ ci < arr.size ∧ arr' = arr.setIfInBounds ci (some pos))
      (List.range (activeCircuitIndices p.active).size)
      (Array.replicate sys.circuits.size none) activePos _ hloopAP (by
        intro pos arr r hb
        obtain ⟨ci, hci, hb⟩ := option_bind_eq_some' hb
        obtain ⟨hlt, hb⟩ := ite_none_bind_eq_some_s hb
        have hci' : act[pos]? = some ci := by rwa [← activeCircuitIndices_getElem?_eq]
        exact ⟨_, (Option.some.inj hb).symm, ci, hci', by omega, rfl⟩)
    have hAP_spec : ∀ k, k ≤ act.length →
        (stAP k).size = sys.circuits.size ∧
        ∀ ci, ci < sys.circuits.size → (stAP k)[ci]? = some ((act.take k).idxOf? ci) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨by simp [hAP0], fun ci hci => ?_⟩
        rw [hAP0, Array.getElem?_eq_getElem (by simpa using hci), Array.getElem_replicate]
        simp [List.idxOf?]
      | succ k ih =>
        intro hk
        obtain ⟨ihSz, ihGet⟩ := ih (by omega)
        obtain ⟨ci0, hci0, hlt0, hset⟩ := hRAP k (by simpa [hactLen] using hk)
        simp only [List.getElem_range] at hci0
        have hget : act[k]'(by omega) = ci0 := by
          rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hci0; exact hci0
        have hci0Lt : ci0 < sys.circuits.size := by omega
        have hnd : (act.take (k + 1)).Nodup := (activeIndices_nodup p.active).sublist (List.take_sublist _ _)
        refine ⟨by rw [hset, Array.size_setIfInBounds, ihSz], fun ci hci => ?_⟩
        rw [hset]
        by_cases heq : ci = ci0
        · subst heq
          have hidx : (act.take (k + 1)).idxOf? ci = some k := by
            rw [list_idxOf?_eq_some_iff_of_nodup hnd, List.getElem?_take_of_lt (by omega)]
            exact hci0
          rw [hidx, Array.getElem?_setIfInBounds_self]
          simp [show ci < (stAP k).size by omega]
        · have hidx : (act.take (k + 1)).idxOf? ci = (act.take k).idxOf? ci := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, hget]
            cases hprev : (act.take k).idxOf? ci with
            | some j =>
              have hj : (act.take k)[j]? = some ci :=
                (list_idxOf?_eq_some_iff_of_nodup ((activeIndices_nodup p.active).sublist
                  (List.take_sublist _ _))).mp hprev
              have hjlt : j < (act.take k).length := (List.getElem?_eq_some_iff.mp hj).1
              have hnd' : (act.take k ++ [ci0]).Nodup := by
                rwa [List.take_add_one, List.getElem?_eq_getElem (by omega),
                  Option.toList_some, hget] at hnd
              rw [list_idxOf?_eq_some_iff_of_nodup hnd', List.getElem?_append_left hjlt]
              exact hj
            | none =>
              rw [List.idxOf?_eq_none_iff] at hprev ⊢
              intro hmem
              rcases List.mem_append.mp hmem with hm | hm
              · exact hprev hm
              · exact heq (List.mem_singleton.mp hm)
          rw [hidx, Array.getElem?_setIfInBounds_ne (Ne.symm heq)]
          exact ihGet ci hci
    have hAP_get : ∀ ci, ci < sys.circuits.size → activePos[ci]? = some (act.idxOf? ci) := by
      intro ci hci
      have h1 := (hAP_spec act.length (Nat.le_refl _)).2 ci hci
      have hst : stAP act.length = activePos := by simpa [hactLen, List.length_range] using hAPn
      rw [hst, List.take_length] at h1
      exact h1
    -- Preprocessed circuit loop
    obtain ⟨⟨pts4, prepShape, expectedSlot⟩, hloopP, hpcs⟩ := option_bind_eq_some' hpcs
    obtain ⟨hpoSz', hpcs⟩ := ite_none_bind_eq_some_s hpcs
    have hpcs' := Option.some.inj hpcs
    simp only [Prod.mk.injEq] at hpcs'
    obtain ⟨hShapeOut, hCommOut, hPtsOut, _⟩ := hpcs'
    rw [forIn_range_eq_list_range_vr] at hloopP
    obtain ⟨stP, hP0, hPn, hRP⟩ := forIn_option_trajectory
      (fun (s : Array EF × List Fri.MatrixShape × Nat) (ci : Nat)
           (s' : Array EF × List Fri.MatrixShape × Nat) =>
        match sys.preprocessedIndices.getD ci none with
        | none => s' = s
        | some slot =>
          slot = s.2.2 ∧
          ∃ pos, act.idxOf? ci = some pos ∧
            (sys.circuits.getD ci default).preprocessedHeight ≠ 0 ∧
            2 ^ (p.logDegrees.getD pos 0) = (sys.circuits.getD ci default).preprocessedHeight ∧
            Cryptix.CertiFRI.Stark.rowsOk (prepOpened.getD slot #[]) 2
              (sys.circuits.getD ci default).preprocessedWidth = true ∧
            s'.2.1 = s.2.1 ++ [Fri.MatrixShape.mk (p.logDegrees.getD pos 0)
              (sys.circuits.getD ci default).preprocessedWidth 2] ∧
            s'.2.2 = s.2.2 + 1 ∧
            s'.1.toList = s.1.toList ++
              [zeta, Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta])
      (List.range sys.circuits.size) (pts3, [], 0) (pts4, prepShape, expectedSlot) _ hloopP (by
        intro ci s r hb
        obtain ⟨slotOpt, hslotOpt, hb⟩ := option_bind_eq_some' hb
        have hslotD : sys.preprocessedIndices.getD ci none = slotOpt :=
          array_getD_of_getElem?_some_s hslotOpt
        cases slotOpt with
        | none =>
          refine ⟨s, (Option.some.inj hb).symm, ?_⟩
          rw [hslotD]
        | some slot =>
          obtain ⟨hslotEq', hb⟩ := ite_none_bind_eq_some_s hb
          have hslotEq : slot = s.2.2 := eq_of_bne_false hslotEq'
          obtain ⟨c, hc, hb⟩ := option_bind_eq_some' hb
          obtain ⟨hph0', hb⟩ := ite_none_bind_eq_some_s hb
          have hph0 : c.preprocessedHeight ≠ 0 := fun h0 => hph0' (by simp [h0])
          obtain ⟨hpow', hb⟩ := ite_none_bind_eq_some_s hb
          have hpow : 2 ^ Nat.log2 c.preprocessedHeight = c.preprocessedHeight := by
            have := eq_of_bne_false hpow'
            simpa [Nat.shiftLeft_eq, Nat.one_mul] using this
          obtain ⟨pts, hpts, hb⟩ := option_bind_eq_some' hb
          obtain ⟨posOpt, hposOpt, hb⟩ := option_bind_eq_some' hb
          have hciLt : ci < sys.circuits.size := (Array.getElem?_eq_some_iff.mp hc).1
          have hposEq : posOpt = act.idxOf? ci := by
            have := hAP_get ci hciLt
            rw [this] at hposOpt
            exact (Option.some.inj hposOpt).symm
          cases posOpt with
          | none =>
            simp only [Bool.not_false, ↓reduceIte] at hb
            obtain ⟨_, hn, _⟩ := option_bind_eq_some' hb
            cases hn
          | some pos =>
            obtain ⟨ld, hld, hb⟩ := option_bind_eq_some' hb
            obtain ⟨hldEq', hb⟩ := ite_none_bind_eq_some_s hb
            have hldEq : ld = Nat.log2 c.preprocessedHeight := eq_of_bne_false hldEq'
            obtain ⟨hptsz', hb⟩ := ite_none_bind_eq_some_s hb
            obtain ⟨p0, hp0, hb⟩ := option_bind_eq_some' hb
            obtain ⟨p1, hp1, hb⟩ := option_bind_eq_some' hb
            obtain ⟨hw', hb⟩ := ite_none_bind_eq_some_s hb
            obtain ⟨hw0, hw1⟩ := eq_of_or2_bne_false hw'
            have hcD : sys.circuits.getD ci default = c := array_getD_of_getElem?_some_s hc
            have hldD : p.logDegrees.getD pos 0 = ld := array_getD_of_getElem?_some_s hld
            have hrows : Cryptix.CertiFRI.Stark.rowsOk (prepOpened.getD slot #[]) 2 c.preprocessedWidth = true := by
              rw [array_getD_of_getElem?_some_s hpts]
              exact rowsOk_two (eq_of_bne_false hptsz') hp0 hp1 hw0 hw1
            refine ⟨_, (Option.some.inj hb).symm, ?_⟩
            rw [hslotD, hcD]
            dsimp only
            refine ⟨hslotEq, pos, hposEq.symm, hph0, ?_, hrows, ?_, rfl, ?_⟩
            · rw [hldD, hldEq, hpow]
            · rw [hldD]
            · rw [hldD]; simp only [Array.toList_push, List.append_assoc]; rfl)
    have hP_inv : ∀ k, k ≤ sys.circuits.size →
        (stP k).2.2 = ((sys.preprocessedIndices.toList.take k).filter Option.isSome).length ∧
        (stP k).2.1 = ((List.range k).filterMap fun ci =>
          if (sys.preprocessedIndices.getD ci none).isNone then none
          else
            let c := sys.circuits.getD ci default
            match act.idxOf? ci with
            | some pos => some (Fri.MatrixShape.mk (p.logDegrees.getD pos 0) c.preprocessedWidth 2)
            | none => some (Fri.MatrixShape.mk (Nat.log2 c.preprocessedHeight) c.preprocessedWidth 1)) ∧
        (stP k).1.toList = pts3.toList ++ ((List.range k).filterMap fun ci =>
          if (sys.preprocessedIndices.getD ci none).isNone then none
          else
            match act.idxOf? ci with
            | some pos => some [zeta, Cryptix.CertiFRI.Stark.nextPoint (F := F) (p.logDegrees.getD pos 0) zeta]
            | none => some [zeta]).flatten := by
      intro k
      induction k with
      | zero => intro _; simp [hP0]
      | succ k ih =>
        intro hk
        obtain ⟨ihC, ihS, ihP⟩ := ih (by omega)
        have hstep := hRP k (by simpa using hk)
        simp only [List.getElem_range] at hstep
        have hki : k < sys.preprocessedIndices.size := by omega
        have htake : sys.preprocessedIndices.toList.take (k + 1) =
            sys.preprocessedIndices.toList.take k ++ [sys.preprocessedIndices[k]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hki)]; simp
        have hgetD : sys.preprocessedIndices.getD k none = sys.preprocessedIndices[k] := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hki]; rfl
        rw [htake, List.filter_append, List.length_append, List.range_succ,
          List.filterMap_append, List.filterMap_append, List.flatten_append]
        cases hslot : sys.preprocessedIndices.getD k none with
        | none =>
          rw [hslot] at hstep
          have hgetN : sys.preprocessedIndices[k] = none := hgetD.symm.trans hslot
          rw [hstep, hgetN, ihC, ihS, ihP]
          simp only [List.filter_cons, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            List.filter_nil, List.length_nil, Nat.add_zero, List.filterMap_cons, hslot,
            Option.isNone_none, List.filterMap_nil, List.append_nil, List.flatten_nil,
            and_self]
        | some slot =>
          rw [hslot] at hstep
          obtain ⟨_, pos, hpos, _, _, _, hS', hC', hP'⟩ := hstep
          have hgetS : sys.preprocessedIndices[k] = some slot := hgetD.symm.trans hslot
          rw [hgetS, hC', hS', hP', ihC, ihS, ihP]
          simp only [List.filter_cons, Option.isSome_some, ↓reduceIte, List.filter_nil,
            List.length_cons, List.length_nil, Nat.zero_add, List.filterMap_cons, hslot,
            Option.isNone_some, Bool.false_eq_true, hpos, List.filterMap_nil,
            List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc, and_self]
    have hPn' : stP sys.circuits.size = (pts4, prepShape, expectedSlot) := by
      simpa [List.length_range] using hPn
    obtain ⟨hC_all, hS_all, hP_all⟩ := hP_inv sys.circuits.size (Nat.le_refl _)
    rw [hPn'] at hC_all hS_all hP_all
    dsimp only at hC_all hS_all hP_all
    have hExpEq : expectedSlot = (sys.preprocessedIndices.toList.filter Option.isSome).length := by
      rw [hC_all, ← hPrepIdxSz, List.take_of_length_le (by simp)]
    right
    refine ⟨prepCap, prepOpened, rfl, rfl, hcapSz,
      (eq_of_bne_false hpoSz').trans hExpEq, ?_, ?_, ?_, ?_⟩
    · intro ci hci slot hslot
      have hstep := hRP ci (by simpa using hci)
      simp only [List.getElem_range, hslot] at hstep
      obtain ⟨hsl, pos, hpos, hph, hpow, hrows, _, _, _⟩ := hstep
      have hC := (hP_inv ci (by omega)).1
      exact ⟨hsl.trans hC, pos, hpos, hph, hpow, hrows⟩
    · rw [← hShapeOut, hS1_eq.1, hS2_eq.1, hQ_eq.1, hS_all]; rfl
    · rw [← hCommOut, hs1R, hs2R, hqR, hprepR]; rfl
    · rw [← hPtsOut, hP_all, hQ_eq.2]
      simp only [prepPointsOf, List.append_assoc]
      rfl

/-! ### Discharging C1: `Cryptix.CertiFRI.Stark.shapeOk` -/

private theorem log2_le_of_le_two_pow {q lb : Nat} (h : q ≤ 2 ^ lb) : Nat.log2 q ≤ lb := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hle : 2 ^ Nat.log2 q ≤ q := Nat.log2_self_le hq
    have hpow : 2 ^ Nat.log2 q ≤ 2 ^ lb := Nat.le_trans hle h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

private theorem le_foldr_max {a : Nat} : ∀ {l : List Nat}, a ∈ l → a ≤ l.foldr max 0
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (le_foldr_max hmem) (Nat.le_max_right ..)

private theorem logDegree_add_blowup_le_logMaxHeight {logBlowup : Nat} {shape : Fri.ClaimShape}
    {m : Fri.MatrixShape} (hm : m ∈ shape.flatten) :
    m.logDegree + logBlowup ≤ Fri.logMaxHeight logBlowup shape := by
  unfold Fri.logMaxHeight
  exact le_foldr_max (List.mem_map.mpr ⟨m, hm, rfl⟩)

private theorem fri_shapeOk_logMaxHeight_le {params : FriParams} {shape : Fri.ClaimShape}
    {commits : Array D} {points values : Array EF}
    {proof : FriProof F EF D (PrunedPaths D) (PrunedPaths D)}
    (hfri : Fri.shapeOk (F := F) params shape commits points values proof = true) :
    Fri.logMaxHeight params.logBlowup shape ≤ 32 := by
  unfold Fri.shapeOk at hfri
  simp only [Bool.and_eq_true] at hfri
  have hle : Fri.logMaxHeight params.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F) :=
    of_decide_eq_true hfri.1.1.1.1.1.1.1.1.1.1.2
  exact hle

/-- **C1 discharged.** Any shard accepted by `buildPcsInputsWithOpts? ... false` and
`Fri.shapeOk` under a system passing `checkSystemWithFloor` satisfies CertiFRI's
`Cryptix.CertiFRI.Stark.shapeOk`. -/
theorem shard_shapeOk {sys : StarkSystem} {p : ShardProof} {allowBelowFloor : Bool}
    {zeta : EF} {shape : Fri.ClaimShape} {commits : Array D} {points values : Array EF}
    (hsys : checkSystemWithFloor sys allowBelowFloor = true)
    (hn0 : (activeCircuitIndices p.active).size ≠ 0)
    (hIA : p.intermediateAccumulators.size = (activeCircuitIndices p.active).size)
    (hpcs : buildPcsInputsWithOpts? sys (activeCircuitIndices p.active) p zeta false =
      some (shape, commits, points, values))
    (hfri : Fri.shapeOk (F := F) sys.params.toFriParams shape commits points values
      p.openingProof = true) :
    Cryptix.CertiFRI.Stark.shapeOk sys.toCertiFri p.toCertiFri = true := by
  have hstruct : validateStarkSystemStructural sys = .ok () := by
    unfold checkSystemWithFloor at hsys
    simp only [Bool.and_eq_true] at hsys
    cases hv : validateStarkSystemStructural sys with
    | error e => simp [hv, Except.isOk, Except.toBool] at hsys
    | ok u => rfl
  obtain ⟨_, hqDeg⟩ := checkSystemWithFloor_sound hsys
  obtain ⟨hpiSz, hpiMatch, hpcNone, hcapPos⟩ :=
    validateStarkSystemStructural_preprocessed_sound hstruct
  have hspec := buildPcsInputsWithOpts?_spec hpcs
  have hmaxH : Fri.logMaxHeight sys.params.logBlowup shape ≤ 32 :=
    fri_shapeOk_logMaxHeight_le hfri
  set act := Cryptix.CertiFRI.Stark.activeIndices p.active
  have hactLen : (activeCircuitIndices p.active).size = act.length :=
    activeCircuitIndices_size_eq p.active
  have hactNe0 : act.length ≠ 0 := by rwa [← hactLen]
  have hcircNe0 : sys.circuits.size ≠ 0 := by
    cases hact : act with
    | nil => exact absurd (by simp [hact]) hactNe0
    | cons ci _ =>
      have hmem : ci ∈ act := by rw [hact]; exact List.mem_cons_self ..
      have hlt : ci < p.active.size := (mem_activeIndices_iff.mp hmem).1
      rw [hspec.active_size] at hlt
      omega
  have hpcCertNone : sys.toCertiFri.preprocessedCommit.isNone =
      ((sys.preprocessedIndices.toList.filter Option.isSome).length == 0) := by
    rw [← hpcNone]
    unfold StarkSystem.toCertiFri
    dsimp only
    cases hpc : sys.preprocessedCommit with
    | none => rfl
    | some cap =>
      have hpos : 0 < cap.size := hcapPos cap hpc
      simp [Array.getElem?_eq_getElem hpos]
  have hs1Sub : ∀ m ∈ s1ShapeOf sys p, m ∈ shape.flatten := by
    intro m hm
    rcases hspec.prep_cases with ⟨_, _, hsh, _, _⟩ | ⟨_, _, _, _, _, _, _, hsh, _, _⟩ <;>
      · rw [hsh]; exact List.mem_flatten.mpr ⟨s1ShapeOf sys p, List.mem_cons_self .., hm⟩
  unfold Cryptix.CertiFRI.Stark.shapeOk
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- (1) sys.circuits.size != 0
    show ((sys.circuits.map SysCircuit.toCertiFri).size != 0) = true
    rw [Array.size_map]; simp [hcircNe0]
  · -- (2) proof.active.size == sys.circuits.size
    show (p.active.size == (sys.circuits.map SysCircuit.toCertiFri).size) = true
    rw [Array.size_map, hspec.active_size]; exact beq_self_eq_true _
  · -- (3) !act.isEmpty
    show (!act.isEmpty) = true
    cases hact : act with
    | nil => exact absurd (by simp [hact]) hactNe0
    | cons _ _ => rfl
  · -- (4) proof.logDegrees.size == act.length
    exact beq_iff_eq.mpr hspec.ld_size
  · -- (5) preprocessedCommit.isNone == (numPreprocessed == 0)
    exact beq_iff_eq.mpr hpcCertNone
  · -- (6) proof.preprocessedOpened.size == numPreprocessed
    show ((p.preprocessedOpenedValues.getD #[]).size ==
      (sys.preprocessedIndices.toList.filter Option.isSome).length) = true
    rcases hspec.prep_cases with ⟨hpc, hpo, _, _, _⟩ | ⟨_, prepOpened, _, hpo, _, hpoSz, _, _, _, _⟩
    · rw [hpc] at hpcNone
      have h0 : (sys.preprocessedIndices.toList.filter Option.isSome).length = 0 :=
        beq_iff_eq.mp hpcNone.symm
      rw [hpo, h0]; rfl
    · rw [hpo]; exact beq_iff_eq.mpr hpoSz
  · -- (7) stage1Opened.size == act.length
    exact beq_iff_eq.mpr hspec.s1_size
  · -- (8) stage2Opened.size == act.length
    exact beq_iff_eq.mpr hspec.s2_size
  · -- (9) quotientOpened.size == act.length
    exact beq_iff_eq.mpr hspec.q_size
  · -- (10) intermediateAccumulators.size == act.length
    exact beq_iff_eq.mpr (hIA.trans hactLen)
  · -- (11) inactive circuits with preprocessed slot (impossible since allowInactivePrep = false)
    rw [List.all_eq_true]
    intro ci hci
    rw [List.mem_range] at hci
    have hci' : ci < sys.circuits.size := by simpa [StarkSystem.toCertiFri] using hci
    rcases hspec.prep_cases with ⟨hpc, _, _, _, _⟩ | ⟨_, _, _, _, _, _, hprepAll, _, _, _⟩
    · rw [hpc] at hpcNone
      have h0 : (sys.preprocessedIndices.toList.filter Option.isSome).length = 0 :=
        beq_iff_eq.mp hpcNone.symm
      have hnone : (sys.preprocessedIndices.getD ci none).isNone = true := by
        cases hget : sys.preprocessedIndices.getD ci none with
        | none => rfl
        | some slot =>
          have hmem : some slot ∈ sys.preprocessedIndices.toList := by
            have hlt : ci < sys.preprocessedIndices.size := by omega
            have hge : sys.preprocessedIndices[ci] = some slot := by
              rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt] at hget
            rw [← hge]
            exact Array.getElem_mem_toList hlt
          have hfm : some slot ∈ sys.preprocessedIndices.toList.filter Option.isSome :=
            List.mem_filter.mpr ⟨hmem, rfl⟩
          have hpos : 0 < (sys.preprocessedIndices.toList.filter Option.isSome).length :=
            List.length_pos_of_mem hfm
          omega
      show (_ || (sys.preprocessedIndices.getD ci none).isNone || _) = true
      rw [hnone]; simp
    · cases hslot : sys.preprocessedIndices.getD ci none with
      | none =>
        show (_ || (sys.preprocessedIndices.getD ci none).isNone || _) = true
        rw [hslot]; simp
      | some slot =>
        obtain ⟨_, pos, hpos, _, _, _⟩ := hprepAll ci hci' slot hslot
        have hget : act[pos]? = some ci := activeIndices_idxOf?_iff_getElem?.mp hpos
        have hactCi : p.active.getD ci false = true :=
          (mem_activeIndices_iff.mp (List.mem_of_getElem? hget)).2
        simp [ShardProof.toCertiFri, hactCi]
  · -- (12) per-active-circuit checks
    rw [List.all_eq_true]
    rintro ⟨ci, pos⟩ hmem
    have hget : act[pos]? = some ci := by
      simpa [act, ShardProof.toCertiFri] using List.mem_zipIdx_iff_getElem?.mp hmem
    have hciLt : ci < sys.circuits.size := by
      have hlt := (mem_activeIndices_iff.mp (List.mem_of_getElem? hget)).1
      rwa [hspec.active_size] at hlt
    have hcMem : sys.circuits[ci] ∈ sys.circuits := Array.getElem_mem hciLt
    have hcD : sys.circuits.getD ci default = sys.circuits[ci] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hciLt]; rfl
    have hcCert : sys.toCertiFri.circuits.getD ci default = (sys.circuits[ci]).toCertiFri := by
      show (sys.circuits.map SysCircuit.toCertiFri).getD ci default = _
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hciLt]; rfl
    have hldMax : p.logDegrees.getD pos 0 + sys.params.logBlowup ≤ 32 := by
      have hm : { logDegree := p.logDegrees.getD pos 0,
                  width := (sys.circuits.getD ci default).mainWidth,
                  numPoints := 2 } ∈ s1ShapeOf sys p :=
        List.mem_map.mpr ⟨(ci, pos), hmem, rfl⟩
      exact Nat.le_trans (logDegree_add_blowup_le_logMaxHeight (hs1Sub _ hm)) hmaxH
    have hqdLe : (sys.circuits[ci]).quotientDegree ≤ 2 ^ sys.params.logBlowup :=
      (hqDeg (sys.circuits[ci]) hcMem).2.2.2
    have hqdLog : Nat.log2 (sys.circuits[ci]).toCertiFri.quotientDegree ≤ sys.params.logBlowup := by
      rw [sysCircuit_toCertiFri_quotientDegree]
      exact log2_le_of_le_two_pow hqdLe
    dsimp only
    rw [hcCert]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- (12a) k ≤ maxLogDegree (= 32)
      exact decide_eq_true (by show p.logDegrees.getD pos 0 ≤ 32; omega)
    · -- (12b) k + log2 c.quotientDegree ≤ 32
      exact decide_eq_true (by
        show p.logDegrees.getD pos 0 + Nat.log2 (sys.circuits[ci]).toCertiFri.quotientDegree ≤ 32
        omega)
    · -- (12c) preprocessedHeight == 0 || 2 ^ k == preprocessedHeight
      cases hslot : sys.preprocessedIndices.getD ci none with
      | none =>
        have hph := hpiMatch ci hciLt
        rw [hslot, hcD] at hph
        have hph0 : (sys.circuits[ci]).preprocessedHeight = 0 := by
          by_contra hne
          have hpos : 0 < (sys.circuits[ci]).preprocessedHeight := Nat.pos_of_ne_zero hne
          simp [hpos] at hph
        show ((sys.circuits[ci]).preprocessedHeight == 0 || _) = true
        simp [hph0]
      | some slot =>
        rcases hspec.prep_cases with ⟨hpc, _, _, _, _⟩ | ⟨_, _, _, _, _, _, hprepAll, _, _, _⟩
        · rw [hpc] at hpcNone
          have h0 : (sys.preprocessedIndices.toList.filter Option.isSome).length = 0 :=
            beq_iff_eq.mp hpcNone.symm
          have hlt : ci < sys.preprocessedIndices.size := by omega
          have hge : sys.preprocessedIndices[ci] = some slot := by
            rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt] at hslot
          have hpos : 0 < (sys.preprocessedIndices.toList.filter Option.isSome).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hge ▸ Array.getElem_mem_toList hlt, rfl⟩)
          omega
        · obtain ⟨_, pos', hpos', _, hpow, _⟩ := hprepAll ci hciLt slot hslot
          have hposEq : pos' = pos := by
            have h1 : act.idxOf? ci = some pos := activeIndices_idxOf?_iff_getElem?.mpr hget
            rw [h1] at hpos'
            exact (Option.some.inj hpos').symm
          rw [hposEq, hcD] at hpow
          show (_ || 2 ^ p.logDegrees.getD pos 0 == (sys.circuits[ci]).preprocessedHeight) = true
          rw [hpow]; simp
    · -- (12d) stage1 rowsOk
      have := hspec.s1_rows pos ci hget
      rwa [hcD] at this
    · -- (12e) stage2 rowsOk
      have := hspec.s2_rows pos ci hget
      rwa [hcD] at this
    · -- (12f) preprocessed rowsOk
      cases hslot : sys.preprocessedIndices.getD ci none with
      | none =>
        show ((sys.preprocessedIndices.getD ci none).isNone || _) = true
        simp [hslot]
      | some slot =>
        rcases hspec.prep_cases with ⟨hpc, _, _, _, _⟩ | ⟨_, prepOpened, _, hpo, _, _, hprepAll, _, _, _⟩
        · rw [hpc] at hpcNone
          have h0 : (sys.preprocessedIndices.toList.filter Option.isSome).length = 0 :=
            beq_iff_eq.mp hpcNone.symm
          have hlt : ci < sys.preprocessedIndices.size := by omega
          have hge : sys.preprocessedIndices[ci] = some slot := by
            rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt] at hslot
          have hpos : 0 < (sys.preprocessedIndices.toList.filter Option.isSome).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hge ▸ Array.getElem_mem_toList hlt, rfl⟩)
          omega
        · obtain ⟨_, _, _, _, _, hrows⟩ := hprepAll ci hciLt slot hslot
          rw [hcD] at hrows
          have hpr : Cryptix.CertiFRI.Stark.preprocessedRows sys.toCertiFri p.toCertiFri ci =
              prepOpened.getD slot #[] := by
            unfold Cryptix.CertiFRI.Stark.preprocessedRows
            show (match sys.preprocessedIndices.getD ci none with
              | some s => (p.preprocessedOpenedValues.getD #[]).getD s #[]
              | none => #[]) = _
            rw [hslot, hpo]; rfl
          show ((sys.preprocessedIndices.getD ci none).isNone ||
            Cryptix.CertiFRI.Stark.rowsOk (Cryptix.CertiFRI.Stark.preprocessedRows sys.toCertiFri p.toCertiFri ci)
              2 (sys.circuits[ci]).preprocessedWidth) = true
          rw [hslot, hpr, hrows]
          rfl
    · -- (12g) quotient rowsOk
      have hq := hspec.q_rows pos ci hget
      rw [hcD] at hq
      have hd : (sys.circuits[ci]).toCertiFri.quotientDegree * ExtensionOps.degree (F := F) (EF := EF) =
          3 * (sys.circuits[ci]).quotientDegree := by
        rw [sysCircuit_toCertiFri_quotientDegree]
        change (sys.circuits[ci]).quotientDegree * 3 = 3 * (sys.circuits[ci]).quotientDegree
        exact Nat.mul_comm _ _
      rw [hd]
      exact hq

end ShapeRefinement

end Ix.Cert.MultiStark
